import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s1779004 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 135255904018630) (lf 141838208024582) (lf 141838208024582)) (node (lf 12416376969) (lf 16712130791) (lf 12416376969) (lf 12416376969)) (node (lf 97318524477583) (lf 3391803) (lf 97318524477583) (lf 97318524477583)) (node (lf 126457663250566) (lf 1490998) (lf 126457663250566) (lf 126457663250566))) (node (node (lf 10403045515) (lf 15772237994) (lf 10403045515) (lf 10403045515)) (node (lf 87421711769739) (lf 16711876792) (lf 87421711769739) (lf 87421711769739)) (node (lf 93696104730989123407855654) (lf 3391835) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16174948559) (lf 131955220676686) (lf 16174948559) (lf 16174948559))) (node (node (lf 96217938911371) (lf 16175194343) (lf 96217938911371) (lf 96217938911371)) (node (lf 86441664369572614550765582) (lf 1056879) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 94905178124558541550665754) (lf 3457393) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426882121) (lf 131956831289446) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 1237015) (lf 16175186128) (lf 1237015) (lf 1237015)) (node (lf 126455515504774) (lf 3547567) (lf 126455515504774) (lf 126455515504774)) (node (lf 4228341791) (lf 3506559) (lf 4228341791) (lf 4228341791)) (lf 16980353181))) (node (node (node (lf 11208302727) (lf 66527500755017) (lf 11208302727) (lf 11208302727)) (node (lf 118759605059720) (lf 2023607) (lf 118759605059720) (lf 118759605059720)) (node (lf 62125695688749) (lf 3547567) (lf 62125695688749) (lf 62125695688749)) (node (lf 129207314768011) (lf 136351656640566) (lf 129207314768011) (lf 129207314768011))) (node (node (lf 13624500363) (lf 1957999) (lf 13624500363) (lf 13624500363)) (node (lf 120407194820755) (lf 8255266907) (lf 120407194820755) (lf 120407194820755)) (node (lf 1107986675685277862) (lf 3318163) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14698602707) (lf 126458199326806) (lf 14698602707) (lf 14698602707))) (node (node (lf 97316511015049) (lf 16040943823) (lf 97316511015049) (lf 97316511015049)) (node (lf 10671571086) (lf 115457138689183988937637950) (lf 10671571086) (lf 10671571086)) (node (lf 103366643826858) (lf 3424633) (lf 103366643826858) (lf 103366643826858)) (node (lf 1794139) (lf 136355146301546) (lf 1794139) (lf 1794139))) (node (node (lf 10671546515) (lf 2015410) (lf 10671546515) (lf 10671546515)) (node (lf 10994736881380184383498) (lf 3522847) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 12685090993) (lf 119857237147676) (lf 12685090993) (lf 12685090993)) (lf 6376087583))) (node (node (node (lf 13355835527) (lf 1925227) (lf 13355835527) (lf 13355835527)) (node (lf 50029859676187) (lf 66528306077785) (lf 50029859676187) (lf 50029859676187)) (node (lf 16174686353) (lf 3440975) (lf 16174686353) (lf 16174686353)) (node (lf 44535523106831) (lf 126456320278586) (lf 44535523106831) (lf 44535523106831))) (node (node (lf 43432789811215) (lf 7584210991) (lf 43432789811215) (lf 43432789811215)) (node (lf 120409073868947) (lf 114852675792889672658419804) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515577) (lf 3424615) (lf 1515577) (lf 1515577)) (node (lf 48934106488855) (lf 128657491050586) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 10403094675) (lf 16040714415) (lf 10403094675) (lf 10403094675)) (node (lf 1368103) (lf 8658067569) (lf 1368103) (lf 1368103)) (node (lf 68723570860085) (lf 3375485) (lf 68723570860085) (lf 68723570860085)) (node (lf 121510733439179) (lf 138555109113976) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 14429708439) (lf 2023543) (lf 14429708439) (lf 14429708439)) (node (lf 3288703019) (lf 3408175) (lf 3288703019) (lf 3288703019)) (node (lf 178126521466952) (lf 113260301500446) (lf 178126521466952) (lf 178126521466952)) (lf 1802448))) (node (node (node (lf 9664798854) (lf 109412288176133265261412394) (lf 9664798854) (lf 9664798854)) (node (lf 50031738740763) (lf 113643749955258445950812216) (lf 50031738740763) (lf 50031738740763)) (node (lf 32439284424723) (lf 3424599) (lf 32439284424723) (lf 32439284424723)) (node (lf 100949364644899552838074382) (lf 138550948364346) (lf 100949364644899552838074382) (lf 100949364644899552838074382))) (node (node (lf 87420906365067) (lf 7449927759) (lf 87420906365067) (lf 87420906365067)) (node (lf 1302559) (lf 2072764) (lf 1302559) (lf 1302559)) (node (lf 2039993) (lf 3391851) (lf 2039993) (lf 2039993)) (node (lf 1108004270019068054) (lf 1966192) (lf 1108004270019068054) (lf 1108004270019068054))) (node (node (lf 12013756563) (lf 111225898279995991999184944) (lf 12013756563) (lf 12013756563)) (node (lf 56628540203047) (lf 3350935) (lf 56628540203047) (lf 56628540203047)) (node (lf 16980091037) (lf 3383707) (lf 16980091037) (lf 16980091037)) (lf 1810525)) (node (node (lf 118208171532435) (lf 7986798679) (lf 118208171532435) (lf 118208171532435)) (node (lf 91277957943850287122169870) (lf 3522863) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 56630151012359) (lf 1425454) (lf 56630151012359) (lf 56630151012359)) (lf 1892455)))) (node (node (node (node (lf 1138823) (lf 135255904018598) (lf 1138823) (lf 1138823)) (node (lf 14564139159) (lf 16712130775) (lf 14564139159) (lf 14564139159)) (node (lf 792729753094504590) (lf 3473723) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1663051) (lf 126456051843126) (lf 1663051) (lf 1663051))) (node (node (lf 11476787339) (lf 68727060930667) (lf 11476787339) (lf 11476787339)) (node (lf 102815008792731) (lf 8389615723) (lf 102815008792731) (lf 102815008792731)) (node (lf 93696104730989123407855638) (lf 3473755) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16174948497) (lf 136353267253326) (lf 16174948497) (lf 16174948497))) (node (node (lf 113810124955787) (lf 16175194319) (lf 113810124955787) (lf 113810124955787)) (node (lf 86441664369572064459407374) (lf 1056831) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 94905178124558541550600218) (lf 3482023) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711885015) (lf 136354877866086) (lf 16711885015) (lf 16711885015))) (node (node (lf 47832446984211) (lf 16175186096) (lf 47832446984211) (lf 47832446984211)) (node (lf 126456052375686) (lf 3383707) (lf 126456052375686) (lf 126456052375686)) (node (lf 4228309039) (lf 3539327) (lf 4228309039) (lf 4228309039)) (lf 138553297944732))) (node (node (node (lf 13355786375) (lf 66527500754985) (lf 13355786375) (lf 13355786375)) (node (lf 118759605043336) (lf 16577781975) (lf 118759605043336) (lf 118759605043336)) (node (lf 62125695688721) (lf 3342661) (lf 62125695688721) (lf 62125695688721)) (node (lf 119860593516682) (lf 113262180548666) (lf 119860593516682) (lf 119860593516682))) (node (node (lf 10470137994) (lf 7584211051) (lf 10470137994) (lf 10470137994)) (node (lf 102815008776331) (lf 8255266875) (lf 102815008776331) (lf 102815008776331)) (node (lf 1107986675685277846) (lf 3514795) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 14430134419) (lf 136353804124246) (lf 14430134419) (lf 14430134419))) (node (node (lf 792713258540826760) (lf 16040943791) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 10671538318) (lf 2023663) (lf 10671538318) (lf 10671538318)) (node (lf 103366643826842) (lf 3449251) (lf 103366643826842) (lf 103366643826842)) (node (lf 104576584825608357357961290) (lf 138554169589866) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 14429642899) (lf 1720498) (lf 14429642899) (lf 14429642899)) (node (lf 129205167055019) (lf 3178789) (lf 129205167055019) (lf 129205167055019)) (node (lf 1540280) (lf 1277980) (lf 1540280) (lf 1540280)) (lf 6376054863))) (node (node (node (lf 11208417415) (lf 67627146567723) (lf 11208417415) (lf 11208417415)) (node (lf 50031738724379) (lf 66528306077753) (lf 50031738724379) (lf 50031738724379)) (node (lf 131953275027600) (lf 3457359) (lf 131953275027600) (lf 131953275027600)) (node (lf 100949364644900102929465414) (lf 128655343566906) (lf 100949364644900102929465414) (lf 100949364644900102929465414))) (node (node (lf 43433863553039) (lf 7449960551) (lf 43433863553039) (lf 43433863553039)) (node (lf 8043618171440365453450) (lf 114852675792889672658288700) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 66524279136309) (lf 3457383) (lf 66524279136309) (lf 66524279136309)) (node (lf 103367511432038939215052822) (lf 138553095848026) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 12013707411) (lf 1974385) (lf 12013707411) (lf 12013707411)) (node (lf 30239724216359) (lf 8658034801) (lf 30239724216359) (lf 30239724216359)) (node (lf 68723570860061) (lf 3391869) (lf 68723570860061) (lf 68723570860061)) (lf 121510733439131)) (node (node (lf 14429642887) (lf 8121147495) (lf 14429642887) (lf 14429642887)) (node (lf 7315365933) (lf 3440943) (lf 7315365933) (lf 7315365933)) (node (lf 1630279) (lf 1294366) (lf 1630279) (lf 1630279)) (lf 1769680))) (node (node (node (lf 5033287691) (lf 109412288176132714901618730) (lf 5033287691) (lf 5033287691)) (node (lf 50031738707987) (lf 113643749955258445145505848) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550856883) (lf 3473751) (lf 12550856883) (lf 12550856883)) (node (lf 131405666967695) (lf 1687630) (lf 131405666967695) (lf 131405666967695))) (node (node (lf 96216999387275) (lf 7449927727) (lf 96216999387275) (lf 96216999387275)) (node (lf 18144022454295) (lf 16980345020) (lf 18144022454295) (lf 18144022454295)) (node (lf 1531963) (lf 3457387) (lf 1531963) (lf 1531963)) (node (lf 1108004270018969750) (lf 2031736) (lf 1108004270018969750) (lf 1108004270018969750))) (node (node (lf 14161240211) (lf 111225898279995991998988336) (lf 14161240211) (lf 14161240211)) (node (lf 127005875364007) (lf 3449251) (lf 127005875364007) (lf 127005875364007)) (node (lf 138551150198940) (lf 3408255) (lf 138551150198940) (lf 138551150198940)) (lf 68725718605853)) (node (node (lf 100615985488007) (lf 7986798647) (lf 100615985488007) (lf 100615985488007)) (node (lf 91277957943850287122137102) (lf 3408183) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 127008023109831) (lf 102266795671606) (lf 127008023109831) (lf 127008023109831)) (lf 108203214782563847118798918)))) (node (node (node (node (lf 9799024774) (lf 135255433986214) (lf 9799024774) (lf 9799024774)) (node (lf 101165137297544) (lf 2023655) (lf 101165137297544) (lf 101165137297544)) (node (lf 1071953480082866318) (lf 3506491) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 58829979639883) (lf 128655075131446) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 13624270987) (lf 68727060930637) (lf 13624270987) (lf 13624270987)) (node (lf 120407194837147) (lf 8389615707) (lf 120407194837147) (lf 120407194837147)) (node (lf 93696104730989123407757334) (lf 3490139) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 131955422773392) (lf 138552290541646) (lf 131955422773392) (lf 131955422773392))) (node (node (lf 96217938911367) (lf 16175194287) (lf 96217938911367) (lf 96217938911367)) (node (lf 87421510402190) (lf 974911) (lf 87421510402190) (lf 87421510402190)) (node (lf 94905178124557991190806554) (lf 3375481) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1777879) (lf 138553901154406) (lf 1777879) (lf 1777879))) (node (node (lf 47832447049751) (lf 16174940336) (lf 47832447049751) (lf 47832447049751)) (node (lf 1400875) (lf 3473695) (lf 1400875) (lf 1400875)) (node (lf 4228309023) (lf 86871082516496) (lf 4228309023) (lf 4228309023)) (lf 6376087639))) (node (node (node (lf 10134610055) (lf 66528037642313) (lf 10134610055) (lf 10134610055)) (node (lf 1269787) (lf 16577781943) (lf 1269787) (lf 1269787)) (node (lf 11879702673) (lf 3359055) (lf 11879702673) (lf 11879702673)) (node (lf 7315529805) (lf 119859250413626) (lf 7315529805) (lf 7315529805))) (node (node (lf 1171471) (lf 7584211047) (lf 1171471) (lf 1171471)) (node (lf 120407194820747) (lf 8255135803) (lf 120407194820747) (lf 120407194820747)) (node (lf 1107986675685179542) (lf 3309923) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14698569875) (lf 1785946) (lf 14698569875) (lf 14698569875))) (node (node (lf 936845489248256140) (lf 16040911055) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 18144022470673) (lf 2015470) (lf 18144022470673) (lf 18144022470673)) (node (lf 103366643761306) (lf 3473785) (lf 103366643761306) (lf 103366643761306)) (node (lf 104576584825608357357961242) (lf 136355548954736) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 10671546503) (lf 68727597867093) (lf 10671546503) (lf 10671546503)) (node (lf 102266259726474) (lf 3326245) (lf 102266259726474) (lf 102266259726474)) (node (lf 1540272) (lf 131951865233436) (lf 1540272) (lf 1540272)) (lf 6376054815))) (node (node (node (lf 13355901063) (lf 58830516477995) (lf 13355901063) (lf 13355901063)) (node (lf 50029859659795) (lf 113643749955258445950943320) (lf 50029859659795) (lf 50029859659795)) (node (lf 1466419) (lf 3490127) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465358) (lf 131953878499386) (lf 100949364644900102929465358) (lf 100949364644900102929465358))) (node (node (lf 43433863536651) (lf 7449960527) (lf 43433863536651) (lf 43433863536651)) (node (lf 103914386186389) (lf 114852675792889672121417788) (lf 103914386186389) (lf 103914386186389)) (node (lf 66524279136297) (lf 3506535) (lf 66524279136297) (lf 66524279136297)) (node (lf 103367511432038389123694614) (lf 1884262) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 10403111059) (lf 62129454063665) (lf 10403111059) (lf 10403111059)) (node (lf 56628540153895) (lf 3162371) (lf 56628540153895) (lf 56628540153895)) (node (lf 12685107357) (lf 3416479) (lf 12685107357) (lf 12685107357)) (lf 120960977617050)) (node (node (lf 14429905047) (lf 8121147479) (lf 14429905047) (lf 14429905047)) (node (lf 1433647) (lf 3457327) (lf 1433647) (lf 1433647)) (node (lf 56630687899719) (lf 131951999451166) (lf 56630687899719) (lf 56630687899719)) (lf 23757373539))) (node (node (node (lf 10403029131) (lf 15973834954) (lf 10403029131) (lf 10403029131)) (node (lf 50031738707979) (lf 16712122584) (lf 50031738707979) (lf 50031738707979)) (node (lf 12282388627) (lf 3490135) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 126457662455886) (lf 1712209) (lf 1712209))) (node (node (lf 87420906365063) (lf 7449731119) (lf 87420906365063) (lf 87420906365063)) (node (lf 86441664369572614550798358) (lf 1056891) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 33539064422427) (lf 3375473) (lf 33539064422427) (lf 33539064422427)) (node (lf 1777753) (lf 2064508) (lf 1777753) (lf 1777753))) (node (node (lf 14161436819) (lf 111225898279995991730552880) (lf 14161436819) (lf 14161436819)) (node (lf 127005875298439) (lf 3482023) (lf 127005875298439) (lf 127005875298439)) (node (lf 4228341815) (lf 3441023) (lf 4228341815) (lf 4228341815)) (lf 16980353243)) (node (node (lf 118208171532423) (lf 7986667575) (lf 118208171532423) (lf 118208171532423)) (node (lf 91277957943849737030778894) (lf 3424567) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 127008023044231) (lf 113261912113206) (lf 127008023044231) (lf 127008023044231)) (lf 108203214782563847118569510)))) (node (node (node (node (lf 9597689991) (lf 66528037642343) (lf 9597689991) (lf 9597689991)) (node (lf 118759605059732) (lf 2023639) (lf 118759605059732) (lf 118759605059732)) (node (lf 1450033) (lf 3522875) (lf 1450033) (lf 1450033)) (node (lf 129207314800843) (lf 131953610063926) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 11476885643) (lf 68727060930605) (lf 11476885643) (lf 11476885643)) (node (lf 102815008776339) (lf 8389615675) (lf 102815008776339) (lf 102815008776339)) (node (lf 93696104730988573316399126) (lf 3539291) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1728595) (lf 1753174) (lf 1728595) (lf 1728595))) (node (node (lf 113810124955783) (lf 16040943847) (lf 113810124955783) (lf 113810124955783)) (node (lf 10671571094) (lf 909375) (lf 10671571094) (lf 10671571094)) (node (lf 103916399648923) (lf 3408249) (lf 103916399648923) (lf 103916399648923)) (node (lf 2040025) (lf 131957099724906) (lf 2040025) (lf 2040025))) (node (node (lf 47832446984199) (lf 2015442) (lf 47832446984199) (lf 47832446984199)) (node (lf 58827831894059) (lf 3490079) (lf 58827831894059) (lf 58827831894059)) (node (lf 4228243487) (lf 1179664) (lf 4228243487) (lf 4228243487)) (lf 6376087631))) (node (node (node (lf 11208351879) (lf 66528037642281) (lf 11208351879) (lf 11208351879)) (node (lf 32437673631771) (lf 16577650871) (lf 32437673631771) (lf 32437673631771)) (node (lf 16174686383) (lf 3408207) (lf 16174686383) (lf 16174686383)) (node (lf 44535523139599) (lf 1523770) (lf 44535523139599) (lf 44535523139599))) (node (node (lf 25840603766799) (lf 7584211023) (lf 25840603766799) (lf 25840603766799)) (node (lf 120409073901723) (lf 68727329366077) (lf 120409073901723) (lf 120409073901723)) (node (lf 1107986125593821334) (lf 3342691) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 119861130453138) (lf 126458467762266) (lf 119861130453138) (lf 119861130453138))) (node (node (lf 10134659219) (lf 16040911023) (lf 10134659219) (lf 10134659219)) (node (lf 160532187676712) (lf 8658067577) (lf 160532187676712) (lf 160532187676712)) (node (lf 1548349) (lf 3187075) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357895706) (lf 138554572243056) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 12282224791) (lf 68727597867061) (lf 12282224791) (lf 12282224791)) (node (lf 128655344099466) (lf 3309867) (lf 128655344099466) (lf 128655344099466)) (node (lf 1507504) (lf 136349911810076) (lf 1507504) (lf 1507504)) (lf 1802456))) (node (node (node (lf 13356032135) (lf 109412288176133265261609002) (lf 13356032135) (lf 13356032135)) (node (lf 50029859659787) (lf 113643749955258445950943288) (lf 50029859659787) (lf 50029859659787)) (node (lf 32439284441139) (lf 3539279) (lf 32439284441139) (lf 32439284441139)) (node (lf 100949364644900102929432590) (lf 136351925076026) (lf 100949364644900102929432590) (lf 100949364644900102929432590))) (node (node (lf 43433863667727) (lf 7449960495) (lf 43433863667727) (lf 43433863667727)) (node (lf 121508719730837) (lf 2072796) (lf 121508719730837) (lf 121508719730837)) (node (lf 1515703) (lf 3539303) (lf 1515703) (lf 1515703)) (node (lf 1108004270019068102) (lf 1917034) (lf 1108004270019068102) (lf 1108004270019068102))) (node (node (lf 12013723795) (lf 111225898279995991999184976) (lf 12013723795) (lf 12013723795)) (node (lf 30239724199943) (lf 3293443) (lf 30239724199943) (lf 30239724199943)) (node (lf 16980091067) (lf 3359103) (lf 16980091067) (lf 16980091067)) (lf 120410617757850)) (node (node (lf 100615985488019) (lf 8121147447) (lf 100615985488019) (lf 100615985488019)) (node (lf 91277957943850287122169894) (lf 3506479) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 56630687948871) (lf 136350046027806) (lf 56630687948871) (lf 56630687948871)) (lf 23757406307))) (node (node (node (lf 11476770955) (lf 15973834922) (lf 11476770955) (lf 11476770955)) (node (lf 87421711769747) (lf 16712122552) (lf 87421711769747) (lf 87421711769747)) (node (lf 102266796662930) (lf 3359067) (lf 102266796662930) (lf 102266796662930)) (node (lf 62127843434513) (lf 128656685744206) (lf 62127843434513) (lf 62127843434513))) (node (node (lf 96217938927759) (lf 16175194347) (lf 96217938927759) (lf 96217938927759)) (node (lf 86441664369572614550798350) (lf 1056887) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 94905178124558541550665770) (lf 3441009) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426882133) (lf 128658296356966) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 10470203538) (lf 132507191877809) (lf 10470203538) (lf 10470203538)) (node (lf 100067236438150) (lf 3514795) (lf 100067236438150) (lf 100067236438150)) (node (lf 4228341807) (lf 3473791) (lf 4228341807) (lf 4228341807)) (lf 14832853149)) (node (node (lf 118209782210711) (lf 2040055) (lf 118209782210711) (lf 118209782210711)) (node (lf 97318524510351) (lf 3522871) (lf 97318524510351) (lf 97318524510351)) (node (lf 117661570228358) (lf 119858981978166) (lf 117661570228358) (lf 117661570228358)) (lf 108203214782563297027211302)))))
set_option maxRecDepth 65536 in
private def p1779004 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf4e116822f0739 0xd22179c34b05e5 0xd2c19f43d58696 0xd5c164433f8692) (w 0xd641ab434985c6 0xcce16e833287af 0xcf21ebc3d70689 0xba21abc35706b2)) (q (w 0x36407b43d985c2 0xf761b082c887b7 0xba416482e106c5 0xbd41a182e485d3) (w 0xf7e03680ca85cb 0xf8615482ab0719 0xea613982750751 0xf8e11582330781))) (q (q (w 0xea41e182790755 0x9cc13b83828753 0xe2413d83c28707 0x39c07c43838706) (w 0xa6c19f82588757 0x8cc1678223040e 0xb9405f43e584e6 0xb960d08260817f)) (q (w 0xb321f3c1a103e5 0x1c406543e98516 0xfb6020800487d7 0xa82189c3430625) (w 0xa8609c81c7838e 0xcac18a43ef8776 0xbf217bc2f7062b 0xfc609282db85b6)))) (q (q (q (w 0xe621f9c359063d 0xc121fac38d054a 0xd54180430585be 0xc16182832487ef) (w 0x5aa1f9c3f306a1 0xb6418543f982b6 0xb220b8c2ed02e2 0x7941d6430b86ba)) (q (w 0x2b400241e5874e 0xa3c095435d8152 0xff60ee82b687f7 0xdf218cc34b0631) (w 0xd7a1d1c3a304ee 0xbd616482f50686 0x1bc04243ff81f6 0xb8417c4085826e))) (q (q (w 0xd4e1aa835285f3 0x32216fc2df05cd 0xb6417642e78086 0xa2416642d9819e) (w 0x100603480c685db 0x29c0024403814e 0xfdc17d44058156 0xc3217dc1270282)) (q (w 0xd54190430d86b2 0x6860d0839a8643 0xbf218dc3330635 0x2dc02f42f385e6) (w 0xdcc0f683a6816f 0xe4c15683b085fb 0x13c05b433387c2 0x14405a805e809f))))) (q (q (q (q (w 0x5ac0378085018e 0x81c0fe4051826e 0x8cc11683c6810b 0x2de1958360816b) (w 0xd02060c2e90181 0xcfc14d42dd85ba 0x54c073814285d3 0x7c011804a867f)) (q (w 0xd0601180c8803f 0xd661bf80d9075d 0x121b0c3450535 0x4821bfc07d00f2) (w 0xd3c16a42f385e6 0xb56067800105d6 0xbc2175c0e701f9 0xc06180834f86aa))) (q (q (w 0x7fa170c2e1060d 0xba412e41ff81b2 0x9e013834085d3 0xcea058c0b103a9) (w 0xc1e18181d58686 0x50a19dc0e70431 0x12183c219060e 0xce21a0c06d00d2)) (q (w 0x3641794339869e 0xd0e02383de85e7 0x96a1a7c2230569 0xd2c19843558446) (w 0xe6c0f383ac8663 0xb8c1a882b48697 0x55c0aa81e285c7 0x66e0cd834a875f)))) (q (q (q (w 0x66c1a5c1c503e5 0x6a4038c0710196 0xe601c80c88337 0x31c064802506fd) (w 0x1c40cd835d03ae 0x1c60e281ba804b 0x9403e80cb0022 0x11c00240258596)) (q (w 0x940f240438086 0x32402a80ca808f 0xe9c0f5839a80ab 0x2a605484008337) (w 0x5c406741bb808e 0x10c012819a819f 0xd0406540258376 0x11c01280c9015a))) (q (q (w 0xb241eb8298804b 0x11e190835a8087 0xc7a0b8c2c90396 0x73a0ddc1cb05c6) (w 0x24615481850122 0x3220ebc11b04d1 0x2dc18e40a5814a 0xb2205bc1b30592)) (q (w 0x5540b542e386b6 0xc7e14382cc863b 0x2da1a0c2490599 0xd8a05bc06502ca) (w 0xb240a2835b85c2 0xbfe18482fe828b 0xc26164812306c6 0x6e21aec1bd03dd)))))) (q (q (q (q (q (w 0x5aa00ac1b7002a 0x6740f8437f8262 0xa1412382cc87af 0x540c081b687bf) (w 0x4ac00980e0802b 0xd5c16440138252 0xd5e11f82cc836f 0x804101801702fd)) (q (w 0xc96195832482ff 0x48a195c35b0591 0xa40c5412380ca 0x5020c5c21f043a) (w 0x11c0e6432b8656 0x5dc0c940478592 0xd6e14282cc8327 0xcfa029c05300bd))) (q (q (w 0x57417d405f854e 0x6ee15281ba85f7 0x205bc27d016d 0xd8c164400185ae) (w 0xb261af82c885af 0xae2000c3290001 0x57c02f432982ae 0x2de0f680b680bf)) (q (w 0x64e11981850325 0x9a20f6c321061d 0xc3e13381af00ba 0x826104820b019d) (w 0x322105c1b704b5 0x934166425b811a 0xad41f981ce867f 0xd7e0a981db0126)))) (q (q (q (w 0xd6a048c1db0121 0x1dc09543638482 0x88c105411d823a 0xf7416f80bc8257) (w 0x82e0a7816c817b 0xa3416642df820e 0xf406543e18482 0x89c11280ce807b)) (q (w 0x5bc083825c819f 0x5ba112c1310526 0x89414d41138226 0xd1414a833d068a) (w 0x6de0db8256844b 0x52a149c1870439 0x5aa14ac08d022a 0x6140b84345826e))) (q (q (w 0x5640b64171846a 0x1006088816c87ef 0x22a203c0af018d 0x13e0b58089009e) (w 0x80c100801701bd 0x22e09c816e8113 0x80208dc11b0025 0x37a0bdc24d02f6)) (q (w 0x4e40b54201801e 0x6e60d581b88813 0x50a205c077018d 0x4540944305860a) (w 0x103617081428253 0x103e137826d019d 0x33a0e6c0930399 0xd52106c20d041e))))) (q (q (q (q (w 0xa8c1a7420f8456 0x25404b8000869f 0x53402c8148812b 0xbe406880fa8293) (w 0x15c006800486ab 0xce619c82188823 0xeea209c079018d 0xbe407b429f853e)) (q (w 0x1ec03b8004882b 0x4fc0688128882f 0x3de17c82e101ee 0x5ba012c0250599) (w 0xa3419f4129820e 0xcfe05080c8827f 0x99c02e8329023d 0xdb220cc27f04d2))) (q (q (w 0xdb61ca8375011e 0x106e1c7840306e5 0x20c063814704d5 0xebc0f781c5035e) (w 0x106c1c781c906e6 0x4dc1c0815d02ca 0x1b41f6408382da 0x2bc0a3c0c70192)) (q (w 0xe3c04183ad06e6 0x5940ae83790836 0x20e09b838102c6 0x72603680450195) (w 0x414081824f01c5 0x4160f6819481c7 0x7b61c0816306f1 0x4dc0aec15d0701)))) (q (q (q (w 0x31407f81488837 0x51c034c069014e 0x7240558004814f 0x5941b98069014e) (w 0xe3c0b481370702 0x4dc0f680830836 0x20e02c812e80d3 0xfb2053c09f0825)) (q (w 0x92c10f4045808a 0x324011814c818b 0x78c0f740238156 0x324208814a81ff) (w 0xae015804a825f 0x7b2011c023025d 0x5941b9404b8392 0x12c0a3c381025f))) (q (q (w 0x526034816e8097 0x7b20a5c4050191 0x51c0a58403008a 0x3ac062404b8096) (w 0x3ae1038258818b 0x73a0a3c2ad0399 0x88c0db414b830a 0xbdc07d414d85a2)) (q (w 0x73615382c8836f 0x1de03b80830815 0x62041c24b0599 0x7bc0b7804f021a) (w 0x6f41bc80690392 0x5841b9404f82be 0xd6a027c04f0393 0x8dc1d54259849e))))))) (q (q (q (q (q (q (w 0x5ee145817a8757 0x9a2145c1370701 0xb4410743ed84fe 0x101614481d6841f) (w 0xf21a7c2d1069d 0xb2c134403d80da 0x64e0f3819280db 0x46a048c1e70121)) (q (w 0xa9c1af411b8512 0x5c6154817086bf 0x8920a6c22b0299 0x57c07b422585a6) (w 0x1046144811c81ef 0x5c2124c2490525 0xa8c0a6417183ce 0xa4e12282cc829b))) (q (q (w 0x572209c17703f9 0x102a20dc0cb00de 0x7641eb409f813e 0x3b2205c34f04ae) (w 0xa610f821d0052 0x120afc15f06f1 0x105c065407b80f6 0x1140808076882f)) (q (w 0x57c0a4815d082e 0x114020841a808b 0x1060ae828902be 0x57201fc03f0195) (w 0x94416680458512 0x4341b2819f06e2 0x57c0a481610082 0xb1416182e88083)))) (q (q (q (w 0x524083804f058e 0x11414f40418082 0x36c101404f80d2 0x81c1da8077849e) (w 0x1140ae81310082 0x32a020c15f009e 0x574020812d0202 0x5240af80450392)) (q (w 0x1060e4815d00de 0xee2022c1850435 0x1040a4815f021e 0x91408782628083) (w 0xdcc0b38378809f 0x40603a83fa81b7 0xdca06dc04f01b5 0x81c14b414982ce))) (q (q (w 0x57e0d4826682bb 0x93c1f44161850e 0x3c006812c82cf 0xe7406c837c801b) (w 0x6a60478368801f 0xaac07383390755 0xc1a0e4c041046e 0x10415580e7046e)) (q (w 0x50e15581428407 0x86e020816306f5 0x2220d4c0990351 0x91413142c58482) (w 0x3e417b8194858f 0xba620a82d6832b 0x73602082d10399 0x8ec0bb80370331))))) (q (q (q (q (w 0xc1e020832a85ef 0xcae11e8237073d 0x65a19cc10d02d9 0x4aa1b2c1770472) (w 0x73a095c2d1033e 0x31a182c2ad060a 0x4cc16c40238046 0x6b40584369826a)) (q (w 0xdc605080388163 0x7321bec40d05ad 0xb4c0ae439d85ba 0xfa6083816c82bb) (w 0x32a1fdc14f0571 0xbe402083ab005a 0xab40c2833a881b 0xc040a1433b847a))) (q (q (w 0xefa0a1c0e70756 0xec205ac3e3016a 0x7fa180c2a3054a 0x8ac1d041ff82ee) (w 0x8e41da43b1846a 0xffa1dfc39b02fe 0xf8e13d823b01b2 0xd921aac3550259)) (q (w 0xd520dbc0d9036e 0x30606082d700c2 0xab615682a70765 0xf2a1aac0d90825) (w 0xc0618083b30552 0xe820ffc27d03fd 0x21d9c39f0446 0xeda04dc09b013a)))) (q (q (q (w 0xeea04ec38f0556 0xa2e14583ff84ee 0xe62209c2a70725 0xfd220ac2ab0546) (w 0xa9c1de42ad855a 0x5540b642a7871e 0xe1c13b83cc87eb 0x52e154814a882f)) (q (w 0xe9a20dc1110771 0x1054209427584ea 0xa611f80288827 0xf2e20a84130795) (w 0xe461c88273072d 0x81c1b0c34906c1 0x40402980868827 0xa340eb405380ea))) (q (q (w 0x2fe05f80f8810f 0x3b207cc2730769 0x340024027804e 0x31c06580a1001b) (w 0x40604f807f01db 0x1044144807b01d9 0x8a41df407b86e2 0x4e609c828a81db)) (q (w 0xeaa0a0c0410281 0x7ac1b2428b8082 0x7ae0f582f686cb 0x50a075c2d301d5) (w 0x9f409141438082 0x7fe11c81fe8247 0x22217bc0410609 0x58c1f142818502)))))) (q (q (q (q (q (w 0xd5611c8354860b 0x6520a2c0410289 0x1041be4195847a 0x4ae11a812a86e3) (w 0x3aa0dbc239036d 0x59409140eb845a 0x52e0f3814a8247 0xd520b2c2410501)) (q (w 0xa8c09541e784f2 0x6de0b181b68257 0xfda13ac2750775 0x4740064281820e) (w 0x31c0658021051e 0x774187400d80fe 0x32c024816e8043 0x64037813700a2))) (q (q (w 0x1bc02880cb000e 0x6611180ea800f 0xbb2024c19f06c9 0x21c08d40518452) (w 0xd140b4838f00df 0x39c1db408781ea 0x10407bc2d701ee 0xf2c083814f010e)) (q (w 0xd1407a816900de 0x6d2043c2750512 0x3040d383190176 0x5dc183830b006e) (w 0x5241b983b504ce 0x1ec1c7839b054e 0x4c1fc8115074e 0xf7c1a083a90226)))) (q (q (q (w 0x41c0b4806f010e 0xd140a7828901ea 0x4c09b816e8027 0x10141c7401380a2) (w 0x53c14480f680df 0x5bc08380410796 0x1ec1f083a880f7 0x10141448357068a)) (q (w 0x1be09b806f0026 0xd5c0378237076d 0xada009c2890026 0x4c010c2890042) (w 0x1be14680768027 0xf4c1e082390741 0x1ee00c83b480ef 0xee2043c24f0599))) (q (q (w 0x5541a240bb845a 0x3de02783788183 0xbb2089c22d0825 0x53c205411b8496) (w 0xd340b6835305ba 0xf9414d8107068e 0xeda08ec2070446 0xb740b7810700f6)) (q (w 0xee41dd838f039a 0xea40288137077a 0x10141bc811b00de 0x14600980f70026) (w 0xed41db80190771 0x7140294019820e 0x14409b831d00a7 0x38400b807080df))))) (q (q (q (q (w 0xa3c09b8075025a 0xee41ce801880eb 0x5bc05a838f077a 0x6609b80f900de) (w 0xeea037c13707f1 0x1d402840198032 0x6600c811b00f7 0x57a070c20b06e1)) (q (w 0x1014037411b851e 0x812096c0c100df 0x28400280dd02fa 0xa3c03f809f018e) (w 0x80c16f81c8813f 0x88c01b8099030a 0xef41db839b075a 0x4fc08d838f0772))) (q (q (w 0xde41ef809f06e6 0x1bc00c8051025a 0x6600c805102ce 0x382028c13700a5) (w 0x31c206808d020e 0x10416b80e700fe 0x641f0807a80a7 0x1bc12282ec80df)) (q (w 0x1be19480198032 0x1d61bc80750025 0xc1a010c0210031 0x53c0ac81150352) (w 0x5ac134816106e6 0xa3c0898131001a 0x52a006c2730082 0x7841d6836b0126)))) (q (q (q (w 0x6f40f7811b03b2 0xbb4128839b001a 0x10413983dd064a 0xedc04e838f0776) (w 0x20c05a806f076a 0x6403a8021051e 0x13c03a400d8772 0x56415d400d801a)) (q (w 0xde4009805103c2 0x3414680870032 0x4e05d83b4801b 0xeb200cc0a30045) (w 0xb9a010c37303d2 0xbf2028c005015a 0x8a010c02102c2 0x90c1304023815e))) (q (q (w 0x1d603c81b880df 0x146054834300a1 0x9614380250041 0xa0c14e407983ca) (w 0x940cd407b8386 0x840288078804b 0x9dc1c24021804a 0xb4c16783ce804b)) (q (w 0xec411783c680a3 0xb3c16883cc80f3 0xc4082814a80ff 0xd9c04c8235030a) (w 0xeb41cd8373076e 0x7cc010819d0346 0xa1c03a408783b2 0x52c09e834e80eb)))))))) (q (q (q (q (q (q (q (w 0x75419283510432 0x1040e683dd0692 0x276010822305a2 0x8400680250791) (w 0xb3c029811e804b 0xa741dd827304d2 0xd8c1da83b7077a 0xde403a82ad0656)) (q (w 0x8409d82870526 0x62a029c28706ae 0x14e0298087047e 0x36413d82f501f9) (w 0x61404e40758042 0x99a043c3b9076e 0x1e41cf409d850e 0x21c1cd40798762))) (q (q (w 0x1e409d82ad03b2 0xfa4107408780a6 0x6ec191814f05ba 0x7cc0d3819d0396) (w 0x88c1d18185013a 0x340438025082e 0x1fc09d82ad03b2 0x961d6802100a6)) (q (w 0x5413481ab023d 0x9409d83df050e 0x84029807f001a 0x4d406a8124802b) (w 0xd3c1f9814a804b 0xa1c14e801480a7 0x1441e84015877a 0x21e006811e80a3)))) (q (q (q (w 0xcea00ac1c50029 0x69c0b8409d8446 0xeea050c267013f 0x53c17b40a981f2) (w 0xae4049818501ce 0xeb41cd836b076e 0xa1c14983790042 0x21a056c1d9002a)) (q (w 0xeec16982690356 0x8414383b904ce 0x78405680878276 0xb4c1ba4015802a) (w 0xa1c1ab40ad86ee 0xf0c16983c0816b 0x5405a80868177 0x21e143829d002b))) (q (q (w 0xe6c133809f076d 0x21c0e18014813f 0x21e0e280fe802b 0x222028c07f00a1) (w 0x1fe120828705da 0x1fc06ec2870525 0x1a4080821a80ff 0x99c0d3817101b6)) (q (w 0xe5c167807f0722 0xe2c1c9839906f2 0x37400a828703b2 0x97c1a54069810e) (w 0x1fe14382cd02da 0x1fa06dc1550031 0x21c034807f82aa 0x1fc1c6406980f6))))) (q (q (q (q (w 0x1a6043801500d2 0xe941cf83b3042d 0x9dc050407980f2 0xe5c1bc837b0436) (w 0x1fe028838b0726 0x5ac0258139013d 0x3412c807f02aa 0x84028828703b2)) (q (w 0xeb40348087002a 0x12c04f407f80f6 0x1440ec800d0706 0x1a403f8287071e) (w 0x1ec1d68021002a 0x1a4143808280d3 0x5600a838e80ff 0x22204fc0b500d1))) (q (q (w 0x2d614380a1848e 0xb6c09081310639 0x3640b181150616 0xe041bc8269054a) (w 0x1dc1c183bd076a 0x540348287016a 0x27c028808700fe 0x5414381d70042)) (q (w 0x52034c3ad00f6 0x11a00ac0690652 0x8406140478042 0x1de01081ce80d3) (w 0x6d203fc0210365 0x840cb40878042 0x2d60108198813f 0xd22061c0210611)))) (q (q (q (w 0x8402140dd8042 0x38601082d68087 0xb8a07cc0210615 0x841ee40ff8042) (w 0x41601082c88203 0x2f208dc0210289 0x841af40bd8042 0x4e60108146825b)) (q (w 0x65209ec0210299 0x84183413f8042 0x51e01082f6828b 0xba2095c0210255) (w 0x8418241498042 0x57e01081b6829b 0x2fa0bec02106e1 0x8408940bf8042))) (q (q (w 0x65601083608227 0x31a006c0210019 0x24c0a1402180c2 0x65e04981468287) (w 0xef20ccc27f0599 0x4fa0cdc3b905a2 0x27a0d4c18501ce 0xf6407041ab806e)) (q (w 0x39c08d406980d2 0x6ce0ec814a8237 0x7ea0dac2dd0209 0x8920bac1f702ea) (w 0xc5408041b7837a 0x74c02d81ae8373 0x6be087837880b7 0x64a0ddc23b07b5)))))) (q (q (q (q (q (w 0x2fa0c9c2a90372 0xdc05a402f805e 0x27e0cf809e817f 0x1a20dcc10d02dd) (w 0xe3a034c0b9025e 0x32025c04b0082 0xb4c1dd412f8542 0x4be09781c38772)) (q (w 0xb3c1de41c98542 0xb920e6c3bb0397 0x7260e481cf8486 0xe6a017c08f005d) (w 0xa8c1db41c98392 0x8f40d541d3877a 0x6ee0b181ba8357 0x27a05fc23d017d))) (q (q (w 0x8b4042409f845e 0x1161548044810b 0x732012c2770049 0x9cc08941d782ae) (w 0x1d611d80748227 0x64a020c0410351 0x8cc08e4193846a 0x2161398084823b)) (q (w 0x44a022c2350089 0x58c03a411385a6 0x64e13c819280eb 0x72a0d4c03306c9) (w 0x72e1dd800d03ba 0xe5a0f2c1cd0019 0xdb4169836f011e 0xadc0f2408f8172)))) (q (q (q (w 0x3dc0e140b98396 0x2ca0e5c1c9006e 0x5640648055003a 0x1340e681d706e6) (w 0x70c0d181110802 0xcc1b3401d8172 0x72c00e81c901ee 0xdca00ec1c3005a)) (q (w 0x32018c3670062 0x50c1db401d803a 0x55c0148107071e 0x3d40b5816f029e) (w 0x7c419081b2809b 0x104145819d05e2 0xdac09b804c8083 0x7405c81e5075a))) (q (q (w 0xa040e6404d81ee 0x740e4800d0082 0x2e402683ad01ee 0x3dc07a8028801b) (w 0x2640038372803b 0xe3c00e83b7001a 0x13406080b9075a 0xe541698396800f)) (q (w 0xa84003812e801b 0xccc1d782b8800f 0xeb415483b6803b 0x7bc00e83008083) (w 0x8dc08d401d838a 0x15618d8086809b 0x4d4033806305a9 0xcc085815e80c7))))) (q (q (q (q (w 0x21e0f0836a80cf 0x30a059c0e702f9 0x2e613880bd052a 0x41407e821303fd) (w 0xc4418982f90662 0x2f606c8237062e 0x3e410a833103fd 0x8dc05e80b500ea)) (q (w 0xbbc07440b582ee 0x3c404b80950132 0x8ec03a814d00d2 0x6540d8808480d3) (w 0x81c09a802501aa 0xb4c13980e105fe 0x25e13d83b4812b 0x116073804500f1))) (q (q (w 0x12a03cc07d0195 0x3cc10c407d800e 0x2f6085812a8133 0x39c0c283fb028d) (w 0xedc073838e8183 0xa840e640d58652 0xe2206ac0d501d3 0x3c6003838705a6)) (q (w 0x5941da82f30375 0xafc0988381039a 0x35407a80070586 0xae40b58107022a) (w 0x46c20480508237 0xbe066802e80a3 0x1460b682b900a1 0x2ec03280d905f5)))) (q (q (q (w 0x3c4006808f074e 0xc7c1ad80c7015a 0x47c02b80590332 0xafc15e815702b2) (w 0x360a78115000e 0x47c047c05d04cd 0x47c165808e815b 0x1440038157001a)) (q (w 0xbc1b3400d8336 0x4441b9838f06d6 0xbe16182c1020e 0x98c047c2cb04cd) (w 0x16402b80c7005e 0x47c02e80d502b2 0x3a4006800702ae 0x1bc1cd400d80a2))) (q (q (w 0xae4074402f8342 0xeb404980c080a3 0xdac15b81d903ba 0x55c0ac83b7071e) (w 0xbe01780e900a2 0x70a006c00d07d9 0x79a006c00d005e 0x1062017c17700aa)) (q (w 0xca40144055800e 0x73400681c301ea 0x22c0e1400d8542 0x341bc824b04c6) (w 0x43c02a81c28053 0xa600683790052 0x43c0b481c70385 0x156028800d06f2))))))) (q (q (q (q (q (q (w 0xb840a0811500d9 0xeb4049814b064e 0x53c15e81d903ba 0xa41db815906d6) (w 0x341bc82510736 0xa60cc82b700a2 0x341bc82c70385 0x55c1c780550052)) (q (w 0x3da014c19b00a2 0xe02006c029001a 0x67c0334029800e 0x8bc0da825c80a3) (w 0x2741e24055801a 0x75406c800f06b2 0x8ac04b81050292 0x3e00680e70556))) (q (q (w 0xb64059801b0131 0xcb4197809b0002 0x94c108804503ea 0x3407382ab0456) (w 0x26c02681170232 0x35c02281f5065a 0x4140a481d501a6 0xaa411582530422)) (q (w 0x12000c00d01ce 0xe9c0538079067e 0x3c0fc800104fa 0x29407a800703da) (w 0x55c1c74001805a 0xf5c107400f8572 0x76c03b832305ba 0x234051836b03c6)))) (q (q (q (w 0x3240c283bd0546 0xcc1d683670836 0x41c1cd83b70046 0x96c029401b805a) (w 0x53c0aa836b03b6 0xe6c20d802d0036 0x6e1d683bd076e 0xe3c096800106d5)) (q (w 0x41c1d681850036 0xedc111839b0052 0x600683bd0836 0x80c16e818f041d) (w 0xe3c02f81530606 0xdac064808d015e 0xedc1118001014a 0xe6c20d802d020e))) (q (q (w 0x3641f84001877a 0x4c404b83b501f2 0x56c10f816b048e 0x2bc03082a7004e) (w 0x3d405280c90196 0x8c40148163005a 0x6e00680010836 0x1dc0c1808f0439)) (q (w 0x4040238325034e 0xed2013c00d011a 0x324013827b07be 0xa941b581db005a) (w 0x400d83ad01b6 0xcc01b836706e6 0x58c1cd83bd047a 0x609d800f0052))))) (q (q (q (q (w 0xa5a00dc00d0531 0x3412b4027801a 0x11e00682b0808b 0xaca026c00d0569) (w 0x340614053801a 0x16600680b680af 0x10a02ec00d01b9 0x340704043801a)) (q (w 0x19e00680f880bf 0x412036c00d01fd 0x340b8406f801a 0x1e6006814480ef) (w 0x472045c00d0299 0x3403a408d801a 0x23e006819280eb 0x1a204bc00d0171))) (q (q (w 0x3405a4069801a 0xa1c1a08014801b 0x26e06683668133 0x8ac1a7835300d9) (w 0x62c04783b6813b 0xe6a047c3ad0736 0xed411c801305ca 0x28e16582e48027)) (q (w 0xee40c683e7011d 0x5740de81bf0412 0x5ac098801b004e 0xeec165827102a2) (w 0x6e079814f04fe 0xee4067813302b9 0x7cc0ce808f0146 0x9c40de81bf0382)))) (q (q (q (w 0x9e13f83bb0596 0x94013837f0085 0xe3c00c837300ca 0x9fc1dd81e30036) (w 0xa241c08285076a 0x19c1ea805f05fe 0x1b41a98047029e 0x660ec83bd04e2)) (q (w 0x57404b841b0135 0x5b41b9813100ca 0x54c1c7802302d6 0xeec00c81df06d6) (w 0xa141da83bd04fe 0x19c1ea82890702 0xde200cc14f04e2 0x8e1cd801b8352))) (q (q (w 0x106c1f3810f06ce 0x5b40ce80450772 0xa4418982dd03e6 0x1bc13f83bb037a) (w 0x96157814f04e2 0x43c1b3819d0045 0x106c13080238146 0x5b409881130772)) (q (w 0x9fc1dd82cb02d6 0x53c00c8025076a 0xc4c14283b5077a 0x8a00cc27100de) (w 0xb2c13082630346 0xcbc0ba4023876a 0x2541138369019e 0xee40898223041a)))))) (q (q (q (q (q (w 0xe0414283b50046 0xc4c03383310512 0x9b4137804d00de 0x1b41a981d900a6) (w 0x8e13f83bb04e2 0xd9a012c095081d 0x6740d1810f0036 0xe6c165826303e6)) (q (w 0x70401283b90146 0x1340298023037a 0xcc41a983130032 0x9c4033806d00de) (w 0x7641de827f0776 0xa241c08285076a 0x41c000813e8033 0xb2c1308263033a))) (q (q (w 0x61cd837901ca 0x42401a813300c5 0x6ec07e8121024e 0x21419b82f905fe) (w 0x4540bb80010772 0xde4135839b01b2 0x60c0e8818701ca 0xedc10e821f018a)) (q (w 0xa9c15282a3075a 0xa241da83810032 0xeec1658271050a 0xe9a00cc3bd04fe) (w 0x6600c801b850e 0x43c1cd823d06f1 0xa1400940238146 0x661658019004b)))) (q (q (q (w 0x892012c2cb0049 0x81c1ae81f1033a 0x9c402e827f0776 0xc540f58372804f) (w 0x79c1b38335007a 0x60c1bc839b00a2 0x3141248189000a 0xeb41db80b1043a)) (q (w 0x9c15382a50546 0xa1c1da83a7040e 0x9fc1dd82cb050a 0xa40128019077a) (w 0xd9401981ae8033 0xb2c1318261033a 0x1bc189839b06ce 0xa141da402584e2))) (q (q (w 0xb2c13081a3004a 0x9600c83b90146 0x87c06281830001 0xa9c15183b7043a) (w 0xee405183bd0596 0x8c01240018032 0x641dc82cb04c6 0x603e801b0002)) (q (w 0x3a00cc2890095 0x87c0c180e5032e 0x53c04382cb043a 0xeb415b81d90572) (w 0x9aa007c00107fa 0x24c0d38079022a 0xc84194838f0272 0x4c007804100da))))) (q (q (q (q (w 0x7641d68019050a 0xadc04383fd029e 0xb2c13880010572 0x3e03d83a68003) (w 0x4e1da80a904f2 0x741de8099056d 0x418783ad054a 0x6e00082668033)) (q (w 0x101a00ec001053d 0x48c02b837300c2 0x99c0d68115023e 0x19c16d800104d2) (w 0x41ab40238702 0x9e00080a0804b 0xa600080ad04d1 0x100c00280ab0071))) (q (q (w 0x5841d34033807a 0xff412481d2806b 0x416640398032 0x5ec1d3403d84a2) (w 0x1c1c0801304fa 0x412680888027 0x1c0144041800e 0x232022c3290087)) (q (w 0x67409881f3037a 0x81c075813d0252 0xcf402283bd0446 0xd041db822b00ba) (w 0x4c0e783b90002 0xed401c80070096 0x4e1f7803d0082 0x21402a81910115)))) (q (q (q (w 0x36400e8129040e 0xe0413d80670662 0x4c1cd8379047a 0xe9a00ec0070096) (w 0x2140f3817300e2 0x4941f78061040e 0xbfc198801d0262 0x8f4000805f00ce)) (q (w 0x36413d80130736 0x1c02583790702 0x81c030802e803b 0xeec0d383a7018e) (w 0xa841338161015e 0x7400c83fd054e 0xde4009839b0002 0x76003838104f6))) (q (q (w 0x641ab83fd03a5 0x8409340398002 0x9a40148115015e 0x17c17f80d90002) (w 0x9ec00e83b90072 0xe6c1bc823d0702 0x86003804b0026 0x69c1b581db00ed)) (q (w 0xa413383bd01b6 0x1c0258001008a 0x841d680130736 0xee40008357076e) (w 0x1c1c0827b003a 0xef405e8366803b 0x1c02583290066 0xde402180130736))))))))) (q (q (q (q (q (w 0x9c1db82c50772 0x4003801d076a 0x9f400783fe803b 0x74007c0070702) (w 0xed4103802e803b 0x9c1dd80650772 0x69c15083a7004a 0xa8c1338161076e)) (q (w 0x400c83fd077a 0xde4009839b0702 0x8600e8373000e 0x8840c181eb0069) (w 0x39411e806f0626 0xdc01383b500ea 0x4c1cd801d06e6 0xe04010804b06f2))) (q (q (w 0x1840384025800e 0x40b9817900d2 0x741b980370702 0x841bc80130736) (w 0x1c01383b50422 0x4c1cd8177074e 0xa60038027076a 0x67412a82650771)) (q (w 0x19c19881fd0356 0x36411e806f0626 0xdc1c0808b020e 0x4c1cd801d06e6) (w 0x1c02583790042 0xa401283ac805f 0x1c01383b5005e 0x2441fa836a804b)))) (q (q (q (w 0xca41de8161075a 0xbac08383a7071e 0xe0406c808b001a 0xbe400e8373006e) (w 0x84036832100be 0x1c0258379047a 0x941db80130736 0x5b40aa802a801b)) (q (w 0x41c085838f06ce 0x2407d82eb0006 0xdc06880df0402 0x17c17c801d06e6) (w 0xe6c1bc823d0042 0x941db804b0026 0x341da82c50772 0xd2004c001000e))) (q (q (w 0xeb40f981bd00b2 0x6ac05f819d030a 0xed4004820502e6 0xc4c01283b7001a) (w 0xe04000802100de 0xe6c00e8373047a 0x1c02583790026 0x3600781670013)) (q (w 0x40c015815501dd 0x3c004810d0672 0x7cc18681b6803b 0xd9c0d2819f013e) (w 0x5c008800b003a 0x3c0b981810006 0xeec10382530422 0x8d400683b500f6))))) (q (q (q (q (w 0xd2a001c0130736 0x2e1298013034a 0x1401d801f01c5 0x1c403580730102) (w 0xc00581b9021a 0x3c00480070002 0x3c02780088007 0x1400183b8800b)) (q (w 0xc04183b68007 0xe00780090002 0x3c00480010105 0x4c1fe80148017) (w 0xef4151809c801b 0xce40ec814f001a 0xfac0e2803103de 0x4c1cd80070096))) (q (q (w 0x141dc800f0012 0x2c1db8003005a 0xff404181d28007 0x3c00480010032) (w 0x4127817e8017 0xc00780090026 0xdcc030803e801b 0x7cc0de805900fe)) (q (w 0x141dc804906ce 0x19c18c80090702 0xed41b2819d02ee 0xc4c1cd83a7001a) (w 0x1c025800b00de 0x4c00180ed001e 0x8c187400d8002 0x1c02581b90262)))) (q (w 0x3b41d3800f0012 0x2c00080130006 0x7c402d801a8003 0x401881a50192) (w 0x1400180130736 0xd005a 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1779004 : (runProg 5 (evenMask 217) (s1779004,get4 s1779004 0) p1779004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h57 h76 h95 h96 h97 h111 h112 h114 h125 h128
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u112 (R u96 (R u76 Z822 76) 96) 112)
  have u18 := Z883
  have u82 := Z884
  have u84 := (R u114 (R u82 Z909 82) 114)
  have u86 := (R u114 (R u82 Z912 82) 114)
  have u90 := (R u114 (R u82 Z914 82) 114)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u114 (R u98 Z1737 98) 114)
  have u102 := (R u114 (R u98 Z1740 98) 114)
  have u106 := (R u114 (R u98 Z1742 98) 114)
  have u50 := (R u114 Z2541 114)
  have u113 := (R u114 (R u98 (R u82 Z2577 82) 98) 114)
  have u116 := (R u114 (R u98 (R u82 Z2583 82) 98) 114)
  have u118 := (R u114 (R u98 (R u82 Z2586 82) 98) 114)
  have u122 := (R u114 (R u98 (R u82 Z2587 82) 98) 114)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u114 Z4002 114)
  have u81 := (R u114 Z4004 114)
  have u33 := (R u114 Z4088 114)
  have u121 := (R u114 (R Z4148 u57 57) 114)
  have good : Claims4 f s1779004 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z2641 u113 113) u116 116),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u76 Z599 76),(R u127 Z3049 127),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1161,Z3591,Z1161,Z1161⟩,⟨(R (R Z1795 u97 97) u100 100),(R u114 Z4043 114),(R (R Z1795 u97 97) u100 100),(R (R Z1795 u97 97) u100 100)⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z2751 u113 113) u118 118) u125 125),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z646,(R (R (R Z3123 u116 116) u122 122) u128 128),Z646,Z646⟩,⟨Z1363,Z3735,Z1363,Z1363⟩,⟨(R u112 Z2045 112),Z4110,(R u112 Z2045 112),(R u112 Z2045 112)⟩⟩,⟨⟨Z340,(R u127 Z2837 127),Z340,Z340⟩,⟨Z749,(R u63 Z3234 63),Z749,Z749⟩,⟨Z1470,Z3829,Z1470,Z1470⟩,⟨Z2231,Z4154,Z2231,Z2231⟩⟩,⟨⟨Z512,(R (R (R Z2906 u116 116) u118 118) u128 128),Z512,Z512⟩,⟨(R (R Z966 u81 81) u84 84),Z3339,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u63 Z1569 63),Z3885,(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R u112 Z2371 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2655,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u76 Z616 76) u80 80),(R u127 (R u121 Z3057 121) 127),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1186,Z3620,Z1186,Z1186⟩,⟨Z1898,Z4048,Z1898,Z1898⟩⟩,⟨⟨(R u65 Z239 65),Z2806,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z657,(R u63 Z3138 63),Z657,Z657⟩,⟨(R Z1389 u95 95),Z3756,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u121 Z2102 121),Z4118,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩,⟨⟨Z385,(R u127 Z2846 127),Z385,Z385⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u63 Z3247 63),(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3860,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2276,Z4160,Z2276,Z2276⟩⟩,⟨⟨(R u76 Z539 76),(R (R (R u121 (R Z2960 u113 113) 121) u122 122) u125 125),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R Z1048 u17 17),Z3467,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u96 Z1643 96),Z3951,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u63 Z2398 63)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2700,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z622,Z3085,Z622,Z622⟩,⟨(R u96 Z1228 96),Z3683,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z1965,Z4059,Z1965,Z1965⟩⟩,⟨⟨Z309,(R u63 Z2815 63),Z309,Z309⟩,⟨Z663,Z3198,Z663,Z663⟩,⟨Z1394,Z3787,Z1394,Z1394⟩,⟨Z2179,Z4128,Z2179,Z2179⟩⟩,⟨⟨(R u65 Z437 65),(R u127 Z2852 127),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z917,(R u63 Z3266 63),Z917,Z917⟩,⟨Z1507,Z3873,Z1507,Z1507⟩,⟨Z2307,Z4167,Z2307,Z2307⟩⟩,⟨⟨(R u76 Z545 76),Z3018,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u18 Z1077 18),Z3538,(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3969,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),Z2724,(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨Z634,Z3094,Z634,Z634⟩,⟨Z1247,Z3719,Z1247,Z1247⟩,⟨Z1984,Z4064,Z1984,Z1984⟩⟩,⟨⟨Z328,(R u63 Z2823 63),Z328,Z328⟩,⟨Z724,(R (R (R (R Z3225 u118 118) u122 122) u125 125) u128 128),Z724,Z724⟩,⟨(R u96 (R u76 Z1439 76) 96),Z3803,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R Z2219 u111 111),(R u114 Z4146 114),(R Z2219 u111 111),(R Z2219 u111 111)⟩⟩,⟨⟨(R u65 Z449 65),Z2881,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z935,Z3328,Z935,Z935⟩,⟨(R u96 Z1542 96),Z3881,(R u96 Z1542 96),(R u96 Z1542 96)⟩,Z2329⟩,⟨⟨Z551,(R u63 Z3035 63),Z551,Z551⟩,⟨Z1153,Z3543,Z1153,Z1153⟩,⟨Z1765,(R u114 Z4027 114),Z1765,Z1765⟩,Z2594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z2642 u113 113) u116 116),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u76 Z601 76),(R u127 Z3050 127),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R Z1176 u95 95),Z3594,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1852,Z4044,Z1852,Z1852⟩⟩,⟨⟨(R u65 Z232 65),Z2755,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z647,(R u63 Z3126 63),Z647,Z647⟩,⟨Z1364,Z3738,Z1364,Z1364⟩,⟨(R u112 Z2057 112),Z4112,(R u112 Z2057 112),(R u112 Z2057 112)⟩⟩,⟨⟨Z341,(R u127 Z2840 127),Z341,Z341⟩,⟨Z750,(R u63 Z3236 63),Z750,Z750⟩,⟨Z1471,Z3830,Z1471,Z1471⟩,⟨(R u112 Z2255 112),Z4156,(R u112 Z2255 112),(R u112 Z2255 112)⟩⟩,⟨⟨Z528,(R (R (R Z2907 u116 116) u118 118) u128 128),Z528,Z528⟩,⟨(R (R Z967 u81 81) u84 84),Z3341,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u63 Z1571 63),Z3886,(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R (R Z2380 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2656,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u76 Z617 76) u80 80),(R u127 Z3061 127),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1192,Z3641,Z1192,Z1192⟩,⟨(R (R Z1900 u97 97) u102 102),Z4053,(R (R Z1900 u97 97) u102 102),(R (R Z1900 u97 97) u102 102)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u86 86) u102 102),(R u63 Z2808 63),(R (R (R Z298 u66 66) u86 86) u102 102),(R (R (R Z298 u66 66) u86 86) u102 102)⟩,⟨Z658,(R u63 Z3139 63),Z658,Z658⟩,⟨(R Z1390 u95 95),Z3763,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u121 Z2106 121),Z4122,(R u121 Z2106 121),(R u121 Z2106 121)⟩⟩,⟨⟨(R Z400 u80 80),(R u127 Z2847 127),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u127 Z3257 127),(R (R (R Z775 u80 80) u95 95) u111 111),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3861,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2297,Z4161,Z2297,Z2297⟩⟩,⟨⟨(R u76 Z542 76),(R (R (R u121 (R Z2963 u113 113) 121) u122 122) u125 125),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1064,Z3488,Z1064,Z1064⟩,⟨(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R u114 Z3954 114),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128)⟩,(R u63 Z2399 63)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2718,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z628,Z3086,Z628,Z628⟩,⟨(R (R Z1231 u84 84) u86 86),Z3684,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z1979,Z4060,Z1979,Z1979⟩⟩,⟨⟨Z310,(R u63 Z2817 63),Z310,Z310⟩,⟨Z669,Z3200,Z669,Z669⟩,⟨Z1398,Z3789,Z1398,Z1398⟩,⟨Z2195,Z4132,Z2195,Z2195⟩⟩,⟨⟨(R u65 Z440 65),Z2859,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z922,(R u63 Z3269 63),Z922,Z922⟩,⟨Z1510,Z3874,Z1510,Z1510⟩,Z2309⟩,⟨⟨(R u76 Z547 76),(R u63 Z3023 63),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u18 Z1094 18),Z3539,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z1746,(R u114 Z3974 114),Z1746,Z1746⟩,(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z2726,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z637,Z3096,Z637,Z637⟩,⟨(R u121 Z1274 121),Z3721,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1994,(R u114 Z4107 114),Z1994,Z1994⟩⟩,⟨⟨Z329,(R u63 Z2824 63),Z329,Z329⟩,⟨Z725,(R (R (R Z3227 u118 118) u125 125) u128 128),Z725,Z725⟩,⟨Z1447,Z3806,Z1447,Z1447⟩,⟨(R Z2221 u111 111),(R u114 Z4150 114),(R Z2221 u111 111),(R Z2221 u111 111)⟩⟩,⟨⟨(R u65 Z450 65),Z2883,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z961,Z3333,Z961,Z961⟩,⟨(R (R Z1551 u86 86) u90 90),Z3882,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,Z2339⟩,⟨⟨Z555,(R u63 Z3036 63),Z555,Z555⟩,⟨Z1154,Z3574,Z1154,Z1154⟩,⟨Z1789,Z4034,Z1789,Z1789⟩,Z2615⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z2644 u113 113) u116 116),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R (R u76 Z612 76) u80 80),(R u127 (R u121 Z3055 121) 127),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R Z1179 u95 95),Z3595,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z1866,Z4045,Z1866,Z1866⟩⟩,⟨⟨(R u65 Z233 65),Z2767,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z648,(R u63 Z3127 63),Z648,Z648⟩,⟨Z1366,Z3739,Z1366,Z1366⟩,⟨(R (R Z2060 u100 100) u102 102),Z4113,(R (R Z2060 u100 100) u102 102),(R (R Z2060 u100 100) u102 102)⟩⟩,⟨⟨Z343,(R u127 Z2841 127),Z343,Z343⟩,⟨(R (R Z771 u80 80) u95 95),(R u63 Z3243 63),(R (R Z771 u80 80) u95 95),(R (R Z771 u80 80) u95 95)⟩,⟨Z1473,Z3858,Z1473,Z1473⟩,⟨(R u112 (R u76 Z2256 76) 112),Z4157,(R u112 (R u76 Z2256 76) 112),(R u112 (R u76 Z2256 76) 112)⟩⟩,⟨⟨Z531,(R (R (R Z2911 u116 116) u118 118) u128 128),Z531,Z531⟩,⟨Z1023,Z3464,Z1023,Z1023⟩,⟨(R u63 Z1572 63),Z3897,(R u63 Z1572 63),(R u63 Z1572 63)⟩,(R u63 Z2394 63)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2664,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z618,(R u127 Z3062 127),Z618,Z618⟩,⟨(R u96 Z1216 96),Z3680,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u34 Z1917 34),Z4055,(R u34 Z1917 34),(R u34 Z1917 34)⟩⟩,⟨⟨Z300,(R u63 Z2811 63),Z300,Z300⟩,⟨Z659,(R u63 Z3140 63),Z659,Z659⟩,⟨(R Z1392 u95 95),Z3773,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u121 Z2109 121),(R u114 Z4126 114),(R u121 Z2109 121),(R u121 Z2109 121)⟩⟩,⟨⟨(R Z403 u80 80),(R u127 Z2849 127),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z779,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127) u128 128),Z779,Z779⟩,⟨(R (R Z1497 u95 95) u125 125),Z3862,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2299,Z4163,Z2299,Z2299⟩⟩,⟨⟨(R u76 Z543 76),Z2977,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R (R Z1070 u81 81) u86 86),Z3496,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z3957,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128)⟩,(R u63 Z2401 63)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2719,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z631,Z3092,Z631,Z631⟩,⟨Z1235,Z3686,Z1235,Z1235⟩,⟨Z1982,Z4061,Z1982,Z1982⟩⟩,⟨⟨Z316,(R u63 Z2820 63),Z316,Z316⟩,⟨Z703,Z3201,Z703,Z703⟩,⟨Z1403,Z3791,Z1403,Z1403⟩,⟨Z2196,(R u114 Z4142 114),Z2196,Z2196⟩⟩,⟨⟨(R u65 Z443 65),Z2878,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z926,Z3317,Z926,Z926⟩,⟨(R u96 Z1529 96),Z3875,(R u96 Z1529 96),(R u96 Z1529 96)⟩,(R (R Z2325 u111 111) u125 125)⟩,⟨⟨(R u76 Z548 76),(R u63 Z3024 63),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1129,Z3540,Z1129,Z1129⟩,⟨Z1754,Z3977,Z1754,Z1754⟩,(R (R (R (R Z2512 u17 17) u33 33) u50 50) u57 57)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R Z2747 u113 113) u118 118) u125 125),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z638,(R (R (R Z3118 u116 116) u122 122) u128 128),Z638,Z638⟩,⟨(R u121 Z1277 121),Z3722,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2011,Z4108,Z2011,Z2011⟩⟩,⟨⟨Z331,(R u63 Z2826 63),Z331,Z331⟩,⟨Z747,(R u63 Z3232 63),Z747,Z747⟩,⟨Z1455,Z3826,Z1455,Z1455⟩,⟨Z2223,(R u114 Z4152 114),Z2223,Z2223⟩⟩,⟨⟨(R u65 Z452 65),Z2884,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z963,Z3335,Z963,Z963⟩,⟨(R u63 Z1566 63),Z3883,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u112 Z2358 112)⟩,⟨⟨Z556,(R u63 Z3037 63),Z556,Z556⟩,⟨Z1155,Z3575,Z1155,Z1155⟩,⟨Z1792,Z4038,Z1792,Z1792⟩,Z2619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z2652,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u76 Z614 76) u80 80),(R u127 (R u121 Z3056 121) 127),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1182,Z3596,Z1182,Z1182⟩,⟨Z1892,Z4046,Z1892,Z1892⟩⟩,⟨⟨(R u65 Z237 65),Z2768,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z656,(R u63 Z3128 63),Z656,Z656⟩,⟨Z1367,Z3741,Z1367,Z1367⟩,⟨Z2064,(R u114 Z4117 114),Z2064,Z2064⟩⟩,⟨⟨Z344,(R u127 Z2843 127),Z344,Z344⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u63 Z3245 63),(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨Z1479,Z3859,Z1479,Z1479⟩,⟨(R u112 (R u76 Z2268 76) 112),Z4158,(R u112 (R u76 Z2268 76) 112),(R u112 (R u76 Z2268 76) 112)⟩⟩,⟨⟨Z532,(R (R (R u121 (R Z2959 u113 113) 121) u122 122) u125 125),Z532,Z532⟩,⟨Z1038,Z3465,Z1038,Z1038⟩,⟨(R u63 Z1573 63),(R u114 Z3911 114),(R u63 Z1573 63),(R u63 Z1573 63)⟩,(R u63 Z2396 63)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2665,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z621,(R u127 Z3063 127),Z621,Z621⟩,⟨(R u96 Z1217 96),Z3682,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z1962,(R u114 Z4058 114),Z1962,Z1962⟩⟩,⟨⟨Z308,(R u63 Z2814 63),Z308,Z308⟩,⟨Z660,Z3195,Z660,Z660⟩,⟨(R Z1393 u95 95),Z3774,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z2112 u97 97) u106 106),Z4127,(R (R Z2112 u97 97) u106 106),(R (R Z2112 u97 97) u106 106)⟩⟩,⟨⟨(R u65 Z434 65),(R u127 Z2850 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u63 Z3265 63),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1500,Z3866,Z1500,Z1500⟩,⟨Z2300,Z4164,Z2300,Z2300⟩⟩,⟨⟨(R u76 Z544 76),Z2978,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R (R Z1074 u81 81) u86 86),Z3524,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z3959,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128)⟩,(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2722,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z633,Z3093,Z633,Z633⟩,⟨Z1236,Z3688,Z1236,Z1236⟩,⟨Z1983,Z4063,Z1983,Z1983⟩⟩,⟨⟨Z320,(R u63 Z2821 63),Z320,Z320⟩,⟨Z716,(R (R (R (R Z3224 u118 118) u122 122) u125 125) u128 128),Z716,Z716⟩,⟨(R u96 (R u76 Z1426 76) 96),Z3792,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R Z2217 u111 111),(R u114 Z4144 114),(R Z2217 u111 111),(R Z2217 u111 111)⟩⟩,⟨⟨(R u65 Z446 65),Z2880,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z934,Z3325,Z934,Z934⟩,⟨(R u96 Z1530 96),Z3880,(R u96 Z1530 96),(R u96 Z1530 96)⟩,(R (R Z2328 u111 111) u125 125)⟩,⟨⟨Z550,(R u63 Z3025 63),Z550,Z550⟩,⟨Z1151,Z3542,Z1151,Z1151⟩,⟨Z1763,Z3979,Z1763,Z1763⟩,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u57 57)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z2748 u113 113) u118 118) u125 125),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z645,(R (R (R Z3119 u116 116) u122 122) u128 128),Z645,Z645⟩,⟨(R (R Z1282 u81 81) u90 90),Z3733,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2021,Z4109,Z2021,Z2021⟩⟩,⟨⟨Z334,(R u127 Z2834 127),Z334,Z334⟩,⟨Z748,(R u63 Z3233 63),Z748,Z748⟩,⟨Z1469,Z3828,Z1469,Z1469⟩,⟨Z2226,Z4153,Z2226,Z2226⟩⟩,⟨⟨(R (R (R Z510 u66 66) u90 90) u106 106),Z2895,(R (R (R Z510 u66 66) u90 90) u106 106),(R (R (R Z510 u66 66) u90 90) u106 106)⟩,⟨(R (R Z964 u81 81) u84 84),Z3337,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u63 Z1568 63),Z3884,(R u63 Z1568 63),(R u63 Z1568 63)⟩,(R u112 Z2359 112)⟩,⟨⟨Z557,(R u127 (R u121 Z3045 121) 127),Z557,Z557⟩,⟨Z1158,Z3579,Z1158,Z1158⟩,⟨(R (R Z1794 u97 97) u100 100),Z4040,(R (R Z1794 u97 97) u100 100),(R (R Z1794 u97 97) u100 100)⟩,Z2620⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1779004 ok1779004)
