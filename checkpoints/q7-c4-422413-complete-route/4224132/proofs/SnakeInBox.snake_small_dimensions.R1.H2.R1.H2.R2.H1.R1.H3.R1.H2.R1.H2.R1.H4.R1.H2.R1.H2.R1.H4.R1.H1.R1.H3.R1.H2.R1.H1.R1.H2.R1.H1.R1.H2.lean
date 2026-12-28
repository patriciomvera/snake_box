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
private def s2387196 : Store4 := (node (node (node (node (node (lf 90119) (lf 15906250925) (lf 53332287348761) (lf 100065222246416)) (node (lf 1187857) (lf 12148170901) (lf 136904835915945) (lf 11677319203)) (node (lf 119309428007061) (lf 35738222010417) (lf 1711436585662906428) (lf 933946)) (node (lf 1466531) (lf 5436448781) (lf 3522881) (lf 1876092))) (node (node (lf 4764917767) (lf 96218677297294) (lf 1117012018828214424) (lf 10200793112)) (node (lf 1543675923) (lf 101167352135846) (lf 16175177933) (lf 15436374118)) (node (lf 50031738740763) (lf 680003) (lf 3195149) (lf 737347)) (node (lf 56628003266567) (lf 53331750412365) (lf 3457359) (lf 56628003266567))) (node (node (lf 900812294652502150) (lf 62126769446929) (lf 14832795804) (lf 10201481240)) (node (lf 10182981059645553156114) (lf 136902151184567) (lf 64329148424243) (lf 11677728814)) (node (lf 1288047087694594070) (lf 118210990497927) (lf 3440927) (lf 14362034262)) (node (lf 7046897705) (lf 63228026200147) (lf 3211625) (lf 7046897705))) (node (node (lf 112709673787531) (lf 7084346957107568115856) (lf 7047274535) (lf 1335326)) (node (lf 118209782145171) (lf 1414162721943142426) (lf 843831) (lf 15369420854)) (node (lf 53330676293661) (lf 15638077641) (lf 3506479) (lf 1015898)) (node (lf 10994466657705893576714) (lf 16443416725) (lf 3277175) (lf 10994466657705893576714)))) (node (node (node (lf 1138823) (lf 8707709976289488486540) (lf 66526963769417) (lf 9664315408)) (node (lf 97316511015053) (lf 16443187381) (lf 9150634525732254580904) (lf 475171)) (node (lf 7969822186296669536392) (lf 1441187618644951072) (lf 3227907) (lf 12885540928)) (node (lf 368681) (lf 14832771277) (lf 3227973) (lf 15436054630))) (node (node (lf 10134610055) (lf 62125695688749) (lf 1558296054712647706) (lf 100065759117336)) (node (lf 3422740499) (lf 1515577) (lf 1974385) (lf 1335410)) (node (lf 85837127663781805736280084) (lf 1679561) (lf 3522833) (lf 933955)) (node (lf 100616656707719) (lf 53331750412305) (lf 3277145) (lf 100616656707719))) (node (node (lf 5033271307) (lf 106114751783081) (lf 1585320401323098144) (lf 10940022812)) (node (lf 117110136316053) (lf 106115288703129) (lf 68727597867061) (lf 131953073193006)) (node (lf 1318945) (lf 5436416071) (lf 3178789) (lf 126458199326806)) (node (lf 11342766217) (lf 14228807826) (lf 3309933) (lf 11342766217))) (node (node (lf 1171471) (lf 63225878437907) (lf 128108608413863) (lf 12885426206)) (node (lf 31337759301641) (lf 68723839311931) (lf 8121131097) (lf 136351656640566)) (node (lf 88521223381137) (lf 15638012041) (lf 3359035) (lf 16107044960)) (node (lf 11611234443) (lf 5839151127) (lf 3219847) (lf 11611234443)))) (node (node (node (lf 1335435) (lf 1360112928808026126) (lf 136903762043093) (lf 9664503824)) (node (lf 114910844690577) (lf 1499191) (lf 1859787) (lf 548899)) (node (lf 17044376608779) (lf 106115288670369) (lf 3350935) (lf 15369502784)) (node (lf 1482921) (lf 14832738445) (lf 3162439) (lf 16643981426))) (node (node (lf 13355901063) (lf 35737416622097) (lf 53332555817045) (lf 10201186328)) (node (lf 10403111059) (lf 35737953443865) (lf 1657386792259289136) (lf 1335420)) (node (lf 6936696433977169445004) (lf 1876173) (lf 3277079) (lf 786510)) (node (lf 127005338427527) (lf 62128917192721) (lf 3375457) (lf 127005338427527))) (node (node (lf 9597722763) (lf 132503030849681) (lf 860261) (lf 10469621788)) (node (lf 17044108140551) (lf 136902151184553) (lf 991347) (lf 12214288438)) (node (lf 18144022437905) (lf 5973352521) (lf 3309861) (lf 14362312790)) (node (lf 15637815465) (lf 7852433429) (lf 3408241) (lf 15637815465))) (node (node (lf 25840603750411) (lf 1482805) (lf 1908841) (lf 737310)) (node (lf 84628054144109948558278664) (lf 68723839311917) (lf 8120901689) (lf 639034)) (node (lf 88521156264080) (lf 12175202411205714526218) (lf 3277117) (lf 15436914790)) (node (lf 7315365933) (lf 118761685926038) (lf 3506557) (lf 7315365933)))) (node (node (node (lf 4764803079) (lf 96768768688294) (lf 136903762043033) (lf 9664610320)) (node (lf 7674638256168252850316) (lf 3691405335) (lf 68727060930637) (lf 14362632278)) (node (lf 32437673615379) (lf 106115489988768) (lf 3383707) (lf 136352327729216)) (node (lf 1876149) (lf 1504246261309063182) (lf 3162443) (lf 1876149))) (node (node (lf 84122371432583) (lf 62126769446957) (lf 68725718605853) (lf 10201374744)) (node (lf 14161240211) (lf 101717107974297) (lf 132506990543024) (lf 11677491246)) (node (lf 8117414157133615890572) (lf 56630151028807) (lf 3490077) (lf 16107044942)) (node (lf 8486322021408760414342) (lf 114912656949392) (lf 3490145) (lf 8486322021408760414342))) (node (node (lf 9887797121270329483274) (lf 106114751733905) (lf 1908965) (lf 131951865233436)) (node (lf 118207768879251) (lf 33539064422427) (lf 942183) (lf 117659958689846)) (node (lf 53328528793617) (lf 14564270279) (lf 3244331) (lf 15435874394)) (node (lf 8560118009301034123400) (lf 14832836821) (lf 3539313) (lf 8560118009301034123400))) (node (node (lf 43433863667727) (lf 4094074901) (lf 136905372803303) (lf 16107044894)) (node (lf 101715094462613) (lf 106115557073053) (lf 136905573990584) (lf 827450)) (node (lf 352291) (lf 5436448843) (lf 3408193) (lf 1876082)) (node (lf 11611234445) (lf 1777753) (lf 9663922192) (lf 11611234445))))) (node (node (node (node (lf 286727) (lf 12684992653) (lf 66526426882073) (lf 9664151568)) (node (lf 82209907356971112272592904) (lf 16443154611) (lf 136905372803273) (lf 11678277678)) (node (lf 6789122479188201341064) (lf 1441187618913452080) (lf 1711436585126035516) (lf 16643981370)) (node (lf 1859747) (lf 7315628109) (lf 3547567) (lf 131956831289446))) (node (node (lf 9597689991) (lf 1450033) (lf 51133398212635) (lf 10200834072)) (node (lf 1812111379) (lf 101167352135830) (lf 16175177901) (lf 16107044899)) (node (lf 1286173) (lf 598083) (lf 3244301) (lf 786499)) (node (lf 88859811120682653817520134) (lf 62127843434573) (lf 3539279) (lf 88859811120682653817520134))) (node (node (lf 1138699) (lf 106114751783085) (lf 14832730268) (lf 136349643374616)) (node (lf 86321931657363) (lf 101717107875993) (lf 7718199347) (lf 11677769774)) (node (lf 1288047087694594062) (lf 127008023044231) (lf 3473695) (lf 14362083414)) (node (lf 7046766601) (lf 63228026183699) (lf 3309929) (lf 7046766601))) (node (node (lf 95118293082253) (lf 8855234388183685070992) (lf 6912794663) (lf 11677319198)) (node (lf 118209782145159) (lf 1548349) (lf 712759) (lf 126456051843126)) (node (lf 53328528744465) (lf 14027399305) (lf 3522863) (lf 827488)) (node (lf 10994520700901422022666) (lf 1761367) (lf 3309943) (lf 10994520700901422022666)))) (node (node (node (lf 1204359) (lf 1433647) (lf 53332287234073) (lf 117657408552976)) (node (lf 114909770817679) (lf 16443220149) (lf 9150666052578913616040) (lf 1335354)) (node (lf 7969822190145161576584) (lf 106115557171377) (lf 3260675) (lf 117660629778496)) (node (lf 10773348927599370633250) (lf 15906513101) (lf 3260741) (lf 16107061360))) (node (node (lf 11208351879) (lf 35737416622121) (lf 1558296054712582170) (lf 10201022488)) (node (lf 82814444134824463330082835) (lf 35737953558553) (lf 1657386792527921232) (lf 16643981347)) (node (lf 85837127663781805736280076) (lf 1745097) (lf 3424531) (lf 16643981379)) (node (lf 127005875314855) (lf 62127843434513) (lf 3359067) (lf 127005875314855))) (node (node (lf 1812062219) (lf 132503030849705) (lf 1585320401323032608) (lf 100066027552796)) (node (lf 954862087250813074) (lf 136902151184565) (lf 112434528969722038816768052) (lf 11677876270)) (node (lf 18144022470673) (lf 5973286983) (lf 3195173) (lf 131955757547606)) (node (lf 15637749927) (lf 5704933397) (lf 3342701) (lf 15637749927))) (node (node (lf 25840603766799) (lf 92487031301390908245950482) (lf 127558852821158) (lf 548894)) (node (lf 48932092846103) (lf 68723570860085) (lf 8121131065) (lf 12214829110)) (node (lf 106113677893785) (lf 1663051) (lf 3391803) (lf 933984)) (node (lf 11745452171) (lf 5839052823) (lf 3375485) (lf 11745452171)))) (node (node (node (lf 1335443) (lf 97318524477583) (lf 119311441764505) (lf 15369109520)) (node (lf 6493974569610265067656) (lf 3825655859) (lf 1859755) (lf 639011)) (node (lf 32437673631771) (lf 869298094524989600) (lf 3482023) (lf 126456722931776)) (node (lf 1876137) (lf 15906480269) (lf 3211591) (lf 1015922))) (node (node (lf 13356032135) (lf 62126769446959) (lf 53332555817037) (lf 117657945423896)) (node (lf 12013723795) (lf 66524816023577) (lf 132507057856689) (lf 100067235512366)) (node (lf 8117288054694580748428) (lf 1876181) (lf 3424537) (lf 827470)) (node (lf 127005875298439) (lf 132505178579089) (lf 3408225) (lf 127005875298439))) (node (node (lf 10403045515) (lf 106114751766673) (lf 893029) (lf 117658213859356)) (node (lf 30238650343447) (lf 136902151184537) (lf 991335) (lf 105565330604086)) (node (lf 35736342749209) (lf 7047159881) (lf 3326245) (lf 786522)) (node (lf 12416524425) (lf 14564368595) (lf 3457393) (lf 12416524425))) (node (node (lf 43432789794827) (lf 7852171315) (lf 62129454243913) (lf 786462)) (node (lf 84628054252200188107210772) (lf 68723839311901) (lf 136904835801273) (lf 14362001466)) (node (lf 105563922071704) (lf 12175256454401242972170) (lf 3326269) (lf 16107044965)) (node (lf 7315234829) (lf 972895731106496662) (lf 3383707) (lf 7315234829)))) (node (node (node (lf 1543626759) (lf 792729753094504590) (lf 136903762026649) (lf 136349106503696)) (node (lf 7674638256168252850312) (lf 3691307031) (lf 68727060930605) (lf 737315)) (node (lf 50029859659795) (lf 106115221553312) (lf 3178761) (lf 12885917760)) (node (lf 1026919682631073954) (lf 1504246261309030414) (lf 3244363) (lf 1026919682631073954))) (node (node (lf 92919001391241) (lf 62125695672337) (lf 68725987057749) (lf 15369175064)) (node (lf 14161436819) (lf 136901614297269) (lf 132506722107568) (lf 11677581358)) (node (lf 18144022454287) (lf 43435608825863) (lf 3522845) (lf 933966)) (node (lf 1384489) (lf 131955422757008) (lf 3514795) (lf 1384489))) (node (node (lf 9887797121271134789642) (lf 132504104607913) (lf 1941733) (lf 10469916700)) (node (lf 100615582834823) (lf 1414163272303001642) (lf 942167) (lf 12214550582)) (node (lf 53330676293663) (lf 15638012103) (lf 3309867) (lf 16107044954)) (node (lf 1400875) (lf 16443449557) (lf 3309941) (lf 1400875))) (node (node (lf 96216999387275) (lf 7852236853) (lf 132506789404873) (lf 933918)) (node (lf 119307817394327) (lf 105565801316524) (lf 136904768684216) (lf 1876026)) (node (lf 417827) (lf 6241755211) (lf 3440961) (lf 16643981413)) (node (lf 15906218155) (lf 53332287348821) (lf 9663963152) (lf 15906218155))))) (node (node (node (node (lf 548871) (lf 15906349229) (lf 66526963769429) (lf 105562780467216)) (node (lf 82209907429036952849072140) (lf 12685090997) (lf 136905372803241) (lf 12214255651)) (node (lf 7969714099905612644488) (lf 1441187618913452064) (lf 3162371) (lf 1015866)) (node (lf 368675) (lf 7315496973) (lf 3178821) (lf 15435972710))) (node (node (lf 11208302727) (lf 35737416622125) (lf 50033349713947) (lf 10939990040)) (node (lf 3422724115) (lf 101167352037526) (lf 15906480301) (lf 16107462768)) (node (lf 33537051025429) (lf 630857) (lf 3326221) (lf 15435874371)) (node (lf 100617059377319) (lf 53331750412361) (lf 3178841) (lf 100617059377319))) (node (node (lf 1006739467) (lf 97318524526737) (lf 53332555800657) (lf 10201563160)) (node (lf 99516339658901) (lf 136901614297257) (lf 2007157) (lf 15369355310)) (node (lf 1288047087694561294) (lf 117661167575174) (lf 3490079) (lf 14362124374)) (node (lf 11879653543) (lf 118211795902611) (lf 3342697) (lf 11879653543))) (node (node (lf 112710479126669) (lf 8855301943827363070096) (lf 128108608643271) (lf 12214255646)) (node (lf 963853893275631750) (lf 35738222026797) (lf 13798705061769037660214) (lf 131953610063926)) (node (lf 53330676293657) (lf 15638143177) (lf 3326259) (lf 1876064)) (node (lf 96218878664843) (lf 5973401683) (lf 3449251) (lf 96218878664843)))) (node (node (node (lf 1335431) (lf 1360113478899417102) (lf 66526963769369) (lf 9664413712)) (node (lf 114910844559503) (lf 16443154581) (lf 1941731) (lf 12885426211)) (node (lf 7969822190145161560200) (lf 106115557171361) (lf 3293443) (lf 12885639232)) (node (lf 1482915) (lf 14027432077) (lf 3293509) (lf 136355548954736))) (node (node (lf 13355835527) (lf 26941189333009) (lf 1558295504352788506) (lf 105563317338136)) (node (lf 12013707411) (lf 35737953542169) (lf 1657386792527921200) (lf 16644333688)) (node (lf 103914386137229) (lf 1876169) (lf 3277077) (lf 14362001486)) (node (lf 100617059360903) (lf 62128917192781) (lf 3391835) (lf 100617059360903))) (node (node (lf 2885902347) (lf 106114751783057) (lf 1585320401054597152) (lf 10469457948)) (node (lf 1237015) (lf 136901614280857) (lf 136905641074869) (lf 136351119769646)) (node (lf 35736342749213) (lf 7047028807) (lf 3227941) (lf 14362230870)) (node (lf 12416589993) (lf 6241853525) (lf 3285391) (lf 12416589993))) (node (node (lf 43432789811215) (lf 100617462112403) (lf 127558852591782) (lf 639006)) (node (lf 48932092846089) (lf 68723570860061) (lf 8121032793) (lf 12885426234)) (node (lf 106113677893777) (lf 50033081294923) (lf 3506491) (lf 16643981408)) (node (lf 1417261) (lf 119311441649815) (lf 3391869) (lf 1417261)))) (node (node (node (lf 89070240874630) (lf 96218744414351) (lf 136903762043081) (lf 126453501706256)) (node (lf 7674566190327676371080) (lf 3825655847) (lf 129757540335786) (lf 1335374)) (node (lf 50029859676187) (lf 106115490054320) (lf 3514795) (lf 131954281152576)) (node (lf 1482925) (lf 8707854109071898132620) (lf 3342663) (lf 16644014200))) (node (node (lf 40133852209159) (lf 62125695688721) (lf 68725987057755) (lf 10201284632)) (node (lf 14161207443) (lf 94300641405253634983526424) (lf 132506990739664) (lf 11677417518)) (node (lf 8117414157133615939724) (lf 125358554317000) (lf 3522841) (lf 1876046)) (node (lf 6715398561535624495238) (lf 132505178546321) (lf 3440993) (lf 6715398561535624495238))) (node (node (lf 11476787339) (lf 132504104607917) (lf 958565) (lf 10469720092)) (node (lf 47830836387863) (lf 136901614182553) (lf 991319) (lf 12214362166)) (node (lf 53328528793625) (lf 7047028745) (lf 3162407) (lf 827482)) (node (lf 15637881001) (lf 14832804051) (lf 3482023) (lf 15637881001))) (node (node (lf 25840603750407) (lf 4094107701) (lf 62129453998121) (lf 1875998)) (node (lf 84628054252200188107210760) (lf 95509714816837451367415836) (lf 136905574121688) (lf 737338)) (node (lf 105563922038928) (lf 13691871370) (lf 3350935) (lf 16108003440)) (node (lf 11879686315) (lf 118761685827734) (lf 83572547584016) (lf 11879686315)))) (node (node (node (lf 4764852231) (lf 96768768688270) (lf 136903761928345) (lf 9664692240)) (node (lf 7674638256168252833928) (lf 101717107957911) (lf 13429734148748914294828) (lf 1335386)) (node (lf 32437673615371) (lf 581699) (lf 3293449) (lf 639043)) (node (lf 1368103) (lf 1504245711217672206) (lf 3342667) (lf 1368103))) (node (node (lf 110511187435657) (lf 35737416572945) (lf 68725987057741) (lf 126454038577176)) (node (lf 1220629) (lf 106115288719529) (lf 7852679251) (lf 117659421818926)) (node (lf 17044242358287) (lf 98531217821732469624815622) (lf 3359007) (lf 16643981390)) (node (lf 3825541159) (lf 131955422724240) (lf 3539297) (lf 3825541159))) (node (node (lf 86321394720907) (lf 132503030800529) (lf 2007269) (lf 136349911810076)) (node (lf 118207768879239) (lf 1414163272303001626) (lf 942135) (lf 12214599734)) (node (lf 53328528777241) (lf 13490512009) (lf 3359023) (lf 933978)) (node (lf 32438747504683) (lf 16443482325) (lf 3342709) (lf 32438747504683))) (node (node (lf 96216999387271) (lf 12416622771) (lf 132506789404841) (lf 16643981342)) (node (lf 119309428007063) (lf 103915929829532) (lf 1711436585663037532) (lf 15435874362)) (node (lf 1368227) (lf 7315497035) (lf 3473729) (lf 16644874360)) (node (lf 12685025453) (lf 53332287348809) (lf 10939924496) (lf 12685025453))))) (node (node (node (node (lf 9518817198302440800262) (lf 15906218125) (lf 53332287332377) (lf 9664225296)) (node (lf 82209907429036952849072136) (lf 12416622741) (lf 8855486620552901755048) (lf 12215148598)) (node (lf 7969822190145161576596) (lf 1441187618913386528) (lf 3187075) (lf 12885450816)) (node (lf 434211) (lf 14027432139) (lf 3195205) (lf 136354877866086))) (node (node (lf 13355786375) (lf 26941189365777) (lf 1558296054712647754) (lf 95667712540696)) (node (lf 1812127763) (lf 100617260679318) (lf 132507057627309) (lf 933923)) (node (lf 51131384569883) (lf 11953940565911115726914) (lf 3457297) (lf 16107044931)) (node (lf 127005338443943) (lf 62128917192783) (lf 3211609) (lf 127005338443943))) (node (node (lf 2885787659) (lf 132503030849709) (lf 1585320401323098192) (lf 10469228572)) (node (lf 117108525703317) (lf 136901614297241) (lf 68727597867123) (lf 126455514972206)) (node (lf 1288046537603203086) (lf 126457260597382) (lf 3522847) (lf 15369683030)) (node (lf 12416524455) (lf 14363033811) (lf 3244397) (lf 12416524455))) (node (node (lf 112711552868493) (lf 1466419) (lf 128108608643239) (lf 475166)) (node (lf 1253401) (lf 35738222026781) (lf 2039929) (lf 12214747190)) (node (lf 53330676293649) (lf 14564270217) (lf 3211577) (lf 15435874400)) (node (lf 11745468587) (lf 5973401623) (lf 3187075) (lf 11745468587)))) (node (node (node (lf 1204363) (lf 1360113478899384334) (lf 103972048106303450790821912) (lf 9664462864)) (node (lf 114910844559501) (lf 9002857885867424759956) (lf 1941675) (lf 12886237248)) (node (lf 1269787) (lf 106115557105825) (lf 3326211) (lf 12885688384)) (node (lf 1417385) (lf 15906611405) (lf 3342661) (lf 16107143280))) (node (node (lf 11208417415) (lf 62125695688745) (lf 1810525) (lf 10201096216)) (node (lf 14161191059) (lf 66524816023605) (lf 1657386792527724592) (lf 1015843)) (node (lf 121508719730829) (lf 1745101) (lf 3162391) (lf 737358)) (node (lf 127005875364007) (lf 62128917192777) (lf 3318163) (lf 127005875364007))) (node (node (lf 5033385995) (lf 132504104607919) (lf 126459139874978) (lf 105563585773596)) (node (lf 17044108140563) (lf 106115288604825) (lf 134705476960436) (lf 11677958190)) (node (lf 53328528793629) (lf 4899528713) (lf 3260709) (lf 136353804124246)) (node (lf 11879653513) (lf 7852466261) (lf 3375473) (lf 11879653513))) (node (node (lf 43433863553039) (lf 98968060313746) (lf 127008761233574) (lf 14362001438)) (node (lf 84626873552489231146975240) (lf 68723839311925) (lf 8121032761) (lf 548922)) (node (lf 106113677861009) (lf 50033081278475) (lf 3522875) (lf 1015904)) (node (lf 4094009387) (lf 118761685926086) (lf 3416479) (lf 4094009387)))) (node (node (node (lf 1105927) (lf 792729753094504590) (lf 119311441666201) (lf 131951059927056)) (node (lf 7674638247921714299016) (lf 3825655831) (lf 1941613) (lf 14362001443)) (node (lf 50031738724379) (lf 106115490054304) (lf 3547567) (lf 12885835840)) (node (lf 1876141) (lf 1504246261309063238) (lf 3424585) (lf 1876141))) (node (node (lf 9740205152083120300038) (lf 35737416605713) (lf 53332555816989) (lf 10201333784)) (node (lf 12013756563) (lf 106115288719541) (lf 132506990739632) (lf 105564793733166)) (node (lf 8117414155484147122316) (lf 1630279) (lf 3391773) (lf 15435874382)) (node (lf 8486285992611741450374) (lf 131955422757064) (lf 3473761) (lf 8486285992611741450374))) (node (node (lf 13624270987) (lf 132503030833297) (lf 1876195) (lf 10469769244)) (node (lf 84023517546404981246148614) (lf 7084382990303170461848) (lf 991287) (lf 12214452278)) (node (lf 35736342749201) (lf 99135754527527676485877768) (lf 3162411) (lf 1876058)) (node (lf 15637749897) (lf 16443416787) (lf 3506545) (lf 15637749897))) (node (node (lf 43432789794823) (lf 7852204085) (lf 108807751456828358694338600) (lf 15435874334)) (node (lf 84628054252200188107194376) (lf 106115557138589) (lf 136905574121656) (lf 786490)) (node (lf 319523) (lf 1679437) (lf 3375425) (lf 933989)) (node (lf 12684992683) (lf 118211594469526) (lf 85771570872336) (lf 12684992683)))) (node (node (node (lf 2617434119) (lf 96768768655502) (lf 977398781112287384) (lf 85772107743256)) (node (lf 1204243) (lf 100617327796375) (lf 13429788191944442740780) (lf 1335392)) (node (lf 50029859659787) (lf 614467) (lf 3326217) (lf 14362001475)) (node (lf 56628003282983) (lf 1712209) (lf 3359055) (lf 56628003282983))) (node (node (lf 900812294115631238) (lf 62126769446953) (lf 68725987057693) (lf 131951596797976)) (node (lf 29138736029715) (lf 106115288719513) (lf 7852679219) (lf 11677679662)) (node (lf 10551681742394114621454) (lf 127008023060679) (lf 3408159) (lf 1015886)) (node (lf 7046766631) (lf 1728595) (lf 3178857) (lf 7046766631))) (node (node (lf 95117487743115) (lf 132504104607889) (lf 1892455) (lf 10469998620)) (node (lf 118209782161559) (lf 1414163272302936090) (lf 843863) (lf 12214640694)) (node (lf 53328528777233) (lf 14564335817) (lf 3457327) (lf 16643981402)) (node (lf 32438747488267) (lf 14832803989) (lf 3252619) (lf 32438747488267))) (node (node (lf 79174434898054) (lf 12685058227) (lf 136904835915977) (lf 1015838)) (node (lf 101715094446217) (lf 1581121) (lf 1711436585663037500) (lf 16107044922)) (node (lf 1400995) (lf 6241787981) (lf 3506497) (lf 1015909)) (node (lf 11879686285) (lf 66526963769431) (lf 95667175669776) (lf 11879686285))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e5e30782350d81 0xe5a3ccc453093d 0xd7c19a479b874e 0x1e7e2f9853c8f3b) (w 0x103431e47a18aee 0x1e963d083068f47 0x1e343b4840d0c7d 0x1ea609081408f4f)) (q (w 0x1d9a2c0c5170b01 0x15fa3d1c7870f46 0x1eae2a283090a2a 0xcd23d6c1210ded) (w 0x17cc2ae4417882e 0x1ec60ad844c8f5f 0x5143d9c79f0b61 0x15a62f985688f6b))) (q (q (w 0x173a3dbc2a90545 0x145c2a347b98be6 0x16242ef85c68a8f 0xc2224fc327093e) (w 0x17542a145c78466 0x58c22647bb8abe 0x3741fa47bd8762 0x1f0609081428f7f)) (q (w 0x138c37447c382b6 0x135c36c47c589aa 0x183a3e2c7c50e9e 0x1d723e3c15b02ae) (w 0x11a424447c989a2 0x9402047cb86b6 0x55406981448f9b 0x1f462b485768f9f)))) (q (q (q (w 0x13ea3e9c1af08d5 0x1e840a247d58832 0x17bc2d947d7860e 0x1a6400a47d98bda) (w 0x1f762dd85b88fb7 0x1f8622587df8afe 0xc6a2d0c5d50b41 0x1ecc22547e384b6)) (q (w 0x15e209fc13f0fcb 0x16aa3f3c5ed0bde 0x1fa62d885ab8be6 0x14fc2b5c5ef0ad5) (w 0x1a7634e80148fd7 0x523f6c6b10029 0x1a7c00a468f8d1e 0x1a2e34580148d3f))) (q (q (w 0xc5c18d81fd05f9 0xc9c288858e8fdf 0x104c20b47f18aa6 0x157e289855e882f) (w 0x146628c855d041d 0x176229ec7b90a79 0x522aec4b10a2e 0x145c2b146878d0e)) (q (w 0x1fd60f2821c8fe7 0xa9a3fbc2430631 0x17bc2f647f9835e 0x1fee28a85448bdb) (w 0x62c2b385e90a95 0x1ffe121819a8ffb 0x151410785150ac1 0x1d1c34c819a8a2b))))) (q (q (q (q (w 0x1a662c283268a8b 0x1ac63c086b10335 0x14460c585110aa5 0x16c22a9c2490ffd) (w 0x200610787ff8f5e 0x1c5a401c7df060d 0x1c5a402c71909a2 0xc52403c70b09b6)) (q (w 0x17cc2cf4809849e 0x16b2405c5b10be7 0x11e43a4480d8bde 0x604150480f8e96) (w 0x9fc150481182fa 0x154e40881af0aa6 0x882408c1af08d9 0xb9c32f4813835e))) (q (q (w 0xb9c380481585d2 0x1eac0a242e78cb6 0x1ff63fe82b48f57 0x52341c6830029) (w 0x1eec0a246958d2a 0xf141f84817841e 0x5f40db48198826 0x12dc1b08488836f)) (q (w 0xa0c13744898972 0x694124821e9037 0x137c26c874c903b 0x116422e84f6903f) (w 0xd7c1b284ba9043 0x209628985d29047 0x195c3b784390ea5 0x9860e68260904f)))) (q (q (q (w 0xbf2414c7e70609 0x1f4416e482b850a 0x179c28247d1860a 0x62c0038549105b) (w 0x141c2828006905f 0x141e2f685d08a0b 0x113a28bc5170add 0x167a227c18308ae)) (q (w 0x144c2be456f8f72 0x7f410e45138ba6 0x11ec25a459f83ee 0x16662f385988ba3) (w 0x133a2e9c2ed0c9d 0x1ee627a84fb0512 0x20c623884c509e9 0x6da2aec55d0ac5))) (q (q (w 0x158e15382a3038e 0x1612312c6250029 0x16161938007105a 0x20b627a845d0f71) (w 0xd123f8c7f10315 0x200c224483386b2 0x110419784429007 0x110e1d8844c8883)) (q (w 0x1efa2ebc5bb0bad 0x1ecc22447bf882e 0x20de2f7853e906b 0x20e61b6836f0b09) (w 0x12da41dc2f30609 0x202c223483d84b6 0x10241fc3a70732 0x74c420c02706ba)))))) (q (q (q (q (q (w 0x210e23c84ba83a7 0x16b2422c16b062d 0x10ac3d485ad906e 0x1ecc22648378242) (w 0xea4424c143108f 0x44c0a0484b80da 0x2640118040909b 0x10d42154023813a)) (q (w 0x10a43f48448909f 0x143c2ba859c90a3 0x16e22cec00706e2 0x211c0a045b98bae) (w 0x214e1d384aa8baf 0x6da42ac1550cc5 0xd1c1f94857838a 0x326064810887e7))) (q (q (w 0x140a2c7c58f064d 0xd1c1f747e78fce 0x1ece3d9814090b3 0x216e1f7803107e1) (w 0x12aa42ec2ed05b9 0x216c42c456f8ade 0xa8c01781b690b3 0x2d4151485f8542)) (q (w 0x11ac0e384fa90c3 0x6ac23548638902 0x16262c4832690cb 0x141e255850709f9) (w 0x198a433c47909e9 0x72c24348698242 0x21b6090842a90d7 0x12d22c6c58d064d)))) (q (q (q (w 0x1b40a1486f88f2 0x21ce16084f890e3 0x9ba0e4c1c90f99 0x5f40da426f8302) (w 0x117622e84ce836b 0x1f2a0dcc17d0371 0x116424344cf88b2 0x122e22c848a890f)) (q (w 0x7823e5c1811035 0xc7419e41e182f2 0xdce18f8372867b 0x78a1b8c31f06e1) (w 0x114423b417982f2 0x11de22a84ca83c7 0x12720bdc17b04d5 0x5dc0d1426b88a6))) (q (q (w 0x127606c88188347 0x1672185c30b0aa5 0xc7c41c44cb863e 0x16760a887a88aa7) (w 0x1a286c50d000d 0x1424003450f8a1e 0x1e28580068a13 0x62a055c52b0155)) (q (w 0x152c0c5450b8a92 0x15262a6818a8a57 0x62a2a5c54f0315 0x161c193418b8aa2) (w 0xc9e2c583268a9b 0x13921abc59706ad 0x178c272454f8bc2 0x14de2f7853689cb))))) (q (q (q (q (w 0x2aa299c5e50a65 0x17941ab40ab8bca 0x149e2ea852686af 0x14a229cc5bb0a71) (w 0x160c29a45298b06 0x14ee2c1853a8a6b 0x14ba2a8c5e70b21 0x179c2aa452f8bce)) (q (w 0x155e2f385568aab 0x14aa290c5e90a41 0x17a42a6452b8bd2 0x14262ef85088a9b) (w 0x16222a4c5df0a91 0x173400345838bbe 0x152e2e6854a800f 0x1472193c5cd064d))) (q (q (w 0x16bc286451d8b5e 0x161e2d7858c8a1b 0x149228fc5750a3d 0x15d42b245258aea) (w 0x15ce2ba85728acb 0x52287c5750a1d 0x63400a417d82fa 0x60e0c18014831b)) (q (w 0x520bfc17f0029 0x198400a41818302 0x162635080148aeb 0x522c5c6a90029) (w 0x192400a458d8d4a 0x165e35680148b23 0x66a00ac5fd0029 0x440cd400d801a)))) (q (q (q (w 0x4e009819a8023 0x212a0cdc1cb099d 0x45c42e44cf82b2 0x17642a3859c8b5f) (w 0x4400681808b3b 0x2c05a85628b77 0x17363d486628ac7 0xc622eac2f10a21)) (q (w 0x144c18345df85f2 0x1f9c18345e185d2 0x4c00686828bc7 0x99c3db45e58022) (w 0x125c11185e28bcf 0x178e23c84b50976 0xc122a9c3c30aa5 0x16b421445e98b02))) (q (q (w 0x17f624b84b88bdf 0x14042d784c10851 0x19860a086628c93 0x5f2341c0cd07e9) (w 0x161c2e146a18056 0xc5c0fe82628d4b 0xefc1f846a98636 0x10e408b86488d5b)) (q (w 0xc2428984b08c93 0x45421c84288f6f 0x158e05d85628f9b 0xcf22f2c6c50bc9) (w 0xe643cd87e7803a 0x143c2ca4819874e 0x20641e1804b003a 0x109c215879b0732))))))) (q (q (q (q (q (q (w 0x95c2f24819874e 0x20e60b283049037 0xf22366c4d10d99 0x2d61fa83ef016a) (w 0x12da425c25f0631 0xe5a42ec4b906c2 0x12ea3f3c3990fce 0x1b34365487584be)) (q (w 0x21de000833c8d9b 0x1712330c0cd0cc1 0x1f6422448798a22 0x1f7c224487b8a02) (w 0xec0ec487d860a 0x11bc1ad846a83b3 0x3342a3814090ff 0x220e1a183f49103))) (q (q (w 0x12aa442c7e50281 0x2d21d1c3a30932 0x1ab219fc32b067e 0x502356c429019a) (w 0xcac3dc45ef8bde 0x222612f831a910f 0x140415484c509ed 0x16cc2c085ed060a)) (q (w 0x178c1cf844b0b7a 0x1a940f145e388f2 0x222e16083148d4b 0xa9c152827d04dd) (w 0x73440d83b8911b 0xcd240dc4b7096a 0x104419a488f8906 0x38c4414891882a)))) (q (q (q (w 0x107420d83349127 0x2256169831a8837 0x11e443383dd0f71 0xf641c4879c912f) (w 0xcac24187b88713 0x226625084b48f3b 0xc1244dc2d309f5 0x170c0f1489d85d2)) (q (w 0x227e23482a48b87 0x228606f84fb07ea 0x55431388a3858e 0x229e1748306914b) (w 0x22a619583610f71 0x12aa356c6ad0281 0x16dc41284fd1062 0x1172418c5b30bda))) (q (q (w 0x136c36548ab8516 0x128c43185e4915b 0x1334197881b091a 0x11e443387b909f6) (w 0x16ac356481b8d8a 0x112c2de85b10a8e 0x48426e86b3114a 0x206c36483a70cc6)) (q (w 0x1b3445686bd067e 0x1afc36784350d96 0x1b1a356c6b50d82 0x1b2c35686c789b2) (w 0x17862f084b08d5b 0x1ad22a9c3c10aa5 0x30240dc42910d2 0x4ec07a80f104ea))))) (q (q (q (q (w 0x3060668663022a 0x1404003852d07ee 0xf041e18337069e 0x7402583bf097a) (w 0x213c21383971032 0x1af434086b9107e 0x17cc2de853509b6 0x16cc2f685b10b56)) (q (w 0x3d621a83a7088e 0x198209dc89f07ed 0xefc212813b10aa 0x151c2d580f51036) (w 0xe9c22385bd0b62 0xfe427984790d92 0x1acc35f843508be 0x1af420c862709ba))) (q (q (w 0x1ab436686cb09b6 0x1a641a780c081eb 0x14141fb85010a5a 0x12f41e083c3000e) (w 0xcdc00e804b077e 0xe5c1cc884f084e 0x14d42f985ab0bda 0x111c2de85b10b66)) (q (w 0x10d434086b90d86 0x224200ec4db0d7a 0xe9c36486c51132 0x74365404b873e) (w 0x11d41ab401d87f2 0x160c2a480350676 0xbac0f085590a12 0x13f428082e10936)))) (q (q (q (w 0xf041e184c3084a 0x1a0435c86c3097a 0x21a4214403586de 0x1b144488377006a) (w 0x136c35e84190c4e 0x145c2da86cd0d96 0x17b42d885ab0b7a 0x1afc21a84470b66)) (q (w 0x173201ac6ad07f2 0x179414182a3019a 0xb0441e825509ee 0x17fc0b188a70d6e) (w 0x12dc25a82230766 0x1ad401a86c90942 0x111c2de85470b02 0x1acc025801d07f2))) (q (q (w 0x189c07a843509ba 0x1af444883770832 0x1b3436286cb09b6 0x1b0436786bf0d5a) (w 0xd61cf84ba803b 0x76365801d0d8d 0x178a025c8290a01 0xb8c2f440c185d2)) (q (w 0x4ee09e842881eb 0xcd2175c2ed0c91 0x133427c433b8942 0xdbe1eb833486af) (w 0xdc634c859906e1 0x12ba11ec23d0a21 0x131c28043c18b72 0x8e411f8510884b)))))) (q (q (q (q (q (w 0x111e1608316884f 0xf3c2c385db08ed 0x9ee28184fd04f6 0x11321e7c28b062d) (w 0x12f625584758b72 0x6d2296c4110791 0x16e425841b5838a 0x15661d884430a93)) (q (w 0x12d200ec01d0d75 0x13ea2ccc335071e 0x88c18a45b585a2 0x17361ed845c8b73) (w 0xf0422145db89ee 0x56c33243c18762 0xbcc21f88028bcb 0x10d43f088a68bd3))) (q (q (w 0x189e0f5821c8bff 0x474287464980f6 0xbbc18246618232 0x9dc2804663855e) (w 0x142a340c2ef060a 0x1432285c2250456 0x62a356c11b023e 0x13ea35ac2250456)) (q (w 0x1aee42081d303ae 0x1b8400980110d0d 0xac10981b48d7f 0x163c11b823c836b) (w 0x8f600686be846f 0x87235fc07d043d 0x91c10e46c184a2 0x1b162d887b08d87)))) (q (q (q (w 0x8f2247c48f0971 0x55436e423d8dc2 0x94c2ef46c78cca 0x1b2617b83168bbf) (w 0x25404c81cf1081 0xbe417b823c839f 0x75c1b480228d9b 0x72c0dc46cf813a)) (q (w 0x1f861d386d68373 0x206616482cf0479 0x191a40dc1150285 0x1574107415f82be) (w 0xe1e1c383b88abb 0xd1a0c0c0b30301 0x20a61fb83f106b2 0xa9241ec1ef105d))) (q (q (w 0x5f4110483f835e 0x9bc151484182fe 0x22340db8191038e 0x6840cf882e909f) (w 0x686410877c833f 0x166284852300b1 0xcea284c47908d5 0x1e42fc433b9046)) (q (w 0x1ac304452380de 0x12c2291c5230cda 0xe9c25e48238756 0x19a40ac8604897b) (w 0x44c32848558e1e 0x1122434c6f10cda 0x1e43344899887e 0x7ac110489f8e12))))) (q (q (q (q (w 0x18641268716914b 0x44006858a915b 0x90c00648af8ef2 0x90c45748b18492) (w 0x90c2dd48b38492 0x3434548b58492 0x862345c6fb0022 0x44006817f02fa)) (q (w 0x22e633a8010916f 0x15d245dc6750019 0x1a8245cc8bb1172 0x1a8610e821900a6) (w 0x22da345c0130d15 0xf541e448b78026 0x19d400988b887ab 0x44009868e9173))) (q (q (w 0xd1245dc711001a 0x71c10c434590fe 0xec439c41c7839a 0x10dc32f48bd8752) (w 0x103430f465f886a 0x103431a48bf8cba 0x6b415348c18ebe 0x110622083949187)) (q (w 0x197c32a843f0ec1 0xb4418d4827904e 0x231e0b38672918b 0x2326014802f043d) (w 0x21aa465c44f0929 0x233627b84f906ca 0xf6c195886b09f5 0xef2467c8cd08ba)))) (q (q (q (w 0xee21ddc3bb0652 0xe9c22543bd865e 0xf601e810491a3 0x13ea469c479096d) (w 0xed419a48d5858a 0x2d4005834691af 0xd9424540b58792 0x17e246cc4f303aa)) (q (w 0x10d433848c7918e 0x237616084fa91b7 0x100e1ff84030c6d 0x100c32184010ed9) (w 0x1d0c20686328807 0x237e15e831a8c67 0xa0c470c0bb04dd 0x100c319874e91c7))) (q (q (w 0x18ce14182a08807 0x21622bac0e10ae9 0x1daa1f7c3ef06b6 0x862472c6410802) (w 0x2cc137405580aa 0x22e2473c2a50542 0x87a474c2f905ee 0x134433d405580aa)) (q (w 0x13dc1ed833a91d7 0x140d1433b89f6 0x16fc2e085550a9a 0x1622881bf03c6) (w 0x42c019835d007d 0x1f1c463435d87ea 0x231e03c86d68f8f 0x8f23f0c7e10dc9)))))))) (q (q (q (q (q (q (q (w 0x1b72476c25304b2 0x131414748ef82b2 0xb7428080bd04ce 0x14dc2b585ed0252) (w 0x23bc332428f85da 0xf5605c83d491df 0x2062435c45910d5 0x1f1c42a4819857e)) (q (w 0x16ee00985ba8f8f 0x1e7242ac0e31185 0xc7c1b8479d865a 0x230e41088cc86e3) (w 0x67a2f4c1610bd1 0x1bec345417782ee 0x1a2e0d6888c833f 0x6e23f8c1f10fe1))) (q (q (w 0x11220dcc03308d2 0xea430e48cd8fba 0xadc18a48f18e7e 0x23d613f82a291e7) (w 0x239c137800b036d 0x12da47cc27f11ef 0xfd247dc45908b6 0xa415248fd868e)) (q (w 0x2406008817c91ff 0x11ae235887f0915 0x122e23883371021 0x78a43fc1e70431) (w 0xf84065487990f2 0x183c1d587309207 0x13dc14182a2920b 0x24260d788a4920f)))) (q (q (q (w 0x44420c0131081 0x22c612182491162 0x3400880130b2d 0xd14237490b8efa) (w 0x1dac26d8742868b 0xda61b48040921b 0x1e02487c0df0545 0x1e063be8779098e)) (q (w 0x165c3f684c7115d 0x1e0400680110026 0x440098182898f 0x5f22cbc457001a) (w 0xf5c22e47818026 0x18641d5873a9223 0x245603686d69227 0x143a2a5c54b0ae1))) (q (q (w 0x2094258457181a2 0x246641888d0922f 0x23fa2bac8550ae9 0xd7c27d48ff8056) (w 0x6b4110436186c2 0x247607082a29237 0x109248fc1af0541 0x2372212c4490fb2)) (q (w 0x248624287d98bb6 0x62a491c0e30549 0x173427d44c98992 0xb44240892589ee) (w 0x440098624924f 0x189631d800d0c76 0x5fa1f5c3eb0289 0x1a52494c013001a))))) (q (q (q (q (w 0x1cd40098011001a 0x24b613682a09257 0x1f04497c1130ca9 0x48449749318286) (w 0x24ce2708784925f 0x24d608b81210c8d 0x5249bc1150c99 0x4c45740158022)) (q (w 0x24e603c87b4915f 0x534339493b91a2 0x24f61198306829b 0x24fe15581530609) (w 0x137c36e80e30e85 0x6fc0f1494189c2 0xb04150446188c2 0x251624085b49287))) (q (q (w 0x17724a3c079102d 0x9cc0bd84770aca 0x1374271874c82f7 0x11de126831884e7) (w 0x50a2b2c2530631 0x1cb22eec12100d6 0x19ba4a4c74b074e 0x10ec2c3494b82b6)) (q (w 0x20e61598838929b 0x163a2eac2ef0ba9 0x25324a7c43d0876 0xe0c24f494d887a) (w 0x254621a844a893f 0x253a4a9c1590cdd 0x122c1cd49558a1e 0x17c427888cc8917)))) (q (q (q (w 0x21f2025c5010096 0x12e02584eb09d2 0x13da274c11d0a09 0x9cc36c44eb88f2) (w 0x1b6617c85448be3 0x21f617b82c91089 0xbf2466c5b111a1 0xbdc36c49578516)) (q (w 0x25461d889508db3 0x28400d83510b09 0x14041c0804507a2 0x50c0a084490896) (w 0x1f742f5812b0252 0x15b42b485390ff6 0xbb4089843f05ba 0x48421a88848037))) (q (q (w 0x9fc13e8808808b 0xc1414982dc8143 0xd4643b83728527 0x1ec424b839f10dd) (w 0x13ec26283f909fe 0x1d243a5880f09d6 0x13141fc886686e7 0x125c1cf84ff0f62)) (q (w 0x1d2c40788d30976 0xcec46943818e92 0x1d243a3874b101e 0x46608c84e887a3) (w 0x1402274c2cb062d 0x1eec1064539886a 0x1d3c268874c8b0b 0x1d1e4a686b48bd7)))))) (q (q (q (q (q (w 0x1d3e15d82c50a89 0x103a2a7c3270a9d 0x223a2d3c54d0b4e 0x1eee25c84bb094e) (w 0x1eec407c3b311ad 0xdce26c83728f77 0x15e42bf85ed0fba 0x88c12383070e9e)) (q (w 0x1bcc3a882e90e86 0x12a42f8874d0bd6 0x1f7426c838090ef 0x1d0c2bc857f0bda) (w 0xf421c0c4a905d2 0xc1415483d1903e 0x1d4417488770702 0x1af43a685eb0de6))) (q (q (w 0x1d021c0c66f0952 0x1d0c122860b12a2 0x223e26c874890ef 0x1f7443b8219035e) (w 0x1d3c18281e70afe 0x1bcc3a882e90552 0x17c435e874d0bd6 0x204a1c0c3810e96)) (q (w 0x1f5c16d806903b6 0x20fc15080cd04ce 0x15a426c8749035e 0x1d4417483070aee) (w 0xb6e2f8874d0de6 0x15449688c90fb5 0x1d240d7883f11ce 0xe0416d8223103e)))) (q (q (q (w 0xb6e33785f10d7a 0xa8402a88c90301 0x1d021c0c1af107e 0x1d3c12b860b0bba) (w 0x19bc16d85eb0be2 0x88c18385770f3e 0x1c2c379875105d2 0x15fc2f687dd06e6)) (q (w 0x1d0c11183070af2 0x17ac379875105d2 0x1d2c337870b0e9a 0x128c469888e86e7) (w 0x1d342f585f10e9e 0x17ac3a5837307a2 0x2a41d684ca86e7 0x234416e807500e2))) (q (q (w 0x1f043d485ff10da 0x15a43cf84350242 0x15fc3ee85770b56 0x1d041748233060e) (w 0x1d443a1869706e6 0x19bc38582db0de6 0x230c14188ce80e3 0x1c2c4a5807080eb)) (q (w 0x75443240718e86 0x11ec1da84ba8153 0x11fc20e84fa83ab 0xa1415042db858e) (w 0x1e43e0437384fe 0xf460d288e6876b 0x107621a88350bb9 0x16219dc33b096d))))) (q (q (q (q (w 0x3441c2804703e6 0x4ac16f8503019e 0x14ec28b85ed109a 0xbb42de85b30a8e) (w 0x15942a240478226 0x1c415b82bd0db2 0x96436c40598be2 0x1c402c83170636)) (q (w 0x11e4127885e80b3 0x136c3c8412b8582 0x1b439e41f389aa 0xe1619b846c85bf) (w 0x214422483e90f65 0xf941f385ee87d3 0x152c17a43e587d2 0x11ee1bb833487d3))) (q (q (w 0x11fe10281fd11a5 0x132e37184790dc9 0x22f430483a70c2d 0x14ee240846c8a07) (w 0x113421a83a90e5d 0xd9420f454b8892 0x159627c84f707b2 0x19922f7c2450439)) (q (w 0x6741c24617918e 0x1c2e03c81448d7b 0x4449440d581aa 0x1ece3bc88ae8e9f) (w 0x15261d3854911a1 0x1f6e30e84350c19 0x19ea428c8db0cfd 0x4841f2486589ba)))) (q (q (q (w 0x21de26d865a90db 0x223e2d585ed05d5 0x13ea457c1ab11cd 0x4541f248bd88f2) (w 0x253a1f2c75d0cb6 0x4c00a48c78baa 0x10fc32d4015801a 0x235e09086d09193)) (q (w 0xa5614a8297128d 0x14662bb829b0a31 0xa4a46dc4d10e75 0x14fc3cf856b0aee) (w 0x9de13b84fe8527 0x10a2494c1f30bd5 0x2342215c42b0aa6 0x4c2c845538fbe))) (q (q (w 0x1e123efc011001a 0x1d2640f874909b6 0x199240fc8770ca5 0x23ac33e486590ca) (w 0x24b60a7864e90ef 0x12da4a5c52f0d31 0x7d43a74959840a 0x4c26e858a83eb)) (q (w 0x8f611e800d0022 0x1b8e26e84d90dc5 0x24ce37189330dcd 0x177633685dd0c11) (w 0x195403c814f1261 0x256e37a872f0ce2 0x257621b87e51035 0x257e0a781590bed))))))) (q (q (q (q (q (q (w 0x256a4b0c16f0631 0x1f0433f49639036 0x65413149658e0a 0x5bc44449678322) (w 0x257c0af85f892d3 0x1bc403c866682bf 0x1cb421f893a92d7 0x37c3a587510ca6)) (q (w 0x8d4304472d819a 0x1cb433746098e72 0x258c326472d81be 0x11b2498c9310e97) (w 0x10724b1c471033a 0xf2c0bd441d82b2 0x1f341758501014a 0x20342f681290b5e))) (q (q (w 0x206c29f85370ad6 0x296176806b0296 0x4a60ad81550c59 0x52e0ad81650c41) (w 0x18d431583b50c41 0x3434e417b8c62 0x187a1e5c0130022 0x191a29bc155029e)) (q (w 0x16be29b862102ba 0x18b6318840d0e79 0x1f3630183b50c19 0x206e37f83b50eb5) (w 0x1c0a1e5c7570795 0x10342fa4757881a 0x112c31683a90c36 0x10d439f496d8892)))) (q (q (q (w 0x1914206879492df 0x199c4b5874a92e3 0x1d5e3ab862a8e97 0x1134224843511e1) (w 0x1cfc349804692d7 0x16f42a383b50ca2 0x191c14788b88ca3 0x10a419086510cfe)) (q (w 0x197c0bd874b126a 0x16ac2de85470b66 0x10d44b8417b8b62 0x25a32fc96b12da) (w 0x5b44624207840e 0x5b418d469384b2 0x1c0c35684c89173 0x1f0406886890dde))) (q (q (w 0x115622a81450286 0x3c2264c0750549 0xe9c3d340f1806e 0x1ab6224844b0c5a) (w 0x58e0ac81630c41 0x1eca3f1c2bd0fc5 0xdcc47348c589a2 0x125c1b085d0926b)) (q (w 0x13141ed84fd083e 0xd8623c84eb09f6 0x4c409a83df0195 0x10d441a87a88197) (w 0xf6e0d085ba826b 0xf7e0b682530625 0x35227ec16d1111 0x112437885bd0a8e))))) (q (q (q (q (w 0x1d740aa843510da 0xbdc1e540d589b6 0x3543c945d185f2 0x4d439740d589b6) (w 0x100406a41358de2 0x644457874881ab 0xc5417c8652906b 0x1d1437982550036)) (q (w 0x15143a886970e3e 0xfdc01988289113 0x1e44344973854a 0x162434c1450282) (w 0x9640b8405982da 0x64417e8317062a 0x10542434975831e 0x25de160887309ee))) (q (q (w 0x151c3a587a912b5 0x10d449d49798b7a 0xc540ff813692f7 0x25e435641ff85f2) (w 0x8d440d4979904e 0x4ec4ad481b8f9a 0x16c42a385ab1262 0x209c4bc86ad0b7a)) (q (w 0x1d2c328895a8277 0x1ab419085bd0a8e 0x183209dc8270276 0x11344b588f10a96) (w 0x152a328c79f0b62 0x197c3ed87611182 0x25943b0465f92da 0x148c3da865e91e3)))) (q (q (q (w 0x1cfc31681348f6b 0xf7e17c83de8c5b 0x5c440b82f90b71 0x16e610586a90a46) (w 0x256612a89590629 0x259612c88b912e9 0x151c107881b0c11 0x148c32f85bd0fe6)) (q (w 0x1c1409087608c13 0x67e022819e9037 0x5b418b82f71201 0x67c1e5490187be) (w 0x5b42ef419f8d62 0x182c02386530bbf 0x100c21a841d0892 0x1a5c38f86f30a8a))) (q (q (w 0x55407387410ea2 0x74c1b383f4808f 0x48430143678082 0x5140a0806b0c1a) (w 0x38407181828807 0x17b41b089488307 0x1143d484350a7e 0xd863a886f30e82)) (q (w 0x88c4a381350e7d 0x237414583f91116 0xb0423c84eb0fb2 0x1a544bd858c8a8b) (w 0x23ca2c6c7ed0d3a 0x1aa4131817105ee 0x101c1b84263832a 0x4d402283ad075e)))))) (q (q (q (q (q (w 0x1ccc39f8739106e 0x4d60aa86f10e5e 0x6c2f684bf0a71 0x1dcc32c853f05da) (w 0x1e2c37f87270d46 0x24ec498878f0eb6 0x554413813500f2 0x16e4131819e826b)) (q (w 0x10c09a89010a06 0x39c10585450b1a 0x674160882102aa 0x5540738361123a) (w 0x82c42f894301aa 0x3344a1802f0582 0x182c20e8740805f 0x1bcc00d865302da))) (q (q (w 0x1d4434b871f0e8a 0x2440b68440826b 0x1244246826300c2 0x11bc275818d1122) (w 0x18643982c11042 0x97c29186510289 0x38c1f6806112ee 0xfe4066820b026a)) (q (w 0x151c4ad406190e6 0x111a0bdc5bd02f6 0x9fc141888b00c2 0x99c059829f04de) (w 0x3540aa80e7005e 0x22fc1758790805f 0x1d5c4b8840d1182 0x17b42d880618892)))) (q (q (q (w 0x14fc3cf856b101a 0x13f403c8827028a 0x55407387b50c5a 0x25e411188b8833f) (w 0x1ed4316819f128e 0x33401782a1033a 0x14e21b0c0e702aa 0x1ac41e584c705c6)) (q (w 0xdc60b685df1096 0x16c41b8882700c1 0x1e7c2b5880d0bda 0x18b403c81450a7e) (w 0x1860aa80e70f6a 0x13643c84371819a 0x231448543af8f46 0x25e43da85df0797))) (q (q (w 0x134426987848883 0xadc1b88440898f 0x3340aa80e706c2 0x3340cf4361805e) (w 0x5540738978833f 0x82c0cf826302da 0xc5c01780cd01ce 0x2cc137829f06e6)) (q (w 0x1f62017c361053a 0xb0413f88f908f2 0x4d42968972833f 0x9b443984eb07f2) (w 0x111c12a85bb0506 0x2084105819f1116 0xa7616082a304ce 0xfdc2b283dd08b9))))) (q (q (q (q (w 0x2dc05680bb03fe 0x1f641ed826f08d2 0x139c354826302e2 0xa94151882100ea) (w 0xf241fb41ff8582 0x11a41fc81350822 0x9b4483844710e6 0x99c152827f0506)) (q (w 0x194a09ac2c10546 0x1c7c3a286f30036 0x2ec1fb87510d2e 0xf6c137846907be) (w 0x1d40ff81350fb2 0x2084273820b053a 0xb041518267054a 0xb0448387d8826b))) (q (q (w 0x1cec1d48618853b 0x1bc42ee872e86c3 0x174422a853886e3 0x8b4113831505c6) (w 0xdc43e6820f0446 0x151c2f6893111e2 0x197c2de85b30fe6 0x4d40aa80e70a46)) (q (w 0x674073815501aa 0xfda113c02f054a 0x22244ac80bb0336 0x23ec13f85bb04de) (w 0x4d4113825f062a 0xa94073815501aa 0x89e01782a304ce 0x24c43a5813d05c1)))) (q (q (q (w 0x16f40ed85470a2e 0xdd422685df092a 0xe7c1dc846500c2 0x128c24484b9096e) (w 0xccc19785bb04aa 0xfc41ac83f90842 0x3c05d826707ee 0xadc023888d054e)) (q (w 0x5540178135044e 0xee2030c0d501ce 0x217425c8209071a 0x95425182f903b6) (w 0x151c49883cb0422 0x197c29185bd0fe6 0x15c24a413d833a 0x12dc18684670126))) (q (q (w 0x17c0f484a30412 0x17e12f88fb0022 0x66c19a83c507ed 0x128c25c84b70766) (w 0xd9c02f817d0026 0x23ec15b81b303aa 0x128c006405f84be 0x23ec02f81b70912)) (q (w 0x11c030813d04be 0x35401781350416 0x89c15b80e702aa 0x17cc1cd837080bf) (w 0x197c2de85b10a8e 0x4ea030c5230a06 0x184040813b8bbe 0x165c02383f7066e))))))))) (q (q (q (q (q (q (q (q (w 0x11e0aa80e708d6 0x1dec3ca801b0cb9 0x186381872b0d56 0x1e543af841d0c35) (w 0x20a42f5413d8e06 0x2c13680bb008e 0xbc09a888d054e 0x17c073815501aa)) (q (w 0x209c0bd86ac808f 0xadc47a831702da 0xf2a0bdc081032a 0x1824040817b0276) (w 0xbc09a805f033a 0x11c073815501aa 0x1e4426c8786805f 0x6444574047898e))) (q (q (w 0x16c401a844c80bf 0xd60aa81450f3e 0x213c2b189731069 0x82c2918035019a) (w 0x39c12d896500be 0xaf447381cb0352 0x11a01ac02f0322 0x17c01a8193119e)) (q (w 0xbc15e819111ce 0x72c46e83ae806b 0xaf402f819111ce 0xbc01a840d07f2) (w 0x132442f402f81ce 0x17a01ac2c11042 0x64449040d5857a 0x13443c6413b857a)))) (q (q (q (w 0x66e46d873c82f7 0x1cea0d4c4d90f05 0x1e020e5c73709b2 0x19ea0f4c011001a) (w 0x152a104c02f09b6 0x17e4291820f0ffe 0x11b4111825f033a 0x237414e83ed0676)) (q (w 0xb0433f867508f2 0x89c26c8676844f 0xbc104866f0cf6 0x1f62104c02f10ee) (w 0x5b4258826308e2 0x23a444584470446 0x17c33882eb0c8e 0xb0433d84d90cee))) (q (q (w 0x19fc33380e70416 0xbc3368679074e 0x20942f68877044f 0x16dc2d985170b56) (w 0xe9c22685bd0b62 0xbc33682090cf2 0x111c34988e88413 0x58c2fc8877045b)) (q (w 0x39c10481490b5e 0x238c42c4209805e 0x1214241847910be 0x20942f6822684c7) (w 0x16dc2d985170b56 0x19e446885bd0b62 0xb0446e84f904c6 0x1004337840d0cfa))))) (q (q (q (q (w 0x19b4105820907f2 0x5b41164227805e 0xbc4288226845b 0x58c11685f8844f) (w 0x103433e82270b5e 0xbe01780e70412 0x34009817d1285 0x21f417c80110b76)) (q (w 0xc41f688328027 0x257c00985f482c7 0x8260a4844702b2 0x89e31282f70b5d) (w 0x89a116c41d0c69 0xc6c0fe85f512ca 0x52113c149062e 0x5644af861310fa))) (q (q (w 0x110c11a8800802b 0x99c00d426380d6 0x1dcc00d8658861b 0x1e3c37f87270d46) (w 0x18ac116864486cf 0x111c12f80fb0bea 0x1f6414e828b1116 0x8b623c84eb11ba)) (q (w 0x112409a88810b79 0x1074090822710da 0x18ac3228635086a 0x136c1f24135805e) (w 0x17ec00d85f686e3 0x187430186070c22 0x99c0ce836704c6 0x100c06682a3054a)))) (q (q (q (w 0x209c22485bd0a8e 0x98e10586a902d6 0xa8c2a380cd10d1 0xbf4224827f0b7a) (w 0xc6c00981fd104e 0x2084131816f088e 0x17c017822d026a 0x9fc487881e845b)) (q (w 0xc6c00981fd0fbe 0x8b40a4814f088e 0x4d602f8821026a 0x16cc30f8517111d) (w 0x112427e85bd0b62 0x10d420e82270bea 0x18ac32286410c6a 0xb8c21a8424845b))) (q (q (w 0xbe42e886b10f66 0x24c21b3c87d108a 0x45437a43af8a46 0x151c1d741158c9a) (w 0xd9c41384490b7a 0x8b409a805f027a 0xbe418b413d805e 0x4f40a4895f002a)) (q (w 0x17c017822d12d2 0x190c2688640802b 0x21f41b3890a827b 0x9fc4878928845b) (w 0x7f4116836785fa 0x98c0b783170636 0xf2a116c02f027a 0x134432d426390fa)))))) (q (q (q (q (q (w 0xc6c0fe82630cba 0x8b40a4814f062e 0xbc09a8015027a 0xc3432d401580be) (w 0x1ca435387770e02 0x4d649484d1121e 0x8b641080131089 0x4d626881350f25)) (q (w 0x4d4487826700c1 0x11e446e40619252 0xc362688642826b 0xffc36c80df06b9) (w 0x211447382f91216 0xd761fc816b10fa 0x19743af81130149 0x2963ca87030c36))) (q (q (w 0x25a41ae815f00c1 0xfe409a802f027a 0x4fa030c05f002a 0x824066806b0762) (w 0x18ec10581ff0bea 0xf3c312413f8c7e 0x48409f83df02da 0x18ac27c8635086a)) (q (w 0x1904186805f0c8a 0xbc030801507f2 0x33449d8630827f 0x10fc00d82670546) (w 0x18fc09f85370c3e 0x188c317862b0c8a 0x4fe030802f0c72 0x98a0afc22d06b9)))) (q (q (q (w 0x17c116815f07be 0x259c145888a82bf 0x4241b8872c83ff 0x11740d983e1007e) (w 0x82c10481ff11ce 0x13e4410805f005e 0x57c41382db07f2 0x18600a8061027e)) (q (w 0x225422381fd12ad 0xfe427c806102de 0x18600a813f02be 0xf2401f80c904dd) (w 0x224c1f8833f0176 0xffc2f580df121e 0xfe41488827014a 0x5409f805f02be))) (q (q (w 0x7f41b3403f80c2 0x5bc0af83170636 0x5409f8061007e 0x18f426c8640802b) (w 0x10643a4403f805e 0x9541ed828310e6 0x4ec42f819f1116 0x233c473405f89ce)) (q (w 0x3ec43940619042 0x6440ff80350d52 0x82c01f805f00c2 0xbdc2234035802a) (w 0x187c1ef816d0c4a 0x259442f82670036 0x18bc3158645044e 0xfe04086390c46))))) (q (q (q (q (w 0x4c17e827f10bd 0x2254223825904a6 0x208401a803f02de 0x11c00a802f0416) (w 0xcc0db4015802a 0xd647b885e8067 0x19ba01fc4191141 0x17e33d803f09b6)) (q (w 0x19ec02f84d10cf9 0x17e00a802f0c42 0x29633b84d90cf5 0x4f200ac01500be) (w 0xbc00a82bf0582 0xbe11a8558802b 0x17e42687a90ca9 0x24c04c83630081))) (q (q (w 0x1e44175875e8083 0x26638187950cba 0x1c2064c1d706d1 0x644493405980b2) (w 0x4ae242812a8213 0x23d209ec32d1151 0x114443c413f850a 0x67e229849e82bf)) (q (w 0x1eea00dc14f0035 0x208446741d7832e 0x1d6410807483fb 0x4f2104c8fb0675) (w 0x95c0eb413d86be 0x89e0a7895c83af 0xef2116c3a90731 0x7ec3a742638656)))) (q (q (q (w 0x96612c88de83f7 0xa1615188e112e5 0x1db416dc4d10ed5 0x4ac27b430d802a) (w 0x4ae160827f0516 0xc5a19dc1af08d5 0x115c2cb830b056e 0xcfe12182490676)) (q (w 0x1cea1aec2f90fed 0xcdc341435f80da 0xd9e0c883d086c7 0xbe617c82430629) (w 0xda600e80150ed9 0x1db430d89510ebd 0x721b8c14902da 0xa3c29f430d861a))) (q (q (w 0x196c4268439022e 0x134447587c90e02 0x45c2688792822f 0xc4441f88e7019a) (w 0x115c24982190616 0x52418681af0676 0xb7206ac04701aa 0x20aa08bc2ed0226)) (q (w 0xc6c18c821903ee 0x35418681af067e 0x5416d40d5808e 0x9241c0428f803a) (w 0x17cc24543af857a 0x140c31685b10a92 0x175a16dc2db0cbe 0x1d6c1dec5030242))))))) (q (q (q (q (q (q (w 0xb6c37f87690f4e 0x14409b842f11d6 0x3340c1828100a6 0x5ac41f82a111ce) (w 0xc44187824d0292 0x8640348223067e 0xcec06a84931026 0x11c49481af075e)) (q (w 0xa3e1b480d5851e 0x17b42d883710131 0x14fc3cf856b101a 0xcfc0a4867d0f82) (w 0x864381875f00d2 0x1e343ca84931026 0x3541d781af08d6 0x1b2204cc047051e))) (q (q (w 0xaf41b340d5856e 0xadc0f388b6851f 0x6bc10c83af0702 0xc3412788fb008e) (w 0x7e402040998132 0x52c33442bd843a 0x1740b941298252 0x1c020a5c09b012e)) (q (w 0xc3618282db85d2 0xc3e15380bb1119 0x171a188c3a70e11 0x11d4258433b8b02) (w 0x16f4277833a867f 0xcee119844d067e 0x13c425885130b8d 0x19a21b4c23309da)))) (q (q (q (w 0xfc40384371925a 0x4c21d7c3f907fe 0x56c32343c582d2 0x19da0b0c37102c2) (w 0xc121b8c71302b6 0x56c33e427784ee 0xcac1e988fc8797 0x1ec36043cf8792)) (q (w 0xf3e1e7882887a3 0x21821e9c6630e8d 0x179c16e40bb8176 0xf762bf856d060a) (w 0xf7e45887f50021 0x11e426682d709f5 0xfd21f2c86710c6 0x10a21ffc02d0052))) (q (q (w 0xbdc27444038242 0x15dc3cf83b4883b 0xea43f288708843 0x2c05983f2884b) (w 0x10e624288d487e7 0x24ea220c2c7121d 0x1702221c15501a6 0xe9c3ad44518a42)) (q (w 0xed433944538e5e 0xd043df44558ea6 0x1c3c0a686568683 0x94410f414d82c2) (w 0x117612881d482c3 0x1afa232c5ab1199 0x56c33341b18362 0x14ea235c6ed0dee))))) (q (q (q (q (w 0x7ac0c14475834e 0x1b412087aa8307 0xf2e1e5876c8913 0x1e42245c5e50db9) (w 0x1ba224fc4d709ba 0x132637384c789a2 0x3840bf44e9893e 0x1f420bfc2a710aa)) (q (w 0x20fc15382a904ce 0xa448d44ef835e 0x148624285b48a27 0x14821abc2cb06ad) (w 0x64424282d10bb6 0x148e47c885e8a43 0x21cc42f82830069 0x22da01ac2c1026a))) (q (q (w 0x24da09ac2d10596 0x512168c1410f52 0x7c40af452d80da 0x1c0229bc4b1095e) (w 0x1cec1d388850226 0x219432d864101a6 0xa440b6816f0ed6 0x14643d5453b8292)) (q (w 0x1c5a28cc2330b8e 0x15161118233112a 0x1daa2a5c28b0479 0xa5428c456382b6) (w 0x1c2a14ac0790466 0x12c414d85d90a8e 0x244c11a829b8aba 0x146639d80790c32)))) (q (q (q (w 0xa6a2b2c3a70ed5 0x5bc2b2854500f2 0x226c238873b0a32 0x106416988bd0f16) (w 0x127c148893304e6 0xc5c129854a8537 0xa444998945112a 0x9cc20c82d309f2)) (q (w 0xa6c0a48779093e 0x1daa2a2c29110ca 0xa6c2a2861902b2 0x152a14dc29110ca) (w 0x251444a83170486 0xb4c27c82911266 0x90e24f82730832 0x196c03682270eb9))) (q (q (w 0x1864489876b10ca 0x74121816f02d6 0xb4c45e878b0536 0x1cec14889330ef2) (w 0x5ae24f82730832 0x1f42121c4370eb9 0xa4c4268299052e 0x1c0432d82e70226)) (q (w 0xa5e2a3852c8527 0x1b438087c10eb9 0xf342d342998e76 0x1ec4225834b06f6) (w 0x16842d8839b0732 0x1b414c85430f3e 0x1dac30c836110ca 0xa44394877702d2)))))) (q (q (q (q (q (w 0x39c39d84e309ae 0xa660a4816b0e2e 0xa4e0b582930e2d 0xa660a482990cf6) (w 0x244214dc3630735 0xb9e43388bd0512 0x7dc2c580530435 0x2e609981390172)) (q (w 0x3fc2c5807b0125 0x3d42de40af815e 0x10bc1ea844b0262 0x186403180af0172) (w 0x6e43db82230482 0x106414984f508e2 0x741d3829904e6 0x1cec0b58717052a))) (q (q (w 0x127c16a823d0552 0xb9c3c587790522 0x127c49982730832 0x13e4488829110ca) (w 0xfc41fa88831222 0x127c49982730832 0xa3427c40af8522 0x2bc16681070173)) (q (w 0xa6424f82730832 0xc142a9878a815f 0xa44499849f0bc6 0x10d43ae40f58e76) (w 0x3fc16d80f481ff 0x3d60b587170552 0x33438080450eb9 0x22f43c583a7015e)))) (q (q (q (w 0x1cec14888651266 0x127c139841901ea 0x2192057c7930ed6 0x5ac38b80af0ac6) (w 0x231c3c940af8522 0xe7c22587b10816 0x15dc2d884bb127e 0x1e7c23c82230456)) (q (w 0x1e4385878b0f56 0x1a9c3948777052a 0x1cec1488933093e 0x19040a982ab01a6) (w 0xf9207ac76b015e 0xe2c4488335091a 0x117412888d30976 0x9cc24f877908f2))) (q (q (w 0x3d400e80af05fe 0x41e148893310ca 0x2f409281370cb5 0x14d449f80f305c6) (w 0xe3408785bd0b02 0x22441c485d7089a 0x9cc24f877907f2 0x19040a982ab01a6)) (q (w 0x2fc07740bd815e 0x147c213850f006e 0x1dc203840b0b1e 0x1f743e787b100e6) (w 0x15ec2bf879f0a66 0x54c15580d30aee 0x163a092c23f074e 0x20ba0b5c4070816))))) (q (q (q (q (w 0x1cc03b82790146 0x151c29a87cf01e6 0x34c2eb844d0b7a 0x86e2ea87928373) (w 0x24fc0dc829382d6 0x1ddc11c823f024a 0x54c15586a70e52 0x1dac1d380af0c82)) (q (w 0x1ee214ac3770e76 0x11c43ee87b107f2 0xa5418487b70afe 0xaac24f8779065e) (w 0xe9c057864102a6 0x170a14ac73b0ed6 0x102c16b85870376 0x1ec41448383080e))) (q (q (w 0x13ec27a84af11a2 0x15fc23888250fba 0xbfc18487b70afa 0x24fa0ddc3a702a6) (w 0x1a9c092816b0436 0xa5444881bb047e 0xaac3b582730ef2 0x135c39d80af0c82)) (q (w 0x1ca414884e1093e 0x20c422541258eee 0xa662ea894f0932 0x20943f3837d10a5) (w 0xe9c2d885b70be6 0xe0c2b787e6859b 0x78c16688d106f6 0xb361d385950b8a)))) (q (q (q (w 0xe9c49f82990f25 0x6ec3538153047e 0x1e2c13987791122 0x2bc32082ab0ed6) (w 0x138424f84d70e76 0xa663bb87290522 0x143c01b80a301dd 0x1f3c0a0807300ee)) (q (w 0x15dc2bd879f0a66 0x494166851f0532 0x34c27186a70816 0x22440dd823f02a6) (w 0x1dac1398779052a 0x1cec05786410556 0xa44270849f09ae 0x3be3c587770e52))) (q (q (w 0x6e42de8581127d 0x8e411f80ef089a 0xe9c14a88910376 0x1de404081070f16) (w 0x138435387290eee 0x1cec26b8273093e 0x2bc32081530556 0x3be14888650ed6)) (q (w 0x22f423a828905ad 0xe6c05e833710ce 0x88c23c85a10976 0x14b43d5878b0a86) (w 0x18641b0806d0912 0x1dac07a801d01de 0x127c17f82ab02a6 0x2194069873b1266)))))))) (q (q (q (q (q (q (q (w 0x2f605786410522 0xea4077c0ff0895 0x16c43b587930e76 0x1b40a881450f3e) (w 0x2bc32080d30e76 0xd5c251823c81eb 0x234c1d983351122 0x186412f887503aa)) (q (w 0x1de423c852101ea 0xa444998273093e 0x2f438b83b701eb 0x102083c29110ca) (w 0x1e400e88ad0362 0xd42020c61900d2 0x160c2a6859b0b26 0x113421d84350816))) (q (q (w 0x16c41cd839911a2 0x5142a1879f0b42 0x232429d412582aa 0x49402081b982da) (w 0x41c1bb838d0ed6 0x1ca43bb839f027a 0x34c39d84e309c2 0x3d43c580af0c82)) (q (w 0x127c4a2861910ca 0x2f438b82911266 0xaf409a40418f26 0x74456831b0362) (w 0x1c5c3bc806900f2 0x1b3c44341078c32 0x4d410180238046 0x1de445684770636)))) (q (q (q (w 0x110a092c6190e2e 0x18c32d876b087e 0x13e44558312826b 0x4d411e82cb06ae) (w 0x190439d87790046 0x251407a878b015e 0x1e4c1488933093e 0x13e445583168047)) (q (w 0x94c11e82cb06ae 0x127c4a287790046 0x72011c2911266 0x18640578023024a) (w 0xa44499849f128a 0x6e43b540238e2e 0x1e2c3c980410046 0x219405e871701ea))) (q (q (w 0x196a011c6190522 0x41c0b6853b0486 0x74456821f034e 0x151c3e7870b00d2) (w 0x5541d3844d0b7a 0x186401183f90ed6 0x34c39d8933093e 0x3d43c580af0c82)) (q (w 0xa4443280bd0e2e 0x20c11d805a8047 0xcf40008019010e 0x163c2a685250b26) (w 0x48c203840b06f6 0x1dac0b8844d11a2 0x20432087290eee 0x107411e40198756))))) (q (q (q (q (w 0x2344121865b06ba 0x1de423a876b0032 0x24cc271849f09c2 0xe643cf85b10a4e) (w 0x150c2d0839b066e 0x19040698151028a 0x8c1d5806d015e 0x2f438b80f50f16)) (q (w 0x6639d829110ca 0x8d428c8963128d 0xe6c19b80190d96 0x5440a285430b42) (w 0x8c040806d0756 0x2f438b80f50f16 0x2194069873b1266 0x6605786410522))) (q (q (w 0x8e10786bd0735 0x7201ac4390069 0x20e11180418702 0x8d402040af8552) (w 0x2bc18240418446 0x1ff2057c307127a 0xc240f881bd04ea 0x15dc256820f060e)) (q (w 0x150c3cf88250abe 0x18cc27c40bd8466 0xe141cd40d38576 0x17cc14d814481eb) (w 0x1e439d41078f3e 0x74c10387b2824b 0xf5c27c82bb058e 0x6437383f107ea)))) (q (q (q (w 0xd41ab83de826b 0x384064858b0296 0xcd409a80df01c6 0x6437387791122) (w 0x12ec24284830972 0x7241418440806b 0x4d615d80d309f2 0x106406481c91245)) (q (w 0x25c3d982bb026a 0x1b9c01a8393094e 0x121424184b90032 0x9b448e40358976) (w 0x5411987168193 0x4d63b580190dce 0x52e04b806302e5 0x112c1c181c30d49))) (q (q (w 0x16c425784b1010e 0x150c3cf88250a4e 0xd7c1d88159028a 0x1ca43bb86190082) (w 0xb1c45e878b0ed6 0x1063a480190dce 0xa8406d81eb0301 0x740d78813107e)) (q (w 0x64373873b00f2 0x34c47340db8e92 0x211412c801282a3 0x56c0a787170cb6) (w 0xb1c3b587790292 0x72009c0190dce 0x111c00a88950616 0x24f4041417382de)))))) (q (q (q (q (q (w 0x229c3c94083860e 0x88c0d8c701034f 0x5cc38b82c70702 0x1de400c86e70ed6) (w 0x9d41d685368373 0x2f42e381bf000a 0x6e43658135102e 0x1e7c41285770106)) (q (w 0x1a9c3bb81450a86 0x4c16388bd0f16 0x1b9c3b581730e2e 0x36a002c7790032) (w 0xfe4020800500d2 0xff426a84df0cf6 0xf9c3b583fb0802 0x239416383e30e92))) (q (q (w 0x160f980190dce 0x173c2258383095d 0x35a009c3ad0b62 0x83c0a1801f014e) (w 0x1ebc0928041828a 0x14bc19380130f3e 0x39c20785a50b52 0x56c00287290eee)) (q (w 0x6437380150e2e 0x20e273876b0cf6 0x86a05ec1250cf5 0x24f42c780db8562) (w 0x1ddc2bb80130b8e 0x5438b86a70e52 0x5ce3b580190dce 0x15f423083ad122d)))) (q (q (q (w 0x141418485bf0d32 0x33c06880eb009a 0x5141078143041a 0x5cc3cf87af017a) (w 0x1ddc27380830c82 0x1c5c0ad86a70e52 0x19ec00c86e7002a 0xe9c39d40838ed6)) (q (w 0x20c3c8836902e7 0x1b9c00a871702b6 0x20e3b5867b0032 0x10408383791295) (w 0xcdc39d8079073a 0xfd43cf87af0be6 0x190418480df0aee 0x1ddc3c8840d09e2))) (q (q (w 0x143a683f90e52 0x1b9c00a871702b6 0x1063b5867b0032 0x16a41eb847b064d) (w 0x103c27c83f10906 0x39c16380df0faa 0xdba073c4e707f2 0x6e627d84f90906)) (q (w 0x1cec03c83a1020d 0x6e415483090aee 0x1c5c0ad877906ee 0x1dac00c86e7002a) (w 0x1e41cd41bb87e2 0xcdc2f9873b037f 0xfe433d874d07ea 0x36c18341c3800a))))) (q (q (q (q (w 0x36e35387770612 0x7b43c9826b04f5 0xcc15282bb0f66 0x15e40e185ed088a) (w 0x139422f80db0aee 0x6ec2c3858f0b92 0x5438b815b07ea 0x10e4273876b0cf6)) (q (w 0x104073864107f2 0x1d3410580830f16 0x1ca400c86e7000a 0x1eaa0ddc7790eee) (w 0x1c5c0ad82a9024a 0x1dac00c86e7002a 0x6e41f741c3819a 0x15dc06d858f06ee))) (q (q (w 0x1de405e81450f3e 0x1c5c0ad87290eee 0x1b9c3b5867b002a 0x13ec45e86410032) (w 0x19ec0dd80cd0386 0x1e2c02080e707f2 0x1b9c002874d0106 0x1de43bb87290032)) (q (w 0xe84219844a8083 0x1c043e1875c8107 0x15dc3cf867b0ed6 0x19ec3b5815b0362) (w 0x99c4878170817b 0x196c25c801b0116 0x1ecc2cf82f9040a 0x1e4c145831b0e02)))) (q (q (q (w 0xb044398809049e 0x1ca43bb80bd0e2e 0x19ec1fc876b0d4e 0x6437380050e9a) (w 0xeba05ec041003a 0x37c15282bf061e 0x1e440d7840d0c82 0x1d343b580bd008e)) (q (w 0x1b9c020801d000a 0x46438040bd8032 0x4c3f884ae81b7 0x1e7c15682b1104a) (w 0x5143d587d70a86 0x20fc03a401382b6 0x7406f8441054a 0x1b9c160876b002a))) (q (q (w 0x1d415140e78032 0x740dcc2a5107e 0x1b9c160876b002a 0x5cc25841bb8032) (w 0x3340a28543104a 0x39c32081550376 0x237423884a90ed6 0x39e00c86e70e2e)) (q (w 0x5463a481af02a1 0x1dac00a801d01ce 0x6437387170582 0x13dc238855881cf) (w 0x239c22382830292 0xa8411188ad0616 0x743bc81af0702 0x1c5c160876b002a))))))) (q (q (q (q (q (w 0x16f20e1c0190dce 0x22b43de873b052e 0x5400e828b1116 0x55400c86e70e2e) (w 0x1d2420c86410ed6 0x19ec2e683f90386 0x121c27b81bb019a 0xfe40e18749082a)) (q (w 0x1b9c38b82c10952 0x24441f741c38032 0x6437388dd10e6 0x74c459838083a7) (w 0xb043b58015003a 0x6437381bb01c2 0x22b41af80e68377 0x6ec145888b0446))) (q (q (w 0x1dac00a801d0cf6 0x1b9c38b88730952 0x5400e81510032 0x1b9c38b82c10ed6) (w 0xd9c0e140e78032 0x5400e82c101ce 0x1dac00c86e70e2e 0x1b9c04c871681cf)) (q (w 0x39e07381518032 0xd20ddc1e70f65 0x243c44881710766 0xa2c17b80a110e6) (w 0x1de410a81f70f66 0x24d41c087490636 0x1e2c127888b0a42 0x1dac00a801d01ce)))) (q (q (q (w 0x1b9c38b81510582 0xf440be40358032 0x284487891d02e2 0x6b4127831b05ee) (w 0x21cc20c81708387 0x16cc2f68501098a 0x90c1cf808b0896 0xbe4102865b0972)) (q (w 0xd410e81c30f66 0xb8c3a48149126a 0x222c1c0831b0f26 0x93c0a882c10a42) (w 0x5400e80e70f16 0x1dac00c86e70e2e 0xcac20883f2806b 0x3c05d807f03ae))) (q (q (w 0x6b4151826f0546 0x1d2410e81a50f66 0x22e00c86e70702 0x13e432d89030265) (w 0x112c1fc842f0486 0x16c41b08175089a 0x1a843cf83d100a2 0x37c070814502fa)) (q (w 0x19ec0ad808b019a 0x1d2401a82ff0ed6 0x87403481ad0702 0x2f2045c0190dce) (w 0xce4203837b046e 0x8b41cd844d0896 0x150c3cf85a10b62 0x33406f81450c82))))) (q (q (q (w 0x1b9c35387290eee 0x1e1401a876b0032 0x196a05ec67b0e92 0x133c0ba81130262) (w 0x1c0427c83f90832 0xa8c13f82830502 0x1f1c1b0873b017a 0xf44028867b0c32)) (q (w 0xbfc3b5817d0d42 0x6941c08749006a 0x1b9c10e8069035a 0x32404582710032) (w 0x1b9c1c087490116 0x7ac0be408b8032 0x6b41c087490192 0x39e04580190dce))) (q (q (w 0x4dc32d801b0f25 0x99c33d83f30712 0x247405d80b7015a 0x217425c870102fa) (w 0x7ec0fc81f703ca 0x6b404580e70f66 0x1ca43bb8779034a 0xe043a4876b0d4e)) (w 0xdc0190dce 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,7651139671),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,84565774196350527676592275168397427833728413169008654),(10,106115153797167),(12,933943),(13,75264524430413294334173298),(14,1425454),(17,6775072593529606585026371066912782),(23,34155991763778151293124625),(25,1035937327380496551),(26,933952),(30,65289410570967669760229521),(31,9187518998431128805529),(32,4206258515356934340655),(34,309514329630138465305336471574),(35,2031846),(37,37783396411922745173442592),(42,96768768655499),(44,117658281451606),(47,10552240204141474078742),(48,9187559539074112348340),(56,14362869846),(58,9187559539074112315559),(65,12986944727088460570656),(76,16644579511),(80,1085473625216540847),(82,1884190),(84,1040455771153162409),(85,127242468005662085500534803),(87,96722588789153246367678496),(90,8486475169637634564296),(92,1121515066820567189),(93,116010826260627),(94,328070420424482200872721615965050386915342),(96,5050916748228279694518374927654944),(100,968375087236817043),(101,465519862336850895076083253388),(105,1121515066753458342),(106,869295345544462493),(109,117572242112427762202664966),(119,12987070840523618648096),(120,381160117260342301880228378392609048100870),(122,100953866267494516076961806),(127,68727127941213),(131,1022603762376443580140264611854),(132,136904701386921),(138,85765799534619),(139,11585118260681968443421),(140,117570471193471488694116358),(146,62675317153807),(148,105563317608481),(149,75264524470952838343073969),(154,62679746486319),(157,1121528811319910569),(158,16711819465),(159,103916131229846),(165,4219216619733752395862889345433736),(166,12886179873),(175,297137347494716228791800496162),(176,1085463728604979342),(177,14564253847),(181,123314123386405014953541657),(185,62679746879569),(187,2089335797133173826439968242941962),(188,1342104577746755594),(189,136355548913776),(190,91819019944070),(191,64986515114354248252702858),(192,98416425255046),(193,8375790184001080483991),(197,14905419600110310195234),(198,99515601338502),(205,2031694),(207,37480722217142522764345388),(208,15369437304),(209,10847144912192706764806),(211,11806429653269720989728),(212,131956831314032),(216,1441214557283811360),(218,100067437764751),(219,1035923583082487942),(220,9187559513785277735062),(221,810744151671111794),(223,12322785372643577421855),(227,101716571013289),(228,109962371203209),(229,1884238),(231,62871485144761566481203340),(236,70124486732194071539032209),(240,1342097980676988938),(241,13282196222757367775272),(244,1026919682631073959),(250,1026919682966642856),(254,9187559539074112323751),(255,616568195125877223662843969680),(260,1121528813937164464),(275,3579078221848289452046),(278,12322861933837510909966),(304,7084382987553988771984),(305,14295900304),(311,12081062034),(315,940931148534630622182609690656),(317,517249969341432039186687935647780430217282),(322,8486470648993630552214),(327,106115154436265),(329,155185376633509358640940783052152776179737),(334,1121523863517585558),(360,10552240221733660123158),(365,68727127679037),(367,1116958680366063631),(371,1121528813870317779),(373,940939013525403965817992208413),(389,69823878667341090608521391),(390,11806479219804059664416),(392,864753257372328000),(413,299615645240530850851462701088),(414,12027736550504451858438),(415,34155991763778153507848224),(416,8412683683695116361863),(418,1040455773099180166),(432,79172488405073),(435,101167352111273),(440,1035933474257379361),(441,103916131229862),(448,1040432681274704047),(451,114912589840528),(452,125359158403281),(465,13577366650333038239821),(474,86441553765684210439553055),(477,16107839632),(478,4868134860927523920691888830799894),(480,34156139337730741036646417),(482,56825306493165181198278796),(485,136347495440417),(487,1035946121862725766),(489,29231426707906249435325580566021436396928479019040),(493,6789212565475876470904),(494,1059731987518848873676346228762),(495,68915892971990466314748043),(500,2515266397298923014271456770277404),(501,10551929462364255281166),(511,118761685377159),(513,12765561280206010277919),(523,1026940026482163865),(525,1121521666105114777),(528,97019654687312215718232095),(530,29319845682366284873023505),(531,123616834470152191827386402),(533,57491443542417847953778846112267059206),(540,1121528812863414441),(547,1121502422705299616),(551,1884387),(552,2957581),(553,131947905630289),(554,10551969999160760197152),(560,1621361843598065703),(562,12802549347244810297376),(565,12885377057),(575,1121528813870096557),(579,1080992019110232232),(580,279798327561762279809043578897),(581,100059920646177),(583,132505111232683),(590,118211795427475),(606,34156139369260888915304480),(611,136351656599606),(612,16644489270),(613,9187527987483609186358),(615,3579064710499651502097),(626,14905509706191610757174),(628,2031798),(629,1121530463808970936),(631,4685689757393953241241532473016346),(638,1085473625417687185),(641,131951059804241),(642,14351864145614343323654),(643,37783212016548400826384464),(644,1121528813870399654),(645,117269494144196338226946082),(646,14942159955973048975366),(647,15089733908562725388294),(648,15089887040847405711394),(649,824254950485975175),(650,1292559484488826894),(651,3547451),(654,3318025),(656,136905372475561),(657,8486353555403318870184),(659,3481873),(660,3547409),(661,14499591230488700059682),(662,10551893412126692392977),(665,3449113),(666,3547417),(667,500915584819723041118006952914951292125218),(668,14020088509750865256508),(670,3023135),(675,3547423),(676,34155991763780352463994912),(678,14499591248083033849922),(679,19940732384038548716911702532657004598),(680,3187015),(682,3186983),(683,3186987),(686,34155991687194967395319822),(687,3481903),(692,3383611),(693,3416379),(696,1012654900665982928595003260938),(697,3350845),(698,64986515114354246910296094),(704,3547457),(706,1292559484488859662),(707,14942313105852063088706),(708,1035908187906162790),(709,80273610948722),(711,15052993570294320398402),(712,702641815480746012),(715,124806650757288),(716,72846340947973834312122568),(718,111526764432600378628030481),(720,3481935),(725,3383643),(726,2842911),(733,1026919683100868776),(742,16443449524),(745,7084252354570109820987),(746,123617277192009961460531234),(747,29319698112917294823981078),(752,309519165813032273038830600224),(756,4612122915974116933661),(758,3416445),(759,788225053955334286),(760,14362787926),(761,3383631),(766,132505111232621),(767,309514329630138468605683433504),(779,100059182391311),(787,96768768458891),(793,1103483076057931942),(804,96768768483467),(816,123615100291544634567647238),(832,114859759342597481028821024),(835,819735405792378934),(837,824254949143756935),(839,864771402066083904),(841,1121502421430018193),(844,14315123807345938333762),(847,80273610948704),(856,98967590600828),(858,122105197422654854925770786),(861,1121515067826962569),(865,1085463729074946190),(866,15200554014284406333471),(867,100059182276633),(870,7121294492848293650486),(881,15436529779),(901,10551893420373096783894),(932,1884374),(935,1026919682631098536),(971,783705507583754289),(972,1639378441399271468),(973,12322934001327489499206),(974,136905372664009),(975,3383583),(976,2629919),(978,1292568831210160160),(980,10551947470165694996502),(981,19647110820264355939139598),(982,52782665293851),(983,3383599),(984,12986944725439260139551),(985,98967590600818),(987,34155991687204313848217632),(991,8412683683694915035271),(992,10551947470165694996494),(994,16644751542),(995,12886081569),(997,16443138194),(1001,1044962122311065775),(1002,1121523864993988761),(1003,19647258394216945615552526),(1005,79171347521552),(1006,3514721),(1008,1080963972637270070),(1009,1085473625350676640),(1010,1292586425543950368),(1012,2892123),(1013,2580767),(1014,80273610948732),(1015,869295895233167516),(1017,3547439),(1020,1040432131183337622),(1021,3514655),(1025,29319845722916825407553568),(1026,16644571200),(1027,14362869824),(1028,1085473625686343855),(1029,2892111),(1030,3416411),(1031,1085492868750647441),(1032,1044962120432017583),(1033,1040432130981970062),(1034,85766269542459),(1036,869296444452053046),(1037,8321753115),(1038,869295345141883022),(1040,16711983288),(1041,13577312602188029493265),(1042,3481969),(1043,1278045),(1044,1035946125889290374),(1046,136904768684244),(1052,11806461196059701379097),(1053,11806479192865420607517),(1054,16616688737389691836617105506075492358),(1055,1040432681274695830),(1056,564555066033151200969620537478),(1057,1121528813870252208),(1059,1292586425275514912),(1060,29319698112917294823981070),(1062,10551803340134145040406),(1064,6510321694),(1065,13577312604388730871887),(1066,968374537145409671),(1067,1035925232752582790),(1069,118761685926023),(1071,8486331036855090659496),(1074,1490974),(1075,1121530463808970968),(1077,1080992019110232231),(1078,29319845736439718850330655),(1079,1121528814205984976),(1081,1121530462130938039),(1082,1085495067505336465),(1083,2031646),(1085,37783211944482009621430304),(1087,96768768712870),(1090,29319845686869884500394006),(1093,1121502422705299632),(1094,100616455241874),(1096,1121521666105204940),(1099,9187564043226448634072),(1100,12987070831177165439005),(1102,11806479192865622130720),(1103,105557411618831),(1105,9187518998982964994201),(1106,96218408665227),(1107,11806479192865622065184),(1114,68915892971992665942253714),(1117,864790096045736000),(1118,1121528813870317752),(1121,9187577558973266985127),(1125,129757808771242),(1128,12987016787981905813536),(1129,1121528814205984944),(1131,819705163584626715),(1132,131957033476281),(1134,1121523865061171383),(1139,101167352152230),(1142,7121262966551994310710),(1143,100059182276625),(1149,16175112368),(1151,101167351849095),(1152,4624867290104531573915252033724550),(1154,79172421288017),(1156,1040432130981740683),(1158,1753184),(1162,819684821075894287),(1164,41376602678799061265625369024492331040),(1166,968375087236792467),(1167,1040432681274720431),(1170,136904768422068),(1172,2031830),(1173,98967590600782),(1175,85765866643483),(1178,103916198355110),(1180,13023757126250176700438),(1184,83022188437600),(1185,1121502422369714342),(1187,23878056036510077672480790),(1190,122408351372412926619615298),(1191,123315045737123898500644930),(1193,963823652342865937),(1194,20771215915288153484462596383238602758),(1200,869298093987930257),(1203,1080963428250927248),(1207,53332555817038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387196,get4 s2387196 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387196 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23fc045c0e10b15 0x6c10f8055054a 0x6437383810e92 0x21c076844c8037) (w 0x90424485270b62 0xd8439d85430f3e 0x1a403d81450c32 0x189c056c0350ed6)) (q (w 0x4a407180e10b16 0x19043b5803505fe 0xe043a4867b01be 0x1e2c06680190dce) (w 0xa0c46140b78036 0xa9400d826f01cf 0x1b9c1c080b70546 0xa1200dc00f0032))) (q (q (w 0x6c0be82a304da 0x1d2405b82a5035a 0x6e00c86e70702 0x11ba045c0e30115) (w 0xc428980b78926 0x6bc15080ed8302 0x64373808b0e92 0xd843cf86c482a3)) (q (w 0x204c034807b028a 0x1d343a4800503d6 0x19ec0ad80190dce 0x20420bec76b006a) (w 0x70e23c88bd07da 0x70c3c580ad1211 0x1dac01a867b02b6 0x5440be80df0c82)))) (q (q (q (w 0x2b600c86e7019a 0x143428e80a301e1 0x1dc0f884730316 0x12bc25882750562) (w 0xc1c18481450a5a 0x16042a38535104a 0x175c3d885bd0b6e 0x4da051c3a702b6)) (q (w 0x43c32d805d0172 0xc1c0a082e3024e 0x9142c085470f66 0x152430c85d9085e) (w 0x11c40e8806d0962 0x101c20584fb0026 0x1ddc1d380a307f2 0x6c11186a70e52))) (q (q (w 0x1dac01a867b02b6 0x37c32080430e76 0x1b9c066815102fa 0x4e05687850032) (w 0x1ecc03682710179 0x91c125861906c2 0x2b4009878b04a2 0x19ec0ad801b0e76)) (q (w 0xd2009c76b006a 0x1132051c701034e 0x15fc3ee80ad86c2 0xa0c27c83f90146) (w 0x88c12882470f66 0x1dac01a867b02b6 0x6c15281a50546 0x28e00c86e70026))))) (q (q (q (q (w 0xa8c41f80e70549 0x28c00c86e70026 0x11c41fc84fa8173 0x20943ee84b1089a) (w 0xec40d8857d0afe 0x2e43d982450c32 0xa940d280a30f16 0x88c33d815b0026)) (q (w 0x1b9c01a876b0036 0x44c0a140138032 0x20604083608037 0x1dac04085ef0c31) (w 0xb1415d87b303ca 0x20600c86e70026 0xd43b5816501dd 0x4c16386410f26))) (q (q (w 0x20604080190dce 0x2042de85810619 0xb1c32081650552 0x4c3c980350ed6) (w 0x32a040c0190dce 0x20ec182865b05c6 0xd43b5864102ca 0x34420589548147)) (q (w 0x14b4226844b019e 0x15dc2bf879f0fba 0x1cec1b0867b0146 0x14c028861902ea) (w 0x3c021808100f6 0xbfc35387290eee 0x19040b282bb0552 0x643738013058e)))) (q (q (q (w 0x10e3c980350ed6 0x253c040c0cf0a1d 0x50c0a2804f0816 0x19ec1cc844d0896) (w 0x5c03e873b06c2 0x59435387290eee 0x1e7c03480350ed6 0x15fc3ee85770be6)) (q (w 0x253c027850e80fb 0x9ea051c44b0732 0xe9c1d0878b0bfa 0x102c051839f088a) (w 0x139c35387290eee 0x4c163864102ca 0xd43b580190dce 0x3fc22440a38f26))) (q (q (w 0x51406880a30173 0x91439d867b0286 0x59416282bb0f66 0x1e7c03480350ed6) (w 0x15e42f685770be6 0x162c04f857f0fba 0xb1c320879300fa 0x10c00c86e70026)) (q (w 0xb1c320807d00fe 0x1e4c00c86e70026 0x594154830d0086 0x1b9c00982c70c82) (w 0x1e4c01a876b0032 0x1cec07f88d08087 0xb1c32081650ed6 0x1e4c01a876b0026)))))) (q (q (q (q (q (w 0x15fc3ee80190dce 0xaa4361878b061a 0x59416282bb0f66 0x1b9c00982c70c82) (w 0x1e4c01a876b0032 0xaec3d981e70086 0x643738013058a 0x10e0e683668027)) (q (w 0x4a432082b30f55 0x20fc06680df0cf6 0x24a401a82ff0ed6 0x88c40980690f22) (w 0x4c02381af0432 0x1eaa03ec0190dce 0x33406f867b0252 0xbfc3b580190dce))) (q (q (w 0x1f74226409f806a 0xc243db857f09da 0x1e2c30c81670762 0x9f43d98247048a) (w 0xaa404f82a7039a 0x864034822300fa 0x24a401a876b1026 0x4c02381af0f22)) (q (w 0x2a203ec0190dce 0xa9403e80a38926 0x1b9c0098047035e 0x9f403e81bb0032) (w 0x11c0d782a5054e 0x2a600c86e70026 0x22a05ec15b0cf5 0x24a403e80a903d6)))) (q (q (q (w 0x4e00c86e70026 0x13aa03ec5850289 0x1b2a045c2bb0c66 0x2a633d8013024a) (w 0x32e01a80bd0ed5 0xe7c39d89390899 0x4c365876b0976 0x39e33d80cb019a)) (q (w 0x3ec1c9838f0271 0x1cea078c41f066a 0xd64236819d128e 0x196c407886f01e2) (w 0xa2c266828d0bd2 0xaec27588bd0f26 0x88c12b825d0f66 0x1b9c3bc847901ce))) (q (q (w 0x1b2c01a876b0032 0x1d2406580cd0026 0x19ec3a680051252 0x1c2c1d3884681cf) (w 0x32c33d80050e76 0x1dac00986cb019a 0x39e3a680e70f16 0x1dac20584070081)) (q (w 0x153a078c0130d96 0x1034205810f880e 0xe64226844b06f6 0x43e206810e826f) (w 0x3ce07982790d69 0x13941598839013e 0x4c36580350d4e 0x43c2bb85410a66))))) (q (q (q (q (w 0x16c409b83a50742 0x5142a185a10f3e 0x32c054867b019a 0x37c320845f0e76) (w 0x1dac07383e30dce 0x5463bb87290032 0x11240a8894d0f25 0x4dc1d283a1021e)) (q (w 0x1ca43bb845f0e76 0x37c32083e30ed6 0x168400c86e701ce 0x5143cf85b10a86) (w 0x19ec06580cd0152 0x1124218875c821f 0x2a40a2879f0b62 0x32c3b5867b019a))) (q (q (w 0x1f5c0f7807c826f 0xab415886b50316 0x27c079830480fb 0xd4353877700fa) (w 0x37c32080130d96 0x14cc00c86e701ce 0x5143cf85770a82 0x19ec06580cd0152)) (q (w 0x161c1d2873a80fb 0x11241bf813700fa 0x1dac3948777089a 0x2a40a2879f0b62) (w 0x1f633d80cb019a 0x13143c9894f0a01 0xab418084f90a22 0x1a9c39487770552)))) (q (q (q (w 0x2a40a2853f0bda 0x102c1fc80cb019a 0xd4112822b0ed6 0x37c320807d01e2) (w 0x19ec00c86e701ce 0x43c02380130d96 0x1dac1d0873a813f 0xdec1cc873a81e7)) (q (w 0x16843b580f30896 0x5143cf85b10a86 0x19ec06580cd0152 0x8ac04f83050526) (w 0x1e7c2bb807d01e2 0x37c32080a9028a 0x1a9c394877701ce 0xd43b580190dce))) (q (q (w 0x32c06680130d96 0x3c4056407d8cf6 0x6437380df0c82 0x16c401a82310ed6) (w 0x186403581450f3e 0x33400986cb00fa 0x2b204fc67b0196 0x1dac04f874d000a)) (q (w 0x1ac0a2879f0b62 0x19ec03e86190196 0x1f600986cb019a 0x13400f81bd1079) (w 0x50c107820d014e 0x9d42a387f3028a 0xc241838125013f 0xd435387290eee))))))) (q (q (q (q (q (q (w 0x16f42c080130d96 0xda054c76b089a 0xc1413c80f7069e 0x142c29880d7055a) (w 0x13c28280070a36 0x50c05383eb0042 0x1e438581bf0732 0x2a4118822b0e76)) (q (w 0x16042a385350be6 0x1ddc22685bd0b62 0x1dac00c86a70e52 0x1e00986cb006a) (w 0x8601a82ef0f25 0x118c224880b0739 0x8441f481a3129e 0x14340268111009e))) (q (q (w 0x29c3f980790232 0x155428885470e16 0x84416c8178806f 0x155c01b8001003e) (w 0xc1401086b50a16 0x6435387290eee 0x1dac00383a500f2 0x1fcc01a82250456)) (q (w 0x4c36585470e16 0x253c02540018e76 0x1ca43bb87930043 0x36a01bc0350ed6) (w 0x159c01b82b501a2 0x1ddc28585110a56 0x8ac00c86a70e52 0xc0400986cb044a)))) (q (q (q (w 0xcc1524037806a 0x1064242804b87ea 0x190442187490faa 0xdc15782ad0f22) (w 0x151c38580010552 0x1f401a80190dce 0xe9400986cb073e 0x88c3b580070e76)) (q (w 0x190403387be8003 0x1de413882ad0f66 0xa943734037806a 0x142a027c07d0032) (w 0xac04b803701b6 0xcc0db8025002e 0x1ca43bb82a9009e 0xd400986cb0d4e))) (q (q (w 0x121411188430e92 0x19444883f4802f 0x6dc012802b012e 0x1f400987790066) (w 0xb404b40258e92 0x18c1fa8347004e 0x13c15d84f30f66 0xc14093865b004a)) (q (w 0x1b9c2418485002e 0x1d2403e80350032 0x88c25d82231086 0x1e441e98792802f) (w 0x42de8449002e 0xd435387290eee 0xd841cf80130d96 0x1dac003873b074a))))) (q (q (q (q (w 0x1e4c05c876a8003 0x6000857f0fba 0x253c28885d504ed 0x1ca43bb84970f26) (w 0x12e401a876b0d4e 0x4c36582250456 0x88c3b58449006a 0x1e7c2f685770b62)) (q (w 0xe7c00081430a7e 0xe9400986cb00f2 0x63b580070e76 0x29c00f804d0a1d) (w 0x1c2c0a1820f041a 0x1e03c879f0f5e 0x5e3b580ff0f25 0x16f42c0809f0611))) (q (q (w 0x400b84491006 0x1ca43bb873b00f2 0x1b2c01a876b0d4e 0x26a000c67b0026) (w 0x1e741a340178296 0x1ecc35d801707fe 0xcc15282bb058e 0x10e403e82ff07ea)) (q (w 0x88c00c86e7008e 0x4c36582310c32 0xfe4002874d006a 0xb1c02540178002) (w 0x10e400b80f10c82 0x4c00c86e7008e 0x143a683f900fa 0x101402040178002)))) (q (q (q (w 0xfc417387910812 0x1f400986cb0ed6 0x7e002874d07f2 0x9c428882db0041) (w 0x1a9c39487770f66 0x12e2010c0350ed6 0x5c00f82230946 0xb0c0ec40258002)) (q (w 0x1e4a013c1ab08fa 0x1024112822b0042 0x1e442068641004e 0x8c430c876b1086) (w 0x88c01a80130d96 0x1b9c00b8001003e 0x168a00bc0250032 0x6fc1848307013e))) (q (q (w 0xfd408383370aee 0xd435387290eee 0x143a683f900fa 0x19ec00986cb00f2) (w 0x41c2d880ee803f 0x4c36580790ed6 0x143a683f90cf6 0x5c000873b073e)) (q (w 0x80442140018f26 0x128c469400590de 0x1c044538798802f 0x14dc28883250b96) (w 0x12bc13a81c103e2 0x16044128309060e 0xcfc22685bd0b6e 0xd43b586a70eee)))))) (q (q (q (q (q (w 0x1b2c000878b026a 0x7040af40218026 0x1dac0b98020804b 0x8622f80010f16) (w 0x1dac01081730675 0x1b2c000878b006a 0xe9c00f40218026 0x43c581350ed6)) (q (w 0x1cec01080130d96 0xc2404f8306803f 0x21ac15240218b02 0xb1c1fa84fb06b6) (w 0x16f422640278832 0x19ec07880790042 0xd435387290eee 0x1cec1d386cb026a))) (q (q (w 0x9c320878b0ed6 0x400f8749008e 0x64373801300fa 0x63b58035017a) (w 0x4e08283890139 0xe6a00fc08f0271 0xae1d3844d1016 0x10b2016c0e30d1d)) (q (w 0x3442040338b5a 0x79c361400d8022 0x2c4347400d801a 0xd605a83c68023) (w 0xde09481530e1d 0xce09080330f81 0x10602f82d10de9 0x20740d2805500fd)))) (q (q (q (w 0x194c0a787428097 0x1d0a026c0590cde 0x136026860b12a6 0x12ea027c4350891) (w 0xe9c226405988fa 0x19e4b3831480bf 0x154110807b04c9 0x1f63f5811680ab)) (q (w 0x45c08987eb028d 0x27e26c8000812f 0xf2053c365090d 0x24400f403d82d2) (w 0x2460b7809c803f 0x4a431b80370ce5 0x224420d80e4806f 0x2b642886728153))) (q (q (w 0x1a428187e50289 0x10d443640b5914a 0xd241a684aa8173 0x26416081b8817b) (w 0x35e0d781ca8197 0x1cbc33683bd0e61 0x34c22383f90292 0x208412688b506e6)) (q (w 0x250c05980cd0582 0x24d418a40db8132 0xb0437880d701b6 0x19ba065c0cb0132) (w 0x24d422340d78aea 0x1f442640db8582 0x7400a873080fb 0xc5a065c0cb01cb))))) (q (q (q (q (w 0xf6a073c2b706e6 0x39e073831b04aa 0xc6c09582551255 0x3be16087e3088e) (w 0x3c620184c10a71 0x15ac40685ed05ba 0x10d43e081210a7e 0xa8c066888481e7)) (q (w 0x3424780a1073e 0x4840798069043a 0x1cec39784350cda 0x1cfc160873111f6) (w 0x222c17180ef0292 0x394378824f0132 0x121410440ef8196 0x93c04c82c101de))) (q (q (w 0x19a065c0cb01ca 0xadc17b80d502da 0x356234886a80cf 0xd0200cc4dd0031) (w 0x56421240e58652 0x3de09d852281df 0x232c25b84670929 0x86425186c300ae)) (q (w 0x39202bc24703ce 0x37c01340e5865a 0x12e124804a804f 0x50a07bc2c101ed) (w 0x1ae03582310f4a 0x17a07fc4790411 0x14540a341078fba 0xf6c0f482a0821f)))) (q (q (q (w 0x26416084e70342 0x3561ad80d48223 0x217a08cc2fd1115 0x49604c82c100ea) (w 0xb04092819103f9 0x25040c041258132 0x1d9c0928943054a 0x7400a80990582)) (q (w 0x195c03388e6824b 0x3343398079012e 0x250c15282670dee 0x1dbc04c82c10196) (w 0x2432033c01d002a 0xa7c14e80d507ee 0xb0405d801d002a 0x247448640978132))) (q (q (w 0x19c0d9869f012e 0xb0400e8015024a 0x3b441f40978132 0x26416081af123e) (w 0x34c05384f68177 0xb04030828f0506 0x2644a180970176 0x1d448e8748814f)) (q (w 0x26416080bb014e 0x27c2c44075812e 0x2ec05381ad00ea 0x27c3b34075812e) (w 0x1d640668044812f 0x2404f83cf0f12 0x140c3a48075001e 0x1bf2053c0a5012e)))))))) (q (q (q (q (q (q (q (w 0x182053c0a7013e 0x93444588c30516 0x18605380990582 0xdcc10b81e505f9) (w 0x222c18d816d00c2 0x264160824d00f6 0x195a030c0a700ea 0x3340b6867300fa)) (q (w 0x250c15280db04ce 0x1f637b80990582 0x6440c786930231 0x1dbc03e81b710ae) (w 0x29c030801d002a 0x18603a80090132 0x84c0e2828b07bd 0x139c0d088c310ae))) (q (q (w 0x111c18d80db0012 0x26416080610292 0x52403e406180ea 0x208a03ec09901b6) (w 0x18dc33987530b3a 0x29e3b486f70c1e 0x29c2a480b50cf1 0x2a40288395085e)) (q (w 0x11bc2468491114a 0x52407d816308e2 0x111c1dd80d309ee 0xc2c12688b50f96) (w 0x33403383810446 0x6840658943054a 0x2404c82c109ce 0x19e0308075001e)))) (q (q (q (w 0x13dc46e81ff0b99 0x2414037855d08e2 0x26416087970c1e 0x543b480cb033a) (w 0x18403381af003a 0x1e428a801a814f 0x43a054c1490ce6 0x33433980790226)) (q (w 0x195c0548447027e 0x3c00481ab1202 0xb0427381a100ea 0x7400a86f7014e) (w 0x19c0ce8061035e 0x2a43f780990196 0x195c37b819d0196 0x240d580a71202))) (q (q (w 0x139c0d08075001e 0x7400a80990582 0x2a60308067035e 0x17b43b582eb0ea5) (w 0x6c29f856b101a 0xc6c339814900f2 0x1dbc06580a90446 0x29c48086570dee)) (q (w 0x1d400780090356 0x26416084e70342 0x19c0d7801d002a 0x3fc07b400980c2) (w 0x26444580090582 0x32a030c20b0037 0x19e37b814908aa 0x1bc10785610ff6))))) (q (q (q (q (w 0x88c0ce80cb0c1e 0x444095844704be 0x184004825504b6 0x19a030c0150132) (w 0x5429080e70a86 0x18416089430012 0x19ca033c09909ce 0x5dc1b583c30066)) (q (w 0x76c0ee81df092a 0x19c2af820f041a 0x1d9c22784b30292 0x13ac27b80e704e2) (w 0x239c3b582230ea6 0x1bc00d87cb0a42 0x1dbc37b807d0c1e 0x2cc00a87630e46))) (q (q (w 0x82c0308943054a 0x26416084e70196 0xe0404b40158012 0x2641608009049e) (w 0xe1a00dc015003a 0x12e424a83750766 0x120c25181e700ae 0x113c29089250222)) (q (w 0x74004824f0702 0x65404c82c1002a 0x1fb444c859080af 0x1d4444c865280c3) (w 0x1e7c2d88061123a 0xc6c0a480d7028a 0x2400a801d049e 0x33447f80690036)))) (q (q (q (w 0x18604c82c10546 0x1ec03083e30e91 0x21cc1fc80fb02e2 0xbf4050828b0546) (w 0x93c18d88090702 0x2641608015003a 0x442030c0570012 0x18427e82f70096)) (q (w 0x5400e880911fe 0x15c04c82c10012 0x151c02080a48097 0xfe441384490b7a) (w 0xa2c1518873019a 0x20743a780a105ee 0x68402b804b043a 0x5241c0880909ce))) (q (q (w 0x5400e824f0636 0x6c04c82c10012 0x561df84288013 0x1fa00dc4650851) (w 0x1c62007c00b001e 0xbcc38240418796 0x1cba025c8150c9a 0xe242cc405792de)) (q (w 0x242f8406187b2 0xc4438a406780e2 0x1560f5805480e3 0x18623c8061112d) (w 0x1d608582870209 0x1b6a03ec92f0229 0xe2c421407f91ae 0x55c035409991a6)))))) (q (q (q (q (q (w 0x22743d087a880d7 0x29e005868a8143 0x83a054c233067d 0x2ce11a84b108c2) (w 0x2d60f485970a11 0xd1400580311119 0x3d2018c493016e 0x1fe205bc0690426)) (q (w 0x2040b540bb84fa 0x4602980108103 0xdcc14381750261 0x2448f81af0572) (w 0x2da028c05100f6 0x1c541d5882308e2 0x193c02888bb048e 0x17b441285a105d6))) (q (q (w 0x14fc2a1856b101a 0x1c6c3868121028e 0x1ec38486050002 0x334376868f0cd2) (w 0x88c034891f038e 0x204c00881af0432 0x201a008c0090ff2 0x1fe4004801101c2)) (q (w 0x6bc0bf80308023 0x201a008c01103d6 0x46004801110aa 0x2012018c009100d) (w 0x23fc0c080550116 0x16ec136827d111a 0x2400881af0e22 0x914007826e80a3)))) (q (q (q (w 0x444098051032a 0xb4446400f8086 0x3c0f581f504da 0x6bc00487110086) (w 0x28c2dd400f8022 0xe0410c827d03ce 0x1c440088031001e 0x3e00486b7035e)) (q (w 0x247a008c47f05f5 0x10cc34c402d84ce 0x245430040318862 0x15616f861a80a3) (w 0x1ee09082e905b9 0x3ca051c24710fd 0xfc01340b785d2 0x45c3324027858e))) (q (q (w 0x16f443d8517097e 0x1bac1768899087e 0x1b4432583f902ba 0x1064263403f8dba) (w 0x17c201fc03f0c52 0xfe01f80cb89b6 0x3341df81cf07ed 0x1ea4201806900a2)) (q (w 0x22441c886db0f82 0x19c2a385ab0832 0x112426d85bd0b62 0x1b4433286dd07f2) (w 0x34e3708389085e 0x18a436982d3062d 0x24206ac15502b6 0xbdc36688ed0076))))) (q (q (q (q (w 0x18a43698601025e 0x5540ad815901aa 0x199436e803f01a6 0x24627486e10712) (w 0x1b72069c6c70c51 0x35e3258665029e 0x1f1206dc8ef0c01 0x1b8408684170836)) (q (w 0x122c36940e18292 0x314076c8ed01cf 0x26c03280e101eb 0x26e06b8149012a) (w 0x524096831301cd 0x135437440e181ae 0x43420b841b0be2 0xe340a486e101c2))) (q (q (w 0xbdc476408f811e 0xe2400f80e701ef 0x35c0a486e1021a 0x26c047809301ea) (w 0x1b4a047c0d70292 0x23c046848b0636 0xa4343408d8292 0xf1204dc0530162)) (q (w 0x35c0a4809d01ee 0x3d4044831a81eb 0x1a1c058848b0da6 0x5240818029011a) (w 0x2440004029811e 0xa402e80530266 0x23c06b8149021a 0x524070809c8053)))) (q (q (q (w 0x3140768029011a 0x4e2014c0d70052 0xb3c47686cd0026 0x35c0a486e10592) (w 0x2064031810101fa 0x4e01480d701ce 0x35c031881901cd 0x26c09840538052)) (q (w 0xb3c47686cd0126 0x3e406b81490592 0x14e014805301ce 0xb3c47686cd12c1) (w 0x14c03a848b0da6 0x35c0a480290026 0x35c36680e68027 0x2009c0130076))) (q (q (w 0x354264402989a2 0x4c0a486dd0cca 0x13fa009c0d301b6 0x17c201dc5790bda) (w 0x1b8426d84e91122 0x1fcc2f9802280a7 0x18042de85b100de 0x21bc1cf83b3089a)) (q (w 0x26425086d70446 0x4c1fc86e50996 0x13a435980530dba 0x83a011c6e309b2) (w 0x11c4236819d0c2e 0xe9c3598223067e 0x4c02f85bd0fe6 0x1b340b6831680bb))))))) (q (q (q (q (q (q (w 0x236424080a90da6 0x12a400983f908e2 0x1b340b6831880c7 0x83c11986d30212) (w 0x17430b846d033a 0x17c2de87f30d66 0x185c1cd405d8026 0xeec031805d066e)) (q (w 0x13a437186b3007e 0x16c42f983a70952 0x4c01186dd00be 0x724236405d87f2) (w 0x27203ac1cf012a 0xcdc23681b50392 0x1d603a80690056 0x199430b82330041))) (q (q (w 0x18c03a816d0da6 0x1b5434286df00ca 0x17c2de83a70652 0x2ca031c3f90026) (w 0x126c024805b08a2 0x214043822d06aa 0xbc11a83c100de 0x209402e80630c02)) (q (w 0x16dc3f985290be6 0xe9c02f85bd0b62 0xfc091801307f2 0x1acc02983770dba) (w 0x17c420c84e70dd6 0x1b8c01184e909b6 0x94404c40238dae 0xfe21a86ea805f)))) (q (q (q (w 0xb7417081ef03c1 0x156c01f84030986 0x33c28b85ab0a1a 0x17c2eb85bd0b62) (w 0x1cc01786e5074e 0x1a1436b805100ee 0x1b8c09080130daa 0x1b4406584190c52)) (q (w 0x1b74029820b0cca 0x1baa011c02307f2 0x1f043cf85b1009e 0x1b7400983f90046) (w 0x13a436d86d10cca 0x219c14480b48047 0xbe1258247117a 0xfe02585d30e35))) (q (q (w 0x1df2024c7d30ee1 0x594226404f89a2 0x15fc16387dd0c76 0xaa418184dd00a6) (w 0x13c416882107f2 0x1d9422c83330662 0x64c35888bb05d2 0x88c0008199032e)) (q (w 0x116425a88fb073e 0x29a027c6fb08b6 0x124370405181c6 0x41a024c4dd09b2) (w 0x18ec39a857f02ca 0xaa416383f90606 0x1b843be81a1105a 0x8cc00084dd09a2))))) (q (q (q (q (w 0x1d9422c8333003a 0x1ac4174804f0eea 0x65c0cc81931176 0x115c024404f8df6) (w 0x126027800108b2 0x12400480190dc1 0xfc02586ec8093 0x183c3ed844a807f)) (q (w 0x1b4402286ea8097 0x199400986dd0db6 0x14e19783c8809f 0x224202dc0490669) (w 0x1242dd405d8092 0x196024874e80c7 0x203a006c0490019 0x1240fa406f8092))) (q (q (w 0x186024806080eb 0xba042c0490169 0xcc390402f8092 0x426c87248067) (w 0x1c7403c80328093 0x56c190831f0dde 0x1c8c00487070cd6 0x181a019c0190daa)) (q (w 0x226034872702c2 0x1c741ce879b00da 0x1c8c18f831d0b46 0x6436a81af0cd6) (w 0x23602480330d72 0xe743cd83a90111 0x22618f831d072e 0x1c9c01283a70961)))) (q (q (q (w 0xc1c172830904e2 0x10c111807502c2 0x204c10f86070dde 0xc8c348806900da) (w 0x117c383866b02b6 0x17cc2e7808d0b02 0x1240d7808909a2 0x2439180330d72)) (q (w 0x10e00080190daa 0xc24031822310fd 0x20fc154827d058a 0x10c0a280cd0ff2) (w 0x56c00084d10e56 0x1c8c00487070cd6 0x1ae400c86d5035e 0x151c2c080490066))) (q (q (w 0x50a019c71d011a 0x15c2021c073023e 0x2492024c033019e 0x2462031c481058a) (w 0x9c01b843500e2 0x1c5438d84970e1e 0x129402e87090946 0x9e03188bb0e1a)) (q (w 0x1c428384350e19 0x1c5423884c50e1e 0x125c45e84fb09f2 0x18e01382bb0e36) (w 0x57c33480bd037d 0x20942578229045e 0x11342d885b70be6 0x1c240388037097a)))))) (q (q (q (q (q (w 0x106438784a10e2a 0x9c403183f900ba 0x139c24b868d004e 0xc12013c00f08be) (w 0x20b2031c1410f42 0x143a044c84304c6 0xcc34c408d8066 0x246019858e811f)) (q (w 0x1412049c0330a99 0xcc33040958066 0x276019894e8137 0x82053c033033d) (w 0xcc0b540218066 0x1e01980068153 0x202018c0330061 0x1ac00e40338066))) (q (q (w 0x20626c878880d7 0x22a058c4d10f29 0x1e400e408b835e 0x11e401780888167) (w 0x10d43f287c08113 0x9d41a98024816b 0x16c4183830900be 0x2ec41f405f8aee)) (q (w 0x16612e80588177 0x21e18480e9010d 0xcc2b9818705e9 0x34421a84330152) (w 0xdb42a8808e817b 0x17cc1cd8399067a 0x8e405e844b0b62 0x3440758309060a)))) (q (q (q (w 0x151c02187c1028a 0x89c20584070b02 0x29c42940bd874e 0x31611f823903c6) (w 0x12c425781f100bd 0xc2bb80c5060e 0x17040a1833d0f3e 0x24c21a84230aa2)) (q (w 0xe64041844b011e 0x168c2de85d90736 0xe9c2058407017a 0x176405384ae8007) (w 0x3ac3d482f48107 0x151c1838309055a 0x502041c0830b02 0x78c08d84b10a7a))) (q (q (w 0x6140c48049011a 0x24c2b985c10106 0x10d421b84330152 0x1cc1d3840b080e) (w 0x10aa041c00300ee 0x1502046c44b0fd2 0x502047c0bf0156 0x4a021c0430092)) (q (w 0x4004801389ba 0x29e1b887668127 0xda055c0930f8d 0xe604980ab0072) (w 0x87c11081cd00e9 0x216c029805a80eb 0x414063800b01ca 0xdc01c814901ba))))) (q (q (q (q (w 0x29a01cc093029a 0x10641a1804109a6 0x14e04980370072 0x24c01b80dd07ed) (w 0x2c20983c880b7 0xdc01c805300b6 0x1344020400b8126 0x106401480408073)) (q (w 0x404980388053 0xf3c06f801280a7 0xf401a405b8016 0x364061849d1052) (w 0x1f1c0a6800b00b6 0x14c04980370832 0x228c009400b8002 0x404980390016))) (q (q (w 0x24c01b80930052 0x22f414488668017 0xa606683dc8027 0x1d4a01ac2e5060d) (w 0x1d441f40378f5a 0xf616383808073 0xe60d780bb0071 0x156034816100a9)) (q (w 0x15402dc0b70f29 0x1e402d4055835e 0x1043818055003a 0x2014274875f0eda) (w 0x1a401c404189a2 0x1040004055819a 0x16e06684ee8083 0x28403d82a90059)))) (q (q (q (w 0x16c3d4853f0ad6 0x66a016c12105d2 0xfc03140418082 0x1344381403f80fa) (w 0xe40c1881280b7 0x18e268875e8073 0x2d203ac02d0161 0x13440bd8795074e)) (q (w 0x1d400e407d80f2 0x106020819b00fa 0x18c02084d10ed9 0x201402984e900b6) (w 0x17c25840418002 0x10f42254053874e 0x173c029405b8742 0x8201ac577006a))) (q (q (w 0x8600e80790466 0x16ac2f680f100f5 0xba42bb85790ad2 0x106020804680a7) (w 0xee24b803b0609 0x22f2023c0cd0281 0x128402e808904c2 0x17e002884310de)) (q (w 0x1cfc30e881b099d 0x21c29640638ede 0x229c301862b00da 0x1b62c085470a52) (w 0xdc01682e900d5 0x12c3d886f70ea6 0x1b445386f0806f 0x18c01b85bd0b02))))))))) (q (q (q (q (q (q (w 0x88c1fc84190046 0xee41318099105a 0x19c02f839f027a 0x10423c84dd09b6) (w 0x21402e8012806f 0x1443780590942 0x7c00b8084800b 0x13c01f80110872)) (q (w 0x334154828907c2 0xb9c1f888bd10ce 0x4f403780610822 0x136c0338005073e) (w 0x401b804109ba 0x4626e86dc800b 0x109c1e18269011d 0x24401980950086))) (q (q (w 0x23404184330062 0xc203807300ee 0x79c03240038816 0xb405980f28027) (w 0xe9c3c786ff05d2 0xba402980ae802f 0x1ce4378873f00ae 0x5e2298017003f)) (q (w 0xb405784210039 0x1d4c3b7876905d2 0x18aa018c6f70e62 0x88c213803d0152) (w 0x1a2437c84b10746 0x57c11f83088067 0x139c0198353004a 0x2bc178868908be)))) (q (q (q (w 0x86415d8012804b 0x120425882230702 0xaa009c1af08e2 0x204419b803900d2) (w 0x8401280130fa6 0x160441285ed0d02 0x112c2de85b70b66 0x1bd438286ff086a)) (q (w 0x2ca009c6f90d12 0x1d6c3c780b5005a 0x175c02a88488043 0xc4518644804b) (w 0x1dfc357802507f2 0xf8c22f84e7005a 0x1abc01a40038242 0x8cc1da85ff0f3e))) (q (q (w 0x117c2738003003a 0x12403b81448007 0x13ba012c11d0136 0x18d40548025008e) (w 0xfe43aa869b1146 0x17841a6809c804b 0x741198007037e 0x1ec4225805b004a)) (q (w 0x15fc3cf85f30fba 0x1d8417480af0aee 0x84001869b0eaa 0x7c39740038026) (w 0xc26d8066800f 0xe0188017000e 0x1b42003c4dd0fc1 0x1374375401389ba))))) (q (q (q (q (w 0xfc42d58014802f 0x112c06680230b62 0x10d402284dd00ce 0x1b6a00ac1210172) (w 0x4c00b801509ba 0x1040018011000e 0x1bf2001c001000a 0x3240c6400589b2)) (q (w 0xd9c028800d0c92 0x88c1548615003a 0x229c44e80ef00f2 0x14c03484d90396) (w 0x2e421a80f300ce 0x14090808105d2 0x1d62003c0030002 0x1c001800d89b2))) (q (q (w 0x1f7401440078002 0x6a41d388d1008a 0x48404082e9086a 0x1c00181cb000a) (w 0x160008003001a 0x160028003012d 0x400280030dc5 0x1616283668007)) (q (w 0xaa4262803b11a5 0x22f4433802f05d2 0x13a2003c0230dd6 0x6c372400d8012) (w 0x8c37582e7086a 0x1b5c36d83f1077e 0x1802008c0090046 0x1f841d4847910ea)))) (q (q (q (w 0x13c00486d7073e 0x136c0338011019a 0x6436e807f001a 0x3604980090002) (w 0x400680090dc5 0x72004c00910ca 0x1f4c00e400d835e 0x4e051801c8023)) (q (w 0x7200ac08b0039 0x1c00e4005800a 0x2e005804c800f 0x2437680030ccd) (w 0x6e004846b002f 0x1c4a00ec0090005 0x199200fc00909b2 0x6400486d30006))) (q (q (w 0x84007801e8043 0x1f7405688d0803f 0x136433b80af0afe 0x19e4339867f05d2) (w 0x2400b80030cda 0x5e000801f0042 0x1c6c00fc0b50e19 0x19a43878071113e)) (q (w 0x8600b801b0012 0x8cc33f85ff0ce1 0x19b433c8673074e 0x2400d80210006) (w 0x136c0054003802e 0xe00080030017 0x5e004804110ed 0x74004809f0e25)))))) (q (q (w 0x4c2cb4021814a 0x4400a800d000a 0x11e400c86d1000b 0x3c369400d8006) (w 0x1a007c0190012 0x64006800f000a 0x7a002c00308f2 0x1b4c013886f073e)) (q (w 0x24403871b0032 0x24387889f0006 0x5c01080050036 0x302002c001003a) (w 0xc33f8673015a 0x19a433380170042 0x400580050012 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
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
  have u123 := (R u59 Z3018 59)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u117 Z3152 117) 125) 127)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have good : Claims4 f s2387196 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z1115 82),Z2230,Z3901⟩,⟨Z353,(R u82 Z1322 82),Z2682,Z3981⟩,⟨Z607,Z1617,(R (R Z3200 u61 61) u64 64),(R (R Z4062 u93 93) u121 121)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1918 34),Z3619,(R Z4152 u126 126)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1181 u95 95) u119 119),(R Z2275 u112 112),(R Z3919 u79 79)⟩,⟨(R u1 Z408 1),(R (R Z1389 u95 95) u123 123),(R u117 Z2782 117),Z4006⟩,⟨Z634,(R u34 (R u1 Z1668 1) 34),Z3373,(R Z4083 u109 109)⟩,⟨Z936,Z2013,Z3684,Z936⟩⟩,⟨⟨(R Z191 u66 66),Z1202,(R (R (R Z2378 u109 109) u112 112) u126 126),(R Z3937 u121 121)⟩,⟨(R Z484 u2 2),Z1427,Z2922,(R Z4025 u112 112)⟩,⟨(R (R Z747 u31 31) u47 47),Z1781,Z3463,(R Z4114 u109 109)⟩,⟨(R u18 Z985 18),Z2070,Z3794,(R u18 Z985 18)⟩⟩,⟨⟨Z277,Z1229,(R u59 Z2603 59),(R Z3962 u79 79)⟩,⟨Z554,(R (R Z1473 u31 31) u61 61),(R u63 (R u59 Z3036 59) 63),Z4043⟩,⟨Z793,(R u98 Z1837 98),Z3542,(R (R Z4132 u109 109) u126 126)⟩,⟨(R Z1046 u53 53),(R u98 Z2163 98),Z3855,(R Z1046 u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1126,Z2240,(R Z3906 u103 103)⟩,⟨Z382,(R u82 Z1329 82),Z2697,(R Z3985 u93 93)⟩,⟨Z615,(R (R Z1631 u31 31) u64 64),Z3321,(R Z4067 u103 103)⟩,⟨(R u18 Z890 18),(R u98 Z1942 98),Z3635,(R Z4157 u126 126)⟩⟩,⟨⟨(R u65 Z125 65),Z1186,(R (R Z2299 u47 47) u61 61),Z3923⟩,⟨(R u1 Z420 1),Z1394,Z2859,(R Z4012 u121 121)⟩,⟨Z694,(R u98 Z1735 98),Z3399,(R Z4097 u121 121)⟩,⟨Z951,Z2020,Z3729,Z951⟩⟩,⟨⟨(R u1 Z201 1),Z1213,(R (R Z2458 u47 47) u64 64),Z3942⟩,⟨Z501,Z1432,Z2978,Z4030⟩,⟨Z777,(R u34 Z1800 34),Z3488,Z4118⟩,⟨(R u82 Z999 82),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3816,(R u82 Z999 82)⟩⟩,⟨⟨Z300,Z1254,Z2630,(R Z3966 u79 79)⟩,⟨Z573,Z1504,(R u59 Z3074 59),Z4048⟩,⟨Z814,(R u98 Z1841 98),Z3589,(R Z4137 u112 112)⟩,⟨(R u117 Z1059 117),(R u59 Z2186 59),Z3868,(R u117 Z1059 117)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1155 u31 31) u55 55),Z2252,Z3910⟩,⟨Z399,Z1341,(R u125 (R u117 Z2743 117) 125),Z3989⟩,⟨Z620,Z1649,Z3328,Z4072⟩,⟨(R u82 Z907 82),(R u98 Z1949 98),Z3642,(R Z4165 u121 121)⟩⟩,⟨⟨(R u65 Z129 65),Z1190,Z2330,(R Z3928 u103 103)⟩,⟨(R u65 Z443 65),Z1411,(R (R Z2884 u55 55) u64 64),(R Z4016 u126 126)⟩,⟨Z718,(R u98 Z1740 98),Z3427,(R (R Z4105 u103 103) u112 112)⟩,⟨Z962,Z2031,Z3758,Z962⟩⟩,⟨⟨(R u65 Z221 65),Z1218,(R u34 (R u18 Z2557 18) 34),(R Z3949 u103 103)⟩,⟨Z517,Z1438,(R u63 (R u59 Z3019 59) 63),(R Z4034 u93 93)⟩,⟨Z782,(R u34 Z1810 34),Z3495,(R Z4123 u126 126)⟩,⟨(R u82 Z1009 82),(R u34 Z2137 34),Z3827,(R u82 Z1009 82)⟩⟩,⟨⟨Z314,Z1288,Z2647,(R (R Z3971 u79 79) u109 109)⟩,⟨Z587,Z1515,(R u59 Z3081 59),(R (R Z4053 u93 93) u103 103)⟩,⟨(R (R Z825 u79 79) u112 112),(R Z1875 u53 53),Z3602,Z4142⟩,⟨(R u18 Z1094 18),(R (R Z2219 u111 111) u123 123),Z3878,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z1177 u95 95) u119 119),Z2259,(R Z3915 u121 121)⟩,⟨Z403,(R u59 Z1357 59),Z2767,Z3996⟩,⟨Z630,(R (R Z1656 u95 95) u128 128),Z3341,Z4077⟩,⟨(R u82 Z914 82),(R (R Z1982 u47 47) u55 55),Z3661,(R u82 Z914 82)⟩⟩,⟨⟨Z172,Z1197,Z2339,Z3932⟩,⟨(R u65 Z450 65),Z1423,(R (R Z2909 u119 119) u128 128),Z4020⟩,⟨Z723,Z1752,Z3456,(R Z4110 u103 103)⟩,⟨Z967,(R (R Z2059 u103 103) u112 112),Z3762,Z967⟩⟩,⟨⟨(R Z270 u2 2),Z1225,(R u98 (R u82 Z2583 82) 98),Z3957⟩,⟨Z542,Z1455,(R u63 (R u59 Z3029 59) 63),Z4039⟩,⟨Z786,(R u98 Z1827 98),Z3521,(R Z4127 u109 109)⟩,⟨Z1021,(R u98 Z2154 98),Z3832,Z1021⟩⟩,⟨⟨Z320,(R u18 Z1305 18),Z2678,(R Z3977 u79 79)⟩,⟨Z594,Z1540,(R (R Z3120 u123 123) u128 128),(R Z4057 u93 93)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1906 34),Z3615,(R Z4148 u121 121)⟩,⟨(R u82 Z1108 82),Z2223,(R Z3897 u79 79),(R u82 Z1108 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u82 Z1119 82),Z2233,(R Z3902 u93 93)⟩,⟨Z375,(R u82 Z1323 82),Z2690,Z3982⟩,⟨Z612,(R (R Z1628 u31 31) u64 64),(R (R Z3201 u61 61) u64 64),(R Z4063 u93 93)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1922 34),Z3620,Z4154⟩⟩,⟨⟨(R u65 Z115 65),Z1182,Z2285,Z3920⟩,⟨(R u1 Z411 1),(R (R Z1390 u95 95) u123 123),(R u117 Z2783 117),Z4009⟩,⟨Z671,(R u34 Z1714 34),Z3375,(R Z4085 u112 112)⟩,⟨Z941,Z2014,Z3688,Z941⟩⟩,⟨⟨Z194,Z1210,(R (R (R Z2379 u109 109) u112 112) u126 126),Z3938⟩,⟨Z486,Z1428,(R u59 Z2928 59),Z4026⟩,⟨(R (R Z748 u31 31) u47 47),Z1792,Z3464,(R Z4115 u112 112)⟩,⟨(R u18 Z986 18),Z2083,Z3799,(R u18 Z986 18)⟩⟩,⟨⟨Z287,Z1231,(R u59 Z2614 59),(R Z3963 u79 79)⟩,⟨Z558,Z1500,(R u63 (R u59 Z3037 59) 63),Z4044⟩,⟨Z795,(R u98 Z1838 98),Z3543,(R Z4133 u112 112)⟩,⟨(R Z1048 u53 53),Z2170,Z3856,(R Z1048 u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1129,Z2241,Z3907⟩,⟨Z388,(R u82 Z1332 82),Z2699,(R Z3986 u93 93)⟩,⟨Z616,Z1643,Z3323,Z4068⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1943 98),Z3637,(R Z4162 u121 121)⟩⟩,⟨⟨(R u65 Z126 65),Z1187,(R (R Z2300 u47 47) u61 61),(R Z3924 u93 93)⟩,⟨Z429,Z1400,(R (R Z2880 u55 55) u64 64),Z4013⟩,⟨Z695,(R u98 Z1736 98),Z3405,Z4099⟩,⟨Z952,Z2021,Z3733,Z952⟩⟩,⟨⟨(R u1 Z205 1),Z1215,(R (R Z2459 u47 47) u64 64),Z3944⟩,⟨(R Z509 u66 66),Z1433,Z2989,(R Z4031 u121 121)⟩,⟨Z779,(R u34 Z1801 34),Z3489,Z4120⟩,⟨(R u82 Z1000 82),(R u34 Z2126 34),Z3817,(R u82 Z1000 82)⟩⟩,⟨⟨Z308,Z1259,(R (R Z2642 u119 119) u123 123),(R Z3967 u79 79)⟩,⟨Z575,Z1507,(R u59 Z3075 59),(R Z4049 u126 126)⟩,⟨Z815,Z1852,Z3591,(R (R Z4138 u112 112) u121 121)⟩,⟨(R u117 Z1065 117),(R u59 Z2190 59),Z3873,(R u117 Z1065 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1161,Z2253,Z3911⟩,⟨Z400,(R u59 Z1345 59),(R u125 (R u117 Z2744 117) 125),(R Z3993 u103 103)⟩,⟨Z621,(R Z1653 u95 95),Z3335,Z4073⟩,⟨(R u82 Z909 82),(R u98 Z1950 98),Z3644,(R (R Z4166 u121 121) u126 126)⟩⟩,⟨⟨(R u65 Z130 65),Z1191,Z2331,Z3929⟩,⟨(R u65 Z446 65),Z1413,Z2898,Z4017⟩,⟨Z719,(R u98 Z1742 98),Z3434,(R Z4106 u103 103)⟩,⟨Z963,Z2053,Z3759,Z963⟩⟩,⟨⟨(R u65 Z231 65),Z1222,(R u34 (R u18 Z2560 18) 34),Z3950⟩,⟨Z518,Z1439,(R u63 (R u59 Z3023 59) 63),Z4035⟩,⟨Z783,(R u34 Z1813 34),Z3496,(R (R Z4124 u109 109) u112 112)⟩,⟨(R u82 Z1010 82),(R u98 Z2145 98),Z3829,(R u82 Z1010 82)⟩⟩,⟨⟨Z315,(R u18 Z1297 18),Z2653,(R (R Z3972 u79 79) u112 112)⟩,⟨Z588,Z1516,Z3117,(R Z4054 u93 93)⟩,⟨(R (R Z826 u79 79) u112 112),(R Z1877 u53 53),Z3604,Z4145⟩,⟨(R u18 Z1095 18),(R Z2220 u123 123),Z3881,(R u18 Z1095 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1178 u119 119),Z2265,Z3916⟩,⟨Z404,(R u59 Z1361 59),Z2768,(R Z3997 u109 109)⟩,⟨Z631,(R (R Z1657 u95 95) u128 128),Z3351,(R Z4078 u126 126)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1983 u47 47) u55 55),Z3665,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z184,Z1198,Z2341,Z3933⟩,⟨(R u65 Z452 65),Z1424,(R (R Z2910 u119 119) u128 128),(R Z4022 u103 103)⟩,⟨Z726,Z1753,Z3458,(R (R Z4111 u103 103) u121 121)⟩,⟨Z970,(R (R Z2061 u103 103) u112 112),Z3763,Z970⟩⟩,⟨⟨(R Z272 u2 2),Z1226,(R u98 (R u82 Z2586 82) 98),(R Z3958 u121 121)⟩,⟨Z546,(R (R Z1469 u31 31) u61 61),(R u63 (R u59 Z3030 59) 63),(R Z4040 u109 109)⟩,⟨Z787,(R u98 Z1828 98),Z3524,(R Z4129 u109 109)⟩,⟨Z1023,(R u98 Z2157 98),Z3848,Z1023⟩⟩,⟨⟨Z329,(R u18 Z1306 18),Z2679,(R (R Z3978 u79 79) u121 121)⟩,⟨Z598,(R (R Z1548 u93 93) u126 126),(R (R Z3122 u123 123) u128 128),(R Z4058 u93 93)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1910 34),Z3616,Z4149⟩,⟨(R u82 Z1109 82),Z2224,Z3898,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u82 Z1120 82),Z2235,Z3903⟩,⟨Z377,(R u82 Z1325 82),Z2691,Z3983⟩,⟨Z613,(R (R Z1629 u31 31) u64 64),Z3317,(R (R Z4064 u93 93) u126 126)⟩,⟨(R u18 Z886 18),(R u34 Z1924 34),Z3632,(R Z4155 u121 121)⟩⟩,⟨⟨(R u65 Z117 65),Z1184,Z2294,Z3921⟩,⟨(R u1 Z414 1),(R (R Z1392 u95 95) u123 123),(R u117 Z2789 117),Z4010⟩,⟨Z677,(R u34 Z1719 34),Z3380,Z4091⟩,⟨Z948,Z2016,Z3725,Z948⟩⟩,⟨⟨(R u1 Z195 1),Z1211,Z2446,(R Z3939 u126 126)⟩,⟨Z497,Z1429,Z2965,Z4027⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1794 u97 97) u103 103),Z3465,Z4116⟩,⟨(R u82 Z997 82),Z2094,Z3800,(R u82 Z997 82)⟩⟩,⟨⟨Z288,Z1234,Z2623,(R Z3964 u79 79)⟩,⟨(R Z560 u79 79),Z1502,(R u59 Z3042 59),Z4046⟩,⟨Z796,(R u98 Z1839 98),Z3561,(R Z4134 u112 112)⟩,⟨Z1052,(R u59 Z2173 59),Z3861,Z1052⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1153 u31 31) u55 55),Z2242,(R Z3908 u109 109)⟩,⟨Z389,(R u82 Z1334 82),(R u125 (R u117 Z2731 117) 125),Z3987⟩,⟨Z617,Z1644,Z3325,(R Z4069 u109 109)⟩,⟨(R u82 Z903 82),(R u98 Z1944 98),Z3639,Z4163⟩⟩,⟨⟨(R u65 Z127 65),Z1188,(R (R Z2302 u47 47) u61 61),Z3925⟩,⟨(R u65 Z440 65),Z1406,(R (R Z2881 u55 55) u64 64),Z4014⟩,⟨Z714,(R u98 Z1737 98),Z3417,(R Z4103 u103 103)⟩,⟨Z960,Z2025,Z3735,Z960⟩⟩,⟨⟨(R u1 Z211 1),Z1216,(R (R Z2460 u47 47) u64 64),(R Z3945 u93 93)⟩,⟨Z512,Z1436,Z3007,Z4032⟩,⟨Z780,(R u34 Z1802 34),Z3491,(R Z4121 u121 121)⟩,⟨(R u82 Z1007 82),(R u34 Z2128 34),Z3823,(R u82 Z1007 82)⟩⟩,⟨⟨Z309,Z1264,(R (R Z2645 u119 119) u123 123),(R (R Z3969 u79 79) u103 103)⟩,⟨Z585,Z1510,(R u59 Z3079 59),(R Z4050 u93 93)⟩,⟨Z817,Z1854,Z3595,(R Z4139 u112 112)⟩,⟨Z1076,Z2205,Z3874,Z1076⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1167,Z2257,Z3912⟩,⟨Z401,(R u59 Z1350 59),(R (R u117 Z2749 117) u119 119),(R Z3994 u103 103)⟩,⟨Z622,(R (R Z1654 u95 95) u128 128),Z3337,Z4075⟩,⟨(R u82 Z910 82),Z1955,Z3651,(R Z4167 u126 126)⟩⟩,⟨⟨Z150,Z1192,Z2332,(R Z3930 u109 109)⟩,⟨(R u65 Z447 65),Z1418,(R (R Z2906 u119 119) u128 128),(R Z4018 u93 93)⟩,⟨Z721,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3439,(R Z4107 u103 103)⟩,⟨Z964,Z2056,Z3760,Z964⟩⟩,⟨⟨(R u65 Z232 65),Z1223,(R u34 (R u18 Z2561 18) 34),(R Z3951 u109 109)⟩,⟨Z519,Z1440,(R u63 (R u59 Z3024 59) 63),Z4036⟩,⟨Z784,(R u34 Z1815 34),Z3498,(R Z4125 u109 109)⟩,⟨(R u82 Z1011 82),(R u98 Z2148 98),Z3830,(R u82 Z1011 82)⟩⟩,⟨⟨Z317,(R u18 Z1299 18),Z2666,(R Z3974 u79 79)⟩,⟨Z590,Z1525,(R (R Z3118 u123 123) u128 128),(R (R Z4055 u93 93) u109 109)⟩,⟨(R (R Z828 u79 79) u112 112),(R (R (R Z1900 u97 97) u103 103) u109 109),Z3613,Z4146⟩,⟨(R u82 Z1103 82),(R (R Z2221 u111 111) u123 123),Z3895,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1179 u95 95) u119 119),Z2269,(R Z3917 u126 126)⟩,⟨Z405,Z1370,(R Z2776 u53 53),(R Z3998 u109 109)⟩,⟨Z632,(R u34 (R u1 Z1663 1) 34),Z3357,(R Z4079 u103 103)⟩,⟨Z917,(R (R Z1984 u47 47) u55 55),Z3670,Z917⟩⟩,⟨⟨Z185,Z1199,Z2343,Z3934⟩,⟨Z459,Z1425,(R u59 Z2915 59),Z4023⟩,⟨Z735,Z1770,Z3460,(R Z4112 u103 103)⟩,⟨(R u18 Z972 18),(R (R Z2062 u103 103) u112 112),Z3764,(R u18 Z972 18)⟩⟩,⟨⟨Z275,Z1227,(R u98 (R u82 Z2587 82) 98),Z3959⟩,⟨Z547,(R (R Z1470 u31 31) u61 61),(R u63 (R u59 Z3031 59) 63),(R Z4041 u112 112)⟩,⟨Z790,(R u98 Z1829 98),Z3536,(R (R Z4130 u109 109) u121 121)⟩,⟨Z1025,(R u98 Z2160 98),Z3849,Z1025⟩⟩,⟨⟨Z332,(R u82 Z1316 82),Z2680,(R Z3979 u79 79)⟩,⟨Z601,(R (R Z1551 u93 93) u126 126),(R (R Z3198 u61 61) u64 64),(R Z4059 u93 93)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1911 34),Z3617,Z4150⟩,⟨(R u82 Z1113 82),Z2228,Z3899,(R u82 Z1113 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1121 82),Z2236,Z3904⟩,⟨Z378,(R u82 Z1328 82),Z2696,Z3984⟩,⟨Z614,(R (R Z1630 u31 31) u64 64),Z3318,Z4065⟩,⟨(R u18 Z887 18),(R u98 Z1932 98),Z3633,Z4156⟩⟩,⟨⟨(R u65 Z118 65),Z1185,(R (R Z2297 u47 47) u61 61),Z3922⟩,⟨(R u1 Z417 1),(R (R Z1393 u95 95) u123 123),Z2795,(R Z4011 u121 121)⟩,⟨Z681,(R u34 (R Z1729 u2 2) 34),Z3395,Z4095⟩,⟨Z950,Z2019,Z3726,Z950⟩⟩,⟨⟨(R u1 Z200 1),Z1212,(R (R Z2456 u47 47) u64 64),(R Z3940 u79 79)⟩,⟨Z498,Z1430,Z2966,Z4028⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1795 u97 97) u103 103),Z3467,Z4117⟩,⟨(R u82 Z998 82),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3813,(R u82 Z998 82)⟩⟩,⟨⟨Z289,Z1235,Z2624,(R (R Z3965 u79 79) u93 93)⟩,⟨Z565,Z1503,Z3071,(R Z4047 u121 121)⟩,⟨Z797,(R u98 Z1840 98),Z3582,(R Z4135 u112 112)⟩,⟨(R u117 Z1053 117),(R u59 Z2180 59),Z3866,(R u117 Z1053 117)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1154 u31 31) u55 55),Z2247,(R Z3909 u112 112)⟩,⟨Z395,Z1337,(R u125 (R u117 Z2735 117) 125),Z3988⟩,⟨Z618,Z1646,Z3327,(R Z4070 u112 112)⟩,⟨(R u82 Z906 82),(R u98 Z1948 98),Z3641,(R Z4164 u126 126)⟩⟩,⟨⟨(R u65 Z128 65),Z1189,Z2329,Z3926⟩,⟨(R u65 Z441 65),Z1407,(R (R Z2883 u55 55) u64 64),(R Z4015 u126 126)⟩,⟨Z717,(R u98 Z1739 98),Z3422,(R (R Z4104 u103 103) u109 109)⟩,⟨Z961,Z2028,Z3756,Z961⟩⟩,⟨⟨(R u1 Z212 1),Z1217,(R (R Z2538 u97 97) u121 121),Z3946⟩,⟨Z513,Z1437,(R (R Z3016 u121 121) u126 126),(R Z4033 u126 126)⟩,⟨Z781,(R u34 Z1803 34),Z3493,Z4122⟩,⟨(R u82 Z1008 82),(R u34 Z2131 34),Z3826,(R u82 Z1008 82)⟩⟩,⟨⟨Z310,(R (R Z1286 u93 93) u121 121),(R (R Z2646 u119 119) u123 123),(R Z3970 u79 79)⟩,⟨Z586,Z1513,(R u59 Z3080 59),(R Z4051 u93 93)⟩,⟨Z820,Z1867,Z3596,(R (R Z4140 u112 112) u126 126)⟩,⟨(R u18 Z1081 18),(R (R Z2217 u111 111) u123 123),Z3875,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨Z88,(R Z1176 u95 95),Z2258,Z3914⟩,⟨Z402,(R u59 Z1351 59),Z2753,Z3995⟩,⟨Z628,(R (R Z1655 u95 95) u128 128),Z3339,(R Z4076 u121 121)⟩,⟨(R u82 Z912 82),(R (R Z1979 u47 47) u55 55),Z3654,(R u82 Z912 82)⟩⟩,⟨⟨(R Z164 u2 2),Z1196,Z2333,(R Z3931 u112 112)⟩,⟨(R u65 Z449 65),Z1421,(R (R Z2907 u119 119) u128 128),Z4019⟩,⟨Z722,Z1746,Z3452,(R Z4108 u103 103)⟩,⟨Z966,(R (R Z2058 u103 103) u112 112),Z3761,Z966⟩⟩,⟨⟨(R u65 Z233 65),Z1224,(R u98 (R u82 Z2577 82) 98),(R Z3952 u112 112)⟩,⟨Z536,Z1441,(R u63 (R u59 Z3025 59) 63),(R Z4038 u103 103)⟩,⟨Z785,Z1824,Z3517,(R Z4126 u109 109)⟩,⟨(R u82 Z1012 82),(R u98 Z2151 98),Z3831,(R u82 Z1012 82)⟩⟩,⟨⟨Z318,(R u18 Z1303 18),Z2671,(R Z3975 u79 79)⟩,⟨Z591,Z1538,(R (R Z3119 u123 123) u128 128),(R (R Z4056 u93 93) u112 112)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1905,Z3614,(R Z4147 u121 121)⟩,⟨(R u82 Z1107 82),(R (R Z2222 u111 111) u123 123),Z3896,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1180 u95 95) u119 119),(R Z2271 u112 112),Z3918⟩,⟨Z406,Z1381,(R Z2778 u53 53),(R Z4000 u112 112)⟩,⟨Z633,(R u34 (R u1 Z1666 1) 34),Z3359,Z4081⟩,⟨Z924,Z2011,Z3680,Z924⟩⟩,⟨⟨(R Z190 u66 66),Z1200,Z2345,Z3936⟩,⟨Z462,Z1426,(R u59 Z2916 59),(R Z4024 u109 109)⟩,⟨(R Z746 u47 47),Z1780,Z3462,(R (R Z4113 u103 103) u126 126)⟩,⟨(R u18 Z974 18),Z2064,Z3793,(R u18 Z974 18)⟩⟩,⟨⟨Z276,Z1228,Z2594,(R Z3960 u126 126)⟩,⟨Z548,(R (R Z1471 u31 31) u61 61),(R u63 (R u59 Z3035 59) 63),Z4042⟩,⟨Z792,(R u98 Z1836 98),Z3540,(R Z4131 u109 109)⟩,⟨Z1037,(R u98 Z2161 98),Z3854,Z1037⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u82 Z1319 82),Z2681,(R (R Z3980 u79 79) u126 126)⟩,⟨Z605,Z1606,(R (R Z3199 u61 61) u64 64),(R Z4061 u93 93)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1916 34),Z3618,(R Z4151 u126 126)⟩,⟨(R u82 Z1114 82),Z2229,Z3900,(R u82 Z1114 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
