import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2571213 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1540280) (lf 942167) (lf 9518817198302440800262)) (node (lf 14429905047) (lf 133605092925651) (lf 3490139) (lf 14429905047)) (node (lf 12416589993) (lf 139103053766861) (lf 15436374118) (lf 12416589993)) (node (lf 133602945163411) (lf 1071986469458690218) (lf 128657491050586) (lf 133602945163411))) (node (node (lf 13356032135) (lf 98531217821732469624815622) (lf 136904768684216) (lf 13356032135)) (node (lf 32437539397651) (lf 14832803989) (lf 3539307) (lf 32437539397651)) (node (lf 6862972516324592599178) (lf 133606435250403) (lf 128654538260526) (lf 6862972516324592599178)) (node (lf 101717107957927) (lf 8855504637150434525356) (lf 131956831289446) (lf 101717107957927))) (node (node (lf 9731956871) (lf 1663051) (lf 3482023) (lf 9731956871)) (node (lf 811043) (lf 1777753) (lf 95667175669776) (lf 811043)) (node (lf 1360113478899384334) (lf 131407143297191) (lf 138550679928886) (lf 1360113478899384334)) (node (lf 1515701) (lf 1085498367919587504) (lf 1515701) (lf 1515701))) (node (node (lf 10403094675) (lf 1504246261309063182) (lf 3178821) (lf 10403094675)) (node (lf 30239724216359) (lf 122610379350227) (lf 786460) (lf 30239724216359)) (node (lf 16174686383) (lf 136905372803241) (lf 15704342606) (lf 16174686383)) (node (lf 102816283967642) (lf 136905641320661) (lf 102816283967642) (lf 102816283967642)))) (node (node (node (lf 1204363) (lf 680003) (lf 712759) (lf 1204363)) (node (lf 12282159239) (lf 133605361344659) (lf 3473761) (lf 12282159239)) (node (lf 15637881001) (lf 138553297895628) (lf 16644333688) (lf 15637881001)) (node (lf 8929061900174174208146) (lf 68727060930667) (lf 15435874400) (lf 8929061900174174208146))) (node (node (lf 2885902347) (lf 126457260597382) (lf 1711436585662906428) (lf 2885902347)) (node (lf 14698111123) (lf 122610110882003) (lf 3457393) (lf 14698111123)) (node (lf 11879686315) (lf 860261) (lf 138550143057966) (lf 11879686315)) (node (lf 101167352135830) (lf 16175194343) (lf 133056611369066) (lf 101167352135830))) (node (node (lf 783705509597364358) (lf 129207314768011) (lf 3309861) (lf 783705509597364358)) (node (lf 1859747) (lf 136903762043093) (lf 119856431841296) (lf 1859747)) (node (lf 131403519221903) (lf 1071984270166769830) (lf 12483035194) (lf 131403519221903)) (node (lf 2039993) (lf 1990771) (lf 2039993) (lf 2039993))) (node (node (lf 14161207443) (lf 53331750412361) (lf 3342663) (lf 14161207443)) (node (lf 127005338443943) (lf 122610245066907) (lf 16643981340) (lf 127005338443943)) (node (lf 11879653521) (lf 9150666052578913616040) (lf 119861129461846) (lf 11879653521)) (node (lf 11658900734476825231388) (lf 134706483601589) (lf 11658900734476825231388) (lf 11658900734476825231388)))) (node (node (node (lf 4764852231) (lf 1679561) (lf 8121032793) (lf 4764852231)) (node (lf 14563860617) (lf 1744981) (lf 3162467) (lf 14563860617)) (node (lf 102816082665643) (lf 1585320401323098192) (lf 11677491246) (lf 102816082665643)) (node (lf 16443154611) (lf 132507057873101) (lf 16643981408) (lf 16443154611))) (node (node (lf 13624270987) (lf 14564270279) (lf 139104597410012) (lf 13624270987)) (node (lf 120409073868939) (lf 122609976631495) (lf 3187075) (lf 120409073868939)) (node (lf 15906250925) (lf 2007269) (lf 119858981978166) (lf 15906250925)) (node (lf 12416639157) (lf 16040911023) (lf 136355548954736) (lf 12416639157))) (node (node (lf 114910844559503) (lf 14832738507) (lf 3522863) (lf 114910844559503)) (node (lf 1482915) (lf 16711885015) (lf 136349106503696) (lf 1482915)) (node (lf 1071952929991475342) (lf 66528037642313) (lf 131953878499386) (lf 1071952929991475342)) (node (lf 1414163272303001626) (lf 133605898215603) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 116560313360530) (lf 62128917192721) (lf 3490127) (lf 116560313360530)) (node (lf 127005338427527) (lf 999920078253801626) (lf 12215148598) (lf 127005338427527)) (node (lf 8855234388183685070992) (lf 1630362445917274154) (lf 126458199326806) (lf 8855234388183685070992)) (node (lf 139100906021045) (lf 9150688575524852891828) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 11208351879) (lf 1876173) (lf 136904835801273) (lf 11208351879)) (node (lf 118759605059732) (lf 14832836821) (lf 3359083) (lf 118759605059732)) (node (lf 129204227498123) (lf 1585320401054597152) (lf 11677728814) (lf 129204227498123)) (node (lf 16443220149) (lf 130307900154029) (lf 16242221170) (lf 16443220149))) (node (node (lf 112709673787531) (lf 15638077641) (lf 1958111) (lf 112709673787531)) (node (lf 14899429518) (lf 999917878962176150) (lf 3416479) (lf 14899429518)) (node (lf 8707709976289488486540) (lf 128108608413863) (lf 128655075131446) (lf 8707709976289488486540)) (node (lf 16711622839) (lf 1657386792527921200) (lf 16711622839) (lf 16711622839))) (node (node (lf 936845489248239752) (lf 15906513101) (lf 3506491) (lf 936845489248239752)) (node (lf 1482925) (lf 1794139) (lf 12214255644) (lf 1482925)) (node (lf 11879702701) (lf 132506789404841) (lf 14362001486) (lf 11879702701)) (node (lf 103916399648923) (lf 133605831098546) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 1499287) (lf 1728595) (lf 3342675) (lf 1499287)) (node (lf 8486322021408760414342) (lf 53332555816989) (lf 14362632278) (lf 8486322021408760414342)) (node (lf 133602945179827) (lf 131407546245291) (lf 136353804124246) (lf 133602945179827)) (node (lf 1135011022429913260) (lf 991335) (lf 1135011022429913260) (lf 1135011022429913260))))) (node (node (node (node (lf 1138823) (lf 1540272) (lf 942135) (lf 1138823)) (node (lf 12282159251) (lf 133605361361107) (lf 3318163) (lf 12282159251)) (node (lf 11879653513) (lf 121510666338508) (lf 15704809578) (lf 11879653513)) (node (lf 133603213598867) (lf 1062978719843958954) (lf 131956025983066) (lf 133603213598867))) (node (node (lf 11342520455) (lf 127008023060679) (lf 2072701) (lf 11342520455)) (node (lf 32437539397643) (lf 1761367) (lf 3285391) (lf 32437539397643)) (node (lf 8633859947400709554314) (lf 1053968771944571042) (lf 131953073193006) (lf 8633859947400709554314)) (node (lf 101717107957911) (lf 9298226494919463764140) (lf 133056342933606) (lf 101717107957911))) (node (node (lf 11745239183) (lf 58829979639883) (lf 3514795) (lf 11745239183)) (node (lf 1368227) (lf 66526963769431) (lf 100065222246416) (lf 1368227)) (node (lf 1360112928808026126) (lf 1071984270166999238) (lf 12482887738) (lf 1360112928808026126)) (node (lf 16711622837) (lf 1085498367919390896) (lf 16711622837) (lf 16711622837))) (node (node (lf 12013707411) (lf 1504245711217672206) (lf 3195205) (lf 12013707411)) (node (lf 30239724199943) (lf 121510733439179) (lf 1875996) (lf 30239724199943)) (node (lf 11879686289) (lf 136904835670185) (lf 16107044942) (lf 11879686289)) (node (lf 1548349) (lf 136905641320629) (lf 1548349) (lf 1548349)))) (node (node (node (lf 1335435) (lf 811075) (lf 2039929) (lf 1335435)) (node (lf 14429642887) (lf 981902380739747986) (lf 3490145) (lf 14429642887)) (node (lf 1400875) (lf 14967070935) (lf 16912769148) (lf 1400875)) (node (lf 12416622771) (lf 62129722712141) (lf 15704342624) (lf 12416622771))) (node (node (lf 13624254603) (lf 1646665) (lf 1711436585126035516) (lf 13624254603)) (node (lf 12550627467) (lf 119311441748167) (lf 3482023) (lf 12550627467)) (node (lf 12684992683) (lf 1876195) (lf 102266795671606) (lf 12684992683)) (node (lf 101167352037526) (lf 16175194287) (lf 136355146301546) (lf 101167352037526))) (node (node (lf 26940249612303) (lf 119860459298954) (lf 3359023) (lf 26940249612303)) (node (lf 10773348927599370633250) (lf 14564384981) (lf 9664462864) (lf 10773348927599370633250)) (node (lf 1071953480082866342) (lf 1071983720075411622) (lf 15369453626) (lf 1071953480082866342)) (node (lf 16711622825) (lf 134706483716307) (lf 16711622825) (lf 16711622825))) (node (node (lf 12013756563) (lf 62128917192783) (lf 3359055) (lf 12013756563)) (node (lf 127005875314855) (lf 120410684874907) (lf 16912449564) (lf 127005875314855)) (node (lf 16174686377) (lf 59930565173291) (lf 14362083414) (lf 16174686377)) (node (lf 12685107381) (lf 139104933028053) (lf 12685107381) (lf 12685107381)))) (node (node (node (lf 9597689991) (lf 1745097) (lf 136905641238745) (lf 9597689991)) (node (lf 14564139145) (lf 14564368595) (lf 3309923) (lf 14564139145)) (node (lf 96218878664843) (lf 12986944727638820388896) (lf 11677581358) (lf 96218878664843)) (node (lf 12685090997) (lf 132507057873069) (lf 16912449632) (lf 12685090997))) (node (node (lf 11476885643) (lf 15638012103) (lf 139104597409980) (lf 11476885643)) (node (lf 981886983751221386) (lf 122609976631447) (lf 3219847) (lf 981886983751221386)) (node (lf 12684992653) (lf 1892455) (lf 12214599734) (lf 12684992653)) (node (lf 136901614297269) (lf 1080995317913796782) (lf 138554572243056) (lf 136901614297269))) (node (node (lf 936828446616682632) (lf 15906480331) (lf 3359035) (lf 936828446616682632)) (node (lf 1417385) (lf 16711885013) (lf 138548129792016) (lf 1417385)) (node (lf 1450033) (lf 108807751456828358694338600) (lf 136351925076026) (lf 1450033)) (node (lf 1414163272302936090) (lf 134156727894226) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 1237139) (lf 132505178579089) (lf 3162451) (lf 1237139)) (node (lf 127005875298439) (lf 999919527894007962) (lf 12483584058) (lf 127005875298439)) (node (lf 1466419) (lf 1630361895557480490) (lf 128657222615126) (lf 1466419)) (node (lf 139100906021037) (lf 9298262528114529304756) (lf 139100906021037) (lf 139100906021037)))) (node (node (node (lf 13355835527) (lf 1876181) (lf 136905574121688) (lf 13355835527)) (node (lf 118759605059720) (lf 16443449557) (lf 3391851) (lf 118759605059720)) (node (lf 102816082649227) (lf 12986944727638820388896) (lf 11677769774) (lf 102816082649227)) (node (lf 16443154581) (lf 139104396091597) (lf 16644874360) (lf 16443154581))) (node (node (lf 1171471) (lf 15638143177) (lf 1949918) (lf 1171471)) (node (lf 14899396750) (lf 972895731106496662) (lf 3506557) (lf 14899396750)) (node (lf 1433647) (lf 131407143526599) (lf 131953610063926) (lf 1433647)) (node (lf 12416639145) (lf 1657386792527724592) (lf 12416639145) (lf 12416639145))) (node (node (lf 1204243) (lf 15906611405) (lf 3522875) (lf 1204243)) (node (lf 1876149) (lf 1558296054712647754) (lf 12482723868) (lf 1876149)) (node (lf 132503030849709) (lf 136904835915977) (lf 786510) (lf 132503030849709)) (node (lf 103366643826858) (lf 2007157) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 1761431) (lf 63228026216531) (lf 3359067) (lf 1761431)) (node (lf 11879653543) (lf 68725718605853) (lf 14631067738) (lf 11879653543)) (node (lf 133603213615283) (lf 131407411962059) (lf 138552827412566) (lf 133603213615283)) (node (lf 12685090993) (lf 991319) (lf 12685090993) (lf 12685090993))))) (node (node (node (node (lf 1204359) (lf 1507504) (lf 843863) (lf 1204359)) (node (lf 14429642899) (lf 133605361377491) (lf 3375457) (lf 14429642899)) (node (lf 15637815465) (lf 138553297944788) (lf 16107462768) (lf 15637815465)) (node (lf 6863008549520194945170) (lf 1071985919098699946) (lf 136354072559706) (lf 6863008549520194945170))) (node (node (lf 900812294115631238) (lf 127008023044231) (lf 1711436585663037532) (lf 900812294115631238)) (node (lf 50031738724379) (lf 5973401671) (lf 3375473) (lf 50031738724379)) (node (lf 8633913990596238000266) (lf 1089997568963535010) (lf 133052584837166) (lf 8633913990596238000266)) (node (lf 828762948696850582) (lf 9298240007367613317292) (lf 136354877866086) (lf 828762948696850582))) (node (node (lf 11745222795) (lf 129207314784459) (lf 3547567) (lf 11745222795)) (node (lf 1400995) (lf 66526963769429) (lf 102264245534736) (lf 1400995)) (node (lf 97318524510375) (lf 1071984270166999206) (lf 117660227125306) (lf 97318524510375)) (node (lf 1515689) (lf 1085498367650955440) (lf 1515689) (lf 1515689))) (node (node (lf 10403111059) (lf 1712209) (lf 3260741) (lf 10403111059)) (node (lf 56628540203047) (lf 121510733439131) (lf 15435874332) (lf 56628540203047)) (node (lf 16174686381) (lf 8855486620552901755048) (lf 16643981390) (lf 16174686381)) (node (lf 33539064504349) (lf 139104664576213) (lf 33539064504349) (lf 33539064504349)))) (node (node (node (lf 1335443) (lf 696393) (lf 8121131113) (lf 1335443)) (node (lf 14429905047) (lf 1089988771796639890) (lf 3514795) (lf 14429905047)) (node (lf 58827831894059) (lf 1827035) (lf 100067235512366) (lf 58827831894059)) (node (lf 12685058227) (lf 68726792478797) (lf 16107044960) (lf 12685058227))) (node (node (lf 10403045515) (lf 5973286983) (lf 139104664527037) (lf 10403045515)) (node (lf 14698111115) (lf 119311441748119) (lf 3506545) (lf 14698111115)) (node (lf 15906218155) (lf 1908965) (lf 12214452278) (lf 15906218155)) (node (lf 100617260679318) (lf 16040943847) (lf 138554169589866) (lf 100617260679318))) (node (node (lf 44532435656719) (lf 128656552321162) (lf 3457327) (lf 44532435656719)) (node (lf 1384611) (lf 136903762043081) (lf 15369109520) (lf 1384611)) (node (lf 1071953480082866318) (lf 1908841) (lf 126456320278586) (lf 1071953480082866318)) (node (lf 1531963) (lf 134706483716275) (lf 1531963) (lf 1531963))) (node (node (lf 14161240211) (lf 53331750412305) (lf 3408207) (lf 14161240211)) (node (lf 127004935774343) (lf 999920078253867210) (lf 11677319203) (lf 127004935774343)) (node (lf 132503030800529) (lf 1630362445917470794) (lf 14362124374) (lf 132503030800529)) (node (lf 12685107373) (lf 139104933028021) (lf 12685107373) (lf 12685107373)))) (node (node (node (lf 11208302727) (lf 1876169) (lf 136905641238713) (lf 11208302727)) (node (lf 101165137297544) (lf 14832804051) (lf 3342691) (lf 101165137297544)) (node (lf 102815948431499) (lf 1585320401323098144) (lf 117659421818926) (lf 102815948431499)) (node (lf 16443187381) (lf 139104127639757) (lf 15436914790) (lf 16443187381))) (node (node (lf 13624369291) (lf 13490512009) (lf 139104597278908) (lf 13624369291)) (node (lf 10335993998) (lf 118211661586583) (lf 3375485) (lf 10335993998)) (node (lf 15906349229) (lf 131407277777123) (lf 15369420854) (lf 15906349229)) (node (lf 12416639145) (lf 1974385) (lf 136355683172466) (lf 12416639145))) (node (node (lf 7674638247921714299016) (lf 13758980237) (lf 3391803) (lf 7674638247921714299016)) (node (lf 1482921) (lf 16711885001) (lf 1335324) (lf 1482921)) (node (lf 62125695688721) (lf 136905372803303) (lf 138550948364346) (lf 62125695688721)) (node (lf 1414162721943142426) (lf 134156727894194) (lf 1414162721943142426) (lf 1414162721943142426))) (node (node (lf 12282159251) (lf 132505178546321) (lf 3277139) (lf 12282159251)) (node (lf 6715398561535624495238) (lf 1810525) (lf 1335374) (lf 6715398561535624495238)) (node (lf 102816619602099) (lf 131407546245347) (lf 131955757547606) (lf 102816619602099)) (node (lf 16980091061) (lf 9298276040562678857908) (lf 16980091061) (lf 16980091061)))) (node (node (node (lf 11208417415) (lf 125358554317000) (lf 136905574121656) (lf 11208417415)) (node (lf 118759605043336) (lf 14564368533) (lf 3457387) (lf 118759605043336)) (node (lf 129205167055019) (lf 1859683) (lf 15369355310) (lf 129205167055019)) (node (lf 1499191) (lf 139104396091565) (lf 16913309820) (lf 1499191))) (node (node (lf 43433863553039) (lf 14564270217) (lf 3293443) (lf 43433863553039)) (node (lf 122056126677134) (lf 999917878962077846) (lf 3383707) (lf 122056126677134)) (node (lf 1360113478899417126) (lf 131407143526567) (lf 133053121708086) (lf 1360113478899417126)) (node (lf 136901614297257) (lf 1657386792259289136) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 5570256915) (lf 14832738445) (lf 3277117) (lf 5570256915)) (node (lf 1026919682631073954) (lf 1558296054712647706) (lf 14362001436) (lf 1026919682631073954)) (node (lf 11879702697) (lf 136904835915945) (lf 1876046) (lf 11879702697)) (node (lf 103366643826842) (lf 68727597867123) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 12282159239) (lf 63228026183699) (lf 3391835) (lf 12282159239)) (node (lf 12416524455) (lf 68725987057693) (lf 1335392) (lf 12416524455)) (node (lf 102816619585683) (lf 131407411962027) (lf 14630518874) (lf 102816619585683)) (node (lf 12617973936) (lf 991287) (lf 12617973936) (lf 12617973936))))) (node (node (node (node (lf 1335431) (lf 581699) (lf 843831) (lf 1335431)) (node (lf 118209782145171) (lf 133605092909203) (lf 3408225) (lf 118209782145171)) (node (lf 12416524425) (lf 138553297944780) (lf 16241680498) (lf 12416524425)) (node (lf 8929043885775664726162) (lf 1941613) (lf 138553095848026) (lf 8929043885775664726162))) (node (node (lf 1812062219) (lf 117661167575174) (lf 1711436585663037500) (lf 1812062219)) (node (lf 12550627475) (lf 5839151175) (lf 3408241) (lf 12550627475)) (node (lf 1417261) (lf 827491) (lf 136351119769646) (lf 1417261)) (node (lf 101167352135846) (lf 16175194347) (lf 138553901154406) (lf 101167352135846))) (node (node (lf 11745222791) (lf 129206375243915) (lf 3260709) (lf 11745222791)) (node (lf 1466531) (lf 66526963769417) (lf 117657408552976) (lf 1466531)) (node (lf 97318524477583) (lf 1044962122311188646) (lf 119859250413626) (lf 97318524477583)) (node (lf 16711622825) (lf 1085497268139327664) (lf 16711622825) (lf 16711622825))) (node (node (lf 12013723795) (lf 53331750412365) (lf 3211591) (lf 12013723795)) (node (lf 100617059377319) (lf 122610245066955) (lf 16107044892) (lf 100617059377319)) (node (lf 132503030833297) (lf 9150634525732254580904) (lf 16912449614) (lf 132503030833297)) (node (lf 68723570860061) (lf 139104664576181) (lf 68723570860061) (lf 68723570860061)))) (node (node (node (lf 89070240874630) (lf 11953940565911115726914) (lf 8121131097) (lf 89070240874630)) (node (lf 118209782145159) (lf 1089990970819895442) (lf 3539297) (lf 118209782145159)) (node (lf 58827831861259) (lf 1827031) (lf 102266258800686) (lf 58827831861259)) (node (lf 12148170901) (lf 139104396091627) (lf 16241279072) (lf 12148170901))) (node (node (lf 11476787339) (lf 14027399367) (lf 139104127525053) (lf 11476787339)) (node (lf 14698373275) (lf 122610110881991) (lf 3539313) (lf 14698373275)) (node (lf 12685025453) (lf 1941733) (lf 117659958689846) (lf 12685025453)) (node (lf 12416639157) (lf 16040943791) (lf 133057014022256) (lf 12416639157))) (node (node (lf 97316511015049) (lf 14027432139) (lf 3506479) (lf 97316511015049)) (node (lf 1417379) (lf 14564384969) (lf 126453501706256) (lf 1417379)) (node (lf 1071953480082833550) (lf 66528037642343) (lf 128655343566906) (lf 1071953480082833550)) (node (lf 1414163272303001642) (lf 134706483585203) (lf 1414163272303001642) (lf 1414163272303001642))) (node (node (lf 14161436819) (lf 62127843434513) (lf 3457359) (lf 14161436819)) (node (lf 127005875364007) (lf 999920078253867162) (lf 11678277678) (lf 127005875364007)) (node (lf 16174686353) (lf 1630362445917470762) (lf 15369683030) (lf 16174686353)) (node (lf 16980091067) (lf 9298276040563618513076) (lf 16980091067) (lf 16980091067)))) (node (node (node (lf 10134610055) (lf 1745101) (lf 136905641107641) (lf 10134610055)) (node (lf 118757323341960) (lf 16443416787) (lf 3178857) (lf 118757323341960)) (node (lf 129205167038635) (lf 1585320401323032608) (lf 119858445107246) (lf 129205167038635)) (node (lf 12685058197) (lf 139104127639725) (lf 15705350250) (lf 12685058197))) (node (node (lf 13624500363) (lf 14564335817) (lf 139104060407996) (lf 13624500363)) (node (lf 14899429526) (lf 999917878962176198) (lf 3391869) (lf 14899429526)) (node (lf 15906218125) (lf 128108608643271) (lf 126456051843126) (lf 15906218125)) (node (lf 1515703) (lf 1657386792527921232) (lf 138555109113976) (lf 1515703))) (node (node (lf 936845489248256140) (lf 14832771277) (lf 3473723) (lf 936845489248256140)) (node (lf 1876137) (lf 1117012018962530504) (lf 11677319196) (lf 1876137)) (node (lf 62125695639569) (lf 132506789404873) (lf 14362001475) (lf 62125695639569)) (node (lf 103916399648939) (lf 134156727763122) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 1237127) (lf 114912656949392) (lf 3293523) (lf 1237127)) (node (lf 8486285992611741450374) (lf 68725987057755) (lf 14362001443) (lf 8486285992611741450374)) (node (lf 100617462112403) (lf 131407546245323) (lf 133055269191766) (lf 100617462112403)) (node (lf 16980091053) (lf 991347) (lf 16980091053) (lf 16980091053)))) (node (node (node (lf 13355901063) (lf 1630279) (lf 136905573990584) (lf 13355901063)) (node (lf 1269787) (lf 16443482325) (lf 3506539) (lf 1269787)) (node (lf 129205167022219) (lf 106994141352965631956762658) (lf 126455514972206) (lf 129205167022219)) (node (lf 3691405351) (lf 132507057627309) (lf 128658296356966) (lf 3691405351))) (node (node (lf 9731956875) (lf 15638012041) (lf 3326211) (lf 9731956875)) (node (lf 53328528777233) (lf 999917328870719638) (lf 10939924496) (lf 53328528777233)) (node (lf 1360113478899417102) (lf 127008828350631) (lf 136351656640566) (lf 1360113478899417102)) (node (lf 16711622839) (lf 1085498367919587536) (lf 16711622839) (lf 16711622839))) (node (node (lf 10134659219) (lf 1504246261309063238) (lf 3350935) (lf 10134659219)) (node (lf 1368103) (lf 1558296054712582170) (lf 14630469660) (lf 1368103)) (node (lf 11879702673) (lf 136905372803273) (lf 15435874382) (lf 11879702673)) (node (lf 103366643761306) (lf 139104933028083) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 14429642887) (lf 102158438002440724053245970) (lf 3473755) (lf 14429642887)) (node (lf 15637749927) (lf 139103053766869) (lf 1876131) (lf 15637749927)) (node (lf 133603213631667) (lf 1071986469458690250) (lf 126458467762266) (lf 133603213631667)) (node (lf 12617973936) (lf 942183) (lf 12617973936) (lf 12617973936))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8722dcc26b04bd 0xc841a145bb846e 0x16fe167821c8b7b 0x114a225c4bd0895) (w 0x3fc1b44453897a 0x170e25e84a48b83 0x171603a81810351 0x15c2225c44b0949)) (q (w 0x15e22e3c3f907f6 0x171e2e385a5080a 0x172629383fb0a29 0x172e1fd84090a7d) (w 0x172c2bc83fd0a5d 0xfe41fe85368b9b 0x14fc20385a48b9f 0x43409f45cf8b9e))) (q (q (w 0x31c0c1800e8ba3 0x17560ca83f48ba7 0xd0621d83410579 0x10ca2ebc18b0309) (w 0x10822ecc12b025a 0x70406e45db85a2 0x12dc25c84868bbb 0x178603d80ba8bbf)) (q (w 0x14542f1c07b016d 0x1e403d852e8bcb 0x13e400745e7816e 0x17ae18785e28bd3) (w 0x11ba2f6c48d0915 0x5ac102446f8956 0x11c624684708bdf 0x12f423d45f1889e)))) (q (q (q (w 0x11622f9c48508f7 0x12e422a44438886 0x110e221848088ab 0x12d222cc4fb001d) (w 0x142c00744fb88f6 0x13f627e800e8beb 0x7e2279c4f3001d 0x80410285f7825e)) (q (w 0x10dc09882028bf3 0x7142ee45fb83ee 0x16fe16585be8bbb 0x11322fec285056d) (w 0x13fc007444d8882 0x2a4056800e89ff 0xcbc19884308bff 0x15941fe852c8c03))) (q (q (w 0x1816278800e8c07 0x80a228c44508a1 0x1502303c1f702b2 0xc0410e46098812) (w 0x183625c84b68c17 0x1772307c2d1083d 0x7b40f7859d0a16 0x184e0ac80dc8c23)) (q (w 0x14d427881ed0bb9 0x13e406e44f18a56 0x31c0ed44f98ade 0xcc42194615818a) (w 0x18542ee8617865e 0x167428580dc8c2b 0x142e0e081c50c2a 0x29c2cec073016d))))) (q (q (q (q (w 0x186e1ef841e8c33 0x76a309c15d0c25 0x18760f681ff0252 0x187e06180c70359) (w 0x2bc05580a708b1 0x14cc1fe859088b3 0x18862ef831a8b23 0xe02311c3df07a9)) (q (w 0x2a405b46258642 0x18a625e846a8c4f 0x12e423e462b890a 0x18b61ef841a88fb) (w 0x18be2ba83550ae1 0x18c606180c7034d 0x69a150c2a100e1 0x18c40778613031a))) (q (q (w 0x18c6277800e8c27 0xa8230fc61f001d 0x13d400742a180c2 0x63e0c7807089eb) (w 0x18ce195833107a5 0x15da07bc0c301ed 0x76a31ac40507fe 0x107231bc1eb02ea)) (q (w 0x6a231cc32d0662 0xf1203ac07502fa 0x12a231dc2370476 0xb0c29344418882) (w 0xbec2be44a98a2a 0x126231ec4e10b26 0x4340e94499897a 0x94412644bd83ce)))) (q (q (q (w 0xe8a31fc2ef05e6 0x13c04a4641865e 0x191614e80708c87 0x80404a809b03d6) (w 0x8f611e80248c8f 0x7fa324c085016d 0x1834253464b8252 0x109e1ed84268c9b)) (q (w 0xbba327c0a909f9 0x111422d4651815e 0x3241958324888b 0x116e22984b4864b) (w 0x194e01780310709 0x10c2235c5c308d5 0xbfc305438f871e 0xb9617281de8b87))) (q (q (w 0x53224ec4ab0939 0x532255c12b025e 0x4341b8460b81f6 0x126e25c849a8cab) (w 0x77a225c44b027d 0x2bc0f0465783de 0x196e14f84368cb3 0x118623084b108e5)) (q (w 0xbca239c3890855 0xe241dd465d850a 0x198614c821c8cbf 0xefc1e1810506cd) (w 0x107c08483648cc7 0x41421046658836 0x8140c982028ccf 0x19ae0c682008cd3)))))) (q (q (q (q (q (w 0x19b61d883af0645 0x80a066c0cd001d 0x5fc0d641498292 0x19c60bf81e08cdf) (w 0x1372339c29b0861 0xc8a33ac569014a 0x8c411343238656 0xc1410b83068cef)) (q (w 0xc1e1388318860b 0x37233cc48d0959 0x6b40c9811701fa 0x5fc0ee81e10352) (w 0x19f614282b88cf7 0xbbc33fc29f07a5 0x42420f46818506 0xeb431246838836))) (q (q (w 0xbcc12882ee8c4b 0x5de0bb81a88d0b 0x8e611c822f0691 0x932343c1350861) (w 0x1a2617782ed006a 0x10c40c9813501b9 0xe8a345c41f0d06 0x18ac18843a384b6)) (q (w 0xdb2346c26b04c2 0xd541e2468f8712 0xefc09883a28d23 0xbdc16f43a3878a) (w 0x19e633c848a8d27 0x145a34ac17f07a9 0x10b41d24697850a 0x34c07d81df078a)))) (q (q (q (w 0x64421c80f5030a 0x1a661cb83f4885b 0x3ac0d080dd0842 0xf4c1ec8191085a) (w 0x8cc117828b068a 0xe0411386770426 0xda2216c3210872 0xf8406e869b8726)) (q (w 0x107c34d469d87d2 0xa4c0bc81a101ba 0x87434e83d307aa 0xc3c145469b81fe) (w 0x64434c80dc8d3f 0xd6c34f83d307b2 0x3fc07a869b0426 0x147427783430696))) (q (q (w 0x10b234cc3210872 0x91c01a8699061e 0x13bc1c283810492 0x2419084390a3a) (w 0x47c1f48184885b 0xc8421683d307b2 0x2d234cc00909de 0xbe426b469b807e)) (q (w 0x1a861fe850c8d3f 0x19940c5839301b9 0x372351c41f0d06 0xb4c35146a5838e) (w 0x13bc1f083d70d47 0x1a8429346a78a3a 0x143234cc6990d4e 0x47c33846a1880e))))) (q (q (q (q (w 0x1aa61ac83448ce3 0xf9406e83a501d6 0x10b41e9811907d2 0x85c28e84ef0642) (w 0x3ec07b442d8872 0x1e40db82050356 0x149a216c699085a 0x147c1f0869987f2)) (q (w 0xf5c19086a28d57 0x13bc28e83e107a6 0x1a8c1fe85268d47 0x174c09681208d47) (w 0x1ab621c83d9070a 0x149c357c3f90a3d 0x60435583d68d63 0x1ab419086a30a1a))) (q (q (w 0x1a8e277842d001e 0x85c351830d0495 0x6ec0d5442d885a 0x147c35386988377) (w 0xe9407686a88d47 0x841a240ed81ba 0x3b4069869d0686 0xc841e983e907ca)) (q (w 0x10b435180ed842e 0x10b628e84ef0872 0x174a353c3750875 0x101428a411f823e) (w 0x61400481208d53 0x1ab611482b68d57 0x1ace28a84050a3d 0xae22ffc4ef0bfd)))) (q (q (q (w 0x107a00fc2b7003e 0x79c0e846b5837e 0xedc33c83108d6f 0x2ec00980968d73) (w 0x11ac1db46bb80ee 0xae235ec26b0b72 0xa6c21686bf80f6 0x10b6351832107a6)) (q (w 0x1a74360c2270685 0x1a761d6832101a6 0xe9406e83590d81 0x3b410b842d0d3a) (w 0xfa4277851d075a 0x1a8c19083d307ca 0xd34160842081db 0x144c13583b70622))) (q (q (w 0x1ab2216c1c707d3 0x15c260469d803e 0x12e01d804b02a6 0x12e424384a70859) (w 0xfd4216c0dd096e 0xf641ed8191084a 0x14a428e84ef07a6 0x148c1cc83870d4e)) (q (w 0xe5429482f70722 0x1a8e28e80ed043a 0xd3420e818b0d49 0x13bc33282c10d72) (w 0x12a2353c5230a3a 0x149c1a786b9061e 0x1a86350851e8d5b 0x12e424384a707d1))))))) (q (q (q (q (q (q (w 0xfd421281bd096e 0x37429483d307b6 0x1ae21f4c51d09de 0x6f420e82c1069a) (w 0x144c13586ad0cca 0x5e406e83e9079a 0xe641c384ef0d42 0xbdc1c8851f0a46)) (q (w 0x3b410e83950a52 0x10821f4c6a30a3a 0xd3c29383e30d4a 0xc441db82c1069a) (w 0x121c253851304d6 0xf6c21284b70972 0x13bc17b83e907ae 0x147c2918399070e))) (q (q (w 0x8741ca85290722 0x3da1f4c51d01da 0x129e0d381a9003a 0xbb21f4c3e90a31) (w 0x94c1f48517061a 0x1474076821d04b6 0x12de13586b887d3 0x84075811f0d55)) (q (w 0xfd41ae8343068a 0xf641c2819101ba 0xfa419083ad07a6 0x87412983950732) (w 0x3b628e84ef01da 0x10921f4c3cf0d4d 0x13bc1ed83e3085a 0xfa41ea442d8a3a)))) (q (q (q (w 0x9ac216843b06ea 0x148c07683870a26 0xe541cc852905ee 0xa4c14b866487d3) (w 0x3b428e83e9043a 0xb7404f85e487d3 0x147c1f48698885b 0xa0435443e98a32)) (q (w 0xfa425cc391043a 0xfa628f80ed0a3a 0xfa428b82850d51 0x3721f4c51f01da) (w 0xf3c1f181a9037a 0xaa410e86650732 0x149c28682810566 0x10141fc84070a2a))) (q (q (w 0x147c076851d09de 0x3b428e84b907d2 0x6d40d342b38a3e 0x12e61d6843a87d3) (w 0x3f421045e58566 0x37234cc35d068a 0xa5c1f1821d0732 0xc8434c841f0d43)) (q (w 0x4841c246a3875a 0x94c1cc80090d4b 0x12da004c21d0516 0xac41a18513069a) (w 0x1a4036867a896f 0xeb4190828b0012 0xa4c0dc86a28013 0x1454204850d0012))))) (q (q (q (q (w 0x13bc16c82f7096e 0xc8407683870a3a 0xd12004c2b3075a 0xf5225bc35d01d6) (w 0x37433dc3e302f2 0x10241cc850d096e 0xa141418515043a 0xc84076851d09de)) (q (w 0x10d2353c2b3075a 0x87414982950d16 0x1432345c39507be 0x145420486ab837e) (w 0x3741cc821d0502 0x1a8c35083d50316 0x146400482c10d32 0x1a9c28b868b0a52))) (q (q (w 0x3b428e84ef0bca 0x148c15983ad0642 0x179617e84d68013 0x12ec206c40d0849) (w 0x1ae4188848b091a 0xbdc293851304d6 0xad404c448b8a52 0x66c06a83690686)) (q (w 0x10920cdc5d507ea 0x103c25dc3b70c9a 0x89407a44118822 0x3741a1834502f2) (w 0x47c0c2468b86d2 0xd1411280eb023f 0x3541d683210686 0x8940d5811e8d43)))) (q (q (q (w 0x1a8407f834b056a 0xf5434580d50bba 0xb0425482870336 0xe541cc83850916) (w 0x1474277821d04a6 0xeb419080ed070e 0x47e00485230566 0xd0c1a28021044d)) (q (w 0x9ac35c834d0337 0x148c1d683870a26 0x3b408f82810952 0x1a7c15983210012) (w 0xd0c2e0834a823f 0x145c14285c8856b 0x146400480ed023e 0x47e1aa841a8013))) (q (q (w 0xd2a1ccc24b0d49 0xe64001822701ea 0xd6406e817902f6 0xf541d683210336) (w 0x8741418281052e 0x13bc00483930722 0xacc19080ed0a3a 0x3b60dc81aa8013)) (q (w 0x10c2159c2d10d39 0x105c0d4439987be 0x1aa418782b28917 0x3fc1b242b38a3e) (w 0x6aa2e0c42101ff 0x20415f45dd81fe 0xace15986b08d17 0xf4c1ec819107e9)))))) (q (q (q (q (q (w 0x1a8e1d3843a8d43 0x10ea352c16f0981 0x118410746a7861a 0x1206246848088c3) (w 0x107a058c0b105e5 0xe9c331448d8392 0xdfc01b824a8d5b 0x10c429446b18702)) (q (w 0x7fa360c2f505ee 0x4ac09046c38212 0x1a9c12546c583ae 0xdfc3128217006e) (w 0xacc1d680090642 0x105432580dc8d8f 0x64428e84ef06ba 0x1a640c080f48c97))) (q (q (w 0x66c01082af001e 0x1a843258343068a 0xdc36283d3086e 0x944277862507b2) (w 0xdfc28e86c7043a 0xacc1d680090642 0x60615983ad0876 0x10e405b802d0175)) (q (w 0x6a400e81a6855f 0x13be01a824a8567 0xc8a031c063031d 0x31c0c4418f8192) (w 0x3d606180f48313 0xfca191c33107e1 0x31c0c343f18662 0x4860628120830f)))) (q (q (q (w 0x48a092c0c50249 0x30c07c4123818a 0xfbe19883ee81f3 0x17520c2c0c70309) (w 0xcc41fa43f38662 0xe8619783a087eb 0xda21b2c32d06c9 0xcbc1d24369865a)) (q (w 0xd9e1968366874b 0x19722eac0c70bad 0x32433645d78616 0x81e10382208c97) (w 0x9fa110c32906a5 0x30418f42098412 0x9fe0db84f08183 0x184a18fc6110a15))) (q (q (w 0x10f4000432983f6 0x621f800086a7 0x32a21ec4470195 0x118c10740cb8892) (w 0x83e232820e887f 0x10fa223c4b10921 0x128c21e443f8966 0x83e251820e887b)) (q (w 0xd4a224c48308ed 0x117c00043538906 0x30e061800e8003 0x3a068c0d1001d) (w 0x31400740c98192 0x31e063800e818b 0x3a067c0cf001d 0x141c007445f8a02))))) (q (q (q (q (w 0x1196282800e88c7 0x3a23bc4d5001d 0x140c00744838a12 0x3e25f800e8923) (w 0x372003c00701b9 0x3406e400b8016 0xc9c10580c0801b 0x376195864a8183)) (q (w 0xa2a105c1ef0c29 0xc9e03780c7044a 0x1752251c0a50d6d 0x1c06344b18346) (w 0xcc09144b38016 0x12fe14a867e8067 0xa5e1ea829707b1 0x190226ac3a90875))) (q (q (w 0x13c61df83c50262 0x10d4280c1350741 0x10ac27d82de8a07 0x14160f382fb014a) (w 0xdb2283c3e1023d 0xa2a284c499063a 0x1bc145450b80d2 0x30400084948c23)) (q (w 0x184e0008478892b 0x2c00680070c61 0x192e13c83d68c2b 0xe8a32ec0050165) (w 0x7bc21b43a386aa 0x19fe11286308cdb 0x80a35bc225057d 0x97a362c15303c6)))) (q (q (q (w 0x13ec16e46c7843e 0x1b2e05284290d93 0x1b361db846b04bd 0xada367c31f0401) (w 0xe1c1db46d18d8e 0x6406146d38862 0x1b5e02080ba8dab 0xbbc03280350c61)) (q (w 0x1b6615c801f05da 0x814100812f02e1 0x1b760f182008db7 0x1b7e0b281ed0405) (w 0xfae1f585030861 0xafa281c3db0975 0x2428046e18036 0xf9417a86c1086a))) (q (q (w 0x184a280c51d043a 0x43c02e82090022 0x143c16d82df04c2 0x5fc121837304be) (w 0xf4c1eb8521063a 0xfec28682810302 0x11ec24c83fd0b92 0x140418884850c52)) (q (w 0x147410e829107ca 0x149429384ed0a22 0x6b2087c52304d6 0xabc1a082bd064e) (w 0x1a7c28b4327811a 0x81c10682088683 0x174000846908f2 0xb6c16f8011004e)))))))) (q (q (q (q (q (q (q (w 0x18a423d83738b72 0xd04188868d090a 0x9ac27685110486 0x1abc19985170a46) (w 0x19fa1a0c2a30a4e 0xa1c1bf82b5048e 0x240c08321075a 0x1abc2e483410a42)) (q (w 0x43c29285270a3a 0xada087c5130a2e 0xb6c10f8279061e 0x11ec23cc5b90683) (w 0x147430a45018c52 0xd6409781f50a1f 0x10cc12b83bf0786 0x184e1cd83a90862))) (q (q (w 0x18a423d834104bd 0x143a1a0c311090a 0xefc1e18359025e 0xd061d4834104ca) (w 0xf0c1ac81650a1d 0xd0421b8257077e 0x90c1cd861307ce 0xd0421946158752)) (q (w 0x99c23082088cff 0xb7c188805d04d2 0x127c24085ed05b6 0x5e433f838706da) (w 0xa041e983d7063a 0x185410e829107ca 0xff428f850d0d3e 0x146c28e824307f2)))) (q (q (q (w 0x99e15185250a22 0xf2c3318257071d 0xd02134c3a70642 0x198c1c7843707ce) (w 0xdfc120824f04a2 0xa0410e869f04d2 0x14840048181074e 0x1494293851d04ce)) (q (w 0x145c289810f0b92 0x44103410f8a52 0x9ac13085b9040f 0x9a6187843a84cf) (w 0xf0a1a0c3f70a4d 0xe3e132826d0d4a 0x43e28c8341021d 0x9c008800108d1))) (q (q (w 0x16e4130826704fa 0x9f613582db05be 0xb6a1e5c30f0d7d 0xeb413c837f0482) (w 0x10ea230c1810642 0xc3c1e58281064e 0xfe41fe851f0a1a 0x120618784d4864f)) (q (w 0x12a230ac3f90a3e 0xd042928527064e 0x2087c519021e 0xa4008846900ba) (w 0x16e416d82df0003 0x90c1b8868d04ce 0x2435c852106a2 0x9ac2768511070e))))) (q (q (q (q (w 0x99e18782be8053 0x16e416d821f04f2 0xa423085210486 0xfec28f850d0102) (w 0x18a41fc83fd0b92 0x1494242849908f6 0xb04135831107ee 0x1a7c29385230a32)) (q (w 0x19ca193c5130a32 0x16fc2e443518532 0x10ea234c51d0736 0x87c13346638552) (w 0xc44242862904be 0x5b40b3850e84cf 0x99413683c30982 0x604290824304ce))) (q (q (w 0x184c04083e70cc6 0xff428f850d0752 0x874160852707f2 0xb5c28e846906a2) (w 0xd04292846906a2 0xc9c29485130a32 0x146434f8517021e 0xac415a410f8a2e)) (q (w 0x147c19083ad0876 0x14940c083f90b92 0x149c28e852107ee 0xac61c4842484cf) (w 0xa3a087c2d9021d 0xad615e82b700d2 0x88c1d483570685 0xad618782b4864f)))) (q (q (q (w 0x88c1a8c30f0579 0x147c2868081021e 0x12a416083f907fa 0x84435844698a4e) (w 0xc841d682670c27 0x147c1c383890a42 0x149c23483f90822 0x9ac1a0852505b2)) (q (w 0xc8419342678a46 0x11a602e82088823 0xefe119822f077d 0x143a339c4110011) (w 0xaec0bc833f0376 0xf9414083d307ae 0x14741cd839d043a 0x112424941798102))) (q (q (w 0xdb402e80c10412 0x11ec24c869305b6 0x6a20ddc425096a 0x3ac1e8850f0362) (w 0xc9c11183490576 0x14a41ce817906ae 0x19cc29082430376 0x147c1d48525070e)) (q (w 0x3cc1a541798102 0x91c1438631044a 0x10441bf86b10302 0xb6a0d8c3a90642) (w 0x97a123c69308d2 0xe3c103c261040e 0x11d4123847f08de 0xe3421f820f08ce)))))) (q (q (q (q (q (w 0xea4288851b0376 0x6a20ddc2430a3e 0xc9c15d83d1036e 0x14840dd810f077e) (w 0xea404081790362 0xff4207851f0a1a 0xb1c16082d907f2 0x149425482c50586)) (q (w 0x43e13385270682 0x81a0bcc3ad0b79 0xb6c16f85b90002 0x148412183710d1a) (w 0x8ac111834d02f2 0x14441c380290d72 0x628f826b09da 0xeb4190861308c1))) (q (q (w 0xdcc346402985b2 0x401485210486 0x147c314847b0932 0xfe42e483fb090a) (w 0x13b4288826b0622 0x43c1a085250a4e 0xa619086a08003 0x9c008805d0929)) (q (w 0x98416f82db06da 0x18a423d849904be 0x461218311090a 0x148c2e486150a4d) (w 0xc3c2f340018002 0x176190837e804f 0xa041e9410f875a 0x1a7c00041b187ca)))) (q (q (q (w 0x6ee2f285288003 0x602107c30d09a9 0x8ae28e821d0506 0x8140fa81690a1d) (w 0x2fc26085fb0402 0xe44122837e848f 0xaee04786b684cf 0x149414282ef0bfe)) (q (w 0xff41fb851f0a1a 0xc2c17a852707f2 0xb1600085170b92 0xb1e18582850db1) (w 0xada115c2450455 0xc52193c5bf0446 0x135219fc4290bbe 0xfe428f83418616))) (q (q (w 0xa4109818086af 0x10341db40298a3a 0x183401485210712 0xc4424484870882) (w 0x108c1ab852304d6 0xa141fc851f058a 0x172429383f70a4a 0x1a2a014c0010a2e)) (q (w 0xc2c17682410d8e 0x170c180832686af 0xc44242862906ae 0x14a41a0852304d6) (w 0x143429282850052 0xfe41fe83f70a3e 0x149c28e85c90616 0xa616280010a2e))))) (q (q (q (q (w 0xc22162c30b0875 0xa140c082110426 0xac61ee82b0864f 0x143429280810cf9) (w 0x12a418583fd07ee 0x428b80290582 0x8441d240018a4e 0x1741c28009025a)) (q (w 0xd12014c3ad0642 0xc0a040c34b0466 0x1ac21a0c2110426 0x176190805d04a2) (w 0x61a1abc2250579 0xdc60f081df031a 0xdce1f3817b07a9 0x77a1c6c06b0351))) (q (q (w 0xbc21c7c1ed022e 0x5fc0d3424d849a 0x27402f80708723 0x428c405f8136) (w 0x2760b782048003 0xd5a1cdc4010a49 0xffc28f43bf8116 0x6e40ff440d8972)) (q (w 0x10460e48204881f 0x79c18b85df0855 0x64076446985fa 0x23405b80bb0bfe) (w 0x100420185150a1a 0x145c292830d0002 0xd0c01080f481db 0xea41d14021868a)))) (q (q (q (w 0x99413585230747 0x72421044758a3a 0xb34164821c892b 0xd0c118819a8933) (w 0xb54169821c8337 0xa6412b85ba8687 0x90417186d08953 0x149e1f8841e8983)) (q (w 0x104e1a684130da5 0x16ee1f681b30839 0x16f61cb81f3086d 0x76c0ef806b030d) (w 0x10362068524830f 0xfc22e4c1b3083d 0xc3c28a45df8332 0x12e21cdc40d0736))) (q (q (w 0x6f4287440d861e 0x18a423d827c8bcf 0xedc35c84a5045a 0x9f613582430d7a) (w 0x9e4187808d0571 0x184e236847d05b6 0x119c21f82910569 0x121c188822d040e)) (q (w 0x16e410f847908fa 0x1a7c13e838b0c26 0x14341aa852304d6 0xffc20185150a3e) (w 0x144428d834d0802 0x90c29282d909da 0x1464076839b0a42 0x100c35540ed8002))))))) (q (q (q (q (q (q (w 0x3b400085250842 0x81e168851481db 0x407685250802 0x8b6168800081db) (w 0x11f413584870621 0x241aa84610a46 0x198c1d385dc84fb 0x101c28a850d055a)) (q (w 0x9f613e851f080a 0x1064160851d05ee 0x147a148c23b0302 0x91428a8405021e) (w 0x8741488517050a 0x8ec0c080090526 0xaac0c042918a3a 0xc841d682310336))) (q (q (w 0x122c1ea42ab82f2 0xe2e0dc841c856b 0x60415682b5079e 0x6405e42b5859a) (w 0x6a40d681bd01ee 0xb7404f82b507a2 0x9ac188848508f6 0xb0433183a70a46)) (q (w 0xaa413c84070a1a 0x14541668181055a 0xa44155851f080a 0x1a5c17b80ed0002) (w 0x101428a82cd0302 0x3b414882ab0a3e 0x12c18b40bd8002 0x11042438261077a)))) (q (q (q (w 0x11f412a824f08de 0x9ac12086b108fe 0x148c014800908c2 0xc841d6835506b6) (w 0xd3429482f705b2 0x6f611982b68097 0xf8c2e442558302 0xad60dc82048523)) (q (w 0x11fc22083bd02a6 0x9ac12a8279085a 0x9a421c83a70a46 0x14a417b80bd0546) (w 0x147c203850d069a 0x1aa400080ed0096 0x3b4000804b0a3e 0xeb434c80208097))) (q (q (w 0x1434203851f0642 0x402584210372 0x12e29480bd01da 0xa8e142830b04a9) (w 0xd541ad822b0051 0xa8c28a84050a3e 0x8ae19382c68053 0xb9c31881190709)) (q (w 0x68428783d90512 0x3cc210843b0522 0xc841d684b7068a 0x1024202850d0a3e) (w 0x145c014822b0a2a 0x429480bd0096 0x9f2014c0ed0a32 0x8ec0c080090d82))))) (q (q (q (q (w 0x12e160851d0832 0xaac28f8405040d 0xc0a025c3df0096 0x95433282810422) (w 0x9a43128439074e 0x143c1cb85d90732 0x106c16c851d0522 0xf7c28c804b0d06)) (q (w 0x2402e8398817b 0x143208cc3ad06b6 0x10142038515017a 0x12c20d81190a3e) (w 0x12e1ef851905b2 0x147400485c30731 0xb340bc86b28013 0x1aca05ec2310476))) (q (q (w 0x2f420d82a306b6 0xf7c02585170012 0x2600080ed0052 0xa613583890d71) (w 0x148c11683550d65 0x1484000834d0052 0x42025c2f70582 0x4617b826b0712)) (q (w 0x6a205ec38b0001 0x105c1e6811980f2 0x66c204850d017a 0xb0400885230752) (w 0x144427683c90a42 0x147c00080ed0096 0x14a41168515080a 0xb6a008c5190012)))) (q (q (q (w 0x18a423d85b9054e 0x12e1358311090a 0x147c1aa85230d3e 0x90c160838b080a) (w 0x407683df0a42 0x8b428a84090a1a 0x4628c80090022 0x205ec1350869)) (q (w 0x140425241818d6a 0x90c1358389076e 0x23c07b420785ee 0x1a741e781a9034e) (w 0x60420a82690872 0xd7c28f84070a1a 0x81c291835506c2 0xd34290800101da))) (q (q (w 0x6060008529092a 0x1b32103c4070d55 0x9ac1c4804b054a 0x90c1a683550a46) (w 0x12e202851f05ee 0x4115c1bf0841 0x1454204850d0096 0x148400085290302)) (q (w 0x64c0fb850e8097 0x129428484be8303 0xe1c12d83b7043a 0xd6c0c084350866) (w 0x6fc28684070a3e 0x107c121851d04d6 0xf7c20d834d0d06 0x147a0c0c00101da)))))) (q (q (q (q (q (w 0x6042918355040e 0xf7c20f841b0a42 0x4400080ed0096 0xbb2008c0090a32) (w 0xe62025c25b04a6 0xa429141818602 0xe2a014c34d06aa 0x121c306842507b6)) (q (w 0xb0413583890622 0x9560df8000840f 0x1434103820f0a45 0x147c29480290812) (w 0x145c1168515080a 0x2429082c10022 0x1ae2014c0010a32 0x148c1cc826b070e))) (q (q (w 0xd3411d83550b86 0xf7c1c582c10a3a 0x1014286851f0052 0x411685150812) (w 0x3b400885170a32 0xa40dd85188053 0xc2c02584988377 0x17b418c404b850a)) (q (w 0x104c26b84ad048e 0x10641aa852304d6 0x179c20e42078582 0x143428f82070b76) (w 0x12c28a8409080a 0xf7c1cc8435026a 0x147401482f50376 0x4428b85190002)))) (q (q (q (w 0xe24281402981da 0xd5419b852307a6 0xd34119869d08ea 0xadc17a85290a42) (w 0x13042ff85d68377 0xf6c21284b50c52 0x7c16382f50836 0xe24135830b050a)) (q (w 0x95c10e42078a52 0x1432116c2230746 0x63c20383d90346 0x10841f0822d0a3e) (w 0x6ec10385230836 0xa1418582b9056e 0x68e290851d058e 0xd3425d83db0d69))) (q (q (w 0xd54291838904d6 0x6ee28f80010bca 0x14340dd82550841 0x68c28a84050812) (w 0x1484294800101da 0xc2c0de85c28347 0x6ee28e82c7050a 0x143c2e180bd0731)) (q (w 0x143428f829106b6 0x6ec28a8409080a 0x68c1ef841b0d06 0x2400885170052) (w 0x146400080ed0a3a 0xf8c0bd83d68003 0x4618682f08013 0xa624c804b0301))))) (q (q (q (q (w 0x1232025c0af03bd 0xe7421940bd87be 0xf4c30883d481db 0x68e0f681fe8303) (w 0xd920ddc17f094d 0xfac10e41bd820a 0x8b633c83ba840f 0x1982123c1b90401)) (q (w 0x58c18f425584a2 0x9f60f782010406 0x92144c2870571 0xa4c1474025809e) (w 0xd740e58420851f 0xa8e07d80f48523 0xef2152c2170741 0xa9e13883070cf2))) (q (q (w 0x74a155c083016d 0x428942c78886 0xc9e1f384348003 0x10ca19bc471093d) (w 0xa6c1f8435f8262 0x8b4183438b883a 0x20c0c4422d84e2 0x30a183c1a70356)) (q (w 0x782034c01d00d2 0x1dc302439b823a 0xf3e17e84d88747 0xbca1f5c0bf0a65) (w 0x6340f042f3815e 0x2c30241e183be 0x16fa209c535001a 0x51c15144158a6a)))) (q (q (q (w 0x1c20941478032 0xa6c14983d28827 0x10b60ad814c882f 0x142a21fc2930515) (w 0x29c30242938526 0x94c12544438156 0x982230c3850702 0x14d420944678c56)) (q (w 0x11be0e282048827 0x704100447182d2 0x11e611d821c88eb 0x11fe0bd83e307a9) (w 0x104a245c0e90295 0x76a246c1ed03d6 0x14b225bc1df00d6 0x71420944c184d6))) (q (q (w 0x116c23944d78382 0x11ca22dc1e7097a 0xaf225ec2710c42 0x31a276c2b700d2) (w 0x112a280c067002e 0x189a225c65f021a 0x22c05d4503810a 0x142e14782bc8a13)) (q (w 0x612287c067018d 0x14461ec83d30322 0xae4114c2310451 0xa141ec4513857e) (w 0xf4c0c883d88a2f 0x6141ec4519850a 0x6aa28dc2850a32 0x30c0a8451d81de))))))))) (q (q (q (q (q (q (q (q (w 0x2b4327451f818a 0x88e111821c8a43 0xc6e32f86790635 0x1312291c2fd08b5) (w 0x18e42cd452582aa 0x8ec11982bc8a53 0xae400d82288b73 0x96c1c14229857e)) (q (w 0xbc22ddc24505e2 0x1726058828d052a 0x6ac0d380890a1d 0x17761aa83448bb3) (w 0x10722f2c1050db5 0x6142ea80db08f2 0xe0c0eb818488f3 0x10c42198251031a))) (q (q (w 0x75c1c14395872a 0xb8e218843305c6 0xbc2172c42f05c9 0x10ea178c3850872) (w 0xbc21bbc37705ce 0xb96172843503b2 0x75c21d82e10869 0xb8c1bb82e506f2)) (q (w 0x8ec0c0841d0baa 0x1bc1ca821d0932 0x105c1ef83d507a6 0xb8e0f7843285c3) (w 0xb8406d832f030a 0xf7c1ea83d300de 0xe5c0f9843285c3 0x17540c5832d0966)))) (q (q (q (w 0xb8420f86830836 0xf7c1ea83d300de 0xe04129838485c3 0x10640eb81fe84a7) (w 0xd9406a8185020a 0xf541e9806f0476 0x16ec168818085cb 0x8ec10e82530872)) (q (w 0x7fa178c32d082e 0x3540c282f103b2 0xd9408283d500de 0xf4c11d82e50832) (w 0xb940e4841c85cb 0xe3c0e384b285cb 0xc340c042f18316 0x105c1e984b90552))) (q (q (w 0x40420e42e585ca 0x12cc10e83630c76 0xe1423f8117065e 0x99c173847906fe) (w 0x1a8c1d382a90302 0xf4c037841705ca 0xe4c1c0426787aa 0x10242b442a9874e)) (q (w 0x13bc0ef42e58a62 0xe0409a838505cf 0x45c129821d0506 0x1754341818b0966) (w 0xcb41ea806f083e 0xa0e1e982670836 0xd8e1e983770301 0x84c1b1828505cd))))) (q (q (q (q (w 0xe141c081350506 0x12cc2ea811704a6 0xcb4341841f0316 0xf4c03782670836) (w 0x22c063428387aa 0x175409a81df0156 0xd8c0f6813886c7 0xaa41d686650b72)) (q (w 0x62c25985d5022e 0xf4c0378683083e 0x99c20d832d07aa 0xe0a09cc2830872) (w 0x45c098812f05ce 0xe0c015824a85cf 0xa141738139026e 0xa0c1d686650422))) (q (q (w 0x12cc2ea81170552 0x1bc341841f0316 0x106c19683d507a6 0x9ac130413984ce) (w 0xcb417582f08497 0x12a173c06f0baa 0x6041738383026a 0xeb433282130272)) (q (w 0x12cc08b82a90506 0x106c2ea818b065a 0x1bc133841f0d06 0x118a09cc3d507a6) (w 0x99e2cc800b000e 0xa0e0ae8159000d 0xaa60ae81590965 0x152c005800709e5)))) (q (q (q (w 0xbae054859c85cf 0x1c06280c30295 0xb436a42f18016 0xb9a1b1c14d0296) (w 0x86c0c042e7801a 0x46c06243778662 0xe3e25b836286f3 0x77a178c00d05e1)) (q (w 0xa7c191438f871e 0xe4e21b829f8866 0xe561ea829707e5 0xf041e282590c81) (w 0xfce1908344878b 0x52a20bc19303b5 0x16f2217c10101fa 0xa7e0f98397053e))) (q (q (w 0xc8a0c3c1f3030d 0x12ac0ef43978cb6 0x62c20b44318222 0xe5e1cb83ee882f) (w 0xfbe17b82f909d5 0xf52114c2bb0451 0x18a413042bb81ba 0x11e61218260886f)) (q (w 0x192225bc2870a25 0x8a2277c30f014e 0x2bc30f801b0a16 0xbf42c342298156) (w 0x16a21f7c3ef09be 0xbc0ef44df87ba 0x63a279c0ab0172 0x772285c3a70752)))))) (q (q (q (q (q (w 0x10ca280c0b90a02 0xe9c1d2451387be 0xbc2dd86530706 0x13cc280459d8062) (w 0x16a601e84c28a03 0x8c04d86450129 0x7ac10045b980ee 0x16f612d83a08b77)) (q (w 0x179e21a8433023a 0x2520cac195082e 0xf6c32544178206 0x7ac21782f08bff) (w 0xfbc31e461183da 0x18560e382048c27 0x16f621985bd0869 0x6560f581950401))) (q (q (w 0x188600b801d029d 0x6ac0d3850f0872 0x107c11d80fe8c4f 0x84c2e040ff883a) (w 0xfc607f83f10536 0xc5a2e0c21704ed 0xbc092462b84d6 0x3f4069842f029e)) (q (w 0xea41e040fd8202 0xea41b3412586aa 0x10ca1b3c3c3078e 0xb7a0f8c3ed03e2) (w 0x9d410e43c38486 0x42411d836884eb 0x4341b741098832 0x10660dc81a286df)))) (q (q (q (w 0x812318c1ed03bd 0x18f60ae863b836a 0x1a72320c191034d 0x7fa119c2b70466) (w 0x52a15bc15903ee 0xebc21d4645805e 0x1916322814e8c93 0x10ea325c3610789)) (q (w 0x9c297464f8762 0x1306260853a804f 0x194e0b181690825 0xa4a039c0730745) (w 0xc2c2fe4293855a 0xe8e0db84d6855b 0x140a039c07900e5 0x3425944d7861e))) (q (q (w 0x122e1d8848a8967 0xbaa281c0770dad 0x36414f42eb861a 0x17f631986a0853f) (w 0x3fa0cac0d90329 0x3542dc40ff8c72 0x192e069864a8b73 0x16e22cec02d0b39)) (q (w 0xeb402e45b9800a 0xb9e2a582e680bb 0x196e14b83f507a9 0x1972331c0170dc1) (w 0x20c0bb465d8006 0x19ce0c681a882ef 0x19e610c832f0d61 0x3de0c4800501ed))))) (q (q (q (q (w 0x626196832f0781 0x19fe243860d08e5 0x1a2e0d580ef01fd 0x2061a2808106d1) (w 0x16da0bbc1770019 0xaaa34bc5a7069e 0x2da041c083071a 0xdc090438d80f2)) (q (w 0x6aa01bc38106fe 0xdfe07d812180f2 0xe9234cc1990839 0x147a1d2c38104a6) (w 0xa0c005851f801a 0x120a141c15902ba 0x166c003800b001a 0x8b61c4822c8d3f))) (q (q (w 0x1062350c0ad0171 0xcc0ee441982ca 0x7ac06c86370067 0xe560bf83948c6f) (w 0x1a9632d80eb031d 0x3b61ce839701d9 0xe5e0dd80fb0721 0x1c005800d0191)) (q (w 0x5d4259439d8656 0x1aae00680c28d53 0x16ba0d1c1590345 0x16121eec5b307ba) (w 0x7fa357c4e905f6 0xebc1c746b182ba 0xa1400f46b3823a 0x19fe33f862a8d6f)))) (q (q (q (w 0x197a058c2490161 0x1aa2326c4730c9a 0x76a35cc16302d2 0x740d446bd82fe) (w 0x198235fc17f0722 0x198615c82bf0462 0x7b408b86bd053d 0xe4c1528322853f)) (q (w 0x5c0d542a58b7a 0x4c41c943238032 0x4c41c046c1854a 0x3ac35446c7874a) (w 0x10a2366c1a90356 0x8aa16ec2dd0bfe 0xe2e1b0822b8716 0x122e08e815d0915))) (q (q (w 0xe722ffc1c70839 0x17fe20e85ff0386 0x1242343c6870869 0x165c006800b000e) (w 0x3400380c48b2f 0x6d41ce865a8da3 0x1c27a46d38372 0x15762ae800d0016)) (q (w 0xf412184670625 0x119e1aa80208627 0x12cc311840304cd 0x102c294800d073a) (w 0x1b5610081f503ee 0x30c36a81a70825 0x2c259800d000e 0x7d40fb840b0a52))))))) (q (q (q (q (q (q (w 0xf7c20e46d58402 0x150c17c83128db3 0x136c2a48547098a 0x5ac30a43138a9e) (w 0x1b560e486d50dc3 0x76a371c3a90041 0x62417846e583de 0x1ba620385a28dcf)) (q (w 0x1bae295810d0a71 0x1bb623b80bf001d 0x1bbe29c84790a59 0x117a007c00b001d) (w 0x1654005800d000e 0x1bce0fa82008de3 0x982133c00d04cd 0x4822f8c13f0be2))) (q (q (w 0x115c226813d01be 0x150c136831281bf 0x48626d84c5017e 0xbba189c3a90689) (w 0xc2c14286850cc2 0x8bc11b82ac889b 0x8de08b86bc845f 0x15da262c1b9034d)) (q (w 0x106a26dc4030812 0x52a330c331065a 0x1af20d0c1db0342 0x80a08ac1ed022a) (w 0xb1c16f46bd82c6 0x13402b84c6858f 0x140405b404d84ca 0x140617e84dc84cb)))) (q (q (q (w 0x1bd621482f70ad1 0x15c2026c03b0099 0x1bde20384db0642 0x107237cc1e709b9) (w 0xa5c14546fb86aa 0x11f416e429787b2 0x9c432642dd8c1a 0x5840af8575098e)) (q (w 0x1bdc1ea464d82a6 0x15ac17e864d0ae6 0x151426e81e70a5e 0x13e40e082010332) (w 0x107a326c15d02b2 0x136a37ec3e30386 0x1732326c52f0c9a 0x193632686ff8822))) (q (q (w 0x131c26e80bf0ad5 0x5640c584f88e03 0x62e101820102ba 0x6340fc81590dfd) (w 0x62e32684230316 0x26404a80150479 0x10d2326c193032e 0x11bc27c46ff87be)) (q (w 0x1c0e101866903ee 0x13e4382c1f508e9 0x15ec381815d02b2 0x70c100418b8316) (w 0x7dc30a84f88e07 0x13e2383c20303ea 0x67c0e7470983ee 0x4e41c384268e17))))) (q (q (q (q (w 0x19d2213c3210c4a 0x1042312c3ad0d4e 0x1564135844b02a6 0x2e426a803b0aea) (w 0x27c2b98675061a 0x19d629784070ae2 0x101c2b886250a89 0x14542a286750a5e)) (q (w 0x17342bd856b0316 0xc341ed86f48c4b 0x15c437b84b90272 0x1b8a33ac52f080e) (w 0x4940b581650bfe 0xf6c1c385750c5e 0x15c4214842b08e6 0x12d433a85730a02))) (q (q (w 0x14bc20381d308a6 0x15a423d869283a7 0xe1418684b50482 0x1bdc25c83ad084e) (w 0x74c085810d0ae6 0x14bc20385710a2a 0x62c2a286250df2 0x136c2e6856b0af6)) (q (w 0xec0a041d38a5e 0x14bc37b82e08283 0xb8619082e0870b 0x14ba213c1f50e11) (w 0xd742ff4453880e 0xc42213c1f7084e 0xb040a18315009a 0x127c20d84510bda)))) (q (q (q (w 0x4c409b835b0942 0xe1c1d0821d06de 0x144c17a825b052a 0xf5c18e8427086a) (w 0x15c436a856f0c46 0x1362b9810d07be 0x109c1b783870a25 0x81a09bc3df063a)) (q (w 0x50e1098217097e 0x7d41ad85c30869 0x6042ea81850db2 0x4dc1e9814300de) (w 0x5cc0e78457093a 0x4341ef86d50ade 0x15140e982e10ae6 0x1c2a0a1c18b0a2a))) (q (q (w 0x13409b84a1088a 0x15cc08681430c46 0x114c2b8852f05c2 0x62c28a81d30ad6) (w 0x14bc26d85cd0a8a 0x4f40a987068287 0x81e0378184827b 0xe8431183d301b2)) (q (w 0x1bfc2b9825b026e 0x151417083df0a26 0x50c0f1818b0a2a 0x15c42e681d30daa) (w 0x67c026413788a6 0x4f2026c4db02e6 0x11441c28573021a 0x14bc26d81370942)))))) (q (q (q (q (q (w 0x62c28a85cd03a6 0x2841a9413d8a8a 0x10f422e81e90146 0x79426e40a18196) (w 0x4f407180e10142 0x1114093804d03aa 0x96c250810d0742 0x144c37f81370ae6)) (q (w 0x173436a84db070a 0x13dc2b6855708a6 0x62c28a852f0a8a 0x78c2b581d30846) (w 0x9cc13a404d8286 0x1914310850e8143 0x28e077851d034e 0x32e07f819107e1))) (q (q (w 0x15da070c6450c4d 0x8ec0de40e387ee 0x69a093c61b0db2 0x195209bc18d0326) (w 0x19340d2413d8486 0x16d20a1c18d01aa 0x6b20c5c3fb0802 0x34003800b0186)) (q (w 0x9c42d9419f8d52 0x6b61908252834b 0x6f620484010a79 0x74e09a812f0249) (w 0x75629b83550a75 0x14da0f2c35d0691 0x5420f4c409080a 0x2c36841518c16)))) (q (q (q (w 0x59c0b684b284a7 0xce01981da82cf 0x69a0b6c59904cd 0x1c00582678186) (w 0x86c181860084e3 0xbdc264421b8432 0xff4274427389a6 0xd54210427589b2)) (q (w 0xdbe0bd803286a7 0x18a1c2c6a9094d 0x18e04d8095053a 0x3e003800d001d) (w 0xacc0d5801500c5 0xd84210401580fa 0x1f6259827080c7 0x1182133c0c704cd))) (q (q (w 0x38c2bc42718872 0x9ac25d40e38316 0x72c031418b8712 0x15841c4856280c7) (w 0x2c1ce82708397 0x15ea138c30d04a6 0x114c2b8429d8c12 0x3423b41e983d2)) (q (w 0x168a159c00b000e 0xd8631a85710802 0xe862d682f70b01 0x10e41c0812b006d) (w 0xf4c10383d4806f 0xfc61f186fa840f 0xf02202c3e30839 0x13ec2124421826a))))) (q (q (q (q (w 0x109e0948252884b 0x2c006840308c5 0x14da21ac413000e 0x14f221ec40307fe) (w 0x12ca229c43d0dd2 0x7bc30b82a502d6 0x6f4187804c854b 0x1176185853088af)) (q (w 0xf6c1a6818b03a9 0x7560b482e68317 0x70418f80ed0d81 0x108c10182010392) (w 0x117429740ed83de 0x115a22ec1bd0806 0x100c29c445781da 0x183c0c585da88c3))) (q (q (w 0x14b42a0852f0392 0x6f41fb84030a7e 0x118419982d907de 0x62e22e845308ae) (w 0x62c29e830f09b5 0x14cc201858e8317 0x3541b2418b8316 0xf7c36c82d5040e)) (q (w 0x81e0e486d50c36 0xb56259800d052d 0x62c0c782070b9d 0xb660b2839c840f) (w 0xcce0fb81f50739 0x804169835d0302 0x72430d83df0db2 0x17a22bc30d061e)))) (q (q (q (w 0xd2411386770426 0x16e4081810501f6 0x80410281f50666 0x173202fc30f0872) (w 0x81c0c5830f08ae 0xe8c1fe869e8207 0x14c2103c1c1038a 0xd1222bc58507fa)) (q (w 0x714102810501f6 0x7d42de445d8872 0x7404b446181b2 0x4241b480f5047e) (w 0xf342e780210102 0x18c437282e30542 0x1b7c2fd81290262 0x7240e281c1063e))) (q (q (w 0x108c21c82010406 0x12cc019401d83de 0x5941b7816b02ca 0x40c00e818a8103) (w 0x25e2598296803b 0x40e186830f05a9 0x40c1f1818d07a9 0xe72084c16502d6)) (q (w 0x594084818f07e2 0x18e4208820102d6 0x6641ea41098392 0x173214bc18d047f) (w 0x62c08482d5861e 0x25402780b48213 0xc34145829300da 0x183c20f83d705a6)))))))) (q (q (q (q (q (q (q (w 0xf8c0c681970db6 0x4bc0c581f901aa 0x4240e482010822 0x7618785cd003a) (w 0x864196827709e1 0xe740814109842a 0x624334846f0207 0x7ac04041898872)) (q (w 0xe741bb408181b6 0x5ac04082158206 0x1b7c187830d0312 0x15041fe85b68103) (w 0x8660f584748313 0x80c23781ed0429 0x856186830f0432 0x125433b834903d1))) (q (q (w 0x40c2dc810501f6 0x72431c820103da 0x85418782190872 0x62c18785cd0207) (w 0x10242b5401d803a 0x73c0b981188317 0x165c173810d01be 0x8040fb81e30e0a)) (q (w 0xdfc0db820502a6 0x1f206fc1b7040a 0x3640b8407d801a 0x37c000411981aa) (w 0x6dc10240df803a 0x42621c8108839f 0x4bc0fc80790ce5 0x8560db8201040a)))) (q (q (q (w 0x6aa06fc0df003a 0x1e410286db01f6 0x14942a84277836e 0x5ac084819e8517) (w 0x86410286df01da 0x6dc04e80790102 0x13fa040c0df003a 0x6a40ec86b90d36)) (q (w 0x9dc1008205002a 0x2040db807500f2 0x9c200ac01d01be 0x80409781f50436) (w 0xda00ec30d040a 0xde138839d065e 0x740f4805f08b9 0xa5a00ec015061e))) (q (q (w 0x1340de81e90642 0x4bc00a81f9061e 0x7600e82050402 0x7402fc1c905a9) (w 0x9c41ce8678803b 0x1d621c830d0432 0x1d603a81ed0401 0x14ca040c01d002a)) (q (w 0x17c04040df8316 0xb4c08185de80bf 0x11bc0828495083a 0x17340e2820103de) (w 0x7600e805f061e 0x6a4097818d006d 0x6dc03c82050402 0x5403a801d002a))))) (q (q (q (q (w 0x9da00ac01d036e 0x54238846f02d6 0x7b435e4015803a 0x14ec1fe85b0803b) (w 0x341ce8096806f 0x1d612986e480bf 0x1af2007c4cd001d 0xfec27c408183ee)) (q (w 0x4141c8822a812f 0x3b60da80d501f6 0x16aa081c1b50bdd 0x41626885b1097a) (w 0x52084c1cb0acd 0x14a4259418b8276 0x6f60b181fc833f 0xe842c181550459))) (q (q (w 0x72e21182f704e6 0xccc0ecc4b30c45 0xf7c37f868703ea 0x69c19e83d883f3) (w 0x6bc25986d283fb 0x9cc0e581a4845b 0xfa20d2c319062a 0x1b4a0e5c0d50d4a)) (q (w 0xcf40c74271835e 0x6a433781b9072a 0x23c064427382fe 0xfe42d14087810e) (w 0xffc2da408f87ee 0x18e420c8384852f 0xa5c2d242d58372 0x5d431b408f811e)))) (q (q (q (w 0x84c11d8526852f 0x129c0ba822b06ca 0x3541c5431f8372 0x9b421b433d836a) (w 0x1c3554349890a 0xd7c2de436f8016 0x186c14983d286bf 0xd641e2437787be)) (q (w 0xdfe069816b06b3 0xe5216ac33d05a9 0x91a11bc237031e 0xd5437d822b0332) (w 0x4640cc840e867b 0x129c07b83068233 0xe161c484de81ef 0xe2e0db81270821))) (q (q (w 0xb440c085c303f1 0xd741ad833505a6 0x1b6430d83df0716 0x5541534181836e) (w 0x7f4005806883f3 0x14a421d861d052e 0x3ac0bf81a90972 0x4541ce40698722)) (q (w 0x72c31b80c30cb6 0x30e0bf84b90722 0x11dc24882fd0561 0x3ae2fa846508c6) (w 0x6f20fec4e30565 0x46420e41bd83da 0x7e42d941198456 0x7e62d9869709a6)))))) (q (q (q (q (q (w 0x1762115c03f0d41 0x1b5a153c26701e6 0xc8c13340898112 0x2dc05d802d0106) (w 0x17da159c0790563 0x1e410082050286 0xb4041861e8287 0x50c28180b70176)) (q (w 0x11320a1c18b00f2 0xb4e14280ad0c66 0x80a191c3d1068d 0x8b21a3c1650842) (w 0x8b627f81b5019e 0x9ca0a1c1b70285 0x9ce21d86a300f2 0x81a1c5c30b0d6d))) (q (q (w 0xc3411542078392 0x28e1d880a28457 0x32a070c43901c1 0xc3c2f040cb8c72) (w 0xe561d484668723 0xb560dc833d05a9 0x172219ec18b09a9 0x84c2e043a18062)) (q (w 0xb5419e808e878b 0x50c09d818b04e6 0x2dc11480ba811f 0xe141ee422989de) (w 0x41608284290856 0xa3414a82170499 0x412126c3a10c7e 0xa9c04781f90dba)))) (q (q (q (w 0x23c0d284870c1a 0xb0c2f441058c26 0xb0404d80130906 0x29c03c80bb020a) (w 0x50c0c5838d0156 0x2e4155824c820b 0x4c32341a5815e 0x2dc05d80ab0dda)) (q (w 0x69408280790c32 0x812082c1430316 0x41408cc1190bca 0x1b22082c08f0276) (w 0x17a423180eb04f6 0x2ac05384590906 0x694309838d013e 0x2c15340eb8112))) (q (q (w 0x7ac076831f034b 0x18e41238083040a 0x4ec08281bd01d6 0x20e04781430316) (w 0x23c09d811901c5 0x1b341fc845e81d7 0x29c24184ff00f2 0x1e6044838d0156)) (q (w 0x12e410280ed063d 0x20c07581bd00f2 0x23c0a1818b0276 0x2ac33881ca80f3) (w 0x5fc06182670376 0x812041c5c50d7e 0x20c2058069072e 0x50c0c5813b00f2))))) (q (q (q (q (w 0x62c1144069836e 0x1e6034808d0286 0x77407980a70459 0x6e40f68115046e) (w 0x5fc33781a904e2 0x50c034808d00f2 0x48c15281da80d3 0x7bc14b83930262)) (q (w 0x20e096825280f3 0xa7c03ac4b300e9 0x91c03c81b5035e 0x185c27982010406) (w 0x1a40c5813b03de 0x3dc0bb81a480f3 0x7d40fb830701f6 0x6e431c8247040a))) (q (q (w 0x1a409d807901c6 0x22604b869e80f3 0x18ea047c375031d 0x6bc379409782d2) (w 0x3ae09d82768187 0x62c07584d50b8d 0x20404b808881d7 0x25e03480c301d6)) (q (w 0x6e436a86390301 0x62c03c843b012e 0x234158406980d2 0x1a60c58069036e) (w 0x13aa03cc1b70565 0x9bc2254097814a 0x3b609a83a481d7 0x5841d586690dcd)))) (q (q (q (w 0x2ca079c1030002 0x3aa07bc0b7055e 0xa1417640eb82aa 0x41619d82be8207) (w 0xf0a08ac15d0409 0x29417c862b0be6 0x69c0a281da8233 0x5d415441238d52)) (q (w 0x3bc0d380a302fa 0x50e02180ba825b 0x2520a2c0a708ed 0x52a0bbc099047a) (w 0x1b41ec417d81ce 0xf4075418180d6 0x62e057826481d7 0x50a0d2c08b0dad))) (q (q (w 0x21414441bb80f6 0x72e11182ac837b 0xd5418980fb0c95 0x19ac0c241f9872a) (w 0x2ac23242238baa 0xff429c4229814e 0x136422d853a845b 0x161a11bc5410a72)) (q (w 0x8f62d685670786 0xaf204bc0970b0d 0x11ca126c01b002e 0x79c16342658d8a) (w 0xc6a133c243014a 0x8b42d5427184d6 0x996132865e845b 0x99a139c3ab0875))))))) (q (q (q (q (q (q (w 0xd2418b4277821a 0xa26136803d04f7 0x1ab2146c3e3023d 0x14c214bc25704b6) (w 0xa1c0c2429f880e 0x157c203852c854b 0x167c2038538854f 0xaae03384b08553)) (q (w 0xabe1c484250785 0xefa158c6610cc9 0x70c15242b3861e 0x1ad420f83d307aa) (w 0x1684203853a857b 0x71c33386148587 0xb5620384c2858f 0x4f2176c15d0c29))) (q (q (w 0x71408a413d8712 0xa7e14f857e822b 0xcac06b832d0041 0x96c0d883028627) (w 0x14ca02ec05d0642 0xa941e9431b880e 0x193c21d818f0576 0xd9c36183c6854b)) (q (w 0x73403d80f68577 0xc7e187843b037a 0xa5e1a0805d052d 0x2dc14381050301) (w 0x73403d843b01ee 0x3de18780790b9e 0x6e40c783770d15 0x1b5423082a50c9e)))) (q (q (q (w 0x5a430a410587be 0xc7c16880f6854b 0x5ec08884b281ef 0xea40698358863f) (w 0x6ee18781ba81a7 0xc7e0ef831f03b9 0x79218dc31b0b11 0xd2a0f2c3b101d2)) (q (w 0x3c61d8822501e2 0xa5614a82990d39 0x14aa14cc4070a99 0xcb607b855307fa) (w 0xaf620d83350579 0xec04081d500ad 0x12a4346812104ba 0x10ec15e82c10932))) (q (q (w 0xbd408280010532 0x151c2a782430a96 0x15441ef84610a86 0xc3c07b83050daa) (w 0x3dc2a4852b065a 0x8140838058820b 0x80c04081f505ce 0xe42083c1530516)) (q (w 0xef425784510282 0xd3c2a8826b020e 0x97414b80e50aa2 0x1924181800104ae) (w 0x154c2a1854b052a 0x1742a683410a92 0x41418780f7060a 0xac202ec0f70a56))))) (q (q (q (q (w 0x1b541ef834105a2 0xc14082805d05c2 0x7bc0a4839080bb 0x396182805d0876) (w 0x89433183230dc9 0x714067812906d2 0x80427981470416 0x13541c886190406)) (q (w 0x3de182805d03de 0xaec0b5816500e9 0xdcc181825704b6 0x10ec0c782950766) (w 0x3dc18281ef0c2e 0x3961a0805d01ca 0xdd437283cd05c5 0x108c36740f786fa))) (q (q (w 0xe0c08b81ef020b 0x6c4181825b04a2 0x17421d80e501ee 0x49a072c30f060a) (w 0xe740ec40f78202 0x96c24c80bc820f 0x1740f782e30c2e 0x17618280e507be)) (q (w 0x17405ec30f00f1 0xff420185b480bb 0x14f41fb853e81cb 0x25c2aa412181ca) (w 0x79c2a64097847a 0x6407c412789ca 0x3e60cc84348033 0x26c36d804f0821)))) (q (q (q (w 0x724168807b0722 0xa4404dc13b009f 0x136c16881c906a6 0x4a60ce845301ca) (w 0x1044100815901f1 0x107c0ce84530522 0x39426d82d10392 0x3962cc81290002)) (q (w 0xc1c0d98641083d 0x64415b816c81f3 0x6ac28e81a90196 0x6e42c780690002) (w 0x3e2065c0e50a7a 0x3be1b080ef025a 0x16640518329048d 0x6e42c780690002))) (q (q (w 0x32a051c0e50a7a 0xb341b2841d011a 0x6e41da80a306c2 0x32a051c0e50a7a) (w 0x1a400081ab01ce 0x39429e81b90b1e 0x14f435a83b5011a 0x42cc80ef01ca)) (q (w 0x14f40dc858f00d2 0xbb4051408d81ca 0x14f40348001011a 0x14f2046c58f01ca) (w 0x28e07180e5017a 0xad4051408d811a 0x404685af02c2 0x163c072853d00d2)))))) (q (q (q (q (w 0x28e1d5842c811b 0x28a05ec3a90d21 0x54400540a3808a 0x982065c11b0862) (w 0x9b413d40e388d6 0x4bc099805881cb 0x2c003851e80b3 0x3be17d82dc8017)) (q (w 0x3e621c8283029d 0xf5a08dc4390359 0x1ac2094c199031a 0x48c0ff412d836a) (w 0x36c0f581a3025a 0xe3c30882048247 0x4be1d3811d02c2 0x40af81cf0099))) (q (q (w 0x1a62b5804d00d2 0x11c427c41338432 0x1c04034801d0266 0x4ce17b831480d3) (w 0x5062b984090a71 0x144a0a3c1930d31 0xe1c1c4857b03e6 0x53e17c84dc8293)) (q (w 0x5242bd81f109f1 0xe3a0a4c3870712 0x54608881ed02b2 0x89a0c6c1c30809) (w 0xa4407c82310036 0x54427c80e903ca 0x6e2b7864f0762 0x131c00e82a509f1)))) (w 0x1564121814f0512 0x1a418682e50ad6 0x7a42e6801b0002 0xe9809a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425454),(3,1026919682631073927),(4,1121529911972421813),(5,71939498793112199188775054),(6,1026919682631073939),(7,810742502202146832),(8,120960977551514),(10,1826990),(12,1035927981128999055),(13,75264155630645856613818454),(14,12550774929),(15,999917878962176135),(16,71939646596776408078729384),(18,7379494858986439647366),(19,100065893597238),(20,76473745663674071132086487),(25,8633923006042299809964),(27,136355549462640),(37,120409141239978),(38,117660227911766),(39,1121528263040417960),(44,936852637952909448),(46,133605495619799),(47,73450656238788712510881960),(49,136905372663977),(52,14362001441),(57,10134569014),(58,9335079424828491792552),(60,1818807),(62,8412544060560386654376),(64,16979959953),(65,1067478468093370536),(67,1022435325195247754),(68,1117010367413059752),(70,1982578),(71,131407546204387),(75,104581381609640745281486940),(77,1121528263040368687),(78,16174743697),(80,1085492868750647441),(81,1085463729074946187),(88,8670969634171383144587),(94,1121528813870252208),(96,194621209362531),(97,16980041909),(98,94018043199622),(99,98416089710726),(100,124804368777350),(101,589328374371452072432843735179),(102,92918531571846),(103,95117554827398),(104,99515601338502),(105,9298244509318174343337),(110,16040878255),(111,14362787936),(112,8228076619823022727334),(113,1661872248267030542),(114,29319845682389374684241934),(116,8228211727262355906646),(117,37783101309046414865981457),(118,623994324130726197704858771626),(119,1032515441575152628214060523546),(120,1040455773166362759),(121,132503433478190),(122,819750800968704134),(123,76473745663680668939722921),(126,8781704123665549222057),(127,9187577558973266985127),(129,8966117539901095993546),(130,139100838912172),(131,76473745663674068514472104),(132,1135039063197065294),(135,1094504467595583690),(138,1433769),(140,279806791223248854758038175773),(141,8966176092743834116266),(143,1121530463808970968),(144,16644980918),(145,842274297670443183),(146,1121528814205984944),(147,1035930177266040893),(148,133604757184693),(150,103366375366825),(151,1085496718114906287),(153,12987070831177367224352),(155,103916131229862),(156,9187577560622870315190),(158,896306371543924372040243961903),(160,128657223237738),(161,122057535963281),(162,842258351731556380),(163,136904768463029),(164,5050921694852789818709561884631126),(168,130854434496685),(179,8892357563211104788625),(182,1089970077414260850),(187,6789158506335818612870),(188,1094503917638443206),(190,8781474434586324058281),(192,133605830647955),(194,837769598330101906),(195,76473487157030168680571050),(196,138555109589116),(197,122060489064635),(198,136905507012789),(199,15705358563),(202,1139542659670909103),(205,8781695141208057913558),(207,6789212565475876470904),(208,589316285113278448538756702378),(209,102816686661805),(210,122060220276871),(221,14429839505),(222,1094496769738989715),(229,601708682971479263127449272524),(233,1121528813870096557),(240,102816485294234),(244,15436791990),(252,5111783787106347402141422176354478),(254,98967590600732),(259,1515692),(260,12470512451469814947858),(261,139100771786924),(263,16175128795),(266,16912957623),(268,1532085),(269,16980418778),(272,13282196222757367775272),(273,102266796662930),(276,1080966725309087856),(277,14698029195),(278,136355146809450),(279,1094495120404390089),(281,8597218688323234226386),(283,5111761502067953406028900836171802),(284,1071983718934585510),(287,1094498966950027442),(293,12322934001327489499150),(294,999917878961627271),(297,1026919682631098536),(298,1026942225639629000),(306,114861530230040104836759632),(307,309517351981630540618521722909),(308,1949911),(312,2535581007247682056356713220931616),(313,16175055023),(314,16644489244),(315,309517351981630540618521763869),(318,139100771459196),(319,103916264439862),(326,9187573055923462799541),(327,1089990971155439762),(328,136904701575337),(329,119861331779735),(332,126456319918135),(334,138552827887740),(335,126458468417626),(336,121508115734677),(337,819752450638798982),(338,16711491729),(339,15436529742),(340,128658296979562),(341,102266997989527),(342,1094495120471548102),(343,309520072839559989372977274906),(345,127008090284167),(347,139100570378413),(353,131956831862896),(354,15973703895),(355,16711876777),(361,1094495120403906699),(362,100065222647824),(364,1085492316847087784),(370,119861130215514),(373,1794195),(376,71939498793112749145948328),(377,999919527894007995),(393,1071983720276607150),(397,15436529760),(399,73450656103665879947215002),(402,16242229475),(403,1139544311153000629),(404,8523422686684984516783),(409,139103456174248),(411,2974031),(415,37783211944482009621430304),(416,14832845001),(417,136904500256972),(419,132507124957357),(424,118761685827734),(425,1121528813870317752),(427,8523395679932774531207),(431,9335151511563211866289),(433,8781442908838840983698),(434,1080992019110232232),(439,1026919682631073959),(440,8929066404872709161106),(444,842269349062525062),(447,9298244511517399376041),(453,1094495120471548039),(456,1761422),(458,75264524642109965081100456),(460,1139547611231781084),(461,1058448728716075162),(462,124806650757288),(465,12416548918),(481,12765628834750780792858),(482,14295900304),(485,14497276114),(487,819723858168487990),(501,819684821210210321),(503,138553095626845),(505,8966189605742343676070),(506,1135043461982617780),(518,15772475607),(520,2039984),(521,819754099772031030),(522,977399330331082806),(523,828759649557856404),(531,1026919682966642856),(535,1071958427885191337),(542,15436529779),(543,981904030141407378),(544,3481969),(545,842273196279382070),(546,3547451),(547,3187043),(548,3318099),(550,8966144560948835467414),(552,3547439),(554,3416379),(555,136354073067610),(556,102814740168794),(559,1035908187906162790),(560,1139544862251368629),(564,37782916796570231252451357),(567,1441961),(568,1384593),(572,12322906976431257542670),(573,3383643),(574,3416411),(575,1121529913046163637),(576,16175128791),(577,1116972981198831736),(581,1058472918575866025),(582,851283146125410358),(584,1053922586415644778),(588,1121521666105204940),(589,3416427),(593,11585118278274758623261),(597,1071960626908471438),(603,73450730043779953600913542),(604,15772475614),(607,133605831188693),(608,1080963972637270070),(610,136901480038566),(618,16175128798),(619,14698602643),(621,16242098231),(630,8191327264457341853834),(633,122058408681611),(634,80273610948686),(636,963869287847886934),(638,80273610948704),(641,14899355783),(642,4612172457219889520669),(643,9187573055923462799573),(644,122060220252295),(645,16175194339),(647,98416425255046),(648,8966135548799832473746),(649,1139547611231781052),(651,1094498968963571890),(652,1094498968963571893),(653,73450582456316567458594962),(656,120406926213216),(657,309519165923789295375412863002),(660,15369437304),(686,98967590600782),(712,16644489312),(718,623992812530662258855233314955),(724,6715263404610951700495),(733,12550865077),(734,9335151511563211866284),(735,125358889951436),(737,1139536064883155144),(741,16644489303),(742,16644751542),(743,16644882614),(744,11142315338119512449038),(745,1094477525801844870),(747,1094495120404332698),(750,9187564047074940698790),(753,14899929242),(755,626471413208682846405227020459),(757,1761434),(758,3514721),(760,24181431311148993462222862),(762,1134987379708313724),(764,138550948855988),(765,16980345005),(766,9298276039463033012434),(767,1121530463204958380),(769,16644489294),(770,819735405792378934),(771,16979976365),(774,3416445),(775,136905573982392),(777,16913219677),(778,16711549097),(779,16980418748),(780,14899699859),(781,1139547611231617208),(782,102816686686381),(785,1139547611231699122),(788,3383631),(789,12987016787981905813536),(790,1139547611231748312),(791,9187528005075795230806),(796,16711983288),(798,12282355881),(801,6789199038732464955535),(807,15503966383),(808,999920078253867195),(809,819754100107386934),(811,139100771664026),(812,120409074057386),(813,9298276039463032750258),(814,119859250946183),(816,16711983320),(817,999917328870269063),(820,1482928),(822,139104060407995),(829,1121529913046130869),(830,8966117539351138853014),(831,309519165923789313519502458912),(832,8966135555399117086874),(833,136905573990569),(834,999919527894032538),(836,8634076146574324023500),(839,13356005721448725102666),(842,1099011914909311159),(846,8486502191785355919560),(849,16175161566),(855,1117012562744901725),(857,1058449279075877039),(861,122060287410311),(862,12617883793),(867,76171182144862937689759914),(869,309520072064724675183499501597),(874,16980582641),(876,1139547611231748280),(879,16174768301),(880,16712081577),(882,139100771729578),(885,8633913996085943459883),(887,100953939833753197487767566),(888,1035926881885814886),(894,136905506881717),(895,1139547611231649980),(897,16711647413),(898,2072757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2571213,get4 s2571213 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2571213 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xa742b582fd04e1 0x71c14886d90582 0x137426a857500d2 0x17340c680e90ab2) (w 0x3e60f4852f09b6 0x42c121804b0ad1 0x18a4025c13f04c2 0xeec25784a508a2)) (q (w 0x74263803d04de 0x3e427c814903da 0x3a426a85750ab2 0x7a40c6801b0002) (w 0x13429784db0b9a 0x12e01e804a81d3 0x3e60f581ed09f1 0x1bf403682e9087d))) (q (q (w 0x193c00d831f0012 0x12a004c0f90ade 0x400e84c704de 0x3e4004870309f2) (w 0x129422886290ab2 0x18bc0a483b9095e 0x7a4074834d06ba 0x14bc26d84070b9a)) (q (w 0x46c10e404b809a 0x8427c835b022e 0x6c1d684b90ade 0x4e41f0804d08fe) (w 0x12c2b981e90642 0x6e2e6852f09b6 0x6c1ae819b0521 0x12c2b98321075a)))) (q (q (q (w 0x14bc26d85cd03d2 0x6c0a986148037 0x240f440218b9a 0x13429784db0b9a) (w 0x7426340098042 0x400d804d02aa 0xd0c08f404b8012 0x20c1cf81db079a)) (q (w 0x15d41ca812503a6 0x7a42b784f90096 0x13429784db0b9a 0x24010801b02a6) (w 0x3e40e181fe8013 0x6c0a980210012 0x52a004c04d0b9a 0x54200cc14d0032))) (q (q (w 0x7ac0ed401b8872 0x9ac18c402182f6 0x13617c82de8097 0x20e06c83ed0b79) (w 0xeac00c842f0409 0x8fc019401982c2 0x5ec06c83a70a16 0x80408084268067)) (q (w 0x29402640e98406 0x3e61d78380809b 0x68208bc1af0245 0x68c0ac811103da) (w 0x38c1dd411b8872 0x47e200808c81c7 0x1942091c3a90bb9 0x6fc31c413f861a))))) (q (q (q (q (w 0x46e08d80148293 0x5360b683f7033d 0x10e40a6815d02f9 0x75c00a817502fe) (w 0x3e208dc11b0402 0x6dc08d40f9823a 0x45c073807c8237 0x14a408bc61d002a)) (q (w 0x6e408d84c50816 0x46c08b81a6829b 0x1a541fb816c822f 0x35c06d83310656) (w 0x46c08b861d0b36 0x1f206bc1b7029a 0x4b406181b7056e 0x6d407040c38c2e))) (q (q (w 0x1f2070c15d01ce 0x39e21c82f103f6 0xc2c0fb81f50111 0x7d407080e70436) (w 0x852044c0c303ee 0x812044c08901ae 0x222061c1b702b2 0x4dc0cc832901fe)) (q (w 0x6bc07982050402 0x35e061813b01b6 0x30c0dc814900f9 0x5431e808901ae) (w 0x156c13b84e080fb 0x15242be858b0b26 0xf7c1af40898c26 0x1e603e80788187)))) (q (q (q (w 0x51203ec0d9030d 0xc2c08140d78156 0x38618781bc81b7 0xfca073c3df07a5) (w 0xeac01940f3875a 0x3fe1d4837e8067 0x28a081c30f0c9d 0xc340c540a38226)) (q (w 0x45e18682f28227 0x32a08dc2fb04cd 0xea40fc40cb8156 0x32e02280ca825b) (w 0x4de0e281c1000d 0xafc05482250191 0xa1418582d3089a 0x5260fa8326828b))) (q (q (w 0x5360ac84ab0405 0x1d60f7861700e9 0x53e135838908d1 0x34a0b6c2ab07ad) (w 0x133a069c0f501f6 0x60c1ec40f585aa 0xa6c1fa40fb850e 0x5f614c852a82eb)) (q (w 0x4d637f81350731 0x5fe1b6833704c1 0xef41dc826b0211 0x61e03c80088213) (w 0x4e03b80130175 0x4e61f1867b0271 0x143c03280c907b1 0x7c12482b905de)))))) (q (q (q (q (q (w 0x7e18780db050a 0x7c0c5c2450b7d 0x7440b98517031e 0x165406d82ef013e) (w 0xe2a0c8c2850616 0x21c06385cf0932 0x1134342824900ce 0x5cc0e8809f0bae)) (q (w 0xf6c1e983d7031e 0xa140c882f50852 0x183422a85950616 0x6461c483b6810f) (w 0x1720ccc3df0d05 0xc3c25b419b8bae 0x5ec074419f800a 0x11ba0bdc1dd03be))) (q (q (w 0x70c2dd416b82d6 0x19840c981068343 0x41e37f861b0332 0xc3c14082cb0571) (w 0x3fe07f82d88327 0x66618582850cc5 0x41a0d1c5d30735 0x3b41c04107826a)) (q (w 0x22c042848281db 0x2a4057851a826b 0x1ec0a2c44d028a 0x100c04684090012) (w 0xff42cd819d0b9e 0x10242068008834f 0x2ea0d4c19d0b9e 0x6742048009061e)))) (q (q (q (w 0x674204800900f6 0x6b61c880088357 0x9ac0bf83870cd9 0x242b2805d0486) (w 0x115c201808d0812 0xff40d485ab034e 0x6742c881ab0076 0x11f402684e8835f)) (q (w 0x6bc2a9824b08da 0x1594121803b0b22 0xff40d485ab0356 0x6be0ce81a708ae) (w 0x4d42418181016d 0x6bc18e83fd061e 0x2340ce84090012 0xdac2f841b18806))) (q (q (w 0x4137815501c6 0xfc02281b389a2 0x1040d940458076 0xc7402281b101e2) (w 0x1594121803b035e 0x102400485cf0356 0x115c1fe81a90b56 0xda078c19d034e)) (q (w 0x102400480f10902 0x22078c19d0b9e 0x6742e784090902 0xc7407d8552835f) (w 0x11b424d868f027a 0xa1c15f821f04c6 0xfc00081350906 0xec18780430082))))) (q (q (q (q (w 0x2340d585650486 0x16ac20480090806 0x6240d384570352 0x6bc2d8819d01e2) (w 0x1abc16d40fb87fa 0x120c106805b0412 0x125c0c880470442 0x11f425280010892)) (q (w 0x55c0aa8493088e 0x304022846d0c52 0x9bc0bf847901c6 0x16c41c480fb09a2) (w 0x90c0788189035e 0x16ac0d5803b0aca 0xff40d384570352 0x100c0ce8409080e))) (q (q (w 0x12e40698238808b 0x126410e81070566 0xc4c18783c504b2 0x894151405b8752) (w 0xc3c0bc80f304e6 0x2416881ae8183 0x16a069c19d0812 0x49405e80a104e6)) (q (w 0x16e107805d061e 0x304316828d01fd 0x56c1b740bd86aa 0x40405e8345025a) (w 0xa341a983a90182 0x16c33083550c5a 0x6bc06985070cc2 0x2340ce84090012)))) (q (q (q (w 0xe74091405b8806 0xb441e540bd86de 0x6742e784090012 0x49c04384868183) (w 0xae40b6841e810f 0x34e187828107c2 0x14441ec8067033d 0x3c60b2841081c7)) (q (w 0x84c16482810d39 0x3c437840f3861e 0x23420386fd00c6 0x16c0ce85cf0806) (w 0x2402d85cf05a2 0xc4202dc19d0812 0x169c06d82f5010e 0xb0424c8029048a))) (q (q (w 0x101c2af826b0b2a 0x38c0c7805b0586 0x2340e685cf050a 0x67420480090806) (w 0x1214314825e8053 0x844316830880c7 0xa400f869d0466 0x73418780e3031e)) (q (w 0x102400482850b9e 0x1624201808d033a 0x242e780f3080e 0x100c046819d0812) (w 0x49c17d86ca803f 0x302014c1cd09ca 0xa7c1ed802904f2 0x7c02e81070b4e))))))) (q (q (q (q (q (q (w 0x100c04684090012 0x7e203819d0b9e 0x102400481c90c1d 0xb4400f819d0b9e) (w 0x67420480090b9e 0x21405680c8803f 0xa140a286850116 0x112014c32b061e)) (q (w 0x1024004808585a2 0x40c0044087833a 0x30600f819d0812 0x11c03b865d0169) (w 0x38e1878508816b 0xebc07686c70d65 0x145c04640ed823a 0x3ce0f7820281e3))) (q (q (w 0x1d401083e70bcd 0x3cc0b0815d02b2 0x65403a402183de 0x7bc101816102ba) (w 0x1d4088807c80eb 0x1f2010c0790042 0x7bc30b807901d2 0x1aec2e9407581b2)) (q (w 0x10cc1a083e505ae 0x4c415080af03b6 0x13cc0bd80e90392 0x185c2fd82010406) (w 0x5403a80d903de 0x860f781050042 0x10240a0810d0a55 0x183c00440758012)))) (q (q (q (w 0x30e061808c80fb 0x20a074c3e708c1 0x194c2d440838daa 0x14aa079c0790a5a) (w 0xa7403a84d90236 0x1d6204814105ca 0x3ee079803b0355 0xec06c81ab01e5)) (q (w 0x406168829081ff 0x183a082c3210271 0x1574083c1c307c6 0x180c20480090202) (w 0x3fc03c852d054e 0xa7420483ce8203 0x17b418881070012 0x1e41358109095a))) (q (q (w 0xd9408282c1069a 0x63437e823b01aa 0x14ec204807c820f 0x4040a98079020e) (w 0x3d203ec3e30386 0x3d603c816f06aa 0xd9403e810501d1 0x63437e823b01ea)) (q (w 0x1f606a8101007a 0x62426c85230a55 0x3a411680370886 0x12e40b781a5013e) (w 0x11418784c30172 0x1e403e85cd0b9e 0xde080803d0076 0x22203ec0790b21))))) (q (q (q (q (w 0x8040d281eb0a42 0x3a40e1830f0172 0x8ec06a8365020a 0x5c406f818d0dfa) (w 0xdc03e818d01ea 0xec03c813b01aa 0x3ec080803d01fe 0xdc08f81ac806f)) (q (w 0x23201bc03b00f2 0xf54046403d850a 0x37e1eb808c80fb 0x232074c5d30119) (w 0xf7c04640f587a2 0x3fe143808c81f7 0x232080c1830119 0xf2419241078bae))) (q (q (w 0x446340808c8213 0x23208fc5fd0119 0x43c0464123897e 0x496156808c821f) (w 0x232093c51b0119 0xf241b8412d8a32 0x4d6311808c8263 0x23209cc65b0119)) (q (w 0x144c046413d8716 0x54e117808c828b 0x2320abc44d0119 0xf24090415b8302) (w 0x17602e808c8243 0x23206dc0db0119 0x38404641658396 0x3de07b808c81c3)))) (q (q (q (w 0x23202fc05f0119 0x1bf404640e781ce 0xce019808c82db 0x232094c1290119) (w 0xf2414740ef81de 0x5e60cd808c82e3 0x2320a4c1490119 0x68c04640d381a6)) (q (w 0x5fe33e808c82f7 0x2320c0c1930119 0x66404640298052 0x236082808c8307) (w 0x3b2023c04701c5 0x31c06481610dca 0xebc05380ab06c6 0x4240bd40e3823a))) (q (q (w 0xcac1ce80cb0916 0x38c0f083af02a2 0xcbc09740cb823a 0x195c06580f901da) (w 0x32e023811d01c6 0x11c03c84030885 0xbec15740e38bd6 0x1b9403e85f507b6)) (q (w 0x9cc1148379018e 0x32424884f501c6 0x29c05580d708b2 0xc3c06585eb013e) (w 0xb440904047808e 0xbac115860480fb 0x35e20080088197 0x7d4329407d80fa)))))) (q (q (q (q (q (w 0x2041d182050402 0x3b61f584c281c7 0x2a071c4d901c6 0x57c0218669029a) (w 0x2e21c801508e2 0x104404983cb0b99 0x58c35e80590bf2 0x2fc26180e301b2)) (q (w 0x190c102404389b2 0x1b403080430746 0x181405b80bb0c32 0x14d4005850300e6) (w 0x136429980bf0986 0x194c200816c8087 0x14c00485cd0122 0xe41c880bb00ae))) (q (q (w 0x14d40058043007e 0x136429980bf0986 0x100404680748073 0x242e681e90886) (w 0x14428683910172 0x32c071865302be 0x8dc28640438a06 0x9fc08781bb014a)) (q (w 0x80c2e781210b9a 0xbf40218411040a 0x32c29880e30a82 0x136405f84c30a06) (w 0x28412c824f0a5a 0x2fc261800b0072 0x136429a82170a66 0x173c02781e88073)))) (q (q (q (w 0x14ac05282370972 0xe8c2868201091a 0x5bc0b1816902be 0x32c29884d901c6) (w 0xfc05940438a06 0xe442df80e1004e 0x4842e685cb091a 0x10c208846f0406)) (q (w 0x140c29980cb05fa 0x136407185410a6a 0x3b429a800b0072 0x5cc06f402789b2) (w 0x8ac26b84fc8073 0x7f201fc30f034a 0x38a007c00f017e 0x9f2021c0790806))) (q (q (w 0xfe429b40518846 0xc042df853502ca 0x14e29f853505fe 0x3c40ad806702ad) (w 0x1a1420a4057824e 0x15202cc30f007a 0x9b429d84c302ce 0xc5a02ac53504d6)) (q (w 0x14cc013805500c6 0x8d429680310056 0x4f40928605043e 0xbd4120815300b2) (w 0xbbc0838685043a 0x4b401e830f0222 0x63c02b80f10202 0xf409f402b8a6a))))) (q (q (q (q (w 0xaa02ac53500ae 0x4f40b286050162 0xf418786850932 0x14d402b80f10202) (w 0x14d405780568057 0xac029811e80b3 0x15402c803d0246 0x8940c5818e8057)) (q (w 0xf41878535057e 0x1fc09e80db0056 0x14c054860480a7 0xc3c06d82ef006a) (w 0xf6c01c4035807a 0x14ac0f3833f03a2 0x27c0578541004e 0x170c12a84d902f2))) (q (q (w 0x123c22282f5007a 0x14d401a85330096 0xb3c01382c10a5a 0x142c16240398a76) (w 0x181201cc0390056 0xdec0bc8065015a 0x5fc162833b031e 0xd401c813d024a)) (q (w 0x35a015c30f0056 0x5201ac079061e 0x25201cc61502ba 0xbd431540238046) (w 0x14e0e486388097 0x166c03c83fd0a69 0x7c0be405380a6 0x36029800c803f)))) (q (q (q (w 0xbc2003c053000d 0x14c129405580a6 0x17e029805e80b3 0x2f2031c053026d) (w 0x14c005406580a6 0x14e02980568017 0x15e03c805b0a65 0x19a410280fd00a9)) (q (w 0x24081831a80ab 0x16e03c85330812 0x162033c3090d11 0xb4407040598256) (w 0x7a039c0450806 0xc3c0d2401f833a 0x20e0fa808280eb 0x7a2046c0790445))) (q (q (w 0x34a048c43d00a6 0x3ac2c640938592 0x15e2a4858b00ae 0x1a050c10d0001) (w 0x8e03f80630046 0x18e024818300b9 0x18c05780dd00a5 0xe44016807900ba)) (q (w 0x18e134830f0bc6 0x1fe08a800f00b5 0x12400280710045 0x18c2fd814900fe) (w 0xe44016807b0302 0x105a002c30f0bc6 0x184006846f038a 0x160218004801b)))))))) (q (q (q (q (q (q (w 0x61420180f10165 0x144040800d0192 0x9c382800500ea 0xe44016807b00f2) (w 0x13a002c30f0bc6 0x101c022845f072a 0x1e400680c9019a 0xe4403a85e3005a)) (q (w 0x8e187807b0286 0xb40118073019d 0xc3c1c880750bc6 0x32406381388047) (w 0xe44042824c8087 0x3c27e4051861e 0xe44016800d019a 0xc3c03d80230bc6))) (q (q (w 0x3603c802700a2 0x384168817501bd 0x3406780ff00d6 0xb403c802700a2) (w 0xc3c00285e30722 0xb3c0098024800b 0x8040cb8099012a 0x1ec1c8830f0cd2)) (q (w 0x100c00281c101aa 0x932002c079004e 0xafa006c30f05a2 0x3e187835102e2) (w 0x14b2009c0d10085 0xb1c0274023810e 0xb40368490804b 0x1ec1e585e306ae)))) (q (q (q (w 0x8b4168830f0722 0x10e03c82a90282 0x13e0fb80c30405 0x172a028c17301dd) (w 0x186187818700f2 0x4a40cb829302ed 0x8040ac805f02da 0x2c0e48411016a)) (q (w 0xd418780610072 0x86402f400b802a 0xc3c005801b022a 0x14ea005c015006a) (w 0x14ac26c8539029e 0xc3400540158a5a 0x39c037808c8017 0x63c048401b826a))) (q (q (w 0x70c0a38200806b 0x1b841aa834700ca 0x6603c80188073 0x6433480590405) (w 0x58402a401982c2 0xccc07b861480ab 0x16600d808f028a 0x18600584b9003d)) (q (w 0x16419a804f0bfd 0x2c21d801b01f6 0x18420180450037 0x63c0148066809f) (w 0x1e40498053007a 0x10240c340298016 0x100c0228029007b 0x92014c061009e))))) (q (q (q (q (w 0x1e42a180230182 0x25a011c409030e 0x11ec220860d04ca 0x18ac2428489090e) (w 0x46a012c3ef04d6 0x160c27380c10142 0x8c01285510b66 0x1840218029008a)) (q (w 0xfc01e4023809e 0x402b84cb0112 0x8c02d855b0b26 0x7a011c061009e) (w 0x7e005802309aa 0x10f2011c3a90071 0x9603c800b0972 0x10ea014c02b03d1))) (q (q (w 0x2c03c85cf00b2 0x1e425c80288073 0x14425140298016 0x111426c80a503ce) (w 0xbdc315848f090e 0xe42a080290a62 0x14ac29d80250972 0x1e400f852d0a66)) (q (w 0x9600586a30016 0x113c2f6804b0bf5 0x40aa80370ba2 0x7dc30384c30406) (w 0x20c14884130102 0x14ac29d843d0242 0x1f4021852d0a66 0x1b54090402980f2)))) (q (q (q (w 0x1e400f80250052 0x9400a85328053 0x1e400f80290a82 0x10f401181208053) (w 0x9d2014c0790052 0x61c01585310232 0x14ac00d853f07f6 0x14cc29d80430a5a)) (q (w 0x542a0401b80f2 0x5603c85330036 0x1e436a84d50b9d 0xd200dc00b002a) (w 0x13b201ac00b09aa 0x4cc1e083390582 0x58402a814b0146 0x11ec1c38001090a))) (q (q (w 0x134282810b021a 0x17341d484d90236 0x14b4121852b0b9e 0x1e429985310086) (w 0x46c26c40378016 0x8c00c80010dd6 0xd429880370dc2 0xa400a801b0a82)) (q (w 0x14ac29680250086 0x10ea00ac079003e 0x2c05b40198016 0x7e00580b88037) (w 0x1352011c00b0c31 0x2c25c40258016 0xd600585028053 0x193a01bc00b0b39)))))) (q (q (q (q (q (w 0xec00f400b8016 0x4ec0244039813e 0x2e00580008077 0x1a2000c0470001) (w 0x542048005800a 0xf40138014807b 0xf6074801580f2 0x5201fc0af0029)) (q (w 0x29c00a40478156 0x12e0f780148093 0x52026c1ed0029 0x82c00a40238046) (w 0x14636f8014809f 0x52029c4430029 0x44c00a401d803a 0xce019801480ab))) (q (q (w 0x5202bc1170029 0x8400a40598262 0x16e0d080148043 0x52030c6590029) (w 0xbe41e140018002 0x1e400081e8802b 0x19fc29940018016 0x14ec29c85410a5a)) (q (w 0x18e06280588017 0x7c00d80170075 0xfc112800e802f 0x14e2007c08b0092) (w 0x14b426c8531002a 0x164017801e802b 0x126011807900c6 0xc00b8041003d)))) (q (q (q (w 0x14a001c0010092 0x5e00180790806 0xc03c800f0879 0xe03c80d7002e) (w 0x52007c2a500bd 0x18a423d86ef0072 0xa42608317090a 0xac29882f9004a)) (q (w 0x1e400184d90a66 0x16c00e800e802b 0x8042fd804e801f 0xc02a805d0096) (w 0x18200bc04b0042 0x8c00180c5007a 0x6e01f801b00ee 0xbd401b84090015))) (q (q (w 0x18402b801101ea 0x2400d802f0062 0x17ac00f81e3009a 0x5c03c803f00aa) (w 0x26c009400b8006 0xe442f5802d019a 0xd401180030002 0x1734001800e8023)) (q (w 0x5c00580790022 0x340228014801f 0x42f580470076 0x342e78391001e) (w 0x17ac1c880470076 0x3600780790002 0x130c079824301c9 0x16c208852d0a66))))) (q (q (w 0x10c2e682e50812 0x5c00586130002 0x1e40068009001e 0x2401481e88013) (w 0x9a004c079001a 0x1e400480050812 0x144103809c800b 0x1c01d4009800a)) (q (w 0xe4400c80470066 0x5ac00180010bd6 0x1e40f4400180a2 0x140048001004a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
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
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h76 h78 h79 h95 h96 h97 h103 h112 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u96 (R u79 (R u76 Z809 76) 79) 96)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2571213 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R u63 (R u59 Z3030 59) 63),(R (R u1 Z18 1) u2 2)⟩,⟨(R u76 Z548 76),Z2093,Z3739,(R u76 Z548 76)⟩,⟨(R u82 Z1007 82),Z2363,Z4006,(R u82 Z1007 82)⟩,⟨Z1277,(R Z2748 u125 125),Z4128,Z1277⟩⟩,⟨⟨(R u65 Z130 65),Z1770,(R (R Z3122 u123 123) u128 128),(R u65 Z130 65)⟩,⟨Z624,(R u98 Z2161 98),Z3809,Z624⟩,⟨Z1070,Z2525,Z4029,Z1070⟩,⟨Z1369,Z2802,Z4154,Z1369⟩⟩,⟨⟨(R u79 Z331 79),Z1852,Z3335,(R u79 Z331 79)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2223,Z3900,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2639,Z4049,(R (R Z1154 u31 31) u55 55)⟩,⟨(R u96 (R u76 Z1432 76) 96),(R Z2907 u128 128),(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z1982 u47 47) u55 55),Z3632,(R u65 Z437 65)⟩,⟨Z922,Z2303,(R (R Z3952 u78 78) u112 112),Z922⟩,⟨(R u96 Z1217 96),Z2691,(R Z4109 u103 103),(R u96 Z1217 96)⟩,⟨(R (R Z1499 u95 95) u125 125),Z2994,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u34 (R u1 Z1668 1) 34),(R u63 (R u59 Z3037 59) 63),(R u65 Z28 65)⟩,⟨(R u79 Z555 79),Z2109,Z3761,(R u79 Z555 79)⟩,⟨(R u82 Z1011 82),(R (R Z2381 u78 78) u112 112),Z4014,(R u82 Z1011 82)⟩,⟨Z1286,Z2755,(R Z4135 u112 112),Z1286⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1795 u97 97) u103 103),(R (R Z3200 u61 61) u64 64),(R u1 Z211 1)⟩,⟨(R u79 Z657 79),Z2197,Z3829,(R u79 Z657 79)⟩,⟨(R u82 Z1103 82),(R u34 (R u18 Z2557 18) 34),Z4033,(R u82 Z1103 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u127 Z2837 127),Z4159,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R Z349 u103 103),Z1898,Z3495,(R Z349 u103 103)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2252,Z3908,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1165,(R Z2645 u123 123),(R Z4056 u112 112),Z1165⟩,⟨(R u96 (R u76 Z1439 76) 96),Z2912,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩⟩,⟨⟨(R u65 Z447 65),Z2016,Z3651,(R u65 Z447 65)⟩,⟨Z950,Z2315,(R Z3959 u78 78),Z950⟩,⟨(R u96 Z1225 96),Z2699,Z4114,(R u96 Z1225 96)⟩,⟨(R Z1526 u32 32),Z3001,(R Z1526 u32 32),(R Z1526 u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u98 Z1735 98),(R u59 Z3079 59),(R u1 Z101 1)⟩,⟨(R u76 Z600 76),Z2117,Z3765,(R u76 Z600 76)⟩,⟨Z1051,(R (R Z2456 u47 47) u64 64),Z4020,Z1051⟩,⟨(R u82 Z1323 82),Z2782,(R Z4139 u112 112),(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1827 98),(R (R Z3224 u125 125) u128 128),(R u65 Z233 65)⟩,⟨Z664,Z2207,Z3866,Z664⟩,⟨(R u82 Z1115 82),(R u98 (R u82 Z2587 82) 98),Z4040,(R u82 Z1115 82)⟩,⟨(R u76 Z1423 76),(R u127 Z2850 127),Z4163,(R u76 Z1423 76)⟩⟩,⟨⟨Z389,(R u98 Z1936 98),Z3543,Z389⟩,⟨(R u82 Z903 82),(R u76 Z2259 76),Z3916,(R u82 Z903 82)⟩,⟨(R Z1181 u95 95),Z2664,Z4061,(R Z1181 u95 95)⟩,⟨(R (R Z1470 u31 31) u61 61),Z2958,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R (R Z510 u66 66) u78 78),Z2031,Z3686,(R (R Z510 u66 66) u78 78)⟩,⟨Z962,(R Z2326 u125 125),Z3984,Z962⟩,⟨Z1231,(R (R Z2724 u55 55) u61 61),Z4118,Z1231⟩,⟨Z1533,Z3015,Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1740 98),Z3117,(R u65 Z126 65)⟩,⟨(R (R u76 Z614 76) u80 80),(R u98 Z2154 98),Z3801,(R (R u76 Z614 76) u80 80)⟩,⟨Z1059,(R (R Z2460 u47 47) u64 64),(R Z4025 u112 112),Z1059⟩,⟨(R u82 Z1332 82),Z2789,Z4148,(R u82 Z1332 82)⟩⟩,⟨⟨Z277,(R u98 Z1837 98),(R u127 Z3260 127),Z277⟩,⟨(R (R (R u79 Z774 79) u80 80) u95 95),(R Z2219 u123 123),Z3875,(R (R (R u79 Z774 79) u80 80) u95 95)⟩,⟨Z1126,Z2630,Z4045,Z1126⟩,⟨(R u96 Z1427 96),(R (R Z2881 u55 55) u64 64),(R u96 Z1427 96),(R u96 Z1427 96)⟩⟩,⟨⟨(R Z405 u80 80),(R u98 Z1943 98),Z3595,(R Z405 u80 80)⟩,⟨(R u82 Z910 82),Z2276,(R Z3944 u78 78),(R u82 Z910 82)⟩,⟨(R u96 Z1210 96),Z2680,(R Z4103 u103 103),(R u96 Z1210 96)⟩,⟨Z1479,(R (R Z2964 u123 123) u125 125),Z1479,Z1479⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z2064,Z3706,(R u79 (R u76 Z544 76) 79)⟩,⟨Z967,Z2333,Z3996,Z967⟩,⟨Z1265,Z2730,Z4122,Z1265⟩,⟨(R Z1551 u78 78),(R u63 (R u59 Z3023 59) 63),(R Z1551 u78 78),(R Z1551 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R u63 (R u59 Z3031 59) 63),(R u65 Z24 65)⟩,⟨(R u79 Z550 79),Z2096,Z3756,(R u79 Z550 79)⟩,⟨(R u82 Z1008 82),(R (R Z2377 u78 78) u112 112),Z4008,(R u82 Z1008 82)⟩,⟨Z1280,(R Z2751 u125 125),Z4129,Z1280⟩⟩,⟨⟨(R u76 Z175 76),Z1780,Z3177,(R u76 Z175 76)⟩,⟨Z626,Z2170,Z3823,Z626⟩,⟨Z1072,(R Z2537 u97 97),Z4030,Z1072⟩,⟨Z1370,Z2804,Z4155,Z1370⟩⟩,⟨⟨(R u79 Z334 79),Z1866,Z3337,(R u79 Z334 79)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2229,Z3901,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2641 u123 123),(R Z4053 u103 103),(R (R Z1155 u31 31) u55 55)⟩,⟨(R u96 Z1433 96),(R Z2909 u128 128),(R u96 Z1433 96),(R u96 Z1433 96)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1984 u47 47) u55 55),Z3633,(R u65 Z440 65)⟩,⟨Z934,Z2307,(R Z3954 u78 78),Z934⟩,⟨(R u96 Z1222 96),Z2693,(R Z4110 u103 103),(R u96 Z1222 96)⟩,⟨Z1500,Z2995,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u34 (R u1 Z1669 1) 34),Z3071,(R u65 Z29 65)⟩,⟨(R u79 Z556 79),(R Z2112 u97 97),Z3762,(R u79 Z556 79)⟩,⟨Z1023,(R u127 Z2420 127),Z4016,Z1023⟩,⟨(R u82 Z1316 82),Z2756,(R Z4136 u112 112),(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1799,(R (R Z3201 u61 61) u64 64),(R u65 Z227 65)⟩,⟨(R u79 Z658 79),Z2198,Z3830,(R u79 Z658 79)⟩,⟨(R u82 Z1107 82),(R u98 (R u82 Z2577 82) 98),Z4034,(R u82 Z1107 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u127 Z2841 127),Z4160,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z361,(R (R Z1900 u97 97) u103 103),Z3536,Z361⟩,⟨(R u18 (R Z900 u2 2) 18),(R u76 Z2253 76),(R Z3909 u112 112),(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1177 u95 95),(R Z2646 u123 123),Z4058,(R Z1177 u95 95)⟩,⟨(R u76 Z1440 76),Z2946,(R u76 Z1440 76),(R u76 Z1440 76)⟩⟩,⟨⟨(R u65 Z449 65),Z2019,Z3680,(R u65 Z449 65)⟩,⟨Z952,Z2320,(R Z3960 u78 78),Z952⟩,⟨(R u96 Z1226 96),Z2707,(R Z4115 u112 112),(R u96 Z1226 96)⟩,⟨(R u96 Z1527 96),Z3003,(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u98 Z1736 98),Z3111,(R u65 Z115 65)⟩,⟨(R u76 Z611 76),(R u98 Z2145 98),Z3773,(R u76 Z611 76)⟩,⟨Z1052,(R Z2457 u47 47),(R Z4022 u103 103),Z1052⟩,⟨(R u82 Z1325 82),Z2783,(R Z4140 u112 112),(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1828 98),(R (R Z3225 u125 125) u128 128),(R u65 Z237 65)⟩,⟨(R Z669 u78 78),Z2209,Z3868,(R Z669 u78 78)⟩,⟨(R u82 Z1119 82),Z2594,(R Z4041 u112 112),(R u82 Z1119 82)⟩,⟨Z1424,(R Z2855 u103 103),Z4164,Z1424⟩⟩,⟨⟨(R Z401 u80 80),(R u98 Z1937 98),Z3589,(R Z401 u80 80)⟩,⟨(R u82 Z906 82),(R u76 Z2265 76),Z3917,(R u82 Z906 82)⟩,⟨Z1182,Z2671,Z4063,Z1182⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z2959 u123 123) u125 125),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z2053,Z3697,(R u79 (R u76 Z539 76) 79)⟩,⟨Z963,(R Z2328 u125 125),Z3986,Z963⟩,⟨Z1235,(R (R Z2726 u55 55) u61 61),Z4119,Z1235⟩,⟨Z1535,Z3016,Z1535,Z1535⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1742 98),(R (R Z3118 u123 123) u128 128),(R u65 Z127 65)⟩,⟨(R (R u76 Z616 76) u80 80),(R u98 Z2157 98),Z3803,(R (R u76 Z616 76) u80 80)⟩,⟨Z1063,(R Z2461 u64 64),Z4026,Z1063⟩,⟨(R u82 Z1334 82),Z2793,Z4150,(R u82 Z1334 82)⟩⟩,⟨⟨Z300,(R u98 Z1839 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z300⟩,⟨(R (R (R u79 Z775 79) u80 80) u95 95),(R Z2220 u123 123),Z3878,(R (R (R u79 Z775 79) u80 80) u95 95)⟩,⟨Z1129,Z2632,Z4046,Z1129⟩,⟨(R u76 Z1428 76),(R (R Z2883 u55 55) u64 64),(R u76 Z1428 76),(R u76 Z1428 76)⟩⟩,⟨⟨Z406,(R u98 Z1948 98),Z3596,Z406⟩,⟨(R u82 Z914 82),(R (R Z2297 u47 47) u61 61),(R Z3945 u78 78),(R u82 Z914 82)⟩,⟨Z1212,Z2681,(R (R Z4105 u103 103) u112 112),Z1212⟩,⟨(R (R Z1495 u95 95) u125 125),Z2965,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z2076,Z3733,(R u79 (R u76 Z545 76) 79)⟩,⟨(R u82 Z997 82),Z2339,Z3998,(R u82 Z997 82)⟩,⟨Z1268,Z2738,Z4123,Z1268⟩,⟨(R u96 Z1643 96),(R u63 (R u59 Z3024 59) 63),(R u96 Z1643 96),(R u96 Z1643 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R u63 (R u59 Z3035 59) 63),(R u65 Z25 65)⟩,⟨(R u79 Z551 79),Z2102,Z3758,(R u79 Z551 79)⟩,⟨(R u82 Z1009 82),(R (R Z2378 u78 78) u112 112),Z4010,(R u82 Z1009 82)⟩,⟨Z1282,(R Z2752 u125 125),Z4131,Z1282⟩⟩,⟨⟨(R Z190 u66 66),Z1792,(R (R Z3198 u61 61) u64 64),(R Z190 u66 66)⟩,⟨Z628,(R u59 Z2178 59),Z3826,Z628⟩,⟨Z1074,(R Z2538 u97 97),Z4031,Z1074⟩,⟨(R Z1388 u95 95),Z2805,Z4156,(R Z1388 u95 95)⟩⟩,⟨⟨(R u79 Z340 79),Z1886,Z3339,(R u79 Z340 79)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2235,Z3902,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1156,(R Z2642 u123 123),Z4054,Z1156⟩,⟨(R u96 (R u76 Z1437 76) 96),(R Z2910 u128 128),(R u96 (R u76 Z1437 76) 96),(R u96 (R u76 Z1437 76) 96)⟩⟩,⟨⟨(R u65 Z443 65),Z2011,Z3637,(R u65 Z443 65)⟩,⟨Z935,Z2309,(R Z3955 u78 78),Z935⟩,⟨(R u96 Z1223 96),Z2696,(R Z4112 u103 103),(R u96 Z1223 96)⟩,⟨Z1506,Z2997,Z1506,Z1506⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u34 Z1720 34),(R u59 Z3073 59),(R u65 Z31 65)⟩,⟨(R u79 Z557 79),(R Z2114 u97 97),Z3763,(R u79 Z557 79)⟩,⟨Z1038,(R u127 (R u79 Z2424 79) 127),Z4017,Z1038⟩,⟨(R u82 Z1319 82),Z2761,(R Z4137 u112 112),(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u34 Z1801 34),Z3221,(R u65 Z231 65)⟩,⟨(R u79 Z659 79),Z2200,Z3831,(R u79 Z659 79)⟩,⟨(R u82 Z1109 82),(R u98 (R u82 Z2583 82) 98),(R Z4038 u103 103),(R u82 Z1109 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u127 Z2843 127),Z4161,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z362,(R (R Z1901 u97 97) u103 103),Z3540,Z362⟩,⟨(R u82 Z901 82),Z2257,Z3911,(R u82 Z901 82)⟩,⟨(R Z1179 u95 95),Z2647,Z4059,(R Z1179 u95 95)⟩,⟨Z1447,Z2947,Z1447,Z1447⟩⟩,⟨⟨(R u65 Z450 65),Z2020,Z3682,(R u65 Z450 65)⟩,⟨Z953,(R Z2323 u125 125),Z3981,Z953⟩,⟨Z1227,(R (R Z2721 u55 55) u61 61),Z4116,Z1227⟩,⟨(R u96 Z1528 96),Z3004,(R u96 Z1528 96),(R u96 Z1528 96)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 Z1737 98),Z3112,(R u65 Z117 65)⟩,⟨(R (R u76 Z612 76) u80 80),(R u98 Z2148 98),Z3774,(R (R u76 Z612 76) u80 80)⟩,⟨Z1057,(R (R Z2458 u47 47) u64 64),Z4023,Z1057⟩,⟨(R u82 Z1329 82),Z2787,Z4142,(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1829 98),(R (R Z3226 u125 125) u128 128),(R u65 Z238 65)⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z2211,Z3873,(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R u82 Z1120 82),Z2621,Z4043,(R u82 Z1120 82)⟩,⟨(R u96 Z1425 96),Z2859,Z4165,(R u96 Z1425 96)⟩⟩,⟨⟨Z402,(R u98 Z1938 98),Z3591,Z402⟩,⟨(R u82 Z907 82),(R u76 Z2269 76),(R Z3942 u78 78),(R u82 Z907 82)⟩,⟨Z1192,Z2678,Z4064,Z1192⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z2960 u123 123) u125 125),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨(R u76 Z541 76),Z2056,Z3703,(R u76 Z541 76)⟩,⟨Z964,Z2329,(R Z3994 u103 103),Z964⟩,⟨Z1262,Z2727,Z4120,Z1262⟩,⟨(R u96 Z1539 96),Z3017,(R u96 Z1539 96),(R u96 Z1539 96)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z3119 u123 123) u128 128),(R u65 Z128 65)⟩,⟨(R (R u76 Z617 76) u80 80),(R u98 Z2158 98),Z3806,(R (R u76 Z617 76) u80 80)⟩,⟨Z1064,Z2488,Z4027,Z1064⟩,⟨Z1341,Z2794,Z4152,Z1341⟩⟩,⟨⟨Z310,(R u98 Z1840 98),Z3325,Z310⟩,⟨(R (R u79 Z776 79) u95 95),(R Z2221 u123 123),Z3881,(R (R u79 Z776 79) u95 95)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2633,Z4047,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1429,(R (R Z2884 u55 55) u64 64),Z1429,Z1429⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1949 98),Z3602,(R u1 Z424 1)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2299 u47 47) u61 61),(R Z3950 u78 78),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u96 Z1213 96),Z2682,(R Z4107 u103 103),(R u96 Z1213 96)⟩,⟨(R (R Z1496 u95 95) u125 125),Z2966,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u76 Z546 76),Z2083,Z3735,(R u76 Z546 76)⟩,⟨(R u82 Z998 82),Z2345,(R Z4000 u112 112),(R u82 Z998 82)⟩,⟨Z1273,Z2739,(R Z4124 u112 112),Z1273⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u63 (R u59 Z3025 59) 63),(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u34 (R u1 Z1663 1) 34),(R u63 (R u59 Z3036 59) 63),(R u65 Z26 65)⟩,⟨Z554,Z2106,Z3759,Z554⟩,⟨(R u82 Z1010 82),(R (R Z2379 u78 78) u112 112),Z4012,(R u82 Z1010 82)⟩,⟨Z1285,Z2753,Z4132,Z1285⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1794 u97 97) u103 103),(R (R Z3199 u61 61) u64 64),(R u1 Z205 1)⟩,⟨(R u79 Z656 79),(R u59 Z2184 59),Z3827,(R u79 Z656 79)⟩,⟨Z1076,(R u34 (R u18 Z2551 18) 34),Z4032,Z1076⟩,⟨(R (R Z1389 u95 95) u123 123),(R u127 Z2834 127),Z4157,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u79 Z343 79),Z1888,Z3493,(R u79 Z343 79)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2240,Z3907,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1161,(R Z2644 u123 123),Z4055,Z1161⟩,⟨(R u96 Z1438 96),(R Z2911 u128 128),(R u96 Z1438 96),(R u96 Z1438 96)⟩⟩,⟨⟨(R u65 Z446 65),Z2013,Z3644,(R u65 Z446 65)⟩,⟨Z948,Z2313,(R Z3957 u78 78),Z948⟩,⟨Z1224,Z2697,(R Z4113 u103 103),Z1224⟩,⟨Z1510,Z2998,Z1510,Z1510⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u34 (R Z1729 u2 2) 34),(R u59 Z3074 59),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z558,(R Z2115 u97 97),Z3764,Z558⟩,⟨Z1043,(R u127 (R u79 Z2427 79) 127),Z4018,Z1043⟩,⟨(R u82 Z1322 82),Z2781,(R Z4138 u112 112),(R u82 Z1322 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1826 98),Z3223,(R u65 Z232 65)⟩,⟨(R u79 Z660 79),Z2201,Z3832,(R u79 Z660 79)⟩,⟨(R u82 Z1113 82),(R u98 (R u82 Z2586 82) 98),Z4039,(R u82 Z1113 82)⟩,⟨(R u96 Z1421 96),(R u127 Z2847 127),Z4162,(R u96 Z1421 96)⟩⟩,⟨⟨Z385,(R u98 Z1932 98),Z3542,Z385⟩,⟨(R u82 Z902 82),(R u76 Z2258 76),Z3912,(R u82 Z902 82)⟩,⟨(R Z1180 u95 95),Z2652,Z4060,(R Z1180 u95 95)⟩,⟨(R (R Z1469 u31 31) u61 61),Z2948,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z452 65),Z2021,Z3684,(R u65 Z452 65)⟩,⟨Z961,(R Z2325 u125 125),Z3982,Z961⟩,⟨(R u96 Z1228 96),(R (R Z2722 u55 55) u61 61),Z4117,(R u96 Z1228 96)⟩,⟨(R u96 Z1530 96),Z3013,(R u96 Z1530 96),(R u96 Z1530 96)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1739 98),Z3113,(R u65 Z125 65)⟩,⟨(R (R u76 Z613 76) u80 80),(R u98 Z2151 98),Z3793,(R (R u76 Z613 76) u80 80)⟩,⟨Z1058,(R (R Z2459 u47 47) u64 64),Z4024,Z1058⟩,⟨(R u82 Z1331 82),Z2788,Z4144,(R u82 Z1331 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1836 98),(R (R Z3227 u125 125) u128 128),(R u65 Z239 65)⟩,⟨(R (R (R u79 Z773 79) u80 80) u95 95),(R Z2217 u123 123),Z3874,(R (R (R u79 Z773 79) u80 80) u95 95)⟩,⟨(R u82 Z1121 82),Z2623,Z4044,(R u82 Z1121 82)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R (R Z2880 u55 55) u64 64),Z4167,(R u96 (R u76 Z1426 76) 96)⟩⟩,⟨⟨(R Z403 u80 80),(R u98 Z1942 98),Z3594,(R Z403 u80 80)⟩,⟨(R u82 Z909 82),(R Z2270 u112 112),(R Z3943 u78 78),(R u82 Z909 82)⟩,⟨Z1201,Z2679,Z4081,Z1201⟩,⟨Z1478,(R (R Z2961 u123 123) u125 125),Z1478,Z1478⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z2059 u103 103) u112 112),Z3704,(R u79 (R u76 Z543 76) 79)⟩,⟨Z966,Z2332,Z3995,Z966⟩,⟨Z1264,Z2729,Z4121,Z1264⟩,⟨(R u96 Z1541 96),(R u63 (R u59 Z3019 59) 63),(R u96 Z1541 96),(R u96 Z1541 96)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1746,(R (R Z3120 u123 123) u128 128),(R u65 Z129 65)⟩,⟨Z618,(R u98 Z2160 98),Z3808,Z618⟩,⟨Z1069,Z2512,Z4028,Z1069⟩,⟨(R u59 Z1356 59),Z2795,Z4153,(R u59 Z1356 59)⟩⟩,⟨⟨(R u79 Z328 79),(R u98 Z1841 98),Z3327,(R u79 Z328 79)⟩,⟨Z792,(R Z2222 u123 123),Z3899,Z792⟩,⟨(R (R Z1153 u31 31) u55 55),Z2636,Z4048,(R (R Z1153 u31 31) u55 55)⟩,⟨(R u76 Z1430 76),(R Z2906 u128 128),(R u76 Z1430 76),(R u76 Z1430 76)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z1979 u47 47) u55 55),Z3613,(R u65 Z434 65)⟩,⟨Z917,(R (R Z2300 u47 47) u61 61),(R Z3951 u78 78),Z917⟩,⟨(R u96 Z1216 96),Z2690,(R Z4108 u103 103),(R u96 Z1216 96)⟩,⟨(R (R Z1497 u95 95) u125 125),Z2992,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u76 Z547 76),Z2088,Z3738,(R u76 Z547 76)⟩,⟨(R u82 Z1000 82),Z2361,Z4004,(R u82 Z1000 82)⟩,⟨Z1274,(R Z2747 u125 125),Z4127,Z1274⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u63 (R u59 Z3029 59) 63),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
