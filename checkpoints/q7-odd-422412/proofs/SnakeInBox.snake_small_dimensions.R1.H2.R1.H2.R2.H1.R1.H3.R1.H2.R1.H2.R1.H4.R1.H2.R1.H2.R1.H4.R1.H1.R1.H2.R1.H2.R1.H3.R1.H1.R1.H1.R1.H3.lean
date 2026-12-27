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
private def s2571206 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 581699) (lf 1693419988130267192) (lf 9518817198302440800262)) (node (lf 14429642899) (lf 133605092925651) (lf 3490145) (lf 14429642899)) (node (lf 15637881001) (lf 139103053766869) (lf 12483584058) (lf 15637881001)) (node (lf 8929061900174174208146) (lf 139104396091565) (lf 16107044942) (lf 8929061900174174208146))) (node (node (lf 13356032135) (lf 127008023060679) (lf 139104597409980) (lf 13356032135)) (node (lf 14698111115) (lf 14832803989) (lf 3252619) (lf 14698111115)) (node (lf 3020251149) (lf 1089999767986790562) (lf 11677581358) (lf 3020251149)) (node (lf 828762948696850582) (lf 132507057660081) (lf 136354072559706) (lf 828762948696850582))) (node (node (lf 43431850270731) (lf 99740291179273090748661770) (lf 3522871) (lf 43431850270731)) (node (lf 1466531) (lf 66526963769431) (lf 9663905808) (lf 1466531)) (node (lf 96768768688270) (lf 1108012517094375590) (lf 119858981978166) (lf 96768768688270)) (node (lf 1515689) (lf 1108019665061036242) (lf 128658296356966) (lf 1515689))) (node (node (lf 10403111059) (lf 5436465223) (lf 3342667) (lf 10403111059)) (node (lf 127004935774343) (lf 121510733373595) (lf 12214255644) (lf 127004935774343)) (node (lf 16174686377) (lf 7315742763) (lf 138550948364346) (lf 16174686377)) (node (lf 68723570860077) (lf 9298276040563618513076) (lf 68723570860077) (lf 68723570860077)))) (node (node (node (lf 1204363) (lf 630857) (lf 1121531563521933528) (lf 1204363)) (node (lf 118209782145159) (lf 133605092909203) (lf 3342691) (lf 118209782145159)) (node (lf 96218878664843) (lf 1827035) (lf 14631067738) (lf 96218878664843)) (node (lf 12685058227) (lf 925803) (lf 119861129461846) (lf 12685058227))) (node (node (lf 2885787659) (lf 1646665) (lf 2023647) (lf 2885787659)) (node (lf 981886983751221386) (lf 1540279456911474710) (lf 3449251) (lf 981886983751221386)) (node (lf 12684992683) (lf 958565) (lf 11677769774) (lf 12684992683)) (node (lf 1107986125593821334) (lf 132506990543024) (lf 15704342624) (lf 1107986125593821334))) (node (node (lf 11745239183) (lf 119860459298954) (lf 3506491) (lf 11745239183)) (node (lf 1417379) (lf 14564384969) (lf 102264245534736) (lf 1417379)) (node (lf 11879702701) (lf 136905372803303) (lf 128655075131446) (lf 11879702701)) (node (lf 1531963) (lf 1108019114164240562) (lf 131957099724906) (lf 1531963))) (node (node (lf 14161240211) (lf 53331750412361) (lf 3424599) (lf 14161240211)) (node (lf 127005875298439) (lf 999920078253867162) (lf 14362001436) (lf 127005875298439)) (node (lf 1466419) (lf 129758144512170) (lf 786499) (lf 1466419)) (node (lf 16980091067) (lf 16712130803) (lf 16980091067) (lf 16980091067)))) (node (node (node (lf 4764917767) (lf 1876169) (lf 2072701) (lf 4764917767)) (node (lf 118757323341960) (lf 1744981) (lf 3244397) (lf 118757323341960)) (node (lf 129204227498123) (lf 1585320401323032608) (lf 15704809578) (lf 129204227498123)) (node (lf 12685058197) (lf 876647) (lf 128657222615126) (lf 12685058197))) (node (node (lf 11476787339) (lf 15638012103) (lf 3514795) (lf 11476787339)) (node (lf 14899429526) (lf 119311441748119) (lf 3187075) (lf 14899429526)) (node (lf 12684992653) (lf 2007269) (lf 131953073193006) (lf 12684992653)) (node (lf 12416639145) (lf 1666395641519816754) (lf 16912449632) (lf 12416639145))) (node (node (lf 82209907429036952849072140) (lf 14027432139) (lf 3178821) (lf 82209907429036952849072140)) (node (lf 1482925) (lf 51133398278171) (lf 126453501706256) (lf 1482925)) (node (lf 132503030849705) (lf 136904835915945) (lf 12482797626) (lf 132503030849705)) (node (lf 1414162721943142426) (lf 136905641320661) (lf 133057014022256) (lf 1414162721943142426))) (node (node (lf 1237139) (lf 132505178546321) (lf 3440987) (lf 1237139)) (node (lf 7046897705) (lf 68725987057755) (lf 15435874332) (lf 7046897705)) (node (lf 133602945179827) (lf 68727060930667) (lf 16643981379) (lf 133602945179827)) (node (lf 16980091053) (lf 16577880279) (lf 16980091053) (lf 16980091053)))) (node (node (node (lf 11208351879) (lf 125358554317000) (lf 1711436585126035516) (lf 11208351879)) (node (lf 50031738724379) (lf 14295916693) (lf 3359091) (lf 50031738724379)) (node (lf 129205167022219) (lf 106993846205060452603936802) (lf 16912769148) (lf 129205167022219)) (node (lf 1396146674501828646) (lf 843823) (lf 138552827412566) (lf 1396146674501828646))) (node (node (lf 13624500363) (lf 14564270217) (lf 3522845) (lf 13624500363)) (node (lf 352291) (lf 9076798002144061571222) (lf 3416479) (lf 352291)) (node (lf 97318524510375) (lf 1108013067185963206) (lf 102266795671606) (lf 97318524510375)) (node (lf 136901614297257) (lf 134706483716307) (lf 16242221170) (lf 136901614297257))) (node (node (lf 936845489248239752) (lf 14832771277) (lf 3342661) (lf 936845489248239752)) (node (lf 1368103) (lf 1558295504352788506) (lf 136349106503696) (lf 1368103)) (node (lf 11879686289) (lf 8855486620552901755048) (lf 12483035194) (lf 11879686289)) (node (lf 103366643826842) (lf 134706483601589) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 1761431) (lf 63228026216531) (lf 3318163) (lf 1761431)) (node (lf 12416589993) (lf 68725987057741) (lf 16912449564) (lf 12416589993)) (node (lf 133602945163411) (lf 132507057873069) (lf 786510) (lf 133602945163411)) (node (lf 12617973936) (lf 16577650871) (lf 12617973936) (lf 12617973936))))) (node (node (node (node (lf 1138823) (lf 614467) (lf 1693419988130136120) (lf 1138823)) (node (lf 12282159239) (lf 118211795902611) (lf 3514795) (lf 12282159239)) (node (lf 1400875) (lf 139103053766861) (lf 639011) (lf 1400875)) (node (lf 1482805) (lf 8855504637150434525356) (lf 16241279054) (lf 1482805))) (node (node (lf 1122313) (lf 127008023044231) (lf 139104597278908) (lf 1122313)) (node (lf 14698373275) (lf 16443416725) (lf 3375481) (lf 14698373275)) (node (lf 7315234859) (lf 827491) (lf 117659421818926) (lf 7315234859)) (node (lf 1107986675685277862) (lf 132506789224625) (lf 138553095848026) (lf 1107986675685277862))) (node (node (lf 43431850270727) (lf 129207314784459) (lf 3359035) (lf 43431850270727)) (node (lf 1859747) (lf 66526963769429) (lf 10939924496) (lf 1859747)) (node (lf 96768768655502) (lf 1908841) (lf 12214599734) (lf 96768768655502)) (node (lf 16711622825) (lf 1108019665061036210) (lf 131956831289446) (lf 16711622825))) (node (node (lf 12013723795) (lf 5302214727) (lf 3162451) (lf 12013723795)) (node (lf 100617059360903) (lf 122610245066955) (lf 12482723868) (lf 100617059360903)) (node (lf 132503030800529) (lf 7181459499) (lf 639043) (lf 132503030800529)) (node (lf 68723570860061) (lf 9150688575524852891828) (lf 68723570860061) (lf 68723570860061)))) (node (node (node (lf 1335435) (lf 11953940565911115726914) (lf 1121531563521933496) (lf 1335435)) (node (lf 12416376969) (lf 981902380739747986) (lf 3211625) (lf 12416376969)) (node (lf 129204361732267) (lf 1827031) (lf 1335392) (lf 129204361732267)) (node (lf 16443154611) (lf 925799) (lf 14362083414) (lf 16443154611))) (node (node (lf 5033385995) (lf 99135754527527676485877768) (lf 2015454) (lf 5033385995)) (node (lf 33537319477275) (lf 1540279456911376406) (lf 3473785) (lf 33537319477275)) (node (lf 15906218155) (lf 1876195) (lf 15369355310) (lf 15906218155)) (node (lf 1515577) (lf 132506722107568) (lf 16107044960) (lf 1515577))) (node (node (lf 11745222795) (lf 128656552321162) (lf 3522875) (lf 11745222795)) (node (lf 1417385) (lf 16711885015) (lf 9664315408) (lf 1417385)) (node (lf 132503030849709) (lf 132506789404873) (lf 131953610063926) (lf 132503030849709)) (node (lf 1414163272303001642) (lf 2007157) (lf 133056611369066) (lf 1414163272303001642))) (node (node (lf 14161436819) (lf 62128917192783) (lf 3490135) (lf 14161436819)) (node (lf 6715398561535624495238) (lf 999920078253801626) (lf 14630469660) (lf 6715398561535624495238)) (node (lf 63225878470707) (lf 129758144315562) (lf 15435874371) (lf 63225878470707)) (node (lf 139100906021045) (lf 16712130791) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 9597689991) (lf 1745101) (lf 1711436585663037532) (lf 9597689991)) (node (lf 118759605059732) (lf 14564368595) (lf 3309933) (lf 118759605059732)) (node (lf 102816082649227) (lf 1585320401054597152) (lf 16107462768) (lf 102816082649227)) (node (lf 16443220149) (lf 876623) (lf 131955757547606) (lf 16443220149))) (node (node (lf 13624270987) (lf 14564335817) (lf 3547567) (lf 13624270987)) (node (lf 14899429518) (lf 122610110881991) (lf 3219847) (lf 14899429518)) (node (lf 15906349229) (lf 1892455) (lf 133052584837166) (lf 15906349229)) (node (lf 1515703) (lf 1666395641519685682) (lf 15436914790) (lf 1515703))) (node (node (lf 97316511015049) (lf 14832738507) (lf 3195205) (lf 97316511015049)) (node (lf 1876141) (lf 1558296054712647754) (lf 128652524994576) (lf 1876141)) (node (lf 11879702673) (lf 136905372803273) (lf 12482887738) (lf 11879702673)) (node (lf 103916399648939) (lf 136905641320629) (lf 136355548954736) (lf 103916399648939))) (node (node (lf 14429642899) (lf 114912656949392) (lf 3490139) (lf 14429642899)) (node (lf 11879653543) (lf 53332555816989) (lf 15704342556) (lf 11879653543)) (node (lf 133603213615283) (lf 110016382146554406048989228) (lf 16912449603) (lf 133603213615283)) (node (lf 1135011022429913260) (lf 16577880247) (lf 1135011022429913260) (lf 1135011022429913260)))) (node (node (node (lf 13355835527) (lf 47834058006599) (lf 139104664527037) (lf 13355835527)) (node (lf 12550627475) (lf 16443449557) (lf 3391859) (lf 12550627475)) (node (lf 6862972516324592599178) (lf 133606435250403) (lf 100067235512366) (lf 6862972516324592599178)) (node (lf 101717107957927) (lf 647215) (lf 14630518874) (lf 101717107957927))) (node (node (lf 15944059559947) (lf 1663051) (lf 3326245) (lf 15944059559947)) (node (lf 811043) (lf 9076798002144061472918) (lf 3441021) (lf 811043)) (node (lf 97318524510351) (lf 1108013067185963174) (lf 12214362166) (lf 97318524510351)) (node (lf 1515701) (lf 134706483716275) (lf 16643981413) (lf 1515701))) (node (node (lf 1812127763) (lf 15906513101) (lf 3342663) (lf 1812127763)) (node (lf 100617059377319) (lf 122610379350227) (lf 138548129792016) (lf 100617059377319)) (node (lf 16174686381) (lf 9150634525732254580904) (lf 128655343566906) (lf 16174686381)) (node (lf 103366643761306) (lf 139104933028021) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 14429642887) (lf 63227757748243) (lf 3375457) (lf 14429642887)) (node (lf 11879653513) (lf 53332555702301) (lf 11677319203) (lf 11879653513)) (node (lf 133603213598867) (lf 139104127639757) (lf 1876046) (lf 133603213598867)) (node (lf 1540280) (lf 9150697582724241866934) (lf 1540280) (lf 1540280))))) (node (node (node (node (lf 1204359) (lf 680003) (lf 136905641238713) (lf 1204359)) (node (lf 14429642887) (lf 133605361361107) (lf 3539297) (lf 14429642887)) (node (lf 90068884478223274941366282) (lf 121510666338508) (lf 1335374) (lf 90068884478223274941366282)) (node (lf 4094107701) (lf 9298226494919463764140) (lf 16643981390) (lf 4094107701))) (node (node (lf 11342520455) (lf 117661167575174) (lf 139104060407996) (lf 11342520455)) (node (lf 120409073868947) (lf 1761367) (lf 3408249) (lf 120409073868947)) (node (lf 7315365933) (lf 860261) (lf 119858445107246) (lf 7315365933)) (node (lf 1107986675685277846) (lf 132506990739664) (lf 1876064) (lf 1107986675685277846))) (node (node (lf 9731956875) (lf 129206375243915) (lf 3391803) (lf 9731956875)) (node (lf 10773348927599370633250) (lf 66526963769417) (lf 95667175669776) (lf 10773348927599370633250)) (node (lf 96218677297294) (lf 66528037642343) (lf 15369420854) (lf 96218677297294)) (node (lf 2039993) (lf 1108019665060905138) (lf 133056342933606) (lf 2039993))) (node (node (lf 14161207443) (lf 1712209) (lf 3359063) (lf 14161207443)) (node (lf 127005875364007) (lf 122610245066907) (lf 548892) (lf 127005875364007)) (node (lf 16174686353) (lf 130307900334251) (lf 14362001475) (lf 16174686353)) (node (lf 12685107381) (lf 9298262528114529304756) (lf 12685107381) (lf 12685107381)))) (node (node (node (lf 1335443) (lf 1679561) (lf 1121531563521802424) (lf 1335443)) (node (lf 14564139145) (lf 1089988771796639890) (lf 3228009) (lf 14564139145)) (node (lf 102815948431499) (lf 1585320401323098192) (lf 1876131) (lf 102815948431499)) (node (lf 12685090997) (lf 925775) (lf 15369683030) (lf 12685090997))) (node (node (lf 10403029131) (lf 14027399367) (lf 3326211) (lf 10403029131)) (node (lf 85837127663781805736280076) (lf 122610110882003) (lf 3506553) (lf 85837127663781805736280076)) (node (lf 12685025453) (lf 1908965) (lf 126455514972206) (lf 12685025453)) (node (lf 12416639157) (lf 1990771) (lf 16241279072) (lf 12416639157))) (node (node (lf 11745222791) (lf 1679437) (lf 3350935) (lf 11745222791)) (node (lf 1482921) (lf 1117012018962530504) (lf 117657408552976) (lf 1482921)) (node (lf 11879702697) (lf 132506789404841) (lf 133053121708086) (lf 11879702697)) (node (lf 1414163272303001626) (lf 68727597867123) (lf 136355146301546) (lf 1414163272303001626))) (node (node (lf 116560313360530) (lf 53331750412305) (lf 3359067) (lf 116560313360530)) (node (lf 8486285992611741450374) (lf 999919527894007962) (lf 786460) (lf 8486285992611741450374)) (node (lf 102816619602099) (lf 129207784521898) (lf 15704342595) (lf 102816619602099)) (node (lf 139100906021037) (lf 16712130743) (lf 139100906021037) (lf 139100906021037)))) (node (node (node (lf 11208302727) (lf 1876173) (lf 1711436585663037500) (lf 11208302727)) (node (lf 118759605059720) (lf 14832804051) (lf 3342701) (lf 118759605059720)) (node (lf 129205167055019) (lf 1859683) (lf 16241680498) (lf 129205167055019)) (node (lf 1499191) (lf 876591) (lf 133055269191766) (lf 1499191))) (node (node (lf 11476885643) (lf 15638077641) (lf 3383707) (lf 11476885643)) (node (lf 14899396750) (lf 9076798002144061571270) (lf 3375485) (lf 14899396750)) (node (lf 1433647) (lf 128108608643239) (lf 136351119769646) (lf 1433647)) (node (lf 16711622839) (lf 1666395090623021106) (lf 15705350250) (lf 16711622839))) (node (node (lf 792713258540826760) (lf 15906480331) (lf 3227973) (lf 792713258540826760)) (node (lf 1876149) (lf 1558296054712647706) (lf 131951059927056) (lf 1876149)) (node (lf 16174686383) (lf 136905372803241) (lf 117660227125306) (lf 16174686383)) (node (lf 103916399583387) (lf 139104664576213) (lf 138554572243056) (lf 103916399583387))) (node (node (lf 1237127) (lf 1728595) (lf 3539291) (lf 1237127)) (node (lf 12416524455) (lf 68725718605853) (lf 16107044892) (lf 12416524455)) (node (lf 102816619585683) (lf 139104396091627) (lf 14362001486) (lf 102816619585683)) (node (lf 12685090993) (lf 16577781975) (lf 12685090993) (lf 12685090993)))) (node (node (node (lf 11208417415) (lf 56630687948871) (lf 139104127525053) (lf 11208417415)) (node (lf 14698111123) (lf 14564368533) (lf 3424627) (lf 14698111123)) (node (lf 8633859947400709554314) (lf 1053968771944571042) (lf 102266258800686) (lf 8633859947400709554314)) (node (lf 135802102669491) (lf 1974385) (lf 128657491050586) (lf 135802102669491))) (node (node (lf 24740957921293) (lf 50033081294923) (lf 3326251) (lf 24740957921293)) (node (lf 1368227) (lf 9076798001593970114710) (lf 3506557) (lf 1368227)) (node (lf 96218744414351) (lf 1044962122311188646) (lf 12214452278) (lf 96218744414351)) (node (lf 16711622837) (lf 134706483585203) (lf 16644874360) (lf 16711622837))) (node (node (lf 5570453523) (lf 15906611405) (lf 3457353) (lf 5570453523)) (node (lf 127005338443943) (lf 121510733439179) (lf 1335324) (lf 127005338443943)) (node (lf 132503030833297) (lf 9150666052578913616040) (lf 131953878499386) (lf 132503030833297)) (node (lf 102816283967642) (lf 136905641074869) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 14429905047) (lf 102157552558725185994768402) (lf 3408225) (lf 14429905047)) (node (lf 15637815465) (lf 68725987057693) (lf 11678277678) (lf 15637815465)) (node (lf 6863008549520194945170) (lf 139104127639725) (lf 15435874382) (lf 6863008549520194945170)) (node (lf 1540272) (lf 2039929) (lf 1540272) (lf 1540272))))) (node (node (node (node (lf 1335431) (lf 811075) (lf 136904835801273) (lf 1335431)) (node (lf 14429905047) (lf 133605361377491) (lf 3309923) (lf 14429905047)) (node (lf 102816082665643) (lf 14967070935) (lf 14362632278) (lf 102816082665643)) (node (lf 12416622771) (lf 9298240007367613317292) (lf 16912449614) (lf 12416622771))) (node (node (lf 900812294115631238) (lf 126457260597382) (lf 1139544861982818492) (lf 900812294115631238)) (node (lf 120409073868939) (lf 1540279456911474758) (lf 3424633) (lf 120409073868939)) (node (lf 11879686315) (lf 893029) (lf 11677728814) (lf 11879686315)) (node (lf 1107986675685179542) (lf 132506990739632) (lf 15435874400) (lf 1107986675685179542))) (node (node (lf 9731956871) (lf 129207314768011) (lf 3440955) (lf 9731956871)) (node (lf 1384611) (lf 14564384981) (lf 100065222246416) (lf 1384611)) (node (lf 1450033) (lf 108807456308923179341512744) (lf 126456051843126) (lf 1450033)) (node (lf 16711622825) (lf 1099011914909499570) (lf 138553901154406) (lf 16711622825))) (node (node (lf 12013756563) (lf 53331750412365) (lf 3408215) (lf 12013756563)) (node (lf 127005338427527) (lf 999920078253867210) (lf 639004) (lf 127005338427527)) (node (lf 8855234388183685070992) (lf 129758144512202) (lf 14630469699) (lf 8855234388183685070992)) (node (lf 12685107373) (lf 9298276040562678857908) (lf 12685107373) (lf 12685107373)))) (node (node (node (lf 89070240874630) (lf 1745097) (lf 1121531562716496056) (lf 89070240874630)) (node (lf 101165137297544) (lf 1089990970819895442) (lf 3342697) (lf 101165137297544)) (node (lf 129205167038635) (lf 1585320401323098144) (lf 15436374118) (lf 129205167038635)) (node (lf 16443187381) (lf 925743) (lf 126458199326806) (lf 16443187381))) (node (node (lf 10403045515) (lf 14564270279) (lf 3350935) (lf 10403045515)) (node (lf 10335993998) (lf 119311441748167) (lf 3539321) (lf 10335993998)) (node (lf 15906250925) (lf 1941733) (lf 128654538260526) (lf 15906250925)) (node (lf 12416639157) (lf 1666395641519816786) (lf 16643981408) (lf 12416639157))) (node (node (lf 783705509597364358) (lf 7315497035) (lf 3547567) (lf 783705509597364358)) (node (lf 1876137) (lf 1794139) (lf 15369109520) (lf 1876137)) (node (lf 97318524493969) (lf 136904835915977) (lf 136351656640566) (lf 97318524493969)) (node (lf 1414163272302936090) (lf 139104933028083) (lf 138554169589866) (lf 1414163272302936090))) (node (node (lf 1237015) (lf 132505178579089) (lf 3391835) (lf 1237015)) (node (lf 8486322021408760414342) (lf 1810525) (lf 1875996) (lf 8486322021408760414342)) (node (lf 100617462112403) (lf 1941613) (lf 16107044931) (lf 100617462112403)) (node (lf 16980091061) (lf 16577880295) (lf 16980091061) (lf 16980091061)))) (node (node (node (lf 10134610055) (lf 1876181) (lf 1711436585662906428) (lf 10134610055)) (node (lf 1269787) (lf 16443416787) (lf 3482023) (lf 1269787)) (node (lf 129204361715851) (lf 63229100089443) (lf 16644333688) (lf 129204361715851)) (node (lf 31339772796951) (lf 843855) (lf 136353804124246) (lf 31339772796951))) (node (node (lf 13624369291) (lf 15638143177) (lf 3522833) (lf 13624369291)) (node (lf 53328528777233) (lf 8191327264458147414166) (lf 3391869) (lf 53328528777233)) (node (lf 3154468903) (lf 135805190037671) (lf 138550143057966) (lf 3154468903)) (node (lf 12416639145) (lf 135806129692899) (lf 16108003440) (lf 12416639145))) (node (node (lf 936828446616682632) (lf 13758980237) (lf 3293509) (lf 936828446616682632)) (node (lf 1026919682631073954) (lf 1558296054712582170) (lf 133050571571216) (lf 1026919682631073954)) (node (lf 132503030849681) (lf 136904835670185) (lf 119859250413626) (lf 132503030849681)) (node (lf 103366643826858) (lf 139104664576181) (lf 138555109113976) (lf 103366643826858))) (node (node (lf 1499287) (lf 63227757764691) (lf 3244381) (lf 1499287)) (node (lf 15637749927) (lf 68725987057749) (lf 16643981340) (lf 15637749927)) (node (lf 133603213631667) (lf 132507057873101) (lf 14630469710) (lf 133603213631667)) (node (lf 12617973936) (lf 16577781943) (lf 12617973936) (lf 12617973936)))) (node (node (node (lf 13355901063) (lf 98531217785703672605851654) (lf 139104597410012) (lf 13355901063)) (node (lf 12550627467) (lf 16443482325) (lf 3506547) (lf 12550627467)) (node (lf 8633913990596238000266) (lf 1089997568963535010) (lf 11677491246) (lf 8633913990596238000266)) (node (lf 100617327796375) (lf 132507057856689) (lf 131956025983066) (lf 100617327796375))) (node (node (lf 42333143965709) (lf 50033081278475) (lf 3408183) (lf 42333143965709)) (node (lf 1400995) (lf 1777753) (lf 3383707) (lf 1400995)) (node (lf 96768768688294) (lf 1108013067185733798) (lf 117659958689846) (lf 96768768688294)) (node (lf 16711622837) (lf 133605898215603) (lf 16913309820) (lf 16711622837))) (node (node (lf 10403094675) (lf 5436465227) (lf 3293515) (lf 10403094675)) (node (lf 127005875314855) (lf 121510733439131) (lf 11677319196) (lf 127005875314855)) (node (lf 11879653521) (lf 1925227) (lf 136351925076026) (lf 11879653521)) (node (lf 1548349) (lf 139104664330421) (lf 1548349) (lf 1548349))) (node (node (lf 12282159251) (lf 120410953392339) (lf 3440993) (lf 12282159251)) (node (lf 12416524425) (lf 105181121517887267174711324) (lf 12215148598) (lf 12416524425)) (node (lf 8929043885775664726162) (lf 130307900154029) (lf 15704342606) (lf 8929043885775664726162)) (node (lf 1507504) (lf 1693419988130267224) (lf 1507504) (lf 1507504))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x17661c5838d0af9 0x176e2e1838f0a59 0x176c1c583990a61 0x177625484a68bb7) (w 0x8622efc31b0671 0x12a423f45e18592 0xd141ff44a7894e 0x110e25f8442868b)) (q (w 0x13d22f1c1150289 0xaea2f2c59f05e6 0xe442e145e780f6 0x5ec00745e98712) (w 0x63c1f345eb8182 0x17be019836a8bdb 0xe922f8c18702f9 0x6ec06b45f386ea))) (q (q (w 0x12dc25c847c8beb 0x17e61fa842a8bef 0x2c22fdc0790169 0x141c00745fd80f2) (w 0x180618585fc8bff 0x146c27f804b001d 0x10d621a84b48c07 0x7fa240c4830901)) (q (w 0x12fc236460582c2 0x1122303c47b08db 0x12e422244318862 0x10c62188472888b) (w 0x12d2284c509001d 0x1464007460988da 0x1836285800e8c17 0x7ca280c501001d)))) (q (q (q (w 0x7ec0ff860f825a 0x109409781fc8c23 0x7042fa461383e2 0x178616385e08beb) (w 0x692286c50d001d 0xcc420f461587f2 0x12a42344617865e 0x186e25f84648c33)) (q (w 0x13fc007461d8946 0x6cc03b808e8c3f 0x188e08481408c43 0x18960f8814903f9) (w 0x153a313c3030431 0x153e2a1853f0582 0x12da314c61b08f5 0x53406b44b78972))) (q (q (w 0x1634283852303ca 0x17d2315c12d0aaa 0x79c0f485bf0a32 0x18be0a480d68c5b) (w 0x141e2c6850701ad 0x75a228c4510415 0x1082318c0bf0182 0x17d4319c32f0662)) (q (w 0x146406b45f58c62 0x7042fa85198b7e 0x7c40fe46318376 0x314217843a8c6b) (w 0x10be1f9842a818b 0x2ca21dc06505d1 0x1c405846378096 0x103231dc09b0c73))))) (q (q (q (q (w 0x534317463d879e 0x7e409381d68c5f 0x18ec007463f83ce 0x6a227fc53909fe) (w 0x1422320c0bd0182 0x190e051809f0136 0x7e2322c115027d 0x111421f464782aa)) (q (w 0x192e18d83688c93 0x119c237c4b908dd 0x1752327c2d50c9b 0xcfa2eac53702aa) (w 0x18d2328c0dd069a 0x16c429380d70c5e 0x14c2285c50b0b4a 0x7f2317c52d0692))) (q (q (w 0x1b231ac1f102b6 0x13f400742a18542 0xfe4320800e8ca7 0xa8602f82a08c83) (w 0xae2282c505001d 0x3b2141c2c70506 0x8d41ad40ed817a 0x1722163c3a9074e)) (q (w 0x75a32ac3910716 0x102a32bc1e502da 0xeaa32cc32d0662 0x14c2119c233046e) (w 0x14ba32dc5c9072a 0x196e32d838f0712 0x197601b836b0641 0x197e29182c10a69)))) (q (q (q (w 0x149c330c3950b51 0x16c417a859a8cc7 0x4cc1b5466589da 0x12a424e46678252) (w 0x1262223c447093b 0x96c1c24669897e 0x33c08083ab074e 0xbb4129824a8cd7)) (q (w 0x10d424c466d85d2 0x12660c681f2886b 0x17121c2c32f0709 0x1652337c3f507e2) (w 0x19be337858f07de 0x126a338c4b70949 0x19a4251449b8972 0x1b614e806c8973))) (q (q (w 0x2c211cc239004d 0xf342c3429d8102 0x49c0fc46738b0a 0x19de04e860c8ceb) (w 0x112a33cc1f303f1 0xcac18f44338866 0x110c25a444b8186 0x104a33dc1cd0887)) (q (w 0xdc1b6467d85fa 0x19ec20b467f806a 0xea411a82728cf7 0xcc1b64681874e) (w 0xdd41b446838062 0x1a1e08a81408d0b 0x107a324c6490331 0x5ac1da468986ea)))))) (q (q (q (q (q (w 0xfcc1fb831e8d17 0x189e18086268d1b 0xada347c0650161 0x108a348c5e100e6) (w 0x29417446938316 0x4a40968140814b 0x1a5e07981408d2b 0x76a34cc16b0399)) (q (w 0xa7c212469b83d2 0x118e25884628d3b 0x2a2258c1e90845 0xf9234fc2b900d2) (w 0x1a86204840f031e 0x1024206810106b1 0x1a9607e840e8d47 0x7f2353c1170289))) (q (q (w 0x3a354c1ff031a 0x5dc0d440c7818e 0xc76195831c8d57 0x179a356c22f0449) (w 0xa7c1e045e18bc2 0x18f61f4863c8bcf 0x1abe20481010819 0xc7a0b7c16f0349)) (q (w 0xcfa18fc3f107ea 0xe9a358c235045a 0xfac20546b382c2 0xb54303830e8d6b) (w 0xebc241849e8c0f 0x3fc01346b788e6 0x10b422684608d73 0xd9a230c0010482)))) (q (q (q (w 0x106c1c346bb86f6 0x32c07981db0756 0x106e0c580eb02fa 0x103c35ec37d07cd) (w 0x106c06f819b01ae 0xcec1e083c90316 0x83c118822d0516 0xda421482250d5a)) (q (w 0xde41ae441b8636 0xf641e880d70d5b 0x35c20686ac87a3 0xf0c14981710336) (w 0x10a410c83d10782 0xc2c14546ad81ee 0x62c35e80d68d7f 0xd3c35f83c10792))) (q (q (w 0x3dc07586ad041e 0x14ac27e83390682 0x106a1a7c31b0852 0x91401b834f0616) (w 0x13f41b68369048e 0xd3e004831b0a56 0xf2408c83d902f9 0x13f418d834f0782)) (q (w 0x137a20dc0090852 0xdd429b46ad85e6 0x1afe1bc80d68d7b 0x148235ec6bd0a61) (w 0x106c360c52d072e 0x1b0e1a6833a8837 0xf5406b838701be 0xd3c1e0811107b2))))) (q (q (q (q (w 0x84c29584fd0636 0x9a418941118852 0x69c07980ec869f 0x1dc21481b303fe) (w 0x14b2088c41b0222 0x4ac08d441b872e 0x10a41e4836d0bd6 0x1b1418d86c08d8b)) (q (w 0x922362c4fd0222 0x44410986c50612 0x116622c820a8223 0xc4c178826b0d79) (w 0x384361426b861e 0xcea070c0d7070e 0x32c1e883390042 0xf041ec83d501c2))) (q (q (w 0x1b04070c2130636 0x14ac27e84290222 0x1abc35f86a28223 0x1af604580548d47) (w 0x17aa235c48308d5 0x2408d41198232 0x113c22046bf82fa 0xad400f82b88883)) (q (w 0x1b0e0f181cc803f 0x242362c10103fd 0x1b1e03a80b50026 0x444364c0790571) (w 0xfbc18d83c10536 0x89419c41118d82 0xc6c06583d10d97 0xd3436543d187de)))) (q (q (q (w 0x4441e8838701ae 0x13f429580e10426 0xc6c1e083d507b2 0x3b2070c6c107de) (w 0x4460d181a5003a 0xf4610c83770bb5 0x1afa1ecc52b01c2 0xcec01080df0232)) (q (w 0x35c1f383510672 0xf041e4836d0316 0xdfc1ec831b07de 0x38410c825506f6) (w 0x1a8a070c52b09fa 0x14ac27e840d037e 0xb5405584de8233 0x12d4238826b0832))) (q (q (w 0x11a425f84a908f6 0x148410e82a708ca 0x148c08c865f0157 0xbc41408293052e) (w 0xdd41bb85370432 0x9d41b7852b0bb6 0x466293852d01c2 0x464292828507a1)) (q (w 0x103a08cc0e10a56 0x6fe1a8833b01ea 0xf0a135c11b06d9 0x82a1bdc3d302e2) (w 0xe34290437f88aa 0xbf426f43d18a62 0xcec010822487b3 0xd2420444558672))))))) (q (q (q (q (q (q (w 0x9ae124826a88cb 0xc11280eb0681 0x35c0b8817304d6 0xf0c18d8455069a) (w 0x8641428281052e 0x13f41e8837906ee 0x46418d80e10a56 0x4641f785da8233)) (q (w 0x197c17880aa84d7 0x149c291852d06de 0x14dc10c82850a4a 0xfa4135837506ee) (w 0x9d408c83ef07e2 0x69a055c52b01c2 0x3dc1ac40e1836a 0x82a135c40f0233))) (q (q (w 0x62c1f3436f88ae 0xffa22bc3c10792 0xbbc1e5830d094e 0xea2234c4250842) (w 0x1cc15c44a984de 0xc2c21544bf857e 0x1afe0b284c48d47 0x1b2e29283090855)) (q (w 0xbb2239c48308e5 0xc0420f4483814e 0xd9c01c82488d9b 0x4a408d46cf86d2) (w 0xfbc21546d183a6 0x92436ac3090da7 0xd9c32582130072 0x1b5e36080ab0636)))) (q (q (q (w 0xd44202867501ad 0x10160c5852b09fa 0x3c0df817901d5 0xcec22a80210566) (w 0x109422b84050672 0xf2401c86d10782 0x94c27e864b07de 0xd9c29586d70432)) (q (w 0x1b4c36080ab0636 0xbc05a41798d82 0x187415341bf8162 0x69400e81a28567) (w 0x13f601b8248880b 0x60218ec0c30639 0x2f407541818182 0xf8e19883e281d7))) (q (q (w 0xc821f2c33107c9 0x3040bf43218186 0x46e05f811a82ff 0x47208fc0bf023d) (w 0x2f4077411d817e 0xf8619883e081df 0x17b20bec0c102f9 0xcc41f345ed8662)) (q (w 0xe0e197838287cf 0xd721acc32d06b1 0xcbc1c3435d865a 0xd6e196835a870f) (w 0x1a322f8c0c10be1 0x30c18f461d8186 0x11961f58464863f 0x41233ac3f30d55))))) (q (q (q (q (w 0xc941a340b98172 0x9061018240820b 0x9f2193c32706e5 0x80410f427d840a) (w 0x2ee05d8318843f 0x1a9a039c0730505 0x18b431842838096 0xd1e10184608633)) (q (w 0x21b9c0c30cb9 0x114c1054001885a 0x125c22e822a8417 0x10b622784368457) (w 0x82a21bc44f0871 0x1284246420b8966 0xdfe250837e8873 0xdba227c47908bd))) (q (q (w 0x113421e436f88f2 0x62268000887b 0x3a05ec0bd001d 0x2fc00740c38186) (w 0x306060800e817f 0x3a064c0c9001d 0x1454007444d8a1e 0x1176289800e88a7)) (q (w 0x3a22fc4dd001d 0x144400744618a2e 0x3e261800e88f3 0x35a003c00701ad) (w 0x3406b400b8016 0xc8c10380ba801b 0x35e19583208177 0xdca190c1e90be9)))) (q (q (q (w 0xacc1a24323806a 0xdce04c86c28567 0x123600580070181 0x179a24bc0350239) (w 0xa5c1e444a1852a 0x19414542978786 0x130e035828a8967 0x2c00680070ca5)) (q (w 0x7040dd815b09bb 0x143e29581fb03fa 0xaf2288c0050151 0x182416a45138446) (w 0x14560f18099082e 0x2f218cc31903f5 0xfdc21545178032 0x17d602380b48bcf))) (q (q (w 0xba403080370ca5 0x9fc15c801f05ce 0x1a4403d8652806f 0x145617a851480f7) (w 0x7fc0fd812d02cd 0x56c0f381fc82cf 0x18b61bc83a68c13 0xf8a318c1930849)) (q (w 0x1adc169465d8326 0x1a4600d82bc8d1b 0x17741ff83430749 0x1092353c2d308e2) (w 0x14c232ec41f0cba 0x94c1b346ab871a 0x1b061c9852e8d6f 0x94435346c38a42)))))) (q (q (q (q (q (w 0xc6c20d46a78476 0xd9c35686a68da3 0x5e413a86d10d9e 0x148429a86c30156) (w 0x1b3a353c5330a4a 0x2ac36886890d6e 0x1a9c1e583930a5e 0x1a9e29985370a42)) (q (w 0xf4226ec52b09b9 0x1ab429343d18d4e 0x1b0e130830c8d4f 0x11bc30c847d054e) (w 0x18a415346d788e2 0xb4c12f8263061a 0x9e435386d78dae 0x148429386d98a46))) (q (q (w 0x1b7607881048db7 0x99413686bf0751 0x1b7e35984dc8d7f 0x1b6a370c16504e5) (w 0x9e436b46db8d46 0x14b41fa85230dc7 0xf4436d86a7072e 0xf4629285210a4e)) (q (w 0x9d4353c30b0d91 0x137236dc3af0d93 0x1b960f781ff0382 0x14b4373c3f50d45) (w 0x1b2416946e9872e 0x197c37485208d93 0xd9c11d82d28dd7 0x1bb60bc831b04ea)))) (q (q (q (w 0xf4629386eb07a1 0x58c0aec15d09b9 0xad4032828e8dd7 0x77c28740658576) (w 0x49419342b5882e 0xce2377c413082e 0x1bc611083f50696 0x83c110830b00c9)) (q (w 0xfd415f82cf07a2 0xe5c29683ad0cbe 0xdbc11e86c880cb 0x14a436d80bb090e) (w 0x11cc29683f50a3e 0xad41e684b50cd2 0x12f415a423d879a 0xe5c1c983cd047a))) (q (q (w 0xafc1c6853100ca 0x14d432f82c3058a 0x8f603e80ea80cb 0x148a15ac16503f9) (w 0x19603286e30dd2 0x125408282090ddd 0x3c40c280c5091e 0x105c1ff8403024a)) (q (w 0x11fc25b85dd0826 0x192082c30d08fa 0x1e415d40658d5a 0xf4618d86f0830b) (w 0x14cc209c3f10d45 0x8c411683a4897b 0x19425e865e8d93 0xea411a83a6897b))))) (q (q (q (q (w 0x106c1e880aa846b 0x15a36dc6c10a66 0xd042628019002a 0x194c186822304da) (w 0x91412b825108fa 0xc6c376836708de 0xa2410c83970a5a 0xfc429581790502)) (q (w 0x19429984bd0db6 0x106a02bc38d0a62 0x14c4299805707a2 0x15e3608065071a) (w 0x106c1f7831b08ad 0x14ac1ba80ab041e 0xe3429880650a66 0x15c29186d704ea))) (q (q (w 0x1b3a055c6c1097a 0xb3c0bc820d0da2 0x1b0436b82750a66 0x19402b85230156) (w 0xc6c1b34057897a 0x15e356805680cb 0x9ca055c3d90a6d 0x84c1d283a70dd6)) (q (w 0xffc1a1865d041e 0x109420f83cb0326 0x1b9428742458a6a 0x95e05b84c502ca) (w 0x177a13ac2fb09bd 0x137410c834d0d92 0x4a40c983d50486 0x109420f864b00ca)))) (q (q (q (w 0xa061f7852b06ea 0xe4c29782ef0156 0xc4c0f8825685f7 0xdfc23b82ff0d7e) (w 0x95e29b851f0a52 0x13741a1812d074d 0x24c01180ff0456 0x86c155806f0122)) (q (w 0x9d412b402384d2 0x12b430d84810046 0xa6c15184a30956 0x107c32e82450326) (w 0xbbc29b8375084a 0x100a011c65f0a46 0x122c07fc3ff0dba 0xf64011420b8416))) (q (q (w 0x14bc1cb852d05f6 0x8e02b85250726 0x14dc1ba82810cb9 0x14bc011829105ee) (w 0x14941cb852d0726 0x8e35582ef00ae 0x65c28d83f70349 0x6ac03783b302d2)) (q (w 0xebc02e827c80df 0xf440bc405d8762 0x90c1b34197850e 0xa6c01b421b86ee) (w 0xc1c1ba86890cba 0xfd40cb80ab006f 0xe4c29685310a5e 0x15c2928397071a)))))))) (q (q (q (q (q (q (q (w 0x144a011c02305de 0x12dc37740898112 0xdfc1058491094a 0x10e424840ab879a) (w 0x12dc25186ef01fe 0x9dc15384670c36 0x98413482670156 0x4141e68393072e)) (q (w 0x2ae1c98397079a 0xea4262834d02b9 0xc34132826d0be6 0x19741ef84ad0902) (w 0x14dc1ba8689048a 0xe4c296852f0156 0x13ec28f8529072e 0x148c1d685310a6a))) (q (q (w 0x1b7a082c023071a 0xaa20cbc12d03de 0x104000406f80de 0xf413d80510086) (w 0x3c424780c500de 0xf8c20180ff0306 0x65c23484210796 0x10b430d86690bba)) (q (w 0x121423d847f016e 0x994138830d098a 0x8d426f85f3028e 0xc0431382290696) (w 0x14b4297853706ea 0x14ac1cb83930156 0x14d427d851f0a52 0x14c429180570a4a)))) (q (q (q (w 0x4141d68023071a 0xfbc02b86ca807b 0xf429983970a5a 0xc1c2fc852c807b) (w 0x15c01e8525072e 0x105c2fb830e807b 0x78c0b5867a8083 0x25c05384df0a3a)) (q (w 0x1f4123851b05da 0x12fc15c801f0ca6 0x7e1e68307057e 0x2ec377843500b9) (w 0x1144243849308c6 0x8840c2404386de 0x9fc021824d0432 0x14a4295835f003e))) (q (q (w 0xb0416282bf0a3e 0xe7429283070586 0x7e1fa8333079a 0x1b02021c2bf0d4d) (w 0x7e20d8533003e 0x7c14383f10085 0x15c292865f0046 0x8f200fc535007a)) (q (w 0x178415d833f01e6 0xc0c110834b046a 0x14ac1fa80370c4e 0x46a011c375060e) (w 0xba421281d50252 0x1b2403d82b6806f 0xc1c29580370c4e 0x9fc16e865c806f))))) (q (q (q (q (w 0xda41218247006e 0xdd4011844b06ce 0xf432f82bf0d82 0x7c29b80570a4a) (w 0xa1c1f886a6803f 0x149432f82bf003e 0x7e355803d00ae 0x8e1a082310675)) (q (w 0xde106820f0609 0xf61fa82230575 0x7740ed818902fd 0x14603381a48087) (w 0x68a02bc24b05d5 0x149a02ec3f302ee 0xfac215401f803e 0x7c1cb852d00df))) (q (q (w 0x5940ff407b8612 0x1ee03d852480fb 0x7fa053c06f003d 0x8407540ab838a) (w 0x103a010c33b0672 0x57413940c5838a 0x3ae1d383a501f2 0x3c619c822f08a9)) (q (w 0x3fe10783530d41 0x1372082c3e50819 0xf6c207812d01f2 0x1a241a48425074e) (w 0x1aea0a3c3eb06ea 0x7b4212415d8486 0x19c0bf418386fa 0x13720bfc1d703b6)))) (q (q (q (w 0xf7407581c706f2 0x119407f86a1081e 0x14b429883eb0692 0x3ae2958397071a) (w 0x84c1f583490d41 0xe34075852d0a62 0x3ae00f852b072e 0xc541b5823b0d19)) (q (w 0x96426e86cf024e 0x17cc1e583db01f2 0x11941d382ef081e 0xb3c1ba81470692) (w 0x7c355827907d6 0x3ae075853300f6 0x3ac291830b014d 0xe3431740eb8836))) (q (q (w 0x3ac36040ff872e 0x1ec18586d881d7 0x29c07582bf0a66 0x5e203dc41b0a4e) (w 0xc6c11780f1055e 0x3fc00f40a78bbe 0xfa4053841a81d7 0x3ac360801f00f6)) (q (w 0x7c1f480c4814f 0x7e075807b014e 0xf0a03dc3810841 0x7e2053c3c10986) (w 0x3f41ac40eb83ce 0x116c104821e81e3 0xac02d8001068e 0xa9c16982d50022)))))) (q (q (q (q (q (w 0xdf421040018552 0x613c80008023 0xc3a02dc3cd082d 0x6d40fd40ff894e) (w 0x5e614482b8828f 0xf9c2f6819303f5 0xea409981fc830b 0xd34359419782b6)) (q (w 0x186c2368000838f 0xc4a000c30f08f6 0x14c01341d58582 0x826149828e804f) (w 0xa9a105c2130705 0x1fc058421f84f2 0x7e00f85208443 0x7ea111c3d70845))) (q (q (w 0xa6c1f24229831e 0x1fc0c0422b8816 0x102118c1a3034e 0x59a11dc2fd016e) (w 0x25405a80fb00a6 0x8f604c82d480a7 0x14f2121c3ed081d 0xe6c29e4245871a)) (q (w 0x93608981da8497 0x2fa12bc11503b9 0x54c0a14265806a 0x9de03a861e84eb) (w 0x150a13dc1e30831 0x6240ee427d816e 0x2c30f427f83b6 0xeba140c545001a)))) (q (q (q (w 0x55409f4291879a 0xaa617986068547 0xeaa140c0070501 0xa4c1e042ab82aa) (w 0x1240a142af8536 0xb3e1c7851a856f 0xc3216ec14b0281 0x9e432742e985e2)) (q (w 0x37419d42fb843e 0xc0614984b285ff 0xc0e18e83c707f5 0xb6616c864d054d) (w 0xc1e04f809b0c3d 0xdb41b482550491 0xa062a28280867f 0x57c1a3c1c103fd))) (q (q (w 0xd4e0dd81fa8697 0x153a1b7c17b03b1 0xd121bfc3eb07ea 0x8dc10c43af8bba) (w 0x5cc1e983c287a3 0xf6e06e813e87b3 0xf760ed806703ad 0xf7e0dd81c10501)) (q (w 0x103e065814b058d 0x2d220dc25104e5 0x82415d441f810a 0xaee03180c08413) (w 0xf241e0818b02f9 0x89e1178226885b 0x69a117c1130085 0x2f40a2443981ca))))) (q (q (q (q (w 0x2042844451817e 0x28433b4457810a 0x118e32481cc88b7 0x16f2232c16b0765) (w 0x5ac0cc44678cb2 0xae400d822688d3 0x6c1a04227857a 0xa5417542bd8032)) (q (w 0xaea237c483051a 0x11de0d381a30106 0x1832241c2950519 0xd2419d448780ea) (w 0x3541e8840a8917 0x10aa1e8c17d0be2 0x7a4210448f85c6 0xda412a836c8923))) (q (q (w 0x101c0e981f884ab 0xd64066817d01fa 0xf0c1e0806b046e 0x95410c440787d2) (w 0xcb41f482af046e 0x7142054407880e 0x29a203c3e9080e 0xf0436982ad0612)) (q (w 0x101e20383e9055e 0xd5c11980f90815 0x43c197848d0432 0xf441b3836d07b2) (w 0xab4053821b05c6 0x1ac15784070856 0x86e1f483c30782 0x76a119c37906d1)))) (q (q (q (w 0x4cc1b682ad89fa 0x95410c828506d2 0x1abc0c3848d021e 0xf0c035840d0be2) (w 0xf0410d8409065a 0x123c053428587d2 0xa1c15642af8782 0x4cc142820f055e)) (q (w 0x43c12a836d06d2 0x10340c3848d0be2 0x86c204832d0d5e 0xfa41e183c100d6) (w 0x2c003845280d7 0x524003421b8b72 0x5242464285829a 0x13405a4287829a))) (q (q (w 0x18e2157c075055b 0x2f409f42e3813a 0xd5e0058007017e 0x145a1e8c481093d) (w 0xf660a0813f005e 0x341ab440787ba 0x101e20381da86af 0x1026210829f07c5)) (q (w 0xa5c2f6448f884a 0x96c1c244a38786 0x100a12dc3a70756 0x8c11240ff81fe) (w 0x129e18d833a894b 0x4fa255c18d03ad 0x60a256c0f901ea 0x60e0f6837d0812))))))) (q (q (q (q (q (q (w 0xa2a0f6c1ed02fd 0x1a741f14409852a 0x12f61c0840e8967 0x12fe085837d06d1) (w 0x130e083869503b5 0xf82255c1870955 0xbcc27c43e18966 0x26c30644b385e2)) (q (w 0x89a262c559013e 0xdd41d340898112 0xc2c04d829c844f 0x6c1048088853b) (w 0x22604f80a30c82 0x12cc27582fd0b45 0x136c1e684d68967 0x2cc01881da89af))) (q (q (w 0x1b404744df813e 0x9603a8025012a 0xe0a036c1e503f5 0x108408a809584ba) (w 0x63c255825d8846 0xe0e07d808e831f 0xcfa27dc0c103b9 0xfbc18144fd822a)) (q (w 0x79425683568607 0x1a3c336450f83ce 0x1992289c0090612 0x70c0ff44b38966) (w 0x4541f7831c8a2f 0x1a41ee83c7078a 0x254211436f86de 0x63c0fd40958842)))) (q (q (q (w 0xb7c204418f83ca 0xf76073814285bf 0x740a14409857a 0x68c15d8423802e) (w 0xc1215dc429034e 0x96614f82590c4e 0x46214fc10b0465 0x1476205840d046e)) (q (w 0xf9414d820f04d5 0x84c139426b8a3a 0x50c018811e87cb 0x3d406584ad0a43) (w 0x18c434440f581f2 0x964212452586ea 0xd241d342598842 0x14b61ba84208a53))) (q (q (w 0x3aa10cc2710431 0x6d41214271836a 0x105621a84148487 0x10d60a481f103f1) (w 0x14be0a18031027d 0x3de07e80f70285 0xd5a298c35504b5 0x14d6195831d01ba)) (q (w 0xa060ac815f0501 0x187213bc07104ed 0xcac18f45378656 0xac61588300863f) (w 0xf7a08cc32d0231 0xfdc1bf43018366 0x9de03b827686ff 0x12321efc3d50d99))))) (q (q (q (q (w 0x1d42fa448d801a 0xb8e18482e28a8b 0xc8a25ec0d30979 0x3440c143238656) (w 0x63e068818e8307 0x9228ec6590a39 0x2742894025819a 0x14c606585308a27)) (q (w 0x103a0bdc17b06dd 0x24117436f81a6 0x960028024845f 0x103e14b83e70785) (w 0x14422a7c0170d21 0x9b426d45118006 0x9b427345df8b0e 0x8341c244c18982))) (q (q (w 0x5be03f816e841b 0x6921c2c2510491 0xcbc36745e18312 0x17c619585ed842a) (w 0x17ce0c0800501d9 0x17de196832f074d 0x181e07280db058d 0x1472106c20d06b5)) (q (w 0x69c1adc3ed01ca 0xd41ec461b87da 0xcec011835c8c3b 0xd7603f80be8047) (w 0x8820b7c16f0019 0x2c2028c07f00a2 0xe408d462f80ee 0x46a318c36906ce)))) (q (q (q (w 0x192c0328039024e 0x19603b81a68073 0x10e208dc1930815 0x78c02d443987ee) (w 0xda412a83868c93 0x11460068450870f 0x5240a682850016 0x193e03381a08c9b)) (q (w 0xa14005800d0899 0x1182329c14d0292 0x16f4003800b001a 0xd0625283408cbb) (w 0x12c252c0a10165 0x16541e685988cbf 0x19a6085813e8ccb 0xd5a33bc1df0c8d))) (q (q (w 0x38233dc1e703ca 0x56c13840e187da 0x125e24b81d884e3 0x195e0f280d10cae) (w 0x1ea251c1770945 0x101a03dc38107c2 0xf342df4381820e 0x86a2dec5bd0b72)) (q (w 0x34230860b079a 0x16f62de80070016 0x1c005800d0185 0x5b424645bf8656) (w 0x1a3e00680bc8d1b 0x7e2075c14901d5 0x5340fc46918272 0x1a8608a84068d3b)))))) (q (q (q (q (q (w 0xae015803b0159 0x75a01dc1570281 0x43c0c186ab82ee 0x82c1f1418383ce) (w 0x69a105c095091e 0xda21f1c019002e 0x96a356c387025e 0x3940d1420d841a)) (q (w 0x69c06f868c8d5f 0x90a35dc3f7034a 0x90e1aa822b8456 0x1afe08a814d07b5) (w 0x76220ac4150761 0x1c23c41eb83d6 0x16d62da800d0016 0x1b060068007017d))) (q (q (w 0x6d40d885bf081d 0x2c00385048d93 0x1372365c57b001a 0x1a142da83950546) (w 0x1c05e85bf017e 0xff4233800d0016 0x13760fd81ef03e2 0x113434283910b69)) (q (w 0x7bc0f885bf017e 0x17dc37083a48d9b 0x84410a832d065e 0x7c40f780070da3) (w 0x1b4400546d783f6 0x7bc26e83eb0d9a 0x137636b81fb03e2 0x85c30b82e30609)))) (q (q (q (w 0x7c426e800d042a 0x102a26ec1fb03de 0x145a1e7c3e9079e 0x71426e86cd82c2) (w 0x1b460f481d689bb 0x183236bc5f706ad 0x1b66005800d000e 0x1b6e22f80b7001d)) (q (w 0xc00c811f0281 0x3e005800e823f 0x7ea36cc5a50db1 0x3410d46dd83de) (w 0x1b7e08786aa8437 0x1aba371c1b50345 0x9e423246af8852 0xecc168841688cb))) (q (q (w 0x111424d84b7039a 0xe6c1ca857e85a3 0x5f6004817c888b 0x66e0eb819b027d) (w 0x4360f3810d0d55 0x7f201dc0490075 0x4cc203449b82b2 0xbe417b84588d57)) (q (w 0xb16162834e85ef 0x3de19d80f70045 0x164c1a7c38d0ae9 0x1ba602480b28dcb) (w 0x1ad21e8c3d10761 0x4ac12d46b58692 0x52c28345298a52 0xa5c14546eb82a2))))) (q (q (q (q (w 0x36409f46ed8792 0x7fc34a84988ddf 0x10f405c46f183fa 0x66409486ee8de7) (w 0x7f40ff81ab0932 0x192c1c985908333 0x6f420646f58aea 0x55437246f787a6)) (q (w 0x4cc37a82c68dcb 0x1aa40f981c10252 0x163405581fd03fe 0x1bd6208834f0b26) (w 0x17fc16882e30b11 0x134025843f0cca 0x2ac37881990b2e 0x15542ca816b0822))) (q (q (w 0x164a0ccc1fd03be 0xd3c37a82d182aa 0xd3c3728198869f 0x2dc2c541998a7e) (w 0x141a1a7c4cd09d2 0x7ec0a68149030e 0xd34113418783fa 0x23c00a8238887f)) (q (w 0x560c681910126 0x1bba266c2350c4d 0xbcc11e41038206 0x40411380f489d3) (w 0x7c41a38506844f 0xd4a29fc1fd0d52 0x524283858983de 0x6642cc853f029a)))) (q (q (q (w 0xe41cf80208333 0xe6c2ba40398636 0x6660cc853f8a46 0xd022bac3750751) (w 0xfb41bd43418636 0x49c097836a86f7 0x86613782188b2b 0x9be28e818b04d5)) (q (w 0x4fa113c151044d 0x14bc15d45998c0e 0xf3c11b80f08577 0x6340d140f18c7a) (w 0x540d0452f8312 0x44200ac189019a 0xfb40da834902aa 0x18f61e684f88c0f))) (q (q (w 0x17a62f486550b81 0x172e2e583930b05 0xeca32ac10704b5 0x9b42c243b384f2) (w 0x199618783110582 0x1aa20bc2f1082d 0x13621dec3bd077e 0xefe332830f0582)) (q (w 0x19961c983890b01 0x130627b84c103a9 0xbf42eb85df03a9 0x15f20eac3bf0982) (w 0x16ca1dfc39b0732 0xcb42bd8455072e 0x512260c32b0422 0x43c11945d78d2e))))))))) (q (q (q (q (q (q (q (q (w 0xe541cc8000821f 0x140c2bb858305e2 0x10a420246978ac6 0x1b0600586c0880b) (w 0x86a24bc49703ad 0xe3c2c0421b8b72 0x2f40d145b98736 0x1bbe003800b0dcb)) (q (w 0x85410b83050c2d 0x15f40b1843e842f 0x11141cc85b90d96 0x26427341638736) (w 0x37c11843058aee 0xca419283fe81bf 0xca60b98496864b 0x3a1ffc68d0221))) (q (q (w 0xea2007c007001a 0x1bba21fc2350836 0x1b9230bc429091a 0xc242bb46e58182) (w 0x12a61bb84a88ddf 0x1b0400585bf067d 0x3422f46f18612 0x117237ac00b000e)) (q (w 0x1be60058007001a 0xed60b582790769 0x1bee2e782f10b39 0x1bf61b481290c61) (w 0xe9a37fc3d30815 0x49c36047018266 0x1232382c0fd0e07 0x7a4319820b02c2)))) (q (q (q (w 0x1c1e0f8807a8417 0x13b2384c445003d 0xe4c2d4470b8132 0x123400686ec8e1b) (w 0x7c40f785be8e1f 0x3440f780948e23 0x1c4e24686ec812b 0xc2418584290e1d)) (q (w 0x6240c983c28e1f 0x16fc38743c38852 0xd4e0f283528e1f 0x7fa30bc00d0c2d) (w 0x3cc0d347158366 0x10a403b81ff02ce 0x85c37847178366 0x7fc0fd812d03de))) (q (q (w 0xcbc37e42178612 0x161237ec6f10b7e 0x1ad401c86970582 0x139c265857d016e) (w 0x10a41cd83990b0e 0x15e201cc199003e 0x64c01c86978736 0xc2c18482170dfa)) (q (w 0x7ec096801f0e12 0x16e40ff816100fa 0x16e400f4039803e 0xde421f8666842f) (w 0x15404580ae887f 0x92418d80450646 0x4c43338233058e 0x12a437e83790252))))) (q (q (q (q (w 0x7140b281fd0bee 0x15618481bb0382 0x17dc0fe843f0de1 0x1bc419786308117) (w 0x154045815b0b7e 0xe438481bb0382 0x17dc3784039842e 0x5941a583530c12)) (q (w 0xd1c1a9808a80ab 0x16fc2f6405580aa 0xc241a9808b8de2 0x1540b0815b0647) (w 0x7ea01cc0390e12 0x85a02ac32303ce 0x62437e40398072 0x7fc0fd81a5025a))) (q (q (w 0x1c240d9842900ee 0x6cc38480550072 0x58438b40558072 0xe402a834b068e) (w 0x1560f3849a8073 0x1c4a191c15b03f1 0x71a21fc00d0b7e 0x16dc37c44a986ea)) (q (w 0x199e36086d08bdb 0x3a37cc1b103f5 0x7c424d400f899e 0x3f402e822a899f) (w 0x1760d880cd01e6 0xe2302c1b10c09 0x119c24646fd826a 0x7de0ac81f68e27)))) (q (q (q (w 0x18c2383c0d10e0d 0x1c1c225863186ea 0x123436447078bce 0x1b2238bc1ad07e6) (w 0x37a1f9c3f3035a 0xffa06fc0cd07ee 0x9c60da865904e2 0x4121ffc16d0cad)) (q (w 0x8ac1ac820f046e 0x4160da811102da 0x90e0d880cd0485 0x1a3a191c1f10645) (w 0x421acc00b000e 0x7bc349401183e2 0xf8400841818302 0x96a1f0c1f106fa))) (q (q (w 0x32c0b08657869a 0x90e12182708d1f 0x9c636f831d0945 0x8ac18ec193028d) (w 0x128e1fb83490d6a 0x334065815f0cf1 0x4442f9823082bf 0xcee07e833a8223)) (q (w 0x8ea277c4ef0de9 0x13442c783cd0582 0x8ee2e385c509e2 0x12920fbc1e703ed) (w 0x3a423b44d1808a 0x20c2fa44778dca 0x171e1c7845c89e3 0x7ec0ff80150c1d)))))) (q (q (q (q (q (w 0xe6c28245f380ee 0x2d401780510beb 0x193c2e3460f8162 0x183c1fb807d01da) (w 0xbc2f9854502be 0x4d403b80b1016a 0x1c040fe40ed8dfa 0x32438b415f82b6)) (q (w 0x3b2307c50d0362 0xfb437140ed8366 0x194e2d986528c9f 0x13421f0c0d107c1) (w 0xd5430344d18612 0xb1e2fb82c68c0f 0x5203dc0d100f5 0x6d41154015831a))) (q (q (w 0x9ae32c826a8cf3 0x17ea137c65904dd 0xfb402e45fb8616 0x6d4251824280bb) (w 0x1bf42f3424387da 0x11be019846e8947 0x8ea1f2c20f07c9 0x5840b2865d0732)) (q (w 0x7ec0ff81df03ca 0x128c0ca83010c12 0x4d437e842f0486 0x2d20cac0ed0c12) (w 0x22614e80b10112 0x10bc0ca83f9010e 0x19f20cac0ed0dfa 0x14642de84ef06e2)))) (q (q (q (w 0xd7211dc5b50bda 0x84c02b42438106 0x15e336828d052a 0x171a146c00b08ed) (w 0x59a14ac09b013e 0x4d43178295004a 0x59e0ca80ed0dfa 0x5c237824309f5)) (q (w 0x28c05980b10442 0x17741a2844c852b 0xb5403b84710d76 0x143416083cd04f2) (w 0x11742ff860b08a6 0x27c04d864308c2 0x13c4259862f012e 0x7fc02e8104868b))) (q (q (w 0x7dc1a283ed00de 0x1bf409a829502ce 0x1bf4217819501da 0x6c10441058366) (w 0x1bf404441678a9e 0x41404383f901da 0x3a404d860e8113 0x79c086827103b2)) (q (w 0x19d430a83f3036a 0xfe4043808902ee 0x75a044c0ed020a 0x123c097811d0416) (w 0x1b02074c1e907fe 0x123433340ed8256 0x6c40d68183020b 0x7ec0fe814701d2))))) (q (q (q (q (w 0x4d40f4863309be 0xaa2074c0890dfa 0x1dc029410d8132 0x602029c1ff057e) (w 0x2c40d0805f0542 0x3cc07d862100ee 0x3ee0fd81ef03fe 0x17b2095c1350cb5)) (q (w 0x7ec0f780fb071e 0x4ac1f080e90dfa 0x16d207dc1b30112 0x7fc0f78161072a) (w 0x1c1c0d981fb0646 0x22437e813501f6 0x5bc14640fb81d2 0x7c411880f30222))) (q (q (w 0x19640a381ff03de 0x3a407d81b507da 0x14a044c089026a 0x6b436e40538366) (w 0x132405b84e281d3 0x1bf4217808881f7 0x1441f186408113 0x2c405a802f07f2)) (q (w 0x179c2d34051810e 0xacc10e8578810f 0x16b42c5859b04f2 0x16ac2d7829500a6) (w 0x4ae0d985f280a7 0x16b42d883cd00a6 0x22409a80870b5e 0x884022860c80a7)))) (q (q (q (w 0x13b2043c4f10166 0x116c2cd82790a2a 0x21e2788087098a 0x182436c81ad00d9) (w 0x21c029812b0c0a 0x162c2d685b1079a 0x75a029c0890b5e 0xe3c2d5406d833a)) (q (w 0x2f432740878112 0x1c4c003800b001a 0x19641fe81e500ba 0x17609681b507da) (w 0xfb406680fd0cf1 0x64c303840a8257 0x5be0da83ed0312 0x5bc33c83490221))) (q (q (w 0x7fc02e812b010e 0x14c1f681b5028e 0x181436c4053826a 0x3a404480870c6a) (w 0x4cc1c3405380a6 0x14e217805280bb 0x21e2d5838d0af1 0x4461fb80e50045)) (q (w 0x4ae2aa82c10ab1 0x17642e183970b01 0x79c08a83868303 0x65610682c68307) (w 0x194c25d82c1075d 0x1b6411d865d0b7a 0x7940c1862b0bda 0x7fc0fd80eb029a))))))) (q (q (q (q (q (q (w 0x72400f844b0366 0x520c1c0530bce 0x6cc0fd81f300ee 0x60c38a81530292) (w 0x1b5a00ac053003e 0x181400f81550d52 0x4cc09485988307 0x34c0ad81fd003e)) (q (w 0x10bc02980150306 0xf3418b8414802b 0x6cc028801481a7 0x6760a481f8802b) (w 0x192206fc1b101bd 0xe4c2be41f785ea 0x7c02880528413 0xe2c2f640518366))) (q (q (w 0x3a40ff8653029a 0x6cc0288015086a 0x82e290813e80a7 0x174c2c982c10b55) (w 0x8760d88356841b 0x7fa095c12b0abd 0x12f40c14221829a 0x540298051026a)) (q (w 0x4e40eb40158bce 0x2d2028c68d0346 0x5d405f40538092 0x7720c1c1db03b2) (w 0x23a11dc11502ea 0x1ea11cc0930472 0x1ee31886850252 0x544138c0db027d)))) (q (q (q (w 0xa561bc836e851b 0xaa634281290c61 0x1020c1c24d0305 0x10742664041879a) (w 0x82610485c0849b 0x8241c883970afd 0x19c03483c88413 0x59e00281668567)) (q (w 0x2a17ac11303b9 0x1a6218bc64d0c46 0x1e40294323888e 0x5e60408178868b) (w 0xd7604d809f08b9 0x2ca181c3030789 0xdd4367436f8d06 0x19941c685c88723))) (q (q (w 0x5e61f88178875f 0xf8e2ce83930aed 0x15fa1f9c6c5074d 0xfde33283af875e) (w 0xfe60e186a50a2d 0x15e2110c1c10441 0xdd411a43ff8e1a 0x167c1c68576846b)) (q (w 0x105606586568817 0x156a1a2c30b0689 0xc6220ec5530726 0xe0419043198822) (w 0xc860f4864702aa 0x1732078c0f901e1 0x173a1c0c5850726 0xdca223c5870726))))) (q (q (q (q (w 0x16a0fbc1f70886 0x7a02dc1cd0886 0xfa437b41cd82aa 0x110e00c80ee87d3) (w 0x70e0e181bd06ad 0x1f20b3c01702cd 0x86a0b2c1650d7a 0x14ca229c1c10376)) (q (w 0xe342e8446f8736 0x11be237858288ef 0x1872247c04b05b9 0x1840ee44a38012) (w 0x5d40d284bb82ea 0x175c00544bd8852 0x1192264c1130986 0x94c12443238646))) (q (q (w 0x2c003845084a7 0x1146255817e8017 0xf1c1e285370605 0x49409181ce8607) (w 0x4960b584628247 0x1b3a12cc37504b1 0xce2128c36704a2 0xf1219cc455045a)) (q (w 0xd9e21481930312 0x7e21e3c1b10d39 0x3ac21483c700a2 0x7fa028c0d503ca) (w 0x4540aa84070a1e 0xe8c19a813e81ab 0xcd431685068747 0x454375813f07b6)))) (q (q (q (w 0x118e1a3867a88ab 0x7c0a987150331 0x11962c581990112 0xd2c28344ab86a6) (w 0xd3c23280550956 0xd3e178830e80ab 0x46a232c34d0755 0x524203411b831a)) (q (w 0x1bfa255c10703ce 0x6c11244cd837a 0x7940f385068037 0x138e1c48590844b) (w 0xa5c03482e50515 0x5cc1e181d90792 0xb9601c86d2852f 0xf26099812f0d41))) (q (q (w 0x141c06e833b07b5 0xb9408a864b0792 0x138c18d86d3052e 0x7e2172c19907de) (w 0xe2c2c7433b8382 0x110c09f42e585ca 0x7940eb438b8282 0xe3c291444382e6)) (q (w 0x13c617982d6871f 0x8941c386bf0895 0x13ee255811503d2 0xb9427d818703ad) (w 0xe3c1ce84e3022a 0xc842c941878332 0x164a172c199030e 0x101a155c1870556)))))) (q (q (q (q (q (w 0x6641cf8321844a 0xaaa1c7c1870b26 0xb8405242ab8672 0x17fc124825700d2) (w 0x101c00c86830312 0xdb41d086870c8a 0x10a408a836904aa 0x2960c382d08033)) (q (w 0xe3c15580190755 0xda405283db0a0e 0x164c0cc829f022a 0x1aac12d4019830e) (w 0x8940fe4189874e 0x164c0aa83db0332 0x1aa42834249830e 0x92408380a5082a))) (q (q (w 0x61c2c981990032 0x1b1412d401985ca 0xff408a8107032a 0x12b40ff424982aa) (w 0x924155c1550716 0xb940c385930332 0x8940fc42498032 0x45408385310386)) (q (w 0x165c15581550b1a 0x61c2c981990492 0xc8200cc01905ca 0x112c22a80cd014a) (w 0x35c08a81870b26 0x6629f81990032 0x7a428381610675 0x7e60c385930332)))) (q (q (q (w 0x61c2c986090331 0xc0c0bd82de8493 0x12c401a8375023a 0xf5c36881eb0922) (w 0x7a412481f902e6 0x640c3859309ba 0x58436240358332 0x6640c38593044a)) (q (w 0x43a0bdc1fd023b 0xe542c785910636 0xc6c14b41eb8732 0xe642c7866f0da6) (w 0x56c2838173092e 0x164c00c83ad026a 0x3f408e8199030e 0x164c0bd81cd02f6))) (q (q (w 0xca428340fd830e 0x164c0b0815b044a 0x2940cc8019030e 0x19bc18d8020823b) (w 0xeb40b083990b1e 0x3f40c385930032 0x8608e80a50a46 0x164c00c81eb0331)) (q (w 0xc6c19c40a5830e 0x19bc1d580a504b6 0x841cc858f075a 0x164c00c803501fa) (w 0x19540c44019830e 0x2942c680d4814b 0x164c010803501fa 0x66400c8523030e))))) (q (q (q (q (w 0x50c358801a8033 0x6e1ab85350ca2 0x1c0a010c1bb0c8d 0xd60fe81fb01f2) (w 0x2961f780d70679 0x3ba06bc09909e1 0x187a07cc1450bae 0xb8c1578603094a)) (q (w 0x151a07ec1350852 0x14f41bf811d872e 0x98423d830c8287 0xbcc27482fb08da) (w 0x51613c809709c2 0x51431b82770161 0x50c2a1853d0852 0x18da07ec0fd0a82))) (q (q (w 0x14e415784ff060e 0x47207ec42901fa 0x3f429e801907ea 0x15341f7811c81fb) (w 0xcfa07ec0fd0a7a 0x7942f6411d8636 0x60a0a1c1e701b6 0x38c1ae814301c6)) (q (w 0x12b409685ec81c7 0x520a1c18d027e 0x6a20a2c42907da 0x872036c1a100da) (w 0xa1c00a82bb0956 0x16dc071816d02ea 0x1b2070c0e301c2 0x38c07081a10286)))) (q (q (q (w 0x6bc0db85ec80db 0x3840d0806d020e 0xd7417a406d81c6 0x1b403f808308ba) (w 0x67c143813e80ff 0x12ec2db807f02da 0x44c121407f80da 0x142036c06d00fe)) (q (w 0x79c0cd4051835a 0x1fe0758149020e 0x178a041c3ef094d 0x38608a814101e6) (w 0x6e41aa83ed0455 0x69c35d826e81c7 0xfb424681b901c6 0x38e03b816d02ee))) (q (q (w 0x123203fc07f0071 0x5b40f486330df2 0x17dc33d414380fe 0x74c01c8155051a) (w 0x16d41b880d282eb 0x1c4c08883870b66 0x123428c821b0b7e 0x9c2069c1690852)) (q (w 0x5dc03680d3029a 0x74c0ba803902da 0x50c03f81fb03be 0x34e08a836880db) (w 0x38a036c1b300d9 0x1b41fe81b508ce 0x1b6214807f0286 0xe402880db0c2d)))))))) (q (q (q (q (q (q (q (w 0xff423380518c7e 0x6d4036864f0852 0x10a402881a280ff 0x6542f4405180da) (w 0x18425e823b0272 0x27c0ee4061819e 0x68c03080bd0226 0x18fc2028429034a)) (q (w 0x1abc198832f0922 0x1442d280890a56 0x17da028c07f00da 0x6cc028406182aa) (w 0x6cc21a861680a3 0x1b631983c701d2 0x12841e082db014d 0x6c415d407f8852))) (q (q (w 0x185a067c14d01b6 0x16da071c35703ea 0x7bc0718061071a 0x33c071857b03e2) (w 0x18603681f103de 0x1dc0fd85e10c21 0x18402884290366 0x1b60a481fe80c3)) (q (w 0x1de07980f10461 0x292030c0610071 0x19441ed833d06ca 0x2960e380dd069a) (w 0x1c4c21a842f04dd 0x186c21c80db0316 0xff40a281a7034a 0x1b2067c015036a)))) (q (q (q (w 0x1b2a036c015036a 0x6d406d835b063a 0x51a036c06d002a 0x51432c82870a5e) (w 0x543278063036a 0x540da806d03fe 0x2242bc406d819e 0x462036c06d003e)) (q (w 0xfa4266864f046e 0x1b2a044c3ed02e2 0x51c0ff816f02b6 0x1b400a81b50c0a) (w 0x144215406d80c2 0x6d41f6806480a3 0x33e06881ec80cb 0x3b2071c2c10b99))) (q (q (w 0x134423c40ed865e 0x5e2078c2e30a8a 0x104c03f41138616 0x426084848e80ff) (w 0x34a08cc429052d 0x27c26441398792 0xde42f782dc8287 0x12c0a141458216)) (q (w 0x7040dd80068287 0x56030801482d3 0x7f2030c1ef0445 0x4120b6c1490d2a) (w 0x1da082c1e90c66 0x33400a81b507da 0xd441e780de80ef 0x68a06fc015036a))))) (q (q (q (q (w 0xff4233871306b2 0x5c600a83ed036a 0x5203bc0df00ed 0x7c40a340df80ca) (w 0x5403b80e902e2 0x541f680510e2a 0x7c1cd806c80a3 0x54072806480db)) (q (w 0x5c4075861080cb 0x14400a81b50112 0x1b403280df01b6 0x1dc18e826a80ef) (w 0x6d41f6851d00a2 0x1b406f801500ca 0x5c40b7814680a3 0x5438a815b02c2))) (q (q (w 0x5540ff401580a2 0x22c1a682fe80a3 0x5f42074065853e 0x42c09c84bf023a) (w 0xc6c032808b0222 0xea41c2836a80db 0xde408581450296 0x226356814080ef)) (q (w 0x9441d487050749 0xe2a06dc25506ee 0x36c1c840df8216 0x396116827281b7) (w 0x161a074c29b07cd 0xbb2075c57705e2 0x62088c2eb0906 0x4c05a4139802a)))) (q (q (q (w 0xdec035401380ea 0x9a417b406b87a6 0x1a620a0c30f0626 0x7da0a2c23d0862) (w 0x6c1d5414782d6 0x7c1a682ff02a2 0x32c06684450412 0x5460b084648037)) (q (w 0x16d200dc01b07ed 0x1b2c045816f8726 0xea41d183688117 0x5cc01a4171874e) (w 0xd1a0bac1d903b6 0xc6c159417782c2 0x5ee1c5803882f3 0xec157807104c9))) (q (q (w 0x95a0bec0530dd2 0x1adc1c841838bd6 0x1341ee418786ea 0xa6414980908313) (w 0x13d41c684e68123 0xaf407380f68317 0x6361c984e681ef 0x122a02ec05d06d1)) (q (w 0x2ba0ccc3590b7e 0x1d602680750a22 0xfbc0bc867f0151 0xc2c20f41798636) (w 0x224221844a8337 0x45434381550c9a 0x67e23181fc8113 0x1a820d0c1bb06ad)))))) (q (q (q (q (q (w 0x17608a805d0d5a 0x178a0d1c45303fd 0x10aa00ec01d002e 0x12520d2c29f066e) (w 0xd8405c8327087a 0x10640908029007e 0x9343444029815a 0x2b611a8258807f)) (q (w 0x17442e2837902e1 0x172c1c683970216 0x160a05cc46f0b06 0x52c05c410b871a) (w 0x2e6237810b0ba2 0x2e423781550345 0x14a205cc58308ee 0x2b42ba410b8692))) (q (q (w 0x11a408181ca815b 0x40e0b584410866 0x972090c1e903f9 0x524082844307ae) (w 0x7a40908155029a 0x5340c781048243 0x4160f481fd02aa 0x4840828107019d)) (q (w 0xd40674105802a 0x3440f48633002a 0xb3436385ea819f 0x75c210803707aa) (w 0x71409782a10146 0x7f426f8175006a 0x7a4319861303f6 0x41401c80cf01a2)))) (q (q (q (w 0x2e201ac1e90632 0xf5c04a40378da6 0x2640f18144812b 0x4162fc8034819f) (w 0x7f2083c2290a59 0xedc05c412182aa 0x84c1cf86ce825f 0x20c1de828b01ee)) (q (w 0x102407386ed085a 0xc6c1858429000a 0x43c1a6843e81cf 0xc6c18581190852) (w 0x3ce079846481ef 0x2e20a2c14b0cd1 0xfc405c414b8c96 0x5ce0b980b882e3))) (q (q (w 0x2e20bac3d70171 0xc6c05c418f878a 0x69e1dd80b88347 0xa3a0d4c3b90171) (w 0xa2405c41ad875a 0x6c61f780b8835f 0x112a0d9c3ad07f5 0xf7c05c41b5875a)) (q (w 0x29e05380b8836f 0x8ba021c3ad0085 0xeb426b41b9875a 0x74e1e180b8838f) (w 0xf820ecc70f0171 0xeb403d41db875a 0x59e1d6816680f7 0x2e20eec4130171))))) (q (q (q (q (w 0xeb402b41138226 0x7a621f80b880af 0x5fa0f5c3ad08a1 0xfa405c417f875a) (w 0x46608c80b883db 0x2e208ec11d0171 0xd9c05c40838106 0x1fe03f80b883ef)) (q (w 0x2e2088c3ad0221 0x1ac05c406180c2 0x1b603680b880d7 0x2e20bcc1790171) (w 0x60c05c41f98daa 0x84e1a080b88307 0x2e204ac0950171 0x3dc05c40e781ce))) (q (q (w 0x3de026819a8173 0x30c0aa86d100b9 0x26c04f83d90182 0x6d40c140c1822a) (w 0xcac2df81430d7e 0x454060827f0956 0x17419780d48287 0x30434d814301a6)) (q (w 0x19aa069c0f7022a 0xe4c23c40d58196 0x3dc04f850501a6 0x3e2069c6010136) (w 0x3de001804b022e 0x7a07cc1ab0ced 0x18a410f4117872a 0x15741c685528287)))) (q (q (q (w 0x3740a782b68437 0x7ec0f78280829f 0x876267830103fe 0x874111c27d098d) (w 0x5b4005421d89c2 0xd2c0a980490d52 0xb3c2a542258072 0xc040ff807d02a6)) (q (w 0x92c28d407d82b2 0x4a4122854b0076 0x1f40ff81fd0602 0x16201dc4e10446) (w 0x1fa02cc1ff011a 0x1c2c2cd407d8346 0x2360aa80ac80ff 0x2c40598033090d))) (q (q (w 0xce17183090222 0xd42ac809700fe 0xabc34b852680ff 0xce184803308b6) (w 0x440e081bb0db1 0xd8c1e581fb0b52 0x7441d983b503be 0x11c4219849d0d32)) (q (w 0x166c13c823d08ea 0x15640b5807f0066 0x8741778055006a 0x1982008c4ed002a) (w 0x6ec36c850b03b6 0xce20881c1038a 0x7bc36c82a10705 0xcc0fd81ff03e2))))))) (q (q (q (q (q (q (w 0x4418580790162 0x3c05b84ee8023 0x8840b08216801f 0x7fc0f881ef001e) (w 0x196a019c01103f6 0x3c31a862503b6 0xcc0e081c50376 0x12ac04540118022)) (q (w 0x154a019c22106a6 0x139c29e8587019e 0x156a03fc2790726 0x173c2798549019e) (w 0xcc1f1827900fe 0x5400c84b30072 0xc4203fc3090616 0x16c426d85df016e))) (q (q (w 0x131c1c68028819f 0x1a640e7803b0a7a 0x11ec25a80cf03c6 0x11d423684370866) (w 0x33e13c823d0132 0x1440aa80770341 0x1de18485f10072 0x33e00a80cf0315)) (q (w 0x33c2cf838d0ddd 0x17c411280770436 0x88409a803300fe 0xc2c00c84b30072) (w 0xe200cc309002a 0x53401c40338c4a 0x88400f40778a2e 0x130400d84a90b72)))) (q (q (q (w 0x6c2c4808a8037 0x6418484290066 0x1b0c10f40198616 0x11c4236861908f6) (w 0x98c0a182e88037 0x9e400d82d304be 0x27c0dc403385e2 0x9e400d82d480ff)) (q (w 0x22e1c985048037 0x18da067c09b08f2 0xabc0674143813e 0x33e00c80b30286) (w 0x2d4067801d0181 0x1a3a00ec0190166 0x17dc090867b0d7e 0xe342f640c182aa))) (q (q (w 0x79406083470d96 0x1741c485b4819f 0x33c0a685bf0bda 0xd601a80c103ca) (w 0x17600a81eb03f5 0xd402e813b03f9 0x140200ec01f003a 0x15ea01ac09d0142)) (q (w 0x1b8202ec5b7071a 0xe942fb82150422 0x176197832d00ba 0x58406a83770d65) (w 0x174313409d8202 0x3602e800c8183 0xa12003c05d000d 0x1741ab40cf80ba))))) (q (q (q (q (w 0x40602e86c081ab 0x762090c05d0de1 0x17418b413b80ba 0x56602e82188287) (w 0x7a2005c05d0015 0x1740e141a180ba 0x76602e83588387 0x36a0b4c05d02d1)) (q (w 0x1740cf40db80ba 0x66602e8198833f 0xfa044c05d0111 0x17405c403f80ba) (w 0x2b602e80ac8173 0x2320edc05d0449 0x3d406a405d80ba 0x3ba046c6a903fe))) (q (q (w 0x5426e85310216 0x814103829081eb 0x7a61c985628217 0x7ae10282070d15) (w 0x48419c80f30105 0xdc18481190172 0x15b40d1810f0362 0xc2c01b408383d2)) (q (w 0x26427240838106 0x1ac2b882c105b2 0x1ae10282030402 0x1ac032839b0a3d) (w 0xc242b185690ace 0x15443738565006e 0x15b40d881a30106 0xd24062406583d2)))) (q (q (q (w 0x15a4160857107d6 0x81410082a7057e 0x1940f5849f08d6 0x1ac373856480d7) (w 0x19400c810480d7 0x15a2035c06b0aa2 0x127c23582a70582 0x159403585730216)) (q (w 0x80403785f90ae2 0x1960328019040a 0x1942b583970ac5 0x1941c6856e80cb) (w 0x5429d40658ac6 0x5641d4406580ca 0x214040860a80d7 0x130c13f800a8107))) (q (q (w 0x402005c11501c2 0x32c06f40858252 0x641cb85c28173 0x61c29240c58b02) (w 0xbf40f180408197 0x32e06580da81bf 0x36e17185e50b55 0xafc10681c50125)) (q (w 0x6040bc83f681e7 0x167c15280f30036 0x6e2c085ab012e 0x6c2c985f90301) (w 0x141ae805f00e2 0x36e06d863905c6 0x120406b825f0621 0x3ce34c844908e6)))))) (q (q (q (q (q (w 0x1794185801b0b25 0x1402f835d0b56 0x6e06d807105c6 0x2ba080c0190301) (w 0xfdc109811d027a 0xe400d80c50302 0x1c406d84290616 0x161718009000a)) (q (w 0x200dc06508b1 0x1940a0400180ca 0x2be1f5819880cb 0x82a062c1b10425) (w 0x6940a240db823e 0x1b60d8806c820b 0xa6404886b90125 0x1ab409f40918526))) (q (q (w 0x78409184188217 0x46601b83be821f 0x117208ec0490995 0x100208fc505071a) (w 0x5ac0e383b10972 0x48611983150346 0x45c1c9811d02d9 0x18d426c812109a6)) (q (w 0x7f4094815f0686 0x4dc00f411d82b6 0x10cc08184690396 0xf3420084af0882) (w 0x634279814b02d6 0x47405b84f709f2 0x77c0998129058e 0x18240fe834301f6)))) (q (q (q (w 0x3c31a815b02be 0xec0d581bb038a 0x132a08ec177002a 0x7c1cd84e7016e) (w 0x132a08ec11d00a2 0x48608e84d5071a 0x47409080b70315 0xd1c0e08382823b)) (q (w 0x1a02fc05f001a 0xbc0278169004a 0x184c18585fd0bf6 0x460ee85890022) (w 0x17c05486db08b5 0x440698625055e 0x17f42fd802f00f2 0x7a008c5890616))) (q (q (w 0x4402984cf02c6 0x4618580790b12 0x14c012c119003d 0x92090c0790616) (w 0x9618585fb009a 0x17c063800f0c19 0x4842fe85fb005e 0x3e012830b00f2)) (q (w 0x44c16580e9031d 0x3c06481af00ce 0x17f42fd802f004a 0x3e18581710022) (w 0x23c1648013004d 0x1aa40fd81910126 0x33403c85fb0616 0x3e00780138376))))) (q (q (q (q (w 0xe6400f80d30c21 0x17c35183f5089a 0x1e40fd81ff025a 0xc2c2fe85fb005e) (w 0x4fc1cc801e804b 0x1412013c0bf03ea 0x5240aa810b02de 0x9c0fe8399003e)) (q (w 0x70407780bf089a 0x5242ed4027802a 0x176a02fc1fd02b6 0x4cc094813f058e) (w 0x9c006805f03ea 0xbc1fa831f01de 0x70418585fd0bf6 0x440098025038a))) (q (q (w 0x5642dc4027802a 0x16600f804f00b2 0x36409280fb0989 0x4c402c8345027e) (w 0xbc0ef81f50252 0xa740d580970bf6 0x4c01281c1001a 0xae400a803b001e)) (q (w 0x17f4034807900e6 0x166008830b004e 0x7f424d8149009d 0x17ec017800d00b2) (w 0x4c01281c10bfa 0x2a2006c30b0022 0x183202cc0bf02fe 0x5ac0f1805b05fa)))) (q (q (q (w 0x117c02c80a3006a 0x714230860b012e 0x440078013004a 0xbc00680150076) (w 0x16618585fd0bf6 0xafc20b86710805 0x1e418582b90c1a 0x14c2fa801e80bf)) (q (w 0x17c0d6820f0122 0xbc03c830b0a12 0x28c24c405f879a 0x32402c81df00be) (w 0x9c006860b08c2 0xbc01281ab038a 0x4418585fd0bf6 0xefa006c013001e))) (q (q (w 0x13400f86a307ea 0x3c2006c00d0bf6 0x5941d7400f8612 0x11405980b5005a) (w 0x4627980b709a6 0x11e403880530e11 0x2dc26985450022 0x2dc26981db09e6)) (q (w 0x1c4054401189e6 0x54c029819f0946 0x3c0ed87090dd2 0x162431a85b4801f) (w 0x78c081401382ee 0x55424284f30356 0x7c0fc831300a2 0x15fc222820904da)))))))))) (q (q (q (w 0x134c00a85490022 0x12c0a14025801e 0x14403a81bb08f2 0x724012870902ee) (w 0xc9c2278492804b 0x43c015824f0482 0x25c0f1827b01ae 0xe41cd80b109e6)) (q (w 0x3c2698011003e 0x9e171859d00e2 0x78c04c8029039d 0x12dc013813509e6) (w 0x11f421b843308da 0x1bec1a7848508f6 0xe7401282e30b3a 0x173c00784d30022))) (w 0x7c3af0026 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,156547503123621811077211596800599508926496),(2,16107331696),(3,98967590600839),(5,1058448728514576526),(6,1761313),(7,1053900593431248955),(8,128649974784033),(10,183),(12,15503974515),(13,1837523629186318408),(14,8523359635189950996526),(15,1425454),(16,132503769096367),(17,74962477695182193261084838),(25,37783175050993312446734415),(26,986390583378493498),(27,15503966322),(28,1826990),(29,12214255649),(30,8523395679932774531207),(31,76473561187229983072297136),(32,309521584070576447957808676896),(33,6899902032168378056819),(40,16174743727),(42,14362001441),(43,579423041849184339849221587059),(45,309521584070553912365539541018),(46,1139543212648005807),(48,139102986346610),(50,1010265462141132823407404638240),(53,1085497266796888209),(54,5030619483347772706353516765315186),(55,16711999710),(58,119859251110023),(59,16711934121),(61,626472622171607639805522198643),(62,9003069580891253350514),(63,842273197621600371),(65,1135025313731919996),(66,103915929821352),(67,1966176),(68,9298217485518434066574),(69,80273610948715),(70,1053944579198673068),(74,1139542662825025650),(78,1135039611007344809),(82,8892371083905390207145),(83,74357940935341041421811826),(85,2039984),(86,1139543212648005808),(87,9187564043223227007144),(92,8671005642625155195053),(93,194620672491619),(94,91819019944070),(95,94018043199622),(96,139103053766856),(97,124804368777350),(98,8671010163816297185394),(101,1139543212648317146),(103,98967926202503),(105,14429937839),(106,810744701695393960),(109,8633913992795529773191),(111,309521584070576445756839034909),(112,1058448728514699406),(113,9150638961153368858711),(114,114912656941200),(115,4766938252561950457015919296176242),(117,1135026959375114318),(118,130304208887976),(121,156546007539287597799713708712786114355226),(122,75264524655593275434262662),(123,1058472368484507787),(124,132502895697977),(125,837748702038147105),(126,135801901277238),(127,36574286124867380446691360),(128,16107954291),(129,1072109273214080734491128037431),(130,8892389116448928555181),(131,1139543212648005813),(132,132502896615563),(134,29319808829438023770046493),(135,114859537981668596111482906),(136,67103463626397585247453299),(139,1425515),(140,14899101743),(141,1121531562716274869),(142,9664471073),(143,131951194357894),(149,1117010367815032890),(151,135806129561714),(156,1753174),(157,1004401684494221426),(163,37783396492986988307603485),(167,127005338443921),(168,132506654998697),(174,1139539913509396685),(175,16175136941),(179,74357129242571347149774963),(180,12416548999),(182,11745468558),(185,102816485367922),(186,139104664068210),(187,1974441),(189,8486506676690668044456),(190,132506050748561),(192,1966310),(193,71031291772857637833588850),(194,138555110105300),(196,127005405601927),(202,623996742093032377854448730280),(203,16174940333),(205,14429569159),(206,103366442475693),(207,12550799535),(208,74356981650585119456821362),(209,129208120270962),(211,134705409581170),(212,134705409843314),(217,9150697576126098096243),(218,15436898419),(219,1139540462795399282),(220,6899902034917157068915),(223,14899396747),(225,1121498023853416620),(230,16174686254),(233,1017936124017287282),(234,106394770402072395923513376),(236,98967590600871),(237,1826961),(246,136903694655602),(251,1004418178309595250),(260,1917158),(261,8633913992795529773222),(269,16107651130),(272,1433769),(275,9335137971074227364009),(282,1139543212648112304),(284,6789158506335818612870),(297,121510666264714),(299,1058448728716075162),(314,96218408689806),(321,129204361674891),(330,9150670557278186627245),(337,132502896591014),(340,76473450479738993235148974),(341,1085493966248730794),(342,122057535963271),(343,14899601543),(344,119861331779735),(346,16174776465),(354,12987052816778052313120),(355,9150670557827942449320),(369,1794195),(386,119852002402331),(401,287236849089221411937397956634),(402,206716307021912),(415,1058470171877130378),(419,1441961),(425,1532085),(439,1058470172145434763),(441,11585118278274758623261),(448,16644915320),(451,9298240006267967209642),(479,1884207),(488,1589834447854518322),(492,792729753094414482),(497,15705260122),(498,14295900304),(505,132506990280873),(507,1966314),(508,136905708208297),(511,1917024),(517,16107913306),(525,114912589840528),(526,15704997946),(529,96768768532615),(537,3547451),(541,8191345281051921670291),(547,16913350780),(555,981902926401323098),(566,3383643),(572,1053922586415644778),(593,96768768565387),(596,1139543212648358057),(597,12550791341),(601,16913219677),(603,3416445),(610,85221144526906),(622,16980582641),(638,8670987648018593210506),(640,837749804301860922),(642,80273610948686),(649,15705268371),(662,1139544862318485692),(674,14899355783),(698,1139543212648169648),(714,129206173704365),(730,1053941280395296874),(732,1966127),(735,124806650757288),(746,1135004421198839854),(750,3449209),(764,15503966423),(765,1761422),(766,14899929242),(772,16174768301),(786,16979976365),(792,76473450479738993033724076),(794,16980517037),(795,122057535996043),(797,14899699859),(798,1134973634403524636),(815,122060488958091),(817,15704899680),(825,1135043453391888462),(831,129207784136843),(832,1085497266260017296),(834,1139543212648317098),(836,1139544862318485724),(840,846777896760860839),(847,4990022473770180763946396444442762),(851,135254427492562),(852,1482928),(870,16712081577),(889,15089914059146635075594),(900,1917102),(904,139103456174248)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2571206,get4 s2571206 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2571206 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x10341fc81930b69 0x38c2c8401383f6 0x11e2012c3f507d6 0x17f401e802f00d2) (w 0xc2c2fd80790d4e 0x7ec0968012804f 0xb042e681c50156 0xafc01280270b22)) (q (w 0x1c22007c00f0412 0x33c0cf4013855e 0x156c009803906a6 0x5342da4013801e) (w 0xe41a984ab033e 0x27c31b8708804b 0x4c012863b08f2 0x7a007c00f0ab6))) (q (q (w 0x2c00f401381c2 0x540a480b88017 0x4ac0198560804b 0x9e09c85570aa6) (w 0x36c10580f50329 0x34401081ef02f6 0xe40aa8015019a 0xb1c0e2819c8053)) (q (w 0x5ec06a80ed0252 0xae01c8155002a 0x6ec00c80510301 0xd1c015402d8072) (w 0x64016803902aa 0xac0c040198202 0x1840ba807c8057 0x8a016c019012a)))) (q (q (q (w 0x68c0e983870d22 0x34406680190852 0x74a011c02d0376 0xa40bd82c706ca) (w 0xe400c81550042 0x312010c0cd002a 0xc2c03680e701ba 0x8c1fb40298032)) (q (w 0x8e01c81bb00a2 0xf9419a8185014d 0xc2c214819702be 0x4a409f86250032) (w 0xfdc01c814903fa 0x76c011813b0052 0xe411080150032 0x8c01081808047))) (q (q (w 0xe411080230056 0x8e0ab806a8043 0x7dc0c882b10471 0x7ec0a481a103da) (w 0x76c0e280ab00ea 0xc2c214802100ee 0x682010c0390032 0x84255822106a6)) (q (w 0xe400c830b0852 0xc942dd40198612 0x99c17c83108043 0x6c16180648053) (w 0xaa200dc029058a 0xdd434484250352 0x1ac060841b05ce 0xdd40db82350aea))))) (q (q (q (q (w 0x49c05640298032 0xae15486850c62 0xb61ba815d0d01 0x122400d80bb07a1) (w 0xbe0a384ec8037 0x4608b80110cc5 0x3fa019c00f0b51 0xb201cc04101f2)) (q (w 0x174011803f025e 0xdd40db81550856 0x89c06a40238032 0x1ec0aa81ff0d52) (w 0xb04000402d89ba 0xb631a802c8003 0xf635481f303f9 0x7a01fc02502aa))) (q (q (w 0x6d4016803f077e 0x5540e181fe807f 0xfc0c04025804a 0x6433f836e807f) (w 0x11602482748083 0x12e03c8019037d 0x6405882ad0069 0xb8c157811e80a3)) (q (w 0x16600c865e80a7 0x642dc801f00a6 0x1c4408385be80a7 0xb631a84a9005a) (w 0x2405082470221 0xd421d40098032 0x14417784230a02 0xf3400f803902aa)))) (q (q (q (w 0x15842af812b0736 0x7a01ac0190aa6 0x2fc05e839b0546 0x17617180518a0a) (w 0x37a02fc019055d 0x161c2c284e70582 0x17402f801f0736 0x4e40378009006a)) (q (w 0xfc029802d0bf2 0x53c07240358032 0x3540a8809d014a 0x4140aa81ff0d52) (w 0xd42bc839b003e 0x6401f8053005a 0xb0408684e6806b 0x9e4002838d0b0a))) (q (q (w 0x13405480b2800b 0x642dc801f023e 0x10419b828280a7 0x16e400f800500a6) (w 0x86c09c842b0816 0x21c00c85f900de 0x640b3819a800b 0xd4002803e8083)) (q (w 0xafc251869e800b 0x55401c85fd00f2 0xe6c17883cd003e 0x155c2a985610abe) (w 0x78c02d40398032 0x2c404b84b309d6 0x642d085a308ae 0x7f40ef80f280a7)))))) (q (q (q (q (q (w 0x2c42ea809709f2 0x642c380830736 0x6c1cd86f280b7 0x13dc31e84e7047e) (w 0x74416b810f0042 0x11b425b85dd06e6 0x11ec23e847f0866 0x5ac02d830f090a)) (q (w 0x1a415c82bf0966 0x14404080b1012e 0x640b5839d00a6 0xfd402080390096) (w 0xfc016833306be 0x62200dc035000a 0x3ac000402182aa 0x628185770b0a))) (q (q (w 0x40c242817d03a9 0x7fc0fe81ab03be 0x41cd801f02aa 0xd7c00d8139004e) (w 0x1401680350666 0x7ea000c019007e 0x57c05781bd0236 0x6e1f586cd0692)) (q (w 0x166c2d8802f0b5d 0x6c0008559004f 0xfc01a8005005a 0xaaa002c3f70003) (w 0x2140fe4035802a 0xd60aa80350d52 0xf8a01cc1550119 0x144223814705c6)))) (q (q (q (w 0xe4084863509ce 0xe4c08b83810042 0xcc104801b083a 0x14b2000c0050002) (w 0xac09781610e22 0xfca002c0230052 0x4bc296871102c2 0x10ac1ba80050196)) (q (w 0x5dc01a40058032 0x401b81808037 0x6c00f40238032 0x401180370232) (w 0xe6c00f40018032 0x6400a842b01fa 0x600080150a7a 0x2c200dc0190855))) (q (q (w 0x6405940238032 0xae00c863a8053 0xda019c01900dd 0x642a240358032) (w 0xe600c8056806f 0x7a00cc0190231 0x45400f403f82a6 0x12e026801e8083)) (q (w 0x7a026c135009d 0x52400f40498092 0x14e0dc801e809f 0x7a02bc3d9003d) (w 0xa5400f405b89fa 0x18612b801e80bf 0x7a032c16d003d 0x22400f40678306))))) (q (q (q (q (w 0x1ae0a7801e80d3 0x7a036c0f7003d 0x1fc00f406f81a6 0x4609a801080e3) (w 0x7a022c045003d 0x8400f4025804a 0x7e02c801e8043 0x1202ac00d00a9)) (q (w 0x3400a801b0366 0xf2002c1810002 0x6041df81cd00be 0x940c04005800a) (w 0x1610483bf000a 0x114354806503b1 0x6e035803f0092 0x21a012c0fb0ab1))) (q (q (w 0x6c08e8035005a 0x17201ec001000a 0x47400f80870042 0x7e00080050036) (w 0x16c400f802f0b35 0xd408e85af007a 0x4002801b004a 0x47200fc0050066)) (q (w 0x1400f83ff0036 0xdc028401b8002 0x16e42bc811d05c6 0x400680090736) (w 0x2600280350036 0xc8a006c5b90035 0x77c18285770ce6 0x474013401f856a)))) (q (q (q (w 0x340168553003e 0x402a80090736 0x2600280350036 0x4400480330009) (w 0x2002c0010036 0x600a80050076 0x5cc00040058392 0x360f280008013)) (q (w 0x2008c0410001 0x27c000401b8146 0x8604d8000803f 0x2012c1d70001) (w 0xac000402783ce 0xb630480008057 0x1312017c0530001 0x16c0004005800a))) (q (q (w 0xde03080008067 0x2009c0130001 0x19c000403b8086 0xfe0348000807b) (w 0x2020c06f0001 0x74000404380e2 0x60058000803b 0xca005c67f0065)) (q (w 0xbe0da800b005e 0xdc01d80630045 0xe2019c01b0022 0x6c02180330a26) (w 0xbc10440338082 0x12c000402f8066 0x824000c06d007a 0x109a019c02f0036))))))) (q (q (q (w 0x16fc1be859504a6 0x1c440128009034e 0x30c0258013007e 0x401080570016) (w 0xcc017801100da 0x7c04540018412 0x5400040098042 0x7f2005c0350003)) (q (w 0x2c00e804f004e 0x7ea000c0410002 0x2fc01d400b801a 0x8c00b804c801b) (w 0xc401440118052 0xac00a800d0076 0x440238028801b 0xe000800d0006))) (q (w 0x30c004833f001d 0x8400f8005017e 0x2a001c0030036 0x5dc016800702d2) (w 0xe00080030b72 0x180190001 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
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
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h76 h78 h79 h95 h96 h97 h103 h112 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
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
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2571206 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u34 (R u1 Z1663 1) 34),(R (R Z3093 u59 59) u64 64),(R (R u1 Z18 1) u2 2)⟩,⟨(R u79 Z551 79),Z2093,Z3762,(R u79 Z551 79)⟩,⟨(R u82 Z1011 82),Z2361,Z3986,(R u82 Z1011 82)⟩,⟨Z1286,Z2794,(R Z4110 u103 103),Z1286⟩⟩,⟨⟨(R u65 Z130 65),Z1780,(R (R Z3225 u125 125) u128 128),(R u65 Z130 65)⟩,⟨(R u79 Z659 79),(R u98 Z2161 98),Z3854,(R u79 Z659 79)⟩,⟨(R u18 Z1082 18),(R Z2539 u97 97),(R Z4022 u103 103),(R u18 Z1082 18)⟩,⟨(R Z1388 u95 95),Z2901,Z4131,(R Z1388 u95 95)⟩⟩,⟨⟨Z304,Z1875,Z3579,Z304⟩,⟨(R u82 (R u65 Z864 65) 82),Z2229,(R Z3896 u78 78),(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2646 u119 119),Z4040,(R (R Z1179 u95 95) u119 119)⟩,⟨(R u96 (R u76 Z1437 76) 96),(R Z2959 u125 125),Z4153,(R u96 (R u76 Z1437 76) 96)⟩⟩,⟨⟨(R u65 Z443 65),(R u55 Z1964 55),Z3670,(R u65 Z443 65)⟩,⟨Z953,Z2311,(R Z3944 u78 78),Z953⟩,⟨(R u96 Z1226 96),(R u55 Z2704 55),Z4064,(R u96 Z1226 96)⟩,⟨Z1509,Z3013,Z1509,Z1509⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u34 Z1719 34),(R Z3118 u128 128),(R u65 Z28 65)⟩,⟨Z558,Z2106,Z3774,Z558⟩,⟨Z1052,(R u127 (R u79 Z2424 79) 127),Z3998,Z1052⟩,⟨(R u82 Z1319 82),(R u63 (R u55 Z2808 55) 63),Z4114,(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z200 1),Z1799,(R u127 Z3258 127),(R u1 Z200 1)⟩,⟨(R Z669 u78 78),(R (R Z2193 u47 47) u59 59),Z3861,(R Z669 u78 78)⟩,⟨(R u82 Z1107 82),(R u34 (R u18 Z2561 18) 34),Z4026,(R u82 Z1107 82)⟩,⟨(R Z1393 u95 95),(R (R Z2909 u119 119) u128 128),(R Z4136 u112 112),(R Z1393 u95 95)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1900 u97 97) u103 103),Z3595,(R u79 Z334 79)⟩,⟨(R u82 Z902 82),(R u76 Z2258 76),Z3902,(R u82 Z902 82)⟩,⟨(R u96 Z1210 96),Z2678,Z4045,(R u96 Z1210 96)⟩,⟨Z1447,(R Z2964 u125 125),Z4158,Z1447⟩⟩,⟨⟨(R u65 Z450 65),Z2016,Z3719,(R u65 Z450 65)⟩,⟨Z963,(R Z2325 u125 125),(R Z3950 u78 78),Z963⟩,⟨Z1235,(R (R Z2748 u119 119) u125 125),(R Z4085 u112 112),Z1235⟩,⟨(R u96 Z1530 96),(R u127 Z3045 127),(R u96 Z1530 96),(R u96 Z1530 96)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u98 Z1737 98),Z3177,(R u1 Z103 1)⟩,⟨(R (R u76 Z613 76) u80 80),Z2117,Z3813,(R (R u76 Z613 76) u80 80)⟩,⟨Z1059,(R (R Z2459 u47 47) u64 64),Z4008,Z1059⟩,⟨(R u82 Z1331 82),(R u63 (R u55 Z2817 55) 63),Z4119,(R u82 Z1331 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1828 98),Z3337,(R u65 Z232 65)⟩,⟨(R (R (R u79 Z773 79) u80 80) u95 95),Z2200,Z3866,(R (R (R u79 Z773 79) u80 80) u95 95)⟩,⟨(R u82 Z1119 82),(R u98 (R u82 Z2587 82) 98),Z4030,(R u82 Z1119 82)⟩,⟨(R u96 Z1425 96),(R (R Z2934 u59 59) u61 61),(R Z4140 u112 112),(R u96 Z1425 96)⟩⟩,⟨⟨Z377,(R u98 Z1932 98),Z3632,Z377⟩,⟨(R u82 Z910 82),Z2283,Z3912,(R u82 Z910 82)⟩,⟨Z1215,Z2682,Z4051,Z1215⟩,⟨(R (R Z1473 u31 31) u61 61),Z2994,Z4162,(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z2056,Z3737,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u18 Z985 18),Z2332,(R Z3955 u78 78),(R u18 Z985 18)⟩,⟨Z1265,Z2755,Z4099,Z1265⟩,⟨(R u96 Z1541 96),(R u127 Z3056 127),(R u96 Z1541 96),(R u96 Z1541 96)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z3201 u61 61) u64 64),(R u65 Z126 65)⟩,⟨Z628,(R u98 Z2152 98),Z3833,Z628⟩,⟨Z1069,Z2511,Z4016,Z1069⟩,⟨(R (R Z1363 u31 31) u59 59),(R u63 (R u55 Z2824 55) 63),Z4123,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1840 98),Z3458,(R u65 Z239 65)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2219,Z3875,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1156,(R Z2641 u119 119),Z4034,Z1156⟩,⟨Z1429,Z2946,Z4148,Z1429⟩⟩,⟨⟨(R Z405 u80 80),(R u98 Z1942 98),Z3641,(R Z405 u80 80)⟩,⟨Z917,(R (R Z2302 u47 47) u61 61),Z3916,Z917⟩,⟨(R u96 Z1222 96),Z2696,(R Z4056 u112 112),(R u96 Z1222 96)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3001,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z2076,Z3756,(R u79 (R u76 Z545 76) 79)⟩,⟨(R u82 Z1007 82),Z2343,(R Z3960 u78 78),(R u82 Z1007 82)⟩,⟨Z1277,Z2783,(R (R Z4105 u103 103) u112 112),Z1277⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u127 Z3063 127),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u34 (R u1 Z1666 1) 34),(R (R Z3094 u59 59) u64 64),(R u65 Z24 65)⟩,⟨(R u79 Z555 79),Z2094,Z3763,(R u79 Z555 79)⟩,⟨Z1023,Z2363,(R Z3993 u103 103),Z1023⟩,⟨Z1288,Z2802,(R Z4111 u103 103),Z1288⟩⟩,⟨⟨Z141,Z1792,(R (R Z3226 u125 125) u128 128),Z141⟩,⟨(R u79 Z660 79),(R u98 Z2163 98),Z3858,(R u79 Z660 79)⟩,⟨(R u18 Z1083 18),(R u34 (R u18 Z2551 18) 34),Z4023,(R u18 Z1083 18)⟩,⟨(R Z1389 u95 95),Z2904,Z4132,(R Z1389 u95 95)⟩⟩,⟨⟨Z307,Z1886,Z3589,Z307⟩,⟨(R u82 (R u65 Z866 65) 82),Z2235,Z3899,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2647,(R Z4041 u112 112),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u96 Z1438 96),(R Z2960 u125 125),Z4154,(R u96 Z1438 96)⟩⟩,⟨⟨(R u65 Z446 65),(R u55 Z1970 55),Z3697,(R u65 Z446 65)⟩,⟨Z960,Z2313,(R Z3945 u78 78),Z960⟩,⟨Z1227,(R u55 Z2713 55),(R Z4079 u103 103),Z1227⟩,⟨Z1510,Z3015,Z1510,Z1510⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u34 (R Z1729 u2 2) 34),(R Z3119 u128 128),(R u65 Z29 65)⟩,⟨(R u76 Z599 76),(R Z2112 u97 97),Z3794,(R u76 Z599 76)⟩,⟨Z1053,(R u127 (R u79 Z2427 79) 127),(R Z4000 u112 112),Z1053⟩,⟨(R u82 Z1323 82),(R u63 (R u55 Z2811 55) 63),(R Z4115 u112 112),(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1824,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),(R u1 Z212 1)⟩,⟨Z674,(R (R Z2195 u47 47) u59 59),Z3862,Z674⟩,⟨(R u82 Z1109 82),(R u98 (R u82 Z2577 82) 98),Z4027,(R u82 Z1109 82)⟩,⟨Z1394,(R (R Z2910 u119 119) u128 128),(R Z4137 u112 112),Z1394⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z1901 u97 97) u103 103),Z3596,(R u79 Z340 79)⟩,⟨(R u82 Z906 82),(R u76 Z2259 76),(R Z3906 u103 103),(R u82 Z906 82)⟩,⟨Z1212,Z2679,Z4046,Z1212⟩,⟨(R (R Z1469 u31 31) u61 61),Z2965,Z4159,(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z452 65),Z2019,Z3722,(R u65 Z452 65)⟩,⟨Z964,(R Z2326 u125 125),(R Z3951 u78 78),Z964⟩,⟨Z1248,(R (R Z2750 u119 119) u125 125),Z4091,Z1248⟩,⟨Z1533,(R u127 Z3049 127),Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u98 Z1739 98),(R (R Z3198 u61 61) u64 64),(R u65 Z115 65)⟩,⟨(R (R u76 Z614 76) u80 80),(R u98 Z2145 98),Z3816,(R (R u76 Z614 76) u80 80)⟩,⟨Z1063,(R (R Z2460 u47 47) u64 64),Z4010,Z1063⟩,⟨(R u82 Z1332 82),(R u63 (R u55 Z2820 55) 63),Z4120,(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1836 98),Z3339,(R u65 Z233 65)⟩,⟨(R (R (R u79 Z774 79) u80 80) u95 95),Z2201,Z3868,(R (R (R u79 Z774 79) u80 80) u95 95)⟩,⟨(R u82 Z1120 82),Z2594,Z4031,(R u82 Z1120 82)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R (R Z2935 u59 59) u61 61),Z4142,(R u96 (R u76 Z1426 76) 96)⟩⟩,⟨⟨Z385,(R u98 Z1936 98),Z3633,Z385⟩,⟨(R u82 Z912 82),(R (R Z2297 u47 47) u61 61),Z3913,(R u82 Z912 82)⟩,⟨(R u96 Z1216 96),Z2690,(R Z4053 u103 103),(R u96 Z1216 96)⟩,⟨Z1478,Z2995,Z4163,Z1478⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z2059 u103 103) u112 112),Z3739,(R u76 Z542 76)⟩,⟨(R u82 Z997 82),Z2333,(R Z3956 u78 78),(R u82 Z997 82)⟩,⟨Z1268,Z2776,Z4101,Z1268⟩,⟨(R Z1551 u78 78),(R u127 Z3057 127),(R Z1551 u78 78),(R Z1551 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1751,Z3221,(R u65 Z127 65)⟩,⟨(R u79 Z656 79),(R u98 Z2157 98),Z3835,(R u79 Z656 79)⟩,⟨Z1070,Z2525,Z4017,Z1070⟩,⟨Z1369,(R u63 (R u55 Z2826 55) 63),(R Z4124 u112 112),Z1369⟩⟩,⟨⟨Z249,Z1852,Z3496,Z249⟩,⟨(R u18 (R u1 Z840 1) 18),Z2221,Z3876,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1158,(R Z2642 u119 119),Z4036,Z1158⟩,⟨(R u96 (R u76 Z1432 76) 96),Z2947,Z4149,(R u96 (R u76 Z1432 76) 96)⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1943 98),Z3651,(R u1 Z417 1)⟩,⟨Z948,Z2303,Z3917,Z948⟩,⟨(R u96 Z1223 96),Z2697,Z4060,(R u96 Z1223 96)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3004,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u76 Z547 76),Z2080,Z3758,(R u76 Z547 76)⟩,⟨(R u82 Z1008 82),Z2344,Z3981,(R u82 Z1008 82)⟩,⟨Z1280,Z2787,(R Z4107 u103 103),Z1280⟩,⟨(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z3068,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u34 (R u1 Z1668 1) 34),Z3112,(R u65 Z25 65)⟩,⟨(R u79 Z556 79),Z2096,Z3764,(R u79 Z556 79)⟩,⟨Z1046,(R (R Z2377 u78 78) u112 112),(R Z3994 u103 103),Z1046⟩,⟨(R u18 Z1299 18),Z2804,(R Z4112 u103 103),(R u18 Z1299 18)⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z1794 u97 97) u103 103),(R (R Z3227 u125 125) u128 128),(R u76 Z175 76)⟩,⟨Z663,Z2170,Z3859,Z663⟩,⟨(R u18 Z1094 18),(R u34 (R u18 Z2557 18) 34),Z4024,(R u18 Z1094 18)⟩,⟨(R Z1390 u95 95),(R (R Z2906 u119 119) u128 128),(R Z4134 u112 112),(R Z1390 u95 95)⟩⟩,⟨⟨(R u79 Z328 79),Z1888,Z3591,(R u79 Z328 79)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2240,Z3900,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2652,Z4043,(R (R Z1181 u95 95) u119 119)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R Z2961 u125 125),Z4155,(R u96 (R u76 Z1439 76) 96)⟩⟩,⟨⟨(R u65 Z447 65),Z2011,Z3716,(R u65 Z447 65)⟩,⟨Z961,Z2315,(R Z3947 u78 78),Z961⟩,⟨(R u96 Z1228 96),Z2733,Z4081,(R u96 Z1228 96)⟩,⟨(R u96 Z1527 96),Z3016,(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1735 98),(R Z3120 u128 128),(R u65 Z31 65)⟩,⟨(R u76 Z611 76),(R Z2114 u97 97),Z3795,(R u76 Z611 76)⟩,⟨Z1057,(R (R Z2456 u47 47) u64 64),Z4004,Z1057⟩,⟨(R u82 Z1325 82),(R u63 (R u55 Z2814 55) 63),Z4117,(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1826 98),Z3327,(R u65 Z225 65)⟩,⟨Z695,Z2197,Z3863,Z695⟩,⟨(R u82 Z1113 82),(R u98 (R u82 Z2583 82) 98),Z4028,(R u82 Z1113 82)⟩,⟨(R u96 Z1421 96),Z2912,(R Z4138 u112 112),(R u96 Z1421 96)⟩⟩,⟨⟨(R u79 Z343 79),Z1905,Z3613,(R u79 Z343 79)⟩,⟨(R u82 Z907 82),(R Z2270 u112 112),Z3907,(R u82 Z907 82)⟩,⟨(R u96 Z1213 96),Z2680,Z4047,(R u96 Z1213 96)⟩,⟨(R (R Z1470 u31 31) u61 61),Z2966,Z4160,(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R (R Z510 u66 66) u78 78),Z2020,Z3733,(R (R Z510 u66 66) u78 78)⟩,⟨Z966,(R Z2328 u125 125),(R (R Z3952 u78 78) u112 112),Z966⟩,⟨Z1262,(R (R Z2752 u119 119) u125 125),Z4093,Z1262⟩,⟨Z1535,(R u127 Z3051 127),Z1535,Z1535⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 Z1740 98),(R (R Z3199 u61 61) u64 64),(R u65 Z117 65)⟩,⟨(R (R u76 Z616 76) u80 80),(R u98 Z2148 98),Z3817,(R (R u76 Z616 76) u80 80)⟩,⟨Z1064,Z2488,Z4012,Z1064⟩,⟨Z1341,(R u63 (R u55 Z2821 55) 63),Z4121,Z1341⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1837 98),Z3341,(R u65 Z237 65)⟩,⟨(R (R (R u79 Z775 79) u80 80) u95 95),Z2217,Z3873,(R (R (R u79 Z775 79) u80 80) u95 95)⟩,⟨Z1129,Z2624,Z4032,Z1129⟩,⟨(R u96 Z1427 96),(R (R Z2938 u59 59) u61 61),Z4144,(R u96 Z1427 96)⟩⟩,⟨⟨(R Z400 u80 80),(R u98 Z1937 98),Z3635,(R Z400 u80 80)⟩,⟨(R u82 Z914 82),(R (R Z2299 u47 47) u61 61),Z3914,(R u82 Z914 82)⟩,⟨(R u96 Z1217 96),Z2691,Z4054,(R u96 Z1217 96)⟩,⟨Z1481,Z2997,Z4164,Z1481⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z2064,Z3741,(R u79 (R u76 Z543 76) 79)⟩,⟨(R u82 Z998 82),Z2339,(R Z3957 u78 78),(R u82 Z998 82)⟩,⟨Z1273,Z2781,(R Z4103 u103 103),Z1273⟩,⟨(R u96 Z1643 96),(R u127 Z3061 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1763,Z3223,(R u65 Z128 65)⟩,⟨(R u79 Z657 79),(R u98 Z2158 98),Z3837,(R u79 Z657 79)⟩,⟨Z1072,(R Z2537 u97 97),Z4018,Z1072⟩,⟨Z1371,Z2859,Z4128,Z1371⟩⟩,⟨⟨Z261,Z1854,Z3525,Z261⟩,⟨(R u82 (R u65 Z859 65) 82),Z2222,Z3878,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1167,(R Z2643 u119 119),(R Z4038 u103 103),Z1167⟩,⟨(R u96 Z1433 96),Z2948,Z4150,(R u96 Z1433 96)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1948 98),Z3656,(R u1 Z426 1)⟩,⟨Z950,Z2307,(R Z3942 u78 78),Z950⟩,⟨Z1224,Z2699,Z4061,Z1224⟩,⟨(R (R Z1499 u95 95) u125 125),Z3007,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u76 Z548 76),Z2086,Z3759,(R u76 Z548 76)⟩,⟨(R u82 Z1009 82),Z2345,Z3982,(R u82 Z1009 82)⟩,⟨Z1282,Z2788,(R Z4108 u103 103),Z1282⟩,⟨(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z3071,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u34 (R u1 Z1669 1) 34),Z3117,(R u65 Z26 65)⟩,⟨(R u79 Z557 79),Z2102,Z3773,(R u79 Z557 79)⟩,⟨Z1051,(R u127 Z2420 127),Z3996,Z1051⟩,⟨(R u82 Z1316 82),Z2805,(R Z4113 u103 103),(R u82 Z1316 82)⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1795 u97 97) u103 103),(R Z3228 u125 125),(R Z190 u66 66)⟩,⟨Z664,(R (R Z2191 u47 47) u59 59),Z3860,Z664⟩,⟨(R u82 Z1103 82),(R u34 (R u18 Z2560 18) 34),(R Z4025 u112 112),(R u82 Z1103 82)⟩,⟨(R Z1392 u95 95),(R (R Z2907 u119 119) u128 128),(R Z4135 u112 112),(R Z1392 u95 95)⟩⟩,⟨⟨(R u79 Z331 79),Z1898,Z3593,(R u79 Z331 79)⟩,⟨(R u82 Z901 82),(R u76 Z2253 76),Z3901,(R u82 Z901 82)⟩,⟨Z1182,Z2670,Z4044,Z1182⟩,⟨(R u76 Z1440 76),(R Z2963 u125 125),Z4157,(R u76 Z1440 76)⟩⟩,⟨⟨(R u65 Z449 65),Z2013,Z3718,(R u65 Z449 65)⟩,⟨Z962,(R Z2323 u125 125),(R (R Z3949 u78 78) u103 103),Z962⟩,⟨Z1231,(R (R Z2747 u119 119) u125 125),Z4083,Z1231⟩,⟨(R u96 Z1528 96),Z3017,(R u96 Z1528 96),(R u96 Z1528 96)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u98 Z1736 98),(R Z3122 u128 128),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R (R u76 Z612 76) u80 80),(R Z2115 u97 97),Z3800,(R (R u76 Z612 76) u80 80)⟩,⟨Z1058,(R (R Z2458 u47 47) u64 64),Z4006,Z1058⟩,⟨(R u82 Z1329 82),(R u63 (R u55 Z2815 55) 63),Z4118,(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1827 98),Z3328,(R u65 Z231 65)⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z2198,Z3864,(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R u82 Z1115 82),(R u98 (R u82 Z2586 82) 98),Z4029,(R u82 Z1115 82)⟩,⟨(R u76 Z1423 76),(R (R Z2933 u59 59) u61 61),(R Z4139 u112 112),(R u76 Z1423 76)⟩⟩,⟨⟨(R Z349 u103 103),(R u34 Z1911 34),Z3620,(R Z349 u103 103)⟩,⟨(R u82 Z909 82),Z2276,Z3911,(R u82 Z909 82)⟩,⟨Z1214,Z2681,Z4048,Z1214⟩,⟨(R (R Z1471 u31 31) u61 61),Z2992,Z4161,(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨Z512,Z2053,Z3735,Z512⟩,⟨Z967,Z2329,(R Z3954 u78 78),Z967⟩,⟨Z1264,Z2753,Z4095,Z1264⟩,⟨(R u96 Z1539 96),(R u127 Z3055 127),(R u96 Z1539 96),(R u96 Z1539 96)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1742 98),(R (R Z3200 u61 61) u64 64),(R u65 Z125 65)⟩,⟨Z618,(R u98 Z2151 98),Z3830,Z618⟩,⟨Z1065,Z2499,Z4014,Z1065⟩,⟨Z1344,(R u63 (R u55 Z2823 55) 63),Z4122,Z1344⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1839 98),Z3399,(R u65 Z238 65)⟩,⟨Z792,Z2218,Z3874,Z792⟩,⟨(R u55 Z1142 55),Z2635,Z4033,(R u55 Z1142 55)⟩,⟨(R u76 Z1428 76),Z2940,Z4146,(R u76 Z1428 76)⟩⟩,⟨⟨(R Z401 u80 80),(R u98 Z1938 98),Z3639,(R Z401 u80 80)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2300 u47 47) u61 61),Z3915,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1218,Z2693,Z4055,Z1218⟩,⟨(R (R Z1495 u95 95) u125 125),Z2998,Z4167,(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z2067,Z3745,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u82 Z1000 82),Z2341,(R Z3959 u78 78),(R u82 Z1000 82)⟩,⟨Z1274,Z2782,(R Z4104 u103 103),Z1274⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u127 Z3062 127),(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1769,(R (R Z3224 u125 125) u128 128),(R u65 Z129 65)⟩,⟨(R u79 Z658 79),(R u98 Z2160 98),Z3840,(R u79 Z658 79)⟩,⟨Z1074,(R Z2538 u97 97),Z4020,Z1074⟩,⟨Z1381,Z2898,Z4129,Z1381⟩⟩,⟨⟨Z262,Z1867,Z3574,Z262⟩,⟨(R u82 (R u65 Z862 65) 82),Z2223,Z3881,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2645 u119 119),Z4039,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u76 Z1436 76),Z2958,Z4152,(R u76 Z1436 76)⟩⟩,⟨⟨(R u65 Z437 65),(R u55 Z1961 55),Z3668,(R u65 Z437 65)⟩,⟨Z952,Z2309,(R Z3943 u78 78),Z952⟩,⟨(R u96 Z1225 96),Z2700,Z4063,(R u96 Z1225 96)⟩,⟨Z1500,Z3010,Z1500,Z1500⟩⟩,⟨⟨(R u79 Z550 79),Z2091,Z3760,(R u79 Z550 79)⟩,⟨(R u82 Z1010 82),Z2354,Z3984,(R u82 Z1010 82)⟩,⟨Z1285,Z2789,(R Z4109 u103 103),Z1285⟩,⟨(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R Z3092 u59 59) u64 64),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
