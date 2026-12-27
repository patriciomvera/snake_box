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
private def s2570227 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 131955757547606) (lf 90119) (lf 90119)) (lf 11611234443) (lf 62128917192783) (lf 3326245)) (node (lf 96216999387271) (lf 8855301943827363070096) (lf 119311374647496) (lf 3408241)) (node (lf 119307280490633) (lf 106115288719513) (lf 66528037642343) (lf 10469621788)) (node (lf 53328528777233) (lf 630857) (lf 942135) (lf 138550143057966))) (node (node (node (lf 13355786375) (lf 16912449632) (lf 13355786375) (lf 13355786375)) (lf 15906218155) (lf 133605361361107) (lf 3350935)) (node (lf 7674638256168252850312) (lf 8929061900174174208146) (lf 53332555817045) (lf 3416479)) (node (lf 50029859659795) (lf 103366643826858) (lf 15839346858) (lf 639006)) (node (lf 434211) (lf 126457260597382) (lf 1711436585662906428) (lf 12482797626))) (node (node (node (lf 2885804043) (lf 16107110512) (lf 2885804043) (lf 2885804043)) (lf 96768768688270) (lf 14832836821) (lf 3342663)) (node (lf 99516339658901) (lf 16443220149) (lf 1135028616763703500) (lf 15369109520)) (node (lf 981886983751221386) (lf 106115557187757) (lf 1657386792527724592) (lf 12886237248)) (node (lf 100616656707719) (lf 14564270217) (lf 3260675) (lf 12885688384))) (node (node (lf 95118293049483) (lf 132503030849709) (lf 118761685827734) (lf 3318163)) (node (lf 118209782145159) (lf 101167352135830) (lf 1908965) (lf 117657945423896)) (node (lf 1288047087694594070) (lf 1581121) (lf 68727597867123) (lf 983075)) (node (lf 15637749927) (lf 14832738507) (lf 3490073) (lf 16912449603)))) (node (node (node (node (lf 1204359) (lf 14630518874) (lf 1204359) (lf 1204359)) (lf 12550758539) (lf 62128917192777) (lf 3359023)) (node (lf 95667109314694) (lf 102816619602099) (lf 1558296054712647754) (lf 3539313)) (node (lf 7969714099905612644488) (lf 864792845495992488) (lf 108807456308923179341512744) (lf 15369207836)) (node (lf 53330676293649) (lf 1876169) (lf 13798705061769037660214) (lf 12214452278))) (node (node (node (lf 11208417415) (lf 16108003440) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 133605361344659) (lf 3473729)) (node (lf 5570224147) (lf 4094107701) (lf 68725718605853) (lf 83572547584016)) (node (lf 85232590957988797898440714) (lf 1548349) (lf 13429734148748914294828) (lf 1875998)) (node (lf 1482915) (lf 5973352521) (lf 16980484317) (lf 12483035194))) (node (node (node (lf 10403029131) (lf 16912449656) (lf 10403029131) (lf 10403029131)) (lf 35737416622125) (lf 14832803989) (lf 3457359)) (node (lf 1237015) (lf 3825655859) (lf 53332555800609) (lf 9664659472)) (node (lf 103914386186389) (lf 139100906021045) (lf 16175177905) (lf 14362001443)) (node (lf 127005875364007) (lf 50033081294923) (lf 3482023) (lf 133053792796736))) (node (node (lf 112711552966797) (lf 106114751783057) (lf 53332287348809) (lf 3473761)) (node (lf 1253401) (lf 1515577) (lf 7047274567) (lf 15369175064)) (node (lf 18144022470681) (lf 1441187618913386528) (lf 112434676543674628493180980) (lf 105564793733166)) (node (lf 12416524425) (lf 15906513101) (lf 3490077) (lf 827470)))) (node (node (node (node (lf 1335443) (lf 133055537627226) (lf 1335443) (lf 1335443)) (lf 7315234859) (lf 131955422757064) (lf 3522863)) (node (lf 114910844559503) (lf 133603213615283) (lf 121510733439131) (lf 3309943)) (node (lf 7969822190145161560200) (lf 1414163272303001642) (lf 128108608430249) (lf 10469965852)) (node (lf 106113677861009) (lf 1630279) (lf 8121032793) (lf 12214640694))) (node (node (node (lf 84122371432583) (lf 1876088) (lf 84122371432583) (lf 84122371432583)) (lf 1360113478899417126) (lf 6241853525) (lf 3178821)) (node (lf 12013723795) (lf 12416622771) (lf 105181121517887267174711324) (lf 100065222246416)) (node (lf 120407060603019) (lf 68723839311931) (lf 16175177901) (lf 983070)) (node (lf 1482925) (lf 14027399367) (lf 2072817) (lf 131953878499386))) (node (node (lf 11476787339) (lf 62125695688721) (lf 5973401623) (lf 3211609)) (node (lf 47832447049751) (lf 3691405335) (lf 1585320401054597152) (lf 10200834072)) (node (lf 121508719730837) (lf 106115557138589) (lf 64329148424243) (lf 1876003)) (node (lf 8486285992611741450374) (lf 14698504331) (lf 3178761) (lf 14362001475))) (node (node (lf 43432789811215) (lf 132504104607917) (lf 66526963769429) (lf 3211625)) (node (lf 84628054252200188107194376) (lf 66524816023605) (lf 128108608413863) (lf 10201530392)) (node (lf 18144022437905) (lf 12953559201) (lf 1135041812513980628) (lf 119858445107246)) (node (lf 1400875) (lf 8707854109071898132620) (lf 3473695) (lf 16241279054)))) (node (node (node (node (lf 2617434119) (lf 15435874400) (lf 2617434119) (lf 2617434119)) (lf 7315365933) (lf 102158438002440724053245970) (lf 3506491)) (node (lf 6493974569610265067656) (lf 133602945163411) (lf 120960977617050) (lf 3187075)) (node (lf 32437673631771) (lf 103916399648939) (lf 15906463915) (lf 12214255646)) (node (lf 1368227) (lf 118210990497927) (lf 13872496542763149099064) (lf 133053121708086))) (node (node (node (lf 900812294115631238) (lf 133056342933606) (lf 900812294115631238) (lf 900812294115631238)) (lf 97318524510375) (lf 14564368595) (lf 3293509)) (node (lf 14161436819) (lf 12685090997) (lf 121510733389981) (lf 9664315408)) (node (lf 837755303000948874) (lf 68723839311917) (lf 9298240007367613317292) (lf 12215148598)) (node (lf 1368103) (lf 14564335817) (lf 3162371) (lf 12885450816))) (node (node (lf 13624500363) (lf 62125695639569) (lf 119311441649815) (lf 3473755)) (node (lf 100615582834823) (lf 101717107859607) (lf 860261) (lf 102264782405656)) (node (lf 8117414157133615939724) (lf 139100905906333) (lf 134156727763122) (lf 16107044899)) (node (lf 7046897705) (lf 6241787981) (lf 3211543) (lf 15435874371))) (node (node (lf 43432789794823) (lf 132503030800529) (lf 66526963769369) (lf 3309933)) (node (lf 101715094462601) (lf 94300641405253634983526424) (lf 1044962122311188646) (lf 95667980976156)) (node (lf 53328528793617) (lf 869298094524989600) (lf 991319) (lf 126455514972206)) (node (lf 96218878664843) (lf 1504245711217672206) (lf 3195173) (lf 14362083414))))) (node (node (node (node (node (lf 286727) (lf 133055269191766) (lf 286727) (lf 286727)) (lf 102816082649227) (lf 53331750412305) (lf 3162407)) (node (lf 79174434898054) (lf 1466419) (lf 119311240331416) (lf 3457393)) (node (lf 119309428007061) (lf 101717107875993) (lf 62129454243913) (lf 117658213859356)) (node (lf 53330676293661) (lf 11953940565911115726914) (lf 843863) (lf 102266795671606))) (node (node (node (lf 10134610055) (lf 15435874405) (lf 10134610055) (lf 10134610055)) (lf 12685025453) (lf 133605361377491) (lf 3375425)) (node (lf 7674638256168252833928) (lf 8929061901273685835922) (lf 53332555817037) (lf 3506557)) (node (lf 32437673615371) (lf 103366643826842) (lf 129757540335786) (lf 14362001438)) (node (lf 10773348927599370633250) (lf 1646665) (lf 1711436585126035516) (lf 12482887738))) (node (node (node (lf 2885902347) (lf 138554572243056) (lf 2885902347) (lf 2885902347)) (lf 96768768655502) (lf 16443449557) (lf 3342667)) (node (lf 117108525703317) (lf 16443154581) (lf 995415378645057692) (lf 126453501706256)) (node (lf 85837127663781805736280084) (lf 106115557187741) (lf 1657386792259289136) (lf 1335363)) (node (lf 127005875314855) (lf 15638012041) (lf 3293443) (lf 15369502784))) (node (node (lf 112710479093899) (lf 106114751783081) (lf 118211594469526) (lf 3375457)) (node (lf 819738705199775878) (lf 828762948696850582) (lf 1941733) (lf 119856968712216)) (node (lf 1288047087694594062) (lf 35738222010417) (lf 68727329415253) (lf 1335416)) (node (lf 12416589993) (lf 15906480331) (lf 3522841) (lf 14362001486)))) (node (node (node (node (lf 1335431) (lf 15369715802) (lf 1335431) (lf 1335431)) (lf 6862972516324592599178) (lf 62128917192721) (lf 3408175)) (node (lf 82209907429036952849072136) (lf 100617462112403) (lf 1558296054712647706) (lf 3178869)) (node (lf 7969822190145161576596) (lf 864792845361676440) (lf 108807751456828358694338600) (lf 126454307012636)) (node (lf 88521223381137) (lf 1745101) (lf 8121131113) (lf 117659958689846))) (node (node (node (lf 13355901063) (lf 16241279077) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 981902380739747986) (lf 3506497)) (node (lf 10403094675) (lf 3825639445) (lf 68725987057749) (lf 85771570872336)) (node (lf 102814874558611) (lf 35738222026805) (lf 13429788191944442740780) (lf 15435874334)) (node (lf 1417385) (lf 5436416009) (lf 16980484285) (lf 12483076154))) (node (node (lf 11476770955) (lf 35737416622121) (lf 16443416725) (lf 3490127)) (node (lf 17044108140563) (lf 3825655847) (lf 1585320401323098192) (lf 138548129792016)) (node (lf 121506572230797) (lf 103916399599773) (lf 16175145137) (lf 14362632278)) (node (lf 127005338427527) (lf 12175256454401242972170) (lf 3514795) (lf 12885884992))) (node (node (lf 918828891648401546) (lf 132504104607919) (lf 66526963769431) (lf 3490145)) (node (lf 48932092846103) (lf 66524816023607) (lf 7047274535) (lf 126454038577176)) (node (lf 18144022470673) (lf 1441187618644951072) (lf 139104664576213) (lf 11677491246)) (node (lf 15637881001) (lf 14027432077) (lf 3359007) (lf 1876046)))) (node (node (node (node (lf 89070240874630) (lf 14630715482) (lf 89070240874630) (lf 89070240874630)) (lf 4094042157) (lf 131955422757008) (lf 3211577)) (node (lf 97316510998665) (lf 133602810945683) (lf 120410684874907) (lf 3342711)) (node (lf 1269787) (lf 1414163272303001626) (lf 1080992019110461640) (lf 138548935098396)) (node (lf 88521156264080) (lf 56630687948871) (lf 8121032761) (lf 15369420854))) (node (node (node (lf 92919001391241) (lf 16912449637) (lf 92919001391241) (lf 92919001391241)) (lf 1360113478899417102) (lf 5973385237) (lf 3195205)) (node (lf 14161207443) (lf 12685058227) (lf 139103053766869) (lf 102264245534736)) (node (lf 120409073885339) (lf 68723570860085) (lf 16980484301) (lf 16912449566)) (node (lf 1876141) (lf 14564270279) (lf 2072769) (lf 133053390143546))) (node (node (lf 13624270987) (lf 62126769446957) (lf 5839151127) (lf 3293529)) (node (lf 84023517546404981246148614) (lf 3691307031) (lf 16309346531) (lf 10939990040)) (node (lf 6936696433977169445004) (lf 106115557073053) (lf 133605898215603) (lf 1876131)) (node (lf 3825541159) (lf 119860459298954) (lf 3162383) (lf 14630469699))) (node (node (lf 43433863553039) (lf 132503030833297) (lf 53332287332377) (lf 3309929)) (node (lf 84122774184073) (lf 35737953443865) (lf 127008828350631) (lf 138548666662936)) (node (lf 35736342749209) (lf 12953526449) (lf 1135041811574325428) (lf 11677728814)) (node (lf 32438747504683) (lf 1504246261309063238) (lf 3490079) (lf 983118)))) (node (node (node (node (lf 4764917767) (lf 16107044960) (lf 4764917767) (lf 4764917767)) (lf 11879686315) (lf 120410953392339) (lf 3522875)) (node (lf 7674566190327676371080) (lf 133603213598867) (lf 120960977551514) (lf 3219847)) (node (lf 50029859676187) (lf 103916399648923) (lf 15235375275) (lf 12482723870)) (node (lf 1400995) (lf 127007083520135) (lf 2072701) (lf 12214796342))) (node (node (node (lf 900812294652502150) (lf 15436021862) (lf 900812294652502150) (lf 900812294652502150)) (lf 97318524477583) (lf 14832804051) (lf 3342661)) (node (lf 7748434236364146507923) (lf 12416622741) (lf 139103053766813) (lf 117657408552976)) (node (lf 981870491076804746) (lf 68723839311901) (lf 1974385) (lf 12482723875)) (node (lf 88859811120682653817520134) (lf 15638077641) (lf 3187075) (lf 12885540928))) (node (node (lf 7453250302387237781643) (lf 62126769446929) (lf 118211661586583) (lf 3490139)) (node (lf 118207768879239) (lf 100617327796375) (lf 893029) (lf 105563317338136)) (node (lf 8117414155484147122316) (lf 9298023808194401697964) (lf 1099011914909499570) (lf 16107462768)) (node (lf 11879653543) (lf 5436448781) (lf 3277079) (lf 16107044931))) (node (node (lf 43433863667727) (lf 132504104607889) (lf 103972048106303450790821912) (lf 3342701)) (node (lf 119307280507017) (lf 106115288719541) (lf 127558852591782) (lf 100066027552796)) (node (lf 53330676293663) (lf 581699) (lf 991287) (lf 131953073193006)) (node (lf 11745468587) (lf 1712209) (lf 3227941) (lf 14362124374))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14362280022) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12550791339) (lf 62127843434513) (lf 3211559)) (node (lf 95667176464522) (lf 63225878454323) (lf 1794139) (lf 3482023)) (node (lf 119309428007049) (lf 106115288703129) (lf 62129454243881) (lf 119857237147676)) (node (lf 53328528744465) (lf 1679561) (lf 843831) (lf 105565330604086))) (node (node (node (lf 11208351879) (lf 15436914790) (lf 11208351879) (lf 11208351879)) (lf 15906250925) (lf 120410953375891) (lf 3408193)) (node (lf 1543675923) (lf 1482805) (lf 68725987057755) (lf 3539325)) (node (lf 50029859659787) (lf 103366643761306) (lf 15168258218) (lf 14630469662)) (node (lf 1384611) (lf 7047028807) (lf 16980549869) (lf 117660227125306))) (node (node (node (lf 5033385995) (lf 16241328242) (lf 5033385995) (lf 5033385995)) (lf 96218677297294) (lf 14564368533) (lf 3359055)) (node (lf 954862087250813074) (lf 9002857885867424759956) (lf 1135028616360984732) (lf 131951059927056)) (node (lf 85837127663781805736280076) (lf 139101174472891) (lf 16175177961) (lf 639011)) (node (lf 127004935774343) (lf 8560262142083443769480) (lf 3326211) (lf 126456722931776))) (node (node (lf 95118293082253) (lf 97318524493969) (lf 1777753) (lf 3408225)) (node (lf 963853893275631750) (lf 101167352037526) (lf 2007269) (lf 10201333784)) (node (lf 1288047087694561294) (lf 1441187618913452080) (lf 68727329415221) (lf 16912769148)) (node (lf 11879653513) (lf 13758980237) (lf 3244315) (lf 14630469710)))) (node (node (node (node (lf 1204363) (lf 126458467762266) (lf 1204363) (lf 1204363)) (lf 3288703019) (lf 132505178579089) (lf 3457327)) (node (lf 79724190736521) (lf 133602945179827) (lf 1558296054712582170) (lf 3252619)) (node (lf 7969822186296669536392) (lf 1531963) (lf 132506789404873) (lf 131951865233436)) (node (lf 106113677893785) (lf 1876173) (lf 8121131097) (lf 119858981978166))) (node (node (node (lf 13356032135) (lf 16242221170) (lf 13356032135) (lf 13356032135)) (lf 8707709976289488486540) (lf 1089990970819895442) (lf 3522881)) (node (lf 12013707411) (lf 7852204085) (lf 68725987057741) (lf 9663922192)) (node (lf 120407060603027) (lf 35738222026797) (lf 16980517101) (lf 16107044894)) (node (lf 1482921) (lf 7047159881) (lf 139104664527069) (lf 15369453626))) (node (node (lf 13624254603) (lf 35737416622097) (lf 1761367) (lf 3539279)) (node (lf 17044108140551) (lf 3825655831) (lf 1585320401323098144) (lf 85772107743256)) (node (lf 103914386137229) (lf 139100906021037) (lf 1085497268139327664) (lf 14631067738)) (node (lf 127005875298439) (lf 14698520779) (lf 3547567) (lf 138551351017536))) (node (node (lf 1171471) (lf 132503030849681) (lf 53332287348761) (lf 3514795)) (node (lf 84628054252200188107210772) (lf 66524279136281) (lf 6912794663) (lf 131951596797976)) (node (lf 35736342749213) (lf 12953559225) (lf 139104664576181) (lf 11677581358)) (node (lf 15637749897) (lf 15906611405) (lf 3408159) (lf 15435874382)))) (node (node (node (node (lf 1543626759) (lf 138553095848026) (lf 1543626759) (lf 1543626759)) (lf 3288702989) (lf 131955422724240) (lf 3359035)) (node (lf 114910844559501) (lf 102816619585683) (lf 120960977617098) (lf 3424633)) (node (lf 17044376608787) (lf 1414163272302936090) (lf 1080992018976014504) (lf 1335326)) (node (lf 319523) (lf 98531217821732469624815622) (lf 8120901689) (lf 126456051843126))) (node (node (node (lf 110511187435657) (lf 16913309820) (lf 110511187435657) (lf 110511187435657)) (lf 1360113478899384334) (lf 6241820693) (lf 3227973)) (node (lf 12013756563) (lf 12148170901) (lf 121510733455517) (lf 105562780467216)) (node (lf 120409073868947) (lf 68723570860061) (lf 16980484269) (lf 11678277678)) (node (lf 1876149) (lf 15638012103) (lf 1974465) (lf 12483231802))) (node (node (lf 11476885643) (lf 62125695672337) (lf 5839052823) (lf 3359067)) (node (lf 100615582834835) (lf 101717107957927) (lf 1089997568963535010) (lf 95667712540696)) (node (lf 8117288054694580748428) (lf 139101174472861) (lf 134156727894226) (lf 15435874339)) (node (lf 3825606697) (lf 5436448843) (lf 3490065) (lf 786499))) (node (node (lf 25840603750411) (lf 106114751733905) (lf 66526963769417) (lf 3342697)) (node (lf 101715094462613) (lf 66524816023593) (lf 127558852821190) (lf 10469228572)) (node (lf 53328528793625) (lf 12953526433) (lf 991347) (lf 11677769774)) (node (lf 10994520700901422022666) (lf 1504246261309063182) (lf 3522847) (lf 16912449614)))) (node (node (node (node (lf 9597689991) (lf 16241279072) (lf 9597689991) (lf 9597689991)) (lf 12684992683) (lf 133605092925651) (lf 3277117)) (node (lf 7674638247921714299016) (lf 6863008549520194945170) (lf 120410617757850) (lf 3375485)) (node (lf 50031738724379) (lf 102816351084699) (lf 15839543498) (lf 12885426206)) (node (lf 1466531) (lf 127008023044231) (lf 1711436585663037532) (lf 138550679928886))) (node (node (node (lf 1138699) (lf 138553901154406) (lf 1138699) (lf 1138699)) (lf 792729753094504590) (lf 16443416787) (lf 3162439)) (node (lf 1220629) (lf 16443187381) (lf 139103053717661) (lf 119856431841296)) (node (lf 981886983818403986) (lf 95509714816837451367415836) (lf 1657386792527921232) (lf 12483584058)) (node (lf 100617059377319) (lf 14027399305) (lf 3195139) (lf 117660629778496))) (node (node (lf 86321394720907) (lf 106114751783085) (lf 118761685926086) (lf 3539291)) (node (lf 118209782161559) (lf 828762948696850582) (lf 958565) (lf 10201096216)) (node (lf 8117414157133615890572) (lf 9298010295745849426076) (lf 133605831098546) (lf 16241279011)) (node (lf 12416524455) (lf 7315628109) (lf 3375385) (lf 16241279043))) (node (node (lf 81605370723237347941498886) (lf 8855301943827497320616) (lf 119311441764505) (lf 3285391)) (node (lf 119309428007063) (lf 101717107974297) (lf 127008761233574) (lf 102265050841116)) (node (lf 35736342732825) (lf 614467) (lf 942183) (lf 133052584837166)) (node (lf 102815948431499) (lf 53331750412365) (lf 3260709) (lf 15369683030))))) (node (node (node (node (node (lf 1138823) (lf 138552827412566) (lf 1138823) (lf 1138823)) (lf 11745452171) (lf 62128917192781) (lf 3162411)) (node (lf 95667176464518) (lf 63225878470707) (lf 51133398212635) (lf 3506545)) (node (lf 6789122479188201341064) (lf 106115288604825) (lf 66528037642313) (lf 10469769244)) (node (lf 53330676293657) (lf 1745097) (lf 712759) (lf 12214362166))) (node (node (node (lf 13355835527) (lf 16107044965) (lf 13355835527) (lf 13355835527)) (lf 12684992653) (lf 133605092909203) (lf 3440961)) (node (lf 1812127763) (lf 3825639475) (lf 53332555816989) (lf 3383707)) (node (lf 50031738740763) (lf 102816283967642) (lf 1941613) (lf 786462)) (node (lf 1417379) (lf 4899528713) (lf 16980549821) (lf 119859250413626))) (node (node (node (lf 9597722763) (lf 138554706460786) (lf 9597722763) (lf 9597722763)) (lf 1450033) (lf 16443482325) (lf 3408207)) (node (lf 954862087519248530) (lf 1499191) (lf 53332555800657) (lf 133050571571216)) (node (lf 121506840682651) (lf 103916399665309) (lf 132507057856721) (lf 1335374)) (node (lf 100617059360903) (lf 1663051) (lf 3350935) (lf 131954281152576))) (node (node (lf 112710479126669) (lf 132503030849705) (lf 53332287348821) (lf 3440993)) (node (lf 963870385950048390) (lf 100617260679318) (lf 1892455) (lf 10201374744)) (node (lf 1318945) (lf 1441187618913452064) (lf 68727597867061) (lf 100067235512366)) (node (lf 15637815465) (lf 14832771277) (lf 3391773) (lf 786510)))) (node (node (node (node (lf 1335435) (lf 131956025983066) (lf 1335435) (lf 1335435)) (lf 4094009387) (lf 132505178546321) (lf 3506479)) (node (lf 97316511015049) (lf 102816485367955) (lf 1558295504352788506) (lf 3277175)) (node (lf 7969822190145161576584) (lf 33539064422427) (lf 132506789404841) (lf 133051376877596)) (node (lf 106113677893777) (lf 125358554317000) (lf 8121131065) (lf 12214599734))) (node (node (node (lf 9740205152083120300038) (lf 983141) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1433647) (lf 1744981) (lf 3547567)) (node (lf 10403111059) (lf 4094074901) (lf 68725987057693) (lf 95667175669776)) (node (lf 102814874558603) (lf 35738222026781) (lf 16175177933) (lf 16241279006)) (node (lf 1876137) (lf 5973286921) (lf 139104664395965) (lf 126456320278586))) (node (node (lf 10403045515) (lf 62126769446959) (lf 5973401683) (lf 3342675)) (node (lf 47830836387863) (lf 3691405351) (lf 1585320401323032608) (lf 10200793112)) (node (lf 121506572181645) (lf 139100906021021) (lf 1990771) (lf 1335392)) (node (lf 6715398561535624495238) (lf 13758980235) (lf 3383707) (lf 639043))) (node (node (lf 25840603766799) (lf 106114751766673) (lf 66526426882073) (lf 3539297)) (node (lf 84628054252200188107210760) (lf 35737953542169) (lf 128108608643271) (lf 133051108442136)) (node (lf 53328528793629) (lf 12953559217) (lf 134706483601589) (lf 117659421818926)) (node (lf 8560118009301034123400) (lf 15906480269) (lf 3440927) (lf 16107044942)))) (node (node (node (node (lf 4764852231) (lf 1876064) (lf 4764852231) (lf 4764852231)) (lf 7315267629) (lf 1728595) (lf 3391803)) (node (lf 114910844690577) (lf 133603213631667) (lf 990912328639266970) (lf 3449251)) (node (lf 17044376608779) (lf 1414162721943142426) (lf 15906660523) (lf 11677319198)) (node (lf 352291) (lf 127008023060679) (lf 66527500640313) (lf 131953610063926))) (node (node (node (lf 110512261243017) (lf 131956831289446) (lf 110512261243017) (lf 110512261243017)) (lf 1360112928808026126) (lf 7852433429) (lf 3260741)) (node (lf 14161240211) (lf 16443154611) (lf 139103053766861) (lf 9664225296)) (node (lf 120409073868939) (lf 68723839311925) (lf 15906480301) (lf 12214255651)) (node (lf 1026919682631073954) (lf 13490512009) (lf 16913400000) (lf 138550948364346))) (node (node (lf 13624369291) (lf 62126769446953) (lf 119311441748119) (lf 3391835)) (node (lf 118207768879251) (lf 101717107957911) (lf 1876069) (lf 100065759117336)) (node (lf 8117414157133615939732) (lf 139100905971869) (lf 134156727894194) (lf 15436374118)) (node (lf 3288670217) (lf 6241755211) (lf 3162391) (lf 1876035))) (node (node (lf 43432789794827) (lf 132504104607913) (lf 53332287234073) (lf 3244397)) (node (lf 119307280507029) (lf 66524816023577) (lf 127558852821158) (lf 10940022812)) (node (lf 35736342749201) (lf 12953460897) (lf 991335) (lf 15369355310)) (node (lf 102816082665643) (lf 1504246261309030414) (lf 3178789) (lf 119861129461846)))) (node (node (node (node (lf 11208302727) (lf 983136) (lf 11208302727) (lf 11208302727)) (lf 11611234445) (lf 118211795902611) (lf 3326269)) (node (lf 7674638256168252850316) (lf 8929043885775664726162) (lf 1810525) (lf 3391869)) (node (lf 32437673615379) (lf 846779546229620890) (lf 15839543466) (lf 548894)) (node (lf 1859747) (lf 117661167575174) (lf 1711436585663037500) (lf 105565599039546))) (node (node (node (lf 1006739467) (lf 133057014022256) (lf 1006739467) (lf 1006739467)) (lf 96768768688294) (lf 14295916693) (lf 3211591)) (node (lf 86321931657363) (lf 12685058197) (lf 139103053652125) (lf 9664462864)) (node (lf 981886983818403978) (lf 106115557187765) (lf 1657386792527921200) (lf 12885426211)) (node (lf 127005338443943) (lf 15638143177) (lf 3227907) (lf 119859653066816))) (node (node (lf 95117487743115) (lf 97318524526737) (lf 118761685926038) (lf 3244381)) (node (lf 118209782145171) (lf 101167352135846) (lf 1876195) (lf 10201186328)) (node (lf 17044242358287) (lf 9298023808193998979228) (lf 2007157) (lf 16241680498)) (node (lf 11342766217) (lf 14027432139) (lf 3424537) (lf 983107))) (node (node (lf 96216999387275) (lf 8855234388183685070992) (lf 119311441666201) (lf 3375473)) (node (lf 101715094446217) (lf 106115288719529) (lf 1908841) (lf 105563585773596)) (node (lf 53328528777241) (lf 680003) (lf 942167) (lf 11677925422)) (node (lf 12550774955) (lf 53331750412361) (lf 3309861) (lf 126458199326806))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x212e35f82510ee5 0x1da2426c4db0a55 0x1ad2427c25104b6 0x213e42786af049e) (w 0x14aa428c40107e5 0x136c29e8543042e 0x214e1dc838e842f 0x188c42ac6a70bd5)) (q (w 0x1baa42cc16110af 0x1a9c311485b88f2 0x217e42b836890bb 0x210440d84790dd9) (w 0x218e093816090c3 0x204c39887b502f6 0x18b62e6862c90cb 0x216c40c486786d6))) (q (q (w 0x172c315485b9076 0x1a52434c5f306d6 0x49c3d446958d2e 0x21b61dc848290d7) (w 0xe3a437c4d309e9 0x1a9c304487188fe 0x21d642a866290e7 0x1a9c30a487782ca)) (q (w 0x20dc20586c28c2b 0x182642e860890f3 0x145242ec2e905c1 0xf7c429487b83c2) (w 0x21fe353867e90fb 0x220606a829905c1 0x19da2fac5cd0be9 0xe0c29586350d1a)))) (q (q (q (w 0x1a1c33685d48a57 0x220e10282448bab 0x19fa442c29705c1 0x93c1b5488790e6) (w 0x183434285f09113 0x223606d84609117 0x223e2bb85790ffd 0x223c41d85831009)) (q (w 0x224e09381629123 0x15e43b7489582f6 0x161c3cd48978efe 0x15ec3c548998af2) (w 0x1e5244dc899100a 0x20ea44ec5770af6 0x227644e879b0b0a 0x227e0bd81770d7d))) (q (q (w 0xdac26885970a85 0x165e31186630cfe 0x4a450c1cb09f5 0x2032451c19d0536) (w 0x15d42bb881109a6 0x117c2218554914b 0xcc41b248a7883a 0x22ae15e85729153)) (q (w 0xcce2b383330b3d 0x22b61d883b908c1 0x1482457c3b10741 0x22ce12088b180a6) (w 0xa7245ac88b02c5 0x185431148b78562 0xcc41b383111173 0x72427b48bb82f6))))) (q (q (q (q (w 0xda442b8164917b 0x230618281b6917f 0x230e34f86a10cc9 0x19aa462c74b0025) (w 0x232631588c78cda 0x1922465c369099e 0x19b432546498d0a 0x21d4267464b8c1e)) (q (w 0x1a7c35086248d0b 0x4b40988012919b 0x23463538654919f 0x172c30c48d38cc6) (w 0x235e350861691ab 0x235432d48d98bda 0x1cf446787a691ab 0x1d363a68012919f))) (q (q (w 0x233c099812b025e 0x236e468869c919f 0x4a3a0c7410025 0x1cf4009474f8e9e) (w 0xe0c2e3863a8e7b 0xc1c46048dd8c02 0x21c623e88709183 0xda246fc42308b9)) (q (w 0x172430648e19192 0x238e31482350c1b 0x4f609f800d0279 0xe3c09fc7530025) (w 0x239614183128ea7 0x1e222f5c87f0bd5 0x39a473c7f30af6 0x1ce400948e9815e)))) (q (q (q (w 0x18462e686108e73 0x2012475c1f90481 0x23b63de878b05d6 0x1e6a477c1c905cd) (w 0x23c63c7878b08d6 0x17ca479c6a10d3d 0x1a6c2fc45cb8b96 0x207a2f9c1a30c26)) (q (w 0x6da47ac7f90af2 0xe0a3a5c7fd0e96 0x1d940db48f78c62 0x15e43da4765906a) (w 0x15e439848358f4a 0x1cc247dc72311f3 0x23fe38c88fd8af6 0x171e0d185c70c01))) (q (q (w 0xaae1c182ab0c76 0xb54009804f0489 0x7dc1928321016a 0x240627285568c03) (w 0x154190490389be 0x198a483c323120b 0xb9a484c23510e6 0x8fa485c199033a)) (q (w 0x814290490d840a 0x1f2c2ba87c8921f 0x1e142bd87ca9223 0x1e3c2bd881e9227) (w 0x1ef42bf87c8922b 0x246605a8012922f 0xda248dc4d30a3d 0x1a9c32248e391c6)))))) (q (q (q (q (q (w 0xfdc48fc663123b 0x248e35086569243 0x17c2492c4d30ab9 0x24a61fb89278c92) (w 0xafc2248151018d 0x20c42bc87fc857f 0x24b60e484fa9257 0x1c4a497c1c90489)) (q (w 0x1c2a498c331065e 0x592499c7af065e 0x17cc17c493590d2 0x1cd400945f3905e) (w 0x242e4858012926f 0x31a3a3c7470025 0x12e40aa40c7856a 0x1c1c08d88089273))) (q (q (w 0x137c27285549277 0x8d44458164927b 0x11f420f845e927f 0x7460cc81d0883f) (w 0x1ebc39581190e15 0xcfc14483209283 0x25162e486829287 0x251e3b7846b0efd)) (q (w 0x1c1c41084a91011 0x87411485209293 0x138c1f485389297 0x253e443853e929b) (w 0x254602580510131 0xf124a9c8cd06cd 0xae4191495583d6 0x22e418949578562)))) (q (q (q (w 0x1a642dc495986ce 0x68c00285f712b7 0x8cc304836892bb 0x16ec2dc800492bf) (w 0x16ee47986808b73 0x1a0630b86a10c15 0x186a4b0c43b0989 0x149c2d145cd8b9a)) (q (w 0x67c26f84d48c37 0x258e02b852489ab 0x14c292496580aa 0x14b428f496780a2) (w 0x21fe43f864492d3 0x172634185c90c51 0x902341c2eb0e39 0xc4a4b5c21d0446))) (q (q (w 0x221c1194287850e 0x1dec12686c4910f 0x12724b6c22f049e 0x253c11a496f8846) (w 0x25c619a86fe929f 0x117c4b9c441071d 0xa024bac3e7115a 0x6ac18549778362)) (q (w 0x185c350864692f3 0x221e44385408c2f 0x25ee17081dd03a1 0x1b4c009497d85ce) (w 0x173c34e85a28da7 0x144ad86308b9f 0xb042b946318706 0xd4c0a945af8b5e))))) (q (q (q (q (w 0x694009495b80c2 0x25fe14b82e6834b 0x68a4c0c297064d 0x238426648dd91ba) (w 0x260e20584d091c3 0x117a4c2c66d0d0d 0xf3424d49878846 0x21c44464989896e)) (q (w 0x262e2238554911b 0x117a4c6c4210932 0x13324c7c4630766 0x264e0b0899190ea) (w 0x265624e83e10931 0x13524cbc2970ab9 0x1a842f6499989e6 0x267646c83149337))) (q (q (w 0x19524cfc33b06cd 0xea2e7c4890b9e 0x7a432ac021076e 0x195e4cd865683d3) (w 0x266e15b82c10641 0x58c4d0c87509a1 0x269603884031347 0xea4d3c11902c1)) (q (w 0x76051809f003a 0x26a624588d30999 0x19aa4d5c5330a39 0xa5c2ab4985930a) (w 0x6dc2988514935b 0x247c1f949af8ade 0x129c37c49b189a2 0x26d64d081609367)))) (q (q (q (w 0x26024dbc4010a79 0x143c27b49b98412 0x13424dec1c31377 0x76c0e849bf87fe) (w 0x270e2bb877e9383 0x1d9a4e2c6650999 0xc0c17249c78af6 0x18ec1c149c98382)) (q (w 0x272e01881068c77 0x26ea4e6c38b07a5 0x7160db8539038a 0x26bc27a802d09ed) (w 0x15bc2b581c50356 0x26ee1c584d30aaa 0x228a4e1c9c30ef1 0xe8422e49cf8412))) (q (q (w 0x274e43a816093a3 0x2756337862d133d 0x275e22e802b08bd 0xc4a4eac9d50999) (w 0x261426549d9866a 0x26f414e49db8a7a 0x8844e78539036e 0x70c4e349dd89a6)) (q (w 0x14c40db850f09ee 0x1a8432388510ef6 0x1cd4252859d0d3e 0xf1c3b985270eee) (w 0x2c43b689dd0a4a 0xe2c22e845f0722 0x157c39a87771376 0x1dfc2ae84430ade))))))) (q (q (q (q (q (q (w 0x134c2aa856b0f02 0xe7c27a46479386 0x134c0d589af138f 0x6dc28789c6935f) (w 0x1dc432389af0a72 0x1cd43bb89bb0716 0x134c2aa856b0ade 0x15c48c46479386)) (q (w 0x111c323898d092a 0x134c4dd85550aba 0x191e3bb87351386 0x26d248cc9d713a1) (w 0xac17249af824e 0x271e20085409377 0xb844e8c02903a1 0x6b44e849dd85be))) (q (q (w 0x15ca4e8c2df05c2 0x277e2aa855d056e 0x14cc4e189e189a6 0x191e3bb8647071e) (w 0xb924f1c17b0e2d 0xbfc16f49e583c6 0x27a6105852493cf 0xe0a4f5c1c309ed)) (q (w 0x162c2ce46358c6a 0x132c335866d0d46 0x1dfc3b6840113b6 0x42a335c781094a) (w 0x199422d84cf02ce 0x1a7c28a86a109ea 0x15cc161859d035a 0x167234fc55f1156)))) (q (q (q (w 0x16442c6853d0b76 0xa341ce81ce8b77 0x14540db84f509ee 0x27be4e7829c93db) (w 0x13d427b839d0386 0x27ba4f8c1ad09a6 0x13f422d839d05ca 0x16dc46089f103c2)) (q (w 0x1a7c2ab89ed035a 0x109c36a876d0802 0x19ac232894708f2 0x14dc2928781094a) (w 0x1cd41c783e30a66 0x134c32385270eee 0x19ae3bf877b1386 0x1a7e27b802d073d))) (q (q (w 0x107444b48c189ea 0x13f2335c6470cd6 0x225a43dc4f510f6 0x191c33587710846) (w 0xf4c4f4466b8ee6 0xe7c0e784fc93d3 0xa3414889e9000e 0x134c460850f036e)) (q (w 0x108420e843d0aae 0x19ac298852f071e 0x134c32387770e6a 0xf3c29146479386) (w 0x27a6093848c8cd7 0x1b5231cc6390705 0x119423c845f01ae 0xfd448f84ce93db))))) (q (q (q (q (w 0x248649084d093df 0x127232dc66d0cb5 0x1641e949f1826e 0x24624f9c51f0a3a) (w 0x87410549f58886 0x2c400943198632 0x1cd444b845f13ae 0x15742aa844300b2)) (q (w 0x191c269851d1236 0x56c4d949f79386 0x27b405a80ad0996 0x198c44b839d0026) (w 0xe4442886450d4e 0x1ddc39a877f10f6 0xc643b6877b0802 0x277a18cc7350aba))) (q (q (w 0xf943b883190b62 0x27dc1c783cd07c2 0x1641e387770ee6 0x270c48d84d30a3a) (w 0x1c40b143198c8e 0x1c449481628c8b 0x31e05680c68d4f 0x73a150c19d0541)) (q (w 0x13942b841cf8332 0xa7e0ce829e8ae3 0xa8a105c19b0415 0x67414e42a3833a) (w 0x1cd627288aa853b 0x144a2b9c4e50ae5 0x138428a451389c2 0x14e627185388a2b)))) (q (q (q (w 0x16ba455c19d116d 0x136428445af888e 0x137626e85688a13 0xf2a1cac37b0729) (w 0x65c0fa43cb86fa 0x142e26c850a83eb 0x1062294c4db0a51 0x6540dd441986fe)) (q (w 0x107e06b841e8377 0x17ca2b4c0d91391 0x69c30045f38ec2 0x71600581c48c03) (w 0x122e1c5c30009 0x16f400245c58b8a 0x16fe2df80048b7b 0x68a002c5c10009))) (q (q (w 0x17e40d145c18bee 0x17e62fd81a28bef 0x68a2fdc5fd0345 0x18cc1c141a38bfe) (w 0xe0e31b83828bfb 0x16222ffc68f0b11 0x1a4c2c446338d22 0x179e35085e68b13)) (q (w 0x17822efc6970bbd 0x19b42f445e18cda 0x178e31785e28bd3 0x174a317c6990c79) (w 0x1a642eb45d38d32 0x180e34c86028baf 0x16f2303c6990c0d 0x1a6c2fb45bd8d36)))))) (q (q (q (q (q (w 0x17f634d85fc8bef 0x17e22dfc68d0b7d 0x1a3431a45f98d1a 0x1633e80048c6b) (w 0xe0a2fdc67d0bf5 0x198432943838cfa 0x170e33085c28c6f 0x187a31cc6610c71)) (q (w 0x18842e2461f8c42 0x6660cc80128b8b 0x4a0d4c1a90025 0x66c009419f833e) (w 0x6760ce80128337 0x4a0d3c1a70025 0x1c5400946218e86 0x194e3ab80128c7b))) (q (q (w 0x4a330c75f0025 0x1bdc009466d8eb6 0x4e3b180128cfb 0x6da005c00b036d) (w 0x440db400f801e 0x6de27285ae8023 0x7122d7c1791349 0x73414e41c589c6)) (q (w 0x6741ce842a8d1b 0x235c189468f8172 0x1a4e08e89d88d23 0x74234bc2d71155) (w 0x2c0ce4699803e 0x17242a0469b801e 0x1bde0dc82e48d43 0x262a348c6910bd9)))) (q (q (q (w 0x10f42ae47158876 0x249c0b1443d8aae 0x171a3abc3f90e87 0x236c246475b8672) (w 0xcd4254811d0b46 0x1d7e1c8887a891b 0xda23b1c0b30855 0x2c49b46a18d42)) (q (w 0x156245bc00f0022 0x1d0c1fa48db882e 0x2176141885c8e87 0x122a494c39d08c5) (w 0x215c1b3498b8cae 0x26ce1108538934b 0x32423049c38a4a 0x276601281989393))) (q (q (w 0x27b629486390cf1 0x27de1b585c90a85 0x22da4fcc02708c5 0x60c47048b78eee) (w 0x5e00b839493f7 0xe3a4fec5750efd 0x122225ec4bd097e 0x134c20b851d078e)) (q (w 0x18b432649ff8632 0xfcc31f80169403 0x11d426385fd07ea 0xfce0c38366802f) (w 0x118422e80b30859 0x280e33b85288c7f 0x28161cb850d09e9 0x122a503c9e30ed1))))) (q (q (q (q (w 0xe144f94a09882e 0x11841cb89fe9417 0x1d9c29e80dd0a4e 0x15dc2bd85910ef2) (w 0x198c33488d1128a 0xf3c4f94a0d88ca 0x134c20e868f0a3a 0xc04230845f05c2)) (q (w 0x1de43b3852701ba 0x1e042bb857b0b76 0x133c4f187690b66 0x12143bd8401141a) (w 0x27f43be894708ca 0x16ee3bf84790daa 0x191c4f1c4d31409 0x28363bc877d140b))) (q (q (w 0x24dc1ce81cd09f9 0x27cc18c83cf084e 0x24de26989e30a3a 0x15ec3bc8767141a) (w 0x1df44a384850aee 0x16ee2dd877f13fa 0x276c1cb84ff10dd 0x1de420085270c8e)) (q (w 0x134c50589fe93b7 0x1de446889db090a 0x132c2bb88970cc6 0x27f43be877f0802) (w 0x281449b45bb8b76 0x225c3bc8767126f 0x1dec4edc5770af6 0x1df4242877f0b76)))) (q (q (q (w 0x134c28e45bb93fa 0x1de400b83c713ff 0x1284251876b0eea 0x85c29e4a0588d6) (w 0x22dc0608108842f 0x1abc28883c30316 0x121c322853510de 0x17d448e80170e2e)) (q (w 0x14f41cb86890cfe 0x12943c085270c8e 0x11ac23284a70df2 0x11e436a84c70992) (w 0x1284251876b0eea 0x19fc10b40178ef2 0x1dec00b8a05123a 0x19dc3be84c7094a))) (q (q (w 0x1dac3ba84750c6a 0x37449b84a10946 0x15ec2c887790ece 0x251c23c86d50aee) (w 0x27f43be84850efe 0x1d7c42840178b76 0x14744f983c7070a 0x16cc503421789a6)) (q (w 0x15ac20e85548993 0x1abe06e84608cef 0x27f43be89db0efd 0x15b42ab46d5890a) (w 0x144445b875f851a 0xe5c269886f0a6a 0x1df432387790efa 0x16ec252878113fa)))))))) (q (q (q (q (q (q (q (w 0x15ec3b388970aee 0x247410b47678efe 0x1d9c26484d10cc6 0x1de436a877b0802) (w 0x12943c080170aee 0x12144fe877d0b76 0x12c200bc77f0eee 0x147210bc6350cbe)) (q (w 0x3a258c52f079a 0xf9404d44c986a2 0x18d607089288b77 0x117232fc5c70ce9) (w 0x230c2664675872e 0x232426646d58b42 0xefc22e476786ce 0x108c18c839710de))) (q (q (w 0x15dc2ba87790efa 0x5c3b8877f112e 0x4dc1e8849a802f 0x1dc601981ee8633) (w 0xfd23bac0c70219 0xe6c27e4777878e 0xed427b4779839a 0x1cd44e8477b89fa)) (q (w 0xcbc4fd47818ae6 0x24a61608572916f 0x134c4ff83e113e5 0x251e1ce8460926f) (w 0xc9c19282b3053d 0x276e342816093a3 0x155a4fdc3d112dd 0xc924fec56d0522)))) (q (q (q (w 0x281e1048a05825e 0x1564506c11311c9 0x342154a0f8932 0x7fc29c4a1187a6) (w 0xc92509c5250a3a 0x18fa50ac34103fe 0xb7a31fc387072e 0x262c0b04a17852e)) (q (w 0x5e00b87729317 0x1dce25c84b5071d 0x147429283ed1365 0x28661cc84609367) (w 0x13dc27a802d039d 0xb9415882a09437 0x3844a34a1d85ce 0x11041f38852943f))) (q (q (w 0x2886299838e90a7 0x1262511c33106cd 0xcc41b44a25825a 0x26ae1e689aa944f) (w 0xc8419280b5053d 0x37c14a82e69453 0x28b6019810e9457 0xc824a9c9530b41)) (q (w 0x1572517c29703fe 0xf9c1c74a318852 0x28d614b83229467 0x277251bc0650131) (w 0x57c2454a39852e 0x28ee110820a82bf 0x126a51ec9850a81 0x15842d04a3f8ee6))))) (q (q (q (q (w 0x29061c384c28ac3 0x290e12982570b8d 0x3440b24a4586d6 0x29261f08972948f) (w 0x117a525c1371371 0x1272526c42701be 0x19ba527c429026a 0xacc14e486790ce)) (q (w 0x294e14d832694a3 0x289252ac98509a1 0x10e42164a258852 0x29664c2854294af) (w 0xc5252dc40b1306 0x5c3b648d591aa 0x102c51e8982802f 0x1ae1f2806a8edb))) (q (q (w 0x14e243dc4d310f5 0x28f62d285730362 0x297601480b30331 0x297e29085490481) (w 0xaaa530c2030649 0x75410a83db0866 0x1c6210ac1450286 0x12bc4ea42ab82f6)) (q (w 0x11941c889208867 0xc9a4eac45f08c6 0x134c2924a63840a 0x299e19a85a294cb) (w 0x902284c5090b31 0x29ae03f8a69840e 0x29b623c82f70ecd 0x1712537c6090465)))) (q (q (q (w 0xd9a538c11f0246 0x1682539c2f1066e 0xab619b8367055a 0x29d6124824b0b81) (w 0x72c27e851b0489 0x48409285c294ef 0x22de25388b68243 0x29e619582ef06cd)) (q (w 0x29ee124824b0345 0x29f619282b3064d 0x1e4c008800f0e71 0x2a0617a85c694ff) (w 0x155253fc00b14fd 0x224a541c4430872 0x81c02d4a8590ea 0x2a261028324950f))) (q (q (w 0x13da545c4d31505 0x10e43b14a8d837e 0x122646984888ec7 0xf8c1e948d3899a) (w 0xfd2547c5250a3e 0x1e4c53f4a91923e 0x1c640ba878e94ff 0x2a5614d83229527)) (q (w 0x26c04f81e50ca9 0xd4c1a88a7e952f 0x564055815c9533 0x7b41e1801c8157) (w 0x10043c4401d8146 0x27fc26989c29537 0x1ce44518a309387 0x2a7e0df823e953b)))))) (q (q (q (q (q (w 0x2a8619280b50641 0x2a8e182830714fd 0x1bd2552c11b02c5 0x297423041818302) (w 0x110424c4aa788ba 0x295c2304aa9871e 0x2aae058819c94af 0x127424d843b1465)) (q (w 0x155415b829c9467 0xecc1d04aad8aba 0x2ac6231845f155f 0x1572559c4230ab9) (w 0x2ad62118555056e 0x1572107c20f12b9 0x25762118ab5053a 0xb92554c9951551))) (q (q (w 0xc8c3d24ab78392 0x91255cc3290662 0x73a55dc19b0332 0x2af627a84fd03c2) (w 0xc94193833f053d 0x1a063408310853f 0x28ee2928a3b0a39 0xe3a55fc3bf09f5)) (q (w 0x18241184ac1872e 0x117c0138aae8c13 0x8a429c4aaf88c6 0x9401384fc9587) (w 0x117c1cb8aa8958b 0x13fc29f4aa988c6 0x2b261cb8460958f 0x13f2565c46508c1)))) (q (q (q (w 0x2cc2ac4acd8056 0x2b46116800e959f 0x2b4e28f83e30a49 0x1ce039807b0d59) (w 0x1cc390806f0d71 0x2b56202854280e7 0x2b5e3cb8585106d 0x2a462008a9109a1)) (q (w 0x1ad256cc0670145 0x2b6e3e0871d02f2 0x1c3256ec07b0e45 0x2b7e3d8872d0232) (w 0x147a570c4af0999 0xe7c55e4ae38a62 0xfd2572c3d3000e 0x2b0c1924ae78802))) (q (q (w 0x912561cad30a3e 0x2c3304ae9840e 0x2a575c82d001e 0x1a6a576c26304ba) (w 0x1cf2577c26304ba 0x1cf63d6800f0016 0x2c0cd8199047d 0x1ca40074af1801e)) (q (w 0x2bd6394800a95e7 0x2bce57a8af30c79 0x276257ac04f0105 0x2766120823f009e) (w 0x276239ec0110e79 0x445784af79542 0x2bde57b832495e3 0x2be63948af103ee))))) (q (q (q (q (w 0x10b2300c2230c01 0x2bca57dc4910876 0x1d02579c7290022 0x89428f4afd8022) (w 0x2c0078afc95ff 0x3641734afd8f86 0x10f439a4b01838e 0xb541844b038aae)) (q (w 0xe7a582c1dd0562 0x134c27e4b078ef6 0x1f141c987bc9613 0x2c2e26984f68727) (w 0x8fa586c2b90641 0x28a2587c1e303ba 0x10ec2154b11869a 0x2c5629a851e9627))) (q (q (w 0x2c5e0fb896b0649 0x8f2586c2b11619 0x1fba11ec1e303ba 0x1c4a58cc4030816) (w 0x2aba58dc4a5094e 0x11e43714b1d8c6a 0x109c5584b1f9026 0x2c8e0e382e69643)) (q (w 0x2c6c38284af1029 0x2c96029896e9637 0x236a547c205151d 0x2c6c4a448db8abe) (w 0x11e40c2876c9293 0x2b140e582428edb 0x2ca60c48726964f 0xfa41dd85470821)))) (q (q (q (w 0x8c01482428a8f 0x6ac0d88af89657 0x2b8a57cc229044a 0x4c424d4b2d83f6) (w 0x16428e4b2f87a2 0xe1420a4b318a3e 0x15419144138826 0xadc160899b082b)) (q (w 0x2cd620084ce9667 0x64459bc0350211 0x2cee02b81389673 0x1262207c40f071d) (w 0xefc28a4b3d8266 0x2ca659486ac967f 0x2d061df83b310dd 0x6fc14e800d1475))) (q (q (w 0x2bcc28784f70386 0x14944e18221139e 0x1bd24e7c4d313fe 0x1234115822902b6) (w 0x28ee39985270a72 0x6ac0fd85151435 0x2d1614c88fe9687 0x23ea5a3c1eb05c9)) (q (w 0x1645a2863d073a 0xe7c004842a968b 0xe74213863c9693 0xe3c1e68b489697) (w 0x27cc214863c9693 0x2d2c5a483850736 0x1645a2855d087a 0x2d1626987290a32))))))) (q (q (q (q (q (q (w 0x284421483d10c79 0x15542d289de9423 0xe1c1cb839b1422 0x2d14569851f0e52) (w 0x2aa41cf4a1189a6 0x2aa600480b50162 0x23040d58ae30a29 0x2aa431e839d038a)) (q (w 0x10842aa856f0ad6 0xe3c21e851f07a2 0x1ca45a28ad31422 0xa5c50d41c589a6) (w 0x145451d871b15f2 0x1c5428f8af315c6 0x1ca4569838f087a 0x70c47f456b89a6))) (q (q (w 0x6ac29c850f09ee 0x15542b7844b0ad6 0x15c1cf841d0cee 0x71439283d3000e) (w 0x147c5698a11071e 0x134c39483c7168a 0x15542b789ce838b 0xe2c21e841d0cee)) (q (w 0x2c0c170444b89a6 0x145450d828d0ad7 0x2d1c27b49cf835a 0x2bcc2ab829d0386) (w 0x277c22d89cf0ae6 0x112c1c7852f0a66 0x341038209073e 0x27fc1108729000e)))) (q (q (q (w 0x273e26981c50a4a 0x2d2c2258a2113bd 0x27fc2698729073a 0x7164e788fb038a) (w 0x7160e2839711f5 0x112e297850d071d 0x112c28a83851385 0x155c21e89cf8ada)) (q (w 0x27fc55e8af3051a 0x1c02c82070402 0x134c27e81e10e52 0x82a508c1c510de) (w 0x2e4148863d0396 0x273a510c5550aae 0x14645798a210ade 0x13f40f087290442))) (q (q (w 0x28440e2886f09a6 0x297417088fe8a33 0xadc15e856d13be 0x1ca40d88a210ade) (w 0x28440e284d309fa 0x1a36346863c856f 0x10f42b949cf8172 0x28444e78a218aae)) (q (w 0xadc579859b03fe 0x21bc26984fd03c2 0xa6455e49cf838a 0x1a3627e868d0012) (w 0x10a428c8a0b0a29 0x28440fd868d0aba 0x78415b8af303fe 0x71443784d309fa))))) (q (q (q (q (w 0x19fc56a87208a33 0x1ab4128823110e6 0xf0c31e8ac5013a 0x1cb428a85190776) (w 0x15744e787330b62 0x7ec0ff87170d1a 0xadc579821b043e 0x6e427f81f11422)) (q (w 0x21bc26984fd03c2 0xa3447f42b7838a 0x14d4579856d0aae 0x71443784fd03c2) (w 0x146626982b70a3e 0x6c40e48af90539 0x1cc128894e939f 0x1a344b3809d0d5a))) (q (q (w 0x13f40dc886f09fe 0xadc28f8527038a 0x23fa346c71709a6 0x155c4e7868d052e) (w 0xe1c1dd83c30ae6 0x21bc27e81e10a2a 0x8940d8872d038a 0x146456985390456)) (q (w 0xf0e26982b70a3e 0x18f4026805702b5 0x123437a8ae50396 0x1c6c20e84210e4a) (w 0xa4415982b50aaa 0x1c5421e856f051a 0x1434571844b15e6 0x1ca428c87330786)))) (q (q (q (w 0x71443784fd03c2 0x149c29283c715a6 0xa4626982b70a3e 0x112c57982930879) (w 0x13f40f0872915c6 0xadc28f81c510de 0x21ea1e1c29109a6 0x2bcc29a89df070e)) (q (w 0x78439480b90526 0x147c0e2886f09fa 0xf0c14884d3056e 0x2bcc29a85728523) (w 0x6c42b685388897 0xa442ab843d0896 0xadc28f8ad30786 0x71443784fd03c2))) (q (q (w 0x15c0a041c589a6 0xb7c0408aaa8523 0xc9215bc24305ca 0xeec28a43c38682) (w 0x11ac23786e48897 0x1bc4236881e88df 0x11e4370446d88de 0x11e4367448d8ff2)) (q (w 0x15b605c82a08a33 0x11b6236848d1009 0x15ce22e83b51231 0xa82346c051047d) (w 0x1c5e17282df0162 0x253e1a9835115e5 0x90a459c2071165 0x714397468d8d1a)))))) (q (q (q (q (q (w 0x15dc2ba872b139f 0x79c0f082429417 0xc941018aaa9423 0x12644a44a3b8646) (w 0xedc01c4aa9893e 0x2b96230810f005a 0x1e2a44fc89f1651 0x2a6c3cb478b9132)) (q (w 0x9bc13a8a7e9133 0x2be60bc878e9537 0x1342594c0c10221 0x1ec5484b458802) (w 0x2be657c87189693 0x232e19781831195 0x2bea3b1c4570ec5 0x1340354afb816e))) (q (q (w 0x2a8e1808aa280d7 0x123244fc89f15b5 0x4434d446f88de 0x1a6e0708b22891b) (w 0x2c724efc93d13bd 0x7845a34adb8046 0x2140038086963b 0x21e0c38a6c810b)) (q (w 0x27e239ec7ad0e79 0x2409c49f98046 0x134c34f4139800e 0x231c266469f90de) (w 0x1fd420186ca94db 0x1aac20187009647 0xbfc17d8af0968f 0xe3427189f29697)))) (q (q (q (w 0xe842304b4d89be 0x2d4601182e4969f 0xa6457e81f9034d 0x1544ec4b53851a) (w 0x13dc3bd851496ab 0x13fc1c8892c96af 0x2d6e0fd823e96b3 0x2d7641e85011091)) (q (w 0x82a5afc4011031 0x2d8628f851d00b2 0x1f9a32fc65f0a15 0x2aaa5b1c6bf080a) (w 0x2b4c29c4b658056 0x4455d4b678a3e 0x3c00886529577 0x2bb6131825d15da))) (q (q (w 0x2c00780110025 0x13f25b5c83116d3 0x15bc2ad4b07960e 0x15be057813a8ab7) (w 0xb825b6c0af0645 0xa5c5814b6f81ba 0x2dce01580e496e3 0x2dd651c81db142d)) (q (w 0x22a5a5c4df1695 0x440cf408b8baa 0x175626f800b001e 0x6625bbc2890919) (w 0x2dee0078b798022 0x2df638884a91025 0x4ea2fdc5fb0c39 0x1876550832500ae))))) (q (q (q (q (w 0x15525bfc20515ed 0x108c4eb4b818846 0x45c08a85c49707 0x2e1606685c4822b) (w 0x4cc24d4b878c76 0x27c61e889f09713 0x2dda5c5c26d0481 0x2e3619383250696)) (q (w 0xc825c7c0810489 0x2bc1934b91852e 0x285c01482e09727 0x290c31d4b95852e) (w 0x118c1d98972972f 0xecc2414b9988be 0x2e761f685209737 0xc825a8c02516a1))) (q (q (w 0xd045b34b9f852a 0x2e8e4b388829743 0xb8257fcaff16cd 0x72416f4ba581be) (w 0xb940e18b76974f 0x70c5834ba985c2 0x1cac2bb87309757 0x122c46d85a0975b)) (q (w 0x2ebe2bb872a91b7 0x158626688c30ac1 0x1cbc5d8c5750e61 0x2ed61318a9e9767) (w 0x17525dbc13513b1 0xb7a5dccb0d161e 0x13f40f58ba916ca 0xc8a5b2c1c309ee)))) (q (q (q (w 0x1644b74bbb8692 0x443694bbd80aa 0x1ba400586e9001e 0x2efe22a81648dd3) (w 0x66a5e0c1f71541 0x28825e1c0110016 0x2f1e17f8bc58baa 0x44007800b0e8d)) (q (w 0x4643824bc98fd6 0x1d3a5e5c1631126 0x2f3600780110016 0x47608e81270de9) (w 0x5c60b881750d7d 0x2f3e119888b1125 0x194a5e6c8171799 0x209400780110016))) (q (q (w 0x2bae0088aea97a3 0x12625e7c06f179d 0x2f4e21189951732 0xed61da83bf11bd) (w 0xee61d883b911bd 0x1c5446f84ef0ae5 0x25bc1da838f1492 0xefe2118499132a)) (q (w 0x13be59a807b10ed 0x14fa2b9c07b07f1 0x16a424a4a49909a 0x108c5de83d10a42) (w 0x2f5e555845e97ab 0x2c525ecc16d0e4d 0x146c4cb4b1583fe 0x4d45278429064e))))))))) (q (q (q (q (q (q (q (q (w 0xbec5178bc68a37 0x93c1b44a4f86da 0x2f761e6852097b7 0x2f7e28f854915fd) (w 0x14e2567caab159d 0x1ec49f43ef87de 0x2f8e221857097c3 0x55c0a980670981)) (q (w 0x1440238ad097cb 0x25b442787c695a3 0x25b60f1827c909f 0x2f9e19082d5047d) (w 0x117a5f4c2970ab1 0x25e25f5c0b90162 0x6e45ab49798362 0x7c410582310356))) (q (q (w 0x134c4ff891b00b2 0x1bc0b14bed845e 0x10043f14bef824e 0x5ec3914bf18a82) (w 0x2fd6255863897e7 0x1d6a5fbc2f707e5 0x8a457b475b866e 0x81428f8b6717be)) (q (w 0x2fee273889097f3 0x18ea020c04103e9 0x14925fec4ad0956 0x10411a4bff87a2) (w 0x2ccc52e40418462 0x265c4428a171442 0x29765b889ad052e 0x2fd24dfc475137d)))) (q (q (q (w 0x149c5984b33895a 0x1a06340823097eb 0x30060e680d905c9 0x226c2ba8a5d1005) (w 0x2e9c4764c03900a 0xd845f9836705d2 0x30162878a8c91db 0xa3e095828f0645)) (q (w 0x2224196832b1501 0x14fa540c24f06d2 0xac27f8aab17ea 0x13f427b82e505be) (w 0x2fd656e87e28a7f 0x13dc5ab81eb0a7d 0x301e599859c8a7f 0x2adc16f80271555))) (q (q (w 0x79c0f58a110d1a 0x22f40e484fd16ae 0x28445fd87fe9423 0x257a5fdc89b0a76) (w 0x16da4afc33117ea 0x2fc25fac59b0a76 0x218c3914bf18a4e 0xb9421080c90fee)) (q (w 0x13dc3bd81eb071e 0x1554146874b0386 0x14cc29a85a50aae 0x14ec3fe87a517da) (w 0x1fe45f988911136 0x215440285751006 0x2d943a545a590e6 0xa5c2d38907145e))))) (q (q (q (q (w 0x2d963fe89fd135a 0xcb42c9867b1491 0xda41b58a81080e 0x1694311867f0b2e) (w 0x2fcc4018b650f4a 0x1fec44d88910aea 0x2fec3b787bd0e92 0x2fd440388050ff2)) (q (w 0x2ae409987028b4b 0x15d44024a498676 0x134c4014a819006 0x2ae640288910aea) (w 0xf7429545a58b4a 0x29a64b38a688a57 0x12bc3fb8a250e05 0x2842512c49f094a))) (q (q (w 0x14ec44d88911572 0x1694127876f16cb 0x72c46245a58f7a 0xade34682b697db) (w 0x1c0a475c07f11d5 0xca419d83230256 0x2fee25284ce97eb 0xe52604c5c517f9)) (q (w 0x2d641fb4c0b8c82 0x1fe456e8ae696b3 0x2882606c3c715bb 0x231410582990362) (w 0x2fc4607c91b1662 0x14fe29d853f039a 0x13f458381eb1375 0x14924ddc4f716ae)))) (q (q (q (w 0x6e411881f1181a 0x184448e87e31376 0x14ec29f86890cfe 0x226c5b2876f0ff2) (w 0x20142ba88031122 0x16942d98ab91806 0x26c40b380a28a7f 0x270c29c83c70456)) (q (w 0xe441c283b1076e 0x13fc2c8886f0d3e 0x2c1e28a88c08d3f 0x2b741e389c3070a) (w 0x1a7c4db867f123a 0x7340e18c0f0a4e 0x1aec3f189bb0802 0x300c29f824704a2))) (q (q (w 0x1fe42d9853b1572 0x224444d8b650ede 0x169440285751006 0x29dc1cd838e8a7f) (w 0x1fdc46284b1158a 0x157c2d084a5144a 0xc44141843d0aae 0x246c28e8b3103e2)) (q (w 0x1ef419887f90ffa 0x20042d888070b6a 0x28945f6439b8a7e 0x15142d18a6909ee) (w 0x1fe41cd85270a92 0x201c2da87bd0662 0xe6e29f88010b62 0xe6a2d2c1c70485)))))) (q (q (q (q (q (w 0x188c312861511e6 0x2d442d2439b89a6 0x228c5fa88c48b4b 0x16d43de85b1100e) (w 0x23842c685a08d3f 0x2314571800e8d77 0xc443bc81f11756 0x1084141828d071e)) (q (w 0x226c3fe8a0f0aae 0x127c31186151122 0x12c42ba8803144a 0x23cc35d84a50fee) (w 0x300c3d28a270c4a 0x16d43de880517e6 0x2ae42d888070ff2 0x257a3bcc53f1002))) (q (q (w 0x157c2cf852903e6 0x12b459986790ef2 0x231c3b789bf0d76 0x18ac1cd87e311e6) (w 0x1fec3e88a270c4a 0x1fe45f98891100e 0x15d440185b50f7a 0x2ae460187a5100a)) (q (w 0x7ce29f88010b62 0xe8c294c5451181 0x29ec0f88b330a3e 0x231c3b78311099a) (w 0x188c315839b0c2a 0x16342ab83670506 0x1f442af858f0ace 0x224440387490ff6)))) (q (q (q (w 0x16d43de87f917e6 0x1e9440285751006 0x20042d88ab91806 0x23b22a2c1f30a7e) (w 0x30141cd874b051a 0x16d43de87f9165a 0x15d440188911136 0x2ae460187a5100a)) (q (w 0xe6e29f88010b62 0x254c351859514d9 0x26fc4f646798b42 0x18ac47988c70b3e) (w 0x14a460746bb8c4a 0xba45998c010746 0x29cc1b386e114f6 0x12b425586bb17ee))) (q (q (w 0xe6c3b782490cf2 0x300c0f985450fc6 0x1d243fd87d11572 0x224444d85b1100e) (w 0x16d43de87f917e6 0x200440285751006 0x16343b341f38a7e 0x22ea1cdc6790b1e)) (q (w 0x11bc4c845298506 0x25fc06480d902c2 0x1a7c2528723039a 0xc8c48387f70226) (w 0xcc43d282971492 0x2fcc40181f30652 0x201444d88910aea 0x16d43fc88070f7a))))) (q (q (q (q (w 0x7ce29f88010b62 0x280a237c1230b71 0x14bc5ee453f8bf2 0x163e12d8ad48a8b) (w 0x17e62ae843d0855 0x19e6479892311b5 0x2fea34fc06d0485 0xea431846bb8816)) (q (w 0xfc21b80a5002a 0x133426785a107b6 0x5140a1816302c2 0x17a42e588c70d3a) (w 0x12bc18986190c2a 0x276a01fc3350232 0x58a052c127094a 0x1b4120414390aa))) (q (q (w 0x46418941459126 0xd9c164831287b7 0x8c41678310886f 0x1a02167c8730c2a) (w 0x188c45482c90596 0x11ba164c331059e 0x12942d042cf823e 0x13dc2938ac68623)) (q (w 0x168605c829c88df 0x19e22f4c19106f1 0x29ea318c4a5024e 0x239431846819666) (w 0xe0c2ff4631824e 0x17fe0fd85208707 0x1b862fe865108f5 0x1c8e10d82250a41)))) (q (q (q (w 0x27a206c40d081d 0x2cac555440f80ca 0x72455b82df0d1a 0x1d9e0f589ea8e93) (w 0xd9a3b7c07b1125 0x15fc42242eb85d6 0x129440947798af2 0x21dc26847f99092)) (q (w 0x1ff603887f28ff7 0x1fca454c2031409 0x15e43e548bb8af2 0x236e1c884fa918b) (w 0x4a62df85e50251 0x274a2dfc205002d 0x114e4d484cd08a6 0x114c22784511315))) (q (q (w 0x114e2fd833c889f 0x14822f2c04b02b5 0x134c38545378a6e 0x23961028b8e8bf7) (w 0x1b12476c1ff0a6d 0x257e58c86b90802 0x1f924c5c11b1325 0x133426884a50806)) (q (w 0x26ee0dc88da9327 0x5924e1c1ff15c5 0x27ae06789d380f6 0x1bc44f6c5750ddd) (w 0x28162ba88309407 0x4ea507c00f1785 0x1232512c011001e 0x29ea524c27304f2))))))) (q (q (q (q (q (q (w 0x129c4c541218242 0x29a649e882c9317 0x271a536c82d15d5 0x66416f49c7849e) (w 0x2cd44c289b694ef 0x100452c8b34930b 0x1b2c25286bc94b3 0x2b1e24f815a9573)) (q (w 0x188c43982d30469 0x204c2bd878c85a7 0x21242bd879c95bb 0x2c6624f84ce95d7) (w 0x50a5b2c5751039 0x1c3a0a1c6230226 0x49c2274b8f8aea 0x2f0e0e18716889f))) (q (q (w 0xb925eec5790e21 0x8ca5f6c1b905d2 0xdaa5f8c369061e 0x18c25f6c23517da) (w 0x1c425f9c8d70662 0x1cc25fac6fb0af6 0x70c50b4c039416 0x103e139840e980b)) (q (w 0x4ea606c06502b1 0x2eea09dc0070012 0x28a5ddc00f16ee 0x15d43644c0f87f6) (w 0x1c3a609c6c71823 0x240a04c15895e 0xca41164c17800e 0x306e09387829833)))) (q (q (q (w 0xa4260ec3591819 0x55260fc3f10156 0x41a25ac4b50186 0x67453b4c218182) (w 0x308e0ef82e494ef 0x2ff2227c4a5089d 0xb345f04c2594e2 0xb4c49a42cb8596)) (q (w 0x2f862be883a85a7 0x28b2613c5750fe1 0x17640694a2d8606 0x30a6252839a8bb3) (w 0x30ae0cb8195046d 0x215446b8623086d 0xa345b744378bda 0x3040854c2d85fa))) (q (q (w 0x20c45168b6905fa 0x30be2bd878296d3 0x8b2618c05d0135 0x134c5d54c338a62) (w 0x1940ff8c329757 0x30d61e985209867 0x206260fcc1f02b1 0x30e640f8c378aee)) (q (w 0x20f2540c7791501 0x443364c3b894a 0x237261ec00f0016 0x30fe3ac88270fb6) (w 0x1a62620c4a10c75 0x89c0aa469983be 0x308c0874c4386b6 0x31161c2887a9847))))) (q (q (q (q (w 0x1f2c623c5770f89 0x312e0b786fe9893 0x283a2ebc5d711ed 0x15f43ca4c4d8436) (w 0x5bc5e5457d8b02 0x1f94392870500f6 0x15ec5b54c4f8f4e 0xc141838aa318a3)) (q (w 0x129c3428aa498a7 0x5bc0bc86aa98ab 0x73e0e78b5698af 0x1cca552caa5189d) (w 0x2dba62cc7b71126 0x9fa3bac0dd0eea 0x1ab262dc1ad0362 0x1c6a0c0cc570302))) (q (q (w 0x1ae262bc7a300f6 0x283a62ec7ef04a2 0x269a62fcb6709c6 0x2a9437e4c6182de) (w 0x2d82632cbcb18c7 0x15ec3da4c6789c6 0x5e43604c698f06 0x1d2e2c3874a8d83)) (q (w 0x221e0f88527110d 0x1aaa0b5c16b0e0d 0x2b7c12886b30232 0x2a94349871a95bf) (w 0x313c62c84cf168e 0x183c46b85cb118e 0x1c02349c0730c16 0x8d2552c7f5007e)))) (q (q (q (w 0x2f2a349c0730d26 0x208438383350d22 0x1a4c3d487271276 0x2a92348c0731292) (w 0x1af2349c7cf0fd2 0x203a355c6ab18aa 0x69249dc70d18aa 0x5e45f74aa587a2)) (q (w 0x196c2e589e91572 0x5ec0ba86da93d3 0x5ec0c386ce968f 0x1b643b786ce830f) (w 0x210262cc6df0dc6 0x1d32635c7970af6 0x1d36008800f0016 0x31b60ba816f0d99))) (q (q (w 0x31b4367817f0de9 0x2dce0588b7282ff 0x268261ec8291879 0x21024d0c9eb0802) (w 0x11e43f949eb8af2 0x26844204c6f8dbe 0x268623686f1100a 0x1af6359876f0d79)) (q (w 0x31c63d8876f101d 0x31ce40981270f69 0x1ed23a6c80b0e99 0x31643b78c7588f2) (w 0x1aa262ccb1f18de 0x31bc20186c908f2 0x296a63bc4cd099e 0x8844ff4c798a02)))))) (q (q (q (q (q (w 0x12943fa4c7b94ca 0x1bcc23c884898fb 0x1c6c62b8c6298ff 0x318e63a86d88e37) (w 0x1fd263ac4af0e21 0x2c8a640c701095e 0x2c8e26884cd094a 0x320e63b84a518fd)) (q (w 0x2c8a63acc751091 0x309c3f94b239906 0x32162ba8a6c9907 0x30165408c051121) (w 0x133c637840110c1 0x6143674c87899a 0x5d43544c8982f2 0x1f8a644cc890d5a))) (q (q (w 0x160c40648bb9176 0x15e43fb4c8b8fee 0x15e43814c8d9026 0xb545ab47038e22) (w 0x27ae4f58800991f 0x32463f985770fd9 0x54c0ac84490189 0x12944c888629927)) (q (w 0x1cc42da89a0992b 0x3a422688bb0af2 0x63c13783789343 0x26840ba88f8992f) (w 0x1e8c64a87e491f3 0x1cc4af87fa9343 0x32662698a5c992b 0x25fa64dc341145d)))) (q (q (q (w 0x2dcc27e4c9d8046 0x70c26982e505be 0x12742a989b296e7 0xb6c5594c9f8936) (w 0x134c5ab89e1114e 0x2ac2650c423127a 0x328e1728463005a 0x127c0b08875190d)) (q (w 0x327c43ac4950226 0x327c1e88aaa993f 0x277465180c901c2 0x16d40f984231942) (w 0x8bc074817511f2 0x21d643a849c993f 0x27d2652ca8313bd 0x2a0c24149f5870e))) (q (q (w 0x27d64fa8734994f 0x1cc4af89d51921 0x1dcc222815d00ca 0x2ac409c83990906) (w 0xb5c4c38bd308c6 0x27d42aa85590baa 0xdb46508423127a 0x327c17d81f306ea)) (q (w 0x23e40ba80e90b6a 0x327e47c81f28aab 0xb945558bbd16cd 0x70c31a84d313ce) (w 0x32a621182ff0356 0x38406f8aa510e9 0xbfc6548ca30192 0x16d464f8ca98846))))) (q (q (q (q (w 0x15560ba80e90aaa 0x198c59a85b51001 0x1f8c252876f10aa 0x1e963fb88070f4a) (w 0x17d438d8863189d 0x1294277471b8cde 0x252438d8c868fef 0x1af41288c708e37)) (q (w 0x18442fa82350d7b 0x257c64884d10cde 0x57c627480780e6 0x198c2fa88d118ca) (w 0x252438d8c870cde 0x313e2bb882482bf 0x198c2688b23163d 0x1cc4af816310aa))) (q (q (w 0x56c0ae8113031e 0x13041f6866a82b7 0xd4c030820102b6 0x8ac1e985228cd7) (w 0x3242291c21f00d2 0x3196039895f1242 0x2ae440a8b1f1325 0x26a24c9cc771646)) (q (w 0x2dac252812708f2 0x5d43a687650e7a 0xbec2468bc69647 0x116c6228a3c98e3) (w 0x134c20e82e10aae 0x3143354a3d89c6 0x138c51e828d091a 0x2d5c0e681991662)))) (q (q (q (w 0x107421385b509a6 0x1cc43b8992988b 0x1fd463789a090ef 0x23e462287a49343) (w 0x15542da841702be 0x72622c0e902ea 0x21dc27d80650896 0x112e17380c908b6)) (q (w 0x120c0ad83850981 0x13cc0cc846100c2 0x2c0c22581cd05b2 0x109c20e82fb018a) (w 0x56c2a98c8e82b7 0xdd41b9836d1646 0x105c0af8c4505f6 0x23e42aa87a501d2))) (q (q (w 0x2d5a0adc5b502ea 0x278426988a705b6 0x229e1a98c968897 0x311617284f308c5) (w 0x16d438d88a710ed 0x31141cb8ca698ef 0x31dc064846308be 0x24f4492828d091a)) (q (w 0x112c2698b02992f 0x3a40ad893d192e 0x5d447c85550f4a 0x15dc3da415b8b6a) (w 0x3164403444b8f5e 0x19bc17285f50372 0x229c63b89930192 0x5d4074815f1646)))))))) (q (q (q (q (q (q (q (w 0x32463b4c598b6a 0x105c49e8ca3091a 0x8bc4ee828d18b2 0x23e42aa87a501d2) (w 0x130262cc15b02ea 0x8040ae82910a6e 0x21dc0d3806517ca 0x201a148c0c901c2)) (q (w 0xb45538be508ca 0x25f40dc8007182e 0x314117829105ce 0x148c0a9429185f6) (w 0xa442a9866b0282 0x10740af8b23018a 0x1e940748417084e 0x16d40ba88f90aaa))) (q (q (w 0xdb41ba82fb02b6 0x1044050429198b2 0x11942418c650716 0x117c1c886550732) (w 0xb5c5588aaf08c6 0xdcc14889f50ab2 0x16d40ad8c5906ea 0x23e42aa87a501d2)) (q (w 0x116c27e415b82ea 0xfec00e42918aa6 0x119422c84d109f6 0x203c31887b08823) (w 0xe441fb84011086 0x198c148841108ba 0x215419488d70c92 0x5941bc85ed0be2)))) (q (q (q (w 0x9d402e807b031e 0x21dc4d0871b1556 0x38406489e70b6a 0xa4617f81c305ca) (w 0x28c04c894d1161 0x1c6c0c7841180ba 0x77c11b85b503e2 0x9d40d589e70372)) (q (w 0x5942f8860d10ee 0x233a22cc9a100f6 0x44c18987b7094a 0x1074222891888bb) (w 0x11740aa80c5070e 0x63c02e83790652 0x16d4643871b093e 0x235c33184590506))) (q (q (w 0x1ec0b285ed10aa 0x21dc4d081a504ea 0x6b406480e101be 0x3172062c29105fe) (w 0x18442fa82350d7a 0x111603989930cde 0x28c456886d169d 0x57c222818f00ba)) (q (w 0x105c20e890b0b6a 0x6e40ef81c103b6 0xb841728ca30532 0x31614882ff018a) (w 0x5d407487a502b6 0x20520adc55511f2 0x21020afc7b7024e 0x13444c188790aee))))) (q (q (q (q (w 0x218435d86c88523 0x3a463f8479163e 0x13341488ab8888b 0xf042304445888a) (w 0x120a0f4c03b03d2 0xbec5e344598716 0x276c04c895e88bb 0x4dc024804f1292)) (q (w 0x77c1b883430226 0x27745ba89071372 0x29745d28c99033e 0x2e5417080c903e6) (w 0x16d464d845d142e 0x3840cf4523852e 0x148c0ad453781be 0x56e47c8175045e))) (q (q (w 0x1112291cc8516d5 0x20e2222c8550cc6 0x13222aac5750aee 0x15dc36444c986a6) (w 0x134414888790cd7 0x1c4235ec8550cc6 0x1d844178849007e 0x20fa38dc7b50fbe)) (q (w 0x100464047a58aea 0x1a4a403c4cd09a2 0x8c403d8c57032e 0x2cbc4094693846a) (w 0x212424f84a518ea 0x20e427787f29073 0x309a41cc8410026 0x21b626887a50802)))) (q (q (q (w 0x17d40b2807b184d 0x11e443648778cde 0x20e60ba883910ee 0x20e2436c87710d9) (w 0x56c06f80e10192 0x20e647c81f30b6a 0x19043b983a30729 0x464538849b0e22)) (q (w 0xfdc06688130226 0x24740b2876f02c6 0xf1c33786630bea 0x1ec2008b4909a2) (w 0x1d8441887df02ea 0x309243bc4e70fe6 0x5940b18c87019a 0x193448e85f50cc6))) (q (q (w 0x31bc03d840107ee 0x119423b84610722 0x20bc424884110ee 0x3a43da87df0ec2) (w 0xffc47b487782ea 0x209c3f784ab0b72 0xf6442187db0eb2 0x1f3c60487f487b3)) (q (w 0x100420487e90e8a 0xf6626684d107b2 0x190c1ca83810795 0x2d243b783f70c82) (w 0x1fc42e2807b0802 0x15d43ee87b30eba 0x198c2fa891d0f4a 0x242a1e5c3d90cde)))))) (q (q (q (q (q (w 0x2821ecca1d039a 0x7a61ba837303d2 0x229c04d83ef16c1 0x118c5548655031e) (w 0xb8405c80b5188a 0x13441fd895f03d2 0x7a600485b5099a 0x48c0228a910f45)) (q (w 0x19bc2fa87a502c6 0xf64004808903d2 0x3341e5803d00ea 0x3a4117886d0196) (w 0x21dc23c84e702ea 0x56c2da81f31072 0x2f84422407591f2 0x1d40ad81e98aaa))) (q (q (w 0xf2e0d68bc280eb 0x56c03a82ff03d2 0x1ec20087fa80eb 0x190640087e30957) (w 0x250c19f84150351 0x25244c844158512 0x2854089813702c2 0x32429b85d5114e)) (q (w 0x241c1048ba08c87 0x190c5ab82db0332 0x325406f80e1082a 0x14dc5ab44158192) (w 0xdb416c82d7120e 0x17545614415882a 0x295c6224643942a 0x4dc02b85251332)))) (q (q (q (w 0x66414482090c86 0xb8414a82e5039a 0x1e963d288408c87 0x17d40b181131429) (w 0x1e9420084d10cde 0xbec2918c8300f6 0x16d40f984150c86 0x5d447c815b00ea)) (q (w 0x7fc4b181a6882b 0xa243f1c523142a 0x277417d87e28ff7 0x190407080df0ff6) (w 0x1d447c81750192 0x16d420a815b09aa 0x124c5094641845e 0x120c2168385142a))) (q (q (w 0x148c01684610872 0x328c144829503a2 0x135407489dd05ca 0x23b45094439845e) (w 0x148c3d28b49078e 0x7cc21c82fb1906 0x1d447c81750c82 0x16d420a815b09aa)) (q (w 0x10e62ba8840882b 0x19bc64185f513a5 0xde2249c7a5100e 0x9d42498343031e) (w 0x6ac5d480c9192a 0x16d40f482ff035e 0x56c0ba8075082a 0x19243bb849a882b))))) (q (q (q (q (w 0x31d42f88b1f119e 0x13bc0b2849f094a 0x100403d8c7f061a 0xf4212890a8927) (w 0x12bc2528129163e 0x17d43318163190e 0xe441fb864d123a 0x32c066845f08c2)) (q (w 0x1ec20084930192 0x1d844208c6f143e 0x3a463f846d0fbe 0x119403a830d02ea) (w 0x7a42da841508f2 0x824292407582b6 0x3c0058b788253 0x315c09387e482b7))) (q (q (w 0x10560b2816100f6 0x203203ac5b300e9 0x118a249c70b1316 0xfda291c45f1736) (w 0x300a320c54309d2 0x323c581407580ea 0x260c12889088eef 0x28f407247e380de)) (q (w 0x82c170855d001a 0x1ba45b38b61051a 0x1ba62698b57039a 0x1b343fdc283007d) (w 0x1ba40d888a71442 0x2d5c0dc87e30d52 0x1b44373822f09a6 0x1bb437986d90dba)))) (q (q (q (w 0x312400c0750b6a 0x2004062cb731952 0x8bc37448018b6a 0x5fc45380750b6a) (w 0x12c2a3801c900f 0x2d9c27b8b610416 0x7613a81c309a6 0x5fc35488a7100e)) (q (w 0x8bc400816702f2 0x9fa0bfc5b500ea 0x13241bc4547844a 0x30b45834801831a) (w 0x134c29c800f070a 0x94449d480789c6 0x257c03986910d56 0x138c11785471002))) (q (q (w 0x151c13785e88a8f 0x31ec51083d10506 0x2cc440381b10452 0x134c5ab81b90332) (w 0x151e60088810b6a 0x8941bc45e982fe 0x66459888070452 0x22042da84d316ae)) (q (w 0x17a40b386919802 0xd741bc45e982fe 0xb9406e8baa86bb 0x30042f486ab8386) (w 0x46c3d3417f82fe 0x1fec387411b8dfa 0x1f743ae882b0f66 0x17a6540857516de))))))) (q (q (q (q (q (q (w 0x1fee42087e30d91 0x15d43d287e30d8d 0x316c38b81b90ff6 0x1545ce4717845e) (w 0xf640a9815d079e 0x41c14588710126 0x2a0406e8b6f16d2 0xf2c5b580c11062)) (q (w 0x26cc57d8c4487b3 0x24c1e7815302ba 0x42c083866110e2 0x20b453682b50516) (w 0x2a042ba80dd16de 0x1c5c45383d90517 0x30042da83cb06f2 0x317c5b04717831a))) (q (q (w 0x1e961a883530baa 0x280c11783cb0e2e 0x1c5e03a817f0b6a 0x16d43d283d906f1) (w 0xa2c453818d0796 0x5e460988a71802 0x8bc3d283790e2e 0x16d403a8a03031a)) (q (w 0x211a145c17f0796 0x1c421e5c5750bd2 0x1c6a1ecc16f171e 0x2a041e58b6f0506) (w 0x5fc50183d90797 0x2b920bfc28b00ea 0xf1c4f4428b81ba 0x32843438c7b0dc6)))) (q (q (q (w 0x94406285410dd2 0x8bc35481790816 0x149c2da86ed0db2 0x1d452686d31662) (w 0x5fc232846d143e 0x7437440c589a6 0x8bc06288a7031e 0x1d450185b500ea)) (q (w 0x32427786de803b 0x12bc01f828305c2 0x1bb400e8c6d0d9a 0x1b4436e86d90de6) (w 0x762da80750dce 0x31660086ab0d21 0x42c5f580c10541 0x31454080dd16de))) (q (q (w 0x151a128c465031a 0x31460081670d56 0x6041e542a1803a 0xa840bf801d04a2) (w 0x42c21f80c68797 0x2a0406e8b6f08be 0x94415083cb0322 0x760bf8465003a)) (q (w 0x247411a84ed07ed 0x31e344867f0c22 0xa0c0dc8adf0d25 0x17d417082e502c6) (w 0x325433780c90c22 0x15dc375417f89a2 0xa8603a86f104a3 0x328a1e5c0dd1121))))) (q (q (q (q (w 0xf662a9889101ba 0xde413f821b17be 0x63411789dd0f4a 0x20dc3f186c2887f) (w 0xb940dc87fb0aee 0x1b0a277c89101ba 0x16d427781790cd6 0x308a277c01d0542)) (q (w 0x13bc232843f0796 0x742da82a1031a 0x1cc4af817e8797 0x5fe1e585b50302) (w 0x1184172802d03a1 0x1c6c23581f301ba 0x74623289dd0506 0xb9420e81df0ee9))) (q (q (w 0x74444880dd08be 0xf2c0c0817f08ca 0x5fe00e82a1045e 0xde413f821b17bd) (w 0x5fc0f441d18f4a 0x74150417f803a 0x1754633848c83bf 0x104213fc9dd051a)) (q (w 0xcc13a8a7712a2 0x644440827f0ad2 0xa8611785b5114e 0xf2e388816f0e35) (w 0x87411483d90a3d 0x277413f826f06f2 0x8bc00e817f0322 0x9d41ae427f83be)))) (q (q (q (w 0xa8413f81ad0356 0x5fc0ef8191003a 0x1c2a00ec01d03d2 0x1d543ec8823007e) (w 0x1c220bfc7af107a 0x135c3a887d7007e 0xa0c246873d0eca 0x2ecc00e81c4807f)) (q (w 0x7600e8bad003a 0x77e17f84d30eed 0x1bc4128801d0b6a 0x27b403a801d0602) (w 0x1d400e83010de2 0x218c382401d8b66 0x1d4378427f934e 0x2ea40d586428543))) (q (q (w 0x20c42da8c9901ba 0x2a0400e82a10602 0x30121aec01d1932 0xc0414b8a3916de) (w 0x8bc150835d03d2 0x32644f642a1803a 0xa8400e807504a2 0x7f409783c280eb)) (q (w 0x70c0f384f686bb 0xb940e186428787 0x32642da8a8101ba 0xf6600e80750602) (w 0x223a208c8b50465 0x10fe180829716de 0x135e1a1818d06f1 0x7a2277c20914ed)))))) (q (q (q (q (q (w 0xf6400e8075087e 0x204a00ec5b30542 0x1c2a03ac80d0aee 0x31c2150c7110aee) (w 0x4fe09f82ff034e 0x26404f83bd0075 0x8ae11583ee8077 0xefa1dec22f109d)) (q (w 0xd1c14743bf89c2 0xf6612f88ea851f 0x2db21f7c82515d9 0xa6c28d443f8162) (w 0x151e0048ace8a37 0x197a2f4c2731865 0xa5c52744d989b2 0x14fe26d853e8c87))) (q (q (w 0x17a226dc4db0a55 0x16cc321452b8696 0x10ce0c184328bd3 0x295a321c16f18a9) (w 0x283a32fc9f9004e 0x61436c42218442 0x15b4651466b8d66 0xa6459d456d85c2)) (q (w 0x1a1e2ae8499092a 0x269a348c01d11e9 0x2d9440f40cf819e 0x2432354c01d0d27) (w 0x7245ab46ab837a 0xf2e1e587308da3 0x1b9e1a0820516cd 0x60435f816b0e4d)))) (q (q (q (w 0x60626a851e82d7 0xfbe5b5857707dd 0x1bac38580cf0e55 0x1cc2374c7ff0f5e) (w 0x1bc43da8711019e 0x260c35940cf900a 0x7461c47058f52 0x272238bc0170e13)) (q (w 0x140c46e471b8722 0x157c5c045038a0a 0x299c254859f101a 0x1db440c44a9866a) (w 0x6340c786eb0d86 0x12a44618ae08a0b 0x141c60381a28953 0x23cc29e83330b16))) (q (q (w 0x9643348665128a 0x1b0c43c829104aa 0x12a43858505031e 0x1f643aa881910b6) (w 0x9560b385771046 0x96600b801d1041 0x1252148c577106d 0xcd41ed43338846)) (q (w 0xf6e33a838e866b 0x12a617f82630e91 0x198c52c891d16b1 0x2d944c9895f1342) (w 0x203c4af89ae8a0b 0x14143d8881b10c2 0x1c544ef45059416 0x1eba2c5c4230d0e))))) (q (q (q (q (w 0x167e3da87b118f2 0x1ab233ac7050f61 0x1a1e398872718f2 0x207a356c2951749) (w 0x1aa400b47058aea 0x241c057819a8d53 0x1a4444b47518646 0xe1438486468edb)) (q (w 0x26e402b85210a72 0x2e545d2853709de 0x326c2f48a5d110a 0x1aa414b85b50b66) (w 0x16cc3548c990eda 0x23cc2938a6689df 0x9fc53b85ed1662 0x9fe06480e101be))) (q (q (w 0x1f9c19a88d90edd 0x9fe13f82e10506 0x134c2c588091292 0x16cc12c87a90e0e) (w 0x1c5c393837502ce 0x5c00e86910d52 0x2514237433589de 0x29dc2f881b91662)) (q (w 0x38406f8165127e 0x172c5f7446f8192 0x8d4650860f1012 0x11bc17281b90386) (w 0x1afc425806f09a6 0xdd43938335031e 0x206c34885b302ce 0x5c00e87a90b6a)))) (q (q (q (w 0xcd638b86a909de 0x20244a4816904fd 0x134c062858b0dca 0x1c9c12c87a90e0e) (w 0x1a4438b86a9066a 0x13bc00b801d0b66 0x5c4037846e84b3 0x21ea0b8c6bf1096)) (q (w 0x14e44a68385152e 0x2cc41158171114e 0x38406f8a7712ce 0x205c2da881b0b66) (w 0x5c600e86e509a6 0xa3424688a703a1 0x5c417282e10386 0x205c12c84d3018a))) (w 0x1c5c35483350e4e 0x742d986910b6a 0x1c5c0ef84ef002e 0x3162da85b30d52))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,80273610948728),(11,1425454),(14,106115153797167),(29,435805674616520401644369838214),(31,41874454841123649126770082068723662879),(32,91284893901607603404111910),(53,111611974123661),(57,9664061455),(58,15436824666),(66,11678122127),(67,4464548965583463874585),(69,111526358554691710335696904),(82,309514329630138465305336471574),(85,8117414157133615882380),(98,12953510062),(99,111527207249060129654824974),(103,86446092146664836478992416),(138,123615100178952994481725446),(141,8043618171433854951451),(142,85768014356507),(144,136128068075627420567365118791552516448262),(148,124258371461259),(156,102265051635847),(157,119857237680263),(158,119859250954395),(159,623995229164649726269585440902),(161,1445740694684819470),(162,708154901664426648692720926751),(173,1026919682631073959),(175,9298140900131283918875),(181,10470162465),(191,5111736728759098677412906586603551),(192,133056746537130),(195,83569393803297),(204,91819019944070),(205,94018043199622),(206,98416089710726),(207,124804368777350),(209,14905419600110310195234),(210,92918531571846),(211,95117554827398),(212,99515601338502),(219,16443482301),(221,10847144912192706764806),(226,16309346334),(231,72544072590553387317395590),(244,1982694),(249,1753174),(250,1342104577746755594),(261,837765199746654346),(263,16616688737389691836617105506075492358),(266,212523165492200682788326650029407069528578917757329434),(267,2515266406971510306941989988876316),(272,1067478468093370536),(277,138554573168781),(286,833262149740863630),(296,126454038732824),(298,22199232519484244364335716247931348189568400457787),(323,11585073225236054728730),(325,4381532844222993492391289991405712),(327,102816485187731),(328,131956831363184),(334,837769598330101906),(335,73147133372170714242826386),(336,15436316700),(337,1089973376620322962),(341,819708462857895969),(342,114859759342597481028821024),(347,6789226074625692450961),(351,121508719665298),(356,37781330205429361757511722),(357,23878388113937700028153887),(359,117570471193471488694116358),(361,6510814431904284138174343830298638),(373,11806461178467179749408),(392,14020088509750865256508),(396,120960977428619),(409,1094495670428688586),(430,869297544030822539),(449,19940732384038548716911702532657004598),(457,8486466149785069477952),(458,12027736550504451858438),(461,37783396411922745173442592),(474,1094502817254269129),(476,1094495120404390089),(478,1080969473349263407),(479,1094502817254269082),(481,1040455771018895529),(485,9297996768450265751602),(492,96218878451851),(493,69823878770938177635631308),(503,69520355881798880883736744),(505,11806353092076122865689),(518,1085492868750647441),(519,72845455256526777952116878),(520,14508844018487257410519054),(521,16107839632),(522,86446239720557494717898774),(524,12470512451469814947858),(527,118211795427475),(537,4612122915974116999197),(539,86742825904327642453377050),(540,16107069552),(542,133605831123122),(543,103366643605651),(546,5821675550571864904346957267599385),(549,15436562490),(551,37782510941182860168790047),(553,2515266397298923014271456770277404),(556,119310770569368),(558,76171292622637906039029932),(566,14362542169),(580,1589821252104241226),(582,1026919683100868776),(585,4665493997848883160966842890313750),(596,1040437629077020841),(597,279803768576604364068803043350),(600,132506319544525),(602,66196547657538609962229900),(606,1139536064882999453),(612,8412584596254762442891),(618,16242229475),(619,7121285486749087408281),(620,297137347494716228791800496162),(621,37480722217142522764345388),(622,13724936101522781667380),(641,18777475348516194467834805788690710562),(642,12656120733833530656452584987326597220198704520458566780502030),(644,62481017768964913116192491671568973864),(645,13282196222757367775272),(649,131957033582792),(650,131957033337000),(652,684613670324084766),(653,1094495118525128851),(657,968390482211307670),(660,443220316574990212290379595807),(661,1085470326144606353),(667,1022435325195247754),(668,1135039063399170220),(671,33853944681719847509622818),(674,132505849667754),(675,1099011909875818634),(682,16242229369),(685,8966135550450710519986),(688,309521584070576447957808676896),(692,100616656593031),(693,9298253512116161364118),(694,599232500181689616621871988886),(695,981870491076845706),(696,138554908754132),(697,12322780866295170981919),(702,15436529779),(708,15053083658781287170102),(711,13577312602188029632529),(715,1020099166546597742856454406176),(719,4868347813513101853453006449934353),(720,950361788171845811),(722,828762948562706567),(727,3579064710499651502097),(732,14351864145614343323654),(733,62871706699349633019265160),(734,14499438098204019736582),(735,12550758446),(736,14315123789751604543522),(737,14942159955973048975366),(738,15089733908562725388294),(739,15089887040847405711394),(740,3023169),(742,3547451),(743,37782916774058281973399612),(745,3186959),(746,124806650757288),(747,10293733599277256081474),(748,118477903405421912725274630),(751,3449113),(752,3514649),(753,3547417),(754,66497856824778177679360139),(755,3416349),(757,3023135),(761,36269877760486248263516184),(762,3547423),(763,14499591230488700059682),(764,8966135553199758000274),(765,1094499514490601500),(766,14499591248083033849922),(767,129755929501869),(768,56524108186547236784939142),(769,3186983),(771,3186987),(772,1445681871819456550),(774,3481903),(776,3547439),(778,3383611),(779,2744635),(781,1711498158918041660),(782,8043694750228364476572),(783,3350845),(784,80273610948675),(790,3547457),(791,3187015),(792,8458542304514273450104985848602655),(793,14905509706191610757174),(794,1040449725516931207),(795,3318105),(796,14942313105852063088706),(797,15052993570294320398402),(798,80273610948638),(799,8929264583050610270409),(800,911224818389405779267588325390),(801,3579078221848289452046),(802,10551893412126692425745),(804,3481935),(805,2744623),(809,1035908187906162790),(810,109412682498185),(811,2842911),(813,3514715),(815,73148055835457595490033799),(816,1089951383434608754),(821,6862873421734660751393),(822,1080944184179867760),(826,106394327400991449393086496),(827,1139544311555875029),(828,1032515441575152628765896966170),(830,702641815480746012),(832,170157800778040553344717729201773397532706),(833,864757652734271518),(834,1292586425543950368),(835,43525498934206452000358430),(838,96768768655499),(839,69823509818040105039192202),(841,1982560),(842,3449209),(843,837771247530205330),(844,126455515504777),(845,968374537145409671),(847,96768768655375),(848,34156139261156903793066016),(851,24181431293125797785845777),(853,842273747444818089),(854,968376736571383955),(855,972895730301067417),(861,106390084321065885076029457),(862,86749283030412109512638496),(864,1031403486014873631),(872,8855477611151603654824),(873,684627416971264024),(874,37783211944482009621430304),(880,2434136767347830231678982132613144),(883,76171182090796649934184623),(884,708171223601909577270332014624),(891,101167351906343),(897,14362574876),(898,942176),(906,133605831188693),(909,118761684787223),(913,13557440685),(922,138554908508345),(924,819735405792378934),(926,837768498281513018),(928,864771402066083904),(929,24181431311140196295327758),(931,80273610948686),(932,1040432681274704047),(933,963869287847886903),(934,981883686357368922),(935,80273610948704),(936,6936818042713121415302),(937,7822338331537795268742),(939,23879015370781403396653070),(941,123617277192009961460531234),(943,1139544311555612853),(945,119861331779735),(946,1135006073687965820),(947,1040455771153162409),(951,86441553765684210439553055),(952,70124486732194071539032209),(953,1026942225773822109),(954,534855084556336815274632355976),(956,1982551),(957,127008761258150),(960,76171366576262230496919726),(965,14362787894),(1019,2535581004225146087821917471105046),(1020,1135026960918650973),(1022,65972778180623),(1050,14362820666),(1062,1639378441399271468),(1064,12322934001327489499206),(1065,125359158403281),(1066,3383583),(1067,2629919),(1068,1445673074652561430),(1069,126454038577241),(1070,100615380738099),(1071,1292568831210160160),(1072,131951596798041),(1073,10551947470165694996502),(1074,86446239720597631254667286),(1075,1589806406348177440),(1076,1292568830941724704),(1077,837722313356206107),(1079,133606233923782),(1080,1026940026482163865),(1081,3383599),(1082,4868320586089666597282028277981206),(1085,8966198610742306472134),(1086,1026940026280878283),(1087,3023183),(1088,1094475876802961555),(1089,102816082608270),(1090,1094477526137757846),(1091,71635164107590728847581198),(1092,11806425149669892284448),(1093,2482463),(1094,8412683683694915035271),(1095,15436791929),(1096,1884374),(1097,10551947470165694996494),(1098,86441775180659589822799886),(1100,1080963972637270070),(1101,1753270),(1102,1884342),(1103,12886081569),(1104,1044962120431952007),(1105,1094477525801844870),(1106,124809200476250),(1107,869295894763380881),(1108,846779546028187787),(1109,837771247731761298),(1110,118211527385238),(1111,126457864577158),(1113,129754184671371),(1115,29319808829428677921341469),(1116,2629947),(1117,1753166),(1118,1044962122311065775),(1119,19647258394216945615552526),(1120,1044962122311319752),(1122,12885614656),(1123,3514721),(1124,2892097),(1125,29319845686888028321480733),(1126,3121473),(1128,3383643),(1129,29319845736440270149992480),(1130,1562782060006162458),(1131,3416379),(1133,127558852329543),(1135,1094495120471548102),(1136,29319845722916825407553568),(1137,19647258394225192422604814),(1138,842269348726972551),(1139,1491022),(1140,963870386218524806),(1142,112713499369645),(1143,1040432131183337622),(1144,117659958714422),(1145,3416445),(1146,1753184),(1147,14315123807345938333762),(1149,1753118),(1150,450590),(1151,1490974),(1152,133606032556210),(1153,16309330098),(1154,846779546229497995),(1155,103366643826827),(1157,824241204979908742),(1159,129755929600175),(1160,16241918016),(1161,12886392896),(1162,1491040),(1163,133055269830720),(1164,1035946675981140168),(1165,133606502359210),(1166,3383631),(1167,2892111),(1168,29319698112943135964528654),(1169,3416411),(1170,133606166642866),(1171,2744607),(1172,138554908508349),(1173,1876182),(1174,1044962120432017583),(1175,1040432130981970062),(1176,1134992872366907451),(1177,8486340029205837258813),(1178,19647110820264355939139598),(1179,1094504467327066330),(1180,66196252509633430609363084),(1182,16309330130),(1184,1035930179346415643),(1186,3481969),(1187,1040450275608019079),(1188,138553096110173),(1189,13557538989),(1190,1135039063399211180),(1191,869298643206905886),(1192,6494024117452704669832),(1193,37783211921949166198521888),(1194,65289669010057027776749704),(1195,102816753819802),(1196,19647258443769736931311642),(1197,58337054090517623562469515),(1198,73450582456316567458594962),(1199,131951059804241),(1200,1135028616293875868),(1201,124256223715467),(1202,15167873163),(1203,15167774859),(1204,139104396001450),(1205,103915594293390),(1206,8855301948225745174700),(1207,1094495120404332698),(1208,7084252354570109820987),(1209,1026942225639637192),(1210,8412710711340798976150),(1211,8855301946026721869968),(1212,105565532823704),(1213,69519986937908557633470598),(1214,8486326530506415587462),(1215,1094477526070509718),(1216,1094477526070542490),(1217,12987016787981636993041),(1218,34156139369260889183739936),(1219,1094495120471548054),(1220,139102919434394),(1222,1094498968963555482),(1223,118211594494102),(1226,120410617782426),(1227,1094498968359362743),(1229,134702725243050),(1230,1292566082363932698),(1231,11806479192865420607517),(1233,29319698112917294823981070),(1234,1292568831210225696),(1236,29319845736440270149648410),(1237,139103389311181),(1238,1099011914909311159),(1240,29319698112943136233275424),(1242,29319698112917294823981078),(1243,13577312604388730871887),(1244,1094477526070411403),(1245,127558851551271),(1246,1085494518957400233),(1247,12987052816778052313120),(1248,1035925232752582790),(1249,132506319282349),(1250,1873550777474809888),(1251,111225344855148633803726895),(1253,55616491349509745386070151),(1254,119861063278730),(1255,15503081502),(1256,8929066404872709161106),(1257,10551893420373096783894),(1258,532377691032703401500782886926),(1259,118761685926023),(1260,792729753094414482),(1261,29319845686869884500394006),(1263,1135040711928479954),(1264,9298253514867960611026),(1265,1094507216106086601),(1266,824256049930616982),(1269,16107880560),(1271,29319845686895725909377038),(1272,120410617634955),(1273,129757540466892),(1275,34155991687204313848217632),(1276,118211594018951),(1277,1094495120403939467),(1278,1139544311555645621),(1279,133606502359242),(1280,2744641),(1282,1876083),(1283,103366643654795),(1284,1558361475721682970),(1286,1414228699687387195),(1287,1026919682631098536),(1288,1080990919330029743),(1290,106115422855322),(1291,1094477526137757862),(1292,972895730502123655),(1293,8560329705972183711912),(1294,8929061901822569136274),(1295,1040450275608289415),(1296,1135040711928217778),(1297,11806479192865622130720),(1298,68916815309192502525001883),(1299,11806479192865622065184),(1300,8929070911221921120426),(1301,968376736504135827),(1302,65288746528717261354746001),(1303,1094478076094898349),(1304,1094498968963268755),(1305,8412701700842472407194),(1306,1094478076094898330),(1307,53199119357155448965939336),(1308,73450729886136926427529384),(1309,6936818041062713122950),(1311,8412701696994047139994),(1312,995415378108162204),(1313,123616834470152191827386402),(1314,8296297843674519892463142905856032),(1315,10551929453568162258958),(1316,8892357563211104788625),(1317,1094495118525128843),(1318,1094493471136735379),(1319,76171292622639005684916402),(1320,851282596369686674),(1321,1094477525197996179),(1322,1661881594719895584),(1325,34155991763778151360233489),(1327,1085478572616138894),(1328,846779546028163211),(1329,102816284008602),(1330,133606166577322),(1332,15369650290),(1333,96768768483467),(1334,1089970077414260850),(1335,1445681871819456526),(1337,11806479223652350337056),(1338,117269494144196338226946082),(1339,828762946549137542),(1340,11806208973589042167833),(1341,122105197422654854925770786),(1342,102816485294234),(1343,819754099772031030),(1344,1982678),(1345,133605831155925),(1346,13023811176042774913038),(1347,7453272820385374634123),(1348,103366643802266),(1349,133606166700245),(1350,1044962122311000233),(1351,1017933375103950986),(1353,100059182276633),(1354,1094478076094660755),(1356,7121294492848293650486),(1357,7121262966551994310710),(1358,601707171482019217629267410998),(1359,1040428282691272873),(1360,103366643761299),(1361,869296444452053046),(1362,986399930166952070),(1363,972895730300936330),(1364,1135022565288525917),(1365,98416425255046),(1366,8966135548799832473746),(1367,1035946125889290383),(1368,1035946125889290374),(1369,1094498968963571890),(1370,1094498968963571893),(1371,1040432681274695830),(1373,564555066033151200969620537478),(1374,8523413684433464967302),(1375,1040450824424702118),(1376,8523422700980582056135),(1377,9298240001317547622554),(1378,127008760782983),(1379,6936682921528617173085),(1380,1040450275608436886),(1381,118210788769881),(1382,1040455769877831815),(1384,584376614251204040031361687691),(1385,15168282794),(1386,13577312602188029493265),(1387,131956831862896),(1388,62871706577752443885592712),(1389,968389380887666823),(1390,14631223386),(1393,132506319167658),(1395,12322934001327489499150),(1396,96218408665227),(1397,16912924796),(1399,68915892971992665942253714),(1400,8412526042313250930856),(1401,98967590600734),(1402,85221816000646),(1403,846779546095444138),(1404,100059182276625),(1406,864790096045736000),(1407,1135039062660751530),(1408,824256600088977543),(1409,1135040711928258738),(1410,105565532872871),(1412,133606166544550),(1413,133606233923750),(1414,102816753819818),(1415,101716571013289),(1416,76473487157030168680571050),(1417,995415378779332754),(1418,139103389049005),(1419,842269349196808334),(1420,1585388571379499040),(1421,1135026963334570077),(1422,128105386942614),(1424,8966153565944704819334),(1426,8966104026349072146571),(1427,1040455770549117063),(1428,65288783476248604570755208),(1429,96768768532615),(1430,132506319184045),(1431,120960977182859),(1433,122408351372412926619615298),(1434,12987016787981905813536),(1435,65289410570967669760229521),(1436,65289410719586457463455889),(1438,990912328639144093),(1439,131957033476264),(1440,133606166700233),(1441,72544072590563283458957483),(1442,12987016787981637378080),(1443,864774697848676383),(1444,279803768576604378913216659487),(1445,68613661539609205741576364),(1446,1876186),(1448,101167351849095),(1449,4929100957977402469016370397888576),(1450,792729752087707787),(1451,1080990919329906854),(1453,96768768712870),(1454,1135033558256984169),(1455,1035890043547951183),(1456,1062973769357050028),(1457,79172421288017),(1459,1135039062660710570),(1461,98967590600824),(1463,968375087236792473),(1464,9298253512116429856951),(1467,8412557571359201657000),(1469,8412526040113757872262),(1470,981870489063325789),(1471,103366643810479),(1472,1099011914909573335),(1473,1094495120471548039),(1474,1012654900665982928595003260938),(1475,136126905203972540193729921790144319471626),(1476,990912328102273181),(1477,1085463728873414798),(1478,68915671624569631903293594),(1479,133051376934940),(1480,1094478076094898346),(1481,842270998262898835),(1482,1094477526137757831),(1483,18777373889419200718953653516160606242),(1484,8412710711340798935190),(1487,846779546565165203),(1489,1017916331868340363),(1490,968375087236792467),(1491,1040432681274720431),(1492,69823878640316744065187990),(1494,1884190),(1495,15436029982),(1496,942110),(1498,1040437628540108969),(1499,8080516174183870578843),(1500,8375664084311025746090),(1501,626466575550026989830371754123),(1502,1094495120404078731),(1503,10551929462364255281166),(1504,846779546028318867),(1506,9298253486827058331816),(1508,98967590600782),(1509,86446239585456102966550542),(1510,98967590600800),(1511,225322920576877649162462814225),(1512,1035926881885814886),(1513,8966144560948835467414),(1514,1139544311086112907),(1515,7969961829223145488518),(1516,52780920479773),(1517,11806425149670160719904),(1518,10469695516),(1519,138553633153194),(1521,138554908754137),(1523,56826413437437686773571754),(1524,1099011913835569335),(1525,118761685672083),(1526,6491118844266153468700924303376398),(1528,6491118808599484406086204083363854),(1529,1032515439619671655611617468447),(1530,12215091228),(1531,11806461196059701379097),(1532,1135039062660833455),(1533,12987070831177367158816),(1534,123315045737123898500644930),(1535,124259512172683),(1537,30),(1541,15053002578592818323462),(1542,66497856833787026402918545),(1543,6493974569610130817105),(1544,9664618512),(1546,8928926761944420720733),(1548,8707655931444491026493),(1549,6863008500583537827867),(1550,76472675437228434505547921),(1551,39216688545572550453213186462837874828),(1552,55617266144289887205113992),(1556,37783396411922195417628704),(1557,166029410197518),(1558,1094492919233421465),(1559,102266796187706),(1560,62870046285209169762017416),(1562,1062969372518465674),(1563,15436030048),(1564,1884256),(1565,9298194897145512566875),(1566,1080962878159519856),(1567,594245071879327059109264850984),(1568,1010189298781447905144931418178),(1569,41875144472763757057525538908229812372),(1571,126456723087424),(1572,15436611648),(1573,7084252339176946802719),(1574,1026919682966642856),(1575,15436914809),(1576,98967590600759),(1577,106115288629401),(1579,102258474082319),(1584,10551974491763392094230),(1585,837753100084912186),(1587,1031448571965456556),(1588,12483739706),(1589,16107618416),(1593,981886981401468955),(1594,1134992876058189917),(1598,1134960438653182030),(1599,1134990677303369817),(1601,1982542),(1603,12987588775371487281184),(1604,83572548182049),(1605,126458468679770),(1606,14631485530),(1608,1884238),(1609,465519862336850895076083253388),(1614,8965959893569615552647),(1618,1135040711928520914)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570227,get4 s2570227 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570227 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c607280af1475 0x7461b8837716fd 0x1b9c1028aff06f1 0x74426a85b50b66) (w 0x7dc50741d1818a 0xdcc1b68b7e83bf 0x29da0e8c0c503a2 0x9661918907015e)) (q (w 0x96419f83411789 0x221450b8b95037a 0xa5c52785b3052e 0x74606281d10b66) (w 0x1d2414a828915dd 0x2f9a12cc1c905be 0xdcc1b68b4b03ee 0x74450884df04b2))) (q (q (w 0x167a0e8c0c50b6a 0x9663598c630cd6 0x98c12e828d07dd 0x31fc5ae8a5a84ff) (w 0x21d219ac8430d96 0x204a1f7c42307a2 0x2eb405283ef114a 0x257c6448259066a)) (q (w 0x664064823916ce 0xb845b78ba505be 0x7a4448827f0d36 0x16cc123825d04d2) (w 0x8e60e880c50b6a 0x90429e852715a1 0x102c33481f9128a 0x1acc33a873d0a02)))) (q (q (q (w 0x9663d687b10f5e 0xe8420e83b70ee9 0x318c230845f031a 0xb6c0b3825908ca) (w 0x1a340de85b51122 0xa342d28299033a 0x74411c837903d2 0x63412a4259818a)) (q (w 0x149c557817f0aa6 0x7e41208ad1175a 0x20f4412883717a2 0xa0c0b382590aee) (w 0x1a340de889105b6 0x6740e88379051a 0x16cc0f485a50532 0x5fe2da80c50472))) (q (q (w 0x1cc44098a850d75 0x9044ec806d17a6 0x1ed43648b6b03f2 0x5fc41888491082) (w 0x1a340de82db1122 0x16d414c828d033a 0x59c06285a503a2 0x16cc0f4823906f2)) (q (w 0x44c4fd880c82ff 0x20f442d89b5014a 0x9562258577175a 0x294409813113f5) (w 0x95442487b50e62 0x2e940c98a7712be 0xb84064889116de 0x16940e885b502fe))))) (q (q (q (q (w 0x8e41bc8167018a 0x2bca0bfc5b303d2 0xa340ce83d9007e 0x15dc067403f8532) (w 0x133433785f50dd2 0x39405980af1552 0xfc170819108da 0x5fc0c782b7037a)) (q (w 0x16941bc816703d2 0x16cc06281d10472 0x2e945358a76819f 0xadc0de803f019e) (w 0x59c0f4817f031e 0x16cc11c83790b4a 0x2bc201fc1d1018a 0x33e0de894f0d82))) (q (q (w 0x2c92072c2991749 0x5fe5de824113b2 0x20340c7c5cd0c61 0x2eb43378665107a) (w 0x64e22584d10aee 0x119423c828b04a1 0xca40e885b30326 0x6f42da895f06e2)) (q (w 0x169453b817f0d1a 0xdbc44881e901ca 0x19920c9c0c5007e 0x1cc435d866f031e) (w 0x212442087b50d92 0x29dc0bf81931026 0x16d42d981e901ca 0xdbc2d2832903a2)))) (q (q (q (w 0x63e01f8891018a 0xd4406e80cf05c9 0x63c0b58c8906a6 0xfc1b780c51122) (w 0x2e94159856c819f 0x16945358a7701be 0xfc1b780cf1122 0x2f420c7c1d1018a)) (q (w 0xec6168b6b0aee 0xf6403f82410096 0x6f40c780e514ee 0x16941b88891056e) (w 0x33c062803f06de 0x14141e5403b9872 0x24b458d839f01ba 0xe141f685150936))) (q (q (w 0x54c290816b0a72 0x1b4023804f00a6 0x16cc53b8ae9040e 0xa0c25480c903a2) (w 0x9a412e8377048e 0x2bbc14682b506de 0x1d2455b80b109be 0x3140e48a1105be)) (q (w 0x2a0201fc03b0b6a 0x2bbc146803f01c2 0x1d2455b80b109be 0x3140e48a1105be) (w 0xa34349803b0b6a 0x1d2405884df15de 0x72455b82df1422 0xee06285b50076)))))) (q (q (q (q (q (w 0xa8201fc19b16cd 0x324c5d688a50c86 0x9044ec822b00da 0xf640fc88b312be) (w 0x5fc16a8b0308ba 0x16d42d9813f0d1a 0xdd41b982fb018a 0x224401d836d0602)) (q (w 0x110c29140cf83d2 0x293414c80df0ab2 0x7a4067816b884e 0x33e01d83011122) (w 0x7e440981450e61 0xdcc2d9813f02fe 0x111417f82fb16d6 0x5fc37886c9030a))) (q (q (w 0x16d42d98891027e 0x4fc1ec83730602 0x2dac0f4889102d6 0x3142d980cf0f6a) (w 0xbfc18082fb03a2 0x224c40640cf8076 0x119435e8577175a 0x224456d84610846)) (q (w 0x1b40048b2b143a 0x2042258c89004e 0x3141b981c70486 0xc042da81d1019e) (w 0x7ec5b5413f8076 0x33c0e3823f027e 0xbfc1b982fb018a 0x7ec5a540cf8076)))) (q (q (q (w 0x33c0e486d1047e 0xbfc1b980c50b6a 0x4fe61c80cf8076 0x2f3409f81c916b5) (w 0xbec1b982ff019e 0x194a01dc0c50076 0x61c38e40cf8aee 0x25ec4bf413f968e)) (q (w 0x37c4be4145852e 0xec2db417f852a 0x61e4638b44830b 0x2eba0c7c3930f75) (w 0x374485419382f6 0x67c5b88a7683a3 0x8ae19887b283f3 0x8e617380b91439))) (q (q (w 0x2eea128c5771079 0x1eea12ac325069a 0x8f450b42598802 0x4dc0278a25037a) (w 0x2e441938349069a 0x2eea11ec2970406 0x2b1a12ac25503fa 0x10043f640bd817a)) (q (w 0x9fe0bf889084d3 0xc9419182950335 0xa8630483688517 0x310215bc62d1111) (w 0x134426685c50812 0x150a16ac4790196 0x164c15b42fb94aa 0x93c26882fb0cde))))) (q (q (q (q (w 0xbfe00b8269056f 0x16542a185c91111 0x9a4180c24f0b22 0xec623857705fe) (w 0x64c62342ff802e 0xbfe01d82ff0327 0xcd605f818b020d 0x7ca1b6cc4b0e39)) (q (w 0xdc6232846b08be 0xa421b9c07b0fdd 0x138c12a42ff85fe 0x80c5d1851f037a) (w 0x80c193829709aa 0xdd62e988f684ab 0x3b426683290179 0x188c331805d06ce))) (q (q (w 0x215435e82f70bbe 0x124c0b086eb0bde 0x148a05ec0c901ba 0x1064069842f01d2) (w 0x1714002864f0bb6 0x218c44980150152 0x26a433784170bea 0x2912054c127099a)) (q (w 0x1024311863b14f2 0xdde0b089b510aa 0x141c53c84dd0b31 0x1a2c47b862d0d2a) (w 0xb542dc866f0cce 0xbdc1bb80cb019a 0xcc00742d5824e 0x62c60e809b06ef)))) (q (q (q (w 0x1af41fd807f00ba 0x30721c9c161136a 0x6f43618bd10316 0xba42c982e514b6) (w 0x1554616857706d6 0xddc04c43cb911e 0x1b0c02e818b183a 0xdde412824704b6)) (q (w 0x1004204837500f9 0x18ac46384d11306 0x1b400a83770796 0x208c3ec803d045e) (w 0x223c2aa8c2d0aee 0x1fc1bb83ca86eb 0x224c42a86bd0c46 0x1bac616839306ea))) (q (q (w 0x129c250870b05aa 0x2f4054849f0946 0x166c163880d024e 0x15d42aa888f007a) (w 0x208c3ec87550af2 0x21a054c577104a 0x127c25d86eb1266 0x108c5e9849901ba)) (q (w 0x174c2e040bd904a 0x94c195801500fa 0x224c59a825b04ae 0x198c1b5836710c6) (w 0x1974468862d0bea 0x1b0a00ac1270916 0x27dc12d837700fe 0x127c26384a70e16))))))) (q (q (q (q (q (q (w 0x30b41b88417002a 0x16442ca885b01ba 0x208c05e880d0152 0x112c2bb8bad0eaa) (w 0xec623888f0aaa 0x5612a803d045e 0x61203ec20717fd 0x7a200ac2ff002a)) (q (w 0x4bc2bb8825047a 0xdac2c985428153 0x95612389d8817b 0x19a43168945017a) (w 0x27a16ac4d10cde 0x1b0c0c583a1115a 0x27dc09e824704b6 0x15542c885950846))) (q (q (w 0x7cc06e845f08c2 0xb54232846b10b6 0x2a4623857704d2 0x3417f81850076) (w 0x5402a804f0092 0x2a60e886d2802b 0x3940b581030175 0x155414c8427149a)) (q (w 0x54a0c2c89101be 0x61432941d18316 0xc9a0c2c0150aee 0xc2a134c205052a) (w 0x29dc0d281a901d2 0x2ac444840a98152 0x33c074c0b7015e 0x1bd200ac185002a)))) (q (q (q (w 0x33e1b6818302f6 0x1c820c1c17b0c79 0x12620c2c7bb02f6 0x5ec39542d58976) (w 0x60c3a042ff8f8a 0xdb601d81928307 0x7a200ac291002a 0x9fc00943719372)) (q (w 0x1924320427f86e2 0x1dbc03d85f1128a 0x93c39887f30802 0x204c41d877f0f6a) (w 0x210401d87cb04fe 0x22440f489fb002a 0x1c4405f816a86eb 0x119405d8813116e))) (q (q (w 0x293414c842717a6 0x4c44881e901be 0x93c13f87b506ea 0x1f2c42088310efe) (w 0x7a213fc03b002a 0x9fc10183759302 0x7dc0de801086ef 0x1ab4529897f12ae)) (q (w 0x4c44881e901be 0x9fc00a883106ee 0xcb4195850286ef 0xe4e4a283690a86) (w 0x134433786690c5a 0x23445048ab08797 0x2cd44ed86630192 0xf1c54343d98802))))) (q (q (q (q (w 0x2ac402e8417091e 0x198c06486c911a2 0x1fcc26889b50b5e 0x188c1c985f087df) (w 0x29e45cb439390aa 0x22bc04f441988ee 0x1bc406e818b08c2 0x96c364805d0832)) (q (w 0x21543118393048e 0x20ec41787df0ec2 0x106623287f30802 0x19442e280cb08f5) (w 0xe841d185fd0c76 0x224c064807908c2 0xfbc232841910ca 0x1f2c41787df0ec2))) (q (q (w 0x20ec2c1803d0076 0x1c4425084a30802 0x1fcc09383d9094e 0x1ed4448827f0e62) (w 0x54409884106ee 0x1b2412d839280f3 0x1e4036807f1126 0x49c1ec84a30942)) (q (w 0x1d8440987f30802 0x20ec420882f0fbe 0xddc3da803b0f96 0x5413f88910e62) (w 0x1e644881e913f6 0xc2a1bbc2991461 0x2ec0de82bb0206 0x109c0728a4d05ce)))) (q (q (q (w 0x22440f480df0532 0xec13f80790026 0xf643f94079802a 0x204c253889104ff) (w 0x4bc09b87310e22 0x1e408980151082 0x44c13f87308617 0x204c42080791122)) (q (w 0x10644da427f802a 0x100439887b510ca 0xe4c3b743d98fe6 0x1d8412787f30802) (w 0x204c3da882f0fbe 0x32c5c343938e62 0x100437883cb08ee 0x17543f983d9185a))) (q (q (w 0x9141238723037a 0xe4c3bf85250482 0x128c388873103d2 0x204c13f84a1094e) (w 0x20ec41787df0ec2 0x13c02b803d0226 0xc2c44887b500aa 0x210401d87cb00f2)) (q (w 0x2f542db403d802a 0x224401e852509aa 0x1e401d805700aa 0xf40748012807b) (w 0x1cc201ec01500f2 0x1f2c01e807982f6 0x203200ac03b002a 0x5fc054403d8aee)))))) (q (q (q (q (q (w 0x8140ce832684ff 0xa5c531426984d2 0xc2c13f88908617 0xc2e1b8803b03d2) (w 0x12941b8c3310735 0xe4c2d8883c8727 0xec22585770f8a 0x2882185c0150616)) (q (w 0x66c0d4819d12d2 0x6f411f4393833e 0xc2c01e43cb84ce 0xa2e530828a8617) (w 0x7e21ecca730d01 0xf441c943ef9372 0x5424c849b0852 0x2fa220cc30b03d2))) (q (q (w 0xfbc1918429036e 0xdc441e41b7852e 0x112c191c5770f8a 0x106424f81b706e3) (w 0x6de18581e90076 0x6dc185c5b10029 0x1f3425786fe836f 0xdc461d880c87df)) (q (w 0x2dc2ae43718aee 0x2c3451c4419816a 0x241c4a5835f035a 0x7e402b8055025e) (w 0x5fe0bf82970b62 0x154290852d06e1 0x22440bf839300ae 0xec0db81e9002a)))) (q (q (q (w 0x2bc05b8ab082ff 0x5fe0db889102fe 0x15c027805514bd 0x14c40fd8c3486e3) (w 0x1cd40de838b0baa 0xb841738559057a 0x2d405780b70832 0x5fc2d883710726)) (q (w 0x5fe0f48015036e 0xe1c214c4411231 0x22442118495098a 0x4c4290852d0a5e) (w 0x6dc1c9805700aa 0x3a40bf81e9002a 0x1302074c36d036e 0x5ec3e1417f8e2a))) (q (q (w 0xf1c3ab41b78e52 0x10be06f8bd286db 0x18641b3885d0625 0x2dc45ca44458c56) (w 0x11b60b986de88bb 0x90c12281e303bd 0x11be016846083bf 0x1a32249c0090cbd)) (q (w 0xa342ad44a9848e 0xa64213855c898b 0x116e22d849c898f 0xfa26ec3d10929) (w 0x6945ab403f834e 0x67c01f44ef8332 0x140e56088de807f 0x1416013802308c1))))) (q (q (q (q (w 0x195c283c1270915 0x6143f3451f90c6 0x14b60bd87be830b 0x1f9c3dd81890d71) (w 0x14b629687248a73 0x1bfc36d81690e39 0x14f60b986cc82d3 0x13022aac9bb0469)) (q (w 0x20222adc385070e 0xfb40bf452d8a5a 0x288a0bfc93709a6 0x19122b6c3131172) (w 0x141a2c5c4030d0a 0xcc45d6812711aa 0xf8429081f11892 0x105c21d84c107da))) (q (q (w 0x156c24f817f1232 0x167e0bf80748b33 0x5fc41e85771091 0xf6e49e83da8b4b) (w 0x1c8436f8175190d 0xec44e45c98fce 0x16642e9c17f0b97 0x2c434b45998b3e)) (q (w 0x17a646b86308b3f 0x16642d246098bda 0x14f60b6853c8b33 0x1cc45f9817b1389) (w 0xc8a30cc7cb103e 0x127c30c8c370326 0x5fc2cc807508ca 0xc8e01d89148327)))) (q (q (q (w 0x16663f28401101d 0x64e2d285d30325 0xcbc2d2c5770e21 0xc3422285d39266) (w 0x147c32d80c9113a 0xe6444644458916 0x1f045ec87068917 0x2c42ae4619819e)) (q (w 0x90a318c45f155a 0xa44420463d84da 0x2fc06b81088523 0x1184064851e8c83) (w 0x7141ed8397082e 0x138c1f68677071e 0x64c24f893709a6 0xf6e18685d2838b))) (q (q (w 0x71640f81c5186d 0x134c1f686770985 0x1d7c48a451f926e 0x1dec43781e1179a) (w 0x24dc26983970a6a 0x71440445d38326 0x191e1c28a40838b 0x47462484451759)) (q (w 0x191c48c841700ea 0x4760c9849f0a3e 0x64c222c5a9126d 0x1c84200872c8c9f) (w 0x194e62788308ca3 0x12f418580e11431 0x474327889d0ca6 0x5a08ec1c50326)))))))) (q (q (q (q (q (q (q (w 0x147c61c41c5840e 0x174c61b430b8326 0x174e40b881f097a 0x472185c1930616) (w 0x12f2067c30b019e 0xd459441b7836e 0x21bc0f08b05091a 0x16b42ab889f027e)) (q (w 0x134c1cb84fd0a6a 0x7861c48167126e 0x784624817b1759 0x47418580cf036e) (w 0x33e0c985b30326 0x123208ec5b10325 0x30b42b4852103f6 0x164c38841b79602))) (q (q (w 0x93c46583650a86 0x18b44a281b7002e 0x1004265866f0cd2 0xa4464883db002a) (w 0x147c61c889d1892 0x120c08e8465093e 0xf841f6838d0c8e 0x33c22081930986)) (q (w 0xc2e0c985d3036f 0x105c46885071759 0x3842658b990cc6 0xa4464880150802) (w 0x120c1c48b41113a 0xd962208465093e 0x21c427189370ca5 0x474067830b06ca)))) (q (q (q (w 0x4760c981b7097e 0x12f42bb8b411019 0x6dc08e880b1026 0x64a067c0cf0326) (w 0x1e02067c0cf0b66 0x1bd208ec9ad052e 0x5a429e86cf02fa 0x25fc237814482d3)) (q (w 0x734070897e82fb 0x154095819a8327 0x67a0dbcb91146a 0xe74450430b8256) (w 0xe740e584fc86cb 0xc2e097830a87b7 0x1106097812b0e8d 0x135a237c193036d))) (q (q (w 0x80c0cd4535860e 0x33c0bf844a8a7b 0x91c1948af68b27 0xf8448745ad86ce) (w 0x2fa444e45d387da 0x174c260843b088e 0x10a2327c59302fe 0x5fc44e44298876)) (q (w 0x70461685d48ca7 0x14dc0be897f0906 0x23b4290820904fe 0x130408e83ed07c2) (w 0x4760bf855b0852 0x5fe21d844717d1 0x193c32980c50239 0x5dc32240c58b26))))) (q (q (q (q (w 0x9fe1038536823b 0x21bc3d884ff1309 0xe5c4f1852703c2 0x1e8c24f89371682) (w 0x31406787ad097a 0x10a62d6836a83c3 0x1e3a03cc079103d 0x111406242ab8556)) (q (w 0xf4c4874445913a 0xd3c25f88a90b52 0x93c17b886687a7 0x1fcc3f786df0b92) (w 0x1545c844c18f76 0x147c2254593946a 0x112a2d4c0cf018a 0x33c2d487a903c2))) (q (q (w 0x78619488be819f 0x1c9c2c9824f00f6 0x5405487c11036 0x13040be80c901c2) (w 0x2a600b816b0906 0x5120b5c34d145d 0x30b45b783030016 0x174c30c80a901ba)) (q (w 0x191c28f84c3071a 0x5ac0bf8297093e 0x111406780c50b62 0x1cac343872c8153) (w 0x227c03983bd0822 0x7c01284650132 0x5c4bf817d12da 0x52c0708b9503e2)))) (q (q (q (w 0x6dc5c88113028e 0xd3c1e9846f146a 0x33c0b585b10152 0x111401d80c5088a) (w 0x15ec2c088448153 0x1e642ba879a818b 0x37c0cd40cf818a 0x25620a3c2e70d36)) (q (w 0x2adc17382e90506 0x824569414b8392 0x674011824482fb 0x29b20bfc29505b6) (w 0x1c40b2419d83c6 0x81430e8524871b 0x150410c84d887a7 0x8c24944458a86))) (q (q (w 0x93c169888888df 0xb2e03d824f0596 0x552169c71b07ed 0x96c45f449380ba) (w 0x11dc31d44c180e2 0x215c51144c388e6 0x1d2400b451f9126 0xd9c17482470b53)) (q (w 0xfda2d6c36917b6 0x78c35545c991b6 0xb9c4bc8b770ba7 0xfda30ec1c9156e) (w 0xb4c0b246478c96 0x193e42a891d0c97 0x211a329c07b0fe1 0x93c3e4465b8b62)))))) (q (q (q (q (q (w 0x20740628799003a 0x6405380d28cbf 0x199e0b2823502c6 0x175a335c4010fe1) (w 0xfe4333864f07aa 0x24741c887f100f6 0x188c230885510e6 0x1654377836b01ba)) (q (w 0x1f74415884508f2 0x5ec3bc880308ca 0x3143cc801d0f92 0xfda00ec81d0e5e) (w 0x128c26743d580f6 0xec3e445d787fa 0x29b2333c0c50f32 0x37c330467583f6))) (q (q (w 0x32c2e2468181c2 0x1a1e0998b8c8d0b 0x4fc37782f71269 0x2adc06480dd0e5e) (w 0x2a043338361103a 0x91c497806d108a 0x1e640f481c9047e 0x4fc49a468b818a)) (q (w 0x1e6406480dd0e5e 0x199c1b0881d018a 0x164446384d08d23 0x102c1b589f70c56) (w 0x97c41f86c70312 0x78c1588a6d04c2 0x1a2c174869105ce 0x24bc11f806d048e)))) (q (q (q (w 0x21145408667103a 0x3143cc81e90392 0x67610d819c8817 0x20fa345c1fb0815) (w 0x1fc41fd84010a9a 0x1bbc23c851709a2 0x29b4181876703d6 0x207431588c70d16)) (q (w 0xb9c158819d108a 0x1e640f481c905ca 0x2752345c40b018a 0x211c2d8883f0802) (w 0x1ecc11c8a230fe2 0x207441683030c3a 0x90c0368a8106c2 0x102c17382b1033a))) (q (q (w 0x72417282e90d16 0x199c062879903d2 0xb9c158840b0cea 0x1e640f481c905ca) (w 0x5ec397419d818a 0x199c40e819d0c3b 0x6741038680833b 0x3143cc8a810816)) (q (w 0x674329877c833b 0x187440e440b8e5e 0x1de440146758cce 0xe0e23983828d03) (w 0x133c1eb847908ee 0xe0a1ebc3f509a2 0xabc53d438388f2 0xbdc5fb869101da))))) (q (q (q (q (w 0x1df4333875d0c66 0x188c2f785df033a 0xf5c1ff83fd0706 0x17c432488550cc6) (w 0x102c39780c902ca 0x1bbc27387f10cea 0x1a04226879901ba 0x20ac3ee80c5103a)) (q (w 0x3b417b88448c67 0x13343198639086a 0xf5c1ff83fd0706 0x1f7441584e70fe2) (w 0x1bbc2268667103a 0x3143cc868101ba 0x17c432485ef0bbe 0x102c0b288550cc6))) (q (q (w 0x7a439786750192 0x640e9820e8707 0x8d411980a70086 0x17d4308816502c6) (w 0xda4329820f8552 0x1d743ee882b06d6 0x18b40ce877d0cce 0xf5e40e84d10cde)) (q (w 0xabc07883a7005d 0x176c06982ef06ce 0x16e400285d114ea 0x29c5df801b008a) (w 0x274c1ea83f502c6 0x93412587f100f6 0x17d42f1891d07ae 0x134433786630c5a)))) (q (q (q (w 0x3143ae87dd1056 0x6743be8667103a 0x199c19b865a800b 0x133448f83f8805f) (w 0x114c0dd8bfd09da 0x10c08b8045046e 0x184403d82cf0b86 0x171c2fa89d3014e)) (q (w 0xc3c0fa40458c06 0x1140008019046e 0xbc53d8a750c0e 0x1d743ee882b06ce) (w 0x141ff807b018a 0x199c124824b103a 0x1df42fa89d30c22 0xe6a017c7f1033a))) (q (q (w 0x20ac32d804597fa 0x34e333881d0fba 0x170c02186f7046d 0x184c06982f9019a) (w 0x20ac53d85c70bee 0x3143cc875d0fba 0x1df4124824b0706 0xd8c17480a7033a)) (q (w 0xbc442240d38cce 0x17d44e9802f01a6 0x1df403d86670c22 0x143f883ff033a) (w 0xf6432d402f903a 0xbc33784cd108a 0x199c3ae87dd1056 0x1fc41ff819d0efa))))))) (q (q (q (q (q (q (w 0x1422017c81d000a 0x171c33982f10ace 0x16c44238bfd1666 0x20ac0f4884509ce) (w 0x14ec40e875d0fba 0x6743be82490496 0x231c069c4cd0cce 0xbc313862b0d2a)) (q (w 0x207400287f107fe 0x1a5433180d2805f 0xbc0b185ef10aa 0xffc0ce877d00f6) (w 0xbe40e80050fe2 0x29c00c80430b89 0x274c0b182350466 0x34e03d885510e6))) (q (q (w 0x20ac3ad82f51089 0x199c1b583690eba 0x20ac2d8884717fa 0x196a078c81d0fba) (w 0x3c431180d317fa 0x1df43ae87dd1056 0x143f883ff033a 0xdaa002c02f103a)) (q (w 0x2384337862d041e 0x1ec0178005099a 0x1d743ee882b0fe2 0x6743be8667103a) (w 0x11c400e40058e5e 0x1df440e884508ea 0x8ac022401d833a 0xa9417e85c71752)))) (q (q (q (w 0x1f74415882d14da 0x207406287990eba 0x254a017c3830cce 0x8b4194834b182a) (w 0x2fac33081fd00be 0x153427882e70472 0x1b1c06287990a62 0x1654333877d049a)) (q (w 0x11844a3845f0b1a 0x207400e8247108a 0x7a42328383033a 0x11600287791006) (w 0x70c28783030ee1 0x92c017865a80bf 0x1bbc02f84750492 0x1b1c40e884508f2))) (q (q (w 0x199c0ce877d049a 0x7a4002801d048e 0x196a00ec0c50f32 0x193200ec01d008a) (w 0xf541b58369041e 0x118432783910c46 0x199c3ae87dd1056 0x1de440184650706)) (q (w 0x1cbc0ce877d00f6 0x198c5fd8810805f 0x207422f864f0836 0x6743be807b0706) (w 0x1de440184650e5e 0xbc12686c7081a 0x1df400287f107f6 0x20b400e8667033a))))) (q (q (q (q (w 0x289c42640058cb6 0x11618082b6803b 0x1df432f830d0081 0x743d986f7033a) (w 0x171c1c086070cf6 0x76410c84450b82 0xda42a082e90552 0x18b4308894506d6)) (q (w 0xbec268866f0cd2 0x3143cc875d1056 0x197c1c18667103a 0x6743be8005107e) (w 0x1060ec84d8803b 0x20fc40e866b0039 0xada00ec4e7000a 0x199c40e801d0cd6))) (q (q (w 0x6743be8005107e 0x2074200802e803b 0x1df4002883f0cbe 0x163f8801d033a) (w 0x18b41b5820f06d1 0x18b43088bec803b 0x187400281e8805f 0x442002c81d0cce)) (q (w 0x28a062c15510a6 0x572069c10910a6 0x345aa40f1812a 0x55408080a2822f) (w 0x6760d685148203 0x2482107c07b0ead 0xa545c9422b8802 0xb3e26a8962856f)))) (q (q (q (w 0x220a178c2291165 0x3a43e542f98046 0x71c14a81988603 0x13f2187c2e505c2) (w 0x195c24743638392 0x3c0058aba8703 0xe9e5868a288707 0xc5610c82110629)) (q (w 0xf56025805907e1 0x1f021ebc883002d 0x27da1ecc13f02e6 0xec427a43f9849e) (w 0x1294266440b9182 0x11c605f8154888b 0x9f60d681b104f9 0x7dc1a0825d15ed))) (q (q (w 0x13b6114891a89b3 0x29ba278c2251235 0x13d6127888900f6 0x9140f3806d0b91) (w 0x10aa284c1bf153e 0x124621d8491016e 0x119e23384690c75 0x2a845c882cf0cd9)) (q (w 0x8140e3828b0392 0xd241a68c3c859f 0xb82167c1bd059e 0x20a45bb8c3d0572) (w 0x1b44b54469837a 0x267c311885502c6 0x1cb40b682e105d2 0xb3c42181130636)))))) (q (q (q (q (q (w 0xd2c38683410f8e 0x26040c042cf88d2 0x11a4114821d059e 0x71c14541818392) (w 0x4bc1e942cf8302 0xb3c05a866d026e 0x2e440e484d5038e 0x4bc336431b8302)) (q (w 0x7dc18d43418256 0xc6e0c081f70642 0x24143368205173d 0x6f4414831b16ee) (w 0x6060e382cf0302 0x25fc55b84d51745 0x88c61e42cf8302 0xc6e15c823f161e))) (q (q (w 0xb3e16782030302 0x1c122804f0515 0xa2e0c08203059e 0x44c19242cf861e) (w 0xdac31188550c8a 0xba411f831b048e 0x1b1439681770fde 0xa240c081df0102)) (q (w 0xa543368829059e 0x81401d87c70516 0x30f20c0c18105ce 0x30f20efc2fd0606) (w 0x28ac0b8428b8ba6 0xc7a0b8c1810046 0x5c40d48203009e 0x60416b82d90046)))) (q (q (q (w 0xb6414588830572 0xc820b8c1df0302 0xb5c0b881f70636 0x5c616f818105b2) (w 0x1f1c0b6885906d1 0x27641c18247067e 0x1cb4194882912d6 0xd04027870d0226)) (q (w 0x5c40de81c70cda 0x60415b80c9064e 0x7de0bb88be82e3 0x2bbc36287c70e5a) (w 0x5fc036807f048e 0xa2416d8245047e 0x324414832902e2 0x5fa0b8c181056e))) (q (q (w 0x5fe16d8245009e 0x6040b88321064a 0x49c3d84171840a 0x93c1184181901e) (w 0xa2e1338a9e8463 0x16ea167c32b1485 0x62c59b42d787be 0xb7e6318b4485b3)) (q (w 0x81412081db1105 0xc3e28883c48483 0x41c08583c112e5 0xc7e09581528637) (w 0xb8204bc09701e1 0x28a078c2fd0512 0x258424e433f8322 0x217c32243418936))))) (q (q (q (q (w 0x5dc26043c184b6 0x11a6130848c87a7 0x126e14483cb047e 0x4fc37283d90e4d) (w 0xda44668310827f 0x80e101849a87b3 0x15ca260c3cf0a41 0xf62288c9d3124e)) (q (w 0x1f9c3dd87e5049e 0x124a1ecc7ef0fea 0x59c30c889f025e 0x257c5b1881a8a2b) (w 0x163626984188acf 0x5a107c20f002d 0x10141fb425f84be 0x7744ab8a0e8b73))) (q (q (w 0x1cac22788188b77 0x2d40cd444f8b06 0x322c227883c8b83 0x1544188444f8b06) (w 0x248c47983130a0e 0x224c09385ed11ae 0xd2c0db4551894a 0xc0c21985d50e02)) (q (w 0x160e01d87bb05d2 0x64e45d81931921 0x12943f284231679 0x6dc1948087093e) (w 0x11e417b84330e02 0x2b2a043c03b0f76 0x2884173858309e6 0x1b7c6168b6f01ba)))) (q (q (q (w 0x22ec0c980e9010e 0xa5c3f387f50fe6 0x19e431240878b62 0xb4015897e836f) (w 0x10ce0128c9c805b 0x21c0c980150fcd 0x171626989ac8b07 0x7f62c981fd09d9)) (q (w 0x2dec0ff84ed145d 0x7742c185c5057a 0x10fa15ec7eb0326 0x1d1a276c2b7043a) (w 0xb840c984ed03fa 0x266a0fec297057a 0x7f45e482c10ea2 0xa5c15e82e10326))) (q (q (w 0x5a0fec5c50386 0x188c5ed836904aa 0x1c840b6816110aa 0xc9c08984410e02) (w 0xec3dd8297056e 0x254429c416d8192 0x11b4390425582ce 0xa8412a87471102)) (q (w 0x5c34c89c1049e 0xca40b681f1040a 0xec3dd87ef0326 0xa5c15e82e10372) (w 0x1d1a0fec08703fa 0x7f412ac907087e 0x64c14b82bd05c2 0x1d1c06f88ba83fb))))))))) (q (q (q (q (q (q (q (q (w 0x954194816d0412 0xa5c3f781fd12fe 0x2402043c193010e 0x260410e85bb0baa) (w 0x5b615c81dd052e 0x64e5c8843f0335 0xb84173816d1469 0x6c4588416d852e)) (q (w 0x87623584cc83fb 0x1862110c4e30441 0xc1c1bc425585aa 0x342a342a184ea) (w 0xa860c882a0856f 0x64a02fc27900bd 0xe1424541938b26 0xb060bc858a857b))) (q (q (w 0xaf20bfc31d02fd 0x217c0b142bd8712 0x2a18ec06f049a 0x5a1c4c307060a) (w 0xd242ea443f80f6 0x1a0c38c4349869a 0xd9c464821c8883 0x1a7a10ec71d0e4e)) (q (w 0x6dc1b4446d848e 0xcc43048894836f 0x6de12381b68917 0x50409e804902b9) (w 0x4f662181568093 0x138e36c82f70f69 0x43408581910071 0x2a340f38a9e821b)))) (q (q (q (w 0x2f2c08d81628323 0x13b64b281408237 0x14e6213829b0ab9 0x5020edc1db13c9) (w 0x340414547809e 0xbdc37240838012 0x59c0ac86188b07 0x1e603c87ca8b17)) (q (w 0x271a220c4410e61 0x10422ddc76f0bd6 0x72208c073077a 0x1ec06681630242) (w 0x19bc19b85f5082a 0x318c25284450736 0x1cec3d087ab0db2 0xcd2090c7a70f46))) (q (q (w 0x21c4320433581ae 0x1aac0f18a168b8b 0xdcc39641bd837a 0x2ee06b80ba86e7) (w 0x1eda2e8c4790db5 0xcee49886fd0676 0x1f92024c04902ad 0x99c23445d398fa)) (q (w 0x1474110852488d3 0x2740c586548443 0x9643e345db813e 0x2bc0cf855c84b3) (w 0xf4422f84991556 0x177e199842313ae 0x133426883ff17f9 0x168c293854c89a3))))) (q (q (q (q (w 0x108c1df8499093e 0x1b3c17b87308a9b 0x8561d482148b47 0x5a20a2cb950289) (w 0xc7a0b4c345069e 0xaec084431f817e 0x14c1f842bb821e 0xea60bb83c0868b)) (q (w 0x22421e0cc1b0f19 0xe7a2f1c89b137a 0x7ac27d45eb805a 0x1bfa2f7c1c3142e) (w 0xbb417b86fb0076 0x89c10f8b9085db 0x133c10a84cc843f 0x188c331836906ce))) (q (q (w 0xcbc2f688550bce 0x89e4b780a8842b 0x179e0f48b211121 0x150a176c2ed0d99) (w 0x22e1d683af0116 0xebe14c80af11dd 0x2d5a2fbc76716ad 0x13f40158b0b163a)) (q (w 0x2594009889b039a 0x2244540858d09a6 0x15cc30b83168c13 0x2b8c1e3801703e2) (w 0xa0c2468221165a 0xe3c210843d098a 0x13b430485e30962 0xb441a88bb11f6)))) (q (q (q (w 0x7343bd84fd0722 0x134c4b2858d0026 0x24ac54088911136 0x2a9c3bd42838226) (w 0xc5e26983971682 0x107421e8a8317ad 0x131621189f88843 0x13f628e88870a49)) (q (w 0x14765458b41071d 0x72247c127091d 0x3062037c24d00de 0x178e1b58367048e) (w 0x562304c2fd1841 0x1a6034822d07da 0x5b2116c24f05f5 0x265c2fc80b70166))) (q (q (w 0x298c00b42fb852e 0x2c6c2118aa887db 0x184e0d689768bf3 0x29942d580570649) (w 0x186402246179236 0x187638383610e22 0x1c1a313c3610c31 0x61a30ec61d0802)) (q (w 0xdac4fb862b0b22 0x37455b41878802 0x1c0c0c382e905da 0x72434682470e22) (w 0x1c44383862701d2 0x2fd430e86f9000e 0x1bfc01d8bf4830f 0xcea0c3c701030e)))))) (q (q (q (q (q (w 0xcca176c3290b26 0x127c58d85f900ae 0x1c3c31382ed0736 0x1c442ba8bf50e06) (w 0x1bfc2d887130e0e 0x61e0c3870d0b6a 0x2b14121854b09ed 0x109c38142ed8396)) (q (w 0x157414c8bf48bf3 0x32944eb45f98bf2 0xcec22e8bf48c3b 0x17e433e85b50dfe) (w 0x25241cd85b1030e 0x2f740f9861d0846 0x1c1c38986ff0c32 0x19f438885b10b6a))) (q (q (w 0x2b3230ec1870bf2 0x17dc17246278052 0x7ac5ab45f7839a 0x17dc5fa44f789ee) (w 0x18742d2870b0c4e 0x61e0c385f90cfa 0x61c38885770bf5 0x22244648b44830f)) (q (w 0x1c440c38b8e8b4b 0x17e64648a22830f 0x16042fdc4d30009 0xb1c0bc89148c3b) (w 0x19060f88bde8c67 0x18cc5e78ab515b9 0x9dc13886c916d6 0x1904164891304f6)))) (q (q (q (w 0x161c0f985b115d6 0x1cc42c08005058e 0x5c30e82470af6 0x10dc1988aea84e3) (w 0x49c3f986450b62 0x1f2c55a817715ba 0x98413586c916d6 0x1874138826d04ce)) (q (w 0x14163858703e6 0x99e2bd87310b02 0x15b2135c331086d 0x9ac43182d1059a) (w 0x49c2da87cb0662 0x2bac2bd873115ba 0x16d403c426b858e 0x9aa13bc57b04e3))) (q (q (w 0x1262135c2770b62 0x9ac211895d0832 0x14163858703e6 0x9ae30e830d0b02) (w 0x23cc2ac8a0d0a99 0x19bc332855f0b9a 0x2bac19884cd0daa 0x16d42d887cb122a)) (q (w 0x108c24f826708ca 0x7cc2bd826b0152 0x160400282c70b0e 0x46410a8c6084cf) (w 0x16d45fa89150f96 0x237c06483970ee6 0x20bc3988267130e 0x2a424f87610fbe))))) (q (q (q (q (w 0x7cc2bd883104d6 0x160400282c70b0e 0x2fd408c89da842b 0x25d43b989150192) (w 0x1cc410a83fb0772 0x9ac0548423093e 0x161c0f9857b1062 0x9c42c08005058e)) (q (w 0x856163889d0af6 0x99e1a883530021 0x8ee036823b0b91 0x2e42135c87f15a9) (w 0xec03c4271869e 0x9ee25d8b8884ef 0x27ba080c18b0201 0x127424c83c7093e))) (q (q (w 0x198c58c84948593 0x58c3a18855078e 0xbe2164c2c90226 0xac447742d18052) (w 0xbe634284c28563 0x10de0e381c901d1 0x2e9c19082231771 0xa0224ac1c9047e)) (q (w 0xec29087230a92 0x2e9c58781c9047e 0xa06497805300fe 0x8ee56a84ff0475) (w 0xa0601d82810e81 0x37c24ec8c50f79 0xa06477803b0502 0x7240a38925122d)))) (q (q (q (w 0xa0410387410166 0x245a059c03b11de 0x2cc015869b1612 0xae0e4803b11de) (w 0x8fc59381eb16a5 0x2ce0e4803b0e92 0x79c62684f115f9 0x2c2c269828d0166)) (q (w 0xac0e4803b0f86 0xae01d87691222 0x11a2059c26b0b71 0x9ae5d38749051a) (w 0x1c603882d30719 0x12140cb090009 0x14742ef42d39566 0x11a62bd86f0871b))) (q (q (w 0x1b22269c5e90009 0x11944d144f18ffa 0x1b240bc881e8a93 0x157400241798e62) (w 0x157649b80048a9b 0x15b64c0892f03d1 0x24bc2dcca65019d 0x45a2e4c057009e)) (q (w 0x21241948b7d036e 0x2e4414b82770f96 0x22740f4803b047a 0x4dc09788130b92) (w 0x179a08bc1131062 0xa5c34d801301be 0x6de44e81e91122 0x9de1d784330025))))))) (q (q (q (q (q (q (w 0x21042b3817713ed 0xba424d86c909fe 0x1a6c04084fb0e62 0x28ac009802716a2) (w 0x8fc12382771502 0x20c449781c90056 0x9de08b81b7045e 0x152c0f38b3f0a09)) (q (w 0x27640e58365048a 0x110c49443658026 0x2a8422f85590b4e 0xd9421380af016a) (w 0x6dc13b80cf1136 0x8c2314117822e 0xf6c1ce82450aa6 0x294c19380130396))) (q (q (w 0x6dc08b80cf1136 0x2ddc1118a888397 0x4c070869b03b6 0x724540823f1456) (w 0x20c40db81cb1302 0x18045b541b7822e 0x8ea0e5c1db156e 0x5942f889450c92)) (q (w 0x210420281cb0192 0x1c41882030512 0x5dc123806d0392 0xac398807f0d92) (w 0x72411f8327045e 0x6dc08b87f30ada 0x1b240fb87ca8397 0x1b403f824706de)))) (q (q (q (w 0x7de1948245047e 0x80e5b5822305e1 0x5dc2848a010851 0x1f2c3648405059a) (w 0x98c132884103ee 0x80c54f828b037e 0x1e6c47e8a7d064a 0x6dc08b87f30396)) (q (w 0x5dc1ba889c82ef 0x24a208bc205022e 0x10f454a81778b4e 0x6de14d84190aae) (w 0x15420e5c26116b5 0x246c00241f78662 0x8ee28c87308407 0x1213bc4230009))) (q (q (w 0xa4c0024289851a 0xa4e2ab8004851b 0x15c214dc5590009 0x228c00242cd8a9e) (w 0xd962a9800485e3 0x121b7c54f0859 0x109c0024375883a 0xa8e2a782a287b7)) (q (w 0x1214bc2970009 0x153c48842998532 0x108e4b78004883b 0x12213c54f09a9) (w 0x26340024429932e 0x110e4ef8004885b 0x1226ac9b90009 0x2784002450992fe))))) (q (q (q (q (w 0x154633b80048a33 0x122a9c9e30009 0x1c54002455790de 0x10f621e80048ab3) (w 0x18fa2b6c9ff0009 0x237c00245718a9e 0x177e52680048b93 0x122f3ca390009)) (q (w 0x2a0c00245e990f6 0x187654580048c03 0x12319c95d0009 0x153c14f463f956a) (w 0x190654e8004853f 0x12322cb030009 0x2884002464f96e2 0x19565c180048ca7))) (q (q (w 0x1232bcb810009 0x26b4002465b972a 0x19865c880048cbf 0x12333ca170009) (w 0x2ab4002466b97d2 0x19d65de80048ce7 0x121dfc3bf0009 0x2f4c00243b98772)) (q (w 0x19e64fe80048cef 0x1228dc51b0009 0xed400242b7856e 0x19ee3af8004876b) (w 0x1233eca650009 0x153c540456b8ad6 0x7a62a781e88d03 0x12341c54f1905)))) (q (q (q (w 0xddc00244c7898e 0x396072800486ef 0x8e2237c54f08dd 0xe4c00242398a9e) (w 0x117622e80048727 0x120fcc1f90009 0x10bc002423d847a 0x106620c8004885f)) (q (w 0x12067c54f019d 0x18c400240a98152 0xcce19980048c63 0x122c9c5930009) (w 0x140c002416b82d6 0x1a164c080048a07 0x28a21d3c54f074d 0x2c2c002468b8a9e))) (q (q (w 0x1a4e51a80048d23 0x2f8a043c0870009 0x5b400246958a9e 0x64e0c9800482db) (w 0x1234bc54f13a1 0x240c00244338866 0xb601680048d33 0x120fec54f03f9)) (q (w 0x89c002454f8bde 0x14e629c8004844f 0x120a2c1450009 0x17ac002421f843e) (w 0x6f60de80048bd7 0x12245c48b0009 0x9c400245ef8c2e 0xc5e18b800484e3)))))) (q (q (q (q (q (w 0x122c6c58d0009 0x1084002451d8a3a 0x185e52580048843 0x1234fc9870009) (w 0xbec00243af875e 0x1316262800485f7 0x12135c26b0009 0x6dc002438d871a)) (q (w 0xd242d38292800b 0x169e02a85e4836f 0x1796055814102b1 0x1162354c4011361) (w 0x2a4c36b4459870a 0x1c640b7878e8d57 0x1ae62bb87948d67 0x1ac2359c6b30df5))) (q (q (w 0x112418d46bb95f2 0x21c444d44498716 0x1af60b387930222 0x2a6c35fc2ab0f09) (w 0x1af4361c0c10d83 0x59c04d80a100ce 0xde435f46bd8d66 0x1b163598167029a)) (q (w 0x1b1408888710f15 0x2541f581670f26 0x1afc1a88a9a812b 0x1e4c0888853012e) (w 0x26436186b302ce 0x1acc0b386bd012a 0x33c2f48512812f 0x9401381ef0776)))) (q (q (q (w 0xde43598a990f26 0x7be0b382ab0f0a 0x14c2ba867d1139 0x1e6c0f7873900a2) (w 0x24406180bf081a 0x2463c986b3012e 0x13c05780230e71 0x244062810703df)) (q (w 0x1acc0b38793012a 0xcd444d4091812e 0x41c01186b30e72 0x89a04ac09702ce) (w 0x13c0738155019e 0x254006805d00a6 0x1acc0b381070046 0x1b140514023812e))) (q (q (w 0x1b04011809102ce 0x8e35980230182 0x2a6c54c80d302b9 0x59c3c98305060e) (w 0x19408180fd0d66 0x8c35986bf1546 0x19455186be8123 0xd6a04ac0230d66)) (q (w 0x7bc0a940978446 0xc1c54d8a990132 0x3d43598167060a 0x31601180950d7e) (w 0x2a6c04c85051135 0x25415d82ab0f0a 0x3f60488167018a 0x22b40f7c57903e5))))) (q (q (q (q (w 0x1440278069071e 0x28c04c80fd0e72 0x2a8c54d879b1532 0x2fc1558785060e) (w 0x31408482bb0186 0x1e4c0118091012a 0x1a2011c6b302ce 0x2fc1c7873900a2)) (q (w 0x59c3c981530186 0x2a6435f40698d66 0x1a635980690123 0x3040e883510d7d) (w 0x1a6359806914fe 0xde4082845f1135 0x1e1405780b71532 0x1a402782ab0e72))) (q (q (w 0xc401a86b302ce 0x8c046808f0066 0x1a615c8308809f 0x8c01980910d65) (w 0x23a42ba80a8811b 0x3cc1bc809302a6 0xaac3c2803101f2 0x1dcc04681670f36)) (q (w 0x8c01a87930d66 0xc2c05a88aa811f 0xe3c22385590536 0x2a8c137809f07ce) (w 0x24635981670f26 0x24408684490901 0x1acc0a987930922 0xc406780a902ce)))) (q (q (q (w 0x1e14046804f0066 0x1e4c35987730556 0x13e0478023006a 0x19c0328aa30635) (w 0x1acc0b38793009e 0x13e04782ab0f0a 0x30407f8a9b06f1 0xde2047c6b302ce)) (q (w 0x57403280931546 0xaac3c2808f009e 0x1acc0b38023011a 0x2a2011c6ab0d76) (w 0x1c2027c89b019e 0x2fe2038c855123a 0x854634408d8bf6 0x9cc03280a2811f))) (q (q (w 0xc14183800e8123 0x1c5608abc812b 0x3161d98abe815f 0x3f63c985030d71) (w 0x12dc07e851d1139 0x3f63cd87930966 0xb4c20c80b10ced 0x292404e410d8c66)) (q (w 0x100420187970d62 0x13e444e42158f26 0x17243008483076a 0x4dc32080db0052) (w 0x118c3c9810d0932 0x3f4221427384ee 0x26c207ec2770ab2 0x1e243c783e5042a)))))))) (q (q (q (q (q (q (w 0x1194300887d071e 0x131432a83990042 0xf1c09b83910c82 0x3f4199849904e6) (w 0x8c169863f021a 0x2272010c2770f26 0x114a010c0210bf6 0x8b410c81d90552)) (q (w 0x10044e3888917b6 0x19a44a2866f0c5a 0x15541fb40fd968a 0x1fe440f41d9923a) (w 0xec1d38378842b 0xcec4b887cc845b 0x195c3a5879284e7 0x6bc26f81b50cbe))) (q (q (w 0x2d3450281b309ca 0xaae2bb8830835f 0x137c0d981af18cd 0x1a642d08a688367) (w 0x22f43c98581036a 0x137c15588250366 0x1d3a0d7c1af09c2 0x122426741838306)) (q (w 0x218c09383808367 0x13402b8154836b 0xaae0c58492809b 0x9ce139833b0f3d) (w 0x1862184c18d02a9 0x1e72026c167009a 0x1e3c3c68783014a 0xa6a185c7190046)))) (q (q (q (w 0x1241aa8a511252 0xec067803b0152 0x11f40c6812f0262 0xc2401d804e8537) (w 0x21c4031818d1272 0x115c07b829b035e 0xec00380e301ce 0x159c2c0830a809f)) (q (w 0x25400781110066 0xd0c1aa83530152 0x24e40a9830906a2 0x6bc0c6803b00c6) (w 0x18c42fd891881ef 0xe3c185858106ea 0x13c06480e701ee 0x6bc01d800701c6))) (q (q (w 0x106c3b984dc8537 0xde41aa85670536 0xcc0f2838f09ae 0x13c07b818d006e) (w 0x38c07c80c901ce 0xde0d7803b000e 0xb1207bc1af0991 0x172415184bb059a)) (q (w 0xa6e1b780a883cb 0x79601d829f03c9 0x89c0f285b30ab5 0xe41c383b700d6) (w 0x1740c6815702a6 0x54c030804b001e 0x39c07c803701ee 0xec00380e3031a))))) (q (q (q (q (w 0x25201bc1af009e 0x63401b811112b6 0x13c01d800701c6 0x15c42be4037835e) (w 0xe3c1e8803b0152 0x2140ac805b07c2 0x974030821b114e 0xe60d7818d06f2)) (q (w 0x2cba030c0071549 0x116c1e2406b829e 0x1ac0ac87730826 0x79c15080f300c2) (w 0x3d41bc80c1001e 0x33a030c1af031a 0xe5c44e406b8076 0x18c209838f078a))) (q (q (w 0x18403580a902b2 0xe400782a103ce 0x13c0c680e706f2 0x30c06080f301ea) (w 0xec00380e3006e 0xe5c1874039835e 0x18620980f70b96 0x145c031c5810ca5)) (q (w 0x2141e7805b07e2 0xec2b3830b0826 0x324030838f165e 0x1860d7834306aa) (w 0x98c34681bf1139 0x304061814d00c2 0x3dc073804f01e6 0xdc0a8800701c6)))) (q (q (q (w 0xe41a1803b14a2 0xcfc4a68520809f 0x14c1a9835504ea 0x13c13a89510132) (w 0x3cc01c80f7029a 0x1c071818d006e 0x16e444e40378076 0xec01b805700aa)) (q (w 0x15ec00940378b6a 0xdc06d803b0e72 0xe2c25c829a8073 0x1860d7838e809f) (w 0x21c2042c1af10f9 0x6bc28c40e7835e 0x460d7801081ef 0x2a007c1af001d))) (q (q (w 0x6bc429400b835e 0x4460d7877281f3 0x12f20a7c1af0bd1 0x6bc5194151835e) (w 0x7960d7848c831b 0x2e620f3c1af16ed 0x6bc5d4421b835e 0x98e0d7867684bb)) (q (w 0x28fa14fc1af141d 0x6bc21742cd835e 0xc3e0d785028613 0x34a18dc1af0819) (w 0x6bc1c140d3835e 0xcfe0d786868677 0x56a1c0c1af1899 0x6bc24d415b835e)))))) (q (q (q (q (q (w 0xe260d783888707 0x99a1c7c1af0a39 0x6bc1c64267835e 0x8f60d7823c871b) (w 0x1712135c1af04d5 0x6bc04a43a7835e 0x2be0d780ae812b 0x1f7a086c1af0219)) (q (w 0x12943ea41af8af6 0x44409681568767 0xdfc1be848e876b 0x184223838c876f) (w 0x17ec2a984b10cae 0xeee2fd810c871b 0xf1632488510fa9 0x2c540c8815b16ad))) (q (q (w 0x17ec04682050cf2 0x6462bc87de811b 0xf4433e43e18fa2 0x17ec1bb86210cea) (w 0x1f7c2bb87d90c6a 0xf8413b81af0f0e 0x1f642bb87de87c3 0xfc629885fe87cb)) (q (w 0xfc429283cb0ba9 0x10362bc87d087e3 0x6ce1bf837d0365 0x6cc25285b10fc1) (w 0xc6c3ea86b70312 0x6bc3c3803b0f72 0x6261fd83e10fa6 0x154c030817d0c41)))) (q (q (q (w 0xbec21e83db143e 0xa5c1f085fb0852 0x10aa0bec1af0f0e 0xe2c31080f7143e) (w 0x14c457189f30402 0xf84144829903ca 0x6bc3c385fb137a 0x149c1d985ce8367)) (q (w 0x194c13581b116c2 0x1f8419881b30c8a 0xec3dc837f06fa 0xf843e981af0f0e) (w 0x16c42fd817d0f42 0x6ce144856a82fb 0x1a3c31081cd0501 0x1d8c0d986530532))) (q (q (w 0x6242ae83d501ee 0xe3c30e852f15a6 0xf840d787870bf6 0x1f620bec5b102fa) (w 0x5f41f241898aee 0x15dc2fd87d882fb 0x6bc3c382970ad6 0x14f449741b38fbe)) (q (w 0x15dc3b5807f0fb2 0x5cc1e985110d6e 0x1b74310871f0652 0x37407080df0326) (w 0x1f4404381b30192 0x1ee41be837b0322 0x1f6c0d787870076 0x1daa0c8c7df02fa))))) (q (q (q (q (w 0xd3c0b4823d0a22 0x37c0c986210e3e 0xdf41bd80dd01c2 0x3240c881af0f0e) (w 0xbec2fd889082d3 0x6bc3c387cf02d2 0xd342c9416987c2 0x14e433d862102b6)) (q (w 0x7740c881cd0bf6 0x5a4284829705c2 0x1f7c0c481af0f0e 0x19620b4c7df081a) (w 0xdf41bd83b7078a 0x5a43d083e10fa6 0x1c7c0be87db0f9e 0x5a42ba87de82d3))) (q (q (w 0xdac236816482d3 0x6620bec62d0bea 0x71c03e8269026a 0x6b41448a1a80fb) (w 0x70c14e41898bf6 0x17ec34881890442 0x1dc09281628313 0x5a40658b8480ef)) (q (w 0x142429b88908197 0x2c32781c10bf6 0x26940b041258cb6 0x4bc09581f88323) (w 0x9c41a3834b024a 0x58a092c12f0cc2 0xf34030419990d2 0x734062841b059a)))) (q (q (w 0xcea062ca1f0c6a 0x8141208b1714fa 0x6ce1ed819a835f 0x2b220e0c99d02c1) (w 0x6ca0eec061071e 0x2baa0d9c45f128e 0x245456e88d3094a 0x59c16b889e83f3)) (q (w 0x15b41e385b503f2 0x53c2d8814f0a5e 0x73400f841704ee 0x11941c7828108c6) (w 0x251c1ce8ac5062e 0xfc5fb000e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,124257364500594),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,80273610948728),(10,1080990366688133217),(11,1425454),(14,71946493676246668789299004826024402958),(15,1040449721490006130),(16,986406528108871734),(17,12214255649),(21,127005874454574),(22,896319142465953906),(23,1072111387911702669827462397966),(27,869281049879920779),(28,7932969232745121374354),(29,1581239),(30,126458467917914),(31,1135039057291722886),(32,297137347494716231541116469282),(34,36574175444396339576037408),(36,544759510679549847462585991314),(38,8117481728719608438817),(39,8154429270511741804690),(47,8892371075658583056529),(48,14228750536),(49,1135031362992357431),(52,864795044720591016),(53,1581171),(55,8782530966338704681682979587874833),(56,1022603762376443580140264611857),(57,9664061455),(58,15436824666),(59,10551947481160811274251),(60,12885884961),(62,8338914712451731021991),(65,9866182799),(66,119311240405195),(67,102816619053134),(69,279801350429790208583092281358),(70,1080990916712718450),(71,132503634886711),(72,72845455256526777952116872),(74,869296444452053131),(75,9298023808194401697969),(82,309514329630138465305336471574),(84,121510666362994),(85,8117414157133615882380),(87,571996610391708740530277302411),(89,34155991682703462462791694),(93,64987511238522682488291475),(94,911220587444230069240163860512),(98,69823546725023655358840967),(99,111527207249060129654824974),(101,15089589791725851959306),(103,1491059),(105,4482848325663525781442146834940040),(114,968375087236538482),(115,119311441690777),(116,1035928528602734689),(120,842273747780182166),(123,1135034113919172722),(124,14832836817),(126,1382800026556064457905028199057750219362140188),(128,4462667441651053929332178511077516),(134,8338914727845095194738),(136,121510733349021),(138,123615100178952994481725446),(139,12550791288),(141,86446239720617418101612558),(142,10551893430268634284049),(144,296757131589196120772567925162057333473311),(146,6899906535768206827634),(148,124258371461259),(156,102265051635847),(157,119857237680263),(158,5111711971772808855189187672096916),(159,12886147105),(161,1445740694684819470),(162,69520134538887693346193522),(163,64986515114354248252702858),(165,4685689757393953241241532473016346),(168,139103053611165),(173,98967590600871),(175,9298140900131283918875),(180,67),(181,1139513522344271986),(182,842273745968218226),(184,1080966727188471920),(187,16443408573),(188,9664659489),(190,1072108970650359255324858507286),(191,6899906540717217112215),(192,8855419042361449373723),(193,864771402066083873),(194,12885540897),(195,1277980),(196,574474001147821566115351511154),(198,986403230916870298),(199,1035945574924869696),(200,19647258430245742634549270),(201,6936818045460558168178),(204,19647110820264355939172366),(205,94018043199622),(206,131957033337013),(207,124804368777350),(209,14905419600110310195234),(210,92918531571846),(211,95117554827398),(212,99515601338502),(215,102816082509966),(217,69823436044552615561871474),(218,27506087995559712257204246),(219,9334903784442890092658),(221,10847144912192706764806),(222,842273747377660018),(224,18136064199188913963876374),(226,11476754478),(229,132502896615590),(231,72544072590553387317395590),(232,56825306493165181198278796),(236,8377382952218088548518203918508046),(237,100617193595030),(238,8523364152535621484658),(239,8855270421928506237040),(240,57124143269711187126960142),(242,98968060395688),(243,842273747646120104),(244,1884275),(247,1753209),(249,1753174),(250,1342104577746755594),(251,2535585955985303166299219354181646),(254,9334894774494520754291),(257,129757875617906),(261,837765199746654346),(263,52591188072104872689000474),(266,138553095815261),(267,2515266406971510306941989988876316),(269,995413729243398294),(270,475405548486222123813044486174),(271,842273747243212914),(275,995413728706117746),(277,34155733468823776454246414),(278,58337607614447471222325363),(280,11142342363015744405542),(284,7785363769252576936051),(285,83569393999902),(296,138553901154425),(298,9335038905077034336289),(300,1080969470195408960),(302,8523238036351483216022),(303,97318390079534),(305,986406526230118514),(307,869298643206906003),(309,8892371076209278574706),(313,1135012671697158205),(315,120410953375858),(317,1139531115805499549),(318,1080969475833340078),(319,8375790184001080483991),(320,127006881923186),(321,14362566776),(323,11585073225236054728730),(324,100617462112370),(325,1085494515534741673),(326,99517816004722),(327,102816485187731),(328,16108011632),(329,134155586650226),(331,102816619585650),(333,8154442783510117376146),(334,837769598330101906),(335,98967590625448),(336,869298093518168209),(337,837769598262722675),(341,66496713050082214595928203),(342,114859759342597481028821024),(344,8523229028602338467990),(347,134150553231474),(349,7969808679346279465096),(350,118210990121095),(351,121508719665298),(352,3579082724898160984081),(356,542281209391555010140188172302),(357,34155069282441135797829663),(358,986399382491603098),(359,1012669107979486760398422941730),(360,102816082485383),(361,1017933926738837618),(362,1139531116342124698),(363,7564079388915934544008),(364,65289410557456870878118033),(367,871566008315838952282819870752),(373,11806461178467179749408),(374,1085494518957334663),(376,842271545871089778),(380,136129065463146919049809389030130734678022),(383,1035933474257379361),(384,8486367065649156202560),(388,8080642278820318175346),(389,76170370253907366989185046),(391,69823546729544850863652978),(392,14020088509750865256508),(394,1414190210337841178),(396,120960977428619),(397,132505379938449),(398,19647258389713345988214801),(399,56826413324833400894414988),(401,1581152),(409,990912328974811250),(410,64986551913254707258335368),(415,8080516178031825715357),(416,9298145413631751454874),(418,71334740861516985543000203),(420,1139535512979595432),(430,869297544030822539),(433,1040455772025577647),(434,124808731189362),(438,61355900246275644908060686),(439,981901281160478835),(440,132502896468107),(441,131948911910927),(442,118211795902578),(443,1017933924591100018),(448,98967926169768),(449,72844680538322124993282214),(452,869296444452053127),(454,1085494518487900274),(455,127008157302898),(457,1085447783807238258),(458,12027736550504451858438),(461,37783396411922745173442592),(467,64987289796530653948436616),(468,34155069282443883503108113),(471,8523220017003292156018),(474,66196068168295132548989075),(476,986406529921523826),(477,8523382168582190710898),(478,1080969473349263407),(479,1049459124130234482),(480,8043618185727237677083),(481,1040455771018895529),(485,1085468127255675049),(491,102815478431790),(492,5111761497232619170548695148388384),(493,118211661160562),(502,102816283836462),(503,9298023790046486437952),(504,8892240471270127689898),(505,11806353092076122865689),(508,34155991687204313848209440),(517,1044962122311319761),(519,72845455256526777952116878),(520,594269252609198019654694723610),(522,86446239720557494717898774),(526,12885844032),(527,118211795427475),(528,8338896712343852466290),(529,986406529451376754),(531,15436898419),(534,1017933926604423282),(537,842273745229897842),(539,824254950284402785),(540,16107069552),(542,124259109585010),(543,95662813470735),(544,105565330546718),(546,12987070831177367224352),(549,15436562490),(551,76170813119897916750127136),(556,14564303000),(558,9298176929482018971762),(563,123314123386405015691821122),(564,10200997912),(567,981902925864427635),(568,66496823744058005826723980),(581,309519467786282299260091490318),(586,69823841746828046554751146),(590,14362869824),(596,96218408640561),(597,279803768576604364068803043350),(600,132506319544525),(602,66196547657538609962229900),(608,129756130787467),(609,123314123386405014953541657),(610,986406525491798130),(611,1017931725567844466),(616,8276094665860160089353458796740640),(617,1032479775902164654429017956383),(618,842273745968128114),(619,7121285486749087408281),(620,106115422871725),(621,37480722217142522764345388),(625,837753097937174585),(630,1017933375036678290),(631,8855477611149120323718),(632,79172890517519),(634,279798327561762288056119066655),(635,1080990919330046118),(638,68311761801783068609339406),(642,118761685377159),(643,12765561280206010277919),(644,842273746773524594),(645,13282196222757367775272),(648,23879015370789649801011222),(650,8117432186374928293921),(653,986391135013462130),(655,309512515282083774287235506190),(657,968390482211307670),(660,443220316574990212290379595807),(661,1085470326144606353),(662,119859653066785),(666,7121285482350571135129),(667,1022435325195247754),(668,1017931725836279922),(671,33853944681719847509622818),(674,132505849667754),(675,981886983751221391),(676,65587804742749496837095438),(678,124258908258418),(679,8523287577596651708530),(680,1139534964968824946),(683,127558852591730),(688,309521584070576447957808676896),(691,16107307089),(692,100616656593031),(694,129757875880050),(695,981870491076845706),(697,12322780866295170981919),(705,684613670256779321),(708,15053083658781287170102),(709,8117432186925086769185),(710,127003996086386),(711,13577312602188029632529),(715,1020099166546597742856454406176),(716,1080983763846643793),(719,102266997989527),(721,83567246254110),(722,279803768576604373966018437152),(723,8117414163180929843339),(724,1040432681274703918),(726,96722588789153246367678496),(727,3579064710499651502097),(733,18777536180887004683810397234389057567),(734,14499438098204019736582),(735,12550758446),(736,806238351946498182),(737,14942159955973048975366),(739,15089887040847405711394),(741,1884353),(742,3547451),(744,7084234337974791905344),(745,1135026959375114318),(746,124806650757288),(747,12986944727088460570656),(748,118477903405421912725274630),(749,515043206896254627164032450700),(751,972895729294139506),(752,3514649),(753,792352958149339777467081490464),(754,544759510679549847462585925770),(755,69520134538887693346340978),(757,7896107292887120011378),(759,9335092935626702545010),(761,36269877760486248263516184),(762,3547423),(763,8855477611151603449991),(764,13023964301730452537376),(765,15504007282),(766,14499591248083033849922),(769,3186983),(771,3186987),(772,55315034689386229911437448),(774,3481903),(776,3547439),(777,1080969475833340048),(778,3383611),(779,986391135013396594),(780,12886179873),(781,1711498158918041660),(782,127008157376626),(783,3350845),(787,127008760848519),(790,3547457),(791,3187015),(792,68312278770055771986509938),(795,3318105),(796,14942313105852063088706),(797,15052993570294320398402),(798,1085463728604979342),(801,3579078221848289452046),(802,1135031363327901810),(803,1364634672860545038),(805,6775032974612055878588697816588302),(807,9298176929482153582706),(808,131947905556510),(809,1135031362992357490),(810,986407080079450226),(813,842274297670066290),(815,1099002566443196530),(816,846779546565165170),(819,842274297670320242),(821,1098993770350174322),(822,1080944184179867760),(825,8338874179505261527154),(826,986406527370879090),(830,127007150391410),(832,1753203),(833,942158),(834,842273747041992818),(837,6936818044912748806259),(840,127558852329586),(841,846779546565034098),(842,138554908549235),(843,6899902032168378056819),(845,968374537145409671),(847,986407080079573106),(848,34156139261156903793066016),(851,24181431293125797785845777),(852,34155733468823776722993184),(854,968376736571383955),(855,972895730301067417),(872,8855477611151603654824),(874,37783211944482009621430304),(880,2434136767347830231678982132613144),(898,942176),(922,138554908508345),(926,837768498281513018),(932,1040432681274704047),(934,981883686357368922),(935,80273610948704),(937,7822338331537795268742),(941,123617277192009961460531234),(946,1135006073687965820),(951,86441553765684210439553055),(957,127008761258150),(1019,2535581004225146087821917471105046),(1020,1135026960918650973),(1050,14362820666),(1066,3383583),(1067,2629919),(1072,131951596798041),(1073,10551947470165694996502),(1077,837722313356206107),(1081,3383599),(1092,11806425149669892284448),(1093,2482463),(1095,15436791929),(1096,1884374),(1097,10551947470165694996494),(1100,1080963972637270070),(1101,1753270),(1102,1884342),(1103,12886081569),(1104,1044962120431952007),(1109,837771247731761298),(1110,118211527385238),(1117,1753166),(1119,19647258394216945615552526),(1123,3514721),(1128,3383643),(1131,3416379),(1137,19647258394225192422604814),(1138,842269348726972551),(1139,1491022),(1144,117659958714422),(1145,3416445),(1146,1753184),(1147,14315123807345938333762),(1150,450590),(1151,1490974),(1155,103366643826827),(1157,824241204979908742),(1159,129755929600175),(1161,12886392896),(1162,1491040),(1166,3383631),(1168,29319698112943135964528654),(1172,138554908508349),(1174,1044962120432017583),(1175,1040432130981970062),(1178,19647110820264355939139598),(1184,1035930179346415643),(1186,3481969),(1191,869298643206905886),(1192,6494024117452704669832),(1193,37783211921949166198521888),(1194,65289669010057027776749704),(1195,102816753819802),(1202,15167873163),(1203,15167774859),(1204,139104396001450),(1220,139102919434394),(1223,118211594494102),(1226,120410617782426),(1231,11806479192865420607517),(1233,29319698112917294823981070),(1234,1292568831210225696),(1237,139103389311181),(1242,29319698112917294823981078),(1243,13577312604388730871887),(1246,1085494518957400233),(1247,12987052816778052313120),(1249,132506319282349),(1253,55616491349509745386070151),(1254,119861063278730),(1255,15503081502),(1257,10551893420373096783894),(1258,532377691032703401500782886926),(1260,792729753094414482),(1261,29319845686869884500394006),(1269,16107880560),(1272,120410617634955),(1275,34155991687204313848217632),(1276,118211594018951),(1283,103366643654795),(1288,1080990919330029743),(1290,106115422855322),(1295,1040450275608289415),(1297,11806479192865622130720),(1299,11806479192865622065184),(1302,65288746528717261354746001),(1307,53199119357155448965939336),(1313,123616834470152191827386402),(1315,10551929453568162258958),(1320,851282596369686674),(1325,34155991763778151360233489),(1333,96768768483467),(1338,117269494144196338226946082),(1340,11806208973589042167833),(1341,122105197422654854925770786),(1342,102816485294234),(1348,103366643802266),(1351,1017933375103950986),(1359,1040428282691272873),(1364,1135022565288525917),(1365,98416425255046),(1367,1035946125889290383),(1368,1035946125889290374),(1371,1040432681274695830),(1374,8523413684433464967302),(1377,9298240001317547622554),(1385,15168282794),(1387,131956831862896),(1388,62871706577752443885592712),(1390,14631223386),(1395,12322934001327489499150),(1397,16912924796),(1402,85221816000646),(1414,102816753819818),(1417,995415378779332754),(1429,96768768532615),(1430,132506319184045),(1431,120960977182859),(1434,12987016787981905813536),(1436,65289410719586457463455889),(1441,72544072590563283458957483),(1442,12987016787981637378080),(1444,279803768576604378913216659487),(1448,101167351849095),(1451,1080990919329906854),(1455,1035890043547951183),(1456,1062973769357050028),(1461,98967590600824),(1477,1085463728873414798),(1494,1884190),(1496,942110),(1498,1040437628540108969),(1499,8080516174183870578843),(1500,8375664084311025746090),(1504,846779546028318867),(1510,98967590600800),(1519,138553633153194),(1528,6491118808599484406086204083363854),(1530,12215091228),(1531,11806461196059701379097),(1532,1135039062660833455),(1537,30),(1541,15053002578592818323462),(1542,66497856833787026402918545),(1543,6493974569610130817105),(1544,9664618512),(1551,39216688545572550453213186462837874828),(1556,37783396411922195417628704),(1557,166029410197518),(1559,102266796187706),(1560,62870046285209169762017416),(1563,15436030048),(1567,594245071879327059109264850984),(1572,15436611648),(1576,98967590600759),(1577,106115288629401),(1579,102258474082319),(1588,12483739706),(1589,16107618416),(1593,981886981401468955),(1594,1134992876058189917),(1599,1134990677303369817),(1606,14631485530),(1608,1884238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570227 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d0c5b081bf053d 0x16c45a1414f8b62 0x1aa447341bf870a 0x41c0b3891518d6) (w 0xa7c28781ed03d6 0xe440a78691037e 0x1534231828d015a 0x11941ed8539098e)) (q (w 0xf3c0d9819b08b2 0x2b4c299856d078e 0x17ec2a881dd070a 0x108407b40ad803e) (w 0x3de2fd800d07b6 0x53e14e819d0311 0x53c32981ad039d 0xe1456983e3040e))) (q (q (w 0x17ec339837503ba 0x53e00f80f7007e 0xe3c0ee837508bd 0xf8c094814e833b) (w 0x6742fd852f007e 0x6020a7c01f01ee 0xef4208807309fa 0x7b42c5809d0ace)) (q (w 0x3c1ad81890786 0x5c2fd89670ca6 0x46a039c9cf0076 0xf6403d82371116) (w 0xb0c2c585a704e6 0xa4c0dc855f1252 0x1cc0d6828916ae 0x14bc0a7803b139e)))) (q (q (q (w 0xfa40258227002e 0x81c10082090ada 0x3dc0cd805500b2 0x2b4c0f8838b003e) (w 0x12e05685fb033a 0x19d413185c105a5 0x7c0ce8ad30096 0x157c149404b8bf6)) (q (w 0x1ce1ce828080b3 0x17ec2998551015d 0x1ca04ec08d0406 0x1a2a00fc01f0052) (w 0x2b0a014c34b03fe 0x82433e85fb00ae 0x1ce06b821a80af 0x2be1758857148d))) (q (q (w 0x244f5804b0029 0x5206ac0d51036 0x37c2ef85230c3a 0x35440d800907b6) (w 0x2ea06acc6b13d6 0x5a42e140f787b6 0x53e0b482168237 0x23da0c4c1690c71)) (q (w 0x5a431d419d82d2 0x6fe0b485fc8367 0x4520e7c1690b79 0x5a426d411582d2) (w 0x760b4801c83bb 0x1b820f5c1690985 0x5a423341ed82d2 0x8060b484d083f3))))) (q (q (q (q (w 0xbe2037c16900dd 0x494342416982d2 0x1f1c17b8840824b 0xca44d242058076) (w 0x324070819313a6 0xd9c0a1816c842f 0x82404e4143842e 0x19b204ec03b00ae)) (q (w 0xec56b809d01aa 0xec00f8ad6813b 0x12c148409d813a 0x5cc102814281ab) (w 0x1bb439683730652 0x38406e8193002e 0x3543f78c6b02e2 0xda04ec09d0f8e))) (q (q (w 0xb1c0474037801a 0x35614d8b12811f 0xa20a1c2090bdd 0x113c0f940298362) (w 0x110410e873082e7 0x81606481648363 0xb5a10bc2770931 0xec575421b8062)) (q (w 0x1ccc410817b0f9a 0x13a43238234843b 0x31e063854309d6 0xa5c32d819305c1) (w 0xca42ba86928443 0x5841f981130302 0x17742f088550c56 0xec3e3848502ea)))) (q (q (q (w 0x15d404e89ea847b 0x276242872d0302 0x75c25184a1187d 0x198c1b584cd0426) (w 0xeac42a82af0c46 0x2744da81610322 0x5d411e80ef01da 0xec3e384790e5a)) (q (w 0x3be20082c8813b 0x2d1415483ad0081 0x188c331836906d6 0x75e1588ab68303) (w 0xcf20f0c0c903c1 0x7ac0b4861f0342 0x68606684a50946 0xe541e4862f0339))) (q (q (w 0x198c48e83f707ea 0xd9c12981a1099e 0x59406680eb06d6 0x18b42fa80771126) (w 0x1004321847708e6 0x3ae0ee89b680ef 0x68612b82530a16 0x150c2a082190301)) (q (w 0xc31181a106d2 0x19c40b1839510aa 0x6fc25284870c5e 0xfd42eb84cf033a) (w 0x1934337868907ee 0x100423b847300ee 0x91c53d85a88007 0x1efc093879e80ef)))))) (q (q (q (q (q (w 0x6860e785d8833b 0xec0dfc5810045 0x36c01882ba8427 0x8f62ba80788433) (w 0x8a0bac1751805 0xc8c0ba803b08d2 0x54c15a890682eb 0x692120c35100ba)) (q (w 0x130212bc0db006e 0x63423781a512a2 0x26405183e907be 0xcc23f80e700ce) (w 0x132c2698664834b 0x1fe442488130f6a 0x6942bd881f0e62 0x39c1fd83df031a))) (q (q (w 0x534080846508fe 0x41c0a4810f057e 0xca41aa833504ae 0xa8401983070a6a) (w 0xec011817504ea 0x22b43a9410182ce 0x28404a838900ce 0x3fc07a8a370132)) (q (w 0x2561bc80490186 0x3d61a883530ec9 0x69c0ae81030a09 0x84c086410780ca) (w 0x4320a4c03b0baa 0xd441a985d50b02 0x536080803b0046 0x59c0a68c5306f1)))) (q (q (q (w 0x444083418d82ea 0x69c01882bd146e 0x3fc45680a2834b 0x4c40ac81530222) (w 0x63403281a5006e 0x59c0a6837902ea 0xed423f8b3881ff 0x53407f80d7017e)) (q (w 0x117a07fc16702ea 0x74406980b7020a 0x2fc00880650bca 0x352006c00d01ae) (w 0x34e024845f0876 0x39c08280f915b1 0x1752069c04901a6 0x2543298547181a))) (q (q (w 0x117c1b780d50b66 0x22ac06980c30206 0xec1bc8305001a 0xde4182800d0072) (w 0x3fc080816702ea 0xe62ea8062801b 0x1a7414380590621 0x141c32e88d10b9a)) (q (w 0x16639e81270baa 0xd4c1338a510071 0x8c006835506a2 0x1912006c1010076) (w 0x175414f81e5045a 0x18e01d80288073 0xc451b80a9020d 0xd7426b8063034e))))) (q (q (q (q (w 0xd7418f81a50686 0xd0c182803900ca 0x5d400684d70b66 0xc82006c10102ce) (w 0xe6137838103ca 0x902031c0db1395 0x30403181a9025e 0x4040b38039060a)) (q (w 0x4201cc175001a 0x9bc0808039051e 0x1a540544039801a 0x54c25f80b5058a) (w 0x24c07383b50156 0x35c19a810b006a 0x1a5416240938182 0x4c40a880a90546))) (q (q (w 0x42c0a9815d08fe 0x24c0d4803700ba 0xec18280c100c6 0x8c0ba803918a2) (w 0x9bc08081670076 0x105c2a64037801a 0x1d34252821300b2 0x3d42ea8bcd0292)) (q (w 0xd444a7826714a2 0xdc194834306aa 0x8c080800d04de 0x23f4011400d8076) (w 0x5bc19140378076 0x360068187006e 0x18201bc57b02f1 0x15ec0114039872e)))) (q (q (q (w 0xec01b802280b3 0x39c34f400d801a 0x2841f58098806f 0x227c10d80e68127) (w 0x340b38333027e 0x4fa04ac4c50caa 0x195404a811108fe 0x3411e800d0c32)) (q (w 0x78c111800a812b 0x255204cc0a302b2 0x194030800b0732 0x141404d40a180ce) (w 0x3444f81670062 0x4fa055c00d027e 0x30c05040b5801a 0xc410c810f0212))) (q (q (w 0x2ac05a80db113e 0x3430c800d02ce 0x2ae17f88188143 0x1824031806902b9) (w 0x24413c800b0182 0x59c01880a301b6 0x227c30c80e700ce 0x2b4a031c00d0142)) (q (w 0x88c171820b06ca 0x10cc0a085e50132 0x9f40128009000e 0x59c04d80810146) (w 0x1e44f861900ce 0x1614012c04b0155 0x13c03180070046 0x25400489f908de))))))) (q (q (q (q (q (q (w 0x59c018809b01b6 0x227c30c80e700ce 0x3409f80a1001a 0x13e006889e800f) (w 0x340278031027d 0x9140f183808063 0xb5c290404f8486 0x43c0f1838107d2)) (q (w 0xaf403080930432 0x36c08480c30a0a 0x1c30c813f0062 0xc60b3800d113e) (w 0x2ac031c57700f1 0x206006839d00d3 0x3409f80db08c5 0x18e00680628123))) (q (q (w 0x2ac23e836f0095 0x204048800900c6 0x3409f80db0062 0x242ba83328013) (w 0x11f4042807901f2 0x34003813f0062 0x10940968496800f 0x2459781828013)) (q (w 0x260068619000e 0x60c098823d044d 0x240068619000e 0x44407382d88063) (w 0x12e401880d7017e 0x227c30c813f0012 0x95410e4009801a 0x3430c8425025a)))) (q (q (q (w 0xc41e881828063 0xc6004800d000e 0x12e40888035074d 0x55c159813c80c7) (w 0x2fc21280bb00c6 0x1c0b383d10306 0x3444f8619027e 0x4b40c140638b36)) (q (w 0x2401880630262 0x26003800d0c32 0xf9c1f5847106dd 0x8f402540318716) (w 0x3741d880070742 0x3a031c00d027e 0x12a040c35906ae 0x2dc1b740858aea))) (q (q (w 0x16403c40318062 0x18e00680630123 0x3403c85770049 0x18640b384630062) (w 0x3409f80e708fa 0x9406e8058804b 0x4fc03c80630012 0x15433e4025801a)) (q (w 0x4fc35780908063 0x96031800d004a 0x27a02ac00d00d1 0x12415580970a8e) (w 0x8f4054405980ba 0xb62031c009001a 0x15d42c6406988fe 0x18c033815500f2))))) (q (q (q (q (w 0x340b3806900c2 0x2fc02a841f01ae 0x3430c800d113e 0xae4040805880cf) (w 0xdbc061810b0092 0x59c06e8a2d08be 0x227c30c80250012 0x3400380670306)) (q (w 0xc2024c1bf00c6 0x1540b38155009a 0x1c033818300ba 0x18c006889f0c32) (w 0x14433e40318092 0x59c079809b00a6 0x60c02e8055004a 0x12444f800700ce))) (q (q (w 0x12600686190062 0xcc05181e3021d 0x8a41a2809e809b 0x134040800f012e) (w 0x124230839700c2 0x17402a802502ce 0x227c00380670306 0xc406180c100c6)) (q (w 0x307a024c00d0c32 0xd40078061044a 0x151c04d809f0066 0x30406180490b16) (w 0x60c02e80630062 0x340b38619113e 0x19c0128009000e 0x1442ba867c8013)))) (q (q (q (w 0x60c03c805500a6 0xc6006800700ce 0xc404d80fb0109 0x227c0c1807900ba) (w 0x59c03380090c32 0x1540128007001a 0x30c2004c00d027e 0x60c01a83b900a6)) (q (w 0x108c4ca80730222 0x59c0998277042e 0x227c30c813f000e 0x562012c009001a) (w 0x59c097805d0152 0x2fc07b40318012 0x1c0c182f10256 0x3430c813f0012))) (q (q (w 0x1262c280aa800f 0x15c024404d8cfa 0x134029809b0636 0xd2c1a3800f0066) (w 0x4fc0b38031069e 0x82444f805d004a 0x1c09784d50046 0x3e004800d0c32)) (q (w 0x3c06180a90a29 0x1c0048025027e 0x3411e800d0c32 0x261308016800f) (w 0x5a006c4d9002d 0x10d40c4400f822e 0x3b426685d700ee 0x17743318a7906d6)))))) (q (q (q (q (q (w 0x17e422240258c46 0xce0d780168063 0x2022024c08d002d 0x13c55b404d90d6) (w 0x133c01a8c0e80ab 0x1660c5849f0222 0x18e22884551241 0x1560e481d700a9)) (q (w 0x13c2033c0c90095 0x2122034c06d0c7a 0x1a4039c5b103ee 0x1ec03940778392) (w 0x1e43da8077002e 0x10740678813103e 0x167c32240738aea 0x9ac03bc5fb0096))) (q (q (w 0xe7a040c83518d2 0xd8c3bd807705da 0x2162fd81c904d6 0x2bac1988c291229) (w 0x214046c9130f36 0x23c03985b10102 0x24606e804a8103 0x1ed441a80938242)) (q (w 0x67409383c102be 0x24c3db404d809a 0x1e7c3da883518d2 0x122c42440938f52) (w 0xbdc01240958f96 0x122c4198c7f0de6 0x1112012c663137e 0x9436d87cd08f2)))) (q (q (q (w 0x12c03b80c901ba 0x198c04a857903e6 0x147c06e8582804b 0x23d440f88210096) (w 0x24c04680250f82 0x21543068c2b00f6 0x16c402681630be2 0x23c040801700f6)) (q (w 0x15e403c402580e6 0x94026c00703e6 0x21543118bf6804b 0x32406e84150dc6) (w 0xcc404280170096 0x323456e85b1102a 0x14b43df88130f4e 0x9603980251012))) (q (q (w 0x37c45f84a90025 0x52c03480c901c2 0x12c0f940698392 0xe6a039c0c901a2) (w 0x1fcc3f387f50ba6 0x1e8c3dd87f50662 0x940c285b1004a 0x1de2ba87b4804b)) (q (w 0xc251808b03d9 0x268c12d82c10862 0x20bc27886c91082 0x139c340844d0aea) (w 0x1c143418567024e 0x15413f892e8007 0x14dc11c89d480f3 0x284403c806d00fe))))) (q (q (q (q (w 0x1e620086810392 0x8440c0407f8872 0x251430685430466 0x1d84200824f0b76) (w 0x15d421c85f110aa 0x1fc00b807b0ede 0xc382868309ce 0xc2ba88128007)) (q (w 0xe067802500ee 0x25142c783a50081 0x17c40cc832d0656 0x96c20286a70752) (w 0x49c27886c91126 0x1c34040418ec2 0xe20e800300ff 0xc406480ad1085))) (q (q (w 0x218437682f7013a 0x206c40787b10006 0x9442089eb18d6 0x9463589eb0122) (w 0x5f433740318006 0x32406e84e305be 0x11400b81c90096 0x1ed43d488350802)) (q (w 0x6042a140818f46 0x7e42c4408b8802 0xcb4195808b1486 0x128c4a286230b5a) (w 0x276c4da85f110aa 0x49c16384e710c6 0x15400b408d8802 0x7cc031806d00f6)))) (q (q (q (w 0x100404680c90096 0x20bc3b087f3103e 0x164412980ea80ab 0x26fc05285970942) (w 0x25142008b35168a 0x218c42a86630be2 0x2362fd8a1080c7 0xbdc02580dd0dc9)) (q (w 0x18c04680171112 0x7cc43188550c46 0x19c04080550af2 0x20402a857903e6) (w 0x68c250818880c7 0x10242ca82f5099a 0x5c0228889080e 0x16b4196832b011a))) (q (q (w 0x1d143f486230cc6 0x215403388628123 0x7cc03187e70122 0x15604080550af2) (w 0x174103896700b5 0x6d400984ed078e 0x7c318841707b6 0x129c2328bf50bf6)) (q (w 0x226c48a89db136a 0x5c0398c69024e 0x139c3cd80410596 0x31a447389150802) (w 0x64416781b28083 0x128c2ca84750b2e 0x276c4da88550942 0x1cdc033812710c6)))))))) (q (q (q (q (q (q (q (w 0x1004020857b0f22 0x2454473889b18d2 0x23400b404180aa 0x202456e8599008a) (w 0xc01280411026 0x3742e840318062 0x198c02587c1168a 0x1dbc2bc885503e6)) (q (w 0x244c3cf87bf0056 0x1f1c3e580030f76 0x23d2001c0250062 0xc012c17b000e) (w 0x1f2c00381ee8063 0xe00180310083 0xcbc034831d002d 0x1bc00b40318232))) (q (q (w 0x14341cb866f125a 0x15624f8111099e 0x31423281130b5d 0x1545978013143e) (w 0xb2421280310e22 0x1ed440f84f10806 0x1a0c608882f0ec2 0xc600185750d02)) (q (w 0xba40f88529028d 0x1d24535823f1092 0x15613681c90b62 0x127c02dc61b0a41) (w 0x2240288b2f07a2 0xff425684ce80a3 0x19e0f5820080c7 0x1a603182ef0b8e)))) (q (q (q (w 0x19420784b50635 0xa945b580658316 0x1a437885f300be 0x21241988a2300a2) (w 0x2fc42d8824b0492 0x23cc30686230cc6 0xb1c2f685f110aa 0x44c00b8761105e)) (q (w 0x6ec53d88e280df 0x802040c2f305de 0x18ac463806302d2 0x46c30280811446) (w 0xcc406680cb039e 0x1a8c46380588103 0x2240238051165e 0xb341e680e6808f))) (q (q (w 0xbf406080350216 0x11c0328b6b0c12 0x62c00c88e3048e 0x20437881a100be) (w 0x3242d888490662 0x1c44062806f02ca 0x44c08c8123023e 0x15fc34182c709ce)) (q (w 0x15400b8761105e 0x17ca01ac5750d02 0x924142804780d2 0x289c51183130496) (w 0x198c2d888490662 0x17b442a88d70c46 0x1a0c163803502c6 0x15400b8761105e))))) (q (q (q (q (w 0x5c03d85750d02 0x1a0c3da881f00aa 0xc400185750d02 0x19fc0454031819e) (w 0x3142128012806b 0x5a028cb2f0932 0x58c608807b00f2 0x1a040288113023a)) (q (w 0x1c4425d803510aa 0x1d84273832d065e 0x46418a40359082 0x10c41ee81dd029e) (w 0x150c59a8b45075a 0x18ac30a8945118e 0x16b435086230c52 0x20bc2cd8485006a))) (q (q (w 0x1b2201ac8410802 0x93c12d801700f2 0xc2ba8841006a 0x1a0c06780770062) (w 0xd401885b6806b 0x10c11b40318e0a 0xe3441a40358376 0x2b9a021c0310006)) (q (w 0x13f400e83c70c9a 0x1eac62b801d849e 0x30ba028c4010e76 0x1ec40288017011a) (w 0x17ec3da87a90086 0x1742ed40438062 0xf444b386c90682 0x238c1c98247049a)))) (q (q (q (w 0x155c20581b9039a 0x10b4030850d0ef6 0x17ec4de83770962 0x1ec14185b1071a) (w 0x21442480170662 0x10c2bc838d0b62 0xc4001838d03e6 0xc4001838d1136)) (q (w 0x2104200801c8087 0x7603d882f0ec2 0xe3c0f78551061d 0x16dc00185fb1356) (w 0x17ec0468017003a 0x226a00ec0430062 0x17ec001801d021a 0x160c49a401d8062))) (q (q (w 0x23d402580c901ba 0x23400b807b049e 0x10c48a881b103e 0xefa00ec031003a) (w 0xb6c555869112ca 0x17ec025801f05a6 0x7400188bb0087 0x7600e88e70062)) (q (w 0x10c24e4031883a 0x244c018801d0006 0x1040128003803a 0x8c43ac40038006) (w 0xc0f4401d832a 0xc6001844a804b 0xc018812700e9 0x12ec10b88908083)))))) (q (q (q (q (q (w 0x46408988490e22 0x20f416a89408087 0x44c447857704ee 0xc02080310086) (w 0x3840744041804a 0x1412028c2630087 0x13a02ac06d0a92 0x71c34d82e50512)) (q (w 0x1ec063405981c2 0x1763f98841049e 0x15402e8059002d 0x210441d80150802) (w 0x16c402ec81f0fe6 0xc424889d1122 0x162032c041004a 0x2064074840100aa))) (q (q (w 0x93c5af80bc80ab 0x5a037c2910aee 0x3244037805580aa 0x251431185770522) (w 0x152037c5f110aa 0x15dc1488c9100f6 0x16c4001806f02c6 0x2244012804100ca)) (q (w 0x944001889d0006 0xcca020c00300ca 0x118c088839106da 0x1440218139131e) (w 0x66a021c27701d2 0xba45c580e514d6 0x5c1368a2300b2 0x1b403d84f10c4a)))) (q (q (q (w 0x166c40f809509a6 0xc02e83311026 0x1ed440981270082 0xc44e87f3004a) (w 0x166c00187b502e6 0x30a461b40558082 0x154225803d0662 0x4a01ec0030082)) (q (w 0x14461b405587a2 0x98c21180e100aa 0xc44881130612 0x11a028c03d004a) (w 0x289c15381d5041a 0x235c31186630626 0x6440e085ed10aa 0x1d84417833102c2))) (q (q (w 0x1641e3820e80ab 0x4e408883910666 0x2ac44c78aaf08c6 0xb1c02a80c904c6) (w 0x15640f87f304ee 0x32440218059087d 0x15dc40c80e9098a 0xc4028889100aa)) (q (w 0xf402080250006 0xc6248003113a 0x1c0018890804b 0x17d43254003804a) (w 0x96331891d0cde 0x10044ed85b30429 0x31ac63980730646 0xec047857b11ce))))) (q (q (q (q (w 0xc2c2da88988063 0xf62d9803b0f1e 0xf4064804b1135 0xc6035803b0062) (w 0x117c230841b0071 0x161c1dd81f28073 0xf62c080310076 0xf403580211135)) (q (w 0xe2010c03b0062 0x161c011403181ce 0x8400381f30076 0x151401b40078b96) (w 0x1e0038c028043 0x5a011c19f09dd 0x71c00b403783f6 0xf645080168073))) (q (q (w 0x5a020c23f002d 0x99400b40438392 0x15611785e680a3 0x2af202cc90f002d) (w 0x2a7c00b405d845e 0x1ae4ec801680cb 0x5a037ca8f002d 0x2cac00b4073965a)) (q (w 0x1de5e0801680eb 0x5a03ccbb9002d 0x239400b4081976e 0x2263688016810b) (w 0x5a045c3cb002d 0x51c00b408d86e2 0x2465448016811f 0x5a049c171002d)))) (q (q (q (w 0xa2c00b409582fe 0x2661c18016812f 0x5a04dc22f0289 0xebc00b409d837a) (w 0x2865fc8016813f 0x5a051c2d1002d 0x9ac00b40a5892a 0x2ae0e580168153)) (q (w 0x5a056c437002d 0x1f400b40b587e2 0x13e027801680fb 0x300a00bcbb5002d) (w 0x19a001c0070006 0x3a43a7400780c6 0x2ee186800280cf 0x19fc0c7846500e1))) (q (q (w 0x91c2a180b314b6 0x96444f86b500da 0x2141eb80410f76 0x1f142808015015a) (w 0x24c38e87cb0f82 0xc2df889d0076 0xa5c0db85b680e3 0x22740f48661013a)) (q (w 0xc2df807106c2 0x2160ff800280e3 0xa056c2090005 0xbc400140b38b7e) (w 0x2fe09b8002817b 0xa060c1350005 0xc9400140c38642 0x32e1a78002818f))))))) (q (q (q (q (q (q (w 0x7d2066c3270005 0xa5c00140d18176 0x35614a800281a7 0xa06bc34d0005) (w 0xc6400140db8a12 0x396503800281bf 0xa02ac0550005 0x16400140e7942a)) (q (w 0x1be037800280b3 0xa075c3d70005 0x2c3400140ed92ae 0x3d6327800281e7) (w 0xa07bc1e70005 0x197c00140f993e2 0x3fe330800281f7 0xa080c6670005))) (q (q (w 0x97400141038cd6 0x1de03b8002820b 0xa03cc0790005 0x20400141078a36) (w 0x42629580028103 0xa085c6ad0005 0x4a4001410d88ba 0x4463428002821f)) (q (w 0xa048c0910005 0xcfc001411787da 0x24e04980028233 0xa08ec6930005) (w 0x254001400d801a 0x21e0438002812b 0xa08fc3490005 0x5b400140998132)))) (q (q (q (w 0x48e0c980028243 0xa093c6970005 0x3c400141299386 0x4ae219800281e3) (w 0xa016c02d0005 0x153c001412d83fa 0x4c629c8002825f 0xa04dc09b0005)) (q (w 0x17ac0014133843e 0x27604e8002826b 0xa09bc1430005 0x28400141398c2e) (w 0x28e05180028143 0xa007c00f0005 0x2940014005800a 0x4f653e8002814b))) (q (q (w 0xa0a0c16b0005 0x2ec07e41438cb6 0x12602480028177 0xa03ec07d0005) (w 0x9ec00140fd824a 0xce0198002824b 0xa014c0290005 0x884001405780ae)) (q (w 0x51608f89688007 0x44404c842700f9 0xb7203ec0b3022e 0x3cc0d480a30072) (w 0x3dc061814506be 0x2fc06080810012 0x2cc045811900fa 0x19c00940098076))))) (q (q (q (q (w 0x1c4004889c8073 0x19e4b2806e8013 0x1bc03389670065 0x2d2037c009084e) (w 0x40c15c8735139a 0xe4c2b780b705c2 0x19c08f85b7011a 0x27407f80fd0276)) (q (w 0x2cc03780d30222 0x2644e803b0012 0x19e00880d700ed 0x1be028825f01ed) (w 0x284073813d0ba9 0x49c006801080e3 0x360048017027a 0x242d9801700e1))) (q (q (w 0x14404140118166 0xcc004806700ca 0x16dc0598127027a 0x4f40f240118022) (w 0x440244017825a 0x11ac2b040118012 0x1463e687c107de 0x23c43c784af0ac1)) (q (w 0x1963cd879d0df6 0x6c200bc0170199 0x1940f98051015e 0x13cc23186191552) (w 0x79401480ab00e6 0x1b405c80b10652 0x24409e8127001a 0x5c0078033022e)))) (q (q (q (w 0x2cc0048011012e 0x7941148202801b 0x25c063813d019a 0x24008800d0166) (w 0x462a5803c801b 0x5e06780490011 0x16342fd8bdf00d5 0x33c00b85b10012)) (q (w 0x16a2006c00d0166 0x10c04484f70786 0x1642d585b6802f 0x76c5a88aab00a6) (w 0x31c11185d500f2 0xec020806f0c26 0x5c07580b3014a 0xa6004800d0086))) (q (q (w 0x159c27d84ff13ed 0xb9401382e9113e 0x1bc014809515ea 0x3ac02080a5048e) (w 0x10c015803b0166 0x2400680170126 0xe1c0bb82b6802f 0x4bc09581350336)) (q (w 0x474076829f009e 0x23c01b810101b6 0x9e0e2804301a6 0x1d2007c575001d) (w 0x27c0cd802d0022 0x3d405281c5004e 0x3c06980a901b6 0x3402180170b62)))))) (q (q (q (q (q (w 0x7439f40098012 0x21cc0ec400d832e 0x22241fc862309fe 0x2624018400f849e) (w 0x2cd424f80de8023 0x100450f80250046 0x302a00bc0ef084a 0x61c24181150746)) (q (w 0x18440928011001a 0x19bc00d83c70226 0x2d141158b491346 0x5c23284570956) (w 0x2420080ef0836 0x1ec0f984e70076 0x10e4341881f0012 0x3606785750afe))) (q (q (w 0x11940728a1f0025 0x1c4405d810b0196 0x204c007864305d2 0x15d420e8761105e) (w 0x166c01d807b0802 0x33c38280090d06 0x16dc3408439001a 0x56a006c0cf0076)) (q (w 0x33407681c3010a 0x1cc2007c2e105ce 0x243938651008a 0x1cb4067803b0e3a) (w 0xba006c1e9001a 0xd9a008c5f5040a 0x92412580690eb6 0x1e3118663000e)))) (q (q (q (w 0x29d408d86030069 0x5e615824b14f6 0x1c4415685f3133d 0x3c45b5810918ea) (w 0x3044378805f01ba 0x924126824b000e 0xec20e8681058e 0x15d4424882f0ec2)) (q (w 0x188c2f688f30b62 0x74c023401b90aa 0xda411a82a90672 0x188c331801b06d6) (w 0xb1c2f888550c1a 0x20bc3b0803b083a 0x6e2d885751092 0x400c80d1046d))) (q (q (w 0x29c53a80170c0e 0x31400940018492 0x127c63a821501be 0x13cc0944013903e) (w 0xba4230810505ca 0xcdc36a895308ca 0x158c23d40178aca 0x133429f83ff0b3a)) (q (w 0x231c0038063099e 0x182c307887311e6 0x92c53d80010c6e 0xca402d40018492) (w 0x2b42b980c7078e 0x287c230890b0722 0x19bc35284cd08ca 0x5c00080110c9a))))) (q (q (q (q (w 0x44c00780d50026 0x6c4e981630192 0x1ec273853b058e 0x1074340857f0012) (w 0x207c41787610076 0x342d885751092 0x2ec40f48683019e 0xec18087c08003)) (q (w 0x603f8000800f 0x242fd839700b9 0x4c4071400d8002 0x2274007c5fb0096) (w 0x7c44e40118002 0x4644d80010022 0x17da007c01f001d 0x4dc00280230c4e))) (q (q (w 0x1600085b10bf6 0x4e393823b0b49 0x6640f881130221 0x21c009807b09ea) (w 0x4e004824f0002 0x26c001807b03c1 0x93c00982e90b46 0xa4400080870012)) (q (w 0x482009c13f1892 0x274c0b180c90226 0x1ec00080870012 0x5e00080870012) (w 0x442d880050025 0x4007889a8027 0x10f44948002801f 0x34c2fd80fb01ea)))) (q (q (q (w 0x4462480198002 0x7c407e401b8026 0x6ac0dc835f046e 0x1540808003035a) (w 0x2242001c0090002 0x6e406d812301c2 0xca407f81f1046e 0x188c00182e906ce)) (q (w 0x5c2f888550c1a 0x24000808700f6 0x645d6401d8032 0x4409f801b003a) (w 0x6e408040118026 0x93c444823505d2 0x183431180010012 0x5c03d85f110aa))) (q (q (w 0x4e00080870012 0x3e008803b001d 0x3e00785cb0021 0xb4c00f80f90179) (w 0x226c00085fb04ee 0xbf40054011913a 0x1401c81430ad2 0x3c00085b70282)) (q (w 0x21401088908017 0x15a408682fd0baa 0xe4c00c814301b2 0x41c09c800b0b62) (w 0x2e00780010022 0x17ec00f8131007d 0x2b456940118002 0x1544006802300c2))))))))) (q (q (q (q (w 0x42fd801f0262 0x6e1e38510801b 0x32447387f715d5 0x31ac56e804b001a) (w 0x244e7889b122a 0x3644e800b0002 0x3a2009c0131891 0x210440d81df0286)) (q (w 0x27da00ec00f0002 0x54280814305d2 0x1cac3988651049e 0x74009871d0e4e) (w 0x40068141000a 0x43a002c5b70012 0x1741c983910036 0x12c00f81310192))) (q (q (w 0x14004889b11ce 0x23fc44e80010bf6 0x3f409d8006801b 0x21429885e30222) (w 0xbf407a85d50266 0x188c00182e90606 0x1ec2f888550c1a 0x2c0078009002e)) (q (w 0x42d88019010e 0x645d6800d000a 0x134002800d0b62 0x226a002c5b30007) (w 0x1400080570022 0xec44e80030076 0x16d400140018006 0x2)))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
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
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h59 h79 h97 h103 h112 h117 h124 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2570227 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4120,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u117 Z1059 117),Z2019,Z3496⟩,⟨Z332,Z1234,(R (R Z2270 u112 112) u124 124),Z3827⟩,⟨Z606,Z1426,Z2652,(R Z3949 u103 103)⟩,⟨Z792,(R u34 Z1719 34),(R u63 (R u59 Z3031 59) 63),Z4033⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4140 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1109 82),Z2096,Z3613⟩,⟨Z404,Z1286,Z2330,Z3875⟩,⟨Z631,(R (R Z1495 u95 95) u125 125),(R (R (R u117 Z2750 117) u119 119) u125 125),(R (R Z3969 u79 79) u103 103)⟩,⟨(R u18 Z887 18),(R (R Z1795 u97 97) u103 103),(R (R Z3200 u61 61) u64 64),Z4051⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4163 u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2154 98),Z3651⟩,⟨Z497,(R u82 Z1332 82),(R Z2376 u112 112),Z3911⟩,⟨(R Z670 u79 79),Z1528,(R (R Z2883 u55 55) u64 64),Z3988⟩,⟨Z951,(R u98 Z1840 98),Z3323,(R Z4070 u112 112)⟩⟩,⟨⟨Z281,Z1212,(R (R Z2221 u111 111) u123 123),Z3756⟩,⟨Z558,(R (R Z1390 u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),Z3929⟩,⟨(R (R Z747 u31 31) u47 47),Z1606,Z2966,(R Z4013 u124 124)⟩,⟨(R u82 Z1000 82),(R u98 Z1936 98),Z3437,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4124 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u117 Z1069 117),Z2028,Z3536⟩,⟨(R (R Z352 u79 79) u103 103),Z1262,(R (R Z2297 u47 47) u61 61),Z3832⟩,⟨Z613,(R Z1442 u124 124),Z2670,Z3954⟩,⟨Z797,(R u98 Z1737 98),(R u59 Z3042 59),(R Z4038 u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4146,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1120 82),Z2109,Z3617⟩,⟨(R u1 Z421 1),(R u18 Z1299 18),Z2339,Z3895⟩,⟨Z643,Z1500,(R Z2776 u53 53),(R Z3974 u79 79)⟩,⟨(R u82 Z903 82),(R u34 Z1810 34),(R u128 Z3217 128),(R Z4056 u112 112)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4167 u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1184,(R u98 Z2161 98),Z3684⟩,⟨Z512,(R u59 Z1345 59),Z2448,(R Z3916 u124 124)⟩,⟨Z703,Z1533,(R u128 Z2900 128),Z3995⟩,⟨Z961,Z1854,Z3335,Z4076⟩⟩,⟨⟨Z293,Z1216,Z2228,Z3761⟩,⟨Z565,Z1394,(R u59 Z2602 59),Z3933⟩,⟨Z778,(R (R Z1630 u31 31) u64 64),Z2990,Z4019⟩,⟨(R u82 Z1010 82),(R u98 Z1943 98),Z3456,(R Z4106 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4130,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1083 18),(R (R Z2058 u103 103) u112 112),Z3543⟩,⟨Z389,Z1268,Z2309,Z3856⟩,⟨Z617,(R (R Z1469 u31 31) u61 61),Z2683,(R Z3959 u124 124)⟩,⟨Z820,Z1746,(R u59 Z3079 59),Z4042⟩⟩,⟨⟨⟨Z172,(R Z4150 u124 124),Z172,Z172⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2128 34),Z3632⟩,⟨(R u65 Z446 65),(R u82 Z1316 82),Z2354,Z3901⟩,⟨Z653,Z1504,(R u117 Z2783 117),(R (R Z3979 u79 79) u124 124)⟩,⟨(R u82 Z910 82),(R u98 Z1826 98),(R u128 (R u127 Z3292 127) 128),Z4061⟩⟩,⟨⟨(R u65 Z232 65),Z1192,(R u59 Z2180 59),Z3726⟩,⟨Z531,(R u59 Z1357 59),(R (R Z2460 u47 47) u64 64),Z3920⟩,⟨Z716,Z1538,Z2922,Z4002⟩,⟨Z966,(R u117 Z1898 117),Z3351,Z4081⟩⟩,⟨⟨Z309,Z1223,Z2235,Z3794⟩,⟨Z591,Z1407,Z2630,(R Z3938 u124 124)⟩,⟨Z782,(R u128 Z1648 128),(R Z3012 u124 124),Z4024⟩,⟨Z1023,Z1955,Z3464,(R Z4111 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4135 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1094 18),Z2088,Z3595⟩,⟨Z400,Z1277,(R (R Z2325 u111 111) u125 125),Z3866⟩,⟨Z621,Z1478,(R u117 Z2736 117),(R Z3964 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1781,(R Z3097 u64 64),Z4047⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4155,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1156,(R u98 Z2145 98),Z3639⟩,⟨(R u65 Z452 65),(R u82 Z1325 82),Z2364,(R Z3906 u103 103)⟩,⟨(R Z665 u79 79),Z1515,Z2805,Z3984⟩,⟨Z917,(R u98 Z1836 98),Z3317,Z4065⟩⟩,⟨⟨(R u65 Z239 65),Z1201,Z2205,Z3738⟩,⟨Z546,Z1375,(R u34 (R u18 Z2557 18) 34),Z3924⟩,⟨Z721,Z1546,(R (R Z2961 u123 123) u125 125),Z4009⟩,⟨(R u18 Z985 18),(R u34 Z1916 34),Z3424,Z4091⟩⟩,⟨⟨Z318,Z1227,Z2242,Z3816⟩,⟨Z599,Z1418,(R Z2644 u123 123),Z3943⟩,⟨Z786,(R Z1653 u95 95),(R u63 (R u59 Z3024 59) 63),Z4028⟩,⟨Z1052,(R (R Z1984 u47 47) u55 55),Z3489,(R Z4115 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4121,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1063,Z2020,Z3498⟩,⟨(R (R Z348 u79 79) u103 103),Z1235,(R (R Z2275 u112 112) u124 124),Z3829⟩,⟨Z607,Z1428,Z2653,Z3950⟩,⟨Z793,(R u34 (R Z1729 u2 2) 34),(R u63 (R u59 Z3035 59) 63),Z4034⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4141,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1113 82),Z2102,Z3614⟩,⟨Z405,Z1287,Z2331,Z3878⟩,⟨Z632,(R (R Z1496 u95 95) u125 125),(R (R u117 Z2751 117) u125 125),(R Z3970 u79 79)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1799,(R (R Z3201 u61 61) u64 64),(R Z4053 u103 103)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4164,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2157 98),Z3670⟩,⟨Z498,(R u82 Z1334 82),(R Z2377 u112 112),Z3912⟩,⟨Z694,Z1529,(R (R Z2884 u55 55) u64 64),Z3991⟩,⟨Z952,(R u98 Z1841 98),Z3325,Z4072⟩⟩,⟨⟨Z282,Z1213,(R (R Z2222 u111 111) u123 123),Z3758⟩,⟨(R Z559 u79 79),(R Z1391 u123 123),(R u98 (R u82 Z2586 82) 98),Z3930⟩,⟨(R (R Z748 u31 31) u47 47),Z1617,Z2971,(R Z4014 u124 124)⟩,⟨(R u82 Z1007 82),(R u98 Z1937 98),Z3439,(R Z4103 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4126,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1070,Z2031,Z3538⟩,⟨Z378,Z1264,(R (R Z2299 u47 47) u61 61),Z3842⟩,⟨Z614,(R Z1446 u124 124),Z2671,Z3955⟩,⟨Z814,(R u98 Z1739 98),(R u59 Z3073 59),Z4039⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4147,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1121 82),(R Z2112 u97 97),Z3618⟩,⟨(R u65 Z437 65),(R u18 Z1302 18),Z2341,Z3896⟩,⟨Z650,Z1501,(R Z2778 u53 53),(R Z3975 u79 79)⟩,⟨(R u82 Z906 82),(R u34 Z1812 34),(R u128 Z3218 128),Z4057⟩⟩,⟨⟨(R u65 Z226 65),Z1187,(R u98 Z2163 98),Z3686⟩,⟨Z513,(R u59 Z1350 59),(R (R Z2456 u47 47) u64 64),Z3917⟩,⟨Z706,Z1534,(R u128 Z2903 128),Z3996⟩,⟨Z962,(R Z1877 u53 53),Z3337,(R Z4077 u124 124)⟩⟩,⟨⟨(R Z296 u66 66),Z1217,Z2229,Z3762⟩,⟨Z575,Z1401,(R u59 Z2603 59),Z3934⟩,⟨Z779,(R (R Z1631 u31 31) u64 64),Z2997,Z4020⟩,⟨(R u82 Z1011 82),(R u98 Z1944 98),Z3460,(R Z4107 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4131 u124 124),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1087 18),(R (R Z2061 u103 103) u112 112),Z3582⟩,⟨Z391,Z1271,Z2320,Z3857⟩,⟨Z618,(R (R Z1470 u31 31) u61 61),(R Z2694 u124 124),Z3960⟩,⟨(R (R Z825 u79 79) u112 112),Z1763,(R u59 Z3080 59),Z4043⟩⟩,⟨⟨⟨Z184,Z4151,Z184,Z184⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2132 34),Z3633⟩,⟨(R u65 Z447 65),(R u82 Z1319 82),Z2361,Z3902⟩,⟨Z654,Z1507,(R u117 Z2787 117),(R Z3980 u79 79)⟩,⟨(R u82 Z912 82),(R u98 Z1827 98),(R u128 (R u127 Z3294 127) 128),Z4062⟩⟩,⟨⟨(R u65 Z233 65),Z1197,(R u59 Z2186 59),Z3730⟩,⟨Z536,(R u59 Z1361 59),(R u117 Z2525 117),Z3921⟩,⟨Z718,Z1540,Z2958,Z4004⟩,⟨(R u18 Z972 18),(R (R Z1900 u97 97) u103 103),Z3382,Z4083⟩⟩,⟨⟨Z310,Z1224,Z2236,Z3799⟩,⟨Z593,Z1411,Z2636,Z3939⟩,⟨Z783,(R u128 Z1650 128),(R Z3017 u124 124),(R Z4025 u112 112)⟩,⟨Z1025,(R (R Z1979 u47 47) u55 55),Z3465,(R (R Z4112 u103 103) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4137 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1103 82),Z2091,Z3596⟩,⟨Z401,Z1280,(R (R Z2326 u111 111) u125 125),Z3868⟩,⟨Z622,Z1479,(R u117 Z2745 117),(R Z3965 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1782,Z3177,(R Z4048 u124 124)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4156 u124 124),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1161,(R u98 Z2148 98),Z3641⟩,⟨Z455,(R u82 Z1328 82),Z2365,Z3907⟩,⟨(R Z666 u79 79),Z1516,Z2859,Z3985⟩,⟨Z941,(R u98 Z1837 98),Z3318,(R Z4067 u103 103)⟩⟩,⟨⟨Z244,Z1202,Z2211,Z3739⟩,⟨Z547,Z1381,(R u34 (R u18 Z2560 18) 34),Z3925⟩,⟨Z722,Z1548,(R Z2962 u123 123),Z4010⟩,⟨(R u82 Z997 82),(R u34 Z1918 34),Z3427,Z4095⟩⟩,⟨⟨Z320,Z1228,Z2247,Z3817⟩,⟨Z600,Z1421,(R (R Z2645 u119 119) u123 123),Z3944⟩,⟨Z787,(R u34 (R u1 Z1663 1) 34),(R u63 (R u59 Z3025 59) 63),Z4030⟩,⟨(R u117 Z1053 117),Z2011,Z3491,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4122 u124 124),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u117 Z1064 117),Z2021,Z3500⟩,⟨(R (R Z350 u79 79) u103 103),Z1242,Z2276,Z3830⟩,⟨Z611,Z1432,Z2654,Z3951⟩,⟨Z795,(R u98 Z1735 98),(R u63 (R u59 Z3036 59) 63),Z4035⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4142,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1115 82),Z2103,Z3615⟩,⟨(R u1 Z408 1),Z1288,Z2332,Z3879⟩,⟨Z633,(R (R Z1497 u95 95) u125 125),(R (R (R u117 Z2752 117) u119 119) u125 125),(R Z3971 u79 79)⟩,⟨(R u82 Z901 82),(R u34 Z1802 34),(R u128 Z3214 128),Z4054⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4165 u124 124),(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2158 98),Z3680⟩,⟨(R Z509 u66 66),Z1337,(R Z2381 u112 112),Z3914⟩,⟨Z695,Z1530,(R u128 Z2896 128),(R Z3993 u103 103)⟩,⟨Z953,Z1850,Z3327,Z4073⟩⟩,⟨⟨Z287,Z1214,Z2223,Z3759⟩,⟨(R Z560 u79 79),(R (R Z1392 u95 95) u123 123),(R u98 (R u82 Z2587 82) 98),(R Z3931 u112 112)⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1628 u31 31) u64 64),Z2972,Z4016⟩,⟨(R u82 Z1008 82),(R u98 Z1938 98),Z3445,(R Z4104 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4127,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1077 18),Z2053,Z3540⟩,⟨Z380,Z1265,(R (R Z2300 u47 47) u61 61),Z3854⟩,⟨Z615,Z1447,Z2679,Z3957⟩,⟨Z815,(R u98 Z1740 98),(R u59 Z3074 59),Z4040⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4148,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1126,(R Z2115 u97 97),Z3619⟩,⟨(R u65 Z440 65),(R u18 Z1303 18),Z2343,(R Z3897 u79 79)⟩,⟨Z651,Z1502,(R u117 Z2781 117),(R Z3977 u79 79)⟩,⟨(R u82 Z907 82),(R u34 Z1813 34),Z3220,Z4058⟩⟩,⟨⟨(R u65 Z227 65),Z1190,Z2170,Z3688⟩,⟨Z517,(R u59 Z1351 59),(R (R Z2458 u47 47) u64 64),Z3918⟩,⟨Z714,Z1535,(R Z2908 u119 119),Z3998⟩,⟨Z963,(R u117 Z1886 117),Z3339,Z4078⟩⟩,⟨⟨Z300,Z1218,Z2230,Z3763⟩,⟨Z588,Z1404,(R u59 Z2614 59),Z3936⟩,⟨Z780,(R u128 Z1645 128),Z2998,(R Z4022 u103 103)⟩,⟨(R u82 Z1012 82),(R u98 Z1948 98),Z3462,(R Z4108 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4132,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1088 18),(R (R Z2062 u103 103) u112 112),Z3589⟩,⟨Z395,Z1273,(R (R Z2323 u111 111) u125 125),Z3860⟩,⟨Z619,(R (R Z1471 u31 31) u61 61),(R Z2699 u124 124),(R Z3962 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1770,(R u59 Z3081 59),Z4044⟩⟩,⟨⟨⟨Z185,Z4152,Z185,Z185⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2135 34),Z3635⟩,⟨(R u65 Z449 65),(R u82 Z1322 82),Z2362,Z3903⟩,⟨Z663,Z1510,(R u117 Z2788 117),Z3982⟩,⟨(R u82 Z914 82),(R u98 Z1828 98),(R u128 (R u127 Z3299 127) 128),(R Z4063 u124 124)⟩⟩,⟨⟨(R u65 Z237 65),Z1198,(R u59 Z2190 59),Z3733⟩,⟨Z541,Z1369,(R Z2538 u97 97),Z3922⟩,⟨Z719,Z1542,(R (R Z2959 u123 123) u125 125),Z4005⟩,⟨(R u18 Z981 18),(R u34 Z1906 34),Z3397,(R Z4085 u112 112)⟩⟩,⟨⟨Z314,Z1225,Z2240,Z3800⟩,⟨Z594,Z1412,(R (R Z2641 u119 119) u123 123),(R Z3940 u79 79)⟩,⟨Z784,(R u128 Z1651 128),(R u63 (R u59 Z3019 59) 63),Z4026⟩,⟨(R Z1048 u53 53),(R (R Z1982 u47 47) u55 55),Z3467,(R Z4113 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z4138 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1107 82),Z2093,Z3602⟩,⟨Z402,Z1282,(R (R Z2328 u111 111) u125 125),Z3873⟩,⟨Z628,Z1490,(R (R (R u117 Z2747 117) u119 119) u125 125),(R Z3966 u79 79)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1792,(R (R Z3198 u61 61) u64 64),Z4049⟩⟩,⟨⟨⟨Z194,Z4157,Z194,Z194⟩,(R Z1176 u95 95),(R u98 Z2151 98),Z3642⟩,⟨Z459,(R u82 Z1329 82),Z2374,Z3908⟩,⟨(R Z667 u79 79),Z1525,(R (R Z2880 u55 55) u64 64),Z3986⟩,⟨Z948,(R u98 Z1838 98),Z3319,Z4068⟩⟩,⟨⟨Z275,Z1210,(R (R Z2217 u111 111) u123 123),Z3741⟩,⟨Z548,(R Z1388 u95 95),(R u34 (R u18 Z2561 18) 34),Z3926⟩,⟨Z723,Z1551,(R (R Z2964 u123 123) u125 125),Z4011⟩,⟨(R u82 Z998 82),(R u34 Z1922 34),Z3432,Z4097⟩⟩,⟨⟨Z323,Z1230,Z2253,Z3823⟩,⟨Z601,Z1423,(R (R Z2646 u119 119) u123 123),Z3945⟩,⟨Z789,(R u34 (R u1 Z1666 1) 34),(R u63 (R u59 Z3029 59) 63),Z4031⟩,⟨Z1057,Z2013,Z3493,Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4123,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u117 Z1065 117),Z2025,Z3517⟩,⟨(R (R Z351 u79 79) u103 103),Z1248,Z2285,Z3831⟩,⟨Z612,Z1437,Z2664,(R Z3952 u112 112)⟩,⟨Z796,(R u98 Z1736 98),(R u63 (R u59 Z3037 59) 63),Z4036⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4145,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1119 82),Z2106,Z3616⟩,⟨(R u1 Z417 1),(R u18 Z1290 18),Z2333,Z3881⟩,⟨Z634,(R (R Z1499 u95 95) u125 125),Z2753,(R (R Z3972 u79 79) u112 112)⟩,⟨(R u82 Z902 82),(R u34 Z1803 34),(R u128 Z3216 128),Z4055⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4166,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1182,(R u98 Z2160 98),Z3682⟩,⟨(R Z510 u66 66),Z1341,Z2446,Z3915⟩,⟨Z701,Z1532,Z2897,(R Z3994 u103 103)⟩,⟨Z960,Z1852,Z3328,Z4075⟩⟩,⟨⟨Z288,Z1215,Z2224,Z3760⟩,⟨(R Z564 u79 79),(R (R Z1393 u95 95) u123 123),Z2594,Z3932⟩,⟨Z777,(R (R Z1629 u31 31) u64 64),Z2978,Z4017⟩,⟨(R u82 Z1009 82),(R u98 Z1942 98),Z3452,(R (R Z4105 u103 103) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4129,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1081 18),Z2056,Z3542⟩,⟨Z385,Z1267,(R (R Z2302 u47 47) u61 61),Z3855⟩,⟨Z616,Z1455,Z2680,Z3958⟩,⟨Z817,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u59 Z3075 59),(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4149 u124 124),(R Z164 u2 2),(R Z164 u2 2)⟩,Z1129,Z2117,Z3620⟩,⟨(R u65 Z443 65),(R u18 Z1305 18),Z2345,Z3900⟩,⟨Z652,Z1503,(R u117 Z2782 117),(R Z3978 u79 79)⟩,⟨(R u82 Z909 82),(R u34 Z1814 34),Z3222,Z4059⟩⟩,⟨⟨(R u65 Z231 65),Z1191,(R u59 Z2173 59),Z3706⟩,⟨Z519,(R u59 Z1356 59),(R (R Z2459 u47 47) u64 64),(R Z3919 u79 79)⟩,⟨Z715,Z1536,Z2912,(R Z4000 u112 112)⟩,⟨Z964,(R u117 Z1888 117),Z3341,(R Z4079 u103 103)⟩⟩,⟨⟨Z308,Z1222,Z2233,Z3764⟩,⟨Z590,Z1406,Z2623,Z3937⟩,⟨Z781,(R u128 Z1647 128),Z3001,Z4023⟩,⟨Z1021,(R u98 Z1950 98),Z3463,(R Z4110 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4134 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1089 18),Z2064,Z3591⟩,⟨Z399,Z1274,(R Z2324 u111 111),Z3861⟩,⟨Z620,(R (R Z1473 u31 31) u61 61),(R u117 Z2733 117),(R Z3963 u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1780,Z3091,Z4046⟩⟩,⟨⟨⟨Z187,Z4154,Z187,Z187⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2137 34),Z3637⟩,⟨(R u65 Z450 65),(R u82 Z1323 82),Z2363,Z3904⟩,⟨Z664,Z1513,(R u117 Z2789 117),Z3983⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1829 98),(R u128 (R (R Z3316 u112 112) u124 124) 128),Z4064⟩⟩,⟨⟨(R u65 Z238 65),Z1200,Z2200,Z3735⟩,⟨Z542,Z1370,Z2541,Z3923⟩,⟨Z720,Z1545,(R (R Z2960 u123 123) u125 125),Z4006⟩,⟨(R u18 Z982 18),(R u34 Z1910 34),Z3422,Z4088⟩⟩,⟨⟨Z315,Z1226,Z2241,Z3813⟩,⟨Z595,Z1413,(R (R Z2642 u119 119) u123 123),Z3942⟩,⟨Z785,(R u128 Z1652 128),(R u63 (R u59 Z3023 59) 63),Z4027⟩,⟨Z1051,(R (R Z1983 u47 47) u55 55),Z3488,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z4139 u112 112) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1108 82),Z2094,Z3604⟩,⟨Z403,Z1285,Z2329,Z3874⟩,⟨Z630,(R Z1494 u95 95),(R (R (R u117 Z2748 117) u119 119) u125 125),(R Z3967 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1794 u97 97) u103 103),(R (R Z3199 u61 61) u64 64),Z4050⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4162,(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2152 98),Z3644⟩,⟨Z486,(R u82 Z1331 82),Z2375,(R Z3909 u112 112)⟩,⟨(R Z668 u79 79),Z1527,(R (R Z2881 u55 55) u64 64),Z3987⟩,⟨Z950,(R u98 Z1839 98),Z3321,Z4069⟩⟩,⟨⟨Z276,Z1211,(R (R Z2219 u111 111) u123 123),Z3745⟩,⟨Z554,(R (R Z1389 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),(R Z3928 u103 103)⟩,⟨Z735,Z1552,Z2965,Z4012⟩,⟨(R u82 Z999 82),(R u98 Z1932 98),Z3434,(R Z4099 u124 124)⟩⟩,⟨⟨Z329,Z1231,Z2258,Z3826⟩,⟨Z605,Z1425,Z2647,Z3946⟩,⟨Z790,(R u34 (R u1 Z1668 1) 34),(R u63 (R u59 Z3030 59) 63),(R Z4032 u124 124)⟩,⟨(R u117 Z1058 117),Z2016,Z3495,Z4118⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
