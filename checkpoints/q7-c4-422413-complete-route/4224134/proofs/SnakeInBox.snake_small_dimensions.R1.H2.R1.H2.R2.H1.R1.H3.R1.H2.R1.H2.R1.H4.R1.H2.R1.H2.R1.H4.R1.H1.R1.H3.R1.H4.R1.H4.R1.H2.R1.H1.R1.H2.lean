import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s224951 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 136904298930329) (lf 1884262) (lf 17314168838)) (node (lf 1342104577746755594) (lf 13282196222757367775272) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 855787295844221082) (lf 2007157) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15906611405) (lf 3482023) (lf 15906611405) (lf 15906611405))) (node (node (lf 14429659287) (lf 68725718605853) (lf 14429659287) (lf 14429659287)) (node (lf 12953460905) (lf 1630361895557480490) (lf 12953460905) (lf 12953460905)) (node (lf 139100905906333) (lf 942167) (lf 139100905906333) (lf 139100905906333)) (node (lf 16174948557) (lf 3350935) (lf 16174948557) (lf 16174948557))) (node (node (lf 19193397274) (lf 1843423) (lf 19193397274) (lf 19193397274)) (node (lf 12685090997) (lf 139104396091565) (lf 12685090997) (lf 12685090997)) (node (lf 9445602263833815416992) (lf 1121530463204868280) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 14832836821) (lf 3473761) (lf 14832836821) (lf 14832836821))) (node (node (lf 160532187676712) (lf 9445746397715736690848) (lf 160532187676712) (lf 160532187676712)) (node (lf 66524816023577) (lf 132507057856721) (lf 66524816023577) (lf 66524816023577)) (node (lf 15638143177) (lf 1958079) (lf 15638143177) (lf 15638143177)) (node (lf 53332287348809) (lf 3342709) (lf 53332287348809) (lf 53332287348809)))) (node (node (node (lf 1450145) (lf 50033349713947) (lf 2031736) (lf 1450145)) (node (lf 4094042157) (lf 136904835915977) (lf 4094042157) (lf 4094042157)) (node (lf 68723839311931) (lf 136905641320629) (lf 68723839311931) (lf 68723839311931)) (node (lf 62128917192781) (lf 3359007) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 7969822190145161576584) (lf 139103053766869) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1378164161762459699) (lf 1071986469458690218) (lf 1378164161762459699) (lf 1378164161762459699)) (node (lf 1441187618913452064) (lf 712759) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 133605092925651) (lf 3522881) (lf 133605092925651) (lf 133605092925651))) (node (node (lf 6509830173) (lf 53332287299617) (lf 6509830173) (lf 6509830173)) (node (lf 105015777091751) (lf 1135037413930401964) (lf 105015777091751) (lf 105015777091751)) (node (lf 1745097) (lf 1711436585662906428) (lf 1745097) (lf 1745097)) (node (lf 5973401623) (lf 3162467) (lf 5973401623) (lf 5973401623))) (node (node (lf 12215189671) (lf 15705358563) (lf 12215189671) (lf 12215189671)) (node (lf 136901614297257) (lf 9445818464106941382832) (lf 136901614297257) (lf 136901614297257)) (node (lf 1486246156249423882) (lf 17249050865) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 66526963769369) (lf 3416479) (lf 66526963769369) (lf 66526963769369)))) (node (node (node (lf 1466523) (lf 121510733439179) (lf 1466523) (lf 1466523)) (node (lf 15906250925) (lf 136904835670185) (lf 15906250925) (lf 15906250925)) (node (lf 68723839311901) (lf 139104664330421) (lf 68723839311901) (lf 68723839311901)) (node (lf 1712333) (lf 3178789) (lf 1712333) (lf 1712333))) (node (node (lf 6107127819) (lf 139103322218701) (lf 6107127819) (lf 6107127819)) (node (lf 133603213631667) (lf 68727060930667) (lf 133603213631667) (lf 133603213631667)) (node (lf 106115691389105) (lf 141303956283577) (lf 106115691389105) (lf 106115691389105)) (node (lf 14698602707) (lf 3162443) (lf 14698602707) (lf 14698602707))) (node (node (lf 35736342732825) (lf 1585320401054597152) (lf 35736342732825) (lf 35736342732825)) (node (lf 855785096552530070) (lf 1974511) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 15503794375) (lf 1153060609204125884) (lf 15503794375) (lf 15503794375)) (node (lf 119311441748119) (lf 3391851) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 7046897705) (lf 128108608643271) (lf 7046897705) (lf 7046897705)) (node (lf 136901614280857) (lf 134706483716307) (lf 136901614280857) (lf 136901614280857)) (node (lf 128657491853515) (lf 17249018081) (lf 128657491853515) (lf 128657491853515)) (node (lf 123709622509769) (lf 1245208) (lf 123709622509769) (lf 123709622509769)))) (node (node (node (lf 1237015) (lf 999919527894007962) (lf 1237015) (lf 1237015)) (node (lf 62126769446957) (lf 1925227) (lf 62126769446957) (lf 62126769446957)) (node (lf 139101174472885) (lf 991335) (lf 139101174472885) (lf 139101174472885)) (node (lf 1843409) (lf 3162419) (lf 1843409) (lf 1843409))) (node (node (lf 8117414157133615939732) (lf 9298154428528259072156) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7852236853) (lf 139104127639757) (lf 7852236853) (lf 7852236853)) (node (lf 9445602264933595545776) (lf 141303956185305) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7852466261) (lf 3473755) (lf 7852466261) (lf 7852466261))) (node (node (lf 15100813469) (lf 9445746397716005191888) (lf 15100813469) (lf 15100813469)) (node (lf 1515577) (lf 1657386792527921232) (lf 1515577) (lf 1515577)) (node (lf 14564270279) (lf 2105583) (lf 14564270279) (lf 14564270279)) (node (lf 999917878962077846) (lf 3457393) (lf 999917878962077846) (lf 999917878962077846))) (node (node (lf 12416589993) (lf 1071984270166769830) (lf 12416589993) (lf 12416589993)) (node (lf 7084382990303170461848) (lf 134156727894194) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 15906480331) (lf 17248821441) (lf 15906480331) (lf 15906480331)) (node (lf 119311441666201) (lf 1572928) (lf 119311441666201) (lf 119311441666201))))) (node (node (node (node (lf 11342651529) (lf 136903761928345) (lf 1917034) (lf 11342651529)) (node (lf 129205167038635) (lf 136905372803303) (lf 129205167038635) (lf 129205167038635)) (node (lf 855787295844155546) (lf 13724918087124272185396) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15906480269) (lf 3514795) (lf 15906480269) (lf 15906480269))) (node (node (lf 118209782161559) (lf 68725987057693) (lf 118209782161559) (lf 118209782161559)) (node (lf 16174686377) (lf 131407546245347) (lf 16174686377) (lf 16174686377)) (node (lf 12953575611) (lf 942135) (lf 12953575611) (lf 12953575611)) (node (lf 16174948553) (lf 3375425) (lf 16174948553) (lf 16174948553))) (node (node (lf 19193397270) (lf 14967070935) (lf 19193397270) (lf 19193397270)) (node (lf 16443187381) (lf 132507057627309) (lf 16443187381) (lf 16443187381)) (node (lf 696393) (lf 1153058409375531192) (lf 696393) (lf 696393)) (node (lf 16443449557) (lf 3490145) (lf 16443449557) (lf 16443449557))) (node (node (lf 1417385) (lf 1859683) (lf 1417385) (lf 1417385)) (node (lf 136901614297269) (lf 9445818464107210014928) (lf 136901614297269) (lf 136901614297269)) (node (lf 1663051) (lf 1827007) (lf 1663051) (lf 1663051)) (node (lf 66526963769431) (lf 3187075) (lf 66526963769431) (lf 66526963769431)))) (node (node (node (lf 1269911) (lf 1558296054712647754) (lf 2064508) (lf 1269911)) (node (lf 12684992683) (lf 136904835915945) (lf 12684992683) (lf 12684992683)) (node (lf 68723570860061) (lf 139104664576213) (lf 68723570860061) (lf 68723570860061)) (node (lf 62128917192777) (lf 3408159) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 1269787) (lf 139103053766861) (lf 1269787) (lf 1269787)) (node (lf 133602945179827) (lf 1071986469458493610) (lf 133602945179827) (lf 133602945179827)) (node (lf 1441187618913386528) (lf 2039929) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 133605361361107) (lf 3178821) (lf 133605361361107) (lf 133605361361107))) (node (node (lf 4362346521) (lf 1585320401323098192) (lf 4362346521) (lf 4362346521)) (node (lf 105015777091735) (lf 1135039063399170220) (lf 105015777091735) (lf 105015777091735)) (node (lf 1745101) (lf 1711436585126035516) (lf 1745101) (lf 1745101)) (node (lf 5839151127) (lf 3309923) (lf 5839151127) (lf 5839151127))) (node (node (lf 15436415143) (lf 16242262243) (lf 15436415143) (lf 15436415143)) (node (lf 136901614297241) (lf 9445818463007429755056) (lf 136901614297241) (lf 136901614297241)) (node (lf 14698520779) (lf 17249050849) (lf 14698520779) (lf 14698520779)) (node (lf 123709622509781) (lf 3473789) (lf 123709622509781) (lf 123709622509781)))) (node (node (node (lf 1728667) (lf 999920078253867210) (lf 1728667) (lf 1728667)) (node (lf 15906349229) (lf 1080992019110232232) (lf 15906349229) (lf 15906349229)) (node (lf 106115557187741) (lf 1117027414004367540) (lf 106115557187741) (lf 106115557187741)) (node (lf 15101206729) (lf 3309861) (lf 15101206729) (lf 15101206729))) (node (node (lf 6107389979) (lf 123709890863261) (lf 6107389979) (lf 6107389979)) (node (lf 16308953267) (lf 139104396091627) (lf 16308953267) (lf 16308953267)) (node (lf 106115691323553) (lf 136905641238745) (lf 106115691323553) (lf 106115691323553)) (node (lf 16309215443) (lf 3342667) (lf 16309215443) (lf 16309215443))) (node (node (lf 53330676293661) (lf 141302345474265) (lf 53330676293661) (lf 53330676293661)) (node (lf 828762948696850582) (lf 16040943847) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 127008023060679) (lf 1153060608667254972) (lf 127008023060679) (lf 127008023060679)) (node (lf 122609976631447) (lf 3457387) (lf 122609976631447) (lf 122609976631447))) (node (node (lf 11879653543) (lf 127008828350631) (lf 11879653543) (lf 11879653543)) (node (lf 106115288604825) (lf 134706483585203) (lf 106115288604825) (lf 106115288604825)) (node (lf 5436448843) (lf 17249018049) (lf 5436448843) (lf 5436448843)) (node (lf 136904298930391) (lf 1277980) (lf 136904298930391) (lf 136904298930391)))) (node (node (node (lf 5838675991) (lf 1810525) (lf 5838675991) (lf 5838675991)) (node (lf 62126769446953) (lf 1630362445917470794) (lf 62126769446953) (lf 62126769446953)) (node (lf 139101174472877) (lf 991319) (lf 139101174472877) (lf 139101174472877)) (node (lf 1974481) (lf 3359035) (lf 1974481) (lf 1974481))) (node (node (lf 8117414157133615939724) (lf 9298167940976408625308) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12416622771) (lf 139104127639725) (lf 12416622771) (lf 12416622771)) (node (lf 9445602264933595545760) (lf 1153058410180968664) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 14564368595) (lf 3318163) (lf 14564368595) (lf 14564368595))) (node (node (lf 15100813465) (lf 8302034753247350751392) (lf 15100813465) (lf 15100813465)) (node (lf 35737953558553) (lf 1657386792527921200) (lf 35737953558553) (lf 35737953558553)) (node (lf 15638012103) (lf 2105567) (lf 15638012103) (lf 15638012103)) (node (lf 999917328870719638) (lf 3482023) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 15637815465) (lf 1071983720075411622) (lf 15637815465) (lf 15637815465)) (node (lf 33539064422427) (lf 134156727763122) (lf 33539064422427) (lf 33539064422427)) (node (lf 13758980237) (lf 9482761497348356702400) (lf 13758980237) (lf 13758980237)) (node (lf 136903762043033) (lf 1753174) (lf 136903762043033) (lf 136903762043033))))) (node (node (node (node (lf 5033517067) (lf 9150562459341049888920) (lf 1966192) (lf 5033517067)) (node (lf 12483657899) (lf 132506789404873) (lf 12483657899) (lf 12483657899)) (node (lf 855786745484361882) (lf 139104933028083) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1071978771065159878) (lf 3547567) (lf 1071978771065159878) (lf 1071978771065159878))) (node (node (lf 14429905047) (lf 123709890977997) (lf 14429905047) (lf 14429905047)) (node (lf 16174817457) (lf 130307900334283) (lf 16174817457) (lf 16174817457)) (node (lf 12953575607) (lf 843863) (lf 12953575607) (lf 12953575607)) (node (lf 1728595) (lf 3408193) (lf 1728595) (lf 1728595))) (node (node (lf 1318945) (lf 1827035) (lf 1318945) (lf 1318945)) (node (lf 105015777091763) (lf 139104127393965) (lf 105015777091763) (lf 105015777091763)) (node (lf 178126521466952) (lf 2072701) (lf 178126521466952) (lf 178126521466952)) (node (lf 16443482325) (lf 3514795) (lf 16443482325) (lf 16443482325))) (node (node (lf 12081004712) (lf 194621209362531) (lf 12081004712) (lf 12081004712)) (node (lf 106115288719513) (lf 9445818464107210014896) (lf 106115288719513) (lf 106115288719513)) (node (lf 58829979607051) (lf 140753462083774) (lf 58829979607051) (lf 58829979607051)) (node (lf 53332287348761) (lf 3375485) (lf 53332287348761) (lf 53332287348761)))) (node (node (node (lf 1466519) (lf 1558296054712647706) (lf 1466519) (lf 1466519)) (node (lf 15906218155) (lf 136905372803273) (lf 15906218155) (lf 15906218155)) (node (lf 68723839311925) (lf 139104664576181) (lf 68723839311925) (lf 68723839311925)) (node (lf 15101206733) (lf 3490079) (lf 15101206733) (lf 15101206733))) (node (node (lf 6107144219) (lf 139103053766813) (lf 6107144219) (lf 6107144219)) (node (lf 133603213615283) (lf 1071985919098699946) (lf 133603213615283) (lf 133603213615283)) (node (lf 1441187618644951072) (lf 8121131113) (lf 1441187618644951072) (lf 1441187618644951072)) (node (lf 16309199059) (lf 3293509) (lf 16309199059) (lf 16309199059))) (node (node (lf 6509830169) (lf 1585320401323098144) (lf 6509830169) (lf 6509830169)) (node (lf 105015642841239) (lf 16175194347) (lf 105015642841239) (lf 105015642841239)) (node (lf 14228750536) (lf 1153060609204256988) (lf 14228750536) (lf 14228750536)) (node (lf 122610110882003) (lf 3342697) (lf 122610110882003) (lf 122610110882003))) (node (node (lf 3825606697) (lf 1892455) (lf 3825606697) (lf 3825606697)) (node (lf 106115288703129) (lf 1990771) (lf 106115288703129) (lf 106115288703129)) (node (lf 15772262603) (lf 17249050817) (lf 15772262603) (lf 15772262603)) (node (lf 136903762043093) (lf 3539325) (lf 136903762043093) (lf 136903762043093)))) (node (node (node (lf 1728691) (lf 999920078253867162) (lf 1728691) (lf 1728691)) (node (lf 15906218125) (lf 1117020816129196200) (lf 15906218125) (lf 15906218125)) (node (lf 139100906021021) (lf 1135043461982617780) (lf 139100906021021) (lf 139100906021021)) (node (lf 16174948553) (lf 3326245) (lf 16174948553) (lf 16174948553))) (node (node (lf 14698127515) (lf 139103053717661) (lf 14698127515) (lf 14698127515)) (node (lf 16308986035) (lf 132507057873101) (lf 16308986035) (lf 16308986035)) (node (lf 106115557171361) (lf 136905641238713) (lf 106115557171361) (lf 106115557171361)) (node (lf 16309248211) (lf 3359067) (lf 16309248211) (lf 16309248211))) (node (node (lf 53330676293657) (lf 141302345441489) (lf 53330676293657) (lf 53330676293657)) (node (lf 855785096552431766) (lf 1958123) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 15503909063) (lf 1139544861982818492) (lf 15503909063) (lf 15503909063)) (node (lf 999917878962176198) (lf 3539307) (lf 999917878962176198) (lf 999917878962176198))) (node (node (lf 12416524455) (lf 1071984270166999238) (lf 12416524455) (lf 12416524455)) (node (lf 136902151184553) (lf 133605898215603) (lf 136902151184553) (lf 136902151184553)) (node (lf 7315497035) (lf 17248952545) (lf 7315497035) (lf 7315497035)) (node (lf 123709622509721) (lf 1490998) (lf 123709622509721) (lf 123709622509721)))) (node (node (node (lf 5838659591) (lf 68725987057755) (lf 5838659591) (lf 5838659591)) (node (lf 12953460909) (lf 1630362445917470762) (lf 12953460909) (lf 12953460909)) (node (lf 139101174472861) (lf 991287) (lf 139101174472861) (lf 139101174472861)) (node (lf 132506252353741) (lf 3391803) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 8117414157133615890572) (lf 15101321435) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685058227) (lf 130307900154029) (lf 12685058227) (lf 12685058227)) (node (lf 9445602264933595480224) (lf 1153058410180968632) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 14832804051) (lf 3375457) (lf 14832804051) (lf 14832804051))) (node (node (lf 123708011454617) (lf 9445746397716005191840) (lf 123708011454617) (lf 123708011454617)) (node (lf 66524816023607) (lf 1657386792527724592) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564335817) (lf 2105535) (lf 14564335817) (lf 14564335817)) (node (lf 1777753) (lf 3506545) (lf 1777753) (lf 1777753))) (node (node (lf 15637881001) (lf 1908841) (lf 15637881001) (lf 15637881001)) (node (lf 1414163272303001626) (lf 1099011914909499570) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 14832771277) (lf 3326211) (lf 14832771277) (lf 14832771277)) (node (lf 136904298930389) (lf 1785946) (lf 136904298930389) (lf 136904298930389))))) (node (node (node (node (lf 1155209) (lf 9150593986187708924056) (lf 1982578) (lf 1155209)) (node (lf 15704883371) (lf 132506789404841) (lf 15704883371) (lf 15704883371)) (node (lf 1548349) (lf 136905641320661) (lf 1548349) (lf 1548349)) (node (lf 1712209) (lf 3383707) (lf 1712209) (lf 1712209))) (node (node (lf 7969714099905612644488) (lf 139103322218715) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1466419) (lf 1071986469458690250) (lf 1466419) (lf 1466419)) (node (lf 12819325111) (lf 843831) (lf 12819325111) (lf 12819325111)) (node (lf 120410953392339) (lf 3506497) (lf 120410953392339) (lf 120410953392339))) (node (node (lf 4362346525) (lf 1827031) (lf 4362346525) (lf 4362346525)) (node (lf 101717107957911) (lf 1080994218401956012) (lf 101717107957911) (lf 101717107957911)) (node (lf 1679561) (lf 1711436585663037532) (lf 1679561) (lf 1679561)) (node (lf 1761367) (lf 3539297) (lf 1761367) (lf 1761367))) (node (node (lf 127005875314855) (lf 133606435250403) (lf 127005875314855) (lf 127005875314855)) (node (lf 136902151184567) (lf 9445818464107209818288) (lf 136902151184567) (lf 136902151184567)) (node (lf 1486237360156401674) (lf 17249050873) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 66526963769429) (lf 3391869) (lf 66526963769429) (lf 66526963769429)))) (node (node (node (lf 1728663) (lf 1558296054712582170) (lf 1728663) (lf 1728663)) (node (lf 12685025453) (lf 132506789159081) (lf 12685025453) (lf 12685025453)) (node (lf 68723839311917) (lf 139104933028021) (lf 68723839311917) (lf 68723839311917)) (node (lf 16174948557) (lf 3522847) (lf 16174948557) (lf 16174948557))) (node (node (lf 50031738724379) (lf 139103322218709) (lf 50031738724379) (lf 50031738724379)) (node (lf 16308936883) (lf 1941613) (lf 16308936883) (lf 16308936883)) (node (lf 106115691421873) (lf 141303956283609) (lf 106115691421873) (lf 106115691421873)) (node (lf 133605361377491) (lf 3342661) (lf 133605361377491) (lf 133605361377491))) (node (node (lf 6510092321) (lf 1585320401323032608) (lf 6510092321) (lf 6510092321)) (node (lf 855785096552530086) (lf 16175194343) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14430052551) (lf 1153060609204256956) (lf 14430052551) (lf 14430052551)) (node (lf 119311441748167) (lf 3359083) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 7046832169) (lf 131407277777123) (lf 7046832169) (lf 7046832169)) (node (lf 136902151184565) (lf 7718330451) (lf 136902151184565) (lf 136902151184565)) (node (lf 15772377291) (lf 17249018097) (lf 15772377291) (lf 15772377291)) (node (lf 119311441764505) (lf 3383707) (lf 119311441764505) (lf 119311441764505)))) (node (node (node (lf 10537345173) (lf 999920078253801626) (lf 10537345173) (lf 10537345173)) (node (lf 1450033) (lf 1117024664621220008) (lf 1450033) (lf 1450033)) (node (lf 106115557138589) (lf 991347) (lf 106115557138589) (lf 106115557138589)) (node (lf 1712329) (lf 3162411) (lf 1712329) (lf 1712329))) (node (node (lf 120409073885339) (lf 139103053652125) (lf 120409073885339) (lf 120409073885339)) (node (lf 3825639475) (lf 132507057873069) (lf 3825639475) (lf 3825639475)) (node (lf 106115288670369) (lf 136905641107641) (lf 106115288670369) (lf 106115288670369)) (node (lf 7852433491) (lf 3391835) (lf 7852433491) (lf 7852433491))) (node (node (lf 106113677893785) (lf 141302345441441) (lf 106113677893785) (lf 106113677893785)) (node (lf 855784546461073558) (lf 1958119) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 126458200129735) (lf 9445872510601273245884) (lf 126458200129735) (lf 126458200129735)) (node (lf 999917878962176150) (lf 3375473) (lf 999917878962176150) (lf 999917878962176150))) (node (node (lf 15637749927) (lf 1071984270166999206) (lf 15637749927) (lf 15637749927)) (node (lf 136902151184537) (lf 134156727894226) (lf 136902151184537) (lf 136902151184537)) (node (lf 14832738507) (lf 17248952513) (lf 14832738507) (lf 14832738507)) (node (lf 136903762043081) (lf 1523770) (lf 136903762043081) (lf 136903762043081)))) (node (node (node (lf 12282175639) (lf 53332555816989) (lf 12282175639) (lf 12282175639)) (node (lf 16174686381) (lf 1630362445917274154) (lf 16174686381) (lf 16174686381)) (node (lf 139100905971869) (lf 942183) (lf 139100905971869) (lf 139100905971869)) (node (lf 15101206733) (lf 3522875) (lf 15101206733) (lf 15101206733))) (node (node (lf 157232310468630) (lf 15101321431) (lf 157232310468630) (lf 157232310468630)) (node (lf 16443154611) (lf 139104396091597) (lf 16443154611) (lf 16443154611)) (node (lf 9445602264933327044768) (lf 1153058410180837560) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16443416787) (lf 3408225) (lf 16443416787) (lf 16443416787))) (node (node (lf 15101075617) (lf 9445746397716005126304) (lf 15101075617) (lf 15101075617)) (node (lf 35737953542169) (lf 132507192074417) (lf 35737953542169) (lf 35737953542169)) (node (lf 15638077641) (lf 1958111) (lf 15638077641) (lf 15638077641)) (node (lf 53332287348821) (lf 3309941) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 1400875) (lf 66528037642281) (lf 1400875) (lf 1400875)) (node (lf 855787295844221098) (lf 133605831098546) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15906513101) (lf 3350935) (lf 15906513101) (lf 15906513101)) (node (lf 136904298930377) (lf 1835104) (lf 136904298930377) (lf 136904298930377))))))
set_option maxRecDepth 65536 in
private def p224951 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10361ad81af03a9 0x752207c15d0299 0xe22208c14f0366 0x10561d1841387de) (w 0x4aa20bc02103ad 0xe141d44415882a 0xe9a20cc12d0753 0xe0e1c6812d0706)) (q (w 0x76a1c6c26704e9 0x840ed441b8366 0x107e0fc814c883b 0xe6e1de83ef0735) (w 0xa5a210c16f0425 0x65c0a6429780ee 0x7c05980d0832f 0xe3e1c2838e803f))) (q (q (w 0x102081c07f0205 0xc6c1fd44238066 0x33a212c4090637 0xd64033827900fa) (w 0xf8c1cc442786ba 0x2a603080a90722 0x1921ccc2b305c5 0xe1c1f2442981da)) (q (w 0xe9c1e283c28857 0xe262158388874f 0x10ae1f383e90749 0xef4216c3ef0769) (w 0xe761f4839c885f 0xeba218c42d07c9 0xebe1ca814506fe 0x532219c1550309)))) (q (q (q (w 0x4f2117c231045e 0x10d608d83530122 0x85a079c0f30851 0x107a214c22b02d6) (w 0x6340a641ef83de 0x10de115814c883f 0x19221cc3e907cd 0xeac0a2443b80ee)) (q (w 0x1841bf83948757 0xe561d3812a86ff 0x5321d3c3e9076d 0x63412f818502ee) (w 0xfcc088840a876f 0xe0e1c18042887b 0xba2161c2c305c5 0xd841ae807300ee))) (q (q (w 0x5740b082e880e7 0xe061c083d8887f 0x78e1fd81e30811 0xf6604580930555) (w 0x4a21e7c3ef079d 0x25c17343ef8856 0xfd406e83f88883 0x110e0ca814c81bb)) (q (w 0xd321c2c385073d 0x214156439f8566 0x8a61148436888b 0x852189c1c30625) (w 0x8b61168437806a 0xf421e9c3db07a5 0xf8c1d843d187d2 0xf6e16b84328763))))) (q (q (q (q (w 0xa520c9c193083d 0x1ee17182e700f6 0xa560f581f10299 0x84a20fc1ff0299) (w 0x4c10b44338026 0x111e00781d4842f 0xa4a07cc07901f1 0xa4e19d833f00fa)) (q (w 0xd2a224c06904ed 0x35a1c3c38707ca 0x5f412e444b8162 0x70c1a6425d84c2) (w 0xfd406d83f0889b 0xe561ca824c81b7 0x1921e2c3c507b9 0x35c060808300ea))) (q (q (w 0x2c4080810501a2 0xf760e282f681af 0xa4614881f70675 0x1f619d807d067d) (w 0xd8c0ed815903ad 0x24c15282c6889f 0xd441a682f702f2 0x114e05882fe88a3)) (q (w 0x17e02f819f04bd 0x19222ac26705ed 0x1f41a680c10126 0x4440944093867e) (w 0x11660c082c888af 0xe1e10583870769 0xfa1dac2b10535 0x15c09d445b8066)))) (q (q (q (w 0x107e0fe841e80af 0xd0c184813701f1 0x116207cc2df0676 0x4de17482e30122) (w 0xb7e19d827105f9 0x76a17ec12706c9 0x83a22cc24702aa 0x10bc126445d843a)) (q (w 0xe841d9442f841a 0x6000816906fa 0xf0a1bec0b107ed 0x26c16d43a1878a) (w 0xb6c038812c8767 0xf5c1d183f90136 0x1840dc83ae80e3 0x6241de8071049a))) (q (q (w 0xf9420583470316 0x18413f83b280e3 0x5141d683bb0726 0x1c41b3840903ce) (w 0x62c0c483d707f2 0xd2a038c3bd049a 0x102c1278071021a 0x1c61f283bd07f2)) (q (w 0x192086c1af07f9 0x1f414980bb056e 0x7b417d835b067e 0x6e61838455060e) (w 0xfea0f3c04d07e1 0x6e60dc827f8652 0x6e60dc831d0811 0xab405a808d0109)))))) (q (q (q (q (q (w 0x100216dc35f05fe 0xebe20483938632 0xfd405982fb060e 0x6e616d82670372) (w 0xcc1a3843108b9 0x9041fe83ff043a 0x2d420583f7048a 0xbdc17f83010616)) (q (w 0xabc0dc8163054a 0x45608a83f28373 0xa9610e821f0816 0x70c16dc02503ad) (w 0xf0e01183f08767 0x6e41d980b305f5 0x3600681d68767 0x10041e2c32707e9))) (q (q (w 0x10ae215834a87af 0xfdc08480550252 0xece1d983d688ab 0xcea22ec3250801) (w 0xfea170c36f05c2 0x4241fb445f88ba 0xecc22f446187f2 0x118e00882fa8767)) (q (w 0xfca232c3190811 0x13c1fc44678216 0x1186092846088d3 0x92a235c10b01f9) (w 0xfda236c2d90742 0x5540ea446f81fe 0xbdc0e181b908e3 0xc1c21283b304ce)))) (q (q (q (w 0x6e61d9826705ee 0x100417f80b30789 0x55e0ab81848767 0xfe21ebc0b307ad) (w 0x11d60278473824a 0x11de126802501a2 0xc6423b83370811 0x55c01281d703ba)) (q (w 0xefc1e282fb0802 0xc041a383e707d2 0xecc15183d705f6 0x10040bf8179055e) (w 0x53415c840b043a 0xc941fd42a38372 0xa8c20082470767 0x2d605a80848547))) (q (q (w 0xf5e1b881f304b1 0x100416a815708ca 0xfa603580ce87cf 0x5fc0c0817907cd) (w 0xa8c1ff81b9029a 0xa8e15183ff0482 0xa8c1fe82450425 0x6e40a6818102f2)) (q (w 0xbfc05a82ac8547 0xaf4151826705a6 0x2d60dc814d02f2 0x11ba0dcc1b302ad) (w 0xfc2151c1070212 0x5fc0dc43e781d6 0x6b40a641b985aa 0x11e616a815688df))))) (q (q (q (q (w 0x5340c0817f04b1 0x11ee1b881a903e6 0x6e223ec05b07e1 0x2d20dcc0b502f2) (w 0x1920dcc1b908de 0xbcc18480d101d2 0x7340a68293057a 0x10241fa81a903a6)) (q (w 0xc9418c832707f6 0xd8c1ad8401016a 0x4f41fc41b98372 0xd8c1ad8045009e) (w 0x74e0d483b2839b 0x2d40dc82b5029a 0x6cc05a41b98802 0xcc027842e88ff))) (q (q (w 0xbf409283f707f2 0x3c068448186ca 0xcc61ae82f30662 0xe1c04681630559) (w 0x5600a82f8870f 0x69410e84810662 0x120e1fd832907ea 0xbe40dd80c5067d)) (q (w 0xd9c182814d06ca 0xff4241840b0572 0xfec19483f5036a 0xb4c13380b508fe) (w 0x1d41a144838372 0xfea03ac28b04ee 0x192242c0b50366 0x6fc184814d057a)))) (q (q (q (w 0xb4c1338075067e 0x1940848386890f 0x2c4055828b07ee 0xcc41fc82f90682) (w 0xfc4075848706e6 0x121419481e507ea 0x2d40d282af043a 0x7740dc82d304ce)) (q (w 0xe1e0da80b48663 0x121c17c80bb00c9 0xaec1b3830500ea 0x120c0ee83310816) (w 0x6e41698267016a 0x111205dc38707fa 0xcc60a68179057a 0x6fc24380c505f1))) (q (q (w 0xfd417e83310376 0x11ec1b283fb0652 0x2d405d83ff06e2 0x2ee0dc82d304ce) (w 0xcc4007801301ad 0xfc206bc2d304ce 0x3ac05883f908aa 0x121c17c80d901ce)) (q (w 0xfd406b81bb037e 0x87412383fb0652 0x6e413380b5055e 0x9da06bc36306b6) (w 0xbe20dfc28b00ce 0x6fc03283090156 0x53419482bd07ea 0x2d40d781ab07f6))))))) (q (q (q (q (q (q (w 0x2ae0dc82d304ce 0x6ec0de809306a1 0x24e15c8305029a 0xca40f283e707e9) (w 0x90406b83fe8373 0x2ac1fe80930816 0x24e05a80bb06b6 0x2ae13a829704f5)) (q (w 0x24e049847f0849 0x2d6141836f0675 0x2ee1b383050699 0x34c042806300d5) (w 0x75c197833705fa 0xf14059802505f6 0x18e0b682ab0802 0xf12069c02103cd))) (q (q (w 0x24c03140d7804a 0x6fe093844a80c7 0x91c0a682d500c5 0x64c0b6815680c7) (w 0x117a14bc14d05aa 0x6440c2406380c6 0x76c01182068557 0xeb40a242b983aa)) (q (w 0x18e03183ae828b 0xc5215ec26305ed 0xc5617b82ff017e 0xcbe07080510251) (w 0xbea198c02107e1 0x4541fb40af815e 0x3208ac033005a 0xc1c17d845f03da)))) (q (q (q (w 0x3622f824700c6 0x3f2031c19904b1 0x13c019824d0736 0x37407083c28333) (w 0x3423240dd87f2 0xd34205400d8802 0x18a19bc21b043a 0x5321c3c1c3038a)) (q (w 0x11c4212439b82da 0xeb41238424875b 0x99c17b81c3060e 0xda41a943c3801a) (w 0xa9c1e1839a87cf 0x24c006826705a6 0x10a21cdc46f001b 0x91c1ed43c3848a))) (q (q (w 0x8fe11f83d687b7 0x108202fc37900bd 0xdb421a43d7848a 0xede0a383b68843) (w 0xf22030c39100c1 0xf8c1cb439187c6 0x5161dd8144872f 0xa5e1cd814b052d)) (q (w 0x90414b81b30019 0x340b6846e852f 0xb4c0498267054e 0xe1c17b4297852e) (w 0x11aa1c3c29704d2 0x9a417b43bb805e 0xe1c0a643c9852e 0xf8e1b88464870f))))) (q (q (q (q (w 0x10040e98401070e 0x4417f41d3829a 0xe1e05983f48023 0xf2414b82690029) (w 0x83401783f28793 0xbda214c21b0466 0x10d61348015802a 0xf12222c18d04b1)) (q (w 0xe141dd83f70162 0x102c1fe840107da 0x9a417f80a7060a 0xeee14b83c9075e) (w 0x3e417583350271 0x48c02e80b106ca 0x42c20283f907ee 0xd2415881070222))) (q (q (w 0x5f41f983bb068e 0x100c10d81810466 0xebc182840b0602 0xa5c13482ff0792) (w 0x74c22281d304ba 0x3e60f983b280bb 0x1761d7840100ba 0x86c11984670691)) (q (w 0x40404580868273 0x21e1b08013020a 0x21e04382fd0789 0x4e41f2842d0851) (w 0x6941fe808707ee 0x3ec14f40878816 0xc1404384448117 0xa5c0e98401075e)))) (q (q (q (w 0xf2402e82f30602 0x17407c83ae80bb 0x8c402f405d8802 0x10041f1805c80bf) (w 0x8940b5821280bb 0x74c02e8087836a 0x3e60de83dc80bb 0xd9202ec24100b9)) (q (w 0xcec19f826f018a 0x71c194842507ea 0x4e60b8818481f7 0x3ec0e3c47107f5) (w 0x6f40e280f905f6 0x24416440fb8382 0x1092048c2e305d2 0x3ec03181eb083e))) (q (q (w 0xeb207dc05d029a 0xca41c341d386e2 0x7ac0e183fb05f6 0x53402e81ad03a6) (w 0x10c410740fb81f6 0x42c110802f0696 0x74e18380b4805f 0x3ea0f5c1a50579)) (q (w 0x3141fa40fb8482 0xca4180833f05be 0x10141588347084a 0xc52137c3fb0806) (w 0x9bc171828304e2 0xe9c21c820d034a 0xfcc01680410716 0x5dc11983db030a)))))) (q (q (q (q (q (w 0x964022821b0302 0xd140a5825d06ca 0x109212ec18d05ae 0x9be0c6817707b6) (w 0x37414fc1a508b1 0x10b422b820d084a 0xd2c1f683e50752 0xfcc21e8221005a)) (q (w 0x16420483f9068a 0x10ac09540dd808a 0x9bc06e825a857b 0xdd41b884050562) (w 0x1740c6825d06f2 0x90414b840301f6 0x97613183b481bb 0x8cc0cf805904bd))) (q (q (w 0xb26083834a84df 0x10212ec3d304b9 0x42c023834b0712 0xbf409283f707f2) (w 0x884016832907ea 0x42e13783f2808f 0xb5c1ed83fb008e 0x4441a54047831a)) (q (w 0x10b409183e507f2 0xb4017820f07ee 0x11c0b1810b0442 0x3ec02e82d706ca) (w 0xa5c20184050562 0x3840288456805f 0xea421281f507e2 0x884088834b07da)))) (q (q (q (w 0xdc4204837907f2 0x1460b183da808f 0x104083802b0075 0xf541d4838f0252) (w 0x5ec0558263076a 0x14402583db02aa 0x10940fa83f101c2 0xfe4204804707e6)) (q (w 0xdc412a825704a6 0x174017835906f2 0x101415880dd01f6 0xbe12082970806) (w 0xfc400d80db0705 0x42420a845a8077 0x6c01d82fd07ee 0x11409983f907e2))) (q (q (w 0xba409b809704be 0xfec21282830402 0x1741678345052e 0xee07d819d06ea) (w 0xb9a023c0a505d1 0x5540bc83b70266 0xd940ce814b07b6 0xf6a06dc375059e)) (q (w 0x104c020410b82f2 0x424088c1290746 0xfd417e83f70066 0xdd4167804b063a) (w 0xfc406d83f901c2 0xec0f981f50812 0xdd402e82cf06ca 0x90407d80dd005e))))) (q (q (q (q (w 0x8c41b58444805f 0x67c02d825e8077 0xdac0a5803b040a 0xbc20580fb0462) (w 0xcf414580648077 0x12e18281350232 0x59404080a901f9 0xe5c132829b053a)) (q (w 0x26406f80610722 0x4ac094832900da 0x104c1ce83d10746 0x6c08a803f0716) (w 0x12c1fc8045020e 0x96412f820107e2 0xafc0bf82c5080a 0xc1405d8351055e))) (q (q (w 0x9b417683fb0076 0xdac14b840300ba 0x3ec017840b0462 0x12e0cf80fa8077) (w 0xd4c08381150221 0xfe4070825f008a 0x7d41f8840900be 0x3ec118804b04b2)) (q (w 0xec017840b06d6 0x3ec025805d0216 0x5fc11f404b8076 0x8c401d804b0176) (w 0x90407d802f0816 0xabc04b82bc805f 0xee14182e305d2 0x1614e800502cd)))) (q (q (q (w 0xbc1fe823d010d 0xc5c203402f81f6 0x1022025c409005e 0x704149405b862e) (w 0x12c1b8814d038a 0x90419081c680bb 0x5340de81c100ba 0x19202ec02f080e)) (q (w 0x100202fc0ef01ea 0x17405a8061863e 0x12c0a681c50382 0x904031802f080e) (w 0x18e03c806480bb 0x4ec09e83510186 0xb3c1b2406d8842 0x45c0324081824a))) (q (q (w 0xe2043c0a1011e 0xb541b240a1823a 0xdc402e40c38482 0x12e0a6804b03fa) (w 0xb601682210419 0x19414381a105c5 0xcdc1a9830d0242 0xfcc10d82cf057e)) (q (w 0x14c1ca405d843e 0x23c032811907f2 0xb9c1f98287012e 0x5f411b810705c6) (w 0xafc167834d069e 0x86c152835281b7 0x8d411b814c81bb 0xfcc1fc811d06a6)))))))) (q (q (q (q (q (q (q (w 0x82a06fc049009e 0x58c10540e1834a 0x99c16981a5054e 0x70422640ef801a) (w 0x27e04f806481eb 0x76207dc05507e1 0xa1413a4111888e 0xfe208bc153059e)) (q (w 0x54c13a4119823a 0x45e13381168247 0x4ae173815f05c9 0xfe2099c1170125) (w 0xb4c1c6412d825a 0x11e1bb8046826b 0xfda09bc2670629 0x99c15341038206))) (q (q (w 0x5961b68468827b 0x59e18581a905ed 0xae20bdc02303b1 0xb341cc418d85e2) (w 0x6401f419d86d2 0x27e143809e833f 0x4de09b81490019 0x54c09a816103a9)) (q (w 0x68c0ce4153801a 0x2340a382ca8343 0x99c09e82ad0126 0x56c13b413d85a6) (w 0x5840ce41a384f6 0x58c070419d82ba 0x83a070c13d026e 0x10f4197408b8116)))) (q (q (q (w 0x1641fc847d07e6 0x364180833c826f 0xea421c81290692 0x61c12783c7077e) (w 0xee1b782830076 0x5320e2c2b5054d 0x48a0e3c1f703da 0x21c09f41238512)) (q (w 0x103a02bc0f700ae 0xd4a043c1c102fa 0x76209fc2bb07b2 0x38c19e40cb8196) (w 0xcfa0bec367061e 0x4841a941ed81c6 0x3a41a141f58576 0xc3c03241fd8516))) (q (q (w 0x3ee07d83f88403 0x8160a4814b0095 0x47e08f812100c9 0x86c10f81f507e5) (w 0x340ad81d48243 0x7b618481ec83eb 0x3fa107c3ef0691 0xfdc05881270106)) (q (w 0x15410781070212 0x3ac1fc806507e2 0x15606c80e701d2 0x99c16980750891) (w 0x1541fa83270802 0xcec1a183010612 0x6bc12181f480eb 0x75c06b840081cf))))) (q (q (q (q (w 0x6bc12180d782a6 0x7dc09a845e81ff 0x11b20fac15902c2 0x47c1f9420f8562) (w 0x8c610d821f06a2 0xfcc08d805307f1 0x14e060811f00ca 0x30618181430501)) (q (w 0x46e0c081790425 0x71a0a1c22b0175 0x50c0d782430236 0x3c4032411b838e) (w 0x17c07880fa8287 0xdcc234405f80ca 0xba415b806281f7 0x2ea031c2cd05c6))) (q (q (w 0x6ac114814d057e 0x49c05883e88303 0x99c16981228457 0x5540b682aa8247) (w 0xc7c1fd8401038e 0x8de16a84070642 0xfea0f3c1fb03cd 0xbbc1da423d8642)) (q (w 0xa0c02884050416 0xef4200842d079e 0x101c026824d063e 0x8fe1fe84030816) (w 0x61c0c7820f0809 0x71c0fd83f1047e 0x100c13e840b03ba 0x8fe203823d046e)))) (q (q (q (w 0xf6c2028187041d 0x5ac18f84010506 0x8f413e81dd038e 0xffc11b8403047e) (w 0x182107c4070816 0x71c0b6823787b6 0x101c11e81c70322 0xb5c0aa8274847f)) (q (w 0x101c11e80610487 0x83c11fc23f04d6 0x5dc0bc834c841f 0x95618f840107b6) (w 0x71c203820f0322 0x21c09f41918666 0x5b403383db00ca 0x5540be826b04f2))) (q (q (w 0x10041fa82d70486 0x71c203831f0646 0x8f4107819100cf 0xce411f4087880e) (w 0x5540884087810e 0xc7c1fd8401027f 0x5a20bec4070642 0x9320b4c3ab0762)) (q (w 0x4b20c8c1e5009a 0xd3a096c0d901ee 0x14e02f80530576 0x18202fc08702f9) (w 0x640214087827e 0x82c0d281db041f 0xf1c1de838f085a 0x7bc1f8804d049a)))))) (q (q (q (q (q (w 0x5541ed816302da 0x53c088423f83ba 0x85e10b83d68223 0x116211fc23f027d) (w 0xcc40ec4257841e 0x34212fc1dd03d2 0x5b40e240a7814e 0x5bc10b41c585aa)) (q (w 0x69c0128458842f 0x5840b5814d00d2 0x58603b813f07b6 0x1dc027847300d1) (w 0x1a616b827b04ea 0x76a0d3c15f0155 0x58c10580d3034a 0x17c02d40d3830a))) (q (q (w 0x4641f9405f880e 0x9de04980ee83b7 0x2dc05441238246 0x2640cc81290136) (w 0xfdc1fc8109072a 0xc9c1fa82fd024a 0xea417681230802 0xd941de842d078e)) (q (w 0x7dc006409985aa 0x15204dc0ff035e 0x2c401280d101c6 0x102c1a4810907ee) (w 0x1dc0e8834080ab 0x8ac17d80d1019e 0x67c05340778162 0xfdc019810901fa)))) (q (q (q (w 0xfe41c2838f00ee 0x2c404182a280ef 0x4a4032810907ee 0x1dc06c80e301d2) (w 0xfe41fa80550602 0x10041ae8373064e 0x26c1fe81230132 0xea402f840b07fe)) (q (w 0x10e41de842d078e 0x48c0864055877e 0x3ec240407782a6 0x8c0fd81d7034a) (w 0xff402683f507e2 0x100404d8055064e 0xb5420283ff00ee 0x1561de842d00be))) (q (q (w 0x82c0d280b305fd 0x4f40b1816f07fa 0xca420083f504ce 0x1541fd8083864a) (w 0x1561de842d00be 0x1ac240835d01a9 0xa40eb8003034a 0xff41fa80eb0046)) (q (w 0x10041ff809b064e 0x1340f383f1027e 0x93402282d500be 0x3204cc3ff00aa) (w 0x120403481a502a2 0x3ec13382d506ca 0xfd409e816f07fa 0x1a619283290802))))) (q (q (q (q (w 0xe6a04dc1510735 0x5b404d81350512 0x3ec1b2409b827a 0x26403483fa814f) (w 0x17c1ff8055049a 0xed40f5820a80ab 0xf341f080c080d3 0xb74037808906fe)) (q (w 0xff2037c0b905b2 0x58c0e3806902d6 0x1bc0c383db027e 0x10b420482ed04da) (w 0xf041c083bd079e 0x10e41a383010696 0xbda044c2b1077e 0x22404cc2690366))) (q (q (w 0xefc21c83470602 0xfda054c4030562 0x108c0078273037e 0x61405982fb05f2) (w 0x2ce16b806902c6 0x2de1b282fd08c1 0xdc060c0b10201 0xfe4084843d07ee)) (q (w 0xff405b835d06e6 0xfd416b81870166 0xc94194840100de 0x102417680a907f6) (w 0xf3c21683c7071e 0xc041e08381077a 0x10e41a58107068e 0x102c20182b1077e)))) (q (q (q (w 0xfd407d80b6806f 0xb5c04483fb0652 0xac41df84390696 0x832054c4090816) (w 0x2c41fe83f70066 0xfec1fa81a5035e 0xc9419382f705f2 0xdc054840104d2)) (q (w 0x10b421c83470602 0x100c15883bd077e 0x7ec1f840378816 0xc0a054c04d027e) (w 0x1aa059c14507be 0x8c06a80290006 0x7ec022847501d6 0x10041e2804d07e2))) (q (q (w 0x11d405340038152 0x1ae19483f48053 0x33e20480a78052 0xfec06782d708b9) (w 0x15401b824d0006 0x1024202805f07fe 0xde13380148007 0x113c0064055860a)) (q (w 0x120401981a5033e 0xd9417e83f708ea 0x39c19d40cf85aa 0x34618283670236) (w 0xff419380cf07e9 0x154200836701a2 0xe3c02a84010766 0x1f402940cf878e))))))) (q (q (q (q (q (q (w 0x9fa029c367067e 0xfc41fa805303f6 0x33c126804d08ea 0xc141b382d506ca) (w 0x33e0d9825680a7 0xffc05483c7071e 0xc02983050132 0x3461ff805f0812)) (q (w 0x34412680a90131 0x10240018053060a 0x116a04cc3ff00be 0x49c1fb84810396) (w 0x3461b2832907ea 0xa2411484510425 0xd9c17d80c5067a 0x32419e40d5860a))) (q (q (w 0xb5c144815104f2 0x53400983c281c7 0xff406a81ab01c6 0xc1419483f501a2) (w 0xe3c1b382d706ca 0x11d403540d1878e 0xd9c16b836501a2 0x1ae0298305086a)) (q (w 0x1ac12682d7014d 0x14c04c83fb086a 0xffc2048003060a 0x61c028400380be) (w 0xcb4045805388da 0xf3c21c83470696 0xac41de83bf085a 0xee412e80aa80d7)))) (q (q (q (w 0x4fc02880d303f2 0x92c026818707e2 0x10140aa806b049a 0x69c11f406b8656) (w 0x55416b8267026a 0x26618e83f48117 0x14c03440a785fa 0x10e41a38301065a)) (q (w 0xef41df842d079e 0x39423b40538562 0x14c126804d07e2 0xdec18e83f50162) (w 0x100c03583f7014e 0x102c19584050116 0xb5c1ff805f0006 0x1164012809880a7))) (q (q (w 0x1ae1fe81af00d3 0x1094001805f00a6 0x8ea029c0030656 0x8640a38149006a) (w 0x6bc0b7800d07ae 0xc02983928117 0x29e0d9815280a7 0x1441058025053d)) (q (w 0x116c1be82fa804b 0xae41f8830b009a 0x11640ae80190046 0x660aa83ff08e2) (w 0xe3c21680250366 0x17c19583c7077a 0xd92011c31d07ea 0x8c126816508ea))))) (q (q (q (q (w 0xb5c1ff831d07ea 0x17c029800300d6 0x12411683f28047 0x8c2124025836a) (w 0x3ca011c0030656 0x8c1c94051813a 0x1dc20140038006 0xef421684090112)) (q (w 0x2e40c480b28047 0xac41a5834700de 0x101417680830806 0xe041de842d0816) (w 0x14e1df84390782 0x8c1fd81e103be 0x8e205826d080a 0x116a035c029049d))) (q (q (w 0xfdc1a583ed071e 0x7a03bc2fd016e 0x1ac124807706ba 0x10a00fc0eb0562) (w 0xd2c035c3ed071e 0xd2a03bc2d7016e 0xf3c1f58071021e 0x1c61fc840b07a6)) (q (w 0xdcc03880050769 0xf2c1d8826500ee 0x93c0c481450756 0x7241fa801f0052) (w 0xb5c13682ed0652 0x7941f881df03c2 0xac40ee813f07f6 0x101404d84030816)))) (q (q (q (w 0xb6a002c4090046 0xfd41fd801f8366 0x10040ee8327064a 0x1c60d980d68047) (w 0x17c1ff80050045 0x32c1fd40058006 0xc9c192815b07ea 0xcec19f84010526)) (q (w 0xb541b2802380aa 0x17c002830506ce 0x156204800303ba 0x1de00181dd027d) (w 0xbe41fa80c703b1 0xa4c134832702b6 0x6e41fd80770802 0xd9c19d833f07fe))) (q (q (w 0x77402f8005060a 0x1602a84090006 0x10041fa815502f5 0x105a02ac319063a) (w 0x78c0f483f10366 0xc00281dd0656 0xb8a001c05f07fe 0xb4414183db02f2)) (q (w 0xe52002c18f06de 0xd2c1fc82af0882 0xfd41b280b7024a 0x10e40028401064e) (w 0x63c026824d077e 0xb440fd81c707e2 0xec1fc400586de 0x2dc01480810077)))))) (q (q (q (q (q (w 0xc94194840107ea 0xb441ff800507f6 0x16205800306de 0x110a014c04708d1) (w 0xbc41214077831e 0xa0c05a808188e2 0x65414680908107 0x2261b782d1029a)) (q (w 0x1004193801f07e9 0x17c00180050106 0x1940c782c28123 0x7f40f680750112) (w 0x10041fa828303a6 0xdbc16883250652 0x5b423c40758816 0xc240314089828e))) (q (q (w 0x2761b7833b0686 0x244059c07507f5 0xc02f83ff000a 0xf140ee801e800b) (w 0x10240ee80830802 0x1420481dd0166 0xc204805f07fe 0x4bc1ca83f8800b)) (q (w 0xb9c1a78097020e 0xfc40c782bf009a 0xdbc16881fb038e 0x22421a401f83ba) (w 0x3d40a6408381b6 0xf1a044c2b3033a 0x1340c883f90832 0x25c1f880d90262)))) (q (q (q (w 0xa3421f8203067a 0xba2048c36f05a2 0x194141833d00f2 0xbdc16080bd04d2) (w 0x6ec07a835105f6 0x20c044814d0382 0xdbc1b2801f03ba 0x2440cd830505a2)) (q (w 0xd94182801f07f6 0xf1200fc2d106de 0x1c413482f9018a 0xdbc19f82d106ca) (w 0x1c618280b50802 0x1e61cf81bd0019 0x9a40b8818105ed 0x20c0ab814d00f2))) (q (q (w 0x246182836f05a2 0x2ec03c826901f1 0x2d40c782e1029a 0xc141b7833b051a) (w 0x2d4038809080f3 0xc141b7833b051a 0xd3a048c01f00f2 0x19416082e7011e)) (q (w 0xfec0f283f101e2 0x1f403c809100e2 0x14182801f067e 0x17c1ff840906de) (w 0x1162002c00305a2 0xf6a00fc0210366 0x7c1c9402182e2 0x17c0a3814b040e))))) (q (q (q (q (w 0xff200fc0050656 0x22c099811701de 0x840d7825680e3 0x6a4006407180e2) (w 0x1c41c94079829a 0xf1c1de838f085a 0x7bc1f8804d049a 0xc02f83ff003e)) (q (w 0x9a200fc1dd000a 0x6a40e182f700d2 0x63c0ca814d00f2 0x14001805f003e) (w 0x7e002832b084a 0x1a60a3814f0271 0x11ba038c13f0725 0x22e0068267038a))) (q (q (w 0x1400f80710635 0xe3c107841a803f 0x23e12f824d078e 0xafc13481670299) (w 0x55403d80930123 0xda419582d1011e 0x11640668098811f 0x6a40b382fb04d2)) (q (w 0x63c0a680790616 0xb441b48365011e 0xacc045807a80f3 0x852045c36905a2) (w 0x8d41a8408f88c6 0xcac03c84248167 0x2d60d9841c80f3 0x2d40aa809100f5)))) (q (q (q (w 0x66c045836905a2 0x4e415f80de8123 0x66c1b482d1004a 0x1ec186809e816f) (w 0xafc04182e305ce 0x78c0cd836905a2 0xfcc05e80b28107 0xb04051804900ca)) (q (w 0xbdc13882e305d2 0x9a4185836905f6 0x53418581ad05ee 0x22c04880b70106) (w 0x1e402683f10336 0x4e203cc2d10656 0x7642278089035e 0x9341e3838f041e))) (q (q (w 0xda41b2814f04be 0x1e40ca814705a2 0x19418680ae8107 0xb8c13c82c100e6) (w 0x1092039c369050a 0x4aa041c32b0106 0xfe409c80a50566 0xda4168804f004a)) (q (w 0xa2012c195028e 0x654041802502b6 0xb44002801f00f2 0xe02f83ff0006) (w 0x161b1835b00ad 0x7e123823d080d 0x1f40a140258006 0xabc1a38301067e))))))))) (q (q (q (q (q (q (q (w 0x58c15682a7011a 0xefc21684390416 0x5cc0004029877a 0x104105801d0062) (w 0x6209842d0086 0x91c1fd809b08b9 0xcc081829c803b 0x5421782630056)) (q (w 0x1bc0c58053036e 0xd2c1a381070602 0xc941e783810872 0x9341de83c1077e) (w 0xac417683fd07f6 0xd1a020c40b080a 0x6e419f830100d6 0x102c20282b10392))) (q (q (w 0x74201804103ba 0xfec1b1835b0656 0x91c2128245048e 0x7d413b8400803b) (w 0x18a020c32500ea 0xbec19e83f7015a 0xd1c00d830108b6 0xb8c10182af07e2)) (q (w 0x340ca828d013a 0xefc21c83c7071e 0xef421680408037 0x5d41644041849a) (w 0xbd40b483f70202 0xa401580310066 0x10e40d2820b041a 0xef41df801b085a)))) (q (q (q (w 0x7140a6401b8532 0x4b419f830705e2 0xb9c04b80010746 0xa340068093034a) (w 0x6c1278187013a 0x7840ef81e507e2 0x102c14c804103ba 0x98c03f82a08003)) (q (w 0x8240588453020a 0x116c01f83f70056 0xf1c1c781a50396 0xca41fa83bd079e) (w 0x41c089803a8037 0xfcc1fb80b10202 0x10bc016802b0066 0xca420083f50036))) (q (q (w 0x9341de842d064a 0x7400084030816 0xfec12283fd004a 0xd6c1af8363048e) (w 0x1d2000c3ff0006 0x91c1fd800103ba 0xffc0018025003a 0x60018247084a)) (q (w 0xd6c0e680510275 0x1341f8804506c6 0x109200ec04f07f2 0xfc41fc83f3000a) (w 0x114026804f0092 0xc12383ff0002 0xc1401b84008003 0x161fd8425064a))))) (q (q (q (q (w 0xc0008247003e 0xcc06083f6804b 0x10bc1fa802b022a 0x6e126801b0652) (w 0x78c18281b9067d 0x94201801b03ba 0x91c1fd836306b6 0x400f824507fa)) (q (w 0x7200dc3ff0006 0x6c027804903b6 0x61ff80030002 0x61c16c83a104a1) (w 0x90c13d827d02c2 0x90a001c24502aa 0xc7c20484010506 0x86c10b401b862e))) (q (q (w 0x8741fe8245003f 0xa012c3ff0002 0xc7c158840105ae 0xff4012840304d6) (w 0x101c1ff8001043a 0x7740434003880a 0x8741fe82450006 0x101c1ff80010816)) (q (w 0x2001c407047a 0xfea00fc245003e 0x9413583210036 0xe20584070006) (w 0x6e12281b50429 0xc012c1b5086d 0x88c1fe83f3048a 0x86c1ff840b043a)))) (q (q (q (w 0x5fc12a40038002 0xccc145811f06ae 0xd9c0be8067038e 0xc5c18f84090802) (w 0x11c2014c247080e 0x55412381d9001e 0x4c0058458801f 0x37404282a8805b)) (q (w 0xda416882b30242 0x3e0ee800e8063 0x86c014c02907f5 0xff410f83f30006) (w 0x192019c3ff0002 0x5341f383110582 0xa1c142811f0462 0xda410f83f30436))) (q (q (w 0x4841008230806f 0xc84019403b86ce 0xac0cf4033880e 0x6c4122821508b2) (w 0xef400782508057 0x5840c3802b0826 0x7c135824304f6 0x410d83ff02aa)) (q (w 0x8f416b8033048a 0x3e2038061080e 0x68c05f843b04e9 0x3417f82f702a2) (w 0x29c002401f84ce 0x24a015c003001e 0xc1405d803b0522 0x86c00283190812)))))) (q (q (q (q (q (w 0xa3c0d0403387fa 0xf9c178811f001a 0x86c01882b3073e 0x1002006c21f07e6) (w 0xc007802b0066 0x12015c3ff0002 0xc007802b048e 0x5e405d8206800b)) (q (w 0xf6c05a81470296 0x9440c38021027e 0x5540678413077a 0x14000821b07fe) (w 0xcf2015c003001e 0xfd4118828b01d2 0xfec2128329060a 0x41ff802b0063))) (q (q (w 0xae1fe8003001e 0x73c0bf81790309 0xbdc148807d029a 0x59c18280bb0462) (w 0xc9418c83fb0812 0x2ec03d40338436 0x1a401dc14d057e 0x5c201fc26902ce)) (q (w 0xfc0ab803b0296 0x100413480328077 0x4001800f0056 0x161fe800507fe) (w 0x40018031001d 0xeba015c24707fe 0xac22e4031860a 0xff4002824707f6)))) (q (q (q (w 0xc1403e8230800b 0xce02a83f08057 0x10240f181e9048e 0xff400780030056) (w 0x140ee83ff0002 0x3c0188002800b 0xb5416b8269002a 0x42a002c00f000a)) (q (w 0x109c08f835502fe 0x52c05582b905ea 0xd9c1ac835b028e 0x65a015c15506d2) (w 0xf1c1c780190352 0xac010818704a2 0xff410f83f30436 0x29c1b383ff0002))) (q (q (w 0xc002800f06b6 0xae0c680aa8033 0x840ae815f0101 0x64185802b028e) (w 0x29c0aa836706b2 0x3c002835b06d2 0xd9c20480990006 0xca00cc003000a)) (q (w 0xffc00c81dd03d2 0x141b3840906b6 0x141b384250006 0xd9c20483930006) (w 0x42002c003000a 0x8541eb802d04d2 0x3c000821b035e 0x352008c005048a))))) (q (q (q (q (w 0xca41fa801b0026 0x9141b283fb084a 0x10cc1e1401985ae 0x6200dc24502d6) (w 0xc00880010436 0x23a00cc005001e 0x1ca010c1b5048a 0x544142827505e2)) (q (w 0xc2c16b801b029a 0x64010830b00ee 0xc000821b06ca 0x3c16b8005048a) (w 0x441b38424800b 0xfec22e8003000a 0x2a41fd40038022 0x91418b83210812))) (q (q (w 0xc000821d07fa 0x184203840b07fe 0xfcc1228025080e 0x102c10e822307fa) (w 0x161ff80010436 0x3e02781190039 0x86c20383210051 0xff410f83f3000a)) (q (w 0xb1a008c3ff0002 0x4c0c18095003e 0x4741a98039007a 0xfc402783f9002e) (w 0xfcc0018045009a 0x86c00283ff043e 0x47423440138002 0x86c009803106a2)))) (q (q (q (w 0xc000821f07e6 0x140b2800507fe 0xff400883ff0006 0x3b418980268023) (w 0x504003800b01ee 0x2941a8803d0072 0x13c1fc8017023a 0x87c1f980450436)) (q (w 0x1341f8800107fa 0x44001800506d2 0x17401d400787fe 0xda4006821b028e) (w 0xdc01d400b87fa 0x13c1fc804702b6 0x1c006800b0272 0x3c00883690336))) (q (q (w 0x86c1fe821f07e6 0x141ff80010006 0xd400b80a0800f 0x410d804f07f2) (w 0x1341f88005008a 0xfcc1ff80070006 0x1e1ff80030092 0x114234811d00d9)) (q (w 0xd841ac804907e6 0x86c0018005000e 0x1092000c3ff0002 0x984137841f052a) (w 0x16410281930482 0xdc402d40038002 0x1092003c001000b 0x101c017800b83e2))))))) (q (q (q (q (q (w 0x96c0018371000e 0x90402c82050326 0x104421240078002 0x10241208317080e) (w 0x12c001825306e2 0xe00080070466 0x1e190811107f5 0x16a004c00905cd)) (q (w 0x3611e800103e6 0xc11c8177046d 0x8140c9800d04b2 0x3e11e80010482) (w 0x53c0c2821103a9 0x12c10281930482 0x8f4008c001044a 0x8140c9800d04b2))) (q (q (w 0x14000800f0482 0x7fc00540058002 0x90411c82590017 0x51c00182050326) (w 0x40028407005e 0x2e005802e801f 0x4e0008005080e 0x4c12c8011001d)) (q (w 0x412082050326 0xd0c0648278801f 0x100414483f502a2 0xc94212832906ca) (w 0xbc007801187f6 0x9040098005080e 0x3841c9400f8002 0x10e41a582b10806)))) (q (q (q (w 0x4dc1d183a5085a 0xff411c822104b6 0x102c10281930482 0x101c017814707e6) (w 0x10241ba8405000a 0xde41fc843d06e2 0x4c0018001001e 0x10940a7840c8007)) (q (w 0x101c01780130006 0x40078371000a 0x100418f84068007 0x8e2002c00305ae) (w 0x7fc130825900b2 0x904002802f028e 0xd6400082050326 0xb5c20084650006))) (q (q (w 0x6d418a400f8006 0xb5c134820503fe 0xbc007800305aa 0x752009c001000a) (w 0x4c1d981af029e 0x10040078005005e 0x4120800305ae 0x160ac81388007)) (q (w 0x22006c00d080d 0x1c11740098566 0x904203800d04b2 0xc1b582050326) (w 0x2e00580078002 0xc400a400d8002 0x3e16a82d704d2 0x1c18280230185))))) (q (q (q (w 0x41b58241001a 0x1c421240138006 0x90400680130812 0x53c00840138002) (w 0x51c00980118272 0x64c0068007005e 0x41b58241040a 0x1c001800f0006)) (q (w 0x51c0448004801b 0xb44004400585a2 0xbc006800504c2 0x9041028193000e) (w 0x44001800106d6 0x51c00682d1000a 0x64c1208007005e 0x4001836b040a))) (w 0x89c0058258800b 0x9041028193000a 0x800306d6 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok224951 : (runProg 5 (evenMask 217) (s224951,get4 s224951 0) p224951).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  intro h23 h59 h61 h71 h72 h103 h125
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u69 := (R u103 (R u72 (R u71 Z330 71) 72) 103)
  have u67 := (R u103 (R u72 (R u71 Z333 71) 72) 103)
  have u79 := (R u103 (R u72 (R u71 Z335 71) 72) 103)
  have u87 := (R u103 (R u72 (R u71 Z336 71) 72) 103)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3963 u23 23) u79 79) u87 87)
  have u17 := (R (R Z3981 u23 23) u87 87)
  have u81 := (R (R Z3982 u23 23) u87 87)
  have u33 := (R (R Z4020 u23 23) u87 87)
  have u97 := (R (R Z4021 u23 23) u87 87)
  have u50 := (R (R Z4026 u23 23) u87 87)
  have u114 := (R (R Z4027 u23 23) u87 87)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have u9 := (R u73 Z406 73)
  have good : Claims4 f s224951 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z2268,(R (R Z4028 u23 23) u87 87),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨(R (R Z1044 u17 17) u23 23),(R Z2671 u50 50),(R (R Z1044 u17 17) u23 23),(R (R Z1044 u17 17) u23 23)⟩,⟨(R Z1496 u125 125),Z2965,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u98 Z1948 98),Z3335,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨(R u73 Z542 73),Z2339,(R u73 Z542 73),(R u73 Z542 73)⟩,⟨(R u72 Z1225 72),(R (R Z2726 u55 55) u61 61),(R u72 Z1225 72),(R u72 Z1225 72)⟩,⟨Z1546,(R u63 (R u59 Z3030 59) 63),Z1546,Z1546⟩,⟨(R u72 Z2053 72),Z3613,(R u72 Z2053 72),(R u72 Z2053 72)⟩⟩,⟨⟨(R (R (R u15 (R Z748 u7 7) 15) u31 31) u47 47),(R u127 (R u103 Z2416 103) 127),(R (R (R u15 (R Z748 u7 7) 15) u31 31) u47 47),(R (R (R u15 (R Z748 u7 7) 15) u31 31) u47 47)⟩,⟨(R u82 Z1325 82),Z2794,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z1658,(R Z3121 u123 123),Z1658,Z1658⟩,⟨(R u98 Z2154 98),Z3761,(R u98 Z2154 98),(R u98 Z2154 98)⟩⟩,⟨⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2486,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1413,Z2897,Z1413,Z1413⟩,⟨(R u98 Z1839 98),(R u127 Z3261 127),(R u98 Z1839 98),(R u98 Z1839 98)⟩,⟨Z2228,Z3849,Z2228,Z2228⟩⟩⟩,⟨⟨⟨(R u72 (R u71 Z387 71) 72),Z2294,(R (R Z4032 u23 23) u87 87),(R u72 (R u71 Z387 71) 72)⟩,⟨(R u18 Z1087 18),Z2681,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z1504,Z2995,Z1504,Z1504⟩,⟨Z2025,Z3460,Z2025,Z2025⟩⟩,⟨⟨Z616,Z2361,Z616,Z616⟩,⟨(R (R Z1259 u9 9) u17 17),(R Z2748 u125 125),(R (R Z1259 u9 9) u17 17),(R (R Z1259 u9 9) u17 17)⟩,⟨(R (R Z1629 u31 31) u64 64),(R u63 (R u59 Z3037 59) 63),(R (R Z1629 u31 31) u64 64),(R (R Z1629 u31 31) u64 64)⟩,⟨Z2093,Z3619,Z2093,Z2093⟩⟩,⟨⟨(R u15 Z781 15),Z2453,(R u15 Z781 15),(R u15 Z781 15)⟩,⟨Z1372,(R Z2804 u114 114),Z1372,Z1372⟩,⟨(R u98 Z1736 98),(R (R Z3200 u61 61) u64 64),(R u98 Z1736 98),(R u98 Z1736 98)⟩,⟨(R u59 Z2180 59),Z3765,(R u59 Z2180 59),(R u59 Z2180 59)⟩⟩,⟨⟨(R (R (R Z964 u67 67) u81 81) u87 87),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R (R Z964 u67 67) u81 81) u87 87),(R (R (R Z964 u67 67) u81 81) u87 87)⟩,⟨Z1429,Z2910,Z1429,Z1429⟩,⟨(R (R Z1875 u33 33) u39 39),(R u127 Z3292 127),(R (R Z1875 u33 33) u39 39),(R (R Z1875 u33 33) u39 39)⟩,⟨Z2242,Z3875,Z2242,Z2242⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z449 65) 73),Z2307,(R u73 (R u65 Z449 65) 73),(R u73 (R u65 Z449 65) 73)⟩,⟨(R u82 Z1115 82),Z2693,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1516,Z3010,Z1516,Z1516⟩,⟨(R u103 (R u72 Z2041 72) 103),Z3488,(R u103 (R u72 Z2041 72) 103),(R u103 (R u72 Z2041 72) 103)⟩⟩,⟨⟨(R u15 Z633 15),Z2369,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1274,Z2755,Z1274,Z1274⟩,⟨Z1637,Z3110,Z1637,Z1637⟩,⟨(R u73 Z2103 73),Z3661,(R u73 Z2103 73),(R u73 Z2103 73)⟩⟩,⟨⟨Z789,(R (R Z2460 u47 47) u64 64),Z789,Z789⟩,⟨(R Z1390 u123 123),(R u127 (R u103 Z2840 103) 127),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u103 Z1778 103),(R Z3226 u125 125),(R u103 Z1778 103),(R u103 Z1778 103)⟩,⟨Z2200,Z3803,Z2200,Z2200⟩⟩,⟨⟨(R u18 Z985 18),Z2623,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1436,Z2946,Z1436,Z1436⟩,⟨(R (R Z1903 u69 69) u97 97),(R u127 Z3296 127),(R (R Z1903 u69 69) u97 97),(R (R Z1903 u69 69) u97 97)⟩,⟨Z2254,(R (R Z3922 u23 23) u87 87),Z2254,Z2254⟩⟩⟩,⟨⟨⟨Z512,(R Z2328 u125 125),Z512,Z512⟩,⟨Z1197,Z2700,Z1197,Z1197⟩,⟨Z1539,(R u63 (R u59 Z3023 59) 63),Z1539,Z1539⟩,⟨(R u103 (R u72 Z2046 72) 103),Z3553,(R u103 (R u72 Z2046 72) 103),(R u103 (R u72 Z2046 72) 103)⟩⟩,⟨⟨Z720,Z2380,Z720,Z720⟩,⟨(R u18 Z1306 18),Z2787,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z1654,Z3114,Z1654,Z1654⟩,⟨(R u34 Z2131 34),Z3738,(R u34 Z2131 34),(R u34 Z2131 34)⟩⟩,⟨⟨(R u72 Z818 72),Z2482,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1394,(R (R Z2880 u55 55) u64 64),Z1394,Z1394⟩,⟨(R u98 Z1827 98),(R u127 Z3250 127),(R u98 Z1827 98),(R u98 Z1827 98)⟩,⟨(R Z2221 u123 123),Z3829,(R Z2221 u123 123),(R Z2221 u123 123)⟩⟩,⟨⟨(R u82 Z1007 82),(R Z2645 u123 123),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1441,(R (R Z2960 u123 123) u125 125),Z1441,Z1441⟩,⟨(R u98 Z1937 98),(R u127 Z3300 127),(R u98 Z1937 98),(R u98 Z1937 98)⟩,⟨Z2258,(R (R Z4019 u23 23) u87 87),Z2258,Z2258⟩⟩⟩⟩,⟨⟨⟨⟨(R u72 Z184 72),Z2269,(R (R Z4029 u23 23) u87 87),(R u72 Z184 72)⟩,⟨Z1058,Z2678,Z1058,Z1058⟩,⟨(R Z1497 u125 125),(R Z2989 u50 50),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u98 Z1950 98),Z3337,(R u98 Z1950 98),(R u98 Z1950 98)⟩⟩,⟨⟨Z548,Z2345,Z548,Z548⟩,⟨(R u72 Z1227 72),Z2727,(R u72 Z1227 72),(R u72 Z1227 72)⟩,⟨(R u127 Z1583 127),(R u63 (R u59 Z3031 59) 63),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u72 Z2056 72),Z3614,(R u72 Z2056 72),(R u72 Z2056 72)⟩⟩,⟨⟨(R (R (R u15 (R Z749 u7 7) 15) u31 31) u47 47),(R u127 Z2420 127),(R (R (R u15 (R Z749 u7 7) 15) u31 31) u47 47),(R (R (R u15 (R Z749 u7 7) 15) u31 31) u47 47)⟩,⟨(R u82 Z1329 82),Z2795,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u34 Z1720 34),(R Z3122 u123 123),(R u34 Z1720 34),(R u34 Z1720 34)⟩,⟨(R u98 Z2157 98),Z3762,(R u98 Z2157 98),(R u98 Z2157 98)⟩⟩,⟨⟨(R u82 Z906 82),Z2488,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1424,Z2906,Z1424,Z1424⟩,⟨Z1852,(R u127 Z3262 127),Z1852,Z1852⟩,⟨Z2229,Z3866,Z2229,Z2229⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z443 65) 73),(R (R Z2297 u47 47) u61 61),(R (R Z4033 u23 23) u87 87),(R u73 (R u65 Z443 65) 73)⟩,⟨(R u82 Z1107 82),Z2682,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1510,Z2997,Z1510,Z1510⟩,⟨Z2028,Z3462,Z2028,Z2028⟩⟩,⟨⟨Z618,Z2363,Z618,Z618⟩,⟨Z1265,(R Z2750 u125 125),Z1265,Z1265⟩,⟨(R (R Z1630 u31 31) u64 64),Z3071,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨Z2096,Z3632,Z2096,Z2096⟩⟩,⟨⟨(R u15 Z783 15),(R (R Z2456 u47 47) u64 64),(R u15 Z783 15),(R u15 Z783 15)⟩,⟨Z1373,(R Z2805 u114 114),Z1373,Z1373⟩,⟨(R u98 Z1739 98),(R (R Z3201 u61 61) u64 64),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R u59 Z2186 59),Z3773,(R u59 Z2186 59),(R u59 Z2186 59)⟩⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u87 87),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R (R Z966 u67 67) u81 81) u87 87),(R (R (R Z966 u67 67) u81 81) u87 87)⟩,⟨Z1430,Z2911,Z1430,Z1430⟩,⟨(R u103 Z1880 103),(R u127 Z3293 127),(R u103 Z1880 103),(R u103 Z1880 103)⟩,⟨Z2250,Z3877,Z2250,Z2250⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z450 65) 73),(R Z2323 u125 125),(R u73 (R u65 Z450 65) 73),(R u73 (R u65 Z450 65) 73)⟩,⟨(R u82 Z1120 82),(R Z2696 u114 114),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1529,(R Z3015 u114 114),Z1529,Z1529⟩,⟨(R u103 Z2042 103),Z3495,(R u103 Z2042 103),(R u103 Z2042 103)⟩⟩,⟨⟨(R u15 Z634 15),Z2370,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u73 Z1277 73),Z2781,(R u73 Z1277 73),(R u73 Z1277 73)⟩,⟨Z1640,Z3111,Z1640,Z1640⟩,⟨(R u73 Z2106 73),Z3670,(R u73 Z2106 73),(R u73 Z2106 73)⟩⟩,⟨⟨Z793,Z2473,Z793,Z793⟩,⟨(R Z1391 u123 123),(R u127 Z2843 127),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z1780,(R Z3227 u125 125),Z1780,Z1780⟩,⟨Z2209,Z3806,Z2209,Z2209⟩⟩,⟨⟨(R u82 Z997 82),Z2636,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1437,Z2948,Z1437,Z1437⟩,⟨(R u34 Z1906 34),(R u127 Z3297 127),(R u34 Z1906 34),(R u34 Z1906 34)⟩,⟨Z2255,(R (R Z3943 u23 23) u87 87),Z2255,Z2255⟩⟩⟩,⟨⟨⟨(R u15 Z519 15),Z2329,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1200,(R (R Z2721 u55 55) u61 61),Z1200,Z1200⟩,⟨Z1541,(R u63 (R u59 Z3024 59) 63),Z1541,Z1541⟩,⟨(R u103 (R u72 Z2047 72) 103),Z3589,(R u103 (R u72 Z2047 72) 103),(R u103 (R u72 Z2047 72) 103)⟩⟩,⟨⟨Z721,Z2381,Z721,Z721⟩,⟨(R u82 Z1316 82),Z2788,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1655,(R Z3118 u123 123),Z1655,Z1655⟩,⟨(R u98 Z2145 98),Z3756,(R u98 Z2145 98),(R u98 Z2145 98)⟩⟩,⟨⟨(R u72 Z821 72),Z2483,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1400,(R (R Z2881 u55 55) u64 64),Z1400,Z1400⟩,⟨(R u98 Z1828 98),(R u127 Z3251 127),(R u98 Z1828 98),(R u98 Z1828 98)⟩,⟨(R Z2222 u123 123),Z3830,(R Z2222 u123 123),(R Z2222 u123 123)⟩⟩,⟨⟨(R u82 Z1009 82),(R Z2646 u123 123),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1455,(R (R Z2961 u123 123) u125 125),Z1455,Z1455⟩,⟨(R u98 Z1938 98),Z3316,(R u98 Z1938 98),(R u98 Z1938 98)⟩,⟨Z2259,(R (R Z4023 u23 23) u87 87),Z2259,Z2259⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z213 1),Z2273,(R (R Z4030 u23 23) u87 87),(R u1 Z213 1)⟩,⟨(R (R (R Z1070 u69 69) u81 81) u87 87),Z2679,(R (R (R Z1070 u69 69) u81 81) u87 87),(R (R (R Z1070 u69 69) u81 81) u87 87)⟩,⟨(R Z1499 u125 125),Z2992,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u103 Z2005 103),Z3339,(R u103 Z2005 103),(R u103 Z2005 103)⟩⟩,⟨⟨(R u73 Z554 73),Z2357,(R u73 Z554 73),(R u73 Z554 73)⟩,⟨(R u72 Z1228 72),Z2732,(R u72 Z1228 72),(R u72 Z1228 72)⟩,⟨(R u127 Z1586 127),(R u63 (R u59 Z3035 59) 63),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2064,Z3615,Z2064,Z2064⟩⟩,⟨⟨Z777,(R u127 (R u103 Z2422 103) 127),Z777,Z777⟩,⟨Z1368,Z2799,Z1368,Z1368⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3177,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,⟨(R u98 Z2160 98),Z3763,(R u98 Z2160 98),(R u98 Z2160 98)⟩⟩,⟨⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R (R Z2512 u17 17) u33 33) u50 50),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1426,Z2907,Z1426,Z1426⟩,⟨Z1872,(R u127 (R (R Z3263 u123 123) u125 125) 127),Z1872,Z1872⟩,⟨Z2230,Z3873,Z2230,Z2230⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z446 65) 73),(R (R Z2299 u47 47) u61 61),(R u73 (R u65 Z446 65) 73),(R u73 (R u65 Z446 65) 73)⟩,⟨(R u82 Z1109 82),Z2690,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1513,Z2998,Z1513,Z1513⟩,⟨(R u103 Z2039 103),Z3465,(R u103 Z2039 103),(R u103 Z2039 103)⟩⟩,⟨⟨(R u15 Z622 15),Z2365,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1268,(R Z2752 u125 125),Z1268,Z1268⟩,⟨(R (R Z1631 u31 31) u64 64),(R u59 Z3073 59),(R (R Z1631 u31 31) u64 64),(R (R Z1631 u31 31) u64 64)⟩,⟨(R u73 Z2100 73),Z3639,(R u73 Z2100 73),(R u73 Z2100 73)⟩⟩,⟨⟨(R u15 Z784 15),(R (R Z2458 u47 47) u64 64),(R u15 Z784 15),(R u15 Z784 15)⟩,⟨Z1379,(R u127 Z2834 127),Z1379,Z1379⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z3224 u125 125),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,⟨Z2197,Z3800,Z2197,Z2197⟩⟩,⟨⟨(R u18 Z981 18),Z2594,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1432,Z2912,Z1432,Z1432⟩,⟨(R u103 Z1881 103),(R u127 Z3294 127),(R u103 Z1881 103),(R u103 Z1881 103)⟩,⟨Z2252,Z3879,Z2252,Z2252⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z452 65) 73),(R Z2325 u125 125),(R u73 (R u65 Z452 65) 73),(R u73 (R u65 Z452 65) 73)⟩,⟨(R u82 Z1121 82),(R Z2697 u114 114),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1536,(R Z3017 u114 114),Z1536,Z1536⟩,⟨(R u103 Z2043 103),Z3496,(R u103 Z2043 103),(R u103 Z2043 103)⟩⟩,⟨⟨(R u73 Z651 73),Z2374,(R u73 Z651 73),(R u73 Z651 73)⟩,⟨(R u73 Z1280 73),Z2782,(R u73 Z1280 73),(R u73 Z1280 73)⟩,⟨Z1644,Z3112,Z1644,Z1644⟩,⟨(R u73 Z2109 73),Z3733,(R u73 Z2109 73),(R u73 Z2109 73)⟩⟩,⟨⟨Z796,Z2478,Z796,Z796⟩,⟨(R Z1392 u123 123),(R u127 (R u103 Z2846 103) 127),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u103 Z1789 103),(R Z3228 u125 125),(R u103 Z1789 103),(R u103 Z1789 103)⟩,⟨(R Z2217 u123 123),Z3809,(R Z2217 u123 123),(R Z2217 u123 123)⟩⟩,⟨⟨(R u82 Z998 82),(R Z2641 u123 123),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1438,Z2958,Z1438,Z1438⟩,⟨(R u34 Z1911 34),(R u127 Z3298 127),(R u34 Z1911 34),(R u34 Z1911 34)⟩,⟨Z2256,(R (R Z4017 u23 23) u87 87),Z2256,Z2256⟩⟩⟩,⟨⟨⟨(R u15 Z530 15),Z2332,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u72 Z1222 72),(R (R Z2722 u55 55) u61 61),(R u72 Z1222 72),(R u72 Z1222 72)⟩,⟨Z1542,(R u63 (R u59 Z3025 59) 63),Z1542,Z1542⟩,⟨Z2051,Z3591,Z2051,Z2051⟩⟩,⟨⟨Z723,(R u127 Z2411 127),Z723,Z723⟩,⟨(R u82 Z1319 82),Z2789,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1656,(R Z3119 u123 123),Z1656,Z1656⟩,⟨(R u98 Z2148 98),Z3758,(R u98 Z2148 98),(R u98 Z2148 98)⟩⟩,⟨⟨Z822,Z2484,Z822,Z822⟩,⟨Z1401,(R (R Z2883 u55 55) u64 64),Z1401,Z1401⟩,⟨(R u98 Z1836 98),(R u127 Z3252 127),(R u98 Z1836 98),(R u98 Z1836 98)⟩,⟨Z2223,Z3831,Z2223,Z2223⟩⟩,⟨⟨(R u82 Z1011 82),Z2647,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z2962 u123 123),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u98 Z1942 98),Z3327,(R u98 Z1942 98),(R u98 Z1942 98)⟩,⟨Z2261,(R (R Z4024 u23 23) u87 87),Z2261,Z2261⟩⟩⟩⟩,⟨⟨⟨⟨(R u72 (R u71 Z380 71) 72),Z2275,(R (R Z4031 u23 23) u87 87),(R u72 (R u71 Z380 71) 72)⟩,⟨(R (R (R Z1072 u69 69) u81 81) u87 87),Z2680,(R (R (R Z1072 u69 69) u81 81) u87 87),(R (R (R Z1072 u69 69) u81 81) u87 87)⟩,⟨Z1500,Z2994,Z1500,Z1500⟩,⟨Z2011,Z3341,Z2011,Z2011⟩⟩,⟨⟨Z613,Z2358,Z613,Z613⟩,⟨Z1235,(R Z2747 u125 125),Z1235,Z1235⟩,⟨(R u127 Z1592 127),(R u63 (R u59 Z3036 59) 63),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2091,Z3618,Z2091,Z2091⟩⟩,⟨⟨(R u15 Z780 15),(R u127 (R u103 Z2425 103) 127),(R u15 Z780 15),(R u15 Z780 15)⟩,⟨Z1370,(R Z2802 u114 114),Z1370,Z1370⟩,⟨(R u98 Z1735 98),(R (R Z3198 u61 61) u64 64),(R u98 Z1735 98),(R u98 Z1735 98)⟩,⟨Z2170,Z3764,Z2170,Z2170⟩⟩,⟨⟨Z952,Z2525,Z952,Z952⟩,⟨Z1427,Z2909,Z1427,Z1427⟩,⟨(R (R Z1874 u33 33) u39 39),(R u127 Z3291 127),(R (R Z1874 u33 33) u39 39),(R (R Z1874 u33 33) u39 39)⟩,⟨Z2235,Z3874,Z2235,Z2235⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z447 65) 73),(R (R Z2300 u47 47) u61 61),(R u73 (R u65 Z447 65) 73),(R u73 (R u65 Z447 65) 73)⟩,⟨(R u82 Z1113 82),Z2692,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1515,Z3004,Z1515,Z1515⟩,⟨(R u103 Z2040 103),Z3467,(R u103 Z2040 103),(R u103 Z2040 103)⟩⟩,⟨⟨Z628,Z2367,Z628,Z628⟩,⟨(R u73 Z1271 73),Z2753,(R u73 Z1271 73),(R u73 Z1271 73)⟩,⟨Z1634,Z3109,Z1634,Z1634⟩,⟨Z2102,Z3641,Z2102,Z2102⟩⟩,⟨⟨(R u15 Z787 15),(R (R Z2459 u47 47) u64 64),(R u15 Z787 15),(R u15 Z787 15)⟩,⟨(R Z1389 u123 123),(R u127 Z2837 127),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u103 Z1777 103),(R Z3225 u125 125),(R u103 Z1777 103),(R u103 Z1777 103)⟩,⟨Z2198,Z3801,Z2198,Z2198⟩⟩,⟨⟨(R u18 Z983 18),Z2621,(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z1433,(R u59 Z2926 59),Z1433,Z1433⟩,⟨(R u103 Z1892 103),(R u127 Z3295 127),(R u103 Z1892 103),(R u103 Z1892 103)⟩,⟨Z2253,Z3881,Z2253,Z2253⟩⟩⟩,⟨⟨⟨(R u73 Z486 73),(R Z2326 u125 125),(R u73 Z486 73),(R u73 Z486 73)⟩,⟨Z1182,(R Z2699 u114 114),Z1182,Z1182⟩,⟨Z1538,(R u63 (R u59 Z3019 59) 63),Z1538,Z1538⟩,⟨(R u103 (R u72 Z2044 72) 103),Z3517,(R u103 (R u72 Z2044 72) 103),(R u103 (R u72 Z2044 72) 103)⟩⟩,⟨⟨Z654,Z2375,Z654,Z654⟩,⟨(R u18 Z1290 18),Z2783,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z1649,Z3113,Z1649,Z1649⟩,⟨(R u34 Z2125 34),Z3735,(R u34 Z2125 34),(R u34 Z2125 34)⟩⟩,⟨⟨Z815,Z2480,Z815,Z815⟩,⟨(R Z1393 u123 123),(R u127 (R u103 Z2849 103) 127),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R (R Z1796 u67 67) u97 97),Z3229,(R (R Z1796 u67 67) u97 97),(R (R Z1796 u67 67) u97 97)⟩,⟨(R Z2219 u123 123),Z3826,(R Z2219 u123 123),(R Z2219 u123 123)⟩⟩,⟨⟨(R u82 Z1000 82),(R Z2642 u123 123),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1439,(R (R Z2959 u123 123) u125 125),Z1439,Z1439⟩,⟨(R u98 Z1936 98),(R u127 Z3299 127),(R u98 Z1936 98),(R u98 Z1936 98)⟩,⟨Z2257,(R (R Z4018 u23 23) u87 87),Z2257,Z2257⟩⟩⟩,⟨⟨⟨(R u73 Z541 73),Z2333,(R u73 Z541 73),(R u73 Z541 73)⟩,⟨(R u72 Z1224 72),(R (R Z2724 u55 55) u61 61),(R u72 Z1224 72),(R u72 Z1224 72)⟩,⟨Z1545,(R u63 (R u59 Z3029 59) 63),Z1545,Z1545⟩,⟨(R u72 Z2052 72),Z3596,(R u72 Z2052 72),(R u72 Z2052 72)⟩⟩,⟨⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u127 Z2414 127),(R (R (R u15 Z747 15) u31 31) u47 47),(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R u82 Z1323 82),Z2793,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z1657,(R Z3120 u123 123),Z1657,Z1657⟩,⟨(R u98 Z2151 98),Z3759,(R u98 Z2151 98),(R u98 Z2151 98)⟩⟩,⟨⟨(R u72 Z823 72),Z2485,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1406,Z2892,Z1406,Z1406⟩,⟨(R u98 Z1837 98),(R u127 Z3260 127),(R u98 Z1837 98),(R u98 Z1837 98)⟩,⟨Z2224,Z3848,Z2224,Z2224⟩⟩,⟨⟨Z1023,Z2665,Z1023,Z1023⟩,⟨(R Z1495 u125 125),(R (R Z2964 u123 123) u125 125),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u98 Z1943 98),Z3328,(R u98 Z1943 98),(R u98 Z1943 98)⟩,⟨Z2266,(R (R Z4025 u23 23) u87 87),Z2266,Z2266⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p224951 ok224951)
