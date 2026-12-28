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
private def s225078 : Store4 := (node (node (node (node (node (lf 4765048839) (lf 136903762043081) (lf 3424633) (lf 4765048839)) (node (lf 15637749927) (lf 9076870068535266394278) (lf 15637749927) (lf 15637749927)) (node (lf 105016045559979) (lf 139104933028083) (lf 105016045559979) (lf 105016045559979)) (node (lf 14698520779) (lf 1153056760510791870) (lf 14698520779) (lf 14698520779))) (node (node (lf 1237015) (lf 12765561280206010400794) (lf 1785946) (lf 1237015)) (node (lf 15906349229) (lf 130307900334283) (lf 15906349229) (lf 15906349229)) (node (lf 103916399665309) (lf 16577781975) (lf 103916399665309) (lf 103916399665309)) (node (lf 62128917192777) (lf 3359007) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 120409073885339) (lf 139103053766861) (lf 136351925076026) (lf 120409073885339)) (node (lf 133603213631667) (lf 1080994218401956012) (lf 133603213631667) (lf 133603213631667)) (node (lf 106115691421873) (lf 1024091) (lf 106115691421873) (lf 106115691421873)) (node (lf 133605361361107) (lf 3547567) (lf 133605361361107) (lf 133605361361107))) (node (node (lf 53330676293657) (lf 1585320401323098192) (lf 53330676293657) (lf 53330676293657)) (node (lf 9076653868811560468630) (lf 1990771) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1468220762355195910) (lf 139104127525053) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1540279456911376406) (lf 3490145) (lf 1540279456911376406) (lf 1540279456911376406)))) (node (node (node (lf 1466517) (lf 123709622493337) (lf 3187075) (lf 1466517)) (node (lf 129205167038635) (lf 66528037642343) (lf 129205167038635) (lf 129205167038635)) (node (lf 105015911211163) (lf 139104664576181) (lf 105015911211163) (lf 105015911211163)) (node (lf 128657491853515) (lf 17249050817) (lf 128657491853515) (lf 128657491853515))) (node (node (lf 5838921751) (lf 999919527894007962) (lf 1966192) (lf 5838921751)) (node (lf 12953460909) (lf 1071986469458690218) (lf 12953460909) (lf 12953460909)) (node (lf 139101174472877) (lf 1693419988130267192) (lf 139101174472877) (lf 139101174472877)) (node (lf 15101206729) (lf 3522847) (lf 15101206729) (lf 15101206729))) (node (node (lf 8117414155484147122316) (lf 139103322218653) (lf 136354072559706) (lf 8117414155484147122316)) (node (lf 12416622771) (lf 16175194343) (lf 12416622771) (lf 12416622771)) (node (lf 9445602264933595545776) (lf 942139) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16309215443) (lf 3293509) (lf 16309215443) (lf 16309215443))) (node (node (lf 12953329817) (lf 9445746397716005191888) (lf 12953329817) (lf 12953329817)) (node (lf 66524816023577) (lf 135806129692851) (lf 66524816023577) (lf 66524816023577)) (node (lf 15503909063) (lf 1153060608667254972) (lf 15503909063) (lf 15503909063)) (node (lf 9076798002144061472918) (lf 3359079) (lf 9076798002144061472918) (lf 9076798002144061472918)))) (node (node (node (lf 1728663) (lf 136903761928345) (lf 119856968712216) (lf 1728663)) (node (lf 4094042157) (lf 136904835915977) (lf 4094042157) (lf 4094042157)) (node (lf 855787295844155546) (lf 1135041812513849524) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832771277) (lf 17248952545) (lf 14832771277) (lf 14832771277))) (node (node (lf 14429905047) (lf 68725987057755) (lf 119858981978166) (lf 14429905047)) (node (lf 132504104607913) (lf 13429788191944845393964) (lf 132504104607913) (lf 132504104607913)) (node (lf 7084401006900703232156) (lf 136905641107641) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1843409) (lf 3359031) (lf 1843409) (lf 1843409))) (node (node (lf 19193397270) (lf 9298167940976408625308) (lf 136354877866086) (lf 19193397270)) (node (lf 16443187381) (lf 1958119) (lf 16443187381) (lf 16443187381)) (node (lf 9445602263833815416992) (lf 2072701) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16443416787) (lf 3424599) (lf 16443416787) (lf 16443416787))) (node (node (lf 1482925) (lf 194621209395299) (lf 1482925) (lf 1482925)) (node (lf 136902151184565) (lf 1108019665061036242) (lf 136902151184565) (lf 136902151184565)) (node (lf 14564270279) (lf 2105567) (lf 14564270279) (lf 14564270279)) (node (lf 53332287348761) (lf 3375473) (lf 53332287348761) (lf 53332287348761)))) (node (node (node (lf 945853788618670228) (lf 6241869907) (lf 1490998) (lf 945853788618670228)) (node (lf 11611234445) (lf 132506789159081) (lf 11611234445) (lf 11611234445)) (node (lf 68723839311931) (lf 16712130775) (lf 68723839311931) (lf 68723839311931)) (node (lf 8707854109071898132620) (lf 3482023) (lf 8707854109071898132620) (lf 8707854109071898132620))) (node (node (lf 6107144219) (lf 123709890977997) (lf 123157785346106) (lf 6107144219)) (node (lf 1378164162030895155) (lf 139104127639757) (lf 1378164162030895155) (lf 1378164162030895155)) (node (lf 105565935583414) (lf 9445854497302006923448) (lf 105565935583414) (lf 105565935583414)) (node (lf 16174948553) (lf 3375425) (lf 16174948553) (lf 16174948553))) (node (node (lf 6509830173) (lf 1827035) (lf 6509830173) (lf 6509830173)) (node (lf 105015777091751) (lf 9445818464107210014928) (lf 105015777091751) (lf 105015777091751)) (node (lf 1745097) (lf 141304224719037) (lf 1745097) (lf 1745097)) (node (lf 9003002018649834406036) (lf 3318163) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 15436529831) (lf 1612345848116297798) (lf 15436529831) (lf 15436529831)) (node (lf 136902151184537) (lf 1108019114164240562) (lf 136902151184537) (lf 136902151184537)) (node (lf 15638143177) (lf 2023615) (lf 15638143177) (lf 15638143177)) (node (lf 136903762043093) (lf 3309941) (lf 136903762043093) (lf 136903762043093))))) (node (node (node (node (lf 13490135177) (lf 119311441666201) (lf 3449251) (lf 13490135177)) (node (lf 12416589993) (lf 9076870068535266164902) (lf 12416589993) (lf 12416589993)) (node (lf 103916399648939) (lf 136905641320661) (lf 103916399648939) (lf 103916399648939)) (node (lf 15772262603) (lf 17249050873) (lf 15772262603) (lf 15772262603))) (node (node (lf 3691192343) (lf 999920078253867210) (lf 1835104) (lf 3691192343)) (node (lf 15906218125) (lf 130307900334251) (lf 15906218125) (lf 15906218125)) (node (lf 139100906021037) (lf 16577650871) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101206733) (lf 3440927) (lf 15101206733) (lf 15101206733))) (node (node (lf 14698373275) (lf 121510733389981) (lf 128657222615126) (lf 14698373275)) (node (lf 16308953267) (lf 1135037413930401964) (lf 16308953267) (lf 16308953267)) (node (lf 106115691421857) (lf 1024059) (lf 106115691421857) (lf 106115691421857)) (node (lf 16309199059) (lf 3178821) (lf 16309199059) (lf 16309199059))) (node (node (lf 10805813401) (lf 1585320401323098144) (lf 10805813401) (lf 10805813401)) (node (lf 1515577) (lf 7718199347) (lf 1515577) (lf 1515577)) (node (lf 14430052551) (lf 1153060609204256988) (lf 14430052551) (lf 14430052551)) (node (lf 119311441748167) (lf 3514795) (lf 119311441748167) (lf 119311441748167)))) (node (node (node (lf 1728661) (lf 136903762026649) (lf 3383707) (lf 1728661)) (node (lf 12483657899) (lf 136905372803303) (lf 12483657899) (lf 12483657899)) (node (lf 102816351084699) (lf 139104933028053) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315628109) (lf 17249018097) (lf 7315628109) (lf 7315628109))) (node (node (lf 12282175639) (lf 1810525) (lf 1982578) (lf 12282175639)) (node (lf 132504104607917) (lf 1071986469458493610) (lf 132504104607917) (lf 132504104607917)) (node (lf 139101174472861) (lf 1693419988130136120) (lf 139101174472861) (lf 139101174472861)) (node (lf 16174948553) (lf 3178789) (lf 16174948553) (lf 16174948553))) (node (node (lf 8117414157133615890572) (lf 139103053717661) (lf 126458870415456) (lf 8117414157133615890572)) (node (lf 12685058227) (lf 1974511) (lf 12685058227) (lf 12685058227)) (node (lf 9445602264933595545760) (lf 876635) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16309248211) (lf 3162439) (lf 16309248211) (lf 16309248211))) (node (node (lf 123708011454617) (lf 9445746397716005126304) (lf 123708011454617) (lf 123708011454617)) (node (lf 101717107974297) (lf 134706483716307) (lf 101717107974297) (lf 101717107974297)) (node (lf 126458200129735) (lf 1139544861982818492) (lf 126458200129735) (lf 126458200129735)) (node (lf 9076798001593970114710) (lf 3244397) (lf 9076798001593970114710) (lf 9076798001593970114710)))) (node (node (node (lf 1466523) (lf 9150593986187843240136) (lf 126454038577176) (lf 1466523)) (node (lf 7315267629) (lf 136904835915945) (lf 7315267629) (lf 7315267629)) (node (lf 855786745484361882) (lf 1135043461982617780) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15906513101) (lf 17248952513) (lf 15906513101) (lf 15906513101))) (node (node (lf 7969714099905612644488) (lf 53332555816989) (lf 123157516910646) (lf 7969714099905612644488)) (node (lf 16174686377) (lf 139104396091627) (lf 16174686377) (lf 16174686377)) (node (lf 12953575611) (lf 9445854497302812360920) (lf 12953575611) (lf 12953575611)) (node (lf 1974481) (lf 3424567) (lf 1974481) (lf 1974481))) (node (node (lf 19193348118) (lf 15101321435) (lf 136355548954736) (lf 19193348118)) (node (lf 12685058197) (lf 1657386792527921232) (lf 12685058197) (lf 12685058197)) (node (lf 696397) (lf 8389566573) (lf 696397) (lf 696397)) (node (lf 14832836821) (lf 3473751) (lf 14832836821) (lf 14832836821))) (node (node (lf 12081004712) (lf 133606435250403) (lf 12081004712) (lf 12081004712)) (node (lf 136901614280857) (lf 1108019665061036210) (lf 136901614280857) (lf 136901614280857)) (node (lf 15638012103) (lf 2105535) (lf 15638012103) (lf 15638012103)) (node (lf 66526963769417) (lf 3457393) (lf 66526963769417) (lf 66526963769417)))) (node (node (node (lf 10537345173) (lf 51133398278171) (lf 1523770) (lf 10537345173)) (node (lf 15906218155) (lf 1080992019110232232) (lf 15906218155) (lf 15906218155)) (node (lf 35738221977629) (lf 16577880295) (lf 35738221977629) (lf 35738221977629)) (node (lf 1071978771065159878) (lf 3514795) (lf 1071978771065159878) (lf 1071978771065159878))) (node (node (lf 6107389979) (lf 139103322218715) (lf 126456320278586) (lf 6107389979)) (node (lf 133603213615283) (lf 139104127639725) (lf 133603213615283) (lf 133603213615283)) (node (lf 1441187618913452064) (lf 9445854496202495295672) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 1728595) (lf 3440961) (lf 1728595) (lf 1728595))) (node (node (lf 6509830169) (lf 1827031) (lf 6509830169) (lf 6509830169)) (node (lf 105015642841239) (lf 9445818464107210014896) (lf 105015642841239) (lf 105015642841239)) (node (lf 1745101) (lf 141304224653533) (lf 1745101) (lf 1745101)) (node (lf 1761367) (lf 3375457) (lf 1761367) (lf 1761367))) (node (node (lf 3825606697) (lf 1612345848116297766) (lf 3825606697) (lf 3825606697)) (node (lf 9150449853405299277976) (lf 2007157) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15638012041) (lf 1958111) (lf 15638012041) (lf 15638012041)) (node (lf 119311441764505) (lf 3342709) (lf 119311441764505) (lf 119311441764505))))) (node (node (node (node (lf 1155209) (lf 136903762043033) (lf 3506553) (lf 1155209)) (node (lf 15637815465) (lf 9076870067985174806694) (lf 15637815465) (lf 15637815465)) (node (lf 103916399648923) (lf 136905641320629) (lf 103916399648923) (lf 103916399648923)) (node (lf 129207314784459) (lf 17249050865) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 5838675991) (lf 999920078253867162) (lf 1884262) (lf 5838675991)) (node (lf 1450033) (lf 129207851638955) (lf 1450033) (lf 1450033)) (node (lf 139100906021021) (lf 2039929) (lf 139100906021021) (lf 139100906021021)) (node (lf 16174948557) (lf 3473695) (lf 16174948557) (lf 16174948557))) (node (node (lf 51131384569883) (lf 139103053766813) (lf 123159932829786) (lf 51131384569883)) (node (lf 16308986035) (lf 1135039063399170220) (lf 16308986035) (lf 16308986035)) (node (lf 106115691389105) (lf 942187) (lf 106115691389105) (lf 106115691389105)) (node (lf 133605361377491) (lf 3227973) (lf 133605361377491) (lf 133605361377491))) (node (node (lf 106113677893785) (lf 1585320401323032608) (lf 106113677893785) (lf 106113677893785)) (node (lf 66524816023607) (lf 135806129692899) (lf 66524816023607) (lf 66524816023607)) (node (lf 15503794375) (lf 1153060609204256956) (lf 15503794375) (lf 15503794375)) (node (lf 9076798002144061571270) (lf 3539297) (lf 9076798002144061571270) (lf 9076798002144061571270)))) (node (node (node (lf 1269911) (lf 136904298930377) (lf 1245208) (lf 1269911)) (node (lf 15704883371) (lf 132506789404873) (lf 15704883371) (lf 15704883371)) (node (lf 855787295844221098) (lf 139104664330421) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14832738507) (lf 17249018081) (lf 14832738507) (lf 14832738507))) (node (node (lf 14429659287) (lf 53332555817045) (lf 2031736) (lf 14429659287)) (node (lf 16174686381) (lf 1071985919098699946) (lf 16174686381) (lf 16174686381)) (node (lf 139100905971869) (lf 1693419987324829752) (lf 139100905971869) (lf 139100905971869)) (node (lf 1712329) (lf 3326245) (lf 1712329) (lf 1712329))) (node (node (lf 157232310468630) (lf 139103053652125) (lf 131956428636256) (lf 157232310468630)) (node (lf 16443154611) (lf 16040943847) (lf 16443154611) (lf 16443154611)) (node (lf 9445602264933595480224) (lf 876603) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 14564368595) (lf 3277139) (lf 14564368595) (lf 14564368595))) (node (node (lf 160532187676712) (lf 9445746397715736690848) (lf 160532187676712) (lf 160532187676712)) (node (lf 136901614297241) (lf 134706483716275) (lf 136901614297241) (lf 136901614297241)) (node (lf 1646665) (lf 2105591) (lf 1646665) (lf 1646665)) (node (lf 1777753) (lf 3342701) (lf 1777753) (lf 1777753)))) (node (node (node (lf 1728667) (lf 8265118743802991411352) (lf 1277980) (lf 1728667)) (node (lf 11879686315) (lf 136905372803273) (lf 11879686315) (lf 11879686315)) (node (lf 1548349) (lf 16712130803) (lf 1548349) (lf 1548349)) (node (lf 15906611405) (lf 3350935) (lf 15906611405) (lf 15906611405))) (node (node (lf 7969822190145161560200) (lf 68725987057693) (lf 131953610063926) (lf 7969822190145161560200)) (node (lf 16174817457) (lf 132507057873101) (lf 16174817457) (lf 16174817457)) (node (lf 12953575607) (lf 9445854497302812360888) (lf 12953575607) (lf 12953575607)) (node (lf 132506252353741) (lf 3506487) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 1318945) (lf 1843423) (lf 1318945) (lf 1318945)) (node (lf 16443220149) (lf 1657386792259289136) (lf 16443220149) (lf 16443220149)) (node (lf 178126521466952) (lf 141304224719085) (lf 178126521466952) (lf 178126521466952)) (node (lf 16443449557) (lf 3539287) (lf 16443449557) (lf 16443449557))) (node (node (lf 12215189671) (lf 15705358563) (lf 12215189671) (lf 12215189671)) (node (lf 106115288604825) (lf 1108019665060905138) (lf 106115288604825) (lf 106115288604825)) (node (lf 14564335817) (lf 2023663) (lf 14564335817) (lf 14564335817)) (node (lf 66526963769369) (lf 3482023) (lf 66526963769369) (lf 66526963769369)))) (node (node (node (lf 12147990677) (lf 6241869851) (lf 1572928) (lf 12147990677)) (node (lf 12685025453) (lf 1117020816129196200) (lf 12685025453) (lf 12685025453)) (node (lf 106115557187757) (lf 16577880279) (lf 106115557187757) (lf 106115557187757)) (node (lf 1712209) (lf 3547567) (lf 1712209) (lf 1712209))) (node (node (lf 12550643867) (lf 139103053766869) (lf 128655343566906) (lf 12550643867)) (node (lf 16308936883) (lf 139104396091597) (lf 16308936883) (lf 16308936883)) (node (lf 1441187618913386528) (lf 1024115) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1522279352254496851) (lf 3506497) (lf 1522279352254496851) (lf 1522279352254496851))) (node (node (lf 6510092321) (lf 53332555800657) (lf 6510092321) (lf 6510092321)) (node (lf 9076653869361651925142) (lf 9445818464107209818288) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14228750536) (lf 139104664527069) (lf 14228750536) (lf 14228750536)) (node (lf 1540279456911474758) (lf 3440993) (lf 1540279456911474758) (lf 1540279456911474758))) (node (node (lf 11879653543) (lf 128108608643271) (lf 11879653543) (lf 11879653543)) (node (lf 4094124059) (lf 68727597867093) (lf 4094124059) (lf 4094124059)) (node (lf 8560262142083443769480) (lf 1958079) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 123709622509769) (lf 3252619) (lf 123709622509769) (lf 123709622509769))))) (node (node (node (node (lf 1450145) (lf 136904298930389) (lf 3539321) (lf 1450145)) (node (lf 15637881001) (lf 1908841) (lf 15637881001) (lf 15637881001)) (node (lf 103916399583387) (lf 139104664576213) (lf 103916399583387) (lf 103916399583387)) (node (lf 15772377291) (lf 17249050849) (lf 15772377291) (lf 15772377291))) (node (node (lf 47832447000599) (lf 999920078253801626) (lf 1917034) (lf 47832447000599)) (node (lf 62126769446953) (lf 1071986469458690250) (lf 62126769446953) (lf 62126769446953)) (node (lf 139101174472885) (lf 1693419988130267224) (lf 139101174472885) (lf 139101174472885)) (node (lf 1712333) (lf 3490079) (lf 1712333) (lf 1712333))) (node (node (lf 8117414157133615939732) (lf 139103322218709) (lf 128657491050586) (lf 8117414157133615939732)) (node (lf 7852204085) (lf 16175194347) (lf 7852204085) (lf 7852204085)) (node (lf 106115557105825) (lf 942171) (lf 106115557105825) (lf 106115557105825)) (node (lf 14698602707) (lf 3260741) (lf 14698602707) (lf 14698602707))) (node (node (lf 123705863938201) (lf 1585320401054597152) (lf 123705863938201) (lf 123705863938201)) (node (lf 66524279136281) (lf 135806129692883) (lf 66524279136281) (lf 66524279136281)) (node (lf 127008023060679) (lf 1153060609204125884) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076798002144061571222) (lf 3162467) (lf 9076798002144061571222) (lf 9076798002144061571222)))) (node (node (node (lf 1466519) (lf 123709622395033) (lf 102264782405656) (lf 1466519)) (node (lf 15704998059) (lf 132506789404841) (lf 15704998059) (lf 15704998059)) (node (lf 855787295844221082) (lf 1117027414004367540) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15906480331) (lf 17249018049) (lf 15906480331) (lf 15906480331))) (node (node (lf 118209782161559) (lf 53332555817037) (lf 2064508) (lf 118209782161559)) (node (lf 12953460905) (lf 1941613) (lf 12953460905) (lf 12953460905)) (node (lf 139100905906333) (lf 141303956283609) (lf 139100905906333) (lf 139100905906333)) (node (lf 16175079633) (lf 3162419) (lf 16175079633) (lf 16175079633))) (node (node (lf 19193397274) (lf 8265136760400524181660) (lf 136354475212896) (lf 19193397274)) (node (lf 12685090997) (lf 1958123) (lf 12685090997) (lf 12685090997)) (node (lf 9445602264933327044768) (lf 745531) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 14832804051) (lf 3359063) (lf 14832804051) (lf 14832804051))) (node (node (lf 1417385) (lf 1859683) (lf 1417385) (lf 1417385)) (node (lf 106115288703129) (lf 135805995344083) (lf 106115288703129) (lf 106115288703129)) (node (lf 14027399367) (lf 2105583) (lf 14027399367) (lf 14027399367)) (node (lf 66526963769431) (lf 3285391) (lf 66526963769431) (lf 66526963769431)))) (node (node (node (lf 1728691) (lf 9150593986187708924056) (lf 123155772080156) (lf 1728691)) (node (lf 12684992683) (lf 136905372803241) (lf 12684992683) (lf 12684992683)) (node (lf 35738222026781) (lf 16712130791) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906480269) (lf 3449251) (lf 15906480269) (lf 15906480269))) (node (node (lf 1269787) (lf 123709890978005) (lf 119859250413626) (lf 1269787)) (node (lf 1466419) (lf 132507057873069) (lf 1466419) (lf 1466419)) (node (lf 12819325111) (lf 9445854497302812229816) (lf 12819325111) (lf 12819325111)) (node (lf 16174948557) (lf 3522871) (lf 16174948557) (lf 16174948557))) (node (node (lf 4362346525) (lf 14967070935) (lf 4362346525) (lf 4362346525)) (node (lf 1396146674501828630) (lf 132507057856721) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 1679561) (lf 141304224719069) (lf 1679561) (lf 1679561)) (node (lf 16443482325) (lf 3359067) (lf 16443482325) (lf 16443482325))) (node (node (lf 15436415143) (lf 16242229475) (lf 15436415143) (lf 15436415143)) (node (lf 136902151184553) (lf 1099011914909499570) (lf 136902151184553) (lf 136902151184553)) (node (lf 15638077641) (lf 2023647) (lf 15638077641) (lf 15638077641)) (node (lf 123709622509781) (lf 3506545) (lf 123709622509781) (lf 123709622509781)))) (node (node (node (lf 117108525703317) (lf 6107586587) (lf 1753174) (lf 117108525703317)) (node (lf 15906250925) (lf 1925227) (lf 15906250925) (lf 15906250925)) (node (lf 139101174472891) (lf 16577880247) (lf 139101174472891) (lf 139101174472891)) (node (lf 62128917192781) (lf 3383707) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 14698127515) (lf 121510733455517) (lf 131953878499386) (lf 14698127515)) (node (lf 12550856883) (lf 139104396091565) (lf 12550856883) (lf 12550856883)) (node (lf 1441187618644951072) (lf 1024107) (lf 1441187618644951072) (lf 1441187618644951072)) (node (lf 133605092925651) (lf 3522881) (lf 133605092925651) (lf 133605092925651))) (node (node (lf 53330676293661) (lf 53332555800609) (lf 53330676293661) (lf 53330676293661)) (node (lf 9076626847213796245654) (lf 9445818464106941382832) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1630279) (lf 139104664395965) (lf 1630279) (lf 1630279)) (node (lf 1540279456911474710) (lf 3473761) (lf 1540279456911474710) (lf 1540279456911474710))) (node (node (lf 12416524455) (lf 9076870068535266394310) (lf 12416524455) (lf 12416524455)) (node (lf 105016045559987) (lf 13724936101522781667380) (lf 105016045559987) (lf 105016045559987)) (node (lf 1663051) (lf 1827007) (lf 1663051) (lf 1663051)) (node (lf 136904298930391) (lf 3375481) (lf 136904298930391) (lf 136904298930391))))))
set_option maxRecDepth 65536 in
private def p225078 : Prog := (q (q (q (q (q (q (q (q (q (w 0x57222ac1c503c9 0x7240f2445782ea 0x57422dc16308b3 0x11761b8836d0306) (w 0xe8222fc40b07d1 0x118e1dc84618816 0x662232c02d03cd 0x43c0458099034e)) (q (w 0x113a0ccc373001a 0xaaa225c44b0512 0x6661b781830332 0x4fc1dfc39d077d) (w 0xbb40cc81e688cf 0x5740c182a705d6 0xdc41b7836d02c6 0xc1c1ac835706aa))) (q (q (w 0x100c200419983da 0x1162235c3bb08d3 0xdc41b681ed0332 0x11660ba82168333) (w 0xa9c0cd82eb03ca 0xe0c1b8836f06da 0x11b61838355070e 0x7aa237c27304fd)) (q (w 0xe1c21144718392 0x11d601681ea88e7 0x57223bc37106da 0x60c22e82038406) (w 0xdbc23b82eb054e 0xffa22ec30706aa 0x11e6028847788c2 0x100c1ee447b8656)))) (q (q (q (w 0x17419582670802 0x11f6229843501ca 0xc9a23fc05d04cd 0x3c17c44818512) (w 0xdc41b681c903d6 0x121623083da8907 0x10041cb83dd08fd 0xd3c220447f8902)) (q (w 0xcaa224c4810892 0x1124229843501ca 0x1441d0839f07fe 0x3a423d443580ba) (w 0x10d4228841300c2 0x7ac08680210062 0x9cc17582ed054a 0x11b423981870906))) (q (q (w 0xdcc1b8836d08ba 0xd641c2838305f6 0x102c1ed44138332 0x112622f83fe886b) (w 0x10a4144848104f2 0xbec212842d08a3 0x5a40af83850706 0x5740c182a704de)) (q (w 0x114e1aa836f02c6 0x1da22ec07f01b9 0xdb407080dd00fe 0x114c209446d86e6) (w 0x1d20ccc3070332 0xa1413f80810186 0x66420f441382ca 0xdbc1b684128333))))) (q (q (q (q (w 0x114e0c382228827 0x11ce19484770099 0xdc423bc0130449 0x3141a7843c88f7) (w 0xdb417c847b088e 0x110c0e4819906ae 0x55c0c4443d8332 0xb40068217044a)) (q (w 0xdb41b881eb03ca 0x5d40d3815c842f 0x5a40f282170336 0x110c21e827505d6) (w 0xdc41b7836d0332 0xc1c1ab83870706 0x85e06180dc8333 0xfaa1cec39d0751))) (q (q (w 0x55415883c507fa 0xfae06080dc878b 0x88c1fec2eb054d 0xd541b8836f030e) (w 0x11420a443d86ae 0x7bc131804f0276 0xe841dd83dd0846 0xffc200839f072e)) (q (w 0xcc02a842d0652 0x12406e80e301f6 0x54039809900ea 0x5ec0bc80110016) (w 0xa1417c82870102 0x5740b2841304fe 0xdb413982a70306 0xe0c17d837306de)))) (q (q (q (w 0xd641ab8389070e 0x2e1aa8309060e 0x11601580c308d9 0x10c2024c00b0849) (w 0x103a022c411008a 0x11b4015800d021e 0xd3c20c83730186 0x39421e804506b2)) (q (w 0x10b2015c00b01d2 0xae01580998706 0x66c0ce847f08f9 0xe141c1837106de) (w 0x3ec0af845081f7 0xbe4236826f054a 0x3140878015001a 0xe1417d837306da))) (q (q (w 0x9402240fb86b2 0x4ec07e804d0052 0x3ec20d834f00ba 0xe7c1cb83a10776) (w 0x7bc19583ff0802 0x10f417d802b0132 0x11ca015c0490016 0x15c21980e50052)) (q (w 0xf4006841708da 0x10e4062810f006e 0x113c2258445069e 0xbec1b9802b089a) (w 0xd641c383850706 0x1082005c00b087a 0x174027402b869e 0x874027403d8076)))))) (q (q (q (q (q (w 0xe5c1d083dd04c6 0xc9c1ff8401073e 0x10fc14481ef00ba 0x10e421d8441086e) (w 0x9cc176810d0056 0xdcc1b7800b0552 0xe1c1c2838305f6 0x10f41aa819906b2)) (q (w 0x2e1c4841d084e 0xeba022c03b009d 0x34418940498812 0x5bc0d2815c80af) (w 0x16c01180508133 0x25c04d836481f7 0x66615982d881fb 0xf82152c0ef00e5))) (q (q (w 0xd561de82ed87c6 0xf5a1abc3970765 0x5a40cd43598816 0xda404f814c872f) (w 0x3d4152439f8252 0x9040c08226854b 0x80e0fd82028743 0x3721d7c1a302b9)) (q (w 0x100c1e843238646 0x102c1e743b38746 0xef6120815c8777 0x1ca1cdc39b074d) (w 0xf0c0aa43a78102 0x1b41ca83ac8787 0xd561aa813c872b 0xb7a1d6c2730551)))) (q (q (q (w 0x20416f40998132 0x1f61be837300fa 0xb7416d81770539 0x5d40bc82de87a3) (w 0xe661cc83f287af 0x103e20f81ef0859 0x5f60d5828d02f9 0x25e04b80a10555)) (q (w 0x522208c1930589 0x23c046811d012a 0x1072047c37906da 0x572072c41901ca) (w 0xacc1b1411d8356 0xc5c18a82768293 0xef611e83bc8827 0x71c11444178446))) (q (q (w 0xc3a218c08b0086 0xfc112443383aa 0xef221cc245086f 0x354187443b82c6) (w 0x9fa06ac36906c6 0x7dc0ae443d82ca 0x10fe0f581e702c6 0xe5a220c1c50451)) (q (w 0x6a41d7439785a2 0xebe00682248353 0xb6416e80850539 0xa76106815c810b) (w 0xc42221c1cf02b9 0x1116199833901a2 0x89c223c0150445 0x113600a82268897))))) (q (q (q (q (w 0xa6a008c01103c9 0xa6e1998337010e 0x66a227c0750501 0x382228c2cb035e) (w 0x7541b1446d8182 0xd561aa826288e7 0xbc21fbc3e307ed 0x704112847b83ae)) (q (w 0x11fe11d836688fb 0x120e1998087066d 0xdfc0f5817103cd 0xd9c217448786f2) (w 0xeb616683ac8913 0x4061c0810106c9 0xece02683b303bd 0xbd40f381d50625))) (q (q (w 0x1214131448b86e2 0xdc115848d809a 0x71412b84410446 0x8a40c68224891f) (w 0x124e012804c8923 0x9da24ac0c105f1 0xa0a24bc31d0642 0xc9a24cc17702de)) (q (w 0x114224dc28705f6 0x1940a5445184aa 0x127618b833480cb 0xe0214ec2070539) (w 0x5a40f5449f826e 0x2c17a44a184b6 0x38c19544a386da 0x129e060841a894b)))) (q (q (q (w 0x12a61a5834f0946 0xf82255c2b9054d 0x2dc17a43f787ee 0x12b619580d705f6) (w 0x77a257c10f0835 0x12ce02684b1843e 0xf0420583a9079e 0xf3e01483e507b6)) (q (w 0x103225ac0590829 0xa8c08944b780b6 0xdfc1bb80c505f2 0x106c12c802a8227) (w 0xd04210402b8226 0x10bc25cc2590227 0xbd425ec3070977 0xae1bb802b0026))) (q (q (w 0x108a25fc2590841 0xd0c20d44c184aa 0x13161a7841a8987 0x10bc263c1250829) (w 0x1224264c2310466 0x98a244c22b0462 0x12d413143cf879e 0x1336115823f0997)) (q (w 0xc740ea803103cd 0xbe017840c899f 0xac26780c305e9 0xd0421744cf863a) (w 0x79a269c38309a3 0x135e17a84d5801e 0x136618e830303f2 0xcb226dc30709a1))))))) (q (q (q (q (q (q (w 0x10a414482790892 0x10d41d84449884a 0x8c02d80d704c6 0x1124159842f0462) (w 0x2dc18e81eb02be 0x7ec206800f01ce 0x9bc17a841903da 0x7ae18e84db05e2)) (q (w 0x13520fdc1330701 0x10b426d82f503d6 0xac21084cf09b2 0x3c21f41eb863a) (w 0x136c17a81eb0846 0x1084015815b063a 0x16c24483ce801f 0x82c20684c509a6))) (q (q (w 0xa6a0f5c30303da 0xb5c19943b189a6 0x7ac1d882d78716 0x10641818315083e) (w 0x81c228829a83d7 0x30c0f54207871a 0xc0c17a82070846 0xac0b5819b062a)) (q (w 0x46420d41eb859e 0x3142624119883a 0xec626d82f5040f 0x14c0ef821b04c1) (w 0xfd41d283d307be 0x10a414482d307e6 0x109415780290366 0xec418f8419033a)))) (q (q (q (w 0x5ac0cd841f081e 0x7ac21682cf0056 0x7ac0d8842283d7 0xb3c007816b0336) (w 0x53a007c4210056 0xc7426b41eb854a 0x1334242804c8437 0xc5420c840f0052)) (q (w 0x107c00982f5063e 0x105421180590436 0xfc11b81d303ae 0x3c1148223006e) (w 0x44c217400f8056 0xbc41d2c3070437 0xbdc10384208763 0x81e00782a1074a))) (q (q (w 0x81a1dbc3c1076d 0x66a007c00f030e 0x17420e4207833a 0x46609a811887a7) (w 0xfce16983f704c1 0x2c416f8087029d 0x21e1bc837506da 0x7921fac4b100a5)) (q (w 0x9cc1d843f782d2 0x11f21d8c00f0636 0xc6c17c83b10026 0x3e015800f04e6) (w 0x1072015c16b0335 0xec602e816b826a 0x10d60ae82b909a1 0x314045443f801e))))) (q (q (q (q (w 0xe340ff829a8893 0xe340ff826888a3 0xe36072832883ff 0x88a242c0c10831) (w 0x63c21f842104b2 0x3e007815d032a 0x13221fc1c302b9 0x72c21044b18052)) (q (w 0x133e167802a899b 0x15402e814d0839 0x1ca26ac37f06e2 0x117623680c108ba) (w 0x7aa26bc28904f1 0x16c20e840d016a 0xbca0f5c05500ba 0x1fc19c44d9802e))) (q (q (w 0x22a149c2930502 0x70c21a44dd8212 0x3e00784cd001e 0x10d6145838b0665) (w 0x394073806b0819 0x60c153406b8832 0xe0c1808362899b 0x22c037807689bf)) (q (w 0xcbc198849f01be 0x30c01882f503ce 0x40407e808a80ef 0xd0421783830602) (w 0x12da061c1830556 0x3c06140df805a 0x40609b846c8187 0x30e0ae82cf0185)))) (q (q (q (w 0x106424780230819 0x1dc02c81ed040a 0xb3c155800d03ce 0x6141118243082a) (w 0x3c06184210922 0x8e4089402382ba 0xc040d4842f03fe 0x574011842308a2)) (q (w 0x69c015402384b6 0x1de0ae82cf0306 0x6141118191099d 0x60c01540c38842) (w 0x7fe0ae82cf0352 0x12e4011c02300ed 0xaac081808a80ef 0xd9417a818d012e))) (q (q (w 0x1dc217830109be 0x3c011837106f6 0x69c0cd402382ba 0xc4a03bc27902be) (w 0x4c04582f500e2 0xd0421084910086 0x3c16781830556 0x5520d3c35102ba)) (q (w 0x8c0d3432f8792 0xbe40668312834f 0x4cc1c6431385e2 0xbd41c0849f05f6) (w 0xb3c14f80c50946 0xfa420583ff098a 0xa9c13780770663 0x57400782cf0306)))))) (q (q (q (q (q (w 0x8c2168289085a 0x69c21784250852 0xe360c2841680ef 0x10bc1c680770841) (w 0xf1203bc15d034e 0x39409d41a78126 0xbd40818364878b 0x8ac12684ca8207)) (q (w 0xfa602c82628793 0xda409284c90995 0x100420183dd0792 0x131408182fb064e) (w 0xdc414481830556 0x103c1a0842f06f6 0x96c2168429084a 0x57401180770982))) (q (q (w 0x8e03b84bf001e 0x1cc224830505e9 0xb6416e8297012a 0xb1c0c181a50556) (w 0x574007838b00ef 0xb420641038046 0x7b40fa81e7005b 0x105400e848a8793)) (q (w 0xe401080c50032 0x13c028841b006e 0xf941e083a9007a 0x107402e83c904c6) (w 0x69426780850726 0xb1c0ae800f0306 0x40c21683510046 0x21200cc4230462)))) (q (q (q (w 0x40c00c8391036a 0x8c163815d001e 0xb6414b80728033 0x6340c880cb012e) (w 0xc0426f82f506ca 0x21200ec385058e 0xe1400e803d834a 0x5740078019085e)) (q (w 0xbd200cc023058e 0xdc403b401d817a 0x3c0ae80230032 0x2f607683ea80ef) (w 0xec01c84c70835 0xdc403b803c8207 0xb1c0ae800f0032 0x25416e40198046))) (q (q (w 0xe0408481910116 0x96401ec4910446 0xb1c0c282ab0716 0x22c038848a80ef) (w 0x1dc0218013001a 0xaac248803d071a 0x61401182c7001e 0x133c00c842102ba)) (q (w 0x10840c282230322 0x108412c815d0032 0x127c20c40198032 0x2d420e40238836) (w 0x3fc262403d80ba 0x1344181807786ca 0x134c167800f0702 0x25600c830305ea))))) (q (q (q (q (w 0x6d60c380130451 0xaac114810b0985 0x6d60da84208217 0x6418182f5012a) (w 0x1cc09184c4812b 0xd940e980cb0906 0x3c1a0842f09be 0xdc400c830305ea)) (q (w 0x240ec4297812a 0x25414b84be8013 0xa5e26d8018812b 0x1082181c1b30109) (w 0x640eb829708a6 0xe360d88268852f 0x7621c8c3c50839 0x1dc217401f803e))) (q (q (w 0xa5c17a800f0682 0xbd40da82cf0702 0x1741e74077852e 0x6d42548418836b) (w 0xe2420e83870846 0x8ac00441b5883e 0xe1c211840f036a 0x6417a8341085e)) (q (w 0x6426d8077012a 0x6d426484c48013 0x10bc1c3836b0846 0x7b40ea81d30682) (w 0x1dc00c800f0012 0x109426b84288013 0x394074802e836b 0xcc40da402f883a)))) (q (q (q (w 0xa2400481e502be 0x10b403b83850852 0xbc41378425012a 0x641a0842f060e) (w 0xcb4235813a83b3 0x103408a80e900c2 0x7b40e9820306d6 0x108c20e828903b2)) (q (w 0xc1c1c383890852 0x241a0842f070a 0x10b400c815b001e 0x2603b8425012a) (w 0x42a0ecc23708a5 0xbd41b7800f030e 0x1de03b80090842 0x1dc217823d08a5))) (q (q (w 0x1de00c80090842 0x6403b81d708a5 0xd8a004c0090842 0xd8c2174077848e) (w 0x1062085c22b0462 0xd3c25342478052 0x105402c83cf0832 0x10bc1b1822b0496)) (q (w 0x1084211840f0682 0xdc417a825904aa 0x3c00c80950012 0x2ac0394095883e) (w 0x2425e8094852f 0x1bc1e840198032 0x62037c1eb007a 0x9b2004c00904b6)))))))) (q (q (q (q (q (q (q (w 0xdb41bb826b03a6 0xdb403b84d08033 0x7642108009001e 0x123204ac00906ee) (w 0x40c115841500b2 0x10bc1b283630496 0xc7c20c80290682 0xc5404a8423081e)) (q (w 0x241b6831d083e 0xd4c24041d9801e 0x9841f083e3080a 0x133c217819d07e6) (w 0x114c0c3822b047a 0xddc21284290512 0x254211840f085a 0x1084004831d062a))) (q (q (w 0xdb4007830303b2 0x256004831506ea 0x133c0c8836309a1 0x2540ae80c30306) (w 0xc741b68377001e 0xe940ae40958012 0x44a061c183030e 0x7ae21781d9830e)) (q (w 0x30c1534303860e 0xdd4007809505ca 0x60c0ae40098012 0xc6c18182f0812b) (w 0xb340078273054e 0xe141b440c38012 0xa9c061809485cb 0x3c0048273059a)))) (q (q (q (w 0xe8204ac43f0013 0x95c22040c384b2 0xcc612d83968607 0x10d21b5c31f0929) (w 0xc842504397862e 0x40618f81008643 0x127a0bec16502f9 0x96422943a1863e)) (q (w 0xe7e1c4839e874b 0x1b2149c3170525 0xf1c0aa406d8756 0xea620483e682ab) (w 0x5521d5c4090795 0xf64197415587de 0xf061c3847e865f 0x7fe04a815b03fd))) (q (q (w 0x9540ff81c90011 0x240c1843e83ff 0xb340078273054e 0xd2c21041ff83fe) (w 0xf1e0ff83c5884e 0x11f41e4c01305f1 0x9d40ae83c70382 0xec24943cb83fe)) (q (w 0x19e02a8067081a 0x9d41e7c4d905e1 0x8e40c0822287a3 0xf2c1e382398396) (w 0x68c0c0802a8797 0xf660ea838c8347 0x35c1da839b0925 0x103417b8027016e))))) (q (q (q (q (w 0x154035820903aa 0x9d40d8801904d2 0x10b418e841f06da 0x89401b81ff062a) (w 0xf1c0ae82370382 0x661e5831f0832 0x12c20d8c01305ed 0xe6e20a81d58072)) (q (w 0xc7400c81a3078d 0x11ea00cc3cb06ea 0x95400c41a3839e 0xed60c4819a8033) (w 0xb0a1e3c2370789 0x27e16c82df013e 0x3a409d846300cd 0x1540a1841d0262))) (q (q (w 0x106c16081af04d6 0x45407f80a10196 0xd04217807706ce 0xa7420f840d085a) (w 0xf1c1c681f70412 0xb441c081ff02ba 0x19e00c831b05ea 0xbd403384770841)) (q (w 0xc6c0ff815d078e 0x5741e383d90032 0x7341c6401983fe 0x7fc0ae83c70032) (w 0xe1c19f842e8033 0x95400c81ff084e 0x19e1a584268033 0x11ac196407783fe)))) (q (q (q (w 0xb640528287027e 0x2d416f414385ba 0x3d40778296835f 0xb620fbc14b029a) (w 0x4d412341ff8936 0xa5e0dd81de8413 0x106a11cc2530471 0x8e421042c3869a)) (q (w 0x108200cc01900ee 0x10ac11b8077868e 0x10aa11bc01902ba 0xf1e00c8239868e) (w 0x3c607880f700e5 0x1ca07bc2370719 0xd9c068838d8106 0xe7e1cf814b029a))) (q (q (w 0xab41e5c09b0589 0x94c07b43d9854e 0x79e1d781e681ef 0xe1c129c33d085d) (w 0x108400c842b01ee 0xd1421340f7878e 0xf860e683a5075f 0x5741e3842101ee)) (q (w 0x3de00c842b046e 0xe0211bc12b008d 0xf621e3c255059e 0xdc25843d9830e) (w 0xa3c0db82d887c7 0xda4184812f00e6 0x8ac16482bd0216 0xd52085c233082a)))))) (q (q (q (q (q (w 0x49c20e81b780be 0xa3c052809d00e6 0x45416c82dd082a 0xd8c1b28191049a) (w 0x522164c2bd0592 0x9cc17580850322 0x13241b443e7858e 0x9340ae43ef8456)) (q (w 0x4ac126c3690496 0x16402e8415083a 0x40c12684148803 0x6fc00f40398072) (w 0x74c239401f860e 0x2b60568072849b 0x7a2030c0610819 0xe1412940118022))) (q (q (w 0x1026095841c8807 0x102e0b9816f05b1 0xb6e16e817705b5 0x11ba20bc13f0839) (w 0xe4c0d74435859a 0x11061c983d2835f 0x112618d82730625 0xf4a228c273054d)) (q (w 0x31c17f44538712 0x6fc17842ff865a 0xc9a231c31d060e 0x6f40ee42ff85fe) (w 0x240b68154837b 0x7740de81bb079a 0x70400441558856 0x2bc03941bd82ba)))) (q (q (q (w 0x71c11140af824e 0xe141638198879b 0xb540c581a68333 0x79a0c5c28905a6) (w 0x69e12b81c5063a 0x22056c28f0159 0x7920f3c44902b2 0x240b3843502f2)) (q (w 0x35c17181de82cf 0xf941ed83b70776 0x1740a1819d04ce 0x107407284190052) (w 0xacc1c08133026e 0x106c19e842f070a 0x50e1a284270692 0x50a169c38903f5))) (q (q (w 0x50e1a28427058e 0xb120dcc1b90331 0xab4007809b02ae 0xb16166827308a2) (w 0xb8e14281730501 0xd7e17a835f021d 0xfa208bc117036d 0x1060208415046a)) (q (w 0xe1415983fd0291 0x54c17f41b7858e 0xe541f683fb0562 0xcb4049807b018e) (w 0xe6423482d50902 0x9841f983df07ba 0x5e40cc407b8512 0x39c06b409382ea))))) (q (q (q (q (w 0x2ee05d82f2818f 0xbda0a9c31b0869 0x5bc00842a38546 0xac61d0841a82df) (w 0x1ca16ac0e307d5 0x8fc0ae41238246 0x6541e5423f8486 0xe0217bc2a7055a)) (q (w 0x113a166c317059a 0xdcc149833901b2 0xa061be83790502 0x572149c2b5054d) (w 0x115a0fcc20103f2 0xda215ac1d30322 0xab204bc2bb012e 0x25e1c0809709ba))) (q (q (w 0x89a0c2c1850955 0x5dc2224097812e 0x4bc1b4439582b2 0x18420e43998576) (w 0x5640ad80f680c3 0x4b409780728797 0x8cc1cc8414825b 0x5cc0f2412f8456)) (q (w 0x22408643998012 0x71412b83988113 0x3c1de84de8733 0xd9c096841487bf) (w 0x10721f4c22b0466 0x1cc20a812900be 0xbd202fc0cf025a 0x63c11140138026)))) (q (q (q (w 0x90426f418f832a 0x95c0c781f8832b 0x304191418f838a 0x63c0ca4223826e) (w 0x3cc030418f83f2 0xf4a030c07301e2 0xadc1c640f1871e 0x65616382d905be)) (q (w 0x137c1b28125049d 0x48a092c3010706 0xaf426f40cf819e 0x48e0e083bd02ba) (w 0x95e13982810599 0x112c145827d05ed 0x112a140c4cf0336 0xb3c14042c785ee))) (q (q (w 0x90c25a4281830e 0xdc02742438896 0x7740dd8229059b 0xf6c1ce83bb05ef) (w 0x572191c26307ca 0x16c206820b0486 0x66c0af81710646 0xaa121c41f03da)) (q (w 0xe921c6c19b02e2 0x94c21543eb839a 0x9040c083cc87db 0x61c121424183f2) (w 0x6042254243859e 0x82c1de815d079b 0x90c1d743fb8422 0xf8410a42438856))))))) (q (q (q (q (q (q (w 0xfec1218175056a 0x108c11c84210482 0xbda10ac3ed0856 0x94a120c19b02be) (w 0x5a400842438706 0x564185829a8023 0x7c402d826285ef 0x38c07c841687c3)) (q (w 0xff615d836487f7 0xfda02fc06100be 0x105e20f8061838e 0xe92224c3bd0895) (w 0x11140e8c1d703a2 0x59422482810666 0x75e0c382d10336 0xa0620c802900a1))) (q (q (w 0xce403f80d900e9 0x36616884990522 0x75c06c844907d9 0x76c16881870702) (w 0x85411c8421082e 0x8a206cc42b075e 0x42604581c70212 0xd740e3c1770665)) (q (w 0x4220ebc097077a 0xa9c15683810136 0x7a220bc2cf030e 0x105c1d740df81be) (w 0x105e2158421083e 0x112c199835d0889 0xac0cd815902e6 0xb3c13b8187054e)))) (q (q (q (w 0x5740e882d686bb 0x75c0c983950822 0xa9c156809b06ba 0xebc13b82cf030e) (w 0x36413b841703b6 0x85421582390842 0x7460c382c681b3 0x366215824301b1)) (q (w 0xcea032c0650735 0x94409081950622 0x5c087836107b2 0x112c04580430452) (w 0x66c0ab815902e6 0xab4153809b0056 0x41c1b34017830e 0xef40ae82270616))) (q (q (w 0x7441a4841b035a 0x64c156836d0856 0xdd42098187054e 0xdd41b680170366) (w 0x104c18c831706f2 0x85406c83470842 0xebc21540178856 0x840284017802e)) (q (w 0x106c01d805281b3 0xf541048133073a 0x57c02e81dd083a 0xae406a40538336) (w 0x1dc215410782ba 0x48619e842a80ef 0xad41d281cd020d 0xef404b410782ea))))) (q (q (q (q (w 0xcc40cd827702c6 0xef2099c187059e 0x18413b809702de 0x4842178133020e) (w 0xfaa083c187059e 0x8fc25a413383a6 0x57c0b283230896 0xe920b7c41f0336)) (q (w 0x61c1de8175889a 0x10bc0b78193835a 0xb3c0c3840f0242 0xc8a0b7c423002e) (w 0x6740cd815f00b2 0xabc12283f3082a 0x9dc14482a7012e 0x484217816f084a))) (q (q (w 0x10a4083841f081e 0x61c00b842d0846 0x116204bc2cf00ee 0x1840d281330406) (w 0x422030c1870662 0xadc1678381030e 0x18413b82a7055a 0xb3c03b8187002e)) (q (w 0x103c0a14061812e 0x108c04b8061083e 0x1862158017085a 0x7a204bc0d90641) (w 0xb60f681f5005a 0x41e16781830525 0xa9c156809b0861 0x5d204dc2cf030e)))) (q (q (q (w 0xef41294109830e 0x61c0cd81650212 0xb3c21583470842 0xcf40c9842e8243) (w 0x10ac09083470842 0xd6c20181d08243 0x61c153842b0212 0x9dc1a38421059e)) (q (w 0x18621580610242 0x20402e816b00e9 0x1d6168828504fe 0x66c0c0820301bd) (w 0xeba040c05b081a 0x1ca030c42b00c2 0x2a405740df824e 0x1082057c14f0296))) (q (q (w 0x37a04dc3470136 0x26c21540df8252 0x2ba04dc061092e 0x1a61bc836d00d2) (w 0x3bc06f83fd00e5 0x2be1b6806901ea 0xeba07ac11f0219 0xd9a04dc42b0136)) (q (w 0x48620a82450256 0x38c07280690819 0x21e04380de824f 0x7da06fc4090829) (w 0xf4c1bc836d010e 0xdd40c98240810f 0x26c207841f00c2 0xcf42178423002e)))))) (q (q (q (q (q (w 0x109c1a38421030e 0xf941ce842b068a 0x52a094c3db0776 0x2bc08f82fb094a) (w 0x16c206805d083a 0xf74234812900aa 0x1841bc836d085a 0x108c00b809b081e)) (q (w 0xd2420d833d085e 0x4a62158345084e 0x8f403480d1061d 0x103420e8109015e) (w 0x4a4131805b00ba 0x5c04d840f00c2 0x108419e842f0846 0x10ac1a28427068e))) (q (q (w 0x106c0218302802f 0x1861a084210686 0x9040c881ad0379 0x1a60c382cf0212) (w 0x17420e838f03f5 0x61c030841f00d2 0xd0c1a0841b0842 0xf941ed839d0776)) (q (w 0x5c167842f0846 0x1a60b1800880c3 0x25204dc1650129 0x60c04d81530522) (w 0x6c20a4095858a 0x15407c8059006a 0xf4c057c0030422 0x3c41c040d1881a)))) (q (q (q (w 0xac057840c81e3 0x61c02d8303083a 0x106c210804100ba 0x67404a83430682) (w 0xb3c030826304c2 0x18621780170846 0x25613a81c905e1 0x2be1c083a10231)) (q (w 0x16c00882050819 0x3c61d880f08233 0x184094c33f084d 0xf3a030c42d085e) (w 0xcca0a1c30104e6 0xc041c1818f0732 0x3fc0e482f4829f 0xb3c1c0830106ca))) (q (q (w 0x3640f440ff8706 0x3fc007820102c6 0x106c169841d00ba 0xb3c0a78421069e) (w 0xa402e84b281ff 0xb4c1d0841d0832 0x71a0a7c34f0836 0xb3c0848241056a)) (q (w 0x16c068416b830e 0x53c21083df02d6 0xe741dd80ff083e 0xb3c18083e507b6) (w 0x120c02f40d18706 0x14a02fc383066e 0x57421081bb0306 0x82c20f83df0012))))) (q (q (q (q (w 0x103402f82050422 0x98c130805b033a 0xe0c167838101a2 0x72404b40538602) (w 0x108c08c83e5073a 0x1840298301012a 0x17e2118017085a 0x17c13181190129)) (q (w 0x10b403080530602 0xa0202fc423002e 0x109c1a6841b0742 0xb441f2839d00a6) (w 0xb4c1e940958706 0x2541a6841b012f 0xf44029842705a2 0x19a04ac0530602))) (q (q (w 0x48409c40d180a6 0x25c068842100b2 0xe0c168838101e2 0xf4404a82630602) (w 0xc04029805f083e 0x5c211842d00c2 0x2040ce826080a7 0x4a40c382c480bf)) (q (w 0x5c21784d10842 0x56401f825080c3 0x241d2822902ae 0x108409481c5030e) (w 0x20600b842f0682 0x67c0cd815f02a9 0xd4c17e83f3033a 0xf741dd84690902)))) (q (q (q (w 0x61c167828907b6 0x72c11440958842 0xd0c20d80950082 0x109421482e1030e) (w 0x107c1a081290842 0x108c21780610102 0x59a020c053002e 0x39425640618392)) (q (w 0x11a41a6841b05a6 0x10641f283dd076e 0x25402f8262812b 0x71419080210062) (w 0x184213834b0842 0x104029842302d2 0x53a018c2d1002e 0xe741dd83cf0016))) (q (q (w 0x107c16883e507b6 0x133202fc273053e 0x1d40b2809b001e 0x98c1e7800b0702) (w 0xb4414f827300be 0x5dc0cd405f80ce 0x6140de816502a6 0x1d61688273030e)) (q (w 0x25617d80e50655 0x3141af82f5026e 0xb4c1ee8469044a 0x10c0e5834d0836) (w 0x109c1a6841b05a2 0x10c114409b80ea 0x16421c841481a3 0x3fe13180f18396))))))))) (q (q (q (q (q (q (q (q (w 0xc402f84210136 0x5c02080530846 0x39401782228063 0xcb420d80e305a6) (w 0xbe1ee8469069e 0x98c02fc0970989 0x1094144802f012f 0xb3c033409b8852)) (q (w 0x1ea04dc09b0233 0xa7c0c3815f040e 0xbc41378275036a 0x117c234848105f6) (w 0x10a417083db07ba 0xd4407f807b884a 0x2a41524121838a 0x47c0a5814d0153))) (q (q (w 0x16c02e840d083a 0x106c176826300aa 0xbec240834d080a 0xb3c213827505e2) (w 0x714090837d06de 0x1094214809b0842 0x128c01082968137 0x38c07280c101ba)) (q (w 0xcb420d83730712 0x11a41a5834f029e 0xf6c1ee839d0776 0xa2404b812187ca) (w 0x26c20f8429084a 0x72c03d40978232 0x25c210835101fe 0x30412381de80f7)))) (q (q (q (w 0xbec17882f30376 0x11a41a684810836 0x3fc1ed83dd0776 0x1ec167842704ea) (w 0x26c20f80970842 0x14c0208031084a 0xc621480170846 0x1060e4806903c9)) (q (w 0x14e0c381cb01a1 0xd0c1a0841b0842 0x10bc0948017085e 0xa8405d807280d3) (w 0xd3c20d81250576 0x5dc0cd81870842 0xbdc14d815702e6 0xccc24182cf0286))) (q (q (w 0x5c03483010706 0x1ee216803103da 0xd9a008c1ed0021 0x108420d83bd019e) (w 0xcdc148834b069a 0x7b41c184830666 0x5c03483010062 0xf4403d8427085a)) (q (w 0x10b4034830100f6 0x40b0407b802e 0x724232400184f6 0xc9420781f5081a) (w 0x10ec0d3409783da 0x25c03d409b88aa 0xc600b84230062 0x60c00481e30335))))) (q (q (q (q (w 0x7e410081a50252 0x734004407b8596 0x10d4083816502ba 0x6bc1e9409784e6) (w 0xcfc04b84268177 0xc400b828b012f 0x69408e40d1885e 0x61c099838d01ff)) (q (w 0xcfc1a084270842 0xb2c00b807b01a2 0x4a203dc42f0062 0x10bc00b80d18082) (w 0xa2c12b411d80f6 0x60c26741258716 0xc140ca413382ae 0x4e61c583330672))) (q (q (w 0x4e414a81bd0225 0x4a40d981250266 0xc400b807b023a 0x107203dc42d085e) (w 0x29408a814106aa 0xaf402d82dd06ca 0x8140fc840d034a 0x44e0f6838b0596)) (q (w 0x476164813307a1 0xacc049824d02b9 0x107423383e48127 0x38c0a2805b07c2) (w 0x84419a80a5081a 0xe2c165829507ae 0x127404182de824b 0x32c13a80730516)))) (q (q (q (w 0xd9c17a82f1057e 0x5740e981cd049a 0x44c0f6811d0126 0xc04165838b0702) (w 0x44c20f81250366 0xb2c1c583810602 0x10404d83c48107 0x5240e780088137)) (q (w 0x62409182f08227 0xac0ae811304ea 0xc041c582cb023a 0x44c13a81a28247) (w 0x69416b815d09be 0xe2c1998295072e 0x26c09141138602 0xe2c1998295072e))) (q (q (w 0x26e04181130602 0x27616e809d06c9 0x57406482bd00e6 0x10413a846305e6) (w 0xe5c24183370596 0xc041c58333052a 0xafc04e40418226 0x7c420680f300e6)) (q (w 0x44c04d8041083e 0xc0404183370906 0x108c216838b00f6 0x10601882cb002e) (w 0x1ee0ae81bf0011 0x10ba041c0c70831 0xc940e681e70252 0x84c14680968137)))))) (q (q (q (q (q (w 0x10bc01880170136 0x25e02083250102 0x25c1c681eb0251 0x20421780310596) (w 0x25e25884188103 0x20601881b30101 0x26e0ab81630769 0x10fa04ec0d1085d)) (q (w 0x31e0048273020e 0x6cc06381d9099d 0x34610480508193 0x25617a80e10129) (w 0x32621780c90251 0x108401d80290045 0x66c0c3804f00a2 0x1064057813c8047))) (q (q (w 0x78404c8029014a 0x564165815f02e6 0x2bc0118128815f 0xb2c1c080d1083a) (w 0xe741df81ab085e 0x98c1ed83bb07ca 0x9cc146843c815f 0x7640cd40e18596)) (q (w 0x372091c42f020f 0x15e06082f500ae 0x15c03c80c50129 0x840dd84c3064a) (w 0x48c0af81e103ba 0x56421782cb01c2 0xed202bc3bb0356 0x15c09440798396)))) (q (q (q (w 0x11a405783730726 0x10bc13183db07ba 0x324192840f083e 0xf404c4057813a) (w 0x564165810702e6 0x1e4189403d8356 0xf404f827502e6 0x16c206800302fa)) (q (w 0x5640ab842f0596 0x32402b84410356 0x5c2118081013a 0xe02083250062) (w 0xf941ce80d908e1 0x57201ec02d04c6 0x15e15e827508c6 0xf40b48085001e))) (q (q (w 0xf61c283250596 0x8406d80830819 0x2dc1fb83210406 0x118c1db82f504ea) (w 0x1ec1f28307037e 0x6740d2826502ba 0xb2c1c28381007a 0xacc0638084807b)) (q (w 0x47203cc3850596 0xe1416582bd03fe 0x89203dc325081e 0xed40e083bd0026) (w 0xd9a009c15d060e 0x45420a80818496 0x29420d813d022e 0x9d413e82df018a))))) (q (q (q (q (w 0x7740dd82f105ea 0x574183801302be 0x34420e807900f6 0x107c16583850702) (w 0xeec1f2839d077e 0x98c1ee846907b6 0x6cc192803d081e 0xf60e484748027)) (q (w 0xf40b480570109 0x6cc03c83850596 0xed415e8400807b 0x6cc1c282cb01e2) (w 0x21418480ac80af 0xaf408e82d905ba 0x103c0d983850596 0x1054065808080f7))) (q (q (w 0xafc059805900e6 0xbc413e82d905be 0x9d4183838505ea 0x57418381c305e2) (w 0x1e401e805700f6 0x4c02d840d0366 0xed2009c2cb064a 0x7a42438093038a)) (q (w 0x98c1f2839d01b2 0xe141c08163005a 0x4c0d581570596 0xe141658022805b) (w 0x1cc184801c8047 0xb6414182bf00fa 0xb0a00ec385051a 0x7413a82f9018a)))) (q (q (q (w 0xb2c0d583850702 0x8c1da81cb084e 0x98c1f2839d02ae 0xc9420780130356) (w 0x76165802d083e 0x394011c34d0561 0x26421380a5027e 0x107400e81730332)) (q (w 0xf941df839d01a2 0xb420f840f04c6 0xb2c1c28381064a 0x7600981ab02b2) (w 0xed405a82b305b5 0xb2c02e80f1083a 0xb60d58157070a 0x7401681730175))) (q (q (w 0x10400180130356 0x5c21180310596 0x51c06980348007 0x38c073840d00ca) (w 0x5e40bd8073065a 0xb6405880ab050e 0x634221401385b6 0xb9c1778363054e)) (q (w 0xdd41b68009001e 0x10640738126801f 0x108401483f4803b 0xbb4131802d81e2) (w 0xffc202839d0776 0x106400e832d080e 0xc74207841f063e 0xc6c21284290512))))))) (q (q (q (q (q (q (w 0x392018c315085a 0xe74234832d0026 0x98c21083e507ba 0xb640378187050e) (w 0x3c20581ab0336 0xde41ba836d0566 0x107c18f84190636 0xc54216831d081e)) (q (w 0xba407e808c8027 0xde41b6810f0222 0x45408f8390806b 0xf41f18034807b) (w 0xd341df839d0836 0xc7c20c826307ca 0x10b418e840f083e 0xc40098427062a))) (q (q (w 0x10340d980868027 0xc4009805500b6 0x108c00b800300d2 0x106405e840c8007) (w 0x1354054814a8027 0x103402a837f06e2 0x5e02e841d00b6 0x1da018c4bb0005)) (q (w 0x12c4242403584b2 0x106c0dd821f05ea 0x940094041869e 0x1040ef80210052) (w 0xe74180834f0836 0x98c1ed83bb07ca 0x8416a832a8027 0x12c402682fb0832)))) (q (q (q (w 0xdfc1bb821f0082 0xd3c20d825b083e 0x1ca020c2590842 0x1fc06780eb0112) (w 0x1034060810101ba 0x8401480250832 0xd3c20d804103be 0xeec2348013085a)) (q (w 0xf941ed83dd073a 0x108420f837f04c6 0xddc12d8259006a 0x60c17b824e8027) (w 0x137c15583ad025a 0x1cc15d80fd06ca 0x103419b848301e6 0x7b420781f10602))) (q (q (w 0xdec1bb83710026 0xd412d841f04b2 0x19c21180030062 0x4e00182590842) (w 0x103401080ed042d 0x12c4249804d0832 0x107c18083650206 0x93a012c2b30842)) (q (w 0xbec0a48365025a 0x6641438299064e 0xacc0ab81590356 0x6dc1f384428083) (w 0x6ec110817f054e 0x10b402080090072 0xe741ac8469004a 0x98c1f283db07ba))))) (q (q (q (q (w 0xacc210837f06f6 0xc421180350026 0xdc41bb825b04b2 0xee41fd40398006) (w 0xb7419b8461014a 0x44c1808025081a 0xe40f6840f03e2 0xdec1bb83710566)) (q (w 0x96c20f825906fe 0x108c0018031006a 0xec25740138026 0x19a012c0370206) (w 0xc12c84210026 0x16406f80168027 0xc018801300ba 0x8ac08440038846))) (q (q (w 0x10da009c2590006 0x105412c83ed0396 0x10bc11882350842 0xc6001822b0846) (w 0x106405f81370049 0x13c02280fb0836 0x540068320804b 0x6c0318046806b)) (q (w 0x94027840d0206 0xfbc04582a8804b 0xe1416582b3025e 0x9740f9818a8073) (w 0xe7416680248077 0xc3415f8072804b 0x4b41f4815d05ca 0x1054115828f051a)))) (q (q (q (w 0x1da020c3850466 0x11621583af0026 0xe8420c80290765 0x86410e834f0836) (w 0x3341d3827e809b 0xbe4178816505c6 0x107a027c2730012 0x10840018061009a)) (q (w 0x3642434057808a 0xe741c081c90012 0x10b42148481080e 0xfbc17d83010566) (w 0x13420d841f0912 0x1140018423069e 0x6e2026c4250062 0xbac09680090532))) (q (q (w 0xe4159814905ca 0x2611984150456 0xe621080570099 0x122420c830908b9) (w 0xecc20d80210052 0x107c10c821d069e 0x4bc01c837f04b6 0xc01880450842)) (q (w 0x9420340218846 0x9619783f905fe 0x1094216816d0512 0x8418d8315001e) (w 0xd4411580090852 0x8bc018804505c2 0x10841198415045a 0x212007c4230006)))))) (q (q (q (q (q (w 0x860ae82bd09be 0xe613a84630136 0xac010815b0311 0x3c03340218072) (w 0x46008800f8842 0xae180848307d1 0xac207825b0021 0xc4022842103da)) (q (w 0x46211800f0006 0xfc422f800104f1 0x7cc0f7803b04e2 0x10a4000c34b0512) (w 0xc402282e106a2 0xf0c1d583a9084a 0x108c117822d03e6 0x3fc01c403b8006))) (q (q (w 0x103400f803b0012 0x103c0fa825b0022 0xc4115802b085a 0x10841198415008a) (w 0x3c0f684230006 0xc7418a840e8023 0x114211800f0022 0xf3a007c4210232)) (q (w 0xdb414f82730016 0x3c210804500ce 0x684012400b8062 0x8ac017801184ce) (w 0x8bc02282e106a2 0x10841198415045a 0xdb41b884230006 0x2c212828906de)))) (q (q (q (w 0xe0c21683850852 0x200fc031001e 0x7cc1e183a90756 0x42000c22d045e) (w 0x400f841f0242 0x10a400584250512 0xdbc1c18385085a 0x1054007837106da)) (q (w 0x1084117822d0466 0xd44001822b0846 0x6018804505c2 0xe9401a82750791) (w 0x8ac18e81c5044a 0x412c80450006 0x60422380c28017 0x10c161400f84b2))) (q (q (w 0xc11581cb044a 0x1140188075084e 0x892008c00104b2 0x8ac12c81cb0362) (w 0x11400982750006 0x11e200fc0110002 0x96401140258052 0x1140008013084e)) (q (w 0x394012832a8047 0x10641a6841b05a6 0x4c21382590046 0xbec000800b083e) (w 0x11400f8301085a 0x23c07a40238062 0x9419580e301ca 0xba420c834d0836))))) (q (q (q (q (w 0x109c0118379063e 0x4005841f0026 0x7c180842d05f6 0x89200fc031008a) (w 0x7c1b681cb0792 0xc115801304ea 0x440008259008a 0x33c0508130803f)) (q (w 0xd9c09680f301f2 0xe0c2418337081a 0x7c418a830109be 0x8e20f81ed081e) (w 0xb0406181050585 0xd8c1b382f30142 0xdc04b4025884e 0xe740e5822506d6))) (q (q (w 0xd34240841b080e 0xbec180842d0057 0xdbc1658429004a 0x7c213827506ea) (w 0x4421280230026 0x412c800b083e 0x8ac2118031008a 0x102400b40018006)) (q (w 0x13c160400b80ba 0x12c00a81970146 0x6c0958369008e 0x16c206805d083a) (w 0x105400080550636 0x8ac01884230466 0xeec01640118006 0xcb420383ff073a)))) (q (q (q (w 0x107c2168289003a 0xc7c18e83150832 0x1054005825f0702 0xc00080310466) (w 0xde402f40138846 0x2c00884250026 0x40018233082a 0x114c01884290846)) (q (w 0x1dc21180010062 0x10cc01940118842 0x1400680f901de 0xd9c025804702a2) (w 0x107400d812b016a 0x105402a822b00ba 0x103400184210466 0x4018838500b6))) (q (q (w 0x82002c4230022 0x2411581570216 0x82006c421070a 0x10740d781730082) (w 0x2400683b500ba 0x441c281b3000a 0x108411984150016 0x108c00180010456)) (q (w 0x6c11b40058062 0x8ac02e841d007e 0x103401880550006 0x108c002800100b6) (w 0x108c0008059082a 0xf4c095839e800b 0xdbc02c841500aa 0x4018800506fa)))))))) (q (q (q (q (q (w 0x621180030456 0x106a001c00705b9 0xcfc1a1842700a6 0x10ac21782550436) (w 0xed2002c00104a6 0xacc001400982e2 0xc7c09a83c68007 0x3a4073841d0832)) (q (w 0x83c206820d085a 0x9c1fa400b8032 0xd3c20d83a10832 0x101c1ff839d0776) (w 0x1094144800b065a 0x6a412a83b502a6 0x1421083870796 0x5e40f6842902ae))) (q (q (w 0x7f420f842d02e2 0x64107840d041a 0x108408c800100ee 0x3618e845a8017) (w 0x33c0cd82a106c9 0xccc24183cf02e6 0x4618a8301066e 0x46c03680490171)) (q (w 0x4fc09d8091014e 0x11841ab83b901ae 0x10740ea80290746 0x4e20d825505a6) (w 0x43c1b280150545 0xf405b82fb021a 0x11a41dc80d70652 0xa41d1846106ae)))) (q (q (q (w 0x106420a842103aa 0xde418d84250512 0x44216806b0026 0xd3c20d83a10832) (w 0xb84210800d083e 0x15421480770032 0x9a4124841504da 0x9541e581a90016)) (q (w 0x19c0028001070e 0x2e21081190842 0xb2c0ab80930011 0x9b416580028013) (w 0x1dc00c800b0012 0xe1c12a83cb0352 0x108403380050002 0x28418783c08007))) (q (q (w 0xa7406a82c100e2 0x9a41e6823b070e 0xc11d8109070e 0x9541e581a9000a) (w 0x1c1eb40098002 0x24165800f01ee 0x8ec1c3826b04d2 0xf2c0d480050006)) (q (w 0xf02003c00104aa 0xee4195803d05f6 0x1441d1846108d2 0xe8420c806b004e) (w 0x10b4135805503da 0x103410681fd083e 0x9a40038019041e 0x141c380030476))))) (q (q (w 0x41e581a904aa 0x8ec08484270586 0x412a80050006 0x9417d802a8013) (w 0xb2c21282750852 0x107c004837505a2 0x6410681fd085a 0x7b402a8427000e)) (w 0x8ec134826b0212 0x6a400283870006 0x83cb04aa 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok225078 : (runProg 5 (evenMask 217) (s225078,get4 s225078 0) p225078).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h23 h61 h71 h72 h103 h125
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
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
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u59 := (R u63 (R u61 Z3237 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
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
  have good : Claims4 f s225078 := ⟨⟨⟨⟨⟨(R u1 Z104 1),Z2257,Z3860,(R u1 Z104 1)⟩,⟨(R u82 Z1000 82),Z2642,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1475,Z2992,Z1475,Z1475⟩,⟨(R u103 Z1880 103),(R u127 (R Z3263 u125 125) 127),(R u103 Z1880 103),(R u103 Z1880 103)⟩⟩,⟨⟨Z512,(R Z2298 u47 47),(R (R Z4024 u23 23) u87 87),Z512⟩,⟨(R u82 Z1120 82),Z2732,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1532,(R u127 Z3061 127),Z1532,Z1532⟩,⟨Z2028,Z3460,Z2028,Z2028⟩⟩,⟨⟨Z654,Z2363,Z4063,Z654⟩,⟨Z1274,(R Z2802 u114 114),Z1274,Z1274⟩,⟨Z1634,(R u63 (R u61 Z3127 61) 63),Z1634,Z1634⟩,⟨Z2096,Z3620,Z2096,Z2096⟩⟩,⟨⟨Z796,(R (R Z2456 u47 47) u64 64),Z796,Z796⟩,⟨Z1393,Z2912,Z1393,Z1393⟩,⟨(R (R Z1768 u33 33) u39 39),Z3223,(R (R Z1768 u33 33) u39 39),(R (R Z1768 u33 33) u39 39)⟩,⟨(R (R Z2195 u47 47) u59 59),Z3762,(R (R Z2195 u47 47) u59 59),(R (R Z2195 u47 47) u59 59)⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z440 65) 73),Z2262,Z3866,(R u73 (R u65 Z440 65) 73)⟩,⟨Z1058,Z2652,Z1058,Z1058⟩,⟨Z1487,Z2998,Z1487,Z1487⟩,⟨(R (R Z1903 u69 69) u97 97),(R u127 Z3294 127),(R (R Z1903 u69 69) u97 97),(R (R Z1903 u69 69) u97 97)⟩⟩,⟨⟨(R u15 Z531 15),(R Z2328 u125 125),(R (R Z4030 u23 23) u87 87),(R u15 Z531 15)⟩,⟨(R u72 Z1222 72),(R Z2748 u125 125),(R u72 Z1222 72),(R u72 Z1222 72)⟩,⟨Z1541,(R (R Z3093 u59 59) u64 64),Z1541,Z1541⟩,⟨(R u103 Z2042 103),Z3467,(R u103 Z2042 103),(R u103 Z2042 103)⟩⟩,⟨⟨Z722,Z2371,Z4131,Z722⟩,⟨(R u82 Z1316 82),(R u127 Z2837 127),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1654,(R u63 (R u61 Z3137 61) 63),Z1654,Z1654⟩,⟨(R u73 Z2106 73),Z3639,(R u73 Z2106 73),(R u73 Z2106 73)⟩⟩,⟨⟨(R u72 Z820 72),Z2482,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1413,Z2942,Z1413,Z1413⟩,⟨(R u103 Z1789 103),(R Z3227 u125 125),(R u103 Z1789 103),(R u103 Z1789 103)⟩,⟨Z2221,Z3784,Z2221,Z2221⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z447 65) 73),Z2269,Z3930,(R u73 (R u65 Z447 65) 73)⟩,⟨(R u18 Z1087 18),Z2681,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R Z1497 u125 125),(R Z3016 u114 114),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u98 Z1942 98),(R u127 Z3298 127),(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩,⟨⟨(R u73 Z554 73),Z2332,Z4040,(R u73 Z554 73)⟩,⟨Z1226,(R Z2778 u50 50),Z1226,Z1226⟩,⟨Z1547,Z3113,Z1547,Z1547⟩,⟨(R u103 (R u72 Z2046 72) 103),Z3572,(R u103 (R u72 Z2046 72) 103),(R u103 (R u72 Z2046 72) 103)⟩⟩,⟨⟨(R (R (R u15 (R Z749 u7 7) 15) u31 31) u47 47),Z2381,Z4156,(R (R (R u15 (R Z749 u7 7) 15) u31 31) u47 47)⟩,⟨(R u82 Z1329 82),(R u127 (R u103 Z2849 103) 127),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z1658,Z3177,Z1658,Z1658⟩,⟨(R u98 Z2151 98),Z3719,(R u98 Z2151 98),(R u98 Z2151 98)⟩⟩,⟨⟨(R u82 Z910 82),(R (R (R Z2513 u17 17) u33 33) u50 50),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1433,(R Z2959 u125 125),Z1433,Z1433⟩,⟨(R u98 Z1827 98),(R u127 Z3251 127),(R u98 Z1827 98),(R u98 Z1827 98)⟩,⟨Z2230,Z3826,Z2230,Z2230⟩⟩⟩,⟨⟨⟨(R u73 Z455 73),(R u61 Z2282 61),(R (R Z4017 u23 23) u87 87),(R u73 Z455 73)⟩,⟨(R u82 Z1108 82),Z2692,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1504,(R u127 Z3050 127),Z1504,Z1504⟩,⟨Z1955,Z3335,Z1955,Z1955⟩⟩,⟨⟨(R u15 Z622 15),Z2357,Z4056,(R u15 Z622 15)⟩,⟨(R (R Z1260 u9 9) u17 17),Z2787,(R (R Z1260 u9 9) u17 17),(R (R Z1260 u9 9) u17 17)⟩,⟨(R (R Z1600 u79 79) u87 87),Z3122,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R u72 Z2056 72),Z3614,(R u72 Z2056 72),(R u72 Z2056 72)⟩⟩,⟨⟨(R u15 Z781 15),(R u127 (R u103 Z2422 103) 127),(R u15 Z781 15),(R u15 Z781 15)⟩,⟨Z1372,Z2906,Z1372,Z1372⟩,⟨(R u98 Z1736 98),Z3216,(R u98 Z1736 98),(R u98 Z1736 98)⟩,⟨Z2166,Z3756,Z2166,Z2166⟩⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),(R (R Z2615 u55 55) u59 59),(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨Z1439,(R Z2964 u125 125),Z1439,Z1439⟩,⟨(R u98 Z1839 98),(R u127 Z3259 127),(R u98 Z1839 98),(R u98 Z1839 98)⟩,⟨Z2252,Z3848,Z2252,Z2252⟩⟩⟩⟩,⟨⟨⟨⟨(R u72 Z185 72),Z2258,Z3861,(R u72 Z185 72)⟩,⟨(R u82 Z1007 82),Z2645,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1478,Z2994,Z1478,Z1478⟩,⟨(R u103 Z1881 103),(R u127 Z3291 127),(R u103 Z1881 103),(R u103 Z1881 103)⟩⟩,⟨⟨(R u15 Z518 15),(R Z2323 u125 125),(R (R Z4025 u23 23) u87 87),(R u15 Z518 15)⟩,⟨(R u82 Z1121 82),Z2733,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1535,(R u127 Z3063 127),Z1535,Z1535⟩,⟨(R u103 Z2039 103),Z3463,(R u103 Z2039 103),(R u103 Z2039 103)⟩⟩,⟨⟨(R u73 Z663 73),Z2364,Z4119,(R u73 Z663 73)⟩,⟨(R u73 Z1277 73),(R Z2804 u114 114),(R u73 Z1277 73),(R u73 Z1277 73)⟩,⟨Z1635,(R u63 (R u61 Z3128 61) 63),Z1635,Z1635⟩,⟨(R u73 Z2100 73),Z3632,(R u73 Z2100 73),(R u73 Z2100 73)⟩⟩,⟨⟨(R u72 Z814 72),(R (R Z2458 u47 47) u64 64),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1394,(R u61 Z2931 61),Z1394,Z1394⟩,⟨(R u103 Z1777 103),(R Z3224 u125 125),(R u103 Z1777 103),(R u103 Z1777 103)⟩,⟨Z2198,Z3763,Z2198,Z2198⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z441 65) 73),Z2265,Z3881,(R u73 (R u65 Z441 65) 73)⟩,⟨(R (R (R Z1070 u69 69) u81 81) u87 87),Z2678,(R (R (R Z1070 u69 69) u81 81) u87 87),(R (R (R Z1070 u69 69) u81 81) u87 87)⟩,⟨Z1490,Z3003,Z1490,Z1490⟩,⟨(R u34 Z1922 34),(R u127 Z3295 127),(R u34 Z1922 34),(R u34 Z1922 34)⟩⟩,⟨⟨(R u73 Z541 73),Z2329,(R (R Z4031 u23 23) u87 87),(R u73 Z541 73)⟩,⟨Z1223,(R Z2750 u125 125),Z1223,Z1223⟩,⟨Z1542,(R (R Z3094 u59 59) u64 64),Z1542,Z1542⟩,⟨(R u103 Z2043 103),Z3488,(R u103 Z2043 103),(R u103 Z2043 103)⟩⟩,⟨⟨Z723,Z2374,Z4135,Z723⟩,⟨(R u82 Z1319 82),(R u127 (R u103 Z2840 103) 127),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1655,(R u63 (R u61 Z3138 61) 63),Z1655,Z1655⟩,⟨(R u73 Z2109 73),Z3642,(R u73 Z2109 73),(R u73 Z2109 73)⟩⟩,⟨⟨Z822,Z2485,Z822,Z822⟩,⟨Z1423,Z2946,Z1423,Z1423⟩,⟨(R (R Z1796 u67 67) u97 97),(R Z3228 u125 125),(R (R Z1796 u67 67) u97 97),(R (R Z1796 u67 67) u97 97)⟩,⟨Z2222,Z3813,Z2222,Z2222⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z449 65) 73),Z2270,Z3934,(R u73 (R u65 Z449 65) 73)⟩,⟨(R u18 Z1089 18),Z2682,(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R Z1499 u125 125),(R Z3017 u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u98 Z1943 98),(R u127 Z3299 127),(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩,⟨⟨Z613,Z2333,Z4041,Z613⟩,⟨(R u72 Z1227 72),Z2781,(R u72 Z1227 72),(R u72 Z1227 72)⟩,⟨(R u127 Z1583 127),Z3118,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u103 (R u72 Z2047 72) 103),Z3575,(R u103 (R u72 Z2047 72) 103),(R u103 (R u72 Z2047 72) 103)⟩⟩,⟨⟨(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47),(R u127 Z2411 127),Z4163,(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47)⟩,⟨(R u82 Z1331 82),(R (R Z2880 u55 55) u64 64),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u34 Z1723 34),(R u61 Z3182 61),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u98 Z2154 98),Z3721,(R u98 Z2154 98),(R u98 Z2154 98)⟩⟩,⟨⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2525,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1436,(R Z2960 u125 125),Z1436,Z1436⟩,⟨(R u98 Z1828 98),(R u127 Z3252 127),(R u98 Z1828 98),(R u98 Z1828 98)⟩,⟨Z2240,Z3829,Z2240,Z2240⟩⟩⟩,⟨⟨⟨(R u73 Z486 73),Z2283,(R (R Z4018 u23 23) u87 87),(R u73 Z486 73)⟩,⟨(R u82 Z1109 82),(R Z2696 u114 114),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1512,(R u127 Z3055 127),Z1512,Z1512⟩,⟨(R u103 Z2005 103),Z3337,(R u103 Z2005 103),(R u103 Z2005 103)⟩⟩,⟨⟨(R u15 Z634 15),Z2358,Z4059,(R u15 Z634 15)⟩,⟨Z1268,Z2788,Z1268,Z1268⟩,⟨(R (R Z1629 u31 31) u64 64),Z3123,(R (R Z1629 u31 31) u64 64),(R (R Z1629 u31 31) u64 64)⟩,⟨Z2064,Z3616,Z2064,Z2064⟩⟩,⟨⟨(R u15 Z784 15),(R u127 (R u103 Z2425 103) 127),(R u15 Z784 15),(R u15 Z784 15)⟩,⟨Z1379,Z2907,Z1379,Z1379⟩,⟨(R u98 Z1739 98),Z3217,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2170,Z3758,Z2170,Z2170⟩⟩,⟨⟨(R u18 Z981 18),(R (R Z2616 u55 55) u59 59),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1446,Z2965,Z1446,Z1446⟩,⟨(R u98 Z1841 98),(R u127 Z3260 127),(R u98 Z1841 98),(R u98 Z1841 98)⟩,⟨Z2253,Z3849,Z2253,Z2253⟩⟩⟩⟩,⟨⟨⟨⟨(R u72 (R u71 Z380 71) 72),Z2259,Z3863,(R u72 (R u71 Z380 71) 72)⟩,⟨(R u82 Z1009 82),Z2646,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1479,Z2995,Z1479,Z1479⟩,⟨Z1886,(R u127 Z3292 127),Z1886,Z1886⟩⟩,⟨⟨(R u15 Z519 15),(R Z2325 u125 125),(R (R Z4028 u23 23) u87 87),(R u15 Z519 15)⟩,⟨Z1182,Z2745,Z1182,Z1182⟩,⟨Z1536,Z3071,Z1536,Z1536⟩,⟨(R u103 Z2040 103),Z3464,(R u103 Z2040 103),(R u103 Z2040 103)⟩⟩,⟨⟨Z681,Z2365,Z4124,Z681⟩,⟨(R u73 Z1280 73),(R Z2805 u114 114),(R u73 Z1280 73),(R u73 Z1280 73)⟩,⟨Z1637,(R u63 (R u61 Z3135 61) 63),Z1637,Z1637⟩,⟨Z2102,Z3635,Z2102,Z2102⟩⟩,⟨⟨Z815,(R (R Z2459 u47 47) u64 64),Z815,Z815⟩,⟨Z1401,Z2940,Z1401,Z1401⟩,⟨(R u103 Z1778 103),(R Z3225 u125 125),(R u103 Z1778 103),(R u103 Z1778 103)⟩,⟨Z2217,Z3764,Z2217,Z2217⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z443 65) 73),Z2266,(R (R Z3922 u23 23) u87 87),(R u73 (R u65 Z443 65) 73)⟩,⟨(R (R (R Z1072 u69 69) u81 81) u87 87),Z2679,(R (R (R Z1072 u69 69) u81 81) u87 87),(R (R (R Z1072 u69 69) u81 81) u87 87)⟩,⟨(R Z1495 u125 125),Z3010,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u98 Z1936 98),(R u127 Z3296 127),(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨(R u73 Z542 73),Z2330,(R (R Z4032 u23 23) u87 87),(R u73 Z542 73)⟩,⟨(R u72 Z1224 72),(R Z2752 u125 125),(R u72 Z1224 72),(R u72 Z1224 72)⟩,⟨Z1545,(R (R Z3096 u59 59) u64 64),Z1545,Z1545⟩,⟨(R u103 (R u72 Z2044 72) 103),Z3496,(R u103 (R u72 Z2044 72) 103),(R u103 (R u72 Z2044 72) 103)⟩⟩,⟨⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z2375,Z4137,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R u82 Z1323 82),(R u127 Z2843 127),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z1656,(R u63 (R u61 Z3139 61) 63),Z1656,Z1656⟩,⟨(R u98 Z2145 98),Z3703,(R u98 Z2145 98),(R u98 Z2145 98)⟩⟩,⟨⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2486,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1430,Z2947,Z1430,Z1430⟩,⟨Z1799,(R u127 Z3249 127),Z1799,Z1799⟩,⟨Z2223,Z3817,Z2223,Z2223⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z450 65) 73),Z2271,(R (R Z3943 u23 23) u87 87),(R u73 (R u65 Z450 65) 73)⟩,⟨(R u82 Z1103 82),Z2690,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1500,(R u127 Z3045 127),Z1500,Z1500⟩,⟨(R u98 Z1948 98),Z3328,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨Z617,Z2345,Z4046,Z617⟩,⟨(R u72 Z1228 72),Z2782,(R u72 Z1228 72),(R u72 Z1228 72)⟩,⟨(R u127 Z1586 127),Z3119,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2051,Z3578,Z2051,Z2051⟩⟩,⟨⟨Z777,(R u127 (R u103 Z2416 103) 127),Z777,Z777⟩,⟨(R u82 Z1332 82),(R (R Z2884 u55 55) u64 64),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3214,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,⟨(R u98 Z2157 98),Z3724,(R u98 Z2157 98),(R u98 Z2157 98)⟩⟩,⟨⟨(R (R (R Z964 u67 67) u81 81) u87 87),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R (R Z964 u67 67) u81 81) u87 87),(R (R (R Z964 u67 67) u81 81) u87 87)⟩,⟨Z1437,(R Z2961 u125 125),Z1437,Z1437⟩,⟨(R u98 Z1836 98),(R u127 Z3257 127),(R u98 Z1836 98),(R u98 Z1836 98)⟩,⟨Z2242,Z3830,Z2242,Z2242⟩⟩⟩,⟨⟨⟨(R u73 Z491 73),(R u61 Z2286 61),(R (R Z4019 u23 23) u87 87),(R u73 Z491 73)⟩,⟨(R u82 Z1113 82),(R Z2697 u114 114),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1528,(R u127 Z3056 127),Z1528,Z1528⟩,⟨Z2011,Z3339,Z2011,Z2011⟩⟩,⟨⟨(R u73 Z650 73),Z2361,Z4060,(R u73 Z650 73)⟩,⟨(R u73 Z1271 73),Z2793,(R u73 Z1271 73),(R u73 Z1271 73)⟩,⟨(R (R Z1630 u31 31) u64 64),(R u63 (R u61 Z3125 61) 63),(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R (R Z2089 u9 9) u33 33),Z3618,(R (R Z2089 u9 9) u33 33),(R (R Z2089 u9 9) u33 33)⟩⟩,⟨⟨(R u15 Z787 15),Z2446,(R u15 Z787 15),(R u15 Z787 15)⟩,⟨Z1390,Z2909,Z1390,Z1390⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3220,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,⟨(R (R Z2191 u47 47) u59 59),Z3760,(R (R Z2191 u47 47) u59 59),(R (R Z2191 u47 47) u59 59)⟩⟩,⟨⟨(R u82 Z997 82),Z2623,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u61 Z1457 61),Z2977,(R u61 Z1457 61),(R u61 Z1457 61)⟩,⟨Z1850,(R u127 Z3261 127),Z1850,Z1850⟩,⟨Z2254,Z3854,Z2254,Z2254⟩⟩⟩⟩,⟨⟨⟨⟨(R u72 (R u71 Z387 71) 72),Z2261,Z3864,(R u72 (R u71 Z387 71) 72)⟩,⟨(R u82 Z1011 82),Z2647,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1481,Z2997,Z1481,Z1481⟩,⟨(R u103 Z1892 103),(R u127 Z3293 127),(R u103 Z1892 103),(R u103 Z1892 103)⟩⟩,⟨⟨Z522,(R Z2326 u125 125),(R (R Z4029 u23 23) u87 87),Z522⟩,⟨Z1200,(R Z2747 u125 125),Z1200,Z1200⟩,⟨Z1539,(R (R Z3092 u59 59) u64 64),Z1539,Z1539⟩,⟨(R u103 (R u72 Z2041 72) 103),Z3465,(R u103 (R u72 Z2041 72) 103),(R u103 (R u72 Z2041 72) 103)⟩⟩,⟨⟨Z720,Z2367,Z4128,Z720⟩,⟨(R u18 Z1303 18),(R u127 Z2834 127),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z1646,(R u63 (R u61 Z3136 61) 63),Z1646,Z1646⟩,⟨(R u73 Z2103 73),Z3637,(R u73 Z2103 73),(R u73 Z2103 73)⟩⟩,⟨⟨Z816,(R (R Z2460 u47 47) u64 64),Z816,Z816⟩,⟨Z1404,Z2941,Z1404,Z1404⟩,⟨Z1780,(R Z3226 u125 125),Z1780,Z1780⟩,⟨Z2219,Z3765,Z2219,Z2219⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z446 65) 73),Z2267,Z3924,(R u73 (R u65 Z446 65) 73)⟩,⟨(R (R (R Z1075 u69 69) u81 81) u87 87),Z2680,(R (R (R Z1075 u69 69) u81 81) u87 87),(R (R (R Z1075 u69 69) u81 81) u87 87)⟩,⟨(R Z1496 u125 125),(R Z3015 u114 114),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u98 Z1937 98),(R u127 Z3297 127),(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨Z548,Z2331,(R (R Z4033 u23 23) u87 87),Z548⟩,⟨(R u72 Z1225 72),Z2753,(R u72 Z1225 72),(R u72 Z1225 72)⟩,⟨Z1546,Z3109,Z1546,Z1546⟩,⟨(R u103 Z2045 103),Z3553,(R u103 Z2045 103),(R u103 Z2045 103)⟩⟩,⟨⟨(R (R (R u15 (R Z748 u7 7) 15) u31 31) u47 47),Z2377,Z4139,(R (R (R u15 (R Z748 u7 7) 15) u31 31) u47 47)⟩,⟨(R u82 Z1325 82),(R u127 (R u103 Z2846 103) 127),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z1657,(R u63 (R u61 Z3140 61) 63),Z1657,Z1657⟩,⟨(R u98 Z2148 98),Z3716,(R u98 Z2148 98),(R u98 Z2148 98)⟩⟩,⟨⟨(R u82 Z906 82),Z2488,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1432,Z2952,Z1432,Z1432⟩,⟨(R u98 Z1826 98),(R u127 Z3250 127),(R u98 Z1826 98),(R u98 Z1826 98)⟩,⟨Z2229,Z3823,Z2229,Z2229⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z452 65) 73),Z2275,Z3952,(R u73 (R u65 Z452 65) 73)⟩,⟨(R u82 Z1107 82),Z2691,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1503,(R u127 Z3049 127),Z1503,Z1503⟩,⟨(R u98 Z1950 98),Z3333,(R u98 Z1950 98),(R u98 Z1950 98)⟩⟩,⟨⟨Z618,Z2356,Z4055,Z618⟩,⟨Z1235,Z2783,Z1235,Z1235⟩,⟨(R u127 Z1592 127),Z3120,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u72 Z2053 72),Z3579,(R u72 Z2053 72),(R u72 Z2053 72)⟩⟩,⟨⟨(R u15 Z780 15),(R u127 Z2420 127),(R u15 Z780 15),(R u15 Z780 15)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2897,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨(R u98 Z1735 98),Z3215,(R u98 Z1735 98),(R u98 Z1735 98)⟩,⟨(R u98 Z2160 98),Z3733,(R u98 Z2160 98),(R u98 Z2160 98)⟩⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u87 87),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R (R Z966 u67 67) u81 81) u87 87),(R (R (R Z966 u67 67) u81 81) u87 87)⟩,⟨Z1438,(R Z2963 u125 125),Z1438,Z1438⟩,⟨(R u98 Z1837 98),(R u127 Z3258 127),(R u98 Z1837 98),(R u98 Z1837 98)⟩,⟨Z2250,Z3831,Z2250,Z2250⟩⟩⟩,⟨⟨⟨Z498,(R u61 Z2295 61),(R (R Z4023 u23 23) u87 87),Z498⟩,⟨(R u82 Z1115 82),Z2700,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1530,(R u127 Z3057 127),Z1530,Z1530⟩,⟨Z2025,Z3341,Z2025,Z2025⟩⟩,⟨⟨(R u73 Z651 73),Z2362,Z4061,(R u73 Z651 73)⟩,⟨(R u73 Z1273 73),Z2794,(R u73 Z1273 73),(R u73 Z1273 73)⟩,⟨(R (R Z1631 u31 31) u64 64),(R u63 (R u61 Z3126 61) 63),(R (R Z1631 u31 31) u64 64),(R (R Z1631 u31 31) u64 64)⟩,⟨Z2093,Z3619,Z2093,Z2093⟩⟩,⟨⟨Z793,Z2448,Z793,Z793⟩,⟨Z1391,Z2910,Z1391,Z1391⟩,⟨Z1746,Z3222,Z1746,Z1746⟩,⟨(R (R Z2193 u47 47) u59 59),Z3761,(R (R Z2193 u47 47) u59 59),(R (R Z2193 u47 47) u59 59)⟩⟩,⟨⟨(R u82 Z998 82),Z2641,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1474,(R Z2990 u50 50),Z1474,Z1474⟩,⟨Z1852,(R u127 Z3262 127),Z1852,Z1852⟩,⟨Z2255,Z3858,Z2255,Z2255⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p225078 ok225078)
