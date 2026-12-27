import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 123155906297886) (lf 155655) (lf 155655)) (lf 1053937981860438154) (lf 7315628109) (lf 132507057856721)) (node (node (lf 3422724115) (lf 128657893703776) (lf 3422724115) (lf 3422724115)) (lf 1089971177462849682) (lf 7852433429) (lf 876603)) (node (lf 1269787) (lf 1531963) (lf 1794139) (lf 3424567)) (node (lf 35736342732825) (lf 106115288670369) (lf 1612345848116068390) (lf 3342709))) (node (node (node (lf 13355786375) (lf 136351656640566) (lf 13355786375) (lf 13355786375)) (lf 8707709976289488486540) (lf 114912858300559) (lf 134706483716275)) (node (node (lf 46731190542357) (lf 138554572243056) (lf 46731190542357) (lf 46731190542357)) (lf 12416622741) (lf 1540279456911376406) (lf 139104597278908)) (node (lf 120407194820755) (lf 846779546229620890) (lf 1810525) (lf 3342663)) (node (lf 12081004712) (lf 113812943986823) (lf 13282196222757367775272) (lf 1294366))) (node (node (node (lf 2885902347) (lf 123158187999296) (lf 2885902347) (lf 2885902347)) (lf 35737416622125) (lf 123709085573321) (lf 139104664576181)) (node (lf 47832447049751) (lf 12282388647) (lf 66526963769431) (lf 3522841)) (node (lf 121506572230805) (lf 139100906021037) (lf 139103053766813) (lf 3244381)) (node (lf 1035927981128999046) (lf 14027399367) (lf 7315742763) (lf 86871619387416))) (node (node (node (lf 1171471) (lf 119861129461846) (lf 1171471) (lf 1171471)) (lf 1080969475564880044) (lf 133605361361107) (lf 136905641238713)) (node (lf 7896026205551489900678) (lf 66524816023577) (lf 136903762043081) (lf 3211559)) (node (lf 10805829787) (lf 1532063) (lf 123709890896033) (lf 3539303)) (node (lf 15637881001) (lf 129207314784459) (lf 132507057873069) (lf 102265050841116)))) (node (node (node (node (lf 1204359) (lf 136350046027806) (lf 1204359) (lf 1204359)) (lf 4094009387) (lf 13758980237) (lf 132506990739664)) (node (node (lf 3422773267) (lf 138553498501216) (lf 3422773267) (lf 3422773267)) (lf 7852171315) (lf 14295916693) (lf 8389566557)) (node (lf 50029859676187) (lf 3959840811) (lf 6107586635) (lf 3277117)) (node (lf 123705863954589) (lf 178126521466952) (lf 127008828350631) (lf 3449251))) (node (node (node (lf 11208417415) (lf 117660227125306) (lf 11208417415) (lf 11208417415)) (lf 1360113478899417102) (lf 114363102478478) (lf 134156727894194)) (node (lf 954862087250813074) (lf 16443154581) (lf 119311441649815) (lf 3187075)) (node (lf 120409073868939) (lf 35738222026781) (lf 53332555767837) (lf 3440975)) (node (lf 10846928735012546469894) (lf 127008023109831) (lf 132506789404841) (lf 1572928))) (node (node (node (lf 13624254603) (lf 133053792796736) (lf 13624254603) (lf 13624254603)) (lf 62126769446959) (lf 132506252353737) (lf 139104664330421)) (node (lf 87421443301511) (lf 828762948696850582) (lf 66526963769429) (lf 3408159)) (node (lf 8117414157133615939732) (lf 106115557073053) (lf 123709890863261) (lf 3473761)) (node (lf 3825541159) (lf 14564335817) (lf 129207851638955) (lf 113259898847256))) (node (node (node (lf 43432789794823) (lf 131955757547606) (lf 43432789794823) (lf 43432789794823)) (lf 32439284441139) (lf 133605092909203) (lf 136905573990584)) (node (lf 84628054252200188107210760) (lf 106115288703129) (lf 123709622493337) (lf 3309867)) (node (lf 87421577519247) (lf 864793395251757214) (lf 123709823844512) (lf 3342697)) (node (lf 32438747504683) (lf 120410416439435) (lf 139104396091597) (lf 123155772080156)))) (node (node (node (node (lf 1006706695) (lf 113261912113206) (lf 1006706695) (lf 1006706695)) (lf 7315365933) (lf 14832738445) (lf 1085497268139327664)) (node (node (lf 14161191059) (lf 136354877866086) (lf 14161191059) (lf 14161191059)) (lf 4094074901) (lf 16443482325) (lf 8389369917)) (node (lf 50031738740763) (lf 12685107371) (lf 121510733439131) (lf 3473729)) (node (lf 123708011454621) (lf 14228750536) (lf 127558852591782) (lf 3219847))) (node (node (node (lf 92919001325703) (lf 128655343566906) (lf 92919001325703) (lf 92919001325703)) (lf 11879702699) (lf 53331750412365) (lf 2007157)) (node (lf 30238650343447) (lf 1396146674501828646) (lf 118761685926038) (lf 3326211)) (node (lf 8043618172539944263818) (lf 68723839311925) (lf 123709890978005) (lf 3162451)) (node (lf 127005875314855) (lf 963883583378350214) (lf 136905372803273) (lf 1835104))) (node (node (node (lf 11476885643) (lf 119860592590926) (lf 11476885643) (lf 11476885643)) (lf 106114751783085) (lf 1080987069898670284) (lf 1135043461982617780)) (node (lf 118209782161559) (lf 35737953558569) (lf 66526963769369) (lf 3522847)) (node (lf 1302559) (lf 139100905906333) (lf 8265136760400524181660) (lf 3162467)) (node (lf 7046897705) (lf 14564270217) (lf 1062978719843958954) (lf 126454038577176))) (node (node (node (lf 113811198697611) (lf 123159932829786) (lf 113811198697611) (lf 113811198697611)) (lf 11289920815357093109778) (lf 1089990970819895442) (lf 1024115)) (node (lf 101715631349911) (lf 136902151184553) (lf 136904298930329) (lf 3506479)) (node (lf 720663361889681550) (lf 1441187618913452064) (lf 194621209395299) (lf 3441009)) (node (lf 58827026554891) (lf 1053955576194228362) (lf 1135037413930401964) (lf 136349911810076)))) (node (node (node (node (lf 2617434119) (lf 126456051843126) (lf 2617434119) (lf 2617434119)) (lf 12685025453) (lf 1504246261309063182) (lf 7718330419)) (node (node (lf 12013756563) (lf 136355146301546) (lf 12013756563) (lf 12013756563)) (lf 12685058227) (lf 1761367) (lf 139104664395965)) (node (lf 120407060603027) (lf 103916399583387) (lf 990912328639266970) (lf 3178821)) (node (lf 160532187676712) (lf 56630687948871) (lf 62129454243913) (lf 3416479))) (node (node (node (lf 1138699) (lf 138550948364346) (lf 1138699) (lf 1138699)) (lf 96218744414351) (lf 62128917192781) (lf 139104933028083)) (node (lf 47830836371475) (lf 12416639155) (lf 1777753) (lf 3514795)) (node (lf 51131384569883) (lf 95509714816837451367415836) (lf 139103053766869) (lf 3473751)) (node (lf 127005875298439) (lf 5973352521) (lf 1080992019110232232) (lf 1982578))) (node (node (node (lf 95118293049483) (lf 131955220676686) (lf 95118293049483) (lf 95118293049483)) (lf 132504104607917) (lf 47834460741651) (lf 1693419988130267192)) (node (lf 118209782145159) (lf 66524279136281) (lf 119311441764505) (lf 3260709)) (node (lf 1288047087694594070) (lf 1581231) (lf 1585320401323098192) (lf 3359079)) (node (lf 15637749927) (lf 12175328519691929477130) (lf 68727060930605) (lf 136349643374616))) (node (node (node (lf 927837191354310794) (lf 133055537627226) (lf 927837191354310794) (lf 927837191354310794)) (lf 133603213631667) (lf 7852433491) (lf 942187)) (node (lf 7969822190145161576596) (lf 9150449853405433594024) (lf 9150593986187843240088) (lf 3277107)) (node (lf 53328528793629) (lf 12953559201) (lf 16242262243) (lf 3539313)) (node (lf 129204227498123) (lf 7315497035) (lf 1657386792527921232) (lf 105563719991326))))) (node (node (node (node (node (lf 155659) (lf 126454441230366) (lf 155659) (lf 155659)) (lf 1053944578930204810) (lf 14027432139) (lf 132507057856689)) (node (node (lf 1812127763) (lf 131956428636256) (lf 1812127763) (lf 1812127763)) (lf 1089973376620322962) (lf 14564368595) (lf 745531)) (node (lf 17044376608787) (lf 4094124083) (lf 6241869907) (lf 3473719)) (node (lf 53328528777241) (lf 869298094524989600) (lf 1612345298024710182) (lf 3252619))) (node (node (node (lf 10134610055) (lf 138550679928886) (lf 10134610055) (lf 10134610055)) (lf 1433647) (lf 114912858267791) (lf 134706483585203)) (node (node (lf 86321931657363) (lf 136355683172466) (lf 86321931657363) (lf 86321931657363)) (lf 16443187381) (lf 1540278906820018198) (lf 139104060407996)) (node (lf 120407194820747) (lf 1548349) (lf 68725987057755) (lf 3162443)) (node (lf 1368103) (lf 127008023060679) (lf 13282196226605859799080) (lf 1425454))) (node (node (node (lf 9597722763) (lf 126456722931776) (lf 9597722763) (lf 9597722763)) (lf 62125695688749) (lf 132505178595529) (lf 134706483601589)) (node (lf 47832446984199) (lf 12282388631) (lf 53332287348761) (lf 3244315)) (node (lf 121508719730837) (lf 139100906021021) (lf 139103322218709) (lf 3318163)) (node (lf 1035927981531652230) (lf 14564270279) (lf 130307900334283) (lf 100065759117336))) (node (node (node (lf 25840603750411) (lf 123159664394326) (lf 25840603750411) (lf 25840603750411)) (lf 1080969475564880040) (lf 133604958691475) (lf 136904835801273)) (node (lf 7896026205551422750854) (lf 136901614297269) (lf 119311441666201) (lf 3309863)) (node (lf 88521357582479) (lf 1499311) (lf 123709622460577) (lf 3178857)) (node (lf 15637749897) (lf 120410282221707) (lf 139104127639757) (lf 105563585773596)))) (node (node (node (node (lf 1204363) (lf 138549069316126) (lf 1204363) (lf 1204363)) (lf 7315234859) (lf 14832771277) (lf 132506990739632)) (node (node (lf 5570453523) (lf 128658296356966) (lf 5570453523) (lf 5570453523)) (lf 4094107701) (lf 14832836821) (lf 8389566525)) (node (lf 32437673615379) (lf 3959840795) (lf 6107586587) (lf 3350935)) (node (lf 123705863954585) (lf 1679561) (lf 127558852821190) (lf 3506553))) (node (node (node (lf 13355901063) (lf 119859250413626) (lf 13355901063) (lf 13355901063)) (lf 1360113478899384334) (lf 114363102445710) (lf 134156727763122)) (node (lf 954862087519248530) (lf 9002857885867424759956) (lf 118211661586583) (lf 3227907)) (node (lf 6862900449933387776138) (lf 68723839311931) (lf 68725987057741) (lf 3457359)) (node (lf 10847144907794660253702) (lf 118211393151111) (lf 136904835915977) (lf 1687630))) (node (node (node (lf 10403045515) (lf 136352327729216) (lf 10403045515) (lf 10403045515)) (lf 62126769446957) (lf 8855446076609906966728) (lf 1135043461982863572)) (node (lf 118208171548823) (lf 1515577) (lf 53332287332377) (lf 3440927)) (node (lf 8117414157133615939724) (lf 139101174472877) (lf 139103322218653) (lf 3490145)) (node (lf 3825606697) (lf 15638077641) (lf 129758144512202) (lf 117657945423896))) (node (node (node (lf 43433863536647) (lf 133055269191766) (lf 43433863536647) (lf 43433863536647)) (lf 63225610018867) (lf 133605361344659) (lf 1121530463204868280)) (node (lf 84122774184073) (lf 136902151184565) (lf 136903762026649) (lf 3359023)) (node (lf 10671579287) (lf 1581121) (lf 123709823778976) (lf 3244397)) (node (lf 58827026571307) (lf 129206509461643) (lf 139104396091565) (lf 126454307012636)))) (node (node (node (node (lf 1543626759) (lf 117659958689846) (lf 1543626759) (lf 1543626759)) (lf 11879686315) (lf 15906480269) (lf 1990771)) (node (node (lf 10403111059) (lf 138553901154406) (lf 10403111059) (lf 10403111059)) (lf 7852236853) (lf 14832803989) (lf 14020088509751603462204)) (node (lf 85232590957988797898440714) (lf 12685107355) (lf 121510733373595) (lf 3506497)) (node (lf 123708011454617) (lf 1630279) (lf 127008761233574) (lf 3244411))) (node (node (node (lf 110511187370119) (lf 131953878499386) (lf 110511187370119) (lf 110511187370119)) (lf 97318524510351) (lf 62127843434573) (lf 66528305913909)) (node (lf 47830836387863) (lf 1396146674501828630) (lf 972895731106496662) (lf 3350935)) (node (lf 8043618172539877081226) (lf 35738221912093) (lf 123709890977997) (lf 3342675)) (node (lf 127004935774343) (lf 1035941177416278150) (lf 136905372803241) (lf 1884262))) (node (node (node (lf 13624369291) (lf 123159127523406) (lf 13624369291) (lf 13624369291)) (lf 132503030849709) (lf 1080987069898670280) (lf 2039929)) (node (lf 118208171532435) (lf 35737953558553) (lf 103972048137830297449857048) (lf 3178789)) (node (lf 18144022454287) (lf 7084401006900703232156) (lf 9298154428528259072156) (lf 3228003)) (node (lf 11879653543) (lf 15638012041) (lf 129207784521898) (lf 128653061865496))) (node (node (node (lf 113810124955783) (lf 126458467762266) (lf 113810124955783) (lf 113810124955783)) (lf 133602945179827) (lf 1089990970954113170) (lf 1024107)) (node (lf 101715094462601) (lf 136902151184537) (lf 136903761928345) (lf 3522863)) (node (lf 1318945) (lf 1441187618913386528) (lf 133606435250403) (lf 3457393)) (node (lf 10994736881380184383498) (lf 1053962173263995018) (lf 1135039063399170220) (lf 138548935098396)))) (node (node (node (node (lf 9597689991) (lf 128655075131446) (lf 9597689991) (lf 9597689991)) (lf 15906250925) (lf 1504246261309030414) (lf 7718199347)) (node (node (lf 14161240211) (lf 138554169589866) (lf 14161240211) (lf 14161240211)) (lf 12148170901) (lf 1540279456911474758) (lf 139104127525053)) (node (lf 102814874558603) (lf 12550824107) (lf 120960977617050) (lf 3227973)) (node (lf 1417385) (lf 12027664488512367419398) (lf 66527500755017) (lf 3383707))) (node (node (node (lf 1812062219) (lf 113262583201856) (lf 1812062219) (lf 1812062219)) (lf 11745419407) (lf 62128917192777) (lf 136905641320661)) (node (lf 47832446984211) (lf 101717107957927) (lf 53332287348821) (lf 3547567)) (node (lf 85837127663781805736280084) (lf 106115557187741) (lf 121510733455517) (lf 3490135)) (node (lf 819750800968704134) (lf 7047094345) (lf 1117020816129196200) (lf 2031736))) (node (node (node (lf 112710479093899) (lf 133054732320846) (lf 112710479093899) (lf 112710479093899)) (lf 132504104607913) (lf 12470512453668838203410) (lf 1693419988130136120)) (node (lf 6715326495144419672198) (lf 35737953542169) (lf 123709622509769) (lf 3309861)) (node (lf 1288047087694594062) (lf 1581215) (lf 1585320401323098144) (lf 3424615)) (node (lf 12416589993) (lf 120410416455883) (lf 13429788191944845393964) (lf 138548666662936))) (node (node (node (lf 927837191354310790) (lf 136354072559706) (lf 927837191354310790) (lf 927837191354310790)) (lf 133602945163411) (lf 7852466261) (lf 942171)) (node (lf 7969822186296669536392) (lf 9150449853405433594008) (lf 9150562459341049888920) (lf 3309875)) (node (lf 35736342749209) (lf 12953460897) (lf 1892455) (lf 3178869)) (node (lf 129204361715851) (lf 6241787981) (lf 1657386792527921200) (lf 113260301500446))))) (node (node (node (node (node (lf 141838208024582) (lf 128653464518686) (lf 141838208024582) (lf 141838208024582)) (lf 1417261) (lf 14832738507) (lf 132507057660081)) (node (node (lf 3422740499) (lf 133055940280416) (lf 3422740499) (lf 3422740499)) (lf 3825639475) (lf 14832804051) (lf 13946297028757492023354)) (node (lf 17044376608779) (lf 4094124075) (lf 6241869899) (lf 3506487)) (node (lf 53330676293661) (lf 696393) (lf 128108608643271) (lf 3375481))) (node (node (node (lf 11208351879) (lf 105565599039546) (lf 11208351879) (lf 11208351879)) (lf 26941189316623) (lf 114363102478534) (lf 133605898215603)) (node (node (lf 99516339658901) (lf 138554706460786) (lf 99516339658901) (lf 99516339658901)) (lf 12685058197) (lf 119311441748167) (lf 1139544861982818492)) (node (lf 120409073901723) (lf 35738222026805) (lf 53332555816989) (lf 3342667)) (node (lf 30239724216359) (lf 118210990497927) (lf 136905372803303) (lf 1490998))) (node (node (node (lf 10403029131) (lf 128655746220096) (lf 10403029131) (lf 10403029131)) (lf 35737416622121) (lf 132506252353743) (lf 139104933028053)) (node (lf 87421443301523) (lf 100617327796375) (lf 66526426882121) (lf 3391773)) (node (lf 6936696433977169445004) (lf 106115557138589) (lf 123709890928797) (lf 3375457)) (node (lf 1384489) (lf 15638012103) (lf 130307900334251) (lf 102264782405656))) (node (node (node (lf 43433863536651) (lf 126458199326806) (lf 43433863536651) (lf 43433863536651)) (lf 1080969475564863656) (lf 133605361377491) (lf 136905574121688)) (node (lf 1253401) (lf 136901614297257) (lf 136903762043033) (lf 3162411)) (node (lf 10805829783) (lf 1499295) (lf 123709823844560) (lf 3211625)) (node (lf 8560118009301034123400) (lf 129206375243915) (lf 139104127639725) (lf 113260167282716)))) (node (node (node (node (lf 9799024774) (lf 102266795671606) (lf 9799024774) (lf 9799024774)) (lf 4094042157) (lf 15906513101) (lf 132506990543024)) (node (node (lf 10403094675) (lf 131956831289446) (lf 10403094675) (lf 10403094675)) (lf 3825639445) (lf 16443449557) (lf 8389501021)) (node (lf 32437673615371) (lf 3959775259) (lf 6107521051) (lf 3375425)) (node (lf 106113677893785) (lf 1745097) (lf 127558852821158) (lf 3539321))) (node (node (node (lf 13356032135) (lf 123157785346106) (lf 13356032135) (lf 13356032135)) (lf 1360112928808026126) (lf 113813011087502) (lf 1099011914909499570)) (node (lf 1237015) (lf 1499191) (lf 118761685926086) (lf 3285391)) (node (lf 8043492070650799079562) (lf 68723570860061) (lf 68725987057693) (lf 3490127)) (node (lf 10847144912192706764806) (lf 127007486173319) (lf 136904835915945) (lf 1753174))) (node (node (node (lf 11476787339) (lf 138551351017536) (lf 11476787339) (lf 11476787339)) (lf 62126769446953) (lf 1008921229322191048) (lf 1135043461982863540)) (node (lf 100615582834823) (lf 35737953558581) (lf 66526963769417) (lf 3473695)) (node (lf 8117414155484147122316) (lf 139101174472861) (lf 139103053717661) (lf 3514795)) (node (lf 3288670217) (lf 14027399305) (lf 129758144512170) (lf 119856968712216))) (node (node (node (lf 43433863667727) (lf 136353804124246) (lf 43433863667727) (lf 43433863667727)) (lf 32439284424723) (lf 981902380739747986) (lf 136904768684216)) (node (lf 101715094462613) (lf 136901614280857) (lf 136904298930377) (lf 3440943)) (node (lf 10671579279) (lf 35738222010417) (lf 123709555343520) (lf 3285391)) (node (lf 32438747488267) (lf 129207314768011) (lf 132507057627309) (lf 128653330300956)))) (node (node (node (node (lf 2617368583) (lf 119858981978166) (lf 2617368583) (lf 2617368583)) (lf 12684992683) (lf 1695823) (lf 7852679267)) (node (node (lf 12013723795) (lf 131957099724906) (lf 12013723795) (lf 12013723795)) (lf 7852171285) (lf 16443416725) (lf 139104664527069)) (node (lf 120407194837147) (lf 103916399648939) (lf 120410684874907) (lf 3522881)) (node (lf 864779649745649816) (lf 47834058006599) (lf 1908841) (lf 3342715))) (node (node (node (lf 110512261243017) (lf 133053390143546) (lf 110512261243017) (lf 110512261243017)) (lf 11879702695) (lf 53331750412361) (lf 13724918087124272185396)) (node (lf 47832447000599) (lf 1396146674501730326) (lf 118761685827734) (lf 3449251)) (node (lf 1286173) (lf 68723839311917) (lf 139103322218715) (lf 3359063)) (node (lf 127005875364007) (lf 1035945575462789254) (lf 132506789159081) (lf 1917034))) (node (node (node (lf 13624500363) (lf 126457662455886) (lf 13624500363) (lf 13624500363)) (lf 106114751783081) (lf 1080987069898653896) (lf 66527500640313)) (node (lf 118209782145171) (lf 66524816023607) (lf 123709622509781) (lf 3195173)) (node (lf 17044242358287) (lf 1581243) (lf 9298167940976408625308) (lf 3309923)) (node (lf 12416524455) (lf 8560262142083443769480) (lf 1941613) (lf 131951596797976))) (node (node (node (lf 113811198697607) (lf 128657491050586) (lf 113811198697607) (lf 113811198697607)) (lf 133603213615283) (lf 5973385299) (lf 1024091)) (node (lf 6789122479188201341064) (lf 136901614182553) (lf 9150593986187843240136) (lf 3244337)) (node (lf 18144022470681) (lf 1441187618644951072) (lf 15705358563) (lf 3482023)) (node (lf 129204361732267) (lf 1679437) (lf 1974385) (lf 100066161770526)))) (node (node (node (node (lf 10134560903) (lf 131953610063926) (lf 10134560903) (lf 10134560903)) (lf 15906349229) (lf 1504245711217672206) (lf 63228563054643)) (node (node (lf 14161436819) (lf 133057014022256) (lf 14161436819) (lf 14161436819)) (lf 16443154611) (lf 12617969311018801217558) (lf 139104597410012)) (node (lf 120407060603019) (lf 12550824091) (lf 120960977551514) (lf 3293509)) (node (lf 1482921) (lf 118211393167559) (lf 66528037642313) (lf 1245208))) (node (node (node (lf 2885804043) (lf 117660629778496) (lf 2885804043) (lf 2885804043)) (lf 792729753094504590) (lf 123709085573325) (lf 136905641320629)) (node (lf 30238650327047) (lf 101717107957911) (lf 66526426882133) (lf 3424537)) (node (lf 85837127663781805736280076) (lf 139101174472891) (lf 139103053766861) (lf 3539287)) (node (lf 1035927981531660455) (lf 7047159881) (lf 1117024664621220008) (lf 2064508))) (node (node (node (lf 112711552966797) (lf 136353267253326) (lf 112711552966797) (lf 112711552966797)) (lf 864788446912544936) (lf 120410953392339) (lf 1693419987324829752)) (node (lf 7896026205551489900690) (lf 66524816023605) (lf 136904298930391) (lf 3326245)) (node (lf 1288047087694561294) (lf 1532087) (lf 1585320401323032608) (lf 3457383)) (node (lf 11879653513) (lf 129206509478091) (lf 139104396091627) (lf 86871887822876))) (node (node (node (lf 1204243) (lf 138553095848026) (lf 1204243) (lf 1204243)) (lf 133603213598867) (lf 5973385237) (lf 942139)) (node (lf 7969822190145161576584) (lf 9150449853405433495704) (lf 9150593986187843141784) (lf 3326259)) (node (lf 53328528793625) (lf 106115557171361) (lf 1612345848116297798) (lf 3277173)) (node (lf 129205167022219) (lf 7315529805) (lf 1657386792527724592) (lf 117658348077086))))) (node (node (node (node (node (lf 1138823) (lf 131951999451166) (lf 1138823) (lf 1138823)) (lf 3288703019) (lf 15906480331) (lf 132506789224625)) (node (node (lf 5570224147) (lf 136354475212896) (lf 5570224147) (lf 5570224147)) (lf 4094074931) (lf 16443416787) (lf 2072701)) (node (lf 32437673631771) (lf 4094124059) (lf 6241869851) (lf 3522871)) (node (lf 53330676293657) (lf 696397) (lf 128108608643239) (lf 3424633))) (node (node (node (lf 13355835527) (lf 113262180548666) (lf 13355835527) (lf 13355835527)) (lf 1360113478899417126) (lf 936862535504150670) (lf 134156727894226)) (node (node (lf 117108525703317) (lf 138555109113976) (lf 117108525703317) (lf 117108525703317)) (lf 16443220149) (lf 119311441748119) (lf 3162371)) (node (lf 120409073868947) (lf 35738222026797) (lf 68725987057749) (lf 3359055)) (node (lf 56628540203047) (lf 127007083520135) (lf 132506789404873) (lf 1523770))) (node (node (node (lf 11476770955) (lf 131954281152576) (lf 11476770955) (lf 11476770955)) (lf 62125695688745) (lf 132506252353741) (lf 139104933028021)) (node (lf 118207768879251) (lf 12282290327) (lf 66526426882073) (lf 3359007)) (node (lf 8117288054694580748428) (lf 139101174472885) (lf 139103322218701) (lf 3440993)) (node (lf 3288670247) (lf 13490512009) (lf 130307900137643) (lf 105563317338136))) (node (node (node (lf 25840603750407) (lf 128657222615126) (lf 25840603750407) (lf 25840603750407)) (lf 1466419) (lf 120410953375891) (lf 136905574121656)) (node (lf 84628054252200188107210772) (lf 136901614297241) (lf 136904298930389) (lf 3244331)) (node (lf 10805829775) (lf 1433759) (lf 1013430876934635680) (lf 3309929)) (node (lf 1400875) (lf 129207314800843) (lf 130307900154029) (lf 119857237147676)))) (node (node (node (node (lf 1105927) (lf 105565330604086) (lf 1105927) (lf 1105927)) (lf 3288702989) (lf 15906611405) (lf 132506722107568)) (node (node (lf 12013707411) (lf 133056342933606) (lf 12013707411) (lf 12013707411)) (lf 7852204085) (lf 14564368533) (lf 8389500989)) (node (lf 50029859659787) (lf 12685107379) (lf 121510733439179) (lf 3440961)) (node (lf 123705863938201) (lf 1745101) (lf 1044962122311188646) (lf 3187075))) (node (node (node (lf 7305658333200028598407) (lf 126456320278586) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318524510375) (lf 1712209) (lf 133605831098546)) (node (lf 17044108140563) (lf 31339772698647) (lf 972895731106496662) (lf 3293443)) (node (lf 8043618172539944263826) (lf 35738221977629) (lf 105181121517887267174711324) (lf 3539279)) (node (lf 127005338443943) (lf 127008023044231) (lf 128108608430249) (lf 1785946))) (node (node (node (lf 13624270987) (lf 117661569302606) (lf 13624270987) (lf 13624270987)) (lf 11216124826914795126824) (lf 1080978823360118984) (lf 1117027414004367540)) (node (lf 118207768879239) (lf 31339772813337) (lf 53332287234073) (lf 3490079)) (node (lf 8117414157133615890572) (lf 139100905971869) (lf 139103053652125) (lf 3539297)) (node (lf 7046832169) (lf 15638143177) (lf 129758144315562) (lf 123155503644696))) (node (node (node (lf 113810124955787) (lf 138552827412566) (lf 113810124955787) (lf 113810124955787)) (lf 63225610002451) (lf 1089988771796639890) (lf 1121530463204868280)) (node (lf 119307280507029) (lf 106115288604825) (lf 123709622395033) (lf 3457327)) (node (lf 10671546511) (lf 1441187618913452080) (lf 1859683) (lf 3375473)) (node (lf 58827831894059) (lf 981897982156300426) (lf 1080994218401956012) (lf 131951865233436)))) (node (node (node (node (lf 4764852231) (lf 123157516910646) (lf 4764852231) (lf 4764852231)) (lf 15906218155) (lf 1504246261309063238) (lf 7852679219)) (node (node (lf 14161207443) (lf 133056611369066) (lf 14161207443) (lf 14161207443)) (lf 12416622771) (lf 9003002018649834406036) (lf 139104664527037)) (node (lf 102814874558611) (lf 103916399648923) (lf 120960977617098) (lf 3547567)) (node (lf 1008911880453079196) (lf 56630687899719) (lf 66528037642343) (lf 3375485))) (node (node (node (lf 109962438189190) (lf 136351925076026) (lf 109962438189190) (lf 109962438189190)) (lf 11745452199) (lf 62128917192783) (lf 13724936101522781667380)) (node (lf 30238650327059) (lf 1396146124410372118) (lf 118211594469526) (lf 3482023)) (node (lf 33537051025429) (lf 68723839311901) (lf 123709890977949) (lf 3424599)) (node (lf 127005338427527) (lf 1646665) (lf 136904835670185) (lf 1966192))) (node (node (node (lf 7453250302387237781643) (lf 128656685744206) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132504104607919) (lf 1728595) (lf 1693419988130267224)) (node (lf 118208171532423) (lf 31339772715033) (lf 136903762043093) (lf 3227941)) (node (lf 10551681742394114621454) (lf 1581239) (lf 1843297) (lf 3342691)) (node (lf 11342766217) (lf 1663051) (lf 68727060930637) (lf 133051108442136))) (node (node (node (lf 783713206178758790) (lf 131956025983066) (lf 783713206178758790) (lf 783713206178758790)) (lf 133602810945683) (lf 6241820755) (lf 1024059)) (node (lf 7969714099905612644488) (lf 7084382990303170461848) (lf 8265118743802991411352) (lf 3162419)) (node (lf 35736342749213) (lf 12953559217) (lf 16242229475) (lf 3506545)) (node (lf 129205167038635) (lf 6241755211) (lf 62129454063665) (lf 102265185058846)))) (node (node (node (node (lf 11208302727) (lf 133053121708086) (lf 11208302727) (lf 11208302727)) (lf 15906218125) (lf 114912858300615) (lf 134706483716307)) (node (node (lf 29139004497941) (lf 136355548954736) (lf 29139004497941) (lf 29139004497941)) (lf 12685090997) (lf 1540279456911474710) (lf 139104597409980)) (node (lf 120409073885339) (lf 12550758555) (lf 120410617757850) (lf 3342661)) (node (lf 1482925) (lf 127007486189767) (lf 13282160193960348811304) (lf 1277980))) (node (node (node (lf 5033287691) (lf 119859653066816) (lf 5033287691) (lf 5033287691)) (lf 1450033) (lf 132505178595533) (lf 139104664576213)) (node (lf 47830836371463) (lf 12416639143) (lf 53332287348809) (lf 3490073)) (node (lf 103914654638235) (lf 139100906021045) (lf 121510733389981) (lf 3293529)) (node (lf 1035923583082487942) (lf 7047028745) (lf 1925227) (lf 85772107743256))) (node (node (node (lf 112161729912970) (lf 138552290541646) (lf 112161729912970) (lf 112161729912970)) (lf 1080961229026328744) (lf 133605092925651) (lf 136905641238745)) (node (lf 7896026202252887867526) (lf 66524816023593) (lf 123709622509721) (lf 3162407)) (node (lf 1288046537603203086) (lf 1532079) (lf 1585320401054597152) (lf 3506535)) (node (lf 15637815465) (lf 113813212455051) (lf 132507057873101) (lf 100066027552796))) (node (node (node (lf 1812111379) (lf 126458870415456) (lf 1812111379) (lf 1812111379)) (lf 837769598330101906) (lf 7852499029) (lf 876635)) (node (lf 7969822190145161560200) (lf 9150449853405299277976) (lf 9150593986187708924056) (lf 3359031)) (node (lf 53330676293663) (lf 106115557105825) (lf 1612345848116297766) (lf 3309941)) (node (lf 837765199746654346) (lf 5436448781) (lf 1657386792259289136) (lf 119857371365406))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22a63d182490f51 0xe42455c437082d 0xf0421448ad8792 0x33c00648af885a) (w 0x22ce3cd87589163 0x1e6c36348b58e1a 0x56445bc70d0d8f 0x22ee3c486ec9173)) (q (w 0x165c44348bd8eb6 0x13443e848bf90fe 0x1c32461c5971183 0x13443ea48c58f36) (w 0x562463c89f1106 0x13403b48c98222 0x23360fe800c9197 0x1e7238ac6bb0e29))) (q (q (w 0x1e2436548cf89a2 0x230443f48d18eb6 0x1ae438948c19122 0x1e1a469c6cf06ea) (w 0x235e38788d58f12 0x236e1ba88d98cb2 0x162a46ec3c909fd 0x138c1c848df8ae6)) (q (w 0x238e3cd86ea91c3 0x1e1e3c387890e8d 0x5fc2af48e58abe 0x23a62cb865691cf) (w 0x1d12475c0230019 0x23be0ae88ed8d8e 0x1d12478c79b0f09 0x22cc3c248f38f36)))) (q (q (q (w 0x165c474857d11eb 0x23de35b875c91d3 0x1bfa375c8c50dd5 0xf9c28b48c591e2) (w 0x23e61e585bc91e3 0x10aa47dc1d90b79 0x100c45648fd8046 0x1dba480c42b11ff)) (q (w 0xf7c1c849038f36 0x1b4635d86d0920b 0x176c38d87830ed5 0x69c11349078712) (w 0x242e30f85ca9213 0x238c3b7490d8a2e 0x24461248374921f 0x244e37787750d99))) (q (q (w 0x1e9c48ac6830f5d 0x246606784b4922f 0x246e33f86811055 0x10b248ec11102b5) (w 0x5fc3d849019202 0x248613e800c923f 0xac237bc78f0ded 0xa8c328492385aa)) (q (w 0xf041e484b4924b 0xecc21f8390924f 0x244c0ad49298782 0x5f4058815c9257) (w 0x24be14b827e925b 0x24c610a82170d3d 0x20fc42085351099 0x24d62ee86089267))))) (q (q (q (q (w 0x1f9c3f283e70fd9 0x24e62ee85ce926f 0x23fa49dc34d0295 0x15a42b5893d8906) (w 0x19b249fc51d0a36 0x18e4315494189ca 0x25162ee85ca9287 0x251e1b988b702b9)) (q (w 0x2526426833b1071 0x15b24a5c2e90341 0xd0c412494d89de 0x1d2a4a4c949069a) (w 0x2546389894f8e9a 0x15b2395c7750e55 0x1d3439647758892 0x6824a9c6f10e5b))) (q (q (w 0x1ad43804955868e 0x2566476855c92af 0x474006415782ae 0x46c006495b8232) (w 0x20e208bc11712bb 0x20aa4afc82b0cea 0x1c7a08bc11712b6 0x258636e83890d66)) (q (w 0x150c4b1c4410721 0x25962b4856d0a8e 0x258a4b3c3a90849 0x10f42b549638a66) (w 0x13bc27483910a8e 0x150c1c8496992ca 0xbbc4a5496b8a8e 0x14f41ed851c9297)))) (q (q (q (w 0x238626c88e092db 0x24fa4b7c4650959 0x1adc37749718a6a 0x25ce388822b0ddf) (w 0x4ba4bac06f0019 0xe42097c1310016 0x48c0064131887a 0x1e6c37f49778242)) (q (w 0x25ee46282b492f3 0x1c324bec8d70cb5 0x260615a897f92f2 0xad44c1c6b90e09) (w 0x23fc28b49858d9e 0x1cda4c3c5350ad6 0x262636587378f12 0x1e6c39a498b8942))) (q (q (w 0x1b2a4c6c7850e6b 0x1aec3bc498f92ae 0x260c15b49918bfe 0x24c07149938d9e) (w 0x1aee35d86f2932b 0x20824cbc53d0721 0x266640b88130982 0x1b3a4cdc7350e89)) (q (w 0xb54443499d8d72 0x1bc24cfc8171082 0x1ae6367822b0d72 0x1b6413886ad0df1) (w 0x1b3e38c83888d5b 0x1b7237cc2ef0341 0x1c7c359c1990d66 0x1472146c389051a)))))) (q (q (q (q (q (w 0x18e433446dd87d2 0x8ac47187449343 0x26964a883729347 0x324d3c4670961) (w 0xfa400649a98132 0x26b631c86289357 0xdca4d7c5730b99 0x48400649b192e6)) (q (w 0x1e6e3cd87269367 0x1d6c2c049b58e8a 0x26e631c8664936f 0x26da4ddc72b0d99) (w 0x169443246b58d6a 0x16a42c849b790d2 0x23dc39c49bd835e 0x1c0645d8700937f))) (q (q (w 0xa9424981430155 0x10940278076854b 0x262c0ae48bb8856 0x20c434188749383) (w 0x1e24394491b9236 0x27161f485169387 0xcae19583290fe5 0x271e41783290fd5)) (q (w 0x27263f683371135 0x5724e5c5970b01 0x14fc0a349cd91a6 0x8ac489815c939f) (w 0x74c0ec860e93a3 0x182c1e585ba93a7 0x41c3f549d58c1a 0x183a4ebc82f1006)))) (q (q (q (w 0x1dca4ecc3c9079e 0x173c2bc49db8d6e 0x8742e749dd80a6 0x10342f949df842a) (w 0xe341c7845493c3 0x2796015800c93c7 0xbea4f3c3ad0855 0xfca17dc2fd033a)) (q (w 0x10342f842fd8806 0x183a4f4c60f0c16 0x117425749eb8b76 0x66c0cf82f893db) (w 0x147c20283f093df 0x76c12e49f18a36 0x6f60ea81bc93e7 0x27d640a81a710e5))) (q (q (w 0x25d24fbc3ab0859 0x34c006497580e6 0x10aa4fdc0d713f3 0x84c0d049fd885e) (w 0x28060ed81a093ff 0x1a9a380c7010459 0x143698a038f1e 0x7ac0f88a058332)) (q (w 0x1d4038800c83e3 0x26cc0258076940f 0x282624780aa9367 0x2112505c3d1006d) (w 0xdca506c89905aa 0x12507c2290dd6 0xed2353c6a90d4e 0xac21546a98782))))) (q (q (q (q (w 0xad4462865c9423 0x10b435484289427 0xb4c16a87d88d53 0x256c03a81fe942b) (w 0xe4250bc04d023e 0x24c0064a198886 0x287616c865a9437 0x1c0a50fc1a70b05)) (q (w 0x14c2e94a218d6e 0xf9c2164a2380a2 0x13402785d2944b 0x28a62cb865c944f) (w 0x1c9a515c5dd0b99 0x1adc38847279206 0xc8c35046b78ee6 0x177434e47738c62))) (q (q (w 0x28b616a87f89207 0x7fa517c1d3037d 0x14e44cb4a3180a2 0x147a519c517132f) (w 0xaca51ac12708ce 0x28e61b88a3792fe 0x28ee47080c7095d 0x1a7251ec1270a35)) (q (w 0x1d7251fc6a3054e 0xa9c327475d9442 0x1a7a510c6a30d3a 0xa6413f4a418c62) (w 0x2916221842a9487 0x291e06480c50019 0x8a2524c5a70c11 0x1244351490f921e)))) (q (q (q (w 0x1c643c787309497 0x1c8e3c787228e63 0x15b44b1c53112c5 0x11142b24a4d8ad2) (w 0x29461f3851e949f 0x1eda529c6450d41 0x22a43db4a558492 0x296639a876e94af)) (q (w 0x212a52dc6510c51 0x13541c84a5d85b2 0x297e25b84b1073a 0x12c4530c3c30765) (w 0x26c0064a63896e 0x136c1ce84b494cb 0x29a6232851e94cf 0x10b2535c7890eb5))) (q (q (w 0xe741c84a6d8752 0x29c6299839094df 0x1962196c32d0fc5 0xb425b497b92f6) (w 0x122c1c84a738052 0x102c49384b114eb 0x29e61ce842494ef 0x12d2132c19f04c9)) (q (w 0x77c2dd493d927a 0xe4253dc6090c1a 0x136c1c84a7d891a 0x8641a94a7f89aa) (w 0x2a0e1d584b69503 0xbfa542c4ed0721 0x23d42bf42ff8336 0x2a262428390950f))))))) (q (q (q (q (q (q (w 0x196a545c53114e1 0x66c1304a8d898e 0x5942b4426184c6 0x16043ae82b484c7) (w 0x2a4614b82f6951f 0x199433481e10b71 0x1a8410e85ee9527 0x4c254bc69d152b)) (q (w 0x243c2fe41318882 0x1bce4c886f2921f 0xe240028a030e31 0x9a41368a048e33) (w 0x280e15386509323 0xd240a24a998d32 0x11241c84a9b80b2 0x2a762b786288893))) (q (q (w 0x2a7e2b6840b0ad1 0x15a24b0c9610331 0x1a72550c56b0792 0x69c3e84aa3891a) (w 0x2a9e1e183b0954b 0x1dda4d2c9a50ab5 0x7540d047778e9a 0x2aae23284b09553)) (q (w 0x2ab629e83e10a39 0x189a48cc8e11231 0x118428d8aaf8922 0x2ace012800c9563) (w 0x156a55ac3e70849 0x14d43504ab78986 0x16dc27086649573 0x19940f086689577)))) (q (q (q (w 0x12dc1e184b0957b 0x2b064bf8374957f 0x185c356c6ad0331 0x262424f4ac38512) (w 0x156a563c159158b 0x101428d4ac991da 0x2cc0ac4acb8a3e 0x2b3e13c862e959b)) (q (w 0x1642568c5890aed 0xfc2569c3cb0782 0x2b5628d851700a6 0x2b5e159898f02b9) (w 0xdc256cc21d0341 0x25f41b84adb866e 0x2b7e227856495bb 0x17c2570c38f071a))) (q (q (w 0x96c3054ae3881e 0x2b9e2d2860e95cb 0x1284574c99b0abd 0x280631e8a0095d7) (w 0x2bb627784e90721 0x1122542c4e71509 0x86c5714449888e 0x157a571c60f0c12)) (q (w 0x41c0ac4aef91da 0x1344472865c95e3 0x11741f748e58b2e 0xea425b4af38722) (w 0x14c025842895eb 0x2be62f185ca95ef 0x1ddc3a54afb87ba 0x157c4da84168e97))))) (q (q (q (q (w 0x260e4c1873a8eef 0x68257ec98f0565 0x2bbc0ac4aff85e2 0x2c0e21b85f89603) (w 0x3044c5c98b02b1 0x2c1e2d4858c960b 0x10d42af4b098362 0x2c3610b81fe9617)) (q (w 0x2c1a38fc71f0711 0x2c1e0d085f30366 0x199237fc8f30dfd 0x85c2e94b0f8c02) (w 0x1d3439d4b118be6 0x2c4e00581fe8e77 0x2b6a58ac3eb0019 0x1c1a58bc74f0e2a))) (q (q (w 0xac25847078e2e 0x9c2124b19895a 0x8c2164b1b8852 0x2c6a58eca830756) (w 0x1c9c2fc4b1f888a 0x12b2393c4371156 0xed2590cb190766 0x17f2591c4251636)) (q (w 0x13742b24b25886e 0x2ca60608158964f 0x2cae207840d0ac9 0x1dfa596c2e50341) (w 0xe2431b871d0e86 0x1d1c39b849e965f 0x16340ea866c9663 0xa5c0d04b338b5a)))) (q (q (q (w 0x2cde15c8628966b 0x2ce631e82730c51 0x2cee1f780070761 0xec238dc71b0711) (w 0x162c59ec58d005a 0x2d061d68592967f 0x23ee2c588fb0b25 0x19925a1c31504fd)) (q (w 0x18e434e4b458b4a 0x2d261ee8b22968f 0x2d2e1f085330a2d 0xe221ecc03f07b1) (w 0xf8428b471d8e3a 0x18bc14e8650969b 0x1e1c32b4b4f8c4e 0x2d4e26e8b2096a3))) (q (q (w 0xe225aac5b30341 0x13ac33443898e62 0x2d5e094851e8e63 0x113a5acc0c10565) (w 0x29c24b4b5b871e 0x2d7629c869c892f 0xfba58bcb170ab5 0x2d7e2e685cb00aa)) (q (w 0x1a723adc9c30eb5 0x2d8631f89c38a86 0x6823acc8f30eb1 0x14c447848f384b2) (w 0x2d962ca860a96c7 0x22aa5b3c96b0d39 0x8540ff48ab8732 0x2540064315862a)))))) (q (q (q (q (q (w 0x2dae1d484ac96d3 0x2b7a5b6c5a50c11 0xe4c20d4adf890a 0x2dc6169837496df) (w 0x2a6252bc36b14ad 0x15145704a998922 0x1abe357800495c3 0x12358c6b10009)) (q (w 0x1b4c0cc40058d56 0x1b4e36a81988d57 0x66236ac6d70331 0x1b6c0cc46d78db2) (w 0x1b663c986848333 0x1b12342c7950d09 0x1e2435e46c58f32 0x1afe3a686be8d7b))) (q (q (w 0x1d42360c7170d81 0x1e3c36f46db8f1e 0x1b963c786e48dbf 0x1d4a369c7910da5) (w 0x1e0c00247178f06 0x1b563c186d4800b 0x1b5a38dc7830e35 0x1d0c39f46d78eda)) (q (w 0x1abe3a186ae8e7f 0x1bf238ec7430e39 0x1c2c35846fd8e16 0x1c2e02889dc8d63) (w 0x1d0e26284bd0e39 0x6823a6c63d0341 0x66c4f54751842a 0x24ba3a9c5f10436)))) (q (q (q (w 0xdb432c476d857a 0x1e2619483708f07 0x17f23c7c40f0c19 0x96c0d047918d6e) (w 0x1e5635786fa8f27 0x2c8a3ccc2590f25 0x1d0c0cc49dd87b6 0x27ae0848b288e87)) (q (w 0x2aba5b9c5e914f5 0x121c3174aaf890a 0x17ac0d04b758c52 0x2de64dd815a96ef) (w 0x10945bdc04f07e5 0x86c2f84b7d8856 0x270a2f8c6090c1e 0xcd435949c3952a))) (q (q (w 0x2a5631d8b44866b 0x1d5a5bfc09d08d9 0x1e441b94b818d62 0x2e0e46b865c8f23) (w 0x8fc2ca8b8586ea 0x2a725c3c60d0c12 0x86412e4a9d84ce 0x182430686a30b52)) (q (w 0xebc0064b898bd2 0x2e3609084b71717 0x146a5c7c37b0c1d 0x100c28b4b9188ae) (w 0x2e4e2998b2708ca 0x2a525cac0b3158d 0x131438c44e789ce 0x2bfe1758afe952b))))) (q (q (q (q (w 0x13c00383b50855 0xdc25cbcb2307e6 0x121c3504b99916e 0x2e761a186a09737) (w 0x172a5cfc2170be5 0x2d424f4ba19622 0x2e9638e87669747 0x196a5d3c5dd16bd)) (q (w 0x1e143b9c3710ee6 0x1cf439a87151753 0x1b4c3b2859e9757 0x2ebe1f3851c975b) (w 0x2bdc5d8cb1b0019 0xd140d04bb38a2a 0x17642eb8960976b 0x176614f81a08baf))) (q (q (w 0x146a4b0c645152d 0x191434e4bb78202 0x115c1eb85169773 0x2e861f38ba09777) (w 0x2ef61ba86b70bfd 0x1a8a5dfc3990af9 0x9c25b4bc1854e 0x2f1620285ca9787)) (q (w 0x167a5e3c1851349 0x1ac43904bc983a2 0x15342a783908e43 0x18fc22f84969797) (w 0x2a8e2458aa2892f 0x61c1b84bcd9442 0x12b404b8470979f 0x169c2c54bd1896a)))) (q (q (q (w 0x162a5eac3a317a7 0x15cc5ea4bd78746 0xf141e0860897ab 0x18341e5860a97b3) (w 0x2f7606584b497b7 0x172a5efc573169d 0xa3c31b4be18ae6 0x117c313428f8cba)) (q (w 0xa3c32b4be38c7e 0x2f963208628851f 0x105c01f80130d61 0x116c3998be78836) (w 0x21e24d84a1010e 0x196a399c40707e1 0x325e4c6571792 0x4640064be9812e))) (q (q (w 0x1c6c3a0852e97d7 0x177c1f085ca8a5f 0x106c1ec84168e37 0x1d06359876887b3) (w 0xdc43b4c9510ab5 0x2afc163859097db 0x2d3a5f7c3a30b4e 0x4745344bf1955e)) (q (w 0x2fd61f6851c97e7 0xa740d04bf78252 0x164c1e2858c97f3 0x2ff618986a297f7) (w 0x802598cb310ab5 0x2f1a5ffc21700aa 0x242c4814bc78652 0x10145af490b8bba)))))))) (q (q (q (q (q (q (q (w 0x12d2600c57317c2 0x2f642564c03875e 0x301e4ac8158980b 0x30261e483cf1269) (w 0x3012605c6170565 0x1a7a602c5dd1812 0x31c0064c0d8c3e 0x30345af4c0f819e)) (q (w 0x147404d846e981b 0x304e224856a9823 0x305660984d50ad1 0x305e1c683c117a1) (w 0x30661c683a317a1 0x17c260dc3a50019 0x1dd260ec38b0b4e 0xfc428e4c1f9812))) (q (q (w 0x30861918ab887e3 0xcfc611c3410341 0x309e3598780984b 0xe42614c02317d1) (w 0x2e7a615c53f0a76 0x2e7e2e585d3081e 0x1b3a616c0d71805 0x6ea367c3d90e46)) (q (w 0x17a434e4723805a 0x1634391858a985f 0x2ccc33682bf0e47 0xf841c84c318b1a) (w 0x30d62ef85ca9867 0x30de27084d70721 0x172c2e985e71461 0x28c62d5858a8bcf)))) (q (q (q (w 0x2cfa5ebc5ab17ad 0xe4261cc58b0786 0x2ca2275c4f309d6 0x22b25dbc457176e) (w 0x2c82456c48b0816 0x177c3044c3b9512 0x30466088516987b 0x19b261fc2f50341)) (q (w 0x46428d4c4185e6 0x31161a686a29887 0x311e32382e30ccd 0x1a8a57cc3e115f1) (w 0x1a82624c5e50682 0x6aa625c647067e 0x178c5fe4c4d8dc2 0x1ac43924c4f955a))) (q (q (w 0x314e1a886a298a3 0x76c3364c558bca 0x315e2ee85b30c16 0x97262cc6470341) (w 0x112449a4c5b8426 0x30f62248c3c98bb 0x2d1a62fcabd0341 0xf2460e4c61932e)) (q (w 0x318e10e86a0983b 0x26415c831d04fd 0x2c40ac4c65852e 0x103c203851698cf) (w 0x31ae29e8b4698d3 0x30da5dac3491769 0xe42636c46518d2 0x9d43154c6f8816))))) (q (q (q (q (w 0x31b46354c718c7a 0xd0c2a84c6b986e 0x31b631c8b470d3e 0x2d1a639c5eb0d3d) (w 0x265c63ac3910bd2 0x2dfc3144c7788c2 0x15f42b78b7f8c4e 0x15cc5eb4c798732)) (q (w 0x30c62b98c3097af 0x3263dc6db0d55 0xea42c54c7d813a 0x10941e18b2298ff) (w 0x320e24188f09903 0xe42642c3db1821 0x23f425a4c8787ba 0x191454948fd8756))) (q (q (w 0x121c1c84c89871a 0x323632283909917 0x323e248848711e1 0xe425d1c4c31745) (w 0x2ee41c8496192c2 0x30ac28e4bb9932e 0xe442f18a209923 0xe341ce8bd09927)) (q (w 0x325e0268428992b 0x320a64cc3eb0ba6 0xe7c2124c838916 0x30d61ee8c349937) (w 0x2eca64eca350019 0xf9c478851d0136 0x1e1e3c3855a9767 0x15424aac34b12a9)))) (q (q (q (w 0x9343594c9f871a 0x3040ae4ca18496 0x3296094800c9947 0x940dd4ca7824e) (w 0x127c28581589953 0x32b62028a749957 0x10a2657c3c50849 0x3542584cb187d6)) (q (w 0x18ec3134cb388d2 0x147a65bc45f196b 0x182265cc46b024e 0x16944b38cbb880e) (w 0xf742124cbd887e 0x286621f8a18997f 0xe4422185b10be1 0x330e2218a789983))) (q (q (w 0x2d22618c5a51861 0x2a8c1c84b498716 0x183a662c5dd1812 0x2dec2154cc783b6) (w 0x13d25bdc3a912ce 0x2df2664c38b071e 0x33361c58ccb873a 0x17c23a9c4070ea5)) (q (w 0x1d4c53d4cbb9976 0x333e318862a8ea7 0x146a544c4051511 0x1184350862d062e) (w 0x32343344cd18c7e 0x335638e877e99a7 0x17e466bc74b0abd 0x336e1c989fc99b3)))))) (q (q (q (q (q (w 0x1642621c46b1885 0x11c266ec1b9075a 0x25c5b54cdf8906 0x2bd2670c3a9096a) (w 0x23ea671c09b0126 0x157a672c58b079e 0x17a45104b5196a2 0xbd43364ce7871e)) (q (w 0xe7c5184ce98b5a 0x33ae20683909463 0x2f72676c74b0bfd 0x23f445d4bdd91c2) (w 0xe742564cef873a 0x324a679c46519e3 0x30245be4c9392d6 0x19a267ac38b0786))) (q (q (w 0x103c34f4cf78c8e 0x16cc32f839112aa 0x323267cc48b079e 0x255435186a10bd2) (w 0x1992646c5b10b66 0x25aa67dc69d115a 0x33f62b6856b09da 0x1a8267fc0b115ad)) (q (w 0x190434f4d018c82 0xe4420786089a07 0x341e2f58afe9a0b 0x293a684c43d1509) (w 0x33e46464d0b8a6a 0x33e62b7857e991b 0x23ea204c40900bd 0x267c32c4d0d8ae6)))) (q (q (q (w 0x34460148be89a1f 0x206a689c3ab0969 0x11f41464d158cfe 0x4ec0e5820f07fe) (w 0x137c25a413b827a 0x83e2968b16827b 0xa3619b852d1349 0x12d21ffc2e11041)) (q (w 0x174a23ec79b16de 0x120c4804b178ae6 0xeac68bc4b516df 0x19dc4064d199506) (w 0x347637582289a37 0x347e085810d0d61 0x348616e833106e1 0x348e12082450d55))) (q (q (w 0xe42537ca6f0969 0x662692c5490a8a 0x2bd2693c241048a 0x120c3134d2988d2) (w 0x34b62b98d2b891a 0x11b2697c0710859 0xa643504d318906 0x239e4cd88e69a67)) (q (w 0x29c2568c61315a1 0x26c28b4a718916 0x2cc4e04d358a3a 0x6be0d7858c9383) (w 0x18da69bcaa109f5 0x26d420c4c27984e 0x13e41c684fc9a73 0x13f666a828e89f3))))) (q (q (q (q (w 0x2e1612485971709 0x23d632e88f50b01 0x335610c821b0d45 0x2c465f085731621) (w 0x30e469dc3cf0721 0x18a269ec5731a5a 0x183269fc2750c7a 0x4240ad4d418432)) (q (w 0x25b41cf83909a87 0x9c433b86369a8b 0x1bee14486fb0efe 0x10cc20b83f90bf1) (w 0x22cc3b7875f0e5a 0x105e1b987a887f3 0x146a3bfc0770851 0x110c2124d47932e))) (q (q (w 0x8640e0823c9a93 0x12c26a5c3530336 0x344425a4d4d9436 0x68c5094d4f895a) (w 0x35462c585930b2a 0x27526a9c75d0b05 0x1ea26aac19b04a6 0x1bcc1154d5795ba)) (q (w 0x3566201844c8de7 0x356e1c8848b0a35 0x12d24c0c98106e9 0x12146374d5d99be) (w 0x9fa637c51f0a3a 0x18bc3138d5f853a 0xbf617e842a9ac3 0x10aa6b1c2170341)))) (q (q (q (w 0x1194317493d927a 0x189c14e862e9acb 0x8245024d6788ca 0x359c13f862e9ad3) (w 0x2b2c6ad4d6b88ca 0x260616989809ab7 0x162c2c981d90375 0x345e68b84b69adb)) (q (w 0x12d25c0cb810ae1 0x35be1d58a830906 0x2c362e98b0d0b95 0x356a6b8c3cf0b21) (w 0x164a6adc4b1157e 0xf046374d738752 0x35de21684291aeb 0x35b26bcc3a30721))) (q (q (w 0xf9c2e94d7b8752 0x1a7c20785509afb 0x17542e74d7f8d42 0x1b9637286aa9b03) (w 0x11526c1c2491301 0x9245b84d858816 0x29b449e8af496e3 0x1bac113493d8752)) (q (w 0x361e1d485908dd7 0x36261e783c50969 0x362e38689790561 0x2af414f837d05ed) (w 0x9c530437d8cd2 0x164a530c4b70962 0x12d26c6c025004e 0x120c1c84d8f8746))))))) (q (q (q (q (q (q (w 0xe2c4938cca9b23 0xcae19587a69997 0x364e08a85410a39 0x3656003800b01bd) (w 0x21fa6cbc48508dd 0xe845224d99834e 0xe442308d46948b 0x17c41e2842a9b37)) (q (w 0x2e6c6a34d9d8886 0x16325cdc38d0a72 0x15140984d9f8b4a 0x279a6d0c5690ada) (w 0xe7c6b84da380e6 0x369e1cf896a9b4b 0xed26d4c3c50769 0x16c43044dab8786))) (q (q (w 0x17342f281a09b5b 0x2af449782970636 0x30dc5bf4daf8cd2 0xc3c2e986a10a1e) (w 0x18e431386290636 0x24bc69d86669b63 0x2746d78db11a77 0x36be31c86290c4e)) (q (w 0x101414c8b430ba1 0x17462f1869d0d3e 0x6842f283410d3d 0x19a455e892f052e) (w 0x2d0c6958dae9687 0x18a4313809d0ba2 0x183c2f945d18c72 0x199c17b819b03b6)))) (q (q (q (w 0x13ac1c888ff079e 0x34fc1aa85cd0ba6 0x2742e88d3b0636 0x23fe69586290c4e) (w 0x2d0e2e684070ba5 0x34ee3d386770f79 0x174447f8b430636 0x1b43d048ff8c52)) (q (w 0x1eaa6d8c7ab1b5f 0x33626d9c5ff086e 0x366440b4cd9886e 0x10dc69c855e9b33) (w 0x36d6060849e9a73 0x209c3fd81070fc9 0x36e6296855a9b6f 0x201a6ddc5e10b99))) (q (q (w 0x26de40e89b71652 0x20744db898f0561 0x1c0c4ed85f8936f 0x19d44114dbd8562) (w 0x36f46e0c8151b7f 0x10bc0d189b71b7b 0x36341d6842b0b26 0x165413383eb001a)) (q (w 0xec46b649b78af6 0x1fba6e1c3ef000e 0x36f443b88070212 0x10bc2ca8267136e) (w 0x164c0d18d8d0856 0x5cc1f5800d075a 0x164c688801f01ee 0x370c1f5800d075a))))) (q (q (q (q (w 0xd5418e82f7029a 0x1184244836106be 0x2a4c1c88cb7155e 0x2d0c6dd82cb0ba2) (w 0x87c10e85d50ba6 0x68449781f70b9a 0x199455e8669052e 0x18a4313809d11fe)) (q (w 0x1c9e1cc8726936f 0x201c40187fb1002 0x247c3d44cb78ffa 0xbc05689cc9a23) (w 0xb2c6d8807914ae 0x36f60608ad6805f 0x34440de802f0f45 0x20f43938840805f))) (q (q (w 0xbc42388431076 0xd542b2800d196e 0x143c1f6836106be 0x2744978b7f1742) (w 0x17541eb86290c4e 0x21044548db2805f 0x295c4e641bd908e 0x57436689db037a)) (q (w 0x19d43ff41bd9a22 0x36c40de87279016 0x3c42b68cef0f46 0xd546c482f7015a) (w 0x1654165836106be 0xf2c01784650796 0xe342d583c507a6 0x2d0c2e985cd136e)))) (q (q (q (w 0x7dc6dd85950ba2 0x19a414b81a1125e 0x27447f8665157a 0x1062017c6290c4e) (w 0x92441d41bd886e 0x17e42fd843711ff 0xf241e5866a8bf3 0x1ad635a87288cd7)) (q (w 0x1fe24dbc3991156 0x1d1265bc83b00da 0x2dd4492447d88fa 0x1e1c32d4cef8c52) (w 0x36ce5fd83b08f0f 0x164a6e1c3c7006d 0xe6441e4dc58ae6 0x15cc2c64dc79086))) (q (q (w 0x372e459857e9b93 0x193a6e6c48508d9 0xcc07b4a4b9496 0x318e631869c9b9f) (w 0x17326e8c5eb1aa9 0x104c02f4dd38bca 0x1936525864c9bab 0x183a525c5e113a9)) (q (w 0x17743054dd78892 0x376e2348a629bb3 0x2d3a6eec79b0839 0x18e434f4ddf9a56) (w 0x378e1cc88109bc3 0x282607e8a0901e9 0x154a6f2c40f0bdd 0x2a842a9c38b071a)))))) (q (q (q (q (q (w 0x1a7c6f286a09bcf 0x12c458c80da9bcb 0x25ac4cb85509bd3 0x37ae2488bcb0816) (w 0x37b61f6811d0a39 0x1146228838b08a5 0x1572229c1db0c15 0x2abc2b24def886e)) (q (w 0x165c2fd4df19a56 0x162c1e089d29be7 0xe0a6fac5b50b1a 0xe426fbc1d503a6) (w 0x2f044814df996ea 0x37ac3514bc18bba 0x16943054deb8d3e 0x37f6029812a9bf7))) (q (q (w 0x37fe323833f0d3d 0x1592700c1db0c21 0x177434f4e038892 0x381e08f851a9c0b) (w 0x11c45e880090765 0x38261a786a08767 0xba705cc371a61 0x16f259bc573166e)) (q (w 0x198c0f08e0d879e 0x383e29187fe8cc7 0x38461e783c311bd 0x66c0fa85bd0e45) (w 0xec4004846c83eb 0x38561f6800c9c27 0xe4270bc9530455 0x7fa70cc5df0b4e)))) (q (q (q (w 0xe4270dc1b506ba 0xd8c0df4e1d8b56 0x388616384b49c3f 0x202a711c3e70851) (w 0x1f12712c7f70cee 0x1f0a713c837098e 0x1f3a714c821098e 0x221a715c4c1098e)) (q (w 0x38ae71587d90986 0x218e43184d10f95 0x21b25adc38d16b5 0x213a431ce2b10c6) (w 0x2c82436c7c90986 0x15fa716c4ad078a 0xf3401b4e2f91ee 0x1a8c0228dd49c63))) (q (q (w 0x1dd26eac149029e 0x36c2719c38b15da 0xb0c6af4e35888a 0x117c2588627012a) (w 0x36726afcb751a56 0x16cc4f44d9d8716 0x319e0ba8c669c6f 0x38e625683c50cd9)) (q (w 0x1a8a48fc91f0f41 0x10dc4084e3b8bc6 0x14dc49f4e3d903a 0x15ac26a81309c7f) (w 0x390e53f856c9c83 0x2042722c0a501fd 0x11402f4e4780da 0xe42724c149029e))))) (q (q (q (q (w 0x278420686a10c92 0x103453e4649833e 0xf244568deb0d42 0x29c626d8a7094fb) (w 0x392e1c5838f09ed 0x1e92204c0490811 0x247c3d44e4d86ae 0x2d7631f8b5c923f)) (q (w 0x36b237dc6170df5 0x136424b4e4f8886 0x305e1e48c16892f 0x38e267ac3c919e9) (w 0x6141464e3989c2 0x292e0cd8a4a851b 0x277271bc19b1c6d 0x14e466849dd8716))) (q (q (w 0x386e70d82c899a3 0x1e603c800700f5 0x1ee06e800901c1 0x325206ec54d092d) (w 0x14f462740e189c2 0x17be10b85ee892f 0x2f0a52dcb7514b5 0x240954bc38046)) (q (w 0x148428d4c4f800e 0x237c2b98b3c992b 0x39461f38d76967b 0x171c02a82170405) (w 0x394e1cc85808407 0x224a72ac40307dd 0x2cb272bc85f0732 0x2fec2de4b2d85c6)))) (q (q (q (w 0x165c4534e598b1a 0x165c3d94e5b9126 0xe341c78ade9cbb 0x397e2178bb295bf) (w 0x17342e5805503fd 0x1d063a085a09cc3 0x199a054c4950151 0x165c40442a7854e)) (q (w 0x39961a986a09cc7 0x1aa26d9cdb30b25 0x147a733c00707d6 0x4b2734c5790c4a) (w 0x24c06d4e6b8126 0x17ac3268c729cdb 0x39c629a86a29cdf 0x1c22739c54914fd))) (q (q (w 0x38a440947098dae 0x16e41e58cae9ceb 0x39de2cb8658995f 0x2c6273cc4650c4d) (w 0x40c3584e7b88ca 0x47c28e4e7d820a 0x3a061f68b569cff 0x29d2326c64d0d3d)) (q (w 0x3a0e25884b70786 0x3a161e583c90cd9 0x15fa64ac4571929 0xe643fd4e878b2e) (w 0x21e1cc80869d13 0xb6426380b51425 0x14402a8a689427 0x3386670800c9d17))))))))) (q (q (q (q (q (q (q (q (w 0x2042746c2f70cd1 0x182a747c855034e 0x183a34bc6670d2e 0x16cc748c66d14fa) (w 0x37ac3064e9384b6 0x3a5632283910bd2 0x16c474a8c8d0cd1 0x180c3334c8d9d22)) (q (w 0x22f41154e918d3e 0x22f645e857e9d2b 0x1e9474bc1a70f65 0x3a6e08387e69d33) (w 0x323248ec15b123a 0x16943914e919d22 0x3a4c62c8e909d3b 0x2554646cc8d04b2))) (q (q (w 0x3a4e31c86669d23 0x19ba0f7c1ef0f69 0x2e942d14e9f89d6 0x2e960888e9a8b47) (w 0x3a4412d85b30d2d 0x32366838697991a 0x1a5a683c96b0ad1 0x19846394aff95fe)) (q (w 0x96434b860b0cc3 0x1a5e6468aff0696 0x2bfe33e86791061 0x1f2e06080b10f95) (w 0x1e72547c1a7151d 0x4243f041838306 0x1f0c0598812991b 0x5f43d847cb8f96)))) (q (q (q (w 0x3a460d389d09027 0x254e11489530831 0x224235cc6b91a85 0x356a74dc821034e) (w 0xf3c4b74ea188ca 0xf244b74ea3878a 0xfa47164ea58782 0x18ac2c28095001a)) (q (w 0x12445578e7b12de 0x29a47518391195a 0x119428d8acb1d42 0x37bc03688ee9d4f) (w 0x3aae036841c9d53 0x30415a4ead8732 0x89c01e8d689d5f 0x18542bf4eb18456))) (q (q (w 0x18c454e46158cb2 0x29ac32c89230afe 0x2f9254ec8d512ae 0x7dc6e94eb384ea) (w 0x1d763ae857e9ba7 0xada75ac24906e5 0x104c2f94eb784da 0xbb417180da8827)) (q (w 0x214a75cc00b000e 0x1b44e84ebb80da 0x1bf637e87809d7b 0x22a652a88a9108d) (w 0x30fa75fc54915d9 0x28dc5b84ec185da 0x2542584ec385a6 0x3b1e24684fa9d8b))))) (q (q (q (q (w 0x2532764c3990835 0x67c17f494d8316 0x2f3e38a8bce85ff 0xcd2765c5270e39) (w 0xf40f943318662 0x14ac293871e866b 0x3b361f685d28a4f 0xcd611383350455)) (q (w 0x3b2a266c4cd1615 0x68c5fd4b0b8a56 0x6dc5a04ecb8722 0x1d060e887409683) (w 0x388a5d7c11f175d 0x2fec1c84ecf80c2 0x3b4e0d3857e9da3 0x241a76ac46b1479))) (q (q (w 0x74c39144018802 0x3b5e1f38b1a920f 0x2c7a76cc10d0d4d 0x16943334edb87ce) (w 0x3b7e27886689dbb 0x111430785850855 0x33064ee8cc09dc3 0x177c771c3dd0b9d)) (q (w 0x3b9e1f085ce9dcb 0xf143044ee98bbe 0x2dd42364eeb94f6 0x139c2244eed8c5e) (w 0x1be61a486f889cf 0x3bbe29b8191127d 0x32124eec43d13b9 0x19a2642c38f0a66)))) (q (q (q (w 0x1a9a778c63d05d6 0x10f45764ef3817a 0x3bde1e980369deb 0x265a77cc5a91bb1) (w 0xc2c0ac4efb97b6 0x38ec1c84efd8d8e 0x3c062068aec9dff 0x15aa781c1310ac9)) (q (w 0x682782c56914fa 0x33a40d04f079782 0x3c2e2d88dd69e13 0x219a786c48d0d41) (w 0x18e435048678d02 0x3c4634a86649e1f 0x36164578d850851 0xe42435c67d10d5))) (q (q (w 0x3c4e30689d9081e 0x3bca76cc10b1db1 0x2a142b64ef3816e 0x15142a481311e2b) (w 0x15b42a48a848a8b 0x17a41c84f178ad6 0x3c6e3228a189e33 0x292278ec5730ba1)) (q (w 0x18c3574f1f95a6 0x7a41134f2180ce 0x3c8e31f86a083d3 0x3b42792c5dd0c19) (w 0x1ff2768c5730c7e 0x122c78947fd8f96 0x15a47808bcc9e27 0x183a780c5350ad6)))))) (q (q (q (q (q (w 0xbcc76f4f27888a 0x189c235827e9e53 0x3cb648982289e57 0x36ca797c5e31509) (w 0x1446bb4f318ae6 0x173a799c5d3144e 0x1a7a79ac2130436 0x37aa79bc2a3053e)) (q (w 0x2f2a79cc60d17b6 0x26847498f0f079e 0x3cf612e89d49e77 0x15cc79fc27317c9) (w 0x3b462f18ed09e83 0x196432e847b0c6d 0x3d162da83909e87 0x1e0e2cb87831be5))) (q (q (w 0x3d1e339867510e9 0x9c27a4c2d50fbd 0x1b0c08947958f2a 0x19c431a4005800a) (w 0x1c743c083fd0d26 0xb441668d270d66 0x244c11641138482 0x1e5231ac15d07fb)) (q (w 0x3043d240898112 0x1b0e29187ae8d27 0x2ca23cac6750f5d 0xce2489c0c115fa) (w 0x140c56343398e12 0x2bf61668d268e13 0x287a7a5c3370fc9 0x18940174f4d8732)))) (q (q (q (w 0x16dc3364f4f8c46 0x10d45754f518722 0x1e7a1cac395097e 0x1e543de4f538212) (w 0x1eac21b87b68f2b 0x3d5e33988809eab 0xaca7acc2750f71 0x19cc41146ff8dfe)) (q (w 0xb4c05a8a389eb7 0x122c1e784f69ebb 0x1e727afc6690cce 0x1fd27b0c7a505a6) (w 0xffc3e14e479c8e 0x29743e343ff942a 0x2d43e04a5d942a 0x1e727b1c4990f96))) (q (q (w 0x1b40ae4f658986 0x19a27b4c0b31ecf 0x3b8a7b5c64705da 0x14945644ee38bc6) (w 0x18e462f49eb93d6 0x19ec33f88969593 0x3db6060881c98bf 0x1d127b7cc870b95)) (q (w 0xb543dd4f719b96 0x227c2ee88989ee7 0x3dde14480889eeb 0x215a7bcc67f1101) (w 0x1e927bdc8510cfe 0x3dfe3dd8f7d85aa 0x171c3994f8186e2 0x924592473380aa))))) (q (q (q (q (w 0x1d3c38a8416964b 0x3e0e70a85d2882f 0x3e16592874b1bdd 0x1d2e6f7874b1605) (w 0x23604684950155 0x33b621b8ced1bdd 0x202a361c6c30f79 0xcdc4504e0f9c1e)) (q (w 0x25444884f878fde 0x1b446a14f899bde 0x160674a85809f17 0x385e0d38e171d91) (w 0x21f2045c08b1585 0x74c3054ac38cee 0x3e3e2d2866c9f1b 0x218643080c11029))) (q (q (w 0x1c227c8c97f1d5d 0x3e441ba47098a0e 0x1a2456e4f9382fe 0x1cd465546918d22) (w 0x32ae3a787450da2 0x1c2665587090ab5 0x317c43a867910f1 0x1c004812c90eb)) (q (w 0xdc44888f86825b 0x1c004813298bf 0x228433b88329957 0x44608887a69f2b) (w 0x216a7cbc6450cd1 0x16c4336485b8cfa 0x1a0c5614f998722 0x3e6e23f852e9587)))) (q (q (q (w 0xdc27cec1511b61 0xa1c0444afd95fa 0x1c0638082b69f3f 0x1e7a7d0cdb10f45) (w 0x19fc3da4fa3830a 0x3e9e2b785829f4b 0x3ea6176863d0cd1 0x3eae3cd8735010d)) (q (w 0x2252729c1a71ca5 0x3ebe4508fad8ce6 0x3d1c43e867f1135 0xb54260865c9e8f) (w 0x225433f88769f63 0x3e967d287ae912b 0x3ece450867510ed 0x1fc236dc6db1a45))) (q (q (w 0xb5442e4f499e92 0x16b43334fb59022 0x6143f24fb785ea 0x182c10e89e89f73) (w 0x33e62ca8cf893d3 0x6827ddc3931ad9 0x178c7b74fbd8366 0x32247a84fbf8722)) (q (w 0x199e31e86669913 0x20927a8c1790fc5 0x77c4ff4fc18cfa 0x20d434088969f87) (w 0x3043d6489795fe 0x3f1e1a58e6e9f8b 0x1e9a7e4c1790fc9 0x215a7e5c7b50d02))))))) (q (q (q (q (q (q (w 0x20da7e6c8270d02 0x3f3e41788331cee 0x149629289591a85 0x22620f7c1ef0f4d) (w 0x1fda7e8c8370d02 0x1e7a7e9c8050d02 0x19fc43d4fd582f2 0x19fc4394fd79132)) (q (w 0x20c27edc88b1fb3 0x19cc41c48318cee 0x1a0440d4fdd8d02 0x3f543d04fdf901a) (w 0x2014339880a9fab 0x209c03687f69fc3 0x257e561895e9fc7 0x1ffe3fb86830ffd))) (q (q (w 0x229237cc2e90df1 0x20d2452c67d0cee 0x229645288390ce2 0x21ca561c1070f3d) (w 0x17544874fe58cea 0x5e44f5490f83ce 0x3f9e7af86a093d7 0x3fa63ea8187108d)) (q (w 0x20d633d86831069 0x3fae0bf817d0f8d 0x20d4415867d10f1 0x5fc0c387c0906b) (w 0x1f3434187c490f3 0x2054341880c9fdb 0x2cc26187089fdf 0x3fc60be879c8e13)))) (q (q (q (w 0x21727f9c3991119 0x20da7fac7c909a2 0x60c3cf4ff789a2 0x2c5c10b8be08307) (w 0x3fde7fb87c49ff3 0x1e827fdc52d0fe1 0x130c4374ff19fe2 0x3fec4534ffd8fb6)) (q (w 0x350e0368d429ff7 0x15747fa8437118d 0x20c2463c5570ab6 0x16dc27b48319fba) (w 0x3ffe74989a11a56 0x3f1a4e0c3991381 0x17747304fc7833e 0x270603689c0a003))) (q (q (w 0x226e7ee88311135 0x3f7641786811115 0x14840ac88ed118d 0x231e28f85170202) (w 0x5740ac806d1b6d 0x24966478924a007 0x53a802cc8f0ca1 0xd2402c82210702)) (q (w 0xe062c484b68443 0xea43128ce50969 0x1640a6458995ea 0x88611080510692) (w 0x4460ac81110f5d 0x34e2672c38f09fd 0xea425a500780da 0x402e0fe85d2a013))))) (q (q (q (q (w 0x2142433c8671051 0x13fa806c8270d06 0x13fe25884b70786 0x2a9a807c3a91201) (w 0x97a553c02b0952 0x2ed41c150118436 0x4244155013831a 0x1a043da50158fc2)) (q (w 0x2bc446487e6a02f 0x24ae495822895e3 0x406619d818d0705 0x406e3ea84c310d1) (w 0x38c280ec1231d41 0x87c209501f8036 0x236154808c8827 0x22a2154c6871061))) (q (q (w 0xab47b148318446 0x3d8e34b8fc69153 0x39ba4e1c5431385 0x120c56f4e6f833e) (w 0x3c2e1c68f0a95bf 0x189a089c2d50225 0x18fc4e14fc78ae6 0x83e0c2820e9387)) (q (w 0x35720bcc1790a49 0x1e72292cbc3004e 0xe4c55a4d5d898e 0x408e33887bca043) (w 0x1eea744ce891005 0xe644134d5d9aba 0x19cc3da5025905e 0xe4c51250278f7a)))) (q (q (q (w 0x40ae33d87aea053 0x19f43d3502d8f72 0x1f12818c7b9205f 0x1f5e3eb90338cfa) (w 0x40d63e986810f89 0x146c28b827b1bf9 0x389c41450378c5e 0x40e629884489c4f)) (q (w 0x1e7a81dcaed0ad9 0x304a81ec79d02ea 0x15aa274c56909d2 0x1304416503f8a6a) (w 0x131c3e848299052 0xd8c3d1504190ca 0x41161ac87a2a087 0x3fa7eacfd50f61))) (q (q (w 0x1ec2718c56d1c62 0x130443750478982 0x8cc214486f9112 0x3a942b642338b9e) (w 0x2c826f3c4db1bce 0x41262328b4b14fe 0xe42825c4650a2d 0x2fc481b504d9b1e)) (q (w 0x1a0c4394bf188ca 0x40f43d05037905e 0xe6e390839aa09f 0x1c86416867d1109) (w 0x2274828c67d1065 0x21a42608882913b 0x19f441b4869913e 0x20a2451c8a320a7)))))) (q (q (q (q (q (w 0x1c8445184c110d6 0xe6421b8aea90d7 0x415641688271147 0x1a0442b88a31101) (w 0x20a441b48a3a0aa 0x415e3408880a0ab 0x235427e5059905a 0x400e80187a089fb)) (q (w 0x231e23283ed118d 0x2e124d3c0d5134d 0x21e43fc505b85c2 0x61c3d448799fd6) (w 0x20940c387c4a0bb 0x418633b87a6a0bf 0x6fa831c35d1a75 0x249480282c9033a))) (q (q (w 0xb0c248862aa0cb 0x2692161ce830aaa 0x2292833c68b0d12 0xf9c69a506986ba) (w 0xf9c5cf8d34a0d7 0x213433b8824a0db 0x41c61ab87a8a0df 0x1ecc5c282e10f39)) (q (w 0x233e46790710f46 0x1e7a375c6eb06e5 0x14742908541178e 0x41ce3d387ab07d2) (w 0x147422b85211661 0x155c4514b318a3e 0xfb41f48fdd0982 0x1eb426089171662)))) (q (q (q (w 0xd7405688cf01a2 0x233e66b85fe9147 0x41ca66bc35d122d 0x165c12488cf086e) (w 0x35dc42d8826a0e7 0x289c28e852119da 0x11942bb889707da 0x12e426087ad0962)) (q (w 0x1e8c124859720e6 0x15044e389a490b7 0x401c42a50738a42 0x14741eb83e9200f) (w 0x223a83ac24920e6 0x1eb425884650cfa 0x200c83a84b90982 0x335c3d4885b105e))) (q (q (w 0x418c1ab88a306ca 0x247a42dc35d0f46 0x41d62ab88a386ca 0x3242dc35710b6) (w 0xf9c5864cb39966 0x41e62bb889720ef 0x11ac3178a510ae9 0x343d5907904f6)) (q (w 0x9244678437122e 0x20d283dc7a30b2e 0x269c0064cb39966 0x12e426087ad1966) (w 0x216c1ae87b320f6 0x216e1ab907520e2 0x1ed2659cf510ff1 0x1e9c3d586811c46))))) (q (q (q (q (w 0x165c467842f086e 0x1ea402589170492 0x216c1ab87a306ba 0x56c03688549ea3) (w 0x1c3423286c71cce 0x19f41b98517111e 0x3f7440189c720e6 0x9240808f51105e)) (q (w 0x245c08e812300a6 0x1e8c1ae87a90096 0x223e42d835720c6 0x231c2328cf31465) (w 0x3443e087d7206a 0x174c44b47d7815a 0x1f5c25884650aee 0x12e426084d10f5a))) (q (q (w 0x14448b8123111e 0x418c1ae885b00a6 0x130425887ac8faf 0x4084474488f8972) (w 0x18ac2b785750c62 0x1c3a463d0790c5e 0x2f1c1b9852909fa 0x209c3f2867d0652)) (q (w 0x4ac04c809b118e 0x10ec1b28beb0b2e 0x233c21784370872 0x10ee12486870b2e) (w 0x23c440183d7200d 0x41cc04d81211a6a 0x92421d800d1fba 0x2994447443b8f46)))) (q (q (q (w 0x1f5c48b843b1436 0x418c1ae885b0f52 0x1edc1ab907506ae 0x13f60fd8ecc8877) (w 0x20fa294c45f0c55 0x1f723ebc8250d06 0x216e659818502fe 0x3d2463c5410a35)) (q (w 0x1f5a4e3c0f91416 0xd8c21d4a0b82fe 0x20cc34188768877 0x10ee21d87ba94cb) (w 0x18ba5e3c5410fe1 0x325a5f5c27b08d6 0x2dcc1c84c9780aa 0x2dca659cccb16e7))) (q (q (w 0x682665ca19199a 0x17747754ccd8b6a 0x28ac10a8e6e9d9b 0x28bc6ec4eeba002) (w 0x195c16585950592 0x156c3a388d50cb6 0x1a7c35186310a42 0x7841644f518bba)) (q (w 0x17746ec89d503b2 0x28be1648a2f200f 0x408651582152001 0x8fc77dc69b1df5) (w 0x41ce1918521134a 0x1eb44d38e150a3d 0x34ca4d3c4b90982 0xf1c07d4d33853a)))))))) (q (q (q (q (q (q (q (w 0x371c41d4e158786 0x19e633c87b4a0eb 0x41d46ee50798f72 0x41cc3a2883b196e) (w 0x225a6eec5210ab6 0x15dc21d835d1dd6 0x3f2a839c36320d2 0x67c79e507b86ba)) (q (w 0x170c2488651033a 0x3413d862f0c56 0xd5c28d851f07da 0x335c839843b20f6) (w 0x41f650c84249e7b 0x409672b86772049 0x1cd424d839320fa 0x1474290855b0e8a))) (q (q (w 0x343d683ed0982 0x115c235846508c2 0x41fc1b18f3ca0ff 0x41cc66b843b06ba) (w 0x2b48014f3da0f6 0x377413d86d11ea2 0x156c602800d0e9e 0x15044cb83d707da)) (q (w 0x147c4d38a510a42 0xd7466b83570a36 0x3cf41b187a306ca 0x269e21d907b20e6) (w 0x28bc34f8f3706a5 0x2b430f862503f2 0x2cc42e585cf0a82 0x1eb41f684c11216)))) (q (q (q (w 0x269c2358465001a 0x3cf42ee835d06c6 0xd5c66b907320f6 0x14b43f141f98876) (w 0xd7441a490b909a 0x14c02586a8906b 0x37761ae8896934f 0x2f04351811906a5)) (q (w 0x172c6aa8513001a 0x37742ee8eeb1446 0x15dc834835d106a 0x20d60fc843b06ae) (w 0x355604c809b0c5d 0x7e26eec35d1235 0x145a652cddd194a 0x126c2ad84570a42))) (q (q (w 0x1b2c36387370e8a 0x3f4c0368eeb82b6 0xe6408080530246 0x347ee89a71f9a) (w 0x32943d187ad0982 0x3f4a4d3cddd03f2 0x156c3a786d102b2 0x32942689034994b)) (q (w 0x14f474180ad01a2 0x47428b8bf10a42 0x25dc567800d00a6 0x355408089a708ca) (w 0x7e441a85751bba 0x19dc42f40d186c6 0x38947f1806d134f 0x40947128eeb159f))))) (q (q (q (q (w 0x2fc63d68e670982 0x2fc423282c30a2d 0x4742e785dd0bbe 0x14c02580510246) (w 0x155c1ae87a3001a 0x34421d81f90202 0xe22161ccd7106a 0xeec23b845b07f6)) (q (w 0x195c24d855b0abe 0x1b1c46a87370e8a 0x3894567815b0d96 0x1e8c2809065204a) (w 0x144c79a43898c62 0x401c0ed81a119aa 0x1eb222dc641145e 0x116c8328a630712))) (q (q (w 0x49c090862b111e 0x1f404c80930136 0x7e4080843b0586 0x335c41a80d10c26) (w 0x61c3ce407d86c6 0x7e61ab88a281a3 0x1ffa03ec07d0aae 0x3e8c3d442c39416)) (q (w 0x10ee6318e648713 0x2a1222dc365189d 0x31bc55a483587b6 0x25b44b0488f87ce) (w 0x4fe09f8ab89147 0x246b784711505 0x149600485249417 0x28be1c585e316cd)))) (q (q (q (w 0x14a25f8c36500ed 0x13c21545298c7e 0x4c422f8a5e994b 0x11a43174a5f887a) (w 0xf8c28b4cd584f6 0x377624480f69adf 0x1472712c39d1175 0x25ca732c3e30252)) (q (w 0x32c24b9c9110492 0x119c51e4cb180de 0x35be6b78ad4947b 0x3bae56a83ed0a2d) (w 0x2daa79ec45d0261 0x2b41594f5188be 0x401e1ed8a7ea007 0x1ea26a6cd4d0a35))) (q (q (w 0xeb4006506585aa 0x1ff645487fca0d3 0x41ce21e89c30261 0x7c0dd507f888a) (w 0x16441ea89d3046a 0x1e8a00fc5a70c1e 0x10145bd508186be 0x325c0ff508392ce)) (q (w 0x3c44d08552a10b 0x69c4914553831e 0x29fc2328b4aa10f 0x1592649c4d51926) (w 0x131c3e450899516 0x42360c0879ea117 0x421e40e90871119 0x2fd2257c3a5095d)))))) (q (q (q (q (q (w 0x35e44b74bf58246 0x2af45488628a11f 0x170c21250918cd2 0x42562d28c38a127) (w 0x16942c681d31c6d 0x62c2b44e379d3a 0x42666928568a12f 0x12b284dc3f30859)) (q (w 0xd9c3d1509d8782 0x10f45768568a13f 0x428e2308b62a143 0x2892209c4130b9d) (w 0xa8405550a5875a 0x172a853c0f701fa 0x42343ce50a9881a 0x42ae52e880ea11b))) (q (q (w 0x32dc4218e91101d 0x8c25a4e918ff2 0x5dc3cf50ad804e 0x1f3c4098800a15f) (w 0x5fc42248139fe2 0x1fe2402c8051102 0x5d63f187c702ea 0x3542440c17b0f7d)) (q (w 0x3443d84d5185b2 0x1e3e205878e81a3 0x3fc6205840f14f5 0x1e3e2028f350f1d) (w 0x189a3b6c0950ed9 0x3aa2858c6650b0a 0x3c5a859c17d0162 0x42c42564f178322)))) (q (q (q (w 0x22060bb8880a16b 0x2f764a683c117b9 0x427a1d2c3a51231 0x5dc40049198492) (w 0x216e42d88410fd2 0x12c46b080950c5d 0x42e67108ad2a16f 0x3da85dc98502b1)) (q (w 0x2f6a85ec0a3018e 0x2f8c2a850bf8bba 0x43066008573081e 0x201a64fc38b193d) (w 0x1ea2861c7fb086e 0x9241b750c581a2 0x18a415e9090a18f 0x36242ba8cfd0aa6))) (q (q (w 0x26844b585ab0796 0x2cda15ec6390cca 0x1a0c43850c98c72 0x244435b85f8a197) (w 0x12d40148d6c8bf3 0x43362b983a317f6 0x17746068c050721 0x9fc4978e44981b)) (q (w 0x43466f58a7aa19f 0x20ea869c4db12d5 0x43047f84fb99f72 0xffc1ba50d5993e) (w 0x3fa621b8fe8a1af 0x43662ad85591f72 0x1f7286dc3610f4d 0x5d444087c10302))))) (q (q (q (q (w 0x3d2e7a5885e82eb 0x30ea86ed08d0f51 0x319a61dcff114fe 0x1fc440488210212) (w 0xb4c40e4c678fb2 0x245486d50df8faa 0x43861af87a6a1b7 0x4382762cec51bd1)) (q (w 0x33c6014915922a 0x438e1b0891ea1c3 0x43961d781b70b25 0x512873c2010641) (w 0x7542c8495d92ba 0x33b61248ceca1d3 0x37ba20bc4170ab9 0x2c43ce50eb929e))) (q (q (w 0x2a72877c7a521db 0x122c5904a9d85aa 0x69c40e50f1890a 0x43d612490f3911a) (w 0x12446388abd1d19 0x38448664e8d890a 0x37bc056847ca19b 0x222a23ec4371d52)) (q (w 0x26147b350f78cfe 0x43e633f8844930b 0x1af438750fb907e 0x2142648718a1fb) (w 0x166c2ad806b00ca 0x253c1158923056a 0x1c4c4718979153a 0x69c1ba870d0e1e)))) (q (q (q (w 0xd8442d44c985aa 0xd7c86683908b37 0x15cc8608be30a8e 0x317238cc9170f2a) (w 0x303419f8341199a 0x1e542a185471876 0x244454e870e9877 0x21542cb88111d1e)) (q (w 0x15b421785fe999b 0x333454e81730ee2 0x434c2cb82491d1e 0x3ed4408885910aa) (w 0x2a723b8c83b10ba 0x69c3dd90c18b2e 0xdd438787b70f66 0x1e8c5ee8a5d14ae))) (q (q (w 0x1fac6a1880294bb 0x350c0d390c09a87 0x2444386870f0d8e 0x1b435c4d4385aa) (w 0x350c3f888091d36 0x1e8c52e87b70492 0x2444860870e8d73 0x21cc43b82d5034e)) (q (w 0x151c4b586b910f6 0x30ec1af87a30ee2 0x1e547d28719122e 0x423235cc7a50f52) (w 0x25ac85787a117ba 0x1ae43d487950a8e 0x3ed466688588d73 0x20c4264477190ba))))))) (q (q (q (q (q (q (w 0x148444f888d1106 0x2a72264c77107ea 0x21fc45f870f034e 0x297616a8f891222) (w 0x1dc429084c90f76 0x20742cb8cec8993 0x20845eec8171032 0x1e8c86a87710992)) (q (w 0x1484878835f0aa2 0x3e9438c89170f2a 0x214a264c6b9193e 0x3e8c3d84c3b9f72) (w 0x1daa264c6b90992 0x176e2b885db0e2e 0x21c2264c4c90f51 0x345440a46b99ef2))) (q (q (w 0x15c46a990868ed7 0x1abc190875504ce 0xe4c01c81fd0236 0x138c1d284b5001a) (w 0x2dc74187d508d2 0x261405680b1017a 0x29744468807034e 0x16fc309852105aa)) (q (w 0x37bc03689a294bb 0x221c74d88090492 0x29745ee49a3913e 0x43343b883611346) (w 0x3e94606835f0f46 0x152c2a6854f0a42 0x132448b83431796 0x152c87147718f2a)))) (q (q (q (w 0x1e542648771122e 0x11f427187c68ee3 0x211c3fc8cb72166 0x153c2908c0d06c2) (w 0x210441d83430a9a 0x11f63ca8bcb0a96 0x1e8a4d1c56f1ee1 0x245c87c835f08fa)) (q (w 0x13243b8880f107e 0x13242a5891721c6 0x19fc3e6447d8f2a 0xd5423e44c98fa6) (w 0x1774868447d922e 0xaf626e82bc8ee3 0x105a52ec48b1d19 0x1ec441881831eaa))) (q (q (w 0x380474944178f46 0x102c20b81a10b66 0xc8c34d833f0682 0x148452e8d7f0aa2) (w 0x11f415e8639122e 0x35fa20bc9150f2a 0x245c8788a5d9846 0x327c3ca847d0c72)) (q (w 0x42d42428a5c97bb 0x268455e82ed17ba 0x245c15e841709ca 0xaf63ca847d0c72) (w 0x36c2e2812d0641 0x154c1be81651bc2 0x36242348f4f19fa 0x25ac3328e2d0796))))) (q (q (q (q (w 0x1c6431c891709ba 0x1e5423e82bd0ba2 0x69c06889b0825b 0x20c440b884110fe) (w 0x105e2d9860882cb 0x20fc3f18f8b0ff1 0x59486c89a50e9e 0x216c20b88311b62)) (q (w 0x2af425c84e521b6 0xcfc1a0840b0342 0x35fc2a883230d36 0x1e8c0968c9f21e2) (w 0x18e448b852106be 0x1e5423e82bd0e32 0x2572096c91706aa 0x36241d280ed01e2))) (q (q (w 0x87c4d6909104fa 0x16c479d8de50aea 0xd0c61b86650b56 0x55c40341658c72) (w 0x3a443d88f550bf2 0x2b448f88311b62 0xc841b081011b12 0x6841af82750f46)) (q (w 0x5942e885e50b8a 0xb2c55d85d50a42 0x16ac2a585951e76 0x153c61b86650b62) (w 0xd541a18bcb0c72 0x153c2a6854b18da 0x1e5448b847d025a 0x20ec4e687fa825b)))) (q (q (q (w 0x245c1ae812c82af 0x59645b8eb4825b 0xeca10fd0af0f41 0xaf60968b2121e2) (w 0xece6928e731831 0x8fc03081a30479 0x1c1c1ba815d056a 0xaf223ec7150da2)) (q (w 0x1ff43fa42bd9516 0x20d464047198f96 0x9723fec4dd088a 0xae4497437b86f6) (w 0x20d60d387008573 0x19b23a6c74d16fd 0x16c410d86651402 0x1832497cf0b1b5a))) (q (q (w 0x18aa4aec5e11e6a 0x18ec24286691522 0x29764c484a29403 0xf52548c3990945) (w 0x24ba013c0270036 0x151c224896b150a 0x36c46de492f8a86 0x111c3008b5e9577)) (q (w 0x5644648c8c97bb 0x30361ed89669193 0xeca292c0230a49 0x133c38f43b38a6e) (w 0xa8c17b44cb8996 0x133e75a90428547 0xe42611c8b702b5 0x3646894c6d880e)))))) (q (q (q (q (q (w 0x19a42d88c8a991b 0x1b420d4c8b8cda 0x33b64dd81bc999b 0x572689cd890b71) (w 0x10dc5774d159e5a 0x43f40734d439ece 0x7246b44d539222 0x8a404180410032)) (q (w 0x1aec0ae815b0456 0x2bd20e4c28b0da2 0x1043584d6988ce 0x8ac11480830032) (w 0x1b1c4718f6702b6 0x17ac6a0401980da 0x1ac63228b448107 0x2b9a6a0c9b50ab9))) (q (q (w 0xdca10dcb6d0436 0x72638a83750392 0x2bc073807f02b1 0x2be2ca8fb080ff) (w 0x173a6d6c54b1e09 0x1b440ae4e01881a 0x235438687729d1b 0x2ea23b9c6cb0d8e)) (q (w 0x10e45974ba98e1a 0x1674833847f052a 0x197432d855f0ab6 0x1c3c38988d5129e) (w 0x92417089111aa6 0x157c4da841a852b 0x1bf41384439886e 0xcdc75a459d8c6e)))) (q (q (q (w 0x1b2c4ab8eae8dfb 0xf241e18ab4936b 0x115c39a849e9aa7 0x3c2e52e815e9e0b) (w 0x2dca796c9830941 0xe3c2238c3d0b52 0x3d1462e4c3d8716 0x19a414f86a098bb)) (q (w 0x10141f74f458c8e 0xa7c55e87509ee3 0x176433447518cd2 0x369e6d38b7c9ef3) (w 0x28641c88b6d1691 0x16cc6634f8b9c9e 0x17a42d88b96998f 0x3c943068ae70c1e))) (q (q (w 0x393c2d88f10972f 0x1c640ac4e4f932e 0x3e8e00781f09e23 0x3ee63e380b5101d) (w 0x3da1ffc3ff2155 0x6242b440ab8156 0x38b433250678a96 0x341a843cb451c5b)) (q (w 0x152c0ca4d078eea 0x2de65bc8418a123 0x1072855cb0f0d39 0x1cdc39584a31776) (w 0x328c06086cb0d9a 0x314e2f58c529777 0x26e45998c570af1 0x86c0d04c578b66))))) (q (q (q (q (w 0x315c32387ab1432 0x3162358cb450d62 0x19b433285eb198e 0x16cc5bb4c598c12) (w 0x2d5462c4b7798b2 0x2bdc4b6887496ab 0x198433486450722 0x84c6f085771456)) (q (w 0x2ddc5aa80830c1a 0x19860068c590b62 0x225a3bfc4050efd 0x378443ac5771456) (w 0x18345aa82130106 0x1dfc1c850af96ee 0x1a7c351864506c2 0x16c4330800b215e))) (q (q (w 0x20c306825318b2 0x2c6a330cb7716aa 0x19141c8877f880a 0x31642d8869f0d46) (w 0x2ddc5aa80830cc2 0x3ae473590e68cc3 0xd7c5cb8e8306c2 0x17743018d7f090a)) (q (w 0x393c5e5896b0bd2 0x31642d88c4b1bfe 0x19a414f8297033e 0x225a5aac6610c8e) (w 0x1e9a44bcb550bba 0x265c3504b55974a 0x19a444b8f3696ef 0x35fa44bc6610c8e)))) (q (q (q (w 0x3c3c5008bcb12d6 0xa7c1718b77112e 0x19843238f6b0cd2 0x1ac462c85b10b66) (w 0x253c2ae87b08cc3 0x247c3d483710e26 0x1984222842f0646 0xb2c7cb8a18912f)) (q (w 0x1fa244bc661112e 0x2806420882d0f12 0x68422185eb1bd5 0x26e43008de0972f) (w 0x28645e58a52974b 0x225c5cb4a538886 0x191455e48978cc2 0x225e33088971432))) (q (q (w 0x19a2464c8c91055 0x23225cbc647053e 0x2c3c6ff48c995e2 0x1d3c36886471192) (w 0x1c62578c42f0aba 0x21c262cc0ad14ee 0x316457888850cf6 0x19a424282ed05c6)) (q (w 0x2e945298b770d42 0x191c3d08a19172e 0x111448f8443112e 0x17ac34e48858cc2) (w 0xa7c55e85210342 0x148478d86a10cd2 0x22163308885112f 0x3de42d984530cdd)))))))))) (q (q (q (q (q (q (q (w 0x1f5a229c69b0d32 0x15743a7871506e2 0x173c210817102e6 0x15d413f80990eda) (w 0x28642428aaf0c56 0x1a6c4d08c610596 0xd0410a87b1033e 0x10bc191869908a6)) (q (w 0x21d4222844306ca 0x10862298341042a 0x110c78d8b0f1bd5 0x17746f544218842) (w 0x108478d90aa88a7 0x3444204421912e 0x1c84d41838306 0x198421088848cdf))) (q (q (w 0x100c5af44218d62 0x85435146618b96 0x1ac62f58a2b0f1e 0x157243ac4210f55) (w 0x5ec4c048978a42 0x3bcc0ac4a538162 0x224a0bbc17700c6 0x9245de4af19fca)) (q (w 0x2cfc1e0858a961f 0x2e5e7da883a967f 0x2ce26380b3093d 0x13a2566c17b1599) (w 0x156a5d2ce331a4a 0x17dc2af4c598a46 0x1c343a2865d06ea 0x17de36586c711aa)))) (q (q (q (w 0x251a6f5c2cb1f11 0x574363870d15fa 0xe341e480aa95fb 0xa9e14f82a68157) (w 0x19b2175c2eb0ccd 0x3472151c6650546 0x1996124891100da 0x2682333c24914a5)) (q (w 0x4944b84d1d89d6 0x25c604e8280824b 0x4c2727c4370abd 0x39ae2b286a10c8a) (w 0x37960cf86471bc9 0x1e0e31885d50f05 0x375a132c19d04c9 0x3ae64b585430b4e))) (q (q (w 0x13da5d6c1cf1759 0x63c5d24ef38916 0x8fc2ca88da974b 0x315a46dc60d0c12) (w 0x1774351864d115a 0x15dc2d48935033a 0x30ac5d74f1b8af2 0xf340cb80aa975f)) (q (w 0x188c18e851a8157 0x144404d846c9ef3 0x276478c4f97890a 0x18ac0ed84830c16) (w 0x18e42d98e931372 0x1c342b78dca83b7 0x15cc1e08df89b97 0x17743514df991be))))) (q (q (q (q (w 0x3f9620284249e33 0x2aca84dc06102b5 0x31bc28f8ad308d6 0x109421689b32157) (w 0x124418e862a9367 0x2b4c6158391189e 0x14444d98073004a 0x1094205842d2156)) (q (w 0x26c44e887f89367 0x3ec48f88311152 0xc8419182a506aa 0x26746518fd29153) (w 0x7bc11650ab8de2 0x5cc07e881283df 0x75445481ef2156 0xf3456981a30376))) (q (q (w 0x1e8c3d680e30886 0x2c5c5348c6f1cd2 0x1e946b688ad12c6 0x2c026806f0096) (w 0x18421289b3000e 0x28a440c41ef885a 0x2d8409848a99042 0xf645f387249367)) (q (w 0x3eac24d838708b2 0x1a0c340879b0e6a 0xe1e1cc855f0e8a 0x4410682911409) (w 0xdd403f80e7039a 0x32b2008c15d01d2 0x736214842b0786 0x146a148c4db1925)))) (q (q (q (w 0xdc222cc5171bfa 0xb5441240118022 0x3fac42044db906e 0x66c2f589d48e4b) (w 0x89e124822697cf 0x324e368815d0f41 0x3e2a6feccc510e9 0x1adc5924f8b8bbe)) (q (w 0x1a8c10a85cc8d6f 0xdcc18289089f57 0x41327f5c7150d76 0x323c481504d88ba) (w 0x42ae2218a19132e 0x42be4958307141d 0xc141868c2306e5 0x924611c06d215e))) (q (q (w 0x3cce1f38f32a16b 0x42bc0ad830502c9 0xf8451941658492 0x1adc75a50c191c2) (w 0x3c940ef89348d6f 0x25c04880faa19b 0x13ac17a894108de 0x16dc1c6838b006a)) (q (w 0x43461f388ae8b6f 0x1d3a869c5050831 0x9246f790d58392 0x2c44e650d980da) (w 0x63c2b550e385a6 0x2b0449150e78a96 0x5ec67f4ac185aa 0x43c66ec887699ff)))))) (q (q (q (q (q (w 0x29d267fc2d319fd 0xf4607a80f907a2 0x239253ac0b51d85 0x178c74f48e5886e) (w 0x191e1768dff0c8e 0x69c0368e951e99 0x3a7e16982b49d2b 0x43c62ca859721e1)) (q (w 0x18563b0878d0c29 0x43e60608a5d1945 0x2002789c8ad1e25 0x3d543d84cd999b2) (w 0x20040bd87249eab 0x380243cc8790f9e 0x406c4414e018806 0x43f62438470a037))) (q (q (w 0xdca66cccd9100d 0x21627c3c8471f0e 0x383c40048ff91fe 0x3d9c4dd8eaa9c1f) (w 0x43fe03688029377 0x440641786771125 0x1d0210dc4e70435 0x18474643bb8776)) (q (w 0x23be03088ee89cf 0x12344ec844909ed 0x2b9e76e8f8f15ce 0x130c746c0b50941) (w 0x10b4201842aa207 0x15ac67a896aa20b 0x441e2228965207e 0x44261c984570935)))) (q (q (q (w 0xea423480d5096d 0x443622b8ac6a217 0xdc44258a8d0f8d 0x1b2c36388d50e1a) (w 0x1f1c5ca883c951b 0x23644884b958ff2 0x13043b98b2891b3 0x6dc5fd510f85aa)) (q (w 0x362e6c58910a223 0x2dde1c6864516ed 0x157a889c4c10ab5 0x1b40e451158982) (w 0xe3422e8d46a22f 0x2eee1cc8bbaa233 0x108620a8c370841 0x2ffe190835f17fd))) (q (q (w 0x211288dc6730f79 0x415288ec8250d02 0x14d42b45057a0ae 0x130482b511f8316) (w 0x15d282bc6530f5a 0xe066b284650702 0x265a890cab71401 0x118431551238b56)) (q (w 0x13bc2b251258c7e 0x231c42d44ef8796 0x44a61498baca24f 0x44ae3f086810fd9) (w 0x15043518bff0a39 0x1ec25ffc343023e 0x166a896c173207e 0xd5442d459b867a))))) (q (q (q (q (w 0x155c5ff912f86c2 0x1ea2896cfcb225a 0x166c0929131843e 0x4965ff8173067a) (w 0x2ae4351863f19d5 0x49489785351542 0x44b40b9907917fe 0x4968138fa51f96)) (q (w 0x21d219ec6390c4d 0x7dc6dd459b8d2e 0x270e1c789c290eb 0x35ba673c53d19cd) (w 0x27147754d6f938a 0xe961c583a4938b 0x3fc2775c17b21c5 0x1a5c6fe4ff18716))) (q (q (w 0x438e00388ba9bfb 0x154a384c17d0e11 0xdac2fc455389e2 0x43660bf90d88bf3) (w 0xa52887c17f221d 0xdb4089429589a2 0x1f6329807c8227 0x2f72148c4dd0521)) (q (w 0x137c73d4bdd888a 0x12dc1d78574a25b 0x1eb405684651aca 0x49483c8b2902b2) (w 0x44ce2728e7aa25f 0x22e24f808b0cb5 0x3dda7adcf5b1035 0x3abc5ac865b002a)))) (q (q (q (w 0x100c2b240158076 0x3d5e7ab88889eef 0x44d644c8673114d 0xa2424080810b39) (w 0xb6450e80e70566 0x1c1c36084c7016a 0x120639a87850e7a 0x212c49984c11661)) (q (w 0x16b42ba459d8a02 0x44e61b08fcaa26f 0x3f2a89dcbab093d 0x13043c3513d86aa) (w 0x103c2f78320a27f 0x30943508de11f2e 0x26e455e85750b4a 0x409c83c89ad0c72))) (q (q (w 0x1eec8a0cfcb0932 0x44e43d051438972 0x1a842078de0a28b 0x16ac6128391228f) (w 0x6ea8a4c6390b5a 0x8040ed8591000e 0xd7c49885ef0786 0x3e5c20783210722)) (q (w 0x126483d86a11bc2 0x450424191490c72 0x409c7e589ad0aea 0x147487d41dba0f2) (w 0x2d9c38a840706e2 0x13dc080873d0a8e 0xf0c563849f0722 0x75417a85910e32))))))) (q (q (q (q (q (w 0xb2c0ed8323184a 0x120c8a291491d26 0x26b431c91410aea 0x41e422b91430f76) (w 0x1264813812520f6 0x76e7e5913d2272 0x76c81389430f75 0x9448041dba0f2)) (q (w 0x35bc76a8ad5001a 0x15d42c883c30716 0xf0c1e790790c5e 0x217403081cc8403) (w 0x1d3c12490d90392 0x227c1af855b0f46 0x1a5429a8a49110e 0x4941e482010a42))) (q (q (w 0x409c31f89431fae 0x12e483c862f0aea 0xbd6676815c839b 0x148429a913f1001) (w 0x31a66348bfc8bdf 0xb54676d07b0f49 0xe446348acaa283 0x409c7e5862b0c7e)) (q (w 0x28b43fa4c69a0f2 0xef41438bac945b 0x1c3432c865b06e2 0x1b1c120824911aa) (w 0x3d9c4e68dbd0d96 0x2b528a1c0c100da 0x31a620a8c690716 0xb748a2c2411759)))) (q (q (q (w 0x195c407911721b2 0x1d1c36888d51946 0x1304889806d0e9e 0x195e329899f145a) (w 0x44fc40b91431081 0xd7c3d186570bde 0x14844cb8535076e 0x18bc2ba857b18d2)) (q (w 0x41ec83c862b0c62 0x44f489c9027024a 0x205a32bc1db1f96 0x3d0a634d13f2286) (w 0x235436b8bad0efa 0xa240d282410492 0x36f44c289cd0d96 0x31a43d280c11946))) (q (q (w 0x1b42bd83b70d0e 0x203c060859c8513 0x148432986870512 0xccc5d642898a6a) (w 0xdc41ba865d065e 0x1d3c3a3871511aa 0x1f7426091131f12 0x148414487f91002)) (q (w 0x15ec1db85410a6a 0x444a144c6132102 0x1fe4400837112a2 0x2a460608a908b3b) (w 0x205c43f839921f1 0x18c42f7913f00da 0x15d41af86290f46 0x49483d90790512))))) (w 0x76c7e5913d2272 0x12647cb852108ae 0x195c28790270a6a 0x513))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,27202970889757340920266758),(8,435608955238943130092068502454892681674762),(10,4192962067565624963148821678747610063980158991),(12,124836680667673518697349151),(15,72846304000435343800713398),(19,8560262142083443318919),(23,9187577560622870315190),(60,113261375897743),(61,963870386419859607),(62,1035928528602734689),(63,708186330525489717430808944659),(65,1139543210836074669),(67,56831271426894235342291427456484769871),(68,34456525915544701768908806),(69,511841506800300719987525046715560516452374),(70,134700644655253),(84,1103480874954039442),(85,37222623403294738514029096421941231762),(87,113647623771502378138214455),(89,12618117929806504124441),(104,123155503390753),(110,9335146994218279608473),(112,9187568539678377894089),(136,10552519497137359413270),(137,517249968773450285720801619279105248075823),(139,707150362641645626),(146,15704932385),(150,1094496220117393614),(151,981886983952629915),(152,123709286916303),(157,386576056749472643801173466243810168381466),(158,1013428126947156118),(159,76473561115163589048770715),(171,4178651795082777512440015679045646),(178,279794096099992167325771186190),(186,864778000343957537),(187,7890565457170044954704782051983375),(188,3579078221848289452046),(193,1008911880117485601),(204,222104838832168),(215,1044962122311000233),(222,12322934001327489499150),(228,130868618266211813188427790),(230,40712353992089756170376490841924968479),(237,128654806810711),(244,11142099159290017587238),(247,4929197528786737898674918973161646),(248,32340684347767820887670790),(250,5030631863957386563715866889134251),(252,15033884705),(256,4746628607068471912232132890026162),(257,130305752514731),(263,4612122915974116999197),(269,9187573055923462873261),(271,86871888109601),(272,584374196584054767858239045771),(275,11142342363015744405542),(281,71335294263840300300902575),(304,131954281685166),(305,1013430876934234263),(306,131954281717937),(324,579422739617670902586951721016),(326,4612122915974116933661),(327,931043344219167655751412547668),(328,9335110970919221928151),(330,2454453846526542553223684694417430),(337,75264192533143952200892568),(338,121508719665298),(339,136904768463029),(340,15704998013),(348,102266997989522),(350,69521536658088626178605256),(353,8043645209531005018145),(373,1121529913448865973),(378,279803768244540444497489870862),(381,1116998273120780440),(382,70730204160228680669446282),(383,1116998273120706712),(394,851278747542053002),(405,1135009371148263485),(406,7084252354570109820987),(408,1842040971433844776),(410,747805852612901954708832616486),(412,37478951172067865624117276),(414,1139547611231699154),(445,797232803100295329),(446,75264635255000071962632344),(448,73450877604221746274427030),(451,18943588268311194510422012578471608343),(452,105563586043937),(458,3579060206902842753046),(461,25994783138088232987738118),(466,118210990121095),(473,8929264586899236511901),(477,36271648864106050285371436),(488,66800678634040638034854036),(492,827043686533867342118183862342),(504,70730278001249820706291850),(508,13245271208861257801798),(510,1292558934397468686),(511,1116998272919207993),(512,37480722275694266527842348),(516,13624508557),(521,9298240006266356580493),(523,1121528814205796521),(528,76473745654659724246352064),(540,34155733468823776454246414),(541,76473561092630749182853276),(548,132506252378321),(552,131956429430990),(553,9335137998013873062076),(556,66499000698567076326113426),(557,837770146475106439),(574,8782716688776668839248514517295126),(576,6957173539756478022558477596229657),(587,1139539913039519931),(599,7969961829224621981831),(612,128657491427352),(613,1837521980254421017),(614,12987052816778052313120),(615,11806740428032691372064),(621,9150449853946866901047),(627,1950137255880548374),(628,1085491220019675289),(629,136903761952921),(631,1049462423001047193),(636,1117015867454570648),(638,1058470171944280203),(639,74961665925842512922214550),(658,1089990971020664967),(659,1837537373954220104),(660,1139544310817661106),(663,37480131907821365445066780),(674,9187491980133442781341),(681,5050921698178590426475167734767767),(704,31435871654537908059422734),(708,614091710584567810178229362838),(717,1139547611097399374),(718,37222278495847171376844260680000602142),(721,36271907132035531643879464),(731,9187568535829147361433),(744,9335174031210683580598),(747,37783101318056363772248104),(748,103916265373864),(749,37480906756652950337716268),(755,71032730754029767500349595),(760,9298244509318241714380),(763,710614156725252678529719926816),(764,4178456185445957092522482012119072),(778,130568453148416927244681254),(794,14206428078128464511811598),(803,76473745627647470988599449),(804,72544293924475519219761333),(806,9335169527061367193780),(811,8634062630275131301967),(816,8707921672962785812686),(817,131957033476281),(818,279798327561762288056119066655),(819,34154552728566677006180377),(821,1121530461661241528),(823,70730204160229230425260167),(828,1917043),(834,15053101673180065120314),(840,37783396393906147640672288),(841,100061396852759),(843,139104932995265),(851,213856219643910),(852,8486466158039661658246),(853,213308745809960),(854,34456525915544702910005266),(855,222652312666118),(856,9335137998015013953709),(857,224853617901608),(858,1508763056686546982),(859,279807093454649707523289243680),(860,128657894621280),(861,3547439),(862,3449113),(863,3514649),(864,3547417),(865,138553095626845),(866,3416349),(867,3383583),(871,6774587278111916776881606179225670),(872,3547423),(873,216057524879400),(874,218256548134952),(875,220455571390504),(876,14610379815411035881530),(877,1598813605334491183),(878,990912328437547147),(879,3186983),(882,164380478373928),(885,19647258394225192691089440),(887,3481903),(889,34155991687194967395319822),(891,3186995),(892,869298644347756697),(893,1819518576525467666),(894,96718677764131256539545629),(895,1589801458478759958),(896,16624574905800796888285198),(899,3547447),(900,436899197472727065),(901,1090000867430719627),(906,3547457),(907,3252579),(908,963870386419859479),(909,1085496717980950733),(910,222656742391880),(911,224306009833544),(912,133055940870240),(913,8560329705972183711912),(914,8265006119717513207839),(915,138553096126494),(917,3481935),(918,3514703),(920,1121530461929537689),(921,130305953980587),(922,3383639),(923,3449175),(925,3514711),(927,3318105),(928,36271648864101102483046444),(929,36573289955642605348159528),(933,34156139369260889183739936),(934,616567590146571189319584022696),(936,1121530462130905259),(937,623996742093032377856596467912),(940,2941281),(941,2941263),(942,1400676665629884454),(948,1445708812874612768),(949,128657491673142),(950,102266997989527),(952,76473708761182573486997692),(953,710654055225011279457386168352),(954,1085491219751575712),(955,29319698112943136233275424),(959,995409880751382663),(961,7627097208897392872371151748735037),(963,36574286124867380446691360),(964,11806208973589243494429),(967,1085496717645291693),(968,34156139261156903793066016),(969,1085473625149415596),(970,2064602),(972,132504104632497),(973,3383631),(997,963870386016215063),(1003,119859653853248),(1022,75264524637605818181296335),(1023,119859250970654),(1026,8634085138376321482785),(1033,123155906756641),(1044,8265105217604838694970),(1048,131954280636463),(1050,31131869222130632009891854),(1069,1008911880251736097),(1072,8043744286519219970071),(1073,1117015867252736089),(1075,128657223270486),(1076,9150666047630171045977),(1077,9150675054829426393177),(1078,7896134288640320413774),(1079,9298167937122211668057),(1082,1085496717980688557),(1084,1008911880251703329),(1088,702645109115854879),(1090,626472924402976964624937893966),(1095,8670956116774760267930),(1098,131957100593264),(1099,1585388571379499040),(1101,16913350842),(1102,133057014612080),(1105,5132066196407619980652129329676442),(1106,16913416378),(1108,931005871429744064899861381174),(1109,100949475365906288218857546),(1110,14832836817),(1111,113813011112078),(1112,968358042658816138),(1113,3383655),(1114,2941249),(1115,2629919),(1116,1445673074652561430),(1117,7674777888649368551558),(1118,1364647868610920486),(1119,9150621011627119288416),(1120,9150621011629736509529),(1121,69518842983037269615321177),(1122,3088695),(1123,1139531116342124698),(1124,86446239720617418101612566),(1125,783720354011013254),(1126,1058448728246075526),(1127,34155991763778153507848224),(1128,2941215),(1129,1292568830941724704),(1130,3449209),(1131,3088705),(1132,299616552525263421529146122272),(1133,596758433233301089616807788576),(1134,9150593986187708997784),(1135,1094503917638443206),(1136,119311441690777),(1137,3383599),(1138,299615645461932311582263738393),(1139,12654903332112488210463),(1140,36574286196931022469922886),(1141,83022926962826),(1142,2892063),(1143,1589849285690908694),(1144,1058466873409683663),(1145,1085473625149415592),(1146,36573843430029008950460454),(1147,3481959),(1148,1117024664621293736),(1149,9150666051479267770566),(1150,972895730972352647),(1151,8855365002462174257199),(1152,977397681265098894),(1153,1139544862318485724),(1154,954876934080757899),(1155,70126220951324129169359015),(1156,11142297321521979711530),(1157,9298023790046486437952),(1158,74055672631994579234283722),(1159,71635164107590728847581198),(1160,11806425149669892284448),(1161,26296202859679909463449626),(1162,1786031),(1163,1786042),(1164,87418758242353),(1165,15705260218),(1166,86446239585456102966550542),(1167,123158188507169),(1168,1094477525801844870),(1169,11437526296992653131814),(1170,76171477324293313964662969),(1171,118211527385238),(1172,8892366588004559020166),(1173,14508844018487257410519054),(1174,10551974489564368805902),(1175,9335174031211086225629),(1176,139104596893867),(1177,8154325639884241059904),(1178,1139543212648366288),(1179,7490080713748104462364),(1180,1139543212648120490),(1181,76472675527300427052957836),(1182,1040449725315334286),(1183,1013430877135569050),(1184,1121523864993988761),(1185,1139547611231568050),(1186,1139543212648317130),(1187,19647258394216945615552526),(1188,851266649557827642),(1189,106115288629401),(1190,1013424278857834649),(1191,3514721),(1192,2892097),(1193,24181431311148993462222862),(1194,139101174472872),(1195,3449143),(1196,1292586425543950368),(1197,120407060603014),(1198,1085496716772851885),(1199,16913219770),(1200,76473745650166570851860680),(1201,1013431426891784399),(1202,1139534415280070816),(1203,1040449725382910154),(1204,1139534414675706009),(1205,139103322218696),(1206,1139531116141191322),(1207,1094495120471548102),(1208,1089987120515678387),(1209,34154552733070276633559054),(1210,113810124980367),(1211,120407194820742),(1212,3383607),(1213,36574286156372784414244886),(1214,1445722008624758840),(1215,2629943),(1216,19647073926779507122053142),(1217,2810167),(1218,195611453197918226425913270294),(1219,76472860111866094232944800),(1220,2810143),(1221,26599578080260235488083990),(1222,3088727),(1223,2547999),(1224,17833685210871661313736710),(1225,1292563332980850710),(1226,7896026205551691227270),(1227,139103053766856),(1228,9150593984536427307062),(1229,2892119),(1230,3514655),(1231,9150593972441799458873),(1232,1139547611231617208),(1233,1589895470011703334),(1234,29319845722916825407553568),(1235,138552290164795),(1236,98416693690502),(1237,986402131471908998),(1238,1139547611231699122),(1239,1094504467595583658),(1240,19647258394225192422604814),(1241,9335147005763957432527),(1242,10588822942266880737311),(1243,279805884750272098667825020966),(1244,1139547611231748312),(1245,23879015370789649801011222),(1246,1085494517078286505),(1247,2941271),(1248,255042247670909137507758366745),(1249,9335147007963584798933),(1250,990912328639283339),(1251,55616786528941771532173446),(1252,9298212941231439749181),(1253,13208413754460270542886),(1254,19647110820264355939139598),(1255,66196252509633430609363084),(1256,14508844000472858901004302),(1257,132505111175335),(1258,9150670557827942449320),(1259,8486340030308973068315),(1260,132505715417264),(1261,3481969),(1262,8486515704233438339277),(1263,129206173802669),(1264,1135039063399211180),(1265,131956429463761),(1266,109411541598346),(1267,1040445877024571527),(1268,9298244509318241558704),(1269,29319808829440772280672285),(1270,8080646800016091431062),(1271,1116998273120780461),(1272,8634062630277010899082),(1273,864792845160399020),(1274,8486484158686758821927),(1275,968387732895285383),(1276,968361341193633926),(1277,118208171532426),(1278,113812742193233),(1279,98967926169768),(1280,792349332072929274772731658272),(1281,1135043461982617789),(1282,1918659564040838266886),(1283,113811198722191),(1284,455616342022563348727372857480),(1285,8929206034605582499975),(1286,9150639008432972570679),(1287,19647258394225192691040270),(1288,936862532081139847),(1289,4464580488031405129753),(1290,1116976274834137143),(1291,66196326350660617758793871),(1292,132505379938511),(1293,85222285721734),(1294,13872496542762075086873),(1295,13208332681418425950255),(1296,9335169527061367455956),(1297,129207784136843),(1298,1058466322848465038),(1299,129207784038539),(1300,13872496541113814548536),(1301,1139543212648317098),(1302,7084369466306188484638),(1303,1139544861915750605),(1304,1121523315976560841),(1305,1139531116342493384),(1306,986406529451647123),(1307,1445686270402904086),(1308,19647258430258388293386262),(1309,7933045819780329840787),(1310,990912328974688403),(1311,139104060407989),(1312,139104060145781),(1313,851282596369686674),(1314,1085481323139809415),(1315,87421443301514),(1316,1085497268072218825),(1317,9150670557278186635437),(1318,1013430327178813600),(1319,1085491220020134095),(1320,1058466323049865370),(1321,2398324453952576544793),(1322,131945757810735),(1323,131953072807985),(1324,3023191),(1325,9298276039463032750258),(1326,1292580927314640918),(1327,8966131047950527881366),(1328,8486470663288824971407),(1329,8486470663288824971398),(1330,131956026589296),(1331,1013428127551529110),(1332,1094495120404332698),(1333,3449191),(1334,1040449725315760270),(1335,7969961830324536705174),(1336,1013431426891849943),(1337,118211594215559),(1338,279800745413397015364444094489),(1339,995413729243439254),(1340,968388282987135177),(1341,9150670557827942711496),(1342,139102785249468),(1343,123709622509772),(1344,7084401006900703273116),(1345,968389382498336903),(1346,136904298930380),(1347,1697914241036337190),(1348,121510196502728),(1349,123709890977992),(1350,5821665632541562634455208732065824),(1351,31435871654542306642878486),(1352,103366957998188231465033759),(1353,9187577558973267247304),(1354,299608391316660265001536274438),(1355,9335151511563212128460),(1356,136355885326525),(1357,58337054090517623562469515),(1358,1042418959786412277015595376678),(1359,123709555318944),(1360,123709823721632),(1361,139104060383445),(1362,8486186851289478258712),(1363,119310837670039),(1364,101716906573991),(1365,1094495120471548054),(1366,1139539913039519898),(1367,133605831188693),(1368,1094498968963555482),(1369,91819019985034),(1370,1058466322915647686),(1371,12986944727638752886809),(1372,1139544861244612796),(1373,4178567593700861147179912358264863),(1374,136905573990569),(1375,118211594494102),(1376,36572404367797585294180384),(1377,85765866643483),(1378,1292581477406097430),(1379,26599578134303431016529942),(1380,9335174031209408135340),(1381,120410617782426),(1382,10551929459065653248025),(1383,9298086856938037305359),(1384,124807925784691),(1385,127007620407462),(1386,8634067138824709456076),(1387,16926990841650492131688462),(1388,130304812941480),(1389,11806479192865420607517),(1390,36574286084320138514333728),(1391,1080987619922960590),(1392,8855450584058294812829),(1393,9298244509318241820880),(1394,1085497268139204777),(1395,75264524642103368145567896),(1396,1544788004408262688),(1397,29319698144468883111936022),(1398,123709622419609),(1399,1292586425275514912),(1400,138553901924454),(1401,64987548258139110620332170),(1402,1040449725517127830),(1403,114363102093451),(1404,1139539913509396685),(1405,1139539913509298381),(1406,8194254430216298598464748829982734),(1407,15704998003),(1408,29319698112917294823981078),(1409,13577312604388730871887),(1410,26599578080272879938953242),(1411,623993417178057513059625566343),(1412,1085494518957400233),(1413,1824026575072108616),(1414,8670987639222433071242),(1415,34155991687204313848209440),(1416,76171292834334579537576138),(1417,837765199746654355),(1418,1058459725509836934),(1419,1094503917571096746),(1420,118761685926023),(1421,114363102478471),(1422,968389382498762887),(1423,1085491219147604103),(1424,8486475169637500305608),(1425,8486466158589753508040),(1426,111225344855148633803726895),(1427,1121520017039089872),(1428,10551929453568162258970),(1429,130307229155533),(1430,136901614297260),(1431,37481017459623294560436276),(1432,542278793642921171429886263318),(1433,1121523315976634537),(1434,101716839465128),(1435,9187577560622870356153),(1436,1121529913046130869),(1437,65894353303314524758671559),(1438,73450914556265487358607560),(1439,8560329705974331482318),(1440,1040455772629491847),(1441,129207784546474),(1442,1121530463808970968),(1443,1139547611231781084),(1444,8671005660219488985293),(1445,1058469622188753101),(1446,1058466873409683661),(1447,9298276039463033012434),(1448,36574286156395326617550880),(1449,75264118786712700272099528),(1450,981886983817388059),(1451,986403780672577675),(1452,11437373169657520209951),(1453,131955691233486),(1454,1139544312226996437),(1455,8707921672962785788108),(1456,1139544312227045589),(1457,8670983144970466771151),(1458,132506990280809),(1459,1139544861982859464),(1460,98416425255046),(1461,1040450275608510671),(1462,1121528814205984976),(1463,977397131509285006),(1464,96718234826095207838384153),(1465,76473708761179823500034248),(1466,133605831123122),(1467,1139547609620979900),(1468,24181431311140196295327758),(1469,70730683825120790760251596),(1470,8634058125577939419334),(1471,9003105606939157643476),(1472,4206335084793312657414),(1473,1445722007819452472),(1474,299615645461891771489036132384),(1475,596758433233301074223644999712),(1476,626470506182420868841535439022),(1477,1040449724778430602),(1478,571994494771515382989143064714),(1479,1085495067505336481),(1480,120960977158227),(1481,9187573047126564462797),(1482,4340911071914721138088384624066586),(1483,9150512907648506642489),(1484,1292568831210225696),(1485,1139531116543705242),(1486,1139544860908806301),(1487,9298240006267967611082),(1488,76171182131347190535807180),(1489,12618009843415447429145),(1490,132506251927705),(1491,76473450479738995181469900),(1492,1020139065046356348182167224352),(1493,849303339624973870246088081440),(1494,33853797224871843798065196),(1495,8670956116774760177821),(1496,936862535503724682),(1497,1058466873409667279),(1498,106115557032093),(1499,708168201471382084932696539167),(1500,9335174027361318961352),(1501,4462672361673624434188937089769486),(1502,34155991687204313848217632),(1503,13208337187768711700559),(1504,1139543212648267957),(1505,118211594018951),(1506,1062978719844114637),(1507,9335169515515353694236),(1508,931039717331005828323848421448),(1509,139103053611165),(1510,9335169527061367455961),(1511,15975317252734481530905),(1512,8929206035155875692742),(1513,1085494518957547718),(1514,8966203116541158547657),(1515,9187573052624927908041),(1516,132506990485703),(1517,132506990485680),(1518,72846451650959024357851345),(1519,76171477315286115515269330),(1520,1094504467595583690),(1521,1139544311555875029),(1522,1139544311555596466),(1523,9335169526511208628397),(1524,116008611299462),(1525,1094498968963309715),(1526,29319845722916825407619104),(1527,8892371093253520957623),(1528,824254398918115462),(1529,8966104026352293486731),(1530,1058466873409265803),(1531,1058466873409495179),(1532,134702188298408),(1533,127008761258150),(1534,1139540462862295195),(1535,9335106464018911871133),(1536,73450951463264434129682638),(1537,1040450275608019079),(1538,9335137998014275797193),(1539,29319845686869884500394006),(1540,1139543212648243401),(1541,11437508310082001494038),(1542,8523382168583667310797),(1543,118207768879242),(1544,8929215044004330766538),(1545,1085491220020101280),(1546,1085491220020125856),(1547,1089990971021205705),(1548,8929264583050610270409),(1549,968384434159108234),(1550,9298244509318174679241),(1551,9335137998014946812064),(1552,1139544861244612669),(1553,23878683279857277890461727),(1554,139100906021032),(1555,37481017459623292949594152),(1556,116008611340426),(1557,121510733349021),(1558,1040450275608092807),(1559,1139544862318362829),(1560,75264598474127207284015278),(1561,1058466323184050376),(1562,1085496717980852429),(1563,136903762043084),(1564,8560329705974532849870),(1565,8265069192108703334433),(1566,76473708761182573151494313),(1567,1121498024121827481),(1568,1121523865061171353),(1569,1094495670428213395),(1570,1139540462862344349),(1571,1139547610493149365),(1572,1139539913106481325),(1573,1139547609687875765),(1574,14462706746241732370438),(1575,837756402579759239),(1576,181970382438406),(1577,1139543211641249949),(1578,1139539913106366621),(1579,9335174030110903435433),(1580,12987070831177367224352),(1581,864788446912536744),(1582,76473450479738445022986409),(1583,792357796324418850233786949664),(1584,9335174031210750632136),(1585,139104597278893),(1586,12416606363),(1587,708176662587380121594640662619),(1589,9335174031209609765079),(1590,130306356633800),(1591,986403230916870298),(1592,1121529911972421813),(1593,1139544862318100653),(1594,76473745663681218024734920),(1595,76473745663681217957617864),(1596,59487902321023029766053903818063274063),(1597,195166803951656),(1598,116010490347654),(1599,1044962122311327951),(1600,8486479672687237652682),(1601,1058466323519676623),(1602,8929237562002467578061),(1603,1058462474557808840),(1604,626472924366146531820909822121),(1605,9187564034978970435768),(1606,972895730905047175),(1607,1103511116020621519),(1608,986399382491603098),(1609,1950145502217682958),(1610,120406858768467),(1611,114363102224523),(1612,1058470171206344843),(1613,1040445877025063113),(1614,8080642289267893158022),(1615,1008927827197239452),(1616,1842034374364004401),(1617,10551929453568162258958),(1618,936862535571259531),(1619,120409073868934),(1620,819750800968704143),(1621,981886983952621703),(1622,121510599155912),(1623,8855486620551492485288),(1624,1058460275534192779),(1625,344406966280499197356711627527555458392214),(1626,1121529913046376658),(1627,7600923336362504347663),(1628,1094495119531794579),(1629,9298244509318241714379),(1630,9187564043225576104141),(1631,1058460275534569670),(1632,41875732783973988844894913459260096719),(1633,1085485721589465289),(1634,1139543212648243404),(1635,1121528812326559913),(1636,1117015867454570701),(1637,5132063720829772909830683879964879),(1638,12322785372643577421855),(1639,133604757094517),(1640,9335147000265996673211),(1641,9335174016365196017848),(1642,1094498968694874259),(1643,1786039),(1644,4868332949770555592031013840355358),(1645,113808983597127),(1646,1044962121035997319),(1647,1089990971155439762),(1648,8523368657784717525126),(1649,1040449725315375251),(1650,9150593986187239162008),(1651,9335169527061702992077),(1652,1121523315305160857),(1653,130306356682952),(1654,1916982),(1655,9298276039463032791218),(1656,972895731106570441),(1657,8966104026902922125513),(1658,9335137988668561154249),(1659,1139547609419415733),(1660,1612416774937829414),(1661,9335174031760506552529),(1662,1139547610023592096),(1663,2398324455051618361358),(1664,1139544311153000629),(1665,1139544312226742453),(1666,8892375600151817486536),(1667,1139543211977146528),(1668,1121520016837714127),(1669,9335137992516986142927),(1670,74962367014719950362837190),(1671,7626800096939443895885715120914528),(1672,123158187483167),(1673,8855486620552029077654),(1674,14508844018487257410486286),(1675,968387732626915470),(1676,968387729405624455),(1677,102266796220470),(1678,9335174031208602861721),(1679,1842004685268148230),(1680,11806479223652350337056),(1681,1747432393037717551),(1682,123709890822301),(1683,1819489987075645487),(1684,8966158069548157419667),(1685,133605831155925),(1686,1094503917571219669),(1687,932356186829086859),(1688,981904030141407378),(1689,139102986346675),(1690,120960977551507),(1691,614086269680446730454357508248),(1692,34155733468823776722681870),(1693,2064570),(1694,73450914551754191149842636),(1695,1121529913046163637),(1696,1508759207657734176),(1697,279803768576604364068803043350),(1698,76473081472792229632860314),(1699,1139531116342476954),(1700,1085481323207401670),(1701,313091682872998208164800610350533086134406),(1702,66499000725604620498452614),(1703,972895730300936330),(1704,571996609764109550677863374870),(1705,1058466323519627465),(1706,133605830647955),(1707,58032903976033977410977824),(1708,1008921229322182856),(1709,986406529988247702),(1710,136349643120727),(1711,1094498968695120058),(1712,8966135548799832473746),(1713,130304208887976),(1714,1094498968963571890),(1715,1094498968963571893),(1716,8523382168583599734931),(1717,73450582456316567458594962),(1718,8523413684433464967302),(1719,1053963273782313099),(1720,1040450824424702118),(1721,1040455773166624934),(1722,986403230916862106),(1723,986402131404865678),(1724,1040449725651321031),(1725,69823804979453883109982342),(1726,1058470171944542378),(1727,76473561110659443088392348),(1728,129206173646957),(1729,279794095952418218034696757270),(1730,8855446083207043825806),(1731,1044962121573064870),(1732,128107534688406),(1733,279794095989347741577211330592),(1734,127008760782983),(1735,1040450275608436886),(1736,119311173255368),(1737,1139531115805270173),(1738,963870386017198219),(1739,1089992620221554834),(1740,8486511180284925698087),(1741,9335146996416699236506),(1742,9298244509316563935374),(1743,1121528813870399654),(1744,1013428677307007133),(1745,1040445877024710791),(1746,1040450824827379878),(1747,5132029055486026288220689879654604),(1748,1049465171377447046),(1749,1035947225669755014),(1750,1139534413400637597),(1751,86866720579599),(1752,113260301246479),(1753,8523413693231168536710),(1754,12617969311018801094687),(1755,7600896314770914394139),(1756,12987070831177165439005),(1757,1085496717980573866),(1758,26296202859679909463449614),(1759,138550679658550),(1760,138553096323126),(1761,109412682375302),(1762,1094503917571063974),(1763,8486466149785069477952),(1764,1094503917638443174),(1765,1445780281935847462),(1766,995415378779332754),(1767,65289410570967669760229511),(1768,9335169526511208620205),(1769,1139539913509134509),(1770,76472675504789026187223188),(1771,1085495068646342832),(1772,1139543212648366256),(1773,73450730012249808406995078),(1774,65289853522512868277403784),(1775,9298276039463033053394),(1776,1139547611231781052),(1777,7600878270131204579382),(1778,9335174029561348718773),(1779,76171292766769587997114524),(1780,65289927304997658451706002),(1781,458071970269077539887304269856),(1782,1058466873409249419),(1783,12987016787981905813536),(1784,1094498969366208720),(1785,13577348635934797389872),(1786,1085494518957547689),(1787,869298093518282912),(1788,73450914556265487023046834),(1789,1121528814205984944),(1790,9335174030111171772494),(1791,1139547610761617589),(1792,129206643695786),(1793,1085491220020134100),(1794,1139544862318485692),(1795,990912328639144093),(1796,1139544860908757149),(1797,9187460452737296728210),(1798,1117024664621359272),(1799,9298167939323516395550),(1800,1094503917571219657),(1801,65894353330339971014918343),(1802,7416487435122425118868),(1803,255041945181199821217651351566),(1804,8892398125847945208020),(1805,571983915489858026226276548746),(1806,1121524415823773900),(1807,1035928530884812934),(1808,972895730301067431),(1809,1058466322915647630),(1810,64987437582176616776450182),(1811,9150548933144977547322),(1812,9150404799260976144438),(1813,1117015863091470423),(1814,75264635318065312367788238),(1815,1914087023150120998),(1816,557138306461838825513752363142),(1817,1085491218744606873),(1818,8892344068353730928655),(1819,623997044324487282064853745838),(1820,1121514518809747640),(1821,1139539913106628796),(1822,8855364996965891448886),(1823,1013430323420307610),(1824,8302025744398761451680),(1825,1013428127618662560),(1826,65288783476248604570755208),(1827,7600878300365559554063),(1828,66498447197157976790245524),(1829,1008925627905581208),(1830,1581110),(1831,12987016787981637378080),(1832,1058466322848104590),(1833,108202698242195238399959087),(1834,981899631557959818),(1835,9298194954321929101383),(1836,9150666051479267508390),(1837,9298276032309361516649),(1838,126451958292585),(1839,1058466873409658961),(1840,8707921672960638042284),(1841,9150296691430516383774),(1842,990912328303599755),(1843,8671005660219421343883),(1844,8634098664021563957402),(1845,76473745582604879591497916),(1846,6715326496793754263686),(1847,9335169527061702738093),(1848,1139540463198101692),(1849,1013431426757615773),(1850,9150548930945954291766),(1851,13872496542763753201720),(1852,1099011914909573335),(1853,1094495120471548039),(1854,1841989291971141638),(1855,990912328102273181),(1856,1058466323049701515),(1857,995413729243398294),(1858,136903225057464),(1859,13208413754460270772262),(1860,8486430102296889712670),(1861,1094495120404078731),(1862,12617969311017995788313),(1863,8486430115490425069607),(1864,38219483530618670629929661365341126678),(1865,1139547611231748280),(1866,255045269985458178479815516191),(1867,126447528566823),(1868,126456051392551),(1869,9150620988537844391975),(1870,75264524642109965081100456),(1871,11437274089914821189654),(1872,1094495120403939478),(1873,1094502817254269129),(1874,1094495120404390089),(1875,1094502817254269082),(1876,279803768724178316658479456278),(1877,12322780866295170981919),(1878,100949106358957323512569887),(1879,11437373169657520111647),(1880,6125438744705404038538038238920710),(1881,1139544311555645621),(1882,11806425149670160719904),(1883,11437247068317056942099),(1884,9335137995815923720368),(1885,8265069139324829949967),(1886,23878056036510077672480790),(1887,1013431426757140633),(1888,136901614207129),(1889,279794095952431733781381193750),(1890,65289927304997659861041304),(1891,9150688561780017922200),(1892,12322888959833724805134),(1893,1040455772965273639),(1894,76473708761182573487063239),(1895,1058466322915647503),(1896,76473598089726430331855014),(1897,13208337187768711438383),(1898,1094495670428459155),(1899,1058466322915647623),(1900,1751932692720738310),(1901,8892389113150192607367),(1902,1121530463808970936),(1903,1121530462734844057),(1904,72846304049984285953097870),(1905,1139539912234213546),(1906,1085496716705767594),(1907,1062978719374221482),(1908,1085496717511073962),(1909,2398324453952106733582),(1910,8966135553199758000274),(1911,1013430325634900122),(1912,1121529912375124149),(1913,8265136759850902552728),(1914,1013429227197423769),(1915,128104380047494),(1916,9335137998015349260457),(1917,9335137990317962666160),(1918,15237276345301798739990),(1919,9335110968169972957372),(1920,76473708765680674817704089),(1921,1013430876934668495),(1922,1860102650487037974),(1923,9335137998014611030184),(1924,9187518998980616093849),(1925,26297162157915291007500302),(1926,1139531666568159420),(1927,1139547611231649980),(1928,708166386717913395039578611738),(1929,132505983983792),(1930,1121520016233693344),(1931,1121520016233603229),(1932,1139543212648267964),(1933,9335142504913243177129),(1934,9335174031210683621558),(1935,1085497268072161446),(1936,1823983689688825871),(1937,1139544311153205436),(1938,1139543212648169648),(1939,1085495068646301872),(1940,1121530462734917785),(1941,604188189753721874775044161715),(1942,1400667868462891030),(1943,9335174027912148689113),(1944,73450914551752541345202310),(1945,1058470171944542347),(1946,129206173704365),(1947,139104060121269),(1948,1139543212715114672),(1949,9335174031207529119901),(1950,8302021239699354034383),(1951,1139544311555612853),(1952,9335147005214604058805),(1954,1139547609688113333),(1955,16913350874),(1956,9150404801458388541468),(1957,9298086840439994327101),(1958,108202661326189092844003375),(1959,9187573052623585460403),(1960,8966158070098450620623),(1961,85768014127131),(1962,131956429406289),(1963,138554170409056),(1964,102816485367922),(1965,138554170064950),(1966,26296534923593984359268377),(1967,75264635291046463315312792),(1968,100065759207481),(1969,1139543762806513837),(1970,83569393999959),(1971,10551893420373096783894),(1972,86441406191725022686732313),(1973,1139547609419391129),(1974,8855256872091256086551),(1975,8707921672962383143112),(1976,995415378242396298),(1977,136343804387383),(1978,9335169524304802873450),(1979,1013430876934611147),(1980,9039999091788108751027),(1981,128657491869774),(1982,100063678832697),(1983,136351656190009),(1984,11807033199941621612576),(1985,8670987648567207936134),(1986,279807093454708262015361998880),(1987,792357796324581029851909455904),(1988,279803768724178326555694850080),(1989,75264524660117768534352077),(1990,1085497268139008167),(1991,1121528813870317752),(1992,11843201539279130247199),(1993,240186664156269352916145717279),(1994,138554572750960),(1995,121510397894811),(1996,9187564034979037544632),(1997,37481017365051000920539164),(1998,113252852031503),(1999,34456636623030741790441478),(2000,113261375897615),(2001,40805194249438530522906642),(2002,1917146),(2003,1612413468081176614),(2004,1121529912375025817),(2005,9335115480016877224109),(2006,131957099831408),(2007,138554573144176),(2008,113643491624268673533354039),(2009,138554573013104),(2010,9150512902143969075257),(2011,1121530463137374361),(2012,7084369463005371957271),(2013,8523413675636834746439),(2014,1040430481513177223),(2015,9335110971468507898056),(2016,105565599457344),(2017,128105185681579),(2018,117651435413527),(2019,1099011915513651410),(2020,7600761173241753772063),(2021,1917114),(2022,128656686399566),(2023,931005871798895159290219675704),(2024,136355146842232),(2025,128655343992862),(2026,123155906789409),(2027,136355147104376),(2028,126458467803238),(2029,128658297274470),(2030,128658297012326),(2031,128655344189494),(2032,138554169868318),(2033,7600896314764337471503),(2034,995409880751382726),(2035,626472924513693461712236642456),(2036,72542633411202530060918817),(2037,1072087206259336866963938205728),(2038,119859250921496),(2039,119859251167286),(2040,1117025214175879373),(2041,8855473044873370263623),(2042,9150512885652569923662),(2043,9150422813660022513722),(2044,1094503917571096749),(2045,9298275991627162722397),(2046,9298122867041077305433),(2047,5132066197314019215469570044534936),(2048,76473450479738993033724076),(2049,1396198901371297842),(2050,76171477324293313964662964),(2051,8302021240799134081227),(2052,1040450275608486038),(2053,1058470170803527819),(2054,119860593377358),(2055,8523373161384681005198),(2056,1080994214576505000),(2057,7121271971551621914777),(2058,8043618171433854951451),(2059,1916987),(2060,7121285486749087408281),(2061,8855446079355061403737),(2062,8966104026349407748235),(2063,114910240563337),(2064,76473450479738993235148974),(2065,2064499),(2066,9298194954326089850951),(2067,2064618),(2068,1058466322848006215),(2069,1785971),(2070,1982682),(2071,1523827),(2072,1982650),(2073,102264782872600),(2074,128655343943704),(2075,126458468450406),(2076,1085491220087267537),(2077,1013424279059169433),(2078,85772107784223),(2079,1139534415481405600),(2080,8486466127797655748697),(2081,1499182),(2082,1581102),(2083,123153423212631),(2084,601709891971112877298493800648),(2085,1094495670428688586),(2086,69823546729544850796544150),(2087,86871888822305),(2088,131953878524016),(2089,136351925076083),(2090,9150593984536695742522),(2091,8634085150472828559449),(2092,128657894359136),(2093,299615645461891771488432029721),(2094,105559626096665),(2095,7084387477404552478753),(2096,1523837),(2097,2064567),(2098,105561236906039),(2099,1139534415279677597),(2100,1040445326731919498),(2101,1058466873409659027),(2102,76171182131347190535807123),(2103,138551351525440),(2104,1499200),(2105,76473524289237686672826575),(2106,8486466157489234174016),(2107,71032730817082911062605962),(2108,1982698),(2109,1917111),(2110,1085484072322023622),(2111,9335147004664445804751),(2112,1531950),(2113,70730683838633239379574991),(2114,7674777882052298899627),(2115,75264635367604908268863694),(2116,1013430327178821832),(2117,7600743172038122463310),(2118,85772108046369),(2119,73450766923757856256327884),(2120,76472860120859546169360536),(2121,8744815161659289624774),(2122,75264524642109967430238414),(2123,1013430876934234265),(2124,1013428676837245085),(2125,1288108110657085466),(2126,972895731106586825),(2127,1302574),(2128,8302025740000177684633),(2129,8966176089445030863055),(2130,8671010166567827783815),(2131,534854175943384603354314457224),(2132,1058470171273437386),(2133,9335137998014544224463),(2134,118761685377159),(2135,160950038534037874867708354574),(2136,75264635376620353927921863),(2137,279803768724178321057532600345),(2138,34155069282443334821085215),(2139,73450582442805770187129014),(2140,69823436044573509705842871),(2141,16926990787607296603275286),(2142,65289927079803932852248712),(2143,1139543212648112304),(2144,626468692350956082178488336537),(2145,8855364983771751915550),(2146,123158188458017),(2147,11806425149670160793647),(2148,9335174031210683621561),(2149,123159932829755),(2150,1139543212648169641),(2151,4381461043096104420541146531512456),(2152,1058466322848489614),(2153,12322843926036474355726),(2154,106690101873919229694304270),(2155,96723215973969593341706272),(2156,34155733486838174628306975),(2157,1786015),(2158,105563586494497),(2159,8855256894083166642233),(2160,1040450275608043655),(2161,7674777888649368551563),(2162,1040455773166362759),(2163,1139534414742790297),(2164,1044962120432033961),(2165,15827815375333176762400),(2166,83566574952471),(2167,100065758928919),(2168,626468692313877894762253312090),(2169,8855473083357954695207),(2170,72544035498842526474166311),(2171,128658296324187),(2172,26297162157928485549760526),(2173,128657491755072),(2174,1103514964244193426),(2175,8486213898727913283599),(2176,138553901662310),(2177,12618009843414642122777),(2178,113813212414094),(2179,1139543211977072800),(2180,1540347084392824919),(2181,8966158069548157690003),(2182,63774084003459423694700566),(2183,5131994359914743288121347778273306),(2184,1040455772226838663),(2185,12987052816778924843040),(2186,12987052816778589241376),(2187,130869134851607621483626527),(2188,1139531116678127770),(2189,2064491),(2190,128655746875456),(2191,9335065931624211538073),(2192,479170746288247929605213771146338643476505),(2193,9335174025712856965339),(2194,1139544311086096562),(2195,626465367804920604102992543777),(2196,289711822990003856170797113388),(2197,128655343976476),(2198,8966131050149953347719),(2199,708172432712160592288201039898),(2200,105563720744993),(2201,9187573043827760636039),(2202,138555110015096),(2203,1121524965713928361),(2204,1917087),(2205,42041297796418856933272514776873041942),(2206,1917121),(2207,36574286124867380379582496),(2208,128650981154873),(2209,164715941464694302614419720960129257177119),(2210,277330306866150151540777033775),(2211,9335174031760976093372)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e041b691172101 0x1d3c0608715101e 0x28b426091131662 0x49483d8289133e) (w 0x194c7e5913d2272 0x12647cb852103b6 0x195c28790270a6a 0x1184813853d0722)) (q (w 0x1d0a144d0790cae 0x450c1b8820d0526 0x26140d2806d139a 0x3047b386c70e1a) (w 0x2cac30f869c841b 0x83442188410b26 0x1cdc6da84b90982 0x2eec36581a30726))) (q (q (w 0x3d9c4c283f521f2 0xd7c3d1839100da 0x836060846108ae 0x1e1400ac0151945) (w 0x1cf439a86d10e0e 0x8321b6c49f158e 0x3f2c89e9027024a 0xa2483c865703b6)) (q (w 0x4202106d07b0f4a 0x17be87c83f580da 0x195c22b8fcb024a 0x26143d1474399da) (w 0x1ecc2c7835f0346 0xe641c980c10b2a 0x2eee7b390808b1f 0x163c32c878d0da2)))) (q (q (q (w 0x2a5c318861f0e86 0x3f2c813812520f2 0xe2c144865703b6 0x163e67680c1041a) (w 0x261461289bd0f45 0x164430f81a30d42 0xe6443f85a70b16 0x380c2f780c10726)) (q (w 0x3f2c81381250b1e 0x41e432b846108ae 0x12e4676820d0512 0x3041b681db0982) (w 0x49483c861319da 0x115c0ed8fcb0602 0x393c400420d8cae 0x44e410687a08513))) (q (q (w 0x1ea483d81db1efa 0x41cc2b2420da27a 0x44f43d4436d949e 0xdb482381da8b1f) (w 0x1eac83c90270972 0x1dcc5db45ef841a 0x1d0e0608657a276 0x18c4044828715b9)) (q (w 0x2d6400b862b0076 0x25e425084571946 0x2ea45d5913b0ee6 0x49483c8613221e) (w 0x76c7e58301204e 0x3ed43a149bd8182 0x409c092907b1022 0x163c10681db0ca6))))) (q (q (q (q (w 0x449483c420d8bde 0xb544de4743a04e 0x17bc2c781db19da 0x30416a8656937b) (w 0x163c0ed9027024a 0x2bb478846578bde 0x145c28d83db0202 0x109c080909a976f)) (q (w 0x1f2c57683db12da 0x115c24d849f0726 0x12645d58773176e 0xf6c7328bb08ee7) (w 0x4c43b983ff15da 0x26f432b881706da 0x41e42f7820d1daa 0x44e4813812520f6))) (q (q (w 0x76c3298fcb227a 0x52106c58f0e86 0x2b1c39e86d10e0e 0x18c431584571b6a) (w 0x49483c86130cb6 0xb540608fcb0602 0x560ed858f19da 0x128401d80171f3d)) (q (w 0xdc46518b2916b2 0x1c5436887070e6a 0x184c00a878d0f0a 0x3f2c180812520f2) (w 0x163c67682d50182 0x14d40ed904703b6 0x44e43d0820d204e 0x244484040159f4a)))) (q (q (q (w 0x246c2bd8385175a 0x1e0423285750c6e 0x18c4359862b0c52 0x1e1432e865b039e) (w 0x1eb481386870c26 0x4941ba9079002a 0x8361af891a802f 0xdb62bd85751aca)) (q (w 0xac411287a30356 0x184c36986ad0dc2 0x89683c80150f5a 0x41e400a836d0f59) (w 0x222c6b28fd886db 0x543d690790aea 0x265c6b186a2870b 0x18ac1d1823d0c82))) (q (q (w 0x83423284b70702 0x9143d1836d070a 0x2f40308225038a 0x5640ad80ad016e) (w 0x8fc00b86c712f2 0xdd4191832f0666 0x1eb4813812506e2 0x3dea00bd079002a)) (q (w 0xdb649e820d87ea 0x18a423285751236 0x2b403086310c56 0x23540ac815b0cb6) (w 0x5c386870f0d8e 0x41e400a87ad024a 0x2b46538ea0802f 0x333a1c0d12f02b2)))))) (q (q (q (q (q (w 0xca448d8add08ca 0x543d681250602 0x49c5c543f5a0f2 0x2b475084b70252) (w 0x196c3c686d102b2 0x359431585750c62 0x5c406876b08ca 0x543d6812507ea)) (q (w 0x286a00bd07920f6 0x423c6a38a3307c6 0x25bc25885750746 0x14a42328d651cf6) (w 0x41e400a87ad204e 0x244400081aa87c7 0x1b4c5d686ad0dc2 0xef40e7832f0666))) (q (q (w 0x1964159837106ea 0x1b1c46a89570e1a 0x60ac90bb0d96 0x56c056806106d9) (w 0xf8c48d812502b2 0xac20d5c0150f5a 0x1ab43698911189a 0x2f41de81cf175a)) (q (w 0xdd40008659016e 0x61b88333065e 0x42ec49180b704e1 0x1df437b86d7038e) (w 0x423d86370ef6 0xdc41ba832f0666 0x1b1c46a89570e1a 0x184c2bd81ab0d96)))) (q (q (q (w 0x409c343812520f2 0x246c180907b0ed6 0x600b84b907c6 0x93a0d5c1a72101) (w 0x1c144ce815b02ee 0x1ab437a81ab1246 0x73c2cb86d50d56 0xdd432c832f0666)) (q (w 0x184c386878506e2 0x246c180876b024a 0xe1400b84b907c6 0x42ba86290c62) (w 0x8920bbd07920f6 0xcbc1999081048a 0x246c180907b0ed6 0x3dec50c860e839f))) (q (q (w 0x22541af87a300da 0x235432c85950b2e 0x8fc0e783710e1e 0xe1448d8529024a) (w 0x15d43148631204e 0x73e83c80150f5a 0x22541068a191965 0x1c3c46a86590b2e)) (q (w 0x25e40ad81cf06ea 0x2dc05e81770d8e 0x194c2948125015a 0x12e41f1876b1236) (w 0x18c48138385002e 0x1eb400085750c52 0x5de83c907b002a 0xe140bb81ab2175))))) (q (q (q (q (w 0xf8c48d876b0002 0x41ec09280170972 0x5e1b087a08003 0x119480e8b8d1d41) (w 0x39c04086ac82ef 0xad41599035038e 0x3f4c0bb80ad0196 0x1c1c1ba80171fbe)) (q (w 0xcbc19987150d82 0xfd432d8add0f1a 0x18ac2ba84b90c62 0x184c2328d6507c6) (w 0x41ec00a87ad024a 0x68a0800120f2 0x3e9200bc8ad12cd 0x19fc3f340018002))) (q (q (w 0xd8448d40818fda 0x48c463912a8357 0x35c069800d06c2 0x11946b2857502ee) (w 0x543d690270356 0x35bc0064177a0f2 0x44bc2a08c43038f 0x409c7ef8fd32256)) (q (w 0x41ec00a87ad08ca 0xe043ef41cfa0f2 0x1b440e78bff0fba 0x12e4318865b0f1a) (w 0x49423283e30c56 0x41ec00a87ad204e 0x40bb914120f2 0x4b44578bca8003)))) (q (q (q (w 0x60008fa482ef 0x73e18986990a35 0x412c1008c6d0d45 0x1eb423283e30a52) (w 0x8068139079002a 0x24cc47083ff0f0d 0x73c10085210a7a 0x409c343812506aa)) (q (w 0x12e428080010ca6 0x1194315863107c6 0x41ec00a87ad1f4a 0x101c3514001a0f2) (w 0x60008fca841b 0x20240e689970401 0x212c31583e306c2 0x11944a18fd106aa))) (q (q (w 0x41e481380150f5a 0x250c3158fd1039e 0x543d6902708ca 0x47d281cda0f2) (w 0x1c8078d4e8003 0x35ec6b98d8d0752 0x22bc6758428839f 0x16a44e985908403)) (q (w 0x210409b8370844b 0x1c54360835501ce 0x1e3482c87e90f9e 0x734092865b0f0e) (w 0x3a8405684b9118e 0x409c28d85350a42 0x40808acb11c2 0x1194315863107c6))))))) (q (q (q (q (q (q (w 0x41e400a87ad1f4a 0x3f7c16c9034824b 0x238409283ff06aa 0xf8c0e68acb1286) (w 0x40808fa508ca 0x41ec81380150f5a 0x6442b44001a0f2 0x120c6628ad4824b)) (q (w 0x4de81f8c13088e 0x34020e6c5ed0c19 0x19dc416424f868e 0x1ad476442719112) (w 0x13c637436d8732 0x120c64543818096 0xf8e3b6862a870b 0x130c7fe85230f99))) (q (q (w 0xfd624c855f0aba 0x42c223dd05f1059 0x17cc5af45238c76 0x18347e186088b1f) (w 0x17b65a185df0cc2 0x17be3e680b11029 0x4cc0978045029d 0x16a47c6858c825f)) (q (w 0x21c4341882c8c6f 0x20fc33a884c8caf 0x247480a815a8cff 0x11a413e862e8d33) (w 0xa1614280888d6b 0x2d1a36bc2b7056a 0x343a370cf0f15b2 0x1bd64418887117e)))) (q (q (q (w 0x203237bca2d1011 0xb5444f44db89b6 0x20223a1c81d108e 0x2e9a3b6c8031cee) (w 0x239442345ed8bda 0x20ec421884b0f8e 0x20c449547739082 0x8745a3477d9b62)) (q (w 0x2bbc0ad421d9e1e 0x1f9e47090bc8f03 0x416a472cebb1001 0x21643e4885d1fea) (w 0x65c504491d90aa 0x201c0368858937b 0x69c6df89f49413 0x19047044a1b95e2))) (q (q (w 0x4be097814895b3 0x27d25c5c3990935 0x28e25c6c1a721ee 0x2e343b54bab85aa) (w 0x246c816800104f2 0xb544bc8ba884f3 0x365c28f476b9246 0x358c2e94b8d8a3a)) (q (w 0x1d6c4e54ba98b96 0x260c251441b8836 0x3fcc42c475b856e 0x20640608802975b) (w 0x203433e881e9763 0x209433e8848903f 0xdd411f8f129093 0x61c55b874f0e2a))))) (q (q (q (q (w 0x447482c903510ce 0xb2c66284f309c2 0x3a4c34b892f1372 0x16c41c585212062) (w 0x2ede68d882290cf 0x3412433c8671a75 0x42125ffc48b115a 0x32b44568ee50466)) (q (w 0x8642ee86970842 0x265c0968f131c0a 0x246c20a859b0c72 0x34ec4338997025a) (w 0xae44a14c13a062 0x173c7b88a890016 0x166c4d08751082a 0x1d4631c8e050bba))) (q (q (w 0x18ac0ff800b1a61 0x2a042e782990462 0x3c4c10c8bcb195a 0x246c2ee8e050ea2) (w 0x34ec31c869710ce 0x34ec4cb8c132062 0x265c48b423190ce 0x16e47a08f1c8ea3)) (q (w 0x250a2dcc19d054e 0x26fc2514867966a 0x1eb41cc80b50afa 0x170c657812d201a) (w 0x17447f78fed0ade 0x165411882e305da 0x115c3a885ab206e 0x40c448d85e510ce)))) (q (q (q (w 0x26844dfcabd0342 0x327c2f28a851372 0xe2c81886391236 0x24642fd4b358ea2) (w 0x128c80d8fb90e32 0x22cc39d876f0936 0x24661cc857d0ebe 0x21fc3f581850e95)) (q (w 0x15bc48c888d1086 0xb8c17687ab0ba2 0x2ad422b81a11de2 0xf2c1e288670f5a) (w 0x2af42ca8ea30b56 0x40c431c89b91342 0x1f2405a8b3085c7 0xbb661d88531022))) (q (q (w 0x1d2e2ad8fe90ab1 0x21043e781811401 0x1c543a2874b0fd2 0x1f423a5c73d0e6a) (w 0x2e2c24f8819016a 0xbb628882ed0e96 0x311c43384570a1e 0x1484818819d05d6)) (q (w 0xbae16585350462 0x250c28f80990571 0x1d2c22b82ec8e97 0xb9417885d10b86) (w 0x3d7c16582eb0342 0x13841e78d530f5a 0xb8c25c8e1109e6 0x18e411885210bca)))))) (q (q (q (q (q (w 0x14d42ea87512062 0x40c46f08fcb166a 0x13cc7b58c3e85c7 0x3cec4df89b885d7) (w 0x150448d85e50c72 0xbb68188de105c6 0x1ffc43c847d0fad 0x3d343d1836706b2)) (q (w 0x128439e873911ee 0x3fbc80680b50732 0x170c2e28b2d084a 0x13843d68b7f0ade) (w 0xbb425c83c90786 0x179481b82eb1fda 0x3cec48d82cb2192 0x378417185410a96))) (q (q (w 0x1d441c690310c72 0x1c34782862a85c7 0x34451c837104ce 0x3fb47f787d7016a) (w 0xb9417883530a82 0xc8c81886390342 0xbae34d8f370596 0x1c4c4a7855b0f61)) (q (w 0x1282176c4ed0972 0x41d423ec437070e 0x354c39a88431076 0x447441287452192) (w 0xdc45009121108e 0xb2c818861305da 0x13843d684ed0972 0x1f1c5f687ce85db)))) (q (q (q (w 0xd2c2a8818305da 0x13843d682eb06a2 0x148425c84f309da 0x1d441c6838b0462) (w 0xbae17182cb0646 0xd8c3d58f890f45 0x1f1c3e79035156a 0x10cc2ed42ed8faa)) (q (w 0x924587857d0bf6 0xd8c3d587a30732 0x220c43f8681156a 0x253c55b882d20b2) (w 0x1c4438988b313b6 0x1a1c30983710e1a 0x10ce81889b90b2a 0x1eac83a873508f9))) (q (q (w 0x2adc2618ab50e8a 0x24cc88e88251086 0x60c1768433108e 0x8c4290861305ee) (w 0x16ac16583230d0e 0xd4410283c50796 0x18e455e81a10696 0x1404171869b1e6e)) (q (w 0x1d4475187ad0a6a 0x60e81882eb1372 0x41d46f787590af9 0x174455a856f0f56) (w 0x211c499911d1086 0x26e42ca86870a42 0x3d52102c5012062 0x15d479542ed956a))))) (q (q (q (q (w 0x1572219d0310002 0x2efc43f42ed85da 0x1c4c459894f05da 0x148410283710e1a) (w 0x1eb429a89b90b2a 0x1eac81885d10ade 0xe243d84205956a 0xb9c219820505db)) (q (w 0x8c429a8ea30306 0xf2c2d582cb0646 0xd2c1a889b9078a 0x18e41758abd0342) (w 0x40c43a8869b1e6e 0x3f14464418385c6 0x62c2a987ff027a 0x327c818837d1fde))) (q (q (w 0x31e43d6413d82e6 0x816818812d201a 0xd9403086990ffd 0x22cc09e82050856) (w 0x5cc1b8870d0d8e 0x327c3eb903719fa 0x6841a8834b0306 0x16542d583cb078a)) (q (w 0x3cdc17589b9157a 0xe3481886390596 0xb8c34d83230ea2 0x60e1e789a0827b) (w 0x40c43a8813d1d26 0x1f6c33b87c4827b 0x4f609e8d3a840b 0x20ea118c47509a5)))) (q (q (q (w 0x2fca171c847086e 0x269c41342e787da 0xdf6542866c85d7 0xe2631e8b39005d) (w 0x119458c83ed1a99 0x19dc3f94433a096 0xfdc36744758fc2 0xe261c48ba887ef)) (q (w 0x1cf43e08bcf1001 0x115c24f8ac7172a 0x145c43c87190202 0x11ea23ecd930a3a) (w 0x1f5c7f681872196 0x1c34782894288f7 0x11ec7ae837104ce 0x3fb47f787d7016a))) (q (q (w 0xd4c2e885c308fa 0x87416582f105ca 0x12e40ce8f0f0646 0x30dc3d68a8509d6) (w 0x2d1c7e585e3157a 0x34ec09e90310c72 0x120c28b891685cb 0x3ffc1e785c30722)) (q (w 0x30dc54282e51d26 0x178c31c8abd09d6 0x40c469d8b471f96 0x60c2dc42e5827a) (w 0xb940d0829f054e 0x2d1c7878fcb0bba 0x40c409e8d3b043a 0x34cc6c8862a827b)))))))) (q (q (q (q (q (q (q (w 0x378c5d841838c82 0x3a2424f849b1b6a 0x37cc42e42a78936 0xb962fe843710aa) (w 0x4f441b868310f5 0x11ee03a90d085e3 0x156c2af84350a4d 0x4ee1dc813a88fb)) (q (w 0xe7450c8ca51985 0x130473d87ac8937 0x47c71f44d38972 0x13b63fe908889c3) (w 0x12140988ca512cd 0x22a2293c3a916d6 0x150c70e45539cea 0x37843dc45438a8e))) (q (q (w 0x16e616a88da8afb 0xa8607e82a101ed 0x2af22edc5eb1491 0x99c000463d8c72) (w 0x1b3e2788f8e8d33 0x31723a5cbad1609 0x1eea3a8c5dd16c2 0x3d4c0ac47599cba)) (q (w 0x128c285815e8fe7 0x1cbc39486d10e6e 0x1ca612485fc8a17 0x219e40484c70f81) (w 0x3382464c1931c65 0x23f44b3842b009e 0x269e1ce8c869233 0x15724dfc17b0f39)))) (q (q (q (w 0x276c4a785fd0d1a 0x28061ba87110e26 0xdc42ae813b0ab5 0x1b14386874506e6) (w 0x4ee19486c90d8e 0x1aaa194c0091bb5 0xb341688d2303d2 0x1b1605d8eb683d3)) (q (w 0x2364caed223d 0x3eaa13ad07904ea 0xe3c7c54ab78bca 0x18ac6328668958f) (w 0x31bc31d84611906 0x2c3e1f384431432 0x3c3c4d0863d0bb1 0x2cb62b98d548bb3))) (q (q (w 0x2cd622f84d90961 0xe8c7088d4f17f5 0x15347914b958ae6 0x10144b3812c977f) (w 0x2f3e2f486a30a7a 0x6ea5f6cb7b0259 0x2fb42328a7317de 0x8d40d086410d42)) (q (w 0x27642ed859113a6 0xe4466283a30b4e 0x331211aca7d179e 0x354c1c845db99ce) (w 0x24d442349d39906 0xfc661783f094e7 0x29ca5e7c4651785 0x20c2539c5950b2e))))) (q (q (q (q (w 0x24e6027804d1272 0x2e9a2ecc21d0bb1 0x3a725d3c5dd178a 0x2f166cf8dfb03a6) (w 0x34744d08a851ebd 0x243c2e94bed8c72 0x78c77b45cb8b96 0x5ec5d2879c8ba7)) (q (w 0xfac697417b8f52 0x2fbe67083a9121f 0x2fce6968e110721 0x11346ac840b0a2d) (w 0x23c2609cea508ca 0x39442308c4f1856 0xcdc3f54c3b871a 0x34242b44c3f9126))) (q (q (w 0x445443f45458a8a 0x451a432c8651122 0xf745864c478c72 0x31761ae813c989b) (w 0x28423bfc40b0efd 0x43542ad4a118046 0x31a6186816498cb 0x220c400882d215e)) (q (w 0x4154634886898db 0x295c63687a118ca 0x2022634c7a300c2 0x253c8898837215e) (w 0x1fda63cc2290de2 0x13044d28c65060a 0x41ea632cc790f76 0x2f3c68c4ca587ba)))) (q (q (q (w 0x23c429d845a994f 0x31bc1ae88a508c2 0x2c6c22190ab1432 0x116e83d8cd707ce) (w 0x14ee0b9896903f1 0x13d2467c249119d 0x410a27acc83194e 0x40dc2cb8ca7919e)) (q (w 0x1ec427a8a6505e2 0x33429d90711dea 0xf2425c842f20f6 0x116c0cd88f919ba) (w 0x3645414caf98ba 0x317446e84f90906 0x179465789b311bb 0x51c1a949b3a0f6))) (q (q (w 0x320c247805f1956 0x158c0c1836514fa 0x1c1ab8131087a 0x40da0c1c3c9115a) (w 0x123e2ca859719ba 0x29941788657194e 0x33429d907109ea 0xf244d9818311ba)) (q (w 0x41ec22d8c5d0972 0x123c53240cd885e 0x329a0c1c2f108b6 0xbc432b81830982) (w 0x1eb4838845b14ca 0x134c3dd418383f2 0x334646818318ba 0x3604394448f885e)))))) (q (q (q (q (q (w 0x28ca27ac7a303fe 0x1d423d842d2212 0x1d2439a89db09ea 0x41c4247855f0e8a) (w 0xf9c0fc87ad000e 0x10bc0668c8d0306 0x116c3d887b720f6 0x123e48686a488f7)) (q (w 0x1840398a5718c9 0x123c290899721a2 0x277c2f283630f46 0x60c1f387b108f6) (w 0x41ec22d8c5d03f2 0x32343d69071085e 0x428c5324183819a 0x1a842ea83230f22))) (q (q (w 0x5cc2b0863f16c2 0x2594098836314ae 0x116c06690710306 0x336818842f20f6) (w 0x41ec0668ed7122d 0x131c5c18910819b 0xd74066418385c2 0x7e600680cda0c6)) (q (w 0x4342170c35d2061 0x33451983631196 0x4528812107ce 0x116e170827b08d6) (w 0x40140cf836303fd 0x4f4235862b08b6 0xb8413d800106ba 0x1cdc0598fec88b7)))) (q (q (q (w 0x89c1e986ed01f6 0x299446f81a3057e 0x24485f839f17f6 0x1eb41c88bf308ae) (w 0x15cc8858ca50c5e 0xbc413d80011ff2 0x1ffc4af83570fae 0x25a2048c35d06ca)) (q (w 0xbfc2cb88d902e6 0x195c1648a650596 0x40dc03e81bf17ce 0x24c4318863f0122) (w 0x1e8c0ff819b0426 0xbc43eb895f06c6 0x3341ab827b08b6 0xb840f3835d027a))) (q (q (w 0xb22048c0cd001a 0x4014492819d1c3e 0x18ac2b985cf0d2a 0x11ac5f583e711e2) (w 0x3413d8001027a 0x335c066835d0122 0x8041b18bf08167 0xf9c2e78d350a72)) (q (w 0x2cc83c88a5205a 0xd740668091001a 0x3f2c58b8e668123 0x412c28e80510096) (w 0x1eb2059c3e906ba 0x16243d18a5718ca 0x41f4697806100de 0x61403e839f115e))))) (q (q (q (q (w 0x150429a912b20b2 0x226c7e88539132e 0x3341ab8001223a 0x14841f4835d027a) (w 0x61604882e10166 0x87c6368c6918f1 0x150429a89390bba 0x1bc0308521027a)) (q (w 0x1342e780710f46 0x34ec0dfc7ad07d2 0x87e02587a91d42 0x10a4733851114ed) (w 0x3ccc2b9821f1ca2 0xd741ab80b3030a 0x245c170809107d2 0x2964251409186ba))) (q (q (w 0xfac64b85ce830b 0x25c0498a50843f 0x24466b81f9057f 0x1ea467981be83f3) (w 0x34ec4cb90d11aa6 0x335c1ae83570166 0xf2485c41bf83f2 0xea44b3804b111e)) (q (w 0x1ca2164c3e714da 0x28cc44e8457030a 0x42ac2ea87a30726 0xd8c51290d1085e) (w 0x2e340258af70e16 0x21242bb82c90f5a 0x7e479981bf114a 0xd741ab83e7057e)))) (q (q (q (w 0x61666b8091015a 0x1f41cf8ad30849 0x2cc4cb853520b2 0xd7409e8fd11136) (w 0x33404889ab058a 0x41e4000827b19ae 0x9ec0068091830a 0x3340c290790002)) (q (w 0x121c1ef907c8167 0x43e2066c4ad1916 0x2c620c2c39300c2 0x78472c41bf9bbe) (w 0x78c2de41f98b1a 0x2d2c53f42c987a6 0x24444a88e4e85c3 0xf4e850856a85ff))) (q (q (w 0xf7e5218a990c55 0x3222dc683106d 0x12ac6b0447b9b1a 0x34a4006448f9ada) (w 0x13d6039806f13f6 0x346229dc9070b19 0x35cc6bd8ca90052 0x158e88283908ac3)) (q (w 0x24648418e111959 0x162609683a9084a 0x162450c88ad1ea1 0xf8c3344589825a) (w 0xe4422f863b0962 0x30dc1f58cc307c7 0x183411981fe8f23 0x3b941ee85df12ba))))))) (q (q (q (q (q (q (w 0x427459041ff887e 0x13d627a900e8467 0x12b22b1c3a90ac5 0x148e61b83910a46) (w 0x205c3e78a13110d 0x41e4528902c8fff 0x22762178ed69093 0x13a67198a8b09d1)) (q (w 0x3d9a46ecf3320ed 0x150473f49078162 0xd042f586a2921b 0xe6426084a09233) (w 0x14846a08418924b 0x24e628f851b07ae 0xf5c3a288970a2d 0x4040ad8b790d8e))) (q (q (w 0x19542d148979272 0x1a8a2d1c1d1077a 0xb6415a46558e66 0x25762638e8c9273) (w 0xf4a4d9cefb1205 0x42fc2294a598326 0xc8c58ccf2508a7 0x128466d855e97e3)) (q (w 0x1b2c36387370e8a 0x77c0e9859098bb 0x29fc21e8cbe98cb 0x1dd63ba8d24887b) (w 0x8ca634c1932075 0x293c2b28e0308be 0x126e1c6849a98db 0x31e624884850c55)))) (q (q (q (w 0x150e2ec85431371 0x149c0968531211d 0x322e7528a8a8a4f 0x2a5a646c54b0ad1) (w 0x322c0964c97890e 0x302455184fa9917 0x1c6c69e4aa38bba 0x37143dc4ca58ae6)) (q (w 0x311e62387b8994f 0x1ee21f1cc3707c5 0x150449d45d18ba2 0x32a66b287b89277) (w 0x1ffa657cbf30865 0x366443f88830b2e 0x14d46d347ff910e 0x26404e851a9967))) (q (q (w 0x429a8d3304fe 0x72c115409d9236 0x1b2c4ab81a51d5e 0x341a0d2c6cd0dde) (w 0x4de29a9107026e 0x72e030842b1b61 0x146a084c1092175 0xd6c3d04ccf8a6a)) (q (w 0x336e222842899af 0x1874317c62f0f71 0x36b230ec4570ade 0xf2c2274cdd869a) (w 0x4b47518a8a99c3 0x300660087b899db 0x33f61aa85731cc1 0x2642680c3551cc1))))) (q (q (q (q (w 0x250c3dc42438486 0x26460968b469287 0x33da644cc371911 0x248483c4cf7986e) (w 0x341600580090002 0x32ca194c3290f71 0x78407f4cb38a8e 0x1f6a0f0c2c90b7a)) (q (w 0x215a684c7d30ce6 0x222a42bc85f0ce6 0xe6472b888b8ce6 0x3443e34d0f90ae) (w 0x26fe4df87a09a37 0x34a62b98bdd1679 0x190e5ef86431f8d 0x217a4d7c9af0f71))) (q (q (w 0x18c47024d418cea 0x119623287b89a9b 0x1ee2139c2730f71 0x19043dc427784ee) (w 0x18a631487b88c83 0x1ee2313c6270f71 0x18b43dc462b8c56 0x15ce2b987b88c5b)) (q (w 0x193a325c6130c95 0x24843dc464f8c26 0x15e630985789243 0x1ee2310c6210f71) (w 0x187c3dc46258c4a 0xa0630982808c3f 0x1ee2238c61308e1 0x18fc3dc46398c72)))) (q (q (q (w 0x117e22f87b88c7f 0x1ee2230c4610f71 0x184c237446388c6 0x11ce309847288df) (w 0x1ee2235c46b0f71 0x188c3dc446988d2 0xa0e30982828c47 0x1ee231dc63b0f71)) (q (w 0x9ec3dc427d84fa 0x1c2e309870a84f7 0x15da534ca690f71 0x2ac43dc45778c26) (w 0x2d3e5a787b89563 0x1ee25a3cb470f71 0x270c3dc4b6196c2 0x2e4e5c987b89387))) (q (q (w 0x28825efcbdf0f71 0x184c5e84a218c26 0x2f8e5f187b897a3 0x1ee25eacbd50f71) (w 0x3743dc48df91be 0x2abe55787b881bb 0x1ee25bacb750f71 0x2f5c3dc4b5d96ba)) (q (w 0x30c661887b897af 0x30625f0cbe10f71 0x25bc3dc4c198c26 0x31ae63587b892df) (w 0x305a608c6131821 0x31dc3dc4c178c26 0x2dfe5bf87b898ef 0x2f3265cccb90f71)))))) (q (q (q (q (q (w 0x34343dc4bcd8c26 0x34ae69587b89a1b 0x382679ccf30f71 0x34b43dc40e18c26) (w 0x334666887b89a5b 0x1ee2621cc430f71 0x359c3dc4d639ad6 0xbe01787b89acb)) (q (w 0x1ee2588cb110f71 0x366c3dc4d3f9a7e 0x34f669e87b89acf 0x1ee259bcb370f71) (w 0x38443dc4d6b9be2 0x33be67787b89af7 0x1ee24d6c9ad0f71 0x2cf43dc4a5b94b6))) (q (q (w 0x360673d87b8967b 0x39ba6c8ce790f71 0x357c3dc4d978c26 0x2f965f287b89abf) (w 0x1ee2326c6130c99 0x31c43dc4d9b9d26 0x35866b087b898e3 0x1ee26cfce8b0f71)) (q (w 0x3a9c3dc4c6198c2 0x36b675287b89b4f 0x1ee26dfcea10f71 0x3a8c3dc4dc59d66) (w 0x377e3098f009bb7 0x1ee26f0cf0f0f71 0x3d043dc49a19342 0x37c679f87b89bc7)))) (q (q (q (w 0x1ee259ccb390f71 0x3c743dc4df39dda 0x32163098c849c13 0x1ee258bcb170f71) (w 0x3b443dc4e119daa 0x39767e387b89c3f 0x1ee2452c6131149 0x379c3dc4e65a092)) (q (w 0x39be3098f629bcf 0x1c8273acfff0f71 0x33543dc47218c26 0x2fae5f587b899ab) (w 0x339a294c5290f71 0x184c2924ce78c26 0x282e3098a0a8a4b 0x21aa52fca5f0f71))) (q (q (w 0x35543dc486b8c26 0x4b609687b89aab 0x1ee273cd0b70f71 0x423c3dc4e7ba096) (w 0x2a7654e87b89d17 0x1ee2746cf4f0f71 0xcf43dc474d8e9a 0x26e64dc87b8867b)) (q (w 0x1ee2497c92f0f71 0x37e43dc4c7598ea 0x347668e87b89bf3 0x1ee26e4cdc90f71) (w 0x3de43dc41ef83de 0x3a863098f1a9d27 0x1ee22dbc6130b6d 0x184c66f421b8436))))) (q (q (q (q (w 0x3a8e89987b899bf 0x43f2752d1250f71 0x5dc3dc4ea78c26 0x32d665a87b882ef) (w 0x1ee25c6c6131719 0x2b243dc421d843a 0x10ce21987b89593 0x1ee23a8c7510f71)) (q (w 0x2b643dc424f849e 0x1b8637087b895b3 0x1ee240fc613103d 0x134c3dc463d8c7a) (w 0xb9e17387b889a7 0x1ee2587cb0f0f71 0xe243dc46b58d6a 0x16262c487b88713))) (q (q (w 0x1ee211ac2350f71 0x2e543dc4bbf977e 0x2fb65f687b8972b 0x1ee2596cb2d0f71) (w 0x13d43dc4bf397e6 0xf7e1ef87b889eb 0x1ee2291c5230f71 0x123c3dc47918f22)) (q (w 0x3ace89687b8891f 0x1ee22ecc5d90f71 0x2cd43dc4aab9556 0x304e60987b8966b) (w 0x1ee24b8c61312e1 0x41fc3dc41bf837e 0x212630988489d6f 0x176a61dcc3b0f71)))) (q (q (q (w 0x2f3c3dc45db8c26 0xece30983b2979f 0x1ee2309cf310f71 0x31e43dc4c6d98da) (w 0x149e29387b898f3 0x1ee22a1c5430f71 0x32943dc4c8b9916 0xf8e1f187b8994b)) (q (w 0x1ee2657ccaf0f71 0x33b43dc4d039a06 0x33f667e87b899db 0x1ee24c8c9910f71) (w 0x34a43dc4ebb9f52 0x190e32187b89a53 0xbc23dccf7f0f51 0x11c2764cfef05aa))) (q (q (w 0xc8c6a64adf95be 0x21c4260887a9a9b 0x3b564ed85fc9da3 0x43b2776c99302bd) (w 0xeec2fd4ef18326 0x10dc3bb43bb8bfa 0x40ac24b86788eef 0x33961c58ce49deb)) (q (w 0xe3c1f0853d1821 0x3bde12491169823 0x3c060c481151c7d 0x2bbe7b484c315dd) (w 0x10cc26a8cc50895 0x11942018ad50722 0x18aa225ce7b1b5a 0x39040924ad58132))))))))) (q (q (q (q (q (q (q (q (w 0x11047214e418322 0x6447208d250a92 0x6442a28f169c83 0x3c1629b812c8a8b) (w 0x1a8a66ec19119b9 0x3c3e1a190e7081a 0x39fa788c35f0e45 0xc3c13f4f1787c2)) (q (w 0x246a78dcd330d42 0x1a8c48c82151456 0x169c4b586b89e3b 0x18dc79c82530e46) (w 0x3c8e5d386391532 0x28645158cb30f61 0x18fc79c8f2313fe 0x18e454c86370c82))) (q (q (w 0x43ec2dc8fd69e47 0x3cc65e582ed1e57 0x9644ff8a491456 0x18fc3188f391432) (w 0x18e454c86370c82 0x3cc279bcf230aae 0x2e9c39185a70c0e 0x3ce479b825904a6)) (q (w 0x2a643188f230aae 0x190431b81a11e3a 0x86477d46078c72 0x17ac31bc21d0afa) (w 0x376c6d686089df7 0x376e3dc913e8c13 0x376c420899f11b5 0xbb4832913e9bb7)))) (q (q (q (w 0x18243d687bb0f62 0x96410c869f0c62 0x150429085eb17b6 0x2f9a304c9970a6a) (w 0x18243518f1d8432 0x415c5a84f238bd6 0xbb473d8fd120b2 0x28642248d590b2a)) (q (w 0x2f6c041860b085e 0x8543188f23135e 0x2464631834b0432 0x2d7430486a318a6) (w 0x18262f586370bd6 0x15dc33c88750279 0xd8409e46378c12 0x6ec00480290156))) (q (q (w 0x3c7c45682530546 0xab431b8b6d1bf6 0x265c2d8819b033e 0x39bc2a085350bd6) (w 0x246409e40ab8c12 0x3c746cb40ab8156 0xbb2129c6090156 0x1962151c173026e)) (q (w 0x19e430446378c62 0x3ec1ff8a8c96a3 0x313c4ca87ad1946 0x12b43d08061203e) (w 0xa8c1b3823d1a8e 0x66c156819f05f2 0xd441a083231cde 0x161c2c285db0106))))) (q (q (q (q (w 0x18c430582150b9a 0x339c1c88487092a 0x94c2f589b317b6 0x2ac6cb821916a2) (w 0xd041b443678c12 0xab41b380ab1b2e 0x414a1b3c6091cde 0x3e44318fc115ba)) (q (w 0x351c0b0816b026e 0xab40cf82f906ce 0xd041918e6f0336 0x121c24a86310bb6) (w 0x26cc5ed8ce70722 0x365c10c8b510bd6 0x136a07cc6090156 0x3e209bc2ad0cfa))) (q (q (w 0x121c25681370546 0x176c2c289b30722 0x2f6c3058b510b9a 0xd4410c821504a6) (w 0x2ac6738d970682 0x2ae2f586091cde 0xd446cb40f9a056 0xd840558916826f)) (q (w 0x85612c8f3882c3 0x58448f42538bd6 0x151c1c8416184a6 0x43ec0c084c88547) (w 0xa8c60f8e330102 0x18fc12981610a96 0x2ac2f586a30d3e 0x1832040c0f902e6)))) (q (q (q (w 0x17ac5b081618892 0xd441a5821905da 0x15f2040c0f90102 0xd4405585eb2056) (w 0xa8e5ec8bd28303 0x3e9209bc181026d 0xc8432b42f98156 0x39544a7855d00a6)) (q (w 0x236c389842f1432 0x1eec3d482d506ea 0x8fc4ff8a2b0c42 0x67c17c8b191e6a) (w 0x60404080ab0336 0x1a8c2a58521177e 0xd4409b869f0c62 0x17ac1a882150bd6))) (q (q (w 0x6061a58252826f 0x20b441489eb0fed 0x8563d687e11056 0xdc2129c2ad0f71) (w 0xbe616a865911ae 0x246c3eb8dd90b2a 0x60404080ab05e2 0x376c22d434b8602)) (q (w 0x60404083010f5e 0x29ec2c487ad0a42 0x3e464f857d0816 0x2ac34f84910aa2) (w 0x17ac1a582190d46 0xbe21a5c2ad026e 0x1a8c41b821916ca 0xbe604085eb1232)))))) (q (q (q (q (q (w 0x12442a8840b1e55 0x17ac48d83410d3e 0x60409b80810156 0x3c721a8c34b05f2) (w 0x18fc2428e051cba 0xbe41a8878f0aa2 0xd2c07c81370156 0x15443c790fa85f3)) (q (w 0xd04351869f0922 0x2ac2f582f9104a 0xbe61a58181026e 0xbe42be83410279) (w 0x157217cc0f90bd6 0x246a1a5c713129e 0xd044988be7135e 0x31cc2f580ab0432))) (q (q (w 0x4f407c82f90c62 0xbe43188c730682 0x876497821c85f3 0xbe410e8eb917cd) (w 0x3b2446d435181f2 0x2ac15682f10fae 0x18c418081810102 0x17ac1a882190d3e)) (q (w 0xbe42f58b610892 0x8640b0435181f2 0x17ac5b083510d46 0x2b720b0c0f905f2) (w 0x20943188e030972 0x246434e883709b6 0x86610e85eb16c2 0x20940418a4111b5)))) (q (q (q (w 0x20e2f5883709b6 0x29cc2b78a870cb1 0x16e43d443519ba6 0x20c1a0869f0c62) (w 0x8740b08b610892 0x2040c082f901f2 0x24d21b3c5eb055a 0x3f5c4598dd319f2)) (q (w 0x3a6c12983710e1a 0x20c1b3884b1122 0x11245248dd10f46 0x17ac5b080ab12d6) (w 0xbe40b08219043a 0xab4040818101f2 0x43ec0d383508107 0x2ac42587d71086))) (q (q (w 0x29246e887a30c62 0x1a7c248844912d6 0x20c191857d0d46 0x5860c080f90bd6) (w 0x3a6c1ba8dcb1455 0x8fc4ff85951122 0x67c525893511b6 0x5847d285eb0336)) (q (w 0x1e8c31880810156 0x11244b58a491ba2 0x15f4351869f0922 0x3e42f580830646) (w 0x60415687b9055a 0x20c19180f90afa 0x1e3c7d240f98bd6 0x1a7c24880f90aa2))))) (q (q (q (q (w 0x4dc04183230d46 0xf42041c5eb0156 0x28c0a280931296 0x1e94040881300be) (w 0x153c48f8357069a 0x3e67ea800b02e6 0x182c0d081e301fd 0x1a6c15283471e26)) (q (w 0xe0a09bc94b0706 0x2944a581a104b6 0x5cc099805f028a 0xd342a7854101f2) (w 0x1e940408fd506aa 0xf1c5e8405f86ae 0x238424d80ff025a 0x68405283d101c6))) (q (q (w 0x252c09b839104b6 0x3e40b9805f000e 0x3f542a785410a9a 0x204c1ab87a50102) (w 0x37dc0dd405f923e 0xf0c6b8408186ae 0x5442a5881281f3 0x41744204133a07a)) (q (w 0x335a09bc54b1a36 0x34409b41618266 0xd6c86e854b02c2 0x3f52068c1330f42) (w 0x40aa099c2ed06b6 0x449a099c1330a6a 0x2b140ae4137999e 0x1c444ed85fa82c3)))) (q (q (q (w 0x10b20c0ceb50492 0x80e03a823d0406 0x32a46aa80951b7d 0xa8c1c840959ac6) (w 0x15cc38d85dd16ba 0x87629a84ee8433 0x2f22129c71506e1 0x274c81542a38ece)) (q (w 0xa2c19c42a58cf2 0x3ad4467821103a2 0x1c5421b8b251222 0x393c3a489db0e9e) (w 0xc601880f483a3 0x1ec2108c86d10a5 0xb541b842f99eca 0xcac196884c868f))) (q (q (w 0xd4610581f2865b 0x37ba1b3c5371c0d 0xd6468043698a42 0xf4603788ea8787) (w 0x116e24f898d0cb9 0x125624d890520f9 0xe4224dc9bf0f51 0x44142bc8ad308c2)) (q (w 0x8c2c98a251422 0x153e29b83d289df 0x16160248053028d 0x139e3a784e70859) (w 0x229a2c3ca5706e5 0x188c54b458990de 0x118450c90270002 0x10b42878a11220a))))))) (q (q (q (q (q (q (w 0x38c011802b144a 0x20922c9c0b3012e 0x164a195c32d0656 0x8c0158a250cf2) (w 0xcb6059809701c6 0x1fca2c9cae9093d 0x2b42b48173031e 0x17f43bc87af0da2)) (q (w 0x17545b387948b73 0x257a2dcc7b70b72 0x1e8c1af820316ce 0xa42dc823f1062) (w 0x28442178a590056 0xe3424380e30f42 0x25c6988dcd08da 0x1ee059807b065a))) (q (q (w 0x38c03d84551421 0x11b41c7838d0166 0x157203dc097065a 0x80e3a287b10d86) (w 0x121c2dcc9030f29 0xcb46e6807b08da 0xac337407b812e 0x2cc071807b0046)) (q (w 0x25c196846d071e 0xcb6473849e80f7 0x277c2f2832112bd 0x3b5487945eb8b9e) (w 0x18260ae89d10d9a 0x182448f8355122d 0x165c379460980c2 0x201c404860b834e)))) (q (q (q (w 0x18430487f51006 0x20c44a581e48c13 0x17ac0d08609047e 0x175420683910796) (w 0x18943d181c3085e 0x12c02684250b9e 0xfac513849500e2 0x35b22f5c45f001a)) (q (w 0x173a337cbef0ae6 0x232c1f583cd19d6 0x281a3a4c0771176 0x1d242f54767812e) (w 0x117c04b80ad0ece 0x129c25580cf0cde 0x1c9a2f5c0b300f6 0x247c41887a9139a))) (q (q (w 0xf2c16582f31372 0x187c20683910cd6 0xfac51384950b9e 0x1e8c03b88bb1196) (w 0x281c335c06108be 0x129c04b80ad0bd6 0x17ae03d80cf0956 0x25544a590131afd)) (q (w 0x1c9c41886088e4f 0x19ac21789e10baa 0x173c30f90110f46 0x1254038804d084a) (w 0x67c00683eb144e 0x25c05685eb033a 0x12ac067866f08be 0x1256059807b094e))))) (q (q (q (q (w 0x33c24a8b150859 0x125603d84ab012e 0xbec0f28dd30341 0x245c1aa8dc504c2) (w 0x309434f45eb8ba2 0xd5413082fb03ca 0x17ac48b861f0b86 0xa400e87951372)) (q (w 0xe441e58a19085a 0x117c2558023220a 0x2cc24a80db11fa 0x245403d84a7012e) (w 0x23f42dc89e2803b 0x25c75380b301b6 0x12ac00e8bd1090a 0x1572130c07b094e))) (q (q (w 0x1ec436183eb09ce 0xd7c45d842f001a 0x12560c6814685f7 0x22ec363842f0405) (w 0x32101c2230222 0xbec10187a3121e 0x10c24a42038f42 0x341f5842d0096)) (q (w 0x22ea17dc91f1faa 0x240c4f1842b140e 0x98406782fb0406 0x122404b8ea7015a) (w 0x12ac00e8bd1090a 0x1d3a00ec07b094e 0x3f543d8855d1926 0x6ec0cd89e10a82)))) (q (q (q (w 0x14742e78ad30a42 0x12c02683810aee 0x1841f38f33121e 0x3455a842f144a) (w 0x28941f3802320fa 0x2b400e846508ba 0x1ec25580b3012e 0x1ec33c8464803b)) (q (w 0x7600e8fa5003a 0x117a101ca191421 0x98621581310cf2 0x1ec255809711d6) (w 0x40ac22f42fb803a 0x289421581310703 0x1ec25582fb1852 0x11741c042fb803a))) (q (q (w 0xbec25590e30262 0x9821c0c07b003a 0xbec1c0890f00e2 0x7603d84ab003a) (w 0x4c4241848504c5 0x2a2c698407b803a 0x62c4a6856d0ad6 0x10aa0c5c09701be)) (q (w 0x129c255856d02c6 0x62a0b1c07b003a 0x1ec00e81631422 0x35da03dc01d06ca) (w 0xd9400e416387d2 0x157c4cd849c8317 0x431417c859284c3 0x166a131c457085e)))))) (q (q (q (q (q (w 0xbe620a82030906 0x1ec217dc50f1b99 0x10bc574438180f6 0x37c4318a11093e) (w 0x25c22b80ad0f5a 0x284224ec18b00f6 0x98e3d680df04c6 0x12745d182f91a11)) (q (w 0x25c22b87ad01be 0x25bc7d242f98316 0x1cec17c84a70956 0x413382b30e0a) (w 0xbe61c080ad0cf2 0xbe617c818b0f49 0xac10191050709 0x7404b80df00e6))) (q (q (w 0x33400642038316 0x35c25384ab0cd2 0xbe416583ff0406 0x3360c5801d012e) (w 0x1ec04b80ad04c5 0xfac4fd83810316 0x360a066c01d019a 0x35c5f44203834e)) (q (w 0xfac7d24263803a 0xbf2131c26307d2 0x74039802909de 0x62c06f8d950056) (w 0x260217cc263012e 0x224c42687db034e 0xb4c50042fd9046 0x19cc40d87d3108a)))) (q (q (q (w 0x176441882fd1f5a 0x278c23742fd885e 0x12745b7909f05fa 0xe0403d80ad0856) (w 0xac00e807305f6 0x33417c809701be 0x1f32066c18b04c6 0x127c5d18ffd0cea)) (q (w 0xfd43d287450e6a 0x11cc217849d0bb2 0x3341f3842b16de 0x37c17d80730056) (w 0x2b41c082630f5a 0x62c00e809708ae 0x26aa039c01d06b6 0xfac52340cd812e))) (q (q (w 0x7206fc01d00e6 0x33406f81ab8356 0x1ce00e80730192 0x740b5816f1aed) (w 0x25d40398d76819b 0x1eb206fc01d012e 0x2b41c984ab0946 0xf44216416b88ae)) (q (w 0x226c699827e82df 0x1cc21642638002 0x279406f801d02d2 0x7404b80df0246) (w 0x19220b4c1ab01bf 0x290c0ce87230c02 0x2dd464c900b04fe 0x15cc5f0800d03f6))))) (q (q (q (q (w 0x5a40d5c38d162e 0x11cc236838d076a 0x25c255802b1b9a 0x37e06f80730316) (w 0x1cc06f809702dd 0x1cec0b54073803a 0x1ec1ad90c481bf 0x7403980c902d3)) (q (w 0x5a4039416b97d2 0xd6c1764169803a 0x1bc0b9842d0b0a 0x7ee1b0826282df) (w 0x5bc1da841f0356 0x11b46e6838d0912 0x1c03d809708e6 0x740b480cb02d6))) (q (q (w 0x332039c18b00e6 0x32c40fd407b87d2 0x32c03d8dcd00e6 0x7404b816b02d2) (w 0x1364480401d8316 0x47428f40738952 0x74678407b87d2 0x33600e84ac812f)) (q (w 0x29c24a83df0289 0x15d477283910f22 0x12c021902b1cf2 0x1ec0c68357009a) (w 0x257a026c35516d6 0x2864815835501ba 0x13603d804d0852 0x5a600e807b2055)))) (q (q (q (w 0x29432890cf0c55 0x52c0a2849301d6 0x5be1a6895e82d7 0x5ba023c0470825) (w 0x9fc63c418b86aa 0x2784053819f029e 0x2bdc02885cf0402 0x87a0fdc0470096)) (q (w 0x52c1f1840f0816 0x15d402381fb02d6 0x11e00e8b6b1cf2 0x11c5e580dd1dfd) (w 0xd5473c85750316 0x2dac0c6804d02d2 0x36c00e807b012e 0x11e1ab800701c6))) (q (q (w 0x1ec1aa902b1cf1 0x2dac02383eb0aea 0xd5c00380e3003a 0xcec81583de808f) (w 0x6341ab8145092a 0x1ca026c05b00f6 0x1394470804d0096 0x38c00e804701de)) (q (w 0x11e1ab800701b6 0xd345218a030c55 0x40ac1ab812d025e 0x13940c6811b023a) (w 0x273c0b7404d89b2 0x16c0c681450676 0x3bc02688e100f7 0x1c06d80e3094e)))))))) (q (q (q (q (q (q (w 0x2712026c04706ae 0xd344af845d1856 0x7741c890190706 0x38c03d818d006a) (w 0xd5c00380db01e6 0x150432582aa80f7 0x4b206ec96f0506 0xd6412f40ef88e2)) (q (w 0x404c5da814500b2 0x36c0c680f300f6 0x252a03dc357000e 0x63403d80ff1536) (w 0x1341ab800701b6 0x3ce815812c80f7 0x24ec1f683551135 0x1e40a5805701e6))) (q (q (w 0xe0c12880590426 0x31040b54057831a 0x29a41aa88c70092 0x1260c6835708ca) (w 0x77c0248355205d 0x3b41c180a50342 0x69c20d4049831a 0x40dc53282f1201a)) (q (w 0xf541c983a31fde 0x11447aa83550722 0x4b40a5856900b6 0x1e8c6d880492056) (w 0x15c0d081df04aa 0x11c0c680e30706 0x29407580ed009a 0x1c06d807b014e)))) (q (q (q (w 0x37b44af404986ae 0xcec1a680578002 0x50c1ab833b1486 0x5ba024c07b0092) (w 0x299203cc11b023a 0x1ee17890370c16 0x1ec7d2902b162d 0x36c47aa83570f4a)) (q (w 0x3ae1c1823f0f46 0x95407f81410ad2 0x634177838303ba 0x3b407982208283) (w 0xecc2934169823a 0x5a40758569153e 0x8fc12f901100f6 0x1440a087a3031a))) (q (q (w 0x1ee029811d0236 0x3ae07680f3025d 0x3ac1c1835900f5 0x47408d8079031a) (w 0x36c023804d0092 0x1e941ab800701c6 0xd643d18db106ae 0x15b47aa4049808e)) (q (w 0x1340c68049085e 0xd5c00380db008e 0x1362d989408093 0x79422f80350721) (w 0x23846fc81c30466 0x1ee01a844c80f3 0x70c1c88ded1831 0x3fc0f280a70286))))) (q (q (q (q (w 0x177c470807900f6 0xd5c57289e90c1e 0xd341ac8ba5000e 0x634177825b0706) (w 0x2c8424480fe80f3 0x15a03dc8e10722 0x16d40f1807b1fe2 0xd3402680790b52)) (q (w 0x96c1aa827f0706 0x6341ab819d05de 0x1c2c08e812c809b 0x16c6b68145029e) (w 0x139447084e30b76 0x174c3018e45154e 0x53a02bc0a5000e 0x39144708bff00b6))) (q (q (w 0x16e0528007006e 0xf1c25680dd01dd 0xe342718e4901fe 0x15c4a0805b0716) (w 0xd5412c81a1014a 0xd640c683572026 0x4740754057976a 0x252c1aa8059028a)) (q (w 0x1345da805701da 0x36c0c680470092 0x11e1ab800701c6 0x1c6c81540499162) (w 0x9640e6404d8cf2 0x16605a893880af 0x402202dc4a51b55 0x30dc03ccb6b003a)))) (q (q (q (w 0x18aa05accbd00f7 0x8fc5f840dd9532 0xb541ba834701d7 0x15cc61a8bf281db) (w 0x46e641907c81ff 0x36441c88491195d 0x4be2b98bd50e36 0xf9c03c83a90235)) (q (w 0x1e481580fe8237 0x330c61541418236 0x50e23283e711e2 0x5a653b80ad180d) (w 0x7fc09580931d05 0x50c52888f115ee 0x165431b414388ca 0x12948748d9a82d7))) (q (q (w 0x68456489430b5a 0x5be1a0833f061e 0x23720e1c1b3194d 0x137403c41cd8ae6) (w 0x1e469581ce83bf 0x354c67941cf8ae6 0x79623283e71466 0x7ee2b9835f0129)) (q (w 0x1472110c3e11619 0x380a128c3ed1446 0x9561c685351812 0x5a6290842f02d1) (w 0x30c4141c0ff1949 0xbe665985648557 0x378c51589ff1e49 0x386a17ec5731612)))))) (q (q (q (q (q (w 0xcee0cf827319de 0x18e42ec8c2f186d 0x5e00b80788703 0xea403c84d51201) (w 0x15ac5d2844e870b 0x152c55089691e1e 0x4c431d88f88767 0x2d0c2f083ef13ce)) (q (w 0xc6c0d08ba9135e 0x189c3178d61053a 0x2400388df03b2 0x329c0dc85731b1a) (w 0x3a345ee8d0c853b 0x15cc1c68b751ad6 0x84c1bd43d191be 0x111c60a8e190c1a))) (q (q (w 0x2e541c88d0d1686 0xf442368385025a 0x363446f81d9053a 0x6dc00380090ae6) (w 0x15920dbcca70372 0x197c1c88403080a 0xbc2d583890c76 0x237c0ec8573036e)) (q (w 0x15920dbcca70372 0x2fcc1c8812d0796 0x8ec6af8b43070a 0x237c653835f046e) (w 0xa760db85731ada 0x2f7447c84631969 0x341f7842b0262 0xf44236437b83b2)))) (q (q (q (w 0x2d0c1bd800b1ac2 0xd7c11b823b162e 0x15cc6b688df194e 0x2a211bc29d036e) (w 0x2a60a5814d031e 0x329c2b982c10c5d 0x15cc1608b748297 0x11b20a6c237194e)) (q (w 0x2fcc0a5814d1c42 0x8dc65385731686 0xe2c588414b8016 0x37c45ba8e190b7a) (w 0x2f845d482731672 0x7642b9814b00aa 0x52e11b8ca711be 0xd7458680b307dd))) (q (q (w 0x7642b985bd0716 0x329c11b81b511be 0x2a247bb414d8296 0x18a431783910cbe) (w 0x15cc2d583890582 0xcec52d423b83b2 0x2f7416382c105fa 0x329c2b9823b029a)) (q (w 0x5360a5823711be 0x8ee5ba827b0019 0xfbc09883651175 0x8ec0a68b171686) (w 0x6dc11b81b50296 0x2f7a0a5c573194e 0xaec5fc837d0bca 0xe445fd89af0362))))) (q (q (q (w 0x15920a6c5731686 0x2ccc78841b18d2a 0x5346b081b117be 0x2dfc0058df308da) (w 0xf041e283a307de 0x2c5c4d78391073e 0x52c2b98b4317e6 0x18ec59b8668829b)) (q (w 0x15cc0a68b4317e6 0x341f58b3c8363 0x66c72c85bd005a 0x2cea016c5730be6) (w 0x118c22f802d149e 0x2d0c5f98b17135e 0x534557838d0296 0x20420dac1b10ae6))) (q (q (w 0x1cac7558b9715ae 0x1e8471a815d0d9a 0xd842b280ad02e6 0x1e8c2588c1506aa) (w 0x16a40d783b11ac2 0x293c5fc8b071612 0xf5c4d783931b76 0x52c5a18bf3162e)) (w 0x2dd41338aaf071a 0x190c2b98627029a 0xdbc1b1036a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1917106),(2,27202970889757340920266758),(8,435608955238943130092068502454892681674762),(10,15704932439),(11,1040453024387555530),(12,124836680667673518697349151),(14,14161666199),(15,72846304000435343800713398),(19,8560262142083443318919),(22,23021416407076794149391889443272594995096633622642),(23,9187577556224219463794),(24,55616823422429918951276679),(35,7121154867514808877195),(36,64986883959153833083592850),(38,132506319429747),(43,1085481873164476589),(44,11437526309087280939033),(45,1035947225468428422),(47,9335137991967364071457),(57,8006855315719552426126),(60,127008090284239),(61,1121523315238363340),(62,1035928528602734689),(63,708186330525489717430808944659),(64,7121289984850552684678),(65,139104395567159),(67,56831271426894235342291427456484769871),(68,34456525915544701768908806),(69,511841506800300719987525046715560516452374),(70,134700644655253),(72,13893034123),(74,8338914727845095194738),(75,972895730905194647),(78,1139539363686203574),(84,4969747492410194540301355496652940),(85,1139543211574140983),(87,113647623771502378138214455),(89,1695927),(90,1121528813870309583),(102,972895730905170071),(104,139103053217825),(110,9150580471538992431218),(111,235859405758615),(112,9187460451637516640371),(117,1139543212646965297),(118,792358098593123057195991621664),(119,66801195282514881545879698),(121,121510666363086),(124,127008157278374),(127,8892389116448593272946),(132,225322014140726817328243908630),(136,10552519497137359413270),(137,517249968773450285720801619279105248075823),(139,707150362641645626),(141,8892389116448727556303),(146,1013430876934512797),(150,995415378846400626),(151,8892389116448727556210),(152,123709286916303),(153,1139532212229529633),(155,76472638710391065552306209),(157,710606902395427608525661249562),(158,2039994),(159,76473561115163589048770715),(160,1085496718316462287),(161,4888642612495138361615667000754290),(165,8671010169867101323378),(166,71032915311551294981095538),(171,4178651795082777512440015679045646),(176,26599578134303431016497166),(177,986402128183541899),(178,279794096099992167325771186190),(180,547234484875516184432147161114),(181,1693488165703065656),(183,76473745609623726764548210),(186,864778000343957537),(187,626464461073684928479320195186),(188,3579078221848289452046),(189,8892344059007814869023),(192,34156139369243294849949728),(193,299615645498780756036223762457),(194,60149335686491133622616095),(197,119859720986781),(204,222104838832168),(210,86743637538542289527496718),(213,39050758157558347525740937875790282866),(215,1044962122311000233),(216,75264303281180533226553458),(218,623992812715143209844072595570),(219,5111763978252071811678500864278642),(222,12322934001327489499150),(223,76171477238713925323776114),(225,8671010155020405497970),(227,8634067138824708964486),(228,130868618266211813188427790),(229,936857584747798543),(230,71032915284523648158122098),(231,71032915266509249380204658),(232,20605326087138375573040540156894117916),(237,128654806810711),(239,1121523315909517519),(240,614090803631881119930512515220),(242,9335110967620418527346),(244,960732746783178471124440047654),(247,4685783854137226491796772124737650),(248,32340684347767820887670790),(250,5030631863957386563715866889134251),(252,9150666051479267647654),(253,71032915284528045936205938),(255,8892389103253648261258),(256,1067469673812541582),(257,279805581116675472230868787222),(258,138550948593688),(262,1139531665762771132),(263,4612122915974116999197),(264,8265105228602035347534),(266,4543799557759496850596632258363447),(268,9335137998015349612658),(269,9187564043226246914162),(270,9335101963719967056025),(271,1062978718636040331),(272,71032730817081811550978186),(274,1085494517749563561),(275,11142342363015744405542),(280,103972048137830297382748184),(281,8486475169637500330190),(282,626470506182407361891413753970),(289,2292058378761886241077369967296518),(295,1139531664957284466),(296,1058470172011749515),(297,1950094376806318112),(298,9335137998014946959561),(304,240186967199498103152342990870),(305,1053963271567491218),(306,131954281717937),(312,138553499009120),(314,15705006261),(315,99517816004722),(316,1053968771272007719),(318,102816350888050),(320,819754100241612915),(321,72846451641947976275509362),(322,34456525938062699905761286),(324,871577493332486215196691660830),(326,4612122915974116933661),(327,931043344219167655751412547668),(328,9335110970919221928151),(330,2454453846526542553223684694417430),(336,7969808679346279465096),(337,1000369195234265582234898202696),(338,119310904819827),(339,846820507706706249576388157522),(340,15704998013),(341,616566986015761324875837718642),(348,102266997989522),(350,69521536658088626178605256),(351,1058466322848080019),(353,8043645209531005018145),(356,136355549880457),(368,8670983144970735247570),(369,8855365002463449587776),(370,911198830801286066893874798640),(371,8670956121169920614514),(373,138552291049550),(374,123158188490785),(376,14631256184),(378,279803768244540444497489870862),(380,76473192207307014848250063),(381,995413179554685074),(383,279803768576604373966018437152),(394,851278747542053002),(404,8486470661086043594866),(405,1135012671697158205),(406,240186967199498103152007438358),(408,1842040971433844776),(410,747805852612901954708832616486),(412,37478951172067865624117276),(414,1139547610090717298),(419,11806461178467179749408),(421,1445708812874547232),(424,10994750418568285085706),(435,1013430326775996573),(436,12987503185538090393632),(438,31435871731116696058249230),(446,1121523865665241272),(448,9335174030110165229682),(451,18943588268311194510422012578471608343),(452,9187537018878160076914),(458,3579060206902842753046),(461,25994783138088232987738118),(466,118210990121095),(473,9335065914028267380889),(477,7464223873909382567510261274902572),(481,1062978719843885228),(489,1013430876330262681),(492,827043686533867342118183862342),(504,5132053817309458581753037564625034),(507,55497418989722276008234279252146061382),(508,13245271208861257801798),(510,1292558934397468686),(511,1116998272919207993),(512,37480722275694266527842348),(516,13624508557),(523,1121528814205796521),(528,76473745654659724246352064),(537,8670960626972531286130),(540,34155733468823776454246414),(541,76473561092630749182853276),(542,8670983143871089336518),(548,132506252378321),(549,76472675644424257424441458),(553,9335137998013872963760),(556,66499000698567076326113426),(557,36573843362474465589395478),(559,118211795902578),(560,120410819158130),(561,117112149532786),(562,120410953375858),(564,118211661160562),(565,120410684416114),(567,963886882650996851),(570,138550948626460),(573,1040455768535589002),(574,123323420671523352985853984),(576,6957173539756478022558477596229657),(583,38386042735230309766337391595998986354),(586,66498041229166870657138828),(587,1139539913039519931),(589,105563720712225),(599,7969961829224621981831),(612,128657491427352),(613,1837521980254421017),(614,12987052816778052313120),(615,11806740428032691372064),(617,8080281956762583310425),(621,9150449853955188408377),(624,1013430325232271517),(628,1085491219952566425),(629,136903761952921),(630,616566985831266862540575596744),(634,69823472938063306794721394),(636,1117015867454570648),(638,1058470171944280203),(639,74961665925842512922214550),(645,101250895091998261088796686),(657,75264155635162102235725938),(658,981902925864427635),(660,1139528917520367730),(663,37480131907821365445066780),(669,8560329705972183736494),(673,9335174024612942643314),(674,1121520016166494365),(679,8302021235297884545177),(681,7626800098753644282063944331755574),(688,69823804979453883109982376),(689,8523364152535823220878),(697,129208120270962),(699,15436898419),(700,15705333875),(702,1139547610761625714),(704,31435871654537908059422734),(707,11806997166746556137504),(708,9298276029016866521177),(711,623994324019996184319509495980),(718,37222278495847171376844260680000602142),(721,4132543599405718667321),(731,9187428918740993122419),(741,581900130225930512271197724686),(744,9335174026812032729202),(747,37783101318056363772248104),(748,1139547609688113266),(749,76473708761182572748939379),(755,71032730754029767500349595),(758,76473450479738995181469876),(759,8043600154838469697559),(760,9298244509318241714380),(763,710614156725252678529719926816),(764,4178456185445957092522482012119072),(771,42041805153809293222161016409197264951),(777,71032915262005098922950770),(778,130568453148416927244681254),(782,97863179329587),(783,134705409843314),(784,134705409581170),(785,134704335839346),(786,124808731189362),(787,134155586912370),(788,134155586650226),(789,134154512908402),(790,1099002567986659442),(791,124258908258418),(794,14206428078128464511811598),(796,139104933027954),(797,136905641074802),(798,1139547609419292786),(799,139104664330354),(800,139104664068210),(801,76171477279255118063509618),(803,76473745627647470988599449),(806,9335169523759611019379),(807,1117027411990839411),(810,9335043406478376927403),(811,123159933567072),(816,8707921672962785812686),(817,131957033476281),(818,279798327561762288056119066655),(819,34154552728566677006180377),(828,1917043),(831,138553096405056),(834,15053101673180065120314),(840,37783396393906147640672288),(841,100061396852759),(843,139104932995265),(844,1916979),(851,213856219643910),(852,8486466158039661658246),(853,213308745809960),(854,34456525915544702910005266),(855,222652312666118),(856,9335137998015013953709),(857,224853617901608),(858,1017931725836279922),(859,279807093454649707523289243680),(860,128657894621280),(861,3547439),(862,3449113),(863,3514649),(864,3547417),(866,11437373171306787553299),(867,3383583),(868,9335065931623406231705),(871,9187564043226247004313),(872,3547423),(873,216057524879400),(874,218256548134952),(875,6287829244992428595538186706436102),(876,14610379815411035881530),(877,1598813605334491183),(878,990912328437547147),(879,3186983),(880,9335174018562608398450),(882,164380478373928),(885,19647258394225192691089440),(887,3481903),(889,34155991687194967395319822),(890,7626800101776549316084055187292256),(891,9150449851754554531870),(892,869298644347756697),(893,1819518576525467666),(894,96718677764131256539545629),(895,1589801458478759958),(896,16624574905800796888285198),(899,3547447),(900,436899197472727065),(906,3547457),(907,3252579),(908,963870386419859479),(909,1085496717980950733),(910,222656742391880),(911,224306009833544),(912,123157785501792),(913,8560329705972183711912),(914,8265006119717513207839),(916,13577312604387119996975),(917,3481935),(918,3514703),(920,1121530461929537689),(921,130305953980587),(922,3383639),(923,3449175),(925,3514711),(927,3318105),(928,36271648864101102483046444),(929,9150666030035837517881),(933,39881505337821465426856402930716893210),(934,616562451916671906465533198450),(936,76473450479738444485828722),(937,623996742093032377856596467912),(940,136354877808745),(941,26297162157928486757777430),(942,1400676665629884454),(948,1445708812874612768),(949,5131994359914411147643331310567456),(950,931005871429635980159749652510),(952,76473708761182573486997692),(953,41210936217157393979016444960349552672),(954,8892344074954693935261),(955,34155733468823776722993184),(958,4868288394206855202742365730365466),(959,121509928083591),(960,29319698112917294823981070),(961,7627097208897392872371151748735037),(963,36574286124867380446691360),(964,11806208973589243494429),(969,1085473625149415596),(970,2064602),(972,132504104632497),(973,3383631),(988,136352328237113),(997,963870386016215063),(1003,119859653853248),(1011,64987289796530653948436616),(1022,75264524637605818181296335),(1023,5030631862445970836595770831593519),(1026,8634085138376321482785),(1033,123155906756641),(1039,102266796138550),(1048,131954280636463),(1050,31131869222130632009891854),(1060,115462613713011),(1067,138554170261582),(1069,1008911880251736097),(1072,8043744286519219970071),(1073,1117015867252736089),(1074,871584749544235018415329902624),(1075,9150296712869919252510),(1076,9150666047630171045977),(1077,9150593984536695955545),(1082,1085496717980688557),(1084,1008911880251703329),(1088,702645109115854879),(1090,626472924402976964624937893966),(1093,128658296512614),(1095,8670956116774760267930),(1098,131957100593264),(1099,542281209391555010140188172302),(1101,16913350842),(1102,1058466322847948881),(1105,5132066196407619980652129329676442),(1106,16912957555),(1108,931005871429744064899861381174),(1109,100949475365906288218857546),(1110,14832836817),(1111,113813011112078),(1113,3383655),(1114,2941249),(1115,2629919),(1116,1445673074652561430),(1118,1364647868610920486),(1119,9150621011627119288416),(1120,9150621011629736509529),(1121,69518842983037269615321177),(1122,3088695),(1123,1139531116342124698),(1124,1085491218744877209),(1125,783720354011013254),(1126,1058448728246075526),(1127,279805884528870633537433624608),(1128,2941215),(1129,1292568830941724704),(1130,3449209),(1132,299616552525263421529146122272),(1134,8670987648569691291822),(1135,1058473471284658290),(1136,119311441690777),(1137,3383599),(1138,8265069173412978876431),(1140,36574286196931022469922886),(1142,2892063),(1143,1589849285690908694),(1144,1058466873409683663),(1145,1085473625149415592),(1146,36573843430029008950460454),(1147,3481959),(1148,1117024664621293736),(1149,9150666051479267770566),(1151,8855365002462174257199),(1152,977397681265098894),(1153,1139544862318485724),(1155,86441110935733452277014553),(1156,11142297321521979711530),(1157,9298023790046486437952),(1158,1139531115805499549),(1160,11806425149669892284448),(1161,26296202859679909463449626),(1163,1786042),(1164,1139543211641364653),(1166,41210936217151951820151936521968410656),(1167,123158188507169),(1168,842271545871089778),(1169,11437526296992653131814),(1170,103367622153040725921095702),(1171,118211527385238),(1172,8892366588004559020166),(1173,14508844018487257410519054),(1174,10551974489564368805902),(1175,9335174030110500823154),(1177,8154325639884241059904),(1178,1139543212648366288),(1179,7490080713748104462364),(1182,1040449725315334286),(1183,1013430877135569050),(1185,1139547609016713330),(1186,1139543212648317130),(1187,19647258394216945615552526),(1188,851266649557827642),(1189,106115288629401),(1191,3514721),(1192,2892097),(1193,24181431311148993462222862),(1194,139101174472872),(1195,3449143),(1196,1292586425543950368),(1197,120407060603014),(1198,12618117929805699014681),(1199,16913219770),(1200,76473745650166570851860680),(1201,1013431426891784399),(1202,1139534415280070816),(1203,1040449725382910154),(1204,1139534414675706009),(1205,139103322218696),(1206,1139531116141191322),(1207,986407080079966322),(1208,950359589014364275),(1209,34154552733070276633559054),(1211,120407194820742),(1212,3383607),(1213,36574286156372784414244886),(1214,1445722008624758840),(1215,2629943),(1217,2810167),(1218,195611453197918226425913270294),(1219,76472860111866094232944800),(1220,2810143),(1221,26599578080260235488083990),(1222,3088727),(1223,2547999),(1224,76473745632143375913828466),(1225,1292563332980850710),(1227,139103053766856),(1228,9150593984536427307062),(1230,3514655),(1231,9150593972441799458873),(1232,1139547609419415666),(1233,1589895470011703334),(1234,29319845722916825407553568),(1235,8670938105125499658439),(1236,98416693690502),(1238,1139547610090455154),(1239,1062978720179241074),(1240,19647258394225192422604814),(1241,76473561187229983072297136),(1242,10588822942266880737311),(1243,279805884750272098667825020966),(1244,1139547610493419634),(1245,23879015370789649801011222),(1246,37222278560237887510804367992631214216),(1247,86871619674145),(1248,255042247670909137507758366745),(1249,9335133493865563725938),(1251,55616786528941771532173446),(1252,9298212941231439749181),(1253,13208413754460270542886),(1254,19647110820264355939139598),(1256,14508844000472858901004302),(1257,1058466323519627468),(1258,9150670557827942449320),(1259,8486340030308973068315),(1260,132505715417264),(1261,3481969),(1262,8486515704233438339277),(1267,1040445877024571527),(1270,8080646800016091431062),(1271,1116998273120780461),(1272,8634062630277010899082),(1273,864792845160399020),(1274,8486484158686758821927),(1275,968387732895285383),(1276,968361341193633926),(1278,113812742193233),(1282,1918659564040838266886),(1284,8855364983772758269967),(1285,8043748803866770071667),(1286,9150639008432972570679),(1287,19647258394225192691040270),(1288,114363102060679),(1289,4464580488031405129753),(1290,1116976274834137143),(1291,66196326350660617758793871),(1292,132505379938511),(1293,9298194960922890854439),(1294,13872496542762075086873),(1295,13208332681418425950255),(1296,9335169523761758765171),(1297,129207784136843),(1298,1058466322848465038),(1300,13872496541113814548536),(1301,1139543212648317098),(1302,7084369466306188484638),(1303,1139544861915750605),(1304,1121523315976560841),(1305,1139531116342493384),(1306,986406529451647123),(1307,1445686270402904086),(1308,19647258430258388293386262),(1309,7933045819780329840787),(1310,990912328974688403),(1311,139104060407989),(1314,1085481323139809415),(1318,1013430327178813600),(1319,1085491220020134095),(1320,1058466323049865370),(1321,2398324453952576544793),(1322,131945757810735),(1323,131953072807985),(1324,1013430876330533017),(1325,9298276030114096889970),(1326,1292580927314640918),(1327,8302003222002040750194),(1328,8486470663288824971407),(1329,8486470663288824971398),(1330,131956026589296),(1331,1013428127551529110),(1332,986406529451376754),(1333,3449191),(1334,1040449725315760270),(1335,7969961830324536705174),(1336,1013431426891849943),(1338,279800745413397015364444094489),(1340,968388282987135177),(1341,9150670557827942711496),(1342,139102785249468),(1343,123709622509772),(1344,7084401006900703273116),(1345,968389382498336903),(1346,136904298930380),(1349,123709890977992),(1351,31435871654542306642878486),(1352,103366957998188231465033759),(1353,9187577558973267247304),(1354,299608391316660265001536274438),(1355,9335151511563212128460),(1358,1042382087290659613793833115686),(1359,123709555318944),(1360,123709823721632),(1361,76473708761182572614697112),(1362,8486186851289478258712),(1364,101716906573991),(1365,986407080079573106),(1366,1139539913039519898),(1367,124259646742642),(1368,1017933926604423282),(1369,91819019985034),(1370,1058466322915647686),(1371,1139539913509404845),(1372,1139544861244612796),(1373,4178567593700861147179912358264863),(1374,136905573990569),(1375,118211594494102),(1376,36572404367797585294180384),(1377,85765866643483),(1379,9187564045424532250829),(1380,9335174016363585175666),(1381,120410617782426),(1382,10551929459065653248025),(1383,9298086856938037305359),(1384,124807925784691),(1385,127007620407462),(1386,1098993768202395762),(1387,16926990841650492131688462),(1388,1139531664151781490),(1389,11806479192865420607517),(1390,36574286084320138514333728),(1391,72543851193611650849718387),(1392,8855450584058294812829),(1393,9298244509318241820880),(1395,75264524642103368145567896),(1397,29319698144468883111936022),(1398,123709622419609),(1399,240186664709775253519741476889),(1400,138553901924454),(1401,64987548258139110620332170),(1402,1040449725517127830),(1403,114363102093451),(1404,1139539913509396685),(1405,1139539913509298381),(1406,8194254430216298598464748829982734),(1407,15704998003),(1408,29319698112917294823981078),(1409,13577312604388730871887),(1410,26599578080272879938953242),(1413,1824026575072108616),(1414,8670987639222433071242),(1415,75264524660120517112094834),(1416,76171182131349938308202610),(1417,837765199746654355),(1419,1058472919582457970),(1420,1139543212648005808),(1421,114363102478471),(1422,968389382498762887),(1423,1085491219147604103),(1425,8486466158589753508040),(1427,1121520017039089872),(1428,10551929453568162258970),(1429,130307229155533),(1430,1058472916428152946),(1431,37481017459623294560436276),(1432,542278793642921171429886263318),(1433,1121523315976634537),(1434,968391028141899890),(1438,71032952232058840738758770),(1439,8560329705974331482318),(1440,1040455772629491847),(1441,129207784546474),(1442,1121530463808970968),(1443,1139547610761887858),(1444,8671005660219488985293),(1445,1058469622188753101),(1446,1058466873409683661),(1447,9298276030116244635762),(1449,75264118786712700272099528),(1450,981886983817388059),(1451,986403780672577675),(1452,11437373169657520209951),(1453,131955691233486),(1454,1139540462795399282),(1455,8707921672962785788108),(1456,1139540463198052466),(1457,8670983144970466771151),(1460,98416425255046),(1462,1121528814205984976),(1464,96718234826095207838384153),(1465,76473708761179823500034248),(1466,124259109585010),(1467,1139547609620979900),(1468,24181431311140196295327758),(1469,70730683825120790760251596),(1470,8634058125577939419334),(1471,9003029041347177382002),(1472,4206335084793312657414),(1473,1445722007819452472),(1474,299615645461891771489036132384),(1475,596758433233301074223644999712),(1476,626470506182420868841535439022),(1477,12618036865563303231567),(1478,8080637785666051260531),(1479,1085495067505336481),(1480,120960977158227),(1481,9187491979034468393074),(1482,8671010164368401842290),(1483,9150512907648506642489),(1484,1292568831210225696),(1485,1139531116543705242),(1486,1139544860908806301),(1487,9298240006267967611082),(1488,76171182131347190535807180),(1490,132506251927705),(1491,76473450479738995382894798),(1493,36572404390318332344270870),(1494,8855473096552094556231),(1495,8670956116774760177821),(1496,8486322015906839584791),(1497,1058466873409667279),(1499,138550948839478),(1500,9335174027361318961352),(1501,10552379826725038841878),(1502,34155991687204313848217632),(1503,1139527816330846322),(1504,1139543212648267957),(1505,118211594018951),(1506,75264524664630714949877934),(1507,9335169515515353694236),(1508,931039717331005828323848421448),(1509,139103053611165),(1510,9335169523761758806131),(1511,986406525491798130),(1515,9187537021627811831922),(1516,132506990485703),(1519,76171477279255118197964914),(1520,1062978720179503218),(1521,1139534964968824946),(1522,1139534962686836850),(1523,9335169526511208628397),(1525,1017933924591100018),(1526,76473745564587181741637746),(1529,1058472920589369458),(1530,1058466873409265803),(1531,1058466873409495179),(1532,134702188298408),(1533,127008761258150),(1534,1139540462862295195),(1535,1085495068377948360),(1536,71335294367430789385797746),(1537,1040450275608019079),(1538,9335137998014275797193),(1539,29319845686869884500394006),(1541,11437508310082001494038),(1542,8523382168583667310797),(1543,118207768879242),(1544,9335110967620351402099),(1545,8265127751551800688754),(1546,1085491220020125856),(1547,981902930294153331),(1549,968384434159108234),(1550,9298244509318174679241),(1552,1139544861244612669),(1553,23878683279857277890461727),(1554,139100906021032),(1555,37481017459623292949594152),(1557,121510733349021),(1558,1040450275608092807),(1559,1139544862318362829),(1560,75264524660127114651353202),(1561,1058466323184050376),(1562,1085496717980852429),(1563,136903762043084),(1564,8560329705974532849870),(1565,4766908538978287230469930816168050),(1566,76473708761182573151494313),(1567,9298194926832661831741),(1569,990912325082046578),(1570,1139540462862344349),(1571,1139547608681250930),(1572,1139539913106481325),(1573,1139547609687875765),(1574,71032730763038616022532234),(1575,837756402579759239),(1576,181970382438406),(1577,1139543211641249949),(1578,1139539913106366621),(1579,9335174030110903435433),(1580,12987070831177367224352),(1581,864788446912536744),(1582,710640149700285549333606301718),(1583,792357796324418850233786949664),(1584,9335174027361318928498),(1586,127006882013353),(1587,708176662587380121594640662619),(1588,1013424279059439769),(1589,9335174018015335997554),(1590,72846267147486191104483442),(1591,986403230916870298),(1592,1121511768487010418),(1594,76473745654662473360932978),(1595,76473745654661923538010226),(1596,121510330515570),(1597,195166803951656),(1598,116010490347654),(1599,1044962122311327951),(1600,8486479672687237652682),(1602,8302021239149329752179),(1603,1058462474557808840),(1604,626472924366146531271154008233),(1605,8302030246898474532978),(1606,1139534415279685789),(1607,1103511116020621519),(1608,986399382491603098),(1610,120406858768467),(1611,76473413581743949264609484),(1612,1058470171206344843),(1613,1040445877025063113),(1614,8080642289267893158022),(1616,1842034374364004401),(1617,10551929453568162258958),(1619,1058472919313989746),(1620,1017933926738837618),(1621,981886983952621703),(1622,121510599155912),(1624,1058460275534192779),(1625,76473192207307015183794383),(1626,1121520566325100658),(1627,7600923336362504347663),(1628,986399381619105906),(1629,9298244509318241714379),(1631,1058460275534569670),(1632,41875732783973988844894913459260096719),(1634,1139543212648243404),(1635,1121528812326559913),(1636,1117015867454570701),(1637,5132063720829772909830683879964879),(1638,12322785372643577421855),(1639,1139534415481421978),(1640,9335070435223637811314),(1641,9335174016365196017848),(1642,1017931725567844466),(1643,1581086),(1644,4868332949770555592031013840355358),(1645,1085491219147604110),(1646,139103321989277),(1647,981904029939548275),(1648,1080992017700995276),(1649,1040449725315375251),(1650,1117015867454496920),(1651,9335169526510470668403),(1652,1121523315305160857),(1654,8597196169775274377330),(1658,9335137988668561154249),(1659,9335174015815440072885),(1661,9335174031760506552529),(1662,71335294367415393269940338),(1663,2398324455051618361358),(1665,1139540460714762354),(1666,15705006227),(1667,1139543211977146528),(1668,138554169819160),(1669,9335137992516986142927),(1670,74962256311735308865028210),(1671,9298212981920081043527),(1672,123158187483167),(1673,8855486620552029077654),(1674,14508844018487257410486286),(1675,968387732626915470),(1676,968387729405624455),(1677,1008911879848075288),(1678,9335174009766783688818),(1679,1842004685268148230),(1680,11806479223652350337056),(1681,1747432393037717551),(1682,123709890822301),(1683,1819489987075645487),(1684,40047760311273757084720126559883165810),(1685,124259378307186),(1686,1058472920589443186),(1687,932356186829086859),(1688,981904030141407378),(1689,139102986346675),(1690,120960977551507),(1691,614086269680446730454357508248),(1692,34155733468823776722681870),(1693,2064570),(1694,71032915275520298536501362),(1695,1121520564580032626),(1696,138552290271310),(1697,279803768576604364068803043350),(1698,76473081472792229632860314),(1699,1139531116342476954),(1700,1085481323207401670),(1701,313091682872998208164800610350533086134406),(1702,1139543212647424061),(1703,972895730300936330),(1704,571996609764109550677863374870),(1707,58032903976033977410977824),(1708,1008921229322182856),(1709,986406529988247702),(1710,136349643120727),(1711,1017931727581429874),(1712,8338874179505261527154),(1714,1017933926738862194),(1715,9335038901779036323954),(1716,8523382168583599734931),(1717,1017937225139748978),(1718,8523413684433464967302),(1719,1053963273782313099),(1721,1040455773166624934),(1722,986403230916862106),(1723,986402131404865678),(1724,1040449725651321031),(1725,1058472920589344882),(1726,1058470171944542378),(1727,76473561110659443088392348),(1728,986407080079450226),(1730,8855446083207043825806),(1731,1044962121573064870),(1732,128107534688406),(1733,279794095989347741577211330592),(1734,127008760782983),(1735,1040450275608436886),(1736,1099002568590942322),(1737,1139531115805270173),(1740,8486511180284925698087),(1741,1139547610493157490),(1742,9298244509316563935374),(1743,986406527370879090),(1744,1013428677307007133),(1745,1040445877024710791),(1746,1040450824827379878),(1747,1049459124130234482),(1748,1049465171377447046),(1749,1035947225669755014),(1750,986406529921523826),(1751,86866720579599),(1752,113260301246479),(1753,8523413693231168536710),(1754,12617969311018801094687),(1755,7600896314770914394139),(1756,12987070831177165439005),(1758,26296202859679909463449614),(1759,986406526230118514),(1760,138553096323126),(1761,109412682375302),(1762,1139534963089514610),(1763,8486466149785069477952),(1764,1058473471284396146),(1766,995415378779332754),(1767,65289410570967669760229511),(1769,1139539913509134509),(1770,76472675504789026187223188),(1771,1085495068646342832),(1772,1139543212648366256),(1774,65289853522512868277403784),(1775,76473708689116178658041971),(1776,1139547609687883890),(1778,9335174029561348718773),(1779,76170628638939238846660722),(1780,65289927304997658451706002),(1781,458071970269077539887304269856),(1782,1058466873409249419),(1783,12987016787981905813536),(1785,8338910223695174844530),(1786,1085494518957547689),(1789,1121528814205984944),(1790,9335174030111171772494),(1791,1139547610761617589),(1792,129206643695786),(1793,1085491220020134100),(1794,1139544862318485692),(1796,9335174026812368273522),(1797,9187460452737296728210),(1798,1117024664621359272),(1799,9298167939323516395550),(1800,990912327095312498),(1801,65894353330339971014918343),(1802,7416487435122425118868),(1803,255041945181199821217651351566),(1806,1121524415823773900),(1807,76473598062703732787036274),(1809,1058466322915647630),(1810,64987437582176616776450182),(1811,9150548933144977547322),(1812,9150404799260976144438),(1813,1117015863091470423),(1814,75264635318065312367788238),(1815,1914087023150120998),(1816,557138306461838825513752363142),(1819,623997044324487282064853745838),(1820,1121514518809747640),(1821,1139539913106628796),(1822,8855364996965891448886),(1823,1013430323420307610),(1824,1013428127551463581),(1825,1013428127618662560),(1827,7600878300365559554063),(1829,1008925627905581208),(1830,1581110),(1831,12987016787981637378080),(1832,1058466322848104590),(1833,108202698242195238399959087),(1835,9298194954321929101383),(1836,9150666051479267508390),(1837,9298276032309361516649),(1838,1099007517198532722),(1839,1058466873409658961),(1840,8707921672960638042284),(1841,9150296691430516383774),(1842,581901340000777810079152406642),(1843,8671005660219421343883),(1844,8634098664021563957402),(1845,76473745582604879591497916),(1846,6715326496793754263686),(1848,1139540463198101692),(1849,1013431426757615773),(1850,5132066192176010650078611258933362),(1851,13872496542763753201720),(1853,990912328974811250),(1854,1841989291971141638),(1855,990912328102273181),(1856,1058466323049701515),(1857,995413729243398294),(1858,136903225057464),(1859,13208413754460270772262),(1860,8486430102296889712670),(1861,69823546729544850863652978),(1863,8486430115490425069607),(1864,38219483530618670629929661365341126678),(1865,9039895508444775866482),(1866,255045269985458178479815516191),(1867,126447528566823),(1868,126456051392551),(1869,9150620988537844391975),(1870,75264524642109965081100456),(1871,11437274089914821189654),(1872,9335137993614417010803),(1873,9187464955233519591538),(1874,1139531116543623282),(1876,279803768724178316658479456278),(1877,12322780866295170981919),(1878,100949106358957323512569887),(1879,11437373169657520111647),(1880,6125438744705404038538038238920710),(1881,8302021239695461113970),(1882,11806425149670160719904),(1883,9335106467318923386994),(1885,1121515066619011186),(1886,23878056036510077672480790),(1887,1013431426757140633),(1888,136901614207129),(1889,279794095952431733781381193750),(1890,65289927304997659861041304),(1891,9150688561780017922200),(1893,1040455772965273639),(1894,76473708761182573487063239),(1895,1058466322915647503),(1896,9150593986729276547159),(1897,13208337187768711438383),(1899,1058466322915647623),(1900,1751932692720738310),(1901,8892389113150192607367),(1902,1121530463808970936),(1903,1121530462734844057),(1904,72846304049984285953097870),(1905,1139539912234213546),(1906,1085496716705767594),(1907,1062978719374221482),(1908,1085496717511073962),(1909,2398324453952106733582),(1910,16624574865262352122691598),(1911,1013430325634900122),(1912,8301904116411758010391),(1913,8265136759850902552728),(1914,139101979762803),(1915,130870389293264374365159455),(1916,9335137998015349260457),(1917,9335174030110097776754),(1918,15237276345301798739990),(1920,123709756268701),(1921,1013430876934668495),(1922,8302030246898272804978),(1923,9335137998014611030184),(1924,9187518998980616093849),(1925,26297162157915291007500302),(1926,1139531666568159420),(1928,8560329705972519321768),(1930,1121520016233693344),(1931,8670960626971792859293),(1932,1139543212648267964),(1933,9335151500564605853842),(1935,1085497268072161446),(1936,1823983689688825871),(1938,1139543212648169648),(1939,1085495068646301872),(1940,1121530462734917785),(1942,1400667868462891030),(1943,9335174027912148689113),(1945,1058470171944542347),(1946,129206173704365),(1948,1139543212715114672),(1950,8302021239699354034383),(1954,1139547609688113333),(1955,16913350874),(1956,9150404801458388541468),(1957,9298086840439994327101),(1958,108202661326189092844003375),(1962,131956429406289),(1963,138554170409056),(1964,102816485367922),(1965,138554170064950),(1967,75264635291046463315312792),(1968,100065759207481),(1971,10551893420373096783894),(1973,1139547609419391129),(1974,8855256872091256086551),(1975,8707921672962383143112),(1977,136343804387383),(1978,9335169524304802873450),(1979,1013430876934611147),(1983,136351656190009),(1985,8670987648567207936134),(1986,279807093454708262015361998880),(1987,792357796324581029851909455904),(1992,11843201539279130247199),(1993,240186664156269352916145717279),(1994,138554572750960),(1995,121510397894811),(1996,9187564034979037544632),(1997,37481017365051000920539164),(1998,113252852031503),(2000,113261375897615),(2001,40805194249438530522906642),(2002,1917146),(2003,1612413468081176614),(2007,138554573144176),(2008,113643491624268673533354039),(2009,138554573013104),(2010,9150512902143969075257),(2011,1121530463137374361),(2012,7084369463005371957271),(2013,8523413675636834746439),(2014,1040430481513177223),(2015,9335110971468507898056),(2018,117651435413527),(2020,7600761173241753772063),(2021,1917114),(2022,128656686399566),(2023,931005871798895159290219675704),(2024,136355146842232),(2026,123155906789409),(2027,136355147104376),(2029,128658297274470),(2030,128658297012326),(2031,128655344189494),(2032,138554169868318),(2033,7600896314764337471503),(2034,995409880751382726),(2035,626472924513693461712236642456),(2037,1072087206259336866963938205728),(2038,119859250921496),(2039,119859251167286),(2043,9150422813660022513722),(2045,9298275991627162722397),(2048,76473450479738993033724076),(2049,1396198901371297842),(2051,8302021240799134081227),(2053,1058470170803527819),(2054,119860593377358),(2055,8523373161384681005198),(2059,1916987),(2060,7121285486749087408281),(2064,76473450479738993235148974),(2065,2064499),(2066,9298194954326089850951),(2067,2064618),(2068,1058466322848006215),(2069,1785971),(2071,1523827),(2073,102264782872600),(2075,126458468450406),(2076,1085491220087267537),(2079,1139534415481405600),(2080,8486466127797655748697),(2081,1499182),(2082,1581102),(2086,69823546729544850796544150),(2087,86871888822305),(2088,131953878524016),(2089,136351925076083),(2090,9150593984536695742522),(2092,128657894359136),(2096,1523837),(2099,1139534415279677597),(2100,1040445326731919498),(2101,1058466873409659027),(2102,76171182131347190535807123),(2103,138551351525440),(2106,8486466157489234174016),(2110,1085484072322023622),(2112,1531950),(2115,75264635367604908268863694),(2117,7600743172038122463310),(2118,85772108046369),(2120,76472860120859546169360536),(2121,8744815161659289624774),(2122,75264524642109967430238414),(2123,1013430876934234265),(2124,1013428676837245085),(2127,1302574),(2130,8671010166567827783815),(2131,534854175943384603354314457224),(2132,1058470171273437386),(2133,9335137998014544224463),(2134,118761685377159),(2135,160950038534037874867708354574),(2137,279803768724178321057532600345),(2138,34155069282443334821085215),(2141,16926990787607296603275286),(2142,65289927079803932852248712),(2143,1139543212648112304),(2144,626468692350956082178488336537),(2145,8855364983771751915550),(2146,123158188458017),(2147,11806425149670160793647),(2150,1139543212648169641),(2152,1058466322848489614),(2153,12322843926036474355726),(2154,106690101873919229694304270),(2155,96723215973969593341706272),(2156,34155733486838174628306975),(2157,1786015),(2159,8855256894083166642233),(2160,1040450275608043655),(2161,7674777888649368551563),(2162,1040455773166362759),(2163,1139534414742790297),(2165,15827815375333176762400),(2166,83566574952471),(2167,100065758928919),(2168,626468692313877894762253312090),(2169,8855473083357954695207),(2170,72544035498842526474166311),(2172,26297162157928485549760526),(2175,8486213898727913283599),(2176,138553901662310),(2177,12618009843414642122777),(2178,113813212414094),(2179,1139543211977072800),(2182,63774084003459423694700566),(2184,1040455772226838663),(2185,12987052816778924843040),(2186,12987052816778589241376),(2187,130869134851607621483626527),(2188,1139531116678127770),(2189,2064491),(2193,9335174025712856965339),(2196,289711822990003856170797113388),(2200,105563720744993),(2202,138555110015096),(2203,1121524965713928361),(2207,36574286124867380379582496),(2210,277330306866150151540777033775)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16f41628f111ac1 0xb40cd84b11cb2 0x2c5c4d781b70be6 0xe340a58b4317e6) (w 0x6c42b9814d16ea 0x107c6b541b1836a 0x2c5c0d8800b07de 0x15cc0a6814b1686)) (q (w 0x107c57083528363 0x15942b48379061e 0x179431f86a11a66 0x2dd455781b11456) (w 0x2c5c5a18bf3029a 0x5360a58573135e 0x6c62b283c1089d 0x2abc34a812d16fd))) (q (q (w 0x2440d541b18362 0x18fc72e8463001a 0xeb41cf839112d6 0x5342e385730362) (w 0x52c2f18bf30bba 0x6ae09886608123 0x15940d8c4a51c25 0x6ac5af8c010716)) (q (w 0x15cc0a5809116c2 0x6de1cf8c86836b 0x439c1ff8d570f75 0x12e40b9835306c6) (w 0xc8c1888379062a 0x28fc2b5862f0c62 0x1a8c5a38565156e 0x2d7c60081b5145e)))) (q (q (q (w 0x2f8402a81ab036e 0x52c2b9809116c2 0x197c59e4091829a 0x6c43138bdf164e) (w 0x1594048814b0ae6 0x6d6234800c8363 0x2d7c600838b0361 0x52c2b981ab036e)) (q (w 0x107c2b241ab97c2 0xe3c6958aaf16be 0x52c2b98be10356 0x6de2b98d6a8357) (w 0x6dc694831b1abd 0x2dd45578b11149e 0x15cc1c6838f1a56 0x5340d585c70122))) (q (q (w 0x103c20681b0836f 0x6c60db81ab0722 0x1c8c6f9835d1625 0x2dfc0e9822f17f2) (w 0xf141d18b111bae 0x52c2b9838b17f6 0x6ac10b85c70122 0x1e920e9c1b7029a)) (q (w 0x8de3d0822fa1f2 0xd742b5816702e6 0x103c1c98239189a 0x1eb41c8840d1932) (w 0x80403085730752 0x171c0a581d30362 0x59e0db814d0356 0x8ee0ce85ad0ca1))))) (q (q (q (q (w 0x163411d874d1cb1 0x2484317423b96fe 0x8e40b38c4d08ae 0xea41008c990476) (w 0x6c461a840d075a 0x85c0db81d30722 0x53404881ab0b8e 0x56a048c5730296)) (q (w 0x23b462c410f821e 0x53609683808297 0x59e246854d0d49 0x213a0d5cb9902b1) (w 0x56a0d8c7c9159a 0x265c35141b791a6 0xdcc0d183231e3e 0x302c32c41d38456))) (q (q (w 0x159a10bc8d512ae 0x42a476b42398a6e 0x356a11dcba107ce 0x185c37f427388ce) (w 0x2c40be87870ab6 0xd84817427b85b2 0x147469a812a853b 0xb062878e828577)) (q (w 0x2afc1898f0d0721 0x201a163c4b11ab6 0x1b466c88031cc6 0x17542e1858b123a) (w 0x12944728879179a 0x12e414888e1186e 0xf9c65b83e12046 0x12d217ec6792056)))) (q (q (q (w 0x362449a82fd1836 0x28f41638af3124e 0xd541af82c10f46 0xf84817829d2046) (w 0xb0633c902b07ce 0x36c2163d0ff1d1d 0xd7c3d1829d13ee 0x34030902f0582)) (q (w 0x40ac81782c1146a 0xb061af8fa0853b 0x19e48158c9d07ce 0x9ea17ec29d13f2) (w 0x40cc290872109a2 0x146c667881f0fee 0x24c06a80d3018e 0x4f4829800d08ce))) (q (q (w 0xbf4811867d2056 0x178c77340d5853a 0xb0213dc6792056 0x3540158a2501ae) (w 0x1848158679053a 0x17e2015c67d0f4e 0x16545048f85172e 0x6ec2bb83a30b22)) (q (w 0x23940ce8cf72016 0x1e8c1408297196e 0xd7c1ae83210266 0x17542ee869b06c2) (w 0x39442908535132e 0x243413d85cf06aa 0x40bc0fe812917ee 0xac003800b07da)))))) (q (q (q (q (q (w 0x408c33c902b00c2 0x35628986a28057 0x13fa0ddc3e714d1 0xa1214bc4b10916) (w 0x328c15b8eaf0076 0xa1636887071652 0xa7673a91371b35 0x3c2a160c57314b5)) (q (w 0x142c20e85090a1a 0xb8421942fd80da 0x2447a342e188ca 0x37240b58628862b) (w 0x99c0d180010ae6 0x255c46a82b3056a 0x14c519889a82d7 0x2641d7800d0252))) (q (q (w 0x11946df8abf096e 0x2fca029cfa50002 0xcee2b98aab15f2 0xde61c88bf31b1d) (w 0x6d62588c030369 0x6bc0f1866301e9 0x1ddc73081a102e6 0xe4c3038a6503ea)) (q (w 0x40347f78277011e 0x18bc25b8e5d0cae 0xe2c23486b519aa 0x6d467284b907ae) (w 0xf744c88b4300aa 0xcec04885e317c2 0x14c2b98be306f2 0x16a43588f06811f)))) (q (q (q (w 0x341d788df1a1a 0xf742028991011e 0x178c5a18be100aa 0x2f8c19d83790716) (w 0x33f202ac0530ae6 0x183202bc5df00ae 0x177c330805718b6 0x15e2b98b431a1a)) (q (w 0x119402b865f005d 0x329c25b81b90366 0x34b45f9900f11be 0xebc6c690e5172a) (w 0x15e2b980071806 0xde4047c45f0961 0x26a465441af97e6 0x23320dacd9f1b7e))) (q (q (w 0x6d402a895f0d6a 0x15cc02b81af1686 0x1ac03286a680ab 0x6d65d38bc0835f) (w 0x39720f1c7331441 0x157a0fac6430c82 0x6d42f642778986 0x119c8158468836b)) (q (w 0xcee06384e50962 0xde6159898f02b1 0x148429a91131105 0xe161d78ca686f7) (w 0xe121d8c4df123d 0x44a2014c0570052 0x102c71140578482 0xca42ba89d311e2))))) (q (q (q (q (w 0x2640498ca91556 0x8fc50740938136 0xf46462865a870b 0x10bc098855d1105) (w 0x39440c28ab487ab 0xf7625d85a2830b 0x328a1efc0d300a9 0xf4a1f1c347116e)) (q (w 0xf4e0c78da11d7e 0xfbe72185470ad5 0x3a1431d8131089d 0xbcc794856d153e) (w 0x12c21fac19309e2 0xe4c7d34413818e 0x11e00580468837 0x1082077c0ef1b99))) (q (q (w 0x5f4577441d8d2e 0x107e0a8877c82fb 0x108603c8cdf15e9 0x5ee48f817b2261) (w 0x1a8a223ca671515 0x11741008a3f1a96 0xd7c4578a33132e 0x2cc0288359023a)) (q (w 0x1c400383e914da 0x15dc7998afe889b 0x1c41f48a6d06be 0x17cc302823c88a3) (w 0x9fc0ce819f0382 0x15d42aa85cf18f2 0x39ec04a8a8b0816 0x14408e844d08a2)))) (q (q (q (w 0x10a4457800b000e 0x1c41f48a6d06be 0x1c41f48d770166 0x1f2c715898a8383) (w 0x2a2c131435f937a 0x1c405988af0016 0x4f2226c12907d2 0x297459444518252)) (q (w 0xdc1af44638182 0x1e841a9819b13de 0x22bc1008a3f0d46 0x325a1afc7ad01c6) (w 0x20021afc35f071e 0x1c6471582611316 0x10ec14f819d138e 0x65c24384890d42))) (q (q (w 0x265c22b835f1432 0x34bc1c988af1466 0xfa40388429085e 0x2c07181290202) (w 0x48c1ac9131000e 0x1eb4228844d023a 0x2022130c0b30382 0x226a14fc6f70b3a)) (q (w 0x10ea130c12904c2 0x3cd42f9899704ca 0x80411e8c8f0c0a 0x173c58b8ad1081a) (w 0x22bc1ac82611e66 0x1c435484291a5e 0x4a408e805107d2 0x1c46bb81c1000e))))))) (q (q (q (q (q (q (w 0x1bf43ee407187d2 0x3f520e0c7f91016 0x34ea11ec5350a82 0x147411e891f06aa) (w 0x9860b1806f07d2 0x4942a284891a6d 0x14dc24d8519028e 0x1bc02183e90a9e)) (q (w 0x10e130817302c6 0x29644b1853318d1 0x10c8988147a09e 0x10e0b1806f04c2) (w 0x14cc8988c69209d 0x15aa132c53712c6 0x98413285191e7a 0x1bc1f481730086))) (q (q (w 0x2ad4813404382c6 0x98636e853512c6 0xe4c22b82370f59 0x184037804304c2) (w 0xfa428f80b302c6 0x1b74545896314f2 0x3ccc33c423787d2 0x29a428e80170aee)) (q (w 0x584400426187d2 0x429c38c8e2b1662 0x36a46d583c71372 0x8dc02180611a8a) (w 0x2cc00380e30f5a 0x2c5c6816300de 0x147c242845704c2 0xfa428e8541132e)))) (q (q (q (w 0x30474c89d081c7 0x9963d2883100c2 0x38c83e81ef0f42 0x1e8c2a08355032e) (w 0x10c0b1806f00e2 0x2e3405987ad046e 0x147424282610016 0x38e7e583e90a3e)) (q (w 0x3d6a132c35504c9 0x99483e839321f2 0x1eb4021816300c2 0x1474242845704c2) (w 0xfa428f80e31f96 0x38e03887a30166 0x38c0f78393045d 0x10c0b1806100e2))) (q (q (w 0x2c5c680b30f5a 0x147c28e845704c2 0x58c03787a107d2 0x328c217895880e3) (w 0x1eb43d280e3830a 0x147429080710f42 0x10c130851f08ae 0x2cc0b1806100de)) (q (w 0x10e11b87b107d2 0x3f543d081690f61 0x80473d846516c6 0x173c7118e670aee) (w 0x14408083e91e66 0x10c091804b023a 0x1aa433c809480df 0x12c05983e9000e))))) (q (q (q (q (w 0x1bc2ba80430252 0x1c613782b680df 0x10c091811d1fa9 0x48c08e9131028e) (w 0x48c3d0411d8086 0x130482c41238086 0x4f47e88eb7160a 0x40458b889b1fbe)) (q (w 0x1eb4214812900a2 0x10b41c980b314da 0x10c02583e900de 0x4a457f8123023a) (w 0x301c13841478086 0x28cc4788b630a42 0x404060846308ae 0x10b41c988af0252))) (q (q (w 0x48c08e8429085e 0x173c1008a6d0f5a 0x12c1f4814700a2 0x2cc3d2806f0086) (w 0x10c835800c8087 0x1be2ea85fc8097 0x25208ec4650a35 0x87c0ff41238d6a)) (q (w 0x2b720a3c43f0bbe 0x352459141638c62 0x7be29a8bc0830b 0x253c24f8c950ab5) (w 0x7fe38687130e6a 0x87e4dc863d1a25 0x8be42e82d90f91 0x1fda11bc5731ac1)))) (q (q (q (w 0x225a0bfc82502fe 0x33944e94261886e 0xef43a0426580f2 0xdcc1ba8e4f0516) (w 0x2c0a137c70d0e8a 0x93412585a10802 0xfa6693904286bf 0x1c8a200c0a70721)) (q (w 0x305c721442d8ae6 0x3c1469285490a6e 0x204c8278e4102e6 0x39ec3d7443f86b6) (w 0x33743de90230cea 0x15a42b58a7f0806 0xd6c8278813087e 0x11c006443f82e6))) (q (q (w 0x2b7c02484b2808f 0x3c141e083cd217a 0x15b47208ba51a4a 0x12626f85690a6e) (w 0xae413f819d1c61 0x124c63c835706aa 0x297c09880c7019e 0x137c2b685691916)) (q (w 0xae409990228573 0x10fc26f85690092 0x3774258404982e6 0x15cc1e1444da14e) (w 0x13947b543c38bc6 0x24f4039807888a3 0x11e063804680e7 0xd5469d805f1ba9)))))) (q (q (q (q (q (w 0x2940cf819d04be 0x1247ea83450706 0xd640b9843f05d2 0x252c01881a0814b) (w 0x11c21f4031819e 0x3f52023c0491faa 0xd54655419f8df2 0x3d40ee838284bf)) (q (w 0x370c51d42e985de 0xba40d0805d0fce 0x97c023800d0136 0x5cc0a4814f008a) (w 0x2940248fd5087e 0x1160248fd50316 0x324204dc95b1fa9 0xd404d84950812))) (q (q (w 0x11c0cf89c701ea 0x10fc0b983490062 0x11405280491faa 0x844f68390806b) (w 0x17447080f70066 0x53c04d80cf0062 0x5cc02280350292 0x2940248fd5087e)) (q (w 0x138c0678dce8043 0xce1e384b48063 0x138c018804701ee 0x3f5421f81731856) (w 0xca018c0210092 0x40644af403389c6 0xdc5e582ef03ba 0x1247ea843f0066)))) (q (q (q (w 0xce02380310042 0xd66c28af700ed 0x138c65688ad06b2 0x3dc4708411028a) (w 0x3d40cf8fd50042 0x10fc02480470066 0xc430880f302e6 0x3dc470840f115a)) (q (w 0x5cc02380330042 0x18347064037887e 0x3d417982ef006e 0x3dc470840f115a) (w 0x10fc02381730066 0xd407940378042 0x51401b88f306b2 0x23844568cad0822))) (q (q (w 0x3dc177819f09c6 0x5cc023803301ea 0x2940248fd5087e 0x12d2019c0310042) (w 0x33c1d5877f11c2 0x84018803301e6 0xd548304021887e 0x10fc06780468063)) (q (w 0x38ec4708aaa8067 0x9fc0198001122e 0xd543d3867d0146 0xd341ab80a50042) (w 0x12401887bd1faa 0x249c7124021887e 0x8f45e5812d074a 0xd643d3867d0042))))) (q (q (q (q (w 0xcc01887bd06aa 0x8621f80491faa 0x82018c46915a9 0x40bc6df402186b6) (w 0x35c0b68361122e 0x12d466f84b68067 0xbb408a8916806b 0x35c019836102e2)) (q (w 0xaf201bc02102e6 0xe9426f9097185a 0x35c0198d19006e 0xde02a80528067) (w 0x4312022cc47186d 0xd481186790522 0x8461683af006e 0xd601980d70012))) (q (q (w 0x40ac06882910ad1 0x8486281732046 0x436a023c0330cf2 0x249c22784031cf6) (w 0x35c52f8c8b182a 0x8401990c5008e 0x1dfc096404982e6 0x43140238e430ad6)) (q (w 0x5cc02480210066 0x13542ba8b4e80a7 0x119453882e109ba 0x1241f780531556) (w 0xcc01a8047218a 0xce010817301ae 0x247a01ac021123d 0xcc01081730ada)))) (q (q (q (w 0x126010849a808f 0x5fc41640538066 0xcc01083b080bb 0xcc010849b008e) (w 0x44c426f9098808f 0x840b9849b123e 0x26e02383cd0066 0x14dc69280ef095d)) (q (w 0x2405381310ad2 0x137c06780f7008e 0x113404d817300a6 0x5cc02980cf09be) (w 0x195a023c09b0012 0x11c48f40538586 0x1ef2019c0210066 0x216c2338119026e))) (q (q (w 0xcc00640478042 0x29601091308137 0x29e069812104e5 0x26a068c03312ed) (w 0x35d42b6409b814e 0x137c0b8804f096a 0x5cc04d908d0196 0x34471f80210f52)) (q (w 0x2afc1c8404f82e6 0x4b460b8d248137 0x29e53f8da10ad2 0x299a068c0210f51) (w 0x31c1944097812e 0x1240278916818f 0x36fa024c021218a 0x32c48b803312ee)))))))) (q (q (q (q (q (q (q (w 0x10ca027d02f0092 0x32344af889b0a6e 0x13c01081732262 0x32024c04909be) (w 0x1a04023880505ce 0x12402e80530cee 0x84027902f2262 0xa0419040218066)) (q (w 0x29427080a68067 0x26fc26f856d153e 0x34401a802102e6 0x2d1a010c02106c2) (w 0x33c54140358bc6 0x1262909112808f 0x3a2a027c0ad006d 0x14e61b8523071a))) (q (q (w 0x27c1df83fb165d 0x36e450e865d0142 0x39c074855f0ab6 0x25e435f894f0f0a) (w 0x19e413382b30e0a 0x17626882d90002 0x27e2ec91231371 0x3d3415b82670c39)) (q (w 0x10bc5c340a1834e 0x29e1938372814b 0x44fa068c38715d5 0x15043f440d38d16) (w 0x39e0b5874681af 0x3a63838efd0565 0x6d2077c78d0f0a 0x430c57540f38ae6)))) (q (q (q (w 0x3a43a240f59d12 0x350c3d140e98e9e 0x4564c4895c81ef 0x58208cc4611969) (w 0x12fc1fb412188ae 0xe646f784370976 0x85441b41459156 0x1d1c889414f901a)) (q (w 0x19041a78e0482db 0x5fe3dc837082e3 0x13cc27585e318c1 0x67e4da8ca28317) (w 0x5ea0eecd4110a1 0xc8c1c2417b82a2 0x8f607687a4842b 0x1eb212fc0ad1669))) (q (q (w 0x9ce05680c100aa 0x20ec42e80ed1021 0xaf616a89128503 0x3e82161cfe516f9) (w 0x1843c042e786c6 0xbbe03c87ac85d3 0xc9e03c83a90879 0xba2194c3d30935)) (q (w 0x1ce03c80730972 0x9be21b826f0bfd 0x5643878307068d 0x782174c5f702d6) (w 0x15cc6e48bfb0802 0x14ac2ae41e197e6 0x132c23e43458862 0xd1416d86b30693))))) (q (q (q (q (w 0x26cc2438d4685b7 0x339c58c90bf0722 0xd6e3b7826e869f 0x444c3448b0b0545) (w 0xa8e3a7878d099a 0x1a9c0d680410459 0x348c05f80b90dbe 0x34847b3815b048a)) (q (w 0x1c5435d86d1222e 0xd8c3d18fe30546 0x20dc2bd8151055a 0x5b2020c8390bea) (w 0x136c349869102d6 0x415441c8041101a 0x245c09782190f5a 0x1064168837205e))) (q (q (w 0x7241eb872f0379 0x3f8c05cc2490b96 0x44520b6c43702a2 0x136c3d6827301ce) (w 0x1e8c1b181fb101a 0x104419843702da 0x15cc48b8837105a 0x4845ef4041a05e)) (q (w 0x40476c8ab1017e 0x11fc88940bf8ae6 0x23543a2871d1792 0x1b2c36384350862) (w 0x1d9405f815b0f02 0xb741f48d230da6 0x914260806d0af6 0x167c14740e78482)))) (q (q (q (w 0x1c3c31983b711aa 0x1d8c3bd86ab0722 0x2fc558837115ba 0x15cc2bd8101060e) (w 0x44a41b840bf8cee 0x2354386865b0cba 0x1e0436586c7086a 0x90407380bf02b6)) (q (w 0x1b42608c23048a 0x15ec3dd83630f46 0x15cc38d85f50082 0x245c10c812f0f5a) (w 0x19dc45340bfa05e 0xd1c1838b2881cf 0x5ac090c70f0d96 0x39c5db816d85aa))) (q (q (w 0x4bc3d680bf0d26 0x10481789170432 0x227c21b80b8817f 0x295c61140b980da) (w 0x1040d6c3630f46 0x310c00641fb817e 0x359c3f891110a82 0xd6a147c101020e)) (q (w 0x28e2053c70d014e 0x1b4c1928269059a 0xd7c125824d0eca 0x1b1c25d89db014e) (w 0x2ca45808c070d9a 0x2e43d184fd051e 0x39c21b868715f2 0x16fc2bd8821113e)))))) (q (q (q (q (q (w 0x1f7a05cc3950ae6 0xc1c38a88c7068e 0x1d3c22b8101020e 0x10dc727832d1602) (w 0x1eb405c84c10f6e 0x9a648b8573012a 0x3e5416a80e91c9d 0x2e42608269176e)) (q (w 0x7ec04a87ad0d26 0x40bc2b98917017e 0x86413840b98082 0x2fe05c902f122e) (w 0x3a61b190b50f45 0x4843d641fb9106 0x267c04a827302d6 0x221c05f81fb102e))) (q (q (w 0x15cc48b80410172 0x8641754041a05e 0x288c6d340b9922e 0x32a41628b691b92) (w 0x2fe2b980550052 0x1e8c1838305083d 0x3d5488a412186c6 0x4842678713129e)) (q (w 0x2fc3d6885910ba 0x245c41388530172 0xba2090d02f0082 0x25413987ad0982) (w 0x21640908811172e 0x209c42e88530172 0x245c81785730082 0x2e62178ece8083)))) (q (q (q (w 0x48685589971765 0x342358b2d14a1 0x40bc2b988dd1682 0x1ea448b80410086) (w 0x10bc08080728083 0xea44b384e3111e 0x26c2039c3e700f2 0xcac6eb81a3047e)) (q (w 0x14c429b85a717f6 0xf5c5bc41fb9516 0x118421781010a2e 0x7ec70185651562) (w 0x1eac10c857300da 0x2fc14183630f46 0x7ee48b8041205e 0x2fcc2b28ce1167d))) (q (q (w 0x2fc2b9853515f2 0x2e7c17d8bde84d3 0x3982139c5730a62 0x2fec72c802d0336) (w 0x341f081b9194e 0x15cc5f580bf161a 0x9cc128802d86c6 0x2fc5f581fb04d2)) (q (w 0x40bc2b989170082 0x11845968236817f 0x2cfa0dcc5731562 0x2fcc1c885650796) (w 0x7ee2b9853515f2 0xd1c128c16b0e1d 0x39c0b687a48507 0x1a4c0dc81fb0f4e))))) (q (q (q (q (w 0x2fc2b980950f5a 0x2fe0208917205e 0x147415d8c8f027d 0xf9c29a89651e06) (w 0x258c64d413f8086 0x40bc686416d9516 0x12c22083ad088a 0x2fc1f3816d1766)) (q (w 0x1063d489170082 0x9a401640bf9a22 0x6e40fd8d3a805b 0x37b40bd802d0042) (w 0x10405f91310a6e 0xb6817891702a2 0x23c45d984610261 0x44c429b902f005a))) (q (q (w 0x10448b8151017e 0x1063d39017005b 0xe8c6d68235003d 0x5b605e815c817f) (w 0x7a11acdbf0f59 0x284200fc39f0886 0x338c580800d085e 0x2b403c84b90202)) (q (w 0x286403089e684d3 0x11ac2308161001a 0x3a2a147c04308ae 0xa8e298853314e2) (w 0xa8c162d0071cf5 0x27444d42e980f2 0x41c5e3851c864b 0x10c006432b8202)))) (q (q (q (w 0x4fa11dd06d0476 0x2f9c1a9413f93a6 0x9540f787711502 0x95661e875083df) (w 0xd4e35187830d41 0x1e9404a80ed0ae9 0x333c46387e886bf 0x35e29a80d68707)) (q (w 0x2baa06cc0d900f9 0x130421b843902aa 0x1a7430f8e60870b 0x3dd42a088c718a6) (w 0xe1e2fa8fd10fe2 0x7fa06cc0d91b7d 0x4041b98a0f02aa 0x2ab485f8d6683ff))) (q (q (w 0x150431183f0875f 0xebc3f6800113e2 0x3643d681ff047e 0x40403e800709a6) (w 0xc3418381070d02 0xebe1b187a30166 0x240c351861f2041 0x35c7e583b18bba)) (q (w 0xd8c1c383af0706 0x1ef408386810202 0x2174074889e81af 0xe641c243878166) (w 0x5444eb8db70fde 0x10dc0aa832c875f 0xb7c0d4432d9a72 0x23dc1b88ead0b06))))))) (q (q (q (q (q (q (w 0x1ce42b887150e56 0x2e2c3ab86e30e7a 0x22345d68d1f0d5e 0x6a6085810d065a) (w 0x7fa196cb8306e1 0xd8c0cc87a30496 0x1abc19682dd05be 0x6a442c88550b2e)) (q (w 0x231c28e845707ae 0x3c3d683af0a82 0x40403e80d909a6 0xab4085810d020e) (w 0x60c0c787c880fb 0xd8c2cb8e3f0f46 0x216442a87e510a6 0xe0c23287ad035a))) (q (q (w 0x1a04080838700fa 0x2cc1868307020e 0x228407482ea80fb 0x10405980d700fa) (w 0x1f63d38917205e 0x35e05680c10469 0x3d243ef80d99472 0x2edc16a80d881d3)) (q (w 0x2eac3d240d9914e 0x4743d687bb0d26 0x1f407480d90a82 0x1e9c083830b060e) (w 0x1f68178101122e 0x332a06cc32306a5 0xe42074c57517c6 0x51c1ce8cc5011e)))) (q (q (q (w 0x1972047c0e91a2e 0xc0c1bc40ef81de 0x301453d41838356 0x29145b9418f8bba) (w 0x666313800d0c7e 0x26a0d4c53505c1 0x11641f085c302ce 0x15d44cb8a330646)) (q (w 0x2aac55f8093068e 0x11943d280951b7e 0x35641d885168127 0x42fc79289970892) (w 0xdca0b3c5dd16ba 0x1ed20d5d0af060a 0x1c340d5823f02ce 0x1a04059815b0d8e))) (q (q (w 0x36c481783630f46 0x54405983630f46 0x6b603e89170f4e 0xd8c3d18a570355) (w 0xb9c0ad86c70e1a 0x6b43d381510166 0x1fc2059cd3b00fa 0x1c3411e413b8276)) (q (w 0x30449241ab8d8e 0x2747ee8fdf20b2 0x1c341af87ad0356 0x10436586c70e6e) (w 0x304c0c7409da05e 0x1eb423281a90357 0x105481780410d26 0x3f7c04a8fc4835b))))) (q (q (q (q (w 0x5640d681ff8aea 0x40bc02087bb013a 0x276059891700fa 0x6b68558ecd1569) (w 0xa0211acfd110ba 0x99c15e41ad835a 0x1eb40d680011fbe 0x104817823506be)) (q (w 0x265c090844a835b 0x8d62328abf031e 0x8d411ec6930f59 0x5640ff8235815a) (w 0x2740d6870d0d8e 0x245c03e902f0082 0x2984049409d8166 0x1484219409388ca))) (q (q (w 0x6b67278def0972 0x2aac55f90c10fb1 0x1b440ac80ad0162 0x227c44381ad0e9e) (w 0x20ca0ffc1a908ca 0x2b40c1882d035a 0x105438687450126 0x1e9416a81510352)) (q (w 0x170c5ae83908127 0x2b455f8a3307c2 0x7fc04986c702b2 0x24e23287a5012a) (w 0x20dc4108f7f0305 0x22320ffc07d0166 0x92e26089251c9e 0x20b440b899f0305)))) (q (q (q (w 0x207406c817e857b 0xa1c65040d99032 0x244c1ba88330d0a 0x36416a83470306) (w 0x7fc12582bd0a6a 0x1cdc4ed870d0e8a 0x1b2c36686c711aa 0x24c3d6869302b2)) (q (w 0x2cc280807d0082 0x16fc04e902f122e 0x14842a0813a8127 0x1d48148f0a81b3) (w 0x115c02581650f46 0x184814407591e2 0x115c03a84a30277 0x364443407591e2))) (q (q (w 0x1b2c39b80750a6a 0x7943d680c11652 0x20dc44f882110ba 0x2afc86087c881b3) (w 0x60c05680b11556 0x1e940f282d5104e 0x1a4c0c1416588ca 0x5fe4088827172e)) (q (w 0xd1c1ba82931941 0x136c41986851f9e 0x1c3436588d5101a 0x444c40b41ff8d8e) (w 0x207403a85210a6a 0x1b1c3a286cb0e6e 0xb540c1407582b2 0x1040ac81ff00ea)))))) (q (q (q (q (q (w 0x1d62df8501205e 0x444c88a85211cbd 0xa1e4ee813e83ff 0x1eb40bf869300e9) (w 0x1f404980d902ca 0x27481789170166 0xb5448987ac80eb 0x47ef809504ce)) (q (w 0x1e22049c5751fa2 0x156c23a874f0e2a 0xf8473d85210a7e 0x12e426f88e11112) (w 0x2c43d687db1556 0xb540c180ad0182 0x1d441c88a71046 0x1f448b80b30126))) (q (q (w 0x336a020d02f0082 0x1d62228d9d0ea6 0x380a020d0610081 0x269c215407d96c2) (w 0x11940d540938852 0x42ac5ec8184813b 0xf9c0f285dd0242 0x3664708a6e8167)) (q (w 0x4045984165966a 0x1043d4417f82b2 0x119455f8e648083 0x61668880408307) (w 0x5444b483291101 0x12e411c41ab82e6 0x28bc30f8af8857b 0x2d6c1c8898705bb)))) (q (q (q (w 0x34ec81f8aa1191a 0x44c429b81731f96 0x39c41b42dfa05e 0x6140bd82de81cf) (w 0x5ee0208151122e 0x6140bd81ab1a75 0xb745a540418082 0x10602087a882f7)) (q (w 0x616168824d06e9 0x1762034c06902d9 0x14720b6c035186e 0x84c58c41ab973e) (w 0x84e8108a2b2002 0x119431c8c6b210d 0xb761eb8eaa849b 0x119431c8c6b1c59))) (q (q (w 0x3584596851a85bf 0xc160488fa485cf 0xd5c04a85730649 0x9ca183c917205e) (w 0xb6423587db1192 0x39c44d816b17be 0xca629a85311516 0xaec1318051162d)) (q (w 0x10641eb851d1a6a 0xd5c0928565085e 0x2cb404c800080a3 0x10bc2b5819108b2) (w 0x145c08083d716f2 0x12e46da84570a36 0x1cdc395832900a2 0x1b47b386cb0d9a))))) (q (q (q (q (w 0x3041ac87a302a2 0x6e40fd40518f5a 0x4961758fcd0133 0x12e42b484e904e5) (w 0x11ac3e28db50326 0x5ac5a782d908ae 0x1cdc07385730372 0x1b2c34386770552)) (q (w 0x3040928f6700a2 0x1e8c1ab83070f5a 0x1e9448b902f06b2 0x14a028c13d06ae) (w 0x35e2029c4651726 0x2f8c6b68ab70786 0x257c014857306b2 0x49609683571f4a))) (q (q (w 0x3cc1ac80f710ed 0x214433b887d1f4a 0x98e34188711da2 0x3cc1ac80f71065) (w 0x20b44138fa512be 0x1eb4060826320aa 0x3934028813d024a 0x413425840f7a056)) (q (w 0x30401b87ac824b 0xaa68178263815a 0xc1e1168309056d 0x36cc1c880070441) (w 0x25418381a317f6 0x1a043da85730372 0x1e9c003c7a306ae 0x1b2c36689570dde)))) (q (q (q (w 0xd643d18f6700da 0x88615480f7205e 0x37b41278fbd0019 0x93e2a08c551886) (w 0x93c6db8f551601 0x1eb41c884c117f6 0x6e410c809515f2 0x214c1758fcd0ae6)) (q (w 0x40bc154822110ba 0x3dc028815106ae 0x1da028ce4d027a 0x1084505800b06b2) (w 0x3043d6893d02a2 0x285a005c051015a 0x5c15d8e010336 0x2ad44e985bd111e))) (q (q (w 0x361c6d2811b07ce 0x346c680250af2 0x24f400580431ad2 0x3043d680790752) (w 0x2e0288151015a 0x229439082910cf1 0x1cc672401780f2 0x5c2ab8679054a)) (q (w 0x4fa00bc05100f2 0x22943908679190a 0x46e476817e81ef 0x19e443583e703fe) (w 0x54407b413fa0a6 0x3de815801700a2 0x1eb407b8557027d 0x144005902b002e))))))))) (q (q (q (q (q (q (q (q (w 0x1e426b85628017 0x2e09e800a802f 0x393207bc1931499 0x18ec398400b8016) (w 0xbcc36783f4827f 0x1a040e687b482ff 0x1e9c00580510443 0x23bc807429186b2)) (q (w 0x474290848b0ab6 0x1e425c804304d2 0x9a62328af5015a 0x44672680c10221) (w 0x1cdc6c68fbb0941 0xd6408886cb18ba 0xd5c2608fa50ae6 0x3934060800b00a2))) (q (q (w 0x44418288708223 0xa44005868310f6 0x11b411b41118f5a 0x2efc0f080810012) (w 0x15cc57d83590426 0x25247d2895f031a 0x1c240a786751fda 0x1440a8836b0aae)) (q (w 0x20ac3d683570016 0x20b2040c2910222 0x2c0888081060a 0x35ec68640818522) (w 0xea403c8fa50282 0x2c02882910102 0x130408d400b827a 0x1ec2028c3e703fe)))) (q (q (q (w 0x446174808184d2 0x217208dc19309d1 0x37d42164141a116 0x1c6c1c8814f8b4e) (w 0x4920c6c5730372 0x33245f941e191c2 0x4ce2a081328523 0xaa62b58aa1089d)) (q (w 0x245c81783590441 0x1aec38380068443 0x2d3c22b8db50e7a 0x3040a88acf0b12) (w 0x843d683570f4a 0x4f43d1902f0016 0xc3438040078cee 0x1eb406081530616))) (q (q (w 0xc241fe41538042 0x3f220afceed02be 0x57c03688e5049e 0xe445fd81a302a6) (w 0x5440dc800715f2 0x843d687a50182 0x15cc3d182210016 0x245c1ab902f202e)) (q (w 0x15cc0a7400786b2 0x6e438d8390829f 0x1c3d342218ae6 0x1c1ab8324800f) (w 0xaa420185e6849f 0x11ac139856b127e 0x7ec2b9817f17be 0xd5c1ac81cd0372))))) (q (q (q (q (w 0x1454586417f8122 0x14dc71f8ded05ce 0x5fc82780910ae6 0x5441ab824f06b2) (w 0x40bc005802102e6 0x634048400b800e 0xd5c005824f06b2 0x3112003c007205e)) (q (w 0x91c121400b8a82 0x6ec0d6885482ff 0x5a60b488f0831b 0x39c492805105d5) (w 0x2422121c13d2202 0x22f4116417f82fe 0x299417889f50b2e 0x55406b8b81206e))) (q (q (w 0x6320aac101017a 0x20d4363888d0e8a 0x150449b418d82ba 0x6ec0c6806d159e) (w 0x16fc0a8811d14d2 0x1cdc3a2824a831b 0x1b2c363889110aa 0x1d72123cca3106a)) (q (w 0x21745c082b70b2e 0x19c50488551d1e 0x91e0a8824700da 0xf9c028832b01cd) (w 0x4f40c687ad048e 0x55418581070202 0x1a0c086810b061a 0x38ba0c6c5bf0cfa)))) (q (q (q (w 0xadc03387031702 0xbc44fa88350b2e 0x2392123d03714ca 0x21fc41a80611ca2) (w 0xc340aa8247031a 0x404086810b0616 0x1a0c33e85bf02a2 0x238400587da8217)) (q (w 0x30ac73d8b4d0b86 0x18c4474410d88ca 0x44047ca80e70062 0x298c02181e50256) (w 0x12e41c9810d189e 0x2aac2b784b7157e 0xd5c06b809508ca 0x2c409e800702a2))) (q (q (w 0xc606087ad015a 0x15fc11681ed1701 0x1b2c3668a6b0dde 0xc448b415582b6) (w 0xc680b86770cfa 0x63687981ad1d1d 0x2824184817f10a9 0xadc036806700c6)) (q (w 0x5440c6817f82be 0x1bbc36589570cfa 0x56436387450d9a 0x3e5472d8ed2831b) (w 0x15bc0c681e52202 0x19dc09e867d012a 0x6360ac86cb14d6 0x5fc74d824b1d1d)))))) (q (q (q (q (q (w 0x1b2c39b895702a2 0x1b1c3a286cd0dde 0x4ec0af417f82b2 0x15bc4488e9b0b06) (w 0x1eb40bf88dd00a2 0x29ac09e87a3031a 0x2e0209dc1590d96 0x15fc033806304da)) (q (w 0x22fc0bfc15f056e 0x19f443f88831b32 0x27d42cb817e831b 0x4ec81b8a6505e2) (w 0x1b2c4ab8a6b031a 0xd5c085803102b2 0xd643d190170b7e 0x1a0c09e867d000e))) (q (q (w 0x54a018c3570f4a 0xd643d1810b9d32 0xc41ab87a5000e 0x36c486883908277) (w 0x57c5df85e300c2 0x34ec74c834d0016 0x1c0a88fd50f5e 0x1e9401087ad0182)) (q (w 0xd643d1813b06ae 0xc480b867d0d06 0xe4461d83b48063 0x36c209dd0d1144a) (w 0x5fe03081539ca2 0x54e030815102a5 0x147422b852101c5 0x39441f38a5100c2)))) (q (q (q (w 0x11940b4814281c7 0x108c766414382a2 0x3c62047c08f096a 0x257c5aa812d069a) (w 0xd5c11e81011b7e 0x33140474169815a 0x4f46df818d92be 0x3040598bb683db)) (q (w 0x7b4116c7ad10c2 0xd5c0568169028e 0x44020b4c101000e 0x20d42e189d70016) (w 0x1e9404a817f14d2 0x1e8c003815106ae 0x1b441a417f8202 0x91e81b8fef201a))) (q (q (w 0x44045db8acf1069 0x1f7c74a8db68497 0x2c2b7823f13ae 0x92c2ee821302ce) (w 0xd5c123817f0f5a 0x5fe3d1800702a2 0x741a68c050ee1 0x6ec0f6895f16aa)) (q (w 0x1c0a38101027a 0x14405980e683db 0x1e4c79c4247827a 0x20c2ee834d02e2) (w 0x91c7f7895f16aa 0x5a40bf81ed0f5a 0xd5c083830b061a 0x5a6341867d000e))))) (q (q (q (q (w 0x298c55f810d189d 0x1e9404a84650162 0x5441ab8dbf1556 0x43c2086c0ad000e) (w 0x1b4351815506ee 0x27d405e80b70bba 0x257c178900d025a 0xd5c08690371fde)) (q (w 0x1a0433b8683000e 0x4361ab823d0cfa 0x51c09e81430319 0x2b4086822d02ab) (w 0x1a0c33e800706ae 0x5c60d3815e821b 0x5fe0a89101159e 0x1c1ab87a5013a))) (q (q (w 0x405c3d1813d0cfa 0x1b40af418d8062 0x1a0c7f7900d13ea 0x255468181a083db) (w 0x59c12d8259045b 0x6343d682430bba 0x19f4003835703da 0x4340ac86cb0e6e)) (q (w 0x405c1ac81690f46 0x106c256418d8062 0x27d400e8213198a 0x50c0aa903712be) (w 0x31720a1c1470f46 0x27d4768815f00c2 0x50c3d682471fde 0x5643658a6b031a)))) (q (q (q (w 0xd643d18169021a 0x4f433e800706ae 0x43601890170d06 0x3664472823502bd) (w 0x1fa408383590f46 0x9c42ee80b30016 0x5441ab88170cae 0x405c09e867d000e)) (q (w 0x1c085400b8062 0xd5c005810d0f4a 0x1e62083c3590f46 0x177402f8167147e) (w 0x1c0a881ed02fe 0x843d680c10cfa 0xd5c005810d0f4a 0xc480b83590f46))) (q (q (w 0x5c4880405f820e 0x54409d80b300c2 0x17c0a389170cfa 0x3041ac87a3020e) (w 0x43401087ad0f4a 0xd5c01890170016 0xe6a005c7a7000e 0xc606080bd016e)) (q (w 0xec0d380670dad 0x238406680d88077 0x2f8c02fc391073a 0xec0ae40bd95f6) (w 0x336368870702b2 0x43b43d684df01ed 0xd5c3d2800b0182 0x1a4c0c187ac81b3))))))) (q (q (q (q (q (q (w 0x1c1ab80d9015a 0x3bc415c40d98016 0x3647f788610bde 0x111a083c00b06ae) (w 0xb84720812b057e 0x10c0a8800b0376 0x2edc16c80ee8217 0x274c07b8205098e)) (q (w 0x27747ca80e71cb6 0xd5c08587ad050e 0x41c33b813d000e 0x2c3d3867d0d06) (w 0x6a469d40ef82a2 0x3de00587a70cfa 0x12e45828cdd2049 0x14dc77785690202))) (q (q (w 0x2b0c00580070322 0x12e48868b4a8217 0x1ef2086c5690552 0x19dc0c9810d0a6a) (w 0x3dc3d6810b0016 0x19f4341810701de 0x170c316410d8f4e 0x8bc0a08a288257)) (q (w 0x4ee42c885510ba 0x1ecc1cc8d5d1315 0x56436588d50276 0x3dc3d6810b021a) (w 0x1a0c083813d000e 0x1e9407787a70cfa 0x3c9a077c91706ae 0x2a2c1e2807704ae)))) (q (q (q (w 0x3b6c7118ab51766 0x340a07bc4450086 0x441c79281a106fe 0x257c2ee808304aa) (w 0xd5c22280f71fde 0x4f4077800b02a2 0x2e3c6f340f7a05e 0x6a481c8f0519da)) (q (w 0x4112083c2e11cca 0x209c3e28e271382 0x1eb409e8007105e 0x1774551807c821b) (w 0x4540ac407d8a6a 0x2edc3d6810d0216 0x1f40739025040a 0x36408d81070f5a))) (q (q (w 0x3bc005800706ae 0x1f607b902f027a 0x177404182550459 0xd5c03e8fef12be) (w 0x40bc09e80ef0016 0x3664ee89d280fb 0x5fc3d340ef949a 0x3047778cdd0202)) (q (w 0x3bc1ab87a50f5a 0x1c03e81730042 0x20d44eb40f78016 0x57a083c30b061a) (w 0x3dc3d381071d32 0x3bc1ac87a31b62 0x1c0b9800b02a2 0x1e9401087ad0182))))) (q (q (q (q (w 0x1e48b835700fa 0xd5c00383250015 0xf6c2058e7a800f 0x2f6455a400b981a) (w 0x1f685581210bba 0x104a077c42f04ed 0x268c04a40f788ce 0x1c66b4095835a)) (q (w 0x12e403c88c0800f 0x3860708016820f 0x342085ced70019 0x6a406c40d18732) (w 0x43613f862881b3 0x1dd208ac5971425 0x2b8a08dcc151ce6 0x1ff427685650b62))) (q (q (w 0x88c03b4121888a 0x4ee11188ca80ef 0x27ca0a1c22304b9 0x88c5c441518446) (w 0x57e1118c3082ab 0x2c320b4c2230e45 0x88c6b641718446 0x60e1118e9c82ff)) (q (w 0x23720c6c2231cc1 0x88c10941918446 0x6ee1118e368327 0x2f120f6c22321c5) (w 0x88c2b042058446 0x8b6111848e8427 0x161a117c2230a75 0x88c0e742358446)))) (q (q (q (w 0x8f611182aa839f 0x59a121c2230859 0x88c0e641678446 0x91e11183b0839b) (w 0x1eb20a7c223029d 0x16ac66942238042 0x93e60e801e8497 0x95e25c84c305dd)) (q (w 0x1e8212cc4611e05 0x2e2a020c0070082 0x1564111808708ee 0x1e6c39a894f1c9e) (w 0x165c32e87850f16 0x96e00387a8810f 0x244412eca9d0e1d 0x1c15684db104a))) (q (q (w 0x9b60d388370b2e 0xa1e1f38d9305d9 0x2a72154d09f0081 0x7944fa90370b2e) (w 0x2e1481b42ab855a 0xaac3d681ff0982 0x24443878713129e 0x40bc34187b705aa)) (q (w 0x7fe154825b0f4e 0x25cc5de80b90cad 0x220c6cc88bf0492 0x96c16a82ad03fe) (w 0xa1c48b40b98552 0x1eec02080b9000e 0x20f426080d08173 0x165c0d387d7012a)))))) (q (q (q (q (q (w 0x210442382e31076 0xab400388251086 0x24241848d8a812b 0x238c12481a704da) (w 0x2192068c9110e1a 0x215481b8437035a 0x2444389894f01a2 0x1edc15480b9205e)) (q (w 0x2e4817809505aa 0x34444141ad8552 0x25416a81ad10fe 0x25615480b9205e) (w 0x1cb41ec86c518a1 0x1d843af83f90e0e 0x272c341803f00d6 0x165c0d389b706da))) (q (q (w 0x211c171883b20ea 0x1c41288431082 0x1ae1818922807f 0x1c543838827218e) (w 0x3ec447a878d0732 0x130416a8597034e 0x88c01f87b30f6e 0x2e415480950042)) (q (w 0x12f454a40d18b7e 0x2ec061806507f2 0x2a3c2c08e5311ea 0x214c45f82490732) (w 0x34443f88831b32 0x84111803f05aa 0x2e42df82ad012a 0x445201fc7bb0552)))) (q (q (q (w 0x286204ac4c1014a 0xacc0c782670a52 0x2cc04780ad003a 0x195a047c147198a) (w 0x2cc04787ad012a 0x25e416a85dd205e 0x3b4389894f0e1a 0x12da047c03f04b6)) (q (w 0xad4052c393015a 0x4b40d38a1f048e 0x15bc817809d206e 0x2e6154803f0326) (w 0x25443f8f4d10a5 0x253c04780b90f5a 0x1c3438989791166 0x15bc2ee80ed05aa))) (q (q (w 0x96c01f82a90326 0x2e605982f0811f 0x1eb47f587611e99 0xbc40b3809d047e) (w 0x20dc44880b910ba 0x15bc817825b011e 0x23e01f82a90326 0xfc81780b3122d)) (q (w 0xdbc6a6865a8173 0x1d8445987150f0a 0x88c11f87ab1e9a 0xe6447a40d185aa) (w 0x37640b38595201a 0x13043d981a701a2 0x64c2b7822305aa 0x1c1c035836e81a3))))) (q (q (q (q (w 0x59c3b0823f0e2a 0x366442986571e9a 0x2e4068882d10fe 0x15bc81782ad05aa) (w 0x88c01f82a90326 0xfe3dd825b011e 0x22cc15a80a5143d 0x34ea035c1a712f2)) (q (w 0x3234898403f807e 0x2e94551408f82e6 0x29683381890236 0x2144198b811d0d) (w 0xad41848013007a 0x69c4848ac10456 0x1c34459897911c6 0x23c2009c2d506ea))) (q (q (w 0x1c5430a403d84b2 0x4144042c5971222 0x2e452a80128173 0x96c16a85bf034e) (w 0x427a009c2a90f66 0x40ac12a89d50286 0x20c2ee80a503de 0x10401f80070026)) (q (w 0x296003906e8027 0x4aa009c0131a75 0x1a8421d85170532 0xe44763848316c2) (w 0x15a4550817b0d92 0x2e600385351e02 0x40bc0108173122e 0x34ec01f80410026)))) (q (q (q (w 0x32240d040138f76 0x5b416f812c807f 0x2d24205803481a3 0x23c278849a8237) (w 0x2ca408080e2811f 0x51e6fe87bc8257 0x4fe275813f1f31 0x59e1b8897f16b1)) (q (w 0x1e82009c13d0025 0x427c0038013005a 0x3b44a8809482f7 0x6b64a780948313) (w 0x15720f7c3e71719 0x12ac6a841138226 0x32c11b8ff70f8a 0xab402a83df015a))) (q (q (w 0x15cc003802d0f42 0x32e41b8013205e 0x18a46d18cb118f9 0x209c318842f1cba) (w 0x253c17f865b0abe 0x1c3c389905511aa 0x20cc41689110196 0xb43d0882509b6)) (q (w 0x5ec0c982ad000e 0x32e009902f0ae6 0xa402a83df0459 0xe4c0bf41ff8ae6) (w 0x8b605680c90942 0x362c18183090dd5 0xfec7cd42478492 0x157c88987890cb6)))))))) (q (q (q (q (q (w 0x25e44a7870d0f0a 0x58c31442598e0a 0x96449182670606 0x68c123888310d2) (w 0x2be41c883b717f6 0x64c34385010372 0x5ec0ff87ad0ae6 0x40bc003802d0f42)) (q (w 0xb5406582ad0026 0x2bc6e4416384b6 0x91c38781a311aa 0x58c53286571222) (w 0x15cc0c9825b05aa 0x1e840bd81ff0f5a 0x4c8178007005a 0x3b2a057c0cb055a))) (q (q (w 0xbc412381b915f2 0x64c44f8837055a 0x5ec009902f0ae6 0x8aa065c0071096) (w 0x68c0f486c5035e 0x29c5fd88e312f2 0x6e457c8b970722 0x92406582f1039a)) (q (w 0x20dc425889f110e 0x7fc3d6857b015e 0x64c003802d0f42 0x4c817817b0ae6) (w 0x73404c40a7855a 0x5ec0ff80a70122 0x4c003802d0f42 0xbaa04cd02f055a)))) (q (q (q (w 0x1eb42608f9505fe 0x257a053c2d504e2 0x15cc05280a70322 0x1e84156909f03fe) (w 0x264009802d205e 0x29e04c80e7000e 0x5a40ce827f0581 0x8845ef85a708d6)) (q (w 0x1e8484f85730372 0xdca057c007005a 0x1c343a287970226 0x44e057895e8197) (w 0x4c8178099014e 0x23e42b240a7855a 0x2fec1d381b311be 0x341f08d3d0722))) (q (q (w 0x11ac1398bf502e2 0x7340dc80af17be 0x427c0ff80a70122 0x1c01687a10132) (w 0x40bc15680130ae6 0x37240eb81688133 0x2aa2053c5730592 0x58e07e82a113de)) (q (w 0x2b411689830569 0x5a615681a302c6 0x3f47d8898d0459 0x5a46e481f90b2a) (w 0x15cc0c384c11a36 0xab4053822302e6 0x37c382416985aa 0x32415a823702fe))))) (q (q (q (q (w 0x68c0b180ad018a 0x5cc003802d0f42 0x15cc0c980a70132 0xab4009902f02f6) (w 0x31470f810c8193 0x6740cd80fd031a 0x1e840648e5903f2 0x2640b98007005a)) (q (w 0x5ec2b98193014e 0x43141568013205e 0x84148800705aa 0x96c81780130132) (w 0x2e404840a78f76 0x1c01687a1014e 0x840b9902f0026 0x29605280a78132))) (q (q (w 0x84148816904e1 0x29c84f80a50132 0x40bc003802d0f42 0x44c05380e70026) (w 0x29c1568013205e 0x5c428a893e814b 0x2f7c235827317ea 0x29404881b9015e)) (q (w 0x5cc01080a7213e 0x40bc3d085730132 0x4c1568007005a 0x13ac125866c800f) (w 0x16b461c8b328027 0x26612485fa805b 0x2967a28f2f147d 0x7543228ad30721)))) (q (q (q (w 0x2a141be8abd0aca 0x4f400340a78b5a 0x2be0048b8c800f 0x3da05cc5d50775) (w 0x265c45140c589ca 0x1224051846e8193 0x28e2a088c70292 0x17544a78369168d)) (q (w 0x37e75a86b70e26 0x15f429085d51f09 0x37e06f83231bc2 0x1ec03c838f09e9) (w 0x1e0038fca81cf 0x1fea086c4e500f1 0x1fe4400880701be 0x44140308eea81bf))) (q (q (w 0x1ec1d487db1016 0x2422073c10d01ce 0x2b9a086c1eb0482 0x315c0ea8013186e) (w 0x8140c1822f0bd2 0x532089c5a50b1a 0x31d20a4c0b5049a 0x250c07c848317fe)) (w 0x2d6475782670346 0x16946cd82cb1372 0x7cc1490f5a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1917106),(2,27202970889757340920266758),(3,1523767),(5,8523382168583600185458),(8,435608955238943130092068502454892681674762),(9,9335174024611533095065),(10,15704932439),(11,9187518998432672448654),(12,124836680667673518697349151),(14,14161666199),(15,8892371093803075444918),(16,1761313),(19,8560262142083443318919),(20,1058472920454586482),(21,14429347855),(22,9187519004480456212649),(23,9187577556224219463794),(24,23576710133417695275835402),(25,465521978768795551508016021619),(26,9335174026811630264434),(27,127008022642802),(29,51509897286393485911977136659542229007),(30,71032693928104962354176114),(31,5132066196407472384173293635535020),(32,16644522142),(33,14698537099),(34,9335174016915689930866),(35,968389382498361479),(36,12987503189936136970272),(37,1058466873409659014),(38,132506319429747),(39,127008022347799),(40,4766908537161725260207902129643542),(41,9187519003931036016754),(42,1058472920454709362),(43,2373319253934111589753369781477423),(44,11437526309087280939033),(45,1035947225468428422),(46,579392511970517377058615795734),(47,968390482010407065),(52,10551893424771143294983),(53,1022603459960624828984276213807),(55,1657454962584191024),(56,11437499269896189689875),(57,4766938251352914051496491885002783),(58,623996742093032377857737351310),(59,711647365468045359),(60,127008090284239),(61,1121523315238363340),(62,1139543212648259791),(63,708186330525489717430808944659),(64,571996006076386398248951349279),(65,139104395567159),(66,2454456322406842484918067816349728),(67,20106885910747251165523153251834912824),(68,34456525915544701768908806),(69,511841506800300719987525046715560516452374),(70,134700644655253),(71,9335174021312192692257),(72,1058472921126355058),(73,8670938105125566800014),(74,7140004938915411448747889822990368),(75,1013428677844263113),(76,13577312604388730609711),(77,968390482211733654),(78,42041866001037801908814889798954762354),(79,9335174024612539990130),(80,7261870192064704909931283600498710),(81,5131991912145547659635698408038515),(82,9335174026811965931701),(83,76473745609629226403201193),(84,4969747492410194540301355496652940),(85,1139543211574140983),(87,8080637785666051170419),(89,76473450479741194271842418),(90,1121528813870309583),(92,7464513553994379998260925821222956),(94,76473229078271665967931506),(95,42041723999406939304679482849282670706),(98,1121516718168154259),(99,8486470661086244921458),(100,626472924366164547868888203418),(101,4594123668199524474959420227150868515209469984),(102,8782565639842110285384908540207126),(104,76473745627646373356224626),(105,309521583406471140555536924704),(106,9335115471219240435867),(107,8080367521303252688919),(108,626468692756820482796610510962),(110,9150580471538992431218),(111,344407132413691494812243957335319178903582),(112,75264155648675650097758323),(113,4766908537162942745316768503562271),(115,41875732759209444812566014132010541104),(116,5132063720829772909830683879923826),(117,1139543212646965297),(118,792358098593123057195991621664),(119,12987449133545797451801),(121,76473450479741743960539250),(122,39881505337835368405827885684811350038),(123,986407080079597715),(124,767599298102590438951554048031),(127,8892389116448593272946),(131,74961665925839760250421337),(132,225322014140726817328243908630),(133,8670956117324985417866),(134,91277847448042775972798509),(135,10551947455322220773387),(136,69823546725036846611693599),(137,76473745654668521614262319),(138,36574175471421784959795225),(139,707150362641645626),(140,1121520566727778418),(141,626472924181679089984504176754),(142,990912328974418034),(144,623997044324487281515031126223),(145,8338914727844826472562),(146,8523382169133892862102),(149,5801351044659167882822575827714079),(150,995415378846400626),(151,8892389116448727556210),(152,123709286916303),(153,1139532216457388065),(155,76472638710391065552306209),(157,770202407296614447),(158,2039994),(159,9187564028380088311922),(160,9150512885652033036366),(161,864788446778294319),(162,479173070185680136428511368532915827367968),(163,9187564045423860482126),(165,10588994101595125514272),(167,72846451641938078321229871),(168,864792845160382511),(169,8670956087627433107471),(170,626470506182420868841535438895),(171,4178651795082777512440015679045646),(175,75264524660127114650861615),(176,26599578134303431016497166),(178,7933032308978427805810),(179,215421214094086426220741001247),(181,127247965455200005283831830),(182,9335174026811630346354),(183,76473745609623726764548210),(186,864778000343957537),(187,626464461073684928479320195186),(188,3579078221848289452046),(190,29319661219454987001913369),(191,8523413684433464639535),(192,34156139369243294849949728),(194,11806425149669825126432),(196,344405803104593280469449782231131922817056),(197,76473745627640326176055410),(199,626472622171607642006491906256),(204,2821381867769768285201828621824797949308256370),(207,26296202859673312393682958),(210,86743637538542289527496718),(212,9335110970919221911666),(213,76171182131347190535766170),(214,8701750478396590071391828172013600),(216,708166387603330048300157231130),(218,9335137998015014060238),(219,19647110820264355939172366),(221,623997044324487282064853745711),(222,12322934001327489499150),(223,76171477238713925323776114),(224,6490995052982603582574829605486622),(225,8671010155020405497970),(227,8634067138824708964486),(228,130868618266211813188427790),(229,936857584747798543),(231,71032915266509249379713071),(232,20605326087138375573040540156894117916),(233,3568530334905864208099545302053484225104183310),(237,128654806810711),(238,138553096519758),(239,1121523315909517519),(240,8523382168583398432918),(241,626472621396740794924316057715),(242,9335110967620418527346),(246,7674777888648294653999),(247,71032472540147878844317811),(248,32340684347767820887670790),(250,9150643533480057020530),(253,5132031531366104849971841668333682),(256,1067469673812541582),(257,279805581116675472230868787222),(262,1139531665762771132),(263,4612122915974116999197),(264,8265105228602035347534),(265,69823804979453883109933103),(266,57128275416953138807308302),(267,127243907144476693860114454),(268,9335137998015349612658),(269,9187564043226246914162),(270,9335101963719967056025),(271,626472924366146531821647741042),(273,704545),(274,1085494517749563561),(275,11142342363015744405542),(280,103972048137830297382748184),(281,8486475169637500330190),(282,11806997106822836772896),(284,8302021240248908120221),(285,9298240006267967594703),(286,616566986015761324875837227055),(289,71032952232041246001872943),(295,76171219020334486301253814),(296,97024819964834275916177430),(297,1950094376806318112),(298,76473708761182573151199346),(299,1040445319886348313),(302,794794079433583558814008270886),(303,968391028141604887),(304,542281209981927381692559122446),(305,1040394189776609303),(306,614089292400855664595276783768),(308,571994494771501847447356047391),(311,560846487607681651636061299331575784505376),(314,15705006261),(315,12986944724889504055321),(316,1053968771272007719),(317,139101979623539),(318,102816350888050),(320,53174251895117464725847500555589107744),(321,4685536234389827135951622015025174),(322,71946777681972486200700469567958466566),(324,871577493332486215196691660830),(326,4612122915974116933661),(327,328070587612533144686934891384009293815830),(330,2454453846526542553223684694417430),(331,74961665952865759953879190),(334,5132066194593862289307869608345714),(335,41210611604507597074156980532410581022),(337,8523409193480704680050),(338,119310904819827),(339,846820507706706249576388157522),(350,8302021235847640359001),(353,8634071641874446803142),(354,68010194907122953115787378),(355,569514684466311547505743290383),(365,58488567355921001171205125268318715929),(366,12323339315397743992863),(369,8855365002463449587776),(370,911198830801286066893874798640),(372,8523409192380924551282),(378,279803768244540444497489870862),(380,76473192207307014848250063),(381,995413179554685074),(382,27506272485524495810158614),(383,279803768576604373966018437152),(394,1135034114791653490),(403,1058472921126330575),(408,1842040971433844776),(410,747805852612901954708832616486),(412,37478951172067865624117276),(413,136903627317395),(414,1139547610090717298),(418,12987070831176561827872),(420,1010265462141119302712112185369),(421,1445708812874547232),(423,626472622171607635956560248947),(424,10994750418568285085706),(429,68457675951880885720917222853313921056),(435,1013430326775996573),(444,16926990841650492131721238),(445,7140034650688970015761707878244384),(446,1121523865665241272),(448,9335174030110165229682),(450,2454451365810391832186183173267483),(452,9187537018878160076914),(458,3579060206902842753046),(466,118210990121095),(473,9335065914028267380889),(477,7464223873909382567510261274902572),(488,1400686012351053880),(489,123708950945945),(490,871582331028445444661406564384),(494,33853797202363193859080249),(497,299607786041985620508739362830),(506,9187559536325937012850),(511,1116998272919207993),(516,13624508557),(523,1121528814205796521),(526,9335174030109829619916),(537,8670960626972531286130),(552,1139547609352282265),(553,9335137998013872963760),(557,36573843362474465589395478),(559,118211795902578),(560,120410819158130),(562,120410953375858),(564,118211661160562),(565,120410684416114),(573,1040455768535589002),(576,6957173539756478022558477596229657),(587,1139539913039519931),(589,105563720712225),(612,128657491427352),(624,1013430325232271517),(629,136903761952921),(636,1117015867454570648),(639,74961665925842512922214550),(658,981902925864427635),(660,1139528917520367730),(663,37480131907821365445066780),(673,9335174024612942643314),(681,7626800098753644282063944331755574),(697,129208120270962),(699,15436898419),(702,1139547610761625714),(711,623994324019996184319509495980),(731,9187428918740993122419),(741,581900130225930512271197724686),(744,9335174026812032729202),(747,37783101318056363772248104),(748,1139547609688113266),(749,76473708761182572748939379),(760,9298244509318241714380),(777,71032915262005098922950770),(783,134705409843314),(784,134705409581170),(785,134704335839346),(786,124808731189362),(788,134155586650226),(789,134154512908402),(791,124258908258418),(794,14206428078128464511811598),(796,139104933027954),(797,136905641074802),(798,1139547609419292786),(799,139104664330354),(803,76473745627647470988599449),(806,9335169523759611019379),(807,1117027411990839411),(810,9335043406478376927403),(816,8707921672962785812686),(818,279798327561762288056119066655),(819,34154552728566677006180377),(828,1917043),(831,138553096405056),(834,15053101673180065120314),(840,37783396393906147640672288),(844,1916979),(854,34456525915544702910005266),(858,1017931725836279922),(860,128657894621280),(862,3449113),(864,3547417),(867,3383583),(872,3547423),(874,218256548134952),(876,14610379815411035881530),(877,1598813605334491183),(880,9335174018562608398450),(882,164380478373928),(885,19647258394225192691089440),(887,3481903),(889,34155991687194967395319822),(890,7626800101776549316084055187292256),(891,9150449851754554531870),(893,1819518576525467666),(894,96718677764131256539545629),(899,3547447),(900,436899197472727065),(906,3547457),(907,3252579),(908,963870386419859479),(909,1085496717980950733),(911,224306009833544),(914,8265006119717513207839),(916,13577312604387119996975),(917,3481935),(918,3514703),(922,3383639),(923,3449175),(925,3514711),(927,3318105),(929,9150666030035837517881),(933,39881505337821465426856402930716893210),(940,136354877808745),(941,26297162157928486757777430),(948,1445708812874612768),(949,5131994359914411147643331310567456),(950,931005871429635980159749652510),(952,76473708761182573486997692),(953,41210936217157393979016444960349552672),(960,29319698112917294823981070),(970,2064602),(988,136352328237113),(1022,75264524637605818181296335),(1023,5030631862445970836595770831593519),(1048,131954280636463),(1060,115462613713011),(1067,138554170261582),(1069,1008911880251736097),(1073,1117015867252736089),(1075,9150296712869919252510),(1082,1085496717980688557),(1084,1008911880251703329),(1090,626472924402976964624937893966),(1093,128658296512614),(1098,131957100593264),(1099,542281209391555010140188172302),(1102,1058466322847948881),(1108,931005871429744064899861381174),(1109,100949475365906288218857546),(1110,14832836817),(1113,3383655),(1114,2941249),(1116,1445673074652561430),(1119,9150621011627119288416),(1121,69518842983037269615321177),(1123,1139531116342124698),(1127,279805884528870633537433624608),(1128,2941215),(1130,3449209),(1132,299616552525263421529146122272),(1135,1058473471284658290),(1136,119311441690777),(1137,3383599),(1138,8265069173412978876431),(1144,1058466873409683663),(1148,1117024664621293736),(1149,9150666051479267770566),(1151,8855365002462174257199),(1152,977397681265098894),(1153,1139544862318485724),(1155,86441110935733452277014553),(1156,11142297321521979711530),(1157,9298023790046486437952),(1158,1139531115805499549),(1160,11806425149669892284448),(1161,26296202859679909463449626),(1164,1139543211641364653),(1166,41210936217151951820151936521968410656),(1167,123158188507169),(1168,842271545871089778),(1170,103367622153040725921095702),(1171,118211527385238),(1172,8892366588004559020166),(1173,14508844018487257410519054),(1174,10551974489564368805902),(1175,9335174030110500823154),(1177,8154325639884241059904),(1178,1139543212648366288),(1183,1013430877135569050),(1185,1139547609016713330),(1186,1139543212648317130),(1187,19647258394216945615552526),(1191,3514721),(1193,24181431311148993462222862),(1195,3449143),(1200,76473745650166570851860680),(1203,1040449725382910154),(1205,139103322218696),(1206,1139531116141191322),(1207,986407080079966322),(1208,950359589014364275),(1209,34154552733070276633559054),(1212,3383607),(1213,36574286156372784414244886),(1214,1445722008624758840),(1218,195611453197918226425913270294),(1220,2810143),(1221,26599578080260235488083990),(1223,2547999),(1225,1292563332980850710),(1227,139103053766856),(1228,9150593984536427307062),(1230,3514655),(1231,9150593972441799458873),(1232,1139547609419415666),(1234,29319845722916825407553568),(1238,1139547610090455154),(1239,1062978720179241074),(1240,19647258394225192422604814),(1244,1139547610493419634),(1245,23879015370789649801011222),(1249,9335133493865563725938),(1252,9298212941231439749181),(1254,19647110820264355939139598),(1256,14508844000472858901004302),(1257,1058466323519627468),(1258,9150670557827942449320),(1260,132505715417264),(1261,3481969),(1267,1040445877024571527),(1278,113812742193233),(1282,1918659564040838266886),(1284,8855364983772758269967),(1286,9150639008432972570679),(1287,19647258394225192691040270),(1288,114363102060679),(1289,4464580488031405129753),(1290,1116976274834137143),(1292,132505379938511),(1293,9298194960922890854439),(1295,13208332681418425950255),(1298,1058466322848465038),(1301,1139543212648317098),(1302,7084369466306188484638),(1303,1139544861915750605),(1304,1121523315976560841),(1305,1139531116342493384),(1306,986406529451647123),(1307,1445686270402904086),(1311,139104060407989),(1314,1085481323139809415),(1319,1085491220020134095),(1320,1058466323049865370),(1321,2398324453952576544793),(1329,8486470663288824971398),(1332,986406529451376754),(1333,3449191),(1338,279800745413397015364444094489),(1341,9150670557827942711496),(1342,139102785249468),(1343,123709622509772),(1345,968389382498336903),(1346,136904298930380),(1349,123709890977992),(1352,103366957998188231465033759),(1353,9187577558973267247304),(1355,9335151511563212128460),(1358,1042382087290659613793833115686),(1361,76473708761182572614697112),(1362,8486186851289478258712),(1365,986407080079573106),(1366,1139539913039519898),(1367,124259646742642),(1368,1017933926604423282),(1369,91819019985034),(1372,1139544861244612796),(1373,4178567593700861147179912358264863),(1375,118211594494102),(1379,9187564045424532250829),(1380,9335174016363585175666),(1381,120410617782426),(1385,127007620407462),(1387,16926990841650492131688462),(1388,1139531664151781490),(1389,11806479192865420607517),(1397,29319698144468883111936022),(1398,123709622419609),(1400,138553901924454),(1402,1040449725517127830),(1404,1139539913509396685),(1406,8194254430216298598464748829982734),(1413,1824026575072108616),(1415,75264524660120517112094834),(1420,1139543212648005808),(1421,114363102478471),(1422,968389382498762887),(1423,1085491219147604103),(1427,1121520017039089872),(1428,10551929453568162258970),(1429,130307229155533),(1432,542278793642921171429886263318),(1438,71032952232058840738758770),(1441,129207784546474),(1442,1121530463808970968),(1443,1139547610761887858),(1446,1058466873409683661),(1447,9298276030116244635762),(1449,75264118786712700272099528),(1451,986403780672577675),(1452,11437373169657520209951),(1456,1139540463198052466),(1457,8670983144970466771151),(1460,98416425255046),(1462,1121528814205984976),(1464,96718234826095207838384153),(1465,76473708761179823500034248),(1466,124259109585010),(1467,1139547609620979900),(1469,70730683825120790760251596),(1470,8634058125577939419334),(1472,4206335084793312657414),(1474,299615645461891771489036132384),(1480,120960977158227),(1481,9187491979034468393074),(1483,9150512907648506642489),(1485,1139531116543705242),(1486,1139544860908806301),(1487,9298240006267967611082),(1490,132506251927705),(1494,8855473096552094556231),(1495,8670956116774760177821),(1496,8486322015906839584791),(1500,9335174027361318961352),(1501,10552379826725038841878),(1504,1139543212648267957),(1505,118211594018951),(1511,986406525491798130),(1515,9187537021627811831922),(1516,132506990485703),(1519,76171477279255118197964914),(1521,1139534964968824946),(1522,1139534962686836850),(1526,76473745564587181741637746),(1531,1058466873409495179),(1533,127008761258150),(1534,1139540462862295195),(1535,1085495068377948360),(1538,9335137998014275797193),(1543,118207768879242),(1544,9335110967620351402099),(1552,1139544861244612669),(1554,139100906021032),(1555,37481017459623292949594152),(1559,1139544862318362829),(1561,1058466323184050376),(1563,136903762043084),(1567,9298194926832661831741),(1571,1139547608681250930),(1572,1139539913106481325),(1573,1139547609687875765),(1580,12987070831177367224352),(1583,792357796324418850233786949664),(1586,127006882013353),(1587,708176662587380121594640662619),(1589,9335174018015335997554),(1590,72846267147486191104483442),(1591,986403230916870298),(1592,1121511768487010418),(1595,76473745654661923538010226),(1597,195166803951656),(1599,1044962122311327951),(1600,8486479672687237652682),(1604,626472924366146531271154008233),(1605,8302030246898474532978),(1617,10551929453568162258958),(1619,1058472919313989746),(1620,1017933926738837618),(1622,121510599155912),(1625,76473192207307015183794383),(1627,7600923336362504347663),(1628,986399381619105906),(1629,9298244509318241714379),(1631,1058460275534569670),(1632,41875732783973988844894913459260096719),(1634,1139543212648243404),(1635,1121528812326559913),(1638,12322785372643577421855),(1639,1139534415481421978),(1640,9335070435223637811314),(1645,1085491219147604110),(1650,1117015867454496920),(1651,9335169526510470668403),(1652,1121523315305160857),(1658,9335137988668561154249),(1659,9335174015815440072885),(1661,9335174031760506552529),(1663,2398324455051618361358),(1666,15705006227),(1667,1139543211977146528),(1668,138554169819160),(1669,9335137992516986142927),(1671,9298212981920081043527),(1674,14508844018487257410486286),(1675,968387732626915470),(1678,9335174009766783688818),(1685,124259378307186),(1688,981904030141407378),(1689,139102986346675),(1695,1121520564580032626),(1697,279803768576604364068803043350),(1698,76473081472792229632860314),(1699,1139531116342476954),(1703,972895730300936330),(1704,571996609764109550677863374870),(1708,1008921229322182856),(1709,986406529988247702),(1714,1017933926738862194),(1715,9335038901779036323954),(1719,1053963273782313099),(1721,1040455773166624934),(1726,1058470171944542378),(1727,76473561110659443088392348),(1728,986407080079450226),(1732,128107534688406),(1733,279794095989347741577211330592),(1734,127008760782983),(1736,1099002568590942322),(1740,8486511180284925698087),(1741,1139547610493157490),(1746,1040450824827379878),(1747,1049459124130234482),(1751,86866720579599),(1752,113260301246479),(1754,12617969311018801094687),(1756,12987070831177165439005),(1758,26296202859679909463449614),(1759,986406526230118514),(1760,138553096323126),(1762,1139534963089514610),(1763,8486466149785069477952),(1764,1058473471284396146),(1766,995415378779332754),(1769,1139539913509134509),(1775,76473708689116178658041971),(1776,1139547609687883890),(1778,9335174029561348718773),(1780,65289927304997658451706002),(1781,458071970269077539887304269856),(1783,12987016787981905813536),(1789,1121528814205984944),(1790,9335174030111171772494),(1791,1139547610761617589),(1792,129206643695786),(1793,1085491220020134100),(1796,9335174026812368273522),(1797,9187460452737296728210),(1799,9298167939323516395550),(1800,990912327095312498),(1802,7416487435122425118868),(1803,255041945181199821217651351566),(1806,1121524415823773900),(1809,1058466322915647630),(1812,9150404799260976144438),(1820,1121514518809747640),(1822,8855364996965891448886),(1827,7600878300365559554063),(1829,1008925627905581208),(1831,12987016787981637378080),(1832,1058466322848104590),(1833,108202698242195238399959087),(1835,9298194954321929101383),(1844,8634098664021563957402),(1845,76473745582604879591497916),(1846,6715326496793754263686),(1848,1139540463198101692),(1851,13872496542763753201720),(1853,990912328974811250),(1854,1841989291971141638),(1855,990912328102273181),(1856,1058466323049701515),(1858,136903225057464),(1860,8486430102296889712670),(1861,69823546729544850863652978),(1863,8486430115490425069607),(1864,38219483530618670629929661365341126678),(1865,9039895508444775866482),(1867,126447528566823),(1868,126456051392551),(1869,9150620988537844391975),(1871,11437274089914821189654),(1872,9335137993614417010803),(1873,9187464955233519591538),(1874,1139531116543623282),(1876,279803768724178316658479456278),(1878,100949106358957323512569887),(1879,11437373169657520111647),(1880,6125438744705404038538038238920710),(1881,8302021239695461113970),(1882,11806425149670160719904),(1883,9335106467318923386994),(1885,1121515066619011186),(1886,23878056036510077672480790),(1888,136901614207129),(1889,279794095952431733781381193750),(1890,65289927304997659861041304),(1891,9150688561780017922200),(1899,1058466322915647623),(1902,1121530463808970936),(1903,1121530462734844057),(1904,72846304049984285953097870),(1905,1139539912234213546),(1906,1085496716705767594),(1908,1085496717511073962),(1909,2398324453952106733582),(1910,16624574865262352122691598),(1913,8265136759850902552728),(1914,139101979762803),(1915,130870389293264374365159455),(1916,9335137998015349260457),(1917,9335174030110097776754),(1921,1013430876934668495),(1924,9187518998980616093849),(1930,1121520016233693344),(1931,8670960626971792859293),(1933,9335151500564605853842),(1936,1823983689688825871),(1938,1139543212648169648),(1942,1400667868462891030),(1955,16913350874),(1956,9150404801458388541468),(1957,9298086840439994327101),(1958,108202661326189092844003375),(1962,131956429406289),(1963,138554170409056),(1964,102816485367922),(1965,138554170064950),(1967,75264635291046463315312792),(1968,100065759207481),(1971,10551893420373096783894),(1974,8855256872091256086551),(1975,8707921672962383143112),(1977,136343804387383),(1979,1013430876934611147),(1985,8670987648567207936134),(1986,279807093454708262015361998880),(1987,792357796324581029851909455904),(1992,11843201539279130247199),(1993,240186664156269352916145717279),(1995,121510397894811),(1998,113252852031503),(2001,40805194249438530522906642),(2002,1917146),(2007,138554573144176),(2008,113643491624268673533354039),(2009,138554573013104),(2010,9150512902143969075257),(2011,1121530463137374361),(2012,7084369463005371957271),(2014,1040430481513177223),(2015,9335110971468507898056),(2027,136355147104376),(2029,128658297274470),(2032,138554169868318),(2035,626472924513693461712236642456),(2045,9298275991627162722397),(2049,1396198901371297842),(2051,8302021240799134081227),(2053,1058470170803527819),(2065,2064499),(2067,2064618),(2069,1785971),(2080,8486466127797655748697),(2087,86871888822305),(2100,1040445326731919498),(2106,8486466157489234174016),(2112,1531950),(2120,76472860120859546169360536),(2121,8744815161659289624774),(2122,75264524642109967430238414),(2130,8671010166567827783815),(2134,118761685377159),(2137,279803768724178321057532600345),(2141,16926990787607296603275286),(2143,1139543212648112304),(2145,8855364983771751915550),(2150,1139543212648169641),(2152,1058466322848489614),(2153,12322843926036474355726),(2154,106690101873919229694304270),(2155,96723215973969593341706272),(2156,34155733486838174628306975),(2159,8855256894083166642233),(2160,1040450275608043655),(2165,15827815375333176762400),(2166,83566574952471),(2167,100065758928919),(2168,626468692313877894762253312090),(2169,8855473083357954695207),(2170,72544035498842526474166311),(2172,26297162157928485549760526),(2177,12618009843414642122777),(2178,113813212414094),(2179,1139543211977072800),(2185,12987052816778924843040),(2186,12987052816778589241376),(2187,130869134851607621483626527),(2188,1139531116678127770),(2189,2064491),(2200,105563720744993),(2202,138555110015096),(2207,36574286124867380379582496),(2210,277330306866150151540777033775)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e920a4ca191981 0xe2c00b4007800e 0xd94020401780f6 0x3202003c13d000e) (w 0x1dc86840418b86 0x12e021804b132e 0x1ec070813b1dc5 0x37342ec40e18096)) (q (w 0x2b1c6fe413b9a62 0x3fc0af413d882a 0xa747af86e081ff 0x11941198b26829b) (w 0x22ac400416389ba 0x165404c41699d5a 0x5ee1a2834882e3 0x1a0c1c301000d))) (q (q (w 0xcfc00341879eb2 0x6460fb8006831b 0x1a0c9c1fd000d 0x4a4003419b9242) (w 0x49e09380068253 0x1a08fc11f000d 0xc84003419d862e 0x6e61a18006835f)) (q (w 0x1a0e6c18303e5 0x420400341d786ba 0x7ce1b0800683d3 0x1a0fbc31b000d) (w 0xc7c00341f9863a 0x7fe1aa800683fb 0x1a102c30f000d 0xc4c00342218622)))) (q (q (q (w 0x8be13e8006845b 0x1a11bc341000d 0x60c08b42478632 0x92e5fb8006822f) (w 0x1a12126c1830db1 0x125c00342598306 0x9b665c800684b7 0x1a138cc49000d)) (q (w 0x2ff400342739896 0x9fe668800684fb 0x1a143cb57000d 0x37fc00342919a7e) (w 0xa7674080068533 0x1a150c1830669 0x371400342a998e2 0xab670880068557))) (q (q (w 0x1215cc1830671 0x309400340058306 0x2260c180888577 0x1a15fce7f000d) (w 0x2ebc00342c1a016 0xb7e74980068593 0x1a045c1830115 0x60c35642e19ba6)) (q (w 0xbae43a800685cf 0x1202176c647000d 0x9d400342ef8306 0xbc6270800684eb) (w 0x1a179c6b5000d 0x24640034301973a 0xc1668280068607 0xd420e8c18303a1))))) (q (q (q (q (w 0x3bd400343078306 0xc2e1b380068613 0x1a186cf17000d 0xecc003416f82de) (w 0xc4651a8006861f 0xa12189c90d000d 0x2eec00342858306 0x1e0198006862f)) (q (w 0x332019c1830075 0x150432a403b8306 0x2132066c1b90626 0x320c1c67305aa) (w 0x48e2328123037e 0x26c4cb820d1465 0x130404341bf957e 0x200c40490c30dee))) (q (q (w 0x3782043c8070ff6 0x35ba106c19d0a22 0x11940918651155e 0x217218ccd651b22) (w 0x130440488911522 0xa9e3d682a71332 0x393a18dc18d0341 0x19d44534145828a)) (q (w 0x78c28e431d90f6 0x118428d41e38a6a 0x1a45cb431f8a62 0x3043838eaf050a) (w 0xc86339884c850b 0x2d4a0c1c1831419 0xcf2192c4651c72 0x342a106c9ad041a)))) (q (q (q (w 0x3b12090c1210ffa 0xc946458f1501e2 0x2e4c2328dbf1952 0x2a4a078c16309ba) (w 0xfd482741638c76 0xc960b982f12262 0x32194c5531039 0x1a4502432b8252)) (q (w 0xcb67c8837080d3 0xab219ac2d5033d 0x3e1a06ec46b01ba 0x1b1c4ed870d0bfe) (w 0x319c43d43398d9a 0x1fe487c880e867f 0xd063d68cb720ea 0xa9403b90ad015d))) (q (q (w 0x172a03bc1e91ca2 0x2ae403b8f551b62 0x2e6c326864f0b8e 0x64c0f488310aee) (w 0x1edc0ff8221155a 0xb1a03bd02b0cf2 0x92411382291212 0x1de03b9022815f)) (q (w 0x25ca163c1ff0f51 0xd0e0f482d51d2e 0x1eb40d789711ab5 0x26c405680c10646) (w 0xd0c74d885d1d7a 0x7a412485771afa 0x1dc8158d7d1b62 0x1e940f482c70aee)))))) (q (q (q (q (q (w 0x28b40d38084868b 0xd1440187f51012 0x1edc0f481ff058e 0x24fc42d40858cf2) (w 0x4cc4b881af0372 0x2148158173026e 0x1de811807703fe 0x21610486e50541)) (q (w 0x265c05885b70f8d 0xf9c030851d0c6a 0x40ac0f488491ca2 0x3b0464441378cf2) (w 0x2c406087c70f5a 0x68409b8cb70c6a 0x2ab403b81e70322 0x69c3fc86792056))) (q (q (w 0x7a40ff880f1086 0x8dc2db81a0826f 0x446425880070722 0x1f1c3d684eb018a) (w 0x2ab405680b10182 0x31640786792056 0x6bc1a08237007d 0x255c15b82670c36)) (q (w 0x3d9c4c286cb0596 0x4dc6be883b018a 0x1fe4421880f034e 0x1dc0ff857703d2) (w 0xfe33c902b155a 0x32243d681531945 0x267438689110596 0x2ab448486f111c6)))) (q (q (q (w 0x1f42062c1e90492 0x147477589970b6e 0x212472883e700c2 0x1a209bc6792056) (w 0xb341998103020a 0x1fac4ce8a0f1256 0x334378806d0cca 0x31409b80af10aa)) (q (w 0x79c0c881a1038a 0x92433c902b00ee 0x6fa034c1e9007e 0x1eb45cd800708ce) (w 0x26c405680c10646 0x40ac7ce81e913a2 0x3452003c1e90492 0x1b41248665055e))) (q (q (w 0xe441d28f82818b 0x15dc3d691190676 0x41633c902b155a 0x19b41c8821d1b31) (w 0x8241658b9b04de 0x1b1c4a389cd0646 0x3140828ca30182 0x7243e8877909d6)) (q (w 0x3a3c0d3806d1dd6 0x15dc0348d7d000e 0x40ac55680770ca6 0x7a401f82490cf2) (w 0xf5c0b440078f4a 0x2944667851f0ff6 0x1f0464485b70f5a 0x24445b883910596))))) (q (q (q (q (w 0xc8c396870d1736 0x1bac0d086f111c6 0x1dc0f381911212 0x92433c902b155a) (w 0x1fd440181a7007e 0x19a2034c1e9000e 0x13ac2e6851b0d2a 0xb4c0d787c112e2)) (q (w 0x26c44b983230596 0x1fd40f48249155a 0x18644598a1e818b 0x69c4888d8b0e1a) (w 0x82c3728306820b 0x35f46d880c4826f 0x200c3fa81a700d2 0x40ac33c803f000e))) (q (q (w 0x1edc03b81e90aee 0x9ac16682b0800f 0x1e0039022807f 0x21e4034c1b90145) (w 0x840b9808f10b6 0x40ac33887bd0147 0x1e0ff8077000e 0x28ac2ee82210c99)) (q (w 0x193410a87a880ef 0x28ac2ee834f03ce 0x40ac811857703d2 0x1dc42f40c58cf2) (w 0x314030806d1ca2 0x19e4815857703d2 0x8fc4a940c58ce2 0x105c1eb90bf085e)))) (q (q (q (w 0x25145dc81e70342 0x7a451585dd1bfa 0x134815902305d6 0x1b40a341698cf2) (w 0x7a40ff80c502d2 0x15dc33c8671009a 0x1da026c0070f42 0x1340ff90230146)) (q (w 0x15dc003902b0cf2 0x1f442ca82ec800f 0x2dc038404d8132 0x34545d887ac80e3) (w 0x21545ec806d095a 0x1f40f389970a1e 0x17745e08cc5128a 0x2ab440181e91456))) (q (q (w 0x3bac3bc804c80ef 0xa6442185d50392 0x13644681e903fe 0x22440ff83431085) (w 0x2152026c88d009a 0x7a4030806d1ca2 0x31403b804c818b 0x7fc421404d9006)) (q (w 0x8fc58c888d0492 0x7a4449818d009a 0xa0475687ac809b 0x238c396870d180a) (w 0x143c48481ff0de2 0x79c14c899707ae 0x17745e0894500fa 0x7a481590231456))))))) (q (q (q (q (q (q (w 0x109203bc7a10cf2 0xf9c1ce85cb085e 0x3d2409c90d8818b 0x40ac0f180cd133e) (w 0x385425a40cd9f6a 0x3340c681af0536 0x227c3ec88e1018a 0xdcc16582d519ee)) (q (w 0x44641c887a906ea 0x267438687ad02b6 0x238c05680b10182 0x8ac4e881ff0de2) (w 0x7a40d39023155a 0x15dc0a986792056 0x3160f486792056 0xa6417685d502e1))) (q (q (w 0x25cc5b886f70f82 0x1c343b781ff0ff2 0x7a40d3822b11c6 0x3e1440040cd900e) (w 0x9cc2ea85210a6a 0x1fe408286f70532 0x1eb40ff87fb1d12 0x334030802b1ca2)) (q (w 0x1dc06288071016 0x19e4338804d03d2 0x1362bb80072056 0x19e4811818d1631) (w 0x7a40ff883080ef 0x8fc0038077018b 0x6ba026c7a5009a 0x6346998a3f0b8e)))) (q (q (q (w 0x408c81581330a3a 0x1e33c804d000e 0x35f2026c0a10945 0x1de2bb902b03fa) (w 0x17744a2824701a9 0x2e42e640a19456 0x79c1a182cd0666 0x2bc4888eb50492)) (q (w 0x7a444688430fd6 0x1c3436686ef13b6 0x9245d640cd8d8e 0x8ac30d83410946) (w 0x7a406681a71dda 0x2840ff8077023e 0x3042bb90232056 0x1b3437786cb0e6e))) (q (q (w 0x1c08087ad1652 0xfc0388eb081ab 0x3a3c75a8249030a 0x1b40338a09196e) (w 0x255c377870d01aa 0x2ca436586cd0d8e 0x1dc08081e90f5a 0x408c81580a103fe)) (q (w 0x8aa01fc577000e 0x1bbc06681a71062 0xfc015815b0d9a 0x1dc08f810103d2) (w 0x408c81580a103fe 0x1e3d08577000e 0x61411380851d69 0x253c0a2402b8492))))) (q (q (q (q (w 0x1c3d2403f8e5a 0x29fc14440078cf2 0x29c0d040718972 0x12a03bc0a504e2) (w 0x176c0924085a14a 0xc6c22940a199ce 0x74c11f8ef91e4a 0x1b3436386ef0e1a)) (q (w 0x284056815d014b 0x2862ee808303d2 0x29e4e680eb06e1 0x2843d680a51945) (w 0x2862ee808303d2 0x2961f681930b9d 0x1c81580a1058d 0x7a46d886790f42))) (q (q (w 0xe441108e008143 0x5443228ea11d0a 0x2db42d28cfb0286 0x177405081131bf6) (w 0x19e40ff81e90106 0x2ab40f040a1800e 0x35613d81e0819b 0x1edc33281e70f3a)) (q (w 0x40ac0f480ad0162 0x196c1de914481d7 0x185c13588d5042e 0x273456b86cb0492) (w 0x7a42bd80eb02ba 0x1f6405680d481d7 0x199477589cd03ce 0x7a4075889f0492)))) (q (q (q (w 0x96c81540d5a056 0x82409b83ba81d7 0x3468a89470072 0x78487080f7015a) (w 0x7243bc80eb11c2 0xb441668a150492 0x15ec06a874305aa 0x40ac0f481ff0b7e)) (q (w 0x40405680cc8073 0x3bac0db81570f92 0x7a401c88ff172e 0x1e84050902b03fe) (w 0x451201cc0070cf2 0x227c32d8659098a 0x2734488861704d6 0x1b2c46a80c11b7a))) (q (q (w 0x33665186c70e1a 0xeec44385d51ce1 0x3454191820906b6 0xb5416682491d6a) (w 0x1c340668fb50e86 0x328c36686c713b6 0x40ac01c87ad0182 0x1e8400381ff0af6)) (q (w 0x7fc3d481e90142 0x29201cc1e91b62 0x4c3ce40a58bca 0x1edc4888b710596) (w 0x2b40ae86c70e1a 0x40ac1848c37024a 0x1c0f480a10f42 0xdf43e740d58072)))))) (q (q (q (q (q (w 0x1f541c8826f0b56 0x8240098b770f92 0xdcc68a82cb0646 0x30440628eeb06ea) (w 0x1b1c81589db0e1a 0x1eb40608ca30d9a 0x1e8433c857b01aa 0xe432981e90142)) (q (w 0x2940d04013800e 0x2962288ce9181e 0x1a1c420893300ed 0x16bc2c8407783fe) (w 0x9c40d083911a9e 0x117425582730496 0x1dc85982610a42 0x30dc09280a50f8e))) (q (q (w 0x7a433d902b0612 0x9c478440a583fe 0x148425c87c704e6 0xb8c7548d4302fa) (w 0x19ec8158c1100ee 0x211c05287ad0182 0x19e40ff80131076 0x7a405087a1000e)) (q (w 0x1e840f48f9d0072 0x38412d85248027 0xe60f4801700f6 0x115411689971cd5) (w 0x9415281ef15a6 0x21460880091dae 0x4f40f4902b0096 0x4c00386790072)))) (q (q (q (w 0x99403987b0804b 0x1c33c83272056 0xe601280130f42 0x7bc0cb808d1841) (w 0xa9407e80fb1d6a 0xc4c00480230036 0x30441658743142a 0x3341f3804b010a)) (q (w 0x94009857b2056 0x328c363870d058e 0x7fc01c87ad0f42 0x6e0f480070cf2) (w 0x6c03080852055 0x4c003867903d2 0x1c03e902a800f 0x408c3d286790026))) (q (q (w 0x4e37481cc800f 0x16426382d907a1 0x289409390688037 0x12ec06540239ca2) (w 0x3444e855c804b 0xe602180511ff6 0x84a011c0430045 0x12e6b98c7f03b2)) (q (w 0xf5c29082bf0fbd 0x1cbc0de8def0a5a 0x75c00340598e9e 0x1ce0c68de4800f) (w 0x91416d833106e1 0x1c343a2817b0482 0x2164be837480ef 0x2367b389891249))))) (q (q (q (q (w 0x216a050c3eb0581 0x408c04780a3023e 0x23e815800703fe 0x1c94034c11f00d1) (w 0x840b981ff10b6 0x28e33880070f7a 0x7fc6ef82f102e9 0x1ef4052c00702e6)) (q (w 0x40ac04786710146 0x216c03488788147 0x1c0108173014a 0x28c1b5808f2046) (w 0x17240d74007a056 0x7cc00387a080d3 0xb8c2618aea800f 0x210483a87c71f72))) (q (q (w 0x43ac747408f8932 0x3ad437587131b32 0x1bf43df40a38492 0x317c16987db0faa) (w 0x7a408981ba814b 0x3a3c74f87c8818b 0x3361cc804c8197 0xad206ac3e70621)) (q (w 0xc8c7f340e19d32 0x20c44e689470596 0x21e406f86391b62 0x1c64047800703d2) (w 0x21e470480d10f5a 0x3e5c0d7408f800e 0x1a7c0c382a90b8a 0x18f42ec82bb05ee)))) (q (q (q (w 0x3ae2e886391342 0x3ac0478e4b1989 0x1c0eb8e0901a2 0x3ee5178a84811f) (w 0x382406880eb011e 0x23e003863903ae 0x2da417980dd00d1 0x29a46df829d01b6)) (q (w 0x5fa034c00708ca 0x1c0f485730746 0x37617286f481a3 0x1c3c38888d513b6) (w 0x3443b982491222 0x18fc2ea85e30722 0x7a435086a30c62 0x3f600387b707fe))) (q (q (w 0x15cc02a82f301b5 0x60417288be820b 0x230c04241138492 0x1a7431886f511b2) (w 0x6e419f81130baa 0x4b407e81138646 0x235438686c70492 0x244438889db0e1e)) (q (w 0x1c3db81050ee6 0x7a443c808f07fe 0x1a6047806901fb 0x2b4065801900e1) (w 0x1e945658d8104b2 0x1c28084651b7e 0x1c64bc81e90492 0x1a8c31885d501b9)))))))) (q (q (q (q (q (q (q (w 0x1b1c12481130d42 0x276c38788d50e1a 0xffc3b989110e22 0x37609681e910f2) (w 0x1c34389894f00e2 0x1a401487731222 0xffc34385bf03d2 0x1c3db8879011e)) (q (w 0x298c23280fc80d3 0x1a400381051cda 0x200c00c885480d3 0x96438b857100d6) (w 0x140423287a5049a 0x1c3406e800703d2 0xa43b982491222 0x16fc00387b700d2))) (q (q (w 0x21e404783ff0d0e 0x391c0ae401983d2 0x128439e86d1050a 0x184c0bf81a30726) (w 0x1c0f485730f42 0x43cc0cf40698f5a 0xbfc4038a09103a 0xffc3b987ff123a)) (q (w 0x197442e406b90f2 0x1cd436887851ece 0x16541c984a10e7a 0x6840d98dc9194e) (w 0x1e8403482ab05c2 0x1c64431806b0ae6 0x1c0f480190f5a 0x6643c808f07fe)))) (q (q (q (w 0x43346028d590b9d 0x1a8c0d0861f0442 0x4b45e083031206 0x1c2ee809d036a) (w 0x1c6014810480d7 0x29a04ec00700d6 0x3d9c03686c70e1a 0x1c10c80f2814f)) (q (w 0x2024177910281bb 0x1f0440087f51d12 0x29c3d540fd8d0e 0x1c6406e87a901fa) (w 0x21e400c809d0f5a 0x23c1ff800703d2 0x9fc0d481fa8033 0x27600385730122))) (q (q (w 0x210c05881a71309 0x3763fc880f1076 0x1db44838e8f0ccd 0x29fc4548a2f0c62) (w 0x1c34363809d0972 0x84488870f11aa 0x6e40ca40fd83d2 0x10bc39485d50d46)) (q (w 0x276c07e85650ad2 0x6a409689110e22 0x843ce80dd000e 0x23c1ff8019013a) (w 0xaec35140fd83d2 0x3f43db85dd04aa 0x23c00381a9025a 0x3743e340fd8032))))) (q (q (q (q (w 0x261487a89cc81bb 0x219c0a08e2900da 0x391c03680ca820b 0x92438689cd12f2) (w 0x43cc19a40cb9222 0x32c504889f103a 0x200c5c288088197 0x37408280cb100e)) (q (w 0x424470140cb87fe 0x17745518b611a0e 0x1eb438c849b0196 0x7a400c809d01fa) (w 0x660eb808f000e 0x20ec3e382e302f9 0x83c002408f9082 0x217c38481b100fe))) (q (q (w 0x1b1c35e87c90422 0x18c033806d11ca 0x24444e6870d0e1e 0x1638c87ad0492) (w 0x328c4e686c700ed 0x21643ea88a1103a 0x1eb40028a091106 0x2e44d740058e32)) (q (w 0x79c104828b13b6 0x3d9c68a89470d9a 0x9242bd800700da 0xb4c408407783d2) (w 0x1dc86f40b98f92 0x7a404780050172 0x1c643d687a10032 0x2e643c800700e2)))) (q (q (q (w 0x194c05c909502bd 0x1c038857303d2 0x1eb4002808e8173 0x16a459e400590f2) (w 0x2d3c0fa838d0342 0x1f22047c57305d6 0x1c5436886c10022 0x58439e806300da)) (q (w 0x1ea40478457093e 0x2e41ff8863000a 0x1e8400c81e910f2 0x1c03887190f5a) (w 0xe242d58c32800b 0x464008c02d0486 0x1c048857303d2 0x227c0b5881c8033))) (q (q (w 0x3d9c4e686cb0492 0x23e00381e900da 0x217405cc2511221 0x1ea404788591022) (w 0x32e00387a103d2 0x16a45ba81870341 0x1c6c0a78b3d0722 0xffc24d80cb05d6)) (q (w 0x1c6400280910032 0x1c0f4857300e2 0x26c0fe8ee8800b 0x73200cc4651b7e) (w 0xadc37382e70006 0x18d410389570daa 0x241c0d38e910d96 0x37416b90ed059e)))))) (q (q (q (q (q (w 0x20ec3e38cb71086 0x7a400387f9101e 0x1e9474c89848007 0x143d581e921de) (w 0x140018f610f42 0xe0eb849b0b7e 0x3c6a002c0651701 0x1a64761407185be)) (q (w 0x37631c814c8137 0x1eac036869919fd 0x7a400187a90f4a 0xe0eb87a10f3a) (w 0x213415982cb01b9 0x9d4339870704ce 0x210413b874f002a 0x176207ec8450f8e))) (q (q (w 0x18e44978c2f150a 0x16b459e4105800e 0x6442c781a10716 0x2a72089c5730522) (w 0x366443f8887117e 0x49600381e9102e 0x1f3c40b804f0135 0x860f48021000e)) (q (w 0x89a027cf2d0565 0x3ec07541279d32 0x29d207dc0070c72 0x446c4e4413384ce) (w 0x1c151811c8273 0x225409984c8823b 0x7cc0014133802a 0x129465f8e0a8007)))) (q (q (q (w 0x74234821f115a 0x7940f481d7039e 0x3b120a0c00702da 0x5044a18205008a) (w 0x41a022c00703ae 0x424a083c65b1cee 0xe4434e8927073a 0x741108ee30aa2)) (q (w 0x41c318862b1afe 0x14a40eb81e5067e 0x1840bb4141800e 0x17142e482290d46) (w 0x5040dc81af03ce 0x50600381e503d2 0x1843ec892d1041 0x7468b876d020e))) (q (q (w 0x18a4317839d0c62 0x75c0f481cf1f7e 0x562083c0070a52 0x50408087a121de) (w 0x1140eb87b7020e 0x36c4568a10820f 0x189435082971bd2 0x1c11781d70c42)) (q (w 0x17543ac809881b7 0x8140fb80db0b9a 0x1c3447186c7020e 0x73c387812511aa) (w 0x11486b871113b6 0x1c3db824903ae 0x1141ff87a903d2 0xe4204cc00303ae))))) (q (q (q (q (w 0x79c7718a7f012e 0x4c404980610452 0x1354762409383d2 0x238c049845f0a52) (w 0x1ea412489110e1a 0x1edc02283ff0132 0x1c00181d703d2 0x5844888806808b)) (q (w 0x10ac6cd80610596 0x16c1e483cf0e2a 0x127c00484f70e7a 0x7a422b813b0906) (w 0x1c0eb87190f5a 0x29f402040098972 0x244a182050afa 0x1744075811b13a6))) (q (q (w 0xc00381d71c12 0x5fa004c0450f52 0x3efc1cf8bfb1f7a 0x15cc5f28b7505c2) (w 0x10600381d703d2 0x140c0d388f110e5 0x156c22b82b50a42 0x23544a7849f0652)) (q (w 0x1c3c38989790e6a 0x284a02dc7ad0e1a 0x43cc384805121e2 0x20743ea889f111a) (w 0x435c488823f100e 0x1c643d687ff00b6 0xeb40e1405b90c6 0x284170819b0342)))) (q (q (q (w 0x1c2b980410556 0x241ff805a8083 0x1040eb81e90f52 0x452004c0450006) (w 0x211c421884b034e 0x1bea02dc7c7101e 0x11e44e6807f1e42 0x21440187d1093e)) (q (w 0xad474d81a72082 0x235435e83290566 0x1c3c36389790e6a 0x1c6412489110e1a) (w 0x1fe3d683ff00b6 0x11400480fb0f6e 0xc02081d703d2 0x15f41108ee48013))) (q (q (w 0x11600385dd083a 0x24d40c7801d1b11 0x14a200ec5dd14f6 0x28643b88085840a) (w 0x1c022801d0886 0x1c2441f401d8082 0x1163fc87c71082 0x1fd440081891011)) (q (w 0x1c243d740938bba 0x24c3ce87b10133 0x2861ff87ad008a 0x2848839091149d) (w 0x2cc00e813d1546 0xc0eb80410012 0x5bc6234009800e 0x3e92050c00700f6))))))) (q (q (q (q (q (q (w 0x2ce3fc884104d2 0x10ac1568bcf0019 0x10bc2908b7d03da 0x1c4c4a7855f0ab6) (w 0x339405989110042 0x12e41d481e90f6e 0xc0eb83ff00f2 0xba47d24021800e)) (q (w 0x2400180a10042 0x8146234021800e 0x18e46c88fa48143 0x1c00480210aea) (w 0x13443c6865c81d7 0x212c058803b0b2e 0x1f1c40788411086 0x75c1ff81e90ff2))) (q (q (w 0x400c27f40fb800e 0x99c3d2846512f2 0x24440008fa50e1a 0x75c1ff81e901f6) (w 0xb1476240fb800e 0x47d284650a6a 0x15d45f180eb01f6 0xc0eb87b70042)) (q (w 0xa010c0070012 0x202059c0070166 0x36c0004081800e 0x20440482830646) (w 0x1e9405a81e90096 0x119457a80ad03ae 0x21453e404b800e 0x2dea040c0071432)))) (q (q (q (w 0x2467280b30096 0x2040eb80b507fe 0x12e001802100f2 0x32cc803815507e5) (w 0x2044b381ed0096 0x240f480790752 0xb0a025c0210006 0xe0419e8c6b094a)) (q (w 0x2f8c50c8415110a 0x2f0c0cd4081800e 0x10c2328ca90332 0xbcc50c808101d2) (w 0x84025857517c6 0x860048003000e 0x36947258ef312c1 0x37417b81d50c7a))) (q (q (w 0x1c039800303ae 0x2a1405081da8097 0x1eb4329804b0a86 0x12e00480070042) (w 0x1f8c22b811f118d 0x20fc177805d1b6a 0x203c420884b0e12 0x1a1c0eb87f90f8e)) (q (w 0x14e448883d480bb 0x253c386842b0a42 0x1c144bc80610a36 0xacc56b83ad0202) (w 0x99c0cd862506f2 0x10c0f48007002a 0x205c14a88208103 0x1c0f487c3103a))))) (q (q (q (q (w 0x1f0404d8806810b 0x10ac2d788f88167 0xeb46c6858b11f6 0x5402180810336) (w 0x2cc0998081800e 0x1eb4431805d010a 0xffc00481e90e32 0xc0eb80210096)) (q (w 0xab4559405d800e 0x36945be81ed0856 0xbe427d838b073e 0x17475b89c31966) (w 0xc00381e90096 0x1ec2025c0210012 0xbdc31e84b91662 0x2a5c29a8bed05f6))) (q (q (w 0x8bc09d820d12da 0x1cc31c89ad067a 0x242ba87190f5a 0x1c00181d70096) (w 0xa4c613405d8042 0x9041228db508f2 0xcb426382ef0036 0x1f5444f90f314a6)) (q (w 0x16c03f8807103a 0x7a4025805d07fe 0x75c01087ad0d0e 0x10bc663401b800e) (w 0xa3c15480fd0342 0x4140eb87ad101e 0xc77d86391dba 0x2e6c480404b800e)))) (q (q (q (w 0x18408083930646 0x5740ac84a106e2 0x25e44ce873b0e1a 0x1e9202dc4b90e0a) (w 0xb2c0eb805b01f2 0x1eb402586391dba 0x12e00384b90006 0x120c6f082051285)) (q (w 0x12c67a84f717fe 0x221408285a50f42 0x75c01087190012 0xc00d8007082a) (w 0x359c0fc8ea48097 0x25b202dc0070722 0x265c02d85e904fa 0x132404c86b880bb))) (q (q (w 0x2054384881680ff 0x1fc3d040858f86 0x2427c801f00ba 0x84025801b0f5a) (w 0x50a00fc00303ae 0x1761cf89d918ca 0x120c35082050c55 0xc0c02e84fb1d8e)) (q (w 0x7c75b8cb305f2 0x2400381e90096 0x7e00d80030042 0x37417b8a19198d) (w 0x221408282911a56 0x1c001841503ae 0x7c2ba801b0042 0x9c522404b8012)))))) (q (q (q (q (q (w 0x9d40d0819b0b6a 0x1e940038083002a 0x28645b9804303ae 0x15d400d87ad04fe) (w 0x1c001801f0012 0x9e025802109f2 0x1263b5874f0091 0x3f5c35c82670076)) (q (w 0x1c00a8fdb04f2 0x1143d0808503d2 0x1c643d68863004e 0x12c010801f0012) (w 0x2a4180402783ae 0x10240dc811f15b2 0x320418182ad032a 0x441c0108d0b0a6a))) (q (q (w 0x1c00480271d6e 0x3e9400d801f0006 0x572004c49b0012 0x20fc42680b10296) (w 0x1fe43e3880f1082 0x7e86a8c588037 0x39c77587cf0f9a 0x1ec00581df03d2)) (q (w 0x12e400b8061000e 0x7c411402180f2 0x7a40108815102e 0x1ec00581df03ae) (w 0x12e400b8061000e 0x1da45b8401f80f2 0x1f043fa8e0f1002 0x12e400d8249003e)))) (q (q (q (w 0x1e43db800b00c2 0x7a40ef807b002e 0x24003800303ae 0x5e2b9823a8017) (w 0x6e0f4809b1f5d 0x19a4336863b1c39 0x6c684401f800e 0x75c010c7a50037)) (q (w 0x1c6400480170f52 0x1c00181d70016 0x2112005c0090f2a 0x11600480278642) (w 0x2cc428d8cad1689 0x7e4310862504ae 0x1eb406280151eae 0x7a407f824f016a))) (q (q (w 0x3fc684800703ae 0x32025c00703d2 0x2a2c65d82ad163e 0x3fc12785a5088a) (w 0x10c00381d703d2 0x2405a87190096 0x3d1c00181d70016 0xc0f4800b01fe)) (q (w 0x2c72005c009000e 0x40445c404b88ca 0x7a41648c6f014a 0xf9c136800d1dae) (w 0x2a9202ec043000e 0x18441889d11dd6 0xc0f4805d21a2 0x1c643d487a500bb))))) (q (q (q (q (w 0x10c136800d0096 0x2400381d707ce 0x200a03cc0030016 0x1f043fa88070406) (w 0x12c38c87a900f2 0x75c1f3826d001a 0x7a40018043000e 0x22b473d40798016)) (q (w 0xeac5e783db084e 0x32a46f4819b186e 0x1c0eb846505e6 0x84022407b8086) (w 0x1e42ba807b0e32 0x2c004800303ae 0x2c3c136810a8043 0x116003804307ce))) (q (q (w 0x15d408c807b0291 0xc0038021008a 0x243ca800b0012 0x1c08880028017) (w 0x8c136847a8043 0x10c003857307ce 0x10bc88a87b08047 0x354411f89e71dc2)) (q (w 0x33fc1d690d700c2 0x99c0cd870f0e8e 0x342400a84c702d6 0x1c0eb801b226a) (w 0x1eb438c80231eb6 0xffc00480430042 0x1ea400181d70016 0x863d080090f2a)))) (q (q (q (w 0xf9c06a804b0019 0xc011c0070086 0x3d1a025c0090f2a 0x2402585750632) (w 0x1c0eb800b0042 0x1cdc263808a8097 0x69474d824111aa 0x36f40cf89cd0d96)) (q (w 0x218c4c540799946 0x289466d81010726 0x1ee1f387ad1ca2 0x1840cf80791549) (w 0xffc0f4805d00f6 0x1e9400181d70f5a 0x84004879503ae 0x75c005804b0e32))) (q (q (w 0x3bc215405d8f52 0x1c141c98f57129e 0x1845ac804f00ea 0x5403c84c704ce) (w 0x7a400d91351a12 0x1c6402e8f5b03ae 0xffc004804b0f5a 0x75c00580210f52)) (q (w 0x2a0c00640038006 0x126c00187a08013 0x1b4130400383e6 0x200c42a887f0017) (w 0x3340f4401583d2 0x8644588928037 0x109c165806115ad 0x99c311850f0cd2))))))))) (q (q (q (q (q (q (q (q (w 0x3a6c0288d988097 0x1b1c3a2803880bb 0x7fc0014039823e 0x3a2c2028b9e8007) (w 0xc2728433025e 0x1e600385730232 0x1e411e80170021 0x75c0f48e090232)) (q (w 0x66a008c0070ae6 0x11946548029053a 0x3fea03cc0070ae6 0x2e5c6a18ea90982) (w 0x7a40658743133e 0x7e45ba407b8f42 0x1dc425407f9562 0x1d0c4cf8b970982))) (q (q (w 0x1eb43d080cb00d2 0x38f41c2878080d3 0x266440e8e471022 0x1a406088171042) (w 0x7640d988df0726 0xaac02d8bfb0342 0x7a402082e115f2 0x1eb400385730f42)) (q (w 0x924146405b80f2 0x205c4118999103a 0x1ec060880f0fbe 0x1e840f4805b002e) (w 0x1a603c87ad000e 0x7a438d814f0721 0x1ee003857300fe 0x3d544e886f31ed9)))) (q (q (q (w 0x68c2ca8db11062 0xe441d38bfb11be 0x6ac1f683e1001a 0x5c5ef811f08d6) (w 0x1fc03d805b00d2 0x15cc00880790f5a 0x1c0f481d70f42 0xaec2f2857c80b7)) (q (w 0x1c75d863d1592 0x1c0c580698006 0xa74607407f8006 0xc27284651556) (w 0xe340b14085800e 0x70445a8a1e8117 0x3045d88e89100e 0x220c12489d08133))) (q (q (w 0x20044208d9911ca 0x20ec4858ea88137 0x27340368e8e814b 0x234450f40a99f26) (w 0x28245d6888d1946 0xa3442f40b1900e 0x2946a182490fca 0x10dc7a58eb48167)) (q (w 0x92436383390e1a 0x3d2c2eb8180816b 0x165405a8f6710be 0xb2c16882cd0cda) (w 0x92425f84bb0152 0xd2a052c0a50166 0x1f740e090c30a5a 0x1b6a052c0a51016))))) (q (q (q (q (w 0x67c4e88571059a 0x211c50490f30162 0x1c04d80a5100e 0x19470b40a583d2) (w 0x1fec8618b810492 0x2643fc8801100e 0x3045d880bb0186 0x1d2a032c00703d2)) (q (w 0x2cc408080f50166 0x29425c84eb07c2 0xc0f480650136 0x1fc04287ad0b7e) (w 0x14b486c406580b6 0x205c411881d1022 0x1943fa880f0fbe 0x982032c07f03d2))) (q (q (w 0x32dc41d834108ae 0x276c2ff409983d2 0x29618b84370d9a 0x1a3434781370145) (w 0xec03187790bf6 0x3a3c42a885f13a2 0xb343368595014a 0x92405482cb05a2)) (q (w 0x1c2df81e90132 0x28e02d87ad00fe 0x37aa01fc03f0ebd 0x16543aa866d1616) (w 0xfc7a68e530ae2 0x202c40187fb072a 0x16fc04d80a30ff2 0x1eb40f480070a02)))) (q (q (q (w 0x28e02d807f010a 0xfc70b80051e99 0x20043fd90c30492 0x2ec405d80c30ff2) (w 0x16fc00380a30182 0x1eb402d81e90a02 0xb3463d4005810a 0x3af44c28571040e)) (q (w 0x30465181a50c6a 0x282442c90f30162 0x7a40038807108e 0x28e29f830c807f) (w 0x1eb42df8005007d 0x28c275805b010a 0x162002c00300ca 0x207472388111dee))) (q (q (w 0x1fd440788171046 0x1603f81e9000a 0x1b342e789db00dd 0xf9c071812b03fa) (w 0x7a441887b10f42 0x2c6c21780850f5a 0x1c1368043001a 0x1e943db800507ce)) (q (w 0x16614e800c800b 0x1cf43b089570099 0x41d4651803b0d96 0x7a465b883b1086) (w 0x2b6a026c0c1000e 0x30fc2968db9004a 0x1d1400d88930fd6 0x255c39b8a6b0e1a)))))) (q (q (q (q (q (w 0xe5418b86cb0d8e 0x1143d580c103d2 0x1eaa012c0850f5a 0x4fc1658e99130a) (w 0xc00381e90146 0x2143d680c1008a 0x1cfc1dc823080cb 0x1cf487c84a1199a)) (q (w 0xec1cc8afd0e5e 0x21fc4728853066e 0x19401287e91112 0x1c0f480c1009a) (w 0x114329800301ca 0x1fc3d080850f5a 0x1e9402d81d7000a 0x303c555400583ae))) (q (q (w 0x1c232829d0006 0x56c2ad88e4804b 0x1c54368894f0382 0xe4c50f87610ebe) (w 0x342b780cf096e 0x28cc29081010246 0xf840518b4d1596 0x9425c88e109c6)) (q (w 0x1edc063829d002a 0x14001800708ca 0x3af200ac05b03d2 0x2a45cb82d51d36) (w 0x30404d80990492 0x2002012c7ad03d2 0x1eb401f8025010e 0x14042df8007002a)))) (q (q (q (w 0x563d2800500b6 0x1bbc38682cd0055 0x40436686c72176 0x38c095884b113e) (w 0x3042df81e900a2 0xa4c0318088804b 0x362c85d897b001e 0x22fc006832d033e)) (q (w 0x21044cf88871106 0x7a4060805d004a 0x1c1f3826d0086 0x2e12012c0230f5a) (w 0x200c40388090982 0x1463fc86f71002 0x165c467842f1635 0x266440e8819001a))) (q (q (w 0x9440788171042 0x9b401187ad00a2 0x7a400a83e70086 0x56002805b000e) (w 0x360406784d90031 0x1194063829d001a 0x210a00cc003000e 0x9641d884b011a)) (q (w 0x3ec405480570cb5 0x224416a84c107c6 0x1b2c46a806d072a 0x1282028c0c11ece) (w 0xe64729898507ba 0x225c2188051034e 0x1cdc53582a708ae 0x7a40368f670d96))))) (q (q (q (q (w 0x395a028c7ad0182 0x196c2508b190d16 0x8fc191873d0f1a 0x2a4196803b0982) (w 0x2e5c747885510ba 0x1c0f4802500a2 0x643d680c10bea 0x14602d8005002a)) (q (w 0x267c6cc898510a5 0x1eb40f480c100a2 0x16c00280150032 0x1a44069829e80a3) (w 0x202404984c11016 0x1443fc86f71002 0x1400a80190f5a 0x1a2c129401980b6))) (q (q (w 0x1a442ad913f0e9e 0x6600c87a480a3 0x9b407180390255 0x1ec4060800707ce) (w 0x1e8401187ad00fa 0x1e9400280150032 0xcc594400583ae 0x7a43638979002b)) (q (w 0x14200cc0c1000e 0xf941c440238982 0xbcc6748391001a 0xc2728bd70052) (w 0x90a019c0070ae6 0x44c0168b431c3a 0xbc31d803303d2 0xb60038e090ae6)))) (q (q (q (w 0x18bc22b90f91b81 0x10940fb80610726 0x101c2068b430402 0xb45188f6f0722) (w 0xbc31d80330f5a 0x143d085731c12 0x269404d402d800e 0xfc02680c10492)) (q (w 0xc8c3d287ad03d2 0x178c06f85210afa 0x1394275811b006a 0x1c0f480690972) (w 0xb601685bf0006 0xb601680050f29 0x15cc01482f30019 0x267400a402f800e))) (q (q (w 0x7a437686f112ae 0xac00ac0c1000e 0x274416680190e1a 0x141417a40339f26) (w 0x7a402a80ad1d52 0x13046a14035800e 0x20ec01a87ad0182 0x203c3d081e9196e)) (q (w 0xd4020867e806b 0x2104423884b107e 0x2d0a01ac02d000a 0x34400683910326) (w 0x15cc01482f317c6 0xb5403b4039800e 0x1e8406080cb172e 0x13601c87ad0082))))))) (q (q (q (q (q (q (w 0x266471e817903a1 0x205c40888151c8e 0x1e8400281e9009a 0xe40208687006a) (w 0x304065404d805a 0x1eb4026881d0e86 0x1e8401680410072 0x7741eb89ba8073)) (q (w 0x2b40bf82c10726 0x1540e78029005e 0xa6003857303d2 0x7a418e82d50171) (w 0xa43d680c1000e 0xb43d080350072 0x1401c8dc1000a 0xa600280391f66))) (q (q (w 0x1d3c6da85032225 0x3af442e402f8e7a 0x3a3c15a40359d36 0x2734386806d12f2) (w 0x92401a82d51222 0x1c344bc80e0806b 0x7a43dd82d51222 0x436439790d28073)) (q (w 0x21740368437222e 0x136124888710f6 0x7a4428806d0685 0x3a3c28390d880a3) (w 0x1561248973036e 0x1540318f210025 0x2bc172820b00a2 0x1c44471812513b6)))) (q (q (q (w 0xb54488870d0e1e 0x4e0f48249009a 0x44140188061021d 0x160c2bf83930b32) (w 0x1bb43788a6b133a 0x224474d887b1212 0x238c0934031882a 0xc416a89110e1a)) (q (w 0x5942b78ee303ce 0x2b405b8013017a 0x16fc00180070072 0x924014802d000a) (w 0x221a009c1e90f52 0x9244488e9b0066 0x444a018c0c103d2 0x2ca443f88730a0e))) (q (q (w 0x1c4c3638019129e 0xb5448889cd0e1a 0x4c3d680c10062 0xb401480050b7e) (w 0x1e940f487a90492 0xc62cb825c8027 0x200c4048911034e 0x4c3fc87f50dee)) (q (w 0x7a4014802d000e 0x286c0188af08027 0x7a418e82d51222 0x4c6e0867f000e) (w 0x1401680290f6e 0x22b4866401383ae 0x15f45a380690576 0x3ca014c5dd000e))))) (q (q (q (q (w 0xbf2016c0070082 0x1ac3d68dc70182 0x20fc40780291076 0x7a40028013005a) (w 0x130401d802e8063 0xc400e87ad0182 0x21044258843107e 0xb400381e9101e)) (q (w 0xbe0098029000a 0x2174060839905f9 0x7a4410889110f6 0xb4014806b0f5a) (w 0x1c4c0d688528063 0x30416a80ed014e 0x1eb401887a50bba 0xa401681e900d6))) (q (q (w 0x3abc04a8d988063 0x1c343898979129e 0x1e942ee82d501da 0xc400e87ad0f76) (w 0x1401681e9005e 0x1aa017c0130052 0x1bdc04987ad003a 0xa4016802f0ff2)) (q (w 0x143ca8013000a 0x44048400583ae 0x4c47114011800e 0x20c44e880611b62) (w 0x13c400381e90116 0x4e00280030022 0xb2c0f38ee9027d 0x1146d8819f0c6a)))) (q (q (q (w 0x3043d981a70026 0xc008800703d2 0x2143d687a5000a 0x13c403487948023) (w 0x263c00d40138006 0xec3b0873d1ece 0x6e00381e90182 0x4600280110025)) (q (w 0x2752009c0410139 0x7a42ee82550286 0xfa014c013000e 0xb606081e9006a) (w 0x14d400380d90079 0xb43d2402f8026 0x4c3d48029005e 0x6a429a87ad04e2))) (q (q (w 0x4400285bf000e 0x2e5c03b87428027 0x4406080cb05aa 0x1ec00b87a90f4a) (w 0x4c00380790f5a 0x5e2308b628027 0x137c23280f700b1 0xbe00180071d66)) (q (w 0x1ecc0d383350f75 0xc63d281e91b62 0x9b400b81310215 0x1eb401883e70086) (w 0x1c00987a9005e 0xa2009c011000a 0x187c33040178106 0x249c2278b2b145e)))))) (q (q (q (q (q (w 0x1edc1198035015a 0x137c0968c6d0aca 0xc003809103d2 0x1eb400b802c8053) (w 0x4c04885bf0052 0x1ea40088005000e 0xb540368972802f 0x1edc50d831d03ba)) (q (w 0x7a426f812d18da 0xcd2014c003000e 0x286c18e81dd00da 0x7a400b80290f5a) (w 0x1400380130122 0x5e3d287a90022 0x25ac01c825f1e05 0x137c00e80970f6e))) (q (q (w 0x3a6a00ec003000e 0x27344e8802985aa 0x1ee4084879e805b 0x1eb406087af1d32) (w 0xc0f483d3003a 0x5c3ca80070122 0x1400880130f52 0x160eb87a10f4a)) (q (w 0x385c3d94011923e 0x237c3d58daf1062 0x8e41e583c1085e 0xc7c57683e70722) (w 0x14dc08f80a3057e 0x1e94111817303d2 0xc0eb8011174a 0x4e00380052262)))) (q (q (q (w 0x4c001830f0f29 0x1489881730022 0x3edc29e86e0800b 0x1cc04f863909d6) (w 0x12a008c003000e 0x31da009c9b90796 0x2ac19e8ac909e6 0x5e00382910006)) (q (w 0xeea005c00b03d1 0xb3410485c10ef2 0x36f44a38d150392 0xdd200ec2490182) (w 0x44813402f946e 0x2d1456584ea8023 0xc310862503f2 0x440628001000e))) (q (q (w 0xb2c0368dbc8023 0x7a40508d1d0f56 0x1c4d682670006 0xe8400940318aea) (w 0x25b40cd84f3152e 0x18e400180430192 0x35c3d68031000e 0x26b419e820d1b22)) (q (w 0x4e2ba80070c72 0x71c14384050aa9 0xc7518465001a 0xc618280070232) (w 0x19cc59481030571 0x267475a8eb103d6 0x1c1438689090056 0xadc0338019002a))))) (q (q (q (q (w 0xc43d680c113a2 0x9246c582d1059a 0x847d78267034e 0x4c0f485750002) (w 0x26ec42b40338022 0x2b2c1c983d700be 0x1394232896f14d2 0x15d408c81e90006)) (q (w 0x19cc15c4035800e 0x24240158eb503d6 0xb3400c80150e1a 0x9246c589d105a2) (w 0x847d78267034e 0x1eb400cc1e90002 0x4d408f80d7006a 0x4400380130066))) (q (q (w 0x24a46d385f08027 0x25bc01881171596 0xc75184e508ca 0x1c2ba81190a02) (w 0x8400d88568057 0x5c01587ad0292 0x442ba81190026 0x1e9400280070f52)) (q (w 0x4e0028fa48023 0x2e5a008c7a10022 0x2c017819b0086 0x119412480ad019e) (w 0x1c0f487b7006e 0x72005c2670006 0x283416a8b9700da 0x41338249005e)))) (q (q (q (w 0x1d0c04740178182 0x7a42bd801710b2 0x3dcc04040178182 0x2c3d680c1002e) (w 0x98c01740178002 0x5c441899f0492 0x1c0f4800104ce 0x140088fa50f52)) (q (w 0x2c7ab40178f4a 0xba005c0270002 0x3ebc16a82670492 0x30400ed1350002) (w 0x7a4013800b0f5a 0x1400b87a51e8e 0x2fc6a3400b8022 0x11940fc82052232))) (q (q (w 0xb747344017800e 0x68c2c8858d0726 0x1b344ab872b056e 0xae1338f670d96) (w 0x892018cb971575 0xac0188d451432 0x35c5cd85a90f5a 0x7e410281a1002e)) (q (w 0x7a4000827504ce 0x440418007000a 0x1e940028fa50016 0x4a46d3802a8017) (w 0x33c134800d10ae 0xc0f48037015a 0x5e1828001000e 0x4452015c1832269)))))))) (q (q (q (q (w 0x1d1c1c9885713fa 0x5ac027806100da 0x304260802b1b7a 0x3d5c13380170f5a) (w 0x1c0f491350002 0x1e940058011000a 0x2e002800b1e8e 0x6fa00bc9931ecd)) (q (w 0xc605680d7033a 0x1c23281e9002e 0x303c004403384ce 0x69c019883b0086) (w 0x119400181e91086 0xa456b4009800e 0x2b5a00bc06d002e 0x7a400b8b971b62))) (q (q (w 0x15d40038ca904ce 0x2f8c2328031000a 0x142ba80071952 0x2f8c1798ca90012) (w 0x140088575000e 0x11c0cd40098016 0x119465480090086 0x2c2ba8003000e)) (q (w 0x39f45944009800a 0x1c14297871f133a 0x3c23b839707f6 0x12848899115056e) (w 0x1d3c133800d1b6a 0x418280430e7a 0x9426081a70076 0x7a4420884b1086)))) (q (q (w 0x960608501000e 0x214c01d84c10091 0x5c42a8e8f10ba 0x1c0f4800104ce) (w 0x40c0f840298182 0x89c5948eb50572 0x544ce870d021a 0xb44166870512f2)) (w 0x9246c582b7005a 0x224444c889f1d36 0x413380c103d2 0x2b)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1917106),(1,152),(2,15772156062),(3,115),(4,42041379168731906508928175491369926687),(5,69823731088881051335131167),(8,9187487460589219069984),(9,14631305374),(10,22655951786595333341516910591691127755655694508038),(11,337598326982043934124898638058785100521494),(12,343044507442832844616365773696481729150998),(13,3800421135786149412895),(14,5111781310923889041319519345442838),(15,1121523315305447608),(16,138554170458214),(17,37783396411919996394340384),(18,2765610947133083948795550326122811370951147551),(19,138554170146880),(20,2821381866606693783937057190301662718550343711),(21,9298276034512947716151),(22,337598326982009268781225830438437768052750),(23,19647110851799450076315670),(33,14698537099),(41,9187519003931036016754),(47,968390482010407065),(56,76472675644406113468825714),(58,623996742093032377857737351310),(65,139104395567159),(120,338959457342515235580444682085039418327154),(140,1121520566727778418),(142,1040455223679312026),(144,75264524655622965872517327),(148,14698111115),(152,123709286916303),(156,1135035759427330109),(179,215421214094086426220741001247),(194,11806425149669825126432),(205,98415552807026),(229,936857584747798543),(235,183),(244,46),(249,159),(255,193),(269,9187564043226246914162),(273,704545),(282,11806997106822836772896),(314,1917109),(319,1139534965237260402),(350,8302021235847640359001),(376,123709756276893),(386,1917075),(389,123709756686493),(391,1139534411521564825),(394,1135034114791653490),(396,623996741834741925980799418482),(402,75264487721596369995972641),(405,120406926311558),(410,299607786041963093164753674254),(445,7140034650688970015761707878244384),(557,36573843362474465589395478),(560,120410819158130),(785,134704335839346),(887,3481903),(925,3514711),(941,26297162157928486757777430),(1048,131954280636463),(1067,138554170261582),(1156,11142297321521979711530),(1161,26296202859679909463449626),(1167,123158188507169),(1191,3514721),(1212,3383607),(1230,3514655),(1292,132505379938511),(1452,11437373169657520209951),(1465,76473708761179823500034248),(1480,120960977158227),(1481,9187491979034468393074),(1490,132506251927705),(1652,1121523315305160857),(1671,9298212981920081043527),(1733,279794095989347741577211330592),(1754,12617969311018801094687),(1873,9187464955233519591538),(1881,8302021239695461113970),(1903,1121530462734844057),(1955,16913350874),(1963,138554170409056),(1965,138554170064950),(1979,1013430876934611147),(2001,40805194249438530522906642),(2002,1917146),(2007,138554573144176),(2032,138554169868318),(2200,105563720744993),(2202,138555110015096)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x253c6da837b1721 0x1c1408082490e76 0x13045ac8913005e 0x1a1c0f4801505aa) (w 0x5600082670182 0x183c0e5823f0059 0x28645b985b50742 0x54041827f0342)) (q (w 0x413a819b001e 0x3040f48575000e 0x9401487b10086 0x2c00280090f5a) (w 0x263d286870022 0x3d5c01580230f79 0x1eb47ad8027226a 0x15d400380090632))) (q (q (w 0x4c008800b000a 0x2648f81d70f42 0x4003853500e1 0x3e940048005060a) (w 0x3ddc28b400b800a 0x3b7c00f86230a66 0x86c418802f0596 0x33a43d681a10182)) (q (w 0xc0f484f100a6 0xcaa007c00704ce 0xc003811d1d66 0x4e2008cf47060a) (w 0x3040b3801d174a 0x3c01580110f5a 0x9d4004800303d2 0x3d6c7a3800104ce)))) (q (q (q (w 0x3e002800b004e 0x17c006812901e1 0xc140018b931d46 0x1c2ba8f470232) (w 0xcbc0818fa28023 0x5643da8235030a 0x64418800d1212 0x1bbc4ce870d1f5e)) (q (w 0x1c144bc81210086 0x6c15b88570e06 0x2400887ad0182 0x3d1c0008267060a) (w 0x3c01081a7004e 0x7a4002800b1eb6 0x18403a8856801b 0x3ebc0608335002e))) (q (q (w 0xac18c8d8b0f5a 0x840d3800d226a 0x3d6c013800f0aea 0x1c0f4800b1e8e) (w 0x1400082670012 0x5cc178400b8f42 0xc54004800b2262 0x1c8988173061e)) (q (w 0x3600580090006 0x343c22d81310579 0x115c230875b0b2e 0xc2c0d3802b226a) (w 0x3d1c0108267064a 0x140f480011f5e 0x1c898830f174a 0x304001800902e6))))) (w 0x3400582230f4a 0x5cc898830f1fc2 0x2400280030016 0xff81f303ae))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h8 h59 h61 h72 h95
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3972,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1072 u81 81),(R u34 Z1922 34),Z2897⟩,⟨⟨(R u1 Z414 1),Z4136,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1285 u81 81),(R u34 Z2137 34),(R u63 (R u61 Z3139 61) 63)⟩,⟨Z618,Z1447,Z2276,Z3575⟩,⟨Z789,Z1649,(R (R Z2619 u55 55) u59 59),Z3849⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4048,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1126,Z1988,Z2947⟩,⟨⟨Z472,Z4164,Z472,Z472⟩,(R u82 Z1328 82),(R (R Z2195 u47 47) u59 59),(R (R Z3226 u125 125) u128 128)⟩,⟨Z657,(R Z1498 u125 125),Z2329,Z3651⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1779,(R Z2671 u50 50),(R (R Z3897 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4070,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1184,Z2042,Z2998⟩,⟨Z531,(R u95 Z1378 95),Z2229,Z3439⟩,⟨Z704,Z1535,Z2365,Z3745⟩,⟨(R Z967 u81 81),(R u98 Z1826 98),(R u61 Z2709 61),Z3919⟩⟩,⟨⟨⟨Z300,Z4114,Z300,Z300⟩,(R Z1232 u72 72),Z2096,Z3112⟩,⟨Z563,Z1413,Z2257,Z3500⟩,⟨(R u95 Z753 95),(R u127 (R u95 Z1595 95) 127),Z2476,Z3792⟩,⟨(R u82 Z1011 82),Z1886,Z2783,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3979,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1081 18),(R u98 Z1938 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4140,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1297 18),(R u98 Z2152 98),(R u61 Z3183 61)⟩,⟨Z622,(R u61 Z1465 61),(R u61 Z2293 61),Z3602⟩,⟨Z807,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2636,Z3861⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4054,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1153 u31 31) u55 55),(R (R Z2008 u111 111) u119 119),(R (R Z2960 u123 123) u125 125)⟩,⟨(R Z509 u66 66),(R u82 Z1334 82),Z2205,Z3318⟩,⟨Z664,Z1503,Z2342,Z3683⟩,⟨(R Z938 u17 17),Z1789,Z2680,(R (R Z3903 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4076,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1191,Z2054,Z3010⟩,⟨Z543,(R Z1391 u123 123),Z2235,Z3462⟩,⟨Z720,Z1540,Z2370,Z3761⟩,⟨(R u18 Z972 18),(R u98 Z1836 98),Z2745,Z3928⟩⟩,⟨⟨⟨Z318,Z4120,Z318,Z318⟩,Z1236,Z2106,(R (R Z3120 u123 123) u128 128)⟩,⟨Z590,Z1432,Z2262,Z3524⟩,⟨Z761,(R u95 Z1600 95),(R (R Z2484 u111 111) u128 128),Z3800⟩,⟨Z1025,Z1893,Z2793,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4038,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1094 18),(R u98 Z1949 98),(R Z2911 u128 128)⟩,⟨⟨(R u65 Z441 65),Z4156,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1305 18),(R u98 Z2160 98),(R u61 Z3187 61)⟩,⟨Z634,(R u95 Z1475 95),Z2309,Z3617⟩,⟨Z819,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2645 u119 119) u123 123),Z3868⟩⟩,⟨⟨⟨Z175,Z4060,Z175,Z175⟩,(R u95 Z1157 95),Z2013,Z2965⟩,⟨Z518,(R (R Z1363 u31 31) u59 59),(R (R Z2219 u111 111) u123 123),Z3327⟩,⟨Z668,Z1513,Z2356,Z3697⟩,⟨Z952,(R Z1794 u97 97),Z2690,(R (R Z3909 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4104,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1210,(R Z2061 u72 72),(R Z3017 u114 114)⟩,⟨Z548,Z1399,Z2242,Z3467⟩,⟨Z724,Z1546,Z2377,Z3765⟩,⟨(R u18 Z985 18),(R u98 Z1840 98),(R Z2751 u125 125),Z3934⟩⟩,⟨⟨⟨Z342,Z4124,Z342,Z342⟩,(R Z1260 u17 17),(R Z2115 u97 97),(R u63 (R u61 Z3125 61) 63)⟩,⟨Z597,Z1438,Z2268,Z3542⟩,⟨(R Z772 u111 111),(R (R Z1629 u31 31) u64 64),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3828⟩,⟨Z1039,(R Z1901 u97 97),(R Z2804 u114 114),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4044,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1113 82),(R (R Z1982 u47 47) u55 55),(R u61 Z2930 61)⟩,⟨⟨(R u65 Z449 65),Z4160,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1319 82),Z2170,Z3222⟩,⟨Z651,Z1481,(R Z2324 u111 111),Z3632⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1763,Z2653,Z3875⟩⟩,⟨⟨⟨Z194,Z4064,Z194,Z194⟩,Z1167,Z2025,Z2992⟩,⟨Z525,(R u95 Z1368 95),Z2223,Z3337⟩,⟨Z681,Z1525,Z2361,Z3721⟩,⟨Z963,(R u34 Z1810 34),(R Z2696 u114 114),(R (R Z3915 u8 8) u72 72)⟩⟩,⟨⟨⟨Z281,Z4110,Z281,Z281⟩,Z1223,Z2068,(R (R Z3093 u59 59) u64 64)⟩,⟨Z558,Z1404,Z2253,Z3493⟩,⟨(R (R Z747 u31 31) u47 47),(R u127 (R u95 Z1588 95) 127),(R (R Z2456 u47 47) u64 64),Z3784⟩,⟨(R u82 Z1000 82),(R Z1877 u33 33),Z2768,Z3938⟩⟩,⟨⟨⟨(R Z350 u72 72),Z4130,(R Z350 u72 72),(R Z350 u72 72)⟩,Z1274,(R u34 Z2125 34),(R u63 (R u61 Z3135 61) 63)⟩,⟨Z614,Z1442,Z2272,Z3559⟩,⟨Z781,(R u95 Z1635 95),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3832⟩,⟨Z1059,(R u34 Z1911 34),(R (R Z2880 u55 55) u64 64),Z3966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3975,(R u1 Z12 1),(R u1 Z12 1)⟩,(R Z1074 u81 81),(R u98 Z1932 98),Z2898⟩,⟨⟨(R u1 Z417 1),Z4137,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1287 u81 81),(R u98 Z2145 98),(R u63 (R u61 Z3140 61) 63)⟩,⟨Z619,(R u61 Z1454 61),(R u61 Z2282 61),Z3577⟩,⟨Z790,(R Z1658 u128 128),(R (R Z2620 u55 55) u59 59),Z3854⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4049,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1129,Z1991,Z2948⟩,⟨⟨Z486,Z4165,Z486,Z486⟩,(R u82 Z1329 82),(R (R Z2196 u47 47) u59 59),(R (R Z3227 u125 125) u128 128)⟩,⟨Z659,Z1500,Z2332,Z3661⟩,⟨Z917,Z1780,(R Z2673 u50 50),(R (R Z3900 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4073,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1186,Z2043,Z3001⟩,⟨Z532,(R u95 Z1379 95),Z2230,Z3445⟩,⟨Z716,Z1536,Z2367,Z3756⟩,⟨(R Z969 u81 81),(R u98 Z1827 98),Z2732,Z3923⟩⟩,⟨⟨⟨Z314,Z4115,Z314,Z314⟩,(R Z1233 u72 72),Z2100,Z3117⟩,⟨Z564,Z1424,Z2258,Z3505⟩,⟨Z755,(R u127 (R u95 Z1597 95) 127),Z2479,Z3793⟩,⟨(R u82 Z1012 82),Z1887,Z2787,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3980,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1083 18),(R u98 Z1942 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4153,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1299 18),(R u98 Z2154 98),(R u61 Z3184 61)⟩,⟨Z630,(R u61 Z1466 61),(R u61 Z2295 61),Z3613⟩,⟨Z810,(R u98 Z1735 98),(R (R Z2641 u119 119) u123 123),Z3863⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4055,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2009 u111 111) u119 119),(R (R Z2961 u123 123) u125 125)⟩,⟨(R Z510 u66 66),Z1337,Z2211,Z3321⟩,⟨Z665,Z1504,Z2343,Z3684⟩,⟨(R Z940 u17 17),Z1790,Z2681,(R (R Z3906 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4077,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1197,Z2058,(R Z3012 u114 114)⟩,⟨Z545,Z1394,Z2236,Z3463⟩,⟨Z721,Z1541,Z2371,Z3762⟩,⟨(R u18 Z981 18),(R u98 Z1837 98),(R (R Z2747 u119 119) u125 125),Z3929⟩⟩,⟨⟨⟨Z319,Z4121,Z319,Z319⟩,Z1239,Z2109,(R Z3121 u123 123)⟩,⟨Z593,Z1433,Z2265,Z3536⟩,⟨(R u95 Z762 95),Z1606,(R (R Z2485 u111 111) u128 128),Z3813⟩,⟨Z1027,Z1894,Z2794,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4039,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1103 82),(R u98 Z1950 98),Z2912⟩,⟨⟨(R u65 Z443 65),Z4157,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1306 18),(R u98 Z2161 98),(R Z3203 u64 64)⟩,⟨Z643,(R u95 Z1476 95),Z2311,Z3618⟩,⟨Z822,Z1746,(R (R Z2646 u119 119) u123 123),Z3869⟩⟩,⟨⟨⟨Z176,Z4061,Z176,Z176⟩,Z1158,Z2014,Z2981⟩,⟨Z519,(R (R Z1364 u31 31) u59 59),(R Z2220 u123 123),Z3328⟩,⟨Z670,Z1514,Z2357,Z3706⟩,⟨Z953,(R Z1795 u97 97),Z2691,(R (R Z3912 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4105,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1212,(R Z2062 u72 72),Z3071⟩,⟨Z551,Z1400,Z2249,Z3488⟩,⟨Z726,Z1547,Z2380,Z3769⟩,⟨(R u82 Z997 82),(R u98 Z1841 98),(R (R Z2752 u119 119) u125 125),Z3935⟩⟩,⟨⟨⟨Z344,Z4127,Z344,Z344⟩,Z1265,(R Z2116 u97 97),(R u63 (R u61 Z3126 61) 63)⟩,⟨Z599,Z1439,Z2269,Z3543⟩,⟨Z777,(R (R Z1630 u31 31) u64 64),Z2525,Z3829⟩,⟨(R Z1048 u17 17),(R Z1903 u97 97),(R Z2805 u114 114),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4045,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1115 82),(R (R Z1983 u47 47) u55 55),(R u61 Z2931 61)⟩,⟨⟨(R u65 Z450 65),Z4161,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1322 82),(R (R Z2191 u47 47) u59 59),Z3223⟩,⟨Z652,(R u95 Z1484 95),(R (R Z2325 u111 111) u125 125),Z3635⟩,⟨(R u82 Z906 82),(R Z1768 u33 33),Z2655,Z3881⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4067,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u95 Z1172 95),Z2028,Z2994⟩,⟨Z528,Z1369,Z2224,Z3339⟩,⟨Z694,Z1529,Z2362,Z3722⟩,⟨(R Z964 u81 81),(R u34 Z1811 34),(R Z2697 u114 114),(R (R Z3916 u8 8) u72 72)⟩⟩,⟨⟨⟨Z282,Z4111,Z282,Z282⟩,Z1226,(R Z2089 u33 33),(R (R Z3094 u59 59) u64 64)⟩,⟨Z559,Z1406,Z2254,Z3495⟩,⟨(R (R Z748 u31 31) u47 47),(R u127 (R u95 Z1589 95) 127),(R (R Z2458 u47 47) u64 64),Z3787⟩,⟨(R u82 Z1007 82),Z1880,(R Z2778 u50 50),Z3939⟩⟩,⟨⟨⟨(R Z351 u72 72),Z4131,(R Z351 u72 72),(R Z351 u72 72)⟩,Z1277,(R u34 Z2131 34),(R u63 (R u61 Z3136 61) 63)⟩,⟨Z615,Z1443,Z2273,Z3560⟩,⟨Z783,(R u95 Z1640 95),Z2594,Z3842⟩,⟨Z1065,(R u34 Z1916 34),(R (R Z2881 u55 55) u64 64),Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3976,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1076,(R u98 Z1936 98),Z2901⟩,⟨⟨(R u1 Z420 1),Z4138,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1290 18),(R u98 Z2148 98),(R u61 Z3149 61)⟩,⟨Z620,(R u61 Z1456 61),(R u61 Z2284 61),Z3578⟩,⟨Z793,(R u34 Z1720 34),Z2623,Z3858⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4050,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1135,(R (R Z2005 u111 111) u119 119),Z2958⟩,⟨⟨Z497,Z4166,Z497,Z497⟩,(R u82 Z1331 82),Z2198,(R Z3228 u125 125)⟩,⟨Z660,Z1501,Z2333,Z3670⟩,⟨Z922,Z1781,Z2678,(R (R Z3901 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4074,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1187,Z2045,Z3003⟩,⟨Z539,Z1381,Z2231,Z3452⟩,⟨Z718,Z1538,Z2368,Z3758⟩,⟨Z970,(R u98 Z1828 98),Z2733,Z3924⟩⟩,⟨⟨⟨Z316,Z4118,Z316,Z316⟩,(R Z1234 u72 72),Z2102,(R (R Z3118 u123 123) u128 128)⟩,⟨Z565,Z1429,Z2259,Z3517⟩,⟨(R u95 Z756 95),(R u127 (R u95 Z1598 95) 127),(R (R Z2482 u111 111) u128 128),Z3794⟩,⟨Z1021,Z1888,Z2788,Z3949⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4034,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u18 Z1087 18),(R u98 Z1943 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4154,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1302 18),(R u98 Z2157 98),(R u61 Z3185 61)⟩,⟨Z632,(R u61 Z1467 61),(R u61 Z2296 61),Z3614⟩,⟨Z815,(R u98 Z1736 98),(R (R Z2642 u119 119) u123 123),Z3864⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4056,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1155 u31 31) u55 55),(R (R Z2010 u111 111) u119 119),(R Z2963 u125 125)⟩,⟨Z512,Z1341,(R (R Z2217 u111 111) u123 123),Z3324⟩,⟨Z666,Z1510,Z2345,Z3686⟩,⟨(R Z941 u17 17),Z1791,Z2682,(R (R Z3907 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4078,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1200,(R Z2059 u72 72),(R Z3013 u114 114)⟩,⟨Z546,Z1395,Z2240,Z3464⟩,⟨Z722,Z1542,Z2374,Z3763⟩,⟨(R u18 Z982 18),(R u98 Z1838 98),(R (R Z2748 u119 119) u125 125),Z3930⟩⟩,⟨⟨⟨Z320,Z4122,Z320,Z320⟩,Z1247,(R Z2112 u97 97),(R (R Z3122 u123 123) u128 128)⟩,⟨Z594,Z1436,Z2266,Z3539⟩,⟨(R u95 Z764 95),Z1617,(R (R Z2486 u111 111) u128 128),Z3823⟩,⟨Z1037,Z1898,Z2795,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4040,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1107 82),Z1958,(R u61 Z2917 61)⟩,⟨⟨(R u65 Z446 65),Z4158,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1308 18),(R u98 Z2163 98),Z3220⟩,⟨Z648,Z1478,Z2320,Z3619⟩,⟨(R Z824 u72 72),Z1751,Z2647,Z3872⟩⟩,⟨⟨⟨Z187,Z4062,Z187,Z187⟩,(R u95 Z1160 95),Z2016,(R Z2989 u50 50)⟩,⟨Z522,(R (R Z1366 u31 31) u59 59),(R (R Z2221 u111 111) u123 123),Z3333⟩,⟨Z671,Z1515,Z2358,Z3716⟩,⟨Z961,(R Z1796 u97 97),Z2692,(R (R Z3913 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4108,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1213,(R Z2063 u72 72),Z3091⟩,⟨Z554,Z1401,Z2250,Z3489⟩,⟨Z735,(R u127 (R u95 Z1583 95) 127),Z2381,Z3773⟩,⟨(R u82 Z998 82),Z1850,Z2753,Z3936⟩⟩,⟨⟨⟨Z345,Z4128,Z345,Z345⟩,Z1268,(R u34 Z2119 34),(R u63 (R u61 Z3127 61) 63)⟩,⟨Z612,Z1440,Z2270,Z3547⟩,⟨Z778,(R (R Z1631 u31 31) u64 64),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3830⟩,⟨Z1053,Z1905,Z2859,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4046,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1120 82),(R (R Z1984 u47 47) u55 55),Z2932⟩,⟨⟨(R u65 Z452 65),Z4162,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1323 82),(R Z2192 u47 47),(R (R Z3224 u125 125) u128 128)⟩,⟨Z653,(R u95 Z1485 95),(R (R Z2326 u111 111) u125 125),Z3639⟩,⟨(R u82 Z907 82),Z1777,Z2664,(R (R Z3895 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4068,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1178 u119 119),Z2039,Z2995⟩,⟨Z529,Z1370,Z2226,Z3434⟩,⟨Z695,Z1530,Z2363,Z3724⟩,⟨(R Z965 u81 81),(R u34 Z1813 34),(R Z2699 u114 114),(R (R Z3917 u8 8) u72 72)⟩⟩,⟨⟨⟨Z293,Z4112,Z293,Z293⟩,(R Z1229 u72 72),Z2091,(R (R Z3096 u59 59) u64 64)⟩,⟨Z561,Z1407,Z2255,Z3496⟩,⟨(R (R Z749 u31 31) u47 47),(R u127 (R u95 Z1592 95) 127),(R (R Z2459 u47 47) u64 64),Z3789⟩,⟨(R u82 Z1008 82),Z1881,Z2781,Z3940⟩⟩,⟨⟨⟨Z406,Z4132,Z406,Z406⟩,Z1280,(R u34 Z2132 34),(R u63 (R u61 Z3137 61) 63)⟩,⟨Z616,Z1445,Z2274,Z3561⟩,⟨Z784,Z1644,(R (R Z2615 u55 55) u59 59),Z3847⟩,⟨Z1069,(R u34 Z1917 34),(R (R Z2883 u55 55) u64 64),Z3970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3977,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1077 18),(R u98 Z1937 98),Z2904⟩,⟨⟨(R u1 Z421 1),Z4139,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1293 18),(R u98 Z2151 98),Z3177⟩,⟨Z621,(R u61 Z1457 61),(R u61 Z2286 61),Z3579⟩,⟨Z796,(R u34 Z1723 34),Z2624,Z3860⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4053,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1151 u31 31) u55 55),(R Z2006 u111 111),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z498,Z4167,Z498,Z498⟩,(R u82 Z1332 82),Z2200,Z3317⟩,⟨Z663,Z1502,Z2341,Z3680⟩,⟨Z935,Z1782,Z2679,(R (R Z3902 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4075,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1189,Z2051,Z3004⟩,⟨Z542,(R u95 Z1384 95),Z2233,Z3460⟩,⟨Z719,Z1539,Z2369,Z3760⟩,⟨(R u18 Z971 18),(R u98 Z1829 98),Z2736,Z3925⟩⟩,⟨⟨⟨Z317,Z4119,Z317,Z317⟩,Z1235,Z2103,(R (R Z3119 u123 123) u128 128)⟩,⟨Z588,Z1430,Z2261,Z3521⟩,⟨(R u95 Z758 95),(R u127 (R u95 Z1599 95) 127),(R Z2483 u111 111),Z3799⟩,⟨Z1023,Z1892,Z2789,Z3951⟩⟩⟩,⟨⟨⟨⟨Z88,Z4035,Z88,Z88⟩,(R u18 Z1088 18),(R u98 Z1948 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4155,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1303 18),(R u98 Z2158 98),(R u61 Z3186 61)⟩,⟨Z633,(R u95 Z1474 95),Z2307,Z3616⟩,⟨Z816,(R u98 Z1739 98),(R Z2644 u123 123),Z3866⟩⟩,⟨⟨⟨Z139,Z4059,Z139,Z139⟩,Z1156,Z2011,(R (R Z2964 u123 123) u125 125)⟩,⟨Z513,Z1349,(R Z2218 u111 111),Z3325⟩,⟨Z667,Z1512,Z2354,Z3688⟩,⟨Z950,Z1792,Z2683,(R (R Z3908 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4103,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1205 u8 8),(R Z2060 u72 72),(R Z3015 u114 114)⟩,⟨Z547,Z1397,Z2241,Z3465⟩,⟨Z723,Z1545,Z2375,Z3764⟩,⟨(R u18 Z983 18),(R u98 Z1839 98),(R (R Z2750 u119 119) u125 125),Z3931⟩⟩,⟨⟨⟨Z341,Z4123,Z341,Z341⟩,Z1251,(R Z2114 u97 97),(R Z3123 u128 128)⟩,⟨Z595,Z1437,Z2267,Z3540⟩,⟨(R u95 Z767 95),(R (R Z1628 u31 31) u64 64),Z2488,Z3826⟩,⟨Z1038,(R Z1900 u97 97),(R Z2802 u114 114),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4041,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1109 82),(R (R Z1979 u47 47) u55 55),(R u61 Z2919 61)⟩,⟨⟨(R u65 Z447 65),Z4159,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1316 82),Z2166,Z3221⟩,⟨Z650,Z1479,(R (R Z2323 u111 111) u125 125),Z3620⟩,⟨(R Z827 u72 72),Z1754,Z2652,Z3873⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z4063,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,(R u95 Z1166 95),Z2019,(R Z2990 u50 50)⟩,⟨Z524,(R (R Z1367 u31 31) u59 59),(R (R Z2222 u111 111) u123 123),Z3335⟩,⟨Z677,Z1516,Z2359,Z3719⟩,⟨Z962,Z1799,Z2693,(R (R Z3914 u8 8) u72 72)⟩⟩,⟨⟨⟨Z244,Z4109,Z244,Z244⟩,Z1217,Z2064,(R (R Z3092 u59 59) u64 64)⟩,⟨Z556,Z1402,Z2252,Z3491⟩,⟨(R Z746 u47 47),(R u127 (R u95 Z1586 95) 127),Z2435,Z3774⟩,⟨(R u82 Z999 82),Z1852,Z2767,Z3937⟩⟩,⟨⟨⟨(R Z347 u72 72),Z4129,(R Z347 u72 72),(R Z347 u72 72)⟩,Z1271,(R u34 Z2122 34),(R u63 (R u61 Z3128 61) 63)⟩,⟨Z613,Z1441,Z2271,Z3553⟩,⟨Z780,(R u95 Z1634 95),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3831⟩,⟨Z1058,(R u34 Z1910 34),Z2878,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4047,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1121 82),Z1985,Z2946⟩,⟨⟨Z471,Z4163,Z471,Z471⟩,(R u82 Z1325 82),(R (R Z2193 u47 47) u59 59),(R (R Z3225 u125 125) u128 128)⟩,⟨Z654,(R u95 Z1487 95),(R (R Z2328 u111 111) u125 125),Z3641⟩,⟨(R u82 Z910 82),Z1778,(R Z2670 u50 50),(R (R Z3896 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4069,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1182,Z2040,Z2997⟩,⟨Z530,(R u95 Z1372 95),Z2228,Z3437⟩,⟨Z700,Z1533,Z2364,Z3730⟩,⟨(R Z966 u81 81),(R u34 Z1815 34),Z2700,Z3918⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4113,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,(R Z1231 u72 72),Z2093,Z3111⟩,⟨Z562,Z1412,Z2256,Z3498⟩,⟨(R (R Z750 u31 31) u47 47),(R u127 (R u95 Z1594 95) 127),(R (R Z2460 u47 47) u64 64),Z3791⟩,⟨(R u82 Z1009 82),Z1882,Z2782,Z3944⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4135,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1282 u81 81),(R u34 Z2134 34),(R u63 (R u61 Z3138 61) 63)⟩,⟨Z617,Z1446,Z2275,Z3572⟩,⟨Z787,Z1646,(R (R Z2616 u55 55) u59 59),Z3848⟩,⟨(R Z1070 u81 81),(R u34 Z1918 34),(R (R Z2884 u55 55) u64 64),Z3971⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
