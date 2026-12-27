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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3383707) (lf 155655) (lf 155655)) (lf 15637749897) (lf 12175328519691929477130) (lf 130307900334251)) (node (node (lf 783713206178758790) (lf 119858981978166) (lf 783713206178758790) (lf 783713206178758790)) (lf 132504104607919) (lf 1080987069898653896) (lf 13724918087124272185396)) (node (node (lf 101715094462613) (lf 136355548954736) (lf 101715094462613) (lf 101715094462613)) (lf 66524816023593) (lf 53332287234073) (lf 3482023)) (node (lf 1288047087694561294) (lf 1532063) (lf 8265136760400524181660) (lf 3195211))) (node (node (node (lf 10134610055) (lf 2031736) (lf 10134610055) (lf 10134610055)) (lf 1053937981860438154) (lf 5436448843) (lf 13429788191944845393964)) (node (node (lf 14161191059) (lf 136351925076026) (lf 14161191059) (lf 14161191059)) (lf 837769598330101906) (lf 1089990970954113170) (lf 991287)) (node (lf 32437539397651) (lf 9150449853405299277976) (lf 136904298930329) (lf 3473695)) (node (lf 53330676293657) (lf 869298094524989600) (lf 123709823844512) (lf 3539291))) (node (node (node (lf 1812062219) (lf 86871887822876) (lf 1812062219) (lf 1812062219)) (lf 11879686285) (lf 1695823) (lf 1974385)) (node (node (lf 17044108140563) (lf 128656685744206) (lf 17044108140563) (lf 17044108140563)) (lf 12416622741) (lf 16443449557) (lf 13872496542763149099064)) (node (lf 102814874558603) (lf 35738222026797) (lf 120960977551514) (lf 3359023)) (node (lf 1482925) (lf 118210990497927) (lf 128108608643271) (lf 3359083))) (node (node (node (lf 112710479093899) (lf 105563719991326) (lf 112710479093899) (lf 112710479093899)) (lf 11879702671) (lf 62127843434569) (lf 64329148424243)) (node (node (lf 118209782161559) (lf 131956025983066) (lf 118209782161559) (lf 118209782161559)) (lf 12416639143) (lf 119311441649815) (lf 139104664527037)) (node (lf 121506840682651) (lf 139101174472885) (lf 123709890977997) (lf 3375425)) (node (lf 1384489) (lf 14564270279) (lf 132506789404841) (lf 3309941)))) (node (node (node (node (lf 1204359) (lf 1425454) (lf 1204359) (lf 1204359)) (lf 58827831894059) (lf 129207314784459) (lf 1062978719843958954)) (node (node (lf 927837191354310790) (lf 131953610063926) (lf 927837191354310790) (lf 927837191354310790)) (lf 1080961229026328744) (lf 120410953392339) (lf 139104664576213)) (node (lf 119307280507017) (lf 136902151184567) (lf 119311441764505) (lf 3162383)) (node (lf 10671579287) (lf 864793395251757214) (lf 9298167940976408625308) (lf 3408207))) (node (node (node (lf 13355901063) (lf 100065759117336) (lf 13355901063) (lf 13355901063)) (lf 3020251149) (lf 7315496973) (lf 132507057873069)) (node (node (lf 12013756563) (lf 119859653066816) (lf 12013756563) (lf 12013756563)) (lf 4094074931) (lf 5704933397) (lf 843863)) (node (lf 32437673615379) (lf 1414163272303001626) (lf 9150593986187708924056) (lf 3195173)) (node (lf 106113677893785) (lf 1745101) (lf 1859683) (lf 3440993))) (node (node (node (lf 9597722763) (lf 113260167282716) (lf 9597722763) (lf 9597722763)) (lf 15906218125) (lf 1504246261309030414) (lf 1657386792527724592)) (node (node (lf 47832447000599) (lf 138552290541646) (lf 47832447000599) (lf 47832447000599)) (lf 16443154581) (lf 16443416725) (lf 136905574121688)) (node (lf 120407194820747) (lf 68723570860077) (lf 53332555817037) (lf 3522863)) (node (lf 56628540203047) (lf 127008023044231) (lf 127558852821190) (lf 3539307))) (node (node (node (lf 112161730035853) (lf 123155906297886) (lf 112161730035853) (lf 112161730035853)) (lf 792729753094504590) (lf 123709085573325) (lf 134706483716275)) (node (node (lf 118209782210711) (lf 128657893703776) (lf 118209782210711) (lf 118209782210711)) (lf 12282388631) (lf 118761685926038) (lf 139104597409980)) (node (lf 121506840682637) (lf 139100905971869) (lf 121510733455517) (lf 3522881)) (node (lf 3825606697) (lf 15638077641) (lf 136905372803241) (lf 3252619)))) (node (node (node (node (lf 1006706695) (lf 1687630) (lf 1006706695) (lf 1006706695)) (lf 129204361732267) (lf 120410416439435) (lf 1941613)) (node (node (lf 3422724115) (lf 105565599039546) (lf 3422724115) (lf 3422724115)) (lf 63225878437907) (lf 133604958691475) (lf 139104933028021)) (node (lf 7969714099905612644488) (lf 106115288703129) (lf 136903762043081) (lf 3490073)) (node (lf 35736342749213) (lf 1441187618913452064) (lf 1585320401323098144) (lf 3162451))) (node (node (node (lf 40134926082057) (lf 117657945423896) (lf 40134926082057) (lf 40134926082057)) (lf 7315267629) (lf 13758980237) (lf 139104396091597)) (node (node (lf 29139004497941) (lf 131954281152576) (lf 29139004497941) (lf 29139004497941)) (lf 3825639445) (lf 7852499029) (lf 2039929)) (node (lf 50031738740763) (lf 12685107371) (lf 1558296054712582170) (lf 3326245)) (node (lf 864779649745649816) (lf 56630151028807) (lf 16242229475) (lf 3539297))) (node (node (node (lf 10403045515) (lf 126454307012636) (lf 10403045515) (lf 10403045515)) (lf 1360113478899417126) (lf 114363102478534) (lf 132506990739664)) (node (node (lf 47830836371463) (lf 128657222615126) (lf 47830836371463) (lf 47830836371463)) (lf 3825655847) (lf 5973401671) (lf 136904768684216)) (node (lf 8043492070650799079562) (lf 68723839311901) (lf 68725718605901) (lf 3473717)) (node (lf 127005875314855) (lf 1646665) (lf 127008761233574) (lf 3285391))) (node (node (node (lf 25840603750407) (lf 136350046027806) (lf 25840603750407) (lf 25840603750407)) (lf 62125695688745) (lf 132506252353743) (lf 134156727894194)) (node (node (lf 7896026202252887867526) (lf 128658296356966) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1515577) (lf 1777753) (lf 1139544861982818492)) (node (lf 8117414157133615939732) (lf 9298023808194401697948) (lf 139103322218709) (lf 3227973)) (node (lf 12416524455) (lf 15638012041) (lf 1117024664621220008) (lf 3187075)))) (node (node (node (node (lf 2617434119) (lf 1884262) (lf 2617434119) (lf 2617434119)) (lf 129205167055019) (lf 981897982156300426) (lf 68726792478797)) (node (node (lf 3422773267) (lf 123157785346106) (lf 3422773267) (lf 3422773267)) (lf 133602810945683) (lf 133605361344659) (lf 1135043461982617780)) (node (lf 7969822190145161560200) (lf 136902151184553) (lf 123709622493337) (lf 3522845)) (node (lf 53330676293663) (lf 12953526433) (lf 123709890961617) (lf 3359067))) (node (node (node (lf 92369178402950) (lf 128653061865496) (lf 92369178402950) (lf 92369178402950)) (lf 12684992683) (lf 15906611405) (lf 1135039063399416012)) (node (node (lf 117108525703317) (lf 117661569302606) (lf 117108525703317) (lf 117108525703317)) (lf 12416622771) (lf 14832804051) (lf 8121032761)) (node (lf 87421711769739) (lf 12550824091) (lf 120410684874907) (lf 3326247)) (node (lf 434217) (lf 118211393167559) (lf 7047274535) (lf 3342691))) (node (node (node (lf 13624369291) (lf 138548935098396) (lf 13624369291) (lf 13624369291)) (lf 97318524510375) (lf 113813011087502) (lf 1085497268139327664)) (node (node (lf 118207768879251) (lf 138552827412566) (lf 118207768879251) (lf 118207768879251)) (lf 3691307031) (lf 5839052823) (lf 1711436585663037500)) (node (lf 1286173) (lf 103916399599773) (lf 68725987057741) (lf 3473723)) (node (lf 127005875298439) (lf 5436416009) (lf 62129453998121) (lf 3482023))) (node (node (node (lf 113810124955787) (lf 102266795671606) (lf 113810124955787) (lf 113810124955787)) (lf 106114751783085) (lf 1008921229322191048) (lf 68727597867123)) (node (node (lf 84628054252200188107210772) (lf 138553901154406) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524279136281) (lf 53332287348761) (lf 3260675)) (node (lf 1302559) (lf 1581231) (lf 139103322218653) (lf 3342663)) (node (lf 11879653513) (lf 58829979639883) (lf 1630362445917470762) (lf 3416479))))) (node (node (node (node (node (lf 155659) (lf 1245208) (lf 155659) (lf 155659)) (lf 1400875) (lf 120410416455883) (lf 130307900137643)) (node (node (lf 927828394254614662) (lf 123157516910646) (lf 927828394254614662) (lf 927828394254614662)) (lf 132504104607917) (lf 1728595) (lf 139104933028083)) (node (node (lf 119307280507029) (lf 138554572243056) (lf 119307280507029) (lf 119307280507029)) (lf 66524816023577) (lf 66526963769369) (lf 3514795)) (node (lf 1288046537603203086) (lf 1499311) (lf 9298167940976811344028) (lf 3244363))) (node (node (node (lf 11208351879) (lf 2064508) (lf 11208351879) (lf 11208351879)) (lf 1053944579064422538) (lf 6241755211) (lf 13429788193594314162220)) (node (node (lf 10403111059) (lf 138550948364346) (lf 10403111059) (lf 10403111059)) (lf 1089973376486105234) (lf 1744981) (lf 942183)) (node (lf 50029725442067) (lf 1531963) (lf 136903761928345) (lf 3490079)) (node (lf 123705863954589) (lf 178126521466952) (lf 123709823778976) (lf 3318163))) (node (node (node (lf 2885804043) (lf 100066027552796) (lf 2885804043) (lf 2885804043)) (lf 15906250925) (lf 44535523139599) (lf 62129722499121)) (node (node (lf 17044108140551) (lf 131955220676686) (lf 17044108140551) (lf 17044108140551)) (lf 16443187381) (lf 14564368533) (lf 136905641238745)) (node (lf 120407060603019) (lf 35738222026781) (lf 120410617757850) (lf 3408175)) (node (lf 12081004712) (lf 127008023109831) (lf 128108608643239) (lf 3391851))) (node (node (node (lf 112711552966797) (lf 113260301500446) (lf 112711552966797) (lf 112711552966797)) (lf 11745452199) (lf 62128917192783) (lf 7718330419)) (node (node (lf 118208171532435) (lf 136354072559706) (lf 118208171532435) (lf 118208171532435)) (lf 12416639127) (lf 118211661586583) (lf 139104664395965)) (node (lf 103914386186389) (lf 106115557073053) (lf 139103322218715) (lf 3408193)) (node (lf 3288670247) (lf 15638012103) (lf 136904835915977) (lf 3342709)))) (node (node (node (node (lf 1204363) (lf 1490998) (lf 1204363) (lf 1204363)) (lf 58827026554891) (lf 120410282221707) (lf 129758144315562)) (node (node (lf 1204243) (lf 133053121708086) (lf 1204243) (lf 1204243)) (lf 1080969475564880044) (lf 133605092925651) (lf 139104664576181)) (node (lf 119309428007063) (lf 101717107875993) (lf 123709622509769) (lf 3211543)) (node (lf 720663361889681550) (lf 1581121) (lf 1843297) (lf 3457359))) (node (node (node (lf 13356032135) (lf 102264782405656) (lf 13356032135) (lf 13356032135)) (lf 7315234859) (lf 14027432139) (lf 139104127639757)) (node (node (lf 14161240211) (lf 123158187999296) (lf 14161240211) (lf 14161240211)) (lf 3557187605) (lf 6241853525) (lf 843831)) (node (lf 50029859659795) (lf 1414163272302936090) (lf 1794139) (lf 3227941)) (node (lf 123705863938201) (lf 14228750536) (lf 194621209362531) (lf 3473761))) (node (node (node (lf 10403029131) (lf 117658213859356) (lf 10403029131) (lf 10403029131)) (lf 8707709976289488486540) (lf 1504245711217672206) (lf 1657386792259289136)) (node (node (lf 30238650327059) (lf 119861129461846) (lf 30238650327059) (lf 30238650327059)) (lf 9002857885867424759956) (lf 9003002018649834406036) (lf 136905574121656)) (node (lf 120409073868947) (lf 68723570860061) (lf 68725987057755) (lf 3162419)) (node (lf 10847144912192706764806) (lf 963883583378350214) (lf 127558852821158) (lf 3178861))) (node (node (node (lf 1171471) (lf 126454441230366) (lf 1171471) (lf 1171471)) (lf 1450033) (lf 132505178595533) (lf 134706483585203)) (node (node (lf 118209782145159) (lf 131956428636256) (lf 118209782145159) (lf 118209782145159)) (lf 100617327796375) (lf 972895731106496662) (lf 139104597278908)) (node (lf 121506572181645) (lf 139100905906333) (lf 139103053766861) (lf 3547567)) (node (lf 7046832169) (lf 14027399305) (lf 136904835670185) (lf 3342711)))) (node (node (node (node (lf 1543626759) (lf 1753174) (lf 1543626759) (lf 1543626759)) (lf 102815948431499) (lf 129206509461643) (lf 68727060930667)) (node (node (lf 1812127763) (lf 113262180548666) (lf 1812127763) (lf 1812127763)) (lf 11289920813158069854226) (lf 133605361377491) (lf 139104664330421)) (node (lf 7969822190145161576596) (lf 136902151184565) (lf 119311441666201) (lf 3375389)) (node (lf 53328528793629) (lf 1441187618913386528) (lf 1585320401323032608) (lf 3277139))) (node (node (node (lf 92919001325703) (lf 119856968712216) (lf 92919001325703) (lf 92919001325703)) (lf 7315365933) (lf 14832771277) (lf 139104396091565)) (node (node (lf 46731190542357) (lf 133053792796736) (lf 46731190542357) (lf 46731190542357)) (lf 7852204085) (lf 6241820693) (lf 8121131097)) (node (lf 50031738707987) (lf 103916399648939) (lf 1558295504352788506) (lf 3162407)) (node (lf 1008911880453079196) (lf 56630687948871) (lf 16242262243) (lf 3162467))) (node (node (node (lf 11476787339) (lf 128653330300956) (lf 11476787339) (lf 11476787339)) (lf 1360113478899417102) (lf 936862535504150670) (lf 132506990739632)) (node (node (lf 47832447049751) (lf 131955757547606) (lf 47832447049751) (lf 47832447049751)) (lf 3825655831) (lf 5973401623) (lf 1121530463204868280)) (node (lf 8043618172539944263826) (lf 106115557187741) (lf 68725718605853) (lf 3211577)) (node (lf 127004935774343) (lf 5973286983) (lf 1908841) (lf 3375473))) (node (node (node (lf 43432789794823) (lf 138549069316126) (lf 43432789794823) (lf 43432789794823)) (lf 62126769446959) (lf 132506252353741) (lf 134156727763122)) (node (node (lf 7896026205551422750854) (lf 131956831289446) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35737953558569) (lf 53332287348821) (lf 3162371)) (node (lf 8117414157133615939724) (lf 9298023808194401632412) (lf 123709890928797) (lf 3293509)) (node (lf 11342766217) (lf 8560262142083443769480) (lf 1925227) (lf 3219847)))) (node (node (node (node (lf 9597689991) (lf 1917034) (lf 9597689991) (lf 9597689991)) (lf 129204361715851) (lf 1053955576194228362) (lf 68726792478765)) (node (node (lf 5570453523) (lf 126456320278586) (lf 5570453523) (lf 5570453523)) (lf 133603213631667) (lf 981902380739747986) (lf 991347)) (node (lf 1269787) (lf 136902151184537) (lf 136903762026649) (lf 3359007)) (node (lf 35736342732825) (lf 12953460897) (lf 123709890896033) (lf 3391835))) (node (node (node (lf 109962438189190) (lf 131951596797976) (lf 109962438189190) (lf 109962438189190)) (lf 11611234445) (lf 14832738445) (lf 1080994218401956012)) (node (node (lf 954862087250813074) (lf 119860592590926) (lf 954862087250813074) (lf 954862087250813074)) (lf 12685058227) (lf 16443416787) (lf 8120901689)) (node (lf 102815008792731) (lf 846779546229620890) (lf 120960977617098) (lf 3162411)) (node (lf 160532187676712) (lf 127007486189767) (lf 6913024071) (lf 3178857))) (node (node (node (lf 13624500363) (lf 95668115193886) (lf 13624500363) (lf 13624500363)) (lf 11879702699) (lf 1712209) (lf 1990771)) (node (node (lf 118208171548823) (lf 123159932829786) (lf 118208171548823) (lf 118208171548823)) (lf 12416639155) (lf 12617969311018801217558) (lf 1711436585662906428)) (node (lf 85837127663781805736280084) (lf 139100906021037) (lf 53332555702301) (lf 3506491)) (node (lf 819750800968704134) (lf 7047159881) (lf 13282196222757367775272) (lf 3506545))) (node (node (node (lf 113811198697611) (lf 105565330604086) (lf 113811198697611) (lf 113811198697611)) (lf 132503030849709) (lf 1080978823360118984) (lf 68727329415221)) (node (node (lf 84628054252200188107210760) (lf 131957099724906) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35737953542169) (lf 48934106505241) (lf 3293443)) (node (lf 10551681742394114621454) (lf 1581215) (lf 139103053717661) (lf 3375433)) (node (lf 15637815465) (lf 58829979607051) (lf 1630362445917274154) (lf 3473789))))) (node (node (node (node (node (lf 141838208024582) (lf 1277980) (lf 141838208024582) (lf 141838208024582)) (lf 58827026571307) (lf 129206509478091) (lf 129758144512202)) (node (node (lf 927837190347636870) (lf 126456051843126) (lf 927837190347636870) (lf 927837190347636870)) (lf 132504104607913) (lf 50033618214931) (lf 136905641320661)) (node (node (lf 101715631349911) (lf 136355683172466) (lf 101715631349911) (lf 101715631349911)) (lf 94300641405253634983526424) (lf 123709622509781) (lf 3547567)) (node (lf 88521357582479) (lf 1499295) (lf 9298167940976811278492) (lf 3342667))) (node (node (node (lf 13355835527) (lf 85772107743256) (lf 13355835527) (lf 13355835527)) (lf 3288703019) (lf 6241787981) (lf 139104396091627)) (node (node (lf 12013723795) (lf 113262583201856) (lf 12013723795) (lf 12013723795)) (lf 1482805) (lf 5973385299) (lf 942167)) (node (lf 32437539397643) (lf 33539064422427) (lf 8265118743802991411352) (lf 3522847)) (node (lf 123705863954585) (lf 1679561) (lf 123709555343520) (lf 3375457))) (node (node (node (lf 5033287691) (lf 102265050841116) (lf 5033287691) (lf 5033287691)) (lf 12684992653) (lf 1504246261309063238) (lf 1657386792527921232)) (node (node (lf 30238650343447) (lf 133054732320846) (lf 30238650343447) (lf 30238650343447)) (lf 12685058197) (lf 16443482325) (lf 136905641238713)) (node (lf 120409073885339) (lf 68723839311931) (lf 1810525) (lf 3457327)) (node (lf 1368103) (lf 118211393151111) (lf 128108608413863) (lf 3457387))) (node (node (node (lf 112160656171146) (lf 117658348077086) (lf 112160656171146) (lf 112160656171146)) (lf 96218744414351) (lf 62128917192781) (lf 7718199347)) (node (node (lf 118209782145171) (lf 138553095848026) (lf 118209782145171) (lf 118209782145171)) (lf 101717107859607) (lf 118761685926086) (lf 139104127525053)) (node (lf 121506572230805) (lf 139101174472877) (lf 123709890977949) (lf 3473729)) (node (lf 3825541159) (lf 13490512009) (lf 136904835915945) (lf 3162487)))) (node (node (node (node (lf 9799024774) (lf 1523770) (lf 9799024774) (lf 9799024774)) (lf 10994520702001000833034) (lf 129206375243915) (lf 1062978719843958954)) (node (node (lf 1543675923) (lf 136351656640566) (lf 1543675923) (lf 1543675923)) (lf 1080969475564880040) (lf 118211795902611) (lf 134706483601589)) (node (lf 101715631349897) (lf 136901614297257) (lf 136904298930391) (lf 3277079)) (node (lf 1318945) (lf 35738221944865) (lf 1585320401323098192) (lf 3490127))) (node (node (node (lf 7305658333200028598407) (lf 105563317338136) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094042157) (lf 14832738507) (lf 139104127639725)) (node (node (lf 14161436819) (lf 126456722931776) (lf 14161436819) (lf 14161436819)) (lf 7852171315) (lf 7852466261) (lf 712759)) (node (lf 32437673615371) (lf 1414162721943142426) (lf 1558296054712647754) (lf 3260709)) (node (lf 123708011454621) (lf 1630279) (lf 133606435250403) (lf 3490145))) (node (node (node (lf 11476770955) (lf 119857237147676) (lf 11476770955) (lf 11476770955)) (lf 1433647) (lf 114912858300615) (lf 132507057856721)) (node (node (lf 47830836371475) (lf 123159664394326) (lf 47830836371475) (lf 47830836371475)) (lf 1499191) (lf 1761367) (lf 136905573990584)) (node (lf 120409073868939) (lf 68723839311925) (lf 53332555816989) (lf 3195187)) (node (lf 127005338443943) (lf 1035941177416278150) (lf 1044962122311188646) (lf 3244397))) (node (node (node (lf 25840603750411) (lf 128653464518686) (lf 25840603750411) (lf 25840603750411)) (lf 35737416622125) (lf 123709085573321) (lf 133605898215603)) (node (node (lf 6715326495144419672198) (lf 136354475212896) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12282290327) (lf 118761685827734) (lf 139104060407996)) (node (lf 6936696433977169445004) (lf 7084401006900703232156) (lf 121510733389981) (lf 3178821)) (node (lf 7046897705) (lf 15638143177) (lf 1080992019110232232) (lf 3424633)))) (node (node (node (node (lf 2617368583) (lf 1785946) (lf 2617368583) (lf 2617368583)) (lf 129205167038635) (lf 129207314768011) (lf 62129722712141)) (node (node (lf 3422740499) (lf 117660227125306) (lf 3422740499) (lf 3422740499)) (lf 133602945179827) (lf 120410953375891) (lf 1117027414004367540)) (node (lf 7969822186296669536392) (lf 136901614280857) (lf 136903762043033) (lf 3391773)) (node (lf 35736342749209) (lf 1441187618644951072) (lf 1585320401054597152) (lf 3342675))) (node (node (node (lf 110511187370119) (lf 123155503644696) (lf 110511187370119) (lf 110511187370119)) (lf 7315234829) (lf 15906513101) (lf 132507057627309)) (node (node (lf 86321931657363) (lf 136352327729216) (lf 86321931657363) (lf 86321931657363)) (lf 7852171285) (lf 7852433429) (lf 8121131065)) (node (lf 50031738707979) (lf 103916399648923) (lf 121510733439179) (lf 3211559)) (node (lf 1008911880453079192) (lf 56630151012359) (lf 1892455) (lf 3195235))) (node (node (node (lf 13624270987) (lf 131951865233436) (lf 13624270987) (lf 13624270987)) (lf 1360113478899384334) (lf 114363102478478) (lf 132506990543024)) (node (node (lf 84023517546404981246148614) (lf 133055269191766) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 3691405351) (lf 5839151175) (lf 2072701)) (node (lf 8043618172539944263818) (lf 103916399665309) (lf 68725987057749) (lf 3359035)) (node (lf 127005875364007) (lf 5973352521) (lf 62129454243913) (lf 3408241))) (node (node (node (lf 43433863667727) (lf 113261375242286) (lf 43433863667727) (lf 43433863667727)) (lf 62126769446957) (lf 132506252353737) (lf 133605831098546)) (node (node (lf 1253401) (lf 133056342933606) (lf 1253401) (lf 1253401)) (lf 35737953558553) (lf 53332287348809) (lf 3187075)) (node (lf 8117414155484147122316) (lf 1581243) (lf 139103322218701) (lf 3342661)) (node (lf 15637749927) (lf 1663051) (lf 59930564976683) (lf 3375485)))) (node (node (node (node (lf 11208302727) (lf 1966192) (lf 11208302727) (lf 11208302727)) (lf 129205167022219) (lf 1053962173263995018) (lf 68727060930637)) (node (node (lf 10403094675) (lf 128655343566906) (lf 10403094675) (lf 10403094675)) (lf 133602945163411) (lf 1089988771796639890) (lf 991335)) (node (lf 32437673631771) (lf 136901614182553) (lf 136904298930377) (lf 3408159)) (node (lf 53328528777241) (lf 106115557171361) (lf 123709622460577) (lf 3473755))) (node (node (node (lf 1138699) (lf 136349643374616) (lf 1138699) (lf 1138699)) (lf 15906218155) (lf 15906480269) (lf 1135037413930401964)) (node (node (lf 954862087519248530) (lf 123159127523406) (lf 954862087519248530) (lf 954862087519248530)) (lf 16443154611) (lf 14295916693) (lf 66528306077785)) (node (lf 102814874558611) (lf 1548349) (lf 990912328639266970) (lf 3195179)) (node (lf 1417385) (lf 113812943986823) (lf 56631493189671) (lf 3309929))) (node (node (node (lf 7453250302387237781643) (lf 100066161770526) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 97318524510351) (lf 53331750412365) (lf 7852679251)) (node (node (lf 100615582834823) (lf 126458467762266) (lf 100615582834823) (lf 100615582834823)) (lf 101717107957927) (lf 119311441748167) (lf 1711436585126035516)) (node (lf 85837127663781805736280076) (lf 139100906021021) (lf 68725987057693) (lf 3522875)) (node (lf 1035927981531660455) (lf 99135754527527676485877768) (lf 136905372803303) (lf 3539313))) (node (node (node (lf 113810124955783) (lf 113261912113206) (lf 113810124955783) (lf 113810124955783)) (lf 106114751783081) (lf 1080987069898670284) (lf 68727597867093)) (node (node (lf 88520954929301) (lf 136355146301546) (lf 88520954929301) (lf 88520954929301)) (lf 66524816023605) (lf 53332287332377) (lf 3326211)) (node (lf 1288047087694594070) (lf 1532087) (lf 139103053652125) (lf 3408201)) (node (lf 12416524425) (lf 12175256455500821782538) (lf 1630361895557480490) (lf 3506557))))) (node (node (node (node (node (lf 1138823) (lf 1294366) (lf 1138823) (lf 1138823)) (lf 58827831877675) (lf 113813212455051) (lf 129758144512170)) (node (node (lf 927837191354310794) (lf 128655075131446) (lf 927837191354310794) (lf 927837191354310794)) (lf 864788446912544936) (lf 12470512451469814947858) (lf 136905641320629)) (node (node (lf 101715094462601) (lf 138555109113976) (lf 101715094462601) (lf 101715094462601)) (lf 136901614297269) (lf 136903762043093) (lf 3383707)) (node (lf 10805829783) (lf 1433759) (lf 9298154428528259072156) (lf 3359055))) (node (node (node (lf 11208417415) (lf 86871619387416) (lf 11208417415) (lf 11208417415)) (lf 4094009387) (lf 5436448781) (lf 132507057873101)) (node (node (lf 14161207443) (lf 117660629778496) (lf 14161207443) (lf 14161207443)) (lf 3825639475) (lf 7852433491) (lf 942135)) (node (lf 50031738724379) (lf 1414163272303001642) (lf 9150562459341049888920) (lf 3178789)) (node (lf 123708011454623) (lf 1745097) (lf 1013430876934635680) (lf 3408225))) (node (node (node (lf 2885902347) (lf 105563585773596) (lf 2885902347) (lf 2885902347)) (lf 15906349229) (lf 1504246261309063182) (lf 1657386792527921200)) (node (node (lf 47830836387863) (lf 136353267253326) (lf 47830836387863) (lf 47830836387863)) (lf 16443220149) (lf 14832803989) (lf 136904835801273)) (node (lf 120407194820755) (lf 68723570860085) (lf 53332555817045) (lf 3506479)) (node (lf 30239724216359) (lf 127007486173319) (lf 127008828350631) (lf 3506539))) (node (node (node (lf 112161729912970) (lf 119857371365406) (lf 112161729912970) (lf 112161729912970)) (lf 11745419407) (lf 62128917192777) (lf 134706483716307)) (node (node (lf 118208171532423) (lf 126458870415456) (lf 118208171532423) (lf 118208171532423)) (lf 12282388647) (lf 972895731106496662) (lf 139104597410012)) (node (lf 121506840682645) (lf 139101174472861) (lf 139103053766869) (lf 3506497)) (node (lf 7046766631) (lf 14564335817) (lf 136905372803273) (lf 3211639)))) (node (node (node (node (lf 1105927) (lf 1572928) (lf 1105927) (lf 1105927)) (lf 10994736881380184383498) (lf 129207314800843) (lf 129207784521898)) (node (node (lf 1812111379) (lf 138550679928886) (lf 1812111379) (lf 1812111379)) (lf 1466419) (lf 133605361361107) (lf 139104933028053)) (node (lf 6789122479188201341064) (lf 136901614297241) (lf 123709622509721) (lf 3375385)) (node (lf 18144022470681) (lf 1441187618913452080) (lf 12986944727638820388896) (lf 3539279))) (node (node (node (lf 1122313) (lf 113259898847256) (lf 1122313) (lf 1122313)) (lf 3288702989) (lf 15906480331) (lf 130307900154029)) (node (node (lf 15944596496403) (lf 128655746220096) (lf 15944596496403) (lf 15944596496403)) (lf 4094107701) (lf 5973385237) (lf 13798705061769037660214)) (node (lf 50029859659787) (lf 12685107379) (lf 1558296054712647706) (lf 3309861)) (node (lf 123708011454617) (lf 47834058006599) (lf 15705358563) (lf 3514795))) (node (node (node (lf 13624254603) (lf 123155772080156) (lf 13624254603) (lf 13624254603)) (lf 26941189349391) (lf 114912858267791) (lf 132507057856689)) (node (node (lf 30238650327047) (lf 126458199326806) (lf 30238650327047) (lf 30238650327047)) (lf 3825655859) (lf 5973401683) (lf 1121530463204868280)) (node (lf 6862900449933387776138) (lf 68723839311917) (lf 68725718605909) (lf 3309875)) (node (lf 100616656707719) (lf 1035945575462789254) (lf 127558852591782) (lf 3342701))) (node (node (node (lf 43432789794827) (lf 131951999451166) (lf 43432789794827) (lf 43432789794827)) (lf 35737416622121) (lf 132505178595529) (lf 134156727894226)) (node (node (lf 7895918115861830975622) (lf 138553498501216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 828762948696850582) (lf 118211594469526) (lf 1139544861982818492)) (node (lf 8117288054694580748428) (lf 9298023808194401697964) (lf 139103053766813) (lf 3195205)) (node (lf 11879653543) (lf 14564270217) (lf 1117020816129196200) (lf 3449251)))) (node (node (node (node (lf 4764852231) (lf 1835104) (lf 4764852231) (lf 4764852231)) (lf 129204227498123) (lf 1053962173398221003) (lf 62129722712109)) (node (node (lf 5570224147) (lf 119859250413626) (lf 5570224147) (lf 5570224147)) (lf 133603213615283) (lf 133605092909203) (lf 1135041812513849524)) (node (lf 7969822190145161576584) (lf 106115288604825) (lf 136904298930389) (lf 3490077)) (node (lf 53328528793625) (lf 12953559201) (lf 12986944727638820388896) (lf 3424599))) (node (node (node (lf 110512261243017) (lf 126454038577176) (lf 110512261243017) (lf 110512261243017)) (lf 11879686315) (lf 14027432077) (lf 139104127393965)) (node (node (lf 99516339658901) (lf 138551351017536) (lf 99516339658901) (lf 99516339658901)) (lf 93091568025198314593337364) (lf 14564368595) (lf 8121032793)) (node (lf 87421711769747) (lf 12550824107) (lf 121510733439131) (lf 3309863)) (node (lf 368681) (lf 12027736550504451858438) (lf 7047274567) (lf 3309923))) (node (node (node (lf 11476885643) (lf 136349911810076) (lf 11476885643) (lf 11476885643)) (lf 1360112928808026126) (lf 114363102445710) (lf 132506722107568)) (node (node (lf 100615582834835) (lf 136353804124246) (lf 100615582834835) (lf 100615582834835)) (lf 3691405335) (lf 5839151127) (lf 1711436585663037532)) (node (lf 8043618172539877081226) (lf 139100906021045) (lf 53332555767837) (lf 3391803)) (node (lf 127005338427527) (lf 7047094345) (lf 66528037642281) (lf 3457393))) (node (node (node (lf 9961593105863866925062) (lf 136351119769646) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 62126769446953) (lf 8855446076609906966728) (lf 2007157)) (node (node (lf 31337759285257) (lf 136354877866086) (lf 31337759285257) (lf 31337759285257)) (lf 66524816023607) (lf 66526963769431) (lf 3195139)) (node (lf 8117414157133615890572) (lf 1581239) (lf 123709890863261) (lf 3211591)) (node (lf 12416589993) (lf 50033081294923) (lf 1630362445917470794) (lf 3391869)))) (node (node (node (node (lf 13355786375) (lf 1982578) (lf 13355786375) (lf 13355786375)) (lf 837765199746654346) (lf 1679437) (lf 68727060930605)) (node (node (lf 12013707411) (lf 131953878499386) (lf 12013707411) (lf 12013707411)) (lf 133603213598867) (lf 1089990970819895442) (lf 991319)) (node (lf 50029859676187) (lf 7084382990303170461848) (lf 123709622395033) (lf 3440927)) (node (lf 53330676293661) (lf 106115288670369) (lf 123709823844560) (lf 3490139))) (node (node (node (lf 1006739467) (lf 138548666662936) (lf 1006739467) (lf 1006739467)) (lf 12685025453) (lf 8707854109071898132620) (lf 1135039063399170220)) (node (node (lf 1237015) (lf 126457662455886) (lf 1237015) (lf 1237015)) (lf 12685090997) (lf 14832836821) (lf 66527500640313)) (node (lf 120407060603027) (lf 35738222026805) (lf 120960977617050) (lf 3326251)) (node (lf 1482921) (lf 127008023060679) (lf 6912794663) (lf 3342697))) (node (node (node (lf 95118293049483) (lf 102265185058846) (lf 95118293049483) (lf 95118293049483)) (lf 11879702695) (lf 53331750412361) (lf 7852679219)) (node (node (lf 118207768879239) (lf 128657491050586) (lf 118207768879239) (lf 118207768879239)) (lf 101717107957911) (lf 119311441748119) (lf 139104664527069)) (node (lf 88521223397525) (lf 106115557138589) (lf 123709890978005) (lf 3350935)) (node (lf 1035923583082487942) (lf 14027399367) (lf 132506789404873) (lf 3277173))) (node (node (node (lf 113811198697607) (lf 117659958689846) (lf 113811198697607) (lf 113811198697607)) (lf 132503030849705) (lf 1080987069898670280) (lf 68727597867061)) (node (node (lf 84122774184073) (lf 138554169589866) (lf 84122774184073) (lf 84122774184073)) (lf 35737953443865) (lf 66526963769417) (lf 3350935)) (node (lf 1288047087694594062) (lf 1532079) (lf 9298167940976811344076) (lf 3162443)) (node (lf 15637881001) (lf 12175328513094859710474) (lf 130307900334283) (lf 3539325))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24264048273101d 0x231c485c4630889 0xeaa486c90111da 0xf7c22a490f87ce) (w 0x37c006491188b2 0x2456400871a9227 0x24660be89178ec2 0x20ea48dc8010ec1)) (q (w 0x247648088eb0a06 0x20248fc13102f9 0x1c143b4492180a6 0xe5438187668ed3) (w 0x1fbc3f649238e46 0x249609888988fdb 0x32493c5ad0b91 0x144c1d54929892e))) (q (q (w 0x24b640087409257 0x226a497c1990b29 0x32498c8dd0262 0x24543d249338042) (w 0x1d5249bc181126b 0x246c3a047559002 0x24ee207853a9273 0x17c249ec3e90be1)) (q (w 0x8422b493f83ea 0x250e02a800c9283 0x115c4a2c42b121d 0x252640087d2928f) (w 0x1c924a5c4070755 0x199c30247258e0a 0x253e49687d2929b 0x1c824a8c2730729)))) (q (q (q (w 0x21524a9c7450fb2 0xd0c42649558686 0x37c27649578722 0x1a7434f88ce92b3) (w 0x23dc35488d692b7 0x4c40bf495b92b6 0x22324afc19912bb 0x21fa4b0c69f0d5a)) (q (w 0x258e4b088d70d42 0x22124a3c94708b1 0x23da4b2c69d0d42 0x25964b2888d0d56) (w 0x217c4b3c20904a5 0x66440b485b90b6 0x165435f864a92d3 0x1d843d287d3072a))) (q (q (w 0x25ae14f800c8d7f 0xa4c39387f10e95 0xd141c7474b8376 0x25be161869892db) (w 0x25c61ef83e709d9 0x6024b9c95302fd 0xa824bac197018a 0x8f437449778572)) (q (w 0x1d543b049798472 0x25f6312865092f7 0x168c4bfc4b71289 0x26062a0853f0b42) (w 0x1b424c1c1d50b95 0x1a0c33949858a2a 0xe4c48b8180930f 0x262e18881c29313))))) (q (q (q (q (w 0x1e9a4c6c51f0b49 0x1fd24c7c7f70ff2 0xc2c08749918e0e 0x264e3d787ac8617) (w 0x265e2c989958ece 0x16923c5c7d90f15 0x1ebc3c6499988ea 0x70a4cdc7470f1b)) (q (w 0x264438d499d86c2 0x264649a85928e37 0x1fe43b1417b82f6 0x50c006499f8fee) (w 0x50400649a1827e 0x1e624d2c13d1347 0x26a63d289a79002 0x1d5a4d5c7030eb5))) (q (q (w 0x26be38e89ad8ff2 0x225a4d5c9ab0f3d 0x1fd24d8c9a51342 0x265c1c949b3934e) (w 0xe8c37f8774936b 0x11b41d549b78e62 0x16942ba85711373 0xf0c22849bb8b42)) (q (w 0x26e62b089b8937b 0xeaa4dfc4950019 0x262a4e0c5750ae2 0x100c2a0498b862e) (w 0x142449549c38ad6 0x271624984e49257 0x9543a2c7010e89 0x1d0412a49c78eca)))) (q (q (q (w 0x2c0a947418e0e 0x11a41d5415382aa 0x27260a4800c82ab 0xa3c19449cb828e) (w 0x1e5e3f78796939b 0x1fbe32587050fb9 0x273e46386a110f9 0x274645386ad10f5)) (q (w 0x223a4e9c7050e91 0x15ac1d549d58d5a 0x21fc27b888c93af 0x1fe43fb49d99106) (w 0x1c0e38187228fef 0x70a391c5150d99 0xbdc47649db83ea 0x1ca24eec8831156))) (q (q (w 0x277e0dd87530fe6 0x2786466869f11d9 0x70a4f1c76d0745 0x1a7c45049e5862e) (w 0x1a8443849e7912a 0x1bfc39849e990ba 0xac43ba86ff8376 0x1a0c36642b18746)) (q (w 0x27ae49687a48e63 0x26541c949ed84aa 0x27c624a84e893df 0x22ca10cc2190c15) (w 0x22d2459c8b50d36 0x23b24f9c87b0d42 0x324fac8830d42 0x1a0c33849f78152)))))) (q (q (q (q (q (w 0x27ee2d6860693f3 0x1e1a4fec9c70725 0x28063d289ff9002 0x240a501c7f90f35) (w 0x115a502c8f90bba 0x1a0c3644a078786 0x282e3c587209413 0x283646985dd119d)) (q (w 0x283e0e685e10b9d 0x115c22880550101 0x114421683aa9423 0x14ea509c4690b46) (w 0x7542e74a158822 0xd141a18858942f 0x226c1a188509433 0x287649181809437))) (q (q (w 0x5ba4efc9df0609 0x254c0c04a1f8ada 0x18bc3044a2184aa 0x5d2304c4050422) (w 0x195a317c57d06d6 0x2352511c1ef03ea 0x195a512c6a90d46 0x1202513c3e707da)) (q (w 0x115c22c83e70856 0x28ae38087d69453 0x28b602c860b0b65 0x213c477855311b5) (w 0x8e4123860a945f 0x28ce21a863e9463 0x28d61d383a90901 0x115a400c8010f81)))) (q (q (q (w 0x8241954a37878e 0x271c1ca4a398696 0x28f64a786469477 0x1f0251fc42b0839) (w 0x18443294a419292 0x194c21a863c9487 0x246c3e04a458cae 0x291e24484e68f83)) (q (w 0x772524c1f7050d 0x267c1c841dd83e2 0x293640087f49497 0x32527c4890755) (w 0x2722528c0e701c6 0x70a4e4c0a301ce 0x7dc0e14a53846e 0x295e3f886f294ab))) (q (q (w 0x29660dd80050e4e 0x95a52dc2050416 0x1ec0064a5d8412 0xfbc01d4a5f80fe) (w 0x94c49c839287df 0x1bd4379800494c3 0x1bd61ef83ce8de7 0x115a531c7f70fa9)) (q (w 0x1bd422a4a658052 0x1fe43a146f588b2 0x20f23abc75714cf 0xe42534c2f505ee) (w 0x25ec1954a6b92f6 0x2284104887694db 0x29be23783aa90ef 0x1d72538c0a30019))))) (q (q (q (q (w 0x1d543fa47058e0a 0x15c02c860e8ebb 0x29d6207845894e7 0x29de02980550c1d) (w 0x1e1a53cc6250c0d 0x1c043b247879292 0x25261ca87018fae 0x77a53dc6250dcd)) (q (w 0x159c4eb4a7d83de 0x94a53fc53b13af 0x130434a4a3d947a 0x24ac06c84e69503) (w 0x52e0a5853e9507 0x1b9a542c7d90f89 0x1a52543c6ed058e 0x2a2637686e7058e))) (q (q (w 0x1f0a545c2090bf5 0xaec1504a8d8ff2 0x2a462378456951f 0x94a549c5df0ca1) (w 0x299c3e1494f929e 0x1db43f887908f87 0x1dfe3f8877e8f23 0x299e1d183fd0eda)) (q (w 0x167a4dcc55f1371 0x103c2a14a9588e2 0x2a66139881c952f 0x1b7254dc9091039) (w 0x1a643384a9d8c26 0x2a8617c88b4953f 0x13a41dc85050755 0xf841e64aa389de)))) (q (q (q (w 0x13b2552c4ef09d2 0x150a553c50b0772 0x184c3244aa98926 0x2ab61e184589557) (w 0xeaa557c3b90755 0xd2c4234ab18ac2 0x2ad625f83aa9567 0x2ade219897109d2)) (q (w 0x13b255cc3b908a1 0x7ec2f7497f92fe 0xeaa2f7c6510caa 0x142c1d54abb8982) (w 0xf142774abd8a0a 0x2b061ef83aa957f 0xeaa561c51d0755 0x6f41904ac587c2))) (q (q (w 0x2b1e10488908643 0x25c4564c4b90755 0x1b4416186969597 0x157c5584acd8d92) (w 0xa340de828a959f 0xa360c385a08517 0x2b462e986770d91 0x2b4e17885d30da1)) (q (w 0x17b256ac2b9063d 0x2b5e36486cd03fe 0x2b6637582470c75 0x11b40aa4adb8dce) (w 0x2b764a7864882ab 0x1d2256fc47108a1 0x1fd436e47498fde 0x295c3b647078e0e))))))) (q (q (q (q (q (q (w 0x1a623b6c3a3000a 0x295e37187ef858e 0x2b8602f836302d9 0x1682571c4750755) (w 0x6ea572c5a50866 0xf9c2d049b7936e 0x13043734ae78b46 0x2bae1f083ca95d3)) (q (w 0x16124f7c9ef0b21 0x11622c1c5830752 0x1ebc3ed458580b2 0x2bbe24984e895db) (w 0x2bc62b584090a81 0x19ba4acc92b12b1 0x123c29f8af3898a 0x2bde207845095eb))) (q (q (w 0x2be62f585110d91 0x2bee36481ff0d99 0x2bf627783e109d1 0x2bfe07280eb0019) (w 0x5f4580c9350b21 0x150c216853e9607 0x2a419a814e960b 0x2c1e063817c866b)) (q (w 0x173a584c7f90e39 0xcaa585c3e907be 0x4745838b0d935e 0x2c4628684e8961f) (w 0x14fc29d80590835 0x2c5612381c29627 0x167a58bc3510721 0x2c661d483a708f6)))) (q (q (q (w 0x1e6258dc4390c79 0x1632383c52d0e0e 0x2c7623184471402 0x195a58fc6130bed) (w 0x1a1c52a4b218bba 0x1e6e584879a94ab 0x2c260988531123e 0x147e28f85190755)) (q (w 0x2b8a561c5171585 0x47c2984ae388e6 0x90c58d4b2387f2 0x1e7258dc6570ca2) (w 0x1f163e287d98fb2 0x2c961fc85fd0a5a 0x5f2593c9350b29 0xb842e54b29823a))) (q (q (w 0x122420c4b2b8d8a 0xf0c2774b2d8756 0x2cc62a58530965f 0x2cce22b80231421) (w 0x2cd602c805108a9 0x14bc59bc9a90b21 0x2cee0fe803a9673 0x101459ec62b0c09)) (q (w 0x1eb657687ac967f 0x19c2576c2770c8d 0x175c5764b418536 0x1f5c3ec85328baf) (w 0x1f6614786728faf 0x2bb62ca8a010889 0x5f25a1c3190385 0x118c3224b45964e))))) (q (q (q (q (w 0x2d262f085ca968f 0x117c2ca4b4b83a2 0x2d3e3d38590969b 0x13aa5a8c23d043d) (w 0x1dd41d144eb879a 0x18fc0e98b488eeb 0x267c36e4b498386 0x2d5632686c896a7)) (q (w 0x2d5e31f823d0c1d 0xa845acc00b043d 0x2d7649a817c96b7 0x13a25afc4130019) (w 0x11425b0c4e50052 0xca25b1c455004a 0x1e1c3224b658696 0x13923c3c4631216))) (q (q (w 0xf3a5b3cb61079a 0x19225b4c45116c6 0x143456b4b6b88c6 0x2dbe286859e96db) (w 0x167a5b8c9a90b25 0x70a5b9c439086a 0x7c43684b75861a 0x19c25bbc5e50b96)) (q (w 0x7442e54b7985b6 0xa543384b7b8bca 0x1c1e54b7d8d0e 0x1dc41d14b7f8832) (w 0x191453186d68ee3 0x2e0e3d2858c9703 0x2e162e5802b0795 0xf1c2e84b878b92)))) (q (q (q (w 0x172449f85d09713 0x2e2e19982a0927f 0x115a5c6c5dd0d91 0x1a0c3734b8f8046) (w 0x2e4e098832c9723 0x14ea5cac40516d1 0x17b25cbc4090ac2 0xa543394b9983ea)) (q (w 0xc3c2924b9b8d0e 0x2e7e0988530973b 0x14a25d0c0450801 0x2e8e27284ef01c2) (w 0x1a623b9c7730745 0x2e963378675057a 0x1a020d3c1a715c9 0x14345b347e18fc2))) (q (q (w 0x2ea62f481c2974f 0x1e7a3c8c7910745 0x5342a1479f8f5e 0x1e6648d87989757) (w 0x132a48dc3a908f5 0x159c37344cb8172 0x2ebe2828b66975b 0x181c302805b0831)) (q (w 0x2ece2b886e69763 0xa0c0e14bb58d12 0x2ee62af893a976f 0x87a5ddc9c10dcd) (w 0x32199c3330472 0xf0c2724bbd814a 0x2f065de84e8977f 0xe525e1c5dd0ca1)))))) (q (q (q (q (q (w 0xc243664bc585ea 0x2a6e1c58a9a978f 0x18ba52bc4c514ad 0x15cc58c462f80c6) (w 0x284e1d28a129633 0x1237dc6fb0009 0x1bdc00246fd8dfa 0x1637c80048def)) (q (w 0x6ea37cc7270375 0x1cac0dd47278e52 0x1cae39681ba8e53 0xada0ddc72f0375) (w 0x1dbc1d142b78ea2 0x1cb63bd83dc8747 0x1aba1eec77d07b9 0x1fac357472f8fce))) (q (q (w 0x1abe3f286ae8ea3 0x1c4238ac7f90e29 0x1ebc38b47118f5e 0x1c663b587188e2f) (w 0x1c223b5c7f10f65 0x1fc439947098fe2 0x1cee3f8873a8e67 0x1ed2357c7f10d5d)) (q (w 0x1fcc3a6476f8fe6 0x1cf63f9873c8e9b 0x1bda3bdc7f30f01 0x1fcc39346f78fe6) (w 0xe8e3f983a28e4f 0x1dc2394c7e90e51 0x1f4400247718fd2 0x1cae3e8872a800b)))) (q (q (q (w 0x1dca37dc7a30df5 0x1d7c39c47738f46 0x1cfe3af873e8e73 0x28b237ec75f0df9) (w 0x63c587475f80ae 0x1e0634381c28efb 0x2d923d1ca030f11 0xb7c4bb47af824e)) (q (w 0x1ed600e81de8f67 0x19523e8c3430721 0xc942fd47e58872 0x1f9e3808648864b) (w 0x15023f4c2850385 0xa0c3f447eb8816 0x1fc62018b688fd3 0x2bca3f9c6310bdd))) (q (q (w 0x12ec33a47f98972 0x18cc0e14a2d8ce2 0x2c3e505817e95e7 0x15420e4b658896) (w 0x2f2e22b84511793 0x194432b82430c79 0x2b6656c8bb28c7b 0x14c25d9c34f0dfd)) (q (w 0x154c09386dd1366 0x1a145c64bcd8696 0x2f460ec800c979f 0xe4a38dc71b0db9) (w 0x2c8a5e9c3450e02 0x16a42fb4bd58aa6 0x2f665a9839297af 0x126a5edc0a70935))))) (q (q (q (q (w 0x16a433a4bdd815a 0x1f9e3f3839297bf 0x1d2a5f0ca630db1 0x120c3394be383d2) (w 0x2f7a5f3c28f17cb 0x2c6a5efc28f0906 0x9ac5ec4be98bba 0x177432886570c22)) (q (w 0x178411f828697b3 0x18c432886550dda 0x170457f84ee97d7 0x13bc1e4800c97db) (w 0x10ac29d4bef828e 0x2fc62b08b6f0926 0x2f3a5f9c3c909dd 0x1fdc36d4bf58a2e))) (q (q (w 0x1fd430886d697ef 0x2fee3b4839097f3 0x1c1a5fec9b30a5d 0x2d0a5ffc61307f2) (w 0x1e6c2974b438626 0x1b7430886549803 0x2ff436d4c0384d6 0x30161a5812717fb)) (q (w 0x115a603c78b0895 0x302602a8007079e 0x1baa605c9170721 0x8f431f4c0d86ba) (w 0x30465ab8604981f 0x1ef2609c0bf09d9 0x18945d84c158ee6 0x2cd45b1800c982f)))) (q (q (q (w 0x154c60245398a72 0x30661af81c2980b 0x306e30f861d136d 0x1b6a60ec6130c89) (w 0x199432e87af0eba 0xafc0e1465d8aa6 0x2b6e3478ada983f 0xfd4610c11b0a81)) (q (w 0x30462078c109847 0x13a2612c5dd170d 0x1c043254c278906 0x2b443254c29872a) (w 0x47c2a9852e95a3 0x30b616386ec9857 0x5dc0b9809d0175 0x30be01284ee813b))) (q (q (w 0x2f5a618c42d0c09 0x67c4f74bd78c22 0x1e463c884869867 0x14b261ac45f08ba) (w 0x5c1db4c3787f2 0x30e64c9858c876f 0x1de600b86fd0ef1 0xeaa61dc0db09d1)) (q (w 0x132a61ec57b0afa 0x2ba2265c6890916 0x6841c84ae9897e 0x31063fb86d6987f) (w 0x14b41d6848309c9 0x29c24f4c439216 0x1722622c4ed09ca 0x31261df8c478bbe)))))))) (q (q (q (q (q (q (q (w 0x3122625c3bf0b91 0xf7c3284c4d8b5a 0xfa43294c4f87c6 0x36c2764c518caa) (w 0x111c1db844498a7 0x31562d68ba4876f 0x19ba62bc5ad0c09 0x7442e74c598916)) (q (w 0x31663448c5898b7 0x19c262ec0e109d9 0x29c0064c5f8d16 0x189c204860498c3) (w 0x11245d0844498c7 0x2fce0758bf29743 0x1efa632cc490755 0x9c0ed47bf8dfe))) (q (q (w 0x31a61df84e498cf 0x1b6c635c98f0b21 0x31be4ca859098db 0xbb42e74c718722) (w 0x31ce1df85df15fa 0x70a63ac7f91749 0xf8c2e54c77857a 0xd0c6194c798ba2)) (q (w 0x315c2168bb09867 0xf242764c7b8b5a 0x31fe62784e498fb 0x25f2640c99102f9) (w 0x31fc641c3e707da 0x3640064c7f8c4a 0x2ac24e4c8581be 0x2b8c2d14c878a82)))) (q (q (q (w 0x9dc180896c9913 0xc0413b838e9917 0x1b6c33f867d1836 0x1874322467d8dba) (w 0x322428285a08c3b 0xe9c1ef8c449837 0xe9c1df8c44991b 0xe942ef863c991f)) (q (w 0x324e1ad81c29923 0x1f8a600cc0102f9 0x846304c958dfe 0x290e1358a42992f) (w 0x32662b685690755 0x18143078439181d 0xbc433b86ca981f 0x1da43fb83910db6))) (q (q (w 0x116c2c987b10f4e 0x39c63e4bd997b2 0x2f662ee8bd89937 0x2e8464ec77f13c5) (w 0x328601581da993f 0x1722651c6310dcd 0x13b2650c5cb1942 0x3282652c3bf0a22)) (q (w 0x172c5bb86d105c2 0x32a620483aa994f 0xeaa655c6270c09 0x1722656c5110a0e) (w 0x178c6254caf8bc6 0x32c60758c7c9897 0x32ce2e483e1170d 0x32d6291851b0755))))) (q (q (q (q (w 0x2b3265bc0c71689 0x17745c68cb9898a 0x12fc219890e9977 0xe9c2f38acc921f) (w 0x32fe3138650997b 0x1bb2643cc870a75 0x1b42660c62d1462 0xd141c84cc38636)) (q (w 0x331e09f853e998b 0x76a664c3450725 0x173401381f105ca 0x177465345cd89da) (w 0x1a4418386ca9997 0x333e2e686d0999b 0x102459e4cd1877e 0xe9c1f48acc967b))) (q (q (w 0x33562e985c899a7 0x70a66bc3070d99 0x1bb266cc62916ee 0x7dc3684cdb86d6) (w 0x337631285e90ca6 0xa1a66fc6910385 0x2f4c3254ce1846e 0x17b40df869697a7)) (q (w 0xda41b581c299c7 0x339e1a289ee99cb 0x335a65fcae3197d 0x2bec0e14cd78d0e) (w 0x292e52586da99d3 0x32425ecc34517b1 0x290c2fb4ceb87ce 0x27fc4d38c429487)))) (q (q (q (w 0xb6c19c82a09887 0x14ea676c2b90152 0x2e42677c439085e 0xd8c60c4cf18ad6) (w 0x124c6778cac9833 0x33d621983aa99e7 0x307267bc30f0d99 0xa5c3394cf988c6)) (q (w 0x33cc6784cfb8d0e 0x18dc0e14cf1995a 0x1ba41ae85808c6f 0x1ba2679c6831722) (w 0x18c45c84cfd8c66 0x2f743384cff8756 0x16b46254bdd8cde 0x340e2d68ca69a03))) (q (q (w 0x1722682c6270755 0xf845b44d078786 0x12dc49d4b6988a2 0x342e2018c869a13) (w 0x13b2686c4050755 0x2b5a4a0c3c51282 0xeaa687c3a70d1e 0x1dfc1ff4d118976)) (q (w 0x1a3c1d54d1393c6 0x345e31686e89a2b 0x342a56dcadb0755 0xfa43644d0b8752) (w 0x250e4a184569a33 0x2a2268dcc990a81 0x3112544c3ab0c56 0x115268ec3a70772)))))) (q (q (q (q (q (w 0x104c3078d1f80a6 0x342625f8d089a43 0x32aa691c3bb08a1 0x2ac29c4cab880a) (w 0x14e6207893b0a82 0x16024cec3651339 0x9dc37f4d25874e 0x34c0c04d2784ea)) (q (w 0x34ae153874a9a53 0x1f82696c02303b5 0x10b455a47e18ee6 0x325664a86809a5f) (w 0x13a2698c3e308a1 0x19ba699c49701ca 0x34de2458d358d0a 0x26f469cc42f0ca1))) (q (q (w 0x114269dc46b0bba 0x11ac5374d3d880a 0x34fe2f3863c94df 0x2ae26a0c3ab08de) (w 0x125c2744ab988de 0x340e2ee8d029a87 0x19ba5cac3a51729 0x2ba41d54d45891e)) (q (w 0x195a6a3c6251906 0x2f2422b4d4983ee 0x2f2a5e4c3c3137a 0x18f26a5c3a50772) (w 0x1e6c0c14d399a72 0x2b226a6c1310a62 0x34543664d4f885a 0x354e14786709aa3)))) (q (q (q (w 0x17da6aac7ad0b29 0x7645c443fd87fa 0x331e24c8cc69aaf 0x35660ec83c70b9d) (w 0x2efa6adc4b7093d 0x35761e184ed014e 0x357e2e483ed127d 0x1b426b0c2c30385)) (q (w 0x32ba6b1c5e5063a 0x7bc0ed4caf8776 0x359e21a83aa9acb 0x35a62f2830d0d95) (w 0x314a6b5c7ad0c95 0x25045084c539256 0x26ac1954d6d8772 0x35c61dc84e49adf))) (q (q (w 0x27045444d738926 0xf846418bca9513 0x1a443664c83874a 0x35de21c86e89aeb) (w 0x17a436183ab133a 0x34526bcc4bf07da 0x267437686eb0c62 0x2c2268ac5e70bd2)) (q (w 0x13141d54d7b818a 0x1b9c48786c89afb 0x168c28e89c09aff 0x10e43284d818b4a) (w 0x18cc5a14d838756 0x361e2348ac29b0b 0x34526c4c3190da1 0x130434b4d159af2))))) (q (q (q (q (w 0x19e21880669af3 0x24fa6c5c1270a5d 0x9c6304d8d8b5a 0x36461e284ec9b1f) (w 0xac2673c54b19cd 0x7a41178427095e 0x2232117c15d02b6 0x36c41442b18606)) (q (w 0x364e1a18392895f 0x36562a589971991 0x22344ec8503095d 0x16b430744af8b16) (w 0x365e1a8888e93b3 0x366627684b7128d 0x33226cdcabf078a 0xc0c6384d9d96a6))) (q (q (w 0xd341c84d9f8a06 0x1b6a6d1c2fd1b43 0xace1a683910566 0x3696136826f0df1) (w 0x369e1a28a6d1991 0x1bea6d4caaf09d9 0xeaa6d5c12b025e 0x167c6d6c5770ae6)) (q (w 0x36c62a68c329b5f 0x36ce19f82fb0721 0x36d6136826f0375 0x15dc2ba8d971085) (w 0x36de24b8b2e9b2f 0x19ba66ac5a919a9 0x16b46dcc4c1096e 0x36f603d84589b77)))) (q (q (q (w 0x1baa6dfc4b70935 0x7340e14dc18576 0x2ac625f8ab09b87 0x37162a080ab0a75) (w 0x371e28b8cbf1585 0x2f6a6e4c1cd0b95 0x26a42964bdb896e 0x111a6e6c5911b97)) (q (w 0x16b45ab4dcf9402 0xfb41d54b5798ae 0x16b46dd8cb31ba3 0xa5c34386709ba7) (w 0x1af635e86d69bab 0x5fa6ebc23f0ca9 0xeec1d54dd9823e 0x20d26eec9c31bb7))) (q (q (w 0x277617a89dd0a2a 0x11526efc393101d 0x1d7454e4de18102 0x14fa3aec34b1472) (w 0x14429e4de393ae 0x10442288459121e 0x32e665c86c89bcb 0x338e5668ce315ad)) (q (w 0x13b2538ca7109d1 0x9526f3c4e51b1e 0x8244a747498e92 0x10ac23c494f9556) (w 0xeac25f853e9bd3 0x37b653683929bd7 0x150c2a084b919e9 0x37c615e82a09bdf))))))) (q (q (q (q (q (q (w 0x115a6f9c6750cde 0x8f40e14a3f947e 0x25fe4bf84569beb 0x19d26fbc4951549) (w 0xaf433a4df98926 0x29626fdc4930cde 0xa8433a4a59844e 0x37aa6fdc4931bf6)) (q (w 0x7d40ed4deb960a 0x13ba6fec5c90ba2 0x6844194d999b32 0x27764ee88829bff) (w 0xf1455f84b709d9 0x380e1df8dfc9c03 0x18123abc757064d 0x17ea5a8c60f16a2))) (q (q (w 0xfb42e747c38f86 0x13a457e8dea9c0b 0x38261e185d09c0f 0x37ba705c37b101d) (w 0x116422a8e0d87be 0x38461df83aa9c1f 0x165a709c3c31bf9 0x16022cbcaab0f5a)) (q (w 0x385637586e90872 0x385e15182bd0d95 0x174c33b8be10c8d 0x1be25f0c6d10d9a) (w 0x9cc5e24e198e76 0x2ab44bf8b2e978b 0x24e4128497f8786 0x38761e185ce9c37)))) (q (q (q (w 0x387e1f683e309d9 0x2bec15f839d063d 0x14c111439d8d9a 0x8c01285d09c43) (w 0x13a41df8dea804b 0xefc2764deb89de 0x389625b83aa9c47 0x2032713c9c30755)) (q (w 0x12e42a04e299432 0x3c2715cbab093a 0x1272716c0070016 0xef4548449d8972) (w 0xeac2478de29523 0x38c62ee85ca9c5f 0x16842d2857302a9 0x38d603e8a369c67))) (q (q (w 0x341271bc3bb1381 0x92c0e14d05944e 0xf3e1f083ce9c73 0x2be09180af02b5) (w 0x70a091c5e70ca1 0xae419b86070c5a 0x38ee3668afb12ee 0x1bac29a8cad17b9)) (q (w 0x19c419b832f0c1e 0x1b2a71ec6830cde 0x38f46e8c9771ba2 0x19c433780ad1c76) (w 0x2e2c3064e3b8d06 0x1b9c374842d0576 0xd6c3744b8b8c56 0x25dc15c81c30c5a))))) (q (q (q (q (w 0x38ea71ec6cd15f6 0x2b45c58e3d1b72 0x2e2e34186710cde 0x6f40fb86570c7d) (w 0x25141f686cb063e 0x181c3078cb50756 0x374419b8dd506ea 0x19c433780ad1716)) (q (w 0x10bc30749459b72 0x1ab44094dd18c0e 0xf2471ec80b1c77 0x3410f81d70ba2) (w 0x2b419b82a10382 0x37f426e83ca9c7f 0x3906003821b1a42 0x38fa721c6ad1015))) (q (q (w 0x10d431385ed1c82 0xcdc15081bf074a 0x17b271fc0ad1ba2 0x96c13186550ba2) (w 0x10ac5ee821f09ba 0x38fc3028409081a 0x25dc0df81c10d96 0xe946e883370542)) (q (w 0x19c433780ad128a 0x9cc51e49459b72 0x204403a8806947b 0x192c23188109c7f) (w 0x118c6e785949c83 0x39161398a1c9b9f 0x224c431811d1091 0x21bc08e88549c8f)))) (q (q (q (w 0x15742c84e49913e 0x39360628a1c9c97 0x232a727c6290c0d 0x2832728c8810d5a) (w 0x1912506c8890d5a 0x116c5068e510fae 0x3401283c708ae 0x16d41fa85d30826)) (q (w 0x1c1e58dfc8faf 0x9cc4a44a0d8832 0x394e4e886451293 0x2384437811f10a9) (w 0x116c2e987d71ca6 0x341e3802508ae 0x74088818d0826 0x341e385d11b1e))) (q (q (w 0xc7c0ba8a0d0826 0xdfc1ba83391012 0x1fe424784bd0702 0x120c56b83ab1a6e) (w 0x183c6e88e4f05e2 0x181c12482470c22 0xae40e18977042a 0x25143648afb0d9a)) (q (w 0x1f5e338866f015a 0x21a41d9c3b30f0d 0x2194437886b10c6 0x28364b4880e8f0f) (w 0x2a6c01680bf1439 0x20241788e3f010e 0x22aa016ca0d03ba 0x22b445288a70766)))))) (q (q (q (q (q (w 0x343c3802d1162 0xe041bf83750b3e 0x2f746088535082a 0x19c433780ad12ee) (w 0x3902016c61107ea 0x77645888ab1212 0x28ac0ee8a9b1439 0x77650681810e42)) (q (w 0xece42e86ab10d5 0x35b44048e3f03ba 0xc7c05f81050b4a 0xe041bf83751c3e) (w 0xb41f485d305e2 0x178c1f183f107d2 0x183c30387d7074e 0x393c2e98b8b1ba2))) (q (q (w 0xae40e18977042a 0x25143648afb0d9a 0xb6338866f015a 0x161a0eec6ab1031) (w 0x5862cf85a502c2 0x22923c3c463088d 0x1914323846304e6 0xf9c1f486ce8faf)) (q (w 0x229403a8860914f 0x14dc25c849e928b 0x19c4516896e9a6f 0x39061f2803a9adb) (w 0x172a729c5ad0ba1 0x12e424d4e558b5a 0x396601a81109caf 0x84472dc62d0c0d)))) (q (q (q (w 0x152c2a688589cbb 0x398657186569cbf 0x398e44c854d1089 0x16aa732c6250ca5) (w 0x1112733c6ff0f72 0x125c552444587f2 0xeb4603879c954b 0x12341d54c078a5a)) (q (w 0x39a618981c2891b 0x2392735c3f91035 0x397e72f884d0aba 0x39b62d08ae50b0d) (w 0x1eea737c6830dd1 0x10e431d47bb8e66 0x2f9633b8be48c77 0x39c61d283a70b0d))) (q (q (w 0x21b2517ce5f145d 0x18ec3754e5f8c26 0x2d84076463b8dd2 0x9ec0e14e7389d2) (w 0x27044eb85809ceb 0x39de2628c3d0866 0x1b2c36683ed1731 0x10540a185409cf3)) (q (w 0x63422d85a49cf7 0x11f41d2847e9cfb 0x11fe1d4847888fb 0x164a73fc1f70ca5) (w 0x1fe42cf4e8188c6 0x19a42d84e839b72 0xe9c5718c909d0b 0x18946168a7a9d0f))))) (q (q (q (q (w 0x1ba473b86ec985b 0x3a262ee86529cef 0x1962745c059029d 0x2b8c2cf465983ee) (w 0x3a3e18686d09d1b 0x219a748c6910dcd 0xfe42984e9387f2 0x3a5e2ee886a9d2b)) (q (w 0x127c62280090799 0xda61b486ea9d33 0xb274dccad1b7d 0x1b9a5bcc5ad16f2) (w 0xfb42f8456b8ad6 0xa4a74ec6c703fe 0x1cdc3a781cb0372 0xcac00a80990df6))) (q (q (w 0x1d541288253064e 0x8241c78761125a 0x94c020832a8373 0x1d84020c92d0eaa) (w 0x6e6104838f0372 0x17e2020c2090081 0x152c43347378412 0xfb41f089268e9f)) (q (w 0x3a862f285ca9d3f 0x6f410885f11941 0xf2c004849a9d47 0x3a9e20a800c9d4b) (w 0x3aa631385df0755 0x3aae0ea837d043d 0x13b2756c5e30755 0x103c22a4eaf85da)))) (q (q (q (w 0xdc40e083729d63 0x16841f48d7c86e3 0x1b3436885a515ca 0x19ac05682a286e7) (w 0xe9c48d4eb3857a 0x3ad624186749237 0x2d9a75bc3f911fd 0x362a75cc4e507c6)) (q (w 0xea75dc4830f3e 0x147c4cc4ebd87d6 0x1aac74b4ebf874a 0x38fa74bc85d13d2) (w 0xba46f84ec188e2 0x122c274866f014a 0x34126f8ca2d1b72 0x1b4452286cb0982))) (q (q (w 0xe9420e89109a0b 0x3b162f48a449d87 0x3b1e27283e30da1 0x3b261be838510bd) (w 0x1bb24b4c969100d 0x118c43e4ecb8c56 0x15944c04ecd9112 0x168c28281549303)) (q (w 0x3b4655e85a49d9f 0x21f2769c0b70231 0x1a4c1d54ed580ea 0x70451984350dd6) (w 0x1bac21a8aba8d27 0x2aee1f3890f1cee 0x26d61a1819f1369 0x1492558c50b1561))))))))) (q (q (q (q (q (q (q (q (w 0x2f6a76bc3a50752 0x2ac69b4bdb89be 0x19e02780669a6f 0x203a76cc3771015) (w 0x1a245d64edb92d2 0x132e28484ca975b 0x320a646c3e71919 0xe2c4ee4c8387ce)) (q (w 0x27762888ec68717 0x3b12509c3a91425 0xe943f84ec5837a 0x3aae75582ee8fe3) (w 0x21e04380070111 0x3472044c57b0995 0xd2c32e44cb8a22 0x367e0d08d9e8cbb))) (q (q (w 0x30ba54fca2d153d 0x240a74c2f8042 0x1aa444d4ec7800e 0x249c2d68b849dbb) (w 0x3b7e4c98590970b 0x2dd2770c3f91799 0x31e42f84b75860e 0x153440a4ee38b96)) (q (w 0x38bc4eb87ea9dcb 0x181402d821e8fd7 0x1efc2ed4e2f8c0e 0xb1e16386ca8f7f) (w 0x3b9e00384130de9 0x17f2774c3f90a65 0x10f431e4eeb87f2 0x12ec274443d8ca2)))) (q (q (q (w 0x3bbe05180ec9ddb 0x30ac778c9b30db5 0x1f163e285fc9de7 0x92a77ac5771579) (w 0x1a5a032c63900ca 0xfa469846398976 0x124c33746978bda 0x3bde2498b609a63)) (q (w 0x2eaa77cc0c30df9 0x298c5554efb882a 0x349c3ba4a63953a 0x13bc1f08ab49dfb) (w 0xf242e74ab589d2 0xfa41f386d09dff 0x14bc5f286da9e03 0x35e66bc86d097cb))) (q (q (w 0xc643654f038d96 0x2aa2734c6cb1cd2 0x32782c05700b6 0xc7c3664d5d9aba) (w 0x3c2626c81809e0f 0x1b8636586e10ca5 0x3c2e3688abb0cad 0x1952786c2850bd2)) (q (w 0x1a3c1d586311cee 0x3c3c68a86cc9e1f 0x1b2a68acf0b0bce 0x2132327c6e90c9e) (w 0x5fc4ae8f0b823a 0x8243e189669e1f 0x193e3278d148f87 0x193a788c5dd1941))))) (q (q (q (q (w 0x34541418f0d19be 0x214a68ac99d0c9f 0xc9c1948209023a 0x3c36787871d135a) (w 0x206a789c6830d95 0xfe446d4f158412 0x4c47854f17917a 0xa142f486e09e17)) (q (w 0x3614327c64f1a2a 0x34561fc8b088dc3 0x2d826c2cb430c9d 0x1b1467e4ac99592) (w 0xa0c327865319fb 0x193e3708d8506ca 0x20c2370c6ab11e9 0x200a418c0d3018a))) (q (q (w 0x4c44204d85833a 0x47c4224f19824e 0x217c06388949e37 0x31c43f4f1d9056) (w 0x205a418c8311052 0x254c4ae4f1f832e 0x140c2c64f2184a6 0x3c964f582529e47)) (q (w 0x111a793c1c91441 0x381a794c2531336 0xfb44e24f2b8926 0xf9c4e24f2d87c6) (w 0x104475c4f2f87be 0x19cc2e080a5001a 0x13143fc8ef7138a 0x2aa479683ab1a5e)))) (q (q (q (w 0x124c29f8b051e56 0x3a0403a89369e63 0x3cce14b8c5e926f 0xe4a72dc2151cb5) (w 0x6541c84f3584e6 0x79c2ed4f3785ea 0x17946c44f398b72 0xc5418380ec9b13)) (q (w 0x22f279dc00b000e 0x1d45104f3d80ea 0x2a6448488b09e7f 0x2d4e5a9896c9213) (w 0x21aa7a0c5770a3d 0x3bca7a1c837032a 0x19ca779c3510aa6 0x294274429b8536))) (q (q (w 0x26360d2898c9e8b 0x14c2190c1c10641 0x15543b94d6f9ade 0x3d261818c3e9e8f) (w 0x18725d9c34d1765 0x10c107461d88ca 0x15642aa87749e97 0x354e33b8d529e9b)) (q (w 0x3d2e1288f4b04a9 0x3d1a5a6c4ff1699 0x1d5c1284f478ab2 0x3d3e3db85aa8eaf) (w 0x19e633c867f1ccd 0x1efa33fc1d71711 0x540e541ed83da 0x16525c4c25104a6)))))) (q (q (q (q (q (w 0x399e233864507b6 0x16327a7cf471e9d 0x118c53346bd8d7a 0x399c2a585590aaa) (w 0x28ac4c98a9d1556 0x1d8c3b287670fee 0x2e22533c6130726 0x52a5c4c6f90e66)) (q (w 0x7bc650414b8932 0x3d4e2088d8e9ea3 0x3b7a7aac40f16c5 0x1b6c52587fd0d76) (w 0x1ad43598c709dbf 0x308c2fe4c719dbe 0x308e3aa88010656 0x1b2a096c12d0de5))) (q (q (w 0x14843664edf8bba 0x16b40e68ea09eaf 0x3a863f88d40839b 0x189c7acc4050c15) (w 0x189c204860a9eb7 0x3d7e0c68a4a9ebb 0x3d8633a8a2d0935 0x3d8e36e85f50a61)) (q (w 0x2ff6241867717f9 0x2f927b2cbf515c5 0x27925f2c7f71406 0x26bc0c149e586c6) (w 0xc4c3664f678656 0x33c3794f698d0e 0x3db61f8803a9ed7 0x23400983d50ed9)))) (q (q (q (w 0x1b6c213803f096a 0x5fc0be85910b26 0x264c3fa815d02b6 0x1d6c3aa87170e06) (w 0xd2c08e855d0652 0x4c42a58c80807f 0x1c5e2328efc884f 0x2c8a254c4a90f21)) (q (w 0x31444eb4efd8f36 0x3dbe0aa859e98a3 0x39827b8c54d1b15 0x1a0c3754f738bce) (w 0xe4416783289eeb 0x3de622d8bc29eef 0x1d5412882d5064d 0xb443ab4f7b925a))) (q (q (w 0x3dec3b0896d059e 0x10e41d54757868a 0x4b27bdc655144e 0x4b637c81298252) (w 0x2b0a065c0cb1ed5 0x3dae2d185a50aee 0x29ba7bec6310755 0x16b45c54f7f8d1e)) (q (w 0x3e0e5858a929f03 0x1bee038806d0df5 0x1baa7c2c0ad0541 0xf5c2ed4f878d12) (w 0x8b411986490c8e 0x3e2631286548bb7 0x3dea7c5c83110c9 0xc6c7ab4f7b897e))))) (q (q (q (q (w 0x3e3e4a982529f1b 0x3e462a5813117c9 0x183c53b80571c1d 0x4c44e68f909f27) (w 0x3e561fc8b9e9f23 0x182a6a2c6851a89 0x17ea7cbc2370486 0x824309804114ce)) (q (w 0x9cc1c987611002 0x8241934041868a 0xc9c04c8d2a94cf 0x2fc48f40998656) (w 0x235634d88d49f33 0x30f206bc0d70019 0x1cc47898f7507da 0x17b41f686cc9f37))) (q (q (w 0x317a7cecccd0d22 0x3e862d68f9f852a 0x3e8e51584630c95 0xc3c2f185230da1) (w 0x3e9654685fc8a47 0x2a2a7d3c07512b9 0x34143294a8b87f2 0x1a7c35289049a0b)) (q (w 0x6044a982569f53 0x3eb65f2871c9f57 0x2d727d7c54b1029 0x2d7659c859109ae) (w 0x2d7426784d31801 0x3006026817496bb 0x37427d8c54b0db5 0xd444244fb38b5a)))) (q (q (q (w 0x3ede33b8bf69f6b 0x3ee6335866d0059 0x3eee123823f1d11 0x20727dec6a5103d) (w 0x3f064088fbf88c6 0x207a581c11f1605 0x1aa44424fc3852e 0xfb42924fc58d5a)) (q (w 0x3f1e36686cb097e 0x202c7e4c2f51005 0x3b5676a885c9f97 0x20a2722c0751c89) (w 0x20b2158ca690562 0x209a534ca691542 0x32626688310192 0x31c550c0750301))) (q (q (w 0x1a4418a86cc9f9b 0x3f463418bdc9f9f 0x33a27acc62b1eb1 0x34343024ce98d06) (w 0x35437b870a9fa7 0x3f566d58db48e17 0x202a581c54d1605 0xe447ebc82105ee)) (q (w 0x2dae1398b6a9fb3 0x377e3d887691bbd 0x1eb65b587ad1d01 0x35ae2318d6b1d01) (w 0x208a7edc3f91661 0x5fc4034faf9f5e 0x1d3e3a788729fbb 0x3f7e42a83511205))))))) (q (q (q (q (q (q (w 0x3a047f0c99512a1 0x3f9677e8dd89fc7 0x2d727f3c7251bb1 0x1aa440c4b5d8262) (w 0x22ec09388489fd3 0x277e15389de9fd7 0x20827f6c1fb050d 0x93c1954fef8d3e)) (q (w 0x93e3b3875b0726 0x3fc642186a110ad 0x5427f9c5dd0da1 0x241a0a8c0070012) (w 0x55a7fac85706a2 0x240a7fbc0070012 0x4c44064ff99b4e 0x3ff634786cc9ff7))) (q (q (w 0x3cfa43bc87711f9 0x1d0279fc2d105a6 0x3dda3a0c76105b2 0x1c7448a89ad0ec2) (w 0x18b41b58e6e9eef 0x23a2800c1c31fff 0x67c40250039e2e 0x3ea446a88d6a00b)) (q (w 0x35e06e80d691ab 0x21ba46bcbd10b5d 0x2f462e98e9719f2 0x9442d48fa50e85) (w 0x1a1c3664fa5838a 0x230a803c3151f53 0x231a804c8c10c26 0x2362805c87d05ee)))) (q (q (q (w 0x1aac43f49d593aa 0x240243fcfc5119e 0x17943654fc59d02 0x1a9447a500d863a) (w 0x21aa467ca25119e 0x2122512c8710d3a 0x7cc3da500f833e 0x23fc2a588de83e7)) (q (w 0xdbc122816e8f6b 0x19c40568976848b 0x37a45e150118cde 0x40560e981c2a027) (w 0x3f4e1d5862b1fa5 0x211a80bc6870d95 0x8245c950198326 0x406e3188bc29727))) (q (q (w 0x2e7a80ec54d1645 0x14ca3e2c2090f8a 0x1b5a1fdc12f07f6 0x7ec529501f9366) (w 0x1a9c3518884a043 0x2214370888a910b 0x408e353880a8dc3 0x64c812cfe70f41)) (q (w 0x267280ec075203a 0x26446ec50278bca 0x1a8444050298a9a 0x3c54406502b91c6) (w 0x40be0c98804a05b 0x40c60e083610c75 0x3f72819c1db1dc5 0x259c4604fdd8e4a))))) (q (q (q (q (w 0x40bc40350359126 0x227c10488faa05f 0x208c4a7881ca06f 0x241a4a7c80d1036) (w 0x21ca81cc88f0d42 0x2f5281dc86d17a2 0x1d442f5025a04a 0x1a8c478503d9126)) (q (w 0x41066ec8806a07f 0x202c821c6a11041 0x279618889e4a08b 0x411e43c86a11141) (w 0x2b76101861115b9 0x2a72824c69f118d 0x684458504b8fea 0x65c416504d9076))) (q (q (w 0x684413504f8332 0x1a8448050518332 0x1aac41b50539112 0x3fbc40950559052) (w 0x415e0cb88029fdf 0x416634f80c71079 0x416e4178503118d 0x35d282ec5031141)) (q (w 0x3b944024d75860e 0x36166c288049dcb 0x417e4ec823d18ad 0x418641f8503120d) (w 0x418e3928fa7100d 0x232282ed05d1055 0x201a832c8490aba 0x13e446c5057a0ae)))) (q (q (q (w 0x1d46ec5067907e 0x2472834c8591192 0x16442c9905b08c6 0x412445c491d8b16) (w 0x232c35488dc9173 0x416e35488f8a093 0x1a7c46548d991b2 0x402446448cb91c6)) (q (w 0x20bc0ce8848a0d7 0x234c34f8900a0db 0x20ec0ce8854a0df 0x232480486dca0e3) (w 0x5cc26380baa0e7 0x17ac292507582da 0x17ae78987311b72 0x6040be80751c8d))) (q (q (w 0x92420c860ca0ef 0x13ba11dc23b00c6 0x138c2e850798b8e 0x13f42808790a0f7) (w 0x2e4c29785910136 0x10844d68a030f4a 0x2c24213871d122a 0x4c42a58197123e)) (q (w 0x228c09888e48843 0x41fe6af84eca0fb 0x2052840c4330afd 0x1a7445050838262) (w 0x3fec40a50859136 0xea4294508782fa 0x422e3ae8848a113 0x23d634d869d11e9)))))) (q (q (q (q (q (w 0x423640c869d1041 0x14f2847c6a31209 0x1a6c410453d8286 0x424e3518818a123) (w 0x2284483803f10ad 0x41fe1e1907ea12b 0x425e451820911fd 0x2efc6478f531379)) (q (w 0x341c6af893f127a 0x23da49fcee30786 0x23ca47ac8f5211e 0x1a8c46248f78d46) (w 0xf0c27648c5917e 0x423e10e860e9ea7 0x1d481e81311175 0x345a84cc18102fa))) (q (q (w 0xf842944d1786ca 0x39e284dc4e909de 0xf0c4a34e798d06 0x427e1df8c12a13b) (w 0x1a52731ce63112d 0x3234aca811dda 0xeb45d14a819962 0x29162f08a449ddb)) (q (w 0x2f2a850c1bd050a 0xf0c4de8655085e 0x42965998e08a147 0x2bae01484e115d5) (w 0x429e0d48c190741 0x42a6422811f112d 0x77a855c69d1031 0x247c42650ad8056)))) (q (q (q (w 0x7ec2e550af9652 0x25cc12950b183a2 0x42ce352886492e7 0x42d647886a911a1) (w 0x206485bc6a91025 0x42ee5378454a173 0x234a85eca9d1039 0x238285fc83b09f2)) (q (w 0x1aa446950c1953a 0x1aa442550c391e6 0x13e444a484b90a2 0x1a7447148959056) (w 0x52479550c591ba 0x432634e88fca18f 0x322484c24d1211 0x15c456c40c9859a))) (q (q (w 0x3dce1d38f7295b3 0x176a01fc193007d 0x16b433741b7836e 0x2b663448ad88bb7) (w 0x2d4a669c3e719a5 0x64c5814b53868a 0x40a60c990289607 0x206a23fc3a708fd)) (q (w 0x1a9440950cb8c26 0x433e0938852a19b 0x2162868c61311d1 0x63c42a50d3824e) (w 0x63c40250d590de 0x146464450d79006 0x158c2d145198b42 0x43660ea8ee29913))))) (q (q (q (q (w 0x202286dc7251e1d 0xde440450dd8706 0x40be8178816a1bf 0x43862d28ebd0231) (w 0x304a86ad0d51075 0x42544764c13875a 0x182c12e8454a12b 0xca45f38d8a84bb)) (q (w 0x2d9a871c755134e 0x7d449f50e58916 0x24fe6838e0920fe 0xca283fc4930a75) (w 0x43a61a590e7823a 0xeaa875ce230755 0x2b947084c6998d2 0x120c5b350ed89da))) (q (q (w 0x3b045038e3ea1df 0x1c947cc4a0780d6 0xf0c23890a49f33 0x43c674383aaa14b) (w 0x1d2c39a80010395 0xaa40f180018e4e 0x2e4c1958257045a 0x1d14116c20912ce)) (q (w 0x4c438e8721135a 0x1c9e42d886c8553 0x201a39ac28f1725 0x1a74476485ba1ae) (w 0x26a474a50d791ce 0x49c2a68e8121e7 0x3c647858866a1eb 0x43e60938e94a1ef)))) (q (q (q (w 0x43ee478822d11b9 0x43f603a82a91f4d 0x21824f8c0e513e1 0x20aa87fd04f20a2) (w 0x3712880c8910342 0x303c6e25103881e 0x1a744565105881e 0x44260a18d1aa20f)) (q (w 0x23ca885c4630889 0xddc407510d8d3a 0x44461818802a21f 0x389a377c6110ddd) (w 0x386c1c94e278772 0x444e3b489509c37 0x444a6aacd550c95 0x16546aa87b10d72))) (q (q (w 0x2524325511384e6 0x252613986b70d76 0x218288ac40f16a1 0x13a44095019a032) (w 0x344a27bc4f109ee 0x344e298852f094e 0x16f612b85bd0895 0x426a88bc0e11005)) (q (w 0x121c06a84a301ea 0x1bf400287950e1a 0x247c4ae8013012e 0x2ce43d884830e4a) (w 0x16098858b0b22 0x4c03b87090df1 0x3a0413b8275067e 0xe541c8891f12ba)))))))) (q (q (q (q (q (q (q (w 0x269c3b487250f4a 0x1de098852f0f42 0x3561ca86b90c95 0x210207ac48b0ce5) (w 0x128e80c819f0332 0x1c26452819910c5 0x21aa386c56f0a7d 0x43a3cac8ad0332)) (q (w 0x367a1f7c11307de 0x21dc19550198686 0xa7424c8674a137 0x1e8e3d18444a233) (w 0xeaa68fc05b1a3d 0xd1463847f38fe6 0x1fca88ec54b2237 0x1ec26a5ca6f1a96))) (q (q (w 0x3e662c880051f32 0x237288fc08b0019 0x1b9462851218d3a 0x448e51181de98a3) (w 0x23e26e0c2bd1b81 0x421434e88ad2236 0x449e1358cc8a24b 0xbba894ca6f08a1)) (q (w 0xafc1b65123a246 0x2a40558674a257 0x44be0d08802a25b 0x44c64368e9510c5) (w 0x203a899c7f90afd 0x2fc5505005a00a 0x3ad61478eb4a26b 0x44de4d683451f21)))) (q (q (q (w 0x299a032c37100c9 0x100c5614371851e 0x103c6f78af6a273 0x380424f8abea277) (w 0x18ac5dd513d8012 0x3a741774bbb874a 0x44fe704866d0b9e 0x115a07ac68901e9)) (q (w 0x1a145b6514180aa 0x45164e0859ea287 0x11a40aa848b1545 0xa7424b8674a28f) (w 0x2c0a68e2aa293 0x2a9c2468aa29c57 0x2a8e2718542891b 0x34728a5c40b0a75))) (q (q (w 0x12f40884d1d8a16 0x453e669847aa29b 0x15026fbc0e51bed 0x271a8a8c411166a) (w 0x2c4a4e3c95104e6 0x43a4449514ba296 0x173a874c8631092 0x45561df91539d5e)) (q (w 0x122c5df51578bbe 0x456e101860aa2b3 0x38aa538ca710a7d 0x3247c54e2b8822) (w 0x11a456c81548193 0x740ed4f8b88e2 0x173c1f98a2304be 0x20228aec5df0cae))))) (q (q (q (q (w 0x184c620515f86fe 0x26f42168bc89883 0x2e946a78c0ea2c3 0x1cc473851638ff2) (w 0x2e5a8b2c1ab020a 0x14145448abd0926 0x237c3ae88969513 0x459e567859e8ebb)) (q (w 0x48609081250de5 0x4961d4848f1625 0x62a8b4c19b1009 0x38c6a1516b80f2) (w 0x45b6003841c9a87 0x2a72273c3c109cd 0x38444e2516f86a2 0x2bec56a8670a2e3))) (q (q (w 0xbd440551738d9a 0x45de2ee8cb2a2eb 0x227444f916f1145 0x7bc7625179908a) (w 0x3b1678885dd0b96 0x2e9a8bdc1a50b41 0x45f62868bcf0916 0x11628bfcdad0b41)) (q (w 0xf7c2725181883a 0x106e215841aa307 0x16828c2c3871011 0x49228fc4690a3e) (w 0xd145315187959e 0x462e08d8328a313 0x46365b385ad1be5 0x30ea050c0a10175)))) (q (q (q (w 0x2b9423d518f8972 0x45c16080bca323 0x10d430251938222 0x45a68b48802a32b) (w 0x465e415819b1089 0x3a528ccc6a1110d 0x224c44e87a38f46 0x29a443d519b912e)) (q (w 0x232474a88e494d3 0x434c472519d91fe 0x105e2168416a1a7 0x237a535ca6b0655) (w 0x467429790c1a182 0x21ea8cec7f71406 0x21844a288ad1e4e 0x1e4c0f4872a9e4f))) (q (q (w 0x121c66482b3044a 0x121e1c886db094e 0x22dc3c9c6131dc1 0x211c45488af114a) (w 0x1e4c4374ee19162 0x219c431886d1082 0xca404d8486a33f 0x20128cec32b233a)) (q (w 0x1e4c41951a18322 0x63c86a8839105e 0x47c8cd4793a33e 0x435642f8897108a) (w 0x22fa8cdc1310a5d 0x466a8d1c8c70d3a 0x469e48f91a58f36 0x2fc2418a25218a)))))) (q (q (q (q (q (w 0x387c2f385df09ca 0x166c58d8dad07c6 0x2b8c2d28545031a 0xd1433e51a98ae6) (w 0x1d8445788fd11f6 0x1c7448a83f90fee 0x2a728d5c91f1612 0x206c40e880f068a)) (q (w 0x120c8cd89a70fea 0x46ae8d580bf09d2 0x46b643d86ab1159 0x14b43d087691992) (w 0x42028d7c81b07f2 0x1a8440551b188fe 0x3c5c6bd8868a367 0x35ee44188e9106a))) (q (q (w 0x46d644086ab11b9 0x415c41a8f1f10d1 0x221c35588f09e3f 0x345421388e8a0af) (w 0x1c2638488bca36f 0x46e64748199115d 0x1e8a8ddc1991151 0xd1485e47a38262)) (q (w 0x46f604a874aa17b 0x7a413a82a705a6 0x33241c8891f0652 0x1ffc3b487250e0a) (w 0x2294098834520e6 0x46fe43188c31176 0xd145cf89b31539 0x236c4748f1710d2)))) (q (q (q (w 0x219a8e0c8ab11d6 0x46e443651bba376 0x269c3fb8f62a387 0x29ac66287610ec6) (w 0x20bc6d683031fd6 0x143c2858345118e 0x232445d88a50a1a 0x47162a288bd1182)) (q (w 0x203a8e3c9a71d29 0x22da8e4c26b1992 0x1da48e488591b26 0x9ac78c8e950f42) (w 0x3dec6d688151036 0x472e2a285990a16 0x36b4417819b1091 0x22f4452850f0a16))) (q (q (w 0x1fd454e9052a39b 0x36b477051cf934e 0xfe478c8d6ea3a3 0x219c0c8884ca3a7) (w 0x20b40c78860a3ab 0x36b442d418f908e 0x475e76d850f0a16 0x467c8ecc1951049)) (q (w 0xd2c6b751db8f26 0x477e1fc91dd824e 0x20e26ffcdff1151 0x165a8f0c8af0342) (w 0x165e67388b108c6 0x7a4253861b1929 0xacc6628fb10dba 0x184c19244a7868a))))) (q (q (q (q (w 0x165c25388b1153a 0x1da474a83f90a5a 0x1e9440089a70f62 0x129e2c887a70fee) (w 0x165e45483452181 0x118c61ccc390ff9 0x339a860c8e10b2e 0x232445d88a50e12)) (q (w 0x3e5443051e38b16 0x269c66488a9115e 0x16443d887a50ed2 0x232438491bea3cb) (w 0x2e7c88e8860a37f 0x1e944d383f9094e 0x25c243511d8b22 0x247c8cd83450656))) (q (q (w 0x447443688af0262 0x1c9438289a70fee 0x1ec43d287a70ed2 0x30e454e44878b22) (w 0xd140cc886f08c6 0x2e7c4d4858c9873 0x30e4458886108c6 0x430424391c307f2)) (q (w 0x466447e44878b16 0x21ba88ec3771873 0x3a528ccc8e11f2a 0x20044d383f9064a) (w 0x45e44d98bd4864b 0x470e451889d108a 0x26628f3ca010b21 0x161a8f4cdad0346)))) (q (q (q (w 0x31ec2d684390ff2 0x8248ee8804a3d7 0x477a8f6c81b07f2 0x47b440a51ef8412) (w 0xe1c40488110a8a 0xfe450c8d6ea3db 0x239445b90d3212e 0x20442a291ed11fe)) (q (w 0x47a419183871012 0x17a46704a1986f6 0x17bc305865521a7 0x166c5b9842d197e) (w 0x2d9c25c8e6d0b0e 0xdec1c38e7123d6 0x438a50cca1923d2 0x331452587610cee))) (q (q (w 0x1ad477951e98696 0x20bc07084e90906 0x402e463900b0606 0x19dc2ee90ef1de5) (w 0xbc480586cd0da2 0x3d9a805c19123d2 0x13a45b380bf140e 0x1d6c3cf8d8b0906)) (q (w 0xde44048a390412 0x23041a5900b114a 0x22ec43188491fd6 0x3f5c8f44a079192) (w 0x3c644f48ff10322 0x8248e94f678706 0x3e9c1478faca017 0x214c03a81911e1a))))))) (q (q (q (q (q (q (w 0xd1478c900b10da 0x120c13591ae9f5b 0x6345b98b670caa 0x2b8c736858717d2) (w 0x20247b3917d0706 0x15147388a071f5a 0x472432a4f679432 0x39b42c3818d16e6)) (q (w 0xe0c4f9917d15c6 0x1e8480587691012 0x22bc4238e950696 0x39c45038f191ece) (w 0x3d9e40a85451432 0x16ec0f182d90001 0x259c0c1844b04ae 0x21045c985fd00ea))) (q (q (w 0x1c94382878b150a 0x47741a3834913a6 0x82480587a10f3a 0x447478c83f91d2a) (w 0x28e442040018cb6 0x1c94382881b1f4e 0x2d9c241852f0f42 0x2b8c7368be9031a)) (q (w 0x281c78c800122fa 0xde440485451ce2 0x208c40a8a191ece 0x70c183838883c7) (w 0x8dc1cd825b0d9a 0x182c32a85e90cce 0x10b465f85ef0c0a 0x39b42c3859b16e6)))) (q (q (q (w 0x78c8f58b670972 0x78e50c83231ce2 0x35bc2cdc131100d 0x281e10483f9068a) (w 0x21844ae879b173d 0x38fc40d83f9140e 0x31448c4a07902a 0x1a1c18f49199e6e)) (q (w 0x3dcc36486d104fe 0x36b462689650bce 0x36b44cc83830356 0x3d9e355888096e7) (w 0x26b45f2c9cd17c9 0x201c0988fa70e3a 0x180402e50ef868a 0xba4627800d0cea))) (q (q (w 0x120c57e84e516c2 0x280c5cf919b07ea 0x43bc4308fa70e3a 0xe2404388151a66) (w 0xc8c2a28b731012 0x36b44cc8169031a 0x2b8c0b088111046 0x15dc50c91a90ae6)) (q (w 0x36b44cc81ad03c6 0xe9c2bf416183c6 0x2f7c2964169874a 0xfe41048a670bfa) (w 0x78e40089a70eaa 0xbc433b86cd1fad 0x1d843fa838f0db6 0x206c0f187f51806))))) (q (q (q (q (w 0xe141a285452362 0xe1c404881102c2 0x1a1c5c645fd902a 0x17f62fe880e9433) (w 0x3fb25b9d12f102d 0x182c32a8651046e 0x12e46a7857f0872 0x350c8c64bdf82d2)) (q (w 0x15fc2198bde9807 0xe1c1c28c030972 0x17f40b081690646 0x1aac47c45fd86f6) (w 0x17f62fe882297bf 0x13a42e080d91be5 0x281c4084c0389ca 0x31c44104a079db6))) (q (q (w 0x3b6c407834513ea 0x44dc8018b9e9faf 0x1d843b18e97134e 0x46d476d880f1992) (w 0x15fc21c865504d6 0x3f5c5f485af0ff2 0x3a5e8d885451636 0x25727ebc79b1d29)) (q (w 0x1e843cf8725049e 0x236a7f6c1312336 0x10e48995003a376 0x19ca877cc7b0b5a) (w 0x12e42628705139a 0x10e436e857f0ffe 0x2f924e6c5450c22 0x2f963b087630eaa)))) (q (q (q (w 0x273432a826b1992 0x15148d888070262 0x24547d349cd868a 0x17f44e6512f8ec2) (w 0x5842fe8edb02c2 0x1f924e6c815101e 0x16a463a47e58866 0x44ce1bb89e898eb)) (q (w 0x42065f48bcf2101 0xa0c3f48b431f51 0x16bc3fc857f0fca 0x5848999081a102) (w 0x27d28c6c9cd0bfa 0x1e6c7d351a986ee 0x71c37f51af9d2a 0xd243dc8257045a))) (q (q (w 0x16ac4e98705068e 0x8243e287a11ade 0x20241fc8e9500ea 0x20440988379223a) (w 0x71e32d85450b6a 0x472621984390bdd 0x71c2d787f90afe 0x46947d341c782d2)) (q (w 0x46965b388090906 0x474e40c86ab1db1 0x5848c69081038d 0x17f44035081939a) (w 0x46361bb89648bfb 0x58484090ef139a 0x10b47cb87e4a3db 0x47ce0b08816a3e3)))))) (q (q (q (q (q (w 0x46928fac1dd1015 0x25328d2c54506f2 0xc6c2bf86cd0872 0x2d9c82a84b91a9e) (w 0x20448d2819706ee 0x5a42fe91ed23e6 0x58484090ef139a 0xe7c7d481c282c3)) (q (w 0xe7e3f282850506 0x13ae00480a509d5 0x20522fec4b91805 0x17a4747416182c2) (w 0x5860b08822939b 0x2f1c36684eb12ed 0x13ae25c84c50ce6 0x300e452834520e5))) (q (q (w 0x3842747c3852089 0x3fc427285730aee 0x184c5ff8bcd0906 0x414c1a28c3907f2) (w 0x31a27d4c54513e6 0x15dc1a28bff0906 0x21bc430886d0ae6 0x15144088e8f233e)) (q (w 0xa9434c4e8f82c2 0x120c339874b098a 0x466c103828f0136 0x269c645832b0652) (w 0x1ffc3fa87690e0a 0x231c60183450d42 0x151446188c1114a 0x437204dc1310cb6)))) (q (q (q (w 0x445a103c1791f5a 0xefc8d584ed032a 0x15cc2bb83ab07a2 0x81e0b08545040e) (w 0x19e440481e121b1 0x2a2c36b83490b52 0x2a143fa8bff0bee 0x31a43ce89a70906)) (q (w 0x15dc1fc86131d2a 0x22c445a88af0ae6 0x26c7d482071dc2 0x15142da8e8f0262) (w 0x354c36d409b82c2 0x441c45a42078652 0x1fd410383451917 0x466c3d089a70e0a))) (q (q (w 0x25941c28a250262 0x16bc3fc8ba50906 0xbba04dc5450136 0x202417880bf03aa) (w 0x64458b8b29051e 0x3c2c42683290eba 0x33123aec3450646 0x38441981950606)) (q (w 0x1d746d683bf09da 0x1a7446e838510ce 0x1da439287052056 0x22a42cb88e30ffe) (w 0x5842a2809b11c2 0x1a841c2887c8137 0x196c8df875d918e 0x27fc1d684449aa7))))) (q (q (q (q (w 0x2a7424187f509ca 0x30e4747c46317fe 0xe147d4c9f520a6 0x3e52840c3450a8a) (w 0x3e564f48c39239e 0x2e0635986b71701 0x21bc438861308c6 0x1e9c7e250d990da)) (q (w 0x436489b819918e2 0x354c84091c1090e 0x151432d84cd068a 0xe145c084869f8b) (w 0x22bc4f984630c26 0x229445588b1116a 0x196c2a284cd1f8a 0x28ac35b8cf89703))) (q (q (w 0x238c46f90c10ff6 0x236c45d88e10b2e 0x5842a2809b1702 0x2a1454590de8137) (w 0x31a4241852d0f3a 0x2f347f885730aee 0x414c30989cf07f2 0x15141bb911d12ca)) (q (w 0x273a5c0c09b02c2 0x1af43df4fc586ee 0x191455583db03d6 0x1e943e987f50b1a) (w 0x118c2da8613064a 0x414c61c83470692 0xddc7d489f512ca 0x42065428a8a9f53)))) (q (q (q (w 0x15145c08fa91f89 0x26e40a809b02c2 0x1c1e24183f50e0d 0x64477986b51989) (w 0xe143d088070ed2 0x214445684831b16 0x39c48f58b6712ca 0x2e0604d869d0a8a)) (q (w 0x1c1e5ab86110e0d 0x23cc1a28c7b18aa 0x31a2779c5451162 0x1c1e2a28c7b0e0e) (w 0x2fc0708f43123d 0x269c297848309d2 0x19f43ff87f50e4a 0x4c45f288ad0262))) (q (q (w 0x36b41c283d1100e 0x3bcc2a2870712ca 0x1a745c085730aee 0x2a7a33ec1610136) (w 0x31e427681c105d6 0x31ec2d683bf0c7e 0xd144f988ad1b5a 0x1a745c085770cfa)) (q (w 0x46f233ec1610136 0x3314664891f03d2 0x19f633e88208e0f 0x44dc0cc87a71d01) (w 0x22d44b2838510e2 0x42ac47688c71202 0x5842a2867d21de 0x6f4633467d8136)))))))))) (q (q (q (q (q (q (w 0x458c63c837921da 0x15cc63d85ad0c7e 0xa825c0c1ad0aee 0x2e048f54c67892e) (w 0x26c0b0837712ca 0x43bc846467d8cfa 0x26e40a809b0cfa 0x15cc2bb8ead0d91)) (q (w 0x68c68c8f6a8cfb 0x6347b54b8196da 0xbc41f48cc51a33 0x3d0e3338c0e9de7) (w 0x3ea6461908b1181 0x23ec42a903723bd 0x6341b9508b8646 0x9cc1c78cc905e2))) (q (q (w 0xd145f28fa92116 0x2a740f187f486e7 0x3fac429885521b3 0x47441a28373024e) (w 0xdce2a28e7123d6 0x178c1df8667199d 0x15dc33e8dad18d2 0xe1c40483730ae6)) (q (w 0x1c1a1b9c09b02c2 0xcac16982ab0452 0x2c5c0ad815d21d2 0x1c9438c8705215e) (w 0x300c42487ff0322 0xd1478c919f0646 0x476c2fe8e6c8e0f 0x1b241788cc5031a)))) (q (q (q (w 0x221a2fec3230d9a 0x42bc5258e9505a6 0x1fd40c68725134e 0x131436d8e6d0ffe) (w 0x20241c185fd0cee 0xd145f287071f5a 0x47ac8cf8f1923a2 0x58432d85451ce2)) (q (w 0x17221b9c3730136 0x31a42f183bf0cce 0x15dc2fec67d1b5a 0xdce04d83730ae6) (w 0x1b6c4748fa30ff5 0x2f8433b85d30c26 0xe3c17886cd0da2 0xbc45f0470784e6))) (q (q (w 0x230c452827316a6 0x1fd485e4be1a012 0xe1c40488fb03c6 0x1b6c2318ad0999f) (w 0x78c3fb8a2b11d2 0x1c1c3b087630eca 0xe1c4048ccf04e6 0x22c486c88ae8e0f)) (q (w 0xe1c4048be10e0e 0x1efe1ed87be8e0f 0x2aac2c6864504e2 0xc9423187a50fa6) (w 0x22c445788ab0c26 0xd141a38349114a 0x1ac41c388090e0e 0x1c148ce42718b6a))))) (q (q (q (q (w 0x263c74087b10f4e 0x117c3c847079d02 0x269c4c9852d0b26 0x32524c7c7610ece) (w 0x331466482b303d2 0xfe425384ad131e 0x1b7436d86190c36 0x164c2528c348c33)) (q (w 0x1ff44d389930a5a 0xfe425386190fea 0x33e40f587be8c33 0x1e943e98aab0b1a) (w 0x22ac309832508c6 0xd2445288b1115e 0xca20f5c345068e 0x247c30c8705012a))) (q (q (w 0x44dc0cc87a10e3a 0x196c43791990262 0xd262668e8f1162 0x4c40cc8be50e0d) (w 0x196c47d88af10da 0x33e41d68cd48c33 0x200451584450bee 0x118c3fa87fb13fe)) (q (w 0x186e1fc8a9d0c26 0x46fc1a4c3490c31 0x43bc0f582712382 0x151426685b506e6) (w 0x26c35881610cb6 0x22fc355887c84e3 0x202c17a8a4a86e7 0x6340d2867720aa)))) (q (q (q (w 0x39c47708e6d15ae 0xfe482b46198a8a 0x1b6c3fa89a70a5a 0x120c30c8b810cee) (w 0x15142d787f91be6 0x350c1c2837302c2 0x186613883230136 0x2e9c56b8d4f1e85)) (q (w 0x26c13881611ce2 0xfd47a147078c32 0x120c4d387bf8a5a 0xf7c36d84e50fea) (w 0x68c5c085a50cee 0x151430c87071b5a 0x1866138809b02c2 0xe1430c83452359))) (q (q (w 0x3bc48cd461984e2 0x2e9c56b84830cee 0x1c1e2a28e71233e 0x269c1948eb52335) (w 0x1ffc3fa81310e0a 0x81a3fdcc0310c6 0x1e844d387050fea 0x21bc8cc8131040f)) (q (w 0x263e05287b28ffb 0x2b4627489dd0cea 0x466a3fecbff0ff9 0x1ff44368131040e) (w 0x36b43fd8ad10906 0xc8c2a285af0e0e 0x186404d827102c2 0x1b3477986c8840f)))))) (q (q (q (q (q (w 0xf7c68c891e8e0f 0x120c27484e5017e 0x1fd439289a72336 0x1fee33b86db0ffe) (w 0x3c645d38bfd15ad 0x2f923fec5451ce2 0x3daa2cdc7070b36 0x27741ef82f11ebe)) (q (w 0x120c3df470789ca 0x1b6c3fa89a70e0e 0x36b42a2859b0cee 0x3dac0c691a68b37) (w 0xfa405f84830e0f 0x1b223dfce1f1d72 0x166c43087bf0ff6 0x151410387fd1b5a))) (q (q (w 0x186404d827102c2 0x184c80f8e94840f 0x2fc1ef87068b37 0x2ec2383c4e909ca) (w 0x1c1e43087070cce 0x13a23fdc08700b9 0x269c5fc49dd85c6 0x2774241852f0e0e)) (q (w 0x1b4433b859b115e 0x36b443d87bf0d92 0x211c09886ab0aee 0x22944588861115a) (w 0x186410383450696 0x9c404d81610a8a 0x186654d8cc8840f 0x9c4383c38523e9)))) (q (q (q (w 0x13341a491c08f7f 0x3d0c5b343498d62 0x5a4262857f085a 0x1efc408834913bb) (w 0x58404d8271040e 0x9c404d8ad70a8a 0xd260b0820702d2 0x26ce54e89b31d29)) (q (w 0x15fc1d8841f0fc1 0x1fe43d1859b095a 0x15142d788af090e 0x22c423188ad0cb6) (w 0x12b643081311156 0x12b456b816113b9 0x20441a48345068e 0x9c410381690f7e))) (q (q (w 0x26c3588161099a 0x3c0433385cc840f 0x39b2138c5e3077e 0x81a1a3ce7109d6) (w 0x12e43ec434986f6 0xe643c98e6d1e1a 0x20248cf86cd1f1a 0x63486d439986f2)) (q (w 0x131436d8e6d0ffe 0x1d442983990cee 0xde44048fa92016 0xe668cf8f190a8a) (w 0x3a5430990810f39 0x3ea41a5908b10a6 0x15148f58f190732 0xde4404834902c2))))) (q (q (q (q (w 0x16921ccc2070136 0x36b433e8c6904e2 0xe642b98577035a 0x9c604d820706f2) (w 0x1c741ccc9ad1f21 0x1b242e0866e895b 0x21f406284208b9b 0x22f443188c1105e)) (q (w 0x2a2c5208bd08843 0x21bc434886d0c26 0x1c1439a86708cfb 0x3a543e287a10b52) (w 0x46da39ac13107f2 0x221c2318197018a 0x1cd447d88e91072 0x1b2418d84210cfa))) (q (q (w 0x2e4a210c65b0d9a 0x22243d0870505ae 0xfe42cd8e951a9a 0x24da33ec0750262) (w 0x206a3c9c197018a 0x19dc40888070cfa 0xde440483770842 0x21ba210c545099a)) (q (w 0x43bc210467d9cbe 0x26c103816104e2 0xc4c63342718692 0x2f1c366866f0ce2) (w 0x21542cd88528843 0x3c643fe834b1092 0x1d4404459b8a8a 0x60c1b983790f47)))) (q (q (w 0x466c09887a10e4a 0xc2424180bf0766 0x16947808ad112e2 0x19dc2cd81ad1b5a) (w 0xc8c2a285af0842 0x9c41a4809b040e 0x6b47b5418382c2 0x2db43648e7107d2)) (w 0xb37 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2765623197962278194735414654000535870265319471),(2,185595272502691437717662786795768150740642687944482826),(18,127008760782983),(22,9187577560622870315190),(31,4612122900030191558685),(32,309519165923789298674753200160),(50,343044507442768503473090355885120332988554),(51,13624508557),(59,1260124148563313385462870376493806719565291530),(67,113261375897743),(68,9335146994218279608473),(76,6368958884011645846577117779017768),(77,41875712506512215898716895048228642875),(78,544757697290793403921059741836),(80,954879131560116373),(87,703177750965524787600633831443),(100,7896026205551489114135),(101,1751930493697449994),(106,911220587444230069240163860512),(107,100615582834826),(122,1139544310817661106),(144,1751932692586520582),(145,1121528814205796553),(146,8966171583096624423118),(148,1751932692720738310),(150,17833574498879822037737478),(165,1094495670428459155),(168,981871590655615111),(169,981886983952629915),(170,123709286916303),(176,5111768931825248716213776148971579),(180,1135030266232520905),(189,240188175866838093827227697166),(193,2810224688359988634124989602022767689126862907),(199,7084261378817700397089),(211,1013428677173059743),(219,111234457600773039487164461),(220,18943669410322057190275958781503733807),(221,222104838832168),(227,188591443240229659821189569042059944809453169836253215),(230,9187573052624927580329),(238,1884215),(241,8377236837509392865375709563412527),(245,2676407965341675309148843041891268496277872699),(246,36271648864101102483046444),(249,126455515504777),(259,343045005639630267544795933911632210255931),(268,1062978718233223343),(278,3501628076212217737214886696519013108675723278),(279,386576056749472643801173466243810168381466),(285,581900130816645208529855160458),(290,41875144472763757057525538908229812372),(295,1059696320886729280101571313679),(302,71335294263840300300902575),(312,343045005842461791826048194268309352046651),(325,131954281685166),(326,1013430876934234263),(333,1099011913835569335),(340,47688366808428672603897123629693132814),(344,1116992773347090489),(345,114859759342597481028821024),(347,128150416794022560659816468),(355,1121523863249158325),(389,55314591967526261657600136),(400,1116998273120706712),(402,1022571117394871315027036971067),(409,851278747542053002),(410,6973675491067398676618),(419,188591534584067019083035085564883922544248663678648476),(420,343045005639630267544795933893490268397627),(436,1139544860908757149),(440,11585361481450796834863),(441,126457663111246),(453,67707852753721205614714937),(460,1032515439619671655611281924127),(462,75264635255000071962632344),(463,616567590699987023428794720417),(465,216059672625224),(473,126456052301854),(475,827042477460455760500823244872),(487,1035947225669755014),(494,125732122559049518329413640),(503,55616786528941771532173446),(509,12765628834200420605963),(510,7343049349592778218679346689310730),(523,1053963823470985419),(525,1053957225595887754),(528,616567893005251421379734544570),(531,309514329630138465305336471574),(542,9298244509318241714317),(546,12322906976431257542726),(574,131956429430990),(575,123159598211278),(579,21925134043909900487850247135544708002255414616123),(582,8302003220902327795859),(590,1089992620221554834),(593,864778000343506977),(595,21924665601663726905742508694022516508416880893984),(596,34457559072838164867620882),(598,710651029405472784137509625887),(599,74960116147105199498666038),(613,9187568539678377894089),(627,7969961829224621981831),(629,338961617419128120056336216252524655026362),(635,945838393240854617),(652,1085491220019675289),(655,8302025740000177684633),(657,1121523314298642585),(668,1058466873409667279),(670,8117553796212875042955),(693,1139544861982810317),(705,1135030266232520860),(706,932353984919879819),(715,7707909931336695836263705259753531),(717,343046003027177000709026959350780233703617),(734,6775072554536878957512772387422222),(742,75264635376620353927921863),(747,13577348635934797078569),(749,1099011915513651410),(757,5132066197314019215469570044534936),(759,9150670557827942711496),(766,41377150566335502281676800138623418525),(772,8670987641972487217325),(780,96722920790020773563031584),(781,4685546137609459657245335354990652),(782,13577366650333038387277),(791,9334975834338937225364),(795,1139541011611418792),(796,1135041812513841332),(797,9335151511563211866284),(798,9298244509318241714380),(807,139104932995265),(812,8892393620597372297385),(814,4612203982417885093917),(828,37783396502000237560561704),(830,8855491084563197567006),(831,1040455772629491847),(841,72544293924475519219761333),(842,9150688575523980214422),(843,8855486620551492485288),(855,14352107383980324208694),(862,7708187196958688130282974519984208),(863,1020099166546597742856454406176),(880,16242229430),(887,1139544860908814445),(889,213856219643910),(890,8486466158039661658246),(891,216055242899462),(892,213308745809960),(893,1823983689688825871),(894,224851335921670),(895,224853617901608),(896,3023169),(897,3514655),(898,3547451),(899,1884319),(900,8265069192108837552161),(901,25993897478173524536410118),(902,1139531116342124698),(904,3514649),(906,3416349),(907,279803768429039432424491483185),(908,3547421),(909,1292601819780579388),(913,1121530462063755417),(914,3547423),(915,747786512751789650465547075598),(916,218256548134952),(917,220455571390504),(918,124523196739434889154707464),(919,14462787848422581518390),(920,1139547611231617208),(921,3186983),(922,4949509614492260563728624028868639),(923,13355929156955920621615),(924,3350823),(925,3186987),(926,3219755),(927,3350827),(928,11843057419692470886414),(930,3481903),(932,34155991687194967395319822),(933,34456378341592113233592338),(934,3219763),(935,9298140884736309698590),(936,15053083658781287170102),(938,3383611),(939,37781330205429361757511722),(942,136353267572814),(943,1090000867430719627),(948,3547457),(949,3187043),(950,3099395317538511470598),(951,3219811),(952,218258695880776),(953,222656742391880),(954,224306009833544),(956,1472716112021020682),(957,3219787),(958,26296350451642499535708185),(959,3187019),(960,1121531013698519208),(963,12322934001327489499150),(965,3481935),(966,3514703),(968,34457559077345613054541842),(969,279803768724178321057532600345),(970,8486367051903113371681),(971,3449175),(972,2842945),(973,2842911),(975,3514715),(977,95662813470735),(982,279807093454708262015361998880),(983,11585118278274758623261),(985,837771247530205330),(986,9298212975316300472413),(989,2957607),(992,2974017),(993,32644945066125572801159182),(1000,11806208973589243494429),(1003,911186135677808726171221499951),(1008,36272091640008665385730100),(1010,132505983885488),(1011,34156139261156903793066016),(1012,132504104632497),(1013,9335146996416430424203),(1014,3449209),(1015,1135043461982617789),(1016,8486488679886492393677),(1017,76473708761179823500034248),(1019,3416445),(1020,133605831188693),(1021,510092353359699848491093295243),(1022,12656163643708583635588539382041298430755015427588253588881467),(1024,3383659),(1048,963870386016215063),(1061,126458199769116),(1069,86871888822305),(1083,9150639005139001606187),(1087,15436791990),(1090,15436529779),(1098,7896044216647773003834),(1107,1121530461661241528),(1113,136355683762240),(1116,136353804828750),(1122,133056343687246),(1125,136354073329754),(1127,16242229462),(1130,16644980950),(1131,8634098644228005576842),(1132,138553901891708),(1146,16644980966),(1147,131956831314032),(1156,131954280636463),(1157,12322934001327489499206),(1158,827018908498896205596313862214),(1159,14832836817),(1160,113813011112078),(1161,968358042658816138),(1162,3383583),(1163,2629919),(1164,19647258425742143007178777),(1165,131955691233486),(1166,871584749913088801011032358944),(1167,10551947470165694996502),(1168,783720354011013254),(1169,1292568830941724704),(1170,8264979067335235330075),(1171,1094503917638443206),(1172,1094492921112117382),(1173,119311441690777),(1174,3383599),(1175,12986944725439260139551),(1176,8486484160886587252763),(1177,83022926962826),(1178,2892063),(1179,279803768724178316658479456278),(1180,2629935),(1181,1058466873409683663),(1182,1117024664621293736),(1183,74962330121229603585056975),(1184,972895730972352647),(1185,7674777891399758135430),(1186,7600923336362504347663),(1187,977397681265098894),(1188,36574175408367542557073440),(1189,954876934080757899),(1190,9039999100585275711690),(1191,623994323982922476310088769550),(1192,11806425149669892284448),(1193,2482463),(1194,8855139778499468304443),(1195,792347517355601883927392223264),(1196,968386083359498375),(1197,16644882646),(1198,10551947470165694996494),(1199,86441775180659589822799886),(1200,16644489303),(1201,16644751542),(1202,16644882614),(1203,11142315338119512449038),(1204,123155906043937),(1205,1094477525801844870),(1206,11806479192865622130736),(1207,1135043461982617785),(1208,118211527385238),(1209,14508844018487257410519054),(1210,10551974489564368805902),(1211,837771247731761298),(1212,139104596893867),(1213,2629947),(1214,1139543212648366288),(1215,1040449725315334286),(1216,1013430323420307610),(1217,1044962122311065775),(1218,1121523864993988761),(1219,1139547611231568050),(1220,19647258394216945615552526),(1221,106115288629401),(1222,1013424278857834649),(1223,102266997989527),(1224,1292586425543950368),(1225,3514721),(1226,2892097),(1227,1445708812874547232),(1228,1085491219751575712),(1229,2744623),(1230,139101174472872),(1231,3121473),(1232,120407060603014),(1233,842259452384133254),(1234,102814874558598),(1235,3383643),(1236,2892123),(1237,2842939),(1238,3416379),(1239,2580767),(1240,707150362641645626),(1241,309519165923766794971609792538),(1242,29319845686888028321480733),(1243,3099395317540793450536),(1244,1013431426891784399),(1245,1139534415280070816),(1246,1040449725382910154),(1247,986406530055225478),(1248,139103322218696),(1249,1139531116141191322),(1250,1094495120471548102),(1251,34154552733070276633559054),(1252,986406526565703831),(1253,120407194820742),(1254,1121528812863414441),(1255,136353267761230),(1256,117660630564928),(1257,3547439),(1258,138552827887740),(1259,139103053766856),(1260,1094503917571096746),(1261,128105185640615),(1263,36269877760485698507702296),(1264,136354475982944),(1265,213310893555784),(1266,869298644347756697),(1267,136353804664890),(1268,136351656951838),(1269,2892079),(1270,1589797059895279630),(1271,29319845722916825407553568),(1272,986407080079843475),(1273,136352328237120),(1274,136354475720800),(1275,98416693690502),(1276,1139547611231699122),(1277,1094504467595583658),(1278,19647258394225192422604814),(1279,3383631),(1280,2892111),(1281,3416411),(1282,9298280537558256320614),(1283,38884462676264131149008635727247269935),(1284,1139547611231748312),(1285,2744607),(1286,123158187483167),(1287,1085494517078286505),(1288,7674777888649368551558),(1289,1013423729370775712),(1290,990912328639307915),(1291,1044962120432017583),(1292,9187573055923462799541),(1293,8486340029205837258813),(1294,19647110820264355939139598),(1295,66196252509633430609363084),(1296,14508844000472858901004302),(1297,132505111175335),(1298,136354878177310),(1299,132505715417264),(1300,8855446081008020537486),(1301,3481969),(1302,133605831123122),(1303,1135030266030686301),(1304,129206173802669),(1305,1135039063399211180),(1306,131956429463761),(1307,1040445877024571527),(1308,94905289007684416478355482),(1309,19647110820272602746191886),(1310,34156139369243293977493518),(1311,70730204160228680669446282),(1313,109416679050661412314103857),(1314,76171219020334484220641449),(1315,8080646800016091431062),(1316,864792845160399020),(1317,37783211921949166198521888),(1318,3121515),(1319,986406530055766216),(1320,118208171532426),(1321,98967926169768),(1322,9187582064219141841068),(1323,136355885326525),(1324,18438037404183536125165574),(1325,32340684347767820887670790),(1326,11142315338119445266446),(1327,113811198722191),(1328,19647258394225192691040270),(1329,37783101309053563100954672),(1330,936862532081139847),(1331,11585037196439035723823),(1332,9150449851754151936057),(1333,19647258443769736394440730),(1334,1445688469694529562),(1335,132505379938511),(1336,66499000725604620498452614),(1337,129207784136843),(1338,1058466322848465038),(1339,129207784038539),(1340,1139543212648317098),(1341,1139544862318485724),(1342,1035925232752582790),(1343,1139531116342493384),(1344,8523368657783106977930),(1345,7933045819780329840787),(1346,3481963),(1347,139104060407989),(1348,626472621950201671078523887816),(1349,109411771653779054783848495),(1350,3416427),(1351,851282596369686674),(1352,1085481323139809415),(1353,1085497268072218825),(1354,1085491220020134095),(1355,1058466323049865370),(1356,131945757810735),(1357,131953072807985),(1358,14020088508102268911676),(1359,9298276039463032750258),(1360,10551893420373096783894),(1361,8080642289268698595479),(1362,73450730012249808406995078),(1363,1013428127551529110),(1364,1094495120404332698),(1365,13577366650333239574576),(1366,1040449725315760270),(1367,968390482010407111),(1368,1013431426891849943),(1369,7084252354570109820987),(1370,995413729243398294),(1371,995413729243439254),(1372,1085485721589465289),(1373,139102785249468),(1374,123709622509772),(1375,968389382498336903),(1376,116562259968199),(1377,136904298930380),(1378,119311240364231),(1379,7084387452663326171179),(1380,8154433776310325674119),(1381,8154429270512010625174),(1382,9298280542513307254996),(1383,123709890977992),(1384,616567590146562182669951115450),(1385,136903694032953),(1386,7084382990303103352984),(1387,9187577558973267247304),(1388,76473524289237686672859340),(1389,76473745650166570851860680),(1390,71635164107590728847581198),(1391,1085491219147604166),(1392,58337054090517623562469515),(1393,132506252378321),(1394,123709555318944),(1395,123709823721632),(1396,139104060383445),(1397,119310837670039),(1398,29319698112943136233275424),(1399,1094495120471548054),(1400,1139539913039519898),(1401,1139543212782157992),(1402,1094498968963555482),(1403,1058466322915647686),(1404,1121530462063894697),(1405,136905573990569),(1406,118211594494102),(1407,118209782145162),(1408,1292586425544015904),(1409,3579078226246335963158),(1410,120410617782426),(1411,10551929440923711389721),(1412,27808651491856696322809878),(1413,127007620407462),(1414,1292566082363932698),(1415,1508723469435748366),(1416,1121520016703504534),(1417,8634067138824709456076),(1418,130304812941480),(1419,11806479192865420607517),(1420,8855450584058294812829),(1421,9298244509318241820880),(1422,34155733486843123370377230),(1423,13356005721448725102666),(1424,1121528813870252208),(1425,104576031414278396255133725),(1426,32342381650910976496230442),(1427,1292586425275514912),(1428,10551803340134145040406),(1429,9187582057624823603383),(1430,64987548258139110620332170),(1431,1040449725517127830),(1432,12765709902292852490266),(1433,7674777888649368625310),(1434,114363102093451),(1435,1562802403186245664),(1436,29319845736440270149648410),(1437,109963579039878),(1438,1139539913509396685),(1439,1139539913509298381),(1440,1099011914909311159),(1441,136902151184556),(1442,29319698112917294823981078),(1443,13577312604388730871887),(1444,623993417178057513059625566343),(1445,1085494518957400233),(1446,12987052816778052313120),(1447,1873550777474809888),(1448,8670987639222433071242),(1449,37782916774043986778587184),(1450,9187577559523492823249),(1451,76171292834334579537576138),(1452,837765199746654355),(1453,56221766037669437796352171),(1454,29319845736439718850330655),(1455,1058459725509836934),(1456,118761685926023),(1457,114363102478471),(1458,23879015370781403396653070),(1459,8486475169637500305608),(1460,8486479672687237652682),(1461,111225344855148633803726895),(1462,75264635363109005894017224),(1463,1121520017039089872),(1464,1562802403186180128),(1465,123155503390753),(1466,136901614297260),(1467,1121523315976634537),(1468,9187577560622870356153),(1469,1121523315976364201),(1470,1121529913046130869),(1471,65894353303314524758671559),(1473,1855536378965327952),(1474,73450914556265487358607560),(1475,8560329705974331457736),(1476,6125540256393235927987932551790632),(1477,9335174031210683580598),(1478,1121530463808970968),(1479,936862535235461255),(1480,1139547611231781084),(1481,94904624852840169098043423),(1482,8671005660219488985293),(1483,1058469622188753101),(1484,1080992019110232231),(1485,1121529911972389045),(1486,616561847416868611005405929655),(1487,12765561280205473407007),(1488,827043686533867342118183862342),(1489,614085967264501865862003212471),(1490,9298276039463033012434),(1491,75264118786712700272099528),(1492,1121528814004240556),(1493,986403780672577675),(1494,1139544312226996437),(1495,69521536631065378811396296),(1496,8707921672962785788108),(1497,1842040971433844776),(1498,1139544312227045589),(1499,1085473625149415592),(1500,8670983144970466771151),(1501,1139544861915750605),(1502,98416425255046),(1503,1040450275608510671),(1504,7969961829223145488518),(1505,1121528814205984976),(1506,96718234826095207838384153),(1508,70730683825120790760251596),(1509,8634058125577939419334),(1510,4612172457219889520669),(1511,9187573055923462799573),(1513,309519165813032273038830600224),(1514,104576695564619044209549341),(1515,1630433372470599754),(1516,5050916748228279694518374927654944),(1517,119861331779735),(1518,9003105606939157643476),(1519,138553901154359),(1521,282267558142478786324829929490),(1522,794830952076856124832513220634),(1523,134156726722611),(1524,76171514199766513923891408),(1525,626470506182420868841535439022),(1526,70428452410749530246930570),(1527,571994494771515382989143064714),(1528,9187573047126564462797),(1529,1040449725516931207),(1530,9187573055923462873301),(1531,1878069771875614780),(1533,1950094376806318112),(1535,309519165923766794971811274812),(1536,66497856824778177679360139),(1537,63143441561285572802230976051382173755),(1538,4612208486017445355549),(1539,60147454136610015368790030),(1540,69521130771167260804972683),(1541,1292568831210225696),(1542,1139544860908806301),(1543,9298240006267967611082),(1544,76171182131347190535807180),(1545,118761684787223),(1546,198467486580808),(1547,76473450479738995181469900),(1548,106115557032093),(1549,1085491220020125856),(1550,13577366650333239771216),(1551,103916265373864),(1552,120960977551387),(1553,1022604971449958754996294475818),(1554,75264524642109967228846280),(1555,118761685434451),(1556,34155991687204313848217632),(1557,12765709898993713274909),(1558,1139543212648267957),(1559,118211594018951),(1560,1062978719844114637),(1561,29319845722916825340444701),(1563,12765628834750780817487),(1564,136355146809450),(1565,972895731106177177),(1566,139103053611165),(1567,11806353092076122865689),(1568,15385147571206445949020),(1569,8377170021389043374715695199281226),(1570,8929206035155875692742),(1571,1085494518957547718),(1572,1085494518957662409),(1573,1121523315976626377),(1574,8966203116541158547657),(1575,132506990485703),(1576,9335137990317962666160),(1577,968386083359547545),(1578,76171477315286115515269330),(1579,1094504467595583690),(1580,1139544311555875029),(1581,1044962120432017577),(1582,972895730301067417),(1583,1139544311555596466),(1584,116008611299462),(1585,1085496717980950733),(1586,8892371099301170544844),(1588,8523368657785053659340),(1589,1715924790516842528),(1590,37783211944482009621430304),(1591,1445708812874612768),(1592,37783396411922745173442592),(1593,8892371093253520957623),(1594,9298276039462697451619),(1595,134702188298408),(1596,127008761258150),(1597,73450951463264434129682638),(1598,1040450275608019079),(1599,9335137998014275797193),(1600,29319845686869884500394006),(1601,9335137988668561154249),(1602,118207768879242),(1603,8929215044004330766538),(1604,1139534415481405600),(1605,136354878455872),(1606,1089990971021205705),(1607,8929264583050610270409),(1608,9298244509318174605513),(1609,1139514622124392616),(1610,36272091640008663774887976),(1611,116008611340426),(1612,121510733349021),(1613,1040450275608092807),(1614,181974812164168),(1615,6774587278111916776881606179225670),(1616,8560329705972183711912),(1617,1139544862318362829),(1618,1121523315238314134),(1619,9187523510829668040878),(1620,1058466323184050376),(1621,1085496717980852429),(1622,136903762043084),(1623,1121523315976560841),(1624,1040450275608289415),(1625,8560329705974532849870),(1626,136903761952921),(1627,240186967199489069562191888409),(1628,9298280542513307295960),(1629,76171514204273961841959128),(1630,9298280542513911234761),(1631,8892389116998885998797),(1632,1139539913106604205),(1633,1121523865061171353),(1634,11806479192865622130720),(1635,1094495670428213395),(1636,11806479192865622065184),(1637,9187564043226314375342),(1638,1139547610493149365),(1640,616564265785070719723181252782),(1641,1135044011537080521),(1643,1121529912375042229),(1644,616566986089566322167060824244),(1645,1139540462862180509),(1646,9335174030111171870889),(1647,1139547611365474472),(1648,864788446912536744),(1649,623997044361407791259610415304),(1650,139100905865373),(1651,309514329630174497402702397472),(1652,9335174031209408135340),(1653,9298244509318174679241),(1654,12416606363),(1655,130306826453197),(1656,9335174031209609765079),(1657,5132066197314388150353245138157755),(1658,121510263660744),(1659,1121530462130856089),(1660,111225787599529900205940815),(1661,1121529911972421813),(1662,76473745654669618575777965),(1663,76473745663681218024734920),(1664,9187573052624927908041),(1665,75264598474127207284015278),(1666,76171514199765411257778348),(1667,1044962122311327951),(1668,1058466323519676623),(1669,8929215044004330725581),(1670,1058462474557808840),(1671,9335174029561080512725),(1672,134704336044232),(1673,57491484122092335728539755907505143818),(1674,264946977058585753522872246294),(1675,1139544861915488429),(1677,986399382491603098),(1678,8929237561452778873033),(1679,114363102224523),(1680,1058470171206344843),(1681,1040445877025063113),(1682,8265136760399987286172),(1683,1842034374364004401),(1684,10551929453568162258958),(1685,34456489031063754745643026),(1686,819750800968704143),(1687,121510599155912),(1688,1099011914909573335),(1689,1094493471136735379),(1690,1121529913046376658),(1691,133055739748507),(1692,9298244509318241714379),(1693,9187564043225576104141),(1694,1058460275534569670),(1695,76171514199766512380248265),(1696,76171514199766512648708300),(1697,1094493471136538771),(1698,1121529913046425813),(1699,1139543212648243404),(1700,1085495067505270953),(1701,5132063720829772909830683879964879),(1703,121510196502728),(1704,9335174016365196017848),(1705,2810231495503012816484598485483803766610837563),(1706,34155991763778153507848224),(1707,1040455772629557383),(1708,1044962121035997319),(1709,1089990971155439762),(1710,8523368657784717525126),(1711,9150666051479267909830),(1712,134702590951592),(1713,1121523315305160857),(1714,819752450638798982),(1715,130306356682952),(1716,1121530463137489065),(1717,34155991763780352463994912),(1718,9298276039463032791218),(1719,27808651491857247890653210),(1720,972895731106570441),(1721,8966104026902922125513),(1722,1139547609419407541),(1723,1139544860976062652),(1724,76171514217785310546690228),(1725,2609492117454485580598184480279985158177120288),(1726,134705007132872),(1727,9335174031760506552529),(1728,1139547610023592096),(1729,8892375600151817486536),(1730,85772108308513),(1731,1121520016837714127),(1732,1121523315305357481),(1733,12765561280206010277917),(1734,74962367014719950362837190),(1735,116009685147786),(1736,972895730904776839),(1737,11806208973588706623517),(1738,309514329630138468605683433504),(1739,68010231737541454230691894),(1740,968387732626915470),(1741,968387729405624455),(1742,309517654212968340240143351840),(1743,4464548965583463874585),(1744,11806479192865420779552),(1745,11806479223652350337056),(1746,1747432393037717551),(1747,37781330205425513064038426),(1748,7969961830324536705174),(1749,1824007878944710662),(1750,123709890822301),(1751,1013428677374443677),(1752,29319808829428677921341469),(1753,11806208973589042167833),(1754,1819489987075645487),(1755,8966158069548157419667),(1756,133605831155925),(1757,1094503917571219669),(1758,932356186829086859),(1759,981904030141407378),(1760,139102986346675),(1761,1040430481714544807),(1762,120960977551507),(1763,9187564045425740357849),(1764,1044962122311000233),(1765,1589821252104241226),(1766,29319845736440270149992480),(1767,34155733468823776722681870),(1768,129207784546474),(1769,73450914551754191149842636),(1770,1121529913046163637),(1771,1085497266528559277),(1772,10551947455322220896270),(1773,1040448076048335047),(1774,76473081472792229632860314),(1775,1589876225604976672),(1776,62871780481830025683878022),(1777,1139531116342476954),(1778,8080651300866537078923),(1779,972895730300936330),(1780,1008921229322182856),(1781,8523382168583801094294),(1782,19647258443765338347929626),(1783,986403230916870298),(1784,1094498968695120058),(1785,8966135548799832473746),(1786,130304208887976),(1787,69521315270132644193656966),(1788,1094498968963571890),(1789,73450582456316567458594962),(1790,8523413684433464967302),(1791,8043645190835213647905),(1792,968391031765778567),(1793,69823804979450584575099014),(1794,1040450824424702118),(1795,986406529988247702),(1796,1040455773166624934),(1797,1302592),(1798,986403230916862106),(1799,986402131404865678),(1800,1040449725651321031),(1801,69823804979453883109982342),(1802,76473561110659443088392348),(1803,75264561540079722029277330),(1804,164380478373928),(1805,19647258394225192691089440),(1806,1044962121573064870),(1807,128107534688406),(1808,1053944579064422543),(1809,1040450275608436886),(1810,119311173255368),(1811,76472638732920062094139546),(1812,1135009371148263485),(1813,8929210537655454359691),(1814,963870386017198219),(1815,8707921672960638042284),(1816,1121528813870399654),(1817,1013428677307007133),(1818,1040445877024710791),(1819,9335092956520846581959),(1820,71333560143779537458888844),(1821,1753143),(1822,1753270),(1823,113260301246479),(1824,109412682375302),(1825,1491031),(1826,279798327561762288055447969814),(1827,7600896314770914394139),(1828,8855274911783164182555),(1829,12987070831177165439005),(1830,160949132097932079029763121166),(1831,1085496717980573866),(1832,119861130215514),(1833,1094503917571063974),(1834,1094503917638443174),(1835,995415378779332754),(1836,65289410570967669760229511),(1837,1139539913509134509),(1838,1139539913509036205),(1840,1085495068646342832),(1841,8265123232005697019962),(1842,1139543212648366256),(1843,111234162421339913628229664),(1844,1121530463204679852),(1845,128648968003659),(1846,76170628652458287555674268),(1847,1139547611231781052),(1848,1135028616763613340),(1849,65289927304997658451706002),(1850,1085466478122492072),(1851,1139540462124204220),(1852,76473745663680668939780263),(1853,1058466873409249419),(1854,123709554303009),(1855,1085497268139139241),(1856,12987016787981905813536),(1857,1094498969366208720),(1858,134705611301043),(1859,9298244509318174744777),(1860,1121528814205984944),(1861,7490215850328657715346),(1862,1085491220020134100),(1863,35893516913776679601333252806903717948),(1864,1139547610761887925),(1865,8043492043707663343646),(1866,12765628834750780792858),(1867,23021360656574428606888106882423547648784345309243),(1868,4908912642396202648349303235002568),(1869,9187460452737296728210),(1870,131957033476281),(1871,1094503917571219657),(1872,41875732783973988844894913459260096719),(1873,5030631863957386563715866889134251),(1874,65894353330339971014918343),(1875,1058466322579603590),(1876,8892398125847945208020),(1877,571983915489858026226276548746),(1878,1121524415823773900),(1879,972895730301067431),(1880,1058466322915647630),(1881,134704335896755),(1883,9298212923638247186507),(1884,8597218685024632193230),(1885,15828256725347812728861),(1886,114910240514182),(1887,1085491218744606873),(1888,8892344068353730928655),(1889,8634058125027780444298),(1890,623997044324487282064853745838),(1891,837756402579759239),(1892,12281397278),(1893,1139539913106628796),(1894,8855364996965891448886),(1895,8302025744398761451680),(1896,1013428127618662560),(1897,65288783476248604570755208),(1898,7600878300365559554063),(1899,1008925627905581208),(1900,1581110),(1901,123158188507169),(1902,126456320155706),(1903,1121530463808970936),(1904,5111761502069282085085689812615227),(1905,9150666051479267508390),(1906,119857237205085),(1907,8671005660219421343883),(1908,12765628834200420999194),(1909,13355924648408021327914),(1910,614085967264501865862003089479),(1911,6715326496793754263686),(1914,1013431426757615773),(1915,1094495120471548039),(1916,15089576277628300705802),(1917,1058466323049701515),(1918,86744375574962615928217629),(1919,1044962121572728967),(1920,136903225057464),(1921,9298280542513306992820),(1922,1094495120404078731),(1923,616567892008974100318041473176),(1924,10551929462364255281166),(1925,981870484633411611),(1926,38884340828257813667862648739894386702),(1927,86446239585456102966550542),(1928,75264524642109965081100456),(1929,1139547611231748280),(1930,128646820257835),(1931,8265123242997524987979),(1932,711654509138894875),(1933,6862891406993494630427),(1934,7896044219949998620695),(1935,123155906756641),(1936,225322920576877649162462814222),(1937,12987052816778924785689),(1938,1589797059895312398),(1939,38219483530618670629929661365341126678),(1940,24181431311148993462222862),(1941,1094495120403939478),(1942,1094502817254269129),(1943,1094495120404390089),(1944,1094502817254269082),(1945,1139544311555645621),(1946,11806425149670160719904),(1947,11806208974138932191257),(1948,1621361843598065703),(1949,9187311814154826997899),(1950,8265069139324829949967),(1951,23878388113937700028153887),(1952,1013431426757140633),(1954,972895731106341011),(1955,1824026575072108616),(1956,11806461196059701379097),(1957,747805852612901954708832616486),(1958,1837537373954220104),(1959,37783138180027561815023688),(1960,70126220951324129169359015),(1961,1040450275608486038),(1962,1058466322915647623),(1963,1121530462734844057),(1964,1139539912234213546),(1965,1085496716705767594),(1966,1085496717511073962),(1968,8966135553199758000274),(1969,7708172341677700124820318760296474),(1970,9187573055923462873297),(1971,119858982084698),(1972,1121529912375124149),(1973,1121520016233332893),(1974,128104380047494),(1975,1013430876934668495),(1976,12765583798204147130397),(1977,1121528813467541680),(1978,1139547611231649980),(1979,86742825904327642453377050),(1980,1121528814205984849),(1981,1085489020795486384),(1982,1139543212782420168),(1983,9335174032310597722319),(1984,9335174031210683621558),(1985,1085497268072161446),(1986,950361788171845811),(1987,1139544311153205436),(1988,1139543212648169648),(1989,9335147004664445804751),(1991,1292559484488859662),(1993,8670987648569691422859),(1994,337599989571979008417827457585321146286139),(1995,129206173704365),(1996,22655672863922715345748676663719231610786672795658),(1997,9335174031207529119901),(1998,626472924366146514227314466984),(1999,1139544311555612853),(2000,9335147005214604058805),(2002,68612701957576669935296554),(2003,86441553765684210439553055),(2005,14206428078128464511811598),(2006,2709859082141576602229800572827441610321518639),(2007,138553095626845),(2008,14020088509750865256508),(2009,1094503917571121322),(2010,7600761188634916823101),(2011,1878135743177261116),(2012,9187573052623585460403),(2013,1121528813870096557),(2014,1982551),(2015,131947905556559),(2016,131955220553809),(2017,102816485367922),(2018,136353267851342),(2019,75264635291046463315312792),(2020,83567246254135),(2021,100065759207481),(2022,86441406191725022686732313),(2023,1139547609419391129),(2024,76473745663672971553325268),(2025,9335110971468507898056),(2026,225324734113190033643867955206),(2027,10588913034053053702170),(2028,11807033199941621612576),(2029,104576695564622343550132250),(2030,1950145502217715726),(2031,9298239962829606625341),(2032,13023910258534722691104),(2033,279803768724178326555694850080),(2034,264946977058585738679398146062),(2035,15975290212992829071374),(2036,1884247),(2037,8043708243427744768027),(2038,1866207013408481267291075471736863),(2039,2031830),(2040,136351656935452),(2041,1121528813870317752),(2042,9298275991627162460221),(2043,981886983952621703),(2044,5111761465191399221044627149946906),(2045,102260688543771),(2046,1139547609419653304),(2047,9335174031210683146397),(2048,76473745663677916805136541),(2049,8265123235304366096417),(2050,105563586043937),(2051,1121529912375025817),(2052,8855491110951476633678),(2053,3205006987011381251101328037863471),(2054,1121530463137374361),(2055,7600761173241754034209),(2056,9003105606937009922230),(2057,616566986052654815771499258056),(2058,1040430481513177223),(2059,1121529913448792245),(2060,36573585126059735993524249),(2061,9335174030110903369933),(2062,32342344752912630030786589),(2064,128105185681579),(2065,1491059),(2066,309517351944682983435171766286),(2067,9335174025712856735933),(2068,3579078221848289452046),(2069,136354073067610),(2070,128655343083563),(2071,123155906789409),(2072,9335151511563211907253),(2073,614090803558139169737283010694),(2074,747786513489713412628992614414),(2075,8855491099955487432747),(2076,138555109589116),(2077,7464550726654371997607293113458718),(2078,7600896314764337471503),(2079,128658296430698),(2080,10552249228932914847758),(2081,2031671),(2082,2031798),(2083,136351925583930),(2084,126458468679770),(2085,15200680128819680215100),(2086,8855301930079440609313),(2087,864774697848676383),(2088,711652310518341665),(2089,136355549462640),(2090,126456052252696),(2091,128658296979562),(2092,1116976276310319127),(2093,138553901154391),(2094,9150422813660022513722),(2095,1094503917571096749),(2096,9298275989428407902297),(2097,130872049554281901140074528),(2098,9298086840441269624910),(2099,9298122867041077305433),(2100,5801393130689613225708247631265823),(2101,9298240005716868702286),(2102,7600761203479598972961),(2103,136355549724784),(2104,8855139800492855271457),(2105,940910601039015841510602686524),(2106,465519862336850895076083253388),(2107,5801279234161443803717103689916438),(2108,8523418197380820164758),(2109,8523413693781259894935),(2110,9298140900131283918875),(2111,1094495670428688586),(2113,119850727104539),(2114,136354878406714),(2115,10552519497137359413270),(2116,9150593986187239162008),(2117,39881586343669805999380072105186385967),(2118,2031846),(2119,1058470170803527819),(2120,2031731),(2121,1884275),(2122,5111781306086415285293226949607455),(2123,9298212957725321977899),(2124,5801308950768048777592174132060182),(2125,6369290704535133481679323430084634),(2126,8523373161384681005198),(2127,1040450275608436759),(2128,9298244509318174482601),(2129,596757829619378413292138127536),(2130,596756922740577786780485795998),(2131,7121271971551621914777),(2132,8043618171433854951451),(2133,1884281),(2134,1035937327380496551),(2135,86446239585456102966550550),(2136,1040455771018895529),(2137,117658348314654),(2138,128658297241706),(2139,1753191),(2140,1884374),(2141,1085484072322023566),(2143,8855401009271242760281),(2144,326709956585018334067782743625183737274427),(2145,131956832125040),(2146,136354878668890),(2147,8966104026349407748235),(2148,136355146186855),(2149,128651249983597),(2150,1753203),(2151,8633778846318163615771),(2152,8634085101539662078048),(2153,75264524651098472302624939),(2154,38884340952089902412651269946035716154),(2155,136354878718048),(2156,40377835952974067137037546883436208175),(2158,1499182),(2159,1581102),(2160,557138306461838825513752363142),(2161,8377239354492949303023205873852442),(2162,73450730016758360065032392),(2163,11584825526706189361181),(2164,777488611213829415970521333810),(2165,8523368657785053610134),(2167,623995230714383416589069009102),(2168,76171219020334487509303500),(2169,13023883251782714515482),(2170,279806791223248854758038175773),(2171,981871590654828571),(2172,104576031414278396255363101),(2173,28685337363686463058566479623387419489593129648142),(2174,18943669410329915909079727572120764447),(2175,864778000075071521),(2176,7084387477404552478753),(2177,1058466873409659027),(2178,76171182131347190535807123),(2180,986399382491603083),(2181,100949475383920686996774982),(2182,131956831363184),(2183,1499200),(2184,83571004416057),(2185,299615645240530850851462701088),(2186,71032730817082911062605962),(2188,1094498968963309715),(2189,37783396411922745173434400),(2190,136355146899562),(2191,9262120979),(2192,126458467917914),(2193,4888630229769055693134183378632838),(2194,5111781307900025510752596957823008),(2195,11806713413031996907552),(2196,1085484072322023622),(2197,7084401006901038776476),(2198,133605830647955),(2199,97019654687312215718232095),(2200,856725236946700783730016108570),(2201,136352395149342),(2202,10552217697139460145183),(2203,1032515439619671655611617468447),(2204,9187491979034602627275),(2205,8670956116774760267930),(2206,8929206034605582499975),(2207,330794342172799683370721218246018749218966),(2208,936862535571259531),(2209,616567590663134072626495529160),(2210,1139534415280079048),(2211,8966131047950527881366),(2212,1094498968694874259),(2213,8634067138824709456011),(2214,65289853522512868277403784),(2215,76171514204273410609627340),(2216,990912328505090187),(2217,8560329700476840362167),(2218,8560329700476840386743),(2219,8892371093803612315831),(2220,8966158070098450620623),(2221,129758144315435),(2222,72846304000435343800713398),(2223,1531950),(2224,70730683838633239379574991),(2226,41377150551479012773752150068397547671),(2227,1013430327178821832),(2228,85772108046369),(2229,7637672709877644050571),(2230,1053962173263995015),(2231,114852565058373786924490781),(2232,73450766923757856256327884),(2233,616567893005251421378190950552),(2234,100059920670745),(2235,75264524642109967430238414),(2236,7707939643711617683618049972248634),(2237,1013430876934234265),(2238,616567590700005037278085365960),(2239,1013428676837245085),(2240,70730204160229230425260170),(2241,972895731106586825),(2242,1302574),(2243,73450877631245545411035336),(2244,309519165923766788923356307504),(2245,1414215499172503602),(2246,16644882625),(2247,8154433776310929318041),(2248,72543851184603352083792032),(2249,534854175943384603354314457224),(2250,1058470171273437386),(2251,6862891440529069260833),(2252,7018307999974621793804271076630587),(2253,12765561280206010277919),(2256,85766269313055),(2257,136354878570574),(2259,27808651527885493341773846),(2260,136354475810912),(2262,126456723587136),(2263,2170445636063934492867615846031386),(2264,9298167940976811319502),(2265,1491065),(2266,126458468417626),(2268,8634085138372831223839),(2269,8043645194133748531233),(2272,326709956706777189055988631770224998973499),(2273,343044507442723926747875334920051576225823),(2274,2810212436034642000418163687688968128768204832),(2275,15237492540627860709402),(2276,9150670554528803823816),(2277,23021338346299828360128773586283632132369401995296),(2278,547235089522879973916045590561),(2281,1884353),(2282,8043492070646436339745),(2283,8154438279909147394081),(2284,5756068733877083168796),(2286,37782326473734976247775261),(2287,309517351981630540618521722909),(2288,8633941001194523336737),(2289,41875103942607776515148543198256128048),(2290,2609483946356714794969506681243885157214453792),(2291,1508759207657799712),(2292,40377835900975748787504809006319509530),(2293,623995230714383414939600142492),(2295,309517351981630540618521763869),(2296,1085496717645291693),(2298,1884342)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20941bb80c51085 0x6bc2418841234e 0xd1c5b3834b031a 0xc8c2a28e710ffa) (w 0x26c10382710692 0xd8c83a434782c2 0x1c7fb8b430476 0x139424b866701da)) (q (w 0xf7c4b883090636 0x6b46d685a51e02 0x60c2cd8687068e 0x26c10381610646) (w 0x20720c1c2710692 0x269c3fa86d72196 0x222211dc8072336 0x8ea184c8f30d56))) (q (q (w 0x2d9c24186670c0a 0x10e42168ad70cee 0x60c0b484eb0756 0xc8c2a2834904e2) (w 0x26e04d820702c2 0x13140b0c5cd09c9 0x26c40a41838972 0x6645b88b9e8137)) (q (w 0x26e04d8822840f 0x2f9211dd1cd2389 0xd147f8896d024e 0x3dec4f982b104d6) (w 0x433a138c545070a 0xe3c5a98be50c26 0x422c1a282730562 0x20241388ee1070a)))) (q (q (q (w 0x143c2cc8545070e 0x162c8f5823b0a1a 0x475c8e542718136 0x3e521a3c58b0476) (w 0x3b841a28fad21ba 0x14342a28271068e 0x26c2c591eb0476 0x165c1c283468477)) (q (w 0x2c5c81587630fee 0x22a442683030336 0x47ac11d88e31066 0x26c287850d0a8a) (w 0x17ba11dc09b1dea 0x47a2138c50b0a1a 0x2154181819b024e 0xd1e45889011076))) (q (q (w 0x14341a4c38512c9 0x165e0c891d889d7 0x33242cdc27321b9 0x2f944b28a250b2e) (w 0x322c1a284eb1e32 0x14342878271068e 0x15142c38439218a 0x26c2868599097e)) (q (w 0x8ee04d8ef50476 0xde4404837b0001 0x41bb902a8003 0x14342a291eb1f8a) (w 0x3bd48c6823b0136 0x604d850d0476 0x3dec135875d23c5 0x151445e8d5309e2))))) (q (q (q (q (w 0x26c25f857f0866 0x223211dc00121de 0x1d5c4b68fb10d6a 0x78c10487610fea) (w 0x27d44f98c39068a 0x9c61c383851012 0x20242a290ef140d 0x15141388e970706)) (q (w 0x3dec135823b21de 0x12fc000857f0866 0x9cc8c442718136 0x27d44f98c3908c6) (w 0xe1c1c2880920a6 0x121e24391c0868f 0x133411d8271068e 0x43bc278865b0a8a))) (q (q (w 0x2d3a11dc09b0002 0x23b443891370332 0xe148154271916a 0x3dec13589ef2376) (w 0xd1e45484f10a8a 0x31aa11dc23b1029 0x22944178c030342 0x434447544eb917a)) (q (w 0x23ac86c88e88b33 0x78c825904c8d6b 0x3652253c65b094e 0x118c45782730342) (w 0x1ad425388fb1072 0x430446d41eb83d6 0x129c0f59184894f 0x14545f484eb090e)))) (q (q (q (w 0x16d4877823b0d62 0x13c432d8545099a 0x26c25f857f0866 0x44dc5a741eb8002) (w 0x239a11dc8630e12 0xc8c89244a78d3a 0x13ac34e879489d7 0x15141a48271094e)) (q (w 0x404d881509e2 0x1c141b8427183d6 0x1ec41b8c8090ce2 0x31b42c883870cee) (w 0x2304275c3450342 0x1ad645e88a5105e 0xa3c29689ab14cd 0x19dc33786710906))) (q (q (w 0xfe40f187f50db6 0x1efe45588e9068a 0x78c3d28b730b21 0x16bc3df83451036) (w 0x1ad41c38809101e 0x9c428a81eb0b5e 0x151404d84f10002 0x236c27588de8d6b)) (q (w 0x151435a88331152 0x9c428a800109e2 0x13ae0f585af0136 0x22f445d823b1149) (w 0x20241c18d7a8477 0x21a441a87bf032a 0x30dc43646b59156 0x47941358f7a8f7f)))))) (q (q (q (q (q (w 0x13c411d86b521fe 0xe0c1b846b58a8a 0x31b444087b10cee 0x46ec1a286ab0b22) (w 0x22a446e88db11be 0x13ac11d84870d6a 0x196c2a284cd0b5e 0x12fc2bf843309e2)) (q (w 0x9c428a81eb0002 0xb3c04c41eb8136 0x7a4118915b064e 0x1c143fb8cc50dba) (w 0x27bc3d887a70ed2 0x15145b983450b22 0x205c407851509e2 0x10b413881eb0cb6))) (q (q (w 0x12fc000857f0872 0x8ee7e281eb8136 0x7ac1bd81c72265 0xc945c141c78002) (w 0x30e47ca861308c6 0xddc11d81c720a6 0x40f5881706f6 0x20542a2809b09e2)) (q (w 0x1c944ae8806838f 0x20242c88e3f0f62 0xdec2a283791e3e 0x205428a881709e2) (w 0x7ac04d8001038e 0x22ec23188e0838f 0x9c600088168477 0x80c4038e3f1e41)))) (q (q (q (w 0x3c7c305826b1012 0x10e42198f7b06f2 0x3144054325885a 0x118c0cb842706e3) (w 0xc94403830920aa 0xddc8da851506e6 0x43bc8c6827106f6 0x26c25f80010afe)) (q (w 0x23ea000c1eb038e 0xfe458f409ba332 0x236c7d38868838f 0x6000882283d7) (w 0x9c60cc8b37173d 0x66c181820914d5 0x212441788c10686 0xc9645288c71fd6))) (q (q (w 0xefc27680e92089 0xd0c34e8856890f 0x121c84644eb9436 0x21f2243c0011382) (w 0xd0c40489190706 0x21244178863064a 0x23f235ac8a51fd6 0x43ec34e88e31d2a)) (q (w 0x1c844d68a030e8a 0x202403a8f0f0e3a 0x289416683831e16 0x3abc8ae47c592ca) (w 0x1f662ef83bf0b9e 0x6343ec87c52345 0x196c2a28ae31332 0x42bc89c10ae2))))) (q (q (q (q (w 0x469c43147c5890e 0x34544f447fd9176 0x3cd24eed02b1872 0x218443787690686) (w 0x14bc8d387a11082 0xc0c7224a079e32 0x20cc454886711c2 0xe0c4048a0711c6)) (q (w 0x13b405f87fd13ba 0x281e63483bf0906 0x4372520d0c911e1 0x1e843928a6b9f4e) (w 0x290486289651d2a 0x2cde8d18a251e16 0x1ff2503c85b140e 0x13b405f80e113ba))) (q (q (w 0x2cdc63483bf0906 0x25c4070904493bb 0x281c4ee818d0b4a 0x15d42a284870f8a) (w 0x42bc89c10ae2 0xf061e08958890f 0x120c3ad879f1ee1 0xd0c1048c3b0656)) (q (w 0x3fac42488c1064a 0xc9645e88bb114a 0x40ac7f890f91871 0x364c7f847c5934e) (w 0x1f143b089dd93e6 0x27cc0cf8ff0940f 0x9ac5038b3793ea 0x3c8a503c5450fca)))) (q (q (q (w 0x215c412884f08b6 0xe4413583430cae 0x27cc59b82b1072a 0x1fe42728c3b0b82) (w 0x1e9450385810972 0x15141c287c50ec2 0xe1c40483250692 0x2c942d48c64864b)) (q (w 0x20448158c390412 0x151463483850906 0x15ec2be83871012 0xc960008487064a) (w 0xd22503d1e111d1 0x43d44fa4325864a 0x2d0e8298ff11872 0xd0c6b74b4f870a))) (q (q (w 0x213c78b8209024e 0x25248894b5391d2 0x211c87a88b09293 0x2d3c3ae4b71915e) (w 0x26d41399184969f 0x213446d88e108c6 0x1d763ae8b4f1152 0x15143ae8385166d)) (q (w 0x273a3aec325090e 0x30f41df84ed01d2 0x3a0462187a4969f 0x414c61c89f507f2) (w 0x13b41df8c3c9703 0x2e0e2a28b8101d2 0x36c25786a11079 0x163448583ad09da))))))) (q (q (q (q (q (q (w 0x310c3ce87a50f16 0x118c1fc81a10a5a 0x414c4f98c3913ea 0x120c2a28b83070a) (w 0x2d3c2be857b18d2 0x13b4074902a895f 0x121c2578c3d077e 0xd24000875d064a)) (q (w 0x13a42418fec864b 0x273c1c180e11012 0x218c38483430d6a 0x4372257c8a51092) (w 0x27d435ac8ab16a6 0x1b7c21986508ebb 0x19d433985810b82 0x13a427282e901ea))) (q (q (w 0xd0c3b08fd8969f 0x15147f889f30f8a 0x14bc83187a09707 0xe0c5a788090906) (w 0x15142578f191706 0x20542a2875d0946 0xe9421987f2895f 0x12bc2d78c590b02)) (q (w 0x12be19284870002 0x147f686bb00ed 0x34274803d0906 0x20bc6588d3301c2) (w 0x367c8d189cf0d42 0x218c38488c30686 0x22f445288c71092 0x20e2002c65b099a)))) (q (q (q (w 0x3a5442988fd2032 0x1de48e87a5134e 0x24041a186bb0721 0x1da43d28e8110aa) (w 0x14bc59c87a1134e 0x1dc07084e90906 0x3c645a186b516e2 0x213c0c8886880ef)) (q (w 0x12251c4a31156 0x40aa002c4a300ee 0x118c4da827321ba 0x22a442688db11c2) (w 0x151425780051176 0x273a002c325090e 0x1de61e91a322ae 0x19d2257c7d91879))) (q (q (w 0x1ad62748df3014a 0x2d0e1c190fd1011 0x23a4434869d0d42 0x81a5a7c8ed13ea) (w 0x30e425783f908b6 0x15144f4896513e6 0x269c7d387be96e3 0x164c3d887a50e4a)) (q (w 0x31a4257848308b6 0x12be2bd857d0a8a 0x28945208131235d 0x2dc41c18809095e) (w 0x1dc32d8545169e 0x42438325000a 0x205419284871db6 0x30f484f8d1480ef))))) (q (q (q (q (w 0x151445e88e910d2 0x1ff484f8c3c895f 0x466c3df4b4f8a8a 0x247407090ea8f7f) (w 0x2e043df89a70f4a 0x31a424184af169e 0x1514000857d0af6 0x239c48588f2895f)) (q (w 0x1e2c1d6890d0d3a 0x3a5405f879d09da 0x290409883f91a2a 0x151425791a3144a) (w 0xefc62e8834895f 0x22ac4348c3d032a 0x6644f94b4f93ea 0xefc27680e113d2))) (q (q (w 0x2d3e5a790ff187a 0x2894645819921ad 0x121c00084af169e 0x1603b8005064a) (w 0x1da4515859b01a9 0x3a043d887ab2056 0x236c47091bb08c6 0x1445d88e31152)) (q (w 0x1514243832500ee 0x31245eb8a92800b 0x1e7422d8a85187a 0x30e41fc8e95040e) (w 0x1de098854513e6 0x442192d10d1201 0x380a243c0b501b2 0x31641c383ab070a)))) (q (q (q (w 0x31ec2d68c9b0872 0x13b405f91a6895f 0x201c63483bf0906 0x42578348969f) (w 0x2d3c1d54b71800a 0x31ec2d6843918b2 0x12a25a7c0010a8a 0x14c40ad80af07ee)) (q (w 0x1d8c4d387150a5e 0x20dc18183910ec2 0xc8c34e88511436 0x25947f690dc9707) (w 0x56c05784a8978f 0x2c2438e83f70e2a 0x120c27480bf215e 0x20f442b8343178e))) (q (q (w 0x2be32d84cd1706 0x2ba1fbc32309d5 0x13a45b380e107a2 0x468c1fb8bc70906) (w 0x2d3c4b28a251916 0x142a28b711e32 0x1425784a6815f 0x12a6000857911da)) (q (w 0x23b42548b4f094d 0x1400080af0af2 0x10e462c8580815f 0x40aa253cc7b0b5a) (w 0x12a61df8c791d5e 0x236c4e091210b5a 0x1400080af11c6 0x12be1d28d24815f)))))) (q (q (q (q (q (w 0x400284a70691 0x2f1a1a4c0af0b16 0x43146458a2507ee 0x12bc5b384830692) (w 0x140008545094e 0x30f2057c0af0b16 0x42d68b4f0952 0x140578b71211a)) (q (w 0xfa41ef8926815f 0xd2625385a51382 0x2592254c9c121ad 0x6342d2897101d2) (w 0x216c070896489d7 0x12bc2d2897109d6 0x1400083490952 0x205a002c0af031a))) (q (q (w 0x400283498af2 0x12a65b9880e800b 0x142c58b711db5 0x128c1c84005815e) (w 0x20248718761070e 0x213c5a981270686 0x2be34188db1156 0x459433882df22e5)) (q (w 0xfa470f85af1b02 0x1b2439889c10bc6 0x36c18f44eb8d06 0x170470a84ed057e) (w 0xe144bb89f901ea 0x1a0c57d86c90e62 0x25dc3384b099a86 0x350c58485af070a)))) (q (q (q (w 0x32584c7310d06 0xc7c65883830ff6 0x43d443747fb8876 0x2d3e8d3884110da) (w 0x2d3c4338f0b1901 0x13b405f87fd1f82 0xc3c4bb89f90b82 0xafc1b689790ff6)) (q (w 0x125c25c85811c2a 0x2bec2ee81610906 0x1cc417880af082e 0x54c2a286830d92) (w 0x400284eb1612 0x402c43640af8646 0x38fc786886710c6 0x25dc19e83831012))) (q (q (w 0x19c424b8e15051e 0x2bc2d78b6718b2 0x2c2434187310a8a 0x400284eb095e) (w 0xc8c58484a30646 0x2be000800509d6 0x3ae433884970f65 0x30f42f18e1f0b5e)) (q (w 0x1b243988323015e 0x2be00080050d06 0x2fea3d9c68316f1 0x210443087a10686) (w 0x1fee78c91a70a5e 0x219c1a18c0b1651 0x61c3fd88a9109a 0x387c6c080bf031a))))) (q (q (q (q (w 0x1b242a289c107d2 0x1fee39882f10d06 0x353c15f8a3106d9 0xc8c3fd84af1c2a) (w 0x12e424187310d06 0xc246b583728ff7 0x202448484a9102e 0x1ecc1c38c5301d2)) (q (w 0x236c8d3886881d3 0x2fc8d388068ffb 0x20241c18f669613 0x22a447088dd1fc6) (w 0xbc43fe8b091176 0x1aac44147fd817e 0x65441a830f1613 0x2ca645588e710d2))) (q (q (w 0x2ca487f83152001 0xf8c70f80e90ffa 0x15e42be8c3d0bce 0x1ecc75c84830ff6) (w 0x2bec3988545015e 0x1434186c90ba6 0x1cd443440058002 0x2be47488db117a)) (q (w 0x3a64a887010fad 0x44744e7873513d1 0xde440485452056 0x1cd6002837b06ee) (w 0x16ba3d9c2091649 0x31244b247fb98d2 0x2ca61bd80048ffb 0x1a241d587e90fc9)))) (q (q (q (w 0x1400087350d16 0x1ecc2de886a8fd3 0x20440bf820907f2 0x274c392878b1036) (w 0x3c6429787a10f3a 0x3147d545bd9c7e 0x220441982090392 0x16f446f88dd10ce)) (q (w 0x16bc71f86b50906 0x26643ec818d035e 0x2ca43f484af15c6 0x202439a86890a8a) (w 0xc8c002800106f2 0x16f41bb80048b7b 0x3fc40c989e88b7b 0x40ac4fa89cf1702))) (q (q (w 0x42a289c106ee 0x64e59485bd000a 0x111a3d9c7fb0d69 0x2a2c03a82530c86) (w 0xfe41bc88090412 0x44744e789e920a6 0x1e744e9878b150a 0x205478c852f0f42)) (q (w 0xe9419187b30906 0x16f4594819306ee 0x1cd434480050a8a 0x1e8c3c341938002) (w 0x27a482983f906f2 0x1e743c591a9223a 0x1ff44e788150f7e 0x1ecc241866706f6)))))))) (q (q (q (q (q (q (q (w 0x1a2419180050a8a 0x64c61e857d0af2 0x141bb87350002 0x13b40138dfc8327) (w 0x16b42dec3bf18f2 0x270439ac9650c87 0x4002819306f2 0x1e8c25389648f47)) (q (w 0xeaa3d1c0010326 0x1e8c2be857b0e6a 0x64c000800506f2 0xa844bb8ed28327) (w 0x141bb81928f47 0x273c80e89e88327 0x1ece4fa8c391fe2 0xca23ecce770bdd))) (q (q (w 0x1de41db47e99e32 0x111409a81330f0e 0x21b4898869d07f2 0x13923bcc46310e2) (w 0x178c2e083ab0972 0x345c73785af0872 0x108418981c3133a 0x1a0c39886c915f6)) (q (w 0x419180050326 0x64e28589c0800b 0x16443d8876913b9 0x3dec13584a313ea) (w 0x13c42a283870706 0x2d4c4554421921e 0x1ff680788a48ff7 0x273c2c887c50f49)))) (q (q (q (w 0x1147cc47c5966e 0x269c89885311e1e 0x16443d887a50e4a 0xb341c284a31e32) (w 0x196c2a287fb0f8a 0x64c210880909e2 0x10862668001000a 0x1fee25784a72391)) (q (w 0x236c4268343068d 0x16043fd84211152 0x1425f890f0326 0x199c05743478002) (w 0x20246248c73070a 0x27d434e838311ce 0x15e42a288ed187a 0x27a2057c001068e))) (q (q (w 0xe0c4b289cf00ee 0x3e942e74077870e 0xfb41f08c4904d6 0xfe44878c3d1ef6) (w 0x259461c89cf0412 0x11413844219012 0x22944318f9912ba 0x1ec4392865b099a)) (q (w 0x120c63947fb8b22 0x1fec7d387bf144a 0x1ec43d28725134e 0x30f449590ff0b22) (w 0x20242be84f10a8a 0x1dc2108385059a 0xd1c0028001015e 0x2be400873680ef))))) (q (q (q (q (w 0x1e9440485a90c22 0x16441c18c491526 0x24ac6ff902b218a 0x236c46f890f187a) (w 0x15e42be8d4700ee 0x13c40008545068e 0x9ac1c74077800a 0x64c2a2875c868f)) (q (w 0x1fea3aec001000a 0x1efe16687fd070a 0x1fee27883830f89 0x214c47d82731b61) (w 0x25544584999915e 0x3c64879859092ab 0x20244cc83850946 0x1d743e287bf0ff6))) (q (q (w 0x64c03b84f10a8a 0x215a3aec0050002 0x26d41c7864b0d72 0x28ac1c1880904e6) (w 0x16343d887ab0ed2 0xc948d183f708c6 0x129c86b89651916 0x1dc27885450eba)) (q (w 0xc9600280010326 0xbdc1c7c3831101 0x1ec440487690722 0xd0c619859104e6) (w 0x236c42688e1033e 0x64c19288e31152 0x1427880010a8a 0x41a4819f80ee)))) (q (q (q (w 0x4d409986f6864b 0xedc74a80170eee 0x1e944ff89a71216 0xfe42318b1d0b1a) (w 0x30e44e790530b6a 0x3f84404401792ca 0x6841818a170b22 0x231c461882f2346)) (q (w 0x285c8464133914a 0x3e9c3bc809a826b 0x1e9439289ff134e 0xe1482885910f62) (w 0x251204dc545099a 0x22c41fc8b1d070a 0x4d4404809b115e 0xfb41f080170266))) (q (q (w 0x1514266852907a2 0x1449584bf09e2 0x67c2be857900ee 0x423204dc3250002) (w 0x24ac25f85291d3e 0x15f42bc80050136 0x40aa04dc001033e 0x3f8c46e8809142e)) (q (w 0x37fc41983030d3a 0x30f449583ed07c2 0x238c45488db11c2 0x15e42be809b1176) (w 0x42a28077033e 0x64c8d44077800a 0x26e0008077000a 0xde4404837b0f65)))))) (q (q (q (q (q (w 0x26c03b858b06ee 0xde41bb84208267 0x1dc0008133000a 0x4d41bb8016826b) (w 0x13340998c3d07a2 0x1dc00284f10a8a 0x463200bc09b0002 0x162c03b8001094e)) (q (w 0x463204dc0170136 0x5c04d8c3d1d3e 0x205403b80050002 0xde42518d7a802f) (w 0x8244048383070e 0x213c78b81271ade 0x1de28a850d11d2 0xaec1b6823f1ef5))) (q (q (w 0xc8c5e185af13f2 0x10cc00086831c2a 0x143425f85810872 0xcaa04dc005002e) (w 0x1e9438281e31fd6 0x4132099c2090f62 0x16442c687fd08c6 0x67e0998998826b)) (q (w 0x3c643f48be70a5d 0x1e944d387b10e0a 0x67c404838703c7 0x1454278809b026a) (w 0x12fc70a833d00ee 0x1400b850d0d06 0x164204dc5450002 0x67e460906d0266)))) (q (q (q (w 0x214c192c12721c5 0x41c2099c7a50266 0x67c2c8858d08c6 0x26c32790df0266) (w 0x1454278854500ee 0x1a0c25f8e15067a 0x1400b850d0002 0x16042198f7a80ef)) (q (w 0x21340ce89ef04d6 0xcf446d854509e2 0x434184bf1c2a 0x5c28a88330a1a) (w 0x238204dc8a9000a 0xbd4440809b0b36 0x16443d88769187e 0x13c42a288a913de))) (q (q (w 0x1a0c25f8e15067a 0x20cc426819d0002 0x143403b88db0a2a 0x2202099c005002e) (w 0x179446e86ab06ee 0xd940e183191e26 0x1dc099864f2062 0x1428684bf1c2a)) (q (w 0x30f400080170d06 0x1400b85110002 0x19cc75d875a80ef 0x70c10182bb0656) (w 0x25f42f4860b1462 0x4ce093833d0d06 0x11841d885d50e59 0xe4469380f70eea))))) (q (q (q (q (w 0x2cc09988eb0726 0x1d84389815b0162 0x22ac093819b21c6 0x22f441a884f11ce) (w 0x1454341850d09e2 0x96c14340b3867a 0x17a43058a3101ef 0x27ba099c97d1f12)) (q (w 0x211c42a82730342 0xe1c4048325104a 0x4cc09a87a503c6 0x145434184f10166) (w 0x3f042c740b3867a 0x67e35588428267 0x78e192885106ee 0x78c3d28d850265))) (q (q (w 0x13c4059864f102e 0xcf428a86830a1a 0x30fc17a838e8167 0x1ec413987691012) (w 0x26c09a89ef11c2 0x67419e84f11152 0x236c28a8833109a 0x10cc21c842d0166)) (q (w 0x12fc70a8581083e 0x403b84a70d06 0x1400b850d0a8a 0xed4090815a8137) (w 0x1dfc3948ba10162 0x8c431087cb0f9a 0x28ac2e98b471ad6 0x1eac789871913fe)))) (q (q (q (w 0x78418c87b10f4a 0x23840e184631d02 0x26c3278d1706c2 0x20cc42688dd033a) (w 0xcf405988bb11b6 0x107c2198439085a 0x151425385811c2a 0x1a0c28684bf0daa)) (q (w 0x1400b85150002 0x144461e80770be6 0x60008005002e 0x47c3b091c71871) (w 0x167f888070726 0x21e44d38b231d91 0x151458b86a10ec2 0x224441580178606))) (q (q (w 0x227445188451142 0x144e740779126 0x1f9413589f3000b 0x1dc2a2838106fa) (w 0x160c2c38e6d031a 0x2c8c438409b8002 0x269c463885711fa 0xe546cb87610d42)) (q (w 0x27cc058c5450562 0xe041be87e504d6 0x161c00080770136 0x1de2c18e6d031a) (w 0x146cb86a11fe9 0x1f94135809b93e6 0x2034059c54506fa 0x39b40c68077034a))))))) (q (q (q (q (q (q (w 0x1de2c180010b0e 0x3b4090c3811019 0x92412086528267 0xcdc043805d00d2) (w 0x30ec86a837f0672 0x18f4174845b0266 0x2ef405283ad0b82 0x19cc55a84e516ce)) (q (w 0x12e426287f91592 0x42a280770752 0x5a034c4171ce2 0x2284448882b232e) (w 0x224c44e88a3108a 0x3fc40cd8826802f 0xdf4059818f0b2e 0x143c2c380170702))) (q (q (w 0x160c0008069097e 0x2e942d481c6802f 0x2ffc3fa84831002 0x224444f835122f2) (w 0x224c44e88a3108a 0x14139905280d3 0x3f7c13980b0800b 0xdf41c089f3000a)) (q (w 0x3bf483440058a8a 0x232442c88ff10e6 0x2024002858680ef 0x1514000806906fe) (w 0x27ca002c583002e 0x1a4002837d22d2 0x162a28001002e 0x40e2058cfb51191)))) (q (q (q (w 0x45a440740b386a2 0xdf42a2809a8267 0xe041bf88091212 0x5c00080690b0e) (w 0x414a034c5450b06 0x273c81c8c391366 0x26c08f8ff08137 0x634736409b900e)) (q (w 0x160c002850f00d2 0x71c526916e800b 0x228c4228891113e 0x3fc2034c893113a) (w 0xe044f9809b0166 0x1fe42d480690536 0x5c00284b9098a 0x2032002c0010a8a))) (q (q (w 0x12e45d740178002 0x26e1be896480d3 0x205400291eb002e 0xddc3508878800b) (w 0xdd400280011142 0xbc458b4005800a 0x1fd436d86770d9a 0x14b43d089a70ed2)) (q (w 0x211444883f906a2 0x225c449889d1146 0x63e5ef888e8167 0x1e2c5508c130895) (w 0x14b43d0879d0e4a 0xdcc82b807507f2 0x39b40c683810766 0x2e9c241850d22fa))))) (q (q (q (q (w 0xdf440a837f1012 0x2fa45d384830166 0x45f4736818d15c6 0x142a280010a1a) (w 0x218a059ce710b06 0x21b20cec8491856 0x6741fc88531856 0x3764431419d8a5a)) (q (w 0xdd440641e19092 0x2ce00080b303c7 0x224c44891c310bd 0xc661bf83870537) (w 0x1d844d38e6b0a59 0x782192c3510726 0x229480480b10e36 0x5847db87628163))) (q (q (w 0xc941a884830726 0x38fc0588805101e 0x2222058c0771212 0x2c20f0c83b05ea) (w 0x151418c88090242 0x14340c680b30002 0x3cd2058c583000a 0x45bc4048325933e)) (q (w 0x237c470837f06a2 0x239444b884d1152 0x2cc00085450162 0x184c82b40b1831a) (w 0x1fd40c786d70612 0x1dc1be819d134e 0xc6440481210536 0x143456b8677031a)))) (q (q (q (w 0x2c440a8ba70906 0x1473880010a8a 0x450a03bc0b30b06 0x201a058c50d0306) (w 0x1c9482041839646 0x63471f81830f42 0x205440888051036 0x1b5a0c1c3791012)) (q (w 0x69c0c1419da012 0x2c42c38e6d00ee 0x143473885450166 0x3da03bc583000a) (w 0x182c3f285e91f2e 0x2e9c6a78cbf073e 0x1a473685870872 0x1434738807723d6))) (q (q (w 0x21ea058c583000a 0x253456b40b38d56 0x353c2c384390162 0x1dc8f58ba700d2) (w 0x39c42c180050a1a 0x15cc2bb90f0800b 0x1de000812080d3 0x39ca058c37f1019)) (q (w 0x6f452240f79e8a 0x2c600080b08243 0x206a0c1c0df18f9 0x41120d3c17f1fae) (w 0x1a48d88be906fa 0x1a60028001101a 0x301a14dcfd702fd 0xc6627484ed0906)))))) (q (q (q (q (q (w 0x42121a4c19913d1 0x4034809b8136 0x36b45718d3e86c3 0x2c2447343658aee) (w 0xc643929134871f 0x373403a87a109e2 0x202a1cfc3b30a5a 0x1c9471f880712ea)) (q (w 0x14542c890550f62 0xe7c2418b6709e2 0xdcc1c7905707f2 0xd940b485451012) (w 0x16bc3fc800506c2 0xe7e058807700d2 0x1e541d981990165 0x3b6c1cf40b3871e))) (q (q (w 0x1fe4002836106ca 0xdf403b80690b5e 0x5a034c815002e 0x19e2034c06906ea) (w 0x1fd40e386d70bae 0x1e744d38a2b150a 0xfe45ff852d069e 0x3bd463443618c26)) (q (w 0x33e21b2c5730aee 0x264c3e987f50d7a 0x118c30987c71002 0xe7c63a81c6873f) (w 0xd8424183651132 0x228c448889f1142 0x16d42a28893113a 0x1e7454281c686c3)))) (q (q (q (w 0x30e41fc852d20a6 0x16a42a289cf2072 0xd961b2837d0906 0xdfc77a85bd1b59) (w 0xd821b2c37d06ca 0xd245c0439f86fe 0xe044e789f513e6 0x1a41b083650a8a)) (q (w 0x373a1d8c001000a 0x1d461c905307f2 0x27d44f9834913d2 0xec42788381139e) (w 0xd841b2839f1012 0xdf4000800500d2 0x4002806906c2 0xd8623188fa8693))) (q (q (w 0x15cc2bb850d0bf9 0x3a041c68aaa86cb 0x1f1c40089930fa6 0x471c3e9438d88c6) (w 0x349c1068aab008e 0x17ec2d587b90e7e 0xd3c1a6838d163e 0xfe430d861308c6)) (q (w 0x228c448889f1132 0x9342da8893113a 0x71c5268a9c841b 0xe7e47788e911d6) (w 0x17e2106c37f0419 0xec646488c12012 0x25aa0d3c1a7100d 0x17421dac67516c2))))) (q (q (q (q (w 0x8321dbc3c903ae 0x1a4000865b0a8a 0x836002834906ca 0x9cc231838d14c5) (w 0x227c44c8809038e 0x224c44e88a31122 0x4f4110833a871b 0x70c6b18e730016)) (q (w 0xf464d1816c827b 0xc7c082810101b2 0x15fc21d813d037a 0x58436884c50cd2) (w 0x13941be85c10702 0xe3467d84e916c2 0x141b2820d0b52 0xd242a2800100d2))) (q (q (w 0xfb66378bc4827b 0x230c43e882f0342 0x25421fbc8bd114a 0x23ac1c581c70f82) (w 0x108647788e91156 0x112c22483f906c1 0x21bc33e87ac86c3 0xd8403a894510e6)) (q (w 0x10842c887a513fe 0x41d4277818d075a 0x118627883f701da 0x10841b0899b04a5) (w 0xeb44848edb1c7e 0x8840de81db0b9e 0x19cc19d86c30406 0x2694230800b053e)))) (q (q (q (w 0xdf440483f70702 0x33ec2d483650a8a 0x32b421d851509e2 0x3b6c71f81a688c3) (w 0x21ba0d3c5450236 0x2a84439886d038e 0x1ec43d287251002 0x41d40c684210b22)) (q (w 0x39c40483f7034e 0xf241be84ef017e 0x32b421d84610012 0x33ec09e84f10a2a) (w 0xd9410685a9071a 0x403480050692 0x3cec276413d8a8a 0x2bec36685c10386))) (q (q (w 0x1e4c41c41a78d92 0x21b4210c88711f6 0xfdc230cb2511d2 0x84c0d384f10a2a) (w 0xcec40483810406 0x16a41be89a5001a 0x3b6c71f8fdc834f 0x151408d852f0f42)) (q (w 0x1b340e0831e8a53 0x14a419d822115f6 0x1c64d8c7d01be 0x281c2c842219012) (w 0x1664477452991d2 0x160c87f85908b07 0x1e9429483f90bee 0x14bc3ce89a7150a))))))))) (q (q (q (q (q (q (q (q (w 0x1182294c11b0276 0x14a419d83810406 0x884278851507ee 0x199c0d3837d1012) (w 0x4f424184970cda 0xd9410685a9071a 0x403480050692 0x1084898413d8a8a)) (q (w 0x3f0453141a79d2a 0x2304461887504e6 0x88645e88c9114a 0x38fc4038a1d101d) (w 0xbc427480bf1212 0x43fc57d86d10cce 0x20242a285a9073e 0x8842f283811ac6))) (q (q (w 0x15142d48001071a 0x22dc79a89028843 0x14a60f885ce88c3 0x19dc33986cb09ba) (w 0x1ec43b4846118da 0xe0419790ff0b22 0x145427885e5067a 0x13c428a83f7073e)) (q (w 0xdf4404833d0842 0x4f41ac83550386 0x141b285a9071a 0xd242a2800100d2) (w 0x1454621413d841a 0x2aac3d687d32202 0xfe413984630c26 0x224444f88991012)))) (q (q (q (w 0xd56449889d1146 0x1b343fb86770339 0x3a43eb82f10faa 0x40244528ca70ba6) (w 0x2a720cec8751186 0x1c240ce4325864a 0x151446488bd0702 0x24a41da419d86ca)) (q (w 0x2224168839486b3 0x22c21c6cd6b1162 0x6648dc88b719f2 0x1f4c12a838d2076) (w 0x1e3c4ff876913a6 0x174135806b06c2 0xd640e182130496 0x2ddc2e983ad134a))) (q (q (w 0xe0440b8ca71bfa 0x6746ea843b0872 0x20242a2836506aa 0xf246f385d08427) (w 0xd541be8213000e 0x164a109c54506ca 0x3b6c192424b9bbe 0x23bc47488ab11d6)) (q (w 0x3a3c41143599012 0xe041ac881d1036 0xd540ce8213067a 0x39320cec54506ca) (w 0x21a441a827300ea 0x22ac44188eb0716 0xd660628aa08427 0xe2e444886f1076))))) (q (q (q (q (w 0x1ac10991e706c1 0x25ac83a805d031a 0x19d414f8339066e 0xe046fe83ad09ba) (w 0x37541be880907ee 0x84a19cc51509e2 0x22ac4348835032a 0x16444d481a68427)) (q (w 0x46c09d821321fe 0x6d209dc4f107ee 0x202409d90750702 0x151419c800906fa) (w 0x14546ea843b06ca 0x3cd454e88ae8277 0x1c943fb84610716 0x16443d887a70ed2))) (q (q (w 0x20241c0821321fe 0xdf4110851509e2 0xd540ce813b067a 0x83409e87f90afe) (w 0x42a2834906ca 0x20540348417000a 0x4f606288028277 0x78c09d419d9016)) (q (w 0x404d813b8002 0x69e1be8f668137 0x1b244bb82df1c3d 0x1b5c33b86710d9a) (w 0x125c29689a70fea 0x14346d68ad10906 0x1aac43c41e38a8a 0x242c2dd81c6841b)))) (q (q (q (w 0x3a043d289ff1002 0x8341c2885f0332 0x22741fc85451122 0x2264451889f1126) (w 0x8841bb820c8443 0x226c1fc861303c6 0x224c44e88a3113e 0xdf41b941e38b5e)) (q (w 0x111c73e8aa08443 0xc64392878b017e 0x14b403a87a10f3a 0xf7c7b543198766) (w 0x19d407b84e50356 0x415c1fc83190906 0x16bc1bf88090702 0x78c2868dad0442))) (q (q (w 0x1a409d809b0002 0x78c1be8545000a 0x1a409d80010136 0x16dc3ca4221800a) (w 0x1e9422286450b26 0x184c2318a2b0f16 0x14b4184879d134e 0x31043d3431987f2)) (q (w 0x19dc27885910612 0xc64241866f16ce 0xe04059818f20ae 0x15141b985af071e) (w 0x4002809b03c6 0x1a409d822102d2 0x1a404d81e306fa 0xdd409d8001000a)))))) (q (q (q (q (q (w 0x1a4002800103c6 0x225a034c09b0276 0x1a446e8001034e 0x10b410c40698276) (w 0x1cd46d6409b8872 0x5c034837d1dea 0x2d9a059c0050162 0x259209dc4b9097e)) (q (w 0xdf4059806921de 0xd948fa40b3802e 0x5a002c0050166 0x182a002c00506fa) (w 0x10cc3f2865121a6 0x15fc04d842d0872 0x2d9c3338ad6834f 0x9cc03a8f2483c7))) (q (q (w 0x43fc18488070b22 0x78c27885150426 0x182c10191ad06e6 0x20242a283810c0a) (w 0x10b421c80b3034e 0x4ec2bf80170136 0x1a4002816921de 0x69e106889a8137)) (q (w 0x1a400290ef0002 0x3c1a04dc09b06ea 0x12e42628cfb15f6 0x32b42628ad6841b) (w 0x448a109c1690afe 0x2e6c66b800717b6 0x2dd40e1821f052a 0x19443058f970bd2)))) (q (q (q (w 0x10cc21c842d0fca 0x2cc09d83830afe 0x26c00290ef02d2 0x27ac740421980d2) (w 0x40f4101819904a6 0x78c1c2860d10be 0x202413988930a8a 0x3d2a0f1c89f0706)) (q (w 0xbfc17d85b91c32 0x3f8c6b589d30c3e 0x20ac88087b10f5a 0x78c27885150b1a) (w 0x15141c1880904e6 0x118c448889b0be6 0x94a0f1c893113e 0x78a110c273207a))) (q (q (w 0x8641098439085a 0x2cc00088a31132 0x26c03490ef02d2 0xddc04d837d000a) (w 0x3a7c32140018136 0x31642ba837f0756 0x5c00085ad094e 0x1a639287c8800b)) (q (w 0x1f6204dce9310d9 0x143427540b38c4a 0x78e25f820c82d3 0x24246c28fc10495) (w 0x3c4a106c809102e 0x8340e185e90cb2 0x1b941ab835b0866 0x78c70a8581067a))))) (q (q (q (q (w 0x5a434180170a8a 0x2c60588001208a 0x4ec0f1cc931c29 0x48228683002e) (w 0x12e40f1420d895e 0x2bec18a820d02c2 0x5a405885150e62 0x48228683002e)) (q (w 0x18040a8833a8163 0xe740c38e6f01da 0x125c7dc8d8122ca 0x1b2475c83e91c3e) (w 0x1a0c00b850d1382 0x41140588b8b000a 0x2dcc4fe41518002 0x220c45588e70392))) (q (q (w 0x17a432841619212 0x211c7f3886082d3 0x4d44f787b11152 0x5a44848e3f02c2) (w 0x13c428a80770946 0xd6c21981c315f6 0x160419e86e506ae 0x544257813b1c2a)) (q (w 0x5c2a2837f1012 0x411405880050d06 0x1600b83750002 0xf04080810507a1) (w 0x27e48b9829f1c3e 0x3e6c31d85af0492 0x32b436485e30bce 0x21ba03bc68306ba)))) (q (q (q (w 0x205c7e080e902f6 0x3b6c4848e3f1e4e 0xe0408d8e1f017e 0xdfc14b88090676) (w 0x2e2c31686010386 0x2be4308854500ee 0x15e42e98f9b05e2 0x32b436485e70bc6)) (q (w 0xd7461e86830afa 0x15ec2bc8cf306ea 0x5c82280050afa 0x600b837d0002) (w 0x3a62002d1a1100d 0x5e0008b670276 0x1de35086a71209 0x1dc445869b1119))) (q (q (w 0x36b477a8c8e80ef 0x3a684a88708163 0x3b7c2ee86331af1 0x2b3c00b41359d12) (w 0x20c4064885c802f 0x11c489c8b688193 0xe6c143413b8a1a 0x58616d897682a3)) (q (w 0x2f720b4c55323b9 0x28640e1417b8f02 0x1b2452a86d0830f 0x3dcc09185e70486) (w 0x18a47cb86548393 0x1b3456a867283c7 0x722106c6850972 0x15d457189c11586))))))) (q (q (q (q (q (q (w 0x3f9442241c98ae2 0x84e44b8893113a 0x866239864d1761 0x3c6a124c9ab1b15) (w 0x26f2125c17d123e 0x1d0450e42978806 0x9cc79f827312a2 0xd4436d431980ea)) (q (w 0xd2660984488673 0x2e347f982c30c71 0xd962b18c8c86ab 0x1dd2058c5650161) (w 0xc7a1c5c4fd0a02 0x824794438d8586 0x11cc80d439b87f2 0x2b8c3198bc2873b))) (q (q (w 0x2e344e6868f0386 0xe76666839d1586 0xe7e4ae89171989 0x24541dac7611991) (w 0xfde79a90dc87a3 0x112220bcf090891 0x133c3c844219336 0x3ac6c8443b894a)) (q (w 0x1b342f38d1088c3 0x1d422444a58da2 0xbbc1be8eb2894f 0x15242c944af8d9a) (w 0x387c2f644cf88ba 0x13f608e817e89d7 0x602296c0c10df9 0x2c077458b9f1e)))) (q (q (q (w 0x794128458d800e 0x12cc047876c8b1f 0x640f28a58811f 0x9541298093008e) (w 0x1c944e9818102fe 0x12545974597855e 0x6402386fc8b37 0x5fc12a82530126)) (q (w 0x1d448a892d1542 0x16f63198dd68b77 0x164a2eac68f1719 0x90c59045d79402) (w 0x332431045fd9786 0x163c5c446018412 0xe542cb83928b1f 0x2e6425745978ed2))) (q (q (w 0x13b427486d107c6 0x462306c515061e 0x182a30dc16f121e 0x1c940c0461f886a) (w 0x190e0df85f08c43 0x19662ca8a010891 0xcf4377467988c6 0x1da4515839316d6)) (q (w 0x9cc2ca87b10f56 0xd4479a469d88c6 0xf9c1f08af68d73 0x1b5651f84588d7b) (w 0x1baa36bc4710bf9 0x1e6c29946ef857e 0x17746e38b8c8def 0x1c6e60f86cc8e13))))) (q (q (q (q (w 0x3522396ce371795 0x1cfe36887358bd2 0x32b41e7916d16d1 0x96c74447419796) (w 0x96e2d985b10c16 0x1d76119822b0655 0x212158c2b114d1 0x1b22042c18b070e)) (q (w 0x1dde5c6876d9d72 0x1b9a3bccb0f088d 0x179c32b477f96aa 0xfd408d8b648f03) (w 0x336a3c9c53b1bc6 0x33742d947958c66 0x1e762f48a0916ee 0x1ece09886f712b9))) (q (q (w 0x1e2c2cf845b088d 0x5fc14d87210a8a 0x17f40e1429b87f2 0x1e74348881114de) (w 0x337a3dccb8d0baa 0x1b4436486330e6a 0x17a457947358ca2 0x2ea439a47bf8e6a)) (q (w 0x1bc48c7831e8f83 0xe141d5868f0d9a 0x1e422a8c09080e 0x16f473786e08f8b) (w 0x26223e5c7bf0f82 0x207c351886b1436 0xdf415182ef017e 0x3b6c59a805d00d6)))) (q (q (q (w 0x101c21f8c3d1382 0x39bc34786c50756 0x1b1467e86cc8d8b 0x29f4120826b0f96) (w 0x1f1432a823704f6 0x1efc3e085bd001a 0x203c39a85e70bd2 0xe142168de08d8b)) (q (w 0x1ba4376868f0756 0x1b14370800b0bce 0x16f4737827b0e6a 0x1b163df86550f82) (w 0xeac3e2c42d16c5 0x179c37486ed0d1e 0x1f042de86c50e6a 0xc1c37045bd8f7e))) (q (q (w 0x16f434886c58d9a 0x1f06785880c8f7f 0x38523e5c9d70dd5 0x3dd41068c3d1382) (w 0xafc18387cb0f7e 0x16f43488fcf0d9a 0x1ee439a85e70bd2 0x16f62c98816841b)) (q (w 0x203c1c887671326 0x11c422d833d1db6 0x3ff45374735841a 0x1cd6106873505e2) (w 0x70c23786331ced 0x28243268e6e8f7f 0x83439a87be8f97 0x29bc3478afa8e6b)))))) (q (q (q (q (q (w 0x225a39ac20d0e6a 0xafc366424b8496 0x42bc12547bf8d22 0x1efc3e586c48497) (w 0x8343dc87350d22 0x70c31986e68d8b 0x1b3415f8afb0a8a 0x1b142a28f7f0dd6)) (q (w 0x39fc36946c5841a 0x1b8c38d86d38bd2 0x30ec43f471b8dca 0x1cc418f8a6f0972) (w 0x1c6c0e086e50da6 0xe1437083850dc6 0x3dfc5aa8e768da7 0x39da369c6d308de))) (q (q (w 0x3dfc3bf46e38c4a 0x1ee410686c50da6 0x18142158bb0841b 0x47c411c86ec8da7) (w 0x2042372c63314f2 0x15142c9471b841a 0x1dfe0ca89188e6b 0x17223dcc2731851)) (q (w 0x5f23dfcb8707be 0x36b428c47cb89ae 0x37418545199d7e 0x152c2c8430b8066) (w 0x1f5e3b089508fab 0x84a3ecc0b502dd 0x1ab444342139cc6 0xafc16347e591a2)))) (q (q (q (w 0xb1e2e086c8857f 0x274c1ca82d104a1 0xb6451d47e98ed2 0xc4c80b47fb85a6) (w 0x1b241c686d08627 0x1ff665a8730871b 0x1a3c56d8d090d99 0x20c62b383a9074e)) (q (w 0x18ea42cc4630b29 0x146231dc1c10d22 0x10b422845198356 0x21d6816825690e3) (w 0x1dd2445c9571151 0x2a22279c4f309ea 0x3a2c29f450b8a16 0x143400b48d18a76))) (q (q (w 0x43401c401796de 0x173c22b81f10036 0xeec2d286d107e6 0x1f4200dc51d0bc6) (w 0x475445440398322 0x23fc2a98852821b 0x228417b88908323 0x21345cf884485ef)) (q (w 0x43444547d19082 0x4c444f410d912e 0x413c455484191c2 0x1b8624986e09117) (w 0x201a482c27304a1 0x1c6a48cc7250302 0xf9c24049299a8e 0x255e351881e929b))))) (q (q (q (q (w 0x2daa4bbc33f1a4d 0x8e430347018e02 0x86c30746078dda 0x103c7c949998826) (w 0x1c063808f349337 0x24ba4cec0350229 0x103c4884995932a 0x269617a8e4c9347)) (q (w 0x26ae2bc81ab0b45 0x1b2c3478ac50da1 0x112e03a844a936b 0x3ba4eec90f1ef5) (w 0x205a4f4c50d1eae 0x48c14549eb9f82 0x65444541238486 0x222e87f883510d2))) (q (q (w 0x28061c9899f1f61 0x343a50dc2731555 0x187a522c1551b0e 0x32d4077461f8856) (w 0x42fc4754a4d995a 0x296625d849e94ab 0x298e4588fdf0725 0x29a64818273116d)) (q (w 0x29f66ad8a590d99 0x21a24f4c9e90d99 0x282c225474f8e9e 0x9cc5004a0b9542) (w 0x232445e88a51176 0x104c2d94a899186 0x1122545ce09155a 0x47bc42744d189a2)))) (q (q (q (w 0x236c47488ef117a 0x22ba549ca2f1132 0x191453482730c26 0x1f2c61546458c96) (w 0x1f2e4d38915023e 0x3252534c761100e 0xacc36e8235096a 0x1fd40ae815b0672)) (q (w 0x201c08f87cb0e26 0x7a42a9869f0d4a 0xce658b83510726 0xfd45a081691121) (w 0x27ec62b85ad0406 0x31c01880fa82d3 0xbc418784f1105a 0x184c4588edf171a))) (q (q (w 0x1f7c3958169115e 0x184433b86810fc2 0x8d421484b5056a 0x5740ad86dd0db6) (w 0xc608f88b50aa6 0xc41a5837d1121 0x1f2c38787130fea 0xce443d8861115a)) (q (w 0x1a947de86ad14d2 0x2d72018c69f0d52 0xaa40bf41698a96 0xdf440542358262) (w 0x3d942fe42a98d5a 0xce61eb81ec856b 0x2032214c06b0c41 0x1a1c76f44b58552)))))))) (q (q (q (q (q (w 0x14843684713860e 0xddc43f472b861e 0xebc1ff47cb899a 0x1b6427d85f509b6) (w 0x153c2a886810eea 0xc242919b0a66 0x1bfc3a587850fc6 0x33246d981e9044a)) (q (w 0x1fdc3cb8761198a 0x1c7438f89151406 0x1a9435680c7160e 0xe1a281310d3e) (w 0x33243ae81e913bd 0x1fdc3b086d9198a 0x1a7c356871d122a 0xe0c0f943af868a))) (q (q (w 0x247c05f82ef022e 0x3d5c2908677075e 0xcac0018837061e 0x4c4266887f12b6) (w 0x22b41a2816911ce 0x7ce14786a90f96 0xc14149874d0ea5 0x332406681e9054e)) (q (w 0x1d8448f8b07198a 0x7cc3ad87550e06 0x4c434f86a50d5a 0x7ce35487cb115a) (w 0xbc22d83dd0ee9 0x174c08b85a70dfa 0x15142a78551008a 0x466c299872b0a42)))) (q (q (q (w 0x34426b883705e2 0x2fc26c80cd09a6 0x257448f8b07198a 0x26b4381879f0ec2) (w 0x7cc194875b0eaa 0x5a4473813110fe 0x22b41a284cd12b6 0xca2017c6a90f96)) (q (w 0x1c744d6832b0006 0xbc0d58837160e 0x22b401883451096 0x4c40b488e70f96) (w 0xe354886b099a 0x13045138ae30a49 0xbe76f8ff31642 0x1aa4824800311f1))) (q (q (w 0x116421584568007 0x77c8568b8e8063 0x1f441a588e4808b 0x26b450183290a62) (w 0x3367858f0f0e3a 0x3468cd86611f61 0x26b450187f70652 0x152c4ae81310e3a)) (q (w 0x125c07284ee83bf 0x32d44ce41f38786 0x12246f14293861e 0x17a432b4305874e) (w 0x1104656820c875f 0x124c83c85ae841b 0x178c4eb43dd9bf2 0x1216139903687ff))))) (q (q (q (q (w 0x32fa002c005101d 0x1a0c33744c18752 0x13ee327871a89af 0x393a00dc46d0035) (w 0xea456c4533842a 0x15460048df68a9f 0x477a2d3ca152295 0xe941e045f58aa6)) (q (w 0x19860ca89a48783 0x4262340c17920ed 0xe9c8a1474b82f2 0x1d4e32789288e9b) (w 0x2cba3aec0071421 0x8ac3004785a27e 0x4d60e081348457 0x142a183c3071f39))) (q (q (w 0x11c410c450b8a1a 0xa4e06e82928433 0x1832300c3c30f09 0x4c4116460d81c2) (w 0x1e162878ef6845b 0x26023e5c5151ded 0x10ac2cf47d18356 0x57e0af80bc8fbf)) (q (w 0x1f8e37584391cdd 0x124c8638bef1e55 0x24a648789bc9097 0x379a4cec5a70019) (w 0x941e18007213a 0x11524d2ce131c12 0x13924efc9111ace 0x288c2e74a158cce)))) (q (q (q (w 0x6b42d04a278bc2 0x1f0e3e1885e94d3 0x20ca31ac6350ca9 0x1aa443240c7818e) (w 0x165440b486590d6 0x206a562c75b1326 0x2b16562880d14ce 0x2b2635480031135)) (q (w 0x2b4602880551bdd 0x20ca4c7c98f0ce5 0x164c27c90670a96 0x226256ac4cd0b2a) (w 0x1a142e64ad9a202 0x14bc3cd817e8b9b 0xd14256895e8f37 0x2bce31f8bb0895b))) (q (q (w 0x1b4c32a90210ca1 0x220257ccdd10c4e 0x5da584c833018a 0x54e0ab81530096) (w 0x228a0abc24502e1 0x21cc47f88e521fa 0xc0c45042459192 0x7bc0904b0f9056)) (q (w 0x365440a412183b6 0x3f04406880f1046 0x22ec0988892962f 0x4c47744b1d90c6) (w 0x227c25688b09647 0x592c90311c2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1094496220117393614),(1,623991301078203773051583553568),(2,105563720744993),(11,75264118786712700137881800),(13,1121523315909451977),(18,127008760782983),(22,9187577560622870315190),(23,75264524642103368145567896),(24,113813212414094),(28,11806208973589243486237),(31,4612122900030191558685),(32,309519165923789298674753200160),(34,8486439136440018600103),(50,343044507442768503473090355885120332988554),(51,13624508557),(52,2973983),(59,16644980918),(66,62265583384414002768593030),(67,113261375897743),(68,9335146994218279608473),(71,28110329535413350150782982),(76,6368958884011645846577117779017768),(77,8634058098081557733406),(78,544757697290793403921059741836),(80,954879131560116373),(87,15237497052474294886447),(88,8929264586899236511901),(89,76473708761182573486997692),(99,8043465012764586795031),(100,963870386419859479),(101,1751930493697449994),(102,2810190652146569483155411855225516885367054350),(104,517286689366230118061172669833153459150879),(106,911220587444230069240163860512),(107,100615582834826),(116,5111781306086415294320222111416352),(122,1139544310817661106),(123,65289927304997659861041304),(134,792347518684199853932508037176),(144,623994626214580098034163835014),(145,75263307021874419396362413),(146,8966171583096624423118),(148,1751932692720738310),(150,17833574498879822037737478),(153,105563586494497),(154,75264561580636857687212205),(157,75264524637605818181296335),(158,83566574952471),(165,1094495670428459155),(168,797232803100295329),(169,4462669911486872350414054666436754),(170,123709286916303),(171,5111711971772808855189187672096916),(175,7822230223706865705106),(176,102266997989522),(180,37782510941182860168790047),(189,616567590146571189319584022696),(193,1040450275608043655),(195,75264598474125007253766312),(199,138553901629564),(200,9298212941231439978587),(201,1139534415615697111),(206,100065758928919),(207,100066027954204),(211,126456320933946),(219,111234457600773039487164461),(220,18943669410322057190275958781503733807),(221,222104838832168),(227,109412398870107956041179215),(228,9335174031211086225629),(230,9187573052624927580329),(238,1884215),(239,2535585955985303143781221217329166),(240,8855256894083166642233),(241,1085496716772851885),(245,5801323809674264364125649811922976),(246,36271648864101102483046444),(249,8966158069548157690003),(259,240188176272882659873069162527),(262,76473745654659724246352064),(265,38884462676264130927638662805811617806),(268,72846451650959024357851345),(272,6125797787819870336855373083172906),(277,60486364449180741304786930597185806368),(278,427444833521999235499864098696168592367630),(279,386576056749472643801173466243810168381466),(282,18943669410329915171187442776304508942),(285,8855419053355559501905),(290,2810212435535938036314063761064562042285187104),(292,11621863147636018077725),(293,86446239720617418101612566),(295,1059696320886729280101571313679),(301,75264561580639609352175791),(302,71335294263840300300902575),(312,240188176272918688670088126495),(325,131954281685166),(326,1013430876934234263),(329,75263159447916880306798727),(331,8523382168583667310797),(333,4564076983260720467581598351704078),(340,1531991),(344,1116998272919207993),(345,114859759342597481028821024),(346,9187573055923462873261),(347,128150416794022560659816468),(351,136904768463029),(355,9187577554025263595719),(379,9150449853946866901047),(386,1139531116678127770),(387,76473745650164369345388712),(388,131956831862896),(389,6752269527285920596103),(393,1121529913448865973),(396,34155069282441135797829663),(400,1116998273120706712),(402,309519165923766780676683456544),(409,851278747542053002),(410,6973675491067398676618),(412,36271648864106050285371436),(419,1441249191900184632),(420,100953275899579284265820174),(426,76171514204273961841918163),(428,86441110935733452277014553),(432,827016490425324027076103684110),(434,76473487328188397346496713),(436,1139544860908757149),(440,100057638707223),(441,126457663111246),(453,1837521980254421017),(454,75264192533143952200892568),(455,126458871070816),(460,1032515439619671655611281924127),(461,264946674421302480245042307086),(462,76473745654669071705972919),(463,309512515282083774287235506190),(465,216059672625224),(471,1121528812326486185),(472,896344759624742151614636867626),(473,126456052301854),(474,15200680102428179562528),(475,1040455773166362759),(480,118210990121095),(487,1035947225669755014),(488,10588994084000791658528),(494,73450877604221746274427030),(502,2292152473388800892537029227970585),(503,55616786528941771532173446),(507,11806740428032691372064),(509,12765628834200420605963),(510,7343049349592778218679346689310730),(511,9335174025712856965339),(523,827030387648830269847115128846),(525,1053957225595887754),(528,1364634672860545038),(531,309514329630138465305336471574),(532,1950137255880548374),(541,4206258514807447158802),(542,9298244509318241714317),(546,12322906976431257542726),(549,12322780866295170981919),(560,972895730905047175),(574,131956429430990),(575,123159598211278),(578,72544183090809514660061227),(579,65289927079803932852248712),(582,8302003220902327795859),(590,1089992620221554834),(593,1008911880251736097),(594,9187564034978970435768),(595,12322785372643577421855),(596,123158188458017),(598,601676641603635984366515249166),(599,75263602214811197378969750),(602,712762),(608,1085496718383653069),(613,9187568539678377894089),(615,12986944727088460570656),(616,12322825909438941618190),(619,1139547611231699154),(627,7969961829224621981831),(629,8855486620552029077654),(633,1837521980254511180),(635,945838393240854617),(637,1139547611097399374),(638,10551803340134145040398),(645,9335110970919221928151),(652,132506251927705),(655,8302025740000177684633),(657,1121523314298642585),(660,1044962120432033961),(662,15089576277628300640262),(665,1085496717980688557),(668,1058466873409667279),(670,8117553796212875042955),(679,9335147007963584798933),(680,8486488680436113793171),(693,1139544861982810317),(705,9298240005718076661856),(706,932353984919879819),(709,14508844018487257410486286),(710,963857191877664907),(711,6125540257300004097690147737665578),(715,130868618266211813188427790),(716,8855491120847081283680),(717,8523382168583599734931),(723,1053963273782313099),(733,124836680667673518697349151),(734,1585390220311396384),(742,75264598429080764441837767),(746,9335174030110903435477),(747,1508759207657734176),(749,1099011915513651410),(757,5132066197314019215469570044534936),(759,9150670557827942711496),(762,37782879876059936313393181),(766,1121528813870252205),(768,4929219814729685833611690047226006),(771,9335115480016877224109),(772,8670987641972487217325),(774,9187559539076192723097),(780,96722920790020773563031584),(781,4239479217460481894408915371786376),(782,13577366650333038387277),(783,129206643695786),(784,1950076232918024206),(791,9334975834338937225364),(794,1085481873164337325),(795,1139541011611418792),(796,1135041812513841332),(797,9335174029561348718773),(798,9298244509318241714380),(801,1117024664621220021),(802,7464550728467797665528642026471471),(807,139104932995265),(812,29319698112943135964528654),(814,4612203982417885093917),(816,2398324453952106733582),(828,34155733468823776454246414),(830,8855491084563197567006),(831,1040455772629491847),(832,708163969013839053447290413078),(841,72544293924475519219761333),(842,9150688575523980214422),(843,8855486620551492485288),(846,42041784819369028507202486142413168672),(855,14352107383980324208694),(858,73450582442805770187129014),(860,96718677764131256539545629),(862,1058466323519627465),(863,1020099166546597742856454406176),(866,626472924402976964624937893966),(873,8707921672962785812686),(874,8634058125027579117706),(875,9187564043226247192749),(880,1035948325248590006),(881,9335137998013873062076),(882,9335137998015013953709),(887,1139544860908789941),(889,213856219643910),(890,8486466158039661658246),(891,1292583126337929242),(892,213308745809960),(893,1823983689688825871),(894,224851335921670),(895,224853617901608),(896,279807093454649707523289243680),(897,3514655),(898,3547451),(899,1884319),(900,9187577559523358728417),(901,25993897478173524536410118),(902,1139531116342124698),(904,3514649),(905,9187573055923462529205),(906,3416349),(907,279803768429039432424491483185),(908,3547421),(909,9335174030109896605774),(913,1121530462063755417),(914,3547423),(915,747786512751789650465547075598),(916,218256548134952),(917,1121523865665069209),(918,5132029055486026288220689879654604),(919,14462787848422581518390),(920,1139547611231617208),(921,3186983),(922,1585388571379499040),(923,13355929156955920621615),(924,3350823),(925,3186987),(926,3219755),(927,9187564043775399035049),(928,616564870211051010642616639692),(930,3481903),(932,34155991687194967395319822),(933,708167596529302768272017711126),(934,75264598469620858474914005),(935,9298167939323516395550),(936,15053083658781287170102),(937,9335174030111171772494),(938,3383611),(939,37781330205429361757511722),(942,7674777888649368551563),(943,1090000867430719627),(948,3547457),(949,3187043),(950,75264635318065312367788238),(951,3219811),(952,218258695880776),(953,222656742391880),(954,224306009833544),(955,75264635367604908268863694),(956,24181431311140196295327758),(957,3219787),(958,26296350451642499535708185),(959,2398346975798534291481),(960,1121528812326690992),(962,8966131050149953347719),(963,12322934001327489499150),(965,3481935),(966,3514703),(968,34457559077345613054541842),(969,42041298039091981039655947453574930446),(970,1139543211641249949),(971,3449175),(972,2842945),(973,27808651527870649867649038),(974,9335174030110903435433),(975,3514715),(977,4381461043096104420541146531512456),(982,279807093454708262015361998880),(983,11585118278274758623261),(985,27506087995559712257204238),(986,9298212975316300472413),(988,34155991687204313848209440),(989,2957607),(991,8560329705974331482318),(992,981886983817388059),(993,3772919407976569945140582282412046),(994,995409880751382663),(997,9187573043827760636039),(1000,1013430323218956441),(1002,12987070831177367224352),(1003,15200626059232449781792),(1004,66496823744058005826723980),(1007,1013430876934611147),(1008,36272091640008665385730100),(1009,9335174031760976093372),(1010,128657223237738),(1011,34156139261156903793066016),(1012,130868618297737561342558240),(1013,9335146996416430424203),(1014,3449209),(1015,1135043461982617789),(1016,8486488679886492393677),(1017,76473708761179823500034248),(1019,3416445),(1020,133605831188693),(1021,19647073926784454924361742),(1022,9335174031208602861721),(1024,3383659),(1048,76473745650158324044914872),(1056,8855419042361449373723),(1061,8966158071747717619862),(1068,12987016787981637378080),(1069,86871888822305),(1074,126458199785502),(1080,995409880751382726),(1082,11142887365091109683214),(1083,9150639005139001606187),(1087,15436791990),(1090,15436529779),(1093,1008911880251703329),(1098,7896044216647773003834),(1107,1121530461661241528),(1113,136355683762240),(1116,136353804828750),(1122,133056343687246),(1125,136354073329754),(1127,16242229462),(1128,66499000698567076326113426),(1130,16644980950),(1131,8634098644228005576842),(1132,138553901891708),(1146,16644980966),(1147,131956831314032),(1154,11142342363015744405542),(1156,131954280636463),(1157,12322934001327489499206),(1158,827018908498896205596313862214),(1159,14832836817),(1160,113813011112078),(1161,968358042658816138),(1162,3383583),(1163,2629919),(1164,1950145502217682958),(1165,131955691233486),(1166,871584749913088801011032358944),(1167,10551947470165694996502),(1168,783720354011013254),(1169,1292568830941724704),(1170,8264979067335235330075),(1171,1094503917638443206),(1172,8523391176882903441610),(1173,119311441690777),(1174,3383599),(1175,12986944725439260139551),(1176,8486484160886587252763),(1177,83022926962826),(1178,2892063),(1179,279803768724178316658479456278),(1180,2629935),(1181,1058466873409683663),(1182,1117024664621293736),(1183,74962330121229603585056975),(1184,972895730972352647),(1185,7674777891399758135430),(1186,7600923336362504347663),(1187,977397681265098894),(1188,36574175444396339576037408),(1189,954876934080757899),(1190,1080987070435565772),(1191,623994323982922476310088769550),(1192,11806425149669892284448),(1193,2482463),(1194,8855301932278463569979),(1195,1982567),(1196,968386083359498375),(1197,16644882646),(1198,10551947470165694996494),(1199,86441775180659589822799886),(1200,16644489303),(1201,16644751542),(1202,16644882614),(1203,11142315338119512449038),(1204,123155906043937),(1205,1094477525801844870),(1206,11806479192865622130736),(1207,1135043461982617785),(1208,118211527385238),(1209,14508844018487257410519054),(1210,10551974489564368805902),(1211,15089945594790528114737),(1212,139104596893867),(1213,2629947),(1214,1139543212648366288),(1215,1040449725315334286),(1216,1013430323420307610),(1217,1044962122311065775),(1218,1121523864993988761),(1219,1139547611231568050),(1220,19647258394216945615552526),(1221,106115288629401),(1222,1013424278857834649),(1223,9003105598140916899991),(1224,1292586425543950368),(1225,3514721),(1226,11843246592869267939359),(1227,1445708812874547232),(1228,1058470171138973835),(1229,1058470171944542347),(1230,8634067138824708964486),(1231,3121473),(1232,120407060603014),(1233,1058466322848489614),(1234,69823804979456633566838958),(1235,3383643),(1236,2892123),(1237,1139534414742790297),(1238,3416379),(1239,2580767),(1240,707150362641645626),(1241,309519165923766794971609792538),(1242,9335174025161289031864),(1243,3099395317540793450536),(1244,1013431426891784399),(1245,1139534415280070816),(1246,1040449725382910154),(1247,986406530055225478),(1248,139103322218696),(1249,1139531116141191322),(1250,1094495120471548102),(1251,34154552733070276633559054),(1252,986406526565703831),(1253,120407194820742),(1254,1121528812863414441),(1255,136353267761230),(1256,117660630564928),(1257,3547439),(1258,138552827887740),(1259,139103053766856),(1260,1094503917571096746),(1261,128105185640615),(1262,132505983983792),(1263,1067469673812541582),(1264,136354475982944),(1265,213310893555784),(1266,869298644347756697),(1267,136353804664890),(1268,616567892340979451651708567686),(1269,131956429406289),(1270,1589797059895279630),(1271,29319845722916825407553568),(1272,986407080079843475),(1273,136352328237120),(1274,136354475720800),(1275,98416693690502),(1276,1139547611231699122),(1277,1094504467595583658),(1278,19647258394225192422604814),(1279,3383631),(1280,309520072249192106574746091552),(1281,3416411),(1282,9298280537558256320614),(1283,8634085138375918829601),(1284,1139547611231748312),(1285,23879015370789649801011222),(1286,123158187483167),(1287,1085494517078286505),(1288,7674777888649368551558),(1289,1013423729370775712),(1290,9039999095636198351046),(1291,1044962120432017583),(1292,9187573055923462799541),(1293,111225787599529898595065903),(1294,19647110820264355939139598),(1295,66196252509633430609363084),(1296,14508844000472858901004302),(1297,132505111175335),(1298,136354878177310),(1299,1085494517749563561),(1300,8855446081008020537486),(1301,3481969),(1302,133605831123122),(1303,1135030266030686301),(1304,129206173802669),(1305,1135039063399211180),(1306,131956429463761),(1307,1040445877024571527),(1308,94905289007684416478355482),(1309,19647110820272602746191886),(1310,34156139369243293977493518),(1311,70730204160228680669446282),(1312,136355147202666),(1313,109416679050661412314103857),(1314,76473745650164372164190415),(1315,8080646800016091431062),(1316,864792845160399020),(1317,37783211921949166198521888),(1318,75263639076759851607670918),(1319,986406530055766216),(1320,118208171532426),(1321,98967926169768),(1322,8855446079355061403737),(1323,136355885326525),(1324,1103514964244193426),(1325,32340684347767820887670790),(1326,11142315338119445266446),(1327,113811198722191),(1328,19647258394225192691040270),(1329,792357796324581029851909455904),(1330,936862532081139847),(1331,11585037196439035723823),(1332,1013430876934512797),(1333,86444948020647964447080479),(1334,1445688469694529562),(1335,132505379938511),(1336,66499000725604620498452614),(1337,129207784136843),(1338,1058466322848465038),(1339,129207784038539),(1340,1139543212648317098),(1341,1139544862318485724),(1342,9187568539678109270162),(1343,1139531116342493384),(1344,8523368657783106977930),(1345,7933045819780329840787),(1346,3481963),(1347,139104060407989),(1348,343044507239979073989135101605219794280480),(1349,73148535450834849361936523),(1350,3416427),(1351,851282596369686674),(1352,1085481323139809415),(1353,5111746643766496111482519551737903),(1354,1085491220020134095),(1355,1058466323049865370),(1356,131945757810735),(1357,131953072807985),(1358,14020088508102268911676),(1359,9298276039463032750258),(1360,10551893420373096783894),(1361,8080642289268698595479),(1362,73450730012249808406995078),(1363,1013428127551529110),(1364,1094495120404332698),(1365,13577366650333239574576),(1366,1040449725315760270),(1367,968390482010407111),(1368,1013431426891849943),(1369,7084252354570109820987),(1370,995413729243398294),(1371,995413729243439254),(1372,1085485721589465289),(1373,139102785249468),(1374,123709622509772),(1375,968389382498336903),(1376,116562259968199),(1377,136904298930380),(1378,4746638500610388328925000007802912),(1379,7084387452663326171179),(1380,623991301078203788449511301152),(1381,8154429270512010625174),(1382,9298280542513307254996),(1383,123709890977992),(1384,986403230782185611),(1385,136903694032953),(1386,871585958027008451779867836448),(1387,9187577558973267247304),(1388,8265006138415116664865),(1389,76473745650166570851860680),(1390,71635164107590728847581198),(1391,1085491219147604166),(1392,58337054090517623562469515),(1393,132506252378321),(1394,123709555318944),(1395,123709823721632),(1396,139104060383445),(1397,119310837670039),(1398,29319698112943136233275424),(1399,1094495120471548054),(1400,1139539913039519898),(1401,623994324019996184319509495980),(1402,1094498968963555482),(1403,1058466322915647686),(1404,72846451619429427644571828),(1405,136905573990569),(1406,118211594494102),(1407,118209782145162),(1408,1292586425544015904),(1409,3579078226246335963158),(1410,120410617782426),(1411,10551929440923711389721),(1412,8043600154838469697559),(1413,127007620407462),(1414,1292566082363932698),(1415,9150422813657874776121),(1416,1121520016703504534),(1417,8634067138824709456076),(1418,130304812941480),(1419,5111761497233136021715706806927392),(1420,8855450584058294812829),(1421,9298244509318241820880),(1422,8043708259925788049435),(1423,13356005721448725102666),(1424,1121528813870252208),(1425,104576031409769848825667615),(1426,41875611087035649750921926236814172174),(1427,1292586425275514912),(1429,9187582057624823603383),(1430,64987548258139110620332170),(1431,1040449725517127830),(1432,12765709902292852490266),(1433,7674777888649368625310),(1434,114363102093451),(1436,29319845736440270149648410),(1437,109963579039878),(1438,1139539913509396685),(1439,1139539913509298381),(1441,30408402863224766256237706587844902943),(1442,29319698112917294823981078),(1444,623993417178057513059625566343),(1445,1085494518957400233),(1446,12987052816778052313120),(1448,8670987639222433071242),(1451,76171292834334579537576138),(1452,837765199746654355),(1453,56221766037669437796352171),(1454,29319845736439718850330655),(1455,1058459725509836934),(1456,118761685926023),(1457,114363102478471),(1458,23879015370781403396653070),(1459,8486475169637500305608),(1461,111225344855148633803726895),(1462,75264635363109005894017224),(1463,1121520017039089872),(1465,123155503390753),(1466,136901614297260),(1467,1121523315976634537),(1468,9187577560622870356153),(1469,1121523315976364201),(1470,1121529913046130869),(1471,65894353303314524758671559),(1474,73450914556265487358607560),(1475,8560329705974331457736),(1476,6125540256393235927987932551790632),(1478,1121530463808970968),(1480,1139547611231781084),(1481,94904624852840169098043423),(1482,8671005660219488985293),(1483,1058469622188753101),(1485,1121529911972389045),(1486,616561847416868611005405929655),(1488,827043686533867342118183862342),(1489,614085967264501865862003212471),(1490,9298276039463033012434),(1493,986403780672577675),(1494,1139544312226996437),(1496,8707921672962785788108),(1497,1842040971433844776),(1498,1139544312227045589),(1499,1085473625149415592),(1500,8670983144970466771151),(1501,1139544861915750605),(1502,98416425255046),(1503,1040450275608510671),(1504,7969961829223145488518),(1505,1121528814205984976),(1506,96718234826095207838384153),(1508,70730683825120790760251596),(1509,8634058125577939419334),(1510,4612172457219889520669),(1511,9187573055923462799573),(1513,309519165813032273038830600224),(1514,104576695564619044209549341),(1516,5050916748228279694518374927654944),(1518,9003105606939157643476),(1521,282267558142478786324829929490),(1524,76171514199766513923891408),(1525,626470506182420868841535439022),(1526,70428452410749530246930570),(1528,9187573047126564462797),(1529,1040449725516931207),(1530,9187573055923462873301),(1531,1878069771875614780),(1536,66497856824778177679360139),(1538,4612208486017445355549),(1541,1292568831210225696),(1542,1139544860908806301),(1543,9298240006267967611082),(1544,76171182131347190535807180),(1546,198467486580808),(1547,76473450479738995181469900),(1548,106115557032093),(1549,1085491220020125856),(1550,13577366650333239771216),(1551,103916265373864),(1552,120960977551387),(1553,1022604971449958754996294475818),(1554,75264524642109967228846280),(1555,118761685434451),(1556,34155991687204313848217632),(1557,12765709898993713274909),(1558,1139543212648267957),(1559,118211594018951),(1560,1062978719844114637),(1564,136355146809450),(1565,972895731106177177),(1566,139103053611165),(1570,8929206035155875692742),(1571,1085494518957547718),(1572,1085494518957662409),(1573,1121523315976626377),(1574,8966203116541158547657),(1575,132506990485703),(1576,9335137990317962666160),(1577,968386083359547545),(1578,76171477315286115515269330),(1579,1094504467595583690),(1580,1139544311555875029),(1581,1044962120432017577),(1583,1139544311555596466),(1584,116008611299462),(1585,1085496717980950733),(1592,37783396411922745173442592),(1593,8892371093253520957623),(1595,134702188298408),(1596,127008761258150),(1597,73450951463264434129682638),(1598,1040450275608019079),(1599,9335137998014275797193),(1600,29319845686869884500394006),(1601,9335137988668561154249),(1602,118207768879242),(1603,8929215044004330766538),(1604,1139534415481405600),(1606,1089990971021205705),(1607,8929264583050610270409),(1608,9298244509318174605513),(1611,116008611340426),(1612,121510733349021),(1613,1040450275608092807),(1614,181974812164168),(1615,6774587278111916776881606179225670),(1616,8560329705972183711912),(1617,1139544862318362829),(1618,1121523315238314134),(1619,9187523510829668040878),(1620,1058466323184050376),(1621,1085496717980852429),(1622,136903762043084),(1623,1121523315976560841),(1624,1040450275608289415),(1625,8560329705974532849870),(1626,136903761952921),(1627,240186967199489069562191888409),(1628,9298280542513307295960),(1629,76171514204273961841959128),(1630,9298280542513911234761),(1632,1139539913106604205),(1633,1121523865061171353),(1634,11806479192865622130720),(1635,1094495670428213395),(1636,11806479192865622065184),(1637,9187564043226314375342),(1638,1139547610493149365),(1640,616564265785070719723181252782),(1641,1135044011537080521),(1643,1121529912375042229),(1644,616566986089566322167060824244),(1648,864788446912536744),(1649,623997044361407791259610415304),(1650,139100905865373),(1651,309514329630174497402702397472),(1652,9335174031209408135340),(1653,9298244509318174679241),(1654,12416606363),(1655,130306826453197),(1656,9335174031209609765079),(1658,121510263660744),(1659,1121530462130856089),(1663,76473745663681218024734920),(1664,9187573052624927908041),(1665,75264598474127207284015278),(1666,76171514199765411257778348),(1667,1044962122311327951),(1668,1058466323519676623),(1669,8929215044004330725581),(1670,1058462474557808840),(1671,9335174029561080512725),(1673,57491484122092335728539755907505143818),(1675,1139544861915488429),(1677,986399382491603098),(1678,8929237561452778873033),(1679,114363102224523),(1680,1058470171206344843),(1681,1040445877025063113),(1683,1842034374364004401),(1684,10551929453568162258958),(1685,34456489031063754745643026),(1686,819750800968704143),(1687,121510599155912),(1688,1099011914909573335),(1689,1094493471136735379),(1690,1121529913046376658),(1691,133055739748507),(1692,9298244509318241714379),(1693,9187564043225576104141),(1694,1058460275534569670),(1696,76171514199766512648708300),(1698,1121529913046425813),(1699,1139543212648243404),(1701,5132063720829772909830683879964879),(1703,121510196502728),(1704,9335174016365196017848),(1706,34155991763778153507848224),(1707,1040455772629557383),(1708,1044962121035997319),(1709,1089990971155439762),(1710,8523368657784717525126),(1711,9150666051479267909830),(1712,134702590951592),(1713,1121523315305160857),(1714,819752450638798982),(1716,1121530463137489065),(1717,34155991763780352463994912),(1718,9298276039463032791218),(1720,972895731106570441),(1721,8966104026902922125513),(1722,1139547609419407541),(1723,1139544860976062652),(1726,134705007132872),(1727,9335174031760506552529),(1729,8892375600151817486536),(1731,1121520016837714127),(1732,1121523315305357481),(1734,74962367014719950362837190),(1735,116009685147786),(1738,309514329630138468605683433504),(1740,968387732626915470),(1741,968387729405624455),(1742,309517654212968340240143351840),(1744,11806479192865420779552),(1745,11806479223652350337056),(1746,1747432393037717551),(1747,37781330205425513064038426),(1748,7969961830324536705174),(1749,1824007878944710662),(1750,123709890822301),(1751,1013428677374443677),(1753,11806208973589042167833),(1754,1819489987075645487),(1755,8966158069548157419667),(1756,133605831155925),(1757,1094503917571219669),(1758,932356186829086859),(1759,981904030141407378),(1760,139102986346675),(1761,1040430481714544807),(1762,120960977551507),(1763,9187564045425740357849),(1764,1044962122311000233),(1765,1589821252104241226),(1768,129207784546474),(1769,73450914551754191149842636),(1773,1040448076048335047),(1774,76473081472792229632860314),(1778,8080651300866537078923),(1779,972895730300936330),(1780,1008921229322182856),(1781,8523382168583801094294),(1782,19647258443765338347929626),(1783,986403230916870298),(1784,1094498968695120058),(1785,8966135548799832473746),(1786,130304208887976),(1788,1094498968963571890),(1789,73450582456316567458594962),(1790,8523413684433464967302),(1792,968391031765778567),(1794,1040450824424702118),(1795,986406529988247702),(1796,1040455773166624934),(1797,1302592),(1798,986403230916862106),(1799,986402131404865678),(1800,1040449725651321031),(1801,69823804979453883109982342),(1802,76473561110659443088392348),(1803,75264561540079722029277330),(1805,19647258394225192691089440),(1806,1044962121573064870),(1807,128107534688406),(1808,1053944579064422543),(1809,1040450275608436886),(1810,119311173255368),(1811,76472638732920062094139546),(1812,1135009371148263485),(1813,8929210537655454359691),(1814,963870386017198219),(1815,8707921672960638042284),(1816,1121528813870399654),(1817,1013428677307007133),(1818,1040445877024710791),(1820,71333560143779537458888844),(1821,1753143),(1822,1753270),(1823,113260301246479),(1824,109412682375302),(1825,1491031),(1827,7600896314770914394139),(1828,8855274911783164182555),(1829,12987070831177165439005),(1831,1085496717980573866),(1832,119861130215514),(1833,1094503917571063974),(1834,1094503917638443174),(1835,995415378779332754),(1836,65289410570967669760229511),(1837,1139539913509134509),(1838,1139539913509036205),(1840,1085495068646342832),(1842,1139543212648366256),(1843,111234162421339913628229664),(1844,1121530463204679852),(1847,1139547611231781052),(1850,1085466478122492072),(1851,1139540462124204220),(1852,76473745663680668939780263),(1853,1058466873409249419),(1856,12987016787981905813536),(1857,1094498969366208720),(1858,134705611301043),(1859,9298244509318174744777),(1860,1121528814205984944),(1862,1085491220020134100),(1864,1139547610761887925),(1866,12765628834750780792858),(1869,9187460452737296728210),(1870,131957033476281),(1871,1094503917571219657),(1872,41875732783973988844894913459260096719),(1873,5030631863957386563715866889134251),(1874,65894353330339971014918343),(1875,1058466322579603590),(1876,8892398125847945208020),(1877,571983915489858026226276548746),(1878,1121524415823773900),(1879,972895730301067431),(1880,1058466322915647630),(1883,9298212923638247186507),(1886,114910240514182),(1888,8892344068353730928655),(1889,8634058125027780444298),(1890,623997044324487282064853745838),(1891,837756402579759239),(1893,1139539913106628796),(1894,8855364996965891448886),(1895,8302025744398761451680),(1896,1013428127618662560),(1898,7600878300365559554063),(1899,1008925627905581208),(1900,1581110),(1901,123158188507169),(1902,126456320155706),(1903,1121530463808970936),(1904,5111761502069282085085689812615227),(1905,9150666051479267508390),(1906,119857237205085),(1907,8671005660219421343883),(1909,13355924648408021327914),(1910,614085967264501865862003089479),(1911,6715326496793754263686),(1914,1013431426757615773),(1915,1094495120471548039),(1916,15089576277628300705802),(1917,1058466323049701515),(1919,1044962121572728967),(1920,136903225057464),(1921,9298280542513306992820),(1922,1094495120404078731),(1925,981870484633411611),(1927,86446239585456102966550542),(1928,75264524642109965081100456),(1929,1139547611231748280),(1930,128646820257835),(1932,711654509138894875),(1934,7896044219949998620695),(1935,123155906756641),(1936,225322920576877649162462814222),(1941,1094495120403939478),(1942,1094502817254269129),(1943,1094495120404390089),(1944,1094502817254269082),(1945,1139544311555645621),(1946,11806425149670160719904),(1947,11806208974138932191257),(1948,1621361843598065703),(1950,8265069139324829949967),(1951,23878388113937700028153887),(1952,1013431426757140633),(1955,1824026575072108616),(1956,11806461196059701379097),(1958,1837537373954220104),(1959,37783138180027561815023688),(1960,70126220951324129169359015),(1961,1040450275608486038),(1962,1058466322915647623),(1963,1121530462734844057),(1964,1139539912234213546),(1965,1085496716705767594),(1966,1085496717511073962),(1968,8966135553199758000274),(1969,7708172341677700124820318760296474),(1972,1121529912375124149),(1973,1121520016233332893),(1974,128104380047494),(1975,1013430876934668495),(1978,1139547611231649980),(1979,86742825904327642453377050),(1980,1121528814205984849),(1982,1139543212782420168),(1984,9335174031210683621558),(1985,1085497268072161446),(1986,950361788171845811),(1987,1139544311153205436),(1988,1139543212648169648),(1989,9335147004664445804751),(1997,9335174031207529119901),(1999,1139544311555612853),(2000,9335147005214604058805),(2003,86441553765684210439553055),(2005,14206428078128464511811598),(2007,138553095626845),(2009,1094503917571121322),(2012,9187573052623585460403),(2013,1121528813870096557),(2014,1982551),(2015,131947905556559),(2017,102816485367922),(2019,75264635291046463315312792),(2020,83567246254135),(2021,100065759207481),(2022,86441406191725022686732313),(2023,1139547609419391129),(2024,76473745663672971553325268),(2025,9335110971468507898056),(2026,225324734113190033643867955206),(2029,104576695564622343550132250),(2036,1884247),(2037,8043708243427744768027),(2039,2031830),(2040,136351656935452),(2041,1121528813870317752),(2043,981886983952621703),(2044,5111761465191399221044627149946906),(2045,102260688543771),(2047,9335174031210683146397),(2049,8265123235304366096417),(2050,105563586043937),(2051,1121529912375025817),(2052,8855491110951476633678),(2054,1121530463137374361),(2056,9003105606937009922230),(2057,616566986052654815771499258056),(2058,1040430481513177223),(2061,9335174030110903369933),(2065,1491059),(2066,309517351944682983435171766286),(2067,9335174025712856735933),(2068,3579078221848289452046),(2069,136354073067610),(2071,123155906789409),(2073,614090803558139169737283010694),(2074,747786513489713412628992614414),(2075,8855491099955487432747),(2076,138555109589116),(2078,7600896314764337471503),(2079,128658296430698),(2081,2031671),(2082,2031798),(2083,136351925583930),(2084,126458468679770),(2089,136355549462640),(2090,126456052252696),(2092,1116976276310319127),(2093,138553901154391),(2094,9150422813660022513722),(2095,1094503917571096749),(2096,9298275989428407902297),(2098,9298086840441269624910),(2101,9298240005716868702286),(2103,136355549724784),(2105,940910601039015841510602686524),(2109,8523413693781259894935),(2110,9298140900131283918875),(2111,1094495670428688586),(2113,119850727104539),(2114,136354878406714),(2115,10552519497137359413270),(2116,9150593986187239162008),(2118,2031846),(2119,1058470170803527819),(2120,2031731),(2121,1884275),(2123,9298212957725321977899),(2125,6369290704535133481679323430084634),(2126,8523373161384681005198),(2128,9298244509318174482601),(2129,596757829619378413292138127536),(2130,596756922740577786780485795998),(2131,7121271971551621914777),(2132,8043618171433854951451),(2133,1884281),(2136,1040455771018895529),(2137,117658348314654),(2138,128658297241706),(2139,1753191),(2140,1884374),(2141,1085484072322023566),(2145,131956832125040),(2150,1753203),(2158,1499182),(2159,1581102),(2160,557138306461838825513752363142),(2162,73450730016758360065032392),(2163,11584825526706189361181),(2164,777488611213829415970521333810),(2171,981871590654828571),(2174,18943669410329915909079727572120764447),(2177,1058466873409659027),(2178,76171182131347190535807123),(2180,986399382491603083),(2181,100949475383920686996774982),(2183,1499200),(2184,83571004416057),(2186,71032730817082911062605962),(2188,1094498968963309715),(2189,37783396411922745173434400),(2191,9262120979),(2195,11806713413031996907552),(2196,1085484072322023622),(2197,7084401006901038776476),(2198,133605830647955),(2199,97019654687312215718232095),(2204,9187491979034602627275),(2205,8670956116774760267930),(2206,8929206034605582499975),(2208,936862535571259531),(2210,1139534415280079048),(2211,8966131047950527881366),(2212,1094498968694874259),(2214,65289853522512868277403784),(2215,76171514204273410609627340),(2216,990912328505090187),(2217,8560329700476840362167),(2218,8560329700476840386743),(2219,8892371093803612315831),(2220,8966158070098450620623),(2223,1531950),(2224,70730683838633239379574991),(2227,1013430327178821832),(2228,85772108046369),(2229,7637672709877644050571),(2232,73450766923757856256327884),(2234,100059920670745),(2235,75264524642109967430238414),(2237,1013430876934234265),(2239,1013428676837245085),(2240,70730204160229230425260170),(2241,972895731106586825),(2242,1302574),(2243,73450877631245545411035336),(2245,1414215499172503602),(2248,72543851184603352083792032),(2249,534854175943384603354314457224),(2250,1058470171273437386),(2253,12765561280206010277919),(2259,27808651527885493341773846),(2262,126456723587136),(2265,1491065),(2266,126458468417626),(2281,1884353),(2298,1884342)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ca678790a902fd 0x2cde24b829f0ce9 0x1eca592cb2511d5 0x239445188ff07f2) (w 0x205a5a0c8c910e6 0x3adc4724b17962e 0x2d3e5018b22968f 0x2e425a9c3031069)) (q (w 0x128a58acf75162a 0x21e25aac18d02e6 0x2be460b42f785ee 0x18c41ef847896d3) (w 0x25ca5b8c6530cae 0x21425c0ce3f1212 0x91c5c8419f833e 0xb4c6624b839eea))) (q (q (w 0x2e3e1a2877e9717 0x30c0bf8fd50b2d 0xd34392874b00ea 0x152c3ea8c710f62) (w 0x225c449882b20ba 0x2c9c0bf434d8d62 0x2e7e49584869733 0x23225d3cf3d10d1)) (q (w 0x1d44614ba98a96 0x2e3c4554baf90de 0xda63458368971f 0x22ea0a9c15302e1) (w 0xcbc3754ba99752 0x13941ef83ab0d12 0x118c8354bc78b3e 0x150a5e8c64b0c8e)))) (q (q (q (w 0x367224ec541093a 0x37d43074bd7868a 0x10448844bdb8c0a 0x6c6be859e97bf) (w 0x11c426087091b8e 0x243c6c147098bba 0x9cc4044be1897e 0x2f9e802881697cb)) (q (w 0x2fbe45884631149 0x39ba5fccac30da1 0x227a518c62d1462 0x2ddc5ed4bfb88c6) (w 0x9fc1d74bfd8b5a 0x1a1c5be802c875f 0x300e2048cac97ff 0x124c5b0841514e1))) (q (q (w 0x57c08b4a71a0fe 0xa4c06e830f006a 0x2d865ff8bda82bf 0x1a2c6e08e250ce5) (w 0x117c7a64c078386 0x1be222fc5910b2a 0x7a436e82b30462 0x8ba118c3930722)) (q (w 0x450455c422f87aa 0x26021eac3b914de 0x4ec8b34ab9828a 0x7cc2d786749813) (w 0x32ea609c29d092e 0x12ba619c5dd17c2 0xc3c27684e90b8a 0xc3c7ab4c3581c2))))) (q (q (q (q (w 0x30fe2248810986f 0x15c62ba85711d59 0x111a620ce6f103d 0x148c4054c4387f2) (w 0x1aa43568fef1032 0x3c644224c5d9026 0x47e7858897023e 0x229257dc68315f5)) (q (w 0x2302632c8490686 0x27c0b74c678412 0x1922634c2a30152 0x130455e4c6b84e6) (w 0x115c02a8d5c8983 0x211a636c941137a 0xbe4181884306ee 0x210e1dc8d0c85f3))) (q (q (w 0x1bba637c1951005 0x8bc2c846ef8586 0x1e941c983910b26 0x1c7448a87150ec2) (w 0xaac5f1422f8686 0xe441c982290122 0x1c643b4815d02b6 0x56e55480008123)) (q (w 0x20920aec0091549 0x196c65e422985f2 0x17d410490de8557 0x202a17cc375101a) (w 0x208435087158706 0x2f9c61b88028e33 0x56416680910336 0xd1c7444091901e)))) (q (q (q (w 0x24440591f5059e 0x1b6c33b865f0e32 0x1da438287f50f5e 0x20243d089a7103a) (w 0x82474a89b30c22 0xfe42fa8127179a 0xbe440783510aa6 0x2c1465687768123)) (q (w 0x2e2430b85f882b3 0x1d840f2892d1002 0xb342da83f71c36 0x65429088028337) (w 0xe1466b880712d2 0x6e40cd8377101e 0xa9416685b50cb6 0x1c4c54d85a9103a))) (q (q (w 0x20241048377101e 0x66e2d6881b0706 0xcf41a2863b1045 0x1c4c5be85ad0336) (w 0x20220cdc377101e 0x285c3d285a9015e 0xf8440d859117ba 0x28247ff84f1195a)) (q (w 0x178c40b81c316e6 0x30f42bc830d061e 0x151421c857b0ade 0x39bc7ba8f9b0c22) (w 0xd0c41188050d06 0xcf41bb880f068a 0x2bc1be880c815f 0x2dd42f28f12815f)))))) (q (q (q (q (q (w 0x3fbc0cd8b830386 0x2c52152c37d101a 0x181a17ccf9f16f6 0x275c6df43478c5a) (w 0xa7416d8c79095e 0x135c17c82e705d2 0x200a17ccfef13f2 0x15bc62e88050efa)) (q (w 0x20540cd80af13ae 0x206c10482351fde 0x16d417c85ad054a 0xdf4406865b059a) (w 0xe0c4048385100e 0x251c71f419b9026 0xd1453042a580d6 0x66c40d88230412))) (q (q (w 0x14fc2a084930812 0xdf44068377101e 0x206a0cdc3831012 0x203410182091f66) (w 0xbe61c1880906fa 0x25cc40a811b0335 0xdf440682f91e42 0xe0c4048385100e)) (q (w 0x3a2421a8b208337 0xeac537878085f3 0x19cc67686cc86a3 0x37bc342848f1a12) (w 0x17d6207846f14de 0x307a2fcc6b71e71 0x181e7ba873115f6 0xe230bc5ad2259)))) (q (q (q (w 0x31e201cc34314da 0x16b41df8e9f1bce 0x28b46dc8bc08efb 0x15ec7c347818916) (w 0x1e866318af88af7 0x42845db47f59d8a 0xe544b68ad8904b 0x1d5e104875692db)) (q (w 0xeaa4d9d0110d99 0x23a536cd090d7a 0x124c617408f87b2 0x181e5c1860687b3) (w 0x2a963128c31182d 0x38c474481ef1e21 0x2be6238890895b3 0x1ff43988ac31f8d))) (q (q (w 0x2b743074b898d06 0x8047b6460f8c0a 0x65428c880295bb 0x104c6de4195901e) (w 0x2f366ae83c31783 0x2f8e6dd8e9f0755 0x305e45889091555 0x32d260fc4b70221)) (q (w 0xaf415d8dc11aee 0x1a0c3f14c319f9e 0x317648787c48fc7 0x1b9c21a842f16c5) (w 0x1ff4398868318ba 0x1ff60048c310546 0xa9476d8a9b0335 0x2f742d785c11dbe))))) (q (q (q (q (w 0x202488783770d96 0xea41878383070a 0x204a0cdc4050806 0x2b2440940038006) (w 0x19a46ab8969054b 0x443c5b184030336 0xbbc1be87fd070a 0x38e20cdc0dd061e)) (q (w 0xa9419e8d590bca 0xddc76d8809158a 0xdf400383830446 0x369c5e990368447) (w 0x1b2c76e85d320b6 0x46c336866b1aae 0x204c1118def0a76 0xdf43fe828f1012))) (q (q (w 0x116c06e82ef052a 0xa2c18783851db6 0xe0c8878a9b06ee 0x1b2c0de86968447) (w 0x182c62b8e85043e 0x10dc21a822316a2 0x13c40cd842b14de 0xbbc1c1837d000e)) (q (w 0xea41d2830f01ba 0x88e2028b508337 0xa92335cb550549 0x2b22562c4031db6) (w 0x355c562853b1db6 0x66c36684af0cd2 0x1ff41c2881306ee 0xdf418780dd05de)))) (q (q (q (w 0x2d8c218866a8337 0x16cc6ab85ed08d6 0xdf47fb83a506ee 0x101430f8b628bdb) (w 0xaec10f86cb0bda 0x342c0df81c1057a 0xe14004819b0546 0x37417787fd000e)) (q (w 0x66e1be830f0706 0x45c29f818d1591 0x355c1d583f102be 0xaf415186690d0a) (w 0x32d436886cd095e 0xe1440980090336 0xc3c06e82ef0ffa 0x10cc3e2415f86fa))) (q (q (w 0xa4c0b381168337 0x3741d5858907e2 0x1b342628cb5061e 0x57c0cd8cb50da2) (w 0x3741be82ef0ffa 0x13241d5415f861e 0x32d408a8f010d9a 0xc3c06e80450062)) (q (w 0x73c0ec80230706 0x760af801d0056 0x239c44d804111f1 0x430c85a86a9008b) (w 0x4a458340dd9026 0x36cc0968b06822b 0x4b641d889f10de 0x36920afc5dd1ab1))))))) (q (q (q (q (q (q (w 0xcfc439883f022a 0x3dd47de4115998a 0x204c1bb86c513ba 0x45476e41678882) (w 0xcf4096815f02ce 0xe44135826f04da 0x443c0078951072a 0xe0c404837d1026)) (q (w 0x57c76e4115803a 0x3c1368273025a 0x4b622d8a36801f 0x57c2e9889f1aaa) (w 0x3c354889b1ab2 0x217c17f818100d6 0x20ac44c88951e3a 0x20241be8813221e))) (q (q (w 0x3e08a801d0706 0x19ca08ac15f1039 0xc41d5848f0d0a 0x178c1e3802105d2) (w 0x32dc41d41679ab2 0x28a20e7c86f11d6 0x19cc16d86cd1586 0xc41d5848f0d0a)) (q (w 0x57c1e38d590bc6 0xa8e02088228527 0x3fe21f8c80d1036 0x205c1f8889f206e) (w 0x12fc445853f0236 0x20c43668ac30a36 0x123c342867305b6 0xddc484837d0756)))) (q (q (q (w 0x30a452a81ce8993 0x7444582ef05e2 0x116c234811b0cda 0x100c5b185410a76) (w 0x443c40984c90336 0x59c14983d91212 0x355c1bb83831012 0x394c2e9815f0bc6)) (q (w 0x35641c283c703b2 0x59c7de881282cf 0x87c0e08c688527 0x6d430f843705de) (w 0x14341d58e9d0a2a 0x24ec149848918fa 0x1fc0108ec71932 0x44ec1be8af700fa))) (q (q (w 0x1c0b385b314ea 0x355c1e381d906ee 0x59e6ac815f0bc6 0x2bfc63e86012279) (w 0x2f2a149c1d9000e 0x7429283a90902 0xa4c6ac85e3078e 0x206a264c15f02ce)) (q (w 0x1d8484b8801163e 0xcf41c98a61022a 0x2ec54d8b8302ea 0xbbc40482950386) (w 0x355c2d485e50706 0x59c1be8ff7221e 0x6c40c6819b0a2e 0x3a741c283771426))))) (q (q (q (q (w 0x1b0c61b800902be 0x10c41fa8a3700d6 0x13245618d8716c6 0x35641e381d91ca6) (w 0x13246c38a370042 0x13261e381d91ca6 0x3c6648ad511dd 0x1f6c3b487251326)) (q (w 0x174c139864b0fba 0x2024409910f1ab2 0x741bb888b0706 0x3e0af81670526) (w 0x21bc52a8841039d 0xe14398888b001e 0x13241be881306ee 0x57c0b38293003a))) (q (q (w 0xddc1c2888a801f 0x3c1788c28839f 0x740e78d590ba6 0xe0c404910f04e6) (w 0x3e0af81670526 0x1b34010866905dd 0x13246ab81d9146e 0x4b6096800e8a2f)) (q (w 0x60440d82091e39 0x4b403582530e4e 0x25443b08915125a 0x116c71a851705e2) (w 0x443c1be8273001e 0x20241e381d91ca6 0xa4c00e81cf0706 0x3e08a815f02ce)))) (q (q (q (w 0x4b62cf819b1795 0x16840c68c290229 0xa2c54d80650ae6 0x1164178807f1c42) (w 0x1a142a7841d0d9a 0x4b422d815508d2 0x13240078cd70386 0xf1c0ec83771ca6)) (q (w 0x443c6ac85d30bca 0x57c0b3837d000e 0x59c14988131f7a 0x245c48f400f82be) (w 0x3c4674065998a 0x4b62868460822b 0x4b6096800f2171 0x292417785eb1c2d))) (q (q (w 0x48c5998021050e 0xd441de85e71522 0xddc0048d410756 0x4b400e838306fa) (w 0x2d8c20785af0fe2 0x845324123801e 0x16bc6a2811482bf 0x3c5b1840f0246)) (q (w 0x1d4c3a04115870a 0x1b1464185250752 0x4541c282a50882 0xddc1be801d039e) (w 0x201a08ac12d001e 0xa3c517880d019a 0x3fdc05d82ef02de 0x2e441be8b7d0d8e)))))) (q (q (q (q (q (w 0x73c6ad85af0ca2 0x100c69e842f0862 0x1f401181b507ea 0x14542888d4f00d6) (w 0x38046cd8b63195a 0x118407583c5157e 0x3c1bb8009022a 0x32b42304023825a)) (q (w 0x3c85c802308d6 0x3e00788188047 0x207412a85b91aa9 0x2ee2ca87b113a6) (w 0x13c405d806b1451 0x9340118a9b025a 0x1aa44098461078a 0xfc459240bb801e))) (q (q (w 0x353c69e842f1722 0xddc514806b195a 0x201c5b184930a22 0x2afc05d845b070a) (w 0x204c23080eb078a 0x4b4354895706fa 0x4b440b800f0046 0x3e88783831012)) (q (w 0x73c00e851508c1 0x21b2007c12d001e 0x12f460f401d8f86 0x2ee1398d548047) (w 0x182a066c0eb157d 0x2a5a08ac4131a3e 0x12091c0a70146 0xdf4714412d86ee)))) (q (q (q (w 0x66e5cb8abc82cf 0x39a20e7c51f0b45 0x295c3394253a04e 0x138c6f94293951e) (w 0x36dc00643519bfa 0xef603e807914a2 0xfc622d8b6f13d5 0x326c68181211615)) (q (w 0x10d465683ab0c0e 0x1a148b8412188fe 0x6245828159195a 0x382a0acc4931096) (w 0x205a0c4c26b0eae 0xa044078b7319ce 0x204c28a850d09e2 0x2022140c26b0d5a))) (q (q (w 0x33fc41182810312 0x207c220852b0002 0x204c28885070d4e 0x1fd20c4d0430d5a) (w 0x16b4656838717fe 0xf246b2428191fe 0x13264938e55070e 0x23a45038ce7115d)) (q (w 0x42841898bb68a2f 0x62414085170a3f 0x13c4295800119fe 0x141c28a85110a1a) (w 0x410c2ee84c904d6 0x1ab440986a7103e 0x20520c4c441059a 0x410c220818902b2))))) (q (q (q (q (w 0x1ab440986a7103e 0xa062ee851e8313 0xa0445281a119cd 0x2f8445d8cff1192) (w 0x13c445e882f02b2 0x141c28a85110a1a 0x6862ee84c904d6 0x32b2140cd3b1959)) (q (w 0x6860d0851785f2 0xa040d081890a2d 0x207c16686ad1026 0x4820c4d0430d4e) (w 0x47448b21070e 0x2854624412182b2 0x56631e83ab07be 0x20943338c3b0719))) (q (q (w 0x13245048a19171a 0x6867f981f70bba 0x7dc0d08e751d89 0x282450c8ff30992) (w 0x29bc09041a18bba 0x2f3c0d08e611642 0x204c82185dd0312 0x1a9c40f82cd0d5a)) (q (w 0xeac68081588243 0x32b45e78b8d1412 0xe220acc5dd05f2 0x7dc0e1827b0506) (w 0xe220c4cff31432 0x16b428f8323059a 0x141c2ee8be119fe 0x4840ac81890a22)))) (q (q (q (w 0x204c353881f0646 0x172a0d0c2cd0d5a 0x17740d082819ea2 0x204c353881f02b2) (w 0x173a0d0c2cd0d5a 0xae433984dd04be 0x9ec0e186871dbe 0x5640c481a104fe)) (q (w 0xb3435688130bba 0x48419186a7103e 0x3dda090c6a11042 0x9c6cd4189868a) (w 0x6867048e131a5a 0x34ba15cc0310755 0x114463691611d3e 0x45621c6c0010786))) (q (q (w 0x41c68a6f121e 0x132628a8c3a871b 0x1b3228bc50d0b49 0x4848fa451f931e) (w 0x147c2744121859a 0xeac28fc48b0d0a 0x195412e821e8a4b 0x3d6c202862703c6)) (q (w 0x17a439f425d88d6 0x2b8c23a90e48ae7 0x141c87244758a1a 0x460c5b345eb874e) (w 0x19c424b8a8e8bdb 0x3852328c68309ae 0x31448f466b987a 0x82477583b08d8f)))))))) (q (q (q (q (q (q (q (w 0x1e9440088151036 0xef61de909c8e7f 0x124c42589c91609 0x27ac39f85948e83) (w 0x192447d473f8242 0x18444008a2b0e6e 0x16545c887a50f56 0x20244f589090e7e)) (q (w 0x14342788121070e 0x42d685a906f6 0x141c1de8cad0e82 0x1ab440981dd2086) (w 0x208a39fc6a7103e 0x1f167e487c3998a 0x37aa328c6511ee9 0x124c6fd814701c6))) (q (q (w 0x1724361802c8fb7 0x32823facdf309ba 0x87c2ed81bd0d86 0x32b400584971ba2) (w 0x305c45747f58fea 0x28ac3fa87c5116e 0x16543d887ab0ed2 0x2694000865113d6)) (q (w 0x1cfc1c388090fb6 0xc8c353881f06f6 0x143427881dd0242 0x204c82185070a2a) (w 0x143440b82cd0d5a 0x1cfe35688132086 0x122c15cc3c30571 0x24440247c5977e)))) (q (q (q (w 0xb1c27247db902a 0x1fd64c786ce858f 0x1d06249874111a1 0x32b41d585cd09c9) (w 0x13942e086b48ffb 0x170405284ee8d6b 0x2cda418c66f0ce6 0x1b0c27286b50b82)) (q (w 0xa547b046b59062 0x22564cd91149097 0xfd42a285d7088d 0x14ea2ebc5430a7e) (w 0x24541fa87a50e6a 0x175c08d817f0ef2 0x1cd64d784fc8baf 0x1efa165c3150595))) (q (q (w 0xe2a4abc5fd0bba 0x166c006452d8a5a 0x7ec0f785ce931f 0x11a62348d3c9393) (w 0x17b24eecfbb06dd 0x2a542cf8e8d0916 0xf561d383d4940f 0x284e26284b90ce5)) (q (w 0xe3250ac3c318d9 0xba41504a198ac6 0x37042748bc7014a 0x3a3423980f50916) (w 0x282250cca190b3e 0x2b3a2b8c6070ae2 0x15e42d04a299e5e 0x28a6514800094a3))))) (q (q (q (q (w 0x10cc8a7836508f5 0x26cc68b85ae86cb 0xddc2b8868319d2 0x318c6e949b39ed2) (w 0x394c40f4a558b5a 0x151c2a489e294af 0x1f8e3f1881e94cb 0x207a292ccad0a49)) (q (w 0x2f8c5384abf9bf2 0xe661cc881e958b 0x2b264318b991179 0x2042396c5630e59) (w 0x2c1e390878b094e 0x16ca592c37b100d 0xddc2ee8ec50626 0x19d633a881e9667))) (q (q (w 0x11ea5b1d187103d 0x3cb45674b6787d2 0x31ec40f4b738002 0xdd42d68e2e972f) (w 0x261e4c3881e976f 0x207a5e3c0011721 0x15d4396415d82ba 0x61e2fe81868aeb)) (q (w 0x201a396c67d10e5 0x8645c24bd398de 0xd141944c178b5a 0x1a342ed4c1f8262) (w 0x326429e468d98aa 0x266444a453d8822 0x30de16a832c9863 0x2ffa4fdc9fb103d)))) (q (q (q (w 0x124c40f4c498b5a 0xa5614a881e8927 0x207a14cc299103d 0x1a2c40f46878d0e) (w 0x19c6338881e8d17 0x207a337c66f103d 0x16b440f46738ce6 0x25ae4b5881e8b5b)) (q (w 0x207a2d9c65b0b65 0x19b440f46698cd2 0x199e333881e8cdb 0x207a24fc65b093d) (w 0x1a2440f46838d06 0x122e245881e8d13 0x207a247c48f103d 0x196c25044918922))) (q (q (w 0x126624c881e8943 0x207a24bc497103d 0xa7c40f46858d0a 0xa7614e881e853f) (w 0x1d7a459c65b1165 0x2aa440f475f8cb6 0x16c632d85b09553 0x207a566c65b1599)) (q (w 0x2e9440f4af595ea 0x2e465c8881e974b 0x207a5cdcb9b103d 0x153c40f4bb5976a) (w 0x2fc65f8881e8a9f 0x311262acc55103d 0x2f3c40f4c458cb6 0x2fd65fa881e979f)))))) (q (q (q (q (q (w 0x207a62ccc59103d 0x249c40f4c4d989a 0x226044881e924f 0x207a3fcc7f9103d) (w 0x2eb440f4a2d945a 0x317632d8cba975b 0x207a634cd01103d 0x315c40f4c6f9a06)) (q (w 0x31d632d8c8e98af 0x207a4e2c9c5103d 0x196c6434c7b99e2 0x322e32d8cd2990f) (w 0x207a646c65b1919 0x34cc40f4bdd97ba 0x324e66b881e991f 0x207a64acd8d103d))) (q (q (w 0x35cc40f4cbb9b72 0x132e32d84ca997b 0x207a65fcdbb103d 0x37ec40f4cc7998e) (w 0xb6016881e999f 0x338a5abcb57103d 0x196c65c4cd38cb6 0x335632d8d369973)) (q (w 0x207a5bccb79103d 0x35b440f4cd79d06 0x27e64fc881e99b7 0x207a54fca9f103d) (w 0x3bdc40f4b85970a 0x337e698881e99bb 0x207a3f5c7eb103d 0x317c40f4ce39be2)))) (q (q (q (w 0x33b6789881e98bf 0x207a678cdf3103d 0x3cc440f4cf39e0a 0x33ee797881e99f3) (w 0x207a67ecf2b103d 0x3dd440f4d019e66 0x1cc6398881e9a07 0x207a684cfa1103d)) (q (w 0x2df440f4d0b9f3e 0x34467b0881e96fb 0x207a68acf81103d 0x52c40f49d993b2) (w 0x7360e6881e8297 0x233a46ac65b11a9 0x417c40f48cf8cb6 0x23d632d88f49a2f))) (q (q (w 0x1a5249fc65b127d 0x196c46246958cb6 0x176e2ed881e918b 0x347268cce79103d) (w 0x1d3440f4d1d8cb6 0x34968a4881e8e9b 0x207a696d119103d 0x180440f40f581ea)) (q (w 0x34be8a3881e8c03 0x207a698c65b1c55 0x196c03b4d33a25a 0x6000881e80ef) (w 0x207a092c125103d 0x3ffc40f4d37a0fe 0x350e8b8881e9a7f 0x96a6a2cfb9103d))))) (q (q (q (q (w 0x196c1aa425b8cb6 0x4d632d813486ab 0x207a6a4cfd1103d 0x135c40f417b82f6) (w 0x2826504881e89af 0x207a0e4c1c9103d 0x196c31c4cff99fe 0x353672a881e8c73)) (q (w 0x207a189c313103d 0x196c78147138e26 0x29f632d8a7c9aa7 0x356a15ac2b5103d) (w 0xf7440f4d598cb6 0x1f2e3e5881e87bb 0x2962545c65b1515 0x7cc40f4a598cb6))) (q (q (w 0x17362e6881e83e7 0x127269acd35103d 0x2e0c40f449d8cb6 0x28c6518881e9707) (w 0x207a674cce9103d 0x56c40f4a7194e2 0x2ff65fe881e82b7 0x207a1b4c369103d)) (q (w 0x2c5440f4bff97fe 0x2be057881e962b 0x207a57dcafb103d 0x304c40f45f58bea) (w 0x2cde59b881e9827 0x207a603cc07103d 0x2d8440f44ad895a 0xe361c6881e96c3)))) (q (q (q (w 0x207a328c651103d 0x15ec40f47418e82 0x1df63be881e8af7 0x30ca5c4cb89103d) (w 0x212c40f4c338cb6 0x185e30b881e9097 0x207a418c831103d 0xef440f4be397c6)) (q (w 0xa4e149881e877b 0x207a3fec7fd103d 0x11d440f435186a2 0x1fd63fa881e88eb) (w 0x207a3c2c785103d 0x181c40f47c58f8a 0x147e28f881e8c0f 0x207a3c0c781103d))) (q (q (w 0x56440f4aef95de 0x356e7c5881e82b3 0x207a2f5c5eb103d 0xf6440f46b58d6a) (w 0x2c632d80b087b3 0x207a503ca07103d 0x286440f4a139426 0x15c62b8881e9433)) (q (w 0xd92514ca29103d 0x26cc40f43658cb6 0x26ce52a881e8cb7 0x207a292c525103d) (w 0x2dcc40f4a55958a 0x2dce5db881e958b 0x207a5dbcbc7103d 0x401c40f4187830e))))))) (q (q (q (q (q (q (w 0x305e60b881e978f 0x207a346c68d103d 0x255444f481f9892 0x30d661a89849893) (w 0x3576187860d0a2a 0x154c1a58f630655 0x9243d74127824e 0xd2e02b8c008493)) (q (w 0x2c8a3d7ccad1719 0x1fdc36e4c018906 0x4f60d7813c8dbb 0x6be32483390c8d) (w 0x1c5a183c1bf060d 0x118c576433988ce 0x2224885887c8e2f 0xe948444aed910e))) (q (q (w 0x14ec25b8c869acb 0x3f3427c8b26990f 0x14146a3847689f3 0x10ac58983ab14e2) (w 0x11de69b8cfb0926 0xdba054c0a90ce5 0x14845e34b27847e 0x6b47678a6899f7)) (q (w 0x15dc2368ed09a8f 0x351e0d68d471b5a 0x1394636848b02a9 0x258c03b80009acf) (w 0x1d8c3fb86d89adb 0x35ce2b280009adf 0x21fa6bbc37f1941 0x411a6bcc9650a1a)))) (q (q (q (w 0x8fc6284d7b8242 0x8fe3198b831882 0x6f4744827b1e21 0x311e6278c4698a3) (w 0x313e0038e111bf9 0x408a6bec3e11c09 0x28ac3234d8186ee 0x360e79a82730eca)) (q (w 0x2afc69980a519f9 0x311c1d540a5999e 0x16b46318625175a 0x311e4d28884975b) (w 0x18de376863b0c6d 0x2e32019c033021d 0x9fc13d8ff31ac2 0x38a455988b69a67))) (q (q (w 0x30ee2878c3a9567 0x26126b0c5451d01 0x1e44994d85861e 0xf0c26f8d669267) (w 0x361e6e585929acf 0x252e1ea894b2251 0x1cec3238613041d 0x332444d86f90b72)) (q (w 0x184422d86488c8f 0x259c520860b08a2 0x191c4118731210a 0xabc01e81e5044e) (w 0x204510858b05e2 0x2a644a88f351242 0x1c843a28a2b049a 0x1ac0c089150ec2))))) (q (q (q (q (w 0x191e03d8afe83cb 0x2fc4078bd303c9 0x2024070846106ee 0x44a440e912906fa) (w 0x38742e9864a83cb 0x71481b8a2b0c93 0x604510858b0e42 0x28544ec888b08b6)) (q (w 0x2fc1be81e51ace 0x1184490806b01c2 0x191c404890909be 0x796894880706ee) (w 0x1be650a8b0b1bdd 0x226c6188209207d 0xdf439dc5b10d46 0x28842c581c50df2))) (q (q (w 0x3b6c0aa85a48df3 0x14462286f9031a 0x2024040890903ca 0xddc05f91290c8e) (w 0x1ac40384df08c2 0x59e53d816683cb 0x238c4dd8c2b120d 0x5d44f481b110ae)) (q (w 0x262450e833d05e2 0x11841bb80a70906 0x1c7450180e109be 0x5d605f88070302) (w 0x5d445886491159 0x1c84515837715be 0x202451081c50302 0x144024869b0d46)))) (q (q (q (w 0x12f425d84b91b7a 0x2fc03588070912 0x211a0bac1e50916 0x191e45488ab2052) (w 0x16cc2528e0911e9 0x262450e816705e2 0x6d4240816f0c8e 0x3841bb845b02ea)) (q (w 0x12451081c50916 0x12f425d84b900a2 0x7941d383a90912 0x36f440480bf09be) (w 0x59e228806b100e 0x5d60c6816f0009 0x5bc40b8ee50b25 0x2b7c22881b508b6))) (q (q (w 0x59c48a89090f4a 0x12440481750302 0xddc05f8dbd00a2 0x1224035880701c2) (w 0x340f284b9097a 0x116426f8461014e 0x5d609886f682cf 0x79640a880d210e)) (q (w 0xfd4006841106fa 0x2f4c40746498906 0x2a2c58587c48def 0xddc37b86488df3) (w 0x137c23080e102ce 0x59e05f80a7100e 0x226a0bac175123d 0x3c4ad44618d46)))))) (q (q (q (q (q (w 0x35c0b380a701de 0xea452b918081af 0xeaa324c49b0942 0xc42d98b0b091e) (w 0x842e88a7502be 0x34010864911eb 0x363c0b380a701ae 0x3b6c2b281ce81af)) (q (w 0x19260c68377025a 0x6342d083771db5 0x19263248dbf1cae 0x120c05f83f503c9) (w 0xdf4403858d0c92 0x796053816701ae 0xcf416580af1031 0xcac14786a91fde))) (q (q (w 0x205410481311726 0x421c38e89ad1036 0x20346de88091026 0x24844ec8fe8815f) (w 0x204c00380af08b2 0x126c25e84bb1b7a 0x1924250837d03ca 0x35c05381670b1a)) (q (w 0x1162057c0bf100e 0x5542de41e580a2 0xb2e6de875d08b6 0x10a63d8842908b1) (w 0x7942a085450596 0x192405f848f0822 0x59c05388070b1a 0x204c35280d7015e)))) (q (q (q (w 0x1ae440740af82ce 0x3264402882314c6 0x35e5f483bb1212 0x22b444d84a50c31) (w 0x35a0b3c7f111f2 0xc3c398816713b2 0x1d8426d84f11fde 0x1c7c48a86a90f2e)) (q (w 0x1ec02981811012 0xddc241806b089e 0x383c4098411075a 0x3b6a06bc5370822) (w 0xddc06b812d0aca 0x2aac35c88ae81af 0x242453188051046 0x3fbc22d8a6f1722))) (q (q (w 0x20644ec915113be 0x245451587610d52 0x2024002817d0e42 0xe0c02880570286) (w 0x123c06b85410236 0x1a94409841106ee 0x201c05f837d1026 0x138c053802901de)) (q (w 0x426c4f340d7815e 0x12ec67b8fee825b 0x3bc06b8dbf0936 0x2bc27180a70052) (w 0x29c0578029001a 0x224206bc87f015f 0x35a077cab31c52 0x3cc014802711ea))))) (q (q (q (q (w 0x21fa06bc0af014e 0x1074013816794ae 0x8400384590752 0x128424d80f30052) (w 0x35e05780d7014e 0x79640b8faf0b25 0xfd46c342cb8f4a 0xa40af845908b6)) (q (w 0x16b46fe441d8042 0x37c4b2844f979a 0x2bc06b84df09c6 0x203c50e83b2894b) (w 0xbc418d8edb1212 0x199c21a83ab114e 0x104c53b894b0c16 0x20240408a111242))) (q (q (w 0x297c035844f0916 0x2bc05380bf094a 0x35c06f84e309be 0xecc5af84588767) (w 0x35c27180a701be 0x208c2a5841c8767 0x3c7c20ec817102a 0x113c5048964889f)) (q (w 0xfa40138a570906 0x138c01080310756 0xecc07689410916 0x35c26f80a7015e) (w 0x28d453d841c8767 0x120c0768f1f1282 0x12e40538a59015e 0x137c27183b3188a)))) (q (q (q (w 0x10a42c9441d81ae 0x3440b8faf0826 0x10a61bf8a1108b6 0x14ba227c1a902dd) (w 0x2262252ca2f023e 0xb2a26dc593234e 0x421c508891508b6 0x2f0400642cb849a)) (q (w 0x201c21482cb1012 0x144024844e8597 0x40bc006841308b2 0x297c50844299db6) (w 0xb2c53d8a3508ae 0x2fc20e80df0852 0x12e425e80a714b2 0x137c27183b3188a))) (q (q (w 0x24643d842cb81ae 0x15bc81788170b26 0x15140ed81bd1466 0x16c42a0860b1616) (w 0x2f04028805315a2 0x29d4035840f1336 0x44a40068af708b6 0x122453a840f0042)) (q (w 0x29c05f82cb0926 0xb2e06b84e3015e 0x363c1d9ce091109 0x124c2d980af083b) (w 0x311a214c0d70596 0x138c05784291b7a 0x35c24985b30912 0x104420e44298596))))))))) (q (q (q (q (q (q (q (q (w 0x2bc24985b30852 0xcea20ec2cb01ae 0x5d443c4429867a 0xde476d86a71102) (w 0x384c6de837f07ea 0x9c6f388850b66 0x201c0578483017e 0x35c26f84e30596)) (q (w 0x1442c2452f883a 0x16cc29783b28b0b 0xece16580d7015e 0x7c440586cf2085) (w 0x414a297c5c303b6 0x41451586cd0c8a 0xcec0b7872106ba 0x1ac02980490302))) (q (q (w 0x14bc2e786f90ba6 0x384c336866706ea 0x31b422d837f1012 0x3b40a0848b1296) (w 0x201c1d980a7000e 0x35c26f84e30596 0x2bc8fa80bf015e 0x7c41bf81da8b7b)) (q (w 0x1f1437c83eb0232 0x10a230ccc6d000e 0x384c54d89890cda 0x1ac03d80530c8e) (w 0x252c00381b30c32 0xdd4636845b0916 0x2fc2de91f50b0a 0xecc403841d09be)))) (q (q (q (w 0x1c07680d709c6 0x173a214c0a7015e 0xdfc5e381db127a 0x2f40df91f518da) (w 0x2f6245894b000e 0x5040b9804d0675 0x1ac4c489f28b0b 0xcf4391852f0df2)) (q (w 0x199c1ba89090b0a 0xdfc4048e130cda 0x122c4a5800718da 0x3f408080bd23ea) (w 0x138c26f80bf0852 0x3b406b83b3100e 0x2f605380af000e 0x313c02d866d0675))) (q (q (w 0xdfc5048965155a 0xeac2bf83e906ba 0x50424584570866 0x31b45858cf481fb) (w 0x242451081c523ea 0x1ac03d880906ea 0x3f6245894b01fa 0x114219dc68315ad)) (q (w 0x3f42c084070866 0x107426f80bf017a 0x138c1d9848b100e 0x46d205ec0af01ae) (w 0x120c07ec1a7234e 0x469c81541a78a8a 0x15fc1f48a09208e 0x69c63684330756))))) (q (q (q (q (w 0x69e24584830a8a 0x136c3d88725210d 0x3f4636845b102a 0x181c7d740fd8906) (w 0x69c07e88db2056 0x107440383b3017a 0x2bc06b84df09c6 0xb54405435d817e)) (q (w 0x1ac43a8f15065a 0x259216ac131155a 0x152c16a818f0c0e 0x1d146de8809102e) (w 0x1c7439083f5135a 0x228a16ac91f02ea 0x2264823854b0c0e 0x3f4241835d05aa))) (q (q (w 0x201c1d980bd034e 0x137c27182cb083a 0x2f605f80af01ae 0x199c0ee83791c25) (w 0x1a84410831b0d9a 0x3b405e880b1db6 0x137c05780a7000e 0x1b5205ec0d70766)) (q (w 0xb2c271800d0042 0x29c06b80bd083a 0x554811848a8043 0x138c0578c9708ae) (w 0x122a05ec02101ae 0x138c3ae815500ee 0x35c01080af017a 0x2f4271875c81fb)))) (q (q (q (w 0x4142d041a781ae 0x122424584b914fa 0x137c07e81a702aa 0x1c076802101ae) (w 0x3f605380af017a 0x1684082872300ed 0x5546a7848b0976 0x1ec6de845708da)) (q (w 0x2f400380ed01fa 0x35c26f84e30042 0xa32010c0a7015e 0x840aa84b70972) (w 0x168c5678dbe817b 0x3c40d2898d0b4a 0x61422b40d7814e 0x8426f84e30b4a))) (q (q (w 0x57c06b40fd817a 0xe1405e802101fa 0x104470740bd8042 0x3f61c2802081af) (w 0x1aa47f78b8d1031 0x41653784b70976 0x205a0c2c5351cad 0x1a9c24541a5817a)) (q (w 0x39c271894314de 0x57a0d3c021014e 0x69c40980f1020a 0x202a082c0fd014e) (w 0x3182082c10501fa 0x12020afc02101ce 0x22320d3cd0707d2 0x410c82989f31292)))))) (q (q (q (q (q (w 0x20240ed81f1114e 0x199c3e2838708b6 0x285437c81a70b66 0x104c20391f500f2) (w 0x8407384df02be 0x4140d280fd017a 0x21fc47a8a3e80f3 0x8403e802701fa)) (q (w 0x38b405380f10052 0x59a03ec0fd00f2 0xa403e840f0942 0x29c03c80f1004e) (w 0xa6010837b01fa 0xa406d80fd1c79 0x1b8443f40298042 0x1f6499845880f3))) (q (q (w 0x6fc650864d0d25 0x348484782a1151e 0x315c006821b145a 0x3c61d389d90b5a) (w 0x41607e84e31c79 0xa408280a700f9 0xdec25440298042 0xa60108029017a)) (q (w 0x8401480db1c75 0x251a010c0fd1016 0x35c2014c4e10a12 0x84272407d8042) (w 0x1a643d18672814f 0x5b426380ff016e 0x2efc8e940bd82e6 0xddc00380f30042)))) (q (q (q (w 0x26f4442829281fb 0x5b4227861b06a6 0x18420381a906ee 0x4140288028820b) (w 0x42c28a81091256 0x3cc01080fd0206 0xa61bb800701da 0xd9c54787ef0ce5)) (q (w 0x1dc1bb800102a6 0x6a40a0814306ee 0x35b207ec5090a2a 0x287c22783770a2a) (w 0x3f449580610352 0x3b407984df0206 0x3f60148377000e 0x3f4081ccc32089))) (q (q (w 0x8041bb800701da 0x42624f8000820b 0x5b402f83790511 0x41c08290a71832) (w 0xddc00380ed0352 0x464570898a820b 0x1c07681a9020a 0x2212082c0fd06ee)) (q (w 0x41e1bb800118ea 0x42e2d98c4f1109 0x42c6678d430b5d 0xeac083841506ea) (w 0x21c0b9805d085a 0xddc13c805f046e 0x2f202ec1a90742 0xdd4386804f1986))))) (q (q (q (q (w 0x6a41bb84931552 0x102c753810a809f 0x150202fc377000e 0x2a8c1f9408782d6) (w 0x5cc2b28c9908fa 0x3fc027805f010e 0x70c13e81fb0172 0x6a408083a1016e)) (q (w 0xddc6618076809f 0xfcc1df896480bf 0x330c030847d0756 0x17c00081730b42) (w 0x1740e181fb009e 0xa40d480f30742 0x2dc07f810101fa 0x1c07681050172))) (q (q (w 0x3624821404f86ee 0x202c0ee83771016 0x13c07e8c1906ee 0x4641008102809f) (w 0xd8c60c81631316 0x30e202ec1a906ee 0x40ac82389d90736 0x17c6618965139e)) (q (w 0x202471f89eb06ee 0x168402fc3a104d6 0x7ec13e811902ca 0x6a418b83a103f2) (w 0x10fc2f1852480c3 0x90c23e805f2086 0x54c2d080b70386 0x1a9c0ee83790002)))) (q (q (q (w 0x17e0d483a11db2 0x40418d8d6d02a5 0x1740a081430352 0x3b401480fd009e) (w 0x18402f8377000e 0x50402b804b00ba 0x3f402780590286 0xddc00380ed01e6)) (q (w 0x177418940298052 0x1a9c0ee8d7b0386 0xe841ba8ed90506 0x13e60c81a906ee) (w 0xc6c1ba8d7b1015 0x4282027c377009e 0x259403b8a9f0b5a 0x261202cc1bf06ee))) (q (q (w 0xd9c02c805d8bd2 0xa141ba82a10742 0xddc02781bf062e 0x3cc07680290352) (w 0x244c014c377000e 0x16665587a0809f 0x2b9202fc2830c69 0x10cc58d4061835a)) (q (w 0x1da42548394810f 0x1cdc47587c904e6 0x2dd445588090c66 0x1ab44418377142e) (w 0x35241d585a907c2 0x32b425f8cb5119a 0x1a0c67686c905e2 0x310421c861111d2))))))) (q (q (q (q (q (q (w 0x1ab444140b79a06 0x12e44c382db017b 0x14941d588cd1712 0x10e444c80b70bc6) (w 0x3ea05bcd031882 0x23e21280f9011e 0x3ce20884071d35 0x209207ec4dd079d)) (q (w 0x3d4a07fce891666 0x32b4080cbbf0042 0x2f8a082cd3b0207 0x2952083c5ad1956) (w 0x318c66f83ab098a 0x3202085c5ad189a 0x33b208ccab7017e 0x261c2f284dd0a52))) (q (q (w 0xd5c19781c319d2 0x74c52b414186b6 0x57e286810082a7 0x16b40808cbb1349) (w 0x29fc35e8cbc82cb 0x251a0b3c493081e 0x2c1203fc07f078a 0xdfc052416b9dde)) (q (w 0x29cc2a041a58b5a 0x159c56d41a7882a 0x151422d811883f7 0x273464981c28233) (w 0x41c4d9424383c6 0x3e2213ecc6f04f3 0x2d2c6848a7914a6 0x336c75542838b5a)))) (q (q (q (w 0x32b2142c1c1052a 0xa3634186071946 0x14fa149c34321cd 0x402165c409165a) (w 0x14144a342d59252 0x24f2189c3c30202 0x106451b81550d0a 0x2f6c4fd8dd10c52)) (q (w 0x33c415e83370386 0x249c0fa866f0cea 0x16b40128009000e 0x325215eca5703b2) (w 0x28b466b8d450432 0xd4e49385ad074e 0x3aa432a823702a1 0x32546e884731836))) (q (q (w 0xc4c000877d0756 0x7d415e83530936 0x242d68025124e 0x295c0ec81d7000e) (w 0x10ac216859e82a3 0x2d8434286c30756 0x16b40a8802d0bc6 0x295c0ec892703ea)) (q (w 0x41f4859e82a3 0x37441898be30756 0xdfc131826719c6 0x16b46fe892714ae) (w 0x124469a41d782a2 0x55410c893d046f 0x7d4006841908ae 0x33c41a9849a857b))))) (q (q (q (q (w 0x27646e882bd0016 0x295c1bf826304ce 0x5442d68dfd124e 0xb9c33a41d783ae) (w 0x28b21a9ca570b5a 0x75c52b85ad05ce 0xd74757849a86bb 0x16b46e88be306a6)) (q (w 0xd4e00581d714ae 0x3aa42f883a516ad 0xa545be8d0b145a 0xd4c02d8c5717b6) (w 0x295c49381f50b5a 0x1e6c465435383ae 0x15142bc8807023e 0x26ec3768385031a))) (q (q (w 0x19d40358a9f0906 0xaf430181c10472 0x2d4410f829d0832 0x379c1d2837d001a) (w 0x7d42d68d5f0be2 0x75c0ea8151124e 0x1f7a08fc35314ae 0x19d41d586c31a9e)) (q (w 0x178c5b082e70ce2 0x2a7a11cc1f50b5a 0xbb41738283050a 0x16b411c811f0432) (w 0xd4c0eb892714ae 0x28b414e800c823f 0x5541c28a108433 0x47c4ec8dd10832)))) (q (q (q (w 0x75c0ea83530432 0x47e2d68a5702a2 0x31dc5fc862d18a9 0x31e44fd81d105ba) (w 0x5462d68dd10756 0x35da0eac6df0b3d 0x33c40ea8c5516ee 0x2c688849b02a2)) (q (w 0xf8c1df841917ba 0x27ec1d583bb07be 0x16b46e88be313b2 0x2de43664151823e) (w 0x5446e88be30d0a 0x104c5c241d78b5a 0x3b8c2f8802b001a 0xae2d6863f037a))) (q (q (w 0x122c0158a9516fd 0x2f8c4ec89fb0922 0x1fe41d3811f1ba2 0x8660eb85ad02a2) (w 0x1c843c5844b139d 0x6344038ec10302 0x306c1c0859f017e 0xf2c678880909d2)) (q (w 0x2d245a585e11b92 0xeb47278a9518ee 0x2f8c4ec83f513f6 0x1fe41d3811f1ba2) (w 0x16b43378151145a 0x8e60eb82190d1a 0x17c41758d7719e1 0xac0de84e91dc6)))))) (q (q (q (q (q (w 0x27644fd82390c7e 0xe9c08f8dd117c6 0x75c2d68151145a 0x113466b41d78432) (w 0x27640eb800b0832 0x16b40a8811f1ba2 0x113458c836c83af 0x167c2d08397065e)) (q (w 0x18b434486eb1b82 0x28b43fc81d714f2 0x27646e88be302a2 0x54608f85ad13f6) (w 0x75e2cf83df08f5 0x1fe436f800117b9 0xe4c44841d783ae 0x24544d68761064e))) (q (q (w 0x416484342198e3a 0x20244038af90432 0xdb410d83850356 0xcf41cb800d01e2) (w 0x37042ed86eb0922 0x204c0c6868919ae 0xf0c4dd83ab1382 0xcdc0eb83c70776)) (q (w 0x180c10185ad051e 0x15c43128151047a 0x3c608f862b17c6 0x19c45168ac103a9) (w 0x16b43158be301e2 0x55436940f1823e 0x75e26e8ea483ab 0x2ec45cb83a50b3e)))) (q (q (q (w 0x47c0788bb503aa 0xeec68642198b5a 0x19d438c83328473 0x2e5c10c86ed1722) (w 0x2ed462b805b0472 0x54408f85ad01e2 0x2dbc3618b8481e3 0x16b40eb866f18aa)) (q (w 0x75e2cf80f1023e 0x75a10cc4970019 0x8e45d88b97074a 0x315c08f85ad03aa) (w 0x2ec4226859e83ab 0x7541d48cbb0ff2 0x75608f85ad18ae 0x338a11cc5ad19ad))) (q (q (w 0x2a5411c8c17066e 0x32ec51687f916ae 0x3c42d683a70752 0x8e60a881d50c06) (w 0x16b40df82951941 0x2f6c0e882a08507 0xa0e2d68d4d0506 0xeac21c843503ad)) (q (w 0x2d620ebc23903aa 0x31dc6508d1106fa 0x39845ee81ef04b2 0x31e41f183bf16ae) (w 0x3c408f85ad074a 0x5440ea823d0c06 0xaa411142598472 0xeac21a8d2104ca))))) (q (q (q (q (w 0x277c2d683c31026 0x180c08f825903ae 0x99611c815103aa 0xa160df85e50d31) (w 0x172c142817b1dc5 0x32ac1e1826517ba 0x8e412c83ab03ae 0x54407881d5047a)) (q (w 0x5fa078c5ad023e 0x3be2037c06f025e 0x24d43ea411f8182 0x756000828c82a3) (w 0x5fa0ebcc0b02f9 0x275c37642399246 0xe4c0e2833d1f06 0x46547aa423d84aa))) (q (q (w 0x381a12ccc11081e 0x37140a74265892a 0x2c340be414f8a82 0x7360e68808850b) (w 0x166a154ccbb1a91 0x66c53842bd81ca 0x2cf45f1419b8926 0x388a16ec5ad15de)) (q (w 0x862173c3ab17c6 0x2dca10cc4e918fa 0x195202fc62700be 0x189c369805f19c2) (w 0x17e2d68dd1192a 0x124c02f86c30059 0x295c27781d903a6 0x32fc5f1909d124e)))) (q (q (q (w 0xf2401283b70efa 0x962d6800718fa 0x25f47518dc31c5d 0xbdc360405f8b8a) (w 0x27fc3f68327121a 0x1ec43d287a90e0a 0x74c2ca89f483a7 0x80c76589eb067a)) (q (w 0x1b9475141d39ba2 0x6340e942ed874a 0x178410081ff021e 0xbb471781c306f2) (w 0x19dc02f8d4d0ba6 0xa3c14c809f075a 0x349433a84ef0bb6 0x35942788497166e))) (q (q (w 0x10b45db8219001a 0xfd42158405081a 0xe946e8862b18ae 0x316416e82e701e2) (w 0x315202fc0250b5a 0x16b400584970f02 0xa843218282813f 0x2a7c0df903283a7)) (q (w 0x3744217821b03a6 0x33c424582e7074a 0x9404f800d0b5a 0xb9c24584e883a7) (w 0x423c0e941ff97c6 0x16b4313800d085e 0x74e012809f03fe 0x2e0471f860f1081)))))))) (q (q (q (q (q (q (w 0xdbc5aa89eb1212 0xddc40485ad01e2 0x254c5944201900e 0x2a2403a82570433) (w 0xb245aa834b01de 0x19c40e286770fde 0x8040df82951dc6 0x74c1bb8385100e)) (q (w 0x1340ad88090c4e 0x87462b84351a42 0x15c02d821b042e 0xea4012809f001a) (w 0x16b40ff8dd10406 0x2df40e1404d81e2 0x2ff202dc5ad16f6 0x37f467884dd17fe))) (q (q (w 0x86c10b821d00b6 0x3744012800b081a 0x17c02685ad03fe 0x76c0de8b5a80b7) (w 0x19d46a6829904c6 0x125c59b8d250d6a 0x94026805b001a 0x17c2d681ff1ba2)) (q (w 0x33f44fb8abe809b 0x7fc6e8804d19e6 0x30b2026c5ad004a 0x1a2c2ed405b954a) (w 0x13442ca405f8d1a 0x11fc566415b8f1e 0x32c53241d39642 0x16e02d8b688197)))) (q (q (q (w 0x295a0edcd2d0019 0x2af44a641ff8792 0x3b6a100c45109ca 0x9c0ff42178a1e) (w 0xf0c6af4025804a 0x121c0fe8112804f 0x7f605a850f0356 0xe4c1c881e90131)) (q (w 0x298204cc7690e0a 0x38c02641ff84d6 0x152c4cb8cc48437 0x38cc7a081ce84c7) (w 0x170c67641cf8356 0x6640b4428393f2 0xbbc1418d188333 0xa5635688d28507))) (q (q (w 0x22c214cc0d909d1 0x340c19e83670efe 0x16443ea85451206 0x2c0c48a88550f4a) (w 0xb260cb80c502fa 0xa216ec91502fd 0xb346bd40298016 0xbb61bb871a85cf)) (q (w 0x832084c1091cad 0x65c27c420d8c9e 0xcce2388a4485ef 0x11d219bc6410c89) (w 0x5e45c0434b88e2 0x4046ac8b2e86a7 0x134c0be872c86bb 0x4b45c885830b2a))))) (q (q (q (q (w 0x1d9c48a87551326 0x202479a87e70ec2 0x22821b3c8130d3e 0x38a462088050686) (w 0x204c34f8367067a 0x116c0aa8909101e 0x20644ec845513be 0x46c40984110d52)) (q (w 0x207429b805100ae 0x123c0a18377000a 0xe0c404837d070a 0x104402890bb0926) (w 0x2fa47f74367891e 0x2aa42a089d91bba 0x123c8948a6f1a3e 0x2aa485c84110a86))) (q (q (w 0x15944b4437f8822 0x7144f64397800a 0x114422d8b0b0b26 0x3761be80dd0776) (w 0x160c44c8bd711dd 0x2a6c404837d01ba 0x1a5c364895a81bb 0x2d5c333863f037a)) (q (w 0x37444a8a6d0c16 0x35c035805300f6 0x1514554837d0ade 0x150c887839706fe) (w 0xddc1c284110a82 0x8a442b4053874a 0x27f44aa8343138e 0x28248c981c5101a)))) (q (q (q (w 0x243c1f483eb1616 0x42e454d83bb08a2 0x2c035807b1012 0x35c0d9837d06ee) (w 0x2aa41d280530b12 0x443c1cb837f015e 0x10442a08543091e 0x206a029c377070a)) (q (w 0x298481b9097064a 0x15042a2806b1536 0x45470788090822 0xeac1c180ef0872) (w 0x14c3f58def17be 0x443c1cb837f06fa 0x10442a08543091e 0x1d72029c377070a))) (q (q (w 0x35c03d90b90776 0x123c0298155159e 0x10442a185411552 0x10444884053870a) (w 0x2272057c05300a2 0x224444f88a3064a 0x23442198b3481af 0xdf41b383850016)) (q (w 0x2ad206ec0530286 0x284c2d78ee705d2 0x14406e83ab0ff2 0x2c0a188d1015e) (w 0xe141be805306ce 0x164c1fb88aa81bb 0x1d6c3aa89930ec2 0x46c40e80d70652)))))) (q (q (q (q (q (w 0x3bc5678545000a 0x20244ec837714fe 0xa3c22d80570706 0x10cc1d584c50ce6) (w 0x104402880dd08aa 0x2c0a188d1015e 0x14c1b3838506fa 0x2e3434f80e88367)) (q (w 0x1314339828f0366 0x204c48784330756 0x2b3c06e8aad08aa 0x234400280af14fe) (w 0x14c0a1805106ce 0x1044005837d070a 0x12dc6f2405386ee 0x43341e181011296))) (q (q (w 0x65400240af80a6 0x424c02940dd9db6 0x2ab440940af815e 0x20346f6873b0d4a) (w 0x14408d80530822 0x3a640783771212 0x43741bb80ef015e 0x6561bb8149000a)) (q (w 0x6ce1bb83850009 0x1cec40982d50a81 0x14c2088a610d4a 0x1ec4048909101e) (w 0x6540d980af00d6 0x20620cac37701de 0x1a943518813155a 0x6560ca80530822)))) (q (q (q (w 0x14f41d283b90401 0x25c422841b38822 0x6cc0108bdf0772 0x1044005849d0822) (w 0x2bc0ca814300a6 0x32b484640af86fa 0x8471382d509da 0x6564e183050a82)) (q (w 0x1044698814d1756 0x150a0d9c0af00a6 0x1044005849d032a 0x13920cac0af00a6) (w 0x275c1dc845707ce 0xcf4074420199aa 0x24444ef8a6f1cee 0x14ec2448005166a))) (q (q (w 0x14c1bb84110402 0x20240d980af070a 0x43340ca80510286 0x201a029c38300a6) (w 0x14c71e40af82fa 0x8c59d811281d3 0x2aa2011c4b7097a 0x202c20880e90d4e)) (q (w 0x46440b40e980a6 0x124c5dc902f100e 0x3b9c2d889df1a6e 0x10444cd860b1d62) (w 0x1440a180570236 0x29202bc0e90292 0x104400386f52126 0x3a40a6805100a6))))) (q (q (q (q (w 0x38f2003c0570b5e 0x10440298051155a 0x32003c00701d2 0x602029c0072206) (w 0x124c29f4057817e 0x16bc3368bf281d3 0x65624187b28233 0x6ce5a3907d16c9)) (q (w 0x11ac313811504b9 0x8a62df84488403 0x1f4c4e989ff04aa 0x108412a425d8fba) (w 0x97432585b90b6e 0xba64878d3c84bb 0x74e2ee8d3303a5 0x7604d867d0039))) (q (q (w 0x11e19380470651 0x1654008812f011d 0x3ec0be89750b22 0x65c38887031326) (w 0x2bec2754011818a 0x2b1c457408f9412 0x274c178839504a2 0x16e43d886cb0ed2)) (q (w 0x26e6aa85950ba6 0x175a07dc5ad19e1 0x26444ae412f88c6 0x145463e41978a96) (w 0x9461e080df0be2 0xc160808d6514d9 0x216415783db03d9 0x1d843d28393072a)))) (q (q (w 0xc9e17c87ae83db 0x4d62ee81351a09 0xd9e17c8cad1fe5 0xb0e1b382c3064d) (w 0x29921b3c91502f9 0x36d486e437f88ce 0x165c3ee864a872f 0x165c3d8439b84e6)) (w 0xd8411d84488767 0x22a40988890876f 0x247c039870a8783 0x1f0c06f12ba)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,995415378846400626),(1,76170813119897921514856480),(2,105563720744993),(3,14698537099),(7,136903090692231),(8,1062181873515685699593299025945),(11,75264118786712700137881800),(13,1121523315909451977),(14,326709956585003488761982289980815722135566),(16,14161666199),(17,64383085321286005657092230),(18,1058472920454586482),(19,74962256293718162717466831),(20,869281600038428811),(21,23021416407076794149391889443272594995096633622642),(22,9187577556224219463794),(23,75264524642103368145567896),(24,113813212414094),(25,55616823422429918951276679),(28,19647221536763092773609498),(31,4612122900030191558685),(32,309519165923789298674753200160),(34,41875347376087046700575975576000913440),(35,1414163272303001611),(38,1058472920454709362),(39,64986883959153833083592850),(41,1058466873409659014),(43,1288112508703596558),(44,1085496717980836020),(45,9335137998015014060238),(46,9187564034427402395801),(47,9150643533480057020530),(48,1013428677173059741),(50,309512515282083774287235506198),(51,13624508557),(52,2973983),(55,10551947481160811274251),(59,16644489331),(60,126458535764150),(62,972895730905194647),(63,8006855318471955570823),(66,62265583384414002768593030),(67,9298244509318241820877),(68,9335020892325443477618),(71,626472924366146531821647741042),(72,4612167953620597694493),(76,8782565628357388804040473824280608),(77,22747340240412598083273344210952856103148692299808),(78,544757697290793403921059741836),(79,623996741871657929922768322674),(80,954879131560116373),(82,8338914727845095194738),(83,972895730905170071),(84,1098993768202395762),(87,1288116356994252822),(88,8523409193480435769459),(89,76473708761182573486997692),(91,42041886266115035863282407741787619424),(93,279805884528870633537433624608),(94,123157516910679),(99,8043465012764586795031),(100,963870386419859479),(101,240188478504301524285701414922),(102,968389382498607239),(104,517286689366230118061172669833153459150879),(106,911220587444230069240163860512),(107,41875550224943700084874300167228350496),(110,1085473073916026911),(116,990912328974418034),(119,1135012671697158205),(120,1058472921126355058),(121,75263639108311990523805835),(122,1139528917520367730),(123,65289927304997659861041304),(125,71032915243979706371031154),(126,1035947225468428422),(127,623997044324496290913711562926),(128,127008090284239),(129,1121523315238363340),(130,1121528813870309583),(131,8892389116448593272946),(132,8154442781860782784658),(133,8892389116448727556210),(134,792347518684199853932508037176),(138,1062978718636040331),(140,70730536237639808068935794),(143,1841989291702673418),(144,16173719607),(145,1058466322848080019),(146,8634067138824910782578),(147,940939013525403961419945697309),(148,1751932692720738310),(150,6369290704536166553420337533911066),(151,542281209981927381692559122446),(153,105563586494497),(154,76171514199764861501964403),(157,75264524637605818181296335),(158,8301904116411758010391),(160,76473745609623726764548210),(165,990912327095312498),(167,66499000662538279307149450),(168,10588994101595125514272),(169,8671010155020405497970),(170,123709286916303),(171,5111711971772808855189187672096916),(172,9187564043225575850098),(173,1069686582993754852333218693134),(174,8486470661086043594866),(175,1121523315909517519),(176,102266997989522),(178,71032915266509249380204658),(179,9335110967620418527346),(180,37782510941182860168790047),(181,542281213376511140662206455942),(186,27506087995559712257204246),(189,616562451916671906465533198450),(193,1040450275608043655),(194,995413179554685074),(195,75264524642104469267742834),(196,86745039536134485736423450),(199,138553901629564),(200,9298212941231439978587),(201,1139534415615697111),(202,63774194625391914270318606),(203,309514329630138465305336471566),(204,37782510941182860571664415),(205,8670983145520625279090),(206,100065758928919),(207,126456052285468),(208,69823804979453883109982376),(210,71032915284528045936205938),(211,1058470172011749515),(215,7464223873909382567510261274902572),(217,41875428490870181241535359303859560462),(219,111234457600773039487164461),(220,18943669410322057190275958781503733807),(221,222104838832168),(227,109412398870107956041179215),(228,9335174030110500823154),(230,9187537021624724111406),(231,123708950945945),(233,5111783787106089102680146289483891),(234,76473745654661374050680946),(235,19647258430245742634549270),(237,8338914710249687531634),(238,1884215),(239,2535585955985303143781221217329166),(240,8855256894083166642233),(241,1085496716772851885),(242,12987642858157554401312),(245,5801323809674264364125649811922976),(246,560805281397815644977811022260677948833824),(249,8523364149785433104498),(253,626472924366164547869290889416),(254,68010010214469245141696659),(255,53497365864918742206775310),(256,1085496716705767610),(259,240188176272882659873069162527),(262,9335174030109829619916),(265,38884462676264130927638662805811617806),(267,8006855307473550778401),(268,91584174453979592094113806),(269,8671010164365583343730),(272,6125797787819870336855373083172906),(273,71032730763038616022532234),(276,12322888955985366671374),(277,60486364449180741304786930597185806368),(278,427444833521999235499864098696168592367630),(279,710606902395427608525661249562),(280,960756330244797690802749276192),(282,18943669410329915171187442776304508942),(283,1121520566324584562),(284,19647110820264355939172366),(285,8855419053355559501905),(286,3568530334905864208099545302053484225104183310),(287,9335174030110097776754),(289,616566986015693764833307975794),(290,2810212435535938036314063761064562042285187104),(292,37782326473739374294351901),(293,86446239720617418101612566),(295,1059696320886729280101571313679),(296,72544146400065821831536775),(297,76473745668179318281838764),(300,76171182131347190535807111),(301,75264524664628514315952243),(302,34155954793723862473629710),(305,309514329630138468605683499040),(306,986406526230118547),(312,240188176272918688670088126495),(316,72846451641947976275509362),(318,616566986015761324875837718642),(320,8560329705972183736494),(321,626472924365939348094363811954),(322,18136064199188913963876374),(325,131954281685166),(326,9335174030110165229682),(329,11584848044704326213661),(330,131955757547575),(331,8523382168583667310797),(332,972895731106128019),(333,4564076983260720467581598351704078),(334,100617327632498),(335,102816350888050),(337,623955935902275888499130753056),(338,76170813119897923394715680),(340,76473745587107379774406770),(341,9298280541962477576307),(344,1116998272919207993),(345,114859759342597481028821024),(346,9187564043226246914162),(347,128150416794022560659816468),(348,8523364152535823220878),(350,8523382168583600005267),(351,136904768463029),(353,9187564043225575891120),(355,75264635322574959376261330),(356,338961116605600279790607406148592083353625),(357,4766911016672049768654339180806282),(362,1040453024387555530),(366,1860004240370647054),(371,136355616604215),(372,8670965129472042967238),(374,9335174030109896532046),(379,29319661219454987001913369),(380,1121528813870227632),(386,614089292400855664595276783768),(387,9335174029561080242357),(388,131956831862896),(389,6752269527285920596103),(393,1040455223410811022),(396,34155069282441135797829663),(400,1116998273120706712),(402,309519165923766780676683456544),(403,9187577559523090161840),(409,9335174024063186772175),(410,6973675491067398676618),(411,911200039874616583717674156079),(412,34155733450810477121011761),(413,76473745650164371560136818),(419,1139539913509404845),(420,100953275899579284265820174),(421,75264524637605817912795250),(422,2431061650217814913501919617662676736611188767),(424,38386042735230309766337391595998986354),(425,594273485620454101932923150362),(426,76171514199764863649734771),(428,86441110935733452277014553),(430,69823509831548701609443443),(432,827016490425324027076103684110),(434,616566683415326501548720767091),(435,1860004240370647062),(436,1139531664151781490),(440,100057638707223),(441,126457663111246),(447,14315182361289060737105),(453,1837521980254421017),(454,8892371096552592826482),(455,126458871070816),(459,1819554859134124081),(460,1032479775902164654429017956383),(461,279805883901577734095722766350),(462,76473745654669071705972919),(463,309512515282083774287235506190),(465,216059672625224),(471,1121528812326477993),(472,896344759624742151614636867626),(473,106690101873919229694304270),(474,15200680102428179562528),(475,6774919089568719059797132448415758),(478,69823472938063306794721394),(480,8043645209524696244251),(487,1035947225669755014),(488,10588994084000791658528),(490,1085485721589457035),(492,986406525491798130),(494,70730241089731879131857010),(496,47521746761534239977301490485610872850),(502,2292152473388800892537029227970585),(503,55616786528941771532173446),(504,9187559533578634772561),(507,11806740428032691372064),(509,12765628834200420605963),(510,7343049349592778218679346689310730),(511,9335174025712856965339),(523,827030387648830269847115128846),(525,1053957225595887754),(531,309514329630138465305336471574),(541,4206258514807447158802),(542,9298244509318241714317),(546,12322906976431257542726),(549,12322780866295170981919),(551,66498041229166870657138828),(559,123323420671523352985853984),(560,126456320385082),(564,1058469621383405766),(571,76472675644424257424441458),(574,131956429430990),(575,123159598211278),(578,72544183090809514660061227),(579,65289927079803932852248712),(581,118211795902578),(582,8302003220902327795859),(583,120410819158130),(584,117112149532786),(585,120410953375858),(587,118211661160562),(588,120410684416114),(591,981901281160478835),(593,1008911880251736097),(594,57494222539580762643956300438370402335),(595,12322785372643577421855),(596,123158188458017),(598,309519467786282299260091490318),(599,75263602214811197378969750),(602,712762),(608,8892389116998886039767),(612,1121514518809403545),(613,9187460451637516640371),(615,12986944727088460570656),(616,12322825909438941618190),(619,1139547610090717298),(627,7969961829224621981831),(633,1837521980254511180),(635,945838393240854617),(637,1139547611097399374),(638,10551803340134145040398),(645,9335110970919221928151),(651,1121520016703488160),(652,132506251927705),(655,9187451444438664429682),(657,1121523314298642585),(658,9187446934790850691186),(662,240187269024894923367306575878),(665,1085496717980688557),(668,1058466873409667279),(679,9335133493865563725938),(680,8486488680436113793171),(693,1139544861982810317),(696,9335174024612942643314),(697,1121528812863619241),(698,76473192207307015183794383),(701,1139527816330846322),(705,9298240005718076661856),(709,14508844018487257410486286),(710,963857191877664907),(711,6125540257300004097690147737665578),(715,130868618266211813188427790),(716,8855491120847081283680),(723,1053963273782313099),(726,129208120270962),(728,15436898419),(729,15705333875),(733,124836680667673518697349151),(742,75264155639667351533183090),(746,9335174030110903435477),(747,542281209391555010140188172302),(757,9187514494833447780466),(758,8486475169637500330190),(759,9150670557827942711496),(762,75264524660120517112094834),(764,1621353596187115559),(766,1121528813870252205),(768,4868350298766709493825410859974770),(771,1139547609688113266),(772,8670987641972487217325),(774,9187559539076192723097),(775,581900130225930512271197724686),(779,1058472916428152946),(782,13577366650333038387277),(783,129206643695786),(784,1950076232918024206),(791,9334975834338937225364),(795,626472924366164548418509701288),(796,1135041810433212531),(797,9335174029561348718773),(798,9298244509318241714380),(808,626472923849592661209804882034),(812,29319698112943135964528654),(813,76473745582602679024566386),(814,4612203982417885093917),(816,2398324453952106733582),(819,134705409843314),(820,134705409581170),(821,626471412618535671879138083004),(823,134155586912370),(825,134154512908402),(826,124258908258418),(828,34155733468823776454246414),(830,8855491084563197567006),(831,1040455772629491847),(832,708163969013839053447290413078),(833,139104933027954),(834,136905641074802),(835,136905640812658),(836,139104664330354),(842,9150688560678224183411),(846,42041784819369028507202486142413168672),(855,14352107383980324208694),(863,1020099166546597742856454406176),(866,626472924402976964624937893966),(867,86441553675610017862246425),(875,9187564043226247192749),(878,1878069771338743868),(881,9335137998013873062076),(887,139102986379445),(889,213856219643910),(891,105563720712225),(893,1823983689688825871),(894,224851335921670),(895,224853617901608),(896,279807093454649707523289243680),(897,3514655),(898,3547451),(899,1884319),(900,9187564045425673248975),(901,25993897478173524536410118),(902,1139531116342124698),(905,9187564043223428407410),(906,1433654),(907,34155733468823776722993184),(914,3547423),(915,747786512751789650465547075598),(916,218256548134952),(917,1121523865665069209),(919,14462787848422581518390),(920,1139547609419415666),(921,3186983),(922,11621714496409299034126),(923,13355929156955920621615),(924,3350823),(926,3219755),(927,977368534273679392),(928,4685781378257443082445601746600050),(930,3481903),(932,34155991687194967395319822),(933,708167596529302768272017711126),(934,75264487744117670493724786),(935,9298167939323516395550),(936,15053083658781287170102),(937,9335174030111171772494),(938,3383611),(939,37782879758955350617096239),(942,7674777888649368551563),(943,1062974317032202355),(948,3547457),(949,3187043),(950,75264635318065312367788238),(951,3219811),(952,218258695880776),(953,222656742391880),(954,224306009833544),(955,75264635367604908268863694),(956,24181431311140196295327758),(957,3219787),(959,2398346975798534291481),(962,8302021239695461113970),(963,12322934001327489499150),(965,3481935),(966,3514703),(968,34457559077345613054541842),(969,42041298039091981039655947453574930446),(970,1139543211641249949),(972,2842945),(973,27808651527870649867649038),(974,9335174030110903435433),(975,3514715),(982,279807093454708262015361998880),(985,27506087995559712257204238),(986,9298212975316300472413),(988,34155991687204313848209440),(989,2957607),(991,8560329705974331482318),(992,981886983817388059),(993,11807051150018298183712),(997,9187464955233519591538),(1000,1013430323218956441),(1002,12987070831177367224352),(1003,15200626059232449781792),(1004,66496823744058005826723980),(1005,8043483046405892333627),(1008,36272091640008665385730100),(1009,1139547608681250930),(1010,128657223237738),(1011,34156139261156903793066016),(1012,130868618297737561342558240),(1017,76473708761179823500034248),(1018,616567892599378012461369319538),(1019,3416445),(1020,124259646742642),(1021,19647073926784454924361742),(1022,75264155635162102235725938),(1024,3383659),(1039,1121525515335147634),(1048,73753072219680453824766066),(1056,8855419042361449373723),(1057,8670938105125499658439),(1061,68312352552513623454531698),(1068,12987016787981637378080),(1069,86871888822305),(1074,126458199785502),(1080,995409880751382726),(1083,9150639005139001606187),(1087,15436791990),(1093,1008911880251703329),(1098,8670987648569691291822),(1113,136352327688256),(1116,136353804828750),(1122,126457662562382),(1125,136354073329754),(1127,15436791923),(1128,66499000698567076326113426),(1130,16644751475),(1131,8634098644228005576842),(1132,138553901891708),(1147,131956831314032),(1154,11142342363015744405542),(1156,131954280636463),(1157,12322934001327489499206),(1159,14832836817),(1162,3383583),(1163,2629919),(1165,131955691233486),(1166,871584749913088801011032358944),(1167,10551947470165694996502),(1168,783720354011013254),(1170,8264979067335235330075),(1171,1058473471284658290),(1173,119311441690777),(1174,3383599),(1175,12986944725439260139551),(1176,8486484160886587252763),(1179,279803768724178316658479456278),(1180,2629935),(1181,1058466873409683663),(1183,74962256293718162583183475),(1184,972895730972352647),(1186,7600923336362504347663),(1188,36574175444396339576037408),(1191,623994323982922476310088769550),(1192,11806425149669892284448),(1195,75264524642109967228846253),(1196,968386083359498375),(1198,10551947470165694996494),(1199,86441775180659589822799886),(1200,16644489303),(1201,16644751542),(1202,16644882614),(1203,11142315338119512449038),(1205,842271545871089778),(1206,6490925728341436600939762757861424),(1207,1135043461982617785),(1208,118211527385238),(1209,14508844018487257410519054),(1210,10551974489564368805902),(1211,15089945594790528114737),(1212,139104596893867),(1213,2629947),(1214,1139543212648366288),(1215,1040449725315334286),(1216,1013430323420307610),(1217,1044962122311065775),(1219,1139547609016713330),(1220,19647258394216945615552526),(1221,106115288629401),(1223,69823546725036849028481158),(1225,3514721),(1226,11843246592869267939359),(1228,1058470171138973835),(1230,8634067138824708964486),(1231,3121473),(1232,120407060603014),(1233,1058466322848489614),(1235,3383643),(1236,2892123),(1237,1139534414742790297),(1238,3416379),(1239,2580767),(1240,707150362641645626),(1242,9335174025161289031864),(1243,3099395317540793450536),(1244,1013431426891784399),(1246,1040449725382910154),(1247,986406530055225478),(1248,139103322218696),(1250,986407080079966322),(1251,34154552733070276633559054),(1252,127006882013353),(1253,120407194820742),(1255,136353267761230),(1256,117660630564928),(1257,3547439),(1258,138552827887740),(1259,139103053766856),(1261,128105185640615),(1262,623997044324473749823011897524),(1263,1067469673812541582),(1264,136354475982944),(1265,213310893555784),(1266,869298644347756697),(1267,136353804664890),(1269,131956429406289),(1271,29319845722916825407553568),(1272,986407080079843475),(1273,136352328237120),(1274,136354475720800),(1276,1139547610090455154),(1277,1062978720179241074),(1278,19647258394225192422604814),(1279,3383631),(1280,309520072249192106574746091552),(1281,3416411),(1282,9298280537558256320614),(1283,72846267147486191104483442),(1284,1139547610493419634),(1285,23879015370789649801011222),(1286,123158187483167),(1287,1085494517078286505),(1288,7674777888649368551558),(1289,121510330515570),(1292,76473450461724046782029938),(1293,111225787599529898595065903),(1294,19647110820264355939139598),(1296,14508844000472858901004302),(1297,132505111175335),(1298,136354878177310),(1299,1085494517749563561),(1300,8302030246898474532978),(1301,3481969),(1302,124259109585010),(1303,1135030266030686301),(1304,9335174026810422042738),(1308,94905289007684416478355482),(1309,19647110820272602746191886),(1310,34156139369243293977493518),(1313,109416679050661412314103857),(1315,8080646800016091431062),(1316,864792845160399020),(1317,37783211921949166198521888),(1318,75263639076759851607670918),(1319,986406530055766216),(1320,1139534415279685789),(1323,1058472919313989746),(1324,1103501769634365555),(1325,32340684347767820887670790),(1326,11142315338119445266446),(1328,19647258394225192691040270),(1330,1747449987975569480),(1331,11585037196439035723823),(1332,1013430876934512797),(1333,86444948020647964447080479),(1334,1058466323519627468),(1335,132505379938511),(1336,8670960626972531286130),(1337,129207784136843),(1341,1139544862318485724),(1343,1139531116342493384),(1344,8523368657783106977930),(1345,7933045819780329840787),(1346,3481963),(1347,139104060407989),(1350,3416427),(1352,1085481323139809415),(1353,5111746643766496111482519551737903),(1355,1058466323049865370),(1356,131945757810735),(1357,131953072807985),(1358,14020088508102268911676),(1360,10551893420373096783894),(1363,1013428127551529110),(1364,986406529451376754),(1366,1040449725315760270),(1367,968390482010407111),(1368,1013431426891849943),(1370,995413729243398294),(1372,1013430325232271517),(1373,139102785249468),(1374,123709622509772),(1375,1017933926738837618),(1377,136904298930380),(1378,8597196169775274377330),(1380,4543769830269976613703121300045838),(1381,8154429270512010625174),(1383,123709890977992),(1385,136903694032953),(1386,871585958027008451779867836448),(1387,9187577558973267247304),(1388,75264524664630714949877934),(1389,76473745650166570851860680),(1390,15637487750),(1393,132506252378321),(1394,123709555318944),(1395,123709823721632),(1396,139104060383445),(1397,119310837670039),(1398,6774919089568276229852973167591478),(1399,986407080079573106),(1400,1139539913039519898),(1401,623994324019996184319509495980),(1402,1017933926604423282),(1405,1139547609419292786),(1406,118211594494102),(1407,118209782145162),(1408,1292586425544015904),(1410,120410617782426),(1411,10589358883817684066335),(1412,8043600154838469697559),(1413,127007620407462),(1414,1292566082363932698),(1415,9150422813657874776121),(1416,1121520016703504534),(1417,8634067138824709456076),(1418,9335174018562608398450),(1419,5111761499046967536049118888984608),(1420,8855450584058294812829),(1421,9298244509318241820880),(1422,8043708259925788049435),(1423,13356005721448725102666),(1424,1121528813870252208),(1425,104576031409769848825667615),(1426,1581086),(1427,9298023808194401697969),(1428,86446239720617418101612558),(1429,9187582057624823603383),(1431,1040449725517127830),(1432,12765709902292852490266),(1435,1017931725836279922),(1436,29319845736440270149648410),(1438,1139539913509396685),(1439,1139539913509298381),(1440,41875428490876228158385511650449162254),(1441,30408402863224766256237706587844902943),(1442,29319698112917294823981078),(1445,1085494518957400233),(1446,12987052816778052313120),(1447,126034464707929516676702239),(1448,8670987639222433071242),(1449,8264825958692135903289),(1454,29319845736439718850330655),(1455,1058459725509836934),(1456,9187537018878160076914),(1457,70730462468694406227099762),(1458,23879015370781403396653070),(1459,1080992017700995276),(1461,111225344855148633803726895),(1462,75264635363109005894017224),(1463,1121520017039089872),(1464,76473450466227095982366896),(1466,136901614297260),(1467,1121523315976634537),(1469,1121523315976364201),(1470,1121520564311597170),(1473,1139547609687761010),(1475,8560329705974331457736),(1476,76473745564587181741637746),(1477,96718677547955176427749399),(1478,1121530463808970968),(1479,4543735157975533664551676160458777),(1480,1139547610761887858),(1481,94904624852840169098043423),(1482,8671005660219488985293),(1484,29319698112917294823981070),(1485,1121511768218574962),(1486,616561847416868611005405929655),(1487,64987289796530653948436616),(1488,827043686533867342118183862342),(1489,614085967264501865862003212471),(1490,9298276030116244635762),(1491,8265069173412978876431),(1492,9298140911124588765262),(1493,986403780672577675),(1494,9335137998015349612658),(1495,8855364983772758269967),(1496,8707921672962785788108),(1497,1842040971433844776),(1499,76473745632143375913828466),(1501,1139544861915750605),(1502,98416425255046),(1505,1121528814205984976),(1506,96718234826095207838384153),(1508,70730683825120790760251596),(1509,8634058125577939419334),(1511,9187564043225643262066),(1512,7464550728467797728579036809797680),(1513,86871619674145),(1514,104576695564619044209549341),(1515,37782916774043986778521632),(1516,5050916748228279694518374927654944),(1517,1058470170803470504),(1518,9003029041347177382002),(1520,1085495068377948360),(1521,1058472920589369458),(1522,95665095450673),(1523,123158188490785),(1524,76171514199766513923891408),(1525,626470506182420868841535439022),(1526,70428452410749530246930570),(1527,8855365002463449587776),(1528,9187491979034468393074),(1529,1040449725516931207),(1530,9187564043226247241842),(1531,1878069771875614780),(1533,8855274878243026100282),(1536,104579868404599722252656671),(1537,9187537015030876397771),(1538,4612208486017445355549),(1539,626464158805286995980201558130),(1540,616566985831266862540575596744),(1541,1292568831210225696),(1542,1139544860908806301),(1543,9298240006267967611082),(1545,8634044614227690414194),(1546,198467486580808),(1548,106115557032093),(1549,1085491220020125856),(1550,13577366650333239771216),(1551,94905288935630121780789279),(1552,120960977551387),(1553,1022604971449958754996294475818),(1554,75264524642109967228846280),(1555,118761685434451),(1556,34155991687204313848217632),(1559,118211594018951),(1561,76171514199764863985188979),(1562,75264155639668449299849369),(1563,11584821020907001929754),(1564,136355146809450),(1565,1013428127752511641),(1566,139103053611165),(1567,1504315530608689166),(1568,1139547610761625714),(1569,12322906976431257542670),(1570,8043753311868605218931),(1572,8855301948774091194429),(1573,1121523315976626377),(1576,75264524664630714949877933),(1577,968386083359547545),(1578,76171477279255118197964914),(1580,1139534964968824946),(1581,1044962120432017577),(1582,76171514199764863985320051),(1583,1139534962686836850),(1585,1085496717980950733),(1586,7600923335263932358715),(1587,8634004010904221769771),(1588,9187537021627811831922),(1589,13577312604387119996975),(1591,75264524660127114651353202),(1592,37783396411922745173442592),(1593,8892371093253520957623),(1594,8523377665534265466995),(1596,127008761258150),(1597,9335174018015335997554),(1599,9335137998014275797193),(1600,29319845686869884500394006),(1601,9335137988668561154249),(1602,118207768879242),(1603,8117553800061971415155),(1604,1139534415481405600),(1605,1135044009322422387),(1606,981902930294153331),(1607,972895729294139506),(1608,9298244509318174605513),(1610,74962256311735308865028210),(1612,121510733349021),(1613,1040450275608092807),(1614,181974812164168),(1615,6774587278111916776881606179225670),(1616,8560329705972183711912),(1617,1139544862318362829),(1618,1121523315238314134),(1619,9187523510829668040878),(1620,1058466323184050376),(1621,1085496717980852429),(1622,136903762043084),(1623,1121523315976560841),(1624,1040450275608289415),(1625,8560329705974532849870),(1626,136903761952921),(1627,240186967199489069562191888409),(1628,9298280537015010918515),(1629,124259378307186),(1632,1139539913106604205),(1633,1121523865061171353),(1634,11806479192865622130720),(1635,990912325082046578),(1636,11806479192865622065184),(1637,9187564043226314375342),(1638,1139547610493149365),(1640,616564265785070719723181252782),(1641,623997044287575771271648575603),(1644,616566986089566322167060824244),(1646,986407080079450226),(1647,1099002568590942322),(1649,1017931727581429874),(1650,139100905865373),(1651,309514329630174497402702397472),(1652,9335174016363585175666),(1653,9298244509318174679241),(1654,1139547610493157490),(1655,130306826453197),(1660,1049459124130234482),(1661,1121520014421336178),(1662,986406526230118514),(1663,76473745654662473360932978),(1664,1139534963089514610),(1665,1139547609687883890),(1667,1044962122311327951),(1671,9335174029561080512725),(1672,8338910223695174844530),(1673,57491484122092335728539755907505143818),(1674,9335174026812368273522),(1675,1058472919582482546),(1677,986399382491603098),(1678,8302016736099458162803),(1681,1040445877025063113),(1683,1842034374364004401),(1684,10551929453568162258958),(1685,34456489031063754745643026),(1686,1017933924591100018),(1687,8302003222002040750194),(1689,9187564043225642967215),(1690,1121520566325100658),(1691,990912328974811250),(1692,9298244509318241714379),(1693,9187564043225576104141),(1694,1058460275534569670),(1695,9335174026808475754610),(1696,76171514199766512648708300),(1697,69823546729544850863652978),(1699,1013428127551463581),(1700,76473745587107379573063794),(1701,5132063720829772909830683879964879),(1702,1058473471284396146),(1704,9335174016365196017848),(1705,9298280537012527595635),(1706,34155991763778153507848224),(1707,1040455772629557383),(1709,9335106467318923386994),(1710,1121528263040491673),(1711,9150666051479267909830),(1712,12987503185538090393632),(1713,1121523315305160857),(1714,1117015867454496920),(1716,1121530463137489065),(1717,34155991763780352463994912),(1718,1117014218254172342),(1719,1445724207648178236),(1721,8302030246898272804978),(1722,1139547609419407541),(1724,126458938466486),(1726,127008157278374),(1727,9335174031760506552529),(1728,1581171),(1729,34156139369243294849949728),(1730,1121523864993980569),(1738,309514329630138468605683433504),(1740,968387732626915470),(1744,11806479192865420779552),(1745,11806479223652350337056),(1746,1747432393037717551),(1747,37781330205425513064038426),(1748,7969961830324536705174),(1749,1824007878944710662),(1750,123709890822301),(1751,1013428677374443677),(1753,11806208973589042167833),(1759,981904030141407378),(1762,120960977551507),(1768,129207784546474),(1773,1040448076048335047),(1780,1008921229322182856),(1782,19647258443765338347929626),(1790,8523413684433464967302),(1796,1040455773166624934),(1798,986403230916862106),(1801,69823804979453883109982342),(1802,76473561110659443088392348),(1805,19647258394225192691089440),(1806,1044962121573064870),(1807,128107534688406),(1815,8707921672960638042284),(1816,1121528813870399654),(1817,1013428677307007133),(1821,1753143),(1822,1753270),(1823,113260301246479),(1824,109412682375302),(1825,1491031),(1827,7600896314770914394139),(1828,8855274911783164182555),(1829,12987070831177165439005),(1832,119861130215514),(1835,995415378779332754),(1836,65289410570967669760229511),(1837,1139539913509134509),(1838,1139539913509036205),(1840,1085495068646342832),(1842,1139543212648366256),(1843,111234162421339913628229664),(1853,1058466873409249419),(1856,12987016787981905813536),(1859,9298244509318174744777),(1860,1121528814205984944),(1862,1085491220020134100),(1864,1139547610761887925),(1866,12765628834750780792858),(1869,9187460452737296728210),(1872,41875732783973988844894913459260096719),(1876,8892398125847945208020),(1886,114910240514182),(1888,8892344068353730928655),(1889,8634058125027780444298),(1890,623997044324487282064853745838),(1894,8855364996965891448886),(1896,1013428127618662560),(1898,7600878300365559554063),(1899,1008925627905581208),(1900,1581110),(1901,123158188507169),(1902,126456320155706),(1903,1121530463808970936),(1904,5111761502069282085085689812615227),(1905,9150666051479267508390),(1910,614085967264501865862003089479),(1914,1013431426757615773),(1917,1058466323049701515),(1919,1044962121572728967),(1920,136903225057464),(1928,75264524642109965081100456),(1935,123155906756641),(1936,225322920576877649162462814222),(1946,11806425149670160719904),(1947,11806208974138932191257),(1948,1621361843598065703),(1951,23878388113937700028153887),(1955,1824026575072108616),(1956,11806461196059701379097),(1958,1837537373954220104),(1959,37783138180027561815023688),(1964,1139539912234213546),(1965,1085496716705767594),(1966,1085496717511073962),(1973,1121520016233332893),(1975,1013430876934668495),(1980,1121528814205984849),(1982,1139543212782420168),(1986,950361788171845811),(2003,86441553765684210439553055),(2005,14206428078128464511811598),(2007,138553095626845),(2013,1121528813870096557),(2015,131947905556559),(2017,102816485367922),(2021,100065759207481),(2022,86441406191725022686732313),(2025,9335110971468507898056),(2029,104576695564622343550132250),(2037,8043708243427744768027),(2039,2031830),(2040,136351656935452),(2041,1121528813870317752),(2043,981886983952621703),(2045,102260688543771),(2049,8265123235304366096417),(2052,8855491110951476633678),(2054,1121530463137374361),(2057,616566986052654815771499258056),(2058,1040430481513177223),(2061,9335174030110903369933),(2065,1491059),(2066,309517351944682983435171766286),(2068,3579078221848289452046),(2069,136354073067610),(2071,123155906789409),(2074,747786513489713412628992614414),(2075,8855491099955487432747),(2076,138555109589116),(2078,7600896314764337471503),(2079,128658296430698),(2081,2031671),(2082,2031798),(2083,136351925583930),(2084,126458468679770),(2089,136355549462640),(2090,126456052252696),(2092,1116976276310319127),(2096,9298275989428407902297),(2098,9298086840441269624910),(2103,136355549724784),(2105,940910601039015841510602686524),(2109,8523413693781259894935),(2110,9298140900131283918875),(2113,119850727104539),(2115,10552519497137359413270),(2119,1058470170803527819),(2120,2031731),(2121,1884275),(2123,9298212957725321977899),(2129,596757829619378413292138127536),(2130,596756922740577786780485795998),(2133,1884281),(2136,1040455771018895529),(2137,117658348314654),(2139,1753191),(2140,1884374),(2145,131956832125040),(2150,1753203),(2158,1499182),(2159,1581102),(2160,557138306461838825513752363142),(2164,777488611213829415970521333810),(2171,981871590654828571),(2174,18943669410329915909079727572120764447),(2178,76171182131347190535807123),(2183,1499200),(2184,83571004416057),(2189,37783396411922745173434400),(2191,9262120979),(2195,11806713413031996907552),(2197,7084401006901038776476),(2199,97019654687312215718232095),(2204,9187491979034602627275),(2205,8670956116774760267930),(2210,1139534415280079048),(2214,65289853522512868277403784),(2217,8560329700476840362167),(2218,8560329700476840386743),(2219,8892371093803612315831),(2223,1531950),(2224,70730683838633239379574991),(2228,85772108046369),(2229,7637672709877644050571),(2234,100059920670745),(2235,75264524642109967430238414),(2237,1013430876934234265),(2239,1013428676837245085),(2242,1302574),(2245,1414215499172503602),(2248,72543851184603352083792032),(2249,534854175943384603354314457224),(2253,12765561280206010277919),(2262,126456723587136),(2265,1491065),(2266,126458468417626),(2281,1884353),(2298,1884342)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfa60ec83c90ba1 0x32821f9c5070a3d 0x323476844118b5a 0x35cc6d685770aca) (w 0x3c7c42d8d47031a 0x1434821441d86f6 0x3c7c20e85a10843 0xddc405818d06f6)) (q (w 0xa6014800c883b 0x58415081bf21c1 0x131c509837706ea 0x34bc0aa80d901be) (w 0x143c2d285a11452 0x5860c6841d1b02 0x13a2212c2091011 0x2bea214d193229a))) (q (q (w 0x484406444d8a2a 0xa2239c80b08b3 0xdd4239402981b2 0x7040df83770512) (w 0x584817835f0742 0xde40c6841d0622 0x262c01981c2837f 0xa420e403381be)) (q (w 0x40ba014c161205e 0xdd47fb428993ca 0x43c0fc83a08623 0x390454141f9862e) (w 0x7e40e18063173e 0xc44014800d0156 0x6340b881770096 0x6fc0b0902f083a)))) (q (q (q (w 0x2ae28a90428097 0x3064089c3170226 0xcc01483771016 0x584817804b06c6) (w 0x12e0c6841d037e 0x346a0fcc9a1205d 0xdc0fc844f00ce 0xa414483ef021e)) (q (w 0x10740c683630066 0x12c0df8161205e 0x7c52383aa806f 0x18c4958111006a) (w 0x5dc0fc80df0066 0x634025803702e2 0x6fc0b0902f083a 0x144c06f8e58806b))) (q (q (w 0x12e1f284ec806f 0x144c01b80290222 0x40bc20e818d1932 0x12a01ac03502c2) (w 0x44c01d40378a26 0xddc405818d006e 0x410a01bc029083a 0xdc087803b8636)) (q (w 0xddc405818d0052 0xc440b64029883a 0xcc1b180350482 0x584817818d037e) (w 0xe8201ac41d0052 0xcc1b180350076 0xddc405818d0052 0x6fc0b0902f083a))))) (q (q (q (q (w 0xce1bb91b28053 0x45c276801f15b9 0xc6c661804f003f 0xa405a818d0a2a) (w 0xa60b0902f083a 0x208201ac40b1a35 0xa601480338066 0xa201bc4970151)) (q (w 0xe14811402986f6 0x202c1e481dc8077 0x12c05584ec8097 0x12e07383851016) (w 0x12a2027c7e31959 0xa41c2880b0842 0x12e3838c9b0096 0x3b6a031c0291db5))) (q (q (w 0x12c014818d0b4a 0x12c01486f680cf 0x12c01482168153 0x12c01486f700ce) (w 0x14287917e80cf 0xa40c686f71db6 0x2ae03383eb0096 0x15946d6810909cd)) (q (w 0x2405c81550b42 0x143c06f811100ce 0x10a4055818d0152 0x63405480df0a1e) (w 0x12c76d80ab0012 0x19e006804b8052 0x15940c6850f0b41 0x2a601486f700c6)))) (q (q (q (w 0x12055c0290009 0x992054c0290152 0x272a05ac0e3028e 0x2d403340df8096) (w 0x13b470685a480cf 0x36c287818b00aa 0x203c0c6806722d2 0x63406f89810052)) (q (w 0xe148118cfc80cf 0x19c01484a901b6 0x12c05489cb0152 0x2a60148be680cf) (w 0x1f6205ac4f10201 0x4e48b540df826e 0x16cc174892a81c7 0x384c08083c3092e))) (q (q (w 0xb343558819165e 0x3401484a90096 0xe1c07183851016 0x12a406d804b031a) (w 0x4dc04240e78052 0x12c006804b031a 0x21601484a901b6 0xee073803b0001)) (q (w 0x70c353844d2085 0xe14405824706de 0x1240b78173058a 0xa425480db0316) (w 0x21409c80670076 0x410a073c0a9031a 0x11f41c2880b051a 0x12402a80e7087e)))))) (q (q (q (q (q (w 0x36c0c681390316 0xec04280290952 0x772084c0670152 0x202c59390431d12) (w 0x5bc0b982c5070a 0x154073843f08fa 0x63409c818b0092 0x21401484a901b6)) (q (w 0x43e03380a90076 0x42452c84c90d29 0x10fc23e810f1946 0xb1402a800b01ce) (w 0x62c024816f02e6 0xec01484a901b6 0x634042813900ce 0xefc0ee40e78152))) (q (q (w 0x2e407383ab18a6 0x62c405804902de 0x6340428139070a 0xec01484a901b6) (w 0xeaa024c0670152 0x314c27483b90046 0x24ac06d804b031a 0x10dc4de81dc8047)) (q (w 0x8c00680df0862 0x12407183851016 0x2a425480db0076 0x19c0258029031a) (w 0x6342108ae48047 0xee1c2880b0046 0x16840008c8d1b59 0x30ea024cabd1c66)))) (q (q (q (w 0x12409980db1596 0x63455e85a10052 0x19c0c6803b1da2 0xa440740238046) (w 0x121c0fe8ebc8077 0x143c025818d01b2 0x1a9c00085a0810b 0x1bdc2878067031a)) (q (w 0x201a054c0290046 0x20342228789169e 0x120c24f80f11036 0x13b427483ad079a) (w 0x2a440580e112e2 0x143c04285191236 0x1bdc00288151022 0x8c033804b0052))) (q (q (w 0x1454303404b88b6 0x8c0258eda80cf 0x8c031404b8052 0x2a63428672810b) (w 0x73c00240b98916 0x8c01480d98dee 0x2a9a025c0850096 0x143c2d2407d80fa)) (q (w 0xa40c686f71db6 0x30d2011c04b0046 0x2ae40244029861e 0x143c2d28ae50156) (w 0x18c011818d17a6 0x124768403b8076 0x8c1c0803a8093 0xee3158b908047))))) (q (q (q (q (w 0x350a025c5450b4d 0x18e65687fd074e 0x21630383ff1411 0x1dca055c3410725) (w 0x164426783970966 0x1e946d9839501f2 0x16a06dc7610e1e 0x15142c840df8b5a)) (q (w 0x39e1b481c281c7 0x5e45a084d50365 0x4262478d3481f3 0x2e62087c92511b5) (w 0x369c47741118236 0x1ed45ae4113821e 0x15345ae411791be 0x278445088e310ae))) (q (q (w 0xd9a099c8130d3e 0xf2a09bc761017e 0x136432c4139874a 0x121412a414789a6) (w 0x8bc535416184ae 0x23b445088570a9a 0x1a6c459807711c6 0x5b63e081790946)) (q (w 0x8ba0b7c2e70e29 0x8b442988e90a9a 0x26b43e08213101e 0x2ca439087450e3a) (w 0x2f6a0b8c1790946 0x120c5a583f500be 0x28bc25283510a62 0x13401280df013e)))) (q (q (q (w 0x1f042da81710b5a 0x2ca438e8a031012 0xe4a02fc1790946 0xa9c2ad8773072e) (w 0x2d342ab83430526 0x2204426810d045e 0x236c44b88a911c6 0x26b43b087a500be)) (q (w 0x1d4594871d122a 0x4cc173816f1012 0x1f040bc84a30882 0x2dc4507405f82da) (w 0x1e540e1827f0bc2 0x11041c18d6d06d2 0x27d42a58c70813f 0x27cc4469039068a))) (q (q (w 0x27c4068383021b 0x27e173909100be 0x1e242cb8a8d1485 0x316c1d6844b0f1e) (w 0x70c5a585e10b52 0x41fc83690f2a 0xf0409889e7113a 0x37c404807500be)) (q (w 0x5e484883890882 0xeb45134133813e 0x1e545b2845b0386 0x41fc8c4306d2) (w 0x110406f89e7113a 0x5b60bf87210f16 0x5b40b7d0fd1035 0x11042da80df0266))))))) (q (q (q (q (q (q (w 0x1d4173909100be 0xd32099c09f1012 0x411c451804d01c2 0x226444888a113ce) (w 0x22d4256890682db 0x20fc18180da82e3 0x1e945a684ad20c2 0x22dc28187d481b7)) (q (w 0x2fc07080db105a 0x5c434f8813009a 0x38488840db8f4a 0x23b4477804d073e) (w 0x43406d88ab13c2 0x36e03a844102da 0x43644c8fdb1139 0x22bc47e87b52235))) (q (q (w 0x91408690fd11d2 0x1c7448a8a0301b6 0x1d40998ffb02fe 0x5e4173809f1012) (w 0x27e84884410b6a 0x27c06dc17901b9 0x194c19e81fe813f 0x3d2441941338dda)) (q (w 0x15ec0448769067a 0x18c439b83ab0f92 0x16a41df81330c22 0x17845a5807518b6) (w 0x237c0e188090412 0x37c1b487950706 0x3d22044c4410002 0x1d2c41989150ec2)))) (q (q (q (w 0xcaa06fc0bf01c2 0x1d2c52e80190252 0x1d8448a892d0eaa 0x2d344f189b71b46) (w 0x9bc13680990f62 0x13446f820914c2 0xe0c404807501be 0xd1463885550ab2)) (q (w 0xb9c815808911ca 0x238c44b84411196 0x27c46d90031152 0x660bc805f2122) (w 0xe0c2ce8beb1579 0x202202fcc1b1432 0xb9c406871502de 0x6484880f10b6a))) (q (q (w 0x6640a817901ba 0x2fc069804d1025 0x2664c9824e8113 0x39a00cc0191021) (w 0xcf404c409f8f2a 0x116c55d8ac90b2a 0x178462d4099917a 0x4ce5f58bc881bf)) (q (w 0x2aec603824715d1 0x4cc0b6c46b14de 0x320c1c1838d020e 0x37e1e180df0202) (w 0x3fba099c8711795 0x37e848801901be 0x5b422b82612145 0xe346418107141e))))) (q (q (q (q (w 0xe244b181010786 0x424400c80df02f2 0x212c68b81c281bf 0x5b62d6800b0826) (w 0xeac1dd85df124d 0x5b4006829d145a 0x355c6558be30202 0x2e8a0b6c5ad1696)) (q (w 0xea41fa806b032a 0x2f244de8457074a 0x2d1440b416f8786 0x29bc2458b2f017e) (w 0x13c4098816f08b6 0x46417741718202 0xa1c0408aff0642 0x428c3ae88d71392))) (q (q (w 0x11c418990a50a1e 0x7cc1e1810102da 0x5b40bc838302e2 0x3fbc40690910032) (w 0x120c6428b2e8233 0x101c1fa806b0f66 0x2f244de84571aca 0x23ba0b6c3c30202)) (q (w 0x2cbc05f8b4500ca 0x29bc495848b0562 0x13c40b6845b08d6 0x1960988101020e) (w 0x1ac158826b0471 0x11c4189850f2146 0x4c4080810700ca 0x37c848904713e6)))) (q (q (q (w 0x258a00cc1190032 0x37440a80190232 0x252486e401982f2 0x207206fc46300cb) (w 0x1ac5cc41198032 0x2ab42098afe82db 0x11a42d9417192fe 0x4041e1893f157a)) (q (w 0x8c46a418b91aa 0x228406f8898832b 0x7b432541b39126 0x13cc3a841bf88c6) (w 0xd0419f81bf1a4e 0x1524515876107ee 0x32045a28721122a 0x4c416685b5123e))) (q (q (w 0x16d45a141cf88c6 0x1d486e41ed859a 0x7f6409814703f3 0x2fc0f688fd009a) (w 0x231c4768463039e 0x7fc06f881683ff 0x1dd206fc8110366 0x13fc35f81d712ee)) (q (w 0x24542a385490d76 0x4c448f8c81168a 0x2d3404b843a8367 0x280c3d28b2310b2) (w 0xada04bc71d122a 0x349c485833f0f16 0x1dd41d68095011a 0x13fc2768c2907c2)))))) (q (q (q (q (q (w 0x1adc35986bb0a06 0x6cc05f86a109e2 0x118c10385490a8e 0x269c60084ee811b) (w 0x216438b87a5075a 0x81c2a48097011a 0x2fc026888707f2 0x118c41086a10366)) (q (w 0x273c4b18961208e 0x192046c0df13ea 0x238c46d902b0476 0x4648488019011a) (w 0x20e44d5885280cb 0xc0c1a1909708b6 0x23f46648f2101aa 0x9cc03a89511e6a))) (q (q (w 0x1d841c1880921fa 0x16d439089151456 0x424403280f10232 0x2034535880d059a) (w 0x19682288151022 0x2d1403580bf1b31 0x5bc404845b046a 0x357c2d688fb0706)) (q (w 0x23ac08083c309e2 0x16d444f884120de 0x18444fd408d859a 0xcfc2c781af0406) (w 0x1d841fb89510682 0x1c8448a8a2b0e8a 0x25e13982cd0b6a 0x1a7c40980270201)))) (q (q (q (w 0x424400c85ad1042 0x176405d402780ca 0x252440b40d588ce 0xe0c0b7880908b6) (w 0x9c410869f1026 0x424400c808d101a 0x8d4404402780ca 0x23ec189838300d6)) (q (w 0xb342da889f20de 0x2fc300408d81e2 0x271c1398a1d038a 0x143c0358809161e) (w 0x279c08083130706 0x9cc181823881bf 0x143c03588091006 0x204c08083130706))) (q (q (w 0x37c09888210d3e 0x424400c8027011a 0x203c822881500ca 0x640118fee8033) (w 0x9e01189628033 0x19622e85590b25 0x1bfc046c38b08bd 0x346a06fc06505f6)) (q (w 0x6fa08cce7b0596 0x1e3c3c3416f8fa6 0x9cc307859707ea 0x640858fee8367) (w 0x118c0d941bfa122 0x350a0d9c0751202 0x1a7c40941d798b2 0x2cf45f181d703ff))))) (q (q (q (q (w 0x31520ebc0190b5a 0x7fc2d6849319c6 0xe0c40481b303ae 0x6fc84885ad0032) (w 0x1d84055816e8367 0x5be05289628157 0x42442d680190366 0x6408589e08367)) (q (w 0x28720dfc1b32122 0x13405f80e116a6 0x202403a827313c2 0x27d447588ed0706) (w 0x6ce84881b3037e 0x6fe00c810b1171 0x2ef46a68a7319f1 0x1340128abf05d6))) (q (q (w 0x27ac4a441d78b5a 0xe0c40488bd118e 0x42440d981bf1186 0x4420d9c1b3139e) (w 0x144c89d806b08b6 0xf0c0b889bd09e2 0x235420783050202 0x4460d9801911da)) (q (w 0x4420b6c45b02d9 0x220a088c0770d36 0x185c54b41718d4e 0x225433f800d0932) (w 0x6cc00381110b5a 0x14ea088c80f0032 0x455c5678e8d0912 0x1d7c0f1821e8367)))) (q (q (q (w 0x3aa45718c631eba 0x13042828abd0a82 0x6ce1c181b31562 0x105455e89f11501) (w 0x4dc1fb41bf8812 0x215c07784ed023a 0x2b3c2b28563077e 0x13f209bc8a10032)) (q (w 0xfdc03a8761122a 0x215c1c183431012 0x32c400681371cf6 0x6408888a113e2) (w 0x1d8403a82dc826f 0xd141c183f71012 0x142c2a089070236 0x6cc48081371562))) (q (q (w 0x44446388a1037e 0x1dc46a869b0032 0x71413589fc80ef 0x177c63c80ef1cc2) (w 0x4de567855f0aca 0x46c29d83f50ef1 0x167c57a848f08b6 0x16b403a81371d1a)) (q (w 0xe0c4048811175a 0x44403b81d704f2 0x2d9c3df41378032 0x158c59e8be30b3e) (w 0x31520d9c1d70b5a 0x16b42af8c0f030a 0xac0de8e2e830b 0x76452b8c791dc6)))))))) (q (q (q (q (q (q (q (w 0x75c5a8800d0812 0xae1c185ad1a5a 0x4dc0d98185034e 0x6408881d71a5a) (w 0x3ea09bc0770b5a 0x16b457a848f0c2e 0x16b409b816e830b 0x348a03bc01900ee)) (q (w 0x325209bcacf1372 0x11b41e384710316 0x103c09b853900a6 0x203c00c811100ee) (w 0x1da088ca0d00ef 0x6cc015416f832a 0x159473d80db004e 0x5e403b8111000a))) (q (q (w 0x552013c16f0032 0x9c49d8539091e 0x444002856502de 0x9e03b801902f2) (w 0x50c29f8035149d 0xd602a80828057 0x355c00382bd0019 0x494776879280ef)) (q (w 0x31cc40489d700ea 0x4b2041c4930706 0x4741a184fd135e 0x2bfc59741119142) (w 0x3fbc096c0070926 0x62e217865482df 0x16442a28d371626 0x1d843d283910d76)))) (q (q (q (w 0x262448a845b04d6 0x202403a8aa10bae 0x9c04180ef0706 0x6484884931042) (w 0xa141c18424832b 0x6544608e4718ca 0x656406802702f2 0xfd43d280e31a6d)) (q (w 0x1d40bf8b65122a 0x208427b83831012 0x13bc1d68cfd0236 0x642498195017e) (w 0x188c39b40e3a122 0x1f3472585ab083e 0x2a144c9876b1256 0x9b46d2882f0e52))) (q (q (w 0xc0c17e87590eb6 0xe41958ded0602 0x31941c188090412 0x46c07188c11092) (w 0x2fc5778cfd09ee 0x208401385b5032a 0x642498641101a 0x331c4ce4039a122)) (q (w 0x13c45808aa081c7 0x15b457e8d43017e 0x38c2a28c990ad2 0x23220cac49317e6) (w 0x3a438685452236 0xe0c40481951342 0x203441080270072 0x424400c849317e6))))) (q (q (q (q (w 0x2e9c39a8a388073 0x213c08e83831012 0x7147d5419582f2 0xefc57e85cf017e) (w 0x32645d382090bbe 0x6541c180e31012 0x23a445e808311de 0x5e42498bf30072)) (q (w 0x20348488019004e 0x175a01cc82103fe 0x37b2041c0751f7e 0x230c104819584e6) (w 0x20c4608e4718ca 0x15bc07141a782f2 0x2fcc0d381b38926 0xe0c40481ff0926))) (q (q (w 0x23220dfc0270032 0x1fdc5509073068a 0x24743d887a70e4a 0x326457e80bf01c2) (w 0x2fcc0d380e30a8a 0x202434f88130926 0x6401381bf0706 0xe440688212122)) (q (w 0x2fc08d8cfc834f 0x9cc2c5897313c2 0x43740bc8ba70412 0xe40d388e911d6) (w 0x42440138019101a 0x60201cc1791db6 0xe48d940cf819e 0x33f440940399042)))) (q (q (q (w 0x6409681fe834f 0x46cc84888210072 0x149a01cc80f1042 0x27c28c81d11afa) (w 0x1a7c03a811110ae 0x17c74688131172 0x20240138563024a 0x6484880390706)) (q (w 0x2e945f68d3880bf 0x27e2498d370b4e 0x1d428c811110ad 0x204c45c85270d3e) (w 0x2b3c5718e8d013e 0x202402f8e8716c6 0x424401c80270706 0xc84177405f8032))) (q (q (w 0xcd41b680e507ba 0x2a1c376850f11a2 0x169c677859f0366 0x11dc0748b1317e6) (w 0x1f4204fc5630926 0x25cc42b90590236 0x9cc43b81110b16 0x22e4837869f00ea)) (q (w 0xe0c404809f1026 0x648488039004e 0x350a02fc05f02f2 0x27e2af85611562) (w 0xdc1ee896f05dd 0x38c4688aff053a 0x27c09280e90b4e 0x17c7f7849317e6)))))) (q (q (q (q (q (w 0x648488039004e 0x106a01bd10f02f2 0x16844c08c870286 0x5e400285650b46) (w 0x63401c80270032 0x70a02fc0370046 0x1bb41b581630616 0x149c0a18435001a)) (q (w 0x29441b489810756 0x8c0c68c8915ce 0x38e0028565198e 0x9cc22d8e3f129d) (w 0x20240c6881d0b46 0x49407180db0706 0xdc02f80050aca 0x9c0bc80190072))) (q (q (w 0x1dc46a4037a21e 0xdc01385b30032 0x411401b801902de 0x1fdc0688c1e8033) (w 0x1d843b18755134e 0x1c0064027868a 0xe4201bd10504b2 0x3bd403e40399ade)) (q (w 0x34c0d3405f9b5a 0x31646a540d1817e 0x6485540db8b5e 0x33400640199042) (w 0x189463f85ee819b 0x1c24980cc81c7 0x2a443f940cd9a5a 0x446337800d0d12)))) (q (q (q (w 0x4b6480812f11d9 0x34aa0b1c9171e69 0x151436d4095812a 0x19cc2d786770336) (w 0x1fdc194828f157e 0x115a0b7c493135a 0x36a20cdc4551086 0xe643b141a79256)) (q (w 0x14fc2b288468367 0x3fca08ec11b023a 0x189c65681d31492 0x6fe2fe8b211786) (w 0x80c4048e3f14c1 0x1b8c30f825b067a 0x323423c826b1bd2 0x189402d897d1cca))) (q (q (w 0x74e664880c80b7 0x208c0f287b10ed2 0x322c23c82f904d6 0x204c02d81bf08b6) (w 0x642ee81790d4a 0x32b42ea83aa80b7 0x27410c825483af 0x361440481b51c7e)) (q (w 0x70c6288fbb04f6 0x10dc13581ef1d22 0xbe480d86310866 0x5e462581d70752) (w 0x6471881c50bba 0x3fcc6998a4883af 0x1efc4ab91771642 0x97c14341e38bba))))) (q (q (q (q (w 0x7fe2fe8b211446 0xb8414381c11aa5 0xbe440581ef04be 0x75c0ff84790d4e) (w 0x38c42ee81e31896 0x16e00c805b0b66 0x28bc07789ef1525 0x2f8c66c8bb083af)) (q (w 0x78e40f85ad00b2 0x7dc6be8be1180d 0x17f4590901b03fe 0x7de2ee8ced1412) (w 0x11fc6bf83e71ef9 0x17743418a0903ee 0x61e2b9818683ef 0x1d8c51780ef0db9))) (q (q (w 0xbc4160896d02ee 0x5de34382bf0d96 0x2741d781d71011 0x6d40bb89dd0386) (w 0x9ac21e8be90bfa 0xea45e186111642 0x17740fb81e30c7a 0x1b2a04ec18709e2)) (q (w 0xe220bbc687062a 0x30940ebc66905de 0x27240f78edf15d6 0x5dc0e1831d075e) (w 0x61c411809d0a2a 0x5e42fe8c911642 0x640fb81e30bba 0x1d9c4c981e4813b)))) (q (q (q (w 0xbc40ac826b072a 0x264c56a41779fe6 0xe541c48767061e 0x3fcc178826b1a66) (w 0x2c2c1708e4283cb 0x204c0f282f908f2 0x205c0fb8ff302ee 0x16c0bc809d08b6)) (q (w 0x9ac0e941778032 0xeac3d882f90ed2 0x13c46758823125e 0x116c23f881702ee) (w 0x16c0f181f7013a 0xe0c811405b8032 0x5c20bbc28b013b 0x12e455a80bf1902))) (q (q (w 0x44ac3748e150c56 0x5c62a28c3d0f82 0x5c60b886ef0385 0x9a430582510069) (w 0x844316831f0b86 0xe0c0b881c11cba 0x178c02d89eb02f2 0x8e201ac0190bca)) (q (w 0x2a6c71f87b91082 0x1b3417880351012 0x16c0bb89eb02f2 0x70a01ac0190ba6) (w 0x1704302842d068e 0x1a3c1d58c450c56 0x17942f180350d22 0x18ba01ad0cd0032))))))) (q (q (q (q (q (q (w 0x13a408d87c10142 0x2dd46ae82e30472 0x202454d83891c7e 0x5e463a83ab013a) (w 0x1a4436882f100b6 0x6401a86c90d1e 0x129c81a4035a19a 0x1f743e989d313fe)) (q (w 0x202454d8e3f0c96 0xeb4353880b0706 0x1a3c2e98179188a 0x2a6a050c0190d9a) (w 0x2841788c29013a 0x20742e986a51026 0x6459590228143 0x28436886c90b66))) (q (q (w 0x6402d89eb006a 0x1ec44978816806b 0x202454d8e3f0b2e 0x16c04e89eb02f2) (w 0x2c5a01ac03509e2 0xd404e805b1536 0x1bcc5328590806b 0x264c48f80c10a5a)) (q (w 0x1d9c0368071122a 0x2c7441782390ec2 0x119c13989511126 0x2e6204ec17908c6) (w 0x2860bc8841175e 0x47c2c787cf0455 0x40f403a806d105e 0x31ac15782330b2e)))) (q (q (q (w 0x28413989511e6a 0x28ac3a58cad083e 0x1eac3b489d30e4a 0x13c40bc892f0f62) (w 0x44bc40440a18a2a 0x23ac1a2838307ee 0x226445e88db11de 0x5de13b839482e3)) (q (w 0x224a0cbc1f9032d 0xbc436541d397f6 0xcf46c1809d0ba6 0x340c30888090a2a) (w 0x45db83830c0e 0x212204ec4650d06 0x15142a68b8301ce 0x27440980e796ba))) (q (q (w 0x8ec0e9881d08c6 0x3e9a04ec6831ad2 0x340c404833d02c6 0x23a20b1c0010706) (w 0x23ac7d390fd012e 0x16d444c88bd11b6 0x15146814097859a 0x21143d88ce50b26)) (q (w 0x40f413990290b2e 0x7960bc8897113e 0x2e64409878b09a1 0x3e9c03a81630e42) (w 0x58e09883831012 0x28600080a10c0d 0x1a0c6b4816301cd 0x24540a38aa081cf))))) (q (q (q (q (w 0x39c45d80ab00ea 0x207413980a11026 0x202404b809d03ca 0x1ac41668d690706) (w 0x20ea04bc6830b6a 0x181c27885150592 0x20ba04ec2950002 0x340c28a833d0efe)) (q (w 0x118c71d80010c0e 0x8ec0e98131013a 0x4033409d9d9a 0x1dfc41a8e3b00cf) (w 0x43c44180b7067a 0x443e340a19a2a 0x13c42d485f705ea 0x181c32886111056))) (q (q (w 0x21e40008bb700ce 0x38ec44b889307f2 0x1d4205bc879113a 0xb4c11282a70dfe) (w 0xe44195832903d2 0x1ec43b487050726 0x13c419e892f168a 0x133400086071a06)) (q (w 0x27fc57640e78d62 0x2d1435687a509b2 0x151430384f1125e 0x4c4073881316ba) (w 0x265479b40b7816e 0x340c41984f1067a 0x394400080670c0e 0x28404e80b71102)))) (q (q (q (w 0x25e2da80971a2a 0xe0c4048baf0959 0xfda04ec1791206 0x118c46483450366) (w 0x28611d81d3013a 0x35ac40485d31305 0x227469382210b5a 0x71c159834f041e)) (q (w 0x20043fb83f700de 0x16ac3b489d30e4a 0x1cf43d887a50f4e 0x1cbc3a885930ede) (w 0x224c44f854b096a 0x6435881791146 0x299205bc2cd0b6a 0x2d14640883f0a02))) (q (q (w 0x4c405f80e1084e 0x7b40cb88fe81c3 0x16d435780e1009a 0x3652070c4cd059a) (w 0x73a073c38317ca 0x39c46480e103fa 0x6435880b7013a 0xf6c60e8ba0813b)) (q (w 0x2de3bd83a307a6 0x1cc4f1812902f9 0x1cbc0ad84f509a6 0x164c0328555016e) (w 0x27fc5158993125e 0x1d943b38769122a 0x23841a283f70ec2 0x27444b88bb11ca)))))) (q (q (q (q (q (w 0x1ac416681710142 0x16c01a80970b6a 0x1e64662409d8032 0x247c22182d31662) (w 0x118c481818912be 0x267c66240a18262 0x247c04482d320e6 0x23241a281310312)) (q (w 0x8ec0e980a11752 0xbcc0bb40a19d9a 0x6ec0db8230816f 0xacc6d586f30f7a) (w 0x1cc06740e18256 0x4340448c8080e7 0x1bc05b807301c2 0x1c944d38a2b0fee))) (q (q (w 0x1e943d587a70ed2 0x21e42a585930f62 0x16d44518893113e 0x98c169842680df) (w 0x1ac4037880b1046 0xd440a80970142 0x1be04e801900b6 0x307a039c189123d)) (q (w 0xb4c16b8cc512f6 0x43c477888300e6 0x274037889911b6 0x6402d8035012e) (w 0x29ec2d782a8806b 0x3b745ae85450c0e 0x208c34181d51026 0x13c4613919a80b7)))) (q (q (q (w 0x247c3ea879f017e 0x202438e87a7049e 0x4c41c184ad0732 0x5a4409854b068a) (w 0xd4849880d00b6 0x149202dc8150032 0x195432b86270bce 0x27f43c7822880df)) (q (w 0x572039c0750b2e 0x55c3e0409781ca 0x9cc055409d8236 0x3e9c48a86a311ee) (w 0x231423086b121ba 0x28602d8019006a 0xd405086a311b9 0x1c941a481808143))) (q (q (w 0x2de3d289ff0f62 0x5e481e827304b9 0x181a067c89f1126 0x240c070c03b195a) (w 0x9cc12e80aa81cf 0x245425680e708c6 0x39e3588fa700ea 0x4361a281b31991)) (q (w 0x230c13980e11192 0x41c1880901ce 0x4a60b488d881cf 0x2024278869d2185) (w 0x4a434183830c0e 0x22fa095cb5d0a8a 0x39c409812b0d52 0x16c01a8019101a))))) (q (q (q (q (w 0x33c86e40e78142 0x23c2067c89b03a6 0x5841b085bf21fa 0x1d439087450f16) (w 0xb341c188091f4e 0x25460f412b819e 0x1c943828cc5123e 0x1ffc13b82750ed2)) (q (w 0xd148048a9d17ae 0x230446188c91752 0x360c2e98cec812b 0x184419e830d1012) (w 0x2edc6818b150706 0x409588c3012a 0x33c2d78b7d059a 0x4ae1548606812b))) (q (q (w 0x204c5ae85450252 0x39c2d780cf012a 0x28402d8019006a 0x47d202dc817102a) (w 0x317202dc05b006a 0xd5204acc330a22 0x25429f85411806 0x33e0ec8efe8143)) (q (w 0x275c3c984dd1995 0x34e2073cc4b075a 0x4a62eb853b08b6 0x51e2ee8ccb09ba) (w 0xc9c656863909d1 0x2540a3415785f2 0x16cc2e4898301ce 0x35a40e141478bba)))) (q (q (q (w 0x5763898683047e 0x175c0b1c6671719 0x2c6c22d87bf121e 0x116c2eb41718bba) (w 0x5de5c681870cce 0x24bc1d684f122a5 0x65e3c787b1094e 0x65c3b489d30479)) (q (w 0x39944be826b08b6 0xe0c40480750c4a 0x16cc07385c88367 0xe0c40480750366) (w 0x116c0df40e78bba 0x1d40bf8725032e 0x2841c1811b1012 0x1d40a341b38bba))) (q (q (w 0x6cc2d989831012 0x16c86685dd01ce 0x308404c40e78032 0x20244eb901b0856) (w 0xe0c2788511195a 0x33c4d0409989f6 0x55a050c5dd0142 0x9ac09a82c305ca)) (q (w 0x71440482091c36 0x16cc4608e311306 0xd145ec90650142 0x43342ee80991192) (w 0x6402d817901ce 0x10546604099901a 0x2866ba800d0386 0x32b4361862b0ad5))))))))) (q (q (q (q (q (q (q (q (w 0x32c44f880a081cf 0x178c2f289d701ce 0x329457883aa8143 0x2a840bf80bf0236) (w 0x175c0cb84890e4a 0xe0c404807513d6 0x16c050801900b6 0x39241a940e78032)) (q (w 0x5e481b800d0056 0x71483d84ae8057 0x1ee43a484f105e2 0xfa401582730176) (w 0x644eb83831012 0x27ac2eb805b092a 0x202403a85d30bc6 0x39c2d9805b0706))) (q (q (w 0x3342015c0190132 0x137465341358a22 0xac4f585d70b92 0x202403a80e70b66) (w 0x26400c805b0706 0x39e60785408057 0x43740a3c0750735 0x55e2e9881d08c6)) (q (w 0x108c20084ab1939 0x111c497859307a6 0x1e3c3d8803d094e 0x4bc24a8597001a) (w 0xe0c404807504e6 0x55c06789eb103a 0x16c2f980990a56 0x13a4392805682af)))) (q (q (q (w 0x19e422484f10f1e 0x2424530405788c6 0x16d45029037068a 0xe0c40480750032) (w 0x203404c802b02ae 0xac23181468057 0xae2e983831012 0x1e3c25383ad0b91)) (q (w 0x207423182730b2e 0x16cc4c1880900ea 0x433404c81570056 0x18ac4da8c5a8057) (w 0x33043af81c316ea 0x51e66684150a82 0x55e4f88c031b89 0x10540a38b7b17b5))) (q (q (w 0x33c6668157001a 0x14448aa41478142 0x286050814713ae 0x51e36d865f21d1) (w 0x391a0cbc5451932 0x2ea08cc11b0232 0x1b6c4048f4d08ce 0xe0c37e870b0a5a)) (q (w 0x10c009865f0522 0x5fc195817d0652 0x178c30e81970232 0x133416681790ba6) (w 0x1fdc3b08755122a 0xfdc3b28a2b0ec6 0x4e05088c9068a 0x19dc2e782e50d9d))))) (q (q (q (q (w 0x1b6c28883bf194a 0x2844648545032e 0x39ec83281468087 0x33c0218157001a) (w 0x1d8c3aa87f70026 0x23241a283f70ec2 0x4e46181790142 0x1d54611866314cd)) (q (w 0x18dc19e83f70ec2 0x2dec46189d715b6 0x10e46082090b66 0x202402185e30269) (w 0xce2021c5b30706 0x30745e885550cf6 0x28ac2e990730db2 0x1d8c3b289830fee))) (q (q (w 0x10430983f71012 0x230402188c9068a 0x433446180130b66 0x16c00c80990056) (w 0x31ec0424013901a 0x33bc7bc85d68057 0x31cc404852500ea 0x350a021c4930706)) (q (w 0x2661d283a70a22 0x10c40e81f9025d 0x1732021c0190926 0x295c63c83ab091e) (w 0x10545f1800d03b2 0x34b45be8bdb0812 0x3b7a050c5ad16f6 0x5dc3338ed7061e)))) (q (q (q (w 0x4a40928b870756 0xe0c404807502e2 0x2ee05085dd02ba 0x2ec67581771995) (w 0x5741c1880900ea 0x1ec40ad40bb8142 0x207423182730b2e 0x204c1c1880900ea)) (q (w 0x4c02180190176 0x2fcc4d0404380b6 0xed205dc49301d2 0x16a417c8c2304d6) (w 0x33e1a28c250756 0x33ac58981631995 0x49405d80cf074a 0x2f64104854520ca))) (q (q (w 0x5741c188c91012 0x27ba05dc0a11182 0x33e2a2856f18ca 0x184466685d31b05) (w 0x340c5c881c3067a 0x202413980cf1706 0x2146b4838309e2 0x11c1fe40cf8d06)) (q (w 0x1edc3c182ad0b56 0x15547a387710fc2 0x41cc36c8e670ab2 0x20043fb8a2b1326) (w 0x1d8c3b287670eaa 0xd1480483f70ec2 0x2ec46180cf1192 0x4c05080431182)))))) (q (q (q (q (q (w 0x6435885b5101a 0xaaa009c05b0a56 0x2c340bf40438a22 0x2ee0099092808f) (w 0x124c3418c7b0eed 0x4661d689c4819f 0x2fc0758a4d1416 0x150c67e8b0507ea)) (q (w 0x208a075c49302f2 0x1be22d806f224e 0xca41968345212d 0x1bc2d78675051e) (w 0x1d840418493019e 0x5fc38e8915135a 0x25c2eb80eb0236 0x42e440680750926))) (q (q (w 0x4c00c83831012 0x1db2009c05b0176 0x1be249868318f6 0x4e40b80131021) (w 0x4c4054083a046 0x33bc8098d36812f 0x124c2ee87fd010e 0x2942d680990056)) (q (w 0x32042a28740810f 0x2c1408d89b10146 0x17043fa86851a86 0x2bbc66e89c5017e) (w 0x2ee05284930a56 0x2c14062811b1689 0x13c428a8cad1056 0x202c24981d30176)))) (q (q (q (w 0x2c1408d877e8177 0x3204025800c824b 0x350c582811b0146 0x2fc2e087f50d0a) (w 0x16b42498aef138a 0x28e01588228097 0x2d12025ccdd0095 0x1ec408d87691716)) (q (w 0x13c46568859160a 0x207423180a30096 0x1c148c5404b8926 0x350c3ff82cf160a) (w 0x19dc34286d90072 0x2bbc4e285c10fea 0x20ba01cc3450926 0xe428a8cad024a))) (q (q (w 0x12c46483452012 0xac2d680870176 0x16c249880b014a 0x12e00c80830026) (w 0x12c40980131c85 0x12425c85868097 0x4f427485a115ca 0x1840244083817e)) (q (w 0x126041824b035a 0x30142a9865f0491 0x143432d804880c3 0x206c04888228093) (w 0x196c0788805102a 0x204c286800114d2 0x20e0198d810d5a 0x232446081271091))))) (q (q (q (q (w 0x196c07880831176 0x26b4286800114d2 0x12438e87f71406 0xcc6c086ad1026) (w 0x228c5ea88448107 0x20c44b8893113a 0x196c534871d1406 0x204c28680010092)) (q (w 0x360407880330d5a 0x18a024c3771016 0x38f4031c49317e2 0x12401983770107) (w 0x1261bb880b0d4e 0x27ac41184271029 0x21e0908049102e 0x1a0c6818b8304a5))) (q (q (w 0x1e341db81ea8123 0x1d452e87470e06 0x13b41d690df02f2 0x2162051c81b017e) (w 0x4c42a58e951352 0x2c2441a883f1076 0xddc05184f10a2a 0x6a400f40a39036)) (q (w 0x145418d88491986 0x22f4464882f007e 0x31416c82d70146 0x48404380bf0112) (w 0x203400080910092 0x1a9c76c90431c76 0x124c096401f9db2 0x46cc823812112c6)))) (q (q (q (w 0xddc1bc880900ea 0x273c00f86a70092 0x15c41d403f86ee 0x14541d680ff106a) (w 0x1ff457784ef19de 0x204c249802b0132 0x2fc04480d3018a 0xde440480750092)) (q (w 0x15e353803f003e 0x226447785990e6d 0x40dc61b8a5c810f 0x3fc043812f0176) (w 0x2c14677881b0236 0x2643fe85a90b5a 0x1d1424980a50056 0x1c8440989ad151a))) (q (q (w 0x15c0c086ad0e3a 0x20241bb804900ea 0x1a9c01f801f06f2 0x20bc28a8aee8093) (w 0x2fc06980c51026 0x5f403483b080af 0x206c08d80ff0412 0x16a42d68b0519de)) (q (w 0x29401580990ffa 0xde440483770926 0x12402b8e3b1126 0x3b6400f803f0d4e) (w 0x2c244ae882a803f 0x4044bf851500d6 0x2fc06980c51026 0x40428382b8807f))))))) (q (q (q (q (q (q (w 0x15e3568ed88093 0x1245978c2f02d5 0x26408184930a2a 0xddc02b88130202) (w 0xcc6c0801f02f2 0x1a671d8ed880af 0x1e6c1fd84670195 0x4c42418a031732)) (q (w 0x2cbc40d883b0e3a 0x224062803f1612 0x15c76c8d81017e 0x34ec080851509e2) (w 0xddc081803100d6 0x7c03483c30066 0x119c7a78b1e807f 0x1e42043c8e111ca))) (q (q (w 0x120c2338c2f223e 0x1f542a381751206 0xfd402a881b010e 0x15144de8d3d0122) (w 0x1e942ca859108b6 0x60438e8915151a 0x15c6c085b5007e 0x107c08084f1099a)) (q (w 0x40c018806b1a76 0x7c03483c30066 0x1a4080850d102e 0x228a01fc01f0066) (w 0x16443ea85450122 0x20ac4ba89150f4a 0x1ac01f88971132 0x13c428685150062)))) (q (q (q (w 0x1a408083c30206 0x360476c803300ae 0x1c4c7401f803e 0x845de86748067) (w 0x1ec45848620807f 0x1565cc85950262 0x7e00f802300d1 0x202c02bc0231c75)) (q (w 0x168c573847a80d3 0x7e00f91d2810f 0xee449580a7034d 0x10cc69b40918756) (w 0xa62051c2970806 0x7c59240a7892a 0x2ee2658048803f 0x32e4fc8f8509ad))) (q (q (w 0x34e0039139029d 0x2482040c24d0101 0x93414340ff849a 0x49612683888243) (w 0x2022093c2671011 0x934508407b80f6 0x4b630488088253 0x2d42097c24d18dd)) (q (w 0x9346fe4135849a 0x51e1268f10827b 0x1c9a0a7c24d1c5d 0x93444a4157849a) (w 0x58e1268ec482b7 0x1d720b5c9991011 0x93456c4171849a 0x5de12681a082eb))))) (q (q (q (q (w 0x88a0bec24d06a1 0x9341404197849a 0x69e33f88088343 0x20220b2c24d02c9) (w 0x93413e41a5834a 0x1fe03f88088353 0x75a0d6c24d0821 0x178c6a841b3849a)) (q (w 0x4f409c8418836f 0x19740304139826a 0x7c00c880680c3 0x71e00f880e837f) (w 0x20e7d185037d 0xea0e9c0e100de 0x49201dcb950866 0xeaa0ebc2cd003e))) (q (q (w 0x7662658cad1a1e 0x3b6a06cc01f01b1 0xf144ac41e5803e 0x4de09b805283d3) (w 0x5f20f5d185100d 0x16b4012804d0436 0x7b603580ba82fb 0x6de65a81b70da1)) (q (w 0x7de2f28cb316ed 0x6ba0fcc54b17b1 0x4b41d541af8c22 0xfc026823702f6) (w 0x7340d3816b001a 0xfe2d68caf006e 0x345401f81651c75 0x77435382cd2086)))) (q (q (q (w 0x22440258898825b 0x6944e8416b803e 0x22dc5f784271152 0x69471d417b9156) (w 0xd416681dd0d4e 0x410c68a801f02f6 0x4b40b58089059a 0xd60ee86a7100e)) (q (w 0x12c47583191179 0x201c0968035038e 0x38ea01ac1dd003e 0x461401a408982fa) (w 0x77435380350112 0x18c71d4035859a 0x774821803501e2 0x65c1d540358d4e))) (q (q (w 0x53a044c00b046e 0x7041d4812d8c7e 0x3ec68882a10936 0xdc657803f0112) (w 0xd201fc5ad1a2a 0x21a0a7d18503ca 0x2d8400284090aca 0x7340a780f1230a)) (q (w 0xfc0c685ad003e 0x410c35380350046 0x39a043c2cd03ba 0x4b2073c4150292) (w 0xeac2f181ad037a 0x61407381350812 0x2bca073c5ad1a2a 0x126c15083a90382)))))) (q (q (q (q (q (w 0x3ee2d680fb1a22 0x3ec004800b0271 0x39c09240fb8b5a 0x8c01f808701f6) (w 0x410c68a801f006a 0x8e35382cd03ba 0x2f8c1d583df030d 0xb449380590d0a)) (q (w 0x16b401185dd103e 0xb340ee90430d4e 0xd61d381fa8047 0x32b401a8aaf09c9) (w 0xe942018a7e806b 0x14540534035806a 0x32c15d863a807f 0x1a9c01182cd13f2))) (q (q (w 0x264c6b08b9080b3 0x3cd438087670c22 0x151430887ac810f 0x21c19e8d031882) (w 0x4041d483bc810f 0x7c02540cb8206 0x3ee28a810081cf 0x3470e84971061)) (q (w 0x1fc018807b024e 0x16c08183c30202 0x1ab440983f30056 0x1a9c341801f038e) (w 0x410c01180590b5e 0x7c8c28edb03d6 0x7c0bc812480f7 0x38ea03fc07b059a)))) (q (q (q (w 0xb3400f81250196 0x410c02c85af0d4e 0x218a092c02300f6 0x2184434886f010e) (w 0x181c0428000824f 0x49c356873f1026 0x203400f807f024a 0x410c02c85af0d4e)) (q (w 0x1ee02b802300f6 0x26f440a83f504e1 0x1ac02a845b1f5e 0x404051803109e2) (w 0x12c07d81030786 0x71c03d86a7003e 0xb34356881303ba 0x4614403880d2086))) (q (q (w 0x28c0878b8e80ab 0x7c07d8103106a 0x23bc821880d0d4e 0x46c5c7407f80f6) (w 0x14546568835160a 0x16c05284930072 0x46140ee886900fe 0x160c47780bd1026)) (q (w 0x1a9c166801f00aa 0x410c011807b101a 0x1ac3304039838e 0xf0c41f88730062) (w 0x15607d80cb0206 0x12ac4828c150bf1 0x3a0430a892d07b6 0x2f445b580ab10b2))))) (q (q (q (q (w 0x1ec43ee80551192 0x1a9c47f90970fd2 0x410c358807b101a 0x9cc0ee85b50046) (w 0x1ab44098039038e 0x28c36388de80b7 0x32c081883910da 0x46464f407f81f6)) (q (w 0x36541ed85550f6a 0x216474080650e7e 0x23045e8880708c6 0x28ac4c9807f01ce) (w 0x1d943b3891513fe 0x16c66487570ec2 0x1a9c13986ad1026 0x71c821807b101a))) (q (q (w 0x16e0ee80230072 0x240c47d8a990ead 0x71c03d880d00b6 0x1d5a02dc0230072) (w 0x23ac47488ef04e6 0x2034011803900b6 0xe602b81c700f6 0x16bc2b8850d1c75)) (q (w 0x1a9c01181cf00b2 0x25ec3e140598072 0x2bc16b82d30652 0x3bc87b88230312) (w 0x1640e3801f0356 0x428685a1230a 0x20340ee806302be 0x1a9c01c86ad1026)))) (q (q (q (w 0x1b1c40a405ba086 0xbd43e18761122a 0x774031805b1006 0x1a9c01c86ad1026) (w 0x71c40680592086 0x75c02cd185100e 0x22944a2829a80b7 0x22bc43088a90782)) (q (w 0x3c048c8407b803e 0x292c0c888de80ff 0x1b2433b88230eae 0x1d9451583370ba6) (w 0x3b8417a881d0726 0x200c0d1890901de 0x2dbc8bd85a108b6 0x15c4031815f0002))) (q (q (w 0x774821873f1026 0x7c02c805b0d5a 0xe440686a70046 0x32b4017402380ae) (w 0x18c43ce81f1036e 0x172c0ba81470342 0x33c0ea402f8bba 0x8e22c80228073)) (q (w 0x15e00f80dd100d 0x1660848a6f1d41 0x437402dc0231015 0xd64df8034810b) (w 0x76a052c021011d 0x9c66440ab800e 0x40c1d28048804f 0x39424a8b10815f)))))))) (q (q (q (q (w 0x132c1999144817b 0x257406340cb8a1a 0x124405440c78302 0x16c1c281be8153) (w 0x3761c2805a819f 0x39600f86a31159 0x33c59f81d9119d 0x39e04285b102b6)) (q (w 0x237447c854b004d 0x56c47b86a304e6 0x21aa013c0850b62 0x1a8c473410f8d46) (w 0x394073810f004e 0x34fc6744027901a 0x39e0708cad0b02 0x28c401d8b751711))) (q (q (w 0x3c207816700a6 0x25e41b6403b819e 0x39c7ac87e30afa 0x1a0c00f80e107e6) (w 0x116c3f340e7819e 0xcf430885ff08a2 0x340c5c8812b079e 0x239c5ae85450c0e)) (q (w 0x219482486a904e6 0xec07388132186 0x16c0078307038e 0x20340138085019e) (w 0x80c0ca880e81cf 0x3bc2c48cef0c16 0x2a454b811b027e 0x2074006829d0932)))) (q (q (q (w 0x7c003840f00a6 0x2a6067800f010a 0x2a440a810d1045 0x71c40b808504e6) (w 0x9c073805b101a 0x268a013c807103a 0x1c02989d70102 0x2ec07f8f588153)) (q (w 0x21486680a90206 0x9c067805b001e 0x14c16a90cc8153 0x33c02d800f081e) (w 0x5cc07740e7804e 0xd7405f8989067a 0x2040da800b00a2 0x101469e82d5086e))) (q (q (w 0x2ec1e1806b0206 0x9cc352881301f6 0x16c0078085003e 0x39c0548027019e) (w 0x7b44094051838e 0x23841a2819903be 0x33c02888eb1206 0x71c07380a9004e)) (q (w 0x2d46734051901a 0x219c43982732166 0x2034028886f10d2 0x21405480e7038e) (w 0x2d7c5ed4051804e 0x2dec6578b7d0112 0x21401380510b5a 0x9e067805b001e)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,995415378846400626),(1,76170813119897921514856480),(2,105563720744993),(3,14698537099),(7,136903090692231),(8,1062181873515685699593299025945),(9,554659404363948011002140033055),(11,75264118786712700137881800),(12,136352328269855),(13,1121523315909451977),(14,326709956585003488761982289980815722135566),(15,1581242),(16,14161666199),(17,1523767),(18,1058472920454586482),(19,72544220155512522439639072),(20,9187518998982964994201),(21,9335174024612539981938),(22,9187577556224219463794),(23,76473745654668521614262319),(24,113813212414094),(25,8523382168583599734918),(26,5132066196407619976146330678542470),(27,9298240006267967594703),(28,9335174030109829611634),(29,626468692756793454599695949938),(31,1121516718168154259),(32,309519165923789298674753200160),(33,9298280541962410467443),(34,41875347376087046700575975576000913440),(35,18136064199188913963876366),(36,9187518998432672448654),(37,4685791277847899815895538187108383),(38,1058472920454709362),(39,9335174016915689930866),(41,1058466873409659014),(42,41875732759209444812566014132010541104),(43,132503634690081),(44,41875732783973988844926441405564969074),(45,1523894),(46,9187564034427402395801),(47,1013431426623332509),(48,563013181447299101),(49,9187519003931036016754),(50,12987070831176561827872),(51,76473745551076932749303922),(52,1490977),(55,76473745605122327905419378),(57,2089286283461090998871428260167711),(59,8523413695980551921847),(60,126458535764150),(61,38884482958676757631863049240931852320),(62,1013428677844263113),(63,616566683415303980251847524512),(64,711647365468045359),(65,9187519003931035746418),(66,1523758),(67,5132066158321991996705743103713312),(70,1010265462141119302712112185369),(71,626472924366146531821647741042),(72,968390482010407065),(74,76171514199764863985311859),(75,554659404363947946130215796767),(76,9187519000632232583282),(77,22747340240412598083273344210952856103148692299808),(78,41875144537137545794730024174260314139),(79,8523409193480704680050),(80,9187537021628080119922),(81,8523382168583600185458),(82,5132066196407472388682942389018738),(83,986407080079597715),(85,8338914723446846963826),(87,1121523315238363278),(88,8523409193480435769459),(89,76473708761182573486997692),(91,874050957662197947152369704974),(92,1121514519010885746),(94,9187491979034468212883),(99,708167594536608558545346224142),(100,963870386419859479),(101,626472923997189133448831950963),(102,8338914727846504489074),(103,2031802),(104,8080367521303252688919),(105,5050877130825945086790390644981916),(106,279803768576577352367650185248),(107,41875550224943700084874300167228350496),(108,1013423728095379489),(109,5132063720829772909830683879923826),(110,1523871),(111,58488567355921001171205125268318715929),(112,9335174026811630346354),(113,626472622171607642006491906256),(114,126456320385088),(116,990912328974418034),(117,338957629430810519070060458936126218174495),(119,1135012671697158205),(120,1058472921126355058),(121,75263639108311990523805835),(122,1139528917520367730),(123,65289927304997659861041304),(124,343043510197258061072239566208631807664142),(125,1121523315238363289),(126,1035947225468428422),(128,127008090284239),(129,1121523315238363340),(130,1121528813870309583),(131,8892389116448593272946),(132,1121520566727778418),(133,8892389116448727556210),(135,126454441336862),(136,2821381867769768285201828621824797949308256370),(137,343041848662213785122819237991125008777247),(138,1062978718636040331),(139,5111746641948974820441273131073567),(142,557139214115542261926719643675),(143,1841989291702673418),(144,864788446778294319),(145,1058466322848080019),(148,7674777888648294613039),(151,75264524660127114650861615),(153,8634071641874446803142),(155,71032915311551844401627270),(157,75264524637605818181296335),(158,8523413684433464639535),(160,76473745609623726764548210),(165,990912327095312498),(168,10588994101595125514272),(169,8671010155020405497970),(170,123709286916303),(171,747786512751717532398302511118),(172,9187564043225575850098),(174,76473745654668521144508530),(175,1121523315909517519),(176,747788327911460495553596801038),(177,623997044324487282064853745711),(178,71032915266509249379713071),(179,9335110967620418527346),(180,37782510941182860168790047),(182,63171650280566999824457754),(183,69290674791636794059016439861548113946),(184,7674777888648294653999),(187,69823804979453883109933103),(193,1040450275608043655),(195,9187564043225643221106),(197,1085481873164558512),(199,138553901629564),(201,1139534415615697111),(205,8670938105125566800014),(206,100065758928919),(207,126456052285468),(212,616566986015761324875837227055),(214,71032952232041246001872943),(215,7464513553994379998260925821222956),(217,40712211953318274462212936599759372335),(220,18943669410322057190275958781503733807),(221,222104838832168),(223,16644522142),(227,1523776),(228,9335174030110500823154),(233,76473745627646373356224626),(236,5132066196407472397690141375299699),(238,1884215),(240,8855256894083166642233),(241,75264524660127114785833074),(242,123157785853985),(244,968387733029593223),(249,8523364149785433104498),(251,9187519004480456212649),(252,5050916748228279694517825171841056),(256,1085496716705767610),(262,9335174030109829619916),(282,18943669410329915171187442776304508942),(289,616566986015693764833307975794),(290,2810212435535938036314063761064562042285187104),(302,34155954793723862473629710),(321,626472924365939348094363811954),(326,9335174030110165229682),(332,972895731106128019),(333,4564076983260720467581598351704078),(334,100617327632498),(335,102816350888050),(337,623955935902275888499130753056),(338,76170813119897923394715680),(341,9298280541962477576307),(344,1116998272919207993),(346,9187564043226246914162),(355,75264635322574959376261330),(374,9335174030109896532046),(379,29319661219454987001913369),(380,1121528813870227632),(388,131956831862896),(393,1040455223410811022),(396,34155069282441135797829663),(402,309519165923766780676683456544),(409,9335174024063186772175),(413,76473745650164371560136818),(421,75264524637605817912795250),(426,76171514199764863649734771),(428,86441110935733452277014553),(430,69823509831548701609443443),(434,616566683415326501548720767091),(440,100057638707223),(441,126457663111246),(447,14315182361289060737105),(455,126458871070816),(462,76473745654669071705972919),(472,896344759624742151614636867626),(473,106690101873919229694304270),(487,1035947225669755014),(488,10588994084000791658528),(490,1085485721589457035),(492,986406525491798130),(502,2292152473388800892537029227970585),(504,9187559533578634772561),(507,11806740428032691372064),(523,827030387648830269847115128846),(560,126456320385082),(581,118211795902578),(582,8302003220902327795859),(584,117112149532786),(585,120410953375858),(587,118211661160562),(588,120410684416114),(595,12322785372643577421855),(602,712762),(619,1139547610090717298),(633,1837521980254511180),(638,10551803340134145040398),(651,1121520016703488160),(652,132506251927705),(657,1121523314298642585),(658,9187446934790850691186),(662,240187269024894923367306575878),(665,1085496717980688557),(679,9335133493865563725938),(680,8486488680436113793171),(696,9335174024612942643314),(698,76473192207307015183794383),(709,14508844018487257410486286),(710,963857191877664907),(711,6125540257300004097690147737665578),(726,129208120270962),(729,15705333875),(733,124836680667673518697349151),(757,9187514494833447780466),(758,8486475169637500330190),(759,9150670557827942711496),(762,75264524660120517112094834),(771,1139547609688113266),(774,9187559539076192723097),(797,9335174029561348718773),(798,9298244509318241714380),(816,2398324453952106733582),(819,134705409843314),(820,134705409581170),(821,626471412618535671879138083004),(825,134154512908402),(830,8855491084563197567006),(832,708163969013839053447290413078),(833,139104933027954),(834,136905641074802),(866,626472924402976964624937893966),(875,9187564043226247192749),(889,213856219643910),(891,105563720712225),(893,1823983689688825871),(894,224851335921670),(897,3514655),(900,9187564045425673248975),(905,9187564043223428407410),(917,1121523865665069209),(919,14462787848422581518390),(920,1139547609419415666),(921,3186983),(924,3350823),(934,75264487744117670493724786),(935,9298167939323516395550),(936,15053083658781287170102),(937,9335174030111171772494),(938,3383611),(948,3547457),(950,75264635318065312367788238),(951,3219811),(954,224306009833544),(962,8302021239695461113970),(965,3481935),(973,27808651527870649867649038),(986,9298212975316300472413),(989,2957607),(992,981886983817388059),(997,9187464955233519591538),(1002,12987070831177367224352),(1003,15200626059232449781792),(1005,8043483046405892333627),(1008,36272091640008665385730100),(1009,1139547608681250930),(1010,128657223237738),(1011,34156139261156903793066016),(1019,3416445),(1020,124259646742642),(1021,19647073926784454924361742),(1022,75264155635162102235725938),(1024,3383659),(1056,8855419042361449373723),(1074,126458199785502),(1087,15436791990),(1093,1008911880251703329),(1127,15436791923),(1147,131956831314032),(1156,131954280636463),(1159,14832836817),(1162,3383583),(1163,2629919),(1167,10551947470165694996502),(1171,1058473471284658290),(1174,3383599),(1176,8486484160886587252763),(1179,279803768724178316658479456278),(1180,2629935),(1184,972895730972352647),(1186,7600923336362504347663),(1188,36574175444396339576037408),(1192,11806425149669892284448),(1201,16644751542),(1202,16644882614),(1203,11142315338119512449038),(1205,842271545871089778),(1209,14508844018487257410519054),(1210,10551974489564368805902),(1214,1139543212648366288),(1219,1139547609016713330),(1220,19647258394216945615552526),(1225,3514721),(1230,8634067138824708964486),(1235,3383643),(1238,3416379),(1246,1040449725382910154),(1248,139103322218696),(1250,986407080079966322),(1252,127006882013353),(1255,136353267761230),(1256,117660630564928),(1258,138552827887740),(1261,128105185640615),(1263,1067469673812541582),(1271,29319845722916825407553568),(1272,986407080079843475),(1273,136352328237120),(1274,136354475720800),(1276,1139547610090455154),(1277,1062978720179241074),(1279,3383631),(1280,309520072249192106574746091552),(1283,72846267147486191104483442),(1284,1139547610493419634),(1285,23879015370789649801011222),(1292,76473450461724046782029938),(1293,111225787599529898595065903),(1294,19647110820264355939139598),(1296,14508844000472858901004302),(1298,136354878177310),(1301,3481969),(1302,124259109585010),(1309,19647110820272602746191886),(1310,34156139369243293977493518),(1323,1058472919313989746),(1325,32340684347767820887670790),(1328,19647258394225192691040270),(1331,11585037196439035723823),(1334,1058466323519627468),(1335,132505379938511),(1336,8670960626972531286130),(1356,131945757810735),(1360,10551893420373096783894),(1363,1013428127551529110),(1364,986406529451376754),(1374,123709622509772),(1375,1017933926738837618),(1377,136904298930380),(1378,8597196169775274377330),(1383,123709890977992),(1385,136903694032953),(1387,9187577558973267247304),(1393,132506252378321),(1397,119310837670039),(1399,986407080079573106),(1407,118209782145162),(1410,120410617782426),(1411,10589358883817684066335),(1416,1121520016703504534),(1418,9335174018562608398450),(1420,8855450584058294812829),(1424,1121528813870252208),(1435,1017931725836279922),(1436,29319845736440270149648410),(1445,1085494518957400233),(1454,29319845736439718850330655),(1456,9187537018878160076914),(1462,75264635363109005894017224),(1463,1121520017039089872),(1466,136901614297260),(1473,1139547609687761010),(1476,76473745564587181741637746),(1478,1121530463808970968),(1481,94904624852840169098043423),(1485,1121511768218574962),(1486,616561847416868611005405929655),(1493,986403780672577675),(1495,8855364983772758269967),(1497,1842040971433844776),(1501,1139544861915750605),(1505,1121528814205984976),(1506,96718234826095207838384153),(1509,8634058125577939419334),(1511,9187564043225643262066),(1516,5050916748228279694518374927654944),(1518,9003029041347177382002),(1524,76171514199766513923891408),(1527,8855365002463449587776),(1530,9187564043226247241842),(1531,1878069771875614780),(1540,616566985831266862540575596744),(1541,1292568831210225696),(1542,1139544860908806301),(1543,9298240006267967611082),(1545,8634044614227690414194),(1559,118211594018951),(1564,136355146809450),(1567,1504315530608689166),(1568,1139547610761625714),(1569,12322906976431257542670),(1570,8043753311868605218931),(1572,8855301948774091194429),(1580,1139534964968824946),(1583,1139534962686836850),(1586,7600923335263932358715),(1587,8634004010904221769771),(1588,9187537021627811831922),(1596,127008761258150),(1597,9335174018015335997554),(1601,9335137988668561154249),(1602,118207768879242),(1607,972895729294139506),(1617,1139544862318362829),(1620,1058466323184050376),(1621,1085496717980852429),(1622,136903762043084),(1623,1121523315976560841),(1624,1040450275608289415),(1625,8560329705974532849870),(1626,136903761952921),(1627,240186967199489069562191888409),(1628,9298280537015010918515),(1629,124259378307186),(1635,990912325082046578),(1636,11806479192865622065184),(1641,623997044287575771271648575603),(1647,1099002568590942322),(1654,1139547610493157490),(1655,130306826453197),(1661,1121520014421336178),(1663,76473745654662473360932978),(1664,1139534963089514610),(1665,1139547609687883890),(1667,1044962122311327951),(1671,9335174029561080512725),(1672,8338910223695174844530),(1673,57491484122092335728539755907505143818),(1674,9335174026812368273522),(1678,8302016736099458162803),(1684,10551929453568162258958),(1691,990912328974811250),(1692,9298244509318241714379),(1694,1058460275534569670),(1696,76171514199766512648708300),(1697,69823546729544850863652978),(1700,76473745587107379573063794),(1706,34155991763778153507848224),(1709,9335106467318923386994),(1713,1121523315305160857),(1714,1117015867454496920),(1716,1121530463137489065),(1721,8302030246898272804978),(1724,126458938466486),(1729,34156139369243294849949728),(1738,309514329630138468605683433504),(1744,11806479192865420779552),(1746,1747432393037717551),(1747,37781330205425513064038426),(1751,1013428677374443677),(1759,981904030141407378),(1768,129207784546474),(1773,1040448076048335047),(1782,19647258443765338347929626),(1796,1040455773166624934),(1805,19647258394225192691089440),(1807,128107534688406),(1821,1753143),(1822,1753270),(1823,113260301246479),(1828,8855274911783164182555),(1835,995415378779332754),(1837,1139539913509134509),(1840,1085495068646342832),(1853,1058466873409249419),(1869,9187460452737296728210),(1888,8892344068353730928655),(1889,8634058125027780444298),(1894,8855364996965891448886),(1898,7600878300365559554063),(1901,123158188507169),(1903,1121530463808970936),(1917,1058466323049701515),(1936,225322920576877649162462814222),(1946,11806425149670160719904),(1948,1621361843598065703),(1951,23878388113937700028153887),(1965,1085496716705767594),(1973,1121520016233332893),(1975,1013430876934668495),(2007,138553095626845),(2017,102816485367922),(2021,100065759207481),(2022,86441406191725022686732313),(2025,9335110971468507898056),(2037,8043708243427744768027),(2040,136351656935452),(2054,1121530463137374361),(2058,1040430481513177223),(2065,1491059),(2066,309517351944682983435171766286),(2069,136354073067610),(2074,747786513489713412628992614414),(2075,8855491099955487432747),(2076,138555109589116),(2078,7600896314764337471503),(2079,128658296430698),(2081,2031671),(2082,2031798),(2084,126458468679770),(2089,136355549462640),(2090,126456052252696),(2110,9298140900131283918875),(2113,119850727104539),(2115,10552519497137359413270),(2119,1058470170803527819),(2121,1884275),(2123,9298212957725321977899),(2136,1040455771018895529),(2137,117658348314654),(2139,1753191),(2140,1884374),(2145,131956832125040),(2150,1753203),(2223,1531950),(2224,70730683838633239379574991),(2234,100059920670745),(2235,75264524642109967430238414),(2239,1013428676837245085),(2262,126456723587136),(2266,126458468417626),(2298,1884342)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1e6a028c0cb119d 0x120c43290490f82 0x2a9c22b898700d6 0x15142bc82db05c6) (w 0x181c398833b07c6 0xccc5dd8ac31412 0x9c02d86830076 0x42da01dd093019e)) (q (w 0x158440c8123091a 0x3c0038053001a 0x14e01380cf00b6 0x3429284390229) (w 0x323c03e8f6f02aa 0x2034001850d0e9a 0x3c849803b00a6 0xee067802700b6))) (q (q (w 0x16c007840f026d 0x57c8664053819e 0x9c01d80cf0113 0x9c01d805301e2) (w 0x36400f8edb004f 0xd44674027804e 0x33c0138007001e 0x1a8c022403580b6)) (q (w 0x71c01a803ba07e 0x11640e8027010a 0x1bcc59c837f0b29 0x2e4c060852d0cca) (w 0x24543aa8993123e 0x2e4a029c7610ece 0x1d0c37d89ad0522 0x254417f858f0376)))) (q (q (q (w 0x1b419f834100a6 0x20dc20f8ded00e2 0x239c46e89311e42 0x9cc104860d03b2) (w 0x23dc81f88cf0d46 0x9c02d80cf0046 0x1140728461010a 0xec47b4045821e)) (q (w 0x114013808501ca 0x11600780aa8077 0x16a029ccbb1a1d 0x1162d780cf008a) (w 0x3c82054c03b004e 0x116c229881500d6 0x33c042801f0136 0x2064042881b0412))) (q (q (w 0x13c407e80f3102e 0x8414e800d011e 0x135c4fc80531a92 0x16bc067800f0d06) (w 0x9c01d80a9101a 0x2140e3827300b6 0x11944d38d1280a7 0x4c43b08a0108ce)) (q (w 0x33241a28d95007a 0x23fc00687b511be 0xa8c042403d91d2 0xf601e82090226) (w 0x9cc02982a51826 0x33c00780850882 0xec05481c7101a 0x201c40e805b004e))))) (q (q (q (q (w 0xd7400580808077 0x1c0c0c080bf0066 0x71403581610e8e 0x32bc4098e090092) (w 0x33c00785b30d4a 0x9c01d81c7010a 0x2e74504403380b6 0xc42e385c105de)) (q (w 0x844fc8ec30756 0x151458a4031930e 0x395c30340499736 0x12644c340539b7e) (w 0x3c003800d053a 0x5c4278816c8137 0x2a61e18101015e 0x204c029804916b9))) (q (q (w 0x237c00681310152 0x214013800f11d2 0x26c01d86831ad2 0x126067805b0066) (w 0x1ac3f1833d14c1 0x1142054c0af0206 0x2e24216890f0b82 0xb6c5c1873119da)) (q (w 0x135c5cd89870386 0x12410480a900a6 0x203404281c704e6 0x26c01d86831ad2) (w 0x126067805b0066 0x1ac4a88917018d 0xa0c01882f1061e 0x204c4c380210922)))) (q (q (q (w 0x12400581f3053a 0x33c02d80850136 0xcc0e3803b004e 0x331c4294049901a) (w 0x1fdc36d85450aba 0x23fc1a28cc90ec6 0x10440b40ab91d2 0x19cc33b80ab1046)) (q (w 0x1c006829d0932 0x21413980cf001e 0x2d6020907c8157 0x33c00784410079) (w 0x124055808504e6 0x9c0e38033101a 0x45c474403d80b6 0x13cc06a87748177))) (q (q (w 0x1bf40dd85490a8e 0x1bec19f834116ba 0x37b4472807100da 0x44c05a8da712e6) (w 0x7cc40980bb0412 0x124055803d0116 0x9c02d8273101a 0xcc0e3803b010a)) (q (w 0x45843784033903a 0x28f419e845b0c22 0x1b0c0358e1b1aaa 0x1dc0e285d309e2) (w 0x38246838101015e 0xf613985b32166 0x2e0c2e0890f0265 0xb6c0e1873119da)))))) (q (q (q (q (q (w 0x26c26b89871736 0x55a024c6831ad2 0xbc403589511272 0xa7424882830062) (w 0x12401080530016 0x21cc01e80a90136 0x21b402082730412 0x217c430886f10d2)) (q (w 0x33c00f803b0066 0x2e042802700b6 0x142018c0271035 0x22400580cf006a) (w 0x233a019c00b019e 0x3c003800d017a 0xd600580cf00b6 0x1d843518cc911f1))) (q (q (w 0x2fc843403b922a 0x334c56b84bb1622 0x233c067850d1a3a 0xd40e382730076) (w 0xcc0058085101a 0x2c0678089103a 0x845538b6c8067 0x153c2d784d717ba)) (q (w 0x2dd414140358d06 0x8402980ad1706 0xd40af80490aea 0x11201dc09b1ab6) (w 0x425a01ec0270066 0x3cd46f6876317ee 0x19dc07787c101ae 0x3dbc56b854500be)))) (q (q (q (w 0x7c286874d00fa 0xa940428273019e 0x9c00580330076 0x71c01e80cf00b6) (w 0x1a147b7403d903a 0x1264663867301a6 0x34067805b053a 0x16c0078007159e)) (q (w 0x204a00dc0cf0036 0xf4067815f096a 0x12c43f040418016 0x1b6421182a707ae) (w 0x286c0dc8d830bf6 0x824309832514ce 0x20043fb8a2b0062 0x1d843b187650eaa))) (q (q (w 0x8c41183451992 0x16c013803b0d62 0xcc01e85b5019e 0x71c13980410016) (w 0x2a646d34031810a 0xc481b88411206 0xf400d8041038e 0x16c06780330076)) (q (w 0x6e0058085004e 0x33c087815f2165 0x3ce2018c01b0016 0x542dc81cb0f76) (w 0x298470d81e707ae 0x19f41a28d830fce 0x824018803b10e6 0x2184437886d04e6))))) (q (q (q (q (w 0x7c005801b10be 0x16c06786b10046 0x794005c085004e 0x1152005c00b01b2) (w 0x414866401580d6 0x6e00580cf2126 0x2c22082010ea5 0x29bc0994027819e)) (q (w 0x135c65d80fd19fe 0x26c64180270b5e 0x3c220801f0d8a 0x9e00580cf00b6) (w 0x17d4536840f0485 0xc6005805b019e 0x149464783d50019 0x2c02d800f195a))) (q (q (w 0xc401382a5019e 0xc600d800b0402 0xce2d780cd00b1 0x2e424582df09d1) (w 0x350465686850d9a 0x9ac0c584548077 0x8240238da700d6 0x420c1a2846b1036)) (q (w 0xc01d8823038e 0x9c0188033101a 0x2c04280cf00b6 0x41c09740038036) (w 0x29bc6778bc2804f 0x126433986851a82 0x1c006815d053a 0x12dc5ce4031801e)))) (q (q (q (w 0x1b140248ced1906 0xc408285dd0882 0x23947d78b5c8067 0x22a201dc80d11de) (w 0x32da01ec8ab02d2 0x13c441981b5013a 0x2f3c28d84c308b6 0x15143898d410c7a)) (q (w 0xec01e88db17b2 0xc400f8033101a 0x21400d802700b6 0x33c2ee81051026) (w 0x2982020c0030016 0x11ac1358d39002a 0x205a00ac5dd05f2 0xd1400a804103f2))) (q (q (w 0x2ec104803b007a 0x9c0188033101a 0x6c00181051026 0x2c042805b003e) (w 0xaaa00ac807019e 0x110409d8c0905da 0x42c4090401b88e2 0x1b5c3848b210b66)) (q (w 0x6e238801b0063 0x1b1406583cf0251 0x2142019c4710882 0x143402180611b5e) (w 0x1a8c46788dd11f2 0x11c40078033101a 0x16c00580150036 0xc400f8085019e))))))) (q (q (q (q (q (q (w 0x33c042805b003e 0x6e005801508e2 0x35a4040858d0365 0x70c5a5830d03a2) (w 0x1cac561842f13be 0x61c5e18bf50e26 0xc2ee81050dae 0x16c007801f0036)) (q (w 0x5423880cf010a 0x794001c8070016 0xe06e800301b2 0x16c0e38013100d) (w 0x224a005c003003e 0x37b2007c00318ce 0x224c7f5800f18ca 0x2a00ac003003e))) (q (q (w 0xc408400b81ba 0xc629086068037 0x6600f80191449 0x151438e80ef17ed) (w 0x19dc5b7817f0286 0x17b408e88b715fe 0x1bc57780eb0eda 0x204c28684930aa2)) (q (w 0x22944a288ad0d52 0xc00f889110c2 0x17b45b740338032 0x159485c850d0926) (w 0x2c00190930032 0x3cd448b86808077 0x1bc57780ef017e 0xf6001801f0a1a)))) (q (q (q (w 0x1bc38e816f1205 0x21548618e4909fa 0xc00f8baf1892 0x6484980850016) (w 0x42e2020c80d0076 0xcc00c8041007a 0x2c042805b2126 0x206201dc8070076)) (q (w 0x41f8801b04ba 0x242401d80192126 0xc0428e3f003e 0x240c1a28072807b) (w 0xf430388c311e6 0x2c286800107e2 0x71c849880d0006 0x214484803b0032))) (q (q (w 0x97201ed0b9003e 0x9cc00083f11c7e 0x218c43788650d46 0x640e3803d10d6) (w 0xe1404280030076 0x1f0414d401980b6 0x217c81e8897113a 0x2c473d403b8006)) (q (w 0x145c1b285a0807b 0xf400640418a1a 0x204c2868cb113e2 0x6400580cf0d4a) (w 0x2544569864a807b 0x30fa021c7610fa6 0x1a944098c45075a 0x206a022c0031c7e))))) (q (q (q (q (w 0x27fc0228967007a 0x2c641f88043125a 0x203402081b10162 0xa44848e3f038e) (w 0x7c35288130a1a 0x16c06780190006 0xec2014c00b010a 0x200440385bb001e)) (q (w 0x16ac139845b0086 0x43b7807b16de 0x1cbc3a8857101e2 0x8c266850d00c6) (w 0x1ac400c85b50006 0xa40058085019e 0xf605080f0801f 0x27fc40384172069))) (q (q (w 0x204c0218915125a 0x38fc00f8909001e 0xa401e81c70006 0x2c00c80cf00b6) (w 0x148c0d84041810a 0x16942cf8565159e 0x6400f804108b6 0x106005805b019e)) (q (w 0x208a021cfcd1005 0xfdc664833d1a06 0x203402189150ec2 0x2b3c40380438036) (w 0x71c020851d0a42 0x3c409801f1212 0x33c042805b0052 0x8d445740418016)))) (q (q (q (w 0x224443089451152 0x1160018023003e 0x5401d87db1035 0x15c4122804504e6) (w 0xf401185b50006 0x64067805b0052 0x5602080850016 0xee29181ab22fd)) (q (w 0x9cc40683d1018d 0x218a023c0031c7e 0x5401d8047003a 0x204c0118571048a) (w 0x1040228273001e 0x2c067805b007a 0x38fc00c85b50052 0x3e200ac003010a))) (q (q (w 0x6c02180471382 0x5428e8521100e 0x10402282731c7e 0xa40078813007a) (w 0x2c001808500b6 0x207406780190b6a 0xc3c03f400b81ba 0x1437b8f6b0a42)) (q (w 0x634001801f1db6 0x8c005880b019e 0x7c04b400581ba 0x281a005c0030046) (w 0x116c5b7400f8002 0x15e42f38cb8802b 0xc5b780171ae6 0x71a00bc50d000a)))))) (q (q (q (q (q (w 0x302c340400b8016 0x1b4405f803305e2 0x2b140778aef1016 0xd2c50380170002) (w 0x7c28690930072 0x21400281bf0046 0x201c85c800b0006 0x5e032808c8017)) (q (w 0x7c02580131105 0x2c0e380030046 0x662ee839c8027 0x2fc1d68b070301) (w 0x116c7608b1109ca 0x2542868b6f06aa 0x16c00c80850006 0x140df800b0026))) (q (q (w 0x2bac1774019a19a 0x3b7c0f789c90cd2 0x16c3898b750386 0x39840c3850d1966) (w 0x645fa82b515c6 0x6fc2ee80030026 0xe40380050016 0x37400180570009)) (q (w 0x2fd41a5887e8007 0x14c26b400595c6 0x4e19180028017 0xa00ccfc30005) (w 0x854001401b86ae 0x7e10e8002803b 0xa011c96b0005 0x5140014029829a)))) (q (q (q (w 0xee1be80028067 0xa01ed15f0005 0xdd400140418702 0x11619780028087) (w 0xa023c3310005 0xd6c0014049853e 0x1465d580028097 0xa029cefb0005)) (q (w 0x52c00140579a02 0x16e847800280b3 0xa009c0130969 0x14cc001405f9cb6) (w 0x19659b800280c3 0xa036cc0d0005 0x1a1456b40038282 0xa6014800c80df))) (q (q (w 0x172009c0131025 0x296c12b405d863a 0x341c0fa817680e3 0xec81140739c12) (w 0x6e00d863a80ef 0x9bc06f8bb30721 0x1d843d2801704da 0x72c105825680f7)) (q (w 0x1f60618739023e 0x369439981cb00e1 0xbec6d0407184de 0x5c3d8876900e2) (w 0x24c061826f00fa 0x1ec48a817f1542 0x5e03d892d00ea 0x58a038c41300b5))))) (q (q (q (q (w 0x21fa017c03d005e 0xec03b8d1503a6 0x16b41df813c80fb 0x3b203fc077007a) (w 0x2162d6804d00ca 0x22603e807712ca 0x1f4044802512c9 0x1f603e896300ee)) (q (w 0x1f2042c0250109 0x2fbc17b407d8076 0x22645588a5105a 0x9cc50e86ad1da9) (w 0x1ea045c0c91026 0x22246948a1d122a 0x23ac461883b1206 0x324409808b175e))) (q (q (w 0x28ac0d789fa8117 0x1c841018227055e 0x1d4550858b1312 0xf413985b500ee) (w 0x20bc17a887c811b 0x24c04681e08127 0x1f401e80890116 0x2140648813100e)) (q (w 0x4ba044c88b00ee 0xf4358808922ee 0x258c03b80850b5a 0x32a2044c077010a) (w 0x7dc0d68b610bc6 0x16b401e81090117 0x2244b1807701e2 0xdca042c077010a)))) (q (q (q (w 0x25443b089151542 0xe3c03d90548113 0x28745508915031e 0xdc482a408d80ea) (w 0x201c1b9803d011a 0x2548ba9054812b 0x1f404291ad1116 0x281c5628e6080fb)) (q (w 0x22450e830904d6 0x17ac0ce8077007a 0x1d44b2887f1af2 0x46b44088077007a) (w 0x3f2c403808500fa 0xec37b8085235a 0x13c44e288a880fb 0x129c2ca8c43075a))) (q (q (w 0x27cc01c8bef010b 0x251403e88af00ee 0x24543d287210f16 0x229443d886106b2) (w 0x22ac4e8803d105a 0x21401e40899116 0x34dc454408580ee 0x2fa42788d390faa)) (q (w 0x116c5f781870bba 0x22dc4f989d1010a 0x22bc45580770112 0x1c843c5894500fa) (w 0x21841ac89150f4a 0xf441688a510f6 0x220a042d1ad1116 0x9cc04388350cc2)))))))) (q (q (q (q (q (q (w 0x1d403b8039103a 0x3b344a44087807a 0x21c18c89f5111a 0xaa044c81d007a) (w 0x13c4008402b80ee 0xac00088bb0c0e 0x273c0498bc50ece 0x22445e882f10fa)) (q (w 0x4603b803d103a 0x4403b80392089 0x46042888b1c7a 0xf440e83191015) (w 0x28ec16c8a1c8057 0x202c01cc0751e7e 0xf403b815904d6 0x1ec48a89748113))) (q (q (w 0x1d43508039107a 0x2244fa90391016 0x222c408803d0056 0x37a015c011010a) (w 0x162c3d282ff040a 0x60400b8915143a 0x3b5443e88291106 0x3244ea87e50d5a)) (q (w 0x16d4008802b1026 0x214445803d00fa 0x259404383728023 0x5e00880851116) (w 0x202c17a80c50119 0x5c1b9803d20aa 0x21fc00880851116 0x310a008c8070022)))) (q (q (q (w 0x1e2c00088a9002a 0xd64456872100c6 0x22bc4a289f30d56 0x1dc01e887b114a) (w 0x20840ac91f4802b 0xc6401c881d04d6 0x202c03b803d0d42 0x1f440180151022)) (q (w 0x201c37b8e3d0022 0x2b0c30340118076 0x1dc34181c91946 0x1dc04f80e8802b) (w 0x1dc286800e802f 0x460208010801f 0x243c26e8d3d1d35 0x5940108497011e))) (q (q (w 0x3840b3803d0076 0x13c07b402b80ee 0xec0158987008a 0x5944b2402b80ee) (w 0xac03b803b007a 0x345485c402b8022 0x13e01580770076 0xeec63c90150279)) (q (w 0x317c516805f1fa6 0x1dc01d803d0b5a 0x70c1e3815280c7 0x15c038805f0046) (w 0x15e03b85ad00c6 0xac01d804f12c5 0x31040238f5a8057 0x11e03b8625041a))))) (q (q (q (q (w 0x25f407180211c3d 0x3d2027c6250bde 0x11bc53780b3008a 0x15c03b8047009e) (w 0xec02b802b10fe 0xc3f1402b8022 0x27ca001c0770206 0xf6400640458076)) (q (w 0x2f2c0b8845700b2 0x16542c8845b0a8a 0x25444fa87671326 0xf440e8d65008a) (w 0xac408084f10786 0x11603b80110076 0x60448a87d713e5 0x199c2778807017e))) (q (q (w 0x26f4035842f0dce 0x356c1898abd0326 0xf0c00182b1008a 0x4401d80730202) (w 0x1dc40e802b007a 0x11601d91ac8007 0x15142a6806d033d 0xcf43358d02808f)) (q (w 0xe3c8da804713de 0x13c4288804504e6 0x337c0108035011e 0x4401d868309ae) (w 0x16bc62c881d007a 0x259403b802b0006 0x4112001c03b0006 0x44001803b020a)))) (q (q (q (w 0x31ec26e81328043 0x1104362828d09ae 0xd603b8c5914de 0x2afc0888c2f0045) (w 0xd406d80070926 0x16bc62c806514de 0x4403b80030042 0xe37b80130056)) (q (w 0x22dc06281510301 0x20b443d88ab1152 0xecc3ea400790c2 0x198441a88330043) (w 0x28c0af803d00aa 0x2bc03580770206 0x223a015c10109e2 0xac44088830042))) (q (q (w 0x28c0af803b007a 0x2bc03580770206 0x21a2010c10109e2 0x209c42e874f07da) (w 0x13c400382730042 0x40440e80a300d6 0xf40af8103015e 0xc03b80110076)) (q (w 0x1e2d680368007 0x38f2001c0030025 0x44001803b020a 0x77401d880a8007) (w 0x28b46ed40038006 0xec01e8023027a 0x644ed401180ee 0xf1c688892714ae)))))) (q (q (q (q (q (w 0x4112004c0110012 0x10437b80030076 0x124c58287fc8007 0xa008c0770132) (w 0x10b460740038086 0x1454538810b1a86 0x1dc2d681090006 0x6a4003808a8033)) (q (w 0xf468a81090032 0x1e03b85ad0076 0x2afc01280530045 0x258c03b85ad0926) (w 0x321200cc03b000e 0x14542498aef00a6 0x1ba010c0770006 0x8443f402b874e))) (q (q (w 0x14c00640218032 0xde01d8020806b 0xec01b801912c9 0x342068b608033) (w 0x940328d630756 0x16b4001851518d2 0xb4342801300ee 0xdca016c0770b5a)) (q (w 0xb48fa40378632 0x28841688a1c805b 0xeac00f8dd0808b 0x19462c807f001a) (w 0x7e03b85ad004a 0x24da023c3f51415 0x2fc4e790390a96 0x40ac0268165003e)))) (q (q (q (w 0x201c4b189f520a6 0xb400c8077007a 0x7e01d802d12ca 0x1dc01e802703c5) (w 0x9e00c801f23ea 0x24420980230171 0x18a47ad860b03d2 0x70c03b8003003a)) (q (w 0xeb4023805a803b 0x19405f813d001a 0x258c4e7804d004a 0x1dc2d68027007a) (w 0x32ac0388008801b 0x16b4030800d00e6 0x7c00c8077007a 0xec403802712ca))) (q (q (w 0x1dc00380f08013 0x3600491ad000f 0x6601e80371039 0x250421c81150101) (w 0x5547b780910336 0x1dc01e802b0032 0x660018521000e 0x6402e801d001d)) (q (w 0xc003807719f6 0x3400480210026 0x29c01a40079016 0x1dc3c2850f0926) (w 0x360048e3d0006 0x1dc00680f112c9 0xa62003c0070012 0x2603b8003092e))))) (q (q (q (q (w 0x1e01d8007100d 0x1e003803b00d1 0x1f2c01f80290021 0x3671d80770006) (w 0x16bc03b807909ad 0x1442168588801f 0xfc55f8023133a 0x42400187cb0926)) (q (w 0x3c2d7887f00ee 0x282c1b9400f801a 0x2c141d683f50122 0x145424989c51552) (w 0x16bc084803d0006 0xcc068887f00ee 0x1c0068077001e 0xb1c71d400d9016))) (q (q (w 0x178c1d587f90972 0x310421c8cb51412 0x40340e18b830096 0x1dc001801b0d06) (w 0x229405b8592801f 0x145407d8bef128a 0x152c009803d0006 0x3445588a9116e)) (q (w 0x9cc01c8810801b 0xf400180fb103a 0x1c007800d0026 0x38fc05f8044801b) (w 0x2e34135866709d2 0xf428a80fb02b2 0x203c00980770006 0x36003800d005e)))) (q (q (q (w 0x2c28a80a500cd 0x1dc4fc84d70092 0x1fec022400b8006 0x202c00691f4801f) (w 0xec4059043100e 0x14842b8400d9db6 0xc2008c00300ee 0x3a00cc00300ee)) (q (w 0x286471f801b9212 0x1dc01e850f0202 0x258c407800d0006 0x46405800d0022) (w 0x5400c85630015 0x1c00885af12ca 0x20a005c807001a 0x202a008c00d00ee))) (q (q (w 0x2dbc0028909001e 0xf407d8e3f0002 0x203c006800300ee 0x5a000c0130022) (w 0x143c0c180090052 0x400689630006 0x202c28c801a800b 0x40e44e790251fe2)) (q (w 0x40471f8c392056 0x1c001803d0a1e 0x14000800b001a 0x47d40008963101e) (w 0x10401d8069100e 0x86 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h8 h59 h72 h95
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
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
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3881,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1012 82),(R Z1877 u33 33),Z2733⟩,⟨⟨(R Z347 u72 72),Z4040,(R Z347 u72 72),(R Z347 u72 72)⟩,Z1217,(R Z2063 u72 72),(R Z2989 u50 50)⟩,⟨⟨Z594,Z4163,Z594,Z594⟩,Z1412,Z2241,Z3335⟩,⟨(R (R Z749 u31 31) u47 47),(R u127 (R u95 Z1595 95) 127),Z2377,Z3663⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3916 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1072 u81 81),(R u34 Z1906 34),(R Z2778 u50 50)⟩,⟨⟨(R u65 Z441 65),Z4063,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1282 u81 81),(R Z2116 u97 97),(R u63 (R u59 Z3025 59) 63)⟩,⟨Z624,Z1446,Z2268,Z3464⟩,⟨Z796,(R Z1658 u128 128),(R (R Z2484 u111 111) u128 128),Z3741⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3940,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1114 82),Z1958,Z2859⟩,⟨⟨Z513,Z4109,Z513,Z513⟩,(R u82 Z1328 82),(R u98 Z2157 98),(R Z3097 u64 64)⟩,⟨Z652,Z1502,(R (R Z2326 u111 111) u125 125),Z3536⟩,⟨(R u82 Z910 82),Z1781,Z2623,Z3801⟩⟩,⟨⟨⟨Z282,Z3966,Z282,Z282⟩,(R u95 Z1163 95),Z2017,Z2922⟩,⟨⟨Z548,Z4129,Z548,Z548⟩,(R u95 Z1372 95),Z2205,Z3221⟩,⟨Z701,Z1539,Z2357,Z3614⟩,⟨Z970,(R u98 Z1827 98),Z2680,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3900 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1038,Z1886,(R Z2749 u119 119)⟩,⟨⟨(R Z351 u72 72),Z4046,(R Z351 u72 72),(R Z351 u72 72)⟩,(R Z1231 u72 72),Z2091,Z2997⟩,⟨Z600,Z1427,Z2253,Z3382⟩,⟨(R u95 Z762 95),(R u95 Z1600 95),Z2381,Z3682⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3923,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1082 18),(R u34 Z1924 34),Z2783⟩,⟨⟨(R u65 Z449 65),Z4069,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1293 18),(R u34 Z2126 34),(R u63 (R u59 Z3035 59) 63)⟩,⟨Z630,(R (R Z1470 u31 31) u61 61),Z2275,Z3489⟩,⟨Z815,(R u98 Z1739 98),Z2488,Z3760⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3949,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1121 82),(R (R Z1983 u47 47) u55 55),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z522,Z4113,Z522,Z522⟩,(R u82 Z1334 82),(R u98 Z2163 98),(R (R Z3118 u123 123) u128 128)⟩,⟨Z659,Z1509,Z2331,Z3543⟩,⟨Z935,Z1792,(R (R Z2641 u119 119) u123 123),Z3809⟩⟩,⟨⟨⟨(R (R Z299 u66 66) u72 72),Z3972,(R (R Z299 u66 66) u72 72),(R (R Z299 u66 66) u72 72)⟩,(R Z1178 u119 119),Z2039,Z2947⟩,⟨⟨Z557,Z4136,Z557,Z557⟩,(R u95 Z1379 95),(R (R Z2219 u111 111) u123 123),(R (R Z3225 u125 125) u128 128)⟩,⟨Z712,Z1545,Z2362,Z3619⟩,⟨(R u18 Z981 18),(R u98 Z1837 98),Z2691,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z3906 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1053,Z1893,Z2753⟩,⟨⟨(R u1 Z414 1),Z4050,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1254,Z2100,Z3004⟩,⟨Z613,Z1432,Z2257,Z3437⟩,⟨Z780,(R (R Z1629 u31 31) u64 64),(R (R Z2458 u47 47) u64 64),Z3697⟩⟩,⟨⟨⟨Z161,Z3929,Z161,Z161⟩,(R u18 Z1089 18),(R u98 Z1938 98),Z2793⟩,⟨⟨Z471,Z4075,Z471,Z471⟩,(R u18 Z1302 18),(R u34 Z2134 34),Z3071⟩,⟨Z634,(R u95 Z1475 95),(R (R Z2300 u47 47) u61 61),Z3496⟩,⟨(R Z824 u72 72),Z1752,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3764⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3955,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2005 u111 111) u119 119),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z530,Z4119,Z530,Z530⟩,(R u59 Z1350 59),(R u59 Z2178 59),(R (R Z3122 u123 123) u128 128)⟩,⟨Z666,Z1516,Z2337,Z3568⟩,⟨Z952,Z1799,(R (R Z2646 u119 119) u123 123),Z3823⟩⟩,⟨⟨⟨Z317,Z3979,Z317,Z317⟩,Z1189,Z2045,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z562,Z4153,Z562,Z562⟩,Z1394,Z2223,(R Z3229 u128 128)⟩,⟨Z720,Z1549,Z2367,Z3635⟩,⟨(R u82 Z998 82),(R u98 Z1841 98),(R Z2699 u114 114),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z3912 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1064,(R Z1900 u97 97),Z2761⟩,⟨⟨(R u1 Z423 1),Z4056,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1271,Z2109,(R Z3017 u114 114)⟩,⟨Z617,Z1438,Z2262,Z3458⟩,⟨Z787,(R u95 Z1638 95),Z2472,Z3733⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z3935,(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,(R u82 Z1107 82),(R u98 Z1948 98),(R Z2800 u114 114)⟩,⟨⟨Z498,Z4103,Z498,Z498⟩,(R u82 Z1316 82),(R u98 Z2148 98),(R u59 Z3080 59)⟩,⟨Z646,(R u95 Z1485 95),Z2320,Z3506⟩,⟨(R u18 Z891 18),Z1777,(R u59 Z2603 59),Z3774⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3960,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1156,(R (R Z2010 u111 111) u119 119),(R Z2911 u128 128)⟩,⟨⟨Z542,Z4123,Z542,Z542⟩,(R u59 Z1361 59),(R u59 Z2190 59),(R (R Z3199 u61 61) u64 64)⟩,⟨Z671,Z1534,Z2343,Z3594⟩,⟨Z963,(R u34 Z1812 34),Z2666,Z3830⟩⟩,⟨⟨⟨Z341,Z4034,Z341,Z341⟩,Z1210,(R Z2059 u72 72),Z2966⟩,⟨⟨Z588,Z4157,Z588,Z588⟩,Z1404,Z2230,Z3323⟩,⟨Z724,(R u127 (R u95 Z1588 95) 127),Z2371,Z3651⟩,⟨(R u82 Z1008 82),Z1866,(R (R Z2722 u55 55) u61 61),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3895 u8 8) u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1023,Z1880,Z2736⟩,⟨⟨(R Z348 u72 72),Z4041,(R Z348 u72 72),(R Z348 u72 72)⟩,Z1223,Z2064,Z2992⟩,⟨⟨Z595,Z4164,Z595,Z595⟩,Z1413,Z2242,Z3337⟩,⟨(R (R Z750 u31 31) u47 47),(R u127 (R u95 Z1597 95) 127),Z2378,Z3665⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3917 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1075 u81 81),(R u34 Z1910 34),(R Z2779 u50 50)⟩,⟨⟨(R u65 Z443 65),Z4064,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1286 u81 81),Z2117,(R u63 (R u59 Z3029 59) 63)⟩,⟨Z625,Z1447,Z2269,Z3465⟩,⟨Z807,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2485 u111 111) u128 128),Z3756⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3944,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1115 82),Z1962,Z2875⟩,⟨⟨Z517,Z4110,Z517,Z517⟩,(R u82 Z1329 82),(R u98 Z2158 98),Z3111⟩,⟨Z653,Z1503,(R (R Z2328 u111 111) u125 125),Z3538⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1789,Z2624,Z3803⟩⟩,⟨⟨⟨Z293,Z3969,Z293,Z293⟩,(R u95 Z1166 95),Z2019,(R u59 Z2927 59)⟩,⟨⟨Z551,Z4131,Z551,Z551⟩,(R u95 Z1373 95),Z2211,Z3222⟩,⟨Z703,Z1540,Z2358,Z3615⟩,⟨(R u18 Z971 18),(R u98 Z1828 98),Z2681,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3901 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1039,Z1887,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z406,Z4047,Z406,Z406⟩,(R Z1232 u72 72),Z2093,Z2998⟩,⟨Z601,Z1428,Z2254,Z3424⟩,⟨(R Z772 u111 111),Z1606,Z2435,Z3684⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3924,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1083 18),(R u98 Z1932 98),Z2787⟩,⟨⟨(R u65 Z450 65),Z4070,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1296 18),(R u34 Z2128 34),(R u63 (R u59 Z3036 59) 63)⟩,⟨Z631,(R (R Z1471 u31 31) u61 61),Z2276,Z3491⟩,⟨Z816,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3761⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3950,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1126,(R (R Z1984 u47 47) u55 55),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z524,Z4114,Z524,Z524⟩,Z1337,Z2166,(R (R Z3119 u123 123) u128 128)⟩,⟨Z663,Z1510,Z2332,Z3553⟩,⟨(R Z941 u17 17),(R Z1794 u97 97),(R (R Z2642 u119 119) u123 123),Z3810⟩⟩,⟨⟨⟨Z300,Z3975,Z300,Z300⟩,Z1182,Z2040,Z2948⟩,⟨⟨Z558,Z4137,Z558,Z558⟩,Z1381,(R Z2220 u123 123),(R (R Z3226 u125 125) u128 128)⟩,⟨Z715,Z1546,Z2363,Z3620⟩,⟨(R u18 Z983 18),(R u98 Z1838 98),Z2693,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z3907 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1057,Z1894,Z2755⟩,⟨⟨(R u1 Z417 1),Z4053,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1259 u17 17),Z2102,Z3010⟩,⟨Z614,Z1433,Z2258,Z3451⟩,⟨Z781,(R (R Z1630 u31 31) u64 64),(R (R Z2459 u47 47) u64 64),Z3703⟩⟩,⟨⟨⟨Z175,Z3930,Z175,Z175⟩,(R u18 Z1094 18),(R u98 Z1942 98),Z2794⟩,⟨⟨Z472,Z4076,Z472,Z472⟩,(R u18 Z1303 18),(R u34 Z2135 34),(R u59 Z3074 59)⟩,⟨Z637,Z1478,(R (R Z2302 u47 47) u61 61),Z3498⟩,⟨(R Z827 u72 72),Z1763,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3765⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3956,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1153 u31 31) u55 55),(R Z2006 u111 111),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z531,Z4120,Z531,Z531⟩,(R u59 Z1351 59),(R u59 Z2180 59),(R Z3123 u128 128)⟩,⟨Z667,Z1529,Z2339,Z3582⟩,⟨Z953,(R u34 Z1801 34),Z2647,Z3826⟩⟩,⟨⟨⟨Z318,Z3980,Z318,Z318⟩,Z1191,Z2051,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z564,Z4154,Z564,Z564⟩,Z1399,Z2224,Z3317⟩,⟨Z721,Z1550,Z2368,Z3639⟩,⟨(R u82 Z999 82),Z1850,Z2700,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z3913 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1065,(R Z1901 u97 97),Z2762⟩,⟨⟨(R u1 Z426 1),Z4059,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1274,(R Z2112 u97 97),(R u63 (R u59 Z3019 59) 63)⟩,⟨Z618,Z1439,Z2265,Z3460⟩,⟨Z789,(R u95 Z1640 95),Z2476,Z3735⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z3936,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,(R u82 Z1108 82),(R u98 Z1949 98),(R Z2802 u114 114)⟩,⟨⟨(R Z509 u66 66),Z4104,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1319 82),(R u98 Z2151 98),(R u59 Z3081 59)⟩,⟨Z647,(R Z1498 u125 125),(R (R Z2323 u111 111) u125 125),Z3517⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1778,(R u59 Z2608 59),Z3793⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3963,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u95 Z1157 95),Z2011,Z2912⟩,⟨⟨Z545,Z4124,Z545,Z545⟩,(R u95 Z1368 95),(R Z2192 u47 47),(R (R Z3200 u61 61) u64 64)⟩,⟨Z694,Z1535,Z2344,Z3595⟩,⟨(R Z964 u81 81),(R u34 Z1813 34),(R Z2671 u50 50),Z3831⟩⟩,⟨⟨⟨Z342,Z4035,Z342,Z342⟩,Z1212,(R Z2060 u72 72),Z2972⟩,⟨⟨Z590,Z4158,Z590,Z590⟩,Z1406,Z2232,Z3325⟩,⟨(R Z746 u47 47),(R u127 (R u95 Z1589 95) 127),Z2374,Z3652⟩,⟨(R u82 Z1009 82),Z1872,(R (R Z2724 u55 55) u61 61),Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z3896 u8 8) u72 72),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1027,Z1881,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R Z349 u72 72),Z4044,(R Z349 u72 72),(R Z349 u72 72)⟩,Z1226,Z2077,Z2994⟩,⟨⟨Z597,Z4165,Z597,Z597⟩,Z1418,Z2250,Z3339⟩,⟨Z755,(R u127 (R u95 Z1598 95) 127),Z2379,Z3670⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3918,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1077 18),(R u34 Z1916 34),Z2781⟩,⟨⟨(R u65 Z446 65),Z4067,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1288,(R u34 Z2119 34),(R u63 (R u59 Z3030 59) 63)⟩,⟨Z626,Z1455,Z2271,Z3467⟩,⟨Z810,(R u98 Z1735 98),(R (R Z2486 u111 111) u128 128),Z3758⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3945,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1119 82),(R (R Z1979 u47 47) u55 55),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z518,Z4111,Z518,Z518⟩,(R u82 Z1331 82),(R u98 Z2160 98),Z3112⟩,⟨Z654,Z1504,Z2329,Z3540⟩,⟨Z917,Z1790,Z2630,Z3806⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z3970,(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,Z1167,Z2025,(R u59 Z2928 59)⟩,⟨⟨Z554,Z4132,Z554,Z554⟩,Z1375,(R (R Z2217 u111 111) u123 123),Z3223⟩,⟨Z704,Z1541,Z2359,Z3617⟩,⟨(R u18 Z972 18),(R u98 Z1829 98),Z2682,Z3850⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z3902 u8 8) u72 72),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z1044 u17 17),Z1888,(R Z2751 u125 125)⟩,⟨⟨(R u1 Z408 1),Z4048,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1233 u72 72),Z2094,Z3001⟩,⟨Z608,Z1429,Z2255,Z3427⟩,⟨Z777,Z1620,(R (R Z2456 u47 47) u64 64),Z3686⟩⟩,⟨⟨⟨Z139,Z3925,Z139,Z139⟩,(R u18 Z1087 18),(R u98 Z1936 98),Z2788⟩,⟨⟨(R u65 Z452 65),Z4073,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1297 18),(R u34 Z2131 34),(R u63 (R u59 Z3037 59) 63)⟩,⟨Z632,(R (R Z1473 u31 31) u61 61),(R (R Z2297 u47 47) u61 61),Z3493⟩,⟨Z819,Z1746,Z2525,Z3762⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3951,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1129,Z1985,Z2897⟩,⟨⟨Z525,Z4115,Z525,Z525⟩,Z1341,Z2170,(R (R Z3120 u123 123) u128 128)⟩,⟨Z664,Z1513,Z2333,Z3555⟩,⟨Z950,(R Z1795 u97 97),(R Z2644 u123 123),Z3813⟩⟩,⟨⟨⟨Z314,Z3976,Z314,Z314⟩,Z1184,Z2042,Z2958⟩,⟨⟨Z559,Z4139,Z559,Z559⟩,(R u95 Z1384 95),(R (R Z2221 u111 111) u123 123),(R (R Z3227 u125 125) u128 128)⟩,⟨Z718,Z1547,Z2364,Z3632⟩,⟨(R u18 Z985 18),(R u98 Z1839 98),(R Z2696 u114 114),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z3908 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1058,Z1898,Z2756⟩,⟨⟨(R u1 Z420 1),Z4054,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1265,Z2103,(R Z3015 u114 114)⟩,⟨Z615,Z1436,Z2259,Z3452⟩,⟨Z783,(R (R Z1631 u31 31) u64 64),(R (R Z2460 u47 47) u64 64),Z3706⟩⟩,⟨⟨⟨Z176,Z3931,Z176,Z176⟩,(R u18 Z1095 18),(R u98 Z1943 98),Z2795⟩,⟨⟨Z486,Z4077,Z486,Z486⟩,(R u18 Z1308 18),(R u34 Z2137 34),(R u59 Z3075 59)⟩,⟨Z638,Z1479,Z2307,Z3500⟩,⟨(R Z828 u72 72),Z1765,Z2594,Z3767⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3957,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2008 u111 111) u119 119),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z536,Z4121,Z536,Z536⟩,(R u59 Z1356 59),(R u59 Z2184 59),Z3177⟩,⟨Z668,Z1532,Z2341,Z3589⟩,⟨Z961,(R u34 Z1810 34),Z2653,Z3827⟩⟩,⟨⟨⟨Z320,Z4022,Z320,Z320⟩,Z1197,Z2054,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z565,Z4155,Z565,Z565⟩,Z1400,Z2228,Z3318⟩,⟨Z722,(R u127 (R u95 Z1583 95) 127),Z2369,Z3641⟩,⟨(R u82 Z1000 82),Z1852,Z2710,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z3914 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1069,(R Z1903 u97 97),Z2767⟩,⟨⟨(R u65 Z437 65),Z4060,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1277,(R Z2114 u97 97),(R u63 (R u59 Z3023 59) 63)⟩,⟨Z621,Z1440,Z2266,Z3462⟩,⟨Z790,Z1644,Z2479,Z3738⟩⟩,⟨⟨⟨Z194,Z3938,Z194,Z194⟩,(R u82 Z1109 82),(R u98 Z1950 98),(R Z2804 u114 114)⟩,⟨⟨(R Z510 u66 66),Z4105,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1323 82),(R u98 Z2152 98),Z3085⟩,⟨Z650,Z1500,(R Z2324 u111 111),Z3519⟩,⟨(R u82 Z906 82),Z1779,Z2610,Z3799⟩⟩,⟨⟨⟨Z244,Z3964,Z244,Z244⟩,Z1158,Z2013,(R u59 Z2915 59)⟩,⟨⟨Z546,Z4127,Z546,Z546⟩,Z1369,Z2198,(R (R Z3201 u61 61) u64 64)⟩,⟨Z695,Z1536,Z2345,Z3596⟩,⟨(R Z965 u81 81),Z1824,Z2678,Z3832⟩⟩,⟨⟨⟨Z344,Z4038,Z344,Z344⟩,Z1213,(R Z2061 u72 72),Z2977⟩,⟨⟨Z592,Z4160,Z592,Z592⟩,Z1407,Z2236,Z3327⟩,⟨(R (R Z747 u31 31) u47 47),(R u127 (R u95 Z1592 95) 127),Z2375,Z3653⟩,⟨(R u82 Z1010 82),(R Z1874 u33 33),(R (R Z2726 u55 55) u61 61),Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3897 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1032,Z1882,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R Z350 u72 72),Z4045,(R Z350 u72 72),(R Z350 u72 72)⟩,(R Z1229 u72 72),(R Z2088 u33 33),Z2995⟩,⟨⟨Z599,Z4167,Z599,Z599⟩,Z1424,Z2252,Z3341⟩,⟨(R u95 Z756 95),(R u127 (R u95 Z1599 95) 127),Z2380,Z3680⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3919,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1081 18),(R u34 Z1918 34),Z2782⟩,⟨⟨(R u65 Z447 65),Z4068,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1290 18),(R u34 Z2125 34),(R u63 (R u59 Z3031 59) 63)⟩,⟨Z628,(R (R Z1469 u31 31) u61 61),Z2273,Z3488⟩,⟨Z813,(R u98 Z1736 98),(R Z2487 u128 128),Z3759⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3946,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1120 82),(R (R Z1982 u47 47) u55 55),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z519,Z4112,Z519,Z519⟩,(R u82 Z1332 82),(R u98 Z2161 98),Z3117⟩,⟨Z657,Z1507,Z2330,Z3542⟩,⟨Z922,Z1791,Z2636,Z3808⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z3971,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,(R u95 Z1172 95),Z2028,Z2946⟩,⟨⟨Z556,Z4135,Z556,Z556⟩,(R u95 Z1378 95),(R Z2218 u111 111),(R (R Z3224 u125 125) u128 128)⟩,⟨Z710,Z1542,Z2361,Z3618⟩,⟨(R u18 Z974 18),(R u98 Z1836 98),Z2690,Z3852⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z3903 u8 8) u72 72),Z88,Z88⟩,(R Z1048 u17 17),Z1892,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R u1 Z411 1),Z4049,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1235,Z2096,Z3003⟩,⟨Z612,Z1430,Z2256,Z3432⟩,⟨Z778,(R (R Z1628 u31 31) u64 64),(R Z2457 u47 47),Z3688⟩⟩,⟨⟨⟨Z141,Z3928,Z141,Z141⟩,(R u18 Z1088 18),(R u98 Z1937 98),Z2789⟩,⟨⟨Z460,Z4074,Z460,Z460⟩,(R u18 Z1299 18),(R u34 Z2132 34),(R u59 Z3042 59)⟩,⟨Z633,(R u95 Z1474 95),(R (R Z2299 u47 47) u61 61),Z3495⟩,⟨Z822,Z1751,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3763⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3952,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1132,Z1991,Z2898⟩,⟨⟨Z529,Z4118,Z529,Z529⟩,(R u59 Z1345 59),(R u59 Z2173 59),(R Z3121 u123 123)⟩,⟨Z665,Z1515,Z2335,Z3560⟩,⟨Z951,(R Z1796 u97 97),(R (R Z2645 u119 119) u123 123),Z3817⟩⟩,⟨⟨⟨Z315,Z3977,Z315,Z315⟩,Z1187,Z2043,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z560,Z4140,Z560,Z560⟩,(R Z1391 u123 123),(R (R Z2222 u111 111) u123 123),(R Z3228 u125 125)⟩,⟨Z719,Z1548,Z2365,Z3633⟩,⟨(R u82 Z997 82),(R u98 Z1840 98),(R Z2697 u114 114),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z3909 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1059,(R Z1899 u97 97),Z2757⟩,⟨⟨(R u1 Z421 1),Z4055,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1268,Z2106,(R Z3016 u114 114)⟩,⟨Z616,Z1437,Z2261,Z3456⟩,⟨Z784,(R u95 Z1635 95),(R Z2461 u64 64),Z3719⟩⟩,⟨⟨⟨Z187,Z3934,Z187,Z187⟩,(R u82 Z1103 82),(R u98 Z1944 98),Z2799⟩,⟨⟨Z497,Z4078,Z497,Z497⟩,Z1311,(R u98 Z2145 98),(R u59 Z3079 59)⟩,⟨Z645,(R u95 Z1484 95),Z2309,Z3505⟩,⟨(R u18 Z890 18),(R Z1770 u33 33),(R u59 Z2602 59),Z3773⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3959,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1155 u31 31) u55 55),(R (R Z2009 u111 111) u119 119),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z541,Z4122,Z541,Z541⟩,(R u59 Z1357 59),(R u59 Z2186 59),(R (R Z3198 u61 61) u64 64)⟩,⟨Z670,Z1533,Z2342,Z3591⟩,⟨Z962,(R u34 Z1811 34),Z2665,Z3829⟩⟩,⟨⟨⟨(R Z323 u8 8),Z4032,(R Z323 u8 8),(R Z323 u8 8)⟩,Z1200,Z2058,Z2965⟩,⟨⟨Z579,Z4156,Z579,Z579⟩,Z1401,Z2229,Z3319⟩,⟨Z723,(R u127 (R u95 Z1586 95) 127),Z2370,Z3644⟩,⟨(R u82 Z1007 82),Z1854,(R (R Z2721 u55 55) u61 61),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R Z3915 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1070 u81 81),Z1905,Z2768⟩,⟨⟨(R u65 Z440 65),Z4061,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1280,(R Z2115 u97 97),(R u63 (R u59 Z3024 59) 63)⟩,⟨Z622,Z1441,Z2267,Z3463⟩,⟨Z793,Z1649,(R (R Z2482 u111 111) u128 128),Z3739⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3939,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1113 82),Z1955,(R Z2805 u114 114)⟩,⟨⟨Z512,Z4108,Z512,Z512⟩,(R u82 Z1325 82),(R u98 Z2154 98),Z3091⟩,⟨Z651,Z1501,(R (R Z2325 u111 111) u125 125),Z3525⟩,⟨(R u82 Z907 82),Z1780,(R u59 Z2614 59),Z3800⟩⟩,⟨⟨⟨Z281,Z3965,Z281,Z281⟩,(R u95 Z1160 95),Z2016,(R u59 Z2916 59)⟩,⟨⟨Z547,Z4128,Z547,Z547⟩,Z1370,Z2200,Z3220⟩,⟨Z698,Z1538,Z2356,Z3613⟩,⟨(R Z966 u81 81),(R u98 Z1826 98),Z2679,Z3847⟩⟩,⟨⟨⟨Z345,Z4039,Z345,Z345⟩,Z1215,(R Z2062 u72 72),Z2978⟩,⟨⟨Z593,Z4161,Z593,Z593⟩,Z1411,Z2240,Z3328⟩,⟨(R (R Z748 u31 31) u47 47),(R u127 (R u95 Z1594 95) 127),Z2376,Z3661⟩,⟨(R u82 Z1011 82),(R Z1875 u33 33),Z2732,Z3879⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
