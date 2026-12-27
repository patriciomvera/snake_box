import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s798063 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1405154423310975000) (lf 3490079) (lf 9518817198302440800262)) (node (lf 10134659219) (lf 5973352521) (lf 9664593936) (lf 10134659219)) (node (lf 8117414155484147122316) (lf 1761367) (lf 1335420) (lf 8117414155484147122316)) (node (lf 129205167038635) (lf 127008828350631) (lf 14630748250) (lf 129205167038635))) (node (node (lf 11208417415) (lf 68723570860077) (lf 3342663) (lf 11208417415)) (node (lf 10268893331) (lf 1679437) (lf 10201464856) (lf 10268893331)) (node (lf 53328528777241) (lf 66526963769429) (lf 117660227125306) (lf 53328528777241)) (node (lf 15906349229) (lf 130307900154029) (lf 15436021862) (lf 15906349229))) (node (node (lf 13624500363) (lf 614467) (lf 3162467) (lf 13624500363)) (node (lf 1253401) (lf 1712209) (lf 95668115193886) (lf 1253401)) (node (lf 1859747) (lf 120410617757850) (lf 1876163) (lf 1859747)) (node (lf 11879702673) (lf 7584161841) (lf 11879702673) (lf 11879702673))) (node (node (lf 96217938911371) (lf 1026937276964864194) (lf 3416479) (lf 96217938911371)) (node (lf 102814874558603) (lf 120410953375891) (lf 11678277678) (lf 102814874558603)) (node (lf 15503581351) (lf 106994141370980030466244642) (lf 13825441870) (lf 15503581351)) (node (lf 12148170901) (lf 1693419987324829752) (lf 12148170901) (lf 12148170901)))) (node (node (node (lf 1597575) (lf 1515673) (lf 3326245) (lf 1597575)) (node (lf 12013723795) (lf 13490512009) (lf 85772107743256) (lf 12013723795)) (node (lf 1288047087694561294) (lf 1540278906820018198) (lf 117659421818926) (lf 1288047087694561294)) (node (lf 129205167022219) (lf 127008761233574) (lf 917600) (lf 129205167022219))) (node (node (lf 900812294652502150) (lf 12685107357) (lf 3359063) (lf 900812294652502150)) (node (lf 118208171548823) (lf 15906480331) (lf 10940022812) (lf 118208171548823)) (node (lf 88521357598865) (lf 119311441666201) (lf 126456320278586) (lf 88521357598865)) (node (lf 11142049619144025096206) (lf 925799) (lf 16241279088) (lf 11142049619144025096206))) (node (node (lf 1171471) (lf 1663171) (lf 3359091) (lf 1171471)) (node (lf 7969822190145161576584) (lf 101553901283135817486237712) (lf 113260301500446) (lf 7969822190145161576584)) (node (lf 1482915) (lf 53332555816989) (lf 1597552) (lf 1482915)) (node (lf 1466419) (lf 133605898215603) (lf 1466419) (lf 1466419))) (node (node (lf 113810124955783) (lf 118211393167559) (lf 85771570872336) (lf 113810124955783)) (node (lf 102815008776331) (lf 8929188018558074372242) (lf 14362001443) (lf 102815008776331)) (node (lf 3825606697) (lf 8929278099347788546210) (lf 15369683030) (lf 3825606697)) (node (lf 16443220149) (lf 1711436585126035516) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 1597587) (lf 102816351084699) (lf 3359035) (lf 1597587)) (node (lf 14161436819) (lf 15638143177) (lf 102264782405656) (lf 14161436819)) (node (lf 87971601760398) (lf 118761685827734) (lf 126455514972206) (lf 87971601760398)) (node (lf 7315267629) (lf 1925227) (lf 15435874405) (lf 7315267629))) (node (node (lf 10403029131) (lf 1548473) (lf 3440987) (lf 10403029131)) (node (lf 10671546515) (lf 15906611405) (lf 119857237147676) (lf 10671546515)) (node (lf 10805813393) (lf 1558296054712647754) (lf 12483264570) (lf 10805813393)) (node (lf 96768768688270) (lf 876591) (lf 1015928) (lf 96768768688270))) (node (node (lf 87420906365067) (lf 11953940565911115726914) (lf 3408249) (lf 87420906365067)) (node (lf 50031738724379) (lf 1728595) (lf 10604027934) (lf 50031738724379)) (node (lf 1482925) (lf 121510733389981) (lf 117661569302606) (lf 1482925)) (node (lf 12550824083) (lf 133605831098546) (lf 12550824083) (lf 12550824083))) (node (node (lf 7600842263877932630150) (lf 127008023109831) (lf 102264245534736) (lf 7600842263877932630150)) (node (lf 120409073868939) (lf 14564368595) (lf 1876003) (lf 120409073868939)) (node (lf 11342766217) (lf 958565) (lf 133055269191766) (lf 11342766217)) (node (lf 12416606359) (lf 3514795) (lf 12416606359) (lf 12416606359)))) (node (node (node (lf 13355786375) (lf 103366643761306) (lf 3350935) (lf 13355786375)) (node (lf 954862087519248530) (lf 129207314800843) (lf 119856968712216) (lf 954862087519248530)) (node (lf 53328528793629) (lf 66526963769431) (lf 11677925422) (lf 53328528793629)) (node (lf 15906218155) (lf 1062978719843958954) (lf 1876092) (lf 15906218155))) (node (node (lf 11476787339) (lf 1515681) (lf 3440993) (lf 11476787339)) (node (lf 118208171532423) (lf 114363102478534) (lf 10469900316) (lf 118208171532423)) (node (lf 811043) (lf 120960977617098) (lf 14362894422) (lf 811043)) (node (lf 62125695672337) (lf 7584194665) (lf 62125695672337) (lf 62125695672337))) (node (node (lf 96216999387271) (lf 1679561) (lf 3187075) (lf 96216999387271)) (node (lf 102815008792731) (lf 133605361361107) (lf 10604118046) (lf 102815008792731)) (node (lf 127005338443943) (lf 1585320401323032608) (lf 126457662455886) (lf 127005338443943)) (node (lf 8929061900174174208146) (lf 134705476960436) (lf 8929061900174174208146) (lf 8929061900174174208146))) (node (node (lf 6493974569610265067656) (lf 7896134315035445444742) (lf 119856431841296) (lf 6493974569610265067656)) (node (lf 85837127663781805736280076) (lf 14832836821) (lf 917539) (lf 85837127663781805736280076)) (node (lf 102816082665643) (lf 2007269) (lf 15369715802) (lf 102816082665643)) (node (lf 12349489302) (lf 3490077) (lf 12349489302) (lf 12349489302))))) (node (node (node (node (lf 1138823) (lf 1515701) (lf 3522847) (lf 1138823)) (node (lf 12013707411) (lf 14027399367) (lf 133050571571216) (lf 12013707411)) (node (lf 8117414157133615890572) (lf 1540279456911474758) (lf 102266258800686) (lf 8117414157133615890572)) (node (lf 129204227498123) (lf 127558852821190) (lf 1876064) (lf 129204227498123))) (node (node (lf 13355901063) (lf 68723570860061) (lf 3162443) (lf 13355901063)) (node (lf 118207768879251) (lf 5436448781) (lf 10201530392) (lf 118207768879251)) (node (lf 53328528777233) (lf 66526963769417) (lf 119859250413626) (lf 53328528777233)) (node (lf 15906218125) (lf 130307833233612) (lf 15436054630) (lf 15906218125))) (node (node (lf 86321394720907) (lf 680003) (lf 3309923) (lf 86321394720907)) (node (lf 6789122479188201341064) (lf 62128917192783) (lf 102265185058846) (lf 6789122479188201341064)) (node (lf 10773348927599370633250) (lf 1810525) (lf 15435874371) (lf 10773348927599370633250)) (node (lf 11879686289) (lf 13577312604388730732592) (lf 11879686289) (lf 11879686289))) (node (node (lf 113810124955787) (lf 1630279) (lf 3441021) (lf 113810124955787)) (node (lf 120407060603019) (lf 133605092909203) (lf 12483584058) (lf 120407060603019)) (node (lf 127005338427527) (lf 133606435250403) (lf 119861129461846) (lf 127005338427527)) (node (lf 16443154611) (lf 1711436585663037532) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 1335435) (lf 12416622745) (lf 3408175) (lf 1335435)) (node (lf 14161207443) (lf 14564335817) (lf 86871619387416) (lf 14161207443)) (node (lf 88521357615247) (lf 118211661586583) (lf 119858445107246) (lf 88521357615247)) (node (lf 6862972516324592599178) (lf 1908841) (lf 16241279072) (lf 6862972516324592599178))) (node (node (lf 1006739467) (lf 12685058205) (lf 3424599) (lf 1006739467)) (node (lf 10268893319) (lf 13758980237) (lf 95667980976156) (lf 10268893319)) (node (lf 10805829785) (lf 119311374647496) (lf 12483166266) (lf 10805829785)) (node (lf 97318524510375) (lf 925775) (lf 983152) (lf 97318524510375))) (node (node (lf 25840603766799) (lf 1728707) (lf 3506547) (lf 25840603766799)) (node (lf 1269787) (lf 114912858316945) (lf 117658348077086) (lf 1269787)) (node (lf 1417385) (lf 68725718605853) (lf 16241942642) (lf 1417385)) (node (lf 12550840499) (lf 134156727894226) (lf 12550840499) (lf 12550840499))) (node (node (lf 113811198697607) (lf 127007486189767) (lf 86871082516496) (lf 113811198697607)) (node (lf 120407194820747) (lf 8929206032956583854226) (lf 14362632278) (lf 120407194820747)) (node (lf 7046897705) (lf 1876069) (lf 126458199326806) (lf 7046897705)) (node (lf 16443154581) (lf 3162371) (lf 16443154581) (lf 16443154581)))) (node (node (node (lf 873787397950750854) (lf 846779546229620890) (lf 3391803) (lf 873787397950750854)) (node (lf 1220629) (lf 1663051) (lf 13087473688) (lf 1220629)) (node (lf 87421510402190) (lf 118211594469526) (lf 128654538260526) (lf 87421510402190)) (node (lf 11879686315) (lf 129207851638955) (lf 15436914790) (lf 11879686315))) (node (node (lf 11476770955) (lf 1548465) (lf 3318163) (lf 11476770955)) (node (lf 118208171532435) (lf 15906480269) (lf 10469769244) (lf 118208171532435)) (node (lf 10805780625) (lf 1558296054712647706) (lf 13825065027) (lf 10805780625)) (node (lf 96768768655502) (lf 843855) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 96216999387275) (lf 1646787) (lf 3424633) (lf 96216999387275)) (node (lf 50031738740763) (lf 63228026216531) (lf 15369224222) (lf 50031738740763)) (node (lf 1026919682631073954) (lf 121510666338508) (lf 119860592590926) (lf 1026919682631073954)) (node (lf 16308986035) (lf 2007157) (lf 16308986035) (lf 16308986035))) (node (node (lf 97316511015053) (lf 118211393151111) (lf 13087408144) (lf 97316511015053)) (node (lf 8043492070650799079562) (lf 14832804051) (lf 1876131) (lf 8043492070650799079562)) (node (lf 15637749927) (lf 1876195) (lf 14362280022) (lf 15637749927)) (node (lf 12416508055) (lf 3547567) (lf 12416508055) (lf 12416508055)))) (node (node (node (lf 10134610055) (lf 102816283967642) (lf 3178821) (lf 10134610055)) (node (lf 1237015) (lf 120410416439435) (lf 10201333784) (lf 1237015)) (node (lf 18144022437905) (lf 53332287348761) (lf 11677958190) (lf 18144022437905)) (node (lf 12685025453) (lf 129758144315562) (lf 128658296356966) (lf 12685025453))) (node (node (lf 13624270987) (lf 1450145) (lf 3490145) (lf 13624270987)) (node (lf 14429708439) (lf 114363102478478) (lf 10469965852) (lf 14429708439)) (node (lf 1368227) (lf 990912328639266970) (lf 14631329882) (lf 1368227)) (node (lf 11879702701) (lf 7584194641) (lf 11879702701) (lf 11879702701))) (node (node (lf 113809185431687) (lf 1745097) (lf 3219847) (lf 113809185431687)) (node (lf 120407194837147) (lf 120410819158163) (lf 133051511095326) (lf 120407194837147)) (node (lf 15503532199) (lf 1585320401054597152) (lf 13825343566) (lf 15503532199)) (node (lf 1482805) (lf 1693419988130267224) (lf 1482805) (lf 1482805))) (node (node (lf 7674638256168252850316) (lf 8486430125394151096454) (lf 9664462864) (lf 7674638256168252850316)) (node (lf 6936696433977169445004) (lf 16443449557) (lf 1335408) (lf 6936696433977169445004)) (node (lf 96218878664843) (lf 1892455) (lf 126458467762266) (lf 96218878664843)) (node (lf 12349390998) (lf 3359007) (lf 12349390998) (lf 12349390998))))) (node (node (node (node (lf 1204359) (lf 12416622745) (lf 3178789) (lf 1204359)) (node (lf 14161191059) (lf 14564270279) (lf 9664659472) (lf 14161191059)) (node (lf 1288047087694594070) (lf 1540279456911474710) (lf 13087653934) (lf 1288047087694594070)) (node (lf 129205167055019) (lf 127558852821158) (lf 15435874400) (lf 129205167055019))) (node (node (lf 13356032135) (lf 12685107381) (lf 3342667) (lf 13356032135)) (node (lf 87421443301511) (lf 7315628109) (lf 10201563160) (lf 87421443301511)) (node (lf 53328528744465) (lf 66526963769369) (lf 12483035194) (lf 53328528744465)) (node (lf 8707709976289488486540) (lf 130307430383788) (lf 15704391786) (lf 8707709976289488486540))) (node (node (lf 95117487743115) (lf 811075) (lf 3342691) (lf 95117487743115)) (node (lf 7969822190145161576596) (lf 53331750412305) (lf 10603749406) (lf 7969822190145161576596)) (node (lf 1384611) (lf 53332555817037) (lf 15436636262) (lf 1384611)) (node (lf 11879653521) (lf 1666395641519816786) (lf 11879653521) (lf 11879653521))) (node (node (lf 113811198697611) (lf 56630687948871) (lf 3383707) (lf 113811198697611)) (node (lf 120409073885339) (lf 133605361344659) (lf 1597603) (lf 120409073885339)) (node (lf 15503515783) (lf 8634112179769926238370) (lf 14362083414) (lf 15503515783)) (node (lf 12685090997) (lf 1711436585663037500) (lf 12685090997) (lf 12685090997)))) (node (node (node (lf 1597579) (lf 12416524441) (lf 3506479) (lf 1597579)) (node (lf 12013756563) (lf 15638077641) (lf 10939990040) (lf 12013756563)) (node (lf 87971601793174) (lf 118761685926086) (lf 11677728814) (lf 87971601793174)) (node (lf 8633859947400709554314) (lf 66528037642343) (lf 983136) (lf 8633859947400709554314))) (node (node (lf 5033385995) (lf 12684992669) (lf 3359067) (lf 5033385995)) (node (lf 118207768879239) (lf 14832771277) (lf 13087506460) (lf 118207768879239)) (node (lf 10805829777) (lf 119311240331416) (lf 133053390143546) (lf 10805829777)) (node (lf 97318524477583) (lf 925743) (lf 1015920) (lf 97318524477583))) (node (node (lf 43433863553039) (lf 1859779) (lf 3252619) (lf 43433863553039)) (node (lf 32437673631771) (lf 114912858284177) (lf 119857371365406) (lf 32437673631771)) (node (lf 1482921) (lf 68725987057693) (lf 1597560) (lf 1482921)) (node (lf 12148170899) (lf 134156727894194) (lf 12148170899) (lf 12148170899))) (node (node (lf 113811198828687) (lf 113812943986823) (lf 10939924496) (lf 113811198828687)) (node (lf 120409073901723) (lf 6241820755) (lf 14631067738) (lf 120409073901723)) (node (lf 11879653543) (lf 827491) (lf 128657222615126) (lf 11879653543)) (node (lf 9002857885867424759956) (lf 3326211) (lf 9002857885867424759956) (lf 9002857885867424759956)))) (node (node (node (lf 1543626759) (lf 103366643826858) (lf 3506491) (lf 1543626759)) (node (lf 99516339658901) (lf 99740291179273090748661770) (lf 113259898847256) (lf 99516339658901)) (node (lf 1318945) (lf 1777753) (lf 11677859886) (lf 1318945)) (node (lf 12684992683) (lf 129758144512202) (lf 917605) (lf 12684992683))) (node (node (lf 13624254603) (lf 1548449) (lf 3375457) (lf 13624254603)) (node (lf 14429642899) (lf 1695823) (lf 15369207836) (lf 14429642899)) (node (lf 725166411895472272) (lf 1558296054712582170) (lf 13826023502) (lf 725166411895472272)) (node (lf 96218677297294) (lf 843823) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 113809185431691) (lf 1679555) (lf 3449251) (lf 113809185431691)) (node (lf 87421711769747) (lf 133605092925651) (lf 126454441230366) (lf 87421711769747)) (node (lf 1368103) (lf 1585320401323098192) (lf 13825212494) (lf 1368103)) (node (lf 16308920467) (lf 68727597867123) (lf 16308920467) (lf 16308920467))) (node (node (lf 97316510998665) (lf 127007486173319) (lf 113259361976336) (lf 97316510998665)) (node (lf 8043618172539877081226) (lf 16443416787) (lf 15435874339) (lf 8043618172539877081226)) (node (lf 15637815465) (lf 1908965) (lf 14362312790) (lf 15637815465)) (node (lf 12013854871) (lf 3383707) (lf 12013854871) (lf 12013854871)))) (node (node (node (lf 11208351879) (lf 1548349) (lf 3227973) (lf 11208351879)) (node (lf 47830836387863) (lf 129206509461643) (lf 15369175064) (lf 47830836387863)) (node (lf 53328528793625) (lf 66526426882121) (lf 13087752250) (lf 53328528793625)) (node (lf 15906250925) (lf 129207784521898) (lf 15435956326) (lf 15906250925))) (node (node (lf 11476885643) (lf 103366442483872) (lf 3514795) (lf 11476885643)) (node (lf 14429642887) (lf 114363102445710) (lf 10469998620) (lf 14429642887)) (node (lf 1400995) (lf 120960977617050) (lf 1597536) (lf 1400995)) (node (lf 97318524526737) (lf 7584194609) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 113810124972175) (lf 1745101) (lf 3375485) (lf 113810124972175)) (node (lf 102814874558611) (lf 133604958691475) (lf 10604183582) (lf 102814874558611)) (node (lf 127004935774343) (lf 1859683) (lf 133054732320846) (lf 127004935774343)) (node (lf 12416622771) (lf 1693419988130267192) (lf 12416622771) (lf 12416622771))) (node (node (lf 1543675923) (lf 8486466154191170060422) (lf 15369109520) (lf 1543675923)) (node (lf 8117288054694580748428) (lf 16443482325) (lf 16241680498) (lf 8117288054694580748428)) (node (lf 129204361732267) (lf 57731273482311) (lf 14630649946) (lf 129204361732267)) (node (lf 11946737814) (lf 3408159) (lf 11946737814) (lf 11946737814))))) (node (node (node (node (lf 1335431) (lf 1515689) (lf 3195173) (lf 1335431)) (node (lf 10403111059) (lf 15638012103) (lf 9664692240) (lf 10403111059)) (node (lf 1288047087694594062) (lf 1540279456911376406) (lf 113261375242286) (lf 1288047087694594062)) (node (lf 129204361715851) (lf 127558852591782) (lf 15704342624) (lf 129204361715851))) (node (node (lf 900812294115631238) (lf 12685107373) (lf 3244369) (lf 900812294115631238)) (node (lf 10671562903) (lf 14027432139) (lf 86871887822876) (lf 10671562903)) (node (lf 10805829789) (lf 119311441764505) (lf 15369453626) (lf 10805829789)) (node (lf 1433647) (lf 925803) (lf 15704457322) (lf 1433647))) (node (node (lf 918828891648401546) (lf 1630403) (lf 3375473) (lf 918828891648401546)) (node (lf 7969822186296669536392) (lf 62128917192721) (lf 13087522846) (lf 7969822186296669536392)) (node (lf 1417379) (lf 68725987057755) (lf 917571) (lf 1417379)) (node (lf 797232803100295312) (lf 1666395641519816754) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 96217938911367) (lf 98531217785703672605851654) (lf 83572547584016) (lf 96217938911367)) (node (lf 102815008776339) (lf 8043744303020015894674) (lf 13825761358) (lf 102815008776339)) (node (lf 8486285992611741450374) (lf 8929260084949279064226) (lf 14362124374) (lf 8486285992611741450374)) (node (lf 16443187381) (lf 1711436585662906428) (lf 16443187381) (lf 16443187381)))) (node (node (node (lf 1335443) (lf 1414163272303001626) (lf 3211577) (lf 1335443)) (node (lf 14161240211) (lf 14027399305) (lf 95667712540696) (lf 14161240211)) (node (lf 87971601793166) (lf 118761685926038) (lf 15369355310) (lf 87971601793166)) (node (lf 4094042157) (lf 128108407095464) (lf 1015904) (lf 4094042157))) (node (node (lf 9597722763) (lf 851282596235411612) (lf 3391835) (lf 9597722763)) (node (lf 14429659287) (lf 15906513101) (lf 113260167282716) (lf 14429659287)) (node (lf 10805813401) (lf 1794139) (lf 12483231802) (lf 10805813401)) (node (lf 96768768688294) (lf 876647) (lf 16241328242) (lf 96768768688294))) (node (node (lf 43433863667727) (lf 630857) (lf 3375481) (lf 43433863667727)) (node (lf 50029859676187) (lf 114912656949392) (lf 10603986974) (lf 50029859676187)) (node (lf 1876137) (lf 121510733455517) (lf 1597564) (lf 1876137)) (node (lf 16308936883) (lf 134156727763122) (lf 16308936883) (lf 16308936883))) (node (node (lf 6420178585566483398790) (lf 127008023060679) (lf 95667175669776) (lf 6420178585566483398790)) (node (lf 120409073868947) (lf 7852433429) (lf 1335392) (lf 120409073868947)) (node (lf 12416524455) (lf 860261) (lf 14362214486) (lf 12416524455)) (node (lf 12416606375) (lf 3350935) (lf 12416606375) (lf 12416606375)))) (node (node (node (lf 4764917767) (lf 103366643826842) (lf 3522875) (lf 4764917767)) (node (lf 954862087250813074) (lf 129206509478091) (lf 117657945423896) (lf 954862087250813074)) (node (lf 18144022470673) (lf 66526426882133) (lf 133052584837166) (lf 18144022470673)) (node (lf 11611234445) (lf 129758144512170) (lf 1876080) (lf 11611234445))) (node (node (lf 10403045515) (lf 1515697) (lf 3408225) (lf 10403045515)) (node (lf 10671546503) (lf 113813078204559) (lf 126454307012636) (lf 10671546503)) (node (lf 352291) (lf 120410684874907) (lf 14362001475) (lf 352291)) (node (lf 62125695688721) (lf 647215) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 87420906365063) (lf 1745091) (lf 3506553) (lf 87420906365063)) (node (lf 87421711769739) (lf 118211795902611) (lf 128653464518686) (lf 87421711769739)) (node (lf 11745435815) (lf 1585320401323098144) (lf 13825253454) (lf 11745435815)) (node (lf 133603213598867) (lf 68727597867061) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 114910844559501) (lf 127008023044231) (lf 117657408552976) (lf 114910844559501)) (node (lf 85837127663781805736280084) (lf 14295916693) (lf 15436374118) (lf 85837127663781805736280084)) (node (lf 15637881001) (lf 1941733) (lf 14630518874) (lf 15637881001)) (node (lf 12349489318) (lf 3391773) (lf 12349489318) (lf 12349489318)))) (node (node (node (lf 13355835527) (lf 68723570860085) (lf 3293509) (lf 13355835527)) (node (lf 87421443301523) (lf 129207314768011) (lf 126454038577176) (lf 87421443301523)) (node (lf 53328528793617) (lf 66526426882073) (lf 113262180548666) (lf 53328528793617)) (node (lf 12684992653) (lf 1941613) (lf 133056342933606) (lf 12684992653))) (node (node (lf 13624369291) (lf 581699) (lf 3539297) (lf 13624369291)) (node (lf 7895918115861830975622) (lf 113813011087502) (lf 10940039198) (lf 7895918115861830975622)) (node (lf 1466531) (lf 120960977551514) (lf 1876035) (lf 1466531)) (node (lf 11879702697) (lf 7584161873) (lf 11879702697) (lf 11879702697))) (node (node (lf 113811198713999) (lf 1876181) (lf 3391869) (lf 113811198713999)) (node (lf 120407060603027) (lf 133605361377491) (lf 10604216350) (lf 120407060603027)) (node (lf 11745419399) (lf 106993846205060452603936802) (lf 13825409102) (lf 11745419399)) (node (lf 12685058227) (lf 1693419988130136120) (lf 12685058227) (lf 12685058227))) (node (node (lf 1812127763) (lf 5436416071) (lf 126453501706256) (lf 1812127763)) (node (lf 8117414157133615939732) (lf 16443416725) (lf 1335416) (lf 8117414157133615939732)) (node (lf 102815948431499) (lf 7047274567) (lf 14630715482) (lf 102815948431499)) (node (lf 1515577) (lf 3440927) (lf 1515577) (lf 1515577))))))
set_option maxRecDepth 65536 in
private def p798063 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15622d9c2df0619 0x9822acc3a90756 0xa0c15d45b58516 0xeb428845b7857e) (w 0xed428a45b98b3a 0xfea2dcc5b90752 0xc9424f43fb88ca 0x162419284a08b77)) (q (w 0xb2c15d45bd8b56 0x16122dfc05f0597 0x114a2ddc5a10b76 0xa2c19645c188aa) (w 0x17161b183828b87 0x10e2194c32904c1 0x114e22985c788aa 0x172e1ef85c986b6))) (q (q (w 0x10d22e6c38d07b5 0x174608485cf87f6 0x11fa208c4650821 0xce22e9c59d058e) (w 0x5cc1c745d58532 0x176600d82bc8baf 0x176e15e82a70b69 0x177605081d503f1)) (q (w 0x7e2201c3f30805 0x74c10a45df83a6 0x178e13182be8bc3 0x1796163812506b5) (w 0x179e1d383af0b39 0xafa2f4c0d3020d 0x75c00945db8bb6 0x2ec08941d7827e)))) (q (q (q (w 0xc3c17d83ca8bd7 0x79c1ec45ed85aa 0xf5c10f83e483cf 0xa0c1458310843f) (w 0x17be11c811087cb 0x54a2f8c1610709 0x118421b420b8416 0x2a408645f388be)) (q (w 0x4a054c4c10a12 0x10ea275c53909d6 0x173c1ac443b887a 0x17de232842c8beb) (w 0x118420945f9886a 0x14ec27680128827 0x14ee2fb845c89db 0x153e280854f0025))) (q (q (w 0x13be277853d0025 0x138e28e84e30025 0x82a28ec2710571 0xc9c194420b841a) (w 0xc9e2798012841b 0xffc194c4550855 0x11942144455860e 0x82405380c289e7)) (q (w 0x5ee0bd81b08a7b 0x117a2fdc4f30869 0xfc420045fd88c2 0x100620d825087e3) (w 0x14062cc850102a5 0x166626c83ab0991 0xfbe0a183ef0811 0x432204c0650369))))) (q (q (q (q (w 0x14f204fc0e7013e 0xf410a453d8256 0x4fc0fe45ff842e 0x39c27646018276) (w 0xc4a301c0ed01d2 0x44a302c2470496 0xd8c1cb460780da 0x182e230842e8c13)) (q (w 0xaf415c803b00dd 0x9f6123827c80df 0x152222ac4550211 0xce2306c5450752) (w 0xe9c26b460f8536 0x5841c344d789b2 0x91c12683888c23 0x138428280128c27))) (q (q (w 0x181430080128c2b 0x14d427380128c03 0x2660f0809889cf 0x14d625980cf0aed) (w 0x185e1b983790795 0xa5c0be83a10731 0x59e09d81668733 0xebe1d783a90b49)) (q (w 0x186611281cb0429 0x186e05081d103f1 0x16962d283b10a29 0x16941d683a70a25) (w 0x142418c85188a27 0x163c1a585768b4b 0xabc1d2461d8966 0x974167461f86ee)))) (q (q (q (w 0x9d415e462184b6 0x189623284488c47 0x189e05c80b30025 0xfaa228c5fd08a1) (w 0xa0c13e43eb88b2 0x105a13ec2bf0576 0xdcc1b343f387e6 0x1a408843678282)) (q (w 0x18a614c82be882f 0x18ae01c803b0739 0x18b601e8039021d 0x18be07782e10681) (w 0x6560ca819b0361 0x66e124824b0681 0x1852211c4590845 0xd02318c06900da))) (q (q (w 0x9c415f463385be 0x6c401e810e8c6b 0x8401283128c6f 0xc3c17c82608c73) (w 0xc4a1f2c2ad07ca 0x11241e2463b84e6 0x61c0da43f587ea 0x18f603682be8893)) (q (w 0x7f40fc816f02cd 0x124c24680128c7f 0x41f5841a891b 0x7a41ec43eb84a2) (w 0x5160a280128927 0x7f2320c051021d 0x2c4086464383a6 0x191e0e9821a8c8b)))))) (q (q (q (q (q (w 0xd6a1b2c37306c9 0xbf41e54649858e 0x191e0c486468c97 0xd5a326c2990571) (w 0xd0c082864f8b9e 0xb7c31983390196 0x194e04e81048ca3 0xd9a32ac1d307a1)) (q (w 0x7340fc46578702 0x196e23083fc8cb3 0x6600c82890051 0x17ee18385fb06b5) (w 0x10ba32ec0d30209 0x34c19a865d0cb6 0x78c0f48214866b 0x196e2e7835a885f))) (q (q (w 0xf8232fc0cd0209 0xe3419285c98b92 0x198e13883128cc3 0x199615e801d00dd) (w 0x199e01f80370575 0x17e619985f906ad 0xa541f684190849 0x74c1e644258002)) (q (w 0x10ac2e383568cd3 0x171e32d81048857 0x48426080d70955 0x474247466b823a) (w 0x19be0ea80128cdb 0xe3c1c180250709 0x9741b183a50296 0x19ce1d485148ce3)))) (q (q (q (w 0xf8a33ac0af091d 0x6240eb46778be6 0x19e614e866e83af 0xb3a33dc0bd061d) (w 0x7c15c467d8266 0x6c15f467f8576 0x83a340c63b04e6 0xdfc18346838446)) (q (w 0x846108818a8d0b 0x1452343c15b0709 0x1a2e28386898756 0xf2c17d830d04e2) (w 0x9e2346c5b906c6 0xe3c1ce83830cf2 0xe941b1814b0332 0x19c412e85050d1a))) (q (q (w 0xd8c1e884e10a1e 0x78c1ec46718b72 0x13020f1c3cb07a2 0x173c083467980ba) (w 0x34c163811f06b2 0x18c02a84c108de 0xaec33f80490026 0x140e281850509c2)) (q (w 0x173e01c81d70315 0x7dc0fc802102cd 0x84601e82108d1b 0x16e4347c36303c5) (w 0x1302338c50f0ce2 0x106a348c46f023e 0x106e128844108b2 0x45408c80fd0955))))) (q (q (q (q (w 0x1a5610381f68d27 0xe841ce8211067d 0xb6413082a90562 0x1074128421186c6) (w 0x1a4c33c82ba883b 0xb1c065850708de 0xd541ab83330586 0x11842328437085a)) (q (w 0x7ac1f1845f08ba 0xd1c28783d307b2 0xeac283442d8a36 0x244173851d0cf3) (w 0xb44282842d079a 0x312216c363065e 0x10dc1858359022a 0x117c1c784610706))) (q (q (w 0xf640f583e3029a 0x54a0f5c3d303ce 0xd8c343445f839e 0xe2418581fa8d0f) (w 0x117c105868702e6 0x141c16181eb079a 0x1694192851d091e 0x146c1a3842d062a)) (q (w 0xac415783a10566 0x143c27082610552 0xd8c338839f0a0a 0x7ae28c85150b72) (w 0x94009829d04f1 0xe3c1ce8383070a 0xd52105c14b0332 0x140c23282c1086a)))) (q (q (q (w 0x9d418181d70852 0x1a1c0b9838904c6 0x141428784e108be 0x75e1b1839d0a2a) (w 0xe0c1c2802504f1 0xe22281c38b085b 0x4c0ae869384ea 0x117c0eb815d853a)) (q (w 0x142428a82d10cf2 0x82c17a83cd0b4a 0x19c40f582dd05aa 0x143c28285b906c6) (w 0x4541ad41d789c2 0x119416080fd086a 0x10a415d803d0066 0x9d418185cf0026))) (q (q (w 0x1a1c0b9838904c6 0x117c0ae8363073a 0xd24255867906c6 0x16941e6820b03ae) (w 0xbdc17a82f30a12 0x13840f582dd05aa 0x19c416885050a1e 0xce28a85b906c6)) (q (w 0x5761c185d70711 0x4c1ed867f0a05 0xcfc1e6803d07a6 0xac417282df0422) (w 0x984154839d055e 0x1194227836305b2 0x14242d283030852 0x1384019850b05be))))))) (q (q (q (q (q (q (w 0x146433882d10a0a 0x16e41b1815d04c6 0x1302019c50d0a1e 0x189c05181d78cda) (w 0x7ae28284e10026 0xc3418980af0659 0x84620f82508417 0xd02128c45307b5)) (q (w 0xc9433a42d981e2 0x10a63398510883f 0x57434582750cdd 0x104282850f09c2) (w 0x1196138830c88bf 0xe541e8845f0c11 0x117e2dc803306c6 0x2621b3c24d06cd))) (q (q (w 0x91c32b40998106 0xd960a0836489c3 0xb9a0ecc13f03b1 0x5041b442e78496) (w 0x9e6123827886d3 0x62a175c24b05d5 0x4f40c6418b827a 0xba612582e8831b)) (q (w 0x79a13dc24704f5 0xde41ec41e786f2 0xe3e1ba838e87b3 0xe8a1d2c3770749) (w 0x18c31843a386ee 0x124e17e84928a07 0x99a14ac2410529 0x4e41af4267847e)))) (q (q (q (w 0x4e609c836086bf 0xf921b0c0610891 0x90421243e58c0a 0x46e08d865c8483) (w 0x50a000c3ed0001 0x101c0a143ed880a 0xfde23083f68287 0x11021fcc43d07f1)) (q (w 0x116c0a1440588b2 0x101e226841c8287 0x2108c4330421 0x4ec00940018832) (w 0x5260a480128277 0x4a0a0c1410025 0x4fc009413d827a 0x51e0a38012827f))) (q (q (w 0x4a20cc4bf0025 0x13f4009441d89ee 0x10ce27d8012884b 0x4a21ec4a90025) (w 0x11b4009444189fe 0x1e00381528027 0x54a005c00b02a5 0x13940a9400f801e)) (q (w 0xd7e122835e82a7 0xd7a09cc2450271 0xdb409c424586da 0xc9e2a083268273) (w 0xda21afc24d06c9 0xde4249436586e6 0x506126814086d3 0x10620a9c54102a5))))) (q (q (q (q (w 0x151420e436d898e 0x10762a584248833 0x10f2212c5490865 0x15342204433895a) (w 0x4e2398012887b 0x83a220c2630571 0x344341444d8826 0x2c003813e88b3)) (q (w 0x54401e818c88b7 0xff20c6c217042a 0x17041f0444d889a 0x11b6179864a88c3) (w 0x11ce1e682f507a1 0xb9a249c1070981 0xf641e744a98122 0x12fe0b281fa895b))) (q (q (w 0x13960ea80b103f1 0x13de05a80bd0c29 0xc1406582d10679 0x13f613b831289f7) (w 0x3441f3853b0665 0x6641d240d18446 0xe54288c39d09ff 0x150600e813a8a77)) (q (w 0x4422a2c03b0c29 0x1754289454980ae 0x199c33f86148a97 0xd2c0684337866e) (w 0x14ee14c853a81a3 0xbaa2a6c2d10661 0x173e188830d0116 0x18522ebc3630729)))) (q (q (q (w 0xce419f82e101c6 0x189e115800a8c13 0x7ac05c80ad03ad 0x75e05e84fc8173) (w 0x7ae1f385f306ad 0x143c347825b08bd 0x3c414f833e89fb 0x66412c83a48c63)) (q (w 0xd8c2eb839d0066 0xe2414383848067 0x9de13b8310850f 0x862325c5f50209) (w 0x1852070c18901c2 0xba2051c0ad0146 0x7e2056c33f011e 0xa4c2a64657811a))) (q (q (w 0xe9227ec03309fa 0x15361ce83950302 0x19b611381810431 0x19be12d826f0b9d) (w 0x982338c1d303ed 0x13fa1a7c351069e 0xd461ca839d0562 0x123c028812508dd)) (q (w 0x434054810f0172 0x2a608a85090982 0x88c1ac85f307d1 0x7740ec44ff869a) (w 0x5940eec1fd03f6 0x2cc30a4673816e 0xe8401e818a8ceb 0x16d233cc395073a)))))) (q (q (q (q (q (w 0xce22dac2f9055a 0x37c19e40ad815a 0x47404e85fa8d07 0x12fe05584be8bf7) (w 0x4e2156c2ad04c1 0x12a41e6441b8836 0x74c34644a98796 0x4e420283ec8d0f)) (q (w 0xcc414984408273 0xfb627985f70606 0x14ec1a8825d0159 0x11061388382880b) (w 0x19ac02e80b90221 0x49426080a908de 0x1752054c115023a 0xc0405440b985e2))) (q (q (w 0x12428184928153 0x108412782668927 0xb403f80010482 0xc0c1988333002e) (w 0x19d42604001860a 0x9cc2ec8310802f 0x90602a82be80ff 0x93e02d80550c29)) (q (w 0x99e20084230529 0x175214ac5d106b1 0x93a17ac2fd05ea 0xaec056833905b6) (w 0x1fc2a282bc85b7 0x99a03fc2710a3a 0xa64202402d805a 0x1006065849284cf)))) (q (q (q (w 0x26c00d8109002d 0x17dc19882d10626 0xd5c21f84350806 0x124106848f0152) (w 0xaf41498297053a 0x143c28282710a3a 0x5e18a86890a0e 0x9c403f808b0621)) (q (w 0xee41f1407f88ca 0x2106c3d507b6 0xe415d400185a6 0xfd21dcc29d073a) (w 0x574168843506ba 0xa2c2da854b06aa 0x16e4138851d0582 0x141c2878505062a))) (q (q (w 0x146428b83d50d12 0x2e617c80b88517 0x10e42fe85c10419 0x1fa1fac355086e) (w 0x5e3448507002e 0x173c16b824f0c41 0x146a03fc27108ca 0x1fc18a840587ea)) (q (w 0x1a2428385150a32 0x142c28b80170582 0x28c247407f8a1a 0x101418a83250622) (w 0xb0403f8635053a 0x1a242838271002e 0x145c28585190a1a 0xc4203fc5b90a2a))))) (q (q (q (q (w 0x143414583f5083e 0xb0413885190a2e 0x141c03f82990a3a 0x1002051c5150d12) (w 0xa642ea833f05c2 0x28e051851a8517 0x19fc0c5862f0c29 0xe541ce81990772)) (q (w 0xe740cc861f0532 0xa640518367072a 0x1fe344850700fe 0x117428a820d0a35) (w 0x141c16983ed089e 0xeec33b40a38d12 0x1304255811906ae 0x11bc16d805d069e))) (q (q (w 0x14141ea83f5058e 0x141c15d85170a1e 0x23c19b420d8d12 0xb6e14c85d5067e) (w 0x9ac28d820d0a29 0x28c28582990572 0x142434485070a2e 0xc0c24985e28147)) (q (w 0xcfc16880cb011e 0x1012106c2990baa 0x145c05185150582 0x143403f85a50b72) (w 0xf541f3407f8a32 0xcde146815c8147 0x144a1a7c45306ad 0x11441ed407f80fe)))) (q (q (q (w 0xfd41dd83bf07c6 0xb7413043bf87aa 0x9d4135861508be 0x5a16ec50f0a0a) (w 0x143c1b185c5066e 0x144c344850704e2 0xcde286807f002f 0xa6c26080a90ca1)) (q (w 0x2bc27b80bb091e 0x198c04d86890a0e 0x143419b850b05be 0x2a6344850700fe) (w 0x96c1f183d30951 0xb741aa815d0776 0xa5c14e843708ba 0xd8c019860b0bee))) (q (q (w 0x141c28a850f09fa 0x144c28d832f0d12 0x144c14c803284b7 0x2a412d850b0067) (w 0x143403f86890a0e 0xa7415d40a98b72 0xb76127861504b7 0xcbe17180b5061d)) (q (w 0xb3415e826d05b9 0x5c285426d849e 0x1a2428382710b66 0x2a42dc85a5062a) (w 0xb2a00bc50d00fe 0x9b41278261052e 0x203fc50f0a0a 0xd5c21a84f30bee)))))))) (q (q (q (q (q (q (q (w 0xafc201828a8003 0x18241ad8273087e 0xd0c16d82990582 0xd1c285834d0956) (w 0x1a24283850d002e 0x19e429d40a98a26 0xafc00d827706ce 0xcfc30480e504e6)) (q (w 0xc54289826d8532 0xd3425583430152 0x5c28d83470a16 0x2a634485070a1a) (w 0x18541278275057d 0xd9c04780e30c42 0xa64133833f015a 0x144c056c2db0baa))) (q (q (w 0xd0c34485070152 0xd3425583470a16 0x2a628d850d002e 0x10d420184f30419) (w 0xb04286835b087e 0x141c00b834305b6 0x2f431d420d8d12 0x183c19e80df0c2a)) (q (w 0xd34255834305be 0x142c05486890a0e 0x143400b851b068e 0x93e17286828153) (w 0x2a4284820d0a25 0x143428d83470a16 0x143405485a5002e 0x83617882ea8153)))) (q (q (q (w 0x9de04780870cc5 0xa2e1c1829102b9 0x9b2128c25106b5 0x1a4205cc0ad0172) (w 0xcfc17080db00fe 0x175414c80ad0172 0x12ac1a185130a1a 0xd1c28580a9069a)) (q (w 0x1a24283850d002e 0xd1c28580330a36 0x141c28680170a36 0xc1200bc4290d12) (w 0xb4c181403385a6 0x2a606a864480ff 0x7aa056c1d903f1 0x11a05cc34d0246))) (q (q (w 0x22c09d40d58556 0xd8c1ce40db8042 0xc4417885da83d7 0x6c2136c63b04e6) (w 0xe4c0da42ab80be 0x16fa165c1630712 0xbc41e542db852e 0xf541ed42dd85f6)) (q (w 0xcfc047833885c3 0xce604e8454866f 0xd562eb83630a21 0x8520acc159035d) (w 0x11a1c1c219011a 0x11e07e80ff033e 0x129a067c0cf020d 0xdc19d40fd8246))))) (q (q (q (q (w 0xa6c15c82bf0b6a 0xc3406d831081ff 0x22400d813e833f 0x83610683108677) (w 0xab21f6c089027d 0xa0c1a0833f05e6 0xab604681fc8507 0xc3c13dc28504f5)) (q (w 0xb7c1e843f58626 0x10160b081fa8803 0x6d609e813b0369 0x107e12382490c79) (w 0x9cc31d82f10621 0x2ce059810c8843 0xe22211c291070d 0xa0c15d442984e2))) (q (q (w 0x3ac0874283857e 0x114e05d811088a3 0x59c0a6816f0159 0x11042c940ad83ba) (w 0x9ea0b7c37306ea 0x9ee189830f003e 0x7721bac1a10749 0xc3a056c0ad003a)) (q (w 0xfb20eec2d705f2 0x2c427542d7816e 0xbcc19f42f9816e 0xcfa22ac2d905d2) (w 0x117e29d83510cf2 0xb5e0fd82d703ed 0xf3a174c2f305d1 0x9ac21142f38116)))) (q (q (q (w 0xe5c154839c8847 0x134027846a8553 0x13240258474809b 0xdd410c404d809a) (w 0x1a1bac2a9072e 0x116a237c1bf0376 0x138a247c1bf0376 0x124e293800b000e)) (q (w 0x1c09e813b035d 0x112a255c1530016 0xdc2a0444b8876 0x124a27bc1b1035e) (w 0xe0c27b4493801e 0x12ae00784aa89ef 0xdb227bc4f70431 0x3c26980070016))) (q (q (w 0x11cc0f344fd89a6 0xf540684503879a 0xd3c1ef40d185a6 0xd060488340869f) (w 0x1522282c28704f1 0xb1c2ad41298252 0xd2425e4507858a 0x75c13d44bd868e)) (q (w 0x12ec192848884f7 0x15fc19284988a17 0x1436192852e8933 0x143e09282c70cc1) (w 0x2ca288c01d0bdd 0x9410640b381ce 0x57c0fe45158c72 0x14661a385f88a2f)))))) (q (q (q (q (q (w 0x2ec02880570c01 0x7c106827a80af 0x3a4076860100d2 0x12c41a6858080d3) (w 0xf54241427b897a 0xe410c4483890e 0x85a243c0e9021e 0xca19dc10f0676)) (q (w 0x121c19d442b8856 0x9ee13d861c8677 0x121e00d80210365 0x12f61cb80410729) (w 0xe3a28dc03d042d 0x198c26a42918522 0x150626c85990752 0xccc18b831d0059))) (q (q (w 0x13cc2fb83030662 0x129c1a583e308ba 0xb9404784cd0202 0xb4426584d1098a) (w 0x23e1dc836c805b 0xf4c1ec81e90059 0x23c17280850952 0xacc15784df03c6)) (q (w 0xa5c2eb839f0562 0xe44269825d0542 0xb626e82b506c6 0xd5414e81d506d9) (w 0x9ac016826108e6 0x134c263827104ea 0x7e2016c26306c6 0xb42cc40858a06)))) (q (q (q (w 0x5841d684c0805b 0xd8c26c802d0712 0x23e01f80f4805b 0xfb2135c2990575) (w 0x6cc0fd81f700b2 0xa36146838e852f 0xabe18c831f0935 0xabc251831b0b19)) (q (w 0x1594192849685cb 0x2c415686448607 0xc5e04881d8855b 0xb9617283030ae5) (w 0x6ba18ec60109d5 0x2240ec43318072 0x13f21a5c1fb03ee 0x6ca1b6c22d0456))) (q (q (w 0x5cc0d943318662 0x39c18e417382ea 0xf8e05d85eb01d2 0x126e1a1833d04f5) (w 0x3240128289004d 0xf4c0f642898622 0x83c1f380930392 0xfdc20985fd01ee)) (q (w 0x9341b240938446 0x36e12580da83db 0xbe206ac03501a9 0xabc18142f98176) (w 0xc0e007845a855f 0x145a052c0a50251 0x241364129817a 0x78e30b81e284db))))) (q (q (q (q (w 0x17ea1b2c0050ce5 0x3407f43f78636 0xc0e0a9830281ff 0xf3222dc5270925) (w 0x12aa249c47307b2 0xa6414144a983d2 0x11a416284ae8507 0x81c10184aa858b)) (q (w 0x12a60ca84a88983 0xa1e1c28287071d 0x50e0a1840f0401 0x8062d1838d0b61) (w 0x103e05886570c89 0x62a030c0610c6d 0xe561cb83950082 0x131616b815f0275))) (q (q (w 0x6d605880b70369 0x7da263c3ed03ed 0x88c05144d1839a 0xe5c15483a489a7) (w 0x167c1c685ae8553 0x2c0078418871b 0x11be0df81bb08de 0x195a282c5050711)) (q (w 0xa7413e45178162 0x145c30345278006 0x107c03684c5036a 0x13ac17c8604883f) (w 0xcc2b245178012 0x15d22a2c58b0aee 0x12aa2a5c57107aa 0x85a2bfc227044a)))) (q (q (q (w 0x8940c64581810e 0x163605781f8831b 0xd7a2d2c1d30a05 0x19c42d7c49302b6) (w 0x8c05f45b383a6 0x1a1c0b686708b6b 0x16fe1b984c082db 0x1c005800f0281)) (q (w 0x72c18145c586e6 0x16b41ea85a88b9f 0x86401f80f28bb3 0xd0410b40f38706) (w 0x9542a640ef81de 0x19ea12ac24d0492 0xa7c16c434185be 0xe0e0e5848e85b3))) (q (q (w 0x37611480dd0425 0x74c338802103f1 0x7400d81fa8043 0xaa40ce83968427) (w 0x176e05a81f88a9b 0x7e40fd815b0b9d 0x14160ad85048bc7 0x17be1ab85f30145)) (q (w 0x13520acc1bf02b1 0x6140ac45f38752 0xf4020863282b3 0x2c405b848c8bef) (w 0x2c007848c8bf7 0x123624e8007093a 0x127600780070279 0x81c303c5c50925))))))) (q (q (q (q (q (q (w 0x17a406684b08c13 0x4ec0fb460b820e 0x3c00384ee8c2b 0x48c009461d8016) (w 0x48423340138866 0x27429041238246 0x1872317c4910986 0x1c20c45838b06)) (q (w 0x18762c9800b001e 0x3d6006801101e9 0x182431bc1810bc1 0x43231cc2310406) (w 0x84a31dc10f0036 0x2dc31d81130472 0x7e428881fc8227 0xbcc0fc4511816e))) (q (q (w 0xfb4179463b83aa 0xace15983a485e7 0x18f610a81ef035d 0x934125825703c5) (w 0x89c0bf85e08ca3 0x244044830e82ff 0x34c02581068caf 0x18420784c48097)) (q (w 0xf541eb8138898b 0x4e61f383e90322 0x106a0c8c33b0219 0xf74190832307aa) (w 0xea42b7433b87c2 0x15340d084f687af 0xfa60c283970552 0x124c06d8189085d)))) (q (q (q (w 0x74c32a85df0ce2 0x1a4a20dc5a50cd2 0xa94108416382c6 0xd6c1ac83210646) (w 0x47c26542118776 0xa9602f806d08ee 0xc861c28173050d 0x15ac1ae82a502c2)) (q (w 0xeb4284856507ae 0xc8e2b783ab0aa2 0xd4419b85e90ac5 0x1b415b84eb0996) (w 0xe2419080490c56 0xd741eb856b02c6 0x15b41fd832302c2 0x14241d58551074e))) (q (q (w 0xf5c2b5856f075a 0x84416383c2856f 0xe2c02f82a508ee 0x159c29b83850642) (w 0x15941eb856b06ba 0x142422384350ae6 0x15bc1d58551075a 0x8440b085088423)) (q (w 0x15bc1eb856b075a 0xadc1eb82450886 0x1422108c56f074e 0x15b41f482a5875a) (w 0x14842b7835d0a72 0xe9c2b742118422 0xa7427542118422 0xf341e583550122))))) (q (q (q (q (w 0xcec1e9854b0542 0xd742b3853707ba 0x15d42b283d70ad6 0x158a150c56d0ae6) (w 0x11dc1a382db0a76 0xfbc0c781b90272 0x117410f82a102d2 0x58c29082b7089e)) (q (w 0x14242a8844507d2 0xeb41d5856d048a 0x159c1d383bd0782 0x15ac1ae853909d2) (w 0x15bc2ba856507ae 0xfb209cc2110ae6 0xcc420281f7003e 0xa1c0ba817702e6))) (q (q (w 0x58e2f881610712 0x10220b4c09b0209 0x16c3114173830e 0x10140b984c680b7) (w 0x14242a884bf02c2 0xea41d683ab0ad6 0x61c0d841758a72 0xd2a0c7c62b02ef)) (q (w 0xcc414b41b989a2 0x5ee029817a8423 0xd6210fc53902c5 0x87c2b54245868e) (w 0x15fc27b421f8752 0x15420acc18502b2 0x13040dc42978756 0x6cc0be806b0282)))) (q (q (q (w 0x6e62b481af0662 0x1960c380650361 0x5641b181610371 0x87c14b85690a72) (w 0x6e61d3856c82b3 0x112c1e3415982b2 0x125c15781c90bca 0x159409c817503ee)) (q (w 0x5d616582be8273 0x5842b8854b0271 0x70423b82370ae6 0x6e40ac821f06c6) (w 0x5661d4856a8273 0xd8c20d41398272 0x87e1c7842c8373 0x19fa09cc1390549))) (q (q (w 0x57c0d942978582 0x35c32042a18426 0x36e14d80da854b 0xb9a09cc1390add) (w 0x91214dc3d108e6 0xfcc22c4245858e 0x5414083ea855f 0xa8c01582ef00fa)) (q (w 0x4141ab835907ce 0x117407c80f7020e 0x10441fc83f10876 0x3341a6820f082a) (w 0xd1c32540158446 0x187c1dc402b81a6 0x3de11180b880fb 0xe6a07cc1330479)))))) (q (q (q (q (q (w 0xfb2082c193033a 0x10140fb8331090e 0x7940fb410782c2 0x55c1a541e583be) (w 0xa0601d8104841f 0x12e1a3864f0095 0xa8e2f383af0b35 0xc2215bc5d106b5)) (q (w 0x17ca11fc23f0486 0xb626b84d9005a 0xe6a121c34707cd 0xefc26d42db8742) (w 0x1202173c4d9005a 0xbbe28384750586 0xd5c16383190b55 0xd1c215430986b2))) (q (q (w 0x27402781088643 0x54c005849c8647 0xedc1d6855a82a7 0xd560ad834a8677) (w 0xd761b8836f07b5 0x144a1b7c2c10c95 0x18521b8c5b906c6 0x5c40fd4385827e)) (q (w 0x101c21382c8875f 0xd5c176827f068a 0xd7411f8305060e 0xfec2e08329086a) (w 0xc6432e85c707fe 0x73c2c6423f81a6 0xc641704205840a 0x10ca13fc55d0abe)))) (q (q (q (w 0xb260058007001e 0x2c003800f0849 0xbb6050814085c3 0x182a182c3af0191) (w 0x1334258804f0232 0x33a027c5230aa6 0x11a21a2c3490bea 0x13a1a4c119023e)) (q (w 0x17a426f40cf819e 0x3f4235435d8a62 0xddc0a940fd8692 0x47c23e41538552) (w 0x45e08b84b28693 0xb1406784590985 0x10ec027835d06b2 0x102c206841307e2))) (q (q (w 0x54257404f809a 0x14cc2ab84c90ac2 0x6a41db81370a3e 0x182a027c04d009e) (w 0x163c2598223089a 0x13c29284cf0a6a 0x11e2027c04d04f6 0x15f2067c469068a)) (q (w 0x109209bc4b9068a 0x47c02541a9875a 0x2c00384ec8097 0x4642444007801e) (w 0x48425342c5823a 0x16d2162c2c50916 0x165c17043458112 0xc8c161865a85c3))))) (q (q (q (q (w 0x1254192855e8587 0x1e2bc80068647 0x48c244812508d1 0x123409082c88247) (w 0x7ac0cc85d68593 0x129419285b08333 0xd66286849083d7 0x122a1aec1c305c1)) (q (w 0x119a1d7c11f024a 0xeee1d7846b023a 0x12e21dec1ef050d 0x12d21e0c4a10242) (w 0xb26164848d0242 0x5a20f2c1e50695 0x33404981f907fa 0xd1c327865c8127))) (q (q (w 0x7e40b280be819b 0x8f20b4c68d03ee 0xf1e09883c38386 0x6621e5c3ad05c1) (w 0xf2c2dc85130532 0x5a40e783cb834e 0x30418081a7049e 0x12e2127c33b0686)) (q (w 0xd3412783cd875a 0x19fc01b8140849f 0x9ac1338337067e 0x93c19bc5130532) (w 0xd0c18081a70582 0x13ec329424f8676 0x13cc21f8403013a 0x13621e8c35b086a)))) (q (q (q (w 0x93c1e883d7875a 0xf2c19b424f8686 0xc040d383d10582 0xcec12782030686) (w 0x4741eb424f87ae 0x18a4289424f849e 0x13cc0d3830704c6 0x4240248357086a)) (q (w 0xd5c21f8403013a 0xcde1eb833b049e 0xcdc08e82e709b9 0xb0c2d6424f849e) (w 0x16b2161c11d0ac2 0x1a127c24f075a 0x154a173c22d0456 0xada066c51f019a))) (q (q (w 0x33215bc04d05de 0x47412782c3076e 0x8fa161c09d0636 0x16ac2be852b0096) (w 0xb0c15a83ad0b5a 0x27418d811d049e 0x93e1138636847f 0x74c0dc86390d19)) (q (w 0xb0e11f81a70a26 0x178c112858102d1 0x5a61b985c50b9e 0x171c09a82c100b5) (w 0x394078823d0282 0x19b408280ef0196 0x16e14c8169044e 0x8542e38297027d))))))))) (q (q (q (q (q (q (q (q (w 0x19b40c080cb01e2 0x80c11880ef0b8a 0x99c12a836700b6 0x69c19d85130532) (w 0xc6c180811d0182 0x16e161823f013a 0x150c2cf83470001 0x3962bd85a309ea)) (q (w 0x16b42be83210b51 0x16c0b4c3ad01df 0x27418d811d0586 0x7dc1a2838880b7) (w 0x16e40ad836303f6 0x3040d385130602 0xd9a0c0c05b040e 0x144a10ac14d06aa))) (q (q (w 0xc040d3833b04ce 0x16c1038181042a 0xc6c08e818102d2 0x84c3144215813a) (w 0x7dc04480bf04ea 0x99c1b3815b0bc6 0x304289814f0296 0xcec0b482070602)) (q (w 0xc6c08e81a70302 0x16e10a805b013a 0x1a3c2f681f50801 0xb7c30b8363050e) (w 0xc4c01283f482d3 0xdbc333402583f6 0x1a340fd83ed0136 0x79a0c0c0cb02ce)))) (q (q (q (w 0xf9433341e785ea 0xf3c0ea81f1028e 0x60410185c503ce 0x5a41a183510ca2) (w 0xa642ea86810c66 0xa2a0b4c2df0c2e 0x119405a80ff0282 0x3fe0eb866304e2)) (q (w 0xd0430783ed0801 0x78c16e85ed08da 0x194407f818186be 0x5a616f861702d2) (w 0xe6a0f1c2f507b1 0x17dc33381e78c3e 0xd440f1863b0282 0xa642ea86330d02))) (q (q (w 0x194407f818105be 0x5a40a6814b040e 0xcec09c82df0c2e 0x3fe02d811d034e) (w 0x140422d83470669 0xac24c4007800e 0x17e20b4c35903d6 0xc0c304418181a6)) (q (w 0xc8c06641e38406 0x8b41e340cd8ac2 0x7ec1c08312842b 0xf241858388847f) (w 0xa341b8844084eb 0x1a340fb82710cca 0xa340374297834e 0xc32161c271070e))))) (q (q (q (q (w 0x188431585c30792 0xb7614e806f057e 0x12642de82450909 0x91606081eb064a) (w 0xa5c0fa82c30b71 0xcec09c80bd034e 0xbec232429780b6 0xb3413082d5079e)) (q (w 0x15431a82bd054e 0x5bc13881f70276 0xa4423242d586f6 0xb540fa8275070e) (w 0x9d605a80bd04e2 0x70c0d2823500f1 0xb3400383a30052 0xa741538041006a))) (q (q (w 0x15415f82bd0526 0xa5c13a85b8800f 0xcec09c81a70ca2 0xa2c188403580b6) (w 0x9c40b783c90083 0xaf20d2c37b0cc6 0x84c210819f0b86 0x6940b3800304e6)) (q (w 0xd430281f903f6 0x16c06081a70272 0x69c28940038676 0x91413d8356806b) (w 0xbfc17e84350202 0x42413083cf07f6 0x199c02482690616 0x194408e825b00de)))) (q (q (q (w 0x9ec14a41678136 0xd4c2db81030092 0xb0431082cf012e 0xb6c1cd81a302ce) (w 0xb0c1af829d0306 0x51c04d811d0182 0x1e204bc3730ca2 0x1c02a80450032)) (q (w 0x140c3048147012e 0x7c40f980bd016a 0x80c08e80c10136 0x194411882370472) (w 0x18fc00e826c800f 0x7f4042837306c6 0x760d285b88033 0x4e400380350032))) (q (q (w 0x3fc19d800300b6 0x1242e84003834e 0x188418584ac800f 0x6614e825b057e) (w 0x1160a683710925 0x11416e82710b71 0x51419d80c1034e 0x2d43288003017a)) (q (w 0x16e2022c05b0272 0xa7402280550c6a 0x69c05e80b5028a 0x16c09c80030676) (w 0x740fc40458ca2 0x81c19d81a7008a 0xe02d81390006 0x760a685af0d29)))))) (q (q (q (q (q (w 0x1822001c0030069 0x6417740458406 0xdc13d864b00f2 0x8a406580f10062) (w 0x191c0a68171046a 0x504346816d0bfe 0x4e420d85db0372 0x19c401081f90136)) (q (w 0x660e9824f008a 0x15605a80bd0281 0x59418982e30639 0x5fc02a86430702) (w 0x4e4249835f0b8a 0x2160e98019031a 0x63404282070b65 0x69c00181d30032))) (q (q (w 0x1472001c05b023a 0x13b4124802b0582 0x66271813b0a9e 0xb0408481690cb5) (w 0xa7431a851d0092 0x8b431340198032 0x2161d6856e8057 0x10204bc1590add)) (q (w 0xd6a020c27102de 0x641608629000e 0xadc13882c300de 0xa741204007834e) (w 0x16f42128271000e 0x47406083ad0676 0x19bc06d851c800f 0xa2c0ae828d08ca)))) (q (q (q (w 0xdec138816f0882 0x1c2894019850e 0x117a003c09b034e 0x1c2dc406f8532) (w 0x4e40d380b5017a 0x34c28c400780b6 0xbc42e1864d0afa 0x198c13882d10622)) (q (w 0xcec2d6852b0b7a 0x4e408e80c1075a 0x102003c00700b6 0x1c289404186f6) (w 0x1e0d385b9034e 0x16e406dc14d06a9 0x69c0018007040e 0x89428d8148800f))) (q (q (w 0xdd207fc1cb0c32 0x8fa0acc66d0b8a 0xfc1ce84e1041a 0x72c0c4815901e2) (w 0x7ec0b286050276 0x562078c1f903a2 0xa740c48635006e 0x9340f6805501fe)) (q (w 0x4e400c80bd016a 0x3cc06e82ea8033 0xae432681ef0726 0xcb42e182310846) (w 0xc440f682f101e2 0x4e413880410cc6 0x16c060833b0032 0x173200cc0070006))))) (q (q (q (q (w 0x12142e984810906 0x69c00c85b88083 0x6240f3851c8033 0xcec21481ed053a) (w 0x184c05e80b5028a 0x53c0a5815b0bc6 0x69c2dc4055840e 0x16c09c80550183)) (q (w 0xe00180070032 0xcb2003c3ad0b55 0x661878313050a 0x14a4295850f08e1) (w 0xef428140558a5e 0xe00183d680b7 0x37626a83a909b1 0x3c631b835f0b49))) (q (q (w 0x3ce246822b0589 0xc0a2c3ad0941 0x59e0ce81c682bb 0xae097802b0479) (w 0xee412c8205043d 0x194430f83a50016 0x4da005c37706c6 0x13402780cf036e)) (q (w 0x69c0b3802b05de 0x70c07c402b86ee 0xa7414f81c90056 0x5440d081990926) (w 0x55409d84bd0016 0x17743288363050e 0x5425c402b897e 0x14ac2a384f90b2a)))) (q (q (q (w 0xac289404d8b5a 0x8f2027c15d034e 0x12f400581a1033a 0x19441b182870276) (w 0x144c005c4bf0bba 0x5740d3804f022a 0x12f403e8504809f 0x8f203ec14b06c6)) (q (w 0x1f401a40cf845e 0x13c0ad81fb015e 0x5742ee84bf070a 0x54c1ca404f8ca2) (w 0x3e6115822d0b8a 0x41402582990af9 0x12e0d381c70902 0x15f4039807704d5))) (q (q (w 0x1ce1a183470206 0xf7c110816b0285 0x17f42e080a307b6 0x1cc1ab84370872) (w 0x12c1ae81db012a 0x16542d585a90bb2 0xcec2d6852b09f2 0x36c07c823d075a)) (q (w 0x13c0a2812f034e 0xbb4061404b8006 0x10c1598075072a 0x1ce05086588087) (w 0x1bc06f80e30281 0x199c01e81e680eb 0x3d40398385011e 0x25402180fb00ea))))))) (q (q (q (q (q (q (w 0xcec240835d042a 0x8f4025811f075a 0x36c0d3812f01f2 0xc0278145097e) (w 0xd3411185ee807b 0x16ac2d484b90232 0xf41d685ad0a56 0xf60d38513009e)) (q (w 0x7ea021c0af0511 0x12e0ad807d015e 0x12fc328800b070a 0xc64003400b8bba) (w 0x2540ec404f8272 0x2bc2c680c50cae 0xc54097800b009e 0xe14025802a80eb))) (q (q (w 0x177425f8651022a 0x31a005c15d0016 0x9bc0ec802703c2 0x2bc2c683110cae) (w 0x12fc00383190272 0x36c01e815d062a 0xbdc04c400b8016 0x2bc2c6830f018a)) (q (w 0x1d40058133009e 0xd401e831502ba 0x71c0c9854c8017 0x302015c0f9047a) (w 0x714067400b8016 0x12da01ec14d0296 0x13d42a18591002a 0x12d2025c5290b46)))) (q (q (q (w 0xdac278853f002a 0x724181845b0a02 0x2e00583d6802b 0xc00582090289) (w 0x124c0bf85c48007 0x194400e818d0276 0x2e0e981b90ce2 0x144c12a80e10709)) (q (w 0x82430d81a70452 0x8f42db867c809f 0x6741d080370cce 0xe6c0ac82e10342) (w 0x95414e818901fe 0xeb4289833b084a 0x12fc001861b034e 0xb6203ac15d0412))) (q (q (w 0x144c077863105d2 0xe1409c8319075a 0x178c309809b015e 0x1d40a5814f02b6) (w 0x69c30d84bf0016 0x57410480070006 0x1de0c4838480eb 0xf0a03ac0750181)) (q (w 0x12fc027407d844e 0x1d408c83cd0412 0x69c2dc800302ba 0xaf4177400387ae) (w 0x18b40c5404f8582 0x16a4000857c80eb 0xedc1d6854709f2 0x1d41544001810a))))) (q (q (q (q (w 0xae093802b0296 0x44406b82130709 0x18c19d4075821a 0x21606b810f00c7) (w 0x49c03a80b7070a 0x23e328800309ca 0x17ac181803f0331 0xe1425e862b06ee)) (q (w 0x7ec0e7816502b6 0xd8c27280bb03f2 0x10fc0e482ae807f 0xd34184829b0afa) (w 0x14ac25c848100de 0x69c1d6833b0b5a 0x13941b1803f0272 0x23c09186510006))) (q (q (w 0x69c28981a70b72 0x71c140810e80df 0x3e40a0823d01ae 0x2a428981270056) (w 0xc1b281a7024e 0x1202015c06f01b6 0x14ac25c85d901ee 0x1e00383ad0b5a)) (q (w 0x12f4177839f09fd 0x195c1c082710c02 0x2ec0fc81fb0622 0x7ac285835905ca) (w 0x1bc1b28007062a 0x144c01581230006 0xae0d385b9034e 0x139403a80b70709)))) (q (q (q (w 0x1be09682a50ca2 0x43c0fa80eb0535 0x59409d80510222 0x13941b1803f050e) (w 0x1d60288450807f 0x23e1c2816505ad 0x1bc01e803f0069 0x19440158003025a)) (q (w 0xfe05b8548807b 0xf60d3803d0b71 0xfc05482a50351 0x1be001802b025a) (w 0x204ac3ad0781 0x9ec17280950762 0x609681a900ea 0x202bc05708a5))) (q (q (w 0xfc2078057076a 0xc096806f007a 0xc1401340018056 0x94c12b832b0192) (w 0x139410983850c02 0x29c0868111006e 0x9c29e402b8256 0x7640f0825301b6)) (q (w 0x7e41098385015a 0x4340888037081e 0x9e015812b014e 0xdc20783b709cd) (w 0x29402e810d0222 0x4ac0538111004e 0x600181a70002 0xcea013c0550921)))))) (q (q (q (q (q (w 0x2015c0b7082e 0xdc402d403d8472 0x1560008207034e 0xdc03882770c01) (w 0x15602a80c080af 0x81c328814703c5 0xa3c014405b864e 0x442014c07900f6)) (q (w 0x15e05d810d00ae 0x1c05480850351 0x69c1b2805705ca 0x15400082090006) (w 0x1e0d385b9007a 0x2c4088805d0675 0xf60018007025a 0xc401483ad06b9))) (q (q (w 0xf40d48051021e 0x81c003812d007e 0x410480030406 0xbe421584ec8003) (w 0x1e058809b083a 0x17ea014c1a30565 0x6f40bd4031814e 0x1560068516807b)) (q (w 0xf8a02bc59308dd 0x14179405d8602 0x1560088054800b 0x1582002c0110009) (w 0xec22a406f84fe 0x434034811080e3 0x95403b40698166 0x85c10c81d10a26)))) (q (q (q (w 0xc00082350226 0x2c409e4075834e 0xb1c0204077816e 0x95404780c08083) (w 0x1d407480e7006a 0x1d611c80030002 0x44407482130025 0x48c053809f021a)) (q (w 0x29c17280068027 0xfc087810d00a2 0xc4090843280f3 0x43c086864500a2) (w 0x18c0034051807e 0x43400d80a705ca 0x6a2003c27b021e 0x442031c0e701d2))) (q (q (w 0x1c03180b70426 0x1ee000800300ea 0x36411482550321 0x1dc09f821a810b) (w 0x434322801b00e2 0x6e076819b021e 0x6c042801300f5 0xc0008075006a)) (q (w 0xfc03180788027 0x17042e6841880e3 0xccc01884310bc6 0xc641ea82d30242) (w 0x153c20e8433064e 0x180c21e842509d6 0x14406580e901ce 0x1f401f827b00e2))))) (q (q (q (q (w 0xd4042801b0026 0x4e03a80010006 0x1a1c07486470039 0x74c328800b070a) (w 0x69c00984e50042 0x85a005c0010006 0x364114810d03e2 0x1c01580628027)) (q (w 0x2c10480130246 0x400180750036 0x39c12a8146800f 0x1c402882c901d2) (w 0x824101820704f6 0x400d80350016 0xc03a8007007e 0x1d400080030026))) (q (q (w 0x144409e40078016 0x5fc0c885e101ce 0x74c0228651044e 0xc03a800b000e) (w 0x8d410c40078002 0x744109813b0072 0x15405d81fb03f2 0x172005c5eb0602)) (q (w 0x2ec08580ed0a2a 0x7ec0fc81d10016 0x400182390176 0x2ec0008069000e) (w 0x16a005c003000e 0x3c410b816501ce 0x7e4022822702fe 0x2ec00581d30c86)))) (q (q (q (w 0x60018001000e 0xe0fc83170049 0xdc20782130c01 0x1e05d810d0222) (w 0x600083ad0b11 0x1fc1ed837d0789 0x118c27986250b82 0x197a005c2d308ba)) (q (w 0xc8426f4013813a 0x3ba00dc4cd099e 0x10d42a2835b0082 0xffc1fd85c10652) (w 0x42400d84da803b 0xf541c6401b803a 0x172c2e083e10402 0x7632482c70872))) (q (q (w 0x392012c161050d 0x14aa015c3ab0752 0x16a42d684b909a6 0xd5c21b85fd0056) (w 0x274077403184f6 0x49c01584d90942 0x25c17281150062 0x16241d48584806b)) (q (w 0xc601880968073 0xc60188319012d 0x15dc29280d10965 0xc42c785650b16) (w 0x16741d9855a8063 0x95427b403f8ab2 0x99c01f4041830a 0xd9c1c8803500a3)))))))) (q (q (q (q (q (q (q (w 0x994133851e806b 0x13cc01983070a46 0xc7c1ea85cd089e 0x14b429585290c5e) (w 0x14bc24885210a62 0x614154403386ce 0x4c25c4055844e 0xb8202ec4a109b2)) (q (w 0x14401840638752 0xe441b380390246 0x11ec08b84ce80a3 0x164c255406981fa) (w 0x1c610382e10752 0x14ac25c809309b1 0x4c26a40758b5a 0x15ac294849f096e))) (q (q (w 0x15bc02e852a80f3 0x12ec00984dc80bb 0x4e2b984a30a5e 0x1ee2be834706ad) (w 0x1f612382570415 0x41a03fc14d041d 0x332042c207037e 0xeac2aa408f8756)) (q (w 0x34c2e3408f811e 0x16242de857d05de 0x23e2cc808f0a56 0x14a203fc20700fd) (w 0x18a2049c52b0752 0x100c2bd81090092 0xfdc21f80d304c6 0x174c04e85e50b8e)))) (q (q (q (w 0x127c26a858508fe 0x25601f83a90ad6 0x32c2be80490505 0x165c329811b0212) (w 0x400b4097813a 0x5e02082a28003 0x8f2020c2350476 0xa8c02a81850a9a)) (q (w 0x10600083670082 0x10411b8231002d 0x21c1c240178002 0x181a020c2170bfe) (w 0x55c0208225044e 0x74c2ef86710042 0x3c402240218ca2 0x860e980210462))) (q (q (w 0x106129824b00f9 0x5e0008021002d 0x7dc08381d10705 0x5e431e402182c2) (w 0x8411b82310b7e 0x584309816306e6 0x119a00bc001002e 0x3ba010c11d075e)) (q (w 0x8401f809504ce 0x374055803305ca 0x15340c380770292 0x7d4044834b0546) (w 0x5c00081c10136 0xa8a019c13906ce 0x7ec02ac1ab0552 0x1de1b380010376))))) (q (q (q (q (w 0x1f620c83a90849 0x2240198009001a 0x1540fb400980ee 0x40dd80090067) (w 0x2f41f6400986ce 0x15340c381ab03f6 0x10401983670546 0x40dd83670012)) (q (w 0x73c03180568013 0x1d2019c1bf0376 0x3ec010827b012a 0x17740438081005a) (w 0x5040da829901aa 0xfc049852704fa 0x19440e0823b0632 0x6b40af81f90272))) (q (q (w 0x7dc0d582a90b8a 0xa8c00b80090066 0x8600081bf0376 0x1562d583a90b41) (w 0x79c12d40218042 0x6b40d5803f053a 0x4a42ed81f70276 0x194415180210066)) (q (w 0x2600081bb0012 0x45401a812f0061 0x179c01f826700aa 0xe5a010c3670546) (w 0x3c080817d0052 0x4d400c825f03ba 0x12c1d4804c801f 0x1504007812f0053)))) (q (q (q (w 0x244041808d039a 0x63c20f838507da 0x8402082a3007e 0x2411e81150542) (w 0xd9c000801700fe 0xa406e400f8392 0x7240078131025a 0x5c004823d022a)) (q (w 0xe140c782a2801f 0xa8401080410bb6 0x5c004823d0002 0xfa007c00f06ce) (w 0x4fc010c2a300ca 0x3c32882a103aa 0xf6a014c0010012 0xffc2e083290d0a))) (q (q (w 0x12842ce8481012e 0x1774016809507a6 0x841c2841f0c76 0xc64151803f0126) (w 0x45400082a1002e 0x3c3288009047a 0x4e401481f90136 0x841c2403380aa)) (q (w 0xcc025c5db006b 0x2400082a10052 0x13f2014c00f0ca2 0x73c09f803d002a) (w 0x173402e401583aa 0x100c2e080790026 0x126c1ab843f0872 0x18ec045808707a6)))))) (q (q (q (q (q (w 0x7e409982e5017e 0x4b41088157002a 0x3c32880290262 0x24150823d022a) (w 0x540258001002e 0x4c4096821102ae 0x45400786510052 0x4004823d0542)) (q (w 0xb4c0c04009802e 0xb9c2d685a9068e 0x99c06e802b0062 0x179c306803f098a) (w 0x8cc18c80930546 0xd9c03f8139046a 0x11f4255400f80aa 0x1a408f822d0456))) (q (q (w 0x18403e401381ba 0x1fc0078013081e 0x8cc1508235002e 0xe12007c0010012) (w 0xa8c01080950bba 0x11c25c40138542 0x2e412e82ff010e 0x7a41b483d903f2)) (q (w 0xe1431d81d507a6 0x4c2d684810042 0x1314150821d0126 0x194409c8319046a) (w 0x5c0048233001e 0x12aa009c0550002 0x560ab836d0692 0x8ac2ee83850662)))) (q (q (q (w 0x4c03483bb045a 0x8d40078651098a 0x400482330542 0xd1c19e857a801f) (w 0xefc048808d0686 0xe142d1859f0bb6 0x10415080210752 0x40048233001e)) (q (w 0x10c1d4849e8027 0x8d40098315064a 0x2400781e500fe 0x12aa009c001002e) (w 0x77c0268029845a 0x63c1c285db0392 0x4c2cb84d90546 0x1c02082330542))) (q (q (w 0x1fc0048235001e 0x1541b38001002e 0xc60ea85da8027 0x4c01882a10069) (w 0x24119800f0082 0x540fd40138002 0xeec116822b015e 0x3c003801300d2)) (q (w 0x2411a82330002 0x15f40058242800f 0x3942d685d90b52 0xfc13382b50056) (w 0x87418c82a30bce 0x4e4004805506ce 0x3e02981768017 0x18ec02f83790951))))) (q (q (q (q (w 0xa840108385007e 0x2c328821102ae 0x40048233000e 0x4e031861c8017) (w 0x77c001805f032a 0x3c1c280b50bb6 0x8440ab82a10546 0x8cc003800b0082)) (q (w 0xe00b80010012 0xd2007c3a70b4d 0x2c02080030062 0x400482330542) (w 0x2e11980208007 0x5607980730025 0x8b425b83a90971 0x4640058385002a))) (q (q (w 0x8d426280dd023a 0xc00482330542 0x56000801700fe 0x54006801100f9) (w 0x400482330542 0x7a401482c4801b 0x8cc31d85dd06f2 0x4400583848023)) (q (w 0x1944262821102ae 0x8cc1508235001a 0xc00380010012 0x2bc04740038072) (w 0xe3c19f861104f2 0x1a41d282590562 0xdc01d80fb0736 0xd840c38173005e)))) (q (q (q (w 0x26c00b83850892 0x7040dd823b010a 0x73c0f681e10466 0x10140448373091e) (w 0x184c0b181f7020e 0x1e001800102c2 0x2612883ab0bb1 0x1bc00483ab0b55)) (q (w 0xa3415d84390b82 0xb2c027835b0716 0xeec17281390c22 0x12fc10980bd0046) (w 0x21400b800706ca 0x123c0e781ed0382 0x41c202808906e6 0x584309816303ee))) (q (q (w 0x5d2003c0030002 0x5cc27782130046 0x1c2c483ab0aaa 0xdcc24781cf03da) (w 0x7dc0b181070112 0xc0b084050c26 0x840a340038002 0x27425040078c1a)) (q (w 0xeec06e80950036 0x1440d880a90092 0xa8c01f826702fa 0x4e411c81ff004e) (w 0x1c41b3820905ca 0x5c00082370406 0x5f415540098006 0x1c00482a3007e))))))) (q (q (q (q (w 0x8dc101800100e2 0x8402d40078006 0x1182005c2370013 0x25c19c83ff06fe) (w 0x2542ce84810942 0xfc03683bb005a 0x6c432880270092 0x114281835f02fa)) (q (w 0x4e4172823703aa 0x5c00181ff0412 0x17c01f400d8002 0xd7c0be81b1001a) (w 0x2c0ea8503008a 0xc11b8001000e 0x11fc092801c800f 0x1ea005c3a9093e))) (q (q (w 0x49422b853b0876 0xb8425083df0732 0x2c2d685d90902 0xea42de400b86ce) (w 0x5f4009400d8b76 0x34005805f0362 0x7fc00082a3007e 0x81c10482370406)) (q (w 0x24000400b8006 0x260058003046e 0x2d41e782fb0031 0x36171832f03aa) (w 0x824003800b0012 0xfa003c0550006 0x1c0af81b300d6 0x1e00182370002)))) (q (q (q (w 0xf4c162849b069d 0x21c040800501f6 0xab40fe82e50116 0x8e40ff81d5001a) (w 0x65c19882310412 0x6bc2df817d03da 0x1c012823702c2 0x1600182070002)) (q (w 0xe2c0eb82e50b91 0xeec17786110792 0x19c035801f03fa 0x1402d848700b2) (w 0x6cc198820903fe 0x6bc2df817d03da 0x1c012823702c2 0x1600182070002))) (q (w 0x5f4002800f0b55 0x58401281af0b7e 0x81c11b8001000e 0x1e01c80058006) (w 0x6bc0be83a70b0d 0x16242c1800702c2 0x80c11b8207000a 0x10006)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok798063 : (runProg 5 (evenMask 217) (s798063,get4 s798063 0) p798063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h91 h96 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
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
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s798063 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1415 u27 27) u32 32),Z3465,(R (R u1 Z18 1) u2 2)⟩,⟨(R u65 Z434 65),(R u34 Z1810 34),(R Z3914 u120 120),(R u65 Z434 65)⟩,⟨Z722,Z2170,(R Z4016 u126 126),Z722⟩,⟨Z1058,Z2636,(R Z4132 u126 126),Z1058⟩⟩,⟨⟨(R u65 Z128 65),Z1509,Z3651,(R u65 Z128 65)⟩,⟨(R u91 Z541 91),Z1905,(R Z3936 u120 120),(R u91 Z541 91)⟩,⟨Z790,Z2235,Z4054,Z790⟩,⟨(R u82 Z1120 82),Z2789,(R Z4156 u124 124),(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u34 (R u1 Z1666 1) 34),Z3765,(R u65 Z239 65)⟩,⟨Z565,Z2011,Z3963,Z565⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2328 u111 111) u125 125),Z4090,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u96 Z1216 96),(R u55 Z2866 55),(R u96 Z1216 96),(R u96 Z1216 96)⟩⟩,⟨⟨Z340,(R u98 (R Z1745 u66 66) 98),Z3875,Z340⟩,⟨Z652,Z2103,Z3982,Z652⟩,⟨(R u91 Z961 91),Z2513,(R Z4113 u126 126),(R u91 Z961 91)⟩,⟨(R u82 Z1322 82),(R (R Z3096 u59 59) u64 64),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 (R u91 Z1426 91) 96),Z3496,(R u65 Z27 65)⟩,⟨(R u65 Z446 65),(R u98 Z1829 98),Z3918,(R u65 Z446 65)⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z2196 u47 47) u59 59),Z4023,(R (R Z749 u31 31) u47 47)⟩,⟨Z1069,(R (R Z2646 u119 119) u123 123),(R (R Z4137 u112 112) u120 120),Z1069⟩⟩,⟨⟨(R Z191 u66 66),(R u96 Z1529 96),Z3716,(R Z191 u66 66)⟩,⟨Z545,(R u98 Z1937 98),Z3942,Z545⟩,⟨Z808,Z2258,Z4059,Z808⟩,⟨(R Z1150 u31 31),(R u63 (R u55 Z2811 55) 63),(R Z4162 u120 120),(R Z1150 u31 31)⟩⟩,⟨⟨Z300,(R u98 (R u65 Z1692 65) 98),Z3833,Z300⟩,⟨Z616,Z2034,Z3969,Z616⟩,⟨(R u82 Z903 82),Z2333,(R Z4096 u120 120),(R u82 Z903 82)⟩,⟨Z1235,Z2958,Z1235,Z1235⟩⟩,⟨⟨Z344,Z1777,Z3896,Z344⟩,⟨Z658,Z2114,Z3995,Z658⟩,⟨(R u18 Z981 18),Z2539,Z4117,(R u18 Z981 18)⟩,⟨(R u82 Z1332 82),(R (R Z3201 u61 61) u64 64),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1490,Z3589,(R u65 Z32 65)⟩,⟨(R u65 Z452 65),(R u98 Z1839 98),Z3924,(R u65 Z452 65)⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z2221 u111 111) u123 123),Z4028,(R (R Z775 u95 95) u111 111)⟩,⟨(R u18 Z1089 18),Z2700,Z4141,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z225 65),(R u128 (R u96 Z1645 96) 128),Z3737,(R u65 Z225 65)⟩,⟨(R u91 Z550 91),(R u98 Z1948 98),Z3951,(R u91 Z550 91)⟩,⟨(R u96 Z817 96),(R (R Z2297 u47 47) u61 61),(R Z4064 u126 126),(R u96 Z817 96)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u63 (R u55 Z2821 55) 63),(R (R Z4167 u124 124) u126 126),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z328,(R u34 (R Z1729 u2 2) 34),Z3859,Z328⟩,⟨Z628,Z2064,Z3973,Z628⟩,⟨(R u82 Z910 82),Z2364,Z4103,(R u82 Z910 82)⟩,⟨(R u91 Z1273 91),(R (R Z2964 u123 123) u125 125),(R u91 Z1273 91),(R u91 Z1273 91)⟩⟩,⟨⟨Z349,Z1789,Z3902,Z349⟩,⟨Z664,(R u98 Z2145 98),Z4002,Z664⟩,⟨(R u82 Z999 82),(R u34 (R u18 Z2561 18) 34),Z4121,(R u82 Z999 82)⟩,⟨(R u91 Z1370 91),Z3337,(R u91 Z1370 91),(R u91 Z1370 91)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1497 u95 95) u125 125),Z3613,(R u65 Z118 65)⟩,⟨(R Z510 u66 66),Z1892,Z3930,(R Z510 u66 66)⟩,⟨Z781,Z2229,(R Z4032 u124 124),Z781⟩,⟨(R u82 Z1109 82),(R Z2749 u119 119),(R Z4152 u126 126),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u128 (R u96 Z1651 96) 128),Z3760,(R u65 Z232 65)⟩,⟨Z556,(R (R Z2005 u111 111) u119 119),(R Z3957 u120 120),Z556⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2323 u111 111) u125 125),Z4082,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1198,(R u55 Z2860 55),Z1198,Z1198⟩⟩,⟨⟨Z332,(R u98 Z1735 98),Z3866,Z332⟩,⟨Z647,Z2096,(R Z3977 u120 120),Z647⟩,⟨Z950,(R (R Z2459 u47 47) u64 64),Z4108,Z950⟩,⟨Z1286,(R (R Z3017 u124 124) u126 126),Z1286,Z1286⟩⟩,⟨⟨Z400,Z1794,Z3908,Z400⟩,⟨Z695,(R u98 Z2154 98),(R Z4009 u120 120),Z695⟩,⟨Z1051,(R u98 (R u82 Z2587 82) 98),Z4126,Z1051⟩,⟨(R (R (R u91 Z1390 91) u95 95) u123 123),Z3456,(R (R (R u91 Z1390 91) u95 95) u123 123),(R (R (R u91 Z1390 91) u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u96 (R u91 Z1421 91) 96),Z3467,(R u65 Z24 65)⟩,⟨(R u65 Z440 65),(R u98 Z1826 98),Z3915,(R u65 Z440 65)⟩,⟨Z723,(R (R Z2191 u47 47) u59 59),Z4018,Z723⟩,⟨Z1059,(R (R Z2641 u119 119) u123 123),(R Z4134 u112 112),Z1059⟩⟩,⟨⟨(R u65 Z129 65),Z1510,Z3661,(R u65 Z129 65)⟩,⟨Z542,(R u34 Z1918 34),(R Z3938 u124 124),Z542⟩,⟨Z792,Z2240,Z4055,Z792⟩,⟨(R u82 Z1121 82),(R (R Z2800 u120 120) u126 126),(R Z4157 u126 126),(R u82 Z1121 82)⟩⟩,⟨⟨Z275,(R u34 (R u1 Z1668 1) 34),Z3773,Z275⟩,⟨Z612,Z2019,Z3965,Z612⟩,⟨(R u18 (R Z900 u2 2) 18),Z2329,Z4091,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u96 Z1222 96),(R Z2885 u64 64),(R u96 Z1222 96),(R u96 Z1222 96)⟩⟩,⟨⟨Z341,Z1746,Z3876,Z341⟩,⟨Z653,Z2106,Z3986,Z653⟩,⟨Z962,Z2525,Z4114,Z962⟩,⟨(R u82 Z1323 82),(R (R Z3198 u61 61) u64 64),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u96 Z1432 96),Z3538,(R u65 Z29 65)⟩,⟨(R u65 Z447 65),(R u98 Z1836 98),Z3919,(R u65 Z447 65)⟩,⟨Z752,Z2211,Z4024,Z752⟩,⟨Z1070,Z2647,(R Z4138 u112 112),Z1070⟩⟩,⟨⟨(R u1 Z195 1),(R u96 Z1538 96),Z3719,(R u1 Z195 1)⟩,⟨(R u91 Z546 91),(R u98 Z1938 98),Z3943,(R u91 Z546 91)⟩,⟨(R u96 Z809 96),(R (R Z2270 u112 112) u124 124),(R Z4061 u120 120),(R u96 Z809 96)⟩,⟨Z1156,(R u63 (R u55 Z2814 55) 63),(R (R Z4163 u120 120) u124 124),Z1156⟩⟩,⟨⟨Z308,(R u98 (R u65 Z1694 65) 98),Z3840,Z308⟩,⟨Z618,Z2041,Z3970,Z618⟩,⟨(R u82 Z906 82),Z2339,Z4098,(R u82 Z906 82)⟩,⟨(R u91 Z1262 91),(R (R Z2959 u123 123) u125 125),(R u91 Z1262 91),(R u91 Z1262 91)⟩⟩,⟨⟨Z345,Z1778,Z3897,Z345⟩,⟨Z659,Z2115,Z3996,Z659⟩,⟨(R u18 Z985 18),Z2541,Z4118,(R u18 Z985 18)⟩,⟨(R u82 Z1334 82),Z3317,(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z1494 u95 95),Z3591,(R (R u65 Z34 65) u66 66)⟩,⟨Z459,Z1852,Z3927,Z459⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2222 u111 111) u123 123),Z4029,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1103 82),Z2745,Z4142,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u128 (R u96 Z1647 96) 128),Z3756,(R u65 Z226 65)⟩,⟨Z551,(R u98 Z1950 98),(R Z3952 u112 112),Z551⟩,⟨(R u96 Z820 96),(R (R Z2299 u47 47) u61 61),Z4079,(R u96 Z820 96)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u63 (R u55 Z2823 55) 63),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z329,(R u98 Z1730 98),Z3860,Z329⟩,⟨Z634,Z2076,Z3974,Z634⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2376 u112 112) u126 126),Z4104,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u91 Z1274 91),Z2965,(R u91 Z1274 91),(R u91 Z1274 91)⟩⟩,⟨⟨Z382,Z1790,Z3905,Z382⟩,⟨Z666,(R u98 Z2148 98),Z4004,Z666⟩,⟨(R u82 Z1000 82),(R u98 (R u82 Z2577 82) 98),(R Z4122 u124 124),(R u82 Z1000 82)⟩,⟨(R u91 Z1375 91),Z3339,(R u91 Z1375 91),(R u91 Z1375 91)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1499 u95 95) u125 125),Z3632,(R u65 Z125 65)⟩,⟨Z512,Z1893,(R Z3931 u112 112),Z512⟩,⟨Z782,Z2230,(R Z4033 u126 126),Z782⟩,⟨(R u82 Z1113 82),(R (R Z2750 u119 119) u125 125),Z4153,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u128 (R u96 Z1652 96) 128),Z3762,(R u65 Z233 65)⟩,⟨(R u91 Z557 91),(R (R Z2008 u111 111) u119 119),(R Z3959 u124 124),(R u91 Z557 91)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2324 u111 111),Z4084,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u96 Z1210 96),(R u55 Z2862 55),(R u96 Z1210 96),(R u96 Z1210 96)⟩⟩,⟨⟨Z333,(R u98 Z1736 98),Z3868,Z333⟩,⟨Z648,Z2097,Z3978,Z648⟩,⟨(R u91 Z952 91),(R (R Z2460 u47 47) u64 64),(R Z4110 u120 120),(R u91 Z952 91)⟩,⟨Z1288,(R (R Z3092 u59 59) u64 64),Z1288,Z1288⟩⟩,⟨⟨Z403,Z1795,(R Z3909 u112 112),Z403⟩,⟨Z718,(R u98 Z2157 98),(R Z4010 u120 120),Z718⟩,⟨Z1052,Z2594,Z4127,Z1052⟩,⟨(R (R (R u91 Z1392 91) u95 95) u123 123),Z3460,(R (R (R u91 Z1392 91) u95 95) u123 123),(R (R (R u91 Z1392 91) u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u91 Z1423 91),Z3488,(R u65 Z25 65)⟩,⟨(R u65 Z441 65),(R u98 Z1827 98),(R Z3916 u124 124),(R u65 Z441 65)⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z2193 u47 47) u59 59),Z4021,(R (R Z747 u31 31) u47 47)⟩,⟨Z1064,(R (R Z2642 u119 119) u123 123),(R Z4135 u112 112),Z1064⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1527 96),Z3670,(R u65 Z130 65)⟩,⟨Z543,(R u34 Z1922 34),(R Z3939 u126 126),Z543⟩,⟨Z795,Z2242,(R Z4056 u112 112),Z795⟩,⟨Z1126,(R (R Z2805 u120 120) u126 126),(R Z4158 u120 120),Z1126⟩⟩,⟨⟨Z276,(R u34 (R u1 Z1669 1) 34),Z3774,Z276⟩,⟨Z614,Z2020,Z3967,Z614⟩,⟨(R u82 Z901 82),Z2331,Z4092,(R u82 Z901 82)⟩,⟨(R u96 Z1225 96),(R (R Z2933 u59 59) u61 61),(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩,⟨⟨Z342,Z1763,Z3881,Z342⟩,⟨Z654,Z2109,Z3992,Z654⟩,⟨(R u91 Z963 91),Z2537,(R Z4115 u112 112),(R u91 Z963 91)⟩,⟨(R u82 Z1325 82),(R (R Z3199 u61 61) u64 64),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u96 Z1437 96),Z3542,(R u65 Z30 65)⟩,⟨(R u65 Z449 65),(R u98 Z1837 98),Z3921,(R u65 Z449 65)⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z2217 u111 111) u123 123),(R Z4025 u112 112),(R (R Z773 u95 95) u111 111)⟩,⟨Z1072,Z2652,(R (R Z4139 u112 112) u124 124),Z1072⟩⟩,⟨⟨(R u1 Z212 1),(R u96 Z1540 96),Z3733,(R u1 Z212 1)⟩,⟨Z547,(R u98 Z1942 98),Z3948,Z547⟩,⟨(R u96 Z811 96),(R (R Z2275 u112 112) u124 124),Z4062,(R u96 Z811 96)⟩,⟨Z1161,(R u63 (R u55 Z2815 55) 63),(R (R Z4164 u120 120) u126 126),Z1161⟩⟩,⟨⟨Z310,(R u98 (R u65 Z1695 65) 98),Z3854,Z310⟩,⟨Z621,Z2044,Z3971,Z621⟩,⟨(R u82 Z907 82),Z2345,(R Z4100 u124 124),(R u82 Z907 82)⟩,⟨(R u91 Z1264 91),(R (R Z2960 u123 123) u125 125),(R u91 Z1264 91),(R u91 Z1264 91)⟩⟩,⟨⟨Z346,Z1779,Z3899,Z346⟩,⟨Z660,(R u34 Z2122 34),Z3998,Z660⟩,⟨(R u82 Z997 82),(R u34 (R u18 Z2551 18) 34),Z4119,(R u82 Z997 82)⟩,⟨Z1337,Z3327,Z1337,Z1337⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1495 u95 95) u125 125),Z3595,(R u1 Z99 1)⟩,⟨Z497,Z1875,Z3928,Z497⟩,⟨Z777,Z2223,(R Z4030 u120 120),Z777⟩,⟨(R u82 Z1107 82),(R (R Z2747 u119 119) u125 125),(R Z4145 u120 120),(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u128 (R u96 Z1648 96) 128),Z3758,(R u65 Z227 65)⟩,⟨(R u91 Z554 91),Z1958,Z3954,(R u91 Z554 91)⟩,⟨(R Z825 u112 112),(R (R Z2300 u47 47) u61 61),Z4080,(R Z825 u112 112)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u63 (R u55 Z2824 55) 63),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z330,(R u98 Z1731 98),Z3861,Z330⟩,⟨Z645,Z2093,Z3975,Z645⟩,⟨Z917,(R (R Z2456 u47 47) u64 64),(R Z4105 u112 112),Z917⟩,⟨(R u91 Z1277 91),Z2966,(R u91 Z1277 91),(R u91 Z1277 91)⟩⟩,⟨⟨Z391,Z1791,Z3906,Z391⟩,⟨Z670,(R u98 Z2151 98),Z4005,Z670⟩,⟨(R u82 Z1009 82),(R u98 (R u82 Z2583 82) 98),(R Z4123 u126 126),(R u82 Z1009 82)⟩,⟨(R u91 Z1381 91),Z3341,(R u91 Z1381 91),(R u91 Z1381 91)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1500,Z3635,(R u65 Z126 65)⟩,⟨Z519,Z1894,Z3933,Z519⟩,⟨Z784,Z2231,Z4052,Z784⟩,⟨(R u82 Z1115 82),(R (R Z2752 u119 119) u125 125),(R Z4154 u120 120),(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u96 (R Z1653 u95 95) 96),Z3763,(R u65 Z237 65)⟩,⟨(R u91 Z558 91),(R (R Z2009 u111 111) u119 119),(R Z3960 u126 126),(R u91 Z558 91)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2325 u111 111) u125 125),(R Z4086 u112 112),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1211,(R u55 Z2863 55),Z1211,Z1211⟩⟩,⟨⟨Z335,(R u98 Z1739 98),Z3873,Z335⟩,⟨Z650,Z2100,(R Z3979 u124 124),Z650⟩,⟨Z953,Z2488,Z4111,Z953⟩,⟨(R u82 Z1316 82),(R (R Z3093 u59 59) u64 64),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u1 Z408 1),Z1796,Z3911,(R u1 Z408 1)⟩,⟨Z719,(R u98 Z2160 98),Z4012,Z719⟩,⟨Z1053,Z2597,(R Z4129 u120 120),Z1053⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),Z3462,(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R (R u91 Z1393 91) u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u96 (R u91 Z1425 91) 96),Z3489,(R u65 Z26 65)⟩,⟨(R u65 Z443 65),(R u98 Z1828 98),(R Z3917 u126 126),(R u65 Z443 65)⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z2195 u47 47) u59 59),Z4022,(R (R Z748 u31 31) u47 47)⟩,⟨Z1065,(R (R Z2645 u119 119) u123 123),(R Z4136 u112 112),Z1065⟩⟩,⟨⟨(R Z190 u66 66),(R u96 Z1528 96),Z3691,(R Z190 u66 66)⟩,⟨(R u91 Z544 91),(R u98 Z1932 98),Z3940,(R u91 Z544 91)⟩,⟨(R u96 Z806 96),Z2253,Z4058,(R u96 Z806 96)⟩,⟨Z1129,(R u63 (R u55 Z2808 55) 63),(R Z4160 u124 124),Z1129⟩⟩,⟨⟨(R Z296 u66 66),(R u98 (R u65 Z1689 65) 98),Z3826,(R Z296 u66 66)⟩,⟨Z615,Z2031,Z3968,Z615⟩,⟨(R u82 Z902 82),Z2332,(R Z4095 u120 120),(R u82 Z902 82)⟩,⟨(R Z1231 u120 120),(R (R Z2934 u59 59) u61 61),(R Z1231 u120 120),(R Z1231 u120 120)⟩⟩,⟨⟨Z343,Z1769,Z3895,Z343⟩,⟨Z656,Z2112,Z3994,Z656⟩,⟨Z966,Z2538,Z4116,Z966⟩,⟨(R u82 Z1329 82),(R (R Z3200 u61 61) u64 64),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1470 u31 31) u61 61),Z3582,(R u65 Z31 65)⟩,⟨(R u65 Z450 65),(R u98 Z1838 98),Z3922,(R u65 Z450 65)⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z2219 u111 111) u123 123),Z4027,(R (R Z774 u95 95) u111 111)⟩,⟨(R u18 Z1087 18),(R (R Z2699 u120 120) u124 124),(R (R Z4140 u112 112) u126 126),(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1551 u126 126),Z3735,(R u65 Z221 65)⟩,⟨(R u91 Z548 91),(R u98 Z1943 98),Z3949,(R u91 Z548 91)⟩,⟨(R u96 Z815 96),Z2276,(R Z4063 u124 124),(R u96 Z815 96)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u63 (R u55 Z2817 55) 63),(R Z4165 u124 124),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z320,(R u34 Z1719 34),Z3858,Z320⟩,⟨Z622,(R (R Z2063 u112 112) u120 120),(R Z3972 u112 112),Z622⟩,⟨(R u82 Z909 82),Z2362,(R Z4102 u126 126),(R u82 Z909 82)⟩,⟨(R u91 Z1265 91),(R (R Z2961 u123 123) u125 125),(R u91 Z1265 91),(R u91 Z1265 91)⟩⟩,⟨⟨Z347,Z1780,Z3900,Z347⟩,⟨Z663,(R u34 Z2137 34),(R Z4000 u112 112),Z663⟩,⟨(R u82 Z998 82),(R u34 (R u18 Z2557 18) 34),(R Z4120 u120 120),(R u82 Z998 82)⟩,⟨(R u91 Z1369 91),Z3328,(R u91 Z1369 91),(R u91 Z1369 91)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1496 u95 95) u125 125),Z3596,(R u1 Z103 1)⟩,⟨(R Z509 u66 66),Z1881,Z3929,(R Z509 u66 66)⟩,⟨Z779,Z2226,Z4031,Z779⟩,⟨(R u82 Z1108 82),(R (R Z2748 u119 119) u125 125),(R Z4146 u120 120),(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u128 (R u96 Z1650 96) 128),Z3759,(R u65 Z231 65)⟩,⟨(R u91 Z555 91),Z1997,Z3955,(R u91 Z555 91)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2320,Z4081,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1192,(R u63 (R u55 Z2826 55) 63),Z1192,Z1192⟩⟩,⟨⟨Z331,(R u98 Z1732 98),Z3863,Z331⟩,⟨Z646,Z2094,Z3976,Z646⟩,⟨(R u91 Z948 91),(R (R Z2458 u47 47) u64 64),Z4106,(R u91 Z948 91)⟩,⟨Z1280,Z2978,Z1280,Z1280⟩⟩,⟨⟨Z395,Z1792,Z3907,Z395⟩,⟨Z694,(R u98 Z2152 98),Z4006,Z694⟩,⟨(R u82 Z1011 82),(R u98 (R u82 Z2586 82) 98),(R Z4124 u112 112),(R u82 Z1011 82)⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),Z3452,(R (R (R u91 Z1389 91) u95 95) u123 123),(R (R (R u91 Z1389 91) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1507,Z3639,(R u65 Z127 65)⟩,⟨Z539,Z1898,Z3934,Z539⟩,⟨Z786,Z2233,Z4053,Z786⟩,⟨(R u82 Z1119 82),Z2753,Z4155,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u34 (R u1 Z1663 1) 34),Z3764,(R u65 Z238 65)⟩,⟨Z560,(R (R Z2010 u111 111) u119 119),Z3962,Z560⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2326 u111 111) u125 125),Z4088,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u96 Z1213 96),(R u55 Z2865 55),(R u96 Z1213 96),(R u96 Z1213 96)⟩⟩,⟨⟨Z336,(R u98 Z1742 98),Z3874,Z336⟩,⟨Z651,Z2102,(R Z3980 u126 126),Z651⟩,⟨(R u91 Z960 91),Z2511,(R Z4112 u124 124),(R u91 Z960 91)⟩,⟨(R u82 Z1319 82),(R (R Z3094 u59 59) u64 64),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z417 1),(R u34 Z1800 34),Z3912,(R u1 Z417 1)⟩,⟨Z720,(R u98 Z2163 98),(R Z4014 u124 124),Z720⟩,⟨Z1057,(R u55 Z2600 55),(R Z4131 u124 124),Z1057⟩,⟨Z1394,Z3463,Z1394,Z1394⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p798063 ok798063)
