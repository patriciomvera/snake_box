import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s2577808 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 10939924496) (lf 90119) (lf 90119)) (lf 1288047087694561294) (lf 68723839311931) (lf 139103053652125)) (node (node (lf 24740957921293) (lf 123155906297886) (lf 24740957921293) (lf 24740957921293)) (lf 1384611) (lf 1630279) (lf 130307900154029)) (node (node (lf 7674638256168252850312) (lf 933942) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906218155) (lf 114912858300615) (lf 3219847)) (node (node (lf 7969822190145161576584) (lf 131956025983066) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 102816485367955) (lf 16443416725) (lf 3522881))) (node (node (node (lf 1543626759) (lf 138548129792016) (lf 1543626759) (lf 1543626759)) (lf 53328528793625) (lf 139100906021045) (lf 123709823844560)) (node (node (lf 43432789811215) (lf 1335363) (lf 43432789811215) (lf 43432789811215)) (lf 88859811084653856798556166) (lf 15638012103) (lf 647215)) (node (node (lf 12013723795) (lf 138550948364346) (lf 12013723795) (lf 12013723795)) (lf 11142049619144025096206) (lf 62128917192721) (lf 3490073)) (node (node (lf 87421711769739) (lf 16107044965) (lf 87421711769739) (lf 87421711769739)) (lf 12416622741) (lf 15101272265) (lf 3440987))) (node (node (node (lf 40133852274697) (lf 131951596797976) (lf 40133852274697) (lf 40133852274697)) (lf 106113677910173) (lf 35738222010417) (lf 7047274595)) (node (node (lf 96217938911371) (lf 983075) (lf 96217938911371) (lf 96217938911371)) (lf 15637815465) (lf 120410282221707) (lf 1666395641519816786)) (node (node (lf 954862087519248530) (lf 14630469699) (lf 954862087519248530) (lf 954862087519248530)) (lf 35737416572945) (lf 132505178546321) (lf 3309861)) (node (node (lf 8043492070650799079562) (lf 138554169589866) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 66524279136309) (lf 120960977617050) (lf 3342697))) (node (node (node (lf 5033271307) (lf 10469818396) (lf 5033271307) (lf 5033271307)) (lf 123708011454617) (lf 811075) (lf 7315742763)) (node (node (lf 97316511015053) (lf 131953073193006) (lf 97316511015053) (lf 97316511015053)) (lf 129205167022219) (lf 7315496973) (lf 1693419988130136120)) (node (node (lf 48932092846103) (lf 16913031292) (lf 48932092846103) (lf 48932092846103)) (lf 106114751733905) (lf 6241820755) (lf 3408183)) (node (lf 103914654638229) (lf 1414163272303001642) (lf 105180088500219139439820828) (lf 3424633)))) (node (node (node (node (lf 1335431) (lf 105562780467216) (lf 1335431) (lf 1335431)) (lf 720663361889681550) (lf 68723570860077) (lf 9298167940976811278492)) (node (node (lf 112710479093899) (lf 128653464518686) (lf 112710479093899) (lf 112710479093899)) (lf 1482921) (lf 13490512007) (lf 8855504637150434525356)) (node (node (lf 1812111379) (lf 12482797626) (lf 1812111379) (lf 1812111379)) (lf 12684992653) (lf 114363102478534) (lf 3350935)) (node (node (lf 32437673631771) (lf 15033213024) (lf 32437673631771) (lf 32437673631771)) (lf 1482805) (lf 1777815) (lf 3227973))) (node (node (node (lf 10134560903) (lf 95667712540696) (lf 10134560903) (lf 10134560903)) (lf 18143888220177) (lf 106115557138589) (lf 123709555343520)) (node (node (lf 43432789794823) (lf 14630469667) (lf 43432789794823) (lf 43432789794823)) (lf 1384489) (lf 14027399305) (lf 7584194609)) (node (node (lf 14161436819) (lf 119859653066816) (lf 14161436819) (lf 14161436819)) (lf 792729753094504590) (lf 114912858316945) (lf 3490077)) (node (node (lf 120407060603027) (lf 983141) (lf 120407060603027) (lf 120407060603027)) (lf 16443154581) (lf 123709622395033) (lf 3318163))) (node (node (node (lf 110511187370119) (lf 86871887822876) (lf 110511187370119) (lf 110511187370119)) (lf 123705863954585) (lf 1441187618644951072) (lf 1908841)) (node (node (lf 113810124955783) (lf 11677384750) (lf 113810124955783) (lf 113810124955783)) (lf 8560118009301034123400) (lf 129207314768011) (lf 2007157)) (node (node (lf 30238650343447) (lf 1876163) (lf 30238650343447) (lf 30238650343447)) (lf 106114751783085) (lf 8855378520966094717072) (lf 3309863)) (node (node (lf 8043618172539877081226) (lf 983154) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 66524279136297) (lf 53332555817045) (lf 3285391))) (node (node (node (lf 2885902347) (lf 10469965852) (lf 2885902347) (lf 2885902347)) (lf 8265006124671624773776) (lf 1859779) (lf 129758144512202)) (node (node (lf 97317584773263) (lf 12482723894) (lf 97317584773263) (lf 97317584773263)) (lf 3288703019) (lf 13758980237) (lf 1711436585663037532)) (node (node (lf 84122774184073) (lf 15369617486) (lf 84122774184073) (lf 84122774184073)) (lf 7084346957107568115856) (lf 5973385237) (lf 3359035)) (node (lf 121508719730837) (lf 103916399648939) (lf 123709890977949) (lf 3187075)))) (node (node (node (node (lf 1597579) (lf 119856431841296) (lf 1597579) (lf 1597579)) (lf 87421510402190) (lf 68723839311917) (lf 1585320401323098192)) (node (node (lf 112711552966797) (lf 138549069316126) (lf 112711552966797) (lf 112711552966797)) (lf 1876149) (lf 7047094345) (lf 925799)) (node (node (lf 5570224147) (lf 123157785346106) (lf 5570224147) (lf 5570224147)) (lf 1433647) (lf 113813011087502) (lf 3383707)) (node (node (lf 50029859659795) (lf 131956428636256) (lf 50029859659795) (lf 50029859659795)) (lf 7852204085) (lf 118761350283414) (lf 3424585))) (node (node (node (lf 11208351879) (lf 10201096216) (lf 11208351879) (lf 11208351879)) (lf 53328528777233) (lf 139101174472861) (lf 827491)) (node (node (lf 96216999387275) (lf 835619) (lf 96216999387275) (lf 96216999387275)) (lf 7046832169) (lf 8560262142083443769480) (lf 132507057856689)) (node (node (lf 10182981059645284720658) (lf 12885737536) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 1450033) (lf 132506252353743) (lf 3440927)) (node (node (lf 102815008776339) (lf 15704342630) (lf 102815008776339) (lf 102815008776339)) (lf 30239992635415) (lf 1558296054712582170) (lf 3490145))) (node (node (node (lf 110512261243017) (lf 102265050841116) (lf 110512261243017) (lf 110512261243017)) (lf 88521223381137) (lf 869298094524989600) (lf 66527500509225)) (node (node (lf 7600770206283894702214) (lf 13087653934) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 90068884532266470469812234) (lf 5436448843) (lf 112434676557187076642734132)) (node (node (lf 10268893331) (lf 15705071722) (lf 10268893331) (lf 10268893331)) (lf 97318524493969) (lf 63228026183699) (lf 3359023)) (node (lf 85837127663781805736280076) (lf 66524816023593) (lf 68725718605909) (lf 3424627))) (node (node (node (lf 13624254603) (lf 95668115193886) (lf 13624254603) (lf 13624254603)) (lf 417827) (lf 1745091) (lf 129207784521898)) (node (node (lf 114908697043081) (lf 13825065014) (lf 114908697043081) (lf 114908697043081)) (lf 4094042157) (lf 15906611405) (lf 139104127525053)) (node (node (lf 119309428007063) (lf 13825359950) (lf 119309428007063) (lf 119309428007063)) (lf 1466419) (lf 14832804051) (lf 3522875)) (node (lf 8117414157133615939732) (lf 103366643826842) (lf 121510733389981) (lf 3416479)))) (node (node (node (node (lf 1105927) (lf 128652524994576) (lf 1105927) (lf 1105927)) (lf 35736342749213) (lf 106115557187757) (lf 12986944727638820388896)) (node (node (lf 17043571204107) (lf 12482723875) (lf 17043571204107) (lf 17043571204107)) (lf 56628540153895) (lf 7047028745) (lf 876623)) (node (node (lf 10403094675) (lf 128655343566906) (lf 10403094675) (lf 10403094675)) (lf 3288719375) (lf 62128917192783) (lf 3277077)) (node (node (lf 50031738707987) (lf 835685) (lf 50031738707987) (lf 50031738707987)) (lf 12685058227) (lf 66526963769369) (lf 3211601))) (node (node (node (lf 13356032135) (lf 123155503644696) (lf 13356032135) (lf 13356032135)) (lf 53330676293657) (lf 9298023808194401697964) (lf 1876195)) (node (node (lf 113809185431687) (lf 16107044899) (lf 113809185431687) (lf 113809185431687)) (lf 11342766217) (lf 120410416455883) (lf 132506990543024)) (node (node (lf 117108257235091) (lf 12885884992) (lf 117108257235091) (lf 117108257235091)) (lf 62126769446959) (lf 123709085556881) (lf 3178789)) (node (node (lf 120409073901723) (lf 16912449638) (lf 120409073901723) (lf 120409073901723)) (lf 1396146124410372118) (lf 121510733373595) (lf 3195235))) (node (node (node (lf 1138699) (lf 113260167282716) (lf 1138699) (lf 1138699)) (lf 123705863938193) (lf 106115221553312) (lf 1080992018976014504)) (node (node (lf 26939175854093) (lf 11677769774) (lf 26939175854093) (lf 26939175854093)) (lf 129205167038635) (lf 7315529805) (lf 134705476960436)) (node (node (lf 10671546515) (lf 1597554) (lf 10671546515) (lf 10671546515)) (lf 132503030849681) (lf 14698569875) (lf 3309875)) (node (lf 103914386186389) (lf 105565532881064) (lf 53332555767837) (lf 3342709))) (node (node (node (lf 11476885643) (lf 10603749406) (lf 11476885643) (lf 11476885643)) (lf 1466531) (lf 1745101) (lf 132507057873101)) (node (node (lf 6493974569610265067656) (lf 1876022) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7315365933) (lf 5436465227) (lf 139104060407996)) (node (node (lf 6789122479188201341064) (lf 14630559834) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 63225878470707) (lf 16443449557) (lf 3408193)) (node (lf 1302559) (lf 1548349) (lf 139103322218701) (lf 3383707))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 95667175669776) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1288046537603203086) (lf 33539064504349) (lf 9298167940976811344076)) (node (node (lf 42333143965709) (lf 10604027934) (lf 42333143965709) (lf 42333143965709)) (lf 1417379) (lf 43435608825863) (lf 139104396091597)) (node (node (lf 7674638256168252833928) (lf 983094) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685025453) (lf 114912858300559) (lf 3227907)) (node (node (lf 7969822190145161560200) (lf 14630666330) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 102266662445218) (lf 9003002018649834406036) (lf 3547567))) (node (node (node (lf 2617368583) (lf 85772107743256) (lf 2617368583) (lf 2617368583)) (lf 35736342749201) (lf 103916399599773) (lf 1013430876934635680)) (node (node (lf 43433863553039) (lf 1597603) (lf 43433863553039) (lf 43433863553039)) (lf 96218610196615) (lf 13490512009) (lf 1974385)) (node (node (lf 14161207443) (lf 12885450816) (lf 14161207443) (lf 14161207443)) (lf 97318524510351) (lf 101553901283135817486237712) (lf 3522841)) (node (node (lf 102815008792731) (lf 16108003440) (lf 102815008792731) (lf 102815008792731)) (lf 16443187381) (lf 15101272217) (lf 3490139))) (node (node (node (lf 40134926016521) (lf 10201481240) (lf 40134926016521) (lf 40134926016521)) (lf 123705863954589) (lf 1441187618913452080) (lf 57731273482279)) (node (node (lf 113810124955787) (lf 1335416) (lf 113810124955787) (lf 113810124955787)) (lf 12416524425) (lf 129207314800843) (lf 1666395641519816754)) (node (node (lf 1237015) (lf 14631329882) (lf 1237015) (lf 1237015)) (lf 62126769446953) (lf 132506252353681) (lf 3326245)) (node (node (lf 8043618172539944263826) (lf 16107061360) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 35737953558569) (lf 120960977551514) (lf 3244397))) (node (node (node (lf 1812062219) (lf 128653330300956) (lf 1812062219) (lf 1812062219)) (lf 123708011454609) (lf 1630403) (lf 7181459531)) (node (node (lf 114908697059469) (lf 11677876270) (lf 114908697059469) (lf 114908697059469)) (lf 6862972516324592599178) (lf 14027432139) (lf 1693419987324829752)) (node (node (lf 48932092846101) (lf 119860592590926) (lf 48932092846101) (lf 48932092846101)) (lf 132504104607913) (lf 7852433491) (lf 3424567)) (node (lf 121508719763613) (lf 1414163272303001626) (lf 123709890978005) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 9664225296) (lf 1597575) (lf 1597575)) (lf 87971601793174) (lf 68723570860061) (lf 9298154428528259072156)) (node (node (lf 95118293082253) (lf 131951999451166) (lf 95118293082253) (lf 95118293082253)) (lf 1876137) (lf 13893165191) (lf 9298226494919463764140)) (node (node (lf 3422724115) (lf 13087752250) (lf 3422724115) (lf 3422724115)) (lf 15906349229) (lf 936862535504150670) (lf 3449251)) (node (node (lf 50029859676187) (lf 15369764960) (lf 50029859676187) (lf 50029859676187)) (lf 3825639475) (lf 1728711) (lf 3260741))) (node (node (node (lf 11208302727) (lf 10200989720) (lf 11208302727) (lf 11208302727)) (lf 35736342732825) (lf 139101174472885) (lf 1013430876934635680)) (node (node (lf 43433863667727) (lf 14631067738) (lf 43433863667727) (lf 43433863667727)) (lf 3288670247) (lf 15638143177) (lf 7584161873)) (node (node (lf 7748434236364146507923) (lf 123158187999296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 96768768688270) (lf 123709085573321) (lf 3522845)) (node (node (lf 102814874558603) (lf 1876088) (lf 102814874558603) (lf 102814874558603)) (lf 9002857885867424759956) (lf 1794139) (lf 3375457))) (node (node (node (lf 92919001391241) (lf 10940022812) (lf 92919001391241) (lf 92919001391241)) (lf 106113677910161) (lf 106115557171377) (lf 66528037642343)) (node (node (lf 113811198697607) (lf 102266258800686) (lf 113811198697607) (lf 113811198697607)) (lf 1400875) (lf 8043708269824413548682) (lf 68727597867123)) (node (node (lf 30238650327059) (lf 835651) (lf 30238650327059) (lf 30238650327059)) (lf 97318524526737) (lf 8855446076609772716176) (lf 3244331)) (node (node (lf 1286173) (lf 16912449650) (lf 1286173) (lf 1286173)) (lf 66524279136281) (lf 53332555817037) (lf 3482023))) (node (node (node (lf 5033517067) (lf 138548935098396) (lf 5033517067) (lf 5033517067)) (lf 8265006124671490523280) (lf 11953940565911115726914) (lf 129758144512170)) (node (node (lf 114909770817679) (lf 12885426230) (lf 114909770817679) (lf 114909770817679)) (lf 4094009387) (lf 14832771277) (lf 1711436585663037500)) (node (node (lf 101715094462613) (lf 13825261646) (lf 101715094462613) (lf 101715094462613)) (lf 8855301943827497320616) (lf 6241820693) (lf 3391803)) (node (lf 121508719730829) (lf 103916399583387) (lf 139103053766869) (lf 3219847)))) (node (node (node (node (lf 1335443) (lf 123154966773776) (lf 1335443) (lf 1335443)) (lf 1318945) (lf 68723839311901) (lf 1585320401323098144)) (node (node (lf 918828891648401546) (lf 11677319203) (lf 918828891648401546) (lf 918828891648401546)) (lf 1026919682631073954) (lf 5436416009) (lf 925775)) (node (node (lf 3422773267) (lf 12483076154) (lf 3422773267) (lf 3422773267)) (lf 3288719403) (lf 1712209) (lf 3244303)) (node (node (lf 32437673615371) (lf 15033319520) (lf 32437673615371) (lf 32437673615371)) (lf 7852236853) (lf 1777753) (lf 3162443))) (node (node (node (lf 13355835527) (lf 13087473688) (lf 13355835527) (lf 13355835527)) (lf 53330676293661) (lf 139100905971869) (lf 860261)) (node (node (lf 113809185431691) (lf 1335398) (lf 113809185431691) (lf 113809185431691)) (lf 3825541129) (lf 1663051) (lf 132507057660081)) (node (node (lf 10182981059645553156114) (lf 128655746220096) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 35737416622125) (lf 123709085573265) (lf 3473695)) (node (node (lf 120407194820755) (lf 16107044966) (lf 120407194820755) (lf 120407194820755)) (lf 1396146674501828646) (lf 1558295504352788506) (lf 3514795))) (node (node (node (lf 900812294115631238) (lf 105563585773596) (lf 900812294115631238) (lf 900812294115631238)) (lf 106113677893785) (lf 106115490054320) (lf 108807456308923179341512744)) (node (node (lf 7600842263877932630150) (lf 113261375242286) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 102816082665643) (lf 7315497035) (lf 139104664330421)) (node (node (lf 87421443301511) (lf 16107044931) (lf 87421443301511) (lf 87421443301511)) (lf 132503030849705) (lf 14698586323) (lf 3211569)) (node (lf 103914654638235) (lf 66524816023577) (lf 68725718605901) (lf 3506547))) (node (node (node (lf 10403045515) (lf 10603642910) (lf 10403045515) (lf 10403045515)) (lf 811043) (lf 1679561) (lf 1941613)) (node (node (lf 114910844559501) (lf 14630469686) (lf 114910844559501) (lf 114910844559501)) (lf 3288702989) (lf 14832738445) (lf 139104597410012)) (node (node (lf 101715094446217) (lf 13825409102) (lf 101715094446217) (lf 101715094446217)) (lf 32439284441139) (lf 16443416787) (lf 3277117)) (node (lf 8117414157133615939724) (lf 103366643761306) (lf 139103053766813) (lf 3441021)))) (node (node (node (node (lf 1006706695) (lf 131951059927056) (lf 1006706695) (lf 1006706695)) (lf 53328528793629) (lf 106115557187741) (lf 123709890961617)) (node (node (lf 17043571204103) (lf 12483584058) (lf 17043571204103) (lf 17043571204103)) (lf 30239724199943) (lf 99135754527527676485877768) (lf 876591)) (node (node (lf 12013707411) (lf 131953878499386) (lf 12013707411) (lf 12013707411)) (lf 3154468903) (lf 53331750412305) (lf 3293461)) (node (node (lf 50031738707979) (lf 1876070) (lf 50031738707979) (lf 50031738707979)) (lf 12148170901) (lf 12691900403601361141784) (lf 3211609))) (node (node (node (lf 7305658333200028598407) (lf 15369175064) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 53330676293649) (lf 9298010295745849426076) (lf 1908965)) (node (node (lf 96217938927759) (lf 16107462768) (lf 96217938927759) (lf 96217938927759)) (lf 15637749927) (lf 129206509478091) (lf 132506722107568)) (node (node (lf 99516339658901) (lf 138551351017536) (lf 99516339658901) (lf 99516339658901)) (lf 62125695688721) (lf 132505178579089) (lf 3195173)) (node (node (lf 120409073868947) (lf 131957099724906) (lf 120409073868947) (lf 120409073868947)) (lf 1515577) (lf 120410684874907) (lf 3309923))) (node (node (node (lf 1006739467) (lf 119857237147676) (lf 1006739467) (lf 1006739467)) (lf 123708011454621) (lf 1597507) (lf 128108407095464)) (node (node (lf 82209907429036952849072140) (lf 15369355310) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 102816082649227) (lf 5436448781) (lf 66528305946681)) (node (node (lf 10671546503) (lf 983107) (lf 10671546503) (lf 10671546503)) (lf 106114751766673) (lf 981901281160872082) (lf 3326259)) (node (lf 121506572230805) (lf 101716906541208) (lf 68725987057741) (lf 3252619))) (node (node (node (lf 13624369291) (lf 13087522846) (lf 13624369291) (lf 13624369291)) (lf 1859747) (lf 1876173) (lf 132507057873069)) (node (node (lf 7674566190327676371080) (lf 835638) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7315234829) (lf 5436465167) (lf 1139544861982818492)) (node (node (lf 7969714099905612644488) (lf 15369715802) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 63225610002451) (lf 14564368533) (lf 3440961)) (node (lf 17044242358287) (lf 35738222026805) (lf 123709890863261) (lf 83572547584016))))) (node (node (node (node (node (lf 1138823) (lf 9664118800) (lf 1138823) (lf 1138823)) (lf 88521357615247) (lf 68723570860085) (lf 8265136760400524181660)) (node (node (lf 86321394720907) (lf 15369224222) (lf 86321394720907) (lf 86321394720907)) (lf 1482915) (lf 13893181639) (lf 139104396091565)) (node (node (lf 1204243) (lf 16912449590) (lf 1204243) (lf 1204243)) (lf 11879686285) (lf 114912858267791) (lf 3293443)) (node (node (lf 1269787) (lf 14630715482) (lf 1269787) (lf 1269787)) (lf 98968060313746) (lf 1777875) (lf 3178821))) (node (node (node (lf 2617434119) (lf 86871619387416) (lf 2617434119) (lf 2617434119)) (lf 53328528793617) (lf 139100906021037) (lf 123709823844512)) (node (node (lf 25840603750411) (lf 13825064995) (lf 25840603750411) (lf 25840603750411)) (lf 95668787273890) (lf 14564335817) (lf 7584194665)) (node (node (lf 12013756563) (lf 13087801408) (lf 12013756563) (lf 12013756563)) (lf 96218744414351) (lf 123709085573325) (lf 3244315)) (node (node (lf 120407194837147) (lf 933989) (lf 120407194837147) (lf 120407194837147)) (lf 12685058197) (lf 14564270233) (lf 3539291))) (node (node (node (lf 84122371432583) (lf 10201530392) (lf 84122371432583) (lf 84122371432583)) (lf 88521357598865) (lf 1441187618913452064) (lf 7047274535)) (node (node (lf 113811198697611) (lf 16912449571) (lf 113811198697611) (lf 113811198697611)) (lf 15637881001) (lf 120410416439435) (lf 1666395641519685682)) (node (node (lf 17044108140563) (lf 15033172035) (lf 17044108140563) (lf 17044108140563)) (lf 62126769446929) (lf 8855446076609906966728) (lf 3162407)) (node (node (lf 8043618172539944263818) (lf 16107110512) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 35737953558553) (lf 120410617757850) (lf 3309933))) (node (node (node (lf 2885804043) (lf 131951865233436) (lf 2885804043) (lf 2885804043)) (lf 7084274890716363292816) (lf 1663171) (lf 7181262891)) (node (node (lf 97316511015049) (lf 11677925422) (lf 97316511015049) (lf 97316511015049)) (lf 8633859947400709554314) (lf 14832738507) (lf 2072701)) (node (node (lf 84628054252200188107210772) (lf 123159127523406) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 132503030800529) (lf 6241853525) (lf 3506487)) (node (lf 103914386137229) (lf 1414163272302936090) (lf 123709890977997) (lf 3506553)))) (node (node (node (node (lf 1204363) (lf 13087408144) (lf 1204363) (lf 1204363)) (lf 87971601793166) (lf 35738221977629) (lf 9298167940976408625308)) (node (node (lf 112710479126669) (lf 10604134430) (lf 112710479126669) (lf 112710479126669)) (lf 1482925) (lf 927851487757353094) (lf 9298240007367613317292)) (node (node (lf 5570207763) (lf 113262180548666) (lf 5570207763) (lf 5570207763)) (lf 15906218125) (lf 114363102478478) (lf 3514795)) (node (node (lf 50031738724379) (lf 15033221216) (lf 50031738724379) (lf 50031738724379)) (lf 7852171315) (lf 1728663) (lf 3293509))) (node (node (node (lf 13355786375) (lf 102264782405656) (lf 13355786375) (lf 13355786375)) (lf 53328528777241) (lf 106115557073053) (lf 106993846205060452603936802)) (node (node (lf 81605370723237347941498886) (lf 15033172003) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 7046766631) (lf 14564270217) (lf 7584161841)) (node (node (lf 1220629) (lf 12885729344) (lf 1220629) (lf 1220629)) (lf 96768768655502) (lf 132505178595529) (lf 3359007)) (node (node (lf 120407060603019) (lf 16912449637) (lf 120407060603019) (lf 120407060603019)) (lf 31339772796951) (lf 1558296054712647754) (lf 3408225))) (node (node (node (lf 110511187435657) (lf 95667980976156) (lf 110511187435657) (lf 110511187435657)) (lf 123705863954577) (lf 106115557105825) (lf 66527500755017)) (node (node (lf 113811198828687) (lf 105564793733166) (lf 113811198828687) (lf 113811198828687)) (lf 58827831861259) (lf 8634004080183119200394) (lf 66528306159701)) (node (node (lf 30238650327047) (lf 1597542) (lf 30238650327047) (lf 30238650327047)) (lf 132503030849709) (lf 1728595) (lf 3309867)) (node (node (lf 85835946946058649289785356) (lf 16912449656) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 35737953542169) (lf 68725987057755) (lf 3359091))) (node (node (node (lf 9597722763) (lf 10603487262) (lf 9597722763) (lf 9597722763)) (lf 319523) (lf 1646787) (lf 1062978719843958954)) (node (node (lf 114910844559503) (lf 548918) (lf 114910844559503) (lf 114910844559503)) (lf 3020251149) (lf 15906513101) (lf 1711436585662906428)) (node (node (lf 101715094462601) (lf 128656685744206) (lf 101715094462601) (lf 101715094462601)) (lf 8855234388183685070992) (lf 7852433429) (lf 3440955)) (node (lf 6936696433977169445004) (lf 102816351084699) (lf 121510733455517) (lf 3375485)))) (node (node (node (node (lf 1597587) (lf 15369109520) (lf 1597587) (lf 1597587)) (lf 18144022470681) (lf 95509714816837451367415836) (lf 1585320401323032608)) (node (node (lf 918828892453707914) (lf 11678277678) (lf 918828892453707914) (lf 918828892453707914)) (lf 1368103) (lf 7047159881) (lf 925743)) (node (node (lf 5570256915) (lf 15369453626) (lf 5570256915) (lf 5570256915)) (lf 26941189316623) (lf 53331750412365) (lf 3457297)) (node (node (lf 50029859659787) (lf 15033368672) (lf 50029859659787) (lf 50029859659787)) (lf 93091568025198314593337364) (lf 66526963769429) (lf 3342667))) (node (node (node (lf 11208417415) (lf 113259898847256) (lf 11208417415) (lf 11208417415)) (lf 35736342700049) (lf 139100905906333) (lf 893029)) (node (node (lf 87420906365063) (lf 15704342563) (lf 87420906365063) (lf 87420906365063)) (lf 11879653543) (lf 58829979607051) (lf 132506990739664)) (node (node (lf 86321931657363) (lf 131954281152576) (lf 86321931657363) (lf 86321931657363)) (lf 35737416622121) (lf 132505178595473) (lf 3490079)) (node (node (lf 102815008776331) (lf 933990) (lf 102815008776331) (lf 102815008776331)) (lf 1396146674501828630) (lf 121510733439179) (lf 3539297))) (node (node (node (lf 900812294652502150) (lf 10469531676) (lf 900812294652502150) (lf 900812294652502150)) (lf 123705863938201) (lf 106115490054304) (lf 132506789159081)) (node (node (lf 7600842271574514024582) (lf 119858445107246) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 129204361732267) (lf 5167996941) (lf 138554908639444)) (node (node (lf 10671562903) (lf 16107724912) (lf 10671562903) (lf 10671562903)) (lf 106114751783057) (lf 14295916691) (lf 3244337)) (node (lf 121506840682651) (lf 106115288703129) (lf 68725718605853) (lf 3539315))) (node (node (node (lf 11476787339) (lf 102265185058846) (lf 11476787339) (lf 11476787339)) (lf 1368227) (lf 1745097) (lf 110016382146554406048989228)) (node (node (lf 114910844559497) (lf 15033172022) (lf 114910844559497) (lf 114910844559497)) (lf 7315267629) (lf 15906480269) (lf 139104597409980)) (node (node (lf 119309428007061) (lf 138552290541646) (lf 119309428007061) (lf 119309428007061)) (lf 63225610018867) (lf 14295916693) (lf 3350935)) (node (lf 8117414155484147122316) (lf 846779546229620890) (lf 139103322218709) (lf 3506557)))) (node (node (node (node (lf 1543577607) (lf 9664610320) (lf 1543577607) (lf 1543577607)) (lf 18144022437905) (lf 139101174472891) (lf 123709890961569)) (node (node (lf 43431850270727) (lf 12885426211) (lf 43431850270727) (lf 43431850270727)) (lf 56628540203047) (lf 14027399367) (lf 843855)) (node (node (lf 14161191059) (lf 12483182650) (lf 14161191059) (lf 14161191059)) (lf 3154468879) (lf 53331750395921) (lf 3375385)) (node (node (lf 85232590957988797898440714) (lf 15704342629) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 16443154611) (lf 15101272277) (lf 3359067))) (node (node (node (lf 13745036271623) (lf 10201382936) (lf 13745036271623) (lf 13745036271623)) (lf 88521357631641) (lf 9298023808193998979228) (lf 1941733)) (node (node (lf 113810124972175) (lf 933923) (lf 113810124972175) (lf 113810124972175)) (lf 12416589993) (lf 113813212455051) (lf 1085497268139327664)) (node (node (lf 117108525703317) (lf 13825065027) (lf 117108525703317) (lf 117108525703317)) (lf 35737416605713) (lf 132506252353737) (lf 3227941)) (node (node (lf 120409073868939) (lf 15704408170) (lf 120409073868939) (lf 120409073868939)) (lf 35737953558581) (lf 120960977617098) (lf 3211625))) (node (node (node (lf 1812045835) (lf 123155772080156) (lf 1812045835) (lf 1812045835)) (lf 106113677861009) (lf 614467) (lf 1925227)) (node (node (lf 82209907429036952849072136) (lf 11677777966) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 129205167055019) (lf 7315628109) (lf 1693419988130267224)) (node (node (lf 711652314142883974) (lf 1597560) (lf 711652314142883974) (lf 711652314142883974)) (lf 132504104607917) (lf 1744981) (lf 3391797)) (node (lf 103914386186381) (lf 1531963) (lf 53332555702301) (lf 3375481))) (node (node (node (lf 13624500363) (lf 113260301500446) (lf 13624500363) (lf 13624500363)) (lf 368681) (lf 1876181) (lf 139104127639757)) (node (node (lf 7674638247921714299016) (lf 15704342582) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879686315) (lf 5302214671) (lf 3162371)) (node (node (lf 7969822190145161576596) (lf 14630568026) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 92487031301390908245950482) (lf 16443482325) (lf 3473729)) (node (lf 1288047087694594070) (lf 35738222026797) (lf 139103322218653) (lf 85771570872336))))) (node (node (node (node (node (lf 1204359) (lf 102264245534736) (lf 1204359) (lf 1204359)) (lf 720663361889681550) (lf 33539064438813) (lf 9298167940976811344028)) (node (node (lf 112709673787531) (lf 10604036126) (lf 112709673787531) (lf 112709673787531)) (lf 1417385) (lf 113812943986823) (lf 9298240007368016167116)) (node (node (lf 1543675923) (lf 105565599039546) (lf 1543675923) (lf 1543675923)) (lf 15906250925) (lf 113813078204559) (lf 3326211)) (node (node (lf 17044376608779) (lf 138553095848026) (lf 17044376608779) (lf 17044376608779)) (lf 102266595197074) (lf 1777863) (lf 3195205))) (node (node (node (lf 9597689991) (lf 10939990040) (lf 9597689991) (lf 9597689991)) (lf 53330676293663) (lf 139100906021021) (lf 123709823778976)) (node (node (lf 25840603750407) (lf 13825761358) (lf 25840603750407) (lf 25840603750407)) (lf 92370185240710) (lf 15638077641) (lf 7584194641)) (node (node (lf 14161240211) (lf 113262583201856) (lf 14161240211) (lf 14161240211)) (lf 96768768688294) (lf 132505178595533) (lf 3391773)) (node (node (lf 102814874558611) (lf 1876082) (lf 102814874558611) (lf 102814874558611)) (lf 16443220149) (lf 123709622493337) (lf 3244381))) (node (node (node (lf 92919001325703) (lf 138548666662936) (lf 92919001325703) (lf 92919001325703)) (lf 106113677910169) (lf 1441187618913386528) (lf 6913024039)) (node (node (lf 96217938911367) (lf 16912769148) (lf 96217938911367) (lf 96217938911367)) (lf 15637749897) (lf 129206509461643) (lf 1666395090623021106)) (node (node (lf 30238247673875) (lf 15033983072) (lf 30238247673875) (lf 30238247673875)) (lf 91882494582086001678942224) (lf 8265082710607389065360) (lf 3211559)) (node (node (lf 8043618171440365453450) (lf 138554572243056) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 66524816023607) (lf 1810525) (lf 3342701))) (node (node (node (lf 5033287691) (lf 10469916700) (lf 5033287691) (lf 5033287691)) (lf 8264866511433774596240) (lf 1728707) (lf 130307900137643)) (node (node (lf 114908697059465) (lf 138550143057966) (lf 114908697059465) (lf 114908697059465)) (lf 8633913990596238000266) (lf 15906480331) (lf 68727329235005)) (node (node (lf 84628054252200188107210760) (lf 13825253454) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 132504104607889) (lf 7852466261) (lf 3522871)) (node (lf 121506572181645) (lf 1414162721943142426) (lf 139103322218715) (lf 3539321)))) (node (node (node (node (lf 1335435) (lf 113259361976336) (lf 1335435) (lf 1335435)) (lf 87971601760398) (lf 68723839311925) (lf 1843297)) (node (node (lf 112711552868493) (lf 10604183582) (lf 112711552868493) (lf 112711552868493)) (lf 1876141) (lf 5973352521) (lf 925803)) (node (node (lf 3422740499) (lf 119859250413626) (lf 3422740499) (lf 3422740499)) (lf 8707709976289488486540) (lf 114363102445710) (lf 3547567)) (node (node (lf 32437673615379) (lf 128657893703776) (lf 32437673615379) (lf 32437673615379)) (lf 3825639445) (lf 1630359) (lf 3342661))) (node (node (node (lf 10134610055) (lf 105563317338136) (lf 10134610055) (lf 10134610055)) (lf 35736342732817) (lf 139101174472877) (lf 125359560868002)) (node (node (lf 87420906365067) (lf 15033720928) (lf 87420906365067) (lf 87420906365067)) (lf 3825606697) (lf 15638012041) (lf 7583965233)) (node (node (lf 29139004497941) (lf 15369502784) (lf 29139004497941) (lf 29139004497941)) (lf 96218677297294) (lf 114912858284177) (lf 3408159)) (node (node (lf 120409073885339) (lf 16913309820) (lf 120409073885339) (lf 120409073885339)) (lf 31339772698647) (lf 1558296054712647706) (lf 3440993))) (node (node (node (lf 110512261177481) (lf 10469425180) (lf 110512261177481) (lf 110512261177481)) (lf 123708011454623) (lf 106115288670369) (lf 66527500754985)) (node (node (lf 6420178585566483398790) (lf 11677491246) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 90068884478223274941366282) (lf 8634058123378647646346) (lf 112434528969722038816768052)) (node (node (lf 87421443301523) (lf 15704342595) (lf 87421443301523) (lf 87421443301523)) (lf 106114751783081) (lf 63228026200147) (lf 3326251)) (node (lf 85837127663781805736280084) (lf 66524816023605) (lf 53332555816989) (lf 3391859))) (node (node (node (lf 10403029131) (lf 10940039198) (lf 10403029131) (lf 10403029131)) (lf 352291) (lf 1679555) (lf 129758144315562)) (node (node (lf 97316510998665) (lf 1597494) (lf 97316510998665) (lf 97316510998665)) (lf 7315234859) (lf 14027432077) (lf 1711436585126035516)) (node (node (lf 119307280507017) (lf 131955220676686) (lf 119307280507017) (lf 119307280507017)) (lf 8855301943827363070096) (lf 14564368595) (lf 3506491)) (node (lf 8117288054694580748428) (lf 103366643826858) (lf 139103053766861) (lf 3391869)))) (node (node (node (node (lf 873787397950750854) (lf 9664512016) (lf 873787397950750854) (lf 873787397950750854)) (lf 18144022470673) (lf 106115557187765) (lf 1585320401054597152)) (node (node (lf 1171471) (lf 1335350) (lf 1171471) (lf 1171471)) (lf 30239724216359) (lf 5973286921) (lf 876647)) (node (node (lf 10134659219) (lf 12483084346) (lf 10134659219) (lf 10134659219)) (lf 3288719399) (lf 53331750412361) (lf 3178773)) (node (node (lf 50031738740763) (lf 138553498501216) (lf 50031738740763) (lf 50031738740763)) (lf 12416622771) (lf 66526963769417) (lf 3359055))) (node (node (node (lf 13355901063) (lf 119856968712216) (lf 13355901063) (lf 13355901063)) (lf 53328528744465) (lf 7084401006900703232156) (lf 958565)) (node (node (lf 96216999387271) (lf 15704809578) (lf 96216999387271) (lf 96216999387271)) (lf 12416524455) (lf 99740291179273090748661770) (lf 132506990739632)) (node (node (lf 99516071190675) (lf 12885835840) (lf 99516071190675) (lf 99516071190675)) (lf 35737416622097) (lf 132506252353741) (lf 3522847)) (node (node (lf 120407194820747) (lf 983142) (lf 120407194820747) (lf 120407194820747)) (lf 1396146674501730326) (lf 121510733439131) (lf 3162467))) (node (node (node (lf 900812294652559497) (lf 13087506460) (lf 900812294652559497) (lf 900812294652559497)) (lf 106113677893777) (lf 106115489988768) (lf 131957033566376)) (node (node (lf 1187857) (lf 123156980039726) (lf 1187857) (lf 1187857)) (lf 102815948431499) (lf 6241787981) (lf 138554908639412)) (node (node (lf 10268893319) (lf 933955) (lf 10268893319) (lf 10268893319)) (lf 132504104607919) (lf 120410819158163) (lf 3162419)) (node (lf 86322065875085) (lf 106115288604825) (lf 68725987057749) (lf 3309941))) (node (node (node (lf 13624270987) (lf 105563719991326) (lf 13624270987) (lf 13624270987)) (lf 1400995) (lf 1876169) (lf 139104396091627)) (node (node (lf 114910844690577) (lf 827446) (lf 114910844690577) (lf 114910844690577)) (lf 4094009357) (lf 1695823) (lf 139104597278908)) (node (node (lf 119309428007049) (lf 123159932829786) (lf 119309428007049) (lf 119309428007049)) (lf 63225878454323) (lf 14832836821) (lf 3375425)) (node (lf 8117414157133615890572) (lf 102816283967642) (lf 123709890928797) (lf 3539325)))) (node (node (node (node (lf 2617319431) (lf 9664659472) (lf 2617319431) (lf 2617319431)) (lf 35736342749209) (lf 103916399665309) (lf 123709890896033)) (node (node (lf 25840603766799) (lf 12886237248) (lf 25840603766799) (lf 25840603766799)) (lf 56628540137479) (lf 14564270279) (lf 843823)) (node (node (lf 10403111059) (lf 12483231802) (lf 10403111059) (lf 10403111059)) (lf 3154436111) (lf 53331750363153) (lf 3424537)) (node (node (lf 87421711769747) (lf 15705350250) (lf 87421711769747) (lf 87421711769747)) (lf 12685090997) (lf 14564368537) (lf 3391835))) (node (node (node (lf 22541666230281) (lf 128653061865496) (lf 22541666230281) (lf 22541666230281)) (lf 88521357631633) (lf 1581121) (lf 2007269)) (node (node (lf 113811198713999) (lf 1335410) (lf 113811198713999) (lf 113811198713999)) (lf 11879653513) (lf 129207314784459) (lf 64329148424243)) (node (node (lf 954862087250813074) (lf 13826023502) (lf 954862087250813074) (lf 954862087250813074)) (lf 62126769446957) (lf 123709085524113) (lf 3260709)) (node (node (lf 6862900449933387776138) (lf 15704457322) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 31339772813337) (lf 990912328639266970) (lf 3309929))) (node (node (node (lf 2885787659) (lf 15369207836) (lf 2885787659) (lf 2885787659)) (lf 123705863905425) (lf 680003) (lf 7315742795)) (node (node (lf 79724190736521) (lf 128654538260526) (lf 79724190736521) (lf 79724190736521)) (lf 129204361715851) (lf 6241755149) (lf 1693419988130267192)) (node (node (lf 1253401) (lf 16912449603) (lf 1253401) (lf 1253401)) (lf 132503030833297) (lf 5973385299) (lf 3359031)) (node (lf 121508719730843) (lf 33539064487979) (lf 68725987057693) (lf 3408249))) (node (node (node (lf 15944059559947) (lf 119857371365406) (lf 15944059559947) (lf 15944059559947)) (lf 10773348927599370633250) (lf 1026937276964864194) (lf 139104127639725)) (node (node (lf 7674638256168252850316) (lf 16107044918) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12684992683) (lf 12322785372643846045710) (lf 3187075)) (node (node (lf 7969822186296669536392) (lf 128657491050586) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 92487031319405306755432466) (lf 14832803989) (lf 3506497)) (node (lf 1288047087694594062) (lf 35738222026781) (lf 139103053717661) (lf 86871082516496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcee19d83451199 0xcec40183391011 0x1a44349896a8677 0x2746252847e939f) (w 0x274e288849d0a19 0x27564d9869511b9 0x2754348869f11c1 0x275e3fc872c93ab)) (q (w 0x276e0fe89d98eee 0x1dda4eec5991079 0x276422349df8ff2 0x26442cc884093c3) (w 0x14a428649e3938a 0x1e024f3c0bf13cb 0x27744c647818e1e 0x1c343bf49dd936e))) (q (q (w 0x1f824f4c7350892 0x27b63bd89eb8fc6 0x24424f7c4490dbe 0x169423f49f1832e) (w 0x1d463fc875093e7 0x27d63f087e30f5d 0x27e637089f78c2e 0x27ee4be8197122d)) (q (w 0x1f724fec9d70f55 0x1fe43b449ff8ff2 0x205a500c7ab0ed3 0x1d02501c9b30a42) (w 0x281613f878d0f52 0x27fc3af4a0788d6 0x282626185bc93ff 0x282e23284690cd1)))) (q (q (q (w 0x143c506c4e313a1 0x14a4297847e941f 0x1cde38787368a5f 0x2192508c2dd065d) (w 0x2192509c9810b9e 0x47c1064a1587fe 0xb7443a4a17841e 0x54c1074a1990e2)) (q (w 0x148411b86169437 0x1a3c34b89b2943b 0x28860cb81fe943f 0x204a507ca0f0a21) (w 0x83a511c2270446 0x1fa43ab4a25849a 0x289e1e383b28eaf 0x110a514c4a10cb5))) (q (q (w 0x149c23f4a2b8802 0x28be24e848d145b 0x28c611081490401 0x28ce17f83010de9) (w 0x83a51ac7690eed 0x19dc35a4a37849e 0x28ee29886b49473 0x1894313856f1419)) (q (w 0x1e2251ec5c30b82 0x178423587a70fb6 0x290633b8668947f 0x18a2521c3d50525) (w 0x1fc43d64a458b52 0x14c43144a478fde 0x1c043cd859a9493 0x1c060aa820a8b37))))) (q (q (q (q (w 0x21c23cdc155041d 0x3341064a4b8e02 0x168c0aa817a949b 0x232406688f0949f) (w 0x294e38887ec94a3 0x29560aa85a502f5 0x1dfc3d8c7b30f61 0x116252cc61514af)) (q (w 0x14f43144a5b86c6 0x1d8e385876294bb 0x1852396ca530e59 0x1fc43bc4a5393fa) (w 0x29862238a5f8fde 0x298e0d481ad002d 0x1eac532c7f90f39 0x29a6386876e94cf))) (q (q (w 0x1cbc3b5c7f10ed5 0x29a653487a294d7 0x242c44d8a63121d 0x250c455801694c7) (w 0x298c0d781a70356 0x298e53287ec9157 0x5a536ca59088d 0x5a537c8c712c2)) (q (w 0x5a44fc925113e 0x5a538c8af128e 0x1cfa44dc90b1136 0x4c413f87190f92) (w 0x1164181843a94e7 0x14ac23f4a7588aa 0x18a42fc85f514ef 0x179453b4a798c4a)))) (q (q (q (w 0x29ee2d1862494ef 0x11fc2fc85250c4d 0x29f653c85a90b4e 0x29fe2fc85f508fd) (w 0x1be4540c30708ad 0xf5c5214a83885e 0x17bc25c85c29487 0x27ce2cf89f2950b)) (q (w 0x2a1e46a80cd12c5 0x1c02527c249149d 0x340e14a89848e 0x149423f41c3838a) (w 0x4400a81be838b 0x119423385bc9517 0x1d7e3fc875e951b 0x1dda547c9ed0dc1))) (q (q (w 0x2a4e1db8a918ebe 0x1cd41db870d0ec9 0x18f431f86f2952b 0x2a663b18730952f) (w 0x225e4778897002d 0x10bc54dc34908ad 0x2a7e2f7847e953b 0x1cd23f7c7f10fdd)) (q (w 0xf1c4ca470d8e1a 0x83239ac8f51256 0x2a8e0da8aa18186 0x10744d788c71485) (w 0xd241494aa58832 0x2aa6066832a954f 0xfba555c78508d5 0x1bd2556c27704f2)))))) (q (q (q (q (q (w 0x290c557c63d0c7e 0x231c1494a43955a 0xf5c52188c7935e 0x10bc22b49af87aa) (w 0x222c349887c955b 0x1a5434f86529563 0x9fc38487429567 0x11ac1c78a048e13)) (q (w 0x2816060820c8e87 0x6c455ac14f0415 0x2a9e1a78aa6956f 0x111a55cc41d07e1) (w 0xb741934abb94ae 0x2afe0608210957b 0xb743374ac1836a 0x2b1606682109587))) (q (q (w 0x1d82563c35708a5 0x6cc1054ac98ed6 0x1e5e3fc87969597 0x143a566c7f10f3d) (w 0x14c44e34acf890a 0xd5c4e34ad192ea 0x2a9c5564ad391ce 0x262c4cb88d70526)) (q (w 0x139431348af915e 0x2a9e06685250a1a 0x10bc556c35d08ad 0x11ac2cd878695ab) (w 0x15fc0f481408b37 0x1dc06741e9874a 0x11fa56bc50f0a12 0x189c284846509ca)))) (q (q (q (w 0x2534348895495b3 0x2b662928ad895b7 0x5020f4c11703d1 0x16f256ec11903b2) (w 0x1a3c4444adf898a 0x1a7443e4ae19116 0x1a644444ae3910e 0xffc4354ae590fa)) (q (w 0xffc4304ae78802 0xffc48e4ae9922e 0x104c4734aeb90ce 0x104c4e04aed909a) (w 0x1a844934aef90c6 0x27a41004af1919a 0x2254468801695e7 0x15fc0ed814095eb))) (q (q (w 0x229c00b4af78232 0x62c4bb48a7927e 0xb6c1954af990ba 0x28be51786ba95f7) (w 0x1ae435b84a70cb5 0x1a5c34889ba95fb 0x221c0c4886095ff 0x12ac35d4b01922e)) (q (w 0x1a6c4704b03894a 0x1a3c46f4b059376 0x263a582cb050d2a 0x2c2646b8b078d36) (w 0x21744cb85d512ed 0x18f4276868c9617 0x11d423c854a961b 0xa1c14683da961f))))) (q (q (q (q (w 0x1f463f187d09623 0x1fe43e64b138eda 0x1adc276868a8ff3 0x2c5614582c50d76) (w 0x82a58bc48b0a1d 0x2c6e0aa8b19847a 0xf6258ec5530b21 0xea58fc287051a)) (q (w 0x119c2c8403b8916 0x297c2224b2188c6 0x141c4f985909647 0x15640a885c50972) (w 0x2c9e2a9847e964b 0x1862594c48b0a21 0xb14258461993ea 0x2cb61cf843a9657))) (q (q (w 0x1f84376870b0fe5 0x56c0ac80168e17 0x28a631d8a288fc3 0xfc2597c63d0d15) (w 0x1f7a598c397073e 0x2cce36f86e90fde 0x1bf259ac2470f35 0xc39c8b378fd2)) (q (w 0x1b343704b3984fe 0x2cf62cc86e09677 0x223a59fc5030d75 0x1fc43e74b418d96) (w 0x1c443e686c28f9f 0x1f362bd81408e23 0x22425a1c4ad00a5 0x1bf40014b419682)))) (q (q (q (w 0x90410646ff8dfe 0xdc2874b45834a 0x2d2636586c4968f 0xb9a5a5c1b314e1) (w 0x2d36197832d05fa 0xcba5a7c5710c19 0x2d345a8c27504ee 0xf141e38844969b)) (q (w 0x2d5651a83e496a7 0x15a152c2750549 0xee152803b0952 0xa241b1843b08a5) (w 0xf1c4664057850e 0xf1447442a59192 0x2d66296847e96af 0x154c27885090d1a))) (q (q (w 0x2d6e2e285c30b16 0x2cf2387c70f0ee1 0x166430c87718796 0x9ec31c862e8c33) (w 0x2d763b487ec967b 0x1ba25afc0c9041d 0x1ec3384b618bbe 0x130c2884b6380f2)) (q (w 0x2d9e0ad8a7096cb 0x19c4334830116b5 0x151a5adcb3d0986 0x2da635b86b9094e) (w 0x2dae03a80770ce1 0x19aa5b6c3c70891 0xb2c1974b6f8cee 0xe41964b71852a))))))) (q (q (q (q (q (q (w 0x1be42be860496e7 0x2dde16e832a96eb 0xeca5bacb750de9 0x19dc3794b799592) (w 0x2df61e3887696f7 0x8325bfc3790d8d 0x18ba5c0c07900ea 0x2a7a317c27b08d2)) (q (w 0x2e0e2de8a9f8bd6 0x2e160dd85590b89 0x16425c3c5790db1 0x2e2600a89f302a2) (w 0x2a7a5c5c1bb0b81 0x14442de8463090a 0x1be41d386f2971b 0xc04183832a971f))) (q (q (w 0xbfc181832a9723 0x2e5615a832a9727 0xcbc15a8035054d 0x1e419742b58656) (w 0xde41f14b97969a 0x5c5a88af49733 0x2e761b080f89737 0x1ad25cfc52d0a1d)) (q (w 0xcc435d4ba18ce6 0x2e962be86f89747 0x2e9e23284670b89 0x82a5d4c7e90f25) (w 0x1b2c4ba4bab849e 0x29de2f18a76975b 0x2bd25d7c5310c41 0x229a5d8c0c9019a)))) (q (q (q (w 0x6cc5d888d3018e 0x83c1058073150e 0x286e0648a1a950f 0x1bda5d9c4ad0205) (w 0x12841644bb5883a 0xcdc40d42c98946 0x24e219dc33b11c2 0xd410848e18796)) (q (w 0x1cc2864bb78192 0x2eee2f2847e9773 0x11fa5dec40b10a5 0x3342864bbf8aee) (w 0x2f0e2f285bc9783 0x8425e2c4850a11 0xb0432d4bc78366 0x11fa5e4c6b50d72))) (q (q (w 0x168423f4bcb8af2 0xc0c21b4bcd8b3a 0x2f461218626979f 0xcba5ddc5e31775) (w 0x14ac0e24bd385be 0x2c341858a80838b 0x2f5606685109503 0x5a5ebc5310a11)) (q (w 0x115a413c833104e 0x3ea5ecc459073e 0x2bc07f836100aa 0xc59b878497b7) (w 0xa0400b4b3788d6 0x115415e83da8503 0x14f423f4bdd88ae 0x2f86057820c97bf))))) (q (q (q (q (w 0x2f8e31484eb0c49 0x2f96106811f146d 0x2f9e31384a50c49 0x8325f4c5790de5) (w 0x11fa5f5c0af049a 0x184a027c28b009e 0x11e43044abb9576 0x148430b46078c0e)) (q (w 0x2fb6061820e8c13 0x17025f7c4c30a11 0x179c37b4bf18bd2 0x171427285c097e7) (w 0x2fde3f8872e97eb 0x2fe613185390c4d 0x17042de807b0999 0xed454c820097f7))) (q (q (w 0x2ffe209844497fb 0x1522547ca8f0889 0x11d4310862504b2 0x13c43454c0188f2) (w 0x300e0dc83f08d17 0x7f2602c3630d6d 0x94c22a4c07832e 0x1e7e5fb879e9813)) (q (w 0x12dc04d868f0a45 0x1bf43c987990006 0x1e143c387e90fd6 0x13ec268806708d6) (w 0x16a42d3847e8a47 0xcc432486ba8dfb 0x11243c3c6e30f0b 0x14dc5ef479387a6)))) (q (q (q (w 0x1ad4183868a8f33 0xe9c1f74bdf8d76 0x27f430b4bf7873a 0x30360c481fc9817) (w 0x192c2cc89f70dc5 0x1fec10b882293ef 0x3fc0138054981f 0x17342d84c118206)) (q (w 0x2e565ca832e9827 0x184a5dcc07b1771 0x1f4a60ac5af14ce 0x305e3d186c10f66) (w 0x1e5260cc2c300a5 0xc25b87070eea 0x307633e86689837 0x2f42874c1f8976))) (q (q (w 0x308e122820e9843 0x81a612c1a50419 0x2132613c0af048a 0x88411688710342) (w 0x30ae21884549853 0x2132616c2211051 0x17342e788e7084e 0x30c620d8c08985f)) (q (w 0xeda3c7c78f08d5 0x842619c6df0c8a 0x297c3774c358186 0x30e61308a7c986f) (w 0x2ffe3da878117fd 0x14223b3c7830ecd 0xf8a61dc50d0066 0xb1422c4c3d8816)))))) (q (q (q (q (q (w 0x30ea61fc3630d76 0x98422a4c418a62 0x18544fe81fe9887 0x299e533861493fb) (w 0x311627884ed0c41 0x20a23c4c78908d5 0x232415283cb04c2 0x30b66168870988f)) (q (w 0x225400b87e102a2 0x6142d84c4991a2 0x2f0e25f8bc29897 0x11aa626c1970b61) (w 0x93c5f1478d8f1a 0x67c05a8016989f 0x200c0d087e1041e 0x8ec5258871109a))) (q (q (w 0x225410982270466 0x1ecc3d147e191a2 0x1e764ef879c8f47 0x132a44acbff0c25) (w 0x277e335866900fa 0x114a5ffc6f311cd 0x15dc3144c5187f2 0x106c1f84c538c4e)) (q (w 0x315e32486b698ab 0x8ec22486e30662 0x1bb262cc8cd054a 0x311c2224c5b96ba) (w 0x317e05081fe98bb 0x2cf2630c4691679 0x18fc36a4b3d88c6 0x1b6631f86d88dab)))) (q (q (q (w 0x156a1c2c2790709 0x9dc171455b88ce 0xb9e13b82e685c7 0x132a172c27705c9) (w 0x9d415344cb88ca 0xe1e13c8386854f 0x1b5a246c4630919 0x9e41c146d78c7e)) (q (w 0x133e23284ce8707 0x1332344c63d0d11 0x119450644cd88ca 0x195e31d8656941b) (w 0x1a3232cc63b0cb1 0x18f4343468d8c7a 0x196e31d865a8d0f 0x2ec219dc43f0675))) (q (q (w 0x18fc5c34bb18186 0xb3e13782ce970f 0x12da329c6330ca5 0x9bc16844b788ba) (w 0x1b4631b86d085a3 0xdfa367c6370d9d 0x9c41be437f84e2 0x19d631a867486fb)) (q (w 0x18b2136c26d0541 0x18cc55942a184e6 0x2ace0608bd28c5b 0xad24d7caa5135d) (w 0x2e9c5ad42b596a2 0x2d462fb8c00954b 0x2c925adc45d1835 0x11cc56c4b25974e))))) (q (q (q (q (w 0x28be2318a2e95b3 0xa382c7050005 0x1c0c00147078e0e 0x1c0e39c827e8007) (w 0x9fa39cc73b04fd 0x1cfc13f473b8e7a 0x9fe3a0827e8e7b 0x11aa1cac75d0729)) (q (w 0x1e4424d446b8f16 0x1c9e3f887268937 0x1c7a1cac7f10729 0x1f8c24d471f8fc6) (w 0x1c563e587148937 0x1ca2390c7b30e41 0x1e0c39147298f66 0x1cae3c1872a8e47))) (q (q (w 0x1d1239fc7e90f6d 0x1fac3dc47418fd2 0x1ce63f587388e8b 0x1cea001c7db0005) (w 0x1f6c3c4473b8fb6 0x1cf63e4873c8ebb 0x1c6a235c7c908d5 0x1ea4382471b8f52)) (q (w 0x1e0e3d4878c8e0b 0x1d6a3a7c7750e9d 0x1dd4383475b8eea 0x9d613a80168e0f) (w 0x5a142c285002d 0x9dc00b427b84f6 0x9e613c801684ef 0x5a141c283002d)))) (q (q (q (w 0x21bc00b47759142 0x1e2e45980168f13 0x5a3c6c8bf002d 0x212c00b47919176) (w 0x1ece46180168f53 0x5a3dbc8b7002d 0x2414940179002 0x3e00782928013)) (q (w 0xa4a009c0130525 0x118415042939146 0xaec51442a18c62 0x9ee234827a8c63) (w 0xa4a3bac45b0ee9 0x21ec3c442939292 0x1e2e4a6878a8f13 0x1e423c6c9590f19))) (q (q (w 0x215c3d4479192aa 0x1ece4ae87b28f53 0x5a3dbc9510f6d 0x10745214017901a) (w 0x1f2623d8ad88f73 0xc1c143865b0d75 0x1f6e5e487cb965e 0x1baa3f1c18d1879)) (q (w 0x2413c47e996ba 0xffc22247eb801e 0x200627886b88fe3 0x212e326864f140d) (w 0xfdc1f882ff05c9 0x1d66382875890df 0x133a450c6831791 0x228e287850900ee)))))))) (q (q (q (q (q (q (q (w 0x1ad435d8307165d 0x22de20887089167 0x1bbc45dca630b61 0x102c2ea818d117f) (w 0x83403681ee9187 0x10b422b4a438342 0x45c1d2813e94c7 0x2b6610581ef03e6)) (q (w 0x17ec29c82590c4d 0x11244f686e297a7 0x1ad419886491803 0x2457a4c1b8d72) (w 0xd7461ec00f0026 0x115422b83d707aa 0x1c0e34c6391b6 0x31461dd8c5098cb))) (q (q (w 0x2754298869d11a5 0x19cc3744c6791ba 0x311c0a48c3298d3 0x98443888291192) (w 0x2bb462e4c47849e 0x1d9c4f58c47119a 0x1ba43fb87f30f02 0x18a41098bc90ce6)) (q (w 0x1b2c2fb85770b8e 0x11fc2fa88e711c6 0x275446e88d111b6 0x16ba576c8e518ce) (w 0x311e37687e30d7e 0x17542098a610dd9 0x109c37b4a618d96 0x319e1178a6098bb)))) (q (q (q (w 0x19c4635c3010d19 0xc413a4c6d8cd2 0x1c2e38586e098df 0x31c636585d50826) (w 0x1f12639c69d11b9 0xbe463ac6750f06 0x2ebc63988d298ef 0x11fc4ea859d15da)) (q (w 0x83a576c8d111b6 0x30ec57a4c79816a 0x1e6a63dc5bb1772 0x55c57a4c7d8492) (w 0x134c5ad4c7f9712 0x320e2ce86249903 0x32161ae841908ad 0x31b2643c1850b85))) (q (q (w 0x6346234c6d8986 0x17542d74c478baa 0x1b2c5ff4c898316 0xe9c37c4bff8d92) (w 0x32361d386d89917 0x1e82647c4f11791 0x305c2d64c918fa2 0x324e32486b4982f)) (q (w 0x1bce3798c8d0df1 0x30f2646c4e50cd1 0x30bc37c4c3d91b6 0x180423f4c2f8b8e) (w 0xf5c61e4c958bfe 0x2fa264bc42b08b2 0x32663798be98aee 0x326e11c87e11051))))) (q (q (q (q (w 0x23324efcc6113bd 0x19d23f0c7e118c6 0x327637486ed05f2 0x2e823e1c7c30ce9) (w 0x2e8636e86e90c92 0x10c464fc36708ad 0x2334401884d1943 0x84c11c8237045a)) (q (w 0x128424e86b49947 0x1ae425386b6994b 0x329e1b386ba894f 0x318a654c1550411) (w 0x23344018367192e 0x20a410982330462 0x10a461e4c979946 0x19e425f86689947))) (q (q (w 0x32b6214800e9957 0x95c657c36708b1 0x56c0ab8c2c9963 0x328c6314c2d9892) (w 0x94c22c836306ba 0x184a624c3bb054a 0x184a631c6ed148e 0x327252bc44514ae)) (q (w 0x1f8264ec7830f8a 0xb8a651c6150426 0x170437c83eb05fe 0x329463f85909967) (w 0x236c4688cb3153e 0x154c2da86f298ff 0x19ac25f84c918fe 0x16d633b8c610cd2)))) (q (q (q (w 0x23341528c97151d 0x1094213841d109a 0x31fe37c8bff07f2 0xe1264bc41d07e5) (w 0x32d61f98cb38732 0x12ac51c4cb787ee 0x31843344cb9894a 0x32f60d583f29977)) (q (w 0x32fe0ab815115e9 0x1a32660c7990c4d 0x330e338866905b2 0x11540c081e90305) (w 0x33166418cc083d3 0x2e863f789eb1741 0x1bca663ccb914b9 0x19dc4ef4cc98d06))) (q (q (w 0x17c42f6847e93bf 0x19c42788c6a9997 0x1d2c1674c6b8cd2 0x8dc4014ccd8e76) (w 0x8346168829015e 0x84c438820b1496 0x185452386ee9497 0x33462ef840b199f)) (q (w 0xb8a669c6790cd1 0x19a4338868100f2 0x15dc27589d08d03 0x335633c86b493a3) (w 0x111a66bc4010889 0x12fc60e4cd98802 0x336e21086f6983b 0xe123a3c74704d9)))))) (q (q (q (q (q (w 0x33761f783f3024a 0x337e33f84350df1 0xda2670c6491471 0x11e45764ce385fa) (w 0x1e6451c4ce588ea 0x33a62008aba99cf 0x171c2e78cdf1099 0x33b61fe870299d7)) (q (w 0x1bb266ac79919a9 0x5240fe4b239646 0x33c6275847e99df 0x3e2643c5c7190d) (w 0x109c3024cf38116 0x33de34286f499eb 0x12ec6308cd313a9 0x311e2058c4699f3))) (q (q (w 0x33ee05e823f0419 0x30a405e8c2d041d 0x8dc4388a4b1006 0x832525c2130442) (w 0x15bc5044c29817a 0x33f618082e2985b 0x1d4e1a387390ea5 0x33fe05c80b315e9)) (q (w 0x34065558ba9096d 0x2822681c67f0de9 0x170a682c57d0ae6 0x8c44014d079996) (w 0x19f43794d09909a 0x2e843d74d0b88fe 0x34363098ba18f5a 0x131c33880750a19)))) (q (q (q (w 0x30b62bb8c2c9a1f 0x1ab637186ad0891 0x1ebc4f582a50dc1 0x12ec6694d118c26) (w 0xb8c5c28af499a7 0x19c41808d0f1876 0x31ea689c4c30cd2 0x28242e18c7b824e)) (q (w 0x4e40954d158986 0x346636586ec9a2f 0x30f24fac9f50c25 0x181268dc42f0856) (w 0x31245e48d1d88ea 0x239c414867716f6 0x1b8c36486cb0796 0x232447288db0dba))) (q (q (w 0x239c3658ba09a3f 0x27ac68f86491472 0x34225d0c8e50f5e 0x1b843248c49194e) (w 0x1bb43f989eb1a3e 0xfe468d88e70d96 0x20a446687e1187e 0x184c1098a4b1936)) (q (w 0x239446b8d131742 0x292e46d862f19a6 0xfe42698c4b07e1 0x2e8637686e9193a) (w 0x107463f857d0de9 0x232c5d088e70cee 0x1934361837106f2 0x236468886dd0c82))))) (q (q (q (q (w 0x1a8c32e88c9119e 0x1074171464d8aba 0x316437a8a33098e 0x239c33b866b0cd2) (w 0x239a5d0c6c90d96 0x130c2da866918d2 0x2134118864d11aa 0x1b844148c4913e6)) (q (w 0x1fbc4f58ba10ee2 0x1ebc3c08a650ff2 0x11fc3da87ab0f5a 0x14d429686111006) (w 0x23244688a4b0a26 0x23944ea8cd311ba 0x236c31788d711c6 0x1c22308cc7311a6))) (q (q (w 0x328a19fc33f0686 0x1ba464e83f909b2 0x23643d587ed0dda 0x2f221a1c6a3119e) (w 0x1644326c4850a02 0x235465f85ad0a9a 0x134c33484c3098e 0x236c3748c9d0ce6)) (q (w 0x1a8c32e88cf11b2 0x148a525c8e50d96 0x322460981ff0aa2 0x4645d845238316) (w 0x91c107820b02fa 0x86c29186149743 0x21c40aa8ba09897 0xa94624884d1896)))) (q (q (q (w 0x224c46788d90776 0x21325d0cc7311a6 0x6c40d388710a46 0x343c57a81390256) (w 0x233c46c86150a26 0x148e63988d31126 0x8c461f85351005 0x105c20c884d187a)) (q (w 0x326c3f088cd0836 0x122c23f85230426 0xde42c888cb090a 0x1b04361854d06e2) (w 0x1b7c61986410286 0x237446488d11742 0x234c46d862f19a6 0x29943af89d718e6))) (q (q (w 0x197436583430ff2 0xb8c1f58ca28a47 0x19c42898b630cf6 0x130c6898aa50cd2) (w 0x1ec44f5852311aa 0x299452587f50fe6 0x234c47386cb0686 0x236c31788e518e6)) (q (w 0x10745ba43438cba 0x1b7c46582a51892 0x305c362864106f2 0x27ac3e888dd1192) (w 0xa9646a85ad0f42 0x28cc2b88cf505c5 0xa943648bff0dea 0x32fc32685910a9a))))))) (q (q (q (q (q (q (w 0x19ac33484b3098e 0x164c1a186770b6a 0x166441485950b2e 0x239430889d519a6) (w 0x236c31788d711c6 0xfba152cc7311a6 0x1a5c46f4343883a 0xa9646e82a50a47)) (q (w 0x1b3a2dac25708a9 0x2efa308c7830fae 0x159c308462f89ca 0x131c28643938726) (w 0x1bbc1c986e88c23 0x193625d89e48727 0x14223d0c4e70d69 0x149c5ac47e18976))) (q (q (w 0x224e2968bc49007 0x19dc65c8be908fd 0x233603d820c9197 0x121445148d98a22) (w 0x1f2e27387ca91cb 0x2f223d0c7a11165 0x90422b47cb8f96 0x28ce072805293cb)) (q (w 0x6bc630868118d9 0x171c58284c30b86 0x173446a85df109a 0x234c46b82a511ce) (w 0x14b4593468198e6 0x234468a8a090a4e 0x173446a85c711b6 0x31cc46988d7054a)))) (q (q (q (w 0x237c34b88dc9497 0x239c3408a4b11bf 0x19ac26382e28d03 0x19dc6758c2f0cd2) (w 0x237463089d50a46 0xa9434088d711aa 0x3322152cc7311a6 0x19dc4ea48d588f2)) (q (w 0x31cc46984c30cd2 0xa966308681054a 0x148a340c4ed08fd 0x16f2152c8dd054a) (w 0x239e25c8a8518f6 0x2f32525c19f0411 0x7143148af597a6 0x236c63988d319ca))) (q (q (w 0x2c9e152825911a2 0x5ea5acc6cb151d 0x33e446f4b7582a2 0x31cc46982a5179a) (w 0x18845d0c8d111b6 0x234c1528ce5038a 0x2f1646888db18e6 0x18a25ffc42903d9)) (q (w 0x33940e28c17979a 0x234446d8c7311a6 0x30be1528bc50bf6 0x234c67281c5159d) (w 0x2bb446888db18e6 0x156c2c84c33854a 0x2b5c003802f187b 0x33940e28ad7890a))))) (q (q (q (q (w 0x236c63988d3054a 0x18741218c3311a2 0x17ec2f48aed185e 0x187659382a5178a) (w 0x31142398bc913a9 0x2e84310861d0c16 0x234446d8ce5038a 0x18761528c7311a6)) (q (w 0x148a593ca6907c9 0x275446e8c611956 0x234446d82a5179a 0x130c46f45238c3a) (w 0x33940e284850a12 0x234446d8c7311a6 0x188415285e515da 0x33940e2861d0a46))) (q (q (w 0x236c63988d3054a 0x1684310452391a2 0x237653f8d0a8c3b 0x234446d8ce50b42) (w 0x237e58282a50a46 0x236c5768a7f11a9 0x2bb6152852311a2 0x11cc24f8cb91145)) (q (w 0x71446f8aed1743 0x31cc46982a519ca 0x237e29188d111b6 0xbf41b4824f15ad) (w 0x3184287866b01d2 0x19dc32a84a10d72 0x188453f862919ce 0x148c67281c511be)))) (q (q (q (w 0x275415288d111b6 0x17e44728c7311a6 0x71446f862114fe 0x236c63988d319ca) (w 0x237e152852311a2 0x179c31088e71799 0x33940e2852311be 0x31cc46988d111b6)) (q (w 0x5245fe42a5854a 0x23462d08a7e8a47 0x234e23f84f10d69 0x24a46dc0bd041d) (w 0x6342d748df89d2 0x239e0ac889691cb 0x33a256bc6a111e1 0xb7c3374aed8b9a))) (q (q (w 0xe3c0868a72978b 0xabc17981630ad2 0x111c0e881cf0b5e 0x1e043958a65088a) (w 0x58e1ff87b50f56 0xbcc26d85690e85 0xbce0e881cf055e 0x22522b4c19f112d)) (q (w 0x177c55d47438bbe 0xf4c48148958826 0x30be16e83f694e7 0x3362619c07904ed) (w 0x1bba61fc5cd14b2 0x16ec2884c498816 0x16644814c4b8916 0x15a60d0856898b3)))))) (q (q (q (q (q (w 0xfda61bcc3719b1 0x5641084c6985c2 0x16641e98a5698e7 0x63c0c9870694af) (w 0xf3c207844498f7 0x11141c886ec98ff 0x2d5466c4391881e 0x6543824c9b8802)) (q (w 0x17dc23f41918322 0x328e3108c9d8bf6 0xf361fd83cd0889 0xcce199833504fd) (w 0xfda4f3c4bb13cd 0x33261f98cbf8732 0x225a672c6b30a1d 0x339e47c8013001e))) (q (q (w 0x23ea360c6cb0d81 0x1a5c47d4ce98d3a 0x14242618ceb91fa 0x129424f85cd11e6) (w 0x33aa67acce911e2 0x33e625284ab1472 0x342647f869111f5 0x33d667a890519f2)) (q (w 0xfca67ccc4d11d1 0x23a4673884f083e 0xc8c1a981850316 0x1ad40ff8a21060e) (w 0x184c3da87370d76 0x21cc40288f3044a 0x294406580bf0986 0x23bc5078509012e)))) (q (q (q (w 0x12ac23a859311f2 0x33a447884a5093e 0x23f434888ff19ea 0x23ec34f88c90d2e) (w 0x33d42d088f499eb 0x342e1ab832699eb 0x343636585cd1a19 0x23aa687c00919cd)) (q (w 0x8dc11c8805194e 0x1b7432489f31056 0x343437487f313d6 0x164c47c88ef0b9a) (w 0x2f3447a4d0d8d96 0x19e433b89051a1a 0x33ac47c88ef0ce6 0x23e44818bc91202))) (q (q (w 0x33a44784d0d99ea 0x34344798bef1a23 0x2e546874d0d99d6 0x1bdc66f86670866) (w 0x173c482884f17d2 0x15e42bb88f90b9a 0x342266fcc2d11e6 0x2dc1964d0d9a1a)) (q (w 0x34561ac832a9a27 0x61468dc2dd07e5 0x241461f8c1311d2 0x299422383f90df6) (w 0x185c3da87ab0f02 0xd5c35988eb0476 0x196a68fc5130662 0xcac33386b70576))))) (q (q (q (q (w 0x2f542598d1f065a 0x23d44e88593019a 0x15e429a88050a62 0x149c23f8c2d11e6) (w 0x23bc47c8cf51a1a 0x23ea690cce911e2 0x34964648d238d3e 0x712690cd091a42)) (q (w 0x23e46868d278b3a 0x34a667488f111de 0xb74695cc610ce1 0x25c2818a2111d2) (w 0x34b647d869f1192 0x347c66f8b7719f1 0x299469685110966 0x185c3da87ab0e6e))) (q (q (w 0x232429a8805044a 0x23ec348869f11fe 0x34344e885130b26 0x33a447888ef11f2) (w 0x34a447a8d2110e6 0x1acc1954cdf8af2 0x288404b8a0e99f3 0x1ed4561873711d2)) (q (w 0x1a5411286091192 0x13b429488ff100a 0x23bc23f8a0d0a4e 0x343467a859311f2) (w 0x34844398ce911e2 0x337e69488f519be 0x32c68fc6951191 0x49c293889711fe)))) (q (q (q (w 0x170c507847f00e6 0x33d461684c31412 0x23bc47c8d0d13a2 0x23ca507cce911e2) (w 0xcaa507ca0f19be 0x283c6754cdf869a 0x239e0ad88e6941f 0x33d65ca82a7065d)) (q (w 0x283a686c3990ded 0xe41974a0f8b0e 0x34a633086ea9a43 0x34b62e181270b79) (w 0x832697c6791799 0x143a698c1a30486 0x138c2674d33819a 0x34de69985111a6b))) (q (q (w 0x34e60da81b1112d 0x19c433584e70995 0x115c0ee80f89a77 0x343e47c8d0e9a7b) (w 0x15a269fc5330c4d 0x21cc4158cfb1436 0x8cc1138239109e 0x15a467d4d418426)) (q (w 0x35161eb84589a87 0x10a46734d4786c2 0xd6c6734d49885a 0x352422a845707aa) (w 0x8844154ce79a8e 0x84c6a1887319ce 0x2cd2673cd4111d6 0x86c4158873017a))))))))) (q (q (q (q (q (q (q (q (w 0x23ac673884f045a 0xf5422a4ce79a82 0x298a6a4c4291a87 0x35240048d4b86b6) (w 0x286c439821b109e 0x23ac10988f91a8e 0x23fa6a6cce71a82 0x35461aa8d4f9a3e)) (q (w 0xa42878d3d0a6a 0x213c67d820f006e 0x20ac110822d10e6 0x23ac67380b91a9a) (w 0x2bd2673c2131a82 0x14cc31488f911de 0x2bd61098ce711ea 0x2ee408f8037112d))) (q (q (w 0x2f4106820f0a1e 0x339c47a85330426 0x2bd410a884e9a7b 0x1f2257acd3d10e6) (w 0x2bd441586fd0b0e 0x14cc109862918a6 0x23bc47c8ce711ea 0x109c0d381f08f93)) (q (w 0x339e214845495eb 0x34f621684291a1d 0x40c16384af1821 0x353615d82a69a83) (w 0x354e05c80b3112d 0xfba6aac24b08b1 0x24a6abc3f3024a 0x35660f781f10612)))) (q (q (q (w 0x356e1ea83d71a1d 0x21226aec18b03fd 0x2e42874d5f8462 0x2a7c2e04d618916) (w 0x35961ce83849ac7 0x359e090802f04f1 0x35a6143834d15f9 0x28b628488931459)) (q (w 0x111a5e3c159178d 0xe6421e4d6b96aa 0x2a4e54984489adb 0x33c26b7c12104f1) (w 0x33c62e285c30ae2 0x33d4153828705cd 0x35c667a8079169a 0x2b2a69acd350a1d))) (q (q (w 0xb6c65b4acb82b2 0x9dc13a832e9ae7 0x118c2328bd49aeb 0x35e61ab826a9aef) (w 0xcb46bdc2b7054d 0x1f467a4d7d819a 0xf145494d7f8a1a 0x236606188d89527)) (q (w 0x36061ff822f088d 0xf8a5a5c1b71695 0x13c43464b7996f2 0x19c467e86689b07) (w 0x36160ac820a99fb 0x33c26c3c159104d 0x3626288850d093a 0x19c26c5c1b70419))))) (q (q (q (q (w 0x13c43024d8d8986 0x1b126c7c6f70dea 0xde41d946c59626 0x3646185868c9627) (w 0x8426c9c5211385 0x2e7a6cac1b30246 0x12842874487890e 0x1c2a5cfc52d1166)) (q (w 0x712385c6cb0b32 0x36663148d978bee 0x1fe03f80811671 0x20633584e70ce1) (w 0x28e05180ab0ffd 0x28c43e809f101d 0x21dc11288088147 0x68c1054d9b9256))) (q (q (w 0x21f40c488589b3b 0x177c3094d9f921a 0x368e33d866a9b43 0x84c0818a231b35) (w 0x19ac6c883f29b4b 0x1c143a64d918102 0x20741aa89369b4f 0x3c004878c9b53)) (q (w 0xd240044dab934e 0x9dc1934dad869e 0x9d4149800f0012 0x36be149800f0012) (w 0x36c60a980c7041d 0xa9a6d9c1b31569 0x36d619583270062 0x1cc6374db785a6)))) (q (q (q (w 0x355c637c32b064e 0x36be0098dae9b73 0xb4c6dccdb907e5 0x16dc2b8855a9b77) (w 0x2400787888b6f 0x36f64428013110a 0x240078013113d 0x31c44f4dbf925e)) (q (w 0x1aec2768b2e9b83 0x3046e04dc38d6e 0x27d64fa86e09b83 0x37160d881b5113d) (w 0xfba6e3c1290b89 0xadc1934dc9873e 0x91463c4dcb857a 0x373e2128cdc9b9b))) (q (q (w 0x17145fa80cd0999 0x2e965d286d89ba3 0x2d326e9c04902f5 0x35a26eac32f05aa) (w 0x19fc3354dd78d0a 0x2e4c1f94dd985aa 0x318469d4ddb85a6 0x37226efc2dd1bbb)) (q (w 0x2e9436b4dc9872e 0x146c290896e974b 0x17342e7886a9bc3 0x6d40d88a709bc7) (w 0x19ec57e4de59222 0x8b44144de7851e 0x1664411484d909a 0x1e6435d4de990d2)))))) (q (q (q (q (q (w 0x8dc29089f69bd7 0x24442e7885093ef 0x37be33b86b69bdb 0xc9a6f8c0c70655) (w 0xad26bdcdf11af6 0x67c6c24df180f2 0x189c27781f69be7 0x6c46c24df58bf6)) (q (w 0x2ec06080169b0b 0x2fd42664df7818e 0x31c10844cd8b8a 0x37445e34bf582b6) (w 0x2e9c5fa82770ab2 0x374616e82db0372 0xfc230cc6cb0c31 0x261a6fccb31070a))) (q (q (w 0x378e6f1885b0bbe 0x260a5d6cbad12e1 0x1d41f94dfb8d96 0x182a6fec1b5041a) (w 0xfc26ffc62517c6 0x2526b3c20d1ace 0x380607c810109de 0x5e26b3cdfd1acd)) (q (w 0x54c02381810f9a 0x37f627886888f9b 0x372437b86f505ba 0xe6c1f74e038746) (w 0x381e15f81789c0b 0x19c2704c2dd1a75 0xd45084e0b85ba 0x372c6d74e0d841e)))) (q (q (q (w 0x182a707c419082e 0x2c2a708c47308ea 0x38445f34b0b9bc6 0x1bd46fe86f69c27) (w 0xb746e14dfd8746 0x380c22a4e15864e 0xa8c6894e03882e 0xb6c13b8dbd1a27)) (q (w 0x9d270bc87b05a6 0xcac19380b70162 0x1e2270bc87b1c2e 0x11fa70cc0b70162) (w 0xcb270dc5390a7e 0x36f270ec02f006a 0x181270fc353069a 0x32542758a7f153e))) (q (q (w 0xb546d14e218afa 0x38960d685c29c47 0x11e42a34e278992 0x2cc05c87889c53) (w 0xcb403a82e69c57 0xadc1438dcb1c5b 0xd946de4e2f857a 0x1340bd4e3186be)) (q (w 0x38d620e84529c67 0x322e33b8c8b16f5 0x388637a8e210df1 0x1bd271bc7990c41) (w 0x150423f4e398cee 0x196625586589c77 0x143271ec5cd10fd 0x2fc2864e3f8986))))) (q (q (q (q (w 0xc2c57e4e418a66 0x16644124e43851e 0x11d423c85489c8b 0x179426085be9c8f) (w 0x392e03a83269c93 0x36f2726c4a900a5 0x35fa727c42d0852 0x392c1964d7f818a)) (q (w 0x11cc37e8a5c9c97 0xd8c1ae8dbc9ca3 0x14c42a180a29ca7 0xb0415d832c8147) (w 0x395e0ac8d749cab 0x274a5cfc473173d 0x33ba72cc473099e 0x30457d4e5b842a))) (q (q (w 0x9d46bb88a695f7 0x1e563a787949cbb 0x220272fc4a300a5 0x288e51187ff0476) (w 0x343a730c9f30305 0x343a731c36306ba 0x28f2732c35b06c2 0x349c3134a3d8bd2)) (q (w 0x399e2f28bcc9a4f 0x60a734c5a31055 0x1b241d54e6b8276 0xf8c376812d06e2) (w 0x1c9c3b587ef039e 0x1b4c23f4e6d8816 0xffc1198a6c9cdf 0x53c0a9889694db)))) (q (q (q (w 0x16de09385b69ce3 0x1a2a46fc07111bd 0x2fc67f468b8c7a 0x288e5118d9a99ff) (w 0x351a6a4c2531a91 0xe41534d4784ba 0x18be232862e9b37 0x1faa715c0bd1c55)) (q (w 0x54c6e647eb8026 0x375e1478dd69b9b 0x2fea5d0c4a51741 0x11746804bfb951a) (w 0x35f60028d7c9a03 0x36926bfc0051afd 0x2e9c6784da583f2 0x380e1468e0299e3))) (q (q (w 0x379a44ac2331129 0xa243e64de7850e 0x2f6e0028bda8f9b 0x212a4efc46d13bd) (w 0x1f426546338c66 0x1faa425c6690cd6 0xa3c6b447eb8526 0x35ce0068d729ad3)) (q (w 0x2f6a3e6c0070f99 0x11cc4ef4bdb8496 0x295e11c8a5693bf 0x58a69bc0cd1a6d) (w 0xc043444163831a 0xc38980ac9ce7 0x265c10d886a815b 0x1400381be8e27))))))) (q (q (q (q (q (q (w 0x39de2098b229ceb 0x83a73cc5d51a31 0x1e467a4e7b806a 0x31960028c649cfb) (w 0x114a73fc4c31b11 0x146c42c4e819622 0xc041734e838ffa 0x3a1e333807d1d0b)) (q (w 0x3a161938e4b1d09 0x132a744c473165d 0x18f44254e8b89c6 0x1ada746c63908f6) (w 0x196a747c63b0c7a 0x8b44294e899d12 0x3a4e03c8c6e9d23 0x83274ac62f0c4d))) (q (q (w 0x3a660608e978342 0x19ac334807d05c5 0x27604e80dc9d37 0x339a74ec2411855) (w 0x2ec5124ce78482 0x32c0628788944b 0x3a860658b469d3f 0x1a32751c40b1a31)) (q (w 0x35d2346c66b0102 0x36b40078ea58026 0x3a9e1a4834f0526 0x2400780130f65) (w 0x11d42464ea99356 0x3ab635986689d57 0x2bf2757c5870a11 0x47c0e04afd9d1e)))) (q (q (q (w 0x3ace1fc8ac69d63 0x3ad629a853104cd 0x143a27ac4f50129 0x36ba75bc32d0c62) (w 0x19a275cc419082e 0xfc275dc6b90a06 0x2e9467b4ebd823e 0x17ec5e64cf78d0a)) (q (w 0x3c009827a9d7f 0x270a760c6390012 0x2612761c9c70d96 0x260a762c8690baa) (w 0x1dca763c8670baa 0x2dcc288473d8e7a 0x318433547738196 0x3b26365890296e7))) (q (q (w 0x1ec0e04ecb9202 0xfc2766cd5707e6 0x36e26e3c1bb1b8e 0x144c2864ecf85ba) (w 0x11942378cc29da3 0x6bc2e14cc388d2 0x3b561b08dbc9da7 0x115422c8419082e)) (q (w 0x21dc10982310ffe 0x2dc1974ed78466 0x37f61468dfc9db3 0x3b3276dcba50de9) (w 0x387c1934edd8b72 0x1a34183866a9dbf 0x3a267448dc29dc3 0x2092771ca471a31))))) (q (q (q (q (w 0x21241168ed707ae 0x106420b8dbd0836 0x222c34888869daf 0x222416e8ede9dcb) (w 0x221c34f869710e2 0x144c6674edf8576 0x3b7c35b86bb0ce6 0xfe476b8ee506c6)) (q (w 0x177c20c84171b7a 0x212420e88911102 0x6ec6374ed78836 0x189415f81e89dbf) (w 0x1162773c26108b2 0xed2774c3d704c2 0x56c6c34eeb86f2 0x3bb60668eb69b0f))) (q (q (w 0x20ec0078013104d 0xf9a777c83b0012 0x16f40c2854d0d8a 0xacc50346c58b86) (w 0x3c00487b68567 0x355a503c99f0026 0x2413b4ef185a6 0x244534ef38026)) (q (w 0x3bd64b48013001e 0x3bde34f869b1361 0x288477cc18910b5 0x65c77c4efb83fe) (w 0xa5416583269df3 0x4c0048a709dfb 0x8c400b4eff801e 0x8b43fd4f018f52)))) (q (q (q (w 0x1bc0494f038462 0xcaa782c1f703e2 0x3c1e002803105ce 0x3c260c681971091) (w 0x20f2785c18b10a1 0x204a14ec29d0292 0x5a786c21d0442 0x262c77f4f0f801e)) (q (w 0x4c004878a9dff 0x36aa788c99b001e 0x14d435d4dab8026 0x3c560c48e5a9e27) (w 0x82a78bc24b08ad 0x87c2224f19805e 0x55c13b4f1b878a 0x27c5794f1d82a2))) (q (q (w 0x1d6c3ec4f1f866e 0xdf61c6837d0d9e 0x1b3e25480e700a5 0x1d6e350869b12d9) (w 0x115a1b5c2bd06d5 0x2ec68a47d986aa 0x3c8e1ad84569e43 0x1ae2792c2491489)) (q (w 0x16c2793c67706ce 0xa8c1964b27964e 0x3cae127820c9e53 0x1e0a3e2c7c50ce9) (w 0x103c45b4f2d8bae 0x359e6b3820a916f 0x1e3a797c30b1b71 0x19c2798c5db0bae)))))) (q (q (q (q (q (w 0x176c7964f338992 0x34c605d8d309e5b 0x9b279ac38107e1 0x68c67d426d804a) (w 0x3ce62598c4c9e6f 0x2ad279dc08503d9 0x2ec1064ab5833e 0x3cfe16f832a9e7b)) (q (w 0x34b27a0c0c50655 0x1c1c7984f438986 0x3d1e0d08be09e8b 0x1bfa7a4c4c31875) (w 0x130c6204f4b8326 0x1f0e39d87c29883 0x3d3633c84bb0cdd 0x19ba7a7c4a117dd))) (q (q (w 0x18a225fc679097e 0x17dc70d4f518a66 0x1bf47a9c6290c4a 0x53c5254f5597a6) (w 0xf9453582029497 0x3d6614a8a269eaf 0x1bf27adc14d0dfd 0xcc42234f5d8a4a)) (q (w 0x842478b369ebf 0x136c02d856d020e 0x7f430986150dda 0x1fb40e881cf03fe) (w 0x1da4394870d0f62 0x6242ef83e30ede 0xe5c563405b8816 0xc140f641078732)))) (q (q (q (w 0x3d8637e862489b7 0x2d0a7b1cd9b0a1d 0xe940be81790056 0x129c54f4f65873e) (w 0x3da60188d4c9ecf 0x23927b5c1c50c41 0x158c3684f6d8b9e 0x3dbe3648b7a8da3)) (q (w 0x386c079857b03ed 0x386a7b8c6250c4e 0x3dce31286270b4e 0x3dd63bb87691731) (w 0x38ba621c3d51885 0x35127bbc2c51bde 0x13c423f4f79848e 0xeca7bdc6b91606))) (q (q (w 0x3d2a14bc3c9052e 0x52c7ad4f4b831e 0x1c0c39f82a09eb7 0x1b0c36886c68e7f) (w 0x29c05287048da3 0x3df633b86b8814f 0x3dfe12685430c4d 0x3dea7c0c2631a7d)) (q (w 0x164c3104f7b8aee 0x3e1629886ba9f07 0x36227c3ca7f0c49 0x3e263388b6b00f2) (w 0x19ba7c5ca651899 0x38ea7c6c2fd060e 0x22c07f4e3b8a76 0x3e461cf86f49f1f))))) (q (q (q (q (w 0x3e427bbc3531eed 0xb1435b4f918746 0x3e5632a847e9f27 0x3ea7b9c25f1ee5) (w 0x22c0fb416f82de 0x219c365886a9f2f 0x3e6e57f89b09f33 0x1a644b84f9d943e)) (q (w 0x1d641bf4f9f937a 0x27342e689848eb3 0x3e8e015817e9f43 0x32f27d2c2d31b85) (w 0x1c940ce4cbd85b6 0x32c196419d8006 0x3e9e19682a48e4b 0xcc404b8295062a))) (q (q (w 0x9c40898758862b 0x1d661a084488227 0x10527d4c2c702fd 0x3145ca44158e7a) (w 0x3eae2e686ec8e7b 0x284276cc2dd1db1 0x32c1974fad852a 0x3ec634789809f5f)) (q (w 0x3ece34c868f12dd 0x378440785191035 0x1a8434f896a9bc3 0x3ede1a5832a9f6b) (w 0x29ce5a98a731055 0x23865a988e1105d 0x3bce149800f1de5 0x3ee6009800f0381)))) (q (q (q (w 0x1a6c49a86771265 0x19dc4444fbb8d2a 0x3ef634a869b1116 0x2c2434a86771321) (w 0x36ae4d38daa9613 0x3efe350869512dd 0x20427e0c4c90cdd 0x151a7e1c8210b9a)) (q (w 0x38f44484fc589d6 0x21940c589809c7b 0x1fac77983f69f8f 0x17742ec878e9f93) (w 0x3f3639b8d5c9f97 0x1ddc1f28313088d 0xc4e39789d70ed6 0x288418c831d1935))) (q (q (w 0xc4e20081970626 0x31da670cce11269 0x31de37486ed09b2 0x7ca7c7c35f1f1d) (w 0x1c0e04fcf8116 0x12c07c41c1800a 0x3f4e16c866a9fa3 0x3c3a7eac8b71e61)) (q (w 0x722787c0090026 0x23a27ebc005000e 0x10d47e74fd9832e 0x17b409e81ee886b) (w 0x4ec21981f09f9f 0x3f762e38c8a9fb7 0x29c263dcc7b1e61 0x3ea7efc1ab034e)))))))) (q (q (q (q (q (q (q (w 0x54c4534fe1810a 0x8cc11d87fc9fc7 0x15dc2bf817a9fcb 0x108c20f8dbc9fcf) (w 0x23c41e389729fd3 0x3fb609e81829fd7 0x3c00480130f51 0x309e0d08c269fdf)) (q (w 0x3c00480130f21 0x3fce11988589fe3 0x3fd635b830b1b85 0x3fde4e085cd12fd) (w 0x3fe621c830903dd 0x6660cc819b0e09 0x1ada7fdc21b10a5 0x6ac44f4ffd8616))) (q (q (w 0xbf617e8ef29fff 0x86c42850018582 0x40162178cf6a007 0x38d27e6cfcd0f49) (w 0x294c6ae50078f72 0x8943fe50098b9e 0x1c4c448500b8436 0x350e2158d428e27)) (q (w 0x4036144828d06d9 0x1ffa657c25d195d 0x3a6a6afd00b1abe 0x85c42e500f8c7a) (w 0x11942648280a023 0x405620c8f22a027 0x405e42082391269 0x40661138221105d)))) (q (q (q (w 0x406e11382391049 0x4076110821b1045 0x4074412822d1091 0x3fc64d18ff0a03b) (w 0x407e41a859912e5 0x3c5a810c599123d 0x2054787502386b6 0x208c11b87fca04b)) (q (w 0x8b47f74f039e06 0x10bc81150279dde 0x40ae08d813ea053 0x40b642385991399) (w 0x21a2810d0211059 0xd9c7f8502f8bbe 0x40bc4e6503186b6 0x89411b8824a05f))) (q (q (w 0x1ffc11087faa067 0x8b442c5033a066 0x8b44325035906a 0x8b442f50379082) (w 0x4fa813d0271dde 0x40e60f681f30afe 0x40ee12b835b08a1 0x327a81ec4291b55)) (q (w 0x10c42da503f84ae 0x401614690048b6b 0x136a74dc6771d35 0x40ea26dc42d089e) (w 0x65c4c3503b885a 0x95c6a550419242 0x32b62168cac9a97 0x146e4b8851b1039))))) (q (q (q (q (w 0x19fc5d2842f1a05 0x2a3413a467f885e 0x37b44874ba595be 0x20546a48f0e9a07) (w 0xdb26f6c2252016 0x32b4228436d860e 0x62c4874f0f84a6 0xd847f7500b90a2)) (q (w 0x3034603885aa087 0x10bc2158ed4981b 0x3b5612e845508b2 0x3fba822c2770ce1) (w 0x2d3c2e24fef90be 0x10648214b4f8b86 0x217c22a8459082e 0x143c6f050439862))) (q (q (w 0x6845504de18a26 0xb8e5c082e2a08f 0x23325c0c0af1b15 0x3ff422b48cd815e) (w 0x1cc0e34d8b86ba 0x3fc25480549ffb 0x10b4556504981f2 0x13d618684f4955b)) (q (w 0x3a7a367c0270d9d 0x5546c34e9f819a 0x40c61b090309b0f 0x292a6fec39f1bf9) (w 0x2c2446b4a4b847a 0x19fe146867e9613 0x33527a3c23f1e8d 0x48475e4cd588f6)))) (q (q (q (w 0x11b62368e509d7b 0x3d92728c3d71dcd 0xa3467b4ee78512 0x31d631a8c7499ef) (w 0x3d523e1c6350f85 0x88c78f4f5584a2 0x3d9612e90429e3f 0x28ba683cba71a0d)) (q (w 0x86c02d4a2f9d1e 0x3b7676e83f280b7 0x33525f2c24f17c9 0x11dc2364cd588de) (w 0x3dee7478f7a88db 0x40223a1c2330e85 0x11d471450098436 0x20442e787fc9c53))) (q (q (w 0xc061808ef2a087 0x39be37b88d51cdd 0x29c2825c291153e 0x1754428504d9e8e) (w 0x8743fe504f921e 0x303e6078824a0a3 0x414e448821510d5 0x4156445821510c9)) (q (w 0x114282bc6fd0c51 0x85482850598852 0x169c6605051981e 0x2ecc6084cc18c4a) (w 0xc2c3464bb38c52 0x21840c6897c9823 0x41762f38626a0b7 0x273c4d9869d12dd)))))) (q (q (q (q (q (w 0xb746618db8a0bf 0x418634b89b49987 0x1a5c4dc5063937a 0x3a2457e50659382) (w 0x263434e89649d13 0x41a634e8974a0cf 0x1bbc37585d51f31 0x205a6fdc6eb1bf6)) (q (w 0x1e327ccc0a10d3a 0x1a447f8506b9a5a 0x204c8088880a0db 0x39340c150119abe) (w 0x10b454d506f8c52 0x246434b89169537 0x218434b8862a0e3 0x25f434b897ea0e7))) (q (q (w 0x415682a8840a0eb 0x25f283bc21510b9 0xb2c1f250798b9a 0xc8c286507b8656) (w 0xd24229507d8cde 0x6241f1507f885a 0x85443350818816 0x175475150839086)) (q (w 0x421634c896a9d47 0x1be2834d0691371 0x8a43ff508794fe 0x303e8288c0f1092) (w 0x414648d8691122d 0x2644844c6911319 0x38b67168326a117 0x21fa846c34f08b1)))) (q (q (q (w 0x3c8a847cf091df2 0xd842285091885e 0x271434889b6a127 0x3cfe0588f3ea12b) (w 0x21da836d06d1e21 0x202284bd0192036 0x8ec6fb5099846e 0xc1c5864dc19b82)) (q (w 0x314195866f0a1a 0x1e2a84dc2df098e 0x427e3c8909d8d22 0x34b2611c0bb1845) (w 0x35d2635c4c318d6 0x94479d4d759aee 0x214c0d38ffe9e77 0x37166e288770436))) (q (q (w 0x2a162428a8508fd 0x21226b3c1a31acd 0x1ea27ffc1b50356 0x1842850c1b10346) (w 0x426441746118166 0x4d41288178a147 0x33f62618cfca14b 0x34027fdcffb10ed)) (q (w 0x158e2d885af0ac6 0x3cca680c04b001d 0x9440f64f3385be 0x1e044f586aca14f) (w 0x3002356c7b50f5e 0x1ab430b86af0d56 0x8cc11388488d5b 0x89c43e4c019ff6))))) (q (q (q (q (w 0x17cc2e04ffb924e 0x24c41138886a153 0x5f45a18178a157 0x42b611387889687) (w 0x42be6008dc5034e 0x41ea856d0ad113d 0x13407d507b8e1e 0x42ce2f98868a163)) (q (w 0x42d649886971265 0x1eda85bc04b01f9 0x1d6285cc78b0d2e 0x33e4336475987a2) (w 0xb7c26380c50a1a 0x2286450847e99f3 0x3a6c5b782ff19ed 0x11ec2738bc89d37))) (q (q (w 0x42ee451850908e6 0x42f623c85271141 0x35a285fc4011645 0x1b2c6314d698cf6) (w 0x207485b884298c7 0x3d9e3788f66a16f 0x430648b869d1219 0x5fa686c39d1a19)) (q (w 0x26c2861c49f0946 0x13c2585085a10a 0x104c83944b18caa 0x2a3482250c5a0ca) (w 0x431e50083e4a08b 0x421434b869d12d9 0x221c34b8888a10b 0x432e28184caa193)))) (q (q (q (w 0x433611d82390ff5 0x37140da82332141 0x30040d590ae9b8b 0x42be08c817aa143) (w 0x1ea2867c5350c21 0x8c440450d18466 0x3452869cfe510a6 0x89c4974d15817e)) (q (w 0x90c10750d5910a 0x43665aa8d80a1af 0x403a5f9c1d317e5 0x35d2807c639051e) (w 0x1dc2874d75819a 0x118c2328508a1b7 0x16742d088a0a1bb 0x1f2c31d87a0a1bf))) (q (q (w 0x22cc31d87da8f43 0x1f6e29890de8f97 0x22ce31d863d0d69 0x16f286fc5591715) (w 0x32622decbfb0992 0x2e62870cbcd09da 0x16145e150e3830a 0x12ec5e64585979a)) (q (w 0x118c6974bc388ca 0x16845e18bd71792 0xd747794d2f975e 0x27fe4ff8eeaa1cb) (w 0x19c2873c48514fd 0x8bc3fd4ecd9d9a 0x31e60ad8c78a1d3 0x2372875c19f15b1))))))) (q (q (q (q (q (q (w 0x18a2876c59d152e 0x8d43fe50ef8426 0x161c85d50f18456 0x43a68748822a1e7) (w 0x43d620986cb1645 0x164287bc5590999 0x8d400b50f98912 0x43f615b8458a1f7)) (q (w 0x2d3417382871b35 0x28dc0198590a1ff 0x440e1248624a203 0x93c31251058b46) (w 0x6c40da8790a20f 0x442e5e68a78a213 0x2cb2886c2db19e9 0x443e22c84571622))) (q (q (w 0x268e4d1895508fd 0x4be09783730729 0x8421cac1b517d5 0x2dda888c15b0192) (w 0x2d7a889c2dd1dc2 0xe840a0511582b6 0x212a88bc17b0302 0x13b433451198cee)) (q (w 0x43a687890e8a237 0x23aa88ecbd907b5 0x1a4c4dd48e191c2 0x3a1435c511f9f66) (w 0x88c10c87fc9d0b 0x44860cb85ae8ffb 0x40cc41c8f0d1101 0x40ce6f68efe9e1b)))) (q (q (q (w 0x24ca7fdcffb12c9 0x448e444898f044e 0x214c417821510ed 0x449e10f8822a24b) (w 0x44a60c6840b164d 0x2972895c21f1249 0x276a896cc9d0486 0x180a4edcf1b0292)) (q (w 0x204a78dc47308ea 0x43368668839046a 0x2002897c02d0919 0x1a74498480189d6) (w 0x1a744be5131924e 0x13ac647513392c6 0x3ecc88f896c991f 0x44d617f82e29f67))) (q (q (w 0x44de27584f31a81 0x299e1138a671899 0x4232893c219224d 0x14fc314508d87ae) (w 0x14fc12f8628a273 0x21f4111880ea277 0x2bc07d487d924e 0x217410c8880a27b)) (q (w 0x263a89fcc011256 0xcb28a0c9650d32 0x2a540fe514386b2 0x2dd609a8b74a28b) (w 0x3472253c677094d 0xa2421b4d1d88e6 0x452605890aca28f 0x428e86690a31255))))) (q (q (q (q (w 0x44e28a5c217002d 0x1f64786513984c6 0x95c3ec514d8426 0x3fce7f98926a29f) (w 0x112250aca151269 0x327c786515194e6 0x209c1ca87faa2a7 0x43c21cac22b045e)) (q (w 0x208c3d48fff17d6 0x21221cac1f9072a 0x43a27ffc8250456 0xe540ad820f016a) (w 0x449c7ff43959b0a 0x86449d4fffa24a 0x9dc63750f190d6 0x2c6a892c1ab034e))) (q (q (w 0x168c31451278346 0x106c1208d66a2ab 0x455e16d82769acf 0x111419883f91b71) (w 0x456e0ef83eea2b3 0x7b262fc22318bd 0x934314515d82d6 0x8bc3ff515f8a7e)) (q (w 0x456422451619092 0x3fce7f98964a2b3 0x458e43282331321 0x459647a822710e5) (w 0x2f22872c36321c9 0x459e55786771c42 0x150c3fec7fd22c1 0x2c6a8b0c2130c52)))) (q (q (q (w 0x25ca8b4ca5503b6 0x1a644e04bad975a 0x2d743f1516b92ea 0x2d7468c4ea39d46) (w 0x13e44fe4b5d87c6 0x13ec30a44f989fa 0x299439b87ab03fe 0x13e627c85b10f4a)) (q (w 0xa9227dca6b03fd 0x45b674784fd86ae 0x2c9a894c5d52251 0x102c48b516f831a) (w 0x2a2c5d3517190c2 0x45d653488e4a2e7 0x3da61938f690655 0x3c2e0fe8c071e15))) (q (q (w 0x3b327dccfb91f91 0x5643c64ecd85ba 0x3a5c107815b1f93 0x27640ff51778482) (w 0x18a24ecc1891b02 0x32540fb51799ef6 0x45f60c481fea2f7 0x4562b08115166d)) (q (w 0x15862b58109166d 0x5140b2810903f9 0x82c0cf878c8213 0x2cde6138dcd0ad7) (w 0x309e05a80af0f19 0x219c11d8b371039 0x223411c88430466 0x42c259bc213044e)))))) (q (q (q (q (q (w 0x45fe2ff8c951c76 0x22344218155166d 0x210a59bc2270472 0x207411b918182aa) (w 0x53c3c651839e8e 0x2e746d5518582a6 0x2e76216842903ba 0x2cdc49b8c2722ed)) (q (w 0x46144218237103a 0x46028c1c1592306 0x46068c18867045a 0x36a407c816d08b1) (w 0x36aa8c1c81d126e 0x4ec07c903b06c2 0x270a8c3c16902d6 0x24dc1b391898d2a))) (q (q (w 0x12c0b68f0ea317 0x460c471918b01f2 0x24dc4d3808500e6 0x36aa8c1c81d1086) (w 0xd840c1918b87aa 0x3e40fb89d106b6 0x25644d3918701f6 0x463e3498970a31b)) (q (w 0x3d962d58f650391 0xeac2bc85b50da9 0x3d944c181af070e 0xd846d583d50306) (w 0x219c0eb808b173a 0xeae1eb918a870f 0x4634045838708a2 0x1e340178029173a)))) (q (q (q (w 0x210c49b811f2306 0x1e32014c867103a 0x2140ab838782a2 0xd847e8457990ce) (w 0x7b421684291b56 0x15e64338579230e 0x7bc2dac9d10305 0x2cc7df88e28dab)) (q (w 0x4f43c68e3b0162 0x269c08186d5022e 0xe1a08bc02f12b2 0x36ac025811700da) (w 0xeac01784510852 0x36ac09d8bfe822f 0x38608b80e106c2 0x22c216915d2075))) (q (q (w 0x219c014857901c2 0x89410d8843103a 0x84c8c0888d0442 0x463a014cb37126e) (w 0x38ec23f89c30a52 0x12c0c08103094a 0x4f409d8dab06c2 0x352c1d58959134e)) (q (w 0x7b4025903c81c3 0x352c1d580e102f2 0x45e8498daa81c3 0xe1e1d5813b03ca) (w 0x12c07790591b55 0xeac070838702f2 0x86c40e88671a96 0x84c105888d044a))))) (q (q (q (q (w 0x3860148b37126e 0x5e40258d491b55 0x4ec08b43878756 0x45e1d5838703b2) (w 0xe1e0bd89d10205 0x20744338d4b022d 0x24dc10982250436 0x45e0708029166e)) (q (w 0x25c22bcc69f1369 0x2e764718b378d42 0x67c3c680c70192 0x238a5ffc20f00e6) (w 0x2f45ce4f658d42 0x219c118881d1846 0x45c446820f17fe 0x386014821301c2))) (q (q (w 0x82c0cf8c27041d 0x8b4446881d10ce 0x3844218221046e 0x3272014c2130052) (w 0x7da070c6252272 0x2f34070411781e6 0x84c4ac89a717a6 0x189a070c0291326)) (q (w 0x84c4ac89a71d7e 0x1e325cec0291326 0x30406384ef21d6 0x84c8bb8bcd0b3a) (w 0x87444680291326 0x274442180e1103a 0x2e764d38959173a 0x2e742bcc57911c5)))) (q (q (q (w 0x2ffe1b18f7a973b 0x14ac613d18f1385 0x18943148c9d225a 0x207410e888d173a) (w 0x84c4ac89a701c2 0x38642180291326 0x2eca5cec6911369 0x18a45ff8dab0612)) (q (w 0x150c7bf8c9f17b2 0x20745ce89c306ce 0x219c8418229111a 0x84c4ac884301c2) (w 0x5e2070c0291326 0x143402980c3230a 0x11541d28b371436 0x36ac4718217111a))) (q (q (w 0xd8c1ab881d0756 0x219c35c836706ba 0x1bf464e862f09e2 0x25644d386290c4e) (w 0xa44c9821308da 0x54c8374bb381c2 0x30466f4bff82fa 0x337e4b891851eca)) (q (w 0x337c51b86cf02f5 0xeac1ae845705fe 0x85c4468e5117fe 0x189464e857f10ce) (w 0x1e64298881d0b4e 0x269c2368bb30a86 0xa44c9821312b2 0x2ffe6138bb381c2)))))))))) (q (q (q (q (q (q (w 0x14943c686fd215d 0x269c3678bff1436 0x82c03980e112b2 0xa44c98a370426) (w 0x2f044b84bff850e 0x18bc34a8693054a 0x269c3148f250c4e 0x270c01489930426)) (q (w 0x2ffe5ff80e11766 0x309e3128af702f5 0xd2466fc69511c5 0x2ffa7e8c4571ecb) (w 0x31a25ffc0e102aa 0x5540704c69836a 0x394436781e8a07b 0x28ca82cc6250c52))) (q (q (w 0x36ac1d28179004e 0xafc56e8178a107 0x16a42d390830512 0x40f451b820b20b2) (w 0x2ffc1d5845908aa 0x38401489930426 0x3842d18e5095bb 0x5f25ffc0291326)) (q (w 0x2ffc6d583a50b46 0x84c22c84550606 0x2ffe07080291326 0x37d440e821710cd) (w 0xeac109844b06b6 0x264c4ac89a70dfa 0x40f607081750052 0x85c40e83871ee5)))) (q (q (q (w 0x115c184842d10ce 0x269c0ba8177207a 0xa44c9821312b2 0x2ffc1d58add111a) (w 0x3d448c7417781c2 0x10b44338217103a 0x3f444468213207b 0x84c5ff83ab02ee)) (q (w 0x270c07080291326 0xeaa0bbcadd1766 0x2ecc4e180e11eca 0x2ffc81e845697ff) (w 0x264c10983ab02e2 0x2ecc4e180e10052 0x5de0bb8add111a 0x219c10b8da919bd))) (q (q (w 0x22345d989c3087e 0x84c0bb845915ba 0x189c2928b3695bb 0xd3c37e88e30bf6) (w 0x2b746a48dab1ca2 0x5dc22c84550606 0x264c1098959134e 0x44e2070c0e10052)) (q (w 0x44ec40e41778b52 0x29fc43385a9045e 0x264c4ac89a70bfa 0x2b7607089370052) (w 0x2234792852b231d 0x327423689c30446 0x25644d3822f10ce 0x24dc01489930426))))) (q (q (q (q (w 0x3d4259bc81d01c2 0x83c8c2806f02de 0x25c405e8533041a 0xa44c982130d26) (w 0x2cc7f0416f966e 0x8647aa88669767 0x25644d3816f111a 0x38449b80291326)) (q (w 0xf1c480416f966e 0x2ffe07089371392 0x1dec4f58c930dc5 0x2ffc35c83310886) (w 0x1bf420989c909e2 0x3d5431488670b26 0x2cdc0b789c30a86 0x25644d38add1396))) (q (q (w 0x24dc01489930426 0x34749416f81c2 0x25644d38f728887 0x2b760b780291326) (w 0x219c1118b1b1119 0x24dc56e881d045e 0x14947df4b3781c2 0x189c31286fd0a6e)) (q (w 0xa44c98959134e 0x1e346d888e302de 0x219c59b819f0342 0x88c4468213045e) (w 0x38449b8add103a 0x47c70e878c82df 0x264c1098a251e7a 0x207410f888d0052)))) (q (q (q (w 0xcc40b78843046a 0x44b256ec0e1126e 0x270c2a18f7f1ef6 0xcc456e88e30672) (w 0x87c4468959134e 0x8d440e80291326 0x5bc421822b10ce 0x25c219cc0e1126e)) (q (w 0x457c24f86a11842 0x269c2fb8c9d1c36 0x2234014899312b2 0x219c11a881d043e) (w 0x24dc0b788430456 0x3dfc8c448e381c2 0x264c10f888d11c6 0x210c11a881d0052))) (q (q (w 0x238e070893702de 0x2b762fe84331ee1 0x272c2008b551455 0xd441658dab15ba) (w 0x38741e2832f1baa 0x6143c68901006a 0x34c479e811f123a 0x238c15280bb144a)) (q (w 0x84c4ac89a70672 0x8d440e822b10ce 0x5bc421821f111a 0xa44c980e1126e) (w 0x18948af8c9c8673 0xce4042913c91c7 0x238c64e861b095a 0x8d440e822b10ce)))))) (q (q (q (q (q (w 0x5bc421821f111a 0xa44c980e1126e 0x186e4d389590426 0x28ae04281a103dd) (w 0x189c70d857b0672 0x207443388e30c36 0x87c11a822b111a 0x38449b816f1086)) (q (w 0x269c10980291326 0x524480402992b2 0x5be16e8b9481c3 0x82a19cc48d0b21) (w 0x16644e4461b848e 0x2cde27190ca95bb 0x1296252849f17dd 0x9e25aac2431b39))) (q (q (w 0x20ba5ffcfaf018a 0x34d42884c93843a 0x376c5ca800e99bf 0x16dc2c84d3185b6) (w 0x19ac33d8d909a6b 0x56c0ac889e8cf7 0x19dc25390869b23 0x37561cf86f69b3b)) (q (w 0x132a3cfc79f0b65 0x247524e9389ca 0x1c427a4ea5801e 0x337207ec50d01fa) (w 0xde448d44f59b92 0x3dc60c28ac49ecb 0x1ae465280e90a1d 0xbe417783e49fa3)))) (q (q (q (w 0x238653988e09fc3 0x189a539c5f911a9 0x2de281ec24d1c36 0x9643124b7986f2) (w 0x457c7c350598bfa 0x90c3125083849a 0x29747c350878bfa 0x424e50589509f0f)) (q (w 0x277e2f389df14fd 0x1be2857cc612231 0x1e7c51050cb83a6 0x27c0ff479f832e) (w 0x44b634f8916a1d7 0x160a89eca6b07c9 0x155e1d282850aae 0x24ac48887f110b9))) (q (q (w 0x3034785890ea2bb 0x20e457c89da981b 0x38824edc92b11ea 0x212a57cc6771416) (w 0x36ea785c66909c6 0x87c5494dbb869a 0xb748ac51778292 0x3fae7f58926a303)) (q (w 0x1e5625b8795059d 0x21627dbc2d51f6d 0x62c72d51838432 0x461e29a86b89cb7) (w 0xd5c6dc8e0f08b1 0x130c2e24e0f85ba 0x2dc0228100a313 0x46366a28eb8a317))))) (q (q (q (q (w 0x3302723ce4715b1 0x184a8c8c46d193a 0xf5c61851938b9a 0x46561d183d89863) (w 0x40a8cbc02f02f5 0x7ba29dc08d0a76 0x15fc0a05199826a 0x10641a48db8a337)) (q (w 0x92453e519d85a6 0x46860948384a33f 0x44ea8d1c5210c29 0x3dcc53f913b8b52) (w 0x469e2e785b0a34b 0x46a62108bf70de9 0x370a8d5c2dd16dd 0xcb2797c6b71e5e))) (q (q (w 0x46b60668d370c62 0x27ba8c8c2552321 0x1ae435a83310c92 0x1bbc32f85b093df) (w 0x3cbe7d28f2ea35f 0x29fa7d2c3d5158d 0x1f743c951b1994a 0xaf417e47938eee)) (q (w 0x341a8d9c45708aa 0x213c8dac4c31126 0x23e40cb818911e6 0x3b2c3f483e4a36f) (w 0x19cc33b89050802 0x318433886690596 0x33d43338bc8a373 0x16442458501090a)))) (q (q (q (w 0x283c0a180970a9a 0x1e8c0fe81ff0b66 0x12cc47c876f0e1a 0x143a8ddc4c311e6) (w 0x129c29691bd8646 0x47068b391bf890a 0xd5c5638f9315f9 0x4704482840111d6)) (q (w 0xb2c33383e507f2 0x372c6da4f9391de 0x10044758357158e 0x2ebc47a51c187f2) (w 0x304c50785c72387 0x1bac3f68a650b62 0x19cc4828ecb2382 0x12cc630866b16de))) (w 0x23d28e0c4c311e6 0x283c5248805044a 0x3e4c8dd82130f92 0x7c9a382))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(20,933921),(29,4239536166933935209913535662506119),(39,7822338328240803946633),(43,76171218835662161023672476),(45,2535548817783202240660741470543901),(63,16616688715103144019930474951534026758),(64,129207784546474),(78,673463562802440916150167601159),(81,8892344068353730928655),(83,122406174417886809864421391),(86,1582191371073917348503010435743750),(112,62674243362839),(126,586846450401634976841080094856),(131,1085473625216540847),(132,708186330525489717430808944659),(137,282270278373146871828672757766),(138,16617236416925606785221221818539524102),(139,544756790596415182150296567953),(151,8458052024947925037261734990290969),(177,58654213782778251633642296189116481565),(183,1058448728514699406),(187,1013420430030217361),(200,122407096840658888262115334),(204,122407096840672632358789126),(206,1825580289944514897476308764278790),(224,981871590655615111),(225,981886983952629915),(226,8412728724089973891266),(244,66801121396443998319747208),(310,10847144907794660253719),(314,873790146729820294),(315,873792345753075846),(316,873796743799586950),(317,124804368777350),(319,14905419600110310195234),(320,873791246241448070),(321,873793445264703622),(322,873797843311214726),(329,107214464712872),(331,11437526291494759424041),(334,5608057922228349820951),(336,194620672491619),(338,1425454),(339,11275657350),(345,16617053857906804222971016431100248073),(346,96218677174414),(356,7416487435123968778406),(359,10994736874783114616842),(360,10994736881380184383498),(369,6862972516324592582815),(370,1053937981860438154),(371,1053944578930204810),(377,212523165492200682788326650029407069528578917757329434),(382,1026919682966642856),(384,1067478468093370536),(393,37782289463144991374442527),(394,3288653839),(409,122105197422654854925770786),(412,7969939309027394764934),(413,1080959577744744497),(415,123616834470152191827386402),(417,1139516821147631786),(437,8855301948225745174700),(438,8855504605810728960144),(446,36272091640008663909163026),(447,11289920815357093109778),(449,12483723443),(450,12081062034),(451,310374242490502703344517289643383903584392),(456,114859759342597481028821024),(457,517249969341432039186687935647780430217282),(458,557129540864162369318439886881),(469,869296444452053106),(486,11806208973589042167833),(522,2515266397298923014271456770277404),(538,76472675437228434505547921),(545,873795096478441611),(565,14794739153262386675778),(566,1085491218744606873),(579,1085481323139809415),(582,113263121064070),(589,127243279833567804797796360),(594,1058466323519627465),(595,1139543212648112304),(600,40047374898444427758836872034806734993),(603,12175328513094859710474),(607,1085496717511073962),(613,981897982156300426),(614,8634062630277010899082),(615,1053962173263995018),(621,58337496888945382551404692),(634,103366643884202),(636,29319845736435318991872026),(637,1418651476888338446),(638,132504104607790),(653,927820695726727249),(657,16926990841650492131713038),(663,8412670175645416308881),(669,72845344589573134576918664),(683,40545916543835764551501911759059501190),(685,119860996235410),(688,16617236399593237087901235419493253126),(689,470970237928200221631537325737655631298570),(692,716158662817660982),(693,48362899556348220757033074),(700,1425522),(706,8670996659068286476482),(717,297135835857880420980431011864),(730,4624936622303477235056755025805448),(731,14832787611),(734,8117553796213143863435),(771,1135030266232520860),(772,12987016787981636993041),(776,1058460275534078091),(780,2535600816706162261665970299076633),(781,869282149592932502),(782,123709823779017),(790,1621353595046060072),(791,1026942225639629000),(792,15637995687),(793,2454431560583041301546289728946210),(806,1058459725644046478),(809,13282160193960348811304),(811,16108036264),(812,131957033476264),(813,15638003880),(826,13429734148749316948012),(829,76170997623352613229904026),(831,139103993077933),(832,8744783628215627874498),(835,1135039063399416012),(836,1080994218401956012),(837,1135037413930541228),(838,9298240006267967209642),(854,36574175444400737622622240),(864,13651153631026661310546),(866,544759813427198308464242081834),(871,114910240563337),(872,921139219441970303187357696050),(874,310372248648528833011484091986929035346056),(875,16913440948),(876,16443408564),(889,139104060408020),(894,8412728726838417309849),(895,14351864145614343323654),(896,87971601793177),(897,14315123789751604543522),(898,14942159955973048975366),(899,15089733908562725388294),(900,15089887040847405711394),(901,309521584070576447955929595929),(902,3514655),(903,3547451),(904,1860050425496748082),(905,9298167906338033598497),(906,3481873),(909,3318037),(911,3449113),(912,3514649),(913,3547417),(914,932341891634348167),(915,3416349),(916,3514653),(917,3547421),(918,3121439),(922,123158187999289),(923,3547423),(924,14499591230488700059682),(925,14647165183078376472610),(926,932341341543014539),(927,262474119626695491017844785186),(928,3186983),(929,4612122915974116999197),(930,3219811),(931,14462706746241732370438),(935,3350827),(936,3383599),(937,2271877479334687806636249575604240),(939,3186995),(940,11806461178465904492561),(941,15705161775),(942,14647165200672710262850),(943,3383607),(945,3449143),(947,3547447),(948,3383611),(949,3416379),(952,13872496542762679066649),(953,932356185352691847),(954,80273610948675),(960,3547457),(961,14942313105852063088706),(962,132505110650929),(963,113647919311233919278841905),(964,711649014735487006),(965,80273610948710),(966,80273610948722),(967,15052993570294320398402),(968,1080944184179867760),(969,1020135437826175646525613670425),(970,262466865186225998015146319882),(971,3383631),(972,8892357587952331268290),(973,87971601784974),(974,2842945),(975,27506087995559712257204238),(976,9298244509316631060680),(977,3514715),(980,702641815480746012),(984,3514721),(985,80273610948728),(987,1053922586415644778),(988,9334921798841869369497),(993,277331515939561726010775109666),(994,14905473674646081077292),(996,4888642608867918032213850024304666),(997,9298244509316631068872),(998,55616823422433217888854151),(999,3416435),(1000,3449203),(1004,869298093920878737),(1005,76473450448213247966961858),(1008,1058460275534569670),(1009,11585118278274758623261),(1012,1418702609883955260),(1013,1026919683100868776),(1015,3416445),(1016,11806208973589243494429),(1020,3383667),(1022,711654512695713825),(1024,132505983885488),(1025,8892357580805304344770),(1043,684627416971264024),(1061,8707921672962785788108),(1062,6420169582762187407393),(1079,8633918497494601515146),(1086,7600923336367873310753),(1097,132505044336841),(1098,4612122915974116933661),(1099,80273610948662),(1101,837749804301860922),(1103,864771402066083904),(1104,76473450448206100537344194),(1105,8634058125577939419334),(1107,927821796849270862),(1109,707150362641645626),(1111,554655474912231328254576558126),(1113,16175112400),(1115,123617277192009961460531234),(1117,1715922041670549530),(1119,37782916774058281436413978),(1121,4612172457219889520669),(1123,1135006073687965820),(1125,76473450479740094625972418),(1126,914318695957930123),(1128,9335079445721964552386),(1129,596757225045801650684908077250),(1130,139104395952333),(1132,932353985255563403),(1133,932333094467453073),(1134,76473229087284363116740802),(1135,111611974123661),(1136,12886147129),(1137,564568667961353954386915860625),(1138,12765561280206010277917),(1139,87421308977206),(1233,1080980472493310064),(1239,7121285487298574753916),(1255,1687665),(1256,1026942225639678146),(1257,113813011112078),(1258,1966254),(1259,3383583),(1260,160950038533970314825782403086),(1261,4543799551109298011017162017472543),(1262,123155503693913),(1263,626470506330030859575153508546),(1264,1292568831210160160),(1265,1080987066072694873),(1266,869298093987979421),(1267,1058459725644292241),(1268,1292568830941724704),(1269,3449209),(1270,3088705),(1271,596758433233301089616807788576),(1272,8264979067335235330075),(1273,1026940025743884441),(1274,36574286124867380446691360),(1275,36574175471427282584936465),(1276,36574286124865180886564896),(1277,981886980193509403),(1278,29319845686869884500393998),(1279,13909362977973501091862),(1280,2892091),(1281,1080943082252017745),(1282,788217906391629963),(1283,1053941280395296874),(1284,1058466873409683663),(1285,15839617219),(1286,1026940026280878283),(1287,1777718),(1288,1058448728514674830),(1289,8855419025868775497821),(1290,8855301932278463569979),(1291,87971601735822),(1292,8670739917045080899614),(1293,932333094467477639),(1294,12987016787981636935697),(1295,1966187),(1296,10551947470165694996494),(1297,1008911880251637793),(1298,1013406134097330321),(1299,11437526296992653131814),(1300,15637995688),(1301,66496823753066854013345931),(1302,72846193301955953345216706),(1303,8892375595203142484102),(1304,10551974489564368805902),(1305,7379494858986439647366),(1306,2629947),(1307,1013416029701980302),(1308,1139543212648366288),(1309,1085497268139466959),(1310,68917073739262014017216666),(1311,2028478672963555933725056765018140),(1312,1139543212648317130),(1313,8117288055794293702795),(1314,1013424278857842841),(1315,3121505),(1316,1085491219751624864),(1317,716158662683549838),(1318,932341340871843994),(1319,1013397337601638536),(1320,716150961068228654),(1321,1292586425543950368),(1322,7416311780993062305928),(1323,4464548965583463874585),(1324,1445708812874547232),(1325,1085473625417785504),(1326,1085491219751575712),(1327,3121473),(1328,309521584070549411513952895005),(1329,869291496716894365),(1330,3383643),(1331,240188176272882659873069162527),(1332,2842939),(1333,2580767),(1334,29319845686888028321480733),(1335,1134987379708313724),(1336,1008886590141939808),(1337,139104395993293),(1338,76169447916704787734986908),(1339,68917073748282960456048834),(1340,76472970819351584162988192),(1341,123709823385753),(1342,76472970819346635487969433),(1343,9335079445721964413122),(1344,9298240007366338158752),(1345,1139531664957218976),(1346,626466576730749234180510990490),(1347,5903674258397220945966),(1348,106113543651481),(1349,878304192523108507),(1350,14765744323),(1351,36574286084320138514333728),(1352,2629943),(1353,19647073926779507122053142),(1354,1292563883072208918),(1355,16980418780),(1356,2547999),(1357,869290946961080477),(1358,1139516820342284448),(1359,9335079443522806939842),(1360,932333094467485835),(1361,932347937941610635),(1362,9298217484421070184602),(1363,8301967191003851128991),(1364,932341891634380959),(1365,14315123807345938333762),(1366,1085473624679514269),(1367,16980418748),(1368,131955221053470),(1369,1058442130840871051),(1370,720663362091032723),(1371,842261101920067731),(1372,1139516821147631770),(1373,29319845722916825407553568),(1374,1058448728581857446),(1375,788217356300238987),(1376,842269348257251467),(1377,1062978718233223343),(1378,932341340804694166),(1379,1085473625686343855),(1380,2580791),(1381,120407261962387),(1382,3416411),(1383,114363102470286),(1384,9298172437973059895374),(1385,9298028305192797995054),(1386,1139543209829310624),(1387,13824868399),(1388,544757696257681158551681302668),(1389,1966275),(1390,62678673072153),(1391,990912328639307915),(1392,131957100101662),(1393,13825720350),(1394,128656686170142),(1395,1134992872366907451),(1396,837755299443515453),(1397,837755300248821821),(1398,309514329630174497402702397472),(1399,9298212941231439749181),(1400,113262583988288),(1401,19647110820264355939139598),(1402,76472675500278829288685715),(1403,121508115734677),(1404,76473450479740094089068732),(1405,842269899086880907),(1406,132506990280872),(1407,16108044391),(1408,837756402579324955),(1409,132505715417264),(1410,16108044462),(1411,128657893621807),(1412,1139541012886437984),(1413,1135030266030686301),(1414,1135039063399211180),(1415,1080987070167130256),(1416,12416557208),(1417,11437499272096421175334),(1418,76171219020309195453202601),(1419,114363101986951),(1420,716158662750707862),(1421,87421711761561),(1422,986407079945748630),(1423,12886417581),(1424,14497112214),(1425,37783211921949166198521888),(1426,68916852324267943271751823),(1427,27808651491857247890653210),(1428,113813010628743),(1429,65289669010057027776749704),(1430,9298010295746184970396),(1431,1135037413930401964),(1432,102816753819802),(1433,37783396497499936804012088),(1434,106113543643278),(1435,981899631356141706),(1436,2028404384168011861222355525255174),(1437,13872496542212319518776),(1438,1859783),(1439,8892375592454631850127),(1440,1134993975368638494),(1441,455612715245090992391564951686),(1442,986394431937814670),(1443,936862532081139847),(1444,13651153631026661179442),(1445,8265127720761850642528),(1446,8633913992245169733770),(1447,76170591763467142023053466),(1448,8855450584058294812829),(1449,83567246254135),(1450,1013412731167154326),(1451,837705268711596057),(1452,309521584070535900715876286496),(1453,262466865186225991416331452422),(1454,309521584070553912365539541018),(1455,932333094467453063),(1456,14020088509751603503133),(1457,129207784136843),(1458,1058466322848465038),(1459,8264857500385557954656),(1460,72846488503903778604712080),(1461,129207784038539),(1462,11806461178466844147744),(1463,1139543212648317098),(1464,96216797241383),(1465,15839617194),(1466,7969714102104837218440),(1467,1058448728581857422),(1468,34758831188952601950732314),(1469,1139544862318485724),(1470,7084261359569871495198),(1471,13651108582383788974135),(1472,986376289995858059),(1473,76472970792326687528386754),(1474,120410080764051),(1475,16443449524),(1476,8412661165696778182803),(1477,990912328639144083),(1478,76472970792326687863947406),(1479,139104060407989),(1480,130303873360014),(1481,103915594293390),(1482,96218677321870),(1483,8633913992245169840270),(1484,11585073225236054728730),(1485,7157994304219489812526),(1486,934001),(1487,9298244509316563935374),(1488,9335137988668561154249),(1489,132506722107441),(1490,66499000698578621802102918),(1491,14698438810),(1492,3187019),(1493,1013416029702013078),(1494,138552290484302),(1495,1085491220020134095),(1496,932332543839166510),(1497,62871780292669494613074056),(1498,1139544860908855483),(1499,932336942758183047),(1500,114363102093451),(1501,8412728729038447247554),(1502,7084252354570109820987),(1503,8412710712439907877058),(1504,936862535503962271),(1505,8670996659068152176843),(1506,1062978718233125003),(1507,120407194755214),(1508,1085497267870892232),(1509,9039931536143424225474),(1510,1026944424662892738),(1511,7084401006900703273116),(1512,1013430876397363357),(1513,123708816728209),(1514,932356186829086879),(1515,1085491219147604166),(1516,106115020226720),(1517,515043509754858294182025461899),(1518,869298094256423064),(1519,76171219020335037466517712),(1520,720663361889640587),(1521,123709555318944),(1522,1013416029701955726),(1523,123709823721632),(1524,139104060383445),(1525,1013397337668722827),(1526,932333094467453067),(1527,1058466322915647686),(1528,1013430326775750810),(1529,76473561115163589048770715),(1530,96217939001479),(1531,134702725243050),(1532,1013430876196315281),(1533,8634067138824709456076),(1534,16926990841650492131688462),(1535,512565815771121345115649622159),(1536,864778000343506977),(1537,986391685037965471),(1538,1085497268139204777),(1539,10551947470165694996502),(1540,869298094524833945),(1541,1292586425275514912),(1542,86446239720617418101612566),(1543,711654513233231905),(1544,76171182140359338062487722),(1545,12765709902292852490266),(1546,29319845736440270149648410),(1547,8412728721890614984864),(1548,900821639964467334),(1549,596758433233301074223644999712),(1550,1139539913509396685),(1551,1139539913509298381),(1552,936862535235395729),(1553,788217356233130129),(1554,986376289995956366),(1555,557138306314228841378277933192),(1556,932333094467485841),(1557,1139516820946157725),(1558,1058466323519676623),(1559,1058448728716075162),(1560,869297543762387097),(1561,873792346357121158),(1562,932332544376094859),(1563,309517654212968340240143351840),(1564,76472970819346635488239769),(1565,114363102478471),(1566,8043753310218397859986),(1567,309514329630138468605683433504),(1568,8892389113150192607367),(1569,1013416031648391321),(1570,130307229155533),(1571,940939013525403965817992208413),(1572,14020088505352482938909),(1573,8080624277616015294599),(1574,12765561280205473407007),(1575,1013428677173059743),(1576,106114683740217),(1577,123709354016928),(1578,869297544366366874),(1579,132506990280809),(1580,53332287078425),(1581,1418702609883824188),(1582,1139544860908806301),(1583,10551893430268634284049),(1584,227),(1585,309521584070576447957808676896),(1586,981886983818403975),(1587,309521584070549411513952870417),(1588,1058448728715944075),(1589,76171182131347190535807123),(1590,76171182131347190535807180),(1591,7158129430352400441490),(1592,309521584070549424159477661725),(1593,87421510377614),(1594,277331515939597768003812868140),(1595,517249969260297448407461202620828797698114),(1596,87971601719431),(1597,170157800778040553344717702170278820536326),(1598,123705729687694),(1599,11806479223652350337056),(1600,269902967976462551764787347462),(1601,123709823819936),(1602,1085473625619144864),(1603,120410079993883),(1604,12765709898993713274909),(1605,1139543212648267957),(1606,1062978719844114637),(1607,1085492869354594504),(1608,3039579),(1609,7084234306634415071249),(1610,9335079443521531822237),(1611,1139516821147566234),(1612,139104060408025),(1613,37781330205425513064038426),(1614,8412728729037172129949),(1615,1085473625686147217),(1616,9335137974920840192145),(1617,68917073725758914401157277),(1618,132506990485703),(1619,1085495067505336465),(1620,720663361889706126),(1621,1085496717980950733),(1622,8412584596254762442891),(1623,1085473625417654417),(1624,1085473625417687185),(1625,12685041810),(1626,842271548018737298),(1627,102815746965650),(1628,1139543212648243401),(1629,15839617226),(1630,846779546028187787),(1631,851283146058317978),(1632,72846193360509894789431449),(1633,76171182131326297667141807),(1634,8892357587952868016288),(1635,9335137998014946812064),(1636,102816485294234),(1637,8412710713539151020189),(1638,2150183021712667094620374800023562),(1639,37782916796576829731733536),(1640,37782916796570231252451357),(1641,1085496717980852429),(1642,8892389116998885998797),(1643,11806479192865622130720),(1644,11806479192865622065184),(1645,1139544860908806325),(1646,103366643843242),(1647,8634058125027579117706),(1648,76473228997194221915807808),(1649,7084346957107501006992),(1650,8892398110452433166478),(1651,869295895300268189),(1652,647222),(1653,1916982),(1654,960671696029296940649682370594),(1655,10551785325735635533849),(1656,8412701700842472407194),(1657,53199119357155448965939336),(1658,96218677100678),(1659,139104395690157),(1660,8892389113699142852747),(1661,932332544577454225),(1662,71032730817082911062605962),(1663,932325396946477102),(1664,68915413320603656676008073),(1665,8265123232005697019962),(1666,1103511116020621519),(1667,8412701696994047139994),(1668,1966134),(1669,1085473624813813926),(1670,139102986346675),(1671,98967590600758),(1672,1687606),(1673,792729753027223687),(1674,1085481321395208337),(1675,64383048328715367900954771),(1676,14020088512500852293692),(1677,1058449279075868826),(1678,1008927827197239452),(1679,11677868086),(1680,896312544523829383),(1681,442415),(1682,1425462),(1683,68917073743778261182726304),(1684,14020088509751536091179),(1685,15772237994),(1686,120960977551507),(1687,72846451628440476129558735),(1688,68915671611061580860604555),(1689,936862535235526815),(1690,995414278193504406),(1691,70730204160225930347012234),(1692,842260551895662646),(1693,8670987648019868237962),(1694,869298643206905910),(1695,1013430876330262673),(1696,70427603630808318149271692),(1697,1139516820744831129),(1698,869291496448458905),(1699,106114214731921),(1700,106115020071065),(1701,106114483200145),(1702,15637733510),(1703,16107552822),(1704,1080970025320456246),(1705,932325396946477110),(1706,869295894964723857),(1707,103366643761299),(1708,544755278406032920444406988938),(1709,869296444452053046),(1710,10551947455322220896270),(1711,711654512695975969),(1712,114363102011527),(1713,76472970792326687394119834),(1714,16443138194),(1715,873804443132616861),(1716,132506923163821),(1717,19647258443765338347929626),(1718,9298023808193931870364),(1719,873796744135131270),(1720,8633913992244431536262),(1721,102816082509963),(1722,7637740263871517638790),(1723,113812541137055),(1724,596754805312387332284288794768),(1725,833262699832230047),(1726,7637785309215586508939),(1727,114363102257291),(1728,11806208973588706598929),(1729,1135039063399309484),(1730,102815075917971),(1731,87421308977176),(1732,68916852324294334302339214),(1733,1085495066498539680),(1734,1058470171944542378),(1735,76473561110659443088392348),(1736,864778549764112448),(1737,1080926589241925649),(1738,986404327542382734),(1739,68917073748277462763585693),(1740,564568668145920500156685615261),(1741,13356040359),(1742,626470506330030859573341421744),(1743,7600896314770914394139),(1744,12987070831177165439005),(1745,1085496717980573866),(1746,554660008826812758685718421535),(1747,11031450212346624032774),(1748,797233348962942992),(1749,98967590600818),(1750,8412584591307564245127),(1751,8412526042313250930856),(1752,788217906391621767),(1753,986376289995923603),(1754,96768768688296),(1755,842269899086995624),(1756,7158183480145401471146),(1757,8892204445222357557421),(1758,810742502202261534),(1759,864790096045736000),(1760,58034896418080613427060769),(1761,9298244509318241452204),(1762,58035339139943329654644769),(1763,986399381686542483),(1764,102816753819818),(1765,101716571013289),(1766,87421443252359),(1767,1139513522142945450),(1768,986391134476787871),(1769,65289410570967669760229511),(1770,1139544860908789941),(1771,139104395583661),(1772,1139539913509036205),(1773,842269349196808334),(1774,1058465773025312906),(1775,8670951612624504479882),(1776,8855328947281171587153),(1777,1135026963334570077),(1778,8264857502583775559738),(1779,132506923172013),(1780,702645111263797276),(1781,72846340947976033335263408),(1782,477896845173195353846318374943),(1783,1139543212648366256),(1784,788215157075591307),(1785,87971601817747),(1786,8301958174457740894356),(1787,788217355763310608),(1788,846779546699251858),(1789,940910600227007776968172994620),(1790,1139542662825058485),(1791,76170628652458287555674268),(1792,435806883542358030672054009992),(1793,76473413397078220452782240),(1794,846779546430947477),(1795,55617118610871343442477204),(1796,71032730812578761746538634),(1797,1058470170803527855),(1798,71031291772860937777823879),(1799,596758131740044754020080148640),(1800,1135028616763613340),(1801,9298172442926029996188),(1802,623994626140594960057253593254),(1803,463043982848657011876903919646),(1804,6457072074813548388382),(1805,8412728724089973784721),(1806,96768768532615),(1807,8892141388779454971934),(1808,76473265980763713637466300),(1809,1085496717980590253),(1810,990912328102027403),(1811,1058466873409249419),(1812,1008923428546789520),(1813,932325396946477086),(1814,8633913992795529773222),(1815,1053944579802652841),(1816,8892141388778314014750),(1817,65289410570967669760229521),(1818,1139516821147680944),(1819,72846193360509896266252482),(1820,1139544862318485692),(1821,8892357580805304238225),(1822,9298140884736309698590),(1823,1058466322915647630),(1824,1013423729169260689),(1825,1085471425857691816),(1826,5829855740962542395422),(1827,326707630253518696933628729457309870325900),(1828,8302021236950171861131),(1829,96768768655499),(1830,941344690761965702),(1831,7121294485151041167390),(1832,1013428676367556761),(1833,8892199937224012447774),(1834,128104850071694),(1835,58639359327890676726710406),(1836,8634058125027780444298),(1837,10551947467966604615705),(1838,52896666536813259746492494),(1839,896308694488260742),(1840,564562320289099202343851950216),(1841,1085473625149415478),(1842,869293696008462390),(1843,8412728729038447386818),(1844,123709621190680),(1845,65288783476248604570755208),(1846,69289822828910869351608530264234631194),(1847,626470506071740400000493387957),(1848,716156463526002742),(1849,1080994218401956011),(1850,837756402579759239),(1851,37783211921949165929889821),(1852,114852565094406981922816029),(1853,752189109372567687),(1854,788215156471586950),(1855,71032804604059206437519502),(1856,869298093988094104),(1857,7600761199081552486428),(1858,72846414644858892733243558),(1859,130305752514731),(1860,9298244509314483323048),(1861,981899631557959818),(1862,129207985979598),(1863,16175112368),(1864,7084252339176946802713),(1865,995415378242396298),(1866,68917073730262514229903520),(1867,720663362090942603),(1868,788217906391654539),(1869,9335137998015013798062),(1870,1139516820946149533),(1871,932341339932188702),(1872,936862533691826311),(1873,37783396492986988307562525),(1874,68915929865478614002499726),(1875,8412584591307564245134),(1876,98967590600824),(1877,117111814414470),(1878,8892389113699277291697),(1879,119310971953354),(1880,8043492070650799120522),(1881,1085473625417834557),(1882,72845492303137862524829848),(1883,8597119600882410184846),(1884,68915893012529460567990440),(1885,72846488553454369823391887),(1886,103366643605651),(1887,8412728729038312980637),(1888,124806650757288),(1889,1135039055613829232),(1890,981870489063325789),(1891,981870489063276637),(1892,68727329415222),(1893,8389566518),(1894,581900130816564151434351984796),(1895,8670843516337842946223),(1896,113813010628689),(1897,990912328102273181),(1898,76471679362586950310699038),(1899,8265010643666361106462),(1900,8670811983992216232071),(1901,139104060145844),(1902,66800641758581733673123996),(1903,66195846802871445708161179),(1904,9298240006267967250602),(1905,13023964332520536506428),(1906,16107421726),(1907,57128423450335020332531856),(1908,1013416030842986649),(1909,11437499272096421175318),(1910,8597119600882410184863),(1911,810742502202212376),(1912,846779546028318867),(1913,1026919682631098536),(1914,927840490828922958),(1915,1916975),(1916,981870484633411611),(1917,86446239585456102966550542),(1918,96768767647783),(1919,1008905284121591904),(1920,47153494062834282639663137),(1921,702645114417979425),(1922,544755279439118145865691332752),(1923,70729023428980979902242951),(1924,711654509138894875),(1925,8707921672962785812686),(1926,1008893188151312417),(1927,564558995374124356240726499467),(1928,98967590600806),(1929,1085495067438088337),(1930,10551803352778528759833),(1931,869298093987979409),(1932,720663361889624199),(1933,1135030266232520905),(1934,873792346222944394),(1935,2398328957001978265617),(1936,1085463728873529489),(1937,869298093786661009),(1938,1013424278857834649),(1939,9335137998013805895825),(1940,792729753027199111),(1941,1013416029702013070),(1942,122408351372412926619615298),(1943,623994626214584608231733461167),(1944,123315045737123898500644930),(1945,1058470171944280203),(1946,846779546430816403),(1947,932347937874485393),(1948,12766061180315008196639),(1949,56825306493165181198278795),(1950,788217906391629969),(1951,1058442681200550027),(1952,932341891634380939),(1953,1058466873409659027),(1954,20771215915288153484462596383238602758),(1955,87421711687819),(1956,1058466322915647623),(1957,117570471193471488694116358),(1958,1085496716705767594),(1959,8671019173767150166217),(1960,1013428677307007121),(1961,68917073725751215135105169),(1962,8412728714190879137937),(1963,18136064199188363872485390),(1964,11437733493362508881970),(1965,117570471175457090184601610),(1966,68917073730263064254103705),(1967,1441249191900184608),(1968,68917073743771113484451993),(1969,936862533222195342),(1970,8855274888140710928435),(1971,626470506071744914045481230512),(1972,128104917229738),(1973,68917073743777711762563266),(1974,12765583798204147130397),(1975,1139543212648267893),(1976,932341340804661275),(1977,8412728728487013326993),(1978,11843327642267988451354),(1979,9335137971074227364009),(1980,869291496448450713),(1981,8892326058356624605360),(1982,1139543212648169648),(1983,1085491220019667089),(1984,1013430876330533009),(1985,123709823778905),(1986,1085495068646301872),(1987,76473450448213247899746464),(1988,581900735574761486513669161099),(1989,15237424986082553323551),(1990,129206173704365),(1991,72845455256526777952116878),(1992,139104060121269),(1993,52177087477166815929506702539014717466),(1994,72846377841457033391915177),(1995,66497856833787026402869393),(1996,79170139054095),(1997,16108044394),(1998,1966314),(1999,15705161842),(2000,1135026960918650973),(2001,65288783413194361027068039),(2002,8892199941622327533721),(2003,96768164479022),(2004,70427898814747242390536340),(2005,14020088509750865256508),(2006,1058448728514478119),(2007,932341341542989959),(2008,131956025942106),(2009,16108044494),(2010,1687599),(2011,1058442131310518414),(2012,564566551271195428713596698780),(2013,1139541010738053167),(2014,1139541008456212510),(2015,16107814959),(2016,1062978719373934731),(2017,9298140877039728304144),(2018,8265136755452319170704),(2019,8855419025868774957083),(2020,716155363141927026),(2021,123314123386407213708361757),(2022,12802450232314786193422),(2023,66196547657538609962229900),(2024,72846488431846734121148561),(2025,1062978719843836077),(2026,20771215915288153484462613428554760226),(2027,981886983952621703),(2028,837719562094108699),(2029,76472675473257231524511897),(2030,1139543212647948381),(2031,8264983604474263158880),(2032,1414190210337841178),(2033,62265546463902608049389646),(2034,702640713217089569),(2035,8154420235271450837128),(2036,6973711525362110013470),(2037,113262583201849),(2038,65289853400915678606860424),(2039,810742502202245148),(2040,1080962878159519856),(2041,8265069192108703334433),(2042,9298244509318241558704),(2043,9298212975316300472413),(2044,41875144472763757057525538908229812372),(2045,8265069192108837552161),(2046,8043618171440365453455),(2047,864778000343957537),(2048,1049464069583937707),(2049,6862891410292029530143),(2050,139104395731117),(2051,9334921798841265389721),(2052,3579078221848289452046),(2053,8043618171433854951451),(2054,1080963428250927248),(2055,129207985717422),(2056,1008893188419747873),(2057,8670956114573656211590),(2058,869297544030847121),(2059,8855301930079440609313),(2060,864774697848676383),(2061,711652310518341665),(2062,711654513232846881),(2063,927825092632322126),(2064,837753100084912186),(2065,869298093786652817),(2066,810742502202146832),(2067,54408008319310178454085665),(2068,1139516820207952017),(2069,954862089062776981),(2070,1134990677303369817),(2071,1134992876058189917),(2072,869293696008462448),(2073,4543737650481146651058823999266847),(2074,7600761203479598972961),(2075,8855139800492855271457),(2076,465519862336850895076083253388),(2077,869295894763380881),(2078,68917073743775511530954897),(2079,1085473625686122641),(2080,9298140900131283918875),(2081,8043483056850581823504),(2082,581900130890490747562029564038),(2083,932333094467510411),(2084,435805674616520401644369838214),(2085,76473450407667105881620661),(2086,67705712670180088998838368),(2087,8043618171438351753274),(2088,16107651130),(2089,9297870667660967288857),(2090,8855148809893817745441),(2091,68917073689727917956006041),(2092,1139534415279661201),(2093,981870487519322139),(2094,1139534415481405600),(2095,1966286),(2096,933995),(2097,1917042),(2098,16913350780),(2099,15034073184),(2100,16913121404),(2101,8117553791810533376114),(2102,131953476337832),(2103,4564077006535383658608659358941318),(2104,15704997946),(2105,15704752156),(2106,15705260122),(2107,8264843959342521901081),(2108,981853445089402973),(2109,130872714015405558066536474),(2110,71335294263840300300902575),(2111,869295894897729693),(2112,11585118260681968443421),(2113,76472970819351583290286225),(2114,1917134),(2115,1139534415279677597),(2116,15033311328),(2117,16107962464),(2118,869290946692645017),(2119,981871590654828571),(2120,1139516820207960209),(2121,15839289450),(2122,1966200),(2123,864778000075071521),(2124,7084198295981418356761),(2125,9298240006266692165771),(2126,80273610948721),(2127,131951194357894),(2128,58035339135439730027274273),(2129,1008911879848984609),(2130,55616380669045303061651592),(2131,56825306493165181198278796),(2132,1139531116342124698),(2133,864777996719628321),(2134,58034269170230913495998497),(2135,9335137998014477091020),(2136,62871558931738411075223692),(2137,1139532216457429020),(2138,15705047104),(2139,515036255314420323076102357008),(2140,128652659474566),(2141,8892384605701536342214),(2142,76473450448203351556948162),(2143,37783211921949166131413024),(2144,13825949754),(2145,7416487435122425118868),(2146,1135035759427330109),(2147,1589803657770385434),(2148,15704768542),(2149,9335115471766177423515),(2150,1008889889078911009),(2151,1085496716705276043),(2152,47153494035810483368894497),(2153,864776900026572833),(2154,1031429878388105249),(2155,1013397337870090382),(2156,160950341171325651746038169617),(2157,936862535571259531),(2158,13960339651),(2159,120960977428627),(2160,76472970819353783857455298),(2161,11585253399457786454071),(2162,8892357570357997478059),(2163,76472970819354332942098626),(2164,702645114417717281),(2165,10551749296938616569873),(2166,76473229073770815791104194),(2167,123709555343393),(2168,9298023790048297885727),(2169,8892384605702140330191),(2170,309521584070553915114117136413),(2171,8634062628074497925258),(2172,972892981723054215),(2173,44131105699797613446176793),(2174,869291496448516256),(2175,70729503089362892556976266),(2176,68010047292624768894943367),(2177,1013430876934234265),(2178,123709823377561),(2179,1013430876934512799),(2180,8855279415932480438384),(2181,76472970819346636159336608),(2182,842269347116310662),(2183,76169447916700388346265752),(2184,113810125045895),(2185,76171182131347188388061326),(2186,113810192195719),(2187,534854175943384603354314457224),(2188,76473450479738995181469900),(2189,1058470171273437386),(2190,7121276475151249309848),(2191,131957100494927),(2192,12765561280206010277919),(2193,8634085138376321482785),(2194,58639802126322834567553158),(2195,102815008792729),(2196,4612095886679368613917),(2197,878307482668359705),(2198,12482723887),(2199,113263121064073),(2200,13825998912),(2201,14631419994),(2202,6973707025061889966239),(2203,70428083376767420421308561),(2204,1013428676904624273),(2205,123708548259985),(2206,1292566082363932698),(2207,1008911880251736097),(2208,128657894522976),(2209,1085463728604979342),(2210,16926990787607296603275286),(2211,7084401006900166336668),(2212,3894655970672827581642032573849633),(2213,44131105699797611298676765),(2214,67706967188404633487999009),(2215,869298093920854161),(2216,1441235448004739104),(2217,596754805902741688888528666657),(2218,123709018079385),(2219,7158178969948368552070),(2220,792340264944765192415425789984),(2221,8154303151577884762267),(2222,792349332072929274772731658272),(2223,1013428676904345745),(2224,72846082639478968474411041),(2225,8855446047466539458593),(2226,1008893182312103969),(2227,9335137998013269033148),(2228,66800567845489255233298568),(2229,138554170261628),(2230,132506520657966),(2231,27808651491857247890653213),(2232,837755300987322429),(2233,986395533261389980),(2234,11621863147636018077725),(2235,2398324453952576544793),(2236,72846082662024456953004192),(2237,5132014190835235914860768030523532),(2238,10551803340134145040398),(2239,344405802942299363384357241212484979900556),(2240,792352656692724705340707766304),(2241,7600761162795520892959),(2242,716156463526002802),(2243,1085497266461343889),(2244,1058466323049865370),(2245,62870636662092568835793031),(2246,564558995558641340972977619097),(2247,13825359985),(2248,8892357587951122882713),(2249,12987070831177367224352),(2250,134703060820136),(2251,65287897906425678936473735),(2252,66496823744058005826723980),(2253,995394484165582994),(2254,873804443132747949),(2255,76472970819346635487961241),(2256,14161445043),(2257,12987016787981905428497),(2258,9335079445720152088721),(2259,12765583798203610013722),(2260,1139540460647653546),(2261,9335137998015013806255),(2262,579426366358263278831215566986),(2263,940939006552453628518105317402),(2264,626470506366924347722572554434),(2265,8412584595705812050080),(2266,72846451628437176721842330),(2267,596758130965101285262978441243),(2268,72846451511258914081914906),(2270,7674777888649570017451),(2271,76473450479728548679901355),(2272,4888642608867918032274873255378970),(2273,8892321554207173509174)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577808,get4 s2577808 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577808 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23228ddcbcd175d 0x56c72b51c58d3e 0x1f244398a51158a 0x23bc26391c50622) (w 0x15a72bc8fb09ee 0x2b146cd8569056e 0x29445ea8159065a 0xd5c3b9831109ee)) (q (w 0x78c0f0858294a3 0x1b5c22c845300ae 0x161c6cd8289056e 0x7861ab8511065a) (w 0x84c1fc913d03fd 0x470a36bc45908a6 0x1b8450785c70b32 0x1cc43f789eb0dd2))) (q (q (w 0x20ac10e81ff0e5e 0x201436b83bb1ab6 0x21cc0f08097017e 0x1dcc44b855514a2) (w 0x23ac48283571d96 0xb2c23f86730cee 0x19c444986692372 0x334c48188ef11f2)) (q (w 0xf746308cf91c46 0x15a40e9911483c3 0x173c482884f0df2 0x171c5d788f51826) (w 0x1dbc3d185b1141e 0x23cc3338f9310e6 0x130c72b91c10f92 0x2b120f0c1e10966)))) (q (q (q (w 0x6148db887311ce 0x7866308cf903c2 0x56c0ac8d73112d 0x2b1236bcd39158a) (w 0x152c5e047c982b6 0x19f4333867713a6 0x316457689050df2 0x8f447a88eb1056)) (q (w 0x754120823f03a6 0x1447981c70486 0x83c10987c9000e 0xcb41988faf02b6) (w 0x19f60668a1111d2 0x33433e848b16c9 0x18145da8ee08cfb 0x36b45878bf718c2))) (q (q (w 0x71c16e8b7706ae 0x23e4120824f0496 0x16c2473c007000a 0x18543d58a5194ca) (w 0x84c0c288f50b9e 0x144447985130966 0x1f240d1884f16ca 0x83c33e80391a66)) (q (w 0x3372576c0cd02b6 0x14c41b7828d1726 0xb745bb80f715da 0x144425d88e70546) (w 0x19f401c8d3316ca 0x3343e4815b041e 0x121c57c890491cf 0x1a4453288ff1826))))) (q (q (q (q (w 0x20ac62c86170f56 0x90c0e9823d11ea 0x144c47988e7038e 0x14446998b650966) (w 0x23e433e803911f6 0x1f240c28007000a 0x3340ad820f0426 0x122c69b467d99d6)) (q (w 0x2bb60668cf491cf 0x43fc03c858f1869 0x19f436b80cd15da 0x2d3414382a695db) (w 0x144403e8c3585ce 0x19f436b80cd15da 0x2bb633e80cd19ea 0x1b5c47481e11a11))) (q (q (w 0x43620f0c67d15da 0x564562467d87fe 0x2bb60c691a68daf 0x33d20f0c1e11a21) (w 0x29cc5e64cf98596 0x13bc0f74d379f0e 0x1bca69ccd590c4e 0x3bc8bd46f38cee)) (q (w 0x14f45dd40ef809a 0x395e33b8ac29b5b 0x3b2e28e851f1555 0x1434287849f0c5d) (w 0x26047e385b0893f 0x1cbc56685c70bce 0x3ebe2d090ec9f27 0x2c9a725c2bd1c95)))) (q (q (q (w 0xf1c48350d98802 0x168c7a850ed923e 0x3ee420b8c42a1ff 0x26040cb891aa27b) (w 0x406680c892aa2f7 0x31a663482e11969 0x32d618586f10d15 0xf828d3c6971319)) (q (w 0x34a63b587ef1a52 0x2bf28d3d1a7131d 0x1cd2342c2870d0a 0x335a8dbc3bb08a6) (w 0x1112548ceeb1522 0xaac15783b307be 0x2a7c6828b7a87bf 0x2528dcc52d1006))) (q (q (w 0x40408191c180da 0x3e262618f88a387 0x418c3488b6f1385 0x2d8a8e2c9b518c2) (w 0xa346e751c798c2 0x38ce1288e329b9f 0x28e22a2cb510a89 0x2f9a5a8cf7d0582)) (q (w 0x2cc48d951c98486 0x109c1f982411d3a 0x31845b751cb8346 0xf140a48af2a39b) (w 0x2d446718f7ca39f 0x129c57c51d1a39a 0x23ca8eacf7d23a7 0x26bc60451d78292)))))) (q (q (q (q (q (w 0xf1410f8522935f 0x5f42568bbea3b3 0x1dc59b44ad82f2 0x2efe0d381ec966f) (w 0x476e2d385a911b9 0x45a8eec213041d 0x974081411781ee 0x3dee4e88f7aa3bf)) (q (w 0x424a3f5c34d0fd5 0x2b6c85c86970cee 0x88441e50938f16 0x40628f0c887131a) (w 0x20e44409019843e 0x297c7d551e3a12e 0x38f44404a5f888e 0x479e86a898aa3cb))) (q (q (w 0x47a610980f91445 0x19aa426c84d11ad 0x91c22c48d785ba 0x47b612e883ca3d7) (w 0x14cc4b4893f08fd 0x437449f51ef8a7e 0x47ce1aa8458a3e3 0x47c107426384c6)) (q (w 0x1aea8fac0cd149a 0x1acc1b751f78c62 0xd542218a4ca3f3 0x3b728fdcd770496) (w 0xd0c64b8d0d03aa 0x138c2874edd883a 0x92c46d51fd8a22 0x189c5d08a7e91b7)))) (q (q (q (w 0x14c44598a7920ba 0x448435f8faa9743 0x2b343f783e32243 0x28840cb872f0ed6) (w 0xfac76f51ff8b9a 0x34366868384a403 0x23526f5cf951bd5 0x2f3471b45ef8bde)) (q (w 0x373c34448d58bce 0x10946d546899ce6 0x11d42a98d629ce7 0x1894870905c9f2b) (w 0xc0631e8300a0bb 0x1142870d0a9227d 0x2022901c36107ae 0x1ff44298877042e))) (q (q (w 0x447e27b911e8ffb 0x406266ac47919a9 0xb646d1501982be 0x47be29c91ee9b47) (w 0x110a901c25d2405 0x17f45e844438022 0x28ae11f8a2aa40b 0x424a903c23d1569)) (q (w 0x2b7c2de50938016 0x26be20d89ae8b7b 0x28f256fc25f21fd 0x87c8e750ff974e) (w 0x392e15b8e4aa39f 0x3e527bdce8f1ef5 0x22cc5ef4f9588fa 0x48264598bc897bf))))) (q (q (q (q (w 0x2a12710caaf1c41 0x14c46974a8588c6 0xe5610983949a5f 0x45a2097c403025d) (w 0x11cc6475169847a 0x3a961498ea4991f 0x2762666c26f1999 0x1a2434349d98432)) (q (w 0x12c623a84b08d0f 0xce2344c5351fa1 0xe9c2ab4fd182aa 0x45622f8114874f) (w 0x34c22abc23f11c5 0x11d42a248e3836a 0x31a60068c688a8b 0x158a128c25122fd))) (q (q (w 0x2f428645638c6e 0x27841004d318a66 0x424e008909293c3 0x323a097c3bf025d) (w 0x447c443bf88f6 0x11be23790bc991f 0xe9a258c5410961 0x30447143a788e2)) (q (w 0x151623c854488e3 0x2233dc2dd0cf5 0x3ca2471c3d707aa 0x69458c4f298196) (w 0x3e2655482a49633 0x5ea5becb7d10e5 0x46ca85ec08d13e6 0x27d28bfcd4904a6)))) (q (q (q (w 0x1a04286520b8796 0x96c312468193a6 0x23562a988d4a41b 0x40e2907c18507c9) (w 0x22ac428503980da 0x16ac2e385df0b86 0x407483b88389157 0x4846770832aa0ef)) (q (w 0x3c2c35c90010d69 0x20da800c0810cf2 0x1dc448251d7a3ae 0x484e4cb89cd108e) (w 0x20b27fccff903e1 0x94c54d4b5796ae 0x485e16a8db4a42b 0x3bee77d900b03fd))) (q (q (w 0x4512805c0730391 0x3406851458292 0x2df44475219800e 0x43b687688e896fb) (w 0x23fc49a83c71389 0x48768009118a437 0x222c3ff83cb13ed 0x221c439888f104a)) (q (w 0xf1c66b49f79102 0x302e60581fea43f 0x2dd2852c1512149 0x17344ba522193e6) (w 0x48962d28052a447 0xcb2913c1510255 0x104c4905229854e 0x271a915cae710a2))))))) (q (q (q (q (q (q (w 0x258a3c9c8470f26 0xd4c3f55223a446 0x25cc34e89b68fd7 0x2ffe5ff832ea45b) (w 0x48be7868d492021 0xca261bc401186d 0x196c5e482c10cce 0x1ef2160c6310942)) (q (w 0xbe43e143298e8a 0x1d1634f82a485f3 0x19c23dec4bb1c16 0x3d425e4c6690602) (w 0x384c2998d311d2a 0x187630e92089d2b 0x48c60db81b3113d 0x102c16590c70c29))) (q (q (w 0x29dc49d832f1256 0x2e0c28980390b8e 0x38fc5b28a0913a6 0x249410990b50986) (w 0x241c0c280cd125e 0x1f240d288530372 0xdc5b28b4c93a7 0x6e44e98b5f006a)) (q (w 0x227a4e9c0cd0f92 0x274e06689d3178e 0x3346ca87c9113d 0x312c4e947c993a6) (w 0x274e0669231036e 0x274c3e484c51b11 0x1f26066892f124a 0x47d446c815b113d)))) (q (q (q (w 0x227a46cc0cd041e 0x47d446c80371cfa 0x2366066820f041a 0x274e49a86911261) (w 0x28440d880391cb9 0x271c34889b8978f 0x10041bc89ca9897 0x3ab26cac3e507ce)) (q (w 0x3b1c4e54e5d8a02 0x15dc4e888d29cfb 0x24ac117881291a7 0x249a763d0d310ba) (w 0x83a863c9350a32 0x434e1098153004e 0x48ce109908d1445 0xf8403482e91999))) (q (q (w 0x123c179523587c6 0x200c86d889285e7 0x48cc78650db890a 0xd2c1a88dbca467) (w 0x10742138ffea46f 0xfc42c0902aa473 0x69c70b502b83e2 0x3ffc2fe8c5d2056)) (q (w 0x84c91c87d923c6 0x22148d2502ba46e 0x18044f9523b90f6 0x4d475e8af502f6) (w 0x385c43d8427110a 0x48ec0259237227e 0x40ac80382132056 0xc9a815c287246e))))) (q (q (q (q (w 0xb1470a8ae11432 0xa1c188923b856e 0x44fc02590a507ba 0x40ac70b8213211a) (w 0x16d40f8523da46e 0xcb40d38135056e 0x40443d88851c2e 0xa1c70092370096)) (q (w 0x48dc70b800d0096 0x16d405f8ae48b6b 0x16d691b887b1d9e 0x22142da8f550879) (w 0x48f4846828710f6 0x305a2dad02b0426 0x106c80e4ae59c36 0x36f270bc88123c6))) (q (q (w 0x10641aa82632476 0x40ae1ee8311082e 0x43245bb80bf15c5 0x28fa91dc41f246e) (w 0x48ec7ff4a3f89ba 0x385e91c8e172056 0x432476783591dc9 0x36f270bce1710f6)) (q (w 0x423422b84170832 0x44ec317502b86aa 0x39067208f511ee6 0x44fc43d888515c6) (w 0x40ae1098e172056 0x16d670b82890b69 0x3b3c1ac8c611dc1 0xf7443d83111432)))) (q (q (q (w 0x16d48158fe92192 0x2efe09a8bbea473 0x1e240bc80351db1 0xc4450c8d571b92) (w 0xd640778ae107ba 0x3fa465e887b110a 0x3b3c57040ef8276 0x3c747194a1990f6)) (q (w 0x21ec4428c951ef6 0x38ec8c54ed98276 0x317457a86d30f12 0x3bc50c8db91db2) (w 0x32f443d88850276 0x11467940ef9fd2 0x36f47788789016e 0x48e465e80ef246e))) (q (q (w 0x385c2da902b1fd2 0x150c2a240ef8426 0x2f9c5e545459c36 0x15122dac5fd20b2) (w 0x2f4c60b8bcd0a66 0x28665348b988a8b 0x394a534c3791d45 0x98422c8455082e)) (q (w 0xeec5be83cb104a 0x2cca57ac88f10e6 0x1aec35c86490ce6 0x33ce33992089667) (w 0x2ccc6dcc3570e89 0x221c44885c70c3e 0x21ec53f8b41111e 0x2b8a30fc88d110a)))))) (q (q (q (q (q (w 0x2f641ed82c51f0a 0x221c30f8db908b2 0x21cc44788250796 0x21dc7ff8e768c3f) (w 0x1a444454e179092 0xf2c70b861f1db3 0x224464e85c7104a 0x29fc5a0888f110e)) (q (w 0x21cc446888510f6 0x310c72984568c3f 0x3ba46de4e1784c2 0x321470b84171ca6) (w 0x29245714e1784c2 0x31c473b85930426 0x222c57a8e1710ee 0x29a443a861f0d22))) (q (q (w 0x2eec43f85c710e6 0x221c64e88491122 0x21ec53f8b41111e 0x266a30fc88d110a) (w 0x29fc4d18af58d22 0x31c656d85f90bea 0x14ac4ea80bf159d 0x439a70bd05f18e2)) (q (w 0x3fa623185311166 0x40ae82f848518e1 0x3a348d84fe99fd2 0x40ac7f490850cee) (w 0x20d2746c5e708c6 0x42bc8424fe98d3a 0x33da815c5e70bf2 0x34cc12783690606)))) (q (q (q (w 0x42be2988b511efa 0x221c0c58fcd0b61 0x47327e6c97d10c2 0x3f3434f82a50646) (w 0x2e841098689215e 0x19dc259809714fe 0x143c45991f11efa 0x13dc29888a317ae)) (q (w 0x17e42fe85c72056 0x3572344ce8d0bce 0x21944c0888b1f26 0x17f42e38fcd0d22) (w 0x12cc4ea8d330bce 0x14ac28780970a12 0x1a2482f8e8d18e2 0x84c53e8c0e8a13))) (q (q (w 0x11dc2958d330a12 0x2b6c4ea8c711c2e 0x17f4746868920be 0x1a268a587a88a13) (w 0x2c008801510f6 0x29f642b8ae49167 0x2462572c00519bd 0x26fa638c91b0d1e)) (q (w 0x2db649988fd16da 0x5ea70bc6d90de9 0x2142746c1810742 0x29fa784c18b1e12) (w 0x243a7c9c925125e 0x40277ccef91e12 0x13c8e14f09a382 0x864492404f86c2))))) (q (q (q (q (w 0x31445cc4fcd90ae 0x1d8c397876b1dd6 0x10c45ee4c518e62 0x23ac1118804a057) (w 0x3f667ec88f2a15f 0x439e445821910c9 0x2f328a5c26108d9 0xe8c6ea4cd599aa)) (q (w 0x11a423286709bab 0x47068c091b185ba 0x1f828e1cf690d75 0x40023f0cbcd0b0e) (w 0x8cc41750019956 0x21728e6c8231072 0xe457252378456 0x2b96066832f19ea))) (q (q (w 0x11fa91cc5ef1195 0x241a252cc2d094a 0xedc616c0971f5a 0x1cdc3b38a31180e) (w 0x185c35586e2980f 0x238460387b50fce 0xa94417893911d6 0x338449d4fad8d2a)) (q (w 0x464c3718fad0a26 0x301c3da87e70c2e 0x406447089390b32 0x20bc47581490c1e) (w 0x8c031819c980f 0x7f408483b71dd6 0x1cdc39187671462 0x1b2c6d086e10fce)))) (q (q (q (w 0x185c2898a391276 0x40642cc889d1246 0x30b2084c1490c1e 0x1d9c51883b71dd6) (w 0x33fa0cec1490e6e 0x130c71f88091a5a 0x42449a90c7143a 0x1b8c28985c70c92)) (q (w 0x1ed43f386170c26 0xc446038929033a 0x238447589390b32 0x426417860f2032) (w 0x24ec51c86ab1269 0x1dc437186cb0c92 0x67628985990fce 0x294355c4930ac1))) (q (q (w 0x59c0b283b70046 0x1c8c3b38a3103fa 0x184c26b819d0e6e 0x2274491892d0c2e) (w 0x52430790190b32 0x28c418f83b6814b 0x2943da87370ece 0x20bc0a48109054a)) (q (w 0x29647088eb1272 0x3aec084c3230549 0xf920cec6670d3e 0x32745e84a1d98b6) (w 0x36c40a78c3297a3 0x301e6118f3d1e42 0xda67be8b5106d1 0x4462616d13b1775)))))))) (q (q (q (q (q (q (q (w 0x2eea619c677191a 0x227a62dccc508da 0x24c2646c20b033e 0x88c4454ce18d3e) (w 0x21ca67fc9351036 0x46446494da1a15e 0x324e49789251012 0x1fec40688152321)) (q (w 0x324e649821f0446 0x2c6a7d6ca0107cd 0x54c10450198342 0xe940f950af816a) (w 0x4fe0068085027e 0x30960d28f191849 0x5ea78cc1970b65 0x104c430456f8ade))) (q (q (w 0x12ac52450c79372 0x2642255c6570cb6 0x195e34a888b044e 0x30ee27584e51875) (w 0x42ea5a3c02f168d 0x13c40f951199006 0x15ba0f9c091061e 0x131c5e2456f8aea)) (q (w 0x48c08f9188978b 0x14062910c8247 0x13ac27886bca21b 0x227c10c87a8a477) (w 0x30bc6b68d1aa47b 0xac15c82a6a47f 0x490e3488860a483 0x1892608cc110cd5)))) (q (q (q (w 0x333a7aec6271eba 0x1eca667c6a90d5e 0x822922c15b02b2 0x5a923c1a1015e) (w 0x5640ad8d87046e 0x492e16583e6a493 0x3a5a923c23f248d 0x10b4009524d8482)) (q (w 0x113475c524f8852 0x8441208c64a4a3 0x37ca929c15b041e 0x43f415352558482) (w 0xd5405d824b065a 0x318490850fd800e 0x484616e8b7706ae 0x27292bc599137d))) (q (q (w 0xd5c797403d807a 0x36de1438db6813b 0x3e946d74f2f9b86 0x115a7d2ce8f24a2) (w 0xb4c7b4518da31a 0x263a92cc6e51e5e 0x16c4289865f0c2a 0x41cc339818b0d72)) (q (w 0x2b343f787ab0dde 0x1b94585872f13ae 0x3574839525b8b56 0x25c1fc8ed724b6) (w 0x3e941628e55158e 0x84c123825324b2 0x1b947978e8f231a 0xb145888e88a4b3))))) (q (q (q (q (w 0x3cbc133841b158e 0x421292cc6e524b2 0x3cbc92c8afb235a 0x36ba57dc6e50b56) (w 0x11645ec8c85058a 0xb147444c859d1e 0x97458886e51e5e 0x1b947978c8515f6)) (q (w 0x395405f9084a35b 0x2bec8d68ac724a2 0x3a3c3728f2f190a 0x151612c854495f7) (w 0x36b66628dad182d 0x2f02797c075196d 0x26d28d6c4c30a62 0x3b8466152518d3a))) (q (q (w 0x1e32661c2dd1822 0x31e292cc0c70182 0xafc22c525b8496 0x497e1d081eca4bb) (w 0x494a930c41b207d 0x69458d52638192 0xc246a086bca4cb 0x323c67e43098616)) (q (w 0x130c7a4906a99fb 0x295e52b89c89a83 0x499e26188931775 0x60a8bcd1790c4d) (w 0xc0c37c526983ce 0xda633b8f7d06d2 0x46222b5d1850ad5 0x38343c6526b8ab2)))) (q (q (q (w 0x15e468d81b124b2 0xb7c0028cf49c1b 0x2e744e1526d8182 0x337476e8e02a4df) (w 0x15aa938c2dd1c16 0x15e411e8db11d32 0xcb48a18d788ad7 0x450e6b985789af3)) (q (w 0x2bea939c447126d 0xd644e14afb86ae 0xd40178a10a4eb 0x35bc08f8c2ea4ef) (w 0x15e493b89590f1a 0x49dc8e3914324ef 0x29ac8be5143a0c6 0x177c30a4a6ba102))) (q (q (w 0x358485b82a6a103 0x35c4f38535012a 0xcac16a82df065a 0x3a1c57e50b78af2) (w 0x9a28e3c2a70ee6 0x395415b80571f0a 0xcb478a90b7238e 0x25c434889c320c6)) (q (w 0x1dbc38689b50d3a 0x15e419582cb07ca 0x24744e5840b0312 0x3c56480888d10ce) (w 0x29944c18e7d1e71 0x14c43bb8e3f0a1a 0xd6449b8269088e 0x418c34889c306ae)))))) (q (q (q (q (q (w 0x15e44da869d12e2 0x223410983310816 0x247478a89cb10ce 0x32c062906a9e2b) (w 0x39f44de89710986 0x39b434786930b8e 0x113c22689c31b56 0x24dc1ab834f0692)) (q (w 0x84c2bc8331088e 0x113e4e588670816 0x264c093852b19e1 0x177c5048d410986) (w 0x272c4d385c71cfa 0xfc4214e6d90ce 0x1aa41308ccd01ba 0x264c176805f0d4e))) (q (q (w 0x39b48d181d10dde 0xc444d2868f137a 0x219c4e582130af2 0x19d43a787c6807f) (w 0x17c0418661059e 0x19860e886ef05da 0x19d63308e6d20c5 0x31440e878d007e)) (q (w 0x1fbc3938311017e 0xc43d587330e2a 0x275c3bb844f064e 0x1cbc3b583e50596) (w 0x15e48be840b0312 0x25c535890106e6 0xfe10989cb10ce 0xfc1b9d25112e1)))) (q (q (q (w 0x164068403f911a 0x1a641a382cf01ae 0x15e418889710d26 0xd1433a405985d2) (w 0x2fc062881d0f1a 0x1cec3a5875500b2 0x1114174838b055e 0xc401f8937088e)) (q (w 0xf94165844f064e 0x1c9c3b587ef0eee 0x45f4535872f13ae 0x22340c48f15012e) (w 0x15e418889a5117a 0x2474433840b0426 0x46b4831403f9396 0x272c73e85df1326))) (q (q (w 0x198202cc57910ce 0x111c3bc87270fde 0xc44165832b0662 0x20c83087c281af) (w 0x1fb40e883910dde 0xcf41a087290eee 0xf9433e876f0ed2 0x15e420588bd01ae)) (q (w 0x210c52b899281af 0x418a122c245049a 0x6140c689831cfe 0x164122881d01ae) (w 0x102c1098959134e 0x3344e5891d10ce 0x35e4e18579007e 0xf946a68185176d))))) (q (q (q (q (w 0x1ed4339870f0d6e 0x916205861519a2 0x91428991f70a1d 0xcb44c982cb00b2) (w 0x24dc1ab824f0656 0x272c109891d01ae 0xfc2bc80cd10ce 0x353435e403f9386)) (q (w 0xcac1968e870072 0x49ca02cc50d0a1e 0x260a06bc33106ae 0x269c0c2818d1cfe) (w 0x20c3ca424592b2 0xf942d882ed00be 0x1c9c3b58acd03a2 0xdcc5ce803e80bf))) (q (q (w 0xb3c0878da6807f 0x20e1f283e31fc2 0xbb67eb84c31975 0xd160d481ad0f19) (w 0x47121a3c2dd17ed 0xa1c21b843d05ba 0xe2e0e985790512 0x22fa227c4211ce5)) (q (w 0x25c426189831cfa 0x19cc4da89cb0d3a 0x318470584b311ae 0x74c1fc81850af2) (w 0x2dea1c5c38b089e 0x75437c46759ece 0x1b9c309467d83a6 0x96c4c987710b32)))) (q (q (q (w 0xeac22b89c91086 0x24dc4338ac71202 0xf941fc84010816 0x275c3b589eb0f56) (w 0xeae2bc872f0e62 0xfa353c2611eb9 0x349c31246a984b6 0x2232373c959134e)) (q (w 0x15e404b80cd03fe 0x127e24f86288e77 0x1cec24f853124dd 0x1aa4373c9a70dce) (w 0x1dbc38686e507ba 0x305a3a7c37307ca 0x3c1464e87558a56 0x36ac1d0918f1bea))) (q (q (w 0xd241ab834f1386 0x115c22a87d910ce 0x1aa43a783f90816 0xf742bc8959134e) (w 0x51459c474f8dca 0xf3419e80210132 0x210c40e81ff03fa 0x90c12a8259111a)) (q (w 0x26944ab88bd007e 0x1b9c1b9414587ba 0x1ddc22282af028a 0xf943b787690e1a) (w 0x1d3c49b8c9b0802 0x2c3417641458dca 0x170c6a0878d034a 0x260c2618e271a5a))))))) (q (q (q (q (q (q (w 0xbb637285c70b9a 0x15e419ec35724dd 0xa1c17f8db4879b 0xfc22b8bd90876) (w 0xb54831403f8af2 0x15e41438db50dcf 0x22348a288428e9f 0x2b1c4f2917f0776)) (q (w 0x1e564808579134e 0x94c4468cef1085 0x36ac15b84590482 0xcac14a87950852) (w 0x1d3c1d5873b065a 0xdcc37283dd007e 0xfe1e689010af2 0x26d401f86911385))) (q (q (w 0x219c16a82ec807f 0x333c34785df137a 0x15e2176c5791386 0xe41a243ab8dce) (w 0x269c8318e7f16ca 0x197c3e1434592b2 0x185437784d105ea 0xabc60985cd0722)) (q (w 0x144c8404391888a 0x418c1a28e3f10ce 0xbb435183911306 0x1fb439d832d0656) (w 0x1c343d187b10eee 0xcc41f2876f0ed2 0xfc49b8c9b0802 0x22f40a2899306e6)))) (q (q (q (w 0x418a01fc3dd0af2 0x3f7430a42ed9efa 0x3df415d85131b56 0xcac1d590631bde) (w 0x15e41b9873b065a 0x15e21a2c7b10e1a 0x14c402c40d781ae 0xd144c983730e76)) (q (w 0x1da4386877701ae 0x272c1ee83e50ede 0x418a02cc579007e 0xd164d3852d15f2) (w 0xbb41a291d31f3d 0x1bea176c3f9134e 0x14b44018c950da6 0x25644d386b306e6))) (q (q (w 0x15e41a9834d1b56 0xe466459062868b 0x325465291bd2389 0xdcc4ac89a70722) (w 0x15e41a9834d1b56 0xe4433b90628723 0xd5c49b8aeb068a 0x15e402c83f905da)) (q (w 0xfe01f89cb07ba 0x38b202cce210d71 0x49ba15dc2870576 0xb4c6e742ed807e) (w 0x36a41ab8d928757 0x24721e6c579126e 0x15e416582dd028a 0x1b9e1ab91ea828b))))) (q (q (q (q (w 0x337a37dc4011395 0xbb203ec51100fa 0x335c48e473b832e 0xa42bc89592302) (w 0x94c846474f878e 0xf0e1e189008f2b 0x15e428d851924e9 0x32c288451989ee)) (q (w 0x19c228dc4c30916 0x111a3e3cbd5167a 0x1eac30a83cd15d6 0x173c3d28a650f02) (w 0x12cc261898315da 0xcc401485790f8e 0x272a1e6c1cb07ba 0x29b42e385df1916))) (q (q (w 0xd4c1a689371b56 0x146434989c306ae 0xcc42bc83cd12e2 0x1e7460943cda0c6) (w 0x47144e5479d99b2 0x24da3cec0290f3a 0x130c4c1879d067a 0xcc42bc87c70966)) (q (w 0xa417682cb20c6 0x10cc1a28390867b 0xd4c1a68dab0cee 0x2b7430b43458af2) (w 0x272c66c877f0f62 0x270c1ab8937068a 0xcf44b885190d26 0x219c2b5884320c6)))) (q (q (q (w 0x15e417682cb079a 0x346a19ec3310052 0x3e8a1c8c41f0346 0x9ac44a8a110b26) (w 0xe6c4e5878d24b2 0xfbc71c8d571c1a 0x24dc8a18ac10c1e 0x219c16e8dc9068e)) (q (w 0x83a3cec5790722 0x48fc0d8838b24b2 0x36ac1c8879d089e 0xd5c1a9834d06b2) (w 0x49bc8a183310af2 0x1047a2438ba0c6 0x36c06e861500ba 0x1dfc38a87b1007a))) (q (q (w 0x210c4e58cd90efa 0xd5c2b58345126e 0xf3440e89c310ce 0xc8c07485190d26) (w 0x8441058971012e 0x22f40828159158a 0xa42bc89a512ae 0x247419e81850662)) (q (w 0x219a01ed0630716 0x46142b582df079a 0xf492c821120c6 0xe2c48e833d030a) (w 0x2fd43c640418af2 0x24dc54982951566 0x91448088670482 0x104421925112e2)))))) (q (q (q (q (q (w 0x4964108820d0286 0xcf40c29063007a 0x15e4198838b123a 0x38747e4403d8052) (w 0x15e401e8aa905be 0xa40c282ec8083 0x2aa416e891d0596 0x104562405d8af2)) (q (w 0xf601e857900ba 0x418a020ceb70d75 0x260a01ec373007a 0xcac73f82cb0e76) (w 0xa42bc8959134e 0x25c4831803d111a 0x2cfa02ec9b50d3a 0x2ddc70580311a9a))) (q (q (w 0x140c8e14031957a 0x2a944c140e9833a 0xb2c176819d832e 0x3aec33b80e90ce2) (w 0x269c018891d00ba 0xf444680290af2 0x270c34e897118c2 0x17683189b50d22)) (q (w 0xb2c19580e90ce1 0x15e4018891d007e 0x318402e81850052 0x25c434889c320c6) (w 0xaca01fc9b50d3a 0x159426f82f7092e 0x302c06d80dd0c2a 0x275c3d587330e2a)))) (q (q (q (w 0xf0c7ea405d83fe 0x22f42e38c8b1396 0xd4c6d589a512ae 0xd5c49b8449069a) (w 0x147c01480d70662 0xfc2bc8359103a 0x24dc1e1844881b7 0xcc4014857906ae)) (q (w 0x1b6c37440e9807e 0x9164d289570726 0x19dc37a834715d5 0x9144e582b3868a) (w 0x36c30980e905f2 0xfe402e851f0a3a 0x1ddc3d580d70892 0x7fc39789d70fde))) (q (q (w 0xa44d28957117a 0x1974198803d111a 0x20741ab89370d46 0xd4c6d5838906b2) (w 0x17601f8579069a 0x36ac1ab82b3126d 0xfc2bc834d06a6 0xe467240db87f2)) (q (w 0x28443c68c610cd6 0xb7468d8cbd034e 0x3364209891d10ce 0x35c1fc80db1396) (w 0xd5c49b83310052 0x35e4b8803f0af2 0x4ec508924102fd 0x104c2008867123a))))) (q (q (q (q (w 0x210c0a183bb0af2 0x5fc015878c81d3 0x107c09d8cbd1aae 0x4b40be42458af2) (w 0x9a42ef812d839e 0xf4307802910ce 0xfc2bc835906ae 0xb741228a108567)) (q (w 0x1b6c1be42458af2 0x1bac1d6810f0aca 0x247404183e30dde 0x22f407482b3048a) (w 0x24dc32e831112ae 0xd341a98dab06ae 0xeec2c980990136 0x1de43f787270ed2))) (q (q (w 0x7f40b088430286 0x28406b877713ae 0xfc2bc8359103a 0x2234014805d012e) (w 0x171c0964083807a 0x322c06d886704d2 0x210c04189cb068a 0x1c9c0fe814302c2)) (q (w 0x35c3bb877913ae 0x36ac1ab860f0052 0x28404b834d06a6 0x207401e888d00ba) (w 0x164c01f857906b2 0x471437d40838776 0x1d2c001810f07c6 0x22f417682cb059e)))) (q (q (q (w 0x1da42bc831112ae 0x223401489d703fa 0x3b9c7024003807a 0x2844122826902fa) (w 0xf4307857905ba 0xacc09d817e81d3 0x471467a89cb0056 0xc16583fd065e)) (q (w 0x1974074891d05da 0x25c1a683531b56 0x207402e80990136 0x1de4393859306b2) (w 0x1ddc4eb81fd0286 0xd5c49b80830892 0xa401f83310af2 0x210a001c03d111a))) (q (q (w 0x275c0fe800301c2 0x24dc04184490eee 0xfc198857906ae 0xe01e888d0052) (w 0x3b2c3838f310c29 0x3d6c0a585970b2a 0x38e44e589011392 0x7f4001839f0746)) (q (w 0x1ddc3bf89d70f62 0x255c45e80830892 0x24dc1988029134a 0xd341a98dab06ae) (w 0x207402e80990136 0x223401f857906b2 0x38fc4c14003807a 0xa430b91930a26))))))))) (q (q (q (q (q (q (q (q (w 0x1ed43c080d68107 0x2aea041c9710106 0x272c64580db0b8e 0x25c05080030106) (w 0x24dc6d5881d00ba 0xd5c1a9834d06b2 0xf444680290af2 0xe937803f0662)) (q (w 0x65c4c184c31f19 0x15e41818d1b123a 0x61401f803d111a 0x46d44c1405d8006) (w 0x269c4ec819710ce 0x22340fd81850662 0xd5c49b8003007a 0x2e744e18359103a))) (q (q (w 0x346a041c03f0af2 0x26e48e82dd197e 0x270c1a98dab0106 0x61401f8579173a) (w 0x2782041c05d0006 0xd3c0b78937012e 0xfdc1fc83991b56 0xa42bc82dd1a36)) (q (w 0xfc198803d111a 0x20c02e8003030a 0x39fc1918d2a80bb 0x24740cb89830986) (w 0x15e44ac89a700ba 0x61401f803d111a 0x7463d405d8006 0x37430b8615092e)))) (q (q (q (w 0x1dfc4f087150f62 0x272c66c84010efa 0x22f40c48867068a 0xcc401489a512ae) (w 0xd5c49b85190006 0x270c1ac881d0142 0x223401f85790d26 0x26c02e8971007a)) (q (w 0x270c1a9834d1b56 0x61402e89710d26 0x418c01f85790006 0x3dec52e8c9c8007) (w 0xf61309056803b 0xfe127841d24e1 0x19e416e86a9182d 0x3df47c286b91ed2))) (q (q (w 0x15e44ac89a706ae 0x1a744b8853120c6 0x1a444e180031326 0x674446405d936a) (w 0x15e44d386671782 0x270c34e89710a62 0x5140c289b50d22 0x418c00189930052)) (q (w 0xb0428740839396 0x1ae435a907d0646 0x418c2bc89a70106 0x264c34e89710a62) (w 0x26d434889c30006 0x2dcc8314083923a 0x35e3588f688137 0x473c73691911085))))) (q (q (q (q (w 0x314065888d0f1a 0x25644d38097019a 0x1aec1988c3720c6 0x25c4298857901ae) (w 0x270c00189930d3a 0x26c33989b50d22 0x17449b89cb0106 0x33d2014c029123a)) (q (w 0xa4197850f0072 0x25c429885790106 0x270c00189930d3a 0x2942014c9b50d22) (w 0x1d3c69787770b8e 0x36ac66481851392 0x130c018898306a6 0xb747058da30966))) (q (q (w 0x15e44d389cb0052 0x1a744b8906318c2 0x264c4da86911386 0xa602e89370006) (w 0x37646458b511b55 0x25c429880290a12 0x418c348869d1386 0x26d400189930af2)) (q (w 0x17a4312400398c2 0xe00189008053 0x1f8202ed0390419 0x20e41a883b1066) (w 0x26e41f86971079 0x20cc41a81c50106 0x20f2041c59d1076 0x19e430e40db8d22)))) (q (q (q (w 0x36c4208799077e 0x167441d8833179a 0x1ae43c08f5e81bb 0x6342d886730f4a) (w 0x38620085d51186 0x20c06e8699107d 0x37636580028107 0xd5c7fa8e811b85)) (q (w 0x43e34b883e81d3 0x20bc3fb878122a1 0x19cc19883570dd2 0xc46b80310d96) (w 0x292463085c70426 0x1a741528835175e 0x20f4041809b0d3e 0x42fa04dc847108a))) (q (q (w 0x208c12d882f11c2 0x171c109883714d2 0x20ec5d78a4924ce 0x20ac42280831066) (w 0x20f442380031fd2 0x20f4087809b105a 0x26e422884701ba 0x38da06ec47521b5)) (q (w 0x20cc41d809b0a12 0x2ebc7f4410f8106 0x26c08785f5107a 0x36c420409b8106) (w 0x189204dc09b021f 0x3bf41f0412d8bfa 0x67c13b41459626 0x173486c41618342)))))) (q (q (q (q (q (w 0x17242e58aaa833b 0x31e46f98826848b 0x4fc51542b39e8e 0x11fc2428c20827f) (w 0xacc8e642c18a5e 0x433441c901b087e 0x45344ea42cf8426 0x327c15982cf105e)) (q (w 0xbb6167882f0426 0x3c4c17bcfe91079 0xd8416280db1082 0x1164214842d1dde) (w 0x10b42148eef06c2 0xb3c417821305da 0x20d4350882881b7 0x209c0618a0505db))) (q (q (w 0x30945658b45034a 0xb3c41780db1e1a 0x2b2c41340db8426 0x40747818b8118f2) (w 0x36e41c821301b6 0xad441f869b1051 0x1e41078c6116c6 0x31e441380af041a)) (q (w 0x2ec05e82ec85f3 0x407417c8159041e 0x20e2176c8390426 0x2844b942f98136) (w 0x2f1c287432f903e 0x8146c784f7161e 0x382c93885b91d26 0x346c0ea8b63007e)))) (q (q (q (w 0x265201fcbb5083a 0xcf6447881f044a 0xd1622b900d17b9 0xdce30490430c25) (w 0x14a1bec1251ac9 0x16440bf90c3005a 0xe460a4809a8717 0x166239868300b1)) (q (w 0x14321c9c5e70b81 0x2f5c49f43ad8a62 0x7f21e1c46308ca 0x128488c43cd98a2) (w 0x2a32227c65b08ea 0x1a6c50344978bce 0x2f940e38f2a89bf 0x100c1bb83e28a33))) (q (q (w 0x15ae5fc8bcc8807 0x15e61b3854322f1 0x3ba2304c2611981 0xe8c37b461d86c6) (w 0x115c6428ff48d53 0x1b6e8798c448d63 0x3e0423d847d0c15 0x1a5c4df46fb9d2a)) (q (w 0x1cce4db82dd0e2b 0x1acc39dc6911389 0x31bc630871511ae 0x1c4db895d0e66) (w 0x1cce24580cb0a1e 0x3dc335830723f1 0x2d7c5ca925318c2 0x2d940e48aa9248a))))) (q (q (q (q (w 0x32c2878007000a 0x1c544db474b8916 0x26540ce89cc8e9f 0x90c0ea89390df2) (w 0x49145af925303a6 0x31940e482cb1d0e 0x1d3c5b2874b130a 0x1c0028185123e)) (q (w 0x122c06585110966 0x3b142d8419d8e66 0x2dbc70589cd0966 0x1cbc5668c61130a) (w 0x33d4447809703fe 0x61438a80070e76 0x1cce0d881bb034e 0x21144ca8e41103d))) (q (q (w 0x84c10a821b042e 0x1ccc434895d1356 0x26dc0d381b1111e 0x44340ce87b28e67) (w 0x334100888e833b 0xd4c84a473b812e 0x1ef438a474b864e 0x524422817f13e6)) (q (w 0x1c5608d895d1356 0x84c10e81791089 0xee43b2870d0e76 0xdc46b7811b0e2a) (w 0x223c6e5895d07ee 0xa5405f881f019a 0x1ccc63089b70572 0x1cf45ca80cb0f66)))) (q (q (q (w 0x36d208dc74b1206 0x355c6648ea90606 0xa0a38ac11b0e66 0xc0c5c98f410196) (w 0x257466483f31d52 0x67208dc7150236 0x48b408dc11b0e2a 0x2b7c898419d85ba)) (q (w 0x1c5689f8fff0ffa 0x46ba399d183124d 0xa9239dcacd0fde 0xb3c417473d985e) (w 0x1df66f68dbc8e97 0xe7c0fb84ef1e09 0x87c3fd43a18742 0x88c412478d8ffe))) (q (q (w 0xf8a3c6c78d046a 0x48d23cec1970802 0xabe1578379077a 0x223a3d9cac907cd) (w 0x30b47b947c79c8a 0x1fee50a891a8fc3 0x12ec4d18af508fd 0x12ee7ce905f1792)) (q (w 0x3b1a40ec2392131 0x83c10580bd033e 0x31c92948238426 0x210e1208e989053) (w 0x219e842800511cd 0x2fd40dc80c71422 0x2e4407b91f8911b 0x2ddc70488d71a66))))))) (q (q (q (q (q (q (w 0x223401c82a310ce 0x2fd40dc800518c2 0x2236063815b041e 0x219e5fa81b910cd) (w 0x3184889837d007d 0x2ddc226835707de 0x2234125886705ba 0x2fd4063815b041e)) (q (w 0xd5c1a18cc2807f 0x6d4637827904f6 0xdf68d882dd0362 0x1aec86f8e290c19) (w 0x93c13a8d4d1c12 0x3c8468584711552 0x330c31e83571c1e 0x332463088d70102))) (q (q (w 0x46c46b3837d192e 0x1ac213ac03f05ba 0x334842437d86ae 0x3a3c75c8ff51caa) (w 0x2c52226c27506ae 0x3342a34471850e 0x11c459883da8c1b 0xdf4123844d158e)) (q (w 0x363a226c35704ea 0x2b1435d8e290db2 0x3bcc0ac824f058a 0x37e487e8dd12366) (w 0x107471a86851662 0x3a3c22691cb192e 0x9d47ce444d86ae 0x1a643db444d889a)))) (q (q (q (w 0x6d46ba88a704ea 0x9d622681b1007e 0x1edc226c699114d 0x9ec0dc8d751c12) (w 0x1ac601f81b1036a 0x1b6601f8d750899 0x1b643db82dd196d 0x1bba01fc6b1007e)) (q (w 0x2dbc6b646d98ce6 0x78c630905f1c46 0x2b1413a8ddf21be 0x1ac41fb8d571b0a) (w 0x421213ac03f02b2 0x5643588867958a 0x219a13ac03f04ea 0xb74358803f02b2))) (q (q (w 0xf1c87a403f84ea 0x1ac46b9803e84eb 0xd441a5800e807f 0x219e8ba87e28d63) (w 0x1ed2446c1a1157d 0x2aec309833120f6 0x1ddc3af8eea912b 0x22fe1488e6e917b)) (q (w 0x18523f4c7e907c1 0xeec75948e79402 0x247634d82a49203 0xe4249bcfb112fd) (w 0x8e4167495784c2 0x25c663c8a7092b3 0x356a4c1cc792099 0xf624c9c4311f2e))))) (q (q (q (q (w 0x34724d2cd0f153a 0x225c0698acb22be 0xcc0398569091a 0x283c2c881e1041e) (w 0x19cc37540338b6e 0x20145fc88ea934f 0x225a4d5c2290456 0x20146e68db31702)) (q (w 0x20124dec8731056 0x28fc37549cba34a 0x2b624f0c6cb1a32 0x1674500c47f09de) (w 0x6942f491c90c4e 0x8744024a3f8486 0x2f342d180830a72 0x84c47788f90c4a))) (q (q (w 0x295e6a58d5a94a3 0x29ae402843108aa 0x894475884f1056 0x23d48b2821b0442) (w 0x2946109887314a2 0x8944758a6b109d 0x84c47a91650436 0x445a535c50910e6)) (q (w 0x12a452a8591023a 0x421c53f85f5093a 0x1c0208ec15513a2 0x23bc4e8849d1a6a) (w 0x23aa549c15511f2 0x5f416186cf166a 0x213c2bf8fe70466 0x23d45498c9508fe)))) (q (q (q (w 0x84c5358155023a 0x13ac47c88ef13a2 0x213c11688f4823b 0x23bc47c8c9514fe) (w 0x49547a3889694d7 0x20144278a9398f2 0x8dc116887311d6 0x2ace10982210472)) (q (w 0x201443988d122bd 0x17f44278229042a 0x20ac5358ab311ea 0x3992535c8ef11f2) (w 0x356c6aa84550856 0x272c47a4ab3a052 0x23e4119822f1397 0x85c4e54abd91de))) (q (q (w 0x272e47788f90436 0x8c447a85f9182d 0x21cc5598805023a 0x23e455e88eb1396) (w 0x2afe535821311de 0x353a560c69511fd 0xf5c6ad89a515aa 0x21cc4758e9d1a92)) (q (w 0x29ac10982250476 0x2afc42785fd11ea 0x2b260269168934b 0x82407d80851ce1) (w 0x23bc5648c9495bb 0x4748ef4ac991f2 0xf546ad8e650116 0x4594475843108aa)))))) (q (q (q (q (q (w 0x2694402804d1592 0x2afc4278c950bfa 0x84c47788f914d6 0x22c52891de823b) (w 0x264c6ad8e6502e6 0x23ac218845507aa 0x469408e821322ca 0x225a4c9c8ef11f2)) (q (w 0x2bc05a85692332 0x15a2071cca901c6 0x38e07189a59b9a 0x5e437b82bd2329) (w 0x2140eb81dd1ce2 0x2acc08080fb15ba 0x42f40f740e381c6 0x39c42b48897026a))) (q (q (w 0x23e407180af016a 0x3f6c68740e391de 0x1140258569086a 0x474109899301c6) (w 0x23ac559887281c7 0x38c4278abd1396 0x15ac84140e38426 0x8b4475887311ea)) (q (w 0x23e4427822b042a 0x38c415811d11de 0x3c5c3548e648ad7 0x4162354c4311d3a) (w 0x23ac11c88f5141e 0x38c415811d0d52 0x16d437b46a98ad6 0x23d44758bd30862)))) (q (q (q (w 0x1aa44398221043e 0x23e4071882b0ad6 0x38e08e821311de 0x115437e81751be9) (w 0x10c441588f50c4a 0x21cc6d0821d044a 0x47410988ef11f2 0x40aa2b5c0e3100a)) (q (w 0x1bdc6fa83a302ea 0x356a1d1c431241a 0x23d22dac82b1506 0x84c2da82370746) (w 0x3a740718805023a 0x2f2c37b43a38ad6 0x1aa62188be7241a 0x1aa447a82370b69))) (q (q (w 0x23bc47c8e9d0746 0x38c402811d0426 0x168c84343a38ad6 0x8ec11a88f51056) (w 0x20142b583a311d6 0x441447a43a381c6 0x8c441588730ad7 0xe8c4278229042e)) (q (w 0x38e08e80e3100a 0x47662789ab1cd1 0x201429c85a30c55 0x21cc10a82171056) (w 0x4764278213023a 0x35421d1c4b315d9 0x23222dacd55195e 0x2ec05e86b91f7e))))) (q (q (q (q (w 0x23c81180ff0616 0x16d41ea8d5b1cca 0x8c4402821b10e6 0x47447a822d1056) (w 0x2cd2047c213109e 0x1a4c47f462b81da 0x38ec4c9c8f10d53 0x8c4402808f0a52)) (q (w 0x23e423c811d11ea 0x23c2047c84f11de 0x47634986951f12 0x14d4294cad71191) (w 0xbfc08e88ff1e42 0x18ac22c8f171ab6 0x47447f462b8426 0xbfc185811d8d72))) (q (q (w 0x84c22c8f171ab6 0x356c2da462b8c56 0x40f22dac62b06b6 0x20ac11688f51906) (w 0x84c47788f90b6a 0x1bf488145b5909e 0x8a4118882b11ea 0x23bc47c85b5100a)) (q (w 0x2012047c08f109e 0x85c41588f51ee6 0x23c43982150436 0x23e42788ef11f2) (w 0x8b4118821b1379 0x38c10988f50c0e 0x3f422dac84f011e 0x5dc37e847f0ae2)))) (q (q (q (w 0x5de47c88ef1b9a 0x1bec0bb85a3189d 0x84c47788f90fc2 0x5de2da808f01c6) (w 0x181e2da8a0f189d 0x182c62985430d51 0x181c2da808f01c6 0x13a315c8f10426)) (q (w 0x13e5dd85e30a7e 0xf6c02786fb0c55 0x23e422c8bd91622 0x23c071821311de) (w 0x13e30381770b6a 0xd5446483671581 0x31f4415404f809e 0x16d402788050452))) (q (q (w 0x45544154177909e 0x16d402788050452 0x1c02303c213109e 0x7a41ea8155184e) (w 0x181c4e88e510d9e 0x2014114882b02ee 0x84c47788f9009e 0x13e2da884f011e)) (q (w 0x18a47a885431325 0x2014047c2130b46 0x16d410a882b042e 0x13e0278873109e) (w 0x37fc2bf80f5149d 0x1f842d186291ee6 0x21cc115882b11de 0x201410980e30432)))))))) (q (q (q (q (q (q (w 0x23ac11988f5045e 0x3d647c884f009e 0x2bc07c806f17d5 0x37fc7b98fe71ce2) (w 0x23e447787e10b46 0x21cc071822b1056 0x8bc40282130432 0x13c475823311ea)) (q (w 0x3f4207ac0f5109e 0x37fc2b880f5008a 0x3a547b9913b0b46 0x8ac41588ef0fc2) (w 0x84c071821910e6 0x8cc47a822f100a 0x23e4427804f11d6 0x11e42bf84ac809f))) (q (q (w 0x1bf4934862281eb 0x23bc47c8e6082ef 0x459447541e98426 0x4ec0eb8e6515ba) (w 0x404046817703d2 0x84c47788f901f6 0x42bc8b241e9809e 0x4d4228889711d6)) (q (w 0x21410981e503ae 0x23e473081e5809e 0x3cc277821311de 0x1bf47f68e1a81e7) (w 0x23bc47c84ef01e6 0x3992079c04f0426 0x28ac73842338852 0x45c11988eb22ca)))) (q (q (q (w 0x23e40c1817913a2 0x45e027821311de 0x45944d282131951 0x45c09d8e6511d6) (w 0x7a407980f91eaa 0x13c10988ef11f2 0x2bc05a8896822f 0x11446a38d3c816b)) (q (w 0x4d405a916511d6 0x13c7aa811701da 0x3b647c88ef0426 0x47c0f4c02f112d) (w 0x1b540bc823380e6 0x23bc47c80f301da 0x3b608b804f0426 0x3ce1098a0f0305))) (q (q (w 0x225c05886a11191 0x4d46a988f1005e 0x13be08b804f01e6 0x399447585a322c9) (w 0x2340bb81e48b6b 0x84c47788f90206 0x16d407980ed009e 0x4d405a84ef0302)) (q (w 0x84c08b80f30276 0xe1c0fb40ed809e 0xf541eb8e651a7a 0x13c10988ef11f2) (w 0xdaa079c17502e2 0x45e07c80fb1c76 0x308c08b8df30169 0x3cc4758b1f22ca))))) (q (q (q (q (w 0x168c2cf89f3011a 0x13c10988ef11f2 0x343a079c0ed02e2 0x225a0b8c2bd073e) (w 0x5ec09a81d7215e 0x21407982131ce2 0x386c3114175809e 0x225a0bbc13d03ce)) (q (w 0x5ec042815702a2 0x23e4477804f02ee 0x23ac0ba91650426 0x3b4027808b1ab6) (w 0x7a407c417581e6 0x343c21c82bd0356 0x7bc0fb811f073e 0x38c10985f7163e))) (q (q (w 0x3d1c7384177809e 0x13c21f817722ca 0x5de076816b02ea 0x34f407c823303d9) (w 0x84c1ea83d71cca 0x40a0ebc16b009e 0x386c8538b1f02e2 0x39c444b9165023e)) (q (w 0x13c10988ef11f2 0x75c475817702d6 0x14a20b8c0ed02ea 0xbc0b880b30162) (w 0x429c18181168163 0x39c40a985691d32 0x3e407d8e1b22ca 0x75c47581770162)))) (q (q (q (w 0x84c47788f902d6 0x2c60ba80ed009e 0x3ec70d820f22c9 0x4f40ba88ef11f2) (w 0x3cc10980b102f6 0xaf40814117809e 0x459470d817187b2 0x23e421f8117016a)) (q (w 0x3a340ba80ed11de 0x2c40bd8135027a 0x2c602780f30426 0x3b40588a5711d5) (w 0x1d40f940b1809e 0x4f409a847f112e 0x84c47788f903da 0x4748b240b5809e))) (q (q (w 0xc2c17f8d3d11d6 0x14a205ac04f016a 0x23ac8b280bb017a 0x343c09d90a70852) (w 0x114205ac04f016a 0x45944758d3d14ae 0x13c10980b50ad2 0x39c0258045009a)) (q (w 0x3d5405880df01ca 0x2d602788ef11f2 0x23ac8b285691951 0x11402782131a7a) (w 0x23c05a80b10096 0x5a479d8e7081bf 0x13c10985690412 0x37c05a80b1008a)))))) (q (q (q (q (w 0x23ac0b68454816b 0x84c04780b522ca 0x5f2072c0b101be 0x45944758a0f14ae) (w 0x13c072808f016a 0x399422840e58426 0x13c109813b02e6 0x2d48b288eb01ca)) (q (w 0x23e058808f01be 0x290c15f8e7102f1 0x29ec47a40b19ef2 0x34f40588873044a) (w 0x2014027821308aa 0x3d8447a40b1811e 0x2444f28873044a 0x356c21681f7060a))) (q (q (w 0x84c47788f90162 0x2c60478805009e 0x368405ac23b0ad5 0x23c40280b111d6) (w 0x3c942548a548163 0x368411d88f5193a 0x84c47788f911d6 0x2c40478805009e)) (q (w 0x356c90a8d1e81bf 0x23fc2a484a90306 0x23c06f804f0426 0x13ac47c88ef13a2) (w 0x2ab46ad40e58162 0x46442a384a90306 0x23c027821301ca 0x23e447789d101be)))) (q (q (q (w 0x3de2072c0b109d6 0x35245568d0f1cc6 0x292447a822510e6 0x39c2073c04f0426) (w 0x21cc0bd8b450186 0x152c11284a91e36 0x13c071821311ea 0x23bc4e880e709d6)) (q (w 0x3946cb880511f2 0x23c02788ef11f2 0xf2071c0df0162 0x2a8444b40e58bf6) (w 0x84c073ca1b0ad2 0x23d41128873240e 0x23bc05880e301ca 0x13c047880511f2))) (q (w 0x68438040ed81be 0x894439821301e7 0x37c07180e511ea 0x23e4477804f0162) (w 0x8bc08f100a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,114),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(14,596756016009301561715723600029),(20,1013430327178428573),(24,72846451619423379055313071),(25,66800752312929992194572342),(29,4239536166933935209913535662506119),(30,68917073689727917956276377),(31,12550791327),(32,8892267506061763010702),(39,10469425185),(43,76171218835662161023672476),(44,9335137981520191914160),(45,2535548817783202240660741470543901),(46,3813538712263556332951467646402699),(47,4649849668905177246855952763819621033412083729),(62,8634058125027579355278),(63,16616688715103144019930474951534026758),(64,129207784546474),(65,123709621993496),(71,84122370752545),(77,15100739608),(78,623994626214584608232136204463),(81,8892344068353730928655),(82,71031476136694140270805023),(83,122406174417886809864421391),(86,1582191371073917348503010435743750),(88,990876040593588257),(90,66496786832506524985991185),(107,1085497817961980074),(109,1008926723255050264),(110,8892357578055988297867),(111,864775251027214369),(112,4888575735318684794046332956573725),(113,941336444692512801),(114,564568668145884464212773937305),(115,62567814839319309531103286),(116,76171219020335035117330584),(118,932329245437771809),(119,6899870500373311791134),(121,720663362091032715),(122,564567458924853888509690454166),(126,586846450401634976841080094856),(131,1085473625216540847),(132,97318255845422),(135,16107372568),(137,282270278373146871828672757766),(138,2028471242300489109506482273075206),(139,689132116176715809),(141,932347938948333688),(145,1058466322848080019),(150,1139534415279685789),(151,126034796605192810220724249),(159,4462655047742924050855373231497355),(162,52178486817342868605389232924977979442),(176,7158106903557298151558),(177,58654213782778251633642296189116481565),(183,1058448728514699406),(184,515041091608165739734544515208),(200,122407096840658888262115334),(204,122407096840672632358789126),(206,129205167054968),(224,981871590655615111),(225,981886983952629915),(226,8412728724089973891266),(240,11745353782),(290,117269494288334069109948482),(296,42041723991979902756866033048003657868),(305,1013416031379906705),(310,10847144907794660253719),(314,309521584070553915114050027549),(315,873792345753075846),(316,873796743799586950),(317,124804368777350),(319,14905419600110310195234),(320,873791246241448070),(321,873793445264703622),(322,873797843311214726),(329,107214464712872),(331,11437526291494759424041),(334,5608057922228349820951),(336,194620672491619),(338,1425454),(339,11275657350),(343,427413762655321143917864083924467887513646),(345,5903674262249672941592),(346,96218677174414),(349,8634125667475641458857),(352,68916594069878401880285329),(356,7416487435123968778406),(359,1008889883777048600),(360,10994736881380184383498),(369,6862972516324592582815),(370,1053937981860438154),(371,1053944578930204810),(374,8264843990136363687960),(377,25942769225122153660669548427196984680334556897306),(379,13825671192),(380,10201333784),(382,1026919682966642856),(384,130304208887976),(388,596749970051835241733584781457),(393,37782289463144991374442527),(394,3288653839),(404,2957667),(407,927820696128839695),(409,122105197422654854925770786),(412,7969939309027394764934),(413,1080959577744744497),(414,1008893187614244897),(415,123616834470152191827386402),(417,1139516821147631786),(418,72542670466862600565227664),(419,1103511113872875695),(436,626470506329994821430339289232),(438,8855504605810728960144),(441,871575679870109442291643645984),(446,76171219020313594237935776),(447,11289920815357093109778),(449,12483723443),(450,12081062034),(451,310374242490502703344517289643383903584392),(453,534853572365972554773314044048),(456,1013393482733314071),(457,1139534415481421978),(458,68008977151764571309482017),(464,544756790485752738703819907216),(465,12766061183063787266077),(467,544759813944144032382082695302),(469,139100771705005),(470,1085491219147604110),(479,16175046861),(481,132506252238926),(486,3914940843157395123115444261830678),(495,6491138615640113003696900110884896),(513,11585073224685896048666),(522,2515266397298923014271456770277404),(538,76472675437228434505547921),(545,96768768565387),(550,927821796849270891),(551,596757829693210427232450265256),(565,14794739153262386675778),(566,1085491218744606873),(567,9335137994165448188104),(568,9298244509315087335593),(579,1085481323139809415),(582,113263121064070),(587,139103322202307),(589,127243279833567804797796360),(591,68917073748276913007493262),(594,71032804604064704868483266),(595,1139543212648112304),(597,1049462422128361632),(598,4624936620792319960538468557439124),(600,596752388456989396940082192529),(603,12175328513094859710474),(605,72543888060072152385618088),(607,1085496717511073962),(613,981897982156300426),(614,8634062630277010899082),(615,1053962173263995018),(621,58337496888945382551404692),(623,1053941280395296815),(634,103366643884202),(636,29319845736435318991872026),(637,1418651476888338446),(638,132504104607790),(644,16980386013),(652,557138911256871090398849777802),(653,1058466322848276615),(657,16926990841650492131713038),(663,8412670175645416308881),(669,72845344589573134576918664),(674,1026944423119003793),(683,68917073725751215067996305),(685,119860996235410),(688,16617236399593237087901235419493253126),(689,57491484122092335728539755907505143818),(695,7859263322892843270280),(700,8892344060109743456401),(706,8670996659068286476482),(717,297135835857880420980431011864),(731,14832787611),(734,990912328639283339),(759,139104395944141),(772,72846193360509894789701785),(774,554660311501097625746096128143),(776,1058460275534078091),(780,2535600816706162261665970299076633),(781,869282149592932502),(782,1085491218207809689),(783,1013431425616298014),(790,1621353595046060072),(791,1026942225639629000),(792,15637995687),(793,2454431560583041301546289728946210),(806,1058459725644046478),(809,13282160193960348811304),(811,8855446048562896822305),(812,131957033476264),(813,15638003880),(816,4237528169261099874800303179665015762296455185),(826,5132053817309495511269981197672624),(829,76170997623352613364146330),(830,1139540458902626459),(831,139103993077933),(832,71637267482341324170477710),(834,139104395591853),(835,1080994218401956027),(836,47153494062834282639138847),(837,1135037413930541228),(838,9298240006267967209642),(851,68917073743772762752163993),(852,16106774582),(853,136128400686889749762659555718424179056646),(854,36574175444400737622622240),(856,8412526042863006523531),(864,13651153631026661310546),(866,544759813427198308464242081834),(871,114910240563337),(872,921139219441970303187357696050),(875,932341340804694163),(876,1711498158918041660),(877,596758736424455115552935502029),(883,8892199939422901493913),(889,1139543212648267988),(893,5111724359031994358284917390147729),(894,8412728726838417309849),(895,14351864145614343323654),(896,87971601793177),(897,14315123789751604543522),(898,14942159955973048975366),(899,15089733908562725388294),(900,15089887040847405711394),(901,309521584070576447955929595929),(902,3514655),(903,3547451),(904,1860050425496748082),(905,9298167906338033598497),(906,864778000343236641),(909,3318037),(911,3449113),(912,3514649),(913,3547417),(914,932341891634348167),(915,3416349),(916,3514653),(917,3547421),(918,3121439),(921,7600923335263932129311),(922,123158187999289),(923,3547423),(924,14499591230488700059682),(925,126035128862779262621941786),(926,1058448728715903022),(927,262474119626695491017844785186),(928,3186983),(929,4612122915974116999197),(930,1425511),(931,14462706746241732370438),(933,1008911879848075288),(935,1917048),(936,3383599),(937,2271877479334687806636249575604240),(938,68917073685224318798676128),(939,3186995),(940,11806461178465904492561),(941,15705161775),(942,14647165200672710262850),(943,3383607),(945,3449143),(947,3547447),(948,3383611),(949,3416379),(952,13872496542762679066649),(953,932356185352691847),(954,80273610948675),(958,3914950763908924189811467533164577),(960,3547457),(961,14942313105852063088706),(962,132505110650929),(963,113647919311233919278841905),(964,711649014735487006),(965,80273610948710),(966,711652313672458273),(967,15052993570294320398402),(968,1080944184179867760),(969,68460353465172287774693975991874232352),(970,869290946692620441),(971,3383631),(972,8892357587952331268290),(973,87971601784974),(974,94905288935630121780789279),(975,27506087995559712257204238),(976,9298244509316631060680),(977,3514715),(980,702641815480746012),(984,3514721),(985,1400651923061030938),(987,1053922586415644778),(988,9334921798841869369497),(990,8670987641972487315559),(993,277331515939561726010775109666),(994,14905473674646081077292),(995,711652310518538270),(996,8080606254972510920768),(997,9298244509316631068872),(998,55616823422433217888854151),(999,3416435),(1000,3449203),(1004,869298093920878737),(1005,76473450448213247966961858),(1008,8412728727937257513105),(1009,11585118278274758623261),(1012,37783211994004011390222378),(1013,8892357563211104788655),(1015,3416445),(1016,11806208973589243494429),(1020,3383667),(1021,8855301948774091194429),(1022,864778000343892001),(1024,132505983885488),(1025,8892357580805304344770),(1038,864770299802165273),(1041,67707483715244299234992161),(1043,684627416971264024),(1044,8043649713131773747335),(1057,869290946021531787),(1061,8707921672962785788108),(1062,8264925057129149480993),(1075,37782326473739374294351901),(1079,8633918497494601515146),(1086,7600923336367873310753),(1094,788217356501565579),(1097,132505044336841),(1098,29079742750146929419105613692732178458),(1099,80273610948662),(1101,837749804301860922),(1103,864771402066083904),(1104,76473450448206100537344194),(1105,8634058125577939419334),(1107,927821796849270862),(1109,542278794823679445675146977338),(1111,554655474912231328254576558126),(1113,878288799226003489),(1115,123617277192009961460531234),(1117,1715922041670549530),(1118,11843327641718031310870),(1119,76473450412170705508991157),(1121,4612172457219889520669),(1123,1135006073687965820),(1125,76473450479740094625972418),(1126,914318695957930123),(1128,9335079445721964552386),(1129,72846340947973834647601346),(1130,626470506071762928445131686082),(1131,1062978719843836079),(1132,7637816833862215655488),(1133,932351236409311377),(1134,76473229087284363116740802),(1135,111611974123661),(1136,12886147129),(1137,8412584594056007590023),(1138,12765561280206010277917),(1139,1418687215110324256),(1152,1085473624812920889),(1166,1425515),(1179,131957100593242),(1195,8301904116411758010391),(1196,1008889885924794401),(1208,67705749572675435672715360),(1217,67705749572681483053834336),(1225,16107814966),(1233,1080980472493310064),(1235,1711498158918238268),(1239,7121285480150742540412),(1255,1687665),(1256,1026942225639678146),(1257,16107700288),(1258,1966254),(1259,3383583),(1260,19647221500728248306376718),(1261,4543799551109298011017162017472543),(1262,123155503693913),(1263,626470506330030859575153508546),(1264,4237311749011185027091816076414821594164592668),(1265,1080987066072694873),(1266,869298093987979421),(1267,1058459725644292241),(1268,1292568830941724704),(1269,3449209),(1270,3088705),(1271,596758433233301089616807788576),(1272,8264979067335235330075),(1273,1026940025743884441),(1274,36574286124867380446691360),(1275,8855446048568736088094),(1276,36574286124865180886564896),(1277,981886980193509403),(1278,29319845686869884500393998),(1279,13909362977973501091862),(1280,310374076702168319229126953599075557261464),(1281,1080943082252017745),(1282,788217906391629963),(1283,1053941280395296874),(1284,1058466873409683663),(1285,15839617219),(1286,1026940026280878283),(1287,1777718),(1288,1058448728514674830),(1289,8855419025868775497821),(1290,8855301932278463569979),(1291,87971601735822),(1292,12802558334100885135386),(1293,932333094467477639),(1294,37783211921946417352228890),(1295,1966187),(1296,10551947470165694996494),(1297,1008911880251637793),(1298,1013406134097330321),(1299,11437526296992653131814),(1300,15637995688),(1302,72846193301955953345216706),(1303,8892375595203142484102),(1304,10551974489564368805902),(1305,7379494858986439647366),(1306,2629947),(1307,1013416029701980302),(1308,1139543212648366288),(1309,1085497268139466959),(1310,68917073739262014017216666),(1311,564568668072138020312300363928),(1312,1139543212648317130),(1314,1013424278857842841),(1315,3121505),(1316,1085491219751624864),(1317,716158662683549838),(1318,932341340871843994),(1319,1013397337601638536),(1321,1292586425543950368),(1324,1445708812874547232),(1325,1085473625417785504),(1326,1085491219751575712),(1327,309520072249192106574746091552),(1328,309521584070549411513952895005),(1329,869291496716894365),(1330,3383643),(1331,240188176272882659873069162527),(1332,37783396492986988307603485),(1334,29319845686888028321480733),(1335,1134987379708313724),(1336,1008886590141939808),(1337,139104395993293),(1338,76169447916704787734986908),(1339,68917073748282960456048834),(1340,76472970819351584162988192),(1342,564568667813825037793311727644),(1343,9335079445721964413122),(1344,9298240007366338158752),(1345,1139531664957218976),(1346,76472970792327787375550618),(1347,5903674258397220945966),(1348,106113543651481),(1349,878304192523108507),(1350,14765744323),(1351,36574286084320138514333728),(1352,309519768837001462063827255318),(1353,7121163875813977890870),(1354,1292563883072208918),(1355,16980418780),(1356,2547999),(1357,869290946961080477),(1358,1139516820342284448),(1359,9335079443522806939842),(1361,932347937941610635),(1362,9298217484421070184602),(1363,8301967191003851128991),(1364,932341891634380959),(1365,14315123807345938333762),(1366,1085473624679514269),(1367,16980418748),(1368,131955221053470),(1370,720663362091032723),(1371,842261101920067731),(1372,1139516821147631770),(1373,29319845722916825407553568),(1376,16106569775),(1377,1062978718233223343),(1378,932341340804694166),(1379,1085473625686343855),(1381,120407261962387),(1382,3416411),(1383,114363102470286),(1384,9298172437973059895374),(1385,9298028305192797995054),(1386,1139543209829310624),(1388,544757696257681158551681302668),(1389,1966275),(1391,123708950913169),(1392,131957100101662),(1393,13825720350),(1394,8634058125026035843231),(1395,1134992872366907451),(1396,837755299443515453),(1398,12765583798203610259485),(1399,9298212941231439749181),(1400,113262583988288),(1401,19647110820264355939139598),(1403,121508115734677),(1405,596757829361011390874142089307),(1406,132506990280872),(1407,16108044391),(1408,837756402579324955),(1409,132505715417264),(1410,16108044462),(1411,128657893621807),(1412,1139541012886437984),(1413,1135030266030686301),(1414,1135039063399211180),(1415,1080987070167130256),(1416,12416557208),(1417,11437499272096421175334),(1419,114363101986951),(1420,986375740105891990),(1421,87421711761561),(1422,986407079945748630),(1424,14497112214),(1425,37783211921949166198521888),(1426,68916852324267943271751823),(1427,27808651491857247890653210),(1428,113813010628743),(1429,65289669010057027776749704),(1430,9298010295746184970396),(1431,1135037413930401964),(1432,102816753819802),(1433,596749969571990183645884940344),(1434,106113543643278),(1435,119860794843279),(1437,13872496542212319518776),(1440,1134993975368638494),(1441,455612715245090992391564951686),(1443,114363102060679),(1444,13651153631026661179442),(1445,8265127720761850642528),(1446,8633913992245169733770),(1447,76170591763467142023053466),(1448,1139543212648169641),(1449,83567246254135),(1450,1013412731167154326),(1451,837753097937174585),(1452,309521584070535900715876286496),(1453,262466865186225991416331452422),(1454,309521584070553912365539541018),(1455,932333094467453063),(1456,14020088509751603503133),(1457,129207784136843),(1458,1058466322848465038),(1459,8264857500385557954656),(1460,72846488503903778604712080),(1461,129207784038539),(1462,11806970155047147929632),(1463,1139543212648317098),(1464,96216797241383),(1466,7969714102104837218440),(1467,1058448728581857422),(1468,34758831188952601950732314),(1469,1139544862318485724),(1470,105563719933982),(1471,13651108582383788974135),(1472,986376289995858059),(1473,76472970792326687528386754),(1474,120410080764051),(1475,16443449524),(1476,8412661165696778182803),(1477,990912328639144083),(1478,76472970792326687863947406),(1479,139104060407989),(1482,96218677321870),(1483,8633913992245169840270),(1484,11585073225236054728730),(1485,7157994304219489812526),(1487,9298244509316563935374),(1488,9335137992516180656288),(1489,132506722107441),(1490,66499000698578621802102918),(1491,14698438810),(1492,3187019),(1493,1013416029702013078),(1494,138552290484302),(1495,1085491220020134095),(1496,932332543839166510),(1497,62871780292669494613074056),(1498,1139544860908855483),(1500,114363102093451),(1501,8412728729038447247554),(1502,7084252354570109820987),(1503,56826413324833400894414988),(1504,936862535503962271),(1505,8670996659068152176843),(1506,1062978718568669323),(1508,1058470170803470504),(1510,1026944424662892738),(1511,7084401006900703273116),(1512,68917073689725718932742301),(1514,932356186829086879),(1515,1085491219147604166),(1516,106115020226720),(1517,515043509754858294182025461899),(1518,869298094256423064),(1519,9298244509318241820880),(1520,720663361889640587),(1521,123709555318944),(1524,139104060383445),(1525,1013397337668722827),(1526,932333094467453067),(1527,1058466322915647686),(1528,1013430326775750810),(1529,76473561115163589048770715),(1532,1013430876196315281),(1533,8634067138824709456076),(1534,16926990841650492131688462),(1535,62569069307998211073687698),(1536,864778000343506977),(1537,986391685037965471),(1538,1085497268139204777),(1539,72844938756699913473695889),(1540,869298094524833945),(1542,86446239720617418101612566),(1543,711654513233231905),(1544,9298240006267967348906),(1545,12765709902292852490266),(1546,29319845736440270149648410),(1547,8412728721890614984864),(1548,900821639964467334),(1549,596758433233301074223644999712),(1550,1139539913509396685),(1551,1139539913509298381),(1553,788217356233130129),(1554,986376289995956359),(1555,557138306314228841378277933192),(1556,932333094467485841),(1557,1139516820946157725),(1560,869297543762387097),(1561,76473450479738995382894798),(1562,70729023424475179238113414),(1563,37782916774043986778521632),(1564,76472970819346635488239769),(1565,121509928083591),(1566,8043753310218397859986),(1567,309514329630138468605683433504),(1568,8892389113150192607367),(1569,1013416031648391321),(1570,130307229155533),(1571,940939013525403965817992208413),(1572,14020088505352482938909),(1573,16913399932),(1574,12765561280205473407007),(1575,1013428677173059743),(1578,869297544366366874),(1579,132506990280809),(1580,53332287078425),(1581,72846193360509345033617561),(1582,1139544860908806301),(1583,10551893430268634284049),(1584,227),(1585,309521584070576447957808676896),(1586,981886983818403975),(1587,309521584070549411513952870417),(1588,1058448727440834699),(1589,76171182131347190535807123),(1590,76171182131347190535807180),(1591,7158129430352400441490),(1592,131957100331066),(1593,87421510377614),(1594,277331515939597768003812868140),(1595,517249969260297448407461202620828797698114),(1596,87971601719431),(1598,123705729687694),(1599,11806479223652350337056),(1600,269902967976462551764787347462),(1603,120410079993883),(1604,12765709898993713274909),(1605,1139543212648267957),(1606,475417337985142373782020735040),(1607,8670996659618042208395),(1608,3039579),(1609,72846082531392026856136735),(1610,9335079443521531822237),(1611,1139516821147566234),(1612,139104060408025),(1614,8412728729037172129949),(1615,1085473625686147217),(1616,9335137974920840192145),(1617,68917073725758914401157277),(1618,132506990485703),(1619,1085495067505336465),(1621,1085496717980950733),(1622,8412584596254762442891),(1623,1085473625417654417),(1624,1085473625417687185),(1625,12685041810),(1626,130307833176253),(1627,102815746965650),(1628,1139543212648243401),(1633,9298240006267967332527),(1634,8892357587952868016288),(1635,9335137998014946812064),(1636,102816485294234),(1637,8412710713539151020189),(1638,262473513392659557448776220682),(1640,37782916796570231252451357),(1641,1085496717980852429),(1642,72846451646456524242100418),(1643,11806479192865622130720),(1644,11806479192865622065184),(1645,1139544860908806325),(1646,103366643843242),(1647,8634058125027579117706),(1648,12885426223),(1649,7084346957107501006992),(1650,8892398110452433166478),(1651,869295895300268189),(1652,647222),(1653,1916982),(1654,960671696029296940649682370594),(1656,8412701700842472407194),(1657,132505111429229),(1658,96218677100678),(1659,139104395690157),(1660,96216797986859),(1661,932332544577454225),(1662,71032804635591001771557038),(1663,8855301933380123099169),(1664,68915413320603656676008073),(1665,8265123232005697019962),(1666,1103511116020621519),(1667,8412701696994047139994),(1668,1966134),(1670,139102986330258),(1671,98967590600758),(1672,1687606),(1673,792729753027223687),(1674,1085481321395208337),(1675,64383048328715367900954771),(1676,14020088512500852293692),(1677,1058449279075868826),(1680,896312544523829383),(1681,442415),(1682,1425462),(1683,68917073743778261182726304),(1684,126035128903319903525101618),(1685,15772237994),(1686,120960977551507),(1687,8892389114799862808783),(1688,1013423729169129617),(1689,936862535235526815),(1690,995414278193504406),(1691,9335137994166656057504),(1692,557139514502165181710097055882),(1693,8670987648019868237962),(1695,1013430876330262673),(1697,1139516820744831129),(1698,869291496448458905),(1699,106114214731921),(1700,106115020071065),(1701,106114483200145),(1702,15637733510),(1706,869295894964723857),(1707,103366643761299),(1708,544755278406032920444406988938),(1709,869296444452053046),(1710,10551947455322220896270),(1711,711654512695975969),(1712,114363102011527),(1713,76472970792326687394119834),(1715,873804443132616861),(1716,132506923163821),(1717,19647258443765338347929626),(1719,873796744135131270),(1720,8633913992244431536262),(1721,102816082509963),(1722,7637740263871517638790),(1723,113812541137055),(1724,596754805238559823592804253838),(1725,833262699832230047),(1726,7637785309215586508939),(1727,114363102257291),(1728,11806208973588706598929),(1729,1135039063399309484),(1730,102815075917971),(1731,87421308977176),(1732,68916852324294334302339214),(1733,1085495066498539680),(1734,1058470171944542378),(1736,864778549764112448),(1738,94909974291527954891882522),(1740,564568668145920500156685615261),(1741,13356040359),(1742,626470506330030859573341421744),(1743,7600896314770914394139),(1745,1085496717980688557),(1746,554660008826812758685718421535),(1750,72846193360509345704984736),(1751,8412526042313250930856),(1752,788217906391621767),(1754,96768768688296),(1755,102816149790893),(1756,132504104607847),(1757,8892204445222357557421),(1758,810742502202261534),(1759,864790096045736000),(1760,58034896418080613427060769),(1761,9298244509318241452204),(1762,58035339139943329654644769),(1763,986399381686542483),(1765,101716571013289),(1769,65289410570967669760229511),(1770,139102986379445),(1771,139104395583661),(1772,1139539913509036205),(1773,842269349196808334),(1774,1058465773025312906),(1776,8855328947281171587153),(1777,1135026963334570077),(1778,8264857502583775559738),(1779,132506923172013),(1780,702645111263797276),(1781,596756016009261034817843495081),(1782,477896845173195353846318374943),(1783,1139543212648366256),(1784,788215157075591307),(1785,87971601817747),(1787,788217355763310608),(1789,940910600227007776968172994620),(1790,1139542662825058485),(1791,76170628652458287555674268),(1792,435806883542358030672054009992),(1793,76473413397078220452782240),(1795,55617118610871343442477204),(1796,71032730812578761746538634),(1797,1058470170803527855),(1799,596758131740044754020080148640),(1800,1135028616763613340),(1801,9298172442926029996188),(1802,623994626140594960057253593254),(1803,1139540462325432500),(1804,6457072074813548388382),(1805,8412728724089973784721),(1806,96768768532615),(1807,8892141388779454971934),(1809,1085496717980590253),(1810,990912328102027403),(1813,932325396946477086),(1814,8633913992795529773222),(1815,1053944579802652841),(1816,8892141388778314014750),(1817,65289410557456870878118033),(1818,1139516821147680944),(1819,72846193360509896266252482),(1820,1139544862318485692),(1821,8892357580805304238225),(1822,9298140884736309698590),(1823,1058466322915647630),(1825,1085471425857691816),(1827,326707630253518696933628729457309870325900),(1828,8302021236950171861131),(1829,101716571005067),(1830,941344690761965702),(1831,7121294485151041167390),(1832,1013428676367556761),(1833,8892199937224012447774),(1834,128104850071694),(1835,9335137998013403193519),(1836,8634058125027780444298),(1837,10551947467966604615705),(1838,72846451619424479909306545),(1839,896308694488260742),(1841,1085473625149415478),(1843,8412728729038447386818),(1845,65288783476248604570755208),(1848,716156463526002742),(1850,837756402579759239),(1851,37783211921949165929889821),(1852,114852565094406981922816029),(1853,752189109372567687),(1855,71032804604059206437519502),(1857,7600761199081552486428),(1858,72846414644858892733243558),(1859,130305752514731),(1860,9298244509314483323048),(1861,981899631557959818),(1862,7969808679346279465096),(1863,16175112368),(1864,7084252339176946802713),(1865,995415378242396298),(1867,720663362090942603),(1868,788217906391654539),(1869,9335137998015013798062),(1870,1139516820946149533),(1871,932341339932188702),(1872,936862533691826311),(1873,37783396492986988307562525),(1874,8412526041763293757582),(1875,8412584591307564245134),(1876,98967590600824),(1877,117111814414470),(1878,8892389113699277291697),(1879,119310971953354),(1880,8043492070650799120522),(1882,72845492303137862524829848),(1884,68915893012529460567990440),(1885,72846488553454369823391887),(1886,103366643605651),(1887,8412728729038312980637),(1888,124806650757288),(1889,1135039055613829232),(1891,1008911880117420065),(1892,68727329415222),(1894,581900130816564151434351984796),(1895,8670843516337842946223),(1896,113813010628689),(1897,990912328102273181),(1898,76471679362586950310699038),(1899,8265010643666361106462),(1900,131951999377438),(1901,139104060145844),(1902,626459019985033346628990541982),(1903,66195846802871445708161179),(1904,9298240006267967250602),(1905,13023964332520536506428),(1906,16107421726),(1909,11437499272096421175318),(1910,8597119600882410184863),(1911,810742502202212376),(1912,846779546028318867),(1913,1026919682631098536),(1914,927840490828922958),(1915,1916975),(1916,8043618172539943247899),(1917,86446239720617418101612558),(1918,96768767647783),(1919,1008905284121591904),(1920,47153494062834282639663137),(1921,702645114417979425),(1923,70729023428980979902242951),(1924,4219246330294658346999938901188744),(1925,8707921672962785812686),(1926,1008893188151312417),(1927,564558995374124356240726499467),(1928,98967590600806),(1929,1085495067438088337),(1932,12765556771658043711519),(1933,1135030266232520905),(1934,873792346222944394),(1935,2398328957001978265617),(1936,1085463728873529489),(1937,869298093786661009),(1939,9335137998013805895825),(1940,932341891634372743),(1941,1013416029702013070),(1942,122408351372412926619615298),(1943,842257802512687243),(1944,123315045737123898500644930),(1945,1058470171944280203),(1946,846779546430816403),(1947,932347937874485393),(1950,788217906391629969),(1951,1058442681200550027),(1953,1058466873409659027),(1955,87421711687819),(1956,1058466322915647623),(1957,117570471193471488694116358),(1958,1085496716705767594),(1959,8671019173767150166217),(1960,1013428677307007121),(1961,68917073725751215135105169),(1962,8412728714190879137937),(1963,18136064199188363872485390),(1964,11437733493362508881970),(1965,117570471175457090184601610),(1966,68917073743772762751893657),(1969,936862533222195342),(1970,8855274888140710928435),(1971,626470506071744914045481230512),(1972,128104917229738),(1973,68917073743777711762563266),(1974,12765583798204147130397),(1975,1139543212648267893),(1976,932341340804661275),(1978,11843327642267988451354),(1979,9335137971074227364009),(1980,869291496448450713),(1981,1085489020795371696),(1982,1139543212648169648),(1983,1085491220019667089),(1984,1013430876330533009),(1985,123709823778905),(1986,1085495068646301872),(1987,76473450448213247899746464),(1988,932341891298746414),(1989,15237424986082553323551),(1991,72845455256526777952116878),(1992,139104060121269),(1993,9335065932722649694272),(1994,1139531116543754394),(1996,79170139054095),(1997,16108044394),(1998,1966314),(2000,1135026960918650973),(2002,4888538615858992838079762366996633),(2003,96768164479022),(2004,70427898814747242390536340),(2005,14020088509750865256508),(2006,1589803107410591770),(2007,9335110970919289036994),(2009,16108044494),(2010,1687599),(2011,1058442131310518414),(2012,564566551271195428713596698780),(2013,1139541010738053167),(2014,1139541008456212510),(2015,16107814959),(2016,1062978719373934731),(2017,9298140877039728304144),(2018,8265136755452319170704),(2019,8855419025868774957083),(2021,123314123386407213708361757),(2022,878307490922766367),(2023,66196547657538609962229900),(2024,65289742819552418518474886),(2025,1062978719843836077),(2027,981886983952621703),(2028,981886976972283931),(2031,8264983604474263158880),(2032,1414190210337841178),(2033,62265546463902608049389646),(2034,702640713217089569),(2035,8154420235271450837128),(2037,113262583201849),(2039,810742502202245148),(2040,1080962878159519856),(2041,8265069192108703334433),(2043,9298212975316300472413),(2044,5111711971772808855189187672096916),(2045,8265069192108837552161),(2046,8043618171440365453455),(2047,864778000343957537),(2048,72846451628441024945823924),(2049,6862891410292029530143),(2050,139104395731117),(2051,9334921798841265389721),(2052,3579078221848289452046),(2053,8043618172539877081231),(2055,129207985717422),(2056,1008893188419747873),(2057,8670956114573656211590),(2058,869297544030847121),(2059,8855301930079440609313),(2060,87421711753355),(2062,711654513232846881),(2063,927825092632322126),(2064,837753100084912186),(2066,810742502202146832),(2067,54408008319310178454085665),(2068,1139516820207952017),(2069,9334921794991900827800),(2070,1134990677303369817),(2071,1134992876058189917),(2072,869293696008462448),(2073,4543737650481146651058823999266847),(2074,7600761203479598972961),(2075,8855139800492855271457),(2077,869295894763380881),(2078,68917073743775511530954897),(2079,1085473625686122641),(2080,9298140900131283918875),(2082,581900130890490747562029564038),(2083,932333094467510411),(2084,435805674616520401644369838214),(2085,76473450407667105881620661),(2087,8043618171438351753274),(2088,16107651130),(2089,9297870667660967288857),(2090,8855148809893817745441),(2093,981870487519322139),(2094,76472970819353783991550112),(2095,1966286),(2098,16913350780),(2099,15034073184),(2100,16913121404),(2102,131953476337832),(2103,4564077006535383658608659358941318),(2104,15704997946),(2105,15704752156),(2106,15705260122),(2107,8264852999535111446559),(2108,981853445089402973),(2111,869295894897729693),(2113,76472970819351583290286225),(2114,1917134),(2115,1139534415279677597),(2116,15033311328),(2117,16107962464),(2118,869290946692645017),(2119,981871590654828571),(2120,1139516820207960209),(2121,16980140178),(2122,1966200),(2123,864778000075071521),(2125,9298240006266692165771),(2126,80273610948721),(2127,131951194357894),(2128,58035339135439730027274273),(2129,1008911879848984609),(2130,6789108968389117878408),(2132,1139531116342124698),(2133,864777996719628321),(2134,58034269170230913495998497),(2136,62871558931738411075223692),(2137,1139532216457429020),(2138,15705047104),(2140,128652659474566),(2141,8892384605701536342214),(2144,13825949754),(2146,1135035759427330109),(2147,1134992874849968189),(2148,15704768542),(2149,9335115471766177423515),(2150,1008889889078911009),(2151,1085496716705276043),(2152,47153494035810483368894497),(2153,716156462586454049),(2154,1031429878388105249),(2155,1013397337870090382),(2158,13960339651),(2159,120960977428627),(2160,626465367804920604102992543777),(2161,11585253399457786454071),(2162,8892357570357997478059),(2163,8855148809891133005857),(2164,702645114417717281),(2165,10551749296938616569873),(2166,105565598990393),(2167,123709555343393),(2168,9298023790048297885727),(2169,8892384605702140330191),(2171,8634062628074497925258),(2172,972892981723054215),(2173,44131105699797613446176793),(2175,8412728727934975844506),(2176,68010047292624768894943367),(2178,123709823377561),(2179,1013430876934512799),(2180,8855279415932480438384),(2181,76472970819346636159336608),(2182,113812004266123),(2183,76169447916700388346265752),(2184,113810125045895),(2186,113810192195719),(2189,1058470171273437386),(2190,7121276475151249309848),(2191,16108044367),(2192,517286689366230118061172669833153459150879),(2193,8634085138376321482785),(2194,58639802126322834567553158),(2195,102815008792729),(2196,4612095886679368613917),(2197,878307482668359705),(2198,12482723887),(2199,113263121064073),(2200,13825998912),(2201,14631419994),(2202,6973707025061889966239),(2203,70428083376767420421308561),(2204,1013428676904624273),(2205,123708548259985),(2206,37887561961831118702683090136088150169),(2207,1008911880251736097),(2208,128657894522976),(2211,7084401006900166336668),(2212,3894655970672827581642032573849633),(2213,1085491218744877209),(2214,67706967188404633487999009),(2215,869298093920854161),(2217,596754805902741688888528666657),(2218,123709018079385),(2219,7158178969948368552070),(2220,792340264944765192415425789984),(2221,8154303151577884762267),(2222,792349332072929274772731658272),(2223,1013428676904345745),(2224,72846082639478968474411041),(2225,8855446047466539458593),(2227,9335137998013269033148),(2229,138554170261628),(2230,132506520657966),(2231,27808651491857247890653213),(2232,837755300987322429),(2233,986395533261389980),(2235,2398324453952576544793),(2236,8892344067806392090784),(2237,8855419042361449373723),(2238,10551803340134145040398),(2239,8412584595705207955609),(2240,792352656692724705340707766304),(2243,1085497266461343889),(2244,1058466323049865370),(2245,62870636662092568835793031),(2246,68915893003516213932064921),(2248,8892357587951122882713),(2249,12987070831177367224352),(2251,65287897906425678936473735),(2253,995394484165582994),(2254,873804443132747949),(2255,76472970819346635487961241),(2256,14161445043),(2258,9335079445720152088721),(2259,15705309280),(2260,1139540460647653546),(2261,9335137998015013806255),(2264,129205704024239),(2265,8412584595705812050080),(2267,1008909682435948601),(2268,626470506330030856275813327042),(2269,72846193360509895662207170),(2271,76473450479728548679901355),(2272,96722736381154319414001696),(2276,1013430875927601309),(2277,9335079428127496331421),(2280,76473450479729097831727248),(2282,9335137998015148032176),(2283,981868287690530839),(2284,2398324455051618361358),(2285,76473229087284363452235929),(2286,87421241901089),(2287,62871263855890825760309384),(2288,1008893188150968353),(2289,1008911880251703329),(2290,9298167939323516395550),(2291,1031447472856350753),(2292,554655172533157426116802183201),(2294,869283248500162584),(2295,1013426478417846350),(2296,13960241230),(2297,869295894897623185),(2298,932341340871843987),(2301,7637821337461775802507),(2302,113813212414094),(2303,2535585955985303143781221217329166),(2304,66195846811884692344004763),(2305,869298093518168209),(2306,1139534414742806685),(2307,87421711753363),(2308,132506990543048),(2309,299616551934913580619228512281),(2310,1013430876934512797),(2311,1414215499172503594),(2312,9298217465177468952718),(2313,13873086573691184054388),(2314,869290946961055897),(2315,1058442681200779432),(2316,927828394523099279),(2317,131954281152569),(2318,626470506330030860124707995828),(2319,96718677800160054364004384),(2320,564562320288991114303527608456),(2321,9298140911124588765262),(2322,8006643616849647968390),(2323,7748434236364347834515),(2324,792729752960090246),(2325,1135009371148263485),(2326,1687672),(2327,8265010639266368323617),(2328,8080538682834816122944),(2329,8264929567876005888033),(2331,8264843959344669401113),(2332,76473450479740094760296642),(2333,1085495068377850032),(2334,58034195383254618657267743),(2335,623992811276126011666770133146),(2336,1368201),(2337,10469908508),(2338,87421308977272),(2339,716158662482206859),(2340,5866744738157469376545),(2341,1414224295198343194),(2342,869282149794168971),(2343,8412584596254762442899),(2345,8043649713130699866247),(2346,106113543676051),(2347,1053900593431257113),(2349,106113543577735),(2350,869295894494969993),(2351,56826339632434347766923404),(2352,1085473625619013777),(2353,8043712767375585828999),(2354,120407194837145),(2357,1058466322848104595),(2358,129204361617547)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577808 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x45c73880330415 0x23d4112887301da 0x2c406f80e301ca 0x13c10988ef11f2) (w 0x2b02019c08f100a 0x232409d89e51cc6 0x76409a88971b62 0x39c4109820b0066)) (q (w 0x2d447540b1809e 0x39c410581db0162 0xcc04788050426 0x13c10980f3009e) (w 0x23d48c886a88163 0x13c0588873044a 0x201447888f911de 0x84c31340b1811e))) (q (q (w 0x23e447781c5016b 0x2c40278033027a 0x37c5228c9c81bf 0x84c47788f9038a) (w 0x2c40278033027a 0x894073887281bf 0x4d405880df11ea 0x84c04788050066)) (q (w 0x23e475f4033809e 0x23bc662804f11de 0x23e684821311f2 0x3274295853d1325) (w 0x23bc47c86250c52 0x23e047804f0426 0x23ac4028a9310e5 0x23d411c82370442)))) (q (q (q (w 0x20ac0278213011e 0x9647a940338066 0x96c693920c809f 0x32742fd8754811f) (w 0x1892047c25b011e 0x1a7447840b19b32 0x1de43f786ea81bf 0x2cbc273850a81c7)) (q (w 0x14d478991870c62 0x1a12072c0bf065a 0x5a073ccf70606 0x8ac41940ed845e) (w 0x1fc208bc92510ae 0x1cd48ae411d9eea 0x1b7c4f6844482db 0x3fac4b9892702e7))) (q (q (w 0x5ce1e3817282eb 0x15fc0be8c191fcd 0x12dc33186d082ef 0x1c5c38d8ba90fae) (w 0x153c1e383c50262 0x1354030838f021a 0x73c47285b10fe2 0x1e8c3e8877703a2)) (q (w 0x1dbc3b687690e52 0xde40c683ff07c6 0x4361ab91d480c3 0x73e1da826d0765) (w 0x327a0ebd22f1445 0x42b44a341db8856 0x48820f2c00b0022 0x180402681e9802a))))) (q (q (q (q (w 0x479c1098015192a 0x40a0f9d1e31446 0x4a119c35f0116 0x5425683d507ae) (w 0x7b408f8aaf04db 0x32847868093026a 0x18040f9843101ce 0x217a08fc00d0426)) (q (w 0x7ce4c588850436 0x38ec23f804d23bd 0x4e4136435f86ce 0x2541b5c35f02a2) (w 0x1ae21c7c00d002a 0x10e61b3868309d6 0x10e40f9838f20ed 0x44fc07382132022))) (q (q (w 0xdac80e438f823e 0x10e404a838f1102 0x44fc80880e703e6 0x84c00a800d023e) (w 0x238c0228182823f 0xf541eb800e86d7 0x60c2158d00871f 0xdac3c4838f08a2)) (q (w 0x3c221b5c5770afe 0x38ec23f835f009a 0x21ec440901d06d6 0x10e41b381f3023e) (w 0x44fc07382132022 0x12de1c7845886d7 0x1356538821b0f51 0xd7c7f3802f1c01)))) (q (q (q (w 0x25426a800b008a 0x39c1b59077096e 0x40440f983670872 0x7ce08f8213227e) (w 0xd7e5388225002d 0x238c004836308a1 0x24c0f6813b06be 0x47c10981c9193e)) (q (w 0x26bc21886010be6 0x72607386e503e6 0x84c0e4838f08a9 0x72607381f30862) (w 0x84c0f9843122a5 0x38ca0e4c1c906d7 0x214856802f0b4a 0x84c6d2810103ce))) (q (q (w 0x478c02681f3023e 0x16948f144399446 0x60c7dd8f9089ab 0xa946df813b09aa) (w 0x89c21c835906ca 0x288c8f1804d0466 0x29c221cc21303e6 0x79c042817b02ae)) (q (w 0x55c7ef900a89df 0x10cc09d8e8d03da 0x369412883651dfe 0x13411985f309de) (w 0x38ec21c821323c6 0x47c0f2847f1446 0x7240f985ff0c02 0x478c0f2847f0b4a)))))) (q (q (q (q (q (w 0x18042ff811f0392 0x135423f41c983e6 0x7cc2ff887b0c02 0x465c06a42338392) (w 0x79c0428e2b1c32 0x3e4206ac1030202 0x38c41528e6b1f7a 0x13411980d506b2)) (q (w 0x84c51191e31c76 0x72443d847f023e 0x3560f985ff0c02 0x1e22080cd491ca5) (w 0x40425b845111c6 0x354218836b01ce 0x7cc08f82130392 0x43542188aae81ab))) (q (q (w 0x3560f980d51316 0x4534080d08d1b79 0x1f640eb82131536 0x1a54218821310e2) (w 0x217a08fc0d51116 0x29f20e4c83b042a 0x17e40e4809b042a 0x84c60790770bea)) (q (w 0x1a544c841c983f2 0xa9406a822103af 0x17f48f18431229a 0x21020f9c1f90392) (w 0xa9406a81f30d2a 0x17f48f18431229a 0x227a06ac1f90392 0x7266f98f4718f2)))) (q (q (q (w 0x478c3a5892b103a 0x1e420f9c5fd0426 0x31e464f82a50d2a 0x495421887d91e8e) (w 0x1a7c74d89b08467 0x94615283450d36 0x3a7c1918d3b1bf9 0x9465ee825106ae)) (q (w 0x494c107924914e1 0x3184128436b8426 0x3548e5836b0862 0x495421889e50bfa) (w 0x84c1198e9d0be6 0x20ec11b881484a3 0x497c02e44339316 0x9440d08e9700da))) (q (q (w 0x495474e82330866 0x47c21885fd0426 0xa9202ec5fd01aa 0x8ce74c811f8d42) (w 0x25c2128c15916cd 0x8e410982331be6 0x251c4c582c112ca 0x1d2c0f990cd0472)) (q (w 0x17fc300805d23c6 0x8e491b405d8bfa 0x7cc748892a83e7 0x2f348af41f38e96) (w 0x20bc7c982291012 0x45c7ff892f10a6 0x8ce02e81f30bf2 0xb0641d822b10bd))))) (q (q (q (q (w 0x43a41608bcd2105 0x45c0f985f90466 0x20da119c05d1ffe 0xb06408885b0452) (w 0x2132219d01d1101 0x76c3ec90370d2a 0x21320edc2130856 0x83c81a80bb0d42)) (q (w 0x10e6109815911b6 0x12de07c82c31aa9 0x1bc0ed902706c2 0x10e43d480af041a) (w 0x8b4814821318f2 0x35402e85090866 0x2b2c53841db8466 0x450221ccc791702))) (q (q (w 0x361405d82e31bba 0x94453888db041e 0x10e621c8c792052 0x1a6c4c78b090cdd) (w 0xd5419544d5909a 0x2334106807909aa 0x84c0ed8439015e 0x35402e85090866)) (q (w 0x17428482ed0466 0x20e4114885c81ab 0x142406a8f031026 0x19fc583405d80ba) (w 0xf5c1ea8eff115e 0x2bdc70341db8dca 0x1164217842b1dfe 0x55430d81db08aa)))) (q (q (q (w 0x48920edc05d0426 0x5e40be90d3057e 0x84c0aa861b15ee 0x3fba119d0111d8e) (w 0x8ca21cd0250462 0x84c22a84590856 0x2062119cec700ba 0xa9434d88630462)) (q (w 0xf5421c8a9d0cfe 0x40440ed823307ae 0x142402e82131d8e 0x150c34989a283b7) (w 0x168c7a8862912d2 0x84c2fc85f5234a 0x2552119c05d2276 0x17d42a191ef0d26))) (q (q (w 0x174109823322aa 0x1a54152423383b6 0x13be1c990e089ab 0x14a60d481ad112d) (w 0x29c22a3ce551d49 0x152e06080c71b82 0x227a0a2c3790289 0x8ec44f4569a1a2)) (q (w 0x5e22b5c01714e2 0x28647b64047808e 0x246c43288ff0ff6 0x17d61e384448b6b) (w 0x1152300c3f91805 0x181e1f984f5040a 0x226a30dd1b11d9d 0x24ea315c1b3036e))))))) (q (q (q (q (q (q (w 0x25a2331d22b177a 0x18e434e84bb1476 0x18f431d847d08ee 0xa2c1478f111292) (w 0x2934442467f8522 0x12ec34f916c8d53 0x252423e84770c72 0xa44145828f1e22)) (q (w 0x1b5634b899a8da3 0x2c9c0cb86a9201d 0x19ac42584b30596 0xa2c31c82911792) (w 0x18fc37a83f908f6 0x245454b85c70c7a 0x1b544cf46a992f6 0x77c0f185f30d52))) (q (q (w 0xa3c14886d1086e 0x2a5c31e863f0dea 0x25a446b811e83bf 0x1b544cf8bc90986) (w 0x181431c828b0522 0x18fc37a81df084e 0x11f454b867f0c7a 0x30fc48a41df88f6)) (q (w 0x144c19888d712f6 0x3a3c1528bc90986 0x1a7c4cf89690d6a 0x18e434b869d0976) (w 0x18f431d847d08ee 0x231c33f898b1292 0xa2c1478f1103be 0xa443688dbf0522)))) (q (q (q (w 0x40920efc28f0516 0x1ad44b4823b0a6a 0x1b4425d869d1b7e 0x11dc31c82911e22) (w 0x18ec23e828f0516 0x19fc4c589490c7a 0x1d7c58941df83be 0xa3e20d84568517)) (q (w 0xa4654585e91519 0x29c2014c2590051 0x288c0598477a15a 0x2cc297850a88f7) (w 0x3bdc263878a88fb 0x1ec0f744bb8d3e 0x77c23e44c780e2 0x142e113893488fb))) (q (q (w 0x1816331922b120d 0x18e623c85711ab1 0x18ee4c0869112f9 0x18f64098fc30c29) (w 0x1e2231fc25303dd 0x94c615466386be 0x84c263913e8cff 0x1c4858847e898f)) (q (w 0x2ce059847d097a 0x5ae0f6816b1811 0x2ce0ef852f0165 0x119c2a981c50a1d) (w 0x15c40e2447d83be 0x119c13086a70c52 0x352400744bd83be 0x5aa354c1df1a96))))) (q (q (q (q (w 0x30c926416b84a6 0x33d416f8f9c8187 0x3c3a368c0c5000a 0x2ab41ab8795071e) (w 0x1b4636881df04a6 0x10b426f838f14b5 0x1cc036816b1f3a 0x3524630851116d6)) (q (w 0x77c36882a504a6 0x5ae002815d0b1e 0x57436884bb0549 0x32b20b5c00502d6) (w 0x3efc15244df83be 0x5ae0b5905e8da3 0x30222a2c1df0a89 0xf5c52d46d589be))) (q (q (w 0xe3a3aac2530e37 0x5ac3aa86d5155a 0x77c002815d04a6 0x77c90a8dae82bb) (w 0x334c0ef900082d7 0x11fe0ef847e8dab 0x29e23aac1df1419 0x77c53f47d183be)) (q (w 0x20160ef89f28faf 0x2a7a40ac1df1549 0x77c5c6481d83be 0x212e0ef8b249077) (w 0x712426c1df1711 0x77c5e641c583be 0x1e660ef879890b7 0x4a37ec1df0df9)))) (q (q (q (w 0x77c007401383be 0x260ef8008801f 0x331242fc1df1195 0x77c4e8487183be) (w 0x225e0ef8cca910b 0x328a464c1df11b9 0x77c64a48cb83be 0x23960ef8cf091bb)) (q (w 0x2e0a47cc1df1b11 0x77c6b1491583be 0x25260ef8c38925f 0x38da4b4c1df1c35) (w 0x77c53b497183be 0x200e0ef880292f7 0x36ba317c1df0c5d 0x77c753498b83be))) (q (q (w 0x266e0ef8eb89327 0x3bca4cfc1df1ea9 0x77c68349a583be 0x22860ef88a09357) (w 0x16124d7c1df1ecd 0x77c516458583be 0x1f6e0ef87da937b 0x2a12237c1df08dd)) (q (w 0x77c69749cb83be 0x27960ef8bc293a3 0x2eea468c1df11a1 0x77c75f49f383be) (w 0x28660ef90e4941b 0x3272515c1df2215 0x77c71d4a2d83be 0xe1e0ef83869477)))))) (q (q (q (q (q (w 0x3ee2521c1df1d49 0x77c6ce4a4583be 0x29560ef908294a3 0x40f22abc1df0aad) (w 0x77c7c34a5783be 0x277e0ef89de94b7 0x44f2535c1df2321 0x77c60b4a7783be)) (q (w 0x29ee0ef919e94f3 0x383a53ec1df21fd 0x77c8d94a7f83be 0x2a2e0ef91a4950b) (w 0x12b217ec1df05f9 0x77c29744ad83be 0x2a4e0ef91b88a5f 0x37aa54bc1df191d))) (q (q (w 0x77c8bf4a9f83be 0x28f60ef8a3c9543 0x476a552c1df20b9 0x77c46a4aaf83be) (w 0x1a060ef868091ab 0x234a471c1df11c5 0x77c66a48d383be 0x1fae0ef87ea9567)) (q (w 0x487255ec1df1cfd 0x77c24f4abf83be 0x2b060ef918c893f 0x493a564c1df1ed5) (w 0x77c5e84ad783be 0x2bae0ef8f5c95bb 0x316a353c1df0d4d 0x77c67e4af583be)))) (q (q (q (w 0x19d60ef867495ef 0x48e2252c1df0949 0x77c6d64af983be 0x18260ef86089613) (w 0x1f8258ac1df1a6d 0x77c22747e183be 0x760ef801c889f 0xf258fc1df23a9)) (q (w 0x77c06e403d83be 0x1ac60ef86b081bb 0x28fa500c1df1401 0x77c07a4a3f83be) (w 0x13e0ef804e81eb 0x2c2047c1df011d 0x77c08640b183be 0x2c960ef91ba821b))) (q (q (w 0x9b20f4c1df03d1 0x77c1c7426d83be 0x2c9e0ef8e66871f 0xb9a0efc1df0a8d) (w 0xdf22a3caa91afa 0xdf61ab8457083a 0x59a59cc4711d11 0x1aae26b81650d56)) (q (w 0xa9459ec69f110d 0x48546a48100967f 0x1184360410184a6 0x1e7c4a046c188be) (w 0x35240b5479f812e 0xfe458f416b8f2a 0xf1c22485f50662 0x23747b781728f2b))))) (q (q (q (q (w 0x2c7c253864907f2 0x2dfa35bc6770d6e 0x3c62230c45f08c2 0x212a5a2c45f08ba) (w 0x5241f38831030a 0x2f0433888790596 0x130c71f8f490eea 0x3dc443c47759e66)) (q (w 0x25045a2cb450b66 0x1a740a1893d0eea 0x1d9c38787a31dd6 0xde423087d50fa6) (w 0x31844a5845f08ba 0x366c50847758006 0x1b025b3c0cd1a66 0x45643bb895b0ff2))) (q (q (w 0x3822360c45b0446 0x1b0443c926d16ce 0xd4c8d5895f0b56 0xd6440583571246) (w 0x318446b80d70d76 0x1dd448482dd0006 0x202e34e893c8d83 0x382c36089410986)) (q (w 0x31844a587751212 0x1acc018880a8d83 0xc6630894b11ae 0x239433881852495) (w 0x11745a247758986 0x1dd44a0480b88be 0x50c49e852d1016 0x1c3c3d18eeb0d3a)))) (q (q (q (w 0x11843ea87d30ece 0x1b04018890906f2 0x11864a5800318c2 0x1184296c69f119d) (w 0xc435d44619296 0x256a018c2dd1ed2 0xc41ab8923078e 0xc4296894a8063)) (q (w 0x3d3c4a0403188c2 0x215402b91290cb6 0x3da44af82530596 0xd5c7be86bb08b2) (w 0x11744ad83c71246 0xc448484610776 0x33444af46c1927a 0x262c57e842b0ce6))) (q (q (w 0x1e7c72a477586ae 0x1dd402b8def1526 0x84c129887910aa 0xd5c56384590dce) (w 0x256c6b483c71246 0xeec22f845b08ba 0x144c018890908c2 0x24f43608531128a)) (q (w 0x20c41e5895a8063 0x252c34e84610062 0x116e65292088063 0xc64a580310a59) (w 0x252c0188697129d 0xc434889528063 0x32e44b840319296 0x23b222ec4750bce)))))))) (q (q (q (q (q (q (q (w 0x107c79a40318062 0x25ac62f881688bf 0x14b64f481fe88c3 0x31b4261911b1e91) (w 0x1dd66308c108d83 0x1e7e0ad815914dd 0x202e6f78e5515f9 0x130c288858b1075)) (q (w 0x170c69681be8b17 0x28440b782a69063 0x11fc2a989149077 0x376c6648a4290ab) (w 0x1e3243cc2dd02de 0x233e8f18fff0a8a 0x3582472c5551a2d 0xbfc4d248ed8a6a))) (q (q (w 0x245614392169213 0x20bc404821d10ed 0x44ac419478d8f1a 0x540f2483390f6) (w 0x249411d880c9247 0x291c374493d928e 0x231a4a0c5cd2326 0x231e6a58d491a8e)) (q (w 0x20824a2cbf910b5 0x88410e89970a8a 0x252e4b0889120a6 0x27524a7c22b0fe1) (w 0x69451e49538622 0x256e1ab824f221e 0x2a924afc54d0715 0x322a4b8c24f0bce)))) (q (q (q (w 0xb845b749e99866 0x221c02d88609423 0x26344dc89991162 0x102c6314a478062) (w 0x27a455f4aa58bbe 0x2afe1a986ba93d3 0x2a661da8a9903f9 0x3372308c52f0c21)) (q (w 0x2d1620d8d491542 0x9545ba82c302f9 0x24d2161c1350b46 0x1c143e24b6786aa) (w 0x84269806705f6 0x16c40e886ef0222 0x1c9c3f781fd1912 0x1ddc3bc89d714ca))) (q (q (w 0x206a088c0310baa 0x86c10b89911516 0x1f16432888b20aa 0x1a041f3809709f5) (w 0x17ac33886690596 0x31ac2618a090f8a 0x61400a8f9d20be 0x6cc44581a9024e)) (q (w 0x23fc0dd891b06f2 0x206a27dc00318c2 0x86c10b89910fc2 0x1f16432888b20aa) (w 0x3e723e0c7c10ca5 0x12144264a09a312 0x447c350873c96d7 0x13ec2ac8a0896e7))))) (q (q (q (q (w 0x52410f8a9089f7 0xf547f84a09878a 0x22f43f84b7f87ae 0x2e0e27d905e917b) (w 0x417a2d4c5a91459 0x2e264ea814f158a 0x171c50991051321 0x2e365c4819f1706)) (q (w 0x293c7e884a30b21 0x4640a78b918b46 0x2e4e5c48007024e 0x2e4c5ced1f513a9) (w 0x236c40d4b938492 0x21948b18231126a 0x3344ea4ba99322 0x29a42cd4bb7966a))) (q (q (w 0x153c28f851d00c2 0x58c00186150b6a 0x246c4c089a11172 0x24d447f88651706) (w 0x33444a40618062 0x308c4ea416393aa 0x1fec0b180611036 0x6140af8bb7126a)) (q (w 0x2e3400391091236 0x2e4c5d484f71322 0x417c5c4814f033e 0x284c81b861280c3) (w 0xf140c6811c82c7 0x90c49a88650ff6 0x47648d8213049e 0x67c11f8ac50675)))) (q (q (q (w 0x5644a7844910ca 0x23fc1e2821320be 0x2e6219dc0611082 0x2b140c2819f0ff6) (w 0xcec3bb876913aa 0xf7482f8159126a 0x58a0cfc8ff0006 0xf9c4f1876f0f62)) (q (w 0x26440668cf50596 0x27544c08865031a 0xcee53489c482c7 0x4740cf925502c5) (w 0x260400383dd06f2 0xc03088411706 0x2752030d05f11fe 0x1845ce411d807e))) (q (q (w 0x18682f811d1236 0x3e7208ec2131be5 0x2baa0cfc9d51076 0x16a612a80b10b52) (w 0x29e22dac015133d 0xb0c02984730952 0x16d42d1815116ea 0x16d600a800704aa)) (q (w 0x26ec1bc8ac31235 0x1a8434c8523054a 0x1494276896f0142 0x271431383cb0eaa) (w 0x87442d859d141a 0x284058905e8143 0x206c47f89c3002a 0x18444585b51082)))))) (q (q (q (q (q (w 0x2bfa050c0150a8a 0x14964d98c611986 0x1be468d8c450d0d 0x1a1e2fe81a7084e) (w 0x246c8bd83791531 0x317422f8b86929f 0x14940d385fd0d0e 0x96440d8f1f054a)) (q (w 0x96c49a83c5129e 0xe4405082131082 0x222c4e188ff0b6a 0x3332050cb8300c2) (w 0xf9c203866500d6 0xde42018b990792 0x21944d0891b129e 0x3f1c0fe872f0ed6))) (q (q (w 0x31847058f9c8807 0x16cc25989c50806 0x7f43978acd1302 0x222c5c180a11f8e) (w 0x992201c31100c2 0x141c20e8a2b109a 0x382c76687bd017e 0x2e0c00a8007033e)) (q (w 0x3e744d980a100c2 0x2524420419fa0be 0x67c4a783cb2436 0x222c00a8c6120be) (w 0x100c2a68b8300c2 0x2b0c4dd419f938a 0x100e25986730cbe 0x100c3748ec31389)))) (q (q (q (w 0x175462385b11236 0x21944c0819f138e 0x1cbc3f78acd0ed6 0x2e0c0508fc703fa) (w 0x67e4ea80611116 0x2b044e28a691235 0x3d447df82a506aa 0x206c54589c70b46)) (q (w 0x439c82a8217126a 0x260400a819f0426 0x18444580a110ca 0x70c472419f9706) (w 0x1414369883b0706 0x155409c85910b06 0x542d186211592 0x2e0c4ea8509000e))) (q (q (w 0x67c1c8905f0286 0x67e05080611116 0xcec48d8cc31f39 0x70e6308981138e) (w 0x27540e1819f1f39 0x2865c180a110ca 0x189a06cc0d903a1 0x1c120cfca790bf2)) (q (w 0xc438341c38062 0xe0e018875c8677 0x1e0a201c03108d5 0xc455544078062) (w 0x1496018878e88d7 0x6422c1c0310dfd 0xc403f41918062 0x16d6018863280ff))))) (q (q (q (q (w 0x3cb22fcc03118e9 0xc479846338062 0x16e018805a8cbf 0x3d6a053c031014d) (w 0xc47a546878062 0x1bfe0188fca8da7 0x44a382c03118ed 0xc40cc41138062)) (q (w 0x158601885608333 0x2b22cdc0310b35 0xc417940ad8062 0x916018824485e7) (w 0x1aaa383c03113c1 0x449c44540318062 0x24d48b19017044e 0x3143c846ab9322))) (q (q (w 0x1e0e0fc90768ebb 0x5723c7c1f91df1 0x1e0c219415d801a 0x1ef630789588867) (w 0x20a24accdc52141 0x125c22e4829807e 0x25be5938fae88bb 0xe8224bc49711a9)) (q (w 0x3c1c71643a1851a 0x26063728dfa91ab 0x1bea33dcdd90cf5 0x1e0c4ed46fb849e) (w 0x23e454b8d708f07 0x44002910d18c2 0x218a062c0c5098a 0x487c4df44c58d1e)))) (q (q (q (w 0x270447e89331232 0x276e57b8ef6938b 0x17943fe803d181d 0x3bda4f0c5e912f6) (w 0x3141528c61152e 0x11c62388056818b 0x41124edc9db0549 0x31413d80c51e86)) (q (w 0x160c2354a8b9a5a 0xed459d837b08d7 0x211c2d18be286f7 0x211a54bc2131296) (w 0x884410893b118e 0x265c3898225044e 0x1c4a54bc891152e 0x44bc2c848c7918e))) (q (q (w 0x11fc7a885711fce 0x201446391390c4a 0x231e54b821312c2 0x43c4113804f132d) (w 0x201444888c71276 0x258454b894b108e 0x12745ba8c3c809f 0x17a451685f70952)) (q (w 0x24ec4cb920d007a 0x85c111822510d6 0x211c402804f1042 0x84c4b08a971296) (w 0x25ec314404f9122 0x127c31348c78c4a 0x2a5e27b8ad11297 0x24ec4cb8b0b14d9))))))) (q (q (q (q (q (q (w 0x2b4c198851315a2 0x45ac34784431772 0x24840db83110d32 0x27040d0886b036a) (w 0x92457a4a6da4da 0x2b0677083269557 0x2b0e580869d1b3d 0x2b4629886b31e15)) (q (w 0x2b4e8608ac31ad5 0x44c2575c5e71915 0x36c43c84ad395a6 0x210458d823d0342) (w 0x160c4458105028e 0x1fec1fd87030d0e 0x10fc45c89a11236 0xf8403483e2828f))) (q (q (w 0x26444cf8840887f 0x439c67f8227043e 0x1fee49a888b12aa 0xf9c1fd83fd1999) (w 0x7fc397876b1732 0x3dd4223499f86f2 0xf140a4894e95ff 0x253e0328ccc878b)) (q (w 0x124c00d85cb0ac1 0x59c0b286130c2e 0x18c3b287210f62 0x88429183b51532) (w 0x65401840638292 0x28c430986170036 0x1c343d8816703fa 0x6e0a482210e42)))) (q (q (q (w 0x6542e586bf1829 0x1d5c2c1840306fe 0x15b409987170e32 0x59424c801f0216) (w 0x42e1c6822102ce 0x172c248837b0225 0x184c30b81950046 0x275c3da81fd1462)) (q (w 0xe34085871d0e46 0x1d943b886e3076e 0x524031801b0fca 0x20f200dc5990442) (w 0xf6a011c817046e 0x11645ec86bb058a 0x42e2c1870280c7 0x3d24089c4c31515))) (q (q (w 0x18e1ab80628267 0x1d2c0b2c21317b1 0x2ec066880e86f7 0xe3673d8d7486ff) (w 0xdfc40791f5208e 0x100c34e80228807 0x8dc0af82131e06 0x13dc5ec91308807)) (q (w 0x13dc11c91308927 0xadc65889b28933 0x2ab416a911e8a47 0x124c24c85231316) (w 0x2ec11c82130656 0x124e349869d0806 0x218224cc35916cd 0x1a7434984990926))))) (q (q (q (q (w 0x124e2018239045a 0x148e46d80351ae9 0x214c81a91f523f6 0x8e4116815f0426) (w 0x47d482385228ac3 0x81c0ee903e8a47 0xac01a905f01f2 0xae29183550176)) (q (w 0x24fc01581610419 0x2ec1aa832b0a46 0xd646c89268057 0x100c24985610056) (w 0xd2015c2390426 0xcb41aa84990d26 0x8a103c2130176 0xcb41ab881b0d22))) (q (q (w 0x81c851823706fe 0x57c30782390056 0xcb492a8df68047 0x8c349881b06ae) (w 0xac10390a31e06 0x8e411b815f0c1e 0x222c29a80628047 0x3c3457191e10d22)) (q (w 0x183c109802323c6 0x3fa011c22102be 0x2f467d853503ba 0x27544b58367207e) (w 0xae152869f0d42 0x193407f83090129 0x14d41b38c9f219e 0x40d481b8863017a)))) (q (q (q (w 0x8b40af82130056 0xa9434a86a1123a 0x24c41108023167e 0x8c152869f0472) (w 0x411c924820e8057 0x256109815f1e06 0x2540649255002d 0x428c781880f208e)) (q (w 0xa943508b3f0056 0x57c11b82210046 0x209a011c60f0426 0x84c823802324aa) (w 0xac903878a8057 0xa9434f8213208e 0x43a015c213222a 0x35d40a98e1d06ae))) (q (q (w 0xac06691f5041e 0xae0118213208e 0x417c04ac35702d5 0x49347f1820e821f) (w 0x43c52582a50d42 0x1a4c3c8410f85ee 0x31c903816b914e 0x3de2060c0950182)) (q (w 0x2ab46a48ef506c6 0x30415286a11f7e 0xac08782f70183 0x203a015c0230426) (w 0x1c6c3be410f8d26 0x3c341098aad1a92 0x89444541dd8c1e 0x89440b42079036)))))) (q (q (q (q (q (w 0xac0ee82070d22 0x81c34a82a50202 0x183c0158f0d03ba 0x10b421490248057) (w 0xf8418d82a4840f 0xd7472184568443 0x3c0c38d83d50872 0x2d0a116c2130056)) (q (w 0x84c42c8a1b02aa 0x205a11bcf031abe 0x10e41d282370462 0xa941ae86a10d3e) (w 0x8b4373845908aa 0x357c78182130e36 0x1a4440b422d8056 0x2cd211bc22d1036))) (q (q (w 0x1a4c1528859019a 0x8dc11888650d2a 0xac6af8f03045a 0x1a4c01a82a48057) (w 0x35d201ac9350d2a 0x8b68238a1b23ea 0x40646d88df3002d 0x8c67638a230426)) (q (w 0x286c00b814f1045 0x3b1c5118213208e 0x8c415286a1101e 0x183c01580230e96) (w 0x8c6411889e829f 0x2bc480c8db11919 0x8de7638a230426 0x8dc5f68a1b0461)))) (q (q (q (w 0x8ec0aa8a230426 0xac3a58a23029e 0x222a0a7c0230c1e 0x2dc8a442318a16) (w 0x2244113893a846f 0x462c04290ac844f 0x300484b821301fe 0x28ec3078a23046e)) (q (w 0x7963078a2303ca 0x1e2a11bc3c312a9 0xc26152823b8d3e 0xdfe2e68a531441) (w 0x2a340c285c713f9 0x144c1bf89430b8a 0x25c05f814f23e2 0x2f5c44d8a710a22))) (q (q (w 0x42e484f8a6f05ba 0x119423184672126 0x9dc49f8d770f12 0x1e2c34e837f8612) (w 0xa461488ba68807 0x10a654685f322e5 0x23fa21cc2df1f81 0x5420144639eca)) (q (w 0x126632186c28927 0x41e2285c1491531 0x148e91190690d3a 0xf9a285c3cb0a15) (w 0x142a2b0ca2716e2 0x148c27c456d86f2 0x318482f897d13d2 0x28d42fa44f98d3a))))) (q (q (q (q (w 0x3bf41f345839732 0x190e3b2876f144e 0x193616587b31625 0x19c2a7859708d5) (w 0x3db4309861509a2 0x1e8c3d881ff189a 0xeca235c5cf0e1a 0x114c19383bb052a)) (q (w 0x2e641f383f90596 0x1afe1bc87650ede 0x20b2134cfa504d1 0x1b9e48f90212416) (w 0x171c2e68c8b1241 0x24a40cb89068e33 0xd2c1a48a228e3b 0x357c6f681008697))) (q (q (w 0x423422b83550696 0x11474641018426 0xd640f2434b82ae 0x1c86801887483cb) (w 0x1c8e2ac81a92311 0x40ea3abd1f30549 0x17345ae477d9622 0x20b4423819706f2)) (q (w 0x1ece1fc841b0862 0xc3d9821308ad 0x36c41b8825108a 0x1df477783610066) (w 0x183c7868023203a 0xa941aa837a86c3 0x183c1b08f0d0d2a 0x40fc42043618046)))) (q (q (q (w 0x20943d98f0d06c2 0x21140018033203a 0x8c30780db106e 0x183c1768f0281b7) (w 0x84c159802a85db 0x8e06d802305da 0x29c206dcdf31305 0x37cc061825116be)) (q (w 0xbb634f898c8567 0x29c41b580c7023d 0x37cc0d181a50342 0x84c159896501b6) (w 0x34ac58342b38046 0xa94106807700ea 0xacc10582511d32 0x29c2159c0230426))) (q (q (w 0xf746c28de517c2 0x3cfc8d3436198f2 0xd9c0eb436b86aa 0xdec25b904886f7) (w 0x834037836b054a 0x8a44098c79015e 0x8c17c82b310ba 0x47c4b2436b8426)) (q (w 0x94410788db0176 0x2174114881306d6 0x8c17c82130566 0x2954468894484a3) (w 0x443c1b38fbe8567 0x71c05e80150566 0x1a84453436b8a32 0x1a6c3db8af706f7))))))))) (q (q (q (q (q (q (q (q (w 0xc441098acb04f6 0x1194698837a896f 0x12dc1b58df30a8a 0xdae1098c7904a2) (w 0x8340ac80bd06f5 0x31e4128836b1756 0x361411d436b8426 0x8ee109836b18f2)) (q (w 0x384c5ed85431f7d 0x2fac1598d3100de 0x444668f471702 0x8ee12882130476) (w 0xdae403822910a1 0x12de40b822910c1 0x14662ce8a0d15b1 0x8dc3bec08f1f69))) (q (q (w 0x1a7c25b86a10d2a 0x234c1b184aa896f 0x292443891790b42 0x8a443244ab8a62) (w 0x12dc17c48239036 0x8ee11d82510046 0x12de410822910d5 0x13dc255853123e1)) (q (w 0x21a4114881e904f 0x11946959084919b 0x4400a800b0806 0x8ec1528d7711a3) (w 0x1a6634c8a0691a7 0x229c14282810cda 0x138c414827b0806 0x216c51f8add09da)))) (q (q (q (w 0x210c0478df30b42 0x20a40b544e39536 0x18a42fb85e90f32 0x23c42184e3220e) (w 0x8a408744e39be6 0x443c1ab88232486 0xfc46984e300ba 0x8c17c823b054a)) (q (w 0x17612891070426 0x29346b8909b1ae9 0x231c93191f5019a 0x313c02e84ab1456) (w 0xa9401f82510426 0x490a02ec8d30476 0x208c00182c114d2 0x189c03184b7164e))) (q (q (w 0x233401f836b033e 0x8c17c803309c6 0x8ec15288d300ba 0x83a031c21304a2) (w 0xb0602e82130b12 0x3ecc2d0859d1191 0x2064114886286d7 0x443c191868f0cde)) (q (w 0x13b441182c106d6 0x2a9c03185370eaa 0x138c02e859d10b6 0x94401182f90426) (w 0x234c11d82a5007e 0x2cb417f832a80bb 0xd5405d85450566 0x234c02e82630fb2))))) (q (q (q (q (w 0x94411d82a5007e 0xd54887405d8426 0x490c82a40638a8a 0x3fbc16282b71c2a) (w 0x18c0779015042a 0xd5402e802305f2 0x98c10987d9073e 0x1f5c31240638a8a)) (q (w 0x67c29c853f10b6 0xf6a031c21300c6 0x4400a84031b96 0x1f641cf80630016) (w 0x2032031c21304c6 0x2042077c87b043a 0x3d5c0c2819714fa 0xc9c19682cb012e))) (q (q (w 0xadc20d880707f2 0x67e103834f08b2 0x115c1ab86931035 0x8740a4880f033e) (w 0x3bc04782130066 0x18c607802305f2 0xd5c558419f80ba 0x21c2103c08f08ae)) (q (w 0x393c1a78ab1003a 0x3bc047819f040e 0xbe41098063181e 0x186a00ec05d0046) (w 0xca432940638836 0x422432082a1092a 0x1f7436186df0dc2 0x3bac3b0875f0f9e)))) (q (q (q (w 0x265c00186cb06f2 0xaa44ca902b0796 0x244432e82f90512 0x18e8d3835500c6) (w 0x18c845911d1961 0x10cc44083550292 0xcc109801d1e1a 0x7602e802305f2)) (q (w 0x74152802305d9 0x1a8434a823680c7 0x7415280630a8a 0x67e00e84d480c7) (w 0x168442d861f17f1 0x44e430f420790f6 0x1892103c2070c4a 0x44dc91d421d928a))) (q (q (w 0x41541b3854314f2 0x85442b821d033e 0x84c0318433040e 0x18e02e802305f2) (w 0x8c17c80ef0ef9 0xa940318f0d181e 0x417a00ec05d003a 0x176047802394d6)) (q (w 0xa4c3478aad12a9 0x35246958e5112a2 0x4400a84650806 0x1762d1805d0016) (w 0x29da031d24310c9 0x39445408f9d1fa6 0x84c31486250466 0x2084534880718c2)))))) (q (q (q (q (q (w 0x18c10b881f1022 0x18941198e110c3e 0xcc00e805d0b46 0x85c08740ef8426) (w 0x27843e280631562 0x168c31288b301de 0x3be109801d00ba 0x43e002838f20dd)) (q (w 0x67e246884d0d11 0x67c47181570715 0x394432d8d8b021e 0x209c236861f17c6) (w 0x3bc3cc857f0ae2 0x1894314805d1166 0xc109801d0b46 0x150c7a8905e80bb))) (q (q (w 0x174077c5a30c52 0x1f0a02ec213003a 0x1a3c503410f85de 0x26941b390311dc2) (w 0x67c4c58744833f 0x427a0cfcd4b0862 0x24009819f193e 0x352c6a386a91e22)) (q (w 0x741098d4918c2 0x36f410d8efe833f 0x2fc7db42079fde 0x1a3c1528965131e) (w 0x81a10ac6950d26 0x7410992031e46 0x88210bc19f00ba 0x1d9c3878b13028a)))) (q (q (q (w 0xc1bc8d190fee 0x405438987210bbe 0x112c103888f2122 0xcc10983bb07ae) (w 0x220410b83f9003a 0x5160cf884900ba 0x514109835b08b1 0x3b5c76a843a843b)) (q (w 0x87410b819f00ba 0x720a2c01d028a 0x1740cf82071a8e 0x216434e8860840f) (w 0x461c833821b043b 0x174185835b028a 0x85e10b8207033e 0x5140cf821b00c5))) (q (q (w 0x8544c84145842e 0x1741038217028a 0x5141ea8cae828b 0x86c4324207803a) (w 0x5940a242159116 0x1a5410a8990828b 0xa9402e819f040e 0x1b0a0a2c14506aa)) (q (w 0x21ea0b2c2970e7e 0x2c008801506be 0x1740a2922e833f 0x238c0238008840f) (w 0x48cc5a1404782ae 0x57433142158426 0x514808801d02a2 0x40cc727415d80ba))))) (q (q (q (q (w 0x85e808842d07ae 0x1740a282150039 0xc14147421582ba 0x114210dc0471fae) (w 0x8861eb8179057e 0x2440f48e5f1099 0x198c09382210026 0x7dc037821b02ba)) (q (w 0x404400e821303e2 0x1be103805d028a 0x49720a7c14f05d9 0x40440378ad707ae) (w 0x84c00e805d028a 0x137c1c7925c8437 0x10b4023821b0cc6 0x1740a2901100de))) (q (q (w 0x86e109801d040e 0x57410d821702f1 0x84c037842d008e 0x1740a29011003a) (w 0x6a4331406f840e 0x26aa10dd011035a 0x14410d863f11be 0x57410b8b4302f2)) (q (w 0x74109842d008e 0x81c02e81452022 0x2c7423f405180de 0x20140bd8049005a) (w 0x86c0ab80470122 0x1bc02881f103ee 0x67c808801d0426 0xb6103805d028a)))) (q (q (q (w 0x1262d281571ba5 0x115c33184db071d 0x85c25185910ab2 0x57410d84ad02f6) (w 0x225c2f885a50092 0x67c808801d0426 0xb4103805d028a 0x156c186826c80a3)) (q (w 0x34d42c881ed1c2e 0x169478d84a30862 0xa92037c47308ea 0xf5c10a8091829e) (w 0x74109806f00a6 0x81c02e81452022 0x1be0ae8051005a 0x169431788851d5d))) (q (q (w 0x1bc016819f02f6 0x7402e814502ba 0xb547d9414f8426 0x244103898b061e) (w 0x22141eb86bd029e 0x5ec40284f309e2 0x5e410b802d033e 0x81c109815d00de)) (q (w 0x53e00e805d028a 0xf5c0a786b90cb1 0x2014278888502f2 0x574109806f02f6) (w 0x1740a2819f003a 0x77477f414f805a 0x422c0eed01106ba 0x1bc0bc83d7029e))))))) (q (q (q (q (q (q (w 0x81c00e821302ba 0x514015805d028a 0x7b45a28fd680df 0x11c2168051060a) (w 0x5148088213040e 0x53e00e806f00ba 0x180c69a86390b21 0x142458c3b100a)) (q (w 0x57602488dd02ae 0x1740a2802b2115 0x7dc7e28b3283ef 0xcf40ae80030d96) (w 0x13c0a784510776 0x11c024842d11ba 0x171c028806f02ae 0x404400e8213005a))) (q (q (w 0x81c02e8145033e 0x11e1b181dc805b 0x146004800f0cc5 0x4d410980471a8a) (w 0x514808801d005a 0x84c531820700ba 0x5148088207008e 0x894448404780ba)) (q (w 0x3022037c9971042 0xb409a8051085a 0x1740a29011040e 0x42340484051803a) (w 0x7402e81450426 0x514015405180a2 0x115c5508ee08057 0x85c0158c61234e)))) (q (q (q (w 0x404402386e5040e 0x144109805d028a 0x11c0eb402b803a 0x48cc457405180ba) (w 0x81c1098051054a 0x14602e81450056 0x24622b836d1c2d 0x11c1eb80510202)) (q (w 0x10c422a813d040e 0x514015806f2022 0x74016821300ba 0x3de41eb8e068057) (w 0xc22016c1190026 0x2a243cd80731436 0x2474e87cc808f 0xb402380d311c6))) (q (q (w 0x2a243cd807302aa 0x242028ca83008f 0xa1c2178ad50bfe 0x350c028804703b6) (w 0x11e109801d0056 0x2d2a028c0cd0181 0x1440e38f0112e2 0x42346d8802d0526)) (q (w 0x554023803f153a 0x350c544879b00e6 0x11e109801d0056 0x2f4028cfb50549) (w 0x1e6c0aa80471846 0x11e00e802b0426 0x17660481d91685 0x5e42d290d31465))))) (q (q (q (q (w 0x2f6422a83a502fa 0xac0aa82130f36 0x1be00e83d50512 0xfc846805d14e9) (w 0x1e2c34f82a50eae 0x115422c8303005a 0x2a243cd807302aa 0x112c193874480bb)) (q (w 0x1a6445340918806 0x2ec41a483571582 0x24422b869f054a 0xa9c10984030f16) (w 0xd244ea409187ae 0x2752060c45706ba 0xc2c17f832715fa 0x24400980c10896))) (q (q (w 0x1e6c0398c61054e 0x1bc02e83d71512 0x74109802b008e 0x16bc6488b48808f) (w 0x1be89a8a8480bb 0xa940aa8b5f1f69 0xac023879b018e 0x34ea00ec213003a)) (q (w 0x3240284005800a 0x8a4429402b818e 0x83a023d0e91012 0xae0ad82130056) (w 0x2e415286a11ff5 0x24604680fb016e 0x11fc00484891655 0x2de005808d0116)))) (q (q (q (w 0x1141a581710301 0x2e60ab801d0426 0x84c05c86291445 0x478a05cc02b003a) (w 0x84c05c80c18c52 0x30205cc02b003a 0x306015801d0426 0x188c51681e70091)) (q (w 0x4f405b40498016 0x1141a5818102f6 0x3040ab80491446 0xac00e82130172) (w 0x124314913e8093 0x126015801d0426 0x1a7c05bd0ab1319 0x11404840b9854a))) (q (q (w 0x168c402913f1446 0xac005801d0426 0x15143c640498092 0x1248f180919ffe) (w 0x126015800b003a 0x1ff42d18a2d0c49 0x74109878d1446 0x124254802b0016)) (q (w 0x4062a28ffe8183 0x74060804523c6 0x242022c02b0016 0x306015800b003a) (w 0x17a4516855b21f1 0x2c003813d0c4a 0x3042d1815702f6 0x18920a2c0450426)))))) (q (q (q (q (q (w 0x3a340bd81452336 0x84c06081570b46 0x3382060c045000e 0xaf468982a50cae) (w 0x28ec0c0834b07b2 0x84c0ab817b027a 0x288c89f91e3008a 0x2c00e802b0182)) (q (w 0x1a4405b40458092 0x167c51d81458ff6 0x30451191e3008a 0x7401580490016) (w 0x15640d485be8057 0x1147128476808b 0x11600e913f0056 0x1a8411881e50549))) (q (q (w 0x3fec51190670d26 0x11406285ed003a 0x7489f802b08ee 0x225c4028e328093) (w 0x12400a8151026a 0x44fc8f180450be2 0x13a022c01d1446 0x5442ac81a909de)) (q (w 0x12600e913f23c6 0x602027c227132d 0x13407c82bd0b1a 0x10d4402847f001e) (w 0x13042de813b027a 0x21426381ad00ee 0x12402784770be6 0x44fc8f1802b0426)))) (q (q (q (w 0x114232801d1446 0x13e34787fa8093 0x11fc02680fb1476 0x1dc2608fcf2246) (w 0x478c10980850992 0x119400e8a23227e 0x225c02681e880ef 0xe647fc40c18be2)) (q (w 0x156491380c103e2 0x84c03b8477026a 0x288c89f91e30056 0x1de3728465003a) (w 0x1dc0d681a908ed 0x7489f80450092 0x168c01440458056 0x88c10f80170136))) (q (q (w 0xac00e889f0f12 0x84c0d68a7c8053 0x1f82014c0450052 0x747ff87fd0022) (w 0x12491e87888093 0x114015801d0052 0x3ffc3f087fc8053 0x1702024c015003a)) (q (w 0x156402485e90352 0xd2014c0450052 0x178c584896921d2 0x84c3128be30c52) (w 0x227a01ac01d022e 0x2c9c52b8e4921d2 0xac01a859d10b6 0x5545f881171596))))) (q (q (q (q (w 0xd600e82130416 0x168c1528f511f69 0x5c04d8d871846 0x48c43d4822f0456) (w 0x7401a81b7034a 0xd61098acb0056 0x8bc8128d3102d5 0xa14141828110e2)) (q (w 0x16dc2dd92310f52 0xac00e81b7034a 0xd423382131596 0x8ac6c3820a808b) (w 0x84c565802b0f52 0x1c045c090e88093 0x2022024c2130092 0x1c0404d82291702))) (q (q (w 0x740248853113e 0x1261098acb0056 0x17a48e48a0115b9 0x154c02280490e02) (w 0xd6109803508ce 0x8e43a58d871631 0xac00e8a71113e 0xa401a82131596)) (q (w 0x84c5c090a2808b 0xd400e804524ca 0x15a453840458052 0x3b1c0aa8209015e) (w 0xac00e804503e6 0xa401a82131596 0x6942b48b4a808b 0x2b2c01a8045036e)))) (q (q (q (w 0xac00e82130052 0x554611811e8053 0x7cc76380bd1fe6 0x554109820f003a) (w 0x36a01ac01d03e6 0x1eda022c0350426 0x83c6f9854b123a 0xd4015801d0426)) (q (w 0x5543de8d908093 0x100c69d4077803a 0x167c7e8855504f6 0x722060c4750056) (w 0x1dc02480c10f7a 0xd4014801d0426 0x12601a8f47008a 0xd4060cf4700ed))) (q (q (w 0x12405e820f008a 0x2f48ee40458426 0xafc02a40498182 0x4fa02ac0fb01fe) (w 0x13ac02a40c18342 0x30406a86031e36 0x55403b80af010a 0xdea03bc02b0426)) (q (w 0x308c15280c18056 0x7408e889f0f7a 0x1dc92380490056 0x36c01a8029008a) (w 0x15aa022c0350426 0x3cc00e802b023a 0x11400e90a30426 0x11c04d4035806a)))))))) (q (q (q (q (q (q (w 0x3a6482386d0808b 0x37cc0158235002e 0x84c53c40498426 0x684044851880ef) (w 0x43ec44f40898b46 0x188c2d180830112 0x7410985fb1be6 0x11c04140898056)) (q (w 0x112023c01d0b46 0x11c3144045803a 0x22403b40838426 0x34ac85c40778106) (w 0x1dc00884650806 0xac10980831be6 0x361c2d18b2080ef 0x249440682350136))) (q (q (w 0x309a041c01d0022 0x168c58d8c7d0d9e 0xa0411a809b1b0e 0x7444f8017050a) (w 0x84c6f980830056 0x2c6c4388e468113 0x29740248ce081ab 0x26c28c80d5145a)) (q (w 0x3a5c1528b1b00da 0x22474c81a1208e 0x20c03b801d0426 0x16442828b908093) (w 0x1cc0e381270232 0x1140aa8c7d0416 0x84c03b8049008e 0x11601a80290056)))) (q (q (q (w 0x5f4025828507b1 0x3f442ba856f0aaa 0x74299853f12d2 0x168c59082130056) (w 0x84c2d1862902aa 0x12679082a4808f 0x229c20186a102d6 0x8ac350885880db)) (q (w 0x5405a8a0d15e2 0x289403682a5003a 0x26c01590ef0b12 0x13a402a4073808e) (w 0xac10985a110b6 0x2f4698862908ca 0x1ce023821300e6 0xa0411585571fdd))) (q (q (w 0x7444f82850506 0x1de1098a170056 0x20e0ac85550671 0x2c3434d866d140d) (w 0x100c14282830502 0x2ec152808304f6 0xac4b48a5500ee 0x1de29f85430a66)) (q (w 0xac03b801500d9 0x427203bc5330136 0x167442d89a3002a 0x14e429f8e8b00ee) (w 0x11c03985330a86 0x11401a80290056 0x28946f88f3c8053 0xa43688213015e))))) (q (q (q (q (w 0x1ce01a80450a86 0x168442d808700a9 0x4401591550c52 0x1ca02ac213015e) (w 0x11401480550a66 0x442a24029806a 0x2ac43498732806b 0x7401a871521ce)) (q (w 0x1e4201ac5430052 0xcc00189cf0142 0xce0158543006a 0x5445ba82c31c99) (w 0xd62d1802b0426 0x1e2400b8223113d 0x29ac3498cfe802f 0xac01a80170022))) (q (q (w 0xcc43e878d0ffa 0x2da019c01d0052 0xcc022cffb0d3a 0x512019c01d0052) (w 0xa400e8a230a6a 0x442d440558066 0x1e343fe8035002e 0x7401980550a66)) (q (w 0x288a019c0290056 0x74109878d22aa 0x1ce01990ee80ab 0xa9203bcd150549) (w 0x395432d4083817e 0xa941ac80bf0d76 0x154348869f0ff6 0xa403980b70066)))) (q (q (q (w 0x7a423b4087803a 0x21c239804d1766 0x741098073227e 0xa401980550056) (w 0x168c00e80b880e7 0x13a043c02900e6 0x279c07f912306b2 0x2341098087017e)) (q (w 0x248c2d2859f08fe 0x168c89f803300aa 0x13e014801d00e6 0x13c8f188330201) (w 0xcc014801d00aa 0x1564198090809f 0x1ce014801d23c6 0xcc043c21322a9))) (q (q (w 0xa400e804500e6 0x1ac43a24029809e 0x21409d81690206 0x1161ac82a48067) (w 0x12c08182bd0301 0x4ec20f81ec809f 0x6ac16b83f280e7 0x22c2118bbf08ee)) (q (w 0x478c014802b0426 0x22600e8a23227e 0x3fea045c3650a75 0x1a3c891861116e6) (w 0xe1404586ab0143 0x248c109859f100a 0x3c02581ab001a 0xa451191e30112)))))) (q (q (q (q (q (w 0x288a057c01d227e 0x44fc0d589230142 0x1aac006838508f2 0x3c8f1804b0116) (w 0x84c89f8a230112 0x3fea045c029003a 0xa948f486a108f6 0x84c0c18e4b057a)) (q (w 0x288c8f1804b001a 0x2ce24280b28143 0x12740278033016d 0xac050813d08fe) (w 0x22400780af0116 0x44fc0d580731446 0x248c109802923c6 0x12c45b94033803a))) (q (q (w 0x11fc0598ffb0066 0xe1404580a1027a 0x248c511802b015e 0x6ac039800f001a) (w 0xa400e91e3227e 0xe1a007c0890426 0x4c02590a5057a 0x54409a807303de)) (q (w 0x84c0078477034e 0x44fc8f180290056 0x22400e89231446 0x4c1c088e4801f) (w 0x4d4719804b08fe 0x20140f481a702a2 0x3c042808d08ee 0x44fc51189230112)))) (q (q (q (w 0xac00e821323c6 0x3c4314400f8052 0x100c27a40338b46 0x23401981e91cd6) (w 0x3c2d1802b0426 0x4212019c029083e 0xa142328d2b1ea2 0x107c0198bbf0806)) (q (w 0x168c014802b0426 0x3f3443d4033801e 0x18942468d34809f 0xac1098b311ea2) (w 0x3a340be804d0052 0x13c1428151026e 0xac00e82130066 0x48f2019c00f0b46))) (q (q (w 0x100c1c28cb722b6 0x54407a8968809b 0xf6430f804d002a 0x84c89d86250c52) (w 0x168c014802b003a 0x25a2027c033001e 0x13400a81511fce 0x44ec31286290c3e)) (q (w 0xcc014802b003a 0x3c2d1804f0096 0xd431440338426 0x168c01987fd002e) (w 0x3c015801d0426 0x5e007801d00aa 0x44007815f0121 0x26a019c01d002e))))) (w 0xd60078033010e 0x150c49386930ff5 0x7400780350a66 0x6b)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,114),(2,8670987648019868237959),(4,98967590600839),(7,15033679905),(9,98967590600851),(11,10604331041),(13,164713282907300581937537245383196120678425),(14,1581089),(17,1013423178876428441),(20,1523745),(21,1105953),(22,3914950763908629046410987923751059),(24,25577393817150391245278141298661327990851740188678),(25,10603470873),(26,86871149903905),(29,4239536166933935209913535662506119),(30,8301971694054998024345),(31,12550791327),(32,8892267506061763010702),(34,132503030603822),(35,8301750989632421576737),(36,1085460979356147758),(40,1687726),(43,76171218835662161023672476),(44,9335137981520191914160),(45,309515236545769524621889232925),(46,309521584070553929409513275418),(47,4649849668905177246855952763819621033412083729),(48,131952066846832),(49,16107405340),(54,7600774710983167918214),(55,58337533795944879548006559),(59,1085481321059459118),(62,8634058125027579355278),(63,2028369718219765427300904573444102),(64,129207784546474),(65,113809185431598),(71,1013423728632537245),(74,1085473624813707417),(77,15100739608),(78,623994626214584608232136204463),(81,8892344068353730928655),(82,71031476136694140270805023),(83,14942074387581001416719),(86,193132550029904561722414415878),(88,8302007724501284159645),(96,927821796848558113),(97,932351236409368715),(98,14698537099),(107,1085497817961980074),(108,5760432126539998129641394700165135),(109,8264862008383970091104),(110,1085481323140235403),(111,13825269814),(112,4888575735318684794046332956573725),(113,1445724207648178236),(114,623994626214472008344639209617),(115,16980517037),(116,76171219020335035117330584),(118,44131105699797613446176797),(119,123705796796561),(122,66801010720483155689808022),(126,586846450401634976841080094856),(131,1085473625216540847),(132,97318255845422),(133,247603725516224686323537100806),(134,9335137998012799221935),(135,277331515939561726010708000802),(136,3579439764158967585178246059538173872339894287),(137,1058466873409659014),(138,2028471242300489109506482273075206),(141,932347938948333688),(145,1058466322848080019),(150,1139534415279685789),(151,126034796605192810220724249),(153,1058466873409667279),(163,2676342622983798153822389905472581467275083782),(176,7158106903557298151558),(177,326708295050060751402166628039819581153330),(178,276895188119542529707702894009510433681369394770706466),(182,96722330575308749361905696),(183,1058448728514699406),(185,36574286156377732552253472),(186,62266763782352443579793440),(187,4482947376886669760739649415938182),(200,14942272545964605792262),(204,14942272559708702466054),(206,129205167054968),(224,981871590655615111),(225,1823976541990764550),(226,1013426478418354370),(228,7084270387666558787648),(231,767611684168065468537604784168),(239,1049437680969285774),(240,11745353782),(249,1008911880117485601),(270,13825703964),(278,7637740264422146023577),(283,123708145270862),(290,14315123814493904920648),(308,2687544720497975788311972217581191623578165392),(314,309521584070553915114050027549),(315,873792345753075846),(316,873796743799586950),(317,124804368777350),(319,14905419600110310195234),(320,873791246241448070),(321,873793445264703622),(322,873797843311214726),(325,15237528551280588808230),(328,1013430325769355422),(329,107214464712872),(334,5608057922228349820951),(336,194620672491619),(338,1425454),(339,11275657350),(343,427413762655321143917864083924467887513646),(345,9335065917878772686993),(346,96218677174414),(349,8634125667475641458857),(356,7416487435123968778406),(359,1008889883777048600),(360,10994736881380184383498),(369,6862972516324592582815),(370,1053937981860438154),(371,1053944578930204810),(377,3166841946426044148029137236295895989476368410),(379,13825671192),(382,98967926169768),(384,130304208887976),(388,95667310641286),(393,37782289463144991374442527),(394,3288653839),(407,927820696128839695),(409,122105197422654854925770786),(413,1841990940500246534),(415,123616834470152191827386402),(417,1139516821147631786),(418,72542670466862600565227664),(419,1103511113872875695),(432,8264983606123799126112),(436,626470506329994821430339289232),(441,871575679870109442291643645984),(445,927821796849270831),(446,8892384591956231446688),(447,770195809891303502),(449,1787984033285242952),(450,12081062034),(454,512560072930688757814973808778),(456,1013393482733314071),(457,1139534415481421978),(458,68008977151764571309482017),(464,66498631651092862805975184),(465,12766061183063787266077),(467,544759813944144032382082695302),(469,139100771705005),(470,1085491219147604110),(479,16175046861),(481,132506252238926),(482,39881261899389527615105451885873848345),(486,3914940843157395123115444261830678),(495,6491138615640113003696900110884896),(513,94018043199622),(515,1824012830304206920),(522,2515266397298923014271456770277404),(532,1139531115335729310),(540,1062978719373975691),(543,1414163272303001611),(545,96768768565387),(550,927821796849270891),(551,72846414757466477684080808),(557,132506990543047),(558,9335137998014946959561),(559,842272646657949843),(560,86445796809578780123455514),(561,1080966172868739123),(565,321026965525019457111936381779941646952060755439140870),(567,1139543210769096904),(568,623994626214408963447481245852),(574,8302021237500062253198),(575,116561924391106),(579,1085481323139809415),(585,107213860454534),(587,9335137992516986101964),(588,111829918476949987696984103),(589,127243279833567804797796360),(591,8302030243050049241230),(594,8670956122272788218050),(595,1139543212648112304),(597,8892344067256636416160),(605,932356733094903855),(606,8302007726701180100761),(607,1085496717511073962),(610,128653330358300),(613,981897982156300426),(614,8634062630277010899082),(615,1053962173263995018),(636,581897712521793177457657110554),(637,1080984320984899696),(638,132504104607790),(644,16980386013),(645,36572035410388216220696601),(653,1058466322848276615),(657,1135026966690013277),(658,1837523629186318408),(660,986374640459890742),(662,19647110820264355939172366),(663,954878033860771985),(675,579418507159745083832366629023),(677,67706930236360894014677025),(688,52178486814857015110190098567072727066),(689,57491484122092335728539755907505143818),(694,299616248301339463385859964953),(700,8892344060109743456401),(705,299616248522722925113529073690),(706,1058469622188810434),(709,1139539913039536270),(717,36271464338120168576712728),(724,1013423728632242329),(730,299613227610234533879222730786),(731,14832787611),(759,139104395944141),(762,11806461178467179749408),(764,33853944816845430664527916),(768,986391134678016061),(770,1135012671697158205),(771,7121289991997579583631),(772,8892344074403461996697),(774,554660311501097625746096128143),(780,2535600816706162261665970299076633),(782,1085491218207809689),(783,1013431425616298014),(789,8080511661237051899962),(790,1621353595046060072),(792,15637995687),(793,14942425704640249831496),(797,16107913306),(798,871585958248666644077842006032),(801,8681307118151712408278467210526746),(806,423410252229882007121058643994),(809,13282160193960348811304),(813,15638003880),(815,15053106169082507141192),(816,4237528169261099874800303179665015762296455185),(826,626471413245788021328593789104),(829,8670987630975357657242),(830,1139540458902626459),(831,1139516820946133145),(832,8744711567872341065870),(834,139104395591853),(835,14351814606019314769930),(837,1135037413930541228),(838,9298240006267967209642),(851,8302025738899793911961),(854,36574175444400737622622240),(859,42041724009302902393496153898562805792),(863,1059735010793124028277760385050),(864,76171182131347190535807111),(866,544759813427198308464242081834),(872,16107815086),(873,14351832620417824284678),(874,1085496717980836020),(875,932341340804694163),(876,1711498158918041660),(877,596758736424455115552935502029),(883,460559638075388343017011601440),(889,1139543212648267988),(893,623989789920897748814009696401),(894,1013429226861772953),(895,15052993577442286829597),(897,14315123789751604543522),(898,63140865388219903370051416335550390344),(899,517249969361716922252418954640481151582236),(900,15089887040847405711394),(901,309521584070576447955929595929),(902,3514655),(903,3547451),(904,1860050425496748082),(908,596758130190459652250454941754),(909,1085473624411078809),(910,8043645209524696244251),(911,3449113),(913,1058466322848129171),(914,932341891634348167),(915,3416349),(916,3514653),(917,3547421),(918,3121439),(922,123158187999289),(923,3547423),(924,14499591230488700059682),(925,126035128862779262621941786),(926,1058448728715903022),(928,3186983),(929,4612122915974116999197),(930,1425511),(931,14462706746241732370438),(933,1008911879848075288),(935,1917048),(936,3383599),(937,2271877479334687806636249575604240),(939,869295893890867246),(940,11806461178465904492561),(941,15705161775),(942,72543186917134474973069424),(943,3383607),(945,3449143),(947,3547447),(948,3383611),(949,3416379),(952,13872496542762679066649),(953,932356185352691847),(954,1135039063264829610),(960,3547457),(961,554663031141271729860493410335),(962,132505110650929),(963,113647919311233919278841905),(964,711649014735487006),(965,80273610948710),(967,981886983817388059),(968,1080944184179867760),(969,68460353465172287774693975991874232352),(970,792358098593123057195991621664),(971,3383631),(972,1085491219483205826),(973,87971601784974),(974,94905288935630121780789279),(975,1134994527406342268),(976,9298244509316631060680),(977,3514715),(980,702641815480746012),(984,3514721),(985,262729393459079590550726792921093025030168),(987,1053922586415644778),(988,9334921798841869369497),(992,15053047625036465766440),(993,277331515939561726010775109666),(995,711652310518538270),(996,8080606254972510920768),(997,9298244509316631068872),(999,3416435),(1000,9335065929974340403360),(1003,1139534415615557826),(1005,9335137992516851851458),(1009,11585118278274758623261),(1012,37783211994004011390222378),(1013,1085466478256726191),(1015,3416445),(1016,11806208973589243494429),(1020,3383667),(1022,864778000343892001),(1024,132505983885488),(1025,1085484072456282306),(1026,119310703411353),(1029,76473450484247539792339086),(1034,1135036313412165786),(1038,1139532216458084546),(1043,1085491219147530400),(1044,981890833384202375),(1048,66499000662538279307149450),(1053,1058448728514478214),(1061,8080606234080313499791),(1062,945868085222645907),(1066,9335038901779170918594),(1069,123709622419650),(1071,9335137998014409965762),(1075,37782326473739374294351901),(1079,8633918497494601515146),(1080,1085491220019953824),(1084,1058448728514576526),(1094,788217356501565579),(1097,132505044336841),(1098,29079742750146929419105613692732178458),(1099,995415927595483293),(1101,837749804301860922),(1103,864771402066083904),(1104,9335137985369422233794),(1105,8634058125577939419334),(1109,542278794823679445675146977338),(1115,123617277192009961460531234),(1117,1715922041670549530),(1118,284745856257174233466464870422),(1119,76473450412170705508991157),(1121,4612172457219889520669),(1123,8302021240248841289888),(1125,8302007725051442905245),(1127,7158201478599380836385),(1128,1687747),(1130,8633913992795529773191),(1131,1062978719843836079),(1132,7637816833862215655488),(1134,1139532215182966941),(1136,12886147129),(1137,869296444452053127),(1138,7859114700806605160595),(1139,1418687215110324256),(1142,132505043869831),(1148,8080606260471344087182),(1152,1085473624812920889),(1156,103915929821352),(1162,129204428857517),(1166,1425515),(1175,9335038905077571535002),(1179,131957100593242),(1182,1008913531800780833),(1184,37783211994024354503131168),(1188,9335065925025665654937),(1189,1013424279260496014),(1191,262473513392659557448776220687),(1193,1966127),(1195,8301904116411758010391),(1196,7084391982655930638369),(1197,41875570485078543574293115932027117720),(1199,534845713757781693681160552531),(1207,9335110970919221928130),(1213,8302030249097497796802),(1216,114855996346436178429182012),(1221,810744701695393960),(1225,869293696008708238),(1229,7121294495597609738408),(1231,10505725093935134790254977878926677041500148318218),(1234,98967590625448),(1235,1711498158918238268),(1237,986399382491603098),(1239,76473450416684750496833712),(1246,8892285520462017511618),(1250,96723363782131361994588192),(1253,9335038906177552965786),(1256,1085496717913850063),(1257,16107700288),(1258,1966254),(1259,3383583),(1260,19647221500728248306376718),(1261,1017933926202032302),(1262,123155503693913),(1263,76473450479738445626982594),(1265,1080987066072694873),(1266,1058469622054510795),(1268,9335137998015014060238),(1269,3449209),(1270,3088705),(1271,596758433233301089616807788576),(1272,8264979067335235330075),(1273,1013431426891710658),(1274,36574286124867380446691360),(1275,8855446048568736088094),(1276,36574286124865180886564896),(1277,981886980193509403),(1279,13909362977973501091862),(1281,1080943082252017745),(1282,788217906391629963),(1283,1053941280395296874),(1284,37783174906860529969782809),(1285,15839617219),(1286,1013431426757443741),(1287,1777718),(1288,9335137998015013806219),(1289,8855419025868775497821),(1290,8855301932278463569979),(1292,1085473625149415595),(1293,932333094467477639),(1294,37783211921946417352228890),(1295,1966187),(1296,10551947470165694996494),(1297,1008911880251637793),(1299,11437526296992653131814),(1300,15637995688),(1302,1013431425616593053),(1303,8892375595203142484102),(1304,10551974489564368805902),(1307,1013416029701980302),(1308,1139543212648366288),(1309,1085484072456175761),(1310,8302021228151058964634),(1312,1139543212648317130),(1313,810744151738220686),(1314,65893357062023359596052636),(1315,76170591488721169762705458),(1318,932341340871843994),(1319,1013397337601638536),(1320,76473450479738443814895792),(1324,1445708812874547232),(1325,9335137992516784636064),(1326,1085491219751575712),(1327,309520072249192106574746091552),(1328,309521584070549411513952895005),(1330,3383643),(1331,240188176272882659873069162527),(1332,37783396492986988307603485),(1333,1085491218274820249),(1334,9297947230505981272188),(1335,1134987379708313724),(1337,139104395993293),(1340,1013424279059447968),(1341,9335065925025665376409),(1343,72846451475300494398054560),(1346,869298094256513184),(1347,5903674258397220945966),(1348,106113543651481),(1349,8670960626971927199878),(1351,36574286084320138514333728),(1352,309519768837001462063827255318),(1353,76473450479735146286801090),(1354,1292563883072208918),(1355,76170628602887900631105648),(1356,16926990841650492131721238),(1357,869290946961080477),(1359,72846082621489861283414185),(1361,932347937941610635),(1362,309521584070576445756839034909),(1364,932341891634380959),(1365,8892344073853705904281),(1366,1085473624679514269),(1367,9335110970919087521945),(1369,8892389116998886039746),(1370,720663362091032723),(1371,842261101920067731),(1372,1139516821147631770),(1373,29319845722916825407553568),(1374,8670956116774357254286),(1375,1085495067505189033),(1377,927843788424183835),(1378,932341340804694166),(1379,1085473625686343855),(1380,8302025743848804311234),(1381,120407261962387),(1382,3416411),(1383,114363102470286),(1384,72846451619433276740608177),(1385,4178651803548210179160774310969376),(1389,1966275),(1391,123708950913169),(1392,131957100101662),(1393,13825720350),(1394,8634058125026035843231),(1395,1134992872366907451),(1396,837755299443515453),(1397,9335137998014946959541),(1398,12765583798203610259485),(1399,9298212941231439749181),(1401,19647110820264355939139598),(1402,8892344073853705912473),(1403,8670987648569691291822),(1404,9335137998014544289986),(1405,596757829361011390874142089307),(1406,132506990280872),(1407,284745856294081232413839851546),(1408,837756402579324955),(1409,132505715417264),(1410,16108044462),(1412,8892344073854377279648),(1413,1135030266030686301),(1414,1135039063399211180),(1415,1080987070167130256),(1417,11437499272096421175334),(1418,1139543211976966304),(1419,114363101986951),(1423,1139543212648005808),(1424,14497112214),(1425,37783211921949166198521888),(1426,8892344074404334502082),(1428,113813010628743),(1430,9298010295746184970396),(1431,1135037413930401964),(1432,102816753819802),(1433,596749969571990183645884940344),(1434,106113543643278),(1435,119860794843279),(1436,9298244509315087335596),(1437,13872496542212319518776),(1438,10603585566),(1439,11678236702),(1440,1134993975368638494),(1443,114363102060679),(1444,13651153631026661179442),(1446,8633913992245169733770),(1447,76170591763467142023053466),(1448,1139543212648169641),(1449,83567246254135),(1450,1013412731167154326),(1451,837753097937174585),(1452,309521584070535900715876286496),(1453,262466865186225991416331452422),(1454,309521584070553912365539541018),(1455,932333094467453063),(1456,14020088509751603503133),(1457,129207784136843),(1458,1058466322848465038),(1460,72846488503903778604712080),(1461,7748564868244553539731),(1462,11806970155047147929632),(1463,1139543212648317098),(1467,1058448728581857422),(1468,34758831188952601950732314),(1469,1139544862318485724),(1470,105563719933982),(1471,8855306451825036828784),(1473,131956093378672),(1474,120410080764051),(1477,990912328639144083),(1479,139104060407989),(1482,96218677321870),(1483,8633913992245169840270),(1484,11585073225236054728730),(1485,7157994304219489812526),(1487,9298244509316563935374),(1488,9335137992516180656288),(1489,132506722107441),(1490,66499000698578621802102918),(1491,14698438810),(1493,1013416029702013078),(1494,138552290484302),(1495,1085491220020134095),(1498,1139544860908855483),(1500,114363102093451),(1504,936862535503962271),(1506,1062978718568669323),(1511,7084401006900703273116),(1514,932356186829086879),(1516,106115020226720),(1519,9298244509318241820880),(1524,139104060383445),(1527,1058466322915647686),(1529,76473561115163589048770715),(1533,8634067138824709456076),(1534,16926990841650492131688462),(1535,62569069307998211073687698),(1538,1085497268139204777),(1539,72844938756699913473695889),(1540,869298094524833945),(1542,86446239720617418101612566),(1545,12765709902292852490266),(1549,596758433233301074223644999712),(1550,1139539913509396685),(1551,1139539913509298381),(1554,986376289995956359),(1555,557138306314228841378277933192),(1556,932333094467485841),(1560,869297543762387097),(1562,70729023424475179238113414),(1563,37782916774043986778521632),(1568,8892389113150192607367),(1569,1013416031648391321),(1570,130307229155533),(1571,940939013525403965817992208413),(1572,14020088505352482938909),(1573,16913399932),(1574,12765561280205473407007),(1578,869297544366366874),(1579,132506990280809),(1580,53332287078425),(1582,1139544860908806301),(1584,227),(1585,309521584070576447957808676896),(1586,981886983818403975),(1587,309521584070549411513952870417),(1588,1058448727440834699),(1589,76171182131347190535807123),(1590,76171182131347190535807180),(1591,7158129430352400441490),(1592,131957100331066),(1593,87421510377614),(1596,87971601719431),(1599,11806479223652350337056),(1600,269902967976462551764787347462),(1603,120410079993883),(1605,1139543212648267957),(1609,72846082531392026856136735),(1611,1139516821147566234),(1612,139104060408025),(1618,132506990485703),(1619,1085495067505336465),(1621,1085496717980950733),(1623,1085473625417654417),(1625,12685041810),(1626,130307833176253),(1627,102815746965650),(1633,9298240006267967332527),(1635,9335137998014946812064),(1636,102816485294234),(1638,262473513392659557448776220682),(1641,1085496717980852429),(1643,11806479192865622130720),(1644,11806479192865622065184),(1645,1139544860908806325),(1646,103366643843242),(1647,8634058125027579117706),(1648,12885426223),(1649,7084346957107501006992),(1650,8892398110452433166478),(1651,869295895300268189),(1652,647222),(1653,1916982),(1654,960671696029296940649682370594),(1657,132505111429229),(1658,96218677100678),(1660,96216797986859),(1665,8265123232005697019962),(1666,1103511116020621519),(1668,1966134),(1670,139102986330258),(1671,98967590600758),(1672,1687606),(1676,14020088512500852293692),(1677,1058449279075868826),(1680,896312544523829383),(1681,442415),(1682,1425462),(1684,126035128903319903525101618),(1689,936862535235526815),(1690,995414278193504406),(1692,557139514502165181710097055882),(1693,8670987648019868237962),(1695,1013430876330262673),(1700,106115020071065),(1702,15637733510),(1707,103366643761299),(1709,869296444452053046),(1710,10551947455322220896270),(1712,114363102011527),(1715,873804443132616861),(1719,873796744135131270),(1720,8633913992244431536262),(1721,102816082509963),(1722,7637740263871517638790),(1723,113812541137055),(1724,596754805238559823592804253838),(1725,833262699832230047),(1727,114363102257291),(1728,11806208973588706598929),(1729,1135039063399309484),(1730,102815075917971),(1731,87421308977176),(1734,1058470171944542378),(1736,864778549764112448),(1738,94909974291527954891882522),(1745,1085496717980688557),(1752,788217906391621767),(1754,96768768688296),(1755,102816149790893),(1756,132504104607847),(1757,8892204445222357557421),(1758,810742502202261534),(1759,864790096045736000),(1761,9298244509318241452204),(1763,986399381686542483),(1770,139102986379445),(1771,139104395583661),(1772,1139539913509036205),(1776,8855328947281171587153),(1777,1135026963334570077),(1779,132506923172013),(1780,702645111263797276),(1783,1139543212648366256),(1785,87971601817747),(1791,76170628652458287555674268),(1793,76473413397078220452782240),(1796,71032730812578761746538634),(1797,1058470170803527855),(1800,1135028616763613340),(1801,9298172442926029996188),(1806,96768768532615),(1807,8892141388779454971934),(1809,1085496717980590253),(1814,8633913992795529773222),(1815,1053944579802652841),(1818,1139516821147680944),(1820,1139544862318485692),(1822,9298140884736309698590),(1823,1058466322915647630),(1831,7121294485151041167390),(1834,128104850071694),(1835,9335137998013403193519),(1836,8634058125027780444298),(1837,10551947467966604615705),(1838,72846451619424479909306545),(1850,837756402579759239),(1851,37783211921949165929889821),(1852,114852565094406981922816029),(1857,7600761199081552486428),(1858,72846414644858892733243558),(1859,130305752514731),(1860,9298244509314483323048),(1865,995415378242396298),(1869,9335137998015013798062),(1872,936862533691826311),(1873,37783396492986988307562525),(1876,98967590600824),(1877,117111814414470),(1878,8892389113699277291697),(1880,8043492070650799120522),(1882,72845492303137862524829848),(1885,72846488553454369823391887),(1886,103366643605651),(1888,124806650757288),(1889,1135039055613829232),(1891,1008911880117420065),(1892,68727329415222),(1894,581900130816564151434351984796),(1896,113813010628689),(1897,990912328102273181),(1900,131951999377438),(1901,139104060145844),(1902,626459019985033346628990541982),(1903,66195846802871445708161179),(1905,13023964332520536506428),(1906,16107421726),(1909,11437499272096421175318),(1910,8597119600882410184863),(1912,846779546028318867),(1915,1916975),(1917,86446239720617418101612558),(1925,8707921672962785812686),(1928,98967590600806),(1929,1085495067438088337),(1934,873792346222944394),(1939,9335137998013805895825),(1940,932341891634372743),(1941,1013416029702013070),(1943,842257802512687243),(1945,1058470171944280203),(1947,932347937874485393),(1955,87421711687819),(1956,1058466322915647623),(1958,1085496716705767594),(1960,1013428677307007121),(1964,11437733493362508881970),(1969,936862533222195342),(1972,128104917229738),(1979,9335137971074227364009),(1981,1085489020795371696),(1982,1139543212648169648),(1983,1085491220019667089),(1984,1013430876330533009),(1985,123709823778905),(1986,1085495068646301872),(1988,932341891298746414),(1989,15237424986082553323551),(1991,72845455256526777952116878),(1992,139104060121269),(1994,1139531116543754394),(1996,79170139054095),(1997,16108044394),(1998,1966314),(2000,1135026960918650973),(2003,96768164479022),(2004,70427898814747242390536340),(2005,14020088509750865256508),(2006,1589803107410591770),(2010,1687599),(2011,1058442131310518414),(2015,16107814959),(2028,981886976972283931),(2032,1414190210337841178),(2034,702640713217089569),(2037,113262583201849),(2043,9298212975316300472413),(2046,8043618171440365453455),(2050,139104395731117),(2051,9334921798841265389721),(2052,3579078221848289452046),(2057,8670956114573656211590),(2063,927825092632322126),(2064,837753100084912186),(2070,1134990677303369817),(2071,1134992876058189917),(2079,1085473625686122641),(2080,9298140900131283918875),(2083,932333094467510411),(2085,76473450407667105881620661),(2087,8043618171438351753274),(2088,16107651130),(2093,981870487519322139),(2095,1966286),(2098,16913350780),(2099,15034073184),(2100,16913121404),(2102,131953476337832),(2104,15704997946),(2105,15704752156),(2106,15705260122),(2111,869295894897729693),(2114,1917134),(2115,1139534415279677597),(2117,16107962464),(2118,869290946692645017),(2119,981871590654828571),(2121,16980140178),(2122,1966200),(2127,131951194357894),(2129,1008911879848984609),(2132,1139531116342124698),(2137,1139532216457429020),(2138,15705047104),(2140,128652659474566),(2141,8892384605701536342214),(2144,13825949754),(2146,1135035759427330109),(2147,1134992874849968189),(2148,15704768542),(2149,9335115471766177423515),(2151,1085496716705276043),(2155,1013397337870090382),(2158,13960339651),(2159,120960977428627),(2161,11585253399457786454071),(2165,10551749296938616569873),(2166,105565598990393),(2169,8892384605702140330191),(2171,8634062628074497925258),(2173,44131105699797613446176793),(2176,68010047292624768894943367),(2179,1013430876934512799),(2182,113812004266123),(2183,76169447916700388346265752),(2184,113810125045895),(2192,517286689366230118061172669833153459150879),(2194,58639802126322834567553158),(2195,102815008792729),(2198,12482723887),(2200,13825998912),(2201,14631419994),(2204,1013428676904624273),(2205,123708548259985),(2211,7084401006900166336668),(2213,1085491218744877209),(2215,869298093920854161),(2219,7158178969948368552070),(2220,792340264944765192415425789984),(2224,72846082639478968474411041),(2227,9335137998013269033148),(2231,27808651491857247890653213),(2232,837755300987322429),(2235,2398324453952576544793),(2236,8892344067806392090784),(2238,10551803340134145040398),(2240,792352656692724705340707766304),(2243,1085497266461343889),(2244,1058466323049865370),(2249,12987070831177367224352),(2253,995394484165582994),(2254,873804443132747949),(2256,14161445043),(2259,15705309280),(2260,1139540460647653546),(2261,9335137998015013806255),(2267,1008909682435948601),(2271,76473450479728548679901355),(2272,96722736381154319414001696),(2280,76473450479729097831727248),(2283,981868287690530839),(2284,2398324455051618361358),(2290,9298167939323516395550),(2294,869283248500162584),(2298,932341340871843987),(2302,113813212414094),(2303,2535585955985303143781221217329166),(2304,66195846811884692344004763),(2306,1139534414742806685),(2308,132506990543048),(2309,299616551934913580619228512281),(2311,1414215499172503594),(2312,9298217465177468952718),(2313,13873086573691184054388),(2314,869290946961055897),(2316,927828394523099279),(2319,96718677800160054364004384),(2321,9298140911124588765262),(2324,792729752960090246),(2325,1135009371148263485),(2326,1687672),(2335,623992811276126011666770133146),(2336,1368201),(2338,87421308977272),(2346,106113543676051),(2347,1053900593431257113),(2349,106113543577735),(2352,1085473625619013777),(2353,8043712767375585828999),(2357,1058466322848104595),(2358,129204361617547)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577808 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3465b82db0da1 0x1ff40d588771926 0xa400b800f006a 0xd43fe80b1003a) (w 0x84c019809b0b46 0x5c008800f003a 0x168c7a887fc8067 0x7410988cf0b52)) (q (w 0xcc00b8011001e 0x187c10c8062806b 0x18943fe91612276 0x7401988cf0b46) (w 0x3c00b80110426 0x3c00e88cf0046 0xd401980170022 0x30200bc047001f))) (q (q (w 0xfc15282131b0a 0x832011c029001e 0x361401181b51e5e 0x8e1098029001e) (w 0x2d5479b90fb1b0d 0x36140118aa3113e 0x741098029001e 0x5c07640338056)) (q (w 0x227c01983950f52 0xac00e80231546 0x84c014800f1b0a 0xd844ac820a802f) (w 0x84c0f98ec702aa 0xa4007802b003a 0x8e40e44023802e 0x449c3a590a301b6)))) (q (q (q (w 0xa400780170046 0xc22007c213003a 0x3d1c0368c791aea 0x5e11f8c791be6) (w 0x35c200ec66107c9 0xa9450d8a4d019a 0xf741238ef7210a 0x36c43ad82a48047)) (q (w 0x2a22014c2471436 0xa455b87b7036a 0x8e12380231232 0x1eda014cafb0549) (w 0x395422983eb1096 0x2ce47b4897f1e52 0x27457d825d04d2 0x2544886837d233a))) (q (q (w 0xae4e0809506ae 0xac48c837900b5 0x183c4ce88b51382 0x218c011888911fa) (w 0x2e944bf402b812a 0x200c23585750272 0x52c229817f196a 0x301435d8143029a)) (q (w 0x353435f83cd07ae 0x23540c49241054e 0x267445a89191c5a 0x8c444800f12a2) (w 0x2544318357137e 0x3bdc152802b01ce 0x401c47e8f9d210a 0xa941ab802b01ce))))) (q (q (q (q (w 0x8e77b90851f3a 0x11bc29387a11379 0x167c2c38f9b210a 0x254401188050b4a) (w 0x495c41f40238006 0xd5c7ce402b8046 0x2ed435f89188067 0x3e543d886c9030a)) (q (w 0x200c30b89f90bd6 0x254407486bb0a26 0x1a444dd90850006 0x20fc1e580331362) (w 0xac4df88fd0046 0x28c44444035801e 0x1047768097008f 0x1cdc3d886170a26))) (q (q (w 0x192437187e70fca 0x1a444dd9085006a 0xf2c00789b10066 0x23f4011883f137e) (w 0xb14227402b8056 0x26ec1ab86bb158e 0x10c48a788190a42 0x25b401589511fee)) (q (w 0x33402340358a26 0x8c41f88fd012e 0x3e7427386b8808f 0x11c28684cf0066) (w 0xd430987b50e6e 0xac00785131afe 0x10c4563403592da 0x18c415380e9056e)))) (q (q (q (w 0xcb4195807d0916 0x1cdc0238f9d06ae 0x3c01a86170f6a 0xd64b6802b0046) (w 0x63401986bf0005 0x396c444803f1232 0x184c3da87b10e6e 0x3c01a88630b9e)) (q (w 0x25fc011883f11fa 0x13dc842402b8056 0x8c41f92570056 0xae77b82a48047) (w 0x7c01840238046 0x59c1db86170c26 0x275c38f87630f56 0x7e2cc83cb0e62))) (q (q (w 0x1e0437b83f90be9 0x185c4fc87b50d92 0x1b2c62e89c08063 0x147c31940338d92) (w 0xaac13f84150ea6 0xedc1788375062e 0x1e043b38b6d076a 0x2a3c37089f90fce)) (q (w 0x267445a89190066 0x24cc00786ad0b8e 0x1e12019c8630046 0x185c5b686e30a26) (w 0x1d7c3d887770fba 0x1ab44dd8eeb0eca 0xd60118933001e 0x1ddc3ee878716d9)))))) (q (q (q (q (q (w 0x17d2023c023001e 0x8043c088890c02 0x192437183150fce 0x24cc00783310d76) (w 0xdc41db89d70046 0x12e023875f076a 0x191420387bf0ca5 0x27ac3718491055a)) (q (w 0xedc02584490ef6 0xc428980470ebe 0x17642ee89c112fe 0x246401987430b9e) (w 0x26ec2e3899d006a 0x8c499800f0d5a 0xd4c31682a48067 0x191432940358552))) (q (q (w 0x336c48c8b13055a 0x1efc35d8035140e 0x135c4e0840701ce 0x1b2c32484910a26) (w 0x1b8c59d86170d92 0x1d7c4f587b10dc2 0x26743bb877b0efe 0x3c35689bb0b8e)) (q (w 0x185a01ac0231266 0x1d7c3d880470a26 0x11a025c00f0eca 0x144c36486470e22) (w 0x1d0401886f7039e 0x2c4c18b82ab0e06 0x12c4ce88b506f2 0x24cc00786ad1376)))) (q (q (q (w 0x2222023c3890046 0xa94776883f0292 0x12bc77b908502fe 0xea42898b030d76) (w 0x336c0188dd5117e 0x26ec4a880471232 0x8c499800f0d5a 0x170a023c3310286)) (q (w 0x144c60d8b2f09ce 0x271436581af13f2 0x11c4e08ff715de 0x1ab44dd85c7051a) (w 0x17d417883f90066 0x3c01a8b6d1266 0xdc41fa40478046 0x306c34f81650602))) (q (q (w 0x1f7428982a50ff2 0x6bc37089f91b76 0x2bbc4e286cb081e 0x281c07389c11fee) (w 0xfe44a8899d116a 0xd45b685f505e2 0x3c35689bb0096 0x11e02380231266)) (q (w 0x2bbc4e287a11da5 0x8c499800f1fee 0x16040bf404b8b8e 0x1a0c45088050dee) (w 0x22240a4883f0096 0x3bdc84282a51dda 0x306c32a82c7058a 0x50c2e389510d76))))) (q (q (q (q (w 0x17d41fc8b6d0662 0x12e0118933001e 0x27e436580311381 0x171c023804b0a26) (w 0xd401986ad1376 0xc60118933001e 0xa92019c2d30549 0x29443b403582de)) (q (w 0x10045ac40479256 0x2c7c2158d0e8097 0x4564152404da00a 0x15643c82a4809f) (w 0xa92031d18110e9 0xd2448a4073a382 0x21e70582a4810b 0xaba044c9f112ed))) (q (q (w 0x69c22f408b8882 0x11942018670811b 0xd346db4091802a 0x28618a83b6813b) (w 0x18e43d921f00c5 0x2e62052c4c510c9 0x24e448189cd0802 0x2ce2008582815f)) (q (w 0x25cc478921f12e9 0x42a05ac927121a 0x1ddc1f382cd07be 0x1cc44eb876b0ec6) (w 0x52c510852d0e5e 0x1b7205bca99029a 0xcc43248cd913da 0x2e636586b90d6a)))) (q (q (q (w 0x27ac66c87850db9 0x1bac3fb87f30f02 0x1b2c20080b90ce6 0xd647c780e48173) (w 0x1d7205dc535017e 0x17f469f40c18196 0x14542ed861481ab 0x19d42b9892e81b7)) (q (w 0x17bc58f84a708fe 0x194c31987be81db 0x27648598c8a81e3 0x3ce40f832f1d52) (w 0x213c7418a590f29 0xffc37c85c70be6 0x1d3207cc67707f2 0xac407840fb8386))) (q (q (w 0x2d6459181730b2e 0x120c27f40f18d96 0x70c31980a90a2e 0x12cc36382a10f76) (w 0x171c2e085c30a9a 0x145c2fc40a98cba 0x30dc30a856705de 0x36c0548abb0dda)) (q (w 0x1fe43f787b107c2 0x64c0c787690f2e 0x1ddc3bc877f030a 0xde432e8cd915fe) (w 0xcec32f40a98802 0x3fe206810a81b7 0x2fca080c5970dfd 0x2b242e188311a0a))))))) (q (q (q (q (q (q (w 0x130c14885e70fa2 0x22d406d410b818a 0xe9c21b40db933a 0x2da451d85b91cea) (w 0x19dc7be80ed163e 0x2b4a076c42915f2 0xd64079906701f2 0x7e4076833106a6)) (q (w 0x3a6c21c80e7183a 0xb2c33b866913d2 0x3b68608c6116de 0x26941a986b72459) (w 0x10a407685f31916 0x7e474d8b6f13d2 0x421468880e718c2 0x1e3c68185b081db))) (q (q (w 0x257c2d640f3921e 0x3c7438c8f910276 0xd64191882d1486 0x72c35b801b06a6) (w 0x1e543bb8a6501e6 0x247c48888e921da 0x2dbc48789131132 0x12cc74d8bc51c46)) (q (w 0x334c33b8a0b10be 0x3b46308a410986 0x173c1ff916e822f 0x2cdc0ef8dee823b) (w 0x11d4687920906a6 0x388c33b86f31916 0x237208fcc611482 0x282c5b7811f237e)))) (q (q (q (w 0x318452084c30cee 0x23d4479811d109e 0x12cc5b782cb1d36 0x47e6308a410986) (w 0x5b44c2811d10d1 0xf9c3b487770f2a 0x140490441278f1e 0x1534379859108ea)) (q (w 0x31342d981430b8e 0x1dbc38687a303fa 0x2dbc165819707ce 0x19dc505885f0966) (w 0xde46308a4119a6 0xa7c3698cec826f 0xf9c1f083890532 0x1d7c3b48a43144e))) (q (q (w 0x1adc3bb83530646 0x25e44c2897d0f2a 0xde409381371152 0x12cc2618117023e) (w 0x388c5208a0b0596 0x318433b8e9b16de 0x224c42a411781da 0x49e08b9070823f)) (q (w 0x190a09dc11719d5 0x2884296870d0662 0x65c1e38097027f 0x2641a0852c828b) (w 0x91429286870e12 0x20642e580310b2e 0x1434289853514ce 0x11bc23f855d028a))))) (q (q (q (q (w 0xde41e38a991126 0x26742c183fd07f6 0xc60cb8951116a 0x289c1f38299129d) (w 0x7d20a7c75f0ed2 0x11fc038807b027a 0x1c623788dd099e 0x1c603880dd1cb1)) (q (w 0x254441f8031028a 0x160c1fc856d06f2 0x126c3bd4031832e 0x165c02187590ca2) (w 0x26434382450e06 0x14d42408a67102e 0x25c28685110a26 0x253405b809700e2))) (q (q (w 0x1a5c41e89991162 0x15b477b82a50062 0xfe41bc83c71532 0xffc83983fd07f6) (w 0xc683a81970b06 0x1dac4cf806b07cd 0x2884296872f0682 0x1c0a021c19706f2)) (q (w 0x19c3bb86870eb2 0x14d440c8043029e 0x22d44d881450a1a 0xa941e38379133a) (w 0x65c2c183fd07f6 0x1ddc3ac40438966 0x2dc3b48703015a 0x266445883e70d0e)))) (q (q (q (w 0x10c34b8665096a 0xff40a6814b0062 0x65c2c18a9907f6 0x1d3c1e390751dee) (w 0xde408b80ed09ee 0x45c8d381270276 0x156406590b88063 0x200c4e590a90a1e)) (q (w 0x6140c48f9520e6 0x276c0fc8429018a 0x2e8c296404398c2 0x3d8a038c0970a06) (w 0xcac5a68b950d66 0x17cc37c80d700e2 0x160c1fc83ff20e6 0x10a4062811f0086))) (q (q (w 0xf1c63089db03f2 0x276c6eb82e719d6 0x1d3c06285ef18c2 0x3b408b81270062) (w 0x4fa021d0510063 0xde4038c197078e 0xc54326832a80f7 0x53c3bb84490662)) (q (w 0x26844d9807b012e 0xfec4ea83110cba 0x65c1e3858307fa 0x158203dc3790c76) (w 0x1492056c75f0ed2 0x1abc19f86150b96 0x2b43bb87ab0892 0x16542cb8071012e)))))) (q (q (q (q (q (w 0x1a4435689991162 0xf1c2c183fb00f6 0x65c4ea8d0906f2 0x10c84a908b0c76) (w 0x2ca43c840438062 0x130c06284fb0182 0x15645b5881c80f7 0x277428d909f1516)) (q (w 0xf1c03d86910d5a 0x42544ea84291a12 0x130c0628c61183a 0x7e4021908b20be) (w 0xc60188f9d0062 0xf1c3c08ce90169 0x1b2c68c8b230fee 0x43048348401245a))) (q (q (w 0x2a41e380f08087 0x1a744cc88b111f6 0x1d7c513407b8802 0x5d43bb83790c8a) (w 0x1ec05a896b11e2 0x1b2c20080430a46 0x4304834922d20ce 0x1e7203dc6a30062)) (q (w 0x1da453287ef2242 0x2a620087770ef2 0x19c24784d10ac5 0x31348c986151f56) (w 0x1da43d187b10fda 0x65c8ff80af0ede 0x100427b89851f42 0x1bba033c91f139a)))) (q (q (q (w 0x1da43f783e5190e 0x2a2a05ac7770ef2 0x1fb437785c70a36 0x3364481808b0ed2) (w 0x19cc16580b519ae 0x19c26186690ce2 0x273434f8401054a 0x31844d489b7123e)) (q (w 0x315c36f40678cba 0x19cc30a87af13d6 0x165435186e90e0a 0x22e2e689f50b2e) (w 0x193c2da851d0ea5 0x1ec44f586150dbe 0xcc404587f50fe6 0x27d42ca869f0d46))) (q (q (w 0x1c1430a408b8b9a 0x1de43bf87ef0f62 0x16542cb808b0892 0x2c8c4fa840f0822) (w 0x244c35185cd21da 0x22e48b86cb1132 0x314391851b1135 0x22ac13a8850816f)) (q (w 0x130c474851b016e 0x1a7c152808b121e 0x19c32e8921122e 0x289a05bc03100f6) (w 0x1db43b18071062a 0xde433882cb1b2a 0x3654155894e80e3 0x1d9c3878a21144e))))) (q (q (q (q (w 0xff41fd83790e6e 0x12cc03840dd8b06 0x197406e87a5189a 0x53c3bb4071854a) (w 0x3b61e3852d0892 0x208405f88ed2451 0x101c13f82a90682 0x17242da86e30b2e)) (q (w 0x37403887e70b96 0xfec1fe80ed0662 0x24141bc83c70b06 0x26b4462869f054a) (w 0x31844c389b92082 0xc403d80670cba 0xf446664071816e 0x23dc03282e918fe))) (q (q (w 0x2cc50e80a91646 0x65c2e691ff14be 0xa2a054c4010d96 0x487c0b987770c8a) (w 0x1b2c4be88f3078e 0xc4c05440dd8802 0x197403880dd0153 0x2dc018807b00ce)) (q (w 0x18140c2858280e3 0x100c2ac87232312 0x26aa06ec0c50a36 0x6145a780ed9126) (w 0x1bac3fb870f07ca 0x3744828ec90802 0x19a433886730596 0x1c465589db0986)))) (q (q (q (w 0xc46308067016e 0x2cc47a406780f6 0x24444ca89970112 0x335a038c03100ce) (w 0x19cc16580b50e6a 0x1c426186690ce2 0x19c48889970802 0x19e0188c6100f6)) (q (w 0x1c684a80a90c75 0x31ac36080c5213d 0x4144625807120be 0x19c32e803118c2) (w 0x10040b988f480e3 0x26444cb86cb0c96 0x1c44888995131a 0x4194033c03100ce))) (q (q (w 0x19c3a740318062 0x53469480da80e3 0x1de40c9818f092a 0x5cc0258a911646) (w 0xde41e3921f0166 0x100403886cb19d6 0x469c03390710062 0x14245d7403180ce)) (q (w 0x2574539885f245a 0x42544e680310e9e 0x2184535883c80cf 0x32942878e9280e3) (w 0x1be4191845d0a7a 0x19dc5058a5122ce 0x74c854407b85be 0x2ebc21b85731e16)))))))) (q (q (q (q (q (q (q (w 0x2dec64586f30c42 0x217c52d807b0a12 0x29045398e231416 0x318433b8e9b16de) (w 0x2640ff407b8062 0x2d61c88eea8153 0x29ac490875f120a 0x3a1c6da40b792c2)) (q (w 0x3e1435c88930caa 0x11242c983311196 0xf4c05b87770f26 0x25843518a6b108e) (w 0x160c48240b78a62 0x2dc302886b0312 0x26e4834869f054a 0xc4033807b1242))) (q (q (w 0x2de24b8bfa80f7 0x1f6a06dc94d00e1 0x142427b8baf0786 0x419403d8031210a) (w 0x954096407b80f6 0x3764a68861155e 0x23fa078c4a50215 0x28542d48841078a)) (q (w 0x318460f80f120a2 0x7e482f8adb1f3a 0x65c2b68d08822f 0x37441e4127a0a2) (w 0x41441ff81170d22 0x160c68440dd9f3a 0x18ec0cb812701ba 0x31840fc8c1f01e2)))) (q (q (q (w 0x3e748288adb20be 0x19c018807b1896 0x2f3c342843680cf 0x1ee22e8aeb22ce) (w 0x261206ec5e90225 0x45f462380971c7e 0x1ddc532876913ae 0x240a078c7790fde)) (q (w 0x247c03388451412 0x1cac06c917c8227 0x171c37787f70e6e 0x19cc33c86fd175e) (w 0x3c46c083310d72 0x2b7c434881f0312 0x1004298811314d6 0x19c4ae891f245a))) (q (q (w 0x38c22240d98062 0x1ba42e389d081c7 0x44e3bc80f18fde 0x192436f80f10fbd) (w 0x44c22483311f0a 0x1b2c5ab89ef0ce6 0xb2451440f18a62 0x178c4f98a2f0c62)) (q (w 0x4cc5f786710646 0x44e29884c31c7e 0x43b44f7867301c5 0x14c40788a6b0c0a) (w 0xc4372890b2182 0x3c603380d90d96 0x72c7f081970e0d 0x150c24a82650bf2))))) (q (q (q (q (w 0x1fbc4f586210dbe 0x18d426e86250ed2 0x1de43bd85c70aca 0x2c8c07185930eee) (w 0x7e4470804b19ae 0x1b2c32e86a30c1e 0x3e0c05c41178802 0x2b4c137810e824f)) (q (w 0x13742e381270a62 0x1de43f786eb0dda 0x100436586a319b2 0x3332087c3d1079e) (w 0x3e6403282e912ce 0x3ed456181ff07ca 0x3ea432d412d83f2 0x182c70881430afe))) (q (q (w 0x3104089413b981a 0x4b486e813b13b6 0x97c3fb87370e1e 0x19cc33c86290dd6) (w 0x1ae409386bb0b26 0x19743728c610172 0xf3c1dd84010d96 0x4b205cc33107a2)) (q (w 0x1b0a089c7370e1e 0xbd43e1827104e6 0x1fdc37586ed09ba 0x14c42a181130faa) (w 0x1a8c0fc810f0172 0x45c20086cb0cba 0xf3c018806701e2 0xf0a05cc0d907a2)))) (q (q (q (w 0x72c53580db0d3a 0x16d423040db82be 0x150c7f0827106ee 0x49c56183e30dbe) (w 0x2ebc4eb876913d6 0x1ddc3bd85c709ba 0x2c8c07185930aca 0x36c05c804b19ae)) (q (w 0x1b2c0788401022e 0x19c01881f901b2 0x41ca06cc74f0173 0x143c2f4809722fa) (w 0x3a1415d8631089e 0x1e0439b8cd90662 0x171c5ef8d190fee 0x14c486e82a5024e))) (q (q (w 0x41c420090851dee 0x1b9401880b901b2 0xf1c68440b980ce 0x6242f040d9a12a) (w 0xe0c7f087a7032e 0x1b7c35284950bf2 0x18d426e876913d6 0x38c2b287770ef6)) (q (w 0x3640258cd71646 0x1b2c8288401143e 0x183c03380b9212a 0x4dc47540318062) (w 0x42d452084c31252 0x24ec4838c612262 0x19e01889d30062 0x214a05cc5d70b69)))))) (q (q (q (q (q (w 0x1c740c484c301da 0x44c44e98907030a 0x320206cc031216a 0x304c374814d00ca) (w 0x1fb40fe81ff07ce 0x1fe439b870f0f46 0x1962e687d50fa6 0x1ae03583c91999)) (q (w 0x27ac1f38c130dbe 0x1cbc398876b159a 0x122c67c83e681db 0x164c3fb85910e1e) (w 0x3c62e689410dd2 0x1854309848f0e09 0xf9c0358c12821f 0x1d9c3878a651626))) (q (q (w 0x102420287b50f56 0x1ae2e6837916ba 0x1364089c48f0bf1 0x3c403586150c26) (w 0x7f40ff8143012e 0x1b0c323864101da 0x15342a8854f00ca 0x2d7402e84050812)) (q (w 0x22742e688eb06f2 0x44c43658907125a 0xa94348869d0d2e 0x1ba202ec9310d3e) (w 0xf9c2e387690fda 0x19cc47583790d8a 0x130c33886690596 0x318406c805d1252)))) (q (q (q (w 0x24e403386cb120e 0x17601890b52262 0x62462080dd10a5 0x214a032c9070e3a) (w 0x15b4534882f01b6 0x19c49c890711d6 0x42d402e892b00ca 0x1ae01889d32262)) (q (w 0x181406cc2cb1439 0x4cc06e86710b8e 0x1ac4948c410986 0x174495853100ca) (w 0x1b2c4e99131216a 0x241c49c80670dca 0xc60018c610062 0x11fa02ec0711319))) (q (q (w 0x4822032c52f159e 0x19e33b8a390942 0x2c7c57e86b7228d 0x1ae073867706b2) (w 0x1c6549806717dd 0xeb206dc5130265 0x3762988b9f0f42 0x1baa076c333088d)) (q (w 0x3faa078c6370c6a 0x461a08bc3c719d2 0x1a44574412786b2 0x3c018412d942a) (w 0x4de3d686148063 0x4ee33b8c1d16d1 0x2bd209ec25b1479 0x27fc3b8413f84c2))))) (q (q (q (q (w 0x261c0a2c6cb0796 0xf9a0a7c985106e 0x2543c74151863a 0x3e04299849e82af) (w 0x4234149415d817e 0x57e54d85a91a92 0x1c343b581510405 0x263a0a8c7650ec2)) (q (w 0x348467a40238046 0x423478841658a22 0x59e6a4921504a6 0x2af406587230f15) (w 0x2c044fd905f018a 0x6147ce81f9129a 0x2e0c0608abc82d3 0x1a4482f8adb0c76))) (q (q (w 0x3e740c2819702d2 0x2c342f58a8a8183 0x25c71f86810a36 0xf9c3b7870d03fe) (w 0xde433486710596 0x21400184c318c2 0x5a66848adb20be 0x18542598f8b0f55)) (q (w 0xd541658a030ce2 0x11ac3b786bf07ce 0x5340b388610b9e 0xde4630908b0296) (w 0x1a4441e88b11332 0x59e68490950ada 0x333439c80010e8d 0x2e641f383b905d6)))) (q (q (q (w 0xf241e0876b0ec6 0x7f454c872f0e62 0x1a444cc88b102ce 0x34241bc83110cba) (w 0xfe46044001a12a 0x17347518a1d10ca 0x1a344e38ec30596 0x15b44208b7f06f2)) (q (w 0x19c41d1886482cf 0xf9c1fc82cb1812 0xde43b58acd1732 0xb2c2458cf482d7) (w 0x1dbc28983e70a1e 0x2194509846b0c2a 0x1eb40ff80970cfe 0x5340b3816b0e5e))) (q (q (w 0x318431d905f0296 0x2dfc4d088b906f2 0x342484a856d1082 0x5ac3974167810a) (w 0x21045bf816703fa 0x21484a856d0002 0x3424630863b2116 0xc7ce80c102d2)) (q (w 0x1d3a000c00f13aa 0x22c44cc8201003e 0xf6c83f401f8292 0x30d417382a3051a) (w 0x7c04b832b065a 0x4214062819306ae 0x25441e819720ea 0x8c34b818920e6))))))) (q (q (q (q (q (q (w 0x40430a401f8002 0xcec4db90730c2e 0x10404c80950a26 0x26644588817107a) (w 0x7fc04b8697210a 0x5340a4870d0f62 0x7c1e686bf0296 0x33ac00083570046)) (q (w 0x55c8eb401f8006 0x40fc21880ba8183 0x624839908504ae 0x421429a80408177) (w 0x1afc38681ff012e 0x2ee67583570176 0x40629a80bf0081 0x400f80bb0005))) (q (q (w 0xbda00fc023123a 0x2ee0fc8ac3012a 0x2e9c261811f1029 0x2ec060811f9956) (w 0x48b2060c1850292 0x2ec0a2d069028a 0x65c06083570276 0x408f800118c2)) (q (w 0x4320abcc61030a 0x2540a781678862 0x65c63080c10f1e 0x2ec0b38144829f) (w 0x53c0ab81011586 0xd5c0fc8c610182 0xc0cb801f0002 0x2eb44d390688177)))) (q (q (q (w 0x32ac7cc813b16d2 0x32bc17b40c198c2 0x2b1c1fc83570182 0x74c02b82a68183) (w 0x30408f851b0b16 0x2b1c04b832d18c2 0x3a0a060c35708b2 0x25412e861500b6)) (q (w 0x229441a922320d2 0x318427c89e912ce 0x2543d991d680b7 0x4ee0a48b0b1f42) (w 0x185409d86771015 0x30402d80410a26 0x2c4c1dd8ac708b2 0x1db43b487630fda))) (q (q (w 0xcb4165829507ce 0x1ec40ff80970656 0xf3435f81490e1a 0x41ab801f06f2) (w 0x37a02dc0030176 0x23ec6308185023e 0x16c000801f1fb2 0x3b242058a1c8177)) (q (w 0xb2c42789050b8e 0x36342948a411516 0x37c08f84c30a36 0x318c48089f48183) (w 0x102c06c8db481bf 0x2546ad884f00ae 0x3b2406f8c591056 0x240c1ab89050b9a))))) (q (q (q (q (w 0x37bc75d8e5480af 0x15c1ab8677009a 0x406088f31a22 0x16c47d801f010a) (w 0x1360018c610176 0x3ed434f8af713f5 0x3c4202bcc61054a 0x94c6a4871b155a)) (q (w 0x7e434f883d148e 0x3a6c152814906f2 0x7c026800118c2 0x1dac18d83e680b7) (w 0x7f40a8872f0772 0x7c1bc805700b6 0x3494001804d054a 0x47c833401f809a))) (q (q (w 0x469c0c2808918c2 0x732026c001003e 0xf0403f83f90262 0x1c5c4ca83c9236e) (w 0x15743b186871626 0x204c401876d0132 0xa54080804107ce 0xcb4833885d0596)) (q (w 0x20e404b80950656 0x52c0a6814903fe 0x1afc1e687290e1a 0x22b44c4894706ae) (w 0x400f88f506f2 0x7c4c68745009a 0x41c4000c00f0006 0x1361e5891e803f)))) (q (q (q (w 0x2a202bc00120a1 0x61408f405b830e 0x2d8203fc1ff1df6 0x248433980898d96) (w 0x130c5208669123e 0x2484365810e8153 0x123c2af8a410b36 0x16bc30984b309a2)) (q (w 0x1e3c68180f32012 0x1fbc3d580a9121e 0x1fc39789d7159a 0x318432e89111226) (w 0x430400f86a30006 0x524416809510a2 0x1a7c152805711d2 0x5fa03fc001122e))) (q (q (w 0x6fc08c82a707ae 0x2540fc811f0a36 0x134c04489208153 0x16c42598b5b1482) (w 0x1eac3d68a650fde 0x2a44878d030c2a 0xb7c2cf891f2482 0xcac19685131006)) (q (w 0x25c0fd80990082 0x20b404a885100fe 0x50c0a681490296 0x244447488991216) (w 0x7c0018c610cba 0xd5c08088070d3a 0x245c34f82a52182 0x247a03fc00100ae)))))) (q (q (q (q (q (w 0x22ac044c6e90d96 0x29043b986731242 0x2a61ab84c30cd2 0x59c52084b301e5) (w 0x7c02b8c610002 0x22633980888177 0x173430a85130d72 0x2a448780bb1242)) (q (w 0x275c56687ef0f56 0xc63089110e5e 0x15c1ab90c1003e 0x448b869f054a) (w 0x1d9c02683b68153 0x20b42e686150f6a 0x30340b380951242 0x2af42898295121e))) (q (q (w 0x61404b8041065a 0x1fc05481fd0402 0x1a7c86082a506ae 0x244447489171216) (w 0x3c00f80570002 0x7e24581768003 0x37fc25e85911c26 0x1a9c07785a3118e)) (q (w 0xe444ab89490b52 0x23a448580010286 0x42c6228c6c809b 0xa442c284c30cd2) (w 0x15e630800103f2 0x14ac0e2801f0b21 0x18a431284bd1642 0xe444ab815d0b46)))) (q (q (q (w 0x7e68481430002 0x41b45cc83f91885 0x30343c7872f0ed6 0x4130908d02be) (w 0x256285909480ff 0x65c3c78943011d 0x26c04a80a98002 0x7c03f83790002)) (q (w 0x3424828808500ae 0x7e82f800313aa 0x128406783571f09 0x17944f984a52272) (w 0x310471f8bef0266 0x430402bc531018a 0x7c0fc80010522 0x4fc1c88d1080ff))) (q (q (w 0x61409e8ac2812b 0x2ee0fc80010522 0xd5c05d83cd1a21 0x1fc04a8fb5054a) (w 0x400f829100ae 0x482203fc00303f2 0x14244908e110112 0x171c606872f0fde)) (q (w 0xf0c2988b25011e 0x334c026800109ee 0x13603f8c61003e 0x3e1476480d91ed1) (w 0xa9448283570816 0x213c2e3869f0a12 0x2a40478b2511f6 0xf4026807f0722))))) (q (q (q (q (w 0x7c27b83c30a62 0x2b1c15240898002 0xee41fc83bb0636 0xde45cc80b507ce) (w 0x213c6238904812b 0xf0c0478b250a12 0x1d8c04a88f309ee 0x1cc43b58acd0fde)) (q (w 0xf404481fd0e5e 0x427b83c30a62 0x7c03f804d0152 0xc00f8c6119a6) (w 0x238a026d0c1007b 0x2b4407a81771bce 0x168c07786291bfe 0x255c8a58a6b0c12))) (q (q (w 0xf32044c1430722 0x168c3c7862915a2 0x224026826114d6 0x1fc630803d13d2) (w 0x15b200fc001003e 0x26c899922d032e 0xf403f8001003e 0x7e01e8d11009a)) (q (w 0xf600580110121 0x7e0018c61003e 0x7a01ec4690079 0x1367ce801f801e) (w 0x3e1402083251ed1 0x14c400f83571d0a 0x209c84240018002 0x7c000802a80ff)))) (q (q (q (w 0x600f9085009a 0x1d5c5ec82b71485 0x2fc1aa832d1f6e 0x163c5ea401f8622) (w 0xae27b82a5150e 0x1360d981230415 0x2d7c064858f16c9 0xc4457b804d04f6)) (q (w 0x3142d584c30056 0x47d41c68b968057 0x1e4026ca4d019a 0x35d203cca4d15ca) (w 0x3c9a044d1f524da 0x477240918a6a 0x48648071012b 0x13448e80228137))) (q (q (w 0x26c054c02b009b 0x1c8c3c4409b818a 0x2f6422b87730876 0x318457b808506ae) (w 0x25426180c50002 0x2a404d80012192 0x3ddc4c5409b818a 0x2a61ab845917b2)) (q (w 0x2ee63080b59d36 0x25407380a9167d 0x1c2c41240a98002 0x36f41fc888f211a) (w 0x11645ec84570776 0x1a7c152808506ae 0x47728891110e 0x26c05491e50006))))))))) (q (q (q (q (q (q (q (q (w 0x4da054c0011102 0x1ae439d80bf8a26 0x39c18585cf1122 0x393c6de908f1092) (w 0x2f6422b8e2f07f2 0x2b8448e835708b2 0x220443a80a90046 0x2a6000809b10fe)) (q (w 0x3064ea92630111 0x2ea067c0a90136 0x247205dc0cf01ce 0x26c05d802300f2) (w 0xe8467340798152 0x2c3c8fe89930c06 0x71c75080371c3a 0x7c9368089041e))) (q (q (w 0x275452680cd23ea 0xd5c70e820e803f 0x1e2a05dc0cd0112 0x44a067d04724aa) (w 0x185462484e105f6 0x1ec43f681d10c26 0x1dbc3b4854f0e52 0x45c482d87e310ce)) (q (w 0x25f42e6891710c2 0x36493180ce81b3 0x26d44c6891706f2 0x2ec152869f1372) (w 0x1e400f86a30cba 0x1cea00fc0a90136 0x31c405287ad0816 0xd5c2898615126e)))) (q (q (q (w 0x110c5dc8b0b030a 0x24740618a0514da 0x7c8d38023009a 0x7e054809b00f2) (w 0x443980bb1a49 0x7e00f8ceb1a12 0x39c05a404da0be 0x26e0008ae280f3)) (q (w 0x35ec21d8c250805 0xd5c22c8bd908ae 0x2b2c0288f33010a 0x13404d8c6100f2) (w 0xa341714051803e 0x37cc201406f80de 0x116422b8d7b165a 0x49b404283571052))) (q (q (w 0x27a404d8fb5054a 0x7c028804d18c2 0x1462ca810e809b 0x1e61ab8d7b08b1) (w 0x1e45ec890908ad 0x7c842409b86ae 0x3ff43cd401f809a 0xf400f404d9512)) (q (w 0xa9434f894c814b 0x7c000887b1aee 0x7c0529084803f 0x2bdc066858a803f) (w 0x2a604a80a598c2 0x19a463684ed1781 0x318405ac4c315ee 0xdca054c0950152))))) (q (q (q (q (w 0x277482d82cb1f5a 0xde4066926319ea 0x1a5434882a520a2 0x7c120824b048e) (w 0x118c93181628177 0x90412380bb1236 0x422c04a80a9003e 0x2ee5e082a48153)) (q (w 0x417c0548a1f0045 0x17c05f40a98006 0x423c1fc8f7d0b9e 0x59c08683571092) (w 0x1a7c43f87ff054a 0x221c27b80710122 0x2a443d865d15c6 0x4792048c00110ea))) (q (q (w 0x37c4fc85c701b6 0x223c5a087c70796 0x7c12988251122 0xa940548ae30122) (w 0x2fe00088870d3e 0x6142618cab169d 0xde45348b5d10fe 0x223c44888490816)) (q (w 0x318405f88490bbe 0x2b8c048889110ea 0x24600180010152 0x37bc0ef86d50c19) (w 0xd5c2158f7d094e 0x39c6308e9b021a 0x24412580a9017f 0x144c47340c3803e)))) (q (q (q (w 0x334165804107c2 0x102c15283571552 0x37a41bc869f0bbe 0x2a481089dd205a) (w 0x33e00f8241048e 0x247c2ef86cb0dcd 0xdfa06dc92110a2 0x2bdc6c6851b0366)) (q (w 0x37e27b80c5102a 0xf2c37186451625 0x1d9c42389b9139a 0x3be3d789eb0f6a) (w 0x1afc1bf81850dad 0xa941ab926d1552 0x1ec407780d90d3e 0x36c1bc865d0d46))) (q (q (w 0x318406f926309ee 0x3646f1861281b3 0x2a40678c6101be 0x24412382410186) (w 0x1a7480f40cf803e 0x2a9410e40d993ba 0x33c834922d01b2 0x244120824701b6)) (q (w 0x24600180c3003e 0x4322061c0cd1af1 0x36604880cf8002 0x2de206dc3571551) (w 0x2b1c06283f920b6 0x36c1e58c35052a 0x334061854711aa 0x1d3c838883d06ae)))))) (q (q (q (q (q (w 0x2440118697123a 0x7c06c8241048e 0x30e00180a901ce 0x3a42388b9f0cb5) (w 0x30c48e8357019a 0x7c06c82470482 0x421404880230152 0x92c05f40918122)) (q (w 0x2fe8d380011102 0x318453480df12ed 0xc4cb885d1222 0x90405f91a7132a) (w 0x1b7a05fc0011102 0xde43658b130932 0x419a06cc0030187 0x7c0548091017e))) (q (q (w 0x2a240aa802c803f 0xac060402d809a 0xae04a824f20be 0x1360448c651499) (w 0xae7ce802b003d 0x14cc7c080bd093d 0x36e47be4091849e 0x2b8c00088870a62)) (q (w 0x14dc90440958002 0x93c52d8cc710be 0xac0678677012a 0x93c58a4095803e) (w 0x256015801f012a 0x25604a80152125 0x96c4248a690005 0x7c02b887f0956)))) (q (q (q (w 0x223c44888750056 0x45718001012a 0x1bc25f8b0880af 0x1be127813f12b6) (w 0x379c8878bd90059 0x318429e8a2d15a2 0x93c43883bf14f2 0x5842bd8d38805b)) (q (w 0xcb451680c7220e 0x14f43cc82b7165a 0x49b48bc845908ae 0xd5c03c809b010a) (w 0xb203cc24f0af2 0xac00f805700de 0x93c03f402d812a 0x29745164057819e))) (q (q (w 0x15a037c871141a 0xb6015801f005a 0xb44a6869d046d 0xae01586a3003e) (w 0xa92016c2dd0549 0xc4406940578196 0x21619382a480ff 0xb9204ac3530549)) (q (w 0xb6c152409b8622 0x2fe06682a48153 0x2c12060c3510549 0xad415240c78622) (w 0xee188803a8197 0xa92066cbd50549 0x33d415240cf972a 0x36e6b982a481a7))))) (q (q (q (q (w 0xa9206fcd770549 0x380c15240e99b62 0x3ce70f82a481df 0xa9207acc6f0549) (w 0x2b14152410b9c12 0x43e70e82a4821b 0xa92089cd330549 0x266c15241199caa)) (q (w 0x48e77882a4823f 0xa92098cedf0549 0xc4474d4107820e 0x4de89282a48267) (w 0x338a09dc31110dd 0x3da4152413d8622 0x51652182a4827f 0xa920a7cecd0549))) (q (q (w 0x19ec15241519a36 0x57653f82a482af 0xa920afc1e10549 0x3764152416191ae) (w 0x59e8d582a482c7 0xa920b4ce570549 0x2ddc152416ba402 0x5be79482a482db)) (q (w 0xa920b8c7c90549 0x2364152417597fe 0x5ee3f582a482ef 0xa920bec31106d1) (w 0xc448e84181868e 0x61e60382a48307 0xa920c4d10d0549 0x4844152418d9986)))) (q (q (q (w 0x64e91f82a4831f 0xd120cbc7250549 0xeac152419f8622 0x35e06b82a48343) (w 0xa920cec19d0549 0x104152411b8236 0x6968ab82a48083 0xa920d4c8950549)) (q (w 0x394152409d813a 0x6b693682a481cb 0xa9201fc03f0549 0x152c15241b3911a) (w 0x6fe1be82a4836f 0xa920e1c83b0549 0xc444ed41c7957e 0x18e03182a48393))) (q (q (w 0xa920a3c1470549 0x40415241cd845a 0x1ae03582a48203 0xa92044c0890549) (w 0x49c152416582ca 0x2b605682a4824f 0xa92026c04d0549 0x44249407980f2)) (q (w 0x3c00f41d18016 0x74e691815e803f 0x7e00f800110e6 0x3424015c00f0055) (w 0x296c34f807883af 0x21cc12788ef141e 0xac47d801f0002 0xac675400183ae))))))) (q (q (q (q (q (q (w 0xc477240018002 0x66413f401f8002 0xe2414f829907fa 0x3cc58983e107ce) (w 0x1ddc35b875f0ed2 0x288c08e87951092 0x21b4038812710fe 0x21dc440887b1106)) (q (w 0xb2c57183790cee 0x4cc520866b0966 0x221c447887518c2 0x19dc000803116fa) (w 0x1fa200fc003003e 0x19c433482cb0ce6 0x3c591402b8986 0x1e6448840123ca))) (q (q (w 0x2d0403c802b15c5 0x2244200837918c2 0x2df400f887710ea 0x7e00180010062) (w 0x274a03cc039032d 0x61488841998002 0x278c30b41d78b06 0xe411e823f1bc2)) (q (w 0xcc40878fa7041e 0x43e3bb87ab0892 0x3bac0cd8299028d 0x43c3af80ad144e) (w 0x640eb812d07fa 0x43488061213e 0x2fc8458379078e 0x4b42c1401992a6)))) (q (q (q (w 0x1e6c086823d030a 0x26cc35689dd02aa 0x18ec0d680bf0032 0x482889532116) (w 0x3c00cc3c7003e 0x29600f80a50332 0x4252087c23d0399 0x432a052d05f014a)) (q (w 0x2bb42d888530b8e 0x6141f3876f0f46 0x5dc4948379021a 0x4483892b1b22) (w 0x4b601e80710cee 0x408417e87190c25 0x1ec435b810f012a 0x1c448787950efe))) (q (q (w 0x6140864147807a 0x9ac2d881550337 0x243c0a38d03009a 0x19dc09380011222) (w 0x1ddc532803d00e2 0x2dbc165812d0f2a 0x3c0d68a410966 0x7c0528c610266)) (q (w 0x51e0a1819a824f 0xde40aaceeb015a 0x1e543bb875f024e 0x4b405f800f078e) (w 0x29042598b6f0596 0x2946308133035a 0x19f44344127803e 0x2614107810d023a))))) (q (q (q (q (w 0x49c48f8995248a 0x19dc03880bf025a 0x290425981ad007a 0x31840998b6f0596) (w 0x44c208ec01f014a 0x47486041278002 0xf8407c9066825b 0x1e5403587770ed2)) (q (w 0x2dbc165803d0002 0x31844f48133001e 0xde4052811d024e 0xc08e922d025a) (w 0x2960db8b9a80d7 0x29207cc0670225 0x61c0748fe5156a 0x2961098239059e))) (q (q (w 0x14d405e80670a1d 0x318405a801880cf 0xc00f806b0332 0x6684a800f20be) (w 0x20bc470859913e9 0x1b2c5348853047a 0x5c449480030b9a 0x24c400f869f02ee)) (q (w 0x241c035893b1256 0x2d600091310002 0x185c371851d0b69 0x484c81688210d9a) (w 0x1eac3ee810f002e 0x2b430283fd07f6 0x1e7c08681850b06 0x231405f83c70002)))) (q (q (q (w 0x160a00bc92106f2 0x21ac57388bd028e 0x5c4dc40ad878e 0x6b405a806b0006) (w 0x397403c4017803e 0x2af471f8b650c56 0x4630808b121e 0xc05f80df0cba)) (q (w 0x5c00f80b50032 0xac7d5897c80f3 0x31841bc86cb0186 0x1fbc4f580030057) (w 0x1de43bd875f0ff2 0x1e490f84010eee 0x5e05a83c7002e 0x26d203cc69f1371))) (q (q (w 0x1fbc4f5869f0056 0x1de43bd875f0ff2 0x44b490f84010eee 0xf1c035801700f2) (w 0x1ac8348017816a 0x22c401281148057 0x10fc5a485db0b2e 0x12c54880c31626)) (q (w 0x41bc80430166 0x1fe43b4875f078e 0x3c43bd89eb0eee 0x100490f87790fde) (w 0x5c860802b0006 0x483a00bc06b016a 0x130c55e81650596 0x1fe44f580d8804b)))))) (q (q (q (q (q (w 0x487c3bb877b0ebe 0x24444c689970057 0x1ac05a83c7002e 0x744024893c802f) (w 0x5a021c1ad014a 0x6140574017801e 0x48b43b4810d0006 0x273420084450eee)) (q (w 0x1260d692451272 0x1ca43d882f30c29 0x40bc0578aff0ede 0x434087818510d2) (w 0x26a446089c9245a 0x6b492289cd0802 0x64021804916a6 0x7c035891f132a))) (q (q (w 0x12e00080171272 0x43c0c2902f0351 0x12c91680bf021a 0x1004922804916a6) (w 0x6b403589cd123e 0x5c49c89950086 0x1a7c000801f0032 0x2eba00bc017136e)) (q (w 0x19dc2848ae31932 0x224200cc8871db2 0x21d400b80190056 0xc45be8877110e) (w 0x3e200cc00f0002 0x4144860801f8a62 0x1ba015c019002e 0x199c06640438486)))) (q (q (q (w 0x71401b80cb17d2 0xf4843920521ae 0x75c4e14037817e 0x18484f8037142a) (w 0x417c4e981ad0d22 0x90c01b80888093 0x416c2c189b4806f 0x17d43bb8769004a)) (q (w 0x2fc024803715d2 0xf400089d320be 0x318403d89e8806f 0xac01b8043003e) (w 0x6400b8001007a 0x3dfc298817c8057 0xac28489531f6a 0xae00c80170002))) (q (q (w 0x22201bc2ef1999 0x2fc12190d702b6 0x17a021c95320be 0x205c430905b0baa) (w 0x3644e340499372 0x13412680490d22 0x1fe44f580250c76 0x1de43bd875f0ed2)) (q (w 0x10c91585f50eee 0x2b6c1e384f7017e 0x254c82889d320be 0x116a012c65d0002) (w 0x12cc42988c30ce6 0xeb408982431252 0x14c40bb8171017e 0x4483893b2262))))) (q (q (q (q (w 0x413c68c80028087 0x1fbc4a582432456 0x10419884490ef2 0x430429880bf1c7e) (w 0x2a5a024c3c71242 0x252a025d069017e 0x1ba026c531017e 0x17e121804d11a2)) (q (w 0x25f482d85d50039 0x1a8c0c38aab102e 0xab401b401d90c2 0xf840718173025e) (w 0xde43658b13087e 0x1ddc3b4875f078e 0x17d43bc87ef01e2 0x7401bc83d0006))) (q (q (w 0xf1c32e80d910c2 0x1ddc3fc87690ebe 0x27ac3bc87ef0e4e 0x13446885f50ef6) (w 0x7602f86a30096 0x12e83480ad0005 0x197406c803710c1 0x1ddc3fc875f078e)) (q (w 0x12c2fa877b13d6 0x17c915801d0492 0xac01280430092 0x306a00ec0170032) (w 0x189c2c985c70db2 0xde29882430162 0x318405981c920b5 0x1a7c49889171f6a)))) (q (q (q (w 0x1fbc01b80030002 0xf1c200921f0ef2 0x245c498894d1372 0x9400e869f1f6a) (w 0x6400b80010056 0x7684a8019801e 0x7400b801f2459 0x40188019111e)) (q (w 0x26140708868803f 0x2ec71f82430966 0x48b429880bf009a 0x7c4e6800f1272) (w 0xc4447891f002e 0x1a7c00e80190002 0x43200bc019136e 0x1ddc0a1876921c6))) (q (q (w 0x662008cd71522 0x60a00ec0450201 0x7e2988ba1049a 0x3e72012c25901a9) (w 0x5c85a402b802e 0x5c83840378002 0x401890c88087 0x163c03e4045802e)) (q (w 0x3e2417380c50366 0x2fc01580e7002e 0xde43af81548057 0x41ca024c0bf078e) (w 0x11243f883310056 0x42141e380490eee 0x10c00b80370e9e 0xae001800f008a)))))))) (q (q (q (q (q (w 0xae01580171ded 0x6201bc5130081 0xc43a790c9078e 0x485a802b20ca) (w 0x5c84290711dee 0x1f0200bc003001e 0x5c4394019916e 0x5c0af80010062)) (q (w 0x400b8d228003 0x343200bc3dd0003 0x325c1a181250b72 0x3184043402b8002) (w 0x417c018c0010986 0x468426640439f3a 0x466483f701b6 0x1261c08000808b))) (q (q (w 0x2025c4170001 0xb64000404d8842 0x186170800080bf 0x2016c02d0001) (w 0x6ec000406b837a 0x1e60d7800080df 0x203dc1b90001 0xfb4000407d836a)) (q (w 0x2260d58000810f 0x2045c1a30001 0x106c00040a58362 0x2be0d38000815b) (w 0x2058c3ef0001 0xfc400040b387e6 0x2ee2138000816b 0xb4205fc3f70001)))) (q (q (q (w 0xcc00040c3802e 0x2a605480008067 0x2062c41d0001 0xfa400040cb8832) (w 0x3562128000819b 0x206cc3eb0001 0x2cc400040df8f72 0x39e5c5800081c3)) (q (w 0x2074cd570001 0x325c00040db81b6 0x3e671a800081e3 0x2077c0ef0001) (w 0x361400041018216 0x43675e80008217 0x2087c11f0001 0x48c00041139b8e))) (q (q (w 0x4761a18000822b 0x105208fc1310001 0x4dc0004123802e 0x13e0278000824b) (w 0x2093cd670001 0x2914000412d8276 0x4c666e8000825f 0x2099c14f0001)) (q (w 0x1cf4000413782a2 0x51e0ab80008277 0x20a7d1a90001 0x315400041519862) (w 0x55e0ae800082ab 0x20aec1610001 0x5a4000415f82ce 0xd601a800082c3))))) (q (q (q (w 0x20b2cc690001 0x5ac0004167a1be 0x5ae0b6800082d3 0x20b6ccb70001) (w 0x3b7400041719b46 0x1ce039800082e7 0x20bbcc5d0001 0x604000417da4c2)) (q (w 0x61e55c80008303 0x2014c0290001 0x63400041898312 0x63e0c78000831b) (w 0x20c9c1930001 0x67400041998342 0x67666480008337 0x208dc11b0001))) (q (w 0x27400041a1834a 0xfe01f8000813b 0x20d1c6070001 0x23400041a5837e) (w 0x69e5c28000811b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,186),(1,114),(2,8670987648019868237959),(4,98967590600839),(7,33),(9,98967590600851),(11,59),(12,20771459324013159049212607835098382370),(13,164713282907300581937537245383196120678425),(14,132505043869742),(15,5132046387855502040095577645244463),(17,128657894416490),(18,1139534414675681425),(20,72846414716920331638628398),(21,1139531115872657578),(22,15771983918),(24,129207314800686),(25,11611234350),(26,129203958825006),(27,8892262985417422938158),(29,4239536165119956175670735270895663),(30,1925315),(31,1302574),(32,8892267506061762740270),(33,16107921454),(34,8634062628075571724334),(35,71032656908482485968330816),(36,12148170899),(37,12953559221),(38,16980091061),(39,96721223671518607821881376),(40,4237620726065084971185638217811325865203277856),(42,1058448727105191982),(43,113809051148334),(44,9335137981520191914160),(45,10551681742394315907083),(46,8892204397937249452056),(47,15772000427),(48,15771984011),(49,435600478936107654096075691201383096385566),(50,7822351844538921918606),(51,9335137998013738508433),(53,14698111115),(54,7600774710983167918214),(55,14698111123),(56,9335137998014544208066),(57,11806974588824431476768),(59,1085481321059459118),(60,14698127515),(61,14698143899),(62,10671579275),(63,7600707155339020124207),(64,129207784546474),(65,113809185431598),(66,96768433111086),(67,12013887643),(68,10537361547),(69,10671595675),(70,12147990675),(71,1013423728632537245),(72,1013423728565149841),(74,132503030800430),(77,1053936882281431087),(78,16174653486),(80,11437233557518913028111),(81,8892344068353730928655),(82,10671579283),(83,14942074387581001416719),(84,11476754478),(86,12953559197),(87,10537361555),(88,12617924778),(89,12617859226),(90,12617924762),(91,626470506293123857879939006668),(92,20771641865699894035115444214281109538),(93,16980091037),(95,11946770586),(96,97318121644078),(97,1342130966025822218),(98,16980123837),(99,16108044335),(101,12953559213),(102,12685041835),(103,93469830922286),(105,93468018917422),(106,16980091053),(107,1085497817961938990),(108,12684976283),(109,10335903790),(110,9298244509317771944078),(111,1139516821013364889),(112,12416622746),(113,37783211994006760236449824),(114,623994626214472008344437661742),(115,120960977617043),(116,12617859219),(118,8194885791725961331990504667365408),(119,9335133471322622132270),(120,139101174317210),(121,8892141388778313203742),(122,7158129427602614665262),(124,139101174431920),(125,1346594981489491974),(126,586846450401634976841080094856),(127,16616668454977670222599963511674191878),(128,8670987648019867975726),(131,1085473625216540718),(132,97318255845422),(133,10738720915),(134,12617703571),(135,869298643743866926),(136,3579439764158967585178246059538173872339894287),(137,120410080772243),(138,103365704048686),(139,927847084475293753),(140,128104447197230),(141,113810862964782),(142,139101174382762),(143,8080547699380926505006),(145,307039355139001662269479469084),(146,7158129420455788986414),(147,106665581207709),(150,1053940179675463727),(151,8043591158639566766236),(152,12617941162),(153,71032730812568864195575854),(155,129205233991726),(157,129204562903086),(158,7084346955458032042031),(159,128104917188654),(162,810742502202130478),(163,1058470168857100334),(167,139104060088490),(168,106114214764697),(170,106114818744474),(171,8892389096106017161262),(174,129758144512046),(175,1139543212648316974),(176,1139543212648120366),(177,1139539913509019694),(178,129203287834763),(179,14765744275),(180,8080547706528154738734),(181,129204428587054),(182,11409768594),(183,932341891231440942),(184,132506923581613),(185,76472048338013466672767134),(186,62569069307995462026018862),(187,139104597278877),(189,1085466478256726062),(190,132504104444049),(192,134705946468398),(193,76473450479729097831481391),(195,139101174382746),(196,13892673582),(198,1135039063265132590),(199,1135036311666802734),(200,14942272545964605792262),(201,76170997470221978421116974),(203,932341891030114350),(204,16979959854),(205,15771566126),(206,12148097178),(207,72542670466854903446896687),(208,873792345753042990),(209,869298093585326223),(210,1085496166010060846),(211,14698496147),(224,981871590655615111),(225,1058448726299820078),(227,1085495067505139758),(231,767611684168065468537604784168),(233,1302582),(270,13825703964),(314,309521584070553915114050027549),(315,873792345753075846),(316,873796743799586950),(317,124804368777350),(320,873791246241448070),(321,873793445264703622),(322,873797843311214726),(334,5608057922228349820951),(336,194620672491619),(345,9335065917878772686993),(394,3288653839),(445,927821796849270831),(450,12081062034),(456,1013393482733314071),(457,1139534415481421978),(470,1085491219147604110),(479,16175046861),(513,94018043199622),(550,927821796849270891),(551,72846414757466477684080808),(567,1139543210769096904),(574,8302021237500062253198),(575,116561924391106),(579,1085481323139809415),(597,8892344067256636416160),(605,932356733094903855),(613,981897982156300426),(614,8634062630277010899082),(615,1053962173263995018),(638,132504104607790),(645,36572035410388216220696601),(662,19647110820264355939172366),(730,299613227610234533879222730786),(731,14832787611),(762,11806461178467179749408),(780,2535600816706162261665970299076633),(782,1085491218207809689),(797,16107913306),(798,871585958248666644077842006032),(835,14351814606019314769930),(837,1135037413930541228),(851,8302025738899793911961),(854,36574175444400737622622240),(874,1085496717980836020),(877,596758736424455115552935502029),(893,623989789920897748814009696401),(897,14315123789751604543522),(918,3121439),(922,123158187999289),(923,3547423),(935,1917048),(936,3383599),(941,15705161775),(943,3383607),(947,3547447),(954,1135039063264829610),(960,3547457),(961,554663031141271729860493410335),(965,80273610948710),(984,3514721),(987,1053922586415644778),(997,9298244509316631068872),(999,3416435),(1003,1139534415615557826),(1015,3416445),(1020,3383667),(1024,132505983885488),(1025,1085484072456282306),(1026,119310703411353),(1034,1135036313412165786),(1061,8080606234080313499791),(1062,945868085222645907),(1069,123709622419650),(1071,9335137998014409965762),(1080,1085491220019953824),(1097,132505044336841),(1099,995415927595483293),(1105,8634058125577939419334),(1117,1715922041670549530),(1119,76473450412170705508991157),(1134,1139532215182966941),(1136,12886147129),(1137,869296444452053127),(1138,7859114700806605160595),(1142,132505043869831),(1148,8080606260471344087182),(1184,37783211994024354503131168),(1193,1966127),(1199,534845713757781693681160552531),(1207,9335110970919221928130),(1213,8302030249097497796802),(1216,114855996346436178429182012),(1234,98967590625448),(1239,76473450416684750496833712),(1256,1085496717913850063),(1257,16107700288),(1259,3383583),(1262,123155503693913),(1263,76473450479738445626982594),(1266,1058469622054510795),(1269,3449209),(1271,596758433233301089616807788576),(1273,1013431426891710658),(1274,36574286124867380446691360),(1275,8855446048568736088094),(1287,1777718),(1288,9335137998015013806219),(1292,1085473625149415595),(1293,932333094467477639),(1297,1008911880251637793),(1299,11437526296992653131814),(1304,10551974489564368805902),(1307,1013416029701980302),(1309,1085484072456175761),(1312,1139543212648317130),(1319,1013397337601638536),(1328,309521584070549411513952895005),(1330,3383643),(1335,1134987379708313724),(1337,139104395993293),(1340,1013424279059447968),(1341,9335065925025665376409),(1346,869298094256513184),(1348,106113543651481),(1354,1292563883072208918),(1359,72846082621489861283414185),(1369,8892389116998886039746),(1374,8670956116774357254286),(1401,19647110820264355939139598),(1413,1135030266030686301),(1418,1139543211976966304),(1419,114363101986951),(1423,1139543212648005808),(1425,37783211921949166198521888),(1426,8892344074404334502082),(1428,113813010628743),(1431,1135037413930401964),(1433,596749969571990183645884940344),(1434,106113543643278),(1435,119860794843279),(1436,9298244509315087335596),(1438,10603585566),(1440,1134993975368638494),(1443,114363102060679),(1444,13651153631026661179442),(1448,1139543212648169641),(1457,129207784136843),(1463,1139543212648317098),(1470,105563719933982),(1479,139104060407989),(1488,9335137992516180656288),(1493,1013416029702013078),(1495,1085491220020134095),(1516,106115020226720),(1519,9298244509318241820880),(1534,16926990841650492131688462),(1540,869298094524833945),(1545,12765709902292852490266),(1555,557138306314228841378277933192),(1556,932333094467485841),(1569,1013416031648391321),(1584,227),(1587,309521584070549411513952870417),(1593,87421510377614),(1596,87971601719431),(1618,132506990485703),(1619,1085495067505336465),(1625,12685041810),(1641,1085496717980852429),(1647,8634058125027579117706),(1648,12885426223),(1650,8892398110452433166478),(1653,1916982),(1657,132505111429229),(1668,1966134),(1671,98967590600758),(1681,442415),(1690,995414278193504406),(1693,8670987648019868237962),(1710,10551947455322220896270),(1712,114363102011527),(1719,873796744135131270),(1729,1135039063399309484),(1734,1058470171944542378),(1759,864790096045736000),(1761,9298244509318241452204),(1800,1135028616763613340),(1801,9298172442926029996188),(1820,1139544862318485692),(1822,9298140884736309698590),(1823,1058466322915647630),(1836,8634058125027780444298),(1851,37783211921949165929889821),(1852,114852565094406981922816029),(1860,9298244509314483323048),(1865,995415378242396298),(1877,117111814414470),(1878,8892389113699277291697),(1880,8043492070650799120522),(1882,72845492303137862524829848),(1888,124806650757288),(1896,113813010628689),(1901,139104060145844),(1905,13023964332520536506428),(1906,16107421726),(1915,1916975),(1928,98967590600806),(1929,1085495067438088337),(1934,873792346222944394),(1941,1013416029702013070),(1956,1058466322915647623),(1958,1085496716705767594),(1964,11437733493362508881970),(1981,1085489020795371696),(1986,1085495068646301872),(1994,1139531116543754394),(1998,1966314),(2005,14020088509750865256508),(2010,1687599),(2015,16107814959),(2050,139104395731117),(2052,3579078221848289452046),(2057,8670956114573656211590),(2085,76473450407667105881620661),(2095,1966286),(2098,16913350780),(2100,16913121404),(2105,15704752156),(2106,15705260122),(2114,1917134),(2138,15705047104),(2140,128652659474566),(2141,8892384605701536342214),(2146,1135035759427330109),(2147,1134992874849968189),(2148,15704768542),(2151,1085496716705276043),(2165,10551749296938616569873),(2169,8892384605702140330191),(2171,8634062628074497925258),(2176,68010047292624768894943367),(2184,113810125045895),(2200,13825998912),(2227,9335137998013269033148),(2235,2398324453952576544793),(2243,1085497266461343889),(2244,1058466323049865370),(2249,12987070831177367224352),(2253,995394484165582994),(2256,14161445043),(2259,15705309280),(2284,2398324455051618361358),(2294,869283248500162584),(2309,299616551934913580619228512281),(2316,927828394523099279),(2326,1687672),(2349,106113543577735),(2357,1058466322848104595)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577808 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x20d4c1c30001 0x2844000405580aa 0x5e00b801a8003 0x46200dc0cf0289) (w 0x3946e182671096 0x6940628155021e 0x39605a809d09fa 0x4c0b38095135d)) (q (w 0x59a087c09d009a 0xf1c3658b230b8e 0x33ac85a874f20ca 0x10c0d080e5021e) (w 0x39605a83f9005a 0x18543a78ee320c9 0x143c2e085130b8e 0x5ba087c48b0aa6))) (q (q (w 0x3e540874119812a 0x121c47c84b908fe 0xb402180e500ae 0x469c84280b507f2) (w 0x13f474440e5805a 0x177c1e38e76828b 0x419483990b50d96 0x4640a28ceb0e9e)) (q (w 0x469c0a2c043013a 0x46424380092096 0x4214021809d00ae 0x1e403784030013) (w 0xb405480e501b2 0x140402040e58006 0x5ec7bd85910a0e 0x12408980e7099a)))) (q (q (q (w 0x10c0d08d6f0252 0x39406680870152 0x225c8624041805a 0x11fc2a9810f0b82) (w 0x41c85a88f90972 0xe1406684872096 0x10402b802d000e 0x421402180e5010e)) (q (w 0x106001802d234e 0x44c408b86cb01c5 0x13f4043d22d20d2 0x2c405f83f902d2) (w 0x574339815f0062 0x78c08140a998c2 0x336653843d03d6 0x3ac2f681570325))) (q (q (w 0x21415c80cd1476 0x4a40bd801301ce 0x4dc0b6819d2432 0x104c043408580aa) (w 0x13f48349131043a 0x2a40428079023e 0x5740af867301ae 0x104021809d18c2)) (q (w 0x71a042c0030062 0x6c2e2813f0a06 0x2fc094817b0026 0x2740b68045033a) (w 0x25c1e3852c810f 0x6c0798dbf1a1e 0x2a604a84fd0662 0x2a402681450509))))) (q (q (q (q (w 0x1e40c2809d0236 0x21c08f806f00d6 0x2148d380430082 0x9e2066c085210a) (w 0x1bc06680b10012 0x10c043807900d6 0x3c00180850082 0x1e0c35688408013)) (q (w 0x11c4fb88e123b2 0x16444268593141e 0x141c8d081211446 0x20c1fc80bb06e2) (w 0x6740b680f1012e 0x15409b813b0ce2 0x318401680810336 0x65c01c8cde8083))) (q (q (w 0x1047ce403980ae 0x3e72020d05f0012 0xc6308041031a 0x10e0168f9c8083) (w 0x314098817301dd 0x7040c08176808f 0x25c2e381a90036 0x275c53281ff0b62)) (q (w 0x274c1e380730eee 0x11c7728d090c76 0x6340b186710966 0x3e74630811b030a) (w 0x3c00480410086 0x20e5b181008083 0x402020c04120bd 0x152041c08301b6)))) (q (q (q (w 0x7f41008185012e 0x6c59b8b50810b 0x19dc0b0814f1d82 0x1aea066c02d16de) (w 0x39627e818f166e 0x1ba436f85db0171 0x104420787ef13d6 0x1cc07187790ef6)) (q (w 0x261c49486cb078e 0x2e647988a912fa 0x6142c8850700a9 0x12cc2d685b10a9a) (w 0x141c8d0884c81cf 0x15409d819d02da 0x122c67240eb805a 0x7fc53780f5012e))) (q (q (w 0x2c2c0758185015e 0x524423880501ce 0x275c53280850286 0x24ec1e380730eee) (w 0x39a075c02d1e9a 0x1cdc53280850286 0x1ba42c987f70fda 0x21636585cd1282)) (q (w 0x2e404280eb1209 0x19c433980d701ca 0x3340c48c610cd6 0xc016811b013a) (w 0x18a042c0090082 0x1fdc5be88770f02 0x19cc06b86e901ca 0x31843358b410ce2)))))) (q (q (q (q (q (w 0x2244439802d0236 0x38f4001809d019a 0x10404e80cd010a 0x17442da40638012) (w 0x27ac37486df0ba6 0x1dec208840f0fde 0x24ac03980e30ef2 0x19cc06b80e50e6a)) (q (w 0x318433586cb0ce2 0x3344cb88ad131a 0xb408d8977013a 0x2402080630006) (w 0x55c03b8a2280c7 0xb402080630426 0x1ce630808280c7 0x20f2031c00900c6))) (q (q (w 0x22c44cc897d002e 0x72c47d8887136e 0xeec06f82670d2e 0x469c0d2802301f2) (w 0x18c04e800909fa 0x23740fa40778082 0x289c18a8d5d10c6 0x1d9c39b80b506e2)) (q (w 0x8404c80fe8107 0x2bc0ff81fd20e6 0xd0409c8083030a 0x22d44ce8819107e) (w 0x1cdc08282f107f2 0xc540c881fe8043 0xed45138749029a 0x1d9c39b83c7039e)))) (q (q (q (w 0x16c34381fc8107 0x4ac0918703030a 0xd04041837106ea 0x266441e88170272) (w 0x1b9401086971162 0x1cdc1fc810d05e2 0x5240508a308043 0xf1c39b87670042)) (q (w 0x20fc34b89dc8043 0x1bdc2bf817f00b7 0xb1416386df0d92 0x166435d8649089e) (w 0x185430985130b26 0x160409281f48107 0x171c2e786f720e6 0x1ed43f380838106))) (q (q (w 0x43423f85550042 0x133c04981a11126 0xfe419880590072 0x861e385f50892) (w 0x25430a8097006d 0x41cc4d285cf1aba 0xde04e80bb009a 0x434449808308fd)) (q (w 0x1640d084cf0126 0x3b4430a40598072 0x22fc23785c7099e 0x25408489a51cb2) (w 0x27ac3d8803700b2 0x1ddc3bd877f13ae 0x62485a83c70042 0x1d3c83a809d003a))))) (q (q (q (q (w 0x6c04b8d5c8043 0x6e05d804d20e6 0x3a41b88f5902e9 0x275c3af801b0162) (w 0x42d41e3804f0eee 0x27483a80210236 0x1dc00490c919d6 0xc0208063003a)) (q (w 0x5fa00dc063234e 0x2ce40d082c7026a 0x8601c8dc31d12 0x337c046848b2171) (w 0x8404a8109134a 0x1d7c7ac40219e3a 0x3a43bb837102ea 0xde1e3804f0162))) (q (q (w 0xe604e813f1b85 0x166402d8021006d 0x27d483983f90b26 0x42d41e382751646) (w 0x419401486cb0b9a 0x62404e874f20ea 0x24031801b0082 0x469c001806319d6)) (q (w 0x694511400980c6 0x10400e80090426 0x26031908500c6 0x6e04480af0509) (w 0x7600980d50229 0x86052807d0899 0x3e72004c03f0011 0x121428781090d72)))) (q (q (q (w 0xe4c4bd89f30d16 0xc4004855902ce 0x3e72014c1a10066 0xa60188029010e) (w 0x143c23e897b0b81 0x2401480570916 0xb487b81a08053 0x360c0608a9e806f)) (q (w 0x4c06883930bc6 0x5740a3855902ce 0x5b40ce80550102 0x2406d8037008a) (w 0x4212009c02918c2 0x1c014816d005a 0x279431040138026 0x4fc7c240298de2))) (q (q (w 0x2cdc014818d02f6 0x4dc338815d033a 0xb403980550276 0x247ce803798c2) (w 0x12143eb40418026 0x14c45398b251146 0x4c01b8041008b 0x3aac54f404f8012)) (q (w 0x13c84240558b22 0x13e0048013006e 0x2cba02cc04b1885 0x37408486b90db6) (w 0x4c01b80410a62 0xce02780330012 0x32cc1c2839708a5 0xdc0199084809f))))))) (q (q (q (q (q (q (w 0xe2019c0090026 0x15202dc0f109fa 0x48400e817b008a 0x2fc42d80070252) (w 0xdc539816d033a 0xe4457940078012 0x168c47090c9216a 0x2f7c04b8baf141e)) (q (w 0x7629880dd089e 0xe41988095210a 0xcc020805b000e 0x1e0098009006e) (w 0x1f2a009c057162d 0x12145d781091002 0x11485d90f301ba 0x14c400981a100de))) (q (q (w 0x1c01680090086 0x1642016c02d210a 0x127401a9013005e 0x189407b854906de) (w 0x57c015896f0c42 0x20433880310012 0xae630815d060e 0x35c3598ab30c41)) (q (w 0x16e42dd802b031a 0x24338815d023e 0x2da015c06f18c2 0x179c7ce8a73164a) (w 0x1c016802b0012 0x2a402b82848063 0x47c7ce809d01ba 0x1ac0c280090236)))) (q (q (q (w 0x1c016802b00de 0x1c01590850062 0x941b7402b805a 0x6a4067816b0382) (w 0x18842fe8132804b 0x27940128b370052 0x19c40c680470332 0x1642012cc6102ba)) (q (w 0x16dc0ea85071d62 0x4c55989d101a6 0x9429880d714f2 0x24338808102ba) (w 0x22009c18918c2 0x25400e4025808a 0x9401c833109fa 0x1c00480131f3a))) (q (q (w 0x4212003c02b005a 0x3c015800700e6 0x1ac3c54007807e 0x254c003400980de) (w 0xdd41de83b28027 0x2c7c006809a803b 0x3148028a19070a 0x4022006c0f1030e)) (q (w 0x25f44c68817013e 0x14c429a888710c2 0x144c7da869f00e2 0x269476d8b510176) (w 0x31840b88b6f0cee 0x1c77b80070026 0x4bc16380fc804b 0x5f47898535230e))))) (q (q (q (q (w 0x27c4b58817157a 0xd8c00380970156 0x144c59940299e22 0x263458588612012) (w 0x25f44dc861d02a2 0xfe473c402b86c6 0x1fbc0aa80b510c2 0x8045fe872f06e2)) (q (w 0x1b2c4be802b053a 0x1fbc7d5402d9372 0xfe4130872f131a 0x114c22c8201107a) (w 0xb41dd83af0796 0xd8c4dc86cb12fa 0x52454a8200805b 0x3eaa015c02b107a))) (q (q (w 0x21844c68d5d0e5a 0x20f41fc80ad04c2 0xeec1e5845308b2 0x1b2c1b1802d0056) (w 0x26e4788802912fa 0x3ed434f8815136e 0x348c6308171000e 0x2cf40098025000e)) (q (w 0x125400c4029800e 0x1eec0c8897c8033 0x1b0c2a682a12312 0x1ddc1d887f91692) (w 0xc5c2248af30a5a 0x22c47da865d0536 0xae1e386cb0d3e 0x17d436f80190dc1)))) (q (q (q (w 0x661e387770fba 0x173438184111645 0x6540a4805d0d0e 0x7fc1008d5d003a) (w 0x3ed4015881512fa 0x643af89d7078e 0x22c44cc89b90d96 0x7635180070d3e)) (q (w 0xb603288e50f15 0x50c41e90cf11da 0xedc8bb881706e2 0xc7c18c809f144e) (w 0x643af801d012e 0x3c4436583c70552 0x26644db89b91262 0x3ed434f8cd31162))) (q (q (w 0x5c401286a3000e 0x2cf4014801318c2 0x3bdc0038d23000e 0x14d431e4025800e) (w 0x92014c5130146 0x257c5a44025801e 0x20f43e78f1d100a 0x1c875850b0e5e)) (q (w 0xf2c00b4031902e 0x23c604898d107a 0x25f4018818b10c2 0x2cc03089b7102a) (w 0x266445880b506e2 0x334c34f88871372 0x13c71c83671f6a 0x384024839b073a)))))) (q (q (q (q (q (w 0x3184003804b016a 0x5e00980250512 0x1ddc3a8802b0641 0xb2015c3c70892) (w 0xdc40a190cf1ac2 0xedc40b8029107a 0x27c55e9177144e 0x3ed44438097063e)) (q (w 0x1ec43bb875f000e 0xa61e384490efe 0x53403480fb0185 0x14b4015827d0296) (w 0x275c014801d0402 0x11247da877719a6 0x19740098c61000e 0x26dc1e388871162))) (q (q (w 0xa64dc80171262 0xa419a83190039 0x24c44438013000e 0x27ba00ec9b7002e) (w 0x459c09e86c90a82 0x2dbc33b8b1f1c72 0x26dc1e3801d009a 0xa2463080071262)) (q (w 0x1a7c00b8013004a 0x3bdc0038d23000e 0x3d2200bc00f000e 0x7600484c31d5a) (w 0x2f6422983d51d69 0x1e4004801d1e92 0x1448c9401d8096 0x1eac39787ef0b9a)))) (q (q (q (w 0x33cc374402593ae 0x96c29885c71c22 0x1fbc012898d164a 0x2664351865d0e5e) (w 0x205a012c97d1372 0x7f4875814923da 0x27d2012c007004a 0xeec1ea85cd13ba)) (q (w 0x942558455131a 0x26dc365801d12fa 0x26e4350896b19a6 0x6146308007110e) (w 0x1c34f804b002e 0x3d2200ec0071a46 0xf5c03c80091d6a 0x61422b8453004a))) (q (q (w 0x2644389b706c6 0x25f44c085d51175 0x363443086730966 0x364056866b0ce2) (w 0x26dc365800907f2 0x3c444dc86a112d6 0x5c0c2800711f6 0x318400e86d502e2)) (q (w 0x1c4a980070d3e 0x6415884488013 0x26dc36583c70dbe 0x1cc44eb89eb0eee) (w 0x266445886a303fe 0x61400489311372 0x444076401d802e 0x41443090c7014e))))) (q (q (q (q (w 0x25f4476878b0036 0x27c40b85351c7e 0x19741c4801d012e 0x22c46308b630d46) (w 0x2449889b91332 0x61400386a112d6 0x1b2c00c401b802e 0x7fc4eb89b70033)) (q (w 0x26e44cc88b10d46 0x7615481851262 0x304c0a48a6100b9 0x25f425981fd0632) (w 0x38fc28689d714ca 0x205c4db85350032 0xaa400e8097013e 0x24c44b5801b1e22))) (q (q (w 0x2445889991372 0x1a8463081710d46 0x1a7c00b8185000e 0x348c0038b3d000e) (w 0x260038953000e 0x34d40868b470975 0x217c23f8803194a 0x16e42728e930afa)) (q (w 0x290406c86f90dea 0x1c5b786770002 0x1c4a9800198c2 0x1c77b8009002e) (w 0x9dc0b64009801e 0xe14146809a802f 0x5a00cc12d02da 0x594003807f18e6)))) (q (q (q (w 0x59400b401b8012 0x140c0c140178012 0x318403382111482 0x3ed4003401d82b2) (w 0x218411e89dc804b 0x173419b8c6713ea 0x26e440b83c70d96 0x23ec498898d136e)) (q (w 0x7410880bd12fa 0x5c93581590216 0x1c34f80130012 0x44440038ef7004a) (w 0x26e2014c0250012 0x447d89b704ea 0x173c004808b10c2 0x25f4498898d10c2))) (q (q (w 0x1a7c014808b00f6 0x3bdc0098009000e 0x1d40b64029800e 0xa600780288057) (w 0x254a016c75b000d 0x360c38049001a 0x482a018c4c3034d 0x26dc4ee883d0d96)) (q (w 0x1a7c0e9898d1372 0x49c00680311616 0xa45448007002e 0x3600480252222) (w 0x34011c69b0045 0x19c2006c029000e 0x1c13b827b0976 0xce00480a500fa)))))))) (q (q (q (q (q (w 0x31408e86671db5 0x26dc30c883c806b 0x1a7c0e9898d1372 0xa241c280351616) (w 0x2ca428785130076 0x56c245925b166a 0xa400380330192 0x1ec052808b004a)) (q (w 0x1c0118009001a 0xac00c400d8052 0x36007800c8033 0x5c00d824d0215) (w 0x30a2007c00d0012 0x319c4dc401b849a 0x218440b801d066e 0x254c4db893112fa))) (q (q (w 0x6c00380310d3e 0x5c0078009001a 0x3c121810a801f 0x3e004800d002e) (w 0x3e0078ef7000d 0x2400391111f69 0x42c00b400f801e 0x2eac795802f049e)) (q (w 0x6200bc00d0012 0x2eac795800702b2 0x3c00b800d0012 0xa1421e80b0801f) (w 0x1f413c828304ee 0x2400780a50116 0x9ec13b8d3a802f 0x3c03d80a500fa)))) (q (q (q (w 0x93463c80198012 0x19ba00dc009001a 0x132c5c78edb01b2 0x3efc539867713be) (w 0x3c03d807d000e 0x319a00ec00d0012 0x25cc4ba8963066e 0x33843508859101e)) (q (w 0x6c00e808b00f6 0xb4004800f000e 0x1f401087b68037 0x2c540cf401d814a) (w 0x93c00380c50566 0x86006801b0012 0x3c052807d00d9 0x6c1278c790012))) (q (q (w 0x12011c009001a 0x1ec0cf80d918c2 0x15dc8804005849e 0x56c2db83bf0c16) (w 0x3c045807b10e2 0x140068009049e 0x8400380230032 0x24007800d0036)) (q (w 0x1a002c0070eb6 0x3c052807d06f6 0x17c09840198012 0x5040bc88e30196) (w 0x28dc0138c270b4e 0x294045801902a6 0x164004824f001e 0x6600d800d000a))))) (q (q (q (q (w 0x238c0658a850345 0x309c2d3814102f2 0x740a98a37004e 0x93c00280590032) (w 0x294045800d0036 0x254a002c009001e 0x140068007003e 0x40cf40198012)) (q (w 0x641278091018a 0x14004800f000e 0x31c0034001801a 0xeb200dc0010033) (w 0x2e845398205099e 0x3c03d807d001a 0x400d80050012 0x5c0648b168003))) (q (q (w 0x4c29880010012 0x1dd2009c005001a 0x93c003819f01b2 0x22c03d80010df6) (w 0x4c0028009001e 0x12ac0024001801a 0x240068013049e 0x1c0008018800f)) (q (w 0x286c53d80168003 0x1400680010492 0x466c52740078012 0x1bec3538e1300a6) (w 0x286c1408285000e 0x14000824914f6 0x1f403d808b014a 0xc004800d001e)))) (q (w 0x2001c00b0003 0x5400040058022 0x601e8000800f 0x400180052171) (w 0xe 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h55 h95 h107 h123
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u119 := (R u55 Z2806 55)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u107 Z3050 107) 123) 127)
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have u91 := (R u127 (R u123 (R u107 Z3063 107) 123) 127)
  have good : Claims4 f s2577808 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3899,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z749 u31 31) u47 47),Z1504,Z2375⟩,⟨⟨Z261,Z3972,Z261,Z261⟩,(R u82 Z901 82),Z1746,Z2789⟩,⟨⟨Z404,(R (R Z4047 u91 91) u121 121),Z404,Z404⟩,(R u82 Z1109 82),Z1985,Z3320⟩,⟨⟨Z616,Z4129,Z616,Z616⟩,Z1267,(R u98 Z2163 98),Z3619⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3917,(R u1 Z99 1),(R u1 Z99 1)⟩,Z784,Z1533,(R (R Z2482 u111 111) u128 128)⟩,⟨⟨Z309,Z3991,Z309,Z309⟩,Z940,(R u98 Z1828 98),(R u63 (R u55 Z2826 55) 63)⟩,⟨⟨(R u65 Z446 65),Z4064,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1150 u31 31),Z2031,Z3437⟩,⟨⟨Z646,Z4145,Z646,Z646⟩,(R u82 Z1328 82),(R u107 Z2254 107),Z3737⟩⟩,⟨⟨⟨Z159,Z3936,Z159,Z159⟩,Z806,Z1617,(R u55 Z2595 55)⟩,⟨⟨Z340,(R Z4013 u124 124),Z340,Z340⟩,(R u82 Z1009 82),Z1887,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R Z510 u66 66),Z4083,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1199,Z2056,Z3495⟩,⟨⟨Z666,Z4161,Z666,Z666⟩,Z1398,(R (R Z2325 u111 111) u125 125),Z3800⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z3955 u115 115),(R u1 Z201 1),(R u1 Z201 1)⟩,Z822,(R u34 (R u1 Z1669 1) 34),(R u55 Z2704 55)⟩,⟨⟨Z382,Z4030,Z382,Z382⟩,Z1069,(R u34 Z1924 34),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z575,Z4102,Z575,Z575⟩,Z1225,(R u34 Z2122 34),Z3574⟩,⟨Z709,(R (R Z1469 u31 31) u61 61),Z2351,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3903,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z772 u111 111),Z1509,Z2379⟩,⟨⟨Z282,Z3976,Z282,Z282⟩,(R u82 Z907 82),(R u107 Z1781 107),Z2802⟩,⟨⟨(R u1 Z411 1),Z4051,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1119 82),(R (R Z2005 u111 111) u119 119),Z3328⟩,⟨⟨Z621,Z4133,Z621,Z621⟩,Z1288,(R u123 (R u107 Z2206 107) 123),Z3635⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3922,(R u65 Z116 65),(R u65 Z116 65)⟩,Z788,Z1538,(R (R Z2486 u111 111) u128 128)⟩,⟨⟨Z318,Z3997,Z318,Z318⟩,Z970,(R u98 Z1838 98),(R u55 Z2863 55)⟩,⟨⟨(R u65 Z452 65),Z4069,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1178 u119 119),Z2041,Z3456⟩,⟨⟨Z651,(R Z4149 u124 124),Z651,Z651⟩,(R u82 Z1334 82),Z2267,Z3756⟩⟩,⟨⟨⟨Z176,Z3940,Z176,Z176⟩,Z810,(R (R Z1631 u31 31) u64 64),Z2647⟩,⟨⟨Z344,(R Z4017 u91 91),Z344,Z344⟩,Z1021,Z1898,Z2965⟩,⟨⟨Z518,Z4090,Z518,Z518⟩,Z1210,Z2060,Z3505⟩,⟨⟨Z670,(R (R Z4165 u121 121) u124 124),Z670,Z670⟩,Z1403,Z2330,Z3823⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3959 u124 124),(R u1 Z211 1),(R u1 Z211 1)⟩,Z827,(R u98 (R u65 Z1695 65) 98),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z387,(R Z4034 u91 91),Z387,Z387⟩,(R u18 Z1077 18),(R u98 Z1938 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z593,Z4107,Z593,Z593⟩,Z1229,(R u34 Z2132 34),Z3589⟩,⟨Z716,Z1478,Z2359,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3908,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z776 u95 95) u111 111),Z1515,(R (R Z2456 u47 47) u64 64)⟩,⟨⟨Z293,Z3980,Z293,Z293⟩,(R u82 Z914 82),(R u34 Z1811 34),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨(R u1 Z421 1),Z4056,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1129,(R (R Z2010 u111 111) u119 119),Z3341⟩,⟨⟨Z631,Z4137,Z631,Z631⟩,(R u18 Z1303 18),(R (R u107 Z2218 107) u111 111),Z3654⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3926,(R u65 Z126 65),(R u65 Z126 65)⟩,Z792,Z1542,(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨Z329,(R Z4005 u115 115),Z329,Z329⟩,(R u18 Z983 18),Z1850,Z2898⟩,⟨⟨(R Z483 u2 2),(R Z4073 u115 115),(R Z483 u2 2),(R Z483 u2 2)⟩,Z1182,Z2045,Z3463⟩,⟨⟨Z656,(R Z4153 u115 115),Z656,Z656⟩,Z1355,(R (R Z2300 u47 47) u61 61),Z3762⟩⟩,⟨⟨⟨Z187,Z3945,Z187,Z187⟩,Z814,(R Z1653 u95 95),Z2667⟩,⟨⟨Z348,Z4021,Z348,Z348⟩,Z1048,(R u34 Z1906 34),Z2991⟩,⟨⟨(R u107 Z542 107),Z4094,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1214,Z2083,Z3536⟩,⟨Z695,Z1412,Z2335,Z3837⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3963,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1732 98),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z392,(R Z4038 u91 91),Z392,Z392⟩,(R u18 Z1087 18),(R u98 Z1948 98),Z3223⟩,⟨⟨Z601,(R Z4111 u121 121),Z601,Z601⟩,Z1235,(R u98 Z2148 98),Z3596⟩,⟨Z720,(R (R Z1496 u95 95) u125 125),Z2364,Z3875⟩⟩⟩,⟨⟨⟨⟨Z88,Z3913,Z88,Z88⟩,Z780,Z1528,(R Z2461 u64 64)⟩,⟨⟨Z302,Z3985,Z302,Z302⟩,Z926,(R u34 Z1815 34),(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨(R u65 Z437 65),Z4060,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u55 Z1139 55),Z2019,Z3417⟩,⟨⟨Z637,(R Z4141 u115 115),Z637,Z637⟩,(R u82 Z1319 82),Z2242,Z3690⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3931,(R u65 Z130 65),(R u65 Z130 65)⟩,Z796,Z1548,(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨Z333,Z4009,Z333,Z333⟩,(R u82 Z999 82),Z1880,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z489,(R Z4077 u124 124),Z489,Z489⟩,Z1191,Z2052,Z3488⟩,⟨⟨Z660,(R Z4157 u115 115),Z660,Z660⟩,(R (R Z1367 u31 31) u59 59),Z2311,Z3767⟩⟩,⟨⟨⟨Z194,Z3949,Z194,Z194⟩,Z818,(R (R Z1657 u95 95) u128 128),(R Z2696 u115 115)⟩,⟨⟨Z356,Z4026,Z356,Z356⟩,Z1058,(R u34 Z1917 34),(R (R Z3015 u121 121) u124 124)⟩,⟨⟨(R u107 Z551 107),(R Z4098 u121 121),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1218,(R u107 Z2103 107),Z3560⟩,⟨Z703,(R (R Z1442 u91 91) u124 124),Z2342,Z3849⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3967,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1739 98),Z2782⟩,⟨⟨Z400,(R Z4043 u91 91),Z400,Z400⟩,(R u18 Z1094 18),(R u55 Z1961 55),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z612,Z4125,Z612,Z612⟩,Z1248,(R u98 Z2157 98),Z3615⟩,⟨Z724,Z1500,Z2369,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3900,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z750 u31 31) u47 47),Z1506,Z2376⟩,⟨⟨Z262,Z3973,Z262,Z262⟩,(R u82 Z902 82),Z1753,Z2793⟩,⟨⟨Z405,(R (R Z4048 u91 91) u124 124),Z405,Z405⟩,(R u82 Z1113 82),Z1988,Z3321⟩,⟨⟨Z617,(R Z4130 u121 121),Z617,Z617⟩,(R (R Z1283 u91 91) u121 121),Z2166,Z3620⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3918,(R u1 Z100 1),(R u1 Z100 1)⟩,Z785,Z1534,(R Z2483 u111 111)⟩,⟨⟨Z310,Z3992,Z310,Z310⟩,Z949,(R u98 Z1829 98),Z2859⟩,⟨⟨(R u65 Z447 65),Z4065,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1158,Z2034,Z3439⟩,⟨⟨Z647,Z4146,Z647,Z647⟩,(R u82 Z1329 82),(R u107 Z2256 107),Z3739⟩⟩,⟨⟨⟨Z160,(R Z3937 u121 121),Z160,Z160⟩,Z807,(R (R Z1628 u31 31) u64 64),Z2598⟩,⟨⟨Z341,(R Z4014 u124 124),Z341,Z341⟩,(R u82 Z1010 82),Z1892,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z512,Z4084,Z512,Z512⟩,Z1200,Z2057,Z3496⟩,⟨⟨Z667,(R Z4162 u121 121),Z667,Z667⟩,Z1399,(R (R Z2326 u111 111) u125 125),Z3813⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3956,(R u1 Z205 1),(R u1 Z205 1)⟩,Z823,(R u98 (R u65 Z1689 65) 98),(R u55 Z2712 55)⟩,⟨⟨Z383,(R Z4031 u121 121),Z383,Z383⟩,Z1070,(R u98 Z1932 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z581,Z4104,Z581,Z581⟩,Z1226,(R u34 Z2125 34),Z3575⟩,⟨Z713,(R (R Z1470 u31 31) u61 61),Z2356,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3904,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z773 u95 95) u111 111),Z1510,Z2380⟩,⟨⟨Z287,Z3977,Z287,Z287⟩,(R u82 Z909 82),(R u107 Z1790 107),Z2804⟩,⟨⟨(R u1 Z414 1),Z4052,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1120 82),(R Z2006 u111 111),Z3333⟩,⟨⟨Z622,Z4134,Z622,Z622⟩,(R u18 Z1290 18),(R u123 (R u107 Z2210 107) 123),Z3637⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3923 u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,Z789,Z1539,(R Z2487 u128 128)⟩,⟨⟨Z320,Z3998,Z320,Z320⟩,(R u18 Z971 18),(R u98 Z1839 98),(R u55 Z2865 55)⟩,⟨⟨Z455,Z4070,Z455,Z455⟩,(R (R Z1179 u95 95) u119 119),Z2042,Z3458⟩,⟨⟨Z652,(R Z4150 u124 124),Z652,Z652⟩,Z1337,Z2276,Z3758⟩⟩,⟨⟨⟨Z184,Z3942,Z184,Z184⟩,Z811,Z1643,Z2652⟩,⟨⟨Z345,Z4018,Z345,Z345⟩,Z1023,Z1900,Z2966⟩,⟨⟨Z524,(R Z4091 u115 115),Z524,Z524⟩,Z1211,Z2063,Z3521⟩,⟨⟨Z671,(R Z4166 u121 121),Z671,Z671⟩,Z1404,Z2331,Z3830⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3960,(R u1 Z213 1),(R u1 Z213 1)⟩,Z829,(R u34 (R Z1729 u2 2) 34),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z388,(R Z4035 u91 91),Z388,Z388⟩,(R u18 Z1081 18),(R u98 Z1942 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z594,(R Z4108 u115 115),Z594,Z594⟩,Z1230,(R u34 Z2135 34),Z3591⟩,⟨Z717,Z1481,Z2361,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3909,(R u65 Z31 65),(R u65 Z31 65)⟩,Z777,Z1516,(R (R Z2458 u47 47) u64 64)⟩,⟨⟨(R Z296 u66 66),Z3981,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1812 34),(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨(R u1 Z423 1),Z4057,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u55 Z1133 55),Z2011,Z3385⟩,⟨⟨Z632,(R Z4138 u121 121),Z632,Z632⟩,(R u18 Z1306 18),Z2223,Z3661⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3927,(R u65 Z127 65),(R u65 Z127 65)⟩,Z793,Z1545,(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨Z330,(R Z4006 u115 115),Z330,Z330⟩,(R u18 Z984 18),Z1852,Z2901⟩,⟨⟨(R Z484 u2 2),Z4074,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1184,Z2046,Z3464⟩,⟨⟨Z657,(R Z4154 u115 115),Z657,Z657⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2302 u47 47) u61 61),Z3763⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3946,(R Z190 u66 66),(R Z190 u66 66)⟩,Z815,(R (R Z1654 u95 95) u128 128),Z2670⟩,⟨⟨Z349,Z4022,Z349,Z349⟩,Z1051,(R u34 Z1911 34),Z3010⟩,⟨⟨Z543,Z4095,Z543,Z543⟩,Z1215,(R u107 Z2091 107),Z3546⟩,⟨Z700,Z1413,Z2337,Z3840⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3964 u91 91),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1735 98),Z2753⟩,⟨⟨Z395,(R Z4040 u91 91),Z395,Z395⟩,(R u18 Z1088 18),(R u98 Z1949 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z605,(R Z4112 u124 124),Z605,Z605⟩,Z1236,(R u98 Z2151 98),Z3602⟩,⟨Z721,(R (R Z1497 u95 95) u125 125),Z2365,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3914,(R u1 Z89 1),(R u1 Z89 1)⟩,Z781,Z1529,Z2472⟩,⟨⟨Z305,Z3986,Z305,Z305⟩,Z934,Z1824,(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨(R u65 Z440 65),Z4061,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u55 Z1142 55),Z2020,Z3418⟩,⟨⟨Z638,(R Z4142 u115 115),Z638,Z638⟩,(R u82 Z1322 82),(R Z2247 u43 43),Z3726⟩⟩,⟨⟨⟨Z139,Z3933,Z139,Z139⟩,Z797,Z1551,(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨Z334,Z4010,Z334,Z334⟩,(R u82 Z1000 82),Z1881,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z497,Z4078,Z497,Z497⟩,Z1192,Z2053,Z3489⟩,⟨⟨Z663,Z4158,Z663,Z663⟩,Z1394,Z2320,Z3773⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3951,(R u1 Z195 1),(R u1 Z195 1)⟩,Z819,Z1659,(R (R Z2697 u115 115) u124 124)⟩,⟨⟨Z377,Z4027,Z377,Z377⟩,Z1063,(R u34 Z1918 34),Z3087⟩,⟨⟨(R u107 Z556 107),(R Z4099 u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1222,(R Z2115 u121 121),Z3561⟩,⟨Z704,(R (R Z1444 u91 91) u124 124),Z2343,Z3854⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3968,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1740 98),Z2783⟩,⟨⟨Z401,(R (R Z4044 u91 91) u115 115),Z401,Z401⟩,(R u18 Z1095 18),(R u55 Z1968 55),(R Z3229 u128 128)⟩,⟨⟨Z613,Z4126,Z613,Z613⟩,Z1251,(R u98 Z2158 98),Z3616⟩,⟨Z735,Z1501,Z2370,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3901 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,Z752,Z1507,Z2377⟩,⟨⟨Z275,Z3974,Z275,Z275⟩,(R u82 Z903 82),(R u107 Z1777 107),Z2794⟩,⟨⟨Z406,(R Z4049 u91 91),Z406,Z406⟩,(R u82 Z1114 82),Z1991,Z3325⟩,⟨⟨Z618,(R Z4131 u124 124),Z618,Z618⟩,(R (R Z1285 u91 91) u121 121),(R u123 (R u107 Z2199 107) 123),Z3632⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3919,(R u1 Z102 1),(R u1 Z102 1)⟩,Z786,Z1535,(R (R Z2484 u111 111) u128 128)⟩,⟨⟨Z314,Z3993,Z314,Z314⟩,(R (R Z965 u91 91) u115 115),(R u98 Z1836 98),(R u55 Z2860 55)⟩,⟨⟨(R u65 Z449 65),Z4066,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1167,Z2039,Z3445⟩,⟨⟨Z648,(R Z4147 u121 121),Z648,Z648⟩,(R u82 Z1331 82),(R u107 Z2258 107),Z3741⟩⟩,⟨⟨⟨Z172,(R Z3938 u124 124),Z172,Z172⟩,Z808,(R (R Z1629 u31 31) u64 64),(R u55 Z2601 55)⟩,⟨⟨Z342,Z4015,Z342,Z342⟩,(R u82 Z1011 82),Z1893,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z513,Z4085,Z513,Z513⟩,Z1202,Z2058,Z3498⟩,⟨⟨Z668,(R Z4163 u124 124),Z668,Z668⟩,Z1400,(R (R Z2328 u111 111) u125 125),Z3816⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3957,(R u1 Z206 1),(R u1 Z206 1)⟩,Z824,(R u98 (R u65 Z1692 65) 98),(R u55 Z2716 55)⟩,⟨⟨Z385,(R Z4032 u124 124),Z385,Z385⟩,Z1072,(R u98 Z1936 98),Z3177⟩,⟨⟨Z588,Z4105,Z588,Z588⟩,Z1227,(R u34 Z2128 34),Z3578⟩,⟨Z714,(R (R Z1471 u31 31) u61 61),Z2357,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3905,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z774 u95 95) u111 111),Z1512,Z2381⟩,⟨⟨Z288,(R Z3978 u121 121),Z288,Z288⟩,(R u82 Z910 82),(R Z1795 u115 115),Z2805⟩,⟨⟨(R u1 Z415 1),Z4053,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1121 82),(R (R Z2008 u111 111) u119 119),Z3337⟩,⟨⟨Z628,(R Z4135 u115 115),Z628,Z628⟩,(R u18 Z1297 18),(R u123 (R u107 Z2212 107) 123),Z3639⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3924,(R u65 Z118 65),(R u65 Z118 65)⟩,Z790,Z1540,Z2511⟩,⟨⟨Z323,Z3999,Z323,Z323⟩,(R u18 Z974 18),(R u98 Z1840 98),(R u55 Z2866 55)⟩,⟨⟨Z459,Z4071,Z459,Z459⟩,(R (R Z1180 u95 95) u119 119),Z2043,Z3460⟩,⟨⟨Z653,Z4151,Z653,Z653⟩,Z1344,(R (R Z2297 u47 47) u61 61),Z3759⟩⟩,⟨⟨⟨Z185,Z3943,Z185,Z185⟩,Z812,Z1646,Z2655⟩,⟨⟨Z346,Z4019,Z346,Z346⟩,Z1043,Z1901,Z2968⟩,⟨⟨Z529,(R Z4092 u115 115),Z529,Z529⟩,Z1212,Z2064,Z3524⟩,⟨⟨Z692,(R Z4167 u124 124),Z692,Z692⟩,Z1406,Z2332,Z3833⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3961,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 (R u1 Z833 1) 18),(R u98 Z1730 98),(R Z2749 u119 119)⟩,⟨⟨Z389,(R Z4036 u91 91),Z389,Z389⟩,(R u18 Z1082 18),(R u98 Z1943 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z599,Z4109,Z599,Z599⟩,Z1231,(R u34 Z2137 34),Z3593⟩,⟨Z718,Z1490,Z2362,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3911,(R u65 Z32 65),(R u65 Z32 65)⟩,Z778,Z1525,(R (R Z2459 u47 47) u64 64)⟩,⟨⟨(R Z298 u66 66),Z3982,(R Z298 u66 66),(R Z298 u66 66)⟩,Z917,(R u34 Z1813 34),(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨(R u1 Z424 1),Z4058,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1135,Z2013,Z3395⟩,⟨⟨Z633,(R Z4139 u124 124),Z633,Z633⟩,Z1311,Z2235,Z3670⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3928,(R u65 Z128 65),(R u65 Z128 65)⟩,Z794,Z1546,(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨Z331,Z4007,Z331,Z331⟩,(R u82 Z997 82),Z1872,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z486,Z4075,Z486,Z486⟩,Z1187,Z2047,Z3465⟩,⟨⟨Z658,(R (R Z4155 u115 115) u121 121),Z658,Z658⟩,(R (R Z1364 u31 31) u59 59),Z2307,Z3764⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3947,(R Z191 u66 66),(R Z191 u66 66)⟩,Z816,(R (R Z1655 u95 95) u128 128),Z2692⟩,⟨⟨Z352,Z4024,Z352,Z352⟩,Z1053,(R u34 Z1912 34),(R (R Z3012 u121 121) u124 124)⟩,⟨⟨(R u107 Z545 107),Z4096,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1216,(R u107 Z2094 107),Z3547⟩,⟨Z701,Z1432,Z2339,Z3841⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3965,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1736 98),Z2776⟩,⟨⟨Z398,(R Z4041 u91 91),Z398,Z398⟩,(R u18 Z1089 18),(R u98 Z1950 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z607,Z4113,Z607,Z607⟩,Z1239,(R u98 Z2152 98),Z3613⟩,⟨Z722,(R Z1498 u125 125),Z2367,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z3915 u121 121),(R u1 Z90 1),(R u1 Z90 1)⟩,Z782,Z1530,Z2474⟩,⟨⟨Z307,Z3987,Z307,Z307⟩,Z935,(R u98 Z1826 98),(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨(R u65 Z441 65),(R Z4062 u121 121),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u55 Z1145 55),Z2026,Z3432⟩,⟨⟨Z643,Z4143,Z643,Z643⟩,(R u82 Z1323 82),(R u107 Z2250 107),Z3733⟩⟩,⟨⟨⟨Z146,(R Z3934 u115 115),Z146,Z146⟩,Z804,Z1552,(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨Z335,(R Z4011 u121 121),Z335,Z335⟩,(R u82 Z1007 82),Z1882,(R Z2911 u128 128)⟩,⟨⟨Z498,Z4079,Z498,Z498⟩,Z1196,Z2054,Z3491⟩,⟨⟨Z664,(R Z4159 u121 121),Z664,Z664⟩,Z1395,(R (R Z2323 u111 111) u125 125),Z3794⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3952,(R u1 Z199 1),(R u1 Z199 1)⟩,Z820,(R u34 (R u1 Z1666 1) 34),Z2700⟩,⟨⟨Z378,(R Z4028 u115 115),Z378,Z378⟩,Z1064,(R u34 Z1922 34),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R Z559 u91 91),(R Z4100 u124 124),(R Z559 u91 91),(R Z559 u91 91)⟩,Z1223,Z2117,Z3564⟩,⟨Z705,Z1447,Z2344,Z3858⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3969,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z890 18),(R u98 Z1742 98),Z2787⟩,⟨⟨Z402,(R Z4045 u91 91),Z402,Z402⟩,(R u82 Z1103 82),(R u55 Z1974 55),Z3317⟩,⟨⟨Z614,(R Z4127 u115 115),Z614,Z614⟩,Z1259,(R u98 Z2160 98),Z3617⟩,⟨(R (R Z747 u31 31) u47 47),Z1502,Z2371,Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3902,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z771 u95 95),Z1508,Z2378⟩,⟨⟨Z277,(R Z3975 u115 115),Z277,Z277⟩,(R u82 Z906 82),Z1779,Z2800⟩,⟨⟨(R u1 Z408 1),Z4050,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1115 82),Z1997,Z3327⟩,⟨⟨Z620,Z4132,Z620,Z620⟩,(R (R Z1287 u91 91) u121 121),(R u123 (R u107 Z2204 107) 123),Z3633⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3921,(R u65 Z115 65),(R u65 Z115 65)⟩,Z787,Z1536,(R (R Z2485 u111 111) u128 128)⟩,⟨⟨Z317,Z3994,Z317,Z317⟩,(R (R Z967 u91 91) u115 115),(R u98 Z1837 98),(R u55 Z2862 55)⟩,⟨⟨(R u65 Z450 65),Z4067,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1177 u95 95) u119 119),Z2040,Z3452⟩,⟨⟨Z650,(R Z4148 u121 121),Z650,Z650⟩,(R u82 Z1332 82),Z2262,Z3745⟩⟩,⟨⟨⟨Z175,Z3939,Z175,Z175⟩,Z809,(R (R Z1630 u31 31) u64 64),(R u55 Z2607 55)⟩,⟨⟨Z343,Z4016,Z343,Z343⟩,(R u82 Z1012 82),Z1894,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z515,Z4086,Z515,Z515⟩,Z1205,Z2059,Z3500⟩,⟨⟨Z669,Z4164,Z669,Z669⟩,Z1401,Z2329,Z3817⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z3958 u121 121),(R u1 Z207 1),(R u1 Z207 1)⟩,Z825,(R u98 (R u65 Z1694 65) 98),Z2736⟩,⟨⟨Z386,Z4033,Z386,Z386⟩,Z1074,(R u98 Z1937 98),Z3196⟩,⟨⟨Z590,Z4106,Z590,Z590⟩,Z1228,(R u34 Z2131 34),Z3579⟩,⟨Z715,(R (R Z1473 u31 31) u61 61),Z2358,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3906,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z775 u95 95) u111 111),Z1513,Z2435⟩,⟨⟨Z289,(R Z3979 u124 124),Z289,Z289⟩,(R u82 Z912 82),(R u34 Z1810 34),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨(R u1 Z420 1),Z4055,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1126,(R (R Z2009 u111 111) u119 119),Z3339⟩,⟨⟨Z630,Z4136,Z630,Z630⟩,(R u18 Z1302 18),(R u123 (R u107 Z2216 107) 123),Z3641⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3925,(R u65 Z125 65),(R u65 Z125 65)⟩,Z791,Z1541,(R (R Z2538 u115 115) u121 121)⟩,⟨⟨Z328,Z4000,Z328,Z328⟩,(R u18 Z981 18),(R u98 Z1841 98),(R u55 Z2869 55)⟩,⟨⟨Z471,Z4072,Z471,Z471⟩,(R (R Z1181 u95 95) u119 119),Z2044,Z3462⟩,⟨⟨Z654,Z4152,Z654,Z654⟩,Z1349,(R (R Z2299 u47 47) u61 61),Z3760⟩⟩,⟨⟨⟨Z186,(R Z3944 u91 91),Z186,Z186⟩,Z813,Z1649,Z2656⟩,⟨⟨Z347,Z4020,Z347,Z347⟩,Z1046,Z1903,Z2989⟩,⟨⟨Z539,Z4093,Z539,Z539⟩,Z1213,Z2070,Z3525⟩,⟨Z694,Z1407,Z2333,Z3835⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3962,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1731 98),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z391,(R Z4037 u91 91),Z391,Z391⟩,(R u18 Z1083 18),(R u98 Z1944 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z600,Z4110,Z600,Z600⟩,Z1234,(R u98 Z2145 98),Z3595⟩,⟨Z719,(R (R Z1495 u95 95) u125 125),Z2363,Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z3912 u115 115),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z779,Z1527,(R (R Z2460 u47 47) u64 64)⟩,⟨⟨Z300,(R Z3984 u91 91),Z300,Z300⟩,Z922,(R u34 Z1814 34),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨(R u65 Z434 65),(R Z4059 u115 115),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u55 Z1136 55),Z2016,Z3412⟩,⟨⟨Z634,Z4140,Z634,Z634⟩,(R u82 Z1316 82),Z2240,Z3680⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3930,(R u65 Z129 65),(R u65 Z129 65)⟩,Z795,Z1547,(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨Z332,Z4008,Z332,Z332⟩,(R u82 Z998 82),Z1875,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z488,(R Z4076 u121 121),Z488,Z488⟩,Z1190,Z2051,Z3467⟩,⟨⟨Z659,(R (R Z4156 u115 115) u124 124),Z659,Z659⟩,(R (R Z1366 u31 31) u59 59),Z2309,Z3765⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3948,(R Z193 u66 66),(R Z193 u66 66)⟩,Z817,(R (R Z1656 u95 95) u128 128),(R (R Z2695 u115 115) u124 124)⟩,⟨⟨Z353,Z4025,Z353,Z353⟩,Z1057,(R u34 Z1916 34),(R (R Z3013 u121 121) u124 124)⟩,⟨⟨(R u107 Z547 107),(R Z4097 u121 121),(R u107 Z547 107),(R u107 Z547 107)⟩,Z1217,Z2097,Z3553⟩,⟨Z702,Z1437,Z2341,Z3848⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3966,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1737 98),Z2781⟩,⟨⟨Z399,(R Z4042 u91 91),Z399,Z399⟩,(R u18 Z1093 18),Z1958,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z611,Z4124,Z611,Z611⟩,Z1242,(R u98 Z2154 98),Z3614⟩,⟨Z723,(R (R Z1499 u95 95) u125 125),Z2368,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z3916 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,Z783,Z1532,Z2476⟩,⟨⟨Z308,Z3988,Z308,Z308⟩,Z937,(R u98 Z1827 98),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨(R u65 Z443 65),(R Z4063 u124 124),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u55 Z1148 55),Z2029,Z3434⟩,⟨⟨Z645,Z4144,Z645,Z645⟩,(R u82 Z1325 82),(R u107 Z2253 107),Z3735⟩⟩,⟨⟨⟨Z158,Z3935,Z158,Z158⟩,Z805,Z1606,(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z336,(R Z4012 u121 121),Z336,Z336⟩,(R u82 Z1008 82),Z1886,Z2922⟩,⟨⟨(R Z509 u66 66),Z4080,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1197,Z2055,Z3493⟩,⟨⟨Z665,(R Z4160 u124 124),Z665,Z665⟩,Z1397,(R Z2324 u111 111),Z3799⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3954,(R u1 Z200 1),(R u1 Z200 1)⟩,Z821,(R u34 (R u1 Z1668 1) 34),(R u55 Z2703 55)⟩,⟨⟨Z380,Z4029,Z380,Z380⟩,Z1065,(R u34 Z1923 34),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z565,Z4101,Z565,Z565⟩,Z1224,(R u34 Z2119 34),Z3572⟩,⟨Z707,Z1452,Z2345,Z3859⟩⟩,⟨⟨⟨Z249,Z3971,Z249,Z249⟩,(R u18 (R Z900 u2 2) 18),(R u98 (R Z1745 u66 66) 98),Z2788⟩,⟨⟨Z403,(R Z4046 u91 91),Z403,Z403⟩,(R u82 Z1107 82),(R Z1980 u47 47),Z3318⟩,⟨⟨Z615,Z4128,Z615,Z615⟩,Z1260,(R u98 Z2161 98),Z3618⟩,⟨(R (R Z748 u31 31) u47 47),Z1503,Z2374,Z3897⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
