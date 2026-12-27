import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s2577932 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 123160135155868) (lf 1966192) (lf 141838208024582)) (node (lf 53330676293663) (lf 7449731119) (lf 53330676293663) (lf 53330676293663)) (node (lf 106114751766673) (lf 139104127525053) (lf 106114751766673) (lf 106114751766673)) (node (lf 864793395251757214) (lf 138548666662936) (lf 864793395251757214) (lf 864793395251757214))) (node (node (lf 114909770817677) (lf 123709890896033) (lf 123159932829786) (lf 114909770817677)) (node (lf 123708011454609) (lf 1999091) (lf 123708011454609) (lf 123708011454609)) (node (lf 531455546046693414) (lf 8658067553) (lf 531455546046693414) (lf 531455546046693414)) (node (lf 1704143) (lf 128653464518686) (lf 1704143) (lf 1704143))) (node (node (lf 50029859676187) (lf 66528037642343) (lf 138553901154406) (lf 50029859676187)) (node (lf 15637881001) (lf 8121147447) (lf 15637881001) (lf 15637881001)) (node (lf 549472143847866410) (lf 3326245) (lf 549472143847866410) (lf 549472143847866410)) (node (lf 4353854988144777773078) (lf 128655075131446) (lf 4353854988144777773078) (lf 4353854988144777773078))) (node (node (lf 423355409148067854) (lf 68727060930667) (lf 423355409148067854) (lf 423355409148067854)) (node (lf 61026184060943) (lf 8389615731) (lf 61026184060943) (lf 61026184060943)) (node (lf 139101174472891) (lf 100065222246416) (lf 139101174472891) (lf 139101174472891)) (node (lf 4501428942383386017818) (lf 1572928) (lf 4501428942383386017818) (lf 4501428942383386017818)))) (node (node (node (lf 10470162573) (lf 6510338127) (lf 119860592590926) (lf 10470162573)) (node (lf 35736342700049) (lf 4722875450107926216784) (lf 35736342700049) (lf 35736342700049)) (node (lf 132504104607889) (lf 139104060407996) (lf 132504104607889) (lf 132504104607889)) (node (lf 576496490458251296) (lf 105563585773596) (lf 576496490458251296) (lf 576496490458251296))) (node (node (lf 47830836387863) (lf 123709555343520) (lf 133055537627226) (lf 47830836387863)) (node (lf 1368103) (lf 2007157) (lf 1368103) (lf 1368103)) (node (lf 12282290327) (lf 8658034753) (lf 12282290327) (lf 12282290327)) (node (lf 1712209) (lf 105564793733166) (lf 1712209) (lf 1712209))) (node (node (lf 50031738740763) (lf 136905372803241) (lf 136355548954736) (lf 50031738740763)) (node (lf 10994736874783114616842) (lf 7986798679) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 12550824091) (lf 3227973) (lf 12550824091) (lf 12550824091)) (node (lf 1761430) (lf 138550679928886) (lf 1761430) (lf 1761430))) (node (node (lf 10671546511) (lf 139104396091565) (lf 10671546511) (lf 10671546511)) (node (lf 495421800352890894) (lf 8255332459) (lf 495421800352890894) (lf 495421800352890894)) (node (lf 139101174472877) (lf 113259361976336) (lf 139101174472877) (lf 139101174472877)) (node (lf 1794202) (lf 126456722931776) (lf 1794202) (lf 1794202)))) (node (node (node (lf 43433863553039) (lf 6376087583) (lf 131955220676686) (lf 43433863553039)) (node (lf 88521357598865) (lf 132507057856689) (lf 88521357598865) (lf 88521357598865)) (node (lf 133603213631667) (lf 1056863) (lf 133603213631667) (lf 133603213631667)) (node (lf 56630687948871) (lf 126454307012636) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 118208171548823) (lf 65427989127207) (lf 128657893703776) (lf 118208171548823)) (node (lf 127005875364007) (lf 136905641320629) (lf 127005875364007) (lf 127005875364007)) (node (lf 66524279136281) (lf 3162371) (lf 66524279136281) (lf 66524279136281)) (node (lf 53331750412305) (lf 131953073193006) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 102265185861787) (lf 4501501009324950700106) (lf 138555109113976) (lf 102265185861787)) (node (lf 3288703019) (lf 4722911483303528562776) (lf 3288703019) (lf 3288703019)) (node (lf 35738222026781) (lf 3309923) (lf 35738222026781) (lf 35738222026781)) (node (lf 136904298930391) (lf 119859250413626) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 18144022470673) (lf 7584211047) (lf 18144022470673) (lf 18144022470673)) (node (lf 35737416622097) (lf 8255266875) (lf 35737416622097) (lf 35737416622097)) (node (lf 1581231) (lf 128652524994576) (lf 1581231) (lf 1581231)) (node (lf 68725718605853) (lf 136352327729216) (lf 68725718605853) (lf 68725718605853)))) (node (node (node (lf 113811198713999) (lf 1843297) (lf 126458199326806) (lf 113811198713999)) (node (lf 123705863938193) (lf 132506722107568) (lf 123705863938193) (lf 123705863938193)) (node (lf 16443187381) (lf 974943) (lf 16443187381) (lf 16443187381)) (node (lf 4058707078566841499718) (lf 113260301500446) (lf 4058707078566841499718) (lf 4058707078566841499718))) (node (node (lf 119309428007063) (lf 15571148966) (lf 128658296356966) (lf 119309428007063)) (node (lf 3825541159) (lf 138555110105268) (lf 3825541159) (lf 3825541159)) (node (lf 136902151184565) (lf 3178789) (lf 136902151184565) (lf 136902151184565)) (node (lf 132506252353681) (lf 113261912113206) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 1302559) (lf 1933547) (lf 1302559) (lf 1302559)) (node (lf 15906218155) (lf 136905641238713) (lf 15906218155) (lf 15906218155)) (node (lf 35738221912093) (lf 3252619) (lf 35738221912093) (lf 35738221912093)) (node (lf 136354476007576) (lf 131953878499386) (lf 136354476007576) (lf 136354476007576))) (node (node (lf 35736342749209) (lf 7449960527) (lf 35736342749209) (lf 35736342749209)) (node (lf 62126769446953) (lf 4722929499901061201980) (lf 62126769446953) (lf 62126769446953)) (node (lf 1532063) (lf 85772107743256) (lf 1532063) (lf 1532063)) (node (lf 123709890977949) (lf 1785946) (lf 123709890977949) (lf 123709890977949))))) (node (node (node (node (lf 2617368583) (lf 138553499295900) (lf 1982578) (lf 2617368583)) (node (lf 35736342732825) (lf 110620845065368920025317422) (lf 35736342732825) (lf 35736342732825)) (node (lf 132504104607917) (lf 139104597410012) (lf 132504104607917) (lf 132504104607917)) (node (lf 1581121) (lf 86871887822876) (lf 1581121) (lf 1581121))) (node (node (lf 114909770817673) (lf 123709823844560) (lf 126458467762266) (lf 114909770817673)) (node (lf 160532187676712) (lf 16376553650) (lf 160532187676712) (lf 160532187676712)) (node (lf 531455546046693398) (lf 8658067521) (lf 531455546046693398) (lf 531455546046693398)) (node (lf 13960339598) (lf 131951999451166) (lf 13960339598) (lf 13960339598))) (node (node (lf 50031738724379) (lf 13282160193960348811304) (lf 131957099724906) (lf 50031738724379)) (node (lf 8560118009301034123400) (lf 7986896999) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 549472143847866394) (lf 3162407) (lf 549472143847866394) (lf 549472143847866394)) (node (lf 1769687) (lf 131953610063926) (lf 1769687) (lf 1769687))) (node (node (lf 88521357615255) (lf 13429734148749316948012) (lf 88521357615255) (lf 88521357615255)) (node (lf 495422350444281894) (lf 8389615723) (lf 495422350444281894) (lf 495422350444281894)) (node (lf 106115557138589) (lf 102264245534736) (lf 106115557138589) (lf 106115557138589)) (node (lf 1802459) (lf 113262583201856) (lf 1802459) (lf 1802459)))) (node (node (node (lf 1171471) (lf 6510338079) (lf 123159127523406) (lf 1171471)) (node (lf 53330676293657) (lf 4722875450107926216752) (lf 53330676293657) (lf 53330676293657)) (node (lf 1466419) (lf 1056891) (lf 1466419) (lf 1466419)) (node (lf 576496490189815840) (lf 1277980) (lf 576496490189815840) (lf 576496490189815840))) (node (node (lf 30238650327059) (lf 63229100089443) (lf 136354072559706) (lf 30238650327059)) (node (lf 56628540203047) (lf 68727597867123) (lf 56628540203047) (lf 56628540203047)) (node (lf 828762948696850582) (lf 8657969249) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 53331750412365) (lf 1425454) (lf 53331750412365) (lf 53331750412365))) (node (node (lf 120407194837147) (lf 136355080093864) (lf 138554572243056) (lf 120407194837147)) (node (lf 129205167055019) (lf 7986798647) (lf 129205167055019) (lf 129205167055019)) (node (lf 1548349) (lf 3293509) (lf 1548349) (lf 1548349)) (node (lf 1777753) (lf 105565599039546) (lf 1777753) (lf 1777753))) (node (node (lf 720663361889681550) (lf 138554371817644) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 11745452199) (lf 8255332443) (lf 11745452199) (lf 11745452199)) (node (lf 139101174472861) (lf 119856431841296) (lf 139101174472861) (lf 139101174472861)) (node (lf 1810525) (lf 128655746220096) (lf 1810525) (lf 1810525)))) (node (node (node (lf 43432789794827) (lf 6376054863) (lf 133054732320846) (lf 43432789794827)) (node (lf 123708011454623) (lf 132506990739664) (lf 123708011454623) (lf 123708011454623)) (node (lf 102266796671155) (lf 1007735) (lf 102266796671155) (lf 102266796671155)) (node (lf 58829979639883) (lf 102265185058846) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 118209782161559) (lf 4353927054535982596166) (lf 131956428636256) (lf 118209782161559)) (node (lf 100067236446375) (lf 139104664576181) (lf 100067236446375) (lf 100067236446375)) (node (lf 66524816023605) (lf 3187075) (lf 66524816023605) (lf 66524816023605)) (node (lf 132506252353743) (lf 102266795671606) (lf 132506252353743) (lf 132506252353743))) (node (node (lf 51131384569883) (lf 4501501009324950700074) (lf 51131384569883) (lf 51131384569883)) (node (lf 7315234859) (lf 4722911483303528562744) (lf 7315234859) (lf 7315234859)) (node (lf 68723839311931) (lf 3309929) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709622509721) (lf 123157785346106) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 35736342749213) (lf 7584211023) (lf 35736342749213) (lf 35736342749213)) (node (lf 62126769446959) (lf 8255135803) (lf 62126769446959) (lf 62126769446959)) (node (lf 1581215) (lf 131951059927056) (lf 1581215) (lf 1581215)) (node (lf 68725987057749) (lf 138551351017536) (lf 68725987057749) (lf 68725987057749)))) (node (node (node (lf 113811198828687) (lf 4722803383716721328160) (lf 133055269191766) (lf 113811198828687)) (node (lf 123708011454621) (lf 1990771) (lf 123708011454621) (lf 123708011454621)) (node (lf 16443220149) (lf 576527830432464990) (lf 16443220149) (lf 16443220149)) (node (lf 4058707078566841499662) (lf 119857371365406) (lf 4058707078566841499662) (lf 4058707078566841499662))) (node (node (lf 119307817394313) (lf 15571148966) (lf 131956831289446) (lf 119307817394313)) (node (lf 3825606697) (lf 8121147507) (lf 3825606697) (lf 3825606697)) (node (lf 106115288604825) (lf 3195173) (lf 106115288604825) (lf 106115288604825)) (node (lf 63228026216531) (lf 119858981978166) (lf 63228026216531) (lf 63228026216531))) (node (node (lf 423355959239458838) (lf 15839617194) (lf 423355959239458838) (lf 423355959239458838)) (node (lf 15906349229) (lf 136904835801273) (lf 15906349229) (lf 15906349229)) (node (lf 68723839311917) (lf 3187075) (lf 68723839311917) (lf 68723839311917)) (node (lf 4501428942933745877066) (lf 133053390143546) (lf 4501428942933745877066) (lf 4501428942933745877066))) (node (node (lf 53328528793625) (lf 7449960495) (lf 53328528793625) (lf 53328528793625)) (node (lf 91882494582086001678942224) (lf 4722929499900524331068) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1499311) (lf 102264782405656) (lf 1499311) (lf 1499311)) (node (lf 139103053766813) (lf 1835104) (lf 139103053766813) (lf 139103053766813))))) (node (node (node (node (lf 10201727113) (lf 6510338139) (lf 2031736) (lf 10201727113)) (node (lf 53328528777241) (lf 1974385) (lf 53328528777241) (lf 53328528777241)) (node (lf 106114751733905) (lf 139104597409980) (lf 106114751733905) (lf 106114751733905)) (node (lf 35738222010417) (lf 100066027552796) (lf 35738222010417) (lf 35738222010417))) (node (node (lf 1237015) (lf 123709823844512) (lf 128657491050586) (lf 1237015)) (node (lf 1482925) (lf 16376553650) (lf 1482925) (lf 1482925)) (node (lf 531454995955236886) (lf 8658034801) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 13960339598) (lf 136350046027806) (lf 13960339598) (lf 13960339598))) (node (node (lf 32437673615379) (lf 136905372803303) (lf 136355146301546) (lf 32437673615379)) (node (lf 1400875) (lf 7986896983) (lf 1400875) (lf 1400875)) (node (lf 549472143847800858) (lf 3244331) (lf 549472143847800858) (lf 549472143847800858)) (node (lf 14497276054) (lf 133053121708086) (lf 14497276054) (lf 14497276054))) (node (node (lf 10805829787) (lf 13429788193594314162220) (lf 10805829787) (lf 10805829787)) (node (lf 495422350444281870) (lf 8389615707) (lf 495422350444281870) (lf 495422350444281870)) (node (lf 139101174472885) (lf 105562780467216) (lf 139101174472885) (lf 139101174472885)) (node (lf 14765744282) (lf 119859653066816) (lf 14765744282) (lf 14765744282)))) (node (node (node (lf 25840603766799) (lf 6376087639) (lf 126457662455886) (lf 25840603766799)) (node (lf 53330676293649) (lf 4722875450107657584688) (lf 53330676293649) (lf 53330676293649)) (node (lf 63225878470707) (lf 1056887) (lf 63225878470707) (lf 63225878470707)) (node (lf 869298094524989600) (lf 119857237147676) (lf 869298094524989600) (lf 869298094524989600))) (node (node (lf 30238650327047) (lf 194620672491619) (lf 138553095848026) (lf 30238650327047)) (node (lf 10847144912192706764806) (lf 66528306159669) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 35737953558581) (lf 8657969217) (lf 35737953558581) (lf 35737953558581)) (node (lf 53331750412361) (lf 126455514972206) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 120409073885339) (lf 136355549880488) (lf 136355683172466) (lf 120409073885339)) (node (lf 102266259734699) (lf 7986667575) (lf 102266259734699) (lf 102266259734699)) (node (lf 35738222026805) (lf 3342661) (lf 35738222026805) (lf 35738222026805)) (node (lf 66526963769431) (lf 1523770) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 1318945) (lf 138554573168812) (lf 1318945) (lf 1318945)) (node (lf 11745452175) (lf 8255332411) (lf 11745452175) (lf 11745452175)) (node (lf 1581243) (lf 123154966773776) (lf 1581243) (lf 1581243)) (node (lf 53332555817045) (lf 131954281152576) (lf 53332555817045) (lf 53332555817045)))) (node (node (node (lf 43433863667727) (lf 6376054815) (lf 136353267253326) (lf 43433863667727)) (node (lf 106113677893785) (lf 132506990739632) (lf 106113677893785) (lf 106113677893785)) (node (lf 133053390700723) (lf 1007711) (lf 133053390700723) (lf 133053390700723)) (node (lf 7315628109) (lf 105563719991326) (lf 7315628109) (lf 7315628109))) (node (node (lf 118209782210711) (lf 4353927054535982596134) (lf 136354475212896) (lf 118209782210711)) (node (lf 126456052433063) (lf 139104933028021) (lf 126456052433063) (lf 126456052433063)) (node (lf 66524816023593) (lf 3293443) (lf 66524816023593) (lf 66524816023593)) (node (lf 123709085573265) (lf 105565330604086) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 121508719730843) (lf 4501501009324950503466) (lf 121508719730843) (lf 121508719730843)) (node (lf 7315267629) (lf 4722911483303528431672) (lf 7315267629) (lf 7315267629)) (node (lf 35738221977629) (lf 3244397) (lf 35738221977629) (lf 35738221977629)) (node (lf 136903762043033) (lf 126456320278586) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 53328528793629) (lf 7584210991) (lf 53328528793629) (lf 53328528793629)) (node (lf 35737416605713) (lf 2072701) (lf 35737416605713) (lf 35737416605713)) (node (lf 1532087) (lf 136349106503696) (lf 1532087) (lf 1532087)) (node (lf 68725987057741) (lf 1687630) (lf 68725987057741) (lf 68725987057741)))) (node (node (node (lf 95668115996815) (lf 4722803383716452892704) (lf 136353804124246) (lf 95668115996815)) (node (lf 106113677861009) (lf 65428660183123) (lf 106113677861009) (lf 106113677861009)) (node (lf 1499191) (lf 8658067577) (lf 1499191) (lf 1499191)) (node (lf 4058707078566841466894) (lf 123155906297886) (lf 4058707078566841466894) (lf 4058707078566841466894))) (node (node (lf 1269787) (lf 1892518) (lf 133056342933606) (lf 1269787)) (node (lf 15637749927) (lf 8121147495) (lf 15637749927) (lf 15637749927)) (node (lf 136902151184553) (lf 3227941) (lf 136902151184553) (lf 136902151184553)) (node (lf 1761367) (lf 123157516910646) (lf 1761367) (lf 1761367))) (node (node (lf 423355959239458830) (lf 1925290) (lf 423355959239458830) (lf 423355959239458830)) (node (lf 8707709976289488486540) (lf 136905574121656) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 68723839311901) (lf 3219847) (lf 68723839311901) (lf 68723839311901)) (node (lf 4501428942933745877018) (lf 136351925076026) (lf 4501428942933745877018) (lf 4501428942933745877018))) (node (node (lf 35736342749201) (lf 7449927759) (lf 35736342749201) (lf 35736342749201)) (node (lf 106114751783057) (lf 139104664527069) (lf 106114751783057) (lf 106114751783057)) (node (lf 1499295) (lf 1245208) (lf 1499295) (lf 1499295)) (node (lf 139103322218653) (lf 1884262) (lf 139103322218653) (lf 139103322218653))))) (node (node (node (node (lf 2885902347) (lf 6510338135) (lf 2064508) (lf 2885902347)) (node (lf 53330676293661) (lf 70926084153393) (lf 53330676293661) (lf 53330676293661)) (node (lf 132504104607913) (lf 139104597278908) (lf 132504104607913) (lf 132504104607913)) (node (lf 576496490458316832) (lf 102265050841116) (lf 576496490458316832) (lf 576496490458316832))) (node (node (lf 30238650343447) (lf 123709823778976) (lf 131956025983066) (lf 30238650343447)) (node (lf 12081004712) (lf 1990834) (lf 12081004712) (lf 12081004712)) (node (lf 12282388647) (lf 8658034785) (lf 12282388647) (lf 12282388647)) (node (lf 1695886) (lf 138549069316126) (lf 1695886) (lf 1695886))) (node (node (lf 32437673615371) (lf 132506789404841) (lf 138554169589866) (lf 32437673615371)) (node (lf 58827831894059) (lf 7986896951) (lf 58827831894059) (lf 58827831894059)) (node (lf 549471593488007194) (lf 3211569) (lf 549471593488007194) (lf 549471593488007194)) (node (lf 14497276054) (lf 136351656640566) (lf 14497276054) (lf 14497276054))) (node (node (lf 87421577519247) (lf 139104396091627) (lf 87421577519247) (lf 87421577519247)) (node (lf 495422350444249102) (lf 8389615675) (lf 495422350444249102) (lf 495422350444249102)) (node (lf 106115557073053) (lf 1179664) (lf 106115557073053) (lf 106115557073053)) (node (lf 14765744282) (lf 123158187999296) (lf 14765744282) (lf 14765744282)))) (node (node (node (lf 43432789811215) (lf 6376087631) (lf 128656685744206) (lf 43432789811215)) (node (lf 123705863954589) (lf 132507057856721) (lf 123705863954589) (lf 123705863954589)) (node (lf 133602945179827) (lf 1056879) (lf 133602945179827) (lf 133602945179827)) (node (lf 178126521466952) (lf 123155772080156) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 47832447049751) (lf 1892455) (lf 126458870415456) (lf 47832447049751)) (node (lf 127005875314855) (lf 139104933028083) (lf 127005875314855) (lf 127005875314855)) (node (lf 66524816023607) (lf 8657838145) (lf 66524816023607) (lf 66524816023607)) (node (lf 62128917192783) (lf 128654538260526) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 120409073901723) (lf 1925227) (lf 138554706460786) (lf 120409073901723)) (node (lf 128655344124075) (lf 2039929) (lf 128655344124075) (lf 128655344124075)) (node (lf 35738222026797) (lf 3318163) (lf 35738222026797) (lf 35738222026797)) (node (lf 66526963769417) (lf 113262180548666) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 18144022470681) (lf 7584211051) (lf 18144022470681) (lf 18144022470681)) (node (lf 1450033) (lf 8255266907) (lf 1450033) (lf 1450033)) (node (lf 1581239) (lf 126453501706256) (lf 1581239) (lf 1581239)) (node (lf 68725987057755) (lf 133053792796736) (lf 68725987057755) (lf 68725987057755)))) (node (node (node (lf 113810124972175) (lf 6375989279) (lf 138552290541646) (lf 113810124972175)) (node (lf 106113677893777) (lf 132506990543024) (lf 106113677893777) (lf 106113677893777)) (node (lf 16443154611) (lf 974959) (lf 16443154611) (lf 16443154611)) (node (lf 1695823) (lf 1294366) (lf 1695823) (lf 1695823))) (node (node (lf 100066162573463) (lf 1900775) (lf 138553498501216) (lf 100066162573463)) (node (lf 3288670247) (lf 136355885498548) (lf 3288670247) (lf 3288670247)) (node (lf 136901614297241) (lf 3350935) (lf 136901614297241) (lf 136901614297241)) (node (lf 132505178595473) (lf 1490998) (lf 132505178595473) (lf 132505178595473))) (node (node (lf 121506840682637) (lf 4501501008774590709802) (lf 121506840682637) (lf 121506840682637)) (node (lf 11879686315) (lf 4722911483302723125304) (lf 11879686315) (lf 11879686315)) (node (lf 68723839311925) (lf 3309935) (lf 68723839311925) (lf 68723839311925)) (node (lf 136904298930329) (lf 128655343566906) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 18144022437905) (lf 7449960551) (lf 18144022437905) (lf 18144022437905)) (node (lf 35737416572945) (lf 4722929499901061333052) (lf 35737416572945) (lf 35737416572945)) (node (lf 1532079) (lf 138548129792016) (lf 1532079) (lf 1532079)) (node (lf 139103322218715) (lf 1753174) (lf 139103322218715) (lf 139103322218715)))) (node (node (node (lf 1187857) (lf 123709890961617) (lf 138552827412566) (lf 1187857)) (node (lf 123708011454617) (lf 4501537042520553046066) (lf 123708011454617) (lf 123708011454617)) (node (lf 65424767508503) (lf 8658067569) (lf 65424767508503) (lf 65424767508503)) (node (lf 4058707078016750108686) (lf 126454441230366) (lf 4058707078016750108686) (lf 4058707078016750108686))) (node (node (lf 32437673631771) (lf 1908841) (lf 136354877866086) (lf 32437673631771)) (node (lf 15637815465) (lf 8121147479) (lf 15637815465) (lf 15637815465)) (node (lf 1531963) (lf 3309861) (lf 1531963) (lf 1531963)) (node (lf 4353854988144777773126) (lf 126456051843126) (lf 4353854988144777773126) (lf 4353854988144777773126))) (node (node (lf 423355959239426062) (lf 1941613) (lf 423355959239426062) (lf 423355959239426062)) (node (lf 1433647) (lf 136904768684216) (lf 1433647) (lf 1433647)) (node (lf 106115557187741) (lf 86871082516496) (lf 106115557187741) (lf 106115557187741)) (node (lf 4501428942933745811482) (lf 138550948364346) (lf 4501428942933745811482) (lf 4501428942933745811482))) (node (node (lf 53328528793617) (lf 7449927727) (lf 53328528793617) (lf 53328528793617)) (node (lf 132503030849681) (lf 139104664527037) (lf 132503030849681) (lf 132503030849681)) (node (lf 1433759) (lf 119856968712216) (lf 1433759) (lf 1433759)) (node (lf 138553499295962) (lf 1917034) (lf 138553499295962) (lf 138553499295962))))))
set_option maxRecDepth 65536 in
private def p2577932 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeb621d82750759 0xeb4138827f0761 0x114e024805a875b 0x1156040820b0439) (w 0xc6a22bc2f30635 0x4bc090445984e2 0x117605e824c88b7 0x62a22fc0ab01c5)) (q (w 0xbc229446181e6 0xf42231c2070102 0x1062232c2ef05e2 0x107220cc2bd057e) (w 0x106620c843f0592 0x392233c04900b9 0x1f41b64469818e 0x46415c436d8102))) (q (q (w 0x11b607980e288d7 0x61a237c24105ad 0x11c6190808102a6 0x962239c2af0549) (w 0xb941ef447584ce 0x81c1fb447787a2 0x42c0a1420787f6 0x11ee16683c888f3)) (q (w 0xef41f3812f0869 0x11fe17082f888fb 0xcde05183370681 0xd061f882bb07dd) (w 0x10d21f7c31d074d 0x8ea240c321063a 0xbcc212423b848e 0x1002123c46507ae)))) (q (q (q (w 0xfda212c3fd04e2 0xf8a232c397042a 0xec21d4c3a90502 0xeba1d8c44304f6) (w 0xebe1d8827504de 0x50a1d8c0c70289 0x97c14a4483821a 0xccc1988000890b)) (q (w 0x98613082fa8663 0x3a217dc10d0281 0x4bc0c543338156 0x96e133825a890f) (w 0xfd2090c10d0241 0x11ba244c3fb0412 0x492188c3190622 0x2fc1254125804a))) (q (q (w 0x89a125c293052e 0x440724319811e 0x122e055823488df 0x69a145c2410515) (w 0x69a033c1e900ce 0x6cc0d0401b8036 0x8dc05e80b2891b 0xc441fe848f847a)) (q (w 0xedc1be84050262 0xd401881cb03a2 0x123420081c90386 0xfe410683f70036) (w 0xfe410783f48037 0xfdc10983f48623 0x6e033801a8427 0x16a033c1f903cd))))) (q (q (q (q (w 0xa9a248c2150052 0xaec18d44938222 0x124601f8490892b 0x77a24bc329030d) (w 0x64c12b44998092 0x126e007805c84af 0x69224ec03f00b5 0x6bc144449f802e)) (q (w 0x128e017805a8943 0x63a057c0af0475 0xb9c18d423b869a 0x9f412084a0869b) (w 0x129e172831a894b 0x12820ccc1910331 0x6440df44a18656 0xd261a4818e837f))) (q (q (w 0x117611b845d0479 0x70c0e4803303b1 0x63e1a5818e8067 0xa8415381170571) (w 0xd2e017812283b3 0x115224cc2f30931 0x8442294455865e 0x126e10b849a8953)) (q (w 0x1292255c20b00b5 0xb3418d44a58656 0x619a8000895b 0x28a19ac3390145) (w 0xcf405143398676 0x28e19f80a28677 0xd0a141c3570505 0xd7419c433d86b6)))) (q (q (q (w 0xcee1ac833a8673 0x219fc3590691 0xd3c0c74001869e 0xd0e160845a831f) (w 0x12621a4c2150945 0x9d4236434f8422 0xd6603f849a86af 0x66613b81930331)) (q (w 0x6221adc2ef0635 0x9e41ad435d82a6 0x19603281e686b7 0xc6a0adc15b066d) (w 0xbc02f43378582 0xaec175831a88b7 0x126602181dc88db 0x96412e80d904d9))) (q (q (w 0x71e01281c684db 0x69a0dfc1bb037d 0xbb418d449b8016 0x12be0a984968947) (w 0x77602081f103b9 0xc0c184811b056d 0x94406982648237 0x99601881c481a7)) (q (w 0xa8a131c35504c5 0x322159c10f0566 0x86a064c33b068a 0x72c22a42b7835e) (w 0x115601f8144868b 0x6fa258c245046d 0x9425541bf8586 0x12d613483048967)))))) (q (q (q (q (q (w 0xd1a25bc0d90199 0x12a207dc0fb0672 0xabc1504339805e 0x7060dd81c0868f) (w 0x93225cc4190635 0x9e41dc40bf817e 0xb8c130424d8782 0x12ee079818884c3)) (q (w 0x12f60998157030d 0x7a2251c2c30945 0x3c41ae404f809e 0x70616281c081e3) (w 0xfea0efc19303bd 0x44a25fc3970416 0x44e15382a1022e 0x45e12e84b704b1))) (q (q (w 0x81a034c069097d 0x5cc1f042078392 0x1a60348206896f 0x1a603481a70911) (w 0xef2103c22b0469 0x8341fc423582fa 0x4400a835e8913 0xe6400683688023)) (q (w 0x5402f40118022 0xe5403f83648733 0xc7c144436587ce 0x11ae23582a28513) (w 0x972250c2410941 0xaa415240cb8196 0xa3613a828c854b 0xa2e13f80f30515)))) (q (q (q (w 0x392154c2f30931 0xb0c11944998022 0x2c40ba80cc8467 0x12fe00c81a2819b) (w 0x120421b832708a1 0x6cc0dc80108903 0xd7c046839c8983 0x6bc1dc435f86da)) (q (w 0xcac146436d8786 0x11a613d84688987 0x13160a880870311 0x1a2263c16f076d) (w 0xd41fb401b8036 0xd7e1af83648993 0x9821aec32306b9 0x8340e04261863e))) (q (q (w 0x66610781988383 0x119a0eec21103b9 0x83c0df43658422 0x119e18e84bc837f) (w 0xada10ac21508b5 0xc9414542b78656 0x116e18e84948517 0x76a24ac32305f1)) (q (w 0x81410d41db841a 0x336066812a840b 0x772095c3270439 0x82415b41dd85ca) (w 0x3c619180f08413 0x95a106c2e108b5 0x83c1ad425784f2 0xd6e1968460856f))))) (q (q (q (q (w 0x1252151c2b90545 0x2141c442b982ba 0xfdc26481c8810b 0x9860ae826088b7) (w 0xa52152c2a505f1 0x1217cc2dd05fe 0x2d4061803b0046 0x5bc16f8299091e)) (q (w 0x5c40838249031a 0x8e13480a6800b 0xee16e8295056a 0x37402b80210011) (w 0x9a406782970612 0x2615a80a7022e 0x9ec11582cb0915 0xff415083b70806))) (q (q (w 0xc1413383ab07fe 0xec11f82450012 0x5c40c6816d02de 0xa4416e4009800a) (w 0x9ec21c4021860a 0x84004403b84fe 0x8415a80a68043 0x160048103000a)) (q (w 0x29a004c1710755 0x86002816502d2 0xbc4063827b04a9 0x2d6176848280af) (w 0x84083824905f1 0x64c1a74005800a 0x4e409e80228043 0x5b41e640c3800a)))) (q (q (q (w 0x4e409e80a681bb 0xb6425a4139800a 0x5a40818005052a 0x48a002c0c30272) (w 0x482061c10d058e 0x1041c34103858e 0x64410b819e8083 0x4e600a840a8243)) (q (w 0x4f6140827b081d 0x56a0b2c1f3031d 0x7cc11d415782ae 0x7d40b2415b83ea) (w 0x39400180ac82cb 0xe19a833d01c6 0x61a056c0ef06b9 0x98a072c1530646))) (q (q (w 0x6e414b41698676 0x63e11f8484830f 0x9420cfc1b50451 0x4bc07241f38326) (w 0x8ee016833083eb 0x121a105c20b08a5 0xcbc26242498652 0x956176814284a3)) (q (w 0x15a131c0f306b9 0xac11d40578326 0x8b4156829e8477 0xa5a051c3510146) (w 0x7bc152422d84ce 0xb9c024847905ce 0xa4615d841a84d3 0x113214ac01506c9))))))) (q (q (q (q (q (q (w 0xf2214fc2bf058a 0xb341a542a58692 0xa0413f840c855b 0xdcc1338370856b) (w 0xa0413a841085b3 0x8160f7820485bb 0xd7217cc2e70859 0xbcc18d836501c2)) (q (w 0x55e0ab815a81c3 0x104a0adc2f305f1 0xc8c07042f98576 0xc1619684ba81c3) (w 0xa4614f82910839 0xa7e1dc812f0829 0xe22198c47b083d 0x35c053433b80ea))) (q (q (w 0xb1c16183be81af 0xd2e17883fe867b 0x14222434f879a 0x110a1a8c4470886) (w 0xe4a1c4c3d9018e 0x10e220dc3cf002a 0x56c23b441d8586 0xe4c179839a82b7)) (q (w 0xbb4173844e883f 0xf7c17083da8887 0xd241ce44438886 0xbac17983da8693) (w 0xf44176842887b7 0xbcc1bd43db87b6 0xbbc0ef442986fe 0x25c080818c83bf)))) (q (q (q (w 0x124216409782ce 0xaf421e410187be 0xb0c22641678576 0x10520b3c167087e) (w 0xb0c21d42f985f2 0x103416184128877 0x57c04a818c8827 0x57e018837c812b)) (q (w 0xb5212bc2ef04ad 0x85c1cc42d5864e 0x28e15d80a28733 0x9a20efc20f03bd) (w 0x364053420f8642 0x1be037849c81b3 0x9a61c880430845 0xe4622382770881))) (q (q (w 0x10f6217827d0815 0x114e1eb827707a9 0x1032230c00d06e1 0x740d3440d84f2) (w 0xf6413883d4803b 0x10cc138842e88ef 0x10e02181de88f3 0x10fa23dc1f703c5)) (q (w 0xdea241c44904e2 0xf821bdc3cb0116 0xbcc1fc448582de 0xe5a245c3cd090f) (w 0xcec1ca449d82fa 0xe560fd81e28677 0xf961e582f307c9 0xcec04380810705))))) (q (q (q (q (w 0xfa4040839e8677 0x12f604083e4896b 0x39a262c26308a1 0x9dc1ff42318462) (w 0xec25c44c987fa 0x54c24a44b98756 0xeaa0f7c1ef0556 0x103421c44cb82f6)) (q (w 0x9dc13e840e881b 0xd3c25c440d881a 0x5ec10c803302ea 0x103c0ba8116881f) (w 0x12f420f440f82f6 0x21e043838a883f 0x45a0d2c1b70349 0x85c1fa44b982f6))) (q (q (w 0x8441fc4217872e 0x68410b4211872e 0x7440e1421782fa 0x1a410f81c2897b) (w 0x8440f18465042e 0xdc0e4421182fa 0x13360e88404842f 0x1a40e98211042d)) (q (w 0x79210bc4650386 0x89c10b81c900c6 0x125a031c31100d2 0xeda0aec15d0106) (w 0x5741c541e58422 0x1a40fc81f7080e 0xdf40988217096e 0xc4403484cd03a6)))) (q (q (q (w 0x18e0e1806303ca 0x84a098c00b08d1 0x6c0e4406380c6 0x684031401b842e) (w 0x57618a82b880c7 0x12241fb801b0621 0x70c10f81e28037 0x79600d806300d2)) (q (w 0x12da10fc4bd00d1 0x79410942b984c2 0xffc15c838a83cb 0x7dc0f58217080e) (w 0x7940d9840103f2 0x79603180690036 0x7960f281e30035 0x572108c2110225))) (q (q (w 0x101c201838b0556 0x7e40f58211080a 0x85c25b80690622 0x57410f821282bb) (w 0x5740f1831082bb 0x7920aec21702f2 0x1a40ae81b304da 0x74c132406380c6)) (q (w 0x18c23d801a82bb 0x18e19b801b80d2 0xada034c01b0635 0x4bc23841e58582) (w 0x10c404083ea8423 0x92422842138742 0xf8210bc35d0792 0x6c253421f80f2)))))) (q (q (q (q (q (w 0x2b6056829684cb 0xa5e1f1827907d5 0xade20481af084d 0xae621082950739) (w 0xeaa188c2cb0791 0x1cc1ce4315852a 0xc6e19d83e7071e 0xcde20582790861)) (q (w 0x115a02dc01b00b5 0xc9c202433b8036 0x1c41b343a187f6 0x94037837c80e3) (w 0xe2c0e181c903a6 0x6f422d83970402 0x12f40ff406f8036 0x7f401941ff83b2))) (q (q (w 0xa8403781ff055e 0x1162037c13f0226 0x2ac1b0413f8036 0x6c02e420186de) (w 0x86e00d821a80bb 0x2521b0c03d00b9 0x9c1cc40958276 0x10d404083a48733)) (q (w 0x115e12c83fe87d7 0xedc1f0832903ca 0xabc0b684050926 0xf340ff82a105fa) (w 0x1be03783f907ea 0x79616082c70899 0x7941e282bb078d 0x105413c844483cb)))) (q (q (q (w 0x105c13c844683ff 0x17e00d805e855f 0x18210ec01b0439 0x6c0f040618036) (w 0x66e00d819a83c3 0x8320cec01b0339 0x6c256420d8036 0x113600d846c878b)) (q (w 0xaa222cc01b0945 0x6c09542a98036 0xd3600d834c8257 0x103a070c01b01c1) (w 0xc8c1f0401b8036 0x5bc0894323880e 0xd1c191816d081f 0x1440f4445b8806))) (q (q (w 0x11960f181f900a3 0x10e2236c17302da 0x96221cc3d508d2 0x7c4154428f851e) (w 0xe0c1d383930376 0xdfa0f8c0050736 0x116c0f8838d0922 0x1b4049809b013e)) (q (w 0x12a402042a988da 0x116c23681f100b6 0x10603680930136 0xaa623682a907a1) (w 0xa41bc81dd0701 0x7c415481bb0082 0x116c04f809b0126 0xfda014c46d000a))))) (q (q (q (q (w 0x24e01480418386 0xa404981d107ed 0x6ec0c981da8053 0xa60b680288127) (w 0xeaa04dc17f0755 0x12ec26541db82ee 0x17e0e3805e83bb 0x38a0e3c0150995)) (q (w 0x72c02f40b98172 0xe05c800280bf 0x1a205cc1d50389 0xa0403441c584ea) (w 0xaa6139806883e3 0x8f2030c02f00c1 0x6a409540b18162 0xdfe0c981e086f3))) (q (q (w 0xcbe1f0832f07f5 0xe0e1f0832d0801 0x6841c181b3065d 0xce619c83b4871b) (w 0xf82156c10d0559 0xcba194c4050652 0xc2c0f9439388f6 0xfd20f9c22b061e)) (q (w 0x54405a438d871a 0xfe40df83fc82a3 0x72c1c683f70962 0xcbc19481d10806) (w 0x6fe197832308f6 0xa6c1cdc45b0651 0x8920dfc383037e 0x102047c1fd011e)))) (q (q (q (w 0x6ee1cd81bb037e 0xfe2032c1f700c9 0xcbc0dd832308f6 0x9a40bc83d48377) (w 0x7cc258808f03c2 0xcbc22d825f0326 0xc8c0df83830376 0x99c1ff83f90616)) (q (w 0xc8c23d83230706 0x66422b408f865e 0xff4020806507f2 0x19611182250352) (w 0xff41fc81990081 0xa4c23a81a907fe 0xcbc047806503ee 0x8dc19181bf0706))) (q (q (w 0x8cc115845680cb 0x8fc1fe80410322 0x116c0478065048a 0xca418781bf0706) (w 0x116c185809280cb 0x23e1fc81eb0652 0xdac0cc84b106dd 0x6a40dc8397001e)) (q (w 0x1940df808f0446 0x962047c3830652 0x3c049c37105b2 0xa1411181b9072e) (w 0x24e14280928333 0x24c07f822d07fd 0x88400a800f0756 0xc8c0478199072e)))))))) (q (q (q (q (q (q (q (w 0x23e1c18065037e 0x6e41cb800f06cd 0xe0c0df808f0452 0x6fc020832f00ca) (w 0xcba007c3230726 0x23e0f1832303ee 0x24e22b826707fd 0x12c4020812107f9)) (q (w 0xc3c1cb80930326 0x3c03281bf0646 0x23c1fc83830652 0x196034800f871a) (w 0x1a2047c36103d1 0xa7c1f140ff85da 0x66618f84168243 0x9bc171831f00d1))) (q (q (w 0x6fe09784968377 0x117a0f0c16d001d 0xfbc1d241f384fe 0x1960c180648443) (w 0xf2a111c173001d 0x9aa119c3dd025e 0x1a206dc0db0602 0xc7c09f4245858e)) (q (w 0x9a61618402827f 0x12fa135c1b50345 0xe541ed4293836e 0xb6617583f8853f) (w 0x100a180c04f0806 0x1a2191c069058a 0xbcc21043298576 0xcbe0da83f485e7)))) (q (q (q (w 0xb7a1b0c1a107e9 0x100209bc13703ae 0xc9420242df8962 0x66420843258802) (w 0xdae18e84148333 0x100c174c2e907fd 0x39c079838886df 0xa9c1b740e781d2)) (q (w 0x41409d818c86e3 0xffc17783f88707 0xffc171840685df 0xa6014800e8713) (w 0xc6204ec09d0705 0xc9c00d431983fa 0xe0e13f83328037 0x127a0eec32d03b9))) (q (q (w 0x3c0c4432d836a 0xb3c00d41838306 0x626089836e8037 0xdd61bb831d06e9) (w 0xe361ee831d07bd 0x1440f4805503c5 0xdee1bd83d280ab 0xf621bfc04906fd)) (q (w 0x11021c9c427052a 0xfac1f843118622 0x8ce11983b28737 0xf0c1f6812f0891) (w 0x10841b283d2874b 0x4e609c839c8797 0xe7620a827d087d 0x36612c80d904b9))))) (q (q (q (q (w 0x51c0a9810d089d 0xa7c2214145828a 0xf341768402828f 0xf321edc347053f) (w 0xf6c1f5c40705ce 0xfb60d783d887b7 0x36606c82b10541 0x10a404582f306f5)) (q (w 0x34406442b187ca 0x1e0a18141000e 0x67a064c36f0651 0x1c41c540d183ae) (w 0xf6c0344071872e 0x2c0d380108283 0x50e0bb848e8023 0xef20cfc083071d))) (q (q (w 0x3141c143298692 0x5060ba81408693 0xdbe1f0807d06cd 0x108a1bcc1cd06f1) (w 0x5021c7c39f01c2 0x5060b7800f04d2 0xf4a134c0f30985 0x5d414f42f385e6)) (q (w 0xbc417e845687cb 0xf340ec82a103c6 0x5d41ed83e50916 0xc9c19083508543) (w 0x1b411442f1801e 0x1ce039838a85fb 0x12c4193c2c10809 0xff21a8c2cb07fa)))) (q (q (q (w 0x98c1f043e58596 0x892131c4070802 0xc7416841f983f2 0x32420142d18556) (w 0xf40a983b08193 0xfbe0fe82248763 0x100a0eec15303b9 0x83c20142a7854e)) (q (w 0xbc619582f0841f 0x31c06ec0dd001d 0xc74202432b87fe 0xdac20b4429880e) (w 0xddc18f837286d7 0x101c18f840086e7 0xe9c18f83a2889f 0x10bc1908440863f))) (q (q (w 0xbc617884308747 0x5bc1de83210791 0x141d04321801e 0x5b408981148743) (w 0x3a08ac00f02de 0xc3c07443a7881e 0x63416d8228881f 0xdaa014c00f0052)) (q (w 0xa411080150346 0xa600584c10532 0x340cc826b06e5 0xa4005831f002a) (w 0x81c0c782528053 0xc3418584030456 0x2ac178832b061e 0x3c0b683a70642)))))) (q (q (q (q (q (w 0x63c07781f2831f 0x12c41d183210656 0xc3c199418f8902 0x5cc1db80110656) (w 0xefa008c00f02de 0x116c25883d505f6 0xcac007816f0616 0x10a400881e10296)) (q (w 0x89c06d81868023 0x440dc800f0142 0xcac2074011831e 0x36e263800e8143) (w 0x28406d80ab07f9 0x5cc01484290962 0x460c7800f0022 0x5cc1cf800d0871))) (q (q (w 0x3c258801101de 0x5bc258820102da 0x3600780110212 0x3c00680ab098d) (w 0x44077830f01c6 0xc74222400d8656 0xc3c2374029888e 0x4241ba832b01de)) (q (w 0x286006800f0022 0xdac0d981310345 0xa40f0838d0142 0x63c00880ef001a) (w 0x4624683f4801b 0x32014c1b70341 0x44050c00f0742 0xc3c186820681c7)))) (q (q (q (w 0x63e0b983968263 0xe5a011c0230019 0x78c1e683f9052a 0x5b40c6817300da) (w 0x38c00783070232 0x10c1e64119801a 0xffc1fc838b02da 0x7f4021c0e3001e)) (q (w 0x3408c81eb03ee 0x1262011c0230142 0x38c0cb832b061e 0x8c08480ef02e6) (w 0x4240c34023801e 0x1c414a40ef801e 0x7dc0fe839707f2 0x3400781730612))) (q (q (w 0x28401180ef01c6 0x11540c7402381ba 0xe2c1e6800f0616 0x8c0a5816102d6) (w 0x8e007800d0656 0x2840f581f70085 0x10e007800d02d6 0xffc1fc80570799)) (q (w 0x584071830304be 0x15e021800f001a 0x140b781130235 0x58402b82ff001e) (w 0x78c021800f001a 0xe641be40058086 0xdf403b8398801b 0x30414c81b906ce))))) (q (q (q (q (w 0x3c083818d0276 0x27c036800c8087 0x8c0028043001e 0xe5c06d80e30142) (w 0xa1c09840058446 0xffc1fe80ab03e6 0x36c002832b0802 0x37c007816f091e)) (q (w 0x342398402801b 0x113c0028325022a 0x5b408b4005800a 0x1600280df001e) (w 0x22006c0df0039 0x1a4002c00f000a 0x3e002834c8013 0x102011c073072d))) (q (q (w 0xf82021c1bd03a6 0x6f402040238046 0x1a6002826480af 0xf3a038c00503e1) (w 0x1c420b840901c2 0x141e2407382b6 0x27e0a980b480ef 0x1a050c0050551)) (q (w 0x1e05d810d025a 0x912060c2810995 0x1407f40db800a 0xe5c00a83f481bb) (w 0x18e002806281c7 0x62a077c10f0805 0x1410e40ff800a 0x43e00282d6820f)))) (q (q (q (w 0xbda08ac00505a5 0x1410d4119800a 0x44608884028237 0xd02096c00508fd) (w 0x124c20141318536 0x56e0ec84028277 0x11620b0c0050899 0x44c201416b800a)) (q (w 0x61e002833a8227 0x100a0c5c0050519 0xa8c201419988d6 0x786159840283b3) (w 0xa420f8c3470805 0xa6c0b341f38536 0x7de14d841282cf 0x110a0fec29b05f1))) (q (q (w 0xa6c0f242018536 0x1be037840283cb 0x86e14d80050645 0x51210ec29b0601) (w 0xa6c0a341458536 0x88614d829e828f 0x81206cc0d90805 0x140e24205800a)) (q (w 0x50614d8140838b 0x1614d80050191 0x22064c2c30011 0xcf4004422385d2) (w 0xf3c13c83d68457 0x94e0f28008848b 0x22132c27b0755 0x22c1be426b86a2))))))) (q (q (q (q (q (q (w 0xa1e161818684f7 0xe12146c25f0231 0x9f4004425184a2 0xa660a181128523) (w 0x2214dc3db0011 0x9941ff429f8076 0xf8404083fa8547 0x22159c3970553)) (q (w 0xc40e442d38916 0xb6e13f800885af 0xf841c5808306f9 0xbde177800885e3) (w 0x22087c23f021d 0x4bc08a42f988a6 0xbee08e8112822b 0x1d61fd80750715))) (q (q (w 0x1fc1b342ff872e 0x22c0cf407f87f6 0x67c04283e6833f 0x21c1f0408586fa) (w 0x67e1718008810f 0x7e2171c27301b9 0xb0c0e240998132 0xeaa0fcc3d907aa)) (q (w 0x118214fc17b053e 0xff2180c3ab04ca 0x51c00442db85b6 0xc1e17480c88607) (w 0x8b20cfc277033d 0x2bc0f0825b01ae 0x3bc0cc80cc815f 0x4ec24740a5814a)))) (q (q (q (w 0x362066c2ef0196 0x2940ec40bd817a 0xa3c0948127015e 0x8dc11e80bd08ba) (w 0xdf2052c25d0532 0x702057c397043e 0xa5c00440bd805e 0x3660e5810e81af)) (q (w 0x5e048801700d5 0x95a035c0e10995 0x81a048c19301a6 0x9cc0ce40d38586) (w 0x3be15f800881c3 0x22087c21b07ed 0xcf4089412782ce 0x66616c80c88253))) (q (q (w 0x62a0cec17b0621 0x1064004418b8462 0x7660bd83ac8383 0x100203dc07b031d) (w 0x26a0c7c3f504e6 0x8f20f0c3f50502 0x45c06740eb81d6 0x49609281c8819f)) (q (w 0x1002075c0eb019d 0x38c07442078022 0x87e03883f481d3 0x3aa116c17501d5) (w 0x81a075c22d0286 0xda0a1c26f04f2 0x8b60e481c303a6 0x9fc071821d0011))))) (q (q (q (q (w 0xeac1c182c30756 0x95e24d83828463 0xff406283b70462 0x5d406783ab01d6) (w 0xd241db4231819e 0xff411880cf0276 0xbda12dc3ab01d6 0x9fc12d80e3009e)) (q (w 0x4ec1db82cb0756 0x3ac1fe8231019e 0x9fc074425b832e 0x65c1d583b70156) (w 0x10041ab84b681d3 0x1a4203428188ea 0x3a402783f90502 0xb2c13f80c504b6))) (q (q (w 0x33c09d83b70156 0xeac07583fd0462 0xedc062825681d3 0xff411880cf0276) (w 0x3a41fa83ab01d6 0x3a61f58008819f 0x33c1fa80ed034d 0x3ac1fe829101db)) (q (w 0x95e25e84048463 0xff416482bd07ee 0x122c06582ee84b7 0xedc06d81128503) (w 0x33c140817b02ee 0x3ac1fe80ed04fa 0xa460bb80ce851f 0x8c414bc17b0251)))) (q (q (q (w 0x3ac06782910463 0x97c25284008533 0x96423a840507f6 0xd3c1f583db08ca) (w 0xff407682910532 0x1002148c28f01d6 0x11d4202825f0942 0x9f41a783db04b2)) (q (w 0x78c02582030012 0x3b413e820383d2 0xa44027829707fa 0x86407580cf051e) (w 0x3a623d80e88433 0x13c14b821907f6 0x9f4067828f0522 0x86607583fd01da))) (q (q (w 0xff4076827d01d1 0x3ac067804f052e 0xa3c10183fa851f 0x9f4067804f052e) (w 0x80e07583fd01da 0x1460f181fb00a1 0x8c406742038406 0x80c1f540eb81d6)) (q (w 0x33e067817701d6 0xdf2075c2b90755 0xc9c004407b80f6 0x8b403d83fa82ef) (w 0x10c03dc17302de 0x45c06983fe8407 0x2ac0b7816d0226 0x9d411c83fd0482)))))) (q (q (q (q (q (w 0x2fc20083ab0166 0x58c0c6810901fa 0x754202816f014e 0x6f40208039012e) (w 0x12412a40398392 0x154089810d07f2 0x27404a814b079a 0x5bc1cb8039020a)) (q (w 0x1b40b783b700f6 0x10613a80dc8073 0xe6101803905fd 0xeda02ac07f072d) (w 0xe402a406380c6 0x10ba01cc1730406 0x107c179407b896a 0x25601c82b280ff))) (q (q (w 0xd9c1be81d30131 0xf841cb807d00f2 0xe401180950072 0xc403382f080f3) (w 0x44a04ac0390392 0xf341c583b702a2 0xf4025817d07c2 0xeaa04ac039012a)) (q (w 0xb1c0bf8017043e 0xedc1b3837d02be 0x5f4046808b0226 0x25401c83fb07c2) (w 0x21c1fd401780f2 0x1e404a80170096 0x9ec1f040178072 0xfec0e480390062)))) (q (q (q (w 0x574044837c8063 0xc401c83e106ce 0x1b4037822680f3 0xe2c18c840680df) (w 0x10140f08083041a 0xbf40e8806f07c2 0xcb40ae837d0072 0x9cc0be806280df)) (q (w 0x70c266832f0802 0xc400b806f0372 0x10c057401780f2 0xe5a018c0170072) (w 0xc4159406386de 0xeaa00bc039002e 0xa4c1d540198032 0x1be0e982b28063))) (q (q (w 0x15a03cc039015d 0x44a02bc03900de 0x25416c81c9006a 0x101a01ac079002e) (w 0x12c17381e703f6 0xd4158808506f6 0x5e00b803900f2 0x10c00b403585ae)) (q (w 0x5e01c80350566 0x5e401c8057015d 0xf9416d4017802e 0xe60a38112806b) (w 0xedc01c848f0069 0x5fc1d5817902fa 0x5bc0b8848e806b 0x10e0f980088073))))) (q (q (q (q (w 0xc5c1d580730751 0x15e0ee84328097 0x1a037c23f04d1 0x86412e4007830a) (w 0x1e623b800880e7 0x20e21f82770889 0xeda042c2770781 0xefa043c153016a)) (q (w 0x6ea044c3c304e2 0x9f41df408b859a 0x25603b83f6811b 0xeda04bc2950995) (w 0xf3204ec35102f6 0xeac00a805d0092 0x5841ee409d813a 0xc540bd81e4814f))) (q (q (w 0x29e05380dd014e 0xfc41e3809f08a1 0x29c00b80428167 0x274004404385b2) (w 0x27602180a5048e 0x5c1fb80ef0809 0x10c0528247013a 0x9e4049404387f2)) (q (w 0x30402140938086 0x29e02480b2813b 0x2d4059c153080d 0x24c1f08049076e) (w 0xfda049c09d079a 0xbe012802f0392 0xffa02dc04900b6 0x24c0218279014a)))) (q (q (q (w 0x54c0df83ba8087 0x10e02183f88127 0x105a04ec1610809 0xf3c20a83b903ea) (w 0x4f426540a587c6 0x2fe02183f4816b 0x3061eb80b104c9 0xd9400581a50601)) (q (w 0x27423a80c10162 0x12cc1fd40c1817e 0x34e0d081b30392 0x10d41f88463078d) (w 0x3be0e6832881bb 0xd9400583790345 0x16407780bd077a 0xfdc24680dd0092))) (q (q (w 0x2fc1e6804901a6 0x1ac20340bd8182 0x2f41e683e1062e 0x21c152406b813a) (w 0x21e1fb83390092 0x8fc1a182d107e5 0x43411e82370152 0x21c0e181cb076e)) (q (w 0x2f403583cd014e 0x72035c09d062e 0x5ec00ec1a1036e 0x1ac08980bf00b2) (w 0x21e058801c80d7 0x2b2035c06b07f1 0x2761558153051a 0x29e0e180d9046d))))))))) (q (q (q (q (q (q (q (w 0x10c1fa802906dd 0xaec050402980d6 0x1ae05084488087 0x1172032c27300c9) (w 0x25c1ec40298052 0x2b616083b68143 0x105a05ec26f07fd 0x55c08d40bf81e2)) (q (w 0xd4a060c2d5039e 0x45424a824302ca 0x73c07f80f70182 0x8041ef82ab05aa) (w 0xecc1ee81e5045e 0xf4c1e781b10466 0x12e4142836308ea 0x11401680008183))) (q (q (w 0x11c41768006808b 0xd62069c3c708a2 0xb40518001008e 0x3d407b81230056) (w 0xf241bb810d025e 0xeda000c2ed045e 0x79400082110972 0x30423a821701a6)) (q (w 0x112000c24f0972 0x27c0618283008e 0xee409084170012 0xa14127822f0002) (w 0x30417684b903ca 0x7d41de400188ea 0x1c2015c435086e 0x2fc1b4402d85da)))) (q (q (q (w 0x11d40158001005a 0x625c81e50182 0x1a022c05900a1 0xd7423882ed049e) (w 0x105403883c708a2 0x462023c2ed03ca 0x39405d80fb01aa 0x54c155846706ba)) (q (w 0x40a04fc2ed0792 0x53c0a680fb016e 0x6fc097801f050a 0x794016809f0492) (w 0x7c1e68045008e 0xa414284b90002 0xa425c8045014a 0x12e41e680450056))) (q (q (w 0x10c1ee40018052 0xae1ec83cf003f 0xaa021c0530411 0x4c02e402b8542) (w 0xcd402184ab0476 0x3fc0ac815501f2 0x7c0a38387037e 0xf7401583b30466)) (q (w 0x41ec83cf07a6 0x7e02280288027 0xb2015c4c50891 0x5ec1d5802b0576) (w 0x794176806a8057 0xe94257844a805b 0xac0f282e3005a 0xae00f80130002))))) (q (q (q (q (w 0x1041d5817b0149 0x7c015841103fa 0x56a000c0130002 0xae02c801380a2) (w 0x6000802d8052 0xf62020c059010d 0x3b412e4043838a 0x11941f08001032e)) (q (w 0x1194154802900b2 0xeaa000c02900b2 0x1420240478162 0x11c415740538002) (w 0x2d4126812f00a2 0x14c0ff8337048a 0x176000802900b2 0x7cc02c83030635))) (q (q (w 0x4c406b406b802e 0x17600082e900ba 0xaec1db812f014d 0x1040bd83ae810f) (w 0xba41bc809c813f 0xfdc23e812f0792 0x14c04f83cd010e 0x7c000805d080a)) (q (w 0x12bc15683c88147 0x21c1fb801f0146 0x14c04f8405079a 0x7e22e800100ba) (w 0x174035829304c9 0x402c821306be 0x9bc002405d803e 0x84c040805d0866)))) (q (q (q (w 0x402c801f0736 0x14a00fc02d07c2 0xa40098001016a 0xb622e804100b2) (w 0xfd41ff827904a5 0x4c00082e9005a 0x7a000c0590052 0x117400081970022)) (q (w 0xf7422980048003 0x59c26482228027 0x49a00fc4750002 0x2141df40298002) (w 0x1060b38078805b 0x421282d90051 0xa200fc045003e 0x132a022c01f0402))) (q (q (w 0x1c1e34053856a 0xeac072835d02f6 0x10fc1ee845104fe 0x1e12782010002) (w 0xf2412e80c50289 0x40413f83ab02f6 0x11410080010882 0x24a02ec3cd003e)) (q (w 0x402e801b03de 0x7c02280070402 0x33c12e4007879a 0x5ec23e4007800e) (w 0x10dc13f83ab01ca 0x11400383d3085e 0x12003c01f0002 0x7c00384510722)))))) (q (q (q (q (q (w 0x20c18340058002 0x1160008007087e 0xa7c00481f50059 0x8040b38005008a) (w 0x400f80070026 0x1e23a8406800b 0x4014848d0819 0x222003c007000a)) (q (w 0x1094014401382f6 0x1e1108001000e 0x7e00382e10051 0x5a2014c2e10139) (w 0x464096819501aa 0x93c14282e106ba 0x1c1e681530556 0x12bc20281350266))) (q (q (w 0xb60038405079a 0x59c21f819f0889 0x11601680070002 0x176170816705f1) (w 0x7c20681b30051 0x4016804500ba 0x1122002c007000a 0xb840b3843f027e)) (q (w 0xb617080408053 0xeb4014812f0025 0xa4016801f095e 0xf840008007000a) (w 0x2415e83fc800b 0x121c003c4050002 0x140154013879a 0x6c21740138026)))) (q (q (q (w 0x6e0bd83ab04fe 0x6cc01d82670495 0x6c0bd81d90756 0x234090401b80a6) (w 0x6c089401f825e 0x101400080050026 0x54c107401b880e 0x5ec00f80e48053)) (q (w 0x4c000839d0096 0x7e1e6801b05ea 0x1421a80290855 0xe3a016c3cd0036) (w 0xeea01dc31704fe 0x3940a9812f041e 0x10423e80e48083 0xec1d5802d02f6))) (q (q (w 0x400983cd0036 0x7c246800500b2 0x5ec0fa8088803f 0xec1d5801f0906) (w 0xf34009800100b2 0xf84002802b0036 0x11e4018843c800b 0x5c0e0401384fe)) (q (w 0x9f41fe401b8002 0x9c4103401f87ea 0x7e00f819707fa 0x1402c807f0035) (w 0x16403d835f0026 0x4e00280810002 0x4c245801f000d 0xaa400240018002))))) (q (q (q (q (w 0xf84000805908ca 0xeda002c4b10003 0x5ec075400781b6 0x4e20583d300b2) (w 0xeac1fa81af0725 0x4e41e5401b82f6 0x1640bd83ab0036 0x41ed8007000a)) (q (w 0x70c1a283fa800f 0x400383db021e 0x6e0d780a0800f 0x10441e781dd082d) (w 0x6e15b801b003f 0xae1e98057086d 0xf44016c20507bd 0xee04b84268063))) (q (q (w 0xec04b81dd0859 0xac00d801f0062 0x7e1f683ce8037 0x1400381f10035) (w 0x16c00f401b8002 0x82a015c36d056e 0xc603480e5023e 0x9401380b90701)) (q (w 0x192012c0310952 0xc41ed80250662 0xedc018844b082e 0xfe40f8802b005a) (w 0x6c0008005000e 0x108402d83bc800b 0x1600d800507a6 0x242003c19907a9)))) (q (q (q (w 0xcfc1aa837f053a 0xf6c20e802103da 0x6ac0d68009050a 0x7dc004401b87b6) (w 0x66a010c00107b6 0x61c20e8193038e 0x11d400380210036 0xf52003c00105ea)) (q (w 0x110200dc3db0192 0x7da010c01b050e 0x841b2800f038e 0x1e00080070036) (w 0x7c420b819d0629 0x1c1e68029030e 0x1e1fc8001000a 0x106c079818b0085))) (q (q (w 0x7c26583d900b2 0x3e00083db07aa 0x5ec1d5829507e9 0x3e0038005001e) (w 0x540e280f30315 0xadc20484270996 0x3c00083db0846 0x1e0098005000e)) (q (w 0x1400083db0455 0x160038113000e 0x45c1ff83b1080d 0xeac1e681e900a2) (w 0x41ed805902f6 0x75401b4005800a 0x22003c1c90386 0x88406d400f8252))))))) (q (q (q (q (q (q (w 0x560b881168027 0x3a00dc27500ed 0x5bc1ff817104ca 0xd2a007c0150072) (w 0x3e1e6800f002a 0xfc1fc80670715 0x60200ac03d0092 0x37c1d6401f81be)) (q (w 0x9606f83ae8043 0xeaa013c0df091d 0xa041d540298196 0xb606f82a28057) (w 0xfda00ec0df0039 0x41cb4017802e 0xde04d8031801e 0x8a01cc00f07c1))) (q (q (w 0x2ba01dc06d07de 0x100201dc03b03ae 0x4e0398013017a 0xbea00fc00f003d) (w 0x50c1ff40138026 0x4740398188807f 0xdc039802d02ee 0xf6c1358012805b)) (q (w 0x1cc2644037805a 0x4c14282df006e 0xb61db8013805a 0x5f401640378996) (w 0xda018c0310083 0xf6c0fc401f803e 0xf52021c0370062 0x84018801f0282)))) (q (q (q (w 0x5ac1f4401f806e 0x7c01b8021001e 0x340da8360803f 0xdc012829a801b) (w 0xd6a010c03100e6 0x60c0a6814f0006 0x107416180f3018e 0x9400980210876)) (q (w 0x7c021803700e6 0xc0f880308007 0xdc00782628007 0x39a001c3cd0006) (w 0x8f40d380a90016 0xc01c8037004a 0x65c006401f80e6 0x3c159801e801b))) (q (q (w 0x2bc06883668043 0x3c010803900fa 0xe5c00f806d0062 0x7e0208037003a) (w 0xe4002c005072d 0x3c01b82dd005a 0x9604d8021803e 0x841d9803504a1)) (q (w 0x3c1da802501e6 0x840be80130786 0x840098234804b 0x5f40014021804a) (w 0x9622e8003805a 0xb1418281f10165 0xf6c12b83f70012 0x11c0c78025059e))))) (q (q (q (q (w 0xedc1f083cd0802 0x4c00780210006 0x97c12c4003803e 0x7ac0ef828907fe) (w 0x8fc20383f90352 0xec04c8229044a 0x400a81d7026e 0xe5c01180af00c6)) (q (w 0xedc036800f0566 0x10041e680130006 0x5f400f818f07ea 0x12001c013076e) (w 0x4c1db801f0566 0xff2002c00f07c2 0x14000827d0962 0xfd4001800f072e))) (q (q (w 0x4c1db817d003e 0x1412d80e8800b 0x7c1fa83fd04fa 0x9f4002825b05a6) (w 0x161fe801f07ea 0x1425880010939 0x3c0098003076e 0x2001c16d0003)) (q (w 0x5d40004005809a 0x4e0ed8000801f 0x200ac1790001 0x444000401f8292) (w 0x8e09d80008043 0x2012c04f0001 0xa4000402d843a 0x606680008053)))) (q (q (q (w 0x86174802106e1 0x23a018c1cb0255 0xd60f4800500ea 0xfdc03880ad04ad) (w 0xf41cb811d00c2 0x9841f0403783d2 0xe2401b83b702de 0x11ec203826d07fe)) (q (w 0x10041fa80e3006a 0xe2c0f181eb072e 0x82201bc1e9000a 0x78c0f583fb00ea) (w 0x1172002c1e9000a 0xfda01cc047000e 0x11ec20380390116 0x11c1ff83b7000a))) (q (q (w 0x10041fa80370052 0xbac0004005872e 0xc4202400187f2 0x5c1fb80070386) (w 0x1e0d7811d0036 0xfec003800f076d 0x14000840107ea 0x4741168094800f)) (q (w 0xaec12b400f8002 0x8c10d83f7038a 0x1004003800f076e 0x1e0028001031e) (w 0x11c01c8095076d 0x63c0028001000e 0x4941fb4001802a 0x2ac08580e10322)))))) (q (q (q (q (q (w 0xbac01183b7054e 0xff420083f50626 0xeda002c3f90002 0xb0c16580078046) (w 0x6bc0028008801f 0x10041fa83fb006a 0x41fe800f031e 0x5e03982ee800b)) (q (w 0x5c23d826d0711 0x241cb80e3000a 0x41fe800f031e 0x1d401784aa800b) (w 0x7a41ca83b7007a 0xa401583890042 0x3c0c7800907f6 0x141cb800107fa))) (q (q (w 0xac23d83888037 0x1400d80090052 0x41fe800f031e 0xa2c00183e0800b) (w 0x101c12f81f1080a 0xb417782e504b2 0xfe400083fd0802 0x63c0048005004a)) (q (w 0xe00083fd001e 0x94001802b0011 0x41fe800f000a 0xcc0134001831e) (w 0x7c1b840038962 0x1603982ef03d2 0xc1fe800f00e1 0x1400083f507ee)))) (q (q (q (w 0xb3416280068003 0xc002821e8007 0xc00440018002 0x6e0028008800f) (w 0xfd403983ff04f2 0x60008012803f 0x96c15d8023004d 0x41fb8257003e)) (q (w 0xffc13c8005000e 0x8b2009c3f500e6 0xfdc00f825b008e 0x1400380130002) (w 0xfd403983ff04f2 0x1e00383f68003 0x600080130135 0xd400b4013832e))) (q (q (w 0x7600e8000803f 0x8dc0d4806f0909 0x3c1fe81a1004e 0xe5c1fd801f038a) (w 0x34000801d0802 0x36000849b0002 0x3c01280170011 0x5f401383fd04fe)) (q (w 0x69c000400d801a 0x760d08000802f 0x5a00fc015072d 0x3400c400b8016) (w 0x72000c0170002 0x17c08340178352 0x2c00f805507f6 0x5e0008015002e))))) (q (q (w 0xeda003c005000e 0x1c2648047042a 0x7c02a801707ee 0x4039800d0016) (w 0x4c0084001802a 0x1cc01f40078002 0x3c00440018002 0x541fb803907fa)) (w 0x1c0068001000a 0x400d40038006 0x6 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2577932 : (runProg 5 (evenMask 217) (s2577932,get4 s2577932 0) p2577932).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h95 h97 h136
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2577932 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z2377 u102 102) u106 106),(R u97 Z4096 97),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z787,(R u63 Z2826 63),Z787,Z787⟩,⟨Z1222,Z3223,Z1222,Z1222⟩,⟨(R u95 Z1600 95),Z3939,(R u95 Z1600 95),(R u95 Z1600 95)⟩⟩,⟨⟨Z394,Z2476,Z4124,Z394⟩,⟨Z823,(R (R (R (R Z2959 u105 105) u113 113) u123 123) u125 125),Z823,Z823⟩,⟨(R (R Z1363 u31 31) u155 155),(R u63 Z3267 63),(R (R Z1363 u31 31) u155 155),(R (R Z1363 u31 31) u155 155)⟩,⟨(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119),Z3976,(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119),(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119)⟩⟩,⟨⟨Z622,Z2652,Z4157,Z622⟩,⟨(R u82 Z1011 82),(R u63 Z3025 63),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R Z1469 u31 31) u157 157),Z3496,(R (R Z1469 u31 31) u157 157),(R (R Z1469 u31 31) u157 157)⟩,⟨(R Z2193 u171 171),Z4045,(R Z2193 u171 171),(R Z2193 u171 171)⟩⟩,⟨⟨(R (R Z750 u31 31) u143 143),Z2755,(R (R Z750 u31 31) u143 143),(R (R Z750 u31 31) u143 143)⟩,⟨Z1139,(R u63 Z3125 63),Z1139,Z1139⟩,⟨Z1530,Z3901,Z1530,Z1530⟩,⟨(R Z2302 u173 173),(R u97 Z4066 97),(R Z2302 u173 173),(R Z2302 u173 173)⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u102 102),(R u63 Z2390 63),Z4104,(R (R (R Z295 u66 66) u69 69) u102 102)⟩,⟨Z794,(R Z2880 u184 184),Z794,Z794⟩,⟨Z1228,(R (R Z3227 u125 125) u128 128),Z1228,Z1228⟩,⟨(R (R Z1630 u31 31) u160 160),Z3946,(R (R Z1630 u31 31) u160 160),(R (R Z1630 u31 31) u160 160)⟩⟩,⟨⟨Z519,(R (R Z2486 u111 111) u128 128),Z4130,Z519⟩,⟨Z917,Z2965,Z917,Z917⟩,⟨(R u95 Z1384 95),(R u63 Z3271 63),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2011,Z4019,Z2011,Z2011⟩⟩,⟨⟨Z634,Z2691,Z4163,Z634⟩,⟨(R Z1046 u17 17),(R u63 Z3035 63),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u95 Z1485 95),Z3635,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R (R (R (R Z2222 u99 99) u105 105) u111 111) u123 123),Z4049,(R (R (R (R Z2222 u99 99) u105 105) u111 111) u123 123),(R (R (R (R Z2222 u99 99) u105 105) u111 111) u123 123)⟩⟩,⟨⟨(R u95 Z767 95),Z2794,(R u95 Z767 95),(R u95 Z767 95)⟩,⟨(R (R Z1155 u31 31) u151 151),(R u63 Z3135 63),(R (R Z1155 u31 31) u151 151),(R (R Z1155 u31 31) u151 151)⟩,⟨Z1541,Z3906,Z1541,Z1541⟩,⟨(R (R (R (R Z2328 u101 101) u105 105) u111 111) u125 125),Z4073,(R (R (R (R Z2328 u101 101) u105 105) u111 111) u125 125),(R (R (R (R Z2328 u101 101) u105 105) u111 111) u125 125)⟩⟩⟩,⟨⟨⟨Z310,(R u63 Z2398 63),Z4110,Z310⟩,⟨Z808,Z2898,Z808,Z808⟩,⟨Z1274,(R u63 Z3235 63),Z1274,Z1274⟩,⟨Z1763,Z3955,Z1763,Z1763⟩⟩,⟨⟨Z545,Z2603,Z4136,Z545⟩,⟨Z961,Z2995,Z961,Z961⟩,⟨Z1404,Z3317,Z1404,Z1404⟩,⟨Z2020,Z4030,Z2020,Z2020⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z2721 u181 181),Z4167,(R (R Z665 u69 69) u73 73)⟩,⟨(R u18 Z1077 18),(R Z3092 u188 188),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z1503,Z3773,Z1503,Z1503⟩,⟨Z2255,Z4055,Z2255,Z2255⟩⟩,⟨⟨Z779,(R u63 Z2811 63),Z779,Z779⟩,⟨Z1190,(R u63 Z3139 63),Z1190,Z1190⟩,⟨(R u127 (R u95 Z1588 95) 127),Z3913,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨Z2339,Z4077,Z2339,Z2339⟩⟩⟩,⟨⟨⟨Z336,Z2435,Z4118,Z336⟩,⟨Z818,(R (R Z2910 u119 119) u128 128),Z818,Z818⟩,⟨(R u82 Z1329 82),(R u63 Z3242 63),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R Z1979 u167 167),Z3969,(R Z1979 u167 167),(R Z1979 u167 167)⟩⟩,⟨⟨Z601,(R (R (R Z2644 u99 99) u113 113) u123 123),Z4153,Z601⟩,⟨(R u18 Z972 18),(R (R Z3017 u106 106) u114 114),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1433,Z3488,Z1433,Z1433⟩,⟨Z2057,Z4038,Z2057,Z2057⟩⟩,⟨⟨Z724,(R (R (R (R Z2747 u101 101) u113 113) u119 119) u125 125),Z724,Z724⟩,⟨(R u82 Z1109 82),Z3112,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1514,Z3854,Z1514,Z1514⟩,⟨(R (R Z2275 u100 100) u106 106),Z4061,(R (R Z2275 u100 100) u106 106),(R (R Z2275 u100 100) u106 106)⟩⟩,⟨⟨Z783,(R u63 Z2820 63),Z783,Z783⟩,⟨Z1200,(R Z3200 u190 190),Z1200,Z1200⟩,⟨(R u127 (R u95 Z1595 95) 127),Z3918,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨Z2359,(R u97 Z4084 97),Z2359,Z2359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z2381 u102 102) u106 106),(R u97 Z4098 97),(R u1 Z100 1)⟩,⟨Z789,Z2829,Z789,Z789⟩,⟨Z1223,(R (R Z3224 u125 125) u128 128),Z1223,Z1223⟩,⟨Z1606,Z3940,Z1606,Z1606⟩⟩,⟨⟨Z397,(R (R Z2482 u111 111) u128 128),Z4127,Z397⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R (R Z2960 u113 113) u123 123) u125 125),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1364 u31 31) u155 155),(R u63 Z3268 63),(R (R Z1364 u31 31) u155 155),(R (R Z1364 u31 31) u155 155)⟩,⟨(R (R (R Z2008 u101 101) u111 111) u119 119),Z3977,(R (R (R Z2008 u101 101) u111 111) u119 119),(R (R (R Z2008 u101 101) u111 111) u119 119)⟩⟩,⟨⟨Z628,(R Z2670 u50 50),Z4158,Z628⟩,⟨Z1021,(R u63 Z3029 63),Z1021,Z1021⟩,⟨(R (R Z1470 u31 31) u157 157),Z3498,(R (R Z1470 u31 31) u157 157),(R (R Z1470 u31 31) u157 157)⟩,⟨(R (R (R (R Z2217 u99 99) u105 105) u111 111) u123 123),Z4046,(R (R (R (R Z2217 u99 99) u105 105) u111 111) u123 123),(R (R (R (R Z2217 u99 99) u105 105) u111 111) u123 123)⟩⟩,⟨⟨Z751,(R Z2776 u50 50),Z751,Z751⟩,⟨(R (R Z1151 u31 31) u151 151),(R u63 Z3126 63),(R (R Z1151 u31 31) u151 151),(R (R Z1151 u31 31) u151 151)⟩,⟨Z1538,Z3902,Z1538,Z1538⟩,⟨(R (R (R (R Z2323 u101 101) u105 105) u111 111) u125 125),Z4067,(R (R (R (R Z2323 u101 101) u105 105) u111 111) u125 125),(R (R (R (R Z2323 u101 101) u105 105) u111 111) u125 125)⟩⟩⟩,⟨⟨⟨Z300,(R u63 Z2392 63),Z4105,Z300⟩,⟨Z796,(R Z2881 u184 184),Z796,Z796⟩,⟨Z1235,(R u63 Z3232 63),Z1235,Z1235⟩,⟨(R (R Z1631 u31 31) u160 160),(R u97 Z3948 97),(R (R Z1631 u31 31) u160 160),(R (R Z1631 u31 31) u160 160)⟩⟩,⟨⟨Z524,Z2499,Z4131,Z524⟩,⟨Z935,Z2966,Z935,Z935⟩,⟨(R Z1391 u123 123),(R u63 Z3272 63),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2013,(R u97 Z4021 97),Z2013,Z2013⟩⟩,⟨⟨Z648,(R (R Z2697 u100 100) u114 114),Z4164,Z648⟩,⟨Z1064,(R u63 Z3036 63),Z1064,Z1064⟩,⟨Z1500,Z3639,Z1500,Z1500⟩,⟨Z2223,Z4050,Z2223,Z2223⟩⟩,⟨⟨(R Z772 u111 111),(R (R Z2804 u102 102) u114 114),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u95 Z1166 95),(R u63 Z3136 63),(R u95 Z1166 95),(R u95 Z1166 95)⟩,⟨Z1542,Z3908,Z1542,Z1542⟩,⟨Z2329,Z4074,Z2329,Z2329⟩⟩⟩,⟨⟨⟨Z315,(R u63 Z2399 63),Z4111,Z315⟩,⟨Z813,(R (R Z2906 u119 119) u128 128),Z813,Z813⟩,⟨(R (R Z1282 u73 73) u81 81),(R u63 Z3237 63),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨Z1866,Z3965,Z1866,Z1866⟩⟩,⟨⟨Z548,(R Z2615 u179 179),Z4137,Z548⟩,⟨(R (R Z964 u67 67) u81 81),Z2998,(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨Z1407,Z3318,Z1407,Z1407⟩,⟨Z2045,Z4034,Z2045,Z2045⟩⟩,⟨⟨Z681,(R Z2722 u181 181),Z681,Z681⟩,⟨(R u18 Z1083 18),(R Z3093 u188 188),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z1504,Z3799,Z1504,Z1504⟩,⟨Z2256,Z4056,Z2256,Z2256⟩⟩,⟨⟨Z780,(R u63 Z2814 63),Z780,Z780⟩,⟨Z1191,(R u63 Z3140 63),Z1191,Z1191⟩,⟨(R u127 (R u95 Z1589 95) 127),Z3914,(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨Z2341,Z4078,Z2341,Z2341⟩⟩⟩,⟨⟨⟨Z346,(R Z2459 u176 176),Z4121,Z346⟩,⟨Z819,Z2912,Z819,Z819⟩,⟨(R u82 Z1332 82),(R (R u63 (R Z3247 u31 31) 63) u191 191),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R Z1982 u167 167),Z3971,(R Z1982 u167 167),(R Z1982 u167 167)⟩⟩,⟨⟨Z609,(R (R (R Z2645 u99 99) u119 119) u123 123),Z4154,Z609⟩,⟨(R u18 Z981 18),(R u63 Z3019 63),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1437,Z3489,Z1437,Z1437⟩,⟨Z2076,Z4040,Z2076,Z2076⟩⟩,⟨⟨(R (R Z747 u31 31) u143 143),(R (R (R Z2748 u113 113) u119 119) u125 125),(R (R Z747 u31 31) u143 143),(R (R Z747 u31 31) u143 143)⟩,⟨(R u82 Z1120 82),Z3117,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1515,Z3866,Z1515,Z1515⟩,⟨(R Z2297 u173 173),Z4062,(R Z2297 u173 173),(R Z2297 u173 173)⟩⟩,⟨⟨Z784,(R u63 Z2821 63),Z784,Z784⟩,⟨Z1205,(R Z3201 u190 190),Z1205,Z1205⟩,⟨(R u127 (R u95 Z1597 95) 127),Z3924,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨Z2365,(R u97 Z4086 97),Z2365,Z2365⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),(R u63 Z2385 63),(R u97 Z4100 97),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨Z790,Z2859,Z790,Z790⟩,⟨Z1225,(R (R Z3225 u125 125) u128 128),Z1225,Z1225⟩,⟨Z1617,Z3944,Z1617,Z1617⟩⟩,⟨⟨Z512,(R (R Z2484 u111 111) u128 128),Z4128,Z512⟩,⟨(R u82 Z910 82),(R (R (R Z2961 u105 105) u123 123) u125 125),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R Z1367 u31 31) u155 155),(R u63 Z3269 63),(R (R Z1367 u31 31) u155 155),(R (R Z1367 u31 31) u155 155)⟩,⟨(R (R (R Z2009 u99 99) u111 111) u119 119),Z3979,(R (R (R Z2009 u99 99) u111 111) u119 119),(R (R (R Z2009 u99 99) u111 111) u119 119)⟩⟩,⟨⟨Z630,Z2678,Z4160,Z630⟩,⟨Z1023,(R u63 Z3030 63),Z1023,Z1023⟩,⟨(R (R Z1471 u31 31) u157 157),Z3521,(R (R Z1471 u31 31) u157 157),(R (R Z1471 u31 31) u157 157)⟩,⟨(R (R (R Z2219 u105 105) u111 111) u123 123),Z4047,(R (R (R Z2219 u105 105) u111 111) u123 123),(R (R (R Z2219 u105 105) u111 111) u123 123)⟩⟩,⟨⟨(R u95 Z753 95),(R Z2779 u50 50),(R u95 Z753 95),(R u95 Z753 95)⟩,⟨(R (R Z1153 u31 31) u151 151),(R u63 Z3127 63),(R (R Z1153 u31 31) u151 151),(R (R Z1153 u31 31) u151 151)⟩,⟨Z1539,Z3903,Z1539,Z1539⟩,⟨(R (R (R Z2324 u101 101) u105 105) u111 111),Z4069,(R (R (R Z2324 u101 101) u105 105) u111 111),(R (R (R Z2324 u101 101) u105 105) u111 111)⟩⟩⟩,⟨⟨⟨Z308,(R u63 Z2394 63),Z4108,Z308⟩,⟨Z797,(R Z2884 u184 184),Z797,Z797⟩,⟨Z1248,(R u63 Z3233 63),Z1248,Z1248⟩,⟨(R Z1658 u128 128),Z3951,(R Z1658 u128 128),(R Z1658 u128 128)⟩⟩,⟨⟨Z529,(R (R (R Z2511 u17 17) u33 33) u50 50),Z4132,Z529⟩,⟨(R Z941 u17 17),Z2969,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1395,(R u63 Z3273 63),Z1395,Z1395⟩,⟨Z2016,Z4028,Z2016,Z2016⟩⟩,⟨⟨Z654,(R (R Z2699 u100 100) u114 114),Z4165,Z654⟩,⟨(R (R Z1070 u69 69) u81 81),(R u63 Z3037 63),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨Z1501,Z3641,Z1501,Z1501⟩,⟨Z2229,(R u97 Z4052 97),Z2229,Z2229⟩⟩,⟨⟨Z777,(R (R Z2805 u102 102) u114 114),Z777,Z777⟩,⟨(R u95 Z1169 95),(R u63 Z3137 63),(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨(R u127 (R u95 Z1583 95) 127),Z3909,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨Z2330,Z4075,Z2330,Z2330⟩⟩⟩,⟨⟨⟨Z320,(R u63 Z2401 63),Z4112,Z320⟩,⟨Z815,(R (R Z2907 u119 119) u128 128),Z815,Z815⟩,⟨(R (R Z1287 u73 73) u81 81),(R u63 Z3239 63),(R (R Z1287 u73 73) u81 81),(R (R Z1287 u73 73) u81 81)⟩,⟨(R u34 Z1922 34),Z3966,(R u34 Z1922 34),(R u34 Z1922 34)⟩⟩,⟨⟨Z557,(R Z2616 u179 179),Z4139,Z557⟩,⟨(R (R Z969 u67 67) u81 81),Z3004,(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨Z1412,Z3325,Z1412,Z1412⟩,⟨Z2046,Z4035,Z2046,Z2046⟩⟩,⟨⟨Z707,(R Z2724 u181 181),Z707,Z707⟩,⟨(R u18 Z1089 18),(R Z3094 u188 188),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z1512,Z3813,Z1512,Z1512⟩,⟨Z2259,Z4059,Z2259,Z2259⟩⟩,⟨⟨Z781,(R u63 Z2815 63),Z781,Z781⟩,⟨Z1196,Z3177,Z1196,Z1196⟩,⟨(R u127 (R u95 Z1592 95) 127),Z3916,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨Z2343,(R u97 Z4080 97),Z2343,Z2343⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z2460 u176 176),Z4122,(R (R Z347 u67 67) u69 69)⟩,⟨Z820,Z2926,Z820,Z820⟩,⟨Z1341,(R u63 Z3265 63),Z1341,Z1341⟩,⟨(R Z1983 u167 167),Z3972,(R Z1983 u167 167),(R Z1983 u167 167)⟩⟩,⟨⟨Z618,(R (R (R (R Z2646 u99 99) u113 113) u119 119) u123 123),Z4155,Z618⟩,⟨(R u82 Z1000 82),(R u63 Z3023 63),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1438,Z3491,Z1438,Z1438⟩,⟨Z2170,Z4041,Z2170,Z2170⟩⟩,⟨⟨(R (R Z748 u31 31) u143 143),(R (R (R (R Z2752 u101 101) u113 113) u119 119) u125 125),(R (R Z748 u31 31) u143 143),(R (R Z748 u31 31) u143 143)⟩,⟨Z1126,(R (R Z3119 u123 123) u128 128),Z1126,Z1126⟩,⟨Z1516,Z3868,Z1516,Z1516⟩,⟨(R Z2299 u173 173),Z4063,(R Z2299 u173 173),(R Z2299 u173 173)⟩⟩,⟨⟨Z785,(R u63 Z2823 63),Z785,Z785⟩,⟨Z1216,Z3220,Z1216,Z1216⟩,⟨(R u127 (R u95 Z1598 95) 127),(R u97 Z3927 97),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨Z2371,(R u97 Z4092 97),Z2371,Z2371⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z211 1),(R u63 Z2388 63),(R u97 Z4102 97),(R u1 Z211 1)⟩,⟨Z793,Z2877,Z793,Z793⟩,⟨Z1226,(R (R Z3226 u125 125) u128 128),Z1226,Z1226⟩,⟨(R (R Z1629 u31 31) u160 160),Z3945,(R (R Z1629 u31 31) u160 160),(R (R Z1629 u31 31) u160 160)⟩⟩,⟨⟨Z518,(R (R Z2485 u111 111) u128 128),Z4129,Z518⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R (R (R Z2964 u105 105) u113 113) u123 123) u125 125),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u95 Z1378 95),(R u63 Z3270 63),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119),Z3980,(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119),(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119)⟩⟩,⟨⟨Z632,Z2680,Z4161,Z632⟩,⟨Z1038,(R u63 Z3031 63),Z1038,Z1038⟩,⟨(R (R Z1473 u31 31) u157 157),Z3546,(R (R Z1473 u31 31) u157 157),(R (R Z1473 u31 31) u157 157)⟩,⟨(R (R (R Z2221 u99 99) u111 111) u123 123),Z4048,(R (R (R Z2221 u99 99) u111 111) u123 123),(R (R (R Z2221 u99 99) u111 111) u123 123)⟩⟩,⟨⟨Z761,Z2781,Z761,Z761⟩,⟨(R (R Z1154 u31 31) u151 151),(R u63 Z3128 63),(R (R Z1154 u31 31) u151 151),(R (R Z1154 u31 31) u151 151)⟩,⟨Z1540,(R u97 Z3905 97),Z1540,Z1540⟩,⟨(R (R (R Z2325 u105 105) u111 111) u125 125),Z4070,(R (R (R Z2325 u105 105) u111 111) u125 125),(R (R (R Z2325 u105 105) u111 111) u125 125)⟩⟩⟩,⟨⟨⟨Z309,(R u63 Z2396 63),Z4109,Z309⟩,⟨Z807,Z2897,Z807,Z807⟩,⟨Z1265,(R u63 Z3234 63),Z1265,Z1265⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3952,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨Z531,Z2594,Z4135,Z531⟩,⟨Z952,Z2992,Z952,Z952⟩,⟨Z1401,(R u63 Z3274 63),Z1401,Z1401⟩,⟨Z2019,Z4029,Z2019,Z2019⟩⟩,⟨⟨Z660,Z2700,Z4166,Z660⟩,⟨(R (R Z1075 u69 69) u81 81),Z3071,(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨Z1502,Z3756,Z1502,Z1502⟩,⟨Z2240,Z4053,Z2240,Z2240⟩⟩,⟨⟨Z778,(R u63 Z2808 63),Z778,Z778⟩,⟨Z1182,(R u63 Z3138 63),Z1182,Z1182⟩,⟨(R u127 (R u95 Z1586 95) 127),Z3912,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨Z2332,Z4076,Z2332,Z2332⟩⟩⟩,⟨⟨⟨Z335,(R u63 Z2402 63),Z4113,Z335⟩,⟨Z817,(R (R Z2909 u119 119) u128 128),Z817,Z817⟩,⟨(R u82 Z1323 82),(R u63 Z3241 63),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z1958,(R u97 Z3968 97),Z1958,Z1958⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R (R (R (R Z2641 u99 99) u113 113) u119 119) u123 123),Z4140,(R (R Z559 u67 67) u73 73)⟩,⟨(R u18 Z971 18),(R (R Z3015 u106 106) u114 114),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨Z1430,Z3328,Z1430,Z1430⟩,⟨Z2047,(R u97 Z4037 97),Z2047,Z2047⟩⟩,⟨⟨Z712,(R Z2726 u181 181),Z712,Z712⟩,⟨(R u82 Z1103 82),(R Z3096 u188 188),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1513,Z3824,Z1513,Z1513⟩,⟨Z2268,Z4060,Z2268,Z2268⟩⟩,⟨⟨Z782,(R u63 Z2817 63),Z782,Z782⟩,⟨Z1199,(R Z3199 u190 190),Z1199,Z1199⟩,⟨(R u127 (R u95 Z1594 95) 127),Z3917,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨Z2358,(R u97 Z4082 97),Z2358,Z2358⟩⟩⟩,⟨⟨⟨Z353,Z2472,Z4123,Z353⟩,⟨Z822,(R Z2934 u185 185),Z822,Z822⟩,⟨Z1351,(R u63 Z3266 63),Z1351,Z1351⟩,⟨(R Z1984 u167 167),Z3975,(R Z1984 u167 167),(R Z1984 u167 167)⟩⟩,⟨⟨Z621,Z2647,Z4156,Z621⟩,⟨(R u82 Z1009 82),(R u63 Z3024 63),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1447,Z3495,Z1447,Z1447⟩,⟨(R Z2191 u171 171),Z4044,(R Z2191 u171 171),(R Z2191 u171 171)⟩⟩,⟨⟨(R (R Z749 u31 31) u143 143),Z2753,(R (R Z749 u31 31) u143 143),(R (R Z749 u31 31) u143 143)⟩,⟨Z1129,(R (R Z3122 u123 123) u128 128),Z1129,Z1129⟩,⟨Z1529,Z3897,Z1529,Z1529⟩,⟨(R Z2300 u173 173),Z4064,(R Z2300 u173 173),(R Z2300 u173 173)⟩⟩,⟨⟨Z786,(R u63 Z2824 63),Z786,Z786⟩,⟨Z1218,Z3221,Z1218,Z1218⟩,⟨(R u127 (R u95 Z1599 95) 127),Z3930,(R u127 (R u95 Z1599 95) 127),(R u127 (R u95 Z1599 95) 127)⟩,⟨(R (R Z2376 u102 102) u106 106),(R u97 Z4094 97),(R (R Z2376 u102 102) u106 106),(R (R Z2376 u102 102) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2577932 ok2577932)
