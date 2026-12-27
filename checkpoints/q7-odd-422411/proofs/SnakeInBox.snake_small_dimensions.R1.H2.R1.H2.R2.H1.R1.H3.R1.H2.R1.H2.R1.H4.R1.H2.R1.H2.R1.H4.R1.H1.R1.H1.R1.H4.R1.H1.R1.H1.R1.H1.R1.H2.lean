import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s2577287 : Store4 := (node (node (node (node (node (lf 155655) (lf 50033618214931) (lf 3539313) (lf 155655)) (node (lf 6509830173) (lf 123709622460577) (lf 126456320278586) (lf 6509830173)) (node (lf 7583834161) (lf 139104933028021) (lf 7583834161) (lf 7583834161)) (node (lf 1126003273486450842) (lf 3359007) (lf 1126003273486450842) (lf 1126003273486450842))) (node (node (lf 1187857) (lf 53332287348809) (lf 1179664) (lf 1187857)) (node (lf 123708011454609) (lf 136355080093864) (lf 1966192) (lf 123708011454609)) (node (lf 3825639475) (lf 136905574121688) (lf 3825639475) (lf 3825639475)) (node (lf 106115557138589) (lf 3162419) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 14362542231) (lf 1558295504352788506) (lf 123155503644696) (lf 14362542231)) (node (lf 11879653543) (lf 1974511) (lf 133055537627226) (lf 11879653543)) (node (lf 101167352135846) (lf 1711436585663037500) (lf 101167352135846) (lf 101167352135846)) (node (lf 106115221553312) (lf 3547567) (lf 106115221553312) (lf 106115221553312))) (node (node (lf 6107389979) (lf 123709890977949) (lf 133051376877596) (lf 6107389979)) (node (lf 7315234859) (lf 1085498367650955440) (lf 136355146301546) (lf 7315234859)) (node (lf 136901614297257) (lf 3187075) (lf 136901614297257) (lf 136901614297257)) (node (lf 14899871886) (lf 3490139) (lf 14899871886) (lf 14899871886)))) (node (node (node (lf 2617368583) (lf 1761367) (lf 3449251) (lf 2617368583)) (node (lf 4362346513) (lf 194621209362531) (lf 136351925076026) (lf 4362346513)) (node (lf 106114751766673) (lf 991347) (lf 106114751766673) (lf 106114751766673)) (node (lf 35738222026805) (lf 3490079) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 3422724115) (lf 53332287332377) (lf 126453501706256) (lf 3422724115)) (node (lf 1482921) (lf 1630362445917274154) (lf 119861129461846) (lf 1482921)) (node (lf 7852204085) (lf 16980599027) (lf 7852204085) (lf 7852204085)) (node (lf 139101174472861) (lf 3309881) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 88520954929289) (lf 1810525) (lf 133051108442136) (lf 88520954929289)) (node (lf 15637815465) (lf 1974385) (lf 128657893703776) (lf 15637815465)) (node (lf 100617260679318) (lf 139104664527037) (lf 100617260679318) (lf 100617260679318)) (node (lf 1468229558448218118) (lf 3293509) (lf 1468229558448218118) (lf 1468229558448218118))) (node (node (lf 85837127663781805736280084) (lf 15101321435) (lf 1490998) (lf 85837127663781805736280084)) (node (lf 11879686315) (lf 64329148424243) (lf 138554572243056) (lf 11879686315)) (node (lf 106115288604825) (lf 3326211) (lf 106115288604825) (lf 106115288604825)) (node (lf 1712209) (lf 3473761) (lf 1712209) (lf 1712209)))) (node (node (node (lf 1812062219) (lf 5839052823) (lf 3391869) (lf 1812062219)) (node (lf 53328528744465) (lf 130857454854310) (lf 123158187999296) (lf 53328528744465)) (node (lf 132504104607889) (lf 942183) (lf 132504104607889) (lf 132504104607889)) (node (lf 68723839311925) (lf 3326245) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 1677910035) (lf 123709622509721) (lf 136349106503696) (lf 1677910035)) (node (lf 10847144912192706764806) (lf 139104396091627) (lf 131955757547606) (lf 10847144912192706764806)) (node (lf 12685090997) (lf 16846315755) (lf 12685090997) (lf 12685090997)) (node (lf 1581121) (lf 3506491) (lf 1581121) (lf 1581121))) (node (node (lf 3959660571) (lf 53332555816989) (lf 102265050841116) (lf 3959660571)) (node (lf 7181131819) (lf 1657386792259289136) (lf 138553498501216) (lf 7181131819)) (node (lf 94300641405253634983526424) (lf 1139548161054572732) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 99135754527527676485877768) (lf 3162443) (lf 99135754527527676485877768) (lf 99135754527527676485877768))) (node (node (lf 121506840682637) (lf 1827031) (lf 131953610063926) (lf 121506840682637)) (node (lf 15906349229) (lf 137455330025650) (lf 15906349229) (lf 15906349229)) (node (lf 1531963) (lf 3514795) (lf 1531963) (lf 1531963)) (node (lf 12396716465226405969936) (lf 3342691) (lf 12396716465226405969936) (lf 12396716465226405969936)))) (node (node (node (lf 139279) (lf 122060287959190) (lf 83572547584016) (lf 139279)) (node (lf 106113677893777) (lf 132506789404841) (lf 1785946) (lf 106113677893777)) (node (lf 102816619602099) (lf 712759) (lf 102816619602099) (lf 102816619602099)) (node (lf 106115557187741) (lf 3408175) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 5838659591) (lf 1794139) (lf 105563317338136) (lf 5838659591)) (node (lf 3288670247) (lf 138554371817644) (lf 123159932829786) (lf 3288670247)) (node (lf 3825655847) (lf 16846250171) (lf 3825655847) (lf 3825655847)) (node (lf 1441187618644951072) (lf 3408193) (lf 1441187618644951072) (lf 1441187618644951072))) (node (node (lf 3959644179) (lf 68725987057749) (lf 123155772080156) (lf 3959644179)) (node (lf 15704998059) (lf 132506789224625) (lf 136354877866086) (lf 15704998059)) (node (lf 106115288719529) (lf 2056415) (lf 106115288719529) (lf 106115288719529)) (node (lf 6241787981) (lf 3277139) (lf 6241787981) (lf 6241787981))) (node (node (lf 157232310435854) (lf 1585320401323032608) (lf 1523770) (lf 157232310435854)) (node (lf 166029477330958) (lf 13724918087124272185396) (lf 166029477330958) (lf 166029477330958)) (node (lf 1414163272302936090) (lf 3375389) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 132506252353681) (lf 3408241) (lf 132506252353681) (lf 132506252353681))))) (node (node (node (node (lf 155659) (lf 12470512451469814947858) (lf 3342709) (lf 155659)) (node (lf 2214797329) (lf 1013431976714698912) (lf 128655343566906) (lf 2214797329)) (node (lf 7583703057) (lf 136355885498548) (lf 7583703057) (lf 7583703057)) (node (lf 1126003273486385306) (lf 3408159) (lf 1126003273486385306) (lf 1126003273486385306))) (node (node (lf 97317584773263) (lf 66526963769431) (lf 117657408552976) (lf 97317584773263)) (node (lf 1008894837687255184) (lf 136355549880488) (lf 1982578) (lf 1008894837687255184)) (node (lf 4094074931) (lf 136905574121656) (lf 4094074931) (lf 4094074931)) (node (lf 139101174472885) (lf 3195187) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 1253401) (lf 137453853442267) (lf 126454038577176) (lf 1253401)) (node (lf 12416524455) (lf 16040943847) (lf 136354072559706) (lf 12416524455)) (node (lf 101167352135830) (lf 1711436585662906428) (lf 101167352135830) (lf 101167352135830)) (node (lf 869298094524989600) (lf 3178821) (lf 869298094524989600) (lf 869298094524989600))) (node (node (lf 12483526811) (lf 139103053766813) (lf 136349911810076) (lf 12483526811)) (node (lf 4094042157) (lf 1085497268139327664) (lf 138554169589866) (lf 4094042157)) (node (lf 136901614297241) (lf 3227907) (lf 136901614297241) (lf 136901614297241)) (node (lf 15973613710) (lf 3318163) (lf 15973613710) (lf 15973613710)))) (node (node (node (lf 1122313) (lf 5973401683) (lf 3187075) (lf 1122313)) (node (lf 6509830161) (lf 1892455) (lf 138550948364346) (lf 6509830161)) (node (lf 132504104607917) (lf 991335) (lf 132504104607917) (lf 132504104607917)) (node (lf 35738222026797) (lf 3522847) (lf 35738222026797) (lf 35738222026797))) (node (node (lf 5570453523) (lf 53332287234073) (lf 128652524994576) (lf 5570453523)) (node (lf 1482925) (lf 137454927315179) (lf 123159664394326) (lf 1482925)) (node (lf 12416622771) (lf 16980599019) (lf 12416622771) (lf 12416622771)) (node (lf 139100905971869) (lf 3359035) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 119307817394327) (lf 53332555817045) (lf 136349643374616) (lf 119307817394327)) (node (lf 15637881001) (lf 1657386792527921232) (lf 131956428636256) (lf 15637881001)) (node (lf 1515577) (lf 139104664395965) (lf 1515577) (lf 1515577)) (node (lf 5973352521) (lf 3342661) (lf 5973352521) (lf 5973352521))) (node (node (lf 85837127663781805736280076) (lf 1843423) (lf 117659958689846) (lf 85837127663781805736280076)) (node (lf 15906218155) (lf 7718199347) (lf 136355683172466) (lf 15906218155)) (node (lf 136902151184553) (lf 3350935) (lf 136902151184553) (lf 136902151184553)) (node (lf 62128917192781) (lf 3490145) (lf 62128917192781) (lf 62128917192781)))) (node (node (node (lf 5033287691) (lf 12617969311018801217558) (lf 3416479) (lf 5033287691)) (node (lf 53330676293657) (lf 15973802150) (lf 126456722931776) (lf 53330676293657)) (node (lf 1080961228892078224) (lf 942167) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 68723839311901) (lf 3162407) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 1677910023) (lf 136903762043033) (lf 138548129792016) (lf 1677910023)) (node (lf 127005875314855) (lf 139104127639725) (lf 133055269191766) (lf 127005875314855)) (node (lf 16443187381) (lf 16846315739) (lf 16443187381) (lf 16443187381)) (node (lf 35738222010417) (lf 3522875) (lf 35738222010417) (lf 35738222010417))) (node (node (lf 6107144219) (lf 68725718605909) (lf 1277980) (lf 6107144219)) (node (lf 129205167038635) (lf 132507192074417) (lf 128658296356966) (lf 129205167038635)) (node (lf 106115288719541) (lf 1139548160517701820) (lf 106115288719541) (lf 106115288719541)) (node (lf 1486237360156401674) (lf 3342667) (lf 1486237360156401674) (lf 1486237360156401674))) (node (node (lf 1812127759) (lf 1843297) (lf 133053121708086) (lf 1812127759)) (node (lf 8707709976289488486540) (lf 16376553650) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 11584825526706189451290) (lf 3547567) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 16175079633) (lf 3359083) (lf 16175079633) (lf 16175079633)))) (node (node (node (lf 122891) (lf 14899929238) (lf 85771570872336) (lf 122891)) (node (lf 123708011454621) (lf 136904835915945) (lf 1835104) (lf 123708011454621)) (node (lf 133602945179827) (lf 13798705061769037660214) (lf 133602945179827) (lf 133602945179827)) (node (lf 139101174472891) (lf 3457327) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 5838921751) (lf 1558296054712647754) (lf 1245208) (lf 5838921751)) (node (lf 3825541159) (lf 138554573168812) (lf 126458467762266) (lf 3825541159)) (node (lf 101717107957911) (lf 16846119099) (lf 101717107957911) (lf 101717107957911)) (node (lf 106115490054320) (lf 3473729) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 6107127827) (lf 68725987057741) (lf 126454307012636) (lf 6107127827)) (node (lf 1417261) (lf 1085498367919587536) (lf 138553901154406) (lf 1417261)) (node (lf 106115288719513) (lf 1958111) (lf 106115288719513) (lf 106115288719513)) (node (lf 5436448781) (lf 3359063) (lf 5436448781) (lf 5436448781))) (node (node (lf 1318945) (lf 1585320401054597152) (lf 117660227125306) (lf 1318945)) (node (lf 166029074677774) (lf 139104933028083) (lf 166029074677774) (lf 166029074677774)) (node (lf 1414162721943142426) (lf 3391773) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 131956429430928) (lf 3457393) (lf 131956429430928) (lf 131956429430928))))) (node (node (node (node (lf 141838208024582) (lf 5704933397) (lf 3252619) (lf 141838208024582)) (node (lf 4362346521) (lf 1013431976446263456) (lf 131953878499386) (lf 4362346521)) (node (lf 62126769446957) (lf 138554908754100) (lf 62126769446957) (lf 62126769446957)) (node (lf 1126002723126591642) (lf 3440927) (lf 1126002723126591642) (lf 1126002723126591642))) (node (node (lf 114910844690577) (lf 53332287348761) (lf 119856431841296) (lf 114910844690577)) (node (lf 160532187676712) (lf 59930564976683) (lf 2031736) (lf 160532187676712)) (node (lf 7852171315) (lf 136905573990584) (lf 7852171315) (lf 7852171315)) (node (lf 106115557073053) (lf 3326259) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 48929945346069) (lf 137453719216282) (lf 128653061865496) (lf 48929945346069)) (node (lf 11342766217) (lf 1958123) (lf 138553095848026) (lf 11342766217)) (node (lf 828762948696850582) (lf 1711436585126035516) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 696397) (lf 3195205) (lf 696397) (lf 696397))) (node (node (lf 14631010459) (lf 123160135155868) (lf 138548935098396) (lf 14631010459)) (node (lf 7315365933) (lf 1990771) (lf 133057014022256) (lf 7315365933)) (node (lf 106115288703129) (lf 3260675) (lf 106115288703129) (lf 106115288703129)) (node (lf 130856783577230) (lf 3375457) (lf 130856783577230) (lf 130856783577230)))) (node (node (node (lf 1006739467) (lf 5973401623) (lf 3219847) (lf 1006739467)) (node (lf 6510092321) (lf 131407277777063) (lf 1572928) (lf 6510092321)) (node (lf 106114751733905) (lf 991319) (lf 106114751733905) (lf 106114751733905)) (node (lf 68723839311931) (lf 3178789) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 15944596496403) (lf 66526963769369) (lf 131951059927056) (lf 15944596496403)) (node (lf 12081004712) (lf 137454927306922) (lf 126458199326806) (lf 12081004712)) (node (lf 12685058227) (lf 16980599003) (lf 12685058227) (lf 12685058227)) (node (lf 139100905906333) (lf 3391803) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 7969822190145161576584) (lf 53332555817037) (lf 138548666662936) (lf 7969822190145161576584)) (node (lf 8560118009301034123400) (lf 1657386792527921200) (lf 133055940280416) (lf 8560118009301034123400)) (node (lf 35737953542169) (lf 1139548161054703836) (lf 35737953542169) (lf 35737953542169)) (node (lf 5436416009) (lf 3342663) (lf 5436416009) (lf 5436416009))) (node (node (lf 121506840682651) (lf 14967070935) (lf 126456051843126) (lf 121506840682651)) (node (lf 12685025453) (lf 138005152948403) (lf 138554706460786) (lf 12685025453)) (node (lf 136902151184537) (lf 3416479) (lf 136902151184537) (lf 136902151184537)) (node (lf 62128917192777) (lf 3514795) (lf 62128917192777) (lf 62128917192777)))) (node (node (node (lf 9887797121270329483274) (lf 14899937495) (lf 3539325) (lf 9887797121270329483274)) (node (lf 106113677893785) (lf 1908841) (lf 136352327729216) (lf 106113677893785)) (node (lf 1466419) (lf 843863) (lf 1466419) (lf 1466419)) (node (lf 106115557187765) (lf 3211559) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 5838675991) (lf 136904298930329) (lf 85772107743256) (lf 5838675991)) (node (lf 12215189671) (lf 139104396091565) (lf 136353804124246) (lf 12215189671)) (node (lf 16443220149) (lf 16846315707) (lf 16443220149) (lf 16443220149)) (node (lf 1441187618913452064) (lf 3350935) (lf 1441187618913452064) (lf 1441187618913452064))) (node (node (lf 50029725442067) (lf 68725718605901) (lf 117658213859356) (lf 50029725442067)) (node (lf 12483657899) (lf 132507057856721) (lf 131956831289446) (lf 12483657899)) (node (lf 101717107974297) (lf 1139544861982818492) (lf 101717107974297) (lf 101717107974297)) (node (lf 1486246156249423882) (lf 3211601) (lf 1486246156249423882) (lf 1486246156249423882))) (node (node (lf 157232310468630) (lf 53332555800657) (lf 136351656640566) (lf 157232310468630)) (node (lf 166029477363750) (lf 16779206834) (lf 166029477363750) (lf 166029477363750)) (node (lf 1414163272303001642) (lf 3244301) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 15101206673) (lf 3285391) (lf 15101206673) (lf 15101206673)))) (node (node (node (lf 122887) (lf 1777753) (lf 100065222246416) (lf 122887)) (node (lf 106113677861009) (lf 136905372803241) (lf 1884262) (lf 106113677861009)) (node (lf 133603213631667) (lf 2039929) (lf 133603213631667) (lf 133603213631667)) (node (lf 103916399599773) (lf 3506479) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 118209782161559) (lf 1558296054712647706) (lf 117657945423896) (lf 118209782161559)) (node (lf 3825606697) (lf 16175194347) (lf 128657491050586) (lf 3825606697)) (node (lf 101717107859607) (lf 2072701) (lf 101717107859607) (lf 101717107859607)) (node (lf 106115490054304) (lf 3506497) (lf 106115490054304) (lf 106115490054304))) (node (node (lf 3959644171) (lf 68725987057693) (lf 128653330300956) (lf 3959644171)) (node (lf 3288703019) (lf 1085498367919587504) (lf 131957099724906) (lf 3288703019)) (node (lf 136902151184567) (lf 16779165918) (lf 136902151184567) (lf 136902151184567)) (node (lf 7315496973) (lf 3359067) (lf 7315496973) (lf 7315496973))) (node (node (lf 2214830105) (lf 12986944727638820388896) (lf 119859250413626) (lf 2214830105)) (node (lf 1450033) (lf 136905641320629) (lf 1450033) (lf 1450033)) (node (lf 138001394393267) (lf 3490077) (lf 138001394393267) (lf 138001394393267)) (node (lf 50033618231379) (lf 3482023) (lf 50033618231379) (lf 50033618231379))))) (node (node (node (node (lf 1543626759) (lf 7852433429) (lf 3277175) (lf 1543626759)) (node (lf 6509830169) (lf 1013430876934635680) (lf 133053390143546) (lf 6509830169)) (node (lf 62126769446953) (lf 138555110105268) (lf 62126769446953) (lf 62126769446953)) (node (lf 1548349) (lf 3473695) (lf 1548349) (lf 1548349))) (node (node (lf 1543675923) (lf 66526426882073) (lf 123154966773776) (lf 1543675923)) (node (lf 1417385) (lf 1630362445917470762) (lf 2064508) (lf 1417385)) (node (lf 4094107701) (lf 136904768684216) (lf 4094107701) (lf 4094107701)) (node (lf 139101174472877) (lf 3211577) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 84628054252200188107210760) (lf 137453853434010) (lf 131951596797976) (lf 84628054252200188107210760)) (node (lf 15637749927) (lf 1958119) (lf 126458870415456) (lf 15637749927)) (node (lf 101167352037526) (lf 139105067245757) (lf 101167352037526) (lf 101167352037526)) (node (lf 178126521466952) (lf 3260741) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 85837127537679366701088780) (lf 138553499295900) (lf 105565330604086) (lf 85837127537679366701088780)) (node (lf 7315234829) (lf 7852679251) (lf 136355548954736) (lf 7315234829)) (node (lf 136902151184565) (lf 3293443) (lf 136902151184565) (lf 136902151184565)) (node (lf 15973728398) (lf 3408225) (lf 15973728398) (lf 15973728398)))) (node (node (node (lf 2885787659) (lf 5839151127) (lf 3375485) (lf 2885787659)) (node (lf 53328528777233) (lf 15973810407) (lf 117660629778496) (lf 53328528777233)) (node (lf 132504104607913) (lf 991287) (lf 132504104607913) (lf 132504104607913)) (node (lf 68723570860061) (lf 3195173) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 1237015) (lf 136904298930391) (lf 133050571571216) (lf 1237015)) (node (lf 1368103) (lf 68727060930667) (lf 128657222615126) (lf 1368103)) (node (lf 16443154611) (lf 16980598971) (lf 16443154611) (lf 16443154611)) (node (lf 9298010295745849426076) (lf 3473723) (lf 9298010295745849426076) (lf 9298010295745849426076))) (node (node (lf 1269787) (lf 68725987057755) (lf 100066027552796) (lf 1269787)) (node (lf 1400875) (lf 1657386792527724592) (lf 136354475212896) (lf 1400875)) (node (lf 35737953443865) (lf 1139548161054703804) (lf 35737953443865) (lf 35737953443865)) (node (lf 7047159881) (lf 3408201) (lf 7047159881) (lf 7047159881))) (node (node (lf 121508719730843) (lf 1827035) (lf 128655075131446) (lf 121508719730843)) (node (lf 15906250925) (lf 16779215091) (lf 138555109113976) (lf 15906250925)) (node (lf 136901614182553) (lf 3482023) (lf 136901614182553) (lf 136901614182553)) (node (lf 62128917192721) (lf 3539297) (lf 62128917192721) (lf 62128917192721)))) (node (node (node (lf 1171471) (lf 122060287959190) (lf 3383707) (lf 1171471)) (node (lf 123705863938201) (lf 136905372803303) (lf 1753174) (lf 123705863938201)) (node (lf 11289920813158069854226) (lf 843831) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 106115557187757) (lf 3359023) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 5838659603) (lf 123159866687640) (lf 102264782405656) (lf 5838659603)) (node (lf 15436415143) (lf 131957302050988) (lf 138552827412566) (lf 15436415143)) (node (lf 1499191) (lf 16846250203) (lf 1499191) (lf 1499191)) (node (lf 1441187618913386528) (lf 3375425) (lf 1441187618913386528) (lf 1441187618913386528))) (node (node (lf 50031738724379) (lf 68725718605853) (lf 119857237147676) (lf 50031738724379)) (node (lf 15704883371) (lf 132507057856689) (lf 133056342933606) (lf 15704883371)) (node (lf 136901614297269) (lf 2056431) (lf 136901614297269) (lf 136901614297269)) (node (lf 5436448843) (lf 3162451) (lf 5436448843) (lf 5436448843))) (node (node (lf 157232310468622) (lf 1585320401323098144) (lf 138550679928886) (lf 157232310468622)) (node (lf 166029477363726) (lf 2007157) (lf 166029477363726) (lf 166029477363726)) (node (lf 1414163272303001626) (lf 3424537) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 16174948497) (lf 3375473) (lf 16174948497) (lf 16174948497)))) (node (node (node (lf 1179791) (lf 53332287348821) (lf 102264245534736) (lf 1179791)) (node (lf 123708011454617) (lf 131957033582760) (lf 1917034) (lf 123708011454617)) (node (lf 133053390684339) (lf 136905641238713) (lf 133053390684339) (lf 133053390684339)) (node (lf 139100906021021) (lf 3522863) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 12215058583) (lf 1558296054712582170) (lf 119856968712216) (lf 12215058583)) (node (lf 3288670217) (lf 16175194343) (lf 131956025983066) (lf 3288670217)) (node (lf 100617327796375) (lf 1711436585663037532) (lf 100617327796375) (lf 100617327796375)) (node (lf 106115489988768) (lf 3522881) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 6107127819) (lf 139103322218715) (lf 131951865233436) (lf 6107127819)) (node (lf 4094009387) (lf 1085498367919390896) (lf 133056611369066) (lf 4094009387)) (node (lf 101717107875993) (lf 3162371) (lf 101717107875993) (lf 101717107875993)) (node (lf 15973728464) (lf 3391835) (lf 15973728464) (lf 15973728464))) (node (node (lf 2214830097) (lf 123710025179297) (lf 123157785346106) (lf 2214830097)) (node (lf 4362477585) (lf 139104664576181) (lf 4362477585) (lf 4362477585)) (node (lf 1126003273486450858) (lf 3522845) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 63228026216531) (lf 3506545) (lf 63228026216531) (lf 63228026216531))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe02278c103084d 0x13ce1db8381882e 0x111a27ac22d0885 0x13de27384cb045a) (w 0x23427cc06100e9 0xefa27dc4c30912 0x13d426343bf86e6 0x18423f44f589b2)) (q (w 0xe5e20b839689fb 0x1e427fc38107c9 0xeae20b83aa8a03 0x7bc214450387ca) (w 0x31c151450589aa 0xe2e1b9838a8a0f 0x6e21fbc39707ed 0xff41c345098202))) (q (q (w 0xbc0a143fd8736 0x7bc048827a8a17 0xc2c18684ac8123 0x136418a84b48a1b) (w 0x18403b450f8a1a 0xc3418c84748a23 0x12d4187846a88eb 0x34407b447588ea)) (q (w 0xe3420583a08a27 0xc1a1d0c0a5022e 0xff403b45158266 0x14661d583b68a2f) (w 0x1e228dc2b10555 0xfaa28ec1b709e6 0x43c0e0451f87da 0x148e27f82788a43)))) (q (q (q (w 0xf941eec41707b9 0x149e20983ac8a4b 0xdac1e545298706 0xe6a295c391038e) (w 0x4540bb439b86de 0xf6e20b83da8a5b 0x14be25b830d09dd 0x100616883730801)) (q (w 0x119e247831908cd 0x1042247c373073d 0xdc41c444118826 0xe2606380ac86e3) (w 0x2941d3840d071d 0x14ce1e181c68a63 0x14d623d830d0911 0xdae052836b0721))) (q (q (w 0x5fa1c8c2fb0649 0x14de0cb81bb01d2 0xc9419382fd0711 0x14e61cb83e48713) (w 0xcb41ae453b81f2 0x14fe20983de8a7b 0x150625882970959 0xc9c09a80c90159)) (q (w 0x6fa2a1c0ed064a 0x8d42a145458216 0x56c04f81bd0382 0x14c62988150813f) (w 0x150e07c83fd00f1 0x151e09782ed023d 0x152618a83110965 0x152e240805108b5))))) (q (q (q (q (w 0x15360ca811902fd 0x12e21b7c36f07f5 0xfee22c84d104ae 0x5e21f9c41707e5) (w 0x6e220bc18f01a2 0x35c0bf454f81fe 0xae615c82dc8aa3 0xd7a2a9c131035d)) (q (w 0xd7c00245558816 0x10441fc435f86c2 0xfe61cd80f486c3 0x155e1d684130731) (w 0x6ea28cc51902f1 0x3442444559835e 0xdce1b983b28ab7 0xd321d9c3ab081d))) (q (q (w 0x5640dd434d8562 0x61c1d681788abb 0xfdc07b436d86da 0xf0c20583d6875b) (w 0xf0c20583d087af 0xd120e9c1c703a6 0xccc12343d1855e 0x157e15782ce87ef)) (q (w 0x77a2b0c2c703cd 0x4cc1824563858e 0xc82099c321064e 0xa7a2b2c29505ee) (w 0x32e19083250196 0xb042b3c1f303bd 0x15ae19c82aa8ad3 0xf0a1cfc401073d)))) (q (q (q (w 0xf0e0e380050aaa 0xc1a200c12d0379 0x5022aac34b026a 0x65c0c1456d816e) (w 0x14ae29580a48adf 0x15c60e080ed0379 0xffa2b9c1ef04f5 0x13fc13b43ff87da)) (q (w 0x1d22bbc0750aeb 0x47417a4579806a 0xe0a2bec3350af7 0x14a40bc457f8826) (w 0x85e11782168b03 0x15a22c1c1930369 0xa5c170458584d6 0x162610682768b0f))) (q (q (w 0xf7a2c5c0950379 0x8fc27c83df8afe 0x7f41e1423f80c2 0x13fc13d457f8402) (w 0x163e02880748b1b 0x10d22c8c33506b9 0x86a2c9c41900fe 0x149413b459584e2)) (q (w 0xffc1f54525847a 0xffe2c6807487d7 0x162a2c6c0c1016d 0xf2c0e345978332) (w 0x16660d4858a8797 0x7022cdc4ff00e9 0x63c0bb459d813a 0x168627f80768b3f)))))) (q (q (q (q (q (w 0x168e0a080a9016d 0xa6c14880c3064d 0xa6c05982908b4b 0xbf408d82f08b4f) (w 0xb2c1b0833e8b53 0xa3c28382928b57 0xc8614b83208b5b 0xa7a2d7c06102f5)) (q (w 0xf240e345b1818e 0xbd409783068793 0xf5c0e345b385de 0xf861f683e087af) (w 0xc9216dc29705b5 0x9b41fb45b582ba 0x158e13885628b6f 0x122dcc26b03bd))) (q (q (w 0xda4002436786ce 0xd8e1b1800486d3 0x292002c3650009 0xe3c0524365871a) (w 0xe361e281c6814b 0x7420e3c3c7038d 0x101c18d41d1879e 0xdee209837a8637)) (q (w 0xdf21bbc40906ed 0xf041bf437d87da 0xe3e205839286ff 0x2921c9c40d0745) (w 0x10341c640a5881a 0xd8e2028362871b 0x71a002c3f50009 0xf8c1b341c787ea)))) (q (q (q (w 0xe8e1f183c886cf 0xda21d2c3b50749 0xa841704369876a 0xf0602b859e876b) (w 0x6f21e2c0650301 0xafc1ae43c7835e 0xf3e0d281be8793 0x15e21b0c3610681)) (q (w 0x66c1a943e380a6 0xfd6060814087db 0x8f21efc3df0479 0x10161a183c105d2) (w 0x7040de80ed0225 0x42c0cb81be880f 0x102e162835c8813 0xecc1a1440d84d6))) (q (q (w 0x95c17582e70782 0x95c02b840485cf 0x14c12b823c85d7 0x104e09a8352880b) (w 0x80a2cfc15b0b15 0x4440df43d787ae 0x16f6161828e8b77 0x8622dfc2c30555)) (q (w 0xbfc17845c1807a 0x171605981468b87 0x60a2e3c2f705e1 0x148c03a45c98336) (w 0x15ac06982ba8b97 0xf7c03a40d3855a 0xf7e1b584028577 0x6ea2e6c1110381))))) (q (q (q (q (w 0x4ac08f45cf82ba 0xc92095c149028e 0xb0c1ae4149843a 0x174e15e835c8ba3) (w 0xc9a2eac16d0381 0x6340da45d782da 0x176e0c681b68bb3 0xdbc19f85650595)) (q (w 0xcfe1f3841107d2 0xc120abc1570649 0x6b41a943e9826a 0xc9a0d6c32b0566) (w 0xc12159c29b02c2 0xd722b2c29f0152 0xbf40ab45dd8672 0x177e15a834e82af))) (q (q (w 0x15b22f0c1970375 0x63c17545e3823a 0x1796163828e85d7 0x2da2f3c0eb01a9) (w 0x79a2f4c29d052e 0xfac16745eb802e 0x414083836a859f 0x41e04c81bc820b)) (q (w 0xbe22f6c15d0379 0xcc42e843df87be 0x17c614b828e8bdf 0xfac13d45f386b6) (w 0x17de14b85e48beb 0x7bc2b983eb05a1 0x17ee01a80788bf3 0xd3a2fec16b064d)))) (q (q (q (w 0xc1419145ff81de 0xb14198835c8c03 0x7bc16785728c07 0x11dc0cf844e859f) (w 0xda20cfc24f04a2 0xd0a02cc05900ba 0x1760c881b50252 0x4a60c685190bb5)) (q (w 0x17e02d805f06cd 0x5360c4814d0369 0x7020c4c1f50505 0x6f20b4c10d02d2) (w 0x6460d0816582ca 0x6f2141c109079d 0x15c20b43678342 0x113e0298076879f))) (q (q (w 0x63c20b83b307a1 0x4cc2b280ca8767 0x4ce1cf80f88197 0xe7e2af80d10759) (w 0xbd21d6c33706b9 0x2d228cc2ef025e 0x2d61478293018e 0xa3e15685e70555)) (q (w 0x2a4061811f0285 0xd72061c12b016e 0xfac13e412b8656 0x9741d9427d8abe) (w 0x157e081841e87d7 0xb322b2c2c50bb9 0xc9414a82f706c2 0xb141d642cd864e))))))) (q (q (q (q (q (q (w 0x4ae162812a86c3 0x521d6c10b0bc1 0xfa22f3c36306ea 0xb041ae43e98696) (w 0x3f405780f48c0b 0x15401680688c0f 0x156195840c805b 0x117a206c2fb05dd)) (q (w 0xfb2304c48500a2 0x7fc29243ed865e 0x145628a82f083ff 0x182e127825108c9) (w 0x1836261822d087d 0x182c22b825d0989 0x5ac0e043fb87f6 0x183e15b834e8c17))) (q (q (w 0xc142d8c5b10645 0x184e0cd81ba8c23 0xd3615884130699 0xb7c17182bf0541) (w 0x6ae0d5835085c7 0xeac07b801102f1 0xa9a008c0d1072e 0xb1c1ae42a781a2)) (q (w 0x7841ad81e2872f 0x78e16082e083c3 0xa7a209c15d0bc1 0xc9a30ac2c1058e) (w 0x89c220461782ba 0x89426742278446 0x10f230cc2270896 0x70230dc4ab045a)))) (q (q (q (w 0x186c25a461d82b2 0x86c24b46198c32 0x188608f81408c3f 0x502311c33105dd) (w 0xae20bec62102fa 0xc9c30c4625853a 0x6640de4627843a 0xcc42df462982da)) (q (w 0xb6e15f82da8b7f 0x642315c2710ac1 0x2740b44191812a 0x89e113861a82d3) (w 0xd7230dc0950c51 0x9c410a4629865e 0x18be194840c8c5b 0xd321b0c26f06c1))) (q (q (w 0xb1c149434d8656 0xf8e03e83e28c63 0x34a319c3590435 0xb1c05a40d38672) (w 0x189605386248673 0x172228cc3330a31 0x63c17345c9865e 0xbc618382f085cf)) (q (w 0x47a183c1530375 0x10441e84635825a 0xa8c148463787ce 0x18e6199835c8523) (w 0x18ee191812f0285 0x170a31ec2af059d 0x7cc051463f8652 0x42c20941f383ee))))) (q (q (q (q (w 0x2ac06b854c8c83 0x1576087855c8a9b 0x502321c03d0285 0x47428a4645823a) (w 0x177e18185de8a2b 0x191e2f180c10c89 0x130a324c1190159 0x1922325c46304ae)) (q (w 0x60e0c28183033a 0x616084810d0c91 0xd3a082c1050795 0x1936181819d865e) (w 0xc0e18182b70339 0x193e11782350081 0x194608e81190609 0x194e18180ef0c99))) (q (q (w 0x50c0a380b30c91 0x171e2e383428cab 0x180232bc29d0c01 0x17c232cc16b0536) (w 0x43c0dd465b86ae 0xad615a80ac8cbb 0x77a16bc2d70645 0xd3c1ac832305b2)) (q (w 0x14422b42d785ae 0x198603b85110cbf 0x5fa16bc2d70375 0xc04056417f865e) (w 0x6ec085865d05ae 0x69c05642d78582 0x198e16b865d8346 0x5dc068805108b9)))) (q (q (q (w 0xc8a332c52702ea 0xd24191466785f6 0x43c16b82c105ba 0x197a16bc663053a) (w 0x59c15a434980c2 0x5fa15ac2d702d6 0x5ac056417f8336 0xb720b3c2d702ce)) (q (w 0x67432fc31f0582 0x59c0d3810b05ae 0x197c1a7419d856a 0x59c0d3810b05ae) (w 0x364079434f856a 0xcb40df826500e2 0x16140ce834f0656 0xad40b381a70216))) (q (q (w 0xd5c18f82dc80e3 0x69c038835306aa 0xb5c15a81670216 0x129418484a280e3) (w 0x126c128849881e7 0x23c210416788a6 0x67624d808f88a6 0xad621b803508f5)) (q (w 0xc7e194807101e5 0xd3e07b83fd0a21 0x13321aac53901ed 0x197e26785398612) (w 0x10aa331c1a30379 0xd3a334c0d10032 0x7dc0f1434f8032 0x9b6136821a83c7)))))) (q (q (q (q (q (w 0x17f2335c15d0281 0xe9420145fd8536 0x496092811705f2 0xd0c13b82f70291) (w 0xa9e15782a68293 0x1da0dfc109037d 0x19b603083a58032 0xbc21a7c0d1069d)) (q (w 0x46c05645a38b46 0x3dc00480b08cdf 0x73c13d400981ea 0x74a0e7c1ed0596) (w 0x73c127825b04b2 0x10441b7851f07a2 0x6dc1dc83bb077a 0xe3c00441cf855e))) (q (q (w 0x93c13c400986ca 0x96614b832283a7 0x115212dc2350649 0x7d414242cb80a2) (w 0x10442e3428584d6 0xe3e0d280ac86cb 0xe3a1ddc135035d 0x7bc0e943bd8342)) (q (w 0x1c0e583c283a7 0x76c0068207004e 0x1d413b82790686 0x103c035806900ee) (w 0xeac1be83710a3e 0x14412e81770762 0x93c2e54007831e 0x7ac082400d80c2)))) (q (q (q (w 0xca417d8350804f 0x76e14d8666820b 0x5da1a8c3310559 0x4440f1437d80c2) (w 0x62605081888787 0x14b41b2c24f06c9 0x73c15445c780c2 0xfcc06882af0022)) (q (w 0x63408081b7076e 0x73e00c84228023 0xaa62d8812f0c21 0x12ca2e1c11b0b85) (w 0x46c31f46718612 0x4b409881408ce7 0x19d6194835c8263 0x1e4057802f028d))) (q (q (w 0x155c0bc467781f6 0x19b22abc0d10a26 0x179a33cc24f0aea 0xcc0ee800f01ce) (w 0x1ac0bc83450062 0xdfc1b984110b1e 0x63c1f783e70716 0xa5c2b6400f80a2)) (q (w 0xc4c27541dd82ba 0x9bc26145e7861a 0x19f612784988cf7 0x129233fc30d0861) (w 0xff407d4681861a 0x9bc21243fd80f2 0xe0c20881488d07 0x1a0a0a4c38107ca))))) (q (q (q (q (w 0xa7417046838032 0x1a161ac82f485c3 0x149413b820f0b35 0x82c10682ba8b37) (w 0xc6423442bb8b36 0x1a1e0f784e88b37 0x15f4344c3130945 0x1a3612783428d17)) (q (w 0x11ca345c68b0b35 0x1182239c3190626 0x1944192468f8626 0xee01d84688ca3) (w 0x15ba170c10f05c1 0x2b22b7c5e101d2 0x31c0328181032a 0x50429b804b0bae))) (q (q (w 0x56c04a83590286 0x15be1ac856e80cb 0x7fa2ebc11d0bcd 0x1094217822300a6) (w 0x15da0ffc4310836 0x88c273457780a6 0x1a4613c827703de 0x19ea20ec3190839)) (q (w 0x11b233dc2770446 0xc92236c319062a 0x8dc1934693846e 0x12fc12c84ba8d2b) (w 0x99613283528d2f 0x1262206c3590819 0x14c15d469984de 0x1a7613884968d37)))) (q (q (q (w 0x12fa2bbc2510aed 0x109234fc4e9049e 0x9e2350c433049e 0x18415d46a38492) (w 0x18412882ba8d4b 0x1aa634d84508d4f 0x52408a850b0b1d 0x1aae18a84ba8a17)) (q (w 0x1882356c1210a61 0xc3426146af8166 0x1ace18684628d63 0xd642bd46b584a2) (w 0x49c09c85308d6f 0x153c0db80bb01be 0xe6c1db80f901ee 0xc7404683870702))) (q (q (w 0x1e206fc01901fe 0x23402180df0076 0x108a01dc4970032 0x125a01dc03b083a) (w 0x191206fc6b70d12 0x37c01d40ff8166 0x11d435b85e68077 0xc2435b84b28273)) (q (w 0x4e609c841d896a 0x34a01dc03b08ea 0xa5416844b386b6 0x9d610e8275064e) (w 0x15aa298c40d08ed 0xbf405642b18562 0x49c05d81508a9f 0x15ae2f88470824f)))))))) (q (q (q (q (q (q (q (w 0xf6c0e4857f0425 0x9f41f281ed03d6 0x9e20e4c24f04ee 0x87c29981eb067e) (w 0xf340e4821d0442 0x16c157835f06d2 0x93c25982bb08de 0xb2400d801d067a)) (q (w 0x1a6404681010a62 0x16e18a84730632 0x93c0cf810508ed 0x16c23841058492) (w 0xaec23680730be6 0x1a6418c8473020a 0x49c28e405b811a 0x7c408085090a86))) (q (q (w 0xe8c1c683a907aa 0x87c105823b03ae 0xf9413b82790442 0xe0c1c0853f076e) (w 0x1ce18c808d00f2 0x142407c8127036d 0xefc247856b0202 0x162402f83ef0752)) (q (w 0xaec02d80730072 0xc64239846d020a 0x234021835b0d32 0xec24b831d0042) (w 0x1a6c230403b88ea 0x17e189805b8982 0x15b201dc0df0075 0x179c24b40738c92)))) (q (q (q (w 0x41633884b481bf 0x2b2093c6b701e5 0x99c122419f825e 0x7c615b83528393) (w 0x1a92105c29d064d 0x126423c8213849e 0x125c137808d094e 0x31c310403b8076)) (q (w 0x1a2210fc3270722 0xee24b803b081a 0xc34261821309dd 0x156c27042218a6a) (w 0x91634084968477 0x190a01dc2710076 0x17120aac1550236 0xec24d415f82be))) (q (q (w 0x99e1ac82ee8077 0x11aa0b7c16f0415 0x82e23684ad062e 0x135a13ec29b0645) (w 0xaee2a484ad0626 0xd4a19fc68f08a9 0x31405b435f84c6 0x138c12784bc818b)) (q (w 0xee01d848c871b 0xb721d1c0d10b5d 0x69c2ef42dd81e2 0x65e0cb80ac8753) (w 0x138c26e807109c1 0x944291844e877f 0xf5608580ac879b 0x13bc23183cf0985))))) (q (q (q (q (w 0x105a1edc48909c2 0x1224277846300a2 0x121406884dc881b 0x5960ca816488d7) (w 0x57c14c80490199 0x170c06f40498166 0x5d2066c0ad06b2 0x44a0afc0790a52)) (q (w 0xd4a236c0a90156 0xe74077851f0d46 0x11be04e85cc86a7 0x2b2238c55f0909) (w 0x125a204c1650812 0x106a0b7c16f0466 0x1824081841f00a2 0xb2e165847a88e7))) (q (q (w 0xe3a23bc1910159 0x166c24b448f8322 0x2b2259c271095b 0x6540cb44b58212) (w 0x147607680ac8a13 0x5b40b285d5037a 0x7bc00c83cc82db 0x108c22a84a90962)) (q (w 0x1ec04e868b079b 0x148e08786128a3f 0x6ec04a868b035d 0x42c06645318382) (w 0x1c4138865d0376 0x14ce01d84b302b6 0x9922a4c6a50d51 0x56c2cc83590cba)))) (q (q (q (w 0x14cc0dd811301de 0x9bc32e81bd013a 0x99601d84b302b6 0x1c40e080490a1d) (w 0x12cc0ad8271021e 0x1182024c03b04ca 0xc54128845b03b6 0x19820edc5490626)) (q (w 0x14ce2b984ff89fe 0x11f425f84250d06 0x2a410f821d03b6 0x12c0a341db811e) (w 0x6f406480c10c2e 0x16640ed819b0c26 0x15220edc16902b6 0x88c299455b8d6a))) (q (q (w 0x12fc26184250d06 0x23c137855b08fa 0x5a413781db024e 0x12cc132815b0b32) (w 0x1241e680490076 0x9c41328169011e 0x12cc0ad859904de 0x162a024c49b0076)) (q (w 0x76e0c88127871e 0x63c0a4426582b6 0x12dc211847b0cda 0x23c138854908aa) (w 0x19821c7c15b08de 0x1314341818f0292 0x9bc1c7847d08ae 0xe3e0ad846f011e)))))) (q (q (q (q (q (w 0x1024320864900c9 0x1961378265071e 0x19b408a83650705 0x11ec0828007031e) (w 0x152422a84b70846 0x454342436586b2 0x1a0c27f867a871f 0x23c1b2847d0952)) (q (w 0x11bc032813906cb 0x12cc13283fb02b6 0x9bc024803b04e2 0x4d4133833e80cb) (w 0x7040de8109015a 0x99403d8081011e 0xec259815b04e2 0x1c0c7850a8273))) (q (q (w 0x11f422b84c504cf 0x12dc133847a879b 0x4e41e6854908aa 0x12cc13283fb02b6) (w 0x9bc024803b04e2 0x4e428f816c8273 0x9c413784b304ca 0x115209cc0650076)) (q (w 0x15220b6c0810d66 0x412133c6b104ca 0x12dc23d8007071e 0xfec0b6826708aa) (w 0xec13884b304ca 0x4e609c826f0092 0x7040b284b5080d 0x99403281390a3e)))) (q (q (q (w 0x12cc0ad826f04e2 0xc5421440658076 0x136c29385c68273 0x1e418a83830902) (w 0xd6409c808b0032 0x22c33c41398d56 0x12a423d842302cb 0x8742d38139096e)) (q (w 0x9bc138835b0c2e 0x93c1be848a8273 0xe0429383e50d22 0x22c00c80790706) (w 0x320b6c6b10cfe 0x11ec21181ef0116 0x5b425b84a90962 0x188401781150272))) (q (q (w 0x32406081470282 0x162c0e08187021e 0x9bc13880950b2e 0x4e60b480a902b6) (w 0xc140258645078d 0x30430b8323028e 0x29c054815b0192 0x6bc0b7851e82db)) (q (w 0x5b42e781c10a62 0x5b605380a902b6 0x3040a085d706c9 0x29c054815b0a62) (w 0x9bc0b6816907f6 0x10741b2416f84e2 0x4e41fd816d02de 0x9bc138806502d2))))) (q (q (q (q (w 0xee024803b0966 0xd0c01482050249 0x1a41e0840505d6 0xdec293853f0822) (w 0x6403f844f0706 0xec24d4029831e 0x12618086928077 0x19604680870871)) (q (w 0x9f203fc2fb0d25 0x64280413982c2 0xc4c272842f0122 0x9d413c4091844a) (w 0xe041b783e504f6 0x640f78079070e 0x5b604884230962 0x7bc07c83530159))) (q (q (w 0x12c405780b30032 0xbc01a81470846 0x1fc1ac82bb02da 0x9c407e82730076) (w 0x10f4189844882db 0x12403f809902da 0x57416b85cf037a 0x6a413882730076)) (q (w 0x10ea0b6c271048a 0xec0b6816f810e 0x1a9c25d416d84e6 0x87a132c48108b6) (w 0x19740cd81a3046e 0x2b210fc15d04e6 0x28c08681090092 0x57410f85cf037a)))) (q (q (q (w 0x15dc231404984e6 0x15dc254421f8986 0x99e10f830d08aa 0x197213ac5c50cb9) (w 0x9d6287827502b2 0x2cc05181090199 0x143c0a381bb037a 0xc3401a844a819b)) (q (w 0x81400a806684fb 0xdd41ec8203038a 0x6400d8363000a 0xfbc1c5837f089e) (w 0x94406d82770a4a 0x2b4018803300a6 0x9f421e84550952 0x9d4066815302b2))) (q (q (w 0x37c1728267005e 0x9cc01d80490c32 0x28c0c283c4800b 0x561ac81bb037a) (w 0x9bc0b682710009 0x21c0408434800b 0xec0b680050037 0x444051400584e6)) (q (w 0x1232018c1bd0376 0x2640df4005800a 0x12611684888067 0x19e1a880eb0b7d) (w 0x9c4066c66d0845 0x93c13884b682db 0x5b41c083e504ee 0x716138847a82db))))))) (q (q (q (q (q (q (w 0x2b4019816d82da 0x80e10482208067 0x81603c8019083d 0xce11c82030065) (w 0x886226822d09dd 0xcc133c2710c31 0x5740a982730076 0x1154336800e8067)) (q (w 0x9c40e2843d096e 0x8e413983fb0076 0xfec13b83ef0716 0x10da13ac23904e6) (w 0xec13340498092 0x152413a427d84e6 0xcc1fd827d04eb 0x1a640ae82730472))) (q (q (w 0xce139803b02de 0x18433685790831 0x9f415a820484fb 0x80c0b642058412) (w 0x9cc01d82670472 0x81406681c482db 0xfbc1c58271019b 0x772133c2730076)) (q (w 0x16d430b810b033e 0x74c10e84b1033f 0x71425b842302ca 0x42c2d480ac838b) (w 0x15cc18984e909da 0x8e413b824f0d42 0x11340e9841883bb 0x874112819f088e)))) (q (q (q (w 0x99c13881c503ba 0x9cc01d835902da 0x12a434185fa838b 0xec1378271087e) (w 0x7761f7838b04e6 0x130418a82fd0d2d 0x42c05682030626 0x12a41128573097e)) (q (w 0x9bc138843f084a 0xec04c81c503ba 0x6ec0de807b04e6 0xfec1e641c58066) (w 0x8c01281e083bb 0x6f40dd81c50146 0xce139803b0066 0x9bc35085730d3d))) (q (q (w 0x9c402041c584ee 0x6ec060814703c3 0x9cc01d803302b2 0x8740cf86188067) (w 0x9cc253824f04ee 0x89425b419f8376 0xc142da4239889a 0x14dc10e8619023a)) (q (w 0x67c2368113038a 0x9c424c81bb06b2 0x9cc01d803304de 0x5604c8014833f) (w 0xec0de826f033e 0x14ba0cfc03304e6 0x186413b8499049e 0x67c0ae826f04e2))))) (q (q (q (q (w 0x50a0cfc2730076 0x9f608c82678082 0xbae2bc80190831 0xe94211435180ee) (w 0x15bc027835106a7 0xec13e83d50226 0x9bc138801504e6 0x9cc01d81bd0376)) (q (w 0x57428a40158716 0x540ae827101be 0xcc1ac819f07de 0x180413880de802b) (w 0x6ec06080c90c8a 0xcc00a80a902b2 0x56139803b02de 0x772019c0630391))) (q (q (w 0x99a0cfc26f04e6 0x54139803b025a 0x11403441c984e2 0x11ec22a82cb09f2) (w 0x9cc01d8549087a 0xbdc1a1841506fe 0x87411c85b50292 0x61c139803b04ee)) (q (w 0x7cc16f4045802a 0x11ec007845483bb 0xec2a4843d096e 0x28c010804504e6) (w 0x3b41fd819f0382 0x9cc01d80ad034a 0x7241378271002a 0xef41fd8274801f)))) (q (q (q (w 0x3c010c6190932 0x9cc01d826f04e2 0x3e00a8509002a 0xec13782710041) (w 0x54c0ae819704e6 0xec0b78015001e 0x264305400f84e6 0x7a41704021821a)) (q (w 0x1161ad827b038a 0x4340cbc0990381 0x8e41278148833f 0x3341c083e5008a) (w 0x9c4139803b0d32 0x5b410184a8808b 0x67c1378271008a 0x56400a81870332))) (q (q (w 0x19143004045801e 0x56405480c10192 0x52632282ba819b 0xd0c17b81390b62) (w 0x5b615481468273 0x2a414e857d0c01 0x104409c41c582b2 0x12a4112827707ce)) (q (w 0xfec01d84c5087e 0x31c0a441c984e6 0x9cc10e86270bfa 0xf8c232414982b2) (w 0x104409c844d096e 0x9dc1f783e70716 0x9c41fd81c90292 0x61c01d81c504de)))))) (q (q (q (q (q (w 0x2a402281af02b2 0x54139800f014e 0x37c07f850e8273 0x52608e826681ff) (w 0x6bc09c827101fd 0x29c0548015008a 0x106200ac00f02b2 0x6c0cf808b010e)) (q (w 0xec0078159002a 0x564290400f84e6 0x11635584a8802b 0x4e6261830d0951) (w 0xc3422a83cf095d 0x4e4297853507b6 0x7161e88482833f 0x16002800f0919))) (q (q (w 0x13e2007c2970d29 0x185a0e4c24f0aea 0xaec0f9c297046e 0x8e6302833301be) (w 0x6ec16381090a09 0x4240e142758c72 0x69413a427d8132 0x128c133811b015a)) (q (w 0xc5418980430412 0x9d6163863884cf 0x8e4133833f08b6 0x10c1048273062a) (w 0xb7e04c85cc84cf 0x90a133c25d04cd 0xa2415342e18666 0x1641b083f109be)))) (q (q (q (w 0xb8402cc48709ca 0x15e403c801d0472 0xc4c0218209006a 0xf941c583f3062a) (w 0x9cc133827b07de 0x57434042678492 0xfda133c08704ce 0xc5411c8059009e)) (q (w 0x129202cc2090626 0x7402c423982ba 0x9cc01a857900f2 0xfcc1f7838b0086) (w 0x21c133827707ca 0x13b413a84da803b 0x129a02cc313062a 0x7cc022401d803a))) (q (q (w 0xfbc1c5820483e7 0x93c2a4827705be 0x574104827303e6 0x1a9424241f38406) (w 0x1a9424c4267897e 0x121c2f781c48513 0x152404c85ed030e 0xa2423e8481083e)) (q (w 0x104403c801904ce 0x9dc1f783e70716 0xd402181f30cfa 0x7410183150626) (w 0x181c2e741c5810e 0x5e408a81870282 0x149c1cd80d10746 0x17bc1c18387071a))))) (q (q (q (q (w 0x136c35284f900c2 0x71424584c509da 0xc4c18a820302ba 0x7601a8087003a) (w 0x8608680210ab1 0xd8431c862501bd 0x18f20e2c10f0582 0x10a426982898206)) (q (w 0x24431c82c709aa 0xc5401a8225010e 0x29c054802106c2 0x82419e81c502b2) (w 0xcf400e830d094a 0x7160d88005044a 0x1a841c68289097d 0x1092144c33d049e))) (q (q (w 0xe2c03c82050032 0x180c144827707de 0x89404380430122 0x80c0f98021006a) (w 0x2a40538159038a 0x6c4002833d003a 0x8611280870086 0x1fa083c1a9020d)) (q (w 0xb1c28782bb02ba 0x6c400282730a7a 0x199a0e2c2090086 0xcfa0f9c6750c2a) (w 0x13040488577020e 0x140ae82d703e6 0x89410480870362 0x19d20f9c313006a)))) (q (q (q (w 0x143c06f8203858e 0x1400e81c503e6 0x7611282090362 0xe0c08a85270745) (w 0x17bc27c814109c6 0x13b426d84c50166 0x6c4002848b00b2 0xc541898035010e)) (q (w 0x1fc15d405982b2 0x992102c53d058e 0x180c163860f0352 0xc54194867505f6) (w 0x2a435782ba84cb 0x143c1028264854f 0xca433a8605058e 0x29c0ac8059054e))) (q (q (w 0x141398021003a 0x82404380430362 0x860ae8148803b 0x17b400780990121) (w 0x1304127805b0332 0x13b4163835d0676 0x9cc0ae80210576 0x21c02181b1000a)) (q (w 0x7418980350412 0x7cc287400f8d02 0x3c31481c5058e 0x7410481b1000a) (w 0x19641638628801f 0x56407f81490576 0x1400e800f0152 0x3e10480430362))))))))) (q (q (q (q (q (q (q (q (w 0x424077835f0145 0xea200ec1bd0376 0xaf428d40218156 0x7a40ef40598656) (w 0xbc2048c27b00b7 0xb0c2ee40ff8a9a 0x6f403680308293 0x2b40a9854d069a)) (q (w 0x1c401086490302 0x7c2010c19b065e 0x6ec08680a304c6 0x1152018c0a7037a) (w 0x42c00381bb034a 0x60605684b708f6 0x640f78103073d 0x90c0368032838b))) (q (q (w 0x2b42b883330b6e 0xccc2d9815d0a32 0x434051403384e6 0x2a40d781bd0376) (w 0x1bc2f641f1814e 0xccc2db824300da 0x56419985b303e2 0x1413984970066)) (q (w 0xce00780430362 0xc8a037c3310ba5 0x9f20f9c15d053e 0xb740dd4205834a) (w 0x7c2132c3570216 0xf5a0cbc10d032e 0x9dc01582290456 0x14fc1f283a3047a)))) (q (q (q (w 0xe0c1c081d70a4e 0x21c27c823f001a 0x1a1a015c061049e 0x9ec13b86a10512) (w 0x107c1d1842a83af 0xdcc03c8019084a 0x75e0eb83ef0716 0x7c624580610989)) (q (w 0x13dc27081c50861 0x8ae0248221045a 0x179211fc5eb00f1 0x7dc2b1427d8546) (w 0x6f40d080ac8513 0x139a151c2050132 0x9ec2b985050616 0x13dc0e98430854f))) (q (q (w 0x9cc110822d0c1a 0xa9c35041d38086 0xa0a0e9c1d304ee 0xc2c24442218132) (w 0xac24c42838902 0xae24f8479094e 0x642128061083d 0xaa16bc07900ea)) (q (w 0xcc172800f005e 0x187c0d880050c06 0xae00781b1000a 0xaa019c0a905e1) (w 0x16c006402b8afa 0xb7625b847b0952 0x44c05181a1060d 0x158a0d0c0ab080e))))) (q (q (q (q (w 0x129c24c800d03d2 0xcdc16e800d88f2 0x6c400285d10586 0x5742b6800f010e) (w 0x6c4002839685bb 0xbc60ae856d05bf 0xeca0fdc1fb03bd 0x114c1a6c25d00a2)) (q (w 0x11e425384a1093e 0x196c0fd82a306a3 0x15b416e82f106ae 0xbc0d8800504e6) (w 0xb4c0ef42dd82ba 0xc8c31881f305b2 0x47c096812f0b9e 0x140ae82dd027e))) (q (q (w 0x12a2169c02b0362 0x11ec30c83610392 0x320e4c273096e 0x15b4161835d066e) (w 0xb4c0e481b1000a 0x10c043800f005e 0xe041f28090801b 0xb7611684a48393)) (q (w 0xbc04381c905ad 0x72415083c28393 0xaf419b863105ba 0xf940e941c98ba6) (w 0x74e04382d70702 0xb76184830b09ad 0xbc60568221043e 0xd7e27a831109d5)))) (q (q (q (w 0x74c1788363845a 0x72420583370c62 0x9cc0068153027a 0x21c02181b1000a) (w 0x36169802f0056 0x7720e4c40d09c1 0xb540dd81c1077a 0x142f281df05b2)) (q (w 0x74e15f80430362 0x74c16ac2c70b59 0xed216cc2d30ada 0xf9413d81e90216) (w 0xc2421842f18702 0xd9603c8019085e 0xd8c04380ad05e2 0x10c13982c10c62))) (q (q (w 0x54c01582d3005e 0xa82178c2d9027a 0xb4c17883c30c62 0x8aa150c2d9027a) (w 0x10c2115c04304e6 0x9ec15385050616 0xd9413dc38107ca 0xbc043822b04fa)) (q (w 0x2b411083508457 0xb640a982a10456 0x36169802b001a 0xf941b182bd0121) (w 0xcdc16b86310702 0x10c13985d30222 0x792115c02f010e 0x6840128023058a)))))) (q (q (q (q (q (w 0x6c400282730456 0x6f418382d30086 0xac08f813f0262 0x242011c00d0276) (w 0xe2c1b240258582 0xd8c012409187de 0x9cc08886310122 0x21c02181b1000a)) (q (w 0x4fc0988307005e 0xd42012c02b023e 0x8c01281a10132 0x4fc08f8131037a) (w 0x9cc169800d0276 0x1802006c02b0086 0x187a011c15d0c76 0x3400781b1000a))) (q (q (w 0x130c0b28430801b 0x9616e848909de 0x10c427081c509cd 0x138a048c48909de) (w 0x51a0d0c48b01a2 0xe2c11f41e5816e 0xc4426c422b87de 0x87410c427d89d6)) (q (w 0xa9e05486ae8543 0x181415c83370049 0x188406386010582 0x29c05481b1000a) (w 0x10c0cb802b054e 0x340ac810f04e6 0x9f616e827c804b 0x188415380250c22)))) (q (q (q (w 0x340ac802b0152 0x31c30b835e804b 0x56415380a90c42 0x34012822d043a) (w 0x36015804304e6 0x96318813d03a5 0x3c012821b0209 0x141e4802b0cb6)) (q (w 0x190403940258362 0x9413e810582ba 0x104a012c00d0056 0x18020e9c649030a) (w 0x5741ae854d051a 0x17e425842d38292 0xb4c31980fd0846 0x51c14a81d30826))) (q (q (w 0x57401181430caa 0x7ee13981fa83a7 0xa8c1fd822b04ed 0xb1c1cb833b03f6) (w 0x9cc0ae81d3005e 0x17820fdc1b1000a 0x2b20c2c649030a 0xa8e0c2822b8a6e)) (q (w 0x3c04381fb05a9 0x7ee012800d0056 0x5b60ae816d0ad9 0x15b408c829f0c01) (w 0x7ec13e829f82ba 0x7ee006802b004a 0x2a4059817d0791 0xb4e0ac810f0376))))) (q (q (q (q (w 0xb660ac80a90cad 0x18140f180c702f9 0x6ec0e081990146 0x6c40028273021e) (w 0x18c20bec1590152 0xc4426a41e38166 0x9da1afc4e505e3 0x118412ec25d0c6e)) (q (w 0x116a1b1c4ed09be 0xc4426d84d304ba 0x6642b2835f06c6 0x1406685cf030e) (w 0x9f40be81e30362 0xac00681fb03c6 0x16aa0bec043010e 0x12c4157824f00b6))) (q (q (w 0x18b425b84af0952 0xe5c14a82f70676 0x57430b83250292 0x16e16381b1000a) (w 0x5f410e800d05aa 0x12920f1c025001e 0xac01281e3053e 0x360be822d001a)) (q (w 0x2a410e83050649 0x8b400684a502b2 0x19d2006c02b02fa 0x960d880050582) (w 0x6c4002831f0791 0x34012807104fa 0x840ac8522804b 0x6c400282028043)))) (q (q (q (w 0x59e0d481668057 0x143a0bec02b0019 0x69c00e407f80fe 0xc42aa8242803b) (w 0xbbc17d801d015a 0x183a00ec6030652 0x9ec16b40318bfe 0x116c2bb84ba83c7)) (q (w 0x41c10f830b03f7 0x19cc00e862f03c6 0xbc0d8800504e6 0x78c09d82f483c7) (w 0xca401280870086 0x1fa0f1c17d001a 0x1402182730436 0x78c0be800d0362))) (q (q (w 0x57410d850e80ff 0x140be81e300fe 0x3040dd407f8362 0x4540c381410ada) (w 0xe0c29383a302f2 0x74306806109f2 0xe44024823b09c2 0x19cc017821d04e6)) (q (w 0x6c400282390c06 0xe4410c8618803b 0x6c4002821d04e6 0x8b4015801d0472) (w 0x34043804300fe 0xcac2e8401d804a 0xd3c08384228057 0x173c2bb80fd08aa))))))) (q (q (q (q (q (q (w 0x11ec257865d0952 0x173c0b382768093 0x150c1c080fd07ca 0x2bc315801700f2) (w 0xbc13980490c62 0xe5c19582c70a7a 0x16b415381b1000a 0x4f41484049858e)) (q (w 0xb1c024815d02b2 0x94006800f010e 0x3f41fc4049803a 0xe8c2e780d1075e) (w 0x11ec32e84af0952 0xa9c29e802b0436 0x51c0578143022a 0x16b203fc2c70b5a))) (q (q (w 0xb1c03f810782ba 0x3400e800f0092 0x12601281b1000a 0x3f4084834f0845) (w 0x12bc25480ad0b9e 0xc04316834708f6 0x14f41cb802b064a 0x8742d682a7058e)) (q (w 0x1241638107058e 0x3c04381b1000a 0x12600e8025001a 0xc0431080c7016d) (w 0x47a03fc617064a 0x41e2b681f30602 0xc44260857708c1 0xd1c1f4824303f6)))) (q (q (q (w 0x16c406085cf0352 0xbc08380a90c42 0x6c400284970436 0x9f2043c27d010e) (w 0x21e043821d00fe 0x124043815d04f9 0x94006800f003a 0xfb200ec57d001f)) (q (w 0x3a4077818300da 0x1922024c6490146 0x184c0a181470182 0x15b41518048810f) (w 0x17b42e7815d065e 0x35c2e440498336 0xadc1f640d780da 0x29c08680a301ae))) (q (q (w 0x15341cb82730092 0x173c2f6832f0aca 0xcbc1cb827d0336 0x9400e81b1000a) (w 0x36006800f0086 0x29c08782990571 0x7616c8104801f 0x96400782650a9d)) (q (w 0x17bc1e482bf052e 0x10e006843a804b 0x10b40c780190aad 0x121426e860908be) (w 0x16842b9404989d2 0x117421580510032 0xd3420d40d78906 0x41615782cf083e))))) (q (q (q (q (w 0x34400c83550ae5 0x35c082848b0866 0x17b407e809d0092 0xbca024c58b0b9e) (w 0x106a06bc11b05fa 0x40c239841f07d6 0x40c2ab4105820a 0x119421980510032)) (q (w 0x175404e81050916 0x123c06b81af01da 0x1240c384a1093e 0x1401285ef0086) (w 0xbb41cb40258362 0x2cc14d866b0646 0x123c06b81ae8093 0x17b40e080ed0876))) (q (q (w 0x9406bc04900f6 0x340d880050092 0x1260b2843e804b 0xf2408883330832) (w 0x106404c8434820b 0x41422381c5069a 0x17bc22281bd0376 0x9dc2818178820b)) (q (w 0x10fa083c24f00c2 0x4140c3810704ea 0x10dc226844501a2 0x6c400285ef001a) (w 0x4f60178594820f 0xe2c1b982d7033e 0xccc1fd827707de 0x142f7802504e6)))) (q (q (q (w 0x6f404e858b0362 0x5660d88005072e 0xdcc0cf803d0b29 0x123c1fd827707de) (w 0x41c0ac802504e6 0x9d40d880050bde 0x57a083c1b1000a 0x41420c81870032)) (q (w 0x1134222819701a2 0xbc2f78273086e 0x2cc0a08115028e 0x43413a81d6820b) (w 0x6bc04a81c1021e 0xbc08a810502b2 0x29c05981470282 0x17bc00681070152))) (q (q (w 0x1082082c1b1000a 0x3b423b41078116 0x50603d81bd0382 0x118c0aa830d08a9) (w 0xc342114155835e 0x4340a38091007a 0x5540a080b3021e 0x6f40e080ed0876)) (q (w 0x41403d80810116 0x142f78025001a 0x40c29d40258362 0x44a082c0190ae6) (w 0x1c22f414181de 0x118a0aac4e9090a 0x56627384e1069a 0x11320afc1af0385)))))) (q (q (q (q (q (w 0x12c20c84370092 0x4d42e785ed0222 0x96430b86010046 0xb2c1a94049852e) (w 0x107c003841a82cb 0x2bc0aa81050866 0xbc0a18147022a 0x9dc1f7838b05ae)) (q (w 0x9cc203809507f6 0xe2c017823e82ab 0x9dc09683ef0286 0x123c07683fb035e) (w 0x55404e85ed0382 0x34024804304e6 0x14161835d066e 0x12601282a70362))) (q (q (w 0x2042f6848f08a5 0xa9c021804900f6 0x14c23e4049804a 0x6403b866108a2) (w 0xbc10d816503fe 0x9dc1f7838b05ae 0xa9c13981db07f6 0xd7419b843b0092)) (q (w 0x940d880050586 0x10ec2378107001a 0xc242244165801a 0x190c06f41678896) (w 0x76c0d7812d02fb 0x2740de81c101da 0x556006816702aa 0x11dc231830908c1)))) (q (q (q (w 0x2040de81c101da 0x5940b3815500f6 0xb0c1ae83370092 0xa9c00681b1000a) (w 0x12c2f64049804a 0x185c3008023026a 0x3cc0aac29704b2 0x596012800d0876)) (q (w 0x59421d81db06a1 0x94153800d0092 0x139c0828430804b 0x41601e821a8093) (w 0x185a0b2c08108a5 0xdb40dd4167852e 0xd3c33680fd0706 0x60e03080d10116))) (q (q (w 0x18640c182890831 0x9cc21b8445087e 0x88c2ad84c2832f 0x12a40c1847a833f) (w 0x17040cf84af0846 0x65c23781db011e 0x340378333001e 0x6c400283c9057e)) (q (w 0x65e012821d02ce 0x118c26180510051 0xa627784890862 0x22e04580190ced) (w 0x8740b3819701e5 0xa9c0ed4167804a 0x65e0d880050bde 0x67e0d880050bdd))))) (q (q (q (q (w 0x70e23681350b9d 0xc940cf81d7860a 0x78e0128167043a 0x17542f680ed0775) (w 0xc940f181f3813a 0x940218197043a 0x65c2e080de832f 0x6c40028043033e)) (q (w 0x11f20cbc025043a 0x131425e8425038a 0x9cc1fd854904ce 0x67c19982de833f) (w 0x8742fe843b03b6 0x35c0cb8167004a 0x35e0d88005001a 0x67e25b81c508f5))) (q (q (w 0x35c2a084af0846 0x10ec2e086170516 0x9410e800d032e 0x6ba06bc1b1000a) (w 0x2742ea85ed0212 0x10ec0ed815701ae 0x34012821d0bfa 0x8740eb832481af)) (q (w 0x7cc06b8167004a 0x17f4192843b03b6 0x35e012821d001a 0x111c22281c50831) (w 0x12c20abc437089a 0x67e2578423033e 0x24411181570b82 0x4340564091843a)))) (q (q (q (w 0x81404e81910382 0x13bc0ac848882af 0x12dc1a6847a82b3 0x88c25784b108aa) (w 0x10c0ab85c102b2 0x340d880050122 0x65c0b38025043a 0xc44224402581ae)) (q (w 0x6c400284430c06 0x12c0614091801a 0x42c056812f0b6a 0x15b431a85cf0bda) (w 0x175206bc06f05b2 0x56604a81db0192 0x59e0d880050c05 0x5660c881590c01))) (q (q (w 0x16d20cbc6110c41 0x70c0b684070096 0x35c0b381970152 0x940d880050122) (w 0x6bc096856c8123 0x17b40868109091e 0x24421d809d0baa 0x16ca048c025001a)) (q (w 0x24413e80910662 0x19bc2b64091804a 0x29c086815e81af 0x47c2b641098152) (w 0x4242b6840102bf 0x134c0e2842882cf 0x5b626a848109b6 0x49e2b6811b024d)))))))) (q (q (q (q (q (q (q (w 0x51c01e8315033d 0x5b608780c102da 0x55c09380950382 0x49e0218091004a) (w 0x120426d800708b5 0xc540c0819e800f 0x2440d88005020a 0x454003811b0086)) (q (w 0x94093808f0ada 0x6bc0b681ba800f 0x1c047c0a9014e 0x49c02180250122) (w 0x70407680d6800f 0x274084809d037a 0x10c0128127000e 0x10c0ac80f2800f))) (q (q (w 0x17a40a340d7800e 0xc1c0de804b0226 0x2ac09685b50646 0x23c2b6815f025e) (w 0x1c0218091004a 0x1c012827d01ae 0x23c04e8166811f 0x94021800701ae)) (q (w 0x960b480ac800f 0x10ea047c2330b81 0x34003809182b6 0x6a42cf843a800f) (w 0x4aa06bc00d000e 0xa3a079c1b1000a 0x3f42ce4105858a 0xdc404580f50862)))) (q (q (q (w 0x5ec1d783b10736 0x190c0a38115015e 0x8ec16f850f007a 0x118c028832901e6) (w 0x35c0ad862f0912 0x10a2084c0070086 0x3d404580fd0b3a 0xebc1d8839b06e2)) (q (w 0x51c08a817b015e 0x134c01e864301a2 0x80c28684810a96 0x10c0ad80d701e6) (w 0xc2c00381b1000a 0xf2413e408b8212 0x10c40c184c3065a 0x11bc02c83bf0912))) (q (q (w 0x6c400282c900e2 0x130202cc15b067a 0x17e02f831304a2 0x16b2079c33f092e) (w 0x1429e80f3011e 0x16616380590362 0x3ce2c784f908ad 0x35c021808b00b1)) (q (w 0x8cc03f4059800e 0x1fe0ad827d0576 0x15c40d180c10159 0x1fa084c1bd0382) (w 0x22c021800700b2 0x3ec00b862a80b3 0x2bc0bd83af0736 0x3440288147022a))))) (q (q (q (q (w 0x137c230803d0c86 0xc7418480df090e 0x1c0d880050056 0x22c021815b01ae) (w 0x22c02c82dd00b2 0x5f2003c0d702ca 0xeb40aa82d30c92 0x15da02cc15b0afa)) (q (w 0x16a03fc1d3005e 0x17c254807f043a 0xe5c163833b0b4e 0x23c003861b067e) (w 0x12202dc1b1000a 0x29c05781850542 0xf43218655028e 0x14003815b01be))) (q (q (w 0x15f402c805b0362 0x6c400280070086 0x12c30b80328093 0x191c0a180c70382) (w 0xcd408e86450bc6 0x1c021815b0092 0x51c025865080b3 0x33430881c10cd6)) (q (w 0x56c00e829f0152 0x10c02c84a5000e 0x6642f6401d8092 0x6e03d801b0896) (w 0x6c252861b08a5 0x1c006801d0102 0x47401985e28037 0xce19a8514803b)))) (q (q (q (w 0x52419a811d01fd 0x19541d685ac8093 0x56c02480df007a 0x1c00d831d0086) (w 0xb7c1ab81b1000a 0xc7419a801c80b3 0x10c0ad80590036 0xc7402c827d000e)) (q (w 0x145c07b401b8036 0x47431f822a803b 0x1b42e44043865e 0x44c0a080e907da) (w 0x28c30980430042 0xb7a010c19b037a 0x10e003801b065e 0x112402183110885))) (q (q (w 0x9cc01080c10c8a 0x1c00d8613001a 0x1661d680728043 0x172c21081ef0941) (w 0x92402781e5005e 0x50407483ed0b92 0x184c02180590226 0x6c0cd81bd00f6)) (q (w 0x15943294043800e 0x6f4043804b0c2e 0x32405380a90336 0x1401080c10c8a) (w 0x184c021810f0362 0x10ea010c01b000e 0x340de8021013a 0x24400d80070336)))))) (q (q (q (q (q (w 0x8942584007801a 0xc5422a400d888e 0x6942a2401b88b6 0x10e15e85dc8043) (w 0x19a027c33305dd 0x9ac0c440598586 0x17e03882d880b7 0x772033c0ab0bbd)) (q (w 0x2042bb406d8582 0x1fe07580ac80e7 0x2060d1846d060d 0x198a045c10d0c39) (w 0x1c24d408f82a6 0x28e12f82428123 0x10aa055c0350b1d 0x326068846b0206))) (q (q (w 0x106a036c0f100d9 0x1f62c9807d0106 0x3b40ca80cd0159 0x33618584c68107) (w 0x47419a80330b45 0x135408184288067 0x3a600380cc81af 0x40c0e080a10865)) (q (w 0xbdc02740eb81fa 0x3b6185849c809f 0x1c26840f7894a 0xf42c6814681ff) (w 0x3de16a80f6821b 0xecc12482e107f5 0x116423f84c900a2 0x63c02881768227)))) (q (q (q (w 0x4ae1b883a4824f 0x132a00ec0190039 0x1702089c4d10226 0x19b421341418462) (w 0x5560a983668293 0x159a0abc0070a71 0x9f40ab8159857e 0x1614267415781ee)) (q (w 0x55e07b8157000e 0x8601081550159 0x12ec20b85290cd9 0x120422d854b0852) (w 0x55618584db09a6 0x16ca0adc0a100f6 0x3a40ad81678666 0x55c07b803300de))) (q (q (w 0x56c04d80cc82b7 0x4ac1d840cd800e 0x118c0e4843100a2 0x1224267809b0142) (w 0x1c037807b019a 0x3360ab80f70066 0x154a095c07d02a9 0x7e40e082e301e2)) (q (w 0x4ac078c5bb0222 0x540b380e90282 0x3dc019806f019a 0xa2074c24502ae) (w 0x13bc267864b01e2 0x1c09b816701d2 0x33400a81570066 0x33400a802101ee))))) (q (q (q (q (w 0xa240a4401581ee 0x12e41e783b106e2 0x11fc07f84590992 0x2c2014c07b000e) (w 0x2941d083950002 0x3ec07181230172 0x34428983a302f2 0x1bc2c280288003)) (q (w 0x149c1cd80008053 0x643368383070e 0x132425c842700c2 0xa404d809908fe) (w 0x1bc172813700f6 0x19b2000c0070516 0xdc41448427033a 0x132425c83cf0762))) (q (q (w 0x1c23f80ff08b2 0xafc31c806f0b0a 0x3c31c80010042 0x1bc00a82bf0092) (w 0x607b824502ae 0x5fc007c13b0435 0x194c05385e100fe 0xcbc2a683030c9a)) (q (w 0x91431482c50336 0xac200ac57d0002 0x19c056854d057a 0x15ec0cd855d065e) (w 0x56000832f002a 0x133a00fc01f03cd 0x15b2010c4c70616 0x14400e402987ea)))) (q (q (q (w 0x7611d84630862 0x72019c3290145 0x7627384310206 0x10a406b834f0975) (w 0xa0c00e830b09a6 0x8404d80a10066 0x413e8015000e 0x7613e860300f6)) (q (w 0x1f402d834b05dd 0x4240a3802f01e6 0xd240bb83b106e2 0x8408a80330506) (w 0x61c0d48029021a 0x91400381bd0382 0x560008329002a 0x54194800f05e9))) (q (q (w 0x400e827d048a 0xb54007c0910ad2 0x760d381be802b 0xafc00386750cbd) (w 0x564000800f002a 0x125a000c00f002a 0x17d4168400f807a 0x8611d8178802b)) (q (w 0x18b2019c22f0429 0x18411e403d845e 0x16e042848c8093 0x1802033c2fd0641) (w 0x1c4054829d02d6 0x116c0c7848080df 0x18e03182468147 0x296134824304c2))))))) (q (q (q (q (q (w 0xdaa054c1930685 0x7f409240b1829e 0x33602880768173 0x161a05dc0bb01e9) (w 0x35e16d80ef057e 0x1242004c0bb0011 0x3840bc4005800a 0x85424b40bb81ca)) (q (w 0x38e107807481c3 0x3e407d80c908e1 0x3a6032849081cb 0x5742f680830381) (w 0x3be29481268107 0x150a078c3110945 0x9ac01d40f38032 0x8bc12d804081ef))) (q (q (w 0x42607884c681ff 0x47407886310939 0xec0f0410d827e 0x27c01980408223) (w 0x21407440338122 0x132a020c0650882 0x3fc192400d801a 0x12a40e7844e80cb)) (q (w 0x195a042c689067e 0x195415440e982c2 0x2b40b080e9028e 0x3a60868119023a) (w 0x2dc2a685f701a5 0x2de1ad8359015a 0x1012036c1a500d9 0xf741c0805301c6)))) (q (q (q (w 0xf7a071c3b701a7 0x1741a280e7040e 0x103c03580690152 0xc4c02980d306f2) (w 0x6dc05e8257061a 0x38c24685830326 0x58c11a832680a7 0x1a6345847880bb)) (q (w 0x49c20280b90685 0x6c0518257005a 0xc4c18c820902e2 0x149c1bd830d062a) (w 0x15e41c184110a7e 0x14b4014402d80c2 0x26c0de81c1030e 0x15e41c18527005a))) (q (q (w 0x82c0ae809f0886 0xc5410984c700c2 0x752016c2090a1e 0x95417c8341054a) (w 0x804024824104a6 0xe841e984030006 0x53405e80dd06d6 0x10441db85d90bb6)) (q (w 0x15e41c183810a7e 0x18418683130632 0x2f43564003831a 0xd042ec85db0176) (w 0xe0c1c08411076e 0x1ae0c6830d0632 0xbc0a280c50099 0x8d417b806b09f2))))) (q (q (q (w 0xc221816304b6 0x824105850f02f2 0x63410984c700c2 0x45418a802d0926) (w 0x45c1c983a680d7 0xdc05e812102a2 0x13e42bc85d90bb6 0xec41d58371076e)) (q (w 0xc34189831900d6 0xc54016849300c2 0x7a40e883ca80d7 0x13414383690016) (w 0x94c12a8013052a 0x90402e82350492 0x83c221814b0092 0x84401b820d0072))) (q (q (w 0x13e42bc85d9005e 0xdc41f083b70a22 0x5dc1d883ab0a4e 0x131c030820b00d6) (w 0x634104850f0426 0x2e18a802d0926 0x149c0bc800302ed 0x25c22185790706)) (w 0x14c0c6801b0016 0x84c263802d0926 0xe18a820900c2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,136354341593271),(1,8486065273893433073696),(2,1008928924963889216),(3,12953509985),(4,747746613439941906456316837930),(6,8855446079355061403737),(7,100615582834774),(8,37783101309056310873382944),(10,34155991763778153507848224),(14,1139516820207960209),(15,15973728400),(16,777501306705948881646967545882),(17,76171514204269011489185942),(18,869293695672983697),(19,279803768429039432424491483185),(20,1035929081647349937),(21,139103993389278),(24,76473782561672416254722225),(25,1121518365959446679),(29,15034212505),(30,16711950551),(32,123158188458017),(33,132506923548859),(34,126458468679770),(36,1558296054712647739),(39,16309248117),(42,16980467937),(44,133606435250349),(45,12885172249),(47,9187568552321285021865),(49,1126021967331672220),(50,1121530462734844055),(51,9187573055923462799541),(52,712762),(54,72844901926270957870391448),(55,1121529364297031849),(56,139104932995265),(57,436899197539819542),(62,85772108693537),(63,130304208887976),(64,9335133471322756522128),(65,9298280515572252205216),(66,86447125308480038395576352),(67,76471679376112044857458838),(69,869295344739156113),(71,1139516820879220896),(72,15033966775),(79,1121520015226888345),(82,137454054760634),(85,10551929455767185498137),(88,15089729417609763717145),(90,15973802166),(91,5111783781664520795213382641057959),(97,1089997566144602262),(100,72544183090852946040463403),(101,9298280542513844240600),(102,1288061931168702478),(107,1121528813870252205),(111,16644980950),(112,14899937366),(114,91282754872004460325158926),(116,9298280512273448853676),(117,76170628539850698779402289),(118,1884281),(119,1292601816491900957),(120,1982567),(121,216193674982375441),(123,1826969),(130,16779141306),(131,9664471073),(132,133056343834720),(134,102816619585687),(136,15034212503),(137,5111768931523496903680929656176736),(147,1414199006430904349),(148,37781330205425513064038426),(152,103916131229862),(153,4169432579003291844622),(156,136354073329754),(158,1761303),(166,11806208973589042167833),(175,73148498426729669506531496),(178,10469777441),(183,10201341985),(200,106115020071065),(208,1135035761441079339),(213,9335178535359059763357),(214,1139539913106366621),(227,220457719136328),(231,117657408552975),(235,623997044472097268397136863376),(248,1135026965348057115),(261,15436791990),(265,4612122917624860860448),(267,1121520017173307542),(272,106114483200145),(275,1008923974476701785),(285,1117021362931564587),(300,1121530463808970936),(306,9261351020068693541037),(310,14698602646),(322,123709554950289),(327,137454927306938),(340,623997044361407791257462661287),(345,1121523315305275561),(346,963872585039691799),(349,16242229462),(358,616559428347343398083389521968),(362,16644964583),(371,4612203982417885093917),(373,86443804561210570940039183),(376,131956831314032),(387,869298094457921712),(397,14757935753601934344246),(412,1892534),(432,1925339),(440,3514655),(443,3449113),(448,3383583),(452,9187573042176412975271),(459,16779108574),(461,3481903),(469,3383611),(473,37783101309053561691414554),(480,11585118278274758623261),(484,137455128600798),(485,224306009833544),(490,1085473625149415592),(494,3383643),(496,3514715),(509,1135030266030686301),(510,189172077218152462),(511,3579064711049474424854),(515,8855306451275012636816),(520,3416445),(563,117660630564928),(565,1080992565912535083),(568,1080966174814453809),(569,8855274910682846732315),(570,16644751542),(598,1753270),(602,869293696008650897),(632,1008885488952279089),(633,2629919),(637,708176663915671775896394014742),(638,1008908577555570715),(643,136355549880487),(647,16644882646),(648,1288079525166710798),(654,103915929870504),(659,3416379),(661,3099395317540793450536),(663,138555109851260),(666,136353804664890),(667,9224241334399545000109),(670,139104194642139),(671,3416411),(673,216193674982375438),(675,138005152481459),(678,9224425985283003441333),(680,9224425982534224330924),(688,15503966350),(689,15503909072),(690,15772401851),(694,1035929081647349928),(700,1288077324331466777),(702,16308986039),(704,1292566082363932698),(710,15436488871),(711,1288061931168702486),(712,133606636503227),(714,1761430),(717,1491031),(722,1121527164602876073),(724,1126036812349235381),(728,9187577558973266985127),(730,1121530462130938039),(732,15973753040),(734,15772483815),(743,1121502422705299632),(749,11806479192865622065184),(752,869297544769175725),(754,1900775),(756,136905372803239),(758,1121502422705299616),(763,16712081639),(765,1288077324331458574),(769,16309379294),(770,16779190494),(776,623997044361407791257462669479),(780,1117015867252736089),(783,14899396694),(785,16376553707),(786,76171514199768713148104873),(788,139104194642107),(789,15503909006),(790,1769687),(791,16980582643),(792,1892518),(800,9187564022332975931565),(807,136904298930327),(813,138005421367527),(818,15385638485552504725554),(819,1139547611231748280),(820,1053921481601671183),(821,1121502422369714342),(822,1288079525166710801),(836,1982551),(838,14020088509750865256508),(846,1826902),(850,3579082731498989117472)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2577287,get4 s2577287 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2577287 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x8f2005c5f70941 0x66c041401387c2 0xe5c2c6401b8bda 0x136a016c15d0bc2) (w 0xe18a80450006 0xc2019c0330001 0x163a018c32905f6 0x151c032403781de)) (q (w 0x3d201cc00102ba 0x5d41d7839b01d6 0x1160d0848b09d2 0x95c1a0804f0849) (w 0x10ac20d83b3055e 0x103c07d8019085a 0x5d41d783ab0736 0x13623880c908e6))) (q (q (w 0x13e07a866901c9 0x14e02786650731 0xb342a1822f0569 0x120c20f82af0032) (w 0x26c0268053090a 0x1472026c07b0142 0x11402681c10182 0x11608a80af030e)) (q (w 0x3ca026c2170001 0x17ea02ec41f056a 0x106c21a84550032 0x113405584b680cb) (w 0xdc40328053031e 0x26c02e804f073a 0x17b407e807b0142 0x47a032c09f0b9e)))) (q (q (q (w 0x2bc032812d008a 0x5740a18115028e 0xcc0268001013e 0x108c0818052808b) (w 0xbac07d40658962 0xebc1d8839b06e2 0x14c064847302e6 0x17b2029c07d00ca)) (q (w 0x212032c09b0352 0xe7416383710a7a 0x304018804f02be 0x14c0c385cf01fa) (w 0x454057808100fa 0x51c026809f0286 0x114032815d0066 0x23c05640318002))) (q (q (w 0x76050808b003a 0x13e0e080c1080d 0xc4029c47100b9 0x11400e804f00f6) (w 0x27c0ae8147015e 0x76019804d0002 0x7a40998689039d 0xc6057829503be)) (q (w 0xc601886890961 0x5dc1d883710109 0x3f423981bb030e 0x1ec04d80530062) (w 0x27c08a80af009e 0x8c1b082c5009a 0x7402a81430c06 0x40ae8033028e))))) (q (q (q (q (w 0x1160fa85b88063 0x7600e82c50062 0xf041d882e70025 0xfec25c84cd00ae) (w 0xac1b0860309a2 0x14f4268401388b2 0x5ec0c780570972 0x3d41cc852702ea)) (q (w 0xb1c00984c901a2 0x1472009c00708b2 0x17b40e0808b025a 0x30425a402b82ba) (w 0x57c30181128063 0x12ac03b80170c56 0xdc1d8803506e2 0x2b40d384d1024e))) (q (q (w 0x11640288143022a 0x199c078403788fe 0x2cc06381af098e 0xc40dd8037014e) (w 0x110404c807b028e 0xcc0a1802b013a 0x1c00e800102ba 0x16c407e80128063)) (q (w 0xc4096812f0b9e 0x51c057802b0132 0x5740198143022a 0x1c00e847f0002) (w 0xd413684aa8027 0x116425c80950882 0xe741b880cd0cda 0x1ec00c854301f2)))) (q (q (q (w 0x4c027842709e2 0x2bc00e847f0996 0x40ae8033028e 0x4c40de4013800e) (w 0xf540e0401982a6 0x1b42e740198032 0x16d402580ad0216 0x7600086050a8e)) (q (w 0x7408d80390211 0x51c2a382590032 0x4003815d0cd6 0x30a003c0130c0a) (w 0x4fc08d812f04b2 0x2c014401982ba 0x2e0ae82c90032 0x4b409a82590ad9))) (q (q (w 0x2e0ae800b0b9e 0x181405685e904c9 0x1c000800b02ba 0x180c31240078026) (w 0x1c087800100de 0x2003c0130582 0x1e009800700e2 0x2e02482e90d19)) (q (w 0x149c29f841102ee 0x93c28880610706 0x6613580908027 0x9ac0004007800e) (w 0x2840eb401d8122 0xa040ef402b8036 0x18a400d802b0b6a 0x1c048826b003a)))))) (q (q (q (q (q (w 0x19ac08681468057 0xa34011403182ba 0x21a011c15d0552 0x9ac0868023005a) (w 0xac1ab809102ba 0x8e003801d0062 0x15342a8819b0c21 0x8c29b8565058e)) (q (w 0x574135802b06ae 0x1c00e80310122 0x50c32783888047 0x8c19a811d0a6e) (w 0x24400e815d0062 0x8e160801d800e 0x8c2c8827f0121 0xc400d815d0712))) (q (q (w 0x6e003801d0c82 0x10c014865b0a99 0x2b405b8195060e 0x1904074801b00be) (w 0x1c0ae80710062 0x600c8001003a 0x442003c10108d5 0xcdc082401984d6)) (q (w 0xc5400184808037 0x7617f81aa8007 0x8e155807f0559 0x8e01182fd0c45) (w 0xa4a014c2350509 0x4246402b8586 0x11340f88578805b 0xe00184968063)))) (q (q (q (w 0x123200ac1010029 0x129c250849f0022 0xce31784a28023 0x11a201bc08d0881) (w 0xcd425140398002 0x35c03380ac8087 0x12e00284668093 0x136139803b02dd)) (q (w 0x13e030818d02ed 0x128a009c18d0025 0xbbc25140518666 0x15619884a280a7) (w 0x128a02bc3290945 0x15f4251405d85f6 0x1962d484a280bf 0x37a033c2e50195))) (q (q (w 0xb9415d406b85ca 0x16602c84a280db 0x128a00ec01d0945 0x12425140238046) (w 0x9e0f680268093 0x14a01bc093006d 0x23424d405d80ba 0x59424d406f891a)) (q (w 0x1de083849a80e3 0x14d203ec16f0935 0x13ec24a40218042 0x20616180b480ff) (w 0x20e01585070b79 0x31c16180550045 0x8c1e480828047 0x9ac2de802b00aa))))) (q (q (q (q (w 0xae138804a8047 0x12e03a84f30369 0x10ea03ac58100e9 0x18403a405b80b6) (w 0x1761ac805c80eb 0x3dc1358271046d 0x125c18a849c8107 0x21604182710566)) (q (w 0x9c41ad85a50415 0x84a041c083010a 0xbdc029404d809a 0x104412783590686) (w 0x634034405387ce 0x14138849700a6 0x71a029c2730002 0x89c18d843d0452))) (q (q (w 0x134034408784e6 0x72c1458137010e 0x7a4024800d03d6 0x9dc30c821d0106) (w 0xdc029827904e2 0x93c1398001000a 0x3602b801c800b 0x7609b808101b1)) (q (w 0xbc007805b00e9 0x63418980010c3e 0xcdc1958499094e 0x364161828f06b2) (w 0x742348001091a 0x35200ec479019e 0x7600e80d900b2 0xbc007805b07f9)))) (q (q (q (w 0x18ac2ca80af002e 0xc4c24b80010c62 0xbe1898496801f 0x7402f80cf001d) (w 0x854118803e801f 0x3c05a401d8436 0xc5c234400f858e 0x3c24e803780be)) (q (w 0x136188849c8093 0x1260248053801e 0x12602482c501b1 0x36202bc28f01b1) (w 0x72021c0550086 0xdc02b401d84e2 0x3c24e80530086 0x98c031400f8092))) (q (q (w 0x7403e40378486 0x8c410a401d8002 0x92021c01d04e2 0x1c400e81910442) (w 0x7602180770086 0x74316823100dd 0x125a00ec01d00b6 0x126c21d8271044a)) (q (w 0x9c4035402584d6 0x2cc00c81468087 0x9c428781ad015a 0x62c004400d801a) (w 0x14d4010823b0366 0x9c409b814b001a 0x73405f852a8013 0x12c02381b90316))))))) (q (q (q (q (q (w 0xe6c1db814d0012 0x934125852706ee 0x118c1ff852f0492 0xe0c1c283870702) (w 0x1cc03082130d4a 0x14d418a802b00fe 0x94138830d0272 0x1a7401a80430002)) (q (w 0x126c137804300be 0x9c423a80010082 0xba004c43b04d6 0xd64032400d84e2) (w 0x17400440198012 0x6e405883ca8043 0x35c274802703da 0x7a40ec824b029a))) (q (q (w 0xe041ff86a5076e 0x1401881f10916 0x36c01a8009004a 0x84001849b0932) (w 0x9c40158019015a 0x2400680850d3a 0x9bc006805f04d6 0x52002c69d0b36)) (q (w 0x16c0024009852a 0x3600084ac800b 0x1621d800504e2 0x134200ac4fd0971) (w 0x1200ac0150252 0x3c15640058076 0x161358004801f 0x1e07d800701f1)))) (q (q (q (w 0x140ef81f7003d 0x8616a82bf0033 0xf74208800b009d 0x6341db83b90756) (w 0x6616080188017 0x86252802101d9 0xfa012c0510149 0x1410d82150466)) (q (w 0xae0028560804f 0xc601c830f0949 0x401880270019 0x3600280e08003) (w 0xda00fc005003d 0x7424b4005800a 0xcac162800e803b 0xc6000848c804f))) (q (q (w 0x1262005c00b0bb5 0x4e24684a70026 0x12ec26d824f0015 0x6c17883110202) (w 0x2c18884c68017 0x2e23c8031004e 0x2c007c055001d 0x4c24d400b858a)) (q (w 0x2c000802b002e 0x3c23c801b004e 0x8bc033400b858a 0x2c013802100da) (w 0xba007c2c5001e 0x2c009c021007a 0x2e005800f0046 0x2c007c00100dd))))) (q (q (q (q (w 0x6e022801e8017 0x42005c2c50016 0x14424d8479000a 0x16026800b0002) (w 0x13400fc0330041 0x5400080108047 0x404011849f01a2 0x2c002803108f2)) (q (w 0x4f403c40058942 0x5c003839d06e2 0x125c318802b015e 0x2c00280310626) (w 0x4424d4005803e 0x2c23c80050002 0x12003c013000b 0x82005c007004a))) (q (q (w 0xcc0018011807a 0x2c0108005000e 0xc163801a8007 0x160078003800a) (w 0x22402d80290841 0x8400080050062 0x17c00c800300f6 0xc4418b800188d2)) (q (w 0xc6418980008007 0x7a4004802c8003 0x8742b183390bca 0x126c001800d093a) (w 0x125c00e80190942 0x84970022 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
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
  intro h23 h59 h61 h67 h69 h73 h79 h95 h97 h99 h101 h103 h105 h106 h113 h128
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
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
  have u15 := (R u97 (R Z3968 u79 79) 97)
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have good : Claims4 f s2577287 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z2077,Z3832,(R u1 Z9 1)⟩,⟨(R u15 Z781 15),Z2479,Z4059,(R u15 Z781 15)⟩,⟨(R u23 Z1191 23),Z3004,(R u23 Z1191 23),(R u23 Z1191 23)⟩,⟨(R Z1496 u95 95),Z3460,(R Z1496 u95 95),(R Z1496 u95 95)⟩⟩,⟨⟨Z353,Z2228,(R u97 Z3905 97),Z353⟩,⟨Z823,(R (R Z2697 u100 100) u114 114),(R u97 Z4096 97),Z823⟩,⟨(R u18 Z1290 18),(R (R Z3118 u123 123) u128 128),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z1538,Z3553,Z1538,Z1538⟩⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u79 79),(R (R Z2302 u47 47) u61 61),Z3931,(R (R (R Z560 u67 67) u73 73) u79 79)⟩,⟨(R u82 Z997 82),(R u127 (R u103 Z2840 103) 127),Z4130,(R u82 Z997 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z3199 u61 61) u64 64),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R (R Z1657 u95 95) u128 128),Z3620,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩,⟨⟨(R u15 Z634 15),Z2359,Z3958,(R u15 Z634 15)⟩,⟨(R u18 Z1083 18),(R Z2910 u128 128),Z4160,(R u18 Z1083 18)⟩,⟨Z1429,Z3318,Z1429,Z1429⟩,⟨(R u103 (R (R Z2006 u99 99) u101 101) 103),Z3739,(R u103 (R (R Z2006 u99 99) u101 101) 103),(R u103 (R (R Z2006 u99 99) u101 101) 103)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2170,Z3861,(R u1 Z100 1)⟩,⟨(R u15 Z785 15),(R (R (R Z2512 u17 17) u33 33) u50 50),Z4063,(R u15 Z785 15)⟩,⟨Z1222,(R u63 (R u59 Z3019 59) 63),Z1222,Z1222⟩,⟨Z1501,Z3465,Z1501,Z1501⟩⟩,⟨⟨(R u1 Z414 1),Z2236,Z3912,(R u1 Z414 1)⟩,⟨(R u82 Z907 82),(R (R Z2724 u55 55) u61 61),Z4114,(R u82 Z907 82)⟩,⟨(R u18 Z1303 18),(R u127 Z3151 127),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z1542,Z3586,Z1542,Z1542⟩⟩,⟨⟨Z596,Z2329,Z3937,Z596⟩,⟨(R u82 Z1009 82),Z2859,Z4136,(R u82 Z1009 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3221,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R (R Z1769 u33 33) u39 39),Z3639,(R (R Z1769 u33 33) u39 39),(R (R Z1769 u33 33) u39 39)⟩⟩,⟨⟨Z694,(R u127 Z2411 127),(R u97 Z4037 97),Z694⟩,⟨(R u82 Z1103 82),Z2922,Z4164,(R u82 Z1103 82)⟩,⟨Z1437,Z3327,Z1437,Z1437⟩,⟨Z2011,Z3761,Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u59 Z2190 59),Z3874,(R u1 Z205 1)⟩,⟨Z795,(R (R Z2642 u113 113) u123 123),Z4070,Z795⟩,⟨Z1228,(R u63 (R u59 Z3029 59) 63),Z1228,Z1228⟩,⟨Z1513,Z3496,Z1513,Z1513⟩⟩,⟨⟨(R u15 Z513 15),Z2256,Z3916,(R u15 Z513 15)⟩,⟨(R Z941 u17 17),Z2781,Z4120,(R Z941 u17 17)⟩,⟨(R u82 Z1325 82),(R u127 Z3161 127),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z1606,Z3595,Z1606,Z1606⟩⟩,⟨⟨(R u15 Z621 15),Z2333,Z3945,(R u15 Z621 15)⟩,⟨(R u23 Z1038 23),(R (R Z2884 u55 55) u64 64),Z4140,(R u23 Z1038 23)⟩,⟨Z1418,(R Z3226 u128 128),Z1418,Z1418⟩,⟨Z1824,Z3661,Z1824,Z1824⟩⟩,⟨⟨Z712,(R u127 (R u103 Z2425 103) 127),Z4046,Z712⟩,⟨(R u82 Z1120 82),(R (R Z2960 u113 113) u123 123),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1447,Z3337,Z1447,Z1447⟩,⟨(R Z2034 u39 39),Z3774,(R Z2034 u39 39),(R Z2034 u39 39)⟩⟩⟩,⟨⟨⟨(R u23 (R u15 Z308 15) 23),(R (R Z2221 u99 99) u123 123),Z3895,(R u23 (R u15 Z308 15) 23)⟩,⟨Z817,Z2680,(R u97 Z4084 97),Z817⟩,⟨Z1262,(R u63 (R u59 Z3037 59) 63),Z1262,Z1262⟩,⟨Z1529,Z3538,Z1529,Z1529⟩⟩,⟨⟨(R u15 Z530 15),Z2276,Z3925,(R u15 Z530 15)⟩,⟨(R u18 Z971 18),(R (R Z2804 u102 102) u114 114),Z4124,(R u18 Z971 18)⟩,⟨(R u59 Z1350 59),(R u127 Z3165 127),(R u59 Z1350 59),(R u59 Z1350 59)⟩,⟨(R (R Z1631 u31 31) u64 64),Z3615,(R (R Z1631 u31 31) u64 64),(R (R Z1631 u31 31) u64 64)⟩⟩,⟨⟨(R u15 Z630 15),Z2341,Z3952,(R u15 Z630 15)⟩,⟨(R (R (R Z1075 u69 69) u81 81) u87 87),Z2904,Z4156,(R (R (R Z1075 u69 69) u81 81) u87 87)⟩,⟨Z1425,(R u127 Z3255 127),Z1425,Z1425⟩,⟨(R u34 Z1916 34),Z3703,(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩,⟨⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R (R Z2459 u47 47) u64 64),(R u97 Z4052 97),(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),(R Z2989 u50 50),(R (R (R u23 Z1154 23) u31 31) u55 55),(R (R (R u23 Z1154 23) u31 31) u55 55)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3451,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2057,Z3827,Z2057,Z2057⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z2088 u33 33),Z3849,(R u1 Z12 1)⟩,⟨(R u15 Z782 15),(R Z2485 u128 128),Z4060,(R u15 Z782 15)⟩,⟨(R u23 Z1192 23),(R (R Z3015 u106 106) u114 114),(R u23 Z1192 23),(R u23 Z1192 23)⟩,⟨(R Z1497 u95 95),Z3462,(R Z1497 u95 95),(R Z1497 u95 95)⟩⟩,⟨⟨Z387,Z2229,Z3907,Z387⟩,⟨(R Z825 u79 79),(R (R Z2699 u100 100) u114 114),(R u97 Z4098 97),(R Z825 u79 79)⟩,⟨(R u18 Z1293 18),(R (R Z3119 u123 123) u128 128),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z1539,Z3555,Z1539,Z1539⟩⟩,⟨⟨Z565,(R (R Z2323 u101 101) u105 105),Z3934,Z565⟩,⟨(R u82 Z998 82),(R u127 Z2843 127),Z4131,(R u82 Z998 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z3200 u61 61) u64 64),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R Z1658 u128 128),Z3632,(R Z1658 u128 128),(R Z1658 u128 128)⟩⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u79 79),Z2365,Z3959,(R (R (R Z665 u69 69) u73 73) u79 79)⟩,⟨(R u18 Z1087 18),(R Z2911 u128 128),Z4161,(R u18 Z1087 18)⟩,⟨Z1430,Z3321,Z1430,Z1430⟩,⟨(R u103 (R (R Z2007 u99 99) u101 101) 103),Z3756,(R u103 (R (R Z2007 u99 99) u101 101) 103),(R u103 (R (R Z2007 u99 99) u101 101) 103)⟩⟩⟩,⟨⟨⟨Z141,(R u59 Z2173 59),Z3866,Z141⟩,⟨(R u15 Z786 15),Z2594,Z4064,(R u15 Z786 15)⟩,⟨Z1223,(R u63 (R u59 Z3023 59) 63),Z1223,Z1223⟩,⟨Z1502,Z3467,Z1502,Z1502⟩⟩,⟨⟨(R u1 Z426 1),Z2241,Z3913,(R u1 Z426 1)⟩,⟨(R u82 Z910 82),(R (R Z2747 u101 101) u113 113),Z4115,(R u82 Z910 82)⟩,⟨(R u82 Z1316 82),(R u127 Z3152 127),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1545,Z3589,Z1545,Z1545⟩⟩,⟨⟨Z598,Z2330,Z3938,Z598⟩,⟨(R u82 Z1011 82),(R (R Z2880 u55 55) u64 64),Z4137,(R u82 Z1011 82)⟩,⟨Z1394,Z3222,Z1394,Z1394⟩,⟨(R u34 Z1810 34),Z3641,(R u34 Z1810 34),(R u34 Z1810 34)⟩⟩,⟨⟨Z695,(R u127 (R u103 Z2416 103) 127),Z4039,Z695⟩,⟨(R u82 Z1109 82),(R u59 Z2928 59),Z4165,(R u82 Z1109 82)⟩,⟨Z1438,Z3328,Z1438,Z1438⟩,⟨Z2025,Z3762,Z2025,Z2025⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z2192 u47 47),Z3875,(R u1 Z207 1)⟩,⟨Z796,(R (R (R Z2646 u99 99) u113 113) u123 123),Z4073,Z796⟩,⟨(R Z1231 u87 87),(R u63 (R u59 Z3030 59) 63),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z1516,Z3498,Z1516,Z1516⟩⟩,⟨⟨(R u15 Z517 15),Z2259,Z3917,(R u15 Z517 15)⟩,⟨Z952,Z2788,Z4121,Z952⟩,⟨(R u82 Z1329 82),(R u127 Z3162 127),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z1617,Z3596,Z1617,Z1617⟩⟩,⟨⟨(R u15 Z622 15),Z2335,(R u97 Z3948 97),(R u15 Z622 15)⟩,⟨Z1058,Z2892,Z4153,Z1058⟩,⟨Z1421,(R Z3227 u128 128),Z1421,Z1421⟩,⟨(R (R Z1874 u33 33) u39 39),Z3670,(R (R Z1874 u33 33) u39 39),(R (R Z1874 u33 33) u39 39)⟩⟩,⟨⟨(R u15 Z735 15),Z2435,Z4047,(R u15 Z735 15)⟩,⟨Z1126,(R (R (R Z2962 u105 105) u113 113) u123 123),Z1126,Z1126⟩,⟨(R Z1468 u31 31),Z3339,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u103 Z2045 103),Z3801,(R u103 Z2045 103),(R u103 Z2045 103)⟩⟩⟩,⟨⟨⟨(R u23 (R u15 Z314 15) 23),(R (R (R Z2222 u99 99) u105 105) u123 123),Z3896,(R u23 (R u15 Z314 15) 23)⟩,⟨Z819,Z2682,(R u97 Z4086 97),Z819⟩,⟨Z1265,(R u59 Z3042 59),Z1265,Z1265⟩,⟨Z1530,Z3540,Z1530,Z1530⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z2297 u47 47) u61 61),(R u97 Z3927 97),(R u15 Z531 15)⟩,⟨(R u18 Z972 18),(R (R Z2805 u102 102) u114 114),Z4127,(R u18 Z972 18)⟩,⟨Z1370,(R u127 Z3166 127),Z1370,Z1370⟩,⟨(R (R Z1654 u95 95) u128 128),Z3617,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨(R u15 Z631 15),Z2343,Z3955,(R u15 Z631 15)⟩,⟨Z1076,(R Z2906 u128 128),Z4157,Z1076⟩,⟨Z1426,(R u127 Z3260 127),Z1426,Z1426⟩,⟨(R u34 Z1918 34),Z3716,(R u34 Z1918 34),(R u34 Z1918 34)⟩⟩,⟨⟨Z777,(R (R Z2460 u47 47) u64 64),Z4054,Z777⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),Z2992,(R (R (R u23 Z1155 23) u31 31) u55 55),(R (R (R u23 Z1155 23) u31 31) u55 55)⟩,⟨(R (R Z1473 u31 31) u61 61),Z3452,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R (R Z2063 u100 100) u102 102),Z3829,(R (R Z2063 u100 100) u102 102),(R (R Z2063 u100 100) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u34 Z2126 34),Z3854,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u15 Z783 15),(R Z2486 u128 128),Z4061,(R u15 Z783 15)⟩,⟨Z1197,(R (R Z3016 u106 106) u114 114),Z1197,Z1197⟩,⟨(R Z1499 u95 95),Z3463,(R Z1499 u95 95),(R Z1499 u95 95)⟩⟩,⟨⟨Z399,Z2230,Z3908,Z399⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2710,(R u97 Z4100 97),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u18 Z1297 18),(R (R Z3120 u123 123) u128 128),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z1540,Z3561,Z1540,Z1540⟩⟩,⟨⟨Z569,(R (R Z2327 u101 101) u105 105),Z3935,Z569⟩,⟨(R u82 Z999 82),(R u127 (R u103 Z2846 103) 127),Z4132,(R u82 Z999 82)⟩,⟨(R Z1391 u123 123),(R (R Z3201 u61 61) u64 64),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u34 Z1723 34),Z3633,(R u34 Z1723 34),(R u34 Z1723 34)⟩⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u79 79),(R (R Z2377 u102 102) u106 106),Z3960,(R (R (R Z666 u69 69) u73 73) u79 79)⟩,⟨(R u18 Z1094 18),Z2912,Z4162,(R u18 Z1094 18)⟩,⟨Z1432,Z3323,Z1432,Z1432⟩,⟨(R u103 (R Z2008 u101 101) 103),Z3758,(R u103 (R Z2008 u101 101) 103),(R u103 (R Z2008 u101 101) 103)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R u59 Z2180 59),Z3868,(R u1 Z195 1)⟩,⟨(R u15 Z787 15),Z2627,(R u97 Z4066 97),(R u15 Z787 15)⟩,⟨Z1225,(R u63 (R u59 Z3024 59) 63),Z1225,Z1225⟩,⟨Z1504,Z3488,Z1504,Z1504⟩⟩,⟨⟨Z460,Z2242,Z3914,Z460⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2752 u101 101) u113 113),Z4118,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1319 82),(R u127 Z3153 127),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1546,Z3591,Z1546,Z1546⟩⟩,⟨⟨Z616,Z2331,Z3939,Z616⟩,⟨Z1021,(R (R Z2881 u55 55) u64 64),Z4138,Z1021⟩,⟨Z1406,(R Z3224 u128 128),Z1406,Z1406⟩,⟨(R u34 Z1812 34),Z3651,(R u34 Z1812 34),(R u34 Z1812 34)⟩⟩,⟨⟨Z701,(R u127 Z2420 127),Z4044,Z701⟩,⟨(R u82 Z1113 82),Z2945,Z4166,(R u82 Z1113 82)⟩,⟨Z1439,Z3331,Z1439,Z1439⟩,⟨Z2028,Z3763,Z2028,Z2028⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),(R (R (R Z2217 u99 99) u105 105) u123 123),Z3879,(R Z270 u2 2)⟩,⟨Z815,Z2647,Z4077,Z815⟩,⟨Z1235,(R u63 (R u59 Z3035 59) 63),Z1235,Z1235⟩,⟨Z1527,Z3500,Z1527,Z1527⟩⟩,⟨⟨(R u15 Z519 15),Z2268,Z3918,(R u15 Z519 15)⟩,⟨(R (R (R Z964 u67 67) u81 81) u87 87),Z2794,Z4122,(R (R (R Z964 u67 67) u81 81) u87 87)⟩,⟨(R u82 Z1332 82),(R u127 Z3163 127),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R (R Z1629 u31 31) u64 64),Z3613,(R (R Z1629 u31 31) u64 64),(R (R Z1629 u31 31) u64 64)⟩⟩,⟨⟨Z625,Z2337,Z3950,Z625⟩,⟨(R (R (R Z1070 u69 69) u81 81) u87 87),Z2897,Z4154,(R (R (R Z1070 u69 69) u81 81) u87 87)⟩,⟨Z1423,(R Z3229 u128 128),Z1423,Z1423⟩,⟨(R (R Z1875 u33 33) u39 39),Z3690,(R (R Z1875 u33 33) u39 39),(R (R Z1875 u33 33) u39 39)⟩⟩,⟨⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z2446,Z4048,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),(R (R (R Z2964 u105 105) u113 113) u123 123),(R (R (R u23 Z1151 23) u31 31) u55 55),(R (R (R u23 Z1151 23) u31 31) u55 55)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3375,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u103 Z2046 103),Z3823,(R u103 Z2046 103),(R u103 Z2046 103)⟩⟩⟩,⟨⟨⟨(R u23 (R u15 Z317 15) 23),Z2223,Z3901,(R u23 (R u15 Z317 15) 23)⟩,⟨Z820,Z2691,(R u97 Z4092 97),Z820⟩,⟨Z1274,Z3071,Z1274,Z1274⟩,⟨Z1534,Z3542,Z1534,Z1534⟩⟩,⟨⟨Z548,(R (R Z2299 u47 47) u61 61),Z3929,Z548⟩,⟨(R u18 Z981 18),(R u127 Z2834 127),Z4128,(R u18 Z981 18)⟩,⟨Z1375,Z3177,Z1375,Z1375⟩,⟨(R (R Z1655 u95 95) u128 128),Z3618,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨(R u15 Z632 15),Z2345,Z3956,(R u15 Z632 15)⟩,⟨(R u18 Z1077 18),(R Z2907 u128 128),Z4158,(R u18 Z1077 18)⟩,⟨Z1427,(R (R u127 (R (R Z3263 u95 95) u123 123) 127) u128 128),Z1427,Z1427⟩,⟨(R u34 Z1924 34),Z3733,(R u34 Z1924 34),(R u34 Z1924 34)⟩⟩,⟨⟨(R u15 Z778 15),(R Z2461 u64 64),Z4055,(R u15 Z778 15)⟩,⟨Z1182,Z2995,Z1182,Z1182⟩,⟨Z1480,Z3456,Z1480,Z1480⟩,⟨Z2065,Z3830,Z2065,Z2065⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u34 Z2137 34),Z3855,(R u1 Z99 1)⟩,⟨(R u15 Z784 15),(R Z2487 u128 128),Z4062,(R u15 Z784 15)⟩,⟨Z1200,(R (R Z3017 u106 106) u114 114),Z1200,Z1200⟩,⟨Z1500,Z3464,Z1500,Z1500⟩⟩,⟨⟨(R u1 Z408 1),Z2233,Z3909,(R u1 Z408 1)⟩,⟨(R u82 Z906 82),(R (R Z2722 u55 55) u61 61),(R u97 Z4102 97),(R u82 Z906 82)⟩,⟨(R u18 Z1299 18),(R (R Z3122 u123 123) u128 128),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z1541,Z3582,Z1541,Z1541⟩⟩,⟨⟨Z590,(R (R Z2328 u101 101) u105 105),Z3936,Z590⟩,⟨(R u82 Z1000 82),(R u127 (R u103 Z2849 103) 127),Z4135,(R u82 Z1000 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3210,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3637,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨Z693,(R (R Z2381 u102 102) u106 106),Z4035,Z693⟩,⟨(R u18 Z1095 18),(R u59 Z2915 59),Z4163,(R u18 Z1095 18)⟩,⟨Z1433,Z3325,Z1433,Z1433⟩,⟨(R u103 (R (R Z2010 u99 99) u101 101) 103),Z3759,(R u103 (R (R Z2010 u99 99) u101 101) 103),(R u103 (R (R Z2010 u99 99) u101 101) 103)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R u59 Z2186 59),Z3873,(R u1 Z200 1)⟩,⟨Z792,(R (R (R Z2641 u99 99) u113 113) u123 123),Z4068,Z792⟩,⟨Z1226,(R u63 (R u59 Z3025 59) 63),Z1226,Z1226⟩,⟨Z1510,Z3489,Z1510,Z1510⟩⟩,⟨⟨Z512,Z2255,Z3915,Z512⟩,⟨Z917,Z2755,Z4119,Z917⟩,⟨(R u82 Z1323 82),(R u127 Z3154 127),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z1551,Z3594,Z1551,Z1551⟩⟩,⟨⟨Z618,Z2332,Z3944,Z618⟩,⟨Z1023,(R (R Z2883 u55 55) u64 64),Z4139,Z1023⟩,⟨Z1411,(R Z3225 u128 128),Z1411,Z1411⟩,⟨(R u34 Z1813 34),Z3653,(R u34 Z1813 34),(R u34 Z1813 34)⟩⟩,⟨⟨Z707,(R u127 (R u103 Z2422 103) 127),Z4045,Z707⟩,⟨(R u82 Z1115 82),(R (R (R Z2959 u105 105) u113 113) u123 123),Z4167,(R u82 Z1115 82)⟩,⟨Z1440,Z3335,Z1440,Z1440⟩,⟨Z2031,Z3764,Z2031,Z2031⟩⟩⟩,⟨⟨⟨Z300,(R (R Z2219 u105 105) u123 123),Z3881,Z300⟩,⟨Z816,Z2678,(R u97 Z4082 97),Z816⟩,⟨(R Z1259 u17 17),(R u63 (R u59 Z3036 59) 63),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z1528,Z3536,Z1528,Z1528⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z2271 u100 100) u106 106),Z3924,(R u15 Z525 15)⟩,⟨(R (R (R Z966 u67 67) u81 81) u87 87),(R (R Z2802 u102 102) u114 114),Z4123,(R (R (R Z966 u67 67) u81 81) u87 87)⟩,⟨Z1341,(R u127 Z3164 127),Z1341,Z1341⟩,⟨(R (R Z1630 u31 31) u64 64),Z3614,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩⟩,⟨⟨Z628,Z2339,Z3951,Z628⟩,⟨(R (R (R Z1072 u69 69) u81 81) u87 87),Z2898,Z4155,(R (R (R Z1072 u69 69) u81 81) u87 87)⟩,⟨Z1424,(R u127 Z3254 127),Z1424,Z1424⟩,⟨(R u34 Z1906 34),Z3697,(R u34 Z1906 34),(R u34 Z1906 34)⟩⟩,⟨⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R (R Z2458 u47 47) u64 64),Z4049,(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),Z2965,(R (R (R u23 Z1153 23) u31 31) u55 55),(R (R (R u23 Z1153 23) u31 31) u55 55)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3434,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u103 Z2047 103),Z3826,(R u103 Z2047 103),(R u103 Z2047 103)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z347 u67 67) u69 69) u79 79) u87 87),Z2224,Z3902,(R (R (R (R Z347 u67 67) u69 69) u79 79) u87 87)⟩,⟨Z822,(R (R Z2696 u100 100) u114 114),(R u97 Z4094 97),Z822⟩,⟨(R (R Z1286 u73 73) u81 81),Z3112,(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩,⟨Z1536,Z3543,Z1536,Z1536⟩⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u79 79),(R (R Z2300 u47 47) u61 61),Z3930,(R (R (R Z559 u67 67) u73 73) u79 79)⟩,⟨(R u18 Z982 18),(R u127 Z2837 127),Z4129,(R u18 Z982 18)⟩,⟨Z1381,(R (R Z3198 u61 61) u64 64),Z1381,Z1381⟩,⟨(R (R Z1656 u95 95) u128 128),Z3619,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨(R u15 Z633 15),Z2358,Z3957,(R u15 Z633 15)⟩,⟨(R u18 Z1081 18),(R Z2909 u128 128),Z4159,(R u18 Z1081 18)⟩,⟨Z1428,Z3317,Z1428,Z1428⟩,⟨(R u103 (R (R Z2005 u99 99) u101 101) 103),Z3735,(R u103 (R (R Z2005 u99 99) u101 101) 103),(R u103 (R (R Z2005 u99 99) u101 101) 103)⟩⟩,⟨⟨(R u15 Z779 15),Z2468,Z4056,(R u15 Z779 15)⟩,⟨(R u23 Z1190 23),Z2998,(R u23 Z1190 23),(R u23 Z1190 23)⟩,⟨(R Z1495 u95 95),Z3458,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2076,Z3831,Z2076,Z2076⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
