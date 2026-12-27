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
private def s2577381 : Store4 := (node (node (node (node (node (lf 155655) (lf 4899528713) (lf 3309861) (lf 155655)) (node (lf 1288047087359016974) (lf 53332555817037) (lf 3424633) (lf 1288047087359016974)) (node (lf 12685025453) (lf 1941613) (lf 119859250413626) (lf 12685025453)) (node (lf 66524816023577) (lf 1693419987324829752) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 1179791) (lf 62127843418129) (lf 3277117) (lf 1179791)) (node (lf 53328528777233) (lf 15101321431) (lf 119856431841296) (lf 53328528777233)) (node (lf 132504104607917) (lf 62129454063665) (lf 138551351017536) (lf 132504104607917)) (node (lf 9150418326558640242840) (lf 876603) (lf 9150418326558640242840) (lf 9150418326558640242840))) (node (node (lf 3691192343) (lf 1540279456911474758) (lf 3162451) (lf 3691192343)) (node (lf 12081004712) (lf 1013431976714698912) (lf 128653061865496) (lf 12081004712)) (node (lf 3825639475) (lf 135806129692851) (lf 136353804124246) (lf 3825639475)) (node (lf 68723839311931) (lf 2023647) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 1946378259) (lf 123709622509721) (lf 3342691) (lf 1946378259)) (node (lf 12416589993) (lf 66528037642343) (lf 138548935098396) (lf 12416589993)) (node (lf 1396146674501828630) (lf 16712130803) (lf 133056342933606) (lf 1396146674501828630)) (node (lf 139101174472877) (lf 3457297) (lf 139101174472877) (lf 139101174472877)))) (node (node (node (lf 4764852231) (lf 7315529805) (lf 3440943) (lf 4764852231)) (node (lf 157231907782670) (lf 53332555767837) (lf 3187075) (lf 157231907782670)) (node (lf 1360113478563840014) (lf 139104127639725) (lf 131953878499386) (lf 1360113478563840014)) (node (lf 106115288719529) (lf 1121531563521933496) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 97317584773263) (lf 16175079633) (lf 3473729) (lf 97317584773263)) (node (lf 106113677893785) (lf 1827031) (lf 131951059927056) (lf 106113677893785)) (node (lf 132503030800529) (lf 1657386792259289136) (lf 1884262) (lf 132503030800529)) (node (lf 3959840795) (lf 8389369917) (lf 3959840795) (lf 3959840795))) (node (node (lf 5838659603) (lf 1108007568621101206) (lf 3424599) (lf 5838659603)) (node (lf 10847144912192706764806) (lf 57731273252903) (lf 100066027552796) (lf 10847144912192706764806)) (node (lf 4094107701) (lf 16376553650) (lf 128657491050586) (lf 4094107701)) (node (lf 95509714816837451367415836) (lf 3187075) (lf 95509714816837451367415836) (lf 95509714816837451367415836))) (node (node (lf 6107127827) (lf 6241869907) (lf 3342697) (lf 6107127827)) (node (lf 7181131819) (lf 136905372803303) (lf 117659958689846) (lf 7181131819)) (node (lf 135802102669491) (lf 16577880295) (lf 133056611369066) (lf 135802102669491)) (node (lf 1441187618913452064) (lf 3522841) (lf 1441187618913452064) (lf 1441187618913452064)))) (node (node (node (lf 9740205152083120300038) (lf 14899871886) (lf 3309875) (lf 9740205152083120300038)) (node (lf 4362346525) (lf 105181121517887267174711324) (lf 3383707) (lf 4362346525)) (node (lf 166029074677774) (lf 138554573168812) (lf 1572928) (lf 166029074677774)) (node (lf 136901614297241) (lf 1024115) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 5570207763) (lf 50033618231379) (lf 3178821) (lf 5570207763)) (node (lf 123708011454617) (lf 1585320401323098144) (lf 85772107743256) (lf 123708011454617)) (node (lf 1466419) (lf 132507057660081) (lf 2031736) (lf 1466419)) (node (lf 103366643826858) (lf 139104664527037) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 12215058583) (lf 53332287348809) (lf 3318163) (lf 12215058583)) (node (lf 1384489) (lf 131407277777063) (lf 117658213859356) (lf 1384489)) (node (lf 16443154611) (lf 13724936101522781667380) (lf 138553095848026) (lf 16443154611)) (node (lf 139101174472891) (lf 3326211) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 120409073885339) (lf 122610379350171) (lf 3457393) (lf 120409073885339)) (node (lf 15704998059) (lf 131957033582760) (lf 128655075131446) (lf 15704998059)) (node (lf 1107986125593821334) (lf 16577781943) (lf 136355548954736) (lf 1107986125593821334)) (node (lf 106115490054320) (lf 3408159) (lf 106115490054320) (lf 106115490054320)))) (node (node (node (lf 1171471) (lf 15973728398) (lf 3473719) (lf 1171471)) (node (lf 6509830169) (lf 139103322218653) (lf 102264245534736) (lf 6509830169)) (node (lf 4362477585) (lf 16040943847) (lf 128655746220096) (lf 4362477585)) (node (lf 106115288604825) (lf 942187) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 5570453523) (lf 6241820755) (lf 3293509) (lf 5570453523)) (node (lf 160532187676712) (lf 123709890961569) (lf 117657945423896) (lf 160532187676712)) (node (lf 133603213615283) (lf 1085498367650955440) (lf 126458199326806) (lf 133603213615283)) (node (lf 1548349) (lf 139104597409980) (lf 1548349) (lf 1548349))) (node (node (lf 84628054252200188107210760) (lf 66526963769429) (lf 3490145) (lf 84628054252200188107210760)) (node (lf 3825541129) (lf 135255501365414) (lf 128653330300956) (lf 3825541129)) (node (lf 9002857885867424759956) (lf 139104933028021) (lf 133055940280416) (lf 9002857885867424759956)) (node (lf 139100906021021) (lf 3514795) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 51131384569883) (lf 14765744282) (lf 3309941) (lf 51131384569883)) (node (lf 4094009357) (lf 15973843179) (lf 138550679928886) (lf 4094009357)) (node (lf 66524816023607) (lf 66528306077753) (lf 138555109113976) (lf 66524816023607)) (node (lf 178126521466952) (lf 3522847) (lf 178126521466952) (lf 178126521466952))))) (node (node (node (node (lf 141838208024582) (lf 7047094345) (lf 3326245) (lf 141838208024582)) (node (lf 157232310468630) (lf 68725987057755) (lf 3449251) (lf 157232310468630)) (node (lf 15906250925) (lf 13429788191944845393964) (lf 123157785346106) (lf 15906250925)) (node (lf 94300641405253634983526424) (lf 136905641238745) (lf 94300641405253634983526424) (lf 94300641405253634983526424))) (node (node (lf 1187857) (lf 62128917192777) (lf 3350935) (lf 1187857)) (node (lf 53330676293661) (lf 1843423) (lf 123154966773776) (lf 53330676293661)) (node (lf 132503030833297) (lf 1657386792527921232) (lf 1753174) (lf 132503030833297)) (node (lf 1531963) (lf 745531) (lf 1531963) (lf 1531963))) (node (node (lf 5838675991) (lf 1540279456911474710) (lf 3277139) (lf 5838675991)) (node (lf 1368103) (lf 1013431976446263456) (lf 133051108442136) (lf 1368103)) (node (lf 4094074931) (lf 16510779635) (lf 138552827412566) (lf 4094074931)) (node (lf 35738221977629) (lf 1958111) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 1946378251) (lf 136904298930329) (lf 3359079) (lf 1946378251)) (node (lf 15637815465) (lf 66528037642313) (lf 102266795671606) (lf 15637815465)) (node (lf 1396146674501730326) (lf 16712130791) (lf 136354877866086) (lf 1396146674501730326)) (node (lf 139101174472861) (lf 3178773) (lf 139101174472861) (lf 139101174472861)))) (node (node (node (lf 4764917767) (lf 7315628109) (lf 3457327) (lf 4764917767)) (node (lf 1318945) (lf 68725987057741) (lf 3219847) (lf 1318945)) (node (lf 166029477363750) (lf 139104396091565) (lf 133053390143546) (lf 166029477363750)) (node (lf 106115288719513) (lf 1121531563521802424) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 114910844690577) (lf 15101206673) (lf 3506497) (lf 114910844690577)) (node (lf 106113677893777) (lf 1843297) (lf 133050571571216) (lf 106113677893777)) (node (lf 132504104607889) (lf 132507192107185) (lf 1917034) (lf 132504104607889)) (node (lf 3959775259) (lf 68727329235005) (lf 3959775259) (lf 3959775259))) (node (node (lf 3691175943) (lf 135254830145686) (lf 3490135) (lf 3691175943)) (node (lf 127005875314855) (lf 1612345848116297766) (lf 102265050841116) (lf 127005875314855)) (node (lf 7852204085) (lf 16510771378) (lf 131956025983066) (lf 7852204085)) (node (lf 106115557187765) (lf 3195139) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 6107127819) (lf 51133398278171) (lf 3309933) (lf 6107127819)) (node (lf 129205167038635) (lf 132506789404841) (lf 119858981978166) (lf 129205167038635)) (node (lf 1107986675685277862) (lf 16577880279) (lf 136355146301546) (lf 1107986675685277862)) (node (lf 1441187618913386528) (lf 3244315) (lf 1441187618913386528) (lf 1441187618913386528)))) (node (node (node (lf 1812062219) (lf 15973613710) (lf 3326259) (lf 1812062219)) (node (lf 6509830173) (lf 139103322218715) (lf 83572547584016) (lf 6509830173)) (node (lf 1450033) (lf 16175194347) (lf 117660629778496) (lf 1450033)) (node (lf 106115288703129) (lf 1024107) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 5570224147) (lf 63227757764691) (lf 3195205) (lf 5570224147)) (node (lf 123708011454609) (lf 1585320401323032608) (lf 100065759117336) (lf 123708011454609)) (node (lf 11289920815357093109778) (lf 1085498367919587536) (lf 2064508) (lf 11289920815357093109778)) (node (lf 103366643826842) (lf 139104664395965) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 14362542231) (lf 66526963769431) (lf 3375457) (lf 14362542231)) (node (lf 3288670247) (lf 135255904026855) (lf 119857237147676) (lf 3288670247)) (node (lf 12685090997) (lf 139104933028083) (lf 126458870415456) (lf 12685090997)) (node (lf 139100906021045) (lf 3350935) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 12483526811) (lf 14899970267) (lf 3482023) (lf 12483526811)) (node (lf 4094009387) (lf 136355080093864) (lf 131953610063926) (lf 4094009387)) (node (lf 1515577) (lf 16577650871) (lf 138554572243056) (lf 1515577)) (node (lf 106115490054304) (lf 3440927) (lf 106115490054304) (lf 106115490054304)))) (node (node (node (lf 139279) (lf 1712209) (lf 3506487) (lf 139279)) (node (lf 4362346513) (lf 123160135155868) (lf 105562780467216) (lf 4362346513)) (node (lf 7583834161) (lf 1958123) (lf 131954281152576) (lf 7583834161)) (node (lf 136902151184553) (lf 942171) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 10182981059645553156114) (lf 5704933397) (lf 3342661) (lf 10182981059645553156114)) (node (lf 1417385) (lf 123709890896033) (lf 119856968712216) (lf 1417385)) (node (lf 133603213631667) (lf 1990771) (lf 128657222615126) (lf 133603213631667)) (node (lf 35738222026805) (lf 139104597278908) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 119307817394327) (lf 66526963769417) (lf 3514795) (lf 119307817394327)) (node (lf 11879653543) (lf 1108016365787996326) (lf 131951865233436) (lf 11879653543)) (node (lf 1499191) (lf 136355885498548) (lf 136354475212896) (lf 1499191)) (node (lf 106115557138589) (lf 3547567) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 121506840682651) (lf 14899962010) (lf 3342709) (lf 121506840682651)) (node (lf 11879686315) (lf 130857723322538) (lf 105565599039546) (lf 11879686315)) (node (lf 66524279136281) (lf 66527500640313) (lf 66524279136281) (lf 66524279136281)) (node (lf 1468229558448218118) (lf 3178789) (lf 1468229558448218118) (lf 1468229558448218118))))) (node (node (node (node (lf 4764803079) (lf 5973286921) (lf 3326247) (lf 4764803079)) (node (lf 157232310468622) (lf 53332555816989) (lf 3506553) (lf 157232310468622)) (node (lf 15906349229) (lf 139104396091627) (lf 126456320278586) (lf 15906349229)) (node (lf 106115288719541) (lf 136905641238713) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 82209907429036952849072140) (lf 53331750363153) (lf 3375425) (lf 82209907429036952849072140)) (node (lf 53328528744465) (lf 14967070935) (lf 126453501706256) (lf 53328528744465)) (node (lf 106114751733905) (lf 1657386792527921200) (lf 1785946) (lf 106114751733905)) (node (lf 4094124075) (lf 2072701) (lf 4094124075) (lf 4094124075))) (node (node (lf 47832447000599) (lf 1540279456911376406) (lf 3342675) (lf 47832447000599)) (node (lf 3691307015) (lf 194621209395299) (lf 136349643374616) (lf 3691307015)) (node (lf 3557187605) (lf 135256306770098) (lf 123159932829786) (lf 3557187605)) (node (lf 35738221912093) (lf 16510730462) (lf 35738221912093) (lf 35738221912093))) (node (node (lf 3959660571) (lf 123159866687640) (lf 3424615) (lf 3959660571)) (node (lf 15637881001) (lf 66528037642281) (lf 105565330604086) (lf 15637881001)) (node (lf 1396146124410372118) (lf 16712130775) (lf 138553901154406) (lf 1396146124410372118)) (node (lf 9298010295745849426076) (lf 3424537) (lf 9298010295745849426076) (lf 9298010295745849426076)))) (node (node (node (lf 4765048839) (lf 6241755149) (lf 3506479) (lf 4765048839)) (node (lf 2214830105) (lf 53332555702301) (lf 3391869) (lf 2214830105)) (node (lf 166029477363726) (lf 131957302050988) (lf 136351925076026) (lf 166029477363726)) (node (lf 136902151184567) (lf 1121531562716496056) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 7674638256168252850316) (lf 16174948497) (lf 3522881) (lf 7674638256168252850316)) (node (lf 123708011454621) (lf 53332555800657) (lf 136349106503696) (lf 123708011454621)) (node (lf 864788446778294416) (lf 132507057856721) (lf 1966192) (lf 864788446778294416)) (node (lf 103916399583387) (lf 14020088509751603462204) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 5838659591) (lf 1777753) (lf 3539287) (lf 5838659591)) (node (lf 12215189671) (lf 1612345848116068390) (lf 105563585773596) (lf 12215189671)) (node (lf 12416622771) (lf 2007157) (lf 133055537627226) (lf 12416622771)) (node (lf 106115557187757) (lf 3227907) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 6107389979) (lf 6241869851) (lf 3285391) (lf 6107389979)) (node (lf 12483657899) (lf 136904835915945) (lf 123157516910646) (lf 12483657899)) (node (lf 1107986675685277846) (lf 16577880247) (lf 138554169589866) (lf 1107986675685277846)) (node (lf 1441187618644951072) (lf 3326235) (lf 1441187618644951072) (lf 1441187618644951072)))) (node (node (node (lf 2885804043) (lf 130856783577230) (lf 3359031) (lf 2885804043)) (node (lf 2214797329) (lf 123709890977949) (lf 85771570872336) (lf 2214797329)) (node (lf 4362477613) (lf 16175194343) (lf 119859653066816) (lf 4362477613)) (node (lf 136902151184565) (lf 1024091) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 3422773267) (lf 63228026216531) (lf 3227973) (lf 3422773267)) (node (lf 1008894837687255184) (lf 1585320401054597152) (lf 102264782405656) (lf 1008894837687255184)) (node (lf 102816619602099) (lf 1085498367919587504) (lf 119861129461846) (lf 102816619602099)) (node (lf 103366643761306) (lf 139104127525053) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 1253401) (lf 53332287348761) (lf 3440993) (lf 1253401)) (node (lf 3825541159) (lf 1108016365787996326) (lf 123155772080156) (lf 3825541159)) (node (lf 16443187381) (lf 136905641320629) (lf 128657893703776) (lf 16443187381)) (node (lf 103916399599773) (lf 3449251) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 14631010459) (lf 122060556427418) (lf 3506545) (lf 14631010459)) (node (lf 7315234859) (lf 136355549880488) (lf 133053121708086) (lf 7315234859)) (node (lf 35737953558581) (lf 9150697582724241866934) (lf 136355683172466) (lf 35737953558581)) (node (lf 106115489988768) (lf 3473695) (lf 106115489988768) (lf 106115489988768)))) (node (node (node (lf 122891) (lf 62128917192781) (lf 3522871) (lf 122891)) (node (lf 6509830161) (lf 138553499295900) (lf 1179664) (lf 6509830161)) (node (lf 7583703057) (lf 1958119) (lf 133053792796736) (lf 7583703057)) (node (lf 136902151184537) (lf 942139) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 10470228117) (lf 7852433429) (lf 3162439) (lf 10470228117)) (node (lf 1482921) (lf 1013431976714764496) (lf 123155503644696) (lf 1482921)) (node (lf 133053122248883) (lf 7852679251) (lf 131955757547606) (lf 133053122248883)) (node (lf 35738222026797) (lf 139104060407996) (lf 35738222026797) (lf 35738222026797))) (node (node (lf 119309428072601) (lf 66526963769369) (lf 3539297) (lf 119309428072601)) (node (lf 12416524455) (lf 135255904018598) (lf 133051376877596) (lf 12416524455)) (node (lf 31339772796967) (lf 138554908754100) (lf 138553498501216) (lf 31339772796967)) (node (lf 139101174472885) (lf 3383707) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 121508719730843) (lf 1810525) (lf 3252619) (lf 121508719730843)) (node (lf 12684992683) (lf 15839617194) (lf 1523770) (lf 12684992683)) (node (lf 66524816023605) (lf 1693419988130267224) (lf 66524816023605) (lf 66524816023605)) (node (lf 5436416071) (lf 3195173) (lf 5436416071) (lf 5436416071))))) (node (node (node (node (lf 2617368583) (lf 6241787981) (lf 3359023) (lf 2617368583)) (node (lf 157232310435854) (lf 68725987057749) (lf 3539321) (lf 157232310435854)) (node (lf 3288653839) (lf 132507057873069) (lf 128655343566906) (lf 3288653839)) (node (lf 101717107974297) (lf 1121531563521933528) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 82209907429036952849072136) (lf 62128917192721) (lf 3440961) (lf 82209907429036952849072136)) (node (lf 88521223381137) (lf 1827035) (lf 128652524994576) (lf 88521223381137)) (node (lf 132504104607913) (lf 1657386792527724592) (lf 1835104) (lf 132504104607913)) (node (lf 4094124059) (lf 8389566557) (lf 4094124059) (lf 4094124059))) (node (node (lf 3691175955) (lf 135254830153943) (lf 3359063) (lf 3691175955)) (node (lf 6912663591) (lf 1892455) (lf 138548666662936) (lf 6912663591)) (node (lf 7852171315) (lf 135256306770098) (lf 126458467762266) (lf 7852171315)) (node (lf 68723839311901) (lf 3162371) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 6107144219) (lf 1794139) (lf 3539303) (lf 6107144219)) (node (lf 1400875) (lf 13282196226605859799080) (lf 1490998) (lf 1400875)) (node (lf 101717107957911) (lf 16712130743) (lf 131957099724906) (lf 101717107957911)) (node (lf 1581121) (lf 3490073) (lf 1581121) (lf 1581121)))) (node (node (node (lf 40133852274697) (lf 15973728464) (lf 3522863) (lf 40133852274697)) (node (lf 2214830097) (lf 68725987057693) (lf 3416479) (lf 2214830097)) (node (lf 166029477330958) (lf 138554371817644) (lf 138550948364346) (lf 166029477330958)) (node (lf 101717107875993) (lf 1121530463204868280) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 3422724115) (lf 131956429430928) (lf 3547567) (lf 3422724115)) (node (lf 106113677861009) (lf 1585320401323098192) (lf 138548129792016) (lf 106113677861009)) (node (lf 1080961228892078224) (lf 132507057856689) (lf 1982578) (lf 1080961228892078224)) (node (lf 102816351084699) (lf 139104664527069) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 5838921751) (lf 53332287348821) (lf 3244381) (lf 5838921751)) (node (lf 15436415143) (lf 1612345298024710182) (lf 1277980) (lf 15436415143)) (node (lf 12685058227) (lf 13724918087124272185396) (lf 136354072559706) (lf 12685058227)) (node (lf 106115557187741) (lf 3293443) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 85232590957988797898440714) (lf 6107586587) (lf 3375473) (lf 85232590957988797898440714)) (node (lf 15704883371) (lf 136905372803241) (lf 126456051843126) (lf 15704883371)) (node (lf 1107986675685179542) (lf 16577781975) (lf 133057014022256) (lf 1107986675685179542)) (node (lf 106115557171377) (lf 3359007) (lf 106115557171377) (lf 106115557171377)))) (node (node (node (lf 95118293082253) (lf 130856783577230) (lf 3424567) (lf 95118293082253)) (node (lf 4362346521) (lf 139103053766813) (lf 100065222246416) (lf 4362346521)) (node (lf 4362477609) (lf 1974511) (lf 123158187999296) (lf 4362477609)) (node (lf 136901614280857) (lf 1024059) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 5570256915) (lf 12470512453668838203410) (lf 3260741) (lf 5570256915)) (node (lf 1008911880453062800) (lf 123710025179297) (lf 1245208) (lf 1008911880453062800)) (node (lf 133602945179827) (lf 1085498367919390896) (lf 123159664394326) (lf 133602945179827)) (node (lf 102816283967642) (lf 139104597410012) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 84628054252200188107210772) (lf 66526426882073) (lf 3473761) (lf 84628054252200188107210772)) (node (lf 3288670217) (lf 130857454854310) (lf 126454307012636) (lf 3288670217)) (node (lf 16443220149) (lf 139104664576181) (lf 131956428636256) (lf 16443220149)) (node (lf 139100906021037) (lf 3482023) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 1286173) (lf 122060556427418) (lf 3539313) (lf 1286173)) (node (lf 4094042157) (lf 131407546245291) (lf 136351656640566) (lf 4094042157)) (node (lf 35737953558569) (lf 2039929) (lf 138554706460786) (lf 35737953558569)) (node (lf 106115221553312) (lf 3490079) (lf 106115221553312) (lf 106115221553312)))) (node (node (node (lf 122887) (lf 53331750395921) (lf 3211577) (lf 122887)) (node (lf 6510092321) (lf 15101321435) (lf 117657408552976) (lf 6510092321)) (node (lf 106114751766673) (lf 1974385) (lf 136352327729216) (lf 106114751766673)) (node (lf 136901614182553) (lf 876635) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 1237015) (lf 1761367) (lf 3211591) (lf 1237015)) (node (lf 1482925) (lf 1013431976714764448) (lf 126454038577176) (lf 1482925)) (node (lf 133053390684339) (lf 64329148424243) (lf 133055269191766) (lf 133053390684339)) (node (lf 35738222026781) (lf 2023663) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 1269787) (lf 136904298930391) (lf 3162467) (lf 1269787)) (node (lf 15637749927) (lf 1908841) (lf 136349911810076) (lf 15637749927)) (node (lf 31339772698647) (lf 138555110105268) (lf 131956831289446) (lf 31339772698647)) (node (lf 106115557073053) (lf 3211529) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 121508719763613) (lf 53332555817045) (lf 3375481) (lf 121508719763613)) (node (lf 15906218155) (lf 15973834922) (lf 117660227125306) (lf 15906218155)) (node (lf 66524816023593) (lf 1693419988130136120) (lf 66524816023593) (lf 66524816023593)) (node (lf 7047028807) (lf 3260709) (lf 7047028807) (lf 7047028807))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x126a2bdc11d0945 0x4322bec11d0236 0x1244231457f8036 0x160624883ee88c7) (w 0x120c2044583884a 0x161624884248813 0x10aa216c3db0859 0x161e1fb81ed07b2)) (q (w 0x109c2c4c4830901 0x163624884068b17 0x11522c7c58108fd 0xad4240c4810906) (w 0x27c15a459186fe 0x1656170837c8b27 0x21c2cbc58108a5 0x166e248847e8b33))) (q (q (w 0x101a2cec49108a5 0x166c20a45858b0a 0x167e06f82f48b37 0x42a1fcc3db07f1) (w 0x39c0da45a1818e 0x101c042810d00be 0x11ba1f7c3dd07de 0x17c0da45a38b1a)) (q (w 0x169e08d81ec8b4b 0x16a62a5828509b5 0x16ae205847307e9 0x29611380a50569) (w 0x16b61cf83a10a01 0xca22d7c06d0109 0x11bc0f682b506f6 0xd7a1bdc42508a6)))) (q (q (q (w 0x16ac04245b182aa 0x3f407f83b88b67 0x16d6182833281fb 0xbe22dbc353068d) (w 0x160c04345b9860a 0x64c06045bb83d6 0x16fe22d84588b7b 0x49c0fb45c18856)) (q (w 0xf561ea84168b87 0x2042e2c5970565 0x171e1ca850e8103 0x1c429245c98a02) (w 0xf4c21d45cb89fa 0x7d22e6c40303f2 0x173e0f083bd0206 0x91a2dec1990b79))) (q (q (w 0xf5c20545d186d6 0xf74203810e8817 0x101e248841487bb 0x10922e9c58b06fd) (w 0xf6420d45d5880e 0x11222ebc3f702c6 0x17661f984498906 0x124422345db848a)) (q (w 0x12461ea83f2888f 0x15021edc3db081d 0x103e28984e902f2 0x13b4274825309ed) (w 0x1236247848c8a27 0x3021ecc3d907ed 0x5e42ad43f781be 0xff2247c4ed0a2e))))) (q (q (q (q (w 0xff605c841f0916 0x100a20fc43103f1 0xf121e9c0b907a6 0xd4c1c5440386da) (w 0x7c407d81b08bbb 0xd541fb45df839a 0x6ca2f0c38b071a 0x163422945e383a2)) (q (w 0x17062e081ea8bcb 0x105a2f3c2a30789 0x38c06044098812 0x4041c5838d02ae) (w 0x78409081f4882f 0x98c1b384168bd3 0x62c05881f303ee 0x17ae2ed8086882f))) (q (q (w 0x16b428383a30a91 0x161e2c380868b5b 0x15120c1c3fd0305 0x21a1fec4d500ce) (w 0x17be08785ed8b56 0x17c60e581350361 0x6821ebc3d708e1 0x7b2238c0bb017e)) (q (w 0x3bc0d845f38232 0x13ac06385468beb 0x39c09881b08bef 0x6ca2fdc1b90bf3) (w 0x4422fec14d02a6 0x12241e345ff8812 0x2e400183fb0c03 0x13a41b6853e87f7)))) (q (q (q (w 0xdcc1b584f48c07 0x16140f546038c06 0xf1c0014585821a 0x166c1c043c78792) (w 0xf0413d43c982c6 0x181e0bd837e8c0b 0xe02304c17903d9 0x6e41dd460b85c2)) (q (w 0x89c194460d869a 0x184618283b68c1f 0x184e28881790a61 0xc3230ac18903e1) (w 0xc041de43318662 0x43230cc1b90c2f 0x122422045a38b46 0xeea30dc4310883))) (q (q (w 0x464254461d83a2 0x120c232461f8236 0xcdc07182f288cb 0x102408546218666) (w 0x188e12b837e8813 0xc9a312c131036d 0x102c08645a38b46 0xc5c114820e8c4f)) (q (w 0x18ae1df82468c53 0x7e400186010861 0xecc0ab835e8c03 0x7cc07081a08c5b) (w 0x33c0b5462f83ea 0x18ce0e681b48c63 0x7ca2e6c5cd0171 0x59231ac1f70202)))))) (q (q (q (q (q (w 0x170415844098812 0x18de11382b48b83 0x177231cc45b08e9 0xc6c10745dd86c2) (w 0x18f614983ba8c77 0xe1e1c380e50715 0xbea31fc01b092d 0x176412146418632)) (q (w 0x165c15846438106 0x20a323c0830c8b 0x4ec1a546498086 0x193608283b68c97) (w 0x193e0b08491010d 0x7a2328c1c703d1 0xa8c31445d38ba6 0x194e05481f28c53))) (q (q (w 0x6c232ac3630711 0xad232bc15102ae 0x19404146598b2e 0x10c12a85da8cb7) (w 0xaa412545db8c92 0x116631c84588cbb 0x21a31cc49102c1 0x197e12185d98bb2)) (q (w 0x33a32cc6590105 0x73c329466181b6 0x10ee21d81f88cc7 0x1052329c1e30ca5) (w 0x112a20ac2b10b3a 0x10b4328444b88b6 0x10bc20e459d88ba 0x19960278082883b)))) (q (q (q (w 0x7e422f84890861 0x10d621a81f88863 0x117e169859f05b9 0xbc21dbc353076d) (w 0x10e40fc459f81be 0xd2c0a8835e8873 0x186c0fc46678686 0x13c0b0461b846e)) (q (w 0x16762ce82b08cd3 0xcca335c21b0569 0x6341c5466d85d2 0x19c6152827a8cdf) (w 0x9ca339c36d0c95 0xd842f04675854e 0x19de151820e8bc3 0xa1e7c3cf0005))) (q (q (w 0xf2c00143d187a2 0xe1e680028797 0x2e21e6c3ff0171 0x10cc0fc40b98802) (w 0x7e621b81f887ff 0xf821f2c48307c9 0x116c1f343e188e6 0xfa621783e887cf)) (q (w 0xf2a200c4890879 0x122c1ff43cb8916 0xe23e800287ff 0xf32217c47d0869) (w 0x11b40fc43cd88da 0xf3e22883ce83f3 0xfb2219c4510871 0x108c20243ed8846))))) (q (q (q (q (w 0x104e2118412880b 0x176a1e8c42307a1 0xbcc19c44238132 0x188418781030176) (w 0xc3e03a81b285e7 0x1992208c3cf0821 0xc541e2443580ce 0x13402483d0886f)) (q (w 0x77c0fa4439810e 0x10f61e8846083bf 0x11460f6858b0701 0xcdc199811305be) (w 0x116e0e883bc8667 0x190a236c04f0b0d 0x3fc18844738086 0x197a23ec2f905fe))) (q (q (w 0x120e12b8043012a 0x11fc0f4860d06fd 0x1134223842d0913 0xc541b883c48917) (w 0x176e18d82188b17 0xde40fb81130651 0x11bc23f838102e6 0x7d21bcc47f06fa)) (q (w 0xf12306c121039a 0x19e615186218636 0x170233dc1570779 0x4ac0fa40a38146) (w 0x19fe18c82d28cfb 0xd42340c31905f1 0x52e1be83810296 0x8da341c3570689)))) (q (q (q (w 0xce12082450066 0xa42120c3690cfd 0x16d2148c42f089e 0xcf42ca442f8626) (w 0x6dc0eb80ee889f 0x19fe0e881b48b6b 0x28a342c0710365 0x171404140a3837e)) (q (w 0x10de1b484368d0f 0xc42344c0fb01dd 0x1a2e17f82f901d6 0x7da346c0eb0369) (w 0x6340f8468f8256 0x1a4e18c83c48d23 0xc4c1e2469586c6 0x1a660ce838c8d2f))) (q (q (w 0x1a6e1ac81d30775 0xe3234ec13d0361 0xc4c177833501c2 0x104041469f860a) (w 0x1a8e09d81b28d43 0xd561aa8139068d 0xee2218c4310589 0x7340f846a58616)) (q (w 0x1aa609d86308d4f 0xb4a355c0e305e1 0x3fc07646ad863a 0x1ac618483b88d5f) (w 0x10e604280630871 0xac2359c459064d 0xffc21f44818902 0x10fe027808687ff))))))) (q (q (q (q (q (q (w 0x20a35ac18d03e5 0xb6a35bc24304de 0xba416946b985be 0x11e621984788d77) (w 0x85a356c2e90d59 0x67c1c64217854e 0x332176c36305da 0x116419446bd81b6)) (q (w 0x90a22cc2270c6e 0x8d432f46bf846a 0x10432742358086 0x1b0603982748cbf) (w 0xe22361c1030771 0x1acc31b46c586ba 0xda41e246b3844e 0xe32364c3190d8f))) (q (q (w 0x76426446cb86ce 0x1b36141828509f2 0x1672367c39f09e1 0x45c05c459d851e) (w 0x53c1dd46d1822a 0x17ae02185ea829f 0x9d20a5c4790295 0xa5c1e0847980e2)) (q (w 0x4940cc81f68da7 0x1b5e0c981f28dab 0x47c0ef46d983b6 0x76e0ed81f283bf) (w 0x114608d82e108a1 0x156236dc0670109 0xe5c1c885030276 0x1b7e01082148dbb)))) (q (q (q (w 0x4f2370c0c3021d 0xf6c08646e382a2 0xd0c0a8834a8dcb 0x1ba607983fa8dcf) (w 0xb4c16e80df0199 0x152c11684a08dd7 0x128a376c11b0232 0x46c08c8557045a)) (q (w 0xbfc35782f88ddf 0x1bc609086a68d5f 0x6ca379c3130d5d 0x40c18645b58b6a) (w 0x1bde18b83c48deb 0xd0a37cc0c70aa5 0x1bf61b086fb86a6 0x90a37cc6f909d9))) (q (q (w 0x13c32746ff809e 0xc0413e845a8e03 0x1c161ad83b88e07 0xdfa2d8c5b10689) (w 0x4140d844818902 0x3ac1df816905f6 0x1c1e0a981b0820b 0x1c260eb83090e09)) (q (w 0x3ba385c1d70d39 0xc2417d470d81fa 0x1c1e0a687068e1f 0x1c46141828509c1) (w 0x1542389c3050669 0xa3e38884d3051e 0xee2388c3530771 0x167c1c44715861a))))) (q (q (q (q (w 0x7c238bc35d0b3f 0x1864193471983a2 0x115c21683d703d6 0x184222bc2b508ba) (w 0xee2308c3050cf6 0x1c6230cc35903a6 0xc141dc467b8336 0x1c7613e83bc8e37)) (q (w 0x84a38fc31d0789 0xce2108c2110786 0x6343534213862e 0x13dc12b84b28e43) (w 0x1c960c686ca8e47 0x1c9e12982570979 0x1c9c26282550ab5 0x14dc12e84b88e4f))) (q (q (w 0x5aa393c7270a82 0xdac1a5413f827e 0x1a8604686a08e53 0x1cae0ce81cf03e5) (w 0xcc230bc617064d 0xa942e843318206 0x174618a866c854b 0x1b52336c0a90db1)) (q (w 0xd842db46d9815e 0x1cae054872a8b6f 0x1b9a356c3630d59 0xa9c31046e786d6) (w 0x19be1b3866e8e5b 0x18aa389c3130e25 0xdb4354462b8552 0x1c2605f87088d53)))) (q (q (q (w 0x11f2397c31d0dd5 0xa9c31d447d8636 0x1cc607f830c8c77 0x7c21a2c35f0689) (w 0x5440b6435f830a 0xbea399c3670712 0x1ec05a43118622 0x8b411480b48e6b)) (q (w 0x1c8609087208453 0x1cde05f80ef0be1 0x185239cc30508b5 0xdb40b54615824e) (w 0x4ec2d8473b8276 0x4ec1b683468b63 0x1cf618583bc868f 0x1a9239fc36d0689))) (q (q (w 0x3fc0d846a586b6 0x1aa406d873a8e83 0x1d1609a80c08e87 0x9ea1e6c3cd0841) (w 0xdac1a14421854e 0x18c03083d08e8f 0x6d40ea874480c3 0x4943a24063836e)) (q (w 0x4ec0d84749823e 0x73407587090e97 0x1d3e1ad87148e9b 0x98c029475182aa) (w 0x40c382426384be 0x40c17d47538e9e 0x1b12188c31105f7 0x1141e4475585de)))))) (q (q (q (q (q (w 0x179a1e4c17b04ae 0x74c0d945e7863a 0x193632683ba8eaf 0x364102824f0b99) (w 0x164c159820d01f2 0x9401381eb03da 0x16041f0842508a6 0x6341a2402587ea)) (q (w 0x36609381f0804f 0x83a07cc30b0181 0xcc419783890782 0x134a102c3b9060a) (w 0x83604285af00ca 0x302102c20503e1 0x48406c820506b2 0x30206cc31703e2))) (q (q (w 0x364102c1dd03c2 0xd841a9838887c3 0xf0413985ac8eb3 0xcd41d883b50712) (w 0x36438981d1062e 0x3661f082ef024e 0x3640cd819501f1 0xed60e881b081f3)) (q (w 0x3640ca819b0181 0xf860e883b88337 0xee41c283170669 0x66c0f0812101b2) (w 0xe6428340f981f2 0x10425c419b873a 0x28424e4335809e 0xe1629380a1899e)))) (q (q (q (w 0xcd4259804309d1 0x17962f2810c866b 0x7ca389c1850181 0x31c2b1475b83ba) (w 0x8b4109475d89ee 0x1d8602781628ebf 0x43c08580150dd1 0x1ba6075870e802b)) (q (w 0x7aa013c185004d 0x6340b5470f8236 0x1d9604884d48ec7 0x161a1e7c01d079d) (w 0x11ea3b3c1190036 0x15f428d44138826 0xf741bc451b8c3e 0x7d21bcc2e1018e))) (q (q (w 0xda42f343dd823e 0x85e18d82168afb 0x2122f3c5810105 0x1b603687698036) (w 0x10ea218c21d0861 0x322143c28b050e 0x1e085810d000e 0x11ac00380f50605)) (q (w 0x82c21d8433080a 0xacc17282e304b2 0x16fc1948327056a 0x1e214842b07ae) (w 0xf1a07ac2e90ca9 0xc0438e420b8096 0xf5c2df83270566 0x212145c4290856))))) (q (q (q (q (w 0x89c19342e38b02 0xc0e1d0853a85cb 0xb9a1e3c3530775 0xb3e16582cf03fe) (w 0x1d7a0afc15f010d 0x11c10542e78256 0x11a416282ce8417 0x7ca167c3d308c2)) (q (w 0x2c21e4461832a 0x2e16582cd058a 0xcda162c01f079d 0x432166c3050626) (w 0x3ec17d43cf8b56 0x1634370816e85f7 0x7ac2dd8425007e 0x11a609180c0887b))) (q (q (w 0x5c016446b8252 0xb600d849e802f 0x19562cf81510e2d 0x54e0aa81530771) (w 0x4de1b681370d05 0xc9413e8301076d 0x1d6412682df0b82 0xd5c06043b78bba)) (q (w 0x1d7e09181290dc3 0xd9c0c682e90c61 0xe4c1ca85488ed7 0x1dbe1c8854c8edb) (w 0x153a208c4110265 0xa0c3224771854e 0x160421f4773887e 0x4643044775884a)))) (q (q (q (w 0x18243b985148c13 0x1dce153801b0eea 0x4640bc801b08d9 0xa9c135855088db) (w 0x16fc33286ff0562 0x10942158581088e 0x148427c817903da 0x1dd615384ea84d7)) (q (w 0x5bc07380c30211 0x6e402f803f036a 0xfe40f58085010e 0x4261e0842d07b6) (w 0xce416f83a706f9 0xad4141854b0436 0x117424382b10c6e 0xa9c00d81190212))) (q (q (w 0xa9c1ca85148eef 0x4223bbc7770ef3 0xac422e801b0232 0x147c153854f0506) (w 0xe6c0a547778eee 0xa9c16f855104fe 0x86c11282070672 0xac431b82b50ae6)) (q (w 0x464084845d090e 0x1ddc29085790036 0x1dee14185248eef 0x4b609680fb00c5) (w 0x117415882a70ef5 0x1ddc089801b0212 0x1de429047778a66 0x94c29845218eee)))))))) (q (q (q (q (q (q (q (w 0xac2290c5210eef 0xeae1bf81e90756 0x16042c4842508a6 0x11fc1d5477987e6) (w 0x106c20385bf084a 0x1dce12987728757 0x1994158807903d1 0x101c1ec85bf084a)) (q (w 0xce42b940798836 0x7b416f83210226 0x86c2c484250702 0x20c32c83f30b02) (w 0xa9c1ca84ea8643 0xc1f5806e8ef7 0x7401a83950007 0x5840438083018a))) (q (q (w 0x1de41d5859d0ec2 0x94c3bd8179009e 0x19c15385508757 0x13840bc804f0642) (w 0x68c12983ab09f2 0xeb41c8834e8643 0xf4c219847b0412 0x4540bb81750da2)) (q (w 0x21c2d581108413 0xeae1cc856c869f 0x8dc03783ed0889 0xa9c250406f806e) (w 0xfae01a8410875b 0x16ea1d6c01b0759 0xf3c21f43ed8232 0x842208c119079f)))) (q (q (q (w 0x87c21d447b8032 0xa1a2cec251049e 0xa1e15882b5044a 0x19922d5c34b0a5d) (w 0x14923bcc04f0c72 0xf340e4477b872a 0xf361ff81fa8393 0xfb21ffc2690c85)) (q (w 0x1df60dc83ed8036 0x1d23bfc01b079d 0xe543b74781854e 0xe4c1c885688edf) (w 0x82612782088f07 0x1dea1aac3c106a9 0x191421f477b854e 0x1dee3bd85328f0b))) (q (q (w 0x15ca3c3c04f09cd 0x1e122b2c5650d76 0x1e162a783ad04a6 0x136c12986450869) (w 0x6c24a47898ae2 0x1b6a3c5c435087e 0x18fc27582b10b2e 0x18ca3c6c5130992)) (q (w 0x15da3c7c6a701f6 0x1dbe3b785510736 0x19c3234791854e 0x89c12985708c8f) (w 0x10fa3c9c2b30562 0x87c3004795820e 0xac412987708f2f 0x1fc03d81b28f33))))) (q (q (q (q (w 0xeae1d5857680ff 0x151a3cdc2650715 0xce207ac54b01ea 0x4a611682ef0252) (w 0x90c001c0370005 0x1924043801f003a 0x117422983f9088e 0xf1c09e43398086)) (q (w 0x1e760ec807b0d36 0x13ac25083ad0821 0x3ac1a985688823 0x6c2f7479f81fa) (w 0x13d425580c70c3e 0xe342ee856105de 0x1e7c060819f05da 0x187e1e0839b073e))) (q (q (w 0xf041ac81970715 0xa9c3ce8074832f 0x1e1c30f479f8ef6 0x39c208861f832e) (w 0x22c0ec80a7036a 0x177409e4411849a 0xef20cfc197033e 0x30407f87a18536)) (q (w 0x14423d1c2a7036a 0x1046153879d0822 0x3040eb879f0f45 0x1dec0cb8411033e) (w 0x1bf427a4411849a 0xac411c82908f3b 0x114c112821f0dfe 0xfcc2c080250892)))) (q (q (q (w 0xfb421f87010292 0x12841d6804f0232 0x187c0da429189d6 0x1bec09e461f83b2) (w 0xc1417847a38782 0xd641c486eb01de 0x1e8c05e80bf0c32 0x6d4148861f00ba)) (q (w 0xf0403b81d9014e 0xe94153808b0786 0x67c060405d8262 0xa6c1e3419f832e) (w 0x4f414d869a8523 0x10ea30fc2a70522 0x1604111866500c2 0xa3400f842508ae))) (q (q (w 0x16ec0f5827d0512 0x4a42a5811b0b82 0x75c0e980618182 0x134c027861f0372) (w 0x88e15383c309d6 0x1bea22bc61f0ef5 0x46c2b7461f8782 0x1e962e0839b0f47)) (q (w 0xa143d3c39b09b9 0x304094861f0f4a 0x115c0dc81d703a6 0x22c02e80b70446) (w 0x10443cf83c30ef6 0x147413e83c680bb 0x112422986bf0562 0x6c21f83f30b02)))))) (q (q (q (q (q (w 0x22c0ec80a70936 0xa143224457809e 0x115c266851d886a 0x115e04584e50a2a) (w 0x1dec153841100ba 0x84108405d8a4e 0x3fc0778305045e 0x29c03f81b1077a)) (q (w 0xa9c187441183b2 0xe6c1cf85688c8b 0xec417c80ee8f3f 0x1e040db80c1070e) (w 0xf0c1e0864503ae 0x1821c3c24d032e 0xf0c27584d3009e 0x1e8c0f54061854e))) (q (q (w 0x160422484250d7e 0x1e06027866507e6 0x17043c0811b09e5 0x16dc3d3828500ce) (w 0xf0c03080c10252 0x115c0e981d70372 0x191429382a70116 0x17420880b7070e)) (q (w 0xc942a5405d8ef6 0x1861de83010616 0x86c11383370a95 0x1ec1d782b3025a) (w 0xf0c05d806104fa 0x18625081d90116 0x1d14177860f0a95 0x42422e847700c2)))) (q (q (q (w 0x145425083ad0232 0xf041c582a70116 0x15ba030c6cb05be 0xe6c297412d8736) (w 0x4ec053806105df 0xcde12680618322 0x10462a2839b0ab1 0x4ec3bd82a7066e)) (q (w 0x36c109433780ba 0xeec18583830e8a 0x9f410d854b077a 0x117415882b50c6e) (w 0x12841d681190212 0x12a2109c2a70a2a 0xbbc10943838036 0x22c030805b02de))) (q (q (w 0x29c0ec83c10322 0x4ec20840618276 0x1dec19b82a700c2 0x3fc1fb406180ba) (w 0x16c34d83bd0d96 0x5b40b5807f0362 0x6443bd81d900c2 0x1ba2030c05d0782)) (q (w 0xa9c29242138786 0x4ec1fbc2ef066f 0x115e03a81b48823 0x302307c41100b9) (w 0x1d40db85b501d6 0x16c0cb86cb01be 0x184307816d02d6 0xa9c1e0805d0322))))) (q (q (q (q (w 0xaa4291405d8ef6 0x134a02ec05d00c3 0x5841d68079014e 0x94c0bc804f0e02) (w 0x22c2a784eb0a2a 0x183e182871c8b6b 0x1de40b0826d0829 0x1056027825302f2)) (q (w 0x72420580f30219 0x10fc0bb817507ea 0x46400d83ed0e02 0x19160278415095a) (w 0xe940d1808b09ce 0xf32374c0770262 0x31c118821f044a 0x90c12282b5018a))) (q (q (w 0xf54224845302ca 0x13c21f83f30b02 0x126c27282530036 0x4c404586e90a3e) (w 0x4c42da877b014e 0x14c2062c2a700ba 0x2e2118c131082a 0x7ac0bf817d038a)) (q (w 0x126e08d85a7079b 0x13cc116846b0599 0x13d427881390936 0x124162839b073e) (w 0x10b41fc86db0106 0xa1403382b108ba 0x8c428984f70992 0x94c28e42318552)))) (q (q (q (w 0x147c26684e50dd3 0x31405b823109cb 0x174153808b0b6a 0x17ca062c1310ef6) (w 0x464216810902e6 0xc141cc85488213 0x94c08c86b30a96 0xc042a7854d0942)) (q (w 0x15c4182856a8463 0x16d61cd85748a3f 0x1e062548305094d 0x3123d1c39b0ad1) (w 0x94c35940c58822 0xc042a784a10a96 0x12ac359856e8823 0xc042da82530736))) (q (q (w 0x146c1a584110d67 0x6c407f80ef060a 0x29c03f81d9077a 0x1e96153808b0782) (w 0x1e22199c22d0665 0x1e2626d84f3050a 0xf0c19947a7860a 0xdfc0a383ea8667)) (q (w 0x742c085890cca 0x169c2c38425084e 0x109e0bc804f0236 0x10b41fc879503d9) (w 0x121c35c83808f2b 0x30c06385470f2a 0x94c0bc80790ec2 0x153c275851509a6))))))) (q (q (q (q (q (q (w 0xf4a03cc3c30782 0x5dc0ba843b038a 0x46c2d3821d03d6 0x105400f84268d73) (w 0x5e4129811b0b0e 0x1e9c26c4415809e 0x14741cd839f082a 0xb1424d442784a6)) (q (w 0x1b6c04184f30092 0x13c421683f9060a 0x19c158839f08ba 0x94c21384c9050a) (w 0xe6c20a84da884f 0x94c0bc851d0666 0xccc08983cc8f4f 0x126c3c4822d059a))) (q (q (w 0x1b6c0418049058a 0x1174278842d07f2 0xa1403382b1073e 0x94c21387a70992) (w 0x1394162c1a30a62 0x22c3d280b700f2 0x3143bd805d054e 0x63c0c380c0816f)) (q (w 0x109e0eb8740830f 0xc1428d834b0d65 0x6c41de80ff01de 0xf04053807f03b2) (w 0x61c0b6407f8116 0xa1432341878782 0x61c01f84cf0937 0x9f424044e58426)))) (q (q (q (w 0x146e1dc83bd069a 0x94c272839f0a55 0xcdc03f808b0a62 0x1dec02e80c5016e) (w 0xb341cf855480bb 0x7b42ab81130dde 0x10d42c084250b4e 0x1d9c25180a709aa)) (q (w 0x22c276848f009e 0x174293407f8a2e 0x96412d879680bb 0x21415882b300d6) (w 0x12c02385810b7e 0x18243b384250856 0x874300406b8036 0x74023825904b6))) (q (q (w 0x1b6c04182b10566 0x109421585810b7e 0x11e03382850b4e 0x11c212804b0bcd) (w 0x182023c0670b4e 0x9c40da404b80ba 0x1760eb80ff0c9a 0xaca05bc1d70d19)) (q (w 0x6d413e80e70bca 0x75c39e40c5877a 0xa5c038827883af 0x15d41cc851e891f) (w 0x147e0e385ba89cb 0x17962b982830a95 0x179e25782830941 0x182626d80670a95))))) (q (q (q (q (w 0xfe42f9815f021d 0x57e08c842d07b6 0x1c42035c17900d5 0x3cc0e44647860a) (w 0x7ac086817f02fa 0x5f621683db0be6 0x75a1f7c3ef0849 0x4b42a541d78536)) (q (w 0xa6e1f781ec825b 0xfbe14682890875 0x1a8a0bec11902f9 0x1d140c3464d80be) (w 0x70402783ec8d1b 0x13ac25085510d47 0x5cc1c646b38a02 0x126402782e90ece))) (q (q (w 0xba61e084e30a0a 0x13b425186a30a05 0xe8c2e346a38aba 0xa9c025808b0d66) (w 0x142c22486be8b8f 0xba437e83f3049a 0x138c284804f087e 0xfd40d2862685d3)) (q (w 0x13c21f811907da 0x140427584a1075a 0xe8c24c4627854e 0x89c17446ef8036) (w 0x17bc0ba80c7004a 0x13c21f81190ece 0x1bbc1d184e30932 0x22c29385230c4e)))) (q (q (q (w 0xba602585230b8e 0x171e1d183970aa1 0xc142e845c98b92 0x1bf428545d1845a) (w 0x152a313c5010736 0x44c08d86ed059a 0x16042d6842503d6 0x134c02781bf0cb6)) (q (w 0xa9c31383a309d6 0x15141d185028ddf 0x148c37785c88e7b 0x22c17480a7054e) (w 0x1dcc28742e98096 0x1bbe271850d0932 0x148c37783a30d65 0x1a8e29186a3054e))) (q (q (w 0x1262359c1790ecd 0x11b6271850d08da 0x1ace2a786b30941 0x1bbe153804f0746) (w 0xa0413f82250b99 0x164c0dd81bd02fe 0x114c0f585f30562 0x4640368581084a)) (q (w 0x13ac24b84f70a26 0x1512036c2a70dde 0x1a8c236806d00fe 0x148c174808b054e) (w 0x1ba4265406d8096 0x6ee1d1807f8a1a 0xa9c39e82a700f2 0x138c1d184ea837b)))))) (q (q (q (q (q (w 0x29c1538523037a 0x12c04582e900da 0x12c27e406d8a22 0x9fe127843a837b) (w 0x70c0e280d50305 0x10ac0f581ed021e 0xe8c1d64183881a 0xba61d184a08503)) (q (w 0x10f40e083a30aa1 0x64414082e90232 0x15320e0c2a70782 0xa061ce861f0746) (w 0x702174c11905d1 0x6f4036808b0502 0x174426c41c1854e 0x3d416f800a8503))) (q (q (w 0x15341a98759076e 0x30c08580e9073a 0x196c01f804902de 0x16042c6846307ae) (w 0xf040f584250852 0xb342d6400b837e 0x44c08d86ed0a96 0x7400540e9854e)) (q (w 0x134c0df80e9087a 0x171c1d182a70782 0x22c15381c1014e 0x1b40c8804b0a46) (w 0xb7c22c400b837a 0x3d62ee8759049a 0xbe2005c00b0a4d 0x69c0f541918786)))) (q (q (q (w 0x16042c68007010a 0x89c22c837b05c2 0x69437240078742 0x16b20d2c79908ba) (w 0x69413e83bd060a 0x6ac17141a58372 0x6940f58585084a 0x128412980070a96)) (q (w 0xe940ad854f075a 0xca003c2e90746 0xf4422283ef03fa 0x164c0268049003a) (w 0x111c2df865b010a 0xe74212842b0b02 0x19405181eb0512 0x153c2698253037e))) (q (q (w 0xe8c07440338746 0x171c00380a70066 0x12c291808b037a 0x1cf4153800b00da) (w 0xac2003c04b054e 0x5bc1f7803f0b32 0x5cc0bf80c307a6 0x7b408781c3038a)) (q (w 0x1362005c3c103d6 0x1b42019c4db059a 0x1c28840498866 0x12e16684f0800f) (w 0x192a003c2a9000d 0x9fc143404d8782 0xf4c0e4821f044a 0x7ac2298535004a))))) (q (q (q (q (w 0x1b604f8581084a 0x52403683950391 0x17cc0f580d501e6 0x102c212810f021a) (w 0x1dc04f83f50b02 0x13aa036c01b0232 0x21a051c535009e 0x27c0d1806d0f0e)) (q (w 0x12aa036c5230036 0xe541cd84af0c3e 0x1492036c06d0942 0x35602680a785de) (w 0x1b2034c0690c01 0x1aca036c2a701aa 0x3a604f84eb0146 0x3ce2bc825304d5))) (q (q (w 0x13cc278860f0561 0x57432241498a26 0x46404f804f0bde 0xe7c0a4415d8036) (w 0x13dc0be845d0c6e 0x76414d815d0a26 0x1dc0d1809f01e6 0x3ce1ca801b0232)) (q (w 0x150c20781d90535 0x46400d839501e6 0x10543c040f3813e 0x76428d839f0736) (w 0x94c0bc8395095e 0x3cc24f8497095a 0x3ce0d1809f01d2 0x52604f83c30a41)))) (q (q (q (w 0xa6c01f81d50d19 0x5240b9818f0ece 0x52600d8119013e 0x11743cc82310e39) (w 0xbbc04f801b0212 0x3cc0a481d9009a 0xe6c026853e8293 0x127407981490a6a)) (q (w 0x1b6a036c2a700da 0x13c21284c90b02 0x6c04f87670be6 0x28c28f855081e7) (w 0xac20a4c09f09a6 0x8941f78433049e 0x941e980b9043e 0x11740e181c502ee))) (q (q (w 0x10fc0af83ed0ece 0x27c26984eb0146 0x115a05cc01b0232 0x102c086815d81ce) (w 0x46404f843f07ea 0xf6436d415f8036 0x27c264817d8306 0x13c3be815e82ff)) (q (w 0x46400d80b902fe 0xddc036809f00aa 0x1a7c06040b9854e 0x12bc25381970426) (w 0x1ae42548395073e 0x934128824f084a 0xa1428e85810d0e 0x1254027878b00ce))))))))) (q (q (q (q (q (q (q (q (w 0xf0405c84a1092e 0x184153806d013e 0x1324142878c80c3 0x14741e9859c8173) (w 0xfb426f81c5004a 0x1e2c0bc817702ea 0x46404f80f3009e 0xa1403540258036)) (q (w 0x27c012854109a2 0x12b43748494804b 0x3a405c8025093e 0x1b404f82a700c2) (w 0xe6c0be84dc804b 0x56c02a8337009a 0xddc04f801b0232 0x102c212800a809b))) (q (q (w 0xfbc21c83f50b02 0x1e641298593044a 0x46404f84d30a9e 0x94c0c1400b8036) (w 0xa1436d82b107b2 0x56c02a800b099e 0x42422e8119054e 0x17ca005c09f0036)) (q (w 0x87c2128433079a 0xacc2c0825b04b2 0x134414286db0562 0x13400585350a82) (w 0x46400d810908ba 0xd1a005c2a7013e 0xe5425584af06a6 0x13615384a10736)))) (q (q (q (w 0x4ec2538213030d 0xe54255839f095e 0x94c24d803f0736 0x128424a804d095a) (w 0x27c153800b093e 0x302005c06d004a 0xf042b24025884e 0x17543b0404d8786)) (q (w 0x1bfa030c09f0b4e 0xfe422386650006 0xe158845d08a6 0xb32035c3c30d15) (w 0x3ac34e406d88d2 0x52074c6fd0182 0x7ac3328165006a 0x10b41ed83f9083a))) (q (q (w 0x5dc0ba811b013e 0xb7c194401580c2 0xf0412682ad071a 0xacc21882ca806b) (w 0x27c00a845d08ce 0x93c1c682df018e 0x1174158824d04a2 0x5cc1cf839b002a)) (q (w 0x27c1e080c700c2 0x13e430f84f481e7 0x4661ca839b0213 0xd2079c01f01e6) (w 0x9b4321801508ee 0x31c030817304d2 0x13d200ac11b013e 0x1b3427c83c70736))))) (q (q (q (q (w 0x3cc13e8283002a 0x31c0844015803e 0x542f783950736 0x46200ac11b013e) (w 0x5a00ac015009e 0xd5406040178246 0x1dbc1168129002e 0xd615383c30ae6)) (q (w 0x187c2b485b90add 0x3ce1cd839f0786 0x111c332826f0dfd 0xac422e845307f2) (w 0xe5407980348213 0xb3a01ac0150032 0x1d8408a81170282 0xddc06385ef02ca))) (q (q (w 0x21c1f9846507aa 0x13d40ec864681e7 0x3cc27984f909e2 0xd41ca839f0736) (w 0x563c38015013e 0x3a201ac06b0ad9 0x15842b482ed032e 0x3a60ec861f00d7)) (q (w 0x424079c26d07fd 0x3a6074824d022b 0xe541cf839b006a 0xd618f8015013e) (w 0xe541cd879d09f1 0x13201ac035022f 0xe541cf839b01d2 0x13ba074c015013e)))) (q (q (q (w 0xd407484f30d76 0xcdc00a83c30782 0x540278116802b 0x4e42fa4015866e) (w 0x5600a8522806b 0x59408585fb03d5 0x16041ea840b084a 0xe1a074c3f307ea)) (q (w 0x302085c24d033e 0x75c08582230eae 0xf0c09482a7013e 0x2dc0858108822f) (w 0x1364270805f04da 0xe541cf84350cca 0x2de027809f01d2 0x1ac26e824d0a39))) (q (q (w 0x7ac0dc85330522 0xe541cf839b084a 0x46c04f86650b02 0x138437e84dc80d7) (w 0x1ac03383950736 0xa9c08d80b7018e 0xe1c1ff810881d3 0xf540b281310a66)) (q (w 0x27c33283f3072a 0xcc2704109809e 0x18241168395073e 0x2dc089810900ce) (w 0x1582019c0e9054e 0xa4409687a30ba2 0x109402681eb0372 0x16041ca839f0736)))))) (q (q (q (q (q (w 0x136153809f0cca 0x19c30486bb09ad 0xcc08380c7009a 0xf0c1e0833701d2) (w 0x6e41484033854e 0x1b2026c11b0b82 0x8b409483050c32 0x84c085804d09e6)) (q (w 0xe541cf84f909e2 0x1324142839b09ea 0x27c1e1803309d6 0x6e40ae4033854e) (w 0x27c08d85bb021a 0x19441288208809b 0x154415882b3038e 0xfc4246828f0292))) (q (q (w 0x10fc2c08453084a 0x45a036c4d3013e 0x1342a5806d00ea 0x10fc1fa840b06ee) (w 0x13604f82a7009e 0x1b626d828109ad 0x31c07385a500d5 0x16ec2f7810d0372)) (q (w 0xfd4205804f0236 0x1892035c09f087e 0x4240b280e700be 0xfcc1ea804f0222) (w 0x27c21f83f50816 0x42c109852a816f 0x2dc063806d0a3a 0xe541cf806b0a66)))) (q (q (q (w 0x27c1538033009a 0x1360058007002a 0xe7c279804b09f1 0x5fc089811b072a) (w 0x160422982b30436 0x13ac26482850db6 0x27c02a8033009a 0x2c00a8377054e)) (q (w 0x1ba00ac523000e 0x19940b08239067e 0x160420386ff06fe 0x1e54212844d090e) (w 0x13c04f80610b4e 0x174a019c17904a6 0x1de2025c3a9074e 0x4c411c839900de))) (q (q (w 0xc142fa86ff0a92 0x12c2a881d90916 0x152c1168333002e 0x5e4001827d0066) (w 0x68c04f854f04a6 0x452001c077054e 0x7c00e80030eee 0xe027809f0032)) (q (w 0x8e410381470091 0x193c2c3837f0406 0xe0437f82b10b26 0x13c2a7825302f2) (w 0x114c1f984490b12 0x5e04f843f0b02 0x94c37f82690561 0x112422980170a62))))) (q (q (q (q (w 0xc21f83f30b02 0x1ada001c2a7013e 0x117422983f9088e 0x5c07982b0802f) (w 0x1c00184e6802f 0x20a001c0150016 0xa2c2c0821d00d2 0x27c08d85a7084a)) (q (w 0xb343af83b8800f 0xce29e822d060a 0xe6c29d853f000e 0x96c1538535073e) (w 0x874145400784b2 0x14fc019811b0b4e 0x107c1cf839b0a76 0x96c12c80070416))) (q (q (w 0x150c00e801f013e 0x1e1538535072a 0x1e2001c0030a45 0x7604f82a7058a) (w 0x7419083950af1 0x27c15380790786 0x74c003829a803b 0xc14089846b0666)) (q (w 0xe7c2a1853b059a 0x11c29e822d072a 0x13a42a0840f09a2 0x54001801d0a6a) (w 0xe005809f054e 0x1e7c2a483990a99 0x2e3a28630800f 0x14d400ac39b0a7d)))) (q (q (q (w 0xc15380d4803b 0x7e0a880c08007 0x12aa019c29d04f1 0x13f2023c4af0722) (w 0x12e29280498746 0x16b2026c30d0779 0xc15383c30d5e 0x177406f813e8007)) (q (w 0x13f2030c3c10d96 0x1ae2978069873a 0xa9c2d6406d8c3e 0x1e615385c880df) (w 0x2de0278253002d 0xfaa001c2a90005 0x17fc0b240e98286 0x39406e82d481e7))) (q (q (w 0x149a083c3c30782 0xf041a140038006 0x15441cf856c8213 0xe7c2a5410b8eda) (w 0xe7c29d41158ace 0xa5c1de41178a6a 0x22410d847a8233 0x1bfc134826f055e)) (q (w 0x13c1ec844b0b7e 0x6c409881648247 0xe00185108253 0x3020a0c0930999) (w 0xe84295414981f6 0xe842b4415d89fa 0x1a720afc19b0a16 0xe6429d417581f6))))))) (q (q (q (q (q (q (w 0x78435241778a7e 0x5fe0e680c082fb 0x60e14285c50db5 0x61e28683a10ad5) (w 0x63e2b5839f0a9d 0x49c0cbc1210181 0xd609080350337 0x1c44148805d0e29)) (q (w 0xe5c283405d86a6 0xe841c9850e833f 0x138c1d084f0834b 0x7c40e58034834f) (w 0x1b5a0d5c1cb0326 0x16f433141bd8396 0x2f405f812e837f 0x70e057868e8383))) (q (q (w 0x14ba0e2c0930cb5 0x6460c883b10212 0xacc13e86170b51 0xfd42c083d708a6) (w 0xe741cb8576838f 0x143c1c8850a8393 0x183406041c98392 0x6f605786d5037a)) (q (w 0x7560e780a903e9 0x31407383010b45 0x21402f86090cfe 0x24c28e40c5838e) (w 0x7ae379806e83af 0x1a603780690321 0x13ac250809d0f09 0x94c1bc4191854e)))) (q (q (q (w 0x1414284801b044e 0xe8c27184990a1a 0x173c13e86410322 0x30407d8103023e) (w 0x148c29381f50226 0x194c0ce82038552 0x1bc001866d0152 0x4ba104c06903d6)) (q (w 0x7cc0f880af05f6 0x6ec3c6420b8786 0xc241de827d0322 0xaa429182a70182) (w 0x67410180af0116 0x1a4104820b0326 0x1cf4001806f03d6 0x1a615385c9054e))) (q (q (w 0x2a4331860d0b79 0x5cc045851a80df 0x30438c81f50616 0x1c12981ab006a) (w 0xd607c81d1031e 0x1e341ab80b70b69 0x9f41dc80c10322 0x1ce418282130142)) (q (w 0x7441538035037a 0x1a403782a901f2 0x1b841dc40358006 0xe7c29d83050426) (w 0xa9c01a8535003a 0xc03482a903a2 0x48c25040358a4e 0x16fc1578227092e))))) (q (q (q (q (w 0x45c129837f090a 0x9f41a68115031e 0x40c08f85cf0772 0x198c0ea81730b7a) (w 0xa9c15480a90e56 0x7040ba406f83a2 0x7cc0f880af025e 0x1760e8819d00ba)) (q (w 0x2de05f83570e29 0xe7c27881d709b1 0x128408e84108247 0x7d40b980af0a36) (w 0x5d612981d10e32 0x47c22d827d0321 0x134c04981750206 0x63c08a82530246))) (q (q (w 0x2dc0608117054e 0xaa4037805d000e 0x1a400181d1054e 0x16f4105405d806a) (w 0x149a037c1d10426 0xc01a806f00ba 0x72c0bf403580d2 0xd601a877a80bb)) (q (w 0x1a6113801b0305 0x127c26885350a7a 0x2de0e683dc80df 0x153407ac11d01e9) (w 0xe8c1ce854b0942 0x194c05082a70c4e 0xd407c86d90332 0x1fc05c41158006)))) (q (q (q (w 0x196203fc5230746 0x12840328253044e 0x134c2a580a30a9e 0x4540f5807f0a02) (w 0x28415382a90a46 0xd436c81990ca6 0x13c27a407f8006 0x312051c39b002e)) (q (w 0x31625083ad044e 0x284153812d0146 0x1a64126801d03a2 0xa9c15483c10522) (w 0x1c6408981d10ca6 0x94c11384ac8147 0x13c3c58017038e 0x28415380b90f12))) (q (q (w 0x3142a540b98552 0x127a062c1d10142 0x2e4268853d00d2 0x49c07180a3018a) (w 0x1fc0e887190226 0x194c05082a70552 0xc01a86d90332 0x49c38c86f280ff)) (q (w 0x49c38c40a38332 0x3161d085028173 0x28c38c81158aaa 0x1552051c199024e) (w 0x434073839f05fe 0x102c15385450786 0xaa429b866507ea 0x6c05185570af6)))))) (q (q (q (q (q (w 0x128c1fe84d5011e 0xa9c329807f09da 0xc01a86d90332 0x3540f540358ef6) (w 0x1e8203fc035054e 0x40c0c58653040a 0x2bc03f81f1025e 0x62c153820503e6)) (q (w 0x60a03fc003006a 0x132c166801b0436 0x28e1d185ad0932 0x16b4229866b0599) (w 0xeb4129820d0b02 0x28405185010a9e 0x1c6407c82a70ca6 0xe8c27f40a38316))) (q (q (w 0x1c6405181238a6a 0x62c15382a9024e 0xc03f86d9006a 0x126407a85088147) (w 0x3d61cd83a30a16 0x4b631b85970419 0x14042a584a1075a 0x2f4030824d01ea)) (q (w 0x16c0b740618142 0x7cc07180db0e4a 0xf0403081d10e32 0x18636c818b0ca6) (w 0x126426580690a11 0x94c09640698746 0x152c2a784a1075a 0x28415380690a02)))) (q (q (q (w 0x1b64153806101aa 0xd403f818b0ca6 0x28c03780a30006 0xaa403f86d90142) (w 0xd40c58653054e 0xe3bd85270006 0x1e6a01ac12103e1 0xe8c285406186b2)) (q (w 0xe8c25a40698736 0xe742a6406f8976 0x1e6a034c0690a02 0x130a03fc3c106a6) (w 0x5a050c4bb0736 0x292051c04304aa 0x12842a580870b2e 0x7412a80a3075a))) (q (q (w 0x7206ac2a9054e 0x1fc15380d50086 0x28415580030552 0x3640f9807f0156) (w 0xa9c1558003031a 0x1c4a03fc1e30552 0x7d40f9811f024a 0xd5c30a80c081ab)) (q (w 0x14f41de83bb0616 0x29615880a504fa 0x16bc042864d09fd 0x6c052845d07f2) (w 0x2ac06a40a5893e 0x366051852481ab 0x14d40f180d50149 0x1c9c06c8535002a))))) (q (q (q (q (w 0x30200ac2ab0006 0x5c40b6835701ba 0xfc09d874d0212 0xe7c00b806f0982) (w 0x12e425d87270782 0x5405082ab0006 0xa9c155800300fe 0x26425b40158552)) (q (w 0xaac0018015002f 0x14141d18546802b 0x47c03080c080ff 0x1a440f980b5024a) (w 0x153c24d84de80c3 0x152c170807e814b 0x52c16f842f0482 0xe741588239051a))) (q (q (w 0x7f410d80690b5a 0x1964239858908a6 0x1941f985810846 0x28c2698501038a) (w 0x1961d2806f014a 0x48c032804300dd 0xc3a032c2ab0e4e 0x7c40f980b50e92)) (q (w 0x1c09d802480df 0x1302012c0a50a36 0x45a03fc4bb073e 0x1d34012807f0086) (w 0x5cc0c281890182 0x1c9c03281d100de 0x74403640258556 0xa9c1548015004a)))) (q (q (q (w 0x63403082ab0006 0xaa400183c1004a 0x9615582a7002a 0x18604c80930961) (w 0xaac0018015004a 0x960c480c0802b 0x7cc0f8812b0169 0x5600a851080cb)) (q (w 0x1b617f80ff0d01 0x1c94090801f0ed5 0x411b401f8cde 0xa401582108003) (w 0x179c31b85e4814b 0x14a06ac2b1054e 0x7c39340f58552 0x14cc14182b1049a))) (q (q (w 0x19ba00fc1f10556 0x934393813b06ba 0x70409780d50bbe 0xaa429281f1003e) (w 0xaac0018079054e 0x1be055806e803f 0xc0f982a7003e 0x150a00fc0790556)) (q (w 0x149414184c70146 0xa9c15487270562 0xaac001801f031a 0x356029816c803f) (w 0x124a084c3c1026a 0x45e04286490036 0x17c08b8769093d 0x4240cb812f0f1e)))))))) (q (q (q (q (q (q (q (w 0xaa403782ab0006 0xc0f981f1054e 0x16c2037c3f90556 0x1bc153876f031a) (w 0x1e41e0801f08ba 0x36c39d8790803f 0x1e400f818903e2 0x7e1558003002e)) (q (w 0x1e2019c0730065 0x1e202ec01f00ba 0x1b12037c01f039e 0x2f406d80e30e76) (w 0x14c0b740798312 0x4ec06a410981be 0xa9c154876f01ab 0xc1e0806f03ca))) (q (q (w 0x2ec05e801f0556 0x170a00fc05d0312 0x7c288405d8312 0x6940cf4015802a) (w 0x1be0c680d4803f 0x47c08181190169 0x57208bc1f303e2 0x79c00a836d0c42)) (q (w 0x48600d82348233 0x16e2091c0bf02f9 0x52e0af812d8626 0xd1208cc11900d5) (w 0x19cc08c41718e6e 0x72c342806482eb 0xc1c3a280c1030a 0xeaa0bec31705f2)))) (q (q (q (w 0xaac0be817f8f06 0x5f60ba811900aa 0x5f40c1c47d02fd 0x5d60ba876f02ea) (w 0x304038818500c9 0x3e409187450366 0xdc4349417d83a2 0xa401582168323)) (q (w 0x6141af81f3025e 0x1cb41b387090182 0xdc438f419383a2 0x18c43a4812e832f) (w 0x7440c68691022e 0x74408b800a8333 0xac413e8272833f 0x17c324858108a6))) (q (q (w 0x1c143a787310c66 0x2640cc819f030a 0x5f40c981d104aa 0x6660cb82ab00aa) (w 0x67e0e887370e9d 0x1c140b487310361 0xd9c0cf80bf022e 0xaac0be81930332)) (q (w 0x5d433981d100aa 0x5a60f380150232 0x18440f9807b00c9 0x6cc06081850e6e) (w 0x74407c81230e8a 0x2640b480d880cb 0x196410d863a81b3 0x95404c827b00be))))) (q (q (q (q (w 0x7c2b641238086 0x54091801f834a 0xd2a091c5c903ce 0xa5c026416986da) (w 0x7cc0f88125016a 0xecc360404d8176 0xc5c02681e30686 0x62402a82ab0c42)) (q (w 0x54201836d01b2 0x16b2091c12303ce 0x541b681230c42 0x352091c06b03ce) (w 0x62411f805506da 0xbca0bac12301b2 0xd9c0e782290c76 0x1bdc2c581f703e2))) (q (q (w 0x60c0c48127062e 0x540ba876f00aa 0x5d609180d903ce 0x18da0bec29708f1) (w 0x5f4250854b0672 0x49c05a80770146 0x74438c81f3024a 0x62409181a302ea)) (q (w 0x54155825501b2 0x36604c805503ce 0x19c4139807b0065 0x63437380c10c6a) (w 0xce155836d0cce 0x7cc0f881250169 0x48e05d80bd03ca 0x9cc03d807d0d69)))) (q (q (q (w 0xdb433381230ce2 0xaac29180330312 0x36402a81e7002a 0x1f605581de8067) (w 0x1cfa019c0330b91 0xdb401340ab817a 0x48e1b68620804f 0x65a019c6730065)) (q (w 0x83a0bac1e7002a 0xe5c2994199845e 0x54310419f89fa 0x1b120d2c15f03ce) (w 0x5ba0d5c18d0e66 0xd9c2a041bb819e 0x1c8400541bd86e6 0x1d24353400b831a))) (q (q (w 0x177c06041c58e8a 0x1b120e2c1c5038f 0x634318813505e2 0x756310817e839b) (w 0xcc0ebc1e7002a 0x62405e87548067 0x180c1c8854283bf 0x3640ad803306e6)) (q (w 0xd60f080348067 0x100a0f2c30309fd 0x7ae0f38015062e 0x79c00a869702bd) (w 0x62405c41fd83d6 0x7ac0fe806580ca 0x2e601980550556 0x2e41b680650295)))))) (q (q (q (q (q (w 0x2e601980550556 0x9ca08bc1e1022d 0x45c060804d0c5a 0x136310874706a6) (w 0x16b208bc6c30e29 0x188409b8523009a 0x79c00a836d0556 0x1340b3834a809b)) (q (w 0xdb405c80d900aa 0x784358404d8066 0xdb412581e4826f 0x7961a9859e8297) (w 0xdb406c86210295 0x13602681e7002a 0x33a09bc35b026d 0xe2c1ac813f01be))) (q (q (w 0xdcc291414b8e4a 0x13606c804d034a 0x1ec22d41a58ce6 0x2d407d810300c6) (w 0x59c12440638e8a 0x1c9c38c80ff0362 0x7ae3a9874f0e0a 0x5b40b780db0e89)) (q (w 0x71403141fd8e32 0x1ad4348818d0c62 0x3bc33f406383a2 0xc3422d41c580f6) (w 0x49405a81c50407 0x65c15580630176 0x1a4435a86210e6e 0x92c0bb406383a2)))) (q (q (q (w 0x1c6407f81b102ce 0x18c3a9874f0e0a 0x18e0e886210e6e 0x127c09281930039) (w 0x14f438c811308b2 0x64c0c280248327 0x14f417081770e12 0xdcc1b381bd0a72)) (q (w 0x79c00a819700c6 0x1a443558724804b 0x94126819703a2 0x15404c80b9034a) (w 0x79c00a804d01b2 0x188439b81eb0066 0x94126825d037a 0x2e402681d1034a))) (q (q (w 0xaac04c80d90066 0x9602a81e7002a 0x12da005c1df0015 0x27424e4033804a) (w 0x156081812e809b 0x1a42031c093099d 0x30205cc1c102ae 0x62c25b40d98db2)) (q (w 0x5de05781f282af 0x9ea0c9c0db0181 0x6440bf41a580be 0x5408c8673037b) (w 0x1c9405541c583ce 0x5b406f81f700b6 0x4ec39d86a90e86 0xcc0c581c506da))))) (q (q (q (q (w 0x4ec0b840ab8232 0x5c60c8837101bf 0x4320e2c0ab03ad 0x6c02341d78b66) (w 0x39c089805f03ae 0x72c2f8835f0366 0x1bc405580c1026a 0xcc0c581c30232)) (q (w 0x3040e581f0808f 0x3ac1884135825e 0x72c0bb41c38d4e 0x5fc0e180c1026a) (w 0xcc0c58119008e 0x11e0e283bf0156 0x5fc17f81ad0841 0x62c09381f10ede))) (q (q (w 0x11c1df80ab0232 0x2ac0c18033038a 0x133c0c58662808f 0x46401980470126) (w 0x4ec34181c68067 0x1ec33f404786da 0x4bc02a80fb08b6 0x2d438c804700ca)) (q (w 0x282032c1d103e6 0xcc0f3801502fa 0x36c39d80250232 0x1c6415580b500ca) (w 0x46401981d103e6 0xefc2dc873680cb 0x1bc43a286310182 0x1274113852c8157)))) (q (q (q (w 0x17c0dd803f0d0e 0x1c1433f827d06ce 0x4bc02a80fb08b6 0x11c0ba80ab0382) (w 0x7440f9808b0e32 0x1d4a023c1190066 0x7f402d87250c42 0x2ec05e81d103e6)) (q (w 0x19406d873b01c6 0x11c09381e7002a 0x16e01981190e32 0x19625682e50ae1) (w 0xf6c08680e705fd 0x12b4032801b08ee 0x127a032c7190226 0x43415a801b04a6))) (q (q (w 0x11dc23a83db0b7e 0x86c36f4135864e 0xbfc073852d026a 0x1c143a9830100ca) (w 0x16c1df837306ce 0x2f406d81270e76 0x44c0f38015008e 0x7440f9808b0e32)) (q (w 0x12da00ac1190066 0x940f98015015e 0x55c019811903a2 0x49c0554015804a) (w 0xe22012c7190b16 0x1d8a019c6c50172 0xc64036404786ce 0x196153821880b7))))))) (q (q (q (q (q (w 0x77a036c0bf026d 0x2fc35240ab81f2 0x4661b081e48173 0x2aa032c31b00c9) (w 0xd9c03c40ab86ce 0x1a5c08280c080f3 0x4d607f80c0820b 0x4de0ee81c106bd)) (q (w 0x149a0abc1850eb5 0x18a40c14175802a 0x9c06a417782ea 0xdb41cb86dd0a06) (w 0x35600a81770aba 0x30c2ab857b0bdd 0x5b40b58697007e 0x6c1c986dd0aaa))) (q (q (w 0x3540c580af0946 0xdb404580150aba 0x95c24940d582ee 0x37c00f416b895a) (w 0x3541b6867906da 0x61408240d582ee 0x9ca012c0250312 0x5d400380df8526)) (q (w 0x113c254410581aa 0x5fe25584ad094a 0x4340c481130e31 0xdf20c1c0e7026a) (w 0xc942b8856f067a 0x1014110843a830b 0x157c0648233064e 0x6140ff82c90ac2)))) (q (q (q (w 0x17ac121817f001a 0x11241fa83d70b12 0x36021808707e6 0x153c10d82930579) (w 0x15d4272839b064e 0x43c006824d04ae 0x3440c487190226 0x102c0c183b50e8a)) (q (w 0x10c04383f507ae 0x4dc382830102b6 0xd6c31e400d83a2 0x12ac1cd84a08087) (w 0x74050800d0036 0x64401281370086 0x414036808b03a2 0x5d405880b301aa))) (q (q (w 0xa4c33a8068801b 0x3540ba800d00d2 0xdfc2c78648801b 0x5cc0c58727097a) (w 0x17c077834d0bbe 0x4ec3a581b30e1a 0x31429b855b03a2 0x354006808b0aaa)) (q (w 0x341b68621002a 0x961498074803b 0x6cc07780ff08b6 0x10e0e8813b0e96) (w 0x1b626083a10969 0x10c050c0df0b59 0xdb400e80ad0cf2 0x732006c0d5001a))))) (q (q (q (q (w 0xd9c00580330212 0x3420b80b3031a 0x2e0de81c902ea 0x1c14986f508b5) (w 0x2c07c86790e32 0x341b3818d02ea 0xae41398068800f 0x6341b380070296)) (q (w 0x2e0058175001a 0x2c0c8800702bd 0x2e1b3806e800f 0xd9c00ec621003d) (w 0x5d420b80070016 0xd9c00386fb001a 0xe442994007801a 0x72c03c80c08017))) (q (q (w 0x1cc302400d8202 0x7dc06d813f00d2 0x55c0f981d103c6 0x7cc102800702ee) (w 0xed2019c00702ee 0x1d4c18481350e8a 0xa6426740438e0a 0x1e61ad83ba80df)) (q (w 0x149c03c829300d1 0x6240fa8043002a 0x5dc00381570066 0x5dc0198189040a) (w 0x17a402e80c08067 0x1c0bb81570066 0x7840c9813e8067 0x63435a81f703a2)))) (w 0x5dc0ab803306ce 0x4ec0134033800e 0x1c0f9801d004f 0xec03306da))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12470512453668838203399),(1,15034212505),(3,999916777973932193),(5,2064499),(6,76171513983568989845381297),(10,12953509985),(11,10201341985),(14,9298158929927587987639),(15,16913350842),(18,1139534415615197339),(19,9298253493974487998647),(22,117657408552975),(25,1089993169977221303),(26,1139543209829400749),(35,1121502422369714342),(36,1523803),(37,1786042),(38,9664471073),(42,1080994214576455824),(45,15772475565),(48,85772108308513),(49,10469777441),(50,15772377230),(52,16242131130),(53,1982650),(54,128655343943704),(55,139103322218524),(62,106114483200145),(63,128657491427352),(64,29319845686869884164816910),(80,1139539363686498490),(81,436899197472735257),(82,11879587985),(83,1982682),(85,9187568552321285021865),(91,869297544030847121),(92,9335169527061702738093),(108,869293695672983697),(111,139103322226907),(116,34456636623030741790441478),(121,2029367051181713702926),(122,14966522007),(124,139104932995265),(126,139104596893867),(131,127008559800489),(133,16913350874),(138,128657894359136),(139,9335151511563211866289),(140,76473745663680668939780263),(144,34759975017706602023297041),(145,133606435176631),(148,93698687838172068329078806),(150,16980517099),(154,130304208887976),(160,864776896872185889),(164,98967926169768),(167,1139544860908757171),(169,139104060121269),(171,1139516820879220896),(174,1917114),(175,16242262202),(180,16308953266),(181,9150269686874108518416),(184,623996742166805838953499287735),(186,15033966775),(190,1139532766213791901),(195,136355146842232),(199,136355147104376),(203,15503966391),(204,1080994767486828688),(205,132504104632497),(207,2064570),(210,14899961883),(211,128655344189494),(213,623997044508990752146509455510),(223,869297543963713689),(224,131953543487632),(228,16913416378),(234,138554975863006),(235,216195874005663758),(237,869295895300276381),(252,220457719136328),(254,626472015937594205542758580374),(257,76473413581743947922235564),(264,1704078),(305,136904298930327),(338,133605361385687),(371,132506721984657),(391,981888085410594972),(408,130307833077937),(410,117659959230487),(423,189172077218152462),(449,131951059927055),(450,123155772473377),(474,1139516821147631786),(483,1139547611231649980),(484,4464580488031405129753),(485,216055242899462),(487,3209981193196065259534),(490,3449143),(491,3481969),(492,3514655),(496,1139544861982597307),(498,3449113),(499,3514649),(500,3547417),(507,1982687),(508,3547423),(509,1918659564040838266886),(512,3187015),(513,133606636503223),(515,3383607),(516,2029367054480517152790),(517,3481903),(521,3055923),(523,1121520015226888345),(526,3547447),(527,213310893555784),(528,1794202),(534,3547457),(539,133606837903582),(543,1288077325875019790),(544,3187027),(547,3383639),(548,3449175),(549,3514711),(552,36574175471422335386845216),(557,1139540462862344379),(559,1117027963626176743),(560,1121502422705283232),(568,1116994424628682904),(569,3247018815222586753049),(576,36574286124867380446691360),(577,4464503924086947323918),(580,8357145114802306061043868258205728),(583,139102919286941),(584,2547999),(702,16309346529),(703,166029477363729),(704,3383583),(705,2629919),(706,2398346971950981840910),(708,3449209),(710,3383599),(712,36574286124865180886564896),(714,13872496542763753201752),(715,2892063),(717,3088695),(720,1360143716006101034),(725,16510238834),(726,15705260218),(731,139104933011634),(732,139104396099819),(734,106115288629401),(741,86322065391674),(743,1139531664957218976),(745,36574286084320138514333728),(747,1292563883072208918),(748,188568391827470),(749,15772401806),(751,869297544769192109),(752,9187573042176412975271),(753,1139516821147631770),(757,3247018808625516978190),(758,166578159271950),(759,216193674982375438),(762,1053945679448522924),(763,1035947773277192231),(764,103366642786347),(766,102816753819802),(770,16577683610),(771,13872496542762075086873),(773,13872496541113814548536),(777,136352327213111),(778,1085473625686335657),(781,34457706651298202730954770),(782,1139544860908855483),(784,16510705886),(785,13872496542762007986201),(788,1974497),(789,16040788183),(791,74960522106096258303393944),(793,869297544030929050),(796,1292563883072307222),(797,15772377296),(798,1139544861244612796),(799,100065222246415),(801,3247018815222586753046),(807,2066283061724913516558),(810,5111783788617652277633343510962343),(811,134702725243050),(812,3579064711049474424854),(814,16510541974),(815,2066283061724913541134),(816,15436488871),(818,1288077325875019802),(819,138555110113523),(820,1396163716999209010),(822,106115020071065),(824,14698602650),(825,16308986039),(826,1802459),(827,15973753040),(828,16510705889),(829,9335174003719671251113),(830,1085473625686147217),(831,1139516821147566234),(834,986391685037965469),(836,15704924331),(837,1135039063466533051),(842,136904970133726),(843,135256105378014),(845,1139547609687875765),(846,8929070911221921120426),(848,1288059731944095769),(851,869297544769175725),(854,16712081639),(855,15973834938),(858,1121502422705299616),(862,12215263399),(863,12618090910408166268950),(867,133606636576990),(868,133606435250398),(871,128655075008566),(873,1139546510109139101),(881,134706416238771),(885,135255904018614),(888,1085473625619234989),(891,16510755038),(892,1035951071812124711),(894,16980582643),(895,1540279456911474743),(896,3209985700644520198158),(897,1139516821147066461),(898,9335169527061367193780),(899,102816753819818),(901,76473487157030168680571050),(902,139104597393579),(903,1441214007528095776),(904,1139547611231781052),(906,9335151511563211866284),(907,5111783788617652277633343510970535),(908,1139516821147680944),(909,1139544862318485692),(912,9187564022332975931565),(913,9150404799260976144438),(915,1117015867252736089),(916,16309215410),(919,16510673078),(922,8265136729060617158800),(923,1053948428227633333),(929,8966153550553824026801),(930,842273747646120104),(933,1094478076094898346),(935,626472622208523650349258932396),(936,5132063722038993922395282962063532),(937,626472622208523650349258932401),(939,1139513522210095258),(942,1117019163639873575),(944,1396163716999208998),(946,1008892084880941089),(952,136354408104026),(954,122607761047606),(956,3209985700644520198170),(959,3209981193196065259537),(969,871584749912597875665628561425),(973,75264709168096399968370840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2577381,get4 s2577381 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2577381 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x7bc00f81710e85 0xdb43108033003a 0x9c00f401d8066 0xcc003801d03ee) (w 0x76019836d0c42 0x6240f981d102b9 0x7d2013c007003a 0x55c0e8874b0292)) (q (w 0x173c14985ac8087 0x9c02185270182 0x7400a803302ae 0x1e0198123000e) (w 0x7627f82530a05 0x752013c08d09a9 0x1292019c00706e6 0xca021c55f023a))) (q (q (w 0xce00383730cce 0x1762aa839f0a89 0x4d41da81670495 0x1c143a980bb0d4e) (w 0xdcc0e887370e9e 0x1c1b983c50636 0x1cda03cc6730066 0x185405c80c1025a)) (q (w 0xcc03c867303a2 0x2e6010821880f3 0x452062c3a10aa9 0x1e401980150142) (w 0x1e00383730c42 0x143200ac08d099d 0xcc41de401d803a 0xa640f182c103ea)))) (q (q (q (w 0x12dc0c084508067 0x1e629485110a5a 0x1452050c09f0a21 0x6e42c240c9873e) (w 0x3460db81b301ce 0x50206ac29704e5 0x5440a74105813e 0xce05680328213)) (q (w 0x14c2087c25f048d 0x25c288412384be 0x4143b28516812f 0x4b62eb8082820b) (w 0x125a047c08f0939 0x13aa09ac4a5018e 0x74418741378d9e 0x5062c1870e827f))) (q (q (w 0x9ca039c07304f5 0x17b4086414b853e 0x12220a7c01b021b 0x104c0994157884a) (w 0x4742bf413386a2 0x59e1b882dc82b7 0x12f20b8c7070d39 0x91c29141778242)) (q (w 0x5fc1b2852282ff 0x60e05880028303 0x5c20c2c2270565 0x62607d81030e22) (w 0x89c0c28703064d 0x62e18083e0830b 0x64605f83590e29 0x64e0e986570771))))) (q (q (q (q (w 0x54c383830501dd 0x13dc30584ee835b 0x7cc0708148836f 0xefc16b414983ea) (w 0x87c112841e8377 0x70e1498276837b 0x1c320e2c30905f9 0x340fb41c785ee)) (q (w 0x42006c18d0d6a 0xda416a401181ae 0x1a606a806881af 0x75a0e5c39b0a49) (w 0x3440d8805f01ce 0x6e40a08084839b 0x46c06881cd00be 0x46e151800281a3))) (q (q (w 0x5061cc86210a55 0x29a0dcc52f06ce 0xc07a41cd853e 0x14a07ac13b039a) (w 0x5d41b38417021e 0x4ec07a81b880a7 0x154c04c84be81eb 0x154c05184be821f)) (q (w 0x1a2a0dcc5470a72 0x30406787370d5a 0x11412240cf8786 0x74400641cd84aa) (w 0xd9c003400d8d6a 0x65c33041d58782 0x1a0ebc18d0d4e 0x65c08c405380a6)))) (q (q (q (w 0x14c0b7818d02be 0x1c00f81d5031a 0x19da029c1d50c42 0x1bdc02941198456) (w 0x6c0b5802c80a7 0x14e0ea8052805b 0x14c0afc2a302e9 0x5ae056807480a7)) (q (w 0x65e0ba82a3000d 0xa8c0cb83670789 0x3d40b741d582ea 0x11e0c68367008e) (w 0xd9c32a82d10355 0x75c0fe416f831a 0xd9c15180f502de 0x11c0ea8175031a))) (q (q (w 0x1c5a07ac053032e 0xc7439b85f503a2 0x75407a85df0c42 0x5d40c683670546) (w 0x3d60298197008e 0x177c0b682630bc1 0x63402380f50276 0x14c0ba819706ce)) (q (w 0x5d20b6c31701eb 0x17840b68403056e 0x1c84023800d031a 0x1cda006c05301ea) (w 0x2ac06080cf0d2e 0x3e40238721001a 0x1c07a805306ce 0x195c060400782be)))))) (q (q (q (q (q (w 0x45c08f8689024a 0x1c2a006c1d10256 0x94c2ca4047817e 0x2ae12982b080a7) (w 0x33e1f985890c45 0x14bc07ac3990a55 0x57e1c98532822f 0x5b627d83a10a31)) (q (w 0x148c12980c50039 0x16dc08b401d86ee 0x12641d084a6818b 0x5a60b4811682df) (w 0x7c0a5c2930295 0xe8426c41758b5a 0x24c06a818d8996 0x5d408a85ad003e))) (q (q (w 0x264001806c803f 0x7e0ba8115003e 0x412049c1d90d09 0x340fa40d583a2) (w 0x360458385020a 0x24e14f809301aa 0x24c0be80df01a9 0x35406f800c81ab)) (q (w 0x3600f809302fa 0x7e295839f0a49 0x3ec2fa400d801a 0x3561c9852a8127) (w 0x3606a800d0a65 0x35a06ac15f0a55 0xa7c0e140d78632 0x41605f81ac81bf)))) (q (q (q (w 0x28a080c1010311 0x43c0dc40a38132 0x59416481fa821f 0x110c20082370072) (w 0xa3411c81f9083e 0x14620afc1ff0562 0xbc09940c98192 0x15c0b08147047a)) (q (w 0x95c022817b0c0e 0x11fc226841d07d2 0x31406a4133888e 0x804017861a818b) (w 0x16402b8161039a 0x11fc1f4841d088e 0xdfc1038239090e 0x5ec1a685910902))) (q (q (w 0x45c19d81870692 0x1142d68267001a 0xbe12a8169034e 0xf22022c34b022d) (w 0x1074334414785c2 0x11cc22681330352 0x45c19d802f0dfe 0x69c06a83a5001a)) (q (w 0x4ce0bd837702d2 0x7441da809303e9 0x1202049c0d502ba 0x3fc2fa415d84a6) (w 0x3540e883b508b6 0x3540e885f48313 0x1d74027812c832f 0x2c4293815d09ee))))) (q (q (q (q (w 0x2ec2ef81a102e6 0xda40c4827d032e 0xd341ab8353008a 0x7440d9805f0692) (w 0x3540068169022e 0x6c0b740458126 0x1bfc017806d015e 0x114c1fc8447087e)) (q (w 0x61c12982b108ba 0x9f41498115018a 0x16b404980d5001a 0xbe0b48045034e) (w 0x199402f82a704e9 0x40af41898b5a 0xad414481bd0882 0xdf437f82450562))) (q (q (w 0x16241ea844908a6 0x6340c483f30b02 0xcec05780a902de 0x13c2d68267022e) (w 0x4cc0d3400184a6 0x3140c3825302d2 0xd3400040a9808a 0x45c054806d0692)) (q (w 0x5a40d38093001a 0x11401780c5030e 0x6241a680ce8003 0x5ec00681170692) (w 0x408a80b100da 0xbc06281870126 0x60b48045034e 0x7611f81750039)))) (q (q (q (w 0x4c004814307f5 0x91407b80d3006e 0x10fc0b181610dfe 0x107422381ed0cca) (w 0x121c23f842d07f2 0xd3400e85d306fe 0x3408b81790692 0x69c027800102da)) (q (w 0x16dc0c3401d82d2 0x7606a8117003a 0x35408b85b70a61 0x60008510805f) (w 0xd2201bc16909cd 0x5e408b837f069a 0x1160178001006e 0x914009800901d1))) (q (q (w 0x7a421f86650cd2 0x10b41fc841d088e 0xcec022848708fe 0x740d1800d022e) (w 0x401b8179009e 0x94c2934001805e 0x354149802f0002 0x148a000c01f0cea)) (q (w 0x608b80010e52 0x12f2004c34d0c39 0x302006c061004e 0x24064401d8212) (w 0x42c23f81570c0e 0x409d813702f6 0x722004c5ad014e 0x1bf4035402780d2))))))) (q (q (q (q (q (q (w 0xde1cb84fc805f 0x133a017c02f033d 0xa840c04045811e 0xc8c29640618a46) (w 0x222034c3010436 0x10041f1406d8922 0x514007803b03f6 0xf9402b80590476)) (q (w 0x21c24183f30072 0xf9402c400f84ae 0x21c00783f3000a 0x5ec12b80410cbe) (w 0x6d409c8148801f 0x1de427640398366 0x144404d849c8077 0x124c05184a28113))) (q (q (w 0x14da047c49f0942 0x128c2a2855902ee 0x1314051854e8127 0x29a04dc5410ab6) (w 0x31633980a98842 0x16e400c80d10a59 0xe4410c80910a66 0x6bc2978511099e)) (q (w 0xa9c17f80c50b96 0x45c053831b04ce 0x31600381a30ce6 0xc6c17c406b80d6) (w 0x9cc1d083af0a56 0x13f415386670686 0xbc035836d0096 0xc6c17f402f818a)))) (q (q (q (w 0x12f41e4855a80d7 0x5ec31c40c589da 0x522020c0410d42 0x4740a740c988c2) (w 0x34637e852e819f 0x34e23784530309 0x45a074c7510e29 0x11e003804701d6)) (q (w 0x33e2a580cf0941 0xd4c07bc47103e1 0x74400380fd01f6 0xa8c01980748213) (w 0xce02381090c66 0x7cc0fa81010c5d 0x40605f81d1000e 0x116c1e3805501ed))) (q (q (w 0x3de05d81d1000e 0x3dc14981c50065 0x11c08481010166 0x173c14c80248067) (w 0x11c0e880b10072 0x3e423886f0804b 0x9600380250066 0xec0ae877909ed)) (q (w 0x12b404e855a8067 0xdfc2cd86688217 0x27604e8253092e 0x19a4027801b00d9) (w 0x42c04e84ed0946 0xee4098834d0066 0x40c02f827d0362 0x173c0a48173033a))))) (q (q (q (q (w 0x7cc0fa8039016e 0x11c05f81d10a46 0x212019c007004a 0x1de41fc80398c7e) (w 0x94c1bf848700db 0x574293409d8076 0x6c407f845b04fa 0x744291809d0262)) (q (w 0xcc057808b004a 0x1c0204ec00702e6 0x57427684a30036 0x3fc098845b04fa) (w 0x27402f867f0bc6 0x2bc04580250a46 0x27600381730066 0xec055806d08b9))) (q (q (w 0x9f4098863300be 0xd3430e834901fa 0x940238523013a 0xcc057808b000e) (w 0x10dc2b8403b82e6 0x1d84073875d02b6 0x4c41ea840b0362 0x21c32783f307ea)) (q (w 0x13dc256804f0036 0x148c0b9819d0076 0x94001804703a2 0xcc057808b000e) (w 0x12b43c9855a8077 0x59418e86f880db 0x1b405584ed009e 0xfcc2c083d508a6)))) (q (q (q (w 0x199401c406d800e 0xd041e2800700da 0xee4388805f04fa 0x3ec081863308b6) (w 0x177c38c80350262 0xcc04580af0076 0x11c0e885230006 0x5ec09b4033804a)) (q (w 0x63c02e815d00fe 0x47c39a80f68073 0x4040128719006a 0x11c01981090c66) (w 0x9437e81a0804b 0x2fc05d80470066 0xae41324025800e 0x19ec07180e1071a))) (q (q (w 0x1a740a480250182 0xd640e886fd000e 0xcc1df82f88067 0xd6434e80ef075e) (w 0x1bf401281d1000e 0x1c37e813c8067 0xf041df8214806b 0x2cc01580290f36)) (q (w 0x53438c81f300aa 0xcc1f08035017a 0x562014c0f903a2 0xae405a402b832a) (w 0x3840718125071e 0xf401580c10cf6 0x6cc0d880c900f6 0x940e880330052)))))) (q (q (q (q (q (w 0xae0a784a28053 0x33c0a780a30925 0xcc0b5802a8067 0x1a740a4808b01ce) (w 0x3e400381d10d36 0x1c415180b48057 0x6cc19a802b04e6 0x1c34e81490a46)) (q (w 0x49408981d10dfa 0xa434d80c10cf6 0xa430e86e3004a 0x1c62014c0070dfa) (w 0x1c34e81710382 0x704317402b83a2 0x193a019c00703ea 0x129201ac10d0bf2))) (q (q (w 0x124c2568135028e 0x12fa01dc3830036 0xd43ae80c702f6 0x1d8201ac03b0bde) (w 0x7c406383d502e6 0x21c089804307e6 0xd6003803b006a 0xdf4192834d0315)) (q (w 0xfcc1fa858907ae 0x13bc04382e1023a 0x18fc27b849709e6 0x22c19a80350e46) (w 0xa40e885230066 0x4a2019c629000e 0xd3c1f980e707aa 0xf1201dc0c7010e)))) (q (q (q (w 0x1c5417b834906ea 0x5540a98707029a 0x2cc33e81f30c5e 0x74400382a30066) (w 0x29a019c029004a 0xd241ba83c504e2 0x17f430e871505ee 0x5540a98707029a)) (q (w 0x1c0f9862f020a 0xf6014802503a2 0x10e1ab81390691 0x1c52023c31b0be9) (w 0xf1402381510636 0x744021837507ee 0x11e0148007004a 0x9f413486750bed))) (q (q (w 0x112422982430156 0xfcc2c086f90eba 0x22c39380870bde 0xa419a8033007a) (w 0x31202ac0070a46 0x1be42a9855705c2 0x642ed405d8ab6 0x694041405580aa)) (q (w 0xac401c845d07f2 0x9f4101406d800e 0x1b638a834d00da 0x22c39381d100aa) (w 0xcc02e8025007a 0x1c2918029066a 0x22c393806c80ab 0xcd4019805d007a))))) (q (q (q (q (w 0x74400385230052 0xd041ba406d804a 0x1c014861d0c42 0x6dc279406d80da) (w 0x115420e85890cd2 0x1b413e82b108ba 0x15408981f102e6 0xf4045872703a2)) (q (w 0x148c014803300ba 0x13aa02ac131000e 0x9bc15385f702ca 0x107422380830486) (w 0xac422e845307f2 0xdfc3b8406d80ba 0x1de4203826d08fe 0x4940f881730cd2))) (q (q (w 0x28c3ba4035806a 0x18741a680350966 0x4c402a806d04fa 0xf4045872703a2) (w 0x17401280470182 0x148c01483350066 0x14c2a54035800e 0xd3433a810f0136)) (q (w 0xac413e82690c3a 0xfcc2c0858908a6 0x6cc02f80830c86 0x1c9c0e88335006a) (w 0xcc02e803d0116 0xd600385230052 0xe638a834d0071 0x1682023c0070669)))) (q (q (q (w 0xf2c07383df0022 0x17c009801b0cfe 0x804002812d0076 0x16412282430062) (w 0x102c1f3844b00ae 0x5ec0b184190836 0x1be42a984ed097a 0xf404581d10ab6)) (q (w 0x148c01980290e4e 0xf12002c047000e 0x2d404782a70da6 0xc5c1e482df05ce) (w 0xcc01e8035018e 0x41406040118a46 0x4ac17381f101ca 0x44252401383a2))) (q (q (w 0xa40128013095a 0x6c01d4011806a 0x6c00785ea8063 0x1dc0188563001f) (w 0x7440088023016a 0xa4393803d0116 0x4602385230066 0xec00d80130925)) (q (w 0x940e88011097e 0x11c01e80350116 0xa9c0be80b48023 0x28c27580250026) (w 0xcc01e80350966 0x4400380050a46 0x1d3c0a88714800b 0x1c27340118bea)))))))) (q (q (q (q (q (q (q (w 0xc540dd82da8027 0x3a41a082d88047 0xb5a018c5f50e2a 0x39401180310632) (w 0x74409281f101ba 0xce17a82d68063 0x17f402f812d0186 0xc64060808b02e6)) (q (w 0xd40528718806b 0x3040e880430022 0x1400983350062 0xd601280070052) (w 0xd4095810503e1 0x940e880310182 0x1282018c0050052 0x153a007c0a3001e))) (q (q (w 0x3e00784ad0242 0x124c35f801b0bb1 0x24c00780358976 0x2d403b848f001f) (w 0x4c00282c70a46 0xa439380310116 0x8a01dc0430a5e 0x49c17581f101ba)) (q (w 0x940e8803b0182 0x8e0038335000a 0xee00283150b71 0x2f400e82bb0ced) (w 0x17d40118005062a 0x4f40e880250076 0xa8c21b803b0bea 0x940e880070046)))) (q (q (q (w 0x15f4008401d800a 0x14014802503a2 0x38c16b4011803a 0x8e18c812f01b6) (w 0x8c0f881730c9d 0x19c020402383a2 0x6c01a8495095a 0x37c01180cf005a)) (q (w 0x14bc01580e7035e 0x148c09880110d92 0x22c0028029004a 0x2b4151801d0062) (w 0x4600383350026 0x17d418c80310171 0x4400282a3004a 0x38c06b401183a2))) (q (q (w 0x1b24083871901b6 0x26c004807e8047 0x6c13e80870b02 0x1c9c291808f0072) (w 0x8c0604009866a 0x14ba011c0250086 0x148c0048023001e 0x14163802503a2)) (q (w 0xa4393801d0116 0x1dc0098007066a 0x123c0188011016a 0x260188011016a) (w 0xb7c15883810ab5 0x30c16b858908a6 0x199409683f30b02 0x148c2478335001a))))) (q (q (q (q (w 0x17c0b98013000a 0x54c38385fd038e 0x1c9c0aa861d04fa 0x7cc01480070c5e) (w 0x10c05381d10012 0x2401480070c5e 0x53409f400583a2 0x55431e861d0532)) (q (w 0x240f980070c5e 0x16002802903a2 0x16f438c80070d79 0xb5a004c005004a) (w 0x17d40d78193065e 0x30402183750b72 0x1c6400380f9024e 0x7cc0c183c50012))) (q (q (w 0x140e880250b7a 0x2bc05881988013 0x942de81f30306 0x26004800503a2) (w 0x3042fa81af0325 0x74409383130656 0x89c13e8080801f 0x1d4139804f0036)) (q (w 0x139c2968527093a 0x148c02f8009001e 0x22c38c8007037e 0x7cc0c180af0162) (w 0x140e880250b7a 0x56c2c680d28013 0x4609a8408801f 0x4e24b804f063a)))) (q (q (q (w 0x13c279800f09d9 0x4e0038013029e 0x14bc210839b019d 0x125c02780110d8e) (w 0x19fc0738007001e 0xf3a007c5e30262 0x1c00784f30706 0x128a007c67f01ce)) (q (w 0x4c00784ed0efe 0x19fc0738113000e 0x1a22007c5e30262 0x3c0cd81510e36) (w 0x60c004867f0bc6 0x7cc04580b1015e 0x9400285bd0e32 0x4f2002c52303a2))) (q (q (w 0x26429340098676 0x461b783c4801f 0x4e05386c90001 0x8fc150836b02fd) (w 0x8e1b5852e803b 0x14ba012c3690a5d 0xa9429740298ce6 0x9e19d80268057)) (q (w 0x14ba016c33b0151 0x27c293401d803a 0x18c29340318a22 0xe60268526806b) (w 0x12da01dc0170a4d 0x36006806f011a 0x12dc0068299001d 0x9840028048801b)))))) (q (q (q (q (q (w 0x1444292822b0586 0xa8c149806f0122 0x36022800d0116 0x73c0fa400f806a) (w 0x460088004807b 0xac2020c3190dd5 0x25c25b4043849a 0x14941ca8532808f)) (q (w 0x1362cb80aa8093 0x13e078805b01d9 0x13c01480eb01e9 0x1a6c138869480a7) (w 0xc64345845f0eae 0x154196863a80ab 0xbe4014839b0a4a 0x13c3a2837105a6))) (q (q (w 0xc640b380cb0182 0x642029c05301de 0x74c35683630082 0x16e4066803280ab) (w 0x13433240338632 0xcc077404d84fa 0x14c05e80bf00aa 0xbd416c4033809e)) (q (w 0xc5407780bb019a 0x9402086eb00ab 0x4a004c0530012 0x2402986eb0782) (w 0xc6402a40098066 0x260298009077e 0x14c00483630e5d 0x17c050804c8013)))) (q (q (q (w 0x9cc00885230a62 0xf041b783630c0a 0x52c293831d0dd6 0x14c273804f0012) (w 0x1bac1c880248013 0x26004853300a6 0x92c123826100a1 0x2618e80088023)) (q (w 0x6bc13d8621003d 0x4e1df83c30b56 0x4c1df83c30281 0x4c18d80f08027) (w 0x9635780f08027 0x149c25b80a30a45 0x19e408d82a90a4a 0x86400c83c100ca))) (q (q (w 0x16e400540338032 0xf6400780848083 0x103433a805f0b96 0x4440e5839b005a) (w 0x1a2c01980c70346 0x39c27380f50082 0x4c01280090a52 0xc19a400f805e)) (q (w 0x52c079827b0ce2 0x35400f8131035e 0x139c06380e70002 0x3c00980250052) (w 0x14b2001c0090a52 0x42016c06905c2 0x1492008c0230552 0xa9c29184b70146))))) (q (q (q (q (w 0x14c2011c2a90236 0xb606885b9005a 0xb4345822d0041 0xc2c682f908de) (w 0x83c10c80190222 0xa427380c701ce 0x14a40078013004a 0x8c29340038012)) (q (w 0xe00180098546 0x3e139829700e5 0x182009c1a3004d 0x8611f85310246) (w 0x42011c0950939 0xec01e84fd0026 0x96003808b0552 0x4c0ed870709f9))) (q (q (w 0xaa406080110006 0x49408f8527000e 0x5400b808b004a 0x4625b8023096e) (w 0xafc14c82950091 0x4402282a904c2 0x3400540138116 0x98400e82a9057e)) (q (w 0x362005c08b0022 0x2c006c66d00fa 0x42005c0110026 0xe40058035001a) (w 0x36018800b8016 0x2c006822b0111 0xaa4315820e801b 0x984018400d801a)))) (q (q (q (w 0x2c023800b001a 0x3600182fe8017 0x24107822d0171 0x3c0254011862e) (w 0x3e01b85330012 0x5fa009c0090431 0x2405c40158012 0x2e00585228013)) (q (w 0x22006c31b0019 0x1c400740098232 0x16002800e802f 0xaa007c14b01a9) (w 0x160407a84530086 0x5c01a8084803b 0x7200bc42100be 0x19d400b806b04fa))) (q (q (w 0xc29385230016 0xc006801e8007 0x14400380788007 0x5432e824d04c2) (w 0x2401083bf063a 0x4400585230006 0x28430987788007 0x14068813100be)) (q (w 0x35407a80010842 0xbc00684e7003e 0xc2938001847e 0xc6c007801e8007) (w 0x19c2001c0030012 0xfc32c801f00be 0x148c00a865d049a 0x8ac29380010016))))))) (q (w 0x127400683bf0436 0x6400d80130422 0x6 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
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
  intro h23 h61 h67 h69 h73 h79 h95 h97 h99 h101 h103 h105 h106 h113 h128
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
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
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u59 := (R u63 (R u61 Z3237 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R u97 (R Z3968 u79 79) 97)
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have good : Claims4 f s2577381 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u34 Z1803 34),Z3495,(R u1 Z9 1)⟩,⟨(R (R u15 Z746 15) u47 47),Z2331,Z3860,(R (R u15 Z746 15) u47 47)⟩,⟨(R u82 Z1113 82),Z2753,Z4055,(R u82 Z1113 82)⟩,⟨Z1413,(R (R Z3096 u59 59) u64 64),Z1413,Z1413⟩⟩,⟨⟨(R (R (R (R Z347 u67 67) u69 69) u79 79) u87 87),Z2027,Z3602,(R (R (R (R Z347 u67 67) u69 69) u79 79) u87 87)⟩,⟨Z792,(R u127 Z2414 127),Z3908,Z792⟩,⟨Z1223,Z2878,Z4078,Z1223⟩,⟨Z1444,(R u63 (R u61 Z3139 61) 63),Z1444,Z1444⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z2191 u47 47) u59 59),Z3697,(R u15 Z518 15)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2485 u128 128),Z3935,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u18 Z1290 18),Z2942,Z4122,(R u18 Z1290 18)⟩,⟨Z1504,(R u127 Z3258 127),Z1504,Z1504⟩⟩,⟨⟨(R u15 Z619 15),Z2256,Z3774,(R u15 Z619 15)⟩,⟨(R u82 Z1007 82),Z2652,Z3960,(R u82 Z1007 82)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u127 Z3045 127),Z4155,(R (R Z1364 u31 31) u59 59)⟩,⟨Z1541,Z3395,Z1541,Z1541⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u34 Z1917 34),Z3539,(R u1 Z101 1)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2342,Z3866,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R (R u23 Z1150 23) u31 31),Z2788,Z4061,(R (R u23 Z1150 23) u31 31)⟩,⟨Z1425,(R Z3119 u128 128),Z1425,Z1425⟩⟩,⟨⟨Z387,(R u103 Z2045 103),Z3617,Z387⟩,⟨Z815,(R u127 (R u103 Z2425 103) 127),Z3914,Z815⟩,⟨Z1227,(R (R Z2884 u55 55) u64 64),(R u97 Z4092 97),Z1227⟩,⟨(R u61 Z1466 61),(R u61 Z3187 61),(R u61 Z1466 61),(R u61 Z1466 61)⟩⟩,⟨⟨(R u15 Z525 15),(R Z2219 u105 105),Z3719,(R u15 Z525 15)⟩,⟨(R Z941 u17 17),Z2604,Z3944,(R Z941 u17 17)⟩,⟨(R u18 Z1299 18),(R (R (R Z2963 u105 105) u113 113) u125 125),Z4128,(R u18 Z1299 18)⟩,⟨Z1525,Z3318,Z1525,Z1525⟩⟩,⟨⟨(R u15 Z631 15),(R u61 Z2282 61),Z3800,(R u15 Z631 15)⟩,⟨(R u23 Z1038 23),Z2678,Z4039,(R u23 Z1038 23)⟩,⟨Z1371,(R u127 Z3055 127),Z4159,Z1371⟩,⟨(R (R Z1629 u31 31) u64 64),Z3439,(R (R Z1629 u31 31) u64 64),(R (R Z1629 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),(R u103 (R (R Z2006 u99 99) u101 101) 103),Z3560,(R Z164 u2 2)⟩,⟨(R u15 Z780 15),Z2354,Z3881,(R u15 Z780 15)⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R (R Z2805 u102 102) u114 114),(R u97 Z4066 97),(R (R (R u23 Z1155 23) u31 31) u55 55)⟩,⟨Z1430,(R u63 (R u61 Z3125 61) 63),Z1430,Z1430⟩⟩,⟨⟨(R u1 Z415 1),Z2065,Z3632,(R u1 Z415 1)⟩,⟨Z822,(R (R Z2458 u47 47) u64 64),Z3918,Z822⟩,⟨Z1235,Z2901,(R u97 Z4100 97),Z1235⟩,⟨(R (R Z1495 u95 95) u125 125),Z3221,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u79 79),Z2228,Z3756,(R (R (R Z559 u67 67) u73 73) u79 79)⟩,⟨Z970,Z2627,Z3950,Z970⟩,⟨(R u82 Z1323 82),(R Z2990 u50 50),Z4132,(R u82 Z1323 82)⟩,⟨Z1530,Z3327,Z1530,Z1530⟩⟩,⟨⟨Z654,Z2306,Z3829,Z654⟩,⟨(R (R (R Z1075 u69 69) u81 81) u87 87),(R (R Z2696 u100 100) u114 114),Z4045,(R (R (R Z1075 u69 69) u81 81) u87 87)⟩,⟨(R Z1393 u95 95),(R u127 Z3062 127),Z4163,(R Z1393 u95 95)⟩,⟨(R (R Z1654 u95 95) u128 128),Z3462,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨Z300,(R u103 (R (R Z2010 u99 99) u101 101) 103),Z3577,Z300⟩,⟨(R u15 Z784 15),Z2371,Z3902,(R u15 Z784 15)⟩,⟨(R u23 Z1190 23),(R u127 Z2843 127),Z4074,(R u23 Z1190 23)⟩,⟨Z1437,(R u63 (R u61 Z3135 61) 63),Z1437,Z1437⟩⟩,⟨⟨(R u1 Z426 1),(R u34 Z2122 34),Z3639,(R u1 Z426 1)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2474,Z3929,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1268,(R Z2910 u128 128),Z4118,Z1268⟩,⟨Z1500,(R (R Z3225 u125 125) u128 128),Z1500,Z1500⟩⟩,⟨⟨Z590,Z2235,Z3762,Z590⟩,⟨(R u18 Z984 18),(R (R Z2644 u99 99) u113 113),Z3956,(R u18 Z984 18)⟩,⟨Z1337,Z3004,Z4138,Z1337⟩,⟨Z1536,Z3337,Z1536,Z1536⟩⟩,⟨⟨Z681,(R (R (R Z2327 u101 101) u105 105) u125 125),Z3848,Z681⟩,⟨(R u18 Z1093 18),(R (R (R Z2747 u101 101) u113 113) u125 125),Z4049,(R u18 Z1093 18)⟩,⟨Z1401,Z3086,Z4167,Z1401⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3467,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u34 Z1811 34),Z3496,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z2332,Z3861,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R u82 Z1115 82),(R Z2778 u50 50),Z4056,(R u82 Z1115 82)⟩,⟨Z1418,Z3111,Z1418,Z1418⟩⟩,⟨⟨Z353,Z2028,Z3613,Z353⟩,⟨Z793,(R u127 (R u103 Z2416 103) 127),Z3909,Z793⟩,⟨Z1224,(R (R Z2880 u55 55) u64 64),(R u97 Z4082 97),Z1224⟩,⟨Z1447,(R u63 (R u61 Z3140 61) 63),Z1447,Z1447⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z2193 u47 47) u59 59),Z3703,(R u15 Z519 15)⟩,⟨Z917,(R Z2486 u128 128),Z3937,Z917⟩,⟨(R u18 Z1293 18),(R (R (R Z2959 u105 105) u113 113) u125 125),Z4123,(R u18 Z1293 18)⟩,⟨Z1512,(R u127 Z3260 127),Z1512,Z1512⟩⟩,⟨⟨(R u15 Z620 15),Z2268,Z3784,(R u15 Z620 15)⟩,⟨(R u82 Z1009 82),Z2664,Z4034,(R u82 Z1009 82)⟩,⟨(R (R Z1366 u31 31) u59 59),(R u127 Z3049 127),Z4156,(R (R Z1366 u31 31) u59 59)⟩,⟨Z1542,Z3412,Z1542,Z1542⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u34 Z1922 34),Z3540,(R u1 Z103 1)⟩,⟨Z777,Z2343,Z3868,Z777⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),Z2794,Z4062,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩,⟨Z1426,(R Z3120 u128 128),Z1426,Z1426⟩⟩,⟨⟨Z399,(R u103 Z2046 103),Z3618,Z399⟩,⟨Z817,Z2435,Z3915,Z817⟩,⟨Z1228,Z2889,(R u97 Z4094 97),Z1228⟩,⟨(R u61 Z1467 61),Z3196,(R u61 Z1467 61),(R u61 Z1467 61)⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z2222 u99 99) u105 105),Z3722,(R u15 Z529 15)⟩,⟨Z952,(R (R Z2616 u55 55) u59 59),Z3945,Z952⟩,⟨(R u18 Z1303 18),(R (R (R Z2964 u105 105) u113 113) u125 125),Z4129,(R u18 Z1303 18)⟩,⟨Z1527,Z3319,Z1527,Z1527⟩⟩,⟨⟨(R u15 Z633 15),Z2283,Z3816,(R u15 Z633 15)⟩,⟨Z1058,Z2680,Z4040,Z1058⟩,⟨(R Z1389 u95 95),(R u127 Z3056 127),Z4160,(R Z1389 u95 95)⟩,⟨(R (R Z1630 u31 31) u64 64),Z3445,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u103 (R (R Z2007 u99 99) u101 101) 103),Z3561,(R u1 Z205 1)⟩,⟨(R u15 Z781 15),Z2358,Z3895,(R u15 Z781 15)⟩,⟨Z1182,(R u127 Z2834 127),Z4068,Z1182⟩,⟨Z1432,(R u63 (R u61 Z3126 61) 63),Z1432,Z1432⟩⟩,⟨⟨(R u1 Z421 1),Z2067,Z3633,(R u1 Z421 1)⟩,⟨Z823,(R (R Z2459 u47 47) u64 64),Z3923,Z823⟩,⟨(R Z1260 u17 17),(R Z2906 u128 128),(R u97 Z4102 97),(R Z1260 u17 17)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3222,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u79 79),Z2229,Z3758,(R (R (R Z560 u67 67) u73 73) u79 79)⟩,⟨(R u18 Z971 18),(R (R Z2641 u99 99) u113 113),Z3951,(R u18 Z971 18)⟩,⟨(R u82 Z1325 82),Z2992,Z4135,(R u82 Z1325 82)⟩,⟨Z1533,Z3328,Z1533,Z1533⟩⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u79 79),(R (R (R Z2323 u101 101) u105 105) u125 125),Z3830,(R (R (R Z665 u69 69) u73 73) u79 79)⟩,⟨(R u18 Z1081 18),(R (R Z2697 u100 100) u114 114),Z4046,(R u18 Z1081 18)⟩,⟨Z1394,(R u127 Z3063 127),Z4164,Z1394⟩,⟨(R (R Z1655 u95 95) u128 128),Z3463,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u23 (R u15 Z308 15) 23),Z2011,Z3578,(R u23 (R u15 Z308 15) 23)⟩,⟨(R u15 Z785 15),(R (R Z2377 u102 102) u106 106),Z3903,(R u15 Z785 15)⟩,⟨(R u23 Z1191 23),(R u127 (R u103 Z2846 103) 127),Z4075,(R u23 Z1191 23)⟩,⟨Z1438,(R u63 (R u61 Z3136 61) 63),Z1438,Z1438⟩⟩,⟨⟨(R Z484 u2 2),(R u34 Z2126 34),Z3641,(R Z484 u2 2)⟩,⟨(R u82 Z906 82),Z2476,Z3930,(R u82 Z906 82)⟩,⟨Z1274,Z2912,Z4119,Z1274⟩,⟨Z1501,(R (R Z3226 u125 125) u128 128),Z1501,Z1501⟩⟩,⟨⟨Z598,Z2240,Z3763,Z598⟩,⟨(R u82 Z997 82),(R Z2645 u99 99),Z3957,(R u82 Z997 82)⟩,⟨Z1341,(R (R Z3015 u106 106) u114 114),Z4139,Z1341⟩,⟨Z1538,Z3339,Z1538,Z1538⟩⟩,⟨⟨Z701,(R (R (R Z2328 u101 101) u105 105) u125 125),Z3849,Z701⟩,⟨(R u82 Z1103 82),(R (R Z2748 u113 113) u125 125),Z4050,(R u82 Z1103 82)⟩,⟨Z1404,Z3091,Z1404,Z1404⟩,⟨(R (R Z1769 u33 33) u39 39),Z3488,(R (R Z1769 u33 33) u39 39),(R (R Z1769 u33 33) u39 39)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R u34 Z1814 34),Z3506,(R u1 Z92 1)⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z2333,Z3863,(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R u82 Z1120 82),Z2781,Z4059,(R u82 Z1120 82)⟩,⟨Z1421,Z3112,Z1421,Z1421⟩⟩,⟨⟨Z377,Z2029,Z3614,Z377⟩,⟨Z795,(R u127 Z2420 127),Z3912,Z795⟩,⟨Z1225,(R (R Z2881 u55 55) u64 64),(R u97 Z4084 97),Z1225⟩,⟨(R u61 Z1456 61),Z3177,(R u61 Z1456 61),(R u61 Z1456 61)⟩⟩,⟨⟨Z522,(R (R Z2195 u47 47) u59 59),Z3706,Z522⟩,⟨(R u23 Z934 23),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3938,(R u23 Z934 23)⟩,⟨(R u18 Z1296 18),(R (R Z2960 u113 113) u125 125),Z4124,(R u18 Z1296 18)⟩,⟨Z1514,(R (R u127 (R (R Z3263 u95 95) u125 125) 127) u128 128),Z1514,Z1514⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z2271 u100 100) u106 106),Z3787,(R u15 Z621 15)⟩,⟨(R u82 Z1011 82),Z2665,Z4035,(R u82 Z1011 82)⟩,⟨(R (R Z1367 u31 31) u59 59),(R u127 Z3050 127),Z4157,(R (R Z1367 u31 31) u59 59)⟩,⟨Z1551,Z3434,Z1551,Z1551⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u34 Z1923 34),Z3542,(R u1 Z104 1)⟩,⟨(R u15 Z778 15),Z2344,Z3874,(R u15 Z778 15)⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),(R (R Z2802 u102 102) u114 114),Z4063,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩,⟨Z1427,(R Z3122 u128 128),Z1427,Z1427⟩⟩,⟨⟨Z403,(R u103 Z2047 103),Z3619,Z403⟩,⟨Z819,Z2446,Z3916,Z819⟩,⟨(R Z1229 u87 87),Z2897,(R u97 Z4096 97),(R Z1229 u87 87)⟩,⟨Z1481,(R Z3203 u64 64),Z1481,Z1481⟩⟩,⟨⟨(R u15 Z530 15),Z2223,Z3724,(R u15 Z530 15)⟩,⟨(R (R (R Z964 u67 67) u81 81) u87 87),(R (R Z2619 u55 55) u59 59),Z3946,(R (R (R Z964 u67 67) u81 81) u87 87)⟩,⟨(R u82 Z1316 82),Z2965,Z4130,(R u82 Z1316 82)⟩,⟨Z1528,Z3321,Z1528,Z1528⟩⟩,⟨⟨(R u15 Z634 15),(R u61 Z2286 61),Z3823,(R u15 Z634 15)⟩,⟨(R (R (R Z1070 u69 69) u81 81) u87 87),Z2682,Z4041,(R (R (R Z1070 u69 69) u81 81) u87 87)⟩,⟨(R Z1390 u95 95),(R u127 Z3057 127),Z4161,(R Z1390 u95 95)⟩,⟨(R (R Z1631 u31 31) u64 64),Z3449,(R (R Z1631 u31 31) u64 64),(R (R Z1631 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u103 (R Z2008 u101 101) 103),Z3572,(R u1 Z206 1)⟩,⟨(R u15 Z782 15),Z2359,Z3896,(R u15 Z782 15)⟩,⟨(R u23 Z1184 23),(R u127 Z2837 127),Z4069,(R u23 Z1184 23)⟩,⟨Z1433,(R u63 (R u61 Z3127 61) 63),Z1433,Z1433⟩⟩,⟨⟨(R u1 Z423 1),Z2076,Z3635,(R u1 Z423 1)⟩,⟨(R Z825 u79 79),(R (R Z2460 u47 47) u64 64),Z3924,(R Z825 u79 79)⟩,⟨Z1262,(R Z2907 u128 128),Z4114,Z1262⟩,⟨(R (R Z1497 u95 95) u125 125),Z3223,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z565,Z2230,Z3760,Z565⟩,⟨(R u18 Z972 18),(R Z2642 u113 113),Z3952,(R u18 Z972 18)⟩,⟨(R u82 Z1329 82),Z2995,Z4136,(R u82 Z1329 82)⟩,⟨Z1534,Z3333,Z1534,Z1534⟩⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u79 79),(R (R Z2325 u105 105) u125 125),Z3831,(R (R (R Z666 u69 69) u73 73) u79 79)⟩,⟨(R u18 Z1083 18),(R (R Z2699 u100 100) u114 114),Z4047,(R u18 Z1083 18)⟩,⟨Z1395,Z3068,Z4165,Z1395⟩,⟨(R (R Z1656 u95 95) u128 128),Z3464,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u23 (R u15 Z314 15) 23),Z2025,Z3579,(R u23 (R u15 Z314 15) 23)⟩,⟨(R u15 Z786 15),(R (R Z2381 u102 102) u106 106),(R u97 Z3905 97),(R u15 Z786 15)⟩,⟨(R u23 Z1192 23),(R u127 (R u103 Z2849 103) 127),Z4076,(R u23 Z1192 23)⟩,⟨Z1439,(R u63 (R u61 Z3137 61) 63),Z1439,Z1439⟩⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u106 106),(R u34 Z2137 34),Z3642,(R (R (R Z507 u66 66) u73 73) u106 106)⟩,⟨(R u82 Z907 82),(R Z2482 u128 128),Z3931,(R u82 Z907 82)⟩,⟨(R (R Z1285 u73 73) u81 81),(R u61 Z2918 61),Z4120,(R (R Z1285 u73 73) u81 81)⟩,⟨Z1502,(R (R Z3227 u125 125) u128 128),Z1502,Z1502⟩⟩,⟨⟨Z610,Z2242,Z3764,Z610⟩,⟨(R u82 Z998 82),(R (R Z2646 u99 99) u113 113),Z3958,(R u82 Z998 82)⟩,⟨Z1343,(R (R Z3016 u106 106) u114 114),Z4140,Z1343⟩,⟨Z1539,Z3341,Z1539,Z1539⟩⟩,⟨⟨Z707,Z2329,Z3854,Z707⟩,⟨(R u82 Z1107 82),(R (R (R Z2751 u101 101) u113 113) u125 125),(R u97 Z4052 97),(R u82 Z1107 82)⟩,⟨Z1407,(R (R Z3092 u59 59) u64 64),Z1407,Z1407⟩,⟨(R u34 Z1800 34),Z3489,(R u34 Z1800 34),(R u34 Z1800 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u34 Z1916 34),Z3536,(R u1 Z100 1)⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z2341,Z3864,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R u23 Z1135 23),Z2783,Z4060,(R u23 Z1135 23)⟩,⟨Z1423,(R Z3118 u128 128),Z1423,Z1423⟩⟩,⟨⟨Z378,Z2031,Z3616,Z378⟩,⟨Z814,(R u127 (R u103 Z2422 103) 127),Z3913,Z814⟩,⟨Z1226,(R (R Z2883 u55 55) u64 64),(R u97 Z4086 97),Z1226⟩,⟨(R u61 Z1457 61),(R u61 Z3183 61),(R u61 Z1457 61),(R u61 Z1457 61)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z2217 u99 99) u105 105),Z3716,(R u15 Z524 15)⟩,⟨(R u23 Z935 23),Z2594,Z3939,(R u23 Z935 23)⟩,⟨(R u18 Z1297 18),(R (R Z2961 u105 105) u125 125),Z4127,(R u18 Z1297 18)⟩,⟨Z1516,Z3317,Z1516,Z1516⟩⟩,⟨⟨(R u15 Z622 15),Z2276,Z3792,(R u15 Z622 15)⟩,⟨Z1023,(R Z2673 u50 50),(R u97 Z4037 97),Z1023⟩,⟨Z1370,(R u127 Z3051 127),Z4158,Z1370⟩,⟨Z1606,Z3437,Z1606,Z1606⟩⟩⟩,⟨⟨⟨Z159,(R u103 (R (R Z2005 u99 99) u101 101) 103),Z3543,Z159⟩,⟨(R u15 Z779 15),Z2345,Z3875,(R u15 Z779 15)⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),(R (R Z2804 u102 102) u114 114),Z4064,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩,⟨Z1428,(R Z3123 u128 128),Z1428,Z1428⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z2063 u100 100) u102 102),Z3620,(R u1 Z414 1)⟩,⟨Z820,(R (R Z2456 u47 47) u64 64),Z3917,Z820⟩,⟨(R Z1231 u87 87),Z2898,(R u97 Z4098 97),(R Z1231 u87 87)⟩,⟨Z1490,Z3220,Z1490,Z1490⟩⟩,⟨⟨(R u15 Z531 15),Z2224,Z3745,(R u15 Z531 15)⟩,⟨(R (R (R Z966 u67 67) u81 81) u87 87),(R (R Z2620 u55 55) u59 59),(R u97 Z3948 97),(R (R (R Z966 u67 67) u81 81) u87 87)⟩,⟨(R u82 Z1319 82),(R Z2989 u50 50),Z4131,(R u82 Z1319 82)⟩,⟨Z1529,Z3325,Z1529,Z1529⟩⟩,⟨⟨Z643,(R u61 Z2295 61),Z3826,Z643⟩,⟨(R (R (R Z1072 u69 69) u81 81) u87 87),Z2691,Z4044,(R (R (R Z1072 u69 69) u81 81) u87 87)⟩,⟨(R Z1392 u95 95),(R u127 Z3061 127),Z4162,(R Z1392 u95 95)⟩,⟨Z1643,Z3460,Z1643,Z1643⟩⟩⟩,⟨⟨⟨Z287,(R u103 (R Z2009 u99 99) 103),Z3575,Z287⟩,⟨(R u15 Z783 15),Z2365,Z3901,(R u15 Z783 15)⟩,⟨(R u23 Z1187 23),(R u127 (R u103 Z2840 103) 127),Z4070,(R u23 Z1187 23)⟩,⟨Z1436,(R u63 (R u61 Z3128 61) 63),Z1436,Z1436⟩⟩,⟨⟨(R u1 Z424 1),(R Z2089 u33 33),Z3637,(R u1 Z424 1)⟩,⟨(R Z827 u79 79),Z2468,(R u97 Z3927 97),(R Z827 u79 79)⟩,⟨Z1265,(R Z2909 u128 128),Z4115,Z1265⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z3224 u125 125) u128 128),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z588,Z2233,Z3761,Z588⟩,⟨(R u18 Z982 18),(R (R Z2643 u99 99) u113 113),Z3955,(R u18 Z982 18)⟩,⟨(R u82 Z1332 82),Z2998,Z4137,(R u82 Z1332 82)⟩,⟨Z1535,Z3335,Z1535,Z1535⟩⟩,⟨⟨Z671,(R (R Z2326 u101 101) u125 125),Z3832,Z671⟩,⟨(R u18 Z1087 18),Z2730,Z4048,(R u18 Z1087 18)⟩,⟨Z1399,Z3071,Z4166,Z1399⟩,⟨(R (R Z1657 u95 95) u128 128),Z3465,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u23 (R u15 Z317 15) 23),Z2026,Z3582,(R u23 (R u15 Z317 15) 23)⟩,⟨(R u15 Z787 15),(R u127 Z2411 127),Z3907,(R u15 Z787 15)⟩,⟨Z1222,Z2859,Z4077,Z1222⟩,⟨Z1440,(R u63 (R u61 Z3138 61) 63),Z1440,Z1440⟩⟩,⟨⟨Z512,Z2170,Z3644,Z512⟩,⟨(R u82 Z910 82),(R Z2484 u128 128),Z3934,(R u82 Z910 82)⟩,⟨(R (R Z1286 u73 73) u81 81),Z2922,Z4121,(R (R Z1286 u73 73) u81 81)⟩,⟨Z1503,(R u127 Z3257 127),Z1503,Z1503⟩⟩,⟨⟨Z618,Z2255,Z3765,Z618⟩,⟨(R u82 Z1000 82),Z2647,Z3959,(R u82 Z1000 82)⟩,⟨Z1349,(R (R Z3017 u106 106) u114 114),Z4154,Z1349⟩,⟨Z1540,Z3352,Z1540,Z1540⟩⟩,⟨⟨Z713,Z2330,Z3858,Z713⟩,⟨(R u82 Z1109 82),(R (R (R Z2752 u101 101) u113 113) u125 125),Z4054,(R u82 Z1109 82)⟩,⟨Z1412,(R (R Z3094 u59 59) u64 64),Z1412,Z1412⟩,⟨(R u34 Z1802 34),Z3493,(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
