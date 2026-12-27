import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2522541 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 133055537627226) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12684992683) (lf 14832836821) (lf 3522881)) (node (lf 3422740499) (lf 12685090997) (lf 6510338139) (lf 3449251)) (node (lf 85232590831888008332066826) (lf 68723839311901) (lf 13577380161132188991568) (lf 138548935098396)) (node (lf 1876137) (lf 15638143177) (lf 3449251) (lf 12214599734))) (node (node (node (lf 4765048839) (lf 16242221170) (lf 4765048839) (lf 4765048839)) (lf 96768768688294) (lf 118761685926038) (lf 3539279)) (node (lf 17044108140563) (lf 101167352135830) (lf 106390194929471084095471648) (lf 10469212176)) (node (lf 103914386137229) (lf 35738222010417) (lf 13724904574675183108148) (lf 16241279006)) (node (lf 783718705347707014) (lf 5436448843) (lf 3473695) (lf 128655343566906))) (node (node (lf 1812062219) (lf 91880723694654925561987088) (lf 14564368537) (lf 3473761)) (node (lf 118207768879251) (lf 106115288719529) (lf 2007269) (lf 16912449552)) (node (lf 18144022470681) (lf 680003) (lf 1990891) (lf 1335392)) (node (lf 12416589993) (lf 62127843434573) (lf 3359023) (lf 14362001475))) (node (node (lf 25840603766799) (lf 100617462112403) (lf 68725718605909) (lf 3244397)) (node (lf 7969714099905612644488) (lf 1414163272303001626) (lf 1630362445917470762) (lf 133051108442136)) (node (lf 87045020344130017658339344) (lf 56630687883271) (lf 1139544861982818492) (lf 11677581358)) (node (lf 90068884532266470469812234) (lf 63228026183699) (lf 3211577) (lf 16912449614)))) (node (node (node (node (lf 1204363) (lf 835680) (lf 1204363) (lf 1204363)) (lf 1433647) (lf 16443416725) (lf 3227973)) (node (lf 5570453523) (lf 31339772796967) (lf 6376087639) (lf 3391869)) (node (lf 102814874558603) (lf 106115557187757) (lf 1990771) (lf 12214255646)) (node (lf 1026919682631073954) (lf 50033081294923) (lf 3383707) (lf 128655075131446))) (node (node (node (lf 11208351879) (lf 917606) (lf 11208351879) (lf 11208351879)) (lf 1450033) (lf 1777753) (lf 3424599)) (node (lf 47830836387863) (lf 35737953558581) (lf 106993846205060452603936802) (lf 12214255632)) (node (lf 8117414155484147122316) (lf 11806492703664571351088) (lf 16980549845) (lf 12214255651)) (node (lf 3288670247) (lf 7315529805) (lf 3178789) (lf 12885540928))) (node (node (lf 5033385995) (lf 97318457409704) (lf 51133398212635) (lf 3162467)) (node (lf 118209782145171) (lf 12416639129) (lf 1612345848116068390) (lf 95667712540696)) (node (lf 18144022437905) (lf 1745097) (lf 1925307) (lf 15704342563)) (node (lf 15637749897) (lf 53331750412305) (lf 3506479) (lf 15704342595))) (node (node (lf 43432789794827) (lf 8929043885775664726162) (lf 53332555767837) (lf 3408241)) (node (lf 1269787) (lf 12685107379) (lf 1941613) (lf 95667980976156)) (node (lf 352291) (lf 5436416071) (lf 8658067521) (lf 11677769774)) (node (lf 129205167055019) (lf 120410953375891) (lf 3391803) (lf 15369683030)))) (node (node (node (node (lf 1105927) (lf 16912449632) (lf 1105927) (lf 1105927)) (lf 25841409253391) (lf 47834326425623) (lf 3162439)) (node (lf 14161207443) (lf 1396146674501828630) (lf 6376054815) (lf 3359103)) (node (lf 120409073868939) (lf 103916399599773) (lf 1666395641519816754) (lf 14362001438)) (node (lf 30239724199943) (lf 58829174300683) (lf 3490065) (lf 105565599039546))) (node (node (node (lf 13356032135) (lf 133056611369066) (lf 13356032135) (lf 13356032135)) (lf 62125695688745) (lf 53332287332377) (lf 3391835)) (node (lf 47832446984211) (lf 31339772715033) (lf 1876069) (lf 14362001424)) (node (lf 17044242358287) (lf 106115288670369) (lf 16376463544) (lf 12886237248)) (node (lf 7046832169) (lf 44535523139599) (lf 3309861) (lf 12885729344))) (node (node (lf 11476885643) (lf 63225878454323) (lf 12765570287405265141786) (lf 3457383)) (node (lf 963870385950048390) (lf 12953526441) (lf 62129454243881) (lf 10201186328)) (node (lf 53330676293663) (lf 1630279) (lf 68727329235005) (lf 16241279011)) (node (lf 58827026571307) (lf 62128917192721) (lf 3162419) (lf 14630469710))) (node (node (lf 43433863667727) (lf 4094074931) (lf 105180088500219139439820828) (lf 3539313)) (node (lf 50031738724379) (lf 35738222026797) (lf 68726792478765) (lf 117658213859356)) (node (lf 1400995) (lf 7047094345) (lf 3162371) (lf 11677859886)) (node (lf 3288703019) (lf 5973385299) (lf 3522875) (lf 133055269191766)))) (node (node (node (node (lf 2617368583) (lf 15705350250) (lf 2617368583) (lf 2617368583)) (lf 1360112928808026126) (lf 12617996332616565440534) (lf 3342667)) (node (lf 99516339658901) (lf 101717107957911) (lf 53332555735073) (lf 3473791)) (node (lf 981886983751221386) (lf 139101174472877) (lf 134706483585203) (lf 1875998)) (node (lf 88858040197222780681601030) (lf 99740291233316286277107722) (lf 3277083) (lf 12483035194))) (node (node (node (lf 110511187370119) (lf 138554706460786) (lf 110511187370119) (lf 110511187370119)) (lf 62126769446957) (lf 119311441764505) (lf 3342685)) (node (lf 47832446984199) (lf 11511056563710483300376) (lf 958565) (lf 835600)) (node (lf 10551960966121102983182) (lf 106115489988768) (lf 2072819) (lf 14362632278)) (node (lf 11879653543) (lf 12322848423588720623630) (lf 3162411) (lf 12885819456))) (node (node (lf 112711552966797) (lf 63225610002451) (lf 53332555817045) (lf 3359083)) (node (lf 119307280507029) (lf 33539064487963) (lf 128108407095464) (lf 15369175064)) (node (lf 35736342700049) (lf 56629748359175) (lf 14020102025498824769596) (lf 100067235512366)) (node (lf 58827026554891) (lf 63227623530515) (lf 3408183) (lf 835662))) (node (node (lf 82209907429036952849072140) (lf 7852236853) (lf 139103053766813) (lf 3277173)) (node (lf 50029859659787) (lf 68723570860077) (lf 110016824881924623227781164) (lf 10469818396)) (node (lf 1384611) (lf 99135754527527676485877768) (lf 3260675) (lf 105565330604086)) (node (lf 7315267629) (lf 7852466261) (lf 3375425) (lf 15369715802))))) (node (node (node (node (node (lf 1138823) (lf 138553095848026) (lf 1138823) (lf 1138823)) (lf 11611234445) (lf 16443449557) (lf 3547567)) (node (lf 5570224147) (lf 16443187381) (lf 6510338135) (lf 3187075)) (node (lf 85232590957988797898440714) (lf 95509714816837451367415836) (lf 13577380161132188991536) (lf 286750)) (node (lf 1482925) (lf 14564270217) (lf 3482023) (lf 12214640694))) (node (node (node (lf 11208302727) (lf 16912449637) (lf 11208302727) (lf 11208302727)) (lf 96768768688270) (lf 972895731106496662) (lf 3277139)) (node (lf 30238247673875) (lf 101167352037526) (lf 106390194929471083827036192) (lf 245776)) (node (lf 6936696433977169445004) (lf 35738222010401) (lf 13724936101521842143284) (lf 16912449566)) (node (lf 819747502366670982) (lf 6241755211) (lf 3490079) (lf 12483166266))) (node (node (lf 2885804043) (lf 91882494582086001678942224) (lf 14564270233) (lf 3490145)) (node (lf 100615582834823) (lf 106115288719513) (lf 57731273252903) (lf 85772107743256)) (node (lf 18144022470673) (lf 811075) (lf 1990875) (lf 1876003)) (node (lf 11879653513) (lf 53331750412361) (lf 3408175) (lf 14630469699))) (node (node (lf 43432789811215) (lf 133602945179827) (lf 68725718605901) (lf 3342701)) (node (lf 7969822190145161576596) (lf 1414163272302936090) (lf 1630362445917274154) (lf 138548666662936)) (node (lf 106113677893785) (lf 98530627489893313900199942) (lf 25636634718) (lf 117659421818926)) (node (lf 102816082665643) (lf 102157552558725185994768402) (lf 3277113) (lf 119861129461846)))) (node (node (node (node (lf 1335435) (lf 15704342624) (lf 1335435) (lf 1335435)) (lf 26941189349415) (lf 1761367) (lf 3260741)) (node (lf 12013707411) (lf 31339772796951) (lf 6376087631) (lf 3416479)) (node (lf 120407060603019) (lf 106115557187741) (lf 64329148555315) (lf 12482723870)) (node (lf 1368103) (lf 58829174317131) (lf 3178761) (lf 12214730806))) (node (node (node (lf 13355835527) (lf 16241279078) (lf 13355835527) (lf 13355835527)) (lf 35737416622125) (lf 53332287348821) (lf 3490135)) (node (lf 47832447000599) (lf 31339772813337) (lf 106994141352965631956762658) (lf 12482723856)) (node (lf 8117414157133615890572) (lf 11806492703664571351072) (lf 16980549813) (lf 12482723875)) (node (lf 3825541159) (lf 7315628109) (lf 3195173) (lf 117660629778496))) (node (node (lf 10403029131) (lf 1466419) (lf 12765570287955625001034) (lf 3309923)) (node (lf 118209782145159) (lf 106115288703129) (lf 1612345298024710182) (lf 100065759117336)) (node (lf 53328528793625) (lf 1745101) (lf 1794235) (lf 15704809578)) (node (lf 8560118009301034123400) (lf 62127843434513) (lf 3522863) (lf 917571))) (node (node (lf 25840603750407) (lf 8929061900174174208146) (lf 68725987057741) (lf 3457393)) (node (lf 17044376608779) (lf 846779546229620890) (lf 68727060930667) (lf 100066027552796)) (node (lf 417827) (lf 5973286983) (lf 8657969249) (lf 15369355310)) (node (lf 8633913991695816810658) (lf 1089990970954121427) (lf 3440955) (lf 14362132566)))) (node (node (node (node (lf 1543577607) (lf 835685) (lf 1543577607) (lf 1543577607)) (lf 1360113478899417126) (lf 12617996333166656897094) (lf 3211591)) (node (lf 14161240211) (lf 1396146674501730326) (lf 6375989279) (lf 3383707)) (node (lf 981870491076804746) (lf 106115557138589) (lf 1666395641519685682) (lf 14630469662)) (node (lf 56628540203047) (lf 58829979607051) (lf 3162391) (lf 12482887738))) (node (node (node (lf 9740061028098951421958) (lf 138554169589866) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 35737416622097) (lf 53332287234073) (lf 3490139)) (node (lf 30238650327047) (lf 35737953542169) (lf 827491) (lf 14630469648)) (node (lf 52228882915351) (lf 869298094524989600) (lf 16376332472) (lf 639011)) (node (lf 3825541129) (lf 44535523106831) (lf 3326245) (lf 15369502784))) (node (node (lf 7453250302387237781643) (lf 63225475784723) (lf 14832853195) (lf 3178857)) (node (lf 1253401) (lf 12953526425) (lf 13282128667113555558440) (lf 117657945423896)) (node (lf 18143888220177) (lf 47834058006599) (lf 68726792364093) (lf 16241680498)) (node (lf 58827831877675) (lf 1728595) (lf 3309875) (lf 786510))) (node (node (lf 81605370723237347941498886) (lf 7852171315) (lf 105181121517887267174711324) (lf 3391859)) (node (lf 32437673615379) (lf 35738222026781) (lf 68727060930637) (lf 119857237147676)) (node (lf 1466531) (lf 7047159881) (lf 3187075) (lf 133052584837166)) (node (lf 4094009387) (lf 6241820755) (lf 3277117) (lf 138552827412566)))) (node (node (node (node (lf 4764852231) (lf 917605) (lf 4764852231) (lf 4764852231)) (lf 97318524510375) (lf 119311441748119) (lf 3359055)) (node (lf 117108525703317) (lf 101717107859607) (lf 53332287299617) (lf 3506559)) (node (lf 1286173) (lf 139101174472861) (lf 2007157) (lf 835614)) (node (lf 88859811084653856798556166) (lf 120410282221707) (lf 3359007) (lf 12483076154))) (node (node (lf 109962438189190) (lf 62126769446953) (lf 14564384969) (lf 3318163)) (node (lf 84023517438318590189256710) (lf 106115288719541) (lf 1876195) (lf 15704342544)) (node (lf 10551960966121102950414) (lf 106115221553312) (lf 2072811) (lf 14630469667)) (node (lf 12416524455) (lf 12322848423588720590862) (lf 3244331) (lf 133053792796736))) (node (node (lf 1171471) (lf 63225878437907) (lf 53332555817037) (lf 3391851)) (node (lf 119307817394327) (lf 33539064422427) (lf 1925227) (lf 10201382936)) (node (lf 53328528744465) (lf 56630687948871) (lf 14020102025498287898684) (lf 102266258800686)) (node (lf 58827831861259) (lf 63228026216531) (lf 3424567) (lf 15704342606))) (node (node (lf 82209907429036952849072136) (lf 12416622771) (lf 1135028616763703500) (lf 3309941)) (node (lf 50031738740763) (lf 68723570860061) (lf 70926084186217) (lf 128653330300956)) (node (lf 1417379) (lf 14564270279) (lf 3293443) (lf 12214452278)) (node (lf 4094009357) (lf 7852499029) (lf 3408193) (lf 14630568026))))) (node (node (node (node (node (lf 1204359) (lf 827488) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 14564368533) (lf 3178821)) (node (lf 3422773267) (lf 16443220149) (lf 6510338127) (lf 3219847)) (node (lf 102814874558611) (lf 95509714830349899516968988) (lf 13577380161132188794928) (lf 1335326)) (node (lf 1876141) (lf 15638012041) (lf 3514795) (lf 15369420854))) (node (node (node (lf 13355786375) (lf 16913309820) (lf 13355786375) (lf 13355786375)) (lf 96768768655502) (lf 118761685827734) (lf 3342675)) (node (lf 17044108140551) (lf 100617260679318) (lf 106390194929469984315408416) (lf 1335312)) (node (lf 8117414157133615939732) (lf 35738221944865) (lf 16980549875) (lf 11677319203)) (node (lf 819750800901554310) (lf 7315497035) (lf 3522847) (lf 133053390143546))) (node (node (lf 5033287691) (lf 106114751783085) (lf 1794139) (lf 3514795)) (node (lf 118207768879239) (lf 12953526455) (lf 1612345848116297798) (lf 10200793112)) (node (lf 35736342749213) (lf 11953940565911115726914) (lf 1990843) (lf 835619)) (node (lf 15637815465) (lf 62127843434569) (lf 3440943) (lf 786499))) (node (node (lf 43433863553039) (lf 102816619585683) (lf 68725718605853) (lf 3285391)) (node (lf 7969822190145161576584) (lf 1414162721943142426) (lf 1630361895557480490) (lf 10469228572)) (node (lf 10805805208) (lf 13423403142) (lf 8658067569) (lf 119858445107246)) (node (lf 96218878664843) (lf 102158438002440724053245970) (lf 3309881) (lf 14362083414)))) (node (node (node (node (lf 1335443) (lf 917600) (lf 1335443) (lf 1335443)) (lf 26941189349391) (lf 48934106587159) (lf 3293509)) (node (lf 10403111059) (lf 30239992635415) (lf 6376087583) (lf 3506557)) (node (lf 120409073885339) (lf 139101174472891) (lf 64329148424243) (lf 12885426206)) (node (lf 30239724216359) (lf 58829979639883) (lf 3244303) (lf 133053121708086))) (node (node (node (lf 11208417415) (lf 16912449638) (lf 11208417415) (lf 11208417415)) (lf 62125695688749) (lf 53332287348809) (lf 3211609)) (node (lf 30238650327059) (lf 35737953558569) (lf 106994141370980030466244642) (lf 12885426192)) (node (lf 18144022454295) (lf 11806492703664571285536) (lf 9298262528114529304756) (lf 12483584058)) (node (lf 2751782921) (lf 14832738507) (lf 3227941) (lf 119859653066816))) (node (node (lf 10403045515) (lf 32439284441139) (lf 12765570287955625000986) (lf 3342691)) (node (lf 819738705199775878) (lf 12953526453) (lf 1908841) (lf 102264782405656)) (node (lf 35736342749201) (lf 1876181) (lf 1135040162709586106) (lf 917539)) (node (lf 1400875) (lf 62128917192781) (lf 3178801) (lf 16241279043))) (node (node (lf 43432789794823) (lf 1482805) (lf 53332555702301) (lf 3482023)) (node (lf 32437673631771) (lf 1548349) (lf 62129722712141) (lf 102265050841116)) (node (lf 811043) (lf 7047028807) (lf 8657969217) (lf 11677777966)) (node (lf 8633913990596238000266) (lf 981902380739747986) (lf 3473723) (lf 128657222615126)))) (node (node (node (node (lf 2617319431) (lf 1876070) (lf 2617319431) (lf 2617319431)) (lf 1360113478899417102) (lf 12617996333166656897046) (lf 3424585)) (node (lf 14161436819) (lf 1396146124410372118) (lf 53332555800657) (lf 3408255)) (node (lf 981886983818403986) (lf 139101174472885) (lf 1666395090623021106) (lf 786462)) (node (lf 56628003266567) (lf 99739700883462732043010058) (lf 3211543) (lf 117660227125306))) (node (node (node (lf 9740205152083657170950) (lf 16241279088) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 62126769446959) (lf 12691760790363645214744) (lf 3539291)) (node (lf 47830836371463) (lf 35737953443865) (lf 860261) (lf 786448)) (node (lf 86441664234464075638292494) (lf 106115490054320) (lf 134155989614776) (lf 1335374)) (node (lf 7046897705) (lf 43435743043599) (lf 3211559) (lf 12885737536))) (node (node (lf 95118293049483) (lf 32439284424723) (lf 990912328639266970) (lf 3309929)) (node (lf 84122774184073) (lf 1531963) (lf 13282160193960214593576) (lf 119856968712216)) (node (lf 53328528777233) (lf 56630151028807) (lf 14020102025498824900700) (lf 16912449571)) (node (lf 32438747488267) (lf 50033618231379) (lf 3326259) (lf 827470))) (node (node (lf 11678113930) (lf 4094107701) (lf 121510733455517) (lf 3424627)) (node (lf 50029859659795) (lf 68723839311931) (lf 68727060930605) (lf 10469769244)) (node (lf 1859747) (lf 5973286921) (lf 3195139) (lf 138550143057966)) (node (lf 7315234859) (lf 7852433491) (lf 3309885) (lf 14630518874)))) (node (node (node (node (lf 2617434119) (lf 1876080) (lf 2617434119) (lf 2617434119)) (lf 97318524477583) (lf 118761685926086) (lf 3457359)) (node (lf 954862087250813074) (lf 100617327796375) (lf 106390194929471084095537232) (lf 3539327)) (node (lf 103914386186389) (lf 9298010295745849426076) (lf 68727329415253) (lf 15704342558)) (node (lf 100617059377319) (lf 128657491853515) (lf 3408159) (lf 15369453626))) (node (node (lf 1138699) (lf 62125695639569) (lf 119311441666201) (lf 3375457)) (node (lf 84023517546404981246148614) (lf 101717107974297) (lf 1908965) (lf 917520)) (node (lf 10551960965571011592206) (lf 581699) (lf 2072795) (lf 14631067738)) (node (lf 11342766217) (lf 12322848423038629232654) (lf 3309867) (lf 138551351017536))) (node (node (lf 17043571204107) (lf 92487031301390908245950482) (lf 68725987057755) (lf 3457387)) (node (lf 119307817394325) (lf 32439015923739) (lf 59930564976683) (lf 128653061865496)) (node (lf 53330676293657) (lf 47834057990151) (lf 16980549853) (lf 105564793733166)) (node (lf 90067113590792198824411146) (lf 50033618214931) (lf 3473719) (lf 917582))) (node (node (lf 1204243) (lf 12685058227) (lf 1135028616763703452) (lf 3342709)) (node (lf 50031738707987) (lf 68723839311925) (lf 62129722695729) (lf 10469900316)) (node (lf 1417385) (lf 15638012103) (lf 3326211) (lf 117659958689846)) (node (lf 7315365933) (lf 14564368595) (lf 3473729) (lf 128657491050586))))) (node (node (node (node (node (lf 1335431) (lf 1876064) (lf 1335431) (lf 1335431)) (lf 11879686285) (lf 16443482325) (lf 3195205)) (node (lf 5570256915) (lf 1499191) (lf 6510338079) (lf 3375485)) (node (lf 120407060603027) (lf 106115557187765) (lf 13577380161131920359472) (lf 11677319198)) (node (lf 1876149) (lf 1663051) (lf 3547567) (lf 12214648886))) (node (node (node (lf 10134610055) (lf 15704342630) (lf 10134610055) (lf 10134610055)) (lf 96218677297294) (lf 118211594469526) (lf 3359063)) (node (lf 30238650343447) (lf 1515577) (lf 63229100089443) (lf 11677319184)) (node (lf 8117414157133615939724) (lf 35737953509409) (lf 16443662517) (lf 11678277678)) (node (lf 1384489) (lf 6241787981) (lf 3244321) (lf 138550948364346))) (node (node (lf 2885902347) (lf 106114751783081) (lf 51133398278171) (lf 3539297)) (node (lf 118209782161559) (lf 12416639145) (lf 1612345848116297766) (lf 10939990040)) (node (lf 53328528793629) (lf 1679561) (lf 1925339) (lf 1335398)) (node (lf 15637881001) (lf 62128917192783) (lf 3457327) (lf 1876035))) (node (node (lf 25840603750411) (lf 133603213631667) (lf 68725987057749) (lf 3375473)) (node (lf 7969822190145161560200) (lf 103916399648939) (lf 1062978719843958954) (lf 10940022812)) (node (lf 319523) (lf 1646665) (lf 8658067553) (lf 11677728814)) (node (lf 102816082649227) (lf 120410953392339) (lf 3359035) (lf 14362124374)))) (node (node (node (node (lf 89070240874630) (lf 16241279072) (lf 89070240874630) (lf 89070240874630)) (lf 26941189316623) (lf 48934106488855) (lf 3342661)) (node (lf 12013723795) (lf 1396146674501828646) (lf 6376054863) (lf 3539325)) (node (lf 120409073868947) (lf 103916399665309) (lf 1666395641519816786) (lf 639006)) (node (lf 56628003282983) (lf 50033081278475) (lf 3457297) (lf 138550679928886))) (node (node (node (lf 13355901063) (lf 15704391786) (lf 13355901063) (lf 13355901063)) (lf 35737416622121) (lf 53332287348761) (lf 3359067)) (node (lf 47830836371475) (lf 35737953558553) (lf 133056209641634) (lf 638992)) (node (lf 18144022454287) (lf 11806492703664302850080) (lf 16376463576) (lf 12885426211)) (node (lf 3825606697) (lf 44535523139655) (lf 3260709) (lf 12885688384))) (node (node (lf 11476787339) (lf 63225610018867) (lf 12765570287955624935450) (lf 3424615)) (node (lf 963853893275631750) (lf 106115288604825) (lf 62129454243913) (lf 105563317338136)) (node (lf 53328528793617) (lf 125358554317000) (lf 2072701) (lf 1335408)) (node (lf 32438747504683) (lf 62128917192777) (lf 3211569) (lf 14362001486))) (node (node (lf 43433863536647) (lf 3825639475) (lf 68725987057693) (lf 3506545)) (node (lf 50029859676187) (lf 35738222026805) (lf 62129722712109) (lf 10469621788)) (node (lf 1368227) (lf 5973352521) (lf 8657838145) (lf 128654538260526)) (node (lf 1417261) (lf 1089990970819895442) (lf 3506491) (lf 14362214486)))) (node (node (node (node (lf 1543626759) (lf 15704342629) (lf 1543626759) (lf 1543626759)) (lf 1360113478899384334) (lf 12617996333166656798742) (lf 3195211)) (node (lf 86321931657363) (lf 101717107957927) (lf 53332555800609) (lf 3441023)) (node (lf 981886983818403978) (lf 106115557073053) (lf 16443662515) (lf 827422)) (node (lf 56628540137479) (lf 99740291179273090748661770) (lf 3244315) (lf 119859250413626))) (node (node (node (lf 92919001325703) (lf 16912449648) (lf 92919001325703) (lf 92919001325703)) (lf 62125695688721) (lf 14564384981) (lf 3244381)) (node (lf 47832447049751) (lf 11511025036863824265240) (lf 893029) (lf 1875984)) (node (lf 10551960966121102983190) (lf 106115490054304) (lf 15571026104) (lf 14362001443)) (node (lf 7046766601) (lf 12322848423588720623686) (lf 3309863) (lf 128655746220096))) (node (node (lf 112710479093899) (lf 63225878470707) (lf 1810525) (lf 3342697)) (node (lf 101715094462613) (lf 33539064487979) (lf 15638012073) (lf 10201333784)) (node (lf 53330676293661) (lf 56630687899719) (lf 14020102025498824900668) (lf 16912769148)) (node (lf 58827831894059) (lf 63227757764691) (lf 3359031) (lf 1876046))) (node (node (lf 11678113926) (lf 7852204085) (lf 121510733389981) (lf 3178869)) (node (lf 32437673615371) (lf 68723570860085) (lf 110016824868412175078228012) (lf 15369207836)) (node (lf 10773348927599370633250) (lf 7047028745) (lf 3227907) (lf 102266795671606)) (node (lf 4094042157) (lf 6241853525) (lf 3350935) (lf 14630559834)))) (node (node (node (node (lf 4764917767) (lf 16241279077) (lf 4764917767) (lf 4764917767)) (lf 792729753094504590) (lf 972895731106496662) (lf 3490127)) (node (lf 1237015) (lf 101167352135846) (lf 106390194929471084095537184) (lf 10200743952)) (node (lf 121508719763613) (lf 1581121) (lf 68727329415221) (lf 917534)) (node (lf 100617059360903) (lf 1679437) (lf 3440927) (lf 12483084346))) (node (node (lf 1812045835) (lf 62126769446929) (lf 14564384921) (lf 3408225)) (node (lf 100615582834835) (lf 12416639157) (lf 1941733) (lf 16241278992)) (node (lf 1318945) (lf 614467) (lf 2072763) (lf 786467)) (node (lf 15637749927) (lf 53331750412365) (lf 3326251) (lf 639043))) (node (node (lf 17043571204103) (lf 102816619602099) (lf 53332555816989) (lf 3178861)) (node (lf 6789122479188201341064) (lf 1414163272303001642) (lf 1630362445917470794) (lf 10201464856)) (node (lf 53330676293649) (lf 56630151012359) (lf 16980549821) (lf 11677491246)) (node (lf 90068884478223274941366282) (lf 63227757748243) (lf 3522871) (lf 16241279054))) (node (node (lf 1812127763) (lf 16443154611) (lf 1135028616763637916) (lf 3252619)) (node (lf 50031738707979) (lf 68723839311917) (lf 62129722499121) (lf 133051376877596)) (node (lf 1482921) (lf 13490512009) (lf 3350935) (lf 119858981978166)) (node (lf 11879686315) (lf 16443416787) (lf 3506497) (lf 14630649946))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20ee35a82370ecd 0x1d7227bc4b709ed 0x1ab241ec237047e 0x1a9e41e86a7046a) (w 0x20f61e38485076d 0x166a41fc0610429 0x21062fc859b8d26 0x193c2e2c6810b89)) (q (w 0x211634985f89087 0x17fa300c5870c01 0x211e2d1832f0b0a 0xd3a424c0fb0f31) (w 0x1a4c2e0484b887a 0x54424384a28b83 0x1fec07d879e909b 0x21462cd863c909f))) (q (q (w 0x1a442b148538276 0x1a4c34845898b12 0x215e2b188558c7a 0x1a4c2f348598946) (w 0x216e1e886a28bcf 0x160c328485d8e3e 0xa8242fc4cb0ca3 0x1a4c3334861854e)) (q (w 0x161c2d248638d22 0x1646322859090cb 0x84a0f4c1e9044d 0x170433348678326) (w 0x21ae11a832e90d3 0x1a72436c69b0ac5 0x16962d285630b0e 0x21be2e3866d0b41)))) (q (q (q (w 0x1bca438c2f30df9 0xa82439c32b05e6 0x120c3f14875813e 0x12243fa48778902) (w 0x4e243bc8770fca 0x75c10a487981f6 0x5440a686b490f7 0x16a434185d090fb)) (q (w 0xca22e8c17704ba 0x29c09d487f85ea 0x19fc30448818296 0x220e23883450c6e) (w 0x18fa442c43f0a6d 0x190a443c6890d16 0x222e2ff88898c8a 0x187a30ec66d0c39))) (q (q (w 0x16042ed461f8c8a 0x214642884a08b03 0x2236344868b0bf5 0x18f4317c6930c5d) (w 0x17a634585e8911f 0x15a440848918b3a 0x1cf639e800e9127 0x3a44ac62f0d0d)) (q (w 0x1d0400747318e62 0x1cb6396800e8e83 0x16cc1a2857f0c1d 0x1a5e34b8562912f) (w 0x171a21cc4391095 0x17f410b884b8b06 0x121424787e49133 0x45c00481149137))))) (q (q (q (q (w 0x1c3c24887ce822b 0x1a4c2eb41179136 0x18a634086288baf 0x1a4c313489b8b3e) (w 0x141c2c386708c4f 0x171c33686988ce3 0x227610b85c78ac6 0x88a44fc5870b95)) (q (w 0x91419c41e583ca 0x18f2451c3191143 0x1a2c34446278c4e 0x168e2c285a2914b) (w 0x622453c43f0a65 0x1a142d548a9837e 0x12822f0c1770bc2 0x6222c2c5850c86))) (q (q (w 0xd1239cc7e90e72 0x1d5c0c448ab8c0a 0x15fc2d94757904a 0x1494299457f82ee) (w 0x130429388a88b67 0x22a60b785330a6e 0x22b610b85c10c79 0xcb2445c88b0659)) (q (w 0x1a4c30d48af9132 0x18c2458c63d0c37 0x18742d048b38d16 0x17162e285da916b) (w 0x14dc14281c50311 0x1c1a2edc2050a66 0x1a4245bc7610926 0x21162b1832d108a)))) (q (q (q (w 0x211c09d43018602 0x1cd639a800e908f 0x202a45cc4a70e39 0x21bc09d48bb894e) (w 0x5bc0d0486f842e 0x9fc28b826a8343 0x1c6c07686f8917b 0x191434d48bf8f3e)) (q (w 0x23062d2813a8d37 0x230e25e84c10a61 0x1fd2462c5830cd5 0x231e37a881108ca) (w 0x19d232cc6930cb1 0xf9c20f46758d02 0x1dfc0c987fa9193 0x17162e282189197))) (q (q (w 0x16a4466c6830ae1 0x764467c1770002 0x121438748d183a2 0x1a2c33948d3890e) (w 0x235e0eb821891ab 0x15c62b985710001 0x7b22b9c8a50cd1 0x1a2c2e1466983fe)) (q (w 0x161e2c385f091b3 0x12ba2f8c1930995 0x1f4a0bac1750976 0x17f2257c7150926) (w 0x234c25744bb8b06 0x12ee25d866a895f 0x107e21c80c1083d 0x19722c1c8d90ce5)))))) (q (q (q (q (q (w 0x814111465d8cda 0x95c170466b8402 0x196e345865a8ce7 0x161c16f48d38bb2) (w 0x21a6434821491b3 0x236e3b882330d79 0x236a46ec209046a 0x13ac2ad48db8d4e)) (q (w 0x2386275850491bf 0x14ba327c6810c9d 0xa0c29648e38a36 0x1eda472c52f0a6e) (w 0x238a473c7b5094e 0x133429b48e3899a 0x14cc0e384d891d3 0x71429b41c78a5e))) (q (q (w 0x23b632e84e291d7 0x6822e5c6710b95 0xa94338c2a10376 0x1b1e363800e91df) (w 0xd1400088cd0c09 0x93412a88ce8c0b 0x15418b8122919b 0x5e60bc800e91e3)) (q (w 0x23ce29784c111c9 0x14c247ac2670549 0x131c15388f7899a 0x225c0bb48f98526) (w 0x159c2b787bc912f 0x222e445849e91f7 0xd2e23e834b08fd 0x19ba23ec3d10945)))) (q (q (q (w 0x184354447f8c8a 0x23f613082a08cdf 0x203247fc68b0b39 0x215c24f49018ade) (w 0x241645986949207 0x1174483c5630896 0x1812484c4810ace 0x14521c4c389071e)) (q (w 0x12721c7c4e505ba 0x22c61e383b91162 0x128a485c4eb09bd 0x4da486c4170c4e) (w 0x58c19b490f81f6 0x18c647f86309223 0x23fe07d844f121e 0xf561ee83d50c09))) (q (q (w 0x244e1c680ef089d 0x1b0a48ac0ed026d 0x127a48bc69f0286 0x186248cc44d111e) (w 0x41cb857d0bee 0x11fe23f8642872f 0x190e26783cf0a01 0x226e20a889b0275)) (q (w 0x140248dc56b0ee1 0xf1c3b8491d878e 0x24860dc81a0923f 0x18aa48dc91b0ecd) (w 0x105c34dc5630d36 0x24962d2890e9247 0x240a493c6950ac5 0xc2c488492988ba))))) (q (q (q (q (w 0x1a2434586949257 0xd12344c5550ac6 0x1a1c2ab460f8c1e 0x1a56446855a8d17) (w 0x248a315c6450c55 0x161c34e488d816e 0x24b62b182e51247 0x177a497c3650839)) (q (w 0xa4434e85df8c06 0xbc21046038ac6 0x574481402f883a 0x24ce13d85329263) (w 0x14da49ac5df0529 0xbc49749378852 0xa8401681a0925f 0x223c2504939853e))) (q (q (w 0x24f605b81369277 0xa7a431c8630ac5 0x244150493f8582 0x182630483449283) (w 0x250e28085730aa9 0x12724a2c2c50545 0x18f4250485790ae 0x252607d82e4928f)) (q (w 0xb4c48885db0675 0x54436486e90eba 0x10a409f814b028e 0x1a4c31e849d0942) (w 0x1c9c22e85630d22 0x6fc26c45db8ed6 0x1a4e07d844e8d23 0x158a306c60d0689)))) (q (q (q (w 0x10dc49746e9891a 0x18ce32286328e4f 0xa42322c9230ac5 0x1914170476b816e) (w 0x1ba442a84a08c8b 0xbb419a46e988ba 0x158c482844c90ab 0x248e1ad83b6920b)) (q (w 0x4e24a5c35b1079 0xabc197494d80c6 0x25461628532929f 0x692135c17304d5) (w 0x130429641a582de 0x9a60b982688a5b 0x7b20f5c17103d5 0x5bc0d141ed82e2))) (q (q (w 0x136625e84d88347 0x236a45ec1731179 0x5c433448db863e 0x24062b689008cd3) (w 0x21320efc16903bd 0xcfc1cc484d8ade 0xe5619f83948733 0x134a0f0c16903c1)) (q (w 0x12d426a44d3896a 0x148e25c852289ab 0x972290c4b90a41 0x59c0cc425d82d6) (w 0x13e625b84f88333 0xf921f1c34107c5 0x5a40ee43e58682 0x66e0b3819a83bb))))))) (q (q (q (q (q (q (w 0x12aa1b1c33d06c5 0x5b425444ab82da 0x12b60b684ac8953 0x243a440c4871101) (w 0x15ac23e490f891a 0x17460b585d088fb 0xe5a458c56b1161 0x5a44684397867e)) (q (w 0x2436241890c91a3 0x222a1c4c33f0711 0x1204494488b8ade 0xf561a083d49253) (w 0xc0248cc4811231 0x121c37443018ad2 0x254e0a4890e8dd3 0x22bdc57b0001))) (q (q (w 0x15d4000457d8afa 0x15de2bb80008aeb 0x5da000c5790001 0x16ac0bb45798b52) (w 0x16ae2d681768b53 0x5da2d6c5af02ed 0x181c1a241778b62 0xd1630583448b5f)) (q (w 0x158a1bcc61506f1 0x1a642b145b18d3a 0xde634083788ac7 0x19222c7c66d0b1d) (w 0x1a0c30846078d06 0x164e34185928c17 0x185a2dcc6830b71 0x1a142ba46118d0a)))) (q (q (q (w 0x16a634285a88aeb 0x15da2d7c6850b5d 0x19fc2d545778cfe 0x182633f86088b57) (w 0x16b2000c6650001 0x19941a245ad8cca 0x15ee31d857a868b 0x16fa306c63b0c19)) (q (w 0x17dc2ea45bf8bee 0x15f62fb857c8bab 0x3a0b7c16f001d 0x5cc007417182e2) (w 0x5ee0bd800e82e7 0x3a2fbc705001d 0x1d4c00746158e8e 0x18ee3a7800e8c2f))) (q (q (w 0x3a324c6e7001d 0x1a9400746658e96 0x1e0038188801f 0x622005c00b0311) (w 0xd0c255400d801a 0x12a61a184a88313 0x6221a1c3430959 0x12cc25441898966)) (q (w 0xd0e25983428953 0x24f2255c56910fd 0x121445844ad8922 0x19fe24688fe8cdb) (w 0x2232340c5671251 0x159c37446838922 0x106409883bc8d0b 0x22cc314861d08a2))))) (q (q (q (q (w 0x1a6649386970ac6 0x68234ec38d1245 0x1c0b940238046 0xbcc19546a58016) (w 0x1404888ee8dcf 0x1c162c485f88dd3 0x138a3a3c8630a09 0x12ec282474b85b6)) (q (w 0x1d3e45a81388977 0x1dc4485865d0ac5 0xbfc2bf47538ede 0xd741a9860490ff) (w 0x22c64598926911b 0xfb2477c4651225 0x12ec19643ed8122 0xf2c3a783b88977))) (q (q (w 0x74c44b474f80c6 0x2186125886091ff 0x1d1a42ac2a710a9 0x168c09b474789d6) (w 0xbb419c492390da 0x180419549298452 0x25561538336927b 0x1562382c7050655)) (q (w 0x27c212450d8a1a 0x2566055841492af 0x143a43ac24b10e9 0x183432a495b8a36) (w 0x13d427988968cab 0xcdc102824889e7 0x218c280495d8676 0x2586275850092bf)))) (q (q (q (w 0x11324b1c3d30841 0x1ba24b2c0ef08ca 0xb0c48846e9812a 0x241e1c6890692cf) (w 0x215a4b4c8890939 0x7240724857878e 0x25b62bf866292d7 0xcaa1c7c38f08a1)) (q (w 0x13ac2aa496f82ba 0xd441e9841c92e3 0x2441f749738896 0x10924bac425083a) (w 0xe8c1db4977818e 0x5c2be4979874e 0x25ee1dd83b7008a 0x18de304863708e5))) (q (q (w 0xe624bec3130015 0x25fe1dd83b7008a 0x137a4c0c3510849 0x195a4c1c3ab0746) (w 0x214409b49858afe 0x26262fc832e930f 0x104a4c5c2f51089 0x27c4b1498d86b6)) (q (w 0x26461e98512931f 0x19f24c9c267053d 0x11d41a749958afe 0x16ec0ef447588ee) (w 0x161443644778b56 0x265e16283348b0b 0xbec25088870ab5 0x9ec135488788de)))))) (q (q (q (q (q (w 0x10624ccc2a50546 0xd3a4cdc3df015e 0xd3a21bc43b086e 0xcea220c4430882) (w 0x151c3b2444385a6 0x267e2968532933b 0xcaa4d0c2d30a6d 0xbd419649a385ea)) (q (w 0x147c1288510934b 0x1da42df857f03ba 0x14742aa49a78e4a 0x13444d3860f08ce) (w 0x1384280850503e2 0x13ac1c8838b0c86 0x1da43b88753078e 0x1a1c33384a70ebe))) (q (q (w 0x196c34b86750b12 0x1dd43b6876f124e 0x14f44ce87670ee6 0xafc29847538eca) (w 0xfcc307499d8a56 0x26a627f855a934f 0x1a4036857d0c31 0xd6c4cd83bb12fe)) (q (w 0x15e42dc81dc9357 0x1a5c33a850e935b 0x15544718500935f 0x18fc4528641118a) (w 0x1c1c48f85da91c7 0x176e3b387530eea 0x5fc296491f8a76 0xf842be49b189b2)))) (q (q (q (w 0x183c3ad838f03b6 0x1da422d84590a7e 0xe3e27287250ebe 0x16f438380fb03b9) (w 0x113c1f080470af6 0xd540fa838f120e 0x131427284df06be 0x19d432d876d094e)) (q (w 0x1a5c49386330c9e 0x1dcc392875f10da 0x1d4c48f876f071a 0xf8626685db0ece) (w 0xb14364896f0eb9 0xb5c12b87590592 0x14dc28d82a70a22 0x139429f875b0a5e))) (q (q (w 0x19d432d876d094e 0x162434b89270bf2 0x247c3b7838d0ee6 0xf842ed87670ea6) (w 0x176e17a888a87c3 0x1dc2364c88f089d 0x1c9622e870790ae 0x1d4c3b383e10852)) (q (w 0x1d6e1ed898c8eb3 0xf8421487070ecd 0xd7c1aa838e87c3 0xe3a383c4a7071a) (w 0xef426583c30032 0x1dd41f08707076e 0x1dbc1c684a70eb2 0x193c33a865b123e))))) (q (q (q (q (w 0x1a5c493861f0c66 0x1d4c3b3876d10da 0x1a6c3ad438f8ee6 0x1a6e053813687c3) (w 0x1c1e20e837d125d 0x1d9a3a9c2c90a65 0x1d92392c4290e4a 0xe3c39287598a86)) (q (w 0x1d6e1e389608e4b 0xe3c29c87250ee9 0x1d762a0876e8e4b 0x199c3b387710eb6) (w 0xe3c26687750b12 0x1554275875c8ebf 0x1c943af852f0a36 0x1a1c3b3845d071e))) (q (q (w 0x1d643b887750b12 0xe3e1c78539071e 0x24e22aac3090669 0x16a42e7472584ce) (w 0xd2429481c68eb3 0x1d7621789588a53 0x1d7e28d82a70a69 0x109a3b2c47f0a09)) (q (w 0x16bc309476787a6 0x8e411d857e8ed3 0x1dbe05b813a8edb 0x140a3b8c26f0ba1) (w 0x14c419a84cd0452 0x215e16283368eeb 0x19ee306867b0a41 0x243a445c9950a41)))) (q (q (q (w 0x76c272491f816e 0x258628d851292b3 0x10524c6c47f0a0d 0xf6c209499587b6) (w 0x2a41ed889a9367 0xe3e1c787609137 0xb8a3b0c52b0a65 0x246c1c749b58b0e)) (q (w 0x246e2a188e4871f 0x14c44dbc4030a59 0xf443b2847c9373 0x5fc0c182488ecb) (w 0x26f6078844c9377 0x5ba4dfc4cd0a0d 0x782048c02d0122 0x176a4e0c5790b72))) (q (q (w 0x73411145db88ba 0x1a5634a89a49387 0x271607980f70af9 0xbf419582770ab1) (w 0x8ac1178578938f 0xbbc159832a9393 0x3ec364849c9397 0xe5e02283968d93)) (q (w 0x89a4e6c0890ba1 0xfb2334c2250cd2 0x15bc43643ed87fa 0x3bc2468138939f) (w 0x23944d881c693a3 0x14d628d853491cb 0x24620e80910849 0x21a22e5c5cb042d)))))))) (q (q (q (q (q (q (q (w 0x2042434c8e103ae 0x23c0b949b19216 0x10841bd836493a7 0xfa61f4837b884e) (w 0x89a4eac1f3119d 0x1b524ebc17102de 0x75c40549d982ba 0xf4435849db8f32)) (q (w 0x6540c788ce93bb 0x238423f84a4831f 0x129611b86aa832b 0xd8a467c2570a25) (w 0x144a3b4c33d0ed2 0x227c10949df91aa 0x278e12b828e93c3 0x10924a7c235129d))) (q (q (w 0x85a4f2c38106fa 0x10a44c049e780ca 0x27ae0c9880893d3 0x27b612682f705bd) (w 0x1a8a4f7c4a70a21 0x1aba4f8c06500e2 0x27c64f8870f00c2 0x141a45bc8b7071d)) (q (w 0x1c446049f38796 0x27ae4f5878093eb 0x1ebc386814f0d59 0x1c3c07686ee93ef) (w 0x3b437e49f98f26 0x71a4fdc7a30e3e 0x27da0e3c52f097a 0x159428049fd90fa)))) (q (q (q (w 0x28061e383b893ff 0x27f438681570dc9 0x24762b5891c93fb 0xbd446cc8d90b61) (w 0x1ea4038870c9407 0x7742bd85bc940b 0x2c0038616940f 0x9140034a099042)) (q (w 0x9143524a0b848e 0x8040f64a0d848e 0x28460d1821e941f 0x1c0b8816f0441) (w 0x15141344a138016 0x34509426985d6 0x1c00585f69427 0x285638c800d0e32))) (q (q (w 0x1c005800d0e61 0xd6c3d547318f66 0x6ec1104a178f6a 0xe40704a198382) (w 0xf241e887dc9437 0x117422f8700943b 0x28861c683b6943f 0x287c379846f1005)) (q (w 0x288e2538786943f 0xcea463ca1f118d 0x13ac38e4a1f85a2 0x108401780cc944b) (w 0x9c0168224944f 0x14cc1c086909453 0x1a4429b4a2b8a62 0x28ac29684030692))))) (q (q (q (q (w 0xdd400a80348807 0xdd61e384a0802b 0x7b6112804f03d9 0x7040dd817d1432) (w 0x28b618683348377 0x24c6257856f1261 0x14ac2b082810a61 0x28c61c6844e945f)) (q (w 0xfbc4ba800506c9 0x1594275895e9467 0x176e25785da92bf 0x1c4a51ac1d709c1) (w 0xb142aa4a3788ba 0x23ec44987ae9473 0x129c42f85629127 0x246018809090bf))) (q (q (w 0x9aa51dc2c50a6d 0x146613f8519012a 0x1f3a51ec38d1065 0xa7a51fc6d1085e) (w 0x14641504a4184fe 0x202c21786dc9487 0x1b84217880e948b 0x91418c8334948f)) (q (w 0x13e02782209493 0xa8c14f808f04d5 0xc5c1898a149497 0x13e0278224949b) (w 0x293e52582e9053d 0x14da34dc1410d35 0x2432528c41d06fa 0xc2c19b490d86b6)))) (q (q (q (w 0xdfc01d4a5385a6 0x1a8c0af871494ab 0xf1c3bd487d90fa 0x106c1f64a578f16) (w 0x106e25e869087db 0x52348c87d13ed 0x58c5294015835a 0x26962b489a4835b)) (q (w 0x2382349c48d0d25 0x3435248e18aca 0x237e2b288de8d4b 0x244a4cac4891329) (w 0x122c34e49138916 0x259624689648d3b 0x23ba4a6c4931299 0x123443c48ef8916))) (q (q (w 0x266e248899a90f3 0x273a248c4910edd 0x15ac1ba476f890e 0x25be2b7896e86eb) (w 0x14a24e7c43b14a1 0x12e433d434d869a 0x19ee2b5875a8a53 0x281a1f0c48b07c1)) (q (w 0x230c515475b82d2 0x250e2b2894293ef 0x13ca3a7c4930e9d 0x15ac3b244f3896e) (w 0x271e2b489c68ecb 0x63a44dc48d1135 0x15940ca418f82ce 0x1a662498698832b)))))) (q (q (q (q (q (w 0x26aa471c56511c5 0xc03b49ab8926 0x15ac321407580ea 0x120e241875c80ef) (w 0x2802321c4891365 0x12141ba475d890a 0x246e29e891a86eb 0x241a4a7c56d129d)) (q (w 0x159c44349078916 0x262e2b4898a910f 0x21a24d9c5691405 0x163403948698aca) (w 0x67c4cc4a018aee 0x281e507821e9407 0xcd2507c4a7098d 0xf4c1bd4a2b8576))) (q (q (w 0x9ac00281a094a3 0x29661b2842494a7 0x296e31f88a511bd 0x66252ec9f70545) (w 0x261426941998b6a 0x26161ab83d489a7 0x297e35a83cb0fa5 0x2986298827f0541)) (q (w 0x282c005800d13ad 0x18524ebc245048e 0x914505800b001a 0x26543f24a63848e) (w 0x1392532c80f0fea 0x2340894a67871a 0x29a61ed850e8227 0x29ae39281b91325)))) (q (q (q (w 0x5ba536c25f0d49 0x1552537c00b001a 0xffc2964a71848a 0x29d60f989ac94e7) (w 0x17ca53bc0630ef5 0x91c19a45f38b5a 0x1d641204a7985a2 0x296e52d83748eb3)) (q (w 0x1a8a53dc0a50af9 0x15cc470415582aa 0x97c175457391be 0x56c351430f861e) (w 0x29fe2148a3a94fb 0x14cc540c38109b1 0xebe1d7870e9507 0x2a1601480270545))) (q (q (w 0x2a1e133825f0a59 0xc3a544c19f044d 0x234150430f8212 0x1a8a046c26505d6) (w 0x16a40cc4a8b846e 0x16a61ad870e8333 0x28ea546c0c90541 0x5543724a8f9372)) (q (w 0x2a4612b829082ab 0x26dc29683ff005d 0x2c00686c69527 0x1b1e36c80070db2) (w 0x2a5603185a510f1 0x5c6006800702e1 0x3400580070e69 0x64c3bd4a978fae))))) (q (q (q (q (w 0x98414f4a998fb2 0x2a6e07686f284c3 0x84a54ec13910f2 0x14c22c1c5110b06) (w 0xe343fa45258a4a 0x3ec54d4a9f8fa6 0x28d4469828e9537 0xe3433f48d38326)) (q (w 0x95c25388d28cff 0xe941fa865491a7 0x14441b681b109aa 0x131c26584e50a2a) (w 0x129c0eb88d30426 0x177432e86511096 0x95c14785d911aa 0x1943ef45d98326))) (q (q (w 0x2dc05386d28bbb 0x1ddc0eb87888cab 0x34003874091a7 0xc0484aa18016) (w 0x3c407d86e48123 0x2a9607786ec9547 0x195436580a90ef9 0x64c05386da8cab)) (q (w 0x5240a586b48d97 0x2aa6005800e954f 0x1852550c8071541 0x2054005800d000e) (w 0x2aae18a83368c2b 0x16c2504c00d1411 0x15942b149e193c2 0x2abe05b8292955b)))) (q (q (q (w 0x85c109804313a9 0x2ace15383329563 0x4e42c0813f051e 0x2ad617682db0d2e) (w 0xcb234dc0ed0d35 0x95414a4ab7846a 0x77a55dc07f1573 0x2af616f82e1008e)) (q (w 0x12e40d5827702ed 0x2b06162829e957f 0x2b0e40885651019 0x211a532c62b14c9) (w 0x85a423c23300c2 0xf6c4674ac5831a 0x14842ea867c919f 0x1f8a2eac27304ba))) (q (q (w 0x2b263f98ac78a7a 0x12f626084bd0a5d 0xee41ad838d104d 0x1a9c3dc4acb8776) (w 0x13ac51a46a791ba 0x2b361ad83ba91bb 0x21fa306c4670c19 0x544388487f85fa)) (q (w 0x2b463b6867c959f 0x1a1c4d4c9a90b09 0x126446f4ad38b12 0x1a1c2fc82f5134a) (w 0x238256ac66711c2 0x9dc2944ad793ba 0x155c195846b08ce 0x183a56cc4eb11be))))))) (q (q (q (q (q (q (w 0x14a256dc46b08ce 0x1a2448183cd07f2 0xbf43b68adb0b0a 0x199c343807715b2) (w 0x2b6627585890bf2 0x2b4613b8ad10a41 0x183256ec23f0d61 0x1424525460d88d6)) (q (w 0x2b86257858895bf 0x13da571c64b0311 0x141c28183cd03ea 0x2b9e03887ce95cb) (w 0xdd43e74ae98e22 0x2bb60c987ea95d7 0x2bbe28285530941 0x2bc616b84fd09c1))) (q (q (w 0x1282579c65d09c1 0x11bc3784af588ba 0x2bde176830b11be 0x216257cc0f70ae1) (w 0x2bcc55649dd93ba 0x26d42d84afb89d6 0x262c56c87ee936b 0x1cdc3f387c10fd6)) (q (w 0x2b660a884870ad2 0x1c1624381510e09 0x1f9257ec4af1365 0x2bfe17a85690e0a) (w 0x5444ee4b018e22 0x15a421484af0fca 0xd0c1b584c49607 0x13fc3268adb109a)))) (q (q (q (w 0x262c2ab85590eda 0x54431e86870ca2 0x12bc3f285890ac6 0x15a439b87e70f82) (w 0x14dc28d84cd05ea 0xa9c1548b030a66 0x1c443f587ef1602 0x2c063d5877d0a12)) (q (w 0x1624548813305c1 0xbd42b485d70bce 0x180a099c7f104ae 0x2af2096c645025a) (w 0x262c0f885ab0b76 0x16c44d981510b0e 0x1cdc3f384af0fca 0xcaa2d5c2f50ad2))) (q (q (w 0x4cc2fc8117025a 0x95c38882f50ad2 0x16aa08bc77d0fe2 0x82408b82ad0552) (w 0x1df43f882570e22 0x1f9208bc7ab1602 0x1c4428487ab15b2 0x188c1f1412d822e)) (q (w 0x144428a85ad0a3a 0x23540e980f301f6 0x15a449389b30c8a 0xab415484af05ea) (w 0x1f9c3f584a715fe 0x95c38887ab0e6e 0x45c096877d0fe2 0x5443f241178f2a))))) (q (q (q (q (w 0x19141458922825b 0x21dc07d86448267 0x16122d5c7110fc6 0x137422745bb8792) (w 0xc5c39c45d78ab6 0xce416589d69367 0x195402d81631222 0x1fa63f4890f10f2)) (q (w 0x4e4171805b1385 0xc5c16787389387 0x244256cc3390676 0x2b6457fc3130596) (w 0xf442b94ad982c6 0x15ce11487ef0d62 0x270e43285871385 0x270c34788df0fdd))) (q (q (w 0x1f9407d845d0ae6 0x15042a187e30fda 0x1f942b385b08ae7 0xbec37887e910ca) (w 0x1f8c43b857305da 0x1c4408b87950a86 0x91c12287388ae7 0x77a3f4cad915fe)) (q (w 0xdcc27a860f0b7e 0x141416f83f708d6 0x21642c288e10a0e 0xf4407b88c50b0e) (w 0x1f943228aad0b62 0x15943f387c1095e 0x82411487ef0d62 0x1fc43be871104ae)))) (q (q (q (w 0x62c10f48778f2a 0x220414a805b15b3 0x1fa40e686d30caa 0x177c2c386f105be) (w 0x19142d880ed10ca 0x95c25787e50ace 0x1c4443b877d0fe2 0x222457748778f2a)) (q (w 0x2ab443683d1118a 0x1ac42b284af0fca 0x180a577c2290fde 0xa9c25787e50ace) (w 0x1fa432a8aef066a 0x21dc17682fb0de2 0x1df43f882570e22 0xc4c4d948778f2a))) (q (q (w 0x45c2b988769367 0x1bc43f486d28ae7 0x1f9443bc1470296 0x45e08b87110ae6) (w 0x15ce29382cd0a65 0x2bbe2b283d115e9 0x1f941e8846f0b09 0x15c257ac565095e)) (q (w 0x11744c34b018166 0x2c0e2b3848701f6 0x14960e281c10a49 0x2c1608b85390fe5) (w 0x88c11080290345 0x68e4a687ce8053 0x1fba583c9c30b61 0x117c4de4b098ada)))))) (q (q (q (q (q (w 0x1f942b788449617 0x8a43d58b0d895e 0x2c461fa8522961f 0x2b405980430ae1) (w 0x3ec4878879125a 0xcbc1568579158e 0x1dbc2d885a30c02 0x1f0425787e50ade)) (q (w 0x95c3f987370fce 0xbc4114877d0fe2 0x2c3c38887ab05de 0x21e402d8222961f) (w 0x21b449685a3039a 0x14f43f18b0901f6 0x1eac3be87f104ae 0x2c3c3ca81170fe6))) (q (q (w 0x1c4408b8795095e 0x146c4c84b05960a 0x1c440968b049323 0x254c3f1412d8f56) (w 0x1fa423c86d30caa 0x16962d2894c88f3 0x10a425787650fc9 0xcdc274813f0a66)) (q (w 0xc5429582cd0ac2 0x91c12286b10e72 0x16123b2c7ef0452 0x117c2b584af07a2) (w 0x21dc3f786b10fca 0x1fcc18d86f10fca 0x1fcc563812d022e 0x180a4a9c711022e)))) (q (q (q (w 0xb4c3f8865504ae 0x254c19a8539054e 0x1e543b2877d0e22 0x1fbc3f2856b095e) (w 0x1d9609681170fe6 0x11e437880ed0345 0xf44250864710ca 0x15ac25784570d62)) (q (w 0x1c443f288770fde 0x1fcc3b2812d0f2a 0x2cc09d4117822e 0x3cc07b857100d6) (w 0x1dbc09989c90b46 0x4b60a88705108a 0x4b609682a90e09 0x1f9c3e084af0fca))) (q (q (w 0x15a43b1877d0e6e 0x1c443f987ab05ea 0xd0a099c1170f2a 0x7c10c84cb03ae) (w 0x181c2c980bb002e 0x278c12682551392 0x7e0c9828f0526 0x131c265836d09a9)) (q (w 0x95455d86448177 0xa520d1c5b10bbe 0x86223cc2190262 0x45c3b18ae715da) (w 0x1df42b385b1113e 0x3cc57c44d58fe6 0x1bc40d389b28b27 0x4fc0a388cd0666))))) (q (q (q (q (w 0xb7409e81390166 0x12bc39b87e70f82 0x13f405d41a78fca 0x9dc1a18557098e) (w 0x15ec32985790c96 0xa3c05981af0ae2 0x8a416981a7052a 0x1f0444082170da6)) (q (w 0x7540eb87370fce 0x227c43685a3039e 0x162434385b10bbe 0x64c0d186970c9e) (w 0x2b9c3f28567095e 0x69e284877d0fd6 0xccc2bc82291589 0x2cc09f82d30ae2))) (q (q (w 0x4f409c86d3015a 0x1cdc3f387c11102 0xbb417b82db15ce 0x168c44f81a70ca7) (w 0x4cc3be886d0b62 0x73c0ea87f30ace 0x1e5425787e509aa 0x15e20d3c1170ec6)) (q (w 0x6440c684d58b26 0xb7c4f6847905f2 0x161c2ef889f125a 0x151c2d547058b62) (w 0x95c38281d70fda 0x1c443e087e70e6e 0x7540e786530ace 0x16c42d1889f0e0a)))) (q (q (q (w 0x69c3f8825710da 0x1f0425787e50ace 0x1d8c3be87370fce 0x4cc3ca87f3022e) (w 0x2b458041338e22 0x16ae1a184c6834f 0x7a329c1d711b1 0x7e2b7832912de)) (q (w 0x5c10b82350fdd 0x7540e781770af6 0x1fc412b82df052a 0x7c15682a90a72) (w 0x180444f85df0c9e 0x16c434b81a30bd2 0x1f9c3e08927025a 0x1f942b784af0e6e))) (q (q (w 0x1d8c3ca877d0326 0x7e3d58133022e 0x4b62888b110a29 0x15fc303867d0952) (w 0x7c3f541a38af2 0xfe41fd8918803f 0x20c28985231592 0x75416d80170af6)) (q (w 0x15fc10982170cfa 0xab4191832102ee 0x1fc412b89e3052a 0x235444f85df0a72) (w 0x1f040c989270b62 0x12bc2a787370fce 0xbbc17887e50ade 0x1e543d5801f0fd6))))))))) (q (q (q (q (q (q (q (q (w 0x4cc08b87630efa 0x7560988710803f 0x75410b82370d61 0x1fc412b8673052a) (w 0x17a444f85df0a72 0x1df40c989270b62 0x1e543f587ef0ad6 0x4cc08b8763095e)) (q (w 0x19c2bd45238fca 0x73c109476580d6 0x8620fbc1f710ef 0x4ca0eac92d03aa) (w 0x227c0ea48d98a72 0x182c1b141d58b62 0x2b941e383cf0cbe 0x182e2b584c90a0e))) (q (q (w 0x2ac42f180a30571 0x5c30584d10b5a 0x28e13a8193042e 0x8a41068ab50e21) (w 0xa540ea81d70146 0x193c33381f713c6 0x16242d1889f0bbe 0x15ac43685b10d2e)) (q (w 0x23643f882570fde 0x1cdc3f387c10326 0x45c3b1877d0f2a 0x1f9425781330a9e) (w 0x1fac291801f063e 0x28e32a8710803f 0x18bc45285d705c5 0x45e2fc85fb0bce)))) (q (q (q (w 0x117408b85410fd9 0xe34349411781f6 0x270c3f686350267 0x8a43ca80fb0a82) (w 0x12bc22e8117134a 0x1e543f982f50ade 0x45e3e787e502a2 0x45c0eac5430fc5)) (q (w 0x7de1ba87ee822f 0x148e15f82c70e71 0x17ee2d7862d0869 0x175208bc1170e21) (w 0x11342ac83f50112 0x17a445988a505c2 0x117407d88790b3a 0x1d8c3e7807103aa))) (q (q (w 0xa1c3888151022e 0xbd43f2856f095e 0x142400f87950fe6 0x45e0eb82de8113) (w 0xe641aa83c3076d 0x21120eac6190c1e 0xbd458645d5895e 0x2af2305c7950fe6)) (q (w 0x16fc3b6863584a2 0x119c3e781d511b3 0x161c07b80fb08d6 0x16c45838ad30c3a) (w 0x1cdc3f387c1155a 0xbd43f2856f095e 0x8a426d87630fe2 0x1fcc30587eb0472))))) (q (q (q (q (w 0x1c443f780890f2a 0x12bc2c48ad48113 0x1fb43ca87e50ade 0x2b743f787f30112) (w 0x8d44c540898fde 0x12bc3ca87ef0c17 0x2263d580890fe6 0x24664fb827f0805)) (q (w 0x1f943d58acf0111 0x243c43a82e08113 0xcb42fc859b0bce 0x129c28a45e781f6) (w 0x1314010857a92a7 0x139427e8393098e 0x4b412d82d709c2 0x8ec3b681770cfa))) (q (q (w 0x193c197832b1396 0x1a5c2fc865b11aa 0x1f8c2538589124e 0x1fac29c853d0fe2) (w 0x15bc39b87e70f82 0xa9c3f687950a9e 0x148c0f782c90da6 0x14ac5414523803e)) (q (w 0xf344d3496f933a 0x10a42bf88591206 0x14444d7853704a2 0x133426784d103de) (w 0x27dc26387390a36 0x1f04525818b033a 0x1fc400f87370fce 0x1a5c327892711aa)))) (q (q (q (w 0x25ba4d3c7950fd6 0x1fc425389a702fe 0x12bc00f87eb0a72 0x14ec3f685230fca) (w 0x15bc25787630fde 0x148e04487ab0fca 0x2224b6c96d09f1 0x19f409649a78a76)) (q (w 0x63c2bf825b1367 0x21ec10981ab008a 0x2354425832f09ca 0x249c2b185f90cb6) (w 0x1f043f884a70b12 0x14e40eb87370fce 0x1fac42282f105de 0x1fb43f782350a9e))) (q (q (w 0x12bc3ca8523134e 0x2243d587e50ade 0x2263d587e5159e 0x63e2bf86570175) (w 0x9f613e8281053d 0x2732291c07110f1 0x67452549a784de 0x8cc03282149387)) (q (w 0x214e42984a2939b 0x4a2541c3c70d79 0x165c08142038406 0x8941c741038aee) (w 0x8a402d818b041e 0xc0e2f98302841f 0x15621c7c9190545 0xaa42bc459788ba)))))) (q (q (q (q (q (w 0x1a403681028be7 0x25864b08532956b 0x20da55dc0631181 0x1c3a562c5670ad6) (w 0xe1401d45bb8b76 0x287454186ae870b 0x187c20783ba9507 0x2b1e43688591182)) (q (w 0x1f42564c407150d 0x19bc3844acf8792 0x195405586c48cdf 0x33c1514ad38816) (w 0x2b96038813a95ab 0x5c2422c2351089 0x103422641718016 0x64c44e440d8c66))) (q (q (w 0x21b42068922913b 0x111c20a440d9206 0x21b448189230c56 0x20864108a08888f) (w 0xdd2504c16f053d 0x1aca4c6c3c7131a 0x1c8a573c6c108ba 0x3bc3ff4a37946e)) (q (w 0xf243424aed8dfa 0x15bc2b587b88d0b 0x11b4234860e95f3 0x103607d840c9603) (w 0x26d42d1820d10f1 0x3ec17a886d1316 0x62c15382a2841b 0x1dfa582c217065e)))) (q (q (q (w 0x1812583c7e3016e 0x6cc2bc4b0981ea 0xe8422741b38ae2 0x116c49385851166) (w 0x2c3e43f8ada961b 0x2aa6003800d1551 0x2c4600180050231 0x2822589c0fb0eed)) (q (w 0x165405e4a0982e6 0x16561b88528817b 0x8322e2c5c50529 0x15b4422420d8ad2) (w 0x2c565438532908b 0x132a58bc2570c89 0x10c2bd44cb86b6 0x1f6c27587dc9633))) (q (q (w 0x26fe33389be9637 0x2c003800d0c91 0x1c006863a8c93 0xf6c28a4b1d8016) (w 0x1f2c44b4b1f84ae 0x8a44bc74d1036 0x11743fe4023837a 0x3fc2bd41bd9066)) (q (w 0x178415c4b2181fa 0x149e29385308bc3 0x105a591c3d70c09 0x25224c2c415130a) (w 0x117c489494983ae 0x3e41c984509227 0x1e8448986ec8727 0x1c3c566871a9227))))) (q (q (q (q (w 0x4e456389f8964b 0x58c4f88a83164a 0x18742d88865027e 0x64c5074ac78ac6) (w 0x51c0768138964b 0x1f6c38e86fb00e2 0x51c54e4b278f42 0x1f4438986f300e2)) (q (w 0x21444e84b298f2e 0x53c350485188be 0x2a2c38f4b2b828e 0x219410b81391517) (w 0x27445944b2d913e 0x2cbe0a786aa9653 0x2cc63d181d7105d 0x1c2a0aacb2b02a9))) (q (q (w 0x1e8a599c79300e2 0x8dc35744a5894a 0x3b44a64b358fba 0x4fc0b186f50e2a) (w 0x2ca659486ec966f 0xdd259cc14f0d5d 0x50c37a4b3b88de 0x2cde59b86b4967b)) (q (w 0x6e415180db1341 0x2cfe19b8335038a 0x2c0a5a0c68711bd 0x52c3674b43829e) (w 0x5743624b4582a2 0x2a4223415d82a2 0x1c39e4447885e 0x1a7a39ec00d0016)))) (q (q (q (w 0x1b0a5a3c14f0296 0x2c725a4c14b028e 0x1fe439e4b1d903a 0x2d2e15f87608e7b) (w 0x2ca25a6c6b71551 0x1b12594c70b1666 0x2d1e5a38a7d94fa 0x1fca5a7c0610275)) (q (w 0x2a3a5a8c6e3085e 0x2d4e0dc81c51326 0x2cee3618b3b0dbd 0x2d4e160817f16a5) (w 0x2d563e880650d65 0x1acc5aa8237042d 0x2c6c3f04b558ffe 0x2d6613e8a4a96af))) (q (q (w 0x2d6e3f08b1b0ab5 0x214a5aec8c30d49 0x52c429c9f11506 0x248a5afc42f0152) (w 0x226a4fcc9f513f2 0xc41bd4b6180c2 0x2162018c2a3084e 0x8dc4344b63878e)) (q (w 0x7da434c06107a2 0x1174291859b0c7a 0x1f8c3f987950f9e 0x14c421d84d883ef) (w 0x214a21dc2c512a2 0x27c51d85238852 0x14644e7803109b2 0x82416289390876))))))) (q (q (q (q (q (q (w 0xcd4103812896cb 0x2d940fb4b67862e 0x2d960a58b5f0a86 0x5f449f85231151) (w 0x254249fc09f0582 0x10721f6c51907da 0xfb44e783650a46 0xb0404f80cb127e)) (q (w 0x6fc28c853087db 0x148e15082a30062 0x7dc5b282c107da 0x7de2a18b5f0296) (w 0xfb63d380fb1005 0x18435980fb0d55 0x7da49fc13b026e 0xc4c51541f78a8a))) (q (q (w 0x60c4ae824902ca 0xb1410489388493 0xb141048248939f 0x34c4e7808f04d6) (w 0xc5c4be424983ee 0x2466461891892fb 0xb1415089cf8546 0x1f7c1e486be96cb)) (q (w 0x7dc1248b6496d3 0x292c0c084028493 0x92416081f702fe 0x214e04f88528493) (w 0xb14461838f1271 0xd241c0899e871f 0x24e412f8a8f09b2 0x7dc104899f858a)))) (q (q (q (w 0x293c19a4a8f8492 0x293e0bf8b530806 0x92454782c10302 0x92629c81f783ee) (w 0x9aa4eec9dd0fdd 0x24e421d8a8f84fe 0x214c29180310dd2 0x10ee4ee82c50412)) (q (w 0x68449c800504d5 0x14cc2958a4b037e 0x10a416281a19476 0x2d7c0a582090876) (w 0x7dc29f824903ee 0x1c3c5b1871e83ef 0x7dc0698a7d03ee 0x2a2c43185068493))) (q (q (w 0x28ec38f83c7099a 0x7dc38782490852 0x10a442d885883ef 0x340b78ac08493) (w 0x2c352800704d7 0x2aa221dcaff062e 0x53c59586b715fe 0x11f411b88ac8a47)) (q (w 0x3bc3cb46e980c2 0x2442376c6ed10a7 0x23f221dc8c30876 0xa144cb485b817e) (w 0x21a43ca48ad9376 0x21a434f48fd8fe6 0x1b3437186df0dba 0x1ac447e87ee90d3))))) (q (q (q (q (w 0x53c42c48fd8fda 0x218c4f949dd87a2 0x28ec26686d1046e 0x1a7c36f89dd0852) (w 0x714221486383ee 0x292a4eec1630876 0x254253ec8c30806 0x22b41c7895d01b6)) (q (w 0x218c2a08a7d02fe 0x31c018438f8412 0x24e45298a4a8063 0x7dc1c7886890c7) (w 0x1aac32986ba90d3 0x294c0a78b4e94a7 0x27c125886d0b46 0xbb40dc82a3053e))) (q (q (w 0x10ec0b189110676 0x14ca21dc869071e 0x24e421f80310a32 0x23f4563895c8063) (w 0x824434838f0062 0xe3e06d8a3a8063 0x5fc0be831d167d 0xc621d88690062)) (q (w 0x2b3218ec3d111c1 0xf4438789f10c3a 0x1a8c388871f155a 0x7dc36289dd110a) (w 0x10ee018871b0e46 0x25442148155093d 0x11bc17d85590a36 0x18f4343843b0dca)))) (q (q (q (w 0xc438587230b12 0x10ee29c8031858a 0x10a42e089bf1475 0x292c0c586e9042e) (w 0x26ec21d83d100c2 0xcd409f82290d3e 0x1b7c3628209066e 0x7dc018831b12ce)) (q (w 0x1c4368469f858a 0x2d2443685a30272 0x1b1434f86c301da 0x24b2361c1f70d9a) (w 0x62c0eb82190262 0xa841518b270496 0x16c404f85a3113e 0x1bca374c9f910da))) (q (q (w 0xc2434c915121e 0x14f459448fd8a76 0x21b42d182c30dd2 0xc434f86c311fa) (w 0x1c7a374c69f1656 0x10ec16181a10492 0x1a7c36186e902aa 0x1b42018c2090062)) (q (w 0x265c31e830b1676 0x15144cf8b530b12 0xc40fb82090dc6 0x92627586888343) (w 0xa840df838f0675 0x99c4c9872514d6 0xc40d082c30412 0x230c527899e871f)))))) (q (q (q (q (q (w 0xe3c01882c30412 0xc2c42b41a18342 0x19221c7c13f1692 0x110c183830916a6) (w 0xb0c0d688c310ae 0x68409f8147071e 0x686018853f0062 0x554372846f0b75)) (q (w 0x1b1416187231256 0x684351803103ee 0x1fba018c0310a7e 0x1ffa0d0c6df085e) (w 0x29143f641f791be 0xe3e2ee86be8587 0x2afa21dc2090d4d 0xa1c569444382ce))) (q (q (w 0x177625e891a8b77 0x2b32324c81514c5 0x122c510448f891e 0x1a9e2408b0a8d3f) (w 0x29821c9c48d0725 0x15b4435448d857e 0x1ba62408aee8d87 0x26b2269c4b509a5)) (q (w 0x5a453a472582d2 0x211e0a68846902b 0x261a435c4b712d9 0x12245654487890e) (w 0x23360b588cc91fb 0x214248dc49313e9 0x230c20144818902 0x124e24985a48807)))) (q (q (q (w 0x165a244c4891309 0x122c51845978ace 0x21462b5898c8b4b 0x12023a3c5650e8d) (w 0x122c54a4481828e 0x75624281d48917 0x202a242c2bb1555 0x16a438d493989d6)) (q (w 0x257630e848e8b53 0x27424b6c1490d41 0x1c0403081438286 0x261639186c11006) (w 0x2a8248bc9170d89 0x5044b649878626 0x2c1354141922e 0x2d4c135cb5d000e))) (q (q (w 0x81416288c3060e 0x26361ad87fa92db 0x264e43685a31539 0x5ca4cfc3cb091d) (w 0x2cf438a417384ca 0x22820aac1550d6a 0x843b448a1862e 0xd444ab4769898e)) (q (w 0x26b648d871492af 0xcd24dfc17f1385 0xb824e1c317048a 0x21ea4e8c2fb01da) (w 0x10a44b149dd913e 0xb0616089be93eb 0x245c37281530d45 0x7b411041538282))))) (q (q (q (q (w 0x245e123833a83db 0x117c1ba888f0b49 0x62c334488f81e2 0x2a8c54d871293f3) (w 0x11f60a7847c9443 0x123a0b8c1e302e1 0x56c3564a31878e 0x99c33888f49477)) (q (w 0x1d243e484f28ce3 0x1e4c49287d089e7 0x23d651d86ce8f93 0x28ee3d481510e1d) (w 0x29163da81510e35 0x293e0bb80171631 0x262c17a845d1351 0x11322c4c5890d0e))) (q (q (w 0x21b4319890313ea 0x4a24d4c923013e 0xff452c49f58812 0x14521fec3ef0692) (w 0x254a529c16b02da 0xff41bd495387b6 0x25604a894087fb 0x1aca4a0ca170f51)) (q (w 0x5443d94a17959e 0xf7c59147b38e32 0xcac43082e094b3 0x5c2430c5ff0bde) (w 0x5c611282270382 0x7064eb81e50015 0x22620f2c0c907d1 0x28a112c6c3046a)))) (q (q (q (w 0x13ac27940a38b76 0x13ce49488e087d3 0x20cc3f085a51005 0xe761d6839c8b77) (w 0x11340fbc1f70ff9 0x12bc45288b30b76 0x188c0d785ac875b 0x26944e381f10972)) (q (w 0xcac2ac83f507ca 0xac01384248ab3 0x5340a286a08057 0x230403186b28b77) (w 0x1b62350c4af124a 0x1f2244cc785014e 0x1132350c4af0d42 0x1a7a3e4c4af01f6))) (q (q (w 0xe3430d862f12e6 0x3ec4d44973895e 0x1b5c55387149353 0x148c5504a61968e) (w 0x1f4c58187d08a47 0x28ee51d87d294c7 0x29ae40581510f6d 0x251a53ac1510f59)) (q (w 0x25cc5a0494792e6 0x174604085d0952b 0x1f743e885890f51 0x162625788930fa6) (w 0xbd4349889511bd 0x1fd44058a9f0e2a 0x251a54ec7af101a 0x26a438f4947895e)))))))) (q (q (q (q (q (q (q (w 0x26a62578947078e 0xdd4471c4eb11c5 0x26a64d487ff078e 0x18fc04f89630759) (w 0xbd41e38375090e 0x1ff43db882f01f6 0x224c2c489a90e3a 0xeb62a08a9d0a72)) (q (w 0x54438f83c71529 0x22c4349448785ea 0x12bc1c684870e1a 0x22c653a8712890f) (w 0x121c4b1ca6b0e39 0x2a741d68a3b1162 0x14e4449854108ae 0x251c0af86c0875b))) (q (q (w 0x200c41b87bd078e 0xeb440888330fc2 0x14e42a084571126 0x251c47187fe82bf) (w 0xeb625785670942 0x108431783d30f91 0x2c0c250809f0c7a 0x2a0c243c4af0ace)) (q (w 0x224e3e9870f0fa2 0x1c5407d874f0d69 0x20343fa880b153e 0x115c54189468e9f) (w 0x1ffc1e383ac91c7 0xeb62b3845711c6 0x1ff441783c7090d 0x224c3a783ad0e3a)))) (q (q (q (w 0x1c3a1d6c54108ae 0x237a243c7d31672 0x1a1c28288939252 0x297c471c4eb0cce) (w 0x1c542b286930c5e 0x20343fa880b153e 0x1c7c0a786bc9253 0xf1c4b988e29353)) (q (w 0x29ae2b3813f1352 0x1c4c53ac14f0d65 0x53c35d4a6b94d6 0x24a45358a958e3a) (w 0x115c1d6813f090e 0x53c36043ad8a82 0x2b141e389470e46 0x20cc3f08803106e))) (q (q (w 0x115c0af83ad1022 0x1e420afc5390a82 0x238c47088df064a 0x25cc09f86670d0e) (w 0x159c3d183c7128e 0x1e5c3c987a10f4e 0x14e422b815f0f32 0x20420afc5450a82)) (q (w 0x150429c8457153a 0x1c4c0a286f2864b 0x15043a787d2875b 0x4fc4948810890f) (w 0x14e422b8325090e 0x27643d643258a82 0x1ee41e38194890f 0x13c444545db8bb6))))) (q (q (q (q (w 0x6bc3a6881b07ea 0x268c46f85970ab6 0x1d2a379c2f5138e 0x1bcc3dc88df09d6) (w 0x16941c6844b0bb6 0x196431786470c02 0x127c31f88a50c7a 0xbd40fb45db895e)) (q (w 0x25a434646f38f5a 0x1ffc37983c70d1b 0x28ec2c446f3895e 0x20c2ac45898fc2) (w 0x243c3e482f505c6 0x1c743a487b701f6 0x161c31788a50bb6 0x18f431f860110ca))) (q (q (w 0x1566257849f0c8e 0x1c7c1e3868d11bd 0x176e25782f502a2 0x1c34346c3c70d91) (w 0x12bc1c685db0f72 0x1566379855912c6 0x20dc391838d0d19 0x15642edc8331006)) (q (w 0x115c20588fb0b12 0x10a42a085390a12 0x1566257832502be 0xce41148a830329) (w 0x18fc4528b5b05da 0x1f743f08ac5093e 0x1dea0cac4af0fb6 0x14140538229132e)))) (q (q (q (w 0x2a0c36888c514c6 0x127c08f81630c82 0xd2c2148457032a 0x1f743f08b1b158a) (w 0x6563878b39095e 0x4ce3ff81330e3d 0x18bc1c6874b0b49 0x18c44045898cb2)) (q (w 0x8a44cb86b30efe 0x219408f8a8311c2 0x47e32088c50c8e 0x1b5408f83c709e5) (w 0x13ac46f85890e26 0x18f4317843f0266 0x18fc4528641118a 0x12bc22b8429093e))) (q (q (w 0x3ec4a686ba823f 0x219408f871d0ffa 0x10a422b849f0c8e 0x224c470411f895e) (w 0x190431f88c5114a 0x4fc4d483c7093a 0x10fc36e44f3895e 0x47c279871d0296)) (q (w 0x6542ed842908ae 0xc941a58559158a 0x10a42a0853908ae 0x1aaa08fc4af02be) (w 0x1e8c3cc866d00c6 0x1e4c3d0838d0e16 0x57c214811f0f2e 0x47e2a2854108ae)))))) (q (q (q (q (q (w 0x57e1a3834908f5 0x57436b81590d69 0x64c2e3821882b3 0x22c43fa415d895e) (w 0x237c44a85a4832b 0xd1e512871e864b 0xd2e16888eb143d 0x12bc0a8893b0d25)) (q (w 0x13ce49c880c88f7 0xcda2acc2cf122d 0x4cc417427b84f6 0x16261c6890a8267) (w 0x1ebc37a81450e29 0x30407045a593fa 0x8d419445c7812e 0x56447a87ae8653))) (q (q (w 0x176e43887b882b3 0x18be35c81930d51 0x1e443cc81510e15 0x1f4c2b387e08c7f) (w 0x191e27988108c83 0x1c6a120c5cf0481 0x1e2a2e7c1930d96 0x2b0a32cc8290326)) (q (w 0x101c0e3466d958a 0x1bf40ab880c880f 0x1b2625789048d1b 0x4ea09bc4af026d) (w 0x12bc209413b895e 0x128e25784a28827 0x4e224fc4af093d 0x12bc09a4139895e)))) (q (q (q (w 0x4f6257813c826b 0x1132227c4af089d 0x12bc225444d895e 0x128625784a08897) (w 0x105a24ec4af0939 0x12bc20c4417895e 0x105625784148833 0xee2228c4af08a1)) (q (w 0x12bc1dd43b9895e 0xede25783b68777 0x23021dec4af0779 0x12bc43746cb895e) (w 0xc0625783008de7 0x24523a5c4af1205 0x12bc301474f895e 0x16c625785b08c07))) (q (q (w 0x249a34bc4af0d2d 0x12bc436486f895e 0x158e257856290db 0x25ea438c4af12fd) (w 0x12bc4964881895e 0x224e25789229117 0x221a44ac4af12f1 0x12bc4c54887895e)) (q (w 0x216625788589163 0x257a460c4af1379 0x12bc42f48e3895e 0x23d625789ae90bf) (w 0x1a222c2c4af0b09 0x12bc3224689895e 0x1a6e257869a8c8b 0x2bea47dc4af1559))))) (q (q (q (q (w 0x12bc2eb4903895e 0x194e25786528baf 0x182a3a3c4af0e8d 0x12bc382460b895e) (w 0x241625789e08e0b 0x2272206c4af0819 0x12bc107489d895e 0x24562578b0c841f)) (q (w 0x211a48bc4af1369 0x12bc55d4847895e 0x836257820c9247 0x111a493c4af1659) (w 0x12bc4224447895e 0x24a62578b16908b 0x922018c4af0061 0x12bc4c94249895e))) (q (q (w 0x21a62578868925b 0x2d8a49cc4af127d 0x12bc492493b895e 0x24fe2578ae4924b) (w 0x2a2223ec4af08f9 0x15ac41a44af804e 0x257e0c986f2928f 0x1c224b4c62b082d)) (q (w 0x1e7a051c6550146 0x284a32ac6f905f6 0x1fb24b9c2d1059a 0x2a9247ec38d11fa) (w 0x25424bcc137121e 0x1faa4bdc2c51486 0x257e388877d12be 0xeea4bfc0630275)))) (q (q (q (w 0x10cc307495792ae 0xd441dd498b8862 0xafc52085329327 0x12841d585049353) (w 0xeae1e6863d0cce 0x12824d7c0710775 0x1ea4dac3bf08b6 0x18c3ef49bd87a2)) (q (w 0x27864f284d893b3 0x15f24fec0ed0271 0x21c3024a258142 0x4c0d9408787e6) (w 0x4e403f803f03f6 0x18409d807900f6 0x6ac4ea401384ea 0x85403f8047003a))) (q (q (w 0x227c09d8139042e 0x134a00ec27510ca 0x74196403f836a 0x2c1200ec601065e) (w 0xa8a03cc601113e 0x109429b837d0836 0x1afa03dc43f0592 0x16c203fc721029e)) (q (w 0x7ee09e81b390ca 0x203a4eac8a510dd 0x18e4238407f80fe 0x29060eb888a88e3) (w 0x5ba41fc237107d 0xa8c150819f04ca 0x298e1ed86c89487 0x24064808af90f5d))))))) (q (q (q (q (q (q (w 0x1142535c3db08a1 0x219409c46318c62 0x95c2c14a898c42 0x7d417145838326) (w 0x95c14a4a9d83fa 0xfae51983ea9547 0x22d61dc88b51299 0x7aa4a6ca890771)) (q (w 0x2b844c44a338a96 0x2a2603081389313 0xb8a226c3db0899 0xf6c20c4aa59122) (w 0x21a44bc8796954f 0x25e6462856290d3 0x1062554c23f0a09 0x23f41dc4aab8c56))) (q (q (w 0x277e4ef886e91fb 0x118422883931611 0xd741a988b308c6 0xe3434c886f120e) (w 0x12e425988f486a7 0x5a40b684e486bb 0xd7419e83528727 0x196c1c983db0d32)) (q (w 0x10621a9c38d10de 0xd76228813d076a 0x85c4f984c30fd5 0x1b4a1c9c063046e) (w 0x1e543f488790292 0xe4c45b85490112 0xeec1dc838d0fda 0x16c20a4c0630796)))) (q (q (q (w 0x2ba409c4393927a 0x23b42b144638e22 0x1f940a787108987 0xc43f246d38d62) (w 0xc6c3f987ef0aca 0x7c3f489670ec6 0x117424f48ed8112 0x1c4c447871c920f)) (q (w 0x1c3c38587150e3e 0xa9c49b488f8dca 0x149e1668526927b 0x1a2a4b3c65d0ac5) (w 0x1a2e275856515c2 0x1f924f9c3d10fc9 0x2ba43b14aad95ee 0x4e407581a69577))) (q (q (w 0x1f0439b871112be 0xd2075c77d0da6 0x26f42e581b706ee 0x85c2e4859107a2) (w 0x162c3f2856b046e 0x85c2e485a301d6 0x257c05380b30326 0x1d8c35882371576)) (q (w 0xd6388877d0da6 0x89445789f30025 0x1bc449589010f56 0x1c444af80a3006a) (w 0x1f0439b87e7003e 0x17242d185910da6 0x64c3588237042e 0x1fac55d87630efa))))) (q (q (q (q (w 0xd61e884a08027 0x1f9423e80151379 0x11c05381a70b16 0x118c423883f044a) (w 0x1f0439b871115d2 0x166c11a856d0efa 0x17f42c785f90b82 0xa9c36185ff1112)) (q (w 0x1ac436987630026 0x2ba4369895e802b 0x3ae3b186b1046e 0x4c07582d30145) (w 0x128a009c0150f56 0x10a43f28015878e 0x15143f840eb8da6 0x14fc00f41b7803e))) (q (q (w 0xdde4808ae0844b 0x1f92231c549003d 0x140c0bb83710c1a 0x155c19082ff0a0a) (w 0x13ac299851b0492 0x1cdc3f384630fda 0xab415389010f82 0x199c3d5877d0552)) (q (w 0x11f63f983770d0e 0x240423e80eb0f9d 0x1faa075c3770c7a 0x1db433184f710be) (w 0xdac48e850703f2 0xf1c25185fb06e6 0x1f9c234846d0f9e 0xaa436987c10e6e)))) (q (q (q (w 0x18f4075854f0cce 0x1df415781b706ee 0x1f9457589010f56 0x1bc41bb863d0da6) (w 0x1f941e88504836f 0x8fc196830303fa 0x153c0db811b0d62 0xddc2fc866701d6)) (q (w 0x1cdc3f382ad0552 0x7c16a877d0da6 0x2622075c7ab1202 0x24043d580eb15ba) (w 0x1fa405140eb8da6 0x1b4c57a86b08147 0x6dc29f87f2836f 0x7c14980a30de2))) (q (q (w 0x160407580130efa 0x8a456b40a38d2e 0x14fc3f98af7066a 0x28c3f282a70fda) (w 0x158c57088c50d0e 0x1f92051c0eb003e 0x152405180eb8ad6 0x11743f240a3803e)) (q (w 0x78c1228220836f 0x146c3ba82cd0e72 0x13ac53c81b70492 0x2b843f987e30cce) (w 0x4c29f854b01d6 0x1fb4051818b003e 0x2ab43f9401388c6 0x4c23187ed061a)))))) (q (q (q (q (q (w 0x1fcc2b289d5003e 0x4e00f8013061a 0x1fcc358823f0639 0x199c00987ab044a) (w 0x4c4808ae10fca 0x4c23187ec8027 0x7e14480ba8027 0x130a051c61f10d9)) (q (w 0x4c3f740bb871a 0x3ae1c684508027 0x1dfc3bd878907b6 0x7f64ea855a836f) (w 0x1eb2112c14f0e11 0x1812181c90110e6 0x1a4c04183f1008a 0x5c31989151182))) (q (q (w 0x224c43685a30272 0x16143a5836f01da 0xdde1d08394863b 0xe56215842d0c1d) (w 0x1a721d0c0631169 0x189c4ca44638146 0x1612234c42f0946 0x21b2236c56708de)) (q (w 0x11f61ad846f92d2 0xb8a0fec2f503f9 0x17a445988a50bae 0x1e8c17d88790b3a) (w 0x130e2a08545105e 0x1f74541838d0741 0x1b9a27bc6bd105e 0xa041504145828a)))) (q (q (q (w 0x67440e8a6d163a 0xa9c17482a08b1f 0xbb42d886010656 0xc4448087b90d1a) (w 0xa82188c58f0612 0x20745368b1d057e 0xbac14b89188b1f 0x6742a2858f03c6)) (q (w 0x1fba14bc3110a7e 0x298c36483510ece 0xb14480458f90be 0x414084863a8b23) (w 0x20bc232858e820b 0x43c2a485910ffe 0x20dc414818b011a 0xa5c08286fd01d2))) (q (q (w 0x78c2a28835033e 0xc02087c53f0622 0x8a412287b90b76 0x1340f186fd0446) (w 0x14fc41b810f0c76 0x67c14b81050e3e 0x20bc2c8858e821f 0x119441a85490542)) (q (w 0x20a408887ff0a8a 0x290a088c0e9106e 0x29b458e8111057e 0x6740c5881d021e) (w 0xa5c08286fd0a7e 0x86c19a410f833e 0x43c151408d811a 0x28641028b1c8223))))) (q (q (q (q (w 0x2512111c2810442 0x8a44c44281821e 0x53415389010442 0x44408786bd0e3e) (w 0x2c740f182810f72 0xa9412f8111058e 0xb1c58e410f821e 0x1340894111857e)) (q (w 0x88c25782eb020a 0xa6c40e854b02e2 0x78c0c1810f0532 0x53449141058222) (w 0x27c3ee86bd0e3e 0x1312088c7b9021e 0x11f4327842911d2 0x44e1ad84a70d2e))) (q (q (w 0x43c04f87dd1052 0x26e429b4171820a 0x15140b888348447 0x32c31d4171905e) (w 0x5c43f742818192 0x1524480810f0502 0x2341428b1c82e3 0x18ec14f819d13ee)) (q (w 0x414538810f13a6 0x29e4173821e811b 0xa7c12f8a6d141a 0x234002802d004e) (w 0x414087881d14e2 0x2404437402782e2 0x1ee40a686ca805b 0x283435e871f1202)))) (q (q (q (w 0x2074113822100b6 0x43c04f81e70012 0x41414f825f004e 0x4464808110811b) (w 0x167445988ef0fb9 0x4d403187dc82e3 0x4fc3ff86bd02e2 0x152c37e882f01d2)) (q (w 0xc3c2a482eb10ae 0x29c441b8b1d060e 0xa740ce81110a7e 0x9c0f3871f011a) (w 0x9e087809f020a 0x1af433689230fb9 0xa1404f8857027e 0x29f44fb89190542))) (q (q (w 0x236013853d058a 0x193c26384cd1339 0x121409f81370b3e 0x27c14d8a49163a) (w 0x1e8c07d819d0316 0x9fc58e4105804e 0xb144fb82a11492 0x20a441a84a7020a)) (q (w 0x2342a687ff033a 0x1eb2046c027105e 0x259c2724105875a 0x105c5838712821f) (w 0x3bc37d41118c86 0x1e5c0828302826b 0x1ffc07d87a2820b 0x8865a287ae82e3)))))))))) (q (q (q (q (q (w 0x222a113c9350b61 0x8d4109428184ae 0x215c4b6833a8427 0x224409e4297858a) (w 0x2a0214dc9d101da 0xa9653e853102fe 0x7f42ab83fb0a41 0xc06570868705ea)) (q (w 0xab417884d50271 0x175443280b30552 0x24042d886cb1312 0xbbc2bc4303863e) (w 0xc4609881a705c2 0x224c30185930be5 0x16c42c388cd0622 0x1b4188c31f1202))) (q (q (w 0xc0c17882ad00d2 0x2b842fc832d065e 0xcaa181c31f1202 0x6a40d7828f05ae) (w 0x203a1d6c31f1202 0x264c2124485928e 0x153603883bc895f 0xa7414c88eb009d)) (q (w 0x13c0e285308b1f 0x97c133858f136e 0x2c52027c29d0532 0x88c26c83490702) (w 0xa641a4c25f04ce 0xf1c3a3404f809e 0x1c7c2b587148b1f 0x1c6c089871c8b23)))) (q (q (q (w 0x16ee48087210e22 0x1f3a2e0c9011236 0x1f7c3ed87d912a6 0x15ac41445c98fa2) (w 0x175e45d88088b97 0x1fac40484470db5 0x1c8a223c7fb0e36 0x1c74387871f0cf6)) (q (w 0x16ee2dd870e8be7 0x1f4a2fec23511c1 0x11a43d545ff9236 0x8d43dd87ad0d9e) (w 0x24dc0d084cd0a0e 0x1222302c9010946 0x1f443e78067079a 0x1f743ea8733147e))) (q (q (w 0x181442e891b0d96 0x21b446286291112 0x240422385630d2e 0x152c0618a610022) (w 0x27c14c81730196 0x17fc38a401184ce 0x2984480809f0022 0x202a008c1730186)) (q (w 0x44e40787e50226 0x14fc5a888e30379 0xdd449d8937099a 0x22242e48113078e) (w 0x111c34b886d0cea 0x4445b81e9004e 0x27c125890114c2 0x30c14c8a85053a))))) (w 0x99c2a581730196 0x23 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,80273610948624),(8,7084391998052113768586),(9,14362787926),(10,106390195001530327132397600),(14,589390329183402365469699661432475378507790),(15,7302553856236453104770742550421544),(17,11678310537),(19,102816619552880),(20,819751900950118568),(21,118761685377159),(22,3408064),(23,118761685926023),(24,869295341987176495),(26,106390195001530327400448017),(31,31738066224965565326655522),(39,76169226542262355223568523),(58,1425551),(59,13577312604388663763017),(60,8782736489774992637541603795533838),(61,118209782161558),(63,16241279009),(67,16617236416925606785221221818539524102),(68,117660630597718),(70,599233708295838976260067688479),(72,118761685573767),(74,116010826260627),(81,2744448),(93,4722852930459380867114),(94,118477903405421912725274630),(117,12765628834200420999194),(129,1825580289944514897476308764278790),(130,96722109214379864847237176),(135,576519582752784426),(136,846816881224395287228716867654),(137,4908922544706410128283057158479894),(138,119859250954395),(139,11585037196439035723823),(143,133605495619799),(150,112443752373284640605503538),(153,104580717454738217274826811),(154,8633778846318163386395),(155,1288047087694594070),(156,1288047087694594062),(157,1288047087694561294),(158,1288046537603203086),(160,85772107784223),(161,10551947454772330766350),(162,96718788228419618752159773),(164,33618262294167545214916769267227560443111411015697),(169,10470228001),(170,1277985),(172,12886147105),(174,4722830383870988599310),(175,138553297944777),(183,91819019944070),(184,981886980864598043),(185,842273747645841542),(186,1982691),(187,14905419600110310195234),(188,92918531571846),(189,95117554827398),(196,194621209362531),(199,59485224696296469153607600217912557602),(202,119859653066785),(204,2028374673607142817089751238328326),(205,10847144907794660253702),(208,963853890657984601),(209,503638508409663170661393010583121042931746),(210,100067236438150),(211,117570471175457090184601610),(214,106115422724249),(217,2351232),(219,856725237389530740534217719834),(221,1053944579802652841),(222,9298212975316300472413),(224,68915892971990466314748043),(227,16376332488),(234,4549806655356813774617112663118893514687528970),(238,10994520702001000833034),(239,10994736874783114616842),(240,10994736881380184383498),(242,986406528176251014),(245,1053944579064430763),(246,8633913992795529773222),(251,114856586921469712085499964),(253,576477796478664718),(254,4722929492202868973627),(257,66497856833793073716871316),(262,37782289463144991374442527),(263,3288653839),(265,11142342363015744405542),(272,864774695634083871),(273,1135040162575089844),(274,819708462119526417),(275,576490992228941846),(288,118477091726176767405522960),(292,4722929496602325114972),(302,11289920813158069854226),(304,828762948898177171),(308,56826413423925238221193362),(309,68915892990009263676293288),(317,869298094323687584),(318,103916131229862),(320,4722884429266077171738),(331,1135013221520302240),(333,37781108803954885181751310),(338,76171329736820027586707639),(352,8929093428670369226921),(353,1053959970750283865),(384,921066079466750080821437620276),(385,16616952421097869300463539164922773535),(391,6899906541816393212043),(392,9135121246392914320891094153031535434934031302662),(398,174241189181089344768597269868398887821341),(402,309519165923766794971609792538),(404,96718788444595699669467183),(417,194621209395299),(418,14794739153262386675778),(419,128651249950750),(420,9298001287447284441256),(421,118760209195168),(422,16980312277),(425,316950433232153379682829066271),(430,57496048109911269118111202800784588822),(433,12027664488512367419398),(442,12987016787981905813536),(443,12175256457150223441930),(444,127243279833567804797796360),(445,118211594076294),(450,128104380047494),(452,2028466290842674116885172300431366),(455,133048557756431),(457,576496490458316832),(458,123314123386405015691821122),(459,262466865186225991416331493382),(460,12175328519691929477130),(462,128657693294795),(464,24181431311140196295327761),(469,124524082295749764014538784),(470,6491138615640113003696900110884896),(471,44535254671390),(475,1504246261309063238),(476,1504246261309063182),(477,1504246261309030414),(478,1504245711217672206),(490,2028466291749516060052333485178886),(496,38689869442725882091987023),(497,12470404365078758055954),(498,12470512451469814947858),(500,579393721486876025016562384936),(501,8929206035155674357960),(502,9298140900131283918875),(510,8929206034601757261958),(513,1135040159353831591),(515,121510532128968),(518,316941969902793790093026131999),(521,1540279456911474758),(522,1540279456911474710),(523,1540279456911376406),(524,1540278906820018198),(525,15638003879),(527,68916704763853643288092819),(539,125358889951436),(540,1026940026482163865),(541,12885303343),(544,125358889861273),(545,1819518574713471015),(549,1558296054712647754),(550,12765664863547799822362),(551,1558296054712582170),(552,1558295504352788506),(561,38689574294820702671994959),(564,2596433184796258276661797782233110),(566,563003285104230429),(567,576509136654090262),(568,123313975794438577060413468),(570,1026942225773822109),(571,2150183021712667094620374800023562),(572,6288294709540321106910483858055195),(573,2596388617443686696925121233772575),(574,4722830402015615115286),(575,3023201),(576,38689205305889981880049678),(577,12618009843415447429145),(578,16241401970),(579,8043645190835213647905),(581,38688983890906357032017937),(582,127555631227030),(583,12322888959833724805134),(584,10551929453568162258958),(585,4722722284834474115089),(590,12987084341976316444752),(591,12987084341976316444704),(592,12987084341976316379168),(593,12987084341976047943712),(594,102258474098735),(596,194620672491619),(597,11806479192865622130736),(598,10551929453568162258970),(599,100953275899617767240359950),(605,316946806196318507277968867360),(606,1876184),(609,330775730830663271974276610201745610719246),(613,13208332681419566997542),(617,31738066224962816010682402),(618,16616688732437931716369072554770653190),(620,15638003880),(633,128651249950816),(635,70726292955027511441612826),(636,13429788193594314162220),(646,940873120095320660024565923891),(652,134704335896755),(656,1675403390463148084),(657,58337312398983898270539807),(658,139104529817769),(659,133606233612469),(660,35365286459720864111280180),(662,1135041812513849524),(666,127557845844085),(678,12322780866295170981919),(682,869297544769175725),(684,869290946692645017),(689,3473536),(696,14351864145614343323654),(697,133605159870645),(698,14499438098204019736582),(699,14647012050793696149510),(700,14315123789751604543522),(701,14942159955973048975366),(702,15089733908562725388294),(703,15089887040847405711394),(704,3449143),(705,2353044271366085089298874074783786),(706,576514084792041504),(707,3547451),(708,109412398870107956041179215),(711,4612194984015663063088),(712,1056798),(713,117570471193471488694116358),(714,289712427452832603640900894772),(715,14020088509750865256508),(717,3383583),(721,3514655),(722,12886179873),(724,5839052830),(725,108211921663782136115421222),(726,14794739135668052885538),(727,14499591248083033849922),(728,3539072),(729,139104530137272),(732,3186987),(733,73148646126787446861709334),(735,3350827),(736,4908922544706705528376618215800854),(738,16624574905800796888285198),(739,65289927079803932852248712),(740,111834567592447048017362994),(741,8657879137),(743,684577383084515351),(744,282280554095039643588122443799),(746,576496490458251296),(747,128650578780256),(748,19109924334234076596652248870003597359),(749,864776897878794299),(750,127558047432916),(751,3547447),(752,247607352773352924822072737816),(755,30575955900950688850275705920032079903),(756,3416379),(760,13208332681418425950255),(761,13577938674006167920670),(763,80273610948638),(765,247614909629780805311978291224),(766,111225787599529898595065903),(768,3547457),(769,576491542320398358),(771,3187043),(772,14647165200672710262850),(773,4612194960923368480800),(775,15052993570294320398402),(776,3219787),(778,98967590600806),(779,1089951383434608754),(781,3383631),(782,3481935),(783,3514703),(788,3449175),(789,3514711),(791,100058712563728),(792,1292583126337929242),(793,3514715),(794,6369414462570566893675908771987500),(795,2515266406971510306941989988876316),(799,105565598990369),(800,16912490574),(801,12618090910408166268998),(802,576493741612089370),(803,138554169466976),(804,869293696008708198),(807,3449191),(808,3481959),(809,4722848401019082522671),(810,837755300987322429),(812,100063074705447),(813,3416427),(814,3481963),(818,1053922586415644778),(820,8633913992245169733770),(821,103915594293390),(822,2064513),(823,100059182391311),(824,8965959893570152480902),(825,11585073225236054728730),(826,3449203),(829,111225787599529900205940815),(831,264946977058585753522872246294),(832,563003285842886688),(833,4722762847470307696671),(834,37782510941178460310331409),(836,576529479565672540),(837,563013732679901244),(838,85769423691809),(840,1572897),(842,2596457946921626782605488307961888),(843,3440768),(844,316940156329556390618482655263),(845,10551803352778528759833),(847,12322906976431257542726),(848,65893319934285900018868246),(850,1026919683100868776),(851,12765583798204147130397),(865,11806425149669892284448),(867,810742502202212376),(868,576511335945879578),(869,576478346570022926),(873,14362001441),(884,106390084321065885076029457),(886,8043618171433854951451),(889,14508844000472858901004302),(898,174245343079359018887799839951105105870879),(899,128107601912018),(914,247605539200129040543652315146),(915,118211795894472),(918,837749804301860922),(920,864790096045736000),(922,80273610948686),(926,981883686357368922),(928,80273610948704),(931,563012083009585200),(933,576514084792107040),(935,10551803340134145040406),(937,134154915602585),(939,1135006073687965820),(940,2028399432408039214169089823227920),(941,163425616307353245215308726278),(942,12322934001327489499150),(943,127557845295161),(944,139102717935797),(946,122406174417886809864421391),(948,487301631484064890391735115939970007236679),(949,11437373169657520209951),(950,123616834470152191827386402),(951,235301998436383),(952,282280554205729115229634494482),(954,911197620510326365050905698412),(985,125906967076897),(996,12765561280206010277919),(1034,247606446115881703097323814922),(1040,1089970077414260850),(1053,95665095704625),(1054,12322934001327489499206),(1056,2629919),(1057,2941231),(1058,508942496047685664),(1060,837722313356206107),(1061,3481903),(1062,12986944725439260139551),(1063,981886980193509403),(1064,34155991763780352463994912),(1065,8043618117555973234715),(1066,106114683740217),(1067,106115490046112),(1068,576514084523606048),(1069,828762948898070675),(1070,6510223390),(1071,4722884455657577693222),(1072,8681324441756734285428465414176794),(1073,73146875104243433854058664),(1074,3547423),(1075,11142297321521979711530),(1076,86446239720617418101612566),(1077,307042983687456028022492430370),(1078,3506304),(1079,3408000),(1080,827043686533867342118183862342),(1082,101167351095319),(1083,11142099159290017587238),(1084,10551947470165694996494),(1085,11142315338119512449038),(1086,532513),(1087,123617277192009961460531234),(1088,8296332496021207130562548075782162),(1089,2028478672963555933725056765018140),(1090,127557778735257),(1091,37782916796570231252451357),(1092,3514721),(1094,16617114724944771795730637837180223498),(1095,8634058113479887552542),(1097,576478346570055702),(1098,1504253408134668358),(1099,33853022344527157685223464),(1100,1031424380426772503),(1101,284753715345052483775252078606),(1102,4722830383871055749134),(1103,3547439),(1104,869290946961080477),(1105,1139516820342284448),(1106,3416445),(1107,134154848501913),(1108,1094493469056270503),(1109,14315123807345938333762),(1110,1103488023860256942),(1112,562985691509030944),(1115,1425454),(1116,1053905541636317214),(1118,134702658117778),(1119,102265051201563),(1121,1876152),(1122,3481969),(1123,138553096110173),(1124,8080646800016091431062),(1125,981884780365078567),(1126,2028404386284037923462673126735878),(1127,111829918476942290041921591),(1128,2170465435547780508135207559380998),(1129,8633913996085943459883),(1130,3416435),(1131,11142315338119445266446),(1132,37363136977816041433670095416128460935327885131810),(1133,11677474865),(1134,109412398870107956040917039),(1135,14020088508102268911676),(1136,13577366650333239574576),(1137,563012083009781840),(1138,9298249009618260492488),(1139,1053947873639292992),(1142,963872585376014422),(1144,58337054090517623562469515),(1145,1135040162575352020),(1146,576524531696156754),(1147,16376070249),(1148,886458768881827443200454082582),(1149,28455182449),(1150,100953939977868385563828238),(1151,145657470096019569166547312004427082432546),(1152,1572993),(1153,563012083009732650),(1154,576487143736950822),(1155,106390195055573522862243872),(1156,563003285842837578),(1157,13356005721448725102666),(1158,2596403474235204747070761100115990),(1159,10551947470165694996502),(1160,869298094524833945),(1161,7018293135022669957784852675117087),(1162,4722803382066446860314),(1163,576493741612023834),(1164,1135040159353823399),(1165,4722722293080878473238),(1166,13577312604388730871887),(1167,86441553801713007995387935),(1168,97318457368710),(1169,4722722284834474082321),(1170,4722776342873476685846),(1171,15975092057907826737166),(1172,4722884429816101527578),(1173,869297544769020057),(1174,65892213129641477445771278),(1175,118761685926088),(1176,436899747295928345),(1177,134154915586227),(1180,86446239720557494717898774),(1181,4722875442959758254112),(1182,15569985593),(1183,10551893420373096783894),(1184,117660629655616),(1185,37783212016548400826384464),(1187,133049564938337),(1188,94904624852840169098043423),(1189,100949475365906288218857546),(1190,24181431311140196295327758),(1191,96718234826095207838384153),(1192,134154915684535),(1194,106115489857593),(1195,100953275899579284265820174),(1196,13355924648406880313355),(1197,1666466560019808338),(1198,15680196381248863199246),(1200,13651563493227368169522),(1201,128655746220065),(1202,12765709898993713274909),(1205,70427898814747242860322966),(1207,1139511873076895912),(1208,114852675792886373922201692),(1209,8412584594056276205740),(1210,8929206035155875692742),(1211,972895730301067417),(1212,3022976),(1213,7969943805479257301142),(1214,8412584596254762442891),(1215,10551893412126692392977),(1216,118761685434439),(1217,1630361895557636173),(1218,10552672637125198315567),(1219,7121294487350735511648),(1220,576496490189815840),(1221,123314123386405014953541657),(1222,981834202629136455),(1223,118761684885527),(1224,1666466566462398514),(1226,12618090910408166268950),(1227,106115490046128),(1228,8929061901822569136274),(1229,12618090908207934595091),(1230,139103791669429),(1231,100949475365900790123339790),(1232,127557845917849),(1233,96718788498638895130804256),(1234,11806479192865622065184),(1235,282280555164973319511150526504),(1236,118759538204838),(1237,31243321878943707634555287773012210295862385197087),(1238,4722798871867736457238),(1239,12322785372643577421855),(1240,109417084343102678267330634),(1241,123324084749816303177859122),(1242,106390194929469433955590176),(1243,1135041812513890484),(1245,12148154542),(1247,8929061902373466005673),(1248,2150183023526277184971203076702218),(1249,869295894897729693),(1250,123615100291544634567647238),(1251,114859759342597481028821024),(1252,117269494144196338226946082),(1253,96718788228419618550841369),(1254,11142189240628413808657),(1255,9298248985426789818518),(1257,98416425255046),(1259,8412584591307564245134),(1260,1089933784066957327),(1261,1053944573828915243),(1262,15975362285431414972430),(1263,576524531696025650),(1264,128107534418070),(1265,11437499272096421175334),(1266,128107534688406),(1267,11142189231282564939793),(1268,118207567044679),(1269,100062000963623),(1270,11585118260682304167978),(1271,13651113095330943262770),(1272,385039),(1274,74054823978158554413744268),(1275,16376070311),(1276,8633913992243559088167),(1277,102265051283483),(1278,10551803340134145040398),(1279,13577366650333306880080),(1280,1582191371073917348503010435743750),(1281,73146875099735434166681735),(1282,105557411618831),(1283,579413066993516285054074077322),(1284,828762946549137542),(1285,8412584591307564245127),(1286,68915892971992665942253714),(1287,13208386729564038815782),(1288,55012618834602977764950150),(1289,8412526042313250930856),(1290,98967590600734),(1291,119853277724753),(1293,65289410570967669760229511),(1294,6510223377),(1295,106114684625056),(1296,119857236893723),(1297,819718361281486902),(1298,1012654900665982928595003195398),(1299,7969961829223346929810),(1300,96768768532615),(1301,869298094457921712),(1302,1139516821147680944),(1303,1139540463667871925),(1304,100949475365906288218857486),(1305,1053962721006289067),(1306,13355929156955920621615),(1307,1135026959375114270),(1308,869297544702066861),(1309,12885540897),(1310,9298212923638247186507),(1312,4722848400468722704410),(1314,105559962165281),(1315,1089954680358510679),(1316,1139516820946280621),(1317,8929061902373466046630),(1318,869298643206905886),(1319,16616688715104353277841031299877453839),(1320,118207567413331),(1321,203417369329699),(1322,109412682375302),(1323,100062068351030),(1324,19109680895795185690677187267669344262),(1325,309519165923789313519502458912),(1326,134152768118934),(1327,7584088145),(1328,1245217),(1329,4722884447410435317786),(1330,129666223359703027364331542),(1331,13355924648408021327914),(1332,13651113095330339184727),(1333,12765664862997775466522),(1334,8412557571359201657000),(1335,8412526040113757872262),(1336,869297544769167533),(1337,1135041812513841332),(1338,981838051120783391),(1339,819684821075894287),(1340,106115489980585),(1341,1012654900665982928595003260938),(1342,9298248986526368587956),(1343,127556302331993),(1344,15638143144),(1345,794705),(1346,101167351849095),(1347,9298262511619103187123),(1348,10551749296938616569873),(1349,3288719390),(1350,968375087236792467),(1351,1103514962096447634),(1352,11437499272096421175318),(1353,9298262528113656627335),(1354,128649974784033),(1355,98967590600782),(1356,100060793004071),(1357,981870484633411611),(1358,1414190210337841178),(1359,119853948862539),(1360,98967590600800),(1361,11437499272096353927190),(1362,1292566082363932698),(1363,12618090910408099020822),(1364,111225898279994890608189457),(1365,1932092074401251350),(1367,11437373169657520111647),(1368,3367548648892260790728930442054176270729756678),(1369,869298093987987513),(1370,14955417426364607916704153666395979791),(1371,96718788444595699669393440),(1372,11437247068317056942099),(1374,777516413555760094553181634604),(1376,106115154460838),(1380,9298262516566905512115),(1384,2373324208112046637570628149190690),(1386,64684320575451787437424774),(1388,792729753094307879),(1389,123315045737123898500644930),(1391,6863017558368784269427),(1392,3383424),(1393,222109000056931),(1395,1135026959375114256),(1398,981870488190181403),(1400,7342512083313423121744144143638577),(1401,1914089222441812010),(1406,562985691509047338),(1407,106115020071065),(1408,123314123386407213708361757),(1409,309514329630138465305336471574),(1411,8043744286519219970071),(1415,20771215915288153484462613428554760226),(1416,119859250946183),(1417,6863008500583537827867),(1421,128651249950798),(1422,98967590600816),(1423,111829881506892948957519927),(1424,122407096840672632358789126),(1426,108203104088588605979025455),(1431,837722860897443871),(1432,1053944574902657067),(1433,102258474082319),(1434,5234892847),(1435,86445317270822096967688251),(1441,309514329630138465305269288977),(1445,139102717927605),(1446,98967590600720),(1450,1360206940273500198),(1451,138554169466958),(1452,8929075414271926919334),(1453,114857251076315608934629436),(1454,828761299496566952),(1456,2332702436106670014641409597054993),(1459,66498041350774506225090708),(1460,133048558166097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522541,get4 s2522541 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522541 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x283410f82e70669 0x10a446a896083d3 0x18409d889b0b3a 0x1b5c3fa86b507b6) (w 0xb9e38a880f0fca 0x1fbc0d08b610d79 0x15ac38f86df0ffe 0x22dc1738031128e)) (q (w 0x99c2a5809f0496 0x7a40618a610196 0x5cc54280111186 0x99412f8299053a) (w 0x1a2c09a88928023 0xd6c55341358aca 0x10dc22080ce82e7 0x7a64f787fc8343))) (q (q (w 0x27bc37d42e79002 0xb9e17380ef0dfe 0xb9c37c80ef0ff5 0x2404016889311aa) (w 0x2b244fa8a8685cf 0x111e480886c8883 0x42173c2e70e1d 0x13e45b853f009e)) (q (w 0xa6409f83370d21 0x14cc214874a8913 0x1f4a2ffc66d135a 0x14cc21485ff0e96) (w 0x27c22b8ac90bff 0x19b414c8489009e 0x101404e46058a7e 0x4a4093853301ba)))) (q (q (q (w 0x27612f82650882 0xffc20e86cb0b75 0x6841a789f10a66 0x994084809d00ae) (w 0x122402788c3013e 0x135c1b286050cda 0x71419a80110006 0x97c133853f0446)) (q (w 0x10742e040578532 0x146c53989b705ce 0x19b42a588c70bfe 0x135c1b2833500ae) (w 0xc04f824b038a 0x88c244804f0022 0x99c29f825f0532 0x152429f82990692))) (q (q (w 0x28dc38a401185d2 0x15e038871a809f 0x203204ec7b3100d 0x1c5206eca8314be) (w 0x8d44c441299126 0x1a9416389ce8343 0x88e008825f04ce 0x292a12fc1b310f1)) (q (w 0x1032132c1b90a4a 0xdc401f426788ba 0x10bc05584168533 0x215c18682968157) (w 0x29c40ce8a6c852f 0x1f6a173c2a30542 0x15043ee87e10d16 0x292419a891905da))))) (q (q (q (q (w 0x146c13f8b5d048a 0xa8c1508a5d033a 0xa6c38742e9858a 0x92c14e821f00b6) (w 0x146c345421f813e 0x1f6c10f8ac113ee 0x1bbc17682010a82 0x270c19a8a7d0fc2)) (q (w 0xb140c182451492 0x8063ee879305d2 0x1f6c3e98a830e8d 0x1f743c986a10a8e) (w 0x8a43f0870f027e 0xa14515852b10ae 0xb140ce89f7152e 0x80610082e9013e))) (q (q (w 0x9fc10fca810a61 0x91c506829b9352 0x2b0404782c51186 0x2c0c2a187d0853b) (w 0x1f8438787d31506 0x2d6429c813f0f26 0x80414e833b066a 0x806174809f058a)) (q (w 0xa76509819d03d9 0x1bf441b84650985 0x150c38f87ff15da 0x20ec379871485d3) (w 0x231c46f4349901a 0x22dc01887d287ff 0x1f4a100c201080b 0x1f74100841d8ad6)))) (q (q (q (w 0x107620e87dc8403 0xb14524896f152d 0x2b041c0841a8883 0x98e13185730a4e) (w 0x9f615d827d066d 0xaee44988750c89 0x8041868a790881 0x101220ec41d080a)) (q (w 0x1a22202c41d0cda 0x1f843e884eb08ba 0xbac07481290fb6 0xc1c515821b0a96) (w 0x27dc0cf851b14de 0x88c04f829f033a 0x9c2a48a7105ce 0x230c14b813f080a))) (q (q (w 0x80420e866d058a 0x4600882a28403 0xa7a10dc2c51582 0x8d459840118022) (w 0xa7e15e885a8447 0x268a0f2c00503c9 0x15b455b42bd8ad2 0xd62b58034880b)) (q (w 0x5220ec567120d 0x15ac1d540158ad6 0x11062b7847a8757 0x2d6a232c16908ed) (w 0x159412444778c82 0x21e1a080868493 0x2962088c40b0221 0x12f447243418682)))))) (q (q (q (q (q (w 0xc7c480832c88f7 0x7f62b481fc8913 0x24ea15fc2bf12dd 0x31c03d44c38ad6) (w 0xb3c165800680f7 0x209c161890c8a4b 0x26343f145658fb6 0x24b22b3c8fd0776)) (q (w 0x1e5436987110292 0x5263f186b10fde 0x9922b4ca9b10a5 0x9aa132c17f058a) (w 0xafa135c2c51186 0xdf420d42bf82fe 0x106e03186b486fb 0x292413585390581))) (q (q (w 0x14e4525456d858a 0x157c4fb456f858a 0x9944cb82c50ade 0x14e4431426584d6) (w 0xb142b6826502fa 0x19b4132c53f057e 0x265c183826a8adb 0x20ec4f3456f9472)) (q (w 0x80447d884b0d6a 0x22dc0188811101a 0x15ce0c5856d04ca 0x1c540618a611235) (w 0x2b04151809f13a6 0xc416282010ae6 0x26a2061c56d116e 0x28a44eb88bd054a)))) (q (q (q (w 0x30c13288c30a82 0x2b04151808f0436 0xa6a152c2c5150a 0x9941628a7d0582) (w 0xa6e10d8ac10186 0xa945058a07132d 0x86c16288c3150a 0x2824061829b04c6)) (q (w 0xb1456082a3011e 0x18f430d8566811f 0x1fd210dc375078e 0x32410d8811026a) (w 0x27c50482e9111e 0x145c2a188c70542 0x4fc14e84031386 0xcec2b782ed050a))) (q (q (w 0x230c02d821d132e 0x67410082650ada 0x23c4fb851b033e 0x221a064c0c3058a) (w 0x19ac4cb413589d6 0x674131826b048a 0x32606480c3011e 0x1c8a10dc5650fd9)) (q (w 0x1c7a14dc6c11246 0x23c06180c9011a 0x86c3a3829a811b 0x44c404421b9506) (w 0x2a3414f808d0436 0x27c09f822902de 0xa141508857066a 0x15b406484031232))))) (q (q (q (q (w 0xb144fb820104ca 0x236061808f033e 0x1e643fa848b0e29 0x1612064c13f0d6a) (w 0x5be3508113946e 0x1e943ca84690f2d 0x2a3414f816f0d9a 0x324541813f013e)) (q (w 0x151c48c82a110ae 0x152453e82850ada 0x27dc046854104ca 0x32610082c5011e) (w 0x32439686a10bed 0x27c2a3819f0ada 0x215c09f89190542 0x9942a48a7d050a))) (q (q (w 0x23c4fb808d0a82 0x267a046c0c3058a 0x2784246408f8146 0x29f40bf86cb013e) (w 0x30e132856d058a 0x1fd454f80fb0741 0x30c2a0880b0a86 0x1c54031808f0fca)) (q (w 0x1ad43cc880914be 0x326100856d101a 0x18c0b7c5430185 0x2a436d417f8402) (w 0xb1453e8aff0d96 0x67e3f582650ada 0xcec0ce816315a9 0x67c131864904d6)))) (q (q (q (w 0x20b409a86f91386 0x2340048003058a 0x9942b68031116e 0x9fc45484028437) (w 0x33c4a882a10546 0x216447689c30852 0x23c3f981350de2 0xc162817f0436)) (q (w 0x22dc541808d0012 0x9942b680c90062 0x1fb2067c20100c6 0x33c413808f02de) (w 0x151c10080630ada 0x67c2478148819f 0x2314425861d0b46 0x30c2b1886d125a))) (q (q (w 0x8040648a830ada 0x5260518566826b 0x27c214897b06f5 0x219431e897f002a) (w 0x5fe10086210c36 0xa841bd851914b9 0x67e0468003058a 0xe34266867b1005)) (q (w 0xd421481bd0a6e 0x166c462863d002a 0x67c04f813b0b42 0x15040a4817f0eba) (w 0xc16280cf026a 0x15b40648a83011a 0x33e100806304ca 0x1ffc0b8854109ed))))))) (q (q (q (q (q (q (w 0x80403180c9026a 0x25742b14135819e 0x4d40b788290fde 0x8045418063019e) (w 0x29fa067c56d0192 0x4d64718859099a 0x15b40648a830d76 0x151c13286c10d7a)) (q (w 0x27c0cf86b08293 0x1acc5738b03081a 0x2a0c06786c10292 0x33e132856d0192) (w 0x526132856d0225 0x52409a85470e39 0x15b4067871f0e46 0x33e0648a8304ca))) (q (q (w 0x1d743d0838d0f2d 0x30c0bf85410a86 0x234001808f0f2a 0x1e7c3d1856d0192) (w 0x1c2c10086ab00c6 0x27c33840c3819e 0xc44f884030692 0x9942b688b7115a)) (q (w 0x27dc0c5808d0006 0x32616280c30022 0x204452f84f31285 0x36c29b84cd10a2) (w 0x8a42a58165118e 0x674135856f061e 0x9c1738a710a92 0x99446180c903ce)))) (q (q (q (w 0x146c14b8201011a 0xb14061801113ee 0x6e414281c08187 0x230c4fb8921043a) (w 0x10fc3f240c98006 0x2024032808f14c2 0xd2c018880d0d6a 0x9f4506826b116e)) (q (w 0xcec10280c91582 0x804061813f10ae 0x242b682c51186 0x29c3bf4031811a) (w 0x12c095408d8daa 0x2282047c119022a 0x3ec07540c382c6 0x33e0d981388193))) (q (q (w 0x224a06dca3d1005 0x3ae3c086d7014e 0x1f4c40586470175 0x1aa205dc66d0fea) (w 0x1c243bf878f0d0a 0x117c18e41158ef6 0x4d64bf86aa8233 0x1c520a4c4390b8d)) (q (w 0x8fc2ea41138226 0x5fe22e87e082df 0x67638f80710fb9 0x1f42047c08f0249) (w 0xd6c209417f82fe 0x298457f8154833f 0x6e617a86948367 0xb9417a82571071))))) (q (q (q (q (w 0x2dc38d41c185c6 0xf1c3d141e78f0e 0x22401880128403 0x1ee41e387a88113) (w 0x86e2008406840b 0x2b6a10ec8db0ba9 0x98e24f84a30786 0x156c4e381f90af1)) (q (w 0x996196832b035e 0x1192135c37315b5 0xb8416f804703e2 0xa161c683b884fb) (w 0x1bb214bc4eb13fd 0xbcc3d4429b9536 0x75c48b429d8dde 0x2a4442a8672853f))) (q (q (w 0x167c2c0859d0bd2 0xa9603683d48547 0x1dfa160c39f0689 0xf2c55442c59626) (w 0xb9e3b484c485cb 0x1284426842d1601 0xc3e1b5860e85d3 0xab44e488770af1)) (q (w 0x2c455c431d8552 0x6d40d584c6865b 0x1e84253879e836b 0xd265118788868b) (w 0xf24031895d0b41 0x75c433434b92fe 0xf5630f83bc8743 0xe12200c5bd03c1)))) (q (q (q (w 0x53438f43858392 0x1142201c7b90d7a 0x2382203c3db01f6 0x141a209c7b90876) (w 0x18400e443b92f2 0x175c4d842338466 0x1f9a234c80d1016 0x12cc3fb881f14d2)) (q (w 0x2164532448b8972 0x8cc2d8448d90da 0x203430588108467 0x2104487449f8f32) (w 0x1450144f3857a 0x161427f81fc800b 0x1d9457144f79162 0x13fe0eb887b10ce))) (q (q (w 0x181c3b2815d0311 0x8b4118857902ee 0x13fe0eb88dd09fe 0x145e39188e30e3d) (w 0x1bea28cc0a7121d 0xc5c006455b8d4e 0x299c3a443138626 0xc022b2c16902da)) (q (w 0x1db428583018cfa 0x13ac4f684e115fa 0x16c42c388fb0cba 0xc022b3c2f50d16) (w 0x165428143018eda 0x138457e85670a16 0x23ec32e88c513da 0x1a2c1fd85b10b0e)))))) (q (q (q (q (q (w 0x13ac0fe83a705ea 0x142c1b888fe8a17 0x1d1c28182ad074e 0x180447d88c50956) (w 0xbd434583fb0b62 0x164a1b8c4eb03fa 0x142e09d813700be 0x200226ac9cb09a9)) (q (w 0xcea240c4810a96 0x38c1c1803b0386 0xf44240438381be 0x1844078947106a) (w 0x6b437f86bf0e42 0x29c36544818ee6 0x1c8437080310f1a 0xe3c03f84850902))) (q (q (w 0xbb44aa438f8ee6 0xe8c1b588aa8903 0x1d741ba89af07ee 0x20d403883c70986) (w 0x222405981390b26 0x21b436585a30c3e 0x251c390807100fe 0x1e3440f87cd0ea2)) (q (w 0x1dcc1c787a50062 0x24fa1c7c7df101e 0xf0c3074485814e 0x262c3a5885908b2) (w 0x159e4368889136a 0x15b611782b51311 0x3d4449808308a1 0x8ca228c86d0c66)))) (q (q (q (w 0x1dcc40f87cd0ea2 0xe3c3dd807f1202 0x185a1c7c7210d7e 0x7b22b7c1070216) (w 0xa820dfc17d037e 0x2bc1ae41ed8592 0x103c1dd435d87ba 0x15f21eec4c3078e)) (q (w 0xa14034806d08a2 0xc3c2b1861d071a 0xc3e2b1861d0d3e 0x1e9439089d904bd) (w 0x15ce4a3807f0a92 0x1f343a8830f0fbd 0x116c42c83f7103e 0x20c44a3807f0b0a))) (q (q (w 0xc3e39086bf0ae6 0x20022b9ca251315 0xe4a2cac30f0a7a 0x1db443f868b04ee) (w 0x15bc10180288b3f 0x1a2c549882105da 0xa0c16884090fe2 0x14dc4798a470a36)) (q (w 0x10a41c789a10a5e 0x1bfc187880108ae 0x1eec01884cd08da 0x21641b98adb0b3e) (w 0x238c0d887cd0b0a 0x20e4570866711c2 0x1fc4a388310b2a 0x20aa101c751103e))))) (q (q (q (q (w 0x2af4126857f09a2 0xc42a4878d0f4a 0x154c27a85d50f76 0x82440f87510a0a) (w 0x2b84333807f071e 0x20e426d886f0bd2 0x20042a382028507 0x20c2101c835061e)) (q (w 0x16e441c828311c2 0x13a4455860f145e 0x14141d584cd06e6 0x91c41a88210a0e) (w 0xe3c40f87cd048a 0xfdc22b8ae10cce 0x1fc4a388590b0a 0x20d2141c2030452))) (q (q (w 0x8a429b84cd0a0e 0xa0c3dd8989054e 0x216421482030452 0x251c570866700fe) (w 0x4f203fc80f16d2 0xf6428a413d81f6 0x19842b8860904a6 0x13f427c886b0cbe)) (q (w 0x11400d81f90362 0x283c10c890506da 0x158c32885b1113e 0x43c1d2886f11aa) (w 0x74c27041f9894e 0x28c34f420389de 0x8fc0a688b08147 0x94e2538588847f)))) (q (q (q (w 0x18e031895712fd 0x22aa042c0850a29 0x1fa141c45908b6 0x82c16f430f8a72) (w 0x1c121c7c25713c6 0x95427f43a583ae 0x227c32e8257049a 0xf662d88563074a)) (q (w 0x1b7a204c54300fd 0x29dc354446d8ad6 0x1e2c2b5878089eb 0x11b623686d689f3) (w 0x13fe3ff856b0fe9 0x150e598856b13b5 0x154e405856b105d 0x150e2a1853f0cd9))) (q (q (w 0x2c922a2c54500fd 0x23dc2b7c8671086 0x1e8c2b587988b2b 0x1bf42b586f48b43) (w 0x170646682de8b77 0x171e58e856b1541 0x85431782370cb1 0x240401885ff8432)) (q (w 0x15ac0ce46058a86 0x15ae2c880610d6a 0x287c19c83190b8d 0x1652303c66d1202) (w 0x17642c182a70a36 0x1394270833f09f6 0x15bc2e184b50cb6 0x2022272c867094e)))))))) (q (q (q (q (q (q (q (w 0x3b42c844fb8b96 0x168427284fa8adf 0x14e403f82290a86 0xa8c28c44e58a7e) (w 0xa8e48080a701f6 0x1fc29e84ff0b22 0xb4c236813f0a72 0xcd429f85a11202)) (q (w 0x154c48084e50672 0x1396480803109f2 0x1466480803109f1 0x18122afc55f0a61) (w 0xb7c2f6884b0ad6 0x14e403f85a104ae 0x139418682ed0a86 0x139633685191202))) (q (q (w 0x4f22a1c2cd0b8d 0xb442a1413d80e2 0x14ec33645439202 0xb343b044e589ca) (w 0x150c295821e8ad7 0x91453c85c70ad6 0x87e48084e5116e 0x13e4151853f0b41)) (q (w 0x11b418789010062 0xce409f833505a6 0x13fa10fc901043e 0x87e2c8821f0a7a) (w 0x139445b82470b8d 0x240410f83150632 0x4c453846c8547 0x240401884ad0d36)))) (q (q (q (w 0x19d4288851b0b22 0x19cc2f785eb0b46 0xc6c2dd854305da 0x95c1518607027e) (w 0x1fc2a984fb094e 0x87c18a83190a72 0x16ec2b789010a76 0x1464480821f0636)) (q (w 0x240410f830d0b42 0xf04152421f8cda 0x1a342ea42a3878a 0x87c3d187b90bb6) (w 0x1b24343850c854b 0xc3610f8ae10c8a 0x33e10f8071019d 0x1f843e8820d0f25))) (q (q (w 0x22840a0420d819e 0x1e8a0a0c13f0442 0x1e9c3d087930b1e 0xc6610f83288443) (w 0x20bc41b83530ffd 0x10ea194c21f0e3e 0x59c2e243c1843e 0xb821e2c16902d6)) (q (w 0xd7221dc0fb05ea 0xaa413e435d81ea 0x89a13ec1af04ae 0x87c14082570422) (w 0x11b62a0807e844f 0xcba272c5090a59 0x14241f7432f843e 0x128e10f84a287df))))) (q (q (q (q (w 0x140227cc21f0a09 0x87c28144fb843e 0x140610f855689ff 0x1272250c21f0941) (w 0x87c195449d843e 0x140e10f85068657 0x5d2282c21f0d95 0x87c3a541758a12)) (q (w 0x143610f86028a0f 0x25d228cc21f0d05 0x87c34c452b8a12 0x14e610f8ae08a5b) (w 0x1a5a2a0c21f0b61 0x87c4374543843e 0x155e10f886c8aa7 0x224a2b1c21f0ac5))) (q (q (w 0x87c1f0456b843e 0x15be10f89ca87c3 0x21622c1c5091331 0x142423d4591843e) (w 0x165610f885e88f7 0x16122d0c21f11e9 0x87c3444585843e 0x16ee10f86448b63)) (q (w 0x194a2e1c509136d 0x87c2f345c5843e 0x172e10f85d48b8f 0x124a2d9c5b300fd) (w 0x87c4824493843e 0x103610f840c8bab 0x246a2ecc21f1139 0x87c48a45e7843e)))) (q (q (q (w 0x17b610f89168bd7 0x24a22f7c21f1245 0x14244df4603843e 0x181e10f88608c0b) (w 0xff2304c21f1249 0x47c03f43fd8a12 0x57610f815c823f 0x26d2306c21f0d91)) (q (w 0x87c00e4617843e 0x186e10f8a62803b 0x1e2310c21f1311 0x14241f54079843e) (w 0x51610f814487d7 0x11f2140c21f0501 0x87c1a9447d843e 0x1fe293807e86a7))) (q (q (w 0x462087c21f021d 0x87c3ba4119843e 0x118e10f84628a4f 0x4a20fdc21f03f5) (w 0x87c2374129843e 0x99e10f826688df 0x172215dc21f0575 0x87c4ef45c98a12)) (q (w 0x87610f821c8c4f 0xe4a0b7c21f02dd 0x87c25d4393843e 0x6e610f81b88977) (w 0x2902172c21f05c9 0x87c4b8463b843e 0x70628481c08c83 0x98a12fc21f04bd)))))) (q (q (q (q (q (w 0x87c1744263843e 0x44e10f811285d3 0x992075c21f01d5 0x87c2b64265843e) (w 0x8ce10f82328adb 0x68214fc21f053d 0x87c27b41a1843e 0xdc610f837089ef)) (q (w 0x159a245c5090915 0x14240024567843e 0x135610f84d4800b 0xc02322c509151d) (w 0x14242464301843e 0x87c228448d843e 0x142610f859e88a3 0x28a0fcc21f03f1))) (q (q (w 0x87c1d240a3843e 0x87e10f83d8874b 0x1eba1ecc5db0f45 0x75c109449f893e) (w 0x167e3cb87ff0ffa 0xe4a2edc4a714cd 0x129c57942af855e 0x1f643ed86498ac6)) (q (w 0x19661e980c88ca7 0x197e3d085950f3d 0xa6627c829909fd 0x136445b81c5037d) (w 0x14cc2668381164a 0x158c32887fd0a62 0x95c3fd81e90a36 0x1e5c29d855311aa)))) (q (q (q (w 0x6fe187853d0a7e 0x278426284110111 0x2221c0c09f099a 0xf4c1a88411084e) (w 0xb043114427813e 0x44404483e3086e 0x10a421384c5099e 0x22dc0dd83810a5e)) (q (w 0x278c14888cb0106 0x146c1fa81bf054e 0x1fec25381e90a2a 0x177c315865111aa) (w 0x15042ab85630aa6 0x1fe4187828704ae 0x1ffc3fe87f70f86 0x14f429f87970a76))) (q (q (w 0x15bc3b689b28223 0x121c3fa41bb865e 0xb2436a81bb037f 0x7a428d8531054e) (w 0x1e5c3fb873b0a9e 0x129c01887ad0a7e 0x14f429d87fd061e 0xcbc57883928377)) (q (w 0x23a0f4c5630cba 0x2fc06c85a50aba 0x7b429b85310abe 0x14fc09f81bf0592) (w 0x18da05fc0310a7a 0x16441d383f31602 0x178c15b87f51262 0x1cf40f785ad0afe))))) (q (q (q (q (w 0x16842cf88b70c0a 0x2b7c214851b0316 0x7a415385370a62 0x6ec1258251017e) (w 0x133426884cf133a 0x1fdc39d87c30a9e 0x1dfc01887ad0ffe 0x17e43fe84a70222)) (q (w 0x23542a0889f0a72 0x1e5c29d830f0aa6 0x66205fc53d0a7e 0x15bc19781a10352) (w 0x1cf436a81bf03de 0x2b7c15382c70592 0x13140c58021057e 0x17e432880bf141e))) (q (q (w 0xc3c29c84a70ac6 0x1ffc3fe87f70e76 0x1eb429f87970a76 0x14f4088877f0062) (w 0x1dda010c53d0ff6 0x2fe3d0879f164a 0x4b206ccb250ef1 0x3643db41118cf2)) (q (w 0x130c3c940d98f6a 0x18ea0ccc7a30f32 0x130c3bd41a984ae 0x130c3c541bb8f16) (w 0x7a62b7876c837f 0x7be4ca86290a85 0x89635482250f01 0x1762148c45d0b09)))) (q (q (q (w 0xbcc1c942b780c2 0xafe3d486ef0f26 0x19e432b801f0259 0xaa415685ad0afe) (w 0xb06117818e803f 0x1c22014c1e30051 0x78e3bb877f04be 0x2a163c1b30d21)) (q (w 0x3a165c2cb059e 0x1ada007c741029e 0xe064038719029e 0x7ea213c5591429) (w 0x56c35b4227844e 0x2a820adc8070db2 0x110c2884315862a 0x8940dd44378952))) (q (q (w 0x16820ddc7810852 0x1e021ebc3d707f6 0x6fe112877b037e 0x37a243c42d0711) (w 0x133449e4037806e 0x1e604f807889f3 0x180c30d85510c4d 0x154a2a8c25707b6)) (q (w 0x19222aec8df114a 0xa9c15d455f89d6 0x167e15388c28577 0x1f5a065c0cb0009) (w 0x2074403809d06ea 0x178e29c863d08ae 0xbb404e859f0655 0x14e42fc85e30ac2))))))) (q (q (q (q (q (q (w 0x60439884bf0982 0xaf22f1c185030e 0x178c3ab809d0b3e 0x1e7429c85f90e62) (w 0x178e0c38181030a 0x19ec11d850904d5 0x12c42c784c306ea 0x60439887c70e86)) (q (w 0x199c4038185030e 0x2743eb881d0a72 0x1cc450a876f1112 0x201c0c281870302) (w 0x2762f185491032 0x178c04e853f1049 0x115c1c08506813b 0x10a425f84c10ac2))) (q (q (w 0x3c437b426b897a 0x9ac176831b0c06 0xc43c28021061e 0x3c604e853f0f3a) (w 0x18f424e83d11699 0x10243fc845d0a72 0x6140c080f10eae 0x10a425e426b830e)) (q (w 0x1c62135c81d04d6 0x2a4446182d31132 0x15042ef87850b3e 0x2743ce803104d6) (w 0x10a40ad868084d7 0x1fe425e88c305a6 0x1d5c04e826b0a96 0x61c0c2818101e2)))) (q (q (q (w 0x3c611485d8813b 0xce20adc237056d 0x27440341818616 0x243c07d8630813b) (w 0x1e8c0d08790830b 0x9ae5558556830f 0x1412007c00f0bed 0x1ae4404814f00c2)) (q (w 0x238423f86e880c3 0x2d0c41642b787a2 0x20243fd879f0d72 0x2cbc3cc43818e36) (w 0x8940c9829504ae 0x155c2d180611272 0x2a8a030c5430b02 0x1c6c384870b0326))) (q (q (w 0x1862a1858100c2 0x1dfc3bb8b030f1d 0x11fe38482250f02 0xc066843f01a1) (w 0x2744be449d8062 0x3341c289a08963 0x12f624e80310006 0x12f407388f10595)) (q (w 0xc400180cd02c6 0x18225ec09d093a 0xc408f839d0a92 0x1d4093805308a6) (w 0x91402a81ff116e 0x268202ac1630666 0xccc02a800b038a 0x12740b180d1013e))))) (q (q (q (q (w 0x33425e809901ae 0x15604e80310006 0x72a030c1c51109 0xc40d2806109ae) (w 0x14a030c4b10006 0x14e2a3839b03d6 0x168c44f813d16a9 0x150454584a5166a)) (q (w 0xe042ec81930aae 0x1841a7805308fe 0x22dc03a89f101ba 0xc5c18d809f0062) (w 0x287a029c09d0616 0x26c0908053048e 0x35c25880d101aa 0x12f400180cd02c6))) (q (q (w 0x2682029c0550062 0x47416580e70392 0x2740b183170962 0x1c24112850480ab) (w 0x7ec2ec871a80c3 0x91c45b89f100c2 0xc416783330452 0x1c2a03ac0e902c6)) (q (w 0x47c0fd850d04ae 0x27c15380d7011e 0x15407481631222 0x1274029810b0212) (w 0xc400180d1019a 0x186018809f00c2 0x284412282cb1221 0x23e04e80030062)))) (q (q (q (w 0x23c45b89f100c1 0x14404f805500ea 0x33424e8053009a 0x5ea026c0310006) (w 0x2741a74051818a 0x15604e843880a7 0x32030c09d083d 0x274005400d813a)) (q (w 0x1e04e80068017 0x1a9203ac09d08e9 0x2744b9408f813a 0x26e04e85248133) (w 0x522068c09d0625 0x27416540d5813a 0xcdc1238314813b 0x261a06bca490676))) (q (q (w 0x228419d8337048e 0x42629c866681cf 0xc243cc80ed01d5 0x22840a083390dea) (w 0xb4c1688aa1048a 0x3ae018831f059a 0x1fc3cc80ed0c05 0x13fc55084cd060e)) (q (w 0x91c12282ed0dea 0xcec19b80e70452 0x1e04323810901d6 0x1fe40687150062) (w 0x228c16682d11541 0x26203fc07f01ae 0xa204cc07f0662 0xc4198809902fa)))))) (q (q (q (q (q (w 0x152c463402980fe 0xbb418588110aba 0x202c4068335145a 0x3743a340298052) (w 0x14fc405880d1022 0x80a014c0290452 0xaac0cd8579094e 0x95c54882950562)) (q (w 0x17c2ba85b50812 0x58c36b86b50a16 0x3dc07987f50dea 0x15ac30485050e9e) (w 0x1e0440287c50e7e 0x168c3cc813f0062 0x196c2a185810aae 0x266405880d0aa6))) (q (q (w 0x168c0538b370dad 0xc43c085570132 0x82401487d30f32 0x2b42014c07f0e2a) (w 0x15741c985cb07f6 0x2bfc213407f8d16 0xa4204cc1630186 0x1c4c0aa80d790ba)) (q (w 0x1c5429f854b0e46 0x1c8c06b871281bb 0x1c5429f854b01af 0x26406e40e794c2) (w 0x150a06ec70b01ce 0x7cc4e040e78c9e 0x187441e87c481d7 0x1efc19f833d0ac6)))) (q (q (q (w 0x3e409c411d8f96 0x28453d411f80d2 0xf4c2114121823a 0x49e262851506a2) (w 0x4da02bc0571531 0x21c20a413d954a 0x5ee17a88108293 0x5f6059819711f1)) (q (w 0x1d120d2c30f0379 0x7260b3816d0996 0x15020e5c2bb0725 0xdac05141eb90ca) (w 0x7fe08e84950506 0x2b7a101c11d1119 0x10fc212426184c2 0x26bc30f84468557))) (q (q (w 0x1ee41ec83928563 0x6bc52789fc8577 0xa942d1825103e2 0x15ac2dd85ed0576) (w 0x1c7c40d874d0aae 0x1a341ec86fd0f46 0x1642152c11d0f72 0x15ea15dc46f0766)) (q (w 0x1dac14a8443032e 0xa92165c11d016e 0x129c41742a593f6 0xd6c44a85848613) (w 0x16dc1ca819b077e 0x1b415d857b0afa 0x179c2b5850501ee 0xaee08e85570c3e))))) (q (q (q (q (w 0x2342189c2ed05bd 0x4742bb4315823a 0x608e80008663 0x15f219cc11d0af5) (w 0x47431b433d823a 0xd3e08e88aa867f 0x16ba1c0c11d0c1d 0x4742b8439b823a)) (q (w 0xf6608e8574873b 0x14a21fdc11d1101 0x4744d5441f823a 0x109e08e88828847) (w 0x1d6a21cc11d1389 0x4745584453823a 0x11fe08e8ada88eb 0x1d920eac11d03a9))) (q (q (w 0x4740d34495823a 0x127608e88cc834f 0x2c02252c11d0b25 0x47408144b1823a) (w 0x12f608e8ab48207 0x7225fc11d1641 0x4744c5401d823a 0xc4608e83108983)) (q (w 0x17ea181c11d0605 0x4741ca44cb823a 0x46608e8118872b 0x98a26bc11d1401) (w 0x4741744263823a 0x8ce08e823285d3 0x159a1b8c11d06e1 0x47426a450b823a)))) (q (q (q (w 0x87e08e821e89ab 0x2c3a0fcc11d03f1 0x4742e04525823a 0xa0e08e82828a53) (w 0xe922b0c11d0ae5 0x54438f411d823a 0x46c2b443a58f72 0x136004804c8acf)) (q (w 0x85208cc1470231 0x4e4244856985b6 0x15042d18601113e 0xd43544447888e) (w 0x283a2b8c78b0f02 0x14dc13084cd0316 0x10b4215833e84c3 0x18742c2884d112a))) (q (q (w 0x15ce29c863d0ac6 0xeea1d9c3b3082d 0x7d4229457593d2 0x7d61c68a6709be) (w 0x21a073c0e7141d 0x1dc2229c369074e 0x12f226fc1af03e2 0x12f60b9835b1336)) (q (w 0xb822bbc39112b1 0x15aa170c2df008e 0x7a145c5bb0516 0x129c17886510cea) (w 0x172c2b185430c42 0x1d3440d882f1162 0xbc40218464803f 0x95c2dd828104be))))))))) (q (q (q (q (q (q (q (q (w 0xc422bdc2a9055a 0x17e42ef81db075a 0x14e42a0828104be 0x1d3440d8829003e) (w 0x180c3d1401f905e 0x17435e457d82e2 0x1d3409c8137034e 0x1d342bc817103d6)) (q (w 0xe742bc405d9036 0x1c8c0a887bc826f 0x2a4419182de83d7 0x150c2a085810b0e) (w 0x7e4324459384ae 0x16be24b861a8b3f 0x14b4216842b0711 0xd6c1f083db06ba))) (q (q (w 0x155c319862b0b46 0xd6c1ea85568b6b 0x130c27c83c087ab 0xdcc01f43c18c42) (w 0x1224197801504ea 0x161200ac5f90c7a 0x187c1df83b90746 0x3d41ce403f8aae)) (q (w 0x484282856b00da 0x13e62ab85a3023e 0xef2050c0a10671 0x1e421dec06d06be) (w 0xa0a2e0c7ad01f6 0xee400d836b073a 0x47c07a8449076e 0x1b41ec80bc8893)))) (q (q (q (w 0x2f608f8879121e 0x15022e5c41b04bd 0x120428645e3803a 0x184a240c2570c06) (w 0x1340bc43d987b2 0xdc0034179818a 0x3a01bc0c50136 0x55453080c1009a)) (q (w 0xb3c2918a4c8137 0x602291c155062e 0x60601b8b11040e 0xb3c06f81c30665) (w 0x35452a80608387 0x24c0e1800d00b2 0x12c0c0809b001e 0x298409f81250256))) (q (q (w 0x38a025c1b302aa 0x24e1678061887e 0xc5c01b809b01a2 0x29840d981550096) (w 0x27403040d1827e 0xdc04d80d1001e 0x6cc0aa804b062e 0x3a025c13f14c2)) (q (w 0x1860aa810b020e 0xdc04d85230705 0x554530813f062e 0x2324029409d8366) (w 0x1540708039004a 0x184062803700b2 0x12c04e81250256 0x6cc0aa8a61027e))))) (q (q (q (q (w 0x10f40628a1a8073 0x1561bf84248097 0x10f4025809b01c2 0x554530813f00ea) (w 0x10f402a40398072 0x12c049803a8097 0xee04d8a61027e 0x26c01d82d301bd)) (q (w 0x2c4201dca61027e 0xe41038123035a 0x4fc0d98037062e 0xe6530803b02aa) (w 0xc5c01c82d30665 0x298409f803b006e 0x3a01bc1b302aa 0x25aa003c0070016))) (q (q (w 0x10fc4d082d302f2 0x109401283848017 0x134028400f81ca 0x26840058007001e) (w 0x6cc09f843f05a6 0x5545308037012e 0x1e644ee85408017 0x2c34840259016)) (q (w 0xde52288088017 0x180a01cc1eb1021 0xdf42c1403b9442 0x31c4bb82c90a6e) (w 0xf0c1fc841e8097 0x1a042cb830d138e 0x17ac17a845d0522 0x14e42fc8553114a)))) (q (q (q (w 0x15611a85e280a3 0x1f2437d892b0f41 0x18cc26583f112ca 0x155c2d8836f0752) (w 0x2a5440b86810522 0x1ff40d2871d01a6 0x102c2d988330812 0xb4c453851b087e)) (q (w 0x18244c7862680b3 0xc43c487a104ae 0x1832030c7fd0a36 0x117c03ac56b131e) (w 0x1840d686fb01de 0x229c38e8a950ffa 0x152c02c843f05a6 0x199402686fa80c3))) (q (q (w 0xbc04f80c10e9e 0x95c31383d30842 0x155c2d180610f42 0xb4c453851b00b2) (w 0xc43c48a95087e 0xda4251402f8e3a 0x11ac23f8395082e 0xb3c1238332809b)) (q (w 0x209c1a587da80b3 0x1fb405b8a950d76 0x1c740188789005e 0x2440158668805f) (w 0x1b421c40038006 0x14142b583810057 0x279402987db073e 0x289c1f385dd019a)))))) (q (q (q (q (q (w 0x152c3d088170e92 0x1b743c4871d014e 0x16c4fc829480a7 0x242a085050bbe) (w 0x2a5438e80a700a6 0x1e8412b84330862 0xc01887890812 0xbc16186dd0a96)) (q (w 0x130c41740038852 0xe3ed8003152a 0x2a5441784c30fb5 0xa0c27c871c8013) (w 0x1f6c1e3850b0b0a 0x1ff454a88170e92 0xbc36e882f0866 0x1c72001c0030012))) (q (q (w 0x2a542ab85a3090a 0xbc36e80310f12 0xe00188b70fb6 0x2600c801b0b29) (w 0xbe0238049021d 0x14e057840f07f5 0x18cc030c09f0c0d 0x24e15383928123)) (q (w 0xeca04bc2f10911 0x16442ab85050c56 0x1041d381488137 0x141c31583690036) (w 0x155c237856b0a0a 0x1cec3fb848d0fea 0x1ccc229409d83de 0x26c28385910faa)))) (q (q (q (w 0x15ac28280410036 0x105c2ab862b082a 0x155c23e862b0fa6 0x1f6404d88088183) (w 0x6c26b40c18182 0x31e29282ae818b 0x1c6c38783e10e25 0x16a423740cd8e22)) (q (w 0xed448540c18182 0xe001880a81a3 0x1a409c804907a9 0x22541e1819f0682) (w 0x2d443286290c3a 0x150c2b185070b22 0x3561ad847d0a82 0x16da06fc6810dc5))) (q (q (w 0x1fd2070c19b0672 0xe5c09c40e39092 0x18cc2d185eb14d6 0xc8413e40ef8aae) (w 0x42e05b8aa2820f 0xdd41e383a30845 0x3543bd41239296 0x2dc3c180b70e52)) (q (w 0x1f642618828824b 0x52609280c08257 0x13141ce84b5069d 0xe4424784a700da) (w 0xf1c09188951336 0x7241ba835b1296 0x304092812a82f3 0x22c408382bc8183))))) (q (q (q (q (w 0x154c2f485390bf2 0x1e3c48f87a6820f 0x182c08341259006 0x5a40b382188303) (w 0x1e00680068337 0x1fa006c4ad036d 0xc041b8419f85ea 0x14e0298394834b)) (q (w 0x88c10b41b38c3e 0x87c3fe41b78432 0x1bac08c877e8387 0x7ae3c187290eee) (w 0x7be2c283b1089d 0x10820f5c1eb0f01 0x81e0dd87890cb2 0x20412e84950ba5))) (q (q (w 0xc8c286421984e2 0x140a111c2570c06 0x13fa00ac3c7002a 0x128212ec4b5096e) (w 0x98a138c3bf08d6 0xacc2bf82638982 0xce42de427d84e2 0x18a0efc1df0507)) (q (w 0x1644432861f0852 0x52031c5410aae 0x9c41ca40158cce 0x15ac036863d0872) (w 0x26e282809b0a72 0x8ec034806d0621 0xabe18185050472 0x562fc80970029)))) (q (q (q (w 0x2472031c3c900c5 0x51204bc4b5096e 0x17e407682f30516 0x2cc09d41458a72) (w 0x59c109874c8517 0x1414015856a8567 0x2cc056833c8057 0x1c402a42c38056)) (q (w 0x1e8c5998054859f 0x1f82179c79b0e56 0xc360ce80710c16 0x1e5c3c989130f31) (w 0x1ff42ad880a862f 0x41406482be8697 0x155c31985390bf2 0x33c14e829e820b))) (q (q (w 0x1404a83fc853b 0x414153829d116e 0xa6c21083d30696 0xc5c2d18869013e) (w 0x29aa04ac5570c66 0xe5a082c7f5153e 0x186c20380af0746 0x1a409c429d802e)) (q (w 0xc5e2528578857f 0x1fdc3ff81810efd 0x74c27884e08697 0xdf603b847e86d3) (w 0xce21bfc50909d6 0x4e40878017008a 0x96c16c82d70ad6 0x15fc0bb867d025a))))))) (q (q (q (q (q (q (w 0x155c2d182ef05e2 0x1702087c5430cea 0x11241ba425b8a7a 0x8e418842d7878e) (w 0xc4618180690476 0xe0e1f2833d0c49 0xaf44d2808109bd 0x17a42fc843b05c6)) (q (w 0x3ec17a859d0b36 0x1a04214807485c7 0x12dc280407588ba 0x18cc0f743858972) (w 0xe463d4825f0aae 0xe0427683a709f5 0x18e401f84728727 0xb0c1fb8131072f))) (q (q (w 0x1fdc2c88585055e 0xb1407b80fb0e76 0x42404b439f8ace 0xcbe11d832e8213) (w 0x1e5c1d1c2910f4d 0x8061008792874f 0xdac1b9829710e1 0xcba14bc6110736)) (q (w 0x1b4145432f855a 0x1452880888517 0xa4429d87a6800b 0xd9c1b2439b8402) (w 0x5c2b084250996 0x47c2148459013e 0x1614304825f0bd6 0x155c1e385a30b22)))) (q (q (q (w 0x14ec41b88230eaa 0xea607d840b0196 0x1821d9c0fb019d 0xf1c1ba8b031112) (w 0x22dc02883a880c3 0xea61cd80fb0766 0xea403a853b0fc1 0xe721d4c39b01f6)) (q (w 0x7fc1af8451023e 0x28c2c2838d0b46 0x8043d085570b22 0x1e6c395879f0f26) (w 0xd941a6852a8787 0x205c285436586ce 0xf4c05e833d0192 0x15941fe837b00fa))) (q (q (w 0x196c04f801700d2 0x182412f85a30c66 0xa1c2058557005a 0x6d431043c98786) (w 0x129c327810f0476 0x1f6c2a180750396 0x1f643ea87dd0e66 0xf0c07d80cb0792)) (q (w 0x43e253810e8793 0x1f6c2b6884500ea 0x1f643ea87dd0e66 0x22dc03d83b30da2) (w 0xea41e180fb0792 0xcf41ca86428753 0x5c057829d0406 0x97c2f58459008a))))) (q (q (q (q (w 0x3ec20684070c12 0x18cc31584db0736 0x150c33a8a530aae 0xd5c321420387b6) (w 0xcf41c083950256 0x11640228017015e 0x101c304825f0bd6 0x80c1e180fb081a)) (q (w 0x18cc33a848b14a6 0xf6c2ab85430c56 0xaa101c3a90112 0x10d40ea836b07f6) (w 0x18b407b80f304fa 0xa5c0e5823b0472 0xbd445882bd04e2 0x1fdc39d853b1006))) (q (q (w 0x187c2c8858507ee 0x136c09184db0aae 0x14e4333863d0bf2 0x1cec2ab862b0c3e) (w 0x200c1b2833e8247 0x13343af427d8fee 0xbd4471868b057a 0x25408d827c853b)) (q (w 0x10b40bc40958196 0xa7404a827d8112 0x48c3fe84a71306 0x193c32d82cf116e) (w 0x10a41fb861f0c56 0x150c01685f90c7a 0x14e42c885850aae 0x1fdc50b87d10ffe)))) (q (q (q (w 0x80c3cb87fb0e76 0x18240d984c2812b 0x208c3aa83c70aae 0x103422d8267106e) (w 0x6ce04a846c8247 0x80e100830f0745 0x11442d185610179 0x1b42ab86090986)) (q (w 0x11044a6845b00d2 0x20dc4118755078e 0x2f620580fb01b6 0x20bc09980910cfd) (w 0xbd422e806101f6 0x3ec143830f017a 0x9bc2e840618406 0x161c15e890f0876))) (q (q (w 0x8ec11c860110ca 0x2c6c46f81b90d1e 0x1f543f0817f05ea 0x18418787db0fba) (w 0x1f82030c203050e 0x224133830f0246 0x2540d9820300c2 0xc3c0cf880280c3)) (q (w 0x1fdc3ff87970123 0x18423687fd0e76 0x5ec0e54061812a 0x18407187990a76) (w 0x41400280c8812b 0x33c319809f116e 0x1f4c3cc85570252 0x1640580e30fea)))))) (q (q (q (q (q (w 0x171c21d823b134d 0x167415381d30bd2 0x243c279813d030a 0xe0a05ec2f5050e) (w 0x18cc03680c90106 0xb8c3038879023e 0xc9423080bd013e 0xa1c187881105ea)) (q (w 0x1f4c20588050e7e 0xa8a05eca9f0fea 0xf54231852d00d2 0x203405e808906b6) (w 0x2544058a9f000a 0x20143e987f501c6 0x1843cc88090e7e 0x8a40e68ad8800b))) (q (q (w 0x15ec18181c1051e 0x208c3aa88b704ae 0x1d4106878f0fc2 0x160412f80fb00b6) (w 0x16e2a085870a86 0x132c1a6836707d5 0x22404f80a70842 0x10a41fb83a70ad6)) (q (w 0xb5c30b8375095a 0x1e8c3bb81990402 0x1e6c39587970f26 0x187c2d185390c7a) (w 0xeb402e40618aae 0xc0c14082ef05e2 0x1d3440d878b0afa 0x150c2c085390bf2)))) (q (q (q (w 0x1f41b3838880bb 0xfbc1f583b714a6 0x1094210835107a6 0x4242618429069a) (w 0x7bc22c805d078e 0x19d42ab86330c3e 0x136c02d80fb0a86 0x182412f8017013e)) (q (w 0xbc4021813680b7 0x19cc14080ad05de 0x1f74399877b065e 0x3ec00b805b0faa) (w 0x14e42fc860904be 0x4e202dc5410b0e 0x1ffc1458311073e 0x1fdc50b87d10efe))) (q (q (w 0x155c2d1834b0e76 0x294c243877a80bb 0x29ac060842b015e 0x22424583db016e) (w 0x97c07d805b002e 0x19d4030805d0c12 0x142ab85430c66 0x1d43f0405b89b6)) (q (w 0x1e5a05ec30f012b 0x1d5418840c18406 0x5c3c788371046 0x3ec304825f00a2) (w 0x14607d830f012a 0x155c2d1830f0249 0x304028808904ce 0x2c1c18884ae80a3))))) (q (q (q (q (w 0x2cc214861f013e 0x1ffc2c88557055e 0x1fdc50b87d10efe 0x16c06080510e76) (w 0x424188405b800a 0x159433982f1003e 0x161c2ab8633040e 0x5c04f80fb0a82)) (q (w 0x19ca00fc25f0c12 0x1dec3ed832f021e 0x1f643ea87dd0e66 0x340448075003e) (w 0x168c29c85f901f6 0x15042c385570c66 0x132c2678126803f 0x260c04f8b07016e))) (q (q (w 0x29c253842907ee 0x16442c28257055e 0x1f443bf87ff00ba 0x1fec39d87f7142e) (w 0x19d432d8061003e 0x142a1802d0c9e 0x2443fe401f80b6 0x14439d87f70ffe)) (q (w 0x1402d801f0182 0x1f4c2e587f4800b 0x1152002c0050f32 0xf9c393401f88ae) (w 0x26c09881ca80a3 0x724409882d05ea 0x35202dc5430c9e 0x21419e405d872a)))) (q (q (q (w 0x4ec2b5806d010e 0xd144c184c10242 0xf42a384330f42 0x32c025872d0d9a) (w 0x1614395879b03ca 0x168c10085910852 0x9f42a186750aae 0x187c315864f0cb6)) (q (w 0xb445b83f70c7a 0x164429c85570a86 0x1e8c10082f30b0a 0xe4a030c4450f3e) (w 0x10cc413876d09a6 0x12c36d85470ade 0x10a41fb823b0472 0x20a4095801506ea))) (q (q (w 0x17e40f288130e8a 0x5629c86670c7a 0x1652042c53d0009 0x141c41784291302) (w 0x21e29c863d06ea 0xd540d88277112d 0xaf423383690a1e 0x129c2ca80e71162)) (q (w 0x14e42fc882f106e 0x130a048c5430cea 0x21c04883c70aea 0x160c2a383d30316) (w 0xfc282809f06f6 0x32c2ab861f03ca 0x99425281ca810f 0x1d3440d883705ea)))))))) (q (q (q (q (q (q (w 0x1a1c31e85f906ea 0x12942e640918a72 0xda40e581af0486 0x129c17a88b1057a) (w 0x17e43a6882f106e 0x1db423f40958a72 0x20cc2b784331162 0x1302060c7490dba)) (q (w 0x1d5437185610056 0x304253829d1306 0x130c04b84290096 0x17e40318095078e) (w 0x151c04885390cce 0x214043806d00d2 0xb432d81e50412 0x560028061002a))) (q (q (w 0x206c36f80a509a9 0x111c11a822f0456 0x1c406785e70336 0x227c00a88b700f6) (w 0x18429c85410bf2 0xf742824015800a 0x16a025c5570c3e 0x16e414804b0a7a)) (q (w 0x2d421c881b00b9 0xfc28281390096 0x15ca031c5570b46 0xa9402e811b077e) (w 0x18ac1ad899b1036 0xba42b940878aae 0x18f404383c7012e 0x21e1ad85390cce)))) (q (q (q (w 0xbd4138838500b9 0x1b4034833d010e 0x18f41ad899b00c6 0x155c31585390d0e) (w 0x150c32781c900b6 0x111403080150112 0x24c1504015800a 0xf4c28a824b05b2)) (q (w 0x141409c809f06f6 0x150c33a85570b46 0x72c07984d680b7 0x14f43f082f5047e) (w 0x1f6c253805b0012 0x32c39a803d0a8e 0x1ccc3c987d90412 0x15aa01ec1e50fba))) (q (q (w 0xbc426a81770142 0x1ac03382b505de 0x1540d088450da2 0x1401e88b700f6) (w 0x14e42fc87330faa 0xde201ec7dd0f26 0xe541ab84cf079e 0x8ec235847f0066)) (q (w 0x1f84458823f09ee 0x129421c858b0a7a 0x141409c80b50152 0x1ccc3c987d50fb2) (w 0x1f742ab85a30a86 0x13400488d88067 0x3dc079813109ae 0x8fc27b81cb0472))))) (q (q (q (q (w 0x2143f082f51162 0x1f5400282090066 0x1f6429c863d0e66 0x161c2ab862b0f26) (w 0xf404487dd0a82 0x14f41864033802a 0x1f7401988b700aa 0x543ea87930e66)) (q (w 0x560028409000a 0x16a019c7070a5d 0x32c2a385d70836 0x1440682cf116e) (w 0x1f4c3cc873f100a 0x133c213403d802a 0x237c262838b07ae 0x151c40585d708d2))) (q (q (w 0x204417a81cb01da 0x2241ad880d0a7a 0xb4327865b007a 0x202429c86870a86) (w 0x20143cc8005088a 0x1420480150fa6 0xd041df82e8802b 0x9ac03484bd067a)) (q (w 0x12b4145842d1336 0x5241ad80b70922 0x1cac3cf87930eee 0x168c29c863d0f36) (w 0x4b201ec5570c56 0xaa433e82bb0966 0x1dac01580f30356 0x95c05b84ad0216)))) (q (q (q (w 0x19d42c085570b46 0x41c419404d8a86 0x2bf4416405b902e 0xbd41c2809a80c3) (w 0x14e434380b7009a 0x10e415f833c809b 0x26c1ca899b016a 0x1e3c0a4835b04e2)) (q (w 0x72402687870f06 0x18ac2d185390c7a 0x1362a1864f0aae 0xa2c18884390271) (w 0x256a031c5570b46 0x1b649781c707a6 0xae26581210055 0xc4403183f7072d))) (q (q (w 0x18f408484c306ea 0x168c14581450a72 0x1d52043c7550aae 0x5a40b687491206) (w 0x26c13880528123 0x1ca43c781bf14ae 0x18f43bd87830eee 0x14e2ab861f0a72)) (q (w 0x295c14e85470f11 0x1ddc0dd878f0f16 0x132a049c5390bf2 0x11ea04ac3f7018e) (w 0xdd404a836700a2 0x1e8c1388429065e 0x1e6c39587a70332 0x102c29c863d0bf2)))))) (q (q (q (q (q (w 0x7c418b40518126 0x2bf430182ad0552 0x20dc18182f5057a 0x14e42fc874d1036) (w 0x95c2ab85a30516 0x17e414e81808137 0x10a404380a18a72 0x26c1e381090986)) (q (w 0x146049844500a2 0x13dc458832f06fd 0x1ccc3f087dd0302 0x1443ec87d50f26) (w 0x14e433385f90126 0xbd40b784d680a3 0x6454c804101e6 0x12b439987e10fba))) (q (q (w 0x14c026810b0922 0x16040288089007a 0x2142ab85430b46 0x38201ec015000a) (w 0x285a020c1ab02ce 0x1aca026c4a3083a 0x37c36b4053921e 0x216214843f011a)) (q (w 0x1d2043c029116d 0x23436b86e301f6 0x144c28d853305a6 0xc4042842107a6) (w 0x24e04f85430cea 0x10fc45389910841 0x10414a409b85a6 0x10612b8a9101e6)))) (q (q (q (w 0x29c044809b0da1 0x1e4c12b809f016e 0x29621f89a08137 0x9643d8a950049) (w 0x91c12282c7000d 0xcca003c13f0676 0x2a6114820b0626 0x73c19c864d086d)) (q (w 0xb8416f80f30872 0x19d412b8603022e 0x59c2a085870a86 0x4bc2b440b58322) (w 0x4fc05480b5044e 0xa9c2a08587113e 0x42c12b80b70a1a 0x2c36985430b02))) (q (q (w 0x202a054c031044a 0x1fdc0e140b5952a 0x3ec0b883ed078a 0x2c36980b7025e) (w 0x1274153876a8183 0x8c411681910666 0x235c3fb831b0452 0x3dc0b880c1004a)) (q (w 0x160409f812f01f6 0x1b4c2a0889f0a86 0x2d401882250016 0x3ec53a80e2804b) (w 0x96012829a8183 0x1e2c46989030f1d 0x20b2063c3490f12 0x59c0c98813023a))))) (q (q (q (w 0x31c12b81a908f2 0x227c2a1858103ae 0xc29e80c78a82 0x64c08540c98062) (w 0x2c36982250152 0xce42fa40a98062 0x19c0408251060a 0x252414f8a9d00d6)) (q (w 0x78c324811b0c12 0x1ca40f5877f058a 0x161c0eb831f0f0e 0x150c2c080a90a82) (w 0x232c23c40a98062 0x2a412b81a91292 0x161c063854f0192 0x150c2a08581113e))) (q (q (w 0x2a600181d70062 0x31e409821f1059 0x326118822d0939 0x32e45b80a90811) (w 0xf1406ac0c71051 0xa4a06fc1d702ba 0xe840c982291566 0x5ac17680d501c3)) (q (w 0x37c097863b053e 0x150444f85430b02 0x3560188225027e 0x182431d8219053d) (w 0xb143bf872903c6 0x22dc05480030062 0xdf8196 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(1,15705055338),(2,8043645209524763361311),(3,106115221544993),(4,517972787932028935),(5,1761313),(6,57494912166266087438690674832132268058),(7,70427898954367077646016662),(8,102816686727334),(9,14362787926),(10,7084387494444835012639),(14,8782530966035846037480816169443342),(15,986403780672307293),(16,2072666),(17,11678310537),(18,4746623647449152555943009204822043),(19,102816619552880),(20,128655813894240),(21,37360750762685945906465575366013268530281096405002),(22,3408064),(23,58830448975883),(24,1581239),(25,134154915864786),(26,12987016787981905428497),(27,12885737505),(28,138551351017505),(29,8043483040905179914295),(30,58035302048264908162990111),(31,436892599731879950),(32,421969244703354975981790823339307602886662),(37,34155733464320174276730894),(38,12987489681336278122528),(39,138553095594014),(40,41875124247298488370751175428210425887),(41,86446239148592095637454864),(42,279804674422274725315143262222),(43,819711210428882959),(44,7121289985400442716313),(45,5111746610819134821233990375424032),(46,555359932556746787041540696226421193048095),(48,9297618416049693540394),(49,67959073444400923181320958101361524767),(54,13651563510275502923874),(58,64984374927203939310100506),(59,13577312604388663763017),(60,1072111384775679615552410804238),(61,14429905049),(63,2535583484941518327436832332333088),(66,5111707027569508006352617625288727),(67,128655813247022),(68,14362820694),(70,8043600154838469697559),(71,98968060395688),(72,138554169499683),(73,343040851680387054527685785887247220015127),(74,11419096710952618025745891396324397677110639214624),(75,1657386792058101839),(76,869290945887281182),(77,916133966604684561544777031703),(78,539806538902922684068173963286),(80,35891691472153549906956498985151815712),(81,481935193277063238),(82,127557778808985),(84,70729281728401015176552479),(85,12618009843414642122777),(90,15704342561),(93,1135035763588333610),(94,532348674857650755886947491866),(95,886435797151788246415526281263),(96,8043618118105863282715),(97,869290946961055897),(98,193140106259071069617402273802),(99,5111447026911628519001819437088799),(100,2292159891054181044835429782732806),(101,70730240990657085845233695),(102,981902374229180446),(103,355810211233259546),(104,896306371543924375888534757391),(106,623980114418497034399435186198),(107,1135026959374614558),(108,886435797373149175300040949807),(109,9298212975317508284491),(110,106114616606750),(111,579414275919326828704802537503),(112,422000317253775142589311178457241469968406),(113,981886979790856219),(115,517972787999858726),(117,2150183024433192946639856491315210),(119,1282437144757820672137991676139454007936696326),(120,797193762584780814),(129,222846737750257574251306500102),(131,2535585958705718301825463312826400),(133,93695994163116321102151711),(136,120906233110587044828446770),(137,1135026958233763870),(138,9298140897930448912416),(140,30226724568576032986357789),(143,10551947481160811274251),(144,15089589791725851959306),(150,112443752373284640605503538),(154,86445058647057664491905046),(156,1288047087694594062),(160,6457139632101057110047),(161,10551947454772330766350),(162,2398342472198974070813),(169,10470228001),(170,1277985),(172,12886147105),(173,4169428061659701960721),(174,463901001343385614),(175,138553297944777),(184,981886980864598043),(185,103367400792108542871592982),(186,1859699),(187,14905419600110310195234),(188,2194797043434361048761553992843465852236606992293883543583),(190,886458768881827443200454025223),(191,1135026959375114318),(195,7084387425724754419744),(196,194621209362531),(199,59485224696296469153607600217912557602),(202,119859653066785),(204,102260487438368),(205,166029410197518),(206,7516577807),(207,2535583484941518327436832265224224),(208,508942495779250208),(209,503638508409663170661393010583121042931746),(210,170160127251588879386455899284398104018978),(211,14351814606019314769930),(212,4243233054552609906714),(214,106115422724249),(218,1612345298024603689),(219,91282533294836266733715470),(221,14564114486),(222,9298212975316300472413),(234,555396320233986056471815510634630555992074),(238,10994520702001000833034),(239,262457192598933338477446643718),(240,10994736881380184383498),(241,8043618185727237685262),(243,100062403944471),(244,67963271935381666959071575834387283993),(246,100617260572822),(250,60149737269758787654810196241998233606),(251,114856586921469712085499964),(252,168799163856272483143475468774585410043938),(253,17044175241230),(254,563009333223759931),(255,960673812940915499691307376719),(256,102261091606586),(258,105559626489920),(263,3288653839),(265,11142342363015744405542),(269,14832804040),(270,95661874184224),(271,2535581007247792588184223685558303),(272,9298212957723510128688),(273,34759015656392787813941270),(274,12214255649),(281,30225543778783187941187601),(288,118477091726176767405522960),(292,563013732679901276),(297,896306371617738378730550288463),(301,9334917294684364857371),(302,202317723639856),(304,7261637484426109134190807752728679),(305,8276094665860160089348510792810521),(308,56826413423925238221193362),(312,12987070831176561827872),(317,869298094323687584),(320,517946396431958042),(321,1346594981489491974),(322,12322906976431257542670),(325,10551893424771143294983),(328,563003285842821152),(331,4382597382653179473755356225335588447830270028),(332,7464206541237453734074509424951330),(335,481918149437284378),(341,118210788794518),(343,18777373877036475300431007980816949270),(344,7083910055710064762911),(345,1360122824748253219),(347,309519165923789312967666040849),(350,11806479192865622130720),(352,3991985854153201052113576856492454261295464482),(353,1012658830597341971164761939978),(354,8043618185727237677083),(357,421969577030705656456758333513648002187274),(359,279804674938864631319263182879),(363,32156760635029823946020915162649754534525299580955),(368,1414163272303001611),(370,13577312604387052888081),(371,59485062437019639940397353020015870024),(384,20771499908641220369817433575218618402),(388,1053905542240329827),(391,2072690),(394,264949393471234821048244518918),(396,11806425149670160793647),(398,64473683330876377718920003313610309666),(404,76170960693796082278916175),(405,1441187618913452064),(406,11437373171306787553299),(407,11806425149669825126432),(408,1787947744971800582),(412,1823976541990764550),(414,1841990940500246534),(416,2332724718724998253256490438705158),(417,194621209395299),(418,1053944575104409658),(419,128651249950750),(420,1053942376081154102),(423,1747451636638908488),(425,37783175096029308653264927),(430,856757880895007686586643243027),(433,12027664488512367419398),(436,13356005718149585920045),(440,20771479611373917103784108114372329506),(442,12987016787981905813536),(443,12175256457150223441930),(446,8276134279941896886416015664881757),(448,1837523629186318408),(450,208915598712892),(455,6369444173129812637842476311650351),(456,3894462832077393531991902726119450),(460,12175328519691929477130),(462,1751918947952836614),(464,91277847448039477437923375),(466,105560633253921),(469,15200626076826045120544),(471,44535254671390),(476,1504246261309063182),(477,1504246261309030414),(478,12322888955435275247623),(480,34155733432794979099869216),(481,70729023073150422200090655),(492,1472695771055865862),(496,4243215057748501389391),(497,12470404365078758055954),(500,579393721486876025016562384936),(502,9298140900131283918875),(509,1012735900393213761052850970642),(511,940910600227007776967636115516),(512,14905446625006609326090),(513,12885819425),(514,11806425149670160719904),(516,1794162),(521,111228259517278971203420207),(524,1540278906820018198),(540,15089702383366206349318),(545,1819518574713471015),(548,30512035821975053840924863109280808301809214152731),(549,1558296054712647754),(550,12765664863547799822362),(552,409868250168680467),(562,262473513392659557448776220682),(564,13356577745122391490634),(566,1925234),(568,123313975794438577060413468),(570,411077715827796721407849408258558233034758),(571,14020660531774391697468),(575,15053106169082507141192),(576,58336574272455841167917078),(577,12618009843415447429145),(584,10551929453568162258958),(585,355801964828901393),(586,14942074387581001416719),(591,9298023806539093368864),(596,194620672491619),(597,11806479192865622130736),(598,10551929453568162258970),(600,15052993577442286829597),(605,34156139261156903793066016),(607,14942272559708702466054),(609,508960090113040416),(613,30226429398166602210934808),(620,15638003880),(626,1135041810500321395),(634,100059182260239),(635,37783101264017565820608544),(641,1657386792259289136),(642,17594266599438),(643,53332488683552),(644,67959316865511071794822338479277752352),(646,30790016974870),(651,1134965936949428254),(652,396364600662482975),(656,1675403390463148084),(658,2535548817784198423395765091368994),(659,111230178284951948858630252),(660,52174227224088951577941800193437548550),(662,27506272499040244306853919),(666,127557845844085),(668,413),(672,432),(673,420),(674,1532018),(678,12322780866295170981919),(680,37783175023969513712836634),(681,416),(682,869297544769175725),(683,428),(684,869290946692645017),(686,563012083009683516),(687,4612203994514123972650),(688,16617317561419300461217300369379508230),(689,424),(690,1630431714076123171),(693,17594266632214),(696,1585367130567000096),(699,13355924648407215857675),(700,14315123789751604543522),(703,15089887040847405711394),(704,3449143),(706,53332488618016),(707,3547451),(708,109412398870107956041179215),(711,4612194984015663063088),(712,53332220182560),(713,34759015656392788417978390),(714,517972787932479526),(719,20605366676720917908702815054700265506),(720,63779392733266),(721,3514655),(722,12886179873),(724,5839052830),(725,108211921663782136115421222),(726,14794739135668052885538),(727,34760196392147388622708762),(728,68727262249052),(730,19109741775214669460946880811434762246),(732,3186987),(733,32989308665882),(735,3350827),(736,8043645209524696244251),(737,1135041810835865715),(738,481918149437308975),(740,111834272372482068959576114),(743,684577383084515351),(746,26391433527334),(747,128650578780256),(748,463901001410535438),(749,109412029908202684592807978),(751,3547447),(752,247607352773352924822072737816),(755,355810211233259542),(756,3416379),(759,355801964828868625),(760,13208332681418425950255),(761,13577938674006167920670),(766,111225787599529898595065903),(767,1360187146178478094),(768,3547457),(769,517946946456313882),(773,4612194960923368480800),(778,98967590600806),(779,12986944727088460570656),(782,3481935),(783,3514703),(784,35737886392352),(787,63779392602162),(788,3449175),(789,3514711),(791,100058712563728),(793,3514715),(794,6369414462570566893675908771987500),(797,481917599077490714),(799,105565598990369),(800,14020088509751939129436),(802,1103484175300837491),(803,138554169466976),(804,517973337956999210),(807,3449191),(808,3481959),(809,1053905541971689514),(810,837755300987322429),(813,3416427),(814,3481963),(815,8633913959253377761318),(823,100059182391311),(826,3449203),(829,111225787599529900205940815),(840,1572897),(865,11806425149669892284448),(867,810742502202212376),(873,14362001441),(884,106390084321065885076029457),(914,247605539200129040543652315146),(931,563012083009585200),(937,134154915602585),(940,2028399432408039214169089823227920),(942,12322934001327489499150),(949,11437373169657520209951),(950,123616834470152191827386402),(1034,247606446115881703097323814922),(1058,508942496047685664),(1061,3481903),(1063,981886980193509403),(1070,6510223390),(1074,3547423),(1075,11142297321521979711530),(1080,827043686533867342118183862342),(1086,532513),(1087,123617277192009961460531234),(1090,127557778735257),(1092,3514721),(1103,3547439),(1112,562985691509030944),(1115,1425454),(1116,1053905541636317214),(1119,102265051201563),(1123,138553096110173),(1125,981884780365078567),(1127,111829918476942290041921591),(1130,3416435),(1134,109412398870107956040917039),(1135,14020088508102268911676),(1137,563012083009781840),(1139,1053947873639292992),(1149,28455182449),(1156,563003285842837578),(1157,13356005721448725102666),(1171,15975092057907826737166),(1177,134154915586227),(1184,117660629655616),(1189,100949475365906288218857546),(1191,96718234826095207838384153),(1201,128655746220065),(1217,1630361895557636173),(1218,10552672637125198315567),(1232,127557845917849),(1245,12148154542),(1254,11142189240628413808657),(1264,128107534418070),(1265,11437499272096421175334),(1268,118207567044679),(1269,100062000963623),(1272,385039),(1282,105557411618831),(1294,6510223377),(1304,100949475365906288218857486),(1305,1053962721006289067),(1306,13355929156955920621615),(1309,12885540897),(1325,309519165923789313519502458912),(1328,1245217),(1340,106115489980585),(1348,10551749296938616569873),(1352,11437499272096421175318),(1356,100060793004071),(1359,119853948862539),(1367,11437373169657520111647),(1391,6863017558368784269427),(1406,562985691509047338),(1407,106115020071065),(1411,8043744286519219970071),(1423,111829881506892948957519927),(1426,108203104088588605979025455),(1431,837722860897443871),(1445,139102717927605),(1451,138554169466958),(1459,66498041350774506225090708)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522541 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xfb439d87f7043d 0x131a076c0fb02e2 0x31c06484b50966 0x17540b585430c9e) (w 0x1d43ff40c783ae 0x31c4068105906e 0x224059828d00ce 0x12b42b5863b0272)) (q (w 0xc3c2ab85a301da 0x22dc054800301be 0x13bc18240c78196 0x20a40c48147146a) (w 0x38432585f51012 0x227c32d854f092a 0x93412a82ed0b02 0x154c06a81fb02d6))) (q (q (w 0x18ec14f85430a82 0x1b4c1128025016e 0x32c063813f0016 0xc418f88b70152) (w 0xf4c00f40258006 0xb6c1c3851511be 0xd242af890b05ba 0xc20480e90f0e)) (q (w 0x19d429c86870f16 0x1e3c2a9865b0a86 0xc427a401f8062 0x168c00f81390153) (w 0x78a00fc53d0aae 0x7e018801f0152 0xb4c21f800f1109 0x22445f86db02c6)))) (q (q (q (w 0x14441fa83e28153 0x2a425380c78a2a 0x2cc05384390c4a 0x150c33a809f016e) (w 0x24412b80f301f6 0x13bc0e986488153 0x10425385110886 0x2a4414a80190672)) (q (w 0x82404880a90a0a 0x3dc2a186750b02 0x2020c25701e6 0xfd41f1862302fa) (w 0x145428882cb0a36 0x1d3441b84a706d2 0x160412b80411052 0x196c2a186750c9e))) (q (q (w 0x3cc07b80fb0aa6 0x7c01280030812 0xb6c1bb84e28083 0x11fc0fb858506ea) (w 0x14e4343863d0c32 0x13ac3fb85530cb6 0x141402f80528153 0x1dc05484390166)) (q (w 0x5c41f6873b09d6 0x3ec07b8041109e 0x199c01280290006 0x7c2ab85a30a72) (w 0x17e4f080a48083 0x195436d816300b2 0x129c1768089105a 0x76c0008623018e))))) (q (q (q (q (w 0x180c12b828102d2 0x150c33a84450812 0x1fec03a882c80b3 0xdd401a80728153) (w 0xcc419e858d08fe 0x11402184e2806b 0x1d403b87f7006a 0x14e4333863d09d6)) (q (w 0x168c09c85530cb6 0x3c4d040738aae 0x27c018808505a6 0x1b8c08c870102c6) (w 0x24403988031046 0x2b401482090006 0x4142b580a70166 0x2cc05380590152))) (q (q (w 0x15ac044809f015a 0xa40018041095a 0x7c2ab85a3004a 0x10607d8020801f) (w 0x185202cca7900bd 0x2bfc06181630ab2 0x129c02c86da80bf 0x76c0008623018e)) (q (w 0x95c14082ed02d2 0x19d422284090c06 0x1be202cc0890a86 0x1fec36d811900be) (w 0x4b202fc8130e8a 0x14440d382790cee 0xa04253816903b6 0x150c33a860304ae)))) (q (q (q (w 0x17c18780738ad6 0x2b405980a700b2 0x104256856b013e 0x155c2d1800f0a9e) (w 0x940148003003e 0x7e05b8480801f 0xb4416681410d8d 0x106003831f05a6)) (q (w 0x9400780290296 0x3c2a3884e801f 0x1662a3800e804b 0x17e12b80a70125) (w 0xf4401a84cf0a05 0xa540298019041e 0x18f4104805f0a0a 0x155c2d185390cce))) (q (q (w 0x1cec12b85430b02 0x9407980f70fee 0x3ec02c83ed02e2 0x10b400c8034804b) (w 0x2c1c04e84910216 0x1cec3fb80250112 0x82402c817107da 0x18f407980f701f6)) (q (w 0x16042ab85a30a72 0xb1200cc0310a86 0xc400c80258a8e 0x14ec007846d001e) (w 0x151c0714019801e 0x77a00cc00f0032 0x2b40b4804303e6 0xd600b86030502)))))) (q (q (q (q (q (w 0x22429d80750f1d 0x4e401a87810efe 0x8242b585570b46 0x3ba029c03109b6) (w 0x1dfc02980af0b6a 0x1e1c3c187290f02 0x168c09c8017006a 0x136c01885570ad6)) (q (w 0x16400c8209001e 0x1b7a00cc00f08da 0x15343ae83510556 0xfc21c86190732) (w 0x2cc053809b0336 0x155c30f809f0262 0x150444f85430cea 0x2a6414a403581ee))) (q (q (w 0x136c01a40538bce 0x14c05b8089088a 0x150c2c08257001e 0xd60188019116e) (w 0xd40678a890d5d 0x642ab85a3116e 0x5c40ad86b2806b 0x17e45b80fb109e)) (q (w 0x17c067809b0ad5 0x150c33a88b7006a 0x32443340358032 0x1334052405f85ba) (w 0x10e43268343098e 0x193c0598b07011a 0xc4465884f0a86 0x17a042c0fb0e76)))) (q (q (q (w 0x214282829500d6 0x213c0b888cb0fee 0x160401880fb01ee 0x17e2a0889f0a86) (w 0x22406780bd0fa1 0xd42a3805f095a 0x168c45b800f09b6 0x1ad201ac0190aae)) (q (w 0xd4404880d02b6 0x1dea01ac019116e 0xc445b8025019e 0x6601a800f0032) (w 0x1b4c09f80c1003d 0x640058059044a 0x3e007846d0062 0xf8c1f883f30a0d))) (q (q (w 0x6bc0bb82770c4e 0x5742ec89e3039e 0x31c25984a90326 0x10e419c864d0c4a) (w 0x95c05981310336 0x160407980f701f6 0x150444f85430cea 0x7e02988b68033)) (q (w 0x160400f80b70031 0x95c45b84db0a86 0xeec1b584b08033 0x8040cc83750206) (w 0x1e643cd87930786 0x155c30f85390c7a 0x2cc19e81310f46 0xd140178777015a))))) (q (q (q (q (w 0x90200fc72b0f42 0x19ec14b81f109a2 0x1e6c3d382210abe 0x187c29c86670f42) (w 0x8043c987a30aae 0x17bc1fb89830042 0x1e4c1e1819906ea 0x14e431e8799063e)) (q (w 0xd143d185530cb6 0x7c007879f0f42 0x7e104800f0062 0x130c16b84090f2d) (w 0x18f4395879b0f26 0x155c30f85a30a72 0x3c3cc801f0f46 0x1e4c24986aa803f))) (q (q (w 0x7e007801f004b 0x2cc05683d906c5 0x157c2cf4035816e 0x964127831480a7) (w 0x141414a806b00b3 0x1aaa02fc5430b02 0xc43bb879f02b6 0x3c3d1801f116e)) (q (w 0x14c1b08314803f 0x197c2688259049e 0x1e6c0c980bf052a 0x1e843bb879f0e56) (w 0x14e2a1864f0b02 0x3c3cc8b2f003d 0x7c419c8400803f 0x4c40ae85d9008e)))) (q (q (q (w 0x752023c0ad0166 0xb5c1fb8049067a 0x6641ba875d007e 0x1cac3cd81310f26) (w 0x7c26d87990f3e 0x168c29c863d0f46 0x2b405985570c3e 0x94018800f0eee)) (q (w 0x1243ae401f801e 0x1e4a012c0690272 0x155c2d1801f026a 0x3c3cc8b2f001e) (w 0x7e0fc85f0801f 0x1a8c38f86e90e45 0x8dc15b40498e26 0x217429d811280d3))) (q (q (w 0x2162a3800f0e2a 0x28c421680090681 0x146c1e980330112 0x15dc4c185110a2a) (w 0x130c1ba88b90852 0x1c3c38d871f04ae 0x187c38b87030e16 0x150c33a85571112)) (q (w 0x3c019c5530cb6 0x28d2046c0850006 0x27ac0eb88dd003e 0xa440485d7116e) (w 0x20143cc873f101a 0x150c32780030062 0x21404685530cb6 0x122014c30f003f))))))) (q (q (q (q (q (q (w 0x155c444800f0812 0x3c38a801f0052 0xbec01d846c803f 0x8244dd40298dca) (w 0x8e10480228077 0x22da024c2091465 0x82410e4027804e 0x23604c88b6810b)) (q (w 0x62049c0dd116d 0x10445b40198412 0x1e00388b68083 0x140a04cc00b0da5) (w 0x584268823d07a2 0xcc42f285a70572 0x278c14a80b9097e 0x147c362808d0326))) (q (q (w 0x233c24180ff01fa 0xc7c12b83db0aa2 0x11b408d87030132 0x1c4c29d87230052) (w 0x1c6c385871f0a8e 0x15042ef85390cce 0x1c542a186750c52 0x14a2014c01f001e)) (q (w 0x8b4118833305da 0x75c1d0806f0452 0x11436282d3000e 0x16a4518894b0156) (w 0x1c5c09f871f0e1e 0x227c38e871b0e2a 0x150c31485410b0e 0x7c04c85570c3e)))) (q (q (q (w 0x1c24007870b0052 0x11d2003c00f0062 0xa5419681690172 0x3aa007c19310ce) (w 0x1e7c2ec88670086 0x1d140d1401f8e56 0x7c12b82f1001e 0x211419781a104ea)) (q (w 0x227c29c85f9046a 0x150c33a85410bbe 0x12e42598510801f 0x78404082828053) (w 0x10c00b816903e6 0x219c4f1828f0526 0x68a022c1930bb2 0xbc44f182ef031a))) (q (q (w 0x1143cf874504ae 0x7a022c2350632 0x8d4422832f0552 0x1e6c3c887a3030e) (w 0x227c29c85f9000e 0x5c1ce401f8a82 0x64c2ec832d052a 0x5a40e781a30af2)) (q (w 0xab415482e105be 0x26411a80450646 0x14d2037c2570052 0xf4c2648627099a) (w 0x27c212842106a2 0x193c2a085df052a 0xf4385408d8a86 0x26e00387910f32))))) (q (q (q (q (w 0xa4423382c303a9 0x8141388375004a 0x1ee43de870d0f52 0x1c39787b50f5e) (w 0x14e431e853b09b6 0x155c30f854110ca 0x95c2a186750052 0xf4408409d8136)) (q (w 0xa404e81070e46 0x136c00385430cea 0x27604d82570a76 0x1c343d48019019d) (w 0x1c8a00cc287000e 0xf4052c71f0c16 0x14ec003849f0032 0x6626d809d003e))) (q (q (w 0x7e009843f0119 0x20b400786e30326 0x684305894f054e 0xa429c85f9050e) (w 0x23612b85430cea 0x7341c384e909cd 0x13c57e890903fa 0x154407d870d0e2a)) (q (w 0xe404c819507b6 0x1c31f854704ae 0x6600c81750a76 0xcb405c82e10739) (w 0x11b2027c31d052a 0x35c38a40198032 0x1c348409d800a 0x1ef422e8390814f)))) (q (q (q (w 0x1c34055c7ad0b82 0x1662057c0070f5e 0x2c405c81010002 0x161c28685bb05c2) (w 0xe3c25540018a82 0xbd430085df0b0e 0x1c31f809a817b 0xe041b588708183)) (q (w 0x9416140c38c32 0x155c30f854110ca 0x32e003863e8193 0x6438a80330e39) (w 0x1edc12d80728067 0x153c00c80070f6a 0x356222802080e7 0x13ac064837d06e9))) (q (q (w 0x1ee43d4870d0f6e 0x1cbc3da87af0f7a 0x32629c86670c7a 0x14541c583f308e1) (w 0x175c23481fd00c6 0x191c408880d0fa6 0xa1c02881450e7e 0xa422285530cb6)) (q (w 0x642a1867504ae 0x9c4267809480a3 0x17cc27b84c3065e 0x1c7c381870f0e46) (w 0x102c028871b0e2a 0x14e4333863d0bf2 0x95c01480d50192 0x6406085430cea)))))) (q (q (q (q (q (w 0xabc3e94051800e 0xf405b873f101a 0x19d412b8029000e 0x10a405040638a86) (w 0x1c3c42e87230986 0x4c03187150e3e 0x354064805b00a2 0x1c06082570052)) (q (w 0x642a18675050e 0xcc002807280a3 0x2ba019c0c1000e 0x1440608033013a) (w 0x3dc1114033800e 0x59c0d582cb0bc2 0x177c05b810b0ed6 0x95c01480990a82))) (q (q (w 0x2028c5430cea 0x1c0c17a8371064e 0x147c028870d0e3e 0x2c7c2a9865b06d2) (w 0x14541ef80290a22 0x95c2a18675094e 0x14f401c40518132 0x34c58f819500a2)) (q (w 0x16940ac84a70236 0x2644b180370196 0x150c33a80070066 0xbf440a40338032) (w 0x16e184882880a3 0xc542d682590221 0x6dc10981f30012 0x64c26884050552)))) (q (q (q (w 0x1e843c887a3030e 0x1e6c3cf8345017e 0x17e414380070e56 0x193c2a0889f0a72) (w 0xcc00c85430cea 0xe8427e8a3480c7 0x1ee43db88e701b2 0x7a039c2870f6a)) (q (w 0x1b740078193054e 0xa1c4178827008a 0xa42ef85390bf2 0x18c039867504ae) (w 0x193c2a9865b0066 0x642a0889f0a86 0x17e4417894f000e 0xcc03180730a72))) (q (q (w 0x150c32785530cb6 0x1c00c8541113e 0xe8419089e2801f 0x7e12b85c50326) (w 0x5dc0c884bf0041 0x7c414832f0426 0x171415982ef05e2 0x1cc00781d70352)) (q (w 0x1c03182570052 0x177c44f85390bf2 0x150c33a864f0a82 0xcc00c85530cb6) (w 0x1cc3c8400f8a9e 0x193c2a0889f000e 0x642a9865b0a86 0x9cc2d040218066))))) (q (q (q (q (w 0x84c20883150a2a 0x17c426880b90162 0x1e843d180530326 0x1e6c3cf8345017e) (w 0x193c2a0889f050e 0xcc00c85430cea 0x1bc41740458042 0x177c44f85390bf2)) (q (w 0x150c33a85410b0e 0x153c01080330032 0x14e0078099008a 0x75c00f81e70b25) (w 0x3c04c804500a6 0x15042ef889f050e 0x1e4a007c0210066 0x17c448581b7076a))) (q (q (w 0x1e843d187a70326 0x150444f879f068a 0x154c32d85430c9e 0x3c01080330032) (w 0x64046882e808b 0x11400780210066 0x75c00f806080a7 0x13c04c401f84ae)) (q (w 0x14c05e82f50326 0x7c3a48833104e 0x3c02282570052 0x161c33a80330042) (w 0x15042a1889f0bbe 0xdcc23f400f8032 0x860b482b2803f 0xa627582ff0531)))) (q (q (q (w 0x1ee435683d10825 0x116007830e8067 0x92428383f90a41 0x16441b988e2809f) (w 0x19f40278525079e 0x1e6403f82fd10fe 0x1c3c8879b0e56 0x3c29c85f9065e)) (q (w 0x1143d380070f22 0x32c00c87a10f46 0xf2c26e83b8809f 0x14e4e682e500ca) (w 0x1143d880c9009d 0x1d62030c0070032 0x157426882f705f2 0x126c24b88e30e8e))) (q (q (w 0x18c4a0851880c7 0x1ec4397804f029e 0x1ebc3de87b70f72 0x114030800b0132) (w 0x1c3400387b50032 0x199c0194061800e 0x1ef43d780610a72 0x6402280070f6e)) (q (w 0x1620480048067 0x186019800f000e 0x209c0cb83590991 0x119429483e909fa) (w 0x8e4180819f08ce 0x15042c3809109ee 0xe1445885430c9e 0xab4154868705ea)))))))) (q (q (q (q (q (q (q (w 0x18e29c85f9057a 0x19603080450e45 0x193441382890b55 0x1db40cf82e109fa) (w 0x161c04880630602 0x22c42a1864f0a82 0xaa434382f5070a 0x1c7c29c85f9057a)) (q (w 0x13c007806100ca 0x1860198019008a 0x2034405819f1021 0x3c030873f100a) (w 0xcc00c8045009e 0x20cc1d0882c80c3 0x212031c2350c16 0x227c031883705ea))) (q (q (w 0xcc022804f0a82 0x2030c01900c2 0x1d1c1938301049a 0x13ac2ae849908ba) (w 0xe140ab81510122 0x26429c868705ea 0x605a8039074a 0xaa4126876b0e29)) (q (w 0x20343238811034a 0x177c000873f100a 0x11404c80b50a82 0xcc00c800f009e) (w 0x67a000c061000e 0x1c7c38e87030e2e 0x8ac433400f8e46 0xbf4160401983a2)))) (q (q (q (w 0x14e42fc832b0c42 0x63a019c5430c9e 0x2ac3c84039855a 0x11600387af000e) (w 0x1c22014c2750051 0x1e02002c779000a 0x1c3bc8709007a 0x151c022403d8002)) (q (w 0x13e29d80070e1a 0x30c2bf85bf0c69 0xfdc235823b0472 0x22c4148861d0bd2) (w 0x23ec01685910b0a 0x1c5439182f5078e 0x1c0c38b870f0e3e 0x136c003809b002a))) (q (q (w 0x186027803d0a76 0x600080070009 0xf02002c06108d9 0x1c5438783c7046a) (w 0x1402780150e3e 0x292030c03d000e 0x13c00a870b061e 0x1c00280610002)) (q (w 0x7b41308644800b 0x158436782c90ea6 0x15ac09c809f002e 0x10a43d8872f04b6) (w 0x1c3da85430c9e 0x5e4015847e802f 0x1ef4275829100ee 0x260c1fb8025002e))))) (q (q (q (q (w 0x187c315865b0c9e 0xb42a185850b46 0x155c2c8863d0cce 0x1cbc3da88e70a72) (w 0x1edc3d487b90f62 0x1ebc003870d040a 0x1404d803d000e 0x132c0f48380802f)) (q (w 0x22e44c1806d06ce 0x1c7c38b87030e36 0x14e42fc840b0e3a 0x196c46a83f70852) (w 0xb426185850782 0x1c7c38783c7000e 0x5c00a87150136 0xae002803d000e))) (q (q (w 0xb242ca818b15bd 0x2d2c362871b0b52 0x2242618429085e 0x1c7438f870f0056) (w 0x1c00b80150e2a 0x7a015c03d000a 0x1c0c26185170a12 0x8ec39183c70e2e)) (q (w 0xbd452d84bb0e3e 0x26c0158723068e 0x1c5438783c70e3a 0x1400b80150e3e) (w 0x11200bc03d000e 0x400380150812 0x600b830f002e 0x1c2c386830f001d)))) (q (q (q (w 0x5c00280070002 0x1616a8001814e 0x2003c53f0001 0x52c020400f8a96) (w 0x5e2af8722802b 0x200fc3070001 0x434000402b8a92 0x1061858000807b)) (q (w 0x782022c2eb0001 0x140ee404f800a 0x18e2a2800080c3 0x2032c5550001) (w 0x14392406d835a 0x9e013800080df 0x24a008c0110001 0x140fa4073800a))) (q (q (w 0x61348000810b 0x142023c005008d 0xd2428a4005800a 0x14605680810106) (w 0x2063c3855f0f1d 0x1f72044c0970fa9 0x23641487ff0bb6 0x130c1ba85650891)) (q (w 0x18f42a08865078e 0x19742ab861f0a72 0x14e433380890ac6 0x24e22880848123) (w 0x36c25380250516 0x200c41688330fc2 0x1504432802b106e 0x158c32e85570c3e)))))) (q (q (q (q (q (w 0xd3c2dc8060812b 0x163c233807703e2 0xdd4012855f09d6 0x1ffc3fd87fd04e2) (w 0x150443287d10fee 0x187c29c86670c7a 0x2d5c32940258aae 0xf1c046882e80c3)) (q (w 0x1344173408d80c2 0x7cc13c851d00de 0x1f6c23b85b1094e 0x2441e687d916ae) (w 0x1a1c333802b0112 0xa442b186510a72 0x212037c0f908ba 0x16c3ee882f0516))) (q (q (w 0x1d407a80f900de 0x1504432802b0816 0x31204bc5630cba 0x3e422584190762) (w 0xf6c05b849101ea 0x5a404b8013001a 0x117450e836f011a 0x25402680250522)) (q (w 0x18f431586330cba 0x155c2b1811510ca 0x35c01585410a72 0x36007800700c6) (w 0x1c32009c0150d21 0x4c00ac87d00e6 0x1403f400d801a 0x175c18788110176)))) (q (q (q (w 0x47c1458451010a 0x197419787d3153e 0x158c3d7860110ca 0xac40580870a82) (w 0x201438a880d0f02 0x3c00687f50e7e 0xac0438690800b 0x24a002c00d000a)) (q (w 0x20b441980db094e 0x219408f85630cba 0x6f41ba400d8a82 0x3a402240138fb6) (w 0xfea026c1cd05da 0xd6c0b9805d06ba 0x1f6c3f683c70c2e 0x21943a488270ffa))) (q (q (w 0x18ac30f863d0a82 0x199c04485570c66 0x94401405d8a72 0x1d403b806e804b) (w 0x102c3f08b5700c2 0x32037c5390cce 0xf1c2c480a306be 0x158c32e84a700de)) (q (w 0x14e431e8013004a 0x1f6404880a8801b 0x3606b8025001a 0x92c23b804d0899) (w 0x1f3c2e4817f00c2 0x159400d839c8027 0xdd414281ff08a2 0x130c1c680a3023e))))) (q (q (q (q (w 0x19d40448013078e 0x1a1c30f86330cba 0x94432863d0cce 0x158c2a1800d00ba) (w 0x35c2a085390aae 0xac0078027000e 0xef4042400d800a 0x14b2009c38d094e)) (q (w 0x541ad83db071a 0x2d401b81951476 0x47c00940158132 0x158c2d1861f0cba) (w 0x2a7c3e9855708a2 0x1c5440487f51016 0x3c0158015001a 0x1603180050062))) (q (q (w 0x3638d80170e39 0x1fec401855f0ff9 0x2043c540138ffe 0x3438f40158f12) (w 0x209c1a9882c801b 0x4e009806102e6 0x17fa00bc2cd0669 0x142b1884b13e2)) (q (w 0xffc001401b839a 0x9e0a186bc804b 0x160414785cf0a19 0x1a1c012404d8a86) (w 0x1044c282ed0a72 0x1bf2012c5570b46 0x1c7c0ce87ff004e 0x155c2d18041004a)))) (q (q (q (w 0x14dc2e18530804b 0x9e1688335038a 0x1c8c416815b0d81 0x139429840418f1e) (w 0x2d9c0af821b09b2 0x1e2c034804080bb 0x1dfc3c086a90f12 0x174153804d044a)) (q (w 0x146c293404180da 0xc46384eb0c82 0xa9c026400385a6 0x231c0b28571066e) (w 0x1360a985571112 0x6743c580f11051 0x134169800300ca 0x9c0478041130a))) (q (q (w 0x114000824b0116 0x199c343800f004a 0xac2ab85390b46 0xe002801b000e) (w 0x84c10a886700ad 0x11c09c401b846a 0x56c35640258a0a 0x6e00d8004804f)) (q (w 0x844000807d08e9 0x1ed200dc01b039a 0x1ac00d4027804e 0x97417682a900aa) (w 0x21140d08021065e 0x199c2fc8027046a 0x6e2b1884b0a72 0x1e0c3bc82330d51))))))) (q (q (q (q (q (q (w 0x13a00dc01b0e52 0x15e402180278b72 0x84c10b82ff05fa 0x64c11a8845065e) (w 0x1c6c38487230e1a 0x212c00d87030e2e 0x136c29c85630bf2 0x93c31280c68037)) (q (w 0xd418a833d04a6 0x17c02880b3016e 0x165426784d103b2 0x36447381930abe) (w 0x1cbc3d887bd0f6e 0x1062b186510f6a 0xa641380291059 0x11d40e6807d0001))) (q (q (w 0x1ac014819310ce 0x97400e82ed0552 0x21140d08021065e 0x17e42a08041046a) (w 0x158c42585390cce 0x1de433780548003 0x43948783003b 0x601688d50cb6)) (q (w 0x16542fe83af1215 0x1c8c38681931172 0x438d87090e3a 0xb429c865b0cce) (w 0xaa414740018036 0x8cc35e401b849e 0xb640d871f0e9a 0x20bc00c80390065)))) (q (q (q (w 0xb43dc401980b6 0xc00280070002 0xb631780048003 0x134414a836100b1) (w 0x3640c9855f0b2a 0x1ed43d887bd0f6e 0x1ac18a89628067 0xa5410b82ad04b2)) (q (w 0xb4557801b0426 0xcc11a814d04ba 0x89404c8005016e 0x194442585390cce) (w 0xb62a185810ac6 0x1c740c985a90b29 0xc34880008067 0x39c25a83148003))) (q (q (w 0x9402880b3045e 0x155c2d185050bb2 0x150c2c0801b0cea 0x9c2bc400382d2) (w 0x7c01d80168037 0x961b68034802f 0x1344167803500bd 0x150c33a865d0082)) (q (w 0xdb425a81d902d2 0x16542b18651164a 0x19c00d40278326 0xc12e81f3004e) (w 0x1b0c01082ad0426 0x17e40208235108a 0x197442585390cce 0x64c2a186750ac6))))) (q (q (q (q (w 0x20dc00c87b88007 0x1c001874d1036 0x1944425826d0326 0x1c01440038ac6) (w 0x1ed411a88450d86 0x5c00187451052 0xe29c86670bf2 0x96414a80830a29)) (q (w 0x84c2ec8009062a 0x134400b870d046a 0x1c7445c8193164a 0xc38b871b0e3e) (w 0x158c328884b04da 0xe2a186750b02 0x734022827f1265 0x6ec00f8007002a))) (q (q (w 0x1e0c384878b003a 0x1401580030e52 0x9ec02240038002 0x2dc0094009803e) (w 0x240e68049001a 0x18ac01b80098306 0x264112802b0aae 0x140008003027e)) (q (w 0x18ac004802c801b 0x409f80990aae 0x140158003044a 0x18ac00484030066) (w 0x409f80990aae 0x894002802b001a 0x1f62000c0070006 0xe0748005019e)))) (q (q (q (w 0x1ccc59280250b29 0x194400181930fb6 0x19c2b580cf0ac6 0xac2ab85a30272) (w 0xe002800101d2 0x150400080e9124d 0x14001871b0326 0x1974387871f01a2)) (q (w 0x165439188b90ac6 0x1c6c0c9802b0e3a 0xe00380050006 0xc3848a890d51) (w 0x4074854110ca 0x27c4f44003800a 0xf1c2f384c30562 0x150403c85e68013))) (q (q (w 0x243d7400d80e2 0x1eaa004c7b90f52 0x1ea450287af0096 0x32004c0090f72) (w 0x14741c0400d846a 0x6d4292887f0492 0x129c1d5864f079e 0x150c0d088450e8e)) (q (w 0x1f843e987db0a72 0x343ec87d50e66 0xc0188009046a 0x26003802b000a) (w 0x1f743f7800f0651 0xbc0908262801b 0x141406786df1112 0x16c03d8557007e)))))) (q (q (q (w 0x1f743a6881b000a 0x34417880d106e 0xc0038009033a 0x1a8a003c02b000a) (w 0x187c44f866700a6 0x1c742ab85410a72 0x1c387870d0e3e 0xc01880050056)) (q (w 0x5540368a608007 0x2dc4f881fa800f 0x140018099044a 0x42004c00101d2) (w 0x8c072400d8592 0x27c21482c9001a 0x5640ca817307c2 0xc409f80371476))) (q (q (w 0x3c04c85570c56 0x1600280090006 0xf438985af0199 0x2604c800b01d2) (w 0x62c2ca802b0e39 0x4002871b001a 0x1c5404c85a90012 0x1400181590b4a)) (q (w 0x318003000e 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h31 h55 h59 h72 h79 h97 h103 h112 h115 h120 h124 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u60 := (R u124 Z3071 124)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2522541 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4130,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1107 82),(R u98 Z2154 98),Z3619⟩,⟨(R u1 Z420 1),(R u82 Z1325 82),(R u63 Z2385 63),Z3861⟩,⟨Z640,Z1516,(R Z2880 u55 55),Z3960⟩,⟨(R u82 Z909 82),(R u98 Z1839 98),Z3333,(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4148,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1177 u95 95) u119 119),(R (R Z2219 u111 111) u123 123),Z3688⟩,⟨Z513,(R (R Z1390 u95 95) u123 123),Z2459,(R Z3896 u72 72)⟩,⟨Z714,Z1617,(R Z2989 u60 60),(R Z3978 u79 79)⟩,⟨(R Z966 u115 115),(R u34 Z1906 34),Z3464,Z4060⟩⟩,⟨⟨(R u1 Z205 1),Z1203,(R u124 Z2265 124),Z3761⟩,⟨Z542,Z1425,(R u98 (R u82 Z2587 82) 98),(R Z3917 u72 72)⟩,⟨Z778,(R u34 (R u1 Z1668 1) 34),(R u127 (R u125 Z3161 125) 127),(R Z4000 u112 112)⟩,⟨(R u82 Z1007 82),Z2014,Z3536,Z4081⟩⟩,⟨⟨Z308,Z1264,Z2335,Z3813⟩,⟨Z613,(R (R Z1470 u31 31) u61 61),(R (R Z2722 u55 55) u61 61),Z3937⟩,⟨Z798,Z1766,(R Z3229 u128 128),(R Z4022 u103 103)⟩,⟨Z1048,Z2083,Z3582,(R Z4113 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4135 u112 112) u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1129,(R u98 Z2163 98),Z3635⟩,⟨(R u1 Z426 1),Z1343,(R u63 Z2394 63),Z3874⟩,⟨Z652,Z1528,Z2912,(R Z3964 u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),Z1854,Z3341,Z4045⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4154 u115 115) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1182,Z2223,Z3719⟩,⟨Z519,Z1395,Z2511,(R Z3901 u72 72)⟩,⟨Z722,(R Z1628 u31 31),(R u124 Z3003 124),Z3983⟩,⟨(R u18 Z971 18),(R u34 Z1917 34),Z3488,(R Z4067 u103 103)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1231 u72 72) u120 120),Z2285,Z3765⟩,⟨Z554,(R u124 Z1430 124),(R (R Z2619 u55 55) u59 59),Z3922⟩,⟨Z782,(R u98 Z1736 98),(R u127 (R u125 Z3165 125) 127),Z4007⟩,⟨(R u82 Z1012 82),Z2020,Z3542,Z4093⟩⟩,⟨⟨Z315,Z1285,Z2342,Z3827⟩,⟨Z618,(R u125 Z1480 125),Z2753,Z3943⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1800 34),(R u63 Z3268 63),Z4026⟩,⟨Z1064,Z2103,Z3591,Z4117⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4140 u112 112),Z88,Z88⟩,Z1141,Z2185,Z3642⟩,⟨(R u65 Z447 65),(R (R Z1364 u31 31) u59 59),(R u63 Z2401 63),Z3880⟩,⟨Z664,Z1534,(R (R Z2934 u59 59) u61 61),(R Z3970 u79 79)⟩,⟨Z934,Z1868,Z3397,Z4050⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4159,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1189,Z2236,Z3735⟩,⟨Z528,Z1402,Z2541,(R Z3907 u72 72)⟩,⟨Z735,Z1649,(R (R u124 (R Z3119 u123 123) 124) u128 128),Z3988⟩,⟨(R u18 Z983 18),Z1962,Z3495,Z4071⟩⟩,⟨⟨(R u65 Z237 65),Z1242,(R Z2302 u61 61),Z3789⟩,⟨(R Z564 u79 79),(R u124 Z1438 124),Z2654,(R Z3928 u103 103)⟩,⟨Z787,Z1746,Z3196,Z4011⟩,⟨Z1027,Z2031,Z3553,(R Z4104 u103 103)⟩⟩,⟨⟨Z320,(R u18 Z1293 18),Z2351,Z3832⟩,⟨Z628,Z1502,Z2762,Z3950⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1811 34),Z3317,(R Z4030 u120 120)⟩,⟨(R u18 Z1077 18),(R u34 Z2119 34),Z3596,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4144,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1155 u31 31) u55 55),(R Z2196 u59 59),Z3670⟩,⟨Z497,Z1370,Z2450,Z3884⟩,⟨(R Z670 u79 79),Z1541,Z2948,(R Z3974 u79 79)⟩,⟨Z938,Z1877,Z3446,(R Z4056 u112 112)⟩⟩,⟨⟨⟨Z176,Z4166,Z176,Z176⟩,Z1197,Z2253,Z3749⟩,⟨Z532,(R Z1420 u60 60),(R u34 (R u18 Z2561 18) 34),(R (R Z3912 u72 72) u115 115)⟩,⟨(R Z748 u31 31),(R (R Z1656 u95 95) u128 128),(R u127 (R u125 Z3151 125) 127),Z3996⟩,⟨(R u82 Z997 82),(R Z1982 u55 55),Z3517,(R Z4075 u120 120)⟩⟩,⟨⟨Z293,Z1251,Z2330,Z3801⟩,⟨Z595,Z1453,(R (R Z2696 u115 115) u120 120),Z3933⟩,⟨Z794,Z1756,(R Z3200 u61 61),Z4017⟩,⟨Z1039,Z2074,Z3574,(R (R Z4108 u103 103) u115 115)⟩⟩,⟨⟨Z377,(R u18 Z1306 18),Z2365,Z3847⟩,⟨Z633,Z1509,Z2779,(R Z3955 u115 115)⟩,⟨(R u82 Z901 82),Z1824,Z3323,Z4035⟩,⟨(R u18 Z1089 18),(R u34 Z2131 34),Z3614,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4132,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1108 82),(R u98 Z2157 98),Z3620⟩,⟨(R u1 Z421 1),(R u82 Z1329 82),(R u63 Z2388 63),Z3866⟩,⟨Z643,Z1525,(R Z2881 u55 55),(R Z3961 u79 79)⟩,⟨(R u82 Z910 82),(R u98 Z1840 98),Z3335,Z4042⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4151,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1179 u95 95) u119 119),(R Z2220 u123 123),Z3703⟩,⟨Z515,(R (R Z1392 u95 95) u123 123),Z2460,(R (R Z3897 u72 72) u79 79)⟩,⟨Z718,Z1618,(R Z2991 u60 60),(R Z3980 u79 79)⟩,⟨(R Z967 u115 115),(R u34 Z1910 34),Z3465,(R Z4061 u120 120)⟩⟩,⟨⟨(R u1 Z206 1),Z1205,(R u124 Z2269 124),Z3762⟩,⟨Z546,Z1426,Z2604,Z3918⟩,⟨Z779,(R u34 (R u1 Z1669 1) 34),(R u127 (R u125 Z3162 125) 127),Z4002⟩,⟨(R u82 Z1008 82),Z2016,Z3538,Z4083⟩⟩,⟨⟨Z309,Z1265,Z2337,Z3817⟩,⟨Z614,(R (R Z1471 u31 31) u61 61),(R (R Z2724 u55 55) u61 61),Z3939⟩,⟨Z815,Z1768,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4023⟩,⟨Z1051,Z2086,Z3585,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4136 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1130,Z2170,Z3637⟩,⟨(R u65 Z440 65),Z1344,(R u63 Z2396 63),Z3875⟩,⟨Z653,Z1529,Z2921,(R Z3965 u79 79)⟩,⟨Z917,Z1855,Z3351,(R Z4046 u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4155 u115 115),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1184,Z2224,Z3722⟩,⟨Z522,Z1397,Z2512,(R Z3902 u72 72)⟩,⟨Z723,(R Z1629 u31 31),(R u124 Z3004 124),Z3985⟩,⟨(R u18 Z972 18),(R u34 Z1922 34),Z3489,Z4068⟩⟩,⟨⟨(R u65 Z225 65),Z1235,(R Z2297 u61 61),Z3773⟩,⟨Z558,Z1432,(R (R Z2620 u55 55) u59 59),Z3923⟩,⟨Z784,(R u98 Z1739 98),(R u127 (R u125 Z3166 125) 127),Z4008⟩,⟨Z1021,Z2021,Z3543,(R Z4095 u120 120)⟩⟩,⟨⟨Z317,Z1286,Z2343,Z3829⟩,⟨Z620,(R Z1494 u95 95),Z2755,Z3944⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1801 34),(R u63 Z3272 63),Z4027⟩,⟨Z1071,(R Z2111 u97 97),Z3593,(R Z4118 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z4141 u115 115),(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1151 u31 31) u55 55),(R Z2191 u59 59),Z3644⟩,⟨(R u65 Z450 65),(R (R Z1366 u31 31) u59 59),(R u63 Z2402 63),Z3881⟩,⟨(R Z666 u79 79),Z1538,(R (R Z2935 u59 59) u61 61),(R Z3971 u79 79)⟩,⟨Z935,Z1872,Z3422,(R Z4053 u103 103)⟩⟩,⟨⟨⟨(R Z162 u2 2),Z4161,(R Z162 u2 2),(R Z162 u2 2)⟩,Z1190,Z2241,Z3739⟩,⟨Z529,Z1406,(R u34 (R u18 Z2551 18) 34),(R Z3908 u72 72)⟩,⟨Z737,(R Z1653 u95 95),(R (R u124 (R Z3120 u123 123) 124) u128 128),(R Z3993 u103 103)⟩,⟨(R u18 Z984 18),Z1965,Z3496,Z4072⟩⟩,⟨⟨Z244,Z1245,(R u125 Z2310 125),Z3793⟩,⟨Z565,(R u124 Z1439 124),(R Z2671 u60 60),Z3929⟩,⟨Z788,Z1751,Z3197,Z4012⟩,⟨Z1032,Z2064,Z3560,(R (R Z4105 u103 103) u112 112)⟩⟩,⟨⟨Z323,(R u18 Z1297 18),Z2354,Z3835⟩,⟨Z630,Z1503,Z2767,Z3951⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1813 34),Z3318,Z4031⟩,⟨(R u18 Z1081 18),(R u34 Z2122 34),Z3602,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4145 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1156,Z2200,Z3680⟩,⟨Z498,Z1375,Z2453,Z3885⟩,⟨Z671,Z1542,Z2965,(R (R Z3975 u79 79) u115 115)⟩,⟨Z940,Z1887,Z3460,Z4057⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),Z1200,(R u124 Z2257 124),Z3756⟩,⟨Z534,Z1421,(R u98 (R u82 Z2577 82) 98),(R Z3913 u72 72)⟩,⟨(R Z749 u31 31),(R (R Z1657 u95 95) u128 128),(R u127 (R u125 Z3152 125) 127),Z3997⟩,⟨(R u82 Z998 82),(R Z1983 u55 55),Z3521,Z4076⟩⟩,⟨⟨Z300,Z1254,Z2331,Z3803⟩,⟨Z598,Z1455,Z2700,(R Z3934 u115 115)⟩,⟨Z795,Z1763,(R Z3201 u61 61),Z4018⟩,⟨Z1043,Z2076,Z3575,(R Z4109 u103 103)⟩⟩,⟨⟨Z378,(R u82 Z1316 82),(R Z2376 u112 112),Z3848⟩,⟨Z634,Z1510,Z2870,Z3956⟩,⟨(R u82 Z902 82),(R u98 Z1827 98),Z3325,(R Z4038 u103 103)⟩,⟨(R u18 Z1093 18),(R u34 Z2134 34),Z3615,(R Z4127 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4133 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1113 82),(R u98 Z2158 98),Z3632⟩,⟨(R u1 Z423 1),(R u82 Z1332 82),(R u63 Z2390 63),Z3868⟩,⟨Z650,Z1526,(R Z2883 u55 55),(R Z3962 u79 79)⟩,⟨(R u82 Z912 82),(R u98 Z1841 98),Z3337,Z4043⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4152,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1180 u95 95) u119 119),(R (R Z2221 u111 111) u123 123),Z3706⟩,⟨Z517,(R (R Z1393 u95 95) u123 123),Z2461,(R Z3899 u72 72)⟩,⟨Z720,Z1620,(R u124 Z2992 124),Z3981⟩,⟨(R Z969 u115 115),(R u34 Z1911 34),Z3467,Z4062⟩⟩,⟨⟨(R u1 Z207 1),Z1210,Z2276,Z3763⟩,⟨Z547,(R u124 Z1427 124),(R (R Z2615 u55 55) u59 59),(R Z3919 u79 79)⟩,⟨Z780,(R u34 (R Z1729 u2 2) 34),(R u127 (R u125 Z3163 125) 127),(R Z4005 u115 115)⟩,⟨(R u82 Z1009 82),Z2017,Z3539,(R Z4085 u112 112)⟩⟩,⟨⟨Z310,Z1273,Z2339,Z3823⟩,⟨Z616,(R (R Z1473 u31 31) u61 61),(R (R Z2726 u55 55) u61 61),(R Z3940 u79 79)⟩,⟨(R (R (R Z825 u72 72) u79 79) u112 112),(R (R (R Z1795 u97 97) u103 103) u115 115),(R u63 Z3266 63),Z4024⟩,⟨Z1052,Z2088,Z3586,(R Z4115 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4137 u112 112) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1132,Z2174,Z3639⟩,⟨(R u65 Z443 65),Z1355,(R u63 Z2398 63),Z3878⟩,⟨Z654,Z1530,Z2922,(R Z3966 u79 79)⟩,⟨Z922,Z1866,Z3385,Z4047⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4157 u115 115),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1186,Z2228,Z3726⟩,⟨Z524,Z1399,Z2513,(R Z3903 u72 72)⟩,⟨Z725,(R Z1630 u31 31),Z3016,Z3986⟩,⟨(R u18 Z973 18),(R u98 Z1936 98),Z3491,Z4069⟩⟩,⟨⟨(R u65 Z231 65),Z1236,(R Z2299 u61 61),Z3774⟩,⟨(R Z559 u79 79),(R u124 Z1433 124),Z2647,Z3924⟩,⟨Z785,(R u98 Z1742 98),(R u125 Z3175 125),(R Z4009 u120 120)⟩,⟨Z1023,Z2025,Z3545,Z4097⟩⟩,⟨⟨Z318,Z1288,Z2344,Z3830⟩,⟨Z621,Z1500,Z2756,Z3945⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1802 34),(R u63 Z3273 63),(R Z4028 u115 115)⟩,⟨Z1074,(R Z2112 u97 97),Z3594,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4142 u115 115),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1153 u31 31) u55 55),(R Z2193 u59 59),Z3654⟩,⟨(R u65 Z452 65),(R (R Z1367 u31 31) u59 59),Z2446,Z3882⟩,⟨(R Z667 u79 79),Z1539,(R (R Z2938 u59 59) u61 61),(R (R Z3972 u79 79) u112 112)⟩,⟨Z936,Z1874,Z3424,Z4054⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4162 u120 120),(R Z165 u2 2),(R Z165 u2 2)⟩,Z1191,(R Z2247 u60 60),Z3741⟩,⟨Z530,Z1411,(R u34 (R u18 Z2557 18) 34),(R (R Z3909 u72 72) u112 112)⟩,⟨Z746,(R (R Z1654 u95 95) u128 128),(R u124 (R Z3121 u123 123) 124),(R Z3994 u103 103)⟩,⟨(R u18 Z985 18),Z1971,Z3500,(R Z4073 u115 115)⟩⟩,⟨⟨Z281,Z1247,(R Z2324 u111 111),Z3799⟩,⟨Z593,Z1447,(R Z2673 u60 60),Z3930⟩,⟨Z792,Z1752,(R Z3198 u61 61),Z4015⟩,⟨Z1037,Z2065,Z3561,(R Z4106 u103 103)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R u18 Z1299 18),Z2362,Z3837⟩,⟨Z631,Z1504,Z2768,(R Z3952 u112 112)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1814 34),Z3319,Z4033⟩,⟨(R u18 Z1083 18),(R u34 Z2125 34),Z3603,(R Z4124 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4146 u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1161,(R (R Z2217 u111 111) u123 123),Z3684⟩,⟨(R Z509 u66 66),Z1381,Z2456,Z3886⟩,⟨Z703,Z1551,Z2971,(R Z3976 u79 79)⟩,⟨Z948,(R (R Z1899 u97 97) u103 103),Z3462,Z4058⟩⟩,⟨⟨Z194,Z1201,Z2258,Z3758⟩,⟨Z536,Z1423,(R u98 (R u82 Z2583 82) 98),(R (R Z3914 u72 72) u120 120)⟩,⟨(R Z750 u31 31),(R u34 (R u1 Z1663 1) 34),(R u127 (R u125 Z3153 125) 127),Z3998⟩,⟨(R u82 Z999 82),(R Z1984 u55 55),Z3524,Z4078⟩⟩,⟨⟨Z302,Z1259,Z2332,Z3806⟩,⟨Z604,Z1464,Z2710,Z3935⟩,⟨Z796,Z1764,(R u125 Z3209 125),Z4019⟩,⟨Z1044,Z2077,Z3577,(R (R Z4110 u103 103) u120 120)⟩⟩,⟨⟨Z406,(R u82 Z1319 82),(R Z2378 u112 112),Z3849⟩,⟨Z637,Z1513,Z2872,(R Z3957 u120 120)⟩,⟨(R u82 Z906 82),(R u98 Z1828 98),Z3327,Z4039⟩,⟨(R u18 Z1094 18),(R u98 Z2145 98),Z3617,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4134 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1114 82),(R u98 Z2160 98),Z3633⟩,⟨(R u1 Z424 1),Z1341,(R u63 Z2392 63),Z3873⟩,⟨Z651,Z1527,(R Z2884 u55 55),(R Z3963 u79 79)⟩,⟨(R u82 Z914 82),Z1852,Z3339,(R Z4044 u115 115)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4153 u115 115),(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2222 u111 111) u123 123),Z3716⟩,⟨Z518,Z1394,Z2499,(R Z3900 u72 72)⟩,⟨Z721,Z1623,(R u124 Z2995 124),Z3982⟩,⟨Z970,(R u34 Z1916 34),Z3471,Z4064⟩⟩,⟨⟨(R u1 Z211 1),Z1213,Z2283,Z3764⟩,⟨Z548,(R u124 Z1429 124),(R (R Z2616 u55 55) u59 59),Z3921⟩,⟨Z781,(R u98 Z1735 98),(R u127 (R u125 Z3164 125) 127),(R Z4006 u115 115)⟩,⟨(R u82 Z1011 82),Z2019,Z3540,Z4088⟩⟩,⟨⟨Z314,Z1274,Z2341,Z3826⟩,⟨Z617,Z1478,(R Z2749 u119 119),Z3942⟩,⟨(R u18 (R u1 Z833 1) 18),Z1799,(R u63 Z3267 63),(R Z4025 u112 112)⟩,⟨Z1063,Z2091,Z3589,Z4116⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4138 u112 112),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1135,Z2179,Z3641⟩,⟨(R u65 Z446 65),(R (R Z1363 u31 31) u59 59),(R u63 Z2399 63),Z3879⟩,⟨Z663,Z1532,(R (R Z2933 u59 59) u61 61),(R (R Z3969 u79 79) u103 103)⟩,⟨Z924,Z1867,Z3395,Z4049⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4158 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1187,Z2230,Z3733⟩,⟨Z525,Z1400,(R (R Z2538 u97 97) u115 115),(R (R Z3906 u72 72) u103 103)⟩,⟨Z726,(R Z1631 u31 31),(R (R u124 (R Z3118 u123 123) 124) u128 128),Z3987⟩,⟨(R u18 Z981 18),Z1959,Z3493,(R Z4070 u112 112)⟩⟩,⟨⟨(R u65 Z232 65),Z1239,(R Z2300 u61 61),Z3787⟩,⟨(R Z560 u79 79),Z1437,Z2653,Z3925⟩,⟨Z786,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3177,(R Z4010 u120 120)⟩,⟨Z1025,Z2028,Z3546,(R Z4103 u103 103)⟩⟩,⟨⟨Z319,(R u18 Z1290 18),Z2345,Z3831⟩,⟨Z622,Z1501,Z2757,(R Z3949 u103 103)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1810 34),(R u63 Z3274 63),Z4029⟩,⟨Z1076,(R Z2115 u97 97),Z3595,(R Z4120 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4143,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1154 u31 31) u55 55),(R Z2195 u59 59),Z3663⟩,⟨Z486,Z1369,Z2448,Z3883⟩,⟨(R Z668 u79 79),Z1540,(R u125 Z2945 125),(R Z3973 u79 79)⟩,⟨Z937,Z1875,Z3445,Z4055⟩⟩,⟨⟨⟨Z175,(R Z4164 u120 120),Z175,Z175⟩,Z1192,(R u124 Z2252 124),Z3745⟩,⟨Z531,(R Z1418 u60 60),(R u34 (R u18 Z2560 18) 34),(R Z3911 u72 72)⟩,⟨(R Z747 u31 31),(R (R Z1655 u95 95) u128 128),(R (R u124 (R Z3122 u123 123) 124) u128 128),Z3995⟩,⟨(R u18 Z986 18),(R Z1979 u55 55),Z3505,Z4074⟩⟩,⟨⟨Z282,Z1248,Z2329,Z3800⟩,⟨Z594,Z1452,(R u124 Z2693 124),(R Z3931 u112 112)⟩,⟨Z793,Z1754,(R Z3199 u61 61),Z4016⟩,⟨Z1038,Z2067,Z3572,(R Z4107 u103 103)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R u18 Z1303 18),Z2364,Z3842⟩,⟨Z632,Z1507,Z2778,Z3954⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1815 34),Z3321,Z4034⟩,⟨(R u18 Z1087 18),(R u34 Z2128 34),Z3613,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4147,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1176 u95 95),(R Z2218 u111 111),Z3686⟩,⟨Z512,(R (R Z1389 u95 95) u123 123),Z2458,(R Z3895 u72 72)⟩,⟨Z713,Z1606,Z2972,(R (R Z3977 u79 79) u120 120)⟩,⟨Z960,Z1905,Z3463,(R Z4059 u115 115)⟩⟩,⟨⟨(R u1 Z199 1),Z1202,(R u124 Z2259 124),Z3759⟩,⟨Z541,(R u124 Z1424 124),(R u98 (R u82 Z2586 82) 98),(R Z3915 u72 72)⟩,⟨Z777,(R u34 (R u1 Z1666 1) 34),(R u127 (R u125 Z3154 125) 127),(R Z3999 u112 112)⟩,⟨(R u82 Z1000 82),Z2013,Z3525,(R Z4079 u103 103)⟩⟩,⟨⟨Z305,Z1262,Z2333,Z3810⟩,⟨Z612,(R (R Z1469 u31 31) u61 61),(R (R Z2721 u55 55) u61 61),(R Z3936 u120 120)⟩,⟨Z797,Z1765,(R u125 Z3210 125),Z4020⟩,⟨Z1046,Z2080,Z3579,(R Z4111 u103 103)⟩⟩,⟨⟨(R u1 Z417 1),(R u82 Z1323 82),(R Z2379 u112 112),Z3854⟩,⟨Z638,Z1515,Z2875,Z3958⟩,⟨(R u82 Z907 82),(R u98 Z1829 98),Z3328,Z4040⟩,⟨(R u82 Z1103 82),(R u98 Z2151 98),Z3618,(R Z4129 u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
