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
private def s2568226 : Store4 := (node (node (node (node (node (lf 155655) (lf 68723839311925) (lf 3375389) (lf 917600)) (node (lf 118207768879239) (lf 6241755211) (lf 3359083) (lf 118207768879239)) (node (lf 53328528744465) (lf 1794139) (lf 10469818396) (lf 53328528744465)) (node (lf 62126769446953) (lf 129207784521898) (lf 12214730806) (lf 62126769446953))) (node (node (lf 110511187370119) (lf 1581231) (lf 3162411) (lf 138554169589866)) (node (lf 7969822190145161576584) (lf 53331750412305) (lf 3219847) (lf 7969822190145161576584)) (node (lf 1876137) (lf 139103053766869) (lf 15704342558) (lf 1876137)) (node (lf 3825639445) (lf 1657386792259289136) (lf 12885540928) (lf 3825639445))) (node (node (lf 43433863553039) (lf 811075) (lf 3547567) (lf 43433863553039)) (node (lf 837755303000948874) (lf 5973385237) (lf 14362001424) (lf 837755303000948874)) (node (lf 15637815465) (lf 1859683) (lf 1335392) (lf 15637815465)) (node (lf 1515577) (lf 16980549813) (lf 917571) (lf 1515577))) (node (node (lf 10403111059) (lf 7047159881) (lf 3178841) (lf 10403111059)) (node (lf 1318945) (lf 972895731106496662) (lf 10201333784) (lf 1318945)) (node (lf 12684992683) (lf 6912794663) (lf 11677777966) (lf 12684992683)) (node (lf 33539064422427) (lf 1711436585126035516) (lf 14362132566) (lf 33539064422427)))) (node (node (node (lf 1335431) (lf 139100906021037) (lf 3359007) (lf 1876070)) (node (lf 819738705199775878) (lf 14832738507) (lf 3309933) (lf 819738705199775878)) (node (lf 319523) (lf 1558295504352788506) (lf 11677319198) (lf 319523)) (node (lf 1466419) (lf 68726792478765) (lf 12482797626) (lf 1466419))) (node (node (lf 2885804043) (lf 105565600006318) (lf 3522863) (lf 2885804043)) (node (lf 50029859676187) (lf 62128917192721) (lf 3506557) (lf 50029859676187)) (node (lf 1026919682631073954) (lf 139103053766813) (lf 11678277678) (lf 1026919682631073954)) (node (lf 16443154611) (lf 134706483716275) (lf 15369502784) (lf 16443154611))) (node (node (lf 11678113930) (lf 1745101) (lf 3342661) (lf 11678113930)) (node (lf 103914386186389) (lf 14832836821) (lf 917520) (lf 103914386186389)) (node (lf 1400875) (lf 827491) (lf 917539) (lf 1400875)) (node (lf 12416639157) (lf 843863) (lf 14630469710) (lf 12416639157))) (node (node (lf 14161436819) (lf 13490512009) (lf 3473755) (lf 14161436819)) (node (lf 53328528793629) (lf 118211594469526) (lf 133051108442136) (lf 53328528793629)) (node (lf 15906218125) (lf 15638012073) (lf 138550143057966) (lf 15906218125)) (node (lf 1414162721943142426) (lf 139104060407996) (lf 138552827412566) (lf 1414162721943142426)))) (node (node (node (lf 89070240874630) (lf 106115557073053) (lf 3522847) (lf 16241279077)) (node (lf 48932092846103) (lf 1504246261309063238) (lf 3457393) (lf 48932092846103)) (node (lf 1368227) (lf 120960977551514) (lf 548894) (lf 1368227)) (node (lf 133603213631667) (lf 139104127639757) (lf 12483035194) (lf 133603213631667))) (node (node (lf 13624369291) (lf 1441187618644951072) (lf 3506491) (lf 13624369291)) (node (lf 32437673615371) (lf 133605361377491) (lf 10469212176) (lf 32437673615371)) (node (lf 1384489) (lf 995415378645057692) (lf 12483584058) (lf 1384489)) (node (lf 3825655859) (lf 134156727763122) (lf 133053792796736) (lf 3825655859))) (node (node (lf 1204243) (lf 1630279) (lf 3359055) (lf 1204243)) (node (lf 8117414157133615939732) (lf 5973401683) (lf 10200793112) (lf 8117414157133615939732)) (node (lf 8633913991695816810658) (lf 1876195) (lf 100067235512366) (lf 8633913991695816810658)) (node (lf 106115288703129) (lf 16376463576) (lf 835662) (lf 106115288703129))) (node (node (lf 99516339658901) (lf 58829979639883) (lf 3408225) (lf 99516339658901)) (node (lf 35736342749201) (lf 12691760790363645214744) (lf 100066027552796) (lf 35736342749201)) (node (lf 1360113478899417102) (lf 1630362445917470762) (lf 12214452278) (lf 1360113478899417102)) (node (lf 12550758555) (lf 3326211) (lf 14630568026) (lf 12550758555)))) (node (node (node (lf 11208417415) (lf 139100905906333) (lf 3260709) (lf 917606)) (node (lf 101715631349911) (lf 53331750412365) (lf 3309941) (lf 101715631349911)) (node (lf 10773348927599370633250) (lf 53332555816989) (lf 786462) (lf 10773348927599370633250)) (node (lf 8929061900174174208146) (lf 1135037413527748780) (lf 128655343566906) (lf 8929061900174174208146))) (node (node (lf 95118293049483) (lf 869298094524989600) (lf 3408193) (lf 95118293049483)) (node (lf 120407060603019) (lf 981902380739747986) (lf 12214255632) (lf 120407060603019)) (node (lf 3825606697) (lf 1585320401323098144) (lf 14362632278) (lf 3825606697)) (node (lf 12416639155) (lf 16980549875) (lf 14630469699) (lf 12416639155))) (node (node (lf 5570224147) (lf 118210990497927) (lf 3539279) (lf 5570224147)) (node (lf 10551681742394114621454) (lf 5839151127) (lf 105563317338136) (lf 10551681742394114621454)) (node (lf 3288702989) (lf 7047274595) (lf 117659421818926) (lf 3288702989)) (node (lf 12953526441) (lf 15571026104) (lf 16912449614) (lf 12953526441))) (node (node (lf 17044108140551) (lf 120410282221707) (lf 3539297) (lf 17044108140551)) (node (lf 53328528777241) (lf 119311441666201) (lf 10469621788) (lf 53328528777241)) (node (lf 35737416622097) (lf 129758144512202) (lf 12214640694) (lf 35737416622097)) (node (lf 35738222026781) (lf 3547567) (lf 827488) (lf 35738222026781))))) (node (node (node (node (lf 9518817198302440800262) (lf 106115557187741) (lf 3391773) (lf 16241279072)) (node (lf 118209782161559) (lf 7315529805) (lf 3391851) (lf 118209782161559)) (node (lf 53330676293657) (lf 1558296054712647754) (lf 128653330300956) (lf 53330676293657)) (node (lf 62126769446929) (lf 1941613) (lf 133053121708086) (lf 62126769446929))) (node (node (lf 109962438189190) (lf 1532087) (lf 3359023) (lf 16241279088)) (node (lf 7969822190145161560200) (lf 62127843434513) (lf 3375485) (lf 7969822190145161560200)) (node (lf 1482925) (lf 121510733455517) (lf 917534) (lf 1482925)) (node (lf 7852204085) (lf 1990771) (lf 117660629778496) (lf 7852204085))) (node (node (lf 43432789794827) (lf 11953940565911115726914) (lf 3178821) (lf 43432789794827)) (node (lf 981886983751221386) (lf 7852433429) (lf 14630469648) (lf 981886983751221386)) (node (lf 15637881001) (lf 106994141352965631956762658) (lf 835619) (lf 15637881001)) (node (lf 35737953558553) (lf 942183) (lf 16241279043) (lf 35737953558553))) (node (node (lf 12013723795) (lf 99135754527527676485877768) (lf 3277145) (lf 12013723795)) (node (lf 18144022470681) (lf 118761685926038) (lf 15369175064) (lf 18144022470681)) (node (lf 15906218155) (lf 1908841) (lf 128654538260526) (lf 15906218155)) (node (lf 1414163272303001642) (lf 139104597410012) (lf 128657222615126) (lf 1414163272303001642)))) (node (node (node (lf 1204363) (lf 139100906021021) (lf 3408159) (lf 15705350250)) (node (lf 963853893275631750) (lf 15906480331) (lf 3285391) (lf 963853893275631750)) (node (lf 352291) (lf 121510733439179) (lf 12214255646) (lf 352291)) (node (lf 92487031301390908245950482) (lf 68727060930605) (lf 12482887738) (lf 92487031301390908245950482))) (node (node (lf 5033287691) (lf 1581121) (lf 3162419) (lf 5033287691)) (node (lf 32437539397651) (lf 1728595) (lf 3539325) (lf 32437539397651)) (node (lf 56628540203047) (lf 139103053717661) (lf 12214255651) (lf 56628540203047)) (node (lf 12685090997) (lf 134706483585203) (lf 12885737536) (lf 12685090997))) (node (node (lf 11678113926) (lf 1876173) (lf 3375433) (lf 11678113926)) (node (lf 103914386137229) (lf 16443449557) (lf 16241278992) (lf 103914386137229)) (node (lf 58827831894059) (lf 860261) (lf 1335408) (lf 58827831894059)) (node (lf 12953526455) (lf 843831) (lf 786510) (lf 12953526455))) (node (node (lf 29139004497941) (lf 15638143177) (lf 3539291) (lf 29139004497941)) (node (lf 18144022437905) (lf 1777753) (lf 138548666662936) (lf 18144022437905)) (node (lf 1433647) (lf 128108407095464) (lf 102266795671606) (lf 1433647)) (node (lf 12685107379) (lf 1139544861982818492) (lf 14630518874) (lf 12685107379)))) (node (node (node (lf 1543626759) (lf 139101174472877) (lf 3178789) (lf 16242221170)) (node (lf 31337759285257) (lf 1504246261309063182) (lf 3482023) (lf 31337759285257)) (node (lf 1400995) (lf 120410617757850) (lf 639006) (lf 1400995)) (node (lf 133602945163411) (lf 139104127639725) (lf 12483076154) (lf 133602945163411))) (node (node (lf 13624500363) (lf 12953559217) (lf 3522875) (lf 13624500363)) (node (lf 50031738740763) (lf 120410953375891) (lf 245776) (lf 50031738740763)) (node (lf 3288670247) (lf 1135028616360984732) (lf 12886237248) (lf 3288670247)) (node (lf 3825655847) (lf 133605831098546) (lf 138551351017536) (lf 3825655847))) (node (node (lf 1543675923) (lf 56630151028807) (lf 3408207) (lf 1543675923)) (node (lf 8117414157133615939724) (lf 5973401671) (lf 95667712540696) (lf 8117414157133615939724)) (node (lf 3288703019) (lf 1908965) (lf 102266258800686) (lf 3288703019)) (node (lf 12953526453) (lf 16376463544) (lf 15704342606) (lf 12953526453))) (node (node (lf 117108525703317) (lf 99739700883462732043010058) (lf 3473761) (lf 117108525703317)) (node (lf 53328528793617) (lf 14564384981) (lf 102265050841116) (lf 53328528793617)) (node (lf 1360113478899384334) (lf 1630362445917274154) (lf 117659958689846) (lf 1360113478899384334)) (node (lf 846779546229620890) (lf 3350935) (lf 128657491050586) (lf 846779546229620890)))) (node (node (node (lf 13355901063) (lf 7084401006900703232156) (lf 3309861) (lf 16241279078)) (node (lf 6789122479188201341064) (lf 53331750412361) (lf 3342709) (lf 6789122479188201341064)) (node (lf 1384611) (lf 68725987057749) (lf 827422) (lf 1384611)) (node (lf 3825639475) (lf 1657386792527921232) (lf 12483166266) (lf 3825639475))) (node (node (lf 112711552966797) (lf 581699) (lf 3473729) (lf 112711552966797)) (node (lf 120409073885339) (lf 5973385299) (lf 12482723856) (lf 120409073885339)) (node (lf 7046897705) (lf 1585320401323032608) (lf 14630469667) (lf 7046897705)) (node (lf 101717107957911) (lf 16443662517) (lf 786499) (lf 101717107957911))) (node (node (lf 3422773267) (lf 13423403142) (lf 3162451) (lf 3422773267)) (node (lf 1288047087694594070) (lf 5839052823) (lf 10201096216) (lf 1288047087694594070)) (node (lf 7315267629) (lf 7047274567) (lf 119858445107246) (lf 7315267629)) (node (lf 12953526425) (lf 2072701) (lf 119861129461846) (lf 12953526425))) (node (node (lf 30238650343447) (lf 129207314768011) (lf 3309923) (lf 30238650343447)) (node (lf 53328528777233) (lf 14564384921) (lf 117658213859356) (lf 53328528777233)) (node (lf 62126769446959) (lf 129758144512170) (lf 15369420854) (lf 62126769446959)) (node (lf 68723839311931) (lf 3383707) (lf 1876064) (lf 68723839311931))))) (node (node (node (node (lf 1138823) (lf 139101174472891) (lf 3490077) (lf 16912449632)) (node (lf 118209782145171) (lf 5436448781) (lf 3178861) (lf 118209782145171)) (node (lf 53330676293649) (lf 1558296054712647706) (lf 10469900316) (lf 53330676293649)) (node (lf 106114751783085) (lf 68727060930667) (lf 138550679928886) (lf 106114751783085))) (node (node (lf 1006739467) (lf 1532079) (lf 3457327) (lf 16912449648)) (node (lf 1269787) (lf 62128917192781) (lf 3391869) (lf 1269787)) (node (lf 1876141) (lf 139103053766861) (lf 16241279006) (lf 1876141)) (node (lf 12416622771) (lf 7852679219) (lf 119859653066816) (lf 12416622771))) (node (node (lf 43432789794823) (lf 1679561) (lf 3260741) (lf 43432789794823)) (node (lf 85837127663781805736280084) (lf 14564368595) (lf 786448) (lf 85837127663781805736280084)) (node (lf 15637749897) (lf 128658163130530) (lf 1335398) (lf 15637749897)) (node (lf 35737953542169) (lf 942167) (lf 16912449603) (lf 35737953542169))) (node (node (lf 12013756563) (lf 14564270279) (lf 3359067) (lf 12013756563)) (node (lf 18144022470673) (lf 972895731106496662) (lf 10201382936) (lf 18144022470673)) (node (lf 11879686285) (lf 62129454243913) (lf 11677859886) (lf 11879686285)) (node (lf 1414163272303001626) (lf 139104597409980) (lf 14362214486) (lf 1414163272303001626)))) (node (node (node (lf 1335435) (lf 106115557138589) (lf 3473695) (lf 917605)) (node (lf 963870385950048390) (lf 13758980237) (lf 3375473) (lf 963870385950048390)) (node (lf 417827) (lf 120960977617098) (lf 12482723870) (lf 417827)) (node (lf 133602945179827) (lf 110016382146554406048989228) (lf 117660227125306) (lf 133602945179827))) (node (node (lf 2885902347) (lf 1441187618913452064) (lf 3359035) (lf 2885902347)) (node (lf 32437539397643) (lf 102158438002440724053245970) (lf 3383707) (lf 32437539397643)) (node (lf 88859811120682653817520134) (lf 139103053652125) (lf 12215148598) (lf 88859811120682653817520134)) (node (lf 16443220149) (lf 134156727894226) (lf 128655746220096) (lf 16443220149))) (node (node (lf 26940249612303) (lf 1876181) (lf 3162443) (lf 26940249612303)) (node (lf 121508719730837) (lf 16443482325) (lf 16912449552) (lf 121508719730837)) (node (lf 90068884532266470469812234) (lf 893029) (lf 16241279011) (lf 90068884532266470469812234)) (node (lf 12416639145) (lf 712759) (lf 827470) (lf 12416639145))) (node (node (lf 46731190542357) (lf 15638012041) (lf 3318163) (lf 46731190542357)) (node (lf 35736342749209) (lf 53332287332377) (lf 10469228572) (lf 35736342749209)) (node (lf 26941189349391) (lf 1925227) (lf 105565330604086) (lf 26941189349391)) (node (lf 103916399648939) (lf 3162371) (lf 14630559834) (lf 103916399648939)))) (node (node (node (lf 2617434119) (lf 139101174472861) (lf 3195173) (lf 16913309820)) (node (lf 84122774184073) (lf 1504246261309030414) (lf 3506545) (lf 84122774184073)) (node (lf 1466531) (lf 1810525) (lf 14362001438) (lf 1466531)) (node (lf 133603213598867) (lf 130307900154029) (lf 15369453626) (lf 133603213598867))) (node (node (lf 7453250302387237781643) (lf 12953526449) (lf 3350935) (lf 7453250302387237781643)) (node (lf 120407060603027) (lf 133605092909203) (lf 1335312) (lf 120407060603027)) (node (lf 3825541159) (lf 1585320401323098192) (lf 1335363) (lf 3825541159)) (node (lf 3825655831) (lf 2007157) (lf 639043) (lf 3825655831))) (node (node (lf 1812127763) (lf 56630687948871) (lf 3457359) (lf 1812127763)) (node (lf 8117414157133615890572) (lf 5973401623) (lf 100065759117336) (lf 8117414157133615890572)) (node (lf 4094009387) (lf 1941733) (lf 105564793733166) (lf 4094009387)) (node (lf 12416622745) (lf 16376332472) (lf 917582) (lf 12416622745))) (node (node (lf 1237015) (lf 99740291233316286277107722) (lf 3490145) (lf 1237015)) (node (lf 53330676293663) (lf 119311441764505) (lf 105563585773596) (lf 53330676293663)) (node (lf 1360112928808026126) (lf 1630361895557480490) (lf 119858981978166) (lf 1360112928808026126)) (node (lf 1548349) (lf 3482023) (lf 14630649946) (lf 1548349)))) (node (node (node (lf 13356032135) (lf 1581243) (lf 3326245) (lf 16912449638)) (node (lf 7969714099905612644488) (lf 62127843434569) (lf 3252619) (lf 7969714099905612644488)) (node (lf 1417379) (lf 68725987057741) (lf 1875998) (lf 1417379)) (node (lf 4094074931) (lf 1657386792527921200) (lf 138550948364346) (lf 4094074931))) (node (node (lf 25840603766799) (lf 614467) (lf 3506497) (lf 25840603766799)) (node (lf 120409073868947) (lf 7852433491) (lf 12885426192) (lf 120409073868947)) (node (lf 15637749927) (lf 1585320401054597152) (lf 14631067738) (lf 15637749927)) (node (lf 12416639127) (lf 139104664576181) (lf 835651) (lf 12416639127))) (node (node (lf 5570256915) (lf 1646665) (lf 3277139) (lf 5570256915)) (node (lf 1288047087694594062) (lf 119311441748167) (lf 10201186328) (lf 1288047087694594062)) (node (lf 7315365933) (lf 7047274535) (lf 11677728814) (lf 7315365933)) (node (lf 7084382990303170461848) (lf 1711436585663037532) (lf 14362083414) (lf 7084382990303170461848))) (node (node (lf 84023517546404981246148614) (lf 119860459298954) (lf 3178857) (lf 84023517546404981246148614)) (node (lf 53330676293661) (lf 14564368537) (lf 119857237147676) (lf 53330676293661)) (node (lf 62125695688721) (lf 129758144315562) (lf 12214648886) (lf 62125695688721)) (node (lf 68723570860085) (lf 3522833) (lf 835680) (lf 68723570860085))))) (node (node (node (node (lf 1204359) (lf 139100906021045) (lf 3522845) (lf 835685)) (node (lf 118209782145159) (lf 7315628109) (lf 3244397) (lf 118209782145159)) (node (lf 106113677893785) (lf 1558296054712582170) (lf 1335326) (lf 106113677893785)) (node (lf 97318457409704) (lf 68726792478797) (lf 105565599039546) (lf 97318457409704))) (node (node (lf 1812062219) (lf 1499311) (lf 3506479) (lf 1812062219)) (node (lf 32437673631771) (lf 62128917192777) (lf 3416479) (lf 32437673631771)) (node (lf 1876149) (lf 121510733389981) (lf 16912449566) (lf 1876149)) (node (lf 12685058227) (lf 134706483716307) (lf 12885688384) (lf 12685058227))) (node (node (lf 43433863667727) (lf 1745097) (lf 3293509) (lf 43433863667727)) (node (lf 85837127663781805736280076) (lf 14832804051) (lf 835600) (lf 85837127663781805736280076)) (node (lf 8560118009301034123400) (lf 133056209641634) (lf 15704342563) (lf 8560118009301034123400)) (node (lf 35737953443865) (lf 942135) (lf 14362001486) (lf 35737953443865))) (node (node (lf 14161240211) (lf 15638012103) (lf 3391835) (lf 14161240211)) (node (lf 35736342749213) (lf 118761685827734) (lf 10201464856) (lf 35736342749213)) (node (lf 15906349229) (lf 13282128667113555558440) (lf 133052584837166) (lf 15906349229)) (node (lf 1414163272302936090) (lf 139104597278908) (lf 133055269191766) (lf 1414163272302936090)))) (node (node (node (lf 1335443) (lf 139101174472885) (lf 3490079) (lf 1876080)) (node (lf 1253401) (lf 15906611405) (lf 3408241) (lf 1253401)) (node (lf 811043) (lf 120960977617050) (lf 12885426206) (lf 811043)) (node (lf 133603213615283) (lf 110016824868412175078228012) (lf 119859250413626) (lf 133603213615283))) (node (node (lf 10403029131) (lf 1441187618913386528) (lf 3391803) (lf 10403029131)) (node (lf 50031738724379) (lf 133605092925651) (lf 10200743952) (lf 50031738724379)) (node (lf 819750800901554310) (lf 1135028616763703500) (lf 12482723875) (lf 819750800901554310)) (node (lf 1499191) (lf 134156727894194) (lf 12885819456) (lf 1499191))) (node (node (lf 82209907429036952849072140) (lf 125358554317000) (lf 3342667) (lf 82209907429036952849072140)) (node (lf 6936696433977169445004) (lf 1761367) (lf 85772107743256) (lf 6936696433977169445004)) (node (lf 129205167055019) (lf 958565) (lf 16912769148) (lf 129205167055019)) (node (lf 12416639129) (lf 16443449529) (lf 1876046) (lf 12416639129))) (node (node (lf 86321931657363) (lf 1663051) (lf 3375457) (lf 86321931657363)) (node (lf 53328528793625) (lf 53332287234073) (lf 95667980976156) (lf 53328528793625)) (node (lf 1360113478899417126) (lf 1630362445917470794) (lf 12214362166) (lf 1360113478899417126)) (node (lf 12550824107) (lf 3187075) (lf 15369715802) (lf 12550824107)))) (node (node (node (lf 13355786375) (lf 139100905971869) (lf 3227941) (lf 15704342630)) (node (lf 101715094462613) (lf 1504245711217672206) (lf 3539313) (lf 101715094462613)) (node (lf 1859747) (lf 68725987057755) (lf 14630469662) (lf 1859747)) (node (lf 6863008549520194945170) (lf 1067481769849749676) (lf 12483084346) (lf 6863008549520194945170))) (node (node (lf 1155085) (lf 12953460897) (lf 3375425) (lf 1155085)) (node (lf 102814874558603) (lf 133605361344659) (lf 11677319184) (lf 102814874558603)) (node (lf 7046766631) (lf 12986944727638820388896) (lf 1335374) (lf 7046766631)) (node (lf 3691307031) (lf 13724904574675183108148) (lf 14362001475) (lf 3691307031))) (node (node (lf 3422740499) (lf 56630151012359) (lf 3490127) (lf 3422740499)) (node (lf 18144022454287) (lf 5839151175) (lf 102264782405656) (lf 18144022454287)) (node (lf 4094042157) (lf 2007269) (lf 11677581358) (lf 4094042157)) (node (lf 106115288604825) (lf 134155989614776) (lf 16241279054) (lf 106115288604825))) (node (node (lf 17044108140563) (lf 129207314784459) (lf 3514795) (lf 17044108140563)) (node (lf 35736342732825) (lf 14564384969) (lf 10469531676) (lf 35736342732825)) (node (lf 1450033) (lf 130307900334251) (lf 12214599734) (lf 1450033)) (node (lf 35738222026797) (lf 3514795) (lf 138553095848026) (lf 35738222026797)))) (node (node (node (lf 92919001325703) (lf 1581239) (lf 3211559) (lf 15704391786)) (node (lf 7969822190145161576596) (lf 62128917192783) (lf 3187075) (lf 7969822190145161576596)) (node (lf 1482921) (lf 68725987057693) (lf 835614) (lf 1482921)) (node (lf 4094107701) (lf 1657386792527724592) (lf 12885450816) (lf 4094107701))) (node (node (lf 43432789811215) (lf 680003) (lf 3522881) (lf 43432789811215)) (node (lf 120409073868939) (lf 7852466261) (lf 638992) (lf 120409073868939)) (node (lf 11879653513) (lf 12986944727638820388896) (lf 786467) (lf 11879653513)) (node (lf 828762948696850582) (lf 16980549845) (lf 15704342595) (lf 828762948696850582))) (node (node (lf 5570453523) (lf 5973352521) (lf 3293523) (lf 5570453523)) (node (lf 1288047087694561294) (lf 118761685926086) (lf 119856968712216) (lf 1288047087694561294)) (node (lf 11879686315) (lf 6913024071) (lf 15369355310) (lf 11879686315)) (node (lf 1531963) (lf 1711436585662906428) (lf 15369683030) (lf 1531963))) (node (node (lf 118207768879251) (lf 1679437) (lf 3342697) (lf 118207768879251)) (node (lf 35736342700049) (lf 14564270233) (lf 10469769244) (lf 35736342700049)) (node (lf 62126769446957) (lf 1062978719843958954) (lf 128655075131446) (lf 62126769446957)) (node (lf 68723570860061) (lf 3162391) (lf 15704342624) (lf 68723570860061))))))
set_option maxRecDepth 65536 in
private def p2568226 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15521c7c34d071d 0x12f2313c17d0306 0x189e31384b702f6 0x1022314c29f0521) (w 0x18ae21b8409895a 0x18ac117462d81b6 0x10fe1fc843e8c57 0x103c11883f70879)) (q (w 0x18c605985908c5f 0x108a319c2f9049d 0x3d419e4423895a 0x18de204846e8c6b) (w 0x1042216c4ad0859 0x5ec118441187f2 0x1094249840c8c73 0x18f604082e68c77))) (q (q (w 0x3d431fc0b301b9 0x190e0a581708c83 0x191607a80f10989 0x191e08a81950021) (w 0x62c209849f0855 0x6940cb418b8232 0x192617d83d88857 0x192e25284a708e1)) (q (w 0x128a326c2210a11 0x11dc23a464f87f6 0xcec329c43d0ca3 0x115624984548cab) (w 0x109e213847708ad 0x36422bc6370675 0x1294253843881b3 0x195e25684648927)))) (q (q (q (w 0x129c217465988de 0x14f629e8010885f 0x4232dc6570945 0x150400845338a66) (w 0x14c629880108a83 0xb7a17ac2f50c65 0xfd421246338562 0x197621d8173084b)) (q (w 0x4232fc18903c9 0xfe4214452d8a5a 0x1986192824e8853 0x103a331c4a70949) (w 0x14e409443f787ee 0x110c121440f8bbe 0xd541ab83e48a73 0x18542a781288ccb))) (q (q (w 0x4641f9841c8a9f 0x90c0d0844907e7 0x10761dc83d48343 0x18561a88357075d) (w 0x8ba333c42308dd 0x53c1be46698ca6 0x19ae1dc83ae829f 0x8ba327c64f08a1)) (q (w 0x12b4228465d8cba 0xa54337c46f0cdb 0x19ce25384668ce3 0x103233ac3b907a1) (w 0x37c14a867788aa 0x18be31780de8cf3 0x4233dc5290021 0xd5c1d645378a6e))))) (q (q (q (q (w 0x18ec06f467d86a2 0xf0c2f3467f82e6 0xf4a341c3c90d03 0x1242342c35306ae) (w 0x59c1be468787ea 0x12b4240416182c2 0x1a26249822c8903 0x104c345c49f07d9)) (q (w 0xa346c1190006 0x10ca1f6c3ef07da 0xd441a343ef87f2 0xfd421d4347822e) (w 0xc8433043f58922 0xb821fcc30d0643 0x1312170c2f500fe 0x120a219c519007a))) (q (q (w 0x127c22d4483894e 0x127c226445b8886 0x90c1398443089b 0x15940bc84c884e7) (w 0xf820bcc16b02f6 0xac41894491870a 0x1a3e1c2839e8cc3 0x6600c801d05d1)) (q (w 0xf4200ec2c9049d 0xb1c1274691876a 0x1a461b186908d27 0x77234ac36307b1) (w 0x50c1b54697834a 0xf8234cc3d107aa 0x110a1fdc3fb0946 0x110e12180030d16)))) (q (q (q (w 0x1a2e01c8211019d 0xf4a08dc11b0021 0xd441a2469b86c6 0x19a63348338868b) (w 0x125234ec2a90679 0xac4171449588ee 0x18f617a863c8d3f 0xf42350c2cd0759)) (q (w 0xf52351c36905ee 0xb8a0a1c3d10286 0x12e2352c2e904ca 0x1aa62a886a7807a) (w 0xc3a355c6370671 0x79a356c3130512 0x129c20546af83fe 0xc0c1fd84648d63))) (q (q (w 0x11961c2836e87f7 0x119a359c0b301b5 0x18dc19e44678d62 0xfc15080dd0d63) (w 0x1ade05380da8d6b 0xce235cc317060d 0x11d235dc3050cb2 0x6441d74495892a)) (q (w 0x1afe158855a8d7b 0xcf4360c66f0521 0x1ac635880da8d87 0x1592362c29f0735) (w 0x3bc26946c7853e 0x1b2e23883388d93 0x1562172c25b05c9 0x112412146cd8792)))))) (q (q (q (q (q (w 0x124e24983e08893 0x1582367c2f305bd 0x1b3c368c5590792 0x96c16f46cf84b6) (w 0x1b5631b80da8da7 0x6e16f801b05c5 0x1b3e36786d105e6 0x1b5e1cd84950669)) (q (w 0x1b4a36cc3cb0aa1 0xcd417586d38036 0x12da36dc557053e 0xa5419d839f009a) (w 0x15642ab8255053e 0x11c4229848f0db6 0xed41ee84a5094e 0x1362b08569075a))) (q (q (w 0x158212ac64d0aa9 0x2cc35844b78db2 0x1d4269850901de 0xb7c17482eb05f6) (w 0x1a6c36b464d8aa6 0x193412d801b05d6 0x1b342ab829f039a 0x12dc0c681910252)) (q (w 0x15942af85290752 0xf620c8c3170ac2 0xd8c1dd8129039a 0xa7c19a839b05d6) (w 0x11c424786d90aae 0xed41ee84a5094e 0x14a402681910762 0x15842b283950706)))) (q (q (q (w 0x93c1c88569062e 0xe7a026c55f0d9e 0x1342ae4191853e 0x134186855a809b) (w 0x1b3c127828f0516 0x196419d404d8abe 0x2cc07a8305072b 0x87c2a985090aaa)) (q (w 0x155c14f848f8446 0xe442b48317096e 0x12962b2804d0556 0x129412782af0d99) (w 0x15742b0804d0abe 0x156c15886d0894b 0x1aea026c04d094a 0x14242aa80b301ea))) (q (q (w 0x1296111821f0aa6 0x1a6e1dd818d075d 0x10c40f480b30a11 0x11d40f784770aa6) (w 0x1b4c14f82eb066a 0xc5c1bd81490aae 0xecc1dc81890ad2 0x1b6e2b2804d075a)) (q (w 0x7a40fd80b304a9 0xee41f1425583c6 0x1b2636485088dbb 0x14a6294801100fe) (w 0x154412d82230c99 0x6fa326c5610796 0xdf236fc3b1079e 0x954314814904de))))) (q (q (q (q (w 0x11dc256843108a2 0xc5c19a847508de 0x87c10d4255853e 0xf94196828902c2) (w 0x63412a85690dba 0x154c36f81890752 0x21c17482510446 0xf2c2a8864d0032)) (q (w 0x155c14f8561009a 0x93c36d86d305d6 0x154a0b0c5650abe 0xdf40a481f10d5e) (w 0xcd423a84770862 0x155c369829f05d6 0xc9c19084ef0ad2 0x9dc052830d062a))) (q (q (w 0x1340b0855b0d5a 0x15742b2855f049e 0x63605981e882c3 0x1b320f4c0e90a11) (w 0xdaa0b0c56102c2 0x2cc183413d827a 0x86e223824283e3 0x956149866f0675)) (q (w 0x116c121436b807e 0x1146338833c888f 0xc4a0b0c6cf02c1 0xcc13e445b817e) (w 0x15a2019c37b06f2 0x9f618a831707c6 0x37223ac18903c5 0x72c1ea44ad807e)))) (q (q (q (w 0xd1608b83448c9b 0x4ba0ccc1150331 0x44c0a841118222 0x4be08a81968227) (w 0xe620a8c355072d 0x454215419786aa 0x9d611e8274872f 0xd9a0a6c10b0299)) (q (w 0xd3c1db43678696 0xe361a6838c8733 0x4b2156c23f0559 0x43c1a1412d8212) (w 0x62e086818a821f 0x462001c3f10005 0x105408c43438826 0xfc620b8118876f))) (q (q (w 0x462209c4190231 0x111412141198836 0x98e22582628487 0x1012201c4a70805) (w 0x11041fe440588ee 0x101e220840687fb 0x10821ffc49f07fd 0x12841db4415893e)) (q (w 0xfc624e83f0876f 0x90a209c48b0825 0x11b422f42438916 0x86e236821a882f) (w 0x42001c4350005 0x4540084117822e 0x47608e8010822b 0x4220cc5350021))))))) (q (q (q (q (q (q (w 0x1514008441b8a0e 0x10ae2a580108843 0x4a2008c4b50021 0x3409440098012) (w 0x3e0078128801b 0x43e1a48241021d 0x114a094c0f30d69 0x6ec1cb44358ce6)) (q (w 0x3400481148377 0x111605784ee8883 0x1a820f0c1e106e5 0x19dc06e444b858e) (w 0xf9c0b3815088bf 0x11de343839e88db 0xeca15cc0690571 0x2433d43418682))) (q (q (w 0xec2245c00d001e 0x127e0c4849d8556 0xd0222fc45f0525 0x19ea1a0c1890556) (w 0xc0a250c085010e 0x94414844a7886a 0xf743278290896b 0xfea283c38504e2)) (q (w 0xc121fdc38504e2 0x12d416f453588ce 0x58e0b18196896b 0x5741c6821b0911) (w 0x184018867a832f 0xb8c00d830d061e 0xefc23683e2871b 0x11b6137830c877f)))) (q (q (q (w 0x122611883f50741 0x2cc31a86590611 0x87c2a985550a12 0x157c24545458446) (w 0x111e22382ac8917 0x93a2a5c6510669 0x282327c32b065a 0xaac252466f828a)) (q (w 0x40c11644a585d6 0x19ee33183dc8ce3 0x43c156841708f5 0x1ae4181836f00ba) (w 0xf7425186570902 0x43e106800c80bb 0xa54148802b04e9 0x14a404086c88057))) (q (q (w 0xe36158838c86df 0xcca20bc3f308fd 0xce223dc6610172 0x11ea23fc3df0c96) (w 0x58413d8245048e 0x2e4330447b8562 0x1a8622b80da8a53 0x126a29ac53501b5)) (q (w 0xc8c127449b87e6 0xa3c0b14323864e 0xb9a0b1c3790702 0xbcc12746af84b2) (w 0xf0c2b046b585ee 0xbfc17e824e8d73 0x1ae635c856685fb 0x12d6137830b0969))))) (q (q (q (q (w 0x8b2364c1db07b1 0x7ec11746cf83f6 0xb7423686c28db7 0xf4a16ec2eb04a2) (w 0xe6a1e0c3c10392 0x11cc34383dd0d22 0xf52236c4710cc6 0x8641f446918392)) (q (w 0x120423246df8726 0x85c10c848a8dc3 0x1b8e0fd8668842f 0xc5418c86df09dd) (w 0x196632c83068dbf 0x12961e584a50aa1 0x12940b046e58ac2 0x15841e4855905ee))) (q (q (w 0x58435f83170d72 0x15841e4855905ee 0x99c16f44a58d72 0xaac373c1610d7f) (w 0x1a42247c29f091e 0x123c2b246918776 0x15442b48317091f 0x15a425285610796)) (q (w 0x1b362b086cd0d72 0x154a344c68907bd 0x40c34481fb0446 0x72c0e7855509a6) (w 0xf641da84b70382 0x129418b86cd07a2 0xac437346898ad2 0x128436c46cd8da2)))) (q (q (q (w 0xac423d82e30ac2 0xadc1d9447b871a 0x156c23d86d0856f 0x15742b484a50d12) (w 0x9f4372447b8d72 0x12861358161009a 0xcb42a984450d75 0x9f415582090206)) (q (w 0x122c2aa86dd07ca 0x72c1c8816109a6 0xbdc17d83c1039a 0xf2c2ac85510d6a) (w 0x12841e985610792 0x5861dc855f05d6 0x1a4424586df091d 0x15740b0814307a2))) (q (q (w 0xf2c2ac85510772 0x1b720b0c5610792 0x1362af804d0642 0xf4213ec2f70da1) (w 0x156c026827d0d9a 0x1ae423d83b902c2 0xa7c1c286d6809b 0xd64370846e82c3)) (q (w 0x159414f8161066a 0xbac2b182710ac2 0x1342ae8569062e 0xf9c10b84ee82c3) (w 0x151210bc3150632 0xeb41558565053e 0x9c41e583450aa2 0xee42b082eb0ac6)))))) (q (q (q (q (q (w 0xb5c181427d8d72 0x11bc33686570c52 0x58216bc29f066a 0x5862ae804d04fa) (w 0xa4c18380d70a11 0xcec246866d0cae 0xa7c1c2846d0736 0x159406bc31704e2)) (q (w 0xcea13ec3630ac6 0xaec1814319892a 0xcd4251805d0cae 0x141c23683dd06b6) (w 0x9c414f838501ae 0xed42b282cf062e 0x158c35c83a307a2 0x18a202ec56904fa))) (q (q (w 0xb5c16982d1094e 0xc5c02e85590aca 0x1762b182710ad2 0xe6c0fa838307c9) (w 0x11cc21f8687045a 0x1554081833b08f2 0x7040e781cb09a6 0xd8c1ea829f096e)) (q (w 0x159435c83b907a2 0xee40a1821700ba 0x157435c816100ba 0xd141d6405d809a) (w 0x11c433183dd076a 0x35e14f8385066a 0x586147828b0619 0xbac2b180d70ac9)))) (q (q (q (w 0x1b7206bc6b90562 0x35c2b481cb864a 0x157c15886b502c2 0x1342ae86d10d72) (w 0xba206bc05d0ab6 0xb74358821780ea 0x1b1c18780a505d6 0xbec269850901de)) (q (w 0x157435c86d10562 0x35c18a805d0ab6 0xac40b086b481af 0xb7c13386d282c3) (w 0x2e40f484ee84fb 0x128c33684b50cc2 0xed419d83dd06de 0xe3418a83d108da))) (q (q (w 0xe1414f82b105c6 0xac413e85650ad2 0x7a635c86d10ac6 0xe3415886bf0641) (w 0xee41e886d10abe 0x1742ad80d703d2 0x1362ae86b9009a 0x1761dd818f0761)) (q (w 0x35e35a81610395 0x1b741f2820b0661 0xae41d741618772 0xe4c1f241cb875a) (w 0xa2e1df824e83d3 0xfca15cc2470661 0x62a16bc17f0302 0x12641cc42dd8336))))) (q (q (q (q (w 0xa2400e43218436 0xd6624d8398864b 0x4ba1b7c6ab0c7d 0xa24349438d834e) (w 0xe6c24a833c8733 0xefe24a83a08777 0x61a026c04d0aad 0xc1208fc11f0246)) (q (w 0xc5c37143c1815e 0xa1416081a087e7 0x31c062813902b2 0xc5c32a86da82b3) (w 0xb0624986da8343 0x80411681a307bd 0xb2c16283ac8347 0xb1631b863e8403))) (q (q (w 0xb2e05986590669 0x111618880670619 0xada236c26b049d 0x37223dc52d0c8e) (w 0xbec270448b8152 0x18c08a448f8386 0xeb40d4812e8927 0x99412d44998766)) (q (w 0x128617482e30937 0xac41d942b38566 0xeb40d483b2894b 0x55434644a78562) (w 0x129c09783b282ab 0x123c2bb44a78562 0x1a3c24a833e891f 0xf941478330867f)))) (q (q (q (w 0x10541a144b587ce 0x9ac13382e68687 0xdec1c98440882b 0xe5c0d2835303de) (w 0x12de1ea814307a2 0xd5418586b50395 0x7ac1bd838107ce 0xee41d683af03de)) (q (w 0x49c23683d283df 0x12dc0f7812f072e 0xee41d783ad00d2 0xdfc0f6812e83df) (w 0xf8c1f28289034e 0x8241f241a78722 0x6941a984410726 0xf540a183d1072e))) (q (q (w 0x69410081ee834b 0xebc1d68069034e 0xf2430c41a58772 0x11c25941a78bca) (w 0xf425f41ed8082 0x15b20f6c1ed0a26 0xc2e2d581ef8796 0xdee2b883cb0ba1)) (q (w 0xe062c083cb0c31 0x17f21ddc29f0775 0x12f21f1c5770796 0x11b62d3850f01e6) (w 0x12de28a83c90a3d 0x12f62bd83cb0c11 0x134e1e483cb0ae5 0x134c2f083cd0af9)))))))) (q (q (q (q (q (q (q (w 0x144c05384f889df 0x29c28245078b16 0xce2284c59b0a46 0x1ec3174545863e) (w 0xf441a986988aa7 0x155e322846c8aab 0x156e28583cb0a3d 0x18742aec3cb0b09)) (q (w 0xa4e14f82928abf 0x16822b0c3c90ba1 0xe6c1ce829f02f6 0x143c07e84ec8ac7) (w 0x11c28745578aae 0x2429845658b42 0x14c60078595001a 0x24006800f0a65))) (q (q (w 0x8404e45338b52 0xf9414781508043 0xaa42ea415187ce 0x9c414845698542) (w 0x191e15a84a08c6f 0x127232ac3b907c9 0x2e4188449d876a 0xa7c19d465984f6)) (q (w 0x1a3601880c08d13 0xc3a183c271060d 0x9c0f340bb8176 0x52c211842d02e2) (w 0xdc60a58370804f 0x6a41d580690331 0x6a613480228333 0x191425981050a31)))) (q (q (q (w 0xcdc16285748757 0xb162bd83150646 0x15ac16282a90b01 0x3cc17f82eb043a) (w 0x34a162c50b0aee 0x37402780a5006e 0x1a7423c841107fa 0x3cc16285810552)) (q (w 0x8dc0bb86a90972 0xbac28582330442 0xe441f440378aee 0xc5418f857f0b0a) (w 0x11bc0b883390296 0x3742068409084a 0x13e07480a705d6 0x15dc01b84f10d4e))) (q (q (w 0x8cc0bb857b05fa 0x15ac28582210aa2 0x8843544037843a 0x13c2bb42c58a16) (w 0x8842a8823302ee 0xb1410e856b0a16 0xc8c1b78574809f 0x15c217fc57b062a)) (q (w 0xcf419bc581053e 0xdbe175840908de 0x15d4188828d01a5 0xdbc06e863f014a) (w 0x13c42bb80ef05fe 0x8dc12282c5009e 0x8742b5850b0466 0xde01b84d505d6))))) (q (q (q (q (w 0x1ad42b983c90af9 0x13c201bc57b006e 0x37405280a701a6 0x5941d084970822) (w 0x12e40c380f30552 0x13e2c081770d52 0xaa418a83190741 0x160425c804f01e6)) (q (w 0x142c110823302ee 0x5041b1821d0ad6 0xdc2bb823507b2 0x4f201bc21f046e) (w 0xeac236404f86a6 0x5de0078440827b 0xc820c3c23f088d 0x140254233869e))) (q (q (w 0x165429840498092 0x8d61aa80328097 0xf4a11bc41706cd 0xa8c2e541ad835a) (w 0x3c08b428d898a 0xa8e1a88009001a 0xeb2162c03f0ae1 0xac400d42ff8562)) (q (w 0xc8634383a08633 0x116a07dc0fb0965 0x404259436f84f6 0xba4132801c8203) (w 0x12741ef401d85c6 0xf0c28f4265860a 0x3ee07d84ec8757 0x37a0eec1dd07a9)))) (q (q (q (w 0xee41e942db85b6 0x172c13885ea87a7 0xf9610283e487d3 0x186a020c0410bad) (w 0x2cc27643fd8796 0x3bc2624417815e 0x18ec31f40eb81d6 0x199c0b8444182e2)) (q (w 0x3c0048420888f 0x19fa22dc609001a 0x74187446d8256 0x8ba00ec2b10d5a) (w 0x3b4116449d82f6 0x4dc1b344b38386 0x11c33f413786ba 0xd5c1a983d086cf))) (q (q (w 0x5e431385ae8a63 0x189e21f867082f3 0x53231dc0f50a29 0xa60b781730052) (w 0xa9c1cd82610679 0x9bc14985c6829b 0xc6c14f827282df 0x1782139c317063a)) (q (w 0x9ca153c5730796 0x1944248868f029a 0x10ec21e86630d0e 0x5361c2822f0872) (w 0xcea139c6890b8d 0x19cc132431b862e 0xaa418d42658cc6 0x4c12f84428637)))))) (q (q (q (q (q (w 0xa1401282c300a6 0x36c19c833b07be 0x128c06380c501ba 0x10b420283f70ca2) (w 0x29c18f81e50862 0xc5c350401383fe 0xee41f340258166 0x31e1c186dc80a7)) (q (w 0x29405983110bb5 0xb0e18b83de850b 0x91c124844b0515 0x1a6034812e8493) (w 0x197c18b80b304c9 0x9c40f8428b8166 0xc7e11382a6863b 0x7260e481cd081d))) (q (q (w 0xe14013814d06e5 0x8bc21b84810296 0xa12013c1fb02f6 0x3740b78689062a) (w 0x10f4204866d0ca2 0x17940bd822f086e 0xc7c2ac85c7008e 0x17a40fd851501ea)) (q (w 0x78a0a6c58d0bba 0x16c16e416f8296 0x168a02dc1e703c6 0x9ac327414d829a) (w 0x9ae20e83d300a6 0x1562142c6550d05 0x11d433542dd863e 0x8bc21b8683085a)))) (q (q (q (w 0xe7418a80c6863f 0xf4c17583630cd2 0xc5413940c7883a 0x31c0e483930dba) (w 0xa9c2f083c30bce 0x194421d86870bca 0x17740fa822f087a 0xb742d185e502f6)) (q (w 0x31c2f34273829a 0x8bc21d83c30d0e 0x13ec1358680818f 0x177c0e480c703f2) (w 0x178415385dd0b1a 0x31c1c98284818f 0x9cc2f2817b0bc2 0x31e16e85a3029a))) (q (q (w 0x7262f08345063d 0x178c0a5817b03ea 0xca40e542738b1a 0x1a0c1dc824900a6) (w 0xd140e481f909f6 0x17940bd85df0bc2 0x31c13985e30296 0x168c2c682dd0bca)) (q (w 0x168c2ee863b029a 0x536023863e818f 0x1b520e4c29f0991 0x92635d833905b2) (w 0x92416882d50a69 0x19b416d82948493 0x9ce23c846f0822 0xcf416a82d30cf1))))) (q (q (q (q (w 0xf1430d427384e6 0x8a168c3c9050b 0x72425f426d84da 0xa842e441c98ad2) (w 0xb56353850a85a7 0x72a16cc04701bd 0x19f430941cb8772 0xb7623b840c85b7)) (q (w 0x1a220c8c17b0321 0x1a2218fc191092a 0x5ca1b9c29f077e 0x6de21b8423036e) (w 0xefe34486530c71 0xcea1e2c3cb0b55 0x104424543e7862a 0x9260598248880b))) (q (q (w 0x13e2207c3c90c39 0x79a221c5c9015e 0x10f4218822f02da 0xf7c141819682db) (w 0x1c061419787ba 0x2cc2b540c3800a 0x6cc0da83668507 0x6d60db862e8367)) (q (w 0x19520dbc3c30af9 0x17f210cc3930432 0x1a242c043678786 0x3f408284b08863) (w 0x174c1c285d4820b 0x1a0c14285e088eb 0x3f607e84f8850b 0x16aa23bc20902ed)))) (q (q (q (w 0x52c0c6448b8786 0xf7632d83dc831b 0x160a0dbc3c7036d 0x3721fec1b707fa) (w 0x3cc25840a7814e 0x83c0a8449581d2 0x52c30f41238246 0x125407d44b18b36)) (q (w 0x162c023850c81f7 0x13260a08648892b 0x13fa27dc0e90d6d 0x40c2d740e581ca) (w 0x3bc26c453589ce 0x40c26844d981ea 0xf2c272455981ea 0x2429e456989aa))) (q (q (w 0x12ba29ec00f001a 0x133a257c0f301de 0x13b2267c0ef01d2 0x133e26784d101f2) (w 0x13b62e883c30bad 0x134229ec5ef0a79 0x17a2080c4af0202 0x3e427c440f881e)) (q (w 0x3e428244af89ba 0x11d41f044d189ce 0x5dc33544dd8bb2 0x43e108810e89cf) (w 0x7a227cc3c30c31 0x105c0f241e98426 0x5cc1b082948427 0x125c24684290cda))))))) (q (q (q (q (q (q (w 0x15ce24885f4892f 0x5e2020c0410995 0xd2c11b416b82d6 0x4e074801282f3) (w 0x3ec26280e50a31 0x79424f83c081cb 0xc3207dc42d0cae 0x409642378562)) (q (w 0x4341db818b083e 0xd241a683708003 0x55c0ce81330002 0x190c0c681e702ea) (w 0x10bc24184250296 0x534059840b081a 0x15642874001808e 0x40c26b410d89b2))) (q (q (w 0xe0c1f5412d8b0e 0x168407a85128267 0x16ac07a851e82af 0x64e0c982b6831b) (w 0x130a0cec4350c6d 0x19c1d942b785a6 0x3d42d442d380ca 0x7ec14543498a3a)) (q (w 0x21400e434b885e 0xace04282b2869b 0xfb21b8c3850cf5 0xeba055c0ab015a) (w 0x2b61ea81430d2e 0x17da0cec19d060d 0xede31085d9060e 0xc141e0c5730be5)))) (q (q (q (w 0xede3318673076e 0x15942d5846d0ad9 0x4e420943eb8a1e 0x68c0a9834f08ba) (w 0xf7c15e82ad0db6 0x17e02f8153845a 0x119c156c0b30609 0x52c22044138d66)) (q (w 0x13840758518883f 0xf2c30b40eb8202 0x55c2e541018afe 0x17fc07a85ac82af) (w 0x110607a85a4886b 0x62a0cec0b30339 0x196c248418b80ae 0xfa428c81fb03e2))) (q (q (w 0x169c30085eb0bfe 0x1106220851687d3 0x133221ac4350a41 0xa7c19f445d81e6) (w 0xd6219fc3f30b5e 0x152430682bd0712 0x124416183e10272 0xaf60fd81a30d9e)) (q (w 0x16bc248838503c1 0x9c4181833f057a 0x195c23c843f060e 0x11c4331846f0902) (w 0x7ec1e041e18672 0x152c25442bd8b4a 0x17d415e829f0587 0x79c02c8152867f))))) (q (q (q (q (w 0x2cc35982ad03f6 0x78429085470b5a 0x10441f786570cc6 0x11e42378471087e) (w 0xb0c24840598672 0x7ec07a8523053e 0x143c14f82ca82a7 0x10d413881530b5e)) (q (w 0x148a02cc33f00b2 0x18b20a9c5f5063a 0x8d2161c4b300f6 0x197c132423586a2) (w 0x914123832e84cb 0xdd41a083028597 0x10b4138814b02de 0x13120b7c4810cae))) (q (q (w 0x3fe2ac84e101fe 0x10dc21c842d04c9 0xa8422b84ac84cb 0xcfe110804c863b) (w 0xb96003806305c9 0xe5a1a0c3cb0ae9 0xec432683d505ca 0x18da172c2c7059a)) (q (w 0x128c16f866d04a2 0xa7c1fd84910556 0xdd6238868885bf 0x7921cbc2b5025d) (w 0xfbc1db81e700be 0x192c344847908e2 0xa6c0c3405f8d12 0x1944181833b030f)))) (q (q (q (w 0xa6e21b843d0cae 0x1b6c0d1813906b1 0x78415f829b0d9e 0xf7c1c3838904e2) (w 0xa640c341a387c2 0x1944181833b0576 0x68c25184a90cae 0x7920c3c27103c2)) (q (w 0x1acc0c383ef00ae 0xd2c07a846b0816 0x183429181530166 0xb7c2d783a30a92) (w 0x99402f4057859e 0x16b429080b301ea 0x17e1d185470c3e 0x54e1c283dd060d))) (q (q (w 0xd2c238831b097d 0x17542d0851302ae 0x15c02f41878b96 0x58a02bc2cf07d2) (w 0xcbc14486d3074e 0x15c02fc2cb059a 0xb2c2aa8315030e 0x58e0a4837c80af)) (q (w 0xcbc129827f0465 0x112c0ce8153057e 0xc541a285ad00b2 0xa7c2d5859f0746) (w 0x143c05985a70b5e 0x67402f8554833b 0x61c02b81fb03fa 0xa2a02bc2cf0596)))))) (q (q (q (q (q (w 0x61e205805f885e 0xeb41d781d3072d 0xab20cec64d07aa 0x68e289847507ba) (w 0xe020f0c21f0ab5 0x2cc10f810102a6 0xe9c1bc81a303c2 0x15541da86d30556)) (q (w 0x68e1e5857682a7 0x93c147828902a5 0x77c18a82cb05ca 0x16a02bc0570a62) (w 0xaf40c0817f02c6 0xfbc33186db0d9e 0x11e423883cb087e 0x7ec2fa85ed0676))) (q (q (w 0xcbc14784410b4a 0xc5436982c70732 0xb2c2f885ef0746 0x17d42e485eb053e) (w 0x87c2ba415380ae 0x15c0fec5f10796 0xe540f8405782a6 0xc74266415381ea)) (q (w 0x181429380b308ba 0xc5402b85d90bee 0x16602c83e880af 0x144c0ab834b0d95) (w 0x55e2e585c90b42 0xe8c18a82cf00b2 0x16a02cc05705d6 0x56c0b181e30362)))) (q (q (q (w 0x198c36783e10272 0x11c41a7843f07de 0xce4334847f08f2 0x89c026405b83f6) (w 0x18040b1c17b0273 0xb0c13285770db6 0x13840fd80b301da 0xc542f585a70a32)) (q (w 0xa3c02d41b185f6 0x16e18a82eb0512 0xf2c02682270ad9 0x169428785ab029a) (w 0xce423c841100b6 0x1640ab81b1021a 0xbac1d1831505f6 0x16602b82c9065e))) (q (q (w 0x17f41e5821f0aed 0x1ec25c405b80b2 0xa7c0778129004a 0x156c1c085690166) (w 0x4a617582fb06f6 0x4a40abc3410be1 0x16402b805b043e 0x16e138846480b3)) (q (w 0x4a62f5814d0a31 0x149c05984ad0999 0xce423c84110bee 0xbec27585d90206) (w 0x18142d982eb062a 0x157202bc05900ae 0x16402b861d043e 0x16612c863c80af))))) (q (q (q (q (w 0x169c27f80e70a31 0x1fc04e40e78aae 0x91415c41b180de 0x7c604386ae83c7) (w 0x8ce0f183b90aa9 0xad40dd425980ae 0x10541a2827d075e 0x10740ef82590c9e)) (q (w 0x15c1dc83d10a62 0x9660f185548377 0x169c300828d0911 0x17ac209851884cb) (w 0x104c0de855a8517 0x89c1a041bd80ea 0x17d42f883bf009a 0xa2c0de85c90b4a))) (q (q (w 0x68a0dec0750382 0x146407684e1039e 0xa8a0d1c5a70bfa 0x7540e781a50432) (w 0x10540de81a3021a 0x9f415582330c9e 0x14c420e83150376 0x15c1dc83d10286)) (q (w 0x18e41fa85628347 0xa8c0f483448377 0x10740a1819d03a6 0x15c0ef81a30772) (w 0x3f607e85a0833b 0x7940c483450cd5 0x2bc183846b07de 0x68e2e585ff09fe)))) (q (q (q (w 0xfbc0b7844303cd 0x52e0a5847908de 0xcd407e829f0a69 0x127c18240fd8672) (w 0x11e41f784170426 0x3f40b7c46f0cae 0x68c17d82eb037b 0xee416484b503ea)) (q (w 0x74e18a8057033a 0x174c257814b0671 0x140c05780fa83cf 0x13420a5c46f0296) (w 0x79c19c8335053e 0x68c0e9833f0296 0x7d417d82eb062a 0x15c1dc82c9096a))) (q (q (w 0x58c2fa414b833a 0x10fc33881c30aea 0x19a419c816388f2 0x7d417583150b4a) (w 0x15c1dc82c9096a 0xbec26f84fd01f2 0x7f40ce814b0bd6 0x189c235414b8296)) (q (w 0x7d410a83030b52 0x199415581c104e2 0x19f4342860b09c6 0x193c2fd85ef0b9e) (w 0xbec02b83150296 0x98a0a5c19d05ee 0x112414e825306ca 0x8bc11682d70126))))))))) (q (q (q (q (q (q (q (q (w 0x314035806d0c02 0x3dc07d84370802 0x13fc2fe85a7015e 0x16ec29f85cb09c2) (w 0xbec1dc82eb0bf2 0xee417581bd03ea 0xab2036c1f505f6 0x10bc3398213093e)) (q (w 0x146407181290816 0x88427f85cb009a 0xce2049c3b909c2 0x1b404984cf02de) (w 0x7d417d83b905d6 0x3f40b1866880db 0x3e40fa82eb0b4a 0x17ac17d84df09fa))) (q (q (w 0x12d4198827f00da 0xc5402b83b90592 0x2ac0624093833a 0xfc4015806b04ae) (w 0xe3c2428487089a 0xd8c362837302b6 0xf4c203866d0d0e 0x76423c846f08e6)) (q (w 0x14f414f86890262 0x24c0f4820f0bea 0x137c27e85f101f2 0x17b429d85c90bd6) (w 0x9fc0fa806d0b72 0xf6c18a8331096a 0xbec02b83b90592 0xae0a5836d033a)))) (q (q (q (w 0xac19682350c9d 0x15c0ce82f70296 0x15e150836a8057 0x6342ad80f503dd) (w 0xa7c30f406b87c6 0x1b614b829504e2 0x13840bd80470aa5 0x15dc300848f0a32)) (q (w 0x146427080ed0b4e 0x3cc02b40938b4e 0x18a41af805a80af 0x1a24237866d0902) (w 0xc542c3850d01ea 0x166c2c5859904e2 0x15aa02dc5910b3a 0x16c10f80ab8796))) (q (q (w 0xd6c0c6405b8b2e 0x11bc31b839b0676 0xe1414f868708aa 0xc0c1c084690cae) (w 0xdc423840af84e2 0xed417583390702 0x2bc15583ad0da6 0xf8c035855f0202)) (q (w 0xb2c18a837b068a 0x874015805b0446 0xd0202dc02b00b6 0x16c2c785f10446) (w 0xa240a7405b8056 0xb24369406b851e 0x93419740af858e 0x2ac2cb40c58496))))) (q (q (q (q (w 0x1552071c02b0157 0x111a076c6d3074e 0x156c19c817b008e 0xbec049810d0702) (w 0xc2c1bd80ed05d6 0xc541bc837d0292 0x1ac144828f009a 0xb2c057832f01c6)) (q (w 0x874071406b80b6 0x50c0ee406b80d6 0x17616382cd00ba 0xcbc35a82cd0aa9) (w 0x1a22049c0c50596 0x52407a81710cce 0x3b41bf850d092a 0x1340bd858b062a))) (q (q (w 0xa2062c59b044e 0x71c0e2835d0686 0xefc1b984290716 0x135c0968479063e) (w 0x31417582fb066a 0xc54113804d02f6 0x165c2c9852f06da 0x162c2cd829f0b0e)) (q (w 0x1644049828f0512 0x16c165802b0b3a 0x87c035822300d6 0xb2402e402980d6) (w 0xd140f5866a80b7 0xee4071805b096a 0x11dc25a405b8052 0x38c1a280af0cd6)))) (q (q (q (w 0x1760f180290772 0x172035c2a309cd 0x14c420e814303aa 0xa41dc805b05f6) (w 0x4ac07f865c80b7 0x5ac2bb85a70bfa 0x13d4202850e80bb 0x3f433484790b4a)) (q (w 0x39c0b581ed00ba 0xa8c0a182eb05f6 0x12d40fa82070412 0x89402681e3015e) (w 0x6941dc80e3062a 0x96202dc02900b6 0xf94332828f0d6a 0xee4071805b040a))) (q (q (w 0x2dc067405b8052 0x16404b8099022a 0x19ac0568195082a 0x9ac0a8834502d2) (w 0x82c33286b507a2 0x36429140598772 0xfac13281c90376 0x1d409e816b03da)) (q (w 0x1340f980a5082a 0xddc1518225031e 0xc5402c81a50726 0x9ac0e086a30706) (w 0xcb435a83d106c6 0x82c332864f0772 0xcb41958161043a 0x16601480e300b6)))))) (q (q (q (q (q (w 0x164428680570975 0x163c18a859904e2 0x12a02bc02b0b16 0x193c35a86a30d22) (w 0x16541dc832d0432 0x2a418e84ba8097 0x13cc2c8850d020a 0x162c2c380570096)) (q (w 0x16401583150b1e 0x164111821f0052 0xae33184dc8053 0x12e28081ff0b2d) (w 0x18e201fc03f01bd 0x5ec0d9817b036a 0x6bc1fe4057808e 0xbb4177844880b3))) (q (q (w 0x176213829480b7 0x160c10f817b0b61 0xa1c1cf409380b2 0xa94237848d0676) (w 0x5402a807c8133 0x1f606f817301ba 0x108c03e803d0995 0xffc12180990812)) (q (w 0x23c178846108c6 0x3d416885c30c22 0x1642c1821f0b62 0xe7203ec6030a4a) (w 0x71c08c815d0d2a 0x127410d81c1038a 0x10dc24680990c72 0x16c42a685c30c22)))) (q (q (q (w 0x180c02c8583043e 0x4dc1528320811f 0x8c423e85390876 0x1e4048802d07da) (w 0x5cc06e817100ee 0x1024211804101be 0x184403e84e9011e 0x3d4175854d0b86)) (q (w 0x1642c1821f0b62 0x662020c6030a4a 0x1de1ea81bf0446 0x160a020c0410c45) (w 0x13403cc059044e 0x87c2d8407d8082 0x1f2047c0590b06 0x132a03ec08f0306))) (q (q (w 0x18d423c8411007e 0x14942eb8623053e 0x8ac041810d00ea 0x1642c18285011e) (w 0x1f4265403f8c06 0x13a401f82ef05da 0x160c14286030106 0x149201fc62300b2)) (q (w 0xbb4020407d81ea 0x1e42b3860305de 0x5409a81548083 0x5cc0b88055005a) (w 0x104421480df01ba 0xb40014083833e 0x5cc0b88055002a 0x102421182d901ba))))) (q (q (q (q (w 0x4ec0bc4015808e 0x8c4041822e805b 0x13c03b4055887e 0xb9c17183d904ce) (w 0xcf2027c2fb039e 0x104023805508f2 0x15342e186110a4a 0xa7c2b38093011e)) (q (w 0x13a431186030bae 0x1e401f8285009e 0x23c03e80590b06 0x9dc35a403f8c06) (w 0x13e14f84508083 0x8bc0c881f50265 0x11e4239843f0d0e 0x16614f817b067a))) (q (q (w 0x13042ee80f30a29 0x1e60d581ac80ef 0x142a03ec29f0679 0x1a34187408381e6) (w 0x21c215408f861a 0xfd40c84091810a 0xaa416e80dc8127 0x24c24e403d807a)) (q (w 0x26602382968127 0x2a60c1862b0959 0x147c2fe80ef09c9 0x1ad417e808a815b) (w 0xb6433b80988117 0x3161a485fa815f 0x3660e4828d0c01 0x7c2071c3170491)))) (q (q (q (w 0x12c2073c24f0d6a 0xee41d640ed82f6 0x3d600382b281df 0xf207bc0f30639) (w 0xbec18c403d82fa 0x75c0e8800881f3 0x3f61de812281f7 0x3fe0fd81870c81)) (q (w 0x14c36e816702ed 0x59c36e41058cd6 0x1ec012410d80a6 0x46617a81b080f7) (w 0x48e2e483170bb1 0x166a094c1fb0581 0x87c153412b853e 0xa7c2d040c7818e))) (q (q (w 0x9ec294412d8b5e 0x18408b83b28263 0x9ec171830f0926 0x6e11b82b10036) (w 0x62425283450082 0x8dc18780a503ca 0xc62020c2b10c12 0x9ec03181150d6a)) (q (w 0x294330801d0d5a 0xec41a2818903ca 0xc541ef83b5075a 0x10bc30482b10082) (w 0x97c0ac40418cc6 0x4ce1dc8142822b 0x4d62b884ad0971 0x15d2054c0f10151))))))) (q (q (q (q (q (q (w 0x45419c40f18506 0x11bc117822d0676 0x102c2048403086e 0x1984014411583f2) (w 0x1e0038646826f 0x4cc29881ab00d5 0x1ae0868053083a 0xc22086c14504d9)) (q (w 0x10423841338166 0x18c00340418096 0x1b4a025c4990766 0x4ee12382f3055e) (w 0xc5419380410669 0x35c13b861d046e 0xa7c30482eb0d6a 0xd141c083cb0ba2))) (q (q (w 0xfc0ef82b10096 0x6bc1e682a7078e 0x1a2413786c08083 0x1fc05a80ad026e) (w 0x19d419981310842 0x9f41288315048a 0x18cc18c801b0da6 0xa7c1a280410d3e)) (q (w 0xe040ef85d10096 0x6bc1e682a70562 0xf2c2fe83c7007e 0x6bc1e682a70276) (w 0x131a020c3c7007e 0xc5c28f80b301ee 0x18742e881570bfa 0xa9c020802900d6)))) (q (q (q (w 0xf1c01f83cb079a 0x1ec28f404b835e 0x1040ab82fb0ad2 0x17f42e88381053e) (w 0x6bc1e682a70096 0xf2c056407b8796 0x6bc1e682a705f6 0xebc03c8396815b)) (q (w 0xeec1a2836301de 0x14c1dc83830722 0x2b403d855f0dba 0x12c17586b50bfa) (w 0xf3415385d10052 0xe040ef83c7007e 0x1041e58609035e 0xebc15a838c8083))) (q (q (w 0x12e02983b901de 0x1e61068211001d 0xc3c137831504a9 0xf9c186407b8626) (w 0x117c204826f08de 0x1ee03d80a501ba 0xfa056c4a5007d 0xb1425c405f80be)) (q (w 0x50e01486dc81ef 0x792003c007007d 0xfa0a4c0b303f6 0xec401f414b8562) (w 0x5461d4803e829f 0xfa0aac3b9007d 0x198401f4159856a 0x5761d1834682b7))))) (q (q (q (q (w 0xfa0b0c6dd007d 0x35c01f41638c66 0x59e100803e81af 0xfa0b4c4a7007d) (w 0x19ac01f416b88f6 0x5c618c803e82df 0xfa0bbc2ff007d 0x195401f41798d7a)) (q (w 0x60e1e9803e82fb 0xfa00ec01d007d 0x1a6c01f405380a6 0x6361d184ec830f) (w 0xfa0c7c193007d 0xb4c01f4191869a 0xa6014803e8327 0xfa0cac237007d))) (q (q (w 0x3bc01f41998396 0x3e607c803e81df 0xfa0cec615007d 0x4dc01f401b8036) (w 0x416082803e826f 0xfa098c131007d 0x12c01f40ff81fe 0x1ae035803e8097)) (q (w 0xfa0d1c69f007d 0x3f401f413b8276 0xfe0a1803e81fb 0x1b0a0a1c2eb07ad) (w 0x15ec35a41a5853e 0xde01b82388357 0x20e25c80830aed 0x6b60e881d70019)))) (q (q (q (w 0x462a080f30021 0x5ec21d86870739 0x18c00e41b1893a 0x18e0b480ad0326) (w 0x64e0a586ad0355 0xcea0d5c29f0b01 0x15dc04181ab0d82 0x64c0b182510ae2)) (q (w 0xc3c0ad831504de 0x52c07741938296 0x161436a85448367 0x13c4052850b0366) (w 0x1d404180bb061e 0x15dc175814b05d2 0x2ee2bd806302c6 0x102428580830269))) (q (q (w 0x5c4175833908de 0x64c05280bf02d6 0xc542bd80630106 0x6ac36141358aee) (w 0x5c417585710aee 0x9bc05f825102d6 0x4d40ca830f0176 0x52c2bd808300c6)) (q (w 0x2ec13b83448177 0x5c42bd86b5032a 0xba424d81a2817f 0xc405f852d00c2) (w 0xc60a58195061e 0x20c12880f7009d 0x1a8410b850b0ae2 0xc9409b80a50a16)))))) (q (q (q (q (q (w 0x15dc14f83150296 0xbac2b8857b0062 0x13e2c082f70106 0x102423784310aed) (w 0x15ac28584f10d6e 0x184296836f0262 0x5c401883150106 0x13c2b881a300ea)) (q (w 0xc02d40bf8296 0xce414c80450086 0x11542378291052e 0x65a001c40d0812) (w 0xcec19c868905da 0x1602021c46f0946 0x1614021866d0c52 0x15ac35b84f10652))) (q (q (w 0xc16c8551044a 0x20c2b7852b0af2 0x1d41288031062a 0x96c12e857106da) (w 0x1354028826f02c6 0x2ec08b850b00fe 0x9ec249814f076a 0x5c40d180bf02b6)) (q (w 0xd142bb814b009e 0xe2be84d30176 0xb6a00fc01f0135 0xc6093819d00d2) (w 0x6741a981b90305 0xc5434440318062 0x1161e186088087 0x5dc01940318062)))) (q (q (q (w 0x11422d83c90bbe 0xd5c0908351024e 0xce1aa824b024a 0x1b3c19c81c10285) (w 0x12ac254843f0ca2 0x17bc18b80c50922 0x116c1e485df02ee 0x17ec1a9835706a2)) (q (w 0xc42a781fb0c1e 0x49409381210a66 0x114019860b0b2a 0xd4402281788063) (w 0xc625e803106ae 0xc6018821f0979 0x2aa008c0110835 0x942c240338082))) (q (q (w 0x20c2bb85750ad6 0xbec04640258a16 0x11610f80050112 0x1b22027c031021d) (w 0x87c0028089021a 0x1a2c0d64051808a 0x22408380510146 0xc4022821f000a)) (q (w 0x87c0db802880a3 0x6dc1a2816880b7 0xd402d827b043a 0xe40af804901a6) (w 0x41c11c821f030a 0x16e10f81b68073 0xe400681410d91 0x114083808d0472))))) (q (q (q (q (w 0x2240288071012e 0xe6018821f000a 0x4442648369028d 0x1a60278005043e) (w 0x196413c81130069 0xd40198024806b 0x12406c8069049e 0x84410a8075043e)) (q (w 0x32c11080310406 0x25c046809500e6 0x14406680050112 0x1b22012c039043e) (w 0x3240d680a3028a 0xc40838211009e 0x87c0198036806b 0x76c0444037820e))) (q (q (w 0xd401b821f000a 0x2240228025016e 0x472002c21f000a 0xc417a40258102) (w 0xde01882e0806b 0x32007c031001d 0xc4004400d8062 0xe601886b48013)) (q (w 0xc8a022c03101ad 0xc41fc40498062 0x76018801c809f 0x22a028c0310321) (w 0xc407d40698062 0x1ce01880e680e3 0x1e2044c0310209 0xc408c40798062)))) (q (q (q (w 0x23601881ac8117 0x4ca018c03100c5 0x16f2031c23f047a 0x6bc01940958796) (w 0x115431485ba8067 0x16dc1e485bc812f 0x162427d84f68147 0x1d411181310a22)) (q (w 0x52c2dd84a10832 0x2de04a856f01ea 0xbac26d81030349 0x8f411d817101f2) (w 0x2542b7821f0b3e 0x2ee2e080a30b76 0xd1423280ef0b89 0x52c12080b70b7e))) (q (q (w 0x120c22c84110146 0x8f42dd862908a6 0x16d405d823b0b82 0x254111856e8147) (w 0x18c04b8468812b 0x28c2dc823d0476 0x17042da80950b12 0xf0c2de40638a22)) (q (w 0x1114060406380c6 0x59c0cc40958622 0x28e1c88160812f 0x53a05bc2230701) (w 0x7fc23f83b5074a 0x13c18a86250026 0xbac01c8277012a 0x152400582e30d4a)))))))) (q (q (q (q (q (q (w 0x19c03280610c1a 0x180407480bd0b36 0x18c29180b50a0a 0xf0c0c78345034e) (w 0x142009c3810c32 0x4c0d3838109f2 0x9e03180268027 0x52027c06300a9)) (q (w 0x18c08a401580c6 0x29420480dc80a3 0x2c0024055886e 0x2e079803c800b) (w 0xc60db803109dd 0xc3a01ec3c9018d 0x1740b940618296 0x125c1d0835d06b6))) (q (q (w 0x18e112804c80bb 0x18fa032c29f00f5 0xb204ac31708ae 0x8c403e819f04c2) (w 0xb621b846f045e 0x2ce2d280b30b0d 0x2d604080050235 0x394106811f0471)) (q (w 0x88407080eb03a2 0x1c400f80088177 0x14008401f8102 0x1c607280eb00fe) (w 0xd404e801705cd 0xd6040801f0076 0x75c04d813f0471 0x22c0d4803680ff)))) (q (q (q (w 0x19c03f800f0076 0xbc01a80710022 0x3ac07080d101aa 0x27a007c0bb01ca) (w 0xd60eb802f85f6 0x84400f807100f2 0x3ac05d80e5001e 0x234017403781c2)) (q (w 0x7c03880370022 0x2ec072800f0422 0x82007c0e101d6 0xb9a010c2f90102) (w 0x1c404e802f84d2 0x38402482f90042 0x3e00780e501d6 0x8a010c2f9005d))) (q (q (w 0x3ac0708021006a 0x76c04d402180e2 0x3ac07080710042 0x33c10e80c28043) (w 0x7c108800f02ca 0x8407280e10176 0x76c11c400f81d6 0x8400f8211001e)) (q (w 0x2ec07280eb01c2 0x240068010801f 0x76c05a866e8013 0x432006c2fb0d92) (w 0x4605082e7002e 0x2400880050049 0xbec0ed86c9001a 0x3c03780bb01c2))))) (q (q (q (q (w 0x1609e80e501d6 0x8ba004c21f0201 0x18c42f5400d83ee 0x46009842a801f) (w 0x5e085810902e9 0x7e0ba80ed02e5 0x123414f802d0741 0x142006c437001a)) (q (w 0x142404780a7062a 0x152430680130a0a 0x4e023807b053e 0x1a2417583150035) (w 0x127409c401b80fa 0x8a2010c409086e 0x13a011c151037e 0x2a2012c429002e))) (q (q (w 0x1314302860103f6 0x3e2c885cb001e 0x1a016c12b0b15 0xf0c2cb4007810a) (w 0x150c0bd800c805f 0x53420483c309f2 0xd60c6802f0272 0xde138831702a5)) (q (w 0xd601a83c30be1 0x125401dc17b00b9 0xb409c859b0b16 0xe4035402d8b2e) (w 0x12631280398146 0xa7c0bd805d0019 0x3fc21280170092 0x534023840d0812)))) (q (q (q (w 0x1b6c02f8438802f 0x5ec01c85d903f6 0x89c02680170baa 0x38c20740178052) (w 0xbac02c81a68093 0x554113806b009a 0x158412483150092 0xd40168017018e)) (q (w 0xd840008616802f 0x109422a801f00da 0x1340a68047081a 0x601681af044e) (w 0x1acc0a4819b0315 0x10fc20883ef0d9e 0x4a4255818102fe 0x48c0fd84750922))) (q (q (w 0x174c2ea85cd0bb2 0x6c41b18182803f 0xe0c0fa81cd009a 0xfc0298089044e) (w 0xa400085d5003e 0xb41a28187035e 0x12404b806a8003 0x40638249062a)) (q (w 0xd400b8345005a 0x4e4023803a8003 0x17c415b85c90bea 0xe400740018002) (w 0xf0c1e480c70052 0x107a007c0010bfa 0x180409c843302f6 0x16442f5800f0bfe)))))) (q (q (q (q (q (w 0x3e0db80018002 0x7ec18b805f06e9 0xe41bd83810abe 0x55c05584ef0052) (w 0xda00bc001001e 0x4041bd855f066e 0xd14014804b0082 0x3c0ab84ef0156)) (q (w 0x41f18001002e 0x2c414082748003 0x190c149844f0d12 0x19b400a847901ba) (w 0x3401284090846 0x89c026804702f6 0xf0c27c86070a86 0x634000802f0602))) (q (q (w 0x52c032859a801b 0x3e0238597007a 0x1a4057825102c5 0x1ab41378075010e) (w 0x560a58313003a 0x9440ca826f0131 0x24403982e9064e 0x115400980b90022)) (q (w 0x5405280dd081a 0x52c003813b00ca 0x69a007c00f008e 0x31c0238273053e) (w 0x34113804d001e 0x9f41e8400f8002 0x460a58155008a 0x14dc20581310055)))) (q (q (q (w 0x1d4043831501be 0x294283801d00c2 0x4c01080dc8027 0x162c2ec81fb0baa) (w 0x9c09885d28027 0x89c043804d0a6e 0x17340528507003a 0x442ec80070b16)) (q (w 0x641e78022802f 0x128417180ad029e 0x36c0f280750312 0x5b421b83f7085a) (w 0x5c113804d093a 0x442ec81fb0026 0x162c0a580070baa 0x3400785d1007a))) (q (q (w 0x3e1b3800d8002 0x10cc00a80550939 0x18140fd8227009a 0x172c2c880070022) (w 0x3c2fe803d0c02 0xc2003c001001a 0x36003800102ba 0x20c00283cd00ed)) (q (w 0xd1410f8030800b 0xe1400584b8801f 0x15dc02680090b0a 0x87c2c0800f01e2) (w 0x5bc0ac812e8013 0x2407e84ef01de 0xcc02d8345043e 0x87c00140098442))))) (q (q (q (q (w 0x25401c855e8017 0x15d419b82d50052 0x15dc02d804d0016 0x87c01980090442) (w 0x87c002821f09de 0x160f0821f0156 0x2601c80110051 0x582005c0050279)) (q (w 0x10f41c186510086 0xc7a007c49d0126 0x14c0be83150706 0x148c289800f03ea) (w 0x122a007c50f0a32 0x342854011800a 0x1409c800d8ada 0xc00040138066))) (q (q (w 0x4e4000c56d0a16 0xe01980050026 0x3601980050019 0x3400280070755) (w 0x14000400d8022 0x52c03240018066 0x16cc04a85a50023 0x159413980c70012)) (q (w 0x143c2d085a7025a 0xc00285870b5e 0x194400d4009801a 0x1b6c0d0843d0a2e) (w 0x5ec0078527096e 0x144c2918519053e 0x400480070a1a 0x260028003001a)))) (q (q (q (w 0x2cc2d2827108bd 0x31a009c0050b42 0x159413980130022 0x16842d385ad025a) (w 0x2400280070b5e 0x6001800d0002 0x1484013800f0a4d 0x146c28785230a32)) (q (w 0x3400180010a1a 0x600580050012 0x18c0004003843a 0x1e1118000800b) (w 0xdea000c0b70001 0x400283c500ae 0x15f419b803a8013 0x242b6857105aa))) (w 0x156c002800107c6 0x1813d000e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2568226 : (runProg 5 (evenMask 217) (s2568226,get4 s2568226 0) p2568226).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h31 h55 h59 h72 h79 h95 h97 h103 h112 h115 h120 h124
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568226 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1513,Z3451,(R (R Z4137 u112 112) u120 120)⟩,⟨Z547,(R u34 Z1910 34),Z3801,Z547⟩,⟨Z795,Z2276,(R Z3955 u115 115),Z795⟩,⟨Z1200,(R (R Z2752 u119 119) u125 125),(R Z4046 u120 120),Z1200⟩⟩,⟨⟨Z176,(R u127 (R u95 Z1588 95) 127),Z3517,Z4161⟩,⟨Z616,Z2020,Z3868,Z616⟩,⟨(R u82 Z909 82),Z2361,(R Z3976 u79 79),(R u82 Z909 82)⟩,⟨(R u18 Z1302 18),(R (R Z2884 u55 55) u64 64),(R Z4067 u103 103),(R u18 Z1302 18)⟩⟩,⟨⟨Z310,(R u34 (R u1 Z1669 1) 34),Z3620,Z310⟩,⟨(R Z665 u79 79),(R u34 Z2132 34),(R Z3907 u72 72),(R Z665 u79 79)⟩,⟨(R u82 Z1009 82),Z2488,(R Z4000 u112 112),(R u82 Z1009 82)⟩,⟨Z1394,(R u124 Z3004 124),(R Z4095 u120 120),Z1394⟩⟩,⟨⟨(R u65 Z443 65),(R u34 Z1813 34),Z3725,(R u65 Z443 65)⟩,⟨Z777,(R Z2218 u111 111),(R Z3931 u112 112),Z777⟩,⟨(R u82 Z1107 82),(R u59 Z2614 59),(R Z4028 u115 115),(R u82 Z1107 82)⟩,⟨Z1455,(R (R Z3201 u61 61) u64 64),(R Z4118 u115 115),Z1455⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1535,Z3460,(R Z4142 u115 115)⟩,⟨(R Z559 u79 79),(R u98 Z1936 98),Z3816,(R Z559 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2302 u47 47) u61 61),(R Z3963 u79 79),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1235,Z2762,Z4051,Z1235⟩⟩,⟨⟨(R u1 Z206 1),(R u95 (R Z1600 u79 79) 95),Z3543,(R u1 Z206 1)⟩,⟨Z622,Z2031,Z3878,Z622⟩,⟨(R u82 (R Z916 u66 66) 82),Z2365,Z3982,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1323 82),Z2947,Z4072,(R u82 Z1323 82)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R u98 Z1739 98),Z3641,(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z703,(R u98 Z2154 98),(R (R Z3914 u72 72) u120 120),Z703⟩,⟨Z1023,(R u34 (R u18 Z2551 18) 34),(R Z4009 u120 120),Z1023⟩,⟨(R u124 Z1424 124),(R u63 (R u59 Z3035 59) 63),(R Z4104 u103 103),(R u124 Z1424 124)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1829 98),Z3738,(R u65 Z452 65)⟩,⟨Z781,(R (R Z2222 u111 111) u123 123),Z3937,Z781⟩,⟨(R u82 Z1121 82),(R u124 Z2693 124),Z4033,(R u82 Z1121 82)⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z3227 u125 125) u128 128),Z4123,(R (R Z1473 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1540,Z3467,Z4147⟩,⟨Z575,(R (R Z1979 u47 47) u55 55),Z3829,Z575⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2326 u111 111) u125 125),(R Z3967 u79 79),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1274,Z2787,(R Z4056 u112 112),Z1274⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1631 u31 31) u64 64),Z3595,(R u65 Z238 65)⟩,⟨Z632,Z2102,(R Z3896 u72 72),Z632⟩,⟨Z970,(R Z2377 u112 112),Z3986,Z970⟩,⟨(R u59 Z1345 59),(R (R Z2961 u123 123) u125 125),Z4076,(R u59 Z1345 59)⟩⟩,⟨⟨Z406,Z1746,Z3680,Z406⟩,⟨Z720,(R u59 Z2173 59),(R Z3919 u79 79),Z720⟩,⟨Z1071,(R u98 (R u82 Z2577 82) 98),Z4017,Z1071⟩,⟨Z1432,(R (R u124 (R Z3118 u123 123) 124) u128 128),(R (R Z4108 u103 103) u115 115),Z1432⟩⟩,⟨⟨Z497,Z1866,Z3759,Z497⟩,⟨Z785,(R Z2247 u60 60),Z3944,Z785⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2722 u55 55) u61 61),(R Z4038 u103 103),(R (R Z1153 u31 31) u55 55)⟩,⟨(R u95 Z1487 95),Z3327,(R Z4127 u115 115),(R u95 Z1487 95)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1546,Z3493,(R (R Z4154 u115 115) u120 120)⟩,⟨Z597,Z2013,Z3848,Z597⟩,⟨(R u18 (R Z900 u2 2) 18),Z2333,(R (R Z3972 u79 79) u112 112),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1286,(R Z2805 u120 120),Z4060,Z1286⟩⟩,⟨⟨Z281,(R Z1658 u128 128),Z3615,Z281⟩,⟨Z653,(R Z2112 u97 97),(R Z3901 u72 72),Z653⟩,⟨(R u18 Z981 18),(R (R Z2458 u47 47) u64 64),Z3996,(R u18 Z981 18)⟩,⟨(R u95 Z1368 95),(R u124 Z2992 124),Z4083,(R u95 Z1368 95)⟩⟩,⟨⟨(R u1 Z421 1),Z1781,Z3688,(R u1 Z421 1)⟩,⟨(R Z746 u47 47),(R u59 Z2186 59),Z3925,(R Z746 u47 47)⟩,⟨(R u18 Z1088 18),(R u59 Z2596 59),Z4023,(R u18 Z1088 18)⟩,⟨(R u124 Z1438 124),(R (R u124 (R Z3122 u123 123) 124) u128 128),(R Z4113 u103 103),(R u124 Z1438 124)⟩⟩,⟨⟨Z517,Z1887,Z3764,Z517⟩,⟨Z790,Z2258,(R Z3949 u103 103),Z790⟩,⟨Z1190,(R (R Z2747 u119 119) u125 125),Z4042,Z1190⟩,⟨Z1503,Z3339,(R Z4133 u112 112),Z1503⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1529,Z3452,(R Z4138 u112 112)⟩,⟨Z548,(R u34 Z1917 34),Z3803,Z548⟩,⟨Z796,(R (R Z2297 u47 47) u61 61),Z3956,Z796⟩,⟨Z1202,Z2753,Z4047,Z1202⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),(R u127 (R u95 Z1592 95) 127),Z3536,(R Z4162 u120 120)⟩,⟨Z617,Z2021,Z3873,Z617⟩,⟨(R u82 Z910 82),Z2362,(R (R Z3977 u79 79) u120 120),(R u82 Z910 82)⟩,⟨(R u18 Z1303 18),Z2912,Z4068,(R u18 Z1303 18)⟩⟩,⟨⟨Z315,(R u34 (R Z1729 u2 2) 34),Z3632,Z315⟩,⟨(R Z670 u79 79),(R u34 Z2137 34),(R Z3908 u72 72),(R Z670 u79 79)⟩,⟨(R u82 Z1011 82),Z2512,(R Z4005 u115 115),(R u82 Z1011 82)⟩,⟨Z1400,(R u63 (R u59 Z3029 59) 63),Z4097,Z1400⟩⟩,⟨⟨(R u65 Z446 65),Z1824,Z3729,(R u65 Z446 65)⟩,⟨Z778,(R (R Z2219 u111 111) u123 123),Z3933,Z778⟩,⟨(R u82 Z1109 82),Z2647,Z4029,(R u82 Z1109 82)⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z3224 u125 125) u128 128),Z4119,(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1536,Z3462,Z4144⟩,⟨(R Z560 u79 79),(R u98 Z1937 98),Z3823,(R Z560 u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2307,(R Z3964 u79 79),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1259,Z2768,(R Z4053 u103 103),Z1259⟩⟩,⟨⟨(R u1 Z207 1),Z1606,Z3553,(R u1 Z207 1)⟩,⟨Z624,Z2064,Z3879,Z624⟩,⟨Z935,Z2374,Z3983,Z935⟩,⟨(R u82 Z1325 82),Z2948,(R Z4073 u115 115),(R u82 Z1325 82)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R u98 Z1740 98),Z3652,(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z714,(R u98 Z2157 98),(R Z3915 u72 72),Z714⟩,⟨Z1038,(R u34 (R u18 Z2557 18) 34),(R Z4010 u120 120),Z1038⟩,⟨(R u124 Z1427 124),(R u63 (R u59 Z3036 59) 63),(R (R Z4105 u103 103) u112 112),(R u124 Z1427 124)⟩⟩,⟨⟨Z471,(R u98 Z1839 98),Z3741,Z471⟩,⟨Z782,Z2223,Z3939,Z782⟩,⟨Z1129,(R (R Z2696 u115 115) u120 120),Z4034,Z1129⟩,⟨(R u95 Z1474 95),(R Z3228 u125 125),(R Z4124 u112 112),(R u95 Z1474 95)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1541,Z3488,Z4148⟩,⟨Z579,(R (R Z1982 u47 47) u55 55),Z3830,Z579⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2328 u111 111) u125 125),(R (R Z3969 u79 79) u103 103),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1277,Z2788,Z4057,Z1277⟩⟩,⟨⟨(R u65 Z239 65),(R u95 Z1634 95),Z3596,(R u65 Z239 65)⟩,⟨Z634,Z2103,(R (R Z3897 u72 72) u79 79),Z634⟩,⟨(R u18 Z971 18),(R Z2381 u112 112),Z3988,(R u18 Z971 18)⟩,⟨(R u59 Z1350 59),(R (R Z2964 u123 123) u125 125),Z4078,(R u59 Z1350 59)⟩⟩,⟨⟨(R u1 Z408 1),Z1752,Z3682,(R u1 Z408 1)⟩,⟨Z721,(R u59 Z2178 59),Z3922,Z721⟩,⟨(R u18 Z1077 18),(R u98 (R u82 Z2583 82) 98),Z4018,(R u18 Z1077 18)⟩,⟨(R u124 Z1433 124),(R (R u124 (R Z3119 u123 123) 124) u128 128),(R Z4109 u103 103),(R u124 Z1433 124)⟩⟩,⟨⟨Z498,Z1874,Z3761,Z498⟩,⟨Z786,(R u124 Z2252 124),Z3945,Z786⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2724 u55 55) u61 61),Z4039,(R (R Z1154 u31 31) u55 55)⟩,⟨(R Z1498 u125 125),Z3328,Z4128,(R Z1498 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1547,Z3495,(R Z4155 u115 115)⟩,⟨Z612,Z2016,Z3849,Z612⟩,⟨(R u82 Z901 82),Z2341,(R Z3973 u79 79),(R u82 Z901 82)⟩,⟨(R u18 Z1290 18),(R (R Z2880 u55 55) u64 64),(R Z4061 u120 120),(R u18 Z1290 18)⟩⟩,⟨⟨Z293,(R u34 (R u1 Z1663 1) 34),Z3617,Z293⟩,⟨Z654,(R u34 Z2119 34),(R Z3902 u72 72),Z654⟩,⟨(R u18 Z985 18),(R (R Z2459 u47 47) u64 64),Z3997,(R u18 Z985 18)⟩,⟨Z1370,(R u124 Z2995 124),(R Z4085 u112 112),Z1370⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z1795 u97 97) u103 103) u115 115),Z3697,(R u1 Z423 1)⟩,⟨(R (R Z747 u31 31) u47 47),(R u59 Z2190 59),Z3926,(R (R Z747 u31 31) u47 47)⟩,⟨(R u18 Z1089 18),(R u59 Z2602 59),Z4024,(R u18 Z1089 18)⟩,⟨(R u124 Z1439 124),Z3177,Z4114,(R u124 Z1439 124)⟩⟩,⟨⟨Z518,Z1898,Z3773,Z518⟩,⟨Z792,(R u124 Z2259 124),Z3950,Z792⟩,⟨Z1191,(R (R Z2748 u119 119) u125 125),Z4043,Z1191⟩,⟨Z1504,Z3341,(R Z4134 u112 112),Z1504⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1530,Z3456,(R Z4140 u112 112)⟩,⟨Z554,(R u34 Z1918 34),Z3810,Z554⟩,⟨Z797,(R (R Z2299 u47 47) u61 61),(R Z3957 u120 120),Z797⟩,⟨Z1210,Z2755,Z4049,Z1210⟩⟩,⟨⟨(R u1 Z195 1),(R u127 (R u95 Z1594 95) 127),Z3540,(R Z4164 u120 120)⟩,⟨Z618,Z2025,Z3874,Z618⟩,⟨(R u82 Z912 82),Z2363,(R Z3978 u79 79),(R u82 Z912 82)⟩,⟨(R u82 Z1316 82),(R u59 Z2916 59),Z4069,(R u82 Z1316 82)⟩⟩,⟨⟨Z318,(R u98 Z1735 98),Z3637,Z318⟩,⟨Z694,(R u98 Z2145 98),(R (R Z3909 u72 72) u112 112),Z694⟩,⟨(R u82 Z1012 82),(R (R Z2537 u97 97) u115 115),(R Z4006 u115 115),(R u82 Z1012 82)⟩,⟨Z1406,(R u63 (R u59 Z3030 59) 63),Z4101,Z1406⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1827 98),Z3733,(R u65 Z449 65)⟩,⟨Z779,(R Z2220 u123 123),(R Z3934 u115 115),Z779⟩,⟨(R u82 Z1114 82),Z2653,(R Z4030 u120 120),(R u82 Z1114 82)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z3225 u125 125) u128 128),(R Z4120 u120 120),(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1538,Z3464,(R Z4145 u120 120)⟩,⟨(R Z564 u79 79),(R u98 Z1938 98),Z3826,(R Z564 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2323 u111 111) u125 125),(R Z3965 u79 79),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1265,Z2776,Z4054,Z1265⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1629 u31 31) u64 64),Z3589,(R u1 Z211 1)⟩,⟨Z626,Z2088,Z3881,Z626⟩,⟨Z941,Z2375,Z3984,Z941⟩,⟨(R u82 Z1332 82),(R (R Z2959 u123 123) u125 125),Z4074,(R u82 Z1332 82)⟩⟩,⟨⟨Z361,(R u98 Z1742 98),Z3661,Z361⟩,⟨Z716,(R u98 Z2160 98),(R Z3917 u72 72),Z716⟩,⟨Z1048,(R u34 (R u18 Z2560 18) 34),Z4011,Z1048⟩,⟨(R u124 Z1429 124),(R u63 (R u59 Z3037 59) 63),(R Z4106 u103 103),(R u124 Z1429 124)⟩⟩,⟨⟨Z472,(R u98 Z1841 98),Z3756,Z472⟩,⟨Z783,Z2236,(R Z3940 u79 79),Z783⟩,⟨Z1132,Z2700,Z4035,Z1132⟩,⟨Z1478,Z3317,Z4125,Z1478⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1542,Z3489,Z4152⟩,⟨Z593,(R (R Z1983 u47 47) u55 55),Z3831,Z593⟩,⟨(R u82 (R u65 Z864 65) 82),Z2329,(R Z3970 u79 79),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1280,Z2789,Z4058,Z1280⟩⟩,⟨⟨Z244,(R u95 Z1637 95),Z3613,Z244⟩,⟨Z651,Z2106,(R Z3899 u72 72),Z651⟩,⟨(R u18 Z972 18),(R (R Z2456 u47 47) u64 64),Z3991,(R u18 Z972 18)⟩,⟨(R u59 Z1351 59),Z2965,(R Z4079 u103 103),(R u59 Z1351 59)⟩⟩,⟨⟨(R u1 Z417 1),Z1763,Z3684,(R u1 Z417 1)⟩,⟨Z723,(R u59 Z2180 59),Z3923,Z723⟩,⟨(R u18 Z1081 18),(R u98 (R u82 Z2586 82) 98),Z4019,(R u18 Z1081 18)⟩,⟨(R u124 Z1436 124),(R (R u124 (R Z3120 u123 123) 124) u128 128),(R (R Z4110 u103 103) u120 120),(R u124 Z1436 124)⟩⟩,⟨⟨Z512,Z1877,Z3762,Z512⟩,⟨Z787,Z2253,Z3946,Z787⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2726 u55 55) u61 61),Z4040,(R (R Z1155 u31 31) u55 55)⟩,⟨Z1500,Z3335,(R Z4129 u120 120),Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u127 (R u95 Z1583 95) 127),Z3496,(R Z4157 u115 115)⟩,⟨Z613,Z2017,Z3854,Z613⟩,⟨(R u82 Z902 82),Z2343,(R Z3974 u79 79),(R u82 Z902 82)⟩,⟨(R u18 Z1293 18),(R (R Z2881 u55 55) u64 64),Z4064,(R u18 Z1293 18)⟩⟩,⟨⟨Z308,(R u34 (R u1 Z1666 1) 34),Z3618,Z308⟩,⟨Z663,(R u34 Z2125 34),(R Z3903 u72 72),Z663⟩,⟨(R u82 Z1000 82),(R (R Z2460 u47 47) u64 64),Z3998,(R u82 Z1000 82)⟩,⟨(R u95 Z1373 95),Z2998,(R Z4091 u115 115),(R u95 Z1373 95)⟩⟩,⟨⟨(R u1 Z424 1),Z1799,Z3703,(R u1 Z424 1)⟩,⟨(R (R Z748 u31 31) u47 47),Z2198,(R Z3928 u103 103),(R (R Z748 u31 31) u47 47)⟩,⟨(R u18 Z1094 18),(R u59 Z2603 59),(R Z4025 u112 112),(R u18 Z1094 18)⟩,⟨Z1441,(R (R Z3198 u61 61) u64 64),(R Z4115 u112 112),Z1441⟩⟩,⟨⟨Z536,(R (R Z1900 u97 97) u103 103),Z3793,Z536⟩,⟨Z793,(R u124 Z2265 124),Z3951,Z793⟩,⟨Z1192,(R (R Z2750 u119 119) u125 125),(R Z4044 u115 115),Z1192⟩,⟨Z1507,Z3399,(R (R Z4135 u112 112) u115 115),Z1507⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1533,Z3458,(R Z4141 u115 115)⟩,⟨Z558,(R u34 Z1922 34),Z3813,Z558⟩,⟨Z815,(R (R Z2300 u47 47) u61 61),(R Z3962 u79 79),Z815⟩,⟨(R (R Z1231 u72 72) u120 120),Z2761,Z4050,(R (R Z1231 u72 72) u120 120)⟩⟩,⟨⟨(R u1 Z205 1),(R u127 (R u95 Z1597 95) 127),Z3542,(R u1 Z205 1)⟩,⟨Z621,Z2028,Z3875,Z621⟩,⟨(R u82 Z914 82),Z2364,(R Z3980 u79 79),(R u82 Z914 82)⟩,⟨(R u82 Z1319 82),Z2946,(R Z4070 u112 112),(R u82 Z1319 82)⟩⟩,⟨⟨Z320,(R u98 Z1736 98),Z3639,Z320⟩,⟨Z695,(R u98 Z2148 98),(R (R Z3912 u72 72) u115 115),Z695⟩,⟨Z1021,(R (R Z2538 u97 97) u115 115),Z4007,Z1021⟩,⟨Z1411,(R u63 (R u59 Z3031 59) 63),(R Z4103 u103 103),Z1411⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1828 98),Z3735,(R u65 Z450 65)⟩,⟨Z780,(R (R Z2221 u111 111) u123 123),(R Z3936 u120 120),Z780⟩,⟨(R u82 Z1120 82),(R Z2671 u60 60),Z4031,(R u82 Z1120 82)⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z3226 u125 125) u128 128),Z4121,(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1539,Z3465,(R Z4146 u120 120)⟩,⟨Z565,(R u98 Z1948 98),Z3827,Z565⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2325 u111 111) u125 125),(R Z3966 u79 79),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1268,Z2778,Z4055,Z1268⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1630 u31 31) u64 64),Z3591,(R u65 Z225 65)⟩,⟨Z628,Z2093,(R Z3895 u72 72),Z628⟩,⟨(R Z969 u115 115),(R Z2376 u112 112),Z3985,(R Z969 u115 115)⟩,⟨Z1341,(R (R Z2960 u123 123) u125 125),(R Z4075 u120 120),Z1341⟩⟩,⟨⟨Z377,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3670,Z377⟩,⟨Z718,Z2170,Z3918,Z718⟩,⟨Z1064,(R u34 (R u18 Z2561 18) 34),Z4016,Z1064⟩,⟨(R u124 Z1430 124),(R u124 Z3113 124),(R Z4107 u103 103),(R u124 Z1430 124)⟩⟩,⟨⟨Z486,Z1852,Z3758,Z486⟩,⟨Z784,Z2241,Z3943,Z784⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2721 u55 55) u61 61),Z4036,(R (R Z1151 u31 31) u55 55)⟩,⟨(R u95 Z1484 95),Z3318,Z4126,(R u95 Z1484 95)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1545,Z3491,(R Z4153 u115 115)⟩,⟨Z594,(R (R Z1984 u47 47) u55 55),Z3832,Z594⟩,⟨(R u82 (R u65 Z866 65) 82),Z2332,(R Z3971 u79 79),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1282,(R Z2802 u120 120),(R Z4059 u115 115),Z1282⟩⟩,⟨⟨Z247,(R u95 Z1640 95),Z3614,Z247⟩,⟨Z652,Z2109,(R Z3900 u72 72),Z652⟩,⟨(R u18 Z974 18),(R Z2457 u47 47),(R Z3994 u103 103),(R u18 Z974 18)⟩,⟨(R u59 Z1361 59),(R Z2989 u60 60),Z4081,(R u59 Z1361 59)⟩⟩,⟨⟨(R u1 Z420 1),Z1765,Z3686,(R u1 Z420 1)⟩,⟨Z726,(R u59 Z2184 59),Z3924,Z726⟩,⟨(R u18 Z1087 18),(R u98 (R u82 Z2587 82) 98),(R Z4022 u103 103),(R u18 Z1087 18)⟩,⟨Z1437,(R u124 (R Z3121 u123 123) 124),(R Z4111 u103 103),Z1437⟩⟩,⟨⟨Z513,Z1886,Z3763,Z513⟩,⟨Z789,(R u124 Z2257 124),Z3947,Z789⟩,⟨Z1182,Z2733,(R Z4041 u112 112),Z1182⟩,⟨Z1502,Z3337,Z4132,Z1502⟩⟩⟩,⟨⟨⟨Z175,(R u127 (R u95 Z1586 95) 127),Z3500,(R Z4158 u120 120)⟩,⟨Z614,Z2019,Z3866,Z614⟩,⟨(R u82 Z907 82),Z2345,(R (R Z3975 u79 79) u115 115),(R u82 Z907 82)⟩,⟨(R u18 Z1299 18),(R (R Z2883 u55 55) u64 64),Z4065,(R u18 Z1299 18)⟩⟩,⟨⟨Z309,(R u34 (R u1 Z1668 1) 34),Z3619,Z309⟩,⟨Z664,(R u34 Z2131 34),(R (R Z3906 u72 72) u103 103),Z664⟩,⟨(R u82 Z1008 82),(R Z2461 u64 64),(R Z3999 u112 112),(R u82 Z1008 82)⟩,⟨(R Z1391 u123 123),(R u124 Z3003 124),Z4093,(R Z1391 u123 123)⟩⟩,⟨⟨(R u1 Z426 1),(R u34 Z1810 34),Z3704,(R u1 Z426 1)⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z2217 u111 111) u123 123),Z3930,(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z1103 82),(R u59 Z2608 59),Z4027,(R u82 Z1103 82)⟩,⟨Z1447,(R (R Z3200 u61 61) u64 64),Z4117,Z1447⟩⟩,⟨⟨Z542,Z1905,Z3800,Z542⟩,⟨Z794,(R u124 Z2269 124),(R Z3952 u112 112),Z794⟩,⟨Z1197,(R Z2751 u125 125),Z4045,Z1197⟩,⟨Z1510,Z3422,(R Z4136 u112 112),Z1510⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2568226 ok2568226)
