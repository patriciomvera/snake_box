import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2255201 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 129207314800843) (lf 3195139) (lf 1015922)) (node (lf 5570256915) (lf 50033618214931) (lf 3391835) (lf 5570256915)) (node (lf 1400995) (lf 123709890977997) (lf 119857371365406) (lf 1400995)) (node (lf 11437260579666835947542) (lf 62129722712141) (lf 15033172026) (lf 11437260579666835947542))) (node (node (lf 13356032135) (lf 1695823) (lf 3440927) (lf 13356032135)) (node (lf 10671546515) (lf 14295916693) (lf 3457387) (lf 10671546515)) (node (lf 92370185240710) (lf 6375989279) (lf 13825761358) (lf 92370185240710)) (node (lf 614467) (lf 7449927727) (lf 15369617486) (lf 614467))) (node (node (lf 13624500363) (lf 114363102478478) (lf 3506479) (lf 13624500363)) (node (lf 50031738707979) (lf 53332287348821) (lf 3416479) (lf 50031738707979)) (node (lf 129204361715851) (lf 15302680738) (lf 1335420) (lf 129204361715851)) (node (lf 56630151012359) (lf 2007157) (lf 14630559834) (lf 56630151012359))) (node (node (lf 87420906365067) (lf 123709085573321) (lf 3260741) (lf 87420906365067)) (node (lf 86441664369572614550798350) (lf 104576584825607806998102042) (lf 9664380944) (lf 86441664369572614550798350)) (node (lf 1974447) (lf 62129454243913) (lf 548918) (lf 1974447)) (node (lf 14027399305) (lf 8255135803) (lf 15704342629) (lf 14027399305)))) (node (node (node (lf 1335435) (lf 981897982156300426) (lf 3326211) (lf 1335435)) (node (lf 14161207443) (lf 119860996235410) (lf 3375457) (lf 14161207443)) (node (lf 1384611) (lf 15101305045) (lf 10604036126) (lf 1384611)) (node (lf 32439015923739) (lf 68726792233005) (lf 15704342586) (lf 32439015923739))) (node (node (lf 1812062219) (lf 61028331806791) (lf 3178789) (lf 1812062219)) (node (lf 118757323341960) (lf 48934106587207) (lf 3482023) (lf 118757323341960)) (node (lf 1384615) (lf 106390194929471084095537232) (lf 14631067738) (lf 1384615)) (node (lf 1679561) (lf 13577380161132323242088) (lf 13825359950) (lf 1679561))) (node (node (lf 25840603766799) (lf 53331750412365) (lf 3473719) (lf 25840603766799)) (node (lf 14698143899) (lf 15101272277) (lf 3383707) (lf 14698143899)) (node (lf 1433647) (lf 958565) (lf 113261375242286) (lf 1433647)) (node (lf 13423403142) (lf 16443539668) (lf 131956025983066) (lf 13423403142))) (node (node (lf 96217938911371) (lf 132505178595473) (lf 3162443) (lf 96217938911371)) (node (lf 87421510402190) (lf 990912328639266970) (lf 9664512016) (lf 87421510402190)) (node (lf 1974417) (lf 16175145161) (lf 15033172022) (lf 1974417)) (node (lf 58829174317131) (lf 1056879) (lf 933989) (lf 58829174317131)))) (node (node (node (lf 2617368583) (lf 6241787981) (lf 3514795) (lf 2617368583)) (node (lf 1237015) (lf 5973385299) (lf 3539297) (lf 1237015)) (node (lf 30239724216359) (lf 6510338135) (lf 10604216350) (lf 30239724216359)) (node (lf 94905178124557991190806554) (lf 7584211051) (lf 704579) (lf 94905178124557991190806554))) (node (node (lf 5033385995) (lf 43435743043599) (lf 3211559) (lf 5033385995)) (node (lf 14496727176) (lf 52232641470487) (lf 3539315) (lf 14496727176)) (node (lf 32438747504683) (lf 15101296856) (lf 1335398) (lf 32438747504683)) (node (lf 1876181) (lf 16175145169) (lf 827478) (lf 1876181))) (node (node (lf 43432789794827) (lf 62127843434513) (lf 3309881) (lf 43432789794827)) (node (lf 120407194820747) (lf 1777865) (lf 3506559) (lf 120407194820747)) (node (lf 61026049777679) (lf 2007269) (lf 11677769774) (lf 61026049777679)) (node (lf 5973352521) (lf 8389615723) (lf 15369764960) (lf 5973352521))) (node (node (lf 113810124955783) (lf 123709085524113) (lf 3490127) (lf 113810124955783)) (node (lf 87421510402190) (lf 120410617757850) (lf 9664692240) (lf 87421510402190)) (node (lf 32439284424723) (lf 109412288176133265261609002) (lf 15704342582) (lf 32439284424723)) (node (lf 58829174300683) (lf 909375) (lf 16107044966) (lf 58829174300683)))) (node (node (node (lf 10134610055) (lf 15906480331) (lf 3244303) (lf 10134610055)) (node (lf 30238650327047) (lf 7852466261) (lf 3424615) (lf 30238650327047)) (node (lf 56628540203047) (lf 6376087631) (lf 1335350) (lf 56628540203047)) (node (lf 4228309039) (lf 7449960551) (lf 13825130574) (lf 4228309039))) (node (node (lf 11476787339) (lf 100949364644900102929432590) (lf 3359023) (lf 11476787339)) (node (lf 32437673615371) (lf 12617996333166656897046) (lf 3187075) (lf 32437673615371)) (node (lf 58827831894059) (lf 106993846205060452603936802) (lf 16107462768) (lf 58827831894059)) (node (lf 43435608825863) (lf 13651140117479000129618) (lf 16107044950) (lf 43435608825863))) (node (node (lf 43433863536647) (lf 62128917192721) (lf 3522875) (lf 43433863536647)) (node (lf 1302559) (lf 50033349713947) (lf 95667175669776) (lf 1302559)) (node (lf 91277957943849737030778894) (lf 13208364209916567371814) (lf 131953073193006) (lf 91277957943849737030778894)) (node (lf 15638012103) (lf 8255332443) (lf 15033319520) (lf 15638012103))) (node (node (lf 1187857) (lf 8855446076609772716176) (lf 3424599) (lf 1187857)) (node (lf 352291) (lf 68725987057755) (lf 10603642910) (lf 352291)) (node (lf 7852171315) (lf 129758144315562) (lf 548922) (lf 7852171315)) (node (lf 99740291233316286277107722) (lf 8658067553) (lf 15704408170) (lf 99740291233316286277107722))))) (node (node (node (node (lf 1138823) (lf 120410416439435) (lf 3227907) (lf 1138823)) (node (lf 5570453523) (lf 63227757748243) (lf 3440987) (lf 5570453523)) (node (lf 1859747) (lf 15101305051) (lf 123155906297886) (lf 1859747)) (node (lf 11437260579666835849238) (lf 62129722712109) (lf 827450) (lf 11437260579666835849238))) (node (node (lf 13490069641) (lf 44535523139655) (lf 3490079) (lf 13490069641)) (node (lf 10671546503) (lf 14832836821) (lf 3285391) (lf 10671546503)) (node (lf 3825541159) (lf 53332555800657) (lf 704547) (lf 3825541159)) (node (lf 680003) (lf 7449731119) (lf 13825261646) (lf 680003))) (node (node (lf 1171471) (lf 114363102445710) (lf 3522863) (lf 1171471)) (node (lf 10404369013426299748362) (lf 53332287348809) (lf 3506557) (lf 10404369013426299748362)) (node (lf 95668988559498) (lf 827491) (lf 11677384750) (lf 95668988559498)) (node (lf 56630687883271) (lf 68727329415253) (lf 15369715802) (lf 56630687883271))) (node (node (lf 87420906365063) (lf 132505178595529) (lf 3293509) (lf 87420906365063)) (node (lf 86441664369572614550765582) (lf 121510733439179) (lf 119856431841296) (lf 86441664369572614550765582)) (node (lf 1384593) (lf 62129454243881) (lf 13825065014) (lf 1384593)) (node (lf 14564270217) (lf 68727329366109) (lf 15705350250) (lf 14564270217)))) (node (node (node (lf 1335443) (lf 1053962173263995018) (lf 3416479) (lf 1335443)) (node (lf 14161240211) (lf 14228807826) (lf 3408225) (lf 14161240211)) (node (lf 1876137) (lf 15101305037) (lf 128653464518686) (lf 1876137)) (node (lf 11585104751532957909034) (lf 132507057873101) (lf 16107044922) (lf 11585104751532957909034))) (node (node (lf 2885804043) (lf 44535523106831) (lf 3227941) (lf 2885804043)) (node (lf 14496743572) (lf 48934106587159) (lf 3391859) (lf 14496743572)) (node (lf 1384585) (lf 106390194929471084095537184) (lf 15033172003) (lf 1384585)) (node (lf 1745097) (lf 13577380161132323242064) (lf 13825441870) (lf 1745097))) (node (node (lf 43432789811215) (lf 53331750412361) (lf 3506487) (lf 43432789811215)) (node (lf 14698111123) (lf 1777877) (lf 3408255) (lf 14698111123)) (node (lf 25841409253391) (lf 1876195) (lf 11677646894) (lf 25841409253391)) (node (lf 5436416071) (lf 1908953) (lf 14630666330) (lf 5436416071))) (node (node (lf 113810124955787) (lf 132506252353741) (lf 3244363) (lf 113810124955787)) (node (lf 10671571094) (lf 120960977617050) (lf 128652524994576) (lf 10671571094)) (node (lf 32439284441139) (lf 1080992018976014504) (lf 827446) (lf 32439284441139)) (node (lf 58829979623499) (lf 1007727) (lf 1876082) (lf 58829979623499)))) (node (node (node (lf 4764852231) (lf 7315628109) (lf 3547567) (lf 4764852231)) (node (lf 30238650327059) (lf 6241820755) (lf 3309923) (lf 30238650327059)) (node (lf 56628003282983) (lf 6510338127) (lf 11677319203) (lf 56628003282983)) (node (lf 4228341815) (lf 7584211047) (lf 835651) (lf 4228341815))) (node (node (lf 5033517067) (lf 100949364644900102929465414) (lf 3309863) (lf 5033517067)) (node (lf 1269787) (lf 47834326425623) (lf 3309941) (lf 1269787)) (node (lf 58827026571307) (lf 15101296848) (lf 15704342563) (lf 58827026571307)) (node (lf 125358554317000) (lf 132506990739664) (lf 1876054) (lf 125358554317000))) (node (node (lf 43433863536651) (lf 53331750395921) (lf 3391803) (lf 43433863536651)) (node (lf 1269909) (lf 1794139) (lf 3539327) (lf 1269909)) (node (lf 11142328850567594852390) (lf 57731273482279) (lf 15369355310) (lf 11142328850567594852390)) (node (lf 7047094345) (lf 8389615707) (lf 15033221216) (lf 7047094345))) (node (node (lf 113811198697607) (lf 132506252353681) (lf 3277139) (lf 113811198697607)) (node (lf 53328528793617) (lf 1810525) (lf 10603487262) (lf 53328528793617)) (node (lf 63225878470707) (lf 109412288176132714901618730) (lf 16107044918) (lf 63225878470707)) (node (lf 58829979607051) (lf 778303) (lf 933990) (lf 58829979607051)))) (node (node (node (lf 13355835527) (lf 14832771277) (lf 3244315) (lf 13355835527)) (node (lf 47830836371463) (lf 14564368595) (lf 3457383) (lf 47830836371463)) (node (lf 56628003266567) (lf 6376087583) (lf 475171) (lf 56628003266567)) (node (lf 4228309023) (lf 7449960527) (lf 119860592590926) (lf 4228309023))) (node (node (lf 13624270987) (lf 100949364644899552838074382) (lf 3408175) (lf 13624270987)) (node (lf 50029859659787) (lf 12617996333166656798742) (lf 3219847) (lf 50029859659787)) (node (lf 58827026554891) (lf 106994141352965631956762658) (lf 933923) (lf 58827026554891)) (node (lf 56630687899719) (lf 13651140117479000129586) (lf 933974) (lf 56630687899719))) (node (node (lf 43433863667727) (lf 123709085573325) (lf 3350935) (lf 43433863667727)) (node (lf 18144022454287) (lf 104576584825608357357961290) (lf 9664118800) (lf 18144022454287)) (node (lf 96218677297294) (lf 13208364209916567142438) (lf 11677876270) (lf 96218677297294)) (node (lf 13490512009) (lf 8255332411) (lf 15033401440) (lf 13490512009))) (node (node (lf 1812127763) (lf 1728595) (lf 3490135) (lf 1812127763)) (node (lf 417827) (lf 68725987057749) (lf 10603675678) (lf 417827)) (node (lf 7852204085) (lf 129207784521898) (lf 13825065018) (lf 7852204085)) (node (lf 120410416455883) (lf 8657969249) (lf 15704490090) (lf 120410416455883))))) (node (node (node (node (lf 1335431) (lf 129206509461643) (lf 3260675) (lf 1335431)) (node (lf 14161191059) (lf 102157552558725185994768402) (lf 3490139) (lf 14161191059)) (node (lf 434221) (lf 14832853205) (lf 10604027934) (lf 434221)) (node (lf 11437260579116744491030) (lf 68726792478797) (lf 1876026) (lf 11437260579116744491030))) (node (node (lf 13490266249) (lf 61028331806795) (lf 3522847) (lf 13490266249)) (node (lf 86871553228934) (lf 16443482325) (lf 3375473) (lf 86871553228934)) (node (lf 7046766631) (lf 53332555800609) (lf 1335382) (lf 7046766631)) (node (lf 811075) (lf 1974385) (lf 128656685744206) (lf 811075))) (node (node (lf 25839664226315) (lf 113813011087502) (lf 3408183) (lf 25839664226315)) (node (lf 10671579283) (lf 1549291054346960968) (lf 3539325) (lf 10671579283)) (node (lf 128654337392778) (lf 860261) (lf 11677417518) (lf 128654337392778)) (node (lf 98530627489893313900199942) (lf 68727329415221) (lf 14630568026) (lf 98530627489893313900199942))) (node (node (lf 113810124972175) (lf 132506252353743) (lf 3342661) (lf 113810124972175)) (node (lf 86441664369572064459407374) (lf 120410684874907) (lf 123154966773776) (lf 86441664369572064459407374)) (node (lf 1974441) (lf 13282128667113555558440) (lf 704566) (lf 1974441)) (node (lf 1663051) (lf 14020102025499227619420) (lf 16107044965) (lf 1663051)))) (node (node (node (lf 89070240874630) (lf 5436448843) (lf 3449251) (lf 89070240874630)) (node (lf 1220755) (lf 14631461010) (lf 3490145) (lf 1220755)) (node (lf 15302197410) (lf 1008927827197329612) (lf 131951999451166) (lf 15302197410)) (node (lf 11585104751532957909018) (lf 130307833233612) (lf 933946) (lf 11585104751532957909018))) (node (node (lf 5033287691) (lf 61028331806735) (lf 3260709) (lf 5033287691)) (node (lf 118757323341960) (lf 48934106488855) (lf 3424627) (lf 118757323341960)) (node (lf 1908905) (lf 106390194929471084095471648) (lf 15033720928) (lf 1908905)) (node (lf 1876169) (lf 13577380161132323209296) (lf 14630469718) (lf 1876169))) (node (node (lf 43433863553039) (lf 62128917192783) (lf 3522871) (lf 43433863553039)) (node (lf 14698111115) (lf 15101272265) (lf 3441023) (lf 14698111115)) (node (lf 61026049810471) (lf 1908965) (lf 119858445107246) (lf 61026049810471)) (node (lf 5973286983) (lf 16376463576) (lf 14630748250) (lf 5973286983))) (node (node (lf 113811198697611) (lf 123709085556881) (lf 3342667) (lf 113811198697611)) (node (lf 10671571086) (lf 120960977551514) (lf 131951059927056) (lf 10671571086)) (node (lf 63225610018867) (lf 1925227) (lf 1876022) (lf 63225610018867)) (node (lf 58829979639883) (lf 1007711) (lf 1876092) (lf 58829979639883)))) (node (node (node (lf 9597689991) (lf 14027432139) (lf 3383707) (lf 9597689991)) (node (lf 47830836371475) (lf 7852433491) (lf 3342691) (lf 47830836371475)) (node (lf 56628540153895) (lf 6510338079) (lf 11678277678) (lf 56628540153895)) (node (lf 4228341807) (lf 7584211023) (lf 16107044931) (lf 4228341807))) (node (node (lf 9597722763) (lf 100948774286038799349235726) (lf 3162411) (lf 9597722763)) (node (lf 32437673615379) (lf 52232641372183) (lf 3252619) (lf 32437673615379)) (node (lf 58827831877675) (lf 15101264080) (lf 15704809578) (lf 58827831877675)) (node (lf 1630279) (lf 64329148555347) (lf 835670) (lf 1630279))) (node (node (lf 25840603750407) (lf 62128917192777) (lf 3473723) (lf 25840603750407)) (node (lf 1810581) (lf 51133398278171) (lf 86871082516496) (lf 1810581)) (node (lf 11142328850567594852366) (lf 61029808365639) (lf 11677777966) (lf 11142328850567594852366)) (node (lf 14027399367) (lf 8389615675) (lf 128657893703776) (lf 14027399367))) (node (node (lf 113811198828687) (lf 8265082710607389065360) (lf 3342675) (lf 113811198828687)) (node (lf 158331889238032) (lf 53332555817045) (lf 10940039198) (lf 158331889238032)) (node (lf 63225610002451) (lf 129758144512202) (lf 933942) (lf 63225610002451)) (node (lf 99739700883462732043010058) (lf 14093889000143992897598) (lf 1015910) (lf 99739700883462732043010058)))) (node (node (node (lf 11208417415) (lf 15906513101) (lf 3359007) (lf 11208417415)) (node (lf 47832447049751) (lf 14832804051) (lf 3309929) (lf 47832447049751)) (node (lf 56628540137479) (lf 6376054863) (lf 1335354) (lf 56628540137479)) (node (lf 4228243487) (lf 7449960495) (lf 123159127523406) (lf 4228243487))) (node (node (lf 11476885643) (lf 114912858300559) (lf 3440943) (lf 11476885643)) (node (lf 50031738740763) (lf 12617996332616565440534) (lf 3375485) (lf 50031738740763)) (node (lf 58827831861259) (lf 106994141370980030466244642) (lf 1335410) (lf 58827831861259)) (node (lf 56630687948871) (lf 13651140117478999998514) (lf 1015894) (lf 56630687948871))) (node (node (lf 81605370651179753903570950) (lf 132505178595533) (lf 3547567) (lf 81605370651179753903570950)) (node (lf 17044242358287) (lf 104576584825608357357961242) (lf 9664151568) (lf 17044242358287)) (node (lf 1433769) (lf 13208364209366475784230) (lf 11677958190) (lf 1433769)) (node (lf 14564335817) (lf 8255266907) (lf 835685) (lf 14564335817))) (node (node (lf 5570224147) (lf 63227757764691) (lf 3178841) (lf 5570224147)) (node (lf 811043) (lf 68725987057741) (lf 113260301500446) (lf 811043)) (node (lf 30239992635415) (lf 1941613) (lf 704570) (lf 30239992635415)) (node (lf 129206509478091) (lf 3162371) (lf 16107061360) (lf 129206509478091))))) (node (node (node (node (lf 1204363) (lf 129207314768011) (lf 3293443) (lf 1204363)) (node (lf 10403111059) (lf 102158438020455122562727954) (lf 3318163) (lf 10403111059)) (node (lf 10773348927599370633250) (lf 14832853197) (lf 15369224222) (lf 10773348927599370633250)) (node (lf 171527639564328) (lf 68726792478765) (lf 835642) (lf 171527639564328))) (node (node (lf 900812294115631238) (lf 44535523139599) (lf 3244321) (lf 900812294115631238)) (node (lf 10067542152) (lf 14832803989) (lf 3457393) (lf 10067542152)) (node (lf 7046897705) (lf 53332287299617) (lf 14630469667) (lf 7046897705)) (node (lf 11953940565911115726914) (lf 111225898279995991999184976) (lf 131955220676686) (lf 11953940565911115726914))) (node (node (lf 17043571204103) (lf 1712209) (lf 3424567) (lf 17043571204103)) (node (lf 10671579275) (lf 15101272277) (lf 3359103) (lf 10671579275)) (node (lf 7315234859) (lf 893029) (lf 11677491246) (lf 7315234859)) (node (lf 113812943986823) (lf 13724936101521842143284) (lf 128657491050586) (lf 113812943986823))) (node (node (lf 113811198713999) (lf 123709085573265) (lf 3211591) (lf 113811198713999)) (node (lf 87421577519247) (lf 120960977617098) (lf 15369109520) (lf 87421577519247)) (node (lf 16174620817) (lf 13282160193960214593576) (lf 14630469686) (lf 16174620817)) (node (lf 50033081294923) (lf 14020102025499227553884) (lf 16108003440) (lf 50033081294923)))) (node (node (node (lf 1543626759) (lf 6241755211) (lf 3482023) (lf 1543626759)) (node (lf 1745045) (lf 1744981) (lf 3514795) (lf 1745045)) (node (lf 1368103) (lf 6510338139) (lf 10604134430) (lf 1368103)) (node (lf 11585104751532957843482) (lf 131957302001868) (lf 1015866) (lf 11585104751532957843482))) (node (node (lf 2885902347) (lf 61028197556295) (lf 3309861) (lf 2885902347)) (node (lf 14496743560) (lf 52232641470535) (lf 3506547) (lf 14496743560)) (node (lf 1400875) (lf 106390194929471083827036192) (lf 835619) (lf 1400875)) (node (lf 1745101) (lf 132507057856721) (lf 15033172054) (lf 1745101))) (node (node (lf 25840603750411) (lf 53331750412305) (lf 3277113) (lf 25840603750411)) (node (lf 120407194820755) (lf 1843417) (lf 3473791) (lf 120407194820755)) (node (lf 61026049810447) (lf 1941733) (lf 123156980039726) (lf 61026049810447)) (node (lf 7047028807) (lf 8389615731) (lf 15033213024) (lf 7047028807))) (node (node (lf 96217938911367) (lf 132506252353737) (lf 3457359) (lf 96217938911367)) (node (lf 10671538318) (lf 990912328639266970) (lf 9664610320) (lf 10671538318)) (node (lf 63225878454323) (lf 109412288176133265261609034) (lf 835638) (lf 63225878454323)) (node (lf 50033081278475) (lf 909407) (lf 15704342630) (lf 50033081278475)))) (node (node (node (lf 10134560903) (lf 14832738507) (lf 3211535) (lf 10134560903)) (node (lf 47832446984211) (lf 6241853525) (lf 3408231) (lf 47832446984211)) (node (lf 30239724199943) (lf 6376087639) (lf 442403) (lf 30239724199943)) (node (lf 4228341791) (lf 7584210991) (lf 933955) (lf 4228341791))) (node (node (lf 10403045515) (lf 100949364644900102929465358) (lf 3309867) (lf 10403045515)) (node (lf 50029859659795) (lf 12617996333166656897094) (lf 3449251) (lf 50029859659795)) (node (lf 32438747488267) (lf 63229100089443) (lf 16107044899) (lf 32438747488267)) (node (lf 47834058006599) (lf 64329148424243) (lf 15704342614) (lf 47834058006599))) (node (node (lf 43432789794823) (lf 53331750363153) (lf 3506491) (lf 43432789794823)) (node (lf 120956615032972) (lf 51133398212635) (lf 10939924496) (lf 120956615032972)) (node (lf 11142328850567594819598) (lf 13208364209916567371846) (lf 128654538260526) (lf 11142328850567594819598)) (node (lf 14564270279) (lf 8255332459) (lf 131956428636256) (lf 14564270279))) (node (node (lf 7600842263877932630150) (lf 8855378520966094717072) (lf 3359063) (lf 7600842263877932630150)) (node (lf 319523) (lf 53332555817037) (lf 95668115193886) (lf 319523)) (node (lf 63225878437907) (lf 129758144512170) (lf 1015862) (lf 63225878437907)) (node (lf 99740291179273090748661770) (lf 8658067569) (lf 131957099724906) (lf 99740291179273090748661770)))) (node (node (node (lf 13355901063) (lf 15906611405) (lf 3408159) (lf 13355901063)) (node (lf 47832446984199) (lf 16443416787) (lf 3391851) (lf 47832446984199)) (node (lf 88859811084653856798556166) (lf 6376054815) (lf 13825064995) (lf 88859811084653856798556166)) (node (lf 581699) (lf 7449927759) (lf 13825253454) (lf 581699))) (node (node (lf 13624369291) (lf 114363102478534) (lf 3457327) (lf 13624369291)) (node (lf 50031738707987) (lf 1777753) (lf 3391869) (lf 50031738707987)) (node (lf 90067113590792198824411146) (lf 128658163130530) (lf 1015843) (lf 90067113590792198824411146)) (node (lf 47834057990151) (lf 13651140116928103333938) (lf 123159932829786) (lf 47834057990151))) (node (node (lf 81605370723237347941498886) (lf 114912858316945) (lf 3178821) (lf 81605370723237347941498886)) (node (lf 86441664369572614550798358) (lf 104576584825608357357895706) (lf 113259361976336) (lf 86441664369572614550798358)) (node (lf 1433745) (lf 1908841) (lf 475190) (lf 1433745)) (node (lf 15638077641) (lf 8255266875) (lf 1876070) (lf 15638077641))) (node (node (lf 3422773267) (lf 63228026216531) (lf 3359067) (lf 3422773267)) (node (lf 1368227) (lf 123709890978005) (lf 10603905054) (lf 1368227)) (node (lf 11437260579666835947558) (lf 68727060930667) (lf 14630469690) (lf 11437260579666835947558)) (node (lf 129207314784459) (lf 3187075) (lf 16107143280) (lf 129207314784459))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9341ca83130465 0xe4c1ca85a28c07 0x181e0ee81b28c0b 0x18262f883970aa9) (w 0x18241c983a10ab1 0x1076264841c8c13 0x902305c4b70879 0x2f42c0425f84be)) (q (w 0x10e626484388c1b 0x183e2e280bd0b0d 0xfd2308c41d0911 0x122220ac415098e) (w 0x132426346138992 0xcbc30ac3f50912 0x143412c84d48c2f 0x186e207849a8c33))) (q (q (w 0x804173461d86ba 0x188610a86068c3f 0x188e26384c90949 0x54a312c4130849) (w 0x10e425246278232 0x18a626883f48873 0x10941fa841309a5 0x18ae05180ee884b)) (q (w 0x18b61ee83df0afd 0x18be1c883990be1 0x18c618783110b59 0x18c42d783170b7d) (w 0x18ce05e80e08c63 0x13ec31ac13902a9 0xa6c310463789ee 0xbb417583310666)))) (q (q (q (w 0x18e616683348c43 0x3b231dc2650669 0x1494006463d80ea 0x1906247848c8c7f) (w 0xcd2237c4a908dd 0x123c238464384de 0x111a220c44108e3 0xc5c280440d881a)) (q (w 0x191e0c984fa8c8b 0x114a23fc4c908fd 0x192e20f86498982 0x32294c5290019) (w 0x14b4006464d8a82 0x147628e800c8a5b 0x166a266c4cd07e9 0x16b2327c54d00ea))) (q (q (w 0x10fa328c319063a 0x1ac2ce4653881e 0x1ac00646558a5a 0x195418885250b32) (w 0xc4c18e85ae8cab 0x28432ac6550caf 0x153a32cc0ed01d6 0x152a32dc59d00ea)) (q (w 0x196c188859900ea 0x96e12d81b28cb7 0x197627e831f0b31 0x1974190831d09fd) (w 0x16cc18b85c28cbb 0x1986208844a8cbf 0x108423cc4b708f1 0x11de26484768cc7))))) (q (q (q (q (w 0x32264c40d0841 0x12a426745198a32 0x55c21fc3f5087e 0x110e20984428ccb) (w 0x12fa333c4770911 0x104421144bf8982 0x19a603a80f08847 0x1046208848d0659)) (q (w 0xf92246c06b01d9 0x1494086466b879e 0x117c0d3466d8b66 0x17b42a0810c8cdf) (w 0x17b603480ec8a83 0x140a338c0a101d5 0xcb2339c31f0622 0x130424046758622))) (q (q (w 0x111e30584468cef 0x18b42c483e10b8d 0x13dc0cb85448c17 0x6740ca84fa8c5b) (w 0x191427f462d8c5a 0xc7c18d85ac8c8b 0xe7c27e46458c8a 0x145400646798a12)) (q (w 0x1486290800c8a2b 0x19cc2d7831509fd 0x19ce19b850a862b 0x19ee1cc83930bed) (w 0x38a268c48f09a1 0x103c2534425884a 0x17dc1ce8558894f 0xe5c1c885568cfb)))) (q (q (q (w 0xe742ea467d8cfa 0x8741c7467f8a9e 0x12dc2564681869e 0x159c08c85c4895b) (w 0xe361a7838c8d07 0xd72223c44702b1 0x12ac24d83bf055e 0x1114224840b081e)) (q (w 0x103e25c83fc855f 0x112608380010852 0x1372099c1330276 0x4ee2bd84fb00ca) (w 0x160224dc4c10955 0x4e40ac468582e6 0x176434285688d0f 0x12ac26084968d0b))) (q (q (w 0xac415a83bf06ba 0x612158c3ef07da 0x15a408c82b1055e 0xfbc1f683370d0a) (w 0x196c2d785d507e6 0x174c2ec83150cae 0x18fc0678658855f 0xc542cc807100d6)) (q (w 0xabc18883130c62 0xffc1fe8000855f 0xad60ea81c88563 0x90a1fec0c901d9) (w 0xabc1fe43ff803e 0x902157c3150c62 0x64215ac245056a 0xfb61f983ed02e6)))))) (q (q (q (q (q (w 0xc52209c41308b1 0xc5222cc6310192 0x16d224bc45901da 0xfbc32d81590232) (w 0xc54188831307e6 0x114c205843b025e 0xa2a205c4970086 0xa7407584538112)) (q (w 0x166410082f105da 0x102c1f680b30c62 0xc541888313055e 0x22407543ed825e) (w 0xfb4188857c8817 0xc442dd83110aca 0x8041a0837a87db 0x12ae08c835c892f))) (q (q (w 0x16cc29284970b31 0xfb41888313055e 0x40c1a5834087db 0xfb61f68630892f) (w 0x149601c803b06f5 0x80432a840b05e1 0x195c18a859d00e2 0x116431883ed055e)) (q (w 0xbb414e84528817 0xc54078863105e2 0x1672078c4590816 0x18c407882010cae) (w 0xefa078c2af07da 0x58428642af82e6 0xfb625484a0862b 0x127a205c1730319)))) (q (q (q (w 0x104c0c544538982 0x10e621c815488b3 0x117c234c4b908d1 0x145224fc1a703ea) (w 0x1482250c07100ea 0x33c250854900de 0x3bc07580370c9e 0x18ae038862a8953)) (q (w 0xeaa318c37f07cd 0x12dc24c463f86fe 0x12de18081b28933 0x902327c2a30365) (w 0xbfc25b465580ea 0x96e130825a896f 0x91232bc0c901d5 0x103c22f465980ea))) (q (q (w 0x1122207c1a70002 0xcc222fc16b02e2 0x424006465b853a 0x1a1613781b28213) (w 0x1662344c06101d9 0x1946328859b062e 0xcc4345c30904b5 0xb2412d468d866a)) (q (w 0x1a4604380ee8d1f 0x33c338469381da 0x188618186208d2b 0x1a5e19981dd0661) (w 0x8fa19fc34b067d 0x12426d46998402 0x1844195469b8a86 0x1306260841e8c23))))) (q (q (q (q (w 0xcaa34ec26d0665 0x19dc26546158c2a 0xbe41fa82db0d3f 0x103a350c30f07f2) (w 0x38a0f3c1e703de 0xdba0f7c1810992 0x1a8e1e8839106fe 0x1a9615d8667065d)) (q (w 0x1a9e05e819701bd 0x6ca240c4c10901 0x1a12260c2cd0592 0xbe416f468584d6) (w 0x4a40ad46a987a6 0xfc01b82408253 0x102422d846c8d57 0xe9a236c00103ee))) (q (q (w 0x3a212ac36104aa 0x198423d40e980c2 0x132626481808cc3 0x11ea1d3c24d074d) (w 0xaec268c3f509a2 0x132e26583f48d5b 0x69a357c2f90c29 0xf4c357446588ca)) (q (w 0x131c30983288d5f 0x11ee247847a898f 0x184e04e819b0d59 0x644356c41309a5) (w 0x117422646b187ea 0xfd40c084d3089b 0x90400d823e88bb 0x1ace22681848037)))) (q (q (q (w 0x1ad611f801b0391 0x37a35bc4bd07cd 0x188c1fa46b9813a 0x196e14d865a8c47) (w 0xb9a35dc2cf0661 0x69a35ec1ff0602 0x4941b3446388c6 0xfd2092c35706ba)) (q (w 0x5a426c4367898e 0x123c24244c781e6 0x123e35683f4890b 0x632356c09d0301) (w 0x2cc16e448f891e 0xfd434f82dc8d7f 0x1b060de86028d3f 0xcfa361c04b01c1))) (q (q (w 0xd441e4433f8206 0x50e080814286a3 0x4820a2c1010289 0xd341b5412181fe) (w 0xdae1a7838e869b 0xd021c7c06b0941 0x6840fc43418206 0x7de0d081f683f3)) (q (w 0xd920fac1a103e9 0xd241e34365868a 0xa1e0d18286878f 0x4fa142c1a30509) (w 0x3dc08f413f81f2 0x7160cf81c4823f 0xce219dc0fd0675 0x3f419e433981fa))))))) (q (q (q (q (q (q (w 0xf2618d86a6867b 0x1ae2250c30f0d51 0xf4c35046a78336 0x11b60d0846c8d43) (w 0x4ca316c62d0c6d 0x66c0f7413381f2 0x18de18886a483df 0x1aba0f3c1a103cd)) (q (w 0x101c00046a5861e 0x10262048000880f 0x2200c4010001 0x101400044038806) (w 0x101621481068003 0x41a214c42b020d 0x10bc083442b885a 0x69e23081a6820f))) (q (q (w 0xfd2216c4d307e9 0x12e421a43f5899e 0x100625d8400885f 0x10a2201c4b50805) (w 0x128c0004429896a 0x10ae251842a8003 0x101a0d3c4a3034d 0x121c2314407890e)) (q (w 0x102622d8408886b 0x3207fc0ff0019 0x40400641038206 0x116e27a800c8203) (w 0x32230c5310019 0x14e400644638a7a 0x128e29a800c890f 0x432006c4d70019)))) (q (q (q (w 0x240864005800a 0x2e005810c8013 0xce2086c1a50675 0x69419e4339834a) (w 0x4361a1810c8677 0xcea19cc3430671 0xc7c353433b8686 0x12d61fc86a4867b)) (q (w 0x8fa25cc31f0c25 0x37411d44bb836a 0x11e423782e1057a 0x132c26683f50cee) (w 0x134e31183aa899f 0x1ad226bc30b0665 0x38427b44f583f6 0xe361c683b28a63))) (q (q (w 0x19f435183ed07e9 0xcc229ac5570ab2 0x25420445398592 0x35a29ec0e30136) (w 0x184e06380ed006a 0x11d2311c30b0d39 0xdfc269469d8812 0x18a421180de8d4b)) (q (w 0x1aa604882bc8d4f 0x154c357c3090365 0x1b161b583748d73 0x1452363c06301dd) (w 0x1b2617286ab0036 0x1452365c09101d5 0xcc228ac0d1019e 0x154c0d982c70d72))))) (q (q (q (q (w 0x1ae605982ea858f 0x8cc13d81e505cd 0x18a423c8471057a 0x80436246cd899a) (w 0xb6c11183288d8b 0x11e433b8641056e 0x88e26684cb0c52 0x122c15b82290651)) (q (w 0x1b3e241867708f2 0x8bc1948667056d 0x88c36782db044a 0x1b3e02b840e8447) (w 0xd9e1ca824d06cd 0xeea111c27f0445 0x3c11d46d18672 0x8ca369c1bf0576))) (q (q (w 0x102236ac211041e 0x8e4119802d001e 0x1b6624983388daf 0x1b6e1c581ff06e9) (w 0x8e4119802d03f1 0x84c107836e83f3 0x81e10382ec8427 0xa2a36ec051081d)) (q (w 0x1af436fc2ed0116 0x7fe0d7830103fe 0x79a35ec6850665 0x6f415b46e18136) (w 0xb6c05b86e08dc7 0x2c2370c2dd057a 0x9ac16346e581aa 0x794176426b84de)))) (q (q (q (w 0x19d632086748dcf 0xbac075827b0d51 0x6f426684790192 0x1aa62aa84f7073e) (w 0x3ac07780630a29 0x4941da82bd0122 0x10d433584d9093a 0xb0c1968249049e)) (q (w 0x126425f86410582 0x132c314861508f2 0x15541cf81bd099a 0x13dc2a38551074a) (w 0x93433a8628876b 0xed61da8559072a 0x19ae18383050365 0x24411c83270575))) (q (q (w 0x32407680eb0086 0x13341fa847908de 0x13dc2aa839f037a 0x156c2ae82f3076a) (w 0xdd410f836a876b 0x153c1da86a8843f 0x11a433743b58a96 0x104431441f983f2)) (q (w 0xed61da854c8823 0x7941dc83e306dd 0x32417582ed04f6 0x1aa61e7855c8ceb) (w 0xaf21dac55b076a 0xdd2374c283012a 0x92436e438b8716 0x8cc11d827d0496)))))) (q (q (q (q (q (w 0x6f436986e9056e 0xbec16083288da7 0xdd41be83aa8dbb 0x1bb616581b28dd7) (w 0x1ae419e46ef85a2 0x1b3415e832704f6 0x6f42a1809d0972 0x108c26684790a9a)) (q (w 0x153c2a5839f0c52 0x1b3a25cc555076a 0x1b4c11d82c100a2 0x92c0de86e9073e) (w 0x86c30346b98492 0xc9c21242a38546 0x6f435c82bb044e 0x15442a1854b013a))) (q (q (w 0x11e42ad85130a8e 0xe7c1fa846f099a 0x131c19642278aaa 0x18a432082f3044e) (w 0x1b92113c555073e 0x3cc26c866b0046 0x18a415f8641065a 0x15641ca824d06ce)) (q (w 0xbcc2a78553044e 0x8e2a683b50972 0x156a113c6df05cd 0xcc4011c0230d52) (w 0xc9e011854d0606 0xd9e202842f027d 0x8e01182cf064d 0xaf2193c39f0aa9)))) (q (q (q (w 0x2cc2aa81bd0d96 0x18a423d848505ba 0x8c1ec82f904fe 0x79a1dac4f70ab6) (w 0x1b8416e81bf016e 0x1a841da847b090a 0x144c2a883270c52 0x88c16082c304fe)) (q (w 0x8c1ec855d05f2 0x6fe2a5854f0ab6 0x88e0d581af058d 0xcc407582f30d7d) (w 0xaf4048809d09ee 0x6f4314847b090a 0x9fc2aa8543073e 0x6fc2ad802307b2))) (q (q (w 0x9fc37141bf8a96 0x18a423d854b058f 0xafc2aa83d9073e 0x8e0df855b0046) (w 0xf641cf84d1058d 0xb1e10d81b2837f 0xadc193c1e50975 0x3b21dac27f0d42)) (q (w 0xc9c16d442f80ca 0x12e623b847f056e 0x1b1410f81af044d 0xca412383b48977) (w 0x1054314848908f6 0x127e019849e876b 0xed2268c25d0dd9 0xdf435b43b5879e))))) (q (q (q (q (w 0x12e615f83b30972 0x182425c81dd09a1 0x15242a9827f076a 0x152c1e782bf0046) (w 0xb2c27a81b2876b 0x1224194824705a2 0x8c2a48553082a 0x75c35a42cb857e)) (q (w 0xa6c30f42d1847e 0xb440ee82a30366 0x18242ab86db0402 0xed42a682cb0732) (w 0xf3c1a083cb0aaa 0x8c2a485530aba 0xc9a0eec55b0a9e 0xca415b82db048e))) (q (q (w 0x18a4244847b090a 0x9fc0118549082a 0x145429842cb87b2 0xadc13d82f10166) (w 0x90400d81b50086 0x11a40fb42d1847e 0x5e41e341f78cde 0x187a0bcc3b9077e)) (q (w 0x12ea14fc2a5053e 0xf041e643278402 0x90401c8142876b 0x8c2a4803986f6) (w 0xdf40a18376878f 0xb6c23f84bd07ce 0x15241e381e5040a 0xf642a983410046)))) (q (q (q (w 0xf1e2ae854b04fe 0x129c16d81e50dd5 0x182426583f50cee 0xf2e13f83d90ab2) (w 0xdd41be83e70ab9 0x11fc25f82db03ca 0x11a619684890916 0x18ac058812b004d)) (q (w 0x11a407984f7011e 0x6cc26c85530682 0xf2c134825d04c6 0x8c2a483c7048e) (w 0x9fc1ec85530682 0x27c15e40278a96 0x7cc33782b10386 0xefc16d817503d6))) (q (q (w 0x12b433b82c30582 0x133426582cb08f2 0x9c2ab8399066e 0x151c2a883d904fe) (w 0x152c2a185550a26 0xe61008038804f 0x18242ac824709a5 0x8c193854883d7)) (q (w 0xbb20f9c5530682 0xa7c1e6425d8cd6 0x7cc13183af0366 0x8041ba8039043a) (w 0x154c1a080230a92 0x156c0ee80270a9a 0x1b9411340398a9e 0x1ad411f81ab03b6)))))))) (q (q (q (q (q (q (q (w 0x15720f9c0230a92 0xcdc0f981e50a6a 0x156c2ab83d70aaa 0x6a41b4838c83e7) (w 0x5b41dd421d8d6a 0xe1421a8107078a 0x4540dd828f0aba 0xda41ac83570366)) (q (w 0xdf40a383b306be 0x7940fd836f06e6 0x15442a981f3043a 0x8c2a485130a8e) (w 0x12b424c83370a96 0xe642658453099a 0x156c2ab83d70aaa 0x7ac1bf855c8377))) (q (q (w 0x7ae2ab855907ae 0xff40f9c0a1071d 0x136407984f70952 0x91c19681eb04d2) (w 0xe6420a84890376 0x153401c855707ae 0x7742aa8543004e 0x156c2a780230a92)) (q (w 0xe60fe838a804f 0x187c176808b0d91 0x274071408b8402 0x77610b864e8377) (w 0x97a0f5c2050481 0x8641d9421783fa 0x1fe03f82b0843b 0x89e122803f01d9)))) (q (q (q (w 0x127a10ec21d0719 0x114c253837104aa 0xcdc26583f50a6a 0xf3c01185470aa2) (w 0x155c2ac837f0cfa 0x97e24b832684ab 0x97e12f82550aa9 0xbf417d80230a92)) (q (w 0x153c01382f90a9a 0xdea147c55d0ab6 0xb2e24b829f8286 0xbcc10082ed019a) (w 0x153c01382f90a9a 0x19ba1a0c0230a92 0xac1ab82b103a6 0x1a9c070809b0566))) (q (q (w 0x20c13d82eb0166 0xdbc1f183bb0772 0x91c16881e506e6 0x114c24d8499065e) (w 0x1334244842308f6 0xe6420a86290996 0x151c2a88555066e 0xbf417d82f30a26)) (q (w 0x153c01382f90a9a 0x155c0118549079e 0x156c2ae83410a96 0x1a9c014807e8057) (w 0xab40e183bf084a 0x126c24c81250552 0xcdc1cc84cb099a 0x19bc21a849d0aaa))))) (q (q (q (q (w 0x155c2a5802b0586 0x154414783a50682 0xbf417d85130a8e 0x156c1e7854f004e) (w 0x4f41b9402b8aba 0x114c24d867480ff 0xf3c19b83990996 0x32417682010aae)) (q (w 0x9c17c854d05e6 0x20e01185490a9e 0x156c01584f70aaa 0x11ec257402b8aba) (w 0xff40f980ea824b 0x74e07984f70192 0x95404184c709ed 0xbec179808b0aaa))) (q (q (w 0xbe42a6855b05fa 0x153c01580270aba 0x97a041c0230a92 0x74c26c808304d2) (w 0xbec01580230a92 0x157417c854d05fa 0x9e2ad854f004e 0xada015c27f0571)) (q (w 0x96c199408384fe 0x8c2a480270446 0x130419a408b8aa6 0x88c0f9c25b03a7) (w 0xc2c2a980230a92 0x1572011c0270116 0x1302013c54f07f2 0x9c19a855309ae)))) (q (q (q (w 0x1564013826b0046 0x8e011855d07ee 0x3ba013c413031d 0xe6c2b1406580ca) (w 0x31428c408b8ae2 0x9561c8863e8447 0x18c2111c0c70445 0x2e4204425f87a2)) (q (w 0x2ec203426b816a 0xc2c357428f816e 0x2c00485188553 0x15ba159c0050ada) (w 0xe4c2b742d1873e 0xe842b743418ae6 0xda61a081610a86 0xa22174c0cd05d1))) (q (q (w 0x4840ad429b8536 0xbe419441218252 0x11b2094c3ef07d2 0x840ad437d805a) (w 0xe2e0a2815a8043 0xdec1bb82190411 0xace2b682b28413 0xe9604386ab0a31)) (q (w 0x10e21d7c44302a9 0xb1a1d9c2550272 0xb1e17882ed053a 0x4821e3c0d101d9) (w 0x516090803d028a 0x56a1e5c03d0715 0x89a07fc10101fe 0x31c076422780d6)))))) (q (q (q (q (q (w 0x9040ea82c687c7 0x8041bd41d5848a 0x46c0898448858f 0xfbe0b983bc8237) (w 0x54a21cc49b0779 0x5cc0bf44498886 0xa7614e828a82ff 0x90a234c1190ba5)) (q (w 0x766131838d03b2 0x5ae0c9816b0315 0xcca00ec01d01dd 0x3c4131c3310d1e) (w 0x122e03583e2871b 0x8661bb821906f5 0x127e026805b09a9 0x127c27e804909bd))) (q (q (w 0x129e02d8424893f 0xae2234c4690ad1 0x2740f744af813a 0x12e6126823683df) (w 0x10b21d3c3fb074d 0x101c21b445988b2 0x14231413f827e 0x1221bc5eb0012)) (q (w 0x1428e44bb82ba 0x3ba263c5850012 0x13e2268c0a300de 0x65c2af44d38c8e) (w 0x2c26344d78336 0x136626b84d2898f 0x141c002800908b5 0x56a27ac5070016)))) (q (q (q (w 0x9642d3415b8796 0x7b411943cb849e 0x144e19b856e8a0f 0x9b613682710365) (w 0xdc228ac24d0659 0xbe428045318272 0x110622081568a6b 0xfd22a4c3d507e9)) (q (w 0x15361eb83370c3a 0x190a2a7c15d09e9 0x13d22a8c1a90982 0x9cc24f455382ca) (w 0x6a40ec427384ca 0x155637780b083b3 0x158a2abc1650565 0xaca2acc573049a))) (q (q (w 0x16c2b1455d82c6 0x18761ce86348c0f 0x187e05080a30a31 0x952152c2a506a1) (w 0xe541d3425587ee 0x5ae1ea816a86a3 0x12ba12fc3f704bd 0xc5c01543a7863e)) (q (w 0x12be05186c68057 0x1b72318c3210d85 0xc6c31946358622 0x6ee18f81ba8637) (w 0x145225cc3950971 0xf7c298451587f6 0x7de0d081f68a63 0x4fa0dfc319037d))))) (q (q (q (q (w 0x3dc08d413f81f2 0x15361cc854c8237 0xeca29ec31f0a79 0xc8426743b3873a) (w 0x18ce1fc8634899f 0x20a0cbc1970635 0x66c0dd4083862e 0xc5e18984b88377)) (q (w 0x14c2189c3130a29 0xfdc1d9431b873a 0x93c02682388767 0x17a25cc311037a) (w 0x131a28ac4030832 0x57415944c78b0a 0x64e0c981950a86 0x7520cac33706b1))) (q (q (w 0x6f41ad45318402 0x16ac0de85f486b7 0x18fe0ee83328c6b 0xddc1ba80410285) (w 0x1394128859c8083 0xddc10c836a8287 0x2400580fe8c87 0x1182323c15d0976)) (q (w 0x57425d80090016 0xc10282b48977 0x16fc01585ae840b 0x9fc1dc42b58bb2) (w 0x13bc12885a88773 0xde60f283788ceb 0x13f2092c1250779 0x4ac37243bd837a)))) (q (q (q (w 0x5cc0c046a98662 0x2400284a28d57 0x402357c5e30016 0x148235ac00b000a) (w 0x16840058009000a 0x168c08c85628b43 0xe841ce85ee8d6f 0x8c0c985448d73)) (q (w 0x64c0cc855e8a8b 0x1b0e02685a88d7f 0xf5e1ed83d70b11 0x1b162af81390ae1) (w 0x2400580050a59 0x5fe0c9817e8d8f 0x32283c39b0a0d 0x174436346c98012))) (q (q (w 0x2c00284608ba3 0x10da363c5df0012 0x112421644378016 0x1b3604083be8893) (w 0x15260c983f70a91 0x3aa247c193091d 0x5c40c246cf8032 0x48c0bd81068da7)) (q (w 0x16c2ce46db8692 0xad623d82b48dbb 0x17ba1f7c27f07dd 0x55c30e85710232) (w 0xe8c1ce85a48dbf 0x1b8e1bf831a8dc3 0x8e2372c1930af5 0x90a374c1bd073e))))))) (q (q (q (q (q (q (w 0x71e12d8071038e 0x1192375c2fb0869 0x1baa17dc2fd05f6 0x124c08646eb85fa) (w 0x1bc61f683708ddb 0x1a92379c2f90659 0x1a221e8c3d10722 0x80400d4689818e)) (q (w 0x1a9605c82b08037 0xe441bf86f10a91 0x9c21646f587aa 0x16b405e84a0804f) (w 0xcd237bc1e50402 0xc24136426784ce 0x188c26083350662 0x16cc05986208c47))) (q (q (w 0x1bee0ae866c8df3 0x16b237ec3030719 0x1bca37cc0bd0df2 0x1af2379c3f704b2) (w 0xf6c20546bd8a72 0xb24136440b8326 0x16d2136c3310666 0x1bfe2a582c98742)) (q (w 0x1942086c10d0635 0xeea17fc68505fe 0x12540838339078a 0x44403d8409080e) (w 0x64c0bf86ab022e 0x1bfa083c17307aa 0x3740c2431b8df6 0x1bdc0ea470182b2)))) (q (q (q (w 0x16cc021805b0b32 0x1bde05e85ad0166 0x1162352c0b50d49 0x1992381c19307aa) (w 0x1b42382c19307aa 0x9ac20384950db6 0x1c1408c8117020e 0x121420580b50dee)) (q (w 0x10b4209844d0c52 0x64c1ea84cd095a 0x4e42db8131026e 0x13fc1fc81730e06) (w 0x16ec2c885b10a46 0x159407885af0636 0x15f42de86fb0a96 0x197437e8644820f))) (q (q (w 0x45c088845e8637 0x99a291c131026e 0x166427082170982 0x16cc021805b0092) (w 0x115432981548b23 0xc0c35e46458326 0x16cc05e85ad0cbb 0x99c31f82408da3)) (q (w 0x9cc2cc84e103b2 0x10c02d80490b22 0x16e436881910c8a 0x16f41ea81930b66) (w 0x7662b2817309fe 0x7641fb831b0e05 0x16ec0b985bd0b66 0x1be424741d98aca))))) (q (q (q (q (w 0x5cc2de83d509fe 0x1a12133c5650b76 0x2ac1988335054e 0x16cc0728091059e) (w 0x107c324818c84e7 0xfdc2dc86d104e6 0x16f41ea819304ce 0x15942c885bb02e6)) (q (w 0x1bfc0ec81390b6e 0x41c18d854b09fe 0x41e37d857d0b66 0x11620ecc1650cd9) (w 0x99e0c9839d0272 0xe8408c86b30859 0x2cc07580910b6a 0xfe42dd81730326))) (q (q (w 0x9ce1ea80f10b5e 0xf5413982c9091d 0x5cc2d783f901e2 0x152c2b2857d0b76) (w 0x9ce08385bd0df6 0xa9e076804302ad 0xb2609c819302a5 0xe34184830b03e5)) (q (w 0xcd418584c083e7 0x189a18dc3330617 0x64c0c584550ca6 0x2cc153438d8742) (w 0x4641d08193091e 0x115605986ca854f 0x1924206840b030a 0xa9a21dc43b087a)))) (q (q (q (w 0xbfa153c193087e 0xcc419a868104ca 0x16cc1bb82190982 0x5cc0c9843a8433) (w 0xa9c097821885ff 0x16dc2de83d5071a 0x16e210cc1190592 0xbfc10c83f703b2)) (q (w 0x5cc2de8119092e 0x152c37f85650b76 0x1bec08382730afa 0x13c20341078b6a) (w 0x113c0c341d980aa 0xf40ea42198856 0x62a01ec37b0a4a 0xcdc1df42738272))) (q (q (w 0x18bc33d85ee854f 0xbfe1e785ca8593 0x30e201841b0185 0xe3604e84c90679) (w 0x106e17c83d307c9 0x12aa17fc3d305fd 0x18440dd442b837a 0xb0c12586368877)) (q (w 0xe8c25341b7836e 0xe6c1c885a6887b 0x137c12684ec8723 0xf6430043cb8796) (w 0x168a17fc2ff0b9a 0x175a22cc3a30742 0x181c27c44a787ee 0x137e00486b48993)))))) (q (q (q (q (q (w 0x138624282ab05b9 0x13fe1d081190cc9 0x185431484e10d4d 0x4640de854c89c3) (w 0x10de2f584368a97 0xda229ac5350a21 0x13821b4c2bf0876 0x1a9a21dc0bd07c2)) (q (w 0x1ba2270c0bd07c2 0x159a220c1190882 0xb7a2bec5ad013a 0x132c2088677041a) (w 0x2c364420d85ee 0x2f42af42df800a 0xc1404780d68b23 0x35e2238184811f))) (q (q (w 0x1482182c173091d 0x4641ad44478146 0x16660de835c86b7 0x16be2d2837f0b4d) (w 0x121a074c0c701d1 0x16ce00480050016 0x16d60b9827f077d 0x16f62fd82f90b8d)) (q (w 0x181e05f80c1080d 0x794177c2f305dd 0x18be13e840e8c23 0x17e231bc1190329) (w 0xf5e1eb858d07be 0x17fa31fc0f309b9 0x15c2322c3fb07f2 0x13ea329c55f07be)))) (q (q (q (w 0x1512332c57b00b6 0xf6c18246778d7e 0x1ad61ed850e860b 0x1afe1ed83d50c01) (w 0x1afc2c783cf0b19 0x159c1f0855e8d7f 0x16ce2f385b28d93 0x137216fc4e705bd)) (q (w 0x198c1e444e78092 0x149410246cb8056 0x1bde12686168da3 0x1be62c780bd0b99) (w 0x12427180bd09b9 0x13ba37dc0e301be 0xb7a37ec5a9049e 0xf3c2a046ff81e6))) (q (q (w 0xf1e03083c6879f 0x1b6a361c6c309dd 0x64c0c646db81ee 0x63e0c9818e831b) (w 0x62a0c8c1930321 0x64c30e418b8326 0x12ee2ef84ba8c3b 0x141a374c31d0dd1)) (q (w 0xe8c25c43198632 0xc3e18786f28973 0x9ca215c39f0855 0x3e41b3427387be) (w 0xece0c983b286cf 0x7ba1f7c3d907dd 0xf7c13341ef863e 0xc7e07d852284cf))))) (q (q (q (q (w 0x13fa1c6c19b0719 0xe7c1ad44ff8332 0x141e1ec85b486b7 0x1b7a291c1930d61) (w 0x3ec22f45b58326 0xc86190843c88bf 0x152a013c193004d 0x66406b431d863a)) (q (w 0x71e0d581c681af 0x11021b4c3e906d1 0x67438043e9873e 0xfce1f98676887b) (w 0x1aaa220c1ad0aa1 0x66c356454b8326 0x106e1fc841a8aa3 0x16d2139c19304e5))) (q (q (w 0xfdc1e845b58d72 0xc860ce832087a3 0xda218ec1990639 0x6641f443118622) (w 0xfa6127823686d3 0x1ba21dec3bd0a11 0x9441d9467784a2 0x17c41cf85a68767)) (q (w 0xe7c2ce46058c0a 0xe642c346ab8ba6 0xe6c2d146ad8b12 0x18b6316850a8d63) (w 0x1b7e2c583930b0d 0x1bce2eb83930ba5 0x162a35ac6b509f5 0xf7c2ea470187b6)))) (q (q (q (w 0x43c1c547058b02 0x1c2608086428e0f 0x972385c24d0dd1 0x13842cd425d819a) (w 0xf84294470d8af6 0x80414f470f8a3a 0x3ec07e83be8e23 0xa9e13f82a68e27)) (q (w 0x1c562c3839f0af5 0x76e0eb81db0159 0x1692358c6b10bdd 0x1ac63588399073e) (w 0x1c5e28483990a15 0x3fa317c2830c5d 0x1ac0f540ff80ea 0xece02683b283d7))) (q (q (w 0x81a384c1030e11 0x7cc078420781a2 0x6ca0f9c6510cbe 0xc0c19846518bce) (w 0x3c607881f3059e 0x17da0f9c52501d9 0x138a292c391072a 0x3c427084250096)) (q (w 0xb7232fc0f10e1a 0xf2424080f1017a 0x6a40d5830c85bb 0x46421f8158861b) (w 0x14942d2443f81e2 0x1a2425143918722 0x1a260b186c68a4b 0x9c419a470d89d2))))))))) (q (q (q (q (q (q (q (q (w 0x13f4126850c84e3 0xb761f082dc8e33 0x1c6e274811909b5 0x16ac2d285af06e1) (w 0x57426345af8722 0x17c408c85728e3b 0x191425385da8e3f 0x1916078869e894f)) (q (w 0x38a06fc0f101bd 0x3c415b40e381e2 0xcbe078832e856f 0x382195c0f10655) (w 0x3c407240e181e2 0xb6e07882da81cb 0xca2196c0f10659 0x3c415d432981e2))) (q (q (w 0xaf607882bc8577 0xb8215cc0f10571 0x3c411b42e181e2 0x8e60788238846f) (w 0x8ca11ac0f10469 0x3c411d423381e2 0x109607884248477 0x117230ac0f10c29)) (q (w 0x3c420a445d81e2 0x10b6078842c882b 0x132a266c0f10999 0x3c431444cb81e2) (w 0xfd607883f48c53 0x148a34fc0f10dad 0x3c4353452381e2 0x1b5607886d48d4f)))) (q (q (q (w 0x8a0fcc0f103f1 0x3c430b402381e2 0x1536078854c8c2f 0x1512208c0f10821) (w 0x3c4247454581e2 0x15260788548891f 0x99a36bc0f10de9 0x3c41e8426781e2)) (q (w 0x1bd6078870287a3 0x10ea224c0f10891 0x3c427f443b81e2 0xda6078836889ff) (w 0x9a106c0f10419 0x3c4182402781e2 0xfa607883e8860b 0x1bda37dc0f10df5))) (q (q (w 0x3c427046f781e2 0x13861fc860081e3 0xc6a381c165086d 0x14e434247218bd6) (w 0x1c8413785eb0552 0x14e623d82ba84df 0xaf2390c1610045 0x10c37446638cc6)) (q (w 0x1c9602580e28e47 0x103a11cc05b0471 0x118a149c2930102 0x3a425780eb018a) (w 0x18c030846281d3 0x18e047828a80c3 0x23e31486410651 0x1384207c4ff0be5))))) (q (q (q (q (w 0x1a42ad85750d7e 0x118a393c3e30086 0x10da050c0a30142 0x1c9c050472982c6) (w 0x1cae39484ee8e4f 0x1caa00bc0170aa9 0x1cae287855581e6 0x3ac39547278e4e)) (q (w 0xbe4047472b8e4e 0x2bc30082bf07f2 0x156c2d486fd0746 0x1bc03880150326) (w 0x118c2c685cb05fe 0xdc06280c901d2 0x1cac2aa850f01de 0x189421640378e4e))) (q (q (w 0x1632074c0e5011f 0xb3c35445558326 0xde21b80370bb2 0x1912393c1390a45) (w 0xb821ecc3d904fe 0x1204170464584fe 0x1cae0b9858a8903 0x6120c7c147031d)) (q (w 0xa4158472d82e6 0x1cc602480e08e5f 0x16d42c384ff0abd 0x1cce13f82bc8b6b) (w 0x63239ac3990ba9 0x2f41df84b10826 0x1cde23d82bc8963 0xaf221cc4390995)))) (q (q (q (w 0x8c617080e50462 0x19c239cc20105e1 0xaa435e40c5818a 0xbe419544418882) (w 0x1cee1f683f48d7b 0x9c239ec2590659 0x11c431442cd859a 0x189e1d086268e7f)) (q (w 0x11923a0c1930abd 0x18a23a1c2c10586 0xe7c0de85398a72 0x17b430f80ea8e8b) (w 0x1d1c26882228e8f 0x64c1ed84148e8f 0x1bde1ca86f68e93 0x94e12982570cdd))) (q (q (w 0x90412181d703b9 0x77619b85f083af 0x10b212bc73b06e5 0x2f42c5473b8886) (w 0x1acc216474b8b92 0x1d360b985228d67 0x198615d86610a95 0x18041fb826f0bf9)) (q (w 0x66e0cd84d284df 0x193a01ec2010079 0x2ae05380ab03c6 0x78e04e86630375) (w 0xae21e8c24d07a1 0x6f43994125824a 0x14d629a850287ef 0xf2e1e581430bad)))))) (q (q (q (q (q (w 0x10ea047c08f032d 0x96c18d419785f2 0x66c074443b8ac6 0x161432340e981b2) (w 0x18f20cdc19300ea 0x134a327c0750d22 0xe20cdc6e50336 0x66c1f94039892e)) (q (w 0x854121419b89ae 0xd3c26f44d3848a 0x986130863889af 0x189a11cc3a30471) (w 0xfec39e44df8332 0x198e1fc86bc8c4f 0x3c20cec19d0df5 0xe8421f40f18326))) (q (q (w 0x18de1cc8636887f 0xa4a153c3dd054d 0x68c31742938346 0x10ee2b6843a87bb) (w 0x10fa0e3c1ad038d 0xfec37b443f8332 0xb7c02584f487f7 0x172433b85c48c5f)) (q (w 0x16022d6c5ad09c6 0x19da2edc5db07aa 0x2f42bd46918e7e 0x104235ec4fd0b36) (w 0x23a29ac4d90a6a 0x108c070408f87c2 0x8dc18b814287c3 0x14441e985348287)))) (q (q (q (w 0x140a29ac5030a02 0xbe42d546dd8dba 0x6f415b459b8b36 0xbb414e82f0856f) (w 0xdd426b837a853b 0x976101825c86eb 0x15d226bc39d0e4d 0xae2372c55f07b6)) (q (w 0x9342c546f784f6 0x83c0d081f88df7 0xcbc12582fa8343 0x4bc1bc41f98656) (w 0x177e1c985de86f3 0xd321b4c04d06d1 0x136a0efc1df0762 0x27421185630c62))) (q (q (w 0x9a1a6c6a70c52 0x16442b343b18272 0x17dc15385f08b23 0x18c62dc85fd0b92) (w 0x10fa393c3d70c2d 0x1b4a029c13700a6 0x48c1ac46d3812e 0xcdc2c34733824e)) (q (w 0x144c2b8473d8b12 0x1d3e09c84de8a27 0x12da3a8c4710475 0xc7c0134753859a) (w 0x1b3c1fe431f891e 0x2f417046cf8192 0xee42d8475584fe 0xd241a185c10bd2))))) (q (q (q (q (w 0x185c15a43b985fe 0xffa15ac2ff0c52 0xb1c25143ff8032 0x1c3c081851d07be) (w 0x2240438738858f 0x6d402181e2810f 0x1a3e34783308b63 0x187426f81d90dd9)) (q (w 0x1c72376c6e30272 0x1a921f9c3f30326 0x64c07180df008e 0xe8c39d8154808f) (w 0x103a071c5a90d86 0x18ec19981d70086 0x9bc17f85eb04ca 0xe7421641d78aea))) (q (q (w 0x9962aa83d70bf2 0x103e270826f0bb1 0x101c0c784930219 0x2cc291817108be) (w 0x124022850f01da 0x55408b81110086 0x165c29d84490e9e 0x110c09c85750bd2)) (q (w 0xfb41b682650826 0x1162aa839d07ea 0x2cc05e80ed0a1d 0x4461d085f2821b) (w 0x1240888037011d 0x13bc2e585550a1e 0x110c18f815682ab 0x17a42cb8157885a)))) (q (q (q (w 0x63e17f85550aea 0x71c1ff82a90d1d 0x1a4c07783e308c6 0x17ac0c780430d86) (w 0x2820c7c58d02aa 0x28605980eb0916 0x11042fe86770be5 0x16ec2d484ef0bd6)) (q (w 0x63c08680430142 0xbfc2aa862908e2 0x163420781550b96 0x75c2d440a18ab6) (w 0x2841cb83a30bfa 0x5a42fe40a18ab6 0x28639480a0821b 0xf041e6812d086d))) (q (q (w 0x12d425f82bf0836 0x4442ec85550996 0x172c17f855b0c02 0x28601b80a1081e) (w 0xec01a806305d1 0x324367806100ee 0xbcc050869507fa 0xe8c01b82210822)) (q (w 0xd62aa84e10ab6 0xd4126810d0df9 0x19ba01ac6bf0442 0x8e414b820f039a) (w 0x9341fd83170626 0x1c0c2fe406180b6 0x26407086a500c2 0x109421184710c82))))))) (q (q (q (q (q (q (w 0x16c01b86bf0c52 0x14ec27080350a1e 0x15d42aa85e90b2e 0xd62ad83a30b1a) (w 0x7fc2fc826f0089 0x9b434b84ef04ee 0xde2f5865d0666 0x17e40718379046d)) (q (w 0x15241d9868108de 0xcd427786c30cea 0x1304166860104de 0x155401b8301096e) (w 0x19742fe83a30442 0x17642c686bf0bd6 0xd6050855b006a 0x125c01bc03d0e21))) (q (q (w 0x110c26f85f2807b 0xf42fc82650272 0x15d42ad85eb081e 0x28401a85a90b1a) (w 0xbcc3738316806b 0x1a9c03e82e0807b 0x1163148485016e 0x17b2030c1e50941)) (q (w 0x57421b4063818e 0x2541184035806a 0xe7422440778502 0xe6c39f831880fb) (w 0xbd417b866e8143 0xe7409c86f4818f 0x5cc0b886ec81c7 0xfd4071844307da)))) (q (q (q (w 0x158a086c39d085a 0xc6a088c4db0096 0xcd20aac3090d0a 0x5c615283cd03be) (w 0x5942e883f90a81 0x1aa40b88330831f 0x129c0c78171859e 0x12c33b418f82e2)) (q (w 0x75e06885ec838f 0x1a8a118c25106d1 0x18a211cc25f0c22 0x63c1d1805b07c2) (w 0x99637f84f480b7 0x16242bd83d10b15 0x6ec2c8426f8b1e 0x63c3148423069a))) (q (q (w 0x3ec07b80d68503 0x2dc03b40d781f2 0x5cc0a586b280ef 0x3ee0c781990e9a) (w 0x52e38d804d0d6d 0xcaa0ccc18f065d 0x63c1d542cd831e 0xc060c783e685ef)) (q (w 0xcb218cc18f0751 0x63c194431b831e 0xca60c783e4863f 0x1092195c18f0759) (w 0x63c30a432d831e 0xd360c7845c865f 0x10521b4c18f099d 0x63c2164379831e))))) (q (q (q (q (w 0xea60c784cc8737 0x18a21d5c18f0995 0x63c1fa43ad831e 0xf860c786a68767) (w 0x185a0dfc18f037d 0x63c2a643e5831e 0xfb60c7841087cf 0x99a1fac18f091d)) (q (w 0x63c2244267831e 0x103e0c784fe87f3 0x832190c18f0641 0x63c013420d831e) (w 0x6de0c781b6804f 0xc1218ec18f0639 0x63c0784305831e 0x10460c7843e81e3))) (q (q (w 0xf6220ac18f0cbd 0x63c2da43d9831e 0x10960c7874c8837 0x95a216c18f0e89) (w 0x63c3a44257831e 0x3a60c780e8886f 0x65a21fc18f0a71 0x63c21c4197831e)) (q (w 0x11260c786908873 0x23a22ec18f09ad 0x63c0fc408f831e 0x118e0c7872683f3) (w 0x14a247c18f0a69 0x63c1d84053831e 0x55e0c781568763 0x11215ac18f0569)))) (q (q (q (w 0x63c03e4045831e 0x2860c780a080fb 0x432071c18f01c5 0x1d4c136410d831e) (w 0x19442ef81b2831f 0xb24302837503fa 0x1a40a081208367 0xcdc37841418006)) (q (w 0xe7401141fd8766 0x199c041426d87e2 0x16241f3858686eb 0x161c31b855e87e3) (w 0xfec2bd44a78b12 0x1172265c58b0b02 0xfec2b944cd82e6 0xac23c83a8899f))) (q (q (w 0x4ac30f80a68057 0x1aec2b4412b8c26 0xacc09584f901e6 0x2c2095c55d09b6) (w 0x157413b80b183c2 0x4ac10d856d0546 0x1104058827489af 0x15b4151855d09ae)) (q (w 0x187a058c12b0436 0x13e405483fd00d6 0x9e407981e1061a 0xa8c2ab821b0ad2) (w 0x2c434584db0ada 0x2a6095855d0ada 0x18ac111848d0a31 0x3cc27c80c50163)))))) (q (q (q (q (q (w 0x4ac054830b0ad2 0x86e2ae84db0ada 0x5942b984490add 0x10c1d182b30dca) (w 0x18c1f185430aca 0x3cc27c87410447 0xc2c2b4821b0ac6 0x136c2b6812b0152)) (q (w 0x54053421b8aba 0x86c30f851901de 0x15a407984f9018a 0x15b409580a90616) (w 0x34c00ac55d09b6 0x1d04111861f01d6 0x29e2b1855d09b6 0x5416780d50661))) (q (q (w 0x13e407985690153 0x29e2ae84db014e 0x15a407980b109f1 0x5404680a70152) (w 0x188200ac55d09b6 0x15b4311408d8192 0x150c3a384f8814f 0xe54224804d0096)) (q (w 0x10ec2b981070ade 0x15dc184815507a6 0x2342b382cf0662 0x15b405384db0e82) (w 0x2a615486ba811b 0x2c6167856d0d19 0x159a054c2610151 0x44435d8303011e)))) (q (q (q (w 0x13e400a83410162 0x29c2af808d0e82 0x41c32e8280811f 0x1afc3a080150ada) (w 0x13e40538111011e 0x2a42b182d1011a 0xf4c1f6408d8ada 0x2cc182408f85f2)) (q (w 0x2c63a785d2814f 0xc02069c4890635 0x3cc00640d58712 0x153c27b400d8a5a) (w 0x3ee07d80e88257 0x55619c86db0775 0x15a210dc6bf0765 0x88e00a8563099e))) (q (q (w 0x12240418229063d 0x20e241847f08f2 0x89411783750251 0x20e13f808305b6) (w 0xea2094c3950ae5 0x20c25a4225895a 0x34428e408385f2 0xbfc0154229819e)) (q (w 0x6cc1d087208057 0x1b1c0d881ad0696 0xdfc0fe41ad8216 0x58411c85e68363) (w 0xefc01185c304f6 0x178c19b874f054e 0x62c059812f06ee 0xd2c2c28173060a))))) (q (q (q (q (w 0x19b43638541069e 0xe6c20984430ada 0x12fc22983a9095a 0x42c01a83cf0756) (w 0x64c2c2410b835a 0x104430f410b8216 0x1b1c1c7806b0086 0xb1c01b84a30272)) (q (w 0x4040848103098e 0x6403a806b071e 0x1202084c10b0112 0x174a0d6c3c9017a) (w 0xc0c13141b38e6a 0x1cdc1d6422f8216 0xa2c15080168473 0x29400f801909a6))) (q (q (w 0x171200bc10b0112 0x138a00cc5c90726 0x3422d426181e6 0x3cc024832c801b) (w 0x96a13ac4e90ba6 0xa6a12dc10b0cb6 0x18e419a8333096e 0x96e12d810b0112)) (q (w 0x6be0d781fb0511 0x7ee04482010519 0x6bc105803f0919 0xfe0fd8089002e) (w 0x3b4021861d0a39 0x8840cd80ff0046 0xf5c136839b0886 0x80c17280ff0946)))) (q (q (q (w 0x66c05181fb007e 0xfe00b80890442 0x5c08480ed002d 0x6d415e81068213) (w 0x5a0d7c27b0122 0x722084c1090192 0x22400f82890356 0x23c326401f8212)) (q (w 0x424294823f048e 0x11841d0825b0a5a 0x7c32c80230112 0x8840cd8017007e) (w 0x7c03582448213 0x9120d5c017007e 0x5c0d5810900e2 0x14a200fc01f007e))) (q (q (w 0x9140f282e505c2 0x22413d80b301ce 0xa7c251403f802e 0x3b4021823d0d0e) (w 0x121422181af007e 0x14741d6839b08f6 0xe840808103058e 0x8c00f80150232)) (q (w 0x66c00b808901fe 0x10c207403f8442 0xeb423d81af0486 0x541d0803f058e) (w 0x3fc0118101003e 0x8840cd80170112 0x5c051808908c2 0x18fc2c040178356)))))))) (q (q (q (q (q (q (q (w 0x5408c818502e6 0xeb42118275033a 0x7e17f83a9081a 0x13e427d81190e59) (w 0xea4206801f0a12 0x42c004401f85fe 0x127c074862c8013 0xe441cd84430046)) (q (w 0x52c1d7403f89b2 0x39e22c83f90736 0x2a080c10b0981 0x42c002400b8216) (w 0x426085866a800b 0x7520a5c10b0ddd 0x42c323419b8216 0x6ae0858622833b))) (q (q (w 0x11020d7c10b096d 0x42c05541c98216 0x75608586208157 0x14c20fdc10b04b9) (w 0x42c131420b8216 0x96e085865c847b 0x63a01bc10b006d 0x42c0e9418f8216)) (q (w 0x2a608580a883a7 0x1742085c1e50ca9 0x12c0a1425d82ba 0xa1a025c59d09ca) (w 0x8e414880810d3a 0xa402b81bd085a 0xaba040c32d07c2 0x50e0d181a507b6)))) (q (q (q (w 0x4641ae861b0435 0x67c0b085470742 0x15e20cfc593034a 0xea20cfc19f0326) (w 0xf6c11241a38932 0xe4c01a81930286 0x15e40cf85950b26 0x10c1fe41438ac2)) (q (w 0x14405d80e08327 0x69614982b8833f 0xd9c04c87330301 0x95c1b78147027e) (w 0x114c19b83b705b2 0xea424c840d0756 0x2ee0a180b70176 0x8ec170872f08f9))) (q (q (w 0x51e0a181e7058a 0x3dc07e85990a5d 0xfcc0d183588303 0x86e25c84d48347) (w 0xc8c06381cd0141 0x94a112c14307e6 0x101a11dc143008e 0x15440c286db023a)) (q (w 0x94e1f98143013a 0x8fa131c3070155 0xc440ed80ad03c2 0x175c03384ed01e6) (w 0xb8c08483030336 0x2b6334850d05e6 0x126c1df83550be1 0x4260dd81e3083e))))) (q (q (q (q (w 0x76e079823d0bad 0x16e413d80350212 0x22406586690a1a 0x82c164410989da) (w 0x4220f1c06703c3 0x2242dc8085015a 0x2b606581e307d6 0x32c056804303c1)) (q (w 0x4260ee83be815b 0x9ec05683ab0936 0x32c10583d70bee 0x7762b983f3006a) (w 0x7740f0c72b0ae5 0xd20f1c0350086 0x7762b981dd0e56 0x2b413181db0659))) (q (q (w 0xd42c5870102e6 0x19c27681e3010a 0x14342b9809d03ba 0x16e404480cb0cd2) (w 0x16c434c408987e6 0x125c38840ad8416 0x4220edc089000e 0xeac24d857302e6)) (q (w 0x22413d85f70cfa 0xfcc01a87010b16 0x38c2ff408983b6 0x8c2b981730b16) (w 0x22439c85f7006a 0x2261f9858b0196 0x224084c15d0015 0x42438f80228113)))) (q (q (q (w 0x1c041d4840d030a 0x27401a858b02e6 0x8e1f9850d0b72 0x15cc01180890c09) (w 0x47a011c0cb0ce2 0xfcc0a940898cf6 0x4261f981588197 0x38206fc3f301bd)) (q (w 0xfcc07240e187e6 0x54e1f9818281cb 0xcb20acc3f30309 0x50c099418387e6) (w 0x6161f9832e8267 0xd320edc3f30d41 0xfcc1b441dd87e6 0x8f61f9837883c7))) (q (q (w 0xea2131c3f30735 0xfcc1d5427587e6 0xa061f983ac84f3 0x100a143c3f30765) (w 0x50c00042898286 0xa2e0a184068003 0x14f2146c1430811 0x69a148c3f30286)) (q (w 0x50c21a41a78286 0xa860a1866e8537 0xac2151c14308c9 0x50c20042a78286) (w 0xabe0a1869e8553 0x6fa158c3f307c1 0x50c14741bf87e6 0x9ae0a1826a851f)))))) (q (q (q (q (q (w 0x4fa15ec3f307c9 0x50c08d413f8286 0xb161f983e68237 0x1baa163c3f307d9) (w 0x50c17d42cf8286 0x7660a181d885a3 0xfe2170c14308bd 0x50c06142e387e6)) (q (w 0x8361f9820c8187 0xfea172c1430c0d 0xfcc20a42fb87e6 0xc1e1f983d88603) (w 0x10b2184c3f30e49 0x50c3a1430b87e6 0x95e1f98256861b 0x65a188c3f3087d))) (q (q (w 0x50c28a419787e6 0xcb61f984388647 0x1b4a197c3f30891 0x50c0fc433587e6) (w 0xd2e1f9846283f3 0x55a1a6c3f30e61 0xad20abc14307e6 0x50c02342b587e6)) (q (w 0x1161f98044808f 0x4360a183f30219 0x1f21a7c3f307a1 0xfcc137407d87e6) (w 0x16e1f9805a84df 0x282063c143018d 0xfcc03b40a187e6 0x7e1f9801e80ef)))) (q (q (q (w 0x20a073c3f301cd 0xfcc0d8408387e6 0x8e61f982388363 0x23a1aac3f30995) (w 0xfcc0fe408f87e6 0xd661f983f083fb 0x202111c3f30445 0x67a040c14307e6)) (q (w 0xfcc015414387e6 0x2ee1f980ba8057 0x1c7c131844d02a5 0x67e2b985450c12) (w 0x7f2036c06d090d 0xb4c01541fd8732 0xcbe1cf832e8057 0xe920d8c3930361))) (q (q (w 0x189c26d435d87fe 0x66a1b3c5730ad2 0x294057419b8406 0x66c03580070006) (w 0x1e01280088007 0x6a4003814b0005 0x1074069400383f6 0x1e05681bb048e)) (q (w 0x1ae2001c0cd0005 0xaea012c545006e 0x1b5418640a58456 0x2b604b82ad055e) (w 0xe041b2829b0939 0x2be19582f7024e 0x3360e582110525 0xb8c25283530631))))) (q (q (q (q (w 0x7c403f40d3847a 0x62c017818c80ff 0x52e1538404824f 0x118200ec01d01fd) (w 0xe84245819b818a 0x3fa0d4c62b0a8a 0x193c07780ff8146 0x6a624581a900ea)) (q (w 0xe8c1f1844701dd 0x7ee0ce86930a8a 0x3142908395090d 0x1a60b0806900de) (w 0x7ec03484590a89 0x59413240698352 0x13b4079850c80df 0x80e0ae82de83f7))) (q (q (w 0x7ec1cb854501e6 0x15142a7806900de 0x1a403781fb072e 0x64432580e480d3) (w 0x79e16081e680df 0x9fc03b81e30586 0x11ec21181bd037e 0x1de1cf8281090a)) (q (w 0xe7c0de87510501 0x7ee0b9818a83c7 0x92411b820f058d 0x31a132c28108e2) (w 0x8dc00981cd054e 0x50c05b82d70466 0x8de2068274818f 0x13d214dc15f0a89)))) (q (q (q (w 0x11340ac42d782c6 0x4c409b82e085ef 0x98c209818d004e 0x11a417b8262826f) (w 0x14004800c831b 0x260b186ae800b 0x24401d86f705d1 0xff436786570946)) (q (w 0x96418f82f30b7a 0x41c35781650bee 0x1a4140864108f6 0x3cc28580c507ae) (w 0xca2006c00909d6 0xc94357812d076a 0x12fc2fd800d057e 0x241eb806904f2))) (q (q (w 0x12bc06285248013 0x2416482bc801b 0x3427585f704b2 0xc251403b87ae) (w 0x18ac2de8695025b 0xaf40c2824f0b4a 0xb8600684eb0012 0x1512096c62b0259)) (q (w 0x4b437082e982c2 0x24415d85b6825b 0x1ac11380ef036a 0x1514370862b0946) (w 0x198c244847702c2 0xb84004812d0b8e 0xec2fd80c507ae 0x4b60b286ae8077))))))) (q (q (q (q (q (q (w 0x17bc1dd835302b1 0xf3401a83c102e6 0x15c4155832b06be 0x17dc12c803b057e) (w 0x129400684eb025a 0x113413c849b047a 0xb242db83d704c6 0x1d40a2403b825a)) (q (w 0x5162a2862b0c7a 0xed2113c6b90d62 0x5cc195832d06be 0x4b42fb8259006a) (w 0x8f417084a5057e 0x15c41eb803b044e 0x362c4800d09d6 0x3c435c82e90591))) (q (q (w 0x16dc04e80090b12 0x171c006850b0ae2 0x107c324840a8077 0x3540d3412d867a) (w 0x3560c38219089e 0x35606a817b0651 0xb3409182c10586 0x1034244854b02b2)) (q (w 0x107c210841d097e 0xb04092417b82e6 0x1512092c27d0786 0x56408781510716) (w 0x16942488003089a 0xb0c0db82cd030a 0x15c42db809d0012 0x10c01d800d0a16)))) (q (q (q (w 0x8b411d8322821f 0x56418d81510022 0x130c226823d0c82 0x920d3c4c5097a) (w 0x8ec2d284eb02be 0x98c012c31b045a 0x564225844d0c82 0xcfc01d80d50246)) (q (w 0x5ec0dd81a7021e 0x49409680b50172 0xf5c2c481730bf6 0x3428585b7013a) (w 0x14cc2f080090ae2 0x112c3208024821f 0x6ec087855103ba 0x242f0853302f6))) (q (q (w 0x17ec092833f0076 0x2741eb858902e6 0x16dc006850b0ae2 0x15414d84ea804b) (w 0xc34150826b008e 0x242f085330586 0x142c2b885b7013a 0x4c149403b801a)) (q (w 0xe9c023c1990396 0x7bc014809d0cc2 0x112c320847b071a 0x108c01d81730aa2) (w 0x15440f7838d0896 0x49400485e10a66 0x2741eb858902e6 0x16dc006850b0ae2))))) (q (q (q (q (w 0x43e2fd802505fa 0x15c4004803b0679 0xee2db800d0a16 0x544096c19d0a89) (w 0x108c206828102b2 0x5cc092803b0842 0x15c404e83d70b12 0xbf42db800d0a16)) (q (w 0xee02185fb004a 0x8ac12382430b49 0x122415d8199036a 0x24210841d08f2) (w 0x10c404441258086 0x442a282a902c2 0xa040ac812302a2 0x11c15d40898896))) (q (q (w 0x22423d8641074e 0x49419e80b50172 0x16dc04e80090076 0x14cc006850b07ae) (w 0x15c42c481730bc2 0x43c2fd802505fa 0xaec0e581988077 0x11e17e82d1061a)) (q (w 0x2262b8811d0bdd 0x11c044826b0815 0x103423c848902b2 0x107c210841d0c92) (w 0x17ec012803b0376 0x1784299858902e6 0x15c42db809d0012 0x3601a800d0a16)))) (q (q (q (w 0x1134021870702b1 0xa02012c2630306 0x2dc158403b87ae 0x4400982c4808f) (w 0xbc01882568113 0x2de0b98158805f 0xaba065c1230195 0x292087c095055a)) (q (w 0xaf4140818308f6 0xa410881a4814b 0x61423d81cb0026 0xa0418882b10306) (w 0x149c2e082b50b7e 0x332092c02b05fe 0x61415e859f0a3e 0x60c0148013014a))) (q (q (w 0xa0423d82b90562 0xc2c23d859d0576 0x2942e940138502 0x9d2009c0130b46) (w 0xef4188402988f2 0x342ea40138026 0x38401881e2819b 0x92c15b83dd00a2)) (q (w 0x189423c846f0daa 0xa1c0c282bd0136 0xe7c185826304ea 0xa2c2194051837a) (w 0x18342df411f823e 0x19141be80e082f7 0xa042428423041a 0x2de04e80b6830b)))))) (q (q (q (q (q (w 0x93416082c30341 0xd5436081bd0626 0x162c2c3857b0b06 0x27436541998c0a) (w 0x145c02885628343 0x4c04e856b013a 0x126c0f086308027 0x6961eb82c904f2)) (q (w 0x4220d3c3610545 0x12084c0f901ee 0xf7411c40058016 0x43e087830c8017) (w 0x6de19d828d0929 0xc6a036c07300d9 0x8d2039c24905fa 0xb3c02b824b0372))) (q (q (w 0xefc19c84930516 0xbac176827b03ca 0xc320dcc36d05e6 0x15c244826b00e6) (w 0x60c052823d0562 0x4a42b140a587aa 0x72e18681f88253 0x7861a2834706a1)) (q (w 0x6420f1c18902b1 0x83c1be40338066 0x3c1838755012a 0x4d41c3837083df) (w 0x934063831283f3 0x84604e8106818f 0x8662bf808f0b1d 0xa9a113c6fb0af5)))) (q (q (q (w 0x8940e080450286 0x28416381ed0846 0x89c2c4803b0696 0x160c28d85870af6) (w 0x11610f82ec8077 0x1cc04d826b0395 0x14dc2f285ff014a 0x14618680508137)) (q (w 0x3f429986d70a7d 0x1cc08740f981f2 0x15dc1118559014a 0x158c2b5855f0a2e) (w 0xa04238823d0912 0xbfc0af830080e7 0x48c07b811e814b 0xcc413881ae821f))) (q (q (w 0x48e05981d4823f 0x65c2bb41438562 0x57c26e4197820e 0xc841848545035f) (w 0x3600687048383 0x152c05a810f02b1 0x53c0c8410f82e6 0x5740af8004829f)) (q (w 0x15120e5c0d9000b 0x1a5c13b41d5800a 0x12540aa41ed8666 0x2d413581310516) (w 0xc1413981270316 0x104c13a84ad02e6 0x45c07b83db04c6 0x9b4004867e824f))))) (q (q (q (q (w 0x19240a780e48013 0x39622584450846 0x5cc04e812703b9 0xf6c13a840d016e) (w 0x1ba093c015020e 0x39405b814d02a2 0x1be0b983db013a 0x5ea006c3df0019)) (q (w 0x17d2098c0bd04c2 0x133421e811901c6 0x46405b40e382e6 0x49e0838015024e) (w 0x15dc1bf80d30dc5 0x15cc2b7827908a6 0x342a280cd0272 0x4342fa40d38592))) (q (q (w 0x53e07c874f021b 0x32c0b58451030d 0x14dc0cf85ff03b2 0x110c0668139029e) (w 0x2d404e82630826 0xa0421181bb067a 0x41c06985450592 0x4342f840cb801a)) (q (w 0x34e09c841101ae 0x5406980db0761 0x41c0658015013a 0x1514066800d0592) (w 0x34e19e81068197 0xefc12f827b05dd 0x6c4351818903ca 0xd4059856f0a26)))) (q (q (q (w 0x8f425e8573019a 0x9e42298275095a 0x35e2bb82c9001a 0x8612280210241) (w 0x794010815f0221 0x144c0d886a3025e 0x15cc2b780cb019a 0xb24006827908a6)) (q (w 0x35c07080350086 0xb2414084230aee 0x65c12e4021801a 0xb2401085670196) (w 0xeec14a82848043 0x4d40fe40d7877e 0xcdc1dd86db0706 0x564008828b021e))) (q (q (w 0x3e410881830a96 0x9d4256840d0292 0x3e60b980b50172 0x7e41dd8253020d) (w 0x17c429b85ff066e 0x12b4206817301f2 0xb2413c845304ea 0x33401a80b50172)) (q (w 0x3e600680210196 0xb44189862700bd 0x17e144828d0832 0xa0421180f901a5) (w 0x8600682c90042 0x8601081cb0195 0x8042d181b90625 0x2cc24b8173008a)))))))))) (q (q (q (q (w 0x14bc2ee80b50172 0x11c411e84890be2 0x17d413a84ad0502 0x32e307856f006a) (w 0x9ec1798007020d 0x80439c804305da 0x183c06586050416 0x2cc01085d30ade)) (q (w 0x167c161805e800f 0x4c07b80110b56 0x41c0dd80b70d82 0x2d405c814901b2) (w 0x108c21b8489000e 0x9d4206828108e2 0x2cc022820103ca 0x41a009c021092e))) (q (q (w 0x80400985a70136 0x125c0598021008a 0x17a009c4370912 0x6ec05b82c30022) (w 0x1704083857d024a 0x4c3a586f90a4e 0x2d405c80bd0292 0xa0421184370912)) (q (w 0x17a008c275081a 0xc5c02b8603039a 0x79410085630446 0x15cc2c88577008a) (w 0x11c4008856b0a2e 0x125c21b82810912 0x2e405980210292 0x62a008c035016a)))) (q (q (q (w 0x5cc009c643025e 0x98c20984970ad2 0x460108011006a 0x64011806d0415) (w 0x1c00883930c0a 0x1e01080b3017a 0x125c083832700e5 0xd40108007060a)) (q (w 0x15a410882b08023 0x612008c0070022 0x159c083809500ee 0x15bc2b585170ad2) (w 0x108c070800f060a 0x841b682810562 0x4601a8011000e 0x64422b842301a5))) (w 0x125c0b9837b025e 0xd0430280350402 0xaf 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805962143481282566),(1,14698537099),(2,123157047656481),(3,594278925159790848575986196507),(4,1053965469784858657),(5,1360502005278065041754369469295973537257963526),(6,128657893843003),(8,594278925159790876615344652319),(9,94909532335373936232980530),(10,442401),(11,14161666199),(12,131956025974874),(13,1058466322915647623),(14,62568368277671416878448778),(15,554663029886839069312689758230),(16,1080992568462237727),(17,131956093378672),(18,38883468640097755463555171029707120662),(19,549499631638495258),(20,23019339886),(21,4243246582945892982806),(23,4501501008774590324747),(25,94905178183104786346491915),(26,114),(27,1058470171944542382),(28,132506923425997),(29,39881586467462903159788930325106917407),(30,827010140613364059372920627214),(31,39881586467478620966543037805210320918),(32,129758144512174),(34,8855495625552529277082),(35,36876296191787566287208467),(37,6774879467022250653375405060866079),(40,4549518097405046314058125967765590225579147295),(41,36876037883342183842832395),(43,4868360202888055159863471721668634),(45,4501361364196363853850),(48,12766061198457352970266),(49,11745353867),(50,113810125013137),(52,79172287078433),(55,284759759937130980629597642778),(62,549497981565747238),(63,896305464738879200474396319755),(64,166076738787678004475133253249185043701782),(65,2535603292586240827927320664334368),(67,1058466322848080019),(68,517972787932028935),(69,128656685785142),(70,1843254),(71,4612181467718820167712),(80,4501487489178407657542),(82,539804123264991807453610106902),(83,698121171543482423),(84,1843407),(85,121509726306452),(86,3724374189013376848887140576349214346817323031),(87,61146779990770493964377579804865134649),(88,91282164004187465216090159),(93,747945384242406138247038212721022811333011168398747623451),(97,27202970916778938684489734),(98,1302675),(99,263428183122164319427399193828267888759777091649789979),(102,15705309290),(105,1288059732145463322),(106,63140865403071556547436233091981836322),(107,7505328437694155664711705086541842),(111,1288047087694594070),(112,1288047087694594062),(113,422000315813543306372733969493403508228127),(114,6308131477655123569947149833814038),(115,927820696263188522),(116,36876296029657429610512398),(120,4058693556219932827670),(125,2474738731102176432111611596193814),(127,7637740263871853248650),(128,15101272268),(129,124804368777350),(131,86),(132,1360147563759820814),(133,936862533691891787),(141,255045873156951779398740230154),(143,123709756735633),(145,15101288475),(147,93695994266699111994761247),(148,131955220668470),(149,10603577374),(150,1163310),(152,67707889327386155297267739),(153,264949393471234821048244518918),(155,2474726348679469029272290272165894),(157,644057631560024080),(159,17531121683048928624328710),(160,129204361617547),(161,68010157576726805687296022),(162,128656753287214),(163,17377065108894216394974345192507305130466858077347865673482246),(165,247603725516224686323537100806),(169,1396146674501730326),(171,302090618735286746737340006414),(172,1396146124410372118),(173,1053938531213467790),(184,225),(188,921139219441979310386612699218),(189,1008926169741123611),(191,11437499272096421175334),(192,1612349145577283619),(193,4501500967538407948302),(197,1414197357163462698),(198,554634013896064681364890705942),(199,15101288593),(200,11585104749883086422042),(201,14698143759),(202,108203104102101054196080678),(204,3925385812064979690064339979972378182491258912),(205,87420436529254),(206,1433742),(208,284753715345052498620269723679),(209,4501501007125659009062),(210,1080992568060043376),(211,123314603037787426613002316),(212,13892837487),(213,1843345),(214,302084875673628346787643514902),(215,11744526352),(217,128657893744736),(219,34458297014635613919461382),(223,4243215057748501389391),(224,86442697463816229669298198),(226,12027664488512367419398),(227,100949475365900790123454481),(228,1974497),(229,123157046632479),(233,15101198540),(234,123155905888289),(235,120408268595339),(237,4612181467718820184138),(239,15638077608),(240,1657386792058101839),(241,93693927983656080322551830),(243,136129065503743931046655107892832507150342),(245,1058460275534192779),(246,8855450586256848289936),(247,258919083288871352671443380993642800652279382114754575),(249,1058470167917576331),(250,12175256455500821782538),(251,262473514573395310948597170186),(252,896306371875979284963266093101),(253,11585104780670016086058),(254,4501523527323087593514),(255,129207717552333),(257,11745230864),(258,129206508961931),(259,1058466873409265803),(260,8670987648019868237962),(261,1058466322848104590),(262,36876296218841602731540506),(264,3691241495),(265,109412288176132714901774413),(267,1058459725644046478),(268,8043275865428058390560),(269,6774716040197202074068082422571038),(270,1085496168627699915),(275,1080977166776803386),(276,986375739971518522),(279,15101288655),(280,34155954825249060334985233),(281,12322920481182758551622),(283,20871856238),(284,4501500997778400657430),(286,27716960366),(298,1657393389933256784),(299,4501501008774590709802),(301,16175079643),(302,15033819232),(305,28992028782),(306,36876296218835005661773838),(307,58827831918639),(309,15089702383366206349318),(310,11677851755),(311,1080992567254589498),(313,1414189110826254383),(314,28186722414),(316,27918286958),(320,28723593326),(324,1787947744971800582),(326,1841990940500246534),(327,14942272545964605792262),(328,1012721393541430119660534218762),(333,1187886),(334,120410080493714),(335,1058470170803421322),(338,2007261),(340,1769933346462318598),(344,4501500967538407981078),(345,1376310),(355,4501501003276629966880),(356,16108044399),(357,129206173679754),(360,15053106169082507141192),(363,10604388382),(365,12765696388745191374922),(366,27808651527885493341773846),(367,11275468816),(369,549499630833188902),(370,14942272559708702466054),(372,1974318),(381,4501514514075243634720),(383,1785979),(386,517974434247008282),(387,4243246583495850123290),(389,4501469473131100495894),(391,106390084321065885076029457),(393,12987016787981905813536),(394,96217871548446),(398,34760565381070958293868591),(400,4501361364196363853846),(401,193132550029904561722414415878),(403,1080993118353580239),(405,1657386792662138960),(407,36876406926325443863912462),(410,11437373171306787553299),(412,194620672491619),(414,10551929453568162258970),(416,16107036726),(422,10551749296938616569873),(423,563012083009724495),(426,72543814246031371715166240),(428,1053905539421388838),(429,108202698242195238399959087),(430,936862532349648950),(435,106394327572128235501568032),(437,16108069068),(456,131957100494959),(467,12617969311018801094687),(472,4501501008771973242906),(476,24832065637),(483,120407194738827),(485,1080987069696835665),(491,1917051),(494,2332724718724998253256490438705158),(500,100949364658410351719751694),(503,111829918476942290041921591),(506,549499631638560794),(507,103367400792108542871592982),(518,3449143),(519,549495783079403534),(520,4501469454986473979918),(521,3547451),(525,1360215738514006030),(529,3514655),(530,36876480744811541320515610),(532,14647165183078376472610),(533,108202661326189092844003375),(535,113810125045905),(539,227056869556283),(545,3547439),(550,3547447),(553,3416427),(554,10670530583),(556,13825335343),(557,711649014735487006),(558,4501487471584208085018),(560,80273610948710),(564,123151745146919),(566,262466865186225991416331452422),(568,3514703),(573,3514711),(578,3514715),(579,1080944184179867760),(581,13892837515),(583,67707889390464590781087774),(587,227),(588,3449191),(591,927828394320977935),(592,12765709902292852490266),(595,13208922662317742047279),(596,716154810164428846),(597,108202919603130169624551471),(598,3449203),(600,302092129818918418761258516511),(604,100949106403997718168330257),(605,1433702),(611,1376314),(612,927828388281180175),(616,11745353863),(623,1360143716006092842),(627,648550235332927503),(643,111829881506892948957519927),(649,128650578780214),(652,80273610948662),(654,80273610948666),(656,927821796849270862),(674,1425454),(677,11437499272096421175318),(679,11745345566),(681,16174530590),(683,1974326),(684,1080977166776803382),(702,119852807479319),(712,119850391560219),(717,981897974974750798),(720,13825802318),(726,100954161356840806317154318),(727,896341132625796231873543389226),(729,16107503728),(749,15033393248),(770,16107815023),(772,16107552879),(773,15705260155),(775,119853612785691),(780,8855148803293056737310),(787,12987016787981905428497),(789,13892837511),(791,756691608481161231),(793,12987070831177098764368),(794,113258019872839),(798,113811198828698),(800,3514721),(801,131957167767722),(804,3416379),(807,113811198828691),(809,15704481846),(818,927828388549615631),(824,10671571091),(825,8633787858466026315806),(828,113260301770782),(833,119852807610407),(836,1187942),(842,14698143891),(845,783705503623798799),(849,13356005721448725102666),(853,123159127646304),(854,15704383546),(856,15705161839),(858,10604208158),(859,113254932537383),(862,981897979068268571),(863,123),(864,100949475365906288218857546),(866,128646484713515),(867,1376358),(868,14630740022),(870,111830139837875020363948051),(871,14698143879),(872,129207784562827),(874,12322920488329584156742),(876,222108463186019),(878,8265069173412978876431),(879,16107036730),(882,1007670),(884,12322888959833724805134),(889,131956428628064),(900,1080993112984207494),(901,100949475365906288218857486),(902,835600),(905,1666398940054568995),(906,13825335354),(907,128653464559646),(908,8855364983771751915550),(909,79167991635984),(910,1433658),(911,131948911910951),(913,12323069112615382417487),(921,13208364209366475677737),(924,1058466323049865370),(926,128650578780218),(935,11142315362309506523183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2255201,get4 s2255201 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2255201 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xd0c107803303ed 0x12c40d682dd0c92 0x9fc20f82c10586 0x41c04e833d0342) (w 0x8841a0836d02e6 0x1bcc02b80190c0a 0xd40088021000e 0x1adc0ac40078d7e)) (q (w 0x37420740118642 0x183c34181590033 0x9d42068545017a 0x137a019c1730c12) (w 0x442d180578312 0x60c19080430416 0x9d420680b30422 0x108c06982630886))) (q (q (w 0x2f42be405f8502 0x15e02b815880db 0x2f4307868300da 0x98c2218275081a) (w 0x1ce07e81b680db 0x8402f806d01a5 0x182414084230a8a 0xf4189405f800e)) (q (w 0x164401b85630992 0xf62a280d90166 0xdc2b381ef020d 0x16c15880e10ac6) (w 0x108c2388485007a 0x125c21b82810912 0x145c304854506da 0x17c2b480350ae6)))) (q (q (q (w 0x1e35f8021000e 0x3cc0ae815f05bd 0x17e11b8126807b 0xd401e85450c12) (w 0x78c208403d800e 0x794025406d8232 0x2cc0af8327008a 0x125c0938545060a)) (q (w 0xa0423885d7002a 0x1163798275081a 0x41c04e80db00d9 0xf402280348097) (w 0x4c2010c0070042 0x49c2a2830502be 0x9d42068021002a 0xd1409b4021800e))) (q (q (w 0xcd403981a30e66 0xd201ec11902a6 0x1430440218042 0x1afc00380d90042) (w 0x38a003c161000b 0x110c13a840d0272 0x9b401a802184c6 0x5bc13340458a8a)) (q (w 0x151434d841a80ef 0x25613682630886 0x11404a81670565 0x11600280cd000e) (w 0x11641d080370c1d 0x103c19c40958a8a 0x9ac24a847501ae 0x5cc04c80dd0212))))) (q (q (q (q (w 0x9d425680b5017a 0x1a0a04dc2630886 0x15140088159006e 0x4404e809a8023) (w 0x2f404a8275081a 0x5cc24b854506da 0x19240a681908023 0x37c072841f02b2)) (q (w 0x5cc00882110562 0xd40038545008a 0x41c14880508023 0xdc2b184c904ca) (w 0x15ac06c80b90b22 0xa0421184970a2e 0x1462a2856f0742 0x9a42b380610481))) (q (q (w 0x158c26d8043006e 0x14402d834d01c2 0xa042bb8423090a 0x15142b783a1092e) (w 0x140038011006a 0x842a24011808a 0x15a40d980cd04ba 0xdc36e840e80a3)) (q (w 0x3640bd81610a8a 0x1442b484970ba6 0xfd2028c0050022 0x14400385450742) (w 0x442e9856902e6 0x460e58007806a 0x442a280090041 0x260038015019a)))) (q (q (q (w 0x5842a2809500bd 0x1bc07d4021892e 0x2401080110a8a 0x54083809d000a) (w 0x5a42744009800e 0x9d4206804b0023 0x72c2a280f3002a 0x1a2010c007000a)) (q (w 0x1c010805182d2 0xf40084021800a 0x103424c8055009e 0x41c04e827501d2) (w 0x840288011802a 0x1141b681cb0a8a 0x1c00280f30012 0x4e402580268013))) (q (q (w 0x97413a8545081a 0x174c00a81b3019a 0xe8411b804a8043 0x5400281610a8a) (w 0x9e00380090ba6 0x3a40b980490021 0x72c2a283a1031a 0x174c010836d004e)) (q (w 0x41c00a809d0012 0x1635f8005000e 0x2642c0803b0185 0x1cf4017855f0126) (w 0x1e28d86ad0b12 0xd640ca81cf0389 0x262c486ad0b0e 0xb64082813f04ad)))))) (q (q (q (q (q (w 0xeec1df80d70176 0x1c110800902fa 0x4154847308ce 0x160c04e80990126) (w 0x12642af85870a36 0x1cf40178275095a 0x1602000c6ad0b12 0x30a003c00504de)) (q (w 0xb4c001802502ea 0x22439e802f0a36 0x161c2c486ad0306 0xb5417a81788013) (w 0x12cc1918627061e 0x242bf828f008e 0x60c04480070442 0x146c39e802f0002))) (q (q (w 0x16242c0855f0b0e 0x9d4256823d0912 0x524002858b0d5a 0x108c2af80d3006a) (w 0x600286ad0502 0x1540ba816d0265 0x9d4206818302b2 0x129c1b1807d0422)) (q (w 0x9d424c85890b06 0x161c2af81190d5a 0x162c0008545006a 0x70c0994001800a) (w 0xd8c0ba816d00fa 0x464253815906b2 0x16242af85870b06 0x1ab413a8499081a)))) (q (q (q (w 0x27426e80350536 0x162c000810701e6 0x600285810abe 0x110c0b484e70835) (w 0x1400086ad04c6 0x1372000c00105d2 0x26024800782d2 0x157a003c0f3000d)) (q (w 0x8600280118422 0x16042c7830f035d 0x2cc105857f0912 0x60c15880010086) (w 0x1436f858b047a 0xdac02040258042 0x942a2801f042e 0x125c00080d90416))) (q (q (w 0x60c02180b3006a 0x1436f80210562 0x31c0cc8106803f 0xac400f857b06aa) (w 0x160428d85830042 0x12242c5800106da 0xa042388423047a 0xb6a00fc0050dbe)) (q (w 0x794015827f064a 0x57c01b829f0afe 0xd424b80010da2 0x27436f8281090a) (w 0x3cc26e855f020e 0x860028581003e 0x15ec38586650535 0x41c07984dd0042))))) (q (q (q (q (w 0x162c1408471003e 0x16042c380d90dbe 0x860b0801f800a 0x834250804f08d9) (w 0x642bf858f01c2 0x8840108545006e 0xdb42c085870a36 0x121421184970002)) (q (w 0x157c04980990502 0x6402d4001800a 0x42bd80210a8a 0x6002855f0b0e) (w 0x60c01080090a89 0x600f80050002 0x4004c3a105d1 0x1c002801f0b0e))) (q (q (w 0x1afc0028581003e 0x702002c0a90003 0x108c002857b0022 0x1e36f86bf0502) (w 0x4600082110119 0xca00cc1430001 0x641588591014a 0x1c00286050022)) (q (w 0x149c0408106803f 0xac4078860f0d7a 0x4400c801f01b2 0x1afc00380050c0a) (w 0x4612d8000800f 0x1c00cc1c90001 0xafc08f84dc800f 0x162c2bd830b038e)))) (q (q (q (w 0x41c04e80010b0e 0x18141408471002a 0x74c0ef83cc803f 0x5740f682a50202) (w 0x7c093854502be 0x98c226800103fe 0x7e00380050c0a 0x161c2bf83f70af5)) (q (w 0x2f42d686bc8043 0x1514182815f01b6 0x113400f8021024e 0xa04131847108f6) (w 0x27406c80050c0a 0x7e0038015020e 0xa401040118022 0x49c17440258e2a))) (q (q (w 0xba2013c263089a 0x94013802988b2 0x27400f80050022 0xd40038015020e) (w 0x460c78000800f 0x4424f812301d1 0x41c04e800101b2 0x1372008c605002a)) (q (w 0x7e2c3857b0462 0x50a003c6bf000d 0x41eb808d0422 0xb9a013c0070592) (w 0x9ec0af81ed042a 0xcc419982bf074e 0x8bc181828108f6 0xf5c0138107002a))))))) (q (q (q (q (q (q (w 0xae00382c90002 0x9a017c22f0001 0xac2a2802f0022 0x412d800707ae) (w 0x9e0d580008023 0x162c38e801f0a89 0x18bc197401f820e 0x80c25d85b30b42)) (q (w 0x1b4307402b82ba 0x3642a2803f093e 0xac1648263089a 0x41c04e8027003e) (w 0x41eb80d9011a 0x6400280070022 0x82c03382ca8003 0x105a002c0030402))) (q (q (w 0x103c007805d0552 0x1404060854f0a8a 0x3ac27984fb0a12 0x884000809100f6) (w 0x15a003c0b300f2 0x14242a785450232 0x110c000842f09f6 0x3e0598263089a)) (q (w 0x427d813b01d9 0x14003800e8023 0x1d3c2a240058166 0x98c22185090a9e) (w 0x142c11080790022 0x2cc2178001000a 0x1e17982c6800b 0xd2007c163098d)))) (q (q (q (w 0x140078011860a 0x660518228800b 0x116c04280390155 0xb1c12386190036) (w 0x1ce4176801705e6 0x5e10080010006 0x1094097849706f5 0x2cc01a820109f6)) (q (w 0xc5200bc001002e 0x114c17881e50d46 0xcdc1df827b04f2 0x144413a84ad0a12) (w 0x5cc06685450002 0x5cc139800109f6 0x427d82630826 0x5c01a80b3019a))) (q (q (w 0x4400280010a06 0x3fa008c00109f6 0x8842a284a90c9e 0x33c04380ea802f) (w 0x6c31581028037 0xb4c00b8149006e 0x740ad40178006 0x6e31e80750c9e)) (q (w 0x160200ec62b0451 0x1a5428e401f8162 0xc00e80ed00e2 0x9e0b98272803b) (w 0x3341318413003a 0xc00b801b0a8a 0x154a008c011006a 0xc3c286801d8002))))) (q (q (q (q (w 0x140c14086410a22 0x426a80110a02 0x42c250402b800a 0x15fc10c858f048e) (w 0x18f405983050b02 0x76a017c281090a 0xa7c0f2810704fe 0x8642c7824703d6)) (q (w 0x17d2019c4970afe 0x46438d871f061e 0x24405380ea806f 0x1b1a01cc17302b2) (w 0x464341803702ca 0xa0432080330072 0xbc2a28263089a 0xce00280110056))) (q (q (w 0xc1428382e50db1 0xe408c8117020e 0xcc2c0852b0b7e 0x12b4131844d06da) (w 0xac017854504ea 0x87411f40338022 0x161c255835f036a 0x9642c5873d094e)) (q (w 0x160426e8219048e 0x151401980cd004e 0x12641318413005e 0xac008800504ea) (w 0x7c0664005806a 0x7e09c82e28023 0x332015c01707ad 0x4aa017c01b04da)))) (q (q (q (w 0x1422019c50d072e 0x1400080330012 0x1d40ce40098d7e 0x18ac0cd40338c12) (w 0x6a4004403b8916 0xec2002c6bf000a 0xe1423581f50062 0x7f40fc83730852)) (q (w 0x145c2b5851300ee 0xd42b7827908a6 0x8842b781130aee 0x151400f86c505a6) (w 0x5c2af80030036 0xbc00084f90056 0x13e40018017019a 0x10ba001c0050002))) (q (q (w 0xd9c123806506ba 0x13e42bb82f9011e 0x19042b385690002 0x155c36483410502) (w 0x121a001c0050006 0x662002c02309a2 0x190c097810703f6 0x11c4169849706da)) (q (w 0x98c20982810c82 0x2600186050d7e 0x118428e81190071 0x81c1e580068037) (w 0x1b3c00d4007878e 0x125c00940238d2a 0x16040b982630826 0xc30286bf0012)))))) (q (q (q (q (q (w 0x5a410d85448013 0xa04238810702c2 0x140c35a84fd0a12 0x7ca009c0010cf2) (w 0x1134011402b81a2 0x151422c86bf04c6 0x125c009802b02c2 0x123a004c0030012)) (q (w 0x181400085030e32 0x8e11382188027 0x1a0c08c8689006d 0x113414086410072) (w 0x181401182ff04c6 0x15fc34180388047 0xae17f8263089a 0x166c25d87230339))) (q (q (w 0x11c40af83cb058e 0x181408382ff0502 0x8c2a280030012 0x8e00180090026) (w 0x10c0a381d10dd1 0x24404f809701de 0xfdc0de81bf0532 0x1674083827f07de)) (q (w 0x160429585bf0ba6 0x12b400980230b9e 0x9d4238847b090a 0xbfc00186050502) (w 0xb5c26a40138012 0x19e427e848f049e 0x25c0f340238002 0x92c04181db013e)))) (q (q (q (w 0x15ec10c858f0042 0x9fc389828108f6 0x8617f8275095a 0x17d4386824f011d) (w 0x8401c81190d6e 0x12b42a283b90056 0x98c13a8161089a 0xa4011810705fe)) (q (w 0xc1422a82388043 0x1674355827f037a 0x140c2c085bf0ba6 0xbfc00981070042) (w 0x2600180010012 0x1c2c161808907b9 0x1fc10983bf020e 0x5cc17d83130ce6))) (q (q (w 0x13ec27e85090a1a 0x1904238850509e6 0x114c13a84ad0502 0x4e1eb839104f2) (w 0x7e41e2813d0295 0xefc14185ab0b5e 0xcdc08a811d0776 0x167c28f81730072)) (q (w 0x98c226857b0b46 0x9e42298275095a 0x8608383d70722 0x1b540f880890015) (w 0x1c2c18982c3015a 0xd5411381bd0d82 0x11c42c185870b16 0x12640c082810c82))))) (q (q (q (q (w 0x1ba4057400b84ea 0xc1405980ed0086 0xa5c16180ad0a96 0xbec12681e10626) (w 0x1134140864108e2 0x8e11e84a504c6 0x8c0d281d70009 0x60400580270a8a)) (q (w 0x400981070042 0x12641318413019a 0xf5c001839104ea 0x4e403e400b8012) (w 0x160412e854508d2 0x2400583d7019a 0x161c18e81068017 0x9c0b085450af6))) (q (q (w 0x98c20981610a8a 0xc1eb80cd0d62 0x2601a800b0012 0x2e34a86cf0a41) (w 0x7a009c119003d 0x1462011c57b0d6e 0x1c36780c90ce2 0x159a003c1290ad2)) (q (w 0x1b942bb8007011e 0x1564094800109f2 0x155c00180090ad2 0xd3c2b140078012) (w 0x1c06685690ae6 0x9e00485770006 0x46c0bb86cd08b9 0x7e403f801f00ee)))) (q (q (q (w 0x5842b785130a8a 0x114c13a84ad0ad6 0x157c2bb802704f2 0x22c32980cd0ac6) (w 0xd40018009000e 0x1e05983068007 0x75c34a84d10e11 0x173412880a08013)) (q (w 0x7e27885ab0c6a 0x9e0628063090d 0x1692014c4bb0a89 0x7c2ff40218042) (w 0xbe03a8544803f 0x1512018c4d10a89 0x142a240378282 0xf60eb8544800b))) (q (q (w 0x1512004c0090a89 0x5742a24027804e 0xe8414d8068807f 0xb4406a40418a12) (w 0xcd41b18361051a 0x4641ad805902fe 0x1b04319802d03aa 0xc9c27e87190e16)) (q (w 0x142428284f3092e 0x113411e84bd0912 0x11c413a849904c6 0x41c28180410502) (w 0x13ec01a85110a1a 0xb635f80030002 0x3d41b182590655 0xa242288427030e)))))))) (q (q (q (q (q (w 0x5fc0ac809f05ca 0x2fc1e2812b0232 0x5cc18283ef0182 0x144401a84f3020e) (w 0x13ec286802d0a02 0x113411e84a50a12 0x10413a84ad04c6 0x1afc00180010a06)) (q (w 0x1d3c0ea401d803a 0x98c221850b0a12 0x13ec00e800d0e2e 0x1472000c0010006) (w 0x812006c0c50916 0x1b40ab401d80d6 0xd0c039809f00b2 0x9d424c80530856))) (q (q (w 0x98c2268119066a 0x16042ed859d005b 0xbc0964041820e 0x41748008805f) (w 0x3b400c80ee8013 0x162c2bd870b0086 0xb400540198b02 0x98c22680190072)) (q (w 0x1afc083828108e2 0xdb40b48119078e 0x2422c8689002e 0x103a005c001002e) (w 0x1afc00080090326 0x794064829c805b 0x13a4026869507d2 0x2c01685d30b46)))) (q (q (q (w 0x2422c828108e2 0x2635f8001002e 0x104c0c5812f0411 0x1afc263817304c6) (w 0xbc01a8605092e 0x401b82e9007e 0xc14263400b8012 0x58c0b480b30066)) (q (w 0x5e0008035085e 0x2c31580c50035 0x11340008035003a 0xc1200dc6bf04c6) (w 0x45c19c849305ca 0x7601c85070232 0x6c1d080690ba5 0x5e0058003002e))) (q (q (w 0x24417c800701d5 0x1c4c00e80250b1e 0x98c226802b04fe 0xd422c8275095a) (w 0x11a401c8040800f 0xdb400085810ba6 0x5c22c8263089a 0x5c00386bf0016)) (q (w 0xdb435f80090016 0x161a003c001020e 0xa340d340098032 0xa54141800503d2) (w 0xefc1ab82330692 0x6f408e807f0776 0x12b424c803d066e 0x11c413c845304ea))))) (q (q (q (w 0xe40c081730502 0x1264131844d0042 0xd40a286b104ea 0x2414d83cb0052) (w 0x1afc14082e908e2 0x51435880cd020e 0x9a002c0070002 0x7c1e5803104aa)) (q (w 0x129406682e90536 0x1ac4002860b047a 0x41c0038001028a 0x12e400984dc800b) (w 0x261ce828108e2 0xe7435f8013001d 0x1a2400380cd000a 0x161c09c80e68017))) (q (q (w 0xe7408380230012 0x18ac00640098d7e 0x34009803a801b 0x110c00580110012) (w 0xe7400086bf04c6 0x600380cd000a 0x5c400080150005 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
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
  intro h76 h78 h96 h97 h111 h123 h124
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u80 := (R u96 (R u78 (R u76 Z815 76) 78) 96)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u124 (R u96 (R u76 Z1439 76) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u95 := (R u127 (R u123 Z3259 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u94 := (R (R u96 (R (R (R Z1655 u80 80) u92 92) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1657 u80 80) u92 92) u95 95) 96) u128 128)
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3050 123) 124) 127)
  have u91 := (R u127 (R u124 (R u123 Z3051 123) 124) 127)
  have u86 := (R u94 (R u88 (R u82 Z1113 82) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have good : Claims4 f s2255201 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1892,Z3319,(R (R Z4166 u121 121) u126 126)⟩,⟨(R u1 Z424 1),Z2077,Z3735,(R u1 Z424 1)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2357,Z3971,(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1364 u59 59),Z2756,(R Z4056 u93 93),(R Z1364 u59 59)⟩⟩,⟨⟨(R u65 Z130 65),Z1958,Z3463,(R u65 Z130 65)⟩,⟨(R u76 Z539 76),(R u98 Z2152 98),Z3806,(R u76 Z539 76)⟩,⟨(R (R Z967 u91 91) u115 115),(R u63 Z2402 63),Z3994,(R (R Z967 u91 91) u115 115)⟩,⟨(R u34 (R u1 Z1666 1) 34),(R u63 Z2824 63),Z4107,(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z2008 u111 111) u119 119),Z3542,(R u65 Z239 65)⟩,⟨Z638,Z2224,Z3875,Z638⟩,⟨Z1065,(R (R (R Z2538 u97 97) u115 115) u121 121),(R Z4016 u126 126),Z1065⟩,⟨Z1765,Z2965,Z4125,Z1765⟩⟩,⟨⟨Z328,Z2042,Z3637,Z328⟩,⟨Z748,Z2302,(R Z3907 u107 107),Z748⟩,⟨(R u96 (R u88 Z1217 88) 96),Z2653,(R Z4036 u91 91),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u98 Z1838 98),(R u63 Z3140 63),Z4143,(R u98 Z1838 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1900 u97 97),Z3327,(R u65 Z29 65)⟩,⟨(R u65 Z447 65),(R (R Z2112 u97 97) u107 107),Z3758,(R u65 Z447 65)⟩,⟨(R u82 Z901 82),(R u78 Z2368 78),(R Z3975 u115 115),(R u82 Z901 82)⟩,⟨Z1464,Z2773,(R Z4060 u93 93),Z1464⟩⟩,⟨⟨(R u1 Z205 1),Z1964,Z3488,(R u1 Z205 1)⟩,⟨(R (R u76 Z613 76) u80 80),Z2172,Z3830,(R (R u76 Z613 76) u80 80)⟩,⟨(R u88 (R u82 Z997 82) 88),Z2456,Z3998,(R u88 (R u82 Z997 82) 88)⟩,⟨(R u98 Z1735 98),(R Z2881 u24 24),(R Z4111 u121 121),(R u98 Z1735 98)⟩⟩,⟨⟨Z308,Z2013,Z3577,Z308⟩,⟨(R u78 Z648 78),(R u76 Z2262 76),Z3881,(R u78 Z648 78)⟩,⟨Z1129,(R u34 (R u18 Z2561 18) 34),Z4022,Z1129⟩,⟨(R (R (R Z1796 u97 97) u107 107) u115 115),(R (R (R Z3016 u90 90) u121 121) u126 126),Z4129,(R (R (R Z1796 u97 97) u107 107) u115 115)⟩⟩,⟨⟨Z340,Z2047,Z3661,Z340⟩,⟨(R (R Z771 u80 80) u95 95),(R Z2324 u111 111),(R Z3912 u115 115),(R (R Z771 u80 80) u95 95)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R u124 Z2690 124),(R Z4041 u91 91),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z1855,(R u63 Z3234 63),(R Z4147 u121 121),Z1855⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u34 Z1916 34),Z3337,(R u1 Z100 1)⟩,⟨Z512,(R u34 Z2119 34),Z3764,Z512⟩,⟨Z922,(R u63 Z2388 63),(R Z3980 u126 126),Z922⟩,⟨Z1473,(R u63 Z2808 63),(R Z4081 u107 107),Z1473⟩⟩,⟨⟨(R u1 Z212 1),Z1971,Z3500,(R u1 Z212 1)⟩,⟨(R (R (R u76 Z617 76) u80 80) u92 92),Z2183,Z3841,(R (R (R u76 Z617 76) u80 80) u92 92)⟩,⟨Z1025,(R (R (R Z2484 u80 80) u111 111) u128 128),(R Z4006 u115 115),Z1025⟩,⟨(R u98 Z1742 98),(R u88 Z2904 88),(R Z4116 u107 107),(R u98 Z1742 98)⟩⟩,⟨⟨Z315,Z2021,Z3586,Z315⟩,⟨Z659,(R u124 (R u76 Z2269 76) 124),Z3885,Z659⟩,⟨Z1148,(R u98 (R u82 Z2587 82) 98),Z4026,Z1148⟩,⟨(R u34 Z1810 34),(R u63 Z3126 63),Z4134,(R u34 Z1810 34)⟩⟩,⟨⟨Z344,Z2055,Z3686,Z344⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2328 u111 111) u125 125),(R Z3917 u126 126),(R (R Z776 u95 95) u111 111)⟩,⟨Z1247,Z2722,(R Z4045 u91 91),Z1247⟩,⟨Z1868,(R u63 Z3245 63),(R Z4154 u115 115),Z1868⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1937 98),Z3385,(R u65 Z125 65)⟩,⟨Z529,(R u34 Z2131 34),Z3787,Z529⟩,⟨Z935,(R u63 Z2396 63),(R Z3984 u91 91),Z935⟩,⟨(R u63 Z1571 63),(R u63 Z2817 63),(R Z4103 u107 107),(R u63 Z1571 63)⟩⟩,⟨⟨(R u65 Z232 65),Z1983,Z3536,(R u65 Z232 65)⟩,⟨Z632,(R Z2193 u59 59),Z3866,Z632⟩,⟨Z1038,Z2511,Z4010,Z1038⟩,⟨Z1753,(R Z2933 u59 59),(R Z4120 u107 107),Z1753⟩⟩,⟨⟨Z319,Z2031,Z3596,Z319⟩,⟨Z724,Z2294,Z3900,Z724⟩,⟨Z1155,(R Z2616 u59 59),Z4030,Z1155⟩,⟨(R u98 Z1828 98),(R u63 Z3136 63),(R Z4138 u121 121),(R u98 Z1828 98)⟩⟩,⟨⟨Z353,Z2063,Z3719,Z353⟩,⟨(R u18 (R u1 Z836 1) 18),Z2332,(R Z3964 u91 91),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1297 18),(R (R Z2750 u119 119) u125 125),(R Z4051 u93 93),(R u18 Z1297 18)⟩,⟨Z1877,(R u63 Z3267 63),(R Z4159 u121 121),Z1877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1893,Z3321,(R u65 Z24 65)⟩,⟨(R u1 Z426 1),Z2080,Z3737,(R u1 Z426 1)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u78 Z2359 78),Z3972,(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1366 u59 59),Z2757,(R Z4057 u93 93),(R Z1366 u59 59)⟩⟩,⟨⟨(R u76 Z185 76),Z1959,Z3465,(R u76 Z185 76)⟩,⟨(R u76 Z543 76),(R u98 Z2154 98),Z3823,(R u76 Z543 76)⟩,⟨(R u18 Z972 18),Z2446,(R Z3995 u107 107),(R u18 Z972 18)⟩,⟨(R u34 (R u1 Z1668 1) 34),(R u63 Z2826 63),(R Z4108 u115 115),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨Z300,(R (R Z2009 u111 111) u119 119),Z3543,Z300⟩,⟨(R Z643 u14 14),Z2228,Z3878,(R Z643 u14 14)⟩,⟨(R (R Z1070 u86 86) u93 93),(R u34 (R u18 Z2551 18) 34),(R Z4017 u91 91),(R (R Z1070 u86 86) u93 93)⟩,⟨Z1766,Z2971,Z4126,Z1766⟩⟩,⟨⟨Z331,Z2043,Z3639,Z331⟩,⟨Z749,Z2307,Z3908,Z749⟩,⟨(R u96 (R u88 Z1225 88) 96),Z2654,(R Z4038 u91 91),(R u96 (R u88 Z1225 88) 96)⟩,⟨(R u98 Z1840 98),Z3194,Z4144,(R u98 Z1840 98)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1903 u97 97),Z3331,(R u65 Z31 65)⟩,⟨(R u65 Z450 65),(R (R (R Z2114 u97 97) u107 107) u121 121),Z3759,(R u65 Z450 65)⟩,⟨(R u82 Z909 82),(R u78 Z2370 78),Z3976,(R u82 Z909 82)⟩,⟨(R Z1469 u30 30),Z2782,(R Z4061 u93 93),(R Z1469 u30 30)⟩⟩,⟨⟨(R u1 Z206 1),Z1965,Z3491,(R u1 Z206 1)⟩,⟨(R (R (R u76 Z614 76) u80 80) u92 92),Z2174,Z3835,(R (R (R u76 Z614 76) u80 80) u92 92)⟩,⟨(R u88 (R u82 Z1008 82) 88),Z2458,Z3999,(R u88 (R u82 Z1008 82) 88)⟩,⟨(R u98 Z1736 98),(R Z2883 u24 24),(R Z4113 u126 126),(R u98 Z1736 98)⟩⟩,⟨⟨Z309,Z2016,Z3578,Z309⟩,⟨(R u78 Z651 78),(R u124 (R u76 Z2265 76) 124),Z3882,(R u78 Z651 78)⟩,⟨Z1141,(R u98 (R u82 Z2577 82) 98),(R Z4023 u107 107),Z1141⟩,⟨(R u34 Z1800 34),(R u124 (R u123 Z3105 123) 124),(R Z4130 u121 121),(R u34 Z1800 34)⟩⟩,⟨⟨Z341,Z2051,Z3665,Z341⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R (R Z2325 u111 111) u125 125),Z3913,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨Z1236,(R Z2696 u115 115),(R Z4042 u91 91),Z1236⟩,⟨Z1860,(R u63 Z3238 63),(R Z4148 u121 121),Z1860⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u34 Z1922 34),Z3339,(R u1 Z101 1)⟩,⟨Z524,(R u34 Z2122 34),Z3773,Z524⟩,⟨Z924,(R u63 Z2390 63),Z3981,Z924⟩,⟨(R u63 Z1566 63),(R u63 Z2811 63),(R Z4091 u115 115),(R u63 Z1566 63)⟩⟩,⟨⟨(R u1 Z213 1),Z1979,Z3505,(R u1 Z213 1)⟩,⟨Z618,Z2185,Z3848,Z618⟩,⟨Z1027,(R (R (R Z2485 u80 80) u111 111) u128 128),Z4007,Z1027⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2906 u119 119) u128 128),(R Z4117 u107 107),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩,⟨⟨Z316,Z2026,Z3591,Z316⟩,⟨(R u94 (R u78 Z703 78) 94),Z2276,Z3886,(R u94 (R u78 Z703 78) 94)⟩,⟨(R Z1151 u24 24),Z2598,Z4027,(R Z1151 u24 24)⟩,⟨(R u34 Z1811 34),(R u63 Z3127 63),(R Z4135 u115 115),(R u34 Z1811 34)⟩⟩,⟨⟨Z345,Z2057,Z3703,Z345⟩,⟨Z786,Z2329,Z3961,Z786⟩,⟨Z1248,Z2726,(R Z4046 u91 91),Z1248⟩,⟨Z1872,(R u63 Z3246 63),(R (R Z4155 u115 115) u121 121),Z1872⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1942 98),Z3445,(R u65 Z127 65)⟩,⟨Z530,(R u98 Z2145 98),Z3789,Z530⟩,⟨Z936,(R u63 Z2398 63),(R Z3985 u93 93),Z936⟩,⟨(R u63 Z1572 63),(R u63 Z2820 63),Z4104,(R u63 Z1572 63)⟩⟩,⟨⟨(R u65 Z233 65),Z1984,Z3538,(R u65 Z233 65)⟩,⟨Z633,(R Z2195 u59 59),Z3868,Z633⟩,⟨Z1039,Z2512,(R Z4011 u121 121),Z1039⟩,⟨Z1754,(R Z2934 u59 59),(R (R Z4121 u107 107) u121 121),Z1754⟩⟩,⟨⟨Z320,Z2039,Z3613,Z320⟩,⟨Z726,Z2297,(R Z3901 u91 91),Z726⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2619 u59 59),(R Z4031 u121 121),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u98 Z1829 98),(R u63 Z3137 63),(R Z4140 u126 126),(R u98 Z1829 98)⟩⟩,⟨⟨(R u1 Z417 1),Z2064,Z3722,(R u1 Z417 1)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2341,(R Z3965 u93 93),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1303 18),(R (R Z2752 u119 119) u125 125),(R Z4053 u93 93),(R u18 Z1303 18)⟩,⟨Z1880,(R u63 Z3272 63),(R Z4161 u126 126),Z1880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1894,Z3323,(R u65 Z26 65)⟩,⟨(R u65 Z441 65),Z2086,Z3739,(R u65 Z441 65)⟩,⟨(R u18 Z894 18),(R u78 Z2362 78),Z3973,(R u18 Z894 18)⟩,⟨(R Z1367 u59 59),Z2761,(R Z4058 u93 93),(R Z1367 u59 59)⟩⟩,⟨⟨(R u76 Z187 76),Z1961,Z3467,(R u76 Z187 76)⟩,⟨(R (R Z564 u91 91) u107 107),(R u98 Z2160 98),Z3826,(R (R Z564 u91 91) u107 107)⟩,⟨(R u18 Z974 18),Z2448,(R Z3996 u107 107),(R u18 Z974 18)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z2859,Z4109,(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨Z303,(R (R Z2010 u111 111) u119 119),Z3574,Z303⟩,⟨(R u78 Z645 78),(R (R Z2249 u12 12) u60 60),Z3879,(R u78 Z645 78)⟩,⟨(R (R Z1074 u86 86) u93 93),(R u34 (R u18 Z2557 18) 34),(R Z4018 u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z1768,Z2972,(R Z4127 u115 115),Z1768⟩⟩,⟨⟨Z335,Z2045,Z3641,Z335⟩,⟨Z750,Z2320,Z3909,Z750⟩,⟨(R u96 (R u88 Z1226 88) 96),(R Z2671 u60 60),(R (R Z4039 u91 91) u107 107),(R u96 (R u88 Z1226 88) 96)⟩,⟨Z1852,(R Z3200 u30 30),Z4145,Z1852⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u34 Z1906 34),Z3333,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u78 (R u76 Z486 76) 78),(R (R (R Z2116 u97 97) u107 107) u121 121),Z3762,(R u78 (R u76 Z486 76) 78)⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90),(R Z2376 u126 126),Z3977,(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90)⟩,⟨(R Z1470 u30 30),(R (R Z2804 u86 86) u126 126),(R (R Z4062 u93 93) u121 121),(R Z1470 u30 30)⟩⟩,⟨⟨(R u1 Z207 1),Z1968,Z3493,(R u1 Z207 1)⟩,⟨(R (R u76 Z615 76) u92 92),Z2179,Z3837,(R (R u76 Z615 76) u92 92)⟩,⟨(R u88 (R u82 Z1009 82) 88),Z2459,Z4000,(R u88 (R u82 Z1009 82) 88)⟩,⟨(R u98 Z1737 98),(R Z2884 u24 24),(R Z4114 u107 107),(R u98 Z1737 98)⟩⟩,⟨⟨Z310,Z2019,Z3579,Z310⟩,⟨(R u78 Z653 78),(R u76 Z2267 76),Z3883,(R u78 Z653 78)⟩,⟨Z1142,(R u98 (R u82 Z2583 82) 98),Z4024,Z1142⟩,⟨(R u34 Z1801 34),(R (R u124 (R Z3123 u92 92) 124) u128 128),(R Z4132 u126 126),(R u34 Z1801 34)⟩⟩,⟨⟨Z342,Z2052,Z3670,Z342⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R (R Z2326 u111 111) u125 125),Z3914,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨Z1239,Z2700,(R Z4043 u91 91),Z1239⟩,⟨Z1866,(R u63 Z3239 63),(R Z4152 u126 126),Z1866⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u98 Z1932 98),Z3341,(R u65 Z115 65)⟩,⟨Z525,(R u34 Z2125 34),Z3774,Z525⟩,⟨Z926,(R u63 Z2392 63),Z3982,Z926⟩,⟨(R u63 Z1568 63),(R u63 Z2814 63),Z4095,(R u63 Z1568 63)⟩⟩,⟨⟨(R u65 Z221 65),Z1980,Z3517,(R u65 Z221 65)⟩,⟨Z630,Z2188,Z3854,Z630⟩,⟨Z1032,(R (R (R Z2486 u80 80) u111 111) u128 128),Z4008,Z1032⟩,⟨Z1746,Z2920,(R (R Z4118 u107 107) u115 115),Z1746⟩⟩,⟨⟨Z317,Z2028,Z3594,Z317⟩,⟨(R u94 (R u78 Z716 78) 94),Z2283,Z3897,(R u94 (R u78 Z716 78) 94)⟩,⟨(R Z1153 u24 24),Z2606,(R Z4028 u115 115),(R Z1153 u24 24)⟩,⟨(R u98 Z1826 98),(R u63 Z3128 63),Z4136,(R u98 Z1826 98)⟩⟩,⟨⟨Z346,Z2059,Z3706,Z346⟩,⟨(R (R (R Z798 u12 12) u14 14) u32 32),Z2330,Z3962,(R (R (R Z798 u12 12) u14 14) u32 32)⟩,⟨Z1251,(R (R Z2747 u119 119) u125 125),(R (R Z4047 u91 91) u121 121),Z1251⟩,⟨Z1874,(R u63 (R Z3247 u59 59) 63),(R (R Z4157 u115 115) u126 126),Z1874⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1943 98),Z3460,(R u65 Z128 65)⟩,⟨Z531,(R u98 Z2148 98),Z3799,Z531⟩,⟨Z937,(R u63 Z2399 63),(R Z3986 u93 93),Z937⟩,⟨(R u63 Z1573 63),(R u63 Z2821 63),Z4105,(R u63 Z1573 63)⟩⟩,⟨⟨(R u65 Z237 65),Z1988,Z3539,(R u65 Z237 65)⟩,⟨Z634,(R Z2196 u59 59),Z3873,Z634⟩,⟨Z1043,Z2513,(R Z4012 u121 121),Z1043⟩,⟨Z1763,(R Z2935 u59 59),(R (R Z4123 u107 107) u126 126),Z1763⟩⟩,⟨⟨Z322,Z2040,Z3620,Z322⟩,⟨Z735,Z2299,(R Z3902 u93 93),Z735⟩,⟨(R u96 (R u88 Z1213 88) 96),(R Z2620 u59 59),(R Z4033 u126 126),(R u96 (R u88 Z1213 88) 96)⟩,⟨(R u98 Z1836 98),(R u63 Z3138 63),(R Z4141 u115 115),(R u98 Z1836 98)⟩⟩,⟨⟨(R u1 Z421 1),Z2067,Z3725,(R u1 Z421 1)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2343,Z3969,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1355,Z2753,(R (R Z4054 u93 93) u107 107),Z1355⟩,⟨Z1881,Z3317,(R Z4162 u121 121),Z1881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1898,Z3325,(R u65 Z28 65)⟩,⟨(R u65 Z443 65),Z2089,Z3756,(R u65 Z443 65)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u78 Z2364 78),Z3974,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R (R Z1420 u12 12) u32 32) u60 60),Z2762,(R (R Z4059 u93 93) u115 115),(R (R (R Z1420 u12 12) u32 32) u60 60)⟩⟩,⟨⟨(R Z190 u66 66),Z1962,Z3471,(R Z190 u66 66)⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R u98 Z2161 98),Z3829,(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨(R u18 Z985 18),Z2453,Z3997,(R u18 Z985 18)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z2880,Z4110,(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z305,Z2011,Z3575,Z305⟩,⟨(R u78 Z646 78),(R u124 Z2261 124),Z3880,(R u78 Z646 78)⟩,⟨(R u18 Z1083 18),(R u34 (R u18 Z2560 18) 34),Z4020,(R u18 Z1083 18)⟩,⟨Z1779,(R Z2991 u60 60),Z4128,Z1779⟩⟩,⟨⟨Z336,Z2046,Z3644,Z336⟩,⟨Z761,(R (R Z2323 u111 111) u125 125),Z3911,Z761⟩,⟨(R u88 Z1227 88),(R Z2673 u60 60),(R Z4040 u91 91),(R u88 Z1227 88)⟩,⟨Z1854,(R Z3201 u30 30),Z4146,Z1854⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u34 Z1910 34),Z3335,(R u1 Z99 1)⟩,⟨(R u78 (R u76 Z498 76) 78),Z2117,Z3763,(R u78 (R u76 Z498 76) 78)⟩,⟨Z917,(R u63 Z2385 63),(R Z3978 u121 121),Z917⟩,⟨(R Z1471 u30 30),(R (R Z2805 u86 86) u126 126),(R (R Z4064 u93 93) u126 126),(R Z1471 u30 30)⟩⟩,⟨⟨(R u1 Z211 1),Z1970,Z3495,(R u1 Z211 1)⟩,⟨(R (R (R u76 Z616 76) u80 80) u92 92),Z2181,Z3840,(R (R (R u76 Z616 76) u80 80) u92 92)⟩,⟨Z1023,Z2460,(R Z4005 u115 115),Z1023⟩,⟨(R u98 Z1739 98),Z2897,(R Z4115 u107 107),(R u98 Z1739 98)⟩⟩,⟨⟨Z314,Z2020,Z3585,Z314⟩,⟨Z657,(R u124 (R u76 Z2268 76) 124),Z3884,Z657⟩,⟨Z1145,(R u98 (R u82 Z2586 82) 98),Z4025,Z1145⟩,⟨(R u34 Z1802 34),(R u63 Z3125 63),Z4133,(R u34 Z1802 34)⟩⟩,⟨⟨Z343,Z2054,Z3684,Z343⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R Z2327 u125 125),(R Z3915 u121 121),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨Z1242,Z2721,(R (R Z4044 u91 91) u115 115),Z1242⟩,⟨Z1867,(R u63 Z3244 63),(R Z4153 u115 115),Z1867⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u98 Z1936 98),Z3384,(R u65 Z116 65)⟩,⟨Z528,(R u34 Z2128 34),Z3786,Z528⟩,⟨Z934,(R u63 Z2394 63),(R Z3983 u91 91),Z934⟩,⟨(R u63 Z1569 63),(R u63 Z2815 63),(R Z4097 u121 121),(R u63 Z1569 63)⟩⟩,⟨⟨(R u65 Z231 65),Z1982,Z3524,(R u65 Z231 65)⟩,⟨Z631,(R Z2191 u59 59),Z3861,Z631⟩,⟨Z1037,Z2499,Z4009,Z1037⟩,⟨Z1751,Z2922,(R Z4119 u107 107),Z1751⟩⟩,⟨⟨Z318,Z2029,Z3595,Z318⟩,⟨(R (R u78 Z719 78) u80 80),Z2285,Z3899,(R (R u78 Z719 78) u80 80)⟩,⟨(R Z1154 u24 24),(R Z2615 u59 59),Z4029,(R Z1154 u24 24)⟩,⟨(R u98 Z1827 98),(R u63 Z3135 63),Z4137,(R u98 Z1827 98)⟩⟩,⟨⟨Z349,Z2060,Z3716,Z349⟩,⟨(R u18 (R u1 Z833 1) 18),Z2331,Z3963,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1254,(R (R Z2748 u119 119) u125 125),(R (R Z4049 u91 91) u126 126),Z1254⟩,⟨Z1875,(R u63 Z3266 63),Z4158,Z1875⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z1948 98),Z3462,(R u65 Z129 65)⟩,⟨Z532,(R u98 Z2151 98),Z3803,Z532⟩,⟨Z940,(R u63 Z2401 63),Z3993,Z940⟩,⟨(R u34 (R u1 Z1663 1) 34),(R u63 Z2823 63),Z4106,(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z2005 u111 111) u119 119),Z3540,(R u65 Z238 65)⟩,⟨Z637,Z2223,Z3874,Z637⟩,⟨Z1044,(R (R Z2537 u97 97) u115 115),(R Z4015 u126 126),Z1044⟩,⟨Z1764,(R Z2938 u59 59),Z4124,Z1764⟩⟩,⟨⟨Z323,Z2041,Z3632,Z323⟩,⟨Z747,Z2300,Z3906,Z747⟩,⟨(R u96 (R u88 Z1216 88) 96),Z2647,(R (R Z4034 u91 91) u93 93),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u98 Z1837 98),(R u63 Z3139 63),(R Z4142 u115 115),(R u98 Z1837 98)⟩⟩,⟨⟨(R u1 Z423 1),Z2076,Z3733,(R u1 Z423 1)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2356,(R Z3970 u107 107),(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1363 u59 59),Z2755,(R Z4055 u93 93),(R Z1363 u59 59)⟩,⟨Z1886,Z3318,(R Z4164 u126 126),Z1886⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
