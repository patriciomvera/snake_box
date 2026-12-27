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
private def s2404288 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 58829979639883) (lf 115457138689183988937637950) (lf 141838208024582)) (node (lf 14832607381) (lf 67626072629275) (lf 3211591) (lf 14832607381)) (node (lf 15906218155) (lf 137454927315179) (lf 102264245534736) (lf 15906218155)) (node (lf 93696104730989123407855654) (lf 2023543) (lf 128657222615126) (lf 93696104730989123407855654))) (node (node (lf 25840603750411) (lf 15973613775) (lf 3293443) (lf 25840603750411)) (node (lf 160532187676712) (lf 15101305051) (lf 3539287) (lf 160532187676712)) (node (lf 105015105904807) (lf 1957999) (lf 123155906297886) (lf 105015105904807)) (node (lf 103916399583387) (lf 16443580633) (lf 131956831289446) (lf 103916399583387))) (node (node (lf 3422773267) (lf 131955422773392) (lf 3178789) (lf 3422773267)) (node (lf 100067236446375) (lf 106390194929471084095471648) (lf 3457387) (lf 100067236446375)) (node (lf 132503030849681) (lf 16040943823) (lf 131953610063926) (lf 132503030849681)) (node (lf 2072765) (lf 16980599027) (lf 2072765) (lf 2072765))) (node (node (lf 1269787) (lf 103367511432038389123694614) (lf 3424567) (lf 1269787)) (node (lf 58827831894059) (lf 135255904018598) (lf 3309941) (lf 58827831894059)) (node (lf 133603213631667) (lf 111830139851395719213236274) (lf 1884262) (lf 133603213631667)) (node (lf 12819226783) (lf 139104664527069) (lf 12819226783) (lf 12819226783)))) (node (node (node (lf 11275468937) (lf 12175328519691929477130) (lf 2023663) (lf 11275468937)) (node (lf 18144022454287) (lf 16779018459) (lf 3342667) (lf 18144022454287)) (node (lf 1433647) (lf 137454927306922) (lf 119856431841296) (lf 1433647)) (node (lf 1107989974220161190) (lf 7986798679) (lf 123159932829786) (lf 1107989974220161190))) (node (node (lf 43432789794823) (lf 1712209) (lf 3482023) (lf 43432789794823)) (node (lf 12081004712) (lf 6510338135) (lf 3375457) (lf 12081004712)) (node (lf 8781505959783715651726) (lf 7584210991) (lf 1425454) (lf 8781505959783715651726)) (node (lf 1548349) (lf 16376463576) (lf 133056611369066) (lf 1548349))) (node (node (lf 30238650327059) (lf 50033618214931) (lf 3309863) (lf 30238650327059)) (node (lf 3825606697) (lf 63229100089443) (lf 3342701) (lf 3825606697)) (node (lf 16174686377) (lf 16040714415) (lf 117660227125306) (lf 16174686377)) (node (lf 4228341807) (lf 16846315739) (lf 4228341807) (lf 4228341807))) (node (node (lf 50029859659787) (lf 135254427492502) (lf 3309881) (lf 50029859659787)) (node (lf 129204361732267) (lf 16175145191) (lf 3219847) (lf 129204361732267)) (node (lf 4094107701) (lf 1126035163149394098) (lf 2064508) (lf 4094107701)) (node (lf 1556656) (lf 1139544861982818492) (lf 1556656) (lf 1556656)))) (node (node (node (lf 2885902347) (lf 6241787981) (lf 8658067569) (lf 2885902347)) (node (lf 86441664369572614550765582) (lf 16779010202) (lf 3490127) (lf 86441664369572614550765582)) (node (lf 61026049810447) (lf 68726792478765) (lf 131951059927056) (lf 61026049810447)) (node (lf 1531963) (lf 2023655) (lf 133055537627226) (lf 1531963))) (node (node (lf 96217938927759) (lf 53331750412305) (lf 3244303) (lf 96217938927759)) (node (lf 30239724199943) (lf 6376087631) (lf 3162467) (lf 30239724199943)) (node (lf 62125695688749) (lf 7449927759) (lf 102266795671606) (lf 62125695688749)) (node (lf 12685107381) (lf 8389615707) (lf 138554706460786) (lf 12685107381))) (node (node (lf 47832447049751) (lf 5973385299) (lf 3359023) (lf 47832447049751)) (node (lf 15637749927) (lf 1892455) (lf 3482023) (lf 15637749927)) (node (lf 1466419) (lf 111225898279995991998988336) (lf 128655343566906) (lf 1466419)) (node (lf 4228243487) (lf 16846119099) (lf 4228243487) (lf 4228243487))) (node (node (lf 10404369013426299748362) (lf 53332287348809) (lf 3522875) (lf 10404369013426299748362)) (node (lf 128655344107691) (lf 131957033582760) (lf 3359103) (lf 128655344107691)) (node (lf 16443154611) (lf 2007157) (lf 126457662455886) (lf 16443154611)) (node (lf 47834058006599) (lf 1056863) (lf 47834058006599) (lf 47834058006599)))) (node (node (node (lf 1171471) (lf 100949364644900102929465414) (lf 3187075) (lf 1171471)) (node (lf 104464276209806) (lf 68725987057755) (lf 3342675) (lf 104464276209806)) (node (lf 91277957943850287122137102) (lf 139104396091627) (lf 102265185058846) (lf 91277957943850287122137102)) (node (lf 94905178124558541550665754) (lf 16577880279) (lf 131956428636256) (lf 94905178124558541550665754))) (node (node (lf 95668115996815) (lf 62128917192721) (lf 3440927) (lf 95668115996815)) (node (lf 100617059377319) (lf 6375989279) (lf 3457383) (lf 100617059377319)) (node (lf 11879702701) (lf 16175194343) (lf 119858981978166) (lf 11879702701)) (node (lf 1548469) (lf 8255332411) (lf 1548469) (lf 1548469))) (node (node (lf 14429905047) (lf 7852466261) (lf 3506479) (lf 14429905047)) (node (lf 1400875) (lf 108203214782563297027211302) (lf 3424627) (lf 1400875)) (node (lf 32439284424723) (lf 1085498367650955440) (lf 1687630) (lf 32439284424723)) (node (lf 1564831) (lf 68727329235005) (lf 1564831) (lf 1564831))) (node (node (lf 120409073901723) (lf 1843417) (lf 3178821) (lf 120409073901723)) (node (lf 7315267629) (lf 109412288176133265261609002) (lf 3473791) (lf 7315267629)) (node (lf 1098981675319574676) (lf 16980549875) (lf 138552290541646) (lf 1098981675319574676)) (node (lf 5973286983) (lf 974959) (lf 5973286983) (lf 5973286983))))) (node (node (node (node (lf 1543626759) (lf 58829174300683) (lf 2056439) (lf 1543626759)) (node (lf 120958896783500) (lf 104576584825608357357961242) (lf 3342663) (lf 120958896783500)) (node (lf 12685025453) (lf 1126030764565946538) (lf 1179664) (lf 12685025453)) (node (lf 93696104730989123407855638) (lf 7986896999) (lf 131955757547606) (lf 93696104730989123407855638))) (node (node (lf 43432789794827) (lf 13960339598) (lf 3326211) (lf 43432789794827)) (node (lf 1417385) (lf 16980353243) (lf 3391835) (lf 1417385)) (node (lf 96218744414351) (lf 7584211051) (lf 128653464518686) (lf 96218744414351)) (node (lf 138001394393259) (lf 16510779624) (lf 133056342933606) (lf 138001394393259))) (node (node (lf 5570256915) (lf 131956429430928) (lf 3227941) (lf 5570256915)) (node (lf 126455515512999) (lf 106390194929471083827036192) (lf 3539307) (lf 126455515512999)) (node (lf 11879686289) (lf 16040943791) (lf 138550679928886) (lf 11879686289)) (node (lf 16980091053) (lf 16980599019) (lf 16980091053) (lf 16980091053))) (node (node (lf 32437673615379) (lf 16510550231) (lf 3506487) (lf 32437673615379)) (node (lf 58827831861259) (lf 1908841) (lf 3252619) (lf 58827831861259)) (node (lf 102266796671155) (lf 111830139851395168316571698) (lf 1917034) (lf 102266796671155)) (node (lf 12752224432) (lf 1139548161054703804) (lf 12752224432) (lf 12752224432)))) (node (node (node (lf 1812062219) (lf 5436448843) (lf 2023615) (lf 1812062219)) (node (lf 17044242358287) (lf 14765744282) (lf 3359055) (lf 17044242358287)) (node (lf 26941189349415) (lf 1941613) (lf 123154966773776) (lf 26941189349415)) (node (lf 1107989974220161174) (lf 7986798647) (lf 126458467762266) (lf 1107989974220161174))) (node (node (lf 43433863536647) (lf 53331750412365) (lf 3514795) (lf 43433863536647)) (node (lf 1368103) (lf 6510338127) (lf 3490145) (lf 1368103)) (node (lf 8781505959783715618958) (lf 7449960551) (lf 126455514972206) (lf 8781505959783715618958)) (node (lf 68723570860085) (lf 2056315) (lf 138554169589866) (lf 68723570860085))) (node (node (lf 47832446984211) (lf 63227757748243) (lf 3244331) (lf 47832446984211)) (node (lf 7046832169) (lf 194620672491619) (lf 3285391) (lf 7046832169)) (node (lf 132503030800529) (lf 1974385) (lf 119859250413626) (lf 132503030800529)) (node (lf 4228341791) (lf 16846315707) (lf 4228341791) (lf 4228341791))) (node (node (lf 50031738740763) (lf 16510541974) (lf 3359035) (lf 50031738740763)) (node (lf 129205167038635) (lf 132506789404841) (lf 3375485) (lf 129205167038635)) (node (lf 7852204085) (lf 135256306770098) (lf 117661569302606) (lf 7852204085)) (node (lf 1540272) (lf 1056891) (lf 1540272) (lf 1540272)))) (node (node (node (lf 5033517067) (lf 1695823) (lf 8658067553) (lf 5033517067)) (node (lf 86441664369572064459407374) (lf 1810525) (lf 3539279) (lf 86441664369572064459407374)) (node (lf 61026049777679) (lf 68727060930637) (lf 138548129792016) (lf 61026049777679)) (node (lf 33539064422427) (lf 2023639) (lf 138553095848026) (lf 33539064422427))) (node (node (lf 113810124972175) (lf 62127843434513) (lf 3244315) (lf 113810124972175)) (node (lf 56628540203047) (lf 6376087583) (lf 3309923) (lf 56628540203047)) (node (lf 62125695688745) (lf 7449927727) (lf 1490998) (lf 62125695688745)) (node (lf 12685107373) (lf 8389615675) (lf 12685107373) (lf 12685107373))) (node (node (lf 47832446984199) (lf 6241820755) (lf 3408175) (lf 47832446984199)) (node (lf 11879653513) (lf 108203214782563847118798918) (lf 3506545) (lf 11879653513)) (node (lf 32439284441139) (lf 132507057856689) (lf 131953878499386) (lf 32439284441139)) (node (lf 1564859) (lf 9298289549712696230074) (lf 1564859) (lf 1564859))) (node (node (lf 12550660251) (lf 15101272279) (lf 3309885) (lf 12550660251)) (node (lf 128655344124075) (lf 1925227) (lf 3383707) (lf 128655344124075)) (node (lf 12685058197) (lf 68727329415221) (lf 128656685744206) (lf 12685058197)) (node (lf 56630687948871) (lf 1056831) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 25840603766799) (lf 100949364644900102929465358) (lf 3195139) (lf 25840603766799)) (node (lf 104464276177038) (lf 68725987057749) (lf 3408215) (lf 104464276177038)) (node (lf 91277957943849737030778894) (lf 131957302050988) (lf 1294366) (lf 91277957943849737030778894)) (node (lf 94905178124558541550600218) (lf 16577880247) (lf 133055940280416) (lf 94905178124558541550600218))) (node (node (lf 113260302041231) (lf 132506252353743) (lf 3473695) (lf 113260302041231)) (node (lf 127005338443943) (lf 53332287299617) (lf 3539303) (lf 127005338443943)) (node (lf 11879702697) (lf 16175194319) (lf 123157516910646) (lf 11879702697)) (node (lf 16980091061) (lf 8255266907) (lf 16980091061) (lf 16980091061))) (node (node (lf 118209782210711) (lf 1761367) (lf 3522863) (lf 118209782210711)) (node (lf 32438747504683) (lf 135255904026855) (lf 3506547) (lf 32438747504683)) (node (lf 63225878470707) (lf 1990771) (lf 1753174) (lf 63225878470707)) (node (lf 12819325103) (lf 114852675792889672658419804) (lf 12819325103) (lf 12819325103))) (node (node (lf 12684845205) (lf 1794139) (lf 3227973) (lf 12684845205)) (node (lf 7315365933) (lf 109412288176133265261412394) (lf 3506559) (lf 7315365933)) (node (lf 1499191) (lf 16443662517) (lf 119861129461846) (lf 1499191)) (node (lf 7047028807) (lf 974943) (lf 7047028807) (lf 7047028807))))) (node (node (node (node (lf 2617368583) (lf 12175256455500821782538) (lf 2056431) (lf 2617368583)) (node (lf 120958896734348) (lf 104576584825608357357895706) (lf 3162443) (lf 120958896734348)) (node (lf 15906250925) (lf 130857723322538) (lf 113259361976336) (lf 15906250925)) (node (lf 93696104730989123407757334) (lf 7986896983) (lf 133055269191766) (lf 93696104730989123407757334))) (node (node (lf 43433863536651) (lf 130855844044942) (lf 3350935) (lf 43433863536651)) (node (lf 1482921) (lf 16980386013) (lf 3490139) (lf 1482921)) (node (lf 105015105904783) (lf 7584211047) (lf 131951999451166) (lf 105015105904783)) (node (lf 102816351084699) (lf 16510779608) (lf 138553901154406) (lf 102816351084699))) (node (node (lf 1482901) (lf 63227623530515) (lf 3309861) (lf 1482901)) (node (lf 126456052383911) (lf 15101296856) (lf 3178861) (lf 126456052383911)) (node (lf 16174686381) (lf 16040911055) (lf 1523770) (lf 16174686381)) (node (lf 1564735) (lf 16980599003) (lf 1564735) (lf 1564735))) (node (node (lf 50029859659795) (lf 14497276054) (lf 3522871) (lf 50029859659795)) (node (lf 10994736874783114616842) (lf 62129454243913) (lf 3449251) (lf 10994736874783114616842)) (node (lf 1089973376620331187) (lf 138005152948403) (lf 1966192) (lf 1089973376620331187)) (node (lf 1556668) (lf 1139548161054572732) (lf 1556668) (lf 1556668)))) (node (node (node (lf 2885804043) (lf 6241755211) (lf 1958079) (lf 2885804043)) (node (lf 86441664369572614550798358) (lf 137453719216282) (lf 3440975) (lf 86441664369572614550798358)) (node (lf 25841409253391) (lf 68727060930667) (lf 126453501706256) (lf 25841409253391)) (node (lf 1107989974220062870) (lf 7986667575) (lf 128657491050586) (lf 1107989974220062870))) (node (node (lf 43433863667727) (lf 53331750412361) (lf 3547567) (lf 43433863667727)) (node (lf 30239724216359) (lf 6510338079) (lf 3514795) (lf 30239724216359)) (node (lf 8781505959233624260750) (lf 7449960527) (lf 128654538260526) (lf 8781505959233624260750)) (node (lf 68723570860077) (lf 8389615731) (lf 133057014022256) (lf 68723570860077))) (node (node (lf 30238650327047) (lf 12470404365078758055954) (lf 3309867) (lf 30238650327047)) (node (lf 7046897705) (lf 194621209362531) (lf 3375473) (lf 7046897705)) (node (lf 16174686353) (lf 62129722695729) (lf 123157785346106) (lf 16174686353)) (node (lf 4228309039) (lf 16846250203) (lf 4228309039) (lf 4228309039))) (node (node (lf 50031738707987) (lf 1777753) (lf 3391803) (lf 50031738707987)) (node (lf 129205167055019) (lf 15638257833) (lf 3391869) (lf 129205167055019)) (node (lf 7852236853) (lf 137455330025650) (lf 119860592590926) (lf 7852236853)) (node (lf 630857) (lf 1056887) (lf 630857) (lf 630857)))) (node (node (node (lf 11611021453) (lf 44535523106831) (lf 8657969249) (lf 11611021453)) (node (lf 87421577519247) (lf 53332555817045) (lf 3277139) (lf 87421577519247)) (node (lf 91277957943850287122169894) (lf 68727060930605) (lf 95668115193886) (lf 91277957943850287122169894)) (node (lf 32439015923739) (lf 2023607) (lf 126458870415456) (lf 32439015923739))) (node (node (lf 113811198713999) (lf 62128917192781) (lf 3359007) (lf 113811198713999)) (node (lf 56628540137479) (lf 6376054863) (lf 3342691) (lf 56628540137479)) (node (lf 62125695688721) (lf 7449731119) (lf 113261912113206) (lf 62125695688721)) (node (lf 1548475) (lf 8255332459) (lf 1548475) (lf 1548475))) (node (node (lf 12282224791) (lf 7852433491) (lf 3440943) (lf 12282224791)) (node (lf 15637815465) (lf 108203214782563847118798886) (lf 3539313) (lf 15637815465)) (node (lf 63225878454323) (lf 1085498367919587504) (lf 133053390143546) (lf 63225878454323)) (node (lf 1564855) (lf 2072701) (lf 1564855) (lf 1564855))) (node (node (lf 14698143899) (lf 15101272279) (lf 3350935) (lf 14698143899)) (node (lf 4094009387) (lf 61030076801067) (lf 3408255) (lf 4094009387)) (node (lf 16443220149) (lf 1675403390463148084) (lf 131955220676686) (lf 16443220149)) (node (lf 12027736546106405347334) (lf 1007735) (lf 12027736546106405347334) (lf 12027736546106405347334)))) (node (node (node (lf 43432789811215) (lf 100949364644900102929432590) (lf 3227907) (lf 43432789811215)) (node (lf 855771350710796430) (lf 68725987057741) (lf 3424599) (lf 855771350710796430)) (node (lf 97318524510351) (lf 138554371817644) (lf 113260301500446) (lf 97318524510351)) (node (lf 94905178124557991190806554) (lf 16577781975) (lf 138553498501216) (lf 94905178124557991190806554))) (node (node (lf 936845489248256140) (lf 123709085573265) (lf 3490079) (lf 936845489248256140)) (node (lf 127005875314855) (lf 106390194929471084095537232) (lf 3309929) (lf 127005875314855)) (node (lf 11879702673) (lf 16175194287) (lf 126456051843126) (lf 11879702673)) (node (lf 1548461) (lf 8255266875) (lf 1548461) (lf 1548461))) (node (node (lf 10067542152) (lf 103367511432038939215151126) (lf 3178801) (lf 10067542152)) (node (lf 58827831877675) (lf 1108016365787996326) (lf 3539315) (lf 58827831877675)) (node (lf 63225610002451) (lf 63228563054643) (lf 1785946) (lf 63225610002451)) (node (lf 12819325087) (lf 114852675792889672658419772) (lf 12819325087) (lf 12819325087))) (node (node (lf 12684845197) (lf 67626072694859) (lf 3293509) (lf 12684845197)) (node (lf 11879686315) (lf 109412288176132714901618730) (lf 3539327) (lf 11879686315)) (node (lf 30239992635415) (lf 16980549813) (lf 123159664394326) (lf 30239992635415)) (node (lf 58829174317131) (lf 909407) (lf 58829174317131) (lf 58829174317131))))) (node (node (node (node (lf 4764852231) (lf 12175328513094859710474) (lf 2056383) (lf 4764852231)) (node (lf 1302559) (lf 104576584825607806998102042) (lf 3244363) (lf 1302559)) (node (lf 15906349229) (lf 137454793089194) (lf 117657408552976) (lf 15906349229)) (node (lf 93696104730988573316399126) (lf 7986896951) (lf 138552827412566) (lf 93696104730988573316399126))) (node (node (lf 25840603750407) (lf 15973605518) (lf 3449251) (lf 25840603750407)) (node (lf 1482925) (lf 6510338139) (lf 3318163) (lf 1482925)) (node (lf 8781505959783715651750) (lf 7584211023) (lf 138549069316126) (lf 8781505959783715651750)) (node (lf 9224227824150620029082) (lf 16510681304) (lf 131957099724906) (lf 9224227824150620029082))) (node (node (lf 1237015) (lf 63228026216531) (lf 3326245) (lf 1237015)) (node (lf 3825541159) (lf 15101296848) (lf 3244397) (lf 3825541159)) (node (lf 11879653521) (lf 16040911023) (lf 113262180548666) (lf 11879653521)) (node (lf 4228341815) (lf 16846315755) (lf 4228341815) (lf 4228341815))) (node (node (lf 32437673615371) (lf 135254427492502) (lf 3178809) (lf 32437673615371)) (node (lf 10994736881380184383498) (lf 1621353597059530792) (lf 3187075) (lf 10994736881380184383498)) (node (lf 133053390684339) (lf 137455464251635) (lf 1982578) (lf 133053390684339)) (node (lf 12752224432) (lf 1139548160517701820) (lf 12752224432) (lf 12752224432)))) (node (node (node (lf 5033287691) (lf 7315497035) (lf 137455464202430) (lf 5033287691)) (node (lf 86441664369572614550798350) (lf 137453719216282) (lf 3457359) (lf 86441664369572614550798350)) (node (lf 61026049810471) (lf 62129722712109) (lf 128652524994576) (lf 61026049810471)) (node (lf 171527639564328) (lf 2023667) (lf 131956025983066) (lf 171527639564328))) (node (node (lf 81605370723237347941498886) (lf 62128917192783) (lf 3383707) (lf 81605370723237347941498886)) (node (lf 56628540153895) (lf 6376087639) (lf 3539297) (lf 56628540153895)) (node (lf 1450033) (lf 7449960495) (lf 131953073193006) (lf 1450033)) (node (lf 1423205656064065580) (lf 8389615723) (lf 138554572243056) (lf 1423205656064065580))) (node (node (lf 47830836371463) (lf 12470512453668838203410) (lf 3326251) (lf 47830836371463)) (node (lf 11879653543) (lf 194621209395299) (lf 3457393) (lf 11879653543)) (node (lf 8855234388183685070992) (lf 111225898279995991999184976) (lf 126456320278586) (lf 8855234388183685070992)) (node (lf 4228309023) (lf 16846250171) (lf 4228309023) (lf 4228309023))) (node (node (lf 50031738707979) (lf 53332287348821) (lf 3473723) (lf 50031738707979)) (node (lf 102266259734699) (lf 16175145129) (lf 3416479) (lf 102266259734699)) (node (lf 12685058227) (lf 137455464243378) (lf 123159127523406) (lf 12685058227)) (node (lf 178126521466952) (lf 1056879) (lf 178126521466952) (lf 178126521466952)))) (node (node (node (lf 11543904397) (lf 43435743043599) (lf 3162371) (lf 11543904397)) (node (lf 104464276209814) (lf 53332555817037) (lf 3293523) (lf 104464276209814)) (node (lf 91277957943850287122169870) (lf 13429788193594314162220) (lf 100066161770526) (lf 91277957943850287122169870)) (node (lf 94905178124558541550665770) (lf 16577880295) (lf 128657893703776) (lf 94905178124558541550665770))) (node (node (lf 113811198828687) (lf 62128917192777) (lf 3408159) (lf 113811198828687)) (node (lf 10847144907794660253702) (lf 6376054815) (lf 3424615) (lf 10847144907794660253702)) (node (lf 11216124826914660876304) (lf 16175194347) (lf 117659958689846) (lf 11216124826914660876304)) (node (lf 16980091067) (lf 8255332443) (lf 16980091067) (lf 16980091067))) (node (node (lf 14429708439) (lf 6241853525) (lf 3457327) (lf 14429708439)) (node (lf 15637749897) (lf 108203214782563847118569510) (lf 3391859) (lf 15637749897)) (node (lf 63225475784723) (lf 1085498367919390896) (lf 138550948364346) (lf 63225475784723)) (node (lf 1564847) (lf 68727732019293) (lf 1564847) (lf 1564847))) (node (node (lf 14698373275) (lf 1777879) (lf 3547567) (lf 14698373275)) (node (lf 7315234859) (lf 61030076604459) (lf 3441023) (lf 7315234859)) (node (lf 16443154581) (lf 1675407238955171892) (lf 133054732320846) (lf 16443154581)) (node (lf 5436416071) (lf 1007727) (lf 5436416071) (lf 5436416071)))) (node (node (node (lf 43433863553039) (lf 100949364644899552838074382) (lf 3260675) (lf 43433863553039)) (node (lf 53328528793617) (lf 139103322218715) (lf 3490135) (lf 53328528793617)) (node (lf 131403519221903) (lf 138554573168812) (lf 117658348077086) (lf 131403519221903)) (node (lf 103916399648939) (lf 16577781943) (lf 128658296356966) (lf 103916399648939))) (node (node (lf 3422740499) (lf 132505178595473) (lf 3522847) (lf 3422740499)) (node (lf 127005875364007) (lf 106390194929471084095537184) (lf 3391851) (lf 127005875364007)) (node (lf 16174686383) (lf 16040943847) (lf 128655075131446) (lf 16174686383)) (node (lf 16980091053) (lf 8255135803) (lf 16980091053) (lf 16980091053))) (node (node (lf 14496727176) (lf 103367511432038939215052822) (lf 3408183) (lf 14496727176)) (node (lf 32438747488267) (lf 135255501365414) (lf 3178869) (lf 32438747488267)) (node (lf 133602945179827) (lf 111830139851395719213367346) (lf 1835104) (lf 133602945179827)) (node (lf 12819292335) (lf 114852675792889672121417788) (lf 12819292335) (lf 12819292335))) (node (node (lf 14832607387) (lf 67626072694811) (lf 3342661) (lf 14832607387)) (node (lf 12684992683) (lf 138004616011947) (lf 86871082516496) (lf 12684992683)) (node (lf 65424633258023) (lf 138554908754100) (lf 126458199326806) (lf 65424633258023)) (node (lf 58829979623499) (lf 778303) (lf 58829979623499) (lf 58829979623499))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16ce19283270ae1 0x14ae2d083290a55 0x14ac19283330a5d 0x16d600d81168a57) (w 0x115221ac4f30869 0x16e625b85b789ca 0x11422ddc06b0a99 0x1ac2a7445189e6)) (q (w 0x10d425445bd8b16 0x10022e0c0910b7f 0x13c2217c42f09e2 0x170e20084a909e6) (w 0x13cc23545c58586 0x12e621484b888d7 0x13cc26645c785b2 0x10b421f44f189e2))) (q (q (w 0x172e05981148b93 0x1002228c4510999 0x10b427e44fb89f6 0x10ea21fc43f0802) (w 0x152a2e6c45709a2 0x16822e7c3bb077a 0x15ea2e8c3230656 0x16222e9c2a70552)) (q (w 0x174e2e9857d055e 0x45a2eac06b011d 0x9dc1d345d781c2 0xda61bc83688bb3) (w 0x25a2edc3190601 0x15c04d45dd83b2 0x7640eb85148bbf 0x178625684aa8a2b)))) (q (q (q (w 0x7a2247c4d1091d 0x12b424845e38292 0x109e21384608923 0x11b22dfc5bf0581) (w 0x179e21b85e589de 0x79a27bc4f70801 0x10a422b45e9820a 0x157c154855a8bd7)) (q (w 0xaac15a857c8bdb 0x1276272849c8bdf 0x134427c44398872 0x46422bc40108ae) (w 0x116e216845a8be3 0x79a2f9c49d0919 0x17de0df85f58272 0x10f22fcc4ef09d9))) (q (q (w 0x9dc1d2443d8856 0x10ac25582c08bf7 0x12ae09c80a88857 0x111a2fec47903dd) (w 0x103a212c0a1084a 0xaa429044478736 0x4ec25545ff856e 0x122e279848a8957)) (q (w 0x16ba279c4ef0945 0x1182300c5a505d2 0x35405444618b6e 0x40c1d283a702ea) (w 0x180e0a281e68b6f 0x7a413c83950b6d 0x6222dbc1d503ca 0xefc2c6460582de))))) (q (q (q (q (w 0x15922e7c5cf0aa2 0x156a303c561064a 0x147a304c51b056e 0x147e2ff857d055a) (w 0x17fe19583250b4d 0x182e1c483830b09 0x133a21fc43f0121 0xcbc29744298852)) (q (w 0xc8c29644cf8b4e 0x1362267c4cf0652 0xc2c1aa44d989ca 0x14e4059858a8a5b) (w 0x183603a82908a5f 0x118408d460f8806 0x15bc15885888c23 0x185627384168c27))) (q (q (w 0x185e05080010882 0x135a28fc3930a3d 0xe442bf461989de 0x38408d461b8726) (w 0xe3c1c985848c3b 0x106420b80008b0b 0x106603a8098882f 0x114a07ec0fd01e1)) (q (w 0x11b6236861f89de 0x184c15382ab0ad9 0x1886059811a8c27 0x174a216c42d08e1) (w 0x11c04e44718726 0x188e05982d88ba7 0x13aa28fc60f0a3d 0x147c238460f88d6)))) (q (q (q (w 0x15bc154856a88e3 0xff4310451f8bde 0xab428d45ef87fe 0x187c26b46218abe) (w 0x130626884c089af 0x134607f81030251 0x662094c0cf0251 0x38417d461f82b6)) (q (w 0x12fe27784be8c4b 0x189e2af82ab0ab1 0x45a314c42d032d 0xa9c2ae445188a2) (w 0x100c148462b8abe 0x18be1c9855a8c5b 0x14a2242c4e70909 0x4bc1a84631806e))) (q (q (w 0x18d618683de8c67 0xd4231bc3c90521 0x139425b4639861a 0x13961a28226896f) (w 0xbea31dc0d5074d 0x254148463d8982 0x2561108223080a 0x4d4070845106a1)) (q (w 0x151400c8631061a 0xf4411385690ac6 0x183420283c5079a 0x8f411d85030aca) (w 0xff41f880950452 0x1d404b409587fe 0xc7c08385e88447 0xd2401b822687e3)))))) (q (q (q (q (q (w 0xcec11d822087fb 0x17a61e783008477 0x9aa31fc0b30ac1 0x156c1c9864180ae) (w 0x7a2321c55d055e 0x53c0f44645825e 0x11e2323c0a5014e 0x18560f780010c2a)) (q (w 0x185a324c16f03c9 0x1562325c15302b2 0xe8a326c55d0562 0x792327c2d505c6) (w 0x190a328c1e90206 0x5841b74095812a 0x13bc21b46438796 0x170e2e182be8ca7))) (q (q (w 0x23232ac4f309e9 0x128a32bc06b0396 0xe441d144a38ca6 0xd24094812c8ca7) (w 0xb9411b834e8253 0x196e0a381e88cb3 0x79232ec0cf0185 0x13d4200465f8382)) (q (w 0x198e14c85c28cc3 0x13d2332c1b503c9 0xf6c20084ed09de 0x11fe23f81ee89db) (w 0x127a277c3b10cc5 0x10b427e449f895a 0x198e200819d09eb 0x13f4232c47708c9)))) (q (q (q (w 0x61a23bc4010306 0x9b41d3466788ca 0x3540f4466985c6 0x19b60d481e48cd7) (w 0xe92337c0c30311 0x144046467184f2 0x13c627884008ce7 0x7bc25884e708f1)) (q (w 0x9b41b883a488f3 0x19de0a681e88ceb 0x7ba33cc37b0749 0x1ac0ce447b88f6) (w 0x19f61a0840e8cf7 0x19f233fc2930589 0x344178467d878e 0xa1603582848d03))) (q (q (w 0x12920f7c47d03dd 0x13d4200447d895a 0x12b60288182894b 0x66227ac0330485) (w 0x6a40f144a5894a 0x100432a82828d07 0x69e0da81a68cab 0x190a342c33f0601)) (q (w 0xacc32b46438736 0x19ce0e786728caf 0x2153c2a709dd 0x108c00044218842) (w 0x106e20d80008847 0x220ec41d0001 0x11040504001883e 0x110622180a0883f))))) (q (q (q (q (w 0x1002050c4450141 0x13e4200444389fa 0x111627384b08803 0x107220dc4e90835) (w 0x138c220441d89c6 0x11ee271847a8883 0x125a000c4cb0001 0x129c2104497894e)) (q (w 0x7be25381ee8843 0x108a227c475089d 0xadc339442388ea 0xa9e20982a688eb) (w 0xf72253c4b3059d 0x13c41a844b18c1e 0x6403080988997 0x139e0de81e689c7))) (q (q (w 0x1262274c4230969 0xc3426544ef8846 0x13c606781888997 0x13e627d843d0119) (w 0x18ca27ec12f0d05 0x40418f46338616 0x9a2339c3010612 0x7bc25e4269808e)) (q (w 0x794081814e897b 0x6cc0f3468783d2 0x1a2e17483a68d13 0x7d21a7c30d069d) (w 0xf9a241c4230906 0x1094264468d8382 0x13260e081e6884b 0x7a2347c14d03cd)))) (q (q (q (w 0x16fc0464691881a 0x17a4075831e8b7f 0x20402f40eb8612 0x112c072408183ca) (w 0x12142fe44418882 0x10ae21584fa8897 0x262173c4bd05cd 0xcfc20744bd8032)) (q (w 0x1a561e686938722 0xaf2345c3910d15 0x103a34bc29b04de 0xdf41d14699866e) (w 0x112621084488d37 0xdfa34ec1d303c9 0xbbc1d3469f82ea 0x1a8e1be83a48d43))) (q (q (w 0x19e2352c38f081d 0x7540c44679871e 0xd3e117834e8d4f 0x1a22354c12f03d5) (w 0xcc04c468983a6 0x1ab606a82f08d57 0x3ba0f6c1ed03e9 0xba406141f58202)) (q (w 0xf0c2ed46af85de 0x1ac615182888bb7 0x792359c0510121 0x13841ba46b5880e) (w 0xf6c0b6825903de 0xba432941ef87be 0xdd60b7816284b3 0x98a1edc0e305f9))))))) (q (q (q (q (q (q (w 0x127c26d44e1873a 0x1ae6123825c8d6f 0xe8a339c3cd0ce5 0x78a35dc38f06f2) (w 0xe4420746bd8816 0x9e415282c48d7f 0x1b0e216819a8d83 0xf8a362c2e905b5)) (q (w 0x1a7c0f246c7820a 0xdfc1d146c9874a 0x1b360e281e88d97 0x103a367c1670311) (w 0xf1c19f86d1872e 0xe9e1ca83a68da7 0x18d231cc3230c71 0x8fc1124635875e))) (q (q (w 0x18c03384228dab 0xa161df82848daf 0x7a203cc0790521 0x75c20746d9827a) (w 0x1a4e1e186928db7 0x4a609480c50259 0x4b21f2c16f07c9 0x26236ec12b01fa)) (q (w 0x100c18446df80e6 0x102c32d46e18812 0x1b960dc81e48dc7 0x50c27346e78816) (w 0x1ae61c286b889cf 0x1142374c2a3051d 0x1762228c63901c2 0xdc31346eb85c6)))) (q (q (q (w 0x1d430946ed8c42 0x15c04e46138c42 0x147c37681e10c26 0x28c078451f8c42) (w 0x4a636e8129018a 0xdbc1b3817102c5 0x18841fe851e8c27 0xb8406880c08a3f)) (q (w 0x19f42cb40c185b6 0x11b6236819681a3 0x7d618481f50601 0x2cc2f78461030d) (w 0x18aa1fdc3fb07fe 0x1d431543ff8522 0x17b21ffc62107fe 0x262230c62100b6))) (q (q (w 0x3042b045ef83b2 0x1184299815b07f6 0x101428f8471008e 0x3841e485670032) (w 0x151431883cd0ac6 0x188431583ff07a2 0x18ac1ff84070446 0x17b42ef86270c42)) (q (w 0x88e31083ff080e 0x62a1fdc3c90c25 0x63406180a502ce 0x59e1e1840e8187) (w 0x62e1a083cf081d 0x4521b0c61906c1 0x56c0c043ff88b6 0x11860a286888303))))) (q (q (q (q (w 0x46a238c33703e9 0x1d4374446d88da 0xcec2074075878a 0x17b605985948a3f) (w 0x71c0a981ab032d 0x71e157855c8357 0xd9a310c2c906bd 0x18ae1c7862786f2)) (q (w 0x13fa1b3c38f06cd 0x141227fc01f005a 0x13fe27f851d0036 0x14ea318c02d087d) (w 0x8bc10d45ed8bda 0x18a631484428d13 0x14c2226c4210899 0xd52376c1cf0396))) (q (q (w 0x8e42ba431d863a 0x12d416646ef8462 0x1bce10082188de3 0xf8a018c0310a05) (w 0xb2429e46f586f2 0x1be60e286648def 0xc2237dc1b103c9 0x4740f346fd81da)) (q (w 0x1c0618d83e28dff 0xdfc381c6810745 0x1c1e11782c08e0b 0x1c26174833906a9) (w 0xb72385c0e105f1 0xecc20042dd85da 0x1c3e1a2840e8e1b 0x10021b4c3c106d1)))) (q (q (q (w 0x171e1da82c90b8e 0x16aa388c13b03d1 0xd0c0b347138402 0xd9e1e3836682cf) (w 0x91c35c86b706c5 0x1c561c7836e8d6f 0x1b4237ac3c10de9 0xf5c1a84717868e)) (q (w 0x12a42668401057a 0x122e20a848b091e 0x8242f58013022d 0xa641eb84850802) (w 0xf5e34b82bd0bfa 0x39c227c44f0911 0xec41d980130412 0x12a422d842f022e))) (q (q (w 0xc4c18a83d7095e 0x822073c41506a2 0xaf4009829d0896 0x178408b83b10d2e) (w 0x1334269845b085e 0x8740f880e709aa 0x1054155848b0436 0x7c417340e7845e)) (q (w 0x8260e9866483e3 0x1bb2173c32f0bad 0x75429943138df2 0x25604a8222862b) (w 0x1a6a1ebc3c70d09 0x77436f444b872a 0x16e02d855a890b 0xa121b4c38f06d1)))))) (q (q (q (q (q (w 0x104431c42858566 0x6ae1d981aa8917 0x18d2257c3c10c55 0xabc35c44d38822) (w 0x175e192865889ab 0x1752154c2a90d2d 0xadc35945d58566 0xfee1cc83fa856f)) (q (w 0x1c1a315c3270d11 0xef43854635882a 0xd3e20a834e8c73 0x7c2075c3cf01d5) (w 0xd0433941f183e6 0x171e19585c68cb3 0x1142094c3490251 0xca40734451865e))) (q (q (w 0x17de0eb85f681cf 0xaa22ebc4150bad 0x72c2ea42a98826 0xade0e782b68397) (w 0x18d22eac2ab0c55 0xcbc31c42ab8556 0xd3e196834e8c57 0x11422e3c3830b8d)) (q (w 0x40418d44518822 0x18e609f81e88c6b 0x794342c1750745 0xa36149828c8d13) (w 0x144a34bc2c905a9 0xb5a34dc5790462 0x13440f142d783e6 0x15e40f985a489a3)))) (q (q (q (w 0xe5405f87028d67 0x1b7e1e4840e8d73 0x15ba0e4c1c90a51 0x622376c50b0466) (w 0xc7c18147078c92 0x1c2e37280a8863f 0x16e2ad805b04d5 0x4ec09c81c50e15)) (q (w 0x15f20e4c6cd0392 0x15f62cd858909aa 0x14622cdc20105f9 0x622366c1c90df2) (w 0xc220b0c1610736 0xbbc36547198686 0xbb41bf86528e37 0xb1406980808ca7))) (q (q (w 0x100c362408183d2 0x56c0c140d3880a 0x15c405985348307 0x1c7e0a481ea8e3b) (w 0x102c1f183530745 0xcbc2cf4353880e 0xd4c0f243e38666 0x135c08a435383d6)) (q (w 0xdf405444d786be 0x7ac0a2871f06a6 0xef40cd43538382 0x7240e685308e3f) (w 0xee41da85508e43 0x14c4070853e876b 0x5e00b80848e47 0x1bca042c1c90301))))) (q (q (q (q (w 0x6ec0f24181865a 0xffe1ff84428de7 0x1c360e484110e19 0x78a392c1a903d5) (w 0x7640f3472783aa 0x12960e484a48e53 0x282395c159030d 0x15f2396c0c702d6)) (q (w 0x744366457d893e 0x7cc100859e8e5f 0x18aa398c21d0436 0x4f40f34733861a) (w 0x139e20584e68e6b 0x1cde0f983310439 0xa6e14e829b08fd 0x89239cc4b30599))) (q (q (w 0x130417c473b8032 0xebc19184ca8e7b 0x1cfe03384168997 0x1c3205dc0bb05b9) (w 0xecc191830d0e7a 0x1b0e361844285bb 0x792296c2e30a59 0x6f4054470d83ae)) (q (w 0x1c2e09c870a8e83 0x7a23a1c1d70276 0x1d0c0f4474583ae 0x1d023a4c1d70e8f) (w 0x179c049474b8372 0x105a3a6c1c90336 0xa642df474f809a 0x104c15681c900d6)))) (q (q (q (w 0xdde12a83768ea3 0x187e0e483b90c3d 0x61a3a9c3c70611 0x1cfa3aac11b0116) (w 0x1d5e20f873f80c6 0x1d540d680b1015a 0x116c33181970356 0xecc221842d08ca)) (q (w 0x1243a747598392 0x2c4056864a8e9f 0x7923adc0db01be 0x7a40a4875d8e96) (w 0xcbc07086288ebf 0xddc1b146298392 0x76436f437786be 0x9c01084208dbf))) (q (q (w 0x1c9609787248ec3 0x65a3b1c1d90cbd 0xb241b1476581c2 0x1ab635686ba8ecf) (w 0xc5a225c2f10895 0xf042234425884a 0xefc1008624888f 0x2e43674625866a)) (q (w 0x7a40a3874a8ed3 0x4fc337474b83ca 0x1dae1ca81d505d2 0x17462e885ff0b3d) (w 0x17fe1d783b10b19 0xb0a3b6c3ad0b21 0x10cc03845c18b82 0x173408d4071883a)))))))) (q (q (q (q (q (q (q (w 0xec43b644338122 0x188e0f986228b9b 0x1c6011802900e1 0x1c2608381030e11) (w 0x163a318c3350c61 0xc8c2ba476d8646 0x8bc288476f865a 0x16c2377c6ef0a0a)) (q (w 0x17362e68593076e 0x1dc619a83330ae1 0x14f23b9c4110b31 0xd623bac38d0712) (w 0x52e11f82ef0296 0x17c23bbc02d0121 0x17c61c583330166 0x1de619a83290ae9))) (q (q (w 0x1dee03583bf09f1 0x14e23bec0bd0d9d 0x12823bfc57b00a2 0x5404147818cce) (w 0x20e0b880a8802b 0x523c1c06b0a61 0x18440c340158386 0xe1c0ad84a48387)) (q (w 0xb5e05982d68c23 0x17fc2c983bb0b55 0xb660f982d88bff 0x15d2311c38d0c45) (w 0x14da3c2c573061a 0x14de3ba857f0716 0x182c2bf83850b45 0x56c12383628aff)))) (q (q (q (w 0xd54083831c8b47 0x1b403784208c17 0x1be1bd83a280db 0xd5233dc0e10cf5) (w 0xe0c29e4355820e 0x2cc34b4775870e 0x15541de85a88f0f 0xd4c2d343b5876a)) (q (w 0xef428c45a98b56 0xecc2a845238a46 0xef41d785568f13 0x105420985ae875f) (w 0x151c01685188f17 0x11b6070846c8a33 0x1be637c87210a51 0x16c2308c3b90c21))) (q (q (w 0x15522d8c3b90766 0x16c62d88557075a 0x1552390c0cf03d1 0x16422aac3b7077e) (w 0x15562aa854b0772 0xf5a2c8c1430e51 0x2423c6c7530202 0x584365478f8036)) (q (w 0x58605280cf01aa 0x1e22302c6050d9d 0x7540f24789875e 0x13fc37785c08f23) (w 0x10e432b45c18e5e 0xe7c387479389aa 0xebc3c485aa8e1f 0x8e409a8450875f))))) (q (q (q (q (w 0xf1c34c47898036 0x5141aa81e28d33 0x164a3cac40506ab 0x1df23cbc55700d6) (w 0x1c6a3bec0a5073e 0x1ac2b6471b814a 0x244046802d0a32 0x1b1c38047998e5e)) (q (w 0x524175831c8d8f 0x1b943a042eb8146 0x1d063c8831d83aa 0xe7c05e82ed05bd) (w 0x140a3cdc74105bf 0x4140a7479d813e 0x53e0ba8790820b 0x160c2c387890a91))) (q (q (w 0x1d022a4c5810a0e 0xe540ea86990e36 0x14141c480e68e37 0x143428885130a0e) (w 0x176402385c1013e 0x33c09780d5031a 0x1cbc0ea874103d2 0x39e3cd84ff072a)) (q (w 0x14160ea866b0e81 0x19f4073826d074e 0x1c6c1ca82f303aa 0x1b9428286ca81cf) (w 0x1b3a1d3c39503aa 0x191c282c3950e0a 0x754084871b01ce 0x51c18e40e78f36)))) (q (q (q (w 0x39c18ec1e90f22 0x1e2428640e783aa 0x16842a785a50b3e 0x1404314850e8a0f) (w 0x143c04f878e8a1f 0x15241c484fb087a 0x624023805902a2 0x5240678507031a)) (q (w 0x7540f281e90352 0x1663a083e3075e 0x1640c4c1d50639 0xe54073879b0e5e) (w 0x7043c840598a36 0x189a02cc05901cf 0x16218ec3c10736 0x75433240598412))) (q (q (w 0x141e0db879087c7 0x143e2cf83890b01 0x160a288c4d30b1d 0x1d022a4c5a10712) (w 0x6342e0c1d50e42 0xe9c0ea80550736 0x6f4301405580b2 0xe6e1ca86a680b3)) (q (w 0x1e321d3c33f0ea5 0x7240cc45d9867e 0x66e0e4819a8333 0x65a0cec1c90339) (w 0x72417341978392 0x180e0ec86e485cf 0x1c7a042c3870109 0xad439b46478392)))))) (q (q (q (q (q (w 0x6061588180856b 0x1e520a5c33b0295 0x29432942b1880e 0x60e1c381828ca7) (w 0x1daa1ccc39904d5 0xe3425642ef85de 0x188e1988622895b 0x1142332c3bd0ec9)) (q (w 0xe4436244518392 0x18a61de86288cd7 0xb5a2f8c1cd0be1 0xedc2d142d78662) (w 0x19ee1dd867a8b47 0x16fa331c1c90cc5 0xe1435b42ad855a 0x1a9e15787308b7f))) (q (q (w 0x1b0a15cc2b90c61 0x7340e146318392 0x11b6197846c8387 0x106235bc1d10ea9) (w 0xd0411346c383b2 0x60e0e481828d8b 0x1992256c1cf0959 0xce433546658392)) (q (w 0xb5e1c482d68cd7 0x19ea2d1c38d0b45 0xabc2df467b8392 0x132e20884ca855f) (w 0x11b215cc1d10571 0xe540b0446d877a 0x8c6118821a82c3 0x1582283c50700a9)))) (q (q (q (w 0x33c05445bf8592 0x7a40dd81bf0d9e 0x141c1ca81d50f22 0x75432d41bb80aa) (w 0x196e0ea86f28a0f 0x6ea365c1d50bc5 0x165a02ac055063a 0x58405441bb861a)) (q (w 0x58608181d50362 0x5bc0ba82ef0745 0x7cc2c542ef872a 0x162e11982b4863b) (w 0x15d218fc107063d 0x16ce2d985a10662 0x1bce05f834705c1 0x1da22fac1bd0be9))) (q (q (w 0x7543be471b814a 0x1c8613682668e3f 0x15c2398c1d50dc9 0x75438d4737865a) (w 0x1d0601c82268e37 0x65a278c4f10cdd 0x1c42337c1a901b2 0x2ac36e475383aa)) (q (w 0x151c3bd856c8eab 0x15141df855c8ecb 0x1dae1a081f48ed3 0x1c623bec349044d) (w 0x2402e47198786 0x1d9e123876680bb 0x1e262b0832b0ac5 0x1e362a783310a8d))))) (q (q (q (q (w 0x167a1f2c17107c9 0xcc42b9459f8e6e 0x15122cfc59f0656 0x1ba239bc563077a) (w 0xacc2ae478f878a 0x9cc11142b38a36 0x1e6e15082228f2b 0x88c16287950c11)) (q (w 0x9cc13146098f36 0xace30482b28f2b 0x256159809504d5 0x252159c64902c5) (w 0x156a04ac64d0726 0x114204ac095038e 0xb120e3c1350032 0x25413c84518542))) (q (q (w 0xff40fa40958446 0x1dbc19385a68447 0x1446288858c8c13 0x1dec21f801d0a11) (w 0x192604a8765012a 0xa0e04a806b0505 0x157a326c6570946 0x1e6e28d87658f3a)) (q (w 0x134e24584fd09a5 0x46a27ec33d0db5 0x254059838b08ae 0x1dbc304857288af) (w 0x1b6e1a186da8c13 0x1c5a3b7c0ff01dd 0xe2c2a0479f83ae 0x18ec0f447a18b42)))) (q (q (q (w 0x1e8e0ec81e48c77 0x140a0ddc1bb0b31 0xc3431247a5803e 0x15b4117858e8c4b) (w 0x19361df864c8f4f 0x59a39ac1d70e69 0x104c2bc416783ae 0x1e1417c47a98ade)) (q (w 0x1eae30485790ae6 0x167205dc3470175 0x75c2fa41bb8376 0x168405985408beb) (w 0x1e2c3b9859c8f5b 0x195604a86548ee7 0x242046c0950119 0x2541614091812a))) (q (q (w 0xafe04a82be8587 0x24a047c095011d 0x2541604093812a 0xaf604a82bc8583) (w 0x98212fc09504bd 0x25412e4261812a 0xa1e04a828684bb 0x87210dc0950435)) (q (w 0x25410c421d812a 0x87e04a821e8433 0x170a21fc095087d 0x25423b45c3812a) (w 0x10be04a842e88ef 0x13da221c0950885 0x25433044f7812a 0x13ee04a84fa8cc3))))))) (q (q (q (q (q (q (w 0x198a200c0950801 0x25427c4663812a 0x171604a85c489f3 0x10aa2e3c0950b8d) (w 0x254276442b812a 0x129604a84a489db 0x18a216ec09505b9 0x2542654629812a)) (q (w 0x1d6604a87588997 0xffa3a6c0950e99 0x2542f843ff812a 0x18c604a86308be3) (w 0x152308c0950c21 0x2542194055812a 0x8c604a82308867 0x1dea3c5c0950f31))) (q (q (w 0x2543bb477b812a 0x1dde24f825e812b 0x70a3ccc15f0151 0x10e413041c38166) (w 0x19e435080a88873 0x101c02c8567071e 0x184c0ea80588f5f 0x1a843d780a908c2)) (q (w 0x9e42b38679071e 0x1a8615082888cf3 0x16023d7c393081d 0x2422c0c2010d4e) (w 0xa5c16046a7803a 0x10c30a47b18456 0x101c0f4461584a6 0x1ed62e484428f67)))) (q (q (q (w 0x38433147b78126 0xca409a85b48f73 0x195209ac0870e5e 0x24a2dac3b7048e) (w 0x128c14346558872 0x1cbe0ad85528947 0xfac059815b09ad 0x135e1f983ef07da)) (q (w 0x3de07d80f70335 0x135a07dc2630ab5 0xcdc180419b8592 0x3ea3ddc5630786) (w 0x91c130462f8c5e 0x1efe14982c08f7b 0x834103844f01c9 0xa0c14380f50026))) (q (q (w 0x10b423e819d0332 0x1ac1b184dd09b6 0x81e24f82608027 0x198210dc5810435) (w 0x7242a2428386c2 0x113e016809286c3 0x136e11f833b06ad 0x7a20d0c1a10131)) (q (w 0x18f420044dd83b6 0x206040875c8b03 0x100231ec299057d 0x314093475d8982) (w 0x1f0e11c82c08f83 0x18823e2c22f0585 0x124427d462186e2 0xeec10085808f8f))))) (q (q (q (q (w 0x74c0f14581865a 0x172e19985ca8f93 0x1c420d3c1d3034d 0x82c10247cb83ae) (w 0x9bc138847e8417 0x1dde3bb84fa84df 0x10ba3e6c33103e6 0x1d123e7c1c90772)) (q (w 0xd242ba47d1827a 0x1b461e086d08fa7 0xbf23a6c1a90e99 0x1ac2a9475d8eba) (w 0x199c22147d58b1e 0xe1c0ad86628ccf 0x1e440b081e88faf 0x984128824e82c3))) (q (q (w 0x73c36647d984be 0x1a760db869c839f 0x1ac61d586b10aa9 0x1552346c2a30d19) (w 0x15e22aac5cd0d3a 0x1eea2e6c59d0baa 0x181c3c4832b0632 0xd0c37e43198ac2)) (q (w 0x132e11784ca8d3b 0x15cc2b887670ad5 0x15fc2aa856d0aee 0xa3614685c28ad7) (w 0x1ef22bbc3850acd 0x1bb42cc46fd83e6 0x1ed40e546ed8dde 0x33c35686ce8ddf)))) (q (q (q (w 0x149e20985268d5b 0x15923dac2210ab1 0xe7c37947bb8cd6 0x21c0e787b6873f) (w 0x1b361fe86cc839f 0x1be402a85b70abd 0x6dc0b046f387e6 0x1bcc29441618f22)) (q (w 0xd82366c5590d9a 0xc4c36643618412 0xc4c0e281608627 0x7a20b0c1c90a8a) (w 0x53c28241c583aa 0xc4e0ea80bf0d72 0xc4c366c6050f21 0x1b32189c1d5072a))) (q (q (w 0x12aa366c1d5072a 0xc4c36686b906fa 0x1ae41bd84aa8627 0x4e418987990736) (w 0x1dda09dc1c50276 0x75434343138aee 0x75432e81e886fb 0x75405e86868aef)) (q (w 0x40c05440bd8aee 0x75428381e90aef 0x2f60c480bc8cbb 0x50c3c887990c09) (w 0xe6c0ea81e9028e 0x181433280d0828f 0x3462a681d50352 0x1b1a0c4c395028d)))))) (q (q (q (q (q (w 0x12c21bcc3c106f2 0x154068859d0376 0xebc0d4839b02a2 0x7541ca86050cfa) (w 0x1524186850e81a3 0x1794275866107ba 0xc342b141bb88d6 0x15121eec3dd0aca)) (q (w 0x13ac217850f0cca 0x6ee13981bb07ba 0x16942c383890c51 0x9cc0dd85570b56) (w 0xd941d7870f01a2 0xe8c35d84cf06e2 0x6a430280d50cfa 0x1e440f486870c76))) (q (q (w 0x2f41cd81510312 0x2f6294839503aa 0x33e0f480cf0d0d 0x15da068c23d0441) (w 0x1e440f4850702de 0x16dc2b7418983aa 0x4ec2948055017a 0x19743c840bd82c2)) (q (w 0x15d420885790cb6 0x13c41a280d08277 0x7541ca86d903d2 0x34432f877281a3) (w 0x34605e81d50276 0x4ee0df81430e4d 0x33a068c18901a1 0x33e06881d50172)))) (q (q (q (w 0x1b3c35d80d50991 0xe5405281d5019e 0x15942088568819f 0x33e05e80cf0287) (w 0xdf20b0c5b70ee5 0x1b3a068c0cf01a2 0x111c1ca80bf0cb6 0x2a205fc1d50692)) (q (w 0x17dc2ac80bf0896 0xe6a05fc0cf01a2 0xe540af806f0d02 0x2f405f816080df) (w 0x2fe0ea8706817b 0x2fc0f481450151 0x2a205fc0bd03aa 0x1abc15840cf8e12))) (q (q (w 0x3460ea851f0152 0x3443c882ef03d1 0xe5405e80bf03aa 0x2fe2ac80bd0d96) (w 0x2f405f813f0389 0x8241da40bd8412 0x3460a08358817f 0x17ea05dc3910175)) (q (w 0xda405f41418726 0x5861e7869c82bf 0x2520c4c33905d5 0x7342e5409583a2) (w 0xac620a87c28377 0x1f12175c4130c79 0xedc1574359882a 0xd960e4846c855f))))) (q (q (q (q (w 0x51a1bec3bb0b35 0x744219414787c6 0xed6043878a83a3 0x115a1eec1c90ef5) (w 0xe142da43e38666 0x111e19587868867 0x1f320e1c38b0385 0xeec3b3444b8712)) (q (w 0x1e61e8807888af 0x51a1bec32d06f9 0xf343b54147872a 0xf8e0e683e288d7) (w 0x70a223c38b088d 0xe0c22b41c38666 0xebc03b85fe88af 0x11b41d581a688db))) (q (q (w 0x158a0afc15f075e 0x1c5a0d3c55d0776 0xc742bd43bb83b6 0x134210dc21b043a) (w 0x754356431d8272 0x1c7a236c0a5072a 0xbb623682ed0d76 0x7540f4865b0152)) (q (w 0x78c08286f488db 0x6fc2fb813b0d9e 0xe540ea80a70146 0x8243b9846d0412) (w 0x17cc12f41058b82 0x169400f86b30b16 0x84c20885130b0e 0x9cc16f856507da)))) (q (q (q (w 0x1d4c31d852904da 0x51c0c68047017a 0x17041ca810501ce 0x1944054401f83aa) (w 0x7e0ea8731003e 0x196c05481bf0f21 0x2f610481c505da 0x7c29480550abd)) (q (w 0xbc41d1401f8b6e 0x754282871b02e2 0x7c1cf80bd072a 0x7a202ac2090736) (w 0x75402a806f0956 0x2a202ac01f073e 0x15405c806f0bea 0x1c12037c01f073e))) (q (q (w 0x1c0c05e806f029e 0x7c02a839f072a 0x16741d9854c803f 0x1be1e686da80ab) (w 0x52405482ef0f21 0x7e00f81c5028a 0x1fe148807f0511 0x14742b6806b0a8d)) (q (w 0x2f607487c08173 0x1482073c7130b25 0x39c2e640e98a4e 0x78a073c5790b5e) (w 0x1bba082c3e70c66 0xa642bc413b877e 0x14940168574828f 0x51e0a3856c829f))))))))) (q (q (q (q (q (q (q (q (w 0x16c20dfc32f0f71 0xeac31341c58d62 0x15a20eac1c5071e 0x7562a281d50766) (w 0x78e2b483b30a89 0xa6a16fc22f0aa5 0xbb615f82c3045a 0xbbe1ef860f0c8d)) (q (w 0xe562a983230aa1 0x187a1cdc0e10c61 0xf7e21b85e50d06 0x24a208c7830a71) (w 0x1274200826104fe 0x124c246848f0b92 0x169c22b85a084ff 0x11b62c185ad0b1e))) (q (q (w 0x123606f802507c5 0xb52249c04b0e55 0x13b2066c0cd018e 0x1bdc29f44b18826) (w 0x134607081ba8993 0x18c2276c491043d 0x22278c4a50eb6 0x1ac143400981ae)) (q (w 0x17142be40d7848e 0x16a2143c55509f6 0xc7c18145058826 0x6ec3b087388607) (w 0xb3218fc0e105ce 0x284222876107c6 0xc7c0988133083e 0x177218fc0e10e66)))) (q (q (q (w 0x9dc2ad441f80ae 0x15843458445871a 0xe2c2b045078716 0x147614c84d28a1f) (w 0x161228fc3970dbd 0x19b4278452184b6 0x1914221845b0232 0x13c639d843e8233)) (q (w 0xa22293c6450375 0x23c21a84a90f7e 0x1d122a4c29100c2 0x1ac0494577827e) (w 0x55c12283628af7 0x1314263841708f6 0x32c1a68317084a 0x7ec007800701f2))) (q (q (w 0x116c34b811b07fe 0x186420084b90886 0xb243ae820f0cc2 0x1f1c0c040cb865e) (w 0xa5c2fe40f9865a 0xaec12f4157852a 0xcbc07087588303 0x54c0ac831e83f7)) (q (w 0x7ec22d84c102b6 0x83e19784430802 0x57c14f83e502c5 0x1412122c3ab0b9e) (w 0x3842a24295882a 0x2a214bc2090ac6 0xaee23085e30df6 0x169218bc3cb0acd))))) (q (q (q (q (w 0x142a18fc5950826 0x2a21a6c5130826 0x9dc13341b18362 0x6c21f2c3930797) (w 0xa542cb41b18366 0x6ec2dc84468367 0x14ec2098542852b 0x1e8c0744417803e)) (q (w 0x156a212c41700a2 0x109c0c384250282 0x105c0dd80b308aa 0x2a40b88259063e) (w 0x4bc0a883f307da 0xa5c1a981450292 0x79420586708283 0x5240a281410106))) (q (q (w 0x5920a0c1430107 0x74c363817106f2 0x20c0a081e5080e 0x704041c1eb003e) (w 0x5920b8c1430283 0x7c33c835b036a 0x5960b8808302de 0x52c26d81070151)) (q (w 0x6c3d4834d029a 0xd4c00dc0e9005a 0x41e0b2808302de 0x52e2a684130aad) (w 0x11c02883e50ab5 0x62418f81c302e3 0x20c0a882970362 0x2a20dac165082e)))) (q (q (q (w 0x2cc0de831f0312 0x3a40da814b06ca 0x5440838141082e 0x6cc041816f0352) (w 0x6dc1ba410782ca 0x33a0a0c01f0ee6 0x7c1ba40cf8312 0x50408381d90576)) (q (w 0x178a041c08302ca 0x17ac293410783b2 0xfac0ad819708de 0x5d41c7836a8283) (w 0x19440a080a90ace 0xa5c08381b10296 0x6a40ec84170106 0xba434280ce82cb))) (q (q (w 0x33e0b2831f0722 0x41c05481450e51 0x672067c603019e 0x116c232842d0d6e) (w 0x41e1f783ed07d6 0x130c34b852d05f1 0x52c0ad81070976 0xb240f3840d03a6)) (q (w 0xfbc1f683eb0ace 0x33c07481b3052e 0x184a074c4170166 0x79c083c01f080e) (w 0x3a63e480e90d7a 0x159a0b2c1d30dc9 0x5e41b8837b0336 0x2a40b2814b008a)))))) (q (q (q (q (q (w 0x3a40978149028a 0x105c0d98083052e 0x5240dc80a8808b 0x6e402240838206) (w 0x1a5a074c66b063e 0x41c305856705c6 0xfb4205840d03a6 0x46c22a84b70106)) (q (w 0xfbc02280e90036 0x33c335831f0166 0xa5c1f984170366 0xc7c022808303d2) (w 0x1a7c338401b8cd6 0x7a4205867906b6 0x1582022c1eb0036 0x2cc29940838cd6))) (q (q (w 0x14ca067c01f0106 0xf4435040e9803e 0x15641be855c820f 0x1512083c107028b) (w 0x19e40f281a90282 0xdc426b85448283 0x19e40a0840b0746 0xa54171823b020e)) (q (w 0x114c25f86790592 0x20c1f783f3022a 0x4bc06780e90ac6 0x6e14b80450036) (w 0x1562022c36f0acd 0xd4c00d40838476 0x33e1ef808c8037 0xa22083c6d10acd)))) (q (q (q (w 0x1c542b34141853e 0x157a0a5c35d0293 0x6c0b2c565082a 0x6e00d81430d82) (w 0x2020b7c3930f29 0xf84180408184f2 0xb1433884710286 0x101c205840d03a6)) (q (w 0x6c08482790102 0x74c23881650103 0x6e203801b0212 0xd4c2af84130ad1) (w 0xb42bd41438102 0x1dcc00d865e82cb 0x14a200dc0810286 0x14a2040c01b0e8a))) (q (q (w 0x1d0c04041438aee 0x159a00dc01b0a52 0x1e7428d40818d4a 0x151c265855282f3) (w 0x15620c4c5570aa2 0x434333419b8f4a 0x7343eb838702b6 0xb42ac410d8036)) (q (w 0x159a0d9c51b0363 0xe3c2b341b58792 0x6f61b685668373 0x159a0e6c36b0acd) (w 0xd6c1bf41d3878e 0x9e600d82c284b3 0x159a14ac01b057d 0x6c1a842978782))))) (q (q (q (q (w 0xaee00d82c0853f 0xf4a15ec01b0579 0xe5c2b342bf86b6 0xb0e00d843e8583) (w 0x170a162c6370acd 0x6c23b42e38036 0xc7e00d842e8603 0x13da1a6c01b0885)) (q (w 0x6c33043518036 0xd9600d84fa86bb 0x198a1b5c01b0801 0x6c27c436d8036) (w 0xdd61eb856686df 0x159a0f7c01b03dd 0xd6c36443798da6 0xdfe1fd856686f7))) (q (q (w 0x159a061c35b0185 0x6c2e2436786ce 0xe5e00d85c6871f 0x10aa1b4c3690acd) (w 0x6c15643a38036 0xf061ad8652855b 0x12921e3c6130acd 0xe642b343c98036)) (q (w 0xf4e36f85668733 0x159a1ebc4af0acd 0x6c1ff43a7874e 0xf8600d85f087bf) (w 0x18c215cc01b0571 0xd6c2bf43e58036 0xfb62ec856687d7 0x159a1f7c01b0c21)))) (q (q (q (w 0x6c1ee43f38d32 0xf8e00d83e287bb 0x19221fdc79f0acd 0x6c3d843ff8036) (w 0x104e00d84328803 0x112a20ac01b0fad 0x6c3ae44178036 0x10ae00d8580884b)) (q (w 0xa32217c01b0f9d 0x6c0e7428d8036 0xd6c00d8312839f 0xeee1dd85668627) (w 0x159a219c35b0ad5 0xd6c2aa443f8c86 0x2fe1ad80be8887 0x11b2141c01b0505))) (q (q (w 0x6c0df444786b6 0xbbe00d82ee837f 0xbb209dc01b0275 0xd6c0e242ed8036) (w 0x9fe00d827e838b 0x1232082c01b0209 0x6c1cd444b8036 0x114e28f85668737)) (q (w 0xa1a08cc01b0231 0x13c2143c01b06b6 0x6c2a4435b8036 0x32e00d80ca88c3) (w 0x7ea07cc01b01f1 0x6c10741fb8036 0x83e164837c8037 0xe7429085bf0849))))))) (q (q (q (q (q (q (w 0xa5c1e3437d8702 0xdac164873c852f 0x3c40d186b488db 0x14a2080c10105fe) (w 0x1db42c641a3865e 0x11b61c1846c85ff 0x11be29f83230a81 0x6fa23bc3c50ab9)) (q (w 0xc540f2447b82b6 0x135424e8350862b 0xec41d1448d870a 0x1841f744a58532) (w 0x130e25482ba895f 0x10a4082c2930209 0xe04201836b0746 0xcac09d440b8816))) (q (q (w 0x14f429885390a2e 0x43608681ce8277 0xd7a214c3870652 0x154a262c2cb0e5a) (w 0xc9c2a044c7864e 0x180406885ae8997 0x1e02068c2290d36 0x9b429984d502b6)) (q (w 0xf6414144d7870a 0xeb41c383ef0826 0x12321ecc15b048e 0xc3423644db8886) (w 0x13de33683ee89e3 0x128e32b806b0945 0x1422103c20706c9 0x2cc1cb44f9813e)))) (q (q (q (w 0xe5e29985610ac6 0x13ee0d480610735 0x94402184ef049d 0xa40f98417040e) (w 0x10e161836f0016 0x1382127c13f0f65 0x9dc270441784e6 0x13be1a1808089c3)) (q (w 0xf1a207c381081d 0xcfc06081d30776 0x23a1ddc01f0582 0x1232034c02300d2) (w 0x12361c382830cea 0x33a282c3ad0ad1 0x1ac2ae40cf8392 0x142e0eb80cf0393))) (q (q (w 0x97205ec0a30179 0xadc299425d8c2a 0xa0432a45178a36 0xb413f821f04fa) (w 0xd9a10fc3f507ee 0x1c241427d8742 0x81c138800b00ca 0x9ec26d82c306de)) (q (w 0x9fe1238385076e 0x55a140c0b50c9d 0x10f411680690e9e 0xd841b2838f05c6) (w 0x55e0dc83d280d3 0x61c39680b50841 0x8b61b08051095a 0xb821b3c3470d7d))))) (q (q (q (q (w 0x6a40cb43858722 0x49c33781ea876f 0x133c1dd852a824f 0x1de40a781ce87a7) (w 0x5441b4414f8a4a 0x45e1b0811686d3 0x46a08ac3610229 0xd84046411b86c2)) (q (w 0x2461b08090811b 0x24a047c361011d 0xd840c2409386c2 0x61e1b08186830b) (w 0xb8a161c3610585 0xd8415342e386c2 0xc061b08300854f 0xd3218fc361063d))) (q (q (w 0xd841a8434d86c2 0xd761b0835c86a3 0xdaa1b2c36106c9 0xd841b7436b86c2) (w 0xe3e1b0838e86df 0xab21d1c3610745 0xd841ef42ad86c2 0xfd61b083fe87bf)) (q (w 0x1a9a1ffc3610825 0xd84212441386c2 0x10ae1b0842a884b 0xc4a146c3610519) (w 0xd84141431386c2 0x120e1b084928507 0x462249c3610961 0xd84143411986c2)))) (q (q (q (w 0xd6e1b0835a850f 0x592230c36108c1 0xd8400d416586c2 0x32e1b080ca8037) (w 0x3e20c4c3610311 0xd841cb40f986c2 0xdf61b0837c872f 0x4ea256c36109e1)) (q (w 0xd84103413b86c2 0x102e1b0840a840f 0x113a252c3610949 0xd84236444f86c2) (w 0x12c61b084d688db 0xf6226bc3610c39 0xd8402143d986c2 0x12361b0848c8087))) (q (q (w 0x87a26dc36109b5 0xd8413f421f86c2 0xd34232818484ff 0x1504294852b0f5a) (w 0xf140a043618f42 0x120e1c684828283 0x136a195c32b08d9 0x7c159446d84f6)) (q (w 0xc760eb831c8567 0x1bf2192c3250959 0xe1c23d44ad8706 0x2f61a180bc88f7) (w 0x45a0c8c19107e9 0x28c06243f58326 0x14421c84748147 0x10e609e87b2818b)))))) (q (q (q (q (q (w 0x14da261c4350985 0x97a26dc77506fe 0x10141834215842a 0x74c022425f860a) (w 0xea412c81b8860b 0x40c05480d50c76 0x3560ec81e903ca 0xe4417886770011)) (q (w 0x5cc1d483a500be 0x79406a80a502ea 0xc9c2d7400983b2 0x29610183da80bf) (w 0x460cb80110331 0x128c2f282f70339 0x11d4123827f086e 0x169c270855b00a2))) (q (q (w 0x356168821302b6 0x14a4194875f0ac9 0xcd42ac410387fa 0x15920b9c7470a52) (w 0x5ca0bac559064e 0x146a081c1790206 0x40e081879d03b2 0x18bc186838d0855)) (q (w 0x15640e683a10f76 0x48c053822702c6 0xb8407885630aba 0x6d42b480c105b6) (w 0xf1c14b840503a6 0x29e29980d90582 0x11c028809d0a35 0x274135855a813b)))) (q (q (q (w 0x109c04ec187008e 0x36420a835100c2 0x15140ad8387038a 0xb8409081230156) (w 0xc9c3dd4163868e 0x15641c38465069a 0x14404d851a82e7 0x4840b98187008e)) (q (w 0x89c0ad83870156 0xd1c1c24121868e 0x14cc05381c50242 0x179c04941218a8a) (w 0x48c1c24173833a 0x4860bd83470242 0xcfc0fa84030181 0x19ac0ba417981e6))) (q (q (w 0xb840b1812309ca 0xd1c090855b073a 0x486074817b02f2 0xe7c07983ed01dd) (w 0x1592053c121014e 0xc8c19681218106 0x1de03b829082c7 0x824053417987a2)) (q (w 0x2cc00c809c814f 0x109c206840907c6 0x2761c5832106a2 0x15642b2830d0855) (w 0x5841a4833d0ac6 0xe2c1d8809d0a52 0x66620282910aba 0x6640e6c3d70ad1))))) (q (q (q (q (w 0x1142998151034a 0x29c2b080d9087e 0x110a0ccc409080a 0x1ca2101c40500ee) (w 0x62c0d981b7836e 0x966097840d0812 0x158c1cb80cb0655 0xf8c0bd83d504b2)) (q (w 0x2cc190820307be 0x32e2b083830a52 0x159410b833b0ab1 0xe5c164832505fa) (w 0xe0c1b584c10ac6 0x1ca210bc3210ac2 0x85c0c581b30342 0x6409780cb0ad2))) (q (q (w 0x5ec05983e307be 0x1034190840901b2 0x14a405385610706 0x32e07481990406) (w 0x109410080770ab9 0x158c05f85590592 0xe0c06581610692 0x29c2b080d90332)) (q (w 0x157203bc321080a 0x15a410083e70546 0xe0c1648325084a 0x1014053856101b2) (w 0x1cdc1a485590642 0xcf431a85650ac6 0x1dc1a180f101fe 0x5ee00f83c68197)))) (q (q (q (w 0x1dc20484050196 0x1054030809c8197 0x71400f853302b6 0x1514065852902f6) (w 0x1014204832100ee 0x1de053856101b2 0x82404ec1f501e5 0x83c2ae40cb80ee)) (q (w 0x62e1e783d10ac6 0x16c06180470959 0x6cc2c8819a8333 0x3a20cdc2130a52) (w 0x686113801907c6 0x66402381650a35 0x66c1f185330186 0x3bc1e680ff0aba))) (q (q (w 0x15640c5854501e6 0x10f424f84c10342 0x100c203836506d6 0x3641c180cb0756) (w 0x1584294833300ee 0xc5c07940c3814e 0x69414840cb83a6 0x3641f1815f034e)) (q (w 0x32c04e843f0a66 0x29c2b080c300ee 0x77404040ef8a52 0x3bc07fc1b301e7) (w 0x1dc065809d0a52 0x9820afc2130186 0x10842ae804b0492 0x6cc012802b00f2)))))))) (q (q (q (q (q (q (q (w 0x1043ec40258426 0x14410f81c30126 0x125c01280f30a36 0x7cc24f843d0716) (w 0x6424281b28083 0xccc25d845b0236 0x94253404b8166 0x14842ad81f30c46)) (q (w 0x77404c81a5008a 0xbcc1c580190366 0x14cc109815f0096 0x30c065809d087e) (w 0x29c2b080770a52 0x14843ca402581b2 0x188c02084a681e7 0x941f180f30ab6))) (q (q (w 0x57c02582f3093e 0x27421f85330426 0x1dc29480c30196 0x9606c80a70ac2) (w 0x9422c80ff0235 0x14cc059833301b2 0x14a40538561087e 0x30c065809d0426)) (q (w 0x1440c0402580ee 0xe2c0f982b50a2e 0x11c0a881c28083 0x156c290826b008a) (w 0x127421e84910082 0x6cc08d845508b2 0x14cc05983330a36 0x1062af82130a52)))) (q (q (q (w 0xf8c025c3b10399 0x17ac025836a81ff 0x6942e981868097 0xdc421381bd02a2) (w 0xa641d8849306a2 0x6ec09781b70ad2 0x157407f80190096 0x157c02081dd00f2)) (q (w 0x57c2f4830b004a 0x2cc1c5833301b2 0x32c04e843f0a66 0x29c2b080c300ee) (w 0x1e401c40258a52 0x3ac1d8823f0aba 0xf8c07783d70ad2 0x3643da82270032))) (q (q (w 0x32c04e843f0a66 0x29c2b080c300ee 0x9601285590a52 0x1ac06c866d07c9) (w 0x78c1d14039877e 0xa4c151855f0eca 0xe42ae82890d42 0x4941fe851b081e)) (q (w 0x9403b8227006a 0x143c07440418a8a 0x6d42ae80390097 0x146c05385450082) (w 0x1dc113812507fa 0x8a408e84dd004a 0x156403b87b5044e 0x74c0404041804a))))) (q (q (q (q (w 0x1e2403b8125013b 0x1df401280a70082 0x72a020c559004a 0x1182061c2990986) (w 0x8a4061855d079a 0x6401a81030f6a 0x8ec2a2855f0efa 0x1e24303856901da)) (q (w 0x146c03b80a70632 0x30e012855907fa 0x9ac2ad818d0a2d 0x23c02380610c5a) (w 0xd9421e851b0586 0x19642fa80f08197 0x32c3b284dd0106 0x15841c183fd0a36))) (q (q (w 0x48c09280c3014e 0x942ac8035023a 0x3ae0208569075a 0x157401c84dd0a89) (w 0xff428d80eb0073 0x29c2b080410706 0x156408e81250186 0xe428d40eb804a)) (q (w 0x1584020838307fa 0x47409280c3014e 0x32a01cc0250ab2 0x90c3b285db017e) (w 0x3ac01c81410f6a 0x1dc0928123006a 0x942ac83fd0a36 0x29c2b080410706)))) (q (q (q (w 0x942ac877d0186 0xe400c877c8073 0x156a01cc0250ab2 0x30e028804181e6) (w 0x15841c4816f0ab5 0x1da40b081a68197 0x3c405186dc81d7 0x3b60f084bc8147)) (q (w 0x10540a881d30291 0x1cc2a2836d0146 0x14cc1c580ed00c2 0xe4198807701b2) (w 0x3ac00c80a70ac2 0x1ce00f802503c2 0x7428187d10049 0xe403980ed8a36))) (q (q (w 0x3be3e8850280e7 0x103a076c0ed0071 0xe0c26d81b503be 0xb6402d40f38ac2) (w 0x28c25c82c90156 0xf341b585630dba 0xcc41d58403036a 0x78400c85610072)) (q (w 0x1cc076807901e6 0x18340538077004a 0xa2a02dc07301da 0x1fc38640738542) (w 0x9dc07d4079804a 0x8a415a855b00ff 0x1244192856506ae 0xd942b180fd0ad2)))))) (q (q (q (q (q (w 0x6d408083cd078a 0x3cc03c83ab0806 0xcc4012807701b2 0x16c05385610072) (w 0x13b41b2407982f2 0x3b6198838903e6 0x140c2b2819f0d1d 0x8c42ea8317008a)) (q (w 0xd9421284910592 0x364198837d03b6 0x3ac10080ed0ab6 0x16c01c80a70ac2) (w 0x157401281610ac6 0xc5c207404580f2 0x15840ed80450706 0x1160128077014e))) (q (q (w 0xa1411880310a35 0x158c05182990402 0xf1c14b81d30ad2 0x124402d8077003e) (w 0x1514025836508fa 0x1e4075855d008a 0x158401c8331004a 0x77c1e34031814e)) (q (w 0x1140dc8031080e 0x19b40cb4031804a 0x10b400f853302b6 0x12c01881d7069a) (w 0x9407580450a8a 0x158401c833100f2 0x102018c0d9014e 0x158c100820f01da)))) (q (q (q (w 0x157402d80d902c2 0x157c065836b0982 0x9403c80eb0062 0x29c2b080390662) (w 0x17bc0d486fe8083 0x10540ad8061032e 0x3c404e81d701b2 0x32c1a6842d0bea)) (q (w 0x75c2a285610662 0x157c020801f0a66 0xe403c80eb0062 0x1160538077004a) (w 0x1ac04984150185 0x7c29980450a36 0xd9421e80410a8a 0x3ac018855f0196))) (q (q (w 0xcc402d80790aba 0x29c2b080250072 0x1cbc2a0402581b2 0x15b4193858e8063) (w 0xa6402f81468073 0x4f437640418072 0x12e2138350808b 0x16e29485150db1)) (q (w 0x185a02fc6030151 0x73a03bc0db01be 0x1de40a784290a32 0x1b8c0544079870e) (w 0x96c03f86e709ce 0x28e0eb852880ff 0x1fe0b7807f0f35 0x1ec02e40a78ec6))))) (q (q (q (q (w 0x15c1cc405d83ca 0x1f2c02e407b80fe 0x15841f0852900b6 0x7a40978641073a) (w 0x177c00c8057010e 0x1fc282841f03b2 0x7c299807b014e 0x7643b781e480af)) (q (w 0x17631c852880b7 0x1ee29480370251 0x14a203fc26906dd 0x108c13740a78fa2) (w 0x32e1a480808187 0x61a06fc0610589 0xb0c23280190eaa 0x1941b740eb869a))) (q (q (w 0x3b60ad818680cb 0x3c606480c70229 0x188c0c381510295 0x127c10a40f38166) (w 0x3f61c783650586 0x1c005821104b9 0xb0c171849f03ee 0x16241b2831306de)) (q (w 0x1e2368443050e 0x2f207fc49d06a1 0x2da05ec01f0272 0x16ec2c440b78892) (w 0x4560d484ae8203 0xc22076c05101d9 0x1443c9411b804a 0x18640188446823b)))) (q (q (q (w 0x2fc1f585d106ba 0x48e172847e8063 0x1632092c4e9059d 0xe642ad41298036) (w 0x1d020a3c04700a2 0xaea0a4c221047e 0x3920a5c22b053a 0x52c13740e5889a)) (q (w 0xdbc01484a90dae 0xecc16180fd063e 0x57e265853482a3 0x15920b0c26f05d9) (w 0x13404841658646 0x5e60ca81868123 0x60606e831105f1 0x156a0c5c3310105))) (q (q (w 0x11c135418d84ea 0x1fa0cdc5210333 0x151a03fc2a704da 0xa4048419f85be) (w 0x13c36b81608053 0x13e2d781510296 0x24622187d10321 0x52e21c81910a01)) (q (w 0xeba05bc0c7016d 0x2442a24151848a 0x156c02883b50a52 0xe1c1b2843d082e) (w 0x24600f853303aa 0x14a4209814b07f5 0x14423a83b50172 0xd9421e87950ab6))))))) (q (q (q (q (q (q (w 0x2441c881d5010e 0xe343ca855a8123 0x7c29983910122 0x2440da86a08123) (w 0x24413984508297 0xe1c0ad80ea82c3 0x3ae1a3855b00a2 0x151c20984390a01)) (q (w 0x75c037836701d6 0x14415b81b10a52 0xd9421e81610ab6 0x2441c881d5070e) (w 0x24600f85330296 0x1d5a075c2c104c5 0x67433281ab035a 0x5fc05880ad01ce))) (q (q (w 0x10ec0e885e5091e 0x25401680e1086e 0xbac3d3402d8a0e 0x195c2ae40e784f2) (w 0xd6407380d08297 0x52c21a84a904f2 0xb429483470abe 0x75404882d10ac6)) (q (w 0x9f416d402d8a0e 0x3ac136802d067e 0xdd43c2402d8582 0x12a414a81ef0616) (w 0x8dc21b84350bf2 0x195c3a88299046a 0x15b42b785790aea 0x141c0ea8091005a)))) (q (q (q (w 0x11c1608266805b 0xb61eb802d04ee 0x7541b2843d0295 0x1514016819901a3) (w 0x1004061402d8582 0x152c07e802900ca 0x2e400584a9087a 0xc7c1b280d10202)) (q (w 0x1441c682c306de 0x21c0ea802d0ab6 0x156a005c0e90122 0x344016c0510332) (w 0x1961c8800b070e 0x104c29487d10a01 0x2e61b2843d0572 0x14403487210ab5))) (q (q (w 0x152c2a380b9008e 0x2441c880650a9a 0x14cc0058443070e 0xe44016400b803e) (w 0x18c05b818680cb 0x1a61c3815b0306 0x2ac0c3815d00e1 0x1a4280813d0256)) (q (w 0x8c294834703ae 0xdbc15c84130032 0xb4401480650586 0xd9421e800b04f6) (w 0x7541c38351084e 0xe440bd40238ab2 0x8c0058029836a 0x64113400b81d2))))) (q (q (q (q (w 0x63a032c2c30047 0x108c378407188ce 0x192048c0e1084a 0xd142ad8051071a) (w 0x13840ea80e90016 0x15bc19385988017 0x2de263854680cb 0x67205cc06f0a51)) (q (w 0x95c23c40c38222 0x19340fc82cb041a 0x47406280130946 0x133a009c06b048e) (w 0x5942b140c588d6 0x2c062806f01a3 0xca43dd406f8722 0x1de405c40c58a52))) (q (q (w 0xe44005806f0c12 0x1ac19180d480df 0x158c2af839508de 0x2c03783f705fe) (w 0x1c2c28540b9803e 0x13840eb855b00a2 0x2e40b383c101d2 0x2c03780c50722)) (q (w 0x31400540b98a8a 0x4e435180a8818b 0x14408e80cf04da 0x2ec03581d70722) (w 0x7c17f846f057e 0x75c1b3806f0016 0x2e420b855b018a 0x144009855c8177)))) (q (q (q (w 0x2ec17980e902b6 0x2c1fc83f705a2 0x314084821300de 0x151405c84170ab6) (w 0x142c02282ac8027 0x57c0328041005a 0x1de42948167003e 0xb601c806b0c12)) (q (w 0x474326826d0cfd 0x156a020c24700a2 0xe40168041082e 0xe4400f815f00de) (w 0x4c05b800b0026 0xf4c009c66b0016 0xde4068402d8016 0x2c009802d03ae))) (q (q (w 0x74c1fd85288017 0x2a009c6090ef2 0xb9c2b1400b8cd6 0x7c1c880c0805b) (w 0x4f43cd4041868a 0x21c022c1d703d2 0x104037c00b00cb 0x3d417a8440816f)) (q (w 0x35c00780c702d2 0x24c0c1861f033a 0x1724232842d09e6 0x135415784a10936) (w 0x156c028826d0962 0x1ac299815b00ae 0x1063a48040801f 0xd3422d8077022d)))))) (q (q (q (q (q (w 0xedc0f540778772 0xd7a05cc12f0216 0xb9c03b82cb02d6 0x2b436b84b50172) (w 0x116c21680ed0162 0x224031842709b2 0x1e41a8834d0602 0xb4404383b902b6)) (q (w 0x7c2998051071a 0x1de400580570ab6 0x75c09340778082 0x2ee022852880f3) (w 0x4b203bc0770a89 0x6a40cb80d90076 0x3b43e881e50156 0xd441a68427085a))) (q (q (w 0x15c2ad838d010e 0x56c1dc852903ae 0xb1a01dc01f0a66 0x3c1bd40c58482) (w 0x1a5434983910072 0x7c1dc803b0c12 0x75c1a380410016 0x3e2a280770a52)) (q (w 0x36c21084b50989 0x440cb80630dae 0x13640ad83ef0cca 0xee41a6842d06a2) (w 0x2241fa40118162 0x4605c8011021a 0x10b407680450a52 0xd34180842708b6)))) (q (q (q (w 0x1441c6808706a2 0x56c1dc80570ab6 0x158a01cc01f0a66 0x30c049403b8346) (w 0x118c22f843d0bca 0x44c3a681ea8083 0x1de02080ed021e 0xe401d83cd08e1)) (q (w 0x24e00582d1001e 0x156c028838d00ed 0x14cc0ad83b900ae 0x14a40a681c9003e) (w 0x2c168800f0072 0x1d9400540398126 0x2c04380450072 0x116c00840398a8a))) (q (q (w 0x144180834d085a 0xd4421380ed02b6 0x15c2ad838d0772 0x1e2008c01f0a66) (w 0x2ac0088529027e 0xd34213842d01da 0x15c2ad838d06a2 0x7c299815b0772)) (q (w 0x24e19a814280ef 0x3b4087811302e5 0xee4028838d0082 0x24c04140b982b6) (w 0xce400582d100ee 0x3e2a28039001e 0xa201cc3bd0ac5 0x4a43cb4029801e))))) (q (q (q (q (w 0x156c1c6806b0faa 0x704354407780ae 0x116c0448077005a 0x15c2ad838d069a) (w 0x302049c01f0a66 0xd1400780c38582 0x13e408040c7803e 0x7c06040cf80d6)) (q (w 0xa42068c00f0582 0x6c2bc40d580c2 0x37c06bc14f089e 0x10f42b18051010e) (w 0x15c2ad838d06ca 0x39e03086e881bf 0x113c2ac40eb836a 0x3c02880df01d6))) (q (q (w 0xd9421e8529016e 0x15c2ad838d0072 0x37e00f800b0a66 0x144043807701ad) (w 0x156c1c68365087a 0xe404940d780ae 0x12d416681448127 0x9c01081590846)) (q (w 0x37c04981cf037e 0x158c1ae80e1097e 0x1441c682d10072 0x15c2ad801f0a66) (w 0x14a405b800f0016 0xb0419f80c081bf 0x37e00f800f01be 0x109c0c380ab00f1)))) (q (q (q (w 0x1e61a6842d06a2 0x2dc009806f01bd 0xce40684013801e 0x4e2a2806f0026) (w 0x1dc06b844f0ae5 0xe341b2843d00a2 0xa5a037c0570ab6 0x1bc00782c1003e)) (q (w 0x14a426780c70052 0x7c0a8800b0a66 0x3c1dd87490026 0x7c19c80c28017) (w 0x13f2009c00f0016 0x3c1608013049e 0x150a005c5450016 0x14fc2a0872305ba))) (q (q (w 0x1692007c7750992 0x11ec35b80b303f6 0x109c070800f02b6 0x1dd41a6845b06a2) (w 0xf14346400f8ba2 0x14f4195830b0027 0x7c005800f01c2 0x143400a831a8053)) (q (w 0x2cc09a82a30026 0x11ec35b80610f5a 0x109c070802902b6 0x1dd41a6845b06a2) (w 0x7c005800f0ba2 0x3b2009c0390ac6 0x156c29980110166 0x11ca008c01f00ae)))))))))) (q (q (q (q (q (w 0xfc0aa81af0842 0xe6c07b80270042 0x4ec19583dd0cf6 0x21c29e85390822) (w 0x441a6842d01c2 0x7c3ba8351084e 0x14bc35b40158016 0x540ad847b0cf6)) (q (w 0x10b400783d50026 0xd441a6842708b6 0x2c2e8801f0eea 0x3e2b180e10072) (w 0x61a009c01b0b49 0x2cc09981310c96 0x56033801309a2 0x3c40d58469031d))) (q (q (w 0x541b085af0ec2 0x109c2b180e1003e 0xd34216845b06a2 0x9c23a806300a2) (w 0x17441b2843d056e 0x4c432540158a52 0x1ba400a40298266 0x6d4074847500c2)) (q (w 0x14a4007837f0ab6 0x7c26d8365087a 0x5600585d10072 0xf8c009c0130b41) (w 0x1aa4268403f81c2 0xe6c0d4801300df 0xd3422d803f0112 0x812009c01f0a66)))) (q (q (q (w 0x120404887d903da 0x106c0378495090e 0x5640d48001083a 0x6fc1cd80270042) (w 0x4c075844f039e 0x116c00a853300a2 0xd941a6843d093e 0x9ec1bf84db0ab6)) (q (w 0xe400585d1003e 0x56294800f0ac6 0xc3417781a90629 0x38401c85430532) (w 0x14e429d85290ac6 0x7c2a080150822 0xfe294800f07ae 0x6e3ea801b0f2d))) (q (q (w 0x1de070802907bd 0x16642d7807f0b1d 0x5f4010852100ee 0x6fc047855b009a) (w 0x10f400d847506de 0xa200dc50f06ca 0x2cc1f186b7004e 0x16f403387d509a2)) (q (w 0x116c1a8842701c2 0x6fa03bc50f069a 0x143c00d807706d2 0xe400585d1007e) (w 0x54294800f0ac6 0x18ac18781ae8037 0x12cc23985a1059a 0x12fc1ea876100de))))) (q (q (q (w 0x54c0ac81a908b6 0xd341ae8013039e 0x14dc02881bf0736 0x15c2ad85330126) (w 0x14a400780150036 0xe400585d1003e 0x11c132400f8ac6 0x156c30d83ca8027)) (q (w 0xd7c12a824c802b 0x54164801b86c6 0x14402686d70932 0x1ac1a884d9008e) (w 0x2c287815b00c6 0xc3c06e832a802b 0x1a4164835f0e5a 0x60c0c380050842))) (q (q (w 0x109c08480150586 0x2c287835109b2 0x560ad806300ce 0xe4c24a82810001) (w 0xdc412a855b049a 0x6041b1835f045a 0x542d085af0592 0x136425b842702b6)) (w 0x143c1ae84bf06a2 0x19c035800b0ba2 0x180c6 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,23021327195920748175109194266430961306071929708571),(3,304929226564773846012125091452247911686166),(4,16913203359),(5,15503671327),(7,72544183262012829342326815),(8,767558491911860967349065883679),(9,14497275927),(11,990895283658457232),(13,61483650561591430526908328545414955026),(15,183),(17,15973605391),(18,171),(20,279792282563706816537764642822),(22,11142887295272188502030),(24,4868357730336064831845895062315120),(28,15704481851),(29,15704899695),(32,6308131477655123569947149833814038),(33,166077403482822870437346012437875882450966),(34,123157047656481),(37,170982246367342),(39,32155846241865559687937903991516620497578090553371),(42,1135030263882932320),(43,1761313),(44,16174792877),(45,102266259726495),(46,16174792750),(47,11544101023),(50,123157046632479),(54,1824007880823758854),(55,91280835838618006419071023),(56,213309081419816),(57,15101288602),(58,16980336799),(60,39548103012007380254191246957837959190),(61,579425459257993642542087004206),(64,137454926938226),(65,16175079502),(66,11437499272096421175334),(70,1288047087694594070),(71,1288047087694594062),(74,10551893420373096783894),(78,130857655844978),(80,222104838832168),(81,1564718),(82,896305464738879200474396319755),(83,1187886),(92,284759759937130980629597642778),(93,123155905888289),(94,1058472369021378733),(95,15704481907),(96,1108016365720486062),(98,1080987620392681616),(101,1126013719048216690),(102,108203214782563297027104809),(103,554663030919856706648931557403),(105,16846299367),(106,16779010075),(114,32038231518424478720802822),(115,139104999923739),(116,54),(118,767558491911757384558173274143),(119,1433616),(121,487335862086515131064866378485297140064278),(124,36876591411782778559782982),(125,16510550102),(127,188574432411758),(128,8265123232001669980187),(129,79172287078433),(130,7464553207368567453832880214220880),(131,1139541563112145010),(134,20273120544812654631533473491866304534),(138,6973567381033753993271),(139,11142328842871013457934),(140,3853959917730773241407447624794126),(141,16779165931),(144,15100411982),(145,15053052128636160344140),(146,4206335084793312657414),(160,16980386011),(163,62675854024727),(164,1085498365972955294),(165,10552519427318371049494),(168,1053966020346560635),(171,130856581849202),(177,15100403819),(179,139104731619503),(183,1843415),(184,3691241495),(186,16107815023),(188,767558489845577924317393674262),(192,896306371875979284963266093101),(194,11437512781245968597014),(195,11437512780695877238806),(196,5111761502068839273115242346266672),(197,132506251550823),(198,15101272150),(204,16510541847),(205,14429339671),(206,11585104749883086422042),(207,8855364999164914704442),(209,11677851755),(211,15705260155),(218,16846119026),(220,2023538),(221,11142297321521979711530),(226,12483256435),(227,354088634336927805585771323409),(228,119850727104539),(231,302093036955842829875822116878),(233,16846250098),(234,1523835),(247,7707625171273899948503019140251720),(248,31737512876698645807292456),(253,309520677080892674677219385375),(259,36876591425291378552782870),(260,187),(261,12175256457150223441930),(268,12322920481182758551622),(269,6774904233079321851655148395945998),(270,12322920481182758518798),(273,9224444022772599308447),(303,15839617194),(321,36876591452328371358941234),(326,5071144665198270194749662674223136),(333,1837537373954220104),(335,13577312605488510795824),(340,12987070831177098764368),(341,12987016787981905813536),(344,12987016787981905428497),(345,12752208051),(347,10551929453568162258958),(348,36876591285657796515979286),(350,1585320401323098192),(352,16577781874),(353,36876591425261138560073742),(363,108202698242195238399959087),(369,36876591425296876782157856),(371,11142315338119512449038),(373,12987070831177367224352),(385,76171551088753261007052970),(386,135255702257778),(398,130853629173902),(399,227057339383918),(422,237502699847790),(423,111225787599529900205940815),(424,230905630081134),(425,2072817),(426,1085498367650807981),(429,4827728531291852981190080080371734),(430,228706606825582),(434,235303676592238),(439,36876591425261138560106518),(443,7545972485668694524207276902219826),(444,129208119967858),(447,986406528377864306),(455,36876591425296876513656864),(461,302093036956077033001578782746),(465,36876591425296876782092320),(467,129208119804018),(471,138554170097787),(477,15772475506),(480,138553968631923),(483,1126035159256580210),(484,36876591425276533602140186),(491,2072690),(492,309519770497352560928461611034),(495,36876591425269935727001638),(496,4501469454986541129742),(497,4501469454986473979918),(503,4243246565901516333082),(504,138554573168830),(505,1108018015256428658),(510,13892968607),(511,4243246583495850123290),(517,5132061228927294631523248627122208),(520,8043618185727237677083),(522,36876480744811541320515610),(524,120409275228302),(526,218254266155014),(528,222652312666118),(529,224851335921670),(531,3449143),(534,3547451),(535,1860051525008474171),(537,7505070978810781986970028349177906),(542,3514655),(545,14630740083),(546,14563598391),(549,36876037883342183842832395),(551,10551893420373029634070),(553,1071983719605330034),(555,111829881547431942942285874),(557,3547439),(562,3547447),(565,1058466322848366766),(568,1126032413765877934),(570,10551929453568162258970),(571,16980598874),(573,36876480731300742438445082),(577,11437373171306787553299),(581,13577366650333239574576),(582,40876235609117266448959933863768244246),(584,3514703),(594,37783285790007848596013088),(597,12081045679),(598,103367400792108542871592982),(603,3449191),(607,3416427),(616,91277847448039477437923375),(617,940945658042619314900046676048),(619,91277958146518317667762190),(620,3449203),(625,104464275169295),(631,1126029112211005554),(634,8855446076609973706895),(635,7010280722443876622362),(637,467988185226920850013869793327),(639,927828394320977935),(647,15436013623),(648,940906974040123966614305194044),(654,7708226830685137427661182705819728),(656,16577650802),(657,1053944577990287390),(661,131956831797359),(663,8486484158686758821927),(667,126458199982199),(699,1974447),(719,128658297176175),(721,111829881506892948957519927),(729,131956832059503),(734,8486484160886587252763),(743,128657491705979),(744,131957100691567),(746,12322934001327489499150),(747,13577312604388663763017),(750,10671571094),(752,3514721),(753,16174792873),(754,3416379),(758,8486511180284925698087),(762,1433773),(763,16979976365),(769,1482911),(771,16108011631),(772,131957100494959),(774,16779010207),(779,1918659564040838266886),(784,916149680279169841432563081266),(785,108202661326189092844003375),(786,896306371543924372040243961903),(796,16174792879),(799,126447528566823),(802,1556529),(818,11585037196439035723823),(820,16509640793),(821,1974503),(822,1556541),(825,1135039063466533083),(836,135255501029557),(839,132503903371409),(840,1958064),(842,129208120205502),(848,16779059419),(853,932349587141902481),(857,9298194954321929101383),(859,422000315732401271932901431418968512651291),(865,14698143886),(866,15772278926),(874,1085498365972717710),(875,1842004685268148230),(880,16577814698),(885,16510541929),(886,1080987069696835665),(896,76473782561672416254722220),(904,12752117929),(908,139103992930474),(910,8486430115490425069607),(914,499761),(916,12617908383),(922,12617900177),(927,1751932692720738310),(933,1556625),(935,1751930493697449994),(943,1974462),(944,1823983689688825871),(945,2072735),(952,126457662529583),(954,126456051982451),(959,8043744286519219970071),(964,15705358447),(966,1035941176476033082),(967,16980336794),(971,9298140900131283918875),(981,7342856270845887706040300701597738),(983,137454927143102),(985,2056368),(1000,1433745),(1001,1080995313953407054),(1002,8855419042361449373723)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2404288,get4 s2404288 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2404288 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x7ba00ac00b0ac1 0xa3c14983a3046a 0xc340da831f09d6 0x1840da828d04e2) (w 0xfc0658578807f 0x1ac0eb85630086 0xfe2af81b500a2 0xfc02787d30101)) (q (w 0x6d41bf855b002a 0x75c2b1801f0002 0xc7c254800f0abe 0x174401c80e90a1e) (w 0x82c17d40018016 0x14441d182ab0326 0x13ac25484890536 0xc341ae84bf063e))) (q (q (w 0x1b5c026814a802b 0x1e5c18685d7002a 0x19c00085bd0faa 0x13342af856300d6) (w 0x143c1b2843d063e 0xe400585d101d2 0xdbc13b80128003 0xaac158802e8027)) (q (w 0x107421184310536 0x11d4009855a802b 0xd9421e80010027 0x2c2e880e90a1e) (w 0x11dc07340018072 0x414158402f80d6 0x70439a85090472 0x1ac23b802f0faa)))) (q (q (q (w 0xc7c26684a903ae 0xbe00585d10a1e 0x1d3c0b684df06ed 0x105416480e306be) (w 0xd4426c83ef02b6 0xbc2b083d706de 0x3a4287800107aa 0x158c01c800b0ba2)) (q (w 0x3a000c00f0abe 0x13da000c00100ca 0x75c040400f83ae 0xd0c339402f8686) (w 0x52a021c001007f 0x1dd41b2843d0332 0x1ebc201800b003e 0x10c00081d70686))) (q (q (w 0x9c40028014809f 0x1dfc00382b701da 0x1f543cb804f0ab6 0x19c03581090086) (w 0x10f421784a900c6 0x1dd41a8842706ca 0x1042002c00b003e 0xd0c00f80050ce6)) (q (w 0xd0c0eb809d0002 0xf0c07340058002 0x102a003c001000a 0x70439a85090472) (w 0x59c03580070faa 0xfa002c001000a 0x1408080610f1e 0x1600586070002))))) (q (q (q (q (w 0x12400680f501c9 0x14cc00183ef082a 0xdbc1b2843d011e 0x424002800b0eea) (w 0x27400f800105e6 0x181c000834303ae 0x61a001c1d50016 0x5c4002c2b90e3a)) (q (w 0x109c0ad800108d6 0x14a4287852b06a2 0x1e00f800b0006 0x7ac34881c10605) (w 0x3641f0812f0f66 0x14bc0c386b70116 0x14a400f806b0b7a 0xd3422d8351084e))) (q (q (w 0x56c005852b0a1e 0x10f400080070026 0xc295850f06ca 0xa40dd40078016) (w 0x74c06a400d832a 0x11d41bf855a8027 0x143c1b2843d0026 0xb3c37582d48027)) (q (w 0x1dfc36b8521096a 0x143c1a884b7009a 0x7c005852f0b7a 0x9c006401580d6) (w 0x14bc00a82c3030e 0x1ac03385bd0faa 0x116c1a88427003e 0x36005850f069a)))) (q (q (q (w 0xdbc23a819b0ab5 0x1c009800d002b 0x14a400082f3003e 0x14ac2878365087a) (w 0x7c299800b0006 0xf34148400383aa 0x16cc01a8226800f 0x1c030800f0206)) (q (w 0x1e00f85330686 0x14ac006c04b0021 0x15c29b80070a52 0xc2778007803e) (w 0x75c00083cd0016 0x2cc0bc83e28027 0x41e680d48053 0x11a4066818e806b))) (q (q (w 0x120c0a98761024a 0x15c438e8187030a 0xd4425b8427003e 0x9c1b2843d089e) (w 0x8602881cf0042 0xd40e780190d8a 0x1c00985290a56 0x2c29b800105e6)) (q (w 0x14cc02b855b00a2 0xa2003c01f0006 0x15c2ad80510112 0x1e003855e8027) (w 0x3c03c813d019d 0x56c00885290686 0x14cc2ad80510002 0x14dc1a88427000e)))))) (q (q (q (q (q (w 0x2c00f800300ae 0x16f401480a6801f 0x156c0288089019e 0xd4421380070a66) (w 0x7c00180570a6e 0x74c01740078016 0x14401181ce8023 0x14cc02b85370ab6)) (q (w 0x14a40108341003e 0xbcc00780070022 0x156c00585370002 0xc00f853300ae) (w 0x4022852a8003 0x754001800b010e 0x1692001c5770003 0x14bc05981fb0f1e))) (q (q (w 0x56c030806b0d6e 0x109c070801f08f6 0x143c1a6845b06a2 0x51c16140078016) (w 0x522007c08709fe 0x143c043800f0676 0x14a40d180070016 0x1cfc0648070801f)) (q (w 0x1c742688153030a 0x109c00f8571000a 0x2541a6845b06a2 0xb0c0138365087a) (w 0x2c2878007028e 0xcec11f835a8023 0x2c28781470022 0x1c0078015000e)))) (q (q (q (w 0x2c2878365087a 0x3e07485290346 0x3a008c33b0da9 0x3e00085630006) (w 0x1dc4199846b0b79 0x94c17140158a52 0x5ac141824d04a2 0x21406d80c90142)) (q (w 0xb2c05983e307c2 0x108425a84990036 0x56c026808b0dae 0x109c031806700d6) (w 0x14ba00dc35109b2 0x14a4002818708d6 0x14400d40058a1e 0x541a88427000a))) (q (q (w 0x143c29482f300d6 0x43c0ce400582b6 0x10421b81870bca 0x140b8836f011a) (w 0x14a4007801f02b6 0x16005850f0006 0x400281d308e1 0x7c2998003001e)) (q (w 0xe6c39284d08007 0xe001855e800b 0xec003400f80ca 0x14cc2b1800f0a52) (w 0x540064007803e 0x15c29b85770a52 0x432006c01f0016 0x3400785290172))))) (q (q (q (q (w 0x2c29b8001000e 0x14cc02b855b00a2 0x602003c003003e 0x117425a8137059a) (w 0x1e3c39f86d70b4a 0x135c2de80ad0162 0x1840448013022e 0xd4421380e10a66)) (q (w 0xd7425f834d08b6 0x2c00f80570a6e 0x14340088570801b 0x113c0d4801900de) (w 0x116c006839b039e 0xec1b2834d087a 0xd2c2b180650a52 0x14400585370002))) (q (q (w 0x7c29980570ab6 0x360038003013e 0x340e9806508e1 0x157c0018001000e) (w 0x992000c54503aa 0x4028855b04ea 0x151a001c36f008e 0x3fc2a7854b095a)) (q (w 0x72427b40078f1a 0x3620383cd03a6 0x1ac007c4f7078d 0xc242ae8409081a) (w 0x14cc000800d0d42 0x360128545003e 0x1584006818b0c0d 0x632006c0010016)))) (q (q (q (w 0x544001401180a2 0xe000801f001a 0x18403580730ab9 0x343c480028027) (w 0x2c00f85330a1e 0xe00085450026 0x1014204840d001d 0x1440e78019044e)) (q (w 0x54400180570ab6 0x14cc287800d0f12 0x1514009800b003e 0x9942ad40038002) (w 0xdbc23a80470022 0x15140098365087a 0x740778528801f 0xc2ac4011889e))) (q (q (w 0x156c02881cf0022 0x10f4009800f00ae 0x14cc3c4850f06ca 0x400681510a8a) (w 0x1aaa000c01f0016 0xff4294400383b2 0x361a284528017 0x7640ad866d0cc9)) (q (w 0x79408a85dc801f 0x56c0ec8187008e 0x4e1a281068023 0x4bc04c84fb03cd) (w 0x116c26b83df0032 0x5607081d9069a 0x17a00dc3fd0a55 0x7601b831d0782))))))) (q (q (q (q (q (q (w 0x15842a280b30021 0x14bc0084021870e 0xd34232801f0a96 0x2a2011c3870886) (w 0x178c17483550d12 0x45414840278722 0x18241e285f70e02 0xdcc0718616805f)) (q (w 0xbc2bc87ab0302 0xd7c1b183710496 0x2bc05a84330a52 0x56c00780110592) (w 0x10b423285470ae2 0x12fc1a884d9069a 0xe1c05f860906ba 0x3cc10340358ab6))) (q (q (w 0x112c241812500a6 0xbcc05981f30c46 0x12dc1a6846503a6 0xb9c294403786a2) (w 0x7a4097811f0312 0xd3422d86c30032 0x146a01fc3af0c12 0x9b400440418002)) (q (w 0x18243a586ed071e 0x52004c041075e 0x13d411340438166 0xa7a022c3410442) (w 0xe1c18f84cd0c8a 0x428d81d9038a 0xc22024c559045e 0x1240e983050812)))) (q (q (q (w 0xacc185804502ea 0x764012855f04be 0x1162b280010a36 0xe1c1a6842d001d) (w 0x14a42b283230097 0x18fc00a404d87fa 0xff429481d90026 0x13e0da860c802b)) (q (w 0xbac0ff823703dd 0x13c2ae84a50532 0x542b4830d05f6 0xd742f084eb097e) (w 0x3841918365063e 0x3ea00ac3fd0a52 0x1461c0838d088a 0x1442af804d0029))) (q (q (w 0x5dc00b40158aca 0x17dc09e83e90956 0x14a418581c10e52 0xd34216800f0092) (w 0x542ac82ab0526 0x1441b285e10abe 0x151401c80010a36 0x159402285630646)) (q (w 0x15a41868048802f 0x146c2af8015002e 0xc8c2a280390002 0xf5c2b280450ac6) (w 0x158c01c80150012 0x1440ec855f008a 0x26000851b0a8a 0x5619b81d30611))))) (q (q (q (q (w 0x242f1805900bd 0x26000851b03b2 0x2fc0d384530a45 0xd0411140178002) (w 0xf1c01286e08073 0x1f4415280c4808b 0xe61e180388093 0x14a2026c06107fd)) (q (w 0x11401080250e32 0xe42d9834d08ca 0x143c00f83c30082 0x115c2ad404583aa) (w 0x15740b7856302b6 0xf5c0a085450ac2 0x1142e8835109b2 0x146287800903aa))) (q (q (w 0x16611e80330449 0x3e2031c3f104bd 0x15e435985930466 0x7641f840658a26) (w 0x428d802504be 0xd601a857280cf 0x134a032c0650b5d 0x31428182930466)) (q (w 0xff43e880698ab2 0x158c0ec80430a52 0x15142b285610ad2 0xc7c26684eb0a36) (w 0x1440ea80670ba2 0x14628780090002 0x8402180150ac5 0x18e41a6852908ca)))) (q (q (q (w 0x48401281d90662 0x75428d85450ac2 0x428780510696 0x42406040518012) (w 0x1be2fa852880d7 0xea038c0bd0a51 0x42402d403b8212 0xbe017852880b7)) (q (w 0x14a200ec01d0a51 0x1c4429440498092 0x1de02b855a80e7 0x14c01580290231) (w 0x12dc2258623024a 0x1194059848306a2 0xf2014c38d069a 0x8fc0a6868f00fa))) (q (q (w 0xae0ec80330006 0x153402a80290add 0x102014c00900ee 0x1cc02f40338ec6) (w 0x183201ec1d900e2 0x1232029c041079a 0x156023855d048e 0x151201ec03d0081)) (q (w 0xac030801b09ee 0x7641a0809d0006 0x8401e40038082 0x1040ec8341013a) (w 0xe340ea834d08ca 0xf6200dc00900ee 0xb2c2d284b300da 0x442d180b30162)))))) (q (q (q (q (q (w 0x40c2ca402b871a 0x24001801b0666 0x13404b4003807a 0x1c2ab80470532) (w 0x11940ec80230056 0x1dc41a884d9069a 0x19a415e401b871a 0x151c0cf829905ae)) (q (w 0x12a42a7854b0aae 0x1dc41a884b7063e 0x1582011c1d5071a 0xfcc0118559006e) (w 0xbcc1c6801b0372 0x6e0ec877103aa 0x16542f680110051 0x1040ec801f0a9a))) (q (q (w 0xd34232803305e6 0x75401e80030ee2 0x6c0048077071a 0xcc029803d0006) (w 0xe020800900ee 0x158200dc1d900b9 0xf5c017815b0c42 0x7541a884d900ba)) (q (w 0x7c0ec807b0b3e 0x7f421181228047 0x86412a824b0aca 0x2941af836305a6) (w 0x12dc16481f3016a 0xd7425f835109b2 0x56c1c683650922 0xd3423280350022)))) (q (q (q (w 0x76403d859f071a 0xfc0ab4029803e 0x29c37685610052 0x75402e85450046) (w 0x158c03b838d00ae 0x1040ec807b0abe 0x8e001801f0012 0x18402384f7000d)) (q (w 0x86c00c80990136 0xf5c2ac8031045e 0x12442af805700ba 0xe3401185cf06ca) (w 0x76403d859f00ee 0xc00f80090082 0x4bc2458564800f 0x19437681d903d2))) (q (q (w 0x13342b1801b014e 0x167c01185cf063e 0x7c02081d900f6 0x2403b838d0006) (w 0x10c2a24007800e 0x1c19781d50082 0x1dc1c680030ac6 0x12001c5610012)) (q (w 0xf8c00c809900c2 0xcbc1a6845b03b2 0x2ec004400581c2 0x180c03780a8800f) (w 0x1e00380a300e6 0xf240308055012d 0x56c0ec81e50352 0xe4403b8545071a))))) (q (q (q (q (w 0xde434a800903aa 0x6e001804103b2 0x9c00d83290ac9 0x7640038003067e) (w 0x3c2a2401b8082 0x104001800d0047 0x7541a6842d0ac6 0xe34003801b0076)) (q (w 0x7c2006c00900ee 0x134c10e8133041a 0x6241a785d50552 0x155c2a98547033e) (w 0x7643af85630a9a 0x13ac26684a90082 0x7541b28491063e 0x6c01d8077071a))) (q (q (w 0xb2013c009000e 0x1d400680270c8a 0x1040ec84190032 0xec0ea834d08b6) (w 0x1dc1c680070036 0xd14035400d8012 0xc00f83910033 0x67c28e4003800e)) (q (w 0x15342a585570aa6 0xb9c271839a804f 0x7a40f2812f0352 0x9c1a6845b03b2) (w 0x1d7c2b180330006 0x13ac266804103b2 0x6c01d81d5063e 0x2403b838d000e)))) (q (q (q (w 0xe00f8533001a 0xd3421680230ac5 0x18a003c00b070e 0x7641a2801d00b6) (w 0x1441dd80410072 0x2602081d90ebe 0x2400b80070025 0x1040ec8051068a)) (q (w 0x158c11481c6800f 0x2c2a285030ad2 0x1c11082270242 0xd14004804100b2) (w 0x1e109800300a2 0x18a004c0390081 0x76400480250106 0x2610980030082))) (q (q (w 0x3c2b082c10031 0x146c2b1800b000a 0x5441a6842d0a8a 0x1c03b838d0012) (w 0x160018001003e 0x52003c3530089 0x1c033805d0042 0x428d81d9004a)) (q (w 0x156c1c6834d08ca 0x1e0ea800302de 0xde417080ab0021 0x1194003833f0722) (w 0x5bc2ad838d069a 0x151428d81d903aa 0x122003c0030002 0x151400283d70096)))))))) (q (q (q (w 0x544000851b0ac6 0x26001801f000e 0x1572005c0690ac9 0x29c0258625009e) (w 0x159400485690016 0x158c00285590a8a 0x1334000851b03b2 0xd7425f831f09d6)) (q (w 0x5440b7855b071a 0x16001801f000e 0x19ac2b0804300b9 0x7642ad838d000a) (w 0x151428d856302de 0x400f800702a2 0xccc02e40058006 0x1e0ec85610c0e))) (q (w 0x34c035801d02e9 0x46c1d384030786 0x146c00381630ac6 0x7c0028321004a) (w 0x7c29980030002 0x412 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h76 h78 h96 h97 h111 h124
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u80 := (R u96 (R u78 (R u76 Z815 76) 78) 96)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u124 (R u96 (R u76 Z1439 76) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u124 (R u96 Z3297 96) 124) 127)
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
  have good : Claims4 f s2404288 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1866,(R u63 Z3247 63),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u78 Z716 78),Z2296,Z3644,(R u78 Z716 78)⟩,⟨(R u82 Z1109 82),(R (R Z2747 u101 101) u113 113),Z3902,(R u82 Z1109 82)⟩,⟨Z1363,Z3018,Z4119,Z1363⟩⟩,⟨⟨Z314,(R (R (R Z2005 u99 99) u101 101) u111 111),Z3325,Z314⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u78 Z2359 78),Z3724,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1166,Z2806,Z3972,Z1166⟩,⟨Z1481,(R u124 Z3111 124),Z4154,Z1481⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z2060 u100 100) u102 102),Z3488,(R u1 Z423 1)⟩,⟨(R (R Z964 u67 67) u81 81),Z2459,Z3806,(R (R Z964 u67 67) u81 81)⟩,⟨Z1218,(R u127 Z2846 127),Z4046,Z1218⟩,⟨(R u96 (R u78 Z1542 78) 96),(R u127 Z3151 127),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩⟩,⟨⟨Z618,Z2196,Z3575,Z618⟩,⟨Z1038,(R (R Z2646 u99 99) u113 113),Z3848,Z1038⟩,⟨Z1274,Z2935,(R u97 Z4092 97),Z1274⟩,⟨(R u127 Z1599 127),Z3220,(R u127 Z1599 127),(R u127 Z1599 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R Z1877 u33 33),(R u127 Z3257 127),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨Z726,(R (R (R Z2323 u101 101) u105 105) u111 111),Z3670,Z726⟩,⟨Z1129,(R (R Z2752 u101 101) u113 113),Z3908,Z1129⟩,⟨(R Z1389 u92 92),(R u63 Z3035 63),Z4124,(R Z1389 u92 92)⟩⟩,⟨⟨Z318,Z2011,Z3335,Z318⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u63 Z2388 63),Z3758,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1179,(R u63 Z2815 63),(R u97 Z4021 97),Z1179⟩,⟨Z1500,(R (R u124 (R Z3123 u92 92) 124) u128 128),Z4159,Z1500⟩⟩,⟨⟨Z524,Z2077,Z3505,Z524⟩,⟨(R u18 Z981 18),Z2499,Z3817,(R u18 Z981 18)⟩,⟨(R u96 Z1226 96),(R u127 Z2852 127),Z4054,(R u96 Z1226 96)⟩,⟨(R u63 Z1568 63),(R u127 Z3162 127),(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨Z633,(R (R Z2221 u99 99) u111 111),Z3586,Z633⟩,⟨Z1053,(R u124 Z2678 124),Z3868,Z1053⟩,⟨(R u18 Z1299 18),(R Z2961 u105 105),(R u97 Z4102 97),(R u18 Z1299 18)⟩,⟨(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),(R Z3229 u128 128),(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u34 Z1916 34),(R u63 Z3266 63),(R u1 Z211 1)⟩,⟨Z749,(R (R (R Z2328 u101 101) u105 105) u111 111),Z3686,Z749⟩,⟨Z1145,Z2762,Z3914,Z1145⟩,⟨Z1447,(R u127 (R u124 Z3049 124) 127),Z4130,Z1447⟩⟩,⟨⟨Z334,Z2020,Z3385,Z334⟩,⟨Z934,(R u63 Z2396 63),Z3765,Z934⟩,⟨Z1186,(R u63 Z2823 63),Z4034,Z1186⟩,⟨(R u96 Z1527 96),(R u63 Z3127 63),Z4166,(R u96 Z1527 96)⟩⟩,⟨⟨Z531,(R u34 Z2119 34),Z3536,Z531⟩,⟨(R u82 Z1000 82),Z2594,Z3830,(R u82 Z1000 82)⟩,⟨Z1235,Z2883,Z4060,Z1235⟩,⟨(R u63 Z1573 63),(R u127 Z3166 127),(R u63 Z1573 63),(R u63 Z1573 63)⟩⟩,⟨⟨(R Z643 u14 14),Z2228,Z3596,(R Z643 u14 14)⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R Z2696 u100 100) u114 114),Z3880,(R (R Z1074 u69 69) u81 81)⟩,⟨(R u82 Z1323 82),Z2965,Z4108,(R u82 Z1323 82)⟩,⟨Z1751,(R u63 Z3235 63),Z1751,Z1751⟩⟩⟩,⟨⟨⟨Z300,Z1979,Z3318,Z300⟩,⟨(R (R Z774 u80 80) u111 111),Z2332,Z3706,(R (R Z774 u80 80) u111 111)⟩,⟨Z1154,Z2781,Z3965,Z1154⟩,⟨Z1470,(R u127 Z3056 127),Z4137,Z1470⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z2031,Z3463,(R (R Z347 u67 67) u69 69)⟩,⟨Z948,(R u63 Z2402 63),Z3789,Z948⟩,⟨(R u96 Z1210 96),(R u127 Z2837 127),Z4040,(R u96 Z1210 96)⟩,⟨(R u96 (R u78 Z1538 78) 96),(R u63 Z3137 63),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩⟩,⟨⟨(R u76 Z548 76),(R u34 Z2131 34),Z3542,(R u76 Z548 76)⟩,⟨Z1023,Z2620,Z3837,Z1023⟩,⟨Z1247,(R Z2910 u128 128),(R u97 Z4080 97),Z1247⟩,⟨(R u127 (R u96 Z1589 96) 127),Z3196,(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩⟩,⟨⟨Z660,(R u124 (R u76 Z2268 76) 124),Z3632,Z660⟩,⟨(R u18 Z1089 18),Z2722,Z3884,(R u18 Z1089 18)⟩,⟨(R Z1337 u92 92),(R u124 Z2992 124),Z4113,(R Z1337 u92 92)⟩,⟨(R u34 Z1801 34),(R u63 Z3241 63),(R u34 Z1801 34),(R u34 Z1801 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1868,(R u127 Z3253 127),(R u1 Z99 1)⟩,⟨(R (R u78 Z721 78) u80 80),Z2299,Z3651,(R (R u78 Z721 78) u80 80)⟩,⟨(R u82 Z1113 82),(R Z2748 u113 113),(R u97 Z3905 97),(R u82 Z1113 82)⟩,⟨Z1364,(R u63 Z3029 63),Z4120,Z1364⟩⟩,⟨⟨Z315,(R (R (R Z2006 u99 99) u101 101) u111 111),Z3327,Z315⟩,⟨(R u82 Z906 82),(R u78 Z2365 78),Z3735,(R u82 Z906 82)⟩,⟨Z1167,(R u63 Z2808 63),Z3976,Z1167⟩,⟨Z1482,(R (R u124 (R Z3119 u92 92) 124) u128 128),Z4155,Z1482⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z2063 u100 100) u102 102),Z3491,(R u1 Z424 1)⟩,⟨(R (R Z966 u67 67) u81 81),Z2460,Z3809,(R (R Z966 u67 67) u81 81)⟩,⟨(R u96 Z1222 96),(R u127 Z2847 127),Z4049,(R u96 Z1222 96)⟩,⟨(R u78 Z1546 78),(R u127 Z3152 127),(R u78 Z1546 78),(R u78 Z1546 78)⟩⟩,⟨⟨Z630,(R (R (R Z2217 u99 99) u105 105) u111 111),Z3578,Z630⟩,⟨Z1043,Z2647,Z3854,Z1043⟩,⟨(R (R Z1282 u73 73) u81 81),Z2938,(R u97 Z4094 97),(R (R Z1282 u73 73) u81 81)⟩,⟨(R (R u96 (R Z1654 u92 92) 96) u128 128),(R Z3225 u128 128),(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R u96 (R Z1654 u92 92) 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u34 Z1906 34),(R u127 Z3259 127),(R u1 Z205 1)⟩,⟨Z735,(R (R (R Z2324 u101 101) u105 105) u111 111),Z3680,Z735⟩,⟨Z1130,Z2753,Z3909,Z1130⟩,⟨(R Z1390 u92 92),(R u63 Z3036 63),Z4127,(R Z1390 u92 92)⟩⟩,⟨⟨Z319,Z2013,Z3337,Z319⟩,⟨Z917,(R u63 Z2390 63),Z3762,Z917⟩,⟨Z1180,(R u63 Z2817 63),Z4028,Z1180⟩,⟨Z1507,Z3124,Z4161,Z1507⟩⟩,⟨⟨Z528,Z2080,Z3521,Z528⟩,⟨(R u18 Z983 18),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3823,(R u18 Z983 18)⟩,⟨Z1227,Z2859,Z4055,Z1227⟩,⟨(R u63 Z1569 63),(R u127 Z3163 127),(R u63 Z1569 63),(R u63 Z1569 63)⟩⟩,⟨⟨Z634,(R (R (R Z2222 u99 99) u105 105) u111 111),Z3589,Z634⟩,⟨Z1058,Z2680,Z3873,Z1058⟩,⟨(R u18 Z1303 18),(R (R Z2962 u105 105) u113 113),Z4103,(R u18 Z1303 18)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),(R u63 Z3232 63),(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z1958,(R u63 Z3267 63),(R u1 Z213 1)⟩,⟨Z750,Z2329,Z3688,Z750⟩,⟨Z1148,Z2767,Z3917,Z1148⟩,⟨Z1455,(R u127 (R u124 Z3050 124) 127),Z4132,Z1455⟩⟩,⟨⟨Z335,Z2021,Z3445,Z335⟩,⟨Z935,(R u63 Z2398 63),Z3773,Z935⟩,⟨Z1189,(R u63 Z2824 63),(R u97 Z4037 97),Z1189⟩,⟨(R u96 Z1528 96),(R u63 Z3128 63),(R u96 Z1528 96),(R u96 Z1528 96)⟩⟩,⟨⟨Z532,(R u34 Z2122 34),Z3538,Z532⟩,⟨(R u82 Z1008 82),Z2615,Z3831,(R u82 Z1008 82)⟩,⟨Z1236,Z2898,Z4061,Z1236⟩,⟨(R u127 (R u96 Z1583 96) 127),Z3175,(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩⟩,⟨⟨(R u78 Z647 78),(R u124 Z2255 124),Z3603,(R u78 Z647 78)⟩,⟨(R (R Z1075 u69 69) u81 81),Z2700,Z3881,(R (R Z1075 u69 69) u81 81)⟩,⟨(R u82 Z1331 82),Z2972,Z4109,(R u82 Z1331 82)⟩,⟨Z1763,(R u63 Z3236 63),Z1763,Z1763⟩⟩⟩,⟨⟨⟨Z308,Z1982,Z3319,Z308⟩,⟨(R (R Z775 u80 80) u111 111),Z2341,Z3718,(R (R Z775 u80 80) u111 111)⟩,⟨Z1155,(R (R Z2802 u102 102) u114 114),(R u97 Z3968 97),Z1155⟩,⟨Z1471,(R u127 Z3057 127),Z4138,Z1471⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z2045,Z3464,(R (R Z348 u67 67) u69 69)⟩,⟨Z950,Z2453,Z3792,Z950⟩,⟨(R u96 Z1213 96),(R u127 Z2840 127),Z4041,(R u96 Z1213 96)⟩,⟨(R u96 Z1539 96),(R u63 Z3138 63),(R u96 Z1539 96),(R u96 Z1539 96)⟩⟩,⟨⟨Z557,Z2170,Z3543,Z557⟩,⟨Z1025,(R (R Z2641 u99 99) u113 113),Z3840,Z1025⟩,⟨Z1248,Z2912,(R u97 Z4082 97),Z1248⟩,⟨(R u127 Z1594 127),Z3198,(R u127 Z1594 127),(R u127 Z1594 127)⟩⟩,⟨⟨(R u78 Z703 78),Z2276,Z3635,(R u78 Z703 78)⟩,⟨(R u18 Z1094 18),Z2724,Z3885,(R u18 Z1094 18)⟩,⟨Z1341,(R u124 Z2995 124),Z4114,Z1341⟩,⟨(R u34 Z1802 34),(R u63 Z3242 63),(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z1874 u33 33),(R u127 Z3254 127),(R u1 Z100 1)⟩,⟨(R (R u78 Z723 78) u80 80),Z2300,Z3661,(R (R u78 Z723 78) u80 80)⟩,⟨(R u82 Z1115 82),(R (R Z2749 u101 101) u113 113),Z3906,(R u82 Z1115 82)⟩,⟨Z1366,(R u63 Z3030 63),Z4121,Z1366⟩⟩,⟨⟨Z316,(R (R Z2008 u101 101) u111 111),Z3328,Z316⟩,⟨(R u82 Z907 82),(R u78 Z2371 78),Z3739,(R u82 Z907 82)⟩,⟨Z1169,(R u63 Z2811 63),Z3977,Z1169⟩,⟨Z1490,(R (R u124 (R Z3120 u92 92) 124) u128 128),Z4157,Z1490⟩⟩,⟨⟨(R u78 (R u76 Z497 76) 78),Z2074,Z3495,(R u78 (R u76 Z497 76) 78)⟩,⟨(R (R Z967 u67 67) u81 81),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3810,(R (R Z967 u67 67) u81 81)⟩,⟨(R u96 Z1223 96),(R u127 Z2849 127),(R u97 Z4052 97),(R u96 Z1223 96)⟩,⟨Z1553,(R u127 Z3153 127),Z1553,Z1553⟩⟩,⟨⟨Z631,(R (R (R Z2218 u99 99) u105 105) u111 111),Z3579,Z631⟩,⟨(R Z1046 u17 17),Z2653,Z3861,(R Z1046 u17 17)⟩,⟨(R Z1283 u81 81),Z2945,(R u97 Z4096 97),(R Z1283 u81 81)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),(R Z3226 u128 128),(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u34 Z1910 34),(R u127 Z3261 127),(R u1 Z206 1)⟩,⟨Z747,(R (R Z2325 u105 105) u111 111),Z3683,Z747⟩,⟨Z1141,Z2755,Z3912,Z1141⟩,⟨(R Z1392 u92 92),(R u63 Z3037 63),Z4128,(R Z1392 u92 92)⟩⟩,⟨⟨Z320,Z2016,Z3339,Z320⟩,⟨Z922,(R u63 Z2392 63),Z3763,Z922⟩,⟨Z1181,(R u63 Z2820 63),Z4029,Z1181⟩,⟨Z1509,(R u63 Z3125 63),Z4162,Z1509⟩⟩,⟨⟨Z529,(R Z2086 u33 33),Z3524,Z529⟩,⟨(R u18 Z985 18),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3826,(R u18 Z985 18)⟩,⟨(R u96 Z1228 96),Z2872,Z4056,(R u96 Z1228 96)⟩,⟨(R u63 Z1571 63),(R u127 Z3164 127),(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨Z637,Z2223,Z3591,Z637⟩,⟨Z1064,(R u124 Z2682 124),Z3874,Z1064⟩,⟨(R u18 Z1306 18),(R (R Z2963 u105 105) u113 113),Z4104,(R u18 Z1306 18)⟩,⟨(R u34 Z1719 34),(R u63 Z3233 63),(R u34 Z1719 34),(R u34 Z1719 34)⟩⟩⟩,⟨⟨⟨(R u78 Z287 78),Z1965,(R u63 Z3272 63),(R u78 Z287 78)⟩,⟨Z761,Z2330,Z3703,Z761⟩,⟨Z1151,Z2768,Z3963,Z1151⟩,⟨Z1464,(R u127 (R u124 Z3051 124) 127),Z4135,Z1464⟩⟩,⟨⟨Z336,Z2025,Z3460,Z336⟩,⟨Z937,(R u63 Z2399 63),Z3774,Z937⟩,⟨Z1192,(R u63 Z2826 63),Z4038,Z1192⟩,⟨(R u96 (R u78 Z1529 78) 96),(R u63 Z3135 63),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩⟩,⟨⟨(R u76 Z544 76),(R u34 Z2125 34),Z3539,(R u76 Z544 76)⟩,⟨(R u82 Z1009 82),Z2616,Z3832,(R u82 Z1009 82)⟩,⟨Z1242,(R Z2907 u128 128),Z4062,Z1242⟩,⟨(R u127 (R u96 Z1586 96) 127),Z3177,(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩⟩,⟨⟨(R u78 Z648 78),(R u76 Z2256 76),Z3613,(R u78 Z648 78)⟩,⟨(R u18 Z1081 18),Z2713,Z3882,(R u18 Z1081 18)⟩,⟨(R u82 Z1332 82),(R (R Z2989 u50 50) u60 60),Z4110,(R u82 Z1332 82)⟩,⟨(R Z1769 u33 33),(R u63 Z3237 63),(R Z1769 u33 33),(R Z1769 u33 33)⟩⟩⟩,⟨⟨⟨Z309,Z1983,Z3321,Z309⟩,⟨(R Z776 u111 111),Z2343,Z3719,(R Z776 u111 111)⟩,⟨Z1158,(R (R Z2804 u102 102) u114 114),Z3969,Z1158⟩,⟨Z1473,(R u127 Z3061 127),Z4140,Z1473⟩⟩,⟨⟨(R Z403 u80 80),Z2046,Z3465,(R Z403 u80 80)⟩,⟨Z952,Z2456,Z3799,Z952⟩,⟨(R u96 Z1216 96),(R u127 Z2841 127),Z4044,(R u96 Z1216 96)⟩,⟨(R u96 (R u78 Z1540 78) 96),(R u63 Z3139 63),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z2193,Z3545,(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨Z1032,(R Z2642 u113 113),Z3841,Z1032⟩,⟨Z1251,Z2932,(R u97 Z4084 97),Z1251⟩,⟨(R u127 Z1595 127),Z3199,(R u127 Z1595 127),(R u127 Z1595 127)⟩⟩,⟨⟨(R u78 Z705 78),Z2293,Z3639,(R u78 Z705 78)⟩,⟨(R u82 Z1103 82),Z2726,Z3886,(R u82 Z1103 82)⟩,⟨Z1355,(R u124 Z3004 124),Z4115,Z1355⟩,⟨Z1855,(R u63 Z3244 63),Z1855,Z1855⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z1875 u33 33),(R u127 Z3256 127),(R u1 Z101 1)⟩,⟨Z724,Z2302,Z3665,Z724⟩,⟨(R u82 Z1120 82),(R (R Z2751 u101 101) u113 113),Z3907,(R u82 Z1120 82)⟩,⟨Z1367,(R u63 Z3031 63),Z4123,Z1367⟩⟩,⟨⟨Z317,(R (R (R Z2010 u99 99) u101 101) u111 111),Z3333,Z317⟩,⟨(R u82 Z910 82),(R u63 Z2385 63),Z3756,(R u82 Z910 82)⟩,⟨Z1177,(R u63 Z2814 63),Z3980,Z1177⟩,⟨Z1496,(R (R u124 (R Z3122 u92 92) 124) u128 128),Z4158,Z1496⟩⟩,⟨⟨Z512,Z2076,Z3496,Z512⟩,⟨(R u18 Z972 18),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3813,(R u18 Z972 18)⟩,⟨(R u96 Z1225 96),(R u127 Z2850 127),Z4053,(R u96 Z1225 96)⟩,⟨(R u63 Z1566 63),(R u127 Z3161 127),(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨Z632,(R (R Z2219 u105 105) u111 111),Z3581,Z632⟩,⟨(R Z1048 u17 17),(R (R Z2671 u50 50) u60 60),Z3866,(R Z1048 u17 17)⟩,⟨(R (R Z1286 u73 73) u81 81),(R (R Z2959 u105 105) u113 113),(R u97 Z4098 97),(R (R Z1286 u73 73) u81 81)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),(R Z3227 u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u34 Z1911 34),(R (R u127 (R Z3263 u111 111) 127) u128 128),(R u1 Z207 1)⟩,⟨Z748,(R (R Z2326 u101 101) u111 111),Z3684,Z748⟩,⟨Z1142,Z2757,Z3913,Z1142⟩,⟨(R (R (R Z1420 u12 12) u32 32) u60 60),(R u127 (R u124 Z3045 124) 127),Z4129,(R (R (R Z1420 u12 12) u32 32) u60 60)⟩⟩,⟨⟨Z323,Z2019,Z3341,Z323⟩,⟨Z926,(R u63 Z2394 63),Z3764,Z926⟩,⟨Z1182,(R u63 Z2821 63),Z4030,Z1182⟩,⟨(R (R Z1526 u14 14) u32 32),(R u63 Z3126 63),Z4164,(R (R Z1526 u14 14) u32 32)⟩⟩,⟨⟨Z530,(R Z2089 u33 33),Z3525,Z530⟩,⟨(R u82 Z997 82),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3829,(R u82 Z997 82)⟩,⟨Z1231,Z2880,Z4059,Z1231⟩,⟨(R u63 Z1572 63),(R u127 Z3165 127),(R u63 Z1572 63),(R u63 Z1572 63)⟩⟩,⟨⟨Z638,Z2224,Z3594,Z638⟩,⟨(R (R Z1070 u69 69) u81 81),(R u124 Z2691 124),Z3875,(R (R Z1070 u69 69) u81 81)⟩,⟨(R u82 Z1319 82),(R (R Z2964 u105 105) u113 113),Z4105,(R u82 Z1319 82)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z3234 63),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),Z1971,Z3317,(R (R (R Z296 u66 66) u69 69) u102 102)⟩,⟨(R (R Z773 u80 80) u111 111),Z2331,Z3704,(R (R Z773 u80 80) u111 111)⟩,⟨Z1153,(R Z2779 u50 50),Z3964,Z1153⟩,⟨Z1469,(R u127 Z3055 127),Z4136,Z1469⟩⟩,⟨⟨Z346,Z2028,Z3462,Z346⟩,⟨(R Z940 u17 17),(R u63 Z2401 63),Z3787,(R Z940 u17 17)⟩,⟨(R Z1208 u32 32),(R u127 Z2834 127),Z4039,(R Z1208 u32 32)⟩,⟨(R u96 Z1530 96),(R u63 Z3136 63),(R u96 Z1530 96),(R u96 Z1530 96)⟩⟩,⟨⟨(R u76 Z545 76),(R u34 Z2128 34),Z3540,(R u76 Z545 76)⟩,⟨(R u82 Z1012 82),Z2619,Z3835,(R u82 Z1012 82)⟩,⟨Z1245,(R Z2909 u128 128),Z4064,Z1245⟩,⟨(R u127 (R u96 Z1588 96) 127),Z3185,(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩⟩,⟨⟨(R u78 Z654 78),(R u124 (R u76 Z2259 76) 124),Z3620,(R u78 Z654 78)⟩,⟨(R u18 Z1083 18),Z2716,Z3883,(R u18 Z1083 18)⟩,⟨(R u82 Z1334 82),(R (R Z2991 u50 50) u60 60),Z4111,(R u82 Z1334 82)⟩,⟨(R u34 Z1800 34),(R u63 Z3238 63),(R u34 Z1800 34),(R u34 Z1800 34)⟩⟩⟩,⟨⟨⟨Z310,Z1984,Z3323,Z310⟩,⟨Z786,Z2358,Z3722,Z786⟩,⟨Z1165,(R (R Z2805 u102 102) u114 114),Z3970,Z1165⟩,⟨Z1478,(R u127 Z3062 127),Z4153,Z1478⟩⟩,⟨⟨(R u1 Z420 1),Z2047,Z3467,(R u1 Z420 1)⟩,⟨Z961,Z2458,Z3803,Z961⟩,⟨(R u96 Z1217 96),(R u127 Z2843 127),Z4045,(R u96 Z1217 96)⟩,⟨(R u96 Z1541 96),(R u63 Z3140 63),(R u96 Z1541 96),(R u96 Z1541 96)⟩⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u92 92),Z2195,Z3574,(R (R (R u76 Z617 76) u80 80) u92 92)⟩,⟨Z1037,(R (R Z2644 u99 99) u113 113),Z3842,Z1037⟩,⟨Z1265,Z2934,(R u97 Z4086 97),Z1265⟩,⟨(R u127 Z1597 127),Z3201,(R u127 Z1597 127),(R u127 Z1597 127)⟩⟩,⟨⟨(R u78 Z707 78),Z2295,Z3641,(R u78 Z707 78)⟩,⟨(R u82 Z1107 82),Z2735,Z3897,(R u82 Z1107 82)⟩,⟨Z1356,(R (R Z3016 u106 106) u114 114),Z4118,Z1356⟩,⟨Z1860,(R u63 Z3246 63),Z1860,Z1860⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
