import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s2577733 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 63228026216531) (lf 105563719991326) (lf 141838208024582)) (node (lf 17044242358287) (lf 123709890896033) (lf 136353267253326) (lf 17044242358287)) (node (lf 15906349229) (lf 139104933028083) (lf 15906349229) (lf 15906349229)) (node (lf 35738222026781) (lf 8658034785) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 43433863553039) (lf 66526963769431) (lf 105565330604086) (lf 43433863553039)) (node (lf 53328528793625) (lf 13282160193960348811304) (lf 128657893703776) (lf 53328528793625)) (node (lf 62126769446957) (lf 2039929) (lf 62126769446957) (lf 62126769446957)) (node (lf 1581239) (lf 3244331) (lf 1581239) (lf 1581239))) (node (node (lf 17044108140551) (lf 14765744282) (lf 126456320278586) (lf 17044108140551)) (node (lf 106113677861009) (lf 138554371817644) (lf 138554706460786) (lf 106113677861009)) (node (lf 133053390700723) (lf 8255332459) (lf 133053390700723) (lf 133053390700723)) (node (lf 56630687948871) (lf 3309935) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 50029859676187) (lf 6510338139) (lf 1687630) (lf 50029859676187)) (node (lf 15637749927) (lf 132507057856721) (lf 15637749927) (lf 15637749927)) (node (lf 35737953558553) (lf 139104597278908) (lf 35737953558553) (lf 35737953558553)) (node (lf 4058707078016750108686) (lf 138548129792016) (lf 4058707078016750108686) (lf 4058707078016750108686)))) (node (node (node (lf 4764917767) (lf 48934106587159) (lf 123155906297886) (lf 4764917767)) (node (lf 423355409148067854) (lf 123709555343520) (lf 126458199326806) (lf 423355409148067854)) (node (lf 495422350444281894) (lf 136355885498548) (lf 495422350444281894) (lf 495422350444281894)) (node (lf 68723839311925) (lf 8657838145) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 43433863667727) (lf 103972048106303450790821912) (lf 123157516910646) (lf 43433863667727)) (node (lf 35736342732825) (lf 136355080093864) (lf 138553498501216) (lf 35736342732825)) (node (lf 106114751783057) (lf 4722911483303528562744) (lf 106114751783057) (lf 106114751783057)) (node (lf 1532079) (lf 3195205) (lf 1532079) (lf 1532079))) (node (node (lf 47830836371475) (lf 53332555817037) (lf 136351925076026) (lf 47830836371475)) (node (lf 1482925) (lf 7584211023) (lf 1482925) (lf 1482925)) (node (lf 16443220149) (lf 8255266875) (lf 16443220149) (lf 16443220149)) (node (lf 5973286921) (lf 86871082516496) (lf 5973286921) (lf 5973286921))) (node (node (lf 32437673615371) (lf 6376087639) (lf 1884262) (lf 32437673615371)) (node (lf 1400875) (lf 132506990543024) (lf 1400875) (lf 1400875)) (node (lf 136901614297241) (lf 1056879) (lf 136901614297241) (lf 136901614297241)) (node (lf 1695886) (lf 113259898847256) (lf 1695886) (lf 1695886)))) (node (node (node (lf 2885804043) (lf 4353854988144777674774) (lf 136350046027806) (lf 2885804043)) (node (lf 10671546511) (lf 4353927054535982596166) (lf 123159932829786) (lf 10671546511)) (node (lf 11745452199) (lf 8121147479) (lf 11745452199) (lf 11745452199)) (node (lf 106115557187741) (lf 3326211) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 95668115996815) (lf 136904298930329) (lf 133053121708086) (lf 95668115996815)) (node (lf 53330676293657) (lf 4501501009324950503466) (lf 136354877866086) (lf 53330676293657)) (node (lf 106114751733905) (lf 136904835801273) (lf 106114751733905) (lf 106114751733905)) (node (lf 1433759) (lf 3162439) (lf 1433759) (lf 1433759))) (node (node (lf 118208171548823) (lf 68725987057741) (lf 119859653066816) (lf 118208171548823)) (node (lf 10847144912192706764806) (lf 7449960495) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 531455546046693414) (lf 4722929499901061333052) (lf 531455546046693414) (lf 531455546046693414)) (node (lf 58829979607051) (lf 1179664) (lf 58829979607051) (lf 58829979607051))) (node (node (lf 120409073885339) (lf 6376054815) (lf 2031736) (lf 120409073885339)) (node (lf 129205167055019) (lf 4501537042520553046066) (lf 129205167055019) (lf 129205167055019)) (node (lf 1531963) (lf 974959) (lf 1531963) (lf 1531963)) (node (lf 62128917192783) (lf 86871887822876) (lf 62128917192783) (lf 62128917192783)))) (node (node (node (lf 1171471) (lf 1761430) (lf 126455514972206) (lf 1171471)) (node (lf 35736342749213) (lf 15571148966) (lf 133055537627226) (lf 35736342749213)) (node (lf 35737416622121) (lf 7986896951) (lf 35737416622121) (lf 35737416622121)) (node (lf 106115557073053) (lf 3227941) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 1812127763) (lf 4501428942933745811482) (lf 1523770) (lf 1812127763)) (node (lf 106113677893785) (lf 1941613) (lf 138554169589866) (lf 106113677893785)) (node (lf 63225878470707) (lf 8389615731) (lf 63225878470707) (lf 63225878470707)) (node (lf 576496490458251296) (lf 3211609) (lf 576496490458251296) (lf 576496490458251296))) (node (node (lf 119309428007063) (lf 139103322218653) (lf 131954281152576) (lf 119309428007063)) (node (lf 126456052433063) (lf 110620845065368920025317422) (lf 126456052433063) (lf 126456052433063)) (node (lf 12282290327) (lf 139104664527037) (lf 12282290327) (lf 12282290327)) (node (lf 1695823) (lf 126453501706256) (lf 1695823) (lf 1695823))) (node (node (lf 121508719730843) (lf 4722803383716721393696) (lf 126457662455886) (lf 121508719730843)) (node (lf 4094009387) (lf 1990834) (lf 4094009387) (lf 4094009387)) (node (lf 549471593488007194) (lf 8658067569) (lf 549471593488007194) (lf 549471593488007194)) (node (lf 123709085573265) (lf 119857237147676) (lf 123709085573265) (lf 123709085573265))))) (node (node (node (node (lf 2617368583) (lf 63228026183699) (lf 1294366) (lf 2617368583)) (node (lf 423355959239458838) (lf 123709823844560) (lf 138552290541646) (lf 423355959239458838)) (node (lf 8707709976289488486540) (lf 136905641320629) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 68723839311931) (lf 8658034753) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 25840603750411) (lf 53332287332377) (lf 1490998) (lf 25840603750411)) (node (lf 35736342749201) (lf 136905372803303) (lf 131956428636256) (lf 35736342749201)) (node (lf 35737416572945) (lf 66528440164409) (lf 35737416572945) (lf 35737416572945)) (node (lf 1581231) (lf 3211569) (lf 1581231) (lf 1581231))) (node (node (lf 30238650343447) (lf 1794202) (lf 128655343566906) (lf 30238650343447)) (node (lf 123708011454617) (lf 138554573168812) (lf 138555109113976) (lf 123708011454617)) (node (lf 4094107701) (lf 8255332443) (lf 4094107701) (lf 4094107701)) (node (lf 12027736546106405347334) (lf 3252619) (lf 12027736546106405347334) (lf 12027736546106405347334))) (node (node (lf 50031738724379) (lf 6510338135) (lf 1753174) (lf 50031738724379)) (node (lf 15637815465) (lf 132507057856689) (lf 15637815465) (lf 15637815465)) (node (lf 66524816023607) (lf 139104060407996) (lf 66524816023607) (lf 66524816023607)) (node (lf 1704143) (lf 85772107743256) (lf 1704143) (lf 1704143)))) (node (node (node (lf 2582715319200744800263) (lf 48934106488855) (lf 126454441230366) (lf 2582715319200744800263)) (node (lf 88521357615255) (lf 63229100089443) (lf 133055269191766) (lf 88521357615255)) (node (lf 495422350444281870) (lf 138555110105268) (lf 495422350444281870) (lf 495422350444281870)) (node (lf 35738221912093) (lf 3162371) (lf 35738221912093) (lf 35738221912093))) (node (node (lf 113810124972175) (lf 136904298930391) (lf 126456051843126) (lf 113810124972175)) (node (lf 53328528777241) (lf 136355549880488) (lf 128658296356966) (lf 53328528777241)) (node (lf 132503030849681) (lf 4722911483303528431672) (lf 132503030849681) (lf 132503030849681)) (node (lf 1532063) (lf 3227973) (lf 1532063) (lf 1532063))) (node (node (lf 30238650327047) (lf 68725987057755) (lf 138550948364346) (lf 30238650327047)) (node (lf 12081004712) (lf 7584210991) (lf 12081004712) (lf 12081004712)) (node (lf 1499191) (lf 8255135803) (lf 1499191) (lf 1499191)) (node (lf 50033081294923) (lf 100065222246416) (lf 50033081294923) (lf 50033081294923))) (node (node (lf 50029859659787) (lf 6376087631) (lf 1917034) (lf 50029859659787)) (node (lf 32438747504683) (lf 132506722107568) (lf 32438747504683) (lf 32438747504683)) (node (lf 136902151184565) (lf 1056863) (lf 136902151184565) (lf 136902151184565)) (node (lf 1712209) (lf 119856968712216) (lf 1712209) (lf 1712209)))) (node (node (node (lf 5033287691) (lf 4353854987594686316566) (lf 138549069316126) (lf 5033287691)) (node (lf 1318945) (lf 4353927054535982596134) (lf 126458467762266) (lf 1318945)) (node (lf 11745452175) (lf 8121147447) (lf 11745452175) (lf 11745452175)) (node (lf 139101174472891) (lf 3350935) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 1187857) (lf 136354476007576) (lf 136351656640566) (lf 1187857)) (node (lf 53330676293649) (lf 1933547) (lf 138553901154406) (lf 53330676293649)) (node (lf 132504104607913) (lf 136905574121656) (lf 132504104607913) (lf 132504104607913)) (node (lf 1581121) (lf 3342663) (lf 1581121) (lf 1581121))) (node (node (lf 118209782161559) (lf 139103322218715) (lf 123158187999296) (lf 118209782161559)) (node (lf 127005875314855) (lf 7449927759) (lf 127005875314855) (lf 127005875314855)) (node (lf 531455546046693398) (lf 4722929499901061201980) (lf 531455546046693398) (lf 531455546046693398)) (node (lf 12175328513094859710474) (lf 113259361976336) (lf 12175328513094859710474) (lf 12175328513094859710474))) (node (node (lf 120409073901723) (lf 6375989279) (lf 2064508) (lf 120409073901723)) (node (lf 102266259734699) (lf 1999091) (lf 102266259734699) (lf 102266259734699)) (node (lf 549472143847866410) (lf 974943) (lf 549472143847866410) (lf 549472143847866410)) (node (lf 53331750412305) (lf 102265050841116) (lf 53331750412305) (lf 53331750412305)))) (node (node (node (lf 17043571204107) (lf 1777753) (lf 128654538260526) (lf 17043571204107)) (node (lf 53328528793629) (lf 1892518) (lf 136354072559706) (lf 53328528793629)) (node (lf 35737416622097) (lf 7986798679) (lf 35737416622097) (lf 35737416622097)) (node (lf 139101174472877) (lf 3309861) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 5570256915) (lf 4501428942383386017818) (lf 113262180548666) (lf 5570256915)) (node (lf 106113677893777) (lf 68727060930667) (lf 136355548954736) (lf 106113677893777)) (node (lf 133602945179827) (lf 8389615723) (lf 133602945179827) (lf 133602945179827)) (node (lf 576496490189815840) (lf 3318163) (lf 576496490189815840) (lf 576496490189815840))) (node (node (lf 119307817394313) (lf 138553499295962) (lf 133053792796736) (lf 119307817394313)) (node (lf 3288670247) (lf 1974385) (lf 3288670247) (lf 3288670247)) (node (lf 828762948696850582) (lf 139104127525053) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 44535523139599) (lf 128652524994576) (lf 44535523139599) (lf 44535523139599))) (node (node (lf 121506840682637) (lf 4722803383716721328160) (lf 128656685744206) (lf 121506840682637)) (node (lf 7315267629) (lf 2007157) (lf 7315267629) (lf 7315267629)) (node (lf 1548349) (lf 8658067553) (lf 1548349) (lf 1548349)) (node (lf 132505178595473) (lf 123155772080156) (lf 132505178595473) (lf 132505178595473))))) (node (node (node (node (lf 4764852231) (lf 6241820755) (lf 113260301500446) (lf 4764852231)) (node (lf 423355959239458830) (lf 123709823844512) (lf 119861129461846) (lf 423355959239458830)) (node (lf 1433647) (lf 139104664576181) (lf 1433647) (lf 1433647)) (node (lf 68723570860061) (lf 8657969249) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 43432789794827) (lf 66526963769417) (lf 113261912113206) (lf 43432789794827)) (node (lf 53328528793617) (lf 132506789404841) (lf 133055940280416) (lf 53328528793617)) (node (lf 62126769446953) (lf 66528305946681) (lf 62126769446953) (lf 62126769446953)) (node (lf 1581215) (lf 3350935) (lf 1581215) (lf 1581215))) (node (node (lf 47830836387863) (lf 1810525) (lf 131953878499386) (lf 47830836387863)) (node (lf 123708011454609) (lf 7584211051) (lf 123708011454609) (lf 123708011454609)) (node (lf 16443154611) (lf 8255332411) (lf 16443154611) (lf 16443154611)) (node (lf 5436416071) (lf 3187075) (lf 5436416071) (lf 5436416071))) (node (node (lf 32437673615379) (lf 6510338127) (lf 1785946) (lf 32437673615379)) (node (lf 15637881001) (lf 132506990739664) (lf 15637881001) (lf 15637881001)) (node (lf 66524279136281) (lf 1056891) (lf 66524279136281) (lf 66524279136281)) (node (lf 13960339598) (lf 102264782405656) (lf 13960339598) (lf 13960339598)))) (node (node (node (lf 10201727113) (lf 4353854988144777773126) (lf 128653464518686) (lf 10201727113)) (node (lf 10805829787) (lf 194620672491619) (lf 136353804124246) (lf 10805829787)) (node (lf 495422350444249102) (lf 8121147507) (lf 495422350444249102) (lf 495422350444249102)) (node (lf 68723839311917) (lf 3187075) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 113811198713999) (lf 123709622509721) (lf 128655075131446) (lf 113811198713999)) (node (lf 53330676293661) (lf 1925227) (lf 131956831289446) (lf 53330676293661)) (node (lf 106114751766673) (lf 4722911483302723125304) (lf 106114751766673) (lf 106114751766673)) (node (lf 1499311) (lf 3293509) (lf 1499311) (lf 1499311))) (node (node (lf 47830836371463) (lf 68725718605853) (lf 1572928) (lf 47830836371463)) (node (lf 1368103) (lf 7449960551) (lf 1368103) (lf 1368103)) (node (lf 31339772698647) (lf 2072701) (lf 31339772698647) (lf 31339772698647)) (node (lf 58829979639883) (lf 102264245534736) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 50031738740763) (lf 6376087583) (lf 1966192) (lf 50031738740763)) (node (lf 58827831894059) (lf 1990771) (lf 58827831894059) (lf 58827831894059)) (node (lf 106115288604825) (lf 1007735) (lf 106115288604825) (lf 106115288604825)) (node (lf 53331750412365) (lf 123155503644696) (lf 53331750412365) (lf 53331750412365)))) (node (node (node (lf 2885902347) (lf 1769687) (lf 105564793733166) (lf 2885902347)) (node (lf 18144022470681) (lf 1900775) (lf 128657491050586) (lf 18144022470681)) (node (lf 1450033) (lf 7986896999) (lf 1450033) (lf 1450033)) (node (lf 106115557138589) (lf 3178789) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 114909770817677) (lf 4501428942933745877066) (lf 138550679928886) (lf 114909770817677)) (node (lf 123705863954589) (lf 15839617194) (lf 131957099724906) (lf 123705863954589)) (node (lf 132504104607889) (lf 136905573990584) (lf 132504104607889) (lf 132504104607889)) (node (lf 35738222010417) (lf 3342667) (lf 35738222010417) (lf 35738222010417))) (node (node (lf 118209782210711) (lf 123709890977949) (lf 126456722931776) (lf 118209782210711)) (node (lf 127005875364007) (lf 7449927727) (lf 127005875364007) (lf 127005875364007)) (node (lf 531454995955236886) (lf 4722929499900524331068) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 5436448843) (lf 119856431841296) (lf 5436448843) (lf 5436448843))) (node (node (lf 102265185861787) (lf 1843297) (lf 119860592590926) (lf 102265185861787)) (node (lf 128655344124075) (lf 16376553650) (lf 128655344124075) (lf 128655344124075)) (node (lf 549472143847866394) (lf 576527830432464990) (lf 549472143847866394) (lf 549472143847866394)) (node (lf 101553901283135817486237712) (lf 105563585773596) (lf 101553901283135817486237712) (lf 101553901283135817486237712)))) (node (node (node (lf 25840603766799) (lf 53332287348821) (lf 131953073193006) (lf 25840603766799)) (node (lf 18144022437905) (lf 1908841) (lf 138553095848026) (lf 18144022437905)) (node (lf 62126769446959) (lf 7986798647) (lf 62126769446959) (lf 62126769446959)) (node (lf 139101174472861) (lf 3326245) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 1237015) (lf 1802459) (lf 119859250413626) (lf 1237015)) (node (lf 123705863938193) (lf 139104396091627) (lf 138554572243056) (lf 123705863938193)) (node (lf 133603213631667) (lf 8389615707) (lf 133603213631667) (lf 133603213631667)) (node (lf 869298094524989600) (lf 3309923) (lf 869298094524989600) (lf 869298094524989600))) (node (node (lf 1269787) (lf 123160135155868) (lf 136352327729216) (lf 1269787)) (node (lf 3825541159) (lf 62129722499121) (lf 3825541159) (lf 3825541159)) (node (lf 35737953558581) (lf 139104597410012) (lf 35737953558581) (lf 35737953558581)) (node (lf 4058707078566841499718) (lf 131951059927056) (lf 4058707078566841499718) (lf 4058707078566841499718))) (node (node (lf 1302559) (lf 4722803383716452892704) (lf 131955220676686) (lf 1302559)) (node (lf 11879686315) (lf 68727597867123) (lf 11879686315) (lf 11879686315)) (node (lf 35738222026805) (lf 8658067521) (lf 35738222026805) (lf 35738222026805)) (node (lf 132506252353681) (lf 126454307012636) (lf 132506252353681) (lf 132506252353681))))) (node (node (node (node (lf 2617434119) (lf 1761367) (lf 119857371365406) (lf 2617434119)) (node (lf 423355959239426062) (lf 123709823778976) (lf 123159664394326) (lf 423355959239426062)) (node (lf 26941189349391) (lf 139104933028021) (lf 26941189349391) (lf 26941189349391)) (node (lf 35738221977629) (lf 8657969217) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 43432789794823) (lf 53332287234073) (lf 119858981978166) (lf 43432789794823)) (node (lf 53330676293663) (lf 136905372803241) (lf 136354475212896) (lf 53330676293663)) (node (lf 91882494582086001678942224) (lf 4722911483303528562776) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1532087) (lf 3178821) (lf 1532087) (lf 1532087))) (node (node (lf 30238650327059) (lf 53332555817045) (lf 133053390143546) (lf 30238650327059)) (node (lf 160532187676712) (lf 7584211047) (lf 160532187676712) (lf 160532187676712)) (node (lf 16443187381) (lf 8255266907) (lf 16443187381) (lf 16443187381)) (node (lf 5973286983) (lf 3219847) (lf 5973286983) (lf 5973286983))) (node (node (lf 50029859659795) (lf 6510338079) (lf 1835104) (lf 50029859659795)) (node (lf 8560118009301034123400) (lf 132506990739632) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 66524816023605) (lf 1056887) (lf 66524816023605) (lf 66524816023605)) (node (lf 13960339598) (lf 1245208) (lf 13960339598) (lf 13960339598)))) (node (node (node (lf 1812062219) (lf 4353854988144777773078) (lf 131951999451166) (lf 1812062219)) (node (lf 87421577519247) (lf 1892455) (lf 138552827412566) (lf 87421577519247)) (node (lf 495421800352890894) (lf 8121147495) (lf 495421800352890894) (lf 495421800352890894)) (node (lf 68723839311901) (lf 3293443) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 113811198828687) (lf 136903762043033) (lf 131953610063926) (lf 113811198828687)) (node (lf 35736342700049) (lf 4501501009324950700106) (lf 133056342933606) (lf 35736342700049)) (node (lf 132504104607917) (lf 136905641238713) (lf 132504104607917) (lf 132504104607917)) (node (lf 1499295) (lf 3342661) (lf 1499295) (lf 1499295))) (node (node (lf 47832447049751) (lf 68725987057749) (lf 113262583201856) (lf 47832447049751)) (node (lf 56628540203047) (lf 7449960527) (lf 56628540203047) (lf 56628540203047)) (node (lf 65424767508519) (lf 4722929499901061333084) (lf 65424767508519) (lf 65424767508519)) (node (lf 50033081278475) (lf 105562780467216) (lf 50033081278475) (lf 50033081278475))) (node (node (lf 120407194837147) (lf 6376054863) (lf 1982578) (lf 120407194837147)) (node (lf 10994736874783114616842) (lf 64329148424243) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 136902151184553) (lf 1007711) (lf 136902151184553) (lf 136902151184553)) (node (lf 53331750412361) (lf 138548666662936) (lf 53331750412361) (lf 53331750412361)))) (node (node (node (lf 10470162573) (lf 14497276054) (lf 1425454) (lf 10470162573)) (node (lf 18144022470673) (lf 15571148966) (lf 131956025983066) (lf 18144022470673)) (node (lf 35737416622125) (lf 7986896983) (lf 35737416622125) (lf 35737416622125)) (node (lf 139101174472885) (lf 3195173) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 114909770817673) (lf 4501428942933745877018) (lf 105565599039546) (lf 114909770817673)) (node (lf 123708011454623) (lf 1925290) (lf 136355146301546) (lf 123708011454623)) (node (lf 1466419) (lf 136904768684216) (lf 1466419) (lf 1466419)) (node (lf 576496490458316832) (lf 3244369) (lf 576496490458316832) (lf 576496490458316832))) (node (node (lf 100066162573463) (lf 139103053766813) (lf 128655746220096) (lf 100066162573463)) (node (lf 100067236446375) (lf 7449731119) (lf 100067236446375) (lf 100067236446375)) (node (lf 12282388647) (lf 139104664527069) (lf 12282388647) (lf 12282388647)) (node (lf 6241787981) (lf 123154966773776) (lf 6241787981) (lf 6241787981))) (node (node (lf 51131384569883) (lf 53332555800657) (lf 123159127523406) (lf 51131384569883)) (node (lf 3288703019) (lf 16376553650) (lf 3288703019) (lf 3288703019)) (node (lf 549472143847800858) (lf 8658067577) (lf 549472143847800858) (lf 549472143847800858)) (node (lf 132506252353743) (lf 1277980) (lf 132506252353743) (lf 132506252353743)))) (node (node (node (lf 43432789811215) (lf 53332287348809) (lf 102266795671606) (lf 43432789811215)) (node (lf 35736342749209) (lf 66528037642343) (lf 126458870415456) (lf 35736342749209)) (node (lf 35737416605713) (lf 7986667575) (lf 35737416605713) (lf 35737416605713)) (node (lf 1581243) (lf 3162407) (lf 1581243) (lf 1581243))) (node (node (lf 17044108140563) (lf 14765744282) (lf 123157785346106) (lf 17044108140563)) (node (lf 123708011454621) (lf 139104396091565) (lf 136355683172466) (lf 123708011454621)) (node (lf 102266796671155) (lf 8389615675) (lf 102266796671155) (lf 102266796671155)) (node (lf 178126521466952) (lf 3309929) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 32437673631771) (lf 138553499295900) (lf 138551351017536) (lf 32437673631771)) (node (lf 3825606697) (lf 70926084153393) (lf 3825606697) (lf 3825606697)) (node (lf 35737953558569) (lf 139104597409980) (lf 35737953558569) (lf 35737953558569)) (node (lf 4058707078566841466894) (lf 136349106503696) (lf 4058707078566841466894) (lf 4058707078566841466894))) (node (node (lf 18144022454295) (lf 123709890961617) (lf 133054732320846) (lf 18144022454295)) (node (lf 15906218155) (lf 66528306159669) (lf 15906218155) (lf 15906218155)) (node (lf 35738222026797) (lf 8658034801) (lf 35738222026797) (lf 35738222026797)) (node (lf 63228026200147) (lf 102265185058846) (lf 63228026200147) (lf 63228026200147))))))
set_option maxRecDepth 65536 in
private def p2577733 : Prog := (q (q (q (q (q (q (q (q (q (w 0x106625682cb0831 0x106416382d50839 0x131603680828833 0x9f2263c06d087d) (w 0x542264c0a704ce 0x38415544cb82c6 0x133e0678108899b 0x1312268c11d0375)) (q (w 0x134e13180a7009e 0x13561a383490879 0x122618783110911 0x135e16282cd0959) (w 0x1224258831b0919 0x136603680848913 0x3b408544db814e 0x29c05183d689bb))) (q (q (w 0x137e0a3830a87af 0x6da270c29f0659 0xdec05384e38306 0x139e18082f689cb) (w 0x112a274c2bd0565 0x118a275c43d067a 0x5d2131c46704c6 0xc7c21a44ed826e)) (q (w 0x114c0b184a689df 0xe9c0df44f18852 0x31c1c9839c89e7 0x1174186845a8727) (w 0x116e1bb8412873b 0x13d61bd8377094d 0x125214cc2a50531 0xa9626a84430696)))) (q (q (q (w 0x125623482c708d9 0x135620782c50819 0x13de201827108c5 0x105620a82d7089d) (w 0x13e616682c70969 0x107625a82d10839 0x107416582c50835 0x107607681768837)) (q (w 0x138227dc13902e9 0x6140bb436b86d6 0x13f61e2838a89c3 0x13fe0638001072a) (w 0xe2e1c6838b0001 0x5ca15dc2bb06a9 0x33c087438d8272 0x140e067810c8a03))) (q (q (w 0xad2282c1630375 0x4e40a842b5857a 0x119c132846082a3 0xdae1b9836a8a0f) (w 0xaa21b9c03d02a9 0xaa617282e901c6 0x42a284c0b5050d 0x33c149450b8042)) (q (w 0x90c04781e88a1b 0xbe01781e8811f 0x35a287c1f703c5 0x144614d829501c2) (w 0x11c40b2836b08d2 0x86c115842307ce 0x86410a805500a2 0x118c017850f08da))))) (q (q (q (q (w 0xe9a017c46504d2 0xdae0df800109fa 0xe9e232826b08c1 0x9be231826f08c1) (w 0x902017c08f005d 0x114041408f84aa 0x4f417c44fd84e2 0x144e1868374827b)) (q (w 0x72e0e581cf06d5 0x6da0e7c05f09f9 0x7c04244fd8706 0x145e02f80828a2b) (w 0x146619e824b0471 0x74c1c883a50769 0xac0f341d38002 0xed602780828057))) (q (q (w 0x9f2069c0d30531 0xebc0df429983de 0x146e19f8374875f 0x5ca0eec1c103b9) (w 0x704106451d8306 0xeae1d581be8a3f 0x133614a84cd0535 0x85410c80530465)) (q (w 0xeb61d681be8467 0xbcc17c81450615 0x148e02781528a43 0x1312264c3890991) (w 0x98428c44c584da 0x136e13384da8a33 0x20a28ac2730a29 0xc7c1ba452584ce)))) (q (q (q (w 0xe3e1c780008a4f 0x31a000c3910001 0xe5c0634391872a 0xe5e1cc80c6872b) (w 0x6fa063c39b018d 0xf0416c41bf8752 0xe661e283b085b3 0xe521cdc3c5073d)) (q (w 0xf1c0df4395878e 0xe5e1e18396837f 0xe3a1cfc3c30755 0xeec1d6438f8776) (w 0x61d280008753 0xed21d2c3130995 0x29428a43ab84e2 0xb340e681dc875b))) (q (q (w 0xec6166837483bb 0x6e21dac34706e9 0xb3c1da43bb8306 0x2360468240876b) (w 0xf0602680490001 0x21a0c6c18d0725 0xd241ba4393809e 0x72e10181ca8787)) (q (w 0x8da101c2c906e9 0x3fc16143c580c6 0x147a161c2b3056e 0x640f443c78402) (w 0x14560c184fc8997 0xece00083b30385 0x147e030824d046d 0xd741b181490611)))))) (q (q (q (q (q (w 0xc2602882168293 0xc1609d830505e9 0x85a294c0a7036d 0x7c413e405380a6) (w 0xc9619283528a57 0x3be1cb83a101dd 0x13221cbc1f104f5 0x17c0bb43a18436)) (q (w 0x14be15182948a5b 0xf1a0e5c1ff0395 0xf429241ff862a 0x14c615f835e878f) (w 0x3ca299c2010419 0xe541d1453581fe 0xd041d84127824e 0x83400481c2872b))) (q (q (w 0x13c2624009841e 0x83618082f28387 0x83a1d1c2450479 0x38c15543b18402) (w 0x10b4167842481c7 0xaee19d82ba8557 0x6da19dc11d0371 0xe420b3c1670312)) (q (w 0x31a29bc1170232 0x90a08bc1170232 0x46c1dd407380e6 0x74e00981d28233) (w 0x8e21d8c3170761 0x99c2334539839a 0x51409f42678806 0x13fa09fc2f905e6)))) (q (q (q (w 0x14d415940f981f2 0x2441334145856e 0x98e10c82628123 0x98a133c1a50899) (w 0x7a428340918122 0xa2c14940918122 0xa4e134846484c7 0xf2227fc3790a35)) (q (w 0xf4a010c0210052 0x860108405003a 0x21a283c3850a55 0x2941e7451b8052) (w 0x12121e7c4530802 0x1472295c427063e 0x137c17a451d867e 0x3c607882b689bf))) (q (q (w 0xf1217bc2fb05ed 0x8408543c58696 0xa4618a82908a6b 0x3ce06a81a701e5) (w 0x130a016c02d03c9 0x13d627a84a90702 0x14ee0fb81fd0041 0xf5c1e480b30811)) (q (w 0x10bc0f884248167 0xf5e16884dc8793 0x24226ec1a10845 0x154231402f805e) (w 0x2ce05983ce8a7b 0xaea1ddc37d0775 0x9a41d842bb86f2 0x77613581dc8763))))) (q (q (q (q (w 0x13621e7c26d0a3d 0x9ac0ff44d984da 0x147e18b853283ff 0xe4a0b3c37702cd) (w 0x994283427184e2 0xe5e1c283968727 0xd3a283c3770a25 0xe14101434f86f2)) (q (w 0xe161be83528407 0x8d2289c2690475 0x98413d423584d2 0x3ce079815a84c3) (w 0xf3a0adc38104f9 0x9a428f433d867a 0xe5e1328396879f 0x141a08cc37d0231))) (q (q (w 0x99410145078672 0xed613583b48407 0x13421cac3150729 0xc2c17a44d1870e) (w 0xc2e0c7838485eb 0x144a055c0ab07e9 0x14f410c45138402 0xec4243451f88c6)) (q (w 0xaea243c4a50922 0xbdc1a942bb831e 0xccc1ac82e685ef 0x16c01b800c86a7) (w 0xbac28880d901ce 0xa9c0de81a1066e 0x32a006c1a30266 0xb9c1838037857e)))) (q (q (q (w 0xd400b405b8666 0xba41b1810300f6 0x32c0a282bf01ea 0xc742864017860e) (w 0x108c23782d10516 0x105c235846905e6 0xa8c00b835f057a 0x67c0d0805b053a)) (q (w 0x5e00681a3037a 0xd61af82e30665 0x16e16a82d10955 0x32a01ac035002d) (w 0x4bc0068035060e 0x68c20b400d802e 0x65c0cd80ca802f 0xb441584035801a))) (q (q (w 0x13ea03dc34901da 0xa9c1a940d9868a 0x3600680350266 0x340b5816f006d) (w 0x39e0cf8438806b 0x340b5816f0195 0xb9c19785308207 0x40c0cd812f001a)) (q (w 0xd04221400d806a 0xc640a94035868a 0xc640a841038272 0x18603083f2825f) (w 0x5460e0827303c1 0x5860b0809f036d 0x10fa0b5c02908ed 0xb4423d416f89b2))))))) (q (q (q (q (q (q (w 0x93c1d4419785ae 0x6260c4818c8337 0x636128824f075d 0x66a14cc2250531) (w 0x3ac084419b84a2 0x42c00180d081d7 0xe1c8839b0212 0xeea068c0690715)) (q (w 0x8c419a42a7822a 0x60c1be81b68563 0xb8e0fe82e8857f 0xaba173c1f90511) (w 0x58c15f42af839a 0xcbe025838a860f 0x5d2199c3830a09 0x4741dd4335868a))) (q (q (w 0x1ee0e6807a866f 0x206087808102a9 0xcba068c06501a1 0xe242944155808e) (w 0xa3417f82f0865f 0xba2063c3bd018e 0x92c17b428d857a 0xcfc03684ed067e)) (q (w 0x6fc1dc822885e3 0x8a6186848a837f 0x12aa17bc02909b1 0x12fa17fc4d709f2) (w 0x10d21a9c311062e 0xc7c291435f8756 0xb5c16a84788737 0xee610482368753)))) (q (q (q (w 0xf6a1dec2d50a05 0x20a245c3dd057a 0x9821dcc2790772 0xd2c1dc42618496) (w 0xcfc24e43b980da 0x5dc08384d8894b 0xd2c03681830776 0x135e06e8108820f)) (q (w 0x92413d81d50471 0x6260c4818c83ab 0x12920c6c06d083d 0xc3423f44a58696) (w 0xd4c114848c89db 0x8e40e582368453 0x10940b184808397 0xd4e277848e8473))) (q (q (w 0x8da1fac09b07e9 0x1fe10083b100fe 0xd1c03581d10475 0x3f607e80ca83a3) (w 0x8de18c83150855 0x10e4246c34908d5 0x126c1898426891f 0x111407684b489df)) (q (w 0x10ec01483fe896b 0x13ee18a84aa89f3 0x101a252c4a509d5 0x1302275c3ff0696) (w 0x111a281c345067e 0x140e281844b0672 0x111a282c3ab0811 0x1262223c3430696))))) (q (q (q (q (w 0x111e223843d068a 0x12661f5834b07c9 0x1212286c3470a71 0x6f2242c49b0622) (w 0x11d205dc0bb025a 0x4b628d843b098a 0x127205dc1990175 0x12ba0ccc44b00da)) (q (w 0x12fa257c30d061e 0x12be25784b1062a 0x12b2276c4ed0901 0xc5423f44ad862a) (w 0x16c1ba447f88f2 0xfa60f883e88a47 0x2e60c880b90379 0xa620c8c26d03a1))) (q (q (w 0xe0419541d184ca 0xa66139851a84cb 0x72a03fc26900fd 0xc3406341cb8686) (w 0x7461c081d0818f 0x1fa134c26b0a19 0x9ac0e5407f8686 0x9ae1bd82f08397)) (q (w 0x145a07fc0ff0195 0x18c2494095812a 0xb3425942f187fa 0xb4c23b43fd8972) (w 0xb34220450d893e 0x741ed45178886 0x14a61c9843a8a37 0x105a298c03d0531)))) (q (q (q (w 0xb3c23c45238a46 0xc601881e888f3 0x14ce22282c70881 0x14e625182c7093d) (w 0x9a2294c529087d 0x94c11e406380c6 0x12ec16384b08a7b 0x10dc05883e48a7f)) (q (w 0xdd419184d08a83 0x150e0d0844c8647 0x10e42a2c34b08c9 0x15260d784028a8f) (w 0x8f21fac3f50801 0xd2c228440184ae 0x29c1f8454b886e 0x102a056c3f5015a))) (q (q (w 0x152a1fac455014e 0xcdc261454d814e 0x11a4166846a8a9f 0x148e24485228aa3) (w 0x92c17e81830709 0x15560d684168aa7 0x11ea23cc4790955 0x11e623c82cd05a6)) (q (w 0x148a23dc05b0aa9 0x9d411981a7091e 0x69c0a24523835a 0x13aa291c1ad0a46) (w 0x7ec0f344eb8a9a 0x155e0d681448a9b 0x9ce201827308c1 0x9b6201826d08c9)))))) (q (q (q (q (q (w 0x9ce0d781e304e5 0x8522acc22b0429 0x13dc139809104fe 0x9b60d7826d047a) (w 0x11c2139c0570431 0x9b4139455b8456 0x13dc10a8091045a 0x864045823e84e7)) (q (w 0xe9c048828704e6 0x63c05484fc8117 0x8fe1368422831f 0x94c239818f07ed) (w 0x9cc133809104aa 0x156c11683e702ca 0x22c11f83a70122 0x641eb408b842a))) (q (q (w 0x22e045826e82cb 0xbe139802f0431 0xc2a045c1e30115 0xaec133418f86de) (w 0x118c01783a6847f 0x9fc11e402f8526 0xbc0458091042a 0xa4e2ac809084ff)) (q (w 0xfda13fc27f04dd 0x9cc239846b047e 0x11b412a8253048a 0x244017827f03ee) (w 0x8f4017423f8116 0x9b409f423f847e 0xfdc17e818e84db 0x9b4238847308de)))) (q (q (q (w 0x2441d38255048a 0x9ba0c7c27304ce 0xe9a0c7c18f0526 0x9cc0d5818f047a) (w 0x7dc161823e831f 0x22e0458091031e 0xba0c7c22d0611 0xbe048808b0a7a)) (q (w 0xc4c1da408b86ea 0x8fe0b184e48123 0x9b625080a708ad 0x9be20380a708a1) (w 0x130a136c26d0819 0x9ce1dd84350666 0x9e213fc02f09fd 0x27c2264293805e))) (q (q (w 0x109c0b184e28613 0x10c262430b86fa 0xa9e15382e886df 0xba622782cf08ad) (w 0xbc13c8325065d 0x9be137849084f3 0x125a13dc02f04f5 0x1022192c47503e2)) (q (w 0x10d2197c49105ee 0xbdc20b4375863a 0xfec04c8408874f 0x1282056c0ad08a6) (w 0x20a206c477059e 0xe042384083805e 0x25c1e844a188ce 0x138e0218082812f))))) (q (q (q (q (w 0x8b401e809507cd 0x9741fb82150432 0xbc103851f0806 0x14842ac825a812b) (w 0xc0412c823284b7 0x4fc179809504b6 0x33c1e5409582e2 0xbc042417187b2)) (q (w 0x2e2119c05d010b 0xa404240b982da 0xf2e021829884bb 0x13de25380a70821) (w 0x24427fc2b308d5 0x4f4211844d0706 0xd5c180819f08e2 0x118421c825b05e6))) (q (q (w 0x12fa048c09508ca 0x10ca04ac3130632 0x25604a8431061a 0x96e24082cf096d) (w 0xc0624182cf0971 0x9f2043c02f010d 0xbc044427d805e 0x84601782108113)) (q (w 0x83a109c02f0425 0xbc11d420f805e 0x77e01781de8477 0x141a0f0c02f03c1) (w 0xbc2934431805e 0x260178008897f 0xe521e2c02f0789 0xbc0ad4395805e)))) (q (q (q (w 0xf0e01783c282b7 0x7521dcc02f0771 0xbc09641d5805e 0x141e0178522825b) (w 0x1132017c02f0645 0x4fa191c47306fa 0xc8c0cf85238342 0x7040f04527841a)) (q (w 0x149e293846e83c3 0x9542aec0750485 0x6940cf855f847a 0x11041eb84aa8ac3) (w 0xb8617082b287af 0xffc100824d0789 0x3420383f10826 0xfe40e783ea849b))) (q (q (w 0x2fc0618527049a 0x73e2b08093016e 0x93404184c500c1 0x2dc05f85270ac2) (w 0x73c21e40618126 0xcf41f741cf8ac2 0x804030804507c6 0x2fc05b824d039e)) (q (w 0x158400685270186 0x18610a8462808b 0x8ac23140b7808a 0x8d2022c045016e) (w 0x11205bc201039a 0x6c420b4045833e 0x6c60d48416817f 0x73e1118227075d)))))))) (q (q (q (q (q (q (q (w 0x77a111c33b0aa9 0xfc00042278052 0x81401d836a8003 0x1c06e80f88077) (w 0x4340858039002a 0x6e40a18087010a 0xbc13e40078376 0xe26b8002805f)) (q (w 0x22a01cc2cb0115 0xa4044403f85ae 0x3e6164808a81bb 0xa6a044c04f0111) (w 0x7ac0ad40d581aa 0x11341c484668217 0x11341c3846c8287 0x8140fb8142840b))) (q (q (w 0x70c210423583c6 0x93609c839a8387 0xcee23883830899 0xaba19ec53d0285) (w 0xabe145836906ca 0x36211ac23508c1 0x7fc23441818302 0x8d4231852f08ca)) (q (w 0xcec115846f0436 0x50c191853d0286 0xdae293833a83ff 0x7fe10281ff05da) (w 0x2d612c80b50509 0xdac10081ff00c1 0x236129808c86d7 0xdac191853d08c9)))) (q (q (q (w 0x6ac220436b8286 0x2d40e6823b05e2 0x149c29782b9055e 0x7fc102836b0286) (w 0x11ac23283650646 0x14f41918205057a 0x13fa05ac1430646 0x184046846503ba)) (q (w 0xa0c14281eb08d2 0x11940ee8060811b 0x13a40f5846b08d2 0x2d4046825305ca) (w 0xc8c0ff82050286 0xa2c27f408d852a 0x11a403081c10522 0x2d404682a3053a))) (q (q (w 0xda40ff82050a4e 0xd9405b408d8676 0x1194122833b0a4e 0x77429783d8816b) (w 0x7f4201801f07aa 0x7fc05a828303d6 0x2d6102833b011a 0x2de1ed848b0565)) (q (w 0xa0c0fe8403003e 0xb6c05b41dd85b6 0x4ac146846a816f 0xa400f8417016e) (w 0x2d40ee84030502 0x81404681ff0646 0x100c00f83d0816b 0x7fc05a828903fa))))) (q (q (q (q (w 0x1840a1808d040a 0x7e191833d03fe 0x8f419182530285 0x13fc15e846a816b) (w 0x1840a88468816f 0x100c05b81cd0a5e 0x2340ff832306d2 0x1194102833b003e)) (q (w 0x22c00fc235016a 0x2d61198242811b 0x113a095c3450115 0xde424141438472) (w 0x77619c808a82a3 0x7a0ffc16309f9 0xb542674205833e 0x8d622d84108467))) (q (q (w 0x87610e821f075d 0xd52046c1b30119 0x7a11cc183067e 0x58c21b423b834a) (w 0xc4404542818892 0x125c03684448507 0x4041ad82c08517 0xa4618c808a8203)) (q (w 0xb2151c4cb09b1 0x1004223402d83f6 0xb0600e8006855f 0x1242172c34308c9) (w 0xdec20942f18696 0xcee0fc84608647 0x11b219ec1e308c1 0xdfc238434b8a5e)))) (q (q (q (w 0x54423e435588da 0xd6e1bb848082a3 0x11bc1a0c34108d5 0x43408e84b486d7) (w 0x5b40de410d821e 0xd1c232437f8262 0x11400f434788d6 0x306060837e808b)) (q (w 0x1422113c2d7044d 0xe04283437f84b2 0xe0e16a85008703 0x88a108c3170421) (w 0xe2413c4223870e 0xae0fc802a84f3 0x6e60d9801f0371 0x8e21c0c3210701))) (q (q (w 0x4fc1b5423986fa 0xf841bb83de86d7 0x11241bb844a86fb 0x90c03c823c870f) (w 0x9f424340798aba 0xe6e2a0843e8713 0x10ea1d7c3130115 0xf16202847500da)) (q (w 0x12ca191c3230811 0x13dc22e437586ea 0xa06140841e87ab 0x10bc22c81630975) (w 0x5be0b7849087b3 0x10221edc03d0259 0x92c241416b82d6 0xb4c258424b88ea)))))) (q (q (q (q (q (w 0x3fc15b43df8902 0x4e426040ff8566 0xf8e0bb81790306 0x11ba157c2af0a05) (w 0x8341f5c439068a 0x11cc19f843887e3 0x11121f8c3f107f3 0xc0c17943ff83e2)) (q (w 0xbc41cd40ff81fe 0xc0e2a584990162 0x5cc00a80f701dd 0x8c417340f782ea) (w 0x5a60b482b082e7 0x25e201809707ed 0x5d61fb80990899 0xa0a0c6c18d084d))) (q (q (w 0x7c2318471068e 0x14dc07583908507 0x82075c15d02be 0x1442010c01903d2) (w 0x2a41fd415f8352 0xb9e28284288563 0xfee22680a307a1 0xb02085c2210215)) (q (w 0x41c249411b8236 0xbc421f42c18816 0x10060d383ea85e3 0x8f41a4835709fd) (w 0x151c21c852105e6 0xd260d383f10802 0xfda200c0930511 0x10162a180998132)))) (q (q (q (w 0xeec13d82dd0471 0xb7618984708473 0xc4e18e84690a5e 0x11cc23683370899) (w 0x9861bd8260866f 0x582000c001039d 0xa120b0c1b3003e 0xddc19341b384aa)) (q (w 0x60c20e41cf85fa 0x964142432780ba 0x88e0c18222880f 0x1046123824909e5) (w 0x11ba17cc2f908dd 0x39c00f426b84d6 0x107623580ed01cf 0x1086239837708e1))) (q (q (w 0xf721adc35b0905 0x11b21eec3e106f2 0x103a223c47306f2 0x12ca1bcc41306f2) (w 0x10d2207c49f06f6 0x7c0d0842906f6 0x116600684a08827 0x6840cf813f0281)) (q (w 0x148c00f4141803e 0x43e1b4810e88b7 0xa2210bc22f042d 0x7c02281bd0662) (w 0xa40f2835a808b 0x14ec1758045046a 0x7e40f340458032 0xa400e815107ba))))) (q (q (q (q (w 0x116022801906f2 0x54621f837b0895 0xd9c1b2808102f1 0x67c0a8813906d2) (w 0xc8c20e801f08de 0x116c20980cf0476 0x14bc207801f033e 0xda4280408189ea)) (q (w 0x6942118021083a 0x10aa010c01f0342 0x149c2978441071a 0x107400f81a106ca) (w 0x1084010820502f6 0xa1c08082e28043 0x840fe801f018a 0x107408740218102))) (q (q (w 0x40626e801e818b 0x31408080cf08d1 0x69402284210a5e 0x86040801f0042) (w 0x694205801d07ad 0x7c2978021022a 0x6842978171033e 0x7600f8021026a)) (q (w 0x7c00e80cf09b9 0x8408a83690212 0xddc25b401d883a 0xda428540458972) (w 0x4d41be841d022a 0x31600e801f0042 0xd6c0fb816503c9 0x1141028387018a)))) (q (q (q (w 0x2040108115003a 0x862878460803b 0x72022c1fb03c5 0x84040c01f08b2) (w 0xda41b38262818b 0x5460d28402821f 0x100a01bc0370039 0x8f421c846505ee)) (q (w 0x67c0de81a50126 0x31400f8361028e 0x18c21c4147803a 0x11ac23283f7033e) (w 0x964031c0c5003e 0x740a3824504a6 0x14d201bc0370102 0x3140ec841d06d2))) (q (q (w 0xdc09a8115034a 0x4d41714037803e 0x25c17b4115803e 0x94c12c840308ca) (w 0x7400f81a506c6 0x20401b8115018a 0x14b40a8403781ce 0xfdc21c801f06ca)) (q (w 0xdc0bd8193033a 0xde00f801d083a 0x204122825300c5 0x18e00f801d033a) (w 0x11ac232807b0871 0x64c062835d0572 0x1ee031801f003a 0x340d0813f0291))))))) (q (q (q (q (q (q (w 0x64c03d8359003e 0x8f4031801f003a 0xf2c1f3400d80c6 0xf9c04e83ca803b) (w 0x39417581fd07a2 0x7c09981bd02da 0x30c049801c80c7 0xdc0068063003e)) (q (w 0x100c08080c50102 0xb7c087400d8476 0x11ac23480cf0466 0x404006841d08da) (w 0x41400f81a10a22 0x74273846e803b 0x111c00683550282 0x67c0a2400d801a))) (q (q (w 0x360068105003e 0x5a00ec1050061 0x22c006c01f001a 0xde00683b4803f) (w 0x182031c0990805 0x113203dc207045a 0x81c030406380c6 0x11d4083843a8103)) (q (w 0x3e2045c25d0906 0x60c06c4097801a 0x4e40ae80f68133 0xb5c2aa409d81be) (w 0x31600682908187 0x1182072c00d0255 0x772073c4030052 0x31421240f7801a)))) (q (q (q (w 0xfe006803e81f3 0x11ba080c00d075d 0x340dd410f8276 0x4ae006827c822b) (w 0xcaa099c00d0525 0x34196413b801a 0x51e00683288283 0x9ea0a4c00d06a1)) (q (w 0x340db4165801a 0x5c6176839c82db 0x12fa09ec13d08dd 0x14842374179801a) (w 0x676179846e8327 0xe5209fc13f08dd 0x137c23741b7801a 0x77617a846e8377))) (q (q (w 0x11ba0f3c00d0785 0x8342374205860a 0x8ce00683b8841b 0x8a20eac00d03a9) (w 0xbb4257422985da 0x8ee176847e846b 0x140a129c2ed09d9 0xbb404a425985da)) (q (w 0x246048846e812b 0xf8a003c00d000d 0xbb4157427b85da 0xa4617683ea84fb) (w 0x46a07fc0ff08dd 0x3401c411b801a 0x8e600682388073 0xe22017c00d005d))))) (q (q (q (q (w 0x7a006c00d05da 0xc5400f4293861a 0xb7e1a0801e855f 0xb8e21d82cf0885) (w 0x105a175c2e5003d 0xbfc00f42d185a2 0xbce18b801e85db 0x111217ac0b107cd)) (q (w 0xae40a442ff8a52 0xc8e11b801e860b 0x144a175c31705d5 0xb4c00f40138026) (w 0xcae0af813e8653 0x7a196c313003d 0xb44235433187e2 0x1134053846686a3))) (q (q (w 0x8621acc40306ab 0xbd617a835b80a2 0x11341fb80a907cd 0x50614e814086bb) (w 0xfda0a3c163028d 0x100c04dc4670136 0x119c05283d086c3 0x2c605882b0814b)) (q (w 0xf9c05880ab08a5 0x2610080088157 0x8f2058c2c901c9 0x1d603a825584aa) (w 0xe205ec0bd0365 0xe62228441062a 0x6ce20b82d10a35 0x11aa158c4a5003d)))) (q (q (q (w 0x7a0dbc469036e 0x3f4146436384fa 0x34e0698205056a 0x32408781bb01e5) (w 0x3c409e85108193 0x38407f40f3868e 0x34c06481dc81c3 0x1334170815902ae)) (q (w 0xcac14a829b01c2 0x1ac04240c9856e 0x138c204406b804a 0xec10740d387da) (w 0x100c18483e68077 0x97400a815481c3 0x19c00283b2802b 0x20c109821f001e))) (q (q (w 0x80418b83b1010e 0x3f602783b080cf 0x155207fc21b0281 0x6c0fa4107820e) (w 0xe7c0aa83b700d6 0xaba00dc2470822 0xc54131410f859a 0x55e16481de8283)) (q (w 0x7a0acc47b003d 0x8dc09f41bb846a 0x77e17282ae83bb 0x54a0fac1ad06e9) (w 0x4ee0b1813b05de 0x7a100c3fd003d 0x4407742058912 0x3be0d684188023)))))) (q (q (q (q (q (w 0x11b2050c0a102a1 0x2fa0a8c4610592 0xda109c46105ae 0x44414d421f863e) (w 0x3d60a280f48223 0x3d211bc3730431 0x8423641118222 0x98e0d38110848f)) (q (w 0x446131815f0221 0x86410a822d00ad 0x6de08881b682bf 0xb5427480f708e5) (w 0x99a07bc417062a 0xb540738109023a 0x105c0678383082e 0xe0a07bc0f708da))) (q (q (w 0x6dc07b81098996 0x44423480e90846 0x3de07a81a7082e 0x3d40ec81ab01cd) (w 0x4f42118383082e 0x11a420b80f701ea 0x4220dbc0e90222 0x3d409e842301d2)) (q (w 0x105c088846901ee 0x7a07ac1b708c2 0x44c0f440f78a8e 0xca4084c46101ea) (w 0x11c2089c11108d2 0xc6c18784630ab2 0x3c41a341b788d2 0x31409f42638a8e)))) (q (q (q (w 0x98c0d681a90846 0x11a408482d301ea 0x1d41ac42638222 0x1d60d481a30486) (w 0x772133c1a901e9 0x44e089828d835a 0xabe08880f504ce 0x119c23683a3072d)) (q (w 0x123c1fc855f09d2 0x3d403a8267055e 0x67203ac2630212 0xa4424782b306ae) (w 0x8f4037825f003e 0x424169819d8486 0x1d4039828d08d2 0x9d408880f504c6))) (q (q (w 0x11cc1fc84e084bf 0x1bc23383f70a7a 0x10e4121825f00ba 0x3a4131807500e6) (w 0x5dc0c283f680eb 0xfe4121805d00de 0x10e4074853d08e6 0x1cc146819d00e6)) (q (w 0x11a408482d301ea 0x95c2ae40e98222 0x3a60748177847a 0x446088811301e9) (w 0x6a408880e907f1 0xb4c0f040e981ea 0x446129801e81eb 0x72a089c23b003d))))) (q (q (q (q (w 0x20c2c085004e 0x21c0b280410492 0x1552000c1f100d6 0x4740034041822e) (w 0x612035c029000f 0x6e04180850036 0x6a08bc38b0821 0x6e0f681ef03e2)) (q (w 0x7a050c0a107cd 0x284233418585ba 0x2860d281a102be 0x504235419d80f6) (w 0x6840cf813f028a 0xa5c234829f019e 0x11b420b80d70596 0x6f409a812901c6))) (q (q (w 0x11c40d080cb032a 0x18402c80bb045e 0xcd202cc219040e 0x4fc09c846500da) (w 0x2e40bd843900f2 0x100c02c81310182 0x68421180a10342 0xb2c07240598126)) (q (w 0x67402c836080c3 0x1e6052840280b3 0x1e2050c1010845 0x1660d2819d00b2) (w 0xbc203cc3f5093d 0x1641ac40a589d6 0xf9c11680bc8173 0x100c051809f07a2)))) (q (q (q (w 0x18c05c8059089a 0x23c1ae409f80b2 0x14602c821900a2 0xfdc2118181027d) (w 0x1bc0d7844d0872 0x14602c805100ba 0x16423382f50899 0x27e04f80510173)) (q (w 0xf440c780af07cd 0x2be05c8059089a 0x2460498091050d 0x10c41fb837f08e5) (w 0x113423882130152 0x164200822b0122 0xae015818f07ce 0x11b416481af0141))) (q (q (w 0x7f410a855b0676 0x2bc05c809f0056 0x16403d80e08057 0xfec20140918056) (w 0xac0488358813f 0xb420b402b80b2 0x28611683588123 0x7a054c05901c1)) (q (w 0x28404040af82e2 0x15409f408180b2 0xac02882e50432 0x95c23940518152) (w 0xe6c037833f0482 0x2a402883030156 0xd6c015c02b00b2 0xd6403d802a80a3))))))))) (q (q (q (q (q (q (q (q (w 0x382015c05900a2 0xac0d580590102 0x1e16580068057 0x7a028c311003d) (w 0x4ec1074055854a 0x3c0eb803a80b3 0x21c09981c5000a 0x3424882110106)) (q (w 0xf1404540058762 0x1f420b841505ae 0x241cc8410801b 0x4cc09583cf038a) (w 0x3e11184a28013 0x124201dc08d08a5 0x74c042406f898e 0x27203dc1d50a26))) (q (q (w 0x13c02c4081836a 0x1d603a82b680b3 0x872043c533003d 0x2403381d50782) (w 0x12da04ec1910117 0x10b2050c4b1059a 0x36421140a9859a 0x4c26c40ab8306)) (q (w 0x10a420f818d0116 0x1ba009c2e5062e 0x4c02783ab00ce 0xb1c215401388c6) (w 0xb4c2154067885e 0x2e60bc84628117 0x12a205dc1ad074d 0x3062538429060e)))) (q (q (q (w 0x32e18981ad0845 0xa4042806d0871 0x154065c0cb082e 0xac206bc4e900ab) (w 0x118a065c0d70196 0x2941ea802b00a2 0x862065c07d0196 0x13bc0d6841707b6)) (q (w 0x23206bc1d9090a 0x114406b84e9054a 0x35e065807d04de 0x59c213819b0081) (w 0x60c0ff827903a2 0x35c252849d0776 0x9bc21e84510936 0x10603e80cb0922))) (q (q (w 0x32e17282930891 0x32c1d381ad0129 0x130a065c0cb01ca 0x35e22e84330132) (w 0xa24122821b00fd 0x118c1fd81fd050e 0x10406580930056 0x10406480548083)) (q (w 0x118c028847080ab 0x32415280550056 0x2da020c4650082 0x102028c041059e) (w 0x1b406b40558186 0x3640c1847280ff 0x144226806d0846 0x118a028c0550872))))) (q (q (q (q (w 0x15601e804f0432 0x11aa05bc06d0106 0x14402082cf0192 0xb94088804188ca) (w 0x46c02283cc80a3 0x1440d68417086e 0x3e2028c0510546 0x4ac23340c385ca)) (q (w 0x85410d81e303d6 0x30c287828f0026 0x120a028c04100a2 0x10ec2408425060e) (w 0x65c2aa40c3889e 0x32e02084608193 0x35e22180d505a1 0x136400c854d0365))) (q (q (w 0x14427480d701aa 0xf1c23340d78196 0x38e0f181f70432 0x129c22e84d30865) (w 0x3e611082e681cb 0x136400c810b03c9 0x1f407c80fd0852 0x118c28780e500da)) (q (w 0x32c21c806d01c6 0x41c23940d781ae 0x38e06b8439089a 0x70c03680ab06bd) (w 0x73c22f40ab88c6 0xa54066829d074a 0x86c21181390536 0x10e403f80ab042a)))) (q (q (q (w 0x1441b880d701c6 0x78c0fd803080a3 0x32c03e81ad0063 0xc2028c051027e) (w 0x144232407f81aa 0x60c18282a680a3 0x3fc14a40ab85fa 0x1141fd40cb842a)) (q (w 0x106020805108c2 0xb240f8802f0aa9 0x10ec224843f088a 0x92c11c8482805f) (w 0xb24046404588fa 0x10602084cc80a3 0x125c06bc0bb0889 0x396162846a81c7))) (q (q (w 0x59207cc1190905 0x3f613282250312 0xe14150819b077d 0x45409180fd028e) (w 0x112c17e8265044a 0x112404a828f04b2 0x10ec0f98281083e 0xb6c1e684e9087e)) (q (w 0x12c1c740fd8aae 0xd14040406580ca 0x3fe21984c309ca 0x31c1c780690759) (w 0x48c0a980470096 0xf8409c8163023e 0x11e1a2828f086a 0x11c11f85570845)))))) (q (q (q (q (q (w 0x13a413980ff012a 0x11e156855701fa 0x40c16c806900c9 0x50c241801f0132) (w 0xab41478047084a 0xd142ab809505b6 0xfa023c4e901fa 0x3e41e9403f868a)) (q (w 0x13a40608047007e 0x11e2ab809501fa 0x202025c07d02ed 0xeec2728345055a) (w 0x3aa032c4330986 0x5b428e814d002a 0x60c03282d70532 0x120421984c30272))) (q (q (w 0x49c07d8148802b 0x59c1dd82bf01be 0xd1421a818305fa 0x49c06d812e80cb) (w 0xcc16d817f02fa 0x19419981ff02c6 0x12c00a8095007e 0x155c02380330872)) (q (w 0x12c061804105b6 0x12c06080410aae 0x5602085570872 0xba019c077072d) (w 0xc3404b402f8692 0x9404240478892 0xe44019852502aa 0x4540c58187024a)))) (q (q (q (w 0x11c13e83f303fe 0x1124017841f0502 0x54222843b087e 0xbe0258040804b) (w 0xfa019c54f0975 0x6b420b8033061a 0xd1404b84ba8067 0x145425e403f812a)) (q (w 0x254058803f07b2 0xbc01280150066 0x105c0d680c28067 0xcc23e825300c2) (w 0x560128015005e 0x9603e81770325 0x5600a80338082 0x1fa01fc029000d))) (q (q (w 0x42415b404780fa 0x157c226801503b2 0x157c1aa804100fa 0x105a00ac04100fa) (w 0xc3416f406181aa 0x1a032c01508e2 0x1394180406982d6 0x324155816302ee)) (q (w 0x19412d840d05c6 0x1de00a804100fa 0x8a403e83630159 0xba4057407f8056) (w 0x1de00a834100ee 0xc3421181630195 0x11c0d6841a810b 0x2561268428808f))))) (q (q (q (q (w 0x10d41a0810b0155 0x21423184f102c6 0x11c403280470872 0x25e017801500ee) (w 0x88428a80590869 0x118c0178097012a 0xdc42388439010a 0x5403b8065008e)) (q (w 0xb4168402f899a 0x9b4059807700fe 0xb6017801500fa 0xb425182c500fd) (w 0x1f4017826d014e 0x56019844d002a 0x1a016c07d00d1 0xbe03e844509f2))) (q (q (w 0x54020807d0abd 0x8c0e28116802b 0x4ac09984d9079e 0xce28b801e8047) (w 0x8d42a883410119 0x12da020c4e9002a 0x11e11a80a103ce 0x10aa02cc0150375)) (q (w 0x8d404340658152 0x1de068839080d3 0x5424a82e500b1 0x162020c04b0082) (w 0x1552025c04104b2 0x204219407f8752 0x105c15f83bb035a 0x12c422484c305aa)))) (q (q (q (w 0x2061568259002a 0xe9413d80db0021 0x5fc0be813909b2 0x6b421a833301b2) (w 0x12cc0cc82d5082e 0xab412c8015093a 0x10e4020804b0102 0xe042a9830a8023)) (q (w 0x20412c80150022 0x4621c80410096 0x4600880e9056d 0x105c15f81ad09e1) (w 0x10fc24f84a905aa 0x10400a804b0022 0x96411a80328023 0x96411a82008067))) (q (q (w 0x12e00a80410022 0x10400880470065 0xc1c0324047802a 0x12c0238159003e) (w 0x440198259046a 0x11ca008c0150082 0x143c23c403389d2 0xcc008801500b2)) (q (w 0x1060d680668067 0x54019849500b1 0xce402c40338522 0xb4c01040478066) (w 0x4400a804708d2 0x12ec29f827e8023 0x1a2010c2350892 0x58c020404b8672))))))) (q (q (q (q (q (q (w 0x11c28a84190042 0xcc00880210096 0x1152008c44d002a 0x11a2010c457021e) (w 0x11c400a801f061e 0x10621c85450067 0x10602080110049 0x105c16a8381093d)) (q (w 0xaf41544047835a 0x3bc20b81f700b6 0x11e03f8047035a 0x12e0b1808b0285) (w 0x440208047027d 0x11e2398471002a 0xafa02cc18304d5 0xf7c00681ad0096))) (q (q (w 0x11c1a68041002a 0x16424d400d8872 0x10e40238011094e 0x16e16a82c08097) (w 0x60c0b1826b084d 0x13c415f4065857e 0x105c02581ad00ca 0x10421c804700b6)) (q (w 0x143c008807d002a 0xc1c033400d801a 0x11c02d8417035a 0x3429f807d0872) (w 0x440128041002a 0x244286400d889a 0x812008c2d50a72 0x11a2012c0150056)))) (q (q (q (w 0x91a020c46105a6 0x1040ec8469058e 0x11e0e680f48083 0x3403e80a50049) (w 0x1f403c80b30022 0x4600680a7002a 0x442a380410065 0xd540064011802a)) (q (w 0x1134008807d0abe 0x118a008c52f001b 0x1bc069402585e6 0x106211812b0067) (w 0xc94145801b08f9 0x6b419784168037 0x12e23b843f00fa 0x8cc17b82770011))) (q (q (w 0x6a004c317005e 0x6b400983c903e2 0xa3c1928009082e 0x118c18b803b08c6) (w 0x4400683f1042a 0x11840f880e28013 0x4c0b5816e8027 0x4403e81ad082e)) (q (w 0x6c1b783e88027 0x108c17f8033064a 0x3403e822f0026 0x4e004821b0022) (w 0x128a00dc0230649 0xbc00d8023805a 0x12421181ad082e 0xc5c002804f009a))))) (q (q (q (q (w 0x2410d801308c6 0x41c940058022 0xbdc014844507ca 0x1ac24b400180a6) (w 0x105c23384610002 0xe842334001835a 0x27403d40018002 0x8241138475078a)) (q (w 0x13403e812b0416 0x118c18b812d0092 0xfc400085550046 0x8bc0204001851e) (w 0x403e82150436 0x940068011000a 0x35a000c00d07e2 0x88c241400583e2))) (q (q (w 0x14004c47d0876 0x3c2544005864a 0x984225400f887e 0x125a00dc43d0027) (w 0x88c24e40238176 0x2400d80230176 0x10ea002c00f000a 0x14ac028400987fe)) (q (w 0x41068004801f 0x1462002c00d0022 0x7c425e84db03b6 0xc94004804500da) (w 0x10c10b83ee8013 0x6e13084c5007a 0xfc400d835300a1 0x98425e848304c2)))) (q (q (q (w 0x83400480130846 0x724013800a8027 0x53c0df8077038e 0x60c15f816102ba) (w 0x94412780830992 0x6e4092812102ca 0x341f8832100a2 0x81c21e8183092e)) (q (w 0x125c007842700aa 0x240098475093a 0x44000820d07e2 0x10a2000c005001a) (w 0x421f8491016e 0x77c2204001800a 0x341f88112800b 0xe9a002c0050176))) (q (q (w 0x7c106848303ea 0x1421c805907e2 0x12c232800d0002 0x341f88322800b) (w 0x4fa000c0050002 0x862000c001000a 0xc9c23940058a62 0x90c0bb814508d6)) (q (w 0x1f40d684170872 0x6000800d07e2 0x15a004c1dd003d 0x2e10c8215045e) (w 0x1442007c1a30289 0x80a008c1a30342 0xb440044013863e 0x440d0846b0346)))))) (q (q (q (q (q (w 0x3c2464009801e 0xfda004c4390012 0x1b402f8465011e 0x37400b400f80ba) (w 0x5e082841a8023 0x105a00dc1050a21 0x4141a8402381e2 0x9e0828030804b)) (q (w 0x100a014c02b08c5 0x2fc015c009001a 0xbe004844c805b 0x18a018c14b027d) (w 0x382019c093080e 0xbb2019c0330462 0xee03a80350632 0xf603a80350189))) (q (q (w 0x2400a80bf09a9 0x5603a803d0076 0xd2c01e807501c9 0x7a00ac03b002a) (w 0x1d401a8015002e 0xdaa00ac0310632 0x940c2814b00ea 0x52012c02d00ea)) (q (w 0xb601283f1065a 0xd2c01680750aa1 0x56012801505b6 0xb62aa80258846) (w 0xac018c1af0049 0xac1f880388057 0xcc40154035805a 0xee00483588073)))) (q (q (q (w 0x7600e81f90679 0xac1f880090041 0x5c01c402180ea 0x134201cc02d00ea) (w 0x6e40be817f0006 0x13ec18a811d01da 0x5c00a8039095a 0x8401a802d00ea)) (q (w 0xc106802a8007 0xb400483368007 0x432001c4390006 0xa6c0f480cd0032) (w 0xc017802d002e 0x76400e400380ea 0x6601d8002802f 0x28c070817307a1))) (q (q (w 0xac0048019005e 0x9c20180030126 0x100a001c031005a 0xfc23040018002) (w 0x24226846d0806 0x940d7802d0006 0x11ac15c82b28033 0x11941228269069e)) (q (w 0x2f414282fb08e6 0x8c40b483f10066 0x38404f800d001e 0x241ac840300c6) (w 0x5400c84230126 0xc230846d0872 0x3e00a8423035e 0x6629e83f9003d))))) (q (q (q (q (w 0x108c00183590001 0x6004844d002a 0x34169852f08d1 0x3c00484030002) (w 0x108c0d7800308c2 0x6dc00c4001802a 0x118423482d30002 0x40db80f70006)) (q (w 0x11a4001846105a6 0x14bc00685488003 0x5400784230002 0xe0cf80018012) (w 0x2004c0710001 0x6c4000400d834e 0x560d58000801f 0x200cc13d0001))) (q (q (w 0x8c000401d80e6 0x607980008043 0x2d2011c21b02b5 0x9612180090136) (w 0x174201802904b9 0x17420180890486 0xaec226402b8486 0x11ac01584230342)) (q (w 0x9429e84730586 0x100c236846101ce 0x241fb823d048a 0x2c266402d8486) (w 0x440ba402f80c2 0xbc231804f0106 0x2401680610846 0x100c230824300ba)))) (q (q (q (w 0x11941a180008023 0x85401184708003 0x4c01484630016 0x108a005c1f10296) (w 0x1184233800b001a 0x2e008800108da 0x40a5815f0171 0x8e01480068027)) (q (w 0x68400c844d05e6 0x39c00580130846 0x4201815108da 0x87c23140018022) (w 0x184017846b0846 0x4423280010042 0x118a000c01508c2 0x4dc0ab81c1046e))) (q (q (w 0x6421182f9019e 0x11b4230836d0686 0x2e232800108d2 0xc74008c0190845) (w 0x2c00f4013862a 0x1184233802503e2 0x11a4009815108da 0xc226400b8002)) (q (w 0x861de811d003f 0xfc0ba825505d5 0x68400c844d0046 0x39c00580210846) (w 0x11a40a8846d08c2 0x5400784030002 0xa400284628003 0xc5c008400b88c2)))))))) (q (q (q (w 0x26c12e4011863e 0x1184121805d0012 0x1d400182828013 0x2c10380010a5e) (w 0x100c004846105ae 0x119402384688003 0x39c00580090002 0x100c03a846b08c2)) (q (w 0x142304001801e 0x1623180290806 0x174211840504b9 0x1184121802b04aa) (w 0x607380010806 0x3d4234800d0035 0x140008465039a 0x118403a846b01ce))) (q (q (w 0xdc2324001801e 0x1d42358001003a 0x6c234400588c2 0x400980110a3e) (w 0x600080bf000a 0xa42018007003d 0x260138000800b 0x16004800508d9)) (q (w 0x9c400385430845 0x14004846d0806 0x140018358800b 0x42658001002e) (w 0xf002a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2577733 : (runProg 5 (evenMask 217) (s2577733,get4 s2577733 0) p2577733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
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
  intro h95 h97 h184
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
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
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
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
  have u131 := (R Z3343 u209 209)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2577733 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z2076,Z3966,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z735,Z2476,Z4112,Z735⟩,⟨(R u82 Z1120 82),Z2992,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1503,(R u63 Z3270 63),Z1503,Z1503⟩⟩,⟨⟨Z310,Z2229,Z4035,Z310⟩,⟨Z784,(R Z2670 u50 50),Z4136,Z784⟩,⟨Z1197,Z3071,Z1197,Z1197⟩,⟨(R u127 (R u95 Z1586 95) 127),Z3521,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩⟩,⟨⟨Z517,(R (R (R Z2325 u105 105) u111 111) u125 125),Z4059,Z517⟩,⟨Z820,(R (R Z2804 u102 102) u114 114),Z4166,Z820⟩,⟨(R (R Z1287 u73 73) u81 81),(R u63 Z3135 63),(R (R Z1287 u73 73) u81 81),(R (R Z1287 u73 73) u81 81)⟩,⟨Z1763,Z3824,Z1763,Z1763⟩⟩,⟨⟨Z622,(R u63 Z2385 63),(R u97 Z4080 97),Z622⟩,⟨(R u82 Z1000 82),Z2897,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1400,(R (R Z3226 u125 125) u128 128),Z1400,Z1400⟩,⟨(R Z1984 u167 167),Z3917,(R Z1984 u167 167),(R Z1984 u167 167)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2174,Z3972,(R u1 Z103 1)⟩,⟨(R (R Z750 u31 31) u143 143),(R (R Z2486 u111 111) u128 128),Z4118,(R (R Z750 u31 31) u143 143)⟩,⟨(R (R Z1151 u31 31) u151 151),(R (R Z3015 u106 106) u114 114),(R (R Z1151 u31 31) u151 151),(R (R Z1151 u31 31) u151 151)⟩,⟨Z1513,(R u63 Z3274 63),Z1513,Z1513⟩⟩,⟨⟨Z320,Z2247,Z4041,Z320⟩,⟨Z789,(R (R Z2697 u100 100) u114 114),Z4140,Z789⟩,⟨Z1216,(R Z3093 u188 188),Z1216,Z1216⟩,⟨(R u127 (R u95 Z1594 95) 127),Z3633,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩⟩,⟨⟨Z525,Z2331,Z4063,Z525⟩,⟨(R u82 Z910 82),(R u63 Z2814 63),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u82 Z1332 82),(R u63 Z3139 63),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u34 Z1814 34),Z3897,(R u34 Z1814 34),(R u34 Z1814 34)⟩⟩,⟨⟨Z632,(R u63 Z2394 63),(R u97 Z4092 97),Z632⟩,⟨Z1023,(R (R Z2909 u119 119) u128 128),Z1023,Z1023⟩,⟨Z1430,(R u63 Z3234 63),Z1430,Z1430⟩,⟨(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119),Z3928,(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119),(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z2195 u171 171),Z3979,(R u1 Z206 1)⟩,⟨(R u95 Z767 95),(R Z2615 u179 179),Z4124,(R u95 Z767 95)⟩,⟨(R u95 Z1166 95),(R u63 Z3024 63),(R u95 Z1166 95),(R u95 Z1166 95)⟩,⟨Z1529,Z3327,Z1529,Z1529⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z2268,Z4047,(R (R Z347 u67 67) u69 69)⟩,⟨Z796,(R Z2724 u181 181),Z4156,Z796⟩,⟨Z1225,Z3117,Z1225,Z1225⟩,⟨(R u127 (R u95 Z1599 95) 127),Z3642,(R u127 (R u95 Z1599 95) 127),(R u127 (R u95 Z1599 95) 127)⟩⟩,⟨⟨Z545,Z2343,Z4069,Z545⟩,⟨(R Z941 u17 17),(R u63 Z2821 63),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R (R Z1363 u31 31) u155 155),(R Z3199 u190 190),(R (R Z1363 u31 31) u155 155),(R (R Z1363 u31 31) u155 155)⟩,⟨Z1872,(R u97 Z3905 97),Z1872,Z1872⟩⟩,⟨⟨Z654,(R u63 Z2401 63),(R u97 Z4100 97),Z654⟩,⟨Z1064,(R Z2934 u185 185),Z1064,Z1064⟩,⟨Z1447,(R u63 Z3241 63),Z1447,Z1447⟩,⟨Z2019,Z3940,Z2019,Z2019⟩⟩⟩,⟨⟨⟨Z300,(R (R (R (R Z2222 u99 99) u105 105) u111 111) u123 123),Z4028,Z300⟩,⟨Z780,(R (R (R Z2645 u99 99) u119 119) u123 123),Z4130,Z780⟩,⟨Z1187,(R u63 Z3031 63),Z1187,Z1187⟩,⟨Z1540,Z3491,Z1540,Z1540⟩⟩,⟨⟨(R u1 Z417 1),(R Z2300 u173 173),(R u97 Z4052 97),(R u1 Z417 1)⟩,⟨Z815,Z2753,Z4161,Z815⟩,⟨Z1248,(R u63 Z3125 63),Z1248,Z1248⟩,⟨(R (R Z1630 u31 31) u160 160),Z3726,(R (R Z1630 u31 31) u160 160),(R (R Z1630 u31 31) u160 160)⟩⟩,⟨⟨Z601,Z2371,Z4075,Z601⟩,⟨(R (R Z969 u67 67) u81 81),Z2829,(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨(R u95 Z1384 95),Z3221,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z1958,Z3912,Z1958,Z1958⟩⟩,⟨⟨Z707,(R Z2458 u176 176),Z4108,Z707⟩,⟨(R u18 Z1081 18),(R (R (R (R Z2964 u105 105) u113 113) u123 123) u125 125),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R (R Z1473 u31 31) u157 157),(R u63 Z3266 63),(R (R Z1473 u31 31) u157 157),(R (R Z1473 u31 31) u157 157)⟩,⟨Z2046,Z3951,Z2046,Z2046⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z2083,(R u97 Z3968 97),(R u1 Z100 1)⟩,⟨(R (R Z747 u31 31) u143 143),(R (R Z2482 u111 111) u128 128),Z4113,(R (R Z747 u31 31) u143 143)⟩,⟨Z1126,Z2995,Z1126,Z1126⟩,⟨Z1504,(R u63 Z3271 63),Z1504,Z1504⟩⟩,⟨⟨Z314,Z2236,(R u97 Z4037 97),Z314⟩,⟨Z785,Z2678,Z4137,Z785⟩,⟨Z1199,Z3081,Z1199,Z1199⟩,⟨(R u127 (R u95 Z1588 95) 127),Z3546,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩⟩,⟨⟨Z518,(R (R (R (R Z2328 u101 101) u105 105) u111 111) u125 125),Z4060,Z518⟩,⟨Z822,(R (R Z2805 u102 102) u114 114),Z4167,Z822⟩,⟨(R u18 Z1299 18),(R u63 Z3136 63),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R Z1769 u33 33),Z3854,(R Z1769 u33 33),(R Z1769 u33 33)⟩⟩,⟨⟨Z628,(R u63 Z2388 63),(R u97 Z4082 97),Z628⟩,⟨(R u82 Z1009 82),Z2898,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1401,(R (R Z3227 u125 125) u128 128),Z1401,Z1401⟩,⟨(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119),Z3918,(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119),(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R Z113 u131 131),Z2179,Z3975,(R Z113 u131 131)⟩,⟨Z751,Z2499,Z4121,Z751⟩,⟨(R (R Z1153 u31 31) u151 151),(R (R Z3017 u106 106) u114 114),(R (R Z1153 u31 31) u151 151),(R (R Z1153 u31 31) u151 151)⟩,⟨Z1514,Z3317,Z1514,Z1514⟩⟩,⟨⟨Z335,Z2255,Z4044,Z335⟩,⟨Z790,(R (R Z2699 u100 100) u114 114),Z4153,Z790⟩,⟨Z1218,(R Z3094 u188 188),Z1218,Z1218⟩,⟨(R u127 (R u95 Z1595 95) 127),Z3635,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩⟩,⟨⟨Z529,Z2332,Z4064,Z529⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u63 Z2815 63),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1341,(R u63 Z3140 63),Z1341,Z1341⟩,⟨Z1854,Z3901,Z1854,Z1854⟩⟩,⟨⟨Z633,(R u63 Z2396 63),(R u97 Z4094 97),Z633⟩,⟨Z1025,(R (R Z2910 u119 119) u128 128),Z1025,Z1025⟩,⟨Z1433,(R u63 Z3235 63),Z1433,Z1433⟩,⟨Z2011,Z3930,Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z2196 u171 171),Z3980,(R u1 Z207 1)⟩,⟨Z777,(R Z2616 u179 179),Z4127,Z777⟩,⟨(R u95 Z1169 95),(R u63 Z3025 63),(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨Z1530,Z3328,Z1530,Z1530⟩⟩,⟨⟨Z353,(R (R Z2275 u100 100) u106 106),Z4048,Z353⟩,⟨Z797,(R (R (R (R Z2747 u101 101) u113 113) u119 119) u125 125),Z4157,Z797⟩,⟨Z1226,(R (R Z3119 u123 123) u128 128),Z1226,Z1226⟩,⟨Z1606,Z3651,Z1606,Z1606⟩⟩,⟨⟨Z548,Z2358,Z4070,Z548⟩,⟨Z952,(R u63 Z2823 63),Z952,Z952⟩,⟨(R (R Z1364 u31 31) u155 155),(R Z3200 u190 190),(R (R Z1364 u31 31) u155 155),(R (R Z1364 u31 31) u155 155)⟩,⟨(R Z1875 u33 33),Z3906,(R Z1875 u33 33),(R Z1875 u33 33)⟩⟩,⟨⟨Z660,(R u63 Z2402 63),(R u97 Z4102 97),Z660⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R (R (R Z2959 u105 105) u113 113) u123 123) u125 125),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R (R Z1469 u31 31) u157 157),(R u63 Z3242 63),(R (R Z1469 u31 31) u157 157),(R (R Z1469 u31 31) u157 157)⟩,⟨Z2020,Z3945,Z2020,Z2020⟩⟩⟩,⟨⟨⟨Z302,Z2223,Z4029,Z302⟩,⟨Z781,(R (R (R (R Z2646 u99 99) u113 113) u119 119) u123 123),Z4131,Z781⟩,⟨Z1190,(R u63 Z3035 63),Z1190,Z1190⟩,⟨Z1541,Z3495,Z1541,Z1541⟩⟩,⟨⟨(R u1 Z424 1),(R Z2302 u173 173),Z4053,(R u1 Z424 1)⟩,⟨Z817,Z2755,Z4163,Z817⟩,⟨Z1265,(R u63 Z3126 63),Z1265,Z1265⟩,⟨(R (R Z1631 u31 31) u160 160),Z3756,(R (R Z1631 u31 31) u160 160),(R (R Z1631 u31 31) u160 160)⟩⟩,⟨⟨Z609,(R (R Z2376 u102 102) u106 106),Z4076,Z609⟩,⟨(R u18 Z971 18),Z2859,(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R Z1391 u123 123),Z3223,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z1962,Z3913,Z1962,Z1962⟩⟩,⟨⟨Z712,(R Z2459 u176 176),Z4109,Z712⟩,⟨(R u18 Z1089 18),Z2965,(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z1500,(R u63 Z3267 63),Z1500,Z1500⟩,⟨Z2047,Z3952,Z2047,Z2047⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R u34 Z2122 34),Z3969,(R u1 Z101 1)⟩,⟨(R (R Z748 u31 31) u143 143),(R (R Z2484 u111 111) u128 128),Z4114,(R (R Z748 u31 31) u143 143)⟩,⟨Z1129,Z2998,Z1129,Z1129⟩,⟨Z1510,(R u63 Z3272 63),Z1510,Z1510⟩⟩,⟨⟨Z315,Z2240,Z4038,Z315⟩,⟨Z786,Z2680,Z4138,Z786⟩,⟨Z1200,Z3087,Z1200,Z1200⟩,⟨(R u127 (R u95 Z1589 95) 127),Z3613,(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩⟩,⟨⟨Z519,Z2329,Z4061,Z519⟩,⟨Z823,(R u63 Z2808 63),Z823,Z823⟩,⟨(R u82 Z1323 82),(R u63 Z3137 63),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u34 Z1800 34),Z3866,(R u34 Z1800 34),(R u34 Z1800 34)⟩⟩,⟨⟨Z630,(R u63 Z2390 63),(R u97 Z4084 97),Z630⟩,⟨(R u82 Z1011 82),(R (R Z2906 u119 119) u128 128),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1404,(R u63 Z3232 63),Z1404,Z1404⟩,⟨(R (R (R Z2008 u101 101) u111 111) u119 119),Z3924,(R (R (R Z2008 u101 101) u111 111) u119 119),(R (R (R Z2008 u101 101) u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),(R Z2191 u171 171),Z3976,(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨(R u95 Z753 95),(R (R (R Z2511 u17 17) u33 33) u50 50),Z4122,(R u95 Z753 95)⟩,⟨(R (R Z1154 u31 31) u151 151),(R u63 Z3019 63),(R (R Z1154 u31 31) u151 151),(R (R Z1154 u31 31) u151 151)⟩,⟨Z1515,Z3318,Z1515,Z1515⟩⟩,⟨⟨Z336,Z2256,Z4045,Z336⟩,⟨Z793,Z2700,Z4154,Z793⟩,⟨Z1222,(R Z3096 u188 188),Z1222,Z1222⟩,⟨(R u127 (R u95 Z1597 95) 127),Z3639,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩⟩,⟨⟨Z530,Z2339,(R u97 Z4066 97),Z530⟩,⟨Z917,(R u63 Z2817 63),Z917,Z917⟩,⟨Z1349,Z3177,Z1349,Z1349⟩,⟨Z1866,Z3902,Z1866,Z1866⟩⟩,⟨⟨Z634,(R u63 Z2398 63),(R u97 Z4096 97),Z634⟩,⟨Z1038,Z2912,Z1038,Z1038⟩,⟨Z1437,(R u63 Z3237 63),Z1437,Z1437⟩,⟨Z2013,Z3931,Z2013,Z2013⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R (R (R Z2217 u99 99) u105 105) u111 111) u123 123),Z4019,(R u1 Z211 1)⟩,⟨Z778,(R (R (R (R Z2641 u99 99) u113 113) u119 119) u123 123),Z4128,Z778⟩,⟨Z1182,(R u63 Z3029 63),Z1182,Z1182⟩,⟨Z1538,Z3488,Z1538,Z1538⟩⟩,⟨⟨Z394,(R Z2297 u173 173),Z4049,Z394⟩,⟨Z807,(R (R (R Z2748 u113 113) u119 119) u125 125),Z4158,Z807⟩,⟨Z1228,(R (R Z3120 u123 123) u128 128),Z1228,Z1228⟩,⟨Z1617,Z3670,Z1617,Z1617⟩⟩,⟨⟨Z557,Z2359,Z4073,Z557⟩,⟨Z961,(R u63 Z2824 63),Z961,Z961⟩,⟨(R (R Z1367 u31 31) u155 155),(R Z3201 u190 190),(R (R Z1367 u31 31) u155 155),(R (R Z1367 u31 31) u155 155)⟩,⟨(R u34 Z1906 34),Z3908,(R u34 Z1906 34),(R u34 Z1906 34)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z2435,Z4104,(R (R Z665 u69 69) u73 73)⟩,⟨(R (R Z1075 u69 69) u81 81),(R (R (R Z2960 u113 113) u123 123) u125 125),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨(R (R Z1470 u31 31) u157 157),(R (R u63 (R Z3247 u31 31) 63) u191 191),(R (R Z1470 u31 31) u157 157),(R (R Z1470 u31 31) u157 157)⟩,⟨Z2034,Z3946,Z2034,Z2034⟩⟩⟩,⟨⟨⟨Z308,Z2224,Z4030,Z308⟩,⟨Z782,Z2647,Z4132,Z782⟩,⟨Z1191,(R u63 Z3036 63),Z1191,Z1191⟩,⟨Z1542,Z3496,Z1542,Z1542⟩⟩,⟨⟨Z512,(R (R (R (R Z2323 u101 101) u105 105) u111 111) u125 125),Z4055,Z512⟩,⟨Z818,Z2781,Z4164,Z818⟩,⟨Z1274,(R u63 Z3127 63),Z1274,Z1274⟩,⟨(R Z1658 u128 128),Z3773,(R Z1658 u128 128),(R Z1658 u128 128)⟩⟩,⟨⟨Z618,(R (R Z2377 u102 102) u106 106),Z4077,Z618⟩,⟨(R u18 Z972 18),Z2875,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1395,(R (R Z3224 u125 125) u128 128),Z1395,Z1395⟩,⟨(R Z1979 u167 167),Z3914,(R Z1979 u167 167),(R Z1979 u167 167)⟩⟩,⟨⟨Z724,(R Z2460 u176 176),Z4110,Z724⟩,⟨(R u82 Z1103 82),Z2966,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1501,(R u63 Z3268 63),Z1501,Z1501⟩,⟨Z2057,Z3955,Z2057,Z2057⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z2170,Z3971,(R u1 Z102 1)⟩,⟨(R (R Z749 u31 31) u143 143),(R (R Z2485 u111 111) u128 128),Z4115,(R (R Z749 u31 31) u143 143)⟩,⟨Z1132,Z3004,Z1132,Z1132⟩,⟨Z1512,(R u63 Z3273 63),Z1512,Z1512⟩⟩,⟨⟨Z318,Z2241,Z4040,Z318⟩,⟨Z787,Z2691,Z4139,Z787⟩,⟨Z1205,(R Z3092 u188 188),Z1205,Z1205⟩,⟨(R u127 (R u95 Z1592 95) 127),Z3632,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩⟩,⟨⟨Z524,Z2330,Z4062,Z524⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u63 Z2811 63),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1329 82),(R u63 Z3138 63),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u34 Z1801 34),Z3868,(R u34 Z1801 34),(R u34 Z1801 34)⟩⟩,⟨⟨Z631,(R u63 Z2392 63),(R u97 Z4086 97),Z631⟩,⟨Z1021,(R (R Z2907 u119 119) u128 128),Z1021,Z1021⟩,⟨Z1407,(R u63 Z3233 63),Z1407,Z1407⟩,⟨(R (R (R Z2009 u99 99) u111 111) u119 119),(R u97 Z3927 97),(R (R (R Z2009 u99 99) u111 111) u119 119),(R (R (R Z2009 u99 99) u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z2193 u171 171),Z3977,(R u1 Z205 1)⟩,⟨Z761,Z2594,Z4123,Z761⟩,⟨(R (R Z1155 u31 31) u151 151),(R u63 Z3023 63),(R (R Z1155 u31 31) u151 151),(R (R Z1155 u31 31) u151 151)⟩,⟨Z1516,Z3325,Z1516,Z1516⟩⟩,⟨⟨Z346,Z2259,Z4046,Z346⟩,⟨Z794,(R Z2721 u181 181),Z4155,Z794⟩,⟨Z1223,Z3112,Z1223,Z1223⟩,⟨(R u127 (R u95 Z1598 95) 127),Z3641,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩⟩,⟨⟨Z531,Z2341,Z4067,Z531⟩,⟨Z935,(R u63 Z2820 63),Z935,Z935⟩,⟨Z1350,(R Z3198 u190 190),Z1350,Z1350⟩,⟨Z1867,Z3903,Z1867,Z1867⟩⟩,⟨⟨Z648,(R u63 Z2399 63),(R u97 Z4098 97),Z648⟩,⟨(R Z1046 u17 17),Z2922,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1438,(R u63 Z3239 63),Z1438,Z1438⟩,⟨Z2016,Z3939,Z2016,Z2016⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u102 102),(R (R (R Z2219 u105 105) u111 111) u123 123),(R u97 Z4021 97),(R (R (R Z295 u66 66) u69 69) u102 102)⟩,⟨Z779,(R (R (R Z2644 u99 99) u113 113) u123 123),Z4129,Z779⟩,⟨Z1184,(R u63 Z3030 63),Z1184,Z1184⟩,⟨Z1539,Z3489,Z1539,Z1539⟩⟩,⟨⟨Z397,(R Z2299 u173 173),Z4050,Z397⟩,⟨Z813,(R (R (R (R Z2752 u101 101) u113 113) u119 119) u125 125),Z4160,Z813⟩,⟨Z1235,(R (R Z3122 u123 123) u128 128),Z1235,Z1235⟩,⟨(R (R Z1629 u31 31) u160 160),Z3691,(R (R Z1629 u31 31) u160 160),(R (R Z1629 u31 31) u160 160)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z2365,Z4074,(R (R Z559 u67 67) u73 73)⟩,⟨(R (R Z964 u67 67) u81 81),(R u63 Z2826 63),(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨(R u95 Z1378 95),Z3220,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u34 Z1916 34),Z3909,(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩,⟨⟨Z681,Z2446,Z4105,Z681⟩,⟨(R u18 Z1077 18),(R (R (R Z2961 u105 105) u123 123) u125 125),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R (R Z1471 u31 31) u157 157),(R u63 Z3265 63),(R (R Z1471 u31 31) u157 157),(R (R Z1471 u31 31) u157 157)⟩,⟨Z2045,(R u97 Z3948 97),Z2045,Z2045⟩⟩⟩,⟨⟨⟨Z309,Z2228,Z4034,Z309⟩,⟨Z783,Z2652,Z4135,Z783⟩,⟨Z1196,(R u63 Z3037 63),Z1196,Z1196⟩,⟨(R u127 (R u95 Z1583 95) 127),Z3498,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩⟩,⟨⟨Z513,(R (R (R Z2324 u101 101) u105 105) u111 111),Z4056,Z513⟩,⟨Z819,Z2794,Z4165,Z819⟩,⟨(R (R Z1282 u73 73) u81 81),(R u63 Z3128 63),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3799,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨Z621,(R (R Z2381 u102 102) u106 106),Z4078,Z621⟩,⟨(R u18 Z981 18),Z2877,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1399,(R (R Z3225 u125 125) u128 128),Z1399,Z1399⟩,⟨(R Z1983 u167 167),Z3916,(R Z1983 u167 167),(R Z1983 u167 167)⟩⟩,⟨⟨Z725,Z2472,Z4111,Z725⟩,⟨(R u82 Z1109 82),Z2969,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1502,(R u63 Z3269 63),Z1502,Z1502⟩,⟨Z2070,Z3965,Z2070,Z2070⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2577733 ok2577733)
