import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s878853 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 8486466154191170060422) (lf 3522871) (lf 9518817198302440800262)) (node (lf 123705863938201) (lf 8929188018558074372242) (lf 15033565200) (lf 123705863938201)) (node (lf 1433647) (lf 893029) (lf 128655075131446) (lf 1433647)) (node (lf 106115288719541) (lf 1666395641519685682) (lf 15705309290) (lf 106115288719541))) (node (node (lf 891803995215036551) (lf 120410282221707) (lf 3162443) (lf 891803995215036551)) (node (lf 1482921) (lf 1777753) (lf 136349643374616) (lf 1482921)) (node (lf 35737416622121) (lf 66528037642343) (lf 14631305280) (lf 35737416622121)) (node (lf 68723570860061) (lf 1693419988130267224) (lf 131957099724906) (lf 68723570860061))) (node (node (lf 113811198713999) (lf 8707854109071898132620) (lf 3375473) (lf 113811198713999)) (node (lf 127005875364007) (lf 14832853203) (lf 1753251) (lf 127005875364007)) (node (lf 63225610018867) (lf 1630362445917470794) (lf 16913031292) (lf 63225610018867)) (node (lf 106115489988768) (lf 1925339) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 14161240211) (lf 132506252353743) (lf 3539321) (lf 14161240211)) (node (lf 58827831861259) (lf 139103322218653) (lf 15033810990) (lf 58827831861259)) (node (lf 16443220149) (lf 9298240007368016167084) (lf 15705227370) (lf 16443220149)) (node (lf 1745101) (lf 3383707) (lf 1745101) (lf 1745101)))) (node (node (node (lf 1597575) (lf 14564270279) (lf 3473723) (lf 1597575)) (node (lf 123708011454609) (lf 14564368595) (lf 100065759117336) (lf 123708011454609)) (node (lf 166029477404710) (lf 2007269) (lf 13825949754) (lf 166029477404710)) (node (lf 106115288703129) (lf 16309182643) (lf 16913268860) (lf 106115288703129))) (node (node (lf 5033517067) (lf 8634058123378647646346) (lf 3318163) (lf 5033517067)) (node (lf 1876149) (lf 123709622509769) (lf 14362574876) (lf 1876149)) (node (lf 62126769446957) (lf 66527500754985) (lf 1687747) (lf 62126769446957)) (node (lf 139101174472877) (lf 136904835801273) (lf 136355548954736) (lf 139101174472877))) (node (node (lf 927837190414786698) (lf 113813078204559) (lf 3482023) (lf 927837190414786698)) (node (lf 8486322021408760414342) (lf 990912328639266970) (lf 15436374118) (lf 8486322021408760414342)) (node (lf 100617462112403) (lf 15906726059) (lf 1876174) (lf 100617462112403)) (node (lf 680003) (lf 2072701) (lf 680003) (lf 680003))) (node (node (lf 954862087250813074) (lf 123709085556881) (lf 3391869) (lf 954862087250813074)) (node (lf 6862972516324592599178) (lf 123709622460577) (lf 131953073193006) (lf 6862972516324592599178)) (node (lf 1396146674501828646) (lf 1974385) (lf 16913186940) (lf 1396146674501828646)) (node (lf 1630279) (lf 3227941) (lf 1630279) (lf 1630279)))) (node (node (node (lf 1335443) (lf 15638077641) (lf 3408193) (lf 1335443)) (node (lf 352291) (lf 16443449557) (lf 13825671192) (lf 352291)) (node (lf 97318524477583) (lf 1612345848116297766) (lf 15369453626) (lf 97318524477583)) (node (lf 9150418326558640242840) (lf 68727329415253) (lf 16242221170) (lf 9150418326558640242840))) (node (node (lf 13624270987) (lf 14027432139) (lf 3424615) (lf 13624270987)) (node (lf 56628540153895) (lf 136903762043033) (lf 126454307012636) (lf 56628540153895)) (node (lf 132503030849709) (lf 132506789404841) (lf 1835075) (lf 132503030849709)) (node (lf 1441187618913452080) (lf 136904768684216) (lf 138555109113976) (lf 1441187618913452080))) (node (node (lf 97317584773263) (lf 114363102445710) (lf 3473779) (lf 97317584773263)) (node (lf 15637749927) (lf 139103322218715) (lf 16644333688) (lf 15637749927)) (node (lf 1482805) (lf 68727060930667) (lf 16242032754) (lf 1482805)) (node (lf 1728707) (lf 1711436585126035516) (lf 1728707) (lf 1728707))) (node (node (lf 3825410057) (lf 1728595) (lf 3539325) (lf 3825410057)) (node (lf 12684992683) (lf 123709555343520) (lf 102266795671606) (lf 12684992683)) (node (lf 12282380454) (lf 1657386792259289136) (lf 15705260138) (lf 12282380454)) (node (lf 113812943986823) (lf 3162411) (lf 113812943986823) (lf 113812943986823)))) (node (node (node (lf 13355786375) (lf 1486229663507824650) (lf 3547567) (lf 13355786375)) (node (lf 1466531) (lf 118761685926086) (lf 15369175064) (lf 1466531)) (node (lf 96768768655502) (lf 127558852821190) (lf 136351925076026) (lf 96768768655502)) (node (lf 172627285393450) (lf 136905641074869) (lf 131956831289446) (lf 172627285393450))) (node (node (lf 7453250302387237781643) (lf 15906513101) (lf 3391851) (lf 7453250302387237781643)) (node (lf 100617059377319) (lf 123709622395033) (lf 12886237248) (lf 100617059377319)) (node (lf 132504104607917) (lf 8855486620552901755048) (lf 15705071722) (lf 132504104607917)) (node (lf 106115557105825) (lf 2072763) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 679955) (lf 132505178595533) (lf 3408249) (lf 679955)) (node (lf 15637881001) (lf 139103322218709) (lf 13087653934) (lf 15637881001)) (node (lf 12148170901) (lf 132507057873101) (lf 1835222) (lf 12148170901)) (node (lf 1679555) (lf 3416479) (lf 1679555) (lf 1679555))) (node (node (lf 120407060603019) (lf 118211795902611) (lf 105562780467216) (lf 120407060603019)) (node (lf 11879686285) (lf 8929260084949279064226) (lf 14362787894) (lf 11879686285)) (node (lf 66524279136281) (lf 132506990543024) (lf 16913219708) (lf 66524279136281)) (node (lf 118211393151111) (lf 3457327) (lf 118211393151111) (lf 118211393151111))))) (node (node (node (node (lf 1138823) (lf 5436416071) (lf 3359035) (lf 1138823)) (node (lf 123708011454621) (lf 8929206032956583854226) (lf 15369109520) (lf 123708011454621)) (node (lf 26941189349415) (lf 1876195) (lf 133053121708086) (lf 26941189349415)) (node (lf 106115288719529) (lf 1666395090623021106) (lf 16107962480) (lf 106115288719529))) (node (node (lf 900812294115631238) (lf 129207314800843) (lf 3244363) (lf 900812294115631238)) (node (lf 1876137) (lf 123709622509781) (lf 138548666662936) (lf 1876137)) (node (lf 35737416622097) (lf 62129454243913) (lf 15033958464) (lf 35737416622097)) (node (lf 68723839311925) (lf 1693419988130267192) (lf 136355146301546) (lf 68723839311925))) (node (node (lf 113811198697611) (lf 114912858300615) (lf 3408241) (lf 113811198697611)) (node (lf 127005875298439) (lf 14832853195) (lf 1786019) (lf 127005875298439)) (node (lf 63225878454323) (lf 1630362445917470762) (lf 1753294) (lf 63225878454323)) (node (lf 106115221553312) (lf 1925307) (lf 106115221553312) (lf 106115221553312))) (node (node (lf 14161436819) (lf 123709085573265) (lf 3187075) (lf 14161436819)) (node (lf 90067113590792198824411146) (lf 9298154428528259072156) (lf 15369355310) (lf 90067113590792198824411146)) (node (lf 9002857885867424759956) (lf 8855504637150434525356) (lf 16107880560) (lf 9002857885867424759956)) (node (lf 1876173) (lf 3457297) (lf 1876173) (lf 1876173)))) (node (node (node (lf 1204363) (lf 15638012103) (lf 3522875) (lf 1204363)) (node (lf 864779649611399312) (lf 14832804051) (lf 102264782405656) (lf 864779649611399312)) (node (lf 166029410254886) (lf 1892455) (lf 14362820666) (lf 166029410254886)) (node (lf 136901614280857) (lf 1099011914909499570) (lf 15436914790) (lf 136901614280857))) (node (node (lf 9597722763) (lf 1679437) (lf 3342691) (lf 9597722763)) (node (lf 1026919682631073954) (lf 136904298930391) (lf 14631010332) (lf 1026919682631073954)) (node (lf 62126769446953) (lf 66528037642313) (lf 1753155) (lf 62126769446953)) (node (lf 139101174472861) (lf 136905574121688) (lf 138554572243056) (lf 139101174472861))) (node (node (lf 927837190414786694) (lf 114363102478534) (lf 3539313) (lf 927837190414786694)) (node (lf 8486322024707295297670) (lf 1810525) (lf 15704809578) (lf 8486322024707295297670)) (node (lf 133602945179827) (lf 15772246187) (lf 15436726374) (lf 133602945179827)) (node (lf 811075) (lf 1711436585663037532) (lf 811075) (lf 811075))) (node (node (lf 954862087519248530) (lf 132506252353737) (lf 3416479) (lf 954862087519248530)) (node (lf 8633913990596238000266) (lf 123709823844560) (lf 133052584837166) (lf 8633913990596238000266)) (node (lf 101167352135846) (lf 1657386792527921232) (lf 1835226) (lf 101167352135846)) (node (lf 1468213065706651654) (lf 3309861) (lf 1468213065706651654) (lf 1468213065706651654)))) (node (node (node (lf 1597587) (lf 15638143177) (lf 3440961) (lf 1597587)) (node (lf 811043) (lf 16443482325) (lf 14362542104) (lf 811043)) (node (lf 96218744414351) (lf 1612345848116068390) (lf 126456320278586) (lf 96218744414351)) (node (lf 1414163272303001642) (lf 68727329415221) (lf 16644874360) (lf 1414163272303001642))) (node (node (lf 11476885643) (lf 14832738507) (lf 3457383) (lf 11476885643)) (node (lf 56628540203047) (lf 136904298930389) (lf 136349911810076) (lf 56628540203047)) (node (lf 106114751783081) (lf 136904835915977) (lf 1835203) (lf 106114751783081)) (node (lf 175926223011896) (lf 2072819) (lf 175926223011896) (lf 175926223011896))) (node (node (lf 114910844690577) (lf 113813011087502) (lf 3539315) (lf 114910844690577)) (node (lf 12416589993) (lf 123709890977949) (lf 16912769148) (lf 12416589993)) (node (lf 7852171315) (lf 62129722712141) (lf 16644685944) (lf 7852171315)) (node (lf 1859779) (lf 1139544861982818492) (lf 1859779) (lf 1859779))) (node (node (lf 119309428072601) (lf 1522262859110170642) (lf 3383707) (lf 119309428072601)) (node (lf 11611234445) (lf 63229100089443) (lf 105565330604086) (lf 11611234445)) (node (lf 1515577) (lf 132507057660081) (lf 16107913328) (lf 1515577)) (node (lf 127008023060679) (lf 3359023) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 11208351879) (lf 120410416455883) (lf 3178821) (lf 11208351879)) (node (lf 1859747) (lf 14497276114) (lf 126454038577176) (lf 1859747)) (node (lf 96218677297294) (lf 127558852821158) (lf 13087801408) (lf 96218677297294)) (node (lf 1548349) (lf 9150688575524852891828) (lf 133056342933606) (lf 1548349))) (node (node (lf 774704907479523466) (lf 15906611405) (lf 3441003) (lf 774704907479523466)) (node (lf 100616656707719) (lf 136904298930329) (lf 1597603) (lf 100616656707719)) (node (lf 132504104607913) (lf 9150634525732254580904) (lf 16107724912) (lf 132504104607913)) (node (lf 106115288670369) (lf 1990891) (lf 106115288670369) (lf 106115288670369))) (node (node (lf 5570453523) (lf 114912858316945) (lf 3424633) (lf 5570453523)) (node (lf 1400875) (lf 123709890928797) (lf 13825851438) (lf 1400875)) (node (lf 16443154611) (lf 130307900154029) (lf 1753189) (lf 16443154611)) (node (lf 1679561) (lf 3449251) (lf 1679561) (lf 1679561))) (node (node (lf 88521223397517) (lf 133605361377491) (lf 13825605648) (lf 88521223397517)) (node (lf 15906250925) (lf 8929278099347788546210) (lf 14631223350) (lf 15906250925)) (node (lf 66524816023605) (lf 132506722107568) (lf 1835109) (lf 66524816023605)) (node (lf 127007486173319) (lf 3522863) (lf 127007486173319) (lf 127007486173319))))) (node (node (node (node (lf 1204359) (lf 5973286983) (lf 3391803) (lf 1204359)) (node (lf 123705863905425) (lf 1744981) (lf 126453501706256) (lf 123705863905425)) (node (lf 1360113478899417126) (lf 1908965) (lf 136351656640566) (lf 1360113478899417126)) (node (lf 136902151184567) (lf 16443662515) (lf 16242180210) (lf 136902151184567))) (node (node (lf 900812294652502150) (lf 120410416439435) (lf 3342667) (lf 900812294652502150)) (node (lf 1482925) (lf 136903762043093) (lf 100066027552796) (lf 1482925)) (node (lf 62126769446959) (lf 62129454243881) (lf 15369502784) (lf 62126769446959)) (node (lf 106115557138589) (lf 1693419988130136120) (lf 138554169589866) (lf 106115557138589))) (node (node (lf 113811198697607) (lf 114912858300559) (lf 3441009) (lf 113811198697607)) (node (lf 6715398561535624495238) (lf 14698569931) (lf 1835043) (lf 6715398561535624495238)) (node (lf 63225878470707) (lf 1630362445917274154) (lf 1786062) (lf 63225878470707)) (node (lf 581699) (lf 1794235) (lf 581699) (lf 581699))) (node (node (lf 99516071190675) (lf 132505178595473) (lf 3219847) (lf 99516071190675)) (node (lf 129204361732267) (lf 123709890961617) (lf 126455514972206) (lf 129204361732267)) (node (lf 1499191) (lf 9298226494919463764140) (lf 16242098290) (lf 1499191)) (node (lf 1876181) (lf 3178789) (lf 1876181) (lf 1876181)))) (node (node (node (lf 1335435) (lf 13490512009) (lf 3350935) (lf 1335435)) (node (lf 1008894837687255184) (lf 16443416787) (lf 105563317338136) (lf 1008894837687255184)) (node (lf 97318524510375) (lf 57731273482279) (lf 14631256122) (lf 97318524510375)) (node (lf 106115288604825) (lf 2007157) (lf 15705350250) (lf 106115288604825))) (node (node (lf 10403045515) (lf 6241755211) (lf 3359079) (lf 10403045515)) (node (lf 1368103) (lf 123709622509721) (lf 15033663516) (lf 1368103)) (node (lf 62126769446929) (lf 136905372803303) (lf 1753283) (lf 62126769446929)) (node (lf 9298023808194401697964) (lf 136905574121656) (lf 136355683172466) (lf 9298023808194401697964))) (node (node (lf 1225023082331250696) (lf 936862535504150670) (lf 3359091) (lf 1225023082331250696)) (node (lf 11879653543) (lf 123709890978005) (lf 16107462768) (lf 11879653543)) (node (lf 133602945163411) (lf 1062978719843958954) (lf 15705161834) (lf 133602945163411)) (node (lf 1630403) (lf 1711436585663037500) (lf 1630403) (lf 1630403))) (node (node (lf 204807) (lf 123709085524113) (lf 3441021) (lf 204807)) (node (lf 4094009387) (lf 123709823844512) (lf 136351119769646) (lf 4094009387)) (node (lf 12349530290) (lf 1657386792527921200) (lf 1876186) (lf 12349530290)) (node (lf 118211393167559) (lf 3326245) (lf 118211393167559) (lf 118211393167559)))) (node (node (node (lf 873787397950750854) (lf 14564270217) (lf 3473729) (lf 873787397950750854)) (node (lf 1368227) (lf 119311441748167) (lf 14630977560) (lf 1368227)) (node (lf 96768768688294) (lf 1612345298024710182) (lf 128655343566906) (lf 96768768688294)) (node (lf 172627352576050) (lf 68727597867061) (lf 16913309820) (lf 172627352576050))) (node (node (lf 13624369291) (lf 15906480331) (lf 3539303) (lf 13624369291)) (node (lf 56628540137479) (lf 123709622493337) (lf 138548935098396) (lf 56628540137479)) (node (lf 132504104607919) (lf 136905372803273) (lf 1876163) (lf 132504104607919)) (node (lf 175926223011888) (lf 2072811) (lf 175926223011888) (lf 175926223011888))) (node (node (lf 7674638256168252833928) (lf 1712209) (lf 3252619) (lf 7674638256168252833928)) (node (lf 15637815465) (lf 121510733455517) (lf 100067235512366) (lf 15637815465)) (node (lf 12416622771) (lf 62129722712109) (lf 16913121404) (lf 12416622771)) (node (lf 11953940565911115726914) (lf 3326211) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 972878684850651272) (lf 120410953392339) (lf 95667175669776) (lf 972878684850651272)) (node (lf 15906218155) (lf 106994141352965631956762658) (lf 13087719478) (lf 15906218155)) (node (lf 35737953558553) (lf 132506990739664) (lf 16242131058) (lf 35737953558553)) (node (lf 118210990497927) (lf 3408175) (lf 118210990497927) (lf 118210990497927)))) (node (node (node (lf 13355835527) (lf 129206509478091) (lf 3293509) (lf 13355835527)) (node (lf 10773348927599370633250) (lf 14497276102) (lf 128653061865496) (lf 10773348927599370633250)) (node (lf 1450033) (lf 127008761233574) (lf 13825998912) (lf 1450033)) (node (lf 35738222026781) (lf 9298262528114529304756) (lf 136354877866086) (lf 35738222026781))) (node (node (lf 113809185431691) (lf 14832738445) (lf 3457387) (lf 113809185431691)) (node (lf 127005875314855) (lf 9150562459341049888920) (lf 1687715) (lf 127005875314855)) (node (lf 8855234388183685070992) (lf 9150666052578913616040) (lf 16643981379) (lf 8855234388183685070992)) (node (lf 106115490054320) (lf 1990875) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 12013707411) (lf 123709085573321) (lf 3449251) (lf 12013707411)) (node (lf 58827831877675) (lf 139103322218701) (lf 14362722350) (lf 58827831877675)) (node (lf 12685090997) (lf 139104396091597) (lf 1876182) (lf 12685090997)) (node (lf 1745097) (lf 3482023) (lf 1745097) (lf 1745097))) (node (node (lf 8117414155484147122316) (lf 120410953375891) (lf 14362476560) (lf 8117414155484147122316)) (node (lf 12684992653) (lf 827491) (lf 15033876534) (lf 12684992653)) (node (lf 66524816023593) (lf 1666395641519816786) (lf 1876192) (lf 66524816023593)) (node (lf 127008023044231) (lf 3424567) (lf 127008023044231) (lf 127008023044231))))) (node (node (node (node (lf 1335431) (lf 14027399367) (lf 3440955) (lf 1335431)) (node (lf 123708011454617) (lf 6241820755) (lf 136349106503696) (lf 123708011454617)) (node (lf 166029477404714) (lf 1941733) (lf 138550679928886) (lf 166029477404714)) (node (lf 136901614297241) (lf 16309313747) (lf 16644833400) (lf 136901614297241))) (node (node (lf 1138699) (lf 129206509461643) (lf 3162451) (lf 1138699)) (node (lf 1876141) (lf 119311441764505) (lf 13825703964) (lf 1876141)) (node (lf 62125695688721) (lf 66527500755017) (lf 136352327729216) (lf 62125695688721)) (node (lf 106115557073053) (lf 1693419987324829752) (lf 133057014022256) (lf 106115557073053))) (node (node (lf 783705509597364358) (lf 114912858267791) (lf 3457393) (lf 783705509597364358)) (node (lf 8486285992611741450374) (lf 14698569883) (lf 1835171) (lf 8486285992611741450374)) (node (lf 102816619602099) (lf 1630361895557480490) (lf 1835214) (lf 102816619602099)) (node (lf 614467) (lf 1135040162709586106) (lf 614467) (lf 614467))) (node (node (lf 954848893111279762) (lf 132506252353741) (lf 3375485) (lf 954848893111279762)) (node (lf 129204361715851) (lf 123709890961569) (lf 128654538260526) (lf 129204361715851)) (node (lf 31339772796967) (lf 9298240007367613317292) (lf 16644751480) (lf 31339772796967)) (node (lf 1026937276964864194) (lf 3195173) (lf 1026937276964864194) (lf 1026937276964864194)))) (node (node (node (lf 1597579) (lf 14564335817) (lf 3375425) (lf 1597579)) (node (lf 319523) (lf 14832836821) (lf 13087473688) (lf 319523)) (node (lf 97318524510351) (lf 1612345848116297798) (lf 15033909306) (lf 97318524510351)) (node (lf 136902151184537) (lf 68727597867123) (lf 16108003440) (lf 136902151184537))) (node (node (lf 11476787339) (lf 7315628109) (lf 3408231) (lf 11476787339)) (node (lf 56628003282983) (lf 136903762043081) (lf 15369207836) (lf 56628003282983)) (node (lf 106114751783085) (lf 132506789404873) (lf 1786051) (lf 106114751783085)) (node (lf 9298010295745849426076) (lf 136905573990584) (lf 138554706460786) (lf 9298010295745849426076))) (node (node (lf 88520417992845) (lf 114363102478478) (lf 3424627) (lf 88520417992845)) (node (lf 12416524455) (lf 123709890977997) (lf 16643981347) (lf 12416524455)) (node (lf 8929061900174174208146) (lf 1941613) (lf 16107815024) (lf 8929061900174174208146)) (node (lf 1663171) (lf 1711436585662906428) (lf 1663171) (lf 1663171))) (node (node (lf 450585) (lf 132506252353681) (lf 3473789) (lf 450585)) (node (lf 11879686315) (lf 123709823778976) (lf 138550143057966) (lf 11879686315)) (node (lf 12349530278) (lf 1657386792527724592) (lf 15436824678) (lf 12349530278)) (node (lf 127007486189767) (lf 3162407) (lf 127007486189767) (lf 127007486189767)))) (node (node (node (lf 4765048839) (lf 1663051) (lf 3522881) (lf 4765048839)) (node (lf 1400995) (lf 118761685926086) (lf 15033630744) (lf 1400995)) (node (lf 96768768688270) (lf 128108608413863) (lf 131953878499386) (lf 96768768688270)) (node (lf 172627352576042) (lf 139104933028053) (lf 128658296356966) (lf 172627352576042))) (node (node (lf 13624500363) (lf 14832771277) (lf 3359083) (lf 13624500363)) (node (lf 88858040197222780681601030) (lf 136904298930377) (lf 12215148598) (lf 88858040197222780681601030)) (node (lf 132503030849681) (lf 136905372803241) (lf 15436636262) (lf 132503030849681)) (node (lf 175926222979120) (lf 2072795) (lf 175926222979120) (lf 175926222979120))) (node (node (lf 1204243) (lf 123709085573325) (lf 3375481) (lf 1204243)) (node (lf 12416524425) (lf 121510733389981) (lf 105564793733166) (lf 12416524425)) (node (lf 12685058227) (lf 68726792478765) (lf 1786070) (lf 12685058227)) (node (lf 1646787) (lf 3350935) (lf 1646787) (lf 1646787))) (node (node (lf 120407060603027) (lf 133605092925651) (lf 102264245534736) (lf 120407060603027)) (node (lf 12685025453) (lf 8634112179769926238370) (lf 13825916982) (lf 12685025453)) (node (lf 66524816023607) (lf 132506990739632) (lf 16644784248) (lf 66524816023607)) (node (lf 127008023109831) (lf 3440943) (lf 127008023109831) (lf 127008023109831)))) (node (node (node (lf 13356032135) (lf 113813212455051) (lf 3211591) (lf 13356032135)) (node (lf 1417385) (lf 14430126278) (lf 133051108442136) (lf 1417385)) (node (lf 35737416622125) (lf 1908841) (lf 14362869824) (lf 35737416622125)) (node (lf 68723839311931) (lf 9298276040562678857908) (lf 138553901154406) (lf 68723839311931))) (node (node (lf 113809185431687) (lf 15906480269) (lf 3539307) (lf 113809185431687)) (node (lf 100617059360903) (lf 121510733439179) (lf 1753123) (lf 100617059360903)) (node (lf 1466419) (lf 1925227) (lf 16644595832) (lf 1466419)) (node (lf 106115490054304) (lf 1990843) (lf 106115490054304) (lf 106115490054304))) (node (node (lf 12013756563) (lf 132505178595529) (lf 3473785) (lf 12013756563)) (node (lf 58827831894059) (lf 123709890863261) (lf 14631157806) (lf 58827831894059)) (node (lf 16443187381) (lf 132507057627309) (lf 15436791910) (lf 16443187381)) (node (lf 1876169) (lf 3547567) (lf 1876169) (lf 1876169))) (node (node (lf 106113677893785) (lf 133605092909203) (lf 14630912016) (lf 106113677893785)) (node (lf 15906349229) (lf 860261) (lf 126456051843126) (lf 15906349229)) (node (lf 66524816023577) (lf 1666395641519816754) (lf 15436873830) (lf 66524816023577)) (node (lf 8486430125394151096454) (lf 3473719) (lf 8486430125394151096454) (lf 8486430125394151096454))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ce240812709c1 0x135e093812d09ad 0x135c23a812508f1 0x23c049831088eb) (w 0x135e10781e688f3 0xfda2dac4730859 0x161a218c43108ba 0x103a2dbc57f0642)) (q (w 0xbc02345b988e6 0x10412d824e8b77 0x105e1ef84168b7b 0x104c2dfc45d08b5) (w 0x116c22e84448b83 0x171609681b68b87 0xe822e3c47307e5 0x116c1d245c98642))) (q (q (w 0x16d422b445b87b6 0xc842e4830f0b97 0x173e23984028b9b 0x27420e842907d5) (w 0xf7421943eb83aa 0x10a622f8315083b 0x5b21f9c5b907e5 0x34419e45b982e6)) (q (w 0x135e11884d68ba3 0x87c00a45d384a2 0x17560f681f903ce 0x11022ebc4730881) (w 0x176e08285d98b8e 0x94a2eec125036d 0x37c08345d38ba6 0x6c60cf81b08bbf)))) (q (q (q (w 0xdda1cfc15f073d 0xa722f0c37b0472 0x10b2103c207041e 0x170c1b645d78bae) (w 0x178e1a88321074e 0x103a2f2c25903cd 0x30418d45e78b9e 0x17ae13082f08bd3)) (q (w 0x17b629684c10029 0xff22f7c3e108cd 0x11ac20843db87b6 0x1e400a43fd88d2) (w 0x11ac20245f180ee 0x14bc26180148be7 0x146c25c80148987 0x131c29980148a5f))) (q (q (w 0x17d612e81e6898f 0xbb417882dd05b2 0x17e60fb824a8bef 0x79a2fac2cf0be9) (w 0xa5a16cc2dd05b2 0xf741fc45fb84f6 0x17f620a810907f3 0x14742ffc25703cd)) (q (w 0x17041d246018a4a 0xdc41ef844a8c07 0x13d425b80148c0b 0x13d61ef83fa896f) (w 0x147c27c81770acd 0x11a623584688c0f 0x2aa304c12f0155 0x752260c55d0982))))) (q (q (q (q (w 0x134c055460b8836 0xf5c1f644d38b2a 0x4cc30443d7813a 0x182613e829a87db) (w 0x183604a809902e1 0x183e0e681d1053d 0x157a308c1350379 0x11a309c563065a)) (q (w 0x1856128824b0062 0x79a30bc1cd0401 0xbbc12581cf0466 0x46a30dc2570c33) (w 0x67425a461d8182 0x3d408a44b5833e 0x187e130813106f2 0x52310c3210625))) (q (q (w 0x52306c60f0c1a 0x160225ec529097a 0x1aa294c58505e6 0xd6c1a6406b82b2) (w 0xa6a072c21d01ca 0x31a0acc2a704f2 0x84419d42a7812a 0x53a1adc37906ee)) (q (w 0xeb2311c15b070a 0xdea312c3050612 0x111a313c20f0426 0x8e41b3462987ba) (w 0x11cc21b4367860e 0xe9a315c457086f 0x65a316c36b0b86 0x642317c1a101be)))) (q (q (q (w 0x6da0c8c09f014a 0x117422746318bfa 0x1176239844c889f 0x6ca010c1f90041) (w 0x10dc233447387fa 0x110231ac3410c67 0x17bc226463788ba 0x17be0ae81ae889b)) (q (w 0x18b231cc30706c9 0x1162316c3510642 0x179c0ca463b88d2 0x117422b463d8366) (w 0x190608e83788c7f 0xf8418f842d0621 0x41c1f981b4885b 0x1916091819f0c87))) (q (q (w 0x10ba22dc45b08d9 0x11a422146478be6 0xe061c783808887 0xfd2324c0ef01d5) (w 0x1936202864b88d6 0x193e0ba81770941 0x6f22f3c5e7032d 0x2840d7c13b035e)) (q (w 0x5140cc4651813e 0x1956059810a8ca7 0x12aa1efc3df0815 0xc0c17c440b8342) (w 0xf741ff42f98136 0x195e19083a687ff 0x105622383dd0829 0xa441cd4447836e)))))) (q (q (q (q (q (w 0x109c23183e48737 0x112421e4659813a 0x45a32ec4090cb7 0x45a07bc0f101ee) (w 0xffc219465f819a 0x194a1ffc31502d2 0x65a219c3150c8e 0x10e2323c3450cba)) (q (w 0x19741a1446b88d6 0x97c1284653832e 0xd8e1b983628cbb 0x10e22ecc5d9020d) (w 0x10e61a381070c96 0x9cc20d8463084d 0x118c21041d583aa 0x10861c785548837))) (q (q (w 0xbc4213c2cd0be9 0x98417545f585da 0x198608e81188c97 0x149a331c35107a1) (w 0xa8c0f3466582f2 0x199e14f829b03da 0x89410d801504fa 0x12e4292851b0a42)) (q (w 0x19ae11285208cd3 0x19a628e86690a3d 0xaa4336c1ed0539 0x19a633485228cdf) (w 0xaa40f3821b0a41 0x7c14e829f0512 0x149428d86690a3e 0x148a334c51d0a46)))) (q (q (q (w 0x146c12682070c02 0xa7c144801b0cd2 0x19c628f801f053a 0xd441b746738a3a) (w 0x19d60fb825286df 0x147428d825d0c01 0x79c16782ea8c03 0x92c13a81ed052a)) (q (w 0x19e6016824e8cef 0x146c13a86010ced 0x79a33bc51d0a4a 0xb3c0f3467b83da) (w 0xb40f682c90cfb 0xbaa33fc24f0496 0x1a0e1518681859a 0x22c0678041018d))) (q (q (w 0x17c177824f02da 0xab416782c90be2 0xa7c14d866703ee 0x31e341867f002a) (w 0x19dc06382570ccd 0x19cc28e85230a42 0x12e4292851b0cd2 0x146c33340c78a3e)) (q (w 0x19a612b851f0a4a 0xa6c339c28f03cd 0x148a103c237040e 0x19ec12542378cd2) (w 0x19a634182c9059e 0xedc1e085e106c1 0x17c4167803b0482 0x1484341866903ce))))) (q (q (q (q (w 0x92c021804103da 0x27c06680d1049e 0x149428d80cb0192 0x17e429180c70972) (w 0x9322f8c51f046e 0x8dc2f8801b003e 0x19bc28e42378a3a 0x19a60f6824a8be3)) (q (w 0x8dc28f86770a41 0xf1429042378a46 0x45c1a5803701d6 0x27c06682370972) (w 0x12e40fb80cb0192 0x147400f80c70a3e 0x31c124851c818f 0x86c0f340c7846e))) (q (q (w 0xa5c291851d0546 0x147c292851b04fa 0x5429080c7046e 0x12e411b80310197) (w 0xaa429146778a36 0x19dc290827d052e 0xc400a80c70a3e 0x19de28d84b9046e)) (q (w 0x32e28d84b90195 0x148c28e860104a1 0x32c0ee8677018e 0x19c428e82370cd6) (w 0x35419d40c78a3a 0x79a065c37506f2 0xa7a06ac2a30552 0x199c291423783f2)))) (q (q (q (w 0xa7410a80208cd7 0x9f42ea81e70a5e 0x12e4292851b04ea 0x146c335821b044a) (w 0x147410d80c70a4a 0x85613083788043 0x147a15bc2b703cd 0xe92010c5210042)) (q (w 0x35414c44b98c7e 0x149428d82bf0a3e 0x148410d80210492 0x175609f81708533) (w 0xa6417580d50a3d 0x149428d85210436 0x14742918021048a 0x84125851c8043))) (q (q (w 0x147c14f82750c02 0x172c18842998a46 0xa64290466b8cae 0x19c614581e68533) (w 0xeac1d8815f0739 0x79c2f8851e82bf 0x149428d82cd059e 0xc341a145f18a42)) (q (w 0xfd421e836d020a 0xf841ec83dd0882 0x65c20184050812 0xc3606f81a106a2) (w 0x13ca1ecc2950a3d 0xab4246817100de 0x147c030805f0536 0x93c00e802d0a5e))))))) (q (q (q (q (q (q (w 0x147414c8021018e 0xb241ec82ea80c3 0x8429080610be2 0x19841b840218532) (w 0x95c13a866680c3 0x147c290851d0c02 0x148c01085250a36 0xebc06c83388043)) (q (w 0x18d41e840c78756 0xc36093830c8533 0x92a1e8c25d0bfd 0x18141fd43d984c2) (w 0x5b406782a687bb 0x9ac0f343e182e2 0x100e06f865287f7 0x1016177820f05d9))) (q (q (w 0x92a17bc30305ed 0x6041f6443d8446 0x13cc0a4816c89e7 0x9a417743ed87da) (w 0x180c0d944f38112 0xd9611d83648a37 0x9228ec3510681 0x6606b8019041a)) (q (w 0x79a012c07f037d 0xada06bc2b9056a 0x99c1fd420d8566 0xdd407d8364856b) (w 0xd7c0f342b786f6 0xa0a15cc62706ee 0xa7a1fdc3c10776 0x197c08d452183ee)))) (q (q (q (w 0x94400d86148a5f 0xd601a86788be3 0xcc605e83310635 0x17fe1b585d7061d) (w 0x18062e485c306d5 0xdaa200c4190801 0x74125441984aa 0x6840ca4603849e)) (q (w 0x18d613086028c0b 0x80232fc2a1052d 0x31a100c24b0c06 0xaac17546618556) (w 0x8ec11c82ea8cef 0x19ee190830e8cf3 0xc7233fc0bd0635 0x174418e41fb83f6))) (q (q (w 0x34419c45d18632 0x1a1618f83a08d07 0xdd2343c1f7052d 0x6141d74689865a) (w 0xbe60e982f88d17 0xbda02ec05d00d5 0x2640a7406b8136 0x31604a80c4829f)) (q (w 0xbea17bc3090739 0x74414142fb8136 0x3a604b80e88507 0xa02075c09701d5) (w 0x254064428183a2 0x3260e681fe812b 0x8a20ffc309073d 0x73c26b4229839e))))) (q (q (q (q (w 0xce61828338873b 0xd8219ec3050679 0xc1419d4361860e 0xe7e04c86228677) (w 0x19221cdc3090735 0x7441fd44d7812e 0x71e0e3821887f7 0x9ca047c08f016d)) (q (w 0x24407140b78392 0x7160e281ea81c7 0xd8a049c09305e9 0x183c10341eb860e) (w 0x86600883ec840f 0x186a139c60f0ccd 0xf5400042f583b6 0xd8e1f2809c8003))) (q (q (w 0x2721eac3e70139 0x11241f1409d87d2 0xf9623183ee87c7 0xf521f3c46307e1) (w 0x115404e43d588ca 0x62068000813b 0x5204dc09b0029 0x26400a4097812e)) (q (w 0xfa626480148133 0x521f6c4cd0029 0x132c00a43ef89a2 0x1e00380aa802b) (w 0x2aa006c00d0155 0x12ec05540118022 0xbf40e580928157 0x1ae0e9806a8127)))) (q (q (q (w 0x26a0e5c30305f5 0x14d4055409b83a6 0x7ae11c81ea8157 0xfb217dc53707d1) (w 0x14fc1f743e98a76 0x5629c801487db 0x92a17ac1e305e9 0xcec1bd43ef83d2)) (q (w 0xfc631c80fb013e 0x1c04c440d8196 0xca41f54099801a 0x141f04449864e) (w 0x118e10d820088ab 0x32a232c3bd09bd 0xc4114435d86ba 0x12ee128824b0453))) (q (q (w 0xdd41bd80fb0c71 0x132e15184dc8993 0x13360cf84150369 0xf32268c2770d0d) (w 0x17041d345358886 0x47418f8537836e 0xa7a29cc37906ea 0x7f414f453b84fe)) (q (w 0x79c16684de8b83 0x147230dc4d909c6 0xe3c17985c90c56 0x70c08e804c8c47) (w 0xbba026c17300e2 0x11a41e6407184aa 0x5fc0cf851a8c57 0xc8417985fe8c93)))))) (q (q (q (q (q (w 0x1a1c27484e506a2 0xa5c0f484db0c96 0xbac12a84dd04ea 0xedc27384ef0996) (w 0x13ac27684df0782 0x136427181e708ca 0x9c414d44cb8c36 0x139e29a836a89cb)) (q (w 0x1374274c2750535 0x79c26584df0566 0x1152265c4d909c6 0x7414f445580c6) (w 0x136618f8374803b 0x138e18f80ad0635 0x2da275c3510795 0x2de1bf837d00b6))) (q (q (w 0x8b6117822d0681 0x1d2275c38f09d5 0x82c18d405d80ba 0x136418744ef863a) (w 0x186e0fe829c89b3 0xbba333c1f503cd 0x84c264468d856a 0x4ac0be81b08d1f)) (q (w 0x1a3415182ec8257 0x76c19784c882fb 0xb5c16a81e68363 0xcbe0c281bc85af) (w 0x5c40b78155029d 0x1a4e19a81e68d23 0xabe15782a503cd 0x57a34ac15b05ed)))) (q (q (q (w 0xd641ba46978526 0x1a6e0cf81b48d33 0x1a760ee821102bd 0x38a000c0010849) (w 0x132a071c36307ce 0x19da1f3c1dd03c2 0xdc2118c2310466 0x28417b4425899a)) (q (w 0xad434c43398672 0x1a6623983ce899b 0xfba0d1c1a30365 0xd640f343ef842e) (w 0x1a860fb83188d3f 0x1a8e12582090401 0x31a352c1f90539 0xf3a1cbc1dd072e))) (q (q (w 0x2c418846a7871e 0x59c1d140b18652 0x1aa6119867282cf 0xdd2355c27f0535) (w 0xa5412546ad846a 0x1ac610e824a8d5f 0x79c12f83350991 0x19a612f86688d67)) (q (w 0x7dc2fc822904a1 0x1ad60f684ba8453 0x8d41f846b783b6 0x1ab635684c887e3) (w 0x13221f8c3f10195 0xef41dd84bb0416 0x80235cc25f03b6 0x8cc33846bb87e2))))) (q (q (q (q (w 0xa7c12482c88d7b 0x7ee06181fa8d7f 0x1742360c1f70539 0x312361c3190426) (w 0xe3c28d40c5819a 0x16ee02885ba8d8b 0x832363c1ed052d 0x6740da46c984ae)) (q (w 0x1b2e20a836e833b 0x68a366c043049d 0x179c34d417b82f6 0xb6c0f341a3833e) (w 0x16f216dc2eb05be 0x44406246cf843a 0x25408d40c58036 0xa3c33e452f8a5e))) (q (q (w 0x46426b811a8cfb 0xacc266820c89af 0x1b4613182ee899b 0x14da0dfc1a5037d) (w 0xc4a29bc1250642 0x2522e5c3a70b96 0x4741b746d381a2 0x116e0b9845a8dab)) (q (w 0x138436bc0ad0235 0x17562ea84fc8db3 0x175236dc17109f9 0x117408483830166) (w 0x1b76225844109ea 0x1362201c1a10805 0x100c204834f083a 0xef42c085290c5e)))) (q (q (q (w 0xfc226cc56b0782 0x1a5c1d546df8d1e 0x57c19c80c68d2f 0x18de31b836a8673) (w 0x2b409f81450db5 0x16d422e83110706 0xfaa36dc36b0882 0x131a1c8c3930722)) (q (w 0x92a1c9c043008a 0xf042b5425f84be 0x54c04e842287d7 0x2bc1a98355038e) (w 0xd0c1a3837d0706 0x13d421b845d020a 0x15aa04ec44b0882 0x14842ac40af877a))) (q (q (w 0xa7c2ac41538a8e 0x1914026852286a7 0x2341f185bf074a 0x99420484070902) (w 0x12b426c862f04aa 0x162424b854700ee 0xf1428780df076e 0x90c1f8404d8ad6)) (q (w 0xdcc07a8116811b 0x4c41ad43738c72 0x146c0104131813e 0x45c0b6821902e6) (w 0xdcc09880eb0a5e 0x13840d0840d048e 0x17c03b804d095a 0x17342c1808d0592)))))))) (q (q (q (q (q (q (q (w 0xabc1478587071e 0x14cc2be829b0542 0x7842c281ed03d2 0x15fc05785290b02) (w 0x7e4263815902a6 0x16242ac854706a6 0x15ac1e2850f076e 0xf3c0d084ac809b)) (q (w 0x45a046c2cb05aa 0x11bc27086290daa 0x6841a883cd0806 0x18bc36c83148263) (w 0x11c423383df0b6a 0x1564152829a82b3 0x50c19486588433 0x65418780b701ba))) (q (q (w 0xf7c2da845d032e 0x12b423884670342 0x15ec2b582d5011a 0x2361c78285098a) (w 0x13840e380df0871 0x182c08d811d0836 0xc7c19380ad06ee 0x15ec298830f062a)) (q (w 0x47434d8020816f 0x18bc2708117026a 0x2dc21a841707be 0xf3c1e6822f069e) (w 0x684098858302b2 0x1e401a84ad04aa 0x234164802d0066 0x143c10c8587071e)))) (q (q (q (w 0x8941db8589078a 0x1604294804d004e 0x7a40a9857f0ad6 0x2bc2c2854706a6) (w 0x1362b583c1050a 0x195c29181850b0d 0x16d420b84570b8a 0x2b40b98315086a)) (q (w 0x198a046c17102da 0xb242e782cb08ce 0x2de09f805f032a 0x107415885b7061d) (w 0x6540378409092e 0x2dc04684fd028a 0x7a41278043098e 0x14a42c0858503f2))) (q (q (w 0x54c2bf80af0782 0x143c0d0829b0542 0x12041db8589078a 0x1340f3821b0b7a) (w 0x15f42ac835303da 0x2362a3856b0a66 0x4c419283230721 0x23412a82470bfe)) (q (w 0x68432980db01ba 0x7a4262857b0a62 0x15fc294822b0b0a 0x16241a883c50a1e) (w 0x79c1db83c10b02 0x15641a981ed009a 0x54c05785330afa 0x131a046c5470ad6))))) (q (q (q (q (w 0xb5c164807900ee 0x1340f3821b03f2 0x15f42ac835303da 0x2de2b585470a66) (w 0xd44201808d09c1 0xf0429485810b06 0x12b40a9857f015e 0x16241e2850f016e)) (q (w 0x161a046c56b076e 0x113c158837f071e 0x6540378407092e 0xb2206ec559028a) (w 0x2b415b817100be 0x46e1878315063e 0x4442f083a90675 0x4fc0b8816d0172))) (q (q (w 0x46c21a83df032a 0x131c14d80dd09fa 0x93c26c84e10086 0x12b40d0808d04b2) (w 0x14a41e2850f016e 0x86c1db85890782 0x2bc2c2804d03ce 0xd4c0f481f903da)) (q (w 0x15ac2a385590afa 0x1360a9857f0a66 0xdb418881030685 0x236314841d0cb6) (w 0x4042d983dd0211 0x2bc02184e0815f 0x86c125825b04aa 0x2b400d82af098e)))) (q (q (q (w 0xc6418e86c3063e 0x14cc2a3857d0ba6 0xa542b5827504fa 0x2be1b4804d0ab2) (w 0x151c2be83930ba5 0x15ac13a827d0a66 0x2de0268559052a 0x143c1b780df0139)) (q (w 0xedc1e282550b12 0x89401e824b0b66 0x13142bd8547004e 0x138414a858504e2) (w 0x15fc2948581016e 0x9ec29981cb015e 0xfac2ac856b009a 0x162436e836e804f))) (q (q (w 0x13842c28271076e 0x2bc2bf85290b02 0x13413d85330396 0x16cc1f585590ad6) (w 0xb14125409d816e 0x6c01f809d04aa 0x9f42a38027098e 0x15642b5804d052a)) (q (w 0x14cc2a3857d0ba6 0x156414a856b04ea 0xb142b54027809a 0x19a42f2403f809a) (w 0x9c2c1803f0496 0x14cc2a3857d052a 0x15ac2ac804d04ea 0xdbc06f85d8804f)))))) (q (q (q (q (q (w 0x9c14e8558807f 0x16dc1a886da813b 0xf1419c85890a1e 0x9d4138857d076e) (w 0x15ac026827b0b0a 0x14a42bf85830ab2 0x7dc2bf83eb0b02 0x151c12a8259013a)) (q (w 0x9d40f3802704f6 0x15f42b58559009a 0x2b42ea409d8a66 0x113c08586550706) (w 0xd0c21f843b09ea 0xf141a7850f01be 0x138412085810a52 0x15fc021802b07d6))) (q (q (w 0x1a942fc824f098e 0x151c2be81e7013a 0x9d413e82710a66 0x15ac026827b0b0a) (w 0x151c33680270ab2 0x132013c0270ab2 0xb042b58027058a 0x322013c56b009a)) (q (w 0xae14f829b0412 0x1b2c34d404d84fa 0x3040b7409d825a 0x7dc01b852e815f) (w 0x65a01bc251049e 0xa2414e40b78c9a 0x64a064c1f9046e 0xc7206ec1070c9a)))) (q (q (q (w 0xbcc219410183ee 0x5b2081c0b301be 0xa9c05080cf029e 0xbcc1be411b8d22) (w 0x54e0f683388263 0xc7c1c6853506d9 0x162a0acc3b1075e 0x86618183050d42)) (q (w 0x8be14482950ba5 0x71a082c3f30209 0x5140c940018002 0x82c14e41c781be) (w 0x6c34842598426 0x48c34d425b8236 0xa3e31d83cc850b 0x1a7a0f8c1f10cb9))) (q (q (w 0x1b2417742a58c4e 0x185a157c02705da 0xd441e642b18416 0xb5e179837e85ab) (w 0xc0e01382ab0a85 0x18e2147c28f0745 0x8e61bb837b0472 0xc8e06980cf0229)) (q (w 0x24a12cc2590675 0x79a049c3d70856 0x10842a8432584f2 0x9a413681e6864f) (w 0xd341dd82f884d3 0xebc10986828653 0x1a0c1d84353875a 0xd4c17b829103ba))))) (q (q (q (q (w 0x46401780ea85ef 0x34c067809f0646 0x34e190836c819f 0xa7c2a14323824a) (w 0x75c15a81b086a7 0xcb41bb41d783ba 0xdb615a82ea86d3 0xea406c82130679)) (q (w 0x37c2e381068427 0xdf606f834286e7 0x1061318041049d 0x80430b82330975) (w 0x846108833c8723 0xe4e05380ff06b5 0xb221d4c44d0799 0x6f21e7c2cf0442))) (q (q (w 0x4520d4c12f0352 0x10c01b43d7805e 0x4661eb8118806f 0x8e41d682910549) (w 0xe340b142a58762 0x74c0e54163827e 0x74e07d81ea8397 0x1aa20f5c30706c9)) (q (w 0x74435e4365839e 0x266008809887af 0xe5a17ac1e105e9 0xc01b41e583ca) (w 0x8be0e8822e806f 0x118a15cc0a70571 0xbfc224439783b6 0x124001804a87bb)))) (q (q (q (w 0x12e05580988093 0x23a04cc0bf0d21 0x3d40754017802e 0x92a047c1150232) (w 0x83434540ab8562 0xf8e0ed863881eb 0xa9a1a5c34b022d 0xdda153c14f000a)) (q (w 0xcea1bbc305060e 0x13bc19e433b87c6 0xb2c038433d8636 0x3a607780e880e3) (w 0x3be2b2838f0ad1 0x92c1f1c2c30c95 0xfce15f829687d7 0x165220dc0d102dd))) (q (q (w 0x10762c98591071e 0xe46175829b0721 0x12a210c0c10679 0xe3c2d34147828e) (w 0x3b407144238b56 0x3b6149833881c7 0x10ae35181cd0495 0x9ec14d443385d2)) (q (w 0x10ee221836e8873 0xa7c30782090ce5 0xd7c1bc443f8536 0x83415982b50887) (w 0xcee19d82388893 0x88c21e81cd0401 0xea61d4837e887b 0xafe14b82bf0495))))))) (q (q (q (q (q (q (w 0x124c0f680d50539 0x123c24c82cd03ce 0x124424a8027059e 0x3400380148897) (w 0x42200ac58d0022 0x5240b544318862 0x113e06f8646889b 0x118e00780130985)) (q (w 0x19c414d446f8012 0x13e403784928903 0x996132837a891f 0x111e09284470645) (w 0xeaa0b5c18502d5 0x155a184c309060a 0xf0417143ab85a6 0xdb41e484c90756))) (q (q (w 0xf640f3820b0412 0x8262ae852d056a 0x3aa105c3c10aad 0xe5404940f381e6) (w 0x752049c3cd071e 0x11cc1e641d5850e 0x19ec00b8310872b 0xd8c2da83e50642)) (q (w 0xd8e3158410802f 0xde21d5c32d0759 0xf321d6c47d04de 0x8221f2c3430c66) (w 0x984296820103ba 0x8062e7819483bb 0x8260a2819f0c79 0x88c2ab44738aca)))) (q (q (q (w 0x98c17844978a86 0x1594104851e8933 0x27423e420989f2 0x1aca256c25504c6) (w 0x9843258397059a 0x672262c52d0aba 0x12a4331812d07fa 0x21404082cb08fa)) (q (w 0x158c25682f105d6 0x150c2ab82bb098a 0x181c0ba8493004e 0x147c0cf83c908e6) (w 0x192a040c4f9067e 0x1b1434c82a10596 0x6762b283c901de 0x11f404284990a85))) (q (q (w 0x184c1a88159025a 0x155a042c2bb0762 0xc2c042412d877a 0xf042b08081004e) (w 0x181c0ba84930aae 0x13e4096820902e6 0x206285851f033e 0x1302042c2cb05d5)) (q (w 0x6342604159834e 0x5d60e081c3034e 0x960d281890049 0xe5a03fc07f02ea) (w 0x2b408a417584ae 0x4cc09784c08313 0x562012c07f004a 0x1c4331407f834a))))) (q (q (q (q (w 0x173c314846706de 0x123c04381950812 0x47409a8563004e 0x1fa0acc4f9028a) (w 0x20c0e081c3019e 0x5a4078818880ff 0x7040e181730bde 0x33c043848e819f)) (q (w 0x1fc0ca840707b6 0x5141e48159004e 0x158428584f90aca 0x12a4012848e80ff) (w 0x155c1e0807f0342 0x96040850b025a 0x74a03fc3b70aad 0x20617783d3076a))) (q (q (w 0x96012807f0ad1 0xa941d882910571 0x158c30983690756 0x33e2af852d0aba) (w 0x3c6303812d0411 0xef42b081c70ac9 0x1a6c20785cf0782 0x8342624159833e)) (q (w 0xcd4196843d072e 0x158c23e826f04ca 0x56408e81250246 0x9c07885430aae) (w 0x13e4285852d0aba 0x147c2b4802509ba 0x158c309826481e3 0xdd4150868482b3)))) (q (q (q (w 0xf34165834f0c96 0x173c2df84670d4e 0x6261308193080e 0xd3c1a882150ac5) (w 0x49c01f8560831b 0x98c2b1847d0782 0xb4c177825504c2 0xabc167820c807f)) (q (w 0xaba0cac0890932 0x15820d2c08305a6 0x119c1e683c1031a 0x3740c9811d0b9e) (w 0x20c01f4193828a 0x155c0c981a10952 0x15942b480ef0a86 0x33c0c7848e807f))) (q (q (w 0x41c085811d0166 0x66427c840907f2 0x372067c4f9028a 0x12a423e81a1024e) (w 0x150c2ab81a5032a 0x157401f8567019e 0x15940a285690a5a 0x82c2b0403f89f2)) (q (w 0x9c096803f01be 0x3c401284dd0a16 0x224368402580fe 0x33e15082ea807f) (w 0x3760da8373081d 0xde41bd835f0d25 0x464075811481e3 0x36606c867e820f)))))) (q (q (q (q (q (w 0x63e2b181250c85 0x67c0d98173015d 0x98435c86ba8327 0x14b42ae83bd0a8a) (w 0xc3c10283a0834b 0x8b41ab83dd03aa 0xf34143805b0286 0x16fc09882d70d4e)) (q (w 0x16d421b845d08d2 0xbcc20784110826 0x85c165829880b7 0x63406b81dd0c96) (w 0x150c296855d02ea 0x4740bf84930aae 0xbcc02d869b0366 0x14ac0d2856501de))) (q (q (w 0x67c01384bf0ab6 0x159c28f850b0ad2 0x35e10585610abe 0x4ac2338129002d) (w 0x16c1e6817b0d36 0xef42b280ef05e6 0x35c2b183510aae 0x14ac2af820b0ac2)) (q (w 0x67c0b284bf0ab6 0x159c28f850b0ad2 0x192c2a14017804a 0xc7c2b183a10542) (w 0xf342f482cb06a2 0x159407781cb0d4e 0x82c2b08557077a 0x104420984690b7e)))) (q (q (q (w 0x9426e80170326 0x142c2b4819f004e 0xeb200bc5670a3e 0xd3c06e811d0246) (w 0x147c285819f004e 0x119c049837c80b7 0x173c090811f0cb6 0x67c0cb81a30812)) (q (w 0xc8a02dc05b01be 0x4941a8869b082a 0x142c2af81a50ac6 0x159c2b480270a3e) (w 0x24e1dd8561002e 0x147c25f855b00b5 0x24c185818f0a16 0x67c1dd856101be))) (q (q (w 0x159c28f850b0ad2 0x4fc0b6405b802e 0x6740c4809382e6 0x147c285819f004e) (w 0x37c2a180250aca 0x16c077820b0ac2 0x142c2b48567002e 0xd441b1869a81af)) (q (w 0x158406b8563024a 0x5c02d80ef0416 0x142c2b4819f0ace 0x12b404240178a3e) (w 0x83426285630cc6 0x67c296855d02ea 0x2ba02dc5610ad2 0xb2c17580858426))))) (q (q (q (q (w 0x184c1968663095a 0x11a402d830b0bd2 0x15a40cf80270822 0x72c2b0851f0a16) (w 0xec206bc025077a 0x83423380ad085a 0x5d402d816f05e6 0x6cc0c981730abe)) (q (w 0x155c1de856501ae 0x9c296855d0a86 0x147c2858569033e 0x9400b820b0ac2) (w 0x112434080f080b7 0x37c0cf85e681af 0x18e206ec5690ac2 0xde406b830b02ea))) (q (q (w 0x11f42b1826f02b2 0x1a6c142811d024a 0x14b42ae854301ba 0x16c26e85690aae) (w 0x147c28580170416 0x2e40b74017804e 0x5e03f801680b7 0x2de06f80b70bbd)) (q (w 0x123206bc18502d9 0xc4a06ec64f0cca 0x5ba078c0b30862 0x1dc25e40bd817a) (w 0x4c17d411f80f2 0x1740b64121801e 0x284052813c80bb 0x153c093847a814b)))) (q (q (q (w 0x3f607e81bc8247 0x7dc10c86c30539 0x7c08d41298616 0xc6200fc4550d22) (w 0x1c1f0412b860a 0x73c2e940078096 0x12ea09ec1f70cea 0x7dc2fc8379046a)) (q (w 0x56613d85208287 0x2960528161065d 0x58631282f702dd 0x5960b682a702dd) (w 0x166c2cb838f05a9 0x6ba0bdc5990b3e 0x18bc2574189813e 0x63600684d3002a))) (q (q (w 0xe5a0c7c1df03ad 0x7640ba419383b2 0x65e1bb835a82eb 0x38a0cec1df0d39) (w 0x7240ea40918122 0x6560ca802681c7 0x5820cec20f0339 0x2da052c0f5014a)) (q (w 0x49c05b40f58342 0xbb41cd8080816f 0x34c2e185c88103 0xd4417983e481a7) (w 0x15942b185610abe 0x5ea0d1c0ef0ad2 0x65a0bdc59f0342 0x1c41b541978676))))))))) (q (q (q (q (q (q (q (q (w 0x11a4314819b0cc6 0x47422c845f0382 0xc841a885e3074e 0x19441c9819680e3) (w 0x41a0cdc1350c22 0x34611c819701a2 0x7a41b785d70629 0x41e127825304aa)) (q (w 0x6961c782f30751 0x3360b780cd02c9 0x596289817b0961 0x43e194810f049d) (w 0xdea05ec1830179 0x6fa0bdc13b0836 0x9842f841818302 0x79a0d3c1f70202))) (q (q (w 0xf0416682cf031e 0x2840c18188835f 0x6260c1805a8143 0x12a066c0cd0385) (w 0x2040e0404b8352 0x5b2040c2e10356 0x3ec1b341a9829a 0x10c08b8329049e)) (q (w 0x1d2073c0e7044e 0x18c348406580ca 0xe240b8407582e2 0x41608281b48357) (w 0x32a0dac35d03cd 0x92c0ed81e3046a 0x55c1e941bf8976 0x5b20a7c14f02b6)))) (q (q (q (w 0xf14348415780c6 0x186a0adc005077a 0x56a0e0c0270556 0x17d4013415b817e) (w 0x6140ca80a48387 0x15742a18017004e 0x2941f18634814b 0x15740048175041a)) (q (w 0xef4013854302b6 0xf040e581fb076e 0x2961e28543077a 0xb3c1b683b70671) (w 0xc2413a81f503ce 0x70414d8439053a 0x9c00480a50556 0x15120cac557014b))) (q (q (w 0x654155829d03f2 0xfc2052c027014a 0x18d413081f1076e 0x6840d14195804e) (w 0xf0425483b70ad2 0x5cc31641a38a16 0x33415082550ad2 0x6040e182ef0102)) (q (w 0x37c0d182d30106 0x6542af850b0ac6 0x2942b3855d0012 0x5c1e0856109ba) (w 0x7ec1de8543004e 0x150c1e083bd0396 0x6c1de86908103 0x2060ad80050102))))) (q (q (q (q (w 0x202066c35101a5 0x96c1264081878a 0x23422f41818436 0xc842e482f306a2) (w 0x16442c78595083a 0x132c2c9858b0b1a 0x236150802701aa 0x1404682570301)) (q (w 0x19bc1de80a50012 0x2040fc829d004e 0x2fc02284d6811b 0x199a001c003011a) (w 0x35414d829d04ea 0x34a046c009004e 0xc9c2aa8351024a 0x2fe150854d0a9e))) (q (q (w 0xc9c2aa81230199 0x84279854d0a9e 0x2fe01382a1017e 0x2fc14d801f0539) (w 0x136c2a580a50aa6 0x152404682cf0132 0x1401383b70006 0xe1e283bd0102)) (q (w 0x20411b82c50c69 0x18bc2534099804e 0x17cc2a685090aaa 0x9c041810907ea) (w 0x5fc31840bf823a 0x178408e80bf0042 0x1a4405680bb04b2 0xedc3468553000a)))) (q (q (q (w 0xab424880a5077a 0x23416781e106da 0x20401380090a92 0xf14001809909b6) (w 0x72c18e400382b6 0x30c2e081fd04f6 0x180a001c0810006 0x206004802707a2)) (q (w 0x155c001c3c10005 0x15e4186847e811b 0x15cc2b8850d0956 0x2340d582368133) (w 0x29400d822e814b 0x2340fc829d046e 0x32400282370506 0x15b404680030a8a))) (q (q (w 0x178c2bc40038006 0x6fa002c5730ae2 0x2dc23f401b83f2 0x2362b884df0a1a) (w 0x224046840b0a19 0x262046c0270106 0x9c04682ef05be 0x2662bc84df0ae6)) (q (w 0x29601382d905d5 0x95c1e8827704e5 0xaac15181fe816f 0x9fc35581a90716) (w 0x1b3205dc027029a 0xe240f383e1043e 0x1205fc60f04ee 0x264010847502fe)))))) (q (q (q (q (q (w 0x12541278043007a 0xaac156821f0aee 0x2fc14d82730542 0xeec03580bb0986) (w 0x15b405b83bf0766 0x183c001856f0ae6 0xef42ab80270cde 0x111a002c3bd0a8a)) (q (w 0xc94139409986a2 0x197a05dc66f0026 0x4c41d081e904e2 0x16d422e85bf0cf6) (w 0xc84179846708da 0x15bc3118574817f 0x2fc27540c38ae6 0x165420e8593019b))) (q (q (w 0x56e2c785910b1a 0x2fc1e541818b16 0xd442c8841d0b26 0x9c409841958b2a) (w 0x6a627483388347 0xe3c098863f0b91 0x9c15082ab0aa6 0x3361c780cc8357)) (q (w 0xa5a0e0c12708fd 0xf4405241a38346 0x10620e3c02703ca 0x85c22f842b0c52) (w 0xd4415086230b92 0x24c14741c98642 0x20c25481a1034a 0x5c28581c90386)))) (q (q (q (w 0xd4419080ef0aca 0x158c2b085690ace 0x14b42ae85430abe 0xf041e28005004e) (w 0x17c2dc4093876e 0xb422b860d0cae 0xa5433d82c90b6a 0x86c127824b03d2)) (q (w 0x16542d780d505e6 0xc01385410b4a 0x3be15083b70782 0x5c40b980ad0b95) (w 0xb4306805f02da 0x92c0f482950592 0x9c06a821b049e 0x17320e1c2a10006))) (q (q (w 0xbcc31181c987de 0x74e2c8858d083a 0x7560e681cf0495 0xf0407781d30386) (w 0x3be19082a1076e 0x165420e83510c01 0xf420e1c3210b1a 0x9540e181d78c1e)) (q (w 0xa841db83c101de 0x2077c0270546 0x10bc235851d00da 0x2b4329831501c2) (w 0x17c25981710342 0xb41f6805700ee 0x92c0f482950592 0xbcc115821b049e))))) (q (q (q (q (w 0x14641a883d101aa 0x14f429f85ad0942 0x164c2d885a3099e 0xf041e2800301de) (w 0x9c15182ad076e 0x16540e985928003 0xb9412581cd0cfa 0xedc1e080010586)) (q (w 0x601382a90542 0x5cc05684290749 0x183402f816d02e2 0x7a414a86bf005a) (w 0x35410d824f0496 0x7541508003004e 0x3c00983e880af 0x19f41e8805680db))) (q (q (w 0x108c2d382f300da 0x42c785a90b42 0xa8c1db83c10006 0x5b2000c0270552) (w 0x1dc02f816508b6 0xa5435f802d0c1a 0x35410d824f0496 0xf041e28003004e)) (q (w 0x166c1c7858b0542 0x7541db859f000a 0x162c090867d07a2 0xa8c15480010b3a) (w 0x24c0028003004e 0x49c08b83e68003 0x24a02bc027023a 0x12ba036c00109d2)))) (q (q (q (w 0x139c29281a10106 0x120c1908351013a 0x16342ca8511083a 0xf42070c0270b1e) (w 0x95413180e100da 0x401382ed05d6 0x141e283c1076e 0x7440e6829680db)) (q (w 0x7b40ad81e681df 0xb3c16682c1052e 0xedc1e080270596 0x1b5c1f3412181de) (w 0x12cc02b8403020e 0xb2404182470066 0x27413a8527052e 0xf441a882f3044a))) (q (q (w 0x16b428c83ed090e 0x164c2d885a90b46 0xbb4036825504c6 0xc013812105d6) (w 0xedc1e083c5000a 0x24c00080ef0c12 0x59402b843a80db 0xb2412380790066)) (q (w 0xf442428275052e 0x9c175825504c6 0x165c2c580ef078a 0xedc2cf85990782) (w 0x1b1c0f34057844a 0x15c16782cd0582 0x1b42ce858b05f6 0x9c000860901de))))))) (q (q (q (q (q (q (w 0x604980050006 0x142408f81a1094d 0x188c13882170592 0x68a02bc2a10356) (w 0x17fc22081e908ba 0x15c175825506d6 0xd4405f82cb079a 0xc84179838f019a)) (q (w 0x15342a885550aa6 0x24c000854b0a9e 0xf140028003004e 0x5a000c3b70782) (w 0xe640b08057830a 0xbac12e83d1018e 0x14b42ae8175041a 0xedc1e28005004e))) (q (q (w 0x13a41e8406d8002 0x19dc18480ef00f3 0x4013806d0556 0x834055815e80db) (w 0x9c296855d07a2 0xa5c18481528127 0xb0416180930556 0x9c03682cf059a)) (q (w 0x41db80050006 0x24e1db81a880db 0xbac055c2c10535 0x15241818093033a) (w 0xedc000806d0a86 0x19aa000c005004e 0x1d40b680ad02e6 0xa84190828300c6)))) (q (q (q (w 0x155a031c0270546 0x37c286406d853e 0x36c0dc811709be 0x8d4124834707a6) (w 0x12a049c545042e 0x18340a4804700b6 0x2c08d404b82da 0x24c127804b0086)) (q (w 0x5cc0bf8021007e 0x16d423584570cae 0x173433d838d085e 0xf44177806d03d2) (w 0x15b42a2800301aa 0xab424a82a30542 0x15c41798063004e 0x15bc1dc8575076a))) (q (q (w 0x1ac42b8403f8aae 0x155c13882950262 0x67c23b404b8a8a 0x60c01086c50b8a) (w 0xc02380e50022 0x137a02dc00b02e6 0x22402080210a6e 0x554348824f00b6)) (q (w 0x5c41e1821d02e6 0xbcc056857102de 0x1b40f485cd0c42 0x105c2da845d0096) (w 0xe3c1d0846108ae 0xf4401f82ef0af2 0x9c15082a301aa 0x15b42a2855705f2))))) (q (q (q (q (w 0xc8400184630aea 0xa742ab403f8ade 0x40028573007e 0x5b40ae800c8097) (w 0x53c1e980b901ee 0xa3400f80750986 0x15b42ab800304f2 0x91c2ff834f0536)) (q (w 0x15c4179804b03d2 0x15d42ab83b9076a 0xf4412a856f0642 0xc231854505d6) (w 0x42b9803f0ada 0x4c2006c027000a 0x46a00fc3510c6e 0x7c2b883c301ce))) (q (q (w 0x155c13882790986 0xf4412a856f0642 0x15142b9803f05d6 0x15b40018463004e) (w 0x15d40068579071e 0x15ca006c0050002 0x3414d401f8382 0x155c0028573007e)) (q (w 0x3a402a400d8002 0x640aa805b0082 0x1884056816f02e2 0x105c2da802f012e) (w 0x118422b81e90652 0xbd411d823d049e 0xb9c06a83650742 0x9c15082ad05ca)))) (q (q (q (w 0x661c783210006 0x19e403a81130651 0xfec12781e708aa 0xf0c01383d70516) (w 0xf0c00c802f8536 0x15e416580cd0ae2 0xc231800d05b2 0x15b42ba80270cde)) (q (w 0x155c2b785450ae6 0xfe00282f90002 0xf44020c28b0535 0x15c41e18019007e) (w 0xb2c16c8579019a 0x15cc2b782f9001a 0x151433785750ada 0x118c01380050aae))) (q (q (w 0xa6a006c0030002 0x19840e38339051a 0x118c00685770556 0x155c2a2856d0cde) (w 0x1400180270002 0x10cc24b86de8003 0x64c2ae852d041a 0x162ab802704c2)) (q (w 0x10ac33e84970d1d 0x157429685eb05de 0x155c01382610326 0xac400283ea801b) (w 0xf041db84c9001a 0x98400185570326 0x6d2002c001004e 0x1ab2006c2a30552)))))) (q (q (q (q (q (w 0xfca00cc3f1060a 0xfe0f3866903da 0x12e26483050819 0x3613082ab0019) (w 0x984006866f0149 0x15b40028001004e 0x12a02ac00308c6 0x6fc0f680cb0476)) (q (w 0x18e2dd837880b7 0xf840b8811101a1 0x1afc016860d00be 0x93c065829506be) (w 0x640f182cf07b2 0xc15582a90096 0x14000802704c2 0x1b61db83c1078a))) (q (q (w 0x1324334830503cd 0x3bc16782cd0586 0xf041db806d0c96 0x14000802704c2) (w 0x52c050800680db 0x60c0bd4007877e 0x1c1e381470127 0x24c0cb400787c2)) (q (w 0x1540418007026a 0x8ec177835906be 0xaac13082a90196 0x15b4000802701aa) (w 0x14001806d08c6 0xf403e808a800f 0x130c0d68069006a 0xc1df814d0296)))) (q (q (q (w 0xb5a01ec02705de 0xf42ba838f0972 0x840bf8579027e 0x4440cb403d892a) (w 0xf41f081710172 0x8fc2b8824f000e 0xd641af823b046a 0xaa406a85770196)) (q (w 0xa8415582ad0546 0x14000802704c2 0xc231856d0ade 0xb8a003c06d00aa) (w 0xadc19a82db0082 0x98400184630c96 0x17201ec56d004e 0xe1434a4041830e))) (q (q (w 0x104045868b01ae 0x93c1bc80510046 0xf40f082310cf2 0xadc19b833505b6) (w 0x15b4002826100b6 0x1b402a800308c6 0x4003864b0bd6 0x19bc017403d804e)) (q (w 0x1c325803d0776 0x14036856d08c6 0x401382610006 0xc141838374800b) (w 0xbe0028542800f 0x34408681110071 0xf6110811b0d22 0x106362819f0a11))))) (q (q (q (q (w 0x1562a8855502fe 0x401e82c70055 0x12f4007854901aa 0xef40138003009a) (w 0xf1401780050a8a 0x32c1ac835f047e 0xa8c15480d5036a 0x9c000867705d6)) (q (w 0x13425e800f0a92 0xc002802f0a8a 0xf606a80aa8057 0x12f4007802b059e) (w 0xc2a48545009a 0xae0178005004e 0x17615a80d509d1 0x151402684bd001e))) (q (q (w 0xbc00280030a92 0x9c000802b04ce 0x12a40d0844e8003 0x55a002c5690a16) (w 0xa2414082bd00e6 0x89401a82c88057 0x140418016805f 0x5a002c027042e)) (q (w 0x93a01ac0270112 0x150c26e8047000a 0x3642104005806a 0xac0178005015e) (w 0x1584361835103de 0xf041de85690396 0x158c2ae8003076e 0x155c2a18001078a)))) (q (q (q (w 0x13601382ef05d6 0xf14140805702ad 0x17f202bc557077a 0x137401085dd024a) (w 0x2b40608173030a 0x17b402f817102da 0xc02b802f0592 0x1574106821b0566)) (q (w 0x155c296802705d6 0x158c02685430002 0x7bc161824a809b 0x13416782cd03ce) (w 0x15742968557004e 0x42026c0010a86 0x5c09c81bb089a 0xd3c3568379062e))) (q (q (w 0x18540238005049e 0xf1401a85610aba 0xbc2f681cb0662 0xf041db81b10056) (w 0x13432583bd05de 0x150c2ab8001004e 0x4d400b40058006 0x30430f80eb022a)) (q (w 0x6c4015802f000a 0xf141db83c1077a 0x150c32585570002 0x16013804d05de) (w 0x11c0058281005d 0x1441de81cb0bd2 0x133411a837b049e 0x1a2419682b3041a)))))))) (q (q (q (q (q (q (w 0xc32582ef000a 0x150c2ae852d0aae 0x16013804d0002 0x63c0f7849704bd) (w 0xb4416782cd03ce 0x14b42ae804d000a 0x401385430aae 0xae09586c2800b)) (q (w 0xd60e5853b0135 0x3040a18051034d 0xd42e8817d0202 0x3541b2821b0d62) (w 0xc436082ab0552 0x17e40fb8251039e 0xc2c00180270432 0x1422018c0050002))) (q (q (w 0x1534253812301ea 0x4c25e40358aaa 0x72c2e8400f801e 0x136a009c27b052a) (w 0xf1405e80350842 0x20c04483bd0396 0x1360188001004e 0xef41e280410aa1)) (q (w 0x1554026802102fe 0xbbc1508553076e 0x9c17582ad0922 0x1061e08031000a) (w 0x79c0f982c1052d 0xb3c16680d5009b 0x9c2a4800f0082 0xc400280010006)))) (q (q (q (w 0xccc2fd86968083 0xb3c16681e703e6 0xc2433b80ef05a2 0x401380410556) (w 0x1060188545000a 0x36c1bc823f0071 0x13d4084810b023a 0xc6418f83a108c2)) (q (w 0x19dc2a983cf052a 0xbac06a82210542 0x1c0028003001e 0x15140208001004e) (w 0x181428440398062 0x4fc2f98057894e 0x6ec084816d07ea 0xd4c18b837b023a))) (q (q (w 0x136c0248039058e 0x2c34880ad0182 0x72c2a88555071e 0x15401080890782) (w 0xab424882a10aa6 0xf1433b82eb076e 0x3c002817d0a8a 0x400380030062)) (q (w 0x5b201cc0270082 0x1ab40dd82c900be 0x42024c27d06f6 0x5bc0a481bb0886) (w 0xd4c024831702e2 0x8401c84bd04fa 0xa840be855300aa 0x3541db82ad0922))))) (q (q (q (q (w 0x1c001800f05d6 0xcc41e280050cee 0x151401383c10396 0x20c02080010062) (w 0xf1428486490042 0xab424882a102fa 0xbac1db8555071e 0x1040038003001e)) (q (w 0x9c33b85530a8a 0xef40188551000a 0x6ba002c0310a8a 0x1514007800505a2) (w 0x9c0188041000e 0x79a002c0010006 0x3542a2826b09d2 0x150c001800f04ce))) (q (q (w 0x1401382610a92 0x5ac1cf83ae8063 0x4640c482110376 0x136c01080c10bd2) (w 0x423d8035013a 0x1554018854f04aa 0x72c2a683c50a12 0xba430484bd0782)) (q (w 0x15142a18027000a 0x37c08240398006 0x2b406084db024a 0x1424018854f0002) (w 0x15141e0854d078a 0x136c09284248083 0x10418d8119063e 0x2240298021033e)))) (q (q (q (w 0xc42a782550002 0x182425e83c50a12 0x150c013800505d2 0x82020c0030a8a) (w 0x11ec01c809d0106 0x1412a80270082 0x14242aa80310a9e 0xf040e5854d078a)) (q (w 0x47c01a40398a8a 0x2142f440358a8a 0x9a4164803509b6 0xaac1518013073a) (w 0x72c01c840505da 0x401383c50782 0x15242a18031000a 0xedc001800f0a8a))) (q (q (w 0x4e2a283bd0a8a 0xb9416782cd0099 0x15242a2800f0026 0x400180270a86) (w 0x9d41e84013800a 0x4a4155868701de 0x1401383c10396 0x418582190062)) (q (w 0x35436040358026 0xc10c803508c6 0x4c12b80010616 0xdba01ac027000a) (w 0x49c23e40398bb6 0x37c28540418ac6 0x137405680410072 0x2c019861d0d22)))))) (q (q (q (q (q (w 0x4c13182550002 0xc42b18005004e 0x4c11282c9005a 0x17c0b5402d8aae) (w 0x2b410b833d0592 0x40188039068a 0xdbc220843706a2 0xb42f6800504aa)) (q (w 0x10406f8017017a 0x4c13180010006 0x158c2ab8005004e 0xb2200bc50b0062) (w 0x90c30e84d70066 0x1374060831d048e 0x40098005002e 0x5e0e585610aae))) (q (q (w 0x37c01c80ad00e9 0x158c13182550082 0x9c002850b0062 0x30403a402d8026) (w 0x158400b802d09ba 0x155c2b483c50782 0x200bc001006a 0x1401382e50d82)) (q (w 0x14b42ae8426805b 0x14013802d0aae 0xd403f402d8026 0x56400bc02d002e) (w 0x1342016c0130002 0xb423183d101aa 0x418580030432 0x9c002801304ae)))) (q (q (q (w 0x600b812d002e 0x1bc248400389ee 0x9c17582ad000b 0x3a009c0030a86) (w 0x99c02e40098012 0x242a48543004e 0x5e14d8542801f 0x18a40b484e306d5)) (q (w 0xe0422984510802 0x21c002402d82f2 0x5a002c0270006 0x27423d826904ea) (w 0x9c17480050042 0x155400485490a86 0x3c2a782550a9a 0xf041e285090026))) (q (q (w 0xcac0714005876e 0x13ac1b5805905fa 0x1174234862906fe 0xe9422b845908be) (w 0x8ac1c78179005a 0xab406a85530922 0x1417682a10556 0x242a18549004e)) (q (w 0xd4412a8003028a 0x72c009800f0a9e 0x15342a883c50a12 0x161db85550782) (w 0xe0c22983df00ad 0x514041801704e2 0x153417985090006 0x198200bc02705d2))))) (q (q (q (q (w 0x11ec2a9838d04da 0x67c04e81a50752 0x150c01380170042 0x142400181450a92) (w 0xbcc2a7835104aa 0x18b200bc54d0a96 0xab42a9849102f2 0x5c17682a10556)) (q (w 0x3c2a780050a96 0x15542a6801304aa 0x9c1db83c50782 0xe00185510a86) (w 0x82002c0890041 0x86c06a400f810e 0x4d40684013839e 0x8420184d5002f))) (q (q (w 0xbcc03b8649094a 0x140425b848909fe 0xf041e283b70002 0x1bc24d402d871e) (w 0x2240cd80468063 0xce0b980dd0106 0x117416b806f0939 0xc401983a508ae)) (q (w 0x9c1c7802d028a 0xb61e083c5076e 0xb4282806f0941 0x1bc281402d8002) (w 0x40168031893e 0x13c4037848a805b 0xb61e28001005a 0xce283806f0945)))) (q (q (q (w 0x401782c9005a 0x9c31a82ef076e 0xd7c14a8003049e 0x92c065804b069e) (w 0xc00380130bf2 0xaac15083c1076e 0xb601382a9055a 0x19241ca81770911)) (q (w 0x3ec0de8021033e 0xd3c1b080ff0322 0x3e407e40358002 0x13c01d808b0322) (w 0x73406a824100f6 0x4c127824b0592 0xab415582ef0002 0x163a017c02f004e))) (q (q (w 0xd4017858b03a6 0xab415083b7071e 0x72c001802d0252 0xd601382ab0782) (w 0x40c04a808f09d9 0xd840f4809f01f6 0x4c01786030496 0x14142c9859d0b46)) (w 0xf141db8001006a 0x72c001802d0252 0xbe01382ab0782 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,183),(1,133055672705230),(2,123705863839808),(3,16175112400),(4,1687747),(6,5132046386344455527119172654457026),(7,123705863905344),(8,1026919682631073939),(9,68917073739274662092333259),(10,1053941280395296874),(11,5111781311226121239392990786871468),(12,623996742093032377856596467912),(13,5030634339535196750064063037956231),(14,118211594018951),(15,1080983767000424495),(16,1572928),(18,14362820790),(19,224),(21,9150666051479267909830),(22,73148904408240922182738128),(23,40213609544889837888589907981761404987),(24,133053122019442),(25,138550680158332),(27,7933036814229268979851),(30,68917073748282960858677442),(31,40047618309645917274807660441503367362),(45,343045836812815443503227091004199345455311),(48,111227632512647293469261904),(49,596758433233539810640071352454),(50,7969822201690033643656),(53,15705358563),(56,37388452282682859665617071945701589048),(60,564568668072133528260900937922),(64,1026937277166207111),(70,579421831964007943593706627185),(71,8744810635517526139046),(72,247606446115881703097323814922),(75,873792345753075846),(76,309521583996834513705014591535),(88,13208413748962376736809),(91,73450656270314461604733122),(93,8412728725739107090579),(97,4908937404823839196400982357114954),(98,100067437764751),(99,75264635363109006095352008),(100,118211795869831),(101,74962293209726508034818248),(102,532352000289206517292780544092),(103,123709823778905),(105,36574286196933771584536624),(106,8412728726839155589314),(112,2810231495336859317012993977851037083568496720),(114,8670987641972487217325),(115,76171182131349388753494155),(118,41875732793879927379801613684080050376),(119,14497276099),(120,3837386676579804250159),(121,1053944578862850186),(128,1040455773166624934),(135,584378731421040985658298343599),(148,9150666051479267893455),(158,69823878775441777262977166),(177,6936804533561962962995),(179,113643491678315715204898855),(192,5111781311528574073260274955771996),(198,52177310581188414626298540653699096623),(202,5111781311528168159257930807173212),(206,1135044011537080521),(223,614091105900292572028834799814),(225,41875712504040265234460353618252595280),(226,179225227747334),(227,5132066196407472442726687404785858),(228,4219253741310097792545858974842955),(229,16242262243),(235,8412728725739442675919),(245,1135037413930541228),(256,227053178150962),(259,1026942225505468625),(268,125908511481958),(276,70730683825120790760251596),(313,8412728725739308441804),(347,76171219020335037466517712),(351,66801232180508277658476742),(363,13651113095330943262770),(364,9335079445721964413122),(365,68917073725758914401157277),(380,16242229475),(388,16711983320),(404,1062978720112394410),(412,5111783787408652626005325860470984),(421,1058457524674879630),(434,1026942225639629000),(448,13651153631026661179442),(456,318542515306959186101561716760574479057030),(488,8412728724089973891266),(490,14499591230488700059682),(492,1085491219147604166),(493,3449143),(495,3547451),(511,31133455732197912253710374),(523,3547457),(531,68917073748282960456048834),(539,3383659),(543,1026942225505468620),(549,14832304152),(558,3383667),(561,14631329926),(562,16308879406),(564,3416445),(567,1786051),(572,196819561537571),(576,68916926151810173283926210),(602,1134992872366907451),(605,8634058125577939419334),(609,119856566452358),(626,14497275987),(628,120411020517589),(634,3547439),(656,127008023134415),(668,72846488431799447537066040),(669,133605092802707),(730,3383655),(735,3449209),(738,1441214007528062993),(740,13872496542763753201752),(741,36573843430029008950460454),(742,36574286196931022469922886),(753,309521583996834513706558095408),(761,3416379),(763,76472970819351584162988192),(764,1040449725382910154),(775,1761475),(778,7674777888649368436870),(780,564568667813843078033297686688),(783,8892344067255361183910),(784,13208413754460270542886),(788,3481969),(800,132506990542897),(804,37783396497488939070218265),(805,1085491220020134095),(810,1360143716006092842),(811,13872496541113814548536),(817,14020088508102268911676),(822,118761685901513),(823,123709488226505),(827,1121520017039089872),(829,13208413754460270772294),(835,1040450275608510671),(843,76171514204269013838307544),(850,118761685901447),(853,133605160050835),(855,8006855317922267128010),(858,70730204196260227071967433),(859,8634058129426297249993),(864,127008090284239),(871,1058459725644292241),(873,1049465169229701254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s878853,get4 s878853 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s878853 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x9c15680010061 0x92c0f485cc8063 0x145c00982f3071e 0x144428985150a32) (w 0xc415083c5005e 0xf040e580030252 0xcc013802d0556 0x9c15683b70002)) (q (w 0x4c16286ae8027 0xf1400080250006 0xb60eb80268027 0x162c2c781c30b25) (w 0xaac1518129005a 0x98412a82a10396 0x40098025004e 0xf041e283b70006))) (q (q (w 0x162a016c4e90027 0xedc01683d101c2 0x98c12a82ed078a 0x72c09480ef05d6) (w 0xc009864b0782 0x164c03c402d804e 0x9c00182eb005a 0x1e2016c01301de)) (q (w 0xbac077802d0612 0x9401380130006 0x92001c001078a 0x3141bc40138002) (w 0x40409e8229046a 0x427d40258bf2 0xbfc0598090805b 0xc541e683410052)))) (q (q (q (w 0xd0c0a28141061e 0xb5c0f4834f0162 0x15bc0df80cb05e6 0x10dc22e8469004a) (w 0xe9422b84590b6a 0xa8c154849502f2 0x9c32582a1055a 0x15b42a285570002)) (q (w 0x15d42bb838f005a 0xa60e580030ae2 0xe3c2a281c90185 0x15d42b782f30ae6) (w 0x9c0148129019e 0x15c42bb85450aae 0xb5a014c1cb0006 0x11742df831102ce))) (q (q (w 0xdac22084450b6a 0xd442b7832105e6 0x95413085730252 0x9c2b881cb0052) (w 0xe3c01685450aae 0xa600185750aee 0xbe0e7821d01a9 0x32c0e6835901a9)) (q (w 0xaa401785f907b2 0xbc36040318c96 0x11da019c0270bf2 0x45201ac6490b8a) (w 0xd3c1a480d3023a 0x84041803b0482 0x105c01383c3006a 0x9c17785c908c2))))) (q (q (q (q (w 0x92c0f48621015a 0x1b3c2e484570b6a 0x137c127804301ca 0x16d406a86210166) (w 0x115c0bc846303d2 0x172424a80810496 0xa8415682a3005e 0xb42b68557004e)) (q (w 0x15bc17c82eb0a8a 0x9c01885730066 0xe3c2b685450aae 0x15e401485750aee) (w 0x20423140318006 0x9c151802f01aa 0xbe2b685450aae 0x155c01ac6c10a89))) (q (q (w 0x125201cc003005e 0x9c0bc8177001e 0x95c05d400f805a 0x32404b403b804e) (w 0x39c07783d10076 0xee01382610652 0x137c01d82450695 0xdc41a7811d003e)) (q (w 0xe8c22f862906d6 0x15b42ab82ed001e 0xe42b78321005e 0xa412a826304ae) (w 0x15dc2ba8579071e 0x9c01882610ae6 0xd2014c0030a8a 0xbe2ab80270556)))) (q (q (q (w 0xbc063828d04e5 0x3bc1e88257033a 0x9c2b685570556 0xaac33b864b0a8a) (w 0x15142ab80270052 0x9409440298006 0x7340df40318396 0xf52006c027001a)) (q (w 0x4cc20f801102a2 0x80c01081c5025e 0x45408e8371036e 0x130c180835501b6) (w 0x87c0228341068e 0x12ec1258251042e 0x2cc05a81e909be 0xc4433d80b1015a))) (q (q (w 0x16d421b862908f2 0x118422b845f082e 0x342b986570642 0x3c018856f05e6) (w 0xbac17782a10546 0x15d42b685570002 0x9c014802d0a8a 0x19dc00185770ae2)) (q (w 0x360018557004e 0x2cc220806109bd 0x19ec1ff85b5015a 0x95401681e9048e) (w 0x9c13085730642 0x14340a2829d0a8a 0x17dc007802d0772 0x11bc2ab825701aa)))))) (q (q (q (q (q (w 0xa42a280270ada 0x15bc2ba857105e6 0x15dc0e585570252 0x1514013800d04c2) (w 0xbc0e340318006 0x97412b80d50062 0x15142ab800d04c2 0x11bc01380290ada)) (q (w 0xe01483b50006 0x4d430a400d877a 0xde429c80510042 0x4f411a8387003a) (w 0x42fc81f7004a 0xa8c15080030a8a 0x5e42b6846f01aa 0x19dc2bb82ad092a))) (q (q (w 0xbbc006802d0aae 0x58c0c6401d804e 0x6e40dd83a502d2 0x17cc2df83db0276) (w 0xc7c1fa83f706f6 0x2c2e5865500ce 0x137c02380b301be 0x5e415182a10ae2)) (q (w 0xb42ab82ad092a 0x5c01380890106 0x6c2b7850d0aee 0x802005c5570a8a) (w 0x6cc1c5840f027e 0x84324819f071a 0xa541af824f0016 0x6fc065801903d2)))) (q (q (q (w 0xa842a2801d00d6 0x15b423780d50552 0x15dc156849502f2 0xbbc01685570cee) (w 0x15e41df850d004e 0x2e00680030766 0x7dc01583870a41 0x4540798240802f)) (q (w 0x2cc2328037011e 0x92c0f48621015a 0x14ec26140198002 0x119408b80450492) (w 0x87c1a280db01be 0x16d421b8019042e 0x195c2f18457023a 0x15cc1a880170ade))) (q (q (w 0xecc28685790016 0x15c40018545077e 0x15b423780d50542 0x15dc156849502f2) (w 0xb42ab80270cee 0x2dc01382eb001a 0x11bc2b68545004e 0x2e001800d0aae)) (q (w 0xe00583bb0005 0xb3c00485490079 0x1862004c003004e 0xb9c15480d5039a) (w 0x2e00382cd059e 0x1c00580ef007d 0x1e01382cd059e 0x162a006c60f01a9))))) (q (q (q (q (w 0x79a00bc58d032a 0x88c0e540198cde 0x3200dc1290bf2 0xb3c16882cb0302) (w 0xf0401382ab0006 0x9c155800b0036 0xafa005c0030012 0xc2400b400d83ee)) (q (w 0x341e080190b1e 0xb44165800701de 0x2400582cd059e 0x1e1de80270006) (w 0x8641e081950029 0x28c053858f0612 0xb2c07784270152 0x9c13082e505a2))) (q (q (w 0xef400380030012 0x1c1e28012800f 0x160928004800f 0x16c2fc82330451) (w 0x155c001802704c2 0x26003856d0a8a 0x15cc09480cd0add 0xb2c2b881cb0012)) (q (w 0xb642bc85750aee 0x11bc2ab85450cde 0x1c01380030ada 0x8ec2fc80ca8017) (w 0xa2c21f400d8466 0x984006801383ce 0xc2b6846f0aae 0x360038545004e)))) (q (q (q (w 0x172423083df0331 0x13941c040158542 0x3c1d1845708ba 0x36c0a2801505e2) (w 0x8ec1e183290a1a 0xe3c01685570466 0x15b423782d90af2 0x15bc19080270006)) (q (w 0xcc00980070ae6 0x15dc001856d08de 0x1514337800b001a 0x1c2ba80270aae) (w 0xf4414582068017 0x155c00180270016 0x1c237856d0a8a 0xb6416e86b48017))) (q (q (w 0x155c00180270012 0x1c237856d0a8a 0x198c25a80208013 0xefc23480710a1a) (w 0x5e42b7865708b2 0xd9422582df0bf2 0xa8417382ad01aa 0x15dc01685450596)) (q (w 0x15cc2b885570016 0x11bc16c85790012 0x1c01380030ada 0x23404c8020801b) (w 0x1c007857109be 0x130c13f8390801f 0x41df800f006e 0x151400586c10ade))))))) (q (q (q (q (q (w 0x15e400485730aae 0x9c2b6846f05b2 0x1a9400180070aee 0x1c2ab8545001a) (w 0x1adc013800d05e2 0x2dc00385450aae 0x11bc2b68545004e 0xeec00385570016)) (q (w 0x190408440098016 0xa6c14581e70476 0x2cc188843509ea 0x11bc016856d0006) (w 0x155c01380090556 0x62c032400b800e 0x4dc09a80230116 0x7ac26183790022))) (q (q (w 0xbc4000861f006e 0x15b416d800305b2 0xaac2a286a508de 0x1c2ab80270012) (w 0xcdc005800d89be 0x15c42b7857505e6 0xb6434b86d3063e 0x1a9436080030ada)) (q (w 0x11bc00480270556 0x400385570a8a 0x2c07680c68017 0x1b04001856d05b2) (w 0x11bc00480270556 0x2e00385570a8a 0x7a408e80f10019 0x8cc11d83d906f2)))) (q (q (q (w 0xc7c19b856f005a 0x15b416c82b70da6 0xaac35286c10006 0x15142378009004e) (w 0x600080070aae 0x2415582770535 0x360038557004e 0x2cc0848005003d)) (q (w 0x1c2b9802d004e 0x10c35584c2800b 0x11c427a800509be 0x31c1a8838d0796) (w 0x8cc000824f0ae6 0x15bc005800d03ce 0x151416586a50d82 0x155c00482ab05e2))) (q (q (w 0x15b423782d90af2 0x1c2b880270006 0x93c031834c8003 0xbc424082330476) (w 0x436082f90d4a 0x155c00482ab0a8a 0xc003856d08de 0x43c1bc4005804e)) (q (w 0x1424082330476 0x11bc360856d0006 0x2415585450002 0xeec0038557004e) (w 0xeec19c40058002 0x1b0400280c70526 0x151400182d90002 0x155c155846f0ada))))) (q (q (w 0x19b40138009000e 0x9c00482ab0a8a 0x31a000c0070aae 0xf4414582930d0e) (w 0xaac000826104ba 0x15142b6846f0012 0x9c00180070aae 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h13 h15 h16 h31 h95 h125 h143
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u143 := negOk (f:=f) (i:=143) (fun eq => h143 ((endpointIff z 14 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u11 := (R (R (R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16) u31 31) u143 143)
  have u47 := (R (R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u31 31) u143 143)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u111 := (R u47 Z2382 47)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u47 Z3235 47) 63)
  have u59 := (R u63 (R u47 Z3242 47) 63)
  have u55 := (R u63 (R u47 Z3244 47) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u75 := (R u11 Z512 11)
  have u48 := (R u63 (R u47 (R u15 Z2392 15) 47) 63)
  have u45 := (R u63 (R u47 (R u15 Z2398 15) 47) 63)
  have u43 := (R u63 (R u47 (R u15 Z2401 15) 47) 63)
  have u39 := (R u63 (R u47 (R u15 Z2402 15) 47) 63)
  have good : Claims4 f s878853 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1796,Z3579,(R (R u1 Z18 1) u2 2)⟩,⟨Z816,Z2114,(R Z3909 u48 48),Z816⟩,⟨Z1129,(R u34 (R u18 Z2560 18) 34),Z4045,Z1129⟩,⟨Z1421,(R (R Z2935 u59 59) u61 61),(R Z4136 u48 48),Z1421⟩⟩,⟨⟨(R Z139 u75 75),Z1887,Z3661,(R Z139 u75 75)⟩,⟨(R u82 Z907 82),Z2223,Z3938,(R u82 Z907 82)⟩,⟨Z1187,Z2652,(R Z4069 u45 45),Z1187⟩,⟨Z1510,(R (R Z3092 u59 59) u64 64),Z4158,Z1510⟩⟩,⟨⟨Z336,Z1955,Z3826,Z336⟩,⟨Z961,(R u125 Z2308 125),(R Z3996 u43 43),Z961⟩,⟨Z1239,(R (R Z2721 u55 55) u61 61),Z4102,Z1239⟩,⟨(R (R Z1656 u95 95) u128 128),(R u127 (R u125 Z3164 125) 127),(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z450 65),Z2045,Z3864,(R u65 Z450 65)⟩,⟨Z1043,Z2371,(R Z4025 u48 48),Z1043⟩,⟨(R u82 Z1332 82),Z2801,(R Z4119 u43 43),(R u82 Z1332 82)⟩,⟨(R u98 Z1739 98),Z3341,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u98 Z1827 98),Z3594,(R u65 Z27 65)⟩,⟨Z823,(R u98 Z2145 98),Z3923,Z823⟩,⟨(R (R (R Z1154 u7 7) u31 31) u55 55),(R u98 (R u82 Z2587 82) 98),(R Z4053 u39 39),(R (R (R Z1154 u7 7) u31 31) u55 55)⟩,⟨Z1432,(R u125 Z2957 125),(R Z4140 u48 48),Z1432⟩⟩,⟨⟨(R u1 Z213 1),Z1903,Z3756,(R u1 Z213 1)⟩,⟨(R u82 Z914 82),Z2254,(R Z3950 u43 43),(R u82 Z914 82)⟩,⟨Z1197,Z2656,(R Z4080 u39 39),Z1197⟩,⟨Z1541,Z3117,Z4163,Z1541⟩⟩,⟨⟨(R Z350 u79 79),Z1997,Z3830,(R Z350 u79 79)⟩,⟨Z967,(R Z2324 u111 111),Z4006,Z967⟩,⟨Z1264,(R u125 Z2735 125),(R Z4107 u39 39),Z1264⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3177,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R Z509 u66 66),Z2052,Z3874,(R Z509 u66 66)⟩,⟨Z1070,Z2479,Z4030,Z1070⟩,⟨(R (R Z1363 u31 31) u59 59),Z2859,(R Z4123 u43 43),(R (R Z1363 u31 31) u59 59)⟩,⟨Z1746,Z3491,Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1837 98),Z3615,(R u65 Z31 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2157 98),(R Z3928 u39 39),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1161,(R (R Z2616 u55 55) u59 59),Z4058,Z1161⟩,⟨Z1444,Z2971,Z4148,Z1444⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1932 98),Z3787,(R u65 Z233 65)⟩,⟨Z926,Z2259,Z3955,Z926⟩,⟨Z1212,Z2680,(R Z4085 u48 48),Z1212⟩,⟨(R (R Z1628 u31 31) u64 64),(R (R Z3122 u123 123) u128 128),Z4167,(R (R Z1628 u31 31) u64 64)⟩⟩,⟨⟨Z387,(R (R Z2009 u111 111) u119 119),Z3839,Z387⟩,⟨(R u82 Z1000 82),Z2358,Z4014,(R u82 Z1000 82)⟩,⟨Z1288,Z2755,(R Z4111 u39 39),Z1288⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z3201 u61 61) u64 64),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨(R u11 Z573 11),Z2064,Z3879,(R u11 Z573 11)⟩,⟨(R u82 Z1107 82),(R (R Z2486 u111 111) u128 128),Z4034,(R u82 Z1107 82)⟩,⟨(R (R (R Z1393 u75 75) u95 95) u123 123),(R (R Z2884 u55 55) u64 64),(R Z4128 u45 45),(R (R (R Z1393 u75 75) u95 95) u123 123)⟩,⟨Z1779,Z3517,Z1779,Z1779⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1874 u39 39) u45 45),Z3620,(R u65 Z118 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2218 u75 75) u111 111),Z3933,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2641 u119 119) u123 123),Z4063,(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R (R Z1473 u13 13) u31 31) u61 61),Z3007,Z4154,(R (R (R Z1473 u13 13) u31 31) u61 61)⟩⟩,⟨⟨Z244,(R u98 Z1943 98),Z3803,Z244⟩,⟨Z948,Z2267,Z3988,Z948⟩,⟨Z1223,Z2696,Z4094,Z1223⟩,⟨Z1646,(R u127 (R u125 Z3154 125) 127),Z1646,Z1646⟩⟩,⟨⟨(R u11 (R u1 Z421 1) 11),Z2040,Z3859,(R u11 (R u1 Z421 1) 11)⟩,⟨(R u82 Z1011 82),Z2367,Z4021,(R u82 Z1011 82)⟩,⟨(R u82 Z1322 82),Z2782,(R (R Z4115 u43 43) u48 48),(R u82 Z1322 82)⟩,⟨(R u98 Z1731 98),Z3331,(R u98 Z1731 98),(R u98 Z1731 98)⟩⟩,⟨⟨Z653,Z2094,Z3903,Z653⟩,⟨(R u82 Z1114 82),Z2538,(R Z4039 u43 43),(R u82 Z1114 82)⟩,⟨Z1404,(R (R Z2909 u119 119) u128 128),(R Z4132 u45 45),Z1404⟩,⟨Z1790,Z3540,Z1790,Z1790⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u34 Z1800 34),Z3589,(R u65 Z24 65)⟩,⟨Z819,Z2115,Z3911,Z819⟩,⟨Z1130,(R u98 (R u82 Z2577 82) 98),Z4047,Z1130⟩,⟨Z1425,(R (R Z2938 u59 59) u61 61),(R Z4137 u48 48),Z1425⟩⟩,⟨⟨(R Z190 u66 66),Z1892,Z3665,(R Z190 u66 66)⟩,⟨(R u82 Z909 82),Z2250,Z3939,(R u82 Z909 82)⟩,⟨Z1190,Z2653,(R Z4070 u48 48),Z1190⟩,⟨Z1513,(R (R Z3093 u59 59) u64 64),Z4160,Z1513⟩⟩,⟨⟨Z342,Z1985,Z3827,Z342⟩,⟨Z963,(R u125 Z2310 125),(R Z3998 u45 45),Z963⟩,⟨Z1242,(R (R Z2722 u55 55) u61 61),(R (R Z4103 u39 39) u43 43),Z1242⟩,⟨(R (R Z1657 u95 95) u128 128),(R u127 (R u125 Z3165 125) 127),(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z452 65),Z2046,Z3866,(R u65 Z452 65)⟩,⟨Z1044,Z2380,Z4027,Z1044⟩,⟨Z1337,Z2802,(R Z4120 u43 43),Z1337⟩,⟨(R u98 Z1740 98),Z3395,(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1828 98),Z3596,(R u65 Z28 65)⟩,⟨(R Z824 u79 79),(R u98 Z2148 98),Z3924,(R Z824 u79 79)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2594,(R Z4054 u43 43),(R (R (R Z1155 u7 7) u31 31) u55 55)⟩,⟨Z1436,(R Z2962 u123 123),Z4142,Z1436⟩⟩,⟨⟨(R u65 Z221 65),Z1905,Z3774,(R u65 Z221 65)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2255,(R Z3951 u45 45),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1200,Z2664,(R Z4081 u43 43),Z1200⟩,⟨Z1542,(R (R Z3118 u123 123) u128 128),Z4164,Z1542⟩⟩,⟨⟨(R Z351 u79 79),(R (R Z2005 u111 111) u119 119),Z3832,(R Z351 u79 79)⟩,⟨Z969,Z2329,Z4008,Z969⟩,⟨Z1265,(R u125 Z2746 125),(R Z4108 u39 39),Z1265⟩,⟨(R u34 (R u1 Z1669 1) 34),(R (R Z3198 u61 61) u64 64),(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R Z510 u66 66),Z2054,Z3875,(R Z510 u66 66)⟩,⟨Z1074,(R (R Z2482 u111 111) u128 128),Z4031,Z1074⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2880 u55 55) u64 64),(R (R Z4124 u45 45) u48 48),(R (R Z1389 u95 95) u123 123)⟩,⟨(R (R Z1768 u39 39) u43 43),Z3495,(R (R Z1768 u39 39) u43 43),(R (R Z1768 u39 39) u43 43)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 Z1839 98),Z3616,(R u65 Z32 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2160 98),(R Z3929 u43 43),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1167,(R (R Z2619 u55 55) u59 59),Z4059,Z1167⟩,⟨(R (R Z1469 u31 31) u61 61),Z2972,Z4150,(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1936 98),Z3789,(R u65 Z237 65)⟩,⟨Z935,Z2261,Z3959,Z935⟩,⟨Z1213,Z2681,(R Z4086 u48 48),Z1213⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),(R u127 (R u125 Z3151 125) 127),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩⟩,⟨⟨Z399,(R (R Z2010 u111 111) u119 119),Z3841,Z399⟩,⟨(R u82 Z1007 82),Z2359,Z4016,(R u82 Z1007 82)⟩,⟨(R u18 Z1297 18),Z2756,(R Z4112 u39 39),(R u18 Z1297 18)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z3229 u128 128),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨Z610,(R (R Z2086 u43 43) u45 45),Z3881,Z610⟩,⟨(R u82 Z1108 82),Z2499,Z4035,(R u82 Z1108 82)⟩,⟨Z1394,Z2901,(R Z4129 u45 45),Z1394⟩,⟨Z1780,Z3536,Z1780,Z1780⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1880,Z3632,(R u65 Z126 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3934,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2642 u119 119) u123 123),Z4066,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1500,Z3015,Z4155,Z1500⟩⟩,⟨⟨(R Z294 u66 66),(R u98 Z1948 98),Z3805,(R Z294 u66 66)⟩,⟨Z951,Z2268,Z3992,Z951⟩,⟨Z1226,Z2697,Z4096,Z1226⟩,⟨Z1649,(R u127 (R u125 Z3161 125) 127),Z1649,Z1649⟩⟩,⟨⟨(R u1 Z426 1),Z2041,Z3860,(R u1 Z426 1)⟩,⟨Z1023,Z2368,(R Z4022 u39 39),Z1023⟩,⟨(R u82 Z1323 82),Z2789,(R Z4116 u43 43),(R u82 Z1323 82)⟩,⟨(R u98 Z1735 98),Z3333,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z699,Z2102,(R Z3906 u39 39),Z699⟩,⟨(R u82 Z1115 82),Z2539,(R Z4040 u45 45),(R u82 Z1115 82)⟩,⟨Z1407,(R (R Z2910 u119 119) u128 128),(R Z4133 u48 48),Z1407⟩,⟨Z1791,Z3543,Z1791,Z1791⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u34 Z1801 34),Z3591,(R u65 Z25 65)⟩,⟨Z821,Z2117,Z3912,Z821⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 (R u82 Z2583 82) 98),Z4048,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1427,(R u125 Z2945 125),(R Z4138 u48 48),Z1427⟩⟩,⟨⟨(R Z191 u66 66),Z1893,Z3670,(R Z191 u66 66)⟩,⟨(R u82 Z910 82),Z2252,Z3944,(R u82 Z910 82)⟩,⟨Z1191,Z2654,Z4072,Z1191⟩,⟨Z1538,(R (R Z3094 u59 59) u64 64),Z4161,Z1538⟩⟩,⟨⟨Z345,Z1988,Z3828,Z345⟩,⟨Z964,(R u125 Z2319 125),(R Z3999 u48 48),Z964⟩,⟨Z1248,(R (R Z2724 u55 55) u61 61),(R (R Z4104 u39 39) u45 45),Z1248⟩,⟨(R u34 (R u1 Z1663 1) 34),(R u127 (R u125 Z3166 125) 127),(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨Z488,Z2047,Z3868,Z488⟩,⟨Z1053,Z2472,Z4028,Z1053⟩,⟨Z1341,Z2804,(R Z4121 u43 43),Z1341⟩,⟨(R u98 Z1742 98),Z3488,(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1829 98),Z3613,(R u65 Z29 65)⟩,⟨(R Z825 u79 79),(R u98 Z2151 98),Z3925,(R Z825 u79 79)⟩,⟨Z1156,Z2598,(R Z4055 u45 45),Z1156⟩,⟨Z1437,Z2965,Z4144,Z1437⟩⟩,⟨⟨(R u65 Z231 65),(R u34 Z1910 34),Z3784,(R u65 Z231 65)⟩,⟨Z917,Z2256,(R Z3952 u48 48),Z917⟩,⟨Z1202,Z2678,(R Z4082 u43 43),Z1202⟩,⟨Z1548,(R (R Z3119 u123 123) u128 128),Z4165,Z1548⟩⟩,⟨⟨(R (R Z378 u7 7) u16 16),(R Z2006 u111 111),Z3833,(R (R Z378 u7 7) u16 16)⟩,⟨(R u82 Z997 82),Z2356,Z4010,(R u82 Z997 82)⟩,⟨Z1277,(R Z2749 u119 119),(R Z4109 u39 39),Z1277⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z3199 u61 61) u64 64),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨(R u15 (R u11 Z517 11) 15),Z2055,Z3876,(R u15 (R u11 Z517 11) 15)⟩,⟨(R u18 Z1081 18),(R (R Z2484 u111 111) u128 128),Z4032,(R u18 Z1081 18)⟩,⟨(R (R (R Z1390 u75 75) u95 95) u123 123),(R (R Z2881 u55 55) u64 64),(R Z4126 u45 45),(R (R (R Z1390 u75 75) u95 95) u123 123)⟩,⟨Z1777,Z3496,Z1777,Z1777⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u98 Z1840 98),Z3617,(R (R u65 Z34 65) u66 66)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2198,(R Z3930 u45 45),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2620 u55 55) u59 59),Z4060,(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R (R Z1470 u13 13) u31 31) u61 61),Z2978,Z4152,(R (R (R Z1470 u13 13) u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1937 98),Z3792,(R u65 Z238 65)⟩,⟨Z937,Z2262,Z3960,Z937⟩,⟨Z1217,Z2690,Z4090,Z1217⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),(R u127 (R u125 Z3152 125) 127),(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩⟩,⟨⟨Z405,Z2011,Z3854,Z405⟩,⟨(R u82 Z1009 82),Z2362,Z4017,(R u82 Z1009 82)⟩,⟨(R u82 Z1316 82),Z2757,(R Z4113 u39 39),(R u82 Z1316 82)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3327,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R Z615 u75 75),Z2091,Z3900,(R Z615 u75 75)⟩,⟨(R u82 Z1109 82),Z2512,Z4037,(R u82 Z1109 82)⟩,⟨Z1400,(R (R Z2906 u119 119) u128 128),(R Z4130 u45 45),Z1400⟩,⟨Z1781,Z3538,Z1781,Z1781⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1881,Z3639,(R u65 Z127 65)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R Z2221 u75 75) u111 111) u123 123),Z3935,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1182,(R (R Z2646 u119 119) u123 123),(R Z4067 u39 39),Z1182⟩,⟨Z1503,Z3016,Z4156,Z1503⟩⟩,⟨⟨Z330,(R u98 Z1949 98),Z3806,Z330⟩,⟨Z952,Z2273,(R Z3994 u39 39),Z952⟩,⟨Z1231,Z2699,Z4099,Z1231⟩,⟨(R (R Z1654 u95 95) u128 128),(R u127 (R u125 Z3162 125) 127),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z440 65),Z2042,Z3861,(R u65 Z440 65)⟩,⟨Z1032,Z2369,(R Z4023 u43 43),Z1032⟩,⟨(R u82 Z1325 82),Z2793,(R Z4117 u43 43),(R u82 Z1325 82)⟩,⟨(R u98 Z1736 98),Z3335,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z722,Z2103,(R Z3907 u43 43),Z722⟩,⟨(R u82 Z1119 82),(R u34 (R u18 Z2551 18) 34),(R Z4041 u48 48),(R u82 Z1119 82)⟩,⟨Z1412,(R (R Z2933 u59 59) u61 61),(R Z4134 u48 48),Z1412⟩,⟨Z1792,Z3575,Z1792,Z1792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u98 Z1826 98),Z3593,(R u65 Z26 65)⟩,⟨Z822,(R u34 Z2122 34),Z3916,Z822⟩,⟨(R (R (R Z1153 u7 7) u31 31) u55 55),(R u98 (R u82 Z2586 82) 98),Z4049,(R (R (R Z1153 u7 7) u31 31) u55 55)⟩,⟨Z1430,(R u125 Z2955 125),(R Z4139 u48 48),Z1430⟩⟩,⟨⟨Z194,Z1894,Z3697,Z194⟩,⟨(R u82 Z912 82),Z2253,(R Z3949 u39 39),(R u82 Z912 82)⟩,⟨Z1192,Z2655,Z4077,Z1192⟩,⟨Z1540,(R (R Z3096 u59 59) u64 64),Z4162,Z1540⟩⟩,⟨⟨(R Z347 u79 79),Z1991,Z3829,(R Z347 u79 79)⟩,⟨Z966,(R u125 Z2321 125),(R Z4000 u48 48),Z966⟩,⟨Z1262,(R (R Z2726 u55 55) u61 61),(R (R Z4105 u39 39) u48 48),Z1262⟩,⟨(R u34 (R u1 Z1666 1) 34),(R u125 Z3175 125),(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R Z507 u66 66),Z2051,Z3873,(R Z507 u66 66)⟩,⟨Z1065,Z2474,Z4029,Z1065⟩,⟨Z1343,Z2805,(R Z4122 u43 43),Z1343⟩,⟨(R u98 (R Z1745 u66 66) 98),Z3489,(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 Z1836 98),Z3614,(R u65 Z30 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2154 98),Z3927,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1158,(R (R Z2615 u55 55) u59 59),(R Z4056 u48 48),Z1158⟩,⟨Z1439,Z2966,Z4146,Z1439⟩⟩,⟨⟨(R u65 Z232 65),(R u34 Z1922 34),Z3786,(R u65 Z232 65)⟩,⟨Z924,Z2257,Z3954,Z924⟩,⟨Z1210,Z2679,(R Z4084 u45 45),Z1210⟩,⟨Z1551,(R (R Z3120 u123 123) u128 128),Z4166,Z1551⟩⟩,⟨⟨Z381,(R (R Z2008 u111 111) u119 119),Z3837,Z381⟩,⟨(R u82 Z998 82),Z2357,Z4013,(R u82 Z998 82)⟩,⟨Z1286,Z2753,(R Z4110 u39 39),Z1286⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z3200 u61 61) u64 64),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨(R u15 (R u11 Z518 11) 15),Z2057,Z3877,(R u15 (R u11 Z518 11) 15)⟩,⟨(R u82 Z1103 82),(R (R Z2485 u111 111) u128 128),Z4033,(R u82 Z1103 82)⟩,⟨(R (R (R Z1392 u75 75) u95 95) u123 123),(R (R Z2883 u55 55) u64 64),(R Z4127 u45 45),(R (R (R Z1392 u75 75) u95 95) u123 123)⟩,⟨Z1778,Z3498,Z1778,Z1778⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1852,Z3619,(R u1 Z104 1)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2217 u111 111) u123 123),(R Z3931 u48 48),(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2630,Z4061,(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R (R Z1471 u13 13) u31 31) u61 61),Z3003,Z4153,(R (R (R Z1471 u13 13) u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1942 98),Z3801,(R u65 Z239 65)⟩,⟨Z938,Z2266,Z3984,Z938⟩,⟨Z1218,Z2691,Z4092,Z1218⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),(R u127 (R u125 Z3153 125) 127),(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩⟩,⟨⟨Z406,Z2039,Z3858,Z406⟩,⟨(R u82 Z1010 82),Z2364,Z4019,(R u82 Z1010 82)⟩,⟨(R u82 Z1319 82),Z2762,(R (R Z4114 u43 43) u45 45),(R u82 Z1319 82)⟩,⟨(R u98 Z1730 98),Z3328,(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩,⟨⟨Z651,Z2093,Z3902,Z651⟩,⟨(R u82 Z1113 82),Z2537,(R Z4038 u39 39),(R u82 Z1113 82)⟩,⟨Z1401,(R (R Z2907 u119 119) u128 128),(R Z4131 u45 45),Z1401⟩,⟨Z1789,Z3539,Z1789,Z1789⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1882,Z3644,(R u65 Z130 65)⟩,⟨(R u82 Z906 82),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3937,(R u82 Z906 82)⟩,⟨Z1184,Z2647,(R Z4068 u43 43),Z1184⟩,⟨Z1504,Z3017,Z4157,Z1504⟩⟩,⟨⟨Z333,(R u98 Z1950 98),Z3809,Z333⟩,⟨Z960,Z2307,(R Z3995 u43 43),Z960⟩,⟨Z1235,Z2700,Z4100,Z1235⟩,⟨(R (R Z1655 u95 95) u128 128),(R u127 (R u125 Z3163 125) 127),(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z449 65),Z2043,Z3862,(R u65 Z449 65)⟩,⟨Z1038,Z2370,(R Z4024 u45 45),Z1038⟩,⟨(R u82 Z1329 82),Z2795,(R Z4118 u43 43),(R u82 Z1329 82)⟩,⟨(R u98 Z1737 98),Z3339,(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨Z815,Z2106,(R Z3908 u45 45),Z815⟩,⟨(R u82 Z1120 82),(R u34 (R u18 Z2557 18) 34),Z4044,(R u82 Z1120 82)⟩,⟨Z1413,(R (R Z2934 u59 59) u61 61),(R Z4135 u48 48),Z1413⟩,⟨Z1795,Z3577,Z1795,Z1795⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
