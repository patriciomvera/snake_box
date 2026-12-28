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
private def s1779136 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1026937276964864194) (lf 1990843) (lf 126458467762266)) (node (lf 972878685320454292) (lf 8855378520966094717072) (lf 3162467) (lf 972878685320454292)) (node (lf 102816082649227) (lf 139103322218709) (lf 12215091228) (lf 102816082649227)) (node (lf 12349530290) (lf 1630362445917274154) (lf 15704965226) (lf 12349530290))) (node (node (lf 22541666230281) (lf 14564335817) (lf 3293443) (lf 16242221170)) (node (lf 123708011454621) (lf 1761367) (lf 3506545) (lf 123708011454621)) (node (lf 96218744414351) (lf 123709823844560) (lf 1490979) (lf 96218744414351)) (node (lf 136902151184565) (lf 1657386792527724592) (lf 16107651184) (lf 136902151184565))) (node (node (lf 96216999387271) (lf 15906480331) (lf 3326245) (lf 138554706460786)) (node (lf 1876137) (lf 136903762043093) (lf 3391869) (lf 1876137)) (node (lf 132503030849681) (lf 1908965) (lf 16241680498) (lf 132503030849681)) (node (lf 106115557187757) (lf 1099011914909499570) (lf 16644571256) (lf 106115557187757))) (node (node (lf 14161436819) (lf 62128917192783) (lf 3457359) (lf 14161436819)) (node (lf 3288670247) (lf 190221619183690) (lf 10939990040) (lf 3288670247)) (node (lf 8929061900174174208146) (lf 62129454243913) (lf 15704899690) (lf 8929061900174174208146)) (node (lf 106115490054320) (lf 1693419988130267224) (lf 119860592590926) (lf 106115490054320)))) (node (node (node (lf 1597575) (lf 98531217821732469624815622) (lf 1135040162709586106) (lf 136354072559706)) (node (lf 120407060603027) (lf 63228026216531) (lf 3457383) (lf 120407060603027)) (node (lf 4094009387) (lf 9298167940976811344028) (lf 113260167282716) (lf 4094009387)) (node (lf 66524279119897) (lf 68727060930667) (lf 16912924796) (lf 66524279119897))) (node (node (lf 5033517067) (lf 1663051) (lf 3482023) (lf 131956831289446)) (node (lf 864779649611399312) (lf 14497276102) (lf 3473779) (lf 864779649611399312)) (node (lf 96768768655502) (lf 1859683) (lf 1572899) (lf 96768768655502)) (node (lf 9150418326558640242840) (lf 132506990739664) (lf 1572931) (lf 9150418326558640242840))) (node (node (lf 113811198697607) (lf 1695823) (lf 3211569) (lf 113811198697607)) (node (lf 1026919682631073954) (lf 136903762043033) (lf 3506557) (lf 1026919682631073954)) (node (lf 132504104607913) (lf 57731273482311) (lf 1491118) (lf 132504104607913)) (node (lf 103916399599773) (lf 68727329415253) (lf 14631329882) (lf 103916399599773))) (node (node (lf 46731190542357) (lf 62127843418129) (lf 3359067) (lf 46731190542357)) (node (lf 89464347826477860678582280) (lf 53332555817045) (lf 12886147096) (lf 89464347826477860678582280)) (node (lf 7852236853) (lf 66528037642313) (lf 16912859260) (lf 7852236853)) (node (lf 581699) (lf 136904835801273) (lf 138552290541646) (lf 581699)))) (node (node (node (lf 1335443) (lf 118211393151111) (lf 1711436585663037532) (lf 128657893703776)) (node (lf 120409073868947) (lf 8043744303020015894674) (lf 3457387) (lf 120409073868947)) (node (lf 15906218155) (lf 1585320401323098192) (lf 15369207836) (lf 15906218155)) (node (lf 136901614297269) (lf 139104396091565) (lf 13825949774) (lf 136901614297269))) (node (node (lf 13624270987) (lf 58829979607051) (lf 3490065) (lf 131957099724906)) (node (lf 811043) (lf 53332287348761) (lf 3408249) (lf 811043)) (node (lf 1369121227708629008) (lf 8634112179769926238370) (lf 14630469667) (lf 1369121227708629008)) (node (lf 12685107371) (lf 1990771) (lf 14631305306) (lf 12685107371))) (node (node (lf 1225023082331250700) (lf 183623744045126) (lf 3350935) (lf 1225023082331250700)) (node (lf 127005338443943) (lf 136904298930329) (lf 12214992912) (lf 127005338443943)) (node (lf 1378130076700524562) (lf 1612345298024710182) (lf 1597614) (lf 1378130076700524562)) (node (lf 139101174472877) (lf 139104933028083) (lf 15705071722) (lf 139101174472877))) (node (node (lf 712723) (lf 123709085573325) (lf 3490139) (lf 712723)) (node (lf 12416589993) (lf 68725718605853) (lf 123155503644696) (lf 12416589993)) (node (lf 12685090997) (lf 136905372803241) (lf 1597622) (lf 12685090997)) (node (lf 1728707) (lf 136904768684216) (lf 128657222615126) (lf 1728707)))) (node (node (node (lf 11208351879) (lf 7047094345) (lf 16980484317) (lf 138553498501216)) (node (lf 1279072875734867988) (lf 16443416787) (lf 3408241) (lf 1279072875734867988)) (node (lf 8707709976289488486540) (lf 1585320401323098192) (lf 136349911810076) (lf 8707709976289488486540)) (node (lf 101717107875993) (lf 8855504637150434525356) (lf 1523813) (lf 101717107875993))) (node (node (lf 24740957921293) (lf 8634058123378647646346) (lf 3195173) (lf 133057014022256)) (node (lf 1859747) (lf 66526963769417) (lf 3506553) (lf 1859747)) (node (lf 106114751783081) (lf 860261) (lf 15436374118) (lf 106114751783081)) (node (lf 68723570810909) (lf 16443662547) (lf 15436611686) (lf 68723570810909))) (node (node (lf 114909770817679) (lf 114363102478478) (lf 3342661) (lf 114909770817679)) (node (lf 127005338427527) (lf 51133398278219) (lf 119856431841296) (lf 127005338427527)) (node (lf 102816619585683) (lf 1044962122311188646) (lf 15033811040) (lf 102816619585683)) (node (lf 106115557171361) (lf 9150688575524852891828) (lf 16643981379) (lf 106115557171361))) (node (node (lf 48932092846101) (lf 132506252353743) (lf 3440993) (lf 48932092846101)) (node (lf 1400875) (lf 68725718556701) (lf 136349643374616) (lf 1400875)) (node (lf 16443220149) (lf 1925227) (lf 15033876576) (lf 16443220149)) (node (lf 1679561) (lf 2072795) (lf 138552827412566) (lf 1679561))))) (node (node (node (node (lf 1138823) (lf 1630279) (lf 1925339) (lf 128657491050586)) (node (lf 972878684850651272) (lf 1728595) (lf 3342691) (lf 972878684850651272)) (node (lf 129205167055019) (lf 123709890928797) (lf 12483526684) (lf 129205167055019)) (node (lf 12349530278) (lf 15772442795) (lf 16107618416) (lf 12349530278))) (node (node (lf 40133852274697) (lf 15638077641) (lf 3326211) (lf 16644874360)) (node (lf 106113677861009) (lf 1540279456911474758) (lf 3539313) (lf 106113677861009)) (node (lf 792729753094504590) (lf 123709823844512) (lf 1491107) (lf 792729753094504590)) (node (lf 106115288604825) (lf 1657386792259289136) (lf 16241868914) (lf 106115288604825))) (node (node (lf 113809185431687) (lf 14832771277) (lf 3424553) (lf 138555109113976)) (node (lf 1482925) (lf 123709622509769) (lf 3416479) (lf 1482925)) (node (lf 106114751766673) (lf 1941733) (lf 16643981347) (lf 106114751766673)) (node (lf 106115557187741) (lf 2007157) (lf 16913006716) (lf 106115557187741))) (node (node (lf 945853788618653843) (lf 53331750412305) (lf 3359063) (lf 945853788618653843)) (node (lf 3825541159) (lf 14832853203) (lf 11678187544) (lf 3825541159)) (node (lf 1482805) (lf 62129454243881) (lf 16107552880) (lf 1482805)) (node (lf 106115490054304) (lf 1693419988130267192) (lf 123159127523406) (lf 106115490054304)))) (node (node (node (lf 1204363) (lf 118211393167559) (lf 2072701) (lf 138553095848026)) (node (lf 102814874558603) (lf 118211795902611) (lf 3506535) (lf 102814874558603)) (node (lf 4094042157) (lf 9298167940976811278492) (lf 117658213859356) (lf 4094042157)) (node (lf 66524279021593) (lf 68727060930637) (lf 1573050) (lf 66524279021593))) (node (node (lf 9597722763) (lf 58829979623499) (lf 3514795) (lf 133056342933606)) (node (lf 1008894837687255184) (lf 14430126278) (lf 3506547) (lf 1008894837687255184)) (node (lf 96218677297294) (lf 63229100089443) (lf 1573027) (lf 96218677297294)) (node (lf 9150449853405299277976) (lf 132506990739632) (lf 1597632) (lf 9150449853405299277976))) (node (node (lf 783705509597364358) (lf 1504246261309063238) (lf 3162419) (lf 783705509597364358)) (node (lf 1368103) (lf 136904298930389) (lf 3539325) (lf 1368103)) (node (lf 132504104607889) (lf 1612345848116297798) (lf 1523886) (lf 132504104607889)) (node (lf 106115557138589) (lf 68727329415221) (lf 15033983072) (lf 106115557138589))) (node (node (lf 204819) (lf 62128917192777) (lf 3391835) (lf 204819)) (node (lf 11879653543) (lf 53332555817037) (lf 13087473688) (lf 11879653543)) (node (lf 12416622771) (lf 66528037642281) (lf 1523894) (lf 12416622771)) (node (lf 811075) (lf 136905574121688) (lf 123159664394326) (lf 811075)))) (node (node (node (lf 1597587) (lf 8486430125394151096454) (lf 1711436585663037500) (lf 131956428636256)) (node (lf 120409073868939) (lf 8929206032956583854226) (lf 3506539) (lf 120409073868939)) (node (lf 12685025453) (lf 193520556802136) (lf 126454307012636) (lf 12685025453)) (node (lf 106115288719529) (lf 132507057627309) (lf 14362820694) (lf 106115288719529))) (node (node (lf 11476885643) (lf 129206509478091) (lf 3522833) (lf 133056611369066)) (node (lf 1368227) (lf 66526426882073) (lf 3424633) (lf 1368227)) (node (lf 106114751783085) (lf 8929260084949279064226) (lf 14631067738) (lf 106114751783085)) (node (lf 12550824091) (lf 1666395641519816786) (lf 15033958496) (lf 12550824091))) (node (node (lf 1225023082331250696) (lf 114912858300615) (lf 3547567) (lf 1225023082331250696)) (node (lf 127005875314855) (lf 9150562459341049888920) (lf 12483428368) (lf 127005875314855)) (node (lf 102816619602099) (lf 128108608413863) (lf 13825851470) (lf 102816619602099)) (node (lf 139101174472861) (lf 136905641320629) (lf 16107724912) (lf 139101174472861))) (node (node (lf 712711) (lf 132505178595533) (lf 3318163) (lf 712711)) (node (lf 15637815465) (lf 68725987057749) (lf 15369175064) (lf 15637815465)) (node (lf 12416622741) (lf 8855486620552901755048) (lf 13825917006) (lf 12416622741)) (node (lf 1859779) (lf 1121530463204868280) (lf 131955757547606) (lf 1859779)))) (node (node (node (lf 13355835527) (lf 14027399367) (lf 16980484285) (lf 15436914790)) (node (lf 1279072875734867980) (lf 14832836821) (lf 3441009) (lf 1279072875734867980)) (node (lf 97318524510375) (lf 123709890961569) (lf 138548935098396) (lf 97318524510375)) (node (lf 136901614297257) (lf 9298226494919463764140) (lf 1876154) (lf 136901614297257))) (node (node (lf 42333143965709) (lf 1679437) (lf 3227941) (lf 136355548954736)) (node (lf 10773348927599370633250) (lf 66526963769369) (lf 3187075) (lf 10773348927599370633250)) (node (lf 132503030849705) (lf 893029) (lf 15704809578) (lf 132503030849705)) (node (lf 68723570745373) (lf 16443662515) (lf 15705047146) (lf 68723570745373))) (node (node (lf 1204243) (lf 114363102445710) (lf 3211591) (lf 1204243)) (node (lf 8486285992611741450374) (lf 1558296054712647754) (lf 133050571571216) (lf 8486285992611741450374)) (node (lf 133603213631667) (lf 127008761233574) (lf 1425509) (lf 133603213631667)) (node (lf 106115557105825) (lf 9298262528114529304756) (lf 16644595832) (lf 106115557105825))) (node (node (lf 48932092846089) (lf 132505178595473) (lf 3473761) (lf 48932092846089)) (node (lf 1342096881098178570) (lf 68725718491165) (lf 138548666662936) (lf 1342096881098178570)) (node (lf 101717107957927) (lf 59930565173323) (lf 1491045) (lf 101717107957927)) (node (lf 1745097) (lf 2072763) (lf 123159932829786) (lf 1745097))))) (node (node (node (node (lf 1204359) (lf 56630687899719) (lf 1925307) (lf 131956025983066)) (node (lf 7969822190145161560200) (lf 63228026200147) (lf 3359079) (lf 7969822190145161560200)) (node (lf 8633913990596238000266) (lf 139103322218701) (lf 12886179868) (lf 8633913990596238000266)) (node (lf 12282380454) (lf 1062978719843958954) (lf 16241836146) (lf 12282380454))) (node (node (lf 900812294115631238) (lf 15638143177) (lf 3350935) (lf 16913309820)) (node (lf 123708011454617) (lf 118761685926086) (lf 3359091) (lf 123708011454617)) (node (lf 96768768688294) (lf 123709823778976) (lf 1523747) (lf 96768768688294)) (node (lf 136902151184553) (lf 132507057856721) (lf 16644522104) (lf 136902151184553))) (node (node (lf 113811198713999) (lf 15906513101) (lf 3162411) (lf 113811198713999)) (node (lf 1876141) (lf 136904298930391) (lf 3441021) (lf 1876141)) (node (lf 132504104607917) (lf 2007269) (lf 16644333688) (lf 132504104607917)) (node (lf 139101174472891) (lf 68727597867123) (lf 14362894422) (lf 139101174472891))) (node (node (lf 1220629) (lf 62127843434513) (lf 3408215) (lf 1220629)) (node (lf 3825606697) (lf 14832853195) (lf 12215058456) (lf 3825606697)) (node (lf 4094074931) (lf 66527500755017) (lf 16241770610) (lf 4094074931)) (node (lf 106115489988768) (lf 1693419988130136120) (lf 133054732320846) (lf 106115489988768)))) (node (node (node (lf 1335435) (lf 113812943986823) (lf 68727329366077) (lf 15369764960)) (node (lf 120407060603019) (lf 133604958691475) (lf 3359083) (lf 120407060603019)) (node (lf 4094009357) (lf 9298154428528259072156) (lf 119857237147676) (lf 4094009357)) (node (lf 106115288719541) (lf 68727060930605) (lf 1523779) (lf 106115288719541))) (node (node (lf 10403045515) (lf 58829040082955) (lf 3383707) (lf 136354877866086)) (node (lf 352291) (lf 1777753) (lf 3252619) (lf 352291)) (node (lf 1450033) (lf 106993846205060452603936802) (lf 1597603) (lf 1450033)) (node (lf 103916399648939) (lf 132506990543024) (lf 13825998926) (lf 103916399648939))) (node (node (lf 927820697673220230) (lf 183623811194954) (lf 3244349) (lf 927820697673220230)) (node (lf 100617059377319) (lf 123709622493337) (lf 3383707) (lf 100617059377319)) (node (lf 8855234388183685070992) (lf 1612345848116297766) (lf 1573038) (lf 8855234388183685070992)) (node (lf 139101174472885) (lf 68727597867093) (lf 1876163) (lf 139101174472885))) (node (node (lf 204807) (lf 62127843385361) (lf 3440987) (lf 204807)) (node (lf 12416524455) (lf 68725987057755) (lf 113259898847256) (lf 12416524455)) (node (lf 12685058227) (lf 136905372803303) (lf 1573046) (lf 12685058227)) (node (lf 1630403) (lf 136905574121656) (lf 15369683030) (lf 1630403)))) (node (node (node (lf 873787397950750854) (lf 8486466154191170060422) (lf 1711436585662906428) (lf 133055940280416)) (node (lf 981870491076804746) (lf 14564368595) (lf 3285391) (lf 981870491076804746)) (node (lf 15906250925) (lf 193520556802128) (lf 131951865233436) (lf 15906250925)) (node (lf 106115288719513) (lf 139104127393965) (lf 14631256154) (lf 106115288719513))) (node (node (lf 13624369291) (lf 113813212455051) (lf 3522845) (lf 136355146301546)) (node (lf 1400995) (lf 66526963769429) (lf 3449251) (lf 1400995)) (node (lf 97318524526737) (lf 8929278099347788546210) (lf 15033720928) (lf 97318524526737)) (node (lf 846779546229620890) (lf 1666395641519816754) (lf 1572965) (lf 846779546229620890))) (node (node (lf 10035389090457605734408) (lf 114912858267791) (lf 3195205) (lf 10035389090457605734408)) (node (lf 100617059360903) (lf 9150593986187708924056) (lf 12886081552) (lf 100617059360903)) (node (lf 100617462112403) (lf 127558852821190) (lf 14362722390) (lf 100617462112403)) (node (lf 9298010295745849426076) (lf 139104933028021) (lf 16241279043) (lf 9298010295745849426076))) (node (node (lf 1253401) (lf 123709085573321) (lf 3375457) (lf 1253401)) (node (lf 15637881001) (lf 68725987057741) (lf 131951596797976) (lf 15637881001)) (node (lf 16443187381) (lf 9150634525732254580904) (lf 14362787926) (lf 16443187381)) (node (lf 11953940565911115726914) (lf 2072819) (lf 133055269191766) (lf 11953940565911115726914)))) (node (node (node (lf 13356032135) (lf 14564270279) (lf 1139544861982818492) (lf 15705350250)) (node (lf 106113677893785) (lf 16443449557) (lf 3457393) (lf 106113677893785)) (node (lf 97318524510351) (lf 123709890896033) (lf 1425443) (lf 97318524510351)) (node (lf 136901614297241) (lf 1657386792527921232) (lf 15436562534) (lf 136901614297241))) (node (node (lf 918820095555379338) (lf 14027432139) (lf 3260709) (lf 138554572243056)) (node (lf 1417385) (lf 66526426767385) (lf 3219847) (lf 1417385)) (node (lf 106114751783057) (lf 958565) (lf 16107462768) (lf 106114751783057)) (node (lf 1423171020843745308) (lf 16309313715) (lf 16107700336) (lf 1423171020843745308))) (node (node (lf 12013756563) (lf 113813011087502) (lf 3359055) (lf 12013756563)) (node (lf 8486322021408760414342) (lf 190221686366290) (lf 136349106503696) (lf 8486322021408760414342)) (node (lf 133602945163411) (lf 1908841) (lf 1876142) (lf 133602945163411)) (node (lf 106115288670369) (lf 2039929) (lf 16913031292) (lf 106115288670369))) (node (node (lf 119309428072601) (lf 132506252353741) (lf 3490145) (lf 119309428072601)) (node (lf 102816082665643) (lf 123709890978005) (lf 10940022812) (lf 102816082665643)) (node (lf 101167352135846) (lf 1630362445917470794) (lf 1876150) (lf 101167352135846)) (node (lf 1745101) (lf 1990891) (lf 14630559834) (lf 1745101))))) (node (node (node (node (lf 1335431) (lf 56630687948871) (lf 1794235) (lf 133055537627226)) (node (lf 102814874558611) (lf 63227623530515) (lf 3408231) (lf 102814874558611)) (node (lf 1417261) (lf 123709890863261) (lf 13087506460) (lf 1417261)) (node (lf 1515577) (lf 1941613) (lf 16644489336) (lf 1515577))) (node (node (lf 1138699) (lf 14564270217) (lf 3449251) (lf 128658296356966)) (node (lf 123708011454609) (lf 14497276114) (lf 3391859) (lf 123708011454609)) (node (lf 96768768688270) (lf 123709555343520) (lf 1523875) (lf 96768768688270)) (node (lf 136902151184537) (lf 132507057660081) (lf 16912957564) (lf 136902151184537))) (node (node (lf 113811198697611) (lf 15906611405) (lf 3309867) (lf 113811198697611)) (node (lf 1876149) (lf 136903762043081) (lf 3473789) (lf 1876149)) (node (lf 106114751733905) (lf 1892455) (lf 16912769148) (lf 106114751733905)) (node (lf 103916399665309) (lf 66528306159669) (lf 14630469699) (lf 103916399665309))) (node (node (lf 15944596496403) (lf 62128917192781) (lf 3490135) (lf 15944596496403)) (node (lf 7046832169) (lf 1810525) (lf 12483493912) (lf 7046832169)) (node (lf 4094107701) (lf 66527500754985) (lf 16644423800) (lf 4094107701)) (node (lf 106115221553312) (lf 1693419987324829752) (lf 136353267253326) (lf 106115221553312)))) (node (node (node (lf 1597579) (lf 127008023109831) (lf 68727329235005) (lf 126458870415456)) (node (lf 120409073885339) (lf 133605092909203) (lf 3391851) (lf 120409073885339)) (node (lf 12684992683) (lf 1843297) (lf 123155772080156) (lf 12684992683)) (node (lf 101717107974297) (lf 132507057873069) (lf 1597626) (lf 101717107974297))) (node (node (lf 11476787339) (lf 58829979639883) (lf 3375377) (lf 138553901154406)) (node (lf 417827) (lf 66526963769431) (lf 3375481) (lf 417827)) (node (lf 62125695639569) (lf 106994141352965631956762658) (lf 14362632278) (lf 62125695639569)) (node (lf 12685107379) (lf 132506722107568) (lf 14362869846) (lf 12685107379))) (node (node (lf 1187857) (lf 183623811194950) (lf 3277117) (lf 1187857)) (node (lf 96218610196615) (lf 136903762026649) (lf 11678122000) (lf 96218610196615)) (node (lf 1466419) (lf 1612345848116068390) (lf 1425475) (lf 1466419)) (node (lf 106115557073053) (lf 68727597867061) (lf 15436636262) (lf 106115557073053))) (node (node (lf 712729) (lf 62128917192721) (lf 3473755) (lf 712729)) (node (lf 15637749927) (lf 53332555816989) (lf 117657945423896) (lf 15637749927)) (node (lf 16443154611) (lf 136905372803273) (lf 1491011) (lf 16443154611)) (node (lf 1663171) (lf 136905573990584) (lf 126458199326806) (lf 1663171)))) (node (node (node (lf 11208302727) (lf 7047028807) (lf 1711436585126035516) (lf 136354475212896)) (node (lf 1286173) (lf 14832804051) (lf 3375473) (lf 1286173)) (node (lf 15906349229) (lf 193520556769360) (lf 133051376877596) (lf 15906349229)) (node (lf 136902151184567) (lf 9298240007368016167116) (lf 15033909344) (lf 136902151184567))) (node (node (lf 15944059559947) (lf 8634058124478226456770) (lf 3178789) (lf 138554169589866)) (node (lf 1466531) (lf 66526426865689) (lf 3473785) (lf 1466531)) (node (lf 132503030849709) (lf 827491) (lf 1876131) (lf 132503030849709)) (node (lf 1548349) (lf 1666395090623021106) (lf 1876160) (lf 1548349))) (node (node (lf 88520417992845) (lf 114363102478534) (lf 3293509) (lf 88520417992845)) (node (lf 127005875364007) (lf 1794139) (lf 117657408552976) (lf 127005875364007)) (node (lf 133602945179827) (lf 127558852821158) (lf 14631157850) (lf 133602945179827)) (node (lf 106115557171377) (lf 139104664330421) (lf 16241942642) (lf 106115557171377))) (node (node (lf 3825410057) (lf 132505178595529) (lf 3408225) (lf 3825410057)) (node (lf 15637749897) (lf 68725987057693) (lf 133051108442136) (lf 15637749897)) (node (lf 12685058197) (lf 9150666052578913616040) (lf 14631223386) (lf 12685058197)) (node (lf 1679555) (lf 2072811) (lf 136353804124246) (lf 1679555)))) (node (node (node (lf 13745036271623) (lf 15638012103) (lf 3162371) (lf 16108003440)) (node (lf 106113677893777) (lf 16443482325) (lf 3482023) (lf 106113677893777)) (node (lf 97318524477583) (lf 123709622460577) (lf 1425571) (lf 97318524477583)) (node (lf 106115288703129) (lf 1657386792527921200) (lf 15704997994) (lf 106115288703129))) (node (node (lf 96216999387275) (lf 14832738507) (lf 3309861) (lf 136355683172466)) (node (lf 1482921) (lf 123709622509781) (lf 3375485) (lf 1482921)) (node (lf 132504104607919) (lf 1876195) (lf 16241279011) (lf 132504104607919)) (node (lf 106115557187765) (lf 16309182643) (lf 16241918066) (lf 106115557187765))) (node (node (lf 14161240211) (lf 1712209) (lf 3408207) (lf 14161240211)) (node (lf 1384489) (lf 190221686366282) (lf 138548129792016) (lf 1384489)) (node (lf 8929043885775664726162) (lf 66528037642343) (lf 15436464230) (lf 8929043885775664726162)) (node (lf 869298094524989600) (lf 66528306077785) (lf 117661569302606) (lf 869298094524989600))) (node (node (lf 828750302635262088) (lf 132506252353737) (lf 3514795) (lf 828750302635262088)) (node (lf 129204361732267) (lf 123709890977997) (lf 11678220316) (lf 129204361732267)) (node (lf 101167352135846) (lf 1630362445917470762) (lf 15436529766) (lf 101167352135846)) (node (lf 1876181) (lf 1990875) (lf 15369715802) (lf 1876181))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13d2322c4cd0909 0x13d631d86130576 0x12241f18429096d 0x192625a84b28c8f) (w 0x192e25984b50935 0x193625984b508f1 0x19461f2864f862e 0xf92329c35f07c1)) (q (w 0x12ba32ac4270966 0x194c1a586578c8a 0x11cc21f465986be 0x196e0fa80bb08ae) (w 0xd44244c4290911 0x191e323834c8cbb 0x125a32fc0ef06ed 0x11fc2184661899a))) (q (q (w 0x198e13783168863 0xdd2225c4bb0895 0xeaa332c21f06a6 0xaa2333c3af048a) (w 0x1212334c21b0442 0x192c1cf44858cc2 0x19861c4835f07ce 0x11da335c19f0191)) (q (w 0x52336c4c10986 0x12fa2e2c5c50a5e 0x11fc23e466f885a 0x19ce24f84608ce3) (w 0x188c0d382d107e5 0x79a33ac341068a 0x23400a46778292 0x133423440898112)))) (q (q (q (w 0x165233cc475011b 0x2262c785270112 0x14ce2e485330029 0x22404780870116) (w 0x23e04684be8113 0x17262a385dd0029 0x14ae2d5852b0029 0x14d629a85cb0029)) (q (w 0x149e2c785270029 0x8022e5c20f04ad 0x19aa182c3050602 0x35c09245dd8346) (w 0x19ee13882008cd7 0x14de10085370029 0x52231c4cd08c5 0x79233ec5710a46))) (q (q (w 0x1a060e8867f8266 0x15e42ba82af0b0d 0x1a1626184c08d07 0x10ae215847d0629) (w 0x1a1e0df81390191 0x15ac2be85230a92 0x1a1c2aa46898226 0x44c2c985ed0a5e)) (q (w 0x1a2e09980c88d0f 0x1a3631285470ad2 0x15f429181c10bb9 0x4e42b445238ad6) (w 0x14bc06445dd8d1a 0x151c064452f8bda 0x109422045478c4a 0xf441f744258176))))) (q (q (q (q (w 0x17b609c868a8883 0x1a2e05980b70309 0xaaa346c1030249 0x782347c1ed03e2) (w 0x19bc22e4691827e 0x1176266845c8d27 0x1a5e127869588ea 0x1194235c4c308d5)) (q (w 0x5e407980c888cb 0x1a6608983ef07e2 0x74434dc14503c9 0x2cc05b817e8d3b) (w 0xb4433a86990d3f 0x2940f181e707ba 0xc402542d1832a 0x852025c25b04ae))) (q (q (w 0x5b40bf467583da 0x1a6634f80d70bda 0x16fa34fc0d70255 0x101c20085b10512) (w 0x7b40f9835a8d43 0x1a961af834e8d47 0x147e28f85510029 0x1a2e347868b0029)) (q (w 0x1a9e0238101024d 0x36a333c1370ccd 0x88c1ba40db8166 0x582354c3ad0756) (w 0x4a2355c16f0776 0xfb2356c0cd0272 0xeba357c341068a 0x1272358c221044a)))) (q (q (q (w 0xbc42fd44298852 0x1232287c50f0c32 0x1ad625786b3899a 0x1ade1ce864b07cd) (w 0x6a605e80c30351 0x125c35cc4cd0949 0x129633784a48d77 0x1312337c17103a9)) (q (w 0x109e2598415084e 0x12c235ec3430735 0x1b0620886bf8d0a 0x421b84bb083d) (w 0x130c253441f8176 0x1b1635c84ae8d87 0x130c24346c7876a 0xedc1a884a7894e))) (q (q (w 0x89e11380248d93 0xdfa32ac6550989 0x1262216c42d091a 0x9dc100448d8d0a) (w 0x2e419f83328d97 0x1b3617b84108667 0x1b3e18c864d07cd 0x1242368c29d07b1)) (q (w 0x44c0934491893e 0x130c24746d3821e 0x1b5613b825a891f 0x1b3a1ccc3a70731) (w 0xc821d3c26f06be 0xe2420b46cf84f2 0x82c15f82008daf 0xaa236cc2ab054e)))))) (q (q (q (q (q (w 0x1b6e161820b8416 0xa5c19082530551 0x1b6c36c8201052a 0x1b6e1c483a084a7) (w 0x80236ec02d04b1 0xcac1a842ff85fe 0xeb407983748dbf 0xaac2d746e18752)) (q (w 0xafc16182008dc7 0xecc36283e48dcb 0x1ba60a781848dcf 0xf6a375c0bd0355) (w 0x1bb61f583f102ea 0xdca17fc2fd05fd 0x1bbe1f583ef01ea 0x95a13ac2750cf5))) (q (q (w 0x138400a467b84f2 0x5c40f244e189d6 0x9fc10044eb83ce 0xc9c12183228de3) (w 0x7e40fe82d30de7 0xc9411083228deb 0xcc619f83308443 0xc2618481fd0615)) (q (w 0x17b2185c47f0941 0x5540c046f7831a 0x17b62f686f702ab 0x15d21cdc2470735) (w 0x5241d546f78512 0x93434a83108df3 0xe241be431184c2 0x1bee04e81e28d2b)))) (q (q (q (w 0xb7a13ec27d0de1 0x4541cd46f1845e 0xf9a37ec3af0752 0xd7c327c2bb0c9e) (w 0x1c0610782aa8dff 0x12e12d80190095 0xc4a36ec0350db9 0x11f2381c2dd0cf2)) (q (w 0x9841ce430b8616 0x1c1615d831288fb 0x130426184770625 0x116622c81f48983) (w 0xd2a261c4750629 0x119a383c39d090a 0x1184128446788fe 0x97c12b4251893e))) (q (q (w 0x96400d825688c3 0x1c2e07a81e68e13 0x11b625984b508d9 0x85612b87090429) (w 0x1bba384c2610629 0xb14190470d858a 0x152c0ad85488e1f 0x1c4e13783148e23)) (q (w 0x127424f847b062d 0xd7c1a5449d873a 0x1c560698356893f 0x12fc266846905b9) (w 0x1042266c41108d3 0x1c661ce8717891a 0x197e1aa865f06b5 0xdca38dc1970305))))) (q (q (q (q (w 0x8a416f471d81de 0x115e22b81f48e3f 0xc5a390c64d07c1 0x11fc23846978d2e) (w 0x11fe052854c88e3 0x1c8e17684790625 0x1c962af849f0ac5 0x12ce25984b50e45)) (q (w 0xa92391c1b703c1 0x29c2a64727841e 0x1cae065834c8e53 0x1cb62a481970a99) (w 0xcca397c19707dd 0x2e4198433383e6 0x58605b81608663 0xf62148c1f10521))) (q (q (w 0xd141ed43d9868a 0xcd605c833487b7 0xa4a0afc0b702bd 0x2d4082429383e2) (w 0x37605980dc820b 0x84a332c3410cc9 0x7bc11c41ed83da 0x7be0f782368427)) (q (w 0xdda11bc34106e5 0xd0c1cb42398682 0xdd61a0837486e7 0x1b421bbc0b70d55) (w 0x7a41044397868a 0x2be057815083d3 0xcba07dc0ad01f5 0x2c419641518162)))) (q (q (q (w 0x8260ca85228163 0x1a62196c3430731 0x442f6432f83ae 0x148e34786d88733) (w 0x2129c68f04a5 0x108c00044218842 0x108e21b80ba8003 0x2ea21bc4390175)) (q (w 0x10f405d44398876 0x2ee21f80ba8877 0x7d2074c44301d1 0x12d407441f588aa) (w 0x10ce229843281d3 0x120221ac4530869 0x12ec222443d8976 0x10de25e8436887f))) (q (q (w 0x10e20fac4bd03e9 0x125421d4439895a 0x108623984208877 0x2221c47308ad) (w 0x2cc00a400188a2 0x2e605c80148167 0x5205ac0b50029 0x14e400a40b7816e)) (q (w 0x11462a08014888b 0x52229c53d0029 0x151400a445589fa 0x5629d801488af) (w 0x322003c0070191 0x44064400d801a 0x32629680c88023 0x2c20a8c1eb02a1))))))) (q (q (q (q (q (q (w 0xcdc0a840b183d6 0x2c619b80b082a3 0xcd20f5c1f30661 0x3bc3324331867e) (w 0x2e60f980b8866b 0xcb2064c5cd0191 0x173c222432d848a 0x11162eb8450866f)) (q (w 0x1152228c5d308a5 0x176c22b44538a0e 0x562e8801488ab 0x138a22bc20304ad) (w 0x117a239c2b308fe 0xdd41d7445f88d6 0x1b8435e8115017a 0x12560cb85488903))) (q (q (w 0x2da256c4010a95 0x196a25ac00d000e 0x11ba1b2c36506ce 0x1194170425184a2) (w 0x12ee339824c88cb 0x84a25ec47105bd 0xc612d82570062 0xea41d781150d79)) (q (w 0x23e04782de89fb 0x792283c2030cbd 0x97c126452d839e 0xdac1b4865a8a73) (w 0x14f617886f08a77 0x11fc2a0c06f09c5 0x173624684128a8b 0x172c2a945cf8742)))) (q (q (q (w 0x147a2e8c229045e 0x147e0068011000e 0x10422e9c36d0df9 0xcac1c483b3094a) (w 0xa2416e45d7878a 0x17b634284868bb7 0xcac1c487250822 0x133614484cc8ccb)) (q (w 0x8bc20886930495 0x69428f46938712 0x152a34cc55d0342 0x1b462b086ab880a) (w 0xd7c38c86d98712 0x1c962b183c50abe 0x158419885070d25 0x159c1e2855d0aa2))) (q (q (w 0x1332283c5630aca 0x152c20285610712 0x13362b18567078a 0x1c9c2a986ab0a0d) (w 0x97c39284cd0aaa 0x12b42b2856705ce 0x175e2eb86d0899b 0x157c2b183c50cc9)) (q (w 0x155415282030da2 0x158c2af85d70512 0x118c23982a28baf 0x197c2088203097e) (w 0x10142b083310712 0x15742a882890a96 0x12b42b28567078a 0x99426746658ac6))))) (q (q (q (q (w 0x10142a68507014e 0x141e2b184ad0a96 0x154a349c6d90821 0x19942aa87270a0e) (w 0x159c26683270bae 0xa6c17384ad0aca 0x15a417e8557052e 0x15442ae82010602)) (q (w 0x141e1538554899b 0x14e623786730a71 0x9e42a9822f05b6 0x159417385550512) (w 0xdec20845d7895a 0xdee34282db0766 0x12bc258808d0d72 0x11cc1f04665878a))) (q (q (w 0xc9c27e835d0cca 0x152c20285610bae 0xa6c17385550512 0x159c1e282fd0aae) (w 0xc042b484ad0aca 0x13342a8855d0402 0x80414b829b054e 0xfba17ec5510aba)) (q (w 0xa6c14f82fd0e5a 0xbf62a8855d0402 0xf92180c0190165 0x1ad434a4427884e) (w 0x11ce1e2832b0ca6 0x1c2a266c5410aa9 0x151428345d781e6 0x14e429e45078646)))) (q (q (q (w 0xfec2b08569045e 0x28427f854b080a 0xbf419083230a73 0x1a4a2a2c54d0aa6) (w 0x19961e282f108d2 0x15a4339c3fb0a95 0x158c05084ff0cca 0xa0c2a286cf0a9a)) (q (w 0x12b42b285670a0e 0x152a283c2fd0646 0x19962ab8545880e 0xb342a045078a0e) (w 0x80428382bf0aaa 0x1552166c5510aba 0xe2c32d450780de 0x44c0a6438b871a))) (q (q (w 0xed22a0c1e703c6 0x7040f246b5829e 0x14e42a646d1828a 0xb2c19183210aa6) (w 0xbf42a8855d0402 0xf0c1f74539859a 0xd741e187188e17 0x13fc1f883ef05e2)) (q (w 0xe242a680a1032e 0x10141fd85610ad2 0x1c9612f854b0a92 0x158a385c1970e15) (w 0xc8c29c86cf0e4a 0x80416582fd0642 0x199416685510aba 0xb360cb83f08597)))))) (q (q (q (q (q (w 0x1bea16ec2f105b9 0x70c2a542fd832a 0x1c9610182aa8a73 0x147a393c01b0555) (w 0x12f4249451f8aba 0x12f611782e08927 0x932398c6710e11 0xc4a399c49708ba)) (q (w 0x3941f147358ce2 0x1042072c36b0746 0xa0c15247378712 0xeaa16dc2db0406) (w 0x3239cc3ad0446 0x130420a473b8396 0x1cde1e287368e7b 0x1cfe1ad821f06ad))) (q (q (w 0xa8a3a0c27d0649 0x12ec2374743840e 0x1d160ad817e8977 0xfb23a3c14b03cd) (w 0x65c0f047498786 0x19b633684168e97 0x6140c1816b02c1 0xdbe1b782008e9b)) (q (w 0xb0616382c10401 0xfb23a7c3db07dd 0x3ea3a8c3d50322 0x6123a9c423087e) (w 0x5e41ed475582b2 0x7ec0fe82ca8eaf 0x8f411f870e8eb3 0x8dc05f83da847b)))) (q (q (q (w 0x1d0e14487428eb7 0x10423aec25f0759 0x7040f0475f811e 0x1d8e0ad81808ec3) (w 0x95a22bc22908ad 0x3cc11b47658452 0x1da610783548ecf 0xe8221bc4370891)) (q (w 0x1dae18a84498616 0x1c0a3b6c20f0551 0xf1420a476f8512 0x193632683128ee3) (w 0x116a3b9c2830555 0xa3410041f583ea 0x116e0cb81e2851b 0xa9a2e8c25f0ba1))) (q (q (w 0x9cc3654775851e 0x1b2e114825c84e7 0xff4018821f09f9 0x9de13b81f907fe) (w 0xa4a27ec64d07cd 0x89432f4777852a 0x1c8418b465f86aa 0x1de613583690e43)) (q (w 0x198c3bdc30b0745 0xa24151477d84de 0x11b623683e28547 0x105a3bfc14f02fd) (w 0xc4c23b86850db2 0x1e06156856305da 0x4b41cf840d0d25 0x1e04206c1b703c2))))) (q (q (q (q (w 0x11ec23b84290d0a 0x15142ab82ed0626 0xfa41ae82ad0ac6 0x19b633683128a8b) (w 0x1e0627f869385ee 0x15162ac85450ad1 0x1e0e3b081bf0a3d 0xf142b083fd0ac9)) (q (w 0x1a1420b84150712 0x13fc17b831308ee 0x3d40f081b70a72 0x158c2b3823901e6) (w 0x89415685590ad2 0xa741ed45458a8a 0x5fc2a4478587da 0x30c3c247878e22))) (q (q (w 0x78c0f0809f029a 0xe243a484108f13 0x11dc34286ab0ac2 0x1e2427f82f70626) (w 0x1e2615685690ac6 0x11ec21486d90741 0x51c267826f0cc6 0xab42b485630f12)) (q (w 0x198a3c4c1e1025a 0x147a224c26f0892 0x112426781470286 0xf4c1fe85610712) (w 0x15a42b1878907da 0x15640f0812d055a 0x1d2420a47898a8a 0xf6c1f647498d0a)))) (q (q (q (w 0xc4c3a484768f17 0x15a429c84ff05ee 0x1cf23a4c2ad036e 0x14e427f873d85ee) (w 0x15643a487888f1b 0x196a2a2c4950a8a 0x9ac1b583cd0376 0xe7c208841704ce)) (q (w 0x11dc21486850742 0xbdc0b1831308f6 0x27c0a184ff0a3e 0x156c22484cf028e) (w 0x1b64096851d0a9e 0xab42ac81e103c6 0xf143c642678ace 0x13fa36cc1b70aca))) (q (q (w 0x1b623a4c2f70a72 0x1e0236cc2ad07fa 0x1b642b083890a72 0x156413381b7055a) (w 0x6f420a42678ace 0x10ec1c5844f05e6 0x19241f280e50312 0x11dc23c84290d0a)) (q (w 0x138c137866308f6 0x25c04f809d099e 0xe3428e854f0ab6 0x2ba072c3c50ef2) (w 0x2c41d983b5050e 0x109421184830896 0x6e41b580af8716 0x192420a83e10ca6)))))))) (q (q (q (q (q (q (q (w 0x11dc23c86b90d0a 0x13fc17b831308ea 0x156c1e2877901ca 0xe341c4851d0a9e) (w 0x15841c4866c8163 0x626133856281cb 0x198c28f8143099d 0x99e0788549031a)) (q (w 0x12e433881e5055a 0x61c15683c507ca 0xbce2568564850f 0xf142134287850e) (w 0x15941fe80e4884f 0x14e427f82f7084e 0x61c1568287036e 0xa1e200856481cb))) (q (q (w 0x19241f2844b878a 0x133c2a5866308f2 0x3940c382ad013e 0xdfc11680fa81cb) (w 0x10fc22c81510d2a 0x6ec2118425087a 0xe2c1fe84170ac2 0xf141e783cd0aca)) (q (w 0xf941af836b06d2 0x1acc342864907ce 0xc4c23a847708f2 0x156c07284ff05ee) (w 0x61c156851d0a9e 0x6f417a841681cb 0x10941c5844f08b2 0xf3c1e681070876)))) (q (q (q (w 0xf9428f836b06d2 0x19240c6819307ce 0x11dc23c85490d0a 0x25c04f84cf0cc6) (w 0x61c28e854f0ab6 0x159c072818882a3 0x15642b485630a8a 0xf3c1e6838a81cb)) (q (w 0xdac1b480ae8313 0xf8432981bb0372 0xf1420a87370822 0x11dc34284750d72) (w 0x1042057c4790c92 0xf9a058c3c50162 0x1592116c36b0316 0xfcc2b383c50f0e))) (q (q (w 0x6fc28f80f301d6 0x78c0f381130a96 0xda41d142f58786 0xbd420a426b84d6) (w 0x78c0db84770d0a 0xfbc2b342f58626 0xe8c20a83df0786 0x11ec23b84290d0a)) (q (w 0x51c267826f062a 0x4b42a581bf0a3e 0xbd40db81e70226 0xbd62b181e30e92) (w 0xf0c1b4c40d0829 0x10a41f883ef06ba 0xc4c23b868508f6 0x159c058828687e7))))) (q (q (q (q (w 0x11dc342854b07e6 0x39417a85630626 0xda2058c5690ab2 0x11ec23b84290d0a) (w 0x147c0a9818086d3 0xc5413784cf0286 0xd7407983c306d2 0x152c2a483f107de)) (q (w 0xe2c0dc841486d3 0xe8c1d0836b07be 0x11ec23b84290d0a 0x13fc267826f062a) (w 0xaec27186fb0146 0xda42b382b50572 0x153c2ad81e1025a 0x6bc0bf42b58a3a))) (q (q (w 0x1e0c2a483f101de 0xda615a81db0a96 0x1a1420a8189082d 0x1e0c18a80df08ee) (w 0x28c267854b04de 0x159c15c82bb09c6 0xad40db81db06d2 0x14742a7855b0162)) (q (w 0x156407282f50ac6 0xbb433240b18ad2 0x2c62ac85690162 0xf9426781890891) (w 0x19240a1822d04d6 0x11e428f84e30852 0xc4c0c6819508f6 0x14742a7855b0a92)))) (q (q (q (w 0x396078812d030e 0x19241f283c505e5 0x3942b3418988f2 0x1a62072c1e5092a) (w 0xc4a0edc54b0382 0x76c2b3822d8312 0x99a072c18701ca 0x79439685670312)) (q (w 0x61c2b180e50e92 0x6260ca854881cb 0x12542b382bb09c6 0x8b42b440e581ca) (w 0x2c424a8567030e 0x12542b341db8ab2 0xbdc27f8151045b 0x2c4072856303b6))) (q (q (w 0x8b2072c5690ab2 0x62427180e50576 0x161a058c5590162 0xc0c10040e58576) (w 0x3433e4151860e 0xeca0edc57d0022 0xbbc3814201878a 0x76e00381da845b)) (q (w 0xa42133c137024d 0xe1c3ae426b852a 0x1a1433884110632 0x1d0a15ac4b10972) (w 0x76a15cc28908ca 0x50c29641db8afa 0xf9c32b834e85e7 0xc0e07780dc85eb)))))) (q (q (q (q (q (w 0x492183c6490ca5 0x6fc0ed40d181a2 0x9342b943198382 0x68c0ed43698092) (w 0x10c12d43df833e 0x1d6c37740438422 0x129c1d942118dda 0x1036203859687e7)) (q (w 0x2f421dc1370d51 0x113e25383b4887b 0x119632986c50765 0x7b2241c7770551) (w 0x87615582a7043a 0x60a24ac64907c5 0x2cc09544a781ae 0x120c155452d816a))) (q (q (w 0xf0c2e6839e8a73 0x15161f883ef06ba 0x108a32bc6af0c45 0x1da430d4423887e) (w 0x96221fc33f0682 0x87c1544235846a 0x6c1ad421f844a 0xa3c19846658032)) (q (w 0x19b6107870106b6 0x104a34cc2d5054d 0x83436a46bf8d7e 0xaec15a83e4841b) (w 0x195439b46c5878a 0x1b5606586e88cab 0x107a36cc1190019 0xe8a20fc0370072)))) (q (q (q (w 0x98424e46e984ca 0x165c16885a4893b 0xb46273856b0b16 0x108607d8421088d) (w 0x188400680070889 0x4e40998006888f 0x49408781048ddf 0xf7c052867e820b)) (q (w 0xf7e0ca82090af2 0x166c00680070a4d 0x9941d685828e5b 0x12ec16f474984be) (w 0x1d6e11782650977 0x826052820903c9 0x1c05a80b30249 0x1c0a3aec0c9001a))) (q (q (w 0xb41804777855e 0x3f4180c127024a 0x1a0c3b745718ae2 0x161417686838aea) (w 0x10042bb82a70b12 0x15c4048805f07f6 0x18415386828ae3 0x16140af857705ee)) (q (w 0xfec20084070b12 0xf7c2808571036a 0x3f40f2809d00fa 0x67c0ca81db0382) (w 0x62410481a3034e 0x626008872c80fb 0x1f60ca807d0ad5 0x67c0ca813303b5))))) (q (q (q (q (w 0x57a03ec07d0346 0x15220afc1b50802 0x1d7203ec19500fa 0x1ccc36d419f8022) (w 0x1b5a0d1c265045e 0xf8a047c22f011e 0x1afc1f141a78d8e 0xf7e008852a8413)) (q (w 0x16dc07e8101000e 0x1c00683de8ae3 0x4dc18043df8b6e 0x1b1e1fd858a8d07) (w 0x3540c2472d80fa 0x13141af84948ebb 0xbc406b84110b72 0x22c01685050256))) (q (q (w 0x16c40d9875d0a56 0x10042df83c5080e 0x6ce20285bb0712 0x16b402480470a55) (w 0x4b409a84d50346 0x6d40bd81250256 0x6742e081870366 0x6641ef854d0ae2)) (q (w 0x1cb42e1856d031e 0x101c2d884050b76 0x6d209ac07d0b16 0x1a0c0d9c12502f6) (w 0x16ac09a85bd026e 0xf7c2a6858b0ae2 0x1f42b6818f0332 0xa2410186e2826b)))) (q (q (q (w 0x23432282dd06a2 0x16f41c3843a892b 0x125425f87370822 0xf1417885b90656) (w 0x16c428280cb01ae 0x21c0c285bb0b7e 0x1014200840700be 0x16dc09a8159036a)) (q (w 0x162c2b8819d0b82 0x63c0cc83df0a9a 0x1f439685c30ada 0xe241af8208826b) (w 0x16e435485bd0413 0x16ec2df80d7078a 0x16dc2028401024a 0x6dc08981170b82))) (q (q (w 0xf7c39685c3026a 0x6740cc858b0ae2 0x61c2a6856d031e 0x91435e407d80fa) (w 0xf9209ac3ab075e 0x6e432d41998c9a 0x3c40768124833b 0x10ee1448776848b)) (q (w 0x10f224ac65d08dd 0x3b4091464d8722 0xbbc28d412381e2 0x87c1ba451b85da) (w 0x1b8e13e83ae8cb7 0x1bfa34bc2630d2d 0x10b423a472d84de 0x165c1778502885b))))))) (q (q (q (q (q (q (w 0x1cce11787328edf 0x1a125c22f0495 0x1da23bbc1a1034a 0x57a3bcc76d07d2) (w 0x1a623c0c1b500c2 0x1a660fc81fd0526 0x1e060da816b0f01 0x159c05886c50ac9)) (q (w 0x1f40c384e30ad2 0x143417b860a8d8b 0xf1426d451b8a36 0x100429c478389be) (w 0xc8c379830c8a73 0x93c10b83a28f0f 0x10bc218845d0942 0x8e132802300a6))) (q (q (w 0x79a10bc1bf03c5 0x1f4217c1e30d12 0x912218c56d09ca 0x7ec18644a18362) (w 0x146c287468983f2 0x1e2634482208a1f 0x15d23c6c1e50ad9 0x12840f3478f80de)) (q (w 0x7040df81db0a92 0x15b2250c56d0f1a 0xaec224442f885e 0xab417386548f1b) (w 0xc961e28327064a 0xf9417382ad0645 0x126c34286490e6e 0xc9412f83a10932)))) (q (q (q (w 0xe241e2878d0af2 0x101420085810b0a 0x6842c381870862 0x160c09e84d1025a) (w 0xc8e2a4856d027e 0x10bc19183fb0b11 0xc8e2b681bf03ca 0x10be09281030269)) (q (w 0x1284099813903b5 0xc8e2b685490646 0x1014200833106ad 0xe141fe83328863) (w 0xfbc112871c8667 0x1c741f8438587da 0xe141ed829d03f6 0x195639884c88943))) (q (q (w 0x782398c35f073d 0x1e4e0d28791838a 0x54c0b586910a91 0xd2e1f9834a82d7) (w 0xa4c154800503d9 0x1e56022825887e7 0xc23cbc1970ec1 0x85610a8675047e)) (q (w 0x19d62d282b309cd 0x1e662c382b309c9 0x13c23cdc01d0551 0x185a3cec2af0566) (w 0x1e763ce84f90562 0x13be2f582bb09dd 0x4e43cfc19303cd 0x7ec0fe82808f43))))) (q (q (q (q (w 0x1e7427785f68503 0x1e8e34585c489df 0xd32252c4a50825 0xd32244c4a90912) (w 0x7440f045ed8bda 0xbc09247a58266 0xc84196841c8f4f 0x1e9e3d38128865b)) (q (w 0x15ac3d4c1b10249 0x1eb60c185490f57 0x1ebe07980ef0251 0x6340cf80fd0365) (w 0xb820d9c1e10326 0xb86117832b092a 0x15aa0f9c1f30661 0xd0c1cd43318646))) (q (q (w 0x12561a0871c8737 0x193225ac0110969 0x2b4210464d818a 0xe1635783848843) (w 0x19b219dc33b0715 0xce41b2438b8026 0xd9606484b48673 0x14e2163c2c70415)) (q (w 0x31421e44b5880e 0x5ae0b6816a887b 0x4540d4c1a90ec1 0x6262cd8188822b) (w 0x14e62b580d50e99 0x8b20a0c1410dc5 0xd4c181422d8512 0x67c28f466d803a)))) (q (q (q (w 0xebc1d68341022e 0x12e417b87348dc7 0x1c760c681e08973 0x1cd60c9818d033d) (w 0x10ea3a6c1f90d79 0xd7409a47b185da 0x1ed60b681808f67 0x1ede39a819f03c2)) (q (w 0x444369874b0d51 0x35c3568127018a 0x63428f46ad8252 0x1406d47b98326) (w 0xd0c1d540db82c2 0x1641d647bb8682 0x7cc12a835a8f7b 0x3fc088815d075a))) (q (q (w 0x1efe06b8125030a 0x9fc3e0c1ed0551 0x19ac21e427f8dca 0x1aa2335c117021e) (w 0xdd23e1c0d7019a 0x35c1c2474d8e9a 0x7ca3e3c1830f8b 0x1cfc11c47c98706)) (q (w 0xd7c321423986ae 0x107c02a43578c5e 0x107e3dc81e280ab 0xe7a39fc0eb0305) (w 0xfdc19647178e2e 0x7340f1831f063a 0x18ac1af863e865b 0x34008852c8f97)))))) (q (q (q (q (q (w 0x4cc09c80c90dde 0x3400883368a5b 0x1bbe09c81330dde 0x1f3630d85b9031a) (w 0x1c006801108a9 0x6340cb87cf8c46 0x11223e8c0f10266 0xf142fc47d38712)) (q (w 0xaec0cc45f58bea 0x3f4341815e8fab 0x1f5e00480050186 0x4d214cc299054d) (w 0x1f6609280ef080a 0x1f62120c2410d79 0x1d843c883190362 0x1a4a3ecc13f0d22))) (q (q (w 0xc642c4837101ca 0x4fc3488791036e 0x1cd40cb866a81cb 0x1eec0f381e50662) (w 0x3bc3d44331827e 0xbdc20b83870756 0x1e442c4809d0a02 0x1f434881b70632)) (q (w 0xcc42b580a50af2 0x19404c47a9827e 0x97c1d780f70106 0x19c41898315055a) (w 0x1ea426584c9086a 0x162404e850105ee 0x1a440db83190f22 0x15ac052857900fa)))) (q (q (q (w 0x1eaa032c13f0662 0xfec2174083827e 0x20c34880f501ef 0x15ac09f80bd019e) (w 0x33e131864e8107 0x143cc84b50ae9 0x12d62038576885f 0x1d22327c581045e)) (q (w 0x193c1c08369070e 0xf9c257845d0d66 0x134407b835d085e 0x40c020801b0b02) (w 0x61c092812901f2 0x1eec3eb87770b0e 0xc643488065027e 0x1af207bc56b0106))) (q (q (w 0x1aa41ba81f907f6 0x4d21b4c13f0f76 0x4fc1b4842f87f6 0xc5c1a4842c8c9f) (w 0x193a216c2630d2e 0x36400c81270206 0x1eec3eb877701ee 0x20c18c8691027e)) (q (w 0x8341ba40198ad6 0x49c06c8103085e 0x642b980490252 0xc6434887d70eee) (w 0x15ac09f87bb0106 0x9ec13c80aa8033 0x4a419a825a8107 0x4841c5878e81b3))))) (q (q (q (q (w 0x20c1d7836901b2 0x68403284e50662 0x19f409f87bb0022 0x1a4407e80190202) (w 0xad206cc56b0632 0xf9c1e2857705da 0xd7415d8589080e 0x284217857907f6)) (q (w 0x10042c3858501b2 0x4434881a1030e 0xcc409f87bb0632 0x19f407e806509ca) (w 0x36600c856b0202 0x70c34880f5085d 0x3de2b580fd027e 0x20c1d780f50fb1))) (q (q (w 0xcc409f80d901ee 0x14f206cc56b00ca 0x16242bb83c508da 0x4862c283fb080e) (w 0x1a442c381870802 0x1ebc06e831906da 0x4fc053804d0252 0x15cc00c856b0662)) (q (w 0x4842c3420d86ba 0x3d400881a10802 0x1eba090c35d030e 0x39418c83870f7a) (w 0x15e405581210d22 0xcc409f87bb041a 0x19f403284e50ad6 0x39628085730032)))) (q (q (q (w 0x3f42c0813f085e 0x48606c856b0202 0x161c1fd87b3019d 0x15e400881870342) (w 0x28407b869109a2 0x15cc09081c3013e 0x40407e867d01b2 0x15ac198813f0f76)) (q (w 0x36600c806509ca 0xb40af816b0369 0x1e3a07bc56b0016 0x13404387810e02) (w 0x91406e80f70cfa 0xcc40e1809f0d22 0x6403284e50ad6 0x48609f8127024a))) (q (q (w 0x19ec1fd81150481 0xeb4336830306da 0x11404180ab075e 0x3bc09a4115827e) (w 0x3dc1fd83190382 0x36409381250ad6 0xdb40d440f7827e 0x1641d780e50606)) (q (w 0x48408a80f7009a 0x160406c8125024e 0x1942b58331027e 0x662b584050032) (w 0x19609f81bf0dc5 0x7e41c784070061 0x1a441ba83350e6a 0x1eec1d680650e96))))))))) (q (q (q (q (q (q (q (q (w 0x36606b80cd027e 0x132072c7970f6d 0x19406c81b3005a 0x33409f87bb074a) (w 0x1ec42e4406581aa 0x115429a80d9888a 0x20c04480870f46 0xe44026840104f2)) (q (w 0x6cc03e8735005a 0xebc06a83310d22 0x33407287c300ca 0x6409281270f76) (w 0x6fc0cf402d827e 0x1d0c2fb40658382 0x18b431f85e70c12 0x11e4231864907ce))) (q (q (w 0x1bc2f5408988ea 0x13bc044831309e2 0x101c1ae821f0a1e 0xe4c1d784810802) (w 0x11402c838f0722 0x1f439a809f014e 0x194348802d030e 0x33406b80e50f86)) (q (w 0x4fc3dd8125024e 0x5f2016c0190662 0x1a440d68065019a 0x1eec01680fd0e6a) (w 0x1eda016c019027e 0x64066813f0f76 0x9cc009852680cb 0x164c1038591008e)))) (q (q (q (w 0xf0c39782cf0592 0x1914342834f082a 0xbdc18a847508ee 0x4fc3dd807505a2) (w 0x35c2ce80d50196 0xdda03ac25f07ba 0xc7c02683ef0016 0xd7403a80ab0106)) (q (w 0xeac28180590302 0x45c0e786e30b4e 0x30c35687a50cd6 0x4fc34881b700ca) (w 0x354066802d0662 0xb9436740658032 0xcd4358803104ae 0x20c05583af0902))) (q (q (w 0x139a018c7bb008a 0x196c2c9407580de 0x1bc2c9407580ea 0x134007827f0107) (w 0x1d41d780590156 0x1f401884e70f76 0x3ec1e784228063 0x9c1b3842d0ca2)) (q (w 0x164402680cf04c6 0xaec26985990a4a 0xf0413b828c80eb 0x169c1e183c50b46) (w 0xcac2d140138026 0x19141ae834d07fe 0xbb425783af0b2a 0x19440cc83e504be))))) (q (q (q (q (w 0x1d402385270026 0x27c05085970576 0xe4c2cf81eb0062 0x16942d38387071e) (w 0x41c356864d087a 0x1cd40cb817b09ce 0x1674032818700fa 0x32c06680d501ae)) (q (w 0x64198813f0f76 0x44421e4013805a 0x4fc3dd87350f7e 0x49402485270306) (w 0xc609f87a70252 0x19600c80130305 0x1429c83bd0cc9 0xeb43548059009a))) (q (q (w 0x1cd40c98111030a 0xcc43dd803100ca 0x4a4092802d0032 0x1c6c09f80130f4e) (w 0x1e5a009c0190026 0xa743ab4019828a 0xdc43a582cd07da 0x56c1b281490f26)) (q (w 0x640cb86af02d6 0x604009854b0a92 0x660098549032e 0x6342a5816b0301) (w 0x147a016c0130a92 0xb400981450292 0x19600986aa8063 0x152c0f386d10f71)))) (q (q (q (w 0x1d601880130a92 0x22600987b90a91 0xc3416586b10641 0x9f41d683910726) (w 0x154406280a10eb2 0xf9c2598568819f 0xebc1d6835d0722 0xbb420086c481cb)) (q (w 0xd741d583910ad2 0xc5c23c864907ce 0x156415d80e504be 0x155c2b38187019e) (w 0x4c2a5807d09c6 0x22403a80310032 0x643b0851e8033 0xc401680130a96))) (q (q (w 0x4d407787ac8033 0x64c0f08791017a 0x15242a580650032 0x66200cc0310026) (w 0x62016c2bb05ee 0x4e009854b080e 0xd741af87690abd 0x192437883e30aa6)) (q (w 0x155425f84c5011a 0xe24178806f0822 0x101c2b081f30aae 0x4c2b183b1080a) (w 0x28427f854b0ad2 0x1b6a00cc54b050e 0x15842b2832504be 0x12dc21484050802)))))) (q (q (q (q (q (w 0x79409680130ac6 0x152c2a487b90382 0x1bcc33482ca8063 0xab41598555064e) (w 0x15a400c803107ca 0x6fc39f851e8033 0x1960f180318226 0x15242a5807583ce)) (q (w 0x33e20285608113 0x6dc20980e58712 0x3de1f284b10d0a 0x3dc0f0873f0299) (w 0x6e429d40f78ac6 0x104c1cf82f905f6 0x1d8409680e50822 0x1a1421480f7020e))) (q (q (w 0x152c1f284b1096e 0x147400985630a92 0x157a072c54f0ab6 0x9941af85530eda) (w 0x15841c486db073e 0xec0fa40f78d56 0x93c028801f03d2 0x1db42a9826500a6)) (q (w 0x19241f1835f0abe 0x125c24d843308ba 0x153c2ad80f70946 0x34c0c1401f8aaa) (w 0x157c10480ce8077 0x6dc0df851f0076 0x7c09681e10ec2 0xab415982bd056e)))) (q (q (q (w 0x29c27f84cf01ca 0x158c2a580890142 0x642a485690026 0x1f423f80748033) (w 0x7c00c84e2803f 0x1c5a00cc5490a96 0xe241f682f106ba 0x101c2b083db0aae)) (q (w 0x28427f84050802 0x158c06181c103c6 0x7e09681970eb2 0x3ac07987450f15) (w 0x29c0f14075817e 0x1d428f814d037e 0x7e0cb8759003e 0xf6c1f680ef0305))) (q (q (w 0x12b40df81970eb2 0x1d2c3cb81bf0a3e 0x1d8c2a5401f803e 0x17b420940898a92) (w 0x33c072c3890656 0x32c069855f06be 0x15242b485630a96 0x33e2b281b70ace)) (q (w 0xe74101835d06b1 0x131c22e8429049e 0x60a077c413097e 0x6fc28f8089019e) (w 0x640c381e10ec2 0x15242b4801f0ace 0x152a044c0130a96 0xe82018c5490062))))) (q (q (q (q (w 0x23421482df0ba2 0x1bc25f84c70aaa 0x155c1c482f10822 0x13fc20284070ac2) (w 0x152c01881e30142 0xc609680130ac6 0xc4271847f00c9 0x1cda018c5490a96)) (q (w 0xdf4032c3b305b2 0x126435986b90d0a 0xe24195839f092e 0x101420385610aae) (w 0x157c3b1856506be 0x61c044812d0062 0x152c00f85670032 0x15a400985630a92))) (q (q (w 0x147c3dc82168033 0x1ee200fc1470286 0xc60f381e50382 0x159a00fc0a7003e) (w 0x1592044c1970896 0x1d43a28567078a 0xc4044854101d6 0x1cbc16285068063)) (q (w 0x138c1e183c50ace 0x1d6400f8031014a 0x15242b48019050e 0x189200cc0130a96) (w 0x7e3118621078a 0x11542e483c5088d 0x7c003800d0022 0x1b411884208063)))) (q (q (q (w 0x11c424782df06fe 0x46203ac48b090e 0x8ec01ec373007a 0xd8c1b080bb0886) (w 0x18b41958075069a 0x32c06b838905e2 0x101c09286350c12 0x41c22a805b080a)) (q (w 0x17642a1863b01fa 0x4cc0d940898a32 0x2c18040cf8382 0x3a424d40f7801e) (w 0x860978021073e 0x110c15e826d0d6d 0xf341c480210176 0x136c31984f7079e))) (q (q (w 0x175429f863f0f96 0x13e2010c33d0c72 0xf141e483cb0112 0x101401e823b0042) (w 0x49406580d501ae 0xcf403e81870026 0x79405380a1020e 0x3f400f80cf01ee)) (q (w 0x100401881330382 0x640c681970326 0xab415385f48043 0x191425783e700de) (w 0x101431b832b069a 0x35c02f83570c5e 0x12409285c90196 0x13ec3208643030e))))))) (q (q (q (q (q (q (w 0x24180408980fa 0x224004c04d000a 0x3dc09380210c7a 0x3f40f280a7019e) (w 0x7c01881330382 0x64c0cb818d0026 0x49a010c0190802 0x31406780f70012)) (q (w 0x4cc0f280a701fa 0x1b02004c1c10032 0x181c1f1838905e2 0x1f2c31986410a2e) (w 0x144a044c6390c7e 0xbd4074c60105e2 0xab416982ab0406 0xb7a07dc2e70642))) (q (q (w 0x189c30186a508ae 0x12bc322808d0e6e 0x3a2088c4b10d0a 0x852074c0fb06be) (w 0x44207dc321054e 0x1b7c31840e981d2 0x3a431741118c52 0x12bc32281110d4a)) (q (w 0x1d41a840e987ca 0x1824178832b0712 0x13e428c862d0c6a 0x3a431d85d90c86) (w 0xab416982ab0406 0x16c02f808901f6 0x7f40fb8271012a 0x101401e840703f2)))) (q (q (q (w 0x12409280cb01ae 0x3dc05080a70012 0x3f406781e5024e 0x31408381330382) (w 0x65c03e81870026 0x2601080190802 0x65c31187d10e69 0x1cd408f852c807b)) (q (w 0xcac323405b831a 0x188430d861d06be 0x61c065805b0c3e 0x19434a405b807a) (w 0x12c435986b90d0a 0xd7c19583e3095e 0x18942ff861b0c3a 0x612032c61f0c42))) (q (q (w 0x101402d806506ca 0x8420081870026 0x2401e8193031a 0x4405c40218032) (w 0xf619f8007001a 0x8e2010c4070041 0x4c010805b81ae 0x2401e81970032)) (q (w 0xd92004c18d0326 0x44059401982a6 0x19609987608043 0x1d631e83c50c71) (w 0x22628c82f10c11 0x1b5c04d84350995 0xe7a01cc1bb0072 0xcac1af83b50d76))))) (q (q (q (q (w 0x2e60848752812b 0x33e21c844d0379 0xe84251843300a1 0x2842bc84d104de) (w 0x6ec0868501013e 0x15ac191810b071a 0x1462b680130b06 0xc54074c2ed0969)) (q (w 0x5a406740f784de 0xe2436d8411025e 0x101c2c0857705da 0x9bc2bd8521080a) (w 0x11ec23b84290d0a 0x4c2c184d101ee 0x2842bc809f00a2 0x15ac191856d0a02))) (q (q (w 0x3de17884b4819f 0x161a07dc0cf0ad6 0x782084c585078a 0x4360d2810b8272) (w 0x3ec07c84930701 0xe2420385770452 0x160c2b584050b02 0x1392088c56d0026)) (q (w 0x4243af41158f1e 0x29407d8115047a 0x101c2bb84010452 0xc8c20285810712) (w 0x15b400985830ad6 0x31c12981148243 0x84c005803502be 0x101c088812103de)))) (q (q (q (w 0x15b405281b7080a 0x148a063c56b0646 0x1bc42be85730506 0x104425f808d05ba) (w 0xcac24f41118712 0x95c2e582030afe 0x16142b9858704e2 0x191408a86f10222)) (q (w 0x42420884bf011a 0x31c05280fb019e 0xe2420385770802 0x15ac19184050b02) (w 0x31e2b680130b06 0x4c1f787790e19 0xa9a088c2c50ada 0x23408ac2dd0506))) (q (q (w 0x4441e18411097e 0xb142be838903e6 0x13443ad8573058e 0x16042bb80cf014e) (w 0x160c07d8323080a 0x101c063856d0026 0x13943c7856b0802 0x15ac191856d014a)) (q (w 0x4461af83e2818f 0x48616e86f70b09 0x16020a1c35f0b0d 0x7820a4c389080a) (w 0x1f40a483a1025a 0x33c04b81b70156 0x1c2423d842904c2 0x160c07d856b0646)))))) (q (q (q (q (q (w 0x31c2bc856d0026 0x39c21b8130829b 0x98423e83a101cf 0x15ec0a6804f0292) (w 0x33c0dc80510a42 0x15ac384847b0852 0x15b4009858301f6 0x1daa098c0c70af2)) (q (w 0x4b409e84d104de 0x2ac03e81e0829b 0x5340678097036e 0x4c2c180c70af2) (w 0x15ac2a4856d0646 0x39c1ce409781f6 0x97c12c40e78742 0x16041c0822901ce))) (q (q (w 0x11409380f90206 0x1acc2148097009e 0x6e4028847508f6 0x5342bd8521019e) (w 0x160c07d80c70af2 0x15ac2a4856d0026 0x372027c1310ae6 0x161c021810d0eda)) (q (w 0x139415882bb0aea 0x134402280a30252 0xc54156825f04de 0xc8c0a6804f0626) (w 0x15b400985830ad6 0x31c2bc80fb036e 0x5242a481310ae6 0x15b400985830ad6)))) (q (q (q (w 0x160c0a4856a8087 0x15aa027c56d0026 0xcac2c24051880a 0x50c1a640978b02) (w 0xbc420884bf0c8a 0x128404b85770212 0x3442bf8401080e 0x70c0ed85010182)) (q (w 0x102c0ec81c1037e 0x4c2c1856b0646 0x32c028804f0ada 0x482063c549024a) (w 0x37420081f30ed2 0x23409281e101da 0x15dc17886d7097e 0x49c02480c7080e))) (q (q (w 0x1442c0856b0a92 0x15b400985830086 0x97c3b282de818f 0x31c1ae866d073a) (w 0x12fc263808d0852 0x4c2c182f10dae 0x1442c0804f0086 0x101c2bb856d024a)) (q (w 0x1342063c56b0a92 0x1324338831504de 0x2842bc82ed0dae 0x101c2bb80c70a02) (w 0x15ac1918127008a 0x10c2b680130b06 0x31e2a480510b02 0xaec15685450b0d))))) (q (q (q (q (w 0x15e426884e50892 0x4c2c1809d0142 0x4f4096804f0086 0x15ac191854903ba) (w 0xd8c2bf40cf8ada 0x15d422c84250ed2 0xb7414482850072 0x101c0f985850aee)) (q (w 0x14842b7856b0802 0x1b5c25f808d0af6 0x4c2c180430b02 0x864134835d0ada) (w 0x131c21483a1073e 0x1442c080430dae 0x4cc0ed8163025a 0x140409e84d10272))) (q (q (w 0x160c02780c7019e 0x3dc2b685490026 0x31c06785010ad6 0x160c178808e8073) (w 0x15cc021856d0026 0x23e02885810072 0x15e417686550dad 0x15dc04785010142)) (q (w 0x160c2b58323080e 0x1604021856d0026 0xe601c857300a2 0x97c137879509a1) (w 0x1c2418a82290ae6 0x132435986710702 0x4c2c186d7097e 0x3e402780430ada)))) (q (q (q (w 0x15ac01c81030b02 0x1462b580e90a92 0x1a422c806d0001 0x26c04c803700ce) (w 0x9b436b84cb086a 0x3dc280403784d2 0x15b42b583230142 0x160c01b80510af2)) (q (w 0x40c2c080430026 0x14842b785490072 0x134405085010af6 0x15e405284e5014e) (w 0x15ac191856d00a2 0xa241078574806f 0x8bc16e83550ae6 0x161404b85770afe))) (q (q (w 0xca41ae8401080e 0x10a41bf8381073a 0x12fc263808d0d66 0x10c00985830dae) (w 0x40c2c080f9009e 0x28428085490072 0xc8c2b680510af2 0x140407b80370ad6)) (q (w 0x15b402885790142 0x1b6a01bc56b0646 0x54c0da4039891a 0x21c0da4043838e) (w 0xc2c36d404f8386 0xaec137865080a3 0x56c0a983da80cf 0x10e045804280d3)))))))) (q (q (q (q (q (q (q (w 0x1dc2047c44f0699 0x60204bc2f108d2 0xa2404b409b82b2 0x31e1c48094812f) (w 0x33e1e2835f01c9 0x152068c74d0269 0xf841f383c700ee 0x128c24d84330c92)) (q (w 0x34c00c40558746 0xb3203bc1810306 0x12941da40dd8f0a 0x3400884e081cb) (w 0x39e279800709e6 0x4400680070029 0x1c05a40158c3a 0xf441f640b58022))) (q (q (w 0x178c11785fa81d3 0x3de3dd819e81db 0x4fc0a281750a3d 0x3e637c83ab083a) (w 0x3400880070a69 0x42609f854a81f7 0x4362d282bb09cd 0xd0c2a587350ad5)) (q (w 0x20e04184e68243 0x3e41c881090241 0x106c1d540f987f6 0x3ea098c1d70243) (w 0x1c19b40fb8c1a 0x50e30d800d0022 0x3e420c81090755 0x78207cc3fb0262)))) (q (q (q (w 0x78a07cc0f90242 0x442234109839a 0x3e409f86728243 0x4c60cb817e81f3) (w 0x5261a2834107d5 0xae017802b0db1 0x934103822f0c4d 0x30c375402f849e)) (q (w 0x57e1768314829b 0xfba0b4c0a103c5 0x57a0b5c3d30342 0x5c113415f84de) (w 0x5c40bb808100fe 0xebc1c9836e802f 0x5bc250407f875a 0x1f0c0924081870a))) (q (q (w 0x3a4112876682eb 0x8941f740e98882 0x6963a883d5046e 0x5fa0d4c0f50e29) (w 0x60a0d6c16d02e2 0x5c0be41b3819a 0x105200bc16d017e 0xdc2c4417d85da)) (q (w 0x9bc157863a806f 0x1c4a0dec3150626 0x2d20e3c2f7015e 0x48205ac0c9001a) (w 0xbb430241218c42 0xbb426c41d78c7a 0x9404241db89be 0x63c0ab8180804b))))) (q (q (q (q (w 0x1a603483ee810b 0x34003801108a5 0x1c0088450831f 0xba422c41e9801a) (w 0xbb430141ef85d6 0xcac36441f58c6e 0xf4c1f641f7840e 0x168408885a4841b)) (q (w 0x1c29941118b3a 0x7a2109c011001a 0xaec2f341e98c3e 0x17fc109421589da) (w 0x190c17b85188427 0x3cc3a280dc842f 0x8660c980bf01d6 0xc5410a826109e9))) (q (q (w 0x19da10ac30f0626 0x8b42f242278326 0x8c62ef85090bc2 0x14c430280af0c0d) (w 0x171c304850d0c16 0x8ee32b8364815f 0x87211ec09f0e8d 0x760c182ab003a)) (q (w 0xbca120c65f0551 0x73c39d4245813e 0x83c21f8240849b 0x80c3b9420f868e) (w 0x7ec112874e8483 0x6040a980dd046e 0x194c30d424f832e 0x7a43e780190062)))) (q (q (q (w 0x64c01d425b82a6 0x324003802084e3 0x1cb42694021801a 0x9ce2d2859d0b42) (w 0xf6213bc76f0b29 0x77a13dc3970532 0x60a0efc09d049a 0x60a126c6af0942)) (q (w 0x137206dc18101b6 0x14440c7427d8146 0x9fe1c48692831f 0xb2139c27309cd) (w 0x168c2d28503078a 0x1a6a143c4e70b4e 0xc43ea428d839e 0x1bba14cc0e70f9e))) (q (q (w 0x1eec354429d8c36 0xad60b887b48563 0x1d4a15bc0050a71 0x2b405c42c7815a) (w 0x5e0b88016815b 0x1fa05cc0c30659 0x65c06e407f818a 0x37635784a08187)) (q (w 0x2ba040c6af0101 0xadc2a540af8bfa 0x63c1c486cc856f 0x540f485470062) (w 0x79c39f85408593 0x1c9c00d8482859b 0x17cc1168514859f 0x134a169c6390c0a)))))) (q (q (q (q (q (w 0x1df216cc5a10892 0x2342ed42e586be 0x165413b870508ea 0x164c2d185a509ce) (w 0xe441d642e9861e 0xbce0a3879e85d7 0xae2084c18d0211 0x3b62f185fb01da)) (q (w 0xae623586c306f5 0xa8c1f083490765 0x131423186b90c92 0x1cda180c289097e) (w 0x19d42c940398072 0x10a43984303884e 0x165417885028617 0x13a181c30305e3))) (q (q (w 0x64c0c4404f82b2 0x72c0e787ce861b 0x7040df87ce862b 0x440598130862f) (w 0x32411d8007001a 0x1abc1ee81bf0432 0x30a064c113032e 0x1cfa10cc0bf01e6)) (q (w 0x1dfc07243198326 0xf141c4832b0196 0x15a42af80cf819e 0x15942b185670ac2) (w 0x7840db81b301cb 0x64c01d81930632 0x1cc432586528077 0x1844076860e8647)))) (q (q (q (w 0x194a076c5eb0c2a 0x4e435543258d7e 0x27404143298076 0x49408181d5065b) (w 0x2f405f80b1019a 0x155a198c19303c2 0x15942b484ff012e 0xcde066868c812f)) (q (w 0x159c2aa8403012d 0xcc405081d5066e 0x6dc01d80bd017e 0xee0c9832903c2) (w 0x3ea04bc2e90b2d 0xa660c380bf8532 0x84c16482af0601 0xa7429780310242))) (q (q (w 0x640a9860d0266 0x142109c1810266 0x18d426e81bd04de 0x185c2fb86430c76) (w 0x164c21d85a280a3 0x14410985970b2a 0x774096813d0a1e 0x192412d8180837b)) (q (w 0x84e277831308f2 0x188430f80c70c35 0x53c00c801f0c4a 0x84c0fa8181003f) (w 0xf1419140c7825a 0x184c308860f0712 0x31c0fac6190c2a 0x1682063c12d09de))))) (q (q (q (q (w 0xb642cf85a70712 0x4b40fa80c70427 0x1f4c26e40c789de 0x185c321863b0c6a) (w 0x6f404e84ef018e 0x4b409981dd027a 0x17d422e802e818f 0xb4c1308475015e)) (q (w 0x3b411883130332 0x61c07e8127008a 0xbe27780970a1e 0x2be2fb806f09f1) (w 0x143c0558299005e 0xf14315402f832a 0x1e0c03a83a70c5e 0x19c07340758332))) (q (q (w 0x1f2a033c03103d2 0x19241f38357078a 0x198c13784790ca2 0x1d603a81db03ae) (w 0xf14144832b08c9 0x184c308860f0bf6 0x1d430c85eb0c2a 0x13bc017809f015e)) (q (w 0x1c740f08187032a 0xbe058803b018e 0x7e00c801f0c39 0x7d4063c4070425) (w 0x3b609e812d09de 0x78409e812d018d 0xbdc1378718818f 0x142c26b838906be)))) (q (q (q (w 0x17e42f985f10bde 0x4f406382af0bea 0x2c420686fb03c2 0x2c40f0802f01da) (w 0x112404e879c818f 0x13740288389042e 0x17dc321863b0c6a 0x4b409e80c70c2e)) (q (w 0x9ca028c0b103c2 0x3b60c380c7880e 0x151c073802d031d 0x101c143402d8062) (w 0x3b404f8195030e 0xbc028840d032a 0x2c401d81f300b6 0x134c1728596805f))) (q (q (w 0x165a028c5a10b3a 0x3b60288593055e 0x16940f08199825a 0x6f60f0813d080a) (w 0x165a03ac40300e9 0x101414341d7880a 0x61c0eb8075013e 0x6f40ca84ef032a)) (q (w 0x10142d280b1005e 0x7742534075805e 0x75e1c18125037b 0x1d40edc0d70472) (w 0xbe01d80b1005e 0x78425b812d0615 0x241c482b30ca6 0x15542af84e3078a))))))) (q (q (q (q (q (w 0x158c2b385610ad2 0x7c0c040758aca 0x240f08065025a 0xbc052803b00ea) (w 0x20c01780a5015e 0x20a03ac02f014a 0x29403a81f5880a 0x16c2664075805e)) (q (w 0x76c2a5421383e6 0x29403a8213080a 0x140a017c03b005e 0x14942cb84d3038e) (w 0x168c2d085990b1a 0xabc39e40758b4e 0x63c29780310a8e 0x70c0df81c101f6))) (q (q (w 0xabc13f418f836e 0x169c2d085970a06 0x6220e3c59f0b26 0x63c0e381cb039e) (w 0x9f43ce41db836e 0x132433886930e26 0x185c10b8519082e 0x18d41c483150c86)) (q (w 0x76c2fb86430c76 0xf1439e41db836e 0x168c2cb8503055e 0x6dc0c785930b4e) (w 0x76c20285a5065a 0x50a0c7c02f0076 0x104c26286490ca6 0x7a407383890566)))) (q (q (q (w 0x5429780310a8e 0x50e0db81bf0382 0xe2433a83c50649 0x169c2d185a10b3a) (w 0x50c0edc59f0b26 0xcea057c0af036e 0x7d40574213857a 0x6fc0e0851e815f)) (q (w 0x2bc25381f58a96 0xbc0ec818f014a 0xa1c2cb402f8076 0xbe009802e8077) (w 0x140a068c0d10561 0x63e2d385970d26 0x1f440ecc02d01f5 0x4e40f18187031a))) (q (q (w 0x50c18b42178266 0x4e410b8231880a 0x3ec01687ce842f 0x79c0e081870326) (w 0x85e10b84eb03ca 0xa7426282af060d 0x3ec16487cf0062 0x6fc202868703d2)) (q (w 0x79c0f180650272 0x85e0588217032a 0x7cc21885d70471 0x96e20280d70d46) (w 0x10140f486610029 0x4cc3e684ef0bba 0x63407887d1025a 0x78c0f282fd030e))))) (w 0xbc12d82170386 0x2178162 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(4,9298172429181195329719),(6,1026919682631073931),(8,1026919682631073939),(9,1974465),(10,1053941280395296874),(11,6973693518110560297104),(12,8412557571359201657000),(14,8486470663288825249975),(15,23021416409799551524972922849677535846072304214064),(16,1026919682631073959),(17,4169319985164316778513),(18,4381495706021261492624337325392006),(21,584376614251204040031361687691),(22,343045836832964138050997653887223339950136),(23,76171477310770968465432737),(24,76171477310752275358351477),(27,2064566),(28,309521584070648513798452412464),(29,623996742129880805814995976248),(30,124806650757288),(33,6899906541816393212043),(37,7674777888649368625296),(39,7121285486198928941203),(40,594280740356589466854653362224),(42,6076939512369244893484311719164267019316515797231794340896774),(45,74962256293718160435437736),(50,869297544769167533),(51,2810231495336859183298241877977127232538607633),(52,623997043402050974995499638963),(58,5111766455643049226865833124241496),(59,8523422685585540047020),(62,1515673),(63,75264524556531677361733805),(64,623997044361407791257462661287),(65,14362820760),(66,133602945179801),(68,9150566931049000927325),(70,3383643),(71,35063091988392191935791142),(74,2454458798891753094050231674617904),(75,614091407762758548815908929688),(77,102816686727315),(86,3689623562909368254474),(87,41875712504042078660502142461016342680),(88,1135039062526664878),(89,873790146729820294),(90,1026919682631098536),(91,873796743799586950),(92,626471412655375103085254189233),(93,14905419600110310195234),(95,41875712504037241112360111642633797688),(97,76171514204269011489185972),(99,614090803521214139897784049720),(100,76171513983568989845381297),(103,3732416490909682300185993473220668),(104,623996742093032377854448730280),(108,5111766427230119391734944244654167),(109,599232499111769452597506064552),(110,623997044361407791257462669479),(114,41875712504042078808148147696525754428),(115,810742502202212376),(116,76473745663680668939780273),(118,594280740356715590735507693616),(119,38386042613893747362376040610110496828),(123,8892141388229699272872),(124,139104396050625),(125,1008905284121591904),(130,70729134154481968390389898),(132,1139516820879220896),(133,869298094524981417),(134,1116994972370608217),(136,113648177709826069249294392),(138,12766119794732411084829),(144,1089970077414260850),(145,833262149740863630),(152,1121502422369714342),(154,9298244509318241452204),(160,596757225045819665082477830289),(161,23021416409799551524972931010295798170536035680377),(164,16711983320),(166,1116998273120706712),(168,8412728729037172129949),(170,101167352160403),(175,12987070839973862924305),(176,1089973376486105234),(180,1013416031648415901),(181,1121529912375124149),(186,614091105974070521880817033386),(190,14020088509750865256508),(196,102266662387880),(199,76170591614821959731970108),(204,594280740356715590737722474617),(206,170157800514327138535910292742315400511517),(207,8412526042313250930856),(209,37783101309053013277933585),(210,626472924366146514227314466984),(211,36574286205938771480215602),(212,1040455771153162409),(214,103916131229862),(217,101167352111273),(222,8523265057399088996513),(227,5111761502069503482040072811782204),(235,581901642305902578846705959073),(236,343045836833073079192454034578659120980024),(237,343045836833112709596349761039575592935484),(239,564558995374124356240726499467),(244,1080962878159519856),(245,15705358563),(246,1035941177416278150),(247,123314123386407214983479362),(249,16242262243),(250,106115557081256),(251,284758551601733291994249576486),(256,13651153631026661310546),(260,309521584107542001946609549368),(261,118761685901513),(262,1121529913448792245),(263,9150666051479267893455),(264,5111783787408652626005325860470984),(265,170161290326087661627166781299685985632281),(266,106394622792125097779667036),(267,5111781311528574028215480172896439),(268,76171514204247570341306537),(270,1035946125889749126),(271,15638126793),(272,123709823721632),(275,1085473625350676640),(278,4243188036150737166365),(280,343045836833112708386833551040647154434200),(282,936862535705018507),(283,1080992019110232232),(284,9150666051479267508390),(285,6789212565475876470904),(286,1085473625417687185),(288,14429085767),(290,106114483200145),(293,12322906976431257542726),(294,623997044361407791257462694068),(295,5111783787408652625986082460590248),(296,190770569625670),(297,8412728725739107090635),(301,5030636817228700831129318492332192),(307,1085463729074946190),(309,981904030141407378),(312,127006546518185),(313,614090803521065521110080823352),(314,8412728724089973891266),(315,1008926175781945437),(317,1117027414004392116),(319,37783101309056312416895005),(320,1080981022584717456),(326,1085473624679514269),(328,981902380739747986),(329,1089990970819895442),(334,8486371567602402451558),(337,12618090910408166268998),(346,12685074613),(347,16241868935),(348,1032479775976032704315389599826),(352,9187505488733838868674),(355,3689583026114675408906),(357,123708749971630),(358,72542670448853150797660304),(359,8929206034601488801927),(360,102262635233304),(365,104580053358429769665429575),(366,1558314196654506013),(368,284758551601751306392759222310),(373,1139543210835968173),(376,981886983818158173),(377,869295344739156113),(378,36573843430029008950460454),(383,8412728729038447247554),(385,337596333789352310742991209687108064608312),(386,9335079445721964413122),(388,1135030266232520860),(389,15680277460337686274096),(390,7121280983699685802156),(392,4169401060405654708298),(395,9150454359204419666040),(396,106115154452649),(407,69823878667341090608521391),(409,1062978720112394410),(410,136355079839911),(411,8670811988390934077609),(412,2454431560583041301546289728946210),(421,35063091988392191936053318),(434,1026919683100868776),(441,1135039063399416012),(450,9187577558973266985127),(459,1117027414004408500),(460,8412584592956831686803),(461,1135037413930541228),(495,105565197271208),(505,4908912642396202648349303235002568),(527,7121289989798824870048),(530,15089887040847405711394),(532,3481969),(533,235851754471504),(537,3547409),(538,3547421),(545,14942313105852063088706),(556,15052993570294320398402),(557,1121502422705299616),(558,3383631),(559,2842959),(560,113813011087441),(563,3514711),(569,309521584070648513799190675530),(575,123706736386201),(578,3023207),(580,1670892643272114214),(584,3481963),(586,1080992019110232231),(590,4169450606599229603919),(595,127005942538415),(598,1990830),(604,1697925785505693725),(605,414381198866505802),(606,1558304301049856079),(608,209463475404888),(609,226505905635408),(629,106115020226720),(631,1117015867252736089),(638,4464580493531446706232),(653,1135026963334570077),(659,102264380407942),(661,105562915291270),(663,963869287847886934),(665,981864992377716826),(667,64080595611984007657504902),(670,12765709907790410670109),(672,72542670448848202592682128),(675,1135006073687965820),(696,7084391996402578055336),(738,963850593868234838),(741,1040449725382910154),(742,1661896989761962044),(743,37783212016548399215509552),(745,623997044324487282064988283088),(750,1135013221050491004),(802,3383655),(804,3449209),(806,9335169526511208620205),(809,13872496542763753201752),(811,15369437304),(812,36574286196931022469922886),(813,1117020816129319080),(814,1914086473058533414),(816,309521583996834513706558095408),(819,1085495067303862445),(823,9298010295746184970396),(824,3514721),(828,2892123),(831,869298093920985248),(832,1139516820342284448),(833,72844938756707061037490322),(834,3416445),(836,1135028616763613340),(837,968374534997622918),(839,1761475),(842,13356005721448725102666),(844,614091407762758549366939779218),(846,1139543209829310624),(847,1040432130981970062),(848,105565666336851),(851,932347939015483531),(857,3383659),(858,1666430276203339874),(860,3383667),(867,2072768),(869,113812742193227),(872,1085473625619144864),(873,103915594293390),(874,12281339943),(877,13577366650333239574576),(878,114363102093451),(880,74962293209726508034818248),(882,8412728726839155589314),(883,36574286205935472274456632),(884,13577312602188029493265),(886,76171514204269013838266580),(888,1558304301117038671),(890,9150598488137598763160),(894,76171219020335037466517712),(895,36574175471427284195803161),(897,436899747497443410),(899,34156139369264188121284678),(901,1121515067424563317),(903,1121520017039089872),(904,16308920494),(909,136902151168166),(910,869298094457921712),(911,190229135458395),(912,4464634540575601393744),(913,106115221553213),(914,14430126151),(916,123706736386193),(917,1612380482799722594),(920,13577348635934797389872),(921,1661887092479361103),(924,132506990485680),(927,101167352127657),(928,72846193360509895997669536),(933,1121502422705299632),(938,102816619479187),(940,15101239470),(942,100617260753031),(945,133603213639863),(952,14020088512500852293692),(954,133605160050835),(957,1589832797848731696),(962,76171514204269013099806900),(963,76170628652458287555674268),(964,9298172442926029996188),(966,36574175493945280184918033),(968,1139516821147680944),(971,9187347846252058771629),(973,118761685573767),(976,869295345141883040),(977,824239005419749462),(978,1139516820946280621),(979,96768768655499),(986,103916198355125),(988,869296445190422700),(989,16175112368),(992,8486475169637231820934),(994,75264635363083714307678375),(995,9187577558970179969199),(996,16242204843),(998,8486335540454650929254),(999,1116991675178483832),(1000,7121276479000144109688)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1779136,get4 s1779136 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1779136 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x4cc09c818d0311 0x4f403a85a484fb 0x6340f1407589de 0x16c19f803d065e) (w 0x752143c1330272 0x6540f18017802e 0x1d609e813300ea 0x79c0c381950075)) (q (w 0x72c0c4403b80ea 0xec13e81e300eb 0xc3214cc1330272 0x13ac0f281e7039e) (w 0x2c410b803b0532 0x6dc3b8403b805e 0x12c4004868503c6 0xacc110865305ce))) (q (q (w 0x157c27182cb078a 0x158c2b385690aaa 0xbc01d86f50aca 0x14bc1598660842f) (w 0x542ee80e703d2 0x61c0c687d10f9a 0x4e409681e3080a 0x85c09c82310266)) (q (w 0x101c3c44217805e 0x1bd410b825b0596 0xb3210bc03b005e 0x6540f181f505e6) (w 0x17343984221805e 0xa7420280150712 0x4e40f481b7025a 0xc412d8113037e)))) (q (q (q (w 0x17741108139062e 0x6540f18113037e 0x78a10bc02f042e 0xbc10b81c30012) (w 0x10140a1403b8076 0x64c3dc87cf04b6 0x7940f381c1032a 0xee017803b09d6)) (q (w 0x9f40f18139015d 0xbc01d854b050e 0x4cc09e8016815f 0x4e403a819503c6) (w 0x78c01d854b0266 0x5e01780af032a 0x168c0ed84030605 0x73c2d281b70b4e))) (q (q (w 0x794275803b061a 0x5c0f38195030e 0x1f240924075805e 0x64c03a805b01ae) (w 0xec2a5801703ce 0x7d420f4017805e 0x4fc27580f68077 0x5d201dc2270076)) (q (w 0x7942a58117021e 0xec06281450da2 0x14200bc02f002e 0x20a017c13d025a) (w 0x66201dc0170802 0x5c200854b027a 0x10042d2803b014a 0xef40bf4051802e))))) (q (q (q (q (w 0x4e4028805b01ae 0x5c200854b03ba 0xf9c25c850280a3 0x1674139835f013e) (w 0x16942d385a10b2e 0x7840ca808280eb 0x14600b80510802 0x1692057c26d0885)) (q (w 0xec04e80a5038e 0x10041fe8051036e 0xef40c24051802e 0x129c0c9805b01ef) (w 0x73c33f411781ae 0x7943d381048287 0x92082c28701ae 0xffc148826b03f6))) (q (q (w 0x5dc0aa875d0782 0x4e40f1817902ae 0x6240ca81e7027a 0x6540f381390266) (w 0x14408281eb0076 0x5c200854b07fa 0x13f42cb40178026 0x1cac0bf40258b4a)) (q (w 0x25424b814f0c8a 0xf141958389073e 0x59c056403b86be 0x104c1f180e30052) (w 0x19241a6837d06fe 0x126c32286b30d0a 0xf141cf84970932 0x15841af83890656)))) (q (q (q (w 0x159c2b4855f0aca 0x14609685630ab6 0x24056c72301c9 0xf82071c0510162) (w 0x192402983e300f6 0x1ba4251849b0866 0x1014071405384ca 0x7c11d407b8802)) (q (w 0x4b409c818102a6 0x38e18584c6803f 0x80c36d848506a1 0x39612c825d04be) (w 0x7e03d8065003d 0x7c0f081af0301 0x3ec15d8660803f 0x177400a81e901ce))) (q (q (w 0x4b409987cd0fa2 0x39e0c9818d030e 0xbb404f80c709b1 0x3ec05f802d00ce) (w 0x1a9c02487a2805b 0x1341b9802a8093 0x49420380d50d32 0xa84055804f0092)) (q (w 0x3140f28193031a 0xaa2015c0fd024e 0x7e40fe81ed05aa 0x15c020811906e6) (w 0x3f4093802b008a 0x6340c381e5005a 0xb600480e70326 0x1060e081c303b1)))))) (q (q (q (q (q (w 0x98409380450bd1 0x151c37f80fd0056 0x186431e862f09f6 0x6340c38041005a) (w 0xb600480e70326 0x179c10a86790de1 0x27c02280890c12 0x3f40158407024e)) (q (w 0xc5c31a87cf03ca 0x39c01686170c86 0x7c0c681930012 0x1014200807b002e) (w 0x2b40ad8050803f 0x7c0ca818102b6 0xd7c195808e8057 0x7a401880190c36))) (q (q (w 0x3343e780150242 0x54c0a7802b00ca 0x6040ad81830196 0x56202801f032a) (w 0x7e0c180eb01b5 0x4cc015c1390311 0x167c01d859c805b 0x4b42d385a30b42)) (q (w 0xc600a85a5002a 0x16842cf80cf0b39 0x1c941a7403b8b46 0x60c0b080cb00c2) (w 0x6dc01d404182da 0x540f085a70b4a 0xb42a540318062 0xb1a01dc18d002a)))) (q (q (q (w 0xdfc39880e10052 0x1acc214834d06fa 0x12bc25b81650c8a 0x8240838111034e) (w 0xf141af83890656 0x16642cf859d0312 0x542d385a30b42 0xc40c9818d030e)) (q (w 0x165a014c0150b4a 0xc6273818f0576 0x12620b83ff05e1 0x95c2ca82f10e3d) (w 0x97c132859107fe 0x10a41a7839d0406 0x12fc263808d0c8a 0x134c0c180cb0092))) (q (q (w 0x6240e78031014e 0x79c0f081b70366 0xe241af8029005a 0x542a585a70b3e) (w 0xb7c36585908063 0x165428182f10a7a 0x13c0e58168809f 0x19142cb834f0406)) (q (w 0x134c24b878d011a 0x4b409e811f0e62 0x13e065838906be 0x12fc141808d05b9) (w 0x5e428180490782 0x13c0f081b70396 0x55c1ff817f0b2a 0xa40f584e70062))))) (q (q (q (q (w 0x152c2d3859f0712 0x9bc2154031802a 0x134c2cb84c905ee 0x2940db85030092) (w 0x79c0f081df0146 0xb406a80cd016e 0x604042818302ba 0x167c1c4854b0062)) (q (w 0x542cd85a70b1e 0x168400a859d0052 0xc601d802d802a 0xee2cb810d00e9) (w 0x2341ff81150b29 0x198439882ad092e 0x1042027c389030e 0x2ba028c3cd05f2))) (q (q (w 0x8ac16f405784d2 0xaf41ff84590b2a 0x19241f183e7081e 0xe7424b849b011a) (w 0x6e405d842500ae 0x14942c685990712 0x144024804f025e 0x29c05084d30a06)) (q (w 0xe241af81870076 0x624083819509ce 0x12201dc193031a 0xec0f281b7039e) (w 0xe240188029002e 0xb40c9818d0312 0x15c05d4029802a 0xc9c05384d3025e)))) (q (q (q (w 0xf3c15682bb0b2e 0xf8c1f3825f079a 0x10a4324839f073a 0x41c01484c7098a) (w 0x1634292818909ce 0x6340c380150b32 0xd7c0168193032a 0x169c00a859f0712)) (q (w 0x168400a859d002a 0xa600a85a5002a 0x134c137877b02bd 0x602016c12d027a) (w 0x1dc425f86450082 0x165401681e1036e 0x5c17b854b0806 0x962016c35f0b46))) (q (q (w 0x94a018c333023a 0x97c2c880310466 0x4b42cd83a30dd2 0xa140c582128063) (w 0x192416e81110ca6 0xc424b849b011a 0xf14292858d070e 0x16542d0859d06be)) (q (w 0x38c20840318806 0x4e40c481630062 0x16742d0812d0266 0x1e43294031878a) (w 0x10d432480990222 0x6dc3b884cb098a 0x100c178803103c2 0x29c27384d30a96))))))) (q (q (q (q (q (q (w 0x5c0168597014a 0x168c1e285030052 0xb600a859d0b42 0x79c08987b503a9) (w 0xff400a802d03c6 0xb600a85a70052 0x16541a7824105b9 0x3fc09284030196)) (q (w 0x12bc04686450a96 0x6241e2835f0222 0x5c2d1859d0a06 0x64c0c681870052) (w 0x168401681dd002a 0xbc43b84031802a 0x4cc0f28403036e 0x44425886850a96))) (q (q (w 0x61c2d18189078a 0xb40c9818d0052 0x542d38031002a 0x1c82016c02907fa) (w 0xf141af82bb04de 0x1674273859709a6 0x28404f809d0b46 0x72c015801e8063)) (q (w 0xc40f181e7039e 0x62200fc015005a 0x152a015c273048a 0xb401881890286) (w 0x7c0c9818d002a 0x7c00a85a0803f 0xa41fe80150b4e 0x7c00a85a4803f)))) (q (q (q (w 0xbec0dd819c802b 0x8c01c85cf05f2 0x7e13283c50712 0x4b40f081b701dd) (w 0xe2406f80d3003e 0x7a011c265078a 0x784096805306d6 0x138c267802303ea)) (q (w 0x154c23f80a7078a 0x15942ad851d0a9e 0x83c2b080b109fe 0x5c00a840503e6) (w 0x2405840178ad2 0x5e2b180170013 0x16c00fc193094d 0x10140f980170047))) (q (q (w 0x7ca00bc54b002a 0x5c06b805b03ae 0x12b400bc01504e2 0x5e00a8017022e) (w 0x44c2a080c100ed 0x7d40a381e303ce 0x5c00a81e703c6 0xa415a81d48053)) (q (w 0x5c0f181e70226 0x19ba014c54b0012 0x79409281b1021e 0xa406b828703ce) (w 0x2c200bc015002e 0x240f140298142 0x152c00b81c30052 0x4940de82868013))))) (q (q (q (q (w 0x7c02d81f30706 0x3dc004801501ae 0x2406b801f00b6 0x5e2b38009802a) (w 0x8e40f984050b49 0x5c004801f01ae 0x7c11c80f7002a 0x4c00a801701ae)) (q (w 0x560c981b28013 0x152c00bc3fb0011 0xa607685a4803f 0x4b4016c1cd0e39) (w 0x42a014c0290312 0x1e94055802903a6 0xc62cb8273030e 0xc404f83f9012d))) (q (q (w 0x1e940d980288063 0xa601881950146 0x2401480a50105 0x241fa801f002e) (w 0x1a043d081888053 0x2401480318212 0x9da014c01f002e 0x61c015802507f2)) (q (w 0xd7c2cb81890f4a 0x1e92012c5a50b3a 0xb40c48025032a 0x5400485a5005e) (w 0x5c2d0801f002e 0x32c24483b6804b 0xa9c0c1814f0506 0xcac1af81950302)))) (q (q (q (w 0x168c2ce859f09ce 0xfdc01282ad0576 0x165c00b80090052 0x1b541a84025802e) (w 0xaa41418203076e 0x942d2402b854e 0x168400483f5002e 0x1ae40154025802e)) (q (w 0xd7c1f384af0c8a 0x2e41eb82748057 0xbe10583050642 0x994035806d00a9) (w 0xb4096802f0b22 0x61c0c587a50312 0x166c1af80150056 0x14942c685990b1e))) (q (q (w 0xfdc2cf85a30656 0x7441ca841c8057 0x8d201cc189072e 0x60c1cc868b023e) (w 0x1ccc374403b856e 0xec2c8404184ca 0x4b41fc85950082 0x1b9401c818d005a)) (q (w 0x134c015831f0636 0x163c2cf84e70a06 0x29c05280a10b36 0xd7c00483f7002a) (w 0x7c01480250b3a 0xfd400b85a5002e 0xe1c383402b8012 0x9ec154841d0406)))))) (q (q (q (q (q (w 0xcac00a818903a2 0xe61fb859f0b46 0xe40c6802f0059 0x82c182832104be) (w 0xe2017c58f0b36 0x12ec09682e7005a 0xfe42ca822f0082 0x164413283f70b3e)) (q (w 0xa401582ad005e 0x29c2698009003e 0x16941af8017004a 0x241fa80170b3a) (w 0x2400f80170062 0x67a00bc0170b42 0x19343dd802d002a 0x2400b801f027e))) (q (q (w 0xfd40f98022802f 0x2400b83f7003e 0x16412a804c8047 0x4a434e82eb0036) (w 0xb40cf835b0f4e 0xd0400f813f01ae 0xfd407c827103e6 0x2400b83f70046)) (q (w 0x5e07e80b48013 0x153200dc0cd0f4d 0x7240da401f8012 0x96004858a8047) (w 0x127439084610b59 0xcac32c82290406 0xd7c1c483c508e6 0x16e42e185bf0b76)))) (q (q (q (w 0xa600485bd080a 0xcac10182830695 0xaa4153835f078a 0x16e42e185bf0b76) (w 0xabc2de84050b5e 0x10040048029055a 0xbb4260817c8053 0xa601480248057)) (q (w 0xaec274807d0301 0x162c1fd8028805f 0x12f42d640298012 0x1702018c5bb0b62) (w 0x92a014c0290012 0xa543e0403988be 0x8b201dc29303f6 0x16fc2d78505055e))) (q (q (w 0x410281ee8083 0x1cc03882a30626 0x16e42df85af055e 0x119c2d485b50a52) (w 0x12ac10040018ce2 0x4144832b0b86 0x16fc2d785bb07f6 0x100401380090b72)) (q (w 0x242d84001880a 0x6d2000c001004f 0x11d40db86b90d6a 0xae17683130056) (w 0x12a410180cb0cb9 0x1f41da82a90306 0xaec01784e9029e 0x170c1e2802b055a))))) (q (q (q (q (w 0x16fc2dd83fb0656 0x40400080090b72 0x9c2008405003e 0xc4c15c84768003) (w 0x170c0178289078a 0xbb42df85af0b76 0x2429585c302b2 0x342015c00107f6)) (q (w 0xfec0b881b50236 0x33403e814d07be 0x1a2c3aa81590136 0x7c00080090056) (w 0x9c20084050052 0xec10e4001804a 0x6e09d801a804f 0x601284070001))) (q (q (w 0xce2015c0410b61 0xf840dd82850456 0x1dc438182df02c6 0x16ec1ef8505078a) (w 0x16e42df85b10b86 0x11d404685a90a52 0x11e432484770d0a 0x1a0c01dc51b0626)) (q (w 0x2c019808b0036 0x7c0008009001e 0x3642e2400f8052 0x21c01540418a66) (w 0x53401d402b8082 0x26c0c280cd00fa 0xac345805d010e 0x7c0008009001e)))) (q (q (q (w 0xa9c15785ae801f 0xae00782ad0012 0x6c3418019005d 0xa4c3d181ff0066) (w 0xabc01581f100be 0x7c0008009001e 0x14aa007c4090052 0x3c2c580910126)) (q (w 0x162c20280010012 0x100401283fb0012 0x3c400b4001804a 0xb3a007c1290256) (w 0xd0c1d44005800a 0xe6c1d640178682 0x91c2e586e08037 0xa7c1e0401f847e))) (q (q (w 0xe43784029852e 0xae2ca85910b3e 0x86c1f583b90549 0x10042b5402f8446) (w 0xefc19a81848067 0x61201cc2a70552 0x174c3e0403b8f36 0xff41fa80170006)) (q (w 0xefc01d4017863a 0xe400b82a70a4e 0xc741fe83f50dfa 0x5e200859b0eea) (w 0x162c208870b0011 0x12fc00b85a10712 0x167c2d386f1011a 0xb9c01985950b22)))))))) (q (q (q (q (q (q (q (w 0xfd4344840107fa 0xa94101802a802f 0xc9c3c3825f052e 0xff41fa82e7002e) (w 0x2842c540178802 0xc9c01780248057 0xcc2cd81510056 0x6a00bc401002e)) (q (w 0x92a00dc28d0296 0x8bc22e808d05b6 0x90c0148536804b 0xf4006873906ca) (w 0x3d400d8011000e 0x1eec275839b026a 0x52c122823d013e 0x130a003c3fd07ea))) (q (q (w 0x6e1308011804a 0x162a008c2630021 0x4426940258802 0xc241738025000e) (w 0xff42cf85910b2a 0x10041fa80170b2e 0x1c00d85a0800f 0x165c2ca85910b3e)) (q (w 0x10041fe82e7002e 0x461888596800f 0x15aa00bc0130049 0x168400882c50012) (w 0x167c1178025002e 0x1c15685950b22 0x1a3c20083fd05ce 0x12441178694800f)))) (q (q (q (w 0xa6c153401188de 0x1c15383f3052e 0xcdc0f9400785fe 0x53400c80f10352) (w 0x5e06b84a7030a 0x8da00dc25500fd 0x9440184025843e 0x81c1bc822f0492)) (q (w 0x1bc274402985ae 0x6c012402b80fa 0x44c37682a9009a 0xa2c0da83fb0da6) (w 0x16dc153828f00be 0x15c41ef815901ae 0x354059809b0322 0x1534066858b0b56))) (q (q (w 0xb842d6401b8ada 0x16ec02282030506 0x16fc15482a70b62 0x100420384050da6) (w 0x35c2dc80cb036a 0x6442b883df02b2 0x16ac06a80b30136 0x15b42a680cd0b16)) (q (w 0x17c153401b8036 0x153406a80b30036 0xd2a00dc56d0b56 0xf1419585bd06be) (w 0x46c2e185bb026a 0x17c0da83fb0206 0xa9c32d82030506 0x5c420085bf0552))))) (q (q (q (q (w 0x6c2e0814d0356 0x35c2dc80cd055a 0x2cc04d807d02b2 0x15b42d5854d01aa) (w 0xcac32c40258b16 0x16ec1e282030b7a 0x46c154865b026a 0x10040da84050b7e)) (q (w 0x17040a681ab02e2 0x1f406b85b90036 0xfec2e180250136 0x16ac06a80b302b2) (w 0x15342b680cd0b16 0xf1419586e6805f 0x10142df82830b76 0x5cc2e0840100c6))) (q (q (w 0x162c2b681590322 0x9fc2dd4031830e 0x72420285bd0a0a 0x6d433385b3036e) (w 0x15c416082c507d2 0xbc01883df0356 0x3342db83fb0b86 0x1f40ac80d70b72)) (q (w 0x153406a80b30136 0x942c5856d0b56 0xcac3928350805f 0x11d420286450b76) (w 0x16cc2df82ef0626 0x53400d82c50802 0x9406b85b90196 0x21c28280910b62)))) (q (q (q (w 0x17c2c5809b00fa 0x3542d580b3005e 0x1d0200dc54d0ada 0x9d400f81410152) (w 0x16dc16186e5057e 0xd7c2de82a70b56 0x874155820305ea 0x35c2dc80cb0cb6)) (q (w 0x1f40c38087004a 0x6442e0802f00be 0x26c066801b07be 0x16ac2a680d50166) (w 0x16ca00fc58b0ada 0x6442e0801f0002 0x2cc04d801b07be 0x35c06a858b0b56))) (q (q (w 0x6e2b6854d019a 0x7e2b681b30a99 0x4b409b81a30b79 0x22c01183de804b) (w 0x14f2011c58b0086 0x742d740118022 0x16bc0fb82830512 0x9c2d885bb0196)) (q (w 0x53c20384050306 0x16fc25385b90302 0x2c00182490ada 0x162c3b1854d0b16) (w 0xa24014401d8ada 0x35404d852a805f 0x742b6854d0b16 0xbe01785ae803b)))))) (q (q (q (q (q (w 0x762b6801d0305 0xe242e083c50129 0xfec2dd85c30102 0x6413384050b7a) (w 0x10042df8181029e 0x129c2dc801f0b6e 0x4ac353812d0ada 0x162c08085ad008e)) (q (w 0x2ca00cc01d0a9a 0x60c0c080d502b2 0x15342c585ab0032 0x1bc2d740198ada) (w 0x13a42b681850036 0x6200dc01900fa 0xa42dd401d8056 0x101c20286a10b62))) (q (q (w 0x101c002401f8b16 0x56c0ac85ab016e 0x16bc2c5856d0036 0x15342db800f003a) (w 0x6c00c817b02a6 0xba002c58b0ada 0x16e420385b1004e 0x15b42c585b7002e)) (q (w 0x11c2d6800b0006 0x6403e80050a9a 0x10142dd400f8b7e 0x3e2c5800f002f) (w 0x16e4013801f0b5d 0x16ec01287a701ae 0x170c20384050b62 0x6440cd83df07f6)))) (q (q (q (w 0x16b426a8401001e 0x642b68047007e 0x162c002800b0006 0x3942d6400f8a9a) (w 0x16fc01a832b0022 0x1b4c2de8401036a 0x32c34f85b904ce 0x8c2828127025a)) (q (w 0x4ac0bd86c70b86 0x6400781230ada 0x15342c580050202 0x1b7413c85bc8023) (w 0x16cc2d7802701ca 0xd4000806f0656 0x10040da85c10b7e 0x4400681710322))) (q (q (w 0x1f427485b70b62 0x1a7c2dc800b0006 0x170c093812d0196 0x15b4095817b0d8e) (w 0x40400c800f0246 0x101c2a6858b000a 0x62c580170b16 0x1a001c1a10419)) (q (w 0x602002c70f058a 0x1e141f840078102 0x116c06481e68017 0x894034400d832e) (w 0x56c005823703f6 0xdc4005400f82a6 0x1dc040400b8336 0xd940cd800b0306))))) (q (q (q (q (w 0x2c2005c15302b6 0x71400640118026 0xfec01b400d88b6 0x5bc06e40178ad6) (w 0x1f1c25381830302 0xfec2008009032e 0x6600080170026 0x6e0008009002d)) (q (w 0x30a008c3fb0021 0xfec025824f06a6 0xfec005401d817a 0x1d643948275003a) (w 0x60438881530022 0x6c0cb800d0306 0x642a9855d0aa2 0x2e00080170026))) (q (q (w 0xeec0c487a50499 0x60c0c0816f019a 0x240cb87c7094e 0x4c00b800b0a96) (w 0x89424a400b8002 0x55c0b580030262 0x6340d681e28007 0x1d8c10c800e8023)) (q (w 0x3e0cb874b0302 0x2a009c0130001 0x52410840198346 0x760c881a48037) (w 0x195c11d802102fd 0x7e004819707ba 0x7a010c71b0011 0x240cb87a5002a)))) (q (q (q (w 0x24006854a802b 0x7c00881790f8a 0x116c0cb81e70226 0x65c0f3873f0012) (w 0x7543a5400d8012 0x8dc00180bd01e6 0x92414082230036 0x240cb83f10016)) (q (w 0xc3c03782d08023 0x1a2200dc00907ba 0xa9c387800505c6 0x6c2c982c50022) (w 0x65c1ee86570b1e 0x3405080a70012 0x152a002c00b0492 0x140048197094e))) (q (q (w 0x133a005c405000b 0x60c06b800d014e 0x7a006c009032e 0x243cb874b037e) (w 0x101c00c85568023 0x4b42b485630ac2 0x35c006800b0022 0x65c002818301a6)) (q (w 0x3c004400b8012 0x372006c00b000a 0x2c00681bf0802 0x240cb80050306) (w 0x7c066854a800b 0xb43c881d10042 0x2400281970e96 0x7c3d280da8017))))))) (q (q (q (w 0x65c0748319003a 0x2c1fd800d8012 0xfec002400b800a 0x35c01040058a96) (w 0x160058005001f 0x240cb87910a95 0x32005c02d002a 0xfec2a5800b001e)) (q (w 0x1600280b10017 0x5e406e83bb0301 0xe14005811f0e96 0x1400781970042) (w 0x1b4c3a5400d8012 0x24001801f0266 0x140078021019a 0x65c0058007001a))) (w 0x140108009001e 0x80170026 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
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
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u143 := negOk (f:=f) (i:=143) (fun eq => h143 ((endpointIff z 14 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u59 := (R u63 (R u31 Z3243 31) 63)
  have u55 := (R u63 (R u31 Z3245 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u11 := (R (R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47) u143 143)
  have u32 := (R u63 (R u31 (R u15 Z1563 15) 31) 63)
  have u29 := (R u63 (R u31 (R u15 Z1569 15) 31) 63)
  have u27 := (R u63 (R u31 (R u15 Z1572 15) 31) 63)
  have u23 := (R u63 (R u31 (R u15 Z1573 15) 31) 63)
  have u75 := (R u11 Z512 11)
  have good : Claims4 f s1779136 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 (R Z1745 u66 66) 98),(R u127 (R u125 Z3163 125) 127),Z4127⟩,⟨(R Z614 u75 75),Z2060,Z3765,(R Z614 u75 75)⟩,⟨Z1063,Z2367,(R Z3944 u27 27),Z1063⟩,⟨(R (R (R Z1390 u75 75) u95 95) u123 123),(R (R Z2724 u55 55) u61 61),(R Z4045 u27 27),(R (R (R Z1390 u75 75) u95 95) u123 123)⟩⟩,⟨⟨Z158,(R u98 Z1836 98),Z3325,Z4148⟩,⟨Z819,Z2170,Z3831,Z819⟩,⟨Z1167,(R (R Z2482 u111 111) u128 128),(R Z3983 u27 27),Z1167⟩,⟨Z1433,(R (R Z2883 u55 55) u64 64),(R Z4061 u29 29),Z1433⟩⟩,⟨⟨Z332,(R u98 Z1937 98),Z3496,Z4166⟩,⟨(R u82 Z909 82),Z2252,Z3874,(R u82 Z909 82)⟩,⟨Z1218,(R u98 (R u82 Z2583 82) 98),Z4012,Z1218⟩,⟨Z1528,(R Z2962 u123 123),(R Z4077 u32 32),Z1528⟩⟩,⟨⟨(R u65 Z452 65),Z2019,Z3684,(R u65 Z452 65)⟩,⟨(R u18 Z971 18),(R (R (R Z2302 u13 13) u47 47) u61 61),Z3921,(R u18 Z971 18)⟩,⟨Z1286,Z2653,(R Z4029 u23 23),Z1286⟩,⟨(R (R Z1654 u95 95) u128 128),(R (R Z3092 u59 59) u64 64),Z4104,(R (R Z1654 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1770,(R u125 Z3175 125),Z4131⟩,⟨Z651,Z2076,Z3789,Z651⟩,⟨(R u18 Z1081 18),Z2378,Z3949,(R u18 Z1081 18)⟩,⟨Z1410,Z2755,(R Z4049 u27 27),Z1410⟩⟩,⟨⟨(R u1 Z213 1),Z1852,Z3335,Z4154⟩,⟨(R Z824 u79 79),(R (R (R Z2221 u75 75) u111 111) u123 123),Z3839,(R Z824 u79 79)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2488,(R Z3987 u32 32),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1444,(R (R Z2906 u119 119) u128 128),(R Z4065 u32 32),Z1444⟩⟩,⟨⟨Z345,Z1958,Z3546,Z345⟩,⟨(R u82 (R Z916 u66 66) 82),Z2259,Z3878,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1226,Z2597,(R (R Z4017 u23 23) u27 27),Z1226⟩,⟨Z1534,Z2971,Z4084,Z1534⟩⟩,⟨⟨Z472,Z2027,Z3733,Z472⟩,⟨Z995,Z2330,(R Z3925 u32 32),Z995⟩,⟨(R u18 Z1306 18),Z2664,(R Z4033 u23 23),(R u18 Z1306 18)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3117,Z4113,(R u34 (R u1 Z1663 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1790,(R (R Z3198 u61 61) u64 64),Z4136⟩,⟨Z663,Z2112,Z3806,Z663⟩,⟨(R u82 Z1109 82),(R (R Z2456 u47 47) u64 64),Z3954,(R u82 Z1109 82)⟩,⟨Z1424,Z2794,(R Z4053 u29 29),Z1424⟩⟩,⟨⟨(R u65 Z233 65),Z1872,Z3397,Z4158⟩,⟨(R u18 (R u1 Z840 1) 18),Z2230,Z3859,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1203 u23 23) u32 32),Z2537,Z3997,(R (R Z1203 u23 23) u32 32)⟩,⟨(R u125 Z1482 125),Z2912,(R Z4069 u32 32),(R u125 Z1482 125)⟩⟩,⟨⟨(R (R Z377 u7 7) u16 16),(R (R (R Z1984 u7 7) u47 47) u55 55),Z3613,(R (R Z377 u7 7) u16 16)⟩,⟨Z950,Z2268,(R Z3901 u27 27),Z950⟩,⟨(R (R Z1256 u27 27) u29 29),(R (R Z2620 u55 55) u59 59),(R Z4021 u23 23),(R (R Z1256 u27 27) u29 29)⟩,⟨Z1541,Z2992,Z4094,Z1541⟩⟩,⟨⟨(R u15 (R u11 Z525 11) 15),Z2039,Z3739,(R u15 (R u11 Z525 11) 15)⟩,⟨(R u82 Z1007 82),Z2339,Z3931,(R u82 Z1007 82)⟩,⟨(R u82 Z1325 82),Z2691,(R Z4037 u27 27),(R u82 Z1325 82)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z3122 u123 123) u128 128),Z4119,(R u98 (R u65 Z1694 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u34 Z1811 34),(R u125 Z3211 125),Z4140⟩,⟨(R (R Z694 u13 13) u16 16),(R u98 Z2151 98),Z3827,(R (R Z694 u13 13) u16 16)⟩,⟨Z1126,(R (R Z2461 u16 16) u64 64),Z3959,Z1126⟩,⟨Z1428,Z2802,(R Z4057 u29 29),Z1428⟩⟩,⟨⟨Z261,Z1903,Z3489,Z4162⟩,⟨(R u82 (R u65 Z866 65) 82),Z2240,Z3863,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1213,(R u34 (R u18 Z2557 18) 34),Z4006,Z1213⟩,⟨Z1519,(R u125 Z2944 125),(R Z4073 u32 32),Z1519⟩⟩,⟨⟨Z388,(R (R Z2008 u111 111) u119 119),Z3641,Z388⟩,⟨Z962,Z2281,Z3908,Z962⟩,⟨Z1273,(R Z2644 u123 123),(R Z4025 u23 23),Z1273⟩,⟨Z1644,Z3015,Z4099,Z1644⟩⟩,⟨⟨Z581,Z2045,Z3760,Z581⟩,⟨Z1023,Z2348,Z3938,Z1023⟩,⟨(R u82 Z1332 82),Z2700,(R Z4041 u27 27),(R u82 Z1332 82)⟩,⟨(R u98 Z1735 98),(R u127 (R u125 Z3153 125) 127),Z4123,(R u98 Z1735 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1746,(R u127 (R u125 Z3164 125) 127),Z4128⟩,⟨(R Z615 u75 75),Z2064,Z3774,(R Z615 u75 75)⟩,⟨Z1064,Z2368,(R Z3945 u29 29),Z1064⟩,⟨(R (R (R Z1392 u75 75) u95 95) u123 123),(R u125 Z2744 125),(R Z4046 u27 27),(R (R (R Z1392 u75 75) u95 95) u123 123)⟩⟩,⟨⟨Z159,(R u98 Z1837 98),Z3327,Z4150⟩,⟨Z820,(R (R Z2191 u47 47) u59 59),Z3832,Z820⟩,⟨(R Z1176 u95 95),(R (R Z2484 u111 111) u128 128),(R Z3984 u27 27),(R Z1176 u95 95)⟩,⟨Z1437,(R (R Z2884 u55 55) u64 64),(R Z4062 u29 29),Z1437⟩⟩,⟨⟨Z333,(R u98 Z1942 98),Z3510,Z4167⟩,⟨(R u82 Z910 82),Z2254,Z3875,(R u82 Z910 82)⟩,⟨Z1222,(R u98 (R u82 Z2586 82) 98),Z4013,Z1222⟩,⟨Z1529,Z2965,(R Z4078 u32 32),Z1529⟩⟩,⟨⟨(R Z455 u75 75),Z2020,Z3716,(R Z455 u75 75)⟩,⟨(R u18 Z972 18),(R u125 Z2308 125),(R Z3922 u23 23),(R u18 Z972 18)⟩,⟨Z1288,Z2654,(R Z4030 u23 23),Z1288⟩,⟨(R (R Z1655 u95 95) u128 128),(R (R Z3093 u59 59) u64 64),Z4105,(R (R Z1655 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1777,Z3177,Z4132⟩,⟨Z652,Z2094,Z3791,Z652⟩,⟨(R u18 Z1087 18),Z2379,Z3950,(R u18 Z1087 18)⟩,⟨Z1414,Z2767,(R (R Z4050 u29 29) u32 32),Z1414⟩⟩,⟨⟨(R u65 Z221 65),Z1860,Z3337,Z4155⟩,⟨(R Z825 u79 79),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3840,(R Z825 u79 79)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2499,(R Z3988 u32 32),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1446,(R (R Z2907 u119 119) u128 128),(R Z4066 u32 32),Z1446⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z1979 u47 47) u55 55),Z3553,(R Z347 u79 79)⟩,⟨Z917,Z2261,Z3879,Z917⟩,⟨Z1228,(R (R Z2615 u55 55) u59 59),(R (R Z4018 u23 23) u29 29),Z1228⟩,⟨Z1538,Z2972,Z4086,Z1538⟩⟩,⟨⟨(R u15 (R u11 Z513 11) 15),Z2028,Z3735,(R u15 (R u11 Z513 11) 15)⟩,⟨(R u82 Z997 82),Z2331,Z3927,(R u82 Z997 82)⟩,⟨(R u82 Z1316 82),Z2665,(R (R Z4034 u27 27) u29 29),(R u82 Z1316 82)⟩,⟨(R u34 (R u1 Z1669 1) 34),(R (R Z3118 u123 123) u128 128),Z4115,(R u34 (R u1 Z1669 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1795,(R (R Z3199 u61 61) u64 64),Z4137⟩,⟨Z664,Z2115,Z3808,Z664⟩,⟨(R u82 Z1113 82),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3955,(R u82 Z1113 82)⟩,⟨Z1425,Z2795,(R Z4054 u29 29),Z1425⟩⟩,⟨⟨(R u65 Z237 65),Z1881,Z3399,Z4159⟩,⟨(R u82 (R u65 Z859 65) 82),Z2233,Z3860,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1210,Z2538,Z3998,Z1210⟩,⟨(R u125 Z1492 125),(R (R Z2933 u59 59) u61 61),(R Z4070 u32 32),(R u125 Z1492 125)⟩⟩,⟨⟨(R (R Z378 u7 7) u16 16),Z1985,Z3620,(R (R Z378 u7 7) u16 16)⟩,⟨Z952,Z2273,(R Z3902 u29 29),Z952⟩,⟨Z1262,Z2630,(R Z4022 u23 23),Z1262⟩,⟨Z1542,Z2995,Z4096,Z1542⟩⟩,⟨⟨(R u15 (R u11 Z530 11) 15),Z2040,Z3756,(R u15 (R u11 Z530 11) 15)⟩,⟨(R u82 Z1009 82),Z2341,Z3933,(R u82 Z1009 82)⟩,⟨(R u82 Z1328 82),Z2696,(R Z4038 u27 27),(R u82 Z1328 82)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z3123 u128 128),Z4120,(R u98 (R u65 Z1695 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1826 98),(R u125 Z3212 125),Z4142⟩,⟨(R (R Z695 u13 13) u16 16),(R u98 Z2154 98),Z3828,(R (R Z695 u13 13) u16 16)⟩,⟨Z1156,Z2474,Z3960,Z1156⟩,⟨Z1429,Z2804,(R Z4058 u29 29),Z1429⟩⟩,⟨⟨Z262,Z1905,Z3491,Z4163⟩,⟨(R u18 (R Z900 u2 2) 18),Z2242,Z3866,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1215,(R u34 (R u18 Z2560 18) 34),Z4008,Z1215⟩,⟨Z1520,(R u125 Z2945 125),(R Z4074 u32 32),Z1520⟩⟩,⟨⟨Z406,(R (R Z2009 u111 111) u119 119),Z3644,Z406⟩,⟨Z966,(R (R Z2297 u47 47) u61 61),Z3915,Z966⟩,⟨Z1274,(R (R Z2646 u119 119) u123 123),(R Z4026 u23 23),Z1274⟩,⟨Z1646,Z3016,Z4100,Z1646⟩⟩,⟨⟨Z585,Z2047,Z3761,Z585⟩,⟨(R (R Z1044 u23 23) u29 29),Z2349,Z3939,(R (R Z1044 u23 23) u29 29)⟩,⟨Z1369,Z2706,(R Z4042 u27 27),Z1369⟩,⟨(R u98 Z1736 98),(R u127 (R u125 Z3154 125) 127),Z4124,(R u98 Z1736 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1754,(R u127 (R u125 Z3165 125) 127),Z4129⟩,⟨Z617,Z2070,Z3784,Z617⟩,⟨Z1074,Z2369,(R Z3946 u32 32),Z1074⟩,⟨(R (R (R Z1393 u75 75) u95 95) u123 123),(R Z2749 u119 119),(R Z4047 u27 27),(R (R (R Z1393 u75 75) u95 95) u123 123)⟩⟩,⟨⟨(R Z190 u66 66),(R u98 Z1839 98),Z3328,Z4152⟩,⟨Z822,(R (R Z2217 u111 111) u123 123),Z3833,Z822⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2485 u111 111) u128 128),(R Z3985 u29 29),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1438,Z2897,(R Z4063 u29 29),Z1438⟩⟩,⟨⟨Z336,(R u98 Z1943 98),Z3517,Z336⟩,⟨(R u82 Z912 82),Z2255,Z3876,(R u82 Z912 82)⟩,⟨Z1223,(R u98 (R u82 Z2587 82) 98),Z4014,Z1223⟩,⟨Z1530,Z2966,Z4082,Z1530⟩⟩,⟨⟨Z459,Z2021,Z3718,Z459⟩,⟨(R u18 Z981 18),(R u125 Z2310 125),(R Z3923 u27 27),(R u18 Z981 18)⟩,⟨(R u18 Z1293 18),Z2655,(R Z4031 u23 23),(R u18 Z1293 18)⟩,⟨(R (R Z1656 u95 95) u128 128),(R (R Z3094 u59 59) u64 64),Z4111,(R (R Z1656 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1779,Z3195,Z4134⟩,⟨Z653,Z2100,Z3801,Z653⟩,⟨(R u18 Z1093 18),Z2380,Z3951,(R u18 Z1093 18)⟩,⟨Z1421,Z2768,(R Z4051 u29 29),Z1421⟩⟩,⟨⟨(R u65 Z231 65),Z1862,Z3341,Z4156⟩,⟨(R u18 (R u1 Z836 1) 18),Z2223,Z3854,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1182,Z2511,Z3992,Z1182⟩,⟨Z1478,(R (R Z2909 u119 119) u128 128),(R Z4067 u32 32),Z1478⟩⟩,⟨⟨(R Z348 u79 79),(R (R (R Z1982 u7 7) u47 47) u55 55),Z3601,(R Z348 u79 79)⟩,⟨Z948,Z2262,Z3881,Z948⟩,⟨Z1231,(R (R Z2616 u55 55) u59 59),(R (R Z4019 u23 23) u32 32),Z1231⟩,⟨Z1539,Z2977,Z4090,Z1539⟩⟩,⟨⟨(R u15 (R u11 Z517 11) 15),Z2030,Z3737,(R u15 (R u11 Z517 11) 15)⟩,⟨(R u82 Z998 82),Z2332,Z3928,(R u82 Z998 82)⟩,⟨(R u82 Z1319 82),Z2678,(R (R Z4035 u27 27) u32 32),(R u82 Z1319 82)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z3119 u123 123) u128 128),Z4117,(R u98 (R u65 Z1689 65) 98)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1796,(R (R Z3200 u61 61) u64 64),Z4138⟩,⟨(R Z666 u79 79),(R u98 Z2145 98),Z3823,(R Z666 u79 79)⟩,⟨(R u82 Z1115 82),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3957,(R u82 Z1115 82)⟩,⟨Z1426,Z2799,(R Z4055 u29 29),Z1426⟩⟩,⟨⟨(R u65 Z238 65),Z1882,Z3458,Z4160⟩,⟨(R u82 (R u65 Z862 65) 82),Z2235,Z3861,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1211,Z2539,Z4000,Z1211⟩,⟨(R Z1494 u95 95),(R (R Z2934 u59 59) u61 61),(R Z4071 u32 32),(R Z1494 u95 95)⟩⟩,⟨⟨(R Z379 u16 16),Z1991,Z3633,(R Z379 u16 16)⟩,⟨Z960,Z2275,(R Z3903 u32 32),Z960⟩,⟨Z1264,(R (R Z2641 u119 119) u123 123),(R Z4023 u23 23),Z1264⟩,⟨Z1551,Z3004,Z4097,Z1551⟩⟩,⟨⟨Z565,Z2042,Z3758,Z565⟩,⟨(R u82 Z1011 82),Z2343,Z3936,(R u82 Z1011 82)⟩,⟨(R u82 Z1329 82),Z2697,(R Z4039 u27 27),(R u82 Z1329 82)⟩,⟨(R u34 (R Z1729 u2 2) 34),(R u127 (R u125 Z3151 125) 127),Z4121,(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z1827 98),(R Z3229 u128 128),Z4144⟩,⟨Z815,(R u98 Z2157 98),Z3829,Z815⟩,⟨Z1158,Z2476,(R Z3981 u23 23),Z1158⟩,⟨Z1430,(R (R Z2880 u55 55) u64 64),(R Z4059 u29 29),Z1430⟩⟩,⟨⟨(R Z295 u66 66),(R u98 Z1932 98),Z3493,Z4164⟩,⟨(R u82 Z906 82),Z2243,Z3868,(R u82 Z906 82)⟩,⟨Z1216,(R u34 (R u18 Z2561 18) 34),Z4010,Z1216⟩,⟨(R (R Z1521 u29 29) u32 32),(R u125 Z2956 125),(R Z4075 u32 32),(R (R Z1521 u29 29) u32 32)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z2010 u111 111) u119 119),Z3680,(R u65 Z449 65)⟩,⟨Z967,(R (R (R Z2299 u13 13) u47 47) u61 61),Z3916,Z967⟩,⟨Z1277,Z2647,(R Z4027 u23 23),Z1277⟩,⟨Z1649,Z3071,Z4102,Z1649⟩⟩,⟨⟨Z610,Z2051,Z3762,Z610⟩,⟨Z1051,Z2356,Z3942,Z1051⟩,⟨(R (R Z1388 u75 75) u95 95),(R (R Z2721 u55 55) u61 61),(R Z4043 u27 27),(R (R Z1388 u75 75) u95 95)⟩,⟨(R u98 Z1739 98),(R u127 (R u125 Z3161 125) 127),Z4125,(R u98 Z1739 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1763,(R u127 (R u125 Z3166 125) 127),Z4130⟩,⟨Z650,Z2074,Z3786,Z650⟩,⟨Z1076,Z2370,Z3948,Z1076⟩,⟨Z1394,Z2753,(R Z4048 u27 27),Z1394⟩⟩,⟨⟨Z194,(R u98 Z1840 98),Z3333,Z4153⟩,⟨Z823,(R (R (R Z2219 u75 75) u111 111) u123 123),Z3835,Z823⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2486 u111 111) u128 128),(R Z3986 u29 29),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1439,Z2901,(R Z4064 u29 29),Z1439⟩⟩,⟨⟨Z342,(R u98 Z1948 98),Z3524,Z342⟩,⟨(R u82 Z914 82),Z2257,Z3877,(R u82 Z914 82)⟩,⟨Z1225,Z2594,Z4016,Z1225⟩,⟨Z1532,Z2969,Z4083,Z1532⟩⟩,⟨⟨Z460,Z2025,Z3722,Z460⟩,⟨(R u18 Z983 18),Z2329,(R Z3924 u29 29),(R u18 Z983 18)⟩,⟨(R u18 Z1299 18),Z2656,(R Z4032 u23 23),(R u18 Z1299 18)⟩,⟨(R (R Z1657 u95 95) u128 128),(R (R Z3096 u59 59) u64 64),Z4112,(R (R Z1657 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1789,Z3196,Z4135⟩,⟨Z654,Z2106,Z3803,Z654⟩,⟨(R u82 Z1107 82),Z2435,Z3952,(R u82 Z1107 82)⟩,⟨Z1423,Z2783,(R Z4052 u29 29),Z1423⟩⟩,⟨⟨(R u65 Z232 65),Z1866,Z3392,Z4157⟩,⟨(R u18 (R u1 Z838 1) 18),Z2229,Z3858,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1201,Z2512,Z3996,Z1201⟩,⟨(R u125 Z1480 125),(R (R Z2910 u119 119) u128 128),(R Z4068 u32 32),(R u125 Z1480 125)⟩⟩,⟨⟨Z353,(R (R (R Z1983 u7 7) u47 47) u55 55),Z3602,Z353⟩,⟨Z949,Z2265,(R Z3900 u23 23),Z949⟩,⟨Z1235,(R (R Z2619 u55 55) u59 59),(R Z4020 u23 23),Z1235⟩,⟨Z1540,Z2978,Z4092,Z1540⟩⟩,⟨⟨(R u15 (R u11 Z519 11) 15),Z2031,Z3738,(R u15 (R u11 Z519 11) 15)⟩,⟨(R u82 Z1000 82),Z2333,Z3929,(R u82 Z1000 82)⟩,⟨(R u82 Z1323 82),Z2690,(R Z4036 u27 27),(R u82 Z1323 82)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z3120 u123 123) u128 128),Z4118,(R u98 (R u65 Z1692 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u34 Z1802 34),(R (R Z3201 u61 61) u64 64),Z4139⟩,⟨Z671,(R u98 Z2148 98),Z3826,Z671⟩,⟨(R u82 Z1120 82),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3958,(R u82 Z1120 82)⟩,⟨Z1427,Z2800,(R Z4056 u29 29),Z1427⟩⟩,⟨⟨Z249,Z1899,Z3488,Z4161⟩,⟨(R u82 (R u65 Z864 65) 82),Z2239,Z3862,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1212,(R u34 (R u18 Z2551 18) 34),Z4004,Z1212⟩,⟨Z1500,(R (R Z2938 u59 59) u61 61),(R Z4072 u32 32),Z1500⟩⟩,⟨⟨Z381,(R (R Z2005 u111 111) u119 119),Z3639,Z381⟩,⟨Z961,Z2276,Z3907,Z961⟩,⟨Z1265,(R (R Z2642 u119 119) u123 123),(R Z4024 u23 23),Z1265⟩,⟨Z1643,Z3010,Z4098,Z1643⟩⟩,⟨⟨(R u11 Z573 11),Z2043,Z3759,(R u11 Z573 11)⟩,⟨(R u82 Z1012 82),Z2345,Z3937,(R u82 Z1012 82)⟩,⟨(R u82 Z1331 82),Z2699,(R Z4040 u27 27),(R u82 Z1331 82)⟩,⟨(R u98 Z1731 98),(R u127 (R u125 Z3152 125) 127),Z4122,(R u98 Z1731 98)⟩⟩⟩,⟨⟨⟨Z146,(R u98 Z1828 98),Z3317,Z4146⟩,⟨Z817,(R u98 Z2160 98),Z3830,Z817⟩,⟨Z1161,Z2479,(R Z3982 u23 23),Z1161⟩,⟨Z1432,(R (R Z2881 u55 55) u64 64),(R Z4060 u29 29),Z1432⟩⟩,⟨⟨Z329,(R u98 Z1936 98),Z3495,Z4165⟩,⟨(R u82 Z907 82),Z2250,Z3873,(R u82 Z907 82)⟩,⟨Z1217,(R u98 (R u82 Z2577 82) 98),Z4011,Z1217⟩,⟨Z1527,(R u125 Z2957 125),(R Z4076 u32 32),Z1527⟩⟩,⟨⟨(R u65 Z450 65),Z2011,Z3682,(R u65 Z450 65)⟩,⟨Z970,(R (R (R Z2300 u13 13) u47 47) u61 61),Z3917,Z970⟩,⟨Z1285,Z2652,(R Z4028 u23 23),Z1285⟩,⟨(R Z1653 u95 95),Z3085,Z4103,(R Z1653 u95 95)⟩⟩,⟨⟨(R Z612 u75 75),Z2054,Z3763,(R Z612 u75 75)⟩,⟨Z1053,Z2357,(R Z3943 u23 23),Z1053⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2722 u55 55) u61 61),(R Z4044 u27 27),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1742 98),(R u127 (R u125 Z3162 125) 127),Z4126,(R u98 Z1742 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
