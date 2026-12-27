import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s2577967 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 2064579) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 15906218155) (lf 16443482325) (lf 3326245)) (node (lf 114910844559497) (lf 1396146674501730326) (lf 139103053766813) (lf 3187075)) (node (lf 7896026205551422750854) (lf 1745101) (lf 9150666052578913616040) (lf 95668115193886)) (node (lf 123705863905425) (lf 12322785372643846045710) (lf 1675405039932047444) (lf 102266795671606))) (node (node (node (lf 4765048839) (lf 126458199326806) (lf 4765048839) (lf 4765048839)) (lf 62126769446959) (lf 118761685827734) (lf 3473729)) (node (lf 14161191059) (lf 106115288719541) (lf 15101305049) (lf 119856431841296)) (node (lf 7969822190145161576596) (lf 127007486173319) (lf 139104127639757) (lf 136350046027806)) (node (lf 1482921) (lf 62128917192777) (lf 16712114393) (lf 12482797626))) (node (node (node (lf 900812294652502150) (lf 126458870415456) (lf 900812294652502150) (lf 900812294652502150)) (lf 106114751733905) (lf 123709622509721) (lf 3408215)) (node (lf 17044108140563) (lf 1531963) (lf 1876195) (lf 13087473688)) (node (lf 87971601760398) (lf 14564270217) (lf 1974385) (lf 14362632278)) (node (lf 127005338427527) (lf 132505178546321) (lf 2040033) (lf 113262583201856))) (node (node (node (lf 113809185431687) (lf 128658296356966) (lf 113809185431687) (lf 113809185431687)) (lf 102816619585683) (lf 120960977617098) (lf 3211625)) (node (lf 118208171548823) (lf 581699) (lf 1044962122311188646) (lf 12886179904)) (node (lf 53330676293649) (lf 8634058123378647646346) (lf 1990771) (lf 102266258800686)) (node (lf 102816082665643) (lf 120410953375891) (lf 3514795) (lf 14630469699)))) (node (node (node (node (lf 1597575) (lf 13825253454) (lf 1597575) (lf 1597575)) (lf 26941189316623) (lf 1540279456911474758) (lf 3211569)) (node (lf 936845489248256136) (lf 100617327796375) (lf 139103053717661) (lf 83572547584016)) (node (lf 84122774184073) (lf 1630279) (lf 130307900137643) (lf 10603749406)) (node (lf 319523) (lf 114363102478534) (lf 139104664576213) (lf 113261912113206))) (node (node (node (lf 10134610055) (lf 136353804124246) (lf 10134610055) (lf 10134610055)) (lf 106114751783085) (lf 53332287348761) (lf 3178821)) (node (lf 945853788350218387) (lf 106115288719513) (lf 15101206689) (lf 128652524994576)) (node (lf 3959676947) (lf 8486466154191170060422) (lf 9298226494919463764140) (lf 12214255651)) (node (lf 1876149) (lf 123709085573325) (lf 16711884985) (lf 119859250413626))) (node (node (node (lf 111062084075659) (lf 136354475212896) (lf 111062084075659) (lf 111062084075659)) (lf 8855301943827497287824) (lf 123709622493337) (lf 3359067)) (node (lf 47832447000599) (lf 1532082) (lf 1892455) (lf 123155503644696)) (node (lf 87971601760398) (lf 12175328513094859710530) (lf 7584161841) (lf 1335397)) (node (lf 8486322021408760414342) (lf 1728595) (lf 1843393) (lf 12885729344))) (node (node (node (lf 96217938911371) (lf 16913317990) (lf 96217938911371) (lf 96217938911371)) (lf 6863008549520194945170) (lf 14698561738) (lf 3359091)) (node (lf 100615985488019) (lf 1630403) (lf 66528037642343) (lf 14362574934)) (node (lf 123705863954589) (lf 14027432139) (lf 1666395090623021106) (lf 113261375242286)) (node (lf 129205167038635) (lf 8929188018558074372242) (lf 3490073) (lf 1597541)))) (node (node (node (node (lf 1335443) (lf 131955220676686) (lf 1335443) (lf 1335443)) (lf 97318524510351) (lf 1540278906820018198) (lf 3408183)) (node (lf 1204243) (lf 828762948696850582) (lf 9298167940976408625308) (lf 95667175669776)) (node (lf 119309428007063) (lf 118211393167559) (lf 1062978719843958954) (lf 119857371365406)) (node (lf 1400995) (lf 113813011087502) (lf 9298276040562678857908) (lf 15369420854))) (node (node (node (lf 13355901063) (lf 126458467762266) (lf 13355901063) (lf 13355901063)) (lf 97318524493969) (lf 66526426865689) (lf 3162439)) (node (lf 117108525670547) (lf 136901614297241) (lf 133606435250403) (lf 10470227992)) (node (lf 10738704532) (lf 14027399367) (lf 925775) (lf 12885426211)) (node (lf 10847144907794593103878) (lf 132505178595529) (lf 16980549853) (lf 126456320278586))) (node (node (node (lf 43432789811215) (lf 15705350250) (lf 43432789811215) (lf 43432789811215)) (lf 11289668611578869858322) (lf 9150593986187843240088) (lf 3375457)) (node (lf 47830836371463) (lf 2588730) (lf 6912794663) (lf 133051108442136)) (node (lf 35736342749209) (lf 129207314784459) (lf 16175177937) (lf 15704809578)) (node (lf 11342766217) (lf 102157552558725185994768402) (lf 3195139) (lf 131954281152576))) (node (node (node (lf 113810124955783) (lf 16913350762) (lf 113810124955783) (lf 113810124955783)) (lf 12148170901) (lf 123709890978005) (lf 3277173)) (node (lf 118208171532423) (lf 630857) (lf 132506789404873) (lf 15436316774)) (node (lf 106113677910161) (lf 15906513101) (lf 133605898215603) (lf 11677769774)) (node (lf 129204361715851) (lf 7852433429) (lf 3440927) (lf 15704342595)))) (node (node (node (node (lf 1006706695) (lf 119861129461846) (lf 1006706695) (lf 1006706695)) (lf 96768768655502) (lf 118211661586583) (lf 3244349)) (node (lf 5570224147) (lf 35737953558553) (lf 1585320401323098192) (lf 9664225296)) (node (lf 119309428007061) (lf 118210990497927) (lf 1639370194860933196) (lf 126454441230366)) (node (lf 1384611) (lf 53331750412305) (lf 1693419988130267192) (lf 133053121708086))) (node (node (node (lf 110510650499207) (lf 136354072559706) (lf 110510650499207) (lf 110510650499207)) (lf 132503030849681) (lf 136903762043093) (lf 3359055)) (node (lf 117110136348821) (lf 136902151184537) (lf 827491) (lf 100065759117336)) (node (lf 14765236372) (lf 14564335817) (lf 876591) (lf 1597603)) (node (lf 127005875314855) (lf 132505178595473) (lf 2072817) (lf 136351925076026))) (node (node (node (lf 96216999387275) (lf 16643981413) (lf 96216999387275) (lf 96216999387275)) (lf 133602945179827) (lf 6107586635) (lf 3539297)) (node (lf 100615582834835) (lf 12953526433) (lf 127008828350631) (lf 1335452)) (node (lf 53330676293663) (lf 120410416439435) (lf 16175145137) (lf 16644333688)) (node (lf 12416524425) (lf 133605361361107) (lf 3326211) (lf 13825065027))) (node (node (node (lf 7600770206283894702214) (lf 136355683172466) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1098979476296319124) (lf 139103053766869) (lf 3424633)) (node (lf 7895918115861830975622) (lf 1745091) (lf 9150666052579048063176) (lf 16644276344)) (node (lf 106113677893785) (lf 5436465227) (lf 133605831098546) (lf 131953073193006)) (node (lf 8633859947400709554314) (lf 14295916693) (lf 3195173) (lf 16241942642))))) (node (node (node (node (node (lf 1138823) (lf 117661569302606) (lf 1138823) (lf 1138823)) (lf 15906250925) (lf 14832803989) (lf 3162407)) (node (lf 114910844690577) (lf 1396146124410372118) (lf 123709890928797) (lf 3219847)) (node (lf 1253401) (lf 1876173) (lf 1925227) (lf 100066161770526)) (node (lf 8265006124671624741008) (lf 114912858300559) (lf 139104933028083) (lf 105565330604086))) (node (node (node (lf 10134560903) (lf 128657222615126) (lf 10134560903) (lf 10134560903)) (lf 62125695688721) (lf 118211594469526) (lf 3506497)) (node (lf 12013723795) (lf 101717107974297) (lf 15101305041) (lf 123154966773776)) (node (lf 7969822186296669536392) (lf 127008023044231) (lf 139104127639725) (lf 16912728094)) (node (lf 1876137) (lf 53331750363153) (lf 16712114361) (lf 13087752250))) (node (node (node (lf 11476787339) (lf 128657893703776) (lf 11476787339) (lf 11476787339)) (lf 132504104607913) (lf 136903762043081) (lf 3424599)) (node (lf 30238247673875) (lf 483379) (lf 1908965) (lf 113259898847256)) (node (lf 87971601760398) (lf 15638012041) (lf 7584194665) (lf 14631067738)) (node (lf 127005875298439) (lf 132506252353681) (lf 2040001) (lf 117660629778496))) (node (node (node (lf 96217938927759) (lf 131956831289446) (lf 96217938927759) (lf 96217938927759)) (lf 133603213631667) (lf 14765744338) (lf 3309933)) (node (lf 100615582834823) (lf 614467) (lf 127558852591782) (lf 1278019)) (node (lf 88521357631641) (lf 1679437) (lf 64329148424243) (lf 105564793733166)) (node (lf 96218878664843) (lf 133605092909203) (lf 3547567) (lf 14631329882)))) (node (node (node (node (lf 1204363) (lf 15369617486) (lf 1204363) (lf 1204363)) (lf 3288719399) (lf 12617969311018801217558) (lf 3309875)) (node (lf 936845490254913678) (lf 828762948696850582) (lf 139103053652125) (lf 10470162448)) (node (lf 101715094462613) (lf 47834058006599) (lf 129207851638955) (lf 13087522846)) (node (lf 417827) (lf 936862535504150670) (lf 139104664576181) (lf 117659958689846))) (node (node (node (lf 11208351879) (lf 16913186902) (lf 11208351879) (lf 11208351879)) (lf 97318524526737) (lf 66526426882121) (lf 3260741)) (node (lf 151738241949714) (lf 136902151184567) (lf 1013430876934635680) (lf 131951059927056)) (node (lf 6107160595) (lf 1646665) (lf 9298240007367613317292) (lf 12215148598)) (node (lf 1026919682631073954) (lf 132505178595533) (lf 136904835801273) (lf 123157785346106))) (node (node (node (lf 1171471) (lf 16913268832) (lf 1171471) (lf 1171471)) (lf 8855301943827363070096) (lf 136903762026649) (lf 3391835)) (node (lf 30238650327059) (lf 1532074) (lf 7047274567) (lf 126454038577176)) (node (lf 10671538318) (lf 120410416455883) (lf 7583965233) (lf 1876131)) (node (lf 8486322024707295297670) (lf 50033618231379) (lf 1135043461647171776) (lf 15369502784))) (node (node (node (lf 113810124955787) (lf 131957099724906) (lf 113810124955787) (lf 113810124955787)) (lf 8929043885775664726162) (lf 1810525) (lf 3391859)) (node (lf 118208171532435) (lf 1663171) (lf 66528037642313) (lf 14631010394)) (node (lf 88521357598865) (lf 14832738507) (lf 134706483716307) (lf 117659421818926)) (node (lf 129204227498123) (lf 8929206032956583854226) (lf 3522841) (lf 1876163)))) (node (node (node (node (lf 1597587) (lf 133054732320846) (lf 1597587) (lf 1597587)) (lf 96218744414351) (lf 119311441748167) (lf 3424567)) (node (lf 172051) (lf 101167352037526) (lf 1843297) (lf 100065222246416)) (node (lf 119307817394325) (lf 127007486189767) (lf 129758144315562) (lf 123155906297886)) (node (lf 1466531) (lf 1712209) (lf 2039929) (lf 126456051843126))) (node (node (node (lf 13356032135) (lf 128657491050586) (lf 13356032135) (lf 13356032135)) (lf 132503030849705) (lf 66526963769417) (lf 3211591)) (node (lf 99516339658901) (lf 106115288703129) (lf 8634112179769926238370) (lf 86871619387416)) (node (lf 120957017759892) (lf 14564270279) (lf 925743) (lf 12886237248)) (node (lf 100617059377319) (lf 114912858284177) (lf 16980484317) (lf 128655343566906))) (node (node (node (lf 43432789794823) (lf 16107044965) (lf 43432789794823) (lf 43432789794823)) (lf 11289920815357025861650) (lf 9150593986187843141784) (lf 3440993)) (node (lf 47832447049751) (lf 1581121) (lf 128108608643271) (lf 136349643374616)) (node (lf 53328528793625) (lf 120410282221707) (lf 16175177905) (lf 16107044899)) (node (lf 15637749927) (lf 120410953392339) (lf 3219847) (lf 133053792796736))) (node (node (node (lf 113811198697607) (lf 133057014022256) (lf 113811198697607) (lf 113811198697607)) (lf 16443154611) (lf 123709890977997) (lf 3309941)) (node (lf 118209782210711) (lf 11953940565911115726914) (lf 132506789404841) (lf 15704752234)) (node (lf 123705863954577) (lf 15906611405) (lf 134156727894226) (lf 15369355310)) (node (lf 129205167022219) (lf 14564368595) (lf 3490079) (lf 15705071722)))) (node (node (node (node (lf 2617368583) (lf 123159664394326) (lf 2617368583) (lf 2617368583)) (lf 96218677297294) (lf 118761685926086) (lf 3350935)) (node (lf 417811) (lf 66524816023607) (lf 1585320401323098144) (lf 13087408144)) (node (lf 119309428072601) (lf 127007083520135) (lf 139104396091627) (lf 128653464518686)) (node (lf 1417379) (lf 62127843434513) (lf 1693419988130136120) (lf 136351656640566))) (node (node (node (lf 92919001391241) (lf 16913219674) (lf 92919001391241) (lf 92919001391241)) (lf 106114751766673) (lf 119311441764505) (lf 3178833)) (node (lf 954862087250813074) (lf 7084382990303170461848) (lf 860261) (lf 102264782405656)) (node (lf 120957017759892) (lf 15638077641) (lf 843855) (lf 13825064995)) (node (lf 127004935774343) (lf 123709085556881) (lf 2072801) (lf 16912957498))) (node (node (node (lf 113809185431691) (lf 16644874360) (lf 113809185431691) (lf 113809185431691)) (lf 102816485367955) (lf 1558296054712647754) (lf 3162467)) (node (lf 118207768879251) (lf 12953460897) (lf 127558852821190) (lf 11678220334)) (node (lf 35736342700049) (lf 129206509461643) (lf 132506789224625) (lf 2064419)) (node (lf 15637881001) (lf 120410819158163) (lf 3350935) (lf 13826023502))) (node (node (node (lf 1187857) (lf 16913416306) (lf 1187857) (lf 1187857)) (lf 1499191) (lf 121510733455517) (lf 3449251)) (node (lf 7896026205551489900690) (lf 1679561) (lf 9150666052579048063144) (lf 2064540)) (node (lf 123705863938201) (lf 5436465223) (lf 2007157) (lf 133052584837166)) (node (lf 8633913990596238000266) (lf 14832836821) (lf 3227941) (lf 16643981379))))) (node (node (node (node (node (lf 1204359) (lf 119860592590926) (lf 1204359) (lf 1204359)) (lf 129754184655018) (lf 9003002018649834406036) (lf 3211559)) (node (lf 792721505079378056) (lf 101717107957911) (lf 123709890863261) (lf 3416479)) (node (lf 84628054252200188107210772) (lf 1876181) (lf 130307900334283) (lf 102265185058846)) (node (lf 8265006124671490523280) (lf 114912858267791) (lf 136905641320661) (lf 12214362166))) (node (node (node (lf 11208302727) (lf 131955757547606) (lf 11208302727) (lf 11208302727)) (lf 62126769446929) (lf 1777753) (lf 3522881)) (node (lf 14161207443) (lf 136901614297269) (lf 15101304993) (lf 15369109520)) (node (lf 7969822190145161576584) (lf 7896134315035445444742) (lf 130307900154029) (lf 11677319203)) (node (lf 1482925) (lf 62128917192721) (lf 16712016089) (lf 113262180548666))) (node (node (node (lf 13624270987) (lf 131956428636256) (lf 13624270987) (lf 13624270987)) (lf 132504104607889) (lf 119311441666201) (lf 3490135)) (node (lf 30238650343447) (lf 12550815914) (lf 1941733) (lf 117657945423896)) (node (lf 10738720918) (lf 8560262142083443769480) (lf 7584194641) (lf 15033172003)) (node (lf 6715398561535624495238) (lf 8265082710607389065360) (lf 1974497) (lf 119859653066816))) (node (node (node (lf 113810124972175) (lf 133056342933606) (lf 113810124972175) (lf 113810124972175)) (lf 133602945163411) (lf 14765744330) (lf 3285391)) (node (lf 118207768879239) (lf 680003) (lf 127008761233574) (lf 1597596)) (node (lf 88521357631633) (lf 6241787981) (lf 1666395641519816786) (lf 11677491246)) (node (lf 129204361732267) (lf 133605361344659) (lf 3383707) (lf 15033172035)))) (node (node (node (node (lf 1335435) (lf 126457662455886) (lf 1335435) (lf 1335435)) (lf 3288719375) (lf 1540279456911474710) (lf 3326259)) (node (lf 7674638256168252850312) (lf 101167352135846) (lf 9298167940976811344076) (lf 86871082516496)) (node (lf 119307280507029) (lf 56630687948871) (lf 129758144512202) (lf 113260301500446)) (node (lf 811043) (lf 114363102478478) (lf 134706483601589) (lf 119858981978166))) (node (node (node (lf 13355835527) (lf 123159932829786) (lf 13355835527) (lf 13355835527)) (lf 132503030849709) (lf 66526426882073) (lf 3293509)) (node (lf 86321931657363) (lf 101717107875993) (lf 1859683) (lf 133050571571216)) (node (lf 6107389983) (lf 5436416071) (lf 925803) (lf 12482723875)) (node (lf 1368103) (lf 114912858316945) (lf 1121530463204868280) (lf 12483076154))) (node (node (node (lf 17043571204103) (lf 15436914790) (lf 17043571204103) (lf 17043571204103)) (lf 1466419) (lf 123709622395033) (lf 3490139)) (node (lf 47832446984211) (lf 12550815914) (lf 7047274535) (lf 128653061865496)) (node (lf 1318945) (lf 129206509478091) (lf 13577312604388730732592) (lf 15436374118)) (node (lf 11879653543) (lf 63227757764691) (lf 3162371) (lf 126456722931776))) (node (node (node (lf 113811198697611) (lf 133056611369066) (lf 113811198697611) (lf 113811198697611)) (lf 8929061900174174208146) (lf 53332555817045) (lf 3506547)) (node (lf 118209782145171) (lf 1728707) (lf 13282160193960349040712) (lf 15033663584)) (node (lf 106113677910169) (lf 15906480331) (lf 134706483716275) (lf 119858445107246)) (node (lf 102816082649227) (lf 8929206034056095482002) (lf 3359007) (lf 15435874371)))) (node (node (node (node (lf 873787397950750854) (lf 136353267253326) (lf 873787397950750854) (lf 873787397950750854)) (lf 96768768688294) (lf 119311441748119) (lf 3506487)) (node (lf 3422724115) (lf 100617260679318) (lf 53332555800657) (lf 102264245534736)) (node (lf 101715094446217) (lf 113812943986823) (lf 129207784521898) (lf 10604027934)) (node (lf 1859747) (lf 53331750412361) (lf 66528306077785) (lf 128655075131446))) (node (node (node (lf 7305658333200028598407) (lf 131956025983066) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106114751783057) (lf 66526963769369) (lf 3342663)) (node (lf 117108525703317) (lf 136901614280857) (lf 8929260084949279064226) (lf 10939990040)) (node (lf 120957017759892) (lf 15638012103) (lf 876647) (lf 1597475)) (node (lf 127005338443943) (lf 132506252353743) (lf 139104597410012) (lf 131953878499386))) (node (node (node (lf 43433863667727) (lf 16108003440) (lf 43433863667727) (lf 43433863667727)) (lf 102816619602099) (lf 9150593986187708924056) (lf 3490145)) (node (lf 47832446984199) (lf 1441187618644951072) (lf 128108608643239) (lf 16912678936)) (node (lf 35736342749201) (lf 129206375243915) (lf 132507057660081) (lf 16107462768)) (node (lf 12416589993) (lf 133605092925651) (lf 3252619) (lf 136352327729216))) (node (node (node (lf 113811198828687) (lf 136355548954736) (lf 113811198828687) (lf 113811198828687)) (lf 12416622741) (lf 139103322218715) (lf 3342709)) (node (lf 118209782145159) (lf 1646787) (lf 136904835915977) (lf 16107405424)) (node (lf 123708011454623) (lf 1062970472298815690) (lf 134156727894194) (lf 126455514972206)) (node (lf 6862972516324592599178) (lf 14832804051) (lf 3522847) (lf 16107044931)))) (node (node (node (node (lf 2617434119) (lf 14362124374) (lf 2617434119) (lf 2617434119)) (lf 1450033) (lf 972895731106496662) (lf 3375425)) (node (lf 10134659219) (lf 66524279136281) (lf 1585320401323032608) (lf 113259361976336)) (node (lf 6789122479188201341064) (lf 127008023109831) (lf 132507057873101) (lf 131951999451166)) (node (lf 1482915) (lf 62128917192781) (lf 1693419987324829752) (lf 16912924726))) (node (node (node (lf 110511187435657) (lf 15033213024) (lf 110511187435657) (lf 110511187435657)) (lf 132504104607917) (lf 123709622509769) (lf 3342675)) (node (lf 954862087519248530) (lf 9150449853405433594024) (lf 893029) (lf 105563317338136)) (node (lf 1302559) (lf 14027399305) (lf 843823) (lf 13825761358)) (node (lf 100617059360903) (lf 132505178579089) (lf 2072769) (lf 12885450816))) (node (node (node (lf 87420906365063) (lf 2064485) (lf 87420906365063) (lf 87420906365063)) (lf 133603213615283) (lf 121510733439179) (lf 3309923)) (node (lf 87421443301511) (lf 106115221553312) (lf 127558852821158) (lf 12215091254)) (node (lf 53328528744465) (lf 129207314768011) (lf 16174948529) (lf 2064547)) (node (lf 15637749897) (lf 133604958691475) (lf 3449251) (lf 14362001475))) (node (node (node (lf 44533509398537) (lf 16913465464) (lf 44533509398537) (lf 44533509398537)) (lf 1396146674501828646) (lf 139103053766861) (lf 3506553)) (node (lf 7896026202252887867526) (lf 1745097) (lf 8855486620552901755048) (lf 10603487262)) (node (lf 106113677893777) (lf 5436465167) (lf 66528306159701) (lf 136351119769646)) (node (lf 8633913991695749628042) (lf 16443449557) (lf 3260709) (lf 16644595832))))) (node (node (node (node (node (lf 1335431) (lf 123159127523406) (lf 1335431) (lf 1335431)) (lf 1433647) (lf 1761367) (lf 3309863)) (node (lf 936836693155233928) (lf 101717107859607) (lf 139103322218653) (lf 3383707)) (node (lf 84628054252200188107210760) (lf 1026937276964864194) (lf 130307900334251) (lf 105563719991326)) (node (lf 1335331) (lf 113813078204559) (lf 136905641320629) (lf 13087719478))) (node (node (node (lf 13355786375) (lf 133055269191766) (lf 13355786375) (lf 13355786375)) (lf 1369155862660497424) (lf 66526963769431) (lf 3547567)) (node (lf 14161436819) (lf 106115288719529) (lf 123709622460577) (lf 126453501706256)) (node (lf 7969822190145161560200) (lf 8486430125394151096454) (lf 9298240007368016167116) (lf 11678277678)) (node (lf 1876141) (lf 101553901283135817486237712) (lf 16712016057) (lf 117660227125306))) (node (node (node (lf 13624500363) (lf 133055940280416) (lf 13624500363) (lf 13624500363)) (lf 8855301943827497320592) (lf 136903762043033) (lf 3539287)) (node (lf 47830836387863) (lf 12550815914) (lf 2007269) (lf 119856968712216)) (node (lf 10738720910) (lf 1663051) (lf 7584161873) (lf 15033720928)) (node (lf 8486285992611741450374) (lf 8855446076609772716176) (lf 1974465) (lf 123158187999296))) (node (node (node (lf 113811198713999) (lf 136354877866086) (lf 113811198713999) (lf 113811198713999)) (lf 133603213598867) (lf 120960977617098) (lf 3457393)) (node (lf 118209782161559) (lf 811075) (lf 1908841) (lf 13825704014)) (node (lf 106113677910173) (lf 7315628109) (lf 1666395641519816754) (lf 13087653934)) (node (lf 102815948431499) (lf 8043744303020015894674) (lf 3277077) (lf 15033983072)))) (node (node (node (node (lf 1597579) (lf 128656685744206) (lf 1597579) (lf 1597579)) (lf 3154436111) (lf 1540279456911376406) (lf 3359031)) (node (lf 936845490254913672) (lf 101167352135830) (lf 9298154428528259072156) (lf 10939924496)) (node (lf 101715094462601) (lf 98531217785703672605851654) (lf 129758144512170) (lf 117658348077086)) (node (lf 1368227) (lf 114363102445710) (lf 9150688575524852891828) (lf 123157516910646))) (node (node (node (lf 11208417415) (lf 15369715802) (lf 11208417415) (lf 11208417415)) (lf 106114751783081) (lf 66526963769429) (lf 3342661)) (node (lf 99516339626131) (lf 136901614297257) (lf 106993846205060452603936802) (lf 16912613392)) (node (lf 6107389971) (lf 5436416009) (lf 925799) (lf 12483584058)) (node (lf 56628540203047) (lf 123709085573321) (lf 16980549869) (lf 15369453626))) (node (node (node (lf 25840603766799) (lf 15704342629) (lf 25840603766799) (lf 25840603766799)) (lf 63225878470707) (lf 9150593986187843240136) (lf 3318163)) (node (lf 30238650327047) (lf 12550815914) (lf 6913024071) (lf 131951596797976)) (node (lf 18144022437905) (lf 113813212455051) (lf 132507057856721) (lf 15704342563)) (node (lf 12416524455) (lf 63228026216531) (lf 3187075) (lf 128655746220096))) (node (node (node (lf 96217938911367) (lf 136355146301546) (lf 96217938911367) (lf 96217938911367)) (lf 12416622771) (lf 53332555817037) (lf 3539315)) (node (lf 100615985488007) (lf 1859779) (lf 136905372803303) (lf 1876124)) (node (lf 123705863954585) (lf 14832771277) (lf 134706483585203) (lf 123156980039726)) (node (lf 129205167055019) (lf 6241820693) (lf 3408159) (lf 15436636262)))) (node (node (node (node (lf 1105927) (lf 16913121358) (lf 1105927) (lf 1105927)) (lf 96768768688270) (lf 119311441649815) (lf 3522871)) (node (lf 188435) (lf 1515577) (lf 53332555800609) (lf 105562780467216)) (node (lf 119307280490633) (lf 127008023060679) (lf 1941613) (lf 15369224222)) (node (lf 19596607522) (lf 62128917192783) (lf 1693419988130267224) (lf 131953610063926))) (node (node (node (lf 84122371432583) (lf 133055537627226) (lf 84122371432583) (lf 84122371432583)) (lf 132504104607919) (lf 123709622509781) (lf 3342667)) (node (lf 117110136316053) (lf 106115288604825) (lf 8929278099347788546210) (lf 95667712540696)) (node (lf 14765260957) (lf 13490512009) (lf 876623) (lf 1335363)) (node (lf 100616656707719) (lf 123709085573265) (lf 2072825) (lf 133053390143546))) (node (node (node (lf 87420906365067) (lf 16242221170) (lf 87420906365067) (lf 87420906365067)) (lf 100617462112403) (lf 1794139) (lf 3514795)) (node (lf 87421443301523) (lf 12953526449) (lf 128108608413863) (lf 10604478494)) (node (lf 53328528793617) (lf 129207314800843) (lf 16175145169) (lf 16241680498)) (node (lf 15637815465) (lf 118211795902611) (lf 3293443) (lf 16913006656))) (node (node (node (lf 6420178585566483398790) (lf 16913399920) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 16443187381) (lf 123709890977949) (lf 3375481)) (node (lf 6715326495144419672198) (lf 1679555) (lf 136904835915945) (lf 16241623154)) (node (lf 88521223381137) (lf 1695823) (lf 134156727763122) (lf 128654538260526)) (node (lf 8633913991695816810658) (lf 16443416787) (lf 3178789) (lf 16107724912)))) (node (node (node (node (lf 4764917767) (lf 15369683030) (lf 4764917767) (lf 4764917767)) (lf 35737416622097) (lf 118761685926038) (lf 3440961)) (node (lf 12013707411) (lf 66524816023577) (lf 1585320401054597152) (lf 117657408552976)) (node (lf 7969714099905612644488) (lf 118211393151111) (lf 132507057873069) (lf 133051511095326)) (node (lf 1417385) (lf 53331750395921) (lf 13872496542763149099064) (lf 105565599039546))) (node (node (node (lf 900812294115631238) (lf 15369764960) (lf 900812294115631238) (lf 900812294115631238)) (lf 132503030833297) (lf 136904298930391) (lf 3359063)) (node (lf 1237015) (lf 9150449853405299277976) (lf 958565) (lf 10201096216)) (node (lf 1288047087694561294) (lf 15638143177) (lf 647215) (lf 14362001443)) (node (lf 127005875364007) (lf 123709085524113) (lf 2040049) (lf 13087801408))) (node (node (node (lf 96216999387271) (lf 2064613) (lf 96216999387271) (lf 96216999387271)) (lf 133602810945683) (lf 120960977617098) (lf 3342691)) (node (lf 100615985504407) (lf 1597507) (lf 1044962122311188646) (lf 12483526714)) (node (lf 53330676293657) (lf 8043708269824413548682) (lf 1085497268139327664) (lf 100067235512366)) (node (lf 8560118009301034123400) (lf 133605361377491) (lf 3482023) (lf 14362894422))) (node (node (lf 97316511015049) (lf 1396146674501828630) (lf 121510733389981) (lf 3539321)) (node (lf 7896026205551489900678) (lf 1876169) (lf 9150634525732254580904) (lf 10940039198)) (node (lf 106113677861009) (lf 5302181903) (lf 1675403390463279188) (lf 16912859182)) (node (lf 11879686315) (lf 14564368533) (lf 3309861) (lf 2064451))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x146243fc3df0835 0x8943b144bd897a 0x88434b42238446 0x2032111c2230d22) (w 0x1a9a28cc52f0a62 0x14bc299877500ce 0x220e19c83069103 0x22161c8838f069a)) (q (w 0xe32443c3930719 0x52444c3910662 0x106c21083e301ca 0xd6c1a683070622) (w 0x218c29987749117 0x14bc29e8778911b 0x1a1c2f6488d911a 0x224609687b0911f))) (q (q (w 0x36c00a81f11119 0x144c18f831d0b72 0xd34286856b083e 0x131c2c48311060e) (w 0x612449c4250b5e 0xe340a38139075a 0x2c02180f70176 0x21042748848912b)) (q (w 0x226621a86ca912f 0x1b3a44dc6870c39 0x227643a8845086a 0x1c8444fc12d0f71) (w 0x10c03b48a19072 0x22962dc888c9147 0x3cc07588950029 0x19c1d6838c912b)))) (q (q (q (w 0x18962f18624914f 0x226442048a985aa 0x1784311489990ce 0x2262455c5f305aa) (w 0x22be44e88ad8a5e 0x16e42db831d1126 0xb2445048938b76 0x22ce33d86789163)) (q (w 0x139445648b58c3e 0x222c00a889d005e 0xf8c2b5850d06b6 0x1094449841b0842) (w 0x16ec2dc85b7098e 0xb52449c5890b5e 0xecc0a886a3044a 0xa4078838f0e26))) (q (q (w 0xb2409687aa915b 0x22b400a80eb0e26 0xd5c1a6882d060e 0xce422a48ad86b6) (w 0x14341c4856b0836 0x16242d785bb0b6e 0x22e625884da916f 0x21142db84e7112e)) (q (w 0x5245dc5b90b76 0x106c210802907c6 0x22f619d833f071e 0x136c45fc52f1081) (w 0x22f42dd85b9108a 0x131c2c4834d060e 0x108a460c8b706b6 0x23042b5856d115a))))) (q (q (q (q (w 0x167c33c85dd0c3e 0x131c364829f116e 0x211444985890af6 0x16dc2dd88490b72) (w 0x10c28948ad9176 0xc1c00a834d1177 0x111444280db01ca 0xc1a460c41b0846)) (q (w 0xd3444588c3888a 0x131c460856b0a1a 0x19da445c5890b5e 0x23062cd813f111e) (w 0x131c44280731119 0x231e33d8652918b 0x232e24f88c98cf2 0xa6c0ac88cd8b36))) (q (q (w 0x233e43a87970e3a 0x1c62468c159093d 0x194c46888d38a5e 0x13a414f859e91ab) (w 0x165a2cfc7190d66 0x224441848d789d2 0x19e42cf82c911ae 0x233c45888d50bba)) (q (w 0x3c41a2859f8726 0x2314210802301ea 0x15ec1f1856f002a 0x22b444985b90b6e) (w 0xc1c45e84db06ae 0xd6c2638589069a 0x52448c88b116e 0x15e444280a30052)))) (q (q (q (w 0x131c448841b0846 0x222c45b835b0b12 0x22c644786509123 0x57c45ec8d1027e) (w 0x166a462c6cb0e32 0x14bc43a87970536 0x4fc2f685e50cee 0x14bc38e48d982b2)) (q (w 0x19da46cc8d911b7 0xa7c46048dd8d0e 0x219c365871902be 0x3ac07688c191b2) (w 0x2fc0258029002a 0x15ac20d8423110a 0x22b41ad88910962 0x15ec263888b116e))) (q (q (w 0x224c2c485b90b6e 0x12c2cf838c910b 0x107c05f88951182 0x166a2cfc45f08aa) (w 0x235414d85dd0cf2 0x235a445c8670f26 0x1942448c8d51166 0x224445048ad8d0e)) (q (w 0x21d2445c8cf1116 0x3840a548b78a5e 0x16dc1c683931116 0xe94353488b8b72) (w 0xe141ba48c190c6 0x17fa1c2c31d1116 0xbcc0cb862d0c9e 0x15ec1c2859e8bff)))))) (q (q (q (q (q (w 0x16f42dd85b90b6e 0x16bc289831f063a 0xc1c1a685b108be 0xb521c2c4c70622) (w 0xe122cfc59b116a 0x73c14743858592 0x6ac00a80ed052a 0x71a445c1e903e6)) (q (w 0xa3c0e781ab03ca 0x4b438e48cf852a 0x236641a87b511ab 0x1c64462804f0d4d) (w 0xeb446c852f0eea 0x10c0f8838d0726 0x39c44a80ed002a 0xe1444588cf017e))) (q (q (w 0xc742de85bb0b72 0x117c2d78513063e 0xc44183834d0b62 0x22fc4224385898e) (w 0x15ac2b683851117 0xc44183834d0a1a 0x131c4498885063a 0x16242d785bb0b72)) (q (w 0x65428743858b16 0x99400a48858322 0xe3c0f2802b038a 0x136c0e9833b0356) (w 0x1daa449c31309ca 0x6ac0f288958a66 0xc4c27284db03a6 0x14bc41048bf898e)))) (q (q (q (w 0x20942c588bf118b 0xd34183850f0b72 0xe1428684c70b12 0x183a45fc5af110a) (w 0xd5c22f48dd91ba 0x23860f782c691bf 0x209445f84b11189 0x16bc44285b9070a)) (q (w 0xbac177850c870b 0xe162d78385117f 0xcec471c1d30a01 0xc7427284db0712) (w 0x2182472c5b90b6e 0x208c47288e78a5e 0x16e41c2886b098e 0x23a61ef845e91cb))) (q (q (w 0x52475c029071d 0x220a476c029008a 0x23c61c788ef86d2 0x106c21180a311da) (w 0x23cc18e88e691e7 0x1d442c484c70af2 0x208c2dc886b0fe6 0x52479c8e5070a)) (q (w 0xc7c47ac307069e 0x224443048f78622 0x1aa42728425074a 0x184038802b0842) (w 0xda400a838f0052 0x22463f98751069e 0xe3c19d84db11cd 0x22441b08307008a))))) (q (q (q (q (w 0x23cc1ef83e311ee 0x16242bd84c711ca 0x16e443587f30ea2 0x16ec42185b710de) (w 0xd82448c3851046 0x36c22a846305f6 0x23bc1c7804511da 0x22f2472c4230836)) (q (w 0x384354871b02c2 0xce41838455075a 0xe441c4804b0726 0x108c21280bf11ca) (w 0x12cc2b5831d0836 0x1fcc42188231122 0x16dc26383850ea2 0xe162c485b10b76))) (q (q (w 0x6fc448c5330eed 0xa6c273879509c6 0x235c2cd859710c2 0x127c32985dd0cf2) (w 0xecc18348bd82c2 0x1aa4473c3ad11cb 0x131c1c48393117a 0x17fa479c7f30af6)) (q (w 0x10242cb83cb09d6 0x17942ee863f0cf2 0x58424f86510ca6 0xc1c1b183ad0d52) (w 0x15ec26383930662 0x213c3f987f10e9e 0xc1a1b1c309084e 0x235c430831306ea)))) (q (q (q (w 0x127c32985dd0cf2 0x1fcc2bd84c702c2 0x1aa4033889086eb 0xdd621383750797) (w 0x3642ffc265051d 0xa7c14d86cd0f2a 0xe941e5474f852e 0x23cc1b1838d06ea)) (q (w 0x16c42d7845f1066 0x109c2dc886b0b12 0x16ec42185b710de 0x2b409d4363870a) (w 0x5dc183834f002a 0x1bcc18983210d9a 0xe94430829f0d52 0x19dc24f88d70b36))) (q (q (w 0x1d442bd84c70ca2 0x17fc3ca43758fe6 0xb521e5c2970536 0x19e42ee861f0a96) (w 0xd3c00a83cb0b36 0x21841898321060e 0x1d442bd84c70a5e 0xd3c18345ff8fe6)) (q (w 0xc4c19088f4909f 0x235c2cd88610796 0x127c32985dd0cf2 0x18fc20780bf0bfe) (w 0x15ec26383750bca 0x1fcc3a885890b62 0x21bc21385b910d6 0xe142dd88430b6e))))))) (q (q (q (q (q (q (w 0x1c6a1bac30906c6 0xdd40a68159028e 0xd8c2dd8843070e 0x1aa41d288bc86eb) (w 0x70c3ca45ff80c2 0x166c430829b09c6 0x194c2ee867911ae 0xcec3548161093e)) (q (w 0xe4c1b483070766 0x15ec26385ff071e 0x6fc3ca45ff8fe6 0x218414d877709c6) (w 0x19e446b859b0a66 0x58424f86530bba 0xe4c1d9833b0d52 0x1141a7838f060e))) (q (q (w 0x22463f9857b098e 0x1fcc1b4846306c1 0x166c05f83ca91eb 0x17742f68679027e) (w 0x234432886530bca 0x1aa4032871b02b2 0x167a1e5c04b117a 0x1c6c11081590e9e)) (q (w 0x1aa403380650eee 0x23d41c783cb074a 0xdd42ff8891002a 0x16242d8857b06c6) (w 0x16e443587f30ea2 0x210c2db886f084e 0x14021b1c3850b76 0x136c27281b505f6)))) (q (q (q (w 0x23cc430877706c2 0x1024184852f0a66 0x166c33b85e50c7e 0x131c00583e50e9e) (w 0x21ac3f985890af6 0x16dc43784270b72 0xf241c285bb1086 0x23ca1bac3630ad6)) (q (w 0x178433e43cb8bfe 0x1024430864511ae 0x15ec1e583090642 0xd6423243cb884e) (w 0xf9c1e580150bdb 0x210c1b183c906ea 0x1d443f9886b10de 0x16c42dd85b90b6e))) (q (q (w 0xd8e1c284070b12 0x12c41c888890651 0xd6c289850d0086 0xa6c46643758006) (w 0x1a9c3c983cb82c2 0x1e5c1e586aa8bff 0xf2e21385ff0a5e 0xf2c33ec8b710cd)) (q (w 0xe4c1d682951116 0xd34286838d0ada 0xcc018802d060e 0x15ec2638321062a) (w 0x16242dd85b90b6e 0x22142038375002a 0x178c2fa474f8b5e 0xe3c1a688e48bc7))))) (q (q (q (q (w 0xb422fac0610722 0x65c2fd85d50c32 0x17560f7821a85a3 0x14bc43345fb837a) (w 0x16e42db867c8c33 0x22f6131828e9123 0xa5c14d82930f2d 0xac3bc821f0b3e)) (q (w 0xe3c1c488ed00e6 0x38c0de82928b3f 0xa5c14f83cb0d9e 0x177444686790b36) (w 0x167c1c9849f0ca6 0x109c2dc857b0a5e 0x6f444643cb82c2 0xa7c36580e30526))) (q (q (w 0x177433c859b052e 0x23042ff849f0ca6 0x109c2dc857b0796 0x15ac28643cb82c2) (w 0x16c42d7835708be 0x20d429788308b3f 0x17ee03985fa8bff 0x543a785f50795)) (q (w 0x16bc442840706ea 0x16e444584c70b12 0x98c16343cb8b76 0x1aac29786a691af) (w 0x17d42dc88910796 0x101c1ba80150e9e 0xd8c2d78885070a 0x14021e5c4c70b12)))) (q (q (q (w 0x143c2bc81d31126 0xf2c25884db09ca 0x16dc263874f07ce 0x22142c585890b72) (w 0x101c1b183750b3e 0x1b6a1e5c5af070a 0x18ec1d382d50442 0xc3c1b286310b9e)) (q (w 0x103424d82e1003e 0xe9e213849f0812 0x1dbc2fac22105a9 0xe9437a463b908a) (w 0x18ec213849f074e 0x177431f861f0ca6 0x166433b86790bca 0x21d4299877c874f))) (q (q (w 0xafc08f814d074e 0x71409c828f052e 0x29405081ab03ca 0x74c1a1833f0792) (w 0x136c272857909ce 0xc1c19583131126 0x1324258850d069a 0x16dc1bb857b098e)) (q (w 0x16c42de85bb0b72 0xdd4442858b0b12 0xdd600285af080e 0x1c621d3c14d028d) (w 0x18ee0a68159028e 0x1d3e16a854b093d 0x1d3c0b088810c75 0x19e42ee861f0ca6)))))) (q (q (q (q (q (w 0x994467463b8b36 0x1b2c3c9889181b2 0x109c31d829f0536 0x131c43188671082) (w 0x16ec2dc85b70af6 0x142d788850b16 0x99c164489386ea 0x1e5c44886ce91cb)) (q (w 0x131c14f829b0a5e 0x16bc442858b0b72 0x22dc4498375000a 0x224644985b90b6e) (w 0x22de2dc85b7116d 0x2fc14084d1081d 0x4b438e80750296 0x233c07488d491db))) (q (q (w 0x2234476879704ca 0x14bc00288350f6a 0x1794307863f11ca 0x22dc213859b0cee) (w 0x16e42bd84c71122 0x167c2d788850b16 0x21121bac89306ea 0xdd42dc85bb0a5e)) (q (w 0x7bc38243759126 0x14bc3da45e58e02 0x224e2dc88918f62 0x1b2c3c980d7051d) (w 0x18ec14b829f0536 0x72231dc4270a5e 0x1d410b821b039a 0x15ec31d8618916f)))) (q (q (q (w 0x53430f82d48c33 0x19e40a3821d0bba 0x71c2cd8075042e 0xa5414781cf052e) (w 0x223231dc00501d2 0x21d4213863b116e 0x222c002857b0c32 0x22142dd85b90b6e)) (q (w 0x4b438946198b5e 0x20c409687188c77 0x235441a46798a5e 0x186444885b90cf2) (w 0x143c258856d058e 0xe142dc83cb06ea 0x22fc1b1859f0b5e 0x1f321b1c5af06c6))) (q (q (w 0xe163e883758a5e 0xf2e2de83630b72 0x6ac0f285330ec5 0xc4c26d84e503a6) (w 0x16e43e8858b0796 0xd34183850f0e66 0x1efc3e785af0a1a 0x131c2c485bd06c6)) (q (w 0xe940ae849e8797 0xf2c25883748b3f 0x16e41b187cf0fa2 0x39421043638b7a) (w 0x14b429a886286eb 0x186647883908797 0x6e427181db0519 0x5640aa86a28cf3))))) (q (q (q (q (w 0x22de0e084e2910b 0x233e0c982670029 0x52a46ac3b7071d 0xa6c13e48ed81e6) (w 0x23ce13b859091e3 0x23d619883390841 0x23de0a980c5027d 0x137247cc26f04d1)) (q (w 0x1f3427788fb837e 0x1f543e887630f06 0x23fe070814491fb 0x51a480c7010ed6) (w 0x1d0400a490380ea 0x1d43c449058fbe 0x1a400a49078ebe 0x1d7c3c3872b1213))) (q (q (w 0x2004484877e9217 0x195c32a49098eba 0x184a486c6230cab 0x184e14085dd8bba) (w 0x4ea324c6870c91 0x1d0c00a490f890e 0x200400a47438fc6 0x1ccc00a49118eba)) (q (w 0x1f9c00a47338f7e 0x1cbc00a47478e8e 0xebc183472f8f46 0x245618e83889227) (w 0x1192489c4731225 0x230a48bc47d0696 0xea418348c38876 0x1d2e3a580149233)))) (q (q (q (w 0x187448dc6870c1d 0x185248fc281123b 0x19ec32149218bc2 0x103c491c5f10cf7) (w 0x249e343863e924b 0x17742f849298cee 0x1e1c39580149257 0x1e2c14d88288e57)) (q (w 0x6fc14a492d8f86 0x24c623e8306925f 0x1e3c3c584270f35 0x24d649386509267) (w 0x18fa2f0c5e10be5 0xa6c42445f39136 0x51a44dc78f0f8e 0x16ec3ce493780d6))) (q (q (w 0x24ee03a82169273 0x1d0640f87410355 0x6aa49ec62905e5 0x21da3aec85f0eba) (w 0x14c4386493f8a66 0x176c30049418e3a 0x1b410d45db832e 0x250e0f082ca8c03)) (q (w 0x51a4a2c63f081d 0x35c0a2494780d2 0x252e1f0841e9293 0x25360c781930529) (w 0x108a4a7c0690295 0x144a4a8c2e905da 0x1d40a5495383de 0x160e2c1857492ab)))))))) (q (q (q (q (q (q (q (w 0x1b0a4abc4b10a1d 0x18e24acc6b700ea 0x1a1432546398d0e 0x15e24adc6410c97) (w 0x13cc271495d8962 0x11403b495f836a 0xca24b0c38f0712 0x249409f496385d2)) (q (w 0x1fbc29787f6924b 0x1c74296871a92cb 0x25a60df84e292cf 0x11c4b5c1bf0435) (w 0x1b41c7838d0652 0x1c6429d870c8653 0x1c3429b871a92db 0x1d8c29f87c092df))) (q (q (w 0xba417784e492e3 0x22ae455813e92e7 0x524bac1ed0595 0x524bbc7270ece) (w 0x20824a6c951129a 0x524bcc8030a76 0x15ca39ec7db0e7a 0x14424bdc4c1098e)) (q (w 0x25f61a681e50a4a 0x25fe21d83d7083d 0x21aa0e3c18f038d 0xa3a4c0c5350a5e) (w 0xf1a4c1c0d904c2 0xe3c1c8833906d2 0x177e2ef8666930b 0x199e43585390ef1)))) (q (q (q (w 0x199c299852d0eed 0x1dac213877c8ccf 0x1dbc29c8842930f 0x13141b8852a9313) (w 0xbf418083c69317 0x263e190838e931b 0x19a24c8c21f05a9 0x58c0a246698d0e)) (q (w 0xb224cac0e11327 0x1a14308499784c2 0xc7c1c849998cd6 0xbac17684689337) (w 0x267e33b859c933b 0x268607880eb0029 0xb22294c4c50a51 0x1a042e649a384de))) (q (q (w 0x65c00085f7134b 0x174c2e88000934f 0x174e342866a8ba3 0x2335c341007d) (w 0x258a2e6c5cf0b9a 0x59c0a345cf8662 0x26a6018838e8d0b 0x26ae14088dd0b39)) (q (w 0x173e1c885cf0719 0x12424d6c1ff03f5 0x28c164449187ea 0xa6414d86d2935f) (w 0x1d7c14d87629363 0x26d61d883069367 0x52a4dbc0a70591 0x130425a49b9817e))))) (q (q (q (q (w 0x1c40a444b5832a 0x26f61ab83909377 0x26fe02180450a29 0x143a4e0c29b05a9) (w 0xa6c38349c38a36 0x271e1278568938b 0x24c24e4c0df0289 0x24c622f847988f2)) (q (w 0x118a4e5c3e108d1 0x36c20e49cd8902 0x85a20ec0131186 0xbc0a549cf839a) (w 0x274e1d8838e93a3 0x244a0bac1750289 0x1d44bb491388e2 0xd5c23449d580e2))) (q (q (w 0x1de410f86aa93af 0x276e103822113b3 0x1f5a4ecc22313b1 0x12a41c749dd8b76) (w 0x278614e87d493bf 0xc1a4e8c07113a1 0x108c20f8311086e 0x10f4188842093c7)) (q (w 0x279e13b82be93cb 0xe424f4c3df08d1 0x11cc23249eb863a 0x27be239830693db) (w 0x27c601780330845 0xe324f9c3fb060d 0xc441c449f580ea 0x27e61b5846293ef)))) (q (q (q (w 0x10824fdc1a50495 0xac0a549fd886e 0x10f418349ff805e 0xc7c2114a01886e) (w 0xc1c1fd84629407 0x281e0cf82be940b 0x27ba504c3f5060d 0x10b42cd4a0b88e2)) (q (w 0x9240cf8246941b 0x92624087d6848f 0x86a507c3df08c5 0xd742344a1183e2) (w 0x24661d789189427 0xe2250ac0750721 0x73c0e34a17876a 0x51250cc295051e))) (q (q (w 0x1ad400a4a1b81d2 0x269431446b58d82 0x51a314c2f30002 0x66400a49a580ae) (w 0x287607881448333 0x287e02b8173028d 0xc92259c4c10965 0xe9424f4a218666)) (q (w 0x289603581429447 0x1192513c2630591 0x11f623e8a2986a2 0x15ca1bac8c306e9) (w 0xf642318a2b8802 0x28be0f982ca945b 0xe22518c16f1291 0x27e42344a3386ae)))))) (q (q (q (q (q (w 0x28d6131857893f3 0x138a51bc257051d 0x4fa51cc33b0662 0x163a495c27f1256) (w 0x10251dc2730ade 0x127a020c027066e 0x28fe2078a3d926a 0xc1a520c5b70f39)) (q (w 0xb1a224c44d0892 0x22c424f444d84e6 0x232e465859c9163 0x2122521c4e9086a) (w 0x51a522c84b0b6e 0xf4c1af4a4782ca 0x108a524c2eb060e 0xd8c2bb4a4b863a))) (q (q (w 0x273e4e7821a949b 0x18da527c1d9007d 0x41a485d90c36 0x18de290850c8693) (w 0x5ac0a44a51869a 0x2956131857494a7 0x1d8252bc065028d 0x16243bf4a59825a)) (q (w 0x2486490864494b7 0x126a52ec51b0efd 0x4fa321c643118e 0x297e20688c79246) (w 0x6e4530c4f309b9 0xe561ca849e94c7 0x15ca532c1530d6d 0x1a1c4a24a5b94b6)))) (q (q (q (w 0x6dc1568292928b 0x18be31782f294cf 0x29820a0c05d0281 0x29860d5852b0376) (w 0x235a534c03309b9 0x39c35b48d783e6 0x29b62db877e94d7 0x52a307c8ad0c1d)) (q (w 0x297444648ad80d6 0x29c6035839094df 0x512539c5bb0efd 0x195c3224a75829a) (w 0x29de0f988ce8c8b 0x185a53cc16f01f9 0xc420f46178c4e 0xb41c44a7b8836))) (q (q (w 0xa41c84a7d871a 0x2a06501831f14ff 0x29bc52dc4b114b5 0x29ec193841a9507) (w 0x1a440328700950b 0x10c53b81f4950f 0xc1c290877e9513 0x1dcc3b38a831517)) (q (w 0x1dcc1ea8a8a9507 0x19ca546ca830ece 0xbcc2bf862d0c9e 0x2a460ea8292951f) (w 0x2a4e329867b0819 0xa5254ac0a5051d 0xdcc2324a978062 0x6e426e4a9986da))))) (q (q (q (q (w 0x15d254ec4f71537 0x9a254fc58704b2 0x2a2a550c1b914ee 0xc92545c7670ee6) (w 0x1374019801506b6 0x804280851509b6 0xc840e24aa3833e 0x6ac26d84dd04b2)) (q (w 0xc845504aa58a02 0x68425884db09ba 0x137401983249543 0xc842724aa789b6) (w 0xd6c00a81bb1553 0x19440a6849e9557 0xe3434383930266 0xc842048a890c7e))) (q (q (w 0x2a840e984e50612 0x2a9455584b10a2a 0x14c43b4463f8962 0x15d455186db0c7e) (w 0xfdc1fa876b130e 0x2a2c1ee83d507f2 0xf243b387730e4e 0x1de453784b11506)) (q (w 0x238c272463f94da 0x16ec295468789b6 0x2a2c18083dd1546 0x2a3454187670e4e) (w 0x1dcc258863f0ede 0x18fe52e8a6d14de 0x36c471ca650e01 0x1d9c39380151342)))) (q (q (q (w 0x26860e984fc8e4f 0x106c21180e708a9 0x18b631682f294bb 0x15cc2bc82730b21) (w 0x29be2de876294cb 0x2a1a541c3511261 0x2402543c15902c2 0x2a26203814d02b2)) (q (w 0x2234545c5b90efd 0x193632b864c951b 0xf1a550c0d304fd 0x11ac2da4aa380ca) (w 0x1434023835e954b 0xa7c5354aab8a1e 0xe42535c7631366 0xc7420d4aad8a16))) (q (q (w 0x296e52d8a8c955f 0x2a2c3b485310ef1 0x1dcc52d8307069a 0x2a34258850d0ece) (w 0xcc14a4a5b8c7e 0x2ace14c82d49563 0x12d24f6c35113d9 0x65425944b585de)) (q (w 0x9b60c9826c8967 0x72a0e2c18f0389 0xbb41f341cb831e 0x163e263858e87cf) (w 0xc9225bc195096d 0x64c135432585d2 0xfae17683ea84d7 0x7da0fac19103e9))))))) (q (q (q (q (q (q (w 0x6440fd41f78322 0x7e60c881f883f7 0xfa21afc2eb06bd 0xbb41f643e985da) (w 0x7260c781c887db 0x9a2193c2e9064d 0x131c47942698326 0x1646263859091e7)) (q (w 0xd820fec19103f9 0x220428c436185d6 0x23be17588ee9103 0x13e227dc4c309f5) (w 0x130c27e44f98986 0x1406261850089fb 0x149a295c4c50a55 0x130c27f4527898a))) (q (q (w 0x23e60c988f889ff 0x27524ecc2d313b1 0x6444d649d580d6 0x28861748a20935b) (w 0x13b251dc4c71475 0x12fc2bf44ed8976 0x160625f85808aff 0x942129c18b04a5)) (q (w 0xb941e842518316 0x6260c481b087a3 0x12ba0d8c2e1061d 0x36c4bf418d831a) (w 0x12be0348a10861f 0xd224bfc0e314cd 0x3c19442e385c6 0xd264a889e28653)))) (q (q (q (w 0x24f1c00714c1 0x176400045d78bae 0x17662fb81968003 0x65a2fbc5f9032d) (w 0x18ac17941978bfa 0x17a632b85e885e7 0x196a2f5c6270bd5 0x1a0431845f98d02)) (q (w 0x180e34086028bfb 0x65a2fbc6830bed 0x199417941978cca 0x175e32785d685e7) (w 0x1832313c64f0c59 0x186c000460d8c36 0x63e0c780148003 0x520cec19d0029))) (q (q (w 0x61c00a4195832a 0x6460c88014830f 0x520c9c1930029 0x1cdc00a419b8336) (w 0x18ae3a480148c37 0x52316c6ff0029 0x1d5c00a46318e9a 0x195e3aa80148c9f)) (q (w 0x5232dc6d90029 0x1d4400a46658eb2 0x5634780148d03 0x6aa003c0070355) (w 0x440d5400d801a 0x6ae39c81aa8023 0x63625c82e70319 0x12ca25cc7eb0e95))))) (q (q (q (q (w 0x130425b468385de 0x1a3e1fb8a3a896f 0x61a0cac2ef0329 0xb7c30d41878e6a) (w 0x18ae3f4862a8c37 0x18b20d5c7eb0355 0x1fbc318462d8e16 0x193e3fc864e8c63)) (q (w 0x196a32bc7f70cad 0x1ff4332465b8dca 0x1a063f986808ccb 0xca200ac69b0029) (w 0x13144f143298006 0x1bfe18483888db3 0x29c0c9832307cd 0x1ce614288f88e6f))) (q (q (w 0x64a3a4c02b0529 0x28623a5c00d000e 0x182a3a6c005014a 0xd4c232460b8bae) (w 0x166c494840c86a7 0x1d561fa8a2a8ea3 0x1d5e2ba83f70af1 0xd823acc2c914b1)) (q (w 0x1fae1c78389008a 0x65247cc3090d0d 0x292a494c0ef01d2 0x29c1f349e38792) (w 0xb5445a859c9423 0x994074828e916b 0x28ee1e484629457 0x118a52cc3230845)))) (q (q (q (w 0x3243a84a6187b2 0x299e100852a8ea3 0x3242064ab58a2a 0x2ae6015818e956f) (w 0x297a3a8c29d0ea1 0x2aee21680c7029e 0x13b62fb866109d9 0x1192330c04512ed)) (q (w 0xf4c2314abd86ae 0x1d36053874c957f 0x26ca560c02d0845 0x38420f4ac3851e) (w 0x12242458306958b 0x2b262568568958f 0xfaa544ca890d6d 0x2b2e210841b014a))) (q (q (w 0x2b3618b84f109b5 0x2a22567c0e70389 0x2a2c3bc4a8982be 0xc5c26d4ad18a62) (w 0x2b362588acc95a7 0x1d8a56ac0e10841 0x12c45324a899512 0x2b66258850c95af)) (q (w 0x2a2256dc46b026d 0xf542b94a898b7a 0xc5c2714add8b12 0x2b862c5857495bf) (w 0xf6452d4ae384b2 0x2b963b98767060e 0x2b9e28e83510a19 0x1c9c07880e511c5)))))) (q (q (q (q (q (w 0x238e07a8a588e4f 0x118a52cc4810db5 0xcfc20d4ae988f2 0x2bae52d83171172) (w 0x1192576c481026d 0x9cc2c74aef86ba 0x181e303818895e3 0x502579c2550591)) (q (w 0xcd426e4af581ba 0x16c42b94af789ca 0x2a4e549849a95f3 0x12c456c836b1555) (w 0x2bf6191842095f7 0x15d257fc3190841 0x25da580c58b04ba 0x2a2581c0e501b6))) (q (q (w 0x2c1f34b05815a 0x7a41654b0786be 0xbf41988aca9613 0xbf418b8aca9617) (w 0x2c3e131828c961b 0x11ee23f847b060d 0x143428a837314cd 0x2c46078842094cf)) (q (w 0x1adc02b815d0d21 0x51448081470e4e 0x1c9e0a6876b0e02 0x15a2589c0330389) (w 0x2c4c26d4a3b9476 0x9bc1364b1389ba 0x70c58ac2950526 0x3ac4bb4b1781de)))) (q (q (q (w 0x2c6e1f988ee9633 0xc1a58ec51d0a19 0x136a58fc4430872 0x13d45694b2189ea) (w 0xfec1b7888295a7 0x18de1a886369107 0x2c8e0a980c7147d 0x4da26ac4d50525)) (q (w 0x16ac26a4b25829a 0x2c9e1f2857889ab 0x117e1b9836d08bd 0x1c02594c36f060d) (w 0x2cae0a68159028e 0x28462b98a110ae9 0x1bfa569c4b115a5 0x19452346ff868e))) (q (q (w 0x4b438086db165b 0x102437f845a965f 0x119237fc9270c92 0x54c3934b3194ce) (w 0x2cce18e84da8e4f 0x1c9a59ac3f311bd 0xd341834727880e 0x18d417881b0966f)) (q (w 0x7c04b800105c6 0x25e206840908b6 0x1c02171c20103e9 0x17dc30442f19632) (w 0x23ac2104227844e 0x16c1c84609863e 0x18402d897691d7 0xa44ea88a29633))))) (q (q (q (q (w 0x16062c085649673 0x189c338865d031a 0x10a455b42f385e6 0x272e4e589768ce3) (w 0xe3a52cca5908c9 0xc7448a86090cc2 0x2a1e5438b2a8cc3 0x11a255bc3571661)) (q (w 0x11ec2324b2b936e 0xa409f82f09663 0x116c1e48423017e 0x196432885e30c92) (w 0x230c35b87270936 0xd1c1a6835b0096 0x1d9c18e8915071e 0x109456887690ee6))) (q (q (w 0x102400f81b085e3 0x294210401f881a 0x1986557831d0cc2 0x2b2a04bc3cf012d) (w 0xe32393c2fd0622 0xd6c28a8b3b8086 0x2cd61fd8b34967b 0x1b6a59fc3130711)) (q (w 0x29643bf4b4188f6 0xbc43304a5986ae 0x2632178cad10ed2 0x2abc56583d71632) (w 0x2fc09f4b43863a 0xc1c1eb87011496 0x1d9c1d68b1900ca 0x16d25a2c04b0ee6)))) (q (q (q (w 0x26cc14784230d1e 0x148416a829714d6 0x1d8c5a283c70446 0x18942f185bd1512) (w 0xce424c86590efe 0x1d9c5a184251106 0x1de4536877d0ee6 0xe4c5688769063a)) (q (w 0x1a3e3b7876d05e2 0x10d42108b030d6d 0x152416a49b3884a 0x292c53585498b3a) (w 0x2a2422d87630792 0x189432488b30b7a 0x196432886530efe 0xd1c1ad89b30932))) (q (q (w 0xbc41c9868f13d6 0x1dbc5688769063a 0x1de43b68a6d0efa 0xd3458e42f1911a) (w 0x2cf430489768d1f 0xbc654582f094d7 0x2abc28980a51671 0x220c2d988f50766)) (q (w 0x1dcc3b38abd08f2 0x1da41ab891513d6 0x2a26178877f15a2 0xd5c59e8a7d1395) (w 0x272c2a8888c9397 0xd5c54484b50a1a 0xbc6568876905e2 0x1dfc2de8a870ec5))))))))) (q (q (q (q (q (q (q (q (w 0xf3c37f86510936 0x2af237fcad10ed2 0xd5c1c483131682 0x1dcc3b386ff0eda) (w 0x1dac56887690ef6 0x25c52c876c8dff 0x126432889270c92 0x1c9428184c90726)) (q (w 0x1bfc56887690eca 0x261c546876b0ef6 0xbc6536876f05e2 0x108435b8003159d) (w 0x1bfe21284351366 0x199a392c8c90935 0xbc617888c99516 0x9fa4e5c5350ee9))) (q (q (w 0x34c09f45638ac6 0x296c1ee830694b3 0x1d9c190831312ee 0xac0e24a5b8ee6) (w 0xc1c1a68ad8950f 0x1d9c5698add0c7e 0xc1a544c4b10ee6 0xdac4f94a8d922e)) (q (w 0x2b4e536877c959f 0xf8c19d833f14d5 0x12c457588b90d0e 0x199c535c31d0ee6) (w 0xbc4569859315d7 0x1022581cad10ed2 0x28441e482fd11f2 0x194449383630ae6)))) (q (q (q (w 0x1dac56887690ee6 0x12c428184570b26 0xc0452d868691f3 0x296e258877305fa) (w 0x2cf452d83631421 0x12c447c84990726 0x2b443b485930a06 0xe2247cc66708ae)) (q (w 0x2b9418988b90676 0x2b9625883570c6e 0x2c7623c8a61060d 0x23e43b68ae50ccd) (w 0x1dbc56887691606 0x2234178877f15a6 0x2c0e1ad838c91f3 0x2ce61f180ed083d))) (q (q (w 0x11a25a0c5850ae5 0x2bac4c34b4787ca 0x223456887690b26 0xbc43b788f915a6) (w 0x23e61a6838885e3 0x27da4dac3ab1369 0xf8c20f4ad38762 0x22a6454865895d7)) (q (w 0xb3a5a4c47b08c5 0x2a2c1784b4b84ce 0x28261b58a0885e3 0x19444938649012d) (w 0x13bc59940978936 0x139427986fe8c93 0xe4237fc31d1666 0x11ac55e4a8b8642))))) (q (q (q (q (w 0x2b443b482f1169b 0x192437f877c969f 0x1bfe1ed84628c93 0x138a5a8c1c31551) (w 0xfaa5a9c1c30642 0xa45258b5587e6 0x19841c7804512ee 0x11525abc31d122a)) (q (w 0x263409c81370226 0xe445a18b190672 0x44e5ab831d06b6 0xff45acc5050b69) (w 0x1d9c19c86190d0e 0xc741c8846b0ee6 0x1a1c1fb8b5896b7 0x2d6c3938a7b1596))) (q (q (w 0x16dc5ab87730722 0x1dfc178846b063a 0x2a025aecad10ed2 0x2c641c1898d07d6) (w 0x2d5c089897716ba 0xbc423586db0b6e 0x44e56887690efe 0x1d843af82610eb1)) (q (w 0x16d23acc12d11ee 0x12b428285650af6 0xfcc183833f1666 0x1c040758a4b0792) (w 0x230c02586b70eb2 0x2454330838f069a 0x11ac3b787730ece 0xc743bd877f05e2)))) (q (q (q (w 0x2aba282cad10ed2 0x159618e8421014a 0x4f422a81631201 0x2d6c5a28077131a) (w 0x14142db85650672 0x19a408980050016 0x1b6c32c86510bc6 0x2b443b4876b05e2)) (q (w 0x29ba089c77f0eda 0x22cc2a3859d053e 0x1df435b87590be2 0x12c3808b1f1186) (w 0xe3c5ab8065069a 0xe4c34889150cc2 0x1d9c089849f1446 0x1dac18e87790ee6))) (q (q (w 0x1dfc3b68ad10ed2 0x16dc34341138ede 0x16e408986668a0b 0x5dc09a41138efe) (w 0x1dfc08988a48eb3 0x1df41ad89b28227 0x16e45a185b70722 0x10943b7831d0cc2)) (q (w 0x19865688769114a 0xc7458686490a09 0x12dc4e584250ee6 0x1dac08986610eee) (w 0x1dfc56887690ece 0xcfc34341138ede 0x2cbc348450589b6 0x288c14d809b04a2)))))) (q (q (q (q (q (w 0x174c329874f0ad2 0x191c320867b0c4a 0x17e42fe818d003e 0x1dc4317893d0c1a) (w 0xf3c56887690eca 0x93414b8ac284a3 0x10342b4859d017e 0x194c49386691166)) (q (w 0x1a1c24f84ad0ca2 0x94419583a109d6 0x11bc3b985bd0ec6 0x1de4264850308da) (w 0x44c1e785b70efa 0xbc43bf877b0eda 0xffc09944eb8ede 0x16f412887628c1b))) (q (q (w 0x194c24f83a105e6 0x1024320867b0ba6 0x1d943b884eb0612 0x1dbc178846d08de) (w 0x1db43bd8113079e 0x1de4264877f0a06 0xbce322866c84a3 0x22943bf85b904a1)) (q (w 0x16e433342518efe 0x94612888c889d7 0x101c1288a6d130d 0x44e5a7876f0226) (w 0x2322128c3131641 0xdc418341138226 0x199c5448a6a8c5f 0x16e40898ad10ed2)))) (q (q (q (w 0xd6c56c46498efe 0x284417e8a5b0c7e 0x16dc28184b106c6 0x1da432486670b72) (w 0x1dfc2dc811315a2 0x18fe3bf85b9111a 0x44c3bf8ae509d5 0x44e56887690c7e)) (q (w 0x18fc5a785350eed 0x1032089c1130eea 0x2d409a44eb879e 0x19264618ad48c7f) (w 0x2b6a330c3cf0811 0x44c17886db029a 0xbc646782c88227 0x1a4622d895b0821))) (q (q (w 0x1d3e48a834d0ccd 0xf7c3b0c3110835 0x44e53981128ecf 0x14023b4c0df0291) (w 0x1a1a3b6c33f03ae 0x694295476f8962 0x63a3b8c5af0b22 0x12ca3b9c02f014a)) (q (w 0x12ce0f782190382 0x10823bac0f10295 0x15c3954777863e 0x1c0c35c814701ae) (w 0x5840ac815f0d26 0x16e43ce4779829a 0x1b72452c7970efb 0x1e22464c69302ca))))) (q (q (q (q (w 0x1cac485806b0a7e 0x242e29888a49203 0x256e3ca852d1149 0x25de485878906b6) (w 0x1e542a881f10a25 0x1e4c29785350f2e 0xc2451f878b063a 0x25dc1c683910726)) (q (w 0x242c3c4814b017e 0x261e29988a492ef 0x24044bb89b38ebe 0x22a424f49018e56) (w 0x1de40a24977853e 0x1a4c381814700ba 0x1de60a6816102b2 0x1e0c4e5c5bd0f39))) (q (q (w 0x29ae49c878e94b7 0x241a536c4410841 0x1e6a483c9871216 0x38435c4987853e) (w 0x124c3cd8933086a 0x29ce258851494df 0xc7c21083f30c31 0x14cc3af4a899406)) (q (w 0x2b4629787929587 0x7fc12581d709c6 0x1504561821b0432 0x52c018802f1396) (w 0x2324452807b120e 0x29ba452c907028e 0x52c00589011482 0x22944838147029a)))) (q (q (q (w 0x232256ac9390f1e 0x16e43cb8a3f074a 0x1ae43c584290f3a 0x2b5439580d701d6) (w 0x51c0a6814b017e 0xc2449c878f114a 0x1e32464c907071e 0x1e6425b83cf06ae)) (q (w 0x1e4c1c8857709b6 0x290c18484e70af6 0x28fc206859d0b36 0x1e2c49388b3053e) (w 0x3ac32886530d72 0x127c06b80a50146 0x1e6c53787971202 0xe4c3ce85b70b72))) (q (q (w 0x52c05f87871192 0x1e0c4838147029a 0x24e43c788a51396 0x23262988796914b) (w 0x1e7445287890b72 0x2406036838c914b 0x2b0a000c1290001 0xb2c2dc879703de)) (q (w 0x1e3409687810f3a 0x241e452870306ae 0x704272850b0435 0x121424183069397) (w 0x229e1a688a694df 0x1e2448383890f11 0x2b0e199890b0672 0x256a56ac12d0f01))))))) (q (q (q (q (q (q (w 0x146c3ce4ac39586 0xff41f9857295cb 0x2cbe28582ca9643 0x241e4ad89070711) (w 0x241c5a1c90b0f11 0x2d1602f8218920f 0x1b725a7c1ef0595 0x129c48c83ff026a)) (q (w 0x1e1c3c889071106 0x85a5abc90b0f12 0x12c45904b5b8aaa 0x2b564a98ad496bb) (w 0xdc43cb85330ebe 0x1e1c18388ef0756 0x1e244838ac30f22 0x23be45287031216))) (q (q (w 0x19c1e3855115a9 0x26ce38183911366 0x1e742db8b590a09 0x1df43cb852f0f26) (w 0x23bc18083fd1366 0x241c4418ac316ae 0x242c3c487870f22 0x220c55e48ef914a)) (q (w 0x1e243c38791120e 0x23bc3c649079216 0x16e43cb48ef920e 0x1e7447787950a5a) (w 0x241e09c818491df 0xe42485c55709b5 0xfcc1f349b380da 0x23bc26c821a95ab)))) (q (q (q (w 0x1e4c3ca81f10a2a 0x1b43cb852f0a5a 0x273c0e4821a96af 0x2d5a5afc1f116b3) (w 0x4e436e4b578efa 0xd3c18383fb07fe 0x2b0c3c8878716ae 0xd6c572851287ff)) (q (w 0x14e429987970f2a 0xd6c59d83ff0ebe 0xffc3af85390f2a 0x55c452870295cb) (w 0x19844938651093e 0xc242128b5d0f32 0x2cd43c6879311de 0xeac3c78693060e))) (q (q (w 0x2b941c983b50772 0x1e4c3cb831d0f16 0x14e429e85330f2a 0x1e443c383ff0ebe) (w 0x23421ffc8ef1586 0x1684508475f926a 0x2b965ae84b1089e 0x113c22981770c19)) (q (w 0x1b7451185b70d26 0x1e1404b846b0f3a 0x194428183770e52 0x2b943cc8661124e) (w 0x1094561849308ae 0x14bc3c9831d0f16 0x23bc184877d0f2e 0x115c3bc8a5a88af))))) (q (q (q (q (w 0x124c520844e88af 0x2b0c22b878d166a 0x2a0c5738a668c1b 0xc7420984b511be) (w 0xc1c1ab88ef0c1a 0x2b0c22b878d166a 0x27a2209c7870f22 0xf9422f460d86ae)) (q (w 0x1e4c1908ad90e56 0x113c2df87970a5e 0x2cd418384130c1a 0x124c22b878d06ae) (w 0x23bc56187910f0e 0x27ba1ffca6b07fe 0x26b410d441387f6 0xffc4ad444f8432))) (q (q (w 0x115e063892487ff 0x2d0a22fc1b509b9 0x5a40a343ff87fe 0x1a4e03a838e8c1b) (w 0xd823bcc927133d 0xdb41af48df86d2 0xbf422948ef8a1e 0x13a445a445188a2)) (q (w 0x74c0e444538442 0x2b642588ab4924b 0x267e0da821492b7 0x245c4d6c313060d) (w 0xc7c030838e922f 0x29062dc872293df 0x118252dc479157d 0x29ae1ac83891106)))) (q (q (q (w 0x1082541c3b10711 0x26aa55ac41b0ee6 0x136c27284e7035a 0x2b0e2dc884a957f) (w 0x2b9605180290325 0x2d5e42584810dd9 0x108248fc91f05a9 0x3c43a34b6196aa)) (q (w 0x2d96051819296c7 0x11a423283f51651 0x9a25b3c3311653 0x2da62bc857304e6) (w 0xe3a5b5c55d1319 0x2db650a88df91be 0x2c6e1c78b1b0841 0x2dbe18f8a03142a))) (q (q (w 0xc9a5b8c0eb0289 0x108c20f8b738666 0x15e25bbc3e116eb 0x9cc2bc4b7987be) (w 0x15e25bdc3df0ae6 0x2dee1ef8b7b04d2 0x28125bec06f0ee9 0x6fc1494a0593f2)) (q (w 0x6440c7821a96ff 0xba41758a149703 0x1d40788b6e9707 0x2e1611b818496df) (w 0xe3418e804716b1 0xa6448f4b87871e 0x13940e981c4923f 0x57c3634b8989b6)))))) (q (q (q (q (q (w 0x280c1f984209717 0xb8c2864b8d863e 0xcfc27142e38a2a 0x1b1407586b4971f) (w 0x2e4e18e84e49723 0x2d9e1c88b670719 0x2e225cac317060d 0xd5c28a4b97863a)) (q (w 0x73c136828e9733 0x71e58a81c70342 0xf1a5cdc221123d 0x93c13e4b9d86de) (w 0x130c599884c973f 0x2c6c5254ba18982 0x138a58dc31d13d6 0x16e44884ba3863a))) (q (q (w 0xcd42104ba58cae 0xb45b94ba7867e 0xb2a5b9c423083e 0xb42724ba98086) (w 0xc5c5024bab8056 0x28164a88423083e 0x11925d6c3170841 0x3a44824baf8902)) (q (w 0x289c1f44bb181de 0x2ece234846507ea 0x11925dac35916cd 0x2ede23483e907ea) (w 0x2ee6001800b01f9 0xa4c14680ef16c9 0x2ef61fa83e89777 0x15da5dfc1af1081)))) (q (q (q (w 0x2ec09c4bc1814a 0x274e18a89d29787 0x20ea5e2c4ef09b9 0x1c44c74bc78b76) (w 0x143c1b685149793 0x2efe5df878e9797 0x1a5a5e6c0d30819 0x2f3e3e3870702ae)) (q (w 0x24aa28fc51f0a1d 0xcec2d64bd181a6 0x1543834bd38672 0x1c3274bd58f82) (w 0x1d2a5ebc857001a 0x1cba5ecc22f0452 0x2f6e3d7800d000e 0x3745eec06f0291))) (q (q (w 0x6440c7821497bf 0x2f860d5800d000e 0x2f8e0c88193059d 0xb2a5edc01117b5) (w 0x445f04be583ce 0x1c006862c97c3 0x2f9e38b80110e2e 0x1c00680110e65)) (q (w 0x1d5c4794be98f96 0x1bc3994beb8aea 0x1a4037819c97db 0x2fb60348bec97df) (w 0xd2392c7250b35 0x2bdc1924bf18642 0x2fd625884e497e7 0x8525fbc4b109b9))))) (q (q (q (q (w 0x5025fcc1d5039e 0xfd41f34bfb82d6 0x86c0f2844e97fb 0x3006291850e97ff) (w 0x1bc0a54c0383ca 0xe641d28810980b 0x1be421a86b0980f 0x302e2dd87ba9813)) (q (w 0x1eea606c5b70fad 0x121409d4c0f8b7a 0x304e1f18b749823 0x5260ac063028d) (w 0x305e037806300d2 0x2144354822b0e95 0x306e0de82949833 0x253260ec3d7060d))) (q (q (w 0x307e079805700ba 0x51a610c1670df5 0x2b941644c239752 0x190c2754ae5828e) (w 0x2b966118ae48c87 0x1452611c0b30261 0x16f43914c2583de 0x30a60e08218984f)) (q (w 0xefc1834c2b9756 0xbc10c4c2d8776 0x79428f4c2f8052 0xf1618083c49863) (w 0x30ce10c804303f5 0x7540e7819f17f2 0x30d601e811e839f 0x9741644c3782fe)))) (q (q (q (w 0xf061e083069873 0x16ac0ed833f0a01 0x14bc52587188b57 0x22e261dc71d1282) (w 0x1c8a61ec33f0666 0x30fe1a68ad90a42 0x1b5a620c4f709b9 0x12c43aa83f90272)) (q (w 0x31162808b129887 0x1c8a623c19f03ca 0x310c624c5730b12 0x1c2c1898c3f060e) (w 0xc9261fc4b10e2e 0x137457b84f31876 0x12c45f381f5036a 0x299261dc047187e))) (q (q (w 0x28141af85b90602 0x2c4c19a8325188e 0x28c61d819f03ca 0x14053825f04ca) (w 0x11c61f84b10e2e 0x14040ed82929877 0x28442c582690b72 0xd7c180873714ca)) (q (w 0x2a9c01880330e2e 0x30ec316831b0646 0x12c43858c3f008e 0xc1c1ec8c489887) (w 0x18b418d8c4306a2 0x12c438b870b1876 0x14fc2f24c3b808e 0x30fc3868c3b0582)))))))) (q (q (q (q (q (q (q (w 0xc9400283e69877 0xc8c1f1862c9887 0xc1c1a88c429893 0x2aac1f2862c9897) (w 0x312462582fb0636 0x11c61d85790eae 0x12c438b870b0a12 0xd743164aab987e)) (q (w 0x2992583cb0707ca 0xc6c58385730b5e 0x30fc38b82fd062e 0x12c45558bcb0a1e) (w 0x28c50283248637 0x147c28045af800a 0xc8c36c8aa7033e 0x16342c485af0c5a))) (q (q (w 0x30fc1ae83d90ae6 0xc6c18387570a1e 0x1c2c38b8aab1796 0x2b7439145898962) (w 0x16241af8003064a 0x2aac5e5831b060e 0x30fc25887170e16 0x1c8c28d89408637)) (q (w 0xc6e18d8ad9187e 0x1d422c4c58b0e45 0x16dc39145af885a 0xc1a18dc31b0db3) (w 0x256a3a8c51d09e2 0x162c3a8850105f6 0x9642ba87570b0e 0x7ac56c8b8917ce)))) (q (q (q (w 0x1c2c001804703e2 0x12c427281d30e2e 0x7d20f5c31b1172 0x29c12e862d0382) (w 0x6942c485730aea 0x7ac18d84b109ca 0x1626299871c83d7 0x1c043918aab8b72)) (q (w 0x74c0f58be703ca 0xc6c45c84b109ca 0x10c433a857e83d7 0x19dc2ce85990bb6) (w 0x1acc14e827d1236 0x81c5c4802f0246 0x13940d687150dfa 0xd6c4a044318e06))) (q (q (w 0x10c438081c10c5a 0x93412c826f04e2 0x2f9c1a1858b0aea 0x148c39085010a0a) (w 0x158438b85b70a36 0x22e427281d309ce 0x7ac28785150636 0x1d5a218c7230962)) (q (w 0x147c3a88be704be 0x13940e987170e16 0x7ac287831b1172 0x1dba2bfc4310962) (w 0xc1a33ac2fd0b0a 0x148c33a8a6509ea 0x29c12f857317ce 0x13940e987170e16))))) (q (q (q (q (w 0x2f2c287831b1172 0x15fc21884b103d6 0x2f9c29185908863 0x6942c5852a8ceb) (w 0x1d5c18384f50cea 0x2f2c2bf84310aea 0x13940e981eb0a1e 0x1c2c258831b1172)) (q (w 0xd5c1c641eb8e2e 0xedc033838c8637 0x15fe1e786908863 0x1b2233ac33b0a01) (w 0x2122348c427085a 0x1a4634886d30852 0x20a440d84350d89 0x253448246d38d22))) (q (q (w 0x106c19a8a848e03 0x1b4421488468e2b 0x2c1e3418578929b 0x9b261dc0430429) (w 0x30fe149828d0146 0xfa624c5c90fad 0x1b45c34c4b867a 0x30ee61d8218970f)) (q (w 0x15a2626c1eb0e3d 0xbce1e784eb05e6 0x313e0eb81d30431 0x2222628c0eb1701) (w 0x2d92629c2fb06c2 0x315616482cb03da 0x221434681610e25 0x315e1b88512910b)))) (q (q (q (w 0x1e2262cc0b3024d 0x120436e4c5b80aa 0x317e059813a98bb 0x12da209c43d0825) (w 0xbb43b944b785de 0x268626189a08ee7 0x2ec258cc0671631 0x22145e74bb181e6)) (q (w 0x2b3e1758ace979f 0x1d2a504c2ed1411 0x3745fd474b8022 0x306e07a8c1a97f7) (w 0x2c2a39bc2ed0e6d 0x245444b0b8672 0x1d4626287509513 0x29921bac00906e9))) (q (q (w 0x1458b4a6592f6 0x2c8e2148b22962f 0x2ca25c3c003170d 0xba448b4b29933a) (w 0x29ae0078a6a922f 0x3fa60cc7f31831 0xd7a07dc0fb000a 0x3fe286850f008e)) (q (w 0x1c9a3a5c1ab0e95 0x2425944438886 0x2db603a8b6c8967 0x15d23d7c7af17b5) (w 0x2b025edc7570b22 0x6f458a4ac18052 0x318e1ab843098c3 0x138a632c47508c9)))))) (q (q (q (q (q (w 0x29a41924c678062 0x2d9a534c8b90962 0x135c4924c6986ae 0xe6435749258066) (w 0xa845f04c6b902e 0x4c3994c6d854e 0x16e43eb4c6f801e 0x31ce51f87c698e3)) (q (w 0xc3640b830d10d1 0xa5263ac3270841 0x66a63bc0e904ca 0x9641328be903c6) (w 0x314c4b14c6f98de 0x11c2e74c5396da 0x137457b850098f3 0x139c184896898f7))) (q (q (w 0x21a4274887c98fb 0x3206074895498ff 0xd4a641c06911d9 0xd4e0078b1d08f2) (w 0x2c765dd81bd031d 0x321607480ef1701 0x321e03a8b8312aa 0xe6e351839b100d)) (q (w 0x3226039806d0c59 0xa32645c0731351 0x95c1464c8d96ca 0x1c8c2db8720991f) (w 0x143c5e5852a9923 0x32560088b809927 0x1c00680110cc9 0x2fcc2724c9790b6)))) (q (q (q (w 0xc1ad85ce97e7 0x24145d889509933 0x13ac40d4bb18012 0x17dc3024c9b905a) (w 0x18160f282148bef 0x2faa1b6c36d0a51 0x1214500452984c6 0x31b62608c6c993b)) (q (w 0x65264fc5270409 0x1304003800d0022 0x328e12a874a9943 0x2a2a652c011031d) (w 0xf7c2b94a8b80e6 0x32a61ef8a7a994f 0x86a655c239042d 0xc41494cad80be))) (q (q (w 0x6dc651828e995f 0xccc4f94cb1805e 0x32ce20f842312a2 0x32d601580290525) (w 0x86a65bc3150715 0x39c3594cb9837a 0x324c101850e9977 0x32fe076828e997b)) (q (w 0x328a660c1bf0519 0x330e14782930372 0x331638f81eb0e35 0xa7421680c91355) (w 0x331e0798b7e9357 0x3282664c24f04fd 0x1b52665c2a5055e 0x3c45c84ccd8b76))))) (q (q (q (q (w 0x3bc35a4b91880e 0x14c44ac4ccf81d2 0x1c34049598a66 0x33464288011001a) (w 0x334e00880070321 0xaac1538ca117b5 0x14f429c886099ab 0x336609686ea99af)) (q (w 0x336e06980c50d89 0x196a66ec12d106d 0x337e0068011000e 0x3400880070e8d) (w 0x338e09686d699c3 0x31c3d34ce58dbe 0x1e2a673c6bb0e0a 0x336e66d86b9018e))) (q (q (w 0x33a60a781530d45 0x3382675c00d0029 0x1c3184ce1907e 0x33b6426800d0022) (w 0x1c7a5ebc01117ad 0x32cc2314cef825a 0x21fa678c3df13f2 0x1c5219fc335067e)) (q (w 0x134c051819306b2 0x1d54654887f0aee 0xcfc1838acf0802 0x27e44ce8cf113d2) (w 0xa0219fc3df08c6 0x38c5b2471581a6 0x2d9420f49e9851a 0x144c2d984649953)))) (q (q (q (w 0x3002679c35d0086 0xff44794c0183d2 0x51c014814487fb 0x143c2a98cbc99eb) (w 0x33e6658829299ef 0x33ee1328bc1051d 0x3da5e0cb651781 0x2c00182b5054a)) (q (w 0x33f6096882c856b 0x1f4267fc055100d 0x203a111c9db0446 0x9a24edc53f0a72) (w 0x54438c4d018016 0xbe45324d038d96 0x15da682c2ef05da 0x28c20f4d0784c6))) (q (q (w 0x18c6554d09814e 0x281e0d28a069957 0x206c41486d312ed 0x16e44154d0b8d8a) (w 0x305434f4d0d904a 0x5340ac81610e1e 0x34465a787a69a1f 0x512689c52f1a19)) (q (w 0x16f44154ae595ca 0x345e2db882a9a2b 0x2f6c3b981f30899 0x98c51a88bd161e) (w 0xe52226c52914aa 0x38c14943958866 0x30fa51ac1c3117b 0x7045544d198ac2))))))) (q (q (q (q (q (q (w 0x346e279845e9553 0x189a68ec25b0591 0x1274217843306ce 0x176a219c545093e) (w 0x63432f873f103a 0x740c4465f9a26 0x2094296865e8313 0x31ea32fc82b0b72)) (q (w 0x2d92689c4dd189e 0x30ec5bf828d005a 0x31ec0eb81db189e 0x347e47d81bf09ca) (w 0x15043ef8d17118a 0x12742bd8aa4918b 0x145c2a185450b32 0x195430f88b30a2f))) (q (q (w 0x206c68782d50c46 0x1d5a2a1c82b0b76 0x16661838827049a 0xc6c387812d1031) (w 0xe9434f8067148e 0x14c4401854d0726 0x2e7c2cc827c9033 0x137426d81ad0626)) (q (w 0x207c374881909ce 0x177c30e891b0fbe 0x208c68782d50c42 0x14bc41085311006) (w 0x14c44018a511a22 0x150c41185bb1036 0x20a4496852d1056 0x1f0c462878b1a2e)))) (q (q (q (w 0x9844704543912a 0x198c1b384bc8b33 0xd9e2a28433093a 0x2dfa219c1f10c01) (w 0x12f616a829713d2 0x342c1b386590c4a 0x1f7c40e87dd0a8a 0x10cc40d8d0f1052)) (q (w 0x200c2978821037e 0xa521b3c8230a62 0xc84126819501b2 0x139c2ca89690ace) (w 0x197c2a68d0b093e 0x206c6878829037e 0x188c32a86210bbe 0x25ac285838c8a8b))) (q (q (w 0xe4c1d2869f00ce 0x342c2a284bc8c03 0x343c21983670c02 0x20ac2dd85b71036) (w 0x200c25881bf104e 0x1f7c29785311042 0xd9e3b588230cd2 0x12f624f85950a99)) (q (w 0x12f41ce83a10c51 0x159c00e80990afa 0x33245cf85170ad2 0x1cfc40e87dd049e) (w 0x206c334891b0cbe 0x34442db88290b76 0x188c45985df0caa 0x343c16a861f0c42))))) (q (q (q (q (w 0x16ec2db881b125a 0x208425888271056 0x1e2c3b588230a5e 0x763e1854306ce) (w 0x7204cc0670635 0x1844c7401d8a66 0x76296801c86cf 0x6fc5bf84331919)) (q (w 0x1dac401839d946a 0x14bc29985311042 0x24b414f86c50fbe 0x1dac68782d5052e) (w 0x7430e87c30a66 0x16dc41485bb1036 0xe8602d8b02803b 0x14b4411801d1055))) (q (q (w 0x12f626c8aac803b 0x15a4217812d07a1 0x184432a85d311a2 0xf465cf824f0c2a) (w 0xf44413825f15c1 0x197c3748a470e1e 0x206c048876b00ce 0x18f441584bd0b76)) (q (w 0x24143d387410bb6 0x7c40f2878b125a 0x6fc0e081b503de 0x19c10c8217035a) (w 0x152c29888211006 0x87439f881d0a5e 0x89434f82210ed6 0x20a441187c3003a)))) (q (q (q (w 0x7c410b401d9a2e 0x72217c9bf07a3 0x1b410b401d8a5a 0x2fca28bc1f1097b) (w 0x345400e45439756 0x1516039844e803b 0x153603981bd0431 0x29f22b3c3590ee5)) (q (w 0xd641c6457d86ae 0x7600e8d0c8b2b 0x12c42edc1b51881 0x18061a685128bbf) (w 0x18862bc875707cd 0x173231ec04b0431 0x2b4098465f819e 0x22245ce838c8cc7))) (q (q (w 0x1b164df8b668d3f 0x1cfe2ec81290b99 0x1c3a065c0cb0cbd 0x2fac147465f99b6) (w 0x1e2e2588bf28ed7 0x200e0ff82030a25 0x2d921dec3bd0781 0x2dfc1468c3b185e)) (q (w 0x76c54d43c1837e 0x20761328b269033 0x3162414c1b3187d 0xcf408f48958546) (w 0xf2c4c08860918b 0x27a614d86dc925b 0x2702129c60b04a5 0x1cc10c460b843e)))))) (q (q (q (q (q (w 0xb8417284109383 0x291e10c8112946b 0x87402581ad0412 0x62c04d82528413) (w 0x62e0398c288137 0x259c38e81eb11a5 0x234e29c887084a7 0x21c2292c5250a25)) (q (w 0x14ec29b88690962 0x25bc0f5896c9537 0x25b64938bcc83d7 0x17524b7c1ef1959) (w 0x1cc10d4aa5835a 0x2e762968834964f 0x30a629b852d1021 0x1aaa01fc343007d))) (q (q (w 0x301e603869d072e 0x310629f853d1019 0x85a646c4f709c5 0x342e0f08cad8456) (w 0x1ae262dcc5b0e05 0x1af235cc9b1130e 0x1aca4c3c9b113c2 0x26c62038cdb0192)) (q (w 0x31c4f0c055027d 0x343e29f88169a1b 0x344611881b30431 0x334e0d5800d19a5) (w 0x2cda300c5210c01 0x6c259bc50d05d6 0x146c38d4d158c66 0x345e29985390e3a)))) (q (q (q (w 0x2f5a690c92314b1 0x14cc4084bd790ae 0xd742894d238a7e 0x349e0c7828c9a4b) (w 0x34a641d812d0f75 0x269a695c12d0d29 0x1b7a696c0cd01aa 0x4b441d4d2f99b2)) (q (w 0x1f1409687069a63 0x34d609686a09a67 0x1a2a69bccc50e31 0x1cb41684d39843e) (w 0x6e461f47ad8f5a 0x33f667e87aa9a77 0x165a69ec5b9102d 0x1f1269fc4bf0976))) (q (q (w 0x34cc3cf4d41825a 0xbbc17484da9a87 0x351e48e87149a8b 0xb5211fc23f0115) (w 0x184a6a3c1591a8e 0x122309c5f10416 0x70c5f84d4986b6 0x2fc601b80e300c2)) (q (w 0x24426a5cca30591 0x446754d4d8cc6 0x9cc3a54ceb800e 0x2234258866684e7) (w 0x3546096872e9a9f 0x349a6a9cac70265 0x15440b4d278326 0x214c3a982d09aab))))) (q (q (q (q (w 0x4b43d64d578582 0x356e0b0868a9ab3 0x16726aec0d90c59 0x1be26afc29b084e) (w 0xa6c40a49e993d2 0x2d40984d618f12 0x1c00886569ac7 0xf3c2b44d65801a)) (q (w 0xf40434d67849e 0x4be09785d69ad3 0x175e1838521166d 0x334a59bc12d0f3d) (w 0x16e44354d6b83fe 0x443104d6d90e2 0x42c0984d6f8e96 0x35ce0ab868a9ae3))) (q (q (w 0x18826bac02f023d 0x35cc36b4d778e96 0xbac1ae81989ae7 0x35ee69887229af3) (w 0x57c3e84d7d8f76 0x54c35e4d7f8d9e 0x57c3594d8182b2 0x32846bb4d8382b2)) (q (w 0x1c3a14d778022 0x1ac26c2c011001a 0x35926c3c6d702a6 0xe5c4584d6590aa) (w 0x1b0c21a88149b13 0x34d669a86949b17 0x36363da812d1069 0x1f12417c82f1b09)))) (q (q (q (w 0x1a946754d85966e 0x29cc1008ad88d4b 0x1b5421a887c99d7 0x3646635849e9b1f) (w 0x20aa65bc361196d 0x35926c9c6d50852 0x36426cac23b048a 0x5743594d919b1e)) (q (w 0x54c3444d9782ae 0x2ea6cbcd970d1a 0x366609881370806 0x5f60be823b05b9) (w 0x160a6cdc5c7127d 0x16f46cd45838e96 0x20cc09687b29b37 0x1136258844c9b3b))) (q (q (w 0x1194234857114cd 0x368629e88689b3f 0x33526d1c1391a5d 0x34d266ac2a10e96) (w 0x10826d2c13f009e 0x4e437d4da78a0a 0x36ae09d86fa9b53 0x11526d6c0611511)) (q (w 0x3d40ca4daf8602 0xe643564db181da 0x2e846d34db39026 0xd6c4754da7863a) (w 0x36d633a838e91d7 0x2abc58685671229 0x2ccc28286870cea 0x31ec264831d1742)))))))))) (q (q (q (q (w 0x369e2648da68acf 0x136a69dc1a11a75 0x81c4464db78986 0x36ee18e84209b73) (w 0x20c26dec1f30a29 0x1c6524dbf825a 0x1152652c00d0356 0x115620f84230666)) (q (w 0x25ee1ef897b19e1 0x27ac30cc2eb0c31 0xd141834dc1863a 0x37160bc82dc9b87) (w 0xb726e3c2070ccd 0x18641c84dc98482 0x28de06c8a368c33 0x13726e5c12d0d8d))) (q (q (w 0x284a6e6c1b903ae 0x20925decaef177a 0x301a6e7c6cf0852 0x2c0a6e8c393071e) (w 0x3bc0a04dd380d6 0x307c07981489bab 0x375e29886e6983f 0x52a6ecc06b1635)) (q (w 0x66c66a4ddb80e2 0x12e415382ab1a0a 0x322603a8c888557 0x2e42111c2070445) (w 0x37c6674b9181c2 0xcfe261833e999f 0x26c266ac1631291 0x9046ca49b184f6)))) (q (w 0x2ec60078bb09b2b 0x2f026eec1651349 0x26745984bc1800a 0x377e25885729663) (w 0x5d8c0131761 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733922307694649350),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(14,1753174),(15,846849518089030855946956030024),(31,1049431081818857606),(32,109412682498185),(75,1282437145588709876344517400990511179273355296),(76,8670956117324985655441),(77,513446645296685062),(101,14351864157160289329175),(125,963870386419859607),(127,8707921672962785788108),(137,1425454),(151,14942272563558670942214),(160,720663361621205127),(186,123708011438230),(190,869295894763380881),(195,80273610948643),(196,1324114368627269655),(197,1040445325188653191),(198,194620672491619),(199,873790146729820294),(200,873792345753075846),(201,873796743799586950),(202,124804368777350),(203,26911473698),(204,873791246241448070),(205,873793445264703622),(206,873797843311214726),(213,107214464712872),(216,12027736546106405347334),(226,819750800968704134),(227,599232499111764944048062873734),(228,1035927981128999046),(229,1035927981531652230),(231,1053944579802652841),(245,133604488495134),(250,837765199746654346),(251,1053944579064430763),(252,1053937981860438154),(253,1053944578930204810),(254,1053944579064422538),(260,3288653839),(273,1080969473349263407),(275,4132521059414798778384),(287,8892267487368991350926),(291,1080969475564880016),(292,995415927058309184),(296,1121523315976560841),(297,133606770196510),(308,837769598330101906),(309,1089971177462849682),(310,1089973376486105234),(313,1103507265045233832),(341,623995229164649726269585440902),(346,9187311814154826997899),(360,6711361570),(369,8670987639222433071242),(376,1094481374629412998),(377,34760233285634986286137366),(390,1135033563759697991),(391,118211795427475),(397,1058466322915647630),(402,963883583378350214),(403,1035941177416278150),(404,64685206127272410331078795),(415,133606300934359),(420,68917073721256414755258518),(425,9335147001365508194443),(431,981897982156300426),(432,1053962173263995018),(433,1139545412208287850),(435,1040445877024596103),(438,1135037413930393772),(442,8412683683694915035271),(450,131956831944768),(458,12987052816778052313120),(461,8265069165717538734161),(462,581901641568037320048244023449),(464,1058460275534078091),(467,10671472673),(478,8892357580805304238225),(480,8523269561548874842287),(482,8265100726655300206736),(485,16108011627),(488,1058442681200525451),(499,981902380739747986),(500,1089988771796639890),(501,1089990970819895442),(502,1089990970954113170),(510,1135043461982658745),(511,14564114486),(521,68917073748282960992985282),(526,68916704763853643288092819),(535,1058470169058599051),(536,1013423729169260689),(537,1058459723630952587),(545,9187568539678377894089),(548,8412728726838417309849),(550,76171477315286115515064503),(551,8633913992245169733770),(552,1117015867454570648),(553,299615645461891771489036132384),(554,74961665925842512922214550),(555,26599578080260235488075790),(559,1044962122311000233),(572,9335079443522806939842),(573,8412710713539151020189),(574,139103993290957),(584,9298167940976341516444),(599,1058442130840871051),(601,68613440138143526198296711),(602,16242229475),(603,16242262243),(604,125903880405126),(606,932341891634380939),(618,75264229494205337832972438),(629,12618090910408166268950),(630,4132543606553617956898),(636,1117024664621465800),(637,1117024664621465768),(638,1080992019110232232),(639,1117020816129196200),(640,1117024664621220008),(642,74962256293719262833090758),(651,1058459723698135179),(652,15436726385),(655,1085496717980573866),(658,1058458625931321514),(659,1135039063399416012),(660,76171477315281164759933111),(661,1135039063399170220),(673,8523413693231168536719),(674,70729798237268071574225031),(676,931027628072796158036596424736),(678,932345739992227975),(689,93696068076206599713513494),(690,1040450275608486035),(691,5030636817228700979763500968902807),(702,1058466322915647623),(703,34760011924705551143452694),(704,112443752355270242096283730),(705,626472924476817994559859818664),(708,131951998918686),(711,1117027414004367540),(712,1135043461982617780),(714,986402681496125579),(716,1058448729051619475),(719,12987016787981636935697),(725,131957033476281),(727,4464634531228745654297),(742,1751936541212688390),(743,8486466158039661658246),(744,1769950939722170374),(745,3416435),(746,1058448728514674830),(747,626468692683038006252437831874),(748,26039058466),(749,1121523315976298665),(750,3449143),(751,9187573052624927580329),(752,3514655),(753,3547423),(754,8670739917045080899614),(756,3514649),(757,3547417),(758,120960977592459),(761,2810177),(762,11806425149669892284448),(763,19797934114),(764,3187043),(765,8670902062582974505095),(766,3187015),(767,131956832157786),(768,1139539912234213546),(769,3186983),(770,1058442681200779430),(771,1819510327638024198),(772,972895730972352647),(773,96718529974000387191210001),(774,123705729720462),(775,2892087),(777,10588683330128273858582),(779,3547447),(780,8412692695292820635790),(781,80273610948675),(784,8966135553199758000274),(786,3547457),(787,14942313105852063088706),(788,247613398103517356855681761286),(789,80273610948709),(790,711649014735487006),(791,8744783628215627874498),(792,1035908187906162790),(795,1139539913509396685),(796,3383631),(797,1008893184392781883),(798,96768768655375),(799,990909026748571801),(801,284755528881373903497283764246),(802,3514711),(804,68916704736828746720600217),(805,3416411),(806,3514715),(807,1089951383434608754),(810,3514721),(811,1080944184179867760),(813,85771705991302),(815,7896026205551489368087),(816,12618090910408166268998),(817,87971467567251),(818,1116972981198831736),(819,16108044462),(820,3383667),(821,977373487780929670),(824,12618009843415447429145),(826,1117024664621293736),(828,1040440377856114857),(829,3449175),(830,136355549855864),(832,1053922586415644778),(833,15705358563),(834,106113543676046),(835,74962256293719262832951494),(839,1085496717980852429),(840,1117015863091470423),(841,936862535235526815),(847,72543814313632103021019278),(850,810742502202146832),(858,684627416971264024),(860,1116992773347090489),(866,581900735574761486513669161099),(873,1117015867252736089),(876,16711401502),(895,120960977641619),(896,6752183951195412414550),(906,11437373169657520111647),(914,36574286124867380446691360),(915,8929206035155875651785),(917,819735405792378934),(919,837749804301860922),(921,864771402066083904),(923,69823509818040105039192202),(924,837771247530205330),(926,927821796849270862),(927,3689646084755191750662),(928,963869287847886934),(929,981864992377716826),(931,1008886590141939808),(932,824256598411174023),(933,1026919683100868776),(934,1035943925054292115),(935,72544072541028087282376878),(936,72846525446946367144100034),(938,133605831188693),(939,133605831123122),(940,990878239953158289),(942,138550546104488),(943,12654903332112488210463),(944,972895731106570441),(947,8966104026902922125513),(948,824246703410585742),(949,76171477315281164491440278),(950,1117024664621359281),(951,614091710584585833374241325254),(952,9150688574425945243852),(953,116009685147786),(954,118208171458695),(955,972895730904776839),(956,1544801199621603384),(958,16174727222),(965,73450914551752541345202310),(982,1523770),(983,837768498281513018),(1013,8634058125577939419334),(1025,129206173704365),(1036,1040455771153162409),(1038,1094498968963309715),(1044,73146875104243433854066857),(1047,981883686357368922),(1063,68916594069877852527411339),(1087,1094495120471548102),(1088,126453434687504),(1089,1026942225639678146),(1090,1008893187613794337),(1091,113813010628689),(1092,113813011112078),(1093,131956832206944),(1094,16108011694),(1095,3383583),(1096,131956831895610),(1097,139103657476154),(1098,65288746582760457151651976),(1099,9150621011627119288416),(1100,9150621011629736509529),(1101,9150593972441799458873),(1102,9150666047626010296409),(1103,1116994970223075359),(1104,1117012566838853752),(1105,6420237140058287759494),(1106,12215115830),(1107,1058459725644292241),(1108,1589806406348177440),(1109,19647110820264355939139598),(1110,113810125013131),(1111,9150666050929377345625),(1112,1292586425275514912),(1113,3449209),(1114,36573843362462369216593952),(1115,1044962120431952007),(1116,1094503917638443206),(1117,1062978718232862859),(1118,828762947891437703),(1119,15839617219),(1120,8855473062466563088465),(1121,8412692696941886718105),(1122,65289705903524282327285908),(1123,1544752266454679566),(1124,131953609793590),(1125,36573843403007411857326112),(1126,36574286124865180886564896),(1127,8965991420966902775942),(1128,12986944725439260139551),(1129,16913350703),(1130,1013423728900579470),(1131,1094503914618151051),(1132,1080983769819889776),(1133,131951999377438),(1134,3088695),(1135,70730204160228680669446282),(1136,129205167079599),(1137,1040449725516931207),(1138,16308986003),(1139,8412670175645416308881),(1140,1094495670428688586),(1141,1058459725174284427),(1142,118209782210702),(1143,71032730812578762820239498),(1144,11437526296992653131814),(1145,1135043461982617785),(1146,118211527385238),(1147,10551974489564368805902),(1148,1058460275534569670),(1149,1044962122311065775),(1150,559606930624056423382736355374),(1151,118208238706841),(1152,936862535503962251),(1153,113811198836895),(1154,963850593868234838),(1155,67707963330591315329187984),(1156,9297875165764312416302),(1157,1085494518957613254),(1158,2892097),(1159,1139534411521564820),(1160,138548264124550),(1161,68917073748282960456048834),(1162,1040449725382910154),(1163,76473081513328474905501895),(1164,8412728724089973891266),(1165,3383607),(1166,2629943),(1167,19647073926779507122053142),(1168,2810167),(1169,2810143),(1170,128106460790951),(1171,3383639),(1172,1022417731398590602),(1173,16926990841650492131688462),(1174,16108044518),(1175,1040432131183337622),(1176,76472970792326687528386754),(1177,9150593984536427307062),(1178,2892119),(1179,113810192195723),(1180,15100985398),(1181,932341891634380959),(1182,14315123807345938333762),(1183,16913399855),(1184,131955221053470),(1185,12550791341),(1186,1860035030454681622),(1187,96218006151307),(1188,87971601784979),(1189,986407080079573139),(1190,8929233021562488823895),(1191,96217938968715),(1192,14430003350),(1193,1062978718233223343),(1194,113811198828694),(1195,1094504467595583658),(1196,716155913233113112),(1197,76171292834334579537576138),(1198,1094503917571162290),(1199,1085494517078286505),(1200,62871780463815627174445190),(1201,1035945575462789254),(1202,16108011715),(1203,131957100101662),(1204,1044962120432017583),(1205,1040432130981970062),(1206,15237406969485557424159),(1207,8670811983992216232071),(1208,113262583988288),(1209,15503745190),(1210,12550791307),(1211,299610809205174961963494801433),(1212,126458200178774),(1213,133605361377430),(1214,8670987641972487217325),(1215,100616656593031),(1216,16108044391),(1217,842274297670213779),(1218,72543814295617704243101838),(1219,1116998270905163831),(1220,128657894260832),(1221,1135039063399211180),(1222,1080987070167130256),(1223,1040445877024571527),(1224,11806208971939372072977),(1225,87421711753366),(1226,118208171581593),(1227,12550856851),(1228,3039543),(1229,968387732895285383),(1230,1794243),(1231,1040428282691272873),(1232,1080992019110232231),(1233,12550873269),(1234,87971601719435),(1235,450396248902615046),(1236,936862532081139847),(1237,4464580488031405129753),(1238,69823878752919380542677186),(1239,12550594707),(1240,711652309847171095),(1241,932356186829086859),(1242,8892357580805304344770),(1243,14161502355),(1244,10671472663),(1245,932333094467453063),(1246,1058466322848465038),(1247,129207784038539),(1248,932341891634348167),(1249,1139543212648317098),(1250,7084261359569871495198),(1251,13651108582383788974135),(1252,100616052662425),(1253,71032915212461105579409543),(1254,139102919475357),(1255,96218677321870),(1256,113810661957767),(1257,1085481323139809415),(1258,932332543839166510),(1259,129207314825423),(1260,1080959577744744497),(1261,15705161775),(1262,15101067328),(1263,1013423728900710542),(1264,10551893420373096783894),(1265,1040449725315334227),(1266,1013428127551529110),(1267,9150688548034176155800),(1268,1116992773615525945),(1269,1040449725315760270),(1270,129207717552333),(1271,968388282986668167),(1272,118211594215559),(1273,8412710712439907877058),(1274,936862535503962271),(1275,968388282987135177),(1276,14698561741),(1277,8855301946026721869968),(1278,1013428127954157718),(1279,11208482951),(1280,8412728726839155589314),(1281,968389382498336903),(1282,8523422703179806687382),(1283,1116998273120706712),(1284,1026942225236975816),(1285,8412728729038447247554),(1286,13872496542762007986201),(1287,133605428519127),(1288,9003105606939157643476),(1289,129207314825355),(1290,932356186829086879),(1291,1085491219147604166),(1292,8486326530506415587462),(1293,100616052662419),(1294,118208238706823),(1295,123705729622155),(1296,977398780709625990),(1297,12987016787981636993041),(1298,932333094467453067),(1299,16308986039),(1300,129207382008013),(1301,1094475876803010707),(1302,133605831172309),(1303,15772115083),(1304,123705729687699),(1305,1058466322915647686),(1306,188022327369750),(1307,828762948898070675),(1308,127007620407462),(1309,13651581526867331268658),(1310,1544788004408262688),(1311,29319698144468883111936022),(1312,16174530590),(1313,299615645461932312132019552281),(1314,15033368672),(1315,96768164479022),(1316,564565645462391544464620978314),(1317,1040449725517127830),(1318,9335146991469098057834),(1319,900821639964467334),(1320,1139539913509298381),(1321,716156463458951310),(1322,1099011914909311159),(1323,113810192195729),(1324,10551929453568162258958),(1325,76472970792329437045653698),(1326,614085967264501865862003212471),(1327,26599578134303431016497166),(1328,133605428519125),(1329,1085494518957400233),(1330,9298276039463033012434),(1331,9298240006267967611082),(1332,73450914556265487358607560),(1333,68916852369334729495330955),(1334,1013428126947156118),(1335,8412728729037172129949),(1336,932356186828955787),(1337,1094503917571096746),(1338,10671538209),(1339,73450914385104509913620614),(1340,557137701925110516157045162118),(1341,118761685926023),(1342,114363102478471),(1343,932356186828890247),(1344,968389382498762887),(1345,1085481323207401670),(1346,69521204589670402503540930),(1347,819750800968704143),(1348,8412683685340961161351),(1349,1040445326933483655),(1350,76472970792327787375558850),(1351,35365286531782856464203842),(1352,824256049930616982),(1353,29319845722928921511723030),(1354,950360688727310483),(1355,896316943107408007),(1356,15906595021),(1357,138554774413391),(1358,1121523315976364201),(1359,1121529913046130869),(1360,11437373169657520209951),(1361,594278926414552331282430550159),(1362,1058448728514478119),(1363,70126220951341723301773506),(1364,1040455772629491847),(1365,139098824499230),(1366,8670992145571644792974),(1367,1040450275608510671),(1368,896316943107276935),(1369,11806208971389683367961),(1370,7969961822627082592394),(1371,9298240006267967594703),(1372,873790146729861258),(1373,36573216146123571549315086),(1374,129207382008015),(1375,571996609764109550677930729494),(1376,118211594018951),(1377,16175071328),(1378,972895731106177177),(1379,9335079443521531822237),(1380,1666456664415027250),(1381,8929206035155875692742),(1382,8966203116541158547657),(1383,1026942225639629000),(1384,126456051933238),(1385,1085485721589465289),(1386,981904030141407378),(1387,623996742166823858302160109778),(1388,1094504467595583690),(1389,10738704477),(1390,1139544311555875029),(1391,1044962121573015718),(1392,1139544311555596466),(1393,1139544311555612853),(1394,106665178562719),(1395,1085496717980950733),(1396,9335079442422691332290),(1397,1094493471136465043),(1398,139102919065757),(1399,129207382007947),(1400,1117027414004367539),(1401,12550856885),(1402,720663361822531719),(1403,127008761258150),(1404,1139544311555924178),(1405,601710194387062244390360170690),(1406,1040450275608019079),(1407,972895730502123655),(1408,1139544311555645621),(1409,1058460275534053515),(1410,7748434238013615292563),(1411,1094503367748239538),(1412,15772115117),(1413,1089990971021205705),(1414,8929264583050610270409),(1415,1094477526137757862),(1416,972895730300870791),(1417,8560329705972183711912),(1418,8929061901822569136274),(1419,8929264565456209174663),(1420,932325396946477102),(1421,8523422700980246069390),(1422,58639691477383589835980938),(1423,9187505488733838868674),(1424,133605831155925),(1425,3579060207452397232153),(1426,14765236257),(1427,932341341542989959),(1428,1026941125591122120),(1429,120410080764051),(1430,113810125070481),(1431,129207851638971),(1432,1026941125121343645),(1433,1044962122311327951),(1434,1058466323519676623),(1435,864793389143949343),(1436,1094493471136735379),(1437,936862535503929483),(1438,1058470171206344843),(1439,1040445877025063113),(1440,1121529913046376658),(1441,13825916982),(1442,792729752825897095),(1443,133605361270931),(1444,8412701701392093954205),(1445,133603213525139),(1446,129207314800733),(1447,15772115119),(1448,1040455772629557383),(1449,1044962121035997319),(1450,1089990971155439762),(1451,123160135164000),(1452,8486322025257252274310),(1453,8892398111550401233038),(1454,1094503917571219669),(1455,71032878224384719387189382),(1456,73148055835491134084399250),(1457,67707778714526292569571424),(1458,873796744135131270),(1459,8412701699742960730254),(1460,8966135548799832473746),(1461,1008923428546551952),(1462,70730204160225930347012234),(1463,8412683685342639022215),(1464,118208238706835),(1465,8486470663288824971407),(1466,8486470663288824971398),(1467,69521315270132641979064454),(1468,1094498968963571890),(1469,73450582456316567458594962),(1470,118209245339783),(1471,1040432681274695830),(1472,7158124910807975280774),(1473,113812541137055),(1474,596754805312387332284288794768),(1475,7933036814229268979851),(1476,8523413684433464967302),(1477,8043465016613079097377),(1478,968391031765778567),(1479,1040450824424702118),(1480,968361341193633816),(1481,1040455773166624934),(1482,69823878766432928203858114),(1483,69823804979453883109982342),(1484,1058470171944542378),(1485,279794095952418218034696757270),(1486,131956025942106),(1487,11437499272096421175334),(1488,125908511481958),(1489,1044962121573064870),(1490,80273610948720),(1491,128107534688406),(1492,12550529163),(1493,127008760782983),(1494,1040450275608436886),(1495,139102919409821),(1496,107214665932886),(1497,8080637785668266156178),(1498,8412701699742423433355),(1499,1089991520709853330),(1500,963870386017198219),(1501,7158165463547197513866),(1502,8929282597998740783243),(1503,8486511180284925698087),(1504,9003105589342474756234),(1505,8117522254519789093010),(1506,1121528813870399654),(1507,15101280346),(1508,1040445877024710791),(1509,129207784546474),(1510,12617969311018801094687),(1511,1008911880251637793),(1512,26296202859679909463449614),(1513,1121530461661241528),(1514,7600923336362504347663),(1515,1089970077414260850),(1516,564559297937638673671957897362),(1517,9298276039463032750258),(1518,788217906391597191),(1519,788217906391621767),(1520,8412526042313250930856),(1521,873801141846098054),(1522,12550774923),(1523,810742502202261534),(1524,864790096045736000),(1525,9298276039463032791218),(1526,7084337941660231131200),(1527,7158151948349799022735),(1528,8523328107792261324935),(1529,8523413693231168536710),(1530,1094503917571063974),(1531,1094503917638443174),(1532,101716571013289),(1533,87421443252359),(1534,995415378779332754),(1535,6862977020473640075402),(1536,1139539913509134509),(1537,1139539913509036205),(1538,96217938968711),(1539,1080977169931051089),(1540,1116978479696191577),(1541,15101018170),(1542,16711680064),(1543,12953534522),(1544,1013422626838913172),(1545,73450730012249808406995078),(1546,96218006151313),(1547,788217355763310608),(1548,4746529559774594979481672800354320),(1549,968374537145409671),(1550,68916704768357243050016915),(1551,7932924198398517723281),(1552,138551418429599),(1553,99516541018265),(1554,1058470170803527855),(1555,12953305118),(1556,16107815019),(1557,1040455770549117063),(1558,8412728724089973784721),(1559,96768768532615),(1560,1085496717980590253),(1561,70729023428980979902275750),(1562,65289410570967669760229521),(1563,65289410719586457463455889),(1564,16308986037),(1565,96768768655499),(1566,1094503917571219657),(1567,8929061902373466046630),(1568,15436726319),(1569,65894353330339971014918343),(1570,614090803558139179633424580776),(1571,5030631863957386563715866889134251),(1572,16913276992),(1573,941344690761965702),(1574,1058472916629209118),(1575,128104850071694),(1576,532372856252041408883350126726),(1577,38884584370724171464149310769110007942),(1578,873801143792361606),(1579,1058460825156141226),(1580,65288783476248604570755208),(1581,7600878300365559554063),(1582,1139532216457936950),(1583,990891434562527385),(1584,73146875099735434166681735),(1585,8670983144970063831185),(1586,139103322202314),(1587,1044962118284271751),(1588,8670996655768946098318),(1589,1135020365459497041),(1590,68613661539609205741576364),(1591,4929100957977402469016370397888576),(1592,16174809152),(1593,4543735146792637886306870249127958),(1594,69521204589668203077222534),(1595,1094475325906346131),(1596,69521130766643865874161798),(1597,9150666051479267508390),(1598,1040432130981437511),(1599,1135043460975173737),(1600,932345739924988051),(1601,968374536943952011),(1602,58639654547857848767987850),(1603,932345739924988042),(1604,932341339932188702),(1605,936862533691826311),(1606,1121523314097201318),(1607,828762948898177171),(1608,10604183582),(1609,9298240006267967209642),(1610,4624869764775942602002249773301894),(1611,1116991675178483832),(1612,8671005660219421343883),(1613,846818694760842776950768074774),(1614,68917073748281861346967709),(1615,76171182126831493394571434),(1616,124806650757288),(1617,8412557571359201657000),(1618,1026919682631073959),(1619,1099011914909573335),(1620,65289927305004256930644102),(1621,1085463728873529489),(1622,788225053955334286),(1623,896317493198766215),(1624,68915671629080378624761991),(1625,8412710711340798935190),(1626,101167351849095),(1627,4746623651983399795855580090941575),(1628,824254950485901447),(1629,7932924197298468274200),(1630,9298240006267967250602),(1631,968375087236792467),(1632,1040432681274720431),(1633,69823878640316744065187990),(1634,1040418382992457758),(1635,8523364137141049614495),(1636,11437499272096421175318),(1637,1121521114201645228),(1638,15100739608),(1639,824246153117777944),(1640,1053941280395296874),(1641,1026919682631098536),(1642,87421711753363),(1643,15705358383),(1644,119857236893727),(1645,963870386016215063),(1646,1089990964241981471),(1647,1026919682631073948),(1648,1008905284121591904),(1649,86871888322619),(1650,102265185861723),(1651,7896044219949998620695),(1652,1008885483583037465),(1653,1094503917571096749),(1654,1035926881885814886),(1655,1089957978893410363),(1656,1094500068475199638),(1657,1139539913039011979),(1658,10738720903),(1659,1135036313881682090),(1660,68915671629080378624622727),(1661,1099011912090706067),(1662,1008926175781453855),(1663,8265069139324829949967),(1664,837769598330101899),(1665,8486213926217247629345),(1666,138555110088899),(1667,1099011913835569335),(1668,118761685672083),(1669,842269349196734606),(1670,86441406191725022686732313),(1671,16913121327),(1672,824254950418817166),(1673,74962256293718159898493070),(1674,14462706763836066160646),(1675,1139541008456212510),(1676,6863017558368784269427),(1677,1085494518957334697),(1678,12550840467),(1679,74962256293718161173700783),(1680,12654858277971051143182),(1681,16107814959),(1682,1062978719373934731),(1683,7158165463545855164550),(1684,138553096355871),(1685,837748701635272720),(1686,3689740664197066539031),(1687,119859250954271),(1688,138553095315487),(1689,981890282486759483),(1690,981886983012081680),(1691,711631420401696798),(1692,702640711069474863),(1693,8929264565456276480169),(1694,16174923854),(1695,206716307021912),(1696,981890276178485279),(1697,981890284366577728),(1698,15571148995),(1699,240186664156269352916145717279),(1700,1058459723295211659),(1701,1026923531660001448),(1702,9297879675411924861062),(1703,133606770761902),(1704,6862846396840844943391),(1705,76472970706749495696400532),(1706,1135020358949396495),(1707,16107659376),(1708,12482994207),(1709,702640713217089569),(1710,55314186107630342338822174),(1711,113643491624268673533354039),(1712,9150512902143969075257),(1713,117108727062681),(1714,1080962878159519856),(1715,111829881506892948957519927),(1716,7674750846159474008206),(1717,1026919682966642856),(1718,15704391786),(1719,601707776203323071159241900200),(1720,833253902531109015),(1721,711654512695975969),(1722,65288156192370657376403591),(1723,73450656238788712510881960),(1724,8670956114573656211590),(1725,138553096126523),(1726,138553096355998),(1727,8855301930079440609313),(1728,864774697848676383),(1729,711652310518341665),(1730,981890284365807647),(1731,711654513232846881),(1732,10588940058399395668000),(1733,9150512885652569923662),(1734,1080983769819512863),(1735,1135043455740551257),(1736,871585959134056320822714048544),(1737,1135024764042879065),(1738,869293696008462448),(1739,711652313672720417),(1740,810735904394248338),(1741,1581103),(1742,1053962172055240735),(1743,76171292834334578732253363),(1744,16913317935),(1745,990911777272397855),(1746,708167595791243854139286085654),(1747,74962256293718162583183510),(1748,16913236116),(1749,138553230360724),(1750,8412683685340961185927),(1751,9150593986187239162008),(1752,1022435325195247754),(1753,8929151952371149709393),(1754,74962256302714915336290446),(1755,127008962789574),(1756,16108011567),(1757,1040450275608486038),(1758,1058470170803527819),(1759,1035947767908229151),(1760,69823878775441777262977166),(1761,4706083593994918287299230551261320),(1762,869295894964707481),(1763,16108044335),(1764,869295894494970001),(1765,981868285610156056),(1766,1040455771018895529),(1767,8855401009271242760281),(1768,8855328947281171587153),(1769,1058460275534192779),(1770,824246703410520199),(1771,13825704049),(1772,69823878766430176404488331),(1773,113810125013127),(1774,87421711687819),(1775,1099011915513651410)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577967,get4 s2577967 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577967 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf125e0c0131781 0x3a40c843c585fa 0x15c32d4de181de 0x2b040168b609bc7) (w 0x37961008cd296c3 0x52a6f3c1ff03f1 0x37743a34de996e6 0x37b607789ba9bd7)) (q (w 0x1b326f7ca350fb9 0x64a6f8c823085a 0x31fc2ce4df384c2 0x37d651186531166) (w 0x31ea415c4271055 0x14bc4344df7837e 0x109c3d54df990ee 0x14ec40847a78f4e))) (q (q (w 0x1bc26fdc51910c6 0x25cc1e04dfd8a5e 0x14d44344dff837e 0x201a701c8711c03) (w 0x205a702c8410a76 0x14bc6b24e078a76 0x382e6b986ec9c13 0x212a64cc06d1931)) (q (w 0x14b4438482b9056 0x1aa2707c8771c1b 0xbe452e4e11809e 0x366c3bf4a5d85d2) (w 0x384e108838c9b37 0x159a414c1a11051 0x2ccc5c98da703a6 0x369e29b880c8acf)))) (q (q (q (w 0xe42703ce0710d1 0xba400782eb00ee 0x30cc10a4e158012 0x325c2138ce09867) (w 0x12c4de47418e82 0xc242f18831027e 0x167c5918659025a 0x210435388c1018e)) (q (w 0x14bc41086cb0e32 0x37f437a48c19bf6 0x209421388449647 0x1e9c3dc4c9790ea) (w 0x33860d6844e8f4f 0x288a70bc261197d 0x16f46cd4e1982ae 0x386e2de86fa9b37))) (q (q (w 0x297270ec1e119a5 0x37e252ec2f505da 0x85a70fc5bd0b8e 0x6cc61d4e21808e) (w 0x32fe1328cbe9c47 0x1bea712c05907a1 0xb6c2de8e278262 0x28c2608bd904e2)) (q (w 0x347c14683c116fe 0x171c6cd81bf12e6 0x64464942db9c3e 0x1a9c0ae8df48783) (w 0x2f6643b852f0d96 0x85c0f28e0919d9 0x37ec4578bd900ce 0x366c2e385bd125a))))) (q (q (q (q (w 0xaa416b82a1052e 0xa862e482db054e 0x21f24a5c0ed1295 0x389a150c5bd0542) (w 0x16f41328295013a 0x31b40f284b705b2 0x37dc16b81bf042a 0xb6c1538d9b0542)) (q (w 0x1b4c46542d98b8e 0x25a42b884e711c6 0xb414a8d97180e 0x30bc02f806f00e6) (w 0x17242de82d90556 0x86461d82a9052e 0x85463681e5096e 0xa846fb82d7037e))) (q (q (w 0x171c16d82a71b36 0x172442585bd10fa 0xa7c22942a18b7a 0x36046c18706854f) (w 0xaae0ae86968553 0xb5e5f68161182d 0x235c3418af317b5 0x59450d42d984c6)) (q (w 0x9840768a1885b7 0xe34101898a88a7 0xd6c03682170a26 0x14bc31848cb83e2) (w 0x56439148d78cae 0x2bce073870091c7 0x349a471c8e30fad 0xb6468281950a52)))) (q (q (q (w 0x14a60318a5285b3 0x294e14a80a71629 0x2f6615084930b95 0x195a5f6cb831701) (w 0x79c6a54997932e 0xc445464c178596 0xb241308190951b 0x324e0098c6d8596)) (q (w 0x2a4a6a5c0df1ab9 0x11a423283c908d6 0x357615586bc9527 0x366e0a689c9134a) (w 0x4726a9c03d1aa5 0xb8a6fac0ad02ee 0x2b46a94e0986ae 0x18b46a581449aa7))) (q (q (w 0x107c00e4e1f8d6a 0x1bd2713c425084e 0x38ae2328e298902 0x7c41ad806d0091) (w 0x2234024c92d1bf6 0x324e64986309c5b 0x36fa579caf30d69 0x1c6403385cf06ae)) (q (w 0x124c06c80e91182 0x23062978dfb125a 0x37f26dfc52f1b7d 0x36fc1ab84650902) (w 0x37ec46089550e32 0x24b42cc88910a5e 0x189445985489183 0x22d22a4c6590ca6)))))) (q (q (q (q (q (w 0x152424f854b0a8e 0x342452888c28a93 0x32fc14786cb096a 0x3b42a48297053e) (w 0x37ec4b2892d1182 0x152e297884d0f9a 0xf8425a87270bad 0x39c20f8b39061e)) (q (w 0x109421388af003a 0x14bc46b884d0a96 0xa8449689651bf6 0x38b44468bd90926) (w 0x67408182be8a97 0x29745798d270332 0x56436b4727880e 0x56438648af8dc2))) (q (q (w 0x56438c48b58f82 0x57c70f48c18f9a 0x124399815914a3 0x14bc4604a5d829a) (w 0x22341508a5d1436 0x4722a5c54b029a 0x18b2335c1210cd6 0x37ea52ec73302b2)) (q (w 0x12432b80e912aa 0x265a579c54b111a 0x2bcc46c49978a96 0xd5c7154af38a96) (w 0x265c4968dfb15e6 0x2f64446854b0092 0x9d408c82be8093 0x2ce414a80a90366)))) (q (q (q (w 0x3b413283e3197e 0x126024867c8a97 0x1bea4cbc5350f9d 0x58c4e44af38b72) (w 0x36fe66b811297b3 0xfac17e83f318e9 0x387e2dc887a98eb 0x38ae51789751b7d)) (q (w 0x2cea4cbc9970f99 0x16e44384b3b808e 0x38be2dc88689c5b 0x38ac089853d1925) (w 0x145417581929927 0x16662cc81ef059e 0x38c631885350d01 0x1664719c5b91c05))) (q (q (w 0x1246498e2b096a 0x2dd2649ca270b33 0x14f47174b7598ea 0x38ae2dc87ba98eb) (w 0x60c09a4e2f825a 0x38de71980489c6b 0x1b41c68b5b0a21 0x1b32288c1f106b6)) (q (w 0x44a5adc8990a6a 0x1242dc8e399b42 0x24042aa85129c77 0x145e0f8835b0a2e) (w 0x10ba711c2331c45 0x381a217c1f119ee 0x38dc71d85b90a2e 0x4b431645178092))))) (q (q (q (q (w 0x270c5ed4e378e5e 0x6540c8819d0326 0x205c6408d7c9c7b 0x145c71d89110a76) (w 0x1242dc88691926 0x152e2a587268a2f 0x852393c5b91075 0x2eda649c2330366)) (q (w 0x2c5de4e3b8016 0x39c1ae86b4977b 0x252c21a8e2708d2 0x38fe2128427003a) (w 0x39063d8853b0f49 0x244410980a514a5 0x14445b384690a2a 0x217c29d881706ae))) (q (q (w 0x12d44ce8e0310d2 0x2a560538a948a23 0x145c2cc85111c71 0x1d340e345118092) (w 0x1242dc8510838f 0x16661ae8e028a23 0x16643a6ce3d1c61 0x124231846507ca)) (q (w 0x390e28b8511133a 0x28ac2bb840111e5 0xdfc4064e4584ca 0x103c4bc4e478996) (w 0x2fc09f8e470a96 0x23cc1ab828f03d6 0x15ec20086830b2e 0x99472285770af2)))) (q (q (q (w 0x249c45985990e9a 0x196432886530bc6 0x11ac4ce84930936 0x145c23480490542) (w 0x740738b5a83d7 0x109c21a8e3f1c4e 0x7ae28b849303d6 0xc322a5cda710c1)) (q (w 0x249c20483091366 0x74213849b0ca2 0xf941ef845d0e9a 0x11ac71c81eb0792) (w 0x14444ce80491c86 0x7ae02485b90a2e 0x203a288c9b50711 0x145e2a585350a76))) (q (q (w 0x152e38c85350e35 0x165e0b0815f0d11 0x5346cd80df134a 0x1d362dc88e28b33) (w 0x5142cc8a510e65 0x16660a6813d1436 0x7ac2cc874d0091 0x5645f441eb8542)) (q (w 0xe861dc83a08b33 0x2c123a6c9cd0fad 0x1d54246486181b2 0x25e66ad86e091e7) (w 0x1c5e38b81590f95 0x21f2528c3b9071d 0x7ac0248b058b72 0xd5c5948a3296b7))))))) (q (q (q (q (q (q (w 0xb8c19084b49ab7 0x366e0018357137a 0xfa26d3c5bb0e45 0x98c33c4e3f87e6) (w 0x39160de85449c87 0x3872723c1510d85 0x387610c821b03aa 0x145c683eb1405)) (q (w 0x2d860028b609407 0x15c427185ab0521 0x1d45f642919726 0x2fb6022838e971b) (w 0x27940098c1d0691 0x30761fc811e8693 0x392617482eb0711 0x392e17682e90835))) (q (q (w 0xafa726c1690df5 0x64c693829501be 0x393e0ce8199031e 0x14125bbc0ed16ed) (w 0xba434345059b6e 0x65425c8e4f05ea 0x2ad40ca8b928973 0x24622b2c31d0aca)) (q (w 0x206469d4db787a6 0xbac1a58a009ca3 0x38ee1ac8e3a9ca7 0x1e7232fc9b10cbd) (w 0x1ff418349b18536 0x10f621f843d10b6 0x299a72ac43f1c95 0x1d563aa8a651412)))) (q (q (q (w 0x50272bc1690de9 0x56c358414181e2 0x56c3454e598d16 0x2bae0758aea9cb7) (w 0x282a1e0c19b0781 0x26ea72ec4770dde 0x66463d49bb81ba 0x39865e48e5f831e)) (q (w 0x3982731c0310295 0xf02730cbc9032a 0x392c5ca43c1832a 0xc7c588487f90fe) (w 0x2e560f68b589623 0xbbc176801316d1 0x2a142588b689ccb 0x39a605080ba9ccf))) (q (q (w 0x1d72735c9bf028d 0x39b60d481a3034e 0x2f2737cb8305c5 0x2f608f812504ea) (w 0x1e0a632c35718c9 0x3c44884e71930e 0x14c44354e7381d6 0xa42104e759852)) (q (w 0x5543454e77805a 0x39e602886ae8d17 0x365c3648ce90e25 0x22d645a880699d3) (w 0x365e42181590f9d 0x1aa273dc1590f89 0x39ec3884e7d82c2 0x365e6cb871a9cf7))))) (q (q (q (q (w 0x1f1273fc1510d61 0x57c3664b8b9716 0x3c45b24e818f9e 0x3a1614e8abe9d07) (w 0x1232743c1510f7d 0x210a744c2fb05fa 0x56c3514e7d9cfa 0x399a2cbc5970d92)) (q (w 0x15c455846a395d6 0xdac57d850d064e 0x10841fa848d06e6 0xc9e74480f3083e) (w 0x1432558c537102d 0x282424683731536 0x21c419386a307ea 0x171474482c11562))) (q (q (w 0x1f3a193c81710be 0x20b2351c7c10a6e 0xdcc4794a9b9cf6 0x1f32479cafb0962) (w 0x35ea558c7c10a76 0x39d44074327864e 0x13045ed480f9852 0x28c39c4e678352)) (q (w 0x39d629888768e73 0xc9e1938e8b902e 0x1bea60fca1b183d 0xc9e42f8327193a) (w 0x3a3640b853710e1 0xc9c74688f31c0d 0x1c340aa869c864f 0xc641ba4e8f8f82)))) (q (q (q (w 0x68c2618b1286eb 0x3a044214e918982 0x203c2dc83269d03 0x3a5645786ec9d27) (w 0x47a74bc2390431 0x2bea74cc0ad01b6 0x16e46fd4e9b8b66 0xc9e1938e931d36)) (q (w 0x1b8257fc0f515fd 0x16452e4e939cb2 0x165c6ae87c69d37 0x10840178b889abb) (w 0x3a76258831715ee 0x201a74fc53710a1 0x20d2750c8450a62 0xb52402c8050a62))) (q (q (w 0x39542464ea38d72 0x395617b82f91a0a 0x39945d8812d0e15 0x101c16083270fc6) (w 0x1b8473f86d6864f 0x3a9619387ba9cff 0x3a9e3d285370f65 0x1d2a754c53f0225)) (q (w 0x2bf2755c25d03c2 0x25d41784ead985e 0xb2c75582c885e3 0x2d160e08b449d57) (w 0x3232757c16715c9 0x7042724c8d836a 0x343c0894eb18646 0x3ad60f681909d67)))))) (q (q (q (q (q (w 0xdce1b9836b12a5 0x254e7528b4f1d19 0x3a443aa8c9d1d39 0x254c2e28dfb0962) (w 0xb623aac6fb1d1a 0x32745378b3915fe 0x1d54131844d1cce 0xb667528e8d0df6)) (q (w 0x11361fa83fb1509 0x254c3aacc410225 0x170474682d911e6 0x23cc1938e4085b3) (w 0x1e5a193c2d91d1a 0x1d524a9c863035e 0x1134246832706e6 0xb647448e8d11e6))) (q (q (w 0x1e3c0ac870285b3 0x16e457d880e864f 0x16e46fd82d90b66 0x32842c142d985b2) (w 0x113629887b486e7 0xbbc1768af91ca9 0x1a2c36b42d985b2 0x29bc64e8b0c8b07)) (q (w 0x306c07681908b67 0xa465c468b852a 0x23ce24386f68eab 0x197e66d865f0e05) (w 0x115a542c033195d 0x161c6b74af9829e 0x53c34b4afb9422 0x248e491841095ff)))) (q (q (q (w 0x722657c1af0f39 0x14409f4cb98056 0x35be2db86fa99b7 0x1592720c04f027d) (w 0xa45b04e55963e 0x399e73b856496c3 0x127a2d9c4770b65 0x12c4554e89921a)) (q (w 0x21ea74ec21d12d6 0x16c1c74ea58b76 0x1dde07a87769d6f 0x3e275cc1d51051) (w 0x278275dc0030016 0x24c3144d899b12 0x16fc43c43ef87de 0x21e61f08a4a8c53))) (q (q (w 0x3af632c86251321 0x412744ce891321 0x1c7a049c0c10126 0x193a060c15914ea) (w 0x21a02ec05d00ae 0x42608480b5077a 0x35c06e8ddd0c9d 0x1b4437b86ad0182)) (q (w 0x5640af81610e3e 0x1dec29f88128183 0x5340a3806900d6 0x37406b864e9d7f) (w 0x53402e81469d83 0x3b04368815d0d5a 0x274098405d9d7e 0x17637b814d00ba))))) (q (q (q (q (w 0x3afe15b82b317ad 0x308c5eb4ec385ba 0x5f2761cec30482 0x1ab437b8ec31ae2) (w 0x1c7c0a981570da2 0x3043e9814d00ba 0xecc298881280bb 0xdbc1de830710e6)) (q (w 0x4c42018115011e 0x215c11d817d026e 0x37245eb417d8ff2 0x4c40be8ebf0166) (w 0x1c7c0ab86ad0dee 0x3043e9814d028a 0x220c04740c180ba 0x51438f417d823e))) (q (q (w 0x17406086d102a6 0x23cc423405d829a 0x16c04340c180ba 0x306060887a91e7) (w 0x1746e4cea5108d 0x2f5e1518bd680bb 0x2bc62da85b715e1 0x512752c5e3027d)) (q (w 0x177438a416d82da 0xccc5194ebf8be2 0x1d2450c4ec38672 0x2866493840c8e93) (w 0x1f12762c9a31c39 0x19a42b44ec789d6 0x2c9c03681929d93 0x237e46f83909d97)))) (q (q (q (w 0x63a766c0f50e65 0xa4c14781bd04c2 0x3b4663887d09d9f 0x32764cec90ca1) (w 0x3b4e0f68943139e 0x1f1c21685c10fa9 0x6fc2724ed58852 0x3b6604183c69daf)) (q (w 0x3b6e07880eb0e65 0x325600680071929 0x2cec1b08e1303f1 0x1b463c4e1383fe) (w 0x7de0fb81fb0006 0x1e0a480c3591201 0x39c263cc6bd0192 0x23ec08946b98d72))) (q (q (w 0x1f7e72587de9ce3 0x2a9a3f9c8bf0fe5 0x38d469748bf9a8a 0x1edc2bf87a8954f) (w 0xc1c23c86fe9c6b 0x165603585948dff 0x2c5276ec5351085 0x334a76fc00501de)) (q (w 0x35843e04ee183ca 0x203c2588dfa9ac3 0x32b60f28cac9dc7 0x44a772c17b0275) (w 0x3ba64c88ee7969e 0x852775cba9010d 0x26b265cc2171972 0x239c1c6838f0696)))))))) (q (q (q (q (q (q (q (w 0xe961d2849c935b 0xe3a776c397093d 0xf9455c4eef80ca 0x267459484691472) (w 0x2ae674883890722 0x2e2459483b11a9d 0xe247488ab90006 0x23840178b649573)) (q (w 0x10a424f4e918baa 0x127c49a84ea9de3 0x644d34ef38852 0x6609f81070126) (w 0x24e35c865f1155 0xe7e1cf83a31279 0xe341c78333159d 0xa862e182a0927b))) (q (q (w 0x2b3e16581ef101d 0x92a77acbab12d5 0x3bde61d821b00b2 0x195a77cc5b710ed) (w 0x1ed277dc0ed01ea 0x20d462c812d1346 0x12ac5378477007a 0x1bd40598c110892)) (q (w 0x240c1db871d1aca 0x3042bf883a9dfb 0x7405f82771782 0x47c62c88f31702) (w 0x11dc01e83150622 0x1124255846b14de 0x16ec64a80b31822 0xe3c1848431068e)))) (q (q (q (w 0x2a2060c3b700ce 0x9e2054c12104de 0x674054810f16ca 0x2a6033838f004e) (w 0x9e41448b870201 0x3832087c00b0242 0x325404380a906b6 0x282418384010806)) (q (w 0x16ec1b5893d1ad2 0x3bf41db80670862 0x383629686f284f3 0x9e42558449069a) (w 0xedc2188efd0182 0x35c0ce8c948183 0x1e7a13cc14917f6 0x1bd277ec7b90536))) (q (q (w 0x21c08b8c111c1a 0x19c2188449069a 0x336471a4117876e 0x15dc4b3893901a6) (w 0xa8c1378b87003a 0x1004201810f1346 0xf45378a09060e 0x384c001821b010e)) (q (w 0xe3c184834706c2 0xedc255836b08d6 0x8e408b8c950862 0x43e11880670456) (w 0x100420180a9010d 0x19c6b4848f1412 0x14bc43940a986d6 0x187448d8cc910ca))))) (q (q (q (q (w 0x15fc3e24a0985aa 0x282449c457f8fa6 0x2f0471a857f112a 0xa5c4d18277017e) (w 0x316408f819d003a 0xf418983150622 0x2c0c0548a6f0166 0x12ac2358c95021e)) (q (w 0x10c41a385bb022e 0xedc033838f0612 0x8c411582390182 0x282a054c235043a) (w 0xd2c22484ab1ad2 0x269413c40c1876e 0x8c411580c10152 0x44a054c43100ce))) (q (q (w 0x16ec2e280c1927e 0x17452c40a98152 0x1f1a087c7990e3e 0x377437641179b02) (w 0x27ac2ad8e2084f3 0x1a40798b871666 0x22564908cc88aff 0xce41e34a09881e)) (q (w 0x282e1a88b308673 0x1452581c37f081d 0x1b12608c35b03e2 0x28f420646c586ae) (w 0x30d60bb8c3498b3 0x4d26b4c21b0225 0xd5c4444d8182f2 0x4841a089f29c27)))) (q (q (q (w 0xe5c5214341823a 0x290e4d7814a93e7 0x3902710c0830275 0xc2451f4e3582aa) (w 0x8845234e418726 0x248c52c4eff843a 0x12442344f0181a6 0x8b43a5449188ca)) (q (w 0x95464982151e07 0x14d428d87f29e0b 0x146e31889651c62 0x9840c985b71001) (w 0x45e0a881168fe7 0x3c1e15486c90e26 0x211c40d82f31059 0x348c4de86669037))) (q (q (w 0xc41428cb50b7e 0x24b2423c7f3040e 0x175425b85bf09ca 0xa2413188470226) (w 0x1fcc0188285196a 0x175446f880e908f 0x20d41c98ef29e13 0x348c4c788730d9e)) (q (w 0x2914154888d0a66 0x16fc00e8f090226 0x32d414480bf0b26 0xc407a80e3050a) (w 0x1fcc0778263108e 0x1f0a154c5c10542 0xda462b47f39d8e 0xe3c2538984908f)))))) (q (q (q (q (q (w 0x315e2df892c894f 0x305a763cdcf1089 0x315c26e8a9d0986 0x98c25b82a90512) (w 0x20fa131c2a9145e 0xe6c42242a98e2e 0x348c089439b980e 0x2a7629988448e2f)) (q (w 0x2e4c4f5835b096d 0x202c3ed8306980f 0x1f6a60bc3bf076e 0x2eac5ff4c579c92) (w 0x3c260df8bf30006 0x10a4785c0c9081d 0x32640f8896a9e1b 0x1d45c180f3190a))) (q (q (w 0x3c462db87ba9e1f 0x6ce5f081b31865 0x2f8617482eb0721 0xda61c88369071d) (w 0xa4a26bc4d71341 0xf24204426384c6 0xf8c07684229343 0x391c3864c33863a)) (q (w 0x26e04d82828e1b 0x127a723c4270935 0x98c1464f13884e 0x296e17e8a5a84c7) (w 0x3c5603780ef0295 0x6de0db82af04c5 0x18726f2c4c51bc9 0x3adc4b04a199432)))) (q (q (q (w 0x25b61e4896c9e2f 0x3c6612082b705b9 0x1a022c1c5830dc1 0x2fee4a48bfb134a) (w 0x352a5e0c00b1781 0x10dc21e4d4b81c6 0x45e0818116887b 0x305a78dc1e90a3d)) (q (w 0x5fc78c43bb8776 0x28de1518a3682ff 0x2dda229c00508a5 0x2428d4b77800a) (w 0x2ad67258ab48a37 0x2a21bac2fb06e9 0xc1452d40a98302 0x296e1748a8c860b))) (q (q (w 0x13b20d5c1ab1929 0xc78b44bb8976 0x2a3603a8c5289db 0x292a60bc1a51b31) (w 0x5dc08442918522 0x314e0f782168213 0x7aa28dc00f0a35 0xbfc1ba41eb8b26)) (q (w 0x1b1600786c486eb 0xa4264ac0691da5 0x3746024291863a 0x3b4e2138a92980b) (w 0x36d278bc4270e49 0x22dc0c581d700e6 0x2714381418b8642 0x27162dd883e916f))))) (q (q (q (q (w 0x18f2104c2090e29 0x239c4f7463d843a 0xc6e08ab49b6b 0x2e5c5c98bab063a) (w 0x2224317838c9e33 0x2b6e56d845a9113 0x1c8a19ac33509ad 0x11459444d79cf2)) (q (w 0x3c7639c85769cf3 0x3c7e2038d93093d 0x3c8607a80ed0335 0x1e326c3cd870dd9) (w 0x1ee2791c6c7018a 0x267a35dc6bb053e 0x7d24cfc45f03ae 0x99c2bc4d019a02))) (q (q (w 0x734548426787c6 0x1400580789523 0x1ebe09687ae9e4b 0x3c9e0a681371d29) (w 0x1e02794c8b70e41 0xa6c43a4efd9dfa 0x1f42795c7970fa2 0x1f343ea86bd13e6)) (q (w 0x21d24f9c7c70f82 0x36c6fa4f2d8a62 0x189477486ae9beb 0x33fe67f87129dd3) (w 0x1b0c40a8d8b054d 0x2042153c80d1022 0x21a2406c71d00aa 0x8cc7814caf995e)))) (q (q (q (w 0x205429d88669e07 0x3b2e765821a9e5f 0x3752798c60f0939 0x7c47654f3382ca) (w 0x33040df80d916ca 0x14f40894ecb96fe 0x14346f285149e6b 0x3cde1ac8b309bcb)) (q (w 0x104279cc3b51675 0x24ba490c2831242 0x12b425a8569049a 0x25e43764f3b8ac2) (w 0x1f441cb87c092f3 0x3cfe49a84089e7b 0x3bda7a0c5bf10ed 0xa7c3904ef783e2))) (q (q (w 0x3cc65d4f438d66 0x26d45f68ad29977 0x8c45f34bed8622 0x16f47834be78456) (w 0x81c2f282ca9e8b 0x1c8c2dc89670582 0xf8c6198b068bcb 0xacc16e4b0784ca)) (q (w 0x1ed429687b29e8f 0x49413a811e9e93 0x336467287a884eb 0x372e0638dca8f53) (w 0x3d2e3e281550d41 0x3d36390842d0d65 0x1592055c5e70155 0x182448a838f008a))))))) (q (q (q (q (q (q (w 0x1b7415086e08bcf 0x1f027a7c29d053e 0x3cb440a470d8e1a 0x103c1bd88d09ea3) (w 0x223c32885f10cf6 0x304e0028c1291a3 0x10327a7cf4f0d61 0x3d4e493891b0ac6)) (q (w 0x2bda7aac5330de9 0x12c418b8c3d156a 0x1d5c5908ca89eaf 0x1b82654c3d505f2) (w 0x3d6635886ed02be 0xc1a1d2c46b0749 0x1e7a7adcb351d86 0xa04552c04b154a))) (q (q (w 0x178c30b88f7025a 0x127c2a3859c9ebb 0x1ae47ae86590cfe 0x44c35e87d50f06) (w 0x1f5421a8ed10a66 0x1e0c0628493022e 0x33245524ed18d7a 0x178c30b88f70502)) (q (w 0x2af479e4aa5818a 0x127c24d846b18e2 0x3b443e28aa50cb2 0x1ae43c187d5086a) (w 0x2a9635e8493022e 0x1f5c2dc85470fa1 0x151e21a867f0b3a 0xa0400d832f07dd)))) (q (q (q (w 0x185c47b8107020a 0xd942a385e30bd6 0x1ef43e4849f0936 0x124c08b84350e62) (w 0x83c140401b818a 0x19642f1861711ee 0x31455281130036 0x1ae43c187d50d7a)) (q (w 0x36c07287328037 0x151e29987d087df 0xe12552c53d0f99 0xac0168bf518e2) (w 0x238646788e08057 0xf94399824915dd 0x926370802b0e9a 0x3cd23a6c4771cfd))) (q (q (w 0xac3df88e191c2 0x1f140758707166e 0xac39987cd0492 0x3d761248d849da3) (w 0x1c1c03a8aa50225 0xf8c7688b731eba 0x1efc470802b0e66 0x2cda015c7cd0056)) (q (w 0x1f140348707169e 0x1f3479a802b0492 0xfe0ee803e8057 0x1f4435581550e39) (w 0x22f615888bc91c3 0xc745b9c35b1365 0x31a43e24ed18aca 0x136c2d285049ebb))))) (q (q (q (q (w 0x2d7461e83069ebf 0x2d261ed8b48987b 0x1f3a6bac0371ae9 0x3a5c0894f618a5a) (w 0x3d960778dda9ec7 0x37b47834f678e0e 0x1f427b4c2a1029a 0x120c31f4f6b8a5a)) (q (w 0x4b45b387c49edb 0x3dc61508c709edf 0x1f3a7b9ce450225 0x3dcc1508f758a72) (w 0x3d9a7b9c2a10e66 0x35aa7b3c2a1025a 0x3d9c7ae4f778546 0x1cc15087bf0f96))) (q (q (w 0x3dcc150879f0e66 0xa8463885469ebb 0x3d767ae8f678226 0x3d9a5d9c3571765) (w 0xa847ae87330bf6 0x3dce29c81129ecf 0x289c25b8b51132d 0x1ccc7ae8f670542)) (q (w 0x25dc4204f5d8542 0x210a433c6cb10ce 0x14d443786cd12ee 0xed4442869110ce) (w 0xa2c0718c8b0726 0xa840d082550496 0x86410e8b2703c2 0x17ec25b8b5100e6)))) (q (q (q (w 0xa2e0de8263144e 0xa2c0d582331259 0x1cc10c8b2703c2 0x289c2fd84b716a2) (w 0x6f478a8ec5037a 0x14d4428428b80e6 0x17ec25b8b51109a 0x14d4411484d944e)) (q (w 0x2d44426828b1042 0xa2e51385fb096e 0x335a29ac5b90d5d 0x44c51384b716a2) (w 0x2eda145cf5d0516 0xa2e513828b06ae 0xdc0ec8255057d 0xa8401a82950526))) (q (q (w 0x208e1f9811e9043 0x2d44426c3b91259 0x219e5138bb3096e 0x11dc2558e3f08c5) (w 0xb2c6f3808892ef 0x8c47008c188113 0x1ec12a80890432 0xb2425b8b5100c2)) (q (w 0x1841c78033004e 0xa2c4338bb3144e 0x24b2044c0050006 0x2ecc25b828b96a2) (w 0x2242dc8a27000a 0x12dc5978a7c8113 0xda2433ca2716a2 0x19d41e381db196a)))))) (q (q (q (q (q (w 0x2d4c19081c31472 0x16e42db85bb10ce 0x2cbe2d3826290cf 0x21d405f842d05e5) (w 0x1b3c1268873106a 0x25fc33c85331986 0x155c33a819f03b6 0x25fe0e18b2f0986)) (q (w 0x20ea337cee90cdd 0x21ec3378569079e 0x171449f466f910a 0xa5414b824d0cde) (w 0x263c5e48029196a 0x44c00e886712fe 0x2d4425684b70bf6 0x3d740e1832116a6))) (q (q (w 0x2245138003000a 0x1fac78d8ca28cdf 0xc5403980290e92 0x13fc2ab82fb13a6) (w 0x289c25a85a709f6 0x19bc04481db0986 0xbec19d8cb6862b 0x6dc27e44ff8006)) (q (w 0x109c20441b789f2 0xcec2ab81b689f3 0xc5465a8a85071e 0x17ec44641b78cde) (w 0xe44044836906c2 0x19bc0018cb5150a 0xa340ef8ca2862b 0x217c67c8cb10046)))) (q (q (q (w 0xc542dc855d1e36 0xda41c7839106c2 0x2240018cb5150a 0x6dc513866f096a) (w 0x237c12a8a96836f 0x1cc0de85fb1c3a 0x37b45e741df8006 0x38e212ac2a1029a)) (q (w 0xc562dc885f03be 0x92a27ecf4b0e21 0x77c10c81e10346 0xa8403981bd164e) (w 0x2240db8315111a 0x13c38e41b78cde 0x76c65141df8d56 0xc562618293052a))) (q (q (w 0x22322fdc5bb10ed 0x20d2337c11318ea 0x21cc36788251de6 0xa3412685331036) (w 0x3da436981db1c86 0xe4c1dc83b70cea 0x2fc45a981130112 0x208405f8b51095a)) (q (w 0x19bc19080610386 0x184337898f036e 0x13fc280466f836e 0x13fc5a9892c89ff) (w 0x6f44b78d111d2e 0x6dc03080890cde 0x13fe2db875c8113 0x19be04485bf1119))))) (q (q (q (q (w 0x19bc0e18b2f16a5 0x332c145466f8112 0x25bc6858e9704c6 0x184044866f037a) (w 0x2ffc27f4089836e 0x1cc0de80030112 0x60c6cc86fa836f 0x7546888b1d0b6e)) (q (w 0x1400482a1036e 0x1cc0de82190006 0x98e0418130836f 0x864150824b1916) (w 0x9c414981a100e6 0x16fc0de82a5051a 0x6dc03981bd17fe 0x16dc37d80890006))) (q (q (w 0xb8a0dbc1bd117a 0x13bc5a94271869a 0x2fd42a28d4e8517 0xc840e18003144e) (w 0x12da277c28b16a2 0x2d4419084ef1ab6 0x13fe5a984c309ea 0x36c457e82911405)) (q (w 0xa465a881c30006 0x6dc089853311b1 0x2240e184ef1dbe 0x170414584ff0522) (w 0xa2e0028c608387 0x36e2148c0291351 0xe3a0e1c5bf0386 0xc7c4c280350102)))) (q (q (q (w 0x8640db877701ea 0x16fc2e08073037a 0x6dc0e18112836f 0x47c1fd8e20836f) (w 0x21404388e7016a 0xdc6f68e950552 0x240a6825500c2 0x208a0e1c0e30542)) (q (w 0xc722425587f2 0x70e0e18f6889df 0x27aa27fc0a513ad 0x2e522a2c35719e6) (w 0x1bea337c00300da 0x208674a881b8b76 0x16a459c48238542 0x6844fd45a9997e))) (q (q (w 0x221640d86ec90cf 0x1bc421984d91821 0x14b429786db0de6 0xe4429886e70a66) (w 0x44a45ec5310dce 0x22f403688d98a66 0x221245ec5310dce 0xd6c706497f83d6)) (q (w 0x22f629886e7117a 0x22f44d4caf30de9 0xc240258f00917b 0x8642ac84dc93a7) (w 0x29924fdc1c11756 0x28b42b984630b62 0x2a544f445b187ca 0x5b46714a85852e))))))))) (q (q (q (q (q (q (q (q (w 0x16bc61c86b10dbe 0xa842de86dd17b6 0x35bc2d886eb0df2 0xf8c37480a50792) (w 0x1b7e05385750af6 0x2a5e0a681451d29 0x1bd2542cd6f1509 0x1bec21385b90a92)) (q (w 0x1be440d86ed152e 0x35bc1f186e9014a 0x1b7e36f86e1150a 0x14b429883630dcd) (w 0x1b7c2b985b90dea 0x1cc28c46df8df6 0x1bd228cc6f51756 0x344a374caf30a5e))) (q (q (w 0x1ba43788a858382 0x22f436f865b0a32 0x2a1228ccd6f15e6 0x146446c46df9756) (w 0x31ea28ccaf30dea 0x1402374c4dd03b6 0x7220eec34303ba 0x9601281d103d6)) (q (w 0x185c16a820914b1 0x196a0e4c6250bc6 0x12c470641d181c6 0x8264d48dfd0a32) (w 0x196a1a1c3b90521 0x375a28cc0db01ca 0x2a1645e851912aa 0x1b6c54282c919c9)))) (q (q (q (w 0x1bd41f086eb0a66 0x22f432d8d0915e6 0x1bc429d86e68dd7 0x10843758afd063e) (w 0x302400e85191c4e 0x35bc37c88bd084e 0x196a28cc885084a 0x3bb2375c0e901de)) (q (w 0x26a22fac5f5121a 0x1bac4aa86e70a62 0x14cc4d44a85917a 0x2a1458ec6db152f) (w 0x53460a8978950b 0x26a236dca970db6 0x1be437686db0a92 0x35bc54289e90a32))) (q (q (w 0x221236dc81b0dc2 0x14646b786f90a92 0x3b3a28cc6e11352 0x22f4372898303a2) (w 0x1b96071828a83a3 0x196c06c8b7f12fd 0x3d3c4f481d10dca 0x35bc37c8519052e)) (q (w 0x7463708209117a 0x1bc2104c0170e7d 0x74458e45198a7a 0x74670d86db1042) (w 0x2c6a36dc0570285 0x10645b446f180ca 0x3840b6473f9712 0x16862d08dde910b))))) (q (q (q (q (w 0x3c45c8815d0029 0xbc54448bd81d6 0x25fe5c98b97150e 0x1b6a4c1c369060d) (w 0x1d46e046db82ca 0x31440a449a99742 0x27a603181651bba 0x260e18e8ba11305)) (q (w 0x16b2542caaf07aa 0xb47314a879e3a 0x2a260df8ed717e6 0x2a5e0ca806f089d) (w 0x272258ec1691435 0x193422d4b2f82de 0x2ce612c86208c9b 0x21225cac16716e1))) (q (q (w 0x2ece3c786c91356 0x2fc603780690c9d 0xc4017876d09c5 0x1db601b811d024e) (w 0x1dd260cc94d093d 0x1b14704477580e2 0x318603e810698a3 0x21ca3bdc5330ef5)) (q (w 0x1dee3bd8c759c3e 0x57c14f84351d11 0x32de0bb86629963 0x1dea65fcec10289) (w 0x10d42a44cc3969e 0x338e5a787b6886b 0x32fa672c1651829 0x32fe3bd8163128e)))) (q (q (q (w 0x2e1610c8e971709 0x1752679c23910e5 0xa0267cc02f0052 0x10b47854d09853a) (w 0x2dfc1568bd69a17 0x31c06986d10f32 0x18a25ebc77b017e 0x9bc4974629884e)) (q (w 0xe4402388de9adf 0x6f40df81ea9b33 0x864492838e9baf 0x36cc1cb8cf2924b) (w 0xe421cbc3770ef6 0xc7e1ab831f00e6 0x21b6436852d18e9 0x16e432a8a2310e5))) (q (q (w 0xa6416a887b0c46 0x2cb40b386ad0fa6 0x1743bd89030dee 0x2acc3e9487b843a) (w 0x21cc32c82370c4a 0x204c1cb8531093e 0x1b44413894d10f6 0x3a406b80eb0f32)) (q (w 0x874249805d0ef6 0xe5e2988c74846f 0x8dc4aa887b9026 0x32fc37b42378ef6) (w 0xe4c60c88269567 0x19543278c8b16fa 0xb540d68623095e 0x59c3e98299123e)))))) (q (q (q (q (q (w 0x204c78787990dee 0x2fc55986d1072e 0x8dc5f8814b028e 0x1743bd821d10da) (w 0x1f424f42378926 0x18542f48655020e 0xa644138281129a 0x193c3cc80eb123e)) (q (w 0x17405f8c2f1e1e 0x8640d686d10926 0x8dc49d81f100ea 0x59c35687d30ef6) (w 0x1dec4aa8903165a 0x2acc43d886d0dee 0x8de3148a3e80fb 0x21ca1cbc4271161))) (q (q (w 0x14c41bf837d046e 0x4b441b8c691026 0x43c0258c530f6e 0x1dec3fc885701a6) (w 0x21b403e871f00ba 0x3b4443d410f8f32 0x21b43bd87f91d5a 0x21b211bc10f104e)) (q (w 0x282c41b46299986 0x18a43db812d0dee 0x23dc36888c3088a 0x1f438f87f910ae) (w 0x43c413879910da 0x31a466e410f846e 0x1edc43d87f910ae 0x1dec087804b18a6)))) (q (q (q (w 0x43e436807d0e3e 0x1ab211bc07d19dd 0xd5c0338465074a 0x1dec3fc885718d2) (w 0x8dc67143a580ba 0x1dec43983a5106e 0x43c447865110da 0x209a087c87b1c3e)) (q (w 0x2fc5eb8a531496 0x19c35682251156 0x387c43985311026 0xa5c02581ef03ca) (w 0x37fc3e98219042a 0x1dec08782a1037e 0x21b403e871f00ba 0x21942978c7480bb))) (q (q (w 0xd5c401405d80ba 0x2d3c3db812d106e 0x17403e871f0ef6 0x8de1898a82821f) (w 0x144c28a852b096a 0x2cc4108847f0902 0x20dc1ab8c6908ca 0x330c3db812d0dee)) (q (w 0x1dec3fc8857021e 0x21ec02e807d0e3e 0xea447c405d90da 0x43e0e0896e80fb) (w 0x2fca02ec05d1b91 0x154c12543a580ea 0x85415085131006 0x1646608bf9037e))))) (q (q (q (q (w 0xa84399896b008a 0x154e29887d080b3 0x275c3e080790472 0x3a405287071a82) (w 0x25ac10a80590016 0xa845a7879f037e 0x142c2344059925e 0x6fc34589d717e6)) (q (w 0x1efc0f88733014a 0x3504150892f00b2 0x37843838b4f0f3e 0x24bc02c81f10f7e) (w 0x53c09f40598542 0x103c11c837f0d2e 0x14c42f189270fa2 0x10b42ce867f0cee))) (q (q (w 0x139c66587c10faa 0x1c1c35e87c31ece 0x306c5ff84e309ca 0xc4077802901c6) (w 0x1640018005185e 0x24bc66080bf052e 0x1665a781bf0542 0x1ef439882090e65)) (q (w 0xa845a7879f0f92 0x119c3a6811680f3 0x12c18487c508ae 0x142c10c896905e6) (w 0x2a440ed8bf9095a 0x28c61f82bf1032 0x6fc1508257014e 0x17402c824d169e)))) (q (q (q (w 0x45e063813d0206 0x45c58a8ebb00f1 0x1f0c5a781bf027a 0x1e62c981030542) (w 0xc94198855f0aa5 0x2fe43e0850712d2 0x255440c8a9103b6 0x2d945dd826f057e)) (q (w 0x1e43838b17095e 0x1640df87bf0b26 0x1e608182a1169e 0x1f0403a89d71a65) (w 0x3c0c3e881178a62 0x2fa40f28bff042a 0x95c0538c3f055e 0x1e7c0df87cb0016))) (q (q (w 0x1e43ea8b4f00b2 0x14c43e042098542 0x1f4477b8f6708cf 0x9b40d081a50b7e) (w 0x6fc03c87d50412 0x3b541508b4f00b2 0x25aa03cc2a10f86 0x3c0c6b587d1022e)) (q (w 0x1e7c3e58257014e 0x1d8c5a78eb900b2 0x31c477b41178542 0x9b40c981a50413) (w 0x6fc3df8eb9022e 0x1e435e86e500b2 0x45e1508763169e 0x85413782ad1dc1))))))) (q (q (q (q (q (q (w 0x1e435e81171bfe 0x1d8c02c81bf0f96 0x76c63740798542 0xa846ff82151856) (w 0x80c4ab4117837e 0x45c0eb8d6b17d2 0x1f2c5fb84b104b2 0x45e02c81bf0542)) (q (w 0x2c5465a820916c9 0x1efc3a5825704de 0x45c02c81bf0f96 0x119a101c2a1169e) (w 0x1f4439c80a71496 0x6941168c3f04da 0x1640df896b0406 0x2d3c08b8eb90542))) (q (q (w 0x95c7668b148407 0x3ae410181f11ad6 0x2d3c0df82a10f96 0x1f42101c11700b2) (w 0x292c3e085311ee2 0x80c6ff873914a6 0x2d3c02c811700f2 0x1661508763037e)) (q (w 0x37fc0df8f710dd1 0xa843b18059096e 0x164c29688fc80f3 0x132413d8079022f) (w 0xa8402c84b70f9e 0x1e615087630422 0x34ca101c2a11819 0x156c351890113ea)))) (q (q (q (w 0x11c1018c7b0413 0x394403c8219089e 0x12dc47d81bf0f3e 0x1e6150876300b2) (w 0xc5462a8dcd185d 0x1efc03c81e11946 0x12dc47d81bf0f96 0x1e6150876300b2)) (q (w 0x7ec0cd80d9140d 0x11c10441fb8542 0x1efc37481fb1876 0xc4164879f11f6) (w 0x3b5c03c892f1982 0x1d8c0df8059096e 0x9ec08b40798542 0x16425b87cf0992))) (q (q (w 0x1f0203cc0790542 0x25ac3e7806d0a6e 0xa843b1807900b2 0x1c1c2168af883f7) (w 0x36407487c30d7a 0x2fa40fd819d01da 0x31ec11c822d0d2e 0x3b5c18487bf0faa)) (q (w 0x3bd44cf81bf042a 0x25ac0258059096e 0x45c150876300f2 0x12dc3e784c904f6) (w 0x3daa08bc2a100b2 0x2dfc497826f1e06 0x1f2c03c8215022e 0x1643e78763037e))))) (q (q (q (q (w 0x1647b040798542 0x31f420741178542 0x16fc3ea842d0b3a 0x22cc33d81170fa2) (w 0x1af40a7813f0be2 0x1f0c05f80d9052e 0x994583892f1982 0x1cc03687070e66)) (q (w 0x164150876300ea 0x964781411780f2 0x1a8a0fdccc11bfe 0xa8434b811700b2) (w 0x80e7b587ce822f 0x31ca104c2a100b2 0x3ce40a683930612 0x10b44a389f5142a))) (q (q (w 0x1af44f587c301f2 0x11c0058003017e 0x1f5402c82118d46 0x1f2c0fd82a30b7e) (w 0x8cc5f48259125e 0x8644b581ff0412 0x1d8c03c81bf022e 0xf2455d42578542)) (q (w 0x1a2c68387070f86 0x1af412b844f1bc2 0x9dc151892f0faa 0x8cc5f482590b7e) (w 0x8640ff820903f6 0x1f2c3df811712d6 0x1e402c8763037e 0x2c3a08bc2a10d2e)))) (q (q (q (w 0xa843e5844f1d8a 0x3dbc3e042098096 0x1f2c3df870700a2 0x8240f6879f008e) (w 0x25ac0df80790d2e 0x1643b181170096 0x7ec7b540518542 0x1e402c87cf0f96)) (q (w 0x92a12bc2a10ec6 0x37c12b81d50422 0x82410c81ff00a2 0x12c4b581bf00f2) (w 0xa8402c8763022e 0x24bc5488c6e80a3 0x6fc10c896b00f2 0x92a108c2a10ec6))) (q (q (w 0x3daa12bc2a10b7e 0x1443ea82571c46 0x1f3c10480030422 0x25ac0ff807900b2) (w 0x6fc08b804b0432 0x3daa028c2a10ec6 0x1643e787630472 0x1a8a03cc0510542)) (q (w 0x14403c821900ce 0xa843b181bf00b2 0x15dc2d189e680a3 0x14cc028838480b3) (w 0xbf45f640798a82 0x7fe18e85e6822f 0x1b0a104c5b70da9 0x305435b853f165a)))))) (q (q (q (q (q (w 0x95e5fa805c8423 0x1b246c182110d61 0x3bba108c14d0b2e 0x9b647383070622) (w 0x1b1a13bcb7900b9 0xbac612462989d6 0x13a45d9464f85de 0x21245df8841108a)) (q (w 0x1b3c064879689d3 0x9ce26382728d17 0x1fba2bcc57900b9 0x11dc09b46ad9a8a) (w 0x1b4609d87a88d6f 0x17237bc5bd10f9 0x304c02e471f9696 0x14040ed81268e9b))) (q (q (w 0x2c0c52c41db83ba 0x196432885e3124e 0x84435e476381a6 0x37fc12c8be68ef7) (w 0x58400a47999982 0x16645f347b78e66 0x1f322ccc22b0462 0x1a223e1c6a702aa)) (q (w 0x1aca344c68d02a2 0x1a26344815b02aa 0x163656b858d1bbd 0x4fc1bf837d147d) (w 0x31c214837f91a2 0x8b61168604818f 0x11861ac847b08c1 0x172302cc1118a1)))) (q (q (q (w 0xf7c02e46b392ae 0x96612c805c87bf 0x17212ec25d00b9 0x161c02e425f84be) (w 0x162e2c5805c8b0f 0x1722bac57500b9 0x15dc02e45738ae6 0x12c6258805c8aef)) (q (w 0x1722c7c5610b1d 0x158425b47c9919e 0x15b62b6805c896f 0x1722b8c57100b9) (w 0x1584135456b8ad6 0xfae2b083ea84d7 0x1721b1c36300b9 0xf6402e43d587aa))) (q (q (w 0xf761ee805c87b3 0xfb21f4c56107d1 0xf9402e43ed8ac2 0xf8e1f1805c87cb) (w 0x1722b7c56f00b9 0x99402e45858b0a 0x1f2e472805c84cb 0x17225ac5610969)) (q (w 0x299402e47d3945a 0x204e53b805c8ff3 0x17240cca4d00b9 0x1584565482795ae) (w 0x215e56e805c906f 0x172432cacd00b9 0x28ac02e486d9172 0x1d5e3ab805c90e7))))) (q (q (q (q (w 0x2c3243dcad900b9 0x158458b48b98ac2 0x23962b08b0a919f 0x17247eca1100b9) (w 0x1dbc02e4901968e 0x2536590805c8edf 0x110a3b3c76700b9 0x2d7402e44438ac2)) (q (w 0x25a65bd805c92af 0x1724b7c5611629 0x2fac02e495b92b6 0x279e5ed805c933f) (w 0x172505ca6900b9 0xd4c02e4a11994e 0x28ae52a805c86a7 0x172516cae100b9))) (q (q (w 0x33ec02e4a4d9a0a 0x29965b4805c94ab 0x17219fc33f00b9 0x2c0402e4a6999e2) (w 0x2a0e5e0805c94ef 0x172548cae300b9 0x188402e4a9f953e 0x29ce539805c8c43)) (q (w 0x1723b5c76b00b9 0x94c02e45df8bbe 0x2ace6a7805c84a7 0x159a565cceb00b9) (w 0x377c02e45678ac2 0x2b5e6cf805c959b 0x34ea4bdc97b00b9 0x15844144ad98ac2)))) (q (q (q (w 0x207640e805c9053 0x2d820e3c561038d 0x15845294add8ac2 0x2b8671e805c94a7) (w 0x2dd2501c5611405 0x15846cd4ae38ac2 0x2c062b08e5095f3 0x172581c5611c75)) (q (w 0xbc402e42d985b2 0x2986530805c85e3 0x172474c8e900b9 0x3aac02e4a27944e) (w 0x21fe43f805c9617 0x172586ce6500b9 0x15845de4aeb95d6 0x2c562b08eb8961f))) (q (q (w 0x17258bcd7700b9 0x15845784afb95f6 0x25764ae805c95e3 0x172590cbf700b9) (w 0x15845aa4ab99572 0x2d2e2b08c06968f 0x1725aacc3300b9 0x15845db4b419682)) (q (w 0xdce1b9805c96bb 0x172507ca0f00b9 0x99c02e4b07960e 0x2d867ab805c84cf) (w 0x1725b4cc3900b9 0x30f402e4b399672 0x926124805c96eb 0xa2a39fc73f00b9)))))))) (q (q (q (q (q (q (q (w 0x2a1c02e428b8ac2 0x25de2b08976950f 0x172372c5610dc9 0x32a402e4a85950a) (w 0x16a62d4805c96f3 0x1722d8c5b100b9 0x31dc02e45a18b42 0xae015805c96f7)) (q (w 0x1722b0c5610b65 0x1e2c02e41fb83f6 0x16602c805c8b67 0x1723c5c79900b9) (w 0x163402e47999dc6 0xaae0af82aa80bb 0x2c00980051ca9 0x2ece03a8b1a8b1b))) (q (q (w 0x30825dbcd8f1095 0x14dc39e4bbb8b7a 0x1a025decb7d171a 0x2ef65be8bbd169e) (w 0x334c4078d1b0a2d 0x2ef4075895504b6 0x7bc25b885103c2 0x2ef43e582c90596)) (q (w 0x203c29b8d3c8a2f 0x3ac28b850312aa 0x3229bc975177a 0x2812115c2310456) (w 0x1a45af485187c2 0x305472d4a058006 0x1ac6070814d0d62 0x392c2128abf0879)))) (q (q (q (w 0x1d1c4f482e905ee 0xa640ad815f002a 0x1ac44a38b91032a 0x53405f80eb01e2) (w 0x3a3221ec14d028a 0x63a358c80f0b72 0x2d7e5be8951129e 0x27ac5c680471275)) (q (w 0x12bc7464bbd80ea 0x85c0f88e8c977f 0x246c30e82d5043a 0x1a45df81ad0502) (w 0xf1c48f8ccc977f 0x239404181ad043a 0xda45de857f06b2 0xc744f586931726))) (q (q (w 0x253c05f80e1177e 0x1a40058003128e 0x26e4140443d887a 0x1a416a861d1236) (w 0x7c42dc880e9373 0x1a44dc821d042e 0x1a41d381ad087a 0x20c2dd83c6874f)) (q (w 0x15fc49b835911ca 0x37643498369177a 0x13245d0831d13d6 0x15fe034800b0006) (w 0x3a9c30e891b1991 0x253c0a680bf05aa 0x12bc61d821d128e 0x14dc21e857f074e))))) (q (q (q (q (w 0xa6410486b8874f 0x82607982d301c2 0x10f639e85311749 0x3ac410483a7171a) (w 0x2bc09c420981d6 0x2e605c8138874f 0x20ca2bfc9350cc1 0x26e60968935973a)) (q (w 0x2e763ca852d0f2d 0x37aa5d2c15f0421 0xbec6d74bbf8282 0x8c403182189783) (w 0x31743ce4231836a 0x2f6e2de878297af 0x22c668684291161 0x121c452832717b5))) (q (q (w 0x1e7436e8b250dba 0x179c1ea8918864f 0x121409b4bdb8836 0x2fae5a78b1297cf) (w 0xe34492836d0abd 0x1bca1b6c0670772 0x78c25e46f39ee6 0x2496328849c897b)) (q (w 0x62613f818904f9 0x240078a5d0fcd 0xacc15b801097db 0xb721a0c0130682) (w 0xccc5c742438486 0x2e3e2de877a8667 0x326c275859f0d41 0x326a2cfc6450caa)))) (q (q (q (w 0x29123f9c7f302be 0x745c78429085a 0x16e4422442d890e 0x165c59688070a62) (w 0x1f025f8cf070f8e 0xf3c22d8379165a 0x57c1558b8b0932 0x249c325865117e2)) (q (w 0x2e3c21687f30c82 0x3c1c2358481003a 0x3c1a1bcc4870b7a 0x16f41bc80bf14ea) (w 0x5043994379890e 0x1f1c1558b711bba 0x121c0a68f070ef6 0x251c75442ab86f2))) (q (q (w 0x116e0758b62885b 0x10b45b881410e8d 0x9b4403815f029a 0x165c0af87e7107e) (w 0x16f4783877b0556 0x121c244848b06f2 0xaac2dd8f588557 0x5345b842ab8b7a)) (q (w 0x7145f783d086f3 0x3a521e8c19d0342 0x29a2216c5bb0b7a 0x121e4b482770146) (w 0x6aa244cbd7141d 0xb5c3a3448b989e 0x22fa16bc06900de 0x282217fc2ff0986)))))) (q (q (q (q (q (w 0x23243c445978192 0x2e7c4cc8d668fe7 0xbd428086ac917f 0x1d1c0b087328d5b) (w 0x6545f948c9802a 0x2666611800c92d3 0x86a17fc4c105fd 0x2642534c06f0382)) (q (w 0xf3c3384b638be6 0x29a44ea89689717 0x6624b4c1ef0baa 0x25a425b8c7b0dbe) (w 0xe94689496992e6 0x27565a784b6874b 0x25d44b48005074a 0x25a608985b70b72))) (q (q (w 0x290e16582131485 0x70452186ad031d 0x16e42db8969036a 0x1ab608989750992) (w 0x15641258b2d0df5 0x1d410c84dd03ae 0x25d45c64559896e 0x156425b8aa91486)) (q (w 0x30844814559969e 0x27545f945598ab2 0x25a603786ad0ab2 0x1bc162825b1211) (w 0x6d417f8ca50426 0xbfe356855912d2 0x28bc5218a69031d 0x3a340f7864f0baa)))) (q (q (q (w 0xbfe35682ff0ab2 0x217a2acc6ad0efe 0x2b122eac493138a 0x16e4736464f8882) (w 0x23ec2978cec8d5b 0x69c0d184c10352 0x130e35688550986 0x1dfe14d84270a91)) (q (w 0x5841548c150d49 0x3d414542a9829a 0x1bba352c0490517 0x131426385b50902) (w 0x202c07f8e9e898f 0xc0e26283030982 0x2154181852f1741 0xc0e263881f0d5a))) (q (q (w 0x2fa43bf85b710b5 0x20fc0d381a90346 0xaa435688550baa 0x68c5f484c30f22) (w 0x175441f81a70352 0x14cc42a42a98606 0x280a181c1130d5a 0xaa418140f581ea)) (q (w 0x69c0d481a30eba 0x68c0d4875d0b7a 0x16f43ae41a3834e 0x6a652e8746834f) (w 0x3242154c1330dad 0xfb2181c02903d6 0x1147b98cc516ba 0x130601480a50c5a))))) (q (q (q (q (w 0x32ec1c98cb11921 0x1c1c18184c1122a 0x18b4022868d0542 0x2940148c890226) (w 0x352c0db8f4c8607 0x2c0c1f644c18c5a 0x16fc4c644c3944e 0x14bc520871c898b)) (q (w 0x1e2c26244c78e32 0x3c9c51f45d58562 0xc242ea8721084e 0xca44b583931b32) (w 0x352c38782a1017e 0xf9c17e8bfd0e26 0x131c05283ed189a 0x1a367b98cc48bab))) (q (q (w 0xfb4346806d0ba9 0x17560528d4b098e 0x352c2ea804716cd 0x294644896b05da) (w 0x13ba346c1a3098e 0x2240188aa9155a 0x32244b5868d01f2 0x1032346c4c7014a)) (q (w 0x3d0c27386ad8ef2 0x13040db8b530e42 0xf2405f8ebb01f2 0x1c3c1508707014a) (w 0x7c44b344c1898e 0x1b5e644896b1e72 0x44c29985c50e39 0x352c26380a50dae)))) (q (q (q (w 0x109c72044c78982 0x2f3c3908391071a 0x1c741d085bf0606 0x2fc7b985330e36) (w 0x44c389870f0542 0x131c2ea83590d1a 0x10d2260c4c11a96 0x1c7436c87211e86)) (q (w 0x3c1c3898cbb0e0e 0x13046d380e70542 0x369c0c182a8886b 0xfd41fc80e70542) (w 0xee475b42a98982 0x1ddc31684190552 0x10d405284c1082a 0x45c42785108553))) (q (q (w 0xd6c4b341178346 0x1ddc31682a9022e 0x130420c80a5082a 0xc0c1c8443585da) (w 0x106421a8da70e26 0x239c1c543038982 0xaa421a830300b6 0x10543bb84190c5a)) (q (w 0x68c05282ed0982 0xc0e1b989108553 0x15941c5c53d0c61 0xbb41c8805b1632) (w 0x10d620a8777014a 0x664790824b0429 0xbb403687730322 0x10543bb82a1014a))))))) (q (q (q (q (q (q (w 0x68c288888c8983 0x131c5398666898f 0x130420a87771146 0x68c1768511086a) (w 0x262c0c18c16898f 0x144c42389190922 0x223433383890a8a 0x228c03b84c7106e)) (q (w 0x29417685110982 0x39c20a87770542 0x2bca248c1a3086a 0xa840c183c70266) (w 0xa7c2e088748983 0x333450b87d11156 0x2fc29983890982 0x26cc08980e70542))) (q (q (w 0xbf418083f907ea 0x124402582a9086a 0x53409985828983 0x4cc69c86e0898f) (w 0x13041118a170306 0xa844d98113098e 0xfd41fc843501ce 0x87445544918922)) (q (w 0x13066938215052e 0x64439980770d12 0x2fc02584910ee6 0x1ddc15080a505da) (w 0xaa421a80e7082a 0xd6c31844358722 0x3332248c53d19ae 0x131e5e7868915fe)))) (q (q (q (w 0x12442b2835b1ee9 0x1ddc17680a50542 0x2a122a2c435082a 0x17562648b4b1472) (w 0x20cc0c18adb0de5 0x192c33383b51ee6 0x192e1038e350bde 0xa2432582c51a69)) (q (w 0xd6c02385450baa 0xbb4248856506b2 0xe3c15083470792 0x10543bb80e7086a) (w 0xb1605f80a50552 0x2d6c2a2cedd1081 0x24b41da85bf0c97 0x2e041ad804712d6))) (q (q (w 0xbb41c782c50226 0x29420a8777086a 0x1ccc2608076858b 0x12c02287730322) (w 0xbb405f84c7058a 0x1ddc15482a1014a 0x11621a80e7082a 0x22ac11085bf0cad)) (q (w 0x3bea162c04b1632 0x2e041dc81130a66 0x10543bb82ed071e 0xafc0a882c5014a) (w 0x664399819d0d6a 0xa8405282ed017e 0x39c20a87770552 0x812162c297008a))))) (q (q (q (q (w 0x149c16786d10106 0xad415785b7001a 0x2a72102c1a3050a 0xfe41fa820516b6) (w 0x239c1dc85d50226 0xbb41c7821b076e 0xa1c20a87770552 0xd641a7804500b6)) (q (w 0x68c21a82c506b6 0x81621a82c5008e 0xbb410d85d51119 0xb3c6944285882a) (w 0xa2449685670b6e 0xee41ea84b7050a 0xaa4176838f11ce 0xd6c1ac804500b6))) (q (q (w 0x349c0d18435008e 0xbb420a8777040a 0x13bc6df4045814a 0x3e40448029137a) (w 0x38c2102c045014a 0x6540c882859732 0x294176820501c6 0x1ec42dc8d7a840b)) (q (w 0xa1e089853d111a 0x2a9c4ef85bb1b55 0xb543698a18856b 0xa3428582970862) (w 0x344400382591672 0x1d545ff821d056a 0x74143821909de 0x3e40db80890052)))) (q (q (q (w 0xaa415083c9017e 0xfe45fe8f5d0ee6 0x81405283ed07ce 0x1eba143c1a3008a) (w 0x66c0ce87431456 0xa1c0718199032a 0x8141f383ed07ee 0x11415480a505da)) (q (w 0x13bc7b98d9c840b 0x65404483ed04ae 0xf64183428789ca 0xa441b484b71472) (w 0xa427282ed137a 0x65414382b58346 0xaa4052820509ca 0x2352102c773008a))) (q (q (w 0x3e478386890052 0x25dc1f64287814a 0x16ec2e083b713ce 0x67432d8747002a) (w 0xa1c071819516ca 0x8140a6815902aa 0xa8405282ed1eba 0x17b2102c0450552)) (q (w 0x368c154428788ee 0x130c1f383f917fa 0xb160528045040a 0xbb41ec85110ccd) (w 0x81416283591366 0xfd42f644318346 0x814162843107d2 0x2aca218c045014a)))))) (q (q (q (w 0x181473c83b116ba 0x26cc21889bd1466 0x81416283590986 0x1160d180a5008a) (w 0x2d9c208804b118d 0xd6418483c905da 0x2f3a102c1a3003a 0x11dc198833711e6)) (q (w 0x8140a688231e6e 0xd6423281a30542 0x44c7b98e10840b 0xaa405f8204858b) (w 0x34ba102c0450832 0x12aa218c759144e 0x10c20c0c3b70302 0x2ff41f683e707f2))) (q (w 0x10d60ac87d08863 0x2ff42618ee51a5d 0x2362260c3e707f2 0x77c52f44c78652) (w 0xca42638113192e 0x2f3c17e83c9131a 0xefc01d0542 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733922307694649350),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,389329552765864932019075665589778470084630),(13,5030619471559233034823523358998559),(14,1753174),(15,846849518089030855946956030024),(18,1035919732711039073),(21,71032878373012853006155840),(31,128102769434758),(32,109412682498185),(34,7785458353092229841047),(36,9150666050926625734753),(40,127005874454574),(44,63475689912756135013843058),(46,623996741871657937073822146674),(60,105565398114368),(62,1058469621383405766),(68,963884132261617799),(73,337595668729131504088866364965738403586062),(75,1282437145588709876344517400990511179273355296),(76,8670956117324985655441),(77,767557281178026244116104527878),(84,68917073685218819629588625),(85,219907962871826),(92,120960574726301),(94,534854175943384603354314457224),(96,16913399982),(99,29319661214943689786515481),(101,14351864157160289329175),(122,8043748803868984664179),(125,963870386419859607),(127,8707921672962785788108),(132,4888625273776661923659067449024654),(135,8671010148973494280327),(137,1425454),(139,72845713686610036628406411),(151,14942272563558670942214),(160,968361891486376071),(182,106113543643286),(186,123708011438230),(190,37887480772766443279360020708420886664),(191,106114214731921),(192,8302025743848468324497),(195,80273610948643),(196,93702598165047054264844334),(197,9150666051477992497287),(198,194620672491619),(199,873790146729820294),(200,873792345753075846),(201,873796743799586950),(202,124804368777350),(203,26911473698),(204,873791246241448070),(205,873793445264703622),(206,873797843311214726),(209,229),(211,106114953085096),(212,67706930159792552986853409),(213,8412526041763293757582),(216,12027736546106405347334),(217,579424854020289055635369484460),(219,136903090692231),(225,1008920128266493985),(226,819750800968704134),(227,569516195771272647961903939699),(228,130869429999517199419834399),(229,1035927981531652230),(231,1053944579802652841),(232,156),(237,614090803631881119930512515220),(238,136355549880457),(239,22655951772981380837657927799126545518499220152342),(245,1035928528602734689),(250,837765199746654346),(251,70730646913613845308473515),(252,1053937981860438154),(253,72846304054465343981478002),(254,1053944579064422538),(255,8523368657784785199298),(257,131957100380224),(258,66196474082245791530016907),(260,4685796232327512740683547532599351),(264,1008889883777048600),(273,1080969473349263407),(275,4132521059414798778384),(277,8412526042863006523531),(278,1085496714558021798),(280,1040427732532715665),(283,1085494517682487497),(287,8892267487368991350926),(289,1085473625417785504),(291,1080969475564880016),(292,8670956108524597166144),(296,1121523315976560841),(297,131951999467550),(298,7859263322892843270280),(299,1058472919313989746),(300,100617462112370),(302,102816485367922),(303,99517816004722),(305,941349639436796049),(306,100617327632498),(307,1017931725836279922),(308,837769598330101906),(309,819754100241612915),(310,564565645499289536211063136401),(312,71032730763038616022532234),(313,134702188298408),(314,7969808679346279465096),(315,1017933926738837618),(316,1008893737437323360),(322,569520730460689395877904728198),(323,1013430326574424203),(325,7932937721842857205875),(328,114363102060679),(336,1581239),(339,41210936217151951820151936521968410656),(340,7785458344844214853662),(341,1139532211961094177),(346,571994494623927941041799487623),(354,1053937979980242959),(360,6711361570),(363,67706930236360894014677025),(364,995415378846400626),(365,824246153520504977),(369,8670987639222433071242),(376,873801143792222322),(377,34760233285634986286137366),(383,571992982581065577735075553326),(385,5050884546375188388272899527590002),(386,1139531116678127810),(390,1135033563759697991),(391,118211795427475),(394,8597025012095827361942),(397,1058466322915647630),(399,8670956121173276352647),(402,963883583378350214),(403,12214255649),(404,64685206127272410331078795),(409,127008157278374),(410,131957033328807),(412,8855446081008154804368),(415,128107803238514),(416,37887480797530382442554372996218388627),(417,1085481319784390791),(420,68917073721254765286047891),(425,9335079442422019743858),(431,981897982156300426),(432,1053962173263995018),(433,1139545409791606890),(435,1040445877024596103),(436,113813212414094),(438,5111763977948954719381432126767249),(441,76473745596093685287944306),(442,118210990121095),(444,118208171499553),(447,240186967199484584104573526038),(450,131956831944768),(453,1035908187906162735),(458,12987052816778052313120),(459,10588976087196347531296),(461,1080987069696835665),(462,581901641568037320048244023449),(463,117269494288329120636485649),(464,1085496716705276043),(466,5030631862748276222603560121262214),(467,120958427046035),(477,1013426478417846350),(478,8892357580805304238225),(480,76171182131329593450250374),(482,1008923428546789520),(485,16108011627),(488,4766846632606188583719929528860806),(490,118211795902578),(492,120410819158130),(494,117112149532786),(495,120410953375858),(497,118211661160562),(498,120410684416114),(499,981902380739747986),(500,963886882650996851),(501,981901281160478835),(502,981902380672106611),(503,7932964726946336424000),(510,1135043461982658745),(511,14564114486),(521,68917073748282960992985282),(526,68916704763853643288092819),(534,139098825392161),(535,1135036313881665675),(536,539806542445125424476543131679),(537,1058459723630952587),(538,8855301908088200896543),(542,113259496685702),(545,9187460451637516640371),(548,8412728726838417309849),(550,131953878229050),(551,8633913992245169733770),(552,1117015867454570648),(553,8486470650642897944723),(554,74961665925842512922214550),(555,26599578080260235488075790),(557,8265109706363072757856),(559,1044962122311000233),(560,564566854351322172346376364171),(563,113262583488576),(572,9335079443522806939842),(573,8412710713539151020189),(574,139103993290957),(579,68917110632761708053446770),(580,986406528108871734),(581,8597209658031483486350),(584,8486434630639488647215),(595,72543555996159725750321294),(599,1058442130840871051),(600,129208120270962),(601,68613440138143526198296711),(602,15436898419),(603,15705333875),(604,5030631862747021704386161987895430),(605,504460889471647778),(606,932341891634405515),(608,37388959476646470278475712786957688863),(609,64685316807729705762570379),(610,1121519466813464720),(618,75264229494205337832972438),(619,1134993977180282895),(628,5030631862445970836595770831593519),(629,12618090910408166268950),(630,7674777888649368551563),(631,8634008573885799587975),(636,12618117935304398225478),(637,1117024664621465768),(638,8043645194136902647841),(639,1058466322848080019),(640,1117024664621220008),(642,9150666051479267909830),(648,72846193301955953345216706),(651,7932942221043364348010),(652,15436316719),(653,139103657549970),(655,1085496717980573866),(658,1058458625931321514),(660,788217356233130129),(661,1135039063399170220),(666,16174415888),(667,118210050777247),(673,8523413693231168536719),(674,128658297323616),(675,131954280759343),(676,36574175444400737622622240),(677,128658296782878),(678,932345739992227975),(681,131954280882240),(684,69823362131476081516896302),(688,571997215223593967763821142131),(689,93696068076206599713513494),(690,69823436044572409723961478),(691,74962256293718162583183475),(693,134705409843314),(694,134705409581170),(695,134704335839346),(696,124808731189362),(697,134155586912370),(698,134155586650226),(699,134154512908402),(700,124258908258418),(702,1058466322915647623),(703,13023919280029776404550),(704,112443752355270242096283730),(705,864778000343892001),(706,136905641074802),(707,136905640812658),(708,131951998918686),(709,139104664068210),(710,75264155693711646371971219),(711,1117027411990839411),(712,1135043461982617780),(714,986402681496264843),(715,284752808613717738307371589657),(716,475423383278404302773246763041),(719,583961764442307556406043194347505435484182),(720,9187537021627946123378),(724,1121514516997365874),(725,131957033476281),(727,4464634531228745654297),(728,1117016967099867250),(729,71032915262005098922950770),(742,1751936541212688390),(743,8486466158039661658246),(744,1769950939722170374),(745,3416435),(746,4685771473527981627871486836588683),(747,626468692683038006252437831874),(748,26039058466),(749,1121523315976298665),(750,3449143),(751,9187537021625127215218),(752,3514655),(753,3547423),(754,102816082542622),(755,69823436044572960352682178),(756,3514649),(757,3547417),(758,120960977592459),(761,2810177),(762,279803768576604373966018437152),(763,19797934114),(764,3187043),(765,16107970672),(766,3187015),(767,131956832157786),(768,1139539912234213546),(769,3186983),(771,1819510327638024198),(772,972895730972352647),(773,96718529974000387191210001),(774,123705729720462),(775,2892087),(777,10588683330128273858582),(779,3547447),(780,8412692695292820635790),(781,80273610948675),(784,8338910223695174844530),(786,3547457),(787,14942313105852063088706),(788,846816878936697266070224044054),(789,80273610948709),(790,711649014735487006),(791,8744783628215627874498),(792,1035908187906162790),(795,1139539913509396685),(796,3383631),(797,1008893184392781883),(798,96218407903247),(799,990909026748571801),(801,284755528881373903497283764246),(802,3514711),(804,68916704736828746720600217),(805,9150639029331613376646),(806,1932094823784398922),(807,1013428127752511641),(810,3514721),(811,1080944184179867760),(813,85771705991302),(815,963870386419859479),(816,12618090910408166268998),(817,87971467567251),(818,1116972981198831736),(819,16108044462),(820,3383667),(821,455612715245090992391564951686),(823,8486434621845811880075),(824,12618009843415447429145),(826,1117024664621293736),(828,1040440377856114857),(829,3449175),(830,136355549855864),(832,1053922586415644778),(833,15705358563),(834,106113543676046),(835,74962256293719262832951494),(836,711652313672458273),(837,8855256894083166822423),(839,1085496717980852429),(840,1117015863091470423),(841,936862535235526815),(847,72543814313632103021019278),(849,128656686448704),(850,5030631862445638813233890301206625),(854,36573843362474465589395478),(856,1917134),(857,1062978720179241074),(859,123709756276893),(860,1116998272919207993),(861,9150422813657874776121),(866,8670996659618042208395),(873,1117015867252736089),(876,16711401502),(877,716158662482206859),(879,9150666051479267565703),(882,6863013050369298194547),(884,9150666051479267647654),(885,824246153453428874),(888,69823878766430176404488337),(889,15704899740),(891,16644579448),(895,76472970792323388859236499),(896,6752183951195412414550),(902,7600923336368410181665),(906,11437373169657520111647),(907,16107815086),(911,102815746908274),(914,36574286124867380446691360),(915,16175022170),(917,819735405792378934),(919,837749804301860922),(921,864771402066083904),(923,69823509818040105039192202),(924,102266997989527),(926,927821796849270862),(927,38386042735230309766337391595998986354),(928,74961665921321318558793817),(929,981864992377716826),(931,1008886590141939808),(932,8486326530506415587471),(933,1026919683100868776),(934,8486470661086043594866),(935,72544072541028087282376878),(936,72846525446946367144100034),(939,124259109585010),(940,990878239953158289),(942,138550546104488),(943,12654903332112488210463),(944,972895731106570441),(945,106690950599804599530684447),(947,8080646800015688802418),(948,824246703410585742),(949,76171477238696330990370930),(950,41210936219621183729335788310564577415),(951,614090803705735665615608791154),(952,9150688574425945243852),(953,116009685147786),(954,118211392823431),(955,972895730905047175),(957,1008911879848075288),(958,16174727222),(959,36574175444400187866800160),(972,131956630732914),(979,9150593984536695742522),(980,981886983952629791),(982,1523770),(987,58033826439365945212018721),(993,8486367044206531452959),(996,7158178972145177116786),(997,12550561906),(1001,124259512524914),(1007,14497112150),(1013,8634058125577939419334),(1017,131955221250102),(1020,9298276030116244635762),(1025,129206173704365),(1026,131956026753114),(1030,8855364983772758269967),(1031,16108044494),(1033,71031550081331611405697138),(1036,9334998371030180708458),(1037,1843356),(1038,1017933924591100018),(1040,105563720744993),(1043,623996741871657937073956601970),(1044,6863017558368448749683),(1045,1135030265761964121),(1047,981883686357368922),(1051,8043753311868605218931),(1062,1053968770669338769),(1064,8523422703179806195859),(1067,1139534964968824946),(1072,7748456767556892696723),(1074,8892389116448459006066),(1075,1080969475833340048),(1078,1058473471284658290),(1081,828762947421626482),(1084,8523382168583599734931),(1085,1062978720179503218),(1087,571997215002210520882378014834),(1088,126453434687504),(1089,1026942225639678146),(1090,118210453299353),(1091,113813010628689),(1092,71637267482341324170477710),(1093,131956832206944),(1094,16108011694),(1095,3383583),(1096,131956831895610),(1097,139103657476154),(1098,12654984380961251581974),(1099,9150621011627119288416),(1100,9150621011629736509529),(1101,9150593972441799458873),(1102,9150666047626010296409),(1103,1116994970223075359),(1104,1117012566838853752),(1105,6420237140058287759494),(1106,12215115830),(1107,1058459725644292241),(1108,1589806406348177440),(1109,19647110820264355939139598),(1110,113810125013131),(1111,864778000343506977),(1112,240186664709775253519741476889),(1113,3449209),(1114,8265069192108837552161),(1115,7084369466306188484638),(1116,8523377665534265466995),(1117,1062978718232862859),(1118,64985629549024475609833505),(1119,284755831075917288663650066470),(1120,8486367051903113371681),(1121,8412692696941886718105),(1122,65289705903524282327285908),(1124,67706930105748257946779681),(1125,9298240006266692165771),(1126,36574286124865180886564896),(1127,8523233532200489115763),(1128,710606902247952746125117874198),(1129,16913350703),(1131,1080990364205138054),(1132,1425521),(1133,131951999377438),(1134,3088695),(1135,8634058125027579117706),(1136,8855301933380123099169),(1137,1135012669817626657),(1138,981902930294153331),(1139,8412670175645416308881),(1140,990912328974811250),(1141,1058459725174284427),(1142,118209782210702),(1143,71032730812578762820239498),(1144,11437526296992653131814),(1146,118211527385238),(1147,10551974489564368805902),(1148,1058460275534569670),(1149,1044962122311065775),(1150,9003029041347177382002),(1151,118208238706841),(1152,120410080436338),(1153,113811198836895),(1154,963850593868234838),(1155,67707963330591315329187984),(1157,1085494518957613254),(1158,2892097),(1159,1139534411521564820),(1160,138548264124550),(1161,68917073748282960456048834),(1162,1040449725382910154),(1163,76473081513328474905501895),(1164,8412728724089973891266),(1165,3383607),(1166,2629943),(1167,19647073926779507122053142),(1168,26297162157928486757777430),(1169,1292580927314640918),(1170,1855536378965262368),(1171,3383639),(1172,1022417731398590602),(1173,16926990841650492131688462),(1174,16108044518),(1175,1040432131183337622),(1176,76472970792326687528386754),(1177,9150593984536427307062),(1178,131957100593242),(1179,113810192195723),(1180,15100985398),(1181,932341891634380959),(1182,8412710712440176369806),(1183,16913399855),(1184,131955221053470),(1185,12550791341),(1186,1860035030454681622),(1187,96218006151307),(1188,87971601784979),(1189,986407080079843475),(1190,124259378307186),(1191,96217938968715),(1192,14430003350),(1193,8855473083357954695207),(1194,113811198828694),(1195,1058472920589443186),(1196,716155913233113112),(1197,76171182131349938308202610),(1198,1058472920119394418),(1199,1085494517078286505),(1200,62871780463815627174445190),(1201,1035945575462789254),(1202,16108011715),(1203,131957100101662),(1205,1040432130981970062),(1206,15237960912789815353375),(1207,6863013045421294633075),(1208,113262583988288),(1209,15503745190),(1210,12550791307),(1212,1008911880117420065),(1213,120410952876146),(1214,8670987641972487217325),(1215,571997215260460429914624344232),(1216,16108044391),(1217,571993285735001815661434486886),(1218,72543814295617704243101838),(1219,1116998270905163831),(1220,128657894260832),(1221,1135039063399211180),(1222,1080987070167130256),(1223,1040445877024571527),(1224,11806208971939372072977),(1225,87421711753366),(1226,118208171581593),(1227,128658297061440),(1228,68915118154687927909818507),(1229,968387732895285383),(1230,1794243),(1231,9298276030114432434290),(1232,1540347076943732806),(1233,12550873269),(1234,87971601719435),(1235,450396248902615046),(1236,571993890308614609263431770214),(1237,4464580488031405129753),(1238,571997215002192502084613578894),(1239,12550594707),(1240,1135007169776197689),(1241,932356186829086859),(1242,8892357580805304344770),(1243,14161502355),(1244,1080992568059584543),(1245,932333094467477639),(1246,1058466322848465038),(1247,129207784038539),(1248,932341891634348167),(1249,1139543212648317098),(1251,13651108582383788974135),(1252,100616052662425),(1253,71032915212461105579409543),(1254,139102919475357),(1255,96218677321870),(1256,113810661957767),(1257,60149335686491133622616095),(1259,129207314825423),(1260,1080959577744744497),(1261,15705161775),(1262,15101067328),(1264,10551893420373096783894),(1265,1040449725315334227),(1266,1013428127551529110),(1267,9298276030114096889970),(1268,64986920929204273948008582),(1269,1040449725315760270),(1270,129207717552333),(1271,968388282986668167),(1272,118211594215559),(1273,41210936217157393979016444960349552672),(1274,936862535503962271),(1275,968388282987135177),(1276,14698561741),(1277,1085494518957334663),(1278,1013428127954157718),(1279,11208482951),(1280,8412728726839155589314),(1282,8671005642625087955083),(1283,1116998273120706712),(1284,284752808613717738307371589654),(1285,71032952232058840738758770),(1286,13872496542762007986201),(1287,120960977657970),(1288,1099002568590942322),(1289,129207314825355),(1290,932356186829086879),(1293,100616052662419),(1294,118208238706823),(1295,123705729622155),(1296,977398780709625990),(1297,12987016787981636993041),(1298,932333094467453067),(1299,12550856818),(1300,129207382008013),(1301,1099002566443196530),(1302,1139534962686836850),(1303,15772115083),(1304,123705729687699),(1305,1058466322915647686),(1306,188022327369750),(1307,100617461899411),(1308,127007620407462),(1309,13651581526867331268658),(1310,1544788004408262688),(1311,29319698144468883111936022),(1312,16174530590),(1314,15033368672),(1315,96768164479022),(1316,564565645462391544464620978314),(1317,1040449725517127830),(1318,138555109695602),(1319,900821639964467334),(1320,1085481322938507406),(1321,7785363769252576936051),(1322,1098979476430282866),(1323,113810192195729),(1324,10551929453568162258958),(1325,76472970792329436978602183),(1326,58034269170230913495998497),(1327,26599578134303431016497166),(1328,120960977641586),(1329,1085494518957400233),(1330,8338874179505261527154),(1331,9298240006267967611082),(1332,1040427732599824519),(1333,68916852369334729495330955),(1334,1013428126947156118),(1335,8412728729037172129949),(1336,932356186828955787),(1337,1058472919582457970),(1338,10671538209),(1339,1139534963089514610),(1340,557137701925110516157045162118),(1341,118761685926023),(1342,114363102478471),(1343,932356186828890247),(1344,968389382498762887),(1345,134150553231474),(1346,4685771473527907809369992995946598),(1347,616567892599378012461369319538),(1348,69823804974949733793915039),(1349,1040445326933483655),(1350,4746653365566915461932288912212102),(1351,35365286531782856464203842),(1352,1139534962821079154),(1353,66196141545404274179309590),(1354,116010826260627),(1355,579424551788798115483334361226),(1356,15906595021),(1357,8265123235304366096417),(1358,131956428505135),(1359,1121520564311597170),(1360,11437373169657520209951),(1361,594278926414552331282430550159),(1362,126456722620463),(1364,1040455772629491847),(1365,139098824499230),(1367,1040450275608510671),(1368,126457663193152),(1369,131956630470770),(1370,972895730300936330),(1371,9298240006267967594703),(1372,571994494476331470455060152434),(1373,36573216146123571549315086),(1374,129207382008015),(1375,571996609764109550677930729494),(1376,118211594018951),(1377,16175071328),(1379,9335079443521531822237),(1380,1666456664415027250),(1381,1058472919582482546),(1382,1099007517198532722),(1383,131955221291183),(1384,126456051933238),(1385,1085485721589465289),(1386,981904030141407378),(1387,76171182131343341104029810),(1388,8523233532751855820915),(1390,981902925864427635),(1391,1044962121573015718),(1392,614091105937023891002551746674),(1393,569518312461471699435135221875),(1394,106665178562719),(1395,1085496717980950733),(1396,9335079442422691332290),(1397,972895727683526770),(1398,139102919065757),(1399,129207382007947),(1400,9335115471769600155763),(1401,1974428),(1402,720663361822531719),(1403,127008761258150),(1404,581898014790542441863391010931),(1405,5050884560279532621497785340199026),(1406,1040450275608019079),(1408,8523413677836462268531),(1409,986405980030984307),(1410,16644972664),(1411,8634044614227690414194),(1412,15772115117),(1413,1026923531123097714),(1414,107214867447922),(1415,1058466323317743731),(1416,972895730904850567),(1417,8560329705972183711912),(1418,6863013051470286495859),(1419,68916815462319288170643570),(1420,932325396946477102),(1421,8523422700980246069390),(1422,1013410532143898771),(1423,9187505488733838868674),(1424,1058473471284396146),(1425,16108011676),(1426,14765236257),(1427,932341341542989959),(1428,1026941125591122120),(1429,120410080764051),(1430,113810125070481),(1431,123707340349593),(1432,1026941125121343645),(1433,1044962122311327951),(1434,1058466323519676623),(1435,864793389143949343),(1436,68312352552513623454531698),(1437,114363102224523),(1438,1058470171206344843),(1439,1040445877025063113),(1440,1121520566325100658),(1441,13825916982),(1442,1040428282691068039),(1443,981904029939548275),(1444,68916852351314832554958995),(1446,129207314800733),(1447,15772115119),(1448,1040455772629557383),(1450,8523364149785433104498),(1451,123160135164000),(1452,8486322025257252274310),(1453,1117019163707097185),(1454,986405979695497331),(1455,7932888173449789489298),(1456,8671010164368401842290),(1457,12654759199330011447313),(1458,873796744135131270),(1459,8412701699742960730254),(1460,12550840434),(1461,1008923428546551952),(1462,70730204160225930347012234),(1463,8412683685342639022215),(1464,118208238706835),(1465,1058459725174530187),(1466,71032915325061543570718834),(1467,8486488680436113793171),(1468,8338896712343852466290),(1469,824250001945419890),(1470,118209245339783),(1471,1040432681274695830),(1472,7158124910807975280774),(1473,113812541137055),(1474,596754805238559823592804253838),(1475,7933036814229268979851),(1476,8523413684433464967302),(1477,103367400765086945107173401),(1478,7637740263871517638790),(1480,968361341193633816),(1481,1040455773166624934),(1482,968380033428332691),(1483,69823804979453883109982342),(1485,279794095952418218034696757270),(1486,131957100298294),(1487,11437499272096421175334),(1489,1044962121573064870),(1490,1008889885924794401),(1491,128107534688406),(1492,12550529163),(1493,127008760782983),(1494,1040450275608436886),(1495,139102919409821),(1496,107214665932886),(1497,69823878766430177478303894),(1498,8412701699742423433355),(1499,1135043460572840025),(1500,963870386017198219),(1501,12953329823),(1502,571993285550394749589646360710),(1503,554662123266328911722218397792),(1504,1117015867454496920),(1505,8117522254519789093010),(1506,1121528813870399654),(1507,15101280346),(1508,1040445877024710791),(1509,129207784546474),(1510,12617969311018801094687),(1511,1008911880251637793),(1512,26296202859679909463449614),(1513,1121530461661241528),(1514,7600923336362504347663),(1515,121510733201462),(1516,100615985537177),(1517,4685801187111497316487635278512242),(1518,788217906391597191),(1519,788217906391621767),(1520,13893132430),(1521,873801141846098054),(1522,12550774923),(1523,123708816752797),(1525,71032952232065436533309608),(1526,8265019652512937033761),(1529,8523413693231168536710),(1533,8633796889857892687978),(1534,995415378779332754),(1536,1139539913509134509),(1537,1139539913509036205),(1538,96217938993287),(1540,1116978479696191577),(1541,15101018170),(1543,12953534522),(1544,1058470171138973835),(1546,96218006151313),(1549,968374537145409671),(1550,65289853522512868277403784),(1551,968374535937319057),(1553,99516541018265),(1555,12953305118),(1556,16107815019),(1557,1040455770549117063),(1558,8412728724089973784721),(1559,96768768532615),(1560,1085496717980590253),(1562,65289410557456870878118033),(1563,65289410719586457463455889),(1565,96768768655499),(1568,15436726319),(1569,65894353330339971014918343),(1570,614090803558139179633424580776),(1571,5030631863957386563715866889134251),(1572,16913276992),(1573,941344690761965702),(1574,1058472916629209118),(1576,71032804635591001771557038),(1579,13960241230),(1580,29319698144469983294652438),(1581,7600878300365559554063),(1583,990891434562527385),(1584,5679292590952196048860084468629521),(1585,8670983144970063831185),(1586,1139539913442287823),(1587,1044962118284271751),(1588,8670996655768946098318),(1589,1135020365459497041),(1590,873801144329126022),(1592,16174809152),(1596,7084369463005371957271),(1597,9150666051479267508390),(1599,1135043460975173737),(1600,932345739924988051),(1601,968374536943952011),(1602,58639654547857848767987850),(1603,932345739924988042),(1606,1121523314097250473),(1607,828762948898177171),(1609,1085468127255675049),(1610,8412557569709665673355),(1611,9150666047630171045977),(1612,8671005660219421614219),(1614,68917073748281861346967709),(1615,76171182126831493394571434),(1616,124806650757288),(1618,1026919682631073959),(1621,1085463728873529489),(1622,1058442131310518414),(1623,1135033562148757543),(1624,36573585072016539659739153),(1625,8412710711340798935190),(1627,86321931640977),(1628,8486322025807343861928),(1630,9298240006267967250602),(1632,1040432681274720431),(1635,8523364137141049614495),(1636,11437499272096421175318),(1637,1121521114201645228),(1638,15100739608),(1639,824246153117777944),(1640,1053941280395296874),(1641,1026919682631098536),(1642,87421711753363),(1643,15705358383),(1644,119857236893727),(1645,10551893412126692392977),(1647,1026919682631073948),(1648,8633913992243559088167),(1650,96217939026065),(1651,7896044219949998620695),(1652,1008893188151312417),(1658,10738720903),(1659,1135036313881682090),(1660,1058448728514551943),(1662,1008926175781453855),(1663,8265069173412978876431),(1664,56221766037669437796352171),(1665,8486213926217247629345),(1668,11437526291493953937430),(1669,12618117929805699014681),(1671,16913121327),(1672,824254950418817166),(1673,74962256293718159898493070),(1674,14462706763836066160646),(1675,1139541008456212510),(1676,6863017558368784269427),(1677,1085494518957334697),(1678,12550840467),(1679,74962256293718161173700783),(1680,12654858277971051143182),(1681,16107814959),(1682,1062978719373934731),(1683,7158165463545855164550),(1684,138553096355871),(1685,837748701635272720),(1686,3689740664197066539031),(1688,138553095315487),(1691,711631420401696798),(1694,16174923854),(1695,206716307021912),(1697,981890284366577728),(1699,240186664156269352916145717279),(1700,1058459723295211659),(1702,9297879675411924861062),(1704,6862846396840844943391),(1705,5132014189020592667226374608658569),(1706,1135020358949396495),(1707,16107659376),(1708,12482994207),(1709,8670996655768946147526),(1710,1008911879848984609),(1711,113643491624268673533354039),(1712,9150512907648506642489),(1713,117108727062681),(1714,1080962878159519856),(1715,111829881506892948957519927),(1716,93469629595694),(1717,1026919682966642856),(1718,15704391786),(1719,8523229028602338467990),(1720,833253902531109015),(1721,711654512695975969),(1722,65288156192370657376477319),(1724,8670956114573656211590),(1726,138553096355998),(1727,8855301930079440609313),(1728,990898031430934676),(1730,981890284365807647),(1731,1008893188419813409),(1732,279803768576604364068803043350),(1733,9150512885652569923662),(1734,1080983769819512863),(1736,871585959134056320822714048544),(1737,1135024764042879065),(1738,869293696008462448),(1739,8634085138376321482785),(1740,8634058125027579355278),(1744,16913317935),(1746,708167595791243854139286085654),(1747,15100788766),(1748,16913236116),(1750,8412683685340961185927),(1752,1022435325195247754),(1754,68916704772862491541774471),(1755,564568668072129022462250311874),(1756,16108011567),(1757,1040450275608486038),(1758,1058470170803527819),(1759,15705358510),(1760,69823878775441777262977166),(1761,4706083593994918287299230551261320),(1762,869295894964707481),(1763,16108044335),(1765,8043465011113440305175),(1766,1040455771018895529),(1767,8855401009271242760281),(1768,8855328947281171587153),(1769,1058460275534192779),(1770,824246703410520199),(1771,824254950284402785),(1773,113810125013127),(1774,87421711687819),(1777,5866767257255587995782),(1778,1058470170803470504),(1780,8486470663288825045142),(1782,932345738918355079),(1783,188030850195478),(1784,8634040080387332194393),(1785,7158178974346951868550),(1786,64986551913254707258335368),(1787,74962256293718160435437736),(1788,16913400038),(1789,16108011726),(1791,1040432681274704047),(1793,16913350886),(1794,126458871267424),(1795,16913318094),(1796,71032730817082911062605962),(1797,1008893188419747873),(1799,16913400042),(1801,1058466322848489614),(1802,932352336927637648),(1803,968376736571383955),(1804,12987016787981636984849),(1809,1085468127255666827),(1810,1058442681200550027),(1811,945838393240854617),(1812,1139542661952921712),(1813,16174759994),(1814,16175153258),(1815,132503634141215),(1816,1053968766440915078),(1817,16175153382),(1819,6862900444434688688219),(1820,16913318062),(1827,12987052816778924843040),(1828,13960339651),(1830,138553565913247),(1831,614076899472173896322188918918),(1833,68917073739274662092333259),(1835,1080987616432873584),(1836,702645114417717281),(1838,1013431426891710658),(1839,614090803558139176332473483398),(1840,5030631862747612108302154076405898),(1841,109412078436487),(1843,69823436044572409724002442),(1844,954879131560116373),(1845,1058470167984726155),(1847,581900130410798836606309752970),(1848,1044962122311065646),(1849,1135025314268897418),(1850,16913399887),(1851,118761685377159),(1852,8412701700842337722507),(1853,8043645194133748531233),(1854,8634085111984552419361),(1855,864778000343957537),(1856,8634085138375918829601),(1857,7932973748439779303562),(1858,571996609764109550677863374870),(1859,878307482668359705),(1861,16913400014),(1862,16913350862),(1863,7600923336367873310753),(1864,71031550081329411040329866),(1865,864776900563828769),(1866,1008911880251736097),(1867,1085463728604979342),(1868,65289927079803932852248712),(1869,3894655970672827581642032573849633),(1870,38385170497530584769603518378763608086),(1872,131956429406304),(1873,96723215973969593341706272),(1874,1950076232918024206),(1876,1425487),(1879,873804443132616861),(1880,1040455773166362759),(1881,16913121454),(1882,7158178969948368552070),(1883,936862535235281035),(1885,963857191877664907),(1886,13023694080804202479633),(1887,10588822942266880737311),(1889,1058466323519627465),(1891,8855446079355061403737),(1892,1589833896957722674),(1893,4766938247725361725835215040094342),(1896,581901641900173301612312649862),(1897,66196141653495613038526486),(1899,1040455772025577647),(1900,72543814259587258091184289),(1901,7932964730244871307328),(1907,15772114990),(1909,7674687795764153901192),(1911,936862535235395729),(1912,12986944724889504055321),(1913,284755528844462396549617623062),(1915,594282250333222840224126910603),(1916,16712073328),(1917,8855405529915917942896),(1918,9150449853955188408377),(1919,747675611052908593),(1920,26297162157928485549760526),(1921,8892357563211104788655),(1922,596756014607177867081553363110),(1923,1008911880251703329),(1924,571996610354788220889556443309),(1926,12618009843414642122777),(1927,8670902060383414247575),(1928,16711630906),(1929,12987052816778589241376),(1930,100617059295367),(1931,36574286124867380379582496),(1932,571997215260460432665081200814),(1933,1085496717980688557),(1935,106394769969700992501547040),(1937,8043600154838469697559),(1938,927828394523099279),(1939,1008927275696242721),(1940,9150449851754554531870),(1941,9150666030035837517881),(1942,136355548954703),(1943,136354878570616),(1944,1400672816600842272),(1945,824246153520488583),(1946,1425511),(1947,8412701699742826209419),(1948,1085491219147350155),(1949,111834013960417611940257874),(1950,8855365002463449587776),(1951,1589819052812550214),(1952,16913473648),(1953,9150296712868308394014),(1954,1139533861631492129),(1955,869294245697290393),(1956,131957100331066),(1960,136355549659256),(1961,1022573837773095336522956595222),(1962,16107405359),(1964,1008911880117485601),(1965,71032804604064704868483266),(1966,932345737978658880),(1967,1080990919330308294),(1969,1085458779393343534),(1970,113811735699591),(1973,131954281111616),(1974,1013427024885424281),(1976,16174735424),(1977,1425515),(1979,68915597837597185557201049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577967 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7408989231b49 0x388c7bb81fa898f 0x1b44b581bf0432 0xc241e481df098e) (w 0x77e0d182a1179e 0x2cf41238c9f0019 0x13dc1948b3b1672 0x16fc2d684c509a6)) (q (w 0x289c0ef82b10b6e 0xfdc4b184310982 0xf9c1f682fd0602 0xa8405f820515aa) (w 0x29401880f90552 0x77e0d180450832 0x1d0c1fb8a2b1aa1 0x65415483e707da))) (q (q (w 0x11401881df0832 0x3dcc3404205814a 0x12c4b58c69048f 0x19943a081eb14be) (w 0x66c48281990322 0x3d743a38159033a 0xac469344318346 0x10c61e482ed0862)) (q (w 0x3e40ef82050b82 0xaa402284190062 0x31ea260c0bf014a 0x10c426082850b8a) (w 0x6440cc8195040a 0xc407c81df0ee6 0x2fc15480450832 0x742022c0a505da)))) (q (q (q (w 0x24641fc84a90266 0x40417682911226 0x3e60d18045014a 0x77e1ec89b51259) (w 0x77a102c82b10f9 0xc44de829105da 0x11405281010052 0x16e44c641df8346)) (q (w 0x77c1f483f91b52 0xc41c8845d0522 0x11405281010052 0x109c62c40f981f2) (w 0x212a0efc86f1086 0x213407c42858b7a 0xa40188291137a 0xad402280a50202))) (q (q (w 0x2940808031005e 0xfd409940f9808a 0xad609685fe8553 0x223467c84319122) (w 0xe441b082571b4e 0xc1f383010052 0xc407c83ed005e 0x130602280a50202)) (q (w 0x40426083c70521 0xf9c18082fd008a 0xa42260c0a501f2 0x16e471c8c2f0aba) (w 0xfb401782570982 0x294080803101f2 0xd841c844c1808a 0x130401480310006))))) (q (q (q (q (w 0xf9c18080450202 0x1032260c0a501f2 0x131e21384c58ebe 0x1e9a269c5bd0709) (w 0x134c67c84c5025a 0x95c12980bf111a 0xf9c1808361005e 0xa401883910006)) (q (w 0x6041a182910726 0x40400e80fb0982 0xfb42db83c9008a 0x29407c8ad517fa) (w 0x20b426387c4898b 0x131444544c79072 0x2fc2db85bd098e 0xd84017825704a6))) (q (q (w 0xe4400183e70602 0xa441c980290062 0x3ec26081810686 0x3e456a8bfd07da) (w 0x1140528101003a 0x5dc09344c58792 0x1ab40bbc2970df6 0x2fc63f887d040a)) (q (w 0x351a263c877003a 0x33e408981af02ee 0x1f5c77f812d0f76 0x8c01788690f3a) (w 0x21dc41d85c30052 0x94c26284c71116 0xf241c8836104ae 0xc40178003003a)))) (q (q (q (w 0xc041f680290046 0x6041a183e707f2 0x3e42608ad517fa 0x114052810101f6) (w 0x270c1b984fa81f3 0xc1c01e83451222 0x6640ca819b033a 0x3adc47c80f70322)) (q (w 0xbb44738db503fe 0x106420a8045014a 0x3ee0d180f907aa 0x2f2c27d83831b85) (w 0x6640ca8ae10a2a 0x2aca0bbc1a30322 0x6064df811700da 0x5de1ea82ed02ee))) (q (q (w 0x94e76884b11711 0xd6c19e862f0a25 0x68c03b89611146 0xd0e3b88574867b) (w 0x2d94570850f1796 0xbb40368191032a 0x5da1a2c3d5014a 0xf540528345067a)) (q (w 0x1064072825301f6 0xbb402280f9082a 0xcf6455872282ef 0x16dc5e782230056) (w 0xc1c5e982970572 0x45c289856b06e2 0x2584451835b137e 0x94c1ea811300ee)))))) (q (q (q (q (q (w 0xae0d1804b05da 0x1b40cc819b0605 0xbb405f81770056 0x106420a8045014a) (w 0x68c07c80e501f6 0xac0c0819c8057 0x106407283d5014a 0x1cba015c2ed01f2)) (q (w 0x2d943a1812d059a 0xe441ad862d0322 0x29417680e50056 0xb3a015c0f90832) (w 0x95c44641778ae2 0xf5420c89b5005e 0xac07b860905da 0x3e420a80a5008a))) (q (q (w 0x142c59341818346 0xae61b1857484a7 0x16f4281886704d2 0x18244da82531382) (w 0x35f40d183d505da 0xa41c8802f01f6 0x33e407c84150832 0x11401580f70302)) (q (w 0x171c0c1402b814a 0x26341fc86fb0552 0x106420a88370c12 0x3e4052804501ee) (w 0x3dc304898d0b72 0xac41b80a5008a 0x3ee07c84150832 0x16fc638860b10f9)))) (q (q (q (w 0x4fc447861d0f3a 0x66465c404f809e 0x19bc75a84b519ee 0x13c35741819da2) (w 0xbb42e381810226 0x13c6c087a88303 0x2dcc488404f8d5e 0xfe40c0804f0226)) (q (w 0x235a027c83707ea 0x26340ff838906b6 0x20dc176804f0303 0x3604705404f8e46) (w 0x16e40c04253979e 0x3ec0728253009e 0x29402282ed017e 0xac41b83f507f2))) (q (q (w 0x13e07c84150832 0x159448885b911ad 0x105405282ed01ca 0x33e446c40fb81f2) (w 0x4b443b87bb0303 0x27bc1dc87231076 0x11407d80f7009e 0x44a129c0f9014a)) (q (w 0x6c38342cd9396 0x1ae445085490037 0x14cc0898cf90b7a 0x21d414e80188607) (w 0x214c3fa87530d9e 0x17ac181871d0f2e 0x2fc24f86590bc6 0x14cc16688988607))))) (q (q (q (q (w 0xc0c44e83910a5e 0x60467e42cd8052 0x16dc1668713108a 0x27bc1c983b904a6) (w 0x29402280fb01ee 0x13c07c84190056 0x1d1c2de8a5c81f7 0x24420c0cf4501ca)) (q (w 0x3e407d818101ca 0x54c3634181814a 0x4d46c342538e22 0xfe407d814d0302) (w 0x1064015883707ea 0x13c47580f9082a 0x345a015c0f90832 0x127432c85e3027e))) (q (q (w 0x262c2408e0b153a 0x28e423581c5033e 0x12d408984650a26 0x1b145b980431cf2) (w 0xe4c4de804b06ae 0x1452027c1a31466 0x239c0278191032a 0xd5c51980290a22)) (q (w 0xac1ef83d3137a 0x11405282ed017e 0xae0d180f90832 0x13e3b98b931259) (w 0x144401583df096e 0x3e4176841907a6 0x26cc33340fb8346 0x1064176851101f6)))) (q (q (q (w 0x68c01580f907a6 0x3ec1ac804e81f7 0x3e41ef802b096e 0x26d41488e30809f) (w 0xf4c05282ed009e 0x3ec1ac87731726 0x3e41ef802b096e 0xa446f404f8346)) (q (w 0x6066cc821a81f7 0x260a166c02b0a95 0x13243b98e671472 0xbb420c84150bce) (w 0xf544da89668607 0x106420a85e70056 0x68c07c82ed059a 0x12dc36c8566868b))) (q (q (w 0xd1425b84db0aae 0x105417682cd0bce 0xb3601580f90832 0x2d621a2c4b71215) (w 0xd140e5806d1b32 0x20dc18087eb156a 0x25d45cb81ca868b 0x26343ac87a9005e)) (q (w 0xbc07b87eb068a 0x2941668045156a 0xfe4180802b096e 0x105420c883707ea) (w 0x6020e5c04f01f2 0x13c20c8dbf00da 0x12dc07c81cb1726 0x29fc71843458056))))))) (q (q (q (q (q (q (w 0xc04052834506c2 0x13c20a8419106e 0x12dc07c81cb1726 0x5dc59941cb8056) (w 0xe4454280470676 0xd1617685e70992 0x1b40218177172d 0x10544968003068a)) (q (w 0x72c1ea81170056 0x11417680f90832 0xd160968f4882ef 0xf541768117126a) (w 0xb34015804f02ee 0x5de07c84190396 0xb360d189b50521 0x106405280fb1c61))) (q (q (w 0x5dc181802b009e 0xae07c81cb07aa 0xbb40148e671c61 0x13e07c8415014a) (w 0x13c46f8db7071d 0xac07c841905da 0x17141e0404f8346 0x13c01480fb8b76)) (q (w 0x13e17680a50056 0x12a40bbc2a903a1 0x68c176891907f2 0x3e420c804f071e) (w 0xed4333404f8056 0xc0e25a89be8397 0xdce1ad88bb0721 0xc0c0cf81c509c5)))) (q (q (q (w 0xd6c1b983911316 0xf541fc81db0396 0x13b41d789190952 0xbb42dd85c10b8a) (w 0xac07c8419082a 0x114027800301ee 0x2d620e5c1a3014a 0xf5425b85c10ace)) (q (w 0xe3c0238919076a 0x72c5b9806d1366 0x1064015804f0006 0x68c176804501f2) (w 0x24641fc81768057 0xac72681a305da 0x294488404f8b76 0x51c20c8a7881f3))) (q (q (w 0xa4407c806b071e 0x13c01580a50b76 0x1ac30686fa809f 0x16ec2e08e4f01f3) (w 0x3bc15080a505da 0x72027c02b009e 0x7da0bbc02b01e6 0x24ec10c84bd037e)) (q (w 0x2ed41f341cb80ea 0xca20fbc1a305da 0x7dc17e83011db2 0x3c3c26181470396) (w 0x29417680751702 0xac07980ef009e 0xac6ee81d08397 0xc0c4c681f68607))))) (q (q (q (q (w 0xac079804f014a 0x294299865683ef 0x72c089802b01de 0xc0c03581f68607) (w 0x374c33341f78056 0xc0c0e5802b03ee 0x7de14b828c8397 0x5404681650dd5)) (q (w 0x189416a8991043a 0x1041c3840b0c8e 0x37c1e480bf0612 0x10a45c681130332) (w 0x2d940fb815f02ee 0x1dcc6678f5d05da 0x106052802b01de 0x24a402084e50921))) (q (q (w 0x3bc3b98b8d0226 0x102a020c0a50056 0x194184801516c6 0x2fc020838d0712) (w 0x10a45c681130792 0x2d940fb815f02ee 0x1dcc6678f5d05da 0x106052802b01de)) (q (w 0xee424f8ebd0029 0x57c0fb80410726 0x3d745b281130852 0xbb45c68773199e) (w 0x5dc01580ef014a 0x16dc6c940418396 0x5841c9849f0da6 0x51c1fc890683ef)))) (q (q (q (w 0x1ac2ca83e717fa 0x16fc348840c851b 0x7dc32889270792 0x7de150807b051a) (w 0x16e437d8b2d0d5d 0x7da146c02b0396 0x5dc06f804f017e 0xac07980410396)) (q (w 0x72c7b8828d014a 0x10602781cb1586 0xfc404a81970155 0x17ac30b810504fe) (w 0x212420685af0c8e 0x1d141e480bf0d22 0x1b243e38299107a 0x11745fe40958f1e))) (q (q (w 0x164c0278a448157 0x2560278041012a 0x12dc2a282091711 0x14b4422811707aa) (w 0x106422d835b1086 0x1f1c04a801d01e2 0x13c01582ed0f1e 0x8245cb40958082)) (q (w 0x416020802b01e2 0xa4420683931479 0x2fc00e80fd0da6 0x10402780a50792) (w 0x127c09c8c0882ef 0x6b46b441978ca2 0x65c48d82810922 0xfd41e98361008e)))))) (q (q (q (q (q (w 0x26d41d5838307f2 0x65e0d182ed0726 0x1a4c0e5c4910225 0x2fc25b8105032e) (w 0x5dc20c80f1014a 0x7fc71841058056 0x4141ea89b5022e 0x5dc07884150832)) (q (w 0x68c01580a505da 0x1df2082c0950b7e 0x1ae2082c1050082 0x31c402081050b7e) (w 0x2542df8176820b 0x6544e18910832f 0xd6c0cb80f10322 0xac05282ed020a))) (q (q (w 0x44c0d78b9a820b 0x2e445c6872b0c62 0x2fc32b8edb0aca 0x3c402080a505da) (w 0x251a0cbc4150056 0x2e5c19d8bbd1db2 0x3cc414041f79666 0x2f4c09c898708d6)) (q (w 0x61445282bb1cd2 0x2ef44e7894710ce 0x2acc1ea839300d6 0x15ac1ea8a8504da) (w 0x17540d681f7096e 0x2fc49684c903fe 0x10402780a505da 0x65c035841501e2)))) (q (q (q (w 0xd3c02381a30056 0x41404a819706b6 0xc041a583e6820b 0x249c6c9840c832f) (w 0x5dc2db8f1f0ca2 0x1c4018838f0726 0x254082801d01fa 0xac05283c9017e)) (q (w 0xa7435640958082 0x1b244228849112e 0x170c0bb86d30f1e 0x7402783c9017e) (w 0xfb412b85c70082 0xc4017809506ae 0x416052804101fa 0x16fc02781771311))) (q (q (w 0x51c017804f170a 0x29402080fd00e2 0x26341c741f78056 0xac038804f03ee) (w 0x29402080fd0062 0x2114296884283ef 0x170c027817703ff 0x51c0b881f7059a)) (q (w 0x3f403881050d0a 0x25402080a505da 0x16f448841058056 0x5c601580f1014a) (w 0x5c40358bbb028d 0x2560158095020a 0x66c0cc819d162d 0xbb41ab835b07da))))) (q (q (q (q (w 0x25407080dd014a 0x72a082c1a30056 0xd84023806b16b2 0x2484126857482e3) (w 0x5de0d6830909b2 0x22940bb8b6b0fd5 0xfdc1e4821b1276 0x1bcc1b0804700d6)) (q (w 0x51c0b5816302e2 0x7406e804f017e 0x1ac1f383ed0082 0x254070819706c2) (w 0x5c608280a50056 0x5c41ac8b8d048d 0x29404a80dd020a 0xbb45b340958056))) (q (q (w 0x3342082c1a3012a 0x6740ca8de51ee6 0x1d4035819b0332 0x29417681050052) (w 0x2e22082c0950056 0x5c602083910052 0x221a0bbcf7310e1 0x16fc34081df00d6)) (q (w 0x21c20cbc6671ee6 0x3d020e5c1df0b6e 0x58c4a341df8b6e 0x1bb42138a3e83ef) (w 0x14b40ef81f70df2 0x27d45c683930396 0xac1e480bf032e 0x741848095009e)))) (q (q (q (w 0xc420c80a501fa 0x16dc4ad40fd8082 0x714589854f18f6 0x2cf46de82690342) (w 0x21ec0c881f10eae 0x3f41808a730962 0xfb41f382fd12c6 0x29417684190062)) (q (w 0x3f608280950082 0xe44014806b0329 0x3f450a80a502e2 0x2941c5802b012a) (w 0x25407e8a150226 0x3f453840298056 0xe42082c02b012a 0xac082802900e2))) (q (q (w 0xaa2014c0fd012a 0x22f466f83e907f2 0xa40a6802b00ca 0x6640cd804f0e8e) (w 0x68c05282ed033a 0x2945c68f34809f 0x29cc12340958056 0x6440278b89070e)) (q (w 0x2e3404a863105da 0x10405281950056 0xac014814d028e 0xa40a68cf4809f) (w 0x240c44640958056 0x13e04a804e81fb 0x13c014814d126d 0x2abc49640298056)))))))) (q (q (q (q (q (q (q (w 0x2abc5ac81f10052 0x1b401480030542 0x105c21d86188057 0x171c015404f8346) (w 0x1d82015c06d009e 0xac44640958052 0x40407b8029155e 0xae2e382a10006)) (q (w 0x434082c1790261 0xa8400180f70056 0x4361f582d88057 0xa84001810501ed) (w 0xb741148716820b 0x8bc38b417182f2 0x5e416e8171001a 0x414059810b0056))) (q (q (w 0x68c150800301ee 0x5e415b8242801b 0x371411e89988057 0xac6b881a302f2) (w 0xc07b8179001a 0x8142ce400d8542 0xc0423f810c8057 0x42e0d18306820b)) (q (w 0x11e20b8c1a31185 0x68c20e41978346 0x72e0d189188333 0x29220efc1a31401) (w 0x68c34342098346 0x8be0d186188453 0x209a11ec1a30891 0x68c00842438346)))) (q (q (q (w 0x1e0d180068023 0x220a123c1a3163d 0x68c23d426d8346 0xaa60d1876e851b) (w 0x2dba15dc1a30c91 0x68c56342ed8346 0xc1e0d18a6a8607 0x2ca21b0c1a31635)) (q (w 0x68c5b343738346 0xfa60d1874a876b 0x2ba21f5c1a31261 0x68c48b43ed8346) (w 0xfde0d18c2c87e3 0x26d2205c1a31225 0x68c1a944158346 0x105e0d18cb286a7))) (q (q (w 0x370220ec1a319a5 0x68c59844498346 0x11e60d1851088b7 0x356a1a4c1a30691) (w 0x68c52d447b8346 0x13060d18e528923 0x21fa261c1a31615 0x68c64e44c58346)) (q (w 0x134e0d18a6e898f 0x5f21dec1a30779 0x68c0d5417d8346 0x4260d181088357) (w 0x325226dc1a315f5 0x68c37f44fb8346 0x149e0d1893c8a23 0x35aa054c1a30151))))) (q (q (q (q (w 0x68c473454b8346 0x15760d186c48a9f 0x36b22b2c1a30bad 0x68c0d9456b8346) (w 0x164e0d18ca48367 0x3c122cac1a31cf1 0x68c78c45ad8346 0x17560d188888b5f)) (q (w 0x3c0a2ebc1a31e6d 0x68c4d645e78346 0x18260d18c688c0b 0x25fa306c1a316e9) (w 0x68c37846198346 0x19260d18c508c5f 0x3d6a337c1a31691 0x68c2b046818346))) (q (q (w 0x1760d1805c8ac3 0x11820fdc1a303f5 0x68c2c644618346 0x1a1e0d18bb28b1b) (w 0x2142115c1a30455 0x68c6a9468d8346 0x1ad60d18bda8d23 0x121a1a0c1a30681)) (q (w 0x68c20944878346 0x68e0d1848a8827 0x3422137c26f133d 0x14f469b448b8192) (w 0x37ba362c1131ee6 0x36ea363c7dd01a6 0x2ef2368caaf0052 0x1ffa36bc68701d6)))) (q (q (q (w 0x91c36846d98b72 0x1bae4aa8708848f 0x191451a80bf01a6 0xb9c12785690cda) (w 0x2fc4aa46ef85ca 0xb0e1618aa08de3 0x4d2379c1ad123d 0x2cd423c4135851a)) (q (w 0x1c3e5a787a08dff 0x1c6e17282e7138d 0x28440858401141d 0x1006258886515ce) (w 0xd5c368831d0dfd 0x1e8409687088dff 0x1cbe1ef89d68e57 0x1f84375c12d0dd5))) (q (q (w 0x1d161ab83728e83 0x1d2e36c85330fe9 0x6ec12b47558eca 0x1fd429987648ebf) (w 0x1dbe25886488ec3 0x13e23bcc5bb0ffd 0x16ba27cc2e505c2 0x16be25886d1129a)) (q (w 0xd5c1f58ec30ecd 0x14bc3f6476787be 0x1e4636c87f50f17 0x2a0a3d4c3e513ad) (w 0x2d944ae47af8af6 0x2aa460889550052 0x28c3a047b18962 0xf943a047eb93ae)))))) (q (q (q (q (q (w 0x15e23a0c7550052 0x304430d87410fd6 0x1f643aa84b11552 0x14b43f887910a62) (w 0x19b438d86d90fea 0x1fd429687f10e1e 0x1fc2387c7550db2 0x2d3c3f8471b8a5a)) (q (w 0x1d5436c87f50a5a 0x2fc0788dee8e83 0x1f8409686eb0e12 0x1fc40398321137a) (w 0x27ac37787dc8dd7 0x1bac30d806d06b6 0x1d043d0852d0fe2 0x1e443aa86d90fea))) (q (q (w 0x1c22375c70f0c8a 0x1d543638def0de2 0x1f82363c70f0c8a 0x26f474880eb0e56) (w 0x2c3aa82df06c2 0x1bbe3c886c7063a 0x1f9403ec07d03bd 0x19c38486991c32)) (q (w 0x1fd416f86ef00ea 0x1c3c32a87550db2 0x1b1c3688425063a 0x23dc38446ef8f22) (w 0x1f9435f89a90096 0x10fc223843906d2 0x1bbc25b85050b1a 0x1bac36386d1063a)))) (q (q (q (w 0x1d543c884c90db2 0x1f621b4c70f0bc2 0x1fd41b4843f8a62 0x2aa430d43698db2) (w 0x12c43aa86ef1822 0x1fd421f879106d2 0x1b643fa871b0db2 0xda4513878486d3)) (q (w 0x20745548190887f 0x12c41ab8a730866 0x14b43b287f1037e 0xda43c282df0a66) (w 0x1fd429887d90f16 0x8cc10c44338db2 0x126623584988467 0x1fb43b287b10fe1))) (q (q (w 0x1c2429785330a5a 0x1b643fa82df025a 0x10cc3f0843f0f42 0x1b643fa85310fb2) (w 0x10ce36c87f485bf 0x10ca21fc0750ea9 0x10fc3ec858d8a62 0x10fe1b4878511da)) (q (w 0x286c34c8ddd0c35 0x1ef40a681610386 0xda43c287e50542 0x24dc6f6861a8bc3) (w 0x1b1e1b487851436 0x249c3288a230865 0x1a6435f84290812 0x1784363816502c6))))) (q (q (q (q (w 0xb94170858d0fb2 0x10fe3f2843f0fba 0xac45bf85bf0ec1 0x2fc21487fb0d7e) (w 0x1f746f7840909f2 0xda43c282e505c2 0x102621f86e285c3 0x116a020c04113ad)) (q (w 0x824231443f846e 0x116c146835d06a2 0x1b4413689148413 0x13e65178c6c86bb) (w 0x2dfa219c52d0865 0x139c6d8859d052e 0x1b445d1842516e6 0x17860df8b93063a))) (q (q (w 0x2dcc3fd8db109a9 0xc743688ba30bc2 0xb842c687d91726 0x19b433486450cee) (w 0xb94173824d0ad2 0x1d940df87e505be 0xda43c287910e96 0x4fa16fc4330fe2)) (q (w 0x18942f182d50c7a 0x7c474e8c3a85cb 0xb8460d80ed0c36 0x2fc14b82e50c8e) (w 0x56416f892f1982 0xa843de84090e12 0xda43c281bf0fca 0x1fc43c8874b0eca)))) (q (q (q (w 0x10dc11742df8866 0xb7a117c31d0da2 0xf9c12142df8ef2 0xaa455a82e185fa) (w 0x12c42e285c11ebe 0x16ec002800304ae 0x3d7c2178ab485cb 0x2e2412b85c50b76)) (q (w 0xe3a173c2e50962 0xd7c3b8850f0426 0xbec17e895b11fa 0x16ec21785010cea) (w 0x21b40e985c50b82 0xb942588b8904ae 0xbf412142e785ce 0x147c29185c10552))) (q (q (w 0x12c42b9857904e6 0x1acc12b886d03a6 0x170428f82a884e7 0xbf41ea8b390b26) (w 0x95c43681d30962 0xd0a1b4c2e704e6 0x1d4421084f50512 0x9cc1b483e70216)) (q (w 0x12c43598bcb0c1a 0x3c173886d04ae 0xbec4ad42738016 0x2a443ab87510a02) (w 0x21ec6f28259153e 0x12c40078273008e 0xb9c12b886d03a6 0x6942dd89e684e7))))))) (q (q (q (q (q (q (w 0x289c0c781f504ca 0x74c258850105ea 0xb9c0df82e510da 0x17042e2827304ae) (w 0x1d5c132818e8687 0x1dc447e42f985f2 0xd7c30687510d6a 0x1acc5398bcb05d6)) (q (w 0x9cc17c85c10686 0x95c43682e505ce 0x170412142738962 0xd7c00583e70b76) (w 0x29cc0858313062e 0x9cc17484b11796 0x63c1ad8a0a85cb 0x67c63d85010066))) (q (q (w 0xb9e17484b10a56 0x1acc1ee83d50b8a 0xbf41398bcb14e6 0xbe62e084b105ca) (w 0x14041448beb14c9 0xb9c0cf841f18f6 0x29cc35985c50a56 0x9cc1748bcb0c1a)) (q (w 0x12c4172875705fa 0x3112173c2f90b82 0x14ac65e8217033e 0x9941af83870b8a) (w 0x29cc35982e70016 0x1d5c17e82731796 0x16ec2e084b105ca 0xc4c1a6810a833f)))) (q (q (q (w 0xa4c134421785d2 0xc8c1f1819c85cb 0x90c39b8c4313ce 0x85c07f82fb0b82) (w 0x16ec13982e90962 0xb9e0cf887b008e 0x340420e81a308bd 0x1704132825f188e)) (q (w 0xe1c190881301f6 0xc043ab80ff0b8a 0x21ec02382e705fa 0x67c13982e90962) (w 0xb9e2e2895a81ff 0x3fc28485bb0602 0x96458942f9833e 0x9a21a1c4b10342))) (q (q (w 0x2c841a18de50372 0x68417243438962 0xd0c19a85010dd2 0x68462242e58962) (w 0x7cc17289e70ed6 0xc8c1f18191085e 0x17041218c430832 0xba4258810b0a3a)) (q (w 0x3fc28485bb04e6 0xb9a172c2f9033e 0x3fc28485bb05f6 0x17042c842e7833e) (w 0x9c451381c50342 0x2cf419085bb0426 0xc7447e810b06e2 0xb9c17285d50962))))) (q (q (q (q (w 0x3fc284827305d2 0x16420e2c2f9033e 0x31ea138c1a109ee 0x23f426e827109b6) (w 0xb94347831d038a 0x80417c82e70216 0xba40cf85bb01fe 0x8ca07fc4b104e6)) (q (w 0x3774399419f836a 0x16720e2c2db1e66 0x11dc25542018976 0x9c61fb84aa8467) (w 0x642139caf10591 0x59460f42e587c6 0x12341fa841685cf 0xb7c30b809a85f3))) (q (q (w 0x1a5c0a787068137 0x1b0219ac6890d7a 0x2fb21a1c70b1d0e 0x58434d435f8026) (w 0x103a1b4c7e70f7e 0x11b4547430d861a 0x21e2204c2df08de 0x12c44f3441781da)) (q (w 0x10de624884a8867 0x13d6391815302a2 0x2eb227bc15b1321 0x14264a8810b0c1a) (w 0x254420f8afd05c9 0x143e2dc8eb285cb 0x112443685a50552 0x2eac7588b6112ae)))) (q (q (q (w 0x12c40018afd0646 0x27c09c81d08a3f 0xdac0c883e30af2 0x2f2c290887b06aa) (w 0x12c44a888570a12 0x2de4121436b8a3e 0x148e258800b07c6 0x183428483d5083d)) (q (w 0x147438b43d592a2 0x21ec1b88b3d0a13 0x148c0c8804703e2 0xf545e5851f12a2) (w 0x1424286451d8962 0x26fc1aa81f106c2 0xd5625883d51796 0x64417283e30b41))) (q (q (w 0x147c4a8851d06aa 0xdac25883d51796 0x32e16f80ca85cb 0xa0400e80bf06c1) (w 0xb5430e891b0e2a 0xd56025820f041a 0x153c24f82231151 0x10ec47c88450726)) (q (w 0xc74212844102e2 0x34c367801d1b76 0x1fdc16980bf018a 0x184c455436b8f2e) (w 0xd541b583d5827e 0x3cac3cb82070cce 0x2b32169cdb905a6 0x15d202ec05d0b16)))))) (q (q (q (q (q (w 0x3c321aac24d0af6 0xdae2f8867b06f6 0x142624f87631281 0x211228ecc8f1a31) (w 0x148e23584751c8e 0x95a2b9cba715bd 0x77c19c43238646 0xe441c4841b00b6)) (q (w 0x147c01783228837 0xc8e18e8504805f 0x141636884470acd 0x5ec74c81d90241) (w 0x9ca0bdc0ad0882 0x1bd443b83030a42 0x76618082fb0fee 0x21da139c92f0225))) (q (q (w 0x148637a851f939a 0x31c367458b87ca 0x31e4228159104a 0x6622c6c0a70a41) (w 0x163416441998622 0x72c24e88448b23 0x29d403b449d8726 0xc4c51983b3093a)) (q (w 0x16860058013000a 0x16842d2c45b0de9 0xed41ed80a508d6 0x113a2d0c01308ba) (w 0xe1e76b81bf070e 0xf242d084ad1d91 0x199c55e89d71c12 0x162c3da824f0016)))) (q (q (q (w 0x6b426f88628b43 0xa0c01f84ad099e 0x174c2ee81230ad2 0x17bc2f88309084a) (w 0x34c52c8f0114be 0x55c2e48844807f 0x1401f812391c2 0x209405083c90b16)) (q (w 0x2944aa871d07c2 0x1704763403f8d56 0x53c55d8a5f10ea 0x2f420a7c8250d9e) (w 0x53c01f82970246 0x1c7406983c90d56 0xf8441280a512aa 0x1824302892c807f))) (q (q (w 0xf6c01f812380ce 0x11741da403f8026 0xcec0d684e0829f 0xc4c0d8838f1242) (w 0x11941a5810b0656 0x24b44c08633029e 0x13430485d1096e 0x48c355803f0096)) (q (w 0x162c3a980910026 0x34c1ed83c906ee 0x209405289550e3a 0x299a01fc2df07c2) (w 0x21ac55e83571c52 0x162c49784b50796 0xfa026c0a5014e 0x1e5c2c587b5049e))))) (q (q (q (q (w 0xfe05382c9009a 0x13630489d31465 0x2462d0853d10c5 0x48e4db803f0226) (w 0x28cc4c8890d0939 0xa5414784d9052e 0x12d4235879714ea 0x382455e812300ee)) (q (w 0x143e886670c12 0xf6c052800b0026 0x26dc01f8113014e 0x1e5a03bc6ab0b16) (w 0x44c03b82a10122 0x199a03bc9b7007e 0xc4c2d24091807e 0xd5c7048a33096a))) (q (q (w 0x26dc03b854f0122 0x2c00983db007e 0x9ca01fc5210b16 0x23da03bcdfb1a46) (w 0x1e5c284836b06fa 0x3b1c0a987d10542 0x1c7440886cf018e 0x42a048c845104a)) (q (w 0xa342318a2907b6 0x3be464b40c78026 0x4fc1be85088247 0x53e06988d102b2) (w 0xdec1be8d21081d 0x35920d8c0d30a12 0x49a15bc2b70566 0x31c0bc803d0666)))) (q (q (q (w 0x79415b86f5015a 0x55c3558235042a 0x48c0a787d10362 0x209438e8811035a) (w 0x37ec2fd8091108a 0xfc6918113101e 0xdec24c8462818f 0x53e206840f0792)) (q (w 0x185432286550246 0x93c06980c70506 0x209438e87b51022 0xfc2c885fb108a) (w 0x36403b40c78b16 0x17ec04880c70f2e 0x1482048c58d007e 0x2092048c09107c2))) (q (q (w 0x37ec05f868b0d1a 0x5a444e40c7807e 0x21d4288832b0402 0x4c43b85b708fa) (w 0x204429d880f0ea6 0x1bd433b8091007e 0x40c0638cc91236 0x1ed43cb82990b16)) (q (w 0x29428f41238b22 0x24437a8123028a 0x35c4c986f48247 0x24409186cf02f3) (w 0x163403b41238fa2 0x6c6048803f01d2 0x2114763814f1049 0x191440881750d1a))))))))) (q (q (q (q (q (q (q (q (w 0x31c66486150caa 0x1b3c14e85910f6a 0x37ec09185c310ea 0x1e5c2c58091007e) (w 0xaac291414f8362 0x3ac231882510ee 0x185432a814f014a 0x1b3c063829d1992)) (q (w 0x1e5c2c887b50b16 0x6c409185c310ea 0x35c0b640c78122 0x2440d88123018e) (w 0x48e0df8b7a818f 0xf24141824d12b9 0x16cc3458671035a 0x185c3cb86cf104a))) (q (q (w 0x53e32889270cb2 0x28fa0b6c0eb05c9 0x21120bac8251b9e 0x209434581751cae) (w 0x240c184831d029a 0x31c005880f16da 0x3bc20bac12302f2 0x53e41286cf029e)) (q (w 0x5340ae8c150d55 0x3fc0b68845029e 0x4c00281750f62 0x48c0bc86cf018e) (w 0x161c2458874829f 0x97c32385750c2e 0x20940d681ab1e1a 0x2fcc0318cad0462)))) (q (q (q (w 0x1e641cd837b02da 0x1b3c0028811101e 0x53c091879702f2 0x338424541758926) (w 0xbc42db88750f62 0x3c34323861710ee 0x1a4c184831d104a 0x4c002817500ea)) (q (w 0x1e5c0bc86cf0016 0x53e0a783930246 0x53e0a785fb1089 0x3ac2e7850b0af1) (w 0x2d644aa80a50146 0x37ec49680751902 0x3c32052c005029e 0xa6418484f70be6))) (q (q (w 0x53e08987971712 0x53c13282b9127d 0x59c0b287d10d56 0x2acc7b986cf000a) (w 0x5b441281131a46 0x199c07f884502f2 0x1bd406380a5111a 0xf740588404829f)) (q (w 0xa7450682170af6 0x2b9443a845105c6 0x126c43b846b0b6e 0x1bd433b800b0026) (w 0xc2478689270ca2 0x1b3c41280051712 0x5b46e78a1b0f2e 0x31c0bc80ff108a))))) (q (q (q (q (w 0x57459686aa8163 0x21140a786f50162 0x199c5598d2301fe 0x31c0528113111a) (w 0x21da052c1790d9e 0x2a22058cd7f0b7a 0x2fc34586691e76 0xe6c7788ef30ca2)) (q (w 0x348c6fd811319ca 0x209424983cf0d9e 0x17ac63082d4829f 0x1f4432382990c4a) (w 0x1e5c0b384eb1de6 0x25546408903017e 0x5e436780c7106a 0xb5414f858082cf))) (q (q (w 0x191c32086250ba6 0x17f4339818d003e 0xe8c1cf86270bf2 0x16dc43a417585be) (w 0x1f4411181751962 0x11bc23688770b7a 0x44c7b9853d012e 0x214c3a986ab02ce)) (q (w 0x20946e783cf0d9e 0x294058814f06ee 0xb7c063883502f2 0x5e4058814f165a) (w 0x2c60638835014a 0x21da0a7c29909ed 0x5a40a2809d121e 0x27637a80b1108a)))) (q (q (q (w 0xe341b0834d1259 0x1d43a7888c8163 0x3ac1a483a90162 0x59e1d382be8163) (w 0x126c43b846b0b6e 0x6e427b86230caa 0x286c14a8297030a 0x36ec0538a95084a)) (q (w 0x1aac089888d1496 0x5e4367806500ea 0x2c453a88450fa2 0x52c150809d01d6) (w 0x3cea0bac09d01d6 0x18e4334838108b2 0x21141cd849f0ca2 0x23ec72b81131022))) (q (q (w 0x18c0a684250612 0x107c21185ab0096 0x29c5bf88ed1436 0x348c6fd80770226) (w 0x294063883502ea 0x51203bc09d01d6 0x5d604e80eb1cae 0x62210bcb710139)) (q (w 0x1964118c6170bee 0x16dc44e849f04bf 0x1f441cd829910ee 0x53437a8b9513d2) (w 0x93c0ba8845042e 0x14ec08985170f6a 0x144088d231852 0x214c3a9800b0026)))))) (q (q (q (q (q (w 0x27405281790d9e 0x27620bac0770f2e 0xb5437a816512aa 0x5340ba809d01d6) (w 0x1b3c03b87970532 0xf24564417982f2 0x25544468a4b172e 0x1f440bc861d0cd2)) (q (w 0x5d404e80eb000a 0x1dc3cb80a5049e 0x5e45ca86f482f3 0x7641e34179813a) (w 0xb3c285891511ca 0x292c5cb80a70162 0x52c446866700ca 0x29406380050a6e))) (q (q (w 0x5d403b809d01d6 0x1ed40bc814480cb 0x19604e80eb00ca 0x140c2d4881907f9) (w 0x21cc1328b070aee 0x12ea03bc3e315d6 0x6bc245409d8616 0xedc054808a814b)) (q (w 0x203c191892c8153 0x5d616f86268163 0x17420bcc2df0b99 0xb7c04b41af85be) (w 0x616f8000812f 0x4ba0ecc2df134d 0xb7c00c412f85be 0x85e16f839e8033)))) (q (q (q (w 0x9fa155c2df1a59 0xbc408942b9849a 0xbc6036865685bf 0x3203cc2a100f1) (w 0x124c5d2400d8016 0x4360868bfc8617 0x22c20e2c2a10389 0xa84727433382a6)) (q (w 0xd2e15084b88693 0x292a17fc53705fd 0x11a21a6c6d1168e 0xdae1ac88ad0052) (w 0xc4c1bec5d70df5 0xf6423c838187e2 0xe7e007835908d2 0x38e21d3c5190225))) (q (q (w 0x1b41cf83a70902 0xd64232800f076a 0x1e603c87d0873f 0xe9e1ac800f0769) (w 0x199c4ad8ad70e91 0x11424083a700da 0xd642328469073e 0x44a022c2fb06d6)) (q (w 0x1141d3806d1eaa 0xd4c1be4045873e 0xfcc1834045808a 0x3c18e86d1022e) (w 0xc1e0228b03022f 0xd64005840716b9 0x17145e74353808a 0xc1c0368dbe86d7))))) (q (q (q (q (w 0xf4c23086fa860f 0x2b4c007838d082a 0xc1c1ac8353003a 0xd4e5d483b4860f) (w 0x157425a811716b9 0x1141ac800b060e 0xa8458a824a822f 0x3c03683b4860f)) (q (w 0xc4420d439f86b2 0xd64007846105f6 0xf1e47a83888753 0xc1d48029038d) (w 0xd640058b5d008a 0x2c0c02241c7808a 0x14140c181368797 0xfcc57781cb096e))) (q (q (w 0x24541d4805b00d6 0xf2c4f586d106ba 0x3c37d839f038e 0x45c02282a106b2) (w 0xd640078352822f 0x12441e34117822e 0x11941828029032e 0x2c0078b5d08d2)) (q (w 0x11608b804506b2 0xfe412a8a4f0241 0x12441be411787e6 0x2a7408941838622) (w 0x1c8c0ab884a838f 0x382c57682558d5e 0x5341d3806b00b6 0x160a143c287060b)))) (q (q (q (w 0x16c18282870b92 0x1e0a143c3a700d6 0xcdc78080bd0126 0x1c8c11183c90612) (w 0x12942e4846909da 0x4042e285c10942 0xd640058003003a 0x12c1cf8113008a)) (q (w 0x397423b828700b6 0x11d4238800f0816 0x27dc1d3806b0bda 0x3c2f68e5d0816) (w 0x23d42ca409386b2 0xe9c1ac80290712 0xd6423483d30306 0x60e1cf8dbe8203))) (q (q (w 0x1140c183811571 0x4040058b5d073e 0xd64234846507ea 0x24cc79f8e468307) (w 0x13418485bf0f36 0x1b1400e841508f2 0x119423583f50306 0x2c5ae84690792)) (q (w 0x1ac14380930202 0xd64022839f074e 0x223c4924305801e 0xcde0268a590726) (w 0x10c53983051119 0x4040058b5d0306 0xc161ac839f074e 0x1e3c0e384150099))))))) (q (q (q (q (q (q (w 0xfd40c186c5060a 0x11a42328b5d0792 0xa1c0498101003a 0x2c00783a700d6) (w 0x1161cf804506b2 0x136089864919ad 0x55426982710d5d 0x11042e487d70df6)) (q (w 0x53440084f50daa 0x24e18082fb0e46 0x39d2080cb250df5 0x212c0ac87d70b8e) (w 0x4020c1c0930e46 0x1abc0a6808b06de 0x406391884b02ae 0x149a0c1c183102d))) (q (q (w 0x48408e813b00fe 0x8ec3ae82b30166 0x1fe3eb814d0482 0x1fc08080611a99) (w 0xc040a688010a9e 0x54c36a86fb02b2 0x24c42581570d5e 0x244203fc1830e46)) (q (w 0x2d4050810b0632 0xc3c48840939002 0x30d408f810b004e 0x1bec210841f0126) (w 0x200403f8171029a 0x10da03fc4f50daa 0x1fc357815502ae 0x2524488407f8e46)))) (q (q (q (w 0xa6c2b1859a8127 0x48613688f88203 0x1d320c1c5c510ed 0x3a5a03bc0e900ee) (w 0x16ec6be41c780be 0x9062e28dfa8477 0x30c00e89950d9d 0x32c0bc871d019a)) (q (w 0x1d4c42986f50bb2 0x1c8c67286ae8187 0x14cc08985bd0df6 0x5e6481869c819b) (w 0x5e429885c70d55 0x40c249814d1aba 0x53460a417982ba 0x240c3e0417982f2))) (q (q (w 0x171c066871c84e3 0x40c24981791e0e 0x1c72066c15302ba 0x14cc0818f070b8e) (w 0x2cb440841038226 0x44c299853f0b8e 0x5e42e386f482f3 0x33408181130a66)) (q (w 0x25c20bcc49302a6 0x57c0a6817914ae 0x124c0a980cd0206 0x40c29a86aa8207) (w 0x57406681130a66 0x40e2e386ce819b 0x195a0bcc533019a 0x24dc66a85330b8e))))) (q (q (q (q (w 0x44c0a681790226 0x5e4038814682f3 0x5e60a68903029a 0x8a617a82e90451) (w 0xa1e39e85310cad 0x171c034806f19aa 0x44c2e38d2285f7 0x256408142fb85f6)) (q (w 0x3340bc868505f6 0x55c2de86ae8207 0x1b9a081c103184e 0x14cc29881131206) (w 0x40c6b985c70dea 0x9c40894103829a 0x55e3e885330a62 0x7dc5ef89490029))) (q (q (w 0x5e64bc8bcf029a 0x26ec00a80d714e9 0x1a745e7814d126e 0x1dec0bc81130a7e) (w 0x5e62498103019a 0x25c2138ca75179d 0x35c399893703ee 0x5e40b0827101ba)) (q (w 0x40c3bd8bcf12f2 0x5e60668493029a 0x1b9a138c0d70a51 0x9c4089853f196e) (w 0xc06672811285f7 0xc1632d873d0a7e 0x1b9c36d81090261 0x53460a81130a7e)))) (q (q (q (w 0xbec1828057001e 0x3343bd8af50ef6 0x4260a681790926 0xa1a17dc4b114c9) (w 0x44c1388bdf128e 0x5e40a681091a46 0x42624980cd0ef6 0x44a138c14d14ad)) (q (w 0x9c40bc43199206 0xd9c52e41098212 0x1c72138c3a10772 0x125c3264353886a) (w 0x12b46b382f30cda 0x39400e83cf09ca 0x93c73d8347017e 0xc9c4de8391006a))) (q (q (w 0x70c19080370382 0x313424980cd0ef6 0x14cc08985e50e0a 0xd6084817906a6) (w 0x18b40e0c1f11a91 0xd4c2998113006a 0xd60bc810904e2 0x42419081c114b9)) (q (w 0x39ec0878b368383 0x7045b989bd14ba 0x14cc089803502b2 0x4240bc827106a6) (w 0x9c41a985331632 0x3a6a01ac10902f2 0x358c1de405f80be 0x3343bd814d0116)))))) (q (q (q (q (q (w 0x8e402f8bed115e 0x44c0bc853106a6 0x124c01a88b50a7e 0x56438240358212) (w 0x32846f2405f8f3e 0x6445f0843c8117 0x43c1098972821f 0xb8c0fe410f8322)) (q (w 0x6441758195021e 0x18ac0c382d0821f 0x43e08781878582 0x315a0e0c1130716) (w 0x3cd431841fd8772 0x43c28d891084e3 0x26740c842f38322 0xd1e0f88d248323))) (q (q (w 0x1b441778bc10d01 0x4c17943598ace 0xdbe5bf811286cf 0x2dfa1becacf0225) (w 0x37fc08943819ade 0x39401b82748717 0x16f40a98722873f 0x37740a089108743)) (q (w 0x53437d8b710d5e 0x5762de83a102ba 0x1b521d0c3e113ad 0x62c08943a78b7a) (w 0x5760ae83a68753 0xa121decb71177d 0x3a0a0aec5c902ba 0x131c09b43c7933a)))) (q (q (q (w 0xf4e2e482848797 0x1fda1edc4b11625 0xb74122823511b2 0x254420387df0222) (w 0x9160bf815c8223 0x66c09d81191ced 0xacc12281a68277 0x69e0ae814d05ba)) (q (w 0xdd4042828d0275 0x23a1f8c19b006e 0x4c4146811511ea 0x69c1f8800d026e) (w 0x53416e815d0222 0x4d42228c36834f 0x4440d380db015a 0x23a09ac14d02ba))) (q (q (w 0x107c09b810d0a9e 0x4c405a8119022a 0x1d0a047c2dd196e 0x23c072800d1c6e) (w 0x5340ae8111196e 0x1074165400d826a 0xdc56e8084811f 0x45616581e70382)) (q (w 0x15ac04282d90275 0x4540cd80e5006e 0xfc45f289431b8a 0xacc0478be50cc6) (w 0x574088800d1b8a 0x3652006c245029a 0x5340ae8c230a66 0x3600682350226))))) (q (q (q (q (w 0x23e05e8c1d083d 0x1b42006c00d03a1 0x952027c361009e 0x22142e4800d0b7a) (w 0x64c4f3400d82ba 0x58442540bd832a 0x2872088c7d70d5e 0x41409b4115829a)) (q (w 0x10845a384228233 0x1a9c0b08840826b 0x113c089413b8f9a 0x58673b808682bb) (w 0x134a0cdc14d006e 0x66c5e784ab06ea 0x454004800d029a 0x134c01c81608337))) (q (q (w 0x66c78383350956 0x454004800d029a 0x39401b808e8073 0x53401c8e7f0b06) (w 0xe608a8005001a 0x2b02047c8c11081 0x21c00280610232 0x240b8814d006e)) (q (w 0xe42208bcf1d2a 0x1eaa043c00d022a 0xf2c73f405f80be 0x53401c80871e0e) (w 0xe608a8009001a 0x3419a8a6d179d 0x21e0118027022a 0xdc78389fd07ed)))) (q (q (q (w 0x340138023010e 0x8e01c81150012 0x9e66685bb09e9 0x7542a54087822a) (w 0x1fa08cc2190436 0x21c07280030b76 0xa5415e4087822a 0x16d42db858f0ade)) (q (w 0xdc404281d500fe 0x108408581050066 0x153c1ba8a7b1cee 0xe7c092811f016a) (w 0x240028003029a 0x2f3c74a80230072 0x4540438f0701ca 0x9b47934023801a))) (q (q (w 0x45401180390012 0x212a011c00d010e 0x534576803991c6 0x2c9203fc00d1d2a) (w 0x1fc40d807f08ee 0x2dc4011865a80ff 0x269472c4085829a 0x1b840a6808511fe)) (q (w 0x2160a686b7001a 0x57c3bd8b911325 0x8c00687470e66 0x1fc042814d16e2) (w 0x5344d28d5c810f 0x2140068087132a 0x378c0a1408780fe 0x21c7ac897901c2)))))))) (q (q (q (q (q (q (w 0x5345b88023001a 0x29d203fc07f010a 0x2160068f5901c2 0xef2043c4250da1) (w 0x3b6a072c085029a 0x41600680e10616 0x29d208ac2f30a29 0x2146ee80e5020a)) (q (w 0x12dc090817081cb 0x2e5c368831d07c6 0x9ec29e813b1496 0x341b48d5d0046) (w 0x286c19341058226 0x240c0118747020a 0x346ae80e1144a 0x2dc43db4105829a))) (q (q (w 0x8c0a68a25020a 0x4160068d5d01c2 0x3401183791191 0xc5c18181108243) (w 0x4840058ae3026a 0xda4011810505b2 0x4dc0068d5d01c2 0x2140a680e500fe)) (q (w 0xc4408b810a810b 0x8c0a682bb083e 0x3a4a072c17101c2 0x3424783f50c9e) (w 0x45e0ad86ae820b 0x4860a6800d02ad 0x333432780e50219 0x2dc42418121022e)))) (q (q (q (w 0x77c2e284ab020a 0x12aa072c14d0b76 0x4160a684850796 0x43647f800d1d25) (w 0x4140724117829a 0x3962dd8801022e 0x3940a684a3026d 0x21403f814d021a)) (q (w 0x16ec739814481cb 0x32ac0894105829a 0x287c0828084821b 0x9c042c08501ca) (w 0xfdc0a68f6c81cb 0x34410800f01ca 0xc3c38640e5810a 0x17ec29882870776))) (q (q (w 0x8c00683c301ca 0x5ec62540e5810a 0x8c0a680db1d32 0x55439941058882) (w 0x34aa00ac62d002a 0x39403f84fd02aa 0x2146d3800d010a 0x34042807f1a86)) (q (w 0x214006803901cb 0x4861a98844822f 0x3445a85b90a62 0x39608b808501ca) (w 0xd4a08bc00d0071 0x4d604781258a5e 0x4d209dc5b70071 0x5c431d800d0da2))))) (q (q (q (q (w 0x2a6c1af83ad0772 0x347838bcf00be 0x4d6072808500fe 0x3c0e584d30c7d) (w 0xcd42c18105002a 0x39409a83b7075e 0x214011800d029a 0x25604a89e4802b)) (q (w 0x12ac3ef80e589a6 0xcd45e785830882 0x416006814d080e 0x12ac04a84d31041) (w 0x21400a800d029a 0x4d61818038812b 0x4920a1c0670225 0x4b438981170b72))) (q (q (w 0x23c03f8a9b00be 0x39240068085012a 0x3cd40474095802a 0x21404a8441001a) (w 0x19c2938136822f 0x54082814d022e 0x3404a84411d2a 0x3942554095810a)) (q (w 0xd0c73f8be703be 0x340a680951e0e 0x3c1a04ac015010a 0x1fc11d40e5804e) (w 0x14ec0474105810a 0x254082800d116a 0x158437d4095810a 0x5342dd84ab05b2)))) (q (q (q (w 0x1f7c368801500fe 0x4d200ac095080e 0x101c3ef82d91172 0x3400a807f1d2a) (w 0x1fe04280950da2 0x3c9a04ac5990225 0x214006801500fe 0x1fe11c8112802b)) (q (w 0xd7c22281351e4d 0x21400a84411d2a 0x14c42fd4015801a 0x21400a80e4820b) (w 0x2f940d44015801a 0x54011814d0cc6 0x2160068e951e0e 0x365a072c2cb0029))) (q (q (w 0x7b40f981130a72 0x45e006801501ca 0xec6fa81d502f9 0x2b461181330022) (w 0x53408b81a901b6 0x2f3c74a8f070046 0xee042800d06be 0x5406d89b7083d)) (q (w 0x8c2dd89110882 0x9e01d80270076 0x1d6425580b507ed 0xf47754085801e) (w 0x53404284a309a6 0x1104013800f002a 0x344ee40278076 0x9c357400d8076)))))) (q (q (w 0x1c8c27a8155199a 0x36006803b0df6 0x3600685bb0075 0x5340a3804301c9) (w 0x2dc40118187001a 0x3600a800d029a 0x2f200ac3c7059d 0x2e5c1384023833a)) (w 0xc140a08195171a 0x5940a08b711bba 0x2785ce 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1842004685469507590),(3,98967590600839),(6,1761313),(8,98967590600851),(10,66196621566119241900548234),(12,47525580171614371215325860694117785622),(13,5030619471559233061865463296565312),(14,1753174),(15,846849518089030855946956030024),(17,76171477094560799264915570),(18,1035919732711039073),(19,118208171581585),(20,14161666199),(21,931007081019835672894481694776),(23,1058472920454586482),(26,8671010151720326799393),(28,1135030264285872161),(31,1080984320984899696),(32,1058466322848342167),(34,14698537099),(36,9150666050926625734753),(38,8486520207832595775662),(39,1040449725315358862),(40,127005874454574),(44,63475689912756135013843058),(46,9150643533480057020530),(47,8265006138415519318049),(50,131952066846832),(59,8486470648442263855218),(60,131954281734208),(62,71032693914591963844755650),(63,132503030603822),(67,127008023109721),(68,963884132261617799),(69,1058456975187476648),(71,8486511185786645037089),(72,1080984317696565360),(73,9297879676511436488838),(74,475423383278327734429534240801),(75,156547503123621811077211596800599508926496),(76,8670956117324985655441),(77,130870426092171431447281670),(78,33853797224880091947393058),(82,93696215596118192817561625),(84,68009715179155705740533902),(85,995413179554685074),(88,9150666053128535351511),(92,120960574726301),(94,623996740358795194363834056818),(96,16913399982),(97,1080925486911250438),(99,131956093378672),(101,1751930493898842135),(102,6509830169),(122,8043748803868984664179),(124,1135030815048327307),(125,8670983131222074540166),(126,1080990368298959007),(127,1058472921126355058),(128,7626953570371634206016490975977494),(129,106112536551457),(130,16107970639),(132,105563787370529),(133,116561924391106),(134,1085460979356147758),(135,1040425531965784198),(136,1135030264285757473),(137,1425454),(138,8670987639219748421766),(140,833264898855452814),(144,8855446067260836151329),(145,8523220017003560591474),(151,1824007880823816198),(157,1121519465403760673),(161,113809185431598),(167,11806208971389616201745),(174,8633913987295756763182),(179,614084757490010403559619887251),(182,8671010164365583343730),(184,977399330331181209),(186,1824012830304206920),(187,16913350830),(188,9664471073),(191,106114214731921),(192,70730204160225930347069582),(193,16913277040),(196,93702598165047054264844334),(197,9150666051477992497287),(198,194620672491619),(199,873790146729820294),(200,986382336437338246),(201,873796743799586950),(202,124804368777350),(203,1139532216458084546),(204,64987511369154562693996691),(206,873797843311214726),(207,1085494515534733454),(209,1049437680969285774),(212,67706930159792552986853409),(213,810744151738220686),(215,216056316706822),(216,1080984319374286960),(217,70729023460508926341406892),(219,136903090692231),(225,1008920128266493985),(226,824246153520488512),(227,1085463728604979335),(228,130869429999517199419834399),(231,1053944579802652841),(232,156),(236,54977863237638),(237,614090803631881119930512515220),(238,136355549880457),(245,1035928528602734689),(250,837765199746654346),(251,788217356501590155),(252,1053937981860438154),(253,8892371076209278574706),(254,1085481322737180750),(255,131957100642400),(256,930967483681179397312951549986),(257,131957100380224),(258,1135043460573347929),(260,71032472544650931803275421),(264,1008889883777048600),(267,14315123814493300858897),(273,1080969473349263407),(275,4132521059414798778384),(276,1117024664487215299),(277,810745251450986635),(278,1085496714558021798),(279,1040455223410811022),(280,1072086905319140537667565240354),(281,8302021240248908120221),(283,1085494517682487497),(286,1013429226861772953),(287,8892267487368991350926),(288,15436882126),(289,76171477279255118197964914),(291,9187518998432672481474),(292,8670956108524597166144),(296,1121523315976560841),(297,8043492068447883051041),(299,1058472919313989746),(300,100617462112370),(302,102816485367922),(303,874016499033479693683705364514),(305,941349639436796049),(306,100617327632498),(307,1017931725836279922),(308,837769598330101906),(309,819754100241612915),(311,9298276030114432458866),(313,1040432131183132718),(314,7969808679346279465096),(315,1017933926738837618),(316,1008893737437323360),(322,15033966688),(323,1080977170065604742),(325,7932937721842857205875),(326,995415927595483293),(328,114363102060679),(336,1581239),(339,41210936217151951820151936521968410656),(340,74962256311735308865028210),(341,450407795184123927),(346,1080990369036328991),(347,8855306451825036828784),(348,1396214294534086678),(353,11437373171306854801439),(354,1053937979980242959),(358,8892285520461480255623),(360,6711361570),(361,5030631855493097532009655514169375),(363,67706930236360894014677025),(365,824246153520504977),(367,873801141040594990),(368,5111781309412621775474955117543538),(369,8670987639222433071242),(370,1058472920454709362),(374,968387731083485319),(376,72543186917134474973069424),(377,94018043199622),(380,76170591772482038731997334),(381,71032915243979706371031154),(383,69822365953252905672663086),(384,87421711687726),(387,594267440659900176538755268723),(390,103372455772005113950560278),(394,8597025012095827361942),(396,113810192195630),(397,1058466322915647630),(399,8670956121173276352647),(401,74962256293718162717466831),(402,963883583378350214),(403,12214255649),(404,64685206127272410331078795),(409,29319661219454987001913369),(410,864778000075456545),(411,2620635682578480379810423573958250192481542158),(412,8855446081008154804368),(414,623969534768035393953360691214),(415,128107803238514),(416,4482917660280064795871778228568211),(418,1080992565912363039),(419,1062978719373975691),(420,74960558977053760920043654),(421,614090803557945502307043065990),(422,69823509831548701609443443),(425,8855301933377975492641),(426,124252666609715),(428,41210936229538910656258991798093021299),(430,8523391175782854901954),(431,1008913531800895521),(432,1040449725315334286),(433,1139545409791606890),(435,107213860454534),(436,1008913531800780833),(437,1085473073916936225),(438,5111763977948954719381432126767249),(439,1040432681274490926),(441,120410550649032),(446,131955221291054),(447,240186967199484584104573526038),(448,1040432131384664214),(450,131956831944768),(451,4746655843864587399496715541536906),(453,1040432681274703918),(458,12987052816778052313120),(459,10588976087196347531296),(461,1080987069696835665),(462,581901641568037320048244023449),(464,1058466323385409683),(466,5030631862748276222603560121262214),(467,12953255960),(468,9150666051477992169518),(474,986402131405193358),(480,76171182131329593450250374),(482,1008923428546789520),(488,4766846632606188583719929528860806),(489,1581152),(490,160949132097927575430135726094),(492,120410819158130),(493,71032952232041246404968562),(494,117112149532786),(495,120410953375858),(498,120410684416114),(499,981902380739747986),(500,98968060395688),(501,9335038905077705801922),(502,1139531116342476994),(503,7932964726946336424000),(507,1013426478418247825),(511,14564114486),(512,72846451641947976141127794),(516,35365286531790004430790728),(517,8302030249097497796802),(521,8302030249098034733250),(522,1085484072456282306),(523,8523382168583600005267),(526,98967590625448),(534,139098825392161),(535,1135036313881665675),(536,1080990369037369375),(537,76171477279255116050219122),(543,8892371095452342894749),(545,9187460451637516640371),(548,8523373161384681005198),(550,131953878229050),(551,8633913992245169733770),(553,8486470650642897944723),(554,74961665925842512922214550),(555,26599578080260235488075790),(557,120410080870557),(559,1044962122311000233),(563,113262583488576),(572,8892285520462017511618),(573,1058466322848481478),(579,8338914727845095194738),(580,986406528108871734),(581,11437526309087280939033),(595,72543555996159725750321294),(599,1058442130840871051),(600,129208120270962),(601,68613440138143526198296711),(602,15436898419),(603,15705333875),(605,504460889471647778),(606,932341891634405515),(608,8302021240799134081227),(609,102816082624626),(610,69823546729544850863652978),(618,75264229494205337832972438),(619,1134993977180282895),(621,616562451916671906465533198450),(628,5030631862445970836595770831593519),(629,12618090910408166268950),(630,7674777888649368551563),(631,8634008573885799587975),(636,1058452577610817670),(637,842272098110136459),(639,1058466322848080019),(640,1117024664621220008),(647,16174923950),(654,6863017558367844589683),(658,1058458625931321514),(659,995414828620832910),(661,1135039063399170220),(667,118210050777247),(673,8523413693231168536719),(674,128658297323616),(675,131954280759343),(676,36574175444400737622622240),(677,98967926169768),(678,932345739992227975),(679,954878033860771985),(681,131954280882240),(684,69823362131476081516896302),(690,76473229078270016700874946),(691,74962256293718162583183475),(694,134705409581170),(696,124808731189362),(697,1040449724912812182),(699,134154512908402),(700,124258908258418),(702,1058466322915647623),(703,13023919280029776404550),(706,136905641074802),(708,131951998918686),(713,98967590600871),(715,284752808613717738307371589657),(719,583961764442307556406043194347505435484182),(724,1121514516997365874),(726,72844680538322124993282214),(727,71032915266509249380204658),(728,1117016967099867250),(729,71032915262005098922950770),(743,8486466158039661658246),(745,3416435),(748,26039058466),(749,1121523315976298665),(750,3449143),(751,9187537021625127215218),(753,3547423),(755,1085466478256726191),(756,3514649),(757,3547417),(762,279803768576604373966018437152),(764,3187043),(765,16107970672),(766,3187015),(767,131956832157786),(768,1139539912234213546),(769,3186983),(770,69823546711526053099217038),(771,1819510327638024198),(772,1058466322848432270),(773,96718529974000387191210001),(774,8671010165468115255410),(775,2892087),(779,3547447),(780,69823804979453883109982376),(784,8338910223695174844530),(786,3547457),(788,846816878936697266070224044054),(791,8523364149783822516369),(795,1139539913509396685),(801,284755528881373903497283764246),(802,3514711),(804,8670987648569691291822),(805,9150639029331613376646),(810,3514721),(811,1080944184179867760),(815,963870386419859479),(816,12618090910408166268998),(818,1116972981198831736),(819,16108044462),(820,3383667),(821,455612715245090992391564951686),(823,8080633280969596706963),(826,1117024664621293736),(828,1040440377856114857),(829,3449175),(830,136355549855864),(832,8670956122272788218050),(833,15705358563),(835,8523364149784896331926),(837,8855256894083166822423),(839,1085496717980852429),(840,626456298684318981464989507721),(847,72543814313632103021019278),(849,128656686448704),(850,5030631862445638813233890301206625),(854,36573843362474465589395478),(856,1917134),(860,1116998272919207993),(861,9150422813657874776121),(872,127008090284239),(873,1117015867252736089),(875,69823399115038421580767366),(879,9150666051479267565703),(882,6863013050369298194547),(884,9150666051479267647654),(889,50475051293364720217825302),(891,16644579448),(895,72846451641947976141234370),(896,6752183951195412414550),(902,7600923336368410181665),(906,11437373169657520111647),(907,16107815086),(911,102815746908274),(914,36574286124867380446691360),(915,16175022170),(919,1058466323385409650),(921,864771402066083904),(924,102266997989527),(927,38386042735230309766337391595998986354),(929,981864992377716826),(930,1058466322982756552),(931,1008886590141939808),(939,124259109585010),(943,8671010155020405497970),(947,76473229046746468576673906),(948,824246703410585742),(950,41210936219621183729335788310564577415),(951,71032915284523648158122098),(953,116009685147786),(954,118211392823431),(955,972895730905047175),(957,1008911879848075288),(958,16174727222),(959,36574175444400187866800160),(972,131956630732914),(979,9150593984536695742522),(980,1058466322848047218),(982,1523770),(983,83022993858674),(984,71032915230473305065775218),(993,8486367044206531452959),(996,7158178972145177116786),(997,12550561906),(1001,124259512524914),(1017,131955221250102),(1020,9298276030116244635762),(1025,129206173704365),(1026,131956026753114),(1030,8855364983772758269967),(1031,16108044494),(1037,1843356),(1038,1017933924591100018),(1040,105563720744993),(1044,6863017558368448749683),(1047,981883686357368922),(1072,7748456767556892696723),(1075,1080969475833340048),(1078,1058473471284658290),(1088,126453434687504),(1093,131956832206944),(1094,16108011694),(1095,3383583),(1096,131956831895610),(1097,139103657476154),(1098,12654984380961251581974),(1100,9150621011629736509529),(1101,9150593972441799458873),(1102,9150666047626010296409),(1103,1116994970223075359),(1106,12215115830),(1107,1058459725644292241),(1109,19647110820264355939139598),(1110,113810125013131),(1113,3449209),(1114,8265069192108837552161),(1115,7084369466306188484638),(1119,284755831075917288663650066470),(1122,65289705903524282327285908),(1124,67706930105748257946779681),(1125,9298240006266692165771),(1126,36574286124865180886564896),(1127,8523233532200489115763),(1129,16913350703),(1131,1080990364205138054),(1132,1425521),(1133,131951999377438),(1134,3088695),(1136,8855301933380123099169),(1140,990912328974811250),(1143,71032730812578762820239498),(1144,11437526296992653131814),(1148,1058460275534569670),(1150,9003029041347177382002),(1152,120410080436338),(1153,113811198836895),(1160,138548264124550),(1162,1040449725382910154),(1165,3383607),(1166,2629943),(1167,19647073926779507122053142),(1171,3383639),(1172,1022417731398590602),(1173,16926990841650492131688462),(1174,16108044518),(1175,1040432131183337622),(1177,9150593984536427307062),(1178,131957100593242),(1179,113810192195723),(1180,15100985398),(1181,932341891634380959),(1183,16913399855),(1184,131955221053470),(1185,12550791341),(1186,1860035030454681622),(1187,96218006151307),(1188,87971601784979),(1189,986407080079843475),(1191,96217938968715),(1192,14430003350),(1193,8855473083357954695207),(1194,113811198828694),(1199,1085494517078286505),(1202,16108011715),(1203,131957100101662),(1205,1040432130981970062),(1206,15237960912789815353375),(1207,6863013045421294633075),(1209,15503745190),(1212,1008911880117420065),(1213,120410952876146),(1214,8670987641972487217325),(1217,571993285735001815661434486886),(1218,72543814295617704243101838),(1220,128657894260832),(1222,1080987070167130256),(1223,1040445877024571527),(1224,11806208971939372072977),(1226,118208171581593),(1227,128658297061440),(1229,968387732895285383),(1230,1794243),(1231,9298276030114432434290),(1232,1540347076943732806),(1233,12550873269),(1237,4464580488031405129753),(1239,12550594707),(1240,1135007169776197689),(1244,1080992568059584543),(1246,1058466322848465038),(1252,100616052662425),(1256,113810661957767),(1259,129207314825423),(1261,15705161775),(1262,15101067328),(1264,10551893420373096783894),(1265,1040449725315334227),(1269,1040449725315760270),(1270,129207717552333),(1272,118211594215559),(1273,41210936217157393979016444960349552672),(1276,14698561741),(1277,1085494518957334663),(1279,11208482951),(1282,8671005642625087955083),(1283,1116998273120706712),(1284,284752808613717738307371589654),(1285,71032952232058840738758770),(1286,13872496542762007986201),(1287,120960977657970),(1289,129207314825355),(1293,100616052662419),(1295,123705729622155),(1296,977398780709625990),(1299,12550856818),(1300,129207382008013),(1302,1139534962686836850),(1303,15772115083),(1304,123705729687699),(1305,1058466322915647686),(1307,100617461899411),(1308,127007620407462),(1309,13651581526867331268658),(1311,29319698144468883111936022),(1312,16174530590),(1315,96768164479022),(1317,1040449725517127830),(1318,138555109695602),(1320,1085481322938507406),(1321,7785363769252576936051),(1322,1098979476430282866),(1323,113810192195729),(1324,10551929453568162258958),(1327,26599578134303431016497166),(1328,120960977641586),(1329,1085494518957400233),(1331,9298240006267967611082),(1332,1040427732599824519),(1337,1058472919582457970),(1339,1139534963089514610),(1342,114363102478471),(1344,968389382498762887),(1347,616567892599378012461369319538),(1348,69823804974949733793915039),(1349,1040445326933483655),(1350,4746653365566915461932288912212102),(1353,66196141545404274179309590),(1354,116010826260627),(1355,579424551788798115483334361226),(1356,15906595021),(1357,8265123235304366096417),(1358,131956428505135),(1359,1121520564311597170),(1360,11437373169657520209951),(1361,594278926414552331282430550159),(1362,126456722620463),(1364,1040455772629491847),(1365,139098824499230),(1368,126457663193152),(1371,9298240006267967594703),(1374,129207382008015),(1375,571996609764109550677930729494),(1377,16175071328),(1381,1058472919582482546),(1382,1099007517198532722),(1384,126456051933238),(1388,8523233532751855820915),(1392,614091105937023891002551746674),(1393,569518312461471699435135221875),(1394,106665178562719),(1395,1085496717980950733),(1397,972895727683526770),(1399,129207382007947),(1401,1974428),(1403,127008761258150),(1404,581898014790542441863391010931),(1408,8523413677836462268531),(1410,16644972664),(1412,15772115117),(1414,107214867447922),(1415,1058466323317743731),(1416,972895730904850567),(1417,8560329705972183711912),(1422,1013410532143898771),(1424,1058473471284396146),(1425,16108011676),(1429,120410080764051),(1430,113810125070481),(1431,123707340349593),(1433,1044962122311327951),(1436,68312352552513623454531698),(1437,114363102224523),(1439,1040445877025063113),(1440,1121520566325100658),(1441,13825916982),(1442,1040428282691068039),(1446,129207314800733),(1448,1040455772629557383),(1450,8523364149785433104498),(1451,123160135164000),(1453,1117019163707097185),(1454,986405979695497331),(1455,7932888173449789489298),(1458,873796744135131270),(1460,12550840434),(1464,118208238706835),(1465,1058459725174530187),(1467,8486488680436113793171),(1470,118209245339783),(1471,1040432681274695830),(1472,7158124910807975280774),(1473,113812541137055),(1475,7933036814229268979851),(1476,8523413684433464967302),(1477,103367400765086945107173401),(1478,7637740263871517638790),(1481,1040455773166624934),(1483,69823804979453883109982342),(1486,131957100298294),(1487,11437499272096421175334),(1489,1044962121573064870),(1493,127008760782983),(1495,139102919409821),(1496,107214665932886),(1499,1135043460572840025),(1500,963870386017198219),(1501,12953329823),(1505,8117522254519789093010),(1506,1121528813870399654),(1507,15101280346),(1508,1040445877024710791),(1510,12617969311018801094687),(1511,1008911880251637793),(1512,26296202859679909463449614),(1514,7600923336362504347663),(1515,121510733201462),(1516,100615985537177),(1518,788217906391597191),(1519,788217906391621767),(1520,13893132430),(1521,873801141846098054),(1529,8523413693231168536710),(1533,8633796889857892687978),(1536,1139539913509134509),(1537,1139539913509036205),(1538,96217938993287),(1541,15101018170),(1543,12953534522),(1544,1058470171138973835),(1546,96218006151313),(1553,99516541018265),(1555,12953305118),(1557,1040455770549117063),(1559,96768768532615),(1560,1085496717980590253),(1565,96768768655499),(1568,15436726319),(1574,1058472916629209118),(1581,7600878300365559554063),(1583,990891434562527385),(1585,8670983144970063831185),(1586,1139539913442287823),(1587,1044962118284271751),(1589,1135020365459497041),(1590,873801144329126022),(1592,16174809152),(1596,7084369463005371957271),(1601,968374536943952011),(1602,58639654547857848767987850),(1603,932345739924988042),(1606,1121523314097250473),(1609,1085468127255675049),(1611,9150666047630171045977),(1612,8671005660219421614219),(1622,1058442131310518414),(1623,1135033562148757543),(1624,36573585072016539659739153),(1632,1040432681274720431),(1635,8523364137141049614495),(1636,11437499272096421175318),(1637,1121521114201645228),(1642,87421711753363),(1643,15705358383),(1644,119857236893727),(1645,10551893412126692392977),(1651,7896044219949998620695),(1652,1008893188151312417),(1658,10738720903),(1662,1008926175781453855),(1663,8265069173412978876431),(1665,8486213926217247629345),(1669,12618117929805699014681),(1671,16913121327),(1672,824254950418817166),(1673,74962256293718159898493070),(1674,14462706763836066160646),(1676,6863017558368784269427),(1677,1085494518957334697),(1678,12550840467),(1679,74962256293718161173700783),(1681,16107814959),(1683,7158165463545855164550),(1684,138553096355871),(1688,138553095315487),(1694,16174923854),(1695,206716307021912),(1706,1135020358949396495),(1707,16107659376),(1708,12482994207),(1710,1008911879848984609),(1711,113643491624268673533354039),(1712,9150512907648506642489),(1714,1080962878159519856),(1716,93469629595694),(1718,15704391786),(1722,65288156192370657376477319),(1724,8670956114573656211590),(1726,138553096355998),(1727,8855301930079440609313),(1730,981890284365807647),(1731,1008893188419813409),(1732,279803768576604364068803043350),(1733,9150512885652569923662),(1734,1080983769819512863),(1736,871585959134056320822714048544),(1739,8634085138376321482785),(1740,8634058125027579355278),(1744,16913317935),(1747,15100788766),(1752,1022435325195247754),(1756,16108011567),(1758,1058470170803527819),(1763,16108044335),(1765,8043465011113440305175),(1766,1040455771018895529),(1768,8855328947281171587153),(1769,1058460275534192779),(1770,824246703410520199),(1771,824254950284402785),(1773,113810125013127),(1774,87421711687819),(1780,8486470663288825045142),(1782,932345738918355079),(1784,8634040080387332194393),(1785,7158178974346951868550),(1787,74962256293718160435437736),(1788,16913400038),(1789,16108011726),(1791,1040432681274704047),(1793,16913350886),(1794,126458871267424),(1795,16913318094),(1797,1008893188419747873),(1799,16913400042),(1801,1058466322848489614),(1802,932352336927637648),(1803,968376736571383955),(1810,1058442681200550027),(1811,945838393240854617),(1813,16174759994),(1814,16175153258),(1815,132503634141215),(1817,16175153382),(1827,12987052816778924843040),(1828,13960339651),(1830,138553565913247),(1836,702645114417717281),(1838,1013431426891710658),(1839,614090803558139176332473483398),(1840,5030631862747612108302154076405898),(1841,109412078436487),(1845,1058470167984726155),(1847,581900130410798836606309752970),(1848,1044962122311065646),(1849,1135025314268897418),(1850,16913399887),(1854,8634085111984552419361),(1856,8634085138375918829601),(1858,571996609764109550677863374870),(1861,16913400014),(1862,16913350862),(1863,7600923336367873310753),(1866,1008911880251736097),(1867,1085463728604979342),(1872,131956429406304),(1873,96723215973969593341706272),(1874,1950076232918024206),(1876,1425487),(1879,873804443132616861),(1882,7158178969948368552070),(1885,963857191877664907),(1887,10588822942266880737311),(1889,1058466323519627465),(1893,4766938247725361725835215040094342),(1896,581901641900173301612312649862),(1897,66196141653495613038526486),(1899,1040455772025577647),(1907,15772114990),(1911,936862535235395729),(1912,12986944724889504055321),(1913,284755528844462396549617623062),(1915,594282250333222840224126910603),(1917,8855405529915917942896),(1918,9150449853955188408377),(1920,26297162157928485549760526),(1923,1008911880251703329),(1924,571996610354788220889556443309),(1926,12618009843414642122777),(1927,8670902060383414247575),(1928,16711630906),(1929,12987052816778589241376),(1930,100617059295367),(1931,36574286124867380379582496),(1933,1085496717980688557),(1935,106394769969700992501547040),(1937,8043600154838469697559),(1938,927828394523099279),(1940,9150449851754554531870),(1942,136355548954703),(1943,136354878570616),(1948,1085491219147350155),(1950,8855365002463449587776),(1953,9150296712868308394014),(1955,869294245697290393),(1956,131957100331066),(1960,136355549659256),(1961,1022573837773095336522956595222),(1964,1008911880117485601),(1969,1085458779393343534),(1970,113811735699591),(1973,131954281111616),(1977,1425515)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577967 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39f201dc5bd10e1 0x1f3c6cb8e8117f6 0xf601d814d0926 0x2160e681d709c5) (w 0x12541c783091411 0x195477840db8726 0x185c15c857681cb 0x126c78b86590af6)) (q (w 0x4962998d6c822f 0x35b2099c61704fd 0xec3e7803d0a92 0x4de1278282826b) (w 0x44a0a0c9430225 0x3234089415783c2 0x5ee275883882c3 0x13aa00dc01b0f8d))) (q (q (w 0x39430a417d912a 0x3962cb8cc906f6 0x26aa0c3c6df0225 0x10220cdc4cb09a2) (w 0x126c69f8a0d065e 0x17ac3288677020e 0x3c3451f8647124e 0x130c08941a78192)) (q (w 0x19ec080840c8383 0x44a080c8b30bba 0x4bc32e41cb9e12 0x4040bd412f831a) (w 0x14b4437417b8cf6 0x37da0e6cc97084e 0x1dfc41a41d59602 0x167446e8b9e83af)))) (q (q (q (w 0x34c09b41df89ce 0x6c60d88656826f 0x45600982eb0229 0x1c8479485490e39) (w 0x6bc68a41e18e0e 0x79e5688796835f 0x194210dc11916fd 0x1bd208bc11712da)) (q (w 0x1dfc37c423b8efe 0x99443042458dea 0x34c5a1425587ca 0xe641cb8cda84db) (w 0xa0e75f8a5884e3 0x86a159cd3f10b1 0x1c9a10dc1bf0702 0x1ce44cf42b99c5e))) (q (q (w 0xc9215dc4b105ca 0x3b5c57b82bb13f6 0xaee25881bf03f6 0x389a15ecf2512dd) (w 0xb6605f82cf94a6 0x72167c0e7059d 0xb3c6c54087810e 0x294416242cf902a)) (q (w 0x105447c42c58096 0x200436a843b02e2 0xc0e0c78b9285cf 0xc1672483b91c29) (w 0xd6c59c8acb0115 0x21b2045c4b10016 0x1d5c085831309e2 0x1b440458ae104ca))))) (q (q (q (q (w 0x2d443478a4d0c1a 0x25aa045c4b114c6 0x3b5c0ca806d1b32 0x3b5c182430b89de) (w 0xc2a174c2ef05d2 0x77a182c31d16aa 0x2e4c5998425035a 0x8fc1b641df8da2)) (q (w 0x8fe1dc80670472 0x2012185c44d0f49 0xae4187c30b025a 0x32e06585d88623) (w 0x1e9a18bcd59178d 0x1aea1a1c4250da2 0xd0c2a48297073a 0x1eac2998f490226))) (q (q (w 0x302c3dc87b50f46 0x36c21b6c3110572 0x159c1b089eb06b6 0x109c368801c86c3) (w 0xdd62a48371884a 0x15221bcc12d06d9 0x147414b88ab05b2 0x12c039806d0e86)) (q (w 0x8640f2830685b3 0x1a8411282d912d6 0x98a16cc1bf106a 0xe340c5819d015e) (w 0x7c4285882f19b2 0x25ac6888219195a 0x6fc0ea82d900ce 0x20b429989350226)))) (q (q (q (w 0xde43f18839106a 0x2be1b683110572 0x2be0578379178d 0x1eaa16cc2b91b19) (w 0xd0c3dc8efd0a92 0x21e04385488687 0xc4416c812d0685 0xa6c043436d815e)) (q (w 0x20d4416878d0efe 0xc4415c836d1072 0xc7403e4087815e 0x10ac0d7407d8da2) (w 0x2f3409584110042 0x741e780d30e2a 0x187448d892700fa 0x132411282d51e92))) (q (q (w 0x4ae39687a306ee 0x34c20881c90c8d 0x8bc184801d079e 0x1a541db8067071e) (w 0x3bf429981130256 0xb6444f82b90f02 0x4b418880af010e 0x33f2043c087178e)) (q (w 0x21e04380af82b2 0x4ae043812d1815 0x2f1a0d7c5bb102d 0x21e6c280870256) (w 0x347a095c21b0225 0x203c089822f8962 0xc8c36842d98a66 0x1e8c11788d88647)))))) (q (q (q (q (q (w 0x6fc4b9822e86db 0xd14096836c845f 0xd1604382b91b1a 0x24d441a822f11b1) (w 0xd1615c8345010e 0xae41a1c3430f69 0x21c07f83450622 0xae47a4436d825a)) (q (w 0x1cc178436d86da 0xdb6096836c85e3 0xc8c1bcc77f0039 0x20d407f84b1105a) (w 0xdb43c689351072 0x21c15c8311068a 0x302c02f40879b0a 0x3aea02fc087027a))) (q (q (w 0x113c10d822b1846 0x17a15cc1bf0432 0x364497405f825a 0x17c5e38a9a81b3) (w 0xae202fc087027a 0xaf410d408780ce 0x2174113421b837e 0x37fc14b82d50eb6)) (q (w 0x150410382390b72 0x127a15cc62500f6 0x7432880e7176e 0x31ac66d8271111e) (w 0x2fc40b884b0d5e 0x4f42dc821b10fa 0x86e29f8d3c81cf 0x252a073c0e70a1d)))) (q (q (q (w 0x12ec100802b084a 0x205c425875b072a 0x8540878297160a 0x196433f8dff1c4a) (w 0x16e415c8239038e 0x150402f84c9037e 0x24aa015c50f01ce 0x2174127829b0196)) (q (w 0x16e443e879d0eb6 0x4f426b802b1c56 0x32e2dc88170b72 0x7437d85730411) (w 0x332455081ad017e 0xb5430e891b11e2 0x39e400829b049e 0x1d6c03d8541044d))) (q (q (w 0x14fc3ce80e710ba 0x32c71585b910fa 0x16e440b805f0056 0x76203dc30b0057) (w 0x12045778657002e 0x214c3a981290dea 0x1ec015805f018e 0x1b9436140cb8a62)) (q (w 0xa5c14f851d1a4e 0x109c167801c81cf 0x69477b410f902a 0xa5c0738d191052) (w 0x20440df810f0a92 0x174c51d40e7902a 0x180c0c681890c22 0x1b9c2ec84810bf2))))) (q (q (q (q (w 0x39c3c48d61049e 0x202439d85330226 0x13244ce80cb1022 0x1ec015805f0a06) (w 0x1ec01585ca80f7 0x32e0ea811280f7 0xae015807b1d41 0xac2dc82bb1d51)) (q (w 0x43e213837e80f7 0x7403d826d10fa 0x17c2dc8a4d0802 0x8bc38b407b8056) (w 0x3cb2094c07b0056 0x12c4243801d021e 0x121c00e826d00be 0x12c402f807b0252))) (q (q (w 0x43e561807b8056 0x43c094c5311089 0xaec089407b80f6 0x1f6c16c8810821f) (w 0x626015807b1a7a 0x6243c4848706f1 0x20544038d3d1022 0x17c01584b100f6)) (q (w 0x6fc52989d68057 0x1bec1ab845a80f7 0x17c1ab82370b72 0x111423d41898056) (w 0xd640c6c6d1063a 0x76627f8194838f 0x1140ea807b0316 0x82629987b48403)))) (q (q (q (w 0x14cc1ab80c716b9 0x6241008113038e 0x2a4a100c05f0056 0xf2419b422781a6) (w 0xa3470984690096 0x11ac1ae801d0df2 0x1ff43cd8849157a 0xbbc1ae426d86ae)) (q (w 0x34c08042718ace 0x391c3298bd70573 0x11ac138801d084e 0x2af2138cabd06ae) (w 0x624136827116ae 0x62602f802b0402 0x192455487a905e5 0x1140c484b114e6))) (q (q (w 0xae02f802b06ae 0x62600e8427044d 0x1f042a9802b18e1 0x31c403c42018056) (w 0x6340c442278056 0x4f411387830036 0xd5c01587c70faa 0xed200dc05f0402)) (q (w 0x8041ab801b0492 0x6e02f802b0f7e 0x41400d402b8b8a 0xae00d81af0056) (w 0x90a082c5bb1d15 0x12c42388a670156 0x62625887d28157 0x2af472e840b167d))))))) (q (q (q (q (q (q (w 0x6c4ce802b06ae 0x16e401c401b80be 0x6c0c6c13d0057 0x4f445a81590252) (w 0xa3455e41298036 0xc4c1d98388835f 0x6be1ab81af0403 0x3a541af805f0252)) (q (w 0x4a609e801b179e 0x89e747853111c1 0x47a136c5310d9d 0xf0401b8d7518ce) (w 0xfdc05a866f03b6 0x2bbc11e84ab077e 0x9b4386403788ee 0x53411385bb006e))) (q (q (w 0x26740e885c502a2 0x17c00d89ed027a 0x74423b8abd0252 0x31c401bc05f0252) (w 0x6bc01b87c10aa6 0xdc37087bf00be 0x6e09e801b179e 0x6e00d803713b9)) (q (w 0x294a01bced70225 0x11c227411f8832 0x6c358412992d6 0x2e4c20b818e835f) (w 0x77a0c7cb51008a 0x76e36883ff0536 0x77e0df851d1a4d 0xc4c37d828d08c9)))) (q (q (q (w 0x11476b85b9070e 0x89e25b813d05d2 0x89e1138f731c59 0x12dc11381d50ccd) (w 0x210c213813483ab 0x391c06d8f12826b 0xae45e886530096 0x26c2113c24f01a6)) (q (w 0x6bc582805f03aa 0x1e72136c5b90036 0x212c113c427044e 0x76c00e85b904da) (w 0x75425b8b051c56 0x9b602f801b035e 0x9c6437852d10e9 0x4d4296803f0cad))) (q (q (w 0x7455482710536 0x9b45ce85670cce 0x11400d84b703aa 0x63409ac05f035e) (w 0x9b6296884483ab 0x4d46cb815903aa 0x31c409ac01b027a 0x6c09a87cf1ed6)) (q (w 0x63c6d88a4a826b 0x1620c7c04507be 0x73c1f2826501b2 0x11427781fb032a) (w 0x6c582827080b3 0x33e067813e81b3 0x16440e826f0179 0x16602284ef03f6))))) (q (q (q (q (w 0xba400d85b902ee 0x4d40d7805f027a 0xd8c14b8a54839f 0x347c2968549032a) (w 0x199c27781b10b96 0x74022801b084e 0x4d40d7899d031e 0x7fc0e780d900be)) (q (w 0x6a20c7c01b039e 0x3c1c74a81c304aa 0x11409a813d031e 0x3da0c7c05f035e) (w 0x5c44f887250f5e 0x283c4fc8ba308d6 0xf7c2128a4b067e 0x391a0d8c13d0da2))) (q (q (w 0x45e0698427022e 0x24440398415131d 0x11423183e507b2 0x7408b817708d6) (w 0x16e43ce829b0362 0x63c0d7899d0036 0x2b0c02f813501b2 0x126c3078280822f)) (q (w 0x283c5d1846b035a 0xa6c52580bf067e 0x1b4424483df084a 0x45c00d8b9c82ef) (w 0x62c32b41cf831e 0x199c3bf818b807e 0x6c0bb801d039e 0x3640c781af008a)))) (q (q (q (w 0x7fc08b805f026a 0x9b206cc01b022e 0x3646cb8159031a 0x14206cc13d0036) (w 0x36400d87cf0a72 0x36400d86a2822f 0xfbc35c81b082ef 0x267418e83df0846)) (q (w 0x1f1c08b8177008a 0x36402f81350faa 0x1054025898e831b 0xf941ec8a5f0e66) (w 0xa320c7c0450792 0x1b84184838f0762 0x249c09f840f0096 0x391c32c86510bc6))) (q (q (w 0x63c231842708d6 0x63400e842701a6 0x4d44ce852d0fa2 0x1f1c00d87cf0faa) (w 0x5dc06c81170f06 0x16e411f405f80be 0x2f3c7b9852d06a6 0x45c0bb805f029a)) (q (w 0x4f406c87cf0f8e 0x3662e2805f8036 0x131202fc5bb00bd 0x45e23884730826) (w 0x23a209ac0670c09 0x36470741778982 0x5da02fc01b00be 0x10c206cc6d1022e)))))) (q (q (q (q (q (w 0x268208bc5b900be 0xfac184801d192e 0x195c70989bd1336 0xd5c022803f05e2) (w 0x1ddc0028b5c82ef 0x267431b868103d6 0xc6a0c6c4b506ae 0xfc1788e130e8a)) (q (w 0xf840cc8196831f 0x7418f88d7157a 0x14bc2a4877f1132 0x6340f3829b031e) (w 0x18dc33e888d133a 0x222c6fd8045096a 0x24b42dc805f022e 0x34a40c6c05f0b72))) (q (q (w 0x65e0c687ba831f 0x6660c6805f1c0d 0x7ac2be85550a99 0xc7c1d08190835f) (w 0x11414d8227003a 0x143428a81af0f3a 0x65c0c7804d06ae 0x63402f84b510fa)) (q (w 0x1360c6884b0332 0x37e20c7c52f10ed 0x380c026818d00be 0x1714026c05f031a) (w 0x37ec63282b4831b 0x6346fc892d1122 0x2af2026c04d00be 0x134638418d88ee)))) (q (q (q (w 0x13602f804d070a 0xa4a0cbc5c51095 0x375c08c41999bae 0x96414a41198332) (w 0x44a08ccdd70232 0x4640cb41af89de 0x6c65a68e46832f 0x73e3dd805f1125)) (q (w 0x75643e85b90cf9 0x66208bc1171a51 0x15240f382970082 0x194449381770efe) (w 0x319444581b1084e 0x22344968767003a 0x7544ce85b91bf6 0x5de026811700be))) (q (q (w 0x1040f58073032d 0x1e7414d82c28083 0x6c432c86170082 0x212c0c686fa8083) (w 0x44c397801d0082 0x380c297853d10ee 0x45c0bb88691c0e 0x73c026805f03aa)) (q (w 0x31c2039cd850083 0x119c3e841178082 0x45e020811702ef 0x45c12487bf0c11) (w 0x265c0398041009a 0x2bc020c05f0082 0x2204431404d862e 0x1fbc2e28d030152))))) (q (q (q (q (w 0x5540a6813d0f86 0x26408940738482 0x1514702853d0772 0x23e0478bcf1116) (w 0x22344968c6311c1 0x90403985c50a5e 0x4f40ac804d011e 0x1f1a026c04100be)) (q (w 0x3a5c2e2808d004a 0xee408980670472 0xe14558853d06d6 0x53402687d50f9a) (w 0x9609e805f0082 0x33a020c5b71af9 0x34440d5404d80a6 0xabc4144053995a))) (q (q (w 0x1ce2dc880080bf 0x23609685bd1075 0x205a047c5bd1a51 0x6ec2c940998b7a) (w 0x2be0ca83028153 0x132436884391305 0x12c75240cf97c2 0xfec24d84490cb2)) (q (w 0x1b442128a0f08d6 0x45e1ef8a4b017e 0x2e720aac5c90f55 0x7a0acc2a10b8e) (w 0x275c31a832b0792 0x34400086dd08b6 0x19442f18927027e 0x5641ab81b10cb2)))) (q (q (q (w 0x1ca400e83770992 0x124c15089330f36 0x12c30481588003 0x615087870002) (w 0x841b281750c0d 0x127c24d83cd065a 0x8652f82b3081e 0x14e401085c70399)) (q (w 0x86249801d0076 0x4dc01081b10ded 0x22cc2ee867b0ca2 0x132452c85f1111e) (w 0x6000801d01a6 0x2aa45c085c7007d 0x12dc01d8f730a5a 0x2f843048be1008a))) (q (q (w 0x61e980010096 0x3dcc29685c70315 0xee01d8021808a 0x192455485b105e5) (w 0xec1ab84b114e6 0x3b4a000c0450002 0x843d9815506ae 0x43dc878101a6)) (q (w 0x2c2000c2a1003a 0x436884b70b8e 0x3b0c1b98a328077 0x1b4418e803b06ae) (w 0x45c142403b8002 0x401d899d01b2 0x171c2de8e750132 0x245403383388003)))))))) (q (q (q (q (q (q (q (w 0x23201dc6d113d6 0x3632000cc0f0002 0x2d942bc408d8a66 0xbbc11440b18052) (w 0x62e1800081a3 0x4b432c8f231d49 0x18457c40d9893e 0xfc42286570206)) (q (w 0x402285c90a66 0x44c04686670226 0x2f8401f8b8080c3 0x40c01e80670a5a) (w 0xfe02282851552 0x2adc55e84810859 0x284462403f807e 0x8044eb8a3319d2))) (q (q (w 0x53414683131d86 0xd02046c4ff06ae 0x229c65681350806 0x2346c38e0b00ce) (w 0x2a2c55e819509fe 0x53417784b706ae 0x409e803f008a 0x164a01fc5c900c2)) (q (w 0x32b410c81b51e8e 0x40c129823500ce 0x4f4096814d105a 0x1840008c0f1372) (w 0x348c01fc5c9007e 0x244298809880c3 0x8d45a28e25050e 0x4f4750880f0206)))) (q (q (q (w 0x184089803f0002 0xfe2e4803f061e 0x1867b9803d1311 0x210a01fc5c7007d) (w 0x1dbc3334067807a 0xf40c481348123 0x8404882850206 0x41508b0d0b86)) (q (w 0x4c2010c08f007e 0xa1c16e899f013e 0x16f47128c2b03a2 0x40c08982350b86) (w 0x1e64750880f1a46 0xfc000814d0042 0x624573810a8003 0x171c00040218962))) (q (q (w 0xf649680018b92 0xfe00085bd10d1 0x17fc06382f10c11 0xfc2978dfb12ca) (w 0x223401e8001025a 0xcda000c5c70002 0x12c23283c908d6 0xf6304835713ae)) (q (w 0x342a000c001181d 0x14bc367848b09a2 0x240078114807f 0x4613408f85de) (w 0x448180c08003 0x2f72048c5bd0b8e 0x9c37d409981e2 0x16f474540a19b22))))) (q (q (q (q (w 0x2f82048c5c70122 0xbdc17a8e491546 0x2445dd80008183 0x109436888988003) (w 0x33e22180ce8123 0x44a072c29d01c9 0x13345cf41038f62 0x21a443e829d0b3a)) (q (w 0x22cc32c86170daa 0x2e2c41d41158ca6 0x32407241178daa 0x39636a887d102e) (w 0x39ba048c0910da5 0x4b6177800f05d6 0x44a098c1951cbd 0x794089413583e2))) (q (q (w 0x4f60f78112826f 0x44a0aac1bd0225 0x854089406f80de 0x5d610381f482b3) (w 0x44a0c5c20703f1 0x6fc089418d83da 0x1a60348112832b 0x44a031c0630225)) (q (w 0x1b408941978426 0x1d603a811280db 0x44a0ccc1b50225 0xca408941b583c6) (w 0x6fe4be8112837b 0x2c4a0e6c4af0225 0x257c08941cf840e 0x78e259811283ab)))) (q (q (q (w 0x44a0f2c20705c5 0xbb408941e7970e 0x7be5c0811283db 0x2e5a0f8c2071711) (w 0x2e0c08941f5840e 0x7fe5ef811283f3 0x44a100cc310225 0x255408942139876)) (q (w 0x8666428112842b 0x44a113cc870225 0x251c0894229985e 0x8e64b58112846b) (w 0x44a11fca8d0225 0x346c0894241998e 0x94e2ef81128493 0x114a12acdf70225))) (q (q (w 0x81c324426d840e 0xa16649811284df 0x44a146c8cb0225 0x253c08942939906) (w 0xace64c8112855f 0x44a15ac42f0225 0x305408942b98bb6 0x6ae0d581128577)) (q (w 0x44a15ec4fb0225 0x300c08942c39276 0xb666088112859f 0x44a171c45f0225) (w 0x6cc08942e99e2a 0xbb666081128367 0x13b2177c5ad0225 0x301408942f1840e)))))) (q (q (q (q (q (w 0xbd6787811285e7 0x44a17bcecb0225 0x81c30c43038bce 0xc46103873e861f) (w 0x44a18bca890225 0x3b44089431b952e 0xca64fd8112863f 0x44a195cb7d0225)) (q (w 0x8b408941fb83f6 0xcb66eb8112845b 0x44a19bc3a50225 0x7dc089433f9d6a) (w 0xd065af811283ef 0x44a1a2cd130225 0x1a1c08941a38346 0xd66554811286a7))) (q (q (w 0x44a115c22b0225 0x2dcc089435f897a 0xdb6502811286cb 0x44a1bcca690225) (w 0x14dc089437b971a 0xbfe17f811286ff 0x44a16bc2d70225 0x81c2d743878dae)) (q (w 0x67e0cf81128713 0x44a091c1230225 0xd1c0894307860e 0xe061c08112868f) (w 0x44a1c6c20707b5 0x26408943958d4a 0xe5e103876e8133 0x44a030c20700c1)))) (q (q (q (w 0x17c089405380a6 0x6060c0811280bf 0x44a094c1290225 0x464089407b80f6) (w 0x81e10382c48233 0x44a0efc1df0225 0x2a2c089403b8076 0xc161828112858b)) (q (w 0x44a073c0e70225 0xa2c089405980b2 0x21e04381128517 0xd9a089c22f0225) (w 0x72117c009001e 0x53418c4367801a 0x9446d87188733 0x1c8c2dc839d8002))) (q (q (w 0xe121cfc001004a 0x227424f43858002 0xcc0b181651ba2 0x8741148a470292) (w 0xce30e865105aa 0xcc48d80c31991 0x19446b80171646 0x1d4445829b0a5e)) (q (w 0x38410a40179b72 0x1dfc2a4801d1132 0x222c1b6801710c6 0xe7c13d87ad1b72) (w 0x53407e40178536 0x5e1cf8385002e 0x19f2019c1630631 0x5e2dc8dfb002e))))) (q (q (q (q (w 0x745758b1106f5 0xa6c2a4877f084a 0xc2449389a08187 0x384c4de865107d6) (w 0x3f621383570362 0x185c4938033007d 0x357c33f86771646 0x69c17986ce807f)) (q (w 0x3f441a803f0996 0x235c0f6801d192e 0x222c061806510c6 0xe1414d812d002e) (w 0xe7c03a827b06da 0x19f46dc839f0732 0x252416b81ee802f 0xfe0af821103fe))) (q (q (w 0x30e0ff89490e8d 0xfa00bc0171bf5 0x16e400b403f829a 0x3f600087d6802f) (w 0x4b600080170b95 0x8520d8c01701f9 0x36c72342119ce6 0x1b5408a80c91de2)) (q (w 0x7410286fb0066 0x1eec03a829b0422 0x1d40fc8608822b 0x20ec0cd81a68453) (w 0x1bec01986d50452 0x454108801d040a 0x6c414d801710d2 0x368413d839f06da)))) (q (q (q (w 0x1d43044115802e 0x5c08a8e068337 0x1bec01386ae822b 0x5c08a884a834f) (w 0x8bc0868368822b 0x4361b6803f807e 0x6c408680171b41 0x9ec1cf812d022a)) (q (w 0x534061410d8002 0x5c086884a8187 0x369c00bc01710fa 0x5a086c001004a) (w 0x5a418c41158b76 0x1bec6dc8dfb025b 0x6c42a081828363 0x5e00b810d022a))) (q (q (w 0x5a086c1ff0cad 0xcc37d41158b6e 0x45608a8df88307 0xb5a0d8c0010071) (w 0xaec6ae40d781ae 0x1c8c01e884a845f 0xa64064813285af 0x4ce08b86d50c8e)) (q (w 0x43eb884b0306 0x740c1c7bb049e 0x5c2df81148533 0x4560008c70802f) (w 0xd0e00083430f3d 0x1c84389842703c1 0xd7400e819b06d3 0x66e1ab808f157a))))))) (q (q (q (q (q (q (w 0x7ba0f0c1e10e25 0x1d40f6835301d6 0xc74212836503c2 0x36c77941e18da2) (w 0xcc35c86bd18f2 0x1f1421380970dc2 0x9ec39887d50f8e 0x20e206dc07506ee)) (q (w 0x2ee415741d783ae 0x19142cf862886db 0x85405f8cc90c2a 0xc641bd816500ca) (w 0xcc35c86d306da 0x5961d4827b003a 0x720ebc1d71059 0x36c0b286ed048a))) (q (q (w 0x1324281801d06d2 0x5c00d83430336 0x78206dc00104f6 0x6c13d80db01a2) (w 0x250206dc001002e 0x59600080170036 0x58c0fb8b710261 0x227204cc1630132)) (q (w 0x66e7508d8b0a62 0x12fc32c87530461 0x3d44466849f0a92 0xe6c04c86b90336) (w 0x93c264827b004e 0x5940bb81d11d42 0x5c00080db0616 0x195c179868a8133)))) (q (q (q (w 0x233432880c71ea6 0xa6c2138f130efe 0xc041cd8ea11ea2 0x36c13d817706d2) (w 0x31e00080170036 0x596750823b1ea1 0x740bb8b0f018e 0x357a063c00101b6)) (q (w 0x249c4598661013a 0xe6c78986510ca6 0x1dfc3a988110602 0x13247508f51084e) (w 0x5dc06381d706d2 0x400d80db003a 0x5dc0b2827b002e 0x27600080db003a))) (q (q (w 0x5c04e80d10131 0x400d8da68133 0x41204ec099002e 0x27440d81690632) (w 0x23455e40998132 0x98c2938274811b 0x2540568c5f0d22 0x22fa04ac143029a)) (q (w 0x25452381ad025e 0xd9c0a180bf01aa 0x234388817d0e46 0x1c4c2138941006a) (w 0x140c5e78f071d2a 0x22dc04c83670992 0x1bf4382827b0e42 0x369c00080170036))))) (q (q (q (q (w 0xd600080170036 0xc6400081091d41 0x41404c814d006a 0x2640a680350632) (w 0x6c5204035811e 0xd404ac001002e 0x27671580348133 0x3642056c1150069)) (q (w 0x31e42e875b04be 0xd4c18e83651ce5 0x93c14d84c9018e 0x31e013884b132a) (w 0x58c0fb81ff0125 0x39411481328127 0x212c12784270126 0x2bcc2dc80c7003a))) (q (q (w 0x26404e8035002e 0x27601a8b05015a 0x8ba056c1090f8d 0x8d4056803f0186) (w 0xd4000809d029a 0xd601a85c50132 0x151c01a403f8412 0x1ac73040998002)) (q (w 0x195424f89850726 0x188c1b886d1063a 0x411182d51a46 0x1bd204ec84500ca) (w 0x6c2c4809d004e 0x14cc14d8001002e 0x5f2013c0350132 0x348a04ec29b0556)))) (q (q (q (w 0x20d437a8baf06ae 0x7464b8877013a 0x14cc3a98853004e 0x9e04c803f006a) (w 0x9c01fc53310e9 0x14cc2fd4027806a 0x9e01380350133 0xd42c481091539)) (q (w 0x9c00080170036 0x2b61ab8b5c804f 0x9e01a8099004d 0xd5c21f40c3822a) (w 0x3562dc8026818f 0x278a06dc5c5004d 0x19a46e985691ce6 0x182c658861d0726))) (q (q (w 0x4161dc8eee81cb 0x212c17380e50d5e 0x1b4418e81db095a 0x20ea072c24f04f6) (w 0x81437d809d018e 0x39400e875b10ba 0xd404a80171a1e 0x9c71580d510fa)) (q (w 0x212a013c0db0186 0x35439180358212 0x400b801b004e 0x2ee2013c08f01b6) (w 0x39ac12582af02d6 0x28b4053819307a2 0xcdc0cc859300ba 0x12c42dc8187059e)))))) (q (q (q (q (q (w 0xc8c0cd8abe812b 0x38435c80bf0962 0x31340b682fb0832 0xb9413d80010036) (w 0xc8c7a88017004e 0x31342dd85b9012a 0x2c3425880010036 0x256013827b002e)) (q (w 0xbc172816d0621 0x14041c6409d8962 0xf9c13482fd0342 0x19413782fb0c42) (w 0x27425885331a46 0x30e000801b189a 0x5c01380950b72 0x23bc539409584f6))) (q (q (w 0x2fcc3b9814b032e 0x16c4008810300ba 0xca41248ae102da 0x3fa063c4b10402) (w 0x61c2e581310b62 0x31e25882b5018e 0x313413d8b0d0186 0x25400b801b004e)) (q (w 0x9a421940c38002 0x13c41f281cf0342 0x12c40c480210486 0x6c6268b0d018e) (w 0xc4c0f840218002 0x35620a810b1792 0x2b340d083dd04d1 0x166c273857b039e)))) (q (q (q (w 0x74213829b1abe 0x400d8c4d013a 0x5c258875704f6 0x82c13e40db804e) (w 0x19fc312861705aa 0x12c43ab824d01b6 0x9ec5868095018e 0x5c013801b189a)) (q (w 0x35206dc29b0002 0x12c406d88170d1e 0x2c3404a80c70a7e 0x9c00d8c4d04f6) (w 0x3f44258001002e 0x25443e80950186 0x2bdc3b9814a8187 0x8c1a88bab0216))) (q (q (w 0xf940558aef03ca 0x3fc0c480210486 0x254063809d0186 0x12c4000801b189a) (w 0x9c13d8017161a 0x9f41aa859a813b 0x196432986171166 0x6b42738b208187)) (q (w 0x6c01a8c4c818f 0x5c013809d0002 0x33d40114035812a 0x90c1f280ab15de) (w 0xd407f81890042 0x2740a6800d012a 0x6c0138c4d161a 0x6e00b827b0002))))) (q (q (q (q (w 0x9e74580218b6e 0x5c047801b048e 0x25601087ba806b 0x1141ab81750a25) (w 0x2ae04782d6813b 0x854055808d1d29 0xd5c16283c109fe 0xd1c04780210002)) (q (w 0x740108e8b002e 0x23404e8d22811b 0x842958035011b 0x23201ac01b0b7e) (w 0xd440478abd06ba 0x2a640138017006a 0xd600d85bf006a 0x534046c3190071))) (q (q (w 0x91c175803a813b 0x8401a8d7c8077 0x3561e78f008157 0x111c025839301b1) (w 0x33c48a8cfd084a 0x6c00b827b0da2 0x1d4067829881b3 0xd4010801b0156)) (q (w 0x840d84035802e 0x53415d81108157 0xd401340ab8156 0x36e010893e806b) (w 0x24c37d4035806a 0x6c2df80348127 0xb0c16b801c806b 0x23c29288030076)))) (q (q (q (w 0x8400d801706ae 0x1c8a01ac035026e 0x23e403a838301b2 0x5c18e80cf0076) (w 0x25401a80210036 0x8401a8d7c8077 0xd401d801d0306 0x6c2df80db0042)) (q (w 0xd600d85bf004e 0xd401080010139 0xec2df80da8077 0x4055403b8036) (w 0xec69180350042 0x6c2e0801b0b7e 0xd61ee8b408043 0xd426d81bf0215))) (q (q (w 0xb641e080b105ca 0x94455b825306b2 0x16dc49f80358962 0x9ec00b801b161a) (w 0x6c2df80270042 0x4e443380ba802f 0x357200dc98d0d3e 0xc62010c14501ae)) (q (w 0x5c49640279c9a 0x5c00082028077 0xce019836c812b 0x86031814d0041) (w 0x210a04ec2350219 0x9c4296829b06ea 0xec00b8095101e 0x24dc04184a6812b))))))))) (q (q (q (q (q (q (q (q (w 0xc74368838703ce 0xcc37a40ab80ea 0x203c1d4837b0156 0x1c74032801704f6) (w 0x2546e38001004a 0x19a019c03b002e 0xee00b80330a5a 0x35fc6e380650139)) (q (w 0x53401d88450e3a 0x401280170066 0x16ec00b8e0f0b6e 0x1b52019c0171c1e) (w 0x42a01dc6af02b6 0xc2408240678626 0x2762dc8032812b 0x27470140ab81fa))) (q (q (w 0x23474640b1802e 0x1840a6809d0002 0x1bcc6b4408d802e 0x11c05f821d0daa) (w 0x7b41c389eb009e 0x13e03a821106a6 0x12ea049c09d0125 0x19540838f13065e)) (q (w 0x122c4d586150bd2 0x57205dc0c90536 0x2ec0d682151772 0x13c00e80930daa) (w 0x21f4391837100ea 0x9ec3ad884b1d1a 0x132400b809d0a82 0x401280330162)))) (q (q (q (w 0x27400b88d30156 0x9c391404f811a 0x9404e80171d1a 0x274469804f0002) (w 0x5e01985bf002e 0x2294013c2f50429 0xce4968017073a 0xbda027c0171149)) (q (w 0xa5c7a1836f01c6 0x1c2c383871306ea 0x5c381871d0e42 0x2360198001004a) (w 0x13c049c2f50255 0x236019808d00ea 0x23425b80cb1739 0x3132046c033002e))) (q (q (w 0x259c04ec113114a 0x40128033011a 0x2c602780ab802e 0xc64041801b0309) (w 0x4a452380df1676 0x48c095823902ba 0x2ac03a80b1032a 0x94019808d013a)) (q (w 0x3c4200dc0170002 0x12d455b87231a62 0x13c019c01b0b6e 0x16dc1468226811b) (w 0x6c019808d013b 0x2362db801a8067 0x852019c0331259 0x86410a40ab81e6))))) (q (q (q (q (w 0x2c60fc8075008a 0x2ee00b808d0f39 0x16a42e783571af9 0xcc2db828d0782) (w 0x2f8405d801b036e 0x11440e81ee819f 0xd7c0d940d797c2 0x6dc06b804081b3)) (q (w 0x6c01980cf0d06 0x168c2bb40418176 0x99427f83e5051e 0x16dc0db808f0782) (w 0x1a0c40e8910811f 0x23e2db81b7011e 0x35f2067c06d1221 0x16dc020806d011e))) (q (q (w 0x10600d80330176 0x12345e1408f809e 0xa242bb81850b0a 0x8ac6b4802901be) (w 0x364023834f042a 0x173c11f800b046a 0x2743418a9f0156 0x23c0db85b70162)) (q (w 0x4019804100ea 0xa940ef40338036 0x8e452381350a96 0x1060ca897300be) (w 0x2fc6738a531495 0x1c1434a82251156 0x3b426a40478f6a 0xc7c5c980af1746)))) (q (q (q (w 0x23e0ca8973036e 0x1ee55b81d900f5 0x56410e8dcb1155 0x6540678011026e) (w 0x1ec391804b00a2 0xa94023808f003a 0x1b40ef82970562 0x6dc020804b0286)) (q (w 0x6544b9805f00a2 0x23400d80330176 0x20c2258126808f 0x153c15880b70102) (w 0x2cec75d854b060e 0x8e40ae8a47036a 0x2e4c4b9805f0256 0x77a02fc195096e))) (q (q (w 0x137402f806d0b4e 0x6544b98047096e 0x6c01980bb036e 0xc1a02fc04f008f) (w 0x6d418c8b3b0106 0x8e40208a4702ba 0x1d402f81b7032a 0x10600d8033008e)) (q (w 0x1042db80351c1d 0x2ec00d819512e6 0x28dc029401b8066 0x2f3c78381a90286) (w 0xbd40a440338386 0xacc01980218042 0xc9c006814d0002 0xce49680170036)))))) (q (q (q (q (q (w 0x50c02982a305ed 0x25cc0e18bcf1e0e 0x860a68021032a 0x5345e780871d29) (w 0x5c1938021001a 0xcc18c80218002 0x24e200dc01b029a 0x369c00d4033802e)) (q (w 0x6a01ac001004a 0x60201ac0350b82 0x6a020c15d008a 0xd409686fb0b76) (w 0x1d4049401b8036 0x11e25b80ca806b 0x14e00b877d0035 0x40128a410035))) (q (q (w 0x1b600d85bf00bf 0x1b6036802700a5 0x1b42e281af0c95 0x16fc036c0530036) (w 0xd402f407b8036 0x6f201ac07b00a6 0x17a040c2130ab6 0x2bdc040815d00ea)) (q (w 0xd425b8e711726 0x14c03d81950036 0x313201ac01b0b7e 0x251430e4027804e) (w 0x87418486d305aa 0x57479c80bf01be 0x35a410a8a470082 0xc1400e805f00ea)))) (q (q (q (w 0x4012802700b2 0x16e40ca897300a2 0x1ec01a81fb052e 0x6c2df80530036) (w 0xc642e28020804f 0x9c0a6801b00da 0x36e400dc01b0b7e 0x357413c87468043)) (q (w 0x945208020804f 0x10602780358002 0x1040108b5b1585 0x102010c0210b8a) (w 0x8601a80211eca 0x40128aab0035 0xd600080250e46 0x5c3cb85330035))) (q (q (w 0xc242bf8f128083 0xe441c98835003a 0x374c035804513d6 0x14cc032865706b6) (w 0xd4010801b06e2 0x8400d88cf153a 0xd22029c041006a 0x23f401483dd115a)) (q (w 0x2d441918363159a 0x425883970b96 0x8406085030036 0x14c01f4029806a) (w 0xa602080290036 0xa401fc0170ef9 0x275c26c8a528083 0xd5c494823708f6))))) (q (q (q (q (w 0x8400d826f008a 0x59c0c24053806a 0x51447c811b05f2 0x294c54a84150372) (w 0x292c1f9862f069a 0xc7436880f312a2 0xd401085b90002 0x2b64335405980a6)) (q (w 0xa5c06f8163016a 0x32c431282d50daa 0x3c4c3578659043e 0x6c1c983b9082a) (w 0x17e01a8021119e 0x18742fe8927003d 0x32c416a83a3042e 0x1abc36a821f053e))) (q (q (w 0x374c1a482db17b2 0xf3c23686fb00be 0x1d6c42e883b012e 0x140c264801b06ee) (w 0x14c01a88cf0b72 0x841b88059003a 0x20040148041022a 0x16e442580290b72)) (q (w 0xa42dc887d0052 0x6c1cb808a803f 0x10400f80210b72 0x371c00d401f8052) (w 0xa42dc88d28053 0x6a00fc01f0036 0x7c2dd801b927e 0x3d6200fc01f0b8a)))) (q (q (q (w 0x24dc09840298ed2 0xd22020cded1436 0x24dc464834b03fa 0x5346f683771436) (w 0x534068804080a7 0x5c00f8327006a 0xc9c02985c50042 0x8401a801f002e)) (q (w 0x6c2db801f8002 0x250200dc01f0b7e 0x7e00d8001004a 0x8600d8e8b0b6e) (w 0x5c00080790f05 0x6c00b87f2806b 0x19429880e68083 0x2ec40ca804712de))) (q (q (w 0x4203839501e6 0x34407340478036 0x6c0008dfb0a62 0x572029c041006a) (w 0x124001815500de 0x16600d84b7062e 0x73432b88cf1bf5 0x14c43a8065065a)) (q (w 0x6c020804700b2 0x3a2a01ac0350042 0xd601a85b70036 0x2b8c0798b770681) (w 0xa2c079896f032a 0x6c75040478036 0x6c691803500a7 0x101c1498700806b))))))) (q (q (q (q (q (q (w 0x10403b832b01e6 0x1c0202cc021006a 0x48c095806f00d2 0x101c02080f300b2) (w 0x12202cc021006a 0x126020802105d2 0x1240208113101d 0x37ea024c01b006a)) (q (w 0x150c0d5405f8036 0x12c412981cb153e 0x64a035c1950036 0x4ac139806f00d2) (w 0x2a1c510816080db 0x15c42b6854b0346 0x6d466582ed04b2 0xc6c03482130472))) (q (q (w 0x1ac03680ef17e6 0x17c0ca812312e6 0x6c02c80410092 0x348a010c0350042) (w 0x8601080358036 0x106077806f0231 0xcc010c02100a5 0x946d380208067)) (q (w 0x170401040498002 0xd22024c04900a7 0x5a458e823519ea 0xcc034c81b00b3) (w 0x2a92019c0210092 0x14c01940498002 0x170402f80d1006a 0x377401440218042)))) (q (q (q (w 0x375450d834900ae 0xc9c00f814d0002 0x3572014c0170042 0x4019c97917b2) (w 0xa400b8021064e 0x287c1a44029803e 0xc9c0a68dd51436 0x7c01480170042)) (q (w 0x84597832680a7 0x1a400f4057802e 0xa40108017064e 0x16ec02b803a80bf) (w 0x17c02480530042 0x1b201dc01f0052 0x16450d8e5901be 0xa401a814d00a2))) (q (q (w 0x5c193801f0076 0x8200fc0530042 0x170400f80010276 0x57c0134029803e) (w 0x1dec7ac82db038a 0xcc0a68dd51392 0x170400b83270002 0x7e010801f0052)) (q (w 0x4c00d800f050d 0x2904004c01f0012 0x22007c001004a 0x16fc00740138b72) (w 0x7ac3a3400f8012 0x6c0098e06803f 0x8601f80088027 0x3d8c18081950db9))))) (q (q (q (q (w 0x2400b800f00c6 0x9608d82be802f 0xf1451c84550649 0xab453185070abe) (w 0xc0c14281d509e6 0xe041398a530022 0x7340ef834901d2 0x233c004801b045a)) (q (w 0x286a008c195001e 0x47c20f8381004a 0xc5c07980470482 0x4425b8a6309ca) (w 0x400b804f032a 0x24009800f0036 0x2400d821a8003 0x16fc00485c50002))) (q (q (w 0x1040f540018012 0x846208f2f1c0a 0x171400d800f0002 0x43c746400f8012) (w 0x3c00485b90036 0x343a000c0210002 0x242dc80010036 0x42df80088003)) (q (w 0x403980088003 0x2004c2c10003 0xb2c000400f9dce 0x4e007892c8023) (w 0x200bc25b0001 0x7a4000401b84ba 0x960f980008043 0x2013c13d0001)))) (q (q (q (w 0xb1c00040298f92 0xd616480008067 0x201dc1570001 0x984000403f831a) (w 0x11e51780008083 0x2024cb090001 0x1c7c000404f83c6 0x15e572800080a7)) (q (w 0x202cc7cb0001 0x268c000405f8282 0x1a6595800080c7 0x2035ca770001) (w 0x24168406d9a3a 0x1d6136800080e7 0x203bce170001 0x31b4000407997c6))) (q (q (w 0x20616f800080f7 0x2041ca270001 0x3abc00040878382 0x2366de80008117) (w 0x2047c2bd0001 0x30040004093935e 0x2761778000812f 0x2055cf1b0001)) (q (w 0x2da400040b184ce 0x2de18a8000816b 0x2044c0890001 0xdfc00040bb867e) (w 0x32e17f80008183 0x2067c5590001 0x2404d40d19be6 0x26e27c80008013)))))) (q (q (q (q (q (w 0x206bcd570001 0x5400040d986fa 0x9c71980128003 0x7c33240138022) (w 0x7e1268034802b 0x15a06dc75b00e5 0x11c453040df829a 0x240268d6081c3)) (q (w 0x2606986170e2a 0x9fa026c6450619 0xd6405d401f803e 0x38e01384b70026) (w 0x39601385bd1c1d 0x39e01483a9101d 0xfb449a80d51739 0x2bdc1b4804b0612))) (q (q (w 0x3942dd834509ca 0x9c25b8567003a 0x5c20e8199014e 0x4c01d803501c6) (w 0x203a06ac0271c1e 0x35440740ed804e 0x47419a40d5804e 0xd1437481dd0286)) (q (w 0x28c20e819905c6 0x4c071809f002e 0x53401384b70076 0x39401a80d501da) (w 0x4c013803f01ce 0x2ea00bc011006a 0x92420e835900da 0x12dc01d80170026)))) (q (q (q (w 0x16e400b409f804e 0x27e013809f1d1a 0x28e05d806d0839 0x75204fc09f0021) (w 0x21c016c19f005a 0xd401f80130052 0x5e0088017013e 0x9543748dcd0715)) (q (w 0x3c25b409f832a 0x20c0098017013e 0x24c0ce400f802e 0xdc20e80b70062) (w 0xfc25b8a6309ba 0x3c0ca80270076 0xcf201bc013002e 0xbb41b580bf052e))) (q (q (w 0x12c10e807f04e6 0xdc11c8159013a 0x16e40ca80510542 0x20c0098017001e) (w 0xae4051400f802e 0x4c0078027096e 0xd6440740178076 0x5c01384b70026)) (q (w 0x9e04080178022 0x36201bc5710069 0x10740b080270642 0x44009800f0076) (w 0xfe0d08086804f 0x3c2df8017004e 0x69406580b4801f 0x13c0188084802f))))) (q (q (q (q (w 0x20403781870296 0x4c01d80cb083a 0x4c00b8011001e 0x17c0674017801e) (w 0x9e009800f0182 0x584040806f1cc5 0x4c0138017083a 0x9c01f803b001e)) (q (w 0x16405d40178022 0x9c01d841d005a 0x2f2016c0170026 0x23c016837900a6) (w 0x16fc009800f0b72 0x21a007c017004e 0x3e00781a1004e 0x5e2e380139b72))) (q (q (w 0x3a013c53d001d 0x1624007402d9b8e 0x16e4691403b8b72 0x14cc169403f801e) (w 0x16f42a3800e8097 0x12c007404f8b72 0x13c01d85b7007e 0x217406d403b8b72)) (q (w 0xeac47c403b8076 0x2ccc0e9830e807f 0x842c9404b9726 0xa5401980630372) (w 0x348c0074021851e 0x3a028c5bf009f 0x16e4029c8170a7e 0x3a037c04f00bf)))) (q (q (q (w 0x24fc007407f9882 0x2162df85b70103 0x52043c35b0119 0x56007807501f6) (w 0xafa010c0d10041 0x2bc33c807700c6 0x1a0407a406381a2 0x12d404380150eee)) (q (w 0x8677d8020802b 0x16c17886010671 0x71c07a8021004a 0x1f418e86d10b96) (w 0x21403782a106c2 0x36e401d8dc70a66 0x22404d4021801e 0x1bc6e3802100b7))) (q (q (w 0x144a010c00f0076 0x9417880758aa2 0x3d40b8806306b6 0xc7436886ff007e) (w 0x8404282a1001e 0x5201fc06f0076 0xec01f84b50d1e 0x21c4010808500de)) (q (w 0x8400785390b72 0x56037803b00b6 0x38b201dc35700d1 0x3c29c8021002a) (w 0x862858032802b 0x3c01fc5330241 0x1db41e0405b802a 0x359416e80b300da)))))))) (q (q (q (q (q (q (w 0x5e4367817f056e 0x21140248047019a 0x170c37d853300c2 0x534007805b0b7a) (w 0x264007405b802a 0x16e0078db900b6 0x16c2e280150056 0x4200ac05b0b8e)) (q (w 0x6940c5402b8086 0xd601a801104d6 0x42021c1170f39 0xe4427284b70a16) (w 0x16e19089d100e2 0x16e02d80470cad 0x52030c0df0029 0x1946dc8dc700b6))) (q (q (w 0x5400785331a46 0x18e023807880b7 0xca034c5b900b5 0x1d2019ca070316) (w 0xd240128dd306b6 0x9600a85bf01d2 0x5401288ad00f5 0x1b4c0bd402580b6)) (q (w 0x16a036c0bf01ba 0x8423c405f80be 0xc7452583d7014e 0x16e4434800f03ea) (w 0x16c00a806301d6 0x8602f800f0a7a 0x8425b81f519ad 0x10a010c05f001e)))) (q (q (q (w 0x1abc4c8861d124e 0x1bec5968cd50d72 0x1a4425801d0fae 0x3c02d80150b7e) (w 0x17c031803b00be 0x14e402d8e2d0042 0x9402f403b801e 0x14e402d8e2d0076)) (q (w 0x1b43c64025801e 0x2fc78f86430ca6 0x1ab201dc01d01ba 0xec4168849079e) (w 0x13cc00380b908d6 0x24435c87d709ce 0x2fc4e88bc509be 0xe4c3ba8089003a))) (q (q (w 0x51c06e81850522 0x376c018810500e2 0x210477986ca8077 0x16e4285803b1062) (w 0xd400880ad0092 0xa4400e83910726 0x2fc16680dd0062 0x1c46ed87750112)) (q (w 0x540128003000a 0x17c007853d00b6 0x22c37d400380c2 0x9600a80118b7a) (w 0xac01a40038006 0xc60b980568057 0x19201ac17314ad 0xc00785330b8a))))) (q (q (q (q (w 0xa01dc063002a 0xec4ed40438b82 0x37c40804049801e 0x3240a7886f0c3e) (w 0x1b3435487950b7e 0x7429c8dc70f9e 0xd401d800f0042 0x8600a80030092)) (q (w 0x12403480f900f1 0xa3a01ac0150006 0x2c02080e90066 0xec0108043006a) (w 0xa42005c015001e 0x1c46ed81470952 0x2c001801500be 0x374031802a8017))) (q (q (w 0x5bc0a38a31028a 0x3c00a8003165e 0x20c001c0250016 0xb9405880f68017) (w 0x3c6dc80158962 0xbc6dc40218006 0x86001800f0042 0x178c0048c5b027d)) (q (w 0x6b4184840f0c8e 0x12c462685b303e2 0x2600e8003001e 0x20343cb89530505) (w 0x13a415385f50e3a 0x9678386b913e6 0x19dc4f0859d1029 0x103c32389270bc6)))) (q (q (q (w 0x2c8412b84e70612 0x1ac04b80070376 0x942588c4d0012 0x8400e865f0da6) (w 0x16dc35c8003001e 0xbc00a40219e0e 0x16ec2dc8020802b 0x3cf419940218016)) (q (w 0x963e387c10d7a 0x197c1108d551155 0x3c1c00e802510ee 0x1c2798a0a804b) (w 0x2ac3fc805d05fa 0x6436140078962 0x178c2f588090e76 0x103452f864700aa))) (q (q (w 0x2401280070792 0x3c1c02886b90da6 0x746268021001e 0x6600180150cbe) (w 0x1fc00c85c5009d 0x3a00cc0030106 0x6600c802193b6 0x1672012cc7102ed)) (q (w 0x185c33b8281018e 0xc247868647124e 0xae21484b11d0a 0x284c07881910001) (w 0x61ef805912f6 0x5b4017804715c1 0x87c0d340338006 0x37a201ac00d123e)))))) (q (q (q (q (q (w 0x28201bc003006e 0xd405f80370186 0xc006887d176e 0x1b540078caf114a) (w 0x16e442585b90066 0x13c02886b913b6 0x360078019004a 0x6ec5708d790119)) (q (w 0x42c2788af7071a 0x16400787d315ce 0x282a019c0030962 0x6c1f484f305c2) (w 0x2ac02c80330c42 0xde00185b90962 0x324140804d0c29 0x3c2dc8caf0daa))) (q (q (w 0xdc369801d0d72 0x22940278051001a 0x1b2a006c0210032 0xde06486c30a76) (w 0x4c201dc5c10019 0x11c02c8af713fe 0x27b408584b10066 0x7a019c00301c2)) (q (w 0x88c01b8ea3123a 0xc400786b9004a 0xcc0018001003a 0x171400c800d0076) (w 0x3fc6204001801a 0x40068003001e 0x53402b80188003 0x276c00689390002)))) (q (q (q (w 0x14cc06b4001801e 0x662e2800d801e 0x7c2000c00b0001 0x15941898af70152) (w 0x12c45168757012e 0x2e0018083001e 0xa41f483210ebd 0x2c0358087012e)) (q (w 0x4c005c0030962 0xb42dc80010027 0x12c455b401f8b72 0xc600f8080804b) (w 0xc2019c01f0fad 0xf7c54040378b7e 0x834107891e8077 0x2eac011404187aa))) (q (q (w 0x12c41ab86091202 0x19a021c0450006 0x3c01481f10eae 0xfa2024c0030106) (w 0x21b412b801b03a6 0x12400283210c42 0x6e055868f000b 0x1e5410380c507a9)) (q (w 0x20c1c4831d0d9a 0x12600785390006 0x14e436680410f29 0x10c043801a809b) (w 0x12432f804d0962 0x7c007853305a6 0x404180370d72 0x7c39180030066))))) (q (q (q (q (w 0x1b2c06280408037 0x1ae4007853d0f26 0x20c01b801b0066 0x6e00f87230006) (w 0xcc0a8801f0da9 0x6e00f87230036 0x95c2ab81d30ce9 0x8c5e4832110da)) (q (w 0x2c258808700b2 0x14e409240378006 0x40078085006e 0x22b401140378036) (w 0xd405f800300b2 0x3c3ba86d5195e 0x20c01b80850036 0x400f80330006))) (q (q (w 0x1abc04a8d0a8047 0x247c30a821f0c8a 0x32bc43e80c9014a 0x8c00e88690daa) (w 0xdc042801b001e 0xcc00180010106 0x20c3ce8031003e 0x6c06f801f0006)) (q (w 0x212200dc5bd0003 0x7e40a88751b12 0x1b0c3648d890d9d 0xac67f84568047) (w 0x3c742829d0612 0xae00184b1189a 0x1e243cb8d890f1d 0x1b4c00f80230056)))) (q (q (w 0x542e4801d0cbe 0x3c2e18c4d0b8e 0x5600082a10006 0x3c00a801b1b41) (w 0xcec1c740158042 0xc845d5886d0552 0x11c02c86210052 0x3c1c484b1004a)) (q (w 0x170c2e385bd0542 0x171c016401f8006 0x5600a8001003e 0xd5c1d0803b0781) (w 0x5a00fc003008a 0xac001002a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,13020692632),(1,1589363),(2,319903810948424822068977390296827278999666),(3,41875712501564687461550361119158231154),(4,22655896030646290642867389216399239960199830962198),(5,1139539913844842690),(6,1966274),(7,1589294),(8,13020700831),(9,1139542662892347586),(10,106663232340000),(12,1843394),(13,16980131992),(14,1753174),(15,76171182131343341976674498),(18,76171182131349939314876530),(19,1589351),(20,873796743262683250),(22,16108044482),(23,1058472920454586482),(28,1135030264285872161),(30,4766908537164418484842665267691551),(31,8855446067260835618849),(34,14698537099),(37,8523413693780991590447),(39,16107815106),(41,16913121474),(43,13020430495),(57,819234),(63,15436726466),(64,16913400002),(65,1499250),(67,129207784562827),(69,106665581207709),(85,132506923581613),(112,123709756711026),(127,1058472921126355058),(133,116561924391106),(199,16913399911),(228,130869429999517199419834399),(232,156),(281,8302021240248908120221),(286,1013429226861772953),(315,1017933926738837618),(441,120410550649032),(467,12953255960),(490,160949132097927575430135726094),(495,120410953375858),(507,1013426478418247825),(600,129208120270962),(839,1085496717980852429),(947,76473229046746468576673906),(993,8486367044206531452959),(1040,105563720744993),(1078,1058473471284658290),(1101,9150593972441799458873),(1129,16913350703),(1152,120410080436338),(1289,129207314825355),(1300,129207382008013),(1327,26599578134303431016497166),(1342,114363102478471),(1375,571996609764109550677930729494),(1392,614091105937023891002551746674),(1514,7600923336362504347663),(1574,1058472916629209118),(1663,8265069173412978876431),(1681,16107814959),(1744,16913317935),(1756,16108011567),(1863,7600923336367873310753)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577967 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x4045801b0df5 0x54c1d34015802a 0x542de87231096 0x4400085c90002) (w 0x284c01440018002 0x12c41ef8277005e 0x11fc51440118006 0xc3b3801e802b)) (q (w 0xf40138840802f 0x5c012801d0f3a 0x4c391804f0006 0xf240034013809e) (w 0x1f54213800914be 0x313400787c717aa 0x103a003c01d0006 0x2afc0e483090c8e))) (q (q (w 0x21f4069829b084e 0xc25885bf0b72 0x226c67f83d48013 0x3c06980070012) (w 0x740018c4d0b72 0x1e7400985bf0022 0x1e03f80130b72 0x2b8453e83b106e5)) (q (w 0x1c1ab80451202 0x20c00180130b7e 0x2c69140078006 0x3c6dc8081001e) (w 0x14c005c5b90013 0x1a3c04380048023 0x12c405580110096 0x240038003001e)))) (q (q (q (w 0x2c6d0800e800b 0x640018083000a 0x3c2dc803e800b 0x1e0028039000a) (w 0x21b4747853b0f85 0x8cc19d833107ee 0x38411e83570216 0x53423b801508ca)) (q (w 0x144108001000e 0x3fc43440058006 0xc00385bb000a 0x1c2e285bb031e) (w 0xe00385bb0e46 0x3a002c5b9005a 0xe001800511a6 0xa002c16303a1))) (q (w 0xc000800500ae 0x1cd4000c00d0b8e 0x63f480008007 0x800300e5) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h6 h13 h20 h22 h26 h30 h55 h59 h62 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577967 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z4102 u62 62),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u82 Z1109 82),(R u98 Z2160 98),Z3496⟩,⟨Z398,(R (R Z1366 u31 31) u59 59),Z2365,Z3866⟩,⟨Z564,(R u98 Z1739 98),Z2699,Z3963⟩,⟨Z821,(R Z1980 u47 47),(R (R Z2991 u26 26) u62 62),Z4034⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4118,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1191,(R (R Z2221 u111 111) u123 123),Z3617⟩,⟨(R u65 Z441 65),Z1421,(R u128 Z2473 128),Z3908⟩,⟨Z614,Z1791,Z2787,Z3979⟩,⟨(R u82 Z907 82),Z2028,(R u128 Z3109 128),Z4051⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4135,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1225,Z2256,Z3718⟩,⟨Z513,Z1447,(R u98 (R u82 Z2577 82) 98),Z3927⟩,⟨(R (R Z771 u77 77) u95 95),(R u98 Z1840 98),Z2859,Z3996⟩,⟨Z962,Z2056,(R u128 (R u127 Z3296 127) 128),Z4067⟩⟩,⟨⟨⟨Z333,Z4153,Z333,Z333⟩,Z1273,(R (R Z2324 u77 77) u111 111),Z3794⟩,⟨Z545,(R u34 (R u1 Z1663 1) 34),(R Z2644 u123 123),(R Z3946 u14 14)⟩,⟨Z797,Z1903,Z2912,Z4018⟩,⟨Z1051,Z2103,Z3337,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4106,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1135,(R (R Z2191 u47 47) u59 59),Z3546⟩,⟨(R Z402 u70 70),Z1381,Z2374,Z3895⟩,⟨Z593,Z1746,Z2736,Z3967⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2005 u111 111) u119 119),Z2997,Z4038⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4122,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1210,Z2230,Z3632⟩,⟨(R Z455 u77 77),Z1426,(R u128 Z2481 128),Z3913⟩,⟨(R u13 Z630 13),Z1796,Z2804,Z3983⟩,⟨(R u82 Z914 82),Z2039,(R u128 Z3116 128),Z4055⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u77 77),Z4139,(R (R Z244 u70 70) u77 77),(R (R Z244 u70 70) u77 77)⟩,Z1233,Z2262,Z3733⟩,⟨Z522,(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125),Z2594,Z3931⟩,⟨(R (R Z775 u95 95) u111 111),(R Z1875 u5 5),(R u55 Z2866 55),Z4003⟩,⟨Z967,Z2064,(R u128 (R u127 Z3300 127) 128),Z4071⟩⟩,⟨⟨⟨Z340,(R Z4157 u62 62),Z340,Z340⟩,Z1282,(R (R (R Z2328 u77 77) u111 111) u125 125),Z3833⟩,⟨Z550,(R u98 (R u65 Z1689 65) 98),Z2652,(R Z3950 u14 14)⟩,⟨Z807,(R u98 Z1932 98),(R (R Z2938 u59 59) u61 61),Z4022⟩,⟨Z1058,Z2114,Z3437,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4110,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1158,(R (R Z2196 u47 47) u59 59),Z3574⟩,⟨Z406,(R Z1391 u123 123),Z2381,Z3900⟩,⟨Z601,Z1777,(R Z2749 u119 119),Z3971⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2010 u111 111) u119 119),Z3017,Z4043⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4127,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1214,Z2239,Z3642⟩,⟨Z492,Z1430,Z2525,(R Z3918 u14 14)⟩,⟨(R (R (R Z718 u70 70) u77 77) u94 94),(R u98 Z1826 98),(R u63 (R u55 Z2814 55) 63),Z3987⟩,⟨(R Z940 u20 20),Z2043,(R u128 Z3215 128),Z4059⟩⟩,⟨⟨⟨Z309,Z4144,Z309,Z309⟩,(R Z1256 u26 26),Z2272,Z3758⟩,⟨Z530,(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),(R u55 Z2613 55),Z3937⟩,⟨Z783,Z1886,(R u128 Z2899 128),Z4008⟩,⟨(R u82 Z999 82),Z2086,Z3319,Z4075⟩⟩,⟨⟨⟨Z344,(R Z4161 u62 62),Z344,Z344⟩,(R u82 Z1322 82),Z2356,Z3847⟩,⟨Z556,(R u34 Z1719 34),Z2679,(R Z3955 u14 14)⟩,⟨Z811,(R u98 Z1943 98),Z2958,Z4026⟩,⟨Z1065,(R u34 Z2137 34),Z3463,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4114,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1180 u95 95) u119 119),Z2211,Z3601⟩,⟨(R u1 Z421 1),Z1400,(R (R Z2456 u47 47) u64 64),Z3904⟩,⟨Z607,Z1781,(R (R Z2778 u22 22) u62 62),Z3975⟩,⟨(R u82 Z901 82),Z2020,(R (R Z3093 u59 59) u64 64),Z4047⟩⟩,⟨⟨⟨Z174,Z4131,Z174,Z174⟩,Z1218,Z2252,Z3680⟩,⟨Z504,Z1439,(R u34 (R u18 Z2551 18) 34),Z3923⟩,⟨(R (R (R Z722 u70 70) u77 77) u94 94),(R u98 Z1836 98),(R u63 (R u55 Z2821 55) 63),Z3992⟩,⟨Z952,Z2047,(R u128 (R u127 Z3292 127) 128),Z4063⟩⟩,⟨⟨⟨Z329,Z4149,Z329,Z329⟩,Z1265,(R u13 Z2294 13),Z3764⟩,⟨Z541,(R u128 Z1651 128),Z2636,(R Z3942 u14 14)⟩,⟨Z787,Z1893,(R u128 Z2903 128),Z4014⟩,⟨(R u82 Z1010 82),Z2096,Z3327,Z4079⟩⟩,⟨⟨⟨Z348,Z4165,Z348,Z348⟩,(R Z1337 u94 94),Z2361,Z3860⟩,⟨Z560,(R u98 Z1732 98),Z2694,(R Z3959 u14 14)⟩,⟨Z815,(R u55 Z1961 55),(R (R Z2964 u123 123) u125 125),Z4030⟩,⟨Z1072,(R u98 Z2152 98),Z3489,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4103,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1115 82),(R u98 Z2161 98),Z3498⟩,⟨Z399,(R (R Z1367 u31 31) u59 59),Z2368,Z3868⟩,⟨Z565,(R u98 Z1740 98),Z2700,Z3964⟩,⟨Z828,Z1988,Z2992,Z4035⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4119,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1192,(R (R Z2222 u111 111) u123 123),Z3618⟩,⟨(R u65 Z446 65),Z1423,(R u128 Z2475 128),Z3909⟩,⟨Z615,Z1792,Z2788,(R Z3980 u62 62)⟩,⟨(R u82 Z909 82),Z2029,(R u128 Z3110 128),Z4052⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4136,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1226,Z2257,Z3719⟩,⟨Z515,(R u30 (R u13 Z1453 13) 30),(R u98 (R u82 Z2583 82) 98),Z3928⟩,⟨(R (R Z772 u77 77) u111 111),(R u98 Z1841 98),(R u55 Z2860 55),Z3998⟩,⟨Z963,Z2057,(R u128 (R u127 Z3297 127) 128),Z4068⟩⟩,⟨⟨⟨Z334,Z4154,Z334,Z334⟩,Z1274,(R (R (R Z2325 u77 77) u111 111) u125 125),Z3816⟩,⟨Z546,(R u34 (R u1 Z1666 1) 34),(R (R Z2645 u119 119) u123 123),(R Z3947 u14 14)⟩,⟨Z804,Z1905,Z2922,Z4019⟩,⟨Z1052,Z2106,Z3339,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4107,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u55 Z1136 55),(R Z2192 u47 47),Z3560⟩,⟨(R Z403 u70 70),(R Z1388 u95 95),Z2375,(R Z3896 u14 14)⟩,⟨Z594,Z1751,Z2745,Z3968⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2006 u111 111),Z2998,Z4039⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4123 u62 62),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1211,Z2231,Z3637⟩,⟨(R (R (R Z484 u2 2) u14 14) u26 26),Z1427,(R Z2483 u111 111),Z3914⟩,⟨(R u13 Z631 13),Z1799,Z2805,Z3984⟩,⟨(R u82 (R Z916 u66 66) 82),Z2040,Z3117,Z4056⟩⟩,⟨⟨⟨Z300,(R Z4140 u62 62),Z300,Z300⟩,Z1234,Z2265,Z3735⟩,⟨Z524,(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125),(R u55 Z2600 55),Z3934⟩,⟨(R (R (R Z776 u77 77) u95 95) u111 111),Z1880,(R u55 Z2869 55),Z4004⟩,⟨Z969,Z2065,(R u128 Z3316 128),Z4072⟩⟩,⟨⟨⟨Z341,Z4158,Z341,Z341⟩,Z1285,Z2329,Z3835⟩,⟨Z551,(R u98 (R u65 Z1692 65) 98),Z2664,(R Z3951 u14 14)⟩,⟨Z808,(R u98 Z1936 98),Z2946,Z4023⟩,⟨Z1059,Z2115,Z3439,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4111,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1167,Z2198,Z3575⟩,⟨(R u13 (R u1 Z411 1) 13),(R (R Z1392 u95 95) u123 123),Z2435,Z3901⟩,⟨Z604,Z1778,(R (R Z2750 u119 119) u125 125),Z3972⟩,⟨(R u82 (R u65 Z864 65) 82),Z2011,Z3071,Z4044⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4128,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1215,Z2240,Z3644⟩,⟨Z497,Z1432,Z2537,Z3919⟩,⟨(R (R Z719 u70 70) u77 77),(R u98 Z1827 98),(R u63 (R u55 Z2815 55) 63),Z3988⟩,⟨Z948,Z2044,(R u128 Z3217 128),Z4060⟩⟩,⟨⟨⟨Z318,Z4145,Z318,Z318⟩,(R Z1260 u26 26),Z2274,Z3760⟩,⟨Z531,Z1606,Z2623,Z3938⟩,⟨Z784,Z1887,(R u128 Z2900 128),Z4009⟩,⟨(R u82 Z1000 82),Z2091,Z3320,Z4076⟩⟩,⟨⟨⟨Z345,Z4162,Z345,Z345⟩,(R u82 Z1323 82),Z2357,Z3848⟩,⟨Z557,(R u34 (R Z1729 u2 2) 34),Z2680,(R Z3956 u14 14)⟩,⟨Z812,(R u98 Z1948 98),(R (R Z2959 u123 123) u125 125),Z4027⟩,⟨Z1069,(R u98 Z2145 98),Z3465,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4115,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3613⟩,⟨(R u13 (R u1 Z423 1) 13),Z1401,(R (R Z2458 u47 47) u64 64),Z3905⟩,⟨Z610,Z1782,Z2781,Z3976⟩,⟨(R u82 Z902 82),Z2021,(R (R Z3094 u59 59) u64 64),Z4048⟩⟩,⟨⟨⟨Z184,(R Z4132 u62 62),Z184,Z184⟩,Z1222,Z2253,Z3689⟩,⟨(R Z509 u66 66),Z1441,(R u34 (R u18 Z2557 18) 34),Z3924⟩,⟨(R (R Z723 u70 70) u94 94),(R u98 Z1837 98),(R u63 (R u55 Z2823 55) 63),Z3993⟩,⟨Z953,Z2052,(R u128 (R u127 Z3293 127) 128),(R Z4064 u62 62)⟩⟩,⟨⟨⟨Z330,Z4150,Z330,Z330⟩,Z1267,(R (R Z2297 u47 47) u61 61),Z3765⟩,⟨Z542,(R u128 Z1652 128),(R (R Z2641 u119 119) u123 123),(R Z3943 u14 14)⟩,⟨Z794,Z1894,Z2904,(R Z4015 u62 62)⟩,⟨(R u82 Z1011 82),Z2097,Z3328,Z4080⟩⟩,⟨⟨⟨Z353,(R Z4166 u62 62),Z353,Z353⟩,Z1341,Z2362,Z3861⟩,⟨Z561,(R u98 Z1735 98),Z2695,(R (R Z3960 u14 14) u62 62)⟩,⟨Z816,(R u55 Z1964 55),Z2965,Z4031⟩,⟨Z1074,(R u98 Z2154 98),Z3491,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4104,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1126 u70 70) u94 94),Z2166,Z3500⟩,⟨(R Z400 u70 70),Z1370,Z2370,Z3875⟩,⟨Z588,(R u98 Z1742 98),Z2732,Z3965⟩,⟨Z829,Z1991,Z2994,Z4036⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4120,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1202,Z2223,Z3619⟩,⟨(R u65 Z447 65),Z1424,(R u128 Z2477 128),Z3911⟩,⟨Z616,Z1794,Z2789,Z3981⟩,⟨(R u82 Z910 82),Z2031,(R u128 Z3114 128),Z4053⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4137,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1228,Z2258,Z3722⟩,⟨Z518,(R (R (R Z1494 u77 77) u94 94) u95 95),(R u98 (R u82 Z2586 82) 98),Z3929⟩,⟨(R (R (R Z773 u77 77) u95 95) u111 111),Z1850,(R u55 Z2862 55),Z3999⟩,⟨Z964,Z2059,(R u128 (R u127 Z3298 127) 128),Z4069⟩⟩,⟨⟨⟨Z335,Z4155,Z335,Z335⟩,Z1277,(R (R (R Z2326 u77 77) u111 111) u125 125),Z3823⟩,⟨Z547,(R u34 (R u1 Z1668 1) 34),(R (R Z2646 u119 119) u123 123),(R Z3948 u14 14)⟩,⟨Z805,(R u34 Z1916 34),(R (R Z2933 u59 59) u61 61),Z4020⟩,⟨Z1053,Z2109,Z3341,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4108,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u55 Z1139 55),(R (R Z2193 u47 47) u59 59),Z3561⟩,⟨Z404,(R (R Z1389 u95 95) u123 123),Z2376,Z3897⟩,⟨Z595,Z1763,(R (R Z2747 u119 119) u125 125),Z3969⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2008 u111 111) u119 119),Z3001,Z4040⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4124,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1212,Z2233,Z3639⟩,⟨Z486,Z1428,Z2488,Z3915⟩,⟨(R u13 Z634 13),(R u34 Z1800 34),(R u63 (R u55 Z2808 55) 63),Z3985⟩,⟨Z917,Z2041,(R Z3121 u123 123),Z4057⟩⟩,⟨⟨⟨Z305,Z4142,Z305,Z305⟩,Z1235,Z2267,Z3739⟩,⟨Z528,(R (R (R Z1498 u77 77) u94 94) u125 125),(R u55 Z2601 55),Z3935⟩,⟨Z777,Z1881,(R Z2885 u64 64),Z4006⟩,⟨(R u82 Z997 82),Z2067,Z3317,Z4073⟩⟩,⟨⟨⟨Z342,Z4159,Z342,Z342⟩,Z1286,Z2330,Z3840⟩,⟨Z554,(R u98 (R u65 Z1694 65) 98),(R Z2670 u20 20),(R Z3952 u14 14)⟩,⟨Z809,(R u98 Z1937 98),Z2947,Z4024⟩,⟨Z1063,Z2116,Z3460,Z4091⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4112,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R (R Z1177 u95 95) u119 119),Z2200,Z3578⟩,⟨(R u1 Z414 1),(R (R Z1393 u95 95) u123 123),Z2446,Z3902⟩,⟨Z605,Z1779,(R (R Z2752 u119 119) u125 125),Z3973⟩,⟨(R u82 (R u65 Z866 65) 82),Z2016,Z3085,Z4045⟩⟩,⟨⟨⟨Z139,Z4129,Z139,Z139⟩,Z1216,Z2242,Z3651⟩,⟨Z498,Z1436,Z2538,Z3921⟩,⟨(R (R Z720 u77 77) u94 94),(R u98 Z1828 98),(R u63 (R u55 Z2817 55) 63),Z3990⟩,⟨Z950,Z2045,(R (R Z3228 u94 94) u125 125),Z4061⟩⟩,⟨⟨⟨Z320,Z4146,Z320,Z320⟩,Z1262,Z2275,Z3762⟩,⟨Z532,(R (R Z1631 u31 31) u64 64),Z2624,(R Z3939 u62 62)⟩,⟨Z785,Z1888,Z2901,Z4010⟩,⟨(R u82 Z1007 82),Z2093,Z3322,Z4077⟩⟩,⟨⟨⟨Z346,Z4163,Z346,Z346⟩,(R u82 Z1328 82),Z2358,Z3849⟩,⟨Z558,(R u98 Z1730 98),Z2681,(R Z3957 u14 14)⟩,⟨Z813,(R Z1955 u70 70),(R (R Z2960 u123 123) u125 125),Z4028⟩,⟨Z1070,(R u98 Z2148 98),Z3467,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4116,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1182,(R Z2218 u111 111),Z3614⟩,⟨(R u65 Z434 65),Z1404,(R (R Z2459 u47 47) u64 64),Z3906⟩,⟨Z612,Z1789,Z2782,Z3977⟩,⟨(R u82 Z903 82),Z2025,(R (R Z3096 u59 59) u64 64),(R Z4049 u62 62)⟩⟩,⟨⟨⟨Z185,Z4133,Z185,Z185⟩,Z1223,Z2254,Z3706⟩,⟨(R Z510 u66 66),Z1442,(R u34 (R u18 Z2560 18) 34),Z3925⟩,⟨Z724,(R u98 Z1838 98),(R u63 (R u55 Z2824 55) 63),Z3994⟩,⟨Z960,Z2053,(R u128 (R u127 Z3294 127) 128),Z4065⟩⟩,⟨⟨⟨Z331,(R Z4151 u62 62),Z331,Z331⟩,Z1268,Z2307,Z3773⟩,⟨Z543,(R (R Z1653 u94 94) u95 95),(R (R Z2642 u119 119) u123 123),(R Z3944 u14 14)⟩,⟨Z795,Z1898,(R u128 Z2905 128),(R Z4016 u62 62)⟩,⟨(R u82 Z1012 82),Z2100,Z3333,Z4081⟩⟩,⟨⟨⟨Z372,(R Z4167 u62 62),Z372,Z372⟩,(R (R Z1363 u31 31) u59 59),Z2363,Z3863⟩,⟨Z562,(R u98 Z1736 98),Z2696,Z3961⟩,⟨Z817,(R u55 Z1968 55),Z2968,Z4032⟩,⟨Z1075,(R u98 Z2157 98),Z3493,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4105,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1129,Z2170,Z3505⟩,⟨(R Z401 u70 70),Z1375,Z2371,Z3881⟩,⟨Z590,(R u98 (R Z1745 u66 66) 98),Z2733,Z3966⟩,⟨Z830,Z1997,Z2995,Z4037⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4121,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1205 u20 20) u22 22),Z2229,Z3620⟩,⟨(R u65 Z452 65),Z1425,Z2479,Z3912⟩,⟨Z617,Z1795,Z2800,Z3982⟩,⟨(R u82 Z912 82),Z2034,(R u128 Z3115 128),Z4054⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4138,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1232,Z2259,Z3724⟩,⟨Z519,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3930⟩,⟨(R (R (R Z774 u77 77) u95 95) u111 111),Z1852,(R u55 Z2865 55),Z4000⟩,⟨Z966,Z2063,(R u128 (R u127 Z3299 127) 128),Z4070⟩⟩,⟨⟨⟨Z336,Z4156,Z336,Z336⟩,Z1280,(R (R Z2327 u77 77) u125 125),Z3829⟩,⟨Z548,(R u34 (R u1 Z1669 1) 34),Z2647,(R Z3949 u14 14)⟩,⟨Z806,(R u34 Z1922 34),(R (R Z2934 u59 59) u61 61),Z4021⟩,⟨Z1057,Z2112,Z3417,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4109,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u55 Z1148 55),(R (R Z2195 u47 47) u59 59),Z3572⟩,⟨(R Z405 u70 70),(R (R Z1390 u95 95) u123 123),Z2380,Z3899⟩,⟨Z599,Z1769,(R (R Z2748 u119 119) u125 125),Z3970⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2009 u111 111) u119 119),Z3015,Z4041⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4126,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1213,Z2235,Z3641⟩,⟨Z491,Z1429,Z2511,(R Z3917 u62 62)⟩,⟨(R u13 Z637 13),(R u34 Z1812 34),(R u63 (R u55 Z2811 55) 63),Z3986⟩,⟨Z935,Z2042,(R u128 Z3214 128),Z4058⟩⟩,⟨⟨⟨Z308,Z4143,Z308,Z308⟩,Z1248,Z2270,Z3756⟩,⟨Z529,(R (R (R Z1499 u77 77) u95 95) u125 125),(R u55 Z2606 55),Z3936⟩,⟨Z782,Z1882,Z2897,Z4007⟩,⟨(R u82 Z998 82),Z2076,Z3318,Z4074⟩⟩,⟨⟨⟨Z343,Z4160,Z343,Z343⟩,(R u82 Z1316 82),Z2331,Z3841⟩,⟨Z555,(R u98 (R u65 Z1695 65) 98),Z2678,(R Z3954 u14 14)⟩,⟨Z810,(R u98 Z1942 98),Z2948,Z4025⟩,⟨Z1064,(R u34 Z2135 34),Z3462,Z4092⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4113 u62 62),Z88,Z88⟩,(R (R Z1179 u95 95) u119 119),Z2205,Z3579⟩,⟨(R u13 (R u1 Z417 1) 13),Z1394,Z2448,Z3903⟩,⟨Z606,Z1780,Z2753,Z3974⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),Z2019,(R (R Z3092 u59 59) u64 64),Z4046⟩⟩,⟨⟨⟨Z172,Z4130,Z172,Z172⟩,Z1217,Z2250,Z3670⟩,⟨Z501,Z1437,Z2539,Z3922⟩,⟨(R (R (R Z721 u70 70) u77 77) u94 94),(R u98 Z1829 98),(R u63 (R u55 Z2820 55) 63),Z3991⟩,⟨Z951,Z2046,(R u128 (R u127 Z3291 127) 128),Z4062⟩⟩,⟨⟨⟨Z328,Z4148,Z328,Z328⟩,Z1264,Z2276,Z3763⟩,⟨Z539,(R u128 Z1650 128),Z2630,(R Z3940 u14 14)⟩,⟨Z786,Z1892,(R u128 Z2902 128),Z4012⟩,⟨(R u82 Z1009 82),Z2094,Z3325,(R Z4078 u62 62)⟩⟩,⟨⟨⟨Z347,(R Z4164 u62 62),Z347,Z347⟩,(R u82 Z1329 82),Z2359,Z3858⟩,⟨Z559,(R u98 Z1731 98),Z2682,(R Z3958 u14 14)⟩,⟨Z814,Z1958,(R (R Z2961 u123 123) u125 125),Z4029⟩,⟨Z1071,(R u98 Z2151 98),Z3488,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4117,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1190,(R (R Z2219 u111 111) u123 123),Z3616⟩,⟨(R u65 Z440 65),Z1413,(R (R Z2460 u47 47) u64 64),Z3907⟩,⟨Z613,Z1790,Z2783,Z3978⟩,⟨(R u82 Z906 82),Z2026,(R Z3097 u64 64),Z4050⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4134,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1224,Z2255,Z3716⟩,⟨Z512,Z1446,(R u34 (R u18 Z2561 18) 34),Z3926⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1839 98),(R u63 (R u55 Z2826 55) 63),Z3995⟩,⟨Z961,Z2055,(R u128 (R u127 Z3295 127) 128),Z4066⟩⟩,⟨⟨⟨Z332,(R Z4152 u62 62),Z332,Z332⟩,Z1271,(R (R Z2323 u111 111) u125 125),Z3774⟩,⟨Z544,Z1659,(R Z2643 u119 119),(R Z3945 u14 14)⟩,⟨Z796,Z1900,(R Z2908 u119 119),Z4017⟩,⟨Z1021,Z2102,Z3335,Z4082⟩⟩,⟨⟨Z385,(R (R Z1364 u31 31) u59 59),Z2364,Z3864⟩,⟨Z563,(R u98 Z1737 98),Z2697,Z3962⟩,⟨Z820,(R u55 Z1977 55),(R (R Z2990 u26 26) u62 62),(R Z4033 u62 62)⟩,⟨(R u82 Z1103 82),(R u98 Z2158 98),Z3495,(R Z4101 u62 62)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
