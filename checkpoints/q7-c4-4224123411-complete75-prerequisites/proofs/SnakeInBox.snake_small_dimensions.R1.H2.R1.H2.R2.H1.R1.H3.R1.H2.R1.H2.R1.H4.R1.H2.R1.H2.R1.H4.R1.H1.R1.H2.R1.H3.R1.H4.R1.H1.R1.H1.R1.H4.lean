import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s2568800 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 131956025983066) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315365933) (lf 981902380739747986) (lf 3359031)) (node (lf 14027071629) (lf 3825639445) (lf 120410684874907) (lf 3482023)) (node (lf 7969822190145161576596) (lf 68723570860061) (lf 8855486620552901755048) (lf 15435874334)) (node (lf 12953329817) (lf 14564270217) (lf 68727597867093) (lf 136351656640566))) (node (node (node (lf 10134560903) (lf 16107044965) (lf 10134560903) (lf 10134560903)) (lf 3154468879) (lf 14832836821) (lf 3522881)) (node (lf 5570256915) (lf 30239992635415) (lf 53332555702301) (lf 3219847)) (node (lf 102814874558603) (lf 35738222010417) (lf 110016382146554406048989228) (lf 14362001443)) (node (lf 1417385) (lf 7315497035) (lf 1693419988130136120) (lf 12885450816))) (node (node (node (lf 1812062219) (lf 133057014022256) (lf 1812062219) (lf 1812062219)) (lf 11216124826914795126824) (lf 118761685926038) (lf 3277139)) (node (lf 954862087519248530) (lf 66524816023605) (lf 133606435250403) (lf 119856968712216)) (node (lf 121506572230797) (lf 1745097) (lf 843855) (lf 16644333688)) (node (lf 127005875298439) (lf 5436465227) (lf 3326211) (lf 827459))) (node (node (lf 95118293049483) (lf 63225878437907) (lf 136903762043093) (lf 3408225)) (node (lf 819738705199775878) (lf 1531963) (lf 128108608643239) (lf 10469769244)) (node (lf 1288047087694594062) (lf 126457260597382) (lf 1990771) (lf 133052584837166)) (node (lf 15637749897) (lf 63228026200147) (lf 3440927) (lf 1015886)))) (node (node (node (node (lf 1204363) (lf 827488) (lf 1204363) (lf 1204363)) (lf 12685025453) (lf 5973385299) (lf 3522871)) (node (lf 792721504878035080) (lf 12685058227) (lf 120960977551514) (lf 3506547)) (node (lf 1269787) (lf 106115557187741) (lf 7315742795) (lf 16643981342)) (node (lf 352291) (lf 50033081294923) (lf 112434676557187076642734132) (lf 12482887738))) (node (node (node (lf 11208351879) (lf 16644874360) (lf 11208351879) (lf 11208351879)) (lf 11879702699) (lf 14832803989) (lf 3227973)) (node (lf 14161191059) (lf 1396146124410372118) (lf 121510733389981) (lf 3441021)) (node (lf 120409073868939) (lf 1441187618913386528) (lf 132507057627309) (lf 786467)) (node (lf 1876149) (lf 7315628109) (lf 136905574121656) (lf 12885688384))) (node (node (node (lf 9597722763) (lf 16241361010) (lf 9597722763) (lf 9597722763)) (lf 16174686383) (lf 53332287348821) (lf 3408215)) (node (lf 47830836387863) (lf 106115288719513) (lf 860261) (lf 131951596797976)) (node (lf 121508719730829) (lf 1876181) (lf 7584194665) (lf 102266258800686)) (node (lf 3288670247) (lf 5302214671) (lf 3547567) (lf 16643981379))) (node (node (lf 1171471) (lf 133603213615283) (lf 136903762043033) (lf 3539297)) (node (lf 84628054252200188107210772) (lf 1414163272302936090) (lf 127558852591782) (lf 10469998620)) (node (lf 18144022470681) (lf 5973352521) (lf 1666395641519685682) (lf 105565330604086)) (node (lf 90068884478223274941366282) (lf 102157552558725185994768402) (lf 3195173) (lf 15369683030)))) (node (node (node (node (lf 1105927) (lf 16107044960) (lf 1105927) (lf 1105927)) (lf 15906349229) (lf 7852466261) (lf 3473723)) (node (lf 936845490254889096) (lf 12416622741) (lf 53332555817045) (lf 3252619)) (node (lf 32437673615379) (lf 1581243) (lf 130307900137643) (lf 12214255651)) (node (lf 1400995) (lf 129207314784459) (lf 136905641074869) (lf 12483076154))) (node (node (node (lf 13356032135) (lf 131956831289446) (lf 13356032135) (lf 13356032135)) (lf 11745452175) (lf 1540279456911474758) (lf 3162439)) (node (lf 12013756563) (lf 1515577) (lf 53332555735073) (lf 85772107743256)) (node (lf 981886983751221386) (lf 581699) (lf 1080994217999302828) (lf 15436374118)) (node (lf 30239724199943) (lf 13758980237) (lf 1711436585663037532) (lf 131954281152576))) (node (node (lf 10403045515) (lf 12953460905) (lf 53332287348761) (lf 3359067)) (node (lf 30238650327047) (lf 106115288703129) (lf 1908965) (lf 10469228572)) (node (lf 8117414157133615939724) (lf 43435608825863) (lf 7584161841) (lf 117659421818926)) (node (lf 7046897705) (lf 53331750412365) (lf 3375385) (lf 786510))) (node (node (lf 43432789794823) (lf 133603213598867) (lf 977398781112287384) (lf 3211625)) (node (lf 101715094462601) (lf 102816351084699) (lf 136905372803303) (lf 12482723870)) (node (lf 53328528793625) (lf 7047028745) (lf 134156727894194) (lf 119858981978166)) (node (lf 129204361715851) (lf 133605092925651) (lf 3162407) (lf 133055269191766)))) (node (node (node (node (lf 2617368583) (lf 15435874405) (lf 2617368583) (lf 2617368583)) (lf 3288719403) (lf 14564368595) (lf 3375425)) (node (lf 1812111379) (lf 16443154581) (lf 68725718605853) (lf 3449251)) (node (lf 50031738740763) (lf 1532079) (lf 129758144315562) (lf 12885426211)) (node (lf 10773348927599370633250) (lf 119860459298954) (lf 2039929) (lf 131953878499386))) (node (node (node (lf 13490135177) (lf 131957099724906) (lf 13490135177) (lf 13490135177)) (lf 35737416622121) (lf 119311441748167) (lf 3440975)) (node (lf 10182981059645553156114) (lf 35737953558553) (lf 1585320401323032608) (lf 102264782405656)) (node (lf 121506840682651) (lf 630857) (lf 925743) (lf 16107462768)) (node (lf 127005875314855) (lf 15906611405) (lf 3162371) (lf 639043))) (node (node (lf 13624369291) (lf 1466419) (lf 53332287332377) (lf 3539291)) (node (lf 118207768879239) (lf 136902151184553) (lf 7047274595) (lf 105563585773596)) (node (lf 18144022454287) (lf 118210990497927) (lf 132506990739632) (lf 15369355310)) (node (lf 15637749927) (lf 16174948553) (lf 3391773) (lf 15704342606))) (node (node (lf 95667109314694) (lf 3825639475) (lf 1558296054712582170) (lf 3244397)) (node (lf 119309428007061) (lf 35738222026781) (lf 136904835915945) (lf 14362001438)) (node (lf 53330676293657) (lf 13490512009) (lf 2007157) (lf 126456051843126)) (node (lf 3288703019) (lf 133605361377491) (lf 3359023) (lf 14630559834))))) (node (node (node (node (node (lf 1138823) (lf 133055537627226) (lf 1138823) (lf 1138823)) (lf 11879686315) (lf 1089988771796639890) (lf 3408183)) (node (lf 14027202701) (lf 7852204085) (lf 120960977617098) (lf 3359091)) (node (lf 7969822186296669536392) (lf 68723839311925) (lf 9150634525732254580904) (lf 15704342558)) (node (lf 105563922071704) (lf 15638012041) (lf 68727597867061) (lf 12214829110))) (node (node (node (lf 11208302727) (lf 16108003440) (lf 11208302727) (lf 11208302727)) (lf 3154436111) (lf 16443449557) (lf 3547567)) (node (lf 5570453523) (lf 1396146674501828646) (lf 68725987057693) (lf 3375485)) (node (lf 120407060603019) (lf 35738222010401) (lf 132507057873101) (lf 14362632278)) (node (lf 1482921) (lf 6241787981) (lf 1693419987324829752) (lf 12885540928))) (node (node (node (lf 2885804043) (lf 136355548954736) (lf 2885804043) (lf 2885804043)) (lf 132503030849709) (lf 118761685827734) (lf 3293523)) (node (lf 1237015) (lf 66524816023577) (lf 1089997568963535010) (lf 10201333784)) (node (lf 103914654638221) (lf 1876169) (lf 843823) (lf 1015843)) (node (lf 6715398561535624495238) (lf 5436465223) (lf 3350935) (lf 15435874371))) (node (node (lf 11611119757) (lf 92484965266054652776169490) (lf 119311441764505) (lf 3440993)) (node (lf 963870385950048390) (lf 32439015923739) (lf 127008828350631) (lf 128653330300956)) (node (lf 1288047087694561294) (lf 1646665) (lf 64329148424243) (lf 136351119769646)) (node (lf 8560118009301034123400) (lf 63228026216531) (lf 3490079) (lf 119861129461846)))) (node (node (node (node (lf 1335435) (lf 1876064) (lf 1335435) (lf 1335435)) (lf 11879686285) (lf 6241820755) (lf 3359035)) (node (lf 936836692953890952) (lf 12148170901) (lf 990912328639266970) (lf 3539315)) (node (lf 32437673631771) (lf 106115557138589) (lf 7315742763) (lf 1015838)) (node (lf 417827) (lf 58829979639883) (lf 136905641320661) (lf 117660227125306))) (node (node (node (lf 13355835527) (lf 1015909) (lf 13355835527) (lf 13355835527)) (lf 11879702695) (lf 16443416725) (lf 3260741)) (node (lf 10403111059) (lf 101717107957911) (lf 121510666338508) (lf 3506557)) (node (lf 837755303000948874) (lf 1441187618644951072) (lf 1080994218402152652) (lf 1335392)) (node (lf 1026919682631073954) (lf 14027432139) (lf 136905573990584) (lf 12885729344))) (node (node (node (lf 10403029131) (lf 16644014200) (lf 10403029131) (lf 10403029131)) (lf 12953460909) (lf 66526426882133) (lf 3424599)) (node (lf 47832447000599) (lf 101717107875993) (lf 893029) (lf 133051108442136)) (node (lf 6936696433977169445004) (lf 125358554317000) (lf 7584194641) (lf 105564793733166)) (node (lf 7046766631) (lf 5302181903) (lf 3383707) (lf 1015875))) (node (node (lf 25840603750411) (lf 133602810945683) (lf 136903762026649) (lf 3162467)) (node (lf 84628054252200188107210760) (lf 1414162721943142426) (lf 127008761233574) (lf 1335326)) (node (lf 35736342749213) (lf 7047094345) (lf 1666395090623021106) (lf 12214362166)) (node (lf 129204361732267) (lf 102158438002440724053245970) (lf 3227941) (lf 126458199326806)))) (node (node (node (node (lf 1006706695) (lf 16241279072) (lf 1006706695) (lf 1006706695)) (lf 15906218125) (lf 5973385237) (lf 3506491)) (node (lf 936845490254872712) (lf 16443187381) (lf 53332555817037) (lf 3375481)) (node (lf 50029859659795) (lf 1581239) (lf 129207851638955) (lf 12215148598)) (node (lf 1466531) (lf 120410282221707) (lf 1117027414004498644) (lf 15369453626))) (node (node (node (lf 7305658333200028598407) (lf 133056342933606) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 792729753094504590) (lf 1540279456911474710) (lf 3211591)) (node (lf 14161240211) (lf 35737953558581) (lf 53332287299617) (lf 10200793112)) (node (lf 1286173) (lf 614467) (lf 925803) (lf 15704342563)) (node (lf 56628540137479) (lf 14832771277) (lf 1711436585663037500) (lf 133053792796736))) (node (node (lf 11476787339) (lf 132504104607913) (lf 66526426882121) (lf 3391835)) (node (lf 47830836371463) (lf 136902151184565) (lf 1941733) (lf 95667980976156)) (node (lf 8117414155484147122316) (lf 56630687948871) (lf 7583965233) (lf 119858445107246)) (node (lf 11879653543) (lf 53331750412361) (lf 3490073) (lf 827470))) (node (node (lf 43433863667727) (lf 6863008549520194945170) (lf 1794139) (lf 3228009)) (node (lf 119309428007063) (lf 1548349) (lf 132506789404873) (lf 12885426206)) (node (lf 53330676293663) (lf 14027399367) (lf 134156727763122) (lf 12214599734)) (node (lf 129205167022219) (lf 118211795902611) (lf 3309863) (lf 136353804124246)))) (node (node (node (node (lf 2617434119) (lf 15436914790) (lf 2617434119) (lf 2617434119)) (lf 3288719399) (lf 14832804051) (lf 3408193)) (node (lf 3422724115) (lf 9002857885867424759956) (lf 68725987057749) (lf 3506553)) (node (lf 85232590957988797898440714) (lf 1499311) (lf 129207784521898) (lf 12886237248)) (node (lf 1384611) (lf 128656552321162) (lf 66528305946681) (lf 133053390143546))) (node (node (node (lf 110512261243017) (lf 133056611369066) (lf 110512261243017) (lf 110512261243017)) (lf 62126769446959) (lf 119311441649815) (lf 3457359)) (node (lf 86321931657363) (lf 66524816023607) (lf 1585320401054597152) (lf 105563317338136)) (node (lf 86322065875085) (lf 696397) (lf 876647) (lf 16241279011)) (node (lf 127004935774343) (lf 14832738445) (lf 3187075) (lf 14362001475))) (node (node (lf 13624500363) (lf 63225878454323) (lf 66526963769417) (lf 3244381)) (node (lf 118209782161559) (lf 136902151184537) (lf 7047274535) (lf 10469621788)) (node (lf 18144022421519) (lf 127007083520135) (lf 1085497268139327664) (lf 126455514972206)) (node (lf 12416589993) (lf 131955422757064) (lf 3490077) (lf 16107044942))) (node (node (lf 9597722761) (lf 4094074931) (lf 1558295504352788506) (lf 3309933)) (node (lf 119309428007049) (lf 68723839311931) (lf 136905372803273) (lf 14630469662)) (node (lf 10805813401) (lf 14564335817) (lf 68727597867123) (lf 128655075131446)) (node (lf 7315234859) (lf 120410953375891) (lf 3211569) (lf 15369715802))))) (node (node (node (node (node (lf 1204359) (lf 136354072559706) (lf 1204359) (lf 1204359)) (lf 12684992683) (lf 1089990970819895442) (lf 3424567)) (node (lf 14027202697) (lf 7852236853) (lf 990912328639266970) (lf 3391859)) (node (lf 7969822190145161576584) (lf 68723839311917) (lf 9150666052578913616040) (lf 16107044894)) (node (lf 1335331) (lf 8560262142083443769480) (lf 112434528969722038816768052) (lf 105565599039546))) (node (node (node (lf 13355786375) (lf 16242221170) (lf 13355786375) (lf 13355786375)) (lf 11142049619144025096206) (lf 14564368533) (lf 3178821)) (node (lf 10134659219) (lf 1396146674501828630) (lf 105180088500219139439820828) (lf 3391869)) (node (lf 120409073885339) (lf 1441187618913452080) (lf 132507057873069) (lf 14630469667)) (node (lf 1482925) (lf 7315529805) (lf 136905641238745) (lf 117660629778496))) (node (node (node (lf 5033287691) (lf 16107143280) (lf 5033287691) (lf 5033287691)) (lf 132503030849705) (lf 118211594469526) (lf 3342675)) (node (lf 17044108140563) (lf 101717107974297) (lf 1089999767986790562) (lf 126454038577176)) (node (lf 103914386137229) (lf 1745101) (lf 647215) (lf 1335420)) (node (lf 8486322024707295297670) (lf 5436465167) (lf 3449251) (lf 15704342595))) (node (node (lf 13758603405) (lf 92487031319405306755432466) (lf 136903762043081) (lf 3490145)) (node (lf 1253401) (lf 1414163272303001642) (lf 127558852821190) (lf 131951865233436)) (node (lf 1288046537603203086) (lf 5436416071) (lf 1666395641519816786) (lf 11677958190)) (node (lf 1400875) (lf 63227757748243) (lf 3522847) (lf 14362083414)))) (node (node (node (node (lf 1335443) (lf 15435874400) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 7852433491) (lf 3391803)) (node (lf 936845489046913160) (lf 16443154611) (lf 120410617757850) (lf 3309941)) (node (lf 50029859676187) (lf 106115557073053) (lf 130307900334283) (lf 11677319203)) (node (lf 811043) (lf 50033081278475) (lf 136905641320629) (lf 119859250413626))) (node (node (node (lf 11208417415) (lf 1876092) (lf 11208417415) (lf 11208417415)) (lf 97318524477583) (lf 9003002018649834406036) (lf 3293509)) (node (lf 12013723795) (lf 12416639143) (lf 121510263619740) (lf 3539325)) (node (lf 981886983818403986) (lf 12953559225) (lf 1080994218402152620) (lf 1876131)) (node (lf 1368103) (lf 14832738507) (lf 136904768684216) (lf 126456722931776))) (node (node (lf 11476770955) (lf 132504104607917) (lf 53332287348809) (lf 3490135)) (node (lf 30238650327059) (lf 136901614297257) (lf 958565) (lf 136349643374616)) (node (lf 8117288054694580748428) (lf 1630279) (lf 7584194609) (lf 11677491246)) (node (lf 3825606697) (lf 12322785372643846045710) (lf 3178773) (lf 14362001486))) (node (node (lf 43432789794827) (lf 133603213631667) (lf 136903761928345) (lf 3309923)) (node (lf 84122774184073) (lf 12550824107) (lf 1908841) (lf 11677319198)) (node (lf 53328528793629) (lf 5436416009) (lf 134706483716307) (lf 12214452278)) (node (lf 129205167038635) (lf 102158438020455122562727954) (lf 3309861) (lf 128657222615126)))) (node (node (node (node (lf 2617319431) (lf 16643981408) (lf 2617319431) (lf 2617319431)) (lf 8707709976289488486540) (lf 6241820693) (lf 3522875)) (node (lf 1204243) (lf 12685058197) (lf 68725987057755) (lf 3408249)) (node (lf 32437673615371) (lf 1581231) (lf 129758144512202) (lf 12482723875)) (node (lf 1859747) (lf 129206375243915) (lf 1103514964915290292) (lf 126456320278586))) (node (node (node (lf 10268778631) (lf 136354877866086) (lf 10268778631) (lf 10268778631)) (lf 1450033) (lf 1540279456911376406) (lf 3342667)) (node (lf 14161436819) (lf 66524279136309) (lf 1585320401323098192) (lf 95667712540696)) (node (lf 85837127663781805736280084) (lf 680003) (lf 925799) (lf 15704809578)) (node (lf 88859811084653856798556166) (lf 15906513101) (lf 1711436585662906428) (lf 136352327729216))) (node (node (lf 13624270987) (lf 16174686377) (lf 66526426882073) (lf 3440987)) (node (lf 47832447049751) (lf 136901614280857) (lf 2007269) (lf 100066027552796)) (node (lf 8117414157133615890572) (lf 98531217785703672605851654) (lf 132507057856721) (lf 11677728814)) (node (lf 12416524455) (lf 62128917192783) (lf 3522841) (lf 1876046))) (node (node (lf 11745222795) (lf 8929061901273753084066) (lf 1558296054712647754) (lf 3309929)) (node (lf 101715094446217) (lf 35738222026805) (lf 132506789404841) (lf 548894)) (node (lf 35736342732825) (lf 14564270279) (lf 1099011914909499570) (lf 12214640694)) (node (lf 6862972516324592599178) (lf 133605361361107) (lf 3244331) (lf 14362312790)))) (node (node (node (node (lf 4764917767) (lf 15704342629) (lf 4764917767) (lf 4764917767)) (lf 3288719375) (lf 16443416787) (lf 3440961)) (node (lf 5570224147) (lf 1499191) (lf 53332555767837) (lf 3539321)) (node (lf 102814874558611) (lf 105565600006318) (lf 1941613) (lf 639011)) (node (lf 1417379) (lf 1679437) (lf 1693419988130267224) (lf 136351925076026))) (node (node (node (lf 1138699) (lf 136355146301546) (lf 1138699) (lf 1138699)) (lf 62126769446957) (lf 118211661586583) (lf 3490127)) (node (lf 99516339658901) (lf 66524279136297) (lf 1859683) (lf 10201186328)) (node (lf 103914386186389) (lf 11953940565911115726914) (lf 876623) (lf 16241680498)) (node (lf 127005875364007) (lf 15906480269) (lf 3227907) (lf 14630469699))) (node (node (lf 7453250302387237781643) (lf 63225878470707) (lf 53332287234073) (lf 3318163)) (node (lf 118209782145171) (lf 136901614182553) (lf 6912794663) (lf 117658213859356)) (node (lf 17044242358287) (lf 127008023044231) (lf 132506990543024) (lf 128654538260526)) (node (lf 15637815465) (lf 1728595) (lf 3359007) (lf 16241279054))) (node (node (lf 11879440521) (lf 7852171315) (lf 121510733439179) (lf 3342701)) (node (lf 6789122479188201341064) (lf 33539064438813) (lf 136905372803241) (lf 786462)) (node (lf 106113677893785) (lf 15638077641) (lf 66528306159701) (lf 131953610063926)) (node (lf 3288702989) (lf 133605092909203) (lf 3162419) (lf 126458467762266))))) (node (node (node (node (node (lf 1335431) (lf 14630748250) (lf 1335431) (lf 1335431)) (lf 15906218155) (lf 1744981) (lf 3506487)) (node (lf 14027202721) (lf 12416622771) (lf 120960977617050) (lf 3424627)) (node (lf 7969822190145161560200) (lf 68723839311901) (lf 1925227) (lf 16241279006)) (node (lf 319523) (lf 1663051) (lf 112434676543674628493180980) (lf 12482797626))) (node (node (node (lf 10134610055) (lf 16643981413) (lf 10134610055) (lf 10134610055)) (lf 97318524510375) (lf 16443482325) (lf 3195205)) (node (lf 10403094675) (lf 1396146674501730326) (lf 121510733455517) (lf 3416479)) (node (lf 120409073868947) (lf 1441187618913452064) (lf 130307900154029) (lf 14631067738)) (node (lf 1876141) (lf 5436448781) (lf 136905574121688) (lf 119859653066816))) (node (node (node (lf 2885902347) (lf 136355683172466) (lf 2885902347) (lf 2885902347)) (lf 12953460911) (lf 1777753) (lf 3359063)) (node (lf 30238650343447) (lf 136901614297269) (lf 827491) (lf 128653061865496)) (node (lf 121508719730837) (lf 1876173) (lf 1974385) (lf 100067235512366)) (node (lf 1384489) (lf 5302214727) (lf 3514795) (lf 16107044931))) (node (node (lf 112711552966797) (lf 133602945179827) (lf 119311441666201) (lf 3514795)) (node (lf 31338296188951) (lf 1414163272303001626) (lf 127558852821158) (lf 133051376877596)) (node (lf 1318945) (lf 7047028807) (lf 1666395641519816754) (lf 102266795671606)) (node (lf 58827831894059) (lf 63228026183699) (lf 3178789) (lf 14362124374)))) (node (node (node (node (lf 89070240874630) (lf 15704342624) (lf 89070240874630) (lf 89070240874630)) (lf 12684992653) (lf 6241853525) (lf 3440955)) (node (lf 936845490254889100) (lf 12685090997) (lf 1810525) (lf 3342709)) (node (lf 50031738724379) (lf 864795044787683500) (lf 130307900334251) (lf 11678277678)) (node (lf 1368227) (lf 99740291179273090748661770) (lf 134706483601589) (lf 12483035194))) (node (node (node (lf 13355901063) (lf 128658296356966) (lf 13355901063) (lf 13355901063)) (lf 11745452199) (lf 1761367) (lf 3342661)) (node (lf 14161207443) (lf 12282388631) (lf 53332555800609) (lf 3383707)) (node (lf 981886983818403978) (lf 869298094524989600) (lf 1067481769849749676) (lf 15435874339)) (node (lf 30239724216359) (lf 15906480331) (lf 68727329235005) (lf 128655746220096))) (node (node (lf 13624254603) (lf 16174686381) (lf 66526963769431) (lf 3539287)) (node (lf 47830836371475) (lf 136901614297241) (lf 1876195) (lf 10201563160)) (node (lf 8117414157133615939732) (lf 47834058006599) (lf 7584161873) (lf 11677581358)) (node (lf 7046832169) (lf 1712209) (lf 3277077) (lf 14630469710))) (node (node (lf 25840603750407) (lf 133602945163411) (lf 1117012018962530504) (lf 3342691)) (node (lf 101715094462613) (lf 12550824091) (lf 108807456308923179341512744) (lf 12214255646)) (node (lf 35736342749209) (lf 7047159881) (lf 134156727894226) (lf 117659958689846)) (node (lf 129204227498123) (lf 120410953392339) (lf 3326245) (lf 131955757547606)))) (node (node (node (node (lf 1543626759) (lf 1015904) (lf 1543626759) (lf 1543626759)) (lf 1433647) (lf 7852433429) (lf 3350935)) (node (lf 1543675923) (lf 16443220149) (lf 53332555816989) (lf 3424633)) (node (lf 50029859659787) (lf 1532087) (lf 129758144512170) (lf 12483584058)) (node (lf 434221) (lf 129207314768011) (lf 1117027413064843444) (lf 128655343566906))) (node (node (node (lf 11342651529) (lf 15436054630) (lf 11342651529) (lf 11342651529)) (lf 35737416622125) (lf 1540278906820018198) (lf 3359055)) (node (lf 7748434236364146507923) (lf 35737953558569) (lf 1585320401323098144) (lf 100065759117336)) (node (lf 85837127663781805736280076) (lf 811075) (lf 925775) (lf 16107044899)) (node (lf 127005338443943) (lf 14027432077) (lf 1711436585126035516) (lf 12885917760))) (node (node (lf 11476885643) (lf 16174817457) (lf 66526963769429) (lf 3490139)) (node (lf 118207768879251) (lf 106115288604825) (lf 1892455) (lf 102265050841116)) (node (lf 18144022454295) (lf 127008023060679) (lf 132506990739664) (lf 11677769774)) (node (lf 11342766217) (lf 16174948557) (lf 3244315) (lf 15435874382))) (node (node (lf 11745222791) (lf 8929061901273685835922) (lf 1558296054712647706) (lf 3342697)) (node (lf 119307280490633) (lf 35738222026797) (lf 136904835915977) (lf 639006)) (node (lf 53330676293661) (lf 15638012103) (lf 133605831098546) (lf 15369420854)) (node (lf 1417261) (lf 120410819158163) (lf 3309867) (lf 14630518874)))) (node (node (node (node (lf 4765048839) (lf 15705350250) (lf 4765048839) (lf 4765048839)) (lf 3154468903) (lf 14295916693) (lf 3506497)) (node (lf 3422773267) (lf 31339772796951) (lf 68725987057741) (lf 3187075)) (node (lf 120407060603027) (lf 1581121) (lf 68726792233005) (lf 1335374)) (node (lf 1482915) (lf 5436448843) (lf 1693419988130267192) (lf 12483264570))) (node (node (node (lf 1006739467) (lf 15704490090) (lf 1006739467) (lf 1006739467)) (lf 62126769446953) (lf 118761685926086) (lf 3162451)) (node (lf 117108525703317) (lf 66524279136281) (lf 106993846205060452603936802) (lf 117657945423896)) (node (lf 103914386186381) (lf 1679561) (lf 876591) (lf 16643981347)) (node (lf 127005338427527) (lf 8707854109071898132620) (lf 3293443) (lf 786499))) (node (node (lf 10537246859) (lf 63225610002451) (lf 66526963769369) (lf 3375457)) (node (lf 118209782145159) (lf 7084382990303170461848) (lf 128108608643271) (lf 119857237147676)) (node (lf 1288047087694594070) (lf 117661167575174) (lf 132506722107568) (lf 131953073193006)) (node (lf 15637881001) (lf 63227757764691) (lf 3408159) (lf 16643981390))) (node (node (lf 11879424137) (lf 4094107701) (lf 121510733439131) (lf 3285391)) (node (lf 7969714099905612644488) (lf 68723570860077) (lf 132506789159081) (lf 1875998)) (node (lf 12953329821) (lf 15638143177) (lf 66528306159669) (lf 133053121708086)) (node (lf 7315267629) (lf 133605361344659) (lf 3309875) (lf 128657491050586))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x213629a85370fad 0x1d6a427c37b0695 0x1d7a428c8310a72 0x214642885350a86) (w 0x18642eec6af0bb9 0x188242ac15f10a7 0x171c30f46218b92 0x1a5a42bc5e30656)) (q (w 0x216e30e88598d32 0xd2a42ec4c109c9 0x1abc2fc485f88ce 0x1a5c34c86628bf3) (w 0x218e0b984ba90c3 0x1a4a432c5dd0cbd 0x1abc30548678d5e 0x219e43386008c17))) (q (q (w 0x213a434c1d90a09 0x17242f2486b8756 0x21b606c84428bcb 0x3a437c11902c1) (w 0x17f2438c19304e2 0xaec15145fd8d3e 0xc9617d832490e7 0x110a43ac2930b2d)) (q (w 0x58a43bc37306f6 0x9ca43cc171018e 0x182c30c487b850e 0xbec19382e510fb) (w 0x1a44314487f82e6 0x1296252833d0cb6 0x58a32dc4690b59 0x1982440c32910a6)))) (q (q (q (w 0x1bb2441c6a50d4e 0x172c3514885862a 0x199633386648b97 0xca425c88878c3e) (w 0x18ee340863a9113 0x181231ec6670c79 0x219425c45c58b8a 0x1a94353861a8c0b)) (q (w 0x194635786508d03 0x171c309488b8cbe 0x1836353860c911b 0x223432b488f8bbe) (w 0x1c9e393800e911b 0x3a448c6510d45 0x1c6c00748938e8a 0x1cae395800e8e37))) (q (q (w 0x217a38bc717001d 0xfe421f485f88c6 0x4bc004812c912b 0xd2c396800e825b) (w 0x18063578600825f 0x1682396c867054d 0x180430c486790b6 0xb9a44cc2a7112f)) (q (w 0x171c303489b84b2 0x227e2f182a7113b 0x1784325c6990c95 0x191a451c4351143) (w 0x229634986478d5e 0x3a453c5c50bc1 0xaec3f947138e26 0x1e02454c7a50ede))))) (q (q (q (q (w 0x22ae3b9876f089e 0x1a92456c6470cbd 0xb6c08348af8d4e 0x171e2e385e29163) (w 0x1bf22f1c4690b55 0x2052444c6f31112 0x22ce3b987a90576 0x1c8e3f487230355)) (q (w 0x6aa45ac6250679 0x1bda3a2c82d0e8a 0x1e8a45bc7050a6e 0x17ba45cc7b10a6e) (w 0x18bc2e1c1990b86 0x121a140c33d0502 0x221c19445ef815e 0x22f6058800e9177))) (q (q (w 0xb9c45fc60d0c05 0x130428b48c18552 0x18de35786369187 0x1d7a462c6a70ca5) (w 0x302463c75b09e2 0x30614a8429028e 0x1bb43a888a302c5 0x1c042a086f6852b)) (q (w 0x1bdc29e87029193 0xbec17c86e89197 0x1b4c1838764919b 0x23462a287a2919f) (w 0x215c0b148d38e96 0x232427888b691ab 0x2366387800e91af 0x236e3e685410fd5)))) (q (q (q (w 0x15ba38fc71f001d 0x110246ec4cf09aa 0x157a1f9c46307e6 0x157a46fc1d303b2) (w 0x1d7a470c37b06fe 0x1d72471c8390a7e 0x238e47185390a66 0x239602c85190989)) (q (w 0x239e3a8844f0ec5 0x23a63aa853f101d 0x1b8440b84990fed 0x23b6279838491d7) (w 0x23be26983b50a61 0x183c343c6990d0d 0x1abe357868291e3 0x1a0419348f38c32))) (q (q (w 0x23de353860291eb 0x172c34148f98d0a 0x1a0e0ef83848b97 0x1a8a47dc4d30a5d) (w 0x1a7c2dc48fd8c02 0x66400085e711ff 0x15f62be85a09203 0x1c22481c45f0b41)) (q (w 0x1a9c34249058af6 0x2416482870a8d0b 0x16e62dd85b90001 0x1b322ddc57b0ad1) (w 0xba2366c2b90576 0xaec3a5490790fa 0xae43b349098e8e 0x17262e486149217)))))) (q (q (q (q (q (w 0x130a30ac2bf1205 0x1a8a261c195099e 0x243617389038c16 0x243e02b80590a35) (w 0x146a486c90d0b69 0xa8a488c05300aa 0xaec37948bf917e 0x245612e856a9227)) (q (w 0xb9a48bc8970549 0x1a7c31f491984ba 0x1f8248dc6250c7f 0xafc3da491d8af6) (w 0x24861fc848c923f 0x167a491c3010db1 0xc4222472d8e5a 0x10841a54925805a))) (q (q (w 0x15ec2d387b4924f 0x77428149298af2 0xd2a281c5570aba 0x1102495c4230702) (w 0x23dc32944818902 0x16b4149859491ef 0x77c280492d8b4e 0x1892497c5a70b56)) (q (w 0x189619e800111fe 0x24b20cdc19b001d 0xd7a47fc5a709aa 0x22ec25b493186ea) (w 0x24ce1fc84409177 0x15ba49ac85f10d9 0xfd42438937884e 0x169c0ef85aa9273)))) (q (q (q (w 0x11141ba84409277 0x24fe43284b6927b 0x250624683ad090d 0xa924a1c6a70bbd) (w 0xf8c12e847711ee 0xe241c6862491ef 0x2516260856e871b 0xe6a4a3c88f05d1)) (q (w 0xe6e243848300b2 0x252615288a702c5 0xc9a4a5c307064d 0xee4297486790ce) (w 0x10f421d842c8a5f 0x10ee1298558885b 0x12ea4a6c4f10abd 0x57a4a7c435115a))) (q (q (w 0x250c32949518232 0x155c106852e8ca7 0x219425d452f8abe 0x254e085815e9287) (w 0x25561a583ef0731 0x12da4abc49508f1 0x256e23b89599116 0x195c2b286670d11)) (q (w 0x170430b863492bb 0x14121c7c001071e 0x163c2c581ab0a4a 0x15dc14685968c6b) (w 0x14dc3af495f8ade 0x258e2a0875a92c3 0x227432649658e9e 0x259e45382a4913b))))) (q (q (q (q (w 0x58a4b4c2570e95 0x3f24b5c4331142 0x250c0af4085810a 0x354451815e9287) (w 0x25b627a84e69147 0x1d924b7c3d30975 0x198425b4971892a 0x18be317833c92e7)) (q (w 0x25b24bac03501f9 0x6ee0d585310376 0x18d4272803109cd 0x15bc2c781bb0342) (w 0x16da4b6c3450982 0x5e419386818d02 0xf3c25c497785f6 0x1936333864c92f3))) (q (q (w 0x7d24bdc1f310e1 0x10fa4bec2730012 0x240c2db497f86c2 0x4644ab498185ce) (w 0x252a4c2c6ed1307 0x18224c3c6690c42 0xbc22046098c46 0xac42cf4989887e)) (q (w 0x263617d874a9317 0x1d1a4c3c987096d 0x139c0d681b90552 0x1d7c29281ab09ea) (w 0x1a9435386030a6e 0x1d6438784950b62 0x1d3c3aa80c30a3a 0x108c2c785790882)))) (q (q (q (w 0x15bc3b2857704b2 0x1392352c9650982 0x68431a898f86be 0x13d44c746358982) (w 0x1a9431a85310356 0x1d644b683450ea6 0x13042b7858f0e1e 0x16445e463592ca)) (q (w 0x109c31a89390906 0x13044b6856f0aee 0x18d63ac870f12ca 0x582352c98912fd) (w 0x214245ec4b910ca 0x1d6431a834b0a46 0x6e44bd897c92db 0x13e427284e70062))) (q (q (w 0x146c14681ab0b2e 0x25b4260856f0aee 0x18d41a583af0a4e 0x57a31ac7590e1e) (w 0x1974346496d81aa 0x161e19e85870c5a 0x25f6331864b0865 0x13e427381d50b59)) (q (w 0x263e0fa851a92ff 0x264627c81b909cd 0x264e2c682670ae1 0x26563af85370e9d) (w 0xd7a314c6290679 0x13944cbc4e70062 0x139443484ea9333 0x266e27885a690d3))))))) (q (q (q (q (q (q (w 0x13aa4c7c399131d 0x263c001835f0386 0x13d40d5826704d2 0x10742b884c11332) (w 0x148c1a583f507e2 0x1d6438789950a4a 0x18d64b284c10c6a 0x263e3a4811905d5)) (q (w 0x1bb24cac8850e95 0x15e42da499d82da 0x268608c8478933f 0x1572316c62d0679) (w 0x35c35a49a387ae 0x2696223845f0882 0x1a9248dc91b0679 0x5cc4b449a788c2))) (q (q (w 0x26a623585aa92d3 0x12324d5c6670cad 0x35415249ad8252 0x5c40bc8994935f) (w 0x794176898e932b 0xe624c7c6ed04b2 0x26c628b851500b6 0x1d1a4d9c4230d49)) (q (w 0x13b42ac49b581aa 0xbac3a449b7846a 0x79449c810905e2 0x13b42ce42f184b2) (w 0x1d8c4cc88e71373 0x1a6430782f09377 0x3c4c489bb0d2e 0x15e438789390162)))) (q (q (q (w 0x15bc2c584230aee 0x1d541a2805b0732 0x199c32b898485e3 0xbb44c787490c26) (w 0x145417888c28caf 0xbc64b286350982 0xe443a986570ec9 0x1d643aa82f10696)) (q (w 0x13042bb8515070e 0xbc631a89651186 0x70a32bc4f10aad 0x63c0e241c3831e) (w 0x164e26a8592838b 0x13122cac4d50b29 0x6440fa44c5832a 0x9de0c9827683eb))) (q (q (w 0x9ca13ac19304e9 0x135443a42738326 0x165e26a85968d2f 0x1412280c4d10a01) (w 0x134c298450589a2 0x14ae269852a8a63 0x21ea296c4d30a59 0x135449546998326)) (q (w 0x7a60c481e88e1f 0x1622277c4c909dd 0x13342c24589899a 0x9960c582648b0b) (w 0x1482131c18b04c5 0xcd41f645218996 0xfa619a83e887db 0x6d21f5c33507d5))))) (q (q (q (q (w 0xcc41aa4187830e 0x6360c684be836b 0xe3a1aac0d707e5 0x654472438f8666) (w 0xcce199838c87e7 0x20ddc0070375 0x1704000438d8b7e 0x62de8000897f)) (q (w 0x6622dec5e70331 0x17ac0cc45bf8bd2 0x6662f681988b83 0xcf22f3c6270679) (w 0x1a9c2ec433d8c56 0x174e33385d28bb3 0x17522edc6670bb5 0x1a7c33545d58c46))) (q (q (w 0x17ae34f86308bd3 0x16fa2f6c69f0be1 0x1a842f345bf8d42 0x17c634886728bcf) (w 0x1702000c6910001 0x1a4431445c18d22 0xcf633f833c8c47 0xe32313c65d0c85)) (q (w 0x1974316438d8cba 0x12fe30b84be8c53 0x3a0c7c18f001d 0x654007419f833e) (w 0x6160c2800e832b 0x3a0c8c191001d 0x67400741938326 0x185e375800e833b)))) (q (q (q (w 0x3a315c731001d 0x1ce4007462d8e7a 0x190e3a0800e8c63 0x6aa007c735001d) (w 0x2c0d54007800e 0x3600681aa8017 0x63626383370319 0xfca0d5c4cf0989)) (q (w 0x134c0dd43f380ae 0x114c22586288377 0x114e12681f48897 0x1002262c1c104e5) (w 0x131e05a819306ba 0x64a155c2ab0d31 0xc9a32ec00b000e 0x194c0b0466785f2))) (q (q (w 0x19ce1c685fe8cd7 0x19fe2d088a50865 0x24da348c10d12d9 0x10742bb469f8836) (w 0x83447d46a18ae2 0x170a353c5570abe 0x224423c46eb860a 0xc0424c810f0b6e)) (q (w 0x1cc62c5899a8933 0x100239ac6810651 0x216c2d14739816a 0x1c46c473d8656) (w 0x15ca3a0c00b001a 0x13c4297487587ba 0x147411a87348a5f 0x1cd627885570abe)))))) (q (q (q (q (q (w 0x21ee44283131369 0x221617d81250e91 0x22464a583270da6 0x1112472c5790add) (w 0xf9c199492b86ba 0x19fa199c47708f2 0xb643a043e78196 0x11da33fc75905a6)) (q (w 0x81c29846538ca6 0xf9a4b2c51b126f 0x18a433d43e7857e 0x263e10089858a42) (w 0x16fc4dac67109dd 0x262405588d8937b 0x16446c49bf8882 0x262424184870156))) (q (q (w 0x270e1f789c18882 0x16ca1d0c3a1071d 0x42424349c5915e 0x27261888748938f) (w 0x11d24e5c4f11331 0xac222495d92ba 0x16742768556939b 0x1d024e7c65510b2)) (q (w 0x246c1f547418eb2 0x10c41e184b487d7 0x1954462864b0cc2 0x12d4456843093a3) (w 0x274423a83c1078e 0x27460e884ee915b 0x22b24e9c9690dd9 0xf240b049d587c6)))) (q (q (q (w 0x276625e856a93af 0xf7428a838708e9 0x1d024edc2f10982 0x5e419349dd849e) (w 0x10fc057840493bf 0x13b44c549e18886 0x25a43a58559065e 0x804290498b82e6)) (q (w 0xcca4f1c5b10b6a 0x1482199c161002e 0x13cc27249e58cf2 0x9744e449e786ae) (w 0x36c0b987470e96 0x159c1ee84410dda 0x5641e649c98aca 0xf7421f86ed069a))) (q (q (w 0x18a41c4895708ea 0x1d5c4e4818d0cda 0x1abc4d5863d0e9a 0x14742d881598d46) (w 0x5662bd81588713 0x26c412e84bd0acd 0xf5c35787490e8e 0x157434983110626)) (q (w 0x5cc4b4898b0e96 0x18f6179857b0dda 0x11cc1c481590b6a 0x18f20acc57b0eba) (w 0x1aac2d885b50a3a 0x15ec3ae847302b2 0x167c4db832a82b3 0xbec3a483171212))))) (q (q (q (q (w 0xccc4a843898e96 0xc441c443338232 0x1d5c37683330e92 0x255a199c57b0e1a) (w 0x1474199463d93ae 0x22bc42c85b10b6a 0x198c31085e50ca2 0x12e4334865f0cc2)) (q (w 0x15ec2a0853d02b2 0x58c061844082b3 0x1bb44f186ad0bca 0x19b40c6895d07ba) (w 0xf4431186290cf2 0x1d5c25983c1078a 0x1504223853d0e9a 0x4340bd86d28667))) (q (q (w 0x179432886ed0c7a 0x59c25c86690cbe 0x1d942bd833302b2 0x116c22385370ebe) (w 0x117c35a88e708ae 0x179c4da41598ec6 0x16742d083e103a2 0x1aa4328885908ea)) (q (w 0xf8423a43338d46 0x147433c89cf0c46 0xf4419985b113c6 0x15041e783c107a6) (w 0x278a199c57b0a7a 0x19dc33e84ef0672 0x8040e8827f0b86 0x16c42da859d0b42)))) (q (q (q (w 0x198433188af10b2 0x15ec1998339896a 0x1c343a687570eca 0x150429b875f0ec6) (w 0x159a0acc1590a7a 0x25c40ac4333831a 0x12ce1ab84e482b3 0x258c31ec4c113cd)) (q (w 0x1d743b086350cfb 0xa6408149098a7a 0x8c13485710d2e 0x13d427581f50e82) (w 0x155c1ae80d90406 0xeac1fe88d90aba 0x26c41788395068a 0x230c260863d0a2a))) (q (q (w 0x1d7448485410eb6 0x239c22384730a7a 0x117c35a81590ec2 0x1d2a4aec9610ec6) (w 0xd74436498b8656 0x26d629e875c90db 0x13ac01480230115 0x236425b835d02ce)) (q (w 0xe541d883ab0cc2 0x13044ed8515118a 0xff41a585410eb6 0x24243ac82f107e2) (w 0x1d7c0ac876112ba 0x1d7c3b0867d0a6e 0x19f64da81590a6e 0x258c484c4c112bd)))))))) (q (q (q (q (q (q (q (w 0x1d843ac86350682 0x1d4445683dd02b2 0x26de4da895d0cfa 0x26c42a084c10eb5) (w 0x1d8423982f1067e 0x26dc4da88ad07ba 0x25740ac867d0ea2 0x19f6260851482b3)) (q (w 0x562456c35709d1 0x2741f6415992e2 0x1bb204ec431086a 0x13cc42e495d82b6) (w 0x274c19749718c6a 0x272624d8764936f 0x273e09183970911 0xd6c4af83ff11b2))) (q (q (w 0x1d6431a89710682 0x275e29e875d0982 0xf0c1e9891b0139 0xd2c1fa82f09237) (w 0xd6c46c49db8eb2 0x13cc4af885d07fe 0x16c1c889db0682 0x1b4c4eb88c30cfa)) (q (w 0x1d6426087650946 0x27a629e875d091e 0x27462ce89d10b41 0xbec195829f04c5) (w 0x9ec11a82570e96 0x21ec4c6826293d7 0x121a131c27b053e 0x21ec3a5427b9122)))) (q (q (q (w 0xf94131827b1123 0x12c4218843507ba 0x1d1a131c48f0786 0x5cc12e874b0626) (w 0x121c09286ed0e92 0x9ee2b284bb07ba 0x19942b385b304c6 0x188432386af115e)) (q (w 0x1a7434986950d36 0x19b42ff818d13a2 0x1d5c2f386290ce2 0x127c2a3848f0e9a) (w 0x147425186d30af6 0x143424542638a7a 0xbec3a489bb024a 0x21642d9887b0e96))) (q (q (w 0x1d443308663115e 0x5cc448448b8a3a 0x1d4424584bb0dda 0x10c421a83dd11ce) (w 0x1d2a245c8e70ea2 0x59c1588323136e 0x16cc25d85a105e6 0x191c45786630d26)) (q (w 0xd3c24586490c96 0x1474131836307a6 0x15ec4738751091e 0x128c36987630ec2) (w 0x1d743a989e90eca 0x5642a0875b0a7a 0xca44f5856684c7 0x1a7434986210d5e))))) (q (q (q (q (w 0x95c2ce818d0e96 0x8d41f2866d0bfe 0x10c421a862909da 0xf4c25885570aba) (w 0x1d343ab83cf0786 0xc8e2bd849f0a7a 0xf9621a895d0799 0x1abc332827b0acd)) (q (w 0x27440c686930d36 0x179c31486710cda 0x14f42a3874d0eae 0xe2213dc6d30af6) (w 0x1d8c2bd875110f6 0xe2419488908713 0x16742768559046a 0x19a4331862110b2))) (q (q (w 0x15ec47387510976 0x2fc04243898ec6 0x39c2ab85590d6a 0x16742d084ed0562) (w 0xf941a5863910b2 0x59c24183870722 0x10d41ee80c30712 0x9ec1b1834f0862)) (q (w 0x1d4424787590646 0x1d842bd849f11ce 0x1d9425186d30ec6 0x14f43ae875313d2) (w 0x98c0ac85410eb6 0x179c33889d0810b 0xf3c4e984ba81cf 0x167427685570ab2)))) (q (q (q (w 0x192c32386630d26 0x1d942bd8263010a 0x239c3b189e90ec2 0x5643a985410eb6) (w 0xfa2042c9611392 0x28e2b385650146 0x15ec07386930d5e 0xbc2131c8b50c7e)) (q (w 0x63213dc3f90c7a 0x98e31482630cda 0xe5c1c8885f137d 0xc8e3ac8483090e) (w 0xe2629183910a29 0xfbc2b2834b097a 0x265435a832307ba 0x1a6c35786650976))) (q (q (w 0x13a21f2c7590d26 0x47c46c835d124a 0x122e2418487072e 0x7d410183d70ab5) (w 0x14642448057024a 0xfbc1a585230722 0xf942ce84ed0916 0x1b4c131836307a6)) (q (w 0x1d64251849f0af6 0x10bc247874d0eae 0x14f43ae827b0ec2 0x15043ad85370ebe) (w 0x1d8c3b2849b0ea6 0x2362131c08502b2 0x120c24483fb0246 0x122e185800a87cb)))))) (q (q (q (q (q (w 0x24d21d8c3b10115 0xe5c1a588d906ae 0xf92258c7590722 0x270c1fd84b110da) (w 0x14f43ad875d0646 0x1d4c25186d30a82 0x117c35a8447091e 0x98c0ac80850eca)) (q (w 0xfe44e040858ec6 0x1a5445789e284c7 0x15ec31180e70cf2 0x27442f886788647) (w 0x22bc34983e593c6 0xf7c21886490c8e 0xf0c1e983d10646 0xce42bd853d0a82))) (q (q (w 0x1d9429e85410af6 0x1d8c386874d0eae 0xc8e04285370ea2 0x150407388a51235) (w 0x19da073c3d107a6 0x80413f81d10b86 0x16d42ce85a113a2 0x191c45786930b62)) (q (w 0x24241ee84310c92 0xf0c2a080e7080e 0x93c0fa40e787a6 0x19f42ae805b05da) (w 0x267436943399186 0x14f43ae833913ae 0x5643a985410eb6 0x246c3258663096e)))) (q (q (q (w 0x39c2bc85810ae2 0x1d5c3ac83cf07a2 0x1d443b1870d0e9a 0x14f43ae87650982) (w 0x1d8404285370ebe 0x5642a0875b0646 0x7441b189bc81cf 0x16844dd820104fe)) (q (w 0x1d5c2d885b50b3a 0xce63ad87630e1a 0x13cc33e839113b5 0x23921b1c85d12e2) (w 0x2164218833907ba 0x19843318647115e 0x39c3b284b50cbe 0xd8c1a684c10ea2))) (q (q (w 0x15043ad853d0eba 0x14dc3af83230ec2 0x39e0ac8753010a 0x59c02680530115) (w 0xdcc1ad84b711b2 0x192c31a866306f2 0x11f4218867d0a36 0xd3426083dd07fe)) (q (w 0xd8c073869f1212 0x14f43ad875d0982 0x1d7c3a887590a82 0xc8c3b080850a6e) (w 0xf92073c1590ea6 0x198433188af10b2 0x274c2af43238af6 0x157219cc59d09da))))) (q (q (q (q (w 0x16c4376851d12d2 0x12dc19c8695115e 0xf3c1e983d10646 0x28a191c57b0ebe) (w 0x19e40c689e30676 0x16f42e086270bd2 0x8040e8827f0332 0x16d42d8859d0b42)) (q (w 0x198c35788af10b2 0xc8c25a865f0cc2 0x10bc38687570af6 0x14f43ae827b0ec2) (w 0x1d4c3af85410eb6 0x12b20e8c7630eca 0x742100c9210246 0x56407380850a6e))) (q (q (w 0xc0412e890c81cf 0x48c09486d30e92 0xe5c3a3848d0212 0x11044c488d901b6) (w 0x117c35a8447134a 0x172c05141d18af6 0x19ec31f818d13c6 0x9ee31488b50cda)) (q (w 0x70c01d83d90709 0x24d422184e901b6 0xe741a5835709e6 0x141c0e883ef04f6) (w 0x111c3a687570eb2 0x1d4c22b844f08b6 0x15ec2a3845f0d6a 0x258c3b089b509ae)))) (q (q (q (w 0xcfc1a0820081b7 0x26d41fc82f1072e 0x98c4d2898911b2 0x111c04280db07f2) (w 0x39c0ac875311ce 0x2482042c7650ec6 0x2144b040db8246 0x39e01b81e2810b)) (q (w 0x566275837709cd 0x26c20e8c97d096d 0x806260867d075a 0x57a131c35d0885) (w 0x2cc201427b8c0a 0x42444d427f8912 0x1002191c4870ae6 0x278219cc3990012))) (q (q (w 0x1a9a19dc34106ae 0x1d521b1c33f09e6 0x129c1a54085810a 0xee449b439d8952) (w 0xd2a1f2c5150a36 0x15e42d4440788ca 0x22bc19385b50562 0x12e433486610c42)) (q (w 0x7a2258c735079e 0x12c22f8c5c10bea 0x220c2db44b189e2 0xc40e145f58972) (w 0x24c22ffc4e709ca 0xab40e085ad0872 0x143427285ff09ce 0x233a302c4870912))))))) (q (q (q (q (q (q (w 0x177430c8329110a 0x1d2c302810902c2 0x8d44b4825704aa 0xf3c1e285570abe) (w 0x14dc3af84f10eca 0x18162a0875b010a 0xfec1fb89311259 0x1394273803111b2)) (q (w 0x107449646238eb2 0x21aa313c4f11336 0x14342ab86270832 0x121c24483970c46) (w 0x17fa311c4f10eb2 0x139c4bf85ad055a 0x120c1c8834a855b 0x24c41ba843908c2))) (q (q (w 0x13942738031055a 0x15640ed89dc8c6b 0x1644241850d0c73 0x266c49685ad0c4e) (w 0x189e3ac84f10c6a 0x108c19582b10b51 0x8d412b886b0e96 0x1d6428685590aae)) (q (w 0x148c1eb85568ce3 0x12ec44386708cf3 0x111c286855912d2 0x106420384028ce3) (w 0x19e433884830166 0x181431186350c4e 0x14dc3ad875f09e2 0x1d5404287590a82)))) (q (q (q (w 0x181627d834a880f 0x188e23284610695 0x101e3a984070dd9 0x146c293805703e9) (w 0x13dc25946278a2a 0x13941ba89988967 0x11b4235834a8c6b 0xf744e3896c8ce3)) (q (w 0xf0c1e282948da7 0x188c35a87510192 0xe74496846d088e 0x1d2c25888cf094e) (w 0x157c1dc896904ae 0x1d943ac83cf0aae 0xa5604284f1091e 0x13c44cd84271259))) (q (q (w 0xac433f898a8e1b 0x15e447085a9046a 0xee429285b10696 0x108424787590a3a) (w 0x10841d9884e8cff 0x157c4b4867e8e6b 0x188445787350aae 0x111c25a86690cc2)) (q (w 0x1d6427882950e1a 0xa56042848f0eca 0x19fe1a084fb1259 0x1d544b0829512c5) (w 0xa563a986ed080e 0x16b213fc27f0905 0xbec193440785b6 0x1d4e08f84868e93))))) (q (q (q (q (w 0x26d23abc2fb0651 0x9844804295852a 0x584173827900e2 0x18842f285c9064e) (w 0x5c4064894e84c3 0xd041be892c8ec7 0xb742928740909f 0x24b42d685910c72)) (q (w 0x1d6c3af84f11336 0x21ee3ac85410a6e 0x76c33289790abd 0x14942d887410d56) (w 0x15e42c886390a3a 0x266c4ca892d0b5a 0x1d6c3af86b509e2 0x1d642a0853710f6))) (q (q (w 0x1d9424a87650eaa 0x18e604282950eaa 0x231a3a0c2970b29 0x26d243dc5410a6e) (w 0x19e43ae46398c72 0x14dc3af84f10a7a 0x27543a887590c46 0x1d8414a8495088e)) (q (w 0x22ea14ac639010a 0xa543b2463985f6 0xbc214ac9630eaa 0x13041ba86350872) (w 0x23d42da42f190ba 0x1d7e4bf85fe8eb3 0x12c23b2c3ff0aed 0x31c0af488585f6)))) (q (q (q (w 0xee41d784829123 0x233e1d9834a918f 0x26d443d82f112c5 0xab2178c295010a) (w 0x1d6c3ae82ad8982 0x1d6e2a0853d10f6 0xa523aec0630111 0x21617880850eb6)) (q (w 0xa562b787390ae1 0xd2a178c4c10965 0x81c0fa44b38a46 0x9042df85fa8e73) (w 0x17ee1ce84888483 0x10cc218801d0369 0x168c2a8832a803b 0x1d6e2bd85b48aa3))) (q (q (w 0x170a46cc861096d 0x58a11ec23d047e 0x1a342c2423f81aa 0xa1420888e58c52) (w 0xfc42c5856e850b 0x16dc14285b091cf 0xab627882ac850b 0x11ba47ac1db0abd)) (q (w 0x2542480c33f068a 0xa24139490d81aa 0x1d4e1ff87529237 0x1a22492c4190809) (w 0xb742d6492d8c9a 0x74c0e1493189f2 0x25761f18432926f 0xba24b0c57b10cd)))))) (q (q (q (q (q (w 0x2143a7488d911a 0x1d3e0638948810b 0x258e1a583b90aad 0x16b24b4c12b090d) (w 0x108c2ca497185b2 0x43c23b497d8b52 0x21a62608868821f 0x262e2cb81a50a61)) (q (w 0x263601680af031d 0x26563bd853d0ed9 0x18e24cec2fb0ecd 0x104c1404639892a) (w 0x4d40e681fd074e 0x5cc37741fd826e 0x104e25189868503 0x22ea4c3c5730efd))) (q (q (w 0x1e024d2c3070946 0x130428d49b58586 0x26ee18085b6936f 0x261a340c6810ead) (w 0x1db24c3c5790af6 0x15143a349bf80e6 0x270e2a2876c9383 0x27260888115097d)) (q (w 0x274e1608303064d 0xc0c19382830b69 0x8dc11c85bc8507 0xbec483875693af) (w 0x44c08b838c93b7 0x8dc11c81988227 0x34005871293bb 0x92447049e18eee)))) (q (q (q (w 0x14dc3be85450e8e 0xa4116893693c7 0x24de4f1876c845b 0x157a4f0c00713c1) (w 0x15043b649e38492 0x1d1c124855c93d3 0x26743b449eb8a8a 0x14742d983150632)) (q (w 0x167434a88af13d6 0x15143a384470af6 0x1d1c4f1869589da 0x26763c1877f0a8a) (w 0x13c42af822b09d1 0x8ac4ce87808457 0x15042a287790e8e 0x10642b7422b8eda))) (q (q (w 0xe241a5899d8846 0x27a43bc49eb8982 0x1db411389c093d3 0xd2c291855d1186) (w 0x27a426084eb133a 0x265449b87770456 0x1df429b876c844f 0xf5c113c2270457)) (q (w 0x1dfa4e0c5370efa 0x13c43b7885d13aa 0x15043bc844708c2 0x27041a585370efa) (w 0x1d6a4f6c777126e 0x1da43b3877f05f6 0x1e0418a8319128a 0x12d433088af13da))))) (q (q (q (q (w 0x1de41e78447092a 0x10642a287470a82 0x27041a584230f06 0x1dcc3bb8227126e) (w 0x12544ea49ed8ee2 0x1ddc42f87730ede 0x7e413049d5888e 0x58417481cd00da)) (q (w 0x17942e48757064e 0x218c17d86690c42 0x1da4377876702e6 0x121c08483150632) (w 0x1d1c3ba87110ed6 0x15ec4dc42618a8a 0x111c13087729373 0x27ac3bf8419079e))) (q (q (w 0x1df43c185410ef2 0x24dc4e0834b0a6e 0x27b43bb82270e6a 0x986260899c844f) (w 0x89e4ca82270ed9 0x120a4e0c28f01f9 0x195a4f5c4890166 0x1de44f6c52307ae)) (q (w 0x1dec29b877d0a82 0x1bba4f7c76d0a7a 0x278c3b983cf0ec6 0x19c431186b70ede) (w 0x111c3bb84f113de 0x15043bc8227069a 0x15143a385370efa 0x278c3be47638eda)))) (q (q (q (w 0x1db42a287470a6e 0x5ec18c896893c7 0x14017802501fa 0x27541af87710006) (w 0xac416186b710be 0x9843bf857b0b42 0x14f43bd8227088e 0x1d8c3c085410ef2)) (q (w 0xd2c20c84250842 0x15143a38777126e 0x111c43188610eda 0x1da2113c3cf0f06) (w 0x1d1c4f18227062a 0x139a4b4c76d0a8a 0x25a437749d5836e 0x1bbc113876892d3))) (q (q (w 0x1db42a28747062a 0x251434a877e844f 0x1d8c3c085410ef2 0x108c3c189690832) (w 0x1df43bb89370696 0x1db429e877b0a6e 0xbec4b04227844e 0x1d8e291855c8d2b)) (q (w 0x14f43bd85370efa 0x1df42a287470492 0x1df411383d70a6e 0x89e3b9876d0a6e) (w 0x222e25b888b08e9 0x1dca49bc77713c1 0x24da4b4c6ef02e2 0x5524f0c30d0616))))))))) (q (q (q (q (q (q (q (q (w 0x2592053c151014e 0xd2a4b2c67d0982 0x98431a89e386fe 0x21c43b249ef8982) (w 0x16342b849f18e26 0xb5c49b49f384d2 0x9742b349f585a2 0x10fc4c6844293ef)) (q (w 0xd2c210848693f3 0x27f6483832893f7 0x110a44cc8990655 0x2b40c94925924a) (w 0x122420d88ce93ff 0xa3413948cf891a 0x280e2bb856f1403 0x1114220837506c1))) (q (q (w 0x281e1fc8576940b 0xfe42b7828d0aed 0x282413985769413 0x25044fd4a0b87f2) (w 0x226615c889893f7 0x139427581d90385 0x22fe45f82e6941b 0x1ce628d87390a29)) (q (w 0x283e220893d13f5 0x15a2508c3570695 0x9742b44a1391e2 0x285e12e82a2942b) (w 0x28661bf83770885 0xa6014802b09d5 0x1114220835713f5 0x286e1ab844293f7)))) (q (q (q (w 0x139a201c41b0805 0x278c2d44a1d89e2 0x6a613986990352 0x6840ed855f0a61) (w 0x21ac1bf85a905be 0x146c26986710696 0xbb44f983110a2e 0x15c42b780b50352)) (q (w 0xebc28d41a9933a 0x10e41af486b8a2e 0x278e00181f1141a 0xa411480250119) (w 0x7d40c881bf09d6 0x2d41768273034a 0xef4291850113c6 0x9cc0d1833f076a))) (q (q (w 0x278e05a886b05da 0x8bc2ae84eb0a01 0xa540fa84390452 0x14541c883950756) (w 0x68c0d285a913c6 0x21ac17682730d32 0x15bc05a81a9067e 0x10ca0d4c99d0ae2)) (q (w 0x194049450181aa 0x1bdc08586da93c7 0x42c3724a1f8f12 0x1f42510c7990e0a) (w 0x12da511c8110a6e 0x14dc3be4a258946 0x28a62928516944f 0xe64001835f1419))))) (q (q (q (q (w 0x239c1fa83191457 0x21ac514892f0696 0x197434c81ed0a36 0x134449d85ab050e) (w 0x15bc05a81a90b4e 0xc6442848e78ae2 0x15c42b780b50d32 0x7b451488e709ee)) (q (w 0x16ac143865d0d32 0x6a42d384d11276 0x6a62b8856f016a 0x209400580070c59) (w 0x2c00387168c5b 0x1bfc00548e78f26 0x24ee37f8006925f 0x24be49d892f0c2d))) (q (q (w 0x1012473c00d11cd 0x24ba49dc47f0836 0x1a5a497c6ff001a 0x23ea516c5710d42) (w 0x15642af88fb876a 0x236646c85a0945f 0x13aa518c15906bd 0x13042734a338982)) (q (w 0x28de20d8400946b 0x28e624a84970dd1 0x201a51dc3fd1409 0x28e651c86df0946) (w 0x21d248ec91d0fb9 0x28e447548758af2 0xdf42aa83da91d7 0x81c4974a39876a)))) (q (q (q (w 0x28fe0f58a28947b 0x1222520c4950df9 0xa1c2b84a438246 0xdcc46f4a458526) (w 0x291e27f84e709ca 0x604524c03901fd 0x2936350834a9497 0x4aa527c4f10ab1)) (q (w 0xb342d64a5180b2 0x294e1c58478859b 0x121a52ac3d90695 0x14e43764a57824a) (w 0x296e24a86fa94b3 0x217252ec5450ded 0x1ce252fc37f06ea 0x6e40db82730012))) (q (q (w 0x16344bd892f14c3 0x298e260856f0aee 0x139a532c4f909cd 0x25ec49784f514c2) (w 0x19f428d8965040e 0x54c3684a618982 0x14c424c82130422 0x22da533c70b0a3a)) (q (w 0x7d40db84e709ea 0x29a602d84c1125e 0x27ec1cc834512bd 0x7ac2ff837706be) (w 0x2c40568a690342 0x1405a826b04de 0xdde02d84c10dfe 0x29a60d0831b03e9)))))) (q (q (q (q (q (w 0xe641a284c712bd 0x131e260805b0dfe 0x7ac535c5450dd9 0x163c1398a69125e) (w 0xe441a583f50ade 0xddc30b835b098e 0x16c37b84c10dfe 0x1420042ed85da)) (q (w 0xff430b437786be 0xe441bb44c786ba 0xffc30b4a698696 0x29a419f835b1362) (w 0xbb42bb86a1098e 0x130437f851100b6 0xffc1cb861685db 0x257c19cc33914db))) (q (q (w 0x1bfc1a0835706b6 0x29be26082ed10d6 0x2c405689fb06bd 0x28a42824a71800a) (w 0xd740dd89990342 0x15bc2c78a710c2e 0x1a8428b839707ea 0xbb44358a6f0696)) (q (w 0x17fa538c4c10dfe 0x299c378831904da 0x145c4978a290a0a 0x21ac1a586a10d3e) (w 0x29aa533c4c10dfe 0x14c427a84e7036e 0x163c2158a670342 0x1641af83f10ade)))) (q (q (q (w 0x29c437d83990006 0x145c4358a6f0696 0x130437f838705da 0x163c53042ed8dee) (w 0xd1435083f10ade 0x5dc44443998982 0x1bcc18083d50476 0xc4c36886fd11d6)) (q (w 0x15c414b829902a6 0x68c28285ff04ce 0x1c1438583b90dda 0x7740f0808c8477) (w 0x15c413981b909ce 0xed411d8597125e 0x1bc41cc834b0a46 0x15c0f9804d06be))) (q (q (w 0xc004891103e2 0x19f410386f70dfe 0x8ee26082ed0a36 0xd74263839912bd) (w 0xa6617684c10dfe 0xdde260837712bd 0x1bf4379849512ed 0x40c3598315057e)) (q (w 0xa2c37881f50dde 0x6ec1348267050e 0x19f4103851d0e16 0x1a8413083450a36) (w 0x9401783770982 0x1bec11d829906be 0x8ee17687090dfe 0xfd42b7858f0375))))) (q (q (q (q (w 0x77404641bb868a 0xe241de83b50a0a 0xa401281bb0696 0x81c37f899906be) (w 0x1304176851b0cfa 0x15c14c41bb8476 0x146c11d81bb1242 0x29aa0ddc4c105da)) (q (w 0xbb428d86f703e2 0xffc4af423b8982 0x6f418b87388533 0x1acc22a83e70dde) (w 0xf744c680a90206 0xa542bc895f0d2e 0x1be411d86170532 0xd5c1ad837902b2))) (q (q (w 0xbb40dd834106ea 0x6ee26086ff0e12 0x81c11dc97f125d 0xd6c19c867d0a36) (w 0x162c260833f06ea 0x28f214ac1bb0b1a 0x2664435867d09f2 0x131c14a834b14d2)) (q (w 0x16342c584c10dfe 0xc453142958376 0x81c49784f909ce 0xa660dd84c10cfa) (w 0x17fc018826f0c2d 0x195c45b42ed89ce 0x21ac14c83ab075e 0x16342c586ff0696)))) (q (q (q (w 0x22da14cc4c10376 0x13040d082ed147e 0xa641ba84f70476 0x13042c682950aee) (w 0x235c4cc423b8376 0x131c05a861706b6 0x130411d856f0ae2 0x28a445b423b8376)) (q (w 0x24bc260823b03de 0x13040dd82671322 0x13dc18c875e852b 0x25ec435834b06ea) (w 0x1bfc2c5858d04e6 0x8ec00480030982 0xa540d482950376 0x23214ac1bb0982))) (q (q (w 0x23bc0ebc1d303ae 0xa66103804d125e 0x21ac1a583570671 0x8ec00186ff0a36) (w 0x130414a86a10aee 0x19f4488829885db 0x24bc27c84e700b6 0x163411d82ed03de)) (q (w 0x13040dd82950ae2 0xd2c470897e8533 0x139c0e982990a46 0x7bc33e892f09f2) (w 0x1a842c682ed00b6 0x6ec11d82950ae2 0xd2a0ddc4c10dfe 0x25920e9c52309e6))))))) (q (q (q (q (q (q (w 0x8ee0e98505067e 0x99c2b886a10b1a 0x7bc33e8a0d125e 0x1bfc001805b03e2) (w 0x217426084eb03b2 0x6fc30b42958376 0x15bc2b881f5016a 0x7d214cc58d13e6)) (q (w 0x2d41348617037e 0x8ea176c56f0ae2 0x24bc14c82ed0b1e 0x76437f82070a22) (w 0x6ec42e84c109d6 0x2974376423b852a 0xdde52084748673 0x21642ce844f0df9))) (q (q (w 0x1bec37c83770caa 0x6fc30b8a6d07fa 0x257c38583dd0672 0xbb438485790b1e) (w 0x13ac37f81a50532 0x6ec42e84ed0982 0x8ec33e8387052a 0xa6626286168477)) (q (w 0x14e438242ed816a 0x15c4350859709e2 0x7ac376829505da 0x76411d892f03da) (w 0x6ec42e84c109d6 0x141378a0c85db 0x15da14cc4eb0532 0x7ac0f6829905da)))) (q (q (q (w 0x76414a823b125e 0x6ec42e84c109d6 0x6f418c82728477 0x244404641bd834a) (w 0xa5626081bb0532 0x9b450680290119 0x165c2b881bd052a 0x14141a0837d0706)) (q (w 0x6ec42e84eb03b2 0x14c4109820d034a 0x130411d851710d6 0x1a840de8a5884db) (w 0x14c413684f70696 0x13ac42e86ff0e0a 0x8ec43585170376 0x1640a941bd8982))) (q (q (w 0x28ac0df8617009e 0xfd437d84990da2 0xa2c2b786f107e2 0x163c13382690512) (w 0x74c497869f0d42 0x1c2c0de84f31452 0x217427581d90dfe 0x146c1c3886b0376)) (q (w 0x130411d85170a3a 0x24bc13586a0837b 0x76437f8a2903a6 0x145c0dd885d09d6) (w 0x99e0de84c10476 0x9a61a0858b10d1 0x9a44af84f70695 0x217437f80b50ade))))) (q (q (q (q (w 0x130411d886b0376 0x262a05ac267037a 0x15c4350834b09ee 0x145c4358267016a) (w 0x13040dd885d0476 0x16409840b58dfe 0x6f622f86b28377 0x8ee35e84510f99)) (q (w 0x24ba133c5cb0b65 0x2802134c30d0616 0x11042b780ad055e 0x9b6350899d07e2) (w 0x15aa14ac0b50e0d 0xa661f1895d125a 0x1d1a157c1691121 0x95c123877d0a72))) (q (q (w 0x92c128893685db 0xde605e810686ef 0x24ea1c1c9bf02c5 0xc4c17643998166) (w 0xef62a2887a875f 0x1972164c2c913e9 0x133c1f943e7801a 0x11561a1867e87e7)) (q (w 0x257a0e9c4d303a5 0xcd41f5447591ba 0x126626688e487d7 0x1ba2262c1771349) (w 0x239a263c81702da 0x165c2b845118f26 0x9c4e6465d8d42 0xc002812a8cff)))) (q (q (q (w 0x1bb624784868257 0x1bfe42e84c1132d 0x134626884d30ab1 0x141627381590a09) (w 0x145c28a805b03e9 0x1d7e14b85a88e8f 0x145e28b886b0a61 0x1c005800d0c85)) (q (w 0x28c427547939052 0x1fc42bd87f490f7 0x20942bd882c9113 0x15ec31648299052) (w 0x2c00686431126 0x652321c829000e 0x133c003800b001a 0x20a6006818e899f))) (q (q (w 0x21022cac41d0b29 0xa6a448c8450af6 0x1e0220ec41f083a 0xfe42b748d78af6) (w 0x23961fc898891bb 0x16aa473c3971359 0x14430b48ef933e 0x249a497c0270156)) (q (w 0x24ee220844506ea 0x1bb24afc35d09d1 0x172c3ad46ed87ba 0x11dc43a85b48b97) (w 0x12dc441875a90eb 0x1c1c05a87029107 0x25de12e82a492cb 0x2482133c2670acd)))))) (q (q (q (q (q (w 0xbaa4bdc05700b6 0x120c08483dd1426 0x1c007498b8912 0x207e40f800d0016) (w 0x265e00680070321 0x3400580070e3d 0x42c36f49a58faa 0x26fe0b0886f135b)) (q (w 0x26b24e6c6870bc1 0x31c35f49ad8232 0x1c39549f381aa 0x1dba4fac00b001a) (w 0x27ce4f986b70192 0x18aa405c80b13e9 0x206c005800d000e 0x18b6006862c9037))) (q (q (w 0xa9a4fac3f9141d 0x42c1574a0181aa 0x284e4ff8440855f 0x28ae15c816f064d) (w 0x1d54518c5450fa1 0x164e21185928eab 0x53c0a580650955 0x28561f18a14947b)) (q (w 0x29062a2853f0fb1 0x11e252cc00904e5 0x8340474a61911a 0x5cc37c42138426) (w 0x126c3144a638fca 0x277e16189de94cf 0x18ba375c3030dd5 0x146a534c49f0936)))) (q (q (q (w 0x14dc3e64a6b872e 0x116c4b74a6d8fde 0x299e24f8a6692df 0x1d44537c5450f99) (w 0x29ce29e87cc94e3 0x170a0c3c01b030d 0x159253ac2bd056a 0x22244fb4a7787ba)) (q (w 0x14d43f549f78fe2 0x29ee0d2865c94f3 0x186a53ec4c111b5 0x29f42b84a7f938a) (w 0x2a0608a85b894fb 0x16a253cc4c114f1 0x1d8c3f74a8389e2 0x19c443183cf0aa6))) (q (q (w 0x22a411a85ab088e 0x1fa40b9887f0652 0x28ac35f86130cca 0xbec172860b0c32) (w 0x1fb23b1c76f0f4a 0x640b14a7d94fa 0xba44e480d1054e 0x29a42ee86010c16)) (q (w 0xc9c3ac845b0c32 0x1eec3f988a910ce 0xbec3b787210fce 0x2992542c7a502e6) (w 0x2a1e2608a65836e 0x2a142c6872311b6 0x7ac0f28a7d0af2 0x17044f24a7d8fda))))) (q (q (q (q (w 0x7fc2a6849f0b83 0xca42bc85b30b6a 0xacc30c86a30ec6 0x21fc30582b1056e) (w 0x29f43f8825d05ca 0x1dbc39087e702e6 0x1fb40f287a505f6 0x1e2c53986f90fca)) (q (w 0x157c11a832493cb 0x217435683730c42 0x15e41a581d30b66 0x147429185710d42) (w 0x236c17d88c30982 0x29ec28b4a7d8fd2 0x22a453e87ef14f2 0x14945364a798f4a))) (q (q (w 0x2a1c0d4858d0e46 0x29e446d88c30982 0x27243374a798fda 0xb9c4fb801b031a) (w 0x182c357887312ee 0xbec39087bb0c02 0x26124fbc7f104ba 0x103c1b783a90a9a)) (q (w 0x167c3ad85b303fe 0x1a4c35183250b42 0x22a444489f70c32 0xbec3f387bb0fe6) (w 0x1f9e3b787f10f4a 0x19141f4c3e90ad5 0x33427389c9097a 0x25dc17381ad0036)))) (q (q (q (w 0x180430586af0546 0xc9c24d84950c32 0x97417d81730962 0x1c843dd87e509e2) (w 0x1fce46d8a6d0fe2 0x222629183910a31 0x16b424a86710fc6 0x29b43f484f10962)) (q (w 0x1afc3f282fb02e6 0x1f9c3f982b10572 0x1fb43d288db09ae 0x29e43f3c6f90ede) (w 0x1fce3c589e514e6 0x1002454c1730fc9 0x1fca4f2c5770d42 0x231443a47f3862a))) (q (q (w 0x105c24c4875915e 0x4d42da83a506d2 0x128c25b85b70972 0xe7c284838e93ef) (w 0x33406883c9008a 0x21bc4ab84b90b6e 0x26ac33286a312a2 0xb9c309860b0b8e)) (q (w 0x5921c7c4950232 0x16aa536c2e9111e 0x1f92169c58d05a6 0xc9c15d82b313ee) (w 0x176c33286190d46 0x42c17386130c16 0x1dbc3dd817b0dba 0x1e2c3d282fb04b2)))))))) (q (q (q (q (q (q (q (w 0x245c5154a798ac2 0x1dbc35f89f30572 0x22a645487a48d7f 0x4041bc802101c5) (w 0x86135828b050e 0x1c8c00281b710f5 0x28fc4f7802104e6 0x1fb43f784c10712)) (q (w 0x1f3446d853d0a6e 0x1f8c35f8a790fd2 0x22a43d282fb071e 0x1dbc3f982590df2) (w 0x27da010c7210f16 0x1a8c19382830576 0x182c2ed86650c32 0x42c25182e70c26))) (q (q (w 0x1dbc3dd80210dba 0x22a42b087a505f6 0x1e2c3f982590df2 0x1d8c3f640218fca) (w 0xa1c3f381e50fca 0x8413a8a73051a 0x1be43c587f304b2 0x9d606885b88043)) (q (w 0x1892141c1e50465 0x105c04b801706d2 0x12e42da83a7007e 0x4d40b0815f096e) (w 0x171c33286a3026e 0xb9c309860b0bb6 0xfe180810b0946 0x38a010c3150041)))) (q (q (q (w 0x1a414140978176 0x43e24b810e826b 0x16f209bc40d0b11 0x10940aa42838bda) (w 0x18643058918871f 0x10364bc855c874f 0x266a010c0210fe9 0x29c22c4c579088e)) (q (w 0xee41a540218042 0xa8a2edc55d11c2 0x2a020d7c2bd035e 0x33413a45ed8222) (w 0x1afe24a85b484eb 0x16f62de85e90319 0x6342b381370ad5 0x15fc2b341378d1e))) (q (q (w 0x6663368199031a 0x17a6037806b0719 0x1be209bc66f026d 0x10842ed468f93e6) (w 0x125408c88748bb7 0x29c418d80208dbb 0x1c86260887a8df3 0x1b7608c889b0db9)) (q (w 0x15742af85290c09 0x18161eb8a548a53 0x18c04745298a52 0x13cc1ec855e8e47) (w 0x1dbe05e814e8ec7 0xb3c27b846d0b59 0x12ce259855c8f9b 0x1f7a3f2c2c506f1))))) (q (q (q (q (w 0xc9a3f3c83d0a7a 0x14f43ee47e98576 0x19cc13247ed9076 0x212c24a88048ce7) (w 0xc9c2d785a08fe7 0x16bc25b483b8d26 0x42eb811a8b5f 0x2142a286da8003)) (q (w 0x175e2a287e08237 0x10da454c31b0109 0x19ca198c331066a 0x21204fc18b013e) (w 0x259c4b646738a7e 0x149c28c48db81aa 0x238618386da8a4f 0x2d646580b51191))) (q (q (w 0x293a48bc3c50975 0x253a4b3c2110412 0xd3e1a7844d07a6 0x1eba4bcc5450109) (w 0x14cc3ed49f78a7a 0x150c3eb4a558a7a 0xdfc2384a718a8a 0xdfe2d585a90842)) (q (w 0x11c627e84f910a1 0x16a62a285390fb5 0x26d435b4a73810a 0x247c35d49b58d9a) (w 0x32c35946cd8d9a 0x1b1a48fc42f13e6 0x21253cc6bd0a7a 0x151435e4a7b9482)))) (q (q (q (w 0x265e005899694fb 0x1a463488497127d 0x24fe127825507cd 0x18b2540c8a1047d) (w 0xe5c28c462d904a 0x296e52d870a950b 0x1276250849d0c5d 0x186417482190651)) (q (w 0x12862ef85dd0c1a 0x1e22544c5450f11 0x12840b04a8b92f2 0x2a3e4b28700951b) (w 0x21bc10e822113b5 0x128617d81190942 0x276e26684c90b39 0x1dc2548c4f10b59))) (q (q (w 0x263a3f1c7e301aa 0xe962d885b5074a 0x1c8a4c7c8971401 0x263c1954723849e) (w 0x2a4e0318150931f 0xf9a54ac3cf0125 0x1304471428d851a 0xbcc10a485190a2)) (q (w 0x2a6601380e2952f 0x6ea54dc0650299 0x5320ddc3bf014e 0x3f254ec4a7017e) (w 0x47c38f4a9f817a 0x12543f04aa18246 0x2a9629e880e9547 0x3fa0ddc1bb02a1)))))) (q (q (q (q (q (w 0x1f7a553c4210852 0x18c2554c76d0576 0x2aae0058007001a 0x2ab612e83e30ad5) (w 0x2abe2ac8211145d 0x2ac641f84950ffd 0x83e187820f0299 0x11da559c16d0db1)) (q (w 0x2ad61f1895d02ae 0x1ec255bc57b0f6d 0x80c4cb4ab98a6e 0x27920eec1dd0407) (w 0x106423743e787ce 0x131e263870a93cb 0x2aee3c480730de1 0x18c255ec16d12a5))) (q (q (w 0x1a4229ac62b0a6a 0x5c435d462b82da 0x5e4359469182e6 0x133c1f3417982e6) (w 0x1c39343e7801a 0x2aaa393c00d0016 0x117c3ef4aab9046 0x1fec3934abf8d7a)) (q (w 0x1b3c22f884a8e4f 0x1b6c25187e08ff7 0x92c12b8aaa9583 0x2b162a289a49587) (w 0xcba362c4510d89 0x1c9a563c17f0496 0x2542564c30d0616 0x2b1a565c95d1142)))) (q (q (q (w 0x4644034ac7861a 0x1440444acd8f3e 0x122e186848a959f 0x20a2568c5450fa9) (w 0x1f3a414c00b000e 0x57c0398abb0232 0x5fc0a74abb82c6 0x5f4245832e95a7)) (q (w 0x2b5e086878c95ab 0xc044414ad98dae 0xf9413f44a38946 0xcba56dc3450722) (w 0x1fba56ec30902fa 0x84a56fc6c908a2 0x84e296852b076a 0x2b0a295c29d123d))) (q (q (w 0xd0c427452d84a2 0x247e2658984909f 0xfa2e0c4cb0b81 0x69c294403f82da) (w 0x14a61bd884e834f 0x69a2edc4d10bb5 0x5dc20941a7849e 0x213e1c48ada8827)) (q (w 0x19fe33f802b1249 0x1f42103c207132d 0x7ec17249258a82 0x2b0e185880a930b) (w 0x1e3a492c9251019 0x1f6a3c5c78b089e 0x20c642688310a82 0x1fd2426c5410fc1))))) (q (q (q (q (w 0x12da3fac817089e 0x12543fe4adb892a 0x2b8e29c808495c3 0xb9a572c3f90905) (w 0xc061808ae78216 0xc2c574c5390a59 0x2bb650d834a95d7 0x2bbe29d853d0fad)) (q (w 0x2bbc3ec8541105d 0x21364268836905f 0x210c3f7844f1021 0x1e2e3c5879c95df) (w 0x1bca578c1910a2d 0x232579c69102f2 0x1c120a1c0910286 0x123c0e84af582e6))) (q (q (w 0x746246848907ba 0x2bde05d817b01f9 0x29aa559cab30de5 0x5ec0a54a6b83e2) (w 0x188442c855095f3 0x1cf22a8c6690cc6 0x154425d85530a9e 0x5dc0b986d08a9f)) (q (w 0x5cc37b41779566 0x5cc38045518f46 0x5cc30b47018f5a 0xa2c0a9473d8e36) (w 0x1d9613787648517 0x212559c1730e11 0x15043e74afb94e2 0xc6c57d47fd8ffa)))) (q (q (q (w 0x67c0c9865c95fb 0x15043d14193832a 0x15043c447ad8f5a 0x2cc2bb47958f2a) (w 0x10843524aff8162 0x2c0e34f84aa9603 0x2c1630682fb0db9 0x15da33fc0050cfd)) (q (w 0x120a137c26f07fa 0x15921cdc39b072e 0x23c42b548f391e6 0x30c49548f19232) (w 0x14ae295868e9257 0x1a3e0ca819d15e1 0x18d244aca111129 0xdcc21f463589e2))) (q (q (w 0x1b3636687689423 0x20e652a85371071 0xae01580270885 0x1f42578c11908ed) (w 0x5cc3d745518aa2 0x5cc3d347af901e 0x2c2629e87ae960f 0x295641c8a550fb1)) (q (w 0x1c0a583cb070df5 0x14f43f04b0b8f5e 0x14f43cb4b0d907e 0x18843ab4b0f8f12) (w 0x1aec0b486f29623 0x5bc35841698db2 0x2c4e29b87988d63 0x2c5651580c710a9))))))) (q (q (q (q (q (q (w 0x2c5e19f83410955 0x1e8a58cc58d1335 0x14f43e749f793ee 0x186c3a44b1b8ffe) (w 0x1f445548b05163b 0xecc20d84aa963f 0x15e428e855d0ae6 0x16d42db824904b2)) (q (w 0x1724351808505ce 0x298432c865103ce 0x1ebc08c838b14a6 0x69c51741e7891e) (w 0x1fda3d7c4f10e62 0xaec58e4a2f960e 0x203c3bd883d160a 0x21418d8b1f0a7a))) (q (q (w 0x79c2a8480f9482 0x27dc17d80b5101e 0x21412487af1636 0x2c0a0f3ca41105e) (w 0x80610084c10772 0x109c2e4889b0ae5 0x16dc25586ad0836 0x1ebe247851d0772)) (q (w 0x103244dc2b111dd 0xbec58287af0cc2 0x5cc1248119091e 0x249404287ad0ffa) (w 0x79c10088c914e2 0x4644468af083cf 0x203c5848550881b 0x2123d7c0b513ee)))) (q (q (q (w 0x2236520880f862a 0x23be1008a71101d 0xb320f3c1e7111a 0x150441b42cd89fa) (w 0x79c3f08b0d0402 0x20de41c87d883cf 0x20c241cc1e714a9 0x79e0f388390402)) (q (w 0x20e640085370f9d 0x1b72155c0ad0555 0x137c2b746dd8c1a 0x14dc4224a538b4e) (w 0x1ac2584c7e11607 0x8043d746b182d6 0x29523d7c2011636 0xd1c10087af0a5e))) (q (q (w 0x79c21084ab0766 0x14be5828972868f 0x1f443d186f70aa2 0x1c0429747af891e) (w 0x1eb42a089251192 0x1ff4223848f0f5e 0x2121a3c34703ce 0x2a943e842298452)) (q (w 0x23bc44683468a5f 0x140c4224347868e 0x1f8458682010a6e 0xd1c58b882d0e6a) (w 0x79c21084ab0772 0x26840b889588a07 0x20fc1c5848f0e16 0x1b3c22387e1100e))))) (q (q (q (q (w 0x804426438b88d2 0xd1c40b85030716 0xd6449a41e783ce 0x1b840b586fc868f) (w 0x15da1c5c1770f52 0x140e2208a03015a 0x1d8a370c89f02bd 0x35c07f47af8492)) (q (w 0x1d439e482d8176 0x1acc0ba86d0913f 0x1f820b4c1690d62 0x5cc378417591c2) (w 0xc640f38b0e8d63 0x1ac43c746b394f6 0x4740ca46b18f0a 0xd740df84ea8da3))) (q (q (w 0x1b4609086d091c3 0x1e52477c2d715b9 0xc640f386b30402 0x256620d8b0083cf) (w 0x1acc10081e715f5 0x806559881483cf 0x1bda140c2810ee5 0x1f7a359c7a311aa)) (q (w 0x240c3ad491d923a 0xf0445e490385ce 0xf1425c43c18792 0x19442f2865f02c2) (w 0xf061e084790cb2 0xb644be84fd12e1 0x1bba16cc1a309fa 0x10da295c9f30a56)))) (q (q (q (w 0x9c33f48bd9142 0x2a4414985948cff 0x17c0a649719336 0x21bc429874892e7) (w 0xd2c2c8862c90df 0xf4424984b88c5b 0x29ee1d583da93e7 0x1892552c1730e0d)) (q (w 0x1892050c40b0142 0x39a205c4150132 0x39e0dc84f50596 0x6e632b820d1299) (w 0x93c165c525149d 0x3a404c815e849f 0x15143ee4099818a 0x2fc302808a818b))) (q (q (w 0x14dc3ee441581da 0x53439a81068c4b 0x3fc39a80929567 0x316062876095bb) (w 0x2a94580c7b3062a 0x5060a0808a954b 0x592582c08302a9 0xed428c4b178212)) (q (w 0x53407b8092963b 0x2a965528812963f 0x592369c6d30a01 0x42c46d48bd917a) (w 0x24b421b4b2184ba 0x2c8e4538976925b 0x22fa366c9b50d99 0xb404b48bf84ba)))))) (q (q (q (q (q (w 0x196c0f18107020a 0xb3412a82dd006e 0xeac4d8409789fa 0x5bc44c42cd8a2a) (w 0x5bc58a4899818e 0x26641b984e4936b 0x2c5655487a29333 0x2c9652a84c11061)) (q (w 0x2c9e03b80350121 0x1e9418883130041 0x2c9c04247a594c6 0x2ca601380fe94c7) (w 0xd404980910276 0x1941eb80929657 0x2cbe05d814c965b 0x1d7a598c223054d))) (q (q (w 0x137c2d3475f851e 0x26f60e789bc8b4f 0x106c23f80b30801 0x16dc284847888ff) (w 0x13041b98a4c9667 0xc643a84a4d90ba 0x2852010c02114de 0x35428089770b36)) (q (w 0x1a1c32586590c12 0x18ba2cdc3e30caa 0x29b232ac449089a 0x2944243475185e6) (w 0x5ac3334a518906 0x199e42a832682d7 0x16b242ac1731021 0x37c318497d92fa)))) (q (q (q (w 0xbec53040dd81ba 0x1e7415d878481bf 0x1c1c552823e94c3 0x4643cc4a6d8efe) (w 0x1a443d44a6f9002 0x2cd61d485c08d23 0xabc180c88f0601 0x22744bb42af84ba)) (q (w 0x225c3a4489d886a 0x10241f64b3792ee 0x12ca1f6c435086e 0xe442fd44098c0a) (w 0x4643f686e71006 0xae44da84130212 0x119431188130d96 0x1c1c223882508d2))) (q (q (w 0x1ecc17d831b0efe 0x104e2a28761062a 0x29b4259c3cb0869 0x1dfc06a85dd0c8e) (w 0x25344204b398e0e 0x204c25d83cf07aa 0x186432f8757046a 0x1fc42a088331672)) (q (w 0xc5418d87b30826 0x111c55285450ec2 0x28fc435862c87ab 0x16b42d584c309fa) (w 0x211c1ea84551522 0x1dfc41282b10576 0x2bb2209c8490636 0x283c365885f07de))))) (q (w 0x30c06387f11066 0x58c53685410212 0x200c2ee888902c2 0x104c3a4886f0c32) (w 0x1c1c55288251092 0x8c4034831b0efe 0x2318fba 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053922586415644778),(14,846849518089030855946956030024),(16,14362787926),(20,127008760782983),(21,118761685377159),(31,2535548817783202240660741470543901),(66,1425454),(75,75264524574524633112617113),(76,708186330525489717430808944659),(78,846853145309220565352855535686),(79,282270278373146871828672757766),(80,16617236416925606785221221818539524102),(81,916177787583101432530488442964),(83,8117414157133615882380),(90,1990686),(96,121508719665298),(98,16241770610),(109,8966104026352293486731),(110,8855405529915917942896),(111,309512818472836928721450778650),(115,8892371075659052949657),(135,12765583798204147130397),(137,122407096840658888262115334),(141,11678220316),(149,102265051635847),(150,119859250954395),(151,7822338331537795268742),(154,792729752825061391),(155,8276139231400080858977336694308914),(160,66800826099905187521085576),(161,7674696811760306995336),(172,127008761258150),(180,105563586494497),(181,11806208973589243486237),(186,85767141990461),(187,105563586043937),(188,83569393803297),(194,80273610948643),(195,10847144907794660253719),(198,194620672491619),(199,91819019944070),(200,94018043199622),(201,1117026308049682566),(202,124804368777350),(204,549957784193497929607120731413282958934050),(205,92918531571846),(206,95117554827398),(207,99515601338502),(211,136905372631213),(212,9187577560622870315190),(213,16242262243),(215,11437526291494759424041),(218,12027736546106405347334),(220,1121528813870252205),(221,39216688545572550453213186462837874828),(222,684613670324084766),(225,819750800968704134),(226,1035927981531652230),(232,542278793642921171429886263318),(233,8892398125847945208020),(235,936841642433953932),(238,1049464069583937707),(243,133605495619799),(244,10994736874783114616842),(250,837765199746654346),(254,212523165492200682788326650029407069528578917757329434),(256,136347495440417),(257,1026919682966642856),(259,1067478468093370536),(263,4462605538907061055616509398958228),(265,1080994218401595534),(275,14564114486),(276,11879669806),(277,16107618358),(278,100067437764751),(280,599235825465513757659963596859),(285,963853889651286094),(286,123616834470152191827386402),(287,10551929453568162258958),(288,277328793864097632646026559522),(295,1121528814138876077),(304,1094503917571219669),(305,1040450275608019079),(306,11289920815357093109778),(307,37783212025555599678210098),(308,869298643206905886),(310,1094498968695120058),(311,1094498968694874259),(313,837769598330101906),(314,117570471175457090184601610),(315,1089973376620322962),(317,29319845686869884500394006),(319,8929215044004330766538),(320,100059920646177),(321,10884029392041627942946),(322,517249969341432039186687935647780430217282),(325,66497856869826268782346380),(326,1103507265045233832),(330,129208119345182),(332,34760233285634986286137366),(341,102266997989527),(342,75264598474127207284015278),(343,37783174879836731571675161),(356,869296444452053046),(357,9187564045425672847533),(358,1062978719844090065),(361,1121529912375124149),(364,1121529364297031849),(374,106115087343670),(376,9187573052624927908041),(384,10588994080701652656157),(401,777500098112323837167787278395),(402,11806479192865622130736),(408,188022327369750),(409,111838699131638170830815282),(412,1425438),(413,8929264583050610270409),(414,14794739153262386675778),(419,8412683683695116361863),(423,3579060206902842753046),(426,118211795427475),(433,1085496168560591049),(443,869294795721678902),(444,65288783476248604570755208),(447,9187577548526832779416),(449,86444910960509036817276950),(452,1085496717980950733),(453,12886179873),(454,14942159955973048975366),(455,66498926925102680015872140),(460,133055739748507),(461,990912328639283339),(462,1026942225773822109),(464,269902967976462551764787347462),(466,517249969260297448407461202620828797698114),(467,11843327642267988451354),(471,12953460790),(472,7674768884197953224840),(478,136904835448911),(480,29319845736435318991872026),(490,75264561472492187815632955),(498,1080993118353596618),(499,73450656238788712510881960),(500,7505328435577908255056601729613842),(501,282280555275775397087943393298),(502,846853145309220564801958363154),(505,1090000867430719627),(513,1089992620221554834),(515,1121523865061171353),(516,8892389114798990229680),(517,16617236399593237087901235419493253126),(518,27808651527886044909617183),(521,40214035515092900449055642943861776441),(522,4888625263500792456934719463997580),(526,7859263338288086687922),(534,73752592532275843088703636),(541,1085497268139204777),(549,122408203798455938494070850),(553,72844901912760708811284618),(554,1121529364297220297),(568,136904835449001),(570,1117026313418997970),(575,121510397894811),(576,8080646800015419990166),(581,8412584596254762442891),(588,297140974714950986839901093940),(590,123314123386407213708361757),(592,37782289463144991374442527),(593,309521584070576445756839034909),(594,2028478672963555933725056765018140),(600,5050916748228279694518374927663136),(601,12617969311018599497743),(607,15089733908562725388294),(609,16242229475),(610,4612122915974116933661),(611,10469998625),(615,124806650757288),(616,16175112368),(631,13282160193960348811304),(640,12617969311018801094687),(641,73450582442805770187129014),(642,9150666051479267508390),(648,837768498281513018),(651,1080993118353195178),(656,13429734148749316948012),(659,1058458625931321514),(660,136905439715529),(661,117659959230487),(662,106114953126000),(663,1917024),(664,131957301805228),(666,1080990364205138054),(679,36574175444400737622622240),(680,12885540897),(702,13872496542212319518776),(706,13724918087124272185396),(707,2515308503280075497729613917339700),(708,1121528813869506649),(713,136355885498585),(714,134706416476340),(715,136355885252788),(717,859166961513258265664530341919),(723,9187577554025263595719),(724,1966127),(727,106390084339080283384422432),(732,14351864145614343323654),(733,13651153631026661179442),(734,262474119626695491017844785186),(735,14499591230488700059682),(736,277331515939561726010775109666),(737,15089887040847405711394),(738,3449143),(739,3514655),(740,3547451),(741,13688047119174080364604),(745,3514649),(746,3547417),(747,1015855),(748,3416349),(749,1085489020795486384),(750,3383583),(753,1121530462063755417),(754,3547423),(755,14499591248083033849922),(756,122406174417886809864421391),(757,3187015),(758,117570471193471488694116358),(759,990912324880752787),(760,2150183021712667094620374800023562),(762,37782916796576829731733536),(764,3383599),(765,8412701696994047139994),(766,3186995),(767,8560329705972183711912),(768,3383607),(770,132506453704913),(772,3547447),(773,3383611),(774,3416379),(778,13872496542762679066649),(779,80273610948638),(784,3547457),(785,1121521666105204940),(786,16241279089),(787,71032730754029767500349595),(788,14942313105852063088706),(789,29319808829440772280672285),(791,15052993570294320398402),(792,1080944184179867760),(794,9187564043226314383574),(795,3383631),(796,309514329630174497402702397472),(797,3481935),(798,8966203116541158547657),(799,3187027),(801,9150675030637351862389),(803,3383639),(805,3449175),(806,3514711),(808,3383643),(809,1292583676697788442),(810,123314123386405015691821122),(811,1121528814205984976),(813,1121523864993988761),(814,1117026313418735794),(818,3514721),(819,19647258430245742634549270),(821,1562766664964194318),(824,1121521666105114777),(825,1425515),(828,132506923630797),(830,1094504467595583690),(831,1089990971020664967),(832,309517654212968340240143351840),(833,65289669010057027776749704),(834,3416435),(835,3449203),(839,1080993112984207494),(840,864774695634083871),(842,309521584070535900715809177632),(843,136355885252793),(844,837771247731761298),(847,133605831188693),(848,133605831123122),(850,1035946675981140168),(851,1085496168627699916),(855,3383667),(856,105565598990369),(857,58031317285805668635426830),(863,14020088509750865256508),(866,8486186877131357364311),(870,1116998272919207993),(872,1022419930287661190),(873,6937292252650342671580691286982687),(878,1032515439619671655611281924127),(880,16926990787607296603275286),(885,123617277192009961460531234),(886,120406858768467),(892,14362820694),(895,8966176093294126874824),(896,1035933474257379361),(902,75264561580636860640370904),(903,134704738697353),(905,819735405792378934),(907,837749804301860922),(909,864771402066083904),(911,80273610948686),(912,8966176092743229816966),(913,8892267487368991449230),(915,981883686357368922),(917,80273610948704),(918,36574286156372784414244886),(920,9187573055923462799573),(922,125359158403281),(924,8670987639222433071242),(926,7084207325725359611937),(928,134706416484541),(930,98967590600828),(931,8707921672960638042284),(932,11806479192865622130720),(935,16926990841650492131713038),(936,57123921881760154756759566),(937,1094495670428213395),(938,1425504),(939,11806479192865622065184),(940,37783211921949166198521888),(941,14020088512500852293692),(942,6494033124652764741768),(943,136904768463029),(945,132506654941360),(946,1094498968963309715),(951,66497856869815823421882521),(965,1117010367815032890),(969,1116991675178483832),(970,15436562490),(978,14362001441),(982,15436611648),(983,132506654941359),(998,1121523314298642585),(1009,8043744286519219970071),(1010,65288746582760457151651976),(1011,16644915320),(1012,11806461178467179749408),(1014,16242262130),(1017,1117012562409168989),(1018,117656066662489),(1021,1116976278793887833),(1022,15436824666),(1029,98967590600800),(1031,1581102),(1037,1035926881885814886),(1039,1053941280395296874),(1044,1026919682631073959),(1046,65289927079803932852248712),(1047,1917158),(1048,1966310),(1051,16108044394),(1052,16107913306),(1053,8357145076113027251948350610014240),(1062,1884284),(1063,8929282601847367581901),(1064,133606770761902),(1065,2629919),(1066,1080925487582421023),(1067,1292568830941724704),(1068,3449209),(1069,3088705),(1070,1094503917638443206),(1071,1026940026482163865),(1072,3088737),(1073,12986944725439260139551),(1074,2892063),(1075,36574286084320138514333728),(1076,614091710584585833374241325254),(1077,129207784546474),(1078,1040450275608043655),(1080,1094477525801844870),(1081,11437526296992653131814),(1082,1032515441575152628765896966170),(1083,118211527385238),(1084,10551974489564368805902),(1085,1040455773099180166),(1086,2629947),(1087,309514328670813196232205615135),(1088,19647258394216945615552526),(1089,309521584070576447957808676896),(1090,5050916748228279694518374927654944),(1091,2892097),(1092,1085496717511073962),(1093,29319845736440270149992480),(1094,1917121),(1095,2580767),(1096,1090003059340124272),(1097,80273610948732),(1098,601708682971479263127449272524),(1099,2629943),(1100,2398324453952576544793),(1101,114857140314784724117061689),(1102,284752808613717738307371589654),(1103,58034896359532168399822881),(1104,2810143),(1105,26599578080272879938953242),(1106,3088727),(1107,2547999),(1108,1499182),(1109,1117010367546597430),(1110,1044962121573015718),(1111,3416445),(1112,75263602133733207933354120),(1113,1116998272918749241),(1114,14315123807345938333762),(1115,1966110),(1116,16107700288),(1117,29319845722916825407553568),(1118,26297162157915291007500302),(1119,34758831188952601950732314),(1120,18136064257745605194104854),(1121,1094504467595583658),(1122,3416411),(1123,130306826453197),(1124,1884190),(1125,1916958),(1126,85766269542459),(1127,8412701700842472407194),(1128,12885426223),(1129,12886327360),(1130,19647110820264355939139598),(1131,9150404784419448447030),(1132,36574286124867380446691360),(1133,26296202859679909463449626),(1134,1099011914909573335),(1135,132505111175335),(1136,1040455773166362759),(1137,16108044462),(1138,1094495120471548039),(1139,1058466323049701515),(1140,15704899680),(1141,14631010397),(1142,72846304000435343800713352),(1143,7121285482350571135129),(1144,284755830743754298146871984154),(1145,1445719259778662482),(1146,1085495067505270953),(1147,2332704912893443004169322554933270),(1148,3039543),(1149,130307833077932),(1150,3121463),(1151,1121529363693240532),(1152,136354006221005),(1153,309521584070553912365539541018),(1154,136347294523422),(1155,1445688469694529562),(1156,74962366992199753001500882),(1157,6863008486290155315225),(1158,86441553801713007995387935),(1159,129207784136843),(1160,129207784038539),(1161,864757652734271518),(1162,13651108582383788974135),(1163,12986944725439192760335),(1164,11585073225236054728730),(1165,851282596369686674),(1166,136355683147854),(1167,277331515939597768003812868140),(1168,1094495120404332698),(1169,7084252354570109820987),(1170,1884256),(1171,1026942225639637192),(1172,70125667395848190443806784),(1173,1040449725516537879),(1174,1670883296013762582),(1175,85222285762590),(1176,1121523315305160857),(1177,1094495120471548054),(1178,8412683683694915035271),(1179,819754099772031030),(1180,1094498968963555482),(1181,8412710711340798935190),(1182,118211594494102),(1183,1085492866602918065),(1184,120410617782426),(1185,29319698112917294823981078),(1186,1099011915513651410),(1187,1292566082363932698),(1188,16926990841650492131688462),(1189,11806479192865420607517),(1190,1121528813870252208),(1191,29319698144468883111936022),(1192,10551947470165694996502),(1193,10551803340134145040406),(1194,68916704768357243251392650),(1195,12765709902292852490266),(1196,1035949424760234184),(1197,29319845736440270149648410),(1198,12618090910408166268950),(1199,1044962121572728967),(1200,309521584070535900715876286496),(1201,72846340947973834312122568),(1202,127001244287006),(1203,1121528813870096557),(1204,100059182276633),(1205,26599578134303431016497166),(1206,10551929453568162258970),(1207,12987052816778052313120),(1208,9187568552323835429075),(1209,8117288054694580748427),(1210,6789122479188201341063),(1211,11437499272096421175318),(1212,1425487),(1213,1094495120404078731),(1214,1121529363692978356),(1215,1121523315976634537),(1216,37782916774041237999468570),(1217,104576695519583047600529439),(1218,11585046203638290464813),(1219,63475320946320323218677814),(1220,118761685926023),(1221,544759813427198308464242081834),(1222,116009685147786),(1223,215421213946507966182341214239),(1224,1121523315976364201),(1225,1121529913046130869),(1226,15704965174),(1227,1026919682631098536),(1228,1044962122311319761),(1229,1121530463808970968),(1230,133605831155925),(1231,1711502556964552764),(1232,12765561280205473407007),(1233,132506990518448),(1234,98967590600782),(1235,9187514494833447813320),(1236,1121530461929537689),(1237,3514715),(1238,981870484633411611),(1239,11437373169657520209951),(1240,1062978719844090060),(1241,9039940542243771400392),(1242,2398346975798534291481),(1243,1094503917571096746),(1244,13873000950870357991512),(1245,14020088505352482938909),(1246,2271889873848535090615370587144226),(1247,86446239585456102966550542),(1248,57128423418805974448898184),(1249,12214255663),(1250,1878069771875745852),(1251,120960977616923),(1252,123615100291544634567647238),(1253,9187564043226314358984),(1254,3039519),(1255,1058466873409249419),(1256,931039717331005828323848421448),(1257,11806479223652350337056),(1258,1044962122311000233),(1259,117269494144196338226946082),(1260,1666456664415027250),(1261,206716307021912),(1262,122105197422654854925770786),(1263,11806461196059701379097),(1264,7121294492848293650486),(1265,7674768869354546372744),(1266,1117012018962522312),(1267,1085494518957662409),(1268,15436529718),(1269,120960977551507),(1270,1121528814138876109),(1271,73450914551760238665187532),(1272,601707171482019217629267410998),(1273,12986944727088460570656),(1274,8966144560948835467414),(1275,15705047104),(1276,972895730300936330),(1277,69823878784448976383066262),(1278,19647258443765338347929626),(1279,98416425255046),(1280,11437373169657520111647),(1281,8966135548799832473746),(1282,1035946125889290374),(1283,1094498968963571890),(1284,1094498968963571893),(1285,73450582456316567458594962),(1286,8523413684433464967302),(1288,972895731106586825),(1289,7969961829223145488518),(1290,111829918476942290041921591),(1291,11437499272096421175334),(1292,128107534688406),(1293,1040450275608436886),(1294,1121528813870399654),(1295,102265051004955),(1296,1080966175620202523),(1297,1966176),(1298,12987070831177165439005),(1299,131953609793590),(1300,1085496717980573866),(1301,11806208974138932191257),(1302,1117026313418776754),(1303,119859653066785),(1304,786479),(1305,1094503917571063974),(1306,1094503917638443174),(1307,995415378779332754),(1308,15906709713),(1309,8966153565944704819334),(1310,65894279435249244284600468),(1311,1085496717980590253),(1312,1916975),(1313,990912328102027403),(1314,133605830893749),(1315,1085494518957547689),(1316,7969898751338826875028),(1317,7969898769480768733332),(1318,601709892044926880138495885490),(1319,1121528814205984944),(1320,8117553796211801292946),(1321,75264635376620353927921863),(1322,1966314),(1323,990912328639144093),(1324,837769598330101899),(1325,119853277749278),(1326,385054),(1327,1094503917571219657),(1328,9150449853946866901047),(1329,7674638256168789663790),(1330,1121523315976298665),(1331,122408351372412926619615298),(1332,123315045737123898500644930),(1333,1058470171944280203),(1335,8855419042361449373723),(1336,1884207),(1337,1966254),(1338,123617129618052973334986786),(1339,1666447868389384290),(1340,15704719384),(1341,131955422748872),(1342,10200932376),(1343,1445724207648178236),(1344,12654858277971051143182),(1345,1121530463808970936),(1346,1062978719373934731),(1347,9187573052624927580329),(1348,12482723887),(1349,12483674170),(1350,160950341171321142648986877966),(1351,62679277158430),(1352,1121528813870317752),(1353,8117414164280642871450),(1354,792721504743784529),(1355,8707655931444491026493),(1356,963870385950048399),(1357,8117490718327281238164),(1358,66196547657538609962229900),(1359,55617266144289887205113992),(1360,986374640459890766),(1361,53332555817038),(1362,16241279009),(1363,8154420235271450837128),(1364,1116992768381034553),(1365,1080962878159519856),(1366,111829881506892948957519927),(1367,1085496168627544240),(1368,1053962166686457949),(1369,37887237359087562859652910133361606792),(1370,7018560508610361091499881717309471),(1371,864757656761294912),(1372,131954280882240),(1373,86446239720557494717898774),(1374,10551974491763392094230),(1375,1116976276981882958),(1376,85768417288270),(1377,7121294487350735511648),(1378,98967590600751),(1379,106115221528733),(1380,8043649714780571410522),(1381,284753715345052498618726211606),(1382,981886981669904411),(1383,6493974575107688980616),(1384,1876015),(1385,8117436690524915581076),(1386,564558995374124356240726499467),(1387,8043618117555973234715),(1388,8043618171433854951451),(1389,12987070831177367224352),(1390,4624936612328584705021965742735496),(1391,8855401009271242760281),(1392,8486484127351483146333),(1393,1425521),(1394,1094495670428688586),(1395,11584825526706189361181),(1396,106114953125935),(1397,869298643810885679),(1399,1117024663345430617),(1400,12765561280206010277919),(1401,105563317608481),(1402,1080925489730166817),(1403,6789108968389319221384),(1404,6936682921528952782988),(1405,1884334),(1406,1884343),(1407,133605830647955),(1408,16241279040),(1409,16107143247),(1410,66498631664601462664831124),(1411,981890278393331745),(1412,1966204),(1413,128655746220065),(1414,1917052),(1415,15704997946),(1416,15975443353523980730400),(1417,131953878229050),(1418,1116998272918601785),(1419,1288114707659669518),(1420,9187573055923462799541),(1421,15705260122),(1422,1058460825156141226),(1423,4462667441651053942844626727805068),(1424,284752505349182113926925770781),(1425,10588949044705781800982),(1426,16309420259),(1427,7674638264415596781703),(1428,65287897906425678936473735),(1429,534852967607878815681713741959),(1430,8892253978219376779400),(1431,66496823744058005826723980),(1432,11437233557518778810383),(1433,940939006552453628518105317402),(1434,277331515939638287204440408098),(1435,309519768837001462063827255318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568800,get4 s2568800 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568800 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fc41a680d5086d 0xe441ee895509d6 0xe742fd84870a26 0x42c41988030dce) (w 0xba42a081090232 0x1c1c412860b0c8e 0x2cd221bc1e50fba 0x15e42d985b503fe)) (q (w 0xaec42383d50b56 0x1d2415881cd0566 0x1cec30c86a30eae 0x10da1eac2fb154a) (w 0xc6c3bf81f1045e 0xe1c4c18812886f 0x138c1f7851b1006 0x1b2c42f84430882))) (q (q (w 0xa9c3f880c3018e 0x8cc1a281ad1402 0x10dc20982490812 0xc6c3bf8707104a) (w 0x180442482fb0462 0x1f742a088330ca2 0xf542a088330f5e 0x210418d877f1092)) (q (w 0x1f744bc85070fba 0x2c043cd86250fda 0xec61d583b08463 0x29221eac0ab0bdd) (w 0x31c46a440982f6 0xe0449344138572 0x52a21bc0fd0202 0x4e40a0411d823a)))) (q (q (q (w 0x21e0438b048273 0x24a081c0bf0205 0x1cd42ed41418302 0x17be0b786908bb7) (w 0x189657986c30dfa 0x1f6a316c3ab1639 0x296c37e46918a8a 0x1f4424a87ce8d97)) (q (w 0xdf453d46e78fc2 0x1c1e0b3808886fb 0x1cee3cc85370f11 0x1cc4541846b05bd) (w 0x6840d281a70b16 0xb1c2c68a82834b 0xb7e21384ac858f 0x254a235c0b10321))) (q (q (w 0x113c25b43018602 0x81e26982068ec3 0x134e12882d7065d 0x28a22f7c0e50bdd) (w 0x604269477f83da 0x39e12a80e689a7 0x104a1a3c33f068d 0x13442ed441382de)) (q (w 0x1e6e1a089588bb7 0x26f22f8c1890be1 0x5ec59547b38992 0x25e0bd80968fbb) (w 0x1052050c3350141 0xd0c1a3441582f6 0xd1e23488e48687 0x1fb616b82d1000d))))) (q (q (q (q (w 0x293c4a681a511f5 0x1fc622788d8834b 0x1d82401c9130ddd 0x15b421f4813910e) (w 0x20964d68ad68adb 0x294a155c2ab0ae5 0x4341e048338b16 0x11de3358476821b)) (q (w 0xb342ae81dd0aad 0x5520eec86b0a46 0x12e098812d0096 0x402096c20f029d) (w 0x4643c441818302 0x26fa107c6f70f9e 0x7d22abc9ad128e 0x9c42bb41f594b2))) (q (q (w 0x144098466b87fa 0x9e613c809e9083 0x211e0b381510715 0x1d9a100c2010f69) (w 0xaec421486f94c2 0x210a443c77d0f62 0x108c2cb48d58a6e 0x23ee15d87488847)) (q (w 0x20b2489c0d715ed 0x1cc3ed492790be 0x35c05b49598e0a 0x1b5c183879e816f) (w 0x12c0a746d7919a 0x233655187ce8097 0x20d63ef85411069 0x100e24484030919)))) (q (q (q (w 0x146a246c2fb0d01 0x2122103c515040e 0xba417582fb04ba 0x108439a89628a37) (w 0x36e1cb80da8d03 0x21262c689930351 0x27fc05581950aed 0x26241cb8441090e)) (q (w 0x81a4b1cae507f2 0xf4c53442079092 0x17c24c1c4b70976 0xb9c172804703f2) (w 0x7f61b481fc808f 0x472252c3a90949 0xd43ae411d8176 0x1c324dec0770be3))) (q (q (w 0x3fa4dfc4f10d02 0x2b62148c1050522 0x194c0af49ad935a 0x283e02a83be8ca7) (w 0x218a514c44715b5 0x178432584350786 0x12da431c5dd0cbe 0xca419384b903fa)) (q (w 0x17742ec86190cbe 0x79a0fec2f90bbe 0x1451d45d99242 0x11562b084549243) (w 0x28ee52783b51299 0x5aa524c4c115fd 0x5620b5c2f9120e 0x13041ab8a5f13f2)))))) (q (q (q (q (q (w 0x1a844ce8a12920f 0xe240ee499d87e2 0x27e618c878483bb 0x1eda509c5e512a2) (w 0x117c509866915b6 0x1da406385ef0f6a 0x1040004a138d76 0x26415389770032)) (q (w 0x1754304887902be 0x28942d0869d0bca 0x1c643d087b70af6 0x26606385ef08be) (w 0x31c304897713f1 0x27e4334809893f3 0x1b343b487b51426 0x2adc30a40998d76))) (q (q (w 0xdb420549f98d3a 0xa9c00c806b1427 0x21e40af80eb01d2 0x27e42f285d50c12) (w 0x1eac25d84b70746 0x17bc22f87190f42 0x2cc443c406b818e 0x1ac33485e50c12)) (q (w 0x1aec0638099010a 0x1ae36687690f6a 0x26606b80d90e35 0xd2a2f7c57b1429) (w 0x3fa130c26114be 0x215438246cd8832 0x1d24429895090ab 0xc9c11a8a9693f3)))) (q (q (q (w 0xb1454f4a158656 0x8541dc8150858b 0x107c366406780ce 0x1b3629b86da842b) (w 0x77e27381df0a09 0x193c32386211075 0x15342a985f48a0b 0xdcc2b689e68a9b)) (q (w 0xd2c17886a70696 0x28ec31187311336 0x2872178c4f109a2 0x16aa2a9c829099e) (w 0xfc42c584410556 0x13f447a85ac8557 0x11841f886a48adb 0x284435244618682))) (q (q (w 0x9cc48d828a8beb 0x169e2d3843e8517 0x1a9e185830d0019 0x188c1a58833087d) (w 0x10fc26f85029067 0x137c05684449077 0x19aa2b7c56f0ae6 0x169421f883b09be)) (q (w 0x1b14406456f8ade 0x8c618c82308d8b 0xa9a41dc17b163d 0x13c44cc48f5857e) (w 0x8c40624a118372 0x8c61e188a2818b 0x1d2e189831b0e95 0x289635e85370d91))))) (q (q (q (q (w 0x3142bc83f90645 0xbec44d87488647 0x13041c489ee9137 0x28ce51980c494a7) (w 0x22d206fc49501bd 0xd2a52cc4910926 0x1b0a155c6230556 0x29f435a417982f2)) (q (w 0x281c06246b5862a 0x258e1308962940f 0xa3236ec6dd0189 0x15dc062428d89aa) (w 0x15de06a802089ab 0x46455689cd02c9 0xdd427449cd81aa 0x2484062437589ee))) (q (q (w 0x6e458c85529243 0x191c259823e8373 0x354334865f0bca 0x23144578b328967) (w 0x29b618c808494c3 0x1f843e784a10f11 0x5e435d4a7b8a8a 0x46417d82e682f3)) (q (w 0x24242c789448d77 0x974159804694fb 0xf144a74047839a 0x253e43181630796) (w 0x212064c0c908a2 0x2a5e2a28a838492 0x2122461c8c30189 0x233446c48498982)))) (q (q (q (w 0x6f43844a9f923a 0xfe61fc80c4837b 0x312135c26b0189 0x163c062458d8b1a) (w 0x15c62b880c48b1f 0x3122b9c5730189 0x130406245758aea 0x21c643880c48983)) (q (w 0x10120d5c5610355 0xfc406244058ac2 0xfd61fa80c487e3 0x3121ffc3ff0189) (w 0x158413b43fd87fa 0x162e2c580c484ef 0xfca138c2710189 0x158426143f38ac2))) (q (q (w 0x23fe2b088fe8987 0x31249cc9390189 0x2424062447588ea 0x1cc639880c49213) (w 0x31231ec63d0189 0x1a7c062485d90ba 0x1a8635080c48d3f 0x312386c5610e19)) (q (w 0x19f406242ad855a 0xcee2b0833a8cfb 0x14a213fc56104fd 0x21a406245298ac2) (w 0x1d4e3a980c490d3 0x312505ca0b0189 0x6a40624a099412 0x1d062b087408353))))))) (q (q (q (q (q (q (w 0x3124f8c9f10189 0x15841cc49ef93de 0x291652280c48733 0x31252fca5f0189) (w 0x19740624a2d945a 0x1bfe37f80c48cbb 0x312472c8e50189 0x158444848dd91ba)) (q (w 0x190e2b086429123 0x312136c26d0189 0x25ec0624a039406 0x27d64fa80c492f7) (w 0x3124c9c9930189 0x26dc062487590ea 0x2a1e54380c4936f 0x31205ac0b50189))) (q (q (w 0x2514062485190a2 0x213e2b0884e928b 0x312137c26f0189 0x158433f47658eca) (w 0x64e0c980c48cff 0x312551caff0189 0x140c06241e783ce 0x2a9658c80c48a07)) (q (w 0x247244ac8950189 0x158416c491d8ac2 0x25c62b0897085b3 0x3121f3c3e70189) (w 0x15842ca42d385a6 0x293652680c48b2b 0x31251aca350189 0x69406242c7858e)))) (q (q (q (w 0x164e2b08592834b 0x3124bec56112f9 0x15842014347868e 0x17662ec80c48807) (w 0x31228dc5610a35 0x19ac06240db81b6 0x81e10380c48cd7 0x26fa483c9070189)) (q (w 0x292406249bf8ac2 0x98613080c49493 0x312419c8330189 0x24cc062499d933a) (w 0xbc617880c49267 0x312230c4610189 0x1c84062456f8ade 0x294e52980c48e43))) (q (q (w 0x312155c2ab0189 0x6e4062496392c6 0x2ade59280c48373 0x31253eca7d0189) (w 0x158454f40c59092 0xd2420e88288ac3 0x14742db4349880a 0x29c0988150883b)) (q (w 0x1b8c0b687028263 0x21260b686ee8dc7 0x2a7e241841904fd 0x15ec3ad84a50b65) (w 0xb6c1d7832e894b 0x5c40b986b70ed2 0x16cc0ff85c2875f 0x89c23885ac8b87))))) (q (q (q (q (w 0x1bbc0b686d513c2 0x59c16d832f062a 0x1b54424877288e3 0xd1421484369093) (w 0xa0417687688853 0x2b66140876895af 0x2bb605e8ae586ee 0x2b5e0b38ad70121)) (q (w 0x59c0a2832f15b1 0x89c0834aff9092 0x20c0b38aff1603 0x2b6418583768107) (w 0x1ddc0838735010e 0x224576884902ce 0x21240b38ad70106 0x2bb6302822a95af))) (q (q (w 0x2c163bb8849017e 0x14405580270e25 0x2c1455980fd1633 0x21240b387770106) (w 0x59c580408395ae 0x59c57f809295af 0x2f45728ad70106 0x552041c84915ae)) (q (w 0xb5c1bb89e115ba 0x21240b3877705a2 0xb2403180f901e6 0x2b5e041884915b2) (w 0x212403182c915b1 0x8241874ae58106 0x22458c814a861f 0xb4416b837713c2)))) (q (q (q (w 0x2b64077884902ce 0x24a041c08315ca 0xa043b4837715da 0x20c07f8291017e) (w 0x59c3bb8ad715ca 0x14c03340839092 0x2fc05d834b0e26 0x21240b387770296)) (q (w 0x2b5e4f08ad880cf 0x2b62033c84900ce 0x24dc05e8af90616 0x165a033c84900ce) (w 0x2ad42cbc573084e 0x168434986470ca2 0x11044c380211156 0xac407d82d1091e))) (q (q (w 0x278419781550ee2 0x2ac059811f0162 0xa0438987690176 0x1e0403380510dde) (w 0xe4424878302ce 0x1ec03e8037006a 0x11c456c40678106 0x20c03e877300ce)) (q (w 0xdc56b884880cf 0xbb4197407d8106 0x59c140876901e2 0x1682176c08300fa) (w 0xf3c45584b510c2 0xb24125808f0882 0xe6446b81010562 0x1da40338783044e)))))) (q (q (q (q (q (w 0x1bbc1d787810502 0x52c176848f0ee6 0xe660b3807d1092 0x15cc36880b10d31) (w 0xecc1a584270d3e 0x1ddc164824b011e 0x11ba238c84902ce 0x11fc23881810852)) (q (w 0x59c424814b0eee 0x19c01a839903ce 0x59c3b986ef075e 0xe74140876900fa) (w 0x20c01c87771092 0xb2421b406785da 0x1ddc033806500c6 0xa043b4884902ce))) (q (q (w 0xddc197406785da 0x21240b380bd01ea 0x1fc164832e8303 0x604033815500c6) (w 0x20c03e82810ed2 0x1ada033c84902ce 0x1bc2033c06712d2 0xc9a03eca01142e)) (q (w 0x1e8c041c59f10b6 0x20a0c0cb150fbe 0x147c2db40838576 0x18cc2f385bf05fe) (w 0x72c1b3801f036a 0xa940c382a2836b 0x1fb401a8106830f 0xb4416b800a8397)))) (q (q (q (w 0x2a8c05689f48503 0x1de2164ca0b140e 0x1c4c473877b0a76 0x250431188e5112a) (w 0xb24503827107f2 0xddc0c142718eee 0x1114012808b011a 0x57c0b080c300d2)) (q (w 0x197c2ee86ef00ce 0x23941a38447096e 0x12b44f883b30776 0x9c408481250252) (w 0x28241fc806708ea 0x1a7c24787770592 0x89c472408d8ee6 0x234243812913e2))) (q (q (w 0x2361fc87770592 0x27a2092c5410ef1 0x1dea046c08d0982 0x2363b6808d0a7a) (w 0x284454881d5126d 0x582094caa5143a 0x18fc036809d1142 0x18bc45a89c9097e)) (q (w 0x1e0a04ec0cf01a6 0x12ec1d1809d0936 0x1c443ba876112de 0x8423980670ed6) (w 0xd0437f409d811a 0x15e42ce847509da 0x216421883dd128a 0x27432f86630c8e))))) (q (q (q (q (w 0x294c09487811156 0x23401087770982 0x33e1588748813b 0x14dc3be809d0249) (w 0x283204ec7730ece 0x280c1468005147e 0xd2c1fa86a1128a 0x764513838909e6)) (q (w 0x1de42608a3310ba 0x1ddc04e834d06a6 0x274204ec08d0042 0x1dd453388d70cea) (w 0x28ea094c7810ed6 0x2a4458941838492 0xac443787950f12 0x75615482a704ba))) (q (q (w 0x1f9a0ecc5cb0bdd 0x1f42138c52f089e 0xa4c2a9428d8476 0x9141218a911336) (w 0x9163f988148487 0xbb64e5863508a9 0xd4e1a084f711fd 0xd9e36b89230f6d)) (q (w 0x1f521bbc8130fd1 0x2121ccc8230a6e 0x92426843af95a2 0x113c2a743af875e) (w 0xebc1cc43bb8576 0x30c58b892e8733 0x1cf439543af80d2 0x10cc45285a28853)))) (q (q (q (w 0x13c02c814c8863 0x1660bd8972809f 0x1e12237c7f51095 0xe2a1b3c3670dae) (w 0x122a027c167009e 0x10140f344718732 0x134603a8a728917 0xd2a28fc5a9101d)) (q (w 0x17d40f183f10076 0xe6442f8a4d038a 0xd2c4e7833a8077 0x78c05f8147038a) (w 0x217c01d8037020e 0x10ec557855f0a46 0xcbc18a80030626 0xe640be82d704a6))) (q (q (w 0x1a9420f81068077 0x2cb41cc885f0696 0xec27a84ff03c2 0xb5c129831104e6) (w 0xee0be83130346 0x51e1cc825715a9 0x9340308acf0295 0x51c07780f10502)) (q (w 0x5f428f803b08e2 0xc4c00180e301c2 0x25e438f403b8732 0x18618a803b01b2) (w 0x38c013875d0fd9 0x3c40be831300c2 0x11ba013c2570732 0x1862cf85a30af6)))))))) (q (q (q (q (q (q (q (w 0x9fa070c39903b9 0x268a0a3c3450722 0xd2a0e2c52304ae 0xe6442f41dd8732) (w 0x78e1cc893483c3 0x2422126c39912a9 0xe6400642538732 0x2e1cc800a801b)) (q (w 0x1c32003c399000d 0xe64311427f8732 0x107e1cc87348697 0x19c21cec3990739) (w 0xe64434443b8732 0x13fe1cc88ce88df 0x27ba29dc39913f5 0xe6449d45bf8732))) (q (q (w 0x179e1cc89f48b97 0x17ea2f7c399132d 0xe6449f45f58732 0x188e1cc88948bf7) (w 0x2b72302c3990c09 0xe641f346338732 0x10561cc841487cf 0x80a31ac3991565)) (q (w 0xe6421b42038732 0x19c61cc8828886f 0x1a02352c3990fd9 0xe644df46818732) (w 0x9861cc82608d6f 0x154a368c3991065 0xe6435345538732 0x1b5e1cc89628d4f)))) (q (q (q (w 0x29f2155c3990555 0xe640dc470d8732 0x1cd61cc8a528373 0x72a3bbc399124d) (w 0xe6414041cb8732 0xb261cc82c88503 0x28b2121c3990485 0x32c47a4287850e)) (q (w 0x3a450980ea8197 0x150c54743998746 0x1ee22a1c0850ce6 0x14f43dc47d58a8a) (w 0xe7408f814e8fdb 0x12540f2840c8fe7 0x7743de82fb10d6 0xc5413682c90f42))) (q (q (w 0x1e1c19a84c10c7a 0xc543d0440d8632 0x1d2402387569027 0x172418a87a105f6) (w 0x9742b5868b0c42 0xcd43e08337081a 0xc643c38217053a 0x1f2c3f687c50f7e)) (q (w 0x1f060b98812881b 0x1e1c19a83371229 0x23ec4a687c8866b 0x24e43e587a10c0a) (w 0x1ef419a84c1062a 0x42418c8787121a 0x1794342896d0492 0xcc432786490c42))))) (q (q (q (q (w 0x1f0420687bb01aa 0xcc63f687c50f7e 0xcc619887d50e99 0x23740ee84270dad) (w 0xcd6260863d0712 0x1ee2198c3310de9 0xcc619887c30a82 0x1ee419885370f8d)) (q (w 0x130418c82c88663 0xab639a82ac866f 0x226a206c48f0969 0xbe4573463d9452) (w 0xe44126848685f3 0xcc418d876a8c93 0x582198c7d50e9a 0x58236bc06d022e))) (q (q (w 0x15fc3d946f590ae 0x7722bfc5a30b42 0x13cc274474d8b22 0xd74131898d049a) (w 0x5c440b424d9312 0x1e1e1a181dc8ed7 0x12ae255841b0b95 0x9e23d0c94702bd)) (q (w 0x8fc1548a010082 0xcc42f2860912da 0x13e627c8a3484f3 0x18e4195890b0d71) (w 0x18e656d86690c42 0xcc424984910b0d 0x161e260865c8923 0x286a3b5c76b0e15)))) (q (q (q (w 0x1f3a3dcc1dd04c2 0x28c42a288cd1116 0x1eec0b383b08f77 0x11bc291867d070e) (w 0x16940d4446f810a 0x8c1ee83f908de 0x217451984450382 0x2384483844704c2)) (q (w 0xc131835d0052 0x267412940038982 0x8e260800907fa 0x9843dc83f10881) (w 0x21429185a8888b 0x64402d81f10cfa 0x111443580030046 0x264c005405b8982))) (q (q (w 0x13e2237c4c11322 0x1304488800b03ae 0x155c23b878c83af 0x13e429c895889f3) (w 0x23ac1c58367135a 0x16342b8828b052a 0x10e41ee81d705a6 0xed42378a0d1406)) (q (w 0x176428a80850a46 0xe540f881ef03e6 0xc004890f009a 0x1304222886b03ca) (w 0x6840fa404d80b6 0x28d4135822f0386 0x19ac137856f09aa 0x16c026819107fa)))))) (q (q (q (q (q (w 0x1304222886b0006 0x179c2358a06809b 0x1114435804d12f6 0xe92026c4c10006) (w 0x2b6c1b484490b0a 0x1774457865f0972 0x16e19884950bbe 0x1d041a083ef1365)) (q (w 0x75e2bc85708343 0x1b143f541ef84b2 0x9be22784ba83eb 0xa2e25d84b3116d) (w 0xb4e15288a702bd 0x28ca1b4ca191159 0xe001802d06ba 0x177432f8adb1089))) (q (q (w 0xd7642a87b0805b 0x1b9438282af1089 0xfc40842af8f32 0x1c144108737108a) (w 0x47c3cc825d0dca 0x49e3be8331024e 0x1b94382816d1021 0x20c45248a54872b)) (q (w 0x29cc18d8126874b 0x5c446c4127874a 0x11944218811057e 0x20421d2c48f088e) (w 0x20c221cc70502e2 0x109c0ee83a50c46 0x1c1436485730af2 0x25042f380d7015a)))) (q (q (q (w 0x11161ff8127090e 0x12dc38284b30fb5 0x49c243848f15be 0x1df422287ef07fe) (w 0x8fc1e287da88d7 0xb7c2d5446f8e0a 0x28840fe87b105b6 0x123c41087370dca)) (q (w 0xcc421d88110f32 0xb6c3a487b083fb 0xe408382df8562 0xe7405d817b108a) (w 0x121c2ee861903fa 0x49c4a0843b0f32 0x188416f41fd87fe 0x19a44228039020e))) (q (q (w 0x12e41ce80bb02f6 0x7f44b6846f1442 0x1c1421d8799091e 0x121c22287ef1022) (w 0x11ac1ff81271282 0x22c20fec77d1022 0x2ec0b987b10072 0xe7436488110876)) (q (w 0x59c38283950872 0x49c243894103fa 0x1a5c2b941fd87fe 0x5fc2048107015a) (w 0x18ca16fc0390176 0x3cc2968aab00c6 0x3ce0bf82d105ae 0x2142235c4230ae5))))) (q (q (q (q (w 0xc2c1978475048e 0x3cc21b80ad08d6 0x5fc05d803905be 0x168c26e81b481e7) (w 0x22bc42c80cb086a 0x16042c186090c8e 0x197c33086630966 0xafc3b087f10cd2)) (q (w 0x123c41087370872 0x32e198870501aa 0x211406580f30d91 0x121c4a084a7073a) (w 0x210c3cc83ff024e 0x111457788110fde 0x254c43287608197 0x204406586e5072a))) (q (q (w 0xffc0938487091e 0x1c1406a88430f32 0x2112065c4450fde 0x1ec40b9837705f6) (w 0x123c38288110196 0x1e641ff8127090e 0x32e42184450fde 0x32a079cab70ec9)) (q (w 0x32e079877d03fa 0x21c426a831910a1 0x241ff80cb000a 0x3ce33b84ee8197) (w 0xc020bfc31b14e5 0x6d638286e5072a 0x210a0fec31914e5 0x5bc59b42df9122)))) (q (q (q (w 0x172a0b7c2b9018e 0xfdc0ee439581ae 0xfde1ce8487028e 0x2954065812706a6) (w 0x223c17c43539062 0xd4c3724437957a 0x2bbc18a87b1086e 0x1e6412e8811088e)) (q (w 0x1fbc06a80cb03fa 0xa2a1a9c5a9010a 0x218c0b98163078a 0x2a0421a428b81aa) (w 0x2aaa21bc3c3078a 0x1ec221cc2d705a2 0x1f6c1a9828b062a 0x21440887ef0e0a))) (q (q (w 0x1034243428b8b52 0x10cc21a83dd0786 0xa2c0bf877c86a7 0x119416f83a48517) (w 0xabc1ce8357087e 0xe5406e86c90efa 0x20c424389410a76 0x49c004828b07f6)) (q (w 0x32e38281fd0196 0x3763f48853047d 0x49e18d86910109 0x20040fec4951089) (w 0x14840cb805a8517 0x18a4284867b0d1a 0x21144ab839f050a 0x12dc13d844d0892))))))) (q (q (q (q (q (q (w 0x2314457865f0516 0x20844b685df0bba 0x1fbc06a88111002 0x1ec202dc3310b32) (w 0x32c02d81730a3e 0x1c14093877d1022 0x2bc056846a80b7 0x2ec01b8af7020e)) (q (w 0x1c3a0cbc1a302fa 0x2ac57b81011202 0x9ac14d858f147a 0x2ec0cb86a71556) (w 0x2bbc31586e502fa 0x32c400881100b6 0x1c143f781270efa 0x2bbc31586e5158e))) (q (q (w 0x32c400881100b6 0x1c143f781270efa 0x2b6c13e849084d7 0x216432f85a1096e) (w 0x236c2f085dd06ca 0x3544b688a31286 0x2c40598596850b 0x1a9c03181550296)) (q (w 0x9ac16b82d10872 0x18ac37280bb02fa 0x2004408805b15de 0x1fbc093877d0196) (w 0x5cc142426b8e0a 0x1df441087b1110e 0xafc142428b9086 0xa2c13586c902e2)))) (q (q (q (w 0x1fbc02d884315de 0x1c1406588011042 0x16e093877d1022 0x2b6c13e836b0921) (w 0x197c2d085a3096e 0xb4c2f085dd10b2 0x2042135c15f1286 0x7f6065880103fa)) (q (w 0x1c1440083c10fb5 0x7f60fe80cb1022 0x19406581e7014d 0xff406b844103c2) (w 0x1b940b886c900b6 0x59c408870502da 0x10e40cb428583fa 0x1b94142830d0d4e))) (q (q (w 0x5c40b687b10d92 0x204438281fd02e6 0x7f606b8440832f 0xfac462839f08f1) (w 0x57c329827b0bbe 0x5c422c845d092a 0x30c06b86c9108a 0x208404a84470882)) (q (w 0x10bc40887051002 0x256065805b07fa 0x5c4063802d02bd 0x1b2423481fc805b) (w 0xff40cb8095005a 0x2004093877d00b6 0xb640887050196 0xe3202dc3310895))))) (q (q (q (q (w 0xcc425f40958662 0x49e198833c8197 0x22d20cbc3310c51 0xcc4317427b8662) (w 0xa2e19885b8850b 0x44a157c3310931 0xcc44e441138662 0xcf6198891e85bf)) (q (w 0x29a21c6c33114cd 0xcc401f43958662 0xe9619885e8807f 0x17b213ac33104e9) (w 0xcc424e43eb8662 0x6198800087fb 0x102a04fc331013d 0xcc432a440b8662))) (q (q (w 0x10e61988982881b 0x1292222c33114b1 0xcc41cc444b8662 0xe6657a87b08663) (w 0x209222cc79b0959 0x2401d41338266 0x11762458a368077 0x322086c16d0219)) (q (w 0xb3c54840c982e2 0x11be12f82a888d7 0x121a23cc06d0195 0xa2c13d448b87f2) (w 0xa942be825f0923 0x131c01d87b684bf 0x2c0a24cc70b02e6 0x205c0b987b7038a)))) (q (q (q (w 0x12763f08b0d0e16 0x2a40ee83591125 0xd5444940a9817e 0x102407f81dd004a) (w 0x131c22184410152 0x1b3c24e81e102ce 0x48c2fa40a98ed6 0xe9e1d38328893b)) (q (w 0x32c09b80df1445 0x9742a086d70792 0x57c0668161002e 0x200439b81f90fb6) (w 0xacc3f4860f0d0e 0x171c3058619064e 0x1e641d389190c26 0xadc159824114de))) (q (q (w 0x18640b08327043a 0xe9c309860b0b8e 0x1e6439b88211232 0x1bb425b401794de) (w 0x187c32386650866 0x124c20540df8c32 0x12dc25d836d0026 0x174c33280eb01d2)) (q (w 0xa9416980410c0e 0x10606381710e9e 0x12ec00981170661 0x3ac0af8879096e) (w 0x5c42e985c70cca 0x158c4ad4013818e 0x49c13281170926 0x17342e785fd0516)))))) (q (q (q (q (q (w 0x5404d84170172 0x5c407580e906e2 0x97c04f401584fa 0x45c00c849306d6) (w 0x57c43c84b70976 0x17442ea85dd0cd2 0x168c153827d002a 0x4c34d86070c2a)) (q (w 0x117c0b880c70082 0x562a2880e8027 0xce407283150c49 0x87c042404182e2) (w 0xf8c496409b85ca 0x27e25e84c1155a 0x227a05cc4c11405 0xf2c4e640e580ee))) (q (q (w 0x130425e80d5013e 0xd241798266813f 0x110c21f892901e2 0x97404f802108c6) (w 0x5e40b987850f6e 0x6dc03380890082 0x130413b84bd0c0a 0x149428e831b0632)) (q (w 0x1564286849d160e 0xf640f8823309c2 0x3940b3805f011e 0x14dc1cc824902ee) (w 0x27e2a88545010a 0x296c12e82fb1301 0x27c37986f10e16 0x143424e805d0212)))) (q (q (q (w 0x130427085590a3a 0xc6c03382330632 0x17c04783d903e2 0x924072816702ee) (w 0x14dc1cc8545010a 0x28e4272405d8aa2 0x23c02e8a6b059a 0x3940b3817700be)) (q (w 0x21429b83990492 0x75202ec5510a8a 0x30c24c85b711fa 0x147424784ab05e6) (w 0x243c16680590296 0x138c231826d14d6 0x181405f805d06be 0x19c0d683d707b2))) (q (q (w 0x17c18d8233011e 0x5e40b3873d03e2 0x39418c81770082 0x21429b83990492) (w 0x1bc202ec5510a8a 0x10d4150815b05d6 0x18dc323807d079a 0x1a7434986090b92)) (q (w 0x121c2d183870212 0xb3428a82b1148a 0x2a9c10a844f000e 0x13b427a855501fa) (w 0x1e941a6802f0402 0x23842758a1d09ce 0xf3c4de80350632 0x59c5938605017e))))) (q (q (q (q (w 0x7940bb804102f2 0x19c07281bf0466 0xe64124805d0636 0x15442a280850a6e) (w 0xf741588430805f 0xe7454f848306f2 0x10c412e886e80fb 0x1f458383e30532)) (q (w 0xcc3d280c3089e 0x137c100800703c6 0x156452784ed09ea 0x12f426085130a1e) (w 0x8cc18d8067005e 0x6fc4de8b2d07b2 0xc6402e8035164e 0x2141cc824901ca))) (q (q (w 0x59c2a885450a6e 0xbe0bb804102f2 0xce38581730f6d 0x17616e843b020d) (w 0x23c593805f0e79 0x3940bb8af302ce 0x25c2c8855280fb 0x181403e40979336)) (q (w 0x27e0f88a8480fb 0xbec08c83c10f45 0x3a606382d281cb 0x2334426854115c1) (w 0x125458188cc81d7 0xafc07440f19072 0x56e5888668826f 0x1fa209bc25d026d)))) (q (q (q (w 0x11120bbc91910fa 0x199436b896f04ea 0x12543a1882b0b8e 0xf8422d849082f3) (w 0x12dc25c839f008a 0x19940b089a1021e 0x11624b85c71356 0x9ec1e2827502c5)) (q (w 0x171c33289f30972 0xcac3d9859e821f 0x43e087861f0d36 0x1e120dbc5eb04f5) (w 0x20420dfc7a70232 0xd414841e38a6e 0x14f4585425f81b2 0x1f6124807c84cb))) (q (q (w 0x1ad2133c31515c5 0x2b1c561426d8082 0xc543aa4275865e 0x27fa136c26d04fb) (w 0x10f4519428b8076 0x17fa150c04d0533 0xec0cd42bf8982 0x13440cd42dd81b2)) (q (w 0x24c1d584ff0cfe 0x7840328b2d0112 0x15c20cdc03708ce 0x18140cd8423156e) (w 0x3040a2883b08d2 0x3f409e8105017e 0x23bc489827305ba 0x944269803705ae))))))))) (q (q (q (q (q (q (q (q (w 0x59c189826d0346 0x19443b812e8183 0x22404882810d4a 0x2fc07a80ef0eba) (w 0x1d12097c32f0096 0xcbc0a882d100c6 0xc2c1868744827b 0x14406b80a88337)) (q (w 0x29c09740a99082 0xb443a280a900c6 0x3040cd832f027a 0x4ba054c16704da) (w 0x54409880a700a2 0xb44393813d80c6 0x4f20d1cac9065e 0x9d4168880b061a))) (q (q (w 0x9b405481a3092a 0x2a624780c102ce 0x6740aa80f90055 0x77c29a413d80c6) (w 0x2fc07a80930c0a 0x2c8c1d741a382aa 0x4ec0f080ff0186 0xb240d1806500f6)) (q (w 0x133c35285110ce2 0xb6c1588313027a 0x48c08f832f05a2 0x1ce40f0848080f7) (w 0x18c400780271112 0xc5404285390a7e 0xb4426786a50bde 0x4ee091811f04da)))) (q (q (q (w 0x1ec09d85f10339 0xc4c033811f0246 0xcbc054848f0182 0x1e203dc26d02ce) (w 0x110c1b98091062a 0x3d407786a503ba 0x18c02f80bf01f2 0x1ec0a88ad300ca)) (q (w 0x123c0b3826d065e 0x15240fd85c080f7 0x16cc15a82bd0a16 0x1a8c17285a10b3a) (w 0x1a2c35785c90d26 0x9743c986430b76 0x3be1ee85950bc6 0x11a420383bd1541))) (q (q (w 0x139c40d413b862a 0x16742b384ed09b2 0x1a1c09d87930c86 0x42448c860f10b2) (w 0x12bc19680ef090e 0x127c164825d030a 0x144400386711016 0x11c4353819b099e)) (q (w 0x1ec179830b061a 0xc4c033848f0152 0x26a03dc0c104da 0x18242e482a9062a) (w 0x1d6c48186ad02ae 0xc4c033825d0137 0x1a3c2a981a08153 0x2142f1853f001e))))) (q (q (q (q (w 0x3be003831505b6 0x974077809b0f25 0x66c26785110592 0xc3413484710d4e) (w 0x19c13682f30616 0x26e03d80c10626 0x30418a8ac50109 0x59c04d832f05a2)) (q (w 0xe7409e40ef84da 0x67401a83430eba 0x3d443b80928277 0x48c0a8814b073a) (w 0x3bc031813b0076 0x59c04d832f04da 0x1fcc2338a4a81df 0x26c07780d70176))) (q (q (w 0x110204dc16704da 0x2be431980b301f6 0x2ec00680630262 0x1172077c00901ae) (w 0x4c602584410836 0x78407d841f13c5 0x133a098c04b0262 0x4bc32e88411526)) (q (w 0x3e4220840508ba 0x1a6416d8131017e 0xc4c19782d101de 0x6741338aaa81f3) (w 0x3e406c803b004e 0x9b419782d101de 0x9e04d80c102ce 0x59418a82230109)))) (q (q (q (w 0x97430988c10b8e 0x1c7a077c1191232 0x177c042816500e6 0x30c0778875062a) (w 0x3be2888119000e 0x1a8c48c81d70d7d 0x2bc432c86510b92 0x3e62888119099e)) (q (w 0x108c3c980a90ae9 0x3e41ee844108d2 0x133c288880b01de 0x1a9c564891b0336) (w 0xc2c186826908e2 0x1ec04d802705e6 0x304136831300ce 0x3644ba40278622))) (q (q (w 0xa6c2c981e680f7 0x1fcc053814b0162 0x40401c807f08d2 0x1fe05e80d71226) (w 0x79c13b85930535 0x52c0aa84690246 0x67c01d805f0202 0xb4405e807b00fe)) (q (w 0x9b41888ae90626 0x9c123808502ce 0x9c123808515d6 0x1ee0b6827c804f) (w 0x9c03d83150235 0x1ee18a8338804f 0x16f42b34027804e 0xd5c0ee407f835e)))))) (q (q (q (q (q (w 0x2441db80888137 0x154403b89788123 0xe2c0f080650116 0x9c312803502ce) (w 0x1c1ac868280ef 0x2a6032806303ba 0x2fc054802b0115 0x1dc12f80ff020a)) (q (w 0x18941c580d9006a 0x203203bc02702ce 0xd431240a98e02 0x146458540c1804e) (w 0xed41d8853301df 0x97c08281db0406 0xac1a181dd0122 0x3fc05f860506ba))) (q (q (w 0xe2c31280c101b2 0xae0b3802700ee 0x1544048c53706b9 0xac23186050183) (w 0xae01380770c4a 0x1de1fd811f0909 0x10a207cc53306b9 0xe2c01580771486)) (q (w 0x18141c24077804e 0x249440884f306ae 0x154431280390a6e 0x1f404240ff804e) (w 0x3fc29b85450732 0x78425380270aa2 0x1dc312839d0952 0x102203ec0270716)))) (q (q (q (w 0x35c05d839d03c2 0x189403b84a900fa 0x205a03bc0270716 0x2f418740338066) (w 0x1f602f805902a2 0xe4045860501f1 0xe4c54e8b0b03ba 0x59c02f839700aa)) (q (w 0x156013838b0c4a 0x12a41ce80390eed 0x53c144812c81f3 0x2ec1fd80b701f2) (w 0xac0b380550852 0x156013838b0c4a 0x154091811f0851 0xac013838b00ee))) (q (q (w 0x1060208a3080ab 0xecc1db8b2f0809 0xc6c4bc4077868a 0x9c07cc551016f) (w 0x46e29e855081ff 0x189423186050121 0x1d6a091c0270aa2 0x172435186bb0d96)) (q (w 0x15ec2b4868b0d5e 0x110402683dd04ba 0x183435d412f85f6 0x25dc01786030dfa) (w 0x10f405c82bb04ba 0x189409780c301ae 0x19c02a8a2f0d62 0x25a097c0270066))))) (q (q (q (q (w 0xed40ee83db0a4a 0x1adc05f80588263 0x3b4383413b8c0a 0x18b402c807d00a6) (w 0xfcc09d83db0766 0x17c3128167059a 0x10f421480b90716 0x4bc100813101ae)) (q (w 0xd8402a80ff0246 0x18941c583730056 0x2cc2024131804e 0x25c41ed834500ee) (w 0x8040988441009a 0xe2c3128167025e 0x48c1b9802b06c2 0x994013805501fe))) (q (q (w 0x24203bc0270aa2 0xbcc45f40ff804e 0x25c402581ad1166 0x19c1f8841b0466) (w 0x105408c86050492 0x10fc37e88110636 0xbc0f880750886 0x15140548b0b010a)) (q (w 0x59c29b85410a7a 0x15451786b10c4a 0x17c09180770aa2 0x9c1c5802b0852) (w 0x4c61f8843e825f 0x48c09780d70885 0x1de013862500ee 0x1dc2a886051571)))) (q (q (q (w 0x9c3d64123804e 0x4ee01789f6825f 0x18943d4812f06aa 0x1de03b8123004e) (w 0x1544054c5410151 0x2482097c0270247 0x210403e413d81ae 0x2a6a03ec0930116)) (q (w 0xd5422081dd0166 0x1f20a8c0d70176 0x14f4077407d80be 0x52c147800d040a) (w 0x110408080370166 0x2ec06b8167105a 0x176a006c0270aa2 0x154429b835d0492))) (q (q (w 0x34059c979004e 0x1941dc83ad0aa2 0x361aa802703ba 0x992077c4670811) (w 0x2c2a0a5c5511492 0x9c29e80ff0a46 0x616013855102af 0x9242ad89b90065)) (q (w 0x246430780ff10b2 0x1514042831b00ce 0x8042a8814b030a 0x11a408482f30d62) (w 0x5440a68155088e 0x3bc0ee800d00ca 0x35c03b802702ce 0xe2c05d812f06aa))))))) (q (q (q (q (q (q (w 0x1adc0f1400d804e 0x21418d806681df 0x804481854504ba 0x28bc0b9811901de) (w 0x1ac417d848f0aa2 0x1540f3833b0066 0x232a077c027025e 0x3407786fd005e)) (q (w 0x1ea2077c027025e 0x9c00680ef0276 0x3b422040ef825e 0x3fe05f840500fa) (w 0x5344208a97011d 0x1dc02a816701fe 0x34214805f0aa2 0x3bc013838b0056))) (q (q (w 0x1f6076807c81ff 0x9c2a880ff0121 0x3b621681308123 0xefc109853f1505) (w 0xa3c08080ed03ba 0x824585800b052e 0x23c4db80370072 0x12c42080570116)) (q (w 0x1dc0b3814d009e 0x10a402f812f00aa 0x9c1c5802b001a 0x1f202bc09101de) (w 0x10a402a807702ce 0x15c077802b001a 0x41203ec0270716 0x24601b809303b6)))) (q (q (q (w 0xc3c1088a0f011d 0xd5c0ee80910016 0x1dc0b3807d0886 0x34214805f025e) (w 0x2fc05e80ef0056 0x1f6013838b00ae 0x2c0ee820d0375 0x22c04780370072)) (q (w 0x2fc03e88471082 0x17c0778057017a 0x9c0b3838b0852 0x3403b80550056) (w 0x1d44bc855080ab 0x9c015800d0852 0x17c02783be80af 0x3dc0ab80b30716))) (q (q (w 0x17c02b808b0aa2 0x119c1c5842903ba 0x59c006805508c6 0x189403b802b004e) (w 0xc644bc400d804e 0x3600680270aa2 0x1c0a013c5450aa1 0x18d2015c6c702e2)) (q (w 0x13e05d8af70156 0x3f405f8605106d 0x224049804f1532 0x94401b800d0626) (w 0xc34185881f05ae 0x762027c1671616 0x121c2b987ff1562 0xdec0ee841900ab))))) (q (q (q (q (w 0x1e9448d8a990286 0xbcc189877b001a 0x94441f83090f2e 0x2c2c186830b103e) (w 0x2b4057805480af 0x17441e842300ae 0x4fc032810701fa 0xdc0278149028a)) (q (w 0x1e5c41f881f05ae 0xbcc184830b061a 0x1dec00687a502ce 0x238a027cb0b0626) (w 0x156197824704ae 0x59c031881f05a2 0x15e585804f09a6 0x59c1978257106d))) (q (q (w 0x50202ecb0b009e 0x3a03bc41f01f6 0x14604787dd00a2 0x1a6406a89770ae5) (w 0x1dec09087030f2e 0x2ca43ae407d8562 0x15e403e800f006a 0x198c30488590b42)) (q (w 0x1441e784b50cd2 0x554247847f00ee 0x15c189816715f2 0xb6c41e844f0562) (w 0x207c125800d0f4a 0x13c269805d05a2 0x181452a400f9616 0x3c05f80f50126)))) (q (q (q (w 0x174168881f0496 0x2c2c02784d302ce 0x23dc2cb400f80ae 0x1dec15882db05a2) (w 0x42423f848f0626 0x1ffc06a805515f2 0x1e5c08f80b10e06 0x2ec08e80a715f2)) (q (w 0x59c0278057001e 0xc4c3bd800d0f4a 0x3e371802b1616 0x12ea015cab10781) (w 0xe54206843506ca 0x64154404f893e 0x3542ee8601047e 0x14612e82a88033))) (q (q (w 0x1bca02ac54103e9 0x1c2a02bc7a900d6 0x21644ed405d8d2a 0x254408c85e104d6) (w 0x12cc48b816280d7 0x29ec469407790c6 0xf744b5407d810a 0x1cc4210838e8113)) (q (w 0x22e03181a712ce 0x26942a985371555 0x11e1908046811f 0x1dc3c2409192ee) (w 0x24e06a878b0f12 0x29e259843704dd 0xe9c30c801905bd 0xbec12e823d0eae)))))) (q (q (q (q (q (w 0x172404887568033 0x2c2a048c6210c12 0x35402840ab8236 0x2b606a8aca80a3) (w 0x2c617d86dd0bbd 0x12ec1b2801f0141 0x199421a8501054e 0x141424f81150c02)) (q (w 0xddc33386190c3e 0x7e15d82fb11f6 0xe7425c83cf06c5 0x1c7400f40b3891e) (w 0x2c3c06a80770fa6 0x9c44fb87e7132a 0xe454a40b5816a 0x5ec247839d0972))) (q (q (w 0x35404e876c81db 0x7e227801e813b 0x1352077c44f129d 0xa0c0c340f587ba) (w 0x212c17d891881ef 0xf0207dc7b50f02 0x14ba07ec815048a 0x115c087402b8056)) (q (w 0xc0c182811708b6 0x12543ac83c111b2 0x1d9c437879f0af6 0x1e4438a87850f3a) (w 0x3fe2a384d70f1e 0xcac50b81c901ed 0xbd40bc861f0c0e 0xaec0bb82d305ee)))) (q (q (q (w 0x1d0c415878304ba 0x4642a283c1092a 0x41617d817681ef 0x46407b88170ee6) (w 0x43e24a83c081ef 0x3dc08bc7a90f6e 0x2dc07f811901fa 0xf1c45e40ff89ae)) (q (w 0x3542cd847b0792 0xf8c08c831b00ce 0x343d286b10402 0x3fe2a2808501fe) (w 0x24e3c780930df1 0x1d402c805f0829 0x13400180d70326 0x4c35c809303ce))) (q (q (w 0xf040868109135a 0x1d9c437879f092a 0x1e4438a879d0f2e 0x22a4042853d0f1e) (w 0x1e0a009c54501fe 0x140a02cc773021e 0x1fd40d6804d0532 0x130413586e1088e)) (q (w 0x1be202fc82b102e 0x1d606180d5009a 0x46403a89f900bd 0x14f4015405f8576) (w 0xac02f81168057 0x4c08c80fd00b2 0x4e2a280ff1152 0x275433880af0521))))) (q (q (q (q (w 0x56401c82530802 0x28fc1a08a5f09e6 0x2bc071402b8982 0x27940838101006a) (w 0xf9c38680bd050e 0x28fc01586ff09ea 0x59c3128b0b0982 0x4c18d838b001a)) (q (w 0x1514042853d01fe 0xb7c1ca844a8027 0xdbc20788af0266 0x1d6430d80d102ee) (w 0x2cdc17d808310ce 0xaec403857b11f6 0x1fe4392831b0ee2 0x2e2015c8050f1a))) (q (q (w 0xc01181ad0532 0x180437c82a7009a 0xaec03a8619003e 0xc6c17d87710fd2) (w 0x28bc01587f7100e 0x1e343d38b1b100a 0x21400987250ff2 0x23ec3f040138a8a)) (q (w 0x1e8c3c487df0eda 0x8e22780ac803f 0xbec18d81770ed9 0x83c3ef87e100fa) (w 0x22a2015c7a30f12 0x4c01540598942 0x1e8c02c87e08057 0x1f643738a6080b3)))) (q (q (q (w 0x7c4fc861b00ea 0xbec02c876d162a 0x1e8c3c4820f0fc2 0x4c3e7802b0026) (w 0x22a2009c0130aa2 0x3dc46a402b94f6 0x1f8202cc01309ae 0x1643ef876d020a)) (q (w 0x4c015873b0232 0xd72015c0131072 0x154202cc02b0026 0x22e402c802b0a6e) (w 0x6b4150402b8026 0x2e403586e115de 0x1df44438a5500ea 0x1e643ed8811016e))) (q (q (w 0x29bc01688431002 0x22a2016c02b0026 0x14dc01640598a72 0x10f40d68a3280bf) (w 0x1d402685030dc2 0x1be42238a55156e 0x1db458a83bb0a9e 0x17c10787df0fa2)) (q (w 0x4c015802d00b2 0x1542015c0131172 0xac009817303c6 0xac00988b88057) (w 0x123c20e85188027 0x1e402989cf072e 0xf4424f84b88057 0x1c8c54e8604805b)))))))) (q (q (q (q (q (q (w 0x3b2029c17b00c6 0xac4e786ab0cca 0x782015c0790092 0xe408085f50722) (w 0x2dc3c44049817a 0x19b400d809480bf 0x1594171818d044a 0x44424383dd0ad2)) (q (w 0x5844408109022a 0x1abc2fc85dd0a0e 0x28a035c3290c32 0x19140278079831a) (w 0xba40ae82df0cde 0x126c035806f0442 0x22bc33285b5091e 0x187c30586470d5e))) (q (q (w 0x11cc19486190c36 0x2cd2035c2fb0a0e 0x18642d985b513a6 0x1be2ef85dd115e) (w 0x14c4d280490589 0x44069802b0df2 0x1af404a80e702f6 0x1d244ef89dd0562)) (q (w 0x1c743e9808513a6 0x46061823505f6 0x16cc2da825b1669 0x186c30588af05ca) (w 0x44450f80110c32 0x5840b18109022a 0x8dc10e821900de 0x1f8417d806b0472)))) (q (q (q (w 0x1c743ef87d1123a 0xc6c04285450fa6 0x4c28384d700be 0xe3433a40118a8e) (w 0x2542fb402b89de 0x17e068804983d2 0x17cc0cc88f9030d 0xe744e7871280d7)) (q (w 0x98c220835707f6 0x22bc225406f8886 0x28e30d840f06de 0x9ec336863f00f1) (w 0xb44b78457032e 0x1abc42c86650b42 0x186430e861f085e 0x11cc26b832b0126))) (q (q (w 0x1e3c3c487910026 0x2c9a056c79d0af6 0xfec1f787170c0a 0x5ec000803d0a76) (w 0x1c542398367060e 0xaa000c1090f3e 0x1d64041845b039e 0x12e2015c57b12c2)) (q (w 0xf14065803d872a 0x1ae4000816100da 0x33406880c712de 0x1cb42f086630186) (w 0x73c0e4859f10b2 0x1e442a380850482 0xc1418182350e2a 0x24c01585450f3e))))) (q (q (q (q (w 0x1e3c3cf857b015a 0x1e243ce876710de 0x4c28384d70f22 0xf32000c0110a8e) (w 0xe3403883d306a2 0x15ac0c6866d012a 0x121c24483dd070e 0xcf2056c507091e)) (q (w 0x12e420881fb07a6 0x2b445d85b5091a 0x22bc33282e5005a 0x44430586370d5e) (w 0x186c30f8109022a 0x141c3ab83a70c32 0x16da06bc2fb04ba 0x1a1c35181ff015a))) (q (q (w 0x183c30582410c76 0x73402382b30c22 0x42417d825d0a0e 0x17a023c111022a) (w 0x11c43f8b3703f2 0x97428381150222 0x6341f4404781ae 0x12e433786450936)) (q (w 0x1c41e280cd0196 0x5840af896d00da 0x183c2e386650d0e 0x11cc02380fb0c26) (w 0x212c39f88270a0e 0x1f7c2a2878104ba 0x19b43208078808f 0x4a41c68127089e)))) (q (q (q (w 0x1d6c016896f0936 0x1abc45788590cca 0x186430d861d0c3e 0xf202fc57b0eea) (w 0xf603883c505be 0x1be445581290ec1 0xf40b180c300de 0xba44b7810b0daa)) (q (w 0x17942e4866510b2 0x16cc35686ab0d52 0x73412081ff03f2 0x17c4e987570e92) (w 0x89c3c182fb0af6 0x11cc26b87750e22 0x19242fa405f8a0e 0x4d428d406f939e))) (q (q (w 0xe7403781090dea 0x30c37c86e906d2 0x25dc4d782f9035a 0x1864300860b10e6) (w 0x1e615d825d0656 0x12e43a2848f0edd 0x5ec03483c500a6 0xd5c1ce806e80a7)) (q (w 0x14c4a480c30886 0x15fc03084470ff6 0x1804332869312de 0x73c0e48a170c0e) (w 0xbdc17a8241038e 0x9742a384d705e6 0x42441587430576 0x1aa029c10b0dd2)))))) (q (q (q (q (q (w 0x6c0e481f9012a 0x182c439897705ca 0x14c3f486190c02 0x141c26b81150222) (w 0x20ac3a182bb04ba 0x146c03680488037 0x180c2e3860d02c2 0x9040e48a170c0e)) (q (w 0xbdc17a80cd01a2 0x1e400d817705a6 0x151c28387431056 0xaec12e80850492) (w 0x132406583948037 0x4440c480d108b6 0x25840418759022a 0x15ec082887f166e))) (q (q (w 0xaec00d804985f6 0x11c2a2805f04ba 0x4c2a380110002 0x127c050401b89ae) (w 0x45406885bb08b6 0x2cdc35789610eb2 0x186412e82fb020a 0x1db458a891d0fc2)) (q (w 0x6c3e9871d003e 0x42a384d7008e 0x28a00dc0130022 0x258404187590216) (w 0xbec2bd810511f6 0x205440b87731166 0x44000801b1012 0x1cec000c01308e6)))) (q (q (q (w 0x35c17d802a8023 0x20843be8887108a 0x5fc29b88d50e6e 0x44000801309ae) (w 0x186c2a489c48037 0x21418d801f0302 0x24743f085a905f6 0x44000801b0fb6)) (q (w 0x1d9a000c0011446 0x4c19a80b70126 0x94a008cb130002 0xfac49c80d30112) (w 0x25b200dc4c10212 0x187c2ee8665007a 0xd3c3ab88810c32 0xabc2e1404785f6))) (q (q (w 0xb40e682b3081a 0x22bc30c865f064e 0x14e22485df0bba 0x17e322864707d9) (w 0x44401e82df0cbe 0x58c4b680710796 0xbec023894f00a6 0x209c39f87811096)) (q (w 0x2740778047869e 0x11cc19a86f9016e 0x5fc00880010026 0x3bc239804680a7) (w 0x14c16486f9013a 0x4400084c10026 0x44416f805e808f 0x199c30c80710796))))) (q (q (q (w 0x22cc04e88fb01ba 0x1514042831b0ee6 0xcd440b86f905f6 0x44000801308e6) (w 0x78c02388150e52 0x4244fe4011808e 0x2204194822101be 0x275c00d87a0808f)) (q (w 0x11e023821d0432 0x564012810303b9 0x273c38f81c11466 0x131445d86db091e) (w 0x96260876504c2 0x8744eb801b1519 0x1af402380c3004a 0xbec15882c30582))) (q (w 0x1c743ef87e1089e 0x6dc00e40258fa6 0x1d841ee836b0746 0x19944a285a304de) (w 0x15e42c0864710b2 0x219c30c861d0c3e 0x113c17d84d70e92 0x3b)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5030619483346628864070017186267167),(1,1058472920454586482),(3,98967590600839),(5,98967590600843),(6,1761313),(7,128649974784033),(8,5030619483346628864050225976967199),(9,9150625511933514039327),(10,1581135),(11,326707297479799010224456539914513796038687),(12,37361029557394780168056576227783341733437218488351),(13,291107013999951919532335621358662352861622378395033614),(14,21468381204529357244437259084054586359679738642464),(15,96723216019024289165066272),(16,14362787926),(17,2454456317570696583682623694700575),(18,12455210561690316799963695623504893414994846655442312516337695),(19,12885286945),(20,127008760782983),(21,11419330893280690195792429581101360963097230450720),(22,12987070831176561827872),(23,8671010151720326799393),(25,12885917729),(29,106113409409163),(30,3925101312742167678801309775330626084567998479),(31,309515236545769524621889232925),(32,3154386969),(34,321026965525019457111936381779941646952060755439140870),(36,170161290366622763019049973095176048214047),(37,544759510679549847462585991314),(38,1058472920454709362),(39,67797768039999964398932169738355474454),(40,93695994163116321102151711),(42,1035945572240662607),(43,9150449851754152353856),(44,1499249),(45,14942407690241203429452),(46,299616249371295670502372409374),(48,113648177592672550789120056),(51,12214255649),(53,36904265694237312910972332772828237290134542024738),(55,71032509456158425533882522),(58,71032915135853724371771415),(59,1967611635298177712997310776205334),(61,1581086),(62,8043645209532078227487),(63,276895188119542529707702894009510433681369394770706466),(66,1425454),(67,8117508748120295710868),(69,75264524642080826546430066),(70,986406528108871734),(71,1121523312889266344),(72,589389831027239135962893374267281216110614),(75,616566985868119814990397153433),(76,7932964726946336424000),(77,1040449725651321031),(78,581898014015761143380039688215),(79,1062978719373975691),(83,2454411749009051605876224420995094),(84,126456722743329),(85,15705047073),(88,710615365687965782955581202463),(89,7140004938315007381155719072718880),(90,41210814428604843402273183805750304800),(92,71032915243979706371031154),(96,16107700257),(98,1121525515335147634),(100,3579060206902305873945),(103,11806749441829015871520),(107,11802293822167368935827891598122790287963871852444646073696287),(109,8670956121169920614514),(111,794823699591872109683300106262),(112,1085496717980836020),(114,3894532158230787802892022227140639),(115,1085494516071604377),(116,16926990841650492131721241),(117,126458467721309),(120,131956025860189),(121,15053047625036465766440),(122,124256760250451),(124,12886401057),(135,37782510941178460310331418),(137,14942272545964605792262),(145,15436611617),(146,126456051654710),(149,102265051635847),(150,544751652587908354480348020884),(155,299616248301339463385859964953),(156,8154397715624180695176),(157,8523260533453126893601),(158,1035946122064060530),(163,8670960626972396986483),(168,544758907212827270523097653395),(172,127008761258150),(173,13023964301730452471840),(180,105563586494497),(181,19647221536763092773609498),(183,37783174906860529969782809),(186,85767141990461),(192,614076294640027436117242904608),(193,1121528813870227631),(198,194620672491619),(199,91819019944070),(200,94018043199622),(201,1116972981198831730),(202,124804368777350),(206,95117554827398),(210,616566985978867821882864173170),(212,9187577556224219463794),(213,15705333875),(218,72541305124040277894774806),(220,75264524642104469267742834),(222,1116976276981882910),(223,8043645209524696244251),(225,819750800968704134),(226,132506923409601),(229,65289115477109534427873415),(232,542278793642921171429886263318),(233,8892398125847945208020),(234,6288081825264291465718382450753558),(236,2535600816705977789725482202652727),(238,14228750536),(240,119311441690777),(241,16106913871),(247,124252666609715),(254,972895731106128019),(256,136352327729185),(259,9187537018878160076914),(263,119859250315291),(266,7859263322892843270280),(275,14564114486),(276,11879669806),(277,16107618358),(278,100067437764751),(280,217903744039531901117022855194),(285,963853889651286094),(287,10551929453568162258958),(288,277328793864097632646026559522),(289,9187564043225642967215),(294,596756922371597863262438375559),(295,1121528814138876077),(297,9150643533480191475826),(304,1058472920589369458),(305,1040450275608019079),(311,12987052816778589241376),(316,71946777681972486200700469567958466566),(317,1747451636638908488),(318,1581152),(319,9187564043225978830963),(322,1837523629186318408),(325,869293144910520454),(326,117657945448526),(330,129208119345182),(341,9187446934790850691186),(342,616566986015761324875837718642),(351,71032952232041246404968562),(355,9187564043223428407410),(356,8338914727845095194738),(357,9187564045425672847533),(364,1121528811319795827),(367,15089702383366206349318),(374,9187564043226314358899),(376,9187564043225575850098),(384,37781108803955435071840278),(401,777492843671939859775008243771),(402,11806479192865622130736),(409,111838699131638170830815282),(410,8892389116448727556210),(411,71032915284528045936205938),(413,8523377665534265466995),(419,9187464955233519591538),(421,136903762043084),(423,3579060206902842753046),(425,7140254997666629847310661516386326),(426,118211795427475),(435,105565599793213),(442,1121523315372531878),(446,131957033410763),(447,9187577548526832779416),(449,86444910960509036817276950),(452,1085496717980950733),(453,12886179873),(460,1080969471202172961),(461,990912328639283339),(462,121510733349021),(464,269902967976462551764787347462),(466,14942074387581001416719),(467,284745856294081232413839851546),(477,36574175444400187866800160),(480,29319845736435318991872026),(490,120960977133715),(498,1080993118353596618),(502,846853145309220564801958363154),(506,120410819158130),(507,581898015048859899945064489075),(508,120410953375858),(510,15052993577442286829597),(511,120410684416114),(513,8080637785666051260531),(515,1121523865061171353),(521,2398324453952106733582),(527,14832836817),(532,864771402066083873),(534,73752592532275843088703636),(539,217903744039531901117022855190),(540,1010265462141132823407404638240),(541,136903761952921),(553,72844901912760708811284618),(554,1121528812863561843),(556,1035949424760160412),(560,1121522765482598514),(565,9187564043225643016345),(567,11437499269896189689875),(568,869298643206905995),(570,1117016966630621298),(571,27808651527870649867649038),(572,123615579794298910191771654),(581,990912328974418034),(593,309521584070576445756839034909),(600,5050916748228279694518374927663136),(601,106690950599804599530684447),(608,129208120270962),(609,15436898419),(615,124806650757288),(618,124258908258418),(639,986403230916870298),(651,1080993118353195178),(655,1966273),(659,1058458625931321514),(660,136903225057395),(661,117659959230487),(663,1917024),(664,131957301805228),(673,11677876254),(678,37783101264017565484982304),(680,12885540897),(681,9187564043223227007144),(688,5030577360136991922315807670337568),(694,1121528812863619241),(697,134154512908402),(699,963870379506655255),(707,9150643533478043730034),(708,1121528813869506649),(709,136905641074802),(723,75264635322574959376261330),(724,1966127),(727,106390084339080283384422432),(735,8671010165468786425970),(738,3449143),(739,3514655),(740,3547451),(747,1015855),(749,132505983983792),(750,3383583),(754,3547423),(755,986406526230118514),(759,98967590625448),(762,986399382491603098),(765,132503232209073),(767,8560329705972183711912),(768,3383607),(770,16174973137),(772,3547447),(773,3383611),(774,3416379),(779,80273610948638),(784,3547457),(785,69823546729544850863652978),(786,12886147105),(787,71032730754029767500349595),(796,30908242676918713102727459530913218592),(798,517287690242628605853346771535619414253600),(803,3383639),(805,3449175),(806,3514711),(809,27808651527870649867649046),(811,1121528814205984976),(813,1121523864993988761),(818,3514721),(819,19647258430245742634549270),(821,1017931725836279922),(824,98967590600871),(825,1425515),(828,132506923630797),(830,1062978720179503218),(832,1085495068377948360),(834,3416435),(839,1080993112984207494),(842,309521584070535900715809177632),(844,837771247731761298),(847,124259646742642),(848,124259109585010),(855,3383667),(856,105565598990369),(857,58031317285805668635426830),(859,9187564043225978699891),(861,94905288935630121780789279),(869,14630494238),(870,10469908508),(872,75264155635162102235725938),(873,6937292252650342671580691286982687),(878,1032479775902164654429017956383),(885,123617277192009961460531234),(892,14362820694),(895,8671014676764995158130),(902,9150643533480057020530),(909,864771402066083904),(911,80273610948686),(912,8671010163816297185394),(917,80273610948704),(922,72846451641947976275509362),(925,16107651130),(931,8707921672960638042284),(932,11806479192865622130720),(933,12281446446),(934,1121531011081502901),(936,57123921881760154756759566),(937,990912325082046578),(940,37783211921949166198521888),(941,14020088512500852293692),(942,6494033124652764741768),(943,136904768463029),(944,12987052816778924843040),(945,132506654941360),(959,1085496717980688557),(963,968390481808662663),(965,1117010367815032890),(970,15436562490),(976,18136064199188913963876374),(978,14362001441),(982,15436611648),(983,132506654941359),(998,1121523314298642585),(1009,8043744286519219970071),(1010,65288746582760457151651976),(1011,16644915320),(1012,11806461178467179749408),(1022,15436824666),(1025,864791192133902366),(1029,98967590600800),(1031,1581102),(1037,1035926881885814886),(1047,1917158),(1048,1966310),(1050,16644882552),(1052,16107913306),(1062,1884284),(1063,8670987648570161209459),(1068,3449209),(1070,1058473471284658290),(1075,36574286084320138514333728),(1077,129207784546474),(1078,1040450275608043655),(1081,11437526296992653131814),(1085,1040455773099180166),(1087,309514328670813196232205615135),(1089,309521584070576447957808676896),(1090,5050916748228279694518374927654944),(1092,1085496717511073962),(1094,1917121),(1095,2580767),(1099,2629943),(1100,2398324453952576544793),(1102,284752808613717738307371589654),(1105,26599578080272879938953242),(1108,1499182),(1111,3416445),(1113,1116998272918749241),(1115,1966110),(1116,16107700288),(1121,1062978720179241074),(1123,130306826453197),(1124,1884190),(1125,1916958),(1126,119853277749326),(1128,12885426223),(1129,12886327360),(1135,132505111175335),(1136,1040455773166362759),(1140,15704899680),(1141,14631010397),(1142,72846304000435343800713352),(1144,284755830743754298146871984154),(1145,1445719259778662482),(1149,96718677800160054364004384),(1151,1121523865061326963),(1152,136354006221005),(1154,136347294523422),(1158,86441553801713007995387935),(1159,129207784136843),(1164,11585073225236054728730),(1166,136347294523470),(1170,1884256),(1173,1040449725516537879),(1176,1121523315305160857),(1177,986407080079573106),(1180,1017933926604423282),(1182,118211594494102),(1185,29319698112917294823981078),(1186,1099007517198532722),(1188,16926990841650492131688462),(1189,11806479192865420607517),(1190,1121528813870252208),(1191,240186967199484584104573526038),(1192,10551947470165694996502),(1195,12765709902292852490266),(1198,12618090910408166268950),(1199,1044962121572728967),(1202,127001244287006),(1203,1121528813870096557),(1205,26599578134303431016497166),(1207,12987052816778052313120),(1208,9187564043225643245683),(1211,11437499272096421175318),(1213,986406527370879090),(1214,1121523862913581171),(1215,1121523315976634537),(1218,11585046203638290464813),(1220,118761685926023),(1221,544759813427198308464242081834),(1223,215421213946507966182341214239),(1226,15704965174),(1228,1044962122311319761),(1229,1121530463808970968),(1231,1711502556964552764),(1234,98967590600782),(1235,9187514494833447813320),(1236,1121530461929537689),(1237,3514715),(1239,11437373169657520209951),(1240,1062978719844090060),(1242,2398346975798534291481),(1245,14020088505352482938909),(1248,57128423418805974448898184),(1249,12214255663),(1251,120960977616923),(1255,1058466873409249419),(1260,1666456664415027250),(1262,122105197422654854925770786),(1267,1085494518957662409),(1268,15436529718),(1269,120960977551507),(1270,1121528814138876109),(1275,15705047104),(1280,11437373169657520111647),(1282,1035946125889290374),(1286,8523413684433464967302),(1290,792352958149339777467081490464),(1294,1121528813870399654),(1295,102265051004955),(1297,1966176),(1298,16107372568),(1301,11806208974138932191257),(1304,786479),(1306,1058473471284396146),(1309,1121528813870227632),(1311,1085496717980590253),(1312,1916975),(1315,1085494518957547689),(1316,1058472916428152946),(1319,1121528814205984944),(1320,8117553796211801292946),(1322,1966314),(1323,990912328639144093),(1326,385054),(1329,7674638256168789663790),(1330,1121523315976298665),(1333,1058470171944280203),(1334,1531950),(1336,1884207),(1338,123617129618052973334986786),(1339,1666447868389384290),(1340,15704719384),(1343,1445724207648178236),(1345,16174686254),(1347,9187537021625127215218),(1348,12482723887),(1349,12483674170),(1352,1121528813870317752),(1359,8117553800061971415155),(1360,986374640459890766),(1364,1116992768381034553),(1372,131954280882240),(1373,86446239720557494717898774),(1374,10551974491763392094230),(1375,1116976276981882958),(1376,85768417288270),(1382,981886981669904411),(1405,1884334),(1406,1884343),(1412,1966204),(1414,1917052),(1415,15704997946),(1418,1116998272918601785),(1421,15705260122),(1424,284752505349182113926925770781),(1435,309519768837001462063827255318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568800 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x7458a80251151 0xe2419a87e10df2 0x1e243e984c10026 0x1643ed401d8fbe) (w 0x400887d1003a 0xb241dd86f8804b 0x743ed80250eda 0x130400887df0fa2)) (q (w 0x752000c0130002 0x30c0d6868b0c12 0x12f422184e90ace 0x13cc23389e706ae) (w 0x15ec01f86d9073a 0x9743d587190f6e 0x1c6a008c7850ed2 0x7944e788890f0e))) (q (q (w 0x15ec01f898b0db2 0x27ac24183ef0f6e 0x1eac38c80130022 0x1e143b4825d0f6a) (w 0x42411889428023 0x1be422780d503a2 0x1d2c3b480570022 0x1ea43da801311a2)) (q (w 0x1c6a008c0010f46 0x264126844107f6 0x354053401d83c2 0x15c00e86f9089e) (w 0xe5c468874b0ed2 0x1ed400980110722 0x4600087a30f52 0xf1413d801b1145)))) (q (q (q (w 0x9bc016849b0786 0x2741a784b30ec2 0x113c468874b0ed2 0x4419a87b70df2) (w 0x1e143d587190026 0x43d187a90f6a 0x600087a31572 0x24e41fa8a490171)) (q (w 0x3e400040118982 0x1ac1d4805a8037 0xb942d985a103f2 0x15ec19281cf0eb6) (w 0x1a4c019806105f6 0x180430688af0c32 0x9744d785450c06 0x154400d80671166))) (q (q (w 0x1ac43d2850709ae 0x2024394800d0402 0x10a200dc00102e6 0x15141ad808514d6) (w 0x19f41f281d310ba 0x129c12983ff08fa 0x76260838b073a 0x161c40585fb0eb9)) (q (w 0xa401a80e70fca 0xd6c47640258982 0x9400881dd0c0a 0xd426087350712) (w 0x273c3a9872b03c6 0x59c0098551003a 0x340b9838b0c4a 0x1d2a00dc01b0002))))) (q (q (q (q (w 0x19941a9401d8a8a 0x16c435186ab0c8e 0x47c124855b0a3a 0x19c06a813b11a6) (w 0x15ec27983d9003a 0xe7429b87b70732 0x1e943d4844f091e 0x270200ec7a3001a)) (q (w 0x4b40a780af0072 0x47c05d848707ee 0x189400681670276 0x1ed41c5801d0f52) (w 0x7600980010036 0x129c12983ff0275 0x943a9813a804b 0x43d4838b0026))) (q (q (w 0x22a2000c01d0036 0x124586401b9482 0x6c4ca825d0576 0x43f3852f161e) (w 0x10e200ec0010156 0xb44b7828508ae 0x400e89f6804b 0xbf453a83fc803b)) (q (w 0x183432f89190ec2 0x250c2ef85dd06ca 0x42c5908abd1146 0x1f9a014c0d5089e) (w 0x4587402d8002 0x6e000801a8067 0xb7c01ac0d102c5 0x33423c4039807a)))) (q (q (q (w 0xe4333816101a2 0x25bc40e8733004a 0x177417d82bb0a7a 0x23ec30f86650c32) (w 0x26ec285816a804b 0xe636d8a1f1582 0x199a023c0b30915 0x11c0848aa11256)) (q (w 0x199401287d90072 0x23ec30d861f115e 0xfe415d8b0d05f6 0x2d45864025811a) (w 0x4c01980250df2 0x6c016801d0002 0x452a80010a5e 0x27da009c0010156))) (q (q (w 0x7a009c0130002 0xaec3108afd024a 0x15ec3ad87590d5a 0x1e5442682fb106a) (w 0x35c15d802a8037 0x150440c872f0ef2 0x1804439401d85f6 0x60430c825d09b6)) (q (w 0x7400f87d70eda 0xbec00d80eb15fa 0x213441a89250af6 0x6e2a380130f2a) (w 0x20bc00d80131061 0x29fc193401b8026 0xe82012c51d003b 0x255c2d880d10086)))))) (q (q (q (q (q (w 0x1a8c0af816105d6 0x1abc2f285c91356 0xae24a868b0d12 0x6e009801b0f59) (w 0xb626684cb0b65 0x2c52019c0130f29 0x213201cc2bb024a 0x42406f40438026)) (q (w 0x1b7430d801e808f 0x6c03e82fb0636 0xcc3fe81190782 0x2494021801301d6) (w 0x222422c401f8026 0x244bd80db14a2 0x123c4cf400987f2 0x42412c848b0ae6))) (q (q (w 0x1261fc8667054a 0x111c1ce832310cd 0x24cc49e8a050256 0x23402480c30bce) (w 0x182c30082fb07f2 0x1d2430d88af0c32 0x113c02386668093 0x1d2402486f9013a)) (q (w 0xbec4928afd0072 0xcc021801f106a 0x74200dc0130036 0x20ba00fc15f0212) (w 0x4c3d680130036 0x4c0b989248037 0x4e00987ad0036 0x26c44bf85250ce1)))) (q (q (q (w 0x130451a80e104c2 0x6e200dc4f1018a 0x1c401a40338ada 0xe616f8284806b) (w 0x157c29184fb0555 0x118412486050aba 0x1adc232827e8087 0x25c41c8834a8093)) (q (w 0x14e02484870912 0x14c55081c112bd 0xf94244405789e2 0x4240378a1e80b3) (w 0xd04232862280b7 0xfbc4d3405f867e 0x1a6232845480c3 0xac42bc8025149d))) (q (q (w 0x2a444cd824305f6 0x652012c2270f06 0x262421383d50736 0x1ae1f785a70882) (w 0x1ac47f84f703b9 0x1b440c1831c80d7 0x65202fc05f07f2 0x1bfc0d2406d868e)) (q (w 0x1be27882490f5e 0x110422183ef0135 0x1e62c589a880e3 0xd941d1803905d5) (w 0x12ec3b0821f0362 0x192c32f8051086a 0x17741ef860d0b8a 0x8fc4b585df0bc2))))) (q (q (q (q (w 0xe6227825d01aa 0x181c2e3864d0da5 0x95c3b182a9073a 0x113c36d80390446) (w 0x1f7c01480d504ba 0x16a43e9871d0eda 0x1be440783130a8a 0x35421b84ba8053)) (q (w 0x1e243b3878b0966 0x9f437c83130052 0x13cc52382be8053 0x441c481dd0073) (w 0xc540428a410982 0x16ca041c3130a3e 0x183445782ff130a 0x58c4a485df14ea))) (q (q (w 0xec06c871e8113 0x2360f080708077 0x22241c881e51315 0x128c36d84a9111a) (w 0x1af4046891d0fc2 0x9743ef80c3018e 0xcca049c3130eda 0x2242ef866f0d0a)) (q (w 0xea044c25d02c6 0x7140f0808d02a2 0x95c3b1839d02fa 0x171c02d815e8077) (w 0xaa43b18607073a 0x1b6c044822304ae 0x135c48e87e10946 0x9743ef871d0fa6)))) (q (q (q (w 0x147c04983130eda 0x290433980830052 0x1b6a02dc315010a 0x1f4c3f0803f0076) (w 0xc4c3b6825d0e3a 0x2afc28f80851482 0xc54041802900b6 0x543e880150f12)) (q (w 0xa64808260802b 0xcb434c8a49029d 0x5f405f81010626 0xee260869f0d42) (w 0x19a417f860900fd 0x12dc441802b056a 0x233448e87e10ac2 0x1f3c3ef871d0fa6))) (q (q (w 0x87c154402b84ba 0x178430685c505d6 0x83c3c48abb0bbe 0x135c015405b8a8a) (w 0x16c066820f0ce6 0x1db400a878904ba 0xae18980850a8a 0x1c7c025803708e1)) (q (w 0xd5405f82150836 0x11040be81c503ba 0x12e11082ea806f 0x125c02284770c26) (w 0x11041ee80370db6 0xac223833b04c6 0x16c06180cd01a2 0x8c09b86f90d7a))))))) (q (q (q (q (q (q (w 0x1f7c3e7820f04ba 0x1f4c3c4871d0eda 0x2142a285a91482 0x8e18a80150626) (w 0x233412c80f50ca5 0x83c260807500b6 0x1514520876d0f9e 0x541898023101e)) (q (w 0x1a040a3401584fa 0x101c011c43b08da 0x143412b8a4e8057 0x24642d78566806f) (w 0x177430686850cbe 0x74400f81090bbe 0x12f43e8828d006e 0x1db406a825d0fc2))) (q (q (w 0x17fc37c802b0626 0x147c52082d909e2 0x15143c48313002a 0x114c444401f810a) (w 0xfbc4e781dd1476 0xdc01f84830db6 0x1f8438e87d30fa2 0x1e24189876d04ba)) (q (w 0x290400f80690092 0xc4c04285ff0a8a 0x5428f82d909e2 0x11a4203401f862a) (w 0x35406386f90d7a 0x1e243b6825d00b6 0x7c40783130a8a 0x7e00a851f09e2)))) (q (q (q (w 0x290400d83350559 0x147c18a802b810a 0x23a200ac015003e 0x72a007c673001e) (w 0x53c38f8419061a 0x340b383f7090e 0x59200fc0bf139e 0x180c2e3860d0096)) (q (w 0x1d4419740378c0e 0x144158821f0446 0x42401bc03712ee 0xe740a381dd003e) (w 0x5b412b86db0ec6 0x59c02087d10d7a 0x97400687a501aa 0x2142a2831300ce))) (q (q (w 0x7e00a851f001e 0x1e9406a8167006d 0xc4c033825d001a 0x151400f8257041e) (w 0xc5400a851f010a 0x7c18a8a8a803f 0xde2608038803f 0x1304008838903b9)) (q (w 0x14940e5828a8073 0x26c435080bf0076 0x1af436d81c503ba 0x9f4020802902da) (w 0x130401b80390036 0xc4c042800f0a8a 0x7c00a800d02ce 0xc5457d83150a3e))))) (q (q (q (q (w 0x561fd81fc801f 0x12241ee89d9121d 0x5430b83970906 0xfec1ea8440803f) (w 0x1f7c46687608053 0x7e436801e8073 0x70a01dc0550519 0x7ac0424041842e)) (q (w 0x12e1178084808b 0x2832028c2170c4d 0x28fc0424055842e 0x1fe10b874680b7) (w 0x212041ca870109 0x2994042408994d6 0x25647080848127 0x21204cc7af0109))) (q (q (w 0x60c042409b8486 0x28610b8542813b 0x1f2051c3370109 0x27c042407d842e) (w 0xae10b802a813f 0x21201bc217006d 0x10c042406f80de 0x9601280848087)) (q (w 0x772042c00d0f49 0x3c03d40a789f6 0x1d640ec8084801f 0x1c2c17d86fb0d96) (w 0x3c00988c880f7 0x2b62a683a6810b 0x1aea057c2b901d1 0x18f2059c90d111e)))) (q (q (q (w 0x182c33286190d46 0x29c2d640b58c26 0x77203cc43b00f2 0x1861a5845500c2) (w 0x77427e85911349 0x10ec2d584550b5a 0x164440d40a78d7a 0x11542d681dd09fa)) (q (w 0x150403b84470b56 0x35459b82b1014e 0x184426802102de 0x1e5449287ad1192) (w 0xa7402d8085001e 0x48c41884c30712 0x3c3d6405b801e 0x213405a86ba80c3))) (q (q (w 0x249446487fd01d6 0x2143ca825d00c2 0x16e007812300b6 0xb24004813d00d9) (w 0xc9c44b89ae8013 0xfb416f864480c3 0x191c50084dd0366 0xc9c33386190c02)) (q (w 0x42427f406d81aa 0x79411487a10aba 0xcfc44485230722 0x113401e87d6814f) (w 0x37c036823f005a 0x62c2ee88af0cca 0x186c30f81090222 0xc9c33380610c32)))))) (q (q (q (q (q (w 0x35405380790562 0x232449280090042 0x20c442682fb08e6 0x1eb4042805b053a) (w 0x26d2004c795001e 0x253c35e8a2b008e 0x10c010803b0a56 0xa7442682fb0012)) (q (w 0x1e5400787ad124a 0x214418805b1192 0x1d2414f815e8013 0x1b74173861b0bbe) (w 0x213407582fb016a 0x232400487fd0232 0x3c49287ad0f2a 0x3c091808500b6))) (q (q (w 0x354180400994e2 0x2400088b6805b 0x241403d403b801e 0x123c00f403d8e12) (w 0x1d6422381bd0d5e 0x23ec17d86950c32 0x200c3858905007a 0x974379829d0e12)) (q (w 0x113c02e401f8dfa 0x10c00f80208087 0x1bcc14e87091006 0x1d8c1fb401f8dfa) (w 0x2a0c017803d023e 0x1bf400f800d0716 0x1bcc14e87091006 0x3c00480010de2)))) (q (q (q (w 0x437b401f8076 0x7c2a2800f0012 0xbe2478758803f 0x216415181ef0b41) (w 0xee33486630c12 0x3c000801f0529 0x298c43d40018012 0x360b3800d0c4a)) (q (w 0xc041ce887f0db1 0x30c052842d0562 0x25403885ab0d1e 0x7e0ee80890696) (w 0xb5444e84511449 0xdfc4e3403d8562 0x111c21d84191146 0x8406a803d0b56))) (q (q (w 0x1cec45b825d003e 0x16440068a231612 0x5641be834d03ba 0x8a42f784e709d6) (w 0x1fc28a80930096 0x3c28b853103ca 0x360048001053a 0x14c014890f031d)) (q (w 0xbb401880490696 0x342788a1d09ca 0x642006c0090002 0x27ac4878051012a) (w 0x21ac427805907ca 0x2400683890722 0x544368194801b 0xa61a5806a803f))))) (q (q (q (q (w 0x16ac26784f70e99 0xac421d89310b5a 0x5cc0b78061144a 0x22e445b825d05f6) (w 0x3c5118b090e76 0x400680290042 0x293a018c29d0012 0xa4c267403d9506)) (q (w 0x111c4988a911336 0x32406a80770d72 0x1e3c3c486f10d62 0x4004800f0f0a) (w 0x25c413f84828087 0x2a7c04c8680808f 0x13c401e850d008e 0xe9c3c4403d8052))) (q (q (w 0xd9c0b488d10a8a 0x109424380870212 0x16444cd843b0832 0x1adc0ee84cf0ebe) (w 0x293c294823504aa 0xc401e84f10cae 0x3c0048001001a 0x4e400284028097)) (q (w 0x237c11684ad0082 0x176c21083750702 0x11c54f8681083e 0xa401e804b0a1a) (w 0x414e803109e2 0x7a002c00d0012 0x22dc0b78a2508d2 0x3c584873b1172)))) (q (q (q (w 0x6d200fc0090002 0x97406a802d0d9a 0xe2c584873b116e 0x7c01081470952) (w 0x3414e800f013e 0xbec478401f800a 0x2c2439d88b904ba 0xee41ee84890212)) (q (w 0x12f4007801f118e 0x16a40028391001a 0x24000800513da 0x5c08c80ac800b) (w 0x22e445b80f101ca 0x3c41c8a231612 0x14006c73b0a0e 0x7e0b988b6802f))) (q (q (w 0x5e00780c1002d 0x288a016c00f1171 0x53a00fc02d003e 0x253421581530102) (w 0xd2c0ee809b1336 0x18e2018c0690092 0x23fc11a844708d2 0x13c401883451476)) (q (w 0x1254258836705e6 0x10c1764031801e 0xf0408480310042 0x4004829d0de2) (w 0x1e240078785002e 0x1e343cf878f092a 0x6fc0874031800a 0x1ea43db87a70f46)))))))) (q (q (q (q (q (q (w 0x23fa01ec00f0de6 0x10ea020c4f1012e 0x1b3c021c041013a 0x2b341e080af11d6) (w 0x1c2c40b87e1100e 0xc412e8009002e 0x1260008005007a 0x11a401087e300ed)) (q (w 0x1b7c3608041088e 0x1c943e7803f02de 0xa743fc86fb0fee 0x1254442403f84ba) (w 0x1864067865a8083 0x2cc30586c30042 0x10437e86bb02de 0xa7401e8049007e))) (q (q (w 0x2400b84f1000a 0xc6018825d0002 0xc431280430715 0x40048017001e) (w 0x24c416a85528063 0x110201ec43b1522 0x175c018403f92e2 0x11a41a288fe8087)) (q (w 0x2212024c4f1007a 0x2a242a287d1119a 0x24007804311a2 0xc400b80050002) (w 0x5e00788d0800b 0x3c01880270009 0xe5c2938028800b 0x54436819d0112)))) (q (q (q (w 0x22dc0b78a2508d2 0x2c242d488b9008a 0x2400080050e76 0x152c2db4029801e) (w 0x19a4356804f0972 0x1c7404880190c9e 0xacc06a85370fa6 0x6612e82fb00c2)) (q (w 0x20843ed824101ad 0xacc15b80190e6e 0xbec12e850700c2 0xa401081f7116e) (w 0x22e45118b09053a 0x2400284d70e76 0x93c00685a9001e 0x7c00280090002))) (q (q (w 0x140048001049e 0x16b4158801c800b 0x77446184f70a3a 0x15e41c880450b7e) (w 0x3140d48207011e 0x2c2417d80830982 0x1cec45c80110146 0xa7400480050002)) (q (w 0x2c44a8400d801e 0x3451188391612 0x1cec03a800f1172 0x24002850712ca) (w 0x5cc511400d8b52 0x142838965005a 0xca006c00d0012 0x162c13081dd06e6))))) (q (q (q (q (w 0x3140d4885d01c2 0x14260800d09e2 0x614e80090002 0x2952002c4690029) (w 0x441740098002 0x4637580f2801b 0x3c00980011195 0x10ac0bd8154802b)) (q (w 0x266c47f896700c6 0x6627884690092 0x1400c897114a1 0x5bc1768a7908d2) (w 0x2400680150356 0x3c4fb88cb161a 0x1ba002c001161e 0x2c6c247800500be))) (q (q (w 0x14bc5878041110a 0xa740078b0d13ee 0x5400680090002 0x2904000800f0156) (w 0x22a411580018002 0x22a437740058b52 0x1514000800f0026 0x2600780130dee)) (q (w 0x29c4454800113d1 0x44548766801b 0x3c3a587688027 0x22a401240158002) (w 0x140008013002a 0x2400680170027 0x111c235823a802b 0x5e000876d000a)))) (q (q (q (w 0x12ea00cca9f008d 0x293c1e7823502b6 0x5c00c850d0cae 0x2b04247805705da) (w 0x1db43e887e1110a 0x54520807d0a8a 0x400780131512 0x56002800d0012)) (q (w 0x404d88a9044d 0x22a44ca4017800a 0x253417889990982 0x142788001002e) (w 0x2400280150056 0x15140094015801a 0x5437b8009001a 0x2f403281548027))) (q (q (w 0x25f435b843b0ebe 0xe2c16787cd1522 0x19c0b3800f0c4a 0x3427880010026) (w 0x154a006c009000a 0x2a4163808b01ce 0x341c585510c4a 0x24009816700ce)) (q (w 0x60028001001e 0x7b4000400585c2 0x360f980008013 0x2007ca6d0001) (w 0xc44000401385de 0x5e18b8000802b 0x200cca570001 0x19ac000401d8efe)))))) (q (q (q (q (q (w 0x1600282788003 0x280400280351629 0x3a002c0d50c12 0xdbc008401f94e2) (w 0x1a4c3f4859f0b42 0x11ba008c2bb0c32 0x86c1534025819a 0xa606382b90826)) (q (w 0x42015c1cf0655 0x16a400740118af6 0xc6234803e805b 0x1494165820b1429) (w 0x196c02482b10012 0x171430c80290d7a 0x151427885e10bba 0x31c01886bc8013))) (q (q (w 0x151400481630186 0x252c36d4009801e 0x25c454880190562 0x13c401187e104fe) (w 0x25742c485648033 0x1af400c87cf07c6 0x192c30c85450052 0x17842ee86850b8a)) (q (w 0x35411f84bd0bbe 0x2344004802105da 0x2342004c00f002a 0x4200cc00f002a) (w 0x58c35985dd0472 0x8e38e87d3063e 0x1864008802b0b3d 0x462f085dd10b2)))) (q (q (q (w 0x17d42448175005d 0x1f84046833f0722 0xf74479832a8053 0x111c181844113ba) (w 0x1f4424a85610eb2 0x1f3c089866d031a 0x141c26b800f0052 0x24743f0871d0fa6)) (q (w 0x15dc0b081090fbe 0x31c06886bd0022 0x24743ef80230186 0x1f4c38e87e11552) (w 0x3c00480190a8a 0xb42a3801f09ae 0xf2004c00f14ba 0x87444c86bd049e))) (q (q (w 0x16a427886790446 0x1cc00f80150f46 0x29da008c009001e 0x111c3368441031a) (w 0xa9c2d083a50186 0x18043578859004a 0x2c5419586190c3a 0x141c26b80150f46)) (q (w 0x8e03987df0e3a 0x543d18b15131d 0x88c10e80230042 0x7c0398011123a) (w 0x3c52e800f0012 0x3a004c00f1482 0x2600b80091386 0x3a008ca5d001d))))) (q (q (q (q (w 0xc7c013402391a2 0x26004800f0032 0x193c2f280050705 0x1540d6834d086a) (w 0x3c26082950e42 0x1bfa002c0210012 0x1c341a0800709ea 0x1e260801d08ea)) (q (w 0x1a8200cca41001d 0x772009c9390026 0x4c0078389006e 0x5c01680090982) (w 0xf740034013803e 0x2414a800512d6 0x2400d40058042 0x3c009802d14e2))) (q (q (w 0x1f8446685b0800f 0x180c45785450fa2 0x13d451a81ad0552 0x15e400582590a3a) (w 0x251438684d51186 0x1540c9843d001a 0x13400180010186 0x24260801d001e)) (q (w 0x14111803a8003 0x2c543ef844f0072 0x8406a85450fa2 0xb4009800f0002) (w 0x270c00484c1000e 0x5c008801f001e 0x5cc518800e8003 0x3c05080010046)))) (w 0xa80190012 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h55 h59 h72 h79 h95 h97 h103 h112 h126
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568800 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4129,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1094 18),(R Z2112 u97 97),Z3572⟩,⟨(R u72 Z394 72),(R u18 Z1302 18),Z2320,Z3830⟩,⟨Z614,Z1510,Z2696,(R Z3975 u79 79)⟩,⟨(R u72 Z820 72),(R u98 Z1840 98),Z2977,Z4048⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4145,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u55 Z1145 55),(R u98 Z2154 98),Z3619⟩,⟨(R u1 Z424 1),Z1355,Z2344,Z3868⟩,⟨Z652,Z1617,Z2776,Z3995⟩,⟨(R u82 Z906 82),(R u34 Z1911 34),(R (R Z3094 u59 59) u64 64),Z4065⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4162,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1205 u8 8),(R (R Z2219 u111 111) u123 123),Z3703⟩,⟨(R Z510 u66 66),Z1407,Z2525,Z3930⟩,⟨Z706,(R u98 Z1736 98),(R u63 (R u55 Z2823 55) 63),Z4014⟩,⟨Z963,(R u55 Z1961 55),Z3327,Z4087⟩⟩,⟨⟨Z281,Z1254,Z2252,Z3759⟩,⟨(R Z559 u79 79),Z1447,Z2624,(R Z3952 u112 112)⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1795 u97 97) u103 103),Z2912,Z4031⟩,⟨(R u82 Z1012 82),Z2070,Z3463,(R (R Z4113 u103 103) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4133 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1113 82),(R u34 Z2119 34),Z3579⟩,⟨(R u72 Z400 72),(R u82 Z1319 82),(R (R Z2326 u111 111) u125 125),Z3840⟩,⟨Z618,Z1529,(R u55 Z2703 55),(R Z3979 u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1854,Z2991,(R Z4053 u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4150,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u95 Z1157 95),(R u98 Z2161 98),Z3635⟩,⟨(R u65 Z441 65),(R (R Z1367 u31 31) u59 59),Z2364,Z3876⟩,⟨Z664,(R (R Z1630 u31 31) u64 64),Z2795,(R Z3999 u112 112)⟩,⟨(R u82 Z914 82),(R u34 Z1922 34),(R (R Z3119 u123 123) u128 128),(R Z4070 u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4166 u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u72 Z1218 72),Z2224,Z3718⟩,⟨Z519,Z1426,(R u34 (R u18 Z2557 18) 34),Z3936⟩,⟨Z717,(R u98 Z1742 98),(R u55 Z2860 55),Z4018⟩,⟨(R u18 Z971 18),(R u55 Z1974 55),Z3339,Z4099⟩⟩,⟨⟨Z300,Z1268,Z2259,Z3764⟩,⟨Z588,(R (R Z1471 u31 31) u61 61),(R (R Z2645 u119 119) u123 123),(R Z3960 u126 126)⟩,⟨Z778,(R u34 Z1810 34),(R (R Z2935 u59 59) u61 61),Z4035⟩,⟨Z1046,Z2086,Z3489,Z4117⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4137 u112 112),Z88,Z88⟩,(R u82 Z1120 82),(R u34 Z2131 34),Z3594⟩,⟨(R u72 Z404 72),(R u82 Z1328 82),Z2330,Z3854⟩,⟨Z630,(R u127 (R u95 Z1583 95) 127),Z2736,Z3983⟩,⟨(R u82 (R u65 Z862 65) 82),Z1886,Z3007,Z4057⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4154,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u95 Z1169 95),(R (R Z2191 u47 47) u59 59),Z3642⟩,⟨(R u65 Z449 65),Z1394,Z2450,Z3918⟩,⟨(R Z670 u79 79),(R u34 (R u1 Z1663 1) 34),(R Z2805 u126 126),Z4006⟩,⟨Z934,(R u98 Z1938 98),(R (R Z3198 u61 61) u64 64),Z4075⟩⟩,⟨⟨(R u65 Z231 65),(R u72 Z1225 72),Z2230,Z3733⟩,⟨Z529,Z1432,(R u98 (R u82 Z2583 82) 98),(R Z3940 u79 79)⟩,⟨Z721,Z1753,(R u55 Z2866 55),Z4023⟩,⟨(R u18 Z985 18),Z2013,Z3432,(R (R Z4105 u103 103) u112 112)⟩⟩,⟨⟨Z318,Z1280,(R Z2271 u112 112),Z3794⟩,⟨Z599,Z1490,Z2678,(R Z3965 u79 79)⟩,⟨Z784,(R u34 Z1815 34),(R (R Z2960 u123 123) u125 125),Z4040⟩,⟨Z1065,Z2093,Z3498,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4141,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u55 Z1133 55),(R u98 Z2145 98),Z3614⟩,⟨(R u1 Z411 1),(R u82 Z1334 82),Z2339,Z3861⟩,⟨Z634,(R u127 (R u95 Z1594 95) 127),(R (R Z2750 u119 119) u125 125),Z3987⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1900 u97 97) u103 103),Z3071,Z4061⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4158,(R u72 Z185 72),(R u72 Z185 72)⟩,Z1187,Z2198,Z3683⟩,⟨(R Z484 u2 2),Z1400,(R (R Z2459 u47 47) u64 64),Z3924⟩,⟨Z701,(R u34 Z1719 34),(R u63 (R u55 Z2815 55) 63),Z4010⟩,⟨Z952,(R u98 Z1948 98),Z3317,(R Z4079 u103 103)⟩⟩,⟨⟨(R u65 Z238 65),Z1235,Z2236,Z3741⟩,⟨Z547,Z1438,(R u55 Z2595 55),Z3946⟩,⟨Z726,Z1781,(R (R Z2907 u119 119) u128 128),Z4027⟩,⟨(R u82 Z1000 82),(R u72 Z2056 72),Z3452,(R Z4109 u103 103)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u18 Z1290 18),(R (R Z2300 u47 47) u61 61),Z3813⟩,⟨Z607,Z1503,Z2682,(R Z3970 u79 79)⟩,⟨Z796,(R u98 Z1829 98),Z2965,Z4044⟩,⟨(R u18 Z1077 18),Z2102,Z3536,Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4130,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1103 82),(R Z2114 u97 97),Z3574⟩,⟨(R u72 Z395 72),(R u18 Z1303 18),(R (R Z2323 u111 111) u125 125),Z3833⟩,⟨Z615,Z1513,Z2697,(R Z3976 u79 79)⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1841 98),Z2978,(R Z4049 u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4146,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u55 Z1148 55),(R u98 Z2157 98),Z3620⟩,⟨(R u1 Z426 1),(R (R Z1363 u31 31) u59 59),Z2345,Z3873⟩,⟨Z653,Z1618,Z2782,Z3996⟩,⟨(R u82 Z907 82),(R u34 Z1916 34),(R (R Z3096 u59 59) u64 64),(R Z4067 u103 103)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4163,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1212,(R (R Z2221 u111 111) u123 123),Z3704⟩,⟨Z512,Z1413,(R Z2538 u97 97),(R Z3931 u112 112)⟩,⟨Z711,(R u98 Z1737 98),(R u63 (R u55 Z2824 55) 63),(R Z4015 u126 126)⟩,⟨Z964,(R u55 Z1964 55),Z3328,Z4091⟩⟩,⟨⟨(R u72 Z287 72),Z1256,Z2253,Z3760⟩,⟨(R Z564 u79 79),Z1464,Z2636,Z3956⟩,⟨(R (R Z749 u31 31) u47 47),Z1799,Z2922,Z4032⟩,⟨Z1021,Z2076,Z3465,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4134 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1114 82),(R u34 Z2122 34),Z3589⟩,⟨(R u72 Z401 72),(R u82 Z1322 82),(R Z2327 u125 125),Z3841⟩,⟨Z621,Z1538,(R u55 Z2704 55),(R (R Z3980 u79 79) u126 126)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1866,Z2994,Z4054⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4151 u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u95 Z1160 95),(R u98 Z2163 98),Z3637⟩,⟨(R u65 Z443 65),Z1370,(R (R Z2376 u112 112) u126 126),Z3878⟩,⟨(R Z665 u79 79),(R (R Z1631 u31 31) u64 64),(R Z2800 u126 126),(R Z4000 u112 112)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1932 98),(R (R Z3120 u123 123) u128 128),Z4071⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4167 u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u72 Z1222 72),Z2226,Z3719⟩,⟨Z522,Z1428,(R u34 (R u18 Z2560 18) 34),Z3937⟩,⟨Z718,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u55 Z2862 55),Z4019⟩,⟨(R u18 Z974 18),(R u55 Z1977 55),Z3341,(R Z4101 u126 126)⟩⟩,⟨⟨Z314,Z1271,Z2265,Z3765⟩,⟨Z590,(R (R Z1473 u31 31) u61 61),(R (R Z2646 u119 119) u123 123),(R Z3962 u79 79)⟩,⟨Z780,(R u34 Z1811 34),(R (R Z2938 u59 59) u61 61),Z4036⟩,⟨Z1053,Z2088,Z3491,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4138 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1121 82),(R u34 Z2132 34),Z3595⟩,⟨(R u72 Z405 72),(R u82 Z1329 82),Z2331,Z3858⟩,⟨Z631,(R u127 (R u95 Z1586 95) 127),Z2745,Z3984⟩,⟨(R u82 (R u65 Z864 65) 82),Z1887,(R Z3012 u126 126),Z4058⟩⟩,⟨⟨⟨Z139,Z4155,Z139,Z139⟩,(R Z1178 u119 119),(R (R Z2193 u47 47) u59 59),Z3644⟩,⟨(R u65 Z450 65),Z1395,Z2453,(R Z3919 u79 79)⟩,⟨Z671,(R u34 (R u1 Z1666 1) 34),(R u63 (R u55 Z2808 55) 63),Z4007⟩,⟨Z937,(R u98 Z1942 98),(R (R Z3199 u61 61) u64 64),Z4076⟩⟩,⟨⟨(R u65 Z232 65),Z1226,Z2231,Z3735⟩,⟨Z530,Z1433,(R u98 (R u82 Z2586 82) 98),Z3943⟩,⟨Z722,Z1763,(R u55 Z2869 55),Z4024⟩,⟨(R u82 Z997 82),Z2016,Z3437,(R Z4106 u103 103)⟩⟩,⟨⟨Z320,Z1282,Z2276,Z3795⟩,⟨Z601,Z1500,Z2679,(R Z3966 u79 79)⟩,⟨Z787,(R u98 Z1826 98),(R (R Z2961 u123 123) u125 125),(R Z4041 u112 112)⟩,⟨Z1069,Z2094,Z3505,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4142,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u55 Z1136 55),(R u98 Z2148 98),Z3615⟩,⟨(R u1 Z414 1),Z1337,Z2341,Z3863⟩,⟨Z643,(R u127 (R u95 Z1597 95) 127),(R (R Z2752 u119 119) u125 125),Z3988⟩,⟨(R u82 Z901 82),(R (R Z1901 u97 97) u103 103),Z3087,Z4062⟩⟩,⟨⟨⟨Z187,Z4159,Z187,Z187⟩,Z1191,Z2205,Z3684⟩,⟨Z486,Z1401,(R (R Z2460 u47 47) u64 64),Z3925⟩,⟨Z702,(R u34 Z1723 34),(R u63 (R u55 Z2817 55) 63),Z4011⟩,⟨Z953,(R u98 Z1949 98),Z3318,Z4081⟩⟩,⟨⟨(R u65 Z239 65),Z1242,Z2240,Z3745⟩,⟨Z548,Z1439,(R u55 Z2601 55),(R Z3949 u103 103)⟩,⟨Z729,Z1782,(R Z2908 u119 119),Z4028⟩,⟨(R u82 Z1007 82),(R (R Z2058 u103 103) u112 112),Z3456,(R Z4110 u103 103)⟩⟩,⟨⟨(R u72 Z380 72),(R u18 Z1293 18),(R (R Z2302 u47 47) u61 61),Z3816⟩,⟨Z611,Z1504,Z2690,(R Z3971 u79 79)⟩,⟨(R u72 Z814 72),(R u98 Z1836 98),Z2966,Z4045⟩,⟨(R u18 Z1083 18),Z2103,Z3546,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4131,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1107 82),(R Z2115 u97 97),Z3575⟩,⟨(R u72 Z398 72),(R u18 Z1306 18),(R Z2324 u111 111),Z3835⟩,⟨Z616,Z1515,Z2699,(R Z3977 u79 79)⟩,⟨Z830,Z1850,Z2989,Z4050⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4148,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1150 u31 31),(R u98 Z2158 98),Z3632⟩,⟨(R u65 Z434 65),(R (R Z1364 u31 31) u59 59),Z2351,Z3874⟩,⟨Z654,(R (R Z1628 u31 31) u64 64),Z2783,Z3997⟩,⟨(R u82 Z910 82),(R u34 Z1917 34),Z3111,Z4068⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4164 u126 126),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1215,(R (R Z2222 u111 111) u123 123),Z3706⟩,⟨Z513,Z1423,(R Z2539 u97 97),Z3934⟩,⟨Z714,(R u98 Z1739 98),(R u63 (R u55 Z2826 55) 63),(R Z4016 u126 126)⟩,⟨Z969,(R u55 Z1968 55),Z3333,Z4093⟩⟩,⟨⟨(R u72 Z288 72),Z1260,Z2257,Z3762⟩,⟨Z565,(R (R Z1469 u31 31) u61 61),(R (R Z2641 u119 119) u123 123),Z3957⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1800 34),(R (R Z2933 u59 59) u61 61),(R Z4033 u126 126)⟩,⟨Z1023,Z2080,Z3467,(R Z4115 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4135 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1115 82),(R u34 Z2125 34),Z3591⟩,⟨(R u72 Z402 72),(R u82 Z1323 82),(R (R Z2328 u111 111) u125 125),Z3848⟩,⟨Z622,Z1540,Z2732,Z3981⟩,⟨(R u18 (R u1 Z840 1) 18),Z1867,Z2995,Z4055⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4152 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1161,Z2166,Z3639⟩,⟨(R u65 Z446 65),(R u95 Z1372 95),(R (R Z2381 u112 112) u126 126),Z3879⟩,⟨(R Z667 u79 79),(R u95 Z1633 95),(R Z2801 u126 126),Z4004⟩,⟨Z917,(R u98 Z1936 98),(R (R Z3122 u123 123) u128 128),Z4073⟩⟩,⟨⟨(R u65 Z226 65),Z1223,Z2228,Z3722⟩,⟨Z524,Z1429,(R u34 (R u18 Z2561 18) 34),Z3938⟩,⟨Z719,Z1746,(R u55 Z2863 55),Z4020⟩,⟨(R u18 Z981 18),(R Z1980 u47 47),Z3412,(R Z4103 u103 103)⟩⟩,⟨⟨Z315,Z1274,Z2269,Z3773⟩,⟨Z593,(R u95 Z1484 95),Z2647,(R Z3963 u79 79)⟩,⟨Z781,(R u34 Z1812 34),Z2946,(R Z4038 u103 103)⟩,⟨Z1058,Z2089,Z3495,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4139 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1126,(R u34 Z2135 34),Z3596⟩,⟨Z406,(R u82 Z1331 82),Z2332,Z3859⟩,⟨Z632,(R u127 (R u95 Z1588 95) 127),(R (R Z2747 u119 119) u125 125),Z3985⟩,⟨(R u82 (R u65 Z866 65) 82),Z1888,(R Z3016 u126 126),Z4059⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4156,(R u72 Z172 72),(R u72 Z172 72)⟩,Z1182,(R (R Z2195 u47 47) u59 59),Z3670⟩,⟨(R u65 Z452 65),Z1398,(R (R Z2456 u47 47) u64 64),Z3922⟩,⟨Z694,(R u34 (R u1 Z1668 1) 34),(R u63 (R u55 Z2811 55) 63),Z4008⟩,⟨Z940,(R u98 Z1943 98),(R (R Z3200 u61 61) u64 64),Z4077⟩⟩,⟨⟨(R u65 Z233 65),(R u72 Z1227 72),Z2233,Z3737⟩,⟨Z531,Z1436,(R u98 (R u82 Z2587 82) 98),Z3944⟩,⟨Z723,Z1769,Z2897,(R Z4025 u112 112)⟩,⟨(R u82 Z998 82),Z2019,Z3439,(R Z4107 u103 103)⟩⟩,⟨⟨(R u72 Z329 72),Z1283,(R (R Z2297 u47 47) u61 61),Z3799⟩,⟨Z605,Z1501,Z2680,(R Z3967 u79 79)⟩,⟨Z789,(R u98 Z1827 98),(R Z2962 u123 123),Z4042⟩,⟨Z1070,Z2096,Z3521,(R Z4123 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4143,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u55 Z1139 55),(R u98 Z2151 98),Z3616⟩,⟨(R u1 Z421 1),Z1341,Z2342,Z3864⟩,⟨Z650,(R u95 (R Z1600 u79 79) 95),Z2753,(R Z3993 u103 103)⟩,⟨(R u82 Z902 82),Z1905,(R (R Z3092 u59 59) u64 64),Z4063⟩⟩,⟨⟨⟨Z194,Z4160,Z194,Z194⟩,Z1197,Z2211,Z3686⟩,⟨Z497,Z1403,Z2488,(R Z3928 u103 103)⟩,⟨Z703,(R u34 (R Z1729 u2 2) 34),(R u63 (R u55 Z2820 55) 63),Z4012⟩,⟨Z961,(R u98 Z1950 98),Z3321,Z4083⟩⟩,⟨⟨Z244,Z1248,Z2241,Z3756⟩,⟨Z554,Z1440,(R u55 Z2613 55),Z3950⟩,⟨Z735,Z1792,(R (R Z2909 u119 119) u128 128),Z4029⟩,⟨(R u82 Z1009 82),Z2064,Z3460,(R Z4111 u103 103)⟩⟩,⟨⟨(R u72 Z385 72),(R u18 Z1297 18),Z2307,Z3817⟩,⟨Z612,Z1508,Z2691,(R (R Z3972 u79 79) u112 112)⟩,⟨Z815,(R u98 Z1837 98),Z2968,Z4046⟩,⟨(R u18 Z1088 18),Z2106,Z3553,Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4132 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1109 82),Z2117,Z3578⟩,⟨(R u72 Z399 72),(R u82 Z1316 82),(R (R Z2325 u111 111) u125 125),Z3837⟩,⟨Z617,Z1516,Z2700,(R Z3978 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1852,Z2990,Z4051⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4149,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1156,(R u98 Z2160 98),Z3633⟩,⟨(R u65 Z437 65),(R (R Z1366 u31 31) u59 59),Z2362,Z3875⟩,⟨Z663,(R (R Z1629 u31 31) u64 64),Z2789,Z3998⟩,⟨(R u82 Z912 82),(R u34 Z1918 34),(R (R Z3118 u123 123) u128 128),Z4069⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4165,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u72 Z1216 72),Z2223,Z3716⟩,⟨Z518,Z1424,(R u34 (R u18 Z2551 18) 34),Z3935⟩,⟨Z716,(R u98 Z1740 98),Z2859,Z4017⟩,⟨Z970,(R u55 Z1970 55),Z3337,Z4095⟩⟩,⟨⟨Z293,Z1265,Z2258,Z3763⟩,⟨Z571,(R (R Z1470 u31 31) u61 61),(R (R Z2642 u119 119) u123 123),Z3958⟩,⟨Z777,(R u34 Z1802 34),(R (R Z2934 u59 59) u61 61),Z4034⟩,⟨Z1038,Z2083,Z3488,Z4116⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4136 u112 112),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1119 82),(R u34 Z2128 34),Z3593⟩,⟨(R u72 Z403 72),(R u82 Z1325 82),Z2329,Z3849⟩,⟨Z628,(R Z1548 u126 126),Z2733,Z3982⟩,⟨(R u82 (R u65 Z859 65) 82),Z1875,Z3001,(R Z4056 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4153,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u95 Z1166 95),Z2170,Z3641⟩,⟨(R u65 Z447 65),(R u95 Z1379 95),Z2448,Z3881⟩,⟨(R Z668 u79 79),(R Z1658 u128 128),(R Z2804 u126 126),Z4005⟩,⟨Z922,(R u98 Z1937 98),Z3196,Z4074⟩⟩,⟨⟨(R u65 Z227 65),(R u72 Z1224 72),Z2229,Z3724⟩,⟨Z525,Z1430,(R u98 (R u82 Z2577 82) 98),(R Z3939 u126 126)⟩,⟨Z720,Z1751,(R u55 Z2865 55),(R Z4022 u103 103)⟩,⟨(R u18 Z983 18),Z2011,Z3417,(R Z4104 u103 103)⟩⟩,⟨⟨Z317,Z1277,(R Z2270 u112 112),Z3774⟩,⟨Z594,(R u95 Z1485 95),Z2670,(R Z3964 u79 79)⟩,⟨Z783,(R u34 Z1813 34),(R (R Z2959 u123 123) u125 125),Z4039⟩,⟨Z1059,Z2091,Z3496,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z4140 u112 112) u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1129,(R u34 Z2137 34),Z3613⟩,⟨(R u1 Z408 1),(R u82 Z1332 82),Z2333,Z3860⟩,⟨Z633,(R u127 (R u95 Z1592 95) 127),(R (R Z2748 u119 119) u125 125),Z3986⟩,⟨(R u18 Z894 18),Z1898,(R Z3017 u126 126),Z4060⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z4157 u126 126),(R u72 Z184 72),(R u72 Z184 72)⟩,Z1184,(R (R Z2196 u47 47) u59 59),Z3680⟩,⟨Z455,Z1399,(R (R Z2458 u47 47) u64 64),Z3923⟩,⟨Z695,(R u34 (R u1 Z1669 1) 34),(R u63 (R u55 Z2814 55) 63),Z4009⟩,⟨Z950,(R u98 Z1944 98),(R (R Z3201 u61 61) u64 64),(R Z4078 u126 126)⟩⟩,⟨⟨(R u65 Z237 65),(R u72 Z1228 72),Z2235,Z3739⟩,⟨Z542,Z1437,Z2594,Z3945⟩,⟨Z725,Z1780,(R (R Z2906 u119 119) u128 128),Z4026⟩,⟨(R u82 Z999 82),(R u72 Z2053 72),Z3445,(R Z4108 u103 103)⟩⟩,⟨⟨(R u72 Z332 72),Z1287,(R (R Z2299 u47 47) u61 61),Z3800⟩,⟨Z606,Z1502,Z2681,(R (R Z3969 u79 79) u103 103)⟩,⟨Z793,(R u98 Z1828 98),(R (R Z2964 u123 123) u125 125),Z4043⟩,⟨Z1076,Z2097,Z3524,(R Z4124 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4144,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u55 Z1142 55),(R u98 Z2152 98),Z3618⟩,⟨(R u1 Z423 1),Z1344,Z2343,Z3866⟩,⟨Z651,Z1606,Z2773,(R Z3994 u103 103)⟩,⟨(R u82 Z903 82),(R u34 Z1906 34),(R (R Z3093 u59 59) u64 64),(R Z4064 u126 126)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4161 u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1200,(R (R Z2217 u111 111) u123 123),Z3697⟩,⟨Z498,Z1404,Z2511,Z3929⟩,⟨Z705,(R u98 Z1735 98),(R u63 (R u55 Z2821 55) 63),Z4013⟩,⟨Z962,Z1955,Z3325,(R Z4085 u112 112)⟩⟩,⟨⟨(R u72 Z275 72),Z1251,Z2242,Z3758⟩,⟨Z558,Z1441,Z2623,Z3951⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1794 u97 97) u103 103),(R (R Z2910 u119 119) u128 128),Z4030⟩,⟨(R u82 Z1011 82),Z2067,Z3462,(R Z4112 u103 103)⟩⟩,⟨⟨(R u72 Z391 72),(R u18 Z1299 18),Z2309,Z3823⟩,⟨Z613,Z1509,Z2692,(R Z3974 u79 79)⟩,⟨(R u72 Z817 72),(R u98 Z1839 98),Z2969,Z4047⟩,⟨(R u18 Z1089 18),Z2109,Z3560,Z4128⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
