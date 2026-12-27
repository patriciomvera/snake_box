import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s2573637 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 136349643374616) (lf 155655) (lf 155655)) (lf 1318945) (lf 7084401006900703232156) (lf 128108608643271)) (node (node (lf 17043571204107) (lf 117661569302606) (lf 17043571204107) (lf 17043571204107)) (lf 1384489) (lf 113813212455051) (lf 1135043461982863572)) (node (lf 7748434236364146507923) (lf 62126769446953) (lf 120410953392339) (lf 3490073)) (node (lf 1269787) (lf 35737953558569) (lf 136903761928345) (lf 3473761))) (node (node (node (lf 13355786375) (lf 100066161770526) (lf 13355786375) (lf 13355786375)) (lf 53330676293661) (lf 696393) (lf 136904835915977)) (node (node (lf 113810124972175) (lf 126458467762266) (lf 113810124972175) (lf 113810124972175)) (lf 8560118009301034123400) (lf 15906513101) (lf 1024059)) (node (lf 47830836371475) (lf 8855301943827363070096) (lf 7852466261) (lf 3211559)) (node (lf 120409073885339) (lf 106115288703129) (lf 120960977551514) (lf 3457393))) (node (node (node (lf 110512261177481) (lf 131953073193006) (lf 110512261177481) (lf 110512261177481)) (lf 106113677893785) (lf 118210990497927) (lf 1657386792527921232)) (node (node (lf 82209907429036952849072136) (lf 1966192) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11879686315) (lf 53331750412365) (lf 1139544861982818492)) (node (lf 118208171532435) (lf 3825639475) (lf 12617969311018801217558) (lf 3522871)) (node (lf 51131384569877) (lf 103916399648939) (lf 121510733455517) (lf 3219847))) (node (node (node (lf 11476885643) (lf 123157785346106) (lf 11476885643) (lf 11476885643)) (lf 10846928735012546469894) (lf 5973286921) (lf 134706483585203)) (node (lf 1812127763) (lf 1360112928808026126) (lf 123709085573265) (lf 3227907)) (node (lf 101715094462613) (lf 1499191) (lf 66526426882073) (lf 3342667)) (node (lf 8117414157133615890572) (lf 68723839311917) (lf 1585320401054597152) (lf 133050571571216)))) (node (node (node (node (lf 1204363) (lf 102265050841116) (lf 1204363) (lf 1204363)) (lf 53328528793629) (lf 35738222010417) (lf 127558852821158)) (node (node (lf 43433863553039) (lf 1687630) (lf 43433863553039) (lf 43433863553039)) (lf 3825606697) (lf 113263389532298) (lf 66527500640313)) (node (lf 86321931657363) (lf 132503030849709) (lf 133605361377491) (lf 3359007)) (node (lf 50029859676187) (lf 35737953542169) (lf 9150593986187843141784) (lf 3162467))) (node (node (node (lf 11208417415) (lf 117658348077086) (lf 11208417415) (lf 11208417415)) (lf 53330676293649) (lf 1745097) (lf 1117024664621465768)) (node (node (lf 113811198697611) (lf 136354072559706) (lf 113811198697611) (lf 113811198697611)) (lf 102816082665643) (lf 1504246261309063238) (lf 2072701)) (node (lf 47832447049751) (lf 133602945179827) (lf 14832804051) (lf 3440943)) (node (lf 120407194820747) (lf 136901614182553) (lf 53332555817045) (lf 3178869))) (node (node (node (lf 1138699) (lf 117659958689846) (lf 1138699) (lf 1138699)) (lf 106113677861009) (lf 127007486173319) (lf 16175177961)) (node (node (lf 114910844559501) (lf 136355548954736) (lf 114910844559501) (lf 114910844559501)) (lf 12685025453) (lf 62127843434513) (lf 2072769)) (node (lf 118209782210711) (lf 7852236853) (lf 119311441748167) (lf 3408193)) (node (lf 103914386186389) (lf 103366643826858) (lf 123709890928797) (lf 85771570872336))) (node (node (node (lf 1155085) (lf 133053390143546) (lf 1155085) (lf 1155085)) (lf 96218610196615) (lf 15638012103) (lf 134156727763122)) (node (lf 5570256915) (lf 96768768688294) (lf 132505178579089) (lf 3318163)) (node (lf 101715094446217) (lf 1396146124410372118) (lf 123709622509781) (lf 3490127)) (node (lf 1288047087694594062) (lf 106115557187757) (lf 15101206689) (lf 86871619387416)))) (node (node (node (node (lf 2617319431) (lf 119857237147676) (lf 2617319431) (lf 2617319431)) (lf 35736342749201) (lf 1441187618644951072) (lf 127008761233574)) (node (node (lf 43433863667727) (lf 119861129461846) (lf 43433863667727) (lf 43433863667727)) (lf 12416524455) (lf 6241787981) (lf 1693419987324829752)) (node (lf 954862087250813074) (lf 106114751783057) (lf 981902380739747986) (lf 3522847)) (node (lf 87421711769747) (lf 106115288719541) (lf 6241869851) (lf 3457383))) (node (node (node (lf 1122313) (lf 1294366) (lf 1122313) (lf 1122313)) (lf 123705863954589) (lf 56630687948871) (lf 139104396091565)) (node (node (lf 113811198828687) (lf 131956428636256) (lf 113811198828687) (lf 113811198828687)) (lf 95669055742090) (lf 114912858267791) (lf 8389500989)) (node (lf 118207768879251) (lf 133603213631667) (lf 16443449557) (lf 3162419)) (node (lf 6862900449933387776138) (lf 9150449853405299277976) (lf 53332555767837) (lf 3252619))) (node (node (node (lf 2885902347) (lf 1490998) (lf 2885902347) (lf 2885902347)) (lf 160532187676712) (lf 1035945575462789254) (lf 1085497268139327664)) (node (lf 7674566190327676371080) (lf 15906349229) (lf 53331750363153) (lf 1974497)) (node (lf 7896026205551489900690) (lf 12148170901) (lf 118761685926086) (lf 3522881)) (node (lf 103914386137229) (lf 102816283967642) (lf 139103053652125) (lf 102264245534736))) (node (node (node (lf 112710479093899) (lf 117660629778496) (lf 112710479093899) (lf 112710479093899)) (lf 127004935774343) (lf 14027399305) (lf 66528306159669)) (node (lf 12013707411) (lf 1450033) (lf 8855378520966094717072) (lf 3482023)) (node (lf 119309428072601) (lf 828762948696850582) (lf 136904298930391) (lf 3359063)) (node (lf 88521357615247) (lf 139100906021045) (lf 1884387) (lf 113259898847256)))) (node (node (node (node (lf 2617434119) (lf 131951865233436) (lf 2617434119) (lf 2617434119)) (lf 35736342732825) (lf 12953526449) (lf 13282160193960348811304)) (node (node (lf 87420906365063) (lf 133055269191766) (lf 87420906365063) (lf 87420906365063)) (lf 11879653513) (lf 14832738507) (lf 16712016057)) (node (lf 30238650343447) (lf 8855301943827497320616) (lf 1744981) (lf 3260709)) (node (lf 102814874558611) (lf 106115288719513) (lf 120410684874907) (lf 3244397))) (node (node (node (lf 92919001325703) (lf 138549069316126) (lf 92919001325703) (lf 92919001325703)) (lf 106113677910161) (lf 118211393167559) (lf 131957301805228)) (node (node (lf 7600842271574581174410) (lf 131956831289446) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 4094009387) (lf 114363102478478) (lf 16980549821)) (node (lf 100615582834823) (lf 1089971177462849682) (lf 16443416725) (lf 3359031)) (node (lf 8043618171440365453450) (lf 4094124059) (lf 123709890977997) (lf 3473785))) (node (node (node (lf 13624254603) (lf 105565599039546) (lf 13624254603) (lf 13624254603)) (lf 12081004712) (lf 4899528713) (lf 7852679219)) (node (lf 7674638256168252833928) (lf 26941189316623) (lf 114912858316945) (lf 3162371)) (node (lf 1253401) (lf 16443187381) (lf 1777753) (lf 3293509)) (node (lf 8117288054694580748428) (lf 35738222026781) (lf 1843297) (lf 123154966773776))) (node (node (node (lf 918820095555379338) (lf 1572928) (lf 918820095555379338) (lf 918820095555379338)) (lf 127005875298439) (lf 8560262142083443769480) (lf 136905641320661)) (node (lf 14161207443) (lf 62126769446959) (lf 1728595) (lf 3326217)) (node (lf 7969822190145161576596) (lf 101167352037526) (lf 136903762043033) (lf 3539287)) (node (lf 87971601793174) (lf 106115557138589) (lf 1612345848116297798) (lf 126454038577176))))) (node (node (node (node (node (lf 141838208024582) (lf 138548666662936) (lf 141838208024582) (lf 141838208024582)) (lf 18144022470681) (lf 9298023808194401697964) (lf 128108608643239)) (node (node (lf 17043571204103) (lf 119860592590926) (lf 17043571204103) (lf 17043571204103)) (lf 3288670247) (lf 120410282221707) (lf 1117027414004367540)) (node (lf 29139004497941) (lf 62126769446929) (lf 133605092925651) (lf 3522841)) (node (lf 17044376608787) (lf 35737953558553) (lf 9150593986187843240136) (lf 3490145))) (node (node (node (lf 10134610055) (lf 102265185058846) (lf 10134610055) (lf 10134610055)) (lf 35736342700049) (lf 696397) (lf 136904835915945)) (node (node (lf 113811198713999) (lf 1785946) (lf 113811198713999) (lf 113811198713999)) (lf 1400875) (lf 15906611405) (lf 942171)) (node (lf 47832446984211) (lf 1466419) (lf 7852499029) (lf 3309863)) (node (lf 102815008776339) (lf 136901614280857) (lf 990912328639266970) (lf 3482023))) (node (node (node (lf 110512261243017) (lf 102266795671606) (lf 110512261243017) (lf 110512261243017)) (lf 123705863938201) (lf 127007083520135) (lf 1657386792527921200)) (node (node (lf 97316511015049) (lf 1982578) (lf 97316511015049) (lf 97316511015049)) (lf 12684992683) (lf 53331750412361) (lf 2072825)) (node (lf 118209782145171) (lf 4094074931) (lf 1540279456911474710) (lf 3277117)) (node (lf 85835946946058649289785356) (lf 103916399648923) (lf 139103053766861) (lf 3416479))) (node (node (node (lf 13624369291) (lf 126456320278586) (lf 13624369291) (lf 13624369291)) (lf 10847144907794660253702) (lf 7047028745) (lf 133605898215603)) (node (lf 3422740499) (lf 97318524510375) (lf 132505178595473) (lf 3260675)) (node (lf 119307280507029) (lf 1396146674501828646) (lf 66526963769429) (lf 3359055)) (node (lf 1302559) (lf 68723839311901) (lf 15101305049) (lf 136349106503696)))) (node (node (node (node (lf 9799024774) (lf 105563585773596) (lf 9799024774) (lf 9799024774)) (lf 18144022437905) (lf 1441187618913452080) (lf 1044962122311188646)) (node (node (lf 25840603750411) (lf 131955220676686) (lf 25840603750411) (lf 25840603750411)) (lf 7046832169) (lf 119860459298954) (lf 1693419988130267224)) (node (lf 99516071190675) (lf 106114751783081) (lf 120410953375891) (lf 3440927)) (node (lf 32437673615379) (lf 66524816023605) (lf 9150593986187708924056) (lf 3342691))) (node (node (node (lf 13355901063) (lf 119857371365406) (lf 13355901063) (lf 13355901063)) (lf 88521357631641) (lf 1745101) (lf 1117024664621220008)) (node (node (lf 96217938911367) (lf 138553095848026) (lf 96217938911367) (lf 96217938911367)) (lf 96218878664843) (lf 1504246261309063182) (lf 8389566557)) (node (lf 47832446984199) (lf 102816485367955) (lf 16443416787) (lf 3457327)) (node (lf 120409073901723) (lf 9150449853405433594024) (lf 68725987057755) (lf 3277173))) (node (node (node (lf 1812062219) (lf 119858981978166) (lf 1812062219) (lf 1812062219)) (lf 8265006124671624773784) (lf 127008023044231) (lf 16175145169)) (node (node (lf 114910844559497) (lf 138554572243056) (lf 114910844559497) (lf 114910844559497)) (lf 11879686285) (lf 62128917192781) (lf 2040049)) (node (lf 118209782145159) (lf 7852171285) (lf 119311441748119) (lf 3440961)) (node (lf 121506572230805) (lf 103366643826842) (lf 123709890863261) (lf 86871082516496))) (node (node (node (lf 24740957888523) (lf 136351925076026) (lf 24740957888523) (lf 24740957888523)) (lf 127005338443943) (lf 13490512009) (lf 133605831098546)) (node (lf 5570453523) (lf 96768768688270) (lf 132506252353737) (lf 3326211)) (node (lf 119307280490633) (lf 101717107957911) (lf 136903762043093) (lf 3539279)) (node (lf 1288047087694561294) (lf 106115557187741) (lf 1013430876934635680) (lf 100065759117336)))) (node (node (node (node (lf 1543626759) (lf 123155772080156) (lf 1543626759) (lf 1543626759)) (lf 53328528793617) (lf 12953559225) (lf 1908841)) (node (node (lf 87420906365067) (lf 123159664394326) (lf 87420906365067) (lf 87420906365067)) (lf 11342766217) (lf 7315529805) (lf 16712114393)) (node (lf 954862087519248530) (lf 132503030849681) (lf 1089988771796639890) (lf 3178789)) (node (lf 87421711769739) (lf 101717107974297) (lf 6107586587) (lf 3211625))) (node (node (node (lf 9740205152083657170950) (lf 131951999451166) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 88521357598865) (lf 12027664488512367419398) (lf 139104127393965)) (node (node (lf 6420178585566483398790) (lf 136354475212896) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 102266125508746) (lf 113813078204559) (lf 8389369917)) (node (lf 87421443301511) (lf 133602945163411) (lf 14564368533) (lf 3277107)) (node (lf 8043492070650799079562) (lf 1531963) (lf 53332555702301) (lf 3375481))) (node (node (node (lf 9597722763) (lf 131953610063926) (lf 9597722763) (lf 9597722763)) (lf 1417385) (lf 1646665) (lf 1990771)) (node (lf 7674638247921714299016) (lf 15906218125) (lf 62128917192721) (lf 1974465)) (node (lf 7896026202252887867526) (lf 16443154611) (lf 118761685926038) (lf 3547567)) (node (lf 121506572181645) (lf 1548349) (lf 9298167940976811344076) (lf 105562780467216))) (node (node (node (lf 95118293082253) (lf 119859653066816) (lf 95118293082253) (lf 95118293082253)) (lf 100617059360903) (lf 15638143177) (lf 66528305913909)) (node (lf 14161191059) (lf 35737416622125) (lf 8855446076609906966672) (lf 3514795)) (node (lf 119309428007049) (lf 101167352135846) (lf 123709622509721) (lf 3424599)) (node (lf 87421577519247) (lf 103916399599773) (lf 1982691) (lf 117657945423896)))) (node (node (node (node (lf 9597689991) (lf 136349911810076) (lf 9597689991) (lf 9597689991)) (lf 53328528777241) (lf 12953526433) (lf 13282196222757367775272)) (node (node (lf 96216999387271) (lf 136353804124246) (lf 96216999387271) (lf 96216999387271)) (lf 15637815465) (lf 15906480331) (lf 1121530463204868280)) (node (lf 47830836387863) (lf 8855234388183685070992) (lf 6241820755) (lf 3309861)) (node (lf 120407060603027) (lf 136902151184567) (lf 120960977617098) (lf 3285391))) (node (node (node (lf 110511187370119) (lf 105564793733166) (lf 110511187370119) (lf 110511187370119)) (lf 123705863954577) (lf 127007486189767) (lf 138554371571884)) (node (node (lf 7600842271574581174406) (lf 133056342933606) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 4094042157) (lf 114363102445710) (lf 16980353213)) (node (lf 118207768879239) (lf 1089973376486105234) (lf 9003002018649834406036) (lf 3424567)) (node (lf 8043618172539877081226) (lf 3959840811) (lf 139103322218715) (lf 3506553))) (node (node (node (lf 10403045515) (lf 113262180548666) (lf 10403045515) (lf 10403045515)) (lf 1368103) (lf 5973352521) (lf 7718199347)) (node (lf 1204243) (lf 1360113478899417126) (lf 123709085573321) (lf 3187075)) (node (lf 84628054252200188107210772) (lf 12685058197) (lf 53332287348809) (lf 3342661)) (node (lf 8117414157133615939732) (lf 68723839311931) (lf 1585320401323098192) (lf 126453501706256))) (node (node (node (lf 918828891648401546) (lf 131954281152576) (lf 918828891648401546) (lf 918828891648401546)) (lf 819750800968704134) (lf 1663051) (lf 136905641320629)) (node (lf 12013756563) (lf 62125695688721) (lf 50033618231379) (lf 3457297)) (node (lf 7969822186296669536392) (lf 100617260679318) (lf 123709622493337) (lf 3318163)) (node (lf 87971601793166) (lf 106115557073053) (lf 1612345848116297766) (lf 1245208))))) (node (node (node (node (node (lf 1138823) (lf 86871887822876) (lf 1138823) (lf 1138823)) (lf 18144022470673) (lf 9298023808193998979228) (lf 127008828350631)) (node (node (lf 25840603766799) (lf 123159127523406) (lf 25840603766799) (lf 25840603766799)) (lf 3825541159) (lf 120410416439435) (lf 1135043461982617780)) (node (lf 46731190542357) (lf 106114751783085) (lf 118211795902611) (lf 3244315)) (node (lf 17044376608779) (lf 66524816023607) (lf 8265118743802991411352) (lf 3514795))) (node (node (node (lf 11208351879) (lf 105563719991326) (lf 11208351879) (lf 11208351879)) (lf 53328528744465) (lf 178126521466952) (lf 128108608430249)) (node (node (lf 96217938911371) (lf 131956025983066) (lf 96217938911371) (lf 96217938911371)) (lf 32438747504683) (lf 8707854109071898132620) (lf 942139)) (node (lf 30238650327047) (lf 11289920815357093109778) (lf 7852433429) (lf 3162411)) (node (lf 120407194820755) (lf 106115288604825) (lf 120410617757850) (lf 3506545))) (node (node (node (lf 900812294115631238) (lf 105565330604086) (lf 900812294115631238) (lf 900812294115631238)) (lf 106113677893777) (lf 127008023109831) (lf 1657386792527724592)) (node (node (lf 114908697059465) (lf 2031736) (lf 114908697059465) (lf 114908697059465)) (lf 11611234445) (lf 62128917192783) (lf 2072817)) (node (lf 100615985488007) (lf 7852171315) (lf 1540279456911376406) (lf 3350935)) (node (lf 88521223397525) (lf 103916399583387) (lf 121510733389981) (lf 3383707))) (node (node (node (lf 13624500363) (lf 1523770) (lf 13624500363) (lf 13624500363)) (lf 10847144912192706764806) (lf 14027399367) (lf 134156727894226)) (node (lf 5570224147) (lf 96218744414351) (lf 132506252353741) (lf 3285391)) (node (lf 119307817394327) (lf 1396146674501828630) (lf 66526963769417) (lf 3440975)) (node (lf 17044242358287) (lf 95509714816837451367415836) (lf 15101305041) (lf 138548129792016)))) (node (node (node (node (lf 1105927) (lf 113260167282716) (lf 1105927) (lf 1105927)) (lf 35736342749209) (lf 1441187618913452064) (lf 1044962122311188646)) (node (node (lf 43432789794827) (lf 136353267253326) (lf 43432789794827) (lf 43432789794827)) (lf 7046897705) (lf 119860593516682) (lf 1693419988130267192)) (node (lf 99516339658901) (lf 97318524493969) (lf 133605092909203) (lf 3473695)) (node (lf 32437673615371) (lf 66524816023593) (lf 1794139) (lf 3359079))) (node (node (node (lf 13356032135) (lf 123155906297886) (lf 13356032135) (lf 13356032135)) (lf 88521357631633) (lf 14228750536) (lf 1941613)) (node (node (lf 113810124955783) (lf 126458870415456) (lf 113810124955783) (lf 113810124955783)) (lf 102815948431499) (lf 1504246261309030414) (lf 8389566525)) (node (lf 87421443301523) (lf 133603213615283) (lf 14295916693) (lf 3506479)) (node (lf 120409073868947) (lf 9150449853405433594008) (lf 53332555816989) (lf 3309941))) (node (node (node (lf 2885804043) (lf 123157516910646) (lf 2885804043) (lf 2885804043)) (lf 8265006124671624773776) (lf 963883583378350214) (lf 16175145137)) (node (node (lf 114910844690577) (lf 138554706460786) (lf 114910844690577) (lf 114910844690577)) (lf 15906250925) (lf 53331750395921) (lf 2040033)) (node (lf 6715326495144419672198) (lf 12416622771) (lf 119311441649815) (lf 3473729)) (node (lf 121506572230797) (lf 103366643761306) (lf 139103322218653) (lf 95667175669776))) (node (node (node (lf 86321394720907) (lf 138550948364346) (lf 86321394720907) (lf 86321394720907)) (lf 100616656707719) (lf 14564335817) (lf 2007157)) (node (lf 10134659219) (lf 96768768655502) (lf 123709085524113) (lf 3350935)) (node (lf 119309428007061) (lf 101717107859607) (lf 119311441764505) (lf 3277139)) (node (lf 1288046537603203086) (lf 139101174472891) (lf 1859683) (lf 102264782405656)))) (node (node (node (node (lf 2617368583) (lf 126454307012636) (lf 2617368583) (lf 2617368583)) (lf 53330676293663) (lf 12953559217) (lf 66528037642343)) (node (node (lf 96216999387275) (lf 126458199326806) (lf 96216999387275) (lf 96216999387275)) (lf 15637749927) (lf 7315628109) (lf 16712114361)) (node (lf 1237015) (lf 106114751766673) (lf 1089990970819895442) (lf 3195173)) (node (lf 102815008792731) (lf 136901614297269) (lf 121510733439179) (lf 3342697))) (node (node (node (lf 84122371432583) (lf 133051511095326) (lf 84122371432583) (lf 84122371432583)) (lf 106113677910169) (lf 12027736546106405347334) (lf 138554573168844)) (node (node (lf 7600770206283894702214) (lf 138553498501216) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 102266259726474) (lf 114363102478534) (lf 16980549869)) (node (lf 100615985504407) (lf 133603213598867) (lf 16443482325) (lf 3309875)) (node (lf 8043618172539944263826) (lf 4094124083) (lf 68725987057693) (lf 3424633))) (node (node (node (lf 10403029131) (lf 136351656640566) (lf 10403029131) (lf 10403029131)) (lf 1482921) (lf 5436416071) (lf 7852679267)) (node (lf 7674638256168252850316) (lf 8707709976289488486540) (lf 123709085573325) (lf 1843393)) (node (lf 7896026205551489900678) (lf 12685090997) (lf 118761685827734) (lf 3178821)) (node (lf 121508719730837) (lf 35738222026805) (lf 8265136760400524181660) (lf 113259361976336))) (node (node (node (lf 112710479126669) (lf 123158187999296) (lf 112710479126669) (lf 112710479126669)) (lf 127005875364007) (lf 14564270217) (lf 13724936101522781667380)) (node (lf 10403111059) (lf 35737416622121) (lf 8855446076609906933904) (lf 3547567)) (node (lf 6789122479188201341064) (lf 101167352135830) (lf 136903762043081) (lf 3473751)) (node (lf 720663361889681550) (lf 139100906021037) (lf 1892455) (lf 119856968712216)))) (node (node (node (node (lf 10134560903) (lf 138548935098396) (lf 10134560903) (lf 10134560903)) (lf 35736342732817) (lf 12953460897) (lf 132506789404873)) (node (node (lf 113809185431687) (lf 138552827412566) (lf 113809185431687) (lf 113809185431687)) (lf 12416524425) (lf 13758980237) (lf 1024115)) (node (lf 47832447000599) (lf 8855301943827497320592) (lf 7852433491) (lf 3326245)) (node (lf 102814874558603) (lf 101717107875993) (lf 990912328639266970) (lf 3375473))) (node (node (node (lf 92919001391241) (lf 119858445107246) (lf 92919001391241) (lf 92919001391241)) (lf 123708011454623) (lf 113812943986823) (lf 1974385)) (node (node (lf 7600842271574514024582) (lf 136354877866086) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 7315267629) (lf 113813011087502) (lf 139104664395965)) (node (lf 118209782161559) (lf 1089973376620322962) (lf 1761367) (lf 3473719)) (node (lf 1286173) (lf 3959840795) (lf 123709890977949) (lf 3539321))) (node (node (node (lf 11476787339) (lf 117660227125306) (lf 11476787339) (lf 11476787339)) (lf 30239724216359) (lf 7047094345) (lf 134706483716307)) (node (lf 1812111379) (lf 1360113478899417102) (lf 132505178595529) (lf 3195139)) (node (lf 84628054252200188107210760) (lf 16443220149) (lf 66526963769431) (lf 3211591)) (node (lf 8117414157133615939724) (lf 35738221977629) (lf 1585320401323098144) (lf 1179664))) (node (node (node (lf 918828892453707914) (lf 136352327729216) (lf 918828892453707914) (lf 918828892453707914)) (lf 1035923583082487942) (lf 1486237360156401674) (lf 139104664576213)) (node (lf 14161240211) (lf 62126769446957) (lf 47834460741651) (lf 3326229)) (node (lf 7969822190145161576584) (lf 1515577) (lf 136903762026649) (lf 3375457)) (node (lf 87971601760398) (lf 139101174472861) (lf 1612345848116068390) (lf 131951596797976))))) (node (node (node (node (node (lf 1204359) (lf 100066027552796) (lf 1204359) (lf 1204359)) (lf 35736342749213) (lf 1581121) (lf 127558852821190)) (node (node (lf 43432789811215) (lf 126457662455886) (lf 43432789811215) (lf 43432789811215)) (lf 2751782921) (lf 119860593524939) (lf 2039929)) (node (lf 10182981059645284720658) (lf 97318524526737) (lf 133605361361107) (lf 3391773)) (node (lf 32437673631771) (lf 66524279136281) (lf 9150593986187843240088) (lf 3539297))) (node (node (node (lf 13355835527) (lf 113260301500446) (lf 13355835527) (lf 13355835527)) (lf 53330676293657) (lf 1679561) (lf 132506789159081)) (node (node (lf 113810124955787) (lf 133055537627226) (lf 113810124955787) (lf 113810124955787)) (lf 1342104577746755594) (lf 1695823) (lf 745531)) (node (lf 47830836371463) (lf 102816619602099) (lf 14564368595) (lf 3359023)) (node (lf 102815008776331) (lf 136902151184537) (lf 1810525) (lf 3539313))) (node (node (node (lf 900812294652502150) (lf 113261912113206) (lf 900812294652502150) (lf 900812294652502150)) (lf 123705863938193) (lf 118211393151111) (lf 1657386792259289136)) (node (node (lf 97316510998665) (lf 2064508) (lf 97316510998665) (lf 97316510998665)) (lf 15906218155) (lf 53331750412305) (lf 2072801)) (node (lf 118208171532423) (lf 4094107701) (lf 1540278906820018198) (lf 3375425)) (node (lf 121506840682651) (lf 102816351084699) (lf 139103053766813) (lf 83572547584016))) (node (node (node (lf 7453250302387237781643) (lf 131953878499386) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 100617059377319) (lf 14564270279) (lf 134156727894194)) (node (lf 3422773267) (lf 792729753094504590) (lf 123709085556881) (lf 3293443)) (node (lf 101715094462601) (lf 1396146674501730326) (lf 66526963769369) (lf 3457359)) (node (lf 1288047087694594070) (lf 106115557187765) (lf 15101304993) (lf 85772107743256)))) (node (node (node (node (lf 1006706695) (lf 117658213859356) (lf 1006706695) (lf 1006706695)) (lf 53328528793625) (lf 1441187618913386528) (lf 127558852591782)) (node (node (lf 25840603750407) (lf 138552290541646) (lf 25840603750407) (lf 25840603750407)) (lf 11879653543) (lf 1679437) (lf 1693419988130136120)) (node (lf 117108525703317) (lf 132503030849705) (lf 133605361344659) (lf 3490079)) (node (lf 85232590957988797898440714) (lf 66524816023577) (lf 6241869907) (lf 3424615))) (node (node (node (lf 7305658333200028598407) (lf 126454441230366) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106113677910173) (lf 1630279) (lf 1639378441399271468)) (node (node (lf 113811198697607) (lf 1835104) (lf 113811198697607) (lf 113811198697607)) (lf 102816082649227) (lf 1504245711217672206) (lf 8389501021)) (node (lf 100615582834835) (lf 102816619585683) (lf 14832836821) (lf 3522863)) (node (lf 120409073868939) (lf 9150449853405433495704) (lf 68725718605853) (lf 3342709))) (node (node (node (lf 5033287691) (lf 126456051843126) (lf 5033287691) (lf 5033287691)) (lf 8265006124671490523280) (lf 1035941177416278150) (lf 16174948529)) (node (node (lf 6493974569610265067656) (lf 138555109113976) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12684992653) (lf 62128917192777) (lf 2040001)) (node (lf 7895918115861830975622) (lf 12685058227) (lf 118211661586583) (lf 3506497)) (node (lf 121508719763613) (lf 846779546229620890) (lf 139103053717661) (lf 100065222246416))) (node (node (node (lf 95118293049483) (lf 113262583201856) (lf 95118293049483) (lf 95118293049483)) (lf 127005875314855) (lf 15638077641) (lf 66528306159701)) (node (lf 10403094675) (lf 96218677297294) (lf 132505178546321) (lf 3449251)) (node (lf 101715631349897) (lf 100617327796375) (lf 123709622509769) (lf 3342675)) (node (lf 88521357615255) (lf 103916399665309) (lf 23757471843) (lf 105563317338136)))) (node (node (node (node (lf 4764852231) (lf 1277980) (lf 4764852231) (lf 4764852231)) (lf 18143888220177) (lf 12953559201) (lf 66528037642313)) (node (node (lf 113809185431691) (lf 1753174) (lf 113809185431691) (lf 113809185431691)) (lf 12416589993) (lf 14027432139) (lf 16712016089)) (node (lf 17044108140563) (lf 106114751733905) (lf 1089990970954113170) (lf 3227941)) (node (lf 120407194837147) (lf 106115288719529) (lf 121510733439131) (lf 3178861))) (node (node (node (lf 110510650499207) (lf 136350046027806) (lf 110510650499207) (lf 110510650499207)) (lf 123705863954585) (lf 12027736550504451858438) (lf 138554573168812)) (node (node (lf 7600842263877932630150) (lf 1884262) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1417261) (lf 936862535504150670) (lf 16980549853)) (node (lf 118208171548823) (lf 837769598330101906) (lf 14832803989) (lf 3326259)) (node (lf 8043618172539944263818) (lf 4094124075) (lf 123709890978005) (lf 3449251))) (node (node (node (lf 11476770955) (lf 138550679928886) (lf 11476770955) (lf 11476770955)) (lf 1482925) (lf 5973286983) (lf 7852679251)) (node (lf 7674638256168252850312) (lf 1433647) (lf 132505178595533) (lf 1135043461647171776)) (node (lf 7896026205551422750854) (lf 12416622741) (lf 118211594469526) (lf 3195205)) (node (lf 6936696433977169445004) (lf 35738222026797) (lf 9298167940976408625308) (lf 119856431841296))) (node (node (node (lf 774704907479523466) (lf 126456722931776) (lf 774704907479523466) (lf 774704907479523466)) (lf 127005338427527) (lf 15638012041) (lf 139104933028083)) (node (lf 12013723795) (lf 35737416622097) (lf 8855446076609772716176) (lf 3383707)) (node (lf 7969714099905612644488) (lf 828762948696850582) (lf 119311441666201) (lf 3490135)) (node (lf 720663361889681550) (lf 139100906021021) (lf 57731273252903) (lf 123155503644696)))) (node (node (node (node (lf 11208302727) (lf 95668115193886) (lf 11208302727) (lf 11208302727)) (lf 53328528777233) (lf 869298094524989600) (lf 132506789404841)) (node (node (lf 96217938927759) (lf 123159932829786) (lf 96217938927759) (lf 96217938927759)) (lf 15637881001) (lf 14832771277) (lf 1024091)) (node (lf 30238650327059) (lf 8855301943827497287824) (lf 6241853525) (lf 3162407)) (node (lf 120407060603019) (lf 136901614297257) (lf 120960977617050) (lf 3441009))) (node (node (node (lf 110511187435657) (lf 1425454) (lf 110511187435657) (lf 110511187435657)) (lf 88521223381137) (lf 127008023060679) (lf 62129454063665)) (node (node (lf 82209907429036952849072140) (lf 138553901154406) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 7315365933) (lf 1712209) (lf 139104127525053)) (node (lf 100615985488019) (lf 1482805) (lf 1540279456911474758) (lf 3506487)) (node (lf 33537051025429) (lf 3959775259) (lf 139103053766869) (lf 3187075))) (node (node (node (lf 13624270987) (lf 119859250413626) (lf 13624270987) (lf 13624270987)) (lf 56628540203047) (lf 7047159881) (lf 134706483716275)) (node (lf 3422724115) (lf 1360113478899384334) (lf 114912858284177) (lf 3219847)) (node (lf 84122774184073) (lf 9002857885867424759956) (lf 53332287348761) (lf 3342663)) (node (lf 8117414155484147122316) (lf 35738221912093) (lf 1585320401323032608) (lf 131951059927056))) (node (node (node (lf 1171471) (lf 138551351017536) (lf 1171471) (lf 1171471)) (lf 1035927981128999046) (lf 120410416455883) (lf 139104664576181)) (node (lf 14161436819) (lf 35737416572945) (lf 12470512453668838203410) (lf 3424537)) (node (lf 7969822190145161560200) (lf 35737953558581) (lf 123709622395033) (lf 3440993)) (node (lf 87421510402190) (lf 139100905906333) (lf 1612345298024710182) (lf 133051108442136))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20ee17d83031075 0x20ec3e682f90fa5 0x191c15e862e8f9b 0x131425442bd8c82) (w 0x2346236842c9077 0x234e25e84650971 0xb7246ac7cd0c8d 0x1f143c648d7810a)) (q (w 0x236e3e2870891b3 0x237e0f388dd8e8e 0x238645686151165 0x1d1a471c5670ff1) (w 0x159c3fe48e58f8a 0x1ee2473c8c91162 0x1ee63c8868d0de2 0x22b23a8c6f50ea1))) (q (q (w 0x1d3a471c8bd11c6 0x23a638784110de6 0x1ed2475c1810795 0x23be3a588ed8f6e) (w 0x11b42c548f18d1a 0x23d62bb842c91e7 0x1dfa47bc7c50e4d 0x178447cc7b50f6e)) (q (w 0x178247ec68f11f7 0xc0c32348ff842a 0x23fc41787cb0c2a 0x1a2a480c77f0f3e) (w 0x236c3be49038c2a 0x23fc483c1eb120b 0x28c17c881e9213 0x1e7c48088ff0c8e)))) (q (q (q (w 0x240c3da86ef0efe 0x23b4481481f8c2a 0x1f143be49019202 0x243646c87b29217) (w 0x243e30a89030bf2 0x244634788ef0821 0x1c9a3c8c6f10f21 0x1ee42fd491391ca)) (q (w 0x12fc2b388fe8f73 0x52425a87fb1062 0x207a48ac54f027a 0x1564005827d014a) (w 0x12d42aa8025097e 0xa442fe842f097a 0x17d41bd837504b6 0x89c0f549178c2a))) (q (q (w 0x12f43fd883100fe 0x4542a7813d0292 0x245e384878d122e 0x1a3448cc37d06e9) (w 0x1bdc3be87b3122a 0x18aa48ac615122e 0x12d4137891788de 0x22dc22286110c0e)) (q (w 0x1b14460866d122a 0x1b1c45786c3118a 0x246e14a862a922b 0x184430384b508de) (w 0x247636286c3088a 0x27405784bf11a9 0x2c22384bd096a 0x21941e483cb00c2))))) (q (q (q (q (w 0x1ed4377879f0d4e 0x245442883850d1a 0x1b24336866b0a1a 0x1b0c46286150d72) (w 0x230444b891d116e 0x12fc40f49158d8a 0x1564236858b026e 0x15442ab84bd096a)) (q (w 0x1fec09e8850903f 0x15642b383850aa6 0x247e30a89030d1a 0x16a441882150bb9) (w 0x1f7421280a10ac6 0x12fc26984cf0972 0x1b6c3aa8797057a 0x1e7c2fc85ef0f12))) (q (q (w 0x1bdc377878d0efe 0x123c48f87b30f6a 0x207c2178439085a 0x194c33689150cc2) (w 0x1b1c457867d0d52 0x22dc36188c50c2a 0x1b144608897123a 0x16a6284859a857b)) (q (w 0x225c35b82bd1146 0x1e3601184ba857b 0x10e42a8855708da 0x11fc07d842d0016) (w 0x2a3cbc59f090a 0x207e011879f80be 0x12ec48ac49711a1 0x155c07b881f123b)))) (q (q (q (w 0x1a9c432491f8aa2 0x120400583351243 0x247c21c8447085a 0x1adc33587971146) (w 0x1e5e15e88970cfa 0x247e21684810015 0x22da491c439088e 0x18442ac84d31202)) (q (w 0x2b401285550fba 0x2c25d8023013a 0x2482480c481092e 0x122c03189258796) (w 0x198445189231202 0xaf43cb85090a1a 0x230433e86b90cda 0x22bc36188c50d8a))) (q (q (w 0x122a15ec8970d8e 0x3d42c5859f084e 0x12ec02f881f0262 0x1e5e2ab8551122a) (w 0x1f7441882291211 0x10b42c584d9026e 0x12d403f84bf08da 0x156408a8797097a)) (q (w 0x197422285510aae 0x22bc44b82bd0be2 0x19f435b86c70d86 0x9d416f883e857b) (w 0x184c428860f04b6 0x1a3c34588b7070a 0x1bbc39387b51206 0x17843be877f0dee)))))) (q (q (q (q (q (w 0x10b23cbc2290606 0x1f7440fc4d909be 0x12d403f84bf0f2e 0x942480c66d097a) (w 0x9bc38d8259056e 0x21443ac83790dd2 0xe141c58617084a 0x45445b828d06fa)) (q (w 0x240c347868b09f6 0x1dc43da853f0a8a 0x1df43bf86f70dde 0x13643ee82290bc2) (w 0x12fc232842d091e 0xade217855d0cda 0x10ec26cc4a50859 0x240c05f88b700d2))) (q (q (w 0x1bbc37887b50df6 0xc0c2f0877f0f02 0x14fa034c66d0452 0x1c243b881e90b26) (w 0x23fc3be86f7017f 0x1f740508831042a 0x1fc217855d00d2 0x1ba6199837480d3)) (q (w 0xe143fd8851025e 0x1044484c37d071e 0x85405f86f70e8e 0x20fc418800b05f2) (w 0x1f7405180a1012e 0x1fc013806909a6 0x240421782b70972 0x1adc35a859b1146)))) (q (q (q (w 0x1b14460867f0cfa 0x22bc36188c50aba 0x782034c2bd0d8e 0x120424e800b0212) (w 0x11243fd823f085a 0xe3c3ee88170876 0x1a3c26985ad116e 0x1ecc2f085dd1206)) (q (w 0x214205fc66d0efa 0xade1be83850dd2 0xccc335860506f5 0x1dfc2c785dc8d6b) (w 0xadc34787b50dde 0x112421684810016 0x17bc48788b70876 0x10943aa86db0f12))) (q (q (w 0x194c33684cf0996 0x112448f4481885e 0x1a3c45b82b70876 0x1dfc37787b51206) (w 0x13ec08a84810bc2 0x1bdc3b8853f0a8a 0x1ae435b866d017e 0x157436288c10cfa)) (q (w 0x1b1c45786c3118a 0x2fe2178069057a 0x17c400580fb0cd5 0x11fc216843b087a) (w 0x2a240c59f090a 0x64401584fb80c6 0x20c440b81fd03f6 0x2fc10082150442))))) (q (q (q (q (w 0x1adc25984811146 0x1a436388af0cfa 0x1f742698796817f 0x2142240c07f013a) (w 0x22dc1c2860f04f2 0x1bbc3da89030d1e 0x1f7411485e10efe 0x125c21684df08de)) (q (w 0x19b424084bb097e 0x228c1e689208903 0x12ce242806300ca 0xadc47f88f90d1d) (w 0x167c0d280f51062 0x1ba625f84970916 0x7ac3478115056d 0x1bdc37787090f6a))) (q (q (w 0x85447f877d0efe 0x1e5c3ee80a11062 0x242448842b780fe 0x20fc41882f9042a) (w 0x134c3ee80a30142 0x2c37484bb056e 0x1a405f84810966 0x19f435c86b70cda)) (q (w 0x23142ae86c51182 0xaf436388af0d86 0x3f449288a280d3 0x1a433086b90a1e) (w 0xade2408900817f 0x1ddc48186f30f75 0x10bc224853f116e 0xade2ae866d056e)))) (q (q (q (w 0x12fc37b877d0bc1 0x20c425c8771042a 0x10bc0d4805b0a7e 0x2c24289010b42) (w 0x13e405f8511056e 0x2314457855d00d2 0x1b1c36286c31182 0xaf429e867d0d6e)) (q (w 0x2fe37a871080d3 0x18bc38b87b10f31 0xaf612f82da856f 0x2062240c2f90821) (w 0x1c32259c8a50b5a 0xf2a317c72b0f46 0xdd2374c3350346 0x1a443c4709822a))) (q (q (w 0x4ec2aa40698d92 0x1c5e0d2859e8e23 0x16823c4c91d0979 0x1e5e24284bd00b6) (w 0x9bc307829f06e5 0x1ed630a88d48f33 0x235610a82110fb1 0x1fcc2d6822b101d)) (q (w 0x177c2ae85671122 0x191a407c2010bc2 0x1e7420885e10d12 0x183a344c7470efa) (w 0xcd4005490184ee 0x1cc63df87309213 0xd8a487c14903fd 0x14c43324911870a))))))) (q (q (q (q (q (q (w 0x1a1248ec5030aa6 0x11b42aa491f86b2 0x18bc0f4492188ca 0x7a41e988ea9247) (w 0x1bc43a3870d081a 0x1c9e393872b0dee 0x7f2492c34d066d 0x1c6412849278836)) (q (w 0xff40ee49298dca 0x245629389149257 0x19a2496c2750c11 0x23740f5492f8cee) (w 0xe8412c4931881e 0x24d6157800a9267 0x7e249bc13703f9 0x2c40fd4939826e))) (q (q (w 0x24f6052800a9277 0x1e0a49fc39d02e9 0x250e3a789418f0a 0x1e8c3b349458bbe) (w 0x251e2c0817e8ecf 0x1da639687850ed1 0x177a377c6ef0e75 0x674005473b920a)) (q (w 0x1a7c43649498332 0x2514207494b90be 0x1094376875a929b 0x136c216494f8e3a) (w 0x254e22284b492a3 0x2a4a8c5b912a1 0xe9449949558a16 0x170c23f85a09267)))) (q (q (q (w 0x23d62b688f492af 0x1caa4acc5090aa1 0x1d3416f872b8de2 0x2576053800a92b7) (w 0x6d60db80090369 0x2a0dbc4d50859 0x25860d2895f8352 0x1a3a4b1c7c50e71)) (q (w 0x258c3a3496591de 0x1cfa4b4c36712cf 0x1c3c1b3896b8de6 0x1dce3db877292db) (w 0x25c62a2896f8e16 0x1ecc4b9c7c50ee1 0x25de377870a92eb 0x25e6387896b06d1))) (q (q (w 0x1cba4bdc0f502ad 0x9d41bd46f58dea 0x25f62e1842c8e5f 0x2134424855d10a9) (w 0x26064b9877c92ff 0x962379c6f30e1d 0x23943b8470f8536 0x21d41c288b28ee3)) (q (w 0xc2c12c48e5909a 0x69c05381fa9307 0x261e1828258930b 0x1cca4c4c0b105d5) (w 0x1b9638c83250dca 0x1c7238cc7550849 0x2a376c2510dda 0x1cce0d3871d8346))))) (q (q (q (q (w 0x7ea3aac4850b41 0x4b40fc498b814a 0x261a4c7c1a3131b 0xf9c12c49878616) (w 0x1b7c38a82509323 0xf2c03083c88dbf 0xb7c47b877c8e2b 0x26564a1840e9327)) (q (w 0x154a4cbc1ab03fd 0x126424449998a16 0x69c05281fe9337 0x267e05881fe933b) (w 0x2a15bc2b704a1 0xcbc00549a1890a 0x26964ad840e9347 0x2a4d3c1a503f1))) (q (q (w 0x1f143b149a9834a 0x12b43e2c77d0ec7 0x26b63b3870c9357 0x183a4d7c26704b1) (w 0x44a4d8c26b0c3e 0x26ce1ad853703aa 0x12ec25a805f0165 0x26de35388a2936b)) (q (w 0x1edc3b249b990ca 0x26ee242859a8ecb 0xbba4dec2750c1d 0xf6440e49bf84ea) (w 0xf6440a43db87b6 0xabc17749c190c6 0x205c1f188c69387 0x271e30a85fc938b)))) (q (q (q (w 0x44a474c8e903d5 0x72e07785370396 0x7624e4c3510225 0x62444f49cb8b8a) (w 0xabc17549cd9026 0x7aa4e8c0a9139f 0x154a4e9c2df0c5e 0x2052282c56d0a0a)) (q (w 0x2756431882f030e 0x275e1f383270791 0x2766097832f06e9 0x227a4edc6f10f41) (w 0x16be40988b50b5e 0x2776214842b09ed 0xeb24efc4490975 0xce21d6c3af04aa))) (q (q (w 0xebe1e483cd01f6 0x7e24f0c4970915 0x279609b89e38456 0x279e12982570755) (w 0x266e2cf899b0b49 0x111c01749e98162 0x27b6280842c93d7 0x11e24f7c0ad12b9)) (q (w 0x1ecc34849f1853e 0x51c0a0800a93e7 0x27de25f84ba93eb 0x257e07a814712bd) (w 0x27e61a683550795 0xbbc154829704b1 0xb0c15849fb85da 0x1b624fec3cb07a2)))))) (q (q (q (q (q (w 0x94400187130f7e 0x1ccc04c87d693ff 0x159c3474a018356 0x2816058883e9407) (w 0x112299c5330225 0xe1443c4a0788ea 0x244c2074a09918a 0x1b640014a0b85ba)) (q (w 0x119422846d98db6 0x51409f800a8db7 0x1bdc39c8364941b 0x283e01584ba8def) (w 0x1b6e25e86db0971 0xbbc17682c10565 0x284e29485d69423 0x28561c183851001))) (q (q (w 0x10b250bc1ab0b3d 0x3d40054a1989ba 0x28761c3868e9437 0x7f2501c3871405) (w 0xe142084a1f815a 0x1bc6378874c9443 0x27ae147829913d5 0x1044378c6f10f41)) (q (w 0x288e1c288248f43 0x166c4bec5bf12f9 0x289e015800a944b 0x1a0a514c0f903f1) (w 0x259c1b24a2b8a62 0x167a517c40d145b 0xb241754a31835a 0xa3c1754a338586)))) (q (q (q (w 0x28de175883e946b 0x2a51cc4dd0975 0xce251dc133025a 0x2b44444a3d84ae) (w 0x290611e81f8947f 0x2a4a8c5b712a1 0x184c3484a438156 0x182e224860a948b)) (q (w 0x210642082f70fbd 0x2102523c2d705f2 0xa8c1e848418f9a 0x292e1c3887c9493) (w 0x2936056802903fd 0x155c2a98467089d 0x294621c8554949f 0x14242d24a538ade))) (q (q (w 0x295e3db878e94ab 0x10b252cc4450979 0xb42ab4a5b8b72 0x14bc2164a5d8052) (w 0x298612b832094bf 0x10b248ac9150aa9 0x10b2531c53108ea 0x155a532c5690ade)) (q (w 0x94c1d84a67888e 0x29ae294842c94d3 0x296a536c05d0015 0x15843474a6f8b6e) (w 0xc7c129831c94e3 0xc7e2f381fa863b 0xc7e18f80630971 0x12f20dbc4db036d))))) (q (q (q (q (w 0xa4413e44db8162 0xdec53ac37514e7 0x29e61ae868494ef 0xfec0eb4a7b8d7a) (w 0x13ac2164a7d80de 0x29fe04981fa89d7 0xdea540c5ed0ccd 0xcc41e84a838662)) (q (w 0x2a1e1f483cc950b 0x10124a7c94f04a1 0x10b2544c6bd06ba 0x119c22640418082) (w 0x2a364ca85dc9517 0x1e92547c4d30bc1 0x14242a947a58f0a 0x1c4647a87109523))) (q (q (w 0x167c549c5350cc9 0x8dc4c74a958a0e 0x2a662de859e952f 0x154a54dc55f0bb9) (w 0x104254ec55708ce 0x1b941284a9f92ce 0x2a861a286590dcb 0x2a8e0f3896f0a85)) (q (w 0x2a9617882eb1081 0x2a9e2d284990b3d 0x19aa554c11b03cd 0x11943074aab8662) (w 0x18c2444aad88de 0x7aa557c59f0b36 0x1032558c36512ee 0x19843414ab387c6)))) (q (q (q (w 0x25942064ab586a6 0x2ade251863a92cb 0x11a55cc1ab0795 0x178255dc02108d6) (w 0x2afe2a28abd9302 0x15ee2bf857b0859 0xf22272c4e509d5 0x1782275c35306ba)) (q (w 0x23ec348457f920a 0x1f9a47dc6150ace 0x11a560c7c7040a 0x11e06c80d50036) (w 0xbba561c4450aad 0x1b1c2024a35946a 0x16c25c4ac58daa 0x8cc0fe4ac780c6))) (q (q (w 0x1e0e3d287829593 0x7ea3d2c3310ccd 0x8cc0fa4acb832e 0x1f1425441f58126) (w 0x25ac3bb4acd8bc2 0x2b3e4bb836492d7 0x79a568c57f03cd 0x2b4e094897192e2)) (q (w 0x2592261c4c30bc1 0xe741bc4ad586fa 0x109256cc26d15af 0xd40ba475b8eb6) (w 0x1ce6485873895b7 0x242e08e8227157d 0x54a3bbc7850eed 0x1d445594add846e)))))))) (q (q (q (q (q (q (q (w 0x5940fd4adf8f0e 0x8040fd416583fe 0x1d063a9874095c3 0x154a571c05f03f5) (w 0x12d2572c5510056 0x1542573c4b9004e 0x1142227cae5089e 0x1912574c4b515ce)) (q (w 0xa413e4aeb898a 0x79a576c37306ea 0x1dec3d64aef8252 0x2bc621286750eb2) (w 0x2bce3bf87730a85 0x113257ac39706e5 0x2bde3038609005a 0x184257cc4490c21))) (q (q (w 0x12ea48dc6071236 0x26042ed4afb804a 0x1d642124afd8a8a 0x19ac1a986848eb3) (w 0x23e43454aff8cca 0x2c0e04c800a9603 0x166a4d5c9ab0bc1 0x6bc2d24b058a5e)) (q (w 0x2c260948364960f 0x177229dc10f0a75 0x23bc2064adf95be 0x1d943c74b0b8d22) (w 0x1e3e1f583ca8ecb 0x1542586c4311075 0x10bc2564b0f888a 0x2c4e1c184109623)))) (q (q (q (w 0x21024e4c0f11391 0x14d453d4841880e 0x1416098850494f7 0x2a9256cc13915b1) (w 0x29c18f4aa5880e 0x242e2af890a863f 0xa373c6e70005 0x1b7400146eb8dd6)) (q (w 0x1b8637080028dbb 0x942001c6e30005 0x1c6c12846e38e26 0x10963ab842484a3) (w 0x1bfa383c7c30e0d 0x1e8c37d46ff8f6e 0x1c063c287008df7 0x1c7a381c7530e05))) (q (q (w 0x1efc39247138f7e 0x1b763e086dc8e37 0x1b82212c7c10849 0x1e6c00146e18f62) (w 0x1b9e3bd86e68007 0x1be238fc77b0eb1 0x1d1437e46f98e8a 0x1c963a287368dfb)) (q (w 0x2ad2375c7450dd5 0xb400547378a56 0x1d4e1ec840c8e8b 0xac23abc02302a5) (w 0x1840d9475980c2 0x3f44fe477b8796 0x1d4420747858012 0x1e8e37886448f37))))) (q (q (q (q (w 0x16823d8c6e70e69 0x25d42a147b78906 0x11fc57447bf8d1e 0x1f0e2948a928f83) (w 0x25d6333852b0cd5 0x12ec25a805f0915 0x2ad60ca83ca9527 0xac2574c0ff0a21)) (q (w 0x1e8c2074b1580ba 0x10444778690962f 0x2c6627c866891df 0xdd2540c3231501) (w 0x2a58dc333027e 0x2a58ec1430296 0x13e42cf4b1f8896 0x2c8e2a181811643))) (q (q (w 0x155a592c11b1545 0x2c0a38b278896 0x1efe08e87be9653 0x150a595c1150aa9) (w 0x940054b2d823a 0x1efe1c387be965f 0x186636f87930c31 0x9623c9c09903f9)) (q (w 0x6042d04b3187f2 0x191a59ac47b1667 0x442378c4110de2 0x2cde0f081dd01de) (w 0x199259cc0270aad 0x8845464b3b8cfa 0x2cfe1648258967b 0x10da5a0c9810a7d)))) (q (q (q (w 0x4dc2a94437802e 0x173c2e8842c9687 0x2d16113840c8b9f 0x15542a880f90a29) (w 0x2d2621f8606968f 0x12a25a5c1370aa9 0x199221bc4ab086e 0x15525a6c67d0a06)) (q (w 0x19fc3334b4f827a 0x13c00986ea96a3 0x13fa009c4ad0952 0x2d4e29f854501ca) (w 0x39427f80130edd 0x1222072c53f0a8a 0x3e40054b558936 0x2d6618b825896af))) (q (q (w 0x12b4254804f08f9 0x11f624e80d0809f 0x1e52254c14b164d 0x250c2ee47958dda) (w 0x1b625adc40d164f 0x27240bd4b5d8092 0x1844234860896bf 0xf441fa82b096c3)) (q (w 0x2916522860e96c7 0x2aaa579caf30bb9 0x6841e54b658be2 0x2cf61ec8b3c96cf) (w 0xce25b4c44b0aa9 0x2dae1e883cd069e 0x9625b6c73b03cd 0x6741e64b6f8522)))))) (q (q (q (q (q (w 0x2dce098800a96e3 0x3f42894b758276 0x3ec1ba4b778b42 0x2dee14186ec96f3) (w 0x2d1a3c2c0ff0f09 0x16825a3c429087e 0xd545b74b7d8912 0x2e06198837296ff)) (q (w 0x5f40bf80ed0225 0x2e161fa82589707 0x17162e285c10859 0x15525c3c14716d1) (w 0xd3419d4b898882 0x10425c5c37b06f2 0x1fc5884b8d86fa 0x10b2588c1ff0aaa))) (q (q (w 0x2d225c7c5750ad6 0x15f421646218c42 0x127c46845818b02 0x2ddc2cd48d18a5e) (w 0x2dde0cd859e9693 0x2afa5c8c72104c5 0x181a5c9c20f0236 0xcbc1bd4b958c26)) (q (w 0x2e661cf8258972f 0x19aa5cdc03d02f9 0x127c2164b9d8a1e 0x2cce2d38b32973f) (w 0x19a25d0c3310795 0x33a5d1c67b065a 0x2ba43334ba580e6 0xcc45764ae98cca)))) (q (q (q (w 0x28411681fa974f 0x2eae22286069753 0x15525a4c47f1691 0x2a3c6c4470f1a) (w 0x157c5964bad812e 0x2d262158b48965b 0x1a6a5d7c0f70795 0x4cc0054bb186fa)) (q (w 0x2ed61ae83ca9767 0x12e25dbc5c50b41 0x1cdc3604bb980ba 0x23e647c85dc9777) (w 0x17525dec4250eb9 0xc043764bbf8852 0x4a40f54bc185fa 0x2f16012827a9787))) (q (q (w 0x164e2a1859303cd 0x154a5e3c49914bd 0x19925e4c50d0286 0x2f362818bcb8cf2) (w 0x2f3e28781ad0b49 0x160a26bc4d71431 0x2a4a50cc4270856 0xd3c19b4bd18872)) (q (w 0x2f56336866897a7 0x17825ebc33507a1 0x19063208bd98f06 0x2be25edc42f13ed) (w 0x143c5bb4af984f2 0x9e4224860e96ef 0x2f7e293851497bb 0x2f8607e80f51585))))) (q (q (q (q (w 0x2f8e30384731235 0x191a580cb010bc1 0x134c54787838f06 0x2f9e21e84ba97cb) (w 0xf2a5a5c8f51695 0x4fc0fc4be99212 0x2fb608c8ab097d7 0x18aa5f7c13503f9)) (q (w 0x1ea5f8c4730536 0xb041584bf3893a 0x2fde0148b5697eb 0x2fe617682770be1) (w 0x17ba5fdc4470aa9 0x24c0054bfd8caa 0x30062b9855497ff 0x2a3256fc5b515bd))) (q (q (w 0x2152601c3e30b6a 0x10bc4d54c05871e 0x301e2a985570ab2 0x111c2aa85270f11) (w 0x1a844214c0994ce 0x303605484b89817 0x303e2b3838f16b5 0x253a608c91305b9)) (q (w 0xfbc12c4c138ac6 0x1baa60bc3f3182b 0x10b260cc18b031a 0x103260dc5cb0b92) (w 0x16921c4c3d50712 0xd3c1e843d58356 0xf3260fc3cd183b 0x149c3324c218342)))) (q (q (q (w 0x26c1764c238a62 0x309e05484bc984b 0x30a651a827f05dd 0x296a615c98111fd) (w 0x9ac3044a5b8a5e 0x65411881fa985b 0x30c605884ba985f 0x1222619c5a70bb9)) (q (w 0x30d60ff80b1014a 0xf224f9c97313e5 0x1f142554c37865a 0x161c21485889873) (w 0x3dc0118a6c8b0f 0x7e40fd83cb079a 0x29b61fd8b308b13 0x23ba598c3350795))) (q (q (w 0x17f2477c2f90c2a 0x17f630a8691121a 0x24360ee80ef03c1 0x199a61dc29504fd) (w 0xba233dc32d0cf6 0xfa44c84c3d84d6 0xf3407d83c89323 0x1afe35f8ab6987f)) (q (w 0x7640ed82cf00f5 0x31060c481e880f7 0x255c621c43b0859 0xc943508674988b) (w 0x1cd61a287350f5a 0x3d43d6c05b0015 0x312610f8804988f 0x312e223809d096d))))))) (q (q (q (q (q (q (w 0x3136223809d0975 0x1672627c97d0b3d 0x12d425e88d100b6 0x2fdc2aa459d890a) (w 0x17c43354c518aa2 0x31560cd800a98a7 0x315e0a081a503fd 0x3166164834f0809)) (q (w 0x15524b4c9690821 0x3dc0054bdf97be 0x16842948b9e98b7 0xd4c19b4b9f8b4a) (w 0x12ea62ec66b0cca 0x136e26d89e193c2 0x12ea62fc0611421 0x5044d34915922a))) (q (q (w 0x3186284866a934f 0x142433283530cd5 0x318e15c89fe86a7 0x14241a983370cd5) (w 0x319e1578b6a98cb 0x2e7a634c27506f1 0x17141274c6b88ca 0x25a61c1896898db)) (q (w 0x111c53385270aa9 0x22c427187d898df 0xce2638c2f905ee 0x31ce1e683d107ce) (w 0x183a63ac14103f1 0x11143084c7788e6 0x12f463584b898f3 0x31ee0d481fa98d7)))) (q (q (q (w 0x10b263ec5c703b9 0x1c6c3714c7f887e 0x10ce5de84328e37 0x2c4a5dec6f505b5) (w 0x24545614b1385f2 0xb6a48ac44514b2 0x111430749139226 0x2946528842c9903)) (q (w 0x320e3a3896306c5 0x321601280270c21 0x2f46213892117a1 0x321e0cb85c70b41) (w 0x16825b1cb630795 0x322658385130a52 0x240a94c8b890a 0x51462d4c8d800a))) (q (q (w 0x144a647c37906e6 0x12146354c918a52 0xf4416182b11927 0x97c4564c958356) (w 0x326607c8668992f 0x313a51cc43d1471 0xb6a64dc42d0a0e 0x1fc0ff4c9d84b6)) (q (w 0x328605689de993f 0x17ca651c48b0979 0x119c2284ca58ca6 0x32a63368964994f) (w 0x32ae04480910f95 0x32ac41380850fa9 0x32b626486469957 0x2132320c4c50c81))))) (q (q (q (q (w 0x30e42f04c97992e 0x150a657c4c51873 0xf8c4094cb18252 0x32d603a80d89967) (w 0x21d441282130fa5 0x209c0c3880c996f 0x16d42ee4cb990b6 0x32f60948ab09977)) (q (w 0x209265fc4c50955 0xf42660c86f0122 0x2ac0fe4cc38356 0x6944c64cc58266) (w 0xba402d8b2e998f 0x2945214cc985d6 0x24f649e81fa9997 0x962666ccc5107d))) (q (q (w 0x24d41e64ccf8552 0xf3461f8cc899a3 0x96466ac2a919a7 0x165c294851499af) (w 0x9cc09c837a99b3 0x199c4ba891e99b7 0x4b40d181fe99bb 0xbb41558a4299bf)) (q (w 0x7f2670c30905d2 0x33965a18ce382e2 0x9f247cc8f90d1d 0x7f450f8ce78162) (w 0x339e0128ce699d3 0x21c2675c449005d 0xf22438c8770862 0xa441744ced86aa)))) (q (q (q (w 0x8cc3c94cef852e 0x317e62f82ee99e3 0x1442679c3f5075d 0xec0bb4cf58a52) (w 0x33e607d837a99ef 0xf3267dc0ab03fd 0x183267ec2a91466 0xea412c4cff8be6)) (q (w 0x33b61a68cec9a03 0x340e14b829105cd 0x341626384d31115 0x341e2d585ad1039) (w 0x2182684c27305dd 0x8dc0fe4d0b8e66 0x339609a8ce49a1b 0x20fa687c39d04b1))) (q (q (w 0x338c6284d118552 0x2c1bd802d004a 0x4d403081a3078e 0x339428481b898a3) (w 0x3314055833b0456 0x6e61c9800719b6 0xcee45485670fe9 0x2842493c025124d)) (q (w 0x2022671c00b0156 0x31d2689c8610b5a 0x14345274d158322 0x31d60d18c749a2f) (w 0x315a68cc14719f5 0x3464005850b13d2 0xdea4f4c2af0356 0x24c5814c5784e6)))))) (q (q (q (q (q (w 0x346e0d583cc9607 0x34761cb839104b1 0x341c40885b51155 0x347e2b387fa9a0f) (w 0xf42690c05d0799 0x308c57f4d238672 0x349e16082589a4b 0x10c44234d29852e)) (q (w 0x34b602f8a549a57 0x14ce0be853302e9 0x7ea697c1330072 0x27e45b74d318e66) (w 0x24514899a9a67 0x16be68385ae9a6b 0x34de2a98ae50299 0x309269cc27705d9))) (q (q (w 0x26c1734d3b84d2 0x10b269ec30d04d2 0xbb2273c4e709da 0x962276c0230052) (w 0xca69fc30f0612 0x13d2008c4610022 0x177a019c4f3084e 0x18543214461898a)) (q (w 0x5da27ac2f909e7 0x350e1248d41807e 0x10b2610c3f71841 0x6842cf44ef89de) (w 0x351e2d5882a9a8b 0xb7a6a4c6230c11 0x15843df47698ed2 0x138405184b88f7f)))) (q (q (q (w 0x35360a2800a9a97 0x353e2ae85610fed 0x353c400855f1165 0x224c2b387f29003) (w 0x4fc67c8bea9127 0x10a421584f099f3 0x2004449889a89e3 0x1fc42af88809127)) (q (w 0x353e0a1800a9137 0x35462a88469089d 0x225c457855f0ff5 0x355602e82e89aa7) (w 0x355e01c813b02f9 0xbb26aacd5505d9 0x243a6acc29b052a 0x193c1754d5b8e66))) (q (q (w 0x234a6aecac700c2 0x273a6afc4270916 0x10c455f49cf814a 0xf341578c5a9ac3) (w 0x11ac0224d638796 0x1f2c114882c9acb 0x131442348d591aa 0x12740ee4d6790a6)) (q (w 0x35ae02c807c9ad3 0x5fa5acc31516b1 0x65c63e4d6d821a 0xf64110894c98fb) (w 0x15be2b78a5a929b 0x2fca52dc0fd19b1 0x235465b4bf380b2 0x46143801091ab))))) (q (q (q (q (w 0x1cd2143c5e5063d 0x4cc678431f8cb2 0x315e0a58c568e6b 0x300a5c9c55f1725) (w 0x9546974c038442 0x33660d28d34996f 0x2ea3e0c4270f81 0x55205cc0b9000a)) (q (w 0x319a05dc151000e 0x1c65b41518012 0x303e1138c0e82ab 0x6e226dc0b109b5) (w 0xb1c31c41b9800a 0x25d4342866698cf 0x2ce60118b38996f 0x1f92678c5a70b3d))) (q (q (w 0x20b2697c88f098e 0xe545cc4d358bc2 0x35be0c88bea9733 0x35c609f833306f5) (w 0x202a6b9cd5f08a1 0x1846644d758436 0x18245b0862a9aef 0x35ee2628d609af3)) (q (w 0x35f609f8b7917d5 0x22226bfcccb03f9 0x25f43db4d818862 0x17c17547b79936) (w 0x361609a81f89b07 0x28e230dc7950c35 0x9cc0054795815a 0x13244424d87991e)))) (q (q (q (w 0x2a400544c98fb2 0x362e0578a0e9b13 0x363645b86151189 0x2de26c7c03308f1) (w 0x198c2d24b79827e 0x14ac2a94d918be6 0x6ce07a81b28a57 0x2a6c9cd550015)) (q (w 0x1d641e54d958332 0x275e1f3825713ae 0x33726cbc13d06e9 0x9bc2f84cdd8662) (w 0xcc45c08d99996e 0x36762e58a649b37 0xb526cfc3e91a39 0xc9c12c407980f2))) (q (q (w 0x1d0e49487429b43 0x19926d1c6150d19 0x14245724da58a12 0x6140c186ea9b4f) (w 0x36ae0d085a09b53 0xdd26d6c3310791 0x36be1988b810052 0x297a623c023188d)) (q (w 0x36c62a9855708ce 0x183a6a7cc571a9d 0xde26d9c5f10896 0x28ca6dac0250046) (w 0x36de1e483d100b6 0x26ba5c2c3f11709 0x50c1ba4db987ea 0x36f613a83729b77))))))))) (q (q (q (q (q (q (q (q (w 0x3682678c4f919e1 0x36fe1ba837904de 0x33226e0c30b1879 0x10c44134dc3835a) (w 0x39621880e49b8b 0x371e6768cef04b1 0x1e926e4c3f10795 0x19452a4bb5976a)) (q (w 0xaa461f4dcb80c2 0x221c12f8846987f 0x373e25c88889b9b 0x2b926e8c3ed0791) (w 0xad403c4a6b94d6 0x374e352886480f3 0x1fce09481190fe5 0x205c10f821b0f8d))) (q (q (w 0x375e1b388509bab 0x1fcc3f5811b1091 0x1f62424c8310fe7 0x22f26ecc20b041e) (w 0x167a6edc85504be 0x37762848aa71b62 0x377e234847312b1 0x3786232846d12b1)) (q (w 0x3dc00584851aa1 0x369c4ac86690c02 0x10b45e385350f86 0x2a9c6ee8a551bbe) (w 0x241a300c5090b3e 0x103a6a8c4610122 0x2442574de385ee 0xd9a6f3c4311bcb)))) (q (q (q (w 0x1e8427a4de98252 0x19b454044f585f2 0x295c34689110bf6 0x1e923d0c8ed0dde) (w 0x7e252bccdd0d2a 0x103a540c1fb0046 0x8342064deb85f2 0x249c1bd4ded8706)) (q (w 0xdd2493c14506ea 0x32626f7c3331932 0x4ec0054c9998b6 0x37ce04889d29be3) (w 0x174a6fac5310d01 0x37de0ed81d700ea 0x37e617b808511d1 0x112392c7250f5d))) (q (q (w 0x21ea6fdc471018a 0x22da523ca470f9a 0xc626fec85104be 0x37fe06a80d10532) (w 0x38061f482ad1b59 0x19a21d1c3a31a01 0x28b45894d018662 0x3dc2a94e038706)) (q (w 0x12b2703c0ff1c0b 0x95c5344e098862 0x382e140894e94d3 0x383616982cd01a9) (w 0xbb2707ca35107d 0x8f40fd4e1184d2 0x2d161c78b449c27 0x2e725e0cbc10f5d))))) (q (q (q (q (w 0x1341534e15866a 0xc1c1868258809b 0xb6c02682de854f 0x130e2b284c2809b) (w 0x385e13c813906f1 0x31a413a84ed1b25 0xa36146861a9b27 0x99230dc1af0015)) (q (w 0x99616d82dd002a 0x38660cc832b0795 0x364c63480f706e5 0x35e414d829f1b27) (w 0x35e270dc92d04ea 0x36da70ec6091ab2 0x6444c64db7855e 0x1b8c3898264931b))) (q (q (w 0x10ce262843284cb 0x28c270fc07f0975 0x2744ef4e218a1e 0x389604f81fa9c47) (w 0x1c4e371871304c5 0xbb2713c0af1421 0x38ae0578e2984e6 0x2fda714cdb51c51)) (q (w 0x121425c4e2d890a 0x10746694e2f812e 0x9ac6a44e31882e 0x38ce03982589a93) (w 0x32b271ac5070b3d 0x25d42884cad8606 0x1fc1764e378cd6 0x135626a87c09c73)))) (q (q (q (w 0x1b6271dc25b05cd 0xfc60d46d9824a 0x30ee0128c3a9c7b 0x1b6271fc49b0c71) (w 0x92406b46d9823e 0x23c04586e69c83 0x18be31782dc9c87 0x364a274c4e909dd)) (q (w 0x4bc00544ef84ea 0x39161948b509b27 0x1a3434885210ce9 0xd3c1aa83729c8f) (w 0x392634f88a2869f 0x2312725c385100d 0x1ec41924e4d8aba 0x393e65b88c28f63))) (q (q (w 0x1e6a728c2f71441 0x17841e6878707a6 0x241e48385e08f37 0x21425b8c2af16e1) (w 0xb0c2024e53870a 0x63a72ac3cb07a2 0x230a0c7c6e10e0a 0x12fc06946e18662)) (q (w 0x395e05782ec8e0b 0xb6472cc2ed107d 0x396e178807f04b6 0x34e23d8c0e70f61) (w 0x4a44284d39815e 0x397e664883e9cbb 0x2bba730c2e9107d 0xf92567c129159e)))))) (q (q (q (q (q (w 0x163c55143e58e86 0x398e0548a348e87 0x5ea732c69d1185 0x24d441f4e67807a) (w 0x39ae67e883e9cd3 0xbba736cab3102d 0x34143ee4e6f815e 0x392672488c69a0b)) (q (w 0x183a738cbc310a1 0x4745174e738c46 0xc1c1754e758706 0x30143f54e778552) (w 0x292c3f74c05942a 0x2440f54a15942a 0x230a73cc11b1497 0xa141f24e7b8d46))) (q (q (w 0x39f6262888887cb 0x282a73dce7b1145 0x1f3a73fc2f70112 0xbdc740c7e3070a) (w 0x2d52741c40f081a 0xbe45754b5580ca 0x13143c1846095d7 0x351e6a388388f07)) (q (w 0x232e40c83e31195 0x1184742c9430901 0xd1c15c83e49d0f 0x16cc2d8875a87cb) (w 0x1f72745c6eb1d13 0x1da47044e8d810a 0x2374559476984be 0x3ae0758aa09c13)))) (q (q (q (w 0xde2455c6a11155 0x104412d8aa186fa 0x9bc5c04e8f85be 0x16462c887429d23) (w 0x962318c6311181 0x1aac4b247439b92 0x25cc2c946b38d66 0x164e3c3877d017e)) (q (w 0x16462c985910bb9 0x1d0a2c9c2790015 0x9e467547439b42 0x33ae01a8139013a) (w 0x226644886a31131 0x2ef2749c9d90015 0x1240054bbd85f2 0x3a5e03a81d89d2b))) (q (q (w 0x76274cc58102fd 0x5d274dc5c1021e 0xa4c1bc4e9d821a 0x22ae35388aa9d3f) (w 0x30ca5cdc39d1735 0x8a43e44c339282 0x164c2f84ea18442 0x1d8c4b980e48b27)) (q (w 0x3a9617c88c09d47 0x3a9e1c2855d0d21 0x206a754c32d0795 0xe14446481b9c96) (w 0x16ac4514e4b908e 0x3a7c0be4eab918e 0x3ab6104880a9d3f 0x231a757cdd31185))))) (q (q (q (q (w 0xfac40b4eb18d3a 0x3ad636288c09d67 0x22dc4608da31189 0x16b439d8c409b47) (w 0x82410987c89d6f 0x230417d87dc9d73 0x3af610f87dc9d77 0x17c275fc6a110c9)) (q (w 0x393444b4ec18c1e 0x4f45af8d969d87 0x95412b831a96bf 0x3ae462487ca8637) (w 0x3ae609e88969893 0x252a41ac6a51069 0x1a9c41548ab9156 0x1a84466494b9046))) (q (q (w 0x1a7443448cd8d4a 0x1f5a34ec8cd10da 0x204a466c7e50d3e 0x1a9c4344ec5840a) (w 0x83c3f748698d46 0x1a944534ec7842a 0x1fa2434c86910be 0x1fb2453c215044e)) (q (w 0x210a764c7f50d4e 0x1642765c84b0d4e 0x1f9a2c8c11b0abe 0x2012766c20f0412) (w 0x3b3676687e90436 0x39e673c84c50afd 0x2302767c4311171 0x159c4464e799cf2)))) (q (q (q (w 0x159c4354ed18fe2 0x3b5668285e09da7 0x2272769ced30fd9 0x239a76bc8030abe) (w 0x17742ef8ed1098a 0x8943f448e78bb2 0x83c3e34ed98426 0x1f5a76cced90f96)) (q (w 0x107a76dc8830112 0x20c276ec245062a 0x1b3c4624edf841e 0x3b8e75f88c69dc3) (w 0x3b966558d05120d 0x3b8a773c6c9118d 0x39e44444ee98d92 0x39e6369855f041e))) (q (q (w 0x277c775c0231505 0x2b4400584bf04f2 0x38041e58181035a 0x32dc2f8825907d2) (w 0x157c1078e7913ae 0x3ba436783310236 0x231a73cce4905ae 0x12fc7114e659cca)) (q (w 0x1b2473c8e649ddb 0x366e3678d9a9cf3 0x3ba473c839704aa 0x293a73cc6c91cca) (w 0x3bbe1bc8557005a 0x169c0f3890511cd 0x3bc62d2859b0302 0x3b94122852f0bad))))))) (q (q (q (q (q (q (w 0x23cc06885d90ab2 0x14c45578a631dca 0x120c02f80590ab2 0x18140058ef112b2) (w 0xdcc3358669022a 0x12a42ec83751b76 0x24465c42458a12 0x171405f81eb03ce)) (q (w 0x183c473843f0f0e 0x377430085a706de 0x3bc42418063155e 0xccc28484a90016) (w 0x155c3028d2491e7 0x23cc08a83791522 0x9163678509048a 0x247c2158535155d))) (q (q (w 0x2a540318ef091e7 0x2bfc08a814b18b6 0x17c45768eef14c7 0x225c3678509048a) (w 0x83c0ac82d70da6 0x1a8442e4aed9cf2 0x2c142c54dbb913a 0x154c005843f00c6)) (q (w 0xdac2548ddd0aae 0x199433485f10666 0xe6c6dd850911e6 0x39e40ac85d915da) (w 0x23ce73c88968737 0x17c47778a630cd5 0x23cc28486cf048a 0x5641cd83970da6)))) (q (q (q (w 0x16740054245841e 0x2b0c2228b0f0286 0x316c630439b8952 0x24743e18da71376) (w 0xe6c2f88aff1846 0x91444b85090d9e 0x29b420f42459cf2 0x91612288aa8737)) (q (w 0x155a1fdc3fb1db9 0x2f8c2aa459d8c0a 0x2b0c222866311e7 0x298e04e8c08923b) (w 0x162a576c50d0015 0x366457a4b058856 0x2bb42ab4af584aa 0x2c74541860504f2))) (q (q (w 0x32dc2f882591c02 0xcc44eb88970d9e 0x2bb41cb8d9a95db 0xb5c122833113ae) (w 0x24465742459cf2 0x23ce22288f295db 0x254a6ccc9170975 0x245c5878b471c5a)) (q (w 0x11145d58be31236 0x159c7704b479af2 0x241e26289069b37 0x9147324dbb8122) (w 0x38b62228554848b 0x220e42d86a71105 0x154c2ab84670b15 0x39e622287888b17))))) (q (q (q (q (w 0x217a76ec9a10b41 0x14ac341485f9a26 0x1b24122452b9456 0xe6a122c7fb1062) (w 0x1b4c460439b8482 0x134c17d86468d07 0xb413e4a2b8c2a 0x3b9617d8be49a27)) (q (w 0x2e9a778ce0104b1 0x2a5d3c33115ea 0xcc457a89d71de2 0xab40ce8a8693af) (w 0x27644eb8e6495eb 0xe6470b82d70d0e 0x3bc67748ee1048a 0x2e9a491c92305b9))) (q (q (w 0x107a5d3c3990d0e 0x3992779c3eb0482 0x3ba416b8ef1174e 0x91636482451dc2) (w 0x2e9e25f84bb1a09 0x323a778c09318f5 0x383277ac00b04f2 0x18d631b86350942)) (q (w 0x2c0e581814903f9 0x2ce2706c1a91bb9 0x2244464ef78a12 0x29c0ff4ef98fc6) (w 0x37ee00d8dfa9df7 0x3862523c2d7148d 0x8ac4c64e1987de 0x2ed61938bb4931b)))) (q (q (q (w 0x37e264cc0071931 0x8bc5654df98422 0x35760548d5c9dfb 0x3ada56fc22115bd) (w 0x131c2554eb78412 0x7bc20b83ca9dff 0x7be20d833106ea 0x144c294842b16f9)) (q (w 0x7bc73244179336 0x1f720f7c2451dc6 0x36bc4eb451389a6 0xb5c73286cf1636) (w 0x2a4ebcee3048a 0x38042c481a3124e 0x39941988d1d07d2 0x3b8c12281ef13ae))) (q (q (w 0x2ce40138bde83df 0x1f5c2d687c8848b 0x22bc36481ee924f 0x275e2b087fa83df) (w 0x1f425becdc5105d 0x1fb23f0c7e10d4a 0x1f5a3ffc7ff0d4a 0x287a5efc7d10d4e)) (q (w 0x82c3e44d1d828a 0x380648188c09b8b 0x22ba560cac10fd1 0x80c6e24f018daa) (w 0x275c44b4dc59582 0x3c0e185883e93af 0x217642e855d10c1 0x20b2782c4ef107d)))))) (q (q (q (q (q (w 0x312662487d91d8a 0x2272762c55d115d 0x34d244ec8b50aba 0x1eec05f894103d6) (w 0x80c4094d358f7a 0x2cae2178b2a9e0f 0x3c262b384d30f8d 0x31e44798295168d)) (q (w 0x7bc41f42959756 0x218c35388a083df 0x201410b87ca91e7 0x208a560cdc51582) (w 0x131455f4835906a 0x22246bd88ae968f 0x35ee76288969757 0x7ba6e2c9d71189))) (q (q (w 0x1c5450d41ef8daa 0x24d47184f0b8796 0x106e20e841b1c52 0x38c60a780f51ac5) (w 0xe5c20c839119ad 0xb8c1e44cd78826 0xc141858da106e6 0x36862768e3085c7)) (q (w 0x106c1978f0b06e9 0xb8e171841f1c52 0x35541b98c5b06f1 0x10544c88e2904ce) (w 0x7be0f78cd705c6 0x332469642e39dd2 0x22aa20acdcb05d6 0x50c4cc441b8d92)))) (q (q (q (w 0x335e1c788ee9333 0x34b676388a71049 0x1f4a714c29304f9 0x68c5f54e31844a) (w 0x8046658d309e17 0x8046968f0b1a5a 0x3c2e1c787fa9a63 0x3c3642c82270fd9)) (q (w 0xcc42f88bb5196d 0xcc453a8a829e1f 0xb8c2ec86d694eb 0xccc2878c529e23) (w 0x35f45398cf89e27 0x50c53b4cf98016 0x13ec2cd4d7d865e 0x4d46bf44fb8b3e))) (q (q (w 0x29cc5cb4d7f8402 0x263a4ecc12f13b2 0x36144184f158466 0x8044c78d7e9e2f) (w 0x1ab43558a8c9e33 0x3c762f88e369e37 0x2eda04fc09f1591 0x1af42d04ac9833e)) (q (w 0x17c403287a51c6e 0x1d0a5dbc3cb07a2 0x21e278fc3cd07ea 0x8244184f2185c6) (w 0x93c15382e69e47 0x3c961fb83f106de 0x2e02698cf191a61 0x16c12c82671a06))))) (q (q (q (q (w 0x36b41e883f107ea 0x2eda78cc331055e 0x137c25b4bb78662 0x16942d0854f12fa) (w 0x5ea26fc097090a 0x255c2d088f51366 0xcbc5b14f27890a 0x399e1ce8e669e53)) (q (w 0x1d0e78f82ad0e85 0x23bc772838f0f8d 0x245db4f1f8c2a 0x20bc1c78df8976f) (w 0x3cae78f87f90fb6 0x1a24796c8db03d5 0x3cbe17c84c50122 0x23ba798c62d0d81))) (q (q (w 0x20fc785c8b71e16 0x1a8c45d4f339e42 0x21479646a39142 0xbe478487c70d12) (w 0x347c7994f098ace 0x3cb60ca85889a3f 0x34b43f38f3387ee 0x347c1008221044e)) (q (w 0x347e7908f1105c6 0x29c02e8d050f35 0xa8c1e98a0a8f37 0x268c79ac3d10796) (w 0x7fc119807f0f36 0x20fc17c81351b0a 0x3c445db8e7a8f37 0x2b3279bcd1f027a)))) (q (q (q (w 0x225c44484c50862 0x3ce6644847b090a 0x4f45db80091e6e 0x3cda79dcf111a3e) (w 0x20bc79788871916 0x45409e8bb71e76 0x3c8468f879b107e 0x3ce23cdc0091e22)) (q (w 0x30cc3964c8b8012 0xa8c03282db0b42 0x2d7c24188f49867 0x3bbc2d385010b42) (w 0x30841e98f27151a 0x96c7148c33079a 0x23bc1be8c8b06f2 0x39ec004883f05f2))) (q (q (w 0x3c8468f879b14ea 0xf2a3cdc8b71e22 0x27640054c339346 0x1e6e68f879b13b3) (w 0x4f473d83311e39 0x6bc73d4c8b8012 0x347c0d78c8b14ea 0x1e6e68f89d90f36)) (q (w 0x347c75c8a751cf5 0x22024ecc79b0aba 0x20a46448f2f090a 0x45409e8135176e) (w 0x1aec1e648298012 0x7fc02f805d0b42 0x322e5508480976f 0x25f41ce804316bd)))))))) (q (q (q (q (q (q (q (w 0x168428085c70e86 0x240328c89160e 0x3a7c733824c96bf 0x27243a18e67873a) (w 0x308444b85530a02 0x29d45db8b5f07a2 0x176417189d91052 0x347c7908f11107e)) (q (w 0x20a63cd855d0ab2 0x1d1c1b888f71939 0xa8c12c840f073a 0xf446e483d307ea) (w 0x364c005832f1866 0x3c8417c8f111052 0x13d2414cd1f107e 0x399c316827d1542))) (q (q (w 0x296c39b852d0d82 0x29dc2a983c30a2a 0x3ae453a86a31132 0x240d3819d035e) (w 0x13d641f85d905c6 0x2c6be81ad1131 0x20a427a8d9314ea 0x3c443cd85590aba)) (q (w 0x347a27acd1f1e42 0x13d410a82011e2e 0x67440246a39e42 0x3654402479b834e) (w 0x854351879b0e3a 0x230479084f50442 0x1a8e489840e89eb 0x1c76477838f1d91)))) (q (q (q (w 0x5244498f0b10f1 0x20a641f85d905c6 0x137c4378cc1120d 0x3b943e986a710e6) (w 0x1fbc41286150ace 0x226608a887710b2 0x1c7476986a70675 0x3cbc3f8433b91e6)) (q (w 0x23bc1c787e909be 0x3b42483c1151e56 0x1fa47848f2f09be 0x221a489c1150ace) (w 0x241c41784df1e5e 0x226419d89131e56 0x3c441718829029e 0x45400484f5107e))) (q (q (w 0x171c59e87c88677 0x1f5424285a10b4e 0x169c57944df8fa2 0x20a62d285a109f2) (w 0x22dc2ae85d91755 0x15744dc8829090a 0x45419d813d112e 0x1a9c439433b89ea)) (q (w 0x159c764489990b2 0x1d4424049079e3e 0x17841c78e849227 0x176448388e30ff2) (w 0x1e9c3a88c8a91c7 0x2532483c83f0f6a 0x218c45088150b5a 0x96c471822b120e))))) (q (q (q (q (w 0x226434488f705be 0x20563e6807f107e 0x1ed443b89c1081d 0x1e1c3c0875113b6) (w 0x321c2d085a70bbe 0x17c3e68d05102a 0x7e40ff8093014e 0x2f6432347b585c6)) (q (w 0x205627a89b88f9b 0x29542ee8b41112d 0x3abc27c85a7085e 0x25c2d285a1096e) (w 0x131426f8889090a 0xbe477287cd097e 0x142475744df8c2a 0x225c483c55311c7))) (q (q (w 0x20fc26f85590aba 0x171c4e08a8c89bf 0x2bb4443494d8b4e 0x25342d0847b090a) (w 0x1a9445d49d985f2 0x157444b85530a12 0x218c41789d90ab2 0x1ed440a887909be)) (q (w 0x20fc78882e30676 0x29fc3e3433b89ea 0x38c43f744df9b0a 0x89c26f88308f6b) (w 0x80443c8229042a 0x2a19dc2e30676 0x157444b84df9792 0x8cc6c248158ab2)))) (q (q (q (w 0x2054772871d17be 0x1f8238ec61510d2 0x1fc23f0c00b1636 0x7fc3f080a10466) (w 0xe3c2628a0d03f2 0x23bc77287cd06fa 0x2d0a3f0c61505f2 0x225c00587ff0a16)) (q (w 0x15642ae8567102a 0xb7a38ec71d0fc2 0x1e1c12886f51c86 0x20242ee8a8d07be) (w 0x5d23f0c5d910be 0x253a3ffc109047e 0x2cf435185b1054a 0x1f84353881107b2))) (q (q (w 0xddc12d8e290ffe 0x2c06d8333025e 0x252c4348bdf1d92 0x3c4c75742a5907e) (w 0x133c152800b06ef 0xe3c1c6838b0996 0x23bc77287cd06fa 0x20fc38e861505f2)) (q (w 0x137e26f88688e3b 0x225c26f89990015 0x137e38e85590aba 0x15642ae8bc9112d) (w 0x22ec287859f129a 0x2c35386a51142 0x13d478884df10c6 0x20fc79082f90676)))))) (q (q (q (q (q (w 0x252c5f5800a89bf 0x20d42e38b768e3b 0x2fac4028beb0e3a 0x80411082150016) (w 0x3c4419d8f2109be 0x154c44b433b89ea 0x1fba26fc5590aba 0x7f440581350436)) (q (w 0x1c7602d82010326 0x373a3f0cead1049 0x18543e684bf098a 0x21e402d806305f2) (w 0x22dc19d82e3107e 0x241c09e87fa902b 0x15642ae8567112e 0x205627a89b9102a))) (q (q (w 0xe341c58b790549 0x132c267837d071e 0x137c77287cd11de 0x23cc07a80fd0c2a) (w 0xa9641f82f90016 0x3ec07e8c531d5d 0xa944d48c550362 0x13d419d8879102a)) (q (w 0x4d43f341b185c6 0x67c40242a58326 0x16c15281fc899f 0xa94267894a854b) (w 0x2c0cd8804854b 0x89c1528cf91296 0x6c41008221042a 0x13d4171833b10f2)))) (q (q (q (w 0x3c941e841b19182 0x22da152c2af1ac6 0x26e441484851756 0x4d444982a5112e) (w 0x7fc48781fb022a 0x3c442ec82e3014a 0xbc46aa42a58362 0xabc1e683d3081e)) (q (w 0x168402f82ee8677 0x250423085a7099f 0x398c444833b0e9e 0x21e473d874304ce) (w 0xb8c15783d10662 0xd245e08e468677 0xdf4346840d0822 0x96c5c583790ca6))) (q (q (w 0x2eaa27ac615138e 0x1d0e2ec8829090a 0x1e2c1308bfd0bf5 0x1b74375838d0e42) (w 0x236447689030d22 0x17ee30a877d0efe 0x169c2d084851111 0x20562f085dd098a)) (q (w 0x1d0c09381210bf5 0x155a3a1c8150092 0x4f427a842f11c6 0xe3c3a188970ff6) (w 0x1aa41b086150d22 0x1e1c3a8800905ae 0x1dfc476877d11b2 0x26e441888b7102a))))) (q (q (q (q (w 0x238c26f44f590f2 0x225c4dc87fb027a 0xcec27a855d0ace 0x6c478882e3054a) (w 0xcee2818668854b 0x13d60d78f191cf5 0x9642fd83071da9 0x2eac72281270242)) (q (w 0xd842f888311d5e 0x1b6c13382d70bb2 0x48644b8cc905de 0x12fc4e388d90d11) (w 0x18c25e8ac7085e 0xdbc527412780b6 0x17c4757850918c2 0xbbc178825b024e))) (q (q (w 0x18402d80091992 0x6c427a88791372 0x49e15282e31e22 0x49c44b855d0241) (w 0xb8c43c89b90352 0x16c03180490012 0x6c415284f500c2 0x2e5a090c8b71e22)) (q (w 0x8fc0eb41278286 0x3e44d78b96854b 0x303c3fd44f59556 0x4bc07c8a310b4e) (w 0xdc41be8b0a8bf7 0x21e42ae832f0bf6 0x39ec44b825904ce 0x17c41e983f509ea)))) (q (q (q (w 0x13d61978c331b92 0x13d41bbc3771371 0x37246dc44f58c2a 0x50c1978c33172e) (w 0x1adc2cf437786ee 0xddc27a88b68bf7 0x6c478882e30016 0x2d9473d43778242)) (q (w 0x1ee227ac0fd035a 0x19b412d837d0bda 0x19a41bd83750cd6 0x1d0e30a8eaf0bdb) (w 0x19a41ba866d15a9 0x1a940cd88bb1382 0x1d0c43b886311e6 0x3d407e84f509be))) (q (q (w 0x4841bb800b01f6 0x854402412185c6 0x21e21bbc7e10442 0x13d641884df842a) (w 0x1f9a352c5c70b3d 0x1c740c98221044e 0x5d238ec0091afe 0xdda3a1c179140e)) (q (w 0x2fac49e47b99b2a 0x23cc30a85ec8fc3 0x3d407e81a510d2 0x1f8438e800b01f6) (w 0x20c22f6c2011a62 0x17b427a471d842a 0x23040d882e30242 0x219c35388a48243))))))) (q (q (q (q (q (q (w 0x48609088c48363 0x267a27ac35103bd 0xccc5ce45ed827e 0x1f9e0328bb88fc3) (w 0x21b240ac6c5118d 0x2464448358d8a 0x217e68d8c3300ca 0x21a6233846b02f5)) (q (w 0x3992438c87110dd 0x48245dc1210d8a 0x3c3c77148e38d8a 0x189c02084789207) (w 0x22ec47189028083 0x238e26b84b48c4f 0x240e43f85b51015 0x1b6a483c9bb155d))) (q (q (w 0x32da49ec06300b6 0x2c03084eb0d8a 0xcc455587a501fa 0x17c445d86270242) (w 0x3f433544eb9372 0x186c771494b81f6 0x1b1431385f11296 0x13ae09084eb1176)) (q (w 0x186e11482270f8d 0x189e1bb819d0f71 0x3a84405821f0fa5 0x22ee27184ba8f73) (w 0x217c68d805d121d 0x243e2718e2e90bf 0x389a4a6cbe70859 0x33746d7499984e6)))) (q (q (q (w 0x9160038244935f 0xcea4ecc1a91df5 0x17c25d433b8cfa 0x293e1068830940f) (w 0x296e00481af1911 0x5da53bc4830b35 0x6a43aa4a7f8a5a 0x120c0d785a08eab)) (q (w 0x121456385a095ab 0x120417c895a95e7 0x2b8e57185a092b7 0x2aba518c50b1461) (w 0x3f43d64a7794ee 0x2cf628081b69637 0x1fea5a0c47f14c9 0x121452d4b5f8232))) (q (q (w 0x2de61c387fa94b7 0x1e4a2c4c1ab0b11 0x27a41e84793828e 0x2e7609b809e9717) (w 0x287a5d5cc8d03fd 0x32840054bb78266 0x1c5a5ecc5f11773 0x54c0fc47178a1e)) (q (w 0x2fae5db800a97cf 0x21425fecc7f12b1 0x32b43ee4c558706 0xabc6144c7f9112) (w 0x322e23285509913 0x44a64ec0f30221 0x32b60bb817d06ae 0x2112660c9210859))))) (q (q (q (q (w 0x2de44284cdd942a 0x121e24c848696f3 0x33e601380230aa9 0x1f2610882070f91) (w 0x3b643fb8dd91059 0x137e26f88ae9a3f 0x8a43ea4d319062 0x1f726bec88510de)) (q (w 0x86440b4d7f8452 0x80c4124d938ff6 0x205a101c80b0fde 0x80c6dcc831040e) (w 0x21e411387fa8407 0x37660a38c5a9b9f 0x37b66f6811911bd 0x174e21384290ba5))) (q (q (w 0x1f626bfcd7f115d 0x186e30d87f70446 0x20fa714ca810015 0x1c744574e2f98ae) (w 0x2c0e6b78b028e3b 0x21bc41382110fa9 0x38c622087109adf 0x22ba6e7cdcf115d)) (q (w 0x3dc3354e4386ee 0xbb2722c55318ba 0x25b40f343138626 0x424098817692db) (w 0x2efe2138bbe9c8f 0x398e41384c51065 0x102a5c4c14b1711 0x1ed443a4e6785f2)))) (q (q (q (w 0x24946b647b58c36 0x30142084d6d866e 0x36e66dc88789d0b 0x3a7e40e820710fd) (w 0x34da667c32d199d 0x13b45b44e059c0a 0x2fa65b88be89d43 0x333e1e68ccf0795)) (q (w 0x27f2612c2771849 0x1cc1584ead9212 0x52c5414eb980da 0x1846ca4ed384f2) (w 0x279276acdad1742 0x8bc79649e5832a 0xa8c1e74f0987d6 0x36545f443cf87a6))) (q (q (w 0x112c4804b7196e2 0x36561358e7297d3 0x39ce22582770c21 0x3bca785c9490795) (w 0x1a7c4634f0f874a 0xbc41e98cd29e23 0xe143d04f13881a 0x3c5e3638e488f43)) (q (w 0x392237fc6ff0e95 0x3a1c4574f1d8d8a 0x2a78fc3851182 0x273c3ee8f25984a) (w 0x1d4420882f10606 0x230445784610f0e 0x3c7c41f86bb0dd2 0x22ba4e7c3850b4e)))))) (q (q (q (q (q (w 0x23144e788170442 0x26e444488791c92 0x1b8a4e7cf1d1e2e 0x103417e830107ba) (w 0x2343a886d90822 0x11845b68eb70f0e 0x20c44608189098a 0x23141c288af102e)) (q (w 0x7a275bce4310f2 0xc940c089111cb6 0x1cc400580db1662 0x334c3718c25055e) (w 0xc041e983dd0fae 0x1034178830305fa 0x1d4405f87410822 0x3a1c230883d0f0e))) (q (q (w 0x20ac452889f070a 0x194c40888a910e6 0x273c4448eb71c86 0x26e44db85a71e3a) (w 0x21e241ec8511e2e 0x1f724dbc8170442 0x23ec18187fb173a 0x3c7c2628783107e)) (q (w 0x22dc4608615070a 0x3adc45788c510f2 0xf742b28c12939f 0x1d44476840d0d22) (w 0x1e1c3bf82fd0602 0x18541c284610f06 0x21cc45088a5113e 0x22964e788111152)))) (q (q (q (w 0x123c45289b7115d 0x39242f88b4d0baa 0x3c5c41e8f1d1112 0x1f2a2eac8510b4e) (w 0x1e82402c805043a 0x22b4470874b04be 0x20f61c28e870902 0x2302452cf130821)) (q (w 0x1fea4e7c3851d0e 0x13145cec8b711f6 0x231445788c11827 0x20f44604e5b942a) (w 0x2444c9483d8b4e 0x376c41b82f908c2 0x1c724c9c8c91166 0x26e41fb82011e5a))) (q (q (w 0x73406883208e3b 0x333c17782c1038e 0x189423b8cf91d42 0x9dc5f48aad08e6) (w 0x273c44441c796e2 0x71c41f88af118a 0x17341fb85a70b9e 0x26e44288e490d8a)) (q (w 0x20f44c941c78baa 0x27947188b71107e 0x1b142e788891cb6 0x17442e683f7038e) (w 0x169c4dc85d51c92 0x17542e6871d10a2 0x392436488791c92 0x36b20e3ce490d86))))) (q (q (q (q (w 0x2a0e6cba100c2 0x34042f8850d1da6 0x1aec35b87150f4a 0x71c72489b90662) (w 0x11ce3098640838f 0x201223bc8dd1bd5 0x353c1bd45d58f92 0x1c760118d088c83)) (q (w 0x151a402cd81116d 0x10c42a3483d92de 0x9fe012827e9327 0xbaa4e7c1eb1061) (w 0x7aa61dc2e91876 0x11fc4a94d09810e 0x91601182449a9f 0x7626c0c09f107d))) (q (q (w 0x250c2f04e5b80da 0xdf41788f049d43 0x3ade2078deb081a 0x12ea782c8dd03d1) (w 0x52c5fd4f13812e 0x3c7e04884ac97f7 0x7aa793c9ad197d 0x3cae042862f8c5e)) (q (w 0x3cbe0028009029d 0x56a79bc28505b5 0x318a37fc4810dfe 0x3840288019050a) (w 0x7ac0f482df05ba 0x1461a380bf0dea 0x992070c7c50bbd 0x14420742659e6e)))) (q (q (q (w 0x79a028c7510822 0x37608b815b01ba 0x45e3a886f51d1d 0xa160bb88d101b1) (w 0x5da064c0c903c1 0x246bb47c59bf6 0x7640b580d898c7 0x35de2628ea082d7)) (q (w 0x103a6fdc0bf03d5 0x1d1c16f841107ca 0x248c38688db0e56 0xf9617c809103d2) (w 0x148c1a584cb15e1 0x17842ee86171e36 0x23b44a086910d1e 0x120437f874b0e9e))) (q (q (w 0x26aa1a5c2f9071e 0xf4c7984617898a 0x1d444ed840f15d6 0xbe42f087870f02) (w 0x1c9419246ff898a 0xf8c6f547258cea 0x3a3e11a81f89357 0x3c6e38586ef1bd1)) (q (w 0x168246bc2fb11ad 0xd644fd4f318356 0x25cc2a14f379a02 0x3cee3d984f91e73) (w 0xf426c4ce6f1b11 0x12f279ec32f01ea 0xf1c20b4f3f93c2 0x2fdc5b2432f865e)))))))))) (q (q (q (q (q (q (w 0x21d25b2cb8104ea 0x9cc4d14f418bc2 0x15124d1c37906ea 0x28d412c4f4392e6) (w 0x3d1e1578cfd1e8b 0x2e841ba82c316fd 0x2dfe1988a83150a 0xbaa7a4c99f1335)) (q (w 0x25ac2a24f4b98b2 0x3d3e187883e9e9b 0x3d463b580bf03d1 0xeba7a9c4ed03fd) (w 0x301466e4ced99da 0x3376496883e980b 0x348a7aac11302ed 0x20fa691c00900ca))) (q (q (w 0x3d442554d3f9a7e 0x3d5e04387dc9ea3 0x168405f818103d1 0x1fdc4e68dec9eb3) (w 0x328a4e6c875109a 0x169c2ef4f5b800a 0x22c36c81e69ebb 0x8346f6408b840e)) (q (w 0x37b617c86f08db3 0x150a725ce4b10dd 0x2aa27afc5610236 0x172c74b4f61841a) (w 0xe409c893e8b97 0x16ae2d585dc927f 0x139a74bce11107d 0x18fc2f04f63821e)))) (q (q (q (w 0x1d1c3be86910822 0x3d9638588db11da 0x3d527b3c5370225 0xf327aac42908da) (w 0x95c18c4f6987d6 0x2c545d54f6b84aa 0xc146694f6d8562 0x30427b7c2a907d2)) (q (w 0x304617c84810122 0x9fe175827f05d1 0x12e425d847f1885 0x134c2ef42e9903e) (w 0x310e26285e085d7 0x18627b8c2771cdd 0x28425d46198516 0x7ac0928da89ee7))) (q (q (w 0x1be47444f7583d2 0x1d663ac83c88df3 0xf2a6e4c3f11b92 0x3f428847598eb2) (w 0x7a27bbc5290b2e 0x143c5974f7980fe 0x2cbe5cf85a5155a 0x2cc3348535103d)) (q (w 0x165c00581a501f6 0x2cbe25a84bd165e 0x2ab4307864b09ed 0x2cbc04e802512a2) (w 0x2cbe25a849f097a 0x1cb43798bc31061 0x3aee75d82de9ef7 0x3dec100817d1a3d))))) (q (q (q (q (w 0x96c13d82911d76 0x55c26e8471155a 0x29545cf883f112e 0x16c42888d112a2) (w 0x1400480a7012e 0x12f403f84b5165e 0x2d4c34f867484f7 0x1dbc29f851d0cae)) (q (w 0x142419c44dd8f5e 0x544005476f8a16 0x13c0098760965f 0x3a8c29f842309fa) (w 0x1df4353876312e6 0x2f1a009c4310bc2 0x13e25c84bb08ce 0x31a41bc82730241))) (q (q (w 0x13f627c8b248847 0x2d923b0c8df0819 0x81c43c4b53855e 0xe1442c4b65902e) (w 0x3b1c43a4f7b90d6 0x1afe16886be9d8f 0x30f27bec2f905b5 0x20f40f34f7f861e)) (q (w 0x12f40c084f9085e 0x282a7c0c5a10b36 0x103a7c1c9230772 0xedc1df8f059e0a) (w 0x1f27c2c0911f06 0xf406b80d900a6 0x3e1617c8f849f0f 0x115e25684571d11)))) (q (q (q (w 0x266a23ec49708f9 0x3e2600481ad0f0a 0x150a5d7c0f5175d 0x8fc6a04f8b957a) (w 0x3e36177883e9a83 0x23a25a2cea11689 0x2442750c3830232 0x389254fc385153e)) (q (w 0x2fb27c7c7350e66 0x297a7c8c383041a 0x11d60ba817908ea 0x248a52fc11d1c05) (w 0x3cd41e481810546 0x3e4e0cc81d69247 0x6041e9847703d1 0x11de17c8f351246))) (q (q (w 0x178422c86f90021 0xb7c25680c10bbe 0x23dc3b186fb1282 0x131c3a3874d0e9e) (w 0x3061b8884a8023 0x3021b8c3f71569 0x1d1c208837d0706 0x9417b82dd11ee)) (q (w 0x1ccc50081f30546 0x30603f83cb0792 0x277a22cc6570a85 0x178476d88a1097e) (w 0x23dc4a082dd057a 0x1efa37cc7470e9e 0x32232dc6590cb6 0x2144e940c9819a)))))) (q (q (q (q (q (w 0x4641c183668df7 0x157432c868e9143 0x1e9c32349239612 0xbe404884c500a2) (w 0x2ad623d8b329403 0x236c65f846103d2 0x45c344876b0f0e 0x2cce17c8091098a)) (q (w 0x2f66da84230179 0x108e2a98cf912a9 0x170c23d8f590f0d 0x156447a8caf0bc2) (w 0x16c6904955898a 0x2cba211c3f10846 0x11dc0f4883f0302 0x108c3b5876f017e))) (q (q (w 0x155467c842f095a 0x1314603850b12aa 0x3abc43c88891062 0x18f436b8e7b00fe) (w 0x5443a244238bb2 0xbc417c883f05da 0x170c718897c8e8b 0x11ec0a885a10016)) (q (w 0x1d8c78f883b107e 0x131473d87450d12 0x394c3784745885e 0xbe472c4b2f8c2a) (w 0x22dc5978c0785e2 0x6bc0058b69005a 0x154c2aa850b0e8a 0x1d162628eaf1cf6)))) (q (q (q (w 0x22dc30a8e530d21 0x20fc476800b1ce6 0x2b54048877f1462 0x23d44aa85e10b86) (w 0x20c426287450ab2 0x17cc75788791112 0x176431e86d71cf6 0x248a211c6870846)) (q (w 0x1de44b987410f66 0x167c2d388f88c7b 0x18f465884f90cae 0x15747b28aef0302) (w 0x1d1612480d88c7b 0x248e094883d1785 0x25562d08a130b49 0x1fdc416820d1d8d))) (q (q (w 0x157c3e34a139a5a 0x34863618e64965f 0x12746b54d2d8662 0x21ec465840e9ad7) (w 0x351e6a3882c9197 0x26b652589ad1bc9 0x396641c869f1055 0x22c2659ccb310e9)) (q (w 0x16ba763cd050992 0x3b7276dc1af033a 0x227a76ec005035e 0xe7c7484f358d4e) (w 0x1cbc6db81b29d23 0xc1e183883e8367 0x37ea7acc45d0519 0x4742a24dfb80fe))))) (q (q (w 0x3e5e002893c9f2b 0x24f603089bf1279 0x3e6663180cd158d 0x12ea7cdc275107d) (w 0x2bea7cec4bd092e 0x238a13ec27d1a26 0x2c3c28184d7140e 0x2c2758a07888a)) (w 0x1b2c2ac8ec31792 0x15f7 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(8,53337240920210338663359914222584733710),(9,18943588268311194510422012578471608343),(25,1080987069898670224),(32,4888595568657767060404891605606545),(35,515043509127709532471063355532),(38,91284893901607603404111910),(39,995414828620832910),(40,130868618266211813188427790),(52,139104664576207),(60,39216363952735839507381492535377657994),(61,544755278406032920444406988938),(69,7890565457170044954704782051983375),(79,788217356233130129),(92,927837191354318991),(93,963870386419859607),(94,41210936157724181986418694601265201249),(95,3547423),(96,296757464606210636260001365648712919154713),(100,66498631664601462463430801),(110,708186330525489717430808944659),(112,1508759207657734176),(114,56831271426894235342291427456484769871),(117,4316911943906366947368),(139,1072111387911702669827462397966),(144,9150666050926625734753),(147,968376736504135827),(168,8929066404873044705419),(170,55616823422433217888854151),(178,977368540649824398),(181,36558171682005433899783182154179158156),(199,27202970889757340920266758),(216,131956026589296),(217,38385880406627931511058556757141061787),(218,981886983952629915),(219,123709286916303),(220,4361178634399294756335854894129287),(227,1094496220117393614),(229,121508115734677),(230,1094478076094898315),(247,12953542839),(250,5866758253904959512715),(257,864778000343957537),(290,1089990971020664967),(296,222104838832168),(306,6125540257300004097690147737665578),(317,4929197528786737898674918973161646),(318,8486439136440018600103),(319,8486322025807343861928),(322,4482848325663525781442146834940040),(323,1013431426086068363),(326,36271648864101102483046444),(330,74962330121229603585056975),(338,56825306493165181198278796),(339,98967926202513),(347,4575283464424284061736),(350,11142297321521979711530),(369,1581239),(372,8523382166934332252302),(373,12987016787981905428497),(387,97318390079534),(393,1085463728604979342),(397,1080963428250927248),(398,1080969475564880016),(399,1819518576525467666),(407,4908885406506043489370417455784074),(413,1139544310817661106),(421,20106885910745437444639725447406624790),(423,103916131229862),(425,1094498968963571893),(440,1139513522008613021),(443,864778000343506977),(452,11806208973589042167833),(461,7121271971551621914777),(465,136901614207129),(470,1116998273120780440),(471,8929070911221921120426),(487,842270997188419627),(490,986403780672577695),(493,1134992872366907451),(498,20605326042565582060459735958952312858),(509,869295894763380881),(522,73450324183863695800156299),(523,73148092724472930144239754),(525,14631313594),(529,2698682846089272971967817776279763680299327520),(530,216059672625224),(537,2292152471575264661231636377559046),(539,827042477460455760500823244872),(551,8486475169637500305608),(555,8276050091556006787910931205824526),(556,12618099930801560543254),(560,12987016787981905813536),(569,70424098443154899761487904),(570,66800678634040638034854036),(571,463043376060961994285355622414),(574,7564079388915934544008),(576,11806425149669892284448),(579,121510666289355),(596,1040449725516931207),(601,8855419025868775497821),(609,12987052816778052313120),(612,8265069165717538734161),(615,66499000540932293811978379),(618,8486515704233438339277),(619,132505379938511),(620,71334740879533037279838348),(621,8043712770123626700938),(622,123323051700608133906350132),(623,123158187483167),(626,132506252378321),(627,123709286916241),(628,132505379938449),(629,1117019163707097185),(630,96768768532615),(631,1040432681274704047),(632,1080981022584717456),(633,13577348635934797389872),(634,66497856869826268782346380),(637,990912328638808198),(638,63774084003459423694700569),(642,118211795427475),(649,79172421296209),(661,9150688575523980214422),(665,455616342022563348727372857480),(669,73752592536779443454320793),(695,1013431426891849943),(701,123709622419609),(703,1292586425275514912),(704,136903761952921),(707,1117015867454570648),(708,986391685037818015),(709,74961665925842512922214550),(712,3579078225696647274521),(713,1022417731935420554),(718,8523418197380820164758),(724,1094495670428688586),(725,12987070831177367224352),(727,1135030266030686301),(738,121510733349021),(741,68009641239055374371422353),(743,139103053611165),(745,1135030266232520905),(746,711654512695713825),(758,7637776301465502171283),(765,1139545410597699738),(766,36574175471422335722389542),(768,1094502817254269082),(773,8560329705973861367943),(779,34155733468823776454246414),(780,33853797224871843798065196),(781,1008889889078911009),(784,1121523315976626377),(787,58035339135439730027274273),(791,14508844018487257410486286),(792,139104127131760),(794,9298240007363049431182),(798,298107460328935249034975572776425537929247),(800,7932924208295196278922),(813,4464630027627306311705),(829,1121529913046163637),(833,1581168),(836,1020099166546597742856454406176),(846,16913416378),(849,19647258394225192691089440),(850,1139531116342124698),(857,37783396393906147640672288),(858,73450766883216111613165715),(863,15906611389),(876,2398346975798534291481),(877,8486466158039661658246),(878,216055242899462),(879,216057524879400),(880,102816619585650),(881,213308745809960),(882,34456525915544702910005266),(883,222652312666118),(884,1094478076094701715),(885,224851335921670),(886,224853617901608),(887,3449143),(888,34155991687204313848217632),(889,3514655),(890,3547439),(891,1860017436120989718),(892,29323807576204119516135075625984650225979369013280),(893,14508844000472858901004305),(894,3350805),(895,42041784819369028507202486142413168672),(896,3514649),(897,3547417),(898,6493907013966452818001),(899,3416349),(900,101167352135703),(903,128105185681580),(904,968386083359498375),(905,30829527068746484547903494),(906,103366643826827),(907,1094495670428229779),(908,213310893555784),(909,164380478373928),(910,824254950485975175),(911,222656742391880),(914,307044495029234019142147137554),(915,750248187656341085507639566350),(917,3481903),(919,1040432131183337622),(920,3186995),(921,102815008776326),(922,87421443252359),(923,136355885244595),(924,2892087),(925,1292586425543950368),(928,3547447),(929,455612715245090992391564951686),(930,62871263855890825760309384),(936,3547457),(937,11806208973589243494429),(938,990912328437588107),(939,7896026202252887867535),(940,846779546229653676),(941,224306009833544),(944,19647258430245742634549270),(945,3383631),(946,2941263),(947,3481935),(948,255041945181199821217651351566),(951,8080642294215360282803),(952,2810177),(953,3449175),(955,3514711),(957,539798683541831705747122258066),(961,34155991763780352463994912),(962,116011027513491),(964,977397681265098894),(966,972895730972352647),(967,869297544366366874),(968,3481959),(969,968361891486376071),(970,1085481323139948679),(971,990912328437907595),(972,1040440377856114857),(973,842258351797813276),(975,111610229284998),(976,1042418959786412277015595376678),(977,1445717610041311280),(978,1099011914909311159),(982,85221950218374),(984,34456525915544701768908806),(986,1008911879848984609),(987,9335146996416430424203),(988,864776900026572833),(991,4464634531228745654297),(992,8486488679886492393677),(993,133605831188693),(994,534853269544185811960295751823),(996,702640711069343775),(998,34155991763778153507848224),(1008,1094498968963309715),(1011,114363102224523),(1017,963870386016215063),(1023,55616380669045303061651592),(1024,1117015863091470423),(1026,126457662332999),(1031,871575682010008341325995057232),(1034,1974396),(1037,9150404801458388541468),(1039,116562259992721),(1044,542278793642921171429886263318),(1050,132503634411578),(1053,12322934001327489499206),(1054,1292580927314640918),(1056,1080959577744744497),(1060,963870386419859479),(1070,8265105217604838694970),(1071,4908885398647324667572932530233478),(1076,7416487435122425118868),(1080,8486466157489234174016),(1089,119860593377358),(1097,1117015867252736089),(1100,119859653853248),(1101,7896134288640320413774),(1102,9298167937122211668057),(1104,11437274089914821238809),(1106,96720965439677298989531168),(1107,711652310518341665),(1109,16913219770),(1117,1085481322938507406),(1125,792357796324581029851909455904),(1126,138553096011792),(1128,14832836817),(1129,113813011112078),(1130,1008911880251637793),(1131,11142342353119804121105),(1132,3383655),(1133,3383583),(1134,2629919),(1135,1445673074652561430),(1136,9150621011627119288416),(1137,1085484072322023622),(1138,9150593972441799458873),(1139,871584749913088801011032358944),(1140,19647110820264355939139598),(1141,103366643826715),(1142,3449209),(1143,299615645461891771489036132384),(1144,1445722008624889912),(1145,126458468450406),(1146,119311441690777),(1147,3383599),(1148,36574286124867380446691360),(1149,299615645461932312132019552281),(1150,36574286124865180886564896),(1151,12986944725439260139551),(1152,1044962120431952007),(1153,9298023790046486437952),(1154,2892063),(1155,990912328639283339),(1156,1094477525801844870),(1157,29319661219450040407744537),(1158,8117414157133615882380),(1159,1085487920612253835),(1160,11437526296992653131814),(1161,15975389310328250949664),(1162,1040449725315334286),(1163,1117024664621293736),(1164,100617260548153),(1165,9150666051479267770566),(1166,614091710584567810178229362838),(1167,1135043461982617785),(1168,118211527385238),(1169,26297162157928485549760526),(1170,837771247731761298),(1171,8043483056850581823504),(1172,220455571390504),(1173,76472675527300427052957836),(1174,1044962122311065775),(1175,1139547611231568050),(1176,19647258394216945615552526),(1177,106115288629401),(1178,842269349062525062),(1179,968361891486441614),(1180,968361891486449817),(1181,932341340871843994),(1182,529900905477604360850783690886),(1183,6752269527285920596103),(1184,3514721),(1185,2892097),(1186,1445708812874547232),(1187,75263048690878600000471176),(1188,102814874558598),(1189,133605830647955),(1190,7822356349788487794823),(1191,3099395317540793450536),(1192,1013431426891784399),(1193,1040449725382910154),(1194,76170591763467142023053466),(1195,1139531116141191322),(1196,1094495120471548102),(1197,34154552733070276633559054),(1198,932332543839166598),(1199,986406526565703831),(1200,120407194820742),(1201,3383607),(1202,36574286084320138514333728),(1203,2629943),(1204,19647073926779507122053142),(1205,2810167),(1206,16926990787607296603275286),(1207,2810143),(1208,26599578080260235488083990),(1209,3383639),(1210,133605831123122),(1211,2547999),(1212,1292563332980850710),(1213,7896026205551691227270),(1214,139103053766856),(1215,9150593984536427307062),(1216,2892119),(1217,869293696008708268),(1218,932347937941610635),(1219,106114953126063),(1220,932341891634380959),(1221,788217906391629963),(1222,87421711753363),(1223,842261101920067731),(1224,106115557187752),(1225,12618036865013211848726),(1226,1589806406616612896),(1227,986391133402873998),(1228,7637789816663504404615),(1229,986403780940742794),(1230,842269348257251467),(1231,932341340804694166),(1232,986402131471908998),(1233,6899911046515867697290),(1234,19647258394225192422604814),(1235,986406526632845459),(1236,986375739971551366),(1237,96718677764131256539545629),(1238,23879015370789649801011222),(1239,76171477315281164759916679),(1240,1085494517078286505),(1241,121508719665298),(1242,62871780463815627174445190),(1243,105563586043937),(1244,1786042),(1245,990912328639307915),(1246,1044962120432017583),(1247,1040432130981970062),(1248,8486340029205837258813),(1249,842269348726947979),(1250,138548934615101),(1251,13208413754460270542886),(1252,116560246309013),(1253,66196252509633430609363084),(1254,37222805922695227471906260298668179487),(1255,1288116356994220046),(1256,932347939015483531),(1257,14508844000472858901004302),(1258,8486340030308973068315),(1259,117657945710681),(1260,986402128519151755),(1261,3481969),(1262,1080987070167130256),(1263,1040445877024571527),(1264,8043712772873949134986),(1265,716158662750707862),(1266,968376734893449369),(1267,1116998273120780461),(1268,8080642281020750913695),(1269,64987400553562886739443847),(1270,986406530055766216),(1271,113810124980367),(1272,65289669010057027776749704),(1273,1544801199621603384),(1274,118208171532426),(1275,113812742193233),(1276,102816753819802),(1277,6899915548466227757198),(1278,842270998531358858),(1279,1918659564040838266886),(1280,279805884528830092893241999391),(1281,13872496542762679066649),(1282,113810124955694),(1283,73451135912682525975765131),(1284,136352327213111),(1285,19647258394225192691040270),(1286,100615985488010),(1287,936862532081139847),(1288,837765749099577482),(1289,1008911880251703329),(1290,1116998270905163831),(1291,990912328639144095),(1292,1117015867454570701),(1293,85222285721734),(1294,13872496542762075086873),(1295,932333094467453063),(1296,11806461178466844147744),(1297,7084261359569871495198),(1298,1139531116342493384),(1299,109411541598346),(1300,950347492976967827),(1301,111225640025575111036100625),(1302,1445686270402904086),(1303,19647258430258388293386262),(1304,990912328974688403),(1305,103915594293390),(1306,96218677321870),(1307,96768432914478),(1308,1085481323139809415),(1309,87421443301514),(1310,1089971177395691666),(1311,87420772081742),(1312,1013416029702013078),(1313,788217355763310730),(1314,113647550331341190040584248),(1315,1080969473349263407),(1316,102816283836459),(1317,10551893420373096783894),(1318,932336942758183047),(1319,86865780940825),(1320,7969961830324536705174),(1321,1013428127551529110),(1322,1094495120404332698),(1323,9298253512116429856951),(1324,1040449725315760270),(1325,8929210537655454359691),(1326,118211594215559),(1327,279800745413397015364444094489),(1328,8855301946026721869968),(1329,968387729405649031),(1330,123709622509772),(1331,968389382498336903),(1332,1116998273120706712),(1333,8154433776310325674119),(1334,106115557032093),(1335,123709890977992),(1336,13872496542762007986201),(1337,1035929630799093894),(1338,73450729886136376067539078),(1339,990912328639299723),(1340,1135043461982617789),(1341,136355885326525),(1342,58337054090517623562469515),(1343,65289853522512868277403784),(1344,87971601793159),(1345,1094477526070509718),(1346,1094477526070542490),(1347,869297544030929050),(1348,9039899997201130422428),(1349,977398780709625990),(1350,29319845722916825407553568),(1351,12987016787981636993041),(1352,1094495120471548054),(1353,981899081869263046),(1354,1094498968963555482),(1355,1013412731167121555),(1356,1013430326775750810),(1357,12986944727638752886809),(1358,118211594494102),(1359,36572404367797585294180384),(1360,100616455241785),(1361,26599578134303431016529942),(1362,8855202846491604951089),(1363,120410617782426),(1364,10551929440923711389721),(1365,1094498968359362743),(1366,127007620407462),(1367,990912328639299788),(1368,16926990841650492131688462),(1369,11806479192865420607517),(1370,120402764980251),(1371,138554371711148),(1372,986391685037965471),(1373,109412682498185),(1374,1544788004408262688),(1375,29319698144468883111936022),(1376,711654513233231905),(1377,1040449725517127830),(1378,1013413832088191132),(1379,114363102093451),(1380,986399382491603083),(1381,986376289995956366),(1382,29319698112943136233275424),(1383,26296202859679909463449626),(1384,29319698112917294823981078),(1385,26599578080272879938953242),(1386,990912328303599755),(1387,824251651682672790),(1388,100616656593031),(1389,55616491349509745386070151),(1390,557137701925110516157045162118),(1391,4612122915974116999197),(1392,87421510336545),(1393,8117553768722198642827),(1394,118761685926023),(1395,114363102478471),(1396,9003105606939157643476),(1397,111225344855148633803726895),(1398,279803768576604378913216659487),(1399,10551929453568162258970),(1400,37481017459623294560436276),(1401,990912328505090187),(1402,869297544030822539),(1403,8560329705974331457736),(1404,1040455772629557383),(1405,73451135804577987540295769),(1406,29319845722928921377816598),(1407,9298276039463033012434),(1408,36574286156395326617550880),(1409,7932924198398517813393),(1410,9150593986187239162008),(1411,986403780672577675),(1412,11437373169657520209951),(1413,36573843362462369485094944),(1414,100949475365906288218857546),(1415,1040450275608510671),(1416,827009236169709322316370542671),(1417,96718234826095207838384153),(1418,95669055742095),(1419,34156139261156903793066016),(1420,134156727500883),(1421,116008879775878),(1422,118209782145162),(1423,1040449724778430602),(1424,120960977158227),(1425,103371275130779929384542230),(1426,26599578134303431016529945),(1427,1445708812874612768),(1428,8523364151433089925258),(1429,118761684787223),(1430,12618009843415447429145),(1431,5608458770086332391440),(1432,1094478076094660755),(1433,298117762555806730137499884599027830095903),(1434,120960976511003),(1435,544757697290793403921059741836),(1436,118211594018951),(1437,1139544311555858642),(1438,8302021239699354034383),(1439,103915929870504),(1440,8302021240799134081227),(1441,972895731106177177),(1442,299610809205174961964300107801),(1443,279803768576640410460558196758),(1444,8929215044004330725581),(1445,968386083359547545),(1446,1139544311555875029),(1447,972895730301067417),(1448,1139544311555596466),(1449,73449143452635238231269527),(1450,130305953980587),(1451,116008611299462),(1452,106114953126033),(1453,29319845722916825407619104),(1454,213864339881990),(1455,83566574952471),(1456,127008761258150),(1457,9334894772295564476554),(1458,105563585519647),(1459,986391685037965469),(1460,1040450275608019079),(1461,8929066404872709161106),(1462,29319845686869884500394006),(1463,101716906573991),(1464,8965964399368870273158),(1465,968358042658750598),(1466,118207768879242),(1467,1094495670428213395),(1468,100065759666233),(1469,1842000838185549863),(1470,8486430102296889712670),(1471,1094477526070411414),(1472,1094477526137757862),(1473,534854176828936409132123234440),(1474,139100906021032),(1475,1040450275608092807),(1476,972895730502393991),(1477,66196621566123641020866714),(1478,1441253589946597408),(1479,136903762043084),(1480,14462706746241732370438),(1481,3579060207452397232153),(1482,127008761233513),(1483,842273746773524627),(1484,136901614297260),(1485,65288746528717261354746001),(1486,569498361717041308289523449888),(1487,986403230916870298),(1488,1094478076094898330),(1489,1121529911972421813),(1490,53199119357155448965939336),(1491,8855328947281171587153),(1492,932332544577454225),(1493,64684246680382504472526987),(1494,932325396946477190),(1495,103366643605651),(1496,1121530463204868153),(1497,716156463526068362),(1498,8966135536155247419546),(1499,932333094467477639),(1500,8523332624586430890122),(1501,76473708738656327737770163),(1502,15975389310327646928934),(1503,1008927827197239452),(1504,1679904787778666545),(1505,10551929453568162258958),(1506,819750800968704143),(1507,121510599155912),(1508,1094493471136735379),(1509,1121529913046376658),(1510,1121529913046393045),(1511,1094495119531794579),(1512,981902930159935638),(1513,851282596369686674),(1514,133604757094517),(1515,1094477525197996179),(1516,8375758671996754477194),(1517,113808983597127),(1518,1044962121035997319),(1519,119859250855952),(1520,1040449725315375251),(1521,9150666051479267909830),(1522,34155991763778151360233489),(1523,529893348842609483884679807110),(1524,1044962121572802695),(1525,7637672709877576908938),(1526,16926990841650492131713038),(1527,824246703410585742),(1528,1117024664621359281),(1529,111611974123661),(1530,97318457401482),(1531,116009685147786),(1532,1022413884181561479),(1533,972895730905047175),(1534,73450766923757856256327884),(1535,716152614832693382),(1536,1013428126947156118),(1537,4612122915974116933661),(1538,1116998272919207993),(1539,747675611052908593),(1540,968387729405624455),(1541,102266796220470),(1542,936862535503962251),(1543,4464548965583463874585),(1544,279798327561762288056119066655),(1545,569498361717041308289456341024),(1546,851283145454321821),(1547,103916399558813),(1548,1842004685268148230),(1549,123709890822301),(1550,851283146058317978),(1551,102816485294234),(1552,1139531114798727325),(1553,133605831155925),(1554,1040428282691068039),(1555,932356186829086859),(1556,8486322025257252274310),(1557,12654903332112488210463),(1558,1044962122311000233),(1559,1013412731167154318),(1560,936862535235526815),(1561,6936818045460759527558),(1562,7527185909015792271510),(1563,1094478076094881962),(1564,29319698112943136232964110),(1565,8597218666330316988586),(1566,1040428282691272873),(1567,846779546028318867),(1568,10551947455322220896270),(1569,12987016787981637378080),(1570,76473081472792229632860314),(1571,10403111055),(1572,1008893188419747873),(1573,7933036814230610911367),(1574,968388282986668167),(1575,1139531116342476954),(1576,532370741000900062143799582873),(1577,133606099534002),(1578,100059920670745),(1579,968374537145409671),(1580,9298023808193931911324),(1581,98416425255046),(1582,8966135548799832473746),(1583,837765749099683982),(1584,1094498968963571890),(1585,96768768565387),(1586,73450582456316567458594962),(1587,131957301805227),(1588,1040432681274695830),(1589,986402131404865678),(1590,554663938831958801190889914512),(1591,968391031765778567),(1592,67707557569739948162424879),(1593,73147133372170714242826386),(1594,968376734960574611),(1595,1040450824424702118),(1596,1040455773166624934),(1597,986376289995833483),(1598,76472638611294281631244428),(1599,13577731458945889665089),(1600,1044962121573064870),(1601,1445686270402904102),(1602,127008760782983),(1603,1139531115805270173),(1604,69520134529876093897367686),(1605,972895731106586825),(1606,963870386017198219),(1607,828762947891486858),(1608,1089992620221554834),(1609,986402128183541899),(1610,542280306091873148326349365390),(1611,8486511180284925698087),(1612,1099011909875818634),(1613,9335146996416699236506),(1614,954879131560116373),(1615,87421510402063),(1616,1040445877024710791),(1617,8043712773423704948874),(1618,1859699),(1619,1035947225669755014),(1620,74051170959814380025741344),(1621,927828394320977935),(1622,534854175943384603354314457224),(1623,34155733468823776722681870),(1624,12617969311018801094687),(1625,8265006121920630620221),(1626,62871706577752443885592712),(1627,9298276039463032750258),(1628,7600896314770914394139),(1629,12987070831177165439005),(1630,26296202859679909463449614),(1631,12322934001327489499150),(1632,968390482144624790),(1633,986391134678106271),(1634,788217906391621767),(1635,986376289995923603),(1636,792729753094414482),(1637,96217938935951),(1638,720663361822449710),(1639,8965964399368870363290),(1640,6936818041062713081990),(1641,846779546095444138),(1642,846779546095444141),(1643,299615645461891771488432029721),(1644,986401578830520467),(1645,824256600088977543),(1646,1044962122311065646),(1647,842260551761551502),(1648,8892118868581690892434),(1649,6862977016624879648906),(1650,64987511270063823201181838),(1651,8486434611399444652175),(1652,69520872336584250657857686),(1653,8523328107792261324935),(1654,8929070911222122463402),(1655,101716571013289),(1656,120406858768467),(1657,76473487157030168680571050),(1658,995415378779332754),(1659,65289410570967669760229511),(1660,118761685377159),(1661,788217356300238983),(1662,842269349196808334),(1663,1089998668676251814),(1664,1099011913835569335),(1665,833262149740863630),(1666,1080977169931051089),(1667,1135026963334570077),(1668,10551893412126692392977),(1669,8264857502583775559738),(1670,1013397337601654926),(1671,833266548458487961),(1672,102815948431406),(1673,1035937327380496551),(1674,968361891486474387),(1675,73450730012249808406995078),(1676,968370137823658119),(1677,986391685037899935),(1678,932345738918355079),(1679,1008893188151312417),(1680,2040050),(1681,73147502307052189104947339),(1682,9298276039463033053394),(1683,98967926169768),(1684,101716906614955),(1685,7600878270131204579382),(1686,136901748514995),(1687,9298086833846011830353),(1688,123158188507169),(1689,842274846687944858),(1690,933474495296642634549762899982),(1691,65289927304997658451706002),(1692,1040445325188653191),(1693,792729753027223687),(1694,788223404620783751),(1695,132503232192558),(1696,65289410557456870878118033),(1697,65289410719586457463455889),(1698,990912328639144093),(1699,9298167939323516395550),(1700,1121523315976298665),(1701,1013423729169260689),(1702,824246153117843594),(1703,8523382168583667310797),(1704,279803768724178316658479456278),(1705,123159664853081),(1706,96768768655499),(1707,65289927187896921448718471),(1708,128104850071694),(1709,7932942225441410891910),(1710,1085481321395085451),(1711,981898531710288010),(1712,255044967790932805512935505942),(1713,6936818041062713122950),(1714,896308694488260742),(1715,8855364996965891448886),(1716,66498484158208914712928410),(1717,111611974221965),(1718,4381461043096104420541146531512456),(1719,7600923336367873310753),(1720,1094475325906346131),(1721,569518312424582741825109966982),(1722,7084252339176946802713),(1723,11843318655411645177888),(1724,9150666051479267508390),(1725,123159664599129),(1726,8265069192107898028065),(1727,123154966519841),(1728,716156463458951214),(1729,914327493124898955),(1730,824246703410593945),(1731,6789226074074862731402),(1732,7637740269920173834383),(1733,936862533691826311),(1734,136354877808745),(1735,4868352776762445137906007257776264),(1736,1022437525493801114),(1737,85772108046369),(1738,1121523314097250473),(1739,968375087236792473),(1740,74962256302714915336290446),(1741,106109382369305),(1742,1013431426757615773),(1743,869298644482203831),(1744,529895163227539658547697746071),(1745,13873068568094002020408),(1746,1099011914909573335),(1747,1094495120471548039),(1748,1841989291971141638),(1749,990912328102273181),(1750,1094478076094898346),(1751,1094477526137757831),(1752,995413729243398294),(1753,1044959922549473415),(1754,101167351849095),(1755,842270998598623371),(1756,105563720744993),(1757,279803768576604364068803043350),(1758,1040432681274720431),(1759,8523238036351483216022),(1760,1040437628540108969),(1761,8080516174183870578843),(1762,136353804386393),(1763,842274846889312426),(1764,9334894773945100517548),(1765,1094495120404078731),(1766,8486430115490425069607),(1767,123158188458017),(1768,1139516821147631786),(1769,1523827),(1770,702645114417979425),(1771,1396215943801389078),(1772,968372336846889098),(1773,9150620988537844391975),(1774,1094495120403939478),(1775,1094502817254269129),(1776,1094495120404390089),(1777,11806208974138395328529),(1778,12322780866295170981919),(1779,100949106358957323512569887),(1780,11437373169657520111647),(1781,11806425149670160719904),(1782,34155991687204313848209440),(1783,1099011912090706067),(1784,968358042658816138),(1785,23878056036510077672480790),(1786,1135043461982863577),(1787,41875225666782005104206695762565955729),(1788,2398328957001978265617),(1789,1950137255880548374),(1790,126456051392551),(1791,4868293345967603203088656224075916),(1792,13873032473868390686808),(1793,279794095952431733781381193750),(1794,65289927304997659861041304),(1795,118761685672083),(1796,10588994084000590200861),(1797,6235377841068801687596),(1798,8966104026349407748235),(1799,93469830922286),(1800,792729753027199111),(1801,1013416029702013070),(1802,1094498968963342483),(1803,1040432681274515591),(1804,102816485187731),(1805,9150666051479267631279),(1806,74962256293718159898493070),(1807,114363102445583),(1808,1094495670428459155),(1809,1040445877024596103),(1810,788217906391629969),(1811,7637789812264853913735),(1812,720663361889648778),(1813,932345739992227975),(1814,1040450275608486038),(1815,968374537145081902),(1816,968386083560824967),(1817,810740302440702093),(1818,1094495670428672154),(1819,8966135553199758000274),(1820,96768768655375),(1821,792729753094307879),(1822,8302030215008878731401),(1823,131957301797036),(1824,62871263855890825760325768),(1825,1008911880251736097),(1826,73450582442805770187129014),(1827,65289927079803932852248712),(1828,2064602),(1829,9150512907648506642489),(1830,136345952133207),(1831,9298276030114096889970),(1832,96718529974000387191210001),(1833,100063678832697),(1834,76169411027718040785748122),(1835,932341891634348167),(1836,138553096126494),(1837,66496823744058005491163275),(1838,100061396852759),(1839,792727003308638254),(1840,96768433111086),(1841,8855364983771751915550),(1842,2064626),(1843,11806425149670160793647),(1844,842267148361449518),(1845,842268248410013742),(1846,11806618837439822102560),(1847,932341341542989959),(1848,10552357313124948500494),(1849,1040455773166362759),(1850,26296534923593984359268377),(1851,842269349196734606),(1852,8523373161384681005198),(1853,1982682),(1854,113257281757265),(1855,23878683284360327426474001),(1856,9150404794861318774800),(1857,792356585258722879859044245536),(1858,96723215973969593341706272),(1859,279803768724178326555694850080),(1860,1837521980522823709),(1861,29319882544327584760545286),(1862,79167991570447),(1863,869282149592932502),(1864,9187573050422951600297),(1865,6899911046514391203974),(1866,9798991883),(1867,792726452680319022),(1868,75263159371343042257780872),(1869,66196547657538609962229900),(1870,55617266144289887205113992),(1871,9298023790048297885727),(1872,19647073926776208520060942),(1873,8376917447770257617167462351634511),(1874,131945757810735),(1875,113643491624268673533354039),(1876,1094478076094881946),(1877,138553095626845),(1878,8965959888621007880326),(1879,1982650),(1880,2064499),(1881,106115557187612),(1882,2072688),(1883,96722588789153246367678496),(1884,783720353943920781),(1885,11142914363599129722894),(1886,79171347030045),(1887,1523837),(1888,127558584156326),(1890,123153423212631),(1891,1080987069696835665),(1892,119859250921496),(1893,119859251167286),(1894,711654513232846881),(1895,8855473044873370263623),(1896,9150512885652569923662),(1897,8966158069546815512711),(1898,8965964399369407144070),(1899,9298122867041077305433),(1900,711652313672720417),(1901,9298167922280885215325),(1902,8117553794562600878219),(1903,86867928424473),(1904,1581176),(1905,2064570),(1906,34155991763778151293124625),(1907,1581180),(1908,1581242),(1909,8965959893569615552647),(1910,1040445323107950673),(1911,69521167673662056447795350),(1912,986376289995858059),(1913,7121285486749087408281),(1914,8523224525001234464906),(1915,1094495120403849351),(1916,9150512881256066572303),(1917,932332544376094859),(1918,986394431937814670),(1919,12322861933837510909966),(1920,1581152),(1921,106114751733806),(1922,19647258394216945615585294),(1923,8264843959342521901081),(1924,106115422740637),(1925,846779546229514374),(1926,7084387477404552478753),(1927,7121285482350571135129),(1928,2064475),(1929,936862535235281035),(1930,842260551761551505),(1931,1843418),(1932,9335146978823103701131),(1933,10588822942266880737311),(1934,1974490),(1935,12322785372643577421855),(1936,1499200),(1937,86867928424477),(1938,8523188491805296566410),(1939,10588940058398791647246),(1940,76471457997163262328856714),(1941,14508844018487257410486289),(1942,846779545021571229),(1943,963857191877664907),(1944,990912328102273183),(1945,1139513520800653469),(1946,123159932829755),(1947,601702334598140131748141645966),(1948,1860035030454779926),(1949,1697973063901700118),(1950,842273747041968275),(1951,981898531508961418),(1952,106393737132171901589258272),(1953,1860035030454681622),(1954,810744151738237070),(1955,6899893027717902352523),(1956,66196437044629261627080842),(1957,623979815212848661163731550350),(1958,1400667868462891030),(1959,132503030800430),(1960,24181431311140196295327758),(1961,6494042131302062342279),(1962,4239521313466557384883049461858440),(1963,79170139054095),(1964,36271648864106050285371436),(1965,8043712773423704948871),(1966,1585388571379499040),(1967,12618117929806504124441),(1968,10551929459065653248025),(1969,8301976171813350318225),(1970,710614156725252678529719926816),(1971,995394484165582994),(1972,869297543829495962),(1973,1080969475833340078),(1974,529893349359176874090021732504),(1975,106115422871725),(1976,1040445325121503367),(1977,936862535235395729),(1978,123623216840921568749264910),(1979,121510397894811),(1980,1288108110657085466),(1981,9150449853946866901047),(1982,11142342363015744405542),(1983,1085494515534741673),(1984,4462672393109938779050617539387414),(1985,160950038534037874867708354574),(1986,34155069282443334821085215),(1987,4219246330294658387534535309074577),(1988,986401580642582675),(1989,29319698144469983294652438),(1990,93469629595694),(1991,6899870501473763926161),(1992,2398324455051618361358),(1993,56826413324833400558870668),(1994,12617969311017995788313),(1995,1035945575932190859),(1996,7637740264971633303691),(1997,127005875298350),(1998,113813212414094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573637,get4 s2573637 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573637 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe743f7861b157d 0x2e041a7811504b2 0x10bc30288971506 0x135c25e8a5912ea) (w 0x17403284bf09c6 0x73419887e70586 0x2a0c08a8afc8c37 0x25d444b842f0c0a)) (q (w 0x12fc26b8a59097a 0x2b1c76d806300b6 0x1b14198861b07a2 0x19b447c88c48c37) (w 0x341c1bb8d0106fa 0x25240d180fd06ea 0x2c19880f5035a 0x1fbc4538ca886ef))) (q (q (w 0x2e040978c9906fa 0xcc413a872f0bda 0xcc44fe8ba107a6 0x14340a185568bdb) (w 0x17b446248a7888a 0x1b1430d800b06ee 0x1b2c2758afb0d96 0x1f9c56383d08bdb)) (q (w 0x17b62f688ae8c37 0x135c29885271a01 0x229c005861b140e 0x12fc5a247e78662) (w 0xcc40e6861b07a6 0xdea503c567044e 0x2bee64c8def1a66 0xb0c1e989650cda)))) (q (q (q (w 0x2c1bb8a851742 0xcc42b3838f140e 0xcc457d4a07844e 0x2bee5d08a850586) (w 0x29ec34f8e211151 0x2c1bb8ba115f6 0x1d446f14377919e 0x1f8c4e88787107e)) (q (w 0x12fc271864f0bc2 0xddc0e6861b07a6 0x1b2c1988227140e 0x1f9c44988790d8a) (w 0x22bc2f681590d96 0x340407e8afa86ef 0x22bc1bb84ea8bdb 0x192c4ef43778d96))) (q (q (w 0x1124541860f0046 0x283450f47e784f2 0x281e100800511aa 0x287e016802b1505) (w 0xddc4d787e70be1 0x1b4436286cb1112 0x1a64315437785c6 0x1f9e3cc860f155a)) (q (w 0x295c2cc86b91741 0x122c2f88aab0cce 0x26be6d780050662 0x12ec7ce84bd0fce) (w 0x36bc19880290046 0x26bc25e47e7943e 0xdec01282791f3a 0x1f9e50f83310fce))))) (q (q (q (q (w 0x1d624d7c0251dd5 0x19fc35c8a6913f6 0xcc43338a570d2a 0x60427c8aa295f7) (w 0x15841ac89f91a02 0x183c34c888d0762 0xcc457d85f10f32 0x8344408a83022a)) (q (w 0x209c3f882e310de 0x2a0c09c814b028a 0x1e664d78daf143e 0x1a341518bbd0f79) (w 0x1ae44468dad0c2a 0x199c52b866d0d2a 0x9e441f88870be2 0x21bc3cc825b04e6))) (q (q (w 0x36bc1be87e71116 0x1e661bb833105c6 0x1f9e79e82c3175d 0x2592440cbaf0015) (w 0x3adc7a04b458ac2 0x1de44b987510efa 0x1ae468084f90a82 0x2ef61e988010dae)) (q (w 0x3cbc5de8c2f1589 0x2bec2f88a59112e 0x2e640e6834f022a 0x2ef64608b999702) (w 0x29645de8ae11e5d 0x10bc6878afb0be2 0xb0c02e8065097a 0xcc430d84bf078a)))) (q (q (q (w 0x2b860e6834f1702 0x1f2641887c910f1 0x2ef67218afb89c2 0x1b1c43a85ad16d9) (w 0x21cc405869f10fe 0x343c5cc4c99904a 0x20ac34f883907ea 0x12043a388db03ce)) (q (w 0x32642178063069e 0x6040e6819d035e 0xbbc41f81a7022a 0xdf419883d100b6) (w 0x237c4194b999702 0x2ef464c8b99081a 0x6bc031805b097a 0xf440c0819d034e))) (q (q (w 0xf4c5c0837d15c2 0xcc430d84bf039a 0x12cc2ef48df822a 0x138441f8c711bd6) (w 0x103c1788aa518c6 0x1d1c02d8061097e 0x13842ea44b38efa 0x16b42ef45d59c86)) (q (w 0x250441c86c7105a 0x20fa552c74f0d3e 0x103c6f582f118c6 0x20cc3cd882b154a) (w 0x175425988db03ce 0x60425f81cd07a6 0x12ce0d781a7033a 0x81472184e10fa5)))))) (q (q (q (q (q (w 0x12cc412880b1932 0x6040ce81a7035e 0x454198861b097e 0x17c42a78aaa840b) (w 0x962259c4bd0db6 0x12cc1378605176a 0xb0c02e8065097a 0x73446f8205150a)) (q (w 0x2a141618d32840b 0x199c35c8a568967 0x36dc53945d58662 0x12f42ea860504b2) (w 0xd54259806300b6 0x8141bd83750522 0x328a102c331039a 0x9645198a750c0a))) (q (q (w 0x12cc0d6829106b2 0x1ae448f842b06f6 0xdd400585ed0d2a 0x1384549461b8662) (w 0x3962059c72f0166 0x1e6e3a388db03d2 0x237e439869f10fd 0x17aa3cdc79b081a)) (q (w 0x1fc3cd82010f8a 0x1b5c48f85310c36 0x6040d681a301de 0xf4c25986b914f6) (w 0xd6434a83b106fa 0xa44102800b0bda 0x12ce198837b06ea 0x1b5c48f842b0165)))) (q (q (q (w 0x256c41240b38d2a 0x1b1c72181e91066 0xb8439686f30166 0x181479f837d00fe) (w 0x6b4151883f14ea 0x3b5461f86e90302 0x9642598ba11b5a 0x81400585ed06b2)) (q (w 0xdec1ba829104b6 0x252c00540b38662 0xdd405985d51742 0xac2059c2050662) (w 0x2c3f38f3d16a6 0x1fba259c2050166 0x1d1c206887d14e2 0x273c38588db11da))) (q (q (w 0x28c03f807b0402 0x1a1421582b113f6 0xdf41b6869514f6 0xd7435c8e550966) (w 0x4fc07687e70cda 0x4bc2f68f3d01ea 0xf4c58e800b112e 0x81405981151102)) (q (w 0xcc417187991112 0x69c6a6407b86ee 0x3b624088c08167 0x8644188d850ff5) (w 0x22ba07ac201040e 0x23c4240420589d6 0x12ce0d58b8a86ef 0x319c31c825719e5))))) (q (q (q (q (w 0x2d8c51e82b08bab 0x6ac5b58007000a 0x11fc25e461b800e 0x11da3ccc0af088e) (w 0x2a8447744778122 0x12ec45b802b005a 0x2c423cdc09d1c46 0x6b479447c5834e)) (q (w 0x23c664184808fcf 0x96c12f8d79116d 0xc8c19c8a9f04aa 0xaf445b491f8be6) (w 0x313c56a89ec939f 0x17724f6c43f12fa 0x15742f04a338aba 0x295e6968372947b))) (q (q (w 0x3ada3f3c0090fcd 0x13ac36288c11aee 0x225c36388af0aba 0x1469088c507a6) (w 0xfdc40b80f51112 0xfb443c8e7b035e 0x20c2539ceaf1cca 0x33fc0a486131402)) (q (w 0x27b46df826f1182 0xfd412c84eb0d8a 0x3d40028d2107e2 0x39ec0d783f7102e) (w 0x3abc73283ed10f2 0x280636388ae93db 0x39944448a7313da 0x1aec76e49ed907e)))) (q (q (q (w 0x399475787e713da 0x25cc22c49ed9cf6 0x225c4eb874712ca 0x86408a814b081a) (w 0x9b43fd8379071e 0xf4c4f6800b15b2 0xfd412c83ed10f2 0x23141fb881707e2)) (q (w 0x3abc3f388c31a42 0x7fa22cce7b1cca 0x6ac41849ed815a 0x21e473d80f5040e) (w 0x39941fb881707da 0x296c5394a759d5e 0x313a539ceaf1cf6 0x22ba550c4290a02))) (q (q (w 0x2a962d385bb181e 0x11e43068a650409 0x20c46f28921085e 0xf446ad888906d6) (w 0x11ec032805f090a 0x2a8456a85a1085a 0xa7c41f85f314e6 0x1d1c3b18291053a)) (q (w 0xfdc40b8219081a 0xe743fd8aa506fa 0xfc41fa825908b2 0xfb443c8d21118a) (w 0x6bc0028e6507a6 0x105a102ce7b1d5e 0x20c408a81ab13da 0x29c432b8f5f0a86))))))) (q (q (q (q (q (q (w 0x3abc73d889713ae 0x93a1b5c7fb1186 0x7fc0fc80990d8e 0x1b1465f88c0882f) (w 0x22243638091115e 0x3ad2570c47b1cca 0x31e42ac88b711de 0x105c4188ae117f6)) (q (w 0x52c1bd83c30b42 0x2a94102800b06d6 0x1d2c3b1897311da 0x1fec10c840d0e8e) (w 0x11641be839d0522 0x39ec2f9883f0fce 0x9641f6887907a6 0xfdc40b83f107ea))) (q (q (w 0x34844628eaf1cca 0x34f430a8c7e840b 0x39cc1e088b71cde 0xfb443c85f318ae) (w 0x8141338d21118a 0x39941f883f504b2 0x6bc267436b9d5e 0x276c1b5800b055e)) (q (w 0xe3c552840d0e9a 0x23141f6887907a6 0x99c0938a751a42 0x3abc1f883f504b2) (w 0x399473d86c51182 0x4f456b4127840a 0x81413381270ff6 0x39941f883f504b2)))) (q (q (q (w 0x2b6474941279d5e 0x9641ce812714e6 0x3abc73283f107ea 0x267c496880486d7) (w 0x45441886130356 0x14fc2a18f5f0d22 0x1d1c3a5897311da 0xe3c4b2840d0cae)) (q (w 0x225c1b587fb13ae 0x39ec2f98a75024e 0x39941f6887907a6 0x230c69088c51d5e) (w 0x1b0c4624127840a 0x225c73a865b040b 0x205c10c812710a2 0x21e41e988c307ee))) (q (q (w 0xdae7578e6507da 0x22bc20bc6d11181 0x1a3450182630c2a 0x5436e86590e42) (w 0x7ac0c28183145e 0x20c445086d90232 0x2a9451883390966 0xb5c1b58d21118a)) (q (w 0xfd412c82811cf6 0x1d1c4b188db07e2 0xe0c206874b11da 0x205c10c812710a2) (w 0x21e41e988c307ee 0xdae7578e6507da 0x81473285671401 0x182445b44599cca))))) (q (q (q (q (w 0x244412d825f0967 0x259434886590c26 0x20fc22c8d21118a 0x1d2c4b188ed06d6) (w 0xe0c10c840d0e8e 0xfb443c83d30be6 0x399475783f7102e 0xdae461812710a2)) (q (w 0x3cc43c28d230015 0x11660d5861b142e 0x96c12f86130965 0x258c47689110d22) (w 0x103432c87470e96 0xf4c2f9820712ca 0x21441c283f7102e 0xfb443c88c3024e))) (q (q (w 0x2d6a259ceaf1cca 0x169c2dd88af0442 0xfb443c83d31cf6 0x399475783f7102e) (w 0x12cc22c8830899f 0x133c1f88e7b107e 0x21e40938851070a 0x12ce7578e6507da)) (q (w 0x8dc4448eff115d 0x7e44cf807f0fba 0x1d8c08a81ff013e 0x103432c8747145e) (w 0xdac3fd83d312ca 0x3cc423d81ab0966 0x21441c284cf1cf6 0xfb443c88c3024e)))) (q (q (q (w 0x2802259ceaf1cca 0x1ac0e144cf8442 0x1bb46d486eb020e 0x177422e8e890dfa) (w 0x1a4436388af11fe 0x23b44a08125023e 0x1d3c4188a2f0e0e 0x19c433787490e96)) (q (w 0x259420684b30cb2 0xf4c4628385099e 0xfdc40b83ed10f2 0xfc41fa82590502) (w 0x49c4288eaf1cca 0x399436188c306d6 0x41e3638e6480d7 0x3a243ad84cd0bbd))) (q (q (w 0x1d3c46d89411eea 0x15942b1840d0e8e 0x10e402041c3870a 0x10b425f88891182) (w 0x177c24784c10996 0x604744875b1542 0x236c4a081e91eea 0x103444b87470e9e)) (q (w 0xe142ae85650ac6 0x39ec4578d21118a 0x205c1f6887907a6 0x1564093885107ee) (w 0xfc41fa825900d6 0x39943638eaf1cca 0x22bc0e182048083 0xf4c02087dd020e)))))) (q (q (q (q (q (w 0xfdc40b83ed10f2 0x49c4288e651d5e 0x2cac517404180d6 0x185432a86590bf2) (w 0x23b461688b71b46 0x225c3a3874b11b2 0x23141c2855d081a 0x1b143618d591182)) (q (w 0xfb443c83d30be6 0x39941f883f504b2 0x1564461812710a2 0x10403f8eaf00d6) (w 0x2eca020ce651402 0x812083c1ff19be 0x142c45788970aba 0x2c4005899b152e))) (q (q (w 0x6ac0a881070156 0x399473d80411062 0x1ac1b587fb024e 0x133c40b40419d5e) (w 0x70e04281c282a3 0x27ac03e87050bbd 0x1c64444848f0b66 0x2c03f8091022a)) (q (w 0x6bc0f481e70116 0x214440b8181035a 0x544020883f024e 0x39ec1fb83ed10f2) (w 0xfc41fa8259007a 0xdac3fd8eaf1cca 0x16846918b628117 0x28c43ee808b0672)))) (q (q (q (w 0x225c0e188db1282 0x158c41887470e9e 0x11646f5855d0aca 0x1aec46088c5115e) (w 0x20fc36286c30d8e 0x214403581510082 0xfdc43c8817024e 0x39ec1e983ed07e2)) (q (w 0x273a020ceaf1cca 0x1d1c44488f7052a 0x18f42408c11112e 0xe14151883109be) (w 0x17cc42883af08b2 0x23140208eaf1cf6 0xbe436388af0d86 0x23043648879107e))) (q (q (w 0x1ae4618e650d8a 0x28ac0a58a630fb9 0x17cc14a88b709d6 0x1b0c46286c51182) (w 0x22e73286c7115e 0x49e59981151495 0x52c604807f00a1 0xa5404584eb0f4e)) (q (w 0xbe445786c30be6 0x137c36288c110f2 0x22e73286c90d8e 0x131409388db0d11) (w 0x9e4305412785f2 0x17cc3098615116e 0x1b0c46286c51182 0x12fc3cd41519cca))))) (q (q (q (q (w 0x54477287cd0fba 0x225c52d855d0016 0x137c09388890116 0x1b0c4628eaf1cf6) (w 0x21e417c86c7115e 0x399436288c10d92 0xac416386c08117 0x3cc41e580650e6e)) (q (w 0x20c40d58d1b142e 0x20fc03587e70116 0x1b0c0208eaf1cf6 0x5140ff406b9cca) (w 0x1b020a8c1ab0156 0x168415487371c7e 0x1b141e683cb0b3e 0xa5c6d041c38d86))) (q (q (w 0x315c66d837306f6 0x9cc15483c704b2 0x13141be86f08503 0xbbc1788889017a) (w 0xa046698e6f0e3a 0x9cc0a8883109be 0x22dc2758615000a 0x1b2443c85f31c36)) (q (w 0x1b0c46286c51182 0x1ac0e186c7115e 0x39ec7328eaf0082 0x22242118c12817b) (w 0x14ac36085d50f32 0xe1431e88971ce6 0x68472188511062 0x231436388af0356)))) (q (q (q (w 0x230436488790d86 0x2c2f980bd0d8a 0x1ac0e181ad035e 0x39ec7578e650082) (w 0xc345d341519186 0xac01184ed173a 0x225c73981510276 0xe14154863d04b2)) (q (w 0x21441d788310016 0x6b40d581af1c86 0x1ac0e181a1017a 0x1047578e7b0be6) (w 0x1b1446086c910f2 0x1b1c45786c3118a 0x79a035c8c31cca 0x4640c080bd9eca))) (q (q (w 0xce43fd83cb0ace 0x10475780071c62 0x18f444b897d0b86 0x205c1108851070a) (w 0x22bc73d806b0b8e 0x21e436188c50d8e 0x399436288c10d92 0x142c6d841519186)) (q (w 0x225c0a8800b175e 0x23040208eaf0c7a 0x205c11085c30d8a 0x22bc73d806b0b8e) (w 0x231442883850d8e 0x1b2443c88c30d86 0x2ebc7a441519cca 0x6ac1e5833901fe)))))))) (q (q (q (q (q (q (q (w 0xebc15781511062 0x5460208eaf1cf6 0x22243ee83030f05 0x1b1446080af0136) (w 0x171c40b82210b4e 0x21e436388af1cf6 0x2f92140ce650d92 0x2b643ee814b1126)) (q (w 0xbc4693830d1346 0xa0417689fb05de 0x13ac30a800504e6 0x17cc0a88e1b116e) (w 0x231436288c11d5e 0x171c40b82210d86 0x1b1c4578e7b00d6 0x54673286c910f2))) (q (q (w 0x9c1978b4b0761 0x7fc4f682531b6a 0x6ac00281450562 0xa0442f8c328503) (w 0x20c40d58d1b0796 0x10475787e70116 0x1ac2e186c30d92 0x54441f8e651cf6)) (q (w 0x96c5b088b68117 0x1d1c47b82db057a 0xebc1c282a30902 0x20fc17c808b10a2) (w 0x171c40b822102a2 0x39ec2f9806b12fa 0x1b2443c80411d5e 0x1b0c46286c51182)))) (q (q (q (w 0x1ae73286c7115e 0x80410a85891061 0x21e40208eaf1cf6 0x399436388af0d92) (w 0x1d64195891e8117 0x10475782d705f2 0x214412b88c51182 0x17e422d843282a3)) (q (w 0x1bc475386910926 0x185427986550cde 0x646bc88b71b46 0x17cc54f836504b6) (w 0x1d1c46c89631182 0x1d344ed874b11da 0x230c46283850822 0x2c13b8d788503))) (q (q (w 0xf2c38a8da3035a 0x23b414083230cb2 0x39ec2f984110e96 0x1b1c45780411d5e) (w 0x2314428838504aa 0x21e40a8883f1186 0x399436286c30d92 0x25b42118b5e8503)) (q (w 0xbb444b825b1812 0x20c4276809b0c7a 0x6040d681ab0016 0xe1436388af1cf6) (w 0xc0c3ee88c510a2 0xbc466982af1182 0x3abc46180410502 0x1ac0458151107e))))) (q (q (q (q (w 0x1b1436186c910f2 0x5ec12542959cca 0x7fc06980cf11a2 0x13b404d807d006e) (w 0x2c2e1897d0b8e 0x70c4fc832b06a2 0x1f7415782950796 0xa04178830319a6)) (q (w 0x3abc73d8151107e 0x21e436386c30082 0x399436288c10d92 0x1f6045806b04ae) (w 0x224c1be8f651551 0x336c1b988970ff6 0x2c418827318ae 0x1c540c081ad0356))) (q (q (w 0x1f419383cb0eb2 0x22bc03582570116 0x1b1c43c88c1118a 0x39ec36486c50d86) (w 0x1060208eaf1cca 0x1ae0ad81c10819 0xdd203ec09d1471 0x834592408b96a6)) (q (w 0x225c4eb81451062 0x2c27c8ed30e5e 0x1e9468085ed0be2 0xd6443c88c50ff6) (w 0x22c1c883950726 0x7346d687590302 0x54612b80411742 0xbe446084e90ca1)))) (q (q (q (w 0x39fc35187dd05e2 0x39242d080f5156e 0x2c540328c6b1112 0x6bc41f8a850546) (w 0x143c00582750c06 0x96c40b85070be2 0x39243d28d011b5e 0xd541a783ef10f2)) (q (w 0xf4c1f383f106ba 0x3d6020825702a2 0x53c79881cf1595 0x10472484050a12) (w 0x225c4eb8542829f 0x20c40c481e682a3 0x5446e58d5b1146 0x10343a388db12e6))) (q (q (w 0x53c1fb88170432 0x2e041be839d0ff6 0xf4c748826f118a 0x2dfc08a82c304b2) (w 0x240028041078a 0x62627c887900ca 0x199c0e0c6b91c91 0x251a0e1c0410be2)) (q (w 0x73c0a7839f0086 0x1af453d81d50b8a 0x199c0e185a11512 0x1045bf81890be2) (w 0xb0c58a80f504b2 0x27f40328009000a 0x168c0e0414f878a 0x2aac2f88e9114f6)))))) (q (q (q (q (q (w 0x194020814f1a02 0xb0c12c83c513fa 0x1ea0a7c2e301ea 0x1d1c46d81e90122) (w 0x6260208207081a 0xdf40c48d9f10f1 0x205c00588311b5e 0x6840d781ad0356)) (q (w 0x2a140c0883f07a6 0x20c20c4c041029e 0x1d1c46d81e70166 0x86408a8f3d081a) (w 0xe7414887fb1506 0x104542818106fa 0x70635c86668167 0x2e0413781c38be2))) (q (q (w 0x21e412c88170166 0x39241f683f507ee 0x3d4020814f0312 0x6bc72440b387a6) (w 0x3cf412c800b07ea 0x36bc5c0837504ce 0xf1405980f50082 0x6bc78c8e48829f)) (q (w 0x6cc6e341898082 0x252c0cc81a30be2 0xb9a0d9c041035a 0x26bc1398d03167e) (w 0x53c0c481b30016 0x2cc07a8041078a 0x340427c8150829f 0x25943a3866d12e6)))) (q (q (q (w 0x1fec10689d7081a 0x20c43208879118a 0x34cc1cb839f073a 0x2d4c12c8a0d06fa) (w 0x2a1408a82a9055e 0xf4c059814f16fe 0x3cda059c0f50082 0x20c44d7820d09fa)) (q (w 0x2834440889713ae 0x2a0c32088c50ff6 0x99c1cf839d10f2 0xaa40458259072e) (w 0x6046d681cd01ea 0x22e02080b31742 0x39243a381a11cd9 0x83436188db118e))) (q (q (w 0x60443c83b11ec2 0x225c17187fb06fa 0x2204418814b0272 0x1040e68ba1141a) (w 0x205c0d08e48829f 0x1c9c26f82070d8e 0x21e403d809105c2 0xdf41518ba105c6)) (q (w 0x36b40a78a8304b6 0x22c41f875904a6 0x62602080f50166 0x38dc62881ef0761) (w 0x2c36182790be2 0x20c40d581a31c92 0x3d40a78a830312 0x1d6412981cd1742))))) (q (q (q (q (w 0x1040598dad0116 0x36bc44083748117 0x10405981cd0116 0x22a410c8b448117) (w 0x204444887fb10e6 0x19b432e86bd142e 0xfdc1f683d30082 0x3d679c87468167)) (q (w 0x22a410c840d0ac2 0x204444887fb10e6 0x6263618ee2829f 0x3cec53841b38116) (w 0xd2a0e6c66d0cd6 0x1b1c46088af1b9e 0x194c13a883f0d8a 0x21e40a48dc5022a))) (q (q (w 0x4d43fd8ee305c6 0xdcc0d988c506ea 0x199a0eac08b0082 0x7542f881cd839a) (w 0x6cc4628dc5071e 0x52409a88970ff6 0xb8c43c8375022a 0x256c46041d58082)) (q (w 0x7fc0fc807f0402 0x9e4362883f12c2 0xec45a885f104ea 0x21e412d836d0522) (w 0x10477189b905c6 0x1a1c0ea837d0116 0x1b1c6e741ef82b2 0x19d45e086188497)))) (q (q (q (w 0x56c1c483d70a4a 0x2194125840d0822 0x3afc77180410ca6 0x1a44229815910f2) (w 0x1d4438187b30d1e 0x22ba137c77912e6 0x7ec100828191f2 0x19b42d385bb00be)) (q (w 0x13e4334859f0b4a 0x6a43db826f0a86 0x5140ea837d0016 0xdec0a48897027e) (w 0x3b8c4dc82e303de 0x17c42fa808b0082 0xdec0a48897039a 0x7541be804103de))) (q (q (w 0x24c643824e839b 0x25840ff81f900be 0x1b1c28782790b26 0x19fc5a886690be2) (w 0xb8c1bd82910762 0x1040458ee31372 0x37140e641ef83aa 0x5640f781150292)) (q (w 0x2b9400541cd8d0e 0x35ec70685091792 0x3b8c02085590d8e 0x17c20f7c1351372) (w 0x9be63085090b3a 0x17c413c89610bf5 0x3b8c02086690cd6 0x3aea14ac08b1372))))))) (q (q (q (q (q (q (w 0x6a40fa883f193e 0x17c42c982750d8a 0x1ecc347866d0cce 0xdf43bc89730dea) (w 0x3b8c0f7825b03aa 0x4d41bd82950a1e 0x22c4dc81cd0ff6 0x1b146c742db8082)) (q (w 0x1adc33342e18c06 0x5bc0b885a105c2 0x7d43db805f046e 0x2c0ff81f91df6) (w 0x4d41bd827912c2 0x1044471884082df 0x8cc3a882730b32 0x1ef400581ff0402))) (q (q (w 0x1a3c4ec8ce719d2 0x199c218866d1112 0x10bc0b785f1116e 0x143c28382db0a7e) (w 0x9bc44b829509f2 0xe7409a837b03de 0xb8c43c81cd0ff6 0x22c0208ee31372)) (q (w 0x3b8c10281d506fa 0x6fc0c7416f8116 0xee4025800f801e 0x7ac06e815d02b6) (w 0x2fc381840d037f 0x2a8c2a187790ea2 0x79a0e6c11b041a 0x1ef405f8703037e)))) (q (q (q (w 0x19dc462868f12ca 0x73427c86690cda 0x163477180410236 0x5bc418820d1372) (w 0xee4007411b8116 0x7ac0ae815b0092 0xdec08a8b1d03ce 0x1ef405f870301ba)) (q (w 0x2314148868f12ca 0x19b41ac86770762 0x46c44b85090cd2 0x3b8c0208879041a) (w 0x5bc41889b90b1a 0x3e1be808b0ff6 0x111421f897d14ed 0x369c4ac85f10016))) (q (q (w 0x10463085091792 0x12604589b91dc6 0x156402486c31b89 0x22c77182e3001e) (w 0x37141c7811a801f 0x21e446287fb112e 0x20fa08dc1b305c6 0x104417884ef01da)) (q (w 0x19b434787bd0ea2 0x1242f886690ab2 0xe3c08d8c610a12 0x23141718879041a) (w 0x20c44dc80410366 0x3c04587fb02de 0x3e0458ee30d8a 0x3b633e85070cd1))))) (q (q (q (q (w 0xb7a08dcf131369 0x268425e41bf9d4a 0x26e403f80911112 0x6043528e42839b) (w 0x150c0f681eb09f2 0x1ca439687730de6 0x35ec36281cd037e 0x181408a812f112e)) (q (w 0xdd46cb825b0052 0x5bc4188ee306e6 0x3c1718879118a 0x20fc04581b31372) (w 0x3b8c36385f11b7a 0x1246bd412f8116 0x6cc46286c70ab2 0x1862024c08b1dc6))) (q (q (w 0x3de425d41bf8692 0x167c55781810876 0x3640b88478839b 0xdec4208603007e) (w 0xb4c08a842f0e5e 0x225c36085430a7e 0x73427c85090cba 0x169c2f886c5085a)) (q (w 0x12fc4b283d311f2 0x25cc05f88af11fa 0x1d4420882f10f66 0x137c024868f0f7a) (w 0xe741c982590d8e 0x104076837d10f2 0x3b8c4dc81b3118a 0x20c4007812f0732)))) (q (q (q (w 0xad20e6c08b02de 0x79c16a81150e5e 0x28940c08483093a 0x18cc360865d189e) (w 0x104417881cd084e 0x1ef41e98751017e 0x23e434789650b4e 0x1b1c45784df0be2)) (q (w 0x21e41ce839304b2 0x104097837d0732 0x20c400781b3118a 0x22c77189b902de) (w 0x120c2c941cd8092 0x45425f837b094a 0x25cc4a085430bc2 0xb3c20687470e9e))) (q (q (w 0x137c31986c107a6 0xe4c12c86c7115e 0xdf41cc8879073a 0x5bc418800f025e) (w 0x143c27c80491dc6 0x19b43348509112e 0x22c02089b9039a 0x49c3cb888883ab)) (q (w 0xdec41f86050b26 0x1b1c45784df0e5e 0x6cc462839910f2 0x19a4287816f1062) (w 0x1b1446081cd0cda 0x26e42f8812f001e 0x49e04580411dc6 0x2bcc3be8c431111)))))) (q (q (q (q (q (w 0x150c556800b12e6 0x49c08a836d0272 0x22bc26f81d5085a 0x5bc41883990d8e) (w 0x225c28784f90092 0x73433686690a12 0x4bc00786c51182 0x3b8c4dc80ed0be2)) (q (w 0x20fa093c08b0082 0x4543a8872f0902 0x16542ee88290f0e 0x230409385a71eee) (w 0x19b43348509112e 0x137c2f886c5039a 0xe6443c86c7115e 0x3c020812f06fa))) (q (q (w 0x3b8c4dc816f1062 0x2802024c0490116 0x3b8c66d872f09d6 0x49e04581b3001e) (w 0x22c097c6c71dc5 0x12bc55a85dc839b 0x2fc3b3877d03d2 0x14fc3bc877512e6)) (q (w 0x10c40e688af1af6 0x19ac27c88c5116e 0x26e40248c61112e 0x20c404881b30082) (w 0x49c41f808b02de 0x7a459a84ae839b 0x1de43ba80bf0ece 0x2e5434541d58a7e)))) (q (q (q (w 0x2bb475a41ed8f66 0x7a40c085a108f6 0x75421781ed11b6 0x1adc0488ee31372) (w 0x3b8c46288af1af6 0x19ac27c86670cda 0x26e40248c61112e 0x5bc41881b30082)) (q (w 0x734093883f0116 0x75648c868e839b 0x22c77186c70399 0x9b413e41cd822a) (w 0xdec579800b04f2 0x1c241be88fd097e 0x35ec45781270cda 0x4540e688890d8e))) (q (q (w 0x231477187e10cce 0x1044dc804918c2 0x23e2093c08b0366 0x35ec09385a71232) (w 0x231408a86c7115e 0x22c4dc8c611dc6 0x10402486670cda 0x1ecc0ea41278366)) (q (w 0x1b1c6bd854312e6 0x199c3368ee3118a 0x318444b866b09f2 0x22c02089b90092) (w 0x7aa0e6c1270366 0x60405f8c451c3e 0x13ac2a18aa30ef2 0x26e477188af1af6))))) (q (q (q (q (w 0x3b8c3638897118a 0x11a466e41d58272 0x2fc0f68a4b089a 0x13ac2a1877912e6) (w 0x222436388af1af6 0x225c4628ee303aa 0x35ec7c541d58272 0x1b1c0f6c897115e)) (q (w 0x49c0e681d5097e 0x2314007816f1062 0x318477180ed0366 0x199c336808b1372) (w 0x104024866b09f2 0x1b1c17184de801f 0x3b8c0b78831001e 0x3b4020400f8116))) (q (q (w 0x2a024c9b91dc6 0x3b639a808b9de2 0x20c43fd87dd0e2e 0x21e426f82270452) (w 0x26e477180410d92 0x49e100812f115e 0x26e40b7ccc701d9 0x87c3ee821b0ff6)) (q (w 0x6ce10082091062 0x6cc40b85c7024d 0x4bc45789b91dc6 0xc5c1d2841e824f) (w 0x1b45d484888367 0x1b2443c41cd80ea 0x7be1fb8b6683ab 0x22bc4db83711a61)))) (q (q (q (w 0x7d609386c90d8e 0x205c137c209115d 0x16240d0827d9062 0x49c72482010796) (w 0x22a14ac1f50daa 0x20c43ee8cc702aa 0x86c104821f0ff6 0x39241008817115e)) (q (w 0xfa41f5841304b2 0x49c36a829507ce 0x3364005420983ea 0x2c402e82958046) (w 0xad656581f9162a 0x2c2f8830d1849 0x1b340328cb713fa 0x16f43ee8e211b56))) (q (q (w 0xad441884df0422 0xfbc1f983d104b2 0x49c10080410342 0x82443c81f51c92) (w 0x1fec0b787dc856b 0x81c10c821d1062 0x80443c82b5102e 0xad610481f51c92)) (q (w 0x172a0d9c2490365 0x26ec53b4249848e 0xb4e2138e30859f 0x3a8216ac2331f1d) (w 0x11c47aa42db841a 0xc9e02d893c85c3 0x164208dc0050235 0x69c7a3432b841e))))))))) (q (q (q (q (q (q (q (w 0x1ae10c806a865f 0xf92060cab90181 0x22400843399f0a 0xd2e2b3834a8023) (w 0x13aa1a7cc951571 0x1419343598d0e 0xdae0048414864f 0x42197c0a5065d)) (q (w 0xad41e54011843e 0x6845b2421f824e 0x392455c8831043e 0x49c0fa8209056a) (w 0x7d62b98da6824f 0x82604282f71e09 0x31842ab844b0be1 0x79c44b81150a12))) (q (q (w 0x87e093804115de 0x1f7215ac5791b4d 0xbe4181883f184a 0xdb617886cb1182) (w 0xbe441f80af1f01 0x10c444488e31182 0x16642cb8547085e 0x22dc335897509f2)) (q (w 0x225c094836d0be2 0x10341c288c5056a 0x236c3b98747081e 0x1b643fd821f0e16) (w 0x231c40b885107c6 0x49c007804110f2 0x6b400581a10302 0xdb67248ee3035e)))) (q (q (q (w 0x3ac34743738d9e 0x157478040eb8a86 0x13e45ea8a708713 0x14f402081510ff6) (w 0xe244624391918a 0xe5e65d8f008713 0x231c40b83730712 0x49c10f88db0efa)) (q (w 0x6b400581a10302 0x3b8c1b68e49035e 0xf2c53d859e86e7 0xebe23d883a8733) (w 0xf960c7804b1785 0x28bc3a380e711b6 0x27f21f4c129081a 0x365220acee31e4a))) (q (q (w 0xbdc79544238876 0x24c41e7862e8867 0x27f40328c6a879f 0x1fc048888907a2) (w 0x39247718127079e 0x3c428812906e6 0x1b2c46243cf85ae 0x1d1c22cc40d070a)) (q (w 0x243c4448a4b11b6 0x49c1e589fd07a6 0x4a41b98e491dc6 0x230416b800f10a2) (w 0x18ea1e7c3cf05f2 0xf3c43c445b85a2 0x11a627c85a4879f 0x123e38587730a86))))) (q (q (q (q (w 0x7ac24786cf0711 0x31ac44443898252 0x17403283890122 0x49c1e783d113fa) (w 0x21441b98e491dc6 0x21e21c4c2d7001e 0x1cac21988d70d06 0x1f7404281eb0e1a)) (q (w 0x3c42881290712 0xdcc7718a49024e 0x23021c4c00f10a2 0x236c181874708b2) (w 0x2bba1e7c1eb1262 0x28bc3a387b111b6 0x231440b83851566 0x194c19f867b07de))) (q (q (w 0xf4c09483b30082 0x151c2fb86468867 0x258c4b989db06d2 0x103c26987470e9a) (w 0xbc436688af1182 0x23140058e110d96 0xe1406d80e701d2 0x16341d983e9031e)) (q (w 0x964724807f055e 0xf3c04080830866 0xb0c093812907a6 0xe2441f83d10796) (w 0x3b8c007885106e6 0x1b2c46040db918e 0x103c1c28303118a 0x2bbc46d8747081a)))) (q (q (q (w 0x10cc72a81bd01b6 0x20c04085f1116e 0xf2c1e98879079e 0x21440948ee306e6) (w 0x2064638127001e 0x10ec21685c51c69 0x35641358e550c1e 0x20e635847f04aa)) (q (w 0x10b413b8aad13bd 0x19a428785070016 0x204041825906ba 0x21c4448c6b08fe) (w 0x49c02083cf00fe 0xb0c1e981291c92 0xdcc1e882af0796 0x20fc771800f10a2))) (q (q (w 0x98a040c8790712 0x28bc1b487230702 0x12c0c187b10dce 0x1d1c46d896315de) (w 0x341788931081e 0x205c287800b082a 0xcfc1ae83ef0cd2 0xecc72481270ca6)) (q (w 0xabc1e583d30252 0x3c428837307a2 0x21e41c4883f1dc6 0x1042fa80810fba) (w 0x28c287899a8107 0x9ac18682ed082a 0x3924020808304b2 0xf4415783cb0586)))))) (q (q (q (q (q (w 0x3b8c007885106e6 0x2043ee8389107e 0x26c1868e108107 0x104335850f0016) (w 0x3b8c1e882af1c92 0x2bbc1c28e0881b7 0x19ec40b8185118a 0x36c12c83ef0866)) (q (w 0x19ac287800b001a 0x2043ee80830be2 0x3924093804110f2 0xabc1e582c3118e) (w 0x3c428837307a2 0x2061c4883f1dc6 0x248a041c9831a75 0x384206dc431010e))) (q (q (w 0x20c3ee40e7815e 0x2c073888901b6 0x22dc33584f90a1e 0x392409380410be2) (w 0xf9c4c18259055e 0xdcc1e883cb0586 0x20fc771800f10a2 0x3b82041c0810712)) (q (w 0x22bc65d81838aba 0x7ac46d877d0daa 0x20c13582ed00fe 0xf9c40b82591306) (w 0xf4416180810f1e 0x231c1c4883f0796 0x3b8c09383730252 0xbb2040c00f10a2)))) (q (q (q (w 0x2ce46d38be917e2 0x6bc0d6800b04ee 0x19a436986cf0732 0x392463085f10a12) (w 0x27f2041cee30082 0x29541b9c3d100ca 0x20c7718e490082 0x236c3be83968107)) (q (w 0x2c6d3821f0ab2 0x6bc0d081ad102e 0x3b8c09380830302 0x20444b8e4910a2) (w 0x20e4638041001e 0x29944628a150501 0x2ff42ac88f5171e 0x2a9c2cf85a70a6a))) (q (q (w 0x2144093808306da 0x19a43368c610be2 0x20444b8e490a12 0x27f2040c041001e) (w 0xf4402089e91b96 0x392404088310356 0x3d420640839dc6 0x200c08e887f0706)) (q (w 0x1614221890081eb 0x17c428785070016 0x1a5c36686670cd2 0x3c7b682af0d26) (w 0x6ac1e88ab90586 0x3b8c72480811062 0x33ea1b6c0410106 0xabc00583898266))))) (q (q (q (q (w 0xe5e7718e490356 0x143c1cb8b1502c9 0xb0c1b68581154e 0x20c40d583d11572) (w 0x1047718e490102 0x291c3c1888882cb 0x1b2c45786131182 0x8d42d38a890d36)) (q (w 0x8dc119822b069e 0x2c5403281fb0b42 0x49c1cb883f13fa 0x2ae416183a302ca) (w 0x20441881ab07a2 0x30d20b2cee31c92 0x4b45e789fd154e 0x1040b280090a1e))) (q (q (w 0x2044188e490356 0x108c12c41659dc6 0x266c29a85f1085a 0x19ac3348aa71746) (w 0x3db41578041142e 0x2ae4161800f02ca 0x20c40d583d10106 0xd3e7718e490102)) (q (w 0x2f9207aced701e9 0x354c4b4890b0bee 0x1fec43c87dd116e 0x354c1c18ade86db) (w 0x3d43fd8879102e 0x1b3412c83ef115e 0xf4c2f88d950d9e 0x2ac0ff802b0586)))) (q (q (q (w 0x20c47248ee30356 0x23045d3836c81eb 0x13b436582f1061a 0x7fc01581150d9e) (w 0x392477181ab0156 0xac30888af1062 0x96405581ff17ee 0x143c00580f50cf6)) (q (w 0x3db41a784f9055e 0x2144041889702ca 0x2ae41618127001e 0x20441881ab07a2) (w 0xdb60208ee31c92 0xdb411e8c2f1ca9 0x2ac0fd80f50cf6 0xd3c27c850f0016))) (q (q (w 0x1040b28f6d055e 0x2ae41618851024e 0x20441881ab07a2 0x20c44b8ee31c92) (w 0x1dc40a840f5801e 0x21e4462811d081a 0xa520b2ca150ff6 0x384c11e8a410162)) (q (w 0xa567718e490356 0x285c1a7ca7b0cd1 0x20c47718ab90082 0xdb607a8e490102) (w 0x27f414a839702c9 0x6ac1e88851024e 0x2044188ab907a6 0x3c04188971dc6))))))) (q (q (q (q (q (q (w 0xdb428784f901ea 0x7ea14ace490082 0xabc02e8f6d046e 0x2ae4161800f052a) (w 0x20441881ab07a2 0xa560418ee31c92 0x1940ff81151051 0xb0c09389fd162a)) (q (w 0x20c40d583d11572 0x15747718e490102 0x20c44b80f5118a 0x3d4a14ac295115e) (w 0x59405583e71306 0xa5415783970016 0x3d41b684f90a1e 0xf4c1618083112e))) (q (q (w 0x20c40d58ab907a2 0x3b8c72488510102 0x206093800f0082 0x13e42a1811d10a1) (w 0x158400780410cd2 0x1d1c3368973118a 0x158443c840d12ca 0xf4c09387fb118a)) (q (w 0xf2c1f6800f180a 0x20e04086c30102 0xd1429280df0e49 0xe1c50e815b06ca) (w 0x1d043818561023a 0x3d64b987b30ef2 0x183c33f870f05d9 0x22dc33480ab04ee)))) (q (q (q (w 0x10c404080410016 0x10bc27c84db1112 0x158407a85450a86 0x194c15486c3118a) (w 0xecc04086a9024e 0x47402081a3034e 0x59600781ab10a2 0xd9c12d8a4305dd)) (q (w 0xe0c206874712c6 0x37441e4887907a6 0x1fec428811d02ca 0x3c04181a70346) (w 0xe42041c081024e 0x1d2c4b988ed0d86 0xf4c1c1840d0e8e 0x49c6e883c910f2))) (q (q (w 0x3c428811d0102 0x8ec06c41658ff6 0x1f7401888af09ca 0x39440ae8a9b1182) (w 0x1c0c4a0867d1626 0x1ef43dd86690ea2 0xe4427c858f10f2 0xe1c07a81510d92)) (q (w 0xb1436188c50ac2 0x194c0b28bf50562 0x20435481270082 0x20c41f83b30a7a) (w 0x1fec0078851023a 0x13940694151834e 0x23043eb8031113e 0x39440ae806b1536))))) (q (q (q (q (w 0x1d4438189411626 0x19f434787bd0f76 0x13e406086690cda 0x3d4364854310f2) (w 0x1b0c4628561070e 0xf145fa82b1058a 0x1aa409380410ca6 0x474041883f0766)) (q (w 0x69c3fd800f10a2 0x54404083711022 0x2cc58c814e8063 0xf4c04083710082) (w 0x21443fd88790706 0xf2471b86c3001e 0x68c0a880311ba2 0x47429e80810082))) (q (q (w 0xc63fd800f10a2 0x2d8c1e882ad1ed9 0x14f4040800f0062 0xfd47b640318106) (w 0xc40d58ab907a2 0x14f4040800f0106 0x19435d85a08063 0xf440408ab916c6)) (q (w 0x143c7a440838356 0xabc1c4800b025a 0x1040d583d10106 0x1b1468240838062) (w 0x10343a78941101e 0x8dc43c88af070a 0x7e4747899f07a6 0x214429e81270796)))) (q (q (q (w 0x20436188c5001e 0x2ce018809f0106 0x1d4420883031d69 0x1f742d685dd0f0e) (w 0xe140408127102e 0x306462800f10a2 0x10ac36086c50c71 0x10433485111eee)) (q (w 0x1344705412d8102 0xf7c1ee85b10b66 0x259447c88fd04b2 0x1f5c096866d0cfe) (w 0x15741c280c11022 0x343411a88af10f2 0xf1439980ab198a 0x49c04f80b30346))) (q (q (w 0x214401883710a7a 0xaa436188c5001e 0x28ec04180410102 0x3d12059c031055e) (w 0x1ccc1fa83f10156 0x2cc04083d10792 0x19b458c85428167 0x15743a3896512e6)) (q (w 0x1b0c4628e83070a 0x45411b8233115e 0x2c5443c81ff03f6 0xf4c1fa83c507da) (w 0x214404081270082 0xc4059883f001e 0x1be40088a3e825b 0x20443eb82f71ca2)))))) (q (q (q (q (w 0xdc4093855d0182 0x3c42881590102 0xf2c3998735107e 0x20c46280310166) (w 0x75404086c31402 0x3061518081025a 0x4b604082571b91 0x9c0aa829f0c1d)) (q (w 0x9c4018837103e2 0x20c0d18e370be2 0x4b402082590a7a 0x2041e483f50166) (w 0x53e06083d10e66 0x2304462855d0dfd 0x1b1436186b90d76 0xbc45784491112))) (q (q (w 0xe4138814f1a1a 0x10471b82590be2 0x4b441f853d024e 0x374443c81a30166) (w 0x2041e483f50106 0x3041e887330266 0x65c4f140318062 0x2ce5478eb48107)) (q (w 0x8cc2ac88af0fba 0x5540bd80c1846e 0x4b609980070226 0x321c0ee81cd17e5) (w 0x53e0cb85c70456 0x4b612989b9025a 0x10040cb822b1501 0x1d3c4a0812d02a3)))) (q (q (q (w 0x26e417882970822 0x1782096c253080e 0x5444dc4165898e 0x53a0a8c253080e) (w 0x25040b2414f84a6 0x3944056874f1112 0x3e1c23387dd005e 0x1b1c4578a190b06)) (q (w 0x20fc12988c50266 0x15640aa8291198a 0x4bc236858282ab 0x204093817702aa) (w 0x124099800f10a2 0x2ac13482e682ab 0x1d3c4a080b282cb 0x1f740b2883f1ca2))) (q (q (w 0x8dc11988af1af6 0x5440a7811302aa 0x49c12982b3025a 0x1c00289b90102) (w 0x214446283850092 0x2a3c31840b3801e 0x1d3c50c894100f2 0x1f740898e5102f6)) (q (w 0x8cc11588af1af6 0x4cc0038005046e 0x2a0203cc2d7118a 0x5d4089812d832e) (w 0x4cc00389b900f2 0xf3 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220453289410566),(7,1499314),(8,794786824587141553511416922129),(9,18943588268311194510422012578471608343),(24,102816283877463),(25,1080987069898670224),(32,242),(35,515043509127709532471063355532),(36,14295711922),(38,91284893901607603404111910),(39,995414828620832910),(40,130868618266211813188427790),(52,139104664576207),(53,6491064347701306574378929165115414),(60,852710345378890766176903313026027603159199638399898370164463809978400),(61,133603213631566),(62,1085481323139833991),(64,2064562),(65,986375740105891990),(69,8080394567646136377478),(79,788217356233130129),(89,337595668607432100752055911668703611117633),(92,927837191354318991),(93,963870386419859607),(94,20106865588719031604152231754050256918),(95,3547423),(96,106394807155958304904257568),(100,66498631664601462463430801),(109,255041945254986797511415685137),(110,708186330525489717430808944659),(112,1508759207657734176),(114,56831271426894235342291427456484769871),(115,932341891634372743),(117,511841506800300719987525046715560516452374),(118,8080394567646606147729),(122,6957173539756478022558477596229657),(131,6899798440580788371594),(139,1072111387911702669827462397966),(141,7674777888649368551563),(144,9150666050926625734753),(147,1458209),(150,986376289995956359),(151,1843386),(181,36558171682005433899783182154179158156),(183,986376289995923601),(193,106109382369367),(196,2039994),(199,27202970889757340920266758),(216,131956026589296),(217,869298093518168209),(218,981886983952629915),(219,123709286916303),(220,4361178634399294756335854894129287),(223,289711822990003856170797113388),(224,1139544311555662002),(225,1139544311824097458),(227,1094496220117393614),(229,121508115734677),(246,67707741649863421729177622),(247,1139531114798792861),(250,8966131050149953347719),(257,864778000343957537),(258,2072696),(260,19647258389713345988214801),(271,86446276578065225173164058),(290,1089990971020664967),(292,8301958157414907936913),(293,139101107060769),(296,222104838832168),(306,6125540257300004097690147737665578),(311,123147517157405),(317,4929197528786737898674918973161646),(318,123155906789409),(319,8486322025807343861928),(320,67704310532953211710930976),(322,4482848325663525781442146834940040),(323,1013431426086068363),(326,36271648864101102483046444),(338,56825306493165181198278796),(339,98967926202513),(346,9187573043827760636039),(347,4575283464424284061736),(350,11142297321521979711530),(359,120960977617035),(361,118210990121095),(362,842269348257276049),(365,2398324453952106733582),(368,517519691585273118271856623762),(369,1581239),(372,8523382166934332252302),(373,12987016787981905428497),(387,97318390079534),(393,1085463728604979342),(397,1080963428250927248),(398,1080969475564880016),(399,1819518576525467666),(403,7896138809287613046923),(405,436899197472727065),(407,842272098110136459),(412,2515298589180368854316871556759578),(413,1139544310817661106),(421,2454453846526542553223684694417430),(423,9150679556779517911218),(425,1094498968963571893),(428,1035928528602734689),(437,8966104026350548803723),(440,1139513522008613021),(441,914333540640211098),(443,299616552525263421529146122272),(452,788217356300263559),(461,7121271971551621914777),(465,136901614207129),(470,1116998273120780440),(471,12323339334091253866566),(490,986403780672577695),(493,1134992872366907451),(498,389297983337219435691833900675522134949894),(509,869295894763380881),(523,1843312),(525,14631313594),(530,216059672625224),(539,827042477460455760500823244872),(551,8486475169637500305608),(555,8276050091556006787910931205824526),(557,138554371571901),(560,12987016787981905813536),(564,120410080493651),(569,70424098443154899761487904),(570,66800678634040638034854036),(571,463043376061025054576750100511),(574,7564079388915934544008),(576,11806425149669892284448),(579,121510666289355),(596,1040449725516931207),(609,12987052816778052313120),(612,8265069165717538734161),(618,8486515704233438339277),(619,132505379938511),(620,71334740879533037279838348),(621,8043712770123626700938),(622,123323051700608133906350132),(627,123709286916241),(630,96768768532615),(632,1080981022584717456),(633,13577348635934797389872),(634,66497856869826268782346380),(637,990912328638808198),(642,118211795427475),(649,79172421296209),(665,455616342022563348727372857480),(669,73752592536779443454320793),(695,1013431426891849943),(701,123709622419609),(703,1292586425275514912),(704,136903761952921),(707,1117015867454570648),(708,986391685037818015),(709,74961665925842512922214550),(724,1094495670428688586),(725,12987070831177367224352),(727,1135030266030686301),(738,121510733349021),(743,139103053611165),(745,1135030266232520905),(766,36574175471422335722389542),(768,1094502817254269082),(779,34155733468823776454246414),(780,33853797224871843798065196),(784,1121523315976626377),(787,58035339135439730027274273),(791,14508844018487257410486286),(794,9298240007363049431182),(829,1121529913046163637),(836,1020099166546597742856454406176),(846,16913416378),(850,1139531116342124698),(857,37783396393906147640672288),(858,73450766883216111613165715),(863,15906611389),(877,8486466158039661658246),(878,216055242899462),(879,216057524879400),(880,102816619585650),(881,213308745809960),(882,34456525915544702910005266),(883,222652312666118),(884,1094478076094701715),(885,224851335921670),(886,224853617901608),(887,3449143),(888,34155991687204313848217632),(889,3514655),(890,3547439),(891,1860017436120989718),(893,14508844000472858901004305),(895,42041784819369028507202486142413168672),(896,3514649),(897,3547417),(904,968386083359498375),(905,30829527068746484547903494),(906,103366643826827),(909,164380478373928),(911,222656742391880),(917,3481903),(919,1040432131183337622),(920,3186995),(921,102815008776326),(922,87421443252359),(924,2892087),(925,1292586425543950368),(928,3547447),(929,455612715245090992391564951686),(930,62871263855890825760309384),(936,3547457),(937,11806208973589243494429),(938,990912328437588107),(939,7896026202252887867535),(940,846779546229653676),(941,224306009833544),(944,19647258430245742634549270),(945,3383631),(946,2941263),(947,3481935),(948,255041945181199821217651351566),(951,8080642294215360282803),(953,3449175),(955,3514711),(957,539798683541831705747122258066),(964,977397681265098894),(966,972895730972352647),(967,869297544366366874),(968,3481959),(969,968361891486376071),(970,1085481323139948679),(971,990912328437907595),(972,8080642292017880490119),(975,111610229284998),(976,1042418959786412277015595376678),(977,1445717610041311280),(982,85221950218374),(984,34456525915544701768908806),(986,1008911879848984609),(987,9335146996416430424203),(988,864776900026572833),(991,4464634531228745654297),(992,8486488679886492393677),(993,133605831188693),(994,6774859662703291808601837316735055),(996,864778000343892001),(998,34155991763778153507848224),(1017,963870386016215063),(1023,55616380669045303061651592),(1024,1117015863091470423),(1026,126457662332999),(1031,871575682010008341325995057232),(1034,1974396),(1037,9150404801458388541468),(1039,116562259992721),(1044,542278793642921171429886263318),(1050,132503634411578),(1053,12322934001327489499206),(1054,1292580927314640918),(1056,1080959577744744497),(1060,963870386419859479),(1070,8265105217604838694970),(1076,7416487435122425118868),(1080,8486466157489234174016),(1089,119860593377358),(1097,1117015867252736089),(1100,119859653853248),(1101,7896134288640320413774),(1102,9298167937122211668057),(1106,96720965439677298989531168),(1107,8966158069548157690003),(1109,16913219770),(1117,1085481322938507406),(1125,792357796324581029851909455904),(1126,138553096011792),(1128,14832836817),(1129,113813011112078),(1130,1008911880251637793),(1133,3383583),(1134,2629919),(1135,138553096405056),(1136,9150621011627119288416),(1137,1085484072322023622),(1138,9150593972441799458873),(1139,871584749913088801011032358944),(1140,19647110820264355939139598),(1141,103366643826715),(1142,3449209),(1143,299615645461891771489036132384),(1144,279794095989347741577211330592),(1145,126458468450406),(1146,119311441690777),(1147,3383599),(1148,36574286124867380446691360),(1149,299615645461932312132019552281),(1150,36574286124865180886564896),(1152,1044962120431952007),(1153,9298023790046486437952),(1154,2892063),(1155,990912328639283339),(1156,1094477525801844870),(1158,8117414157133615882380),(1160,11437526296992653131814),(1161,15975389310328250949664),(1162,1040449725315334286),(1163,1117024664621293736),(1165,9150666051479267770566),(1166,614091710584567810178229362838),(1168,118211527385238),(1169,26297162157928485549760526),(1170,837771247731761298),(1171,8043483056850581823504),(1172,220455571390504),(1173,76472675527300427052957836),(1175,1139547611231568050),(1176,19647258394216945615552526),(1177,106115288629401),(1178,842269349062525062),(1179,968361891486441614),(1180,968361891486449817),(1181,932341340871843994),(1183,6752269527285920596103),(1184,3514721),(1185,2892097),(1186,1445708812874547232),(1188,102814874558598),(1189,133605830647955),(1190,7822356349788487794823),(1191,3099395317540793450536),(1192,1013431426891784399),(1193,1040449725382910154),(1194,76170591763467142023053466),(1195,1139531116141191322),(1196,1094495120471548102),(1198,932332543839166598),(1199,986406526565703831),(1200,120407194820742),(1201,3383607),(1202,36574286084320138514333728),(1203,2629943),(1204,19647073926779507122053142),(1205,2810167),(1206,16926990787607296603275286),(1207,2810143),(1208,26599578080260235488083990),(1209,3383639),(1210,133605831123122),(1211,2547999),(1212,1292563332980850710),(1213,7896026205551691227270),(1214,139103053766856),(1215,9150593984536427307062),(1216,2892119),(1218,932347937941610635),(1219,106114953126063),(1220,932341891634380959),(1221,788217906391629963),(1222,87421711753363),(1223,842261101920067731),(1224,106115557187752),(1225,12618036865013211848726),(1226,1589806406616612896),(1227,986391133402873998),(1228,7637789816663504404615),(1229,986403780940742794),(1230,842269348257251467),(1231,932341340804694166),(1232,986402131471908998),(1234,19647258394225192422604814),(1235,986406526632845459),(1236,986375739971551366),(1237,96718677764131256539545629),(1238,23879015370789649801011222),(1239,1094477526070321287),(1240,1085494517078286505),(1241,121508719665298),(1243,105563586043937),(1244,1786042),(1246,1044962120432017583),(1247,1040432130981970062),(1248,8486340029205837258813),(1249,842269348726947979),(1250,138548934615101),(1251,13208413754460270542886),(1252,116560246309013),(1253,66196252509633430609363084),(1254,37222805922695227471906260298668179487),(1256,932347939015483531),(1257,14508844000472858901004302),(1258,8486340030308973068315),(1261,3481969),(1262,1080987070167130256),(1263,1040445877024571527),(1264,8043712772873949134986),(1266,968376734893449369),(1267,1116998273120780461),(1270,932332544376094855),(1271,113810124980367),(1272,65289669010057027776749704),(1273,1544801199621603384),(1274,118208171532426),(1275,113812742193233),(1276,102816753819802),(1277,6899915548466227757198),(1278,842270998531358858),(1279,1918659564040838266886),(1280,2072672),(1282,113810124955694),(1283,67707483715257492971773985),(1284,136352327213111),(1285,19647258394225192691040270),(1286,100615985488010),(1287,936862532081139847),(1288,837765749099577482),(1289,1008911880251703329),(1291,990912328639144095),(1293,85222285721734),(1294,13872496542762075086873),(1295,1094484123408851079),(1296,11806461178466844147744),(1297,7084261359569871495198),(1298,1139531116342493384),(1299,109411541598346),(1300,950347492976967827),(1301,111225640025575111036100625),(1302,1445686270402904086),(1303,19647258430258388293386262),(1305,12987052816778924843040),(1306,96218677321870),(1307,96768432914478),(1310,12987052816778589241376),(1314,113647550331341190040584248),(1315,1080969473349263407),(1317,10551893420373096783894),(1318,932336942758183047),(1319,86865780940825),(1320,7969961830324536705174),(1321,1013428127551529110),(1322,1094495120404332698),(1323,1121499123901980838),(1324,1040449725315760270),(1326,118211594215559),(1327,279800745413397015364444094489),(1328,8855301946026721869968),(1329,968387729405649031),(1330,123709622509772),(1331,968389382498336903),(1332,1116998273120706712),(1333,8154433776310325674119),(1334,106115557032093),(1335,123709890977992),(1336,13872496542762007986201),(1340,1135043461982617789),(1341,136355885326525),(1342,58337054090517623562469515),(1343,65289853522512868277403784),(1344,87971601793159),(1345,1094477526070509718),(1346,1094477526070542490),(1347,869297544030929050),(1349,977398780709625990),(1350,29319845722916825407553568),(1351,12987016787981636993041),(1352,1094495120471548054),(1353,981899081869263046),(1354,1094498968963555482),(1355,1013412731167121555),(1356,1013430326775750810),(1358,118211594494102),(1359,36572404367797585294180384),(1363,120410617782426),(1365,1094498968359362743),(1366,127007620407462),(1367,990912328639299788),(1368,16926990841650492131688462),(1373,109412682498185),(1374,1544788004408262688),(1375,29319698144468883111936022),(1376,711654513233231905),(1377,1040449725517127830),(1378,1013413832088191132),(1379,114363102093451),(1380,986399382491603083),(1381,986376289995956366),(1382,29319698112943136233275424),(1383,26296202859679909463449626),(1384,29319698112917294823981078),(1385,26599578080272879938953242),(1386,990912328303599755),(1388,100616656593031),(1389,55616491349509745386070151),(1390,557137701925110516157045162118),(1391,4612122915974116999197),(1393,8117553768722198642827),(1394,118761685926023),(1395,114363102478471),(1396,9003105606939157643476),(1397,111225344855148633803726895),(1399,10551929453568162258970),(1400,37481017459623294560436276),(1401,990912328505090187),(1402,869297544030822539),(1403,8560329705974331457736),(1404,1040455772629557383),(1405,68009789024696388256235553),(1406,29319845722928921377816598),(1407,9298276039463033012434),(1408,36574286156395326617550880),(1409,7932924198398517813393),(1410,9150593986187239162008),(1411,986403780672577675),(1412,11437373169657520209951),(1413,36573843362462369485094944),(1414,100949475365906288218857546),(1415,1040450275608510671),(1416,827009236169709322316370542671),(1417,96718234826095207838384153),(1418,95669055742095),(1419,34156139261156903793066016),(1421,116008879775878),(1423,1040449724778430602),(1424,120960977158227),(1425,103371275130779929384542230),(1427,1445708812874612768),(1428,8523364151433089925258),(1430,12618009843415447429145),(1431,5608458770086332391440),(1432,1094478076094660755),(1435,544757697290793403921059741836),(1437,1139544311555858642),(1438,8302021239699354034383),(1439,103915929870504),(1440,8302021240799134081227),(1441,972895731106177177),(1443,279803768576640410460558196758),(1444,8929215044004330725581),(1446,1139544311555875029),(1447,972895730301067417),(1448,1139544311555596466),(1450,130305953980587),(1451,116008611299462),(1452,106114953126033),(1454,213864339881990),(1456,127008761258150),(1457,9334894772295564476554),(1460,1040450275608019079),(1461,8929066404872709161106),(1462,29319845686869884500394006),(1463,101716906573991),(1464,8965964399368870273158),(1465,968358042658750598),(1466,118207768879242),(1467,1094495670428213395),(1468,100065759666233),(1469,1842000838185549863),(1470,8486430102296889712670),(1471,1094477526070411414),(1473,534854176828936409132123234440),(1474,139100906021032),(1475,1040450275608092807),(1476,972895730502393991),(1478,1441253589946597408),(1479,136903762043084),(1480,14462706746241732370438),(1481,3579060207452397232153),(1483,842273746773524627),(1485,65288746528717261354746001),(1486,569498361717041308289523449888),(1487,986403230916870298),(1490,53199119357155448965939336),(1491,8855328947281171587153),(1492,932332544577454225),(1493,64684246680382504472526987),(1494,932325396946477190),(1496,1121530463204868153),(1499,932333094467477639),(1500,8523332624586430890122),(1501,76473708738656327737770163),(1503,1008927827197239452),(1505,10551929453568162258958),(1506,819750800968704143),(1507,121510599155912),(1509,1121529913046376658),(1510,1121529913046393045),(1512,981902930159935638),(1513,851282596369686674),(1514,133604757094517),(1515,1094477525197996179),(1516,8375758671996754477194),(1517,113808983597127),(1518,1044962121035997319),(1519,119859250855952),(1520,1040449725315375251),(1521,9150666051479267909830),(1523,529893348842609483884679807110),(1524,1044962121572802695),(1525,7637672709877576908938),(1526,16926990841650492131713038),(1527,824246703410585742),(1528,1117024664621359281),(1529,111611974123661),(1530,97318457401482),(1532,1022413884181561479),(1533,972895730905047175),(1534,73450766923757856256327884),(1535,716152614832693382),(1536,1013428126947156118),(1537,4612122915974116933661),(1538,1116998272919207993),(1539,747675611052908593),(1540,968387729405624455),(1541,102266796220470),(1542,936862535503962251),(1543,4464548965583463874585),(1546,851283145454321821),(1547,103916399558813),(1548,1842004685268148230),(1549,123709890822301),(1550,851283146058317978),(1551,102816485294234),(1552,1139531114798727325),(1553,133605831155925),(1555,932356186829086859),(1556,8486322025257252274310),(1557,12654903332112488210463),(1558,1044962122311000233),(1560,936862535235526815),(1563,1094478076094881962),(1564,29319698112943136232964110),(1565,8597218666330316988586),(1566,1040428282691272873),(1567,846779546028318867),(1568,10551947455322220896270),(1569,12987016787981637378080),(1571,10403111055),(1572,1008893188419747873),(1573,7933036814230610911367),(1574,968388282986668167),(1575,1139531116342476954),(1577,133606099534002),(1578,100059920670745),(1580,9298023808193931911324),(1581,98416425255046),(1582,8966135548799832473746),(1583,837765749099683982),(1584,1094498968963571890),(1585,96768768565387),(1586,73450582456316567458594962),(1587,131957301805227),(1588,1040432681274695830),(1589,986402131404865678),(1590,554663938831958801190889914512),(1591,968391031765778567),(1592,67707557569739948162424879),(1593,73147133372170714242826386),(1594,968376734960574611),(1595,1040450824424702118),(1596,1040455773166624934),(1597,986376289995833483),(1598,76472638611294281631244428),(1600,1044962121573064870),(1602,127008760782983),(1603,1139531115805270173),(1604,69520134529876093897367686),(1605,972895731106586825),(1606,963870386017198219),(1607,828762947891486858),(1608,1089992620221554834),(1609,986402128183541899),(1611,8486511180284925698087),(1613,9335146996416699236506),(1614,954879131560116373),(1616,1040445877024710791),(1618,1859699),(1619,1035947225669755014),(1621,927828394320977935),(1622,534854175943384603354314457224),(1623,34155733468823776722681870),(1624,12617969311018801094687),(1625,8265006121920630620221),(1626,62871706577752443885592712),(1628,7600896314770914394139),(1629,12987070831177165439005),(1630,26296202859679909463449614),(1631,12322934001327489499150),(1632,968390482144624790),(1633,986391134678106271),(1634,788217906391621767),(1635,986376289995923603),(1636,792729753094414482),(1637,96217938935951),(1638,720663361822449710),(1639,8965964399368870363290),(1640,6936818041062713081990),(1641,846779546095444138),(1642,846779546095444141),(1643,299615645461891771488432029721),(1644,986401578830520467),(1646,1044962122311065646),(1648,8892118868581690892434),(1649,6862977016624879648906),(1650,64987511270063823201181838),(1653,8523328107792261324935),(1654,8929070911222122463402),(1655,101716571013289),(1656,120406858768467),(1658,995415378779332754),(1659,65289410570967669760229511),(1660,118761685377159),(1662,842269349196808334),(1665,833262149740863630),(1668,10551893412126692392977),(1669,8264857502583775559738),(1670,1013397337601654926),(1672,102815948431406),(1673,1035937327380496551),(1674,968361891486474387),(1675,73450730012249808406995078),(1676,968370137823658119),(1677,986391685037899935),(1678,932345738918355079),(1679,1008893188151312417),(1682,9298276039463033053394),(1684,101716906614955),(1685,7600878270131204579382),(1686,136901748514995),(1687,9298086833846011830353),(1688,123158188507169),(1690,933474495296642634549762899982),(1691,65289927304997658451706002),(1692,1040445325188653191),(1693,792729753027223687),(1695,132503232192558),(1696,65289410557456870878118033),(1697,65289410719586457463455889),(1698,990912328639144093),(1699,9298167939323516395550),(1700,1121523315976298665),(1701,1013423729169260689),(1703,8523382168583667310797),(1704,279803768724178316658479456278),(1705,123159664853081),(1706,96768768655499),(1707,65289927187896921448718471),(1708,128104850071694),(1710,1085481321395085451),(1711,981898531710288010),(1712,255044967790932805512935505942),(1713,6936818041062713122950),(1714,896308694488260742),(1715,8855364996965891448886),(1716,66498484158208914712928410),(1717,111611974221965),(1718,4381461043096104420541146531512456),(1719,7600923336367873310753),(1720,1094475325906346131),(1721,569518312424582741825109966982),(1722,7084252339176946802713),(1723,11843318655411645177888),(1725,123159664599129),(1726,8265069192107898028065),(1727,123154966519841),(1728,716156463458951214),(1729,914327493124898955),(1731,6789226074074862731402),(1732,7637740269920173834383),(1733,936862533691826311),(1734,136354877808745),(1736,1022437525493801114),(1737,85772108046369),(1738,1121523314097250473),(1740,74962256302714915336290446),(1741,106109382369305),(1742,1013431426757615773),(1746,1099011914909573335),(1747,1094495120471548039),(1748,1841989291971141638),(1749,990912328102273181),(1753,1044959922549473415),(1755,842270998598623371),(1756,105563720744993),(1757,279803768576604364068803043350),(1760,1040437628540108969),(1761,8080516174183870578843),(1762,136353804386393),(1765,1094495120404078731),(1766,8486430115490425069607),(1767,123158188458017),(1769,1523827),(1770,702645114417979425),(1771,1396215943801389078),(1772,968372336846889098),(1773,9150620988537844391975),(1774,1094495120403939478),(1775,1094502817254269129),(1776,1094495120404390089),(1778,12322780866295170981919),(1779,100949106358957323512569887),(1780,11437373169657520111647),(1781,11806425149670160719904),(1782,34155991687204313848209440),(1784,968358042658816138),(1785,23878056036510077672480790),(1786,1135043461982863577),(1787,41875225666782005104206695762565955729),(1788,2398328957001978265617),(1789,1950137255880548374),(1790,126456051392551),(1791,4868293345967603203088656224075916),(1792,13873032473868390686808),(1793,279794095952431733781381193750),(1794,65289927304997659861041304),(1795,118761685672083),(1798,8966104026349407748235),(1799,93469830922286),(1800,792729753027199111),(1802,1094498968963342483),(1803,1040432681274515591),(1804,102816485187731),(1805,9150666051479267631279),(1806,74962256293718159898493070),(1808,1094495670428459155),(1810,788217906391629969),(1811,7637789812264853913735),(1812,720663361889648778),(1813,932345739992227975),(1814,1040450275608486038),(1815,968374537145081902),(1817,810740302440702093),(1819,8966135553199758000274),(1820,96768768655375),(1821,792729753094307879),(1822,8302030215008878731401),(1824,62871263855890825760325768),(1825,1008911880251736097),(1826,73450582442805770187129014),(1827,65289927079803932852248712),(1828,2064602),(1829,9150512907648506642489),(1830,136345952133207),(1831,9298276030114096889970),(1832,96718529974000387191210001),(1833,100063678832697),(1834,76169411027718040785748122),(1835,932341891634348167),(1837,66496823744058005491163275),(1838,100061396852759),(1839,792727003308638254),(1840,96768433111086),(1841,8855364983771751915550),(1843,11806425149670160793647),(1844,842267148361449518),(1845,842268248410013742),(1847,932341341542989959),(1848,10552357313124948500494),(1849,1040455773166362759),(1850,26296534923593984359268377),(1851,842269349196734606),(1852,8523373161384681005198),(1853,1982682),(1854,113257281757265),(1856,9150404794861318774800),(1858,96723215973969593341706272),(1859,279803768724178326555694850080),(1861,29319882544327584760545286),(1862,79167991570447),(1863,869282149592932502),(1866,9798991883),(1867,792726452680319022),(1868,75263159371343042257780872),(1869,66196547657538609962229900),(1870,55617266144289887205113992),(1871,9298023790048297885727),(1873,8376917447770257617167462351634511),(1875,113643491624268673533354039),(1876,1094478076094881946),(1877,138553095626845),(1878,8965959888621007880326),(1880,2064499),(1881,106115557187612),(1882,2072688),(1884,783720353943920781),(1886,79171347030045),(1887,1523837),(1888,127558584156326),(1890,123153423212631),(1891,1080987069696835665),(1892,119859250921496),(1893,119859251167286),(1894,711654513232846881),(1895,8855473044873370263623),(1896,9150512885652569923662),(1900,711652313672720417),(1901,9298167922280885215325),(1903,86867928424473),(1905,2064570),(1906,34155991763778151293124625),(1907,1581180),(1908,1581242),(1910,1040445323107950673),(1911,69521167673662056447795350),(1912,986376289995858059),(1913,7121285486749087408281),(1914,8523224525001234464906),(1915,1094495120403849351),(1916,9150512881256066572303),(1917,932332544376094859),(1918,986394431937814670),(1920,1581152),(1921,106114751733806),(1923,8264843959342521901081),(1924,106115422740637),(1925,846779546229514374),(1926,7084387477404552478753),(1927,7121285482350571135129),(1928,2064475),(1930,842260551761551505),(1931,1843418),(1933,10588822942266880737311),(1934,1974490),(1935,12322785372643577421855),(1936,1499200),(1937,86867928424477),(1939,10588940058398791647246),(1942,846779545021571229),(1944,990912328102273183),(1945,1139513520800653469),(1946,123159932829755),(1951,981898531508961418),(1953,1860035030454681622),(1957,623979815212848661163731550350),(1958,1400667868462891030),(1959,132503030800430),(1960,24181431311140196295327758),(1963,79170139054095),(1964,36271648864106050285371436),(1965,8043712773423704948871),(1966,1585388571379499040),(1967,12618117929806504124441),(1968,10551929459065653248025),(1969,8301976171813350318225),(1971,995394484165582994),(1972,869297543829495962),(1973,1080969475833340078),(1975,106115422871725),(1976,1040445325121503367),(1977,936862535235395729),(1978,123623216840921568749264910),(1981,9150449853946866901047),(1982,11142342363015744405542),(1983,1085494515534741673),(1985,160950038534037874867708354574),(1986,34155069282443334821085215),(1988,986401580642582675),(1989,29319698144469983294652438),(1990,93469629595694),(1992,2398324455051618361358),(1993,56826413324833400558870668),(1994,12617969311017995788313),(1995,1035945575932190859),(1996,7637740264971633303691),(1997,127005875298350),(1998,113813212414094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573637 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5d40bd89410181 0xffc20681130e9e 0x17f446040c187a6 0x222445b86c50862) (w 0xbc618825b04ee 0x5ec2c1886908da 0x20c68681131af6 0x1c4dc853d0156)) (q (w 0xc720a7c8c50266 0x5460ba82330d8a 0x544089822b18f9 0x53c41f80790596) (w 0x2cc1d582590182 0x26e429e8081024e 0x1240998007080e 0xc442888c5070a))) (q (q (w 0x2a3c4604079801e 0x250436386c5115e 0x1b1c6bd40b38e9e 0xc0c67088c08183) (w 0x2cc7288411107e 0xd401c87dd04b2 0x1c0938079003e 0x3040078851070a)) (q (w 0x7e040853d118a 0xf4c3ee80b30819 0x10433f86c10e6a 0x222203cc9b912fa) (w 0x23bc37f88b71942 0x27c1908cc88167 0x1b1c45780b3107e 0x1e4250849b0b42)))) (q (q (q (w 0x25f421686c51182 0x1c20389b9024e 0x3c42883850266 0x204020867f04aa) (w 0x1e600282570566 0xc0c41f809f0fa1 0x1d4420884810ea6 0x321c40b8c430f0e)) (q (w 0x27e4dc88890912 0x12041788989107d 0x1c7c18f40b38822 0x178407185230922) (w 0x24441b3868f0bba 0x1d3c4b188ed1282 0x96c05987470e96 0x27c056843d005e))) (q (q (w 0x1b1446086c7115e 0x1e421384530076 0x30400f82570566 0x49c4628049070a) (w 0x3c428853d0102 0x1b0c09980050062 0x1b0c040401f8102 0x1e636380808093)) (q (w 0x167c0358197102d 0x13e42d387510e06 0x29c43df88f90f7a 0x1ae1c1811d1372) (w 0x1d0420683b506c9 0x150c3bc80f50ea2 0x1ac336866909f2 0x23146e28079115e))))) (q (q (q (q (w 0x1fec08e83830092 0x49c0208653003e 0x214429e80810d52 0x253a00fc00f0062) (w 0xd0c248852308ba 0x177434786910506 0x1df43d9836706ca 0x150c3bc89730e82)) (q (w 0x15742ec853d03da 0x2d7437140498576 0x36043ee406b8016 0x27e17f82f500f3) (w 0x8ac643805f03ed 0xf740058817033e 0x12420840b39372 0x150c3bc8751081a))) (q (q (w 0x2bc2024c55d070a 0x178422a84910a46 0x250429f868f0bba 0x1d2c3a7897311da) (w 0x1aa071c55d0e8e 0x103420882bb013e 0x1ae020865301c6 0x12443ad8e950dd5)) (q (w 0x14fc2ee85e108aa 0x1d3c33989731282 0x2cc20689650e8e 0x48c09587fb00d6) (w 0x143c0248115023a 0x26e4354804109f2 0x167a035c55d070a 0x23e42d382cf1352)))) (q (q (q (w 0x157403586690cda 0x26e404081270082 0x21444628385003e 0x204500800f0062) (w 0x20200fc0810d86 0x1ae43c80318d92 0x157447c401f803e 0x13e40248a00813f)) (q (w 0x20c40948081024e 0x21e40078851003e 0x14f406040498062 0xd0c4ff40b38102) (w 0xa0c074804b002e 0xd9465885450576 0x10445778bc306ce 0x1d4405f874112e6))) (q (q (w 0x259434787bd0f66 0x124334866d0166 0x21e40938041070a 0x7c41881290062) (w 0x204102800f10a2 0xa6c0578d98803f 0xc622489011a72 0xa82024c92f1189)) (q (w 0x3c9c0f540b38072 0x48e362887a81c7 0x28ca095ca231041 0x20b4206814f9286) (w 0x4a44c94151904a 0x5964d8883e82ab 0xf7402580150f61 0x2f0c5778de91612)))))) (q (q (q (q (q (w 0x1d4405f8741081a 0x7364b38910802b 0x19d429185dd1401 0x1a3c14586ed0f5e) (w 0x194c3be87b30d22 0x104402080810d52 0x1dec1e441d5824e 0x19ac4dc850d03db)) (q (w 0x98c2fa85f118c2 0x1b94390836305b2 0x7c44b86530dbe 0x3ad404041f18082) (w 0x47c09281f10602 0x236c4b181e703d2 0xf4c1ee83df03aa 0x6f4093840d0822))) (q (q (w 0x130c74541d583c6 0x23436388af0bba 0x199c2f889151112 0x47c092807f0cda) (w 0x79c0f4868f022a 0x1d3c46d88ed1282 0x49c0ea87470e96 0x10400f88970102)) (q (w 0x25942848bd4811b 0x49c1d983d91372 0x756020801f112e 0x3c0ea808d10a1) (w 0x28942418a1a811b 0x17c421f8bfd189e 0x31846d389590aa6 0x225c040833b0a12)))) (q (q (q (w 0x98a0f8c041003e 0x1b9439084810002 0xf741ef86df0c32 0x1034208845f0516) (w 0x1bbc3a3868d06ca 0x25b438588db11da 0xbc471c400183ce 0x408a855284c7)) (q (w 0x19ac33685f10bea 0x225c09386530cd2 0x3c4288041003e 0x15640f889b90766) (w 0x18144e14291811a 0x14345b485550016 0x9646ac8c2c852b 0x39cc5a8800b1b6e))) (q (q (w 0x2224048883f052a 0x7a408a807f122a 0x26e4040812703ce 0x225c020850d03e2) (w 0x2e441b14295803e 0x186437286df0902 0x47c092845f0516 0xf7420880010d1a)) (q (w 0xc92000c40d07be 0xa0c4b68911023e 0x1ea43d587311252 0xf7c00085210cea) (w 0x1d1c206841107ba 0x1c2c46d88ed0dde 0x10432985f5052a 0x214404086a9024e))))) (q (q (q (q (w 0x7c44dc83b3001e 0x6148808d0ab2 0x47e34686151d69 0x78c0de83d303d9) (w 0x23b408f41259372 0x49c092840d0e96 0x199c3368081116e 0x15640f880410be2)) (q (w 0x4148850d011a 0x6020801f112e 0x2c7a046c00f1ca5 0x38346ee8557034a) (w 0x37c37241258a12 0xd943fd828302b6 0x49408a813706ce 0x1d0420888511062))) (q (q (w 0xf741ef87510e06 0x75434789650f7a 0x19a42f885590cda 0x194c2848c6103e2) (w 0x3c00f8897024e 0x37e04680010082 0x2ca20eac6b90cd1 0x19a435c87150dd2)) (q (w 0x22242398be883db 0x18cc2508ae70eb2 0x49c3168c670936 0x22bc460801f112e) (w 0x26e41e480810d8e 0x2f1c46889528517 0xa2c36081c7177e 0x1c540058b870ab2)))) (q (q (q (w 0x197428686c70d8a 0x225c4dc85f103da 0xa460208081003e 0x2e1c13885591489) (w 0x1fec2b386fe852b 0x7fc25e81371112 0xf441b9883f162a 0xa5400581a7065e)) (q (w 0x1b1c45786c51182 0x2340f6865d0a1a 0x225c4dc85f1024e 0xa560208081003e) (w 0x222400584c50f89 0x153c222844b0a92 0x1d2c3b188ed052a 0x2e1435d840d0e8e))) (q (q (w 0xa441e983f507e2 0x1b1c45781ed0a1a 0x49c2f886c51182 0x225c04680410102) (w 0x2f8a0f6c9b9003e 0x3842148cb870896 0x2ac208825905e2 0x1ef441f87510552)) (q (w 0x22dc30a868d06ee 0xf2438a800b0522 0x49c36286b91182 0x2d444dc808d0d0e) (w 0x1434333866d0102 0x7c44b80410cd6 0x406f883103da 0x205a000c08d037a))))))) (q (q (q (q (q (q (w 0x37e04089b906e2 0x6a4148c6a5102d 0x4940a381410016 0x37c2848c610be2) (w 0x10400f88970102 0x171c5bb84fa81bf 0x21444188817043e 0x7c44b85090102)) (q (w 0x1ef405f8041001e 0x19a42ac866d0d1e 0x7c44b850903e2 0x406f808d0082) (w 0x2041fb8f0a843f 0xce444442959372 0x1b1436088c100d2 0x10441f82b1058e))) (q (q (w 0x26e440b83f70d52 0x355c0e2817a8577 0x1fec4fd813b0072 0x15642b3826919f2) (w 0x19b433f88fd04b2 0x1b1c45789b90082 0x15545ba87fa8073 0xa2c22585590ace)) (q (w 0x225c33386c10be2 0x1b140028041003e 0x71604086c7115e 0x7140348e7d0071) (w 0x1b1436388c1115e 0x10400f8897024e 0x2041fb83cb0552 0x23409382bb1372)))) (q (q (q (w 0x205c14a80050102 0x87c00080df1062 0x2044dc83f70792 0xe610f8001102e) (w 0x4642b380bd1181 0x22bc24587fb11c6 0x17342e8844705a6 0x1401c81c70b9e)) (q (w 0x20419d8127052a 0x234020801f112e 0x37c418800f10a2 0x6000821f102e) (w 0x39cc336811f116d 0x225c0408bf90cce 0x1aa01cc041003e 0x142402440018002))) (q (q (w 0x104040801f112e 0x20400082048093 0x1a64dc88eb0003 0x199c23b81ed1061) (w 0x1b0c35c88c1118a 0xfdc02081270d8a 0x26e403483ed10f2 0x1ae41f88890102)) (q (w 0x1940358a590385 0x10400f8897162a 0x2044dc806907ea 0x26e4000818107a2) (w 0x2044dc818116c6 0x115c230406b8002 0x1d1c3b184c51886 0x2a05ec74f1282))))) (q (q (q (q (w 0x14342a485f11202 0x19b430986690cce 0x225c2ac89650d22 0x10343a588ed003e) (w 0xabc36188c5011a 0x1ac000818107a2 0xfb443c83d30082 0x49c04089b900d2)) (q (w 0xa6c6d981c081bf 0x96467c82690072 0x10343a588ed07e2 0x1ac36188c5011a) (w 0xfb443c83d307ea 0x49c04089b900d2 0x7c44b804101be 0x2c28681d48073))) (q (q (w 0x1ac1e882af0072 0x225c04089b900d2 0x40c08041003e 0x12409382808073) (w 0x167c2dd85a70ab2 0x7c400081810102 0xe428486690cda 0x2de4020801f112e)) (q (w 0x7c40248aa711ea 0x40c080390a12 0x104007801f112e 0x3c19889b88003) (w 0xe6133883e801f 0x12645a86a110c1 0x1fda034cf0d10c1 0x782035cecd1e0e)))) (q (q (q (w 0x1560dd81b500aa 0x2063f6838f10d5 0x30f2046c3f716e1 0x20fa06fcc2d0536) (w 0xf6c43c411f9cee 0xcd4335412790ca 0x16c0dd41b58a1a 0x70e1a087b08383)) (q (w 0x210a095c12b106d 0xe1446441c59ef6 0x23ea0eac85310f6 0x2ac442841ed871e) (w 0x14c434241f19062 0x12ac65f84c8840b 0x99e2bf81e8843f 0xbaa140c1310ffd))) (q (q (w 0x2c5c3a786af1282 0x335a145c303081e 0x222c3f8888d1da2 0x9342994295910e) (w 0xb0e19680008577 0x14fa02ac05503b5 0x31e445b42c78862 0x28ba165c25b04be)) (q (w 0xe1451742d9822a 0xfdc43c89b705cf 0xc8c72483d307da 0x39ec000833110a2) (w 0x3cb441842eb9372 0x3c7c10089b705eb 0x1e743a887630822 0x1b043168aeb0f4e)))))) (q (q (q (q (q (w 0x21e417c8e491372 0x2c4441542ff898a 0x3a1c3b185ad1e3e 0x102c4db88170e8e) (w 0xbfc1e983c307ee 0x154c2aa8661085e 0x41988851070a 0x1b0c46289b91cf6)) (q (w 0x1314364887905f2 0x1b144608f17115e 0x85417a42ff9c92 0x1a2417ac201136e) (w 0x454175836512c6 0x22bc19184c505fe 0xcc442883851e2e 0x23144dc8e7b0002))) (q (q (w 0x1b2443c82f90d86 0xbae72486c51182 0xbd643c82f51371 0xbfe2f88663161d) (w 0x26e44db83f705e9 0xbfc16542f59c92 0xc8c17588f11112 0x21e41c286c51182)) (q (w 0x1b0c462833110a2 0x3c5c45786c905ea 0x39ec4dc80011c92 0xc7e6c482ee85d7) (w 0x242405784471e7d 0x419a831f055e 0x1e8a190ce7b1372 0xbc436084110c5a)))) (q (q (q (w 0x198417782ed0782 0x2f2192cae519f2 0x1fc3a388db1eea 0x205c17788a51062) (w 0x2c04682af065e 0xc8444484c5064a 0x1b14460833504b6 0xcc44288879070a)) (q (w 0x1b2417a86c3118a 0xcb47248f17115e 0x20fc73d89b90002 0x33e470840bd85d6) (w 0xabc15482591212 0x258c1788747114a 0x20fc05e8911153e 0x23141c282f505d6))) (q (q (w 0xc8c36486c310f2 0xcc4428832d1c92 0x22bc4dc8e7b0002 0x39c12c40bd9e2e) (w 0xbc44e88cd51212 0x21e417a88c5153e 0xc8c36486c30d76 0xcc4428832d1c92)) (q (w 0x3c5c45789b90002 0x29aa175ce7b038e 0x33e43c68d5f093e 0x39ec05e81c7000a) (w 0xda439c85de864b 0x2f445498115097e 0x2144191842d0872 0xbfc5a685a70662))))) (q (q (q (q (w 0x1b2417a80bd038e 0x47248f17115e 0x1f5a19cce7b1372 0x1bcc16f8c4105ee) (w 0xcee39e873f0e56 0xd8c08a837d02f1 0x3e443fd833b06d2 0x29c04b8831049a)) (q (w 0x12e440b8f6700fe 0xce424f84990ba2 0x21e417a83250016 0x392419a83230d92) (w 0x41988851065a 0x71c78b88af1372 0x2f4175883f1cf6 0xb2c190883e85d7))) (q (q (w 0x71c17f82eb04b6 0x41988851017a 0x1bda05ec9b91cf6 0x12045618747022a) (w 0xb2c1c285f10cc6 0x1b0c41f88c1118a 0x214419183210d8a 0xbd443c825b0662)) (q (w 0x392478b88af0d92 0xb2e73d89b90002 0xd2400c86150e25 0xd94348828305fa) (w 0x23b42408411081a 0x1dfc47e87510e82 0x131462183850f0e 0x1b1436188c1118a)))) (q (q (q (w 0x21e417a82cb1112 0x214472483230d92 0x26e473d80010662 0x2f42ac8f17115e) (w 0x41988dfc8033 0x1a42141c9b91cf6 0x25043d985e10c7e 0x2a7c1c2873f12c6)) (q (w 0x1b0c46088c51222 0x1b2443c82f50d8a 0x22bc05e85590032 0xc8c19888511e2e) (w 0x44dc8e491cf6 0x168464885a48033 0xbae2428ac88597 0x354069823f1575))) (q (q (w 0x12b43b289c681a7 0xda44b5854681ab 0x9ac18782a085ff 0xc86767888a8543) (w 0xc964278129105d 0x1fe219ccc0b10ad 0xb1c2a1884f023a 0x21d410e87d88677)) (q (w 0x21ba1a0c7b91026 0x1f921a1c87b098a 0x1a21a2c7d10d42 0x226476482271e6a) (w 0x222c3b488b88693 0x32c4695832486c7 0x14fc5be85430a7e 0x21ac35388a8864b)))))))) (q (q (q (q (q (q (q (w 0x369c44b436d8312 0x3e4a1b8c5590aba 0x229c62943738212 0x3cfa1c8c3330a1a) (w 0x28844624397800a 0x20fa1ccc87910a2 0xa0c54f43b59b0e 0x5f41ab8176878b)) (q (w 0xf3e191800086af 0x1f5a1edc20d10f1 0x20fa1f4c8730422 0x1abc2ef43ed9ab2) (w 0x1d3c4ed89410c8a 0x71a1f8c4110e9a 0x1c68b43ff94aa 0xb0e16180408803))) (q (q (w 0x101e281856d0aa5 0x20b2205c2191025 0xe5a20ac84d159e 0x2c41778c29005a) (w 0xe5e5638efa8163 0x30da211c3e71d51 0x1a5c5f143e787ce 0x64451444338c0e)) (q (w 0x4441ad81dc8323 0x284a221c00900da 0x115e17182011a3a 0x10222ccf610ff5) (w 0x5da22ec4a700f6 0x116441844738a4e 0x1a6452b4459912e 0x120e1718a0688ef)))) (q (q (q (w 0x22b21f4c3e91055 0x123e44a88bd147a 0xa2a007c00f1cf5 0x11740c4428b89a6) (w 0x126e002899888bb 0x312a24ec023141d 0x111c388881f08fa 0x31bc1008035013a)) (q (w 0xe4c74e44a18272 0x5dc29780c88727 0xb24068881f021e 0x160a064cba500e6) (w 0x2e6c017810f087a 0x32412c826d127e 0x128468e8e430726 0x804241809d006a))) (q (q (w 0x32609c845d05c6 0x17741c9c0510f0d 0xefc1db82088907 0x274057831c8413) (w 0x11ce2968472863b 0x28cc4358f83106d 0x128616e872d1282 0x1f8c4358209106d)) (q (w 0x120c1db88228413 0x1284104855d151a 0x120e23f800e8413 0x1ec250c6c51dc5) (w 0x2cea259c4a70082 0x130664d842d0b32 0x41948ad904b1 0x2fec6e244c38082))))) (q (q (q (q (w 0x23b434884c98ab2 0xe3c10684810e96 0x323c41884c30ff6 0x21e40028613053e) (w 0x230422e88c505c6 0xca412c826d0966 0x132214fc0410002 0x1b1c22b44c388ba)) (q (w 0x1fec1c784c311de 0x231417188791dc6 0x419888c108ba 0x2ca22bc4b30082) (w 0x2f7445b8457073a 0x9b4715883f053e 0x104000832904b2 0x2b6422b8e0e8167))) (q (q (w 0xa6c18e8bdd116e 0xb8c15982590166 0xcc419484b3000a 0x1ef2059c0410002) (w 0x20c4348820d1226 0x22dc5ee8ef50c26 0x1fec261838f08ae 0x21e4003800514d2)) (q (w 0x230422e88c505c6 0x126c41f80b30966 0x9b602080010662 0x1b1c37884d3115d) (w 0x20c41088e1706fa 0x184c48b8bd90fba 0x145ee8af919d6 0x94c22e8ee3000e)))) (q (q (q (w 0x126c41f82f90166 0xcc446082e310f2 0x9b425980410002 0x10f401d8478853f) (w 0x32636380c88077 0x1b1c4578d7b0f99 0x21e417c8ee3097e 0x120c260431d9182)) (q (w 0x2fec18e803b15ce 0x126c41f800f05c6 0x185412986290be2 0x1174462829f116e) (w 0x9b406484b31182 0x41988ee30166 0x2743c4403b8082 0x10f44578ee50fba))) (q (q (w 0x2b9c241842d0af6 0x22dc30a849b107e 0x12cc460845d118a 0xcc4771826d0192) (w 0xec61185590002 0x2ce14f85f10082 0x12fc36387cd115d 0x32401d85590166)) (q (w 0x9b414f88b70c2a 0x230424d883f05f2 0xcc443c8ee3118a 0x117417180410002) (w 0xbe43e6403b8966 0x32679a88608167 0x38dc07e80f916fd 0x2136c3311556)))))) (q (q (q (q (q (w 0x214fc0410662 0xec00580410666 0x207c7468266863b 0x2bcc4578d7b097e) (w 0x20c440b82070d8e 0x20fc43c8ee3118a 0xc9c2838181033e 0x1d542d4859b0b42)) (q (w 0x121414f818905c6 0x21041048896864f 0x25c053891d107e 0x234c4718c2700fe) (w 0x22bc11083590876 0x25f42e385bb102e 0x21e477188c50b7e 0x62401d82e30002))) (q (q (w 0xc9c2d38485053e 0x826007831d0082 0xd6421d8aad0969 0xc9c4be85bb115e) (w 0xa7c0c488c51dc6 0xec10489a106de 0x1040008333001e 0x10400083330016)) (q (w 0x2a4644403b8076 0x344c2aa4209800a 0x127c25186508443 0xc7604d883e853f) (w 0x20fa052c0a5107d 0x954530432789da 0x167c35b8afe8663 0x252c2878a950cca)))) (q (q (q (w 0xe766928ae486df 0x115e64282771c39 0x117628686b50aad 0x3cc72a89f902f1) (w 0x42c72a448381fa 0xbba080c4830202 0x9cc0ff837b078e 0x35dc240410b8156)) (q (w 0xd3e5e9834e86f7 0x120e0c9809303ed 0x358c19782af1839 0x128e09b8e8e8937) (w 0x12ce3ee830310f1 0x10a42b58503089d 0x130e645844e8983 0x2c28681411585))) (q (q (w 0x50673c80ad014e 0x1424092895f154d 0xcdc5e984f48993 0x120e11684828997) (w 0x32ea117c22f1a29 0x6843c744cd8aba 0x1346663800a899f 0x5aa26fc5c71b55)) (q (w 0x15742a2416b847e 0x38425544e58862 0x16942cf847b0b4e 0x1df47ae859a81c3) (w 0x7a47a888db08f6 0x1342070c0e10302 0x124c15b44ab9de2 0x64e0c9898a856f))))) (q (q (q (q (w 0x1cba249c5611f29 0x9d45cb434d869a 0x9cc13a835889a3 0x15145ed85e084e7) (w 0x1c2c46d87730efa 0xf961f281e689d3 0x62275c1a70935 0x34da277cb6b14aa)) (q (w 0x323424144f58a2a 0x13f62e3892a8907 0x211a285cc611185 0x12b2290c7cf010e) (w 0x84c45944ad8ed6 0xb7a291c8370fc6 0x1bbc12e8de90512 0x976386872b0e16))) (q (q (w 0x214c3ef808906c5 0x16ec2cf4289894e 0x149633588c286c7 0x149e0e38ddf14dd) (w 0x3422144c2891115 0x2424020452b92f2 0x2400385318002 0x15265eb88c28a67)) (q (w 0x29e2200c4011185 0x199c4ba8b310d72 0x20fa2b1c3351296 0x8343e34095812a) (w 0x8443f445658f96 0x23022b2c5650446 0x1cec684456b9b1a 0x2cf42cd457b898e)))) (q (q (q (w 0x46a2bfc48515e6 0x25441438439181a 0xa1e242857f14de 0x230a284c5091185) (w 0xcb446143298652 0x15fe33388c2865b 0x230a2c2c6651185 0x194c340458f8cd2)) (q (w 0x164e48488c28b23 0x230a2cbc65f1185 0x194c28a459d8cc6 0x140e28188c28a2b) (w 0x145a283c5071185 0x143c46145178ca6 0x143628688c28a1f 0xcf22d1c6611185))) (q (q (w 0x19e4461433d8ca6 0xcd619a88c28b67 0x230a199c3331185 0x2a5446145cb94aa) (w 0x175657f88c28b9b 0x230a2f6ca831185 0x1f0c46145f3969a 0x17ee5e688c28bf3)) (q (w 0x230a2fec9591185 0x2ddc461460395d2 0x186663288c28c17 0x230a1a9c3531185) (w 0x326c461461b8cf6 0x18b63298c728c53 0x230a318cb311185 0x369446146339b4e))))))) (q (q (q (q (q (q (w 0x18ee3db88c28c73 0x230a31ecc5d1185 0x180446146419b96 0x19566f088c28c03) (w 0x230a32bcddd1185 0x38dc46146599c2a 0x197671088c28cb7 0x91232fc6530d39)) (q (w 0xdac46142458ca6 0x19864a588c286d7 0x230a0e3c1c71185 0x3914461466396e2) (w 0x16a62d488c28ccb 0x230a333cccf1185 0x1e84461466997fa 0x19be75688c28cd7))) (q (q (w 0x33b2338ca851185 0x9ec46146738ca6 0x19d63298b4884f7 0x37d203dc07b1185) (w 0x2dfc46146778ca6 0x19ee3298b6a8cf3 0x10233ec6531cf5 0xad446140418ca6)) (q (w 0x49609288c2856b 0x230a33fc9af1185 0x2f2c4614681943e 0xb2e32982ca8d07) (w 0x230a046c08d1185 0xdc446143ff87fe 0xe461c888c286e3 0x230a0dac1b51185)))) (q (q (q (w 0xf9c46144238846 0x117622e88c287cf 0x230a0a0c1411185 0x7d4461434f869e) (w 0x1a2654888c283eb 0x230a203c4071185 0x1304461439d873a 0x132626488c28983)) (q (w 0x230a136c26d1185 0x35c4461436f86de 0x1a3677b88c28d17 0x230a27ac65309e9) (w 0x158c46145278a4e 0x194e74087d28ac7 0x1a7668c81ab0031 0x1cca351c63119a1))) (q (q (w 0x14244cd46af8d3a 0x14c634e85308d6b 0x2674357869d0935 0x6ec0ee449b8a62) (w 0x3b1446241bb921a 0x19147ac86428a63 0x191679188168c87 0x20fa34ec4271609)) (q (w 0x1ae600586af8156 0x8f611e82371809 0x1aee215853708e9 0xeaa36cc0fb0b1d) (w 0x8a45ef435586aa 0x27a064c8990192 0x22bc43c8897070a 0xaa413f46df8032))))) (q (q (q (q (w 0x119c63b42a984a6 0x102e113840a88cf 0x1fec2058d7510e9 0x1b8e766882c8817) (w 0x195a372cebd102d 0x1864285866101ee 0x2ac13b82ee81ef 0x1ba644d88848c33)) (q (w 0x31a2375cb2f0fb1 0xe1420646ed971a 0x25cc6a985448def 0x375a37cc40f0e8e) (w 0x262a37ec7790e82 0x26740d38c8d046a 0x1bf637e85448dff 0x19ce1718673083d))) (q (q (w 0x35120a7c14f0ded 0x2eb446a47038b7a 0x1c1e4f985428e0b 0x329455685070859) (w 0x8c308849d1f3a 0x1c262de87968c23 0x20fa11fc23f1cb5 0x104283470f9cae)) (q (w 0x55c24e81b70e23 0xf2a389c03b01f2 0xdf41e9869b0b46 0x1a841f8828b10ca) (w 0x1f7446088af0966 0x1b3c46a8879118e 0x10b440f84d708de 0x160402085070d86)))) (q (q (q (w 0x12fc7ce87130176 0xac25e8599093a 0xec07c81570046 0x12ce44e88ce88df) (w 0x2314457855d1f15 0x1c4c44b84f9022a 0x3e40ab849d097e 0x22ba237c46f0076)) (q (w 0x1c5e41887dd0426 0x207a237c71308de 0x55c24e846f0e22 0x1bea237c03b01f2) (w 0x1f7445b825f05f6 0x3d6a17dc8c110a2 0xec0ab80230056 0x3e423785110856))) (q (q (w 0x1bee615854288df 0x1422388c24103b1 0x11bc00c846f0082 0x1c4e26b849c88df) (w 0x392238cc6c71155 0x1c760db86c70a0e 0x2a040a381ab0a2d 0x3e44c2800b01f2)) (q (w 0x145e2f4871d08de 0x1c7428b86c70cbd 0x7ec2a78adc8a2f 0x2d5c0538ac70976) (w 0x145c23780f9093a 0x197e45785178076 0x15062f089810a81 0x1c766b58ba917e5)))))) (q (q (q (q (q (w 0x2af22cac59519e9 0x1c7e24e8543097e 0x45444b81531126 0xec28b80f909f2) (w 0x225c59687fa8e43 0x17f405e472589f2 0x1ddc392854b0a9e 0x419183650e7e)) (q (w 0x2f632f81150082 0x51c00584850031 0x1c7a392c46f01f2 0x1c9444b81530abe) (w 0x13e408a80bd0fd6 0x2f632f803b01f2 0xec05e86cb1809 0x1c7e614883e817b))) (q (q (w 0x2b4014861113c1 0x54c646802b08de 0x184639280f90076 0x21fc401825f12d1) (w 0xfc2393c857117e 0x21443fd88790706 0x207c52387271182 0x10425f85070d86)) (q (w 0x77c1e0800087e3 0x1c744ee824f193a 0x395c67e80cd0662 0x20fc71382ef1276) (w 0x45425d872107e2 0xa42ca865f0a2e 0x54c015846f015a 0x166405e861101f2)))) (q (q (q (w 0xec3928c8d0916 0x10ac23f8510817b 0x3e439280bd019b 0x145c39088ae817b) (w 0x277425d41df8d96 0x11bc056851703be 0x3e401d81530056 0x157c55e8b2c83bf)) (q (w 0x230442887fb0a26 0x77c3898897115e 0x122c2cc81fb0472 0x54c64680cd015a) (w 0xec28b80f909f2 0x2f6392846f017a 0xf3446283d305cd 0x26e443c83230d86))) (q (q (w 0x8d400088511c92 0x29c01d811503f6 0x334245806500c6 0x3e423780bd026e) (w 0x3e405e81331342 0x27bc63580bd88de 0x225a066c46f01f2 0x454217854f0a8e)) (q (w 0x8c4ae415389f2 0x2f425e41df897a 0x289c066846f03e6 0x11bc07c80cd0352) (w 0x64e1158192819b 0x1b0c3648a0906c9 0x44288e490646 0x1de43a080cd022a))))) (q (q (q (q (w 0x77a066c03b02a6 0x11bc05e80cd01f2 0x122c2cc81fa817b 0x2b401584bd1f3a) (w 0x2f4100846f16ae 0x8044c289b8819b 0x3e605e846f019a 0x29c05e820118f5)) (q (w 0x2f606680f908de 0x355406782930735 0x24cc02b82410622 0x15b43c440cd8556) (w 0x67c2d240f98a9a 0x2f42a841df890a 0x8ae2f8866483e7 0x8e605e81df0cf9))) (q (q (w 0x16142ea853503b9 0x6741e685f100ae 0x35b42c7424f87d6 0x14dc0af810d0d0a) (w 0x8aa155c1dd03ae 0x90436786c9049e 0x8e405e82e3161e 0xb8c0028157029a)) (q (w 0xfac33e834e8457 0x90417181d70e22 0x3e20efc07103be 0x15e447a81df00b6) (w 0x55c05e822b02c6 0x3e61718005029a 0xff45e98a790b1d 0x19f417181c700aa)))) (q (q (q (w 0x15e4120819d033e 0x19f40e341df8ada 0x9044e587110457 0x58c0ef88f500e2) (w 0x140a681570a96 0x22aa0b1c0f905c6 0x272c0eb83eb07fa 0x241a0efc24100e2)) (q (w 0xff445585010b8a 0xa642168ef3083e 0x55c0ef82410086 0xb8c002814d02ce) (w 0x171c2c8835e8087 0x71a0efc5fd067a 0x18b40ef42398a2a 0x1b542e941df85c6))) (q (q (w 0x1b3c1ff81df0d92 0x114214846b17e6 0x1b412081db03ae 0x75c037805704b2) (w 0x55c0b3804314da 0xb8c002814d0482 0x24ca021c16301f2 0x904021817f14fa)) (q (w 0x58c1718005029a 0x13f47b48ee28087 0x2e40ee8067090e 0xc1403782c107f6) (w 0xaaa033c241083e 0x3da435280590d9e 0xb8c28485cb0c82 0x352037c0410482))))))))) (q (q (q (q (q (q (q (q (w 0x6c41b6888304be 0x10bc21f8ecb11e6 0x3b1c1e6842d08f2 0x1b5402b80710066) (w 0x1bc33e81c703ba 0xa6c185883f1956 0x107c03382590366 0x58c07c824102ae)) (q (w 0x43c086815f02c2 0xb8c002814d0086 0xb8c5e980008087 0x106a021c04307d6) (w 0x1b4c021819f033a 0x3b8a033cdf10087 0x2f4716406f8586 0x2e65c78071961e))) (q (q (w 0x2bc69c864f13bd 0x17140cd81da81ab 0x57e2b8807081f3 0x7aa0b1c30f05d9) (w 0x1d4405f841104c6 0x66e2eb8aae82cf 0x16aa0b1c26b02c5 0x305433341b1920a)) (q (w 0x11c164831883bf 0x3645f88ec0849f 0x9400d80271c9e 0x6741e1800b048a) (w 0x100c6ff81990342 0xb5c127825504a6 0x91c2b88075084e 0x11a127c6d10d8e)))) (q (q (q (w 0x93c59b82551ed6 0x109c16b82470da2 0x1fea023c0750856 0x1bb2123c879041a) (w 0x1fc08a8751180e 0x310c1338ad10f0e 0x93e26282751e42 0x21fa131c5bd0bd5)) (q (w 0x138c62642678daa 0xb060a389ec8557 0x70a182c22d1605 0x2f0c1b48de90096) (w 0xc3e05f874115de 0x1fbc3e9820b1049 0x110c124420b8aca 0x22d43318cb28633))) (q (q (w 0x99c45a434f87a6 0x207410d821904cf 0x27d404988cc8737 0x21fc0fc81fb0446) (w 0x22ac1008f09032a 0x83c106826687e3 0xe6c1f882679072 0x167c0c88e288737)) (q (w 0x20e42de81970906 0x83440e88b50fca 0x56410c82270446 0x3c2477141918402) (w 0x64443f8267041b 0x1b5445a43f186c2 0x21fc1f8881d0436 0x2a620c8c3610322))))) (q (q (q (q (w 0x21fc10c881d032e 0x86613385090daa 0x3bf4117868d17fd 0x89c40e87e510fe) (w 0x86445a821b044a 0x39240c8804104ce 0x8662998ee28323 0x89637783cf06c9)) (q (w 0x6bc0318a251dc5 0x155c07d844b0016 0x42848657153a 0xbdc46642278032) (w 0x10cc2ce8556845f 0x20fa1f8cb690896 0x157c2f043fb8936 0xd944bb81e68807))) (q (q (w 0x16ec51988b08837 0xa740bc44438b4e 0x4242b982431c8e 0x6dc2ef88b0853b) (w 0x2840fb446f897e 0x9d434541f78466 0x121e1168e248907 0x122e37b88dd1785)) (q (w 0x1aa27ec1a30c61 0x24021406b83c6 0x140603586e28087 0x42a0a1c14308b9) (w 0x1ccc313410b828a 0x144e109857a88bb 0x1bfa11cc23919e9 0x126c0dc451785c6)))) (q (q (q (w 0x87e253821e8373 0x13aa035c06b1399 0x10ec08d449b800a 0xec0308c2889d7) (w 0x2a4002848514b2 0x152e2f880f68a6f 0x2a4242853718d5 0x212440085408a6f)) (q (w 0x261c457858306ae 0x107644b86cf083a 0x1a5446d817d08b1 0x1b5c20787470d26) (w 0x934624812710f2 0x1fcc400897088b3 0x1b0c1d588310576 0xcc419b857f08b2))) (q (q (w 0x166c33a84f9083a 0x207c24f8c49008a 0x12fc21788d3085a 0x67c0c088970972) (w 0x240d48157035e 0xbc46ae8a350076 0x184177860518c6 0x2a429b86db184e)) (q (w 0x1bf215dc485000a 0x11cc4248801180a 0x107644b86d7144a 0x116644b88490df1) (w 0x21e422c858106ad 0x390c20e86c3024e 0x3e6406582a70622 0x234c15d842b13ba)))))) (q (q (q (q (q (w 0x55c0d784b9085e 0x357401d80090352 0x96c63182f1033e 0x14dc613806105de) (w 0xa9e24280050152 0x21e43f98c050ec1 0x49c3e4883108e6 0x1b542f480450b36)) (q (w 0x1b3453781b70d8e 0x234c51a82a71a96 0x60424280a90972 0x55c0d7819f00c2) (w 0xec00280090352 0x20f457740618a6e 0x54441b41278252 0x18463541518256))) (q (q (w 0x20da030c4850152 0x20cc3e5882f1456 0x16ec2e38c48854f 0xa9c10983448577) (w 0x157429f877513b6 0x1b4c291883f0092 0x347c7b4817d074e 0x17403089550e0a)) (q (w 0xec0ab88970402 0x12c43e08ca7085e 0x168415d84f908d6 0x121400284510012) (w 0x1266498097014e 0xa9e1008cad1581 0xa9c13180490b49 0x1144653842908d6)))) (q (q (q (w 0x80404b84850962 0xec002800902ae 0x1c5a024cc93014e 0xa9e64980a7012e) (w 0x1c2215dc4710235 0x1f22024c2a70092 0x25c15380490daa 0x13aa024cc93014e)) (q (w 0x16840308a6f12a2 0xc4664980a7090a 0x5f41d28bc51559 0x10ec25a82bb08da) (w 0x1c1468f8c4905d6 0x140ab80490622 0x18401d84850012 0x80464980a7012e))) (q (q (w 0x12414382a68093 0xa1e72e82fa8093 0xa9e24280410b95 0x214215dce711061) (w 0x238c175c42f1246 0x324c04b807f050e 0x13e415388970092 0x12142d285a10a52)) (q (w 0x25e030883f0076 0x18404b82eb04f5 0x225c0248c9300fe 0xa9c00482cb0076) (w 0x12142d285a109f2 0x12664980a71062 0x6bc2f880f71f2d 0x6bc6e9803b0092))))) (q (q (q (q (w 0x6bc6e940618092 0x24942c740978092 0x141c16785350d76 0x24624850105d2) (w 0x29644bd81af033e 0x140d4803b00b6 0x18402484850402 0x6a40cf8db90daa)) (q (w 0x20c204bc0970092 0x2b4a053c0490352 0x62446286c71d8a 0x6bc0c08ee310a2) (w 0x10bc01d8a59112e 0x16c2428061097a 0x12605380970092 0x167a030c2250efd))) (q (q (w 0x6d407b40978a12 0x9ee01a847c814f 0x30e2143c0af1811 0xe4420042a78112) (w 0x284441f413f827e 0xbae04d83128597 0x1772060c0c11dc5 0x25cc4a0854319e2)) (q (w 0x3b6217dc7470e9e 0x2a188cd3b0156 0xea474c4313931a 0x24426280e0868b) (w 0xe9e08a83688723 0x2fc21d4c15702f9 0xa8441f44018d2e 0xe1c08c841a8543)))) (q (q (q (w 0xd361a68c68883b 0xd5a21dc9bd107d 0x1692228c13b006a 0x65c77e812d0f3e) (w 0x22a22cc9a70a12 0x269c22c8dd50f26 0x3c24408408b8402 0x22c1cd88ab0d3e)) (q (w 0x1043648edf0436 0xc441f408b8ff6 0x1b5404588ae8063 0x75c1a887148117) (w 0x22aa1a8c3f900da 0x15dc47a8497173e 0x5f44d981d102d6 0xa0403381750392))) (q (q (w 0xf41d28f0f07fa 0x80404583170366 0x35c03a8cc0807b 0x43c0b48161019e) (w 0x33e206bc41f00aa 0x1cc00581e102da 0x5ae71981dc82c3 0x9620e4c03d14d9)) (q (w 0x72420f83a1007a 0x5820e8c08b0402 0xd41698ba50b8a 0x248406c43178016) (w 0x7740eb85c502d2 0x1cc18b8043033e 0x72420f808b03a2 0x15dc6a141d18402))))))) (q (q (q (q (q (q (w 0x744098810901f2 0x726100808b0392 0xa1407e81730aa5 0x96403981bb054a) (w 0x42600481310212 0x1d46fb81c101a5 0x8e421685cf103e 0x154c2aa8d410a52)) (q (w 0x234465a40d380aa 0x15406988f502e6 0x8e440f80d880ab 0x7040b540d383a6) (w 0x5a42a980d301ae 0x42402a810f02da 0x424033841f0742 0x22c36a841f0742))) (q (q (w 0x29b40e4803d0402 0x9145d24055807a 0x19cc156800b006a 0x71c0b0406787d6) (w 0x4ec01a8a63174a 0x2bd477980670016 0x2bd41b9831707d6 0xfac1d0825900e6)) (q (w 0x80404580551de6 0x4ec56d4055807a 0x2c0ce835080cf 0x2d641d0810d00ce) (w 0x34e04580550402 0xf40698e1904b1 0x71a069c055062a 0x3ec1af8677009e)))) (q (q (q (w 0x3e448681d70ba2 0x31c065857911ea 0xa040bc803f0186 0x71a027c10d0262) (w 0xd7a063c8d1158e 0x173c063833d0cee 0x7842bc8577033e 0x10c036817903ae)) (q (w 0x434033804f0016 0x34c12c82e30742 0xc5401e82010116 0xf601e8a6d00aa) (w 0x10e6568a7f0aa5 0x205a027c6d504dd 0x20b2027c04f007a 0x1b5401e804f0c8a))) (q (q (w 0x9545b98742807b 0x1b5401e8716809f 0x15dc09d8cf6807b 0x19e28686d880ab) (w 0x19c005868d0031 0x24dc02d86cf0d0a 0x80409b84070946 0x31e045803d0d92)) (q (w 0x13c1ae80c3083d 0x2c077806702ea 0x107a027c3a100b6 0x6c18d817506b6) (w 0x1b4c02787930156 0x80449b80c70742 0x22c01e81370946 0x332c41f403d8082))))) (q (q (q (q (w 0x20c4f280c8809f 0x51c01e8c010682 0x22b2033c0270132 0x22e43b87db0452) (w 0x51c100806703f9 0x21e411187dc80cf 0xf410087930ff6 0x17c42ea406780ce)) (q (w 0x82c02382ca8157 0x18cc002857314ca 0x351404b8a5d0d1a 0x1424033803d1b72) (w 0x235413d88f48187 0x8042d480c31426 0x1a343198067007a 0x17142bb8a128187))) (q (q (w 0x36e431980c31b3a 0x30e0208067007a 0x10b412c844113e1 0x342039c07500e6) (w 0x80401a80c799f2 0x17ac1698c1a8193 0xf410080c911aa 0xdc06340c980ce)) (q (w 0x284c10585eb1836 0x19c01e82010192 0x1e3427a8526818f 0x2e24220803708f2) (w 0x82c2f585c91836 0x1c01e82011426 0x15201bc0c300ce 0x1562f58c1b03a6)))) (q (q (q (w 0x5f40bb810f00e5 0x15446a803508a2 0x80406380370276 0x10a01bc067007a) (w 0x80c3e4813b006a 0x1c01e8201006e 0xf4698403780ce 0x19c01b857300ab)) (q (w 0x11c088824880e7 0x36404d883f1ed6 0x36742b4800701a2 0x2994368820b00ea) (w 0x80c1008a13006e 0x11e033803d00e6 0x6c24686350949 0x1d43688c4d008e))) (q (q (w 0x82c3638a651b3a 0xdc0398a130406 0x1401e82010186 0x300446a403780ce) (w 0x84033803d0416 0x15a42aa4047803a 0x11c01a8a1309ce 0x19c01e8021003a)) (q (w 0xf6c418401d806e 0x11e3fd8067007a 0x1ce1768d2905dd 0x18cc03ac69f07d1) (w 0x139c36388c70082 0x15cc09d8177021e 0x11c01b801d0402 0x15cc021803d00ce)))))) (q (q (q (q (q (w 0x1c10080470276 0x760338055003a 0x24e46c9403792c2 0x3bc43e940438402) (w 0x2c49c87fb042e 0x7401e80431016 0x2b8a021c201134e 0xdc021800b0b7a)) (q (w 0xde10089a7003a 0x20e2021c03d10f1 0x140c2a840479d3e 0x294c21c81f280cf) (w 0x30e10a88ae8137 0x284a051c0a3107d 0x1c62063c03d025e 0x64201bc0c7006e))) (q (q (w 0x1a8404b88510b8e 0x1a40cb83050082 0xd243fd87b50816 0xde01e80c7006e) (w 0x6400e89610cad 0xde0208037026e 0xf401b812f1a61 0x5dc71e8100806f)) (q (w 0x3f407f80f30bd6 0x4c4282855309ce 0x1b1c01b803d0402 0x15400e800b0ae6) (w 0xa746b28c0080d3 0x1f2400581311c8e 0xf4100857300d2 0x2034c055003a)))) (q (q (q (w 0x1042c740c79c0e 0x3c470c820501e6 0x6640638a650492 0x1b1c00e800b006e) (w 0x82c02a82030d9a 0x139a034c03d00d2 0x31e2f581d90a5a 0x16f42e4809b0471)) (q (w 0x17aa063c0c71836 0x19ea064c23f1ec6 0x26c06881c700ba 0x3242f28c1b007e) (w 0x31c3818553027a 0xdc100819d00da 0x1542b980690012 0x17ac270807480db))) (q (q (w 0x36e402482011836 0x154034803d0136 0x80c18c820a8137 0x15cc2b485e314ca) (w 0x15401e82010136 0x2bec563409b80d2 0xdc01e809b033a 0x1f9204dc06900aa)) (q (w 0x99c10887fb00da 0x1b1c023c0471072 0x10c02a803d0136 0x10c01e80468137) (w 0x31e3638054808f 0x145433d80650b41 0x25c03a40098012 0x11945a785510012))))) (q (q (q (q (w 0x31c0238069006e 0x179401e820b0ae6 0x26c02a86d109e2 0x10b456a80748013) (w 0x26c36884f10012 0x1a401b80550bca 0x6740638047007a 0x17aa004c069006e)) (q (w 0x15cc00482630456 0x26c01e82010416 0x293c3fd400980aa 0x36e4021800900da) (w 0x31d42774009807a 0x80401b81f90292 0x7ec02f805d0012 0xdc0048201034e))) (q (q (w 0x80463a801d0016 0x41a004c0370012 0x19141e18ccb0a2e 0x9644c38f0f083e) (w 0x3b8c16180011ede 0xf410086c90432 0x107c10d8eb2803b 0xb0c00e89870ff6)) (q (w 0x7610086c91dc6 0x24d41d283111c21 0x10647b78cd304b2 0x864771806f0826) (w 0x12aa00ec6c9003a 0x34c46e78d7f198a 0x176400e887905ea 0x5bc6bf401d8402)))) (q (q (q (w 0x21e417a8d311b9e 0x1b9201bc2010bb2 0xf61008f091de2 0x2bd43ee81b304b1) (w 0x20c413e821307d6 0x201201ec5d9007a 0x17140128afd155a 0x33c25f881f0b4e)) (q (w 0x2fd474d874503ba 0x1f741e68eb9006a 0x4a410983eb0342 0x8042ec883104fa) (w 0x15741718851003a 0x2444b86cf118a 0x3924037803d0016 0xdc36482191dc6))) (q (q (w 0x740d58a80803b 0x864100803d0016 0x1b240378e491dc6 0x3c2440b401d806e) (w 0x1fec107821b1062 0xdc3648ee3003a 0x8042398510803b 0xa6c30740258012)) (q (w 0x1b247244035851e 0xf60c18896806f 0x2d0c2518cf91635 0x23142ae8897126e) (w 0x10e2ac82350d9e 0xda023c3b31dd1 0x11c43281f90356 0x392202ac2350266)))))))) (q (q (q (q (q (q (w 0x17c44b86c91052 0x3a3c0fd84a3022a 0x1544c7800b034e 0x7402388650086) (w 0x4ec5334043846a 0x1424024859300ab 0x1a41c8888880d3 0x7400080190a12)) (q (w 0x104021883100db 0x390203ac6d31182 0x113c26187dd007e 0x3842ac807f010e) (w 0x19b444484c51602 0x261c284863900d2 0x20fc00080190586 0x10c418801d00ea))) (q (q (w 0x23042f88041118a 0xfe36786d30ad6 0x17c401f80f70031 0x360a01fc04105c6) (w 0x20fc49a8b07130e 0x1b4299813b18b6 0x20c400082270586 0x3ba436988c10086)) (q (w 0x640208509007e 0x3c3a01ec03d007f 0x15c12c82b10616 0xcb41e681dd058a) (w 0x90426783eb0342 0x1aa42da88171dc6 0x3b9c2d38041006e 0x25cc5918aee80af)))) (q (q (q (w 0x17743c3877d017e 0x225c094801d007a 0x20c41718851007e 0xf602b80370086) (w 0x12ec46284d71c01 0x10bc21888890d9e 0x3afc0668f6880d3 0x231c2eb899b0fba)) (q (w 0x10d436484a70a26 0xf42ec8aa700d2 0x60403f877f11da 0x146436e875d09f2) (w 0x1db427f851d0842 0x2f0c00b804b0006 0x2bbc07480410a8a 0xdc2c68787017e))) (q (q (w 0x17743be89730a86 0x21440948057003a 0x225c021883105c6 0xc8c1b4403d807e) (w 0x292c21a825f0002 0x13fc210803d107e 0x1b74001875d0eda 0x1514025801701d2)) (q (w 0x25cc5e18aef0a86 0x1e1c3be80bf0e82 0x225c094801d0bba 0x20c41718851007e) (w 0xdc020858d0086 0xfc44b818300ae 0xc6cd87fa8007 0xd9439c8c42802f))))) (q (q (q (q (w 0x436983231182 0x1fec4628387003a 0xf617188510006 0x1fec4288897023a) (w 0x12444480170006 0x454344403f85c6 0x222400b8041007a 0xfe367803f0092)) (q (w 0xf4021c115044d 0x23042628b9d0082 0x23142c383870da6 0xb8c428801d0bb2) (w 0x222400b80030ff6 0xf6367803f0092 0x1ecc51986ab1439 0xd9439f89631282))) (q (q (w 0x225c364811d118e 0xc3fd8387003a 0x419182e310a2 0xfc284839c807f) (w 0x17c4364836f0016 0x1b3c462803d002e 0x13b41f840578082 0x8644c3800b007e)) (q (w 0x15c36486d300de 0x1b3c46280010082 0x5e01b8017007a 0x3c4201ec74106c9) (w 0x3740c7403f8d92 0x12c04787010de6 0x10741b28bed0e7e 0x11c43284cf0646)))) (q (q (q (w 0x20fc00e88310232 0xb8c4288387002e 0x1fec36788c50ace 0xfc45188170006) (w 0x5c364820c802f 0x6ac31e4017902e 0x195c28485f10cc2 0x20c40208037044e)) (q (w 0x45408e8119112e 0xc3fd82e310a2 0x118c2488af0807f 0x287434881050206) (w 0x5742f085dd1976 0x1c044a087b302b6 0xc8c1b2873f12c6 0x159c1c380010082))) (q (q (w 0x231400b803f008f 0x214400187fb0d9e 0x20fa001c01d05c6 0x365441f40179ede) (w 0x15e0098abe807f 0x27a034c457107d 0xe3c3598c0f0d5a 0xf601e877880db)) (q (w 0x1be0ef83f30ccd 0x103201bc03710f1 0x141c34140758ea2 0x26e1c18364810f) (w 0x31a2063c3090551 0x28cc44640c980e6 0x3c6c5e140cb88c2 0x9d41a680c8819b)))))) (q (q (q (w 0x8943a540c9907e 0x1c2c57740cf8dee 0xe1406782250772 0x26fc0328a1081a3) (w 0x16fc233866881a7 0x2c16785c312fa 0x35e28481430952 0x93c0c081870521)) (q (w 0x222400088c10b3a 0x386c06b88970aba 0x3e1446040d784ea 0x26e406b883f1112) (w 0x219446280410dae 0x78c69888af0942 0x34609480d081af 0x225a06cc89710a2))) (q (q (w 0xee406740dd8cae 0x89c19181150836 0x36442883850002 0x35c462804110ca) (w 0x1f7206bc1e31a62 0xec06b40d99dda 0x2c25f849c81c3 0x15640c08be115a2)) (q (w 0xd9a077c11500e2 0x169c12d85dd0e72 0x3bc30080971902 0x15641c28ac3022a) (w 0x12403888510a12 0x1e3 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,178),(1,1581153),(4,1761313),(7,1786039),(8,794786824587141553511416922129),(9,18943588268311194510422012578471608343),(10,71946777681974601931646337049015083037),(11,106115422855214),(12,1786071),(14,794657),(15,1458263),(18,65894242384129611611045921),(24,9150666051477992169518),(25,1080987069898670224),(26,127006882013353),(27,1785920),(28,100616656707630),(29,1695927),(30,1544765462205054998),(31,1121523314097201198),(32,115),(33,127008022347799),(35,36573584959408405825658902),(36,14698537099),(38,91284893901607603404111910),(39,87420973473838),(40,130868618266211813188427790),(42,968389382498361479),(43,18943588268311194510422012579210027040),(48,194067560849430),(51,972895731307823218),(52,9150666051479267237934),(53,4543799551110257259754182165364767),(54,309521583406453126157295681561),(55,6899870505871676227698),(56,127008090284239),(57,833264898855452814),(58,1950094376806318112),(60,716156463458140176),(61,102816619053134),(62,1085481323139833991),(64,9150422813657874776121),(65,986375740105891990),(67,1121520566727778418),(69,8486511185785705512993),(70,9334894770645156020338),(74,79724190720046),(75,990912328974418034),(77,11437274089915626496022),(79,36574286124867380379582496),(81,113809185431598),(82,87420772114478),(83,8338914727844826472562),(85,9298276032315267891314),(88,69521278340602505079373983),(89,279805884528870633537433624608),(92,1121523315238363340),(93,963870386419859607),(94,14161666199),(95,3547423),(96,117660227412057),(97,123149664657439),(99,8892366574258851537069),(100,1040432129304018990),(101,871584748658291338996532043808),(102,26296202859673312393682958),(103,36572404390318882435629078),(104,36573216069577773060194335),(105,69822956298608908667502734),(106,1085494517682266247),(107,614088083216700553295521390623),(108,1040445322436419600),(109,255041945254986797511415685137),(110,986372990856740950),(111,1040455770481967273),(112,614088083216637499602001993759),(113,279803768244540444497489870862),(114,56831271426894235342291427456484769871),(115,932341891634372743),(117,511841506800300719987525046715560516452374),(118,8080394567646606147729),(119,4685768995228058917289347967615007),(120,314457299012562379284141585562849622884383),(122,6957173539756478022558477596229657),(123,8338914727845095194738),(133,842273747377578119),(139,1072111387911702669827462397966),(141,7674777888649368551563),(143,842268247806033966),(144,9150666050926625734753),(145,139101106733120),(146,8523382168580378509426),(147,26297162157928485549760538),(149,9150449851754554531870),(150,986376289995956359),(151,1843386),(159,8486470648442263855218),(160,69823472938063306794721394),(167,299610809352780439751368302624),(168,41210611604507597074156980532410581022),(169,188030649950359),(170,103366957998188231465033759),(175,1121523315909517519),(177,1085494515534733454),(178,1085494517078237230),(179,1072108970650359255324858507286),(196,2039994),(201,788217356501590155),(205,623989487726358860651275321500),(216,10588994101595125514272),(218,1017931725836279922),(219,123709286916303),(220,532370136464167243140016840839),(223,289711822990003856170797113388),(225,34456525938062699905761286),(226,9150449853955188408377),(227,995415378846400626),(229,121508115734677),(230,11843354666614263267366),(234,9150666030035837517881),(246,299615645461932312132623532057),(247,1139531114798792861),(248,55011954215821988738547726),(249,972895730905170071),(250,8302021239695461113970),(251,7637668203529170501777),(260,8486434621845811880075),(261,864778000075456545),(271,100953570727747032017616910),(272,69521204589650608743833750),(274,231450956193814),(275,127008022642802),(279,9298140877037580460079),(286,9150598470542459920441),(291,105563317084191),(293,139101107060769),(296,222104838832168),(302,86743637538542289527496718),(306,6125540257300004097690147737665578),(310,8338910223695779127410),(313,824254950284402785),(319,8486322025807343861928),(321,126458467311655),(323,968387731083411591),(324,39881505337842623694847602782835703855),(325,37783101264002722077868049),(326,36271648864101102483046444),(330,41210936217151951820151936521968410656),(335,1085495068377850032),(336,72846340961464289342849070),(339,240186966941230172021448769553),(341,1085485721588998279),(346,9187464955233519591538),(347,4575283467173063131176),(349,10552357352161302282254),(350,11142297321521979711530),(352,968387730009702535),(353,1532085),(355,12618036865563303231567),(359,120960977617035),(362,842269348257276049),(364,45639348037428601246072864),(365,2398324453952106733582),(368,517519691585273118271856623762),(371,36572404390318332344270870),(372,8523382166934332252302),(373,1085463728604979335),(381,794823699591872109683300106262),(383,26297162157928486757777430),(387,97318390079534),(391,71946777681972486200700469567958466566),(393,716158662683476102),(398,79724190687278),(399,932341341542989970),(400,8855473096552094556231),(402,846820507706706249576388157522),(403,96767157788718),(404,100617462112370),(405,436899197472727065),(406,102816485367922),(407,842272098110136459),(408,1080969475833340048),(409,100617327632498),(410,102816350888050),(412,138550948839478),(413,846820506821127387566534443087),(416,1008911880117420065),(417,8855365002463449587776),(418,75263159303789047847223432),(421,2454453846526542553223684694417430),(423,5111721875293160009187239610023997),(425,1017933926738862194),(426,9150449855604658192552),(427,7969808679346279465096),(428,1035928528602734689),(433,1139534415481421978),(437,8080642274973436698738),(438,14631256184),(439,1117016967099867250),(440,8080281956762583310425),(443,299616552525263421529146122272),(445,279803768576604373966018437152),(452,788217356300263559),(456,542281209981927381693565763615),(457,106690101873919229694304270),(459,936862532618076299),(460,11807033205447031390240),(462,76171477238713925323776114),(465,136901614207129),(467,1396198901304148006),(468,35893496777464856511355678580290945158),(470,1116998273120780440),(471,12323339334091253866566),(474,6789226065277897228334),(482,4665493987269416991105309108199456),(487,51),(490,986403780672577695),(498,389297983337219435691833900675521799405574),(499,869297544567799922),(502,128104447197230),(504,72544072541012140537995378),(509,118210050646062),(511,8154429267762761384050),(512,131957033476273),(513,12986944724889504055321),(517,1008911880117485601),(522,4543710409148386094868209466605594),(523,1843312),(525,16926990841650492131721238),(529,869297544567668850),(530,216059672625224),(537,1080990919330308294),(539,827042477460455760500823244872),(541,1044962120432017454),(545,7140034650688970015761707878244384),(557,138554371571901),(558,7084391982655930638369),(564,120410080493651),(567,871582331028445444661406564384),(570,66800678634040638034854036),(571,1121524412870746278),(576,11806425149669892284448),(577,8523220017003560591474),(579,788217356501598353),(581,299607786041985620508739362830),(583,871584749544235018415329902624),(585,12618117929805699014681),(589,842269348257259659),(592,1974458),(598,1945599024791339022),(601,9298276029016866521177),(608,9187514494833447780466),(612,8523382168583465590898),(613,544749839051600474697813344396),(614,106390084357094681826557981),(616,8523238035801190350995),(618,8486515704233438339277),(620,71334740879533037279838348),(621,8043712770123626700938),(622,123323051700608133906350132),(623,1139531115805499549),(626,103367622153040725921095702),(628,710640149700285549333606301718),(633,13577348635934797389872),(637,990912328638808198),(638,846779544954364018),(641,118211795902578),(642,118211795427475),(643,120410819158130),(644,120410953375858),(645,1017933926738837618),(646,118211661160562),(647,120410684416114),(651,7896075761091853148299),(656,7600878292668978028559),(658,124258908258418),(661,195611150781955346336275677201),(664,136354474958935),(665,1532051),(669,73752592536779443454320793),(676,842266599142613106),(677,8486488680434771607666),(689,1117016964952383602),(693,136355549855849),(695,1013431426891849943),(703,134155586650226),(706,134155586912370),(708,986391685037818015),(709,74961665925842512922214550),(711,134154512908402),(713,842271545871089778),(715,134705409581170),(718,124808731189362),(721,134704335839346),(724,990912328974811250),(725,12987070831177367224352),(727,1135030266030686301),(729,136905641074802),(741,986406529451376754),(742,1017933926604423282),(746,9298276030116244635762),(758,842273746773524594),(761,1139534964968824946),(764,124259646742642),(765,1121520566459342962),(766,986407080079966322),(768,1049459124130234482),(769,9003029041347177382002),(773,990912325082046578),(779,34155733468823776454246414),(780,1040427732599824519),(781,1121520564580032626),(784,1121523315976626377),(788,9335038901779036323954),(791,14508844018487257410486286),(793,986407080079450226),(796,1099002568590942322),(797,9335038899576925937778),(800,986406527370879090),(801,7464223873909382567510261274902572),(809,9150449851753615007760),(810,986406529921523826),(811,986406526230118514),(812,1017933924859535474),(813,8338910223695174844530),(814,990912327095312498),(817,6936818041062914310258),(819,6936818041063652671602),(820,69823546729544850863652978),(821,1042382087290659613793833115686),(823,6899865994574192230514),(824,842273747041992818),(828,842273745968218226),(831,842273745229897842),(832,896319142465953906),(836,986407080079573106),(838,986406525491798130),(846,1117015867454496920),(849,6936818041062712983666),(850,1139531116342124698),(855,87420772081710),(857,37783396393906147640672288),(858,8080642291464701821042),(860,716152614698434606),(863,15906611389),(879,554663031141114084082057666592),(880,102816619585650),(883,222652312666118),(884,8265105228602035347534),(885,8264825971336050040848),(887,3449143),(888,34155991687204313848217632),(889,3514655),(890,3547439),(891,11806461178467179749408),(893,240186967199498103152007438358),(897,1013430326775996573),(899,36573843362474465589395478),(903,932341891030114350),(909,164380478373928),(911,8486322022506594091054),(917,3481903),(921,102815008776326),(922,87421443252359),(928,3547447),(936,3547457),(937,11806208973589243494429),(939,7896026202252887867535),(945,3383631),(947,3481935),(948,255041945181199821217651351566),(951,8080642294215360282803),(953,3449175),(955,3514711),(964,977397681265098894),(968,3481959),(970,1085481323139948679),(972,8080642292017880490119),(982,85221950218374),(984,34456525915544701768908806),(986,1008911879848984609),(1024,1117015863091470423),(1026,126457662332999),(1031,871575682010008341325995057232),(1034,1974396),(1037,9150404801458388541468),(1044,542278793642921171429886263318),(1050,132503634411578),(1053,12322934001327489499206),(1060,963870386419859479),(1070,8265105217604838694970),(1080,8486466157489234174016),(1089,119860593377358),(1097,1117015867252736089),(1100,119859653853248),(1117,1085481322938507406),(1125,792357796324581029851909455904),(1128,14832836817),(1130,1008911880251637793),(1133,3383583),(1135,138553096405056),(1136,9150621011627119288416),(1138,9150593972441799458873),(1139,871584749913088801011032358944),(1140,19647110820264355939139598),(1142,3449209),(1144,279794095989347741577211330592),(1145,126458468450406),(1146,119311441690777),(1147,3383599),(1152,1044962120431952007),(1153,9298023790046486437952),(1160,11437526296992653131814),(1163,1117024664621293736),(1165,9150666051479267770566),(1169,26297162157928485549760526),(1171,8043483056850581823504),(1176,19647258394216945615552526),(1181,932341340871843994),(1184,3514721),(1185,2892097),(1186,1445708812874547232),(1188,102814874558598),(1190,7822356349788487794823),(1194,76170591763467142023053466),(1195,1139531116141191322),(1201,3383607),(1203,2629943),(1206,16926990787607296603275286),(1207,2810143),(1208,26599578080260235488083990),(1209,3383639),(1212,1292563332980850710),(1215,9150593984536427307062),(1218,932347937941610635),(1221,788217906391629963),(1223,842261101920067731),(1224,106115557187752),(1226,1589806406616612896),(1227,986391133402873998),(1229,986403780940742794),(1230,842269348257251467),(1231,932341340804694166),(1234,19647258394225192422604814),(1237,96718677764131256539545629),(1238,23879015370789649801011222),(1241,121508719665298),(1244,1786042),(1248,8486340029205837258813),(1250,138548934615101),(1252,116560246309013),(1257,14508844000472858901004302),(1258,8486340030308973068315),(1261,3481969),(1262,1080987070167130256),(1263,1040445877024571527),(1267,1116998273120780461),(1270,932332544376094855),(1273,1544801199621603384),(1275,113812742193233),(1278,842270998531358858),(1280,2072672),(1282,113810124955694),(1284,136352327213111),(1285,19647258394225192691040270),(1286,100615985488010),(1289,1008911880251703329),(1291,990912328639144095),(1302,1445686270402904086),(1303,19647258430258388293386262),(1305,12987052816778924843040),(1307,96768432914478),(1310,12987052816778589241376),(1315,1080969473349263407),(1317,10551893420373096783894),(1318,932336942758183047),(1320,7969961830324536705174),(1323,1121499123901980838),(1326,118211594215559),(1327,279800745413397015364444094489),(1331,968389382498336903),(1332,1116998273120706712),(1340,1135043461982617789),(1341,136355885326525),(1347,869297544030929050),(1349,977398780709625990),(1351,12987016787981636993041),(1353,981899081869263046),(1355,1013412731167121555),(1359,36572404367797585294180384),(1363,120410617782426),(1366,127007620407462),(1367,990912328639299788),(1368,16926990841650492131688462),(1375,29319698144468883111936022),(1377,1040449725517127830),(1378,1013413832088191132),(1379,114363102093451),(1381,986376289995956366),(1382,29319698112943136233275424),(1383,26296202859679909463449626),(1384,29319698112917294823981078),(1385,26599578080272879938953242),(1388,100616656593031),(1391,4612122915974116999197),(1397,111225344855148633803726895),(1399,10551929453568162258970),(1403,8560329705974331457736),(1408,36574286156395326617550880),(1411,986403780672577675),(1412,11437373169657520209951),(1413,36573843362462369485094944),(1414,100949475365906288218857546),(1417,96718234826095207838384153),(1424,120960977158227),(1427,1445708812874612768),(1430,12618009843415447429145),(1439,103915929870504),(1440,8302021240799134081227),(1443,279803768576640410460558196758),(1447,972895730301067417),(1450,130305953980587),(1456,127008761258150),(1462,29319845686869884500394006),(1463,101716906573991),(1466,118207768879242),(1469,1842000838185549863),(1473,534854176828936409132123234440),(1479,136903762043084),(1481,3579060207452397232153),(1491,8855328947281171587153),(1493,64684246680382504472526987),(1496,1121530463204868153),(1499,932333094467477639),(1500,8523332624586430890122),(1501,76473708738656327737770163),(1505,10551929453568162258958),(1507,121510599155912),(1520,1040449725315375251),(1523,529893348842609483884679807110),(1524,1044962121572802695),(1525,7637672709877576908938),(1526,16926990841650492131713038),(1527,824246703410585742),(1529,111611974123661),(1532,1022413884181561479),(1535,716152614832693382),(1537,4612122915974116933661),(1538,1116998272919207993),(1547,103916399558813),(1548,1842004685268148230),(1549,123709890822301),(1551,102816485294234),(1552,1139531114798727325),(1555,932356186829086859),(1565,8597218666330316988586),(1566,1040428282691272873),(1567,846779546028318867),(1569,12987016787981637378080),(1571,10403111055),(1575,1139531116342476954),(1578,100059920670745),(1580,9298023808193931911324),(1581,98416425255046),(1583,837765749099683982),(1587,131957301805227),(1589,986402131404865678),(1590,554663938831958801190889914512),(1592,67707557569739948162424879),(1602,127008760782983),(1603,1139531115805270173),(1606,963870386017198219),(1611,8486511180284925698087),(1616,1040445877024710791),(1618,1859699),(1623,34155733468823776722681870),(1624,12617969311018801094687),(1628,7600896314770914394139),(1630,26296202859679909463449614),(1633,986391134678106271),(1638,720663361822449710),(1641,846779546095444138),(1644,986401578830520467),(1646,1044962122311065646),(1649,6862977016624879648906),(1650,64987511270063823201181838),(1655,101716571013289),(1660,118761685377159),(1665,833262149740863630),(1669,8264857502583775559738),(1672,102815948431406),(1676,968370137823658119),(1677,986391685037899935),(1686,136901748514995),(1687,9298086833846011830353),(1688,123158188507169),(1690,933474495296642634549762899982),(1691,65289927304997658451706002),(1693,792729753027223687),(1695,132503232192558),(1699,9298167939323516395550),(1700,1121523315976298665),(1703,8523382168583667310797),(1704,279803768724178316658479456278),(1711,981898531710288010),(1712,255044967790932805512935505942),(1713,6936818041062713122950),(1714,896308694488260742),(1715,8855364996965891448886),(1716,66498484158208914712928410),(1719,7600923336367873310753),(1721,569518312424582741825109966982),(1725,123159664599129),(1726,8265069192107898028065),(1728,716156463458951214),(1733,936862533691826311),(1736,1022437525493801114),(1737,85772108046369),(1748,1841989291971141638),(1749,990912328102273181),(1756,105563720744993),(1757,279803768576604364068803043350),(1760,1040437628540108969),(1761,8080516174183870578843),(1766,8486430115490425069607),(1769,1523827),(1772,968372336846889098),(1773,9150620988537844391975),(1778,12322780866295170981919),(1779,100949106358957323512569887),(1781,11806425149670160719904),(1782,34155991687204313848209440),(1785,23878056036510077672480790),(1788,2398328957001978265617),(1789,1950137255880548374),(1793,279794095952431733781381193750),(1794,65289927304997659861041304),(1799,93469830922286),(1815,968374537145081902),(1821,792729753094307879),(1825,1008911880251736097),(1828,2064602),(1829,9150512907648506642489),(1830,136345952133207),(1832,96718529974000387191210001),(1839,792727003308638254),(1840,96768433111086),(1841,8855364983771751915550),(1843,11806425149670160793647),(1844,842267148361449518),(1845,842268248410013742),(1847,932341341542989959),(1850,26296534923593984359268377),(1852,8523373161384681005198),(1858,96723215973969593341706272),(1859,279803768724178326555694850080),(1867,792726452680319022),(1873,8376917447770257617167462351634511),(1875,113643491624268673533354039),(1877,138553095626845),(1880,2064499),(1887,1523837),(1891,1080987069696835665),(1892,119859250921496),(1901,9298167922280885215325),(1905,2064570),(1911,69521167673662056447795350),(1914,8523224525001234464906),(1916,9150512881256066572303),(1920,1581152),(1921,106114751733806),(1930,842260551761551505),(1931,1843418),(1934,1974490),(1937,86867928424477),(1944,990912328102273183),(1945,1139513520800653469),(1951,981898531508961418),(1953,1860035030454681622),(1957,623979815212848661163731550350),(1958,1400667868462891030),(1959,132503030800430),(1963,79170139054095),(1967,12618117929806504124441),(1976,1040445325121503367),(1977,936862535235395729),(1982,11142342363015744405542),(1983,1085494515534741673),(1988,986401580642582675),(1990,93469629595694),(1992,2398324455051618361358),(1997,127005875298350),(1998,113813212414094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573637 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a9a079c0e110a1 0x28f44b1863f0f66 0x1d2c3bf8b090822 0x219c00082250646) (w 0x3cc094838501a2 0x38406b80f1112e 0x12844dc8041118a 0x21e40f18d31115e)) (q (w 0x15bc33440d18d8e 0x3b8a06bc5b70b72 0x2d042d440d181a2 0x3c603880d701c3) (w 0xada079ce3b107d 0x10242798647057e 0x1fe430a838b071a 0x218207cc38f0ffa))) (q (q (w 0x9cc1bc40fb8d8e 0x3fe0a5835881fb 0x195c1b188610a96 0x40643681810a12) (w 0x131430b81e5157d 0x219c07d81038aba 0xec42d8431106a 0x40444b886310da)) (q (w 0x34402089b910d6 0x543528808820b 0x3a9c38387bd09f2 0x185407d81290aba) (w 0x210c0e286c510ce 0x218c0808897020a 0x104068886b10da 0x195a00ac1811372)))) (q (q (q (w 0x79417d40fb81fe 0x3fe0c0840f1416 0x32e440c84310205 0x1bea080c1e313aa) (w 0x41665784c503ca 0x379c2ff838d04c1 0x1d443b38791081a 0x1c8c3bc87750bde)) (q (w 0x306437382c70f16 0x63408288b90642 0x4e43f841058316 0x3f61be838f01fa) (w 0x94441f82fd01fd 0x2c2c1c5838d01fa 0x222c44386150dce 0x168427c847b020a))) (q (q (w 0x225c08085c70d4a 0xd6407d8371001a 0x62c0c681870302 0xee44628a0106c2) (w 0x2054771803b077e 0x544dc804101a2 0x45409480dc81f7 0x201c07eca2f01bb)) (q (w 0xe1407e40ff9036 0x2c2a07ec8cf0672 0x1574428856b070a 0x25c44b88c51402) (w 0x3fc07e85c70d8a 0x61c1de83b901f6 0x3440c089b9002a 0xc0c37840158082))))) (q (q (q (q (w 0xa1c41f40fb89a6 0xdc42628b0081fb 0x18e43368a010242 0x222446088c50be2) (w 0x131400940ff8076 0x10c44b886c7115e 0x15ac07f88970182 0x231445b88c11112)) (q (w 0x5406888650d8a 0x3b8c4dc80410076 0x139462188b88027 0x2b3c44b40c18aba) (w 0x3dc07fc323070a 0x17c4462800110a2 0x34400a89b90026 0x2942009cebf0082))) (q (q (w 0x4c43c401591ea 0x4e43c812f0186 0x30e1c083010821 0x231a068c1890025) (w 0x15d433441018d86 0x13ea082c4270852 0x2b442d385590c66 0x3792083c50916da)) (q (w 0xc457410988f6 0x1e1a086c6d50007 0x14bc2ee8e791bf6 0x12407780970b4e) (w 0x2b0c08a80710ab2 0x7445740ef8a12 0xda40e18366803b 0x12e025825f011e)))) (q (q (q (w 0x10e447a81f30029 0x12c0f54015885a 0x23e05f874103ce 0x353c23f849f0b51) (w 0x44625f8402821f 0x4dc55785a711cd 0x14242f881250992 0x10c402b413181ee)) (q (w 0x2cb419d87f080af 0x4f603f81fa8273 0x20fa057c0af107d 0x9a441f414384ee) (w 0x52e480883e828f 0xac205bc2d7016d 0xabc41f415b85ae 0x586172883e82bb))) (q (q (w 0x20fa054c0a9107d 0xc3441f416984d6 0x5b65fc883e82d7 0x20fa0b7c4db107d) (w 0x334c41f4173987a 0x5e6677883e82ef 0x20fa0c1c1b9107d 0x358c41f41879a06)) (q (w 0x6364cf883e8317 0x20fa0c7cd8b107d 0x370c41f4191987e 0x67e737883e833b) (w 0x20fa0d9cc27107d 0xdac41f41b99316 0x7064ce883e8377 0x20fa0e1c663107d)))))) (q (q (q (q (q (w 0x352441f41c98cce 0x74e16b89fc83a3 0x20fa0ebc2d70cdd 0x30ec41f41d997d2) (w 0x7867a5883e83bf 0x20fa0f1c32f107d 0x24ec41f41e585aa 0x7ce13f883e83cf)) (q (w 0x20fa0fec2d71f11 0x3dc441f42039efe 0x46e16b811a840b 0x20fa106c799107d) (w 0x39c41f420f8712 0x84618f883e81cf 0x20fa109cd3b107d 0x2c441f40df81be))) (q (q (w 0x856671883e8163 0x20fa10bc2d70441 0x126c41f42098412 0x42e085883e8433) (w 0x20fa10dcd19107d 0x23441f422189a2 0x64e0c9883e811b 0x20fa063c0c7107d)) (q (w 0x186441f42238d46 0x8ae28b883e8453 0x20fa11acc5f107d 0x59c41f40d581aa) (w 0x58e0b1883e82cf 0x20fa037c06f107d 0x120c41f4239869e 0x906243883e847f)))) (q (q (q (w 0x20fa039c073107d 0xbac41f42459b82 0x34e069883e8493 0x7ea127c009112d) (w 0x2410081f90eae 0x39428d82c684a3 0x250462185db049e 0x1ecc3dd876312e6)) (q (w 0x1d2a072c6150d22 0x71442c84810cd6 0x21ac30a810d06c2 0x157402b41c584be) (w 0xaf41dd88f084c3 0x23dc17c825f038a 0x27ca0e2c4810e8e 0x98e21884930ac2))) (q (q (w 0x166a133c2371999 0x259c584426989f2 0x138c7b9426b881a 0x9ce1198c8c84df) (w 0x5f41ab89e716dd 0x9de086887884eb 0x83405e8b8f0aa1 0xe6207ec0fd088e)) (q (w 0x4c2106c8c105f2 0x376411280490efe 0x374c1b08227022a 0x2e2098c1890002) (w 0x50213dc4451f3a 0x50605c80710856 0xf6440b81970481 0x3ec6bd87dd1616))))) (q (q (q (q (w 0x15ac00e80f7038a 0x26e445b8831070a 0x21e446288af1182 0x374c43283610be2) (w 0x2fca07bc10d0026 0x904265833704ae 0x171c0cb8c870c16 0x1fec5478078838b)) (q (w 0x33c73a8941022a 0x205c3a983d90e9e 0xc8c43288c1038a 0x26e409888970002) (w 0x374c0868879070a 0x6945dc407986c2 0x1fec25f87dd03ee 0x45408e8a3d151e))) (q (q (w 0x222411289410092 0x8341bd874b0e9e 0x4c444b8d7b00f2 0x26e44188385003a) (w 0x21e446288af1182 0xd84086801301ee 0x1e62bc80708027 0x4e77186c30025)) (q (w 0x17042be85070a75 0x1fc16d40cf8b66 0x111440188391f3a 0x3de03c81410172) (w 0x4a067c0cf05d1 0x205a009cee30d8e 0x4a098c7dd043a 0x2144009cee30d8a)))) (q (q (q (w 0x3cfa01dc03b034b 0x1b1475841c59ae6 0x836009833883ef 0x346418810d01a1) (w 0x222210ec1351b01 0x45c25642418076 0xec4159818684af 0xed4194818314d2)) (q (w 0x14357821b1c5e 0x4fe086813f0242 0x8fc06480a50429 0x6240a4813f1f36) (w 0x4fe0688041034a 0x1fec07d821d0fb9 0x231426281ed0c2a 0xdf401d8889116e))) (q (q (w 0x4840028007076a 0x3ee0d2827701a2 0x20044dc8829112d 0x34c11a8115026a) (w 0x225c10a80a50192 0x34411f8f9b027e 0x62402080fb034a 0x3941be8eee8193)) (q (w 0x226435383710a12 0x21dc01d886f10b2 0x4341a1887d021a 0x34e09081490076) (w 0x15641be837b0529 0x1a243468eef19ca 0x3ee09081490a12 0x15641be821706f1))))))) (q (q (q (q (q (q (w 0x3b240598ded15b2 0xdb426281ed0c2a 0x3ec01d888311e6 0x6940a4812101a6) (w 0xec06480d10082 0x1b0c4bf40d38312 0x359c4278057041a 0xec0098843108e)) (q (w 0x3ee06988970082 0xd0c43b826110f9 0xec086885910de 0x1cd476380b2827f) (w 0xa54443855d0c2a 0x18540594183911a 0x2ce435885d10c6 0x157444987351df1))) (q (q (w 0x514218825700ae 0x3e202bc4c505f2 0x37ac4e080830d42 0x1e041bd875113b6) (w 0x123c2ae88f30f0e 0x13140598057117a 0x4840a2813f0306 0x225c01d80c90082)) (q (w 0x62406880fb01a6 0x6940a482268077 0x15e01d804101a2 0x3bd403f81a903fd) (w 0xccc3c3837d022e 0x35ec00f8a3d06f6 0xbe444b8041118a 0x69412084c501a2)))) (q (q (q (w 0x32401d805704ee 0xedc13240b39372 0x1bd46f5834707ae 0x310c04087870ea2) (w 0x2cc09a880106f6 0x34400981a50482 0x15c44b803b0bea 0x624064827705f2)) (q (w 0x2da009c8af1182 0x2b2c09685a100be 0xee11885bd032e 0x4bc00e812f0025) (w 0xecc009cee30d8a 0x1a945aa8bba80af 0xfdc26f81ef0b8e 0x4a040c0130342))) (q (q (w 0xfbc00940b3865a 0x3462c980128193 0x4a069c1af0025 0x68400940f9835a) (w 0x45e0d5801281f7 0x4a090c1a70025 0xf0c009412d878e 0x4fe0ca8012825f)) (q (w 0x4a0a2c1a30025 0xf2400941498332 0x61e1e680128307 0x4a0c4c3cb0025) (w 0xf44009419587ee 0x6663708012832f 0x4a0d0cd110025 0xcd4009415d82ba))))) (q (q (q (q (w 0x6961e080128347 0x4a0d3c3f50025 0x263c00941a987e6 0x6b639980128357) (w 0x4a0d7ca970025 0x152400941ed8bda 0x8565838012841b 0x4a10bc9910025)) (q (w 0x346c009421b8c36 0x8c602b8d0a843b 0x4a0bbc1770025 0x39ac0094235950e) (w 0x95e61080128483 0x1320c5c18b0025 0x644009404d80ae 0x98632c80128323))) (q (q (w 0x4a0cec19d0025 0x15c3d842658cba 0x47e08f801284ef 0x4a13ec9490025) (w 0x3c54009427f982e 0x7060e080128503 0x4a0e1c1c30025 0x74c00941c98392)) (q (w 0x75e0eb801283a7 0x4a142cdab0025 0x285c00942878ce2 0x78e0f18012851f) (w 0x4a148cf310025 0x794009429b8b12 0x7f60fe801283cb 0x3aa00bc0170025)))) (q (q (q (w 0xf5400940eb80ae 0x1ee03d8012853b 0x4a0f7c1ef0025 0x34b400942a594ae) (w 0xab633c80128553 0x3d2157cedb0025 0x19fc00940f580ae 0xace34080128563)) (q (w 0x4a15bc2c30025 0x108c00941b5836a 0xafe1f38012857b 0x4a104c2090025) (w 0x11dc00942198432 0x42e08580128587 0x4a136c26d0025 0x88400942c78a66))) (q (q (w 0xb2e02b83e48443 0x4a169c5630025 0x3ccc00942d5983e 0xb8e661801285af) (w 0x4a172c45d0025 0x39a4009408d811a 0x31e063801285d3 0x4a111c2230025)) (q (w 0xfec00942eb8e06 0x8ae115801285db 0x4a177c9850025 0x265c009406f80de) (w 0xbf602b830e85eb 0x4a11cc2390025 0x15c025401389fa 0x15e02b808e8097)))))) (q (q (q (q (q (w 0x23e23d85a70509 0x904180ce0f04b1 0x1fc182c2d50607 0xc265778bc30302) (w 0x1a9463385a30d81 0x6540f785c712ae 0x1adc04b41ef81f6 0x2e0c05d430b8c72)) (q (w 0x10a421e802f0f12 0xa5c14c8629049a 0x51c4ab830b02d6 0x96409680af01ce) (w 0xb1c15b80010016 0x1042f886c903de 0x149205dc15d0342 0x7be17480d10a1e))) (q (q (w 0xaf412c8f0301ce 0x1b5c14bc15d0342 0x17c405d8001025a 0x17dc45b40bb8082) (w 0x191c16580e90a8e 0x2fc17e897313b6 0x6f43c3877d0f02 0x169c2eb85df16da)) (q (w 0xbc5d380bd0b3e 0x31ac23f842d087a 0x20c40008129025a 0x5ac42888c1115e) (w 0x51c44b82f10532 0x3405780fd01ce 0x96436182610016 0x163405d821b010e)))) (q (q (q (w 0x5740d080410be2 0x142c09686b4805f 0x3a60b582128177 0x20142ae810315a5) (w 0x22bc4448831118a 0x2ec44b88511182 0x17c4020815d005e 0x1a6c03f83ec81fb)) (q (w 0x13e42d183a31246 0x2afc4cd87fb0ab2 0x1314094812d1726 0x22244188001100a) (w 0x96442888c1115e 0x2ec44b80fd0436 0x17c40d0815d005e 0xe74005402f8082))) (q (q (w 0x13a207ec509014e 0xc2409487fb0abe 0x1954126889705c2 0x47c00b84f701f6) (w 0xc047ce84bb0482 0x844057802d0052 0x214445788310016 0x10402482c7056e)) (q (w 0x29747c64029805e 0x40e28480d10d1a 0x34c16786bd0445 0x142431c8103000a) (w 0x401780410be2 0x49c23d82688207 0x169c45e8431161a 0x1d9c3be80cb0182))))) (q (q (q (q (w 0x236c0ea8e4b0ee6 0x2bbc567870b0e1a 0x157407240c18252 0x20bc41b8e630256) (w 0x2b32065c833104e 0x11ec437834310e2 0x15741e9882905ce 0x4a40c088c5030e)) (q (w 0x163442880cb0182 0x30644b80010646 0x10541e98181030d 0x21d4472812905ce) (w 0x304426882d1166 0x30644b80010646 0x302065c07f01e5 0x10408186c90d86))) (q (q (w 0xb3a060c029005e 0x142407e86850bf2 0xd12072c3530c72 0x73c2fe825908d6) (w 0x66c5c7842d0352 0x2a9c002814d1366 0x61c35a8657012e 0x131408340f38a12)) (q (w 0x22bc44488310232 0x34c06882b50ff6 0x39404380f30302 0x2144053850b06a6) (w 0xbc02085f11182 0xda2053c0c10052 0x2fc0948bc30196 0x103c43c40c18e82)))) (q (q (q (w 0x1d4406083d305e2 0x11ec23440c18646 0x1dac3bc883b0a8e 0x30609481870182) (w 0x169c3b383af0b35 0x49c5b6870d09f2 0xc060818115de 0x440284c50252)) (q (w 0x230445788891062 0xa4053889710a2 0x2014c01d005e 0xa4017c0410332) (w 0xe7c01c82a48053 0x29e7a780e68073 0x20dc45e81551119 0x225c192897f0aba))) (q (q (w 0x1de405f82ba8183 0x221406d87d8817f 0x304426882d115a 0x1fc27c8897017e) (w 0x29c74b899b0176 0x2cc0e48d3f01d2 0x4b40d2804101a2 0xa40ae85f10002)) (q (w 0x11b413a87f6814f 0x19440e78f5f0182 0x175c3698151017e 0x1b1414f86bf085a) (w 0x168427c85070b4e 0x17c44b8157042a 0x1fc00582090376 0x51c14988c507a6)))))))) (q (q (q (q (q (q (q (w 0x397c0bb8a3703be 0x68c69f82591cc2 0x29c02080010166 0x1b2c00e8029018e) (w 0x3cfa014c02f0052 0x2bc387802d805a 0x3a9c0b387bc814f 0x225c30a81470252)) (q (w 0x22dc1748259070a 0x214401b88310032 0x68416382b71182 0x3a40e440bb918a) (w 0x390c46a808d032a 0x2ec457408d8d92 0x236020808d0052 0x8440d3814704b1))) (q (q (w 0x83416a81870016 0x2360208209011a 0x225c2ae81291ac1 0x222400c88b7098a) (w 0x23044288831118a 0x22bc00e808d0052 0xc0a046c0291c92 0x83416a800b015e)) (q (w 0x3060148e488177 0x2063c12d0001 0x6407f40cb825e 0x401b88511062) (w 0x60401480db918a 0x304361801d011a 0x2360148e490d8a 0xa60468029001d)))) (q (q (q (w 0xa92046c0a3023d 0x6840b08259072a 0xbec45740398072 0x83c17888931d0a) (w 0x21e429280d1064e 0x63414b8115017a 0xbb444b80490176 0xa402081170be2)) (q (w 0xbd40e086b88183 0x45401e40e7822a 0x83c17a8c050272 0x266c06884f90d5e) (w 0xc8c08b82ed112e 0x1bdc4388abe81e7 0x7941e982fb1d8e 0x3234462818b022a))) (q (q (w 0x214407980050382 0x406086c90d8a 0x225c02081171c9a 0x3ca07ec02905da) (w 0x310c46086d303c6 0x13e429f89730efa 0x22242ea8851100a 0x415b8e4d01fa)) (q (w 0x17c417688970b9a 0x3040148041022e 0x336402740c1915e 0x8040f3804f83f6) (w 0x30601481170182 0x1c2f8812d0cb5 0x28140e2802b031a 0x824058816f05da))))) (q (q (q (q (w 0xa402080c10163 0x3f607a849281e7 0x3441e982d90381 0x3fe191820f0446) (w 0x10444888b7b09b9 0xf743a8874112e6 0x1b7c3c3877d07be 0x41918a33029e)) (q (w 0x22dc2188037070a 0x1df440741038aba 0x16b42d884c71d46 0x1cd46668103124e) (w 0x3fc09f81ad102e 0x10c42ae80fd0ff6 0x222445b88c5070a 0x225c000803710a2))) (q (q (w 0x3cc060804105da 0x22bc01486c90d52 0x8c2060c0c11c92 0x7406040f385ca) (w 0xb1c00540c1805e 0x26c3fd40fd8092 0x4367832310f2 0x1d0408b818d022a)) (q (w 0x63c25f85df0f0e 0x167c2d380fd041e 0x3040c68851017a 0x78204dc029022e) (w 0x29464681930d86 0x88c17481c10456 0x402082c701a2 0xa408b80c105da)))) (q (q (q (w 0x23042af8b46814b 0x45440288890ff6 0x1abc10782f50d96 0x225c060809b014a) (w 0x22bc014811705da 0x2963618e488137 0x26e00e809b0182 0x57401c8a0d05e9)) (q (w 0x3f415482e281fb 0x26c01480c1001e 0xa636380e4801f 0x167a04dc1b71299) (w 0x26a060c5b70a0e 0xa40f784d5015e 0x30402480bb0be2 0xd8c055409b801e))) (q (q (w 0x2ae00780c10a12 0x7ca07ec15d03dd 0x16f45628c5904a6 0x1b54182805f0b42) (w 0x1b1c081c19705aa 0x17c407e820d0016 0x3f600780410446 0x624083ca790afd)) (q (w 0x3c36385f10182 0x3d5c491411f8082 0x20c4444880510a2 0x47c059825901d2) (w 0x140d0899b09f2 0x26c055889701fa 0xb9c43c40058082 0x1b5441888510252)))))) (q (q (q (q (q (w 0x65c0c3832307a6 0x2ac44b8005118a 0x3a002c00f0082 0x1b5400740ab8d8e) (w 0xb6016819e81fb 0x2722083c1a5020d 0x392208fc17b0486 0x2ea002c0050156)) (q (w 0xb438f40ab8412 0xa4c730402d8412 0x31c00240bb8532 0x7a457785208257) (w 0x21445048ace825f 0x60406581830646 0xa409580fd112e 0x3c00280410be2))) (q (q (w 0x140c080db1062 0x161429c85d4800b 0x306c105802503b6 0x357c14c816b0056) (w 0x2bc05382591e7e 0x196c00580b3034a 0x68436a8db905a6 0x2410080ab0136)) (q (w 0x1436382090be2 0xb2012c041001e 0x196c005812d015e 0x3f46dc80fb0292) (w 0x241048041004a 0x1222012c5f1000a 0xa60ae81071ad2 0x1dd43b38805095d)))) (q (q (q (w 0x35bc2f58559064a 0x122403f831d092e 0x61c08183050016 0xdbc27c847b0052) (w 0x16f417582850d8e 0x93c100800f0182 0x9407e8db90be2 0x962012c0050082)) (q (w 0xa60d082e901d2 0x9600780251e2d 0x3f46dc80fb1e2d 0x1b340078005004a) (w 0x45c0274005801e 0xc8c01e8492804b 0x446288050ff6 0x9411b823d01ce))) (q (q (w 0x26c2f8885106de 0xbb444b800f022e 0x12012c041000a 0xb601280410162) (w 0x185407f82630ff5 0x22244608851070a 0x23140008037116e 0x10400282ed112e)) (q (w 0x3c368802d004a 0x8dc66681ac807b 0x1fea027c005001e 0xe1430a826304ce) (w 0x22240d688c110a2 0x3c4628037116e 0xb401282ed112e 0x3c3688005007a))))) (q (q (q (q (w 0x1abc62d8000804b 0x140dc81f903f6 0x13c016c0250402 0xf46c98036807b) (w 0x940168117027e 0x1b340074005800a 0x2a002c02f000a 0x9607c800f81a6)) (q (w 0xc9a016c50f1335 0xf61f8844b006a 0x4a451e838500c1 0x20c4462803710a2) (w 0x13e44b8ec7115e 0x3c5c46a40619e2e 0x16744cd803d00c2 0x72401880690052))) (q (q (w 0x10406880b30346 0x140ae81a5021a 0x5c12c40298002 0x21445f687fa802f) (w 0x179c23a8c051062 0x16842dc811302ae 0x392436b80c10b96 0x1fc00080b30646)) (q (w 0x6a411a81a713ce 0x50c005830500be 0xb2410680051cc2 0xc60208029030e) (w 0x5ac3638019009d 0x17c6c881690422 0x5cc01a80270016 0x96406f8305041a)))) (q (q (q (w 0x10400080b30062 0x36447248029000a 0xd4013800b00be 0xc412c817301be) (w 0xc1400080b3041a 0xc600280290082 0xea201ec245042d 0xd410580271516)) (q (w 0x5e405d821102d6 0x6a412c816902e6 0x804004803d1b72 0x2cc0c383050062) (w 0x40148041041a 0x1df42664029800a 0x236c43f880b10ea 0xa2018cbc30916))) (q (q (w 0xb1c174403d83ee 0xa400280d500c3 0x21e4602826a8137 0x49c0ba818504ee) (w 0x52c217802b0042 0xc403f816d0c9a 0x3436286d10da6 0xd6c1268851102e)) (q (w 0x9641aa806f067e 0xf4c41881a10da2 0x92444b86d30312 0x9c0b240218286) (w 0x84462403182c6 0x141c17481070062 0x266c35a802d09f2 0x57401480050d8a))))))) (q (q (q (q (q (q (w 0x8601e81890136 0x1924325807709b1 0x50c0ec82490c3a 0x163c286850305d2) (w 0x68400280c906ba 0x314150402d82ba 0x141422d83ad0ca2 0x14342c78a790856)) (q (w 0x3d3c01880b505d2 0xb412c81630c3e 0x1436286d3038e 0xf40c481a10052) (w 0x22ba016c15d091a 0x21e442888c5029e 0x116c328406f8b5e 0x11342138aad00ef))) (q (q (w 0x187c7a781650062 0x1bc064825902d2 0xf4c010802d112e 0x1b1436886d30312) (w 0x26c0d08029000a 0x34401881c88043 0xb60ae8005034a 0x1b44016801d0041)) (q (w 0x1bda010c029007a 0x96c43c8851039a 0x23140d48e611b72 0xf4c12c8d3f0646) (w 0x80c0c382d5032e 0x1401486d30042 0x81c78088788043 0xa640b8f231062)))) (q (q (q (w 0x2b7a016c0c70041 0x231c4578531070a 0xf642888c510f2 0x5a037c64d0295) (w 0x5e0028245057e 0x814012c02501b5 0x840c08005005a 0x840c080248137)) (q (w 0x224c69a8690804b 0x9340bf8c051092 0x3b1c02785c70396 0x7c2027c6c70d82) (w 0x29e03f8c051092 0x1b5c053811f02f9 0x60c1918597009e 0xb241668cf90852))) (q (q (w 0xeac30984010c56 0xcc401a860f04b2 0xc7401180270036 0x397c7c6807f118a) (w 0x94003814300d2 0xb400b80210136 0x5f2027c0050082 0xd430783ab0802)) (q (w 0x9c00d820b0662 0x50c7c6831d0046 0xa40a4827d1cbe 0x14010804f0402) (w 0x5e0168041002e 0x397c7c6802700dd 0x6e00280070286 0x6c012827d0051))))) (q (q (q (q (w 0xbc010802d002e 0x2340518300802f 0x266c2ce80008037 0xfc03084491c92) (w 0x6840ae825903a2 0x1402080170d86 0x2e3c1ff84a48043 0x5e42cb869b1516)) (q (w 0x18dc0e8803f0c46 0x61c36181a904fe 0x254019805300be 0x65c06880a90d9a) (w 0x1882012c005060a 0x19c2a8842d0b3a 0x10b2014cb8f000a 0xa4302843f0bf6))) (q (q (w 0xa600283ff094a 0x2124374852b0dd5 0x2fc0be88311962 0x2bdc02284330d32) (w 0x13e42138851089a 0xc8c6c8821512aa 0xa40ab8e49112e 0x94c1688e6104b6)) (q (w 0x94126840518b2 0x25402f80530066 0x1b3436180d10152 0x65c10680170d9e) (w 0x84182807f030e 0x2cfa012c041000a 0x50c0138e61007e 0x840c38305004a)))) (q (q (q (w 0x31c010c005002e 0x60c13e8404804b 0x1b0c180805b01a2 0x1410280170d9e) (w 0xb60d481c28053 0xce5f087ad04f5 0x21245b6823900d5 0x180c34986951706)) (q (w 0x12fc4ee86051aca 0x2b1c15788310366 0x2c10880d300c6 0x93401980cb0322) (w 0x6c0148253005a 0x1b3c36686c3040a 0x6040028041002e 0x3e3200dc0250042))) (q (q (w 0x34412c805b02d2 0xa600284050306 0x21e42ef83e31329 0x2c15788af118e) (w 0xc1c1648ec70322 0xb600b86c305e2 0xa4016819d1c91 0x1b34361827d102e)) (q (w 0x9401080170d9e 0x232a014c0410036 0x236c4ed87470c8e 0x4bc418402d8e1a) (w 0x225c72480fb005a 0x3b1c309869719f2 0xbc4013831d0296 0x1c0a18e5f1f1a)))))) (q (q (q (q (q (w 0x604012801b0052 0x1b3c36686c30042 0x1b3400e8005002e 0x5c36582b7002e) (w 0x32941618cdc8037 0xe540398039050e 0x1400b8f9b054a 0xb0c21d40218036)) (q (w 0x311c110800b004e 0xe54039802100b6 0x6c7cd8017054a 0xac01a4017800a) (w 0x1abc03481ff02da 0x140d0825900c2 0x78c005401b802e 0x8a40208021841a))) (q (q (w 0xadc00b80050036 0x2c06382288037 0x1400d8121028a 0x694000401b802e) (w 0x1abc01581fe804b 0x9c0128222804f 0x10400d8259007e 0xadc0d08017000a)) (q (w 0x8a416a8020804b 0x10400b8005004a 0x8408b8e488043 0x6e00d86c3002e) (w 0x109c55680770025 0xc4502844d05d2 0x58c30f8f4f02ca 0xbb40d0825902d2)))) (q (q (q (w 0x5c00280410d8a 0x51410640138036 0x78c00982290016 0x4e0208005002e) (w 0x8640b86d10079 0x225c12a81c90192 0x1b2c369801305da 0x6c00b80410d8a)) (q (w 0x4c09f80208027 0x6c36286cb0da6 0x4e00b82ed112e 0x7b408582190015) (w 0x4c7cd8041047e 0x132002c005002e 0x22ea009c2b90e36 0x4c6f5401780fe))) (q (q (w 0x4e17c80c31efa 0x139200dc08104ad 0x277a010ca4b12de 0x8c05b4025922e) (w 0x7ea013c1fb03f2 0xc60d6802997fe 0x2c11980931755 0x9cc0fd40298052)) (q (w 0x872019c09303fe 0x37ac16e83d30546 0xa9a01ac7510dea 0x12cc44787e51a5e) (w 0xd0418987b48073 0x7e40fd80230142 0x22d2011c20105de 0x2640fd40398072))))) (q (q (q (q (w 0x894429403d8476 0x292c474870b05f2 0x380a01fc0050122 0x1b144454045879e) (w 0x2441e78f90809b 0x1443c88511112 0x13e01788310ff6 0x142c32b8323074d)) (q (w 0x1c0eb4053822e 0x1ed409f803304a2 0x1e02080050816 0x19aa02dc5a70521) (w 0x325c45688b311c2 0x1860208005109a 0x2f1c2d98bb11d0d 0x1804553842d0b4e))) (q (q (w 0x14242e58105012e 0x240208005022e 0x247558e8680c7 0x19c62a87fa80cf) (w 0x1b0c460800500c6 0x22240278879115e 0x8740e781fa80c7 0x2a9c032805f0336)) (q (w 0x14242e580970d6a 0x13043618019022e 0x18e020804f00c6 0x1fec2af8c5506f5) (w 0x1c46088af1112 0x225c0028879009e 0xa4400c406380c6 0x10943ae843708f6)))) (q (q (q (w 0x169c24a851f08be 0x3a1c5758c430de2 0x1d8c17c853d098a 0x276c3a789410e8e) (w 0x19600484810e9a 0x2134021c0430089 0x1400480410fee 0x1fc4021884680cf)) (q (w 0x13c2fa806700ca 0x18c602800510f2 0x10e02088c10012 0x2144029825f00c9) (w 0x17c40308019052a 0x1d1c3a589630086 0x10400488c10902 0x30140028879009e))) (q (q (w 0x474022404380c6 0x1863fb884d00a7 0xdec3f88053108d 0x1c44988c100c2) (w 0x18c6028043112e 0x10e43c804f000a 0xf4c10e40538d96 0x376408a8a2f0c82)) (q (w 0x400c82270646 0x1ad2030c0090082 0x18e08b821d0c82 0x3014032c06110a1) (w 0x1a6027887900a6 0x18e40318a7b051d 0x415b80190ede 0x10403485f100c7))))))))) (q (q (q (q (q (q (q (w 0xd92034c053009e 0x8b401c406b9e9a 0x11c23d829b103a 0x47473a882907a6) (w 0x23143fd832300da 0x14449801f115e 0x21e444b86c5022e 0x1a400380530086)) (q (w 0x10c78e8851009e 0x8ec01e8be6800f 0x1fec1918a5e8073 0x39d201ec01f1182) (w 0x1a021c7fb138a 0x35c04b40538d8e 0xc8c00f40698082 0x94443c80530086))) (q (q (w 0x45c01c803b112e 0x1c002804f03fa 0x454022403990a2 0x1fec42888c10cae) (w 0x94443c80410072 0x13c08b800503fa 0x214201cc0070da2 0x1400c8897007a)) (q (w 0x364a021c03910f2 0x80443c804f05ae 0x1b4401c8e490086 0x62003c02f000e) (w 0xe6412887501de 0x12ec132868d0015 0x12fc2d38a930236 0x1d3c4a085e10bba)))) (q (q (q (w 0x1a7401c848100ce 0x156422280051182 0x129c03d8c0500e2 0x1b1c01cc041000e) (w 0x1ef434840438d86 0x46402b86150ace 0x211443a887710fa 0x301400288250fde)) (q (w 0x10400384a700f6 0x162c08a8364809f 0xc8c428850912c6 0x120400080190e8e) (w 0x1ec6028005009e 0x13e0208007094e 0x14242dd80e11c09 0x1b0c02780011e2e))) (q (q (w 0x230402185f10be6 0x10400384a700f6 0xaac06880008087 0x146fc80ef0fb2) (w 0x142456181150092 0x1b14021404f8082 0x13e407d86a48087 0x3d40238cb11016)) (q (w 0x21d443e832b10e6 0x1ec41287ef108a 0x11ba023c6a9094e 0x12ec2d385bf0902) (w 0x1fc2cf89410e8e 0x11240c0873f12c6 0x167420d83651562 0x10400f832301a2))))) (q (q (q (q (w 0x2152029c049000a 0x1fac429884d0696 0x245a02bc041000a 0x181c48d84bb0c4a) (w 0x14c0688449190a 0x14e020801f0092 0x224c023803d00ad 0x1b0c0028849112e)) (q (w 0x1c253807b0086 0x10e36286c70082 0x10e02186c71425 0x21fc08c81b103d5) (w 0x1fbc422887510e6 0xe4c2d54047904a 0xb6c3fb87f500af 0x43c0af800501ee))) (q (q (w 0x9ec03f80410172 0x215a033c0710ab2 0x19c425884d00ae 0x57c253807b000a) (w 0x1fc02080b9021e 0x15e038855904f6 0x351c4168b271625 0xbe402b87e91042)) (q (w 0x43c03f8559008e 0x2e413d80711182 0x129c03d800502be 0x11e0218041000e) (w 0x1402bc0451181 0x1b642880678ff6 0x21e402084a700f6 0x129c03d80471092)))) (q (q (q (w 0x11e3658041000e 0x11fc25b88d10b51 0x3445c784470d1a 0x14240da850b1a6e) (w 0x12402084a700f6 0x2124036887880df 0x129c03d85f100de 0x1b2c0238041000e)) (q (w 0x11c0218e48808f 0x3c40278038808f 0x129c03d8047180a 0xe643c8041000e) (w 0x1b4425f8a3d18e1 0x3e44742807f13be 0xc8c068874b0efe 0x23143fd801f044a))) (q (q (w 0x129c03d800500ce 0x225c42488510082 0x11c60280490072 0x10400384a700f6) (w 0x20c40218e4910f2 0x17c40728e488073 0x1ec02380390086 0x10e0208007094e)) (q (w 0x23b43b9856101d5 0x1c2c12e8ddb05e6 0x2f0c65e80cd11d2 0x250408884ba809f) (w 0x1b4439f842f115e 0xc8c03f8b0900d6 0x1fec00f804f0ac2 0x1ec0028067118a)))))) (q (q (q (q (q (w 0x21244288041094e 0x21e46028043112e 0x129c03d80470072 0x91c4188041000e) (w 0x47402b401f9062 0x21e401cc7fb000a 0x21440a088970d96 0x1c253807b003e)) (q (w 0xe444b40438082 0x301443c86c500c2 0x1ec00f88510086 0xe60208007094e) (w 0x104253807b00c9 0x2304325860e808f 0x1146508449149a 0x45c024811d0016))) (q (q (w 0x1472487fb058e 0x21e401c8047112e 0x7c0218c0510a2 0x10400384a700f6) (w 0x1fec70188c08073 0xc8c08a804390a2 0x1240eb81d313da 0x14253807b022e)) (q (w 0x7c43c80410d96 0x1163618e49000e 0x45c02482c103ad 0x11e02080050032) (w 0x14023803d112d 0x1b1443c8007003e 0x129c03d8850807b 0xf6003803d0082)))) (q (q (q (w 0x9bc3ca86d118d9 0x2f40158043051e 0x2b44f6811d03f6 0x39419180d1112e) (w 0x1fec00081170092 0x11400f80051c92 0x10400384a700f6 0xe42f8803d10f2)) (q (w 0x1c253807b10a2 0xe6125802b8082 0x3924163811704a1 0xac01c84a700f6) (w 0x1e003801f0082 0x1b5400340038006 0x240c6a840038006 0x300c447400790de))) (q (q (w 0x1c6dd82f9101a 0x1e1c3568074800f 0x7e35985dd013e 0x2bba015c2b90519) (w 0x236c4b180398096 0xf60948041000a 0x10e2da89451355 0xe200fc55d003d)) (q (w 0x1ca439686ef0de6 0xe60948041000a 0x1166ed8df31119 0x2444b18dcd06cd) (w 0xe1424088e90e8e 0x376a022c2f9008a 0xe440024047870a 0x142446088890097))))) (q (q (q (q (w 0x13e001804100f2 0x18bc016837f0055 0x13145258cbd1262 0x1c444855b0122) (w 0xbe400083230252 0xa2c06c40079182 0x231c40b89c50086 0xb63d386428057)) (q (w 0x342021ca2d0821 0x230400380490056 0x17d402086870002 0x13c44b86c3000a) (w 0x38a003c6cb115e 0xae0488d51011e 0x1441f086b10059 0x1f72016c2f91262))) (q (q (w 0xb403f8085019e 0xdfc01588890202 0x230419182f90086 0x1a1c00180410002) (w 0x37445780050bea 0x1b2c003804101f6 0x85424c85d6800f 0xad4284800b09f6)) (q (w 0xb1c02080870006 0xe43a380128057 0x4a44e98013807a 0x23c41bf802b112e) (w 0x2304191825f05f2 0x142f88001116e 0x2222015c0070d86 0x10bc23d8015135a)))) (q (q (q (w 0x14242fe85cb154e 0x21c00280030af2 0x4a00ac0410be2 0xbe447889d306fe) (w 0x22dc460832304be 0x5444b80050002 0x10401580fb01ba 0x214443c86cb000e)) (q (w 0x21ba003c831014a 0x14245ba804b0092 0x4e0018041044e 0x13a4269809d0fa5) (w 0x560948aef15a2 0x1d7c3be84351e85 0x114c2d38da91466 0x1a94627859f1016))) (q (q (w 0x92015c1810aba 0x2d84642860704e2 0x255c01586290b3a 0x3422480150302) (w 0x36ec43780490016 0x4c44b81290aba 0x1042fa8001058e 0x21d443d887d000a)) (q (w 0x3440248e4a801b 0x45409d804b0086 0x2304113850905f2 0xc8c0018041000a) (w 0xbe450480428027 0x5609480010646 0x5444581d5007d 0x14a00ac129000a))))))) (q (q (q (q (q (q (w 0x225c09480151412 0x225a00ac0010026 0x10c08a8129044e 0x5445888e505f2) (w 0x10400280010646 0x4a4021400d801a 0xe1417c88970646 0x231446080190002)) (q (w 0x1c0068037002b 0x22ba006c851000a 0x4e43c80010026 0xe1419182f90085) (w 0x9646280011182 0x21e400988970252 0x344288e49000a 0x4246c8400d800e))) (q (q (w 0x96c3078609085e 0x1c34377876706d2 0x4e1918a4b0e16 0x4a006c6c50019) (w 0x2c44480d30c02 0x89c08a813b01de 0x40208003000a 0x27dc51e4013858e)) (q (w 0x2443bf842f1112 0x32f4112806b00fe 0x225c094855d1412 0x445783230026) (w 0x21440038005118a 0x292a006c00d1c92 0x12c091401392f2 0x2a015c0410a12)))) (q (q (q (w 0x21bc0248b7514ce 0x142400188750056 0x3734478402b8082 0xb6002804b1c96) (w 0x24400980471561 0x22cc47283768027 0x1b14460802d11c2 0xc8c31c866d0a12)) (q (w 0x1040da850b0056 0x3400280070be2 0x12402a80d08057 0x104284850b0056) (w 0xae00685f10006 0x419180130099 0x4e0948005008a 0x250465884431641))) (q (q (w 0x1cfc0c082f90eee 0x15745848acf0086 0x4a400288c5070a 0xb636280010646) (w 0x23c4314807d1161 0x60419180d112ae 0x37e44b680010fb2 0x1240168c9711ca)) (q (w 0x225c09488790026 0x3402080050056 0x5a009c851000e 0x32f444787e5085e) (w 0x8400f8df900d6 0x2824012855d0646 0x231400088af116e 0x214400288790252))))) (q (q (q (q (w 0x10400980e5112e 0x36003800d0be2 0x21e400286c50029 0x3924428800d000e) (w 0x11540df4007801a 0x1ecc51e8ea70d1e 0x258c17c82f30efe 0x10c517822500d6)) (q (w 0x15742fa800506ca 0xbc0038830801b 0x4e36380079a62 0x10403481f5001d) (w 0x3e72482c70006 0x225c09486d10049 0x1c00286cd001e 0x3e009887910a2))) (q (q (w 0x105a009c6cd000d 0x97c0098a0911e2 0x214443c800f116e 0x41918007000a) (w 0xb140ad400f9062 0xf4c0ee818700b2 0x21e4112874b1cce 0xa140028a091182)) (q (w 0x80442885bd01f6 0x1c0078db90da2 0x214409480131c92 0x1c00786c7049e) (w 0x16a003c02f1062 0x1e1c10f85df08f6 0x3e17c80350ed6 0x27b2009c4d30112)))) (q (q (q (w 0x12400580158266 0x867248117002f 0x392445780130fb9 0x4c11980ec8027) (w 0x392446080211112 0xc00288790d86 0xae36582c7000e 0x364431281530c19)) (q (w 0x17c31d8779053a 0x964068803504b6 0x69c099807f134a 0xa6c0fc81fb07a6) (w 0xbe408b80410006 0x4dc092402d800a 0x22ba017c0030082 0x454021400f801e))) (q (q (w 0x22417a87cf0ca6 0x4191800f00fe 0x250c728400f85f2 0x1f544468847147a) (w 0x8cc763800f110a 0x40018005005a 0x225c0158879056e 0x1042016c007005e)) (q (w 0x8cc52387df0022 0x2324006811503f2 0x75445888191116 0x1400d802d10a6) (w 0x4191800302b2 0x225c08b802b10f2 0x45c00b8007005e 0x5e16380070006)))))) (q (q (q (q (q (w 0x28f425f83971771 0x4543a788891282 0xbe4021848106f6 0x230444b83850aba) (w 0x22bc00c8851118a 0x419182c7000a 0x28242ae837a8033 0x230401088c51112)) (q (w 0x5c44b88af10a2 0x1443c8019005e 0xac16380070006 0xbdc0088e50802f) (w 0x7e440e82330fba 0x7c00681150106 0x282408b802f112e 0x21e401088c51112))) (q (q (w 0x1b1445788511c92 0x41638323002e 0xc0ac80050056 0x540eb400d800e) (w 0x6b40fc40118092 0x6ac39a8030802b 0x661778bea802f 0x5200dc1ad0051)) (q (w 0x6a00ac2330e6a 0x6e00187350502 0x10400281170021 0xcc0eb40118006) (w 0x6e004801a8043 0x8040118bb701e5 0x3600e800c8047 0x7639a80f30051)))) (q (q (q (w 0x1c0018233002d 0x22346e68a9e802f 0x3c1e288c48053 0x225c14488510052) (w 0x21e400080630646 0x17c400380411d8e 0x1b0c00b8a47001a 0xc8c54f400f800a)) (q (w 0x4462828310a2 0x291c0078011006e 0x1400386c3002e 0x3e7248001801a) (w 0x21e444480131181 0x400b800f0022 0x72000c007000a 0x410081ab0012))) (q (q (w 0x4f2004c0070006 0x35f47638769027e 0x240458a470682 0x80412788510046) (w 0x1c00180050002 0x4dc0104001801a 0x1040028015035a 0x2600380030e6a)) (q (w 0x2007c6cb0001 0x7c44b40018d8a 0x18c4288a09118e 0x17c446288af10f2) (w 0x1c020800f0002 0x44724400f801a 0x6003800f0002 0xa7416f822f11bd))))) (q (q (q (w 0xbfc39e84f90e56 0x1740cb832306d2 0x10c408a807f00be 0x35f40fc802703f6) (w 0x8c09f82d704be 0xd04100824f10a2 0x3400480010116 0x60038003000a)) (q (w 0x1b3400040098d8e 0x4540128850801b 0x8dc002811703f2 0x1c0008879001a) (w 0x1b440048e490006 0xec098400d8002 0x3400d8e49000a 0x1c00088790012))) (q (q (w 0x40d782370032 0x9b2000c0070006 0x2fbc0b88b4f0be2 0x2c15882b304f2) (w 0xdd40908117028a 0x66409a81ed055a 0xc02080070002 0x21a)) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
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
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h53 h59 h61 h95 h117 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2573637 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3938,(R u1 Z9 1),(R u1 Z9 1)⟩,Z777,Z1547,Z2623⟩,⟨⟨Z302,Z4103,Z302,Z302⟩,Z970,Z1882,(R Z3012 u114 114)⟩,⟨Z455,Z1200,Z2091,Z3437⟩,⟨Z618,Z1399,Z2269,Z3761⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3964,(R u65 Z118 65),(R u65 Z118 65)⟩,Z793,(R u34 Z1720 34),Z2681⟩,⟨⟨Z335,Z4127,Z335,Z335⟩,Z1021,(R u98 Z1943 98),(R u63 (R u61 Z3128 61) 63)⟩,⟨Z525,Z1234,(R u34 Z2131 34),Z3500⟩,⟨Z654,Z1432,(R (R Z2326 u111 111) u125 125),Z3829⟩⟩,⟨⟨⟨Z186,Z4030,Z186,Z186⟩,Z815,Z1781,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z378,(R (R Z4158 u53 53) u117 117),Z378,Z378⟩,(R u82 Z1103 82),Z2013,(R Z3228 u125 125)⟩,⟨Z551,(R u18 Z1290 18),(R Z2192 u47 47),Z3579⟩,⟨Z690,Z1478,Z2362,Z3868⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4056,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z938 u17 17),(R u34 Z1814 34),Z2948⟩,⟨(R u1 Z417 1),(R (R Z1155 u31 31) u55 55),Z2046,Z3321⟩,⟨Z594,Z1341,Z2233,Z3670⟩,⟨Z723,Z1515,(R (R Z2460 u47 47) u64 64),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3945,(R u65 Z28 65),(R u65 Z28 65)⟩,Z781,Z1617,(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z310,(R (R Z4109 u53 53) u117 117),Z310,Z310⟩,(R u18 Z981 18),(R (R Z1901 u97 97) u117 117),Z3091⟩,⟨Z486,Z1212,Z2102,Z3460⟩,⟨Z622,Z1406,Z2274,Z3765⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3970,(R u65 Z128 65),(R u65 Z128 65)⟩,Z797,(R u98 Z1736 98),(R Z2695 u114 114)⟩,⟨⟨Z342,Z4131,Z342,Z342⟩,Z1051,(R (R Z1979 u47 47) u55 55),Z3177⟩,⟨Z531,Z1265,(R u98 Z2148 98),Z3539⟩,⟨Z659,Z1440,Z2330,Z3842⟩⟩,⟨⟨⟨Z194,Z4039,Z194,Z194⟩,Z820,Z1791,(R u128 Z2896 128)⟩,⟨⟨Z395,Z4163,Z395,Z395⟩,(R u82 Z1113 82),Z2021,(R u128 (R u127 Z3294 127) 128)⟩,⟨Z557,(R u18 Z1306 18),Z2198,Z3615⟩,⟨Z703,(R (R Z1495 u95 95) u125 125),Z2368,Z3896⟩⟩,⟨⟨⟨Z247,Z4062,Z247,Z247⟩,Z949,(R u98 Z1828 98),(R (R Z2961 u123 123) u125 125)⟩,⟨(R u1 Z424 1),(R (R Z1177 u95 95) u119 119),Z2053,Z3326⟩,⟨Z605,(R (R Z1367 u31 31) u59 59),Z2250,Z3686⟩,⟨(R (R Z748 u31 31) u47 47),Z1528,(R u128 Z2481 128),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3951,(R u1 Z91 1),(R u1 Z91 1)⟩,Z785,(R (R Z1631 u31 31) u64 64),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z320,Z4114,Z320,Z320⟩,(R u82 Z998 82),(R u34 Z1916 34),(R (R Z3096 u59 59) u64 64)⟩,⟨(R Z509 u66 66),Z1216,(R Z2112 u97 97),Z3467⟩,⟨Z645,Z1421,(R u61 Z2286 61),Z3789⟩⟩,⟨⟨⟨Z141,(R (R Z3976 u53 53) u117 117),Z141,Z141⟩,Z807,Z1763,Z2794⟩,⟨⟨Z346,Z4137,Z346,Z346⟩,(R (R Z1072 u81 81) u117 117),Z1991,(R u61 Z3186 61)⟩,⟨Z542,Z1274,(R u98 Z2157 98),Z3553⟩,⟨Z665,Z1446,Z2342,Z3854⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4045 u53 53) u117 117),(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1796 u97 97),(R Z2908 u119 119)⟩,⟨Z401,(R u82 Z1120 82),Z2029,(R u128 (R u127 Z3298 127) 128)⟩,⟨Z561,(R u82 Z1322 82),(R (R Z2217 u111 111) u123 123),Z3619⟩,⟨Z714,(R (R Z1499 u95 95) u125 125),Z2375,Z3902⟩⟩,⟨⟨⟨Z282,Z4068,Z282,Z282⟩,Z953,(R u98 Z1838 98),Z2969⟩,⟨(R u65 Z440 65),Z1182,Z2060,Z3335⟩,⟨Z610,(R Z1388 u95 95),Z2255,Z3716⟩,⟨Z752,Z1533,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3957,(R u1 Z102 1),(R u1 Z102 1)⟩,Z789,(R u128 Z1650 128),(R Z2670 u50 50)⟩,⟨⟨Z331,Z4121,Z331,Z331⟩,(R u82 Z1008 82),(R u98 Z1936 98),(R u128 Z3115 128)⟩,⟨Z518,Z1230,Z2117,Z3493⟩,⟨Z650,Z1426,Z2320,Z3813⟩⟩,⟨⟨⟨Z175,Z3980,Z175,Z175⟩,Z811,Z1777,(R (R Z2802 u114 114) u117 117)⟩,⟨⟨Z350,Z4154,Z350,Z350⟩,(R u18 Z1081 18),(R (R Z2008 u111 111) u119 119),(R u128 Z3216 128)⟩,⟨Z546,(R Z1285 u81 81),(R u98 Z2163 98),Z3572⟩,⟨Z669,(R u61 Z1457 61),Z2357,Z3862⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4050,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1803 34),(R u61 Z2919 61)⟩,⟨Z405,Z1135,Z2041,Z3317⟩,⟨Z565,(R u82 Z1329 82),Z2223,Z3639⟩,⟨Z719,Z1503,Z2435,Z3909⟩⟩,⟨⟨⟨(R Z295 u66 66),(R (R Z4074 u53 53) u117 117),(R Z295 u66 66),(R Z295 u66 66)⟩,Z963,Z1850,Z2994⟩,⟨(R u65 Z447 65),Z1191,Z2064,Z3359⟩,⟨Z614,(R (R Z1392 u95 95) u123 123),Z2259,Z3724⟩,⟨(R (R Z773 u95 95) u111 111),Z1538,(R (R Z2615 u55 55) u59 59),Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3939,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z778,Z1548,Z2624⟩,⟨⟨Z305,Z4104,Z305,Z305⟩,(R u18 Z971 18),Z1887,(R Z3015 u114 114)⟩,⟨Z471,Z1202,Z2093,Z3439⟩,⟨Z619,Z1400,Z2270,Z3762⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3965,(R u65 Z125 65),(R u65 Z125 65)⟩,Z794,(R u34 Z1723 34),Z2682⟩,⟨⟨Z336,(R (R Z4128 u53 53) u117 117),Z336,Z336⟩,Z1023,(R u98 Z1948 98),(R u63 (R u61 Z3136 61) 63)⟩,⟨Z528,Z1235,(R u34 Z2134 34),Z3505⟩,⟨Z656,Z1436,(R Z2327 u125 125),Z3830⟩⟩,⟨⟨⟨Z187,Z4034,Z187,Z187⟩,Z816,Z1782,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z385,(R (R Z4159 u53 53) u117 117),Z385,Z385⟩,(R u82 Z1107 82),Z2016,(R u128 (R u127 Z3291 127) 128)⟩,⟨Z554,(R u18 Z1293 18),(R (R Z2193 u47 47) u59 59),Z3602⟩,⟨Z692,Z1479,Z2363,Z3875⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4059,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z940 u17 17),(R u34 Z1815 34),Z2958⟩,⟨(R u1 Z420 1),Z1156,Z2047,Z3323⟩,⟨Z595,(R (R Z1363 u31 31) u59 59),Z2235,Z3680⟩,⟨Z724,Z1516,(R u128 Z2473 128),Z3916⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3946,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z782,(R (R Z1628 u31 31) u64 64),(R Z2643 u119 119)⟩,⟨⟨Z314,Z4110,Z314,Z314⟩,(R u18 Z983 18),(R (R Z1903 u97 97) u117 117),(R (R Z3092 u59 59) u64 64)⟩,⟨Z488,Z1213,Z2103,Z3463⟩,⟨Z630,Z1407,Z2275,Z3774⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3971,(R u65 Z129 65),(R u65 Z129 65)⟩,Z804,(R u98 Z1739 98),(R Z2699 u114 114)⟩,⟨⟨Z343,Z4132,Z343,Z343⟩,Z1052,(R (R Z1982 u47 47) u55 55),(R u61 Z3183 61)⟩,⟨Z532,Z1267,(R u98 Z2151 98),Z3540⟩,⟨Z660,Z1442,Z2332,Z3847⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4040,(R u1 Z205 1),(R u1 Z205 1)⟩,Z826,Z1792,(R u128 Z2902 128)⟩,⟨⟨Z398,Z4164,Z398,Z398⟩,(R u82 Z1114 82),Z2025,(R u128 (R u127 Z3295 127) 128)⟩,⟨Z558,(R u18 Z1308 18),Z2200,Z3616⟩,⟨Z704,(R (R Z1496 u95 95) u125 125),Z2370,Z3897⟩⟩,⟨⟨⟨Z255,Z4063,Z255,Z255⟩,Z950,(R u98 Z1829 98),(R (R Z2964 u123 123) u125 125)⟩,⟨(R u1 Z426 1),(R (R Z1179 u95 95) u119 119),Z2054,Z3327⟩,⟨Z606,Z1370,Z2252,Z3688⟩,⟨(R (R Z749 u31 31) u47 47),Z1529,(R Z2483 u111 111),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3952,(R u1 Z99 1),(R u1 Z99 1)⟩,Z786,(R u128 Z1645 128),Z2647⟩,⟨⟨Z328,Z4115,Z328,Z328⟩,(R u82 Z999 82),(R u34 Z1917 34),(R u128 Z3109 128)⟩,⟨(R Z510 u66 66),Z1218,(R Z2114 u97 97),Z3488⟩,⟨Z646,Z1423,(R u61 Z2295 61),Z3794⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3977,(R Z165 u2 2),(R Z165 u2 2)⟩,Z808,(R Z1768 u33 33),Z2799⟩,⟨⟨Z347,Z4139,Z347,Z347⟩,(R (R Z1074 u81 81) u117 117),Z1997,(R u61 Z3187 61)⟩,⟨Z543,Z1277,(R u98 Z2158 98),Z3559⟩,⟨Z666,Z1447,Z2344,Z3858⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4046,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z906 82),Z1799,Z2912⟩,⟨Z402,(R u82 Z1121 82),Z2031,(R u128 (R u127 Z3299 127) 128)⟩,⟨Z562,(R u82 Z1323 82),(R (R Z2219 u111 111) u123 123),Z3620⟩,⟨Z715,Z1500,Z2376,Z3903⟩⟩,⟨⟨⟨Z287,Z4069,Z287,Z287⟩,Z960,(R u98 Z1839 98),Z2981⟩,⟨(R u65 Z441 65),Z1184,Z2061,Z3337⟩,⟨Z611,(R (R Z1389 u95 95) u123 123),Z2256,Z3719⟩,⟨Z761,Z1534,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3959,(R u65 Z115 65),(R u65 Z115 65)⟩,Z790,(R u128 Z1651 128),(R Z2671 u50 50)⟩,⟨⟨Z332,Z4122,Z332,Z332⟩,(R u82 Z1009 82),(R u98 Z1937 98),(R Z3121 u123 123)⟩,⟨Z519,Z1231,(R u34 Z2122 34),Z3495⟩,⟨Z651,Z1427,(R (R Z2323 u111 111) u125 125),Z3823⟩⟩,⟨⟨⟨Z176,Z4019,Z176,Z176⟩,Z812,Z1778,(R (R Z2804 u114 114) u117 117)⟩,⟨⟨Z351,Z4155,Z351,Z351⟩,(R u18 Z1087 18),(R (R Z2009 u111 111) u119 119),(R u128 Z3219 128)⟩,⟨Z547,(R Z1286 u81 81),Z2166,Z3575⟩,⟨Z670,(R u61 Z1465 61),Z2358,Z3863⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4053,(R u65 Z231 65),(R u65 Z231 65)⟩,Z917,(R u34 Z1810 34),(R u61 Z2931 61)⟩,⟨Z406,(R (R Z1151 u31 31) u55 55),Z2042,Z3318⟩,⟨Z588,(R u82 Z1331 82),Z2228,Z3641⟩,⟨Z720,Z1504,(R (R Z2456 u47 47) u64 64),Z3912⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4075,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z964 u81 81),Z1852,Z2995⟩,⟨(R u65 Z449 65),Z1192,Z2065,Z3395⟩,⟨Z615,(R (R Z1393 u95 95) u123 123),Z2262,Z3756⟩,⟨(R (R Z774 u95 95) u111 111),Z1540,(R (R Z2616 u55 55) u59 59),(R (R Z3935 u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3940,(R u65 Z24 65),(R u65 Z24 65)⟩,Z779,Z1552,Z2636⟩,⟨⟨Z308,Z4105,Z308,Z308⟩,(R u18 Z972 18),Z1893,(R Z3017 u114 114)⟩,⟨Z472,Z1210,Z2094,Z3445⟩,⟨Z620,Z1401,Z2271,Z3763⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3966,(R u65 Z126 65),(R u65 Z126 65)⟩,Z795,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2683⟩,⟨⟨Z340,Z4129,Z340,Z340⟩,Z1025,Z1955,(R u63 (R u61 Z3137 61) 63)⟩,⟨Z529,(R Z1260 u17 17),(R u34 Z2137 34),Z3517⟩,⟨Z657,Z1437,(R (R Z2328 u111 111) u125 125),Z3831⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4035,(R Z190 u66 66),(R Z190 u66 66)⟩,Z817,Z1789,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z386,(R (R Z4160 u53 53) u117 117),Z386,Z386⟩,(R u82 Z1108 82),Z2019,(R u128 (R u127 Z3292 127) 128)⟩,⟨Z555,(R u18 Z1297 18),(R (R Z2195 u47 47) u59 59),Z3613⟩,⟨Z698,Z1481,Z2364,Z3881⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4060 u53 53) u117 117),(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z941 u17 17),(R u98 Z1826 98),(R (R Z2959 u123 123) u125 125)⟩,⟨(R u1 Z421 1),Z1167,Z2051,Z3324⟩,⟨Z598,(R (R Z1364 u31 31) u59 59),Z2240,Z3683⟩,⟨Z735,Z1525,(R u128 Z2475 128),Z3917⟩⟩⟩,⟨⟨⟨⟨Z88,Z3949,Z88,Z88⟩,Z783,(R (R Z1629 u31 31) u64 64),(R Z2644 u123 123)⟩,⟨⟨Z315,Z4112,Z315,Z315⟩,(R u18 Z985 18),(R (R Z1904 u97 97) u117 117),(R (R Z3093 u59 59) u64 64)⟩,⟨Z497,Z1214,Z2106,Z3464⟩,⟨Z632,Z1412,Z2276,Z3784⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3972,(R u65 Z130 65),(R u65 Z130 65)⟩,Z805,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2753⟩,⟨⟨Z344,Z4135,Z344,Z344⟩,Z1057,(R (R Z1983 u47 47) u55 55),(R u61 Z3184 61)⟩,⟨Z539,Z1268,(R u98 Z2152 98),Z3542⟩,⟨Z663,Z1443,Z2333,Z3848⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4041,(R u1 Z206 1),(R u1 Z206 1)⟩,Z827,(R Z1794 u97 97),(R u128 Z2903 128)⟩,⟨⟨Z399,Z4166,Z399,Z399⟩,(R u82 Z1115 82),Z2026,(R u128 (R u127 Z3296 127) 128)⟩,⟨Z559,(R u82 Z1316 82),Z2205,Z3617⟩,⟨Z706,(R (R Z1497 u95 95) u125 125),Z2371,Z3900⟩⟩,⟨⟨⟨Z275,Z4064,Z275,Z275⟩,Z951,(R u98 Z1836 98),Z2965⟩,⟨(R u65 Z434 65),(R (R Z1180 u95 95) u119 119),Z2055,Z3328⟩,⟨Z607,Z1375,Z2253,Z3703⟩,⟨(R (R Z750 u31 31) u47 47),Z1530,Z2488,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3955,(R u1 Z100 1),(R u1 Z100 1)⟩,Z787,(R u128 Z1647 128),Z2652⟩,⟨⟨Z329,Z4118,Z329,Z329⟩,(R u82 Z1000 82),(R u34 Z1922 34),(R u128 Z3110 128)⟩,⟨Z512,Z1222,(R Z2115 u97 97),Z3489⟩,⟨Z647,Z1424,Z2307,Z3800⟩⟩,⟨⟨⟨Z172,Z3978,Z172,Z172⟩,Z809,(R Z1769 u33 33),(R (R Z2800 u114 114) u117 117)⟩,⟨⟨Z348,Z4140,Z348,Z348⟩,(R (R Z1075 u81 81) u117 117),(R (R Z2005 u111 111) u119 119),(R u128 Z3214 128)⟩,⟨Z544,Z1280,(R u98 Z2160 98),Z3560⟩,⟨Z667,(R u61 Z1454 61),Z2345,Z3860⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4048,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z907 82),(R u34 Z1800 34),(R u61 Z2917 61)⟩,⟨Z403,Z1126,Z2039,(R u128 (R u127 Z3300 127) 128)⟩,⟨Z563,(R u82 Z1325 82),(R (R Z2221 u111 111) u123 123),Z3632⟩,⟨Z716,Z1501,Z2377,Z3906⟩⟩,⟨⟨⟨Z288,Z4070,Z288,Z288⟩,Z961,(R u98 Z1840 98),(R Z2990 u50 50)⟩,⟨(R u65 Z443 65),Z1187,Z2062,Z3339⟩,⟨Z612,(R (R Z1390 u95 95) u123 123),Z2257,Z3721⟩,⟨(R Z771 u95 95),Z1535,Z2594,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3960,(R u65 Z116 65),(R u65 Z116 65)⟩,Z791,(R u128 Z1652 128),Z2679⟩,⟨⟨Z333,Z4123,Z333,Z333⟩,(R u82 Z1010 82),(R u98 Z1938 98),(R u63 (R u61 Z3125 61) 63)⟩,⟨Z522,Z1232,(R u34 Z2125 34),Z3496⟩,⟨Z652,Z1428,(R Z2324 u111 111),Z3826⟩⟩,⟨⟨⟨Z184,Z4024,Z184,Z184⟩,Z813,Z1779,Z2859⟩,⟨⟨Z352,Z4156,Z352,Z352⟩,(R u18 Z1089 18),(R (R Z2010 u111 111) u119 119),Z3222⟩,⟨Z548,(R Z1287 u81 81),Z2170,Z3577⟩,⟨Z671,(R u61 Z1466 61),Z2359,Z3864⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4054,(R u65 Z232 65),(R u65 Z232 65)⟩,Z922,(R u34 Z1811 34),Z2946⟩,⟨(R u1 Z411 1),(R (R Z1153 u31 31) u55 55),Z2043,Z3319⟩,⟨Z590,(R u82 Z1332 82),Z2229,Z3644⟩,⟨Z721,Z1512,(R (R Z2458 u47 47) u64 64),(R (R Z3913 u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4077,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z966 u81 81),(R (R Z1877 u33 33) u53 53),Z2997⟩,⟨(R u65 Z450 65),Z1197,Z2068,Z3420⟩,⟨Z616,Z1394,Z2265,Z3758⟩,⟨(R (R Z775 u95 95) u111 111),Z1542,(R (R Z2619 u55 55) u59 59),Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3944,(R u65 Z25 65),(R u65 Z25 65)⟩,Z780,Z1606,(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z309,Z4108,Z309,Z309⟩,(R u18 Z973 18),(R (R Z1899 u97 97) u117 117),Z3071⟩,⟨(R Z483 u2 2),Z1211,Z2096,Z3452⟩,⟨Z621,Z1404,Z2272,Z3764⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3969,(R u65 Z127 65),(R u65 Z127 65)⟩,Z796,(R u98 Z1735 98),Z2692⟩,⟨⟨Z341,Z4130,Z341,Z341⟩,(R (R Z1048 u17 17) u53 53),Z1958,(R u63 (R u61 Z3140 61) 63)⟩,⟨Z530,Z1262,(R u98 Z2145 98),Z3536⟩,⟨Z658,Z1439,Z2329,Z3832⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4038,(R Z191 u66 66),(R Z191 u66 66)⟩,Z818,Z1790,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z391,(R (R Z4161 u53 53) u117 117),Z391,Z391⟩,(R u82 Z1109 82),Z2020,(R u128 (R u127 Z3293 127) 128)⟩,⟨Z556,(R u18 Z1299 18),(R (R Z2196 u47 47) u59 59),Z3614⟩,⟨Z701,Z1490,Z2365,Z3895⟩⟩,⟨⟨⟨Z244,Z4061,Z244,Z244⟩,Z948,(R u98 Z1827 98),(R (R Z2960 u123 123) u125 125)⟩,⟨(R u1 Z423 1),(R Z1176 u95 95),Z2052,Z3325⟩,⟨Z599,(R (R Z1366 u31 31) u59 59),Z2242,Z3684⟩,⟨(R (R Z747 u31 31) u47 47),Z1527,(R u128 Z2477 128),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3950,(R u1 Z89 1),(R u1 Z89 1)⟩,Z784,(R (R Z1630 u31 31) u64 64),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z317,Z4113,Z317,Z317⟩,(R u82 Z997 82),Z1905,(R (R Z3094 u59 59) u64 64)⟩,⟨Z498,Z1215,Z2109,Z3465⟩,⟨Z643,Z1413,(R u61 Z2282 61),Z3787⟩⟩,⟨⟨⟨Z139,Z3975,Z139,Z139⟩,Z806,Z1746,(R (R Z2778 u50 50) u53 53)⟩,⟨⟨Z345,(R (R Z4136 u53 53) u117 117),Z345,Z345⟩,Z1063,(R (R Z1984 u47 47) u55 55),(R u61 Z3185 61)⟩,⟨Z541,Z1273,(R u98 Z2154 98),Z3543⟩,⟨Z664,Z1445,Z2339,Z3849⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4044,(R u1 Z207 1),(R u1 Z207 1)⟩,Z829,(R Z1795 u97 97),(R u128 Z2905 128)⟩,⟨⟨Z400,Z4167,Z400,Z400⟩,(R u82 Z1119 82),Z2028,(R u128 (R u127 Z3297 127) 128)⟩,⟨Z560,(R u82 Z1319 82),Z2211,Z3618⟩,⟨Z713,(R Z1498 u125 125),Z2374,Z3901⟩⟩,⟨⟨⟨Z281,Z4067,Z281,Z281⟩,Z952,(R u98 Z1837 98),Z2968⟩,⟨(R u65 Z437 65),(R (R Z1181 u95 95) u119 119),Z2056,Z3333⟩,⟨Z608,Z1381,Z2254,Z3706⟩,⟨Z751,Z1532,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z3956 u53 53) u117 117),(R u1 Z101 1),(R u1 Z101 1)⟩,Z788,(R u128 Z1648 128),Z2664⟩,⟨⟨Z330,(R (R Z4119 u53 53) u117 117),Z330,Z330⟩,(R u82 Z1007 82),(R u98 Z1932 98),(R u128 Z3114 128)⟩,⟨Z513,Z1225,(R Z2116 u97 97),Z3491⟩,⟨Z648,Z1425,Z2309,Z3810⟩⟩,⟨⟨⟨Z174,Z3979,Z174,Z174⟩,Z810,(R Z1770 u33 33),(R (R Z2801 u114 114) u117 117)⟩,⟨⟨Z349,(R (R Z4153 u53 53) u117 117),Z349,Z349⟩,Z1076,(R Z2006 u111 111),(R u128 Z3215 128)⟩,⟨Z545,(R Z1282 u81 81),(R u98 Z2161 98),Z3561⟩,⟨Z668,(R u61 Z1456 61),Z2356,Z3861⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4049,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z910 82),(R u34 Z1801 34),(R u61 Z2918 61)⟩,⟨Z404,Z1129,Z2040,(R u128 Z3316 128)⟩,⟨Z564,(R u82 Z1328 82),(R (R Z2222 u111 111) u123 123),Z3633⟩,⟨Z718,Z1502,Z2381,Z3908⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4073,(R Z294 u66 66),(R Z294 u66 66)⟩,Z962,(R u98 Z1841 98),Z2992⟩,⟨(R u65 Z446 65),Z1190,Z2063,Z3341⟩,⟨Z613,(R Z1391 u123 123),Z2258,Z3722⟩,⟨(R Z772 u111 111),Z1536,Z2604,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3963,(R u65 Z117 65),(R u65 Z117 65)⟩,Z792,(R Z1653 u95 95),Z2680⟩,⟨⟨Z334,Z4124,Z334,Z334⟩,(R u82 Z1011 82),(R u98 Z1942 98),(R u63 (R u61 Z3127 61) 63)⟩,⟨Z524,Z1233,(R u34 Z2128 34),Z3498⟩,⟨Z653,Z1429,(R (R Z2325 u111 111) u125 125),Z3828⟩⟩,⟨⟨⟨Z185,(R (R Z4029 u53 53) u117 117),Z185,Z185⟩,Z814,Z1780,Z2878⟩,⟨⟨Z377,Z4157,Z377,Z377⟩,(R u18 Z1094 18),Z2011,Z3223⟩,⟨Z550,Z1288,(R (R Z2191 u47 47) u59 59),Z3578⟩,⟨Z677,(R u61 Z1467 61),Z2361,Z3866⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4055,(R u65 Z233 65),(R u65 Z233 65)⟩,Z935,(R u34 Z1813 34),Z2947⟩,⟨(R u1 Z414 1),(R (R Z1154 u31 31) u55 55),Z2044,Z3320⟩,⟨Z593,Z1337,Z2230,Z3651⟩,⟨Z722,Z1514,(R (R Z2459 u47 47) u64 64),Z3914⟩⟩,⟨⟨⟨Z300,Z4078,Z300,Z300⟩,(R Z967 u81 81),Z1880,Z2998⟩,⟨(R u65 Z452 65),Z1199,(R Z2089 u33 33),Z3434⟩,⟨Z617,Z1395,Z2267,Z3760⟩,⟨(R (R Z776 u95 95) u111 111),Z1546,(R (R Z2620 u55 55) u59 59),Z3937⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
