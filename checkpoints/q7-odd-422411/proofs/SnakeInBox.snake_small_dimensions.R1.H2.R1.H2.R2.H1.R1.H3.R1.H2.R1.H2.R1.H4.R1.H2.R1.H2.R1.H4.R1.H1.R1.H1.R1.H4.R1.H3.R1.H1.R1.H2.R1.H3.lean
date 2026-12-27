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
private def s2573637 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 123155906297886) (lf 141838208024582) (lf 141838208024582)) (lf 53328528793617) (lf 12953559201) (lf 132506789404841)) (node (node (lf 25840603750407) (lf 138553095848026) (lf 25840603750407) (lf 25840603750407)) (lf 7046766601) (lf 14027432077) (lf 66527500640313)) (node (lf 117108525703317) (lf 97318524526737) (lf 7852433429) (lf 3326245)) (node (lf 87421711769739) (lf 35737953443865) (lf 53332555817037) (lf 3342709))) (node (node (node (lf 13355835527) (lf 1490998) (lf 13355835527) (lf 13355835527)) (lf 88521357598865) (lf 118210990497927) (lf 1657386792527921232)) (node (node (lf 96217938911367) (lf 133057014022256) (lf 96217938911367) (lf 96217938911367)) (lf 96218878664843) (lf 1712209) (lf 16980353213)) (node (lf 100615582834835) (lf 63225878437907) (lf 5839052823) (lf 3375425)) (node (lf 8043492070650799079562) (lf 1531963) (lf 121510733389981) (lf 100065222246416))) (node (node (node (lf 1006739467) (lf 113262583201856) (lf 1006739467) (lf 1006739467)) (lf 8265006124671490523280) (lf 14027399367) (lf 134156727763122)) (node (lf 114909770817677) (lf 11611234445) (lf 132506252353743) (lf 3195139)) (node (lf 7895918115861830975622) (lf 3825639445) (lf 66526963769417) (lf 3359055)) (node (lf 121506840682645) (lf 35738222026805) (lf 53332555800657) (lf 102264782405656))) (node (node (node (lf 9887797121271134789642) (lf 133054732320846) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 127005875314855) (lf 113813212455051) (lf 991335)) (node (lf 10134659219) (lf 96218744414351) (lf 133605092925651) (lf 3424531)) (node (lf 6789122479188201341064) (lf 3691405351) (lf 1794139) (lf 3473761)) (node (lf 88521357615255) (lf 139100906021037) (lf 6912794663) (lf 113260167282716)))) (node (node (node (node (lf 9799024774) (lf 136350046027806) (lf 9799024774) (lf 9799024774)) (lf 53328528777241) (lf 869298094524989600) (lf 136904835670185)) (node (node (lf 87420906365067) (lf 133055940280416) (lf 87420906365067) (lf 87420906365067)) (lf 15637749927) (lf 1695823) (lf 136905641107641)) (node (lf 954862087519248530) (lf 132503030849705) (lf 14295916693) (lf 3359023)) (node (lf 120407060603027) (lf 101717107974297) (lf 68725987057749) (lf 3449251))) (node (node (node (lf 7305658333200028598407) (lf 138550679928886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 123705863954577) (lf 127007486173319) (lf 16175145137)) (node (node (lf 6420178585566483398790) (lf 138554706460786) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 95669055742090) (lf 53331750412305) (lf 2072817)) (node (lf 118208171548823) (lf 102816485367955) (lf 118211661586583) (lf 3522881)) (node (lf 8043618172539877081226) (lf 1414163272302936090) (lf 139103322218701) (lf 117657408552976))) (node (node (node (lf 5033385995) (lf 126456722931776) (lf 5033385995) (lf 5033385995)) (lf 160532187676712) (lf 14564335817) (lf 68727597867123)) (node (lf 6493974569610265067656) (lf 12684992653) (lf 123709085524113) (lf 3326211)) (node (lf 48929945346057) (lf 12148170901) (lf 136903762043093) (lf 3277139)) (node (lf 6936696433977169445004) (lf 68723570860061) (lf 1585320401054597152) (lf 119856968712216))) (node (node (node (lf 95118293049483) (lf 123159664394326) (lf 95118293049483) (lf 95118293049483)) (lf 127005338427527) (lf 113263389532298) (lf 942167)) (node (lf 10403111059) (lf 96768768655502) (lf 120410953375891) (lf 3391773)) (node (lf 7969822190145161576584) (lf 101717107859607) (lf 1558296054712582170) (lf 3211625)) (node (lf 87971601793166) (lf 139100905906333) (lf 127008828350631) (lf 126454307012636)))) (node (node (node (node (lf 2617368583) (lf 131953073193006) (lf 2617368583) (lf 2617368583)) (lf 35736342700049) (lf 1745097) (lf 68727060930605)) (node (node (lf 96216999387271) (lf 131956831289446) (lf 96216999387271) (lf 96216999387271)) (lf 12416524425) (lf 1504246261309030414) (lf 136904835801273)) (node (lf 17044108140551) (lf 106114751766673) (lf 16443482325) (lf 3522863)) (node (lf 102815008776339) (lf 136902151184567) (lf 105181121517887267174711324) (lf 3391869))) (node (node (node (lf 92919001391241) (lf 119859250413626) (lf 92919001391241) (lf 92919001391241)) (lf 123705863938201) (lf 1035945575462789254) (lf 1990771)) (node (lf 7600842271574581174406) (lf 7315234859) (lf 62128917192777) (lf 2040033)) (node (lf 100615985488019) (lf 133603213631667) (lf 118211594469526) (lf 3227973)) (node (lf 88521223397525) (lf 102816351084699) (lf 139103053652125) (lf 1179664))) (node (node (node (lf 13624254603) (lf 136352327729216) (lf 13624254603) (lf 13624254603)) (lf 12081004712) (lf 14564270217) (lf 139104933028083)) (node (lf 7674638256168252850312) (lf 1433647) (lf 8855446076609906966672) (lf 3547567)) (node (lf 84122774184073) (lf 16443187381) (lf 123709622509721) (lf 3359067)) (node (lf 8117414155484147122316) (lf 68723839311901) (lf 15101272225) (lf 131951596797976))) (node (node (node (lf 774704907479523466) (lf 133055269191766) (lf 774704907479523466) (lf 774704907479523466)) (lf 1035927981128999046) (lf 6241787981) (lf 712759)) (node (lf 14161240211) (lf 35737416622121) (lf 1089988771796639890) (lf 3408159)) (node (lf 50029859676187) (lf 828762948696850582) (lf 120410684874907) (lf 3309933)) (node (lf 18144022470681) (lf 1581121) (lf 127558852591782) (lf 136349911810076)))) (node (node (node (node (lf 11208302727) (lf 117659958689846) (lf 11208302727) (lf 11208302727)) (lf 88521357631641) (lf 12027736550504451858438) (lf 138554573168812)) (node (node (lf 113811198713999) (lf 1966192) (lf 113811198713999) (lf 113811198713999)) (lf 1400875) (lf 936862535504150670) (lf 1711436585662906428)) (node (lf 30238650327047) (lf 8855301943827497320592) (lf 5973401683) (lf 3506491)) (node (lf 120409073901723) (lf 136901614280857) (lf 123709890977949) (lf 83572547584016))) (node (node (node (lf 900812294115631238) (lf 131953878499386) (lf 900812294115631238) (lf 900812294115631238)) (lf 123705863905425) (lf 5973352521) (lf 134706483585203)) (node (lf 82209907429036952849072136) (lf 7315365933) (lf 114912858316945) (lf 1843393)) (node (lf 118208171532423) (lf 1089971177462849682) (lf 66526963769431) (lf 3342663)) (node (lf 103914386186381) (lf 103366643761306) (lf 9298167940976811278492) (lf 138548129792016))) (node (node (node (lf 11476885643) (lf 123159127523406) (lf 11476885643) (lf 11476885643)) (lf 100617059377319) (lf 50033081278475) (lf 139104664576181)) (node (lf 1812127763) (lf 1360113478899384334) (lf 63228026200147) (lf 3162383)) (node (lf 119307817394325) (lf 1499191) (lf 136903762026649) (lf 3244381)) (node (lf 1288047087694594070) (lf 106115557187741) (lf 1982691) (lf 86871887822876))) (node (node (node (lf 43432789811215) (lf 126458467762266) (lf 43432789811215) (lf 43432789811215)) (lf 2751782921) (lf 14027432139) (lf 8121131065)) (node (lf 10182981059645284720658) (lf 62126769446957) (lf 7852433491) (lf 3522847)) (node (lf 32437673615371) (lf 35737953558553) (lf 120960977551514) (lf 3482023)) (node (lf 18144022437905) (lf 1441187618913386528) (lf 66528037642281) (lf 105563719991326))))) (node (node (node (node (node (lf 1138823) (lf 126454441230366) (lf 1138823) (lf 1138823)) (lf 53330676293663) (lf 12953526449) (lf 136904835915977)) (node (node (lf 43432789794823) (lf 126458870415456) (lf 43432789794823) (lf 43432789794823)) (lf 11879653543) (lf 15906611405) (lf 16712114409)) (node (lf 117110136316053) (lf 132503030849709) (lf 14564368595) (lf 3162407)) (node (lf 102815008792731) (lf 66524816023593) (lf 68725987057755) (lf 3211639))) (node (node (node (lf 11208417415) (lf 131953610063926) (lf 11208417415) (lf 11208417415)) (lf 106113677910169) (lf 127007083520135) (lf 1657386792527724592)) (node (node (lf 113810124955783) (lf 136355548954736) (lf 113810124955783) (lf 113810124955783)) (lf 102815948431499) (lf 53331750412365) (lf 139104664395965)) (node (lf 118207768879251) (lf 102816619602099) (lf 12617969311018801217558) (lf 3408193)) (node (lf 8043618172539944263826) (lf 33539064422427) (lf 139103053766813) (lf 102264245534736))) (node (node (node (lf 1812045835) (lf 117660629778496) (lf 1812045835) (lf 1812045835)) (lf 368681) (lf 14564270279) (lf 1099011914909499570)) (node (lf 97317584773257) (lf 15906218155) (lf 123709085573265) (lf 3260675)) (node (lf 7896026202252887867526) (lf 7852204085) (lf 53332287234073) (lf 3457359)) (node (lf 121508719763613) (lf 35738222026797) (lf 1585320401323098192) (lf 105563317338136))) (node (node (node (lf 86321394720907) (lf 136353267253326) (lf 86321394720907) (lf 86321394720907)) (lf 127004935774343) (lf 120410282221707) (lf 991319)) (node (lf 10403094675) (lf 792729753094504590) (lf 118211795902611) (lf 3277077)) (node (lf 7969714099905612644488) (lf 3691307031) (lf 51133398212635) (lf 3490145)) (node (lf 88521357615247) (lf 139100906021021) (lf 128108608643271) (lf 117658213859356)))) (node (node (node (node (lf 1105927) (lf 138549069316126) (lf 1105927) (lf 1105927)) (lf 35736342732817) (lf 630857) (lf 1080992019110232232)) (node (node (lf 96216999387275) (lf 136354475212896) (lf 96216999387275) (lf 96216999387275)) (lf 12416589993) (lf 44535523139599) (lf 16712016089)) (node (lf 954862087519273109) (lf 106114751783057) (lf 14832836821) (lf 3408175)) (node (lf 102814874558603) (lf 136901614297269) (lf 53332555767837) (lf 3187075))) (node (node (node (lf 9740205152083657170950) (lf 105565599039546) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 123708011454623) (lf 127008023044231) (lf 132506789224625)) (node (node (lf 7600770206283894702214) (lf 138555109113976) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 102266125508746) (lf 62127843434513) (lf 2072801)) (node (lf 100615582834823) (lf 133603213615283) (lf 118761685926086) (lf 3547567)) (node (lf 1286173) (lf 103916399648939) (lf 123709890863261) (lf 119856431841296))) (node (node (node (lf 9597722763) (lf 1572928) (lf 9597722763) (lf 9597722763)) (lf 1417385) (lf 15638077641) (lf 68727597867093)) (node (lf 7674566190327676371080) (lf 15906349229) (lf 8855446076609906966728) (lf 3350935)) (node (lf 48932092846103) (lf 16443154611) (lf 119311441764505) (lf 3342675)) (node (lf 8117288054694580748428) (lf 35738221977629) (lf 15101305049) (lf 123155503644696))) (node (node (node (lf 112710479093899) (lf 126458199326806) (lf 112710479093899) (lf 112710479093899)) (lf 127005875298439) (lf 119860459298954) (lf 942135)) (node (lf 12013723795) (lf 96218677297294) (lf 133605092909203) (lf 3490077)) (node (lf 7969822190145161560200) (lf 100617327796375) (lf 1558295504352788506) (lf 3309929)) (node (lf 87971601760398) (lf 9298023808194401697964) (lf 127558852821190) (lf 1277980)))) (node (node (node (node (lf 2617434119) (lf 102266795671606) (lf 2617434119) (lf 2617434119)) (lf 53328528744465) (lf 1745101) (lf 1639371844329504812)) (node (node (lf 113809185431687) (lf 133056342933606) (lf 113809185431687) (lf 113809185431687)) (lf 15637881001) (lf 1504245711217672206) (lf 1121530463204868280)) (node (lf 30238650343447) (lf 106114751733905) (lf 14832803989) (lf 3359035)) (node (lf 120407194820755) (lf 101717107875993) (lf 123709890978005) (lf 3416479))) (node (node (node (lf 110511187435657) (lf 123157785346106) (lf 110511187435657) (lf 110511187435657)) (lf 106113677893777) (lf 1646665) (lf 64329148424243)) (node (lf 7600842271574514024582) (lf 3288702989) (lf 62128917192721) (lf 2040001)) (node (lf 118208171532435) (lf 133602945163411) (lf 1777753) (lf 3293509)) (node (lf 103914654638235) (lf 846779546229620890) (lf 9298167940976811344076) (lf 131951059927056))) (node (node (node (lf 10403045515) (lf 138551351017536) (lf 10403045515) (lf 10403045515)) (lf 1368103) (lf 15638012041) (lf 136905641320661)) (node (lf 7674638256168252833928) (lf 26941189349391) (lf 8855446076609906933904) (lf 3383707)) (node (lf 119307280507029) (lf 12685058197) (lf 136903762043081) (lf 3391835)) (node (lf 8117414157133615890572) (lf 95509714816837451367415836) (lf 15101206689) (lf 133051108442136))) (node (node (node (lf 918828891648401546) (lf 136353804124246) (lf 918828891648401546) (lf 918828891648401546)) (lf 1035927981531652230) (lf 7315529805) (lf 13798705061769037660214)) (node (lf 14161436819) (lf 35737416622097) (lf 1089990970819895442) (lf 3440927)) (node (lf 50031738724379) (lf 101167352037526) (lf 120960977617098) (lf 3285391)) (node (lf 18144022470673) (lf 11806208974138999439392) (lf 127008761233574) (lf 138548935098396)))) (node (node (node (node (lf 13355786375) (lf 119858981978166) (lf 13355786375) (lf 13355786375)) (lf 88521357631633) (lf 118211393167559) (lf 131957301805228)) (node (node (lf 96217938911371) (lf 1982578) (lf 96217938911371) (lf 96217938911371)) (lf 32438747504683) (lf 114363102478478) (lf 1711436585126035516)) (node (lf 47832447049751) (lf 8855301943827497287824) (lf 5973401671) (lf 3522875)) (node (lf 120409073868947) (lf 136901614182553) (lf 139103053766869) (lf 85771570872336))) (node (node (node (lf 900812294652502150) (lf 133053390143546) (lf 900812294652502150) (lf 900812294652502150)) (lf 8265006124671624773784) (lf 7047159881) (lf 133605898215603)) (node (lf 88520417992841) (lf 7315234829) (lf 123709085573321) (lf 1135043461647171776)) (node (lf 118209782210711) (lf 1089973376486105234) (lf 53332287348761) (lf 3162443)) (node (lf 121506572230797) (lf 846779546229620890) (lf 9298154428528259072156) (lf 85772107743256))) (node (node (node (lf 13624369291) (lf 126457662455886) (lf 13624369291) (lf 13624369291)) (lf 96218610196615) (lf 1486230763086635018) (lf 1135041812513849524)) (node (lf 5570224147) (lf 1360112928808026126) (lf 63228026183699) (lf 3457297)) (node (lf 119309428007061) (lf 3825655859) (lf 136904298930329) (lf 3318163)) (node (lf 1288047087694594062) (lf 103916399665309) (lf 1892455) (lf 100066027552796))) (node (node (node (lf 43433863553039) (lf 1785946) (lf 43433863553039) (lf 43433863553039)) (lf 7046766631) (lf 14832738507) (lf 8121032793)) (node (lf 86321931657363) (lf 62126769446953) (lf 6241853525) (lf 3178789)) (node (lf 50029859659787) (lf 66524816023607) (lf 120410617757850) (lf 3506545)) (node (lf 35736342749209) (lf 1441187618644951072) (lf 13282196222757367775272) (lf 113260301500446))))) (node (node (node (node (node (lf 1204359) (lf 1294366) (lf 1204359) (lf 1204359)) (lf 18143888220177) (lf 12953526433) (lf 136904835915945)) (node (node (lf 43433863667727) (lf 1835104) (lf 43433863667727) (lf 43433863667727)) (lf 12416524455) (lf 14832738445) (lf 16712114393)) (node (lf 117110136348821) (lf 106114751783081) (lf 14832804051) (lf 3211559)) (node (lf 120407194837147) (lf 66524816023577) (lf 53332555816989) (lf 3252619))) (node (node (node (lf 13355901063) (lf 133053121708086) (lf 13355901063) (lf 13355901063)) (lf 123705863954585) (lf 127008023109831) (lf 1657386792259289136)) (node (node (lf 113811198697607) (lf 138554572243056) (lf 113811198697607) (lf 113811198697607)) (lf 102816082649227) (lf 53331750412361) (lf 1139544861982818492)) (node (lf 87421443301511) (lf 100617462112403) (lf 119311441748119) (lf 3473729)) (node (lf 8043618172539944263818) (lf 1414163272303001642) (lf 139103322218709) (lf 105562780467216))) (node (node (node (lf 5033287691) (lf 119859653066816) (lf 5033287691) (lf 5033287691)) (lf 434217) (lf 15638012103) (lf 133605831098546)) (node (lf 114910844559497) (lf 12685025453) (lf 132505178595473) (lf 3285391)) (node (lf 7896026205551422750854) (lf 12416622771) (lf 66526963769369) (lf 3490127)) (node (lf 121508719730837) (lf 35738222026781) (lf 1585320401323098144) (lf 113259898847256))) (node (node (node (lf 95117487743115) (lf 138552290541646) (lf 95117487743115) (lf 95117487743115)) (lf 100617059360903) (lf 120410416439435) (lf 991287)) (node (lf 12013707411) (lf 96768768688294) (lf 133605361361107) (lf 3277079)) (node (lf 7969822190145161576596) (lf 101717107957927) (lf 1558296054712647754) (lf 3514795)) (node (lf 720663361889681550) (lf 106115557138589) (lf 128108608643239) (lf 119857237147676)))) (node (node (node (node (lf 2617319431) (lf 105564793733166) (lf 2617319431) (lf 2617319431)) (lf 53328528777233) (lf 178126521466952) (lf 1117024664621220008)) (node (node (lf 113809185431691) (lf 138553498501216) (lf 113809185431691) (lf 113809185431691)) (lf 11879653513) (lf 1504246261309063238) (lf 16712016057)) (node (lf 1237015) (lf 132504104607919) (lf 16443449557) (lf 3457327)) (node (lf 120407060603019) (lf 106115288719529) (lf 68725987057741) (lf 3219847))) (node (node (node (lf 84122371432583) (lf 113262180548666) (lf 84122371432583) (lf 84122371432583)) (lf 88521223381137) (lf 963883583378350214) (lf 16174948529)) (node (lf 7600842263877932630150) (lf 3288703019) (lf 62128917192781) (lf 2072769)) (node (lf 118207768879239) (lf 133602810945683) (lf 118761685926038) (lf 3178821)) (node (lf 85837127663781805736280084) (lf 103916399648923) (lf 139103322218653) (lf 123154966773776))) (node (node (node (lf 10403029131) (lf 131954281152576) (lf 10403029131) (lf 10403029131)) (lf 1482921) (lf 14027399305) (lf 68727597867061)) (node (lf 7674638247921714299016) (lf 15906218125) (lf 8265082710607389065360) (lf 3482023)) (node (lf 48932092846101) (lf 12685090997) (lf 123709622509769) (lf 3359063)) (node (lf 8117414157133615939732) (lf 68723839311925) (lf 15101305041) (lf 126454038577176))) (node (node (node (lf 95118293082253) (lf 1753174) (lf 95118293082253) (lf 95118293082253)) (lf 819750800968704134) (lf 119860593516682) (lf 843863)) (node (lf 14161207443) (lf 1450033) (lf 133605361344659) (lf 3522845)) (node (lf 1269787) (lf 101167352135846) (lf 121510733439131) (lf 3342697)) (node (lf 87421510402190) (lf 9298010295745849426076) (lf 127558852821158) (lf 131951865233436)))) (node (node (node (node (lf 9597689991) (lf 105565330604086) (lf 9597689991) (lf 9597689991)) (lf 53330676293657) (lf 14228750536) (lf 1639378441399271468)) (node (node (lf 96217938927759) (lf 136354877866086) (lf 96217938927759) (lf 96217938927759)) (lf 15637749897) (lf 114912858300615) (lf 2072701)) (node (lf 47830836387863) (lf 132503030800529) (lf 16443416725) (lf 3391803)) (node (lf 102815008776331) (lf 136901614297257) (lf 123709890977997) (lf 3506557))) (node (node (node (lf 110512261177481) (lf 126456320278586) (lf 110512261177481) (lf 110512261177481)) (lf 123705863938193) (lf 5973286983) (lf 134706483716307)) (node (lf 1187857) (lf 7315267629) (lf 123709085573325) (lf 1974497)) (node (lf 118209782145171) (lf 133603213598867) (lf 53332287348821) (lf 3342661)) (node (lf 121506840682651) (lf 103366643826858) (lf 8265136760400524181660) (lf 133050571571216))) (node (node (node (lf 11476787339) (lf 117661569302606) (lf 11476787339) (lf 11476787339)) (lf 56628540203047) (lf 1663051) (lf 136905641320629)) (node (lf 1543675923) (lf 1360113478899417126) (lf 8855446076609772716176) (lf 3178761)) (node (lf 88520954929289) (lf 16443220149) (lf 119311441666201) (lf 3490139)) (node (lf 1302559) (lf 106115557187765) (lf 1013430876934635680) (lf 136349643374616))) (node (node (node (lf 1171471) (lf 138552827412566) (lf 1171471) (lf 1171471)) (lf 1384489) (lf 5436448781) (lf 2039929)) (node (lf 7748434236364146507923) (lf 62126769446959) (lf 1089990970954113170) (lf 3473695)) (node (lf 32437673615379) (lf 100617260679318) (lf 990912328639266970) (lf 3375473)) (node (lf 35736342749213) (lf 1441187618913452080) (lf 1908841) (lf 100066161770526)))) (node (node (node (node (lf 10134610055) (lf 123157516910646) (lf 10134610055) (lf 10134610055)) (lf 106113677910173) (lf 127007486189767) (lf 138554371571884)) (node (node (lf 113810124955787) (lf 2031736) (lf 113810124955787) (lf 113810124955787)) (lf 1342104577746755594) (lf 114363102445710) (lf 16980549853)) (node (lf 84023517546404981246148614) (lf 8855301943827363070096) (lf 5973401623) (lf 3326269)) (node (lf 120409073868939) (lf 7084382990303170461848) (lf 121510733455517) (lf 86871082516496))) (node (node (node (lf 900812294652559497) (lf 136351925076026) (lf 900812294652559497) (lf 900812294652559497)) (lf 8265006124671624773776) (lf 5973286921) (lf 134156727894226)) (node (lf 114908697059465) (lf 11879686315) (lf 132505178595529) (lf 3162371)) (node (lf 118209782145159) (lf 1482805) (lf 66526426882073) (lf 3195211)) (node (lf 121508719730843) (lf 102816283967642) (lf 9298167940976408625308) (lf 86871619387416))) (node (node (node (lf 13624500363) (lf 1687630) (lf 13624500363) (lf 13624500363)) (lf 127005338443943) (lf 1486237360156401674) (lf 1135043461982617780)) (node (lf 5570453523) (lf 97318524510375) (lf 12470512451469814947858) (lf 3490065)) (node (lf 119309428072601) (lf 3825655847) (lf 136903761928345) (lf 3375457)) (node (lf 1288047087694561294) (lf 139100906021045) (lf 7047274567) (lf 102265050841116))) (node (node (node (lf 25840603750411) (lf 131956025983066) (lf 25840603750411) (lf 25840603750411)) (lf 3825606697) (lf 13758980237) (lf 8121032761)) (node (lf 99516071190675) (lf 62126769446929) (lf 7852466261) (lf 3260709)) (node (lf 50031738740763) (lf 66524279136281) (lf 1810525) (lf 3539313)) (node (lf 53328528793625) (lf 12953559225) (lf 136905372803303) (lf 117658348077086))))) (node (node (node (node (node (lf 1204363) (lf 131951999451166) (lf 1204363) (lf 1204363)) (lf 35736342732825) (lf 12953460897) (lf 128108608430249)) (node (node (lf 81605370723237347941498886) (lf 131956428636256) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 11342766217) (lf 8707854109071898132620) (lf 16712114361)) (node (lf 954862087250813074) (lf 97318524493969) (lf 16443416787) (lf 3162411)) (node (lf 102814874558611) (lf 106115288719541) (lf 68725718605853) (lf 3342711))) (node (node (node (lf 13356032135) (lf 136351656640566) (lf 13356032135) (lf 13356032135)) (lf 106113677910161) (lf 118211393151111) (lf 16175145169)) (node (node (lf 113811198828687) (lf 136355683172466) (lf 113811198828687) (lf 113811198828687)) (lf 102266259734699) (lf 62128917192783) (lf 2072825)) (node (lf 100615985504407) (lf 133602945179827) (lf 119311441649815) (lf 3506497)) (node (lf 8043618171440365453450) (lf 1414163272303001626) (lf 123709890928797) (lf 113259361976336))) (node (node (node (lf 2885902347) (lf 123158187999296) (lf 2885902347) (lf 2885902347)) (lf 434221) (lf 13490512009) (lf 2007157)) (node (lf 114910844690577) (lf 15906250925) (lf 123709085556881) (lf 3293443)) (node (lf 1253401) (lf 12685058227) (lf 123709622509781) (lf 3539279)) (node (lf 121508719730829) (lf 68723839311931) (lf 1585320401323032608) (lf 117657945423896))) (node (node (node (lf 112709673787531) (lf 119861129461846) (lf 112709673787531) (lf 112709673787531)) (lf 127005875364007) (lf 119860593524939) (lf 942183)) (node (lf 14161191059) (lf 96768768688270) (lf 133605361377491) (lf 3375389)) (node (lf 7969822186296669536392) (lf 101717107957911) (lf 1558296054712647706) (lf 3539297)) (node (lf 87971601793174) (lf 106115557073053) (lf 128108608413863) (lf 123155772080156)))) (node (node (node (node (lf 1543626759) (lf 1425454) (lf 1543626759) (lf 1543626759)) (lf 53330676293661) (lf 1679561) (lf 68727060930637)) (node (node (lf 87420906365063) (lf 1884262) (lf 87420906365063) (lf 87420906365063)) (lf 15637815465) (lf 1504246261309063182) (lf 16711884985)) (node (lf 17044108140563) (lf 132503030849681) (lf 14564368533) (lf 3506479)) (node (lf 120409073885339) (lf 106115288719513) (lf 68725987057693) (lf 3375485))) (node (node (node (lf 110511187370119) (lf 117660227125306) (lf 110511187370119) (lf 110511187370119)) (lf 106113677893785) (lf 1035941177416278150) (lf 1085497268139327664)) (node (lf 7600842271574581174410) (lf 4094009387) (lf 53331750395921) (lf 2040049)) (node (lf 118209782161559) (lf 102816619585683) (lf 118761685827734) (lf 3195205)) (node (lf 85837127663781805736280076) (lf 103916399583387) (lf 139103053717661) (lf 126453501706256))) (node (node (node (lf 11476770955) (lf 133053792796736) (lf 11476770955) (lf 11476770955)) (lf 1482925) (lf 15638143177) (lf 13724918087124272185396)) (node (lf 7674638256168252850316) (lf 8707709976289488486540) (lf 8855378520966094717072) (lf 3514795)) (node (lf 88520954929301) (lf 12416622741) (lf 136904298930391) (lf 3539287)) (node (lf 8117414157133615939724) (lf 68723839311917) (lf 15101304993) (lf 1245208))) (node (node (node (lf 112710479126669) (lf 131955757547606) (lf 112710479126669) (lf 112710479126669)) (lf 1035923583082487942) (lf 7315497035) (lf 843831)) (node (lf 12013756563) (lf 35737416622125) (lf 981902380739747986) (lf 3359007)) (node (lf 32437673631771) (lf 101167352135830) (lf 121510733373595) (lf 3244397)) (node (lf 1318945) (lf 9298023808193998979228) (lf 1044962122311188646) (lf 133051376877596)))) (node (node (node (node (lf 10134560903) (lf 113261912113206) (lf 10134560903) (lf 10134560903)) (lf 53330676293649) (lf 1630279) (lf 138554573168844)) (node (node (lf 113810124972175) (lf 138553901154406) (lf 113810124972175) (lf 113810124972175)) (lf 8560118009301034123400) (lf 114363102478534) (lf 68726792364093)) (node (lf 30238650327059) (lf 8855301943827497320616) (lf 1761367) (lf 3473723)) (node (lf 120407194820747) (lf 136901614297241) (lf 139103322218715) (lf 3383707))) (node (node (node (lf 900803498022609030) (lf 1523770) (lf 900803498022609030) (lf 900803498022609030)) (lf 106113677861009) (lf 7047028807) (lf 134706483716275)) (node (lf 82209907429036952849072140) (lf 4094009357) (lf 132505178595533) (lf 1974465)) (node (lf 100615985488007) (lf 837769598330101906) (lf 53332287348809) (lf 3211591)) (node (lf 121506572230805) (lf 103366643826842) (lf 9298167940976811344028) (lf 136349106503696))) (node (node (node (lf 13624270987) (lf 119860592590926) (lf 13624270987) (lf 13624270987)) (lf 10847144912192706764806) (lf 50033081294923) (lf 139104664576213)) (node (lf 5570207763) (lf 1360113478899417102) (lf 1728595) (lf 3178765)) (node (lf 119307817394327) (lf 9002857885867424759956) (lf 136903762043033) (lf 3539291)) (node (lf 17044242358287) (lf 106115557187757) (lf 1884387) (lf 138548666662936))) (node (node (node (lf 25840603766799) (lf 123159932829786) (lf 25840603766799) (lf 25840603766799)) (lf 3825541159) (lf 7315628109) (lf 8121131097)) (node (lf 29138736029715) (lf 62125695688721) (lf 1744981) (lf 3490079)) (node (lf 50029859659795) (lf 1515577) (lf 120960977617050) (lf 3457393)) (node (lf 53328528793629) (lf 1441187618913452064) (lf 66528037642343) (lf 102265185058846)))) (node (node (node (node (lf 11208351879) (lf 126456051843126) (lf 11208351879) (lf 11208351879)) (lf 123705863954589) (lf 127008023060679) (lf 1974385)) (node (node (lf 113811198697611) (lf 2064508) (lf 113811198697611) (lf 113811198697611)) (lf 102816082665643) (lf 113813011087502) (lf 16980549821)) (node (lf 87421443301523) (lf 1466419) (lf 5839151127) (lf 3350935)) (node (lf 6862900449933387776138) (lf 9150449853405299277976) (lf 139103053766861) (lf 95667175669776))) (node (node (node (lf 1138699) (lf 138550948364346) (lf 1138699) (lf 1138699)) (lf 8265006124671624741008) (lf 7047028745) (lf 134156727894194)) (node (lf 97317584773263) (lf 12684992683) (lf 114912858284177) (lf 3187075)) (node (lf 6715326495144419672198) (lf 4094107701) (lf 53332287332377) (lf 3342667)) (node (lf 103914654638229) (lf 1548349) (lf 1843297) (lf 100065759117336))) (node (node (node (lf 7453250302387237781643) (lf 131955220676686) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 100616656707719) (lf 120410416455883) (lf 991347)) (node (lf 82814444134824463330082835) (lf 97318524477583) (lf 120410953392339) (lf 3522833)) (node (lf 119309428007049) (lf 3825655831) (lf 9150593986187708924056) (lf 3408225)) (node (lf 1288046537603203086) (lf 103916399599773) (lf 7047274535) (lf 105563585773596))) (node (node (node (lf 43432789794827) (lf 136354072559706) (lf 43432789794827) (lf 43432789794827)) (lf 7046897705) (lf 14832771277) (lf 8120901689)) (node (lf 99516339658901) (lf 106114751783085) (lf 5973385237) (lf 3309861)) (node (lf 87421711769747) (lf 35737953542169) (lf 53332555817045) (lf 3309941)) (node (lf 35736342749201) (lf 12953559217) (lf 132506789404873) (lf 119857371365406))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x203617b82fd1019 0x20343cf82f50f49 0x203622484148f3f 0x22b624f84410935) (w 0x1c84457c7970ddd 0x1c82459c1d91163 0x22c41fc48b58f2e 0x221c2a287d0916f)) (q (w 0x1b4439448b99146 0xfec36787268e53 0x5f441948bb8dee 0x22fe224855e917b) (w 0x1c222aac5550829 0x80c2e448c18f2e 0x2316457875c9187 0x1e5c38948c783ba))) (q (q (w 0x1eba464c75d0e27 0x1e72465c8910966 0x1c22466c8070966 0xddc1b748cf916a) (w 0x234e225860c91a3 0x208246ac2890c19 0x139c2b948d78cca 0x236e00e849c91b3)) (q (w 0x203246ec0570011 0x238624e88df88f2 0x1dd2471c661111d 0x12fc20a48e58f2e) (w 0xccc1b748e78972 0x17a41ba48e98242 0x1052475c3330c8a 0x16c00448ed88c2)))) (q (q (q (w 0x1be636886f891df 0x185439887850edd 0x1d9436e4615881a 0xee23b7c77b0dbb) (w 0xbd41fd48f18532 0x21f42c287ec91e7 0x1c343bc86f491eb 0x23e61e287ec91ef)) (q (w 0x23ee19a8191076d 0x21aa47ec12d0a5d 0x21ca47fc6610cc6 0x23fe47f88950cda) (w 0x80c480c17d03b5 0x198c33888269207 0x21cc3328818920b 0x238424f4905920a))) (q (q (w 0x1984332881e91c3 0x209c3378894920f 0x14c2bc4907920e 0xdb2484c465093e) (w 0x242e13085f10526 0x243610181ff0f59 0xfec2e486810c49 0x1a06390875d0eea)) (q (w 0x22487c2690be1 0x8a40f54911866a 0x245609d81ec9227 0x1384296850d0c79) (w 0x24661e383f4922f 0x14ba48dc3510cb9 0x76a48ec4410892 0xd1419b491f91ee))))) (q (q (q (q (w 0x248e38987209243 0x7aa492c40503d5 0x1bf4124422b8456 0x1b8e37186c58d8a) (w 0x17b237ec50311bd 0x22c40ee48df84ce 0x22494c3f9124f 0xee4197892b854a)) (q (w 0x1e4c3af492d876e 0x4a40f5492f8f22 0x24ce09481e69263 0x2249ac0a703d1) (w 0x1d943b149378136 0x171c49dc7271273 0x1d0e3bc8742927b 0x1c3c3a2c7650e89))) (q (q (w 0x250646285c6927f 0x250e3c887930e45 0x25160c4818d0011 0x61c4a3c18b0011) (w 0x252e3cb87509293 0x1b3c38c494d8eba 0x1c563c98714929f 0x253c3aa49518de2)) (q (w 0x25244a28830929f 0x255649e83f892a7 0x5fc4abc1810011 0x3e637180f892b3) (w 0x1c0420686cb0e69 0x256e25d84148dc7 0x256a4aec425092d 0x169420a495b8b2a)))) (q (q (q (w 0x152c2aa45a58b52 0x1afc39d845a8aab 0x14aa22dc40d0e5a 0x1b3438645a989ce) (w 0x257e39282d90e1b 0xb624b0c09d0011 0x68a369c6d30e12 0x10520d1c1a5000e)) (q (w 0x65c00441a5896a 0xe9a4b1c1930e13 0x1e5c3a64965863e 0x21d433188aa8e9b) (w 0x1bbe47286ee92cf 0x239631286d10ef9 0x25a64318665102d 0x20524b5c0e90289))) (q (q (w 0x1ff24b6c8430ce2 0x1c424b7c7f50ce2 0xa8417349718da2 0x25d6338882892e7) (w 0x10524bbc26706e9 0x14e441349798b3e 0x1d724bdc81d1032 0x1e4c3c8497d8e9a)) (q (w 0x1b3e36786f68f23 0x2074423837b1115 0x21a4331888a8def 0x260604e81e892ff) (w 0xb9a4c1c2ff04a1 0x1cb42064985814e 0x20bc331883c930f 0x1ff433188089313)))))) (q (q (q (q (q (w 0x15442ad89048ffb 0x1fd433288088ab7 0x92436587009317 0x10341a087350d97) (w 0x6540c880088e03 0x263e2328578931b 0x79a4c8c09b03d1 0xc144c14993823e)) (q (w 0x26561ea82509307 0x265e1db80590769 0x1d724ccc0550779 0x267616c899b9182) (w 0x7b24cfc93b07f1 0x11ec23449a18332 0x269604d81ec9347 0x29c0f649a7832a))) (q (q (w 0x214432f884e9353 0x205433288509357 0x2074332888a935b 0x210c334884e935f) (w 0x26c6328863e909f 0xfe24d9c32f0011 0x64c0f349b592be 0x1d063cb8740936f)) (q (w 0x26e624887978eba 0x1bd24ddc7930ea5 0x18042f849bd8e86 0x71408449bf84ba) (w 0x2a24e0c3530a26 0x270e24e849700ae 0x17c24e2c4650ae5 0x99c17549c784ce)))) (q (q (q (w 0x126c218805d1393 0x1fca4e5c09f093a 0x1fa24e6c3c7078a 0x7724e7c835078a) (w 0xd2408449d19176 0x1f9c0b8887693a7 0x275e15282e693ab 0x23dc0ee49d9813e)) (q (w 0x138c29649db85b2 0x21c24efc54b13bb 0x1fa24f0c66d0cce 0x278e41a880302de) (w 0x27961ea83230769 0x279e090832f06dd 0x127c224847909a9 0x1b343bb49e9893a))) (q (q (w 0x22342c3887693d7 0x104c26a49ed8fce 0x10a424e49ef8822 0x27ce17983fa93e3) (w 0x11aa4fac95f07f5 0x15406449f788f2 0x8640f349f9809e 0x15ea4fec12913f7)) (q (w 0xa24d1c5771346 0x28c00449ff884e 0x280e4a183f69403 0x22502c17f03cd) (w 0x1c22503c1390266 0xeda384c0e90272 0xe9a504c345069a 0x942491c3f71246))))) (q (q (q (q (w 0xba4175829f0516 0xef415f82a89417 0x1e2c35e4a0d876e 0x92400086fb141f) (w 0x284e053880e9423 0x285616b88cf07f1 0x1af635f86bd0001 0x2235fc4410861)) (q (w 0x127250bc1370262 0x1afc24d4a19804a 0xaf415546bf893e 0x16f250dc2eb05d2) (w 0xdec3ea4a1d8a0a 0x12f420a4a1f86f2 0x288e07480089443 0x7aa368c6d10e35))) (q (q (w 0x1b34392471b8146 0xa0c14689fe8d9b 0x1b36366877693ff 0x15cc3bbc59b12f1) (w 0x28960cd857692f3 0x289e15f82c505cd 0xbaa514c28305cd 0x1e2c39d4a2b80b2)) (q (w 0x256e2c9895a8e77 0xa5a516c0a10011 0x1eca517c447088a 0xbd4408c81105e6) (w 0x1e7c4084a3185a2 0x28ce1be88509023 0x14b420d85470829 0x110c2174a358a62)))) (q (q (q (w 0x28e6298852d146f 0x14ba51dc0f10011 0x28fe2a68a3d8836 0x15ea520c351073d) (w 0xcec1b74a4389ce 0x291e212849e948b 0x7a2524c5950829 0x14c2525c2e700b2)) (q (w 0x1052526c023004e 0x106c24b4a4f8a16 0x294e127831c94a3 0x105237ec6fd0a5d) (w 0x105252ac50d08a2 0x14c252bc5470a9a 0x3c40d34a59884e 0x297618f837494b7))) (q (q (w 0xe7a2e8c5d103cd 0x141420a4a5f8496 0x298e02a800894c3 0xc62532c5931491) (w 0x7a218cc31b0496 0x16c24d431b8b9e 0x12ec0d24a678636 0x12ee053849e834b)) (q (w 0x1c42534c4c1092d 0xa14137471191ca 0xdd4535c36f11cb 0x4507872c94db) (w 0xd5432e472d881a 0x7a2537c6a3141f 0xcc41ba4a718112 0x29d600e800894e7))))))) (q (q (q (q (q (q (w 0xee253bc3310779 0x1b8c1244a7987ae 0x22411481e88dc7 0x1a8c1aa83ee94f7) (w 0xd601a841494fb 0x171253fc4430859 0x104c2dc4a81933e 0x12cc2e445b78b6e)) (q (w 0x2a0e02d849e8b73 0x14b23bdc7650ef5 0x155447e4a8589ce 0x2a1e288863c91fb) (w 0x2a2629884430a59 0x2a2e23f84850199 0x2a3617682e71021 0x1712547c2bb0dc5))) (q (q (w 0x2a4e0ec8a91918a 0x2a562bd847b0aed 0x191254bc11503b1 0x1e4c3784a998662) (w 0x115c22c872c9537 0x112c22085f088b3 0x15cc02d8468953b 0xf441fb4a9f8aee)) (q (w 0x1876241861c9543 0xea551c199076d 0xa4400dc01b088e 0x2a9e0be81d8954b) (w 0x9423a9ca9b0ea5 0x9a412e80090542 0xd2c1aa83b49537 0x2aae46285c89553)))) (q (q (q (w 0xea556c16f03b1 0x2abe06980cf002a 0x15a2558c4250a61 0x28a41754ab38b06) (w 0x1ae435583ee9453 0x16c029849a956b 0x2ae64a685c4956f 0xa4401c4abb8ace)) (q (w 0x25c11081ea957b 0x1d8e3bd8762957f 0x7a23bdc3310c7d 0x2aac0ec4ac1830a) (w 0x188625386209587 0x2b1613086010bd9 0x1712563c4a50b91 0x1d7c2e24ac98a8a))) (q (q (w 0x97c1c983729597 0x1cd639a840c959b 0x50a567c9430d35 0x23140ec4ad1844a) (w 0x2b560f781e895a7 0x14b256bc05703d1 0xe9a56cc52b004a 0x10bc2954adb8792)) (q (w 0x129c3114add95b2 0x2b86011826e95bf 0x2b82571c36d06de 0x2b861b6836f049a) (w 0xdb2572c94d0b8d 0x3b41b74ae7871a 0x2bae13085ec95d3 0xc9c31f4aed8c0a))))) (q (q (q (q (w 0x1cc42064aef8caa 0x2bc621485f28e63 0x23562f588d50be5 0xdba579c01f0939) (w 0xa243054af58d12 0x1954193864095ef 0x2bee0be856895f3 0x14ac298812f0abd)) (q (w 0x1cce399840c95fb 0x18f4322834b0cb9 0x2c06047800895ff 0x1d52581c9b90b91) (w 0x6742bd47558eca 0x1d4645a8750960b 0xeda45ac25306d9 0x10942954b0787b2))) (q (q (w 0x2c2e03c81da9613 0xfea586c4170921 0x3944e94b0f86f2 0x20461f8881093a7) (w 0x277a537c51114dd 0x4ac56649df8246 0x2a361f88a8c959b 0x2533c09d14cd)) (q (w 0x1b2400046c78d8e 0x1b0636080008d93 0x37a000c6c30001 0x1bec12440df8dc2) (w 0x92637f82488d87 0x19ca206c72f0819 0x1e1c33946e18f06 0x1ba63c986e88ce7)))) (q (q (q (w 0x1b6a06fc78901bd 0x1d9437546db8ef2 0x1b7e39586de8dd7 0x1b62376c72b0dd9) (w 0x1e2c38146d98f16 0x1bfe3c587068df7 0x1b02381c78d0e79 0x1e3420646c18f1a)) (q (w 0x1c1e3c28730881b 0x1b1a000c7730001 0x1d6c39946c78eb6 0x1c7638f871c8e57) (w 0x272a364c71f0d91 0xd5c128471f8006 0x1cc60b98ada8e5f 0xfda399c3671241))) (q (q (w 0x740a1473d878a 0x1d9602c82a88eb7 0x1dce00280ed14d9 0x1de600380f11419) (w 0x19123c1c505150d 0x76a3c2c63f0a0e 0x1e262498787937a 0x125c3c5c05708d5)) (q (w 0xf3c365478d893a 0xf1c36683f8879f 0x24864f586228f27 0x13ba4e5c0ed09dd) (w 0xd4c0834a8781e6 0x79c0e581cf01c2 0x2c4602a82a895b7 0xc7c589c4d70c81)))))) (q (q (q (q (q (w 0xccc098836e962b 0x234618f88d0962f 0x2c6609a813d0011 0x14c258dc42b0011) (w 0x10ac2984b1d89d6 0x116626d8458963f 0x14ba590c7530acd 0x7c0044b23821a)) (q (w 0x2c9e1c68250964b 0x184e309872b0ee1 0x24c23b8c08f03d5 0xf941284225844a) (w 0x184430786e287cb 0xfec36686248dc7 0x5c42c385669653 0x1dce07987729657))) (q (q (w 0x74c0e780e3020d 0x2cbe0108530965b 0x942598c20f1501 0x4a42964b33858a) (w 0x16bc2d88414966b 0x2ce610a83f6966f 0x14bc29580ed09e5 0x107c2ff85ea9677)) (q (w 0x2cf620f85ea8bff 0x18f259fc1290a5d 0x14ba32bc65709c2 0x196431f4b41825e) (w 0x2d1607680089687 0x164638387590b21 0x1244246804508b9 0x123609e8b1e808b)))) (q (q (q (w 0x14aa383c6cb0ed9 0x24bc2e24759883e 0x2c7e49d85c48edb 0x274c0b34b4787ee) (w 0x17cc22285ec9693 0x2d362eb8a989697 0x2b8632e891b15c1 0x14ba598c3c51661)) (q (w 0xd1c19c4b4f8856 0x76219cc3bd0772 0xa141284b519282 0x2d560c583b896a7) (w 0x2d5e09681230011 0x17aa5acc0ef06dd 0x2d762fa8b5b882e 0xfd23bcc0f30ef1))) (q (q (w 0x192c371838305f6 0xe0e34d86990c9a 0x2cea325c9970011 0x15e2326c411083e) (w 0xd345a9446988d2 0x2d7e198836c8dc7 0x5a40b580e10211 0x2d8e1f0825096c3)) (q (w 0x1e02590cb2103b1 0x167420a47818d96 0x4e45a74b658b42 0x2da609c852e96cf) (w 0x1cee022873b130d 0x17b42f5802704d9 0xdcc1a2833a96d7 0x4dc1358b6d86ea))))) (q (q (q (q (w 0x107c2a9852e96df 0x14bc03a8b0c96e3 0x152420a4b0d83da 0x180c2f54b738aa6) (w 0x2cf63018b3c96eb 0x170a5bbc13d169d 0x10525bcc5890a6a 0x20322aec55d0ab2)) (q (w 0x772406c50b08fe 0xfda0a4c0b90292 0x6242bb4b7b878e 0x2df61e383f88313) (w 0x196a5bfc32f06e9 0xe541284b8186aa 0x2e1601881689707 0x11623c9c7930c49))) (q (q (w 0xf1c540445989b2 0x2bd657a863e89b3 0x1912501ca030d31 0x44c0ec4b8789da) (w 0x2e2e23f84149713 0x19025c6c331076d 0x18fa5c7c6550656 0x2b8a543c63d150e)) (q (w 0x75c2b34b918662 0x2e4e10d81e883af 0x10942f54b95812e 0x109c46d852e972f) (w 0x2e66046800891b7 0x3ac1db4b9b8126 0x2e7e1bb8692973b 0x188a5d0c355076d)))) (q (q (q (w 0x2d942bc4ba38ec6 0x2e9e02a849a974b 0x16d239bc40d0e6d 0xbec3654ba98822) (w 0x46c0ee4bab85f2 0x1cac3bf864e975b 0x2ebe23d8a4e8eff 0x14b2327c7810c9d)) (q (w 0x18f23c0c4eb026a 0x2ece2708bb18ca6 0x294225bc4b71441 0x13ac29644bd897a) (w 0x25743c5849c9443 0x16c0f4478b884a 0x1e325dac49f14a3 0xd1c19b4bb78836))) (q (q (w 0x298623d8a609773 0x17225ddc31f0c7d 0x9ac5784bbd8ec6 0x2efe276818895e3) (w 0x9ac5e0c4290be1 0x2f1628184f29787 0x109429780ed1611 0x3c40748ab0978f)) (q (w 0x17ac22788d49793 0x2dd620e8b749797 0x18925e6c28304d9 0x12cc2dc8bcf8ec6) (w 0x2f4e1f3825097a3 0xeda59fc555167d 0x4c40f34bd59222 0x253e4a783a897af)))))))) (q (q (q (q (q (q (q (w 0x2e8e2598ba30b71 0x7aa5ecc12703d5 0xa3c3064bdb812e 0x5cc2b34bdd889e) (w 0x2f860118b4497bf 0x2f8e17482690bad 0xa725f2c4270a5d 0x2214ec6c30dfe)) (q (w 0x160c26c46ff8112 0x2414212890689b3 0xd0406b80f897cf 0x9f4159814d09fe) (w 0xfe40d781ad0ace 0x1ca4376894b07ee 0x35e1e287670eba 0xacc23a84ff0e01))) (q (q (w 0x3e60d781ad04fa 0x2a020a6c5510a5d 0x209a159c3d10b1e 0x26e42e14341870a) (w 0x1bb609487be89ff 0x14c429984171605 0x24f45be47018a5a 0x15143764be98b06)) (q (w 0x1bb62df882712f6 0x25ee24f84b908d5 0x23825f5c3c90d35 0x2964213852f0a06) (w 0x2b3e5678b7c97db 0x2d1a5f7c09f0935 0x9425f8c545070a 0x2fd61ef8bf387b6)))) (q (q (q (w 0x2fde0ba81790d91 0xf341fb83430d31 0x5dc0bd86c68687 0x16ac2d3841497f3) (w 0x2ff62c28b3097f7 0x2ffe1e0837f07ed 0x300617782f10491 0xee4601c3470779)) (q (w 0x7c16f8bcc980b 0x2f362c28aba85bf 0x301e28685030c79 0xb9a604c09105d1) (w 0x27c24f4c0b8606 0x303e28184ee981b 0x3046514827105d5 0x7a2524c50b1491))) (q (q (w 0x1712609c183043e 0xa5c1284c158afa 0x306607689a2982f 0x15924e5c5031395) (w 0x123a60dc5c5129a 0x745314c1d8f2e 0x7a41db83b901d6 0xf9c1f24a6383ce)) (q (w 0x307e188825087cb 0x6a610c335076d 0x308e06580cf051a 0x30960e780e303a5) (w 0x34c14a8453155d 0xcac32a863e984f 0x7ac010852e9853 0x30b612e82e49857))))) (q (q (q (q (w 0xed24cac3d71329 0x1ca617c3b901de 0x1ce0e581cd0592 0x1052618c17103b5) (w 0x14c0044c33883a 0x1f2a61bc0e9186b 0x1bde1bc86f70aae 0xf60af82910079)) (q (w 0x15d20afc20d0fb1 0x125c24f880d00a6 0x2940044c3988ca 0x2f842974c3b813e) (w 0x175c3224c3d8a56 0x1c4638882d8987f 0x3106099819303d9 0xb14621c34707dd))) (q (q (w 0x311e5e2852e988b 0x2e2a624c0eb0011 0x312e2bd85790a0a 0x191431e834b066d) (w 0x27de4fb849c989b 0x16450d4c4f8976 0x1bf637e849c98a3 0x28e24dbc133136d)) (q (w 0x139c3224c5389d2 0x18f41a5864498ab 0xabc5084c5789ce 0x315c19b86449423) (w 0x5742af4c5989ce 0x3176152833898b7 0xdca62fc2651435 0x11046254c6184ce)))) (q (q (q (w 0x31964e6883698c7 0x12ea186c30d0481 0xa1402e8271084a 0x12ee05382e905ce) (w 0x126c212805d1821 0x2745da4c67893a 0x17cc144826c976b 0x8543e44c698bd6)) (q (w 0x2409c81ea98d7 0xf1410583f898db 0x1bde37b881c98df 0x109c52c85030a5d) (w 0x221c26287ac98e3 0x79a639c2f505e6 0x113c2f84c758266 0x31e621285f298ef))) (q (q (w 0x318e24f8c630935 0x105263dc19703d1 0x10946344c7d883e 0x9341428a4498ff) (w 0x203a522cb6d04de 0x11fc26a4c8185ea 0x321617a8b0e9907 0x109452386fd1561)) (q (w 0x233e46782d48dfb 0x17c2643c4610935 0x28f420a4c89884a 0x322e15e82a6947b) (w 0x28da351c6a31701 0x28de298852d0042 0x2e06522801f16d9 0x323600f80210be5)))))) (q (q (q (q (q (w 0x14b2647c41f0a5d 0x24745db4c918abe 0xbcc5be4bb7881e 0x13c428285789927) (w 0x1c0a14c95960a 0x285c0f64c978006 0xdb409b8c489933 0x14142784c9b86e6)) (q (w 0x327e2328c62993b 0x1902650c2551105 0x17f42f64ca381da 0x329e235849e994b) (w 0x942654c6310bb1 0x1c1412b4cab859e 0x19443bd46c18d82 0x1ec042879c8e0b))) (q (q (w 0x1fec03b87a6995b 0x12ac3124cad995a 0x3286650881c995f 0x30762538c1d0b91) (w 0x1e92658c3d10fcd 0x32ce42387f90402 0x20b43fd816f0fc1 0x32de2c785c4996b)) (q (w 0x219a65cc11313a1 0x1a4a65dc81b0ce2 0x1fe2224c4490896 0xef265ec841010a) (w 0x2840f54cbf8332 0x14c5924cc1824a 0x28b2592c2e705ca 0x24dc0f44a2d8136)))) (q (q (q (w 0x330e14f8250926f 0x2c92662c92b0771 0xa7c663c3b9185e 0x14142794cc984a2) (w 0x4ac1ba4ccb8ada 0x1e1448d4ccd84ca 0x5740f54ccf8c7e 0x10a40144cd1966a)) (q (w 0x33565a5842c99a7 0xb9266bc34d0769 0x1dc266cc28b050a 0x31441754cdb8442) (w 0x337628284ee98a3 0x7b266fc0ef06e9 0x289c1dc4ce18142 0x17642f74ce3853e))) (q (q (w 0x335e1a28cd699cb 0x339e145828505c5 0x33a625484b310bd 0x33ae2c185850fe5) (w 0x3342676c48d146d 0xe4c1284cd1824e 0x33c614f880e99df 0x1eea679c4e7034d)) (q (w 0x1f2267ac7f10a8a 0x17b267bc87f0a8a 0x7c4924cf98bb2 0xa42a9803c924b) (w 0x1a2431e403d8a5e 0x28450d4cfb8a5a 0x28ae51581ec99fb 0x1f7267eccfd0011))))) (q (q (q (q (w 0x31d267fc8330b0a 0x13ac51c4d0182fe 0x31d60c88c749a07 0x34165268027188d) (w 0xdd2670c13919c1 0x1a445cb4d0784ca 0x2245804d09978e 0x846238cec9603)) (q (w 0x6540cc80090146 0x34360cc83b89a17 0x3242687c0ad03d9 0x3246207841309e6) (w 0x34461c6838704a1 0x33ac3f2858f1101 0x344e6038afe99d7 0x9421d9c2a90765))) (q (q (w 0x345e1458d15857a 0x2c4a5a9ca0916a5 0x10442dd4b138c8e 0x33ac4f64d19881e) (w 0x3084078864093db 0x14b456c813e99d7 0x96e12d8c089a37 0x347626384c90829)) (q (w 0x347e00e802305d1 0xc24690c30304a1 0x10f4006802a9a47 0x134420784d2801b) (w 0x133620984cc8057 0x171a268c0930011 0x15415544d3894e 0x92c66c8d2585d2)))) (q (q (q (w 0x67a693c28b050a 0x63c2bb4d2980b6 0x2cec002842e9a57 0x113c3064d2d89e6) (w 0x34c634882931a5f 0x17b2699c5830ffd 0x18043174d358c0a 0x18be34683728c03)) (q (w 0x2269bc05b0351 0x14f43e54d39826e 0x14ec4454d3b8a72 0x1f1a69dcd3b0faa) (w 0x1ef269ec8690a8a 0x337c5eb4d3f8a8a 0x3cc19d4cdf8262 0xb9a6a0c34b0c72))) (q (q (w 0x350e225860b0c56 0x35162088413099d 0x34f669d8d3d10e5 0x2b726a3c1350011) (w 0x1f3a6a4c52b088a 0x21b46a5c8850a76 0x353e02a82e49a9b 0xdcc1b680eb0675)) (q (w 0x319e04f8c669aa3 0xba26a7cd4f05d1 0x24526a9c28f0512 0x11ac4564d55931a) (w 0x7c45c44d57881e 0x275e04d89d69713 0xedc1dc82a51891 0x15f42bb89ec9ab3))))))) (q (q (q (q (q (q (w 0x357622380389ab7 0x357e2978169004e 0x24343ce82171001 0x208c2538816921b) (w 0xf1410789549ac3 0x29262a68a4892ab 0x1a8a4e5c5251395 0x3c466546a38a22)) (q (w 0x32ce4868cb29997 0x299a006c2790019 0x49466d42798b9a 0x299e09e8d06824b) (w 0x2dba1f8c3f10ded 0xc25d46f7800a 0x2dbe0018c668977 0x33b2159c20f0565))) (q (q (w 0x2ac44d14c67803a 0x2bc00180b099b7 0x2c619a8cea815f 0x2fc262ec00718b9) (w 0x29c6274bf1842a 0x35e0b980d6989f 0x11aa161c2c30c35 0x18fa2b7c05b0ade)) (q (w 0x2cba30dc7850cba 0x140cf4b2f803a 0x354c128419f8006 0x33b649c85c499d7) (w 0x341e43284a90f71 0xdba6b1c3e71a21 0x10bc2974d65868e 0x349669282e49acf)))) (q (q (q (w 0x2f5a5c1c38b1705 0xccc1ba4d6982fe 0x355c2184d6b8262 0x17435f4d57989e) (w 0x35be10487de9adb 0x18326b8c0591649 0x22aa6b9c5ed1696 0x2f5a2fbc8970bee)) (q (w 0x7a25acc13116b2 0x26c5254d758302 0x35de5ac80089497 0x17ea6bcc12703cd) (w 0x99400447078e0e 0x12ac42c4d7b9936 0x25448944ab8f5a 0x35fe04f80089afb))) (q (q (w 0x17ca6c0c3270bb1 0x18ec2bd4cd599aa 0x160c4294d838bb2 0x361e07481a09b0b) (w 0xea6c4cd4f0011 0x61c0044d8b88a6 0x1c07483b29b1b 0x27943b283b68767)) (q (w 0xdba1eac3d5049e 0xcc466749e5825e 0x186c13085d69b1f 0x364e1988b5f1b23) (w 0x2d7a6cac5ab14ad 0x22726cbcb910506 0x2e2324c89b0c92 0xc8c128476f8ede))))) (q (q (q (q (w 0x366e283865a9b33 0x2b626cec4e70c79 0x4443644d9f89ce 0x368e0c785789b43) (w 0xef41dc83df1b31 0x369e19883b49b4b 0xcc45af802306dd 0x97c6cc836e9b53)) (q (w 0x7461b4dab8046 0x14c42218a4e986f 0x299c6a34a4f8a5a 0x175c21585f09a8f) (w 0x7c00e83729b5b 0xcc4191865a9b5f 0xef40298a268cb7 0xf745b14db1876a))) (q (q (w 0x36ce6d7800896c7 0xdba6dac2f70f39 0x99c1b64db7826a 0xdcc1308d989b73) (w 0x2c4c34c4dbb86de 0x4ec6304b138ace 0x335c66c82509b7b 0x37061ee83b69b7f)) (q (w 0x290a5d0cba10ef5 0x226e1c05900ba 0xa7c6174bc7978e 0x3716192836c985f) (w 0x24046e3c16f0fc9 0x5bc3f54dc983b6 0x37243788715074e 0x371e0be8dc69b97)))) (q (q (q (w 0x9c600482711a9d 0x1f1e08d81130f8d 0x1fac10682090f31 0x373e2a2889c9b9b) (w 0x37460b9817d0fb1 0x20ba6e9c1710fb9 0x37563e087f7022a 0x1f1c3df81151031)) (q (w 0x266c16b47c7900a 0x2a5452785769337 0x113c2d44dd789ce 0x11946a44445888a) (w 0x19042f180eb0012 0x14443c18d9f0b52 0x290c2228415175e 0x139c2bb8a951bae))) (q (q (w 0x134c04288c6888b 0x376617983f89a93 0x376e6c786870ef5 0x79a6eec50d1235) (w 0xfe26efc1e9003a 0x7ec1fb4de185ea 0x24941ba4de386f2 0xdba492c13706de)) (q (w 0x328a6f2c3331946 0x9ec2fd4ca39892 0x2144ed427b8bbe 0x37a63a98b2a9bcf) (w 0x7340e4806f0b65 0xbcc03b89d09bd7 0x113405e80389bdb 0x1540258caa817b)))))) (q (q (q (q (q (w 0x28c43cf884c9957 0x227c48c884a8f3f 0x37be14583169233 0x33c065828d062d) (w 0xf5c1518da69be3 0x37d619886409be7 0x3cc6fbc0eb0a59 0x297e1278a5e9bf3)) (q (w 0x37ee16682c7019d 0x203a6fec57d039d 0x1dc0ed4dff9452 0x2d646bd4e0182fa) (w 0x16243954e039496 0xf3e1e683ce9c0b 0x2aa2703c335170d 0xc1c1284e0980b2))) (q (q (w 0x162439a4e0b8602 0x191c5dd4e0d8b1a 0x15062a08ac69777 0xdca563c58d1c09) (w 0x383e1358e058256 0x3622708c6311aa1 0x384e63082671a3e 0x95a13fc27f0e0d)) (q (w 0x4616a82d70022 0x95e0c38329076d 0x384c63080eb06d9 0x35cc14782930653) (w 0x36c2383c8df04ce 0x5fc4c94db1854a 0x1b0c37d80109327 0x1bee2768a248023)))) (q (q (q (w 0x7a2512c09313e1 0x11dc30a4e13812a 0x25ce04589728c2b 0xb9a70ac5830b8d) (w 0x323466a4e17813e 0x386e3648e0c9c33 0x2daa70ec1250011 0x2dae31485ed0506)) (q (w 0xba270fc0a51435 0x29c2710cdaf04ca 0x388e0048a718302 0x33b2712c46517c1) (w 0x1a6450187950cfe 0x19e433b8b468f2b 0x119424d46778f2a 0x331a3cac08d0cf3))) (q (q (w 0x1af2501c401080e 0x97469a4b4782f2 0x19143c284ee998f 0x1e444dd8b129a6b) (w 0x389e03a82e89627 0x1af270ac4b31c29 0xcc5fd41198232 0x3c21c872c9c53)) (q (w 0x11d4020850101aa 0x7642e285c70d32 0x1e3c0d781ad03b6 0x1c4c37586cf1272) (w 0x5bc2c783a70e32 0x160c5a840418792 0x16145ef40d582fa 0xfdc1ad83a688eb))))) (q (q (q (q (w 0x22b4641849a8e5b 0x38ae37c89009907 0x1b0c0bac175168d 0x45e08b8118968f) (w 0x206040807d0d8d 0x2c4a08cc8f705ad 0xdba363c58302fa 0x25943634e2d999e)) (q (w 0x91c30946c782fa 0x1a6423984fd0efe 0x1c8c21c87910d36 0xf1c1fc8be909b2) (w 0x43455342478b06 0xca6133832888e7 0x223bfc65f10e1 0xa4c57548718242))) (q (q (w 0x38be009817495d7 0xd1e1a3834d06d9 0x3542718c0851201 0x14e444e4e3384b2) (w 0x198c33488a69c6b 0x22ac2c1887e9c6f 0x38ee30d889a9c73 0x2d5271ec8c70b91)) (q (w 0xafc1f74b55854a 0xef271fc3b7077a 0x23dc16d4e419256 0xcc444d48f783ba) (w 0x391658986f09c87 0x203a723c0a505d1 0x33ac4074ccd999a 0x3926174880e99d7)))) (q (q (q (w 0x203a725cb25101d 0x147c5694e4d85ca 0x2c82569cabb0b8a 0x2b4e56985190a3a) (w 0x2292590c6711041 0x27c5144e4f8966 0x394e2c186989ca3 0x1f8272ac0771251)) (q (w 0x24ac4074e5787a2 0x396e671880e9cb3 0x395272ec0a505d5 0x19541284e5585e6) (w 0x33a667487b09cbf 0x2a4a730c4530071 0x18142f84a9382e2 0x19c4336881e9cc7))) (q (q (w 0x160c25488569ccb 0xb9a733c5c50b92 0x1efa734c29f0602 0x1f0a1a0ca1f0682) (w 0x1f3a50fca1f1466 0x27244074a3386f2 0x39b604281dc9cd7 0x16145494e6f822a)) (q (w 0x39c6253885c9527 0x39ce179807b1429 0x2b7a490c9210de9 0x1d8c2694adf85ea) (w 0xbd465e476395be 0x129c5e784d29ceb 0x1ee42c187aa979f 0x34ce699880a9cef))))))))) (q (q (q (q (q (q (q (q (w 0x39e63f683d11149 0x21f273dc1db1009 0x23ca73ec7ed02e2 0x3a062698e7f9276) (w 0x2b4a741c26b1291 0x1dc3d84ad382fa 0x215c0b987e09d0b 0x35461308d509d0f)) (q (w 0xdca700ce010f61 0xb641fd825306ee 0xfe416983a89d13 0x1fc2169c7270e32) (w 0x942745c7db0cca 0x9ac0044dc19b82 0x37066cc8dc09d1b 0x4ac049826b19a5))) (q (q (w 0x1dfc4394cd3805a 0xfdc4798e788eff 0x33b6676870e90e7 0x1fba747c3cf1c19) (w 0x140d44e918b1e 0x1bc0e54e938006 0x3a5e2ae816a9d2b 0x58274cc6691135)) (q (w 0xa1c1b9416181fe 0x3a762c18ad29d37 0x3a7e1ae835f1bcd 0x1b4e39083630da5) (w 0x2182750c003085d 0xe4c5c24ea38cbe 0x1c54390872c970b 0x2792396c6f1115e)))) (q (q (q (w 0x32a752c389064e 0xa142f64ea780c6 0x83c10b879a9d53 0x3ab60c88e8c9d57) (w 0x175a3bfce370efd 0x11642b34e379d1a 0xbd444c44598ad2 0x3ac625388989d5f)) (q (w 0x2c844364eb390ba 0x25d64ba88749d6b 0x3994435866f1031 0x399626988a29033) (w 0x278443586691125 0x2024330880290d7 0x3ade10787e093c3 0x21ea75cc0331d4d))) (q (q (w 0x3af644f8ebb8b06 0x3afe1f582c90395 0x3a6e1c98e9b02d1 0x1f7a760c6090829) (w 0x199c40f4ec383ee 0x5bc0ed481f8cd6 0x2082763c1f71d8b 0x1aa444c4ec98cd6)) (q (w 0x20dc70088049d97 0x1fac0428ec69c03 0x3b1e41b885d100a 0x1f9404281f71b91) (w 0x3b3641888570ffe 0x3b3e2c289411861 0x3b4643f86651035 0x1e6a769c2010f61))))) (q (q (q (q (w 0x1ec276ac1f70402 0x201a76bc89905ee 0xb640ed8db59b6a 0x3b1a76cc9710df2) (w 0x30c47664ec7918a 0x3b6e2f885d69863 0x3b7641486651155 0x279271ace3510d9)) (q (w 0x1e725a4c12f1692 0x226a0afced502be 0x2143fb4ed58cbe 0x199c4474edf905a) (w 0x217c17b87a69dc3 0x3b960fb8aac9dc7 0x1f72773c6650f6d 0x3ba66e48c319862))) (q (q (w 0x3bae40986651079 0x1f9a776c253052d 0x198c4314eef83e6 0x3806700887a9de3) (w 0x2132779c1f70fd5 0x1f0a77ac7d1042a 0x1ef277bc20303fa 0x1ef277cc203042a)) (q (w 0x1f143e487c11c62 0x208c33288a29df7 0x1efc33787cc9dfb 0x21fc54987f08f7f) (w 0x3c066c3836e9dff 0x3c0e0fe81f70f75 0x3c0c3de82090fb1 0x1f142a288629e07)))) (q (q (q (w 0x1e8c71887aa9e0b 0xb642fc86c09e0f 0x21f22fcc2f70c4a 0x17e2360c8391c62) (w 0x151441e45f98cc2 0x3c1477d8e311e13 0x15143cc4efb99ee 0x171c78284a90f6e)) (q (w 0x1b7c0a44f0b8b8a 0x1ec3d841498df2 0x1f5c2a288aa9e1b 0x1fdc76f8c309e1f) (w 0x3c2678487c09863 0x2192788c58f0fe1 0x341a789c7e10b1e 0x3c562e485c50b06))) (q (q (w 0x3c5e452858f0fd9 0x3c6678585831e1d 0x3c6e3eb853b10e9 0x3c52788cf111155) (w 0x129c45c4f159e32 0x16fc2e285c71e0a 0x80410987bc9e33 0x1e740fe87989e3b)) (q (w 0x3bc442a4f1d9e3a 0x3c7e331886c9de3 0x19b443c4f21913a 0x19b444b4f2390ce) (w 0x14ec3e6487590ea 0x21fc33188668f9b 0x1fc433187e290cf 0x3c9e1b28d729e4b)))))) (q (q (q (q (q (w 0x84c3e485830fad 0x198c4514f299cee 0x8243f64f2b90de 0x198442d42098fa2) (w 0x144c0834f2d90c6 0x2a9a797c1c9039e 0x1022798c5831522 0x1dfa799c2330622)) (q (w 0x1acc44e4f358d66 0x215a79cc6631e6f 0x38f2798c82d1e62 0x29ca79dccad19d2) (w 0x1acc6c94f3d803a 0x14c40138a389e7f 0x231478c4f4186e6 0x15cc0b6857d03b2))) (q (q (w 0x142c2de4f438af6 0x16fc2998f3b0466 0x295479d88bf0196 0x144299850d153e) (w 0x3d0c2d4846300ae 0x190408685e90012 0xdbc6db836d0c8a 0x2956273848d0b7e)) (q (w 0x7740ec80851969 0x107c3b38b650df2 0x15f41b585f11e32 0x16c54f8dd7088a) (w 0x12340048f4308c6 0x344a65ac33309ce 0xdcc54285310bd2 0x139c52a8cb5021a)))) (q (q (q (w 0x143456e4a558d66 0x367457f8cb58822 0x1acc2738a550bae 0x295679c86b710da) (w 0x157a7a1c14703fa 0x32d448d4f45980e 0x33a43808f2c996b 0x143c0e9806d195a)) (q (w 0x67c210855f16ca 0x2a146eb85311472 0x32d4320825106ce 0x2a7a0cfc4e70b7e) (w 0x3d1e48d84130a22 0x15cc1678483149d 0x375c6e1805b009a 0x94419983670012))) (q (q (w 0x67c2468f470c82 0x101420183fd09ce 0x3d0c1c3839110da 0x3ce40fe81470d6e) (w 0x120e79c886c833f 0x51c0cf838d14a9 0x30e4004419f83fa 0x2ac42128b09026a)) (q (w 0x312462a4a55891a 0x245c3c18d9f138a 0x29542eb8aff180e 0x67c43684e70d66) (w 0x2a9c766419f9e72 0x3c643b386f91862 0x1b0252ac5bf13da 0xb64618cf0705ee))))) (q (q (q (q (w 0x17243b389710df2 0x30e66568ce91e5a 0x252c77481d71d99 0x3c643b3875d0df2) (w 0x75e2df89ed14aa 0x1d742e48f1519ed 0x32b467481db115e 0x7440e9816d0466)) (q (w 0x3c3c06a8cf69d9b 0x2c0c7964ee99e12 0x399a7a1ccad19d2 0x3c5473b888119ee) (w 0x2b2444e4e679e16 0x16fc4f688af0eba 0x3c2e2488ee29593 0x3c561888233155d))) (q (q (w 0x231e65688c71ccd 0x3cc64328f051e61 0x379c17683e50811 0x94c46382331e62) (w 0x3d261b7836d021a 0x32b46748f0b05b1 0x25c43a084171e2a 0x103c3b3875d11aa)) (q (w 0x15f42d9847f1e32 0x9ac00480691d9a 0x41c6b983e704a6 0x3d24193863b04a2) (w 0x21b427084eb0b7e 0x1acc26b81d71e72 0x51c0fe819f0d6e 0x1b44698c269e17)))) (q (q (q (w 0x43429488c70be2 0x103c2d94f1586ea 0x14bc034855f1d9a 0x9ac1b485e90012) (w 0x41c2df8ccf1e2a 0x3b3627584e1070e 0x944766863b1e4d 0xe1c202840307fa)) (q (w 0x51c26b81d71e16 0x7f479c819f10da 0x2952766c6b30d6e 0x3c2e1b7810d1e92) (w 0x14c21f3c3e71e65 0x3c9e1b98f158bd2 0x1adc52a83e7118d 0x107c7a24f338d66))) (q (q (w 0x434298852d1e4e 0x3c2c19382511e66 0x3c2e35986b70b7e 0x43465580d1118d) (w 0x132c3c0852d0012 0x104c286803b0c2e 0x16fc320891b0822 0x38ac42b4f27891a)) (q (w 0x399c3808767105a 0x32ac0688cad19d2 0x157c20986170996 0x14c4296841f0036) (w 0x3c9c19983670012 0xe1c202840307fa 0x16fc766848d1e16 0x3ce40cf886d028e))))))) (q (q (q (q (q (q (w 0x32ae35986b703fa 0x38ae41a86611079 0x1be41298efb1871 0x399c086876706e6) (w 0x75c12883e71e66 0x1adc35981fd028e 0x9440868f329873 0xc9c61c84d71e82)) (q (w 0x21b40a382d115c6 0x32ac0fe8f39033e 0x3b362eb8cce9873 0x123c02485f91139) (w 0x27ac0ed86c11e0e 0x4444b886f90e82 0x1d9c3ae8761021e 0x33a473388c71e5a))) (q (q (w 0x1260fe8147195a 0x16cc23f8dfb059d 0x74c0d4805900a6 0x41c024806d1bd6) (w 0x13ac27081d704a2 0x51c2df835909ae 0x7f479c819f10da 0xe1c65586b30d6e)) (q (w 0x30e41fe8403080a 0x104c26580d08093 0x1084299855f1e86 0x14c429684170036) (w 0x19041b38a39146e 0x10142018049196a 0x1adc3598cab1872 0x3ce443681470b7e)))) (q (q (q (w 0x14a42f9404983fa 0x17e6286864280db 0x309a036c63b00d9 0x149c2e485f10942) (w 0x1b1c41c46c18a66 0x124425388a510fa 0x1b4360852b082e 0xefc38a87430eba)) (q (w 0x102437886f5115e 0x18c042823303ba 0x3cc452a8c490626 0x2b9c35b86b3118e) (w 0x9841b9813d021a 0x175c30d46c1871a 0x160c4a94a37849a 0x309e0b683a7107e))) (q (q (w 0x1044270850f15b9 0xefc61381cb020e 0x15f411980630812 0xc7c35b8f1914aa) (w 0x22bc38a875d146e 0xc4c04281dd0de2 0x4d44638f310012 0xe34126810d027a)) (q (w 0x3b8a463c6b30d82 0x25c437c82d91862 0x28de6568e670ece 0x34c48e88bf1acd) (w 0x75c51b823300c6 0x135c27080090d6e 0x94c143825f0506 0xdbc1b98f410666))))) (q (q (q (q (w 0x1b041c685bf118e 0x51c43680490d66 0x1260cf8f3903fa 0x171473b8ebb1c9d) (w 0x3a140ee41d78b92 0x1b060eb87670df2 0x231e41f817d1101 0x1b060fe8dcf0d81)) (q (w 0x28de7848ee519e9 0x278c51b86611dfd 0x227a51bcac903b2 0x128441b887b01aa) (w 0x234c4e14a55893a 0x228a564c4250be2 0x17242dc88cb0cc2 0x22e470a87b6984f))) (q (q (w 0x16fc787854519ee 0x43436048b9828e 0x30c635986b7033e 0x1384320850d1611) (w 0x127423c84bf082a 0x1094004808d148e 0x17c46978b089873 0x109461c836b00da)) (q (w 0x322036c135027a 0xec18882cf0802 0x14425f82510c2e 0x127c24e847900ba) (w 0x227261cc08d0d6e 0x12845a889e30cc2 0xf9c03289ed019a 0x30e400d82510622)))) (q (q (q (w 0x2b8c1938009011a 0x1adc3598c3100da 0xb44086813d026a 0x21b40fe81470b7e) (w 0x278e79c819f0092 0x18ec618cbcb0a5d 0x1272655cab1084a 0x36bc6388c3d117e)) (q (w 0x32ac1378003084e 0xdbc1b986b70d66 0x16fc168886d13c6 0x22fe0248f39028e) (w 0x28da4f1c47f0b65 0x75a51bc1fd028e 0x1be470041d79172 0x67c0fe81d70ece))) (q (q (w 0x22e6471889c83af 0xec55284510a5d 0x2a9656485d688a3 0x234032801b0191) (w 0x2c9c0048aa51872 0xda409e8135199e 0x1adc1c3814706ce 0x2a961c88403080a)) (q (w 0x22fc35b839103ad 0x23403280c89593 0x2fb2593c00908a2 0x9445938c398126) (w 0x22593c1470666 0x9ac0468cb589d6 0x38b42eb86fd1562 0x2a945648b2706ea)))))) (q (q (q (q (q (w 0xe4443684050806 0x3ce416888bf070e 0x5f43d148bf8092 0x7740ec80770f56) (w 0x2b26209855e954b 0x2b9e1268d9115cd 0x2340fe842514a9 0x17a52ac10d0d82)) (q (w 0x2b0c295816d092a 0xd477484e1180e 0x33c06484a10972 0x175c51b823300c6) (w 0x1b04189808d14aa 0x43409e81350012 0x1240cf81fd028e 0x92c1538f3910da))) (q (q (w 0x22fc35982d10d6e 0x105425c8c86806b 0x175c0eb8917011a 0x32ac5db825f0012) (w 0x2b9c01a833306e6 0xe3435b886d0d66 0x3ce40cf8049117e 0x9ac65a8530806b)) (q (w 0x37cc58c8a730bd2 0x1acc30d85d704a2 0x12619883d510da 0xf54024838d1e7d) (w 0x3ce416880350662 0x197c3308892806b 0x67e74888a88093 0x22720ebcc7910d9)))) (q (q (q (w 0x19843db40498092 0x1d742e48c271196 0x197c3db4495915e 0x121a3dac7b50d83) (w 0x1043f84893818e 0x228245fc83d1156 0x129c7894a378cbe 0x307252ac5c50b92)) (q (w 0x10946184b27810a 0x28dc2538ea2980f 0x2147514c1d8b92 0x30743b386f903ba) (w 0x1934712895c983b 0x2f2c46a88d31612 0x234e6b98425172e 0x227446985451839))) (q (q (w 0x12408681fd0bb2 0x3ce443686b7006a 0x10cc20c48d58d66 0x15e43f8873916ca) (w 0x21fc0b6816f17ee 0x38c40ed84910222 0x1d7437c874103ba 0x2c9c2e484550ece)) (q (w 0x2f2e0fe8085094e 0x162435e84a5130d 0x11c623888a510be 0x129c2588e1b10c9) (w 0x11c62e285c908e2 0x1172613c65f1151 0x1ce439f84190816 0x129c5938e310922))))) (q (q (q (q (w 0x20ec43086c9010a 0x1be43a08a370cbe 0x102e23887670eba 0x34222ece8d16d9) (w 0x1146202840308a2 0x20f44518bcb10c5 0x7341ff80d088e3 0x14c46ad801b0466)) (q (w 0xdbc07980ef01ca 0x15f42508ce908a2 0x1adc2df85c50b92 0xb6c02381da8037) (w 0x6c3b389710df2 0xfc03e845d0166 0x307408781110816 0x23540fe814708e2))) (q (q (w 0xb442ed8f3910da 0x17646b9826b04a6 0x373c35b86b3006a 0x1adc01a85d9180e) (w 0x23543598f3910da 0x1acc01a80488037 0x354200dc01b00fb 0x1acc02440b3849a)) (q (w 0xd400d838d0166 0x102e2a28f368037 0x114604284a71c79 0x17ba22ec32307a9) (w 0x242158b4f1a62 0xee419783650546 0x3a8c4314471876e 0x9441eb864a8a8b)))) (q (q (q (w 0x176422e8d7306d6 0x117609a813d05a2 0x5b414c8a791b75 0x1d9c4b88ed905b6) (w 0x94c6568ce90b92 0x324430b464b86e6 0x19453c82cf033a 0x9441eb83110546)) (q (w 0xcbc13580090c96 0x16fc1b783730646 0xc4651b88a280cb 0x76c0b685d908e1) (w 0x129c2e487670df2 0x9442a280850622 0x1174032838707fa 0x6c35b86b310da))) (q (q (w 0x51c0fe8f39006a 0x21b42ec88d280cb 0x21b42ec8c0688bb 0x3ce4359806508ba) (w 0x19603e86b7006a 0x1f62a284a70621 0x39b222ec65f1145 0x29543b385450df2)) (q (w 0x199c44844718622 0x218239cc8a10c97 0x226a39fc85b0cce 0x8cc20448619dc2) (w 0x3cec189847107b2 0x11c62ec8c788467 0x9846dd810d0466 0x21b4024838d0496)))))))) (q (q (q (q (q (q (q (w 0x6c03286b71e72 0x6e01a86b303fa 0x6a01ac4250a5d 0x5f442b401b8816) (w 0x7740ec80851dbe 0x14c4221855e80cb 0x109447042338a5a 0x228667f88308817)) (q (w 0x6e40286ad0035 0x1b60368cab06dd 0x1f3a46ac5d71b1d 0x149c53f4a378036) (w 0xbdc4ce4a79804a 0x102593c0770b72 0x4bc78f4bcb863e 0x94c5938898983b))) (q (q (w 0x1adc3d88c1d06e6 0x10602087ec964f 0x1acc51b8b271139 0x9447528f20964f) (w 0x30c63598a37183b 0xc7c0208ec714a9 0x198c43689e500da 0x1acc1f386b7113a)) (q (w 0x20dc51b8b271862 0x3a941284041913e 0xf9c60e406d90da 0x1040fb8ed30fd6) (w 0x1022020c6b3146e 0x4bc79043ed87da 0x28dc020826106e6 0x5c441840418d66)))) (q (q (q (w 0x2f2c3f74a558fba 0x1dfc32f89e51076 0x1f4c32f87d48fdf 0x197c3f788a88fa7) (w 0x279418f88be8fdf 0x18923f7c77f0fde 0x1d143ba849116ba 0x129c16c870f1182)) (q (w 0x4bc6038545010a 0x1024176877f0622 0x2cc2ec8d7304a6 0x1f4c05983e5045e) (w 0x1adc00d80410d66 0x1acc3e987ef0623 0xc44779801b0082 0xc460978d5e8083))) (q (q (w 0x5946fc80ff0675 0x59a1f2c12f13ca 0x1d1619d80390692 0x14b40b2850913a5) (w 0x2d223e9c12f13ca 0xc4420f822f0072 0xdcc29784e104c2 0x21b40978b770a5a)) (q (w 0x14cc44e85390f9e 0x227429c806c8073 0x4bc71a406d87ce 0x8dc299806d170a) (w 0x8be3e98e3480db 0xe451b823700da 0x1acc02085330036 0x107c07987448073))))) (q (q (q (q (w 0x27945bb852f0a5a 0x1f3c29c886d025e 0x1b60598533113a 0x8dc29983e51c69) (w 0x1b43e78237045e 0x10429986b30072 0x178424840398036 0x1dd44b8874105b2)) (q (w 0x9c13740418efa 0x1fc40fb88be80db 0x92c18983ec845f 0x1acc45c4237849a) (w 0x1f3a01cc8050072 0x1ab400d8039071e 0xe617b8bd08037 0xc465568aa70fc9))) (q (q (w 0x2e42189cdf304a1 0xeda1f2c33115ce 0xc4c00443e79b1a 0xc4e1988ae707aa) (w 0xf56130828f0bd9 0x279c70783131da9 0x6c1688675071e 0xb5a1f6ca371e6e)) (q (w 0x19d41f245e1923e 0x6c51b8049071e 0x3cdc33a83ed05a2 0x19b4436401b8d5a) (w 0xc0d343e5911e 0x3c4432f819e87db 0x1d1609d8f20833f 0x1fbe3e8853b10dd)))) (q (q (q (w 0x20ee3cd84b30fd9 0x1f8a454c1811301 0x20ba3f1c7e90cda 0x22923f4c7c10a76) (w 0x1a62417c7b90072 0x1e443f583c90c92 0x20dc0cf85c50ebe 0x309c455419f9b9a)) (q (w 0x6046d9419f833e 0x1d14324c1e703d6 0x1acc00d8b17043a 0x22942fb882e917f) (w 0x21ec0b68dd68bef 0x1fac1e48731074e 0x1b441b7831f106e 0x33a42e48767113e))) (q (q (w 0x120c09d836f1956 0x22fc6e6801b0d66 0x2324398482f8d6e 0xc7c6558cf71cce) (w 0x34f409d836f150a 0x14cc7878cf51e12 0x1adc00d85bf105e 0x22e445f8dcd0d66)) (q (w 0x4ec32447318d66 0x6c10e84831ad2 0x1ed403d89b8905f 0x105c6748f051e32) (w 0x163c09d852f180e 0x14cc7878cf51a7a 0x20bc6e685d9033e 0x1acc35b801b0b7e)))))) (q (q (q (q (q (w 0x1cc435980490e62 0x2c5c69c8648833f 0x1cc61138a710c93 0x326a3dac08918f5) (w 0x7aa417c00904d6 0x2c5c41780890e8a 0x1acc0cf801b044e 0x23260448a50917f)) (q (w 0x23fa48fc1370ee1 0x22fc13783730276 0xb4439882370d66 0x6c0cf8227123e) (w 0x1cc648f8e22846f 0x22fe580813b03d5 0x8dc5ac86b30efe 0x67e0cf801b044e))) (q (q (w 0x7ac0298b591b65 0x88c093823783ce 0x279e0298d769303 0x67e00d8981033d) (w 0x8744c0cd690011 0x358c7974a378036 0xe1c0c081e90096 0x294610e8d69071e)) (q (w 0x2aec573c66110fd 0x17de2fb8ebb111e 0x159c573cae710f1 0x170c593c75d1296) (w 0x18ec2f585f71e52 0x2cbc2998d3109ae 0x1adc6748f210a5e 0x61400f802106ea)))) (q (q (q (w 0x1c6c0f381eb02da 0x8745288a37026e 0x67c1c8838f0036 0x8cc2f485f8843b) (w 0x27437e45f78a62 0x28de0cb8dd68bf3 0x3d1a528c63b0bdd 0x2d262738d9d14b2)) (q (w 0x3c825aec405033d 0x225c2c19f0722 0x2f2e02980ad1792 0x2f2c0028cf30919) (w 0x4ec0f381eb00a6 0x87400d82d1170a 0x9bc66f4bd196ba 0x139c5974c1d800a))) (q (q (w 0x14c0d38009184f 0xf9409d81e703d6 0x8745ae8bd1183a 0x67c1c6801b05a2) (w 0x33c226803a843b 0x17dc66f4bd18192 0x22fc19984eb0f02 0xe3c2df8b850276)) (q (w 0x874113819f0722 0x307c5e845f78036 0x2404481e9009a 0x89c48f85f7183a) (w 0xe1c00d82d1043a 0x8760cf838d071e 0x4ec0f38bcb03d5 0x12c5e98f2e8bef))))) (q (q (q (q (w 0x35a4004818103d2 0x1bdc2fb877e9797 0x67c1c8801b05a2 0x7aa5aecb5d043a) (w 0x2f4e09d8c1d1702 0x67c1c88b5d0091 0x247c5e54b5d843a 0xe443bf4bcb844e)) (q (w 0x151403e84fe983b 0x14c429684170a66 0x27b45e980f11792 0x79c0f589b700ea) (w 0x2f2c5c2813b117e 0x8745ae82270d6e 0xe1c1c78391071a 0x6c2df82d1033e))) (q (q (w 0x67e04e81ec80fb 0x362a10ec47b0add 0x5405e4227852a 0x13fe168879e817b) (w 0x25ca12bc3db04ad 0x8644c9456f8602 0x25ce10d8a708f3f 0x2e821d9c0eb0765)) (q (w 0x1465149938646 0x2d761a68d6494e3 0x37b25c2c1ff1ca9 0x9346c94ba183fe) (w 0x9c612582709797 0x24c20a4c1f90291 0x7dc54942238446 0x7de0fb8ece9263)))) (q (q (q (w 0x7aa266c4110999 0x2a4e63a81e71a16 0xdbc0f08401076d 0x1f479a84050662) (w 0x104c2344bd38036 0x11a64d184f10a0a 0x1acc58b8da90625 0x1f400d82d11e6a)) (q (w 0x2260ecc1d0627 0x37cc5318191124a 0x30741988d1107ae 0x1f400d8bd30626) (w 0x15420083b88627 0xdbc1978daf0012 0x3552200c9150276 0x4ec0f181991a0a))) (q (q (w 0xdbc197840103c7 0x6c202813b06e6 0x311a200c31300fa 0x2a4a492cb2f0042) (w 0xc4c09d807d0802 0x3ab41db44018036 0xe441eb8df311aa 0xcc4539836f1a22)) (q (w 0x1f4189813b0802 0x16143cd401b8036 0x5cc5e6407d8f56 0xe464b980088627) (w 0x1eda1ebc66910d9 0x6a200c7a90cc6 0x11d43f5401b8d5a 0x8de09d82368f53))))))) (q (q (q (q (q (q (w 0x21b200dc01b1109 0x2d6441748d59d32 0x1c6e09b871a9527 0x2226445865f1111) (w 0x35ca5acc6b91109 0x2f4e4078bcd84ce 0x349260ec329101d 0x200260fc25104b2)) (q (w 0x57e0af87ad1dde 0x2c8a618c1f10fcd 0x12cc73b4b23882e 0xe9c58a8bde988f) (w 0x38ca58ac7131296 0xa244694bdf849a 0xa265cb8c79180e 0xf24469c16f074d))) (q (q (w 0x146798b2e980f 0x37743214c7b80a6 0x1e0419985310bd2 0x31ec00484eb19be) (w 0x4ec0f381eb00a6 0x6e00d880e98f7 0xdd24abc95703cd 0x9ac2158d3114a2)) (q (w 0x7ac0048b2f169e 0x8dc6b481e70302 0x323c20a4a518276 0x323e2b3887a990f) (w 0x1d6420a4c919376 0x8dc5288c7a8eb3 0x11ce37c847294a3 0x31ee44186611115)))) (q (q (q (w 0x6a64dc32f1b6d 0x265c511401b8d72 0x24ac5014a23876e 0x24ae20384051c42) (w 0xe3420183871991 0xb741da4a0387fa 0xbfc1828d9906da 0xcbc511836e85ff)) (q (w 0xbfc2048e211256 0xdb4624837285ff 0x265471082591a9e 0x6c50182ff07fe) (w 0xc1612c8d4e85ff 0x1c1c1948d811305 0x1adc45c826706da 0xd9476643ff8036))) (q (q (w 0x6c35680091a9e 0xd9602483ff0806 0x4d4320850d0465 0x102627587810666) (w 0x1ae447f804906ca 0x21e21b2c3ff071e 0x125433089e11202 0x319c29784e70a66)) (q (w 0x1468f8b6d11fe 0x28478e802100ea 0xba40488e2b014a 0xd9400d840304ca) (w 0xffc1c786b705fe 0x3a4c5a488fe892b 0xb0411785d71e5e 0xc7c24a82511012))))) (q (q (q (q (w 0xb945b683750142 0x141328d1f05d2 0xbfc00d86ad06ca 0xe3c2028403070e) (w 0x8be1ff83fd071a 0xe3c35c84091e3d 0x6c1178bcd0bb2 0xb0635b83ff071a)) (q (w 0xdd431d848d1e3d 0x353c16080091a3e 0x2f3420182670bb2 0xffc1c6801b045e) (w 0x6e5ac889d0d6e 0x8be77b8ef90ff1 0x34406680630475 0xb06143826e81a3))) (q (q (w 0xb6a109c2130f49 0x186a17fc2d51cea 0xd9619885d71326 0xe1e1988a6b14e5) (w 0x29b21c6c21b17ad 0x15ca1c7c32f026a 0x394a1fec57711de 0x2db21ffc5830eda)) (q (w 0x2e92201c37501e6 0xf846e04405831a 0x339c5af44958772 0xf84029825104b2) (w 0xa946d383bd07ba 0xa8c6e043dd8662 0x60c5314495892a 0xa641df8a148edb)))) (q (q (q (w 0xeda477c3bd076e 0x62c3ec492b9366 0x233c1fc4983832a 0x26563308848919f) (w 0x1892501c72911e5 0x19f45014a23977a 0xbd42e48a230ece 0x189436688f29407)) (q (w 0x29ae17a867b0cfe 0x21b2109c2130f85 0x14e629985390a5a 0x116a5a4cec30ff1) (w 0x15a62b4856709f2 0x353a5acc12f0f31 0x51c1194bbd85da 0x1b9426e811d09ee))) (q (q (w 0x36c36480010e96 0x1be45538901001e 0x171455d876709ae 0x1b0a000c17d0b7e) (w 0xf0400780870db2 0x134c17e82fb05f2 0xfec1fb8aa71202 0x252c39486f90eba)) (q (w 0x3e0be85670eae 0x1892043c0d70b8d 0x2dfa06bc3fb0cfa 0x80c3ec411d826a) (w 0x212a119cb49041e 0x13de40283c18406 0x19f642082030ff5 0x8ca36cc5a30aed)))))) (q (q (q (q (q (w 0x80c40246e59b1a 0x2d2601980ca8e97 0x742624c3c517e1 0x26c48a4c678692) (w 0x2e1e1998b869947 0x2e9a655c2191af1 0x1aa41b24ba780ba 0x33261e38676996b)) (q (w 0x11cc3b34ce78b06 0xc12239c5c50002 0x138c00443058612 0xc2412c82e499e7) (w 0x1740038c948613 0x2ba2495c92b0772 0x12dc24b4ae981e6 0x16c02986be99eb))) (q (q (w 0x3bc078864499ff 0x85c10a87989a0b 0x8cc0c586e49a17 0x1f7c10687a48dcb) (w 0x13143ca420d9d56 0x1c541e386c68f2b 0xfdc46883a68d8f 0x7aa468c7270e32)) (q (w 0x99470f4d11843e 0x34be6c78da89a4b 0x201469cc1ff0f61 0x356e013852e9aa3) (w 0xdc2492c0051249 0x31e431d85f11a62 0x358e0cb819e9abf 0x12726b2c2a50779)))) (q (q (q (w 0x7ec4024d6780ae 0x360608381d09aef 0x12d40d284e11469 0xccc2758644896b) (w 0x1c0ce8c94946b 0x362e2318572992b 0x314a4c7c197131d 0x2adc2bc4c53826a)) (q (w 0xbd44af4d9188ca 0x2b5c2bc495f91e6 0x2458c8b1c95af 0x362c54f4b1d8bb2) (w 0xcc40ca89989b17 0x137c0d24d559aaa 0x286c02c85749b27 0x2ce57580b28aeb))) (q (q (w 0x295a2fbc8bf0bed 0x44c3e74aeb88be 0x36ce2328c949b5f 0x1dc26ddc20b0f31) (w 0x139454f4dc18272 0x8443cd4dcd8826 0x4cc5104dcf840e 0x36ee6dd87ba9443)) (q (w 0x37763d982110fa1 0x20826f6cc7d0b51 0xa946084df386f2 0x37ee220852a9bf3) (w 0x29ea700c0e7020d 0xd3c0844e1b832a 0x323a710c16302d2 0x36ea647c7211296))))) (q (q (q (q (w 0x199444e4dbb9b9e 0x287e50f88149c47 0x1b12233c47b08cd 0xd0c156874904fa) (w 0x1a6427c84dd16fa 0x7429742ad87ee 0x37415644dd8042 0x3761d48c91074e)) (q (w 0x1c843c88715139a 0x1e6a27cc6f1115e 0x2082362c1ff03ea 0x5f42b347499c46) (w 0x389655387530f37 0x227444c83c70705 0x22bc3c887211096 0x1ec21c1caa70de2))) (q (q (w 0x1d5c37c8e339616 0x43429684d70f36 0x2fc21c1c17d0706 0x212c44e87cf078e) (w 0x19bc4244e35910a 0x13742174e3d902a 0x393e09d89150a5e 0x171a266c4cd13c5)) (q (w 0x85c2e349e383de 0x223a72ac88d10a6 0x39d64108e678cde 0x221233ec67d10b1) (w 0x80c42243c18782 0x3a361e088049d0b 0x212c748c2170f61 0x3a143ff4ea3910a)))) (q (q (q (w 0x1f3c10387ea9d0b 0x1f0c0f887f89d57 0x7d43f541f18fbe 0x7c60f88ead900a) (w 0x1ec275dc1fb0f75 0x212c0048217024a 0x4a40f3818102fe 0x85471e4ec383de)) (q (w 0x31ac4224e3d8f7e 0x212c10a87ce98d7 0x281650280089d8f 0xab2587c2fd161d) (w 0x1e6c1e383a901b6 0x2014425817d154e 0x1be4368894b0f22 0x1d9c3ae875f0e52))) (q (q (w 0x16fc43d8e8d0b8a 0x38c418f8e4481b7 0x1fac04281f51b96 0xab61e38dd1100a) (w 0x372e6f181131165 0x91a4b2c9651625 0x1374004424799ce 0x103c20885b29bc7)) (q (w 0x378e0c08de29c8b 0x91e31882471109 0x2212766c4dd0159 0x38743e74e919d22) (w 0x3b3e748821512e6 0x16dc0948cc112ad 0x255e2db82191442 0x1abc35a857d1c6a)))))))))) (q (q (q (q (q (q (w 0x1eb467387b69983 0x25cc70e8e349da7 0x203c12382f31da6 0x16dc30f857d1982) (w 0x21ec35786b51442 0x1f2c10887ac848f 0x25cc636461f9a16 0x16dc4ab861f012a)) (q (w 0x3b324abc1ef1442 0x4a40f381eb0302 0x1d22636c1ef0c3e 0x7bc4ab8c6d117e) (w 0x1ad451085b7048e 0x227c35b884b0d5e 0x341c72a87b8848f 0x19dc4314957911a))) (q (q (w 0xb4c4804c6d90b2 0x1e6c3ab87550df2 0x1c4c4b24cc182fa 0x38c24b2c7210e46) (w 0x2c2a683c721115e 0x3622585c4a91282 0x2272685c26716ee 0x3a341e388850cee)) (q (w 0x3626357884b0afa 0x253e0be894f0f35 0x1adc35a82471b11 0x3626337881a848f) (w 0x212a123c247113d 0x173c5284e1d878e 0x201412383a10e92 0x1b1427c8e329c6b)))) (q (q (q (w 0x2d6227cc17d0c62 0xe0c29781ff03f6 0x16ac20a8433083e 0x15f428b84f90b4e) (w 0x3a946114383848e 0x1834128804f138e 0x15bc04583071392 0x17342e780091a9e)) (q (w 0x3464156880f04ce 0x21473542ad8afa 0x14bc08681df00ea 0xa643788bfb083e) (w 0x1d6426b894f1922 0xe0c15685a70b56 0x754123857d078e 0x212c3c08b7702fa))) (q (q (w 0x77e71a885d0e92 0x346472783ed085d 0x79a156c13b0a5e 0xab410f81eb1bc6) (w 0x2eec34c42ad8276 0x26544284383874e 0x1e3c1c183c707db 0x1e6c3ab894b0da2)) (q (w 0xab427cc9e102fa 0x2bfc26b84eb120e 0x15f40ef85d70f06 0x22120efc87b0742) (w 0x29440f7889d19ce 0x6d461542ad8742 0xab4727856f885e 0xab63a4813b0a5e))))) (q (q (q (q (w 0x80c33b875f1cc9 0xab444288050d8e 0x39142db83c710ba 0x77c43d884b0afa) (w 0x1e6c40241df848e 0x253e00d8748855b 0x77a4cacb0b0f61 0x1d7c26941df929e)) (q (w 0x1bfe37f81e494a3 0x372585c6b103bd 0x134c3b3875f0da2 0x3b3c06ec4d3125e) (w 0x18c44b28899110a 0x1ec45168b92925f 0x2d6617a82fd101e 0x2fa410a8ec30f9d))) (q (q (w 0x226444284a716b2 0x288428b892f02da 0x24be70e885d1096 0x5f4101896501b9) (w 0x18c444c884b100a 0x3874497888510ba 0x15f428b8b0b0b6e 0x19bc40b40dd848e)) (q (w 0x3ac399424790b6 0x393c2b7852e8e67 0x20445be456f8276 0x25961cb89e4925f) (w 0x2c2e0fe81131a91 0x208a5c9c085101d 0x1e825ddc8910cde 0x1acc06e4c2b8cde)))) (q (q (q (w 0x37644f887b03be 0x77e1018ae515f5 0x3aea572ca67101d 0x172c06e4ce783ea) (w 0x36e06d88849bc7 0x7c719c63b06e9 0x38d60048b2f191a 0x79c0f581810e92)) (q (w 0x1e7e3cf82190252 0x39561e386771109 0x39543a5c74b1109 0x80c5654e559096) (w 0x214444588090d8e 0x15f4299879f1caa 0x3914285855f0b6e 0x1b1e43d80dd1bc6))) (q (q (w 0x212c17a821517d1 0x221444c87cf094e 0x212c1bc8b388f3f 0x129c2e187670e52) (w 0x208444288990f9e 0x1e7c407868f1b7a 0x217406d887b1c3a 0x145c36385570d5e)) (q (w 0x37429986310afa 0x38741c146c79bc6 0x1d5c4a586d10f1e 0x175c0f3816d0ace) (w 0x175c27c43838432 0x2b2e330889089f3 0x272c573838309f1 0x157c2eb8aff09ae)))))) (q (q (q (q (w 0x142c72285b70afa 0xe0e3638de301ba 0x187c71e8a35117d 0x6d45ac44f983de) (w 0xbb43478a351c06 0x13e45408e751132 0x15f41e3879f101e 0x212c2eb85570a66)) (q (w 0x21742db86af110a 0x3746f183830d8e 0x38c4402438390f6 0x145c1c180da89f3) (w 0x378c29986310afa 0x35a445f40db81ba 0x24540da81ea81bb 0x253c06d43838276))) (q (q (w 0x208458588048d1f 0x1a3a363c8990f9e 0x21f206dc0db0d66 0x21e2347c857094e) (w 0x36c44f479f9b12 0x80c55c8afa81b7 0x2ae63378828929f 0x23f2573c6ab01b5)) (q (w 0x83c74544218842 0x14ba57dc9af135a 0x393c09d81a71d42 0x2c2e7638884834f) (w 0x1c1a59cc6a901b5 0x2342383c2671c66 0x3c6442387e7078a 0x159c4a587550eba)))) (q (q (q (w 0x904044891502da 0x1c1c2fb800909ae 0x28843a4813b0a5a 0x29ac5014b5996ce) (w 0x25543f887ed1407 0x13fc425888519d2 0x1c1c40785f70442 0x2d6459a81290e92)) (q (w 0x203a535ca2116ce 0x3b4459a81290e0e 0x2fc44aa87c905ea 0x21dc43e83c5094e) (w 0x29ac43f88450fca 0x1c1c2964a6b90ba 0x2d9c510813b0bee 0x29ac0f78afb16b3))) (q (w 0x215c23a87e094d7 0x103c0d3890695f7 0x29ac2eb86570b6a 0x2b9c1d080db0afa) (w 0x2cda0d3cb391442 0x1d2409d852f083e 0x69e45c80db034e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,185595272502691437717662786795768150740642687944482826),(6,1188999232510689289),(7,1260124148563313385462870376493806719565291530),(8,6125540256393235927987932551790632),(13,16644579511),(21,1080987069898670224),(26,1040450275608486038),(28,34155991763778151293124625),(30,5050852365374812762992500056113287),(32,111527207249060129654824974),(34,100957481194278136622710854),(36,16644980966),(50,5801308950768048777592174132060182),(54,1035937327380496551),(57,544755278406032920444406988938),(62,8043483056850581823504),(64,1823983689688825871),(67,1967621540027786818095107115581469),(87,927837191354318991),(88,1099011912359174291),(89,8929264587446643253417),(94,114910240563337),(104,37222603098597377640259602120770150536),(106,309514329630138465305336471574),(107,911220587444230069240163860512),(109,76171292748756839694975035),(110,7932924198398517813393),(111,127242468005662085500534803),(124,386576056749472643801173466243810168381466),(139,1751930493697449994),(140,1292559484488859662),(142,968376736504135827),(146,87421443252359),(164,1072082975572320985181528924174),(166,1013428126947156118),(175,1008893188419747873),(176,55617266144289887205113992),(186,1751932692720738310),(196,990912328638898323),(207,932332544376094859),(209,981886983952629915),(210,123709286916303),(211,41210997042101471207199943871182397499),(235,1040455772629418070),(239,240188176272882659873069162527),(241,4908875494824631283617992176525458),(248,864778000343957537),(251,3579078221848289452046),(260,8855139800492855271457),(262,864776900026572833),(265,7084234350619175419937),(270,14832722075),(273,968380033428299918),(274,1013428124329910414),(275,128103306305670),(277,1013416029701980302),(279,864778000075071521),(281,864778000343506977),(283,968375087236645023),(291,126457663111246),(292,222104838832168),(299,102816485187731),(301,792729753027223687),(312,69519950035413761118060678),(316,1013431426086068363),(317,1621361843598065703),(319,36271648864101102483046444),(324,74962330121229603585056975),(334,2140056523923073073162),(342,12765858518331776712763),(345,4612122915974116933661),(352,1035923583015133318),(353,131957301805227),(361,1059696320886729280101571313679),(367,100067437764751),(383,747778050492341194612722188326),(386,1085468127255666827),(388,1085468127255675049),(390,596754805312387332284288794768),(392,86446239585456102966550550),(393,29319808829438023770046493),(396,1080969475564880016),(397,1013431422864801934),(404,1040432681274704047),(412,8929066404872709161106),(416,1116992773347090489),(417,114859759342597481028821024),(419,103916131229862),(434,76171477315283363783172250),(449,8154429255115492008078),(451,73450729886136376067539078),(454,6752224489640446550161),(455,69521167570066619963170950),(456,716158662213771398),(473,6936818040514165268627),(480,123158187483167),(487,1842040971433844776),(490,1040455771018895529),(491,1753203),(494,9335146978823103701131),(498,1884374),(499,6936818042712181784710),(502,136354878455872),(504,67707852753721205614714937),(510,990912328638808198),(511,37783211944481459865616416),(512,136353804320784),(513,8929174493463661822102),(514,986399382491603083),(516,74962366942651357987012755),(517,8523373161384681005198),(518,216059672625224),(528,968386083560824967),(546,1094502817254269082),(548,1121530461661241528),(552,279803768576604364068803043350),(556,856689267197407851383156326406),(557,3099404326940615180298),(558,136355548913776),(563,121510666289355),(564,73148092724472930144239754),(568,1089998117846769830),(569,22655672863922715345748676663719231610786672795658),(570,12765583798204147130397),(577,1753281),(582,1040449725516931207),(586,9334894775043940892811),(597,8265069165717538734161),(602,8966131047950527881366),(603,132505379938511),(605,532376785629993634439898587275),(606,1085485721589465289),(614,76170591772482038329360528),(616,932325396946477194),(617,12987016787981905813536),(620,309514329630174497402702397472),(622,118761685377159),(635,105563720261665),(636,86444025683444278969622560),(639,1080969473349263407),(668,945838393240854617),(672,12987052816778052313120),(674,136355683876942),(682,119311441690777),(685,123709622239385),(686,136903761952921),(692,7018003428641322255550518705471498),(695,4665501443627175622582530433343645),(698,4462672394016633341968360865579150),(712,37480131907821365445066780),(722,139103322218696),(724,1094495120471548102),(731,1135030266232520860),(732,12987016787981636993041),(744,1013429223841546390),(752,14508844018487257410519054),(763,571993284664942018605995933830),(764,8523364149783822516363),(767,1085494518957662409),(768,8892393620047616409769),(777,4132561611054912176172),(778,4575283473772280610860),(781,9298276039463032750258),(782,138554371711148),(783,1008889889078911009),(784,13577312604388730871887),(791,1121524412602171542),(804,73449032767654550889013386),(805,131956831314032),(806,8929264583050610270409),(807,36272091640008663774887976),(813,9298262511619103187123),(825,15053083658781287170102),(827,37783396411922745173442592),(828,986402681496125579),(830,8265069192108837552161),(832,1020099166546597742856454406176),(839,8855419053355559501905),(849,134706416558269),(862,213856219643910),(863,8486466158039661658246),(864,136349106462736),(865,213308745809960),(866,702640711069343775),(867,594266230811630725347095994415),(868,224851335921670),(869,224853617901608),(870,3023169),(871,3514655),(872,3547451),(873,11843057419692470886414),(876,1139531116342124698),(877,3481873),(878,3514641),(879,3547409),(880,14462787848422581518390),(881,103916265373863),(882,58035339135439730027274273),(884,3416349),(885,3514653),(886,74960116147105199498666038),(887,3023135),(891,8929264565456209174663),(892,3547423),(893,1094495670428459155),(894,1040449725315334286),(895,48362899542837422411882630),(896,532377691032703401500782886926),(897,3219787),(898,9335174031210079281335),(899,614091710584567807977595461782),(900,986406526565703831),(902,3481903),(904,34155991687194967395319822),(905,3383611),(906,3416379),(909,932345738918355079),(910,3350845),(911,64685206127272410331078795),(916,3547457),(917,222656742391880),(918,86742825904327642453377050),(919,73751411801024293963628692),(920,6752228994339786866833),(921,102266997989527),(922,224306009833544),(923,179775788908616),(924,133057014972528),(925,826971150172988688578250342470),(926,11806208973589243494429),(927,133056343687246),(928,3383631),(929,3481935),(930,136351724069015),(932,2031798),(933,123155906043937),(934,3383639),(936,2842945),(937,2842911),(938,3514715),(940,8523368657785053659340),(941,7896026202252887867535),(945,279807093454708262015361998880),(946,95669055742107),(950,846779545021571229),(951,111526358554691710335696904),(952,720663361621205127),(953,1035943925054292115),(955,139103053766856),(956,116011027513491),(957,1099011914909311159),(959,16644980950),(960,1094493471136735379),(961,133605831188693),(962,133605831123122),(963,1508723469435748366),(964,23879015370781403396653070),(965,8523377664984039940300),(966,981899081869263046),(968,3416445),(969,309519165813032273038830600224),(970,1085487920612253835),(971,2892111),(973,12765561280206010277919),(975,126458468417626),(980,12765849513881301041211),(986,986376289995858059),(991,126456052252696),(995,963870386419859479),(998,8486186877131357364311),(1001,65289927187904618030137497),(1009,126458199769116),(1012,7896044216647773003834),(1015,8855401009271242760281),(1022,136353804435486),(1030,14832836817),(1032,1080959577744744497),(1036,15436791990),(1039,15436529779),(1047,8523224525001234464906),(1053,8855139796093801996316),(1063,133055269830720),(1072,1982694),(1075,136354073329754),(1077,16242229462),(1080,824242854582894726),(1081,792357796324418850233786949664),(1082,138553901891708),(1092,136355684024416),(1097,584374197026853189020225249420),(1104,8265123232005697019962),(1108,932333094467510411),(1110,113813011112078),(1111,3383583),(1112,2629919),(1113,1445673074652561430),(1114,101167352135719),(1115,1292568831210160160),(1116,2031846),(1117,1292568830941724704),(1118,8264979067335235330075),(1119,7932924198398517723281),(1120,3383599),(1121,12986944725439260139551),(1122,2892063),(1123,9298140900131283918875),(1124,914318695957930123),(1125,8855473062466563088465),(1126,8855148803293056737310),(1127,19647258394225192691089440),(1128,1059731987518848873676346228762),(1129,11584825526706189361181),(1130,1982678),(1131,1491065),(1132,1094495670428688586),(1133,972895730972352647),(1134,111610229284998),(1135,1044962122311065775),(1136,977397681265098894),(1137,1884281),(1138,1035929630799093894),(1139,116562259992721),(1140,1094475876802961555),(1141,73450766883216111613165715),(1142,954876934080757899),(1143,463043377573595008880301309966),(1144,103366643630123),(1145,11806425149669892284448),(1146,8855419025868775497821),(1147,14206428078128464511811598),(1148,8855139778499468304443),(1149,1094478076094701715),(1150,968386083359498375),(1151,16644882646),(1152,10551947470165694996494),(1153,86441775180659589822799886),(1154,16644751542),(1155,16644882614),(1156,990912328437907595),(1157,1040440377856114857),(1158,1008893187613794337),(1159,1044962120431952007),(1160,1094477525801844870),(1161,1013397337400287374),(1162,968374535870169230),(1163,1094498968695120022),(1164,11807051219837286547504),(1165,1135043461982617785),(1166,118211527385238),(1167,824246703410520199),(1168,1292595222710714416),(1169,19647258443769736931311642),(1170,8929206034601757237383),(1171,1445673074652528654),(1172,19647258394216945615552526),(1173,599229175598801197092744413318),(1174,6936818045462168944774),(1175,792354167111935778407026483232),(1176,3579078226246335963158),(1177,968361891486449817),(1178,932341340871843994),(1179,6457081089160232714374),(1180,3514721),(1181,2892097),(1182,1445708812874547232),(1183,2744623),(1184,1292586425543950368),(1185,3121473),(1186,120407060603014),(1187,842259452384133254),(1188,102814874558598),(1189,3383643),(1190,2892123),(1191,240188176272918688670088126495),(1192,2580767),(1193,707150362641645626),(1194,29319845686888028321480733),(1195,871585958248612627274888347740),(1196,87421711769734),(1197,1013431426891784399),(1198,1040449725382910154),(1199,34154552733070276633559054),(1200,932332543839166598),(1201,120407194820742),(1202,1121514516997619865),(1203,138555109851260),(1204,136353267761230),(1205,7896026205551691227270),(1206,117660630564928),(1207,117659959279646),(1208,3547439),(1209,87421711687819),(1210,138552827887740),(1211,1040432131183337622),(1212,1139531116342493384),(1213,65894168840374084862853258),(1214,2892119),(1215,136354475982944),(1216,6752228994339786801286),(1217,842258351797813276),(1218,932341891634380959),(1219,213310893555784),(1220,136353804664890),(1221,136351656951838),(1222,102815008776326),(1223,990912328437588107),(1224,788217906391629963),(1225,8966135536155247419546),(1226,43524908588851548517556250),(1227,103366643826827),(1228,842270997189091467),(1229,1589797059895312398),(1230,1589797059895279630),(1231,1589806406616612896),(1232,986391133402873998),(1233,986403780940742794),(1234,788217356300238987),(1235,842269348257251467),(1236,932341340804694166),(1237,136355683762240),(1238,136352328237120),(1239,136354475720800),(1240,1139547611231699122),(1241,842273747645841542),(1242,19647258394225192422604814),(1243,986406526632845459),(1244,1589814654229069838),(1245,3416411),(1246,2744607),(1247,1085494517078286505),(1248,121508719665298),(1249,62871780463815627174445190),(1250,990912328639307915),(1251,1044962120432017583),(1252,1040432130981970062),(1253,119861331779735),(1254,1134992872366907451),(1255,8486340029205837258813),(1256,19647110820264355939139598),(1257,116560246309013),(1258,8265123215508995563547),(1259,842269899086880907),(1260,932347939015483531),(1261,14508844000472858901004302),(1262,972895731307430035),(1263,118211795427475),(1264,136354878177310),(1265,1585355586030764112),(1266,968375087236792473),(1267,55617339931267281689108614),(1268,72543814295617704243101838),(1269,3481969),(1270,1135030266030686301),(1271,1080987070167130256),(1272,1040445877024571527),(1273,11806208971939372072977),(1274,19647110820272602746191886),(1275,8043712772873949134986),(1276,6494024117452704669832),(1277,716158662750707862),(1278,968361341596418201),(1279,64987400553562886739443847),(1280,932332543839166602),(1281,36574175444396339576037408),(1282,5903674262249538666630),(1283,118208171532426),(1284,102816753819802),(1285,6899915548466227757198),(1286,842270998531358858),(1287,1135043461982617789),(1288,18438037404183536125165574),(1289,113810124955694),(1290,19647258394225192691040270),(1291,100615985488010),(1292,936862532081139847),(1293,837765749099577482),(1294,9298167940976341516444),(1295,9150449851754151936057),(1296,1094493471136538771),(1297,34155991763778153507848224),(1298,1040445877024596103),(1299,103915594293390),(1300,96218677321870),(1301,6457108110757728469131),(1302,96217938935951),(1303,7416487435123968778406),(1304,1080943079768596527),(1305,83567246254135),(1306,1094498968694874259),(1307,8966104026349407748235),(1308,8486470663288824971398),(1309,116008879734918),(1310,7969961830324536705174),(1311,1013428127551529110),(1312,9150688548034176155800),(1313,1094495120404332698),(1314,599232499111764944048062873734),(1315,1040449725315760270),(1316,1013431426891849943),(1317,792729752423358603),(1318,118211594215559),(1319,995413729243398294),(1320,15348200029416728420384),(1321,8855301946026721869968),(1322,8043618171433854951451),(1323,123709622509772),(1324,968389382498336903),(1325,8043730777923791315082),(1326,100616455241779),(1327,1116998273120706712),(1328,121510196502728),(1329,846779545021571226),(1330,123709890977992),(1331,968374537145409671),(1332,1085491219147604166),(1334,8486326530506415587462),(1335,136355885326525),(1336,1099011909875818634),(1337,1094477526070509718),(1338,83022926962826),(1339,1094477526070542490),(1340,119310837670039),(1341,1013397337668722827),(1342,9039899997201130422428),(1343,977398780709625990),(1344,29319845722916825407553568),(1345,932353984919879819),(1346,1094495120471548054),(1347,9003105606939157643476),(1348,118211594494102),(1349,8154384215269987958920),(1350,8855202846491604951089),(1351,32946327979816185804161037),(1352,1292586425544015904),(1353,8523224525001301680266),(1354,120410617782426),(1355,10551929440923711389721),(1356,1094498968359362743),(1357,8523206506205483950226),(1358,127007620407462),(1359,990912328639299788),(1360,11806479192865420607517),(1361,986391685037965471),(1362,708167595791243854139286085654),(1363,10551947470165694996502),(1364,134702725243050),(1365,1292586425275514912),(1366,10551803340134145040406),(1367,515043509127709532471063355532),(1368,1040449725517127830),(1369,12765709902292852490266),(1370,1013413832088191132),(1371,114363102093451),(1372,138550679928935),(1373,29319845736440270149648410),(1374,900821639964467334),(1375,932332544308986001),(1376,986376289995956366),(1377,29319698112917294823981078),(1378,1085494518957400233),(1379,1824026575072108616),(1380,9150593986187239162008),(1381,131956831363184),(1382,100616656593031),(1383,309517654212968340240143351840),(1384,557137701925110516157045162118),(1385,29319845736439718850330655),(1386,87421510336545),(1387,8117553768722198642827),(1388,118761685926023),(1389,544757696257681158551681302668),(1390,8486475169637500305608),(1391,111225344855148633803726895),(1392,623996742240588306150480822446),(1393,8486331036855090659496),(1394,968374537145081902),(1395,73450545571837270508027963),(1396,116010826260627),(1397,8302021240799134081227),(1398,1121523315976364201),(1399,1121529913046130869),(1400,1040455772629557383),(1401,936862535235461255),(1402,75264598406563314047271062),(1403,1080992019110232231),(1404,1121529911972389045),(1405,856720401243413320762238025787),(1406,614085967264501865862003212471),(1407,9298276039463033012434),(1408,87420973490319),(1409,29319698112943135964528654),(1410,986403780672577675),(1411,869297544366366874),(1412,1040450275608510671),(1413,123158188458017),(1414,827009236169709322316370542671),(1415,96718234826095206831693841),(1416,95669055742095),(1417,1032515441575152628765896966170),(1418,8377239354492949303023205873852442),(1419,1094475876803010707),(1420,118209782145162),(1421,1040449724778430602),(1422,8375790192247954292870),(1423,1445708812874612768),(1424,1491031),(1425,118761684787223),(1426,792729753094414482),(1427,106696854201999351842750490),(1428,34155991687204313848217632),(1429,12765709898993713274909),(1430,544757697290793403921059741836),(1431,118211594018951),(1432,29319845722916825340444701),(1433,103915929870504),(1434,972895731106177177),(1435,139103053611165),(1436,73451135867647629213679675),(1437,8929206035155875692742),(1438,1121523315976626377),(1439,968386083359547545),(1440,972895730301067417),(1441,1139544311555596466),(1442,116008611299462),(1443,17833574498879822037737478),(1444,62871558931738411075223692),(1445,127008761258150),(1446,1094501167382618295),(1447,1040450275608019079),(1448,29319845686869884500394006),(1449,842274846687944858),(1450,846779546028187787),(1451,118207768879242),(1452,5030639293108779505488052882768031),(1453,127558852821063),(1454,103916131229846),(1455,1094477526137757862),(1456,534854176828936409132123234440),(1457,139100906021032),(1458,121510733349021),(1459,1040450275608092807),(1460,972895730300870791),(1461,8892371099298955665582),(1462,8929061901822569136274),(1463,7933036814229268979851),(1464,1121523315238314134),(1465,136903762043084),(1466,1121523315976560841),(1467,1040450275608289415),(1468,12987070831177098764368),(1469,11806479192865622130720),(1470,11806479192865622065184),(1471,842273746773524627),(1472,599232499111764944048062873743),(1473,136901614297260),(1474,2398346971400487747601),(1475,1094498968963309715),(1476,10551785325185745502233),(1477,121510263660744),(1478,1094478076094898330),(1479,1121529911972421813),(1480,73450729886136926427529384),(1481,95662813470735),(1482,932332544577454225),(1483,1044962122311327951),(1484,932325396946477190),(1485,113809252556943),(1486,846779544618852499),(1487,1121530463204868153),(1488,2398328957001978265617),(1489,34156139337730741036646417),(1490,986399382491603098),(1491,114363102224523),(1492,8265136760399987286172),(1493,1842034374364004401),(1494,10551929453568162258958),(1495,121510599155912),(1496,1121529913046376658),(1497,1121529913046393045),(1498,932353985255563403),(1499,981902930159935638),(1500,851282596369686674),(1501,131956831862896),(1502,96218408640561),(1503,1094495670428213395),(1504,1044962121035858055),(1505,1044962121035997319),(1506,1089990971155439762),(1507,8523368657784717525126),(1508,1040449725315375251),(1509,76171477315259724081848489),(1510,74962256293718160435437736),(1511,34155991763780352463994912),(1512,435805674616520401644369838214),(1513,74962256293718160435380270),(1514,8965964399367460831366),(1515,824246703410593939),(1516,824246703410585742),(1517,932333094467453073),(1518,1117024664621359281),(1519,8929061902373466005673),(1520,116009685147786),(1521,1022413884181561479),(1522,972895730904776839),(1523,136353335009462),(1524,309514329630138468605683433504),(1525,14020088505352482938909),(1526,968387729405624455),(1527,936862535503962251),(1528,4464548965583463874585),(1529,851283145454321821),(1530,103916399558813),(1531,1842004685268148230),(1532,1824007878944710662),(1533,123709890822301),(1534,29319808829428677921341469),(1535,11806208973589042167833),(1536,1819489987075645487),(1537,851283146058317978),(1538,102816485294234),(1539,11585118260681968443421),(1540,792729752825897095),(1541,1085463729074946190),(1542,932356186829086859),(1543,981904030141407378),(1544,8486322025257252274310),(1545,1013412731167154318),(1546,1585388571379564576),(1547,70124486750212318741971080),(1548,8080601730480551911562),(1549,29319845736440270149992480),(1550,1040432681274703918),(1551,6863013053119621095596),(1552,1094478076094660755),(1553,62871485144761566481203340),(1554,8117414157133615882380),(1555,1094495120403849351),(1556,1121529913046163637),(1557,100065222647824),(1558,1040428282691272873),(1559,846779546028318867),(1560,8264843959342521901081),(1561,1040448076048335047),(1562,85221950218374),(1563,10403111055),(1564,968387729405649031),(1565,113811198722191),(1566,972895730300936330),(1567,133606099534002),(1568,986406526565638286),(1569,9298023808193931870364),(1570,9298023808193931911324),(1571,76170370064718250629636177),(1572,36573585126059735993524249),(1573,986403230916870298),(1574,8966135548799832473746),(1575,8043712770123626700938),(1576,837765749099683982),(1577,69521315270132644193656966),(1578,1094498968963571890),(1579,1094498968963571893),(1580,73450582456316567458594962),(1581,74961665934849711506137249),(1582,8929066404873044705419),(1583,6863013050368560021639),(1584,1040432681274695830),(1585,986402131404865678),(1586,1135009371148263485),(1587,66497856869826268782346380),(1588,8523413684433464967302),(1589,8043645190835213647905),(1590,5030592241107505926047954045992992),(1591,11806208973588706598929),(1592,968391031765778567),(1593,67707557569739948162424879),(1594,968376734960574611),(1595,1040450824424702118),(1596,1040455773166624934),(1597,136354878718048),(1598,1040449725651321031),(1599,69823804979453883109982342),(1600,95665095450673),(1601,72543814313632103021019278),(1602,96718234826095207838384153),(1603,8523368657785053610134),(1604,1044962121573064870),(1605,102266461077675),(1606,127008760782983),(1607,1445775333328044058),(1608,1878120897555611674),(1609,96718677547955175890878481),(1610,8929210537655118815371),(1611,963870386017198219),(1612,824246153319137418),(1613,968376736571383955),(1614,1089992620221554834),(1615,986402128183541899),(1616,8486511180284925698087),(1617,7932924206644854997131),(1618,1121528813870399654),(1619,8043712773423704948874),(1620,1859699),(1621,824246153520562329),(1622,927828394320977935),(1623,13577312602188029493265),(1624,8264843975289668640829),(1625,1008911880251637793),(1626,74962367019220798258208922),(1627,12987070831177165439005),(1628,160949132097932079029763121166),(1629,119861130215514),(1630,7600923336362504347663),(1631,986391134678106271),(1632,1866207013408481267291075471736863),(1633,842272098110234792),(1634,6936818041062713081990),(1635,1121523315976298665),(1636,37783396411922745173434400),(1637,133055739748507),(1638,824256598612434990),(1639,9298276039463032791218),(1640,64987511270063823201181838),(1641,8523328107792261324935),(1642,8523413693231168536710),(1643,102816753819818),(1644,101716571013289),(1645,69823546725038498564456586),(1646,995415378779332754),(1647,824250002012627091),(1648,968370137823658119),(1649,842269349196808334),(1650,1089998668676251814),(1651,702645109115854879),(1652,1080977169931051089),(1653,1049437680767713326),(1654,1364644019581943840),(1655,833266548458487961),(1656,102815948431406),(1657,968391032034115718),(1658,1085484072322023622),(1659,9150566928848098377817),(1660,133056478109862),(1661,75264598406562216347639958),(1662,6862977016624879648906),(1663,8486466158036507517062),(1664,968361891486474387),(1665,73450730012249808406995078),(1666,133605830647955),(1667,97019654687312215718232095),(1668,75264155684704447117074579),(1669,69823436044559214376771730),(1670,986391685037899935),(1671,510083890325488161882828259462),(1672,1013397337870090382),(1673,9298276039463033053394),(1674,98967926169768),(1675,101716906614955),(1676,1135028616763613340),(1677,65289927304997658451706002),(1678,123709286916241),(1679,96768768532615),(1680,1085466478122492072),(1681,132503232192687),(1682,7637789816663504404615),(1683,102266997956777),(1684,7490215850328657715346),(1685,990912328639144093),(1686,4908912642396202648349303235002568),(1687,76171477315281164759916679),(1688,131957033476281),(1689,9298140884736309698590),(1690,8966135553199758000274),(1691,8043694749126906568850),(1692,79169199546399),(1693,1117015863091470423),(1694,1117015867252736089),(1695,5829855740962542395422),(1696,134704335896755),(1697,70428415436174596618125454),(1698,1080981022584717456),(1699,7932924208295196156042),(1700,279803768724178316658479456278),(1701,123155503587415),(1702,123159664853081),(1703,96768768655499),(1704,86871082803233),(1705,128104850071694),(1706,73450176483814163774267526),(1707,4665494015382181712954255909929094),(1708,6936818041062713122950),(1709,972895728220422279),(1710,896308694488260742),(1711,330794342172799683370721218246018749218966),(1712,8855364996965891448886),(1713,986402128519151755),(1714,842270998598467723),(1715,936862535571259531),(1716,824246703410618515),(1717,1094475325906346131),(1718,69521130766643865874161798),(1719,7084252339176946802713),(1720,792729752087707787),(1721,9150666051479267508390),(1722,720663362090942603),(1723,86865780940825),(1724,824246703410593945),(1725,6789226074074862731402),(1726,1013406134097330321),(1727,932341339932188806),(1728,4462655056206179551408873255616652),(1729,1022437525493801114),(1730,9298023757610624966720),(1731,8043492070650799120522),(1733,990912328639299723),(1734,842259452384067718),(1735,76171477315281164759933111),(1736,990912328505090187),(1737,8302021239699354034383),(1738,1013431426757615773),(1739,73450729886136926427553966),(1740,842273747646120104),(1741,1135041812513841332),(1742,1099011914909573335),(1743,1094495120471548039),(1744,15089576277628300705802),(1745,990912328102273181),(1746,6899906535768945041562),(1747,1094478076094898346),(1748,1094477526137757831),(1749,6899911046515666509959),(1750,1044959922549473415),(1751,83566574952471),(1752,842270998598623371),(1753,8929210537655454359691),(1754,8855148803289835233310),(1755,968375087236792467),(1756,1040432681274720431),(1757,702645114417717281),(1758,8523364137141049614495),(1759,842274846889312426),(1760,968361891486376071),(1761,1094495120404078731),(1762,828762948898177171),(1763,981870484633411611),(1764,86446239585456102966550542),(1765,19647258425742143007178777),(1766,1094495670428672206),(1767,702640711069343769),(1768,711654509138894875),(1769,6862891406993494630427),(1770,7896044219949998620695),(1771,1094495120403939478),(1772,11806208974138395328529),(1773,9298253512116429856951),(1774,8855121781696299016225),(1775,87971601793159),(1776,11806425149670160719904),(1778,1099011912090706067),(1779,23878056036510077672480790),(1780,10588994098295986184221),(1781,41875225666782005104206695762565955729),(1782,73450766923757856256327884),(1783,8855301948225745174700),(1784,4868293345967603203088656224075916),(1785,100059920670745),(1786,1099011913835569335),(1787,972895731106341011),(1788,69520134529876093897367686),(1789,972895731106586825),(1790,6936696433977169379421),(1791,93469830922286),(1792,954879131560116373),(1794,828762947891437703),(1795,1094498968963342483),(1796,1103484725190942859),(1797,98967926202513),(1798,1837537373954220104),(1799,1040432681274515591),(1800,6863017558368784269427),(1801,788217906391629969),(1802,106390084321065885076029457),(1803,932341891634380939),(1804,8523413693231168536719),(1805,1013412731167056011),(1807,7637789812264853913735),(1808,534854175943384603354314457224),(1809,2031671),(1810,27808651527885493341773846),(1811,96768768655375),(1812,8302030215008878731401),(1813,136354878406714),(1814,76171477315281164491440278),(1815,14351832623166603354135),(1816,86441553765684210439553055),(1818,601708682491701751335900799114),(1819,1022417731935420554),(1820,9298276025712023183453),(1821,9298276030114096889970),(1823,76169411027718040785748122),(1824,6899884020518647644294),(1825,102816619585650),(1826,1135030266232520905),(1827,932341891634348167),(1828,96768164479022),(1829,792727003308638254),(1830,96768433111086),(1832,932341341543014539),(1833,14020088509750865256508),(1835,7600761188634916823101),(1836,842267148361449518),(1837,842268248410013742),(1838,932341341542989959),(1839,1121531013698519208),(1840,1049431081818857606),(1841,1121523314097201318),(1843,1884215),(1844,842269349196734606),(1845,1040432130646196270),(1846,10551893420373096783894),(1847,86441406191725022686732313),(1848,113257281757265),(1849,23878683284360327426474001),(1850,1884342),(1851,9298140877039728304144),(1852,9298239962829606625341),(1853,1288116356994252814),(1854,8855419025868774957083),(1855,13023910258534722691104),(1856,279803768724178326555694850080),(1857,8523238035800653537435),(1858,8043645194133748531233),(1859,8043708243427744768027),(1860,6491118844266153468700924303376398),(1862,123158188507169),(1863,37782510950181813489213480),(1864,123154966519841),(1865,981886983952621703),(1866,66498483964537087903039633),(1867,75263159371343042257780872),(1868,1982551),(1869,7969817691493806317718),(1870,37782510941182860168790047),(1871,23878388113937700028153887),(1873,123158188392481),(1874,1094492919233421465),(1875,62870046285209169762017416),(1876,1044962122311082153),(1877,85772108046369),(1878,86871888109601),(1879,131945757810735),(1880,131947905556559),(1881,131955220553809),(1882,1753270),(1883,7600761173241754034209),(1884,515043810768819082324989821067),(1886,138553095626845),(1887,41875144472763757057525538908229812372),(1888,1121524414548639913),(1890,10551803340134145040398),(1892,1491059),(1893,2072688),(1896,136354073067610),(1898,1982585),(1899,131951059410991),(1901,127558584156326),(1902,138555109589116),(1903,7600896314764337471503),(1904,1884275),(1906,10551974491763392094230),(1907,136349105971216),(1909,136351925583930),(1910,8560118009301033877543),(1912,136353804828750),(1914,8855301930079440609313),(1915,864774697848676383),(1916,711652310518341665),(1918,136355549462640),(1920,539797474468438131381311332490),(1921,711654513232846881),(1924,9150422813660022513722),(1926,79170139185167),(1930,8523418197380820164758),(1931,9298239962829606887517),(1932,871584749913088801011032358944),(1933,9298122867041077305433),(1935,1753209),(1936,2031830),(1937,126458468679770),(1938,136353804419100),(1941,136355549724784),(1942,136354878570574),(1943,465519862336850895076083253388),(1950,8965959893569615552647),(1952,69521167673662056447795350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573637,get4 s2573637 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573637 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13e2119c2331109 0x19fc00744f98df2 0xfc26b80011982 0x1e0409780090a5a) (w 0x25a433287c516ee 0x217c1e28bf11e5a 0x218c3f087fb0cfa 0x18c428b88591082)) (q (w 0x227462487ce8003 0x19fc1fb400f8fd6 0x134c3f688a3078a 0x1d5c4a587290eba) (w 0x14b426b85671576 0x2214425800f025e 0x8cc0008dd10e92 0x4344688ed08003))) (q (q (w 0x129c2698b511272 0x1ffc43e83c51b8e 0x215c42287e510ee 0x15f459c82330002) (w 0x1d9a000c1a715ce 0x4bc643400f89f2 0xab44a5875d1e32 0x1d6426b88850e92)) (q (w 0x15f406d85b10b5e 0x2d043e542ad9172 0x200459b81fb083e 0x26b227cc9af108e) (w 0x14bc097898b0406 0x13e41178b37083e 0xfb41018c7a89f3 0x36c15684f913c2)))) (q (q (q (w 0x2ce400081a715ce 0xbd4685880e8003 0x1e0443c80d705da 0x3b44330872913d6) (w 0x129c26987670ec2 0x211443b887d1d0a 0x2ce4000885710fe 0x62be8ae7034e)) (q (w 0x228a0d3c30f05d1 0x48c0b142ad9596 0x103c5d443ed81f6 0x36c353800089f3) (w 0x187c10988468003 0x16be337881c8427 0x606d86ad0001 0x21022d2c54d0b49))) (q (q (w 0x16b444246579d6e 0x42d288848cfb 0x24e446849e181b6 0x195c1e285c514d7) (w 0x195e4208e870fc2 0x337c668809b1c69 0x3184133870702ba 0x11ca383c12f1172)) (q (w 0x1d9c37c8dc900fe 0x1c1c11985c5100a 0x195c1ac86310a2e 0x11ce2998749025e) (w 0x1fac44c82f517f9 0x23e442646579096 0x11cc32b880e8e0f 0x2ce4299857d13c2))))) (q (q (q (q (w 0x169428584f90abe 0x238a239c00101b6 0xdec40d812f18c2 0x203c39483f706ee) (w 0x2cc42e282f50ece 0x1f9443e820f078a 0x11cc43f884510ee 0x15f42d284f90abe)) (q (w 0x4285853301b6 0x36c33e84739672 0x171473f880e89f3 0x3cb410a8385138e) (w 0x2104431885f0f8a 0x195e4e388b88b4b 0x170c54083a31335 0x13fc674861f1576))) (q (q (w 0x293c03a8b0109ae 0xe0e2be813b0706 0xe0c77c800f0b89 0x195c407884b0afa) (w 0x110c3a484090b4a 0x14cc2be855f089e 0x2ce400085550a16 0x36c23985b10b5a)) (q (w 0x271c768400f89f2 0x19847408879101e 0x110c63587c9070a 0x21f459b8555089e) (w 0x215c43f884510ee 0x11cc2d685b1001e 0x406d857d1672 0x3bd2000c0db0d5a)))) (q (q (q (w 0x5cc58a400f894e 0x36c35380008707 0x36e33787da8003 0xe8e3bd833115c1) (w 0x1c8a204c6b50b6d 0x39f41c28aa11626 0x228c3f687d1100e 0x201404288ee88e7)) (q (w 0x1c8c589885d02da 0x212c23982f507f2 0x386c3cc4473913e 0x13e6103820b0012) (w 0x244c18a7b1b9d 0x13e60ea84f90f76 0x4e40f5808f1b75 0x1f6227ccc7509f2))) (q (q (w 0x339c27c87bd040e 0x2d643a444f99096 0x16c672b88648b4b 0x99c6d883471569) (w 0x11cc4074657932e 0x244cb83bf0cae 0x1d243c08b770662 0x420488370b4a)) (q (w 0x16dc2e585cf0afa 0x186c70480088813 0xcc469783650ef6 0x175c56e84eb0e92) (w 0x441b8d190812 0x173c27c85b70b96 0xd9600088370b6e 0x38b2204c5cf0b6d)))))) (q (q (q (q (q (w 0x4bc1ba852f0bd2 0x16dc2a887490662 0x241c6c787d288e7 0x154420484730bae) (w 0x16dc000883706ca 0x1026756884a86cb 0x11ce5398d5b070d 0x21ea27cc2990bc1)) (q (w 0x441b436586ca 0x16dc35c83648b4b 0x173e6aa800886cb 0xd962db86b106c9) (w 0x1d222f0c09b00bd 0x20dc2e7861b8d5e 0x157a32bca2116ce 0x157e722850b0d5e))) (q (q (w 0x1ad400082190cae 0xcac661465786ca 0x1f4e6fb8d1a8cfb 0x218e5ab8b4f1221) (w 0x8fc41b8b55076e 0x23e668f8b4e91c7 0x20dc4cdcb5517a9 0x4471830f11f2)) (q (w 0xd9435a81b50386 0x26fc128430f8cae 0x266c14f832b0856 0x2d3a471c3b9076e) (w 0x4445fc49bf825a 0xfec03281db1802 0x17143b387290df2 0x19dc7848385079a)))) (q (q (q (w 0x3b7c41987c1107a 0x262a032c82b0fee 0x14b4367810d03ba 0x2dac16b863b0e1e) (w 0x9421e6c80f05da 0x218c151861d0c02 0xa641958331079a 0x32b441b83b9076e)) (q (w 0x7bc00084cd047e 0x1ad435781b50386 0xf3632b880f06ca 0x1941db83310e91) (w 0x42be83cd045a 0x1abc0da81c303de 0x195c40783650d6a 0x2e347684065861e))) (q (q (w 0x435780651062 0x1961b281b50386 0x70c00088e3106d 0x26ba187c365036a) (w 0xf3638789390b8a 0xbcc3db86650f41 0xf341dc829905ae 0x15f441b8b8d135a)) (q (w 0x32b440786af0a66 0x157c116830f101e 0x70c0f7800100ca 0x195c1b286b5036a) (w 0x19f41db4065913e 0xa946df430f8772 0x4d4097800914be 0x99c533837516be))))) (q (q (q (q (w 0x16941e6c7490662 0x9a460444cd8d5e 0x377c2e787488abf 0x13e22e7c18318ea) (w 0xefc4778da702da 0x1fec3d38c6d05e6 0x1eda27cc331195a 0x23bc1df82f30cee)) (q (w 0x20144ca816d171a 0x227c1988cad09f2 0x203c44287491096 0x20dc35a86af0b9e) (w 0x1941b280010afa 0x244450644f9899a 0x60c6ef89730b9f 0x9ac09e8a728c03))) (q (q (w 0x2e3402c8d8c8c3b 0xa4406446579b4e 0x9445888bcb062a 0xf6c0e383df077a) (w 0xcc430e8657037a 0x133403283650e92 0xc5635785a509f2 0x18040f381290c3d)) (q (w 0x180635a888489f3 0x1ad40c184f91095 0xd9403284cd062a 0x441b860109ee) (w 0xc564838065862a 0xc5465a8d2f128d 0x2bfc2758365106e 0x1942eb87830002)))) (q (q (q (w 0xc561d1890680cb 0x15bc198813b15e9 0x13364e58af48747 0x27f2032c6af00c9) (w 0x16bc44144f78306 0x19635b806489f3 0x169c2d58d950eb1 0x60c5b389368adf)) (q (w 0xfd61fa884a8b5f 0x32b416b88c10e42 0x37bc14889f909fe 0x94414c8bcb06ee) (w 0xf7c0e1880f077a 0x195c0c583bf07b6 0x1d2430e813b163a 0x15bc20f863b0a5e))) (q (q (w 0x15be1e68d9517f6 0x14bc63480231695 0xf346ca8bfb083e 0x29bc32b43cd8ade) (w 0x15bc1e6861d0ef6 0x2d546c6899a879b 0x20dc1e686ba8adf 0xf36000836500ca)) (q (w 0x2d9c2d781c30add 0x282c34945af9442 0x77472980750c8e 0x1d9c3af86f90f22) (w 0x227c402889909a6 0xe6c018816a8c03 0x1804659822f0c3f 0xf7c0e18251110a))))))) (q (q (q (q (q (q (w 0x17a42f183bf038a 0x2b64295810d0ade 0x1ac42be8b8f0a5a 0x181439745af8b5e) (w 0x243c0db829f0d1a 0x15bc1db83b50856 0x220dbc6350c76 0xa9454d86051b5a)) (q (w 0xf6c1ef83bd04a2 0x13ac31d81b7037a 0x6dc2d7885c836f 0x10ac48745af906e) (w 0x17860c185e08c03 0xc1c03a8ce90e01 0x30b409f822f00be 0x17840de8251110a))) (q (q (w 0x15bc00483df0756 0x190419a885d0c02 0x2dcc342868b090a 0x6dc5c785af0aae) (w 0x2d7a2d7c6b1106e 0x16bc6fa82670d0e 0x20120dbc837036e 0x97473145af932a)) (q (w 0x10ac13485f28bc3 0xf7c66382508cfb 0x6dc614867d0ade 0x1942338001106e) (w 0x24420dbc365079a 0x1cbe1da83b90316 0xf9e151891107cd 0x1ec3d98e810f59)))) (q (q (q (w 0xfec39088c105ae 0x25cc0f784ff1096 0xddc1cd8d1b1e5e 0x265c02786370d26) (w 0x9441d982a90316 0xa64407852d171e 0x2b6432b872f07ce 0x20dc29585e310ba)) (q (w 0x1941b286b1036e 0xece1e6857d0002 0x8541f3cb1f1909 0x210442f88170f8a) (w 0x32143e7472f90b2 0x1ca442588211132 0x7bc44285c50ece 0x14cc004818b1e5e))) (q (q (w 0x1d640c38c208eb3 0x218e75884908eb3 0x15f432b8759101d 0x12142ab8b8f0d62) (w 0x16bc442475996e6 0x5b40da80cb1966 0x39b440245af8afa 0x22142e287670df2)) (q (w 0x1cbc2d78f2f03de 0x43409c8017101e 0x10ac30e8b2f0a62 0x20342428759000a) (w 0xecc299855716e6 0x1ac40db8837171e 0x40328365079a 0x25241db43b38afa))))) (q (q (q (q (w 0x32b437c8e7a8b5f 0x159c06587571966 0xedc2be816d036a 0x2d9c5a784dd002e) (w 0x2c2c2e24017901e 0x159c4a5875d110a 0x14cc2ab83b702da 0x11fc24285af002e)) (q (w 0x135c282863b0b66 0x1ac40db88370766 0x15f40008365079a 0x1d1c39483f4802f) (w 0x1a4c20b837710c6 0x13fc31d86370a56 0x1d45888973077a 0x221451081e90012))) (q (q (w 0x1c50643b3901e 0x28522d7cd1b0fa6 0x37c442584ff195a 0xef423f829900aa) (w 0x141431d80090b66 0x441b85af09d6 0x16be442822f101e 0x32cc65688ef1095)) (q (w 0x5ac31b803109fe 0xecc2d7839b0d26 0x20dc42e8605101e 0x9841b640318002) (w 0xc41d9c3311706 0xfd2018c001106e 0x25c416c882106ba 0x33a42e187670e52)))) (q (q (q (w 0x2403a897309fe 0x22621facc7503d2 0x1d9c394884b1bc2 0xefc1fa822f0b8a) (w 0xc42998557110a 0x7140e381bd077e 0x9441d9880f0386 0x20dc00b83df07b6)) (q (w 0x403283650d62 0xc60db83cd0afa 0xc421582630be1 0xf6c1ef82510c0a) (w 0xf340008837002e 0x187432b401786ca 0xb541bb8eec8063 0x1d9c394897107f6))) (q (q (w 0x18144428ce913c6 0xa64151884b04a2 0xc6427f80371222 0x86c1db83b903de) (w 0x203c0c184f714c6 0x18e47548692838f 0x201216ac6051a36 0x43427f8cb31bce)) (q (w 0xa0c143852d1516 0x1a4c2f6863904a6 0x94430282d50736 0xee448880550546) (w 0x1ac44a48c21076e 0xbd45e742879852 0x30a40e382868767 0x15f4358883710ba)))))) (q (q (q (q (q (w 0x30f42f94287901e 0xc414380030856 0x267c4254031906e 0x22146748b0b0b8e) (w 0xef4488897309fe 0x203c27b81e91622 0x39cc6f887b0850f 0x2ba1fac29900aa)) (q (w 0xef402f82d50c3e 0x32cc1fa42d5800e 0x1546f883f59096 0x30a42e7825105aa) (w 0xf7c1df8287101e 0xa1c5768250850f 0x17ba143c3df1852 0x10ac1288c3d0c0a))) (q (q (w 0xf7c0e182870006 0x217401881bd038a 0x20dc614848508fe 0x173a018c57d0d62) (w 0x21465c41c59292 0xfc440087cb05ea 0xa1e423881d110e 0x201c3e881131cd9)) (q (w 0xd7400842d59046 0x1d8c6f0833f0572 0xbfc42582f51d02 0x1ca44b886f905aa) (w 0x9d414385c50ece 0xa6415181ef04a2 0x252400383b91e5e 0x1cbc61485db038a)))) (q (q (q (w 0x155c32b8533101e 0xa1a008cc29038e 0x211c40087cb03f6 0x1cbc0c186c7038b) (w 0x33b416b41c78a66 0x7b414c8075110a 0x86c09c83b909fe 0xd8c410427583de)) (q (w 0xbfa143c8051a92 0x1be416a828711e2 0x7142e2876712e2 0x71c79781ef04ea) (w 0x1430e880f0e5e 0x1214358857d0022 0x462ab85331852 0x1e4449c869912ad))) (q (q (w 0x94c16c870b0e1e 0x13fc30286470bde 0x272c4b982510c7a 0x79c2e780750a4e) (w 0x71e4078c2903d2 0x1be416a8de11095 0x8bc2e287670e52 0x14cc40781c7038a)) (q (w 0x2a620e2c85d0aae 0x17ba0e3c331099a 0x10ac128860504c6 0xf7c0e181c7038a) (w 0xc400883bf037a 0x1e0c2d988371852 0x1ac472281b7002e 0xd94000857d079a))))) (q (q (q (q (w 0x4643d806508ce 0x20dc1ec86570e91 0x5e1b280110002 0x441b861d0e91) (w 0x4600886b3002e 0x20dc2b78d2f120d 0x41b280110bae 0x29bc3bd8906802f)) (q (w 0x5c18a40318bae 0x175c3c188370062 0x338200bc0010022 0x1ac400b40318306) (w 0x7160088e74836f 0x299c32b81bd1c81 0xfd442e41bd8662 0xefc0e180d3077a))) (q (q (w 0x195c160824b0316 0x2d7c6cb8b910012 0xcc42398ddb027a 0x175c51a81bd101e) (w 0x20dc0e283a3038e 0x41b28065002e 0x16cc242847f1c8a 0x442eb8783036e)) (q (w 0x200a000c0170d66 0x2b72008c7af03fe 0x200bc5050a16 0x1aa400040658d56) (w 0x22647408884836f 0x157c00441bd86f6 0xbb417e89d70f62 0x134c3b3872907f6)))) (q (q (q (w 0x1a8447d8899110a 0xdec2be81bd101e 0x1fac1078884837b 0x212c000889d037a) (w 0x6dc03285a510ba 0xbec1e586c2837b 0x45c1fd83f705f2 0x7dc3b3807f0e52)) (q (w 0x5c425384d316a2 0x22143f588051132 0x8cc425889d06f6 0x45c332887e822f) (w 0x15f40db81bd10ba 0x212a032c82100ca 0x241a08bc7eb041e 0x82c3ce406580ca))) (q (q (w 0x3a0444c41b78fb2 0x80c40441bd86f6 0x1db43a541c59116 0x71e2d283e303de) (w 0x6d40dd80cb0639 0x23e418782eb057a 0x113c303845309ba 0x15bc1348601153a)) (q (w 0x22740de885c836b 0x2cdc0da880f110a 0x1aa42d683e30afa 0x1942d288210002) (w 0x1942d681c7120e 0x4356884b0002 0x369a032c0010d4e 0x220dacb8d00b2)))))))) (q (q (q (q (q (q (q (w 0x37d42eb84eb0c3a 0x1a8434e89970ef6 0x19400085a50662 0x19636281b68003) (w 0x456e80171a59 0x199433588a6802f 0x209432f8826836f 0x365432641b7836e)) (q (w 0x351c1ba41bb97f6 0xddc18f8922837b 0x71e1338c6106ea 0x2012131ce5f150d) (w 0x2a9c6e9427583ba 0x1e40ee428783b2 0xb5603b81dc8583 0x249217fc45f12b9))) (q (q (w 0x1b4c4e84315803a 0xbd474f82f511e6 0xf4434c4365810a 0xe8e591849086f7) (w 0x24a21e5c0630395 0x6ea1e6c07905fa 0x150c39a41bb8b32 0x24ec2e443f18a7e)) (q (w 0x24044588b7a87eb 0xddc1768c1c889f 0x114e1fc8de107ee 0x76a233c253119d) (w 0x11ce0b78c6f1162 0x1272242c93f0921 0xc946db44cd811a 0x171c23b8622864b)))) (q (q (q (w 0x1696256875d0eea 0x12422d6c13d17c9 0x16042e345af810a 0x12cc05c46078946) (w 0x14b41a58d9a8173 0x132a1a5c6a706de 0x43c364461f88f2 0x1a760c78da48c9b)) (q (w 0x772350c28b17bd 0x1c0a041198232 0x9dc50846c38006 0xb5c06c80470026) (w 0x25c40ee81db05b2 0x2ac2363c33f0df2 0x11c36446d389d2 0xb6416b80d90026))) (q (q (w 0x22bc4608e6d03b6 0x1e5c2e34047810a 0x143b98a3881b3 0x1cbe10d81e68e17) (w 0x1ca41fd86c707f1 0x1ca44b88e888d8f 0xd2e1a586928e97 0x58a3acc09b1815)) (q (w 0x23475340bd817a 0x1db616586188ec7 0xfd23b9c0071ae1 0x1be40ee43f5894e) (w 0x1f4e2538b028f2f 0x2a02412c3d11bc1 0x6642bc48a785ea 0x1d7e589875e91c7))))) (q (q (q (q (w 0xef2477ce5d1afd 0x1f0a478c32f01d2 0x127a492c7a503f2 0x66c60c493793ee) (w 0x99c5f08b4c927f 0x1724423494796be 0xdbc13289b292af 0x1a1c320499586e6)) (q (w 0x338c51482509337 0xe541b749d7854a 0x278e13385f293c3 0x2e341b782bf0dc5) (w 0x1b8e1988a7314ee 0xdca4fcc0c709a9 0x4e40c88da903c6 0x1d4e3a9856a83c7))) (q (q (w 0xaac001809f1ad9 0x5b42b342ab854e 0x2e9c04f805e9423 0xea250ac465156e) (w 0x287a527c2b90562 0x237c40743418682 0x1e1e3c3848e943f 0x298e0be87531201)) (q (w 0x1252533cd27101d 0x25441d44495832a 0x19e604e86789517 0xa1e18882871061) (w 0x20743e589d51b95 0xc6534311908e 0x2a6e2be85c693ab 0x2ca2565c1fb1b95)))) (q (q (q (w 0x61c69a4ae185ea 0x2bb62c38b1295cf 0x2e2228fc51f03b1 0x16ac74a4af582e2) (w 0x2c566a28ada9627 0x347258ec5830b89 0xddc7404b1f8202 0xf661ec83b89647)) (q (w 0xc5a51dca3b171d 0x2a3a594c24d049e 0x2dc140843f09f6 0x16e438886230b8e) (w 0x1b7425985a50172 0x23043ba870f1272 0x30ca140c2f705b2 0x239c24d849d08be))) (q (q (w 0x169625985c6887f 0x397236ec4a70b91 0xb7c24e4a8f84d2 0x2cc604b849c85bf) (w 0xede1db87650769 0x14142b680f109dd 0x2cde76b82d88ecb 0x2ce629a85370e69)) (q (w 0x1d825a6c05d093d 0x1d8605b85c90db6 0x2d562b98d290aed 0x353c175808b0639) (w 0x22cc1fb4b59854a 0x251e152894696d7 0x1fc2196c32d1135 0x20e25bbc85103ea)))))) (q (q (q (q (q (w 0x6a5c4c87d02fa 0x3bdc423401b8d66 0x26bc09d897e9753 0xb5c0ee8db497ab) (w 0x2bd25f2c9710df2 0x199c44d4af59bd2 0x1b363668ade97e3 0x1dc259892103b5)) (q (w 0x2fe63908de09243 0x268a5fec10d03b1 0x1de6003819b0ef2 0x17225cec0e91739) (w 0x1b346f04c0992fa 0x302e01781668d9b 0x32e260cc2eb101d 0x4ac4384c2d86f2))) (q (q (w 0x30ce25089f090e3 0x276a249c0850925 0x7fc16a4c4980ee 0x31ae3be862485ab) (w 0x31b617682f51c91 0x28762bc8a1d0af5 0x1eba63dc1ff0799 0x2fc439f8849079a)) (q (w 0xf345f88802879b 0x434198892d077e 0x32cc04f8053003a 0x226404d801b0116) (w 0x331a1e6c2a50612 0xf3619883cd0bb2 0x24b46a782c516b1 0x3484172492d86d6)))) (q (q (q (w 0xc8c1e6892d16b3 0x14c152801d06d6 0xc245ac43cd8036 0x1ac41e643098646) (w 0x201c657879c879b 0x20040fd8ba8925b 0x394a117c22f0f96 0x23524a1c3f91286)) (q (w 0x2d664d9813d0662 0x1fea5d4c2f51095 0x15740a0492d925a 0x1fbc4434c8596e6) (w 0xcc409d88d48fdf 0x321e28384f291ab 0x67449585251609 0x2fc4441492b8006))) (q (q (w 0x21042d88928995f 0x39e41fc45b18ff6 0x20944204cb5909a 0x32e642f87e110ca) (w 0x1fec40083b30ff1 0x24c443e43b3900e 0x211a3fdc8870fda 0x39b422888af17f2)) (q (w 0x2164498885697f3 0x1f863fd8bf90fc2 0xece4008d330765 0x21223fdcd490e7d) (w 0x22bc5f887211bc2 0x160c3fd49319cda 0x24c4432885710b2 0x21aa3fdc3b30e72))))) (q (q (q (q (w 0xdac1988cf915ba 0xfe473687f89263 0x2002660c7290df2 0x26f42494cc39a66) (w 0x1a1449844939cda 0x366c32d84110d06 0x1a0e19886a70646 0x8cc659818b0795)) (q (w 0xf34175493183de 0xf365ac836b054a 0x1a4c2fa86050ff5 0x4342098da5190a) (w 0x36924dec3b9077e 0xefc2fa87fb0c0a 0x2fc60b4cd18772 0x4bc08381cb0176))) (q (q (w 0x1a4c53c8ce510d6 0x4342bc89bd19a2 0xee41ef80af101e 0x26f65fc8738817f) (w 0x201c40088a70ff1 0x229c4de873e914f 0x1a4c2998a7919ca 0xee41df810d19a2)) (q (w 0x1a4c7608da4937b 0x2c1464a859d0a4a 0x2fc2be89bd0b42 0x14c02b880f0006) (w 0x8ec55740bf8096 0x3254207847f025e 0x22124dec5b7143a 0x105c3a1885d10c6)))) (q (q (q (w 0x1fec0ee85f30dea 0x229a3a1c5d90766 0x17d434985330fc2 0x26f42bc89ed0e86) (w 0x2fc6228c430496 0xc8c19783310d06 0x1abc1b58367021a 0x1acc40786a70d62)) (q (w 0x2bc025805700ea 0xee41df88d5079a 0x1a4a05fcb5900a6 0xd9c08081530cb6) (w 0x14542a486928cb7 0xcbc32d8141020e 0x2d6400183670646 0x2cec435465b91aa))) (q (q (w 0x34c265c4cb0826 0x181414a828f085e 0x196c3458da50c12 0xc19885791262) (w 0x14c02b86af0d4e 0xf340578b590096 0x1ac405f823303de 0x502057c6b311aa)) (q (w 0xa545d2816b002e 0x1a2c6d286090c0a 0x8ba00bc3b91382 0x29e4672886b025e) (w 0x2bc35180170d26 0xee405f81ef0466 0xcbc198805700a6 0x2d64001836b06ce))))))) (q (q (q (q (q (q (w 0x5e35886b311aa 0x2182057ccb1108d 0x32205fca7919ca 0x36940318295051e) (w 0x7bc1198cb30316 0x105426f886a8cb7 0x2e945b284631a56 0x369466886090c0a)) (q (w 0x1ac432d880f0d4e 0x12ac44344638d66 0x1d1c24786a399d2 0x13fc65685b11982) (w 0x187e225861e8b63 0x33c06681550475 0x17c22a85b10c3e 0x118c6228c430592))) (q (q (w 0x43419883b9077e 0xf3440786a70d5e 0x1acc35880170cb6 0x32d20aacb5911aa) (w 0x32c17684a10c4a 0x12ac31242c98192 0xb2427f8cb509a6 0x32e409782270476)) (q (w 0x27ac390875d10da 0x76437a88af1d32 0x1340c589ed0766 0x196c0aa816d033a) (w 0xc08683310bea 0x203c35386b116b2 0x1abc46a86b3079a 0x2fc3494017802e)))) (q (q (q (w 0xdac1b38331002e 0xdc60b40178d06 0x114465740378632 0x2fe40287390e7e) (w 0x2fc0f78deb0465 0x154c2a48107006e 0x14cc495886b025e 0xc08686930bda)) (q (w 0x32ca01bc5d9101e 0x132a05fc1ef0192 0x13c02a80cd1896 0x556001842f00ba) (w 0x2f9408c877d1259 0x2fc0aa84ff195a 0x18243028295051e 0xdc2fa868b04a2))) (q (q (w 0xec4151804f00ba 0x5c14c80550756 0x1a9c1e6880f0d06 0xcbc19886b30d62) (w 0xdac1b3810d0646 0x5e46a86af16b2 0x176474c81d710c1 0x6740c589ec806f)) (q (w 0xdac1988036817f 0x3a044374017802e 0x55628d8490806f 0x22fa0ebcba90c49) (w 0x147c59542278452 0xa3e4a588af02e2 0x3c02151c721100a 0x2e346d3833100b2))))) (q (q (q (q (w 0xddc5be83bf0fba 0x1fb443982f51bc2 0x119a164c6af0d2a 0xd1c19e82991802) (w 0x38fc53b8081077e 0x5b40bb8331171a 0x22bc54b828703ba 0x1fc408a82c90e42)) (q (w 0x1f6c3dd87df0fb2 0x198c74c867103e2 0x201a040c6950ac2 0x145c4b784530d5e) (w 0xece280864e867b 0xdec1a1869b0576 0x1b9c3c781af035a 0xcf40d7c171051e))) (q (q (w 0x9f42c386630cd2 0xaee55083d107f2 0xdec1a182ef0765 0x1b9c3c7880f035a) (w 0x209c0b8828f0652 0x19a433882bb1012 0xbb41bb85870cc6 0x2a841e883f904fa)) (q (w 0x6b40d78802835b 0xf4455083f904fa 0x161c331866d0cd2 0x23ca0d6c2a31096) (w 0x43444c88051166 0x36a4135837714e6 0xa7c40786af0012 0x6d46d3816d030e)))) (q (q (q (w 0x6be74c83df171a 0x9f64bb8db11b0d 0x1c841b788af17f9 0x203c04082c9072e) (w 0x1f6471f816d04fa 0x6b434a8561035e 0x3a64198824f1096 0x2e342eb8ae68103)) (q (w 0xcc428b87e307be 0x4ac53941af9d32 0x195c6d4826b073e 0x6bc04087f107be) (w 0x3a640d685610cc6 0x203a040c24b049e 0x20459041af8602 0x5b44578a968103))) (q (q (w 0x202450487d50e42 0x282c1c482ed07f6 0x2d7c17483771706 0x98a13ec5d704ce) (w 0x3b4574891b13c2 0x1dec54c8d350f0a 0x198c13e42638662 0x1abc3f8427d9d32)) (q (w 0x94417a83db0fda 0xefc1298261119e 0x33bc361428f8532 0xa3c5af8a73068e) (w 0x198c28b8a0d14ee 0x3a6419883b7101e 0xfdc45988088547 0x29cc1bb8b83021a)))))) (q (q (q (q (q (w 0x272c34942bb96be 0xd345548b5d15f2 0x17944a482510fe2 0xebc15d826b04c2) (w 0x175c1df82a302da 0x198c03a827d076e 0xb2213ece990662 0x99c457880f0e42)) (q (w 0x1f8c3ec87f103ba 0x36a41b78949021a 0x3a6419886630a2e 0x225474187f08547) (w 0x198c33682a31706 0x3a6434a826304fa 0x347c15442a38a2e 0x6d46d3894905da))) (q (q (w 0xefc40487f113a2 0xaec1bb8b83021a 0x5b41518b5f14e6 0x1a54131827d0cc6) (w 0x2022151c5171d32 0x2e0c08683f7124e 0xaee5af8a7306ee 0x203c47b828f1005)) (q (w 0x2d4c1b78947021a 0xefc14c82bb04a6 0x9f41518b8d14ee 0x204590833104c6) (w 0x198c3368e990a2e 0x212c0d686950ac2 0x6b603a87968103 0x286a040c081106d)))) (q (q (q (w 0x99c66a8003191a 0x3a74358888284c7 0x200c28b88ff0cda 0x101c174427d8cda) (w 0xa8e0018cfe851f 0xaee02c89c919fd 0xb263b980c7156d 0x225a19ec267101d)) (q (w 0x9f63368f2304fa 0xece24f84790939 0x1e8c3fb8dd51891 0x9bc0368af2879b) (w 0x1e6c3198e5280db 0x26ec3c883a704df 0x24040be86f10e2a 0x5c1b9442f8b06))) (q (q (w 0x12dc6b38cf488a3 0x118e2128b0909c2 0x128443f875f0b8d 0x65405f819d0dca) (w 0x119e455816d156e 0x9441c986630fa9 0x17a44368b5f068e 0x12dc24f8a470f0a)) (q (w 0x2e9c15f805500ba 0xe4e0da86af0662 0x14c2338a471e3d 0xefc1c983bd00b6) (w 0x1abc3548331036a 0x245e48f208727 0x13ac09a853088cf 0x2479084ab884a))))) (q (q (q (q (w 0x1abc45c86af0726 0x2e9c55b83bc8727 0xe4e1c988848997 0x12dc28685031be9) (w 0x12ac00484cb08c6 0x2d4c1ba44638662 0xafc1988a711bca 0x21fa280cb8d14ee)) (q (w 0x191c53783ff0df6 0x119c5c683bf0a02 0x37621ffc8ab0012 0x27643b3880f0e52) (w 0x131431685c90f6e 0x6d426583bf0942 0xcc410a866307fe 0x1aa4357846310da))) (q (q (w 0x1abc2318d3d1096 0x51e4428393028e 0xe4e6fa80f10a01 0x51e35781471171) (w 0x17c400e862713e1 0xffe135842914e6 0x118e013802514e5 0x51c69783ff0bad)) (q (w 0x1ad435486af10ba 0x1a3430641478036 0xffe48585f1153a 0x376c2b8869f1719) (w 0x11ac2eb8a990c7e 0x119e6d480030662 0x12741d9849f07fe 0x36a41988023003a)))) (q (q (q (w 0x119c24f43ff88c6 0xdd400f826b0766 0xffe231833107fe 0xeda233c01f1e79) (w 0x196434f8a5f1416 0xcc431f8ddb0d0e 0x17c43468ef0876f 0x4f400d83b70bae)) (q (w 0x36a42318a730256 0x1a1c796450188ce 0x140413585d70c7e 0x51c1988da907fe) (w 0x23c415f8b9c87ff 0x147e5ce80088a03 0x1ca43ae845312ad 0x135c291874f0e9a))) (q (q (w 0x34ec35d869f1bea 0x304c55a4587877e 0x291c43686c30b0e 0xd1c08683b70bae) (w 0x161e5af8b83036a 0x2b5436145b19132 0xedc2eb8a470b62 0x17424f841719de)) (q (w 0x12841d782bf00aa 0xd1c5af83310996 0x1b1442543b7836a 0x182626185b1900a) (w 0x16145a8461f8466 0x2bb442986ab108e 0x21143ef81d90de2 0x33bc2c346278ff2))))))))) (q (q (q (q (q (q (q (q (w 0x1ffc576880b07c2 0x1c8c45781d91306 0x16c1a388f30e42 0x62c0ce8627082e) (w 0x4340b681b5077e 0x14c175880f032a 0x2d7c1bb8331077a 0xfdc459880687c3)) (q (w 0x127c30f862707c2 0x6540ce805b00a6 0xedc1de816d0316 0x6d41df8b5f06ee) (w 0x43419884cb0942 0x378447a85c6876f 0x1dcc261880f18e6 0x12841fc82ed151a))) (q (q (w 0x1d74390805300b2 0x8cc261806487c3 0x20042c285c680cb 0x2bb449c880b0d56) (w 0x203a2c3c7230e4e 0x3784176861f8ee6 0x260c3ff858707f2 0xf8445781d9100e)) (q (w 0x6d41df833100ca 0x6540c5816d0942 0x130c3d24065833a 0x1f7c31381f30466) (w 0x6540ce80650ff2 0x6d41df816d0316 0x43419884cb0942 0x175c2948a9880cb)))) (q (q (q (w 0x9420f9c49f0d7e 0x7cc13085e91326 0xafc02a805d093e 0x6d41db806514ee) (w 0x29dc15f8b5280cb 0x18fc34f8dda83e7 0x36c447243b78662 0x127c1db85e904a2)) (q (w 0xd340f9805b00a6 0x1941ba836f050a 0x329a032c331036a 0x94451383870bd2) (w 0x7cc0cd828506a2 0x1a7c48d841306ea 0xdbc00483930d0e 0x130c3c643e18662))) (q (q (w 0x202a265c9770152 0x76c3ff87d915da 0x161e3908723115e 0x214c0ed8aed0de1) (w 0xfdc3fc87df108a 0x2f42ea45878b0e 0xf8403a858703de 0x38c35d891b0a1a)) (q (w 0xf7c0b6819b0322 0xefc0f9869f14de 0x944343839f06ee 0x194004839306a2) (w 0xcc41ba836f050a 0x246c20984ca817b 0x1fe20f9c6870d76 0x8cc0ed880712be))))) (q (q (q (q (w 0x1c3c36781f30d56 0x24dc1bb807505b6 0xa6440783870bd2 0x30bc47d816d0336) (w 0x2f45c68da70cae 0x241c9835104a2 0xdbc142825300ca 0x2205ec33106ea)) (q (w 0x2f41db8b8d1a0a 0x2f6032833106de 0x140447889470551 0x7ce03280bd0012) (w 0x1c841fb866310a1 0x1cc0f78275115e 0xaa4505809900ea 0x1a1c537865d0826))) (q (q (w 0x38fc0f9837706d2 0x38428083550d3e 0xe4c47880e90262 0xefc58c800910da) (w 0x19405e810d0a3e 0xcc400d83ff10ba 0x15746054065828e 0x117c24f4073872e)) (q (w 0xdb205ec0a5084e 0x28c0f6414788a2 0x9d635a889883e7 0x664050813703d9) (w 0x97c1ca81468553 0xdb6132880e86ab 0x31542738f150bad 0xe4e26689c2870f)))) (q (q (q (w 0x29c21dbc25f00d9 0x194431e43e1800e 0xe3e002838e87ff 0x314a1c6c17f0719) (w 0xa843ac4451800a 0x140611a8b128997 0x362a28fc1b50a3d 0xc6aa4587938a)) (q (w 0x108620784208c4f 0x30b2316c007127d 0x7d4239463383f6 0xaee02982ba83eb) (w 0x355a1c9c0030725 0x6544eb4473814e 0x193e6af8ab08c7b 0x126a328c2f71241))) (q (q (w 0x8da32bc4c3012e 0xc15d41e383c6 0x196609a870a8577 0x1ca31ec09b0c79) (w 0x109432740738256 0xbcc45b81da8c9f 0x155c6cf465b80ee 0x1a5629986dc8d07)) (q (w 0x27ea362c2930be1 0x6146ef46e5830a 0xbb44c2880e8dcf 0x1ce60ce8d648e17) (w 0x201a0d8c1b10211 0xbb471347438d52 0x14c40c98b1a8eb3 0x1d7e2738a371bae)))))) (q (q (q (q (q (w 0x30f23b9c80d12b9 0x323421280030816 0x37f23c7cc7f18f2 0x1e6e2b5856502da) (w 0x20d212cc259101d 0x190213ec66d04fa 0x160c3e447338e66 0x17242e3853b1e36)) (q (w 0x30c43e547e18a2e 0x36bc41047fb9e06 0x1f24089881a90c3 0x68c02681d290c7) (w 0x3afc0e641a38352 0x1f041c2883c912b 0x22ce1f1856e914f 0x1eaa45bce69101d))) (q (q (w 0x1e8c3d287b917d2 0x202c5f487f8917f 0x212a46ac7ff0fee 0x1eba472c837139a) (w 0x29540ed48f19856 0xcd432248fb9b92 0x14c0d4490b89d6 0x1400380aa9243)) (q (w 0x249e55c88968157 0x2b7a0e2c1c510a1 0x74a495ce310dde 0x1972496c107047e) (w 0x19bc41a450d8a1a 0xd7c5bd48139026 0x1eb467488be9263 0xf1c75e8676917f)))) (q (q (q (w 0x201c17e879c8cef 0x235646a893f8ff2 0x21924a3caab03b5 0x1a3c4aa49578b06) (w 0x68e0d181cc92df 0xbaa0e6c95710ad 0x86c48f48ef91de 0x260e738862492af)) (q (w 0x264e2bc8c9d0af5 0x10124dec3c7159d 0x1abc45c440588ca 0x27162608ba69387) (w 0x3e2e2800f0b85 0x1f9c423820b0f59 0x129c420420d841a 0x129c41c45c3909a))) (q (q (w 0xbc0d881689397 0xbe039812b072e 0x17142e484a51c19 0x1ef41c2880880e7) (w 0xddc1b789e50276 0x3e621c80f88363 0x106c25b8d670979 0x13ac2558c3e897b)) (q (w 0x179c1b949d78666 0x278609783970a5e 0x21e24fdcd7b101d 0x1c8439e4a0b97e2) (w 0x5c46e887dc943b 0x212a0b8cdc71062 0xde442247dd83f6 0x7fc3634a378f92))))) (q (q (q (q (w 0x295642684ff0f66 0x2d7a52fc4630859 0x2272362c2610d8a 0x14f43de4a6f8cbe) (w 0x15c5e3453d9012 0x29c646d895d093a 0xe143ed801b0fbd 0xe5c707437d86fa)) (q (w 0x171c07c85c48fb7 0x1d741fc83f701f3 0x1bc445786e90e42 0x290c00046e9878a) (w 0x2a860028d02951b 0x2aa63f8821b0f6d 0x20721bec37d0f75 0x6c60382d906c2))) (q (q (w 0x1bd442387150e1a 0x1dc76281f50de2 0x221c3f3880105ee 0xd8605a815f111a) (w 0x12cc3ae8cb71149 0x5bc7628947115e 0x1b5a55ac80500ee 0x18416c81dd1c5e)) (q (w 0x251c4b886f90086 0x1d9c308860f0ec2 0x16e417b8ba300ee 0x1fb441d87d90fe6) (w 0x2d40af8361156a 0x12bc21c86128087 0x1a642e3829b09fa 0x163c1d485a517d6)))) (q (q (q (w 0x1e4438a816f0792 0x3b14457875d0de2 0x10ec30a406180ee 0x16943128a4f0b16) (w 0x229425982f70ca2 0x1c544f5875d00c2 0x3b1437886f5115e 0x186402807702de)) (q (w 0x3400981750da9 0xb640ee81db0172 0x25c437c86df0292 0x36a006c07705ee) (w 0x9143ef85fb0036 0x1dac13d8281136a 0x19ec21d8697158e 0x1df42d286250c46))) (q (q (w 0xbdc03b800d0ece 0x1fb441d87d90fe6 0x57c1b0804300c2 0x1dbc312400d816a) (w 0x20ca009c43b087a 0x1f9c400884703ea 0x1862ef827e8087 0x2e619980e912ed)) (q (w 0x36e270854b0a59 0x67a0a4c2070fcd 0xa54730415f956e 0x9ee1a981ce848b) (w 0xa060038063020e 0x8ba14ac01b1095 0xa6e00d81ef0e36 0x1b1a0f9c13703e5))))))) (q (q (q (q (q (q (w 0x7ca1b0c2f300ee 0x145434941f38332 0x4ac016839702ce 0xea62818162805b) (w 0x1942ec8af110d5 0x1a340a343c98912 0x200c1b087ae887b 0xdd41498d98895f)) (q (w 0x7ec40444fd86e6 0x157401645158faa 0x24c03683b311ce 0x1abc305402d99a6) (w 0x59c11689d30822 0xf2470f409382d2 0x38122c5c00304ca 0x1a9c2de460b872e))) (q (q (w 0x59c0b485130382 0x641cb812b0aba 0x182c013801f0766 0x4ac049802c8383) (w 0x9c12f826b072e 0x19b441a402d8032 0x18e42bb827c8127 0x274c0178cab0892)) (q (w 0xcec01689ef09aa 0x21b43578ae30692 0x7bc0b381c100da 0x9ac12f855d02d2) (w 0x7c1d980050792 0x182c00c858b004e 0x6635383970256 0x201c5ff8b47152d)))) (q (q (q (w 0x2f0a016c7d11072 0x1abc016402f8bfa 0x23cc1fd82f105de 0xf2443682950016) (w 0x59e00c858b101e 0xbd4016802f0125 0x288a005c00b05de 0xbc2fa88391866)) (q (w 0x2c33688351786 0x1fdc1c081dd00ea 0x1f0441987e91baa 0x203c1e4886d052a) (w 0x2e0b380190b16 0x18ba016c02f1131 0x227a017c26b026e 0x1be4005816796fa))) (q (q (w 0xbd4312877d0e52 0x27c414a84a1005a 0x7409e829b101e 0x1a9c3588e0f1c3e) (w 0x194017862f0d1a 0x17d413580030912 0x2e57885d91786 0xb65bd88b1154d)) (q (w 0x2862017c0031a49 0x9f44364169803a 0x21b400c87cc8383 0x1ac400585330b5a) (w 0x225c3948c9284fb 0x9f42e486a70ece 0x1abc46587af106a 0x12bc3b3427d8016))))) (q (q (q (q (w 0x14cc27985c903e6 0x4f452c8c7100ca 0x232c13e83c90b5a 0x2c35780050912) (w 0x9f6244806483e7 0x295416c85df1445 0xcee2e4876712e2 0x6c19d807513d1)) (q (w 0x1a9c46a433b8a66 0xe0605189e88693 0x1ac400d833b0692 0x109c16886af1022) (w 0x4f452c84e70b5a 0x2fc4336827d10da 0x1ac41c0433b83e6 0xd262d684270d5e))) (q (q (w 0x1d447d86a71129 0x17142be806d007a 0x1c8439388af1272 0xe2c1ca83fb020e) (w 0x2044005800506ee 0x14cc63884270d5e 0x6c2d68557047e 0x139c1a48e930d62)) (q (w 0xf613e813d14b2 0x233401e83b706e5 0x4f419d84a10692 0x2c3368bf110da) (w 0xf60f982d10d5e 0xf41f2813d1871 0x31424e400b8016 0x4f421389e90052)))) (q (q (q (w 0x994174858b0b5a 0xf635786b1014a 0xf4407800b1109 0x16b2005c2950d62) (w 0x2c14d80190aae 0xe240b0400b8d62 0xf636387668033 0x211c3d285b91099)) (q (w 0x58628483a880db 0xfa40e982cd0d49 0x3c407686e283a7 0x7ce1988a991a6a) (w 0x9f6001809f1bf1 0x226c402865f16ed 0x1324263841501b6 0x8cc09785b10d62))) (q (q (w 0x2dda14dc01b03e2 0x6c11986b11daa 0x126c46d8b98859b 0x298416687810002) (w 0x14b42ea85b114ca 0x7c42a8829b025e 0xb3600d823303de 0x346420f84511c41)) (q (w 0x1414166841b088e 0x15442ea852d0d56 0x7bc14d812f029a 0xa6e00d81f10466) (w 0x8cc358866316ed 0xa6e14d886d0036 0x11840338ba700bd 0x203a033c08d156e)))))) (q (q (q (q (q (w 0x26c40740918122 0xcc662f880e859b 0x294a19dcd1f101d 0x6d46324349849a) (w 0x344c56c4381877e 0x17b41498d728753 0x13ac47585308527 0x38fc5048164876f)) (q (w 0x38fa1e4c0f101ce 0x3f61e480f501fa 0x7b41ba83b105d5 0x23ca132c0a104ca) (w 0x2240f243c987ea 0xa9460141e58302 0x212a1f4cd590c7a 0x388a1fac7b105fa))) (q (q (w 0x18ac16f44518d5e 0xb7e2128b9718f2 0x1052257c3c70e59 0x138456e44c98766) (w 0x2b72289c4110a92 0xe0c50e455d9bf6 0x44c553458b841e 0x17660998ab08b73)) (q (w 0x388a2fecf0d10b9 0x5cc3dd460b8d66 0xd6c51b8379074e 0x1d9c39486d107ee) (w 0x27b442585c5139a 0x153c29986a706b7 0x19c44368e230aae 0x13ac2ec46118c16)))) (q (q (q (w 0x102c051809d0012 0x1d7c3848a948bb3 0x2ee4633461389ce 0x1a143204337866e) (w 0x1ac0c083370a4a 0x409981390012 0x17645b986130c22 0x226c7338e230a92)) (q (w 0xe84338886d0cd6 0xd7448c433786b2 0x1ca44b885fd166e 0x1a8c27f85c90ece) (w 0x86c0f2435d88a2 0x794353835c83cb 0x14cc0c089a5101e 0x184c308860b0a9e))) (q (q (w 0x388c2a485d916e6 0x226c338886d1cce 0x388a0f2c3370cd6 0x1a2c30045fd8d4e) (w 0xd7410d87708c5f 0x242fe862f101e 0x1844305854f0a66 0x15242ec81e5066e)) (q (w 0x399c7118b730c26 0x19c4436866b1136 0x14cc397835c8c5f 0x18440bf860b0a9e) (w 0x15242ec8b730c26 0xcdc3178e671c46 0x19ac44d867110da 0x1e9a1aece230d4e))))) (q (q (q (q (w 0x217c3e28841161e 0x1d7439487410922 0x25435185c90ece 0xd744078a1b00ea) (w 0x13ac29884170bd2 0x176419b81e50c5e 0x11441d0866b1136 0x155c2a785331cce)) (q (w 0x19c44368e230a92 0xbf43dc41e58c16 0x28cc5bd83fb114a 0x5fc1ad42fd88a2) (w 0x153c29981ed1882 0x7941ff860b0aae 0x21b427581331c46 0xcde335889b0ce2))) (q (q (w 0x1d9c39482fd1095 0x25417ec6a30b92 0x4cc1ff8ab1066e 0x1144335889b09d6) (w 0x155c2a785331cce 0x182c338886d1c46 0x114417e409583ca 0xd76053840a866f)) (q (w 0x1a9c1ad8391066d 0x19f404a8c5906ba 0x399c1d0866b1136 0x15242ab854f0a66) (w 0xd64338886d1c46 0x281204ac1e50c16 0x25cc6e08c6914f2 0x14cc733835b0436)))) (q (q (q (w 0x21b471185570a9e 0x79430583590ce2 0x4cc66d4337812a 0x139c62c8193000e) (w 0x1e3c353833686b7 0x399c1ad8549012a 0x226c1d08e2303ca 0xd64338886d0cd6)) (q (w 0x2543c786a705fa 0x399c228860b03ca 0x15242ab854f0a66 0xd64338886d1c46) (w 0x19c4436854f110a 0x109426440959c46 0x292c10d87a883cb 0x1d7417683f51296))) (q (q (w 0x212c25384d317d2 0x226444f8ebd10f6 0x26c44281e510ba 0x399c1ad8b3d08a2) (w 0x388c5d986b30d62 0x2545108c4d09ae 0x19c4436866b1136 0x288400483a106b2)) (q (w 0x226c733809516ce 0xbf6338886d0cd6 0xcde58484e103c9 0xaa1adc7330d25) (w 0x10541288487060e 0x18641ad86530caa 0xa8402e804f0002 0x178c6a782eb1b86)))))))) (q (q (q (q (q (q (w 0x14ac584841f0bd2 0x28aa1aec6a70a5a 0xffe04d85e90a52 0x1cf4390838310f5) (w 0x27b43f5884b078a 0x13c25d8a8d03a2 0x139c16e805900ba 0xd3c1a685f106ee)) (q (w 0xffc2978129073a 0x18d434986b31a4e 0x2404d86b106ba 0xe842288b671442) (w 0x399c71186a705fa 0x226c1ac867110da 0x25ba16ec0950cd6 0x212c44289cd0b16))) (q (q (w 0xbb41bb80c716de 0x25cc3f584e713da 0x93c16e82e7063a 0xffc2978129073a) (w 0x18d43498d270d66 0xe8404d86b106ba 0x28845b3800908a2 0x388c04a86a705fa)) (q (w 0x21b4335889b1cce 0xfca1a6c3590ce2 0x5b442589cd191e 0x25cc4f6834d1c26) (w 0xb7417382ed063a 0xddc693839d049e 0x139c26b86b30d26 0xffc29781290c6a)))) (q (q (q (w 0x114404d86b106ba 0x28845b380090742 0x399c71186a705fa 0x21b4335889b012a) (w 0x7a216ec3590ce2 0x13c30c831d1126 0x4150805900ba 0xcdc20a8d4f05d6)) (q (w 0xb742f086030bca 0xd7427384e107fe 0x2404d86b10d66 0x11441d086a705fa) (w 0x28847338b671c46 0x21b4335889b012a 0x184c5aa409b8ce2 0x14ec60d42dd89ce))) (q (q (w 0xbf61938d3485cf 0x369a1a6c6431135 0x3404004434f87c6 0x16921aecdc112e6) (w 0x123a1c1c2f7133a 0x15dc22a857d01b2 0x2a6c2b940d98af6 0x1e1c45784550eba)) (q (w 0x36606c816d03b6 0x69e17481a70619 0xc3607f839906ad 0x25da1abc39706dd) (w 0x49c6304399868a 0x127c02e893687e7 0x12ee32683f087ff 0x2aca264c26716fd))))) (q (q (q (q (w 0x36fa2c5cb7d0ea2 0xb946dc83b5058a 0xc9c69142e584ce 0x2902305cdb90652) (w 0x12f2308c6410d0e 0x109453844bd8822 0x18be18f8db88c27 0x261a31ec19507d1)) (q (w 0x308a321c57f0b02 0x193625c83b300de 0x239c20a841b1661 0x16745b98dec8ca3) (w 0x315444d467d8b42 0x1e8403c88168da3 0x1b5e3a384908dab 0x20243db82011115))) (q (q (w 0x1c2600d88208dbf 0x226a2cbc5970aed 0x2a8444d46458c8a 0x1a7e34f8a0e8e5b) (w 0x7fc36f86b910a1 0x203a35cc7b71012 0x7ec3cc408b8116 0x7fc3de472f8f3a)) (q (w 0xe9a397c72f0422 0x15ca399c17d078e 0x15ce2328d911b26 0x9e420d8bef0725) (w 0x11942b98a6512b6 0x15ce359874884f3 0x34fc404473d8036 0x139e273889a8ec3)))) (q (q (q (w 0x226a193c3271135 0x195444d432b8656 0x18fe31f889a8cab 0x226a320c6411135) (w 0x18dc44d476b9222 0x18ee31d889a8c6f 0x13ca31ac6351135 0x138444d44f38c62)) (q (w 0x1396272889a89c3 0x13d2278c63109e1 0x13b444d44f58c62 0x13ae275889a89db) (w 0x226a31cc6391135 0xcd444d46538ca6 0xcce199889a866b 0x213a3b7c9171135))) (q (q (w 0x18c44d547718c62 0x1e1e521889a8f03 0x226a3ccca991135 0x29cc44d479d95fe) (w 0x1ea657c889a8f4f 0x226a3ddc6311675 0x1e0c44d47cd962e 0x1e163c2889a8f07)) (q (w 0x226a3eccbb31135 0x18c437b45a98b52 0x1fa6543889a8def 0x226a401cb911135) (w 0x316444d4809977e 0x213e3188a449077 0x2db2449cc571135 0x1c1444d48cb8c62)))))) (q (q (q (q (q (w 0x236e614889a8e0b 0x2e02475c63118b9 0x33ec44d49118c62 0x24663188cca922f) (w 0x226a4adcc211135 0x333c44d40b18162 0x25c64d8889a92df 0x226a4d5cd8f1135)) (q (w 0x367444d49b19b3e 0x28166d4889a939b 0x226a3bdc77b1135 0x2d7c44d4a199b4e) (w 0x28865e5889a943b 0x226a511cb431135 0x370c44d4a2b971e 0x1116222889a9467))) (q (q (w 0x226a51bcdd71135 0xf8444d4a419c0e 0x290e577889a87c3 0x226a522cd351135) (w 0x23a444d46fb8df6 0x292e752889a91d3 0x21aa3bfc6310efd 0x18c4024486b8c62)) (q (w 0xa2631882888093 0x151239fc6310e7d 0x18c444445458c62 0x1926324889a9113) (w 0x226a527c63117bd 0x2e1c44d4a35946a 0xc56318831494a7 0x226a201c6310805)))) (q (q (q (w 0x12d444d464f8c9e 0x2956697889a896b 0x2ca1eec3dd1135 0x189c44d40b38c62) (w 0x29663188db28c4f 0x6da539cd051135 0x444d41b78c62 0x187630e889a8003)) (q (w 0x226a2b7c56f1135 0x236444d4a799b9a 0x6d60da889a91b3 0x226a187c30f1135) (w 0x173c44d4a879bda 0x2a5e3188ce48b9f 0x1a8253bca771135 0x18c423446a18c62))) (q (q (w 0xd2e318834a88d3 0x226a4cdc99b1135 0x2e3444d4a3b9476 0x196032889a9533) (w 0x226a54dcaed1135 0x147c44d46e38dc6 0xce631883388a3f 0x226a550c6311789)) (q (w 0x1a0c44d4387870e 0x1d7e3af889a8d07 0x226a238c63108e1 0x18c4643446788ce) (w 0x12ae255889a956b 0x226a231c4631135 0x18c44c94ab99762 0x1b16362889a9327))))) (q (q (q (q (w 0x226a459c8b31135 0x18c45054a8d951a 0x275e4eb889a9417 0x226a485c90b1135) (w 0xb7444d4a5f94be 0xe061c0889a85bb 0x226a1a7c34f1135 0xedc44d42fd85fa)) (q (w 0x17662ec889a876f 0x226a1adc35b1135 0x2a1444d4337866e 0x36e06d889a950b) (w 0x226a05cc0b91135 0x144c44d43a98752 0x7ce0f9889a8a27 0x226a563cd6b1135))) (q (q (w 0x18c40dd4acf984e 0x182e305889a8377 0x226a308c6111135 0x1c1c41c46318cfa) (w 0x226e2138c4e8cfb 0x3c6256acabb0f3d 0x4e41324ad9964e 0x207c46d825095bb)) (q (w 0x30c014842b0bae 0x1dbc20a40c3863a 0x11b42108487103e 0x90403886011b5a) (w 0xc1c6a989ff0056 0xba414f86190186 0x4e40f5800305d6 0x1ac401885b70d5e)))) (q (q (q (w 0x66456e80a10d4e 0x2b54441407199c2 0x135c41081ef0cde 0x9c61e8a4d0a66) (w 0x1ac44f6807104d2 0x5b401880030d4e 0x4e40f58ce10332 0x208471180a115ba)) (q (w 0xc44d407195ba 0xa7e35b80708187 0x145b48aa11499 0x22123b7c0270332) (w 0x1ab426b89ed15b2 0x2c941d8876f0c8a 0xc411181ef02da 0x1435982690bae))) (q (q (w 0x66406181eb053e 0x4e4038822b19c2 0x7ac03884070142 0x1c414780a10272) (w 0xc6050813903d6 0x2632038c95b1989 0x139c4d140a18062 0x6fc1a9810a8187)) (w 0x14b407a81590a1e 0x31d419a895b09d6 0xc433580090266 0xf58142))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,995415378846400626),(5,136903090692231),(6,623994323613861535828511416337),(7,871582330290318916059782643791),(8,8486213921819201118241),(9,279801350429790208583092281358),(11,1121499123834839191),(12,55315034689386229911437448),(13,1581239),(21,1080987069898670224),(22,309512515282083774287235506198),(23,932347389729431687),(24,968376735967207559),(26,1040450275608486038),(27,39881180549390833732995647108125417504),(28,34155991763778151293124625),(30,106690101873919229694304270),(32,111527207249060129654824974),(33,4543735176413940246811616043212814),(34,100957481194278136622710854),(35,124836680667673518697349151),(36,16644882547),(48,36271648728984866989113383),(50,102816619053134),(51,936862535705043083),(54,871582331471090706600543387680),(56,6936818041062712983666),(57,123323420671523352985853984),(62,8043483056850581823504),(64,58034269075629479643529248),(67,1967621540027786818095107115581469),(69,79724190720046),(72,79724190687278),(73,126456320155706),(74,977368534273679392),(77,788217349924118560),(80,968376735967207579),(85,927828394523099279),(87,8265006121920630620221),(88,1098981675721973874),(89,8523413677836462268531),(92,8523220017003292156018),(94,8080642292017880490119),(95,9298167922280885215325),(97,8080642291464701821042),(104,37222603098597377640259602120770150536),(106,309514329630138465305336471574),(107,911220587444230069240163860512),(108,542281209391555010140188172302),(109,968391028141899890),(110,7932924198398517813393),(111,127242468005662085500534803),(122,7932942221043364347959),(124,58491792259051910611248842437237645338),(126,343040518906877851178566094303334310789267),(139,105563586043937),(140,14508844018487257410486286),(142,968376736504135827),(146,87421443252359),(163,1121499123901980838),(164,8264843959344669401113),(166,1013428126947156118),(170,12322825909438941618190),(175,936862532618076299),(176,7859263322892843270280),(179,11807051150018298118176),(180,114363102060679),(184,8043618172539943247899),(186,1751932692720738310),(196,990912328638898323),(207,932332544376094859),(209,4462669911486872350414054800654482),(210,123709286916303),(211,596754805238559823592804253838),(214,1950137255880548374),(215,97318390079534),(216,74961333740315296645193758),(218,846779546564911218),(219,16644489331),(221,8523409193480435769459),(222,7932924208295196278922),(224,76170813119897923394715680),(226,9150593972440189042721),(227,4685689757393953241241532473016346),(230,9298140911124588765262),(233,76473561092620302077370516),(235,13577668391508072071215),(239,240188176272882659873069162527),(241,64986662715332832934453383),(242,8523364152535823220878),(248,864778000343957537),(249,8338910223695779127410),(250,19647221500728248306376718),(251,3579078221848289452046),(260,8855139800492855271457),(262,1008911880117420065),(265,1008911879848984609),(270,14832722075),(274,1013428124329910414),(275,8302003207705168330897),(279,1008911880251703329),(281,1008911880251736097),(283,968375087236645023),(290,128102769434758),(291,126457663111246),(292,222104838832168),(299,102816485187731),(300,100616656707630),(301,792729753027223687),(305,69823804974949733995307183),(306,6899906538517120073863),(311,517286689366230118061172669833153459150879),(312,69519950035413761118060678),(314,1843312),(316,1013430327111704715),(317,66497598520821549844570252),(318,8486434621845811880075),(319,36271648864101102483046444),(320,4462655047742850250367179798225035),(323,86446239720617418101612566),(324,74962256293718162583183475),(329,9150666051479267647654),(330,1499200),(333,824245603696648223),(334,2140056523923073073162),(337,1035945575932190859),(340,8080516178032161185927),(341,8486466158038588162219),(342,136355549855856),(345,4612122915974116933661),(349,7896138809287613046923),(352,10551893412126692392977),(353,131957301805227),(356,7637740264971633303691),(358,87420772114478),(361,1059696320886729280101571313679),(362,10551830369978246414353),(366,4685781378257443082445601746600050),(367,72846304045475188767637681),(370,8523238035801391882410),(371,240188176272914189469111025689),(382,68312352552513623454531698),(383,8523382168583667310797),(386,1085468127255666827),(388,72844680538322124993282214),(390,75264635128894884081279129),(391,6936818041063652671602),(392,37222805922695227471906260298668179487),(393,29319808829438023770046493),(394,981902925864427635),(396,1080969475564880016),(397,1013431422864801934),(402,968375087236817043),(403,100617462112370),(404,1040432681274704047),(405,102816485367922),(406,99517816004722),(408,6863013032226349703214),(409,100617327632498),(411,69823436044572410126647410),(412,6899902032168378056819),(413,96767157788718),(414,127005875298350),(416,1116998272919207993),(417,114859759342597481028821024),(419,103916131229862),(420,1080969475833340048),(421,616564265231618840321659682931),(422,1099002567986659442),(423,9334894775044075135090),(426,1121499123834757255),(427,1121496924475826326),(429,616567892599378012461369319538),(430,968361891486474385),(432,15975173127648921772049),(434,34155069282441135797829663),(438,100616522227758),(445,14020088509750529499165),(446,702645112874147868),(448,76169078846690581281251389),(449,279803768724034196522601160718),(451,8080642276072411545714),(454,824246153520504977),(455,8486470650642897944723),(456,716158662213771398),(457,7674777888649368551563),(460,8523229028602338467990),(465,100953275899579284265820174),(468,76171477238713925323776114),(473,113813212414094),(475,8523364136589078978674),(480,123158187483167),(484,279803768576604373966018437152),(485,66496823744058005491163275),(486,35560621806667775719124744226172354592),(487,1842040971433844776),(490,1040455771018895529),(491,1753203),(492,869297543829495962),(494,9334894775044410531954),(496,134150553231474),(498,1884374),(499,2292152473388800892537029227970585),(500,56523739143566725542404230),(502,65289927079803932852248712),(504,1837521980254421017),(505,8523224525002308313241),(506,105562780868657),(510,990912328638808198),(511,981898531509198990),(512,136353804320784),(513,7785363769252576936051),(514,986402131270672523),(516,105563720744993),(517,8523373161384681005198),(518,216059672625224),(528,118210990121095),(535,2535585955985303143781221217329166),(542,1121524412870746278),(543,8523382166934332252302),(546,1049459124130234482),(548,1121530461661241528),(551,309512515282083774287235506190),(552,1974327),(553,96722588789153246367678496),(556,856689267197407851383156326406),(557,3099404326940615180298),(558,136355548913776),(561,896319142465953906),(563,842273745229897842),(564,66196584758190690435940467),(568,1040449725315465331),(569,569518312424582728632111284358),(570,12765583798204147130397),(577,1753281),(578,1364634672860545038),(582,1040449725516931207),(585,23879015370789649801011222),(586,9334894775043940933771),(597,8523364149785433104498),(599,86745039536134485736423450),(602,8302003222002040750194),(603,132505379938511),(605,240187269024894923367306575878),(606,1085485721589457035),(612,8523238035801190350995),(613,1085463729074856075),(614,936862535235281035),(616,932325396946477194),(617,12987016787981905813536),(620,309514329630174497402702397472),(622,118761685377159),(624,118211795902578),(626,120410819158130),(627,120410953375858),(629,118211661160562),(630,120410684416114),(632,963886882650996851),(633,981901281160478835),(634,981902380672106611),(635,968376734893449369),(636,126458871070816),(638,8597025012095827361942),(639,1080969473349263407),(640,8301958157414907936913),(646,1135043461982658740),(649,9187514494833447780466),(650,9150296712871999447073),(655,6936818045460558168178),(668,945838393240854617),(670,9150296712869919252510),(672,12987052816778052313120),(674,136353267212366),(682,119311441690777),(685,123709622239385),(686,8486475169637500330190),(687,1040428282691068039),(692,7018003428641322255550518705471498),(695,6936818041062914310258),(697,1581238),(698,4462672394016633341968360865579150),(707,120960977617035),(709,2535541388329872973888874172645402),(712,37480131907821365445066780),(715,1139534415481421978),(722,12987016787981905428497),(724,986407080079966322),(726,972895730905047175),(727,12322785372643577421855),(728,864778000343892001),(731,1135030266232520860),(732,86441553675610017862246425),(737,8855365002463449587776),(743,6899865994574192230514),(744,1013429223841546390),(748,69823472938063306794721394),(752,1121523314097250473),(763,571993284664942018605995933830),(764,8523364149783822516363),(766,2072631),(767,1085494518957662409),(768,1044962121572802695),(771,12986944727088460570656),(772,68009789024696388256235553),(773,8892371076209278574706),(776,63475689912756135013843058),(777,1040450275608494287),(778,4575283473772280610860),(781,1974454),(782,8523364138790316728434),(783,96767426256942),(784,13577312604388730871887),(787,7932942225441410867314),(790,986401580642394259),(791,1040432681274695731),(792,75264155662188648540119154),(793,2398324453952106733582),(794,134705409843314),(795,134705409581170),(796,134704335839346),(797,124808731189362),(798,6899870500923471126662),(799,134155586650226),(800,134154512908402),(801,1747449987975569480),(802,124258908258418),(804,55617339931267281823285362),(805,131956831314032),(806,62569475050789542951002254),(807,4868350298766709493825410859974770),(808,7933054828629254725777),(809,136905641074802),(810,136905640812658),(811,1013423729169129617),(812,8486470661088258408595),(813,19647258389713345988214801),(825,15053083658781287170102),(827,623987670869231663152156336160),(828,986402681496264843),(830,8855301948774091194429),(832,1020099166546597742856454406176),(833,9187464955233519591538),(839,8855419053355559501905),(842,12987485171139580911648),(846,8080516178031825715357),(847,136355885252797),(848,6863013051470286495859),(849,1080987069696835665),(860,1116979578671136801),(862,213856219643910),(863,8486466158039661658246),(864,136349106462736),(865,963857191877664907),(866,8523287577596651708530),(867,130868618266211813188427790),(868,224851335921670),(869,224853617901608),(870,279807093454649707523289243680),(871,3514655),(872,1017933926738837618),(873,8523382168583599734931),(874,7600878292668978028559),(875,1945599024791339022),(876,1139531116342124698),(877,3481873),(878,12987016787981637378080),(879,9150593953747551846433),(880,14462787848422581518390),(881,842273745968218226),(882,986375740105891990),(883,986376289995956359),(884,710606902395427608525661249562),(885,3514653),(886,74960116147105199498666038),(887,3023135),(891,8523233532200489115763),(892,3547423),(893,990912327095312498),(894,1040449725315334286),(895,48362899542837422411882630),(896,532377691032703401500782886926),(897,3219787),(898,9335174021861613166706),(899,8855301932278463569979),(900,1581110),(901,932338592024764462),(902,3481903),(904,34155991687194967395319822),(905,3383611),(906,3416379),(909,932345738918355079),(910,3350845),(911,64685206127272410331078795),(916,3547457),(917,222656742391880),(918,8486470661086043594866),(919,711652313672458273),(920,6752228994339786866833),(921,94905288935630121780789279),(922,224306009833544),(923,179775788908616),(924,986391134678147211),(925,826971150172988688578250342470),(926,193),(927,126457662562382),(928,3383631),(929,139098825031710),(930,136351724069015),(932,2031798),(933,1072111387911702669827462397966),(934,3383639),(936,2842945),(937,1292583126337929242),(938,3514715),(940,96218407903247),(941,7896026202252887867535),(943,8523382168580378509426),(944,9150296712870456139806),(945,62871780292669494613074056),(946,121510397894811),(949,842271545871089778),(950,138554573168829),(952,117660630016064),(953,8523391176882903441610),(955,139103053766856),(956,986401580642582675),(957,1099002566443196530),(959,16644751475),(960,136352327688256),(961,124259646742642),(962,124259109585010),(963,986406529451376754),(964,23879015370781403396653070),(965,8523377664984039940300),(966,981899081869263046),(967,69823804979456633566838958),(968,3416445),(969,309519165813032273038830600224),(970,1085487920612253835),(971,1950076232918024206),(972,1017928977057505394),(973,856711332602670283501880361034),(974,9298276030116244635762),(975,126458468417626),(979,842273746773524594),(980,1121511768218574962),(986,986376289995858059),(989,8043753311868605218931),(991,126456052252696),(995,963870386419859479),(998,828762947421626482),(1001,34155733468823776454246414),(1004,1121520566459342962),(1005,1121523313090437255),(1006,105555331112985),(1008,871585958027008451779867836448),(1009,126458199769116),(1012,9003029041347177382002),(1015,8855446079355061403737),(1021,8264852999535111446559),(1022,136353804435486),(1025,69520134538887693346340978),(1028,990912325082046578),(1030,14832836817),(1032,1080959577744744497),(1033,126456320933946),(1036,15436791990),(1039,15436529779),(1042,96718677764131256539545629),(1047,8523224525001234464906),(1053,68312389450507019835555954),(1063,569508639874179046496250413171),(1072,100065758928919),(1073,8043600154838469697559),(1075,136354073329754),(1077,15436791923),(1080,100615582834826),(1081,792357796324418850233786949664),(1082,138553901891708),(1092,136354475171936),(1097,1017933926738862194),(1098,5111711971772808855189187672096916),(1104,8265123232005697019962),(1107,9150422813657874776121),(1108,932333094467510411),(1110,113813011112078),(1111,3383583),(1112,2629919),(1113,9334894770645156020338),(1114,101167352135719),(1115,842268247806033966),(1116,2031846),(1117,1292568830941724704),(1118,8264979067335235330075),(1119,343044507239979073989135416893476788502544),(1120,3383599),(1121,12986944725439260139551),(1122,2892063),(1123,9298140900131283918875),(1124,914318695957930123),(1125,6863013045421294633075),(1126,8855148803293056737310),(1127,19647258394225192691089440),(1128,1059731987518848873676346228762),(1129,11584825526706189361181),(1130,343044507118220237439298888728319677956126),(1131,1491065),(1132,990912328974811250),(1133,1121520564580032626),(1134,111610229284998),(1135,1044962122311065775),(1136,977397681265098894),(1137,990912328102273183),(1138,1135012671697158205),(1139,116562259992721),(1140,828762947018973298),(1141,6899902034917157068915),(1142,954876934080757899),(1143,932341341542989970),(1144,126456052187152),(1145,11806425149669892284448),(1146,8855419025868775497821),(1147,14206428078128464511811598),(1148,8523368657782637453447),(1149,86446239720617418101612558),(1150,968386083359498375),(1151,16644882646),(1152,10551947470165694996494),(1153,86441775180659589822799886),(1154,16644751542),(1155,16644882614),(1156,990912328437907595),(1157,1017931725836279922),(1158,1008893187613794337),(1159,1044962120431952007),(1160,569508639874179046496250486899),(1161,1013397337400287374),(1162,968374535870169230),(1163,75263971167721363864731762),(1164,121510196109427),(1165,1135043461982617785),(1166,118211527385238),(1167,824246703410520199),(1168,8043618172539877081231),(1169,19647258443769736931311642),(1170,7084234350616960573471),(1171,138553901629564),(1172,19647258394216945615552526),(1173,18777536180887004683810397234389057567),(1174,2497982945946756794163882231927359095702683788),(1175,792354167111935778407026483232),(1176,96718677547955176427749399),(1177,968361891486449817),(1178,932341340871843994),(1179,981898531508961418),(1180,3514721),(1181,2892097),(1182,1445708812874547232),(1183,8855301933380122583070),(1184,1292586425543950368),(1185,309520072249192106574746091552),(1186,120407060603014),(1187,29319698112917294823981070),(1188,102814874558598),(1189,3383643),(1190,2892123),(1191,240188176272918688670088126495),(1192,2580767),(1193,707150362641645626),(1194,29319845686888028321480733),(1195,824246153520488583),(1196,87421711769734),(1198,1040449725382910154),(1199,34154552733070276633559054),(1200,932332543839166598),(1201,120407194820742),(1202,1121514516997619865),(1203,138555109851260),(1204,136353267761230),(1205,7896026205551691227270),(1206,117660630564928),(1207,9298276030114432434290),(1208,1139547610090455154),(1209,87421711687819),(1210,138552827887740),(1211,1040432131183337622),(1212,1139531116342493384),(1213,65894168840374084862853258),(1214,2892119),(1215,136354475982944),(1216,6752228994339786801286),(1217,13577731441902855397424),(1218,932341891634380959),(1219,213310893555784),(1220,136353804664890),(1221,136351656951838),(1222,102815008776326),(1223,990912328437588107),(1224,788217906391629963),(1225,8080637785666051260531),(1226,6899911046515867697290),(1227,103366643826827),(1228,842270997189091467),(1229,1121511768352768114),(1230,1589797059895279630),(1231,1589806406616612896),(1232,986391133402873998),(1233,986403780940742794),(1234,788217356300238987),(1235,842269348257251467),(1236,932341340804694166),(1237,76171477238698530483658866),(1238,136352328237120),(1239,136354475720800),(1240,986407080079450226),(1241,842273747645841542),(1242,19647258394225192422604814),(1243,986406526632845459),(1244,1589814654229069838),(1245,3416411),(1246,37782916774043986778521632),(1247,1040450275608043655),(1248,121508719665298),(1249,1974502),(1250,1085491219147350155),(1251,1044962120432017583),(1252,1040432130981970062),(1253,8855274878243026100282),(1254,1099002568590942322),(1255,8486340029205837258813),(1256,19647110820264355939139598),(1257,116560246309013),(1258,8043712773423704948871),(1259,968387731620257906),(1260,932347939015483531),(1261,14508844000472858901004302),(1262,972895731307430035),(1263,118211795427475),(1264,75264229494199290384801945),(1265,1040455772025577647),(1266,968375087236792473),(1267,55617339931267281689108614),(1268,72543814295617704243101838),(1269,3481969),(1270,1135030266030686301),(1271,1080987070167130256),(1272,1040445877024571527),(1273,11806208971939372072977),(1274,19647110820272602746191886),(1275,8043712772873949134986),(1276,72543814259587258091184289),(1277,6789226065277897228334),(1278,968361341596418201),(1280,932332543839166602),(1281,36574175444396339576037408),(1282,842274297670066290),(1283,118208171532426),(1284,102816753819802),(1285,126458467868762),(1286,842270998531358858),(1287,1135043461982617789),(1288,1558330689396105298),(1289,113810124955694),(1290,8080610766818475344011),(1291,100615985488010),(1292,846779546565165170),(1293,837765749099577482),(1294,842274297670320242),(1295,1044962122311065646),(1296,76171477063056495614435442),(1297,1139534962686836850),(1298,1040445877024596103),(1299,103915594293390),(1300,96218677321870),(1301,1121511768487010418),(1302,96217938935951),(1303,7416487435123968778406),(1304,1080943079768596527),(1305,986406527370879090),(1306,1017931725567844466),(1307,986406526230118514),(1308,8486470663288824971398),(1309,75262532168530987465097330),(1310,7969961830324536705174),(1311,1013428127551529110),(1312,1017933924859535474),(1313,1121520564311597170),(1314,8338910223695174844530),(1315,1040449725315760270),(1316,1013431426891849943),(1317,968374537346556018),(1319,6863017558368448749683),(1320,15348200029416728420384),(1321,1017933924591100018),(1322,76171477238698530349047922),(1323,123709622509772),(1324,8080637788417044865139),(1325,8043730777923791315082),(1326,100616455241779),(1327,64685132308770368613965938),(1328,121510196502728),(1329,27506087995559712257204238),(1330,123709890977992),(1331,102266997907502),(1332,1085491219147604166),(1333,874040981626041832441477595162),(1334,8486326530506415587462),(1335,2031731),(1336,8523368657784785199302),(1337,124255217016946),(1338,83022926962826),(1339,842273747041992818),(1340,990912328840626290),(1341,1013397337668722827),(1342,9039899997201130422428),(1343,977398780709625990),(1344,29319845722916825407553568),(1345,932353984919879819),(1346,986407080079573106),(1347,69823546729544850863652978),(1348,118211594494102),(1349,1292566082363932698),(1350,8154429267762761384050),(1351,1040445325121503367),(1352,1292586425544015904),(1353,8523224525001301680266),(1354,120410617782426),(1355,1044962120431878259),(1356,846779546565034098),(1357,1032495794575179479080858001434),(1358,127007620407462),(1359,990912328639299788),(1360,981904029939548275),(1361,986391685037965471),(1362,708167595791243854139286085654),(1363,10551947470165694996502),(1364,9150310227519171952656),(1365,1292586425275514912),(1366,10551803340134145040406),(1367,515043509127709532471063355532),(1368,1040449725517127830),(1369,12765709902292852490266),(1370,1103501769634365555),(1371,114363102093451),(1372,1121520566325100658),(1373,29319845736440270149648410),(1374,900821639964467334),(1375,932332544308986001),(1376,986376289995956366),(1377,29319698112917294823981078),(1378,1085494518957400233),(1379,824250001945419890),(1380,9150593986187239162008),(1381,2398346975798534291481),(1382,100616656593031),(1383,986406525491798130),(1384,557137701925110516157045162118),(1385,29319845736439718850330655),(1387,8117553768722198642827),(1389,544757696257681158551681302668),(1392,34155991687204313848209440),(1394,968374537145081902),(1396,116010826260627),(1397,8302021240799134081227),(1400,1040455772629557383),(1402,37782289539703984942719001),(1403,1080992019110232231),(1405,856720401243413320762238025787),(1406,614085967264501865862003212471),(1408,87420973490319),(1409,29319698112943135964528654),(1410,986403780672577675),(1411,869297544366366874),(1412,1040450275608510671),(1413,123158188458017),(1414,827009236169709322316370542671),(1416,95669055742095),(1418,326707630253518696933628729457309870325900),(1420,118209782145162),(1422,12987070831177367224352),(1423,8301976171813350318225),(1425,458071970269077539887304269856),(1428,1080969475833340078),(1429,12765709898993713274909),(1430,544757697290793403921059741836),(1431,118211594018951),(1433,103915929870504),(1434,972895731106177177),(1435,11142914363599129722894),(1436,1837521980254511180),(1438,1121523315976626377),(1439,968386083359547545),(1440,972895730301067417),(1442,116008611299462),(1444,62871558931738411075223692),(1445,127008761258150),(1446,932353985993621643),(1447,1040450275608019079),(1448,29319845686869884500394006),(1449,842274846687944858),(1450,66499000698567076326113426),(1451,118207768879242),(1453,127558852821063),(1456,534854176828936409132123234440),(1457,139100906021032),(1458,121510733349021),(1459,1040450275608092807),(1460,972895730300870791),(1461,19647258430245742634549270),(1464,1121523315238314134),(1465,136903762043084),(1466,1121523315976560841),(1468,12987070831177098764368),(1469,11806479192865622130720),(1470,11806479192865622065184),(1471,842273746773524627),(1473,136901614297260),(1474,2398346971400487747601),(1476,8855419042361449373723),(1477,121510263660744),(1481,95662813470735),(1482,932332544577454225),(1483,1044962122311327951),(1484,932325396946477190),(1485,113809252556943),(1486,103366643605651),(1487,1121530463204868153),(1488,2398328957001978265617),(1491,114363102224523),(1493,1842034374364004401),(1494,10551929453568162258958),(1495,121510599155912),(1498,932353985255563403),(1499,981902930159935638),(1501,131956831862896),(1502,96218408640561),(1504,1044962121035858055),(1508,1040449725315375251),(1510,74962256293718160435437736),(1511,34155991763780352463994912),(1512,435805674616520401644369838214),(1513,74962256293718160435380270),(1514,1117015863561740384),(1515,824246703410593939),(1516,824246703410585742),(1517,932333094467453073),(1518,1117024664621359281),(1520,116009685147786),(1521,1022413884181561479),(1523,136353335009462),(1524,309514329630138468605683433504),(1526,968387729405624455),(1529,851283145454321821),(1530,103916399558813),(1531,1842004685268148230),(1533,123709890822301),(1534,1288112508703596570),(1538,102816485294234),(1540,1544788004408262688),(1542,932356186829086859),(1543,981904030141407378),(1544,8486322025257252274310),(1546,1585388571379564576),(1548,93469629595694),(1550,1040432681274703918),(1551,6863013053119621095596),(1554,8117414157133615882380),(1559,846779546028318867),(1562,85221950218374),(1563,10403111055),(1565,113811198722191),(1566,972895730300936330),(1570,9298023808193931911324),(1571,76170370064718250629636177),(1572,14508844000472858901004305),(1573,986403230916870298),(1576,837765749099683982),(1581,74961665934849711506137249),(1584,1040432681274695830),(1585,986402131404865678),(1586,1135009371148263485),(1588,8523413684433464967302),(1589,1945617168411000880),(1590,747675611052908593),(1591,11806208973588706598929),(1593,67707557569739948162424879),(1594,968376734960574611),(1595,1040450824424702118),(1596,1040455773166624934),(1597,34155069282443883503075345),(1598,1040449725651321031),(1599,69823804979453883109982342),(1600,95665095450673),(1601,72543814313632103021019278),(1602,75263639076759851607670918),(1604,1044962121573064870),(1605,102266461077675),(1608,1878120897555611674),(1611,963870386017198219),(1612,824246153319137418),(1613,968376736571383955),(1615,986402128183541899),(1616,8486511180284925698087),(1617,7932924206644854997131),(1618,1121528813870399654),(1619,8043712773423704948874),(1620,1859699),(1621,824246153520562329),(1625,1008911880251637793),(1626,792357796324581029851909455904),(1627,12987070831177165439005),(1629,119861130215514),(1630,7600923336362504347663),(1631,986391134678106271),(1633,9298167939323516395550),(1635,1121523315976298665),(1636,37783396411922745173434400),(1638,824256598612434990),(1642,8523413693231168536710),(1643,102816753819818),(1644,101716571013289),(1645,69823546725038498564456586),(1646,995415378779332754),(1647,824250002012627091),(1648,968370137823658119),(1649,842269349196808334),(1653,1049437680767713326),(1656,102815948431406),(1657,968391032034115718),(1658,1085484072322023622),(1659,9150566928848098377817),(1662,6862977016624879648906),(1664,968361891486474387),(1667,97019654687312215718232095),(1668,75264155684704447117074579),(1670,986391685037899935),(1671,510083890325488161882828259462),(1672,1013397337870090382),(1674,98967926169768),(1675,101716906614955),(1678,123709286916241),(1683,102266997956777),(1685,990912328639144093),(1688,131957033476281),(1691,8043694749126906568850),(1692,79169199546399),(1693,1117015863091470423),(1694,1117015867252736089),(1696,134704335896755),(1697,70428415436174596618125454),(1698,1080981022584717456),(1701,123155503587415),(1702,123159664853081),(1703,96768768655499),(1704,86871082803233),(1710,896308694488260742),(1712,8855364996965891448886),(1713,986402128519151755),(1716,824246703410618515),(1719,7084252339176946802713),(1722,720663362090942603),(1723,86865780940825),(1724,824246703410593945),(1726,1013406134097330321),(1728,4462655056206179551408873255616652),(1729,1022437525493801114),(1730,9298023757610624966720),(1736,990912328505090187),(1737,8302021239699354034383),(1738,1013431426757615773),(1744,15089576277628300705802),(1745,990912328102273181),(1746,6899906535768945041562),(1749,6899911046515666509959),(1751,83566574952471),(1756,1040432681274720431),(1757,702645114417717281),(1758,8523364137141049614495),(1759,842274846889312426),(1760,968361891486376071),(1762,828762948898177171),(1774,8855121781696299016225),(1776,11806425149670160719904),(1784,4868293345967603203088656224075916),(1785,100059920670745),(1791,93469830922286),(1792,954879131560116373),(1797,98967926202513),(1798,1837537373954220104),(1800,6863017558368784269427),(1802,106390084321065885076029457),(1803,932341891634380939),(1804,8523413693231168536719),(1808,534854175943384603354314457224),(1809,2031671),(1810,27808651527885493341773846),(1812,8302030215008878731401),(1813,136354878406714),(1816,86441553765684210439553055),(1819,1022417731935420554),(1820,9298276025712023183453),(1821,9298276030114096889970),(1825,102816619585650),(1827,932341891634348167),(1828,96768164479022),(1829,792727003308638254),(1830,96768433111086),(1832,932341341543014539),(1836,842267148361449518),(1837,842268248410013742),(1843,1884215),(1845,1040432130646196270),(1846,10551893420373096783894),(1847,86441406191725022686732313),(1849,23878683284360327426474001),(1850,1884342),(1851,9298140877039728304144),(1856,279803768724178326555694850080),(1862,123158188507169),(1863,37782510950181813489213480),(1864,123154966519841),(1867,75263159371343042257780872),(1869,7969817691493806317718),(1870,37782510941182860168790047),(1871,23878388113937700028153887),(1873,123158188392481),(1877,85772108046369),(1879,131945757810735),(1880,131947905556559),(1881,131955220553809),(1882,1753270),(1884,515043810768819082324989821067),(1886,138553095626845),(1892,1491059),(1893,2072688),(1896,136354073067610),(1899,131951059410991),(1901,127558584156326),(1902,138555109589116),(1904,1884275),(1906,10551974491763392094230),(1907,136349105971216),(1909,136351925583930),(1918,136355549462640),(1931,9298239962829606887517),(1935,1753209),(1936,2031830),(1938,136353804419100),(1941,136355549724784),(1952,69521167673662056447795350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573637 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20842648ee10dc5 0xc407a80090266 0xc41f440f58142 0xc607a89a70142) (w 0x2612050c1811349 0x29c523800900ba 0x41608281d081eb 0x1fc42c280870625)) (q (w 0x21e41e888b10a2 0x42e61281a9039d 0x56644584750fe1 0x2b220d4c0a71009) (w 0x14ec55541bf881e 0x3bc32042239cde 0x8ae16283ea81df 0x14ac53884e10349))) (q (q (w 0xa7e1df83f8851f 0xcd648386131209 0x79a1f4cdbb1095 0xc0c40744078302) (w 0x11d61508e168607 0x143e0018c7d18d1 0x522221c44318ed 0x35bc4234149842a)) (q (w 0x28da0a4c7cf0292 0x20ec3688a7301d6 0x856654828881d7 0x21fa356c78f103d) (w 0x14cc2e4476f8cbe 0x20e418987ec8f1f 0x226e35786a29077 0x2cd24adce391115)))) (q (q (q (w 0x166469549a58aa2 0xe5c2ab834a93ff 0x2e646594a4d825e 0x1094292828e9557) (w 0x19452c84f4851f 0x1abc4f74a598912 0x12f44768cf49593 0x2344738498897b)) (q (w 0x3b45cd849e8933 0xa765be829c91db 0xa7444f86a71171 0xcfc01f8277055e) (w 0x378405489db0232 0x1c841688a3111e6 0x9de03a81dd115e 0x9da14ec09f1631))) (q (q (w 0x6c086884b0e5e 0x33d4407812f0b5a 0xf1c35388a484ef 0x377441c8929055a) (w 0x4bc0868277109a 0x6c40784ff00ea 0x9de244806519ea 0xab664485f50c49)) (q (w 0x1bd4129889913d6 0x8bc25081dd13b6 0x43413b828f0c26 0x13fc2928075025e) (w 0x23b400d829d101e 0x312a13bccf5100a 0x94c7708613153a 0x9e4659428f93b6))))) (q (q (q (q (w 0x9dc02987bb051e 0xa7440780a909fe 0x16b400d810d19ea 0x1d440288ed0a4a) (w 0x1aac59588aa84ef 0x74435887f110fe 0x26ec26b8929077e 0x43440281dd0de2)) (q (w 0x2134156884884f3 0x27ac00d8a6904f2 0x276c12981dd0dea 0x12c32f8667101e) (w 0x14242828c0d00a6 0x43403a880509be 0x1f7a13cc27709c2 0x7de422884703ee))) (q (q (w 0x32a43578c790091 0x1384250827909aa 0x104420989db04a6 0x203c08688ed04ee) (w 0x125c03a8805181a 0x7bc0e585b084f3 0xbcc03e85c6851f 0x12840e581f718e6)) (q (w 0x1d745348497047e 0x77413c88af09fe 0x14c025880f051e 0x4bc00d810d181a) (w 0x137c03a880511da 0x2413b85050a12 0x1f629285ad01da 0x7de415866700c9)))) (q (q (q (w 0x1d4a03ec07d093d 0x1e8c552827782fa 0x51c02442798f56 0x35c030429d80ca) (w 0x12dc21988990c4a 0x128477084e1082a 0x27ac5d0833f1892 0x2dc15b88af0e42)) (q (w 0x1dc16a86f50db6 0x1ec45c282f30942 0x211453181f680c3 0x1e94424846500ee) (w 0x135c24480610012 0x2492030c4550036 0x2a7419b40b78e5e 0xbcc62440d788e2))) (q (q (w 0xa5406b82530f62 0x127400d80b700c2 0x16b4097807d0766 0x43407688050a4a) (w 0x7de13b8aa680c3 0x1ac452185b31259 0x199c71586a709c2 0x2dc3ab86f9050e)) (q (w 0x14240d242778036 0x15f43cd81d1047e 0x135c2b5856502e2 0xab413b8834855b) (w 0x6c05b84d703ee 0x289c521825084ef 0x9dc41a86671c56 0x135c00d80b703ee)))))) (q (q (q (q (q (w 0x9de34988b8816f 0x21ec05b8065156a 0x39446a180510766 0xbac1b485d7093a) (w 0x119402e805b1392 0x3b429285ad0012 0x11540978061101e 0x1224086880500fa)) (q (w 0x14942d680ed11ba 0x16b4004406180fa 0x20aa05bc0ed0a4a 0x20d2156c84503ee) (w 0x7dc50542af8cce 0xd9c08683bd055e 0x35c270801b045e 0x135c24e84c311ce))) (q (q (w 0x11540978525100a 0x1194030808d06d2 0x17403e80b700b6 0x20d205bc07d016e) (w 0x199c14e887903ee 0x135c086848901ae 0x9da14ec4e10a4a 0x160c419427795ee)) (q (w 0x7640fb8565118e 0x1dd437c894b10f6 0x7dc41c42af8efa 0xef415781d710fa) (w 0x2e5c40785f50d4e 0xdac13b89c90512 0x6c26b810d053a 0x32a428384a10a4a)))) (q (q (q (w 0x131425f822f09c2 0x6c24e84c311ce 0x2dc22a812f100a 0x1742328061011a) (w 0x16b4004807d00b6 0x23fa030c0ed0a4a 0x18407681410016 0x104c653407d90e2)) (q (w 0x139420a40b789de 0x5a41d98ca9153a 0x2dc13bc01d0be6 0x3b403e8009003a) (w 0x242203ecbe100c2 0x2aac24f40b78b32 0x6c232829b016e 0x2a0c0e540b78006))) (q (q (w 0xc5558cb300c6 0xa7600d840903de 0xa3e029804b051d 0xabe028805b0395) (w 0x1754261828f093d 0x6c20482af053a 0x3374277850903de 0x20ca05bc0b7181e)) (q (w 0x2912147c87703ee 0x272417585d706d6 0x174076806109ea 0xaba14ec07d00ae) (w 0x15ac43d42b78462 0xa1c0b886f11376 0x9e45c282ac85ab 0xabc0e8822d077e))))) (q (q (q (q (w 0x16c14e880f05aa 0x135c086845500a2 0x201436180b70036 0x2964277850919ba) (w 0x9e6076806100fa 0x127a14ec1f710f5 0x5644c442ad811a 0x1ac4564415990fe)) (q (w 0x30343318393113a 0x184436827909de 0x9e4156807d01da 0x14c24f427980fa) (w 0x171c02187ac855b 0x127c25081a500ea 0x303440784ff0726 0x6b424f404399ea))) (q (q (w 0x15e42be80430ece 0x10e2328499055a 0xab61cb8449092d 0x276a16ac01b0d75) (w 0x18e424f8075116a 0xe5c606880f055a 0x15e42cc85a305aa 0x13fc021818d080a)) (q (w 0x4342728cf50932 0x201436180b70036 0x203c03080ed14b2 0x1f413c8465181a) (w 0x13c428289088087 0x3b403e82790086 0x34415404380c2 0x227c65a88250f4a)))) (q (q (q (w 0x13fc5328b650fd6 0x24ba006c6af083a 0x225c42488350d5e 0x1c8479086a7001a) (w 0x77440788af0cda 0x6c03a808d013e 0x15b42328c6310da 0x111c3b18cb2801b)) (q (w 0xa6c20285990882 0x3600d800d03de 0x1fac44f88251095 0x12dc35384ff196a) (w 0x223c21f8d911e42 0x76445787210cda 0x14c0c6880f0812 0x342bc816d0576))) (q (q (w 0x21b4232801b09ca 0x43452c886d0cd2 0x10c29480ed100a 0x18611683ca801b) (w 0x5b40308065050d 0x19203ec48903b2 0x3a7445240b78912 0x75c442887d1072)) (q (w 0xe5c35386930bea 0x203c25084c5113a 0x2dc00d82bb156e 0x31941d342798cc6) (w 0x29144228831063e 0x1a4c4f685e30ace 0x56400d83970d4e 0x198c13c806102e2))))))) (q (q (q (q (q (q (w 0x8e42ea4159816e 0x1bbc0ac42398986 0x20ca0acc23900fa 0xc7c42583a70406) (w 0xefc0b685e3148a 0x68c03083970d26 0x5640f7829b038a 0x142400d84d70cc6)) (q (w 0x10c405b886d0a0e 0x8e427a84ef0822 0x1f20accc0f19ba 0x5643ab86f90782) (w 0x142460782390036 0x56666e84f509de 0x75c44282031099 0xaec2fa84a1101e))) (q (q (w 0xe5c35786930936 0x10240e282af00c2 0x27ac367807d03de 0x198c0ac87170e32) (w 0x6c046886d0472 0x141c2848cdd181e 0xa5203ec4ef09ea 0x68a0acc7b103fe)) (q (w 0xefc1e28f250462 0x68e457872108a6 0x8c40e5804f1391 0xa1c0b68075101e) (w 0x7160ec81dd154a 0x71479581a31311 0x1ac452c8159052a 0x13bc2848cdd0d6a)))) (q (q (q (w 0x212c40883f882b3 0xb3c45783bf0e42 0x94430b8aa500d2 0xbf44078319047a) (w 0x181438f8ba702d6 0x1a4c56482450bc6 0x3c841cb86a70d5e 0x1f40ac8cb3016e)) (q (w 0x104c28485070862 0x303c27784f50822 0x201400d810d001a 0x14a407680250282) (w 0x10c01280090086 0x391c407400d81da 0x9dc00688188087 0x3b40a280250046))) (q (q (w 0xbdc6244069801a 0x20843d8888f04aa 0x275203ec80f1132 0x340a2801d004a) (w 0x3b403484ef0826 0x1eb473b85c680d3 0xa3c0b88b50816f 0x171c71288328283)) (q (w 0x127c0768a74828b 0x1ab20acc0690a52 0x14a40068159181a 0x1a42738ca909be) (w 0x68e63c881e82b3 0x32a40ac846517c2 0x56603484e7001a 0xb7c04f83ff1c2d))))) (q (q (q (q (w 0x30420e2cca918fe 0x714139809f07fe 0xa7445041c5987a 0x31fc13941418282) (w 0x80e01188eb03af 0x504119830b1c2d 0x16c03081d70406 0x23424f845500ba)) (q (w 0x1e3425081c513de 0x43461e8023027e 0x3b4402800d09ae 0x141428484131952) (w 0x1a429285290f76 0x3465481a302b2 0xd24128414180d2 0x338c06b83d90506))) (q (q (w 0x62c04f83ff13b2 0x1a4c77341a394e2 0x9b462482850f42 0x35a0e2c2530bca) (w 0x2c1c27f81c51332 0x203c63f863b0c6a 0x138425e8a710346 0xc09f818b00c2)) (q (w 0x564402814101da 0x3403485250a52 0x7160068e75021a 0x22bc650875d0b49) (w 0xbdc0ee89db13da 0x241c5dd80770d4e 0x1de13e880f11e2 0xef20ebc8e70999)))) (q (q (q (w 0x112c5cb82038c76 0x29c424f833700ba 0x1541018c7e8473 0x80e11c8003013e) (w 0x1dc10180531505 0x149408681c503ae 0x138425e880502b2 0x3403485290282)) (q (w 0x4241a9899680ef 0xeea084c4e113a6 0x7160c581cf009e 0xf7c1de8b111699) (w 0x68c63f863b038a 0x138425e818b0006 0x1f613e807c8347 0x68e27084bd0346))) (q (q (w 0x4240d188e70ec5 0x43403b814f02a2 0x20140ac85290a4a 0x4fc034814109c2) (w 0x1de076800d0006 0x18c1168b4914c1 0x426473808d0932 0xeea03ec61300f9)) (q (w 0x291c287805d0c76 0xf8c45986a7120e 0xc03e847f0b66 0x1f60c584e1097a) (w 0x53e5388a9d1715 0x23c45dd85a51941 0x1d744ed8253029e 0x203c1ec88af09fe)))))) (q (q (q (q (q (w 0x1d404f805503ba 0x12f40c5810900fa 0x125a03ec57d09c2 0x1f42da846108fe) (w 0x564292810d00ee 0x14a40a084e1100a 0x34001813f00d2 0x38943cf407781da)) (q (w 0x1154606407d9026 0x252c5528565101e 0x5143b3875d0df2 0x29c425088e710f6) (w 0x1f627084d700fa 0x1892084c15910f5 0x32242fa88991dae 0x291c03a8b3704a6))) (q (q (w 0x53e3538906828b 0x22142c18145124e 0x27ac3868c0d101e 0x2a9c0fb86f508aa) (w 0x160c353883e828b 0x12620a8c8331dd6 0x5440fb814508aa 0x138425e84d70212)) (q (w 0x20140a0807700fa 0x1a4292852902b2 0x249a084c10d001a 0x399c353881d0b06) (w 0x128430983350f3e 0x50403b807d0212 0x14942948159100a 0x1de086800d00d2)))) (q (q (q (w 0x11840288b490829 0x1f6473808d0932 0x32cc33286b30dbd 0x1dc0f7882100fa) (w 0x340768003027e 0x1a40a084e10a52 0x2400e893680ef 0x1a403b81590a52)) (q (w 0x12dc0b4407781da 0x24dc6c9849c80fb 0x1a429480ed14ea 0x6dc270410980ee) (w 0x14a43588393034a 0x34084807700d2 0x1ac41448c108283 0x69426084e11952))) (q (q (w 0x27c606849d00ba 0x1dc08480030282 0x1a600680690a52 0x3b240d284e11d69) (w 0x7a42948ad080ef 0x2d1404e8ab7093a 0x1dc03480ed02d2 0x4ec3588f2080ef)) (q (w 0x21b203bc06900ee 0xaaa084c0690276 0x2614174847504ce 0x327c2774141814e) (w 0x104c4fc871e828b 0x7a40a081450822 0x29c0048a590576 0x4ec09b807701da))))) (q (q (q (q (w 0x1f84442415180d2 0x68e393893902b3 0x31cc3f7883b10f9 0x212c0e2c3f91bc2) (w 0x23940a484a10346 0xa9c16182bf0d4a 0x203c08484d700be 0x12e4076813b14b2)) (q (w 0x6c03b85050a0e 0x5440f480c1024e 0x1a44b988e709ca 0x15943f088768183) (w 0x1c84393894b1272 0x23944f6884b038a 0x22120d1c1490942 0x21c43f41d780ee))) (q (q (w 0x11540d186a70cc6 0x203c08484d70182 0x3b409d8a590942 0x6c03b89730292) (w 0x13940a88069024e 0x263c27a408791ce 0x1414076813b010e 0x75a043c06911ce)) (q (w 0x1a9c69d85231812 0x128408484d7021a 0x49c00d80770292 0x159c42240c180d2) (w 0x1d74394894b038a 0x27b40ac81490ece 0x2ed420b80c111ca 0x21c0b681e1032e)))) (q (q (q (w 0x1dc26b89730292 0x203c08481270036 0x4ec52c84a102a2 0x512043c0ed00d2) (w 0x21c4f784ef032e 0x1a409d807701da 0x30650b8068810f 0x1a4060809d010d)) (q (w 0x17244be8522810f 0x7bc4428d4d02b3 0x127455b841703d2 0x49c03b84d7021a) (w 0x21c09d809d0212 0xa7c03641a380d2 0x27b45ca81d109fe 0x1d34394875d0b8a))) (q (q (w 0x1b66a685230e9e 0x219c25983131551 0x1a9c69d8f2b1312 0x14240f7806d0cc6) (w 0x13bc66e81e900a2 0x19e455b849b082e 0x1dc26b810d093a 0x203c08481270036)) (q (w 0x3b409d8a59013a 0x68c0a88069010e 0x1a450b8077110a 0x21e3578d3c80db) (w 0x54610b84a10b92 0x127420b80870a45 0x1c9c3a6893902a2 0x54604e84d70e42)))))))) (q (q (q (q (q (q (q (w 0x1abc4538b7d12cd 0xbcc0a883fb0d52 0x10020a8ca59042e 0x39da0d1c4c50d5e) (w 0x1d742e289ed172a 0x1abc69d85230e9a 0x7a420b86a903de 0x68c33c8ab7093a)) (q (w 0x49c03b84d7021a 0x27403681090276 0x290a0d1c0690182 0x11942eb88b909ea) (w 0x5620e2c49f138e 0x18ac0e28417010e 0x514208871f0942 0xaec265814104a2))) (q (q (w 0x85c0a8880f060a 0x49c03b84d7021a 0x296404e806d0212 0x3b4034813b0182) (w 0x361417340878346 0x115423288450d52 0x5620a0c01b09ae 0x126c24f84a1082e)) (q (w 0x84c3e1853b0282 0x2740d180b5010e 0x1dc26b810d0182 0x42403481270036) (w 0x1b603b888500da 0x160c37686a71051 0x1d5449c85650b92 0xfec4f9870a810f)))) (q (q (q (w 0x13143d080870e4e 0x17424e881b0942 0x14a4004809d08ca 0x1a407684d70272) (w 0x1392043c45500da 0x1f41d9846b0cd2 0x50c64b80a3004a 0x3b4228808710da)) (q (w 0x1f60eb806d00d2 0x1b403e86af0681 0x4e45a2407d9096 0x27e44c8408780d2) (w 0x2e5c63f844b01ea 0x26b45018826816b 0xa142248e231dfa 0x306250880f04da))) (q (q (w 0x20841ce84491c45 0x30407a8a290692 0x18d427083370ca2 0x184c06b80b51952) (w 0x118402e8e75013a 0x4e4292808700b6 0x1b403b806901da 0x27da03bc07d03ae)) (q (w 0x8c036881904ee 0x50c01280690146 0x1b403b8c9701da 0x8c03685728047) (w 0x4a40368eb48047 0x2582011c0690046 0x3ad200ec49f003a 0x7203bc06d0a52))))) (q (q (q (q (w 0x1a4011807701da 0x11ac2b881e8803b 0x28c012849f0766 0x740f78069168a) (w 0x325c2948bb48047 0x8c00e81ef00da 0x1adc751401d80d2 0x1de338886c8047)) (q (w 0x2084034801d0252 0x152c470401d80da 0x7429540698a4e 0x1f62eb834c80db) (w 0x203a043cd4f101d 0x13cc00040b585c6 0x32a4287881e8183 0x104c2d080c081af))) (q (q (w 0xe2c6d5814681db 0x1c2442540f5849e 0x1d9c37c8361175a 0x15e4436857d0b4a) (w 0x426100857b09ce 0xd6584801d0069 0x153c01a414196e6 0x5161e288d28287)) (q (w 0x7720a8c7730069 0x1ca437c83fb0eb2 0x68e03a89d082b3 0x109401a854711c1) (w 0x75e1aa8250838b 0x16f454f40f581ea 0x1fc0bd81da83c3 0x43e0878da082f7)))) (q (q (q (w 0xc3a0fbc8c51639 0x255c1c8420197e6 0xb1418b4203871a 0x2f7476d4217955e) (w 0x540108e3b01a6 0xeb40048315003e 0x37c40c3818f0316 0x85c126824b07d6)) (q (w 0x153c037840f05a2 0x34e35a86ab046a 0x2cb41268b29155d 0xb4411a86b501a6) (w 0x34e0378413081e 0xa543fe8b850801 0x1e9c064861d021a 0xa2c148880f0bae))) (q (q (w 0x9446df89ab04be 0x25242338a0503ae 0x6cc0dc83db07be 0x60c50c834f077e) (w 0x6ce0fd87ce8193 0x22ec0ed41b99096 0x7ee2cc85d483af 0x1964274813519b5)) (q (w 0x37610d80dc845b 0x1fe210dca8b03b1 0x1cbc3e187a503f2 0x8d6140850083f3) (w 0xefc446856f015d 0x91646688d48473 0x343a12ac1350da5 0x5fc0038005071a)))))) (q (q (q (q (q (w 0x36e4407425f8262 0xc6018880e84db 0x5563a381550b91 0x22139ca530011) (w 0x19bc4368821146a 0x384213bc66d0cce 0x27dc52342799b8a 0xfb4148816484fb)) (q (w 0x3ee07d85510462 0x3a118c977101d 0x512007c8870fde 0x2b1a0a2cee512a2) (w 0x8242e2428384ce 0x24f45bd420991ea 0x1fbc10442878b06 0x288c1cf4209910e))) (q (q (w 0xf1c565428b92e2 0x14b2147c8391712 0x32453b42918246 0xa6e0ea87fa8193) (w 0xeda0b8c1d502e1 0x4dc132429d826a 0x3060608cdc84cb 0xc420fec1fd0445)) (q (w 0xc31e42238536 0xd45508ab08537 0x358c00e857a853f 0x2ada153c465032e) (w 0x19f432d87b311ce 0x5b400d884d100e 0x2012155c2bb101e 0x172428e82ad83b2)))) (q (q (q (w 0x1c9c4578939110a 0x21b44078de10e42 0x1fac1e2883c855f 0x198c1578c650d4e) (w 0x12840d2884b10da 0x14c0b684650936 0x63400d84090556 0x122403282a709ca)) (q (w 0x126a155c4e70576 0x119402982ab096e 0xbcc0fa42ab89ca 0x201441b87eb0f62) (w 0x1074202884b101e 0xa9c24480650036 0x15ec2728cf50f2a 0x1194631809f00ea))) (q (q (w 0xabe336884883eb 0xf1432d866d0f5d 0x21b43f1809302de 0x21b420482af100a) (w 0x7d44e14093901e 0x2aac4738eb883eb 0x10142cc890d045e 0x1c00181ef0812)) (q (w 0x285464580cc855f 0x1264031844700be 0x17e232808d11ce 0x2a742e382531339) (w 0xf9420e84970942 0x27c408880f110a 0x19402f8c9f00ea 0x7d42be87870912))))) (q (q (q (q (w 0x15ec2728295055e 0x6c15384650af2 0x257c1be87f080bf 0xf344da8707078a) (w 0x2a743538e2104a6 0x107424b880d089a 0x27c40780931022 0x19400d800700ea)) (q (w 0x327c046823d0912 0x1e1c207805f0b7a 0xa5415781f5001a 0x11942bc857b09ca) (w 0x2212006c01b054e 0x226440287b10212 0x203c2328075011a 0x34625871f18c6))) (q (q (w 0xa9c23281f50f0e 0x24c20e8392801b 0x299464f808d013e 0x13940068599034a) (w 0x11942bd85790f0e 0xa9c24480650036 0x14c23288ac801b 0x11fc55b405f801a)) (q (w 0xaac153800716aa 0x340c6848900ca 0x10542eb87828127 0x6345aa805f0126) (w 0x19400682ab000e 0x211a049c2a70912 0x24e439085c708a6 0x20dc1d387190e26)))) (q (q (q (w 0x15f4204816d1132 0x6c4bc88e514ca 0x1444320831f0942 0x24c24d847f082a) (w 0x2d5402f846500a6 0x12240328007031a 0x42600682ab054e 0x20143d8865b1095)) (q (w 0x272440781090f2a 0x17c4bc88e50126 0x63402982ab0812 0xa9c006816d00b2) (w 0x6c232848900ca 0x19a4523886c801b 0x3402984651dc2 0x21b40a8857880b3))) (q (q (w 0x3423286691dc2 0x1a8418e400d80b2 0x2af40b240598036 0x17e281850902c2) (w 0x208c40e85a50f41 0x15e40a8881e8127 0x3ad400684650f0e 0x3ac40c4109801a)) (q (w 0x4240ce85d7103e 0x291c75a4151801a 0x424029846502a2 0x4340ee400d801a) (w 0x54627385768213 0x2fb20b0c90b01d5 0x18ec24641a5814a 0x135c53141f58bae))))))) (q (q (q (q (q (q (w 0x177424282d8854f 0x10602086250bbe 0x390c502851f06dd 0x6540c088e48557) (w 0x4c44eb872c855f 0xb5650d880e859f 0x36216fc39b1d2d 0xb9e04282e3894e)) (q (w 0xbde2c189411201 0x4b43068557169d 0x1b4c00442fd8842 0xcfc21d827e8617) (w 0x1d741fc83fb0dba 0xe64630427f8e42 0x4442c084ba8623 0x106422b87368627))) (q (q (w 0x1d743a08491091e 0x77408883130b8e 0x150c29f86f902f6 0x18543104111894e) (w 0xbec17c85fb0627 0x188c15c827e85f7 0x1c8417d83f90c4a 0x158c3b481db115e)) (q (w 0x181c2e3840d0b06 0x1d1c3b3877d091e 0x129c2a1853f0222 0x1df430a86228223) (w 0x52c55383d28573 0x1be41fc83fb06fe 0x7620a5c2b90e52 0x17ec0bb86250dde)))) (q (q (q (w 0x52c121810f0d92 0xfc4206871d0ed2 0x14fc2c185850b02 0x20c03f84a70a86) (w 0x253422c414b8222 0x37c37941778b8e 0x43c0ec40df81ee 0xad434d40f782f6)) (q (w 0xd0c1e782491252 0x1bc43c888af0e42 0x1b1c635417b83ba 0x271c407424385ea) (w 0xcb432a86408493 0xd441a28640856b 0xbee32f883c8573 0xc5e2a38d9515b5))) (q (q (w 0x1a637e80690069 0x3ba18cca730011 0x28b440740ef89d6 0x94431c81d2863b) (w 0x155c26e415b82b6 0xdd40ad837283a7 0x388c4108acd0032 0x83400f801503de)) (q (w 0x74c01186ba802b 0x5439e8021029a 0x83407686e5062a 0x5345b488fd165e) (w 0x23c09c80050e7a 0x560e980a30042 0x662978aa10a61 0x4e40f7801503d5))))) (q (q (q (q (w 0x212c10887b0802b 0x1cf40f78dc10f9e 0x24640f34015802a 0x23e2eb879c8047) (w 0x28e037827b0a01 0x1544076c73d1d19 0x1cf43ee88048273 0x74e3e7801502b7)) (q (w 0x9ee1748d1705d5 0x4b45a786b11171 0x5407681d30aa2 0x35a096c009002b) (w 0xfac2f5812f04e2 0x112c220891d0456 0x347407f84cf039e 0x137c15b847900a2))) (q (q (w 0x175435585870af2 0x32a400a873d0aa2 0x7bc35a818d02a2 0x3b4096800d0b32) (w 0xa04284858681af 0x35c0fc80630396 0x7bc2cc812d031a 0x102206bc0ed0e7a)) (q (w 0x35e06b81d38e7a 0x1cf40f885510521 0x16640c4427189d2 0x3b406b84e904e2) (w 0x62600a896281af 0x4b60f789b70259 0x9c60f789331d55 0x1f3c10287b50f49)))) (q (q (q (w 0x9c43ef80091266 0x7bc4db80150e7a 0x242cc8ad6840b 0x26dc00a8189040a) (w 0x4b406b418983de 0x81609486e4825b 0x8140f787b50425 0x35c0c4873d025a)) (q (w 0x83409486fe825b 0x5439e812d0292 0x35c0c481ef136e 0x35e00a80d712c6) (w 0x4b666f85e90c89 0x45e442873d022d 0x62608b81ef06b9 0xea102c73d1095))) (q (q (w 0x33e06580cf051a 0x5400481ef1a01 0x4a40f7840704e3 0x45c0c4873d0426) (w 0x106c02f84148313 0x540f78b3f0a5a 0xfa202fc5550252 0x1cf42dd8505134a)) (q (w 0x22a432f8000851b 0x5410887b70012 0x30215bc1ef1a02 0xadc3e789a500be) (w 0xa3468085a7040a 0x1aac52b86b10baa 0x1ac18b405f83de 0x175400485510302)))))) (q (q (q (q (q (w 0x540f785ab1a02 0xa3639e83e880d7 0x8940f3805314b5 0x8961468129134a) (w 0x1ac02f428d83de 0x1ad458a405f851a 0x35d402585cd13fa 0x7bc13881811152)) (q (w 0x35c0f7822500be 0x33cc59a405f8312 0x1ae2a880151a3a 0x2afc00080231349) (w 0x4a42a8806b0baa 0x8c296406b83de 0x7bc2ea8001140e 0x1fac103884a8047))) (q (q (w 0x295c2e880d3044b 0x203c3e7873d0002 0x1ac0118a071afa 0x1fac103878081a7) (w 0x153c0f7873d1a02 0x5401180d30012 0x33a011c06b0f9e 0x7bc2a68a5708fa)) (q (w 0x87418d40d3802a 0x25c32b80d30baa 0x8e03581ef0046 0x3474004813313b9) (w 0x8c2638a57002a 0x8e02f818901ae 0x25cc3e7873d0449 0x244a035c05f0046)))) (q (q (q (w 0x2240c4806b0252 0x56c011c05f0046 0x29bc06d405f8f9e 0x34743588749025e) (w 0x1aac44f405f80be 0x34e02f8d3880d7 0x8c06986b11315 0x1ac44d640d386b2)) (q (w 0x34e39e835901a6 0x34c4108d510529 0x8c746802300be 0x1384295405f8e7a) (w 0x4ce01180ec81a7 0x56e51f841b00d9 0x15440c4c5d517f6 0x7bc0fc8cb30b62))) (q (q (w 0x2fec20442078e7a 0x1cf40f785d502b6 0x8c746802300be 0x264407421d8e7a) (w 0x8c09c821c844b 0x93412583ea843b 0x19c0858099042e 0x103c2d5806f0c9a)) (q (w 0x19c52b818880cf 0x8bc0f886ab0d6a 0x1cf40f78207043a 0x62602f802301ae) (w 0x3802103c51510a1 0x33c49081cb0146 0x295c3ce806f09d6 0x42ea85470a9a))))) (q (q (q (q (w 0x35c00a85d70092 0x7c40f7805f0d56 0x8c0c4822f03f2 0xa040e540a38e7a) (w 0x4cc2a885d4842f 0x62405180490002 0x28e02f80d703de 0x28c39e86b11d19)) (q (w 0x6ec20440a38046 0x1cf40f785d50002 0xd402f802301ae 0x8c74680a38146) (w 0x27841a541338e7a 0x203a0c4c12f072e 0x4e4099421d9c16 0x14c10b41338046))) (q (q (w 0x11b43b684868273 0x33c03381390216 0x15346ca806f0d6a 0x1aac0518a570a8e) (w 0x4cc11781f103f2 0x7bc06b802300be 0x722011c0150e7a 0x3f202fc0ff07b6)) (q (w 0x39c2ea81631c52 0x14b468e80f101e6 0x1cf40f7812313be 0x242a886ab0046) (w 0x532033c0ed002a 0x48c1f680fb1aba 0x154403385b10012 0x3b400a873d03de)))) (q (q (q (w 0x14b432f84ea80cf 0x28c09a88d68147 0x19c39e86b1040e 0x197c32040a381da) (w 0x39412b850d01ce 0x61c0518a570a02 0x1aac00a80090046 0x3b40f886b1040e)) (q (w 0x19e39e806703f2 0x17540e585091a39 0x169c0ad80c08147 0x28e0518bfb0b32) (w 0x1860308b1f0ba9 0x32c00080550671 0x17345fd803302b6 0x27fc296812f00c2))) (q (q (w 0x7bc0c580630146 0x154403380070046 0x1984008403381da 0x2fec2ea84c30d72) (w 0x56c20486b103de 0x3b4102873d006a 0x7c411a81f88023 0x15442a385cb14ae)) (q (w 0x3b439e81ef0022 0x182455b401180ce 0x8c39e80110316 0x1eda008c06701da) (w 0x2084332898b03fe 0x8142208b4100c3 0x1cf40fc85510d62 0x184102406381da))))))))) (q (q (q (q (q (q (q (q (w 0x3a6a030c0ed0d62 0xf7c1288061025e 0x1054240805f039e 0x7bc2e68d4500c6) (w 0x8c0c586b50022 0x1cf40fc855100ce 0x6ec024405f81da 0x17c0fd85d50002)) (q (w 0x1cf40f781f90aa2 0x4607686b10022 0x440198d770f9d 0x4639e8409040a) (w 0x2084019c6b11c45 0x8c0ca81e70276 0x54004801103de 0x8c00881ef18ea))) (q (q (w 0x84a02fc117002b 0x5402f84f706ba 0x7bc39e80230022 0x79c08f83908023) (w 0x25ea00ac12512b2 0x8e0018a250852 0x3a4410780150fd5 0x16fc4258e8d1616)) (q (w 0x56008848303de 0x1faa02fc57d0b0d 0x1862be858f1012 0x211444082b310ed) (w 0x178440740638fca 0x28e1e183f880cf 0xc3a060c93b08a5 0x2ae2065c20107be)))) (q (q (q (w 0x22f443b40cf89ca 0x2ce0598bcc81af 0x3af456940e59952 0x9ec63040f390f6) (w 0x3f61cb83f281f7 0x22bc37c875d02a9 0x1e8425482c100f2 0x148458140ff8ce2)) (q (w 0x205c36a80ff0a3a 0x3abc16c40ff8ce2 0x99c18880fa8217 0x45e086807501f7) (w 0x221442586771139 0x1aa408fc89f106e 0x71a091c1d51d1a 0x1ad40914125821a))) (q (q (w 0x1ccc1bb862e8247 0x2a9c3788715005a 0xb60be83c7024a 0x1f52092c93905a5) (w 0x222c56185550226 0xffc4e441338a66 0x4e60178009013e 0x115403a82a715f9)) (q (w 0x257424e840f0826 0x2ac20a6c4250f16 0x1d453184d716ae 0xe4c24e81bf08aa) (w 0xd40ea878b12ba 0x12ac09c415b884a 0x280c44e4139884a 0xb5c158827e82c7))))) (q (q (q (q (w 0x24ac4f5870d0c4a 0x1bd445784a705ea 0x214718865f08ba 0x15142ed80e5101e) (w 0x197c45541879112 0x61c3b7418b805a 0x22620c3c12305f6 0x61c0db41bb8246)) (q (w 0x38c44588452830f 0x62c455880f078e 0x151432f88a30d56 0x6dc0c3812305f6) (w 0x1d44a341878ede 0x222c3db89e90966 0x8543bf418b8a66 0x61e0c381230393))) (q (q (w 0x1dfa072c0e5101d 0x61e42581870022 0x18920acc1590ecd 0x203a0f8c4a704fe) (w 0xbe418941f981f6 0x354340857f0cf6 0x129c26986dd0a82 0x22bc3ae86f513d6)) (q (w 0x20dc44e8885154e 0x1a941638d4e83f7 0x18dc12881f50012 0xefc1498d270666) (w 0x31841888977113e 0x203c133802d038e 0x21b40be84a71406 0x7ec08688850cc6)))) (q (q (q (w 0x2274331886d0002 0x7ee3a4885d106e 0x33dc1c281590db9 0x27420acc87f0f92) (w 0xccc0fa8009177a 0x25dc03a83770526 0x56409780fb18c2 0x18ec380415984ce)) (q (w 0x31844bb80750526 0x99c0ac810d01f6 0x3b443478a03101e 0x215c43f887710ce) (w 0x6ec0c3812303f6 0x3ec016806a81f7 0x2df40354159906e 0x1c840ac880f05ea))) (q (q (w 0x20dc07d81bb115e 0x2a9c08b880e80d7 0x20dc0358e311202 0x3b72035c87b10ba) (w 0x209c25780fb8d56 0x1ae035874882b3 0x12741c984d10f45 0x203c50184a10966)) (q (w 0x262421284ab0272 0x22120ddc83d1066 0x53440784a11406 0x2274331886d0272) (w 0x48c0ea88990376 0x193a0a6c06b030e 0xbd44e88253021a 0x1d440788a712be)))))) (q (q (q (q (q (w 0xd40e281390aa2 0xe140eb41bb9312 0x1d440787cf05ea 0xd40e281390aa2) (w 0x5f444e866310da 0x48c0a688990376 0x53643d806b030e 0x1a413e8007027d)) (q (w 0x8e04c80230dfa 0x1d43d084b3128d 0x3bf40c589e90cca 0x1a64d7853317ce) (w 0x12e45018133104d 0x8c407815b0942 0x3bf40ea89af00d2 0x5f4482803517ce))) (q (q (w 0x113c07d40699da2 0x7142ad80750682 0x2414775803500d2 0x53403581231da2) (w 0x4479040699096 0x25da034c06900d7 0x4448240998242 0x128c2c685c681f7)) (q (w 0x1ce1f880728243 0x48e090837f0d96 0x1c84051877503e1 0x4ce4f1880e8147) (w 0x286a0a6c5290805 0x2ab20adc9c900ba 0x163c0e386e9021a 0x220c3c3c702de)))) (q (q (q (w 0x62e578800d04aa 0x6ee13382790011 0x170459c872b02f5 0x2ac20bdc51d0a6a) (w 0x75e00684e71632 0x13b419980990c21 0xbc30580091a4e 0x5bc5b54099801a)) (q (w 0x5be30583770fd6 0x17142be829d16a9 0x1c843ae83f70cfe 0x5bc4078e6d115e) (w 0x20dc44e86a911ca 0x1a453781d509ce 0x305446c416f90ba 0x1e2445784550eba))) (q (q (w 0x71c407808503b6 0x14e441b86a911ca 0x105c51b816d113a 0x139c0b7810d0a62) (w 0x5be42e8a6f00d2 0x4bc004818d146d 0x349c15c839f053a 0x7c6273848d0c16)) (q (w 0x39b20fdc80907f9 0x2a1c08685331522 0x2d942ce85a11512 0x139c24681fb0afa) (w 0x15f4664886483ff 0x7fc4a281510db2 0x22740b781f1101e 0x1a4273848d106e))))) (q (q (q (q (w 0x227478f888514de 0x166c2218a8682df 0x242c3859f0eee 0x3c7c273829d091a) (w 0x3ac406c41f184ce 0x2174100c08503ff 0x203c78f84e7040f 0x29bc35d806903e2)) (q (w 0x3a34442816f113a 0x21b20b7c74903aa 0x75c78f41f1946e 0x29bc44e816f00d2) (w 0x24250816882df 0x14cc0b68bc91586 0x235a0b4c10d006a 0x5be425889d02de))) (q (q (w 0x1aac0b7420f8d6a 0x16545248a86842b 0x246c1b842178b26 0x2c6419980ef070e) (w 0x5442c381fb16aa 0x139c246821714f2 0x29bc0b782151e42 0x7240fdc1d500d2)) (q (w 0x75c790420f841e 0x75e03481fb041e 0x156c54241fb836e 0x5640ec810d1b5e) (w 0x208410b815102da 0x5bc4828eeb11ae 0x212c03481fb03ae 0x85c57588d880d3)))) (q (q (q (w 0x75c07d4159806a 0x9bc399406980d2 0x1c8c389894b0f22 0x7c207dc3c70e42) (w 0x22e208dc10d0236 0x694407406980d2 0xbe017880e82df 0x1a20d2c5551479)) (q (w 0x1a9c03441d78d5e 0x136c19080de83e3 0x12ec35e80f71756 0x52c2c086430e6a) (w 0x14fc03f808302ee 0x10ba03fc5430222 0x20e41e3802d1726 0x114a06fc4a7114a))) (q (q (w 0x21940e683c701f6 0x37c07bc85f105a 0x341c40740df8d1e 0x221c1e3802d08a6) (w 0x20cc42c8877111a 0xbdc0168b9281f7 0x52e43e88a50223 0x45e5618117128d)) (q (w 0x14cc03f81890fad 0x176c33a802d022e 0x28a03fc17d0a2e 0x203c17a8e31115e) (w 0x1fe2ed867500fe 0x2fdc087808303b9 0x2ff40e3410f82f2 0x6243e483f1021e))))))) (q (q (q (q (q (q (w 0x10dc706410f8a66 0xbd402385af0f26 0x171c090810f101e 0x22bc3a089391186) (w 0xf1c22987210e4e 0x20dc0a5807f1102 0x1fe07b8856808f 0x37c03f804707ad)) (q (w 0x1a40f88ec901f6 0x272c416404783ae 0x37e088889e80ff 0xb60168c8117d1) (w 0x226401680df10c9 0x10d4022402d906e 0x762022c703081a 0x1474041898702ea))) (q (q (w 0x11437081550a6e 0x230c2e381210b12 0x1ca445787411272 0xf1c22987210e4e) (w 0x20c442b888110fa 0xd6407d8eb3005a 0x11c35385db0cea 0x2dea016c06903ae)) (q (w 0x122c1af8ab30ea2 0x22942578903154e 0x1fc42e817d094e 0x352022cd610d1e) (w 0x208444f828706be 0x21ec3538045106e 0x2214016806903ae 0x1161c58324805b)))) (q (q (q (w 0x29aa023c6a7113d 0x4d439640df821a 0x5b444a817081ef 0x134c06f80d481f7) (w 0xe8c0ee40d5894e 0x1d743a087670df2 0x160c06a889881bf 0x5f4353889f078e)) (q (w 0x75c034885d106e 0x39d206ac88510f6 0x302016c0d5005a 0x15f45b284d311ca) (w 0x35604282428183 0x42206cc07501b1 0x14cc3a3852d0df2 0x42625387d30922))) (q (q (w 0x1d44e4815b0ae9 0x53444c80c10212 0x32a413389e3082e 0x17ca084c0690c06) (w 0x75c44c410f829a 0x44425380d48223 0xb42fa8109101e 0x16ba06ac1f103ae)) (q (w 0xbd4363874716b6 0x203c0428899094e 0x75c06a8ca911be 0x203a06ac85d07ae) (w 0x1fb410388a5030e 0x1a9c27386310182 0x154c54340c180d2 0x56a084c40f0822))))) (q (q (q (q (w 0x1d4042880f04ce 0x30446c889905c6 0x1a408484e70d5e 0x18ec35180d88183) (w 0x345413183011392 0xca46dc832704a2 0x286a06cc6050d1a 0x271c21680030042)) (q (w 0x366357826701b2 0xbd4363876702a9 0x203c0428899094e 0x1abc43680d90223) (w 0x20dc06a80c100d2 0x26e426940d9805a 0x36e208bc899094e 0xaf40c68b831b06))) (q (q (w 0x56c4e482e91436 0x15f42de811700ea 0xe5c361411784ce 0x18ec0048db912ee) (w 0x108c08b8a9f09da 0x75446f89c7082e 0x45e3018411081e 0x4420a5c17b0b89)) (q (w 0x1abc0f880d9022e 0x354060886d00d2 0x30642e802d106e 0x3b8206ac395149d) (w 0x111c06840d98182 0x10542d4855d1c16 0x4f40978c850186 0x144c07b8a37152a)))) (q (q (q (w 0xff2068c4e70f52 0x2b0c2be85331362 0x3d02088c4e716a2 0x175c088810d122e) (w 0x1e8c068816d022f 0x3dc171807500f2 0x1fc336886d09ce 0x1abc0ea88351072)) (q (w 0x2fdc08b407980d2 0x19cc25382e30106 0x1abc1ac86751122 0x20e27380f70a2e) (w 0xb427386af03fd 0xbaa068c06901b2 0x30c3688a3306d6 0x45e03a8a370bae))) (q (q (w 0x51408884a70fd9 0x28e413b810d031a 0x1b4418f816d09ce 0x1a247a041458bae) (w 0x27340a289b1027a 0x20c06881170bae 0x1a435784e701ee 0xb406080d900f2)) (q (w 0x16a203cc0c107ca 0x1abc1004083882e 0x1e440783e509ce 0xb406c80c100d2) (w 0x208403cc88510ba 0x15f416e40c18cd6 0x5b44a980e916a2 0xd6c3298a87152a)))))) (q (q (q (q (q (w 0x26c42d4810d0bc6 0x3ac2738561150a 0x44c0b68ac281a3 0x155c5b987c1152a) (w 0x139c03f80d10a66 0x17c004407f9042 0x2a540b680e916a2 0x178c1ad8653150e)) (q (w 0x139c54285a9021a 0x24c4561405f9362 0x2a543b3816d0e52 0x17c2998b730dba) (w 0x139c44c84a7008e 0x3ac357807f10ba 0x30403c802d1042 0xb603c8eb500d2))) (q (q (w 0x11e2e48b1d0d1d 0x17e01a854903c9 0x171420581ad0ecd 0x5a40a8857d0a16) (w 0x43401a8533001a 0xc2a03fc4e71562 0x218c3cb40c1801a 0x251c2e4817d0ece)) (q (w 0x5600a888481a3 0x69206cc417152d 0x105420d855500da 0x3ae70a889680db) (w 0x1e8c41f8e151071 0x11fc46c41179062 0xa420a2c2ff08be 0x29c0d3414d89d2)))) (q (q (q (w 0x29440740a7901e 0x5a6134880e814b 0x2b20b8c90f101d 0xb4405440ad85a2) (w 0x5d6152880e8153 0x203a0bbc2e1101d 0x974407409f813e 0x5ee183880e82f3)) (q (w 0x203a0c3c2a1101d 0x289c40741898e3e 0x6961688802831b 0x213a0d3cbe3101d) (w 0xb4453641ad85a2 0x7561688910838f 0x203a0ebccd9101d 0x26a440741e59876))) (q (q (w 0x7ee239880e83e3 0x203a0ffcdbd101d 0x36fc4074201985e 0x83e1688b10840f) (w 0x203a10ac2d1071d 0x26444074217981a 0x90e16885f6846b 0x203a12bcca3101d)) (q (w 0x269c407425d860a 0x99e2b7880e84c7 0x203a134c30f101d 0xb44506426f998e) (w 0x9de16885ce84e3 0x203a13cc55f101d 0x1804407427d91f2 0x6f60de880e84ff))))) (q (q (q (q (w 0x203a140c2d10cb1 0x24d44074287932a 0xa461688778851b 0x203a150c2d11651) (w 0x1ce440742a5951e 0xac6164880e854f 0x203a159c2bb101d 0x307c40742a98552)) (q (w 0xaee184880e856f 0x203a15ec2d10725 0x23bc40740bd817a 0x96e12d880e8583) (w 0x203a04dc09b101d 0xa6c40742c799fa 0x2e605c880e8537 0x203a132c265101d))) (q (q (w 0x132440742c999c2 0xb5e172880e85a7 0x203a16ec3dd101d 0x6a440742e18c16) (w 0xb8e23a880e8353 0x203a038c071101d 0x314440740a18142 0x32e065880e85cb)) (q (w 0x203a116c2d10459 0xb4412f42398472 0xa0e141880e84bf 0x203a02cc059101d) (w 0x9ec40740fd81fa 0x35606a880e84f7 0x203a0adc15b101d 0x6ec40740238046)))) (q (q (q (w 0x4e609c880e8377 0x203a059c0b3101d 0x4443640998132 0x79c3ad81e885a3) (w 0x325a174c01103de 0x64c0f842eb8442 0x1cf4122880085ef 0x36612980d8848b)) (q (w 0x1cf417cc0691009 0x745b9852a85f7 0x2f60b78427017a 0xbe20a6c5570299) (w 0x5020b7c73d0d62 0xd217cc4250766 0x104c2ec42ff8bb2 0xb2180c141006a))) (q (q (w 0x155c01a43058e7a 0xc262fe889e860f 0x25743d58455129d 0x34425084b3188e) (w 0xecc011853300ea 0x5042128035028a 0x19ac39e802d060e 0x21b473382050bfa)) (q (w 0x26c71183590ce2 0x20dc04d8805106e 0x1f440a2828e8047 0x201c01683070282) (w 0x19c44368023114a 0x19ac39e8e670136 0x81471185fd106e 0x1d43194023910a)))))))) (q (q (q (q (q (q (w 0x10943eb880b0766 0xb618383010282 0x20140a285b910f5 0xc1c18081410f9e) (w 0x3af4041873a8137 0x2545f4843b0b12 0x129c36e84d30242 0xc1442e8983100a)) (q (w 0x1d044f589390136 0x1c843928727115e 0x19c4436830916fa 0x17f441b866b05ea) (w 0x399c01182051c46 0xcc00a88851132 0x1ec410587ea8047 0x284c17281f08067))) (q (q (w 0x8e22880228107 0x2563d882110f9d 0x202204dc1691781 0xcc400440d196ca) (w 0x5fe0f88a1302fe 0x5fa105c0231041 0x2cc410417f8142 0x2ce45c80231952)) (q (w 0x24e41d285c91065 0xfe439087270e26 0x9b40e8831f077e 0xd244f7827b020e) (w 0x128406382411906 0x2e9c14682ed1a7a 0x4ec0938299009e 0xb54172815b1c92)))) (q (q (q (w 0xa5414181f91cd6 0xbec509820b067a 0x84639e88b90166 0xbdc004428f8d4e) (w 0x23a217bc00d142e 0x341394305872e 0xade17182b68613 0xb8e4f689550fe5)) (q (w 0x74411f810100d9 0x11840ef857d039e 0x1cf422a8d3700a2 0x2bdc6a086928203) (w 0x4bc2ab83730a5a 0x2cb20e7c965072e 0x135424081cf047e 0x22b424d8c8313de))) (q (q (w 0x1ee425982e30202 0x40639e88531102 0x26f423784390ad1 0x162c26c8be91286) (w 0x252c43d858302fa 0x212c5be83c70e42 0xfc244873d0202 0x20dc4428899048a)) (q (w 0xadc176822b043a 0x1a9c39e89d70012 0x175c00583091486 0x70410582111dc2) (w 0x1a9c00585d70612 0x4061088ee10416 0x77e00585d704e5 0x77c0f289d70381))))) (q (q (q (q (w 0x82c3538101013e 0x902080c2111dc2 0x5fc5db82b1039e 0x4ec48a800903d6) (w 0xbdc509873d13ae 0x16cc6c0417f8016 0xdac03e82410ca6 0x87460c801d024e)) (q (w 0x14423081f10456 0xa8c11a82b700ba 0x5fc35f81fb000e 0x1a9c17b85d71486) (w 0x404509820b0016 0x146108873d1dc2 0x314063855902d5 0x16447383970206))) (q (q (w 0x61c5d386c31a2a 0x7e473582d51c92 0xcf46548c7901aa 0x1f3c08a892880fb) (w 0x226444f83c707ea 0x201441b81bb072e 0x1f403a8225013e 0xa3c6548c7910da)) (q (w 0x82c005833d052a 0x1f610880510e7a 0xa345d380c700b1 0xb9472482d5030e) (w 0x284c105833d1cd6 0x184202cc05100fa 0x13b4182826d14ce 0x34004873d0666)))) (q (q (q (w 0x239410d407d8016 0x54c0ab80fb03a2 0x914641863706b6 0x8741158ceb04de) (w 0xe5c136832704a2 0x61c159804f0d86 0x56c086801d0532 0x7e47358e4905aa)) (q (w 0x1f409c88370e7a 0x14410586a7067a 0x227a06ac21100b2 0x774457872116f6) (w 0x9b41188377021a 0x89412281e50666 0xa5441b80d500ea 0x84402c86a700fa))) (q (q (w 0x74203ec0510416 0x320c12081070456 0x13c06389ef0692 0xb540ad828d174e) (w 0xa0c1728c191c92 0x1a9c03e8a1301fa 0x14402c820b067a 0x14600a873d0422)) (q (w 0x14202cc2e50519 0x5bc028407d8d62 0x1f603e8048818f 0x4ec00484b502bd) (w 0x1ac447f40d593ae 0xbc03e80c701aa 0xa3203ec0510416 0xb541728ba70ba6)))))) (q (q (q (w 0xcf40638a131832 0x14603e80510416 0x14202cca1300b1 0xc0c15b407d9386) (w 0x31e028825d04a2 0xb5439e80690351 0x35603e820b067a 0x354043862b0311)) (q (w 0x32a450f8c791696 0x82c03e833d00a2 0x3546548ca481ab 0x82c03e833d00a2) (w 0x2c7435a880081ab 0xccc11888710a7a 0x1aa440587ff0012 0x7e41c486c281f7))) (q (w 0x24e407d809f018e 0x1fdc4058b7b0e4e 0xbc1708377052a 0x1aa404c813910da) (w 0x14406a873d00d2 0x17c07d0416 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,995415378846400626),(5,136903090692231),(6,14698537099),(7,7140002459411986941418864359735375),(8,1761313),(9,279801350429790208583092281358),(10,1835041),(11,1121499123834839191),(12,8043748798918967836787),(13,1581239),(14,14161666199),(17,1523767),(21,1080987069898670224),(22,41875732759209444812566014132010541104),(23,9150517407947988254752),(24,118210050646062),(25,85771571175457),(26,127008090284239),(27,39881180549390833732995647108125417504),(28,34155991763778151293124625),(30,106690101873919229694304270),(32,34155954793723862473629710),(33,932341891030114350),(34,1121514516997644435),(35,871582331249792817666055667744),(36,16644882547),(40,131955288391726),(44,7637789807316649107502),(47,9187518998432672448654),(48,8080336002157135011933),(49,623989487689375270816709279792),(50,102816619053134),(51,1121523314097201198),(53,2031649),(54,968390482010407065),(56,6936818029516498550830),(57,1010265462141119302712112185369),(59,1753143),(60,554659404363948011002140033055),(62,126457730252846),(63,571994494771501847447356047391),(64,58034269075629479643529248),(65,7637789807316581924910),(67,96768164454446),(69,79724190720046),(71,9298276032315267891314),(72,79724190687278),(73,871582331471045670604538036256),(74,83572547919905),(76,4888632708974528858599149343227950),(77,1044962121035604014),(79,113809051181102),(80,716158662482157614),(81,68457675951880885720917222854052151328),(82,113809051148334),(83,4888615374185688631790935381049390),(84,5829819724262903169071),(85,927828394523099279),(86,7600707155339020124207),(87,8265006121920630620221),(88,1098981675721973874),(89,1117024661466406958),(90,792727004046802990),(91,871585958248666644077842006032),(92,8523220006007638736942),(94,9187464955237143470126),(95,9298167922280885215325),(96,8523382168583599734918),(97,8080642291464701821042),(100,842273747042017394),(101,6899838974626769027118),(103,1121520566727778418),(104,986398280094212210),(105,972895731307823218),(106,113811936665646),(107,8265123232001669980187),(108,1044962114861064231),(109,968391028141899890),(110,968374535870193809),(111,874050957662197947152369704974),(114,74962256293696170202390574),(117,7140032171782591872310311928463377),(118,15033679905),(119,1098996516981465202),(121,76170369853034771941425183),(122,1121499123834781831),(123,8486470661088258187378),(124,58491792259051910611248842437237645338),(127,510086307623468329112218894367),(130,66498779238556251163148428),(132,9187519000632232583282),(133,11142914320168420425742),(135,571996610391704227035112325235),(136,36391977464189806566101580000333611030),(139,7140032174808780615930571496308768),(140,14508844018487257410486286),(141,8080367521303252688919),(142,968376736504135827),(143,76171477229708374128934944),(144,12987070831176561827872),(145,58488567355921001171205125268318715929),(146,874005314993922238866702680079),(150,4685756613410847563534757090451570),(153,1040455772025577518),(156,571994192540046983378253004846),(160,1121523315238363340),(161,1121523315909517519),(162,8523382168583600185458),(163,1121499123901980838),(164,1008911880117485601),(165,32154429949899618616473267434784763488225103962126),(166,1121516718168154259),(167,16980426934),(168,990912328974418034),(170,1069686582993754852333218693134),(172,8523409192380924551282),(173,69822956298608908063326254),(176,8338914727844826472562),(177,74957570217160815872958496),(179,11807051150018298118176),(180,127004801294382),(184,1044962120431624238),(186,102815813951534),(187,94019452526638),(188,127004935774254),(189,97318121644078),(195,95119232557102),(197,8523413695980551921847),(198,103915459821614),(207,932332544376094859),(209,43221496380180544797007894),(210,69520134538887692943245359),(211,1022413881966911534),(214,569508639874070957905364803631),(215,97318390079534),(216,74961333740315296645193758),(217,83567246057503),(218,846779546564911218),(219,16644489331),(220,105563317084191),(222,7932924208294592069678),(223,1117015867454496920),(224,76170813119897923394715680),(226,1040455223410811022),(227,8486326530504804843567),(228,1117024664487059571),(230,9298140911124588765262),(233,10604478497),(234,569508639874070957905968783407),(235,101716235460654),(240,623989487726358860651275321500),(241,64986662715332832934453383),(249,8338910223695779127410),(250,8375790184001348624498),(251,10588994101595125514272),(252,1040432129304018990),(254,29319661219454987001913369),(255,8523364137141049483310),(256,846779545893888046),(257,100615985537169),(258,64),(259,842274846687969326),(260,871582331471207838678326116464),(261,1523894),(262,1008911880117420065),(263,94569476775983),(265,1008911879848984609),(266,8486470650642897723439),(267,932356186828791854),(273,4543799551110257259754182165364767),(274,113809185431598),(275,8302003207705168330897),(278,542282724570683648496362405935),(279,1008911880251703329),(281,1008911880251736097),(283,968375087236645023),(284,5111721875293159824528658563309614),(289,571993284664878967660584419375),(291,126457663111246),(292,1044962120432017454),(298,8523382168583600005267),(299,7932924197848426307630),(300,100616656707630),(301,792726452881645614),(303,7600882804521855770671),(305,842260551560159278),(306,842273746303639598),(307,6936818031165765992494),(308,6936818037214422122542),(310,1040432681274720302),(311,1121523315976249390),(312,842270997189050415),(314,1843312),(315,6899775913785283199023),(316,1040428280677720110),(317,833264898251276334),(318,8523368657782637125678),(319,1044962121572474926),(320,8486470661088258187311),(321,8523220008206661992494),(323,6899911046514189877294),(324,74962256293718162583183475),(325,626465971271593633750669525106),(326,932333094467485742),(328,986401580642361391),(329,9150666051479267647654),(330,1499200),(333,842260551627268142),(334,1040449723704696946),(335,69823509831548701609443443),(336,1080969475833339951),(338,1040445324785672238),(339,986391134677852206),(340,8080516178031087247406),(341,846779546632380530),(342,1288116356994252822),(343,9298023791699646570557),(346,1121511768084078706),(348,115461137539186),(349,72844680538322124657705006),(350,7674777888648294653999),(352,932338592495321134),(353,131957301805227),(355,6862936480379070136366),(356,968361341394935854),(358,87420772114478),(359,8486470648442263855218),(360,704545),(361,8523238035799512604718),(362,837760799686606894),(363,8523238035801391841326),(366,9334894775041994407982),(367,75263159303789047847223432),(368,8892371076209278074926),(370,837760800559054894),(371,542281209981927381693565763615),(372,6715330999843625779233),(373,64684246689392452439253131),(380,1121523315238363278),(381,16644522142),(382,72544146400065821831536775),(383,8523364152535822884978),(384,9187518998432672112754),(385,132503030833198),(387,1121523315238363289),(388,8338914723446846963826),(390,75264635128894884081279129),(394,981902925864427635),(396,1017898737199005810),(398,87420973473838),(403,100617462112370),(405,102816485367922),(409,100617327632498),(413,96767157788718),(414,127005875298350),(416,1116998272919207993),(419,103916131229862),(420,1080969475833340048),(421,616564265231618840321659682931),(427,1121496924475826326),(429,616567892599378012461369319538),(432,15975173127648921772049),(434,34155069282441135797829663),(438,100616522227758),(445,14020088509750529499165),(448,76169078846690581281251389),(449,279803768724034196522601160718),(451,8080642276072411545714),(468,76171477238713925323776114),(484,279803768576604373966018437152),(487,1842040971433844776),(490,1040455771018895529),(491,1753203),(496,134150553231474),(498,1884374),(499,2292152473388800892537029227970585),(510,990912328638808198),(512,136353804320784),(542,1121524412870746278),(546,1049459124130234482),(553,96722588789153246367678496),(557,3099404326940615180298),(561,896319142465953906),(563,842273745229897842),(564,66196584758190690435940467),(582,1040449725516931207),(585,23879015370789649801011222),(586,9334894775043940933771),(597,8523364149785433104498),(603,132505379938511),(617,12987016787981905813536),(620,309514329630174497402702397472),(622,118761685377159),(624,118211795902578),(626,120410819158130),(627,120410953375858),(629,118211661160562),(630,120410684416114),(636,126458871070816),(638,8597025012095827361942),(639,1080969473349263407),(649,9187514494833447780466),(655,6936818045460558168178),(674,136353267212366),(692,7018003428641322255550518705471498),(707,120960977617035),(712,37480131907821365445066780),(715,1139534415481421978),(724,986407080079966322),(731,1135030266232520860),(737,8855365002463449587776),(764,8523364149783822516363),(767,1085494518957662409),(776,63475689912756135013843058),(781,1974454),(782,8523364138790316728434),(783,96767426256942),(787,7932942225441410867314),(790,986401580642394259),(793,2398324453952106733582),(795,134705409581170),(797,124808731189362),(799,134155586650226),(800,134154512908402),(804,55617339931267281823285362),(805,131956831314032),(809,136905641074802),(810,136905640812658),(811,1013423729169129617),(833,9187464955233519591538),(842,12987485171139580911648),(846,8080516178031825715357),(847,136355885252797),(849,1080987069696835665),(864,136349106462736),(866,8523287577596651708530),(870,279807093454649707523289243680),(871,3514655),(872,1017933926738837618),(875,1945599024791339022),(878,12987016787981637378080),(881,842273745968218226),(883,986376289995956359),(885,3514653),(891,8523233532200489115763),(892,3547423),(893,990912327095312498),(894,1040449725315334286),(898,9335174021861613166706),(902,3481903),(904,34155991687194967395319822),(905,3383611),(909,932345738918355079),(916,3547457),(920,6752228994339786866833),(925,826971150172988688578250342470),(926,193),(927,126457662562382),(928,3383631),(929,139098825031710),(930,136351724069015),(932,2031798),(933,1072111387911702669827462397966),(938,3514715),(943,8523382168580378509426),(944,9150296712870456139806),(946,121510397894811),(949,842271545871089778),(950,138554573168829),(952,117660630016064),(957,1099002566443196530),(959,16644751475),(960,136352327688256),(961,124259646742642),(962,124259109585010),(963,986406529451376754),(965,8523377664984039940300),(966,981899081869263046),(967,1585386372356243488),(968,3416445),(972,1017928977057505394),(979,842273746773524594),(980,1121511768218574962),(991,126456052252696),(995,963870386419859479),(998,828762947421626482),(1004,1121520566459342962),(1005,1121523313090437255),(1012,9003029041347177382002),(1015,8855446079355061403737),(1022,136353804435486),(1036,15436791990),(1039,15436529779),(1047,8523224525001234464906),(1072,100065758928919),(1075,136354073329754),(1077,15436791923),(1081,792357796324418850233786949664),(1082,138553901891708),(1097,1017933926738862194),(1101,1121519466343170129),(1108,932333094467510411),(1111,3383583),(1115,842268247806033966),(1116,2031846),(1119,343044507239979073989135416893476788502544),(1120,3383599),(1124,914318695957930123),(1125,6863013045421294633075),(1127,19647258394225192691089440),(1128,1059731987518848873676346228762),(1131,1491065),(1133,1121520564580032626),(1137,990912328102273183),(1138,1135012671697158205),(1145,11806425149669892284448),(1147,14206428078128464511811598),(1149,86446239720617418101612558),(1151,16644882646),(1154,16644751542),(1155,16644882614),(1162,968374535870169230),(1163,75263971167721363864731762),(1165,1135043461982617785),(1167,824246703410520199),(1169,19647258443769736931311642),(1172,19647258394216945615552526),(1180,3514721),(1183,8855301933380122583070),(1185,309520072249192106574746091552),(1188,102814874558598),(1189,3383643),(1197,9298276029017134923869),(1198,1040449725382910154),(1199,34154552733070276633559054),(1201,120407194820742),(1202,1121514516997619865),(1204,136353267761230),(1205,7896026205551691227270),(1206,117660630564928),(1207,9298276030114432434290),(1208,1139547610090455154),(1210,138552827887740),(1215,136354475982944),(1216,6752228994339786801286),(1217,13577731441902855397424),(1222,102815008776326),(1225,8080637785666051260531),(1227,103366643826827),(1229,1121511768352768114),(1231,1589806406616612896),(1232,986391133402873998),(1233,986403780940742794),(1238,136352328237120),(1239,136354475720800),(1241,842273747645841542),(1242,19647258394225192422604814),(1247,1040450275608043655),(1248,121508719665298),(1249,1974502),(1250,1085491219147350155),(1254,1099002568590942322),(1255,8486340029205837258813),(1256,19647110820264355939139598),(1259,968387731620257906),(1261,14508844000472858901004302),(1266,968375087236792473),(1267,55617339931267281689108614),(1270,1135030266030686301),(1271,1080987070167130256),(1272,1040445877024571527),(1274,19647110820272602746191886),(1277,6789226065277897228334),(1280,932332543839166602),(1281,36574175444396339576037408),(1282,842274297670066290),(1284,102816753819802),(1287,1135043461982617789),(1288,1558330689396105298),(1289,113810124955694),(1291,100615985488010),(1292,846779546565165170),(1294,842274297670320242),(1295,1044962122311065646),(1296,76171477063056495614435442),(1301,1121511768487010418),(1303,7416487435123968778406),(1307,986406526230118514),(1308,8486470663288824971398),(1309,75262532168530987465097330),(1312,1017933924859535474),(1313,1121520564311597170),(1317,968374537346556018),(1318,9187523502030688821363),(1320,15348200029416728420384),(1321,1017933924591100018),(1322,76171477238698530349047922),(1326,100616455241779),(1327,64685132308770368613965938),(1335,2031731),(1337,124255217016946),(1339,842273747041992818),(1341,1013397337668722827),(1342,9039899997201130422428),(1343,977398780709625990),(1344,29319845722916825407553568),(1350,8154429267762761384050),(1353,8523224525001301680266),(1354,120410617782426),(1355,1044962120431878259),(1356,846779546565034098),(1357,1032495794575179479080858001434),(1361,986391685037965471),(1368,1040449725517127830),(1371,114363102093451),(1373,29319845736440270149648410),(1376,986376289995956366),(1378,1085494518957400233),(1379,824250001945419890),(1383,986406525491798130),(1392,34155991687204313848209440),(1394,968374537145081902),(1396,116010826260627),(1402,37782289539703984942719001),(1405,856720401243413320762238025787),(1406,614085967264501865862003212471),(1408,87420973490319),(1410,986403780672577675),(1414,827009236169709322316370542671),(1422,12987070831177367224352),(1425,458071970269077539887304269856),(1433,103915929870504),(1438,1121523315976626377),(1440,972895730301067417),(1447,1040450275608019079),(1448,29319845686869884500394006),(1449,842274846687944858),(1456,534854176828936409132123234440),(1457,139100906021032),(1459,1040450275608092807),(1461,19647258430245742634549270),(1464,1121523315238314134),(1465,136903762043084),(1466,1121523315976560841),(1468,12987070831177098764368),(1470,11806479192865622065184),(1471,842273746773524627),(1473,136901614297260),(1476,8855419042361449373723),(1483,1044962122311327951),(1484,932325396946477190),(1486,103366643605651),(1487,1121530463204868153),(1488,2398328957001978265617),(1495,121510599155912),(1508,1040449725315375251),(1511,34155991763780352463994912),(1512,435805674616520401644369838214),(1513,74962256293718160435380270),(1514,1117015863561740384),(1515,824246703410593939),(1516,824246703410585742),(1517,932333094467453073),(1524,309514329630138468605683433504),(1530,103916399558813),(1538,102816485294234),(1543,981904030141407378),(1548,93469629595694),(1550,1040432681274703918),(1562,85221950218374),(1563,10403111055),(1566,972895730300936330),(1570,9298023808193931911324),(1581,74961665934849711506137249),(1590,747675611052908593),(1591,11806208973588706598929),(1596,1040455773166624934),(1597,34155069282443883503075345),(1608,1878120897555611674),(1612,824246153319137418),(1613,968376736571383955),(1620,1859699),(1621,824246153520562329),(1627,12987070831177165439005),(1629,119861130215514),(1630,7600923336362504347663),(1631,986391134678106271),(1633,9298167939323516395550),(1638,824256598612434990),(1642,8523413693231168536710),(1643,102816753819818),(1653,1049437680767713326),(1656,102815948431406),(1668,75264155684704447117074579),(1670,986391685037899935),(1672,1013397337870090382),(1674,98967926169768),(1688,131957033476281),(1694,1117015867252736089),(1701,123155503587415),(1702,123159664853081),(1710,896308694488260742),(1712,8855364996965891448886),(1716,824246703410618515),(1724,824246703410593945),(1745,990912328102273181),(1746,6899906535768945041562),(1757,702645114417717281),(1776,11806425149670160719904),(1785,100059920670745),(1791,93469830922286),(1804,8523413693231168536719),(1809,2031671),(1819,1022417731935420554),(1821,9298276030114096889970),(1825,102816619585650),(1828,96768164479022),(1829,792727003308638254),(1830,96768433111086),(1836,842267148361449518),(1837,842268248410013742),(1845,1040432130646196270),(1846,10551893420373096783894),(1849,23878683284360327426474001),(1850,1884342),(1856,279803768724178326555694850080),(1862,123158188507169),(1863,37782510950181813489213480),(1871,23878388113937700028153887),(1879,131945757810735),(1882,1753270),(1886,138553095626845),(1892,1491059),(1893,2072688),(1904,1884275),(1931,9298239962829606887517),(1936,2031830),(1941,136355549724784),(1952,69521167673662056447795350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573637 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x15f449c85c512fd 0x29c1fd81050e4e 0xbb425b83471a7a 0x2714027828d024e) (w 0x56c24d827b05aa 0x306417280831c92 0x26409c802f1426 0xddc19e82950e7a)) (q (w 0x14403e80d505c2 0xbe02886af0416 0x22e419e805905f5 0x8c017882103de) (w 0x71a017c0510d5e 0x195a028c1310666 0x4c404a80091192 0x1660f781eb17b2))) (q (q (w 0x25c04e89810065 0xce0f7888500b2 0x138c0788c5b17ad 0x62c298829f15d2) (w 0xd409d82890bfe 0x22e4654877f084a 0x1bf202cc2fb0416 0x4ec4eb85f91402)) (q (w 0x2b1c130861080d3 0x1f619987cd09da 0x82c02c80691e41 0x2202cc8b905f6) (w 0xbfa041cd691152 0x198c43680350a8e 0x16417d88b90cbe 0x49c5ed4059913a)))) (q (q (q (w 0x20c0f7820d0292 0x812041c1ef0e36 0x162019c71b0066 0x1a9c02c40958d62) (w 0x82c0058308812f 0x26677085d700b2 0x12c4256894b0ad1 0xfc0be87211286)) (q (w 0x21ec5be83c717d2 0x221444f80091d7a 0x25c0e089d7014f 0x2c017848905ea) (w 0x264102883700b2 0x201444c820b1dc2 0x15f403781d08133 0x39c2e283bf0152))) (q (q (w 0x35c2298141000e 0xa7c5588b8911f6 0x7740b6810d0182 0x1b3c49c872103b6) (w 0x1d4085870f1182 0x31e402f853304a6 0x19a45ba886d006a 0xbc02c800b1952)) (q (w 0x17e1058099040a 0x1c8c3c880610d31 0x221444f83c716fa 0xccc27686410c8e) (w 0x164005800d0012 0x29a030c02f05ea 0xbd402c800b0912 0x20dc04b8061005e))))) (q (q (q (q (w 0x29e105820500be 0x12ac43680f31109 0x20dc04b8061014e 0x17c10280990416) (w 0x3b404a88051132 0x16435780590d62 0x18627582b480bf 0xfe444280f90fd9)) (q (w 0x1c4c39088731bc2 0x27b41d386eb1272 0x604157831f11a2 0x4ec48a81c702da) (w 0x3402f809d040a 0x2c04b88370012 0x1cf401780590416 0x82c005805107ca))) (q (q (w 0x17c02c802f1dc2 0x25609d8ab080a3 0x146429a845b0ac9 0x2fa426c84b1095a) (w 0x1c844a5887b1d7a 0xbd441b889f16fa 0x3401f802f0912 0x814442889910da)) (q (w 0x25c004809d05f2 0x82c005805100be 0xe5c03e403f80b2 0x95443686690f9a) (w 0x1f602f80590e7a 0x2546548d0915d1 0x353458e406980d2 0x1c9c49c887b113e)))) (q (q (q (w 0x1f341bb839711e6 0xbc102807d0cd2 0x1a443680971132 0x17c028820b007e) (w 0x164357888500b2 0xca017c0590d62 0x208404185bf03de 0x1cf402f802f0046)) (q (w 0xb6406c8490805f 0x1cf403c884a8067 0xfe402820b005e 0x287c08786910a59) (w 0x4ec770833d03fe 0x32a4059820b007e 0x166017885c80a3 0x492028c05107ad))) (q (q (w 0x61416c86dd139e 0x640b688c10a66 0x245405182530a5e 0x1cfc41a88cb004e) (w 0xbc14081ad03aa 0x9e17a86670276 0x13ec23b86970b21 0x171c31180130356)) (q (w 0x1ec412089b50b92 0x232c58082530d46 0x29340f385610e7a 0x1df43b389830bea) (w 0x258c48a80750e96 0x19d401386f70276 0xbc10282f5007e 0x4e53780510416)))))) (q (q (q (q (q (w 0x258c00980070459 0x19d410280270dee 0xfc5378051005e 0x1a5458640138416) (w 0x1e63a586d680bf 0x134c26b8afb1059 0x14cc4a589390a5a 0x378454087210e4e)) (q (w 0xbc39e89ed11ca 0x1e40e6407d85ea 0x105c48a80750706 0x1a8c45f82530302) (w 0x37446580090032 0x4c353807d04be 0x81417a80270dee 0x1cf409d8a6f0cea))) (q (q (w 0xfc105802f00a2 0x1d2a009c89907ae 0x4ec03a8b0109fe 0x4e0098884804f) (w 0xa0c0fc82cd058d 0x14609d88b9067a 0x28e448b81f515c9 0x95a041c4e71e82)) (q (w 0x28e400484d71422 0x134c42b40958276 0x23443aa8939012a 0x284157816d13da) (w 0xbc39e800904ae 0xddc49140958276 0x27ec0b6831f078e 0xc1648ae5113e)))) (q (q (q (w 0x20c3538837012a 0x4ec102802f059e 0xfc009820b00a2 0x20e18e81f880a3) (w 0x82c09d80510506 0x3c84028c03f0026 0x25e02883e4812b 0x33ac1ad8a7f00cd)) (q (w 0xc9c31d86371a2a 0x39ac0c38b8304da 0x335416382cd010e 0xcf41418083026e) (w 0x1441058095012e 0x146009803f005e 0x139c7a085d7122d 0x2192043c02f0276))) (q (q (w 0xbc416885717d2 0x1d9c0758878812b 0x25403d874b0082 0x1f406e86a3117e) (w 0x81417a80870d4e 0x1cf4105813b1172 0xbc0288013007e 0xbc336885a8083)) (q (w 0x14dc28d873a810f 0x183c49c86dd16f2 0x2df43a086cd0e4e 0x20d45f480a3078e) (w 0x129c353866d10ea 0x19d410282f5010e 0x144020886d1172 0x28dc24689628083))))) (q (q (q (q (w 0x129c0b1408789ce 0x1441028059012b 0x21e09d8086812f 0x227c08b8be910f5) (w 0x22fc03d874b0ece 0x129c353807d01ba 0x82c09d808700b2 0x1cf404b820505ea)) (q (w 0x1040178051007e 0x1f6c3e740138026 0x7b40c981970012 0x14ec28d807900ea) (w 0x16401f84a705ea 0x21b410280970416 0x10602880410026 0x1b743b3872902cd))) (q (q (w 0x1a9c17a804100fb 0x81404b8059106e 0x352c03e404180a2 0x20dc35382f5024e) (w 0x25c1058059007e 0x144009886d040a 0x7ac11088be8133 0x352c03c807500f6)) (q (w 0x129c17a873d0a36 0x82c02c803f0d4e 0x4c4368205012e 0x2640208051005e) (w 0x164353883700fa 0x14410282f5012e 0x1ac4009c8851132 0x15c056403f9172)))) (q (q (q (w 0x61456086e70af2 0xfa020c21f0b32 0x1d14041405181ca 0xfc10580510506) (w 0x4b4298405185f6 0x4ec113833309d6 0x29bc1058f210452 0x1e6009803f05f6)) (q (w 0x1c4c1298a5d074d 0x5cc03d8721136a 0x1ec443d83c518de 0x16617a80590fd6) (w 0x34c41ba863b0bdd 0x1374010801f091a 0x87c6888243046e 0x21c09d805904be))) (q (q (w 0x3c8401f8013005e 0x814537883700f2 0x226417d80510416 0x3a34009c0130d62) (w 0x1ac009401f8e7a 0xbc358801e805f 0x35e44f38bd8803f 0x80c0a4403f872e)) (q (w 0xfe0f7891f007e 0x27ec3248a9303a9 0x6041cb812717b2 0x8341098d691956) (w 0x20840f7873d007e 0xbc00f86b10046 0xbec35780138026 0x8e0908072803f))))))) (q (q (q (q (q (q (w 0xbe0f787310425 0x4c01fc6af14dd 0x16609d8a3680a3 0x22e402880871e41) (w 0x1aa408f801f0416 0x4c35a80130e7a 0x1abc00986b5002a 0x7e1d080138026)) (q (w 0x4a028c3230025 0xf6c00940738656 0x1ee3b5801280f3 0x4a03ec19d0025) (w 0x63c00940838336 0x25e0cc8012810f 0x4a04cc1950025 0xeb4009409d8762))) (q (q (w 0x28e0c180128143 0x4a053c1910025 0xee400940a9876a 0x2ce1de8012815b) (w 0x4a060ce430025 0x5d400940c799e2 0x35e197801281ab 0x4a06cc3ab0025)) (q (w 0xebc00940dd87be 0x39e4c6801281cb 0x4a075c7990025 0x1e9c00940ed932e) (w 0x3e60d2801281e7 0x4a07dc7050025 0x236c00940fd960a 0x40e68680128203)))) (q (q (q (w 0x4a082cb7f0025 0x396c00940b18162 0x42e5048012820f 0x4a087ccd70025) (w 0x1dec00941159b4a 0x47e50c8012822f 0x4a092ca1d0025 0x28ac009412d9442)) (q (w 0x54e10080128273 0x4a0abc2070025 0x1bec009415b9482 0x58e5b1801282bf) (w 0x4a0b3c8b70025 0x2fd4009416b9292 0x5ce10a801282df 0x4a0bacc9b0025))) (q (q (w 0x98c009417d94aa 0x60630e801282ff 0x4a0c1c2670025 0x9a40094185836a) (w 0x6261388012830f 0x4a0c7c2770025 0x47400941919b46 0x64e53b8012823b)) (q (w 0x4a0cac2870025 0x1a7400941978c5a 0x66e47180128333 0x4a0cec1e30025) (w 0x28ec00941a5892a 0x6ae54c80128353 0x4a0d6c2910025 0x7c04041b5973a))))) (q (q (q (q (w 0x1960328012803f 0x4a040c2a70025 0x51c00941bb8552 0x5e00b8012828f) (w 0x4a0e0c2bb0025 0x1b8c00941c796a6 0x73e28f8012839b 0x4a05fc0bf0025)) (q (w 0x119c00941d19546 0x77e231801283ab 0x4a0f1c6c50025 0x13f400941e594be) (w 0x7c614d801283d7 0x4a0fac43d0025 0x7cc00941f984ca 0x7ee313801283e7))) (q (q (w 0x4a0ffc2d30025 0x3014009420185ae 0x81616e80128407 0x4a103ccbf0025) (w 0x3964009420b940a 0x1c60388012841b 0x4a018c0310025 0x3d400942119366)) (q (w 0x32e065801281eb 0x4a064c0c90025 0x8e400942159342 0x4e15580128437) (w 0x41c10ecdff04a1 0x2f440c41078406 0x175c483815b0012 0x30a0adc0d5103e)))) (q (q (q (w 0x96a10fc6d1013a 0x87c40c422782f6 0x207c2eb80d502b6 0x5841d4800882b7) (w 0x2f403d421f89ce 0x241c40c800d0da2 0x161a006c81f0bae 0x139c10f865d0f06)) (q (w 0xb7a05ec893139a 0x70c2d48251088e 0x7845b9841501ba 0x2a54001813f1382) (w 0x2b40618a3702a2 0x129c088413f89ce 0x221442e88050226 0x1f403d86830f9e))) (q (q (w 0x2f4067813f02da 0x20840b086d11126 0x56c40f85d71132 0x5440c814f001a) (w 0xe5412c8146801b 0x944022886a817b 0x31c07a820d14a6 0x3445c80bd0bae)) (q (w 0xdb40ea80b4808b 0x2041f78009058a 0x3ec529811f1486 0x1140cc8ee10182) (w 0x6c2eb88b9017a 0x71c0ba400d801a 0x270c0064045823a 0x20633482d0801b)))))) (q (q (q (q (q (w 0x240c28205141d 0x12243c28ae501ee 0x19406081f3022e 0x39d400685d70092) (w 0x3ee1128166816b 0x5dc128838b028d 0x832088c0bd018e 0x294207ac0c701ea)) (q (w 0x3240b689ed1922 0x3dc26b80f50326 0x175c4b881f301d6 0x19424480c1001a) (w 0x2d477086af1132 0x32a006c8851cea 0x8bc1198ccd02d6 0x2f477080c1001a))) (q (q (w 0x3673a801b016a 0x2d6006803111fd 0x2062017c02f0291 0xf5a05ec00d0062) (w 0x285c10a40eb8062 0x84207ac0d50222 0x3d4103801702fe 0x21ac0f940f58376)) (q (w 0x2d407a80310bae 0x15da006c0bd001a 0x23a05ac59309ca 0x3405a84e70b2e) (w 0x2d6507863e811f 0x2d205ec6ab0019 0x2d405440d981b2 0x343588906816b)))) (q (q (q (w 0x3de358800c81eb 0x3d4244804900c9 0x23a08ec00d0d62 0x71c1ba408f8092) (w 0x834108819715d2 0x3544d180c701ea 0x11a40be411f823a 0x35405e811f000a)) (q (w 0x47404785d701ea 0x11a402b8106823f 0x64c05980d71326 0x3d408e808f023e) (w 0x14413d8194811f 0xdb418a8ae5027a 0x114106405181ea 0x354063808f00a2))) (q (q (w 0x1e1406c404581ea 0x3d402280c10356 0x11647f80bd0bae 0x3d402280490325) (w 0xc62006c00d0d62 0x3d405e804902fa 0x3600680d50bae 0x12406087850169)) (q (w 0x342eb80f5017a 0x20c03e8008801b 0x3607b800c808b 0xab2028c4ed1345) (w 0x21c0e9408f8df2 0x3a40788530816b 0x3663148170817b 0x2f4c14983d51839))))) (q (q (q (q (w 0x343a48ca9067a 0x104434f83e081eb 0x78c0ea81e50012 0x6ac085825104f6) (w 0x194244812501e6 0xcf406081bd018e 0x2dac3fe40f781aa 0x2d444f87eb07a2)) (q (w 0xb0c27786a5010e 0x18343b2840f0822 0x78c2f882b906a2 0x240ea81df04f6) (w 0x3dc0b680b901ca 0x4341bb80d5037a 0x30407981250402 0x1d2419e829501ea))) (q (q (w 0x6d400440b5801a 0x9440f58025068e 0x32a456285ed0266 0x2d419e80c701aa) (w 0x9b2012c00d0e92 0x39340e0830302ae 0x1d2405a833d004a 0x36419d4025801a)) (q (w 0x3dc05c800903be 0x304079820101aa 0x1d2419e80b5004a 0x27c0044025801a) (w 0x89410e40b5831a 0x5ec72440b981f6 0x7c65d40d9844a 0x21b406880f592ea)))) (q (q (q (w 0x1acc353841d084a 0x34764802500ce 0x392405d81ca81a3 0x2ee0bd806f052e) (w 0x1c9c63d8939016d 0x212c63683f910ba 0x2ec05588050d46 0x14b420a810d01c2)) (q (w 0x19044cd86850ca6 0x226454684eb083e 0x19c35986b10d4e 0x34012860502f2) (w 0x344028846d1d6a 0x1c403d83bf07de 0x3b2435986a7041a 0x94063825101aa))) (q (q (w 0x19c407f881c80a3 0x2ae351880500e3 0x89c21580b790da 0x19c02884290177) (w 0x9435880c704a2 0x2a342434051801a 0x18dc3498a7f16e6 0x9bc033860503ae)) (q (w 0x1a9c06e816f0c32 0xac0258057015a 0x1ec04f86b10116 0x34600681070166) (w 0x14ac20a863b1679 0x34e5b9800d01a6 0x17a420f87d90829 0x34546848701a6)))))))) (q (q (q (q (q (q (q (w 0x31141658e4d1d6a 0x12c01580d107de 0x1ec04f808b00ae 0x9435986b10d4e) (w 0x14408380ad0166 0x19c599408b9d92 0x22c0b480211c9a 0x9402880ad020e)) (q (w 0x19c40494051801a 0x1f1c0ec88af0eba 0x1a1440289ed02ca 0x2c4041823d1336) (w 0x21b44b580f101c6 0x109406c820d0306 0x1acc35886a70136 0x18140bc80e502da))) (q (q (w 0x940338ec9013a 0x5ec517408b801a 0x14b4436842d0156 0x3c4058899b0d0a) (w 0x394358820d01d2 0x5e40128067013a 0x2ec764808b001a 0x31c12880670116)) (q (w 0x14400680250d62 0x2a40b583ee80cf 0x1a9c10e805300f6 0x3415280250d66) (w 0x24e06e81828117 0x26e5e48c3505f1 0x1e444ba837b12d9 0x201432381db0de2)))) (q (q (q (w 0x3c4041864113da 0x2840c680b500ea 0x5b435986b10d4e 0x26c76480930fd6) (w 0x88a041c00d004a 0x2d843e38b510436 0x35743f486850d0e 0x85c25089ef0bd2)) (q (w 0x16c55b80bf100a 0x54c00482c100fa 0x24c11e809b0106 0xa9405c808b0496) (w 0x9435986b10d4e 0x1440b6800d1d92 0x5e460c405b80ce 0x2a403d825100a6))) (q (q (w 0x2f2041c00d07de 0x39347258a730bd2 0xf444cf408b801a 0x221444f884b0b8e) (w 0x1a8c0a98009017e 0x1a9c17681af058a 0x22c75a4093804a 0x5ac3f580830126)) (q (w 0x9435986b10d4e 0x3b2402d806700a2 0x1a2c26e80b680a3 0x3064010809102e2) (w 0x19c02d805102d2 0x5400680250d62 0x21b2028c0250d62 0x184276805b81ea))))) (q (q (q (q (w 0x4e435986a70012 0x94028820301aa 0x3141a440619d92 0x10c4f8801d0052) (w 0x760b48429014a 0x215c4328af50f89 0x20144f68223179e 0xbf406185f51042)) (q (w 0x61c1df889904fe 0x21b2014ceb50fd6 0x5c434584dd00e2 0x9e444d8021127e) (w 0x7401482ed034e 0x80c06580d500c2 0x93435986b10d4e 0x4e426b8101001a))) (q (q (w 0xa6764802500a2 0x18c55d83f9108d 0x1a4c64885330e46 0x306417683bf0bca) (w 0x187c07680bf021e 0x5ac106804500a6 0x1acc35886a70352 0x19540398101001a)) (q (w 0x4e4078816d09ae 0x1894047877c8087 0x1bc243810d0942 0x180c3458415169e) (w 0x9fc27080010bea 0xc23680251132 0x6006827905da 0x4345834904f9)))) (q (q (q (w 0x1864043805b04fe 0x740b686a7049e 0x14409c80290086 0x3b2400680250d66) (w 0x6842738eb48003 0x3c402180030002 0x9402881390052 0x1e418640019d92)) (q (w 0x195400081d3045e 0x1ac4359805100e6 0x9435780251d92 0x32a40fa8a1e8003) (w 0xe2c13d81110326 0x34012833d028e 0x7d4124401d8002 0x30dc0ff80090042))) (q (q (w 0xe2c13d801d00a6 0x419e8025028e 0x760758001801a 0x9600080311d69) (w 0x22014cca91c31 0xa0c07981f903e2 0x4012833d003a 0x1d040194001801a)) (q (w 0x2b8439085f51182 0x51a006c2f511e6 0x27d200ec39504c2 0x4140ba825306ee) (w 0x1a541a54025826a 0x1c3c08685f51272 0x94c16c89db0e22 0x129c0068377028e)))))) (q (q (q (q (q (w 0xa5444282f5010a 0x4764885d07ae 0x14ba006ca6f1dc2 0x155c526812f0bce) (w 0x1ac400688988063 0x36357880514de 0x4641df82990151 0x5e08680171252)) (q (w 0xbc409183cf07ed 0x1c843ae802305de 0x360068a6e8047 0x268c2bd805d0165) (w 0x2404687a48067 0x34c42fa81750072 0x2e5c423884d0a66 0x50c357803505f2))) (q (q (w 0x6c00087711092 0x276a01cc6670016 0x94129829f021a 0x96000818b18f2) (w 0x19a400082f510da 0x2e62021cca90072 0x9469884ff02ea 0x21bc01a82f9172e)) (q (w 0x2c00d80010086 0x9665480390cd2 0x9403a82f910d9 0x1abc764800d0cd2) (w 0x72400640259dc2 0xe60128049004a 0x222c43f8b1d1155 0x159426b8afc8087)))) (q (q (q (w 0x25743c584550826 0xd844a586c1098a 0x10c4ad87670eba 0x109400d87810d52) (w 0xd42998ca90bfe 0x1ad432f887f0efe 0x4654877f0316 0x3401c80251d92)) (q (w 0x3640280250092 0x3200dc397028d 0x10ac00c400d8102 0x7b417581e88033) (w 0x3abc3a540258112 0x6a01cc0750276 0x45412040318062 0x2404480550062))) (q (q (w 0x21b400e89150486 0x257c14a40318cd2 0xdbc129807506ee 0x226409881051932) (w 0x1e018800701ae 0x2a5c6988b670051 0x9ac4178c990042 0x40038003000a)) (q (w 0x2c32003cec9001a 0x9c3a387670f1e 0x129c0b9813b122a 0x21ac32588491106) (w 0x433380070e7e 0x2152003cec9001a 0x643b88869006e 0x24000882f06ee))))) (q (q (q (q (w 0x86334800d142e 0x21244418b230339 0x8439f886b0c96 0x29c4f686670012) (w 0x1c04c80970146 0x3400086a71d92 0x240348172800f 0x2c000813b033e)) (q (w 0x3b24003800d07ae 0x1c764800b01ce 0x6dc003c015001a 0x17a010c2950017) (w 0x1d1c3b3888b094e 0x245401c865f0a8a 0x34000877f0276 0x22640058021000e))) (q (q (w 0x840e480488043 0x640244021800e 0x1dfc09b8097014e 0x2c04c80a70012) (w 0x54003800d0042 0x2f5c6bc802e800f 0xfc003400b83de 0x1ac453740078e7a)) (q (w 0x1d841e44007800e 0x5b40e6400d9002 0x473681db021a 0x4042800700ca) (w 0x7f200cc00700ca 0x211c42087c30b86 0xb6c14c80c88043 0x934125825307de)))) (q (q (q (w 0x1c07c81250026 0xd9441040278002 0x2742014c0011132 0x21474f89f506c6) (w 0x217430d8028805f 0xa6402884b045e 0x2084000836504e9 0xc435889688063)) (q (w 0x20140dc80291096 0xddc12981248053 0x417a88f305b2 0x212c7658031800e) (w 0x1bd4457870d0e42 0x1940008019010a 0xde11780070052 0x1a9c0d8800d0e85))) (q (q (w 0xa403280c10002 0xdc3fc822f000e 0x3435387fc801b 0x2f443d5400d806e) (w 0x1f402680531536 0x1fac14c819302da 0x94c0b782db0476 0xbb41798125025a)) (q (w 0xefc1fb83f906ee 0x60414e8009030a 0x1abc378889f0182 0x22bc39080311132) (w 0x21400c86f50e1a 0x8bc00380650002 0x175c4b78026806f 0xc444c86af006e))))))) (q (q (q (q (q (q (w 0x21400680c11096 0x1c3400380650002 0x6445787210dea 0x2142013c029045e) (w 0x210c33180210d5e 0x732010c0270002 0x8c78b8017010e 0x1fbc443800f008e)) (q (w 0x1d74006889f0fa2 0x1c840108031004e 0x6437a870d115e 0x8bc0038065010a) (w 0x3e35780010052 0x21c0c8805d0311 0x1fac433857d0192 0x25fc65b8b1d0b8a))) (q (q (w 0x1d74013800f1a7a 0x3040008019115e 0xa4006889f045e 0xc2006c805000e) (w 0x1bd4457870d0e42 0x1940008019010a 0x212c402800f800e 0xa400886b51132)) (q (w 0x1ac40064017801a 0x3c35a8f2a8043 0x5c00680210366 0x36402884b0052) (w 0x941748005031d 0x40a482130146 0x285c0e64005800e 0x3a0200bc007012e)))) (q (q (q (w 0x15f45d78653173e 0x5442228a95082a 0x25c27387870212 0x8600880070002) (w 0x8e0088ebd1d01 0x840118df30f9d 0x221435388990002 0x8642e800d1096)) (q (w 0x78408181c303d1 0x30c54a805d00ae 0x25c273878702a2 0x8c1bc87be804b) (w 0x208401284f9048e 0x226401085130d4e 0x1c000884b001a 0x14ec6f983c88043))) (q (q (w 0x2264442885d0f9e 0x4425800d000a 0x252002c02110da 0x212c4d789690022) (w 0x241444c80050002 0x1ac43a486af000a 0x3caa002c8211c46 0x4941bb8bd50792)) (q (w 0x1a9c0d28d3d04c2 0x46000800700ca 0x934150803b0199 0x16f41f7840f08fe) (w 0x29f408b85d70022 0x7a427281c30482 0x83c02780330336 0x16400182bf00ba))))) (q (q (q (q (w 0x81c0e881cd0016 0x340008097002e 0x1c00280c11096 0x38dc142828a8007) (w 0x624079836f014e 0x3400081fb0276 0x4600380050182 0x34f479583c912fd)) (q (w 0x4c13081628043 0x175c0108377024a 0x4353801103e6 0x1c00280651096) (w 0x2bc54d40118006 0x3a04009c7e710ee 0xddc1fd89ed0e46 0xdbc17a816d0146))) (q (q (w 0x409d8899039a 0x1c44f80650182 0x82426980128043 0x21cc39187271272) (w 0x5b4051837713da 0x30400081cd06de 0x84003889f00ca 0x212c00280030022)) (q (w 0x303c3494013801a 0x9442f286550f52 0x7cc5c1801d024a 0x64c2eb82bf0d76) (w 0x4c40e78a170132 0x840f98013026e 0x14425800d0022 0x2a001c003000e)))) (q (q (q (w 0x3400181490146 0x1a2461e4003800a 0x38dc0ef811712de 0x3cc1b780a70012) (w 0x40fd813b0312 0x3c84005c0070182 0x4e73984008023 0x1aa400686af0021)) (q (w 0x1aac001c0050006 0x233c12983468023 0xefc02084ff07de 0x74453d8299057e) (w 0x30404b8017040e 0x4a00bc001000e 0x62414c83bf14f6 0x19406081930356))) (q (q (w 0x3ca009c001000e 0x2640538a171c6e 0x5c0f986b10026 0x3400380110016) (w 0x2e00180051096 0x83a001c6b50005 0x64c0d581e9057e 0x36ea008c0070002)) (q (w 0x4405180e7123e 0x14001800b03de 0x26b2001c00d1096 0x22002c48900ca) (w 0xaf424e815f159e 0x1714250857d0f1a 0x26bc39389390b92 0x22640df800511e6)))))) (q (q (q (q (q (w 0xd429984250002 0xc24480650682 0x1a9c3558005800e 0xc2448065029e) (w 0x2412005c6a9000e 0x1224032800b0d4e 0x8ba005c0070006 0x772005c00b0d56)) (q (w 0x2114429811303ee 0x1fe43e18815108e 0x4601e8b1c801b 0xb431987cb0f92) (w 0x5040a281430002 0x14cc17c8075000e 0x444144013806a 0x4009881b103a))) (q (q (w 0x5140a1848900ca 0xbe403a80070282 0x2002008c0350a66 0x1ef43fa8cc307ce) (w 0x14cc00682f50022 0xd444c814500ea 0x40a1814105f2 0x1c001848900ca)) (q (w 0x19475a400b8016 0xc00580070912 0x19473a400b8d5e 0x3600380030912) (w 0x1fc445400b8016 0x19448288d702b2 0x712008c0070912 0x226400282f50346)))) (q (q (q (w 0x194425800b0682 0xc00080070912 0x1e2c35a81be800b 0x19943db8013898a) (w 0x4c3d04017806a 0xd045d08005002e 0x241401a80011096 0x44003848900ca)) (q (w 0x19443080030016 0x201400180070912 0x1224032800b120e 0x20140dc80070006) (w 0x20841808076800b 0x122403280050017 0x208471180070006 0x1c001848900ca))) (q (q (w 0x2001c73d001a 0x139c44c885d05ce 0x1dc0018007060e 0x16f2002c6af110a) (w 0x1ec1fe80fd08f6 0x1a0c273814d0da2 0x206400380cf0006 0x3600286a70bae)) (q (w 0x1154036849310b9 0x16a43c38a95082e 0x4001855709ce 0x206400385d7019e) (w 0x1c00680870236 0x171a002c821000a 0x170c65e884101be 0x40018557060e))))) (q (q (q (q (w 0x2114429858300b6 0x2172006c005108e 0xc1c44c82f5005e 0x1a9c02d80010006) (w 0x1abc00286a7001a 0x1d2440288211cea 0x212c0078eca800b 0x1f40c9400d800a)) (q (w 0x23dc00480118532 0x6c086812b04a6 0x214060800306ae 0x4e00380650002) (w 0xc097838701e5 0x210a00bc0070182 0x52a00dc8510cc6 0xfec1fb82f11d1e))) (q (q (w 0x2400882da803b 0xddc092820b04a6 0x21b40aa84a5003a 0x5c4bf81210036) (w 0x1be424481ad0026 0x1c34457875d0e42 0x19404280190dea 0x21b2008c001000e)) (q (w 0x259443d8013803e 0x227c00880c10006 0x5e0028007001a 0x3bc1fb83810011) (w 0x246c2eb826b02d6 0x3cc0e680db06ee 0x292c09789e51c76 0x6e00380c10006)))) (q (q (q (w 0x212c00d801310cd 0x3444f8011002e 0x1400c88af0e42 0x1ac4002ce8d100a) (w 0x3c425400d8e92 0x1ad4035800d1132 0x1640280050d62 0xc00381290ebd)) (q (w 0x79a006c0051d6a 0x4a42ab89bf01ce 0x3e75a80050006 0x154243876d0159) (w 0x63c0f680570096 0x2dc406d80e7082a 0x40948557137e 0x143538003000e))) (q (q (w 0x16dc110802b1d6a 0x1a9c001800f0432 0x1c005800d000a 0x364d6800b800a) (w 0x26bc4138d611405 0x226406d82ff1c46 0xc00380010252 0x34482800b000a)) (q (w 0x39d400a861b0016 0x7ca000c7490d62 0x2f640ae8b410bae 0x240ea81df04d6) (w 0xdbc04c8097014e 0x30409380f3039a 0xc00380050002 0xe7a)))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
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
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h53 h59 h95 h117 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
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
  have good : Claims4 f s2573637 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3972,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z786,(R u128 Z1648 128),Z2680⟩,⟨⟨Z317,Z4132,Z317,Z317⟩,(R u18 Z986 18),(R u98 Z1944 98),Z3091⟩,⟨Z498,Z1211,(R u34 Z2137 34),Z3496⟩,⟨Z646,Z1411,Z2331,Z3849⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4045 u53 53) u117 117),(R u65 Z127 65),(R u65 Z127 65)⟩,Z808,Z1781,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z343,Z4162,Z343,Z343⟩,Z1052,Z2011,(R u128 Z3219 128)⟩,⟨Z541,Z1254,(R u59 Z2190 59),Z3614⟩,⟨Z666,Z1447,Z2364,Z3901⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4067,(R u1 Z195 1),(R u1 Z195 1)⟩,Z829,(R u98 Z1826 98),(R (R Z2961 u123 123) u125 125)⟩,⟨Z394,(R u82 Z1108 82),Z2045,Z3319⟩,⟨Z560,(R u18 Z1302 18),Z2240,Z3680⟩,⟨Z710,Z1501,Z2446,Z3924⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4111,(R Z272 u2 2),(R Z272 u2 2)⟩,Z952,Z1882,(R u63 (R u59 Z3023 59) 63)⟩,⟨(R u65 Z434 65),Z1167,Z2093,Z3405⟩,⟨Z612,(R u59 Z1356 59),Z2276,Z3761⟩,⟨Z751,Z1535,(R u59 Z2614 59),Z3949⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3979,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z790,(R Z1653 u95 95),Z2693⟩,⟨⟨Z328,Z4138,Z328,Z328⟩,(R u82 Z1000 82),Z1958,Z3113⟩,⟨(R Z510 u66 66),Z1215,(R u98 Z2152 98),Z3536⟩,⟨Z651,Z1423,Z2341,Z3861⟩⟩,⟨⟨⟨Z139,Z4049,Z139,Z139⟩,Z812,Z1791,(R u128 Z2903 128)⟩,⟨⟨Z347,Z4166,Z347,Z347⟩,(R (R Z1072 u81 81) u117 117),Z2020,(R u128 (R u127 Z3292 127) 128)⟩,⟨Z545,Z1267,Z2211,Z3619⟩,⟨Z670,(R (R Z1471 u31 31) u61 61),Z2369,Z3907⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4073,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1836 98),Z2966⟩,⟨Z400,(R u82 Z1119 82),Z2055,Z3327⟩,⟨Z574,(R u82 Z1322 82),Z2252,Z3703⟩,⟨Z718,Z1510,(R (R Z2460 u47 47) u64 64),Z3930⟩⟩,⟨⟨⟨Z281,Z4115,Z281,Z281⟩,Z962,(R (R Z1901 u97 97) u117 117),(R u63 (R u59 Z3030 59) 63)⟩,⟨(R u65 Z443 65),(R (R Z1180 u95 95) u119 119),Z2103,Z3452⟩,⟨Z616,Z1375,(R (R Z2300 u47 47) u61 61),Z3794⟩,⟨(R (R Z774 u95 95) u111 111),Z1546,Z2636,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4030,(R u1 Z100 1),(R u1 Z100 1)⟩,Z794,(R u98 Z1736 98),Z2768⟩,⟨⟨Z332,Z4154,Z332,Z332⟩,(R u82 Z1010 82),(R (R Z1983 u47 47) u55 55),Z3117⟩,⟨Z517,Z1222,(R u98 Z2160 98),Z3543⟩,⟨Z656,Z1427,Z2354,Z3874⟩⟩,⟨⟨⟨Z184,Z4055,Z184,Z184⟩,Z816,(R Z1796 u97 97),Z2912⟩,⟨Z351,(R u18 Z1083 18),Z2028,(R u128 (R u127 Z3296 127) 128)⟩,⟨Z550,Z1274,(R (R Z2222 u111 111) u123 123),Z3635⟩,⟨Z698,Z1490,Z2375,(R (R Z3913 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4077,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1840 98),Z2992⟩,⟨Z404,Z1129,Z2061,Z3339⟩,⟨Z593,(R u82 Z1329 82),Z2256,Z3733⟩,⟨Z722,Z1516,(R u128 Z2480 128),Z3936⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4121,(R Z294 u66 66),(R Z294 u66 66)⟩,(R Z967 u81 81),(R u34 Z1916 34),(R u63 (R u59 Z3037 59) 63)⟩,⟨(R u65 Z450 65),Z1187,(R Z2114 u97 97),Z3462⟩,⟨Z622,(R Z1391 u123 123),Z2320,Z3816⟩,⟨Z778,Z1606,(R (R Z2645 u119 119) u123 123),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4039,(R u65 Z117 65),(R u65 Z117 65)⟩,Z804,(R Z1770 u33 33),(R (R Z2801 u114 114) u117 117)⟩,⟨⟨Z336,(R (R Z4158 u53 53) u117 117),Z336,Z336⟩,Z1023,(R Z2006 u111 111),(R (R Z3200 u61 61) u64 64)⟩,⟨Z529,Z1232,(R u59 Z2173 59),Z3595⟩,⟨Z660,Z1436,Z2359,Z3895⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4061,(R Z190 u66 66),(R Z190 u66 66)⟩,Z821,(R u34 Z1810 34),Z2948⟩,⟨Z378,(R u18 Z1094 18),Z2041,(R u128 (R u127 Z3300 127) 128)⟩,⟨Z556,(R Z1285 u81 81),Z2229,Z3651⟩,⟨Z705,(R (R Z1497 u95 95) u125 125),Z2379,Z3917⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4105,(R u65 Z237 65),(R u65 Z237 65)⟩,Z948,Z1867,Z2998⟩,⟨(R u1 Z417 1),(R (R Z1154 u31 31) u55 55),Z2070,Z3382⟩,⟨Z604,Z1341,Z2265,Z3745⟩,⟨(R (R Z747 u31 31) u47 47),Z1529,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3940⟩⟩,⟨⟨⟨Z309,Z4127,Z309,Z309⟩,(R u18 Z973 18),(R u98 Z1932 98),(R u59 Z3075 59)⟩,⟨(R Z483 u2 2),Z1197,(R u34 Z2125 34),Z3467⟩,⟨Z632,Z1400,(R (R Z2326 u111 111) u125 125),Z3830⟩,⟨Z782,(R (R Z1630 u31 31) u64 64),Z2665,Z3966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3975,(R u65 Z24 65),(R u65 Z24 65)⟩,Z787,(R u128 Z1650 128),Z2681⟩,⟨⟨Z318,Z4135,Z318,Z318⟩,(R u82 Z997 82),(R u98 Z1948 98),(R u128 Z3108 128)⟩,⟨Z501,Z1212,(R u98 Z2145 98),Z3498⟩,⟨Z647,Z1412,Z2332,Z3852⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4046,(R u65 Z128 65),(R u65 Z128 65)⟩,Z809,Z1782,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z344,Z4163,Z344,Z344⟩,Z1057,Z2013,Z3222⟩,⟨Z542,Z1262,(R Z2192 u47 47),Z3615⟩,⟨Z667,Z1455,Z2365,Z3902⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4068,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z890 18),(R u98 Z1827 98),(R Z2962 u123 123)⟩,⟨Z396,(R u82 Z1109 82),Z2046,Z3323⟩,⟨Z562,(R u18 Z1303 18),Z2241,Z3684⟩,⟨Z713,Z1502,(R (R Z2456 u47 47) u64 64),Z3925⟩⟩,⟨⟨⟨Z275,Z4112,Z275,Z275⟩,Z953,Z1887,(R u63 (R u59 Z3024 59) 63)⟩,⟨(R u65 Z437 65),(R Z1176 u95 95),Z2094,Z3417⟩,⟨Z613,(R u59 Z1361 59),Z2285,Z3762⟩,⟨Z752,Z1536,Z2623,Z3950⟩⟩⟩,⟨⟨⟨⟨Z88,Z3980,Z88,Z88⟩,Z791,(R u34 Z1719 34),(R Z2696 u114 114)⟩,⟨⟨Z329,Z4139,Z329,Z329⟩,(R u82 Z1007 82),Z1962,(R u128 Z3114 128)⟩,⟨(R Z511 u66 66),Z1216,(R u98 Z2154 98),Z3538⟩,⟨Z652,Z1424,Z2342,Z3866⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4050,(R Z165 u2 2),(R Z165 u2 2)⟩,Z813,Z1792,Z2904⟩,⟨⟨Z348,Z4167,Z348,Z348⟩,(R (R Z1074 u81 81) u117 117),Z2021,(R u128 (R u127 Z3293 127) 128)⟩,⟨Z546,Z1268,(R (R Z2217 u111 111) u123 123),Z3620⟩,⟨Z671,Z1478,Z2370,Z3908⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4074 u53 53) u117 117),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z906 82),(R u98 Z1837 98),Z2977⟩,⟨Z401,(R u82 Z1120 82),Z2058,Z3328⟩,⟨Z575,(R u82 Z1323 82),Z2253,Z3706⟩,⟨Z719,Z1512,(R u128 Z2473 128),Z3931⟩⟩,⟨⟨⟨Z282,Z4118,Z282,Z282⟩,Z963,(R (R Z1903 u97 97) u117 117),(R u63 (R u59 Z3031 59) 63)⟩,⟨(R u65 Z446 65),(R (R Z1181 u95 95) u119 119),Z2106,Z3456⟩,⟨Z617,Z1381,(R (R Z2302 u47 47) u61 61),Z3799⟩,⟨(R (R Z775 u95 95) u111 111),Z1548,(R (R Z2641 u119 119) u123 123),(R (R Z3956 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4034,(R u1 Z102 1),(R u1 Z102 1)⟩,Z795,(R u98 Z1739 98),(R (R Z2776 u50 50) u53 53)⟩,⟨⟨Z333,Z4155,Z333,Z333⟩,(R u82 Z1011 82),(R (R Z1984 u47 47) u55 55),(R Z3121 u123 123)⟩,⟨Z518,Z1225,(R u98 Z2161 98),Z3589⟩,⟨Z657,Z1428,Z2356,Z3875⟩⟩,⟨⟨⟨Z185,Z4056,Z185,Z185⟩,Z817,Z1799,Z2922⟩,⟨Z352,(R u18 Z1088 18),Z2031,(R u128 (R u127 Z3297 127) 128)⟩,⟨Z551,Z1277,Z2223,Z3639⟩,⟨Z700,(R Z1494 u95 95),Z2376,Z3914⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4078,(R u65 Z231 65),(R u65 Z231 65)⟩,Z917,(R u98 Z1841 98),Z2994⟩,⟨Z405,Z1132,Z2062,Z3341⟩,⟨Z595,(R u82 Z1331 82),Z2257,Z3735⟩,⟨Z723,Z1525,(R u128 Z2481 128),Z3937⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4122,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z969 u81 81),(R u34 Z1917 34),(R u59 Z3042 59)⟩,⟨(R u65 Z452 65),Z1190,(R Z2115 u97 97),Z3463⟩,⟨Z628,(R (R Z1392 u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3823⟩,⟨Z779,(R Z1627 u31 31),(R (R Z2646 u119 119) u123 123),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4040,(R u65 Z118 65),(R u65 Z118 65)⟩,Z805,Z1777,(R (R Z2802 u114 114) u117 117)⟩,⟨⟨Z340,(R (R Z4159 u53 53) u117 117),Z340,Z340⟩,Z1025,(R (R Z2008 u111 111) u119 119),(R (R Z3201 u61 61) u64 64)⟩,⟨Z531,Z1233,(R u59 Z2178 59),Z3596⟩,⟨Z663,Z1440,Z2361,Z3896⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4062,(R Z191 u66 66),(R Z191 u66 66)⟩,Z826,(R u34 Z1813 34),Z2958⟩,⟨Z384,(R u18 Z1095 18),Z2042,(R u128 Z3316 128)⟩,⟨Z557,(R Z1286 u81 81),Z2230,Z3661⟩,⟨Z706,(R Z1498 u125 125),Z2380,Z3918⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4108,(R u65 Z238 65),(R u65 Z238 65)⟩,Z949,(R (R Z1875 u33 33) u53 53),(R Z3016 u114 114)⟩,⟨(R u1 Z421 1),(R (R Z1155 u31 31) u55 55),Z2083,Z3395⟩,⟨Z607,(R u59 Z1345 59),Z2268,Z3756⟩,⟨(R (R Z748 u31 31) u47 47),Z1532,Z2594,Z3944⟩⟩,⟨⟨⟨Z310,(R (R Z4128 u53 53) u117 117),Z310,Z310⟩,(R u18 Z974 18),(R u98 Z1936 98),(R u59 Z3079 59)⟩,⟨Z486,Z1200,(R u34 Z2128 34),Z3488⟩,⟨Z633,Z1401,(R (R Z2328 u111 111) u125 125),Z3831⟩,⟨Z783,(R (R Z1631 u31 31) u64 64),(R Z2671 u50 50),Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3976 u53 53) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,Z788,(R u128 Z1651 128),Z2682⟩,⟨⟨Z320,(R (R Z4136 u53 53) u117 117),Z320,Z320⟩,(R u82 Z998 82),(R u98 Z1949 98),(R u128 Z3109 128)⟩,⟨Z504,Z1213,(R u98 Z2148 98),Z3500⟩,⟨Z648,Z1413,Z2333,Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4047,(R u65 Z129 65),(R u65 Z129 65)⟩,Z810,Z1789,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z345,Z4164,Z345,Z345⟩,Z1063,Z2016,(R Z3228 u125 125)⟩,⟨Z543,Z1264,Z2200,Z3617⟩,⟨Z668,(R (R Z1469 u31 31) u61 61),Z2367,Z3903⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4069,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z891 18),(R u98 Z1828 98),(R (R Z2964 u123 123) u125 125)⟩,⟨Z398,(R u82 Z1113 82),Z2047,Z3324⟩,⟨Z564,(R u82 Z1316 82),Z2242,Z3686⟩,⟨Z716,Z1503,(R (R Z2458 u47 47) u64 64),Z3928⟩⟩,⟨⟨⟨Z276,Z4113,Z276,Z276⟩,Z960,Z1893,(R u63 (R u59 Z3025 59) 63)⟩,⟨(R u65 Z440 65),(R (R Z1177 u95 95) u119 119),Z2096,Z3427⟩,⟨Z614,Z1369,(R (R Z2297 u47 47) u61 61),Z3763⟩,⟨(R Z772 u111 111),Z1538,Z2624,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4019,(R u1 Z91 1),(R u1 Z91 1)⟩,Z792,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2699 u114 114)⟩,⟨⟨Z330,Z4140,Z330,Z330⟩,(R u82 Z1008 82),(R (R Z1979 u47 47) u55 55),(R u128 Z3115 128)⟩,⟨Z512,Z1217,(R u98 Z2157 98),Z3540⟩,⟨Z653,Z1425,Z2343,Z3868⟩⟩,⟨⟨⟨Z172,Z4053,Z172,Z172⟩,Z814,(R Z1794 u97 97),(R u128 Z2905 128)⟩,⟨Z349,(R u18 Z1077 18),Z2025,(R u128 (R u127 Z3294 127) 128)⟩,⟨Z547,Z1271,(R (R Z2219 u111 111) u123 123),Z3632⟩,⟨Z694,Z1479,Z2371,Z3909⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4075,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z907 82),(R u98 Z1838 98),Z2978⟩,⟨Z402,(R u82 Z1121 82),Z2059,Z3335⟩,⟨Z581,(R u82 Z1325 82),Z2254,Z3716⟩,⟨Z720,Z1513,(R u128 Z2475 128),Z3934⟩⟩,⟨⟨⟨Z287,(R (R Z4119 u53 53) u117 117),Z287,Z287⟩,(R Z964 u81 81),(R (R Z1904 u97 97) u117 117),(R u63 (R u59 Z3035 59) 63)⟩,⟨(R u65 Z447 65),Z1182,Z2109,Z3458⟩,⟨Z618,(R (R Z1389 u95 95) u123 123),Z2309,Z3800⟩,⟨(R (R Z776 u95 95) u111 111),Z1551,(R (R Z2642 u119 119) u123 123),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4035,(R u65 Z115 65),(R u65 Z115 65)⟩,Z796,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2778 u50 50) u53 53)⟩,⟨⟨Z334,Z4156,Z334,Z334⟩,(R u82 Z1012 82),Z1985,Z3177⟩,⟨Z519,Z1227,(R u98 Z2163 98),Z3591⟩,⟨Z658,Z1429,Z2357,Z3878⟩⟩,⟨⟨⟨Z186,Z4059,Z186,Z186⟩,Z818,(R u34 Z1801 34),Z2946⟩,⟨Z353,(R u18 Z1089 18),Z2039,(R u128 (R u127 Z3298 127) 128)⟩,⟨Z554,Z1280,Z2224,Z3641⟩,⟨Z701,(R (R Z1495 u95 95) u125 125),Z2377,Z3915⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4103,(R u65 Z232 65),(R u65 Z232 65)⟩,Z935,Z1852,Z2995⟩,⟨(R u1 Z408 1),(R (R Z1151 u31 31) u55 55),Z2063,Z3351⟩,⟨Z596,(R u82 Z1332 82),Z2258,Z3739⟩,⟨Z724,Z1527,(R Z2483 u111 111),Z3938⟩⟩,⟨⟨⟨Z300,Z4123,Z300,Z300⟩,Z970,(R u34 Z1918 34),Z3071⟩,⟨Z455,Z1191,(R Z2116 u97 97),Z3464⟩,⟨Z630,(R (R Z1393 u95 95) u123 123),(R Z2324 u111 111),Z3826⟩,⟨Z780,(R (R Z1628 u31 31) u64 64),Z2647,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4041,(R u65 Z125 65),(R u65 Z125 65)⟩,Z806,Z1778,(R (R Z2804 u114 114) u117 117)⟩,⟨⟨Z341,(R (R Z4160 u53 53) u117 117),Z341,Z341⟩,(R (R Z1048 u17 17) u53 53),(R (R Z2009 u111 111) u119 119),(R u128 Z3215 128)⟩,⟨Z536,Z1234,(R u59 Z2180 59),Z3604⟩,⟨Z664,Z1441,Z2362,Z3897⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4063,(R Z193 u66 66),(R Z193 u66 66)⟩,Z827,(R u34 Z1814 34),(R (R Z2959 u123 123) u125 125)⟩,⟨Z386,(R u82 Z1103 82),Z2043,Z3317⟩,⟨Z558,Z1288,Z2233,Z3663⟩,⟨Z707,(R (R Z1499 u95 95) u125 125),Z2381,Z3919⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4109 u53 53) u117 117),(R u65 Z239 65),(R u65 Z239 65)⟩,Z950,(R (R Z1877 u33 33) u53 53),(R Z3017 u114 114)⟩,⟨(R u1 Z426 1),Z1156,(R Z2088 u33 33),Z3397⟩,⟨Z610,(R u59 Z1350 59),Z2269,Z3758⟩,⟨(R (R Z749 u31 31) u47 47),Z1533,(R u59 Z2602 59),Z3945⟩⟩,⟨⟨⟨Z314,Z4129,Z314,Z314⟩,(R u18 Z981 18),(R u98 Z1938 98),(R u59 Z3080 59)⟩,⟨Z488,Z1202,(R u34 Z2131 34),Z3493⟩,⟨Z634,Z1404,Z2329,Z3832⟩,⟨Z784,(R u128 Z1645 128),Z2678,Z3970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3977,(R u65 Z28 65),(R u65 Z28 65)⟩,Z789,(R u128 Z1652 128),Z2683⟩,⟨⟨Z323,Z4137,Z323,Z323⟩,(R u82 Z999 82),Z1955,(R u128 Z3110 128)⟩,⟨(R Z509 u66 66),Z1214,(R u98 Z2151 98),Z3517⟩,⟨Z650,Z1421,Z2339,Z3857⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4048,(R u65 Z130 65),(R u65 Z130 65)⟩,Z811,Z1790,(R u128 Z2902 128)⟩,⟨⟨Z346,Z4165,Z346,Z346⟩,(R (R Z1071 u81 81) u117 117),Z2019,(R u128 (R u127 Z3291 127) 128)⟩,⟨Z544,Z1265,Z2205,Z3618⟩,⟨Z669,(R (R Z1470 u31 31) u61 61),Z2368,Z3906⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4070,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z894 18),(R u98 Z1829 98),Z2965⟩,⟨Z399,(R u82 Z1115 82),Z2052,Z3325⟩,⟨Z565,(R u82 Z1319 82),Z2250,Z3688⟩,⟨Z717,Z1504,(R (R Z2459 u47 47) u64 64),Z3929⟩⟩,⟨⟨⟨Z277,Z4114,Z277,Z277⟩,Z961,(R (R Z1899 u97 97) u117 117),(R u63 (R u59 Z3029 59) 63)⟩,⟨(R u65 Z441 65),(R (R Z1179 u95 95) u119 119),Z2102,Z3451⟩,⟨Z615,Z1370,(R (R Z2299 u47 47) u61 61),Z3764⟩,⟨(R (R Z773 u95 95) u111 111),Z1540,Z2630,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z4029 u53 53) u117 117),(R u1 Z99 1),(R u1 Z99 1)⟩,Z793,(R u98 Z1735 98),Z2767⟩,⟨⟨Z331,(R (R Z4153 u53 53) u117 117),Z331,Z331⟩,(R u82 Z1009 82),(R (R Z1982 u47 47) u55 55),(R u128 Z3116 128)⟩,⟨Z513,Z1218,(R u98 Z2158 98),Z3542⟩,⟨Z654,Z1426,Z2345,Z3873⟩⟩,⟨⟨⟨Z176,Z4054,Z176,Z176⟩,Z815,(R Z1795 u97 97),(R Z2908 u119 119)⟩,⟨Z350,(R u18 Z1081 18),Z2026,(R u128 (R u127 Z3295 127) 128)⟩,⟨Z548,Z1273,(R (R Z2221 u111 111) u123 123),Z3633⟩,⟨Z695,Z1481,Z2374,Z3912⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4076,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z910 82),(R u98 Z1839 98),(R Z2989 u50 50)⟩,⟨Z403,Z1126,Z2060,Z3337⟩,⟨Z592,(R u82 Z1328 82),Z2255,Z3724⟩,⟨Z721,Z1515,(R u128 Z2477 128),(R (R Z3935 u53 53) u117 117)⟩⟩,⟨⟨⟨Z288,Z4120,Z288,Z288⟩,(R Z966 u81 81),(R u34 Z1911 34),(R u63 (R u59 Z3036 59) 63)⟩,⟨(R u65 Z449 65),Z1184,(R Z2112 u97 97),Z3460⟩,⟨Z621,(R (R Z1390 u95 95) u123 123),Z2311,Z3813⟩,⟨Z777,Z1552,(R Z2644 u123 123),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4038,(R u65 Z116 65),(R u65 Z116 65)⟩,Z797,Z1746,(R (R Z2800 u114 114) u117 117)⟩,⟨⟨Z335,Z4157,Z335,Z335⟩,Z1021,(R (R Z2005 u111 111) u119 119),Z3197⟩,⟨Z524,Z1230,Z2170,Z3594⟩,⟨Z659,Z1430,Z2358,Z3881⟩⟩,⟨⟨⟨(R Z189 u66 66),(R (R Z4060 u53 53) u117 117),(R Z189 u66 66),(R Z189 u66 66)⟩,Z820,(R u34 Z1802 34),Z2947⟩,⟨Z377,(R u18 Z1093 18),Z2040,(R u128 (R u127 Z3299 127) 128)⟩,⟨Z555,(R Z1282 u81 81),Z2228,Z3644⟩,⟨Z704,(R (R Z1496 u95 95) u125 125),Z2378,Z3916⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4104,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z941 u17 17),Z1854,Z2997⟩,⟨(R u1 Z415 1),(R (R Z1153 u31 31) u55 55),Z2064,Z3372⟩,⟨Z598,Z1337,Z2259,Z3741⟩,⟨Z735,Z1528,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3939⟩⟩,⟨⟨⟨Z308,Z4124,Z308,Z308⟩,(R u18 Z972 18),(R u34 Z1922 34),(R u59 Z3074 59)⟩,⟨Z462,Z1192,Z2117,Z3465⟩,⟨Z631,Z1394,(R (R Z2325 u111 111) u125 125),Z3829⟩,⟨Z781,(R (R Z1629 u31 31) u64 64),Z2652,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4044,(R u65 Z126 65),(R u65 Z126 65)⟩,Z807,Z1780,Z2859⟩,⟨⟨Z342,(R (R Z4161 u53 53) u117 117),Z342,Z342⟩,Z1051,(R (R Z2010 u111 111) u119 119),(R u128 Z3216 128)⟩,⟨Z539,Z1235,(R u59 Z2186 59),Z3613⟩,⟨Z665,Z1446,Z2363,Z3900⟩⟩,⟨⟨⟨Z194,Z4064,Z194,Z194⟩,Z828,(R u34 Z1815 34),(R (R Z2960 u123 123) u125 125)⟩,⟨Z387,(R u82 Z1107 82),Z2044,Z3318⟩,⟨Z559,(R u18 Z1299 18),Z2236,Z3670⟩,⟨Z709,Z1500,Z2435,Z3923⟩⟩,⟨⟨⟨Z244,Z4110,Z244,Z244⟩,Z951,Z1880,(R u63 (R u59 Z3019 59) 63)⟩,⟨Z429,Z1161,Z2091,Z3399⟩,⟨Z611,(R u59 Z1351 59),Z2275,Z3759⟩,⟨(R (R Z750 u31 31) u47 47),Z1534,(R u59 Z2603 59),Z3946⟩⟩,⟨⟨⟨Z315,Z4131,Z315,Z315⟩,(R u18 Z985 18),(R u98 Z1942 98),(R u59 Z3081 59)⟩,⟨Z497,Z1210,(R u34 Z2132 34),Z3495⟩,⟨Z645,Z1406,Z2330,Z3848⟩,⟨Z785,(R u128 Z1647 128),Z2679,Z3971⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
