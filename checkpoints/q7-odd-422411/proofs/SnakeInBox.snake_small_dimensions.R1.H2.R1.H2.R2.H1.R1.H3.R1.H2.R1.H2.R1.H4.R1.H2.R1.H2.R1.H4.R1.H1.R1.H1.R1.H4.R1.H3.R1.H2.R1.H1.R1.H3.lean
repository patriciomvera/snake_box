import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3416479) (lf 155655) (lf 155655)) (lf 53328528777241) (lf 696393) (lf 123709555343520)) (node (node (lf 43432789811215) (lf 117659958689846) (lf 43432789811215) (lf 43432789811215)) (lf 8560118009301034123400) (lf 15906513101) (lf 134706483716307)) (node (lf 17044108140563) (lf 133602945179827) (lf 981902380739747986) (lf 3195139)) (node (lf 102814874558603) (lf 136901614280857) (lf 136904298930377) (lf 3178821))) (node (node (node (lf 11208302727) (lf 138548129792016) (lf 11208302727) (lf 11208302727)) (lf 123705863938193) (lf 118210990497927) (lf 127558852591782)) (node (node (lf 113810124955783) (lf 133053390143546) (lf 113810124955783) (lf 113810124955783)) (lf 15906218155) (lf 113813011087502) (lf 136905641320629)) (node (lf 118207768879239) (lf 7852236853) (lf 14295916693) (lf 3293461)) (node (lf 33537051025429) (lf 12685107355) (lf 121510733439131) (lf 3211601))) (node (node (node (lf 110512261177481) (lf 100066027552796) (lf 110512261177481) (lf 110512261177481)) (lf 56628540153895) (lf 5973286921) (lf 132506789159081)) (node (node (lf 7674638247921714299016) (lf 131955220676686) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1450033) (lf 123709085573321) (lf 136905641238745)) (node (lf 88520954929301) (lf 30239992635415) (lf 119311441748119) (lf 3260709)) (node (lf 8117288054694580748428) (lf 139100906021037) (lf 68725987057693) (lf 3514795))) (node (node (node (lf 13624369291) (lf 123155906297886) (lf 13624369291) (lf 13624369291)) (lf 3825541159) (lf 120410416455883) (lf 1657386792527921232)) (node (node (lf 14161191059) (lf 1835104) (lf 14161191059) (lf 14161191059)) (lf 106114751766673) (lf 8855446076609906966672) (lf 8389566525)) (node (lf 7969822190145161576584) (lf 35737953558569) (lf 66526426882073) (lf 3326259)) (node (lf 10671579279) (lf 1532063) (lf 139103053717661) (lf 3506545)))) (node (node (node (node (lf 1204363) (lf 86871082516496) (lf 1204363) (lf 1204363)) (lf 35736342700049) (lf 1745097) (lf 1982691)) (node (node (lf 25840603750407) (lf 1490998) (lf 25840603750407) (lf 25840603750407)) (lf 102815948431499) (lf 1695823) (lf 134156727894226)) (node (lf 30238650327059) (lf 133603213598867) (lf 5973385299) (lf 3285391)) (node (lf 120407194820747) (lf 136901614182553) (lf 9150593986187843240136) (lf 3293509))) (node (node (node (lf 13355835527) (lf 102264782405656) (lf 13355835527) (lf 13355835527)) (lf 123708011454617) (lf 127008023044231) (lf 66527500754985)) (node (node (lf 7600842271574581174406) (lf 117660629778496) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 12684992653) (lf 62128917192783) (lf 139104933028021)) (node (lf 118208171532423) (lf 12685058227) (lf 16443482325) (lf 3522841)) (node (lf 85837127663781805736280076) (lf 1548349) (lf 990912328639266970) (lf 3359063))) (node (node (node (lf 1138699) (lf 119857237147676) (lf 1138699) (lf 1138699)) (lf 127005338443943) (lf 15638012103) (lf 1080992019110232232)) (node (node (lf 1204243) (lf 126458199326806) (lf 1204243) (lf 1204243)) (lf 62126769446959) (lf 123709085573265) (lf 136905573990584)) (node (lf 101715631349911) (lf 1396146124410372118) (lf 972895731106496662) (lf 3309863)) (node (lf 8117414157133615890572) (lf 106115557073053) (lf 139103322218715) (lf 3359079))) (node (node (node (lf 42333143965709) (lf 133051511095326) (lf 42333143965709) (lf 42333143965709)) (lf 7046897705) (lf 119860593524939) (lf 132507057856721)) (node (node (lf 12013756563) (lf 1884262) (lf 12013756563) (lf 12013756563)) (lf 132504104607913) (lf 47834460741651) (lf 139104664527069)) (node (lf 17044376608779) (lf 66524279136281) (lf 123709622509781) (lf 3473719)) (node (lf 18144022470681) (lf 1581121) (lf 9298154428528259072156) (lf 3309941)))) (node (node (node (node (lf 2617319431) (lf 105562780467216) (lf 2617319431) (lf 2617319431)) (lf 88521357631641) (lf 47834058006599) (lf 1612345848116068390)) (node (node (lf 113809185431691) (lf 105565599039546) (lf 113809185431691) (lf 113809185431691)) (lf 1417261) (lf 1504246261309030414) (lf 133605831098546)) (node (lf 47830836371463) (lf 1089973376620322962) (lf 7852466261) (lf 3449251)) (node (lf 6862900449933387776138) (lf 1531963) (lf 9150593986187843141784) (lf 3293511))) (node (node (node (lf 7305658333200028598407) (lf 119856968712216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 434221) (lf 1646665) (lf 136905372803303)) (node (node (lf 97316511015049) (lf 1572928) (lf 97316511015049) (lf 97316511015049)) (lf 1433647) (lf 53331750395921) (lf 1135041812513849524)) (node (lf 7895918115861830975622) (lf 12416622741) (lf 1761367) (lf 3408159)) (node (lf 103914654638229) (lf 68723839311925) (lf 1810525) (lf 3539287))) (node (node (node (lf 2885902347) (lf 131951865233436) (lf 2885902347) (lf 2885902347)) (lf 100617059360903) (lf 14027399305) (lf 139104396091597)) (node (node (lf 3422740499) (lf 123159932829786) (lf 3422740499) (lf 3422740499)) (lf 35737416572945) (lf 132505178579089) (lf 1024091)) (node (lf 101715094446217) (lf 12282388647) (lf 118211594469526) (lf 3440943)) (node (lf 1288047087694594062) (lf 139100905906333) (lf 139103053766861) (lf 3211625))) (node (node (node (lf 95118293082253) (lf 105564793733166) (lf 95118293082253) (lf 95118293082253)) (lf 11342766217) (lf 6241787981) (lf 132506990739632)) (node (node (lf 46731190542357) (lf 138553901154406) (lf 46731190542357) (lf 46731190542357)) (lf 8855301943827497320616) (lf 120410953392339) (lf 139104597410012)) (node (lf 50029859659795) (lf 101717107974297) (lf 136904298930391) (lf 3350935)) (node (lf 18144022437905) (lf 1441187618913452064) (lf 1585320401323098192) (lf 3424633)))) (node (node (node (node (lf 2617434119) (lf 126453501706256) (lf 2617434119) (lf 2617434119)) (lf 88521223381137) (lf 118211393167559) (lf 127008828350631)) (node (node (lf 113810124972175) (lf 123157785346106) (lf 113810124972175) (lf 113810124972175)) (lf 3288702989) (lf 114363102478534) (lf 66528305913909)) (node (lf 118207768879251) (lf 7852171315) (lf 7852433429) (lf 3293449)) (node (lf 8043618171440365453450) (lf 3959840811) (lf 6241869851) (lf 3359055))) (node (node (node (lf 92919001325703) (lf 131951596797976) (lf 92919001325703) (lf 92919001325703)) (lf 1482925) (lf 5973352521) (lf 136904835915945)) (node (node (lf 114910844559497) (lf 119860592590926) (lf 114910844559497) (lf 114910844559497)) (lf 1360113478899384334) (lf 101553901283135817486237712) (lf 1693419988130267224)) (node (lf 7896026205551422750854) (lf 16443154581) (lf 1540279456911474710) (lf 3522847)) (node (lf 121506572181645) (lf 95509714816837451367415836) (lf 53332555816989) (lf 3375457))) (node (node (node (lf 13624254603) (lf 102265185058846) (lf 13624254603) (lf 13624254603)) (lf 1035927981531660455) (lf 8560262142083443769480) (lf 131957301805228)) (node (node (lf 5570453523) (lf 133055537627226) (lf 5570453523) (lf 5570453523)) (lf 106114751783085) (lf 132506252353681) (lf 745531)) (node (lf 6789122479188201341064) (lf 828762948696850582) (lf 53332287348809) (lf 3244337)) (node (lf 88521357582479) (lf 1581231) (lf 123709890928797) (lf 3375473))) (node (node (node (lf 918828892453707914) (lf 131953073193006) (lf 918828892453707914) (lf 918828892453707914)) (lf 15637815465) (lf 14832738507) (lf 1990771)) (node (node (lf 117108525703317) (lf 2064508) (lf 117108525703317) (lf 117108525703317)) (lf 1466419) (lf 133605361377491) (lf 1139544861982818492)) (node (lf 85232590957988797898440714) (lf 136901614297257) (lf 136903762043033) (lf 3473729)) (node (lf 53328528793617) (lf 12953559217) (lf 123709823844560) (lf 3539321))))) (node (node (node (node (node (lf 141838208024582) (lf 3383707) (lf 141838208024582) (lf 141838208024582)) (lf 35736342732817) (lf 696397) (lf 1859683)) (node (node (lf 43433863553039) (lf 119858981978166) (lf 43433863553039) (lf 43433863553039)) (lf 1400875) (lf 15906611405) (lf 134706483716275)) (node (lf 30238650343447) (lf 133603213615283) (lf 1089988771796639890) (lf 3219847)) (node (lf 120407060603019) (lf 106115288604825) (lf 123709622395033) (lf 3195205))) (node (node (node (lf 13355786375) (lf 85772107743256) (lf 13355786375) (lf 13355786375)) (lf 123708011454621) (lf 127008023109831) (lf 127008761233574)) (node (node (lf 113811198697607) (lf 136351925076026) (lf 113811198697607) (lf 113811198697607)) (lf 12685025453) (lf 1712209) (lf 139104664576213)) (node (lf 118209782161559) (lf 7852171285) (lf 14832836821) (lf 3375385)) (node (lf 51129237069845) (lf 103916399648923) (lf 121510733373595) (lf 3162451))) (node (node (node (lf 110512261243017) (lf 102265050841116) (lf 110512261243017) (lf 110512261243017)) (lf 56628540203047) (lf 7047028745) (lf 136904835670185)) (node (node (lf 7674638256168252850316) (lf 136353267253326) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416622125) (lf 132505178595529) (lf 136905641238713)) (node (lf 84122774184073) (lf 1396146674501828646) (lf 119311441649815) (lf 3309861)) (node (lf 8117414157133615939732) (lf 139100906021021) (lf 105181121517887267174711324) (lf 3539297))) (node (node (node (lf 13624500363) (lf 126454441230366) (lf 13624500363) (lf 13624500363)) (lf 2751782921) (lf 113813212455051) (lf 1657386792527921200)) (node (node (lf 10403111059) (lf 131956428636256) (lf 10403111059) (lf 10403111059)) (lf 132504104607917) (lf 8855446076609906933904) (lf 8389501021)) (node (lf 7969822190145161560200) (lf 35737953558553) (lf 66526963769429) (lf 3424565)) (node (lf 10671546511) (lf 1499311) (lf 139103053652125) (lf 3539313)))) (node (node (node (node (lf 9799024774) (lf 95667175669776) (lf 9799024774) (lf 9799024774)) (lf 53328528744465) (lf 1745101) (lf 1892455)) (node (node (lf 43432789794823) (lf 131953610063926) (lf 43432789794823) (lf 43432789794823)) (lf 102266259734699) (lf 44535523106831) (lf 134156727894194)) (node (lf 47830836371475) (lf 837769598330101906) (lf 6241820755) (lf 3293443)) (node (lf 120409073901723) (lf 7084382990303170461848) (lf 8265118743802991411352) (lf 3342661))) (node (node (node (lf 11208417415) (lf 105563317338136) (lf 11208417415) (lf 11208417415)) (lf 7084274890716363292816) (lf 963883583378350214) (lf 66528037642313)) (node (node (lf 82209907429036952849072140) (lf 119859653066816) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 15906349229) (lf 53331750412305) (lf 1135043461982863572)) (node (lf 118209782210711) (lf 12148170901) (lf 14832803989) (lf 3244315)) (node (lf 103914654638235) (lf 35738222026781) (lf 120960977617050) (lf 3424599))) (node (node (node (lf 1812062219) (lf 123155772080156) (lf 1812062219) (lf 1812062219)) (lf 100616656707719) (lf 13490512009) (lf 1117020816129196200)) (node (node (lf 1812111379) (lf 1753174) (lf 1812111379) (lf 1812111379)) (lf 62125695688721) (lf 132505178595473) (lf 136904768684216)) (node (lf 119307817394327) (lf 12416639155) (lf 118761685926038) (lf 3326247)) (node (lf 1302559) (lf 139101174472877) (lf 123709890977949) (lf 3424615))) (node (node (node (lf 86321394720907) (lf 136350046027806) (lf 86321394720907) (lf 86321394720907)) (lf 7046766601) (lf 113263389532298) (lf 132507057856689)) (node (node (lf 14161240211) (lf 131956831289446) (lf 14161240211) (lf 14161240211)) (lf 132503030800529) (lf 50033618214931) (lf 139104664527037)) (node (lf 32437673631771) (lf 66524816023605) (lf 136903762043093) (lf 3506487)) (node (lf 18144022470673) (lf 35738222010417) (lf 9298167940976408625308) (lf 3342709)))) (node (node (node (node (lf 1543626759) (lf 113259361976336) (lf 1543626759) (lf 1543626759)) (lf 88521357598865) (lf 56630687948871) (lf 1612345298024710182)) (node (node (lf 87420906365063) (lf 113262180548666) (lf 87420906365063) (lf 87420906365063)) (lf 4094009387) (lf 1504245711217672206) (lf 2007157)) (node (lf 47832447049751) (lf 1482805) (lf 5973385237) (lf 3482023)) (node (lf 8043492070650799079562) (lf 4094124083) (lf 9150593986187708924056) (lf 3342663))) (node (node (node (lf 9740205152083657170950) (lf 123155503644696) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 160532187676712) (lf 5436416071) (lf 132506789404873)) (node (node (lf 97317584773263) (lf 131954281152576) (lf 97317584773263) (lf 97317584773263)) (lf 26941189316623) (lf 62128917192777) (lf 1135043461982617780)) (node (lf 7896026205551489900690) (lf 16443187381) (lf 48934106488855) (lf 3440927)) (node (lf 121506840682645) (lf 35738221912093) (lf 53332555817045) (lf 3539291))) (node (node (node (lf 9597722763) (lf 136349911810076) (lf 9597722763) (lf 9597722763)) (lf 127005875364007) (lf 15638143177) (lf 139104396091565)) (node (node (lf 5570224147) (lf 126458467762266) (lf 5570224147) (lf 5570224147)) (lf 62126769446953) (lf 132506252353737) (lf 1024059)) (node (lf 119307280490633) (lf 12282388631) (lf 1777753) (lf 3457327)) (node (lf 1288047087694561294) (lf 7084401006900703232156) (lf 121510733389981) (lf 3309929))) (node (node (node (lf 112710479126669) (lf 119858445107246) (lf 112710479126669) (lf 112710479126669)) (lf 15637749927) (lf 5436448781) (lf 132506990543024)) (node (node (lf 10182981059645553156114) (lf 1966192) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 8855234388183685070992) (lf 133605092925651) (lf 139104597409980)) (node (lf 32437673615371) (lf 136901614297269) (lf 123709622509721) (lf 3375425)) (node (lf 35736342749209) (lf 1441187618913386528) (lf 1585320401323098144) (lf 3449251)))) (node (node (node (node (lf 4764917767) (lf 1179664) (lf 4764917767) (lf 4764917767)) (lf 106113677893785) (lf 127007486189767) (lf 127558852821190)) (node (node (lf 113811198713999) (lf 126456320278586) (lf 113811198713999) (lf 113811198713999)) (lf 7315234829) (lf 936862535504150670) (lf 13724936101522781667380)) (node (lf 87421443301511) (lf 4094107701) (lf 14564368595) (lf 3326217)) (node (lf 8043618172539877081226) (lf 3959840795) (lf 6107586587) (lf 3440975))) (node (node (node (lf 110511187370119) (lf 136349643374616) (lf 110511187370119) (lf 110511187370119)) (lf 12081004712) (lf 7047094345) (lf 128108608430249)) (node (node (lf 114910844690577) (lf 123159127523406) (lf 114910844690577) (lf 114910844690577)) (lf 1360112928808026126) (lf 123709085573325) (lf 1693419988130267192)) (node (lf 1253401) (lf 9002857885867424759956) (lf 1540279456911376406) (lf 3178789)) (node (lf 121508719730837) (lf 106115557187741) (lf 51133398229021) (lf 3440993))) (node (node (node (lf 10403045515) (lf 105563719991326) (lf 10403045515) (lf 10403045515)) (lf 1035923583082487942) (lf 1663051) (lf 138554371571884)) (node (node (lf 10134659219) (lf 136354072559706) (lf 10134659219) (lf 10134659219)) (lf 132503030849709) (lf 8855446076609906966728) (lf 1702428836518117434)) (node (lf 7969714099905612644488) (lf 1515577) (lf 66526963769431) (lf 3162419)) (node (lf 10805829783) (lf 1581215) (lf 139103322218701) (lf 3441009))) (node (node (node (lf 1171471) (lf 102266795671606) (lf 1171471) (lf 1171471)) (lf 12416524425) (lf 15906480331) (lf 7852679251)) (node (node (lf 954862087250813074) (lf 136355548954736) (lf 954862087250813074) (lf 954862087250813074)) (lf 63225878470707) (lf 120410953375891) (lf 1139544861982818492)) (node (lf 120407194837147) (lf 136901614297241) (lf 136904298930389) (lf 3506497)) (node (lf 53330676293663) (lf 12953526449) (lf 1013430876934635680) (lf 3187075))))) (node (node (node (node (node (lf 1138823) (lf 83572547584016) (lf 1138823) (lf 1138823)) (lf 53328528777233) (lf 178126521466952) (lf 23757471843)) (node (node (lf 25840603750411) (lf 123157516910646) (lf 25840603750411) (lf 25840603750411)) (lf 32438747504683) (lf 14832738445) (lf 134706483585203)) (node (lf 47830836387863) (lf 133603213631667) (lf 1089990970819895442) (lf 3227907)) (node (lf 120409073885339) (lf 136902151184553) (lf 136904298930329) (lf 3227973))) (node (node (node (lf 10134610055) (lf 86871619387416) (lf 10134610055) (lf 10134610055)) (lf 106113677861009) (lf 118211393151111) (lf 1908841)) (node (node (lf 6420178585566483398790) (lf 138550948364346) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 11879686285) (lf 53331750412365) (lf 139104664576181)) (node (lf 118208171532435) (lf 93091568025198314593337364) (lf 16443449557) (lf 3424537)) (node (lf 51131384569877) (lf 12550824091) (lf 120410684874907) (lf 3277139))) (node (node (node (lf 900812294115631238) (lf 105563585773596) (lf 900812294115631238) (lf 900812294115631238)) (lf 10846928735012546469894) (lf 14027399367) (lf 1117024664621465800)) (node (node (lf 7674638256168252850312) (lf 138552290541646) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416622121) (lf 114912858284177) (lf 136905574121688)) (node (lf 101715094462613) (lf 1396146674501828630) (lf 118211661586583) (lf 3326245)) (node (lf 8117414157133615939724) (lf 106115557138589) (lf 123709890978005) (lf 3260771))) (node (node (node (lf 7453250302387237781643) (lf 1294366) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3825606697) (lf 120410282221707) (lf 1657386792527724592)) (node (node (lf 12013723795) (lf 136354475212896) (lf 12013723795) (lf 12013723795)) (lf 132503030833297) (lf 1728595) (lf 8389500989)) (node (lf 1269787) (lf 66524816023607) (lf 66526963769417) (lf 3359031)) (node (lf 720663361889681550) (lf 1499295) (lf 9298167940976811344076) (lf 3178869)))) (node (node (node (node (lf 1105927) (lf 100065222246416) (lf 1105927) (lf 1105927)) (lf 53330676293657) (lf 14228750536) (lf 57731273252903)) (node (node (lf 43433863667727) (lf 136351656640566) (lf 43433863667727) (lf 43433863667727)) (lf 95669055742090) (lf 1504246261309063238) (lf 134156727763122)) (node (lf 47832446984211) (lf 1089971177462849682) (lf 7852433491) (lf 3326211)) (node (lf 120409073868947) (lf 9150449853405433594024) (lf 9150593986187843240088) (lf 3162439))) (node (node (node (lf 13355901063) (lf 113259898847256) (lf 13355901063) (lf 13355901063)) (lf 8265006124671624773784) (lf 1035941177416278150) (lf 13282160193960348811304)) (node (node (lf 82209907429036952849072136) (lf 123158187999296) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 15906218125) (lf 62127843434513) (lf 1135043461982863540)) (node (lf 118209782145159) (lf 16443154611) (lf 16443416725) (lf 3391773)) (node (lf 86322065875085) (lf 68723839311931) (lf 120960977551514) (lf 3473751))) (node (node (node (lf 2885804043) (lf 126454307012636) (lf 2885804043) (lf 2885804043)) (lf 127005875314855) (lf 14564335817) (lf 1117024664621220008)) (node (node (lf 3422724115) (lf 131955757547606) (lf 3422724115) (lf 3422724115)) (lf 35737416605713) (lf 132506252353741) (lf 1121530463204868280)) (node (lf 101715094462601) (lf 101717107957911) (lf 972895731106496662) (lf 3162411)) (node (lf 17044242358287) (lf 139101174472861) (lf 139103053766869) (lf 3457383))) (node (node (node (lf 95118293049483) (lf 138549069316126) (lf 95118293049483) (lf 95118293049483)) (lf 11879653543) (lf 119860459298954) (lf 132507057660081)) (node (node (lf 14161436819) (lf 133056342933606) (lf 14161436819) (lf 14161436819)) (lf 132504104607889) (lf 63227757748243) (lf 139104664395965)) (node (lf 50029859676187) (lf 66524816023593) (lf 119311441764505) (lf 3522871)) (node (lf 35736342749213) (lf 35737953509409) (lf 1843297) (lf 3252619)))) (node (node (node (node (lf 2617368583) (lf 119856431841296) (lf 2617368583) (lf 2617368583)) (lf 123705863954585) (lf 47834057990151) (lf 128108608643271)) (node (node (lf 96216999387271) (lf 117660227125306) (lf 96216999387271) (lf 96216999387271)) (lf 3020251149) (lf 114912858300559) (lf 66528306159701)) (node (lf 47832446984199) (lf 3825639475) (lf 7852499029) (lf 3514795)) (node (lf 8043618172539944263826) (lf 4094124075) (lf 1794139) (lf 3162443))) (node (node (node (lf 84122371432583) (lf 126454038577176) (lf 84122371432583) (lf 84122371432583)) (lf 1417385) (lf 7047028807) (lf 132506789404841)) (node (node (lf 97316510998665) (lf 136352327729216) (lf 97316510998665) (lf 97316510998665)) (lf 1360113478899417126) (lf 53331750363153) (lf 2039929)) (node (lf 7896026202252887867526) (lf 12685058197) (lf 1540279456911474758) (lf 3473695)) (node (lf 121508719763613) (lf 68723839311917) (lf 53332555817037) (lf 3244381))) (node (node (node (lf 10403029131) (lf 138548935098396) (lf 10403029131) (lf 10403029131)) (lf 127005875298439) (lf 14564270217) (lf 132507057627309)) (node (node (lf 3422773267) (lf 1785946) (lf 3422773267) (lf 3422773267)) (lf 62126769446929) (lf 123709085524113) (lf 942171)) (node (lf 119309428007061) (lf 100617327796375) (lf 53332287348821) (lf 3506479)) (node (lf 1288046537603203086) (lf 1581243) (lf 139103053766813) (lf 3342697))) (node (node (node (lf 918820095555379338) (lf 123156980039726) (lf 918820095555379338) (lf 918820095555379338)) (lf 12416589993) (lf 7315628109) (lf 132506722107568)) (node (node (lf 86321931657363) (lf 1982578) (lf 86321931657363) (lf 86321931657363)) (lf 8855301943827497320592) (lf 133605361361107) (lf 139104597278908)) (node (lf 50029859659787) (lf 106115288719513) (lf 136903762043081) (lf 3408193)) (node (lf 53328528793625) (lf 1441187618644951072) (lf 1585320401323032608) (lf 3473785)))) (node (node (node (node (lf 9597689991) (lf 131951059927056) (lf 9597689991) (lf 9597689991)) (lf 123705863938201) (lf 113812943986823) (lf 127558852821158)) (node (node (lf 113810124955787) (lf 1523770) (lf 113810124955787) (lf 113810124955787)) (lf 11879686315) (lf 114363102478478) (lf 139104933028083)) (node (lf 118208171548823) (lf 3825639445) (lf 14832804051) (lf 3457297)) (node (lf 1286173) (lf 3959775259) (lf 12765561280206010400794) (lf 3457359))) (node (node (node (lf 92919001391241) (lf 138548666662936) (lf 92919001391241) (lf 92919001391241)) (lf 1368103) (lf 5436416009) (lf 136905372803273)) (node (node (lf 6493974569610265067656) (lf 126457662455886) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879702695) (lf 132505178595533) (lf 1693419988130136120)) (node (lf 84628054252200188107210772) (lf 1499191) (lf 1540278906820018198) (lf 3195173)) (node (lf 121508719730829) (lf 139101174472891) (lf 53332555767837) (lf 3473761))) (node (node (node (lf 11476787339) (lf 113260301500446) (lf 11476787339) (lf 11476787339)) (lf 1384489) (lf 50033081294923) (lf 1974385)) (node (node (lf 10403094675) (lf 138553095848026) (lf 10403094675) (lf 10403094675)) (lf 106114751783081) (lf 8265082710607389065360) (lf 2072701)) (node (lf 7969822190145161576596) (lf 35737953558581) (lf 53332287348761) (lf 3277107)) (node (lf 87421577519247) (lf 1532087) (lf 123709890863261) (lf 3457393))) (node (node (node (lf 17043571204103) (lf 105565330604086) (lf 17043571204103) (lf 17043571204103)) (lf 15637881001) (lf 13758980237) (lf 7852679219)) (node (node (lf 954862087519248530) (lf 138554572243056) (lf 954862087519248530) (lf 954862087519248530)) (lf 63225610002451) (lf 133605092909203) (lf 3162371)) (node (lf 102814874558611) (lf 106115288703129) (lf 123709622493337) (lf 3522881)) (node (lf 18143888220177) (lf 106115557171361) (lf 123709823844512) (lf 3219847))))) (node (node (node (node (node (lf 1204359) (lf 85771570872336) (lf 1204359) (lf 1204359)) (lf 53330676293661) (lf 1679561) (lf 1884387)) (node (node (lf 43432789794827) (lf 126456051843126) (lf 43432789794827) (lf 43432789794827)) (lf 1342104577746755594) (lf 15906480269) (lf 133605898215603)) (node (lf 47832447000599) (lf 133602945163411) (lf 1744981) (lf 3260675)) (node (lf 120407194820755) (lf 136902151184537) (lf 136903761928345) (lf 3260741))) (node (node (node (lf 11208351879) (lf 100065759117336) (lf 11208351879) (lf 11208351879)) (lf 123705863905425) (lf 127007486173319) (lf 66528037642343)) (node (node (lf 7600842271574581174410) (lf 113262583201856) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 15906250925) (lf 53331750412361) (lf 139104933028053)) (node (lf 118209782145171) (lf 12416622771) (lf 14564368533) (lf 3490073)) (node (lf 85837127663781805736280084) (lf 846779546229620890) (lf 120960977617098) (lf 3342675))) (node (node (node (lf 900812294652502150) (lf 113260167282716) (lf 900812294652502150) (lf 900812294652502150)) (lf 10847144907794660253702) (lf 14564270279) (lf 1117024664621465768)) (node (node (lf 7674638256168252833928) (lf 123159664394326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622097) (lf 132506252353743) (lf 136905574121656)) (node (lf 119307280507029) (lf 1396146674501730326) (lf 118761685926086) (lf 3211559)) (node (lf 8117414155484147122316) (lf 139101174472885) (lf 123709890977997) (lf 3342691))) (node (node (node (lf 1155085) (lf 131951999451166) (lf 1155085) (lf 1155085)) (lf 7046832169) (lf 120410416439435) (lf 1657386792259289136)) (node (node (lf 14161207443) (lf 138553498501216) (lf 14161207443) (lf 14161207443)) (lf 106114751733905) (lf 63227757764691) (lf 8389369917)) (node (lf 17044376608787) (lf 66524279136297) (lf 66526963769369) (lf 3424567)) (node (lf 1318945) (lf 1433759) (lf 8265136760400524181660) (lf 3277173)))) (node (node (node (node (lf 1006706695) (lf 102264245534736) (lf 1006706695) (lf 1006706695)) (lf 53330676293649) (lf 1630279) (lf 1612345848116297766)) (node (node (lf 87420906365067) (lf 138550679928886) (lf 87420906365067) (lf 87420906365067)) (lf 102266259726474) (lf 1504246261309063182) (lf 1099011914909499570)) (node (lf 30238650327047) (lf 1089973376486105234) (lf 6241853525) (lf 3350935)) (node (lf 120409073868939) (lf 9150449853405299277976) (lf 9150562459341049888920) (lf 3211591))) (node (node (node (lf 13356032135) (lf 117657945423896) (lf 13356032135) (lf 13356032135)) (lf 8265006124671624773776) (lf 1035945575462789254) (lf 13282196222757367775272)) (node (node (lf 114908697059469) (lf 126456722931776) (lf 114908697059469) (lf 114908697059469)) (lf 8707709976289488486540) (lf 62128917192781) (lf 1117027414004367540)) (node (lf 6715326495144419672198) (lf 12685090997) (lf 9003002018649834406036) (lf 3359007)) (node (lf 103914386186389) (lf 35738221977629) (lf 120410617757850) (lf 3490135))) (node (node (node (lf 5033287691) (lf 1277980) (lf 5033287691) (lf 5033287691)) (lf 127004935774343) (lf 15638077641) (lf 1941613)) (node (node (lf 1812127763) (lf 136353804124246) (lf 1812127763) (lf 1812127763)) (lf 62126769446957) (lf 123709085556881) (lf 1024115)) (node (lf 119307817394325) (lf 12416639143) (lf 118761685827734) (lf 3359023)) (node (lf 1288047087694594070) (lf 139100905971869) (lf 121510733455517) (lf 3539303))) (node (node (node (lf 112710479093899) (lf 100067235512366) (lf 112710479093899) (lf 112710479093899)) (lf 12416524455) (lf 1679437) (lf 132506990739664)) (node (node (lf 29139004497941) (lf 136354877866086) (lf 29139004497941) (lf 29139004497941)) (lf 7084346957107568115856) (lf 12470512453668838203410) (lf 139104127525053)) (node (lf 32437673615379) (lf 66524816023577) (lf 123709622509769) (lf 3277117)) (node (lf 53328528793629) (lf 1441187618913452080) (lf 53332287299617) (lf 3375481)))) (node (node (node (node (lf 4764852231) (lf 123154966773776) (lf 4764852231) (lf 4764852231)) (lf 123705863954577) (lf 12027736546106405347334) (lf 128108608643239)) (node (node (lf 113809185431687) (lf 119859250413626) (lf 113809185431687) (lf 113809185431687)) (lf 4094042157) (lf 113813078204559) (lf 66528306159669)) (node (lf 100615582834835) (lf 4094074931) (lf 6241820693) (lf 3547567)) (node (lf 8043618172539944263818) (lf 4094124059) (lf 6241869907) (lf 3342667))) (node (node (node (lf 110510650499207) (lf 1245208) (lf 110510650499207) (lf 110510650499207)) (lf 1482921) (lf 4899528713) (lf 136904835915977)) (node (node (lf 114910844559501) (lf 138551351017536) (lf 114910844559501) (lf 114910844559501)) (lf 1360113478899417102) (lf 62128917192721) (lf 66527500640313)) (node (lf 7896026205551489900678) (lf 16443220149) (lf 12617969311018801217558) (lf 3490079)) (node (lf 103914386137229) (lf 68723839311901) (lf 68725987057755) (lf 3318163))) (node (node (node (lf 11476770955) (lf 100066161770526) (lf 11476770955) (lf 11476770955)) (lf 819750800968704134) (lf 15638012041) (lf 139104127393965)) (node (node (lf 5570256915) (lf 131956025983066) (lf 5570256915) (lf 5570256915)) (lf 91882494582086001678942224) (lf 132505178546321) (lf 942139)) (node (lf 119309428007049) (lf 12282290327) (lf 66526426882133) (lf 3522863)) (node (lf 10805829787) (lf 1581239) (lf 139103322218709) (lf 3285391))) (node (node (node (lf 918828891648401546) (lf 1425454) (lf 918828891648401546) (lf 918828891648401546)) (lf 11879653513) (lf 14027432139) (lf 1085497268139327664)) (node (node (lf 99516339658901) (lf 2031736) (lf 99516339658901) (lf 99516339658901)) (lf 8855301943827497287824) (lf 120410819158163) (lf 139104060407996)) (node (lf 50031738740763) (lf 101717107875993) (lf 119311441666201) (lf 3440961)) (node (lf 35736342749201) (lf 12953559225) (lf 1585320401054597152) (lf 3506553)))) (node (node (node (node (lf 10134560903) (lf 136349106503696) (lf 10134560903) (lf 10134560903)) (lf 106113677893777) (lf 127008023060679) (lf 1044962122311188646)) (node (node (lf 113811198697611) (lf 131953878499386) (lf 113811198697611) (lf 113811198697611)) (lf 12684992683) (lf 114363102445710) (lf 136905641320661)) (node (lf 100615582834823) (lf 7852204085) (lf 16443416787) (lf 3490065)) (node (lf 15944730714125) (lf 12685107379) (lf 121510733439179) (lf 3539279))) (node (node (node (lf 110511187435657) (lf 86871887822876) (lf 110511187435657) (lf 110511187435657)) (lf 30239724216359) (lf 7047159881) (lf 136905372803241)) (node (node (lf 7674566190327676371080) (lf 1687630) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 792729753094504590) (lf 114912858316945) (lf 1693419987324829752)) (node (lf 84628054252200188107210760) (lf 31339772698647) (lf 119311441748167) (lf 3227941)) (node (lf 6936696433977169445004) (lf 139100906021045) (lf 53332555702301) (lf 3490145))) (node (node (node (lf 13624270987) (lf 119857371365406) (lf 13624270987) (lf 13624270987)) (lf 3288670247) (lf 1486237360156401674) (lf 62129454063665)) (node (node (lf 12013707411) (lf 126458870415456) (lf 12013707411) (lf 12013707411)) (lf 132503030849681) (lf 8855378520966094717072) (lf 8389566557)) (node (lf 7969822186296669536392) (lf 66524279136309) (lf 66526426882121) (lf 3309875)) (node (lf 10671579287) (lf 1532079) (lf 139103322218653) (lf 3482023))) (node (node (node (lf 25840603766799) (lf 113261912113206) (lf 25840603766799) (lf 25840603766799)) (lf 15637749897) (lf 14832771277) (lf 63228563054643)) (node (node (lf 1237015) (lf 138555109113976) (lf 1237015) (lf 1237015)) (lf 11289920815357093109778) (lf 133605361344659) (lf 3187075)) (node (lf 120407060603027) (lf 136902151184565) (lf 136903762026649) (lf 3547567)) (node (lf 35736342732825) (lf 869298094524989600) (lf 123709823778976) (lf 3342715))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21d640b82cb10e9 0x21c616582d510e1 0x21c440582c91021 0x21c6226840c9017) (w 0x240625084450939 0x1cba3e4c8030f91 0x240e3b9872f9006 0x189c4724905839e)) (q (w 0x200c3b9490791be 0x238c2b388389213 0x5dc0e7490b91f6 0x1df638b877c921b) (w 0x1cdc1fa87150ef5 0x24463f987f0921f 0x245635d89138eee 0x1fcc3ed491787ea))) (q (q (w 0x1c5c3fc47db8fe2 0x103248cc7390d7a 0x200c3a7491b8aee 0x1fc43f987ba923b) (w 0x247e35e85f70fe3 0x1ae2490c1fb0bed 0x1cbc3dc49238c4e 0x1fba493c1d3124b)) (q (w 0x200c3dc49299006 0x1f3638987cc9257 0x1d923a7c9090e9d 0x113c32649099252) (w 0x24b6139864c9253 0x21c2497c025093d 0x24ce24f893188ee 0x103249ac8030fb1)))) (q (q (q (w 0x2a25fc4bf098a 0x1144018493780c2 0x1c5c39c4939892a 0x1c7e3e0871e8e73) (w 0xfd249dc2430569 0x1f7c39a493d8592 0x103c24f493f8ea6 0x250e25f84989283)) (q (w 0x12824a2c1210a9d 0x7dc40b49339266 0x1adc333494783f6 0x1ee43ec83f50bee) (w 0xc2400549498ee6 0x1d6e3fd875a9297 0x153a4a6c3650685 0x198a4a7c445089a))) (q (q (w 0x10323edc6bf0fb6 0x2546222842d097a 0xaec4a9c93f03a1 0x74a4aac395072e) (w 0xc2a4abc1f50206 0xa843794959864e 0x1d04119429f853e 0x172445b495b8e12)) (q (w 0x7124aec8ab115a 0x146c498495f879a 0x16ac2fe85ff12c3 0x94c30e49638b5a) (w 0x25962bc86ca84a7 0x74a4b3c69d0d19 0x10124b4c3f31206 0x8ea3c3c7090f0e))))) (q (q (q (q (w 0x160c300496b86fa 0x25be31e86c492db 0x1efa4b8c37702b1 0x25d63bd89738f82) (w 0x1f7c3ce49778bea 0x25e626986008f3b 0x1d9a4bdc3c70475 0x24942fa47118e22)) (q (w 0x5fc0c1800a8ecf 0x25fe0c0800a92fb 0x1b44452417d82fa 0x25f444b4981912e) (w 0x1c3c3c5497d82fa 0x10324c1c745080a 0x176c2eb89858982 0x12624c3c5fd0c02))) (q (q (w 0x171c4c249898846 0x262e27d800a930b 0x10342ed84bb0bfd 0x26364c385830afa) (w 0x263e2ed85d70819 0x16b24b5c38312d5 0x246a4c8c5d108c2 0x13e42a3491b8ada)) (q (w 0x1d4e38987529327 0x2a4cac7790572 0x240ca4997813a 0x12ec2064195832e) (w 0x17fc2c1857d032f 0x62400549998bfa 0x1d924cec1871337 0x24241a3499f9006)))) (q (q (q (w 0x268e48986bc9343 0xd1c4d2c99f0ee5 0x26a638a876a934f 0x169a4d5c737068e) (w 0x26b62e485ff1262 0x1ccc3d5c7f30f55 0x1ea24d8c53b135f 0x26ce3f787a99006)) (q (w 0x1f8a4dac7110e65 0xd224dbc6670e2e 0x4e24dcc7371352 0x1c5c3ab49bb81c6) (w 0x1e6a4dec2b90e2f 0x174420649bf8f56 0x22042ad888c9383 0x1ea43dc49c3910a))) (q (q (w 0x1c5638a8736938b 0x239239bc5790d91 0x271e44288ad06ca 0x1d0417f87090eb9) (w 0x1d063c084048e13 0x1c3e119870f0e89 0xc76202831d0f16 0x8ca3a2c69d0d91)) (q (w 0xfca381c7030e7a 0x13ec2a5473d92ea 0x272e23c846a9393 0x18424e6c4670015) (w 0x1a7434546b78d6e 0x27464ca83f2939f 0x1e624e9c1870015 0x27563dc88039006)))))) (q (q (q (q (q (w 0x1cd24ebc69d0d89 0x276e24889d98f3a 0x18824eec6510ce5 0x3f2124c2490c6a) (w 0x6ee19a852b0376 0x127c24c805f0149 0x27864d881d293bf 0x22744f1c6d911a9)) (q (w 0x279e3f9879a93cb 0x21524f4c4670b4d 0x21321d6c3ad0756 0x23e24f5c89b0756) (w 0x18424f6c84f076e 0x243c0e949ef8c4e 0xcae19580fc921f 0x74a4f8c5d30381))) (q (q (w 0x19d24f9c2b9127e 0x9cc33a49f592a2 0x113c32549f784da 0x21324fcc6730ce2) (w 0x213644d886302d6 0x27ee22684530ce9 0x127a4fec7130fb9 0xb1c1fa49ff884e)) (q (w 0x280e23b846c9403 0x19c4502c4810cb5 0x192c33a4a078cea 0x8d411c838c9413) (w 0x16ac4e585ae9417 0x96613782589397 0x1522506c4250061 0x2844cb4a0f9236)))) (q (q (q (w 0x284613e8458932f 0x266a509c4a3093d 0x8ea4cdc0e30252 0x1fec37e4a1584ea) (w 0x8cc001873b142f 0x1a5634a86bc9433 0x224c42c8099101d 0x28762b386bc9437)) (q (w 0x11250fc52701f9 0xd944584a2188aa 0xfca512c8f71447 0xa513c2b70e9e) (w 0x10ba37ec6ff0dfa 0xb424f46ff888a 0xd1c48486be9453 0x128437f849c9457))) (q (q (w 0x28b61d483f08dff 0x28be1b183651075 0x2a518c4c30819 0xda435e4a3381c6) (w 0x28761b48a1c946b 0xfd251bc2430c25 0x189c35f4a3986ca 0x1e6649a87989477)) (q (w 0x2832389c7130ef1 0x1f7249ac26d04ee 0x246c0b047138e26 0x1a4c1d486f48fbb) (w 0x28fe1b2885a947b 0x169c4e0c5cd1381 0x290e016800a9483 0xd12522c5250d5d))))) (q (q (q (q (w 0x29261f88a47934a 0x1bc2525c18d0b55 0x1aba526c6f7066e 0x293e37b86f1066e) (w 0x127a528c51f0a05 0xcb41864a538986 0x19b6336865894ab 0x1bda52bc6330cdd)) (q (w 0x1fec3d14a598a52 0x1e5252dc7810f47 0x17144c247958ff6 0x297626385f8930b) (w 0x1bd252fc3bd0de9 0xb1c40e4a618d4e 0xac4164887990f2 0x21e6405887894c7))) (q (q (w 0x127a532c3691169 0x15a42064a678836 0x29a62a8854b0832 0x15442a584470859) (w 0x29b620c854e94d7 0x1f2a537c4f90b5d 0x108c2504a718fe6 0x29d62e3840c94e7)) (q (w 0x15424d0c9a10d75 0x103253bc02b005e 0x253c2a58a798a46 0x25842a74a7b88fe) (w 0x19cc13c864a92c3 0x14942064a7d8cde 0x15a42b7840c94ff 0x2a0e21285509503)))) (q (q (q (w 0x1032542c5810819 0x8d41c74a87888e 0x2a2628e840c871f 0x1af2545c5c514e9) (w 0xaac32c4a8d8ac2 0x2a463788a8f8dea 0xbd617b823505e9 0x17f217bc2750715)) (q (w 0xc9c1c541db83b6 0x1b2413e86489527 0x13040cb46498d8a 0x1d5e4db8756832f) (w 0x10140018a170f01 0x26de19b86b28f03 0xf240df4a178dda 0x14742fe4a9580da))) (q (q (w 0x134c2064a978a96 0x2a6e301868a9533 0x2a76300847f0bf9 0x2a7e203840b0b1e) (w 0x17f24c1c9830465 0x1bc2550c5ff089a 0x1042064aa38a4a 0x2a96223842a8083)) (q (w 0x17da553c73d0be5 0x1f043f04aa9896e 0x2aae27c854a8fc3 0x1a224a2c91b1289) (w 0x13d42d58aad8a52 0x2ac62e585aa955f 0x1bd2559c55d0be5 0x9f43644ab58b92))))))) (q (q (q (q (q (q (w 0x111c2a54ab78d8a 0x26941fa4ab98aa2 0x21bc03f880c9577 0x1c26384823290df) (w 0x14e255ec3190cfa 0x260a55fc1cf135e 0x24942f9429b8536 0x16bc23c85aa9583)) (q (w 0x3a41d181909587 0x2b1e08281ce958b 0x1882564c3050d21 0x1bc2565c44f088a) (w 0x1842354acd8556 0x74a567c5ab0b4e 0x1aba568c345136a 0xfc2569c32d0d0a))) (q (q (w 0x88426f4ad59346 0x102c20485f90bfa 0x2b66241865a95af 0x11e011844b008d) (w 0x17da56dc6310ce9 0x2b7e29d8add938a 0x2b862c1857d0819 0x1afc16086250ce9)) (q (w 0x2a12571c36f07ea 0x133454c4a858af6 0x19bc1538ad89533 0x24942fb4ae58cea) (w 0x2ba60b581ce95cf 0x2bae40281eb1045 0x277a576c4230aa1 0x1272577c49f004e)))) (q (q (q (w 0x1efa578c06100b6 0x26a43d747bf8fc2 0x26a64da83448fc3 0x73a579cae7039d) (w 0x2bde0898af59362 0x2be612686350c39 0x101257dc4a70bed 0xd40ac478b8f16)) (q (w 0x1d96495876495fb 0x1eba495c6690d89 0x1dfc3b647af8f82 0x151c016854a8edb) (w 0x1274014849895ff 0x151a581c4c71603 0x10ba582caff085a 0x1992583c4991602))) (q (q (w 0x15c42fc4b098952 0x2c3608981ce9617 0x2c3e24184810bf1 0x1a6c3c487b70fd1) (w 0x1eac29c4b11880a 0x9bc3654b138f76 0x101258ac6390c3a 0x109c31147858f0a)) (q (w 0x186c4968622962f 0x2c6631886c4925b 0x188c58dc027093d 0x1a743784b1d884e) (w 0x1e263c48404963f 0x1a24348832d0d65 0x2c8e3f886b89643 0x2a592c5711609))))) (q (q (q (q (w 0x296c2024b278126 0x63c2d74a5b89de 0x2cae08983449653 0x1bc2297c0f90a5d) (w 0x279c3e54b2d8b9a 0x279e2eb86f08f97 0x18943384b2f8d46 0x2cce4c786f09663)) (q (w 0x19ba59ac4230a8d 0x2040e84b378c62 0x2cee1b183f49673 0x276e04089db03a1) (w 0x21e206fc0df0655 0x14a450b432b87d2 0x24e620e893890f3 0xa50bc5d915ad))) (q (q (w 0x1c34001470b8e16 0x1c0638080028e1b 0xa382c7050005 0x1cec11940038e0e) (w 0x1cee39f82328e0f 0xc92119c7430465 0x1e0c20243258ec6 0x1b6e3ff86da880b)) (q (w 0x1c92396c8010e59 0x1fcc19247258fe6 0x1c763ef871c864b 0x1ca2393c7c10e4d) (w 0x1fec3c647298efe 0x1d0e3fd874c8e7f 0x1012380c7fd0e01 0x1fb438244058ffa)))) (q (q (q (w 0x1cee3f6873a8e0b 0x1f123a6c7ed0f09 0x1f5c00147638fae 0x1c663db87188007) (w 0x1e42390c7b70e41 0x1edc385477f8f6e 0x1e0e3db87888e17 0x1d2a38dc7710e35)) (q (w 0x1dc43b0474b8ee2 0x1c363b8870c8ec3 0x19b23b8c51f15a5 0x155c3c1466d8902) (w 0x8d450447858abe 0x25623c4c65b054e 0x120c339478d869a 0x1ede3be83f28f23))) (q (q (w 0x1d7a3e0c7130cc9 0x11942d647c58e16 0x1af44d985388faf 0x1fb62308b068fbf) (w 0x2c323f9c7850465 0x194453e47fb82da 0x1ffe28e8aac8ffb 0x2006345851f0d21)) (q (w 0x124c504c9d903a1 0x2b4e02f846c955b 0x196a56bc49f0932 0x2cf63378675054e) (w 0x1c324f3ca8f13cd 0x2a3e0e981110216 0x2c6259fc3b50e1d 0x27f43324b418d3e)))))) (q (q (q (q (q (w 0x2d1611085fe9687 0xa325a3c5dd099e 0x1f041f94b4980ba 0x2d2e48986be8f83) (w 0xb043128b4d87ea 0x6625a7c6730cde 0xbe454d4b51800e 0x2d4e1de86f69537)) (q (w 0xbba5aac47b0ded 0x19cc37b86350546 0x2a5abc6510cde 0x2a5acc127025a) (w 0x13942d54b5b8852 0x13e423b85a696bb 0x2afa5afc5c71616 0x10a42a84b61820a))) (q (q (w 0x2d962bd8b4096c7 0x8ea3efc1070fbd 0x127a5b3c37f070a 0x11b402f8005085e) (w 0x1e64246442f960e 0x147c37a47998cc2 0x2dae1e186f496d3 0x2a5b6c1070a71)) (q (w 0xda43ef4b6f804e 0x2dc63c187d28fbf 0x28f61f88a3d0d79 0x1ea43be8b738fde) (w 0x1f443164b758f62 0x1ec4a047d18e06 0x24443b98ae29283 0x8ea5bbc7330e5e)))) (q (q (q (w 0x1a9c54843c5878a 0x2dee0b285aa96f3 0x116c5bec1650b59 0x2e0635386f096ff) (w 0x2e0e272845b0b4d 0x1c4e1fa87130ccd 0x1a225c2c0290aa1 0x81c5534b878d46)) (q (w 0x2e2e4e285349713 0x10325c6c11d0a95 0x2a8a5c7c5e10bc6 0xb9411d4aa38a46) (w 0x2a8c5274b9185d6 0x151c07385049547 0x18cc30d4b938a9e 0x11143374b95883e))) (q (q (w 0x113c3384b978892 0x4742a74b998ce6 0x2e7619c815e9737 0x124a5cfc2c107e9) (w 0x105620a853b0026 0xc7e35f831f0d35 0x18825d0c4f30d11 0x1a8c5d04ba3849a)) (q (w 0xc7e18f86b89743 0x1c325d2c6a50d15 0x1244246804f0026 0x101c3198b3c8027) (w 0x14ec06984ee974f 0x4c3d34ba98a6a 0x14d429d80d309de 0x2eae073800a81a7))))) (q (q (q (q (w 0x170e3a687b50b85 0x1244246804f08bd 0x117e23e80be809f 0x1f523a6c12d16c5) (w 0x25d42f947b58e1e 0x18825d6c3f116c7 0x107c3198ab906ae 0x2ec602486fc975f)) (q (w 0x2ece31184490c39 0x17ca5dac3a10ded 0x18c1464b139626 0x2e225dcc2a1176f) (w 0x21c3c04b898756 0x2ef6214854e9777 0x2a5dfc767039d 0x140a5e0c1210232))) (q (q (w 0x17fa5e1c5ad01d6 0x15a42fe4bc59532 0x11145c94bc7978a 0x11ac2d64bc98812) (w 0x140c00480eb1797 0x36c07e4bcd959e 0x8ea06dc16102c6 0x1c3c3f54bcf8782)) (q (w 0x174c2e7840c97a3 0x2ef60948bbc8ba7 0x1e5602787950e81 0x95a5b8cb710c5d) (w 0x19443784bd3805e 0x18745e9861a97ab 0x2c54365834f17a7 0x18f42064bd78c3a)))) (q (q (q (w 0x2eee2528bba97b3 0x15ae2ba856b0819 0x10325edc6370c35 0x2c325eec5870afe) (w 0x2f7e2728b7b96f6 0x21c6291847f10e1 0x8ea5e1cbc30b4d 0xe1c3654be1865e)) (q (w 0x2f960bf85aa97c7 0x2f9e35483bf0de9 0x2b7a5f4c747048d 0x186a5f5c1f5020a) (w 0xcdc3584bed8c4a 0x1ac61bc823a866f 0x8ea5f7c03d02c1 0x270458f4bf18d52))) (q (q (w 0x2e9e2268ba697e7 0x169a5fac103039d 0x2c7a5fbc48308f6 0x2fdc2b54bf98ba2) (w 0x11fc2064bfb89f2 0x2ffe2d88b7c97fb 0x300635083030d19 0x2fe62b58bfb17f1)) (q (w 0x179a5fdc0710179 0x1a7458f86f30786 0x301632986f29807 0x301e2068651163d) (w 0x2f82604c4f51382 0x108c30d4c0b8556 0x12642238b06981b 0x303e2308bc2960f)))))))) (q (q (q (q (q (q (q (w 0x24be212892f0a9d 0x304620486a70c91 0x2a609c51f0819 0x305e04b8c158122) (w 0x2db260cc6a70819 0x2de42064b6d8aba 0x303e2058c0e96f3 0x2e064e08b810819)) (q (w 0x2a3e0e88169151d 0x105a60dc5d30b59 0x6e29c85350036 0x17ca60ec05d0939) (w 0xf2c4bd47f18fe2 0x308620485e6983f 0x308e16782d30e1d 0x9043074c2587ea))) (q (q (w 0x44c0e946298c52 0x30a60138256984f 0x166e29c859b039d 0x16aa615c47914f1) (w 0x49c2a54c2d81d2 0x1a7c3444c2f89fa 0x13fc0c685ae9863 0x30d623d866e9867)) (q (w 0x30de25e86311312 0x2cf2518c4bd1461 0x30e620684c30c7a 0x19d261dc4f50d11) (w 0x181c3ff4c3d84ea 0x2624569849e987f 0x102c2c44ad38846 0x114c2c44c41880e)))) (q (q (q (w 0x311620c8ad69887 0xc2a3c4c47b0f11 0x30d459e4c478652 0x1e263c48a7c986b) (w 0x2a22624c6930d19 0xe8c2d54c4b88f2 0x1a8c27a86f50d1e 0x31363c187e88d1f)) (q (w 0x1984627c7bf0bed 0x31462078a128cc3 0x2c5a629c4f70b55 0x13fc5f24b1784aa) (w 0x954213862097cb 0x3ac0718aec98ab 0x186c229892c98af 0x2c8e59185f698b3))) (q (q (w 0x293e2058651149d 0x1b2a62dc6530475 0x317e31c8c5d8712 0x10325edc41b17b5) (w 0x1a044964c618902 0x1efe3df866698c7 0x127a632c4b71552 0x246c5cd4c67883a)) (q (w 0x101c2238ad69737 0x15c42e38bc298d3 0x120c3794c6b950a 0x18fc360840d183e) (w 0x3062636c52308a6 0x307c37b86f50ca2 0x263a637c63d0c7e 0x31c630085ff0b02))))) (q (q (q (q (w 0x1bd2639c10315a1 0x120c3374c758d4a 0x194c5b34c77881a 0x31ee28d8ace98f3) (w 0x2b3a63ec4bb1509 0x172452e4c7f89e2 0x1bc4360866e9903 0x31b463746c18ca2)) (q (w 0x31be23e807698db 0x153a641c29d0519 0x144c18e4c85884a 0x69c132829908e6) (w 0x15cc2a742998352 0xedc2e08aa6863b 0x154424b85ae990f 0xdbc446449789f6))) (q (q (w 0x322e2d284a09913 0x153c646c51b1265 0x21ea647ca83084a 0xdbc5d64c918da6) (w 0x1d3c15b4bad8ace 0x32562b189829927 0x325e0b781730e19 0x326616182c50e0d)) (q (w 0x326e2ee85d90819 0x8ca4eec4d113b9 0x8aa64ec2c3058a 0x146c3444c9f95c2) (w 0x27c2504ca18a4a 0x329628d85009947 0x2482194c3290de9 0x148c53a4ca7938a)))) (q (q (q (w 0x16b407585a694eb 0x278608289e09953 0x1a6a655caa10b1d 0x27542474bd197a2) (w 0x16342048590995b 0xc7e626831e8b1b 0xf122c8c4c90bfd 0x189c5a643c58792)) (q (w 0x3740e44b4d8592 0xa9c37b4c4d838a 0x1a843454caf8546 0xa8c3394cb18606) (w 0x2b663778ad89967 0x103265ac16d03a1 0x32e64c88cb78836 0x1fa417f86d30d35))) (q (q (w 0x20fa3afc3190ebe 0x29424e4cbb840a 0x109404b849a997b 0x109404b849e997f) (w 0x330e4e085aa9983 0x1992662c4c30931 0x8f45154cc78c9e 0x332630d86230c4a)) (q (w 0x27e2665c6070d21 0x2a666c23505b6 0x1d5c15c4ccf82fe 0x334623b84dc8eaf) (w 0x2a4d3c9a707e9 0x14745fe4cd381ca 0xc2a5fec5af0b5a 0x33563488689065a)))))) (q (q (q (q (q (w 0x8ea501ca03093d 0x258424f4cd78542 0x29ae27d8a6a92c3 0x1a4266cc4f90d21) (w 0x336e27c8689065a 0x1a4266ec2931431 0x337e27c8cdb0616 0x95a4d3c363134d)) (q (w 0x338630d862304e6 0x1094541851b0a9d 0x238c265881699c7 0x1882672c2c9058e) (w 0x2b0c53c4ce788a6 0x33a62a58ab90b56 0x2ff2675c4230c45 0x128424e8ced888a))) (q (q (w 0x33c62ea81c499df 0x3382679c41f0819 0x120c2f34cf58846 0x1c1a67bc6f50de6) (w 0xb2459d47438e86 0x29cc4b08aec9677 0x1d3c15a49618846 0x33e621186208e9f)) (q (w 0x153a536ca6d0819 0xd0a67dc4530892 0xcda67ec773133e 0xfc445843378dda) (w 0x9c014862299ff 0x154427c86089a03 0x1912681c0291a02 0x26442064d0599f6)))) (q (q (q (w 0x101c4a78c449a0f 0x5ec2ea85ac9a13 0x140c28e85ac9a17 0x2409a4d0d9652) (w 0x14742814d0f800a 0x344e12188de9a23 0x330a529c41d14a5 0x127a68ac40d09ea)) (q (w 0x345e2618b3d0892 0x10242e68b691985 0x3466318861c96d3 0x17f430085d9032d) (w 0x347605089fe9a37 0x339a68fcc2b0bfd 0x195c37b4d218836 0x349623684a09a47))) (q (q (w 0x263a693c2ab0475 0x11e42364d298836 0x34b633c86089a57 0x276a697c63d0cdd) (w 0x23440449db895a 0x1fc4094d318106 0x199a698cd3110ba 0x12a43304d33895a)) (q (w 0x344e68988848cc3 0x32b62548cad0bed 0x14e269ac2c9121d 0x1cc0634d378226) (w 0x216c0fc88109a73 0x5ac4234d3b915a 0x17ca69ec89310ba 0x44c5684d3f8b82))))) (q (q (q (q (w 0x350e254848e9a83 0x3516453808d10b5 0x351e2d0851d0a09 0xc23f8c7f10d79) (w 0x104c4544d49884e 0x147428048a9915e 0x296652c86ae9a97 0x33326a6c03b02b5)) (q (w 0x29643564ccd8ca6 0x12ac25b88c08d5b 0x236c2b3883094b3 0x354654c86749a9f) (w 0x354e44c85b91085 0x8ea047c08f164d 0x159c41b437f86fe 0x35566508b20964f))) (q (q (w 0x5626abc69d0de5 0xe450fc161143e 0x120c32c4d598236 0x17a26adc6f50de6) (w 0x4ba2f4c4070812 0x10326aec54b15fe 0x179a6afc4cf09aa 0x2e3c23f898f1382)) (q (w 0x440194d618a52 0x1c6411940338882 0x2ac05682950066 0x138420384e2852b) (w 0x138613a86708883 0x27da271c4a90be9 0x190430e861b088a 0x358e01f815a8e33)))) (q (q (q (w 0x358437b4d65844a 0x18c43384d618de6 0x35a603081909acf 0x35ae35483bf0de5) (w 0x17e26b6c2750ced 0x135c2064d6f9532 0x35ce0c285aa9ae3 0x14145c980070859)) (q (w 0x2e4e1e786f4885b 0x217a6bac4530c99 0x15843ef4d778b6e 0x35e62d886f68fbf) (w 0x153a6bdc6370819 0x26c24e4d7d86ae 0x11e456b409b8992 0x228c2b088289aff))) (q (q (w 0x22342b088269b03 0x156c2b088329b07 0x20ec2ae88e49b0b 0x159c4174d859b0a) (w 0x231e6c288cf118e 0x233e2e384650b51 0x361e2a384491609 0x232c470855d106d)) (q (w 0x101c57089789b13 0x345e2038d169b17 0x3636203846d1201 0x2fd26c7c63f140d) (w 0x11243654bf583d2 0x10445b84d918a8e 0x2024107886096e3 0x172c4b14947928e))))))) (q (q (q (q (q (q (w 0x17fc2b481969b27 0x365e54086009b2b 0x29fa6ccc0f702c5 0x21c46b086f50902) (w 0x5ec6784a7f889a 0x366e2b78a7499e3 0x162a6cec2170bfd 0x19b26cfc4070816)) (q (w 0x14a419b466d854e 0x351e0758d46866f 0x34ea637c05918dd 0x98c0194947928e) (w 0x98e3518b2c8067 0x34ba3afc67d0ebd 0x11345e44b2d8986 0x31a62268c689793))) (q (q (w 0x2faa69dc5751b21 0x81c6434beb8aba 0x356611b8d58990f 0x2dc26c7c2351b1d) (w 0x101c3f64b718826 0x1a3e2e6868e8fdb 0x340a2bdc57b18d5 0x140544c6b804a)) (q (w 0x1c09b40a7814e 0x1c6ac40a98266 0x4de1068bac8267 0x12425d6c2a10cb1) (w 0x340e20984ab0106 0x356603085a308d9 0x200640086b30d15 0x6425c2c0251709)))) (q (q (q (w 0x18826c8c005000e 0x16c42d54da1805a 0x2d460028b509b47 0x1ac2308c4130c21) (w 0x80442246b186e6 0x17fc53c86009b4b 0x27043eb4da7953e 0x137c2fc4da99a2a)) (q (w 0x36ae204840b0a3a 0x3ea317c7b50c5d 0x28452947b58a5a 0x205c25688ba9b5b) (w 0x23a431388f69b5f 0x182434385ae9b63 0x64e07181929b67 0x1bda243c48700f1))) (q (q (w 0x167c2a34db58b92 0x36e6312861e9b6f 0x1dba03ac075055d 0x360c44042af92b6) (w 0x36ee31386ba8edf 0x2bfa6dec4f90d11 0x59c3864dbf89f2 0x6142d64dc182d2)) (q (w 0x1ab635686f29b87 0x152c2a8844714f1 0x371e20e849a9b8b 0x368a6e4c3bf179d) (w 0x26cc4914da389ca 0x34e20980d29367 0xda42b081071455 0xdfc1c286c69457))))) (q (q (q (q (w 0xe2c364437f8d8e 0x2b3656686f49b97 0x373645e824310fd 0x373e36386eb0ce1) (w 0x37463658a7f0ce9 0x19ca6e9c2e90c7e 0x10346eac6511ac2 0x31b43644dd78d4e)) (q (w 0x31b66e8863d1bae 0x3746379866b0d8d 0x31b26ebc49d117d 0x18c45e94dd19ba2) (w 0x374c5f88dd09bb3 0x307c636cc6d05c6 0x374e34e86c69ba3 0x373a6edcbdd0d99))) (q (q (w 0x31b46e882e90c7e 0x17f263ccc7918db 0x2d9c6364dcf931e 0x2a265448afe96cf) (w 0x19c46e8c6c31809 0x2d9c1e582e318da 0xa3c03a4b6798f2 0xa3e36b889c80eb)) (q (w 0x20be0898103105d 0x2012636c0ff0a95 0x31e642782050402 0x7240e1805500ed) (w 0x37760b6884280ef 0x20bc41381051101 0x205a440c865105f 0x23ba6efc1f103ea)))) (q (q (q (w 0x19d2477c88d0486 0x13e46744de18996 0x112422989929bc7 0x111422689929bcb) (w 0x2c2338d869bcf 0x264c346861501ca 0x30ac29487ff1b7e 0x378c5378de5081a)) (q (w 0x37a627c85ab1586 0x37ae271808d124d 0x104c6f6c08d0925 0x37c608983469bdf) (w 0x253430786931535 0x24443888a710d76 0x2a6e17c894c8c1f 0xfc26f9c2c907e5))) (q (q (w 0x2a6fac36303e6 0xdcc0974df78242 0x37e600480050702 0x1aaa6fdc08d13e5) (w 0x1cc2f24dfd8a4a 0x34d22f2c1c3037e 0x1fc4874d3583da 0x1d843f54dff858e)) (q (w 0x298c40588b28ec3 0x298e12188e89017 0x9d41784e019112 0x38162ee8ae09c07) (w 0x381e1b18a471675 0x163a704c0e50a95 0x8544b64e0b8a4a 0xe3e11c838e92db)))))) (q (q (q (q (q (w 0xa1a1d8c3b1167d 0x13615a82b9009a 0x18ba143c56515f5 0x1ec24f462f84d2) (w 0x2cfe27f8a4a95f7 0x2c02706c09713fd 0x119c24e4e0f9462 0x18c43634e118122)) (q (w 0x38562c286c89c27 0x131c33a8615093d 0x3866038823a9c2f 0x357a70dc4c90c01) (w 0x2b8430085fd0bb2 0xb546994e1d968e 0x2d965b28a989a67 0x2e3a70fc10f0df9))) (q (q (w 0x388632986f71732 0x17d46bcc64f1af1 0x1dec4fe89730cca 0x2e644e04e238ef2) (w 0x273c31886069c4b 0x38a631c86069c4f 0x17fa715c1970bf1 0x1b32716c5fd14fe)) (q (w 0xd0a717c3890c7e 0x18f46a84e31847a 0x17fc2be8d5e9aa3 0x1a7437a4e338bfa) (w 0x38de37486c49c6b 0x38e631e89fb1732 0x19cc4fd84830819 0x387e0848e1e9c77)))) (q (q (q (w 0x18022f8c5650be1 0x17740cb8e3d950a 0x177454245d98bb2 0x30ea71fc5ff0c02) (w 0x19442064c3b8d46 0x390e3538a309c83 0x1c2a722cacb14ad 0x1bd2723c089010a)) (q (w 0x13642ff4e498d46 0x2d1626c8b449c97 0x17e271dc5231c75 0x13fc1854e4d8aa6) (w 0x24fc15b4e4f8d12 0x19d432a8bd89ca3 0x13446b846558ce6 0x1bca32ac65517b3))) (q (q (w 0x35826b8c333065e 0x2e3a729c6731732 0x1d146e98e3508a6 0x395e1808ba49cab) (w 0x1a6a72cc4d714ad 0x396e35d86bf0a22 0x397631984d70ce9 0x38ca72fc51f159d)) (q (w 0x1b4446a4e33844e 0x398e1b288409cc3 0x23d23e2c7c505fd 0xb1c51c48019002) (w 0x399e49385f69ccb 0x2222734c6351bc1 0x1cac0bc4e6b86ca 0x24fc15d41798e0a))))) (q (q (q (q (w 0x128c060470583a6 0x24fe06a81788e57 0x22223e2c0d50f89 0xb441fa4e6d8226) (w 0x2c32738c3611cdf 0xee24d4c1131352 0x165c55f42af855e 0x165e03f89688773)) (q (w 0x23d264ec35d1939 0x104c51b46cf8d9e 0x39ce04688be946f 0x1b2a73ac7a91a6d) (w 0xb9432a4e778c86 0x165e16385968cab 0x11252cca591035 0x398447c4e7988ae))) (q (q (w 0x39ee31f823a9cc3 0x162a73ec36511ed 0x1b24363852308a6 0x3a0617586749cff) (w 0x32265178c89104d 0x28be5178a651055 0x74a532c3e310ed 0x3a160828e83811a)) (q (w 0x1b22743c69d11e9 0x3702744c6a90702 0xe240af4e8b8112 0x2adc11d4e8d807a) (w 0x1b5447a4e8f8d3a 0x3a4e13082ae9d23 0x1f1274ac26d17a5 0x3a4446a4e978632)))) (q (q (q (w 0xb1c0418a269d33 0x207c1b2880c9d37 0xfcc1f882c71d3b 0x2d0e5a187349d3f) (w 0x3f2750c2c91611 0x138a06ec0dd0a5a 0x21b23dfc4a90f7e 0xedc47e4d779aee)) (q (w 0x5b446b48fd90a2 0x25d449e4ea390a2 0xa4c7494ea589c6 0x16f43c54e938636) (w 0x36455e4ea78b7e 0x237636988dc9d53 0x1b2a755c26d0ce1 0x26946f84ead8c62))) (q (q (w 0xee62cc83b89d5f 0x1c1a758c65311e5 0x3abc1fa4eb38766 0x1b7c56a4eb583f6) (w 0x1ea42cd4eb78dce 0x166e3e187b90e72 0xee62cd83b90be5 0x166e0448085127d)) (q (w 0x352249fc2550015 0xd408f809704aa 0x3ae603881c49a93 0x66a75dc0490015) (w 0x1b2275ec005000e 0xf4475c4ebf8d4e 0x3b0607b81589d73 0x3b0e07b83cf0385))))))))) (q (q (q (q (q (q (q (q (w 0x19d246ec6d911b9 0xddc5f74ec58c6a 0x327664e83f097df 0x3882763ce1f1931) (w 0xbac7344e2187a2 0xbac3208de09cd3 0x3b2618b87c49bc3 0x3b2e103820f100d)) (q (w 0x3b3637984830de9 0x17c249fc93f0c0d 0x1ea406944a7894e 0xb2447940d39006) (w 0x184612186108be3 0x3b3e1b2855b0d7d 0x230a429ce6310a5 0x1b1a731c87f06ca))) (q (q (w 0x281a768c3890c72 0x2562503c6710556 0x3b4e344868b01da 0x2112273c4e70f01) (w 0xa3c47a4ed583de 0x23a4681881a9daf 0x227c6dd88a29a07 0x1d9c65a4dbb9136)) (q (w 0x7e440345b98b72 0xb2c40d4ed983de 0x1b4c44e4edb91e6 0x3b6465d88089dbb) (w 0x21a636b88689977 0x2ba246ec8dd1301 0x1b6442f498183de 0x7ac4254ed990b2)))) (q (q (q (w 0x1b5436c88a09dbf 0x7ec0fa882a8dab 0x225c36b88d89143 0x83441246d58daa) (w 0x1b6441448d983f6 0x1b6443d4ee19062 0x15741dc4ee39106 0x7bc41143b9820a)) (q (w 0x80441f4ee583ea 0x23aa100cee5104a 0x159c4614ee58826 0x159c4514ee7905a) (w 0x42774ee99052 0x3b9c254890a9dd7 0x242e2f685f30bea 0x3bb60fc820b1049))) (q (q (w 0x3bb440481f51009 0x87c17083fe9ddb 0x38d4566897a9ddf 0x190c2c5497b8d3a) (w 0x3bc66e987451942 0x3bce046841313c1 0x3832367c6cf11f1 0x3b7447c4ef58946)) (q (w 0x73c0468d3c9def 0xf141ff4ef983a6 0xf261e48eee9df7 0x19ca777c6190aa1) (w 0x3bf6569898908f6 0x108c3438c590a9d 0x102c2c94c5995da 0x3c060468cac9dff))))) (q (q (q (q (w 0x153a733c4a91ccd 0x1b6445c4f038846 0x111c2c948b99126 0x24ca2c9c54b0aa2) (w 0x354c44b4f058846 0x87e10f81c29aa7 0x2a9601685431549 0x96a77dc21b1df5)) (q (w 0xb2c632402f805e 0x2ba4486884898cb 0x254e4a982b69e0f 0x3c261dd821b07fd) (w 0x5e2785c52102bd 0x2962786c051019e 0x378a787c4a3093e 0x11e46ac4f118312))) (q (q (w 0x121e15684869ab3 0x202a06ec33901b9 0x175c4f343398562 0x279e28d8daa9017) (w 0x38726a8c4091aa1 0x7dc2cb4dab8432 0x37fe0fb8dfe8b2f 0x16e2405c6a31015)) (q (w 0x102c5e545b983de 0x38764e585030a3a 0x3012789c561106d 0xc1c6b44f158d26) (w 0x3c5e34885ab0b4e 0x3c6640786d91029 0x217c40a81f11061 0x3c760f888069e37)))) (q (q (q (w 0x2152575caeb1049 0x2f0a42ac86d03d2 0x180278fc5ff1262 0x7a478e4f2195c2) (w 0x15f45e24f1d95d6 0x3c4c465457d8bfa 0x3c8e2e485fe9e27 0x225644a855b1131)) (q (w 0x232646485611069 0x32ec40b8edf10c1 0x3b7e2ad88e09977 0x2012792c1e91095) (w 0x169a793c567096e 0x2a0454b4f2989f2 0x20da54bc4cf1abe 0x1ffc5904f2b83d2))) (q (q (w 0x234a78bc4f91e2e 0x2022796c89b0db2 0x3c74575883f03fa 0x21a6434885895d7) (w 0x23ec466855b11c5 0x104c2548ade919b 0x228a78ec8bf11c2 0x3b7c4654895912a)) (q (w 0x3cc678988f69e5f 0x2722799c1f91551 0x236442d49c9824e 0x9c412d48d99142) (w 0x82e105881084e3 0x20a279ac36f106d 0x332a79bc891041a 0x169a79cc30709fe)))))) (q (q (q (q (q (w 0x3bda49bc5ab126e 0x1b7c5534f3b87ba 0x60c60d46df8dc2 0x3cf61eb88b09837) (w 0x126a79fc1ef10c9 0x16b42a289c1098a 0x3d0604884670b5e 0x2d34632836f1009)) (q (w 0xdbc6ff4f438c4e 0x3d0c41a881910c6 0x3d1639781d29e87 0xb24254808d1292) (w 0x1be632786f89e8f 0x3cd64748f351699 0x20144a4807f1e89 0x25262b382c91e4e))) (q (q (w 0xfca683c4191a0d 0xdbc770474f8e9e 0x3cd44584f27969a 0x17b41eb812b118e) (w 0x3514733412b90ee 0x1b644558f41114e 0x189c2b38c651022 0x22bc448882b10b6)) (q (w 0x1b646a74d4581fe 0x353e7968f271dd2 0x20947a08f471059 0x3fc7a18b4d06de) (w 0x3d1c7a08ee69ccf 0x3fc2b388251292 0x3d047a388bc9293 0x25247a18e6710c6)))) (q (q (q (w 0x4ac0988d451a9e 0xf7443b8f3b07ae 0x201a095c0ff0012 0x16b42d885d51712) (w 0x4c6407881308ce 0x16b427285b11625 0x17b478e49498b5e 0x252423388e90ab6)) (q (w 0x48c465855b13ca 0x4ae1ee80ff0256 0x22aa589c77d1279 0x199a6a2c8910db2) (w 0xf744f24c4f989e 0x17cc5c588ca9a9f 0x13942d8840f14de 0x16bc2d6849b1dae))) (q (q (w 0x4c445f84670122 0x319462784a30952 0x3b5a098c6270592 0x232c5c5c54b09f2) (w 0x21dc09885530ab6 0x17544f58aa68263 0x3c0445e49eb8b62 0x27ac2d6845b08ce)) (q (w 0x1b5c4764e678592 0x156c465854b09f2 0x226c4318e670aa6 0xf946a788b10262) (w 0x21dc79d83d70256 0x82c415412b87ba 0x82e1f288648263 0x4ac4588e6783f6))))) (q (q (q (q (w 0x30bc005412b87ae 0x1c5c72382b89dcf 0x2a9c1d987c30466 0x17b46a988430be6) (w 0x3d410c81589aa7 0x16f414289829dd3 0x21241d58b890e9e 0x9c47748d530db2)) (q (w 0xc1c08b8359047a 0x3c64770800b0192 0x9c643b8ed90daa 0x2c142cf391dad) (w 0xdac25784b304e2 0x313c1ad836f06da 0x189c1648b4d18ca 0x1b523a7c87707ca))) (q (q (w 0x272400546d59dce 0x154c2ad88cb0daa 0x30bc46546d58e9e 0x16ac4f585530ab6) (w 0x1b5c46988ed09fe 0x1b5444d800b0db2 0xb2409583dd1e76 0x3b6236ac8771e7a)) (q (w 0x17545f246d787ca 0x20fc1f286d710d2 0x81c0fd800b07ca 0x3cec0958f3d0daa) (w 0x3b5442d412b87ba 0x128c2548dd68dab 0x1841648627189e 0xf5c43b88b100b6)))) (q (q (q (w 0x20da36bc8e90256 0x159c4658b8b0246 0x279436b85530ab6 0x152c46546d787ba) (w 0x9c23a7c5530ab6 0xdbc1b6836b07ca 0x2d3425784b306b6 0x189c3a78c65189e)) (q (w 0x2c79680e301d6 0x3b5a138c8770592 0x64407480eb1996 0x1b5c13889d3199e) (w 0xf5c1ee812b1162 0x23cc1eb88b11cce 0x9c6279868c8257 0x279236bc219037d))) (q (q (w 0xf8c0954869850a 0x81c0fd883e8257 0x7ec45846d58daa 0x16aa4e4c86511db) (w 0x28840ac49eb8baa 0x7ec4324a2182ba 0x227c36c88d69713 0x4ae09588f69717)) (q (w 0x332e18384ff0d21 0x39ba60ec0631839 0x1ff42064ccf86da 0x101c23d8a7c9aa7) (w 0x38926ebcad70932 0x13c45184e258dde 0xca619683289ccf 0x140c37e85070e81))))))) (q (q (q (q (q (q (w 0x57a196c0090092 0x3b5a737c4470896 0x135c3374ed587ba 0x244435c86251a06) (w 0x17cc3dc87bb1006 0x2b02681c8770ab6 0x219441b8ef90ace 0x378c1f280ff0246)) (q (w 0x119c45f8d031196 0x345400586930dd2 0x16bc34485b10baa 0x21dc30385ab1586) (w 0x3452560c3dd050a 0x103c20988bf198a 0x17cc3dc87a90a6a 0x340e2d685b10ba2))) (q (q (w 0x106320804108b1 0x1eb43ce8def0415 0x119c45f84130a6a 0x232c681845b10ee) (w 0x4ac47484e509f2 0x232c2ad800b1e76 0xf741428ac109f2 0x3b546a78f3b0256)) (q (w 0x28c424c428587c6 0x22dc2e088449583 0x3b664f48ace9a07 0x3b9e030805b0dfd) (w 0x3c7607480eb0d21 0x17cc27285b10b4d 0x1cbc3d587b90a6a 0x219404681d10e66)))) (q (q (q (w 0x104c0b280610312 0x2c4748ee7117e 0xa1443b88cb0ab6 0x73c4324ee79a9e) (w 0x2c9c2f987c30e72 0x17446e280ff0246 0x60c2d38f170b62 0x2674564800b00c2)) (q (w 0x3c740b28ee709f2 0xa1476a86071a9e 0x834402428587c6 0xf5c4e44ac9841e) (w 0x2042142c28507ca 0x2c9e7658845040a 0x139a765c4cb093d 0x132c70844e789da))) (q (q (w 0x384626085f889db 0x3b9e56683d30de9 0x206a78bc4611509 0x20b2793c86503ee) (w 0x1a8c1384f3583e6 0x65c2798a6884e3 0x63c6864a698976 0x11942d34d0d8012)) (q (w 0x3cee290815a9e73 0x2f0a629c18718a5 0x19647a1c40b08f6 0x3d1e23b8bcc9e8b) (w 0x29aa3ebc1890fad 0x63c2d64a6b824e 0x2bc42d64f4988ca 0x13ec5254f4b88ce))))) (q (q (q (q (w 0x3ce679c8ace9e9b 0x15c454084811545 0x3d3e27881969547 0x2a027a8c4f31669) (w 0x119c6864f5388c2 0x3d5e16a87129eab 0x3d6625d880b032d 0x8412b4f5b898e)) (q (w 0x188422c89f7057a 0x20da010c6330cea 0x11e45694f5d86d2 0x1d142f44f5f9312) (w 0x20122f4c21d0292 0x2a2c2fc4f618406 0x102c27a8ace9ec7 0x7fc10488069ecb))) (q (q (w 0x3da61ed88b09ecf 0x2a7b0cf611045 0x3db63038f6b9a3a 0x264a7b7c4210a91) (w 0x2a4c3454cf399e6 0x363a7b8c6c9156e 0x3764318861d04da 0x3dce10a85fc9b1f)) (q (w 0x261a7bacc9b0bf9 0xf9c43b4f779502 0x3dee22285469ef3 0x3ea7bec481163d) (w 0xcc407e4f7f81c2 0x10327c0c15b02c2 0x3d9c7b04f83929e 0x3e16517887c9ec3)))) (q (q (q (w 0x11a27aecf5d1111 0x942a7446988f2 0x7b44034f878052 0x3cac4324f8983ee) (w 0x377c4304f2b909e 0x23826efceed1066 0x3bb643288ed91da 0x2384458820f1035)) (q (w 0x20dc0ff884e9f17 0x21227c7c8b11f1b 0x216a7c8c85f03da 0x7a6422882b03d2) (w 0x3e4e43281ed109d 0x7cc41141e983d2 0x22c410688369047 0x3e5e0948cd29f2b))) (q (q (w 0x2412664c3691991 0x2a7cccdf50206 0x82440b4f9b9f0e 0x23e2564cac91066) (w 0x1d9c59c4f9d8da6 0x11fc3c847678956 0x1e36072878c8f23 0x3e7e36286150d11)) (q (w 0x151a71fc2231c7d 0x7b44114fa19f3e 0x2e265c488e09047 0x2e6e4b684451735) (w 0x107c3108d7d0041 0x89c3004d7d8c66 0x10844a24fa389aa 0x3e567ca88e09f4b)))))) (q (q (q (q (q (w 0x1a4236ac6d511c1 0x33562a58cd501ca 0x56a7d3c9ab039d 0x396a7d4c0f50232) (w 0x101c6104fab8fd6 0x3eb61b587069843 0x17a4345834d1ee1 0x113c67d860718e2)) (q (w 0x1b143a2898f0c6e 0x4c4456434d8d3a 0x2a646be41319592 0xc2c4ac8d988bd3) (w 0x35f60818fa698e3 0xfd22b7c56f131d 0x18e41bf4faf9912 0x298e531834286ff))) (q (q (w 0x1c4a7c9cf931161 0xf544f24fb1895a 0x3ed61ef889c9f67 0x27427dbc3e11139) (w 0x90c4064fb98486 0x278c7db4fbb9032 0x38267048d5c9f6f 0x27224f1c9e31f69)) (q (w 0xf5444e49c987c2 0xea414183a69f7b 0x3f0614683a69f7f 0x21924bfc97f037d) (w 0x9bc3104fc3811a 0x17d439e88b09f8b 0x3f1e1c18f088e7b 0x2c12307c3650c1d)))) (q (q (q (w 0x222a7e4c51d0a46 0x372a7e5c8eb0486 0x14742948c01156e 0x9043878faa9803) (w 0x3e9c1d983af1222 0x2fd40818f990e66 0x17a2120c1ed06ca 0x17a62eb898f0ade)) (q (w 0x372e3bb8e651035 0x3eae16389951cc9 0x219441b816d1af9 0x35f64748243109e) (w 0x1a2c18e86e9172d 0x25341a382f901fe 0x23a46e582430e22 0xf7c43b8d7d1f46))) (q (q (w 0xd944bc81e70c0e 0x26ae4d58e82972f 0x20c47d18fab1029 0x23412189ab0206) (w 0xd945cb885f11a6 0x25e40f383df10ee 0x22fc1f088b111ee 0x27942f4856f131e)) (q (w 0x23ca2f4c8891cc2 0xd94046884f1a6a 0x21dc1f088b110ca 0x107c2a780ff07be) (w 0x22fc4c7856f11ee 0x222473089e50bd2 0x180410b881a972f 0x1802256c4a3095a))))) (q (q (q (q (w 0x3d5a69ac4d5042e 0x206c31384ad03fe 0x213c47488f3106e 0x35f616a8fb0895b) (w 0x34d447b84ad1161 0x263c2ed8b9b145e 0x206a256ce610ade 0x90441b8fa31afa)) (q (w 0x23cc0f6816d0c4e 0xd94427886511d2 0x90647b88b10cf2 0x2e6e04082d5121d) (w 0x235269ac7250eed 0x17a436e84ad0482 0x2e5c4c7856f117e 0x1c32120c8891cc2))) (q (q (w 0x1e2c043808b0212 0x158c2b28cb5039e 0x2194470872f02da 0x2d3c16083f50ee6) (w 0x11bc23f84830f22 0x4245dd44ad86ca 0x32d425385f5021e 0x1dec3978973039e)) (q (w 0x16e2253c16d0ee6 0x1d6425182d7011a 0x97431a873b0cea 0xecc1d78c050476) (w 0x129c1fa83f10752 0x5b43b3881b1722 0x9c4181886511c2 0x12b42f385070a52)))) (q (q (q (w 0xd942d883e10cba 0x1b5445888f7109e 0x9044f28e6107c2 0x2e4440a42d7917e) (w 0x396c2fa83130956 0x1dec3f4891112e6 0x158c1fa87830eee 0x2d3c16086250aca)) (q (w 0x11fc24187910cde 0xd12253c5b108de 0xd943b9899f18da 0x396a256c2f911b6) (w 0x1eec2b289110c5a 0x128c34d85f5123e 0x1c3c33a87d50fd6 0x301411d825d0c6a))) (q (q (w 0xb041d483b3075e 0xc0c25683f507e2 0x147429482710a46 0xd9425385e70a0e) (w 0x212446d88ab11a2 0xf8436a88bf05ae 0x1b7433c85b10cba 0x182c12089e51cc2)) (q (w 0xb4c1d7870685af 0x387c1fa83f1059e 0x16e43e180870efa 0x5b425484e3177e) (w 0x2384427886511e6 0x1b5445888f706ca 0x3a941ef8872894f 0x22ac46b88d106ca)))))))) (q (q (q (q (q (q (q (w 0x22fc25386d511b6 0x27942d882d71f6e 0x22c216bc8890482 0x354a256c84f040e) (w 0x2e842f3847f1842 0x90473082d70c0e 0x129e1f084a68a0f 0x1afc1d785651929)) (q (w 0xb4c3be891107e2 0x1efc3e187bb059e 0x2344313836509c6 0x236c45588d311ae) (w 0x2382253c4a71092 0x179c23784a7095a 0x22fc73086071742 0x279412082d70a0e))) (q (q (w 0x26aa120c8890b62 0x90c30742d78206 0x24f446f89070eee 0xae2253c3651d4a) (w 0xfd43b9891d1f86 0x3fc4d5450786ca 0x39744fd88090a9e 0xd9428382c1058e)) (q (w 0x107c3198621047a 0x21dc45f83e111ee 0x3a9447945b987be 0x16e447088f706ca) (w 0x2e3c2ef85b1117e 0xf7c43b8e610482 0x19d22dcc88913ca 0xb0407f894f19f6)))) (q (q (q (w 0x23a412185071356 0xd941ef887710ca 0x23dc7308b8f07c2 0x27942dc8241117e) (w 0x16c425388f28a0f 0x22fc1ef887711ee 0x9044f285df0a0e 0x129e44485b91cc2)) (q (w 0x129c4f283e11711 0x22c473082410bbe 0xb1c72e881a8483 0x90c16b44a78582) (w 0xb5e43288e9106e 0x215c44589db1019 0x27941ea82408a0f 0xd362b8834c8483))) (q (q (w 0x1cf22dcc5231801 0x238419c8c7914b2 0x18fc6b68dd28bd3 0x31c2f4473b8476) (w 0x18e46e98e0304f6 0x273a2f4c22d10ee 0x37242f48607073e 0x11fc2428fb70e76)) (q (w 0xea437783bf0782 0x16c42dc8cf70bce 0x9041a6869d13ca 0x33da2dcc9e31cc2) (w 0x27947e485e9979e 0x308473082410d3a 0x3e8428e85e88e77 0x1d1455b83810e76))))) (q (q (q (q (w 0x27941a685b90af2 0xf5473082410d3a 0x5244bf434d93ca 0xc2467d8fa5028a) (w 0x181c15689cf1ee2 0x18dc31e8e551ab6 0x1a741e1856b0d8a 0x300c1ea8b8f0bc6)) (q (w 0xd342f185e10bbe 0xf7473089e50482 0x3f24216424193ca 0x2a121a6c241160a) (w 0x90c4f9442d8d82 0xd36545834c8b73 0x15c42638f17160d 0x1a744b78c068bd3))) (q (q (w 0x1b2c3508a148d83 0x34bc31e82a70d8a 0x2a4c346473b9aa2 0x1cf634f851d0d92) (w 0x11623acc9af0a79 0x1cea3c8c029003a 0x176c54c898f150a 0x34c46a0473b8bae)) (q (w 0x21ce2058e5e8f7f 0x234e0e7890d1bb9 0x74a46bc08103a5 0x11844c4490d80fe) (w 0x20416a896892df 0x276e3048b1492ff 0x124250ac9750bed 0x742549c7731006)))) (q (q (q (w 0x24424f49039206 0x2e2623d840c962b 0x1f642fa84750cc9 0x321223ac4af0f72) (w 0x8b405e4b97825a 0x1b2431e8c129777 0x2342484bcf8d96 0x300e25b80ac9803)) (q (w 0x17ca609c9d91a85 0x388c1fa4c6d92e6 0x32560b581d0990b 0x1fc697ce5103a5) (w 0x3a0c2548ae69a87 0x145c065878095cf 0x24f469a813c8a2f 0x641308cdc9a6b))) (q (q (w 0xae415b80cf00a2 0x1ce438b81d303a2 0x194c65940518636 0x33763538b1884c3) (w 0x2b6a6a8c9d50be9 0x280259bcb37054e 0x1441f94a15942a 0x73a6b6c77d07ea)) (q (w 0x32e080813d0196 0x4060ad8871018d 0x2fa05bc0b70391 0x177c716408f811e) (w 0x7040a980c69afb 0x372e39c81d282a7 0x1cbc48887731479 0x1dcc5b94a3d8e66)))))) (q (q (q (q (q (w 0xfd474983f296e7 0x1cbc3a987730572 0x2340e889530e6a 0x12bc5884ddd8592) (w 0x18ac36f85150646 0x1afc35e85f70be6 0x1ddc3bd891112e6 0xb241b7893d1a6a)) (q (w 0x17dc4ea84908647 0xea437c44af8952 0x1df44fe83f31d42 0xb242fb87c30f7a) (w 0x1d8417f462b8952 0x2ddc56346df8d36 0xedc6f946f98ac2 0x1ccc3888df08ec3))) (q (q (w 0xfc412f83b08f7b 0x1ea429c43b187ea 0x20aa5bbc4e513ab 0x1ea429d4d3583e2) (w 0x35666ac849a9c5b 0x14ea728c2fb1351 0xaa406347e18fc2 0x1a9c36242a98546)) (q (w 0x34a66948ad69cab 0x10ba61ec63f1879 0x2b6c33a86510c7a 0x18f471b442f8ce6) (w 0x1b32596c9c1165a 0x1e445294e378702 0x3a4e44081ce8f23 0x343614680631a19)))) (q (q (q (w 0x2f32644cc891f09 0x6ac1e94f178b92 0x85c6af85fe9eaf 0x3dc60f98e84842f) (w 0x16b42728165157d 0x2de27c2c47b17ee 0x21da7d0c4d5099e 0x3d1c5e1425384a6)) (q (w 0x2c646c386c49e8f 0x25e64bc8dce9b0f 0x2b3a361c6c308b1 0x19445674dcf88ee) (w 0x2826504848e9f57 0x2a645c086a71255 0x17242fc84cd09a6 0x3436686828a89a7))) (q (q (w 0x1e7429e8b830925 0x44c39987350f56 0x5945564b83984e 0x2ab62d38cc308b6) (w 0x3ec632983d10ded 0x276e31f89d713b5 0x19a411d86a90d89 0x28c459b823a9f87)) (q (w 0x33744ed86a9117e 0x30f45f84cdd9632 0x19bc36586c50ca6 0x2fc431f8c5a97e3) (w 0x39ee73d8bf09f93 0x103457889911d31 0x355c6e886c90d4e 0x18f47e48e7b04c2))))) (q (q (q (q (w 0x32f26e8c00b17e2 0x355c76b4cbd88f2 0x3f367e48e7b04c2 0x1a9c1f08cbd0819) (w 0x247e686f30dee 0xb945f8863d1ba2 0x39ec130867305b6 0x11e45804cbd9f92)) (q (w 0x1bdc353840d1ba3 0x32f45f8863d0de6 0x32f67e48e7b04c2 0xf846fc81931f81) (w 0x14741ef842f1b8a 0x263c328866b19ee 0x2f9c6b58b2d171e 0xc9c11c8bf10c7a))) (q (q (w 0x32f435486c9065e 0x270437a41939dae 0x2e3c4c78cf6885f 0x10bc0c98e350e7a) (w 0x3a24364832f06e6 0x18f431f8cbd0d52 0x2704629419397e2 0x1b6444c473d881a)) (q (w 0x17d46e48b2d91a2 0x22c41f8877b12e6 0x128c5c083a9128e 0x132c26384bd0986) (w 0x194c7e144bd8326 0x28c225ec193097a 0x64c25e835b1d7e 0x130c3298d60897b)))) (q (q (q (w 0x2e3c5304b818476 0x2e02530c4c31462 0x2ada25ec193097a 0x64c25e8a310d4e) (w 0x225e4698896897b 0x1aa4469c32f0d91 0x225e78388969703 0x1aa444b892b1ad5)) (q (w 0x128c2fa87c30e72 0x3fc53d8880912f 0x29ec44b88e094f7 0x1b2428e838106e6) (w 0x2e04530842f0dea 0x12f435488651462 0x132c26389470986 0x194c37843738326))) (q (q (w 0xcbc55b85b10476 0x16c472186f50d92 0x225e49586f0897b 0xdce0c984bd06e5) (w 0x12f631f84e10d99 0x1bb425e88d30475 0x30fc51844bd8dde 0x12f625e83c11dae)) (q (w 0x130c721892b1ac1 0x390c44b44bd897a 0x2b2445644bd897a 0x1469244e198f2) (w 0x337425e8192912f 0x17d225ec8bf0327 0x7cc4d348d38b62 0x15744a4492b8206))))))) (q (q (q (q (q (q (w 0x21470f81ce94c3 0x7cc7cc408583da 0x2e0673188a694f7 0x21da5f8c4cb0ce5) (w 0x326c2be4c3f87be 0x47c4b8457d9b16 0x16dc2f949718072 0x314e3b9893c8b6f)) (q (w 0x134603984d1018d 0x1afc1fa865f0bed 0x1cbc48887730f72 0xb422c4cbd8e66) (w 0x349629580fc99bb 0x1cbc3b98c9d12d1 0x30741464c9d83a6 0x387e30a86c49bf3))) (q (q (w 0xb2449e808d1925 0x390e5ee87449927 0x9ac221850f0535 0x1d5c33285f50156) (w 0x12dc23a8c031552 0x1f643aa89730e3e 0x9ae16582b9123a 0x127424f8461196d)) (q (w 0x12dc2fa429b897e 0x1c7e2c18fa288eb 0x1b6a3abce33131e 0x12a42fb46db9b82) (w 0x8e43548d5a9807 0x39ee6b886ac996f 0x162a3e8c2670fa1 0x8742be4ebf8a46)))) (q (q (q (w 0xb0431289168afb 0x376a48bc6730cde 0x1aa46b584830cd6 0x26424f4d6b97ce) (w 0x74c0878dc09bb7 0x1c6c7534f0783a2 0x3e665ec86768e37 0x3e8e34283a50b55)) (q (w 0x2ede1d38bb70b59 0x14742d080eb0a01 0x19c44fd8e409f83 0x275c34682750a36) (w 0x390634e863f1ba6 0x7427e1ca8b0bf9 0x13fc5b74fc980f6 0x3f365fe85af1596))) (q (q (w 0x2943468529097d 0x1684005818701d2 0x29624c84a11f9a 0x364429483a50d19) (w 0x9c56585d3081a 0x3f342d080a50142 0x29624c847f0942 0x1d5438a8c2710c9)) (q (w 0x3b6e76d82b89f9b 0x3f340f381611bbd 0x8f412b826f1db6 0x4e426184511596) (w 0x29bc5fe88771196 0x16c4448871130a 0x14004809d0122 0x128403d8499014a))))) (q (q (q (q (w 0x1341b08742814b 0x221a7e6c24307ea 0x2b8a51dc88d1476 0x1a6a571c7730fde) (w 0x143433d8ba90da2 0x3f3e3f587a70a6a 0x1e5a7e8cb2f032d 0x100c274804f0026)) (q (w 0x200c3d480d30a6a 0x104c2fb87b90db2 0xb341688fac8027 0x1d02027c3f307e2) (w 0x30aa069c4b1096a 0xb3624e849f088e 0xb462d38d690b55 0x22aa201c90507e1))) (q (q (w 0x7b445844e99f22 0xd944484797909e 0x2b8470d49059146 0x347a7c8c4631ad3) (w 0x17ea68fc4c90b06 0x3e442648d1f1a56 0x347c2308d689a3f 0x38cc38f8a749a3f)) (q (w 0x26347304a759c36 0x22844564a7594ea 0x2b661558ad89143 0x27e611a865313f1) (w 0x13ba15ac2c90569 0x142629d853d0a12 0x289a695c2ad0ded 0xfca6b4c953072e)))) (q (q (q (w 0xe541ce8f919206 0x1e27d6c08d1ad2 0xf406280c700a6 0x12dc5a181d09fa7) (w 0xfc1164b4380fe 0x270403c80c30182 0x3eb2116c5c90baa 0x11dc22f4fd58592)) (q (w 0x3f5e56e853888bf 0x358a7ecc03b02bd 0x285c26d4d638432 0x39c070815e89b7) (w 0x2f741c489650a06 0x190c20484070086 0x3f6e6b687c2942f 0x3f7604682c909c6))) (q (q (w 0x3f7e1b18103121d 0x17fa4a9c07f12a5 0x25327f0c5df043a 0x199255dc3651576) (w 0x7cc6394d799af2 0x25a419f89d09fc7 0x3f8e1b18fe2867f 0x5640ae845514f1)) (q (w 0x3f960838e0694f3 0x17dc21b871b0065 0xae424880ad0bea 0x2474401871d12e6) (w 0x12ac3b987790ef6 0x12a41648c848067 0x2de05d80b68e37 0x1b1c3538a870d95)))))) (q (q (q (q (q (w 0x299e25f8a668177 0xd1a543c07f13e5 0x24327f3c10306c6 0x26545004fe983ee) (w 0x1af24cac2c700fe 0x3fae595855b0cfa 0x31a5ffc45b17fd 0x1d646134fed844a)) (q (w 0x21c471d47598226 0x25fe0fb897e9c77 0x20cc43081f31141 0x104427348a191b2) (w 0x176c1e08d228823 0x22cc47e83f291b3 0x348e6bb886091fb 0x276674189d91bd9))) (q (q (w 0x296652c8daf11c5 0x35de44d86d311e1 0xe2a468c6d911a1 0x1a7c5a08e130afe) (w 0x195611a82390caa 0x18ba59bcb65166d 0x1ec6e54b418876 0x27ec54c858a96cb)) (q (w 0x384c7568adb0a4a 0x372e083853a9b5f 0x11dc24f4ead8aba 0x27cc4304fef8942) (w 0x2c6a43ac8e310ea 0x263a017c25b005e 0x261c79185ff18d2 0x139455f425b898e)))) (q (q (q (w 0x2c6e79a885c930f 0x219479acf891161 0x3fce49e88f29fe3 0x17245428e111e2d) (w 0x17446074e11881a 0x245648a893c981f 0x293c567851f1799 0x3fd651e8bf4949f)) (q (w 0xc327fbca3d1619 0x27ec6b74ff98652 0x156c7fb4ffb881a 0x15e46074ff786ca) (w 0x3a6445f84bd17ba 0x248a25ec6cf16ce 0x2e743794ffd8ab6 0x24f2356ce7b0d5a))) (q (q (w 0x3d245bc4b9d99fa 0x111c5eb4cfd9382 0xe9a5ebcce10c6e 0x1e52144c3c10512) (w 0x143c2df855916e2 0x12a427185f70cce 0x143e3f187c30f3e 0x199c3128e551e8d)) (q (w 0x3a642e485f90946 0x5a420847958d9e 0x414563853b0a72 0x11bc22d8837082a) (w 0x154c542857b0b0a 0x1cbc28788e10f2a 0xf0c1f9884f0ee6 0x3a443678e990752))))) (q (q (q (q (w 0x122429888f51dae 0x1ad43f187b10f3e 0x1bdc7a18e108823 0x35e427144158b92) (w 0x1a9c20a88e10952 0x3a6447984111ab6 0x1f8c3e185310d9e 0x12ac740881a8823)) (q (w 0x31746c4450f8946 0x17da3cac63f0aa6 0x14c42f687950a1e 0x134a287c63f0f86) (w 0x3a6436784cd150a 0x134c21685f889a7 0x104428788e10b92 0x1b3c74c823b04ba))) (q (q (w 0x2ad435384148823 0x1024353842e882b 0x16c427188f2885b 0x206a269c6f5180a) (w 0x12ac31e867705ca 0x138c2fa88f30946 0x138e2d889c10dd2 0x193c3298b0911e5)) (q (w 0x238426984e30dee 0x1b3c74c83c1082a 0x1f8c3e185311dae 0x20dc2a98e3689a7) (w 0x18f44708ab30be6 0x32dc20a85b11382 0x10441df8be70d52 0x3b5c3678e9909a6)))) (q (q (q (w 0x17ca208c7c30a62 0x143e2d884d38ab6 0x2ad437a86a991c2 0x23ca3cac6cf1d32) (w 0x17cc25485b1149e 0x1b3c74c855b0bee 0x23dc3e184890a62 0x1bdc5278f449613)) (q (w 0x1e5458488e10b92 0x122429886cf1d32 0x1aba527c8f70f86 0x122474c833710e6) (w 0x21ce76b86cf077e 0x10dc034832d1c39 0x59406784910222 0x20446b80ad0156))) (q (q (w 0x128c26c881b1672 0x2b3c27b851b0bf2 0x1bc47a18f171522 0x14c43678e990b92) (w 0x139c29a40698912 0x2a3c043808b0916 0x17dc2f984a51d4e 0x1a447082870ab6)) (q (w 0x1de4397871d10e6 0xf0c1f9884f0ee6 0x1e7c76b86cf0752 0x104447b87c30f62) (w 0x236472f406991ea 0x8e447086af0b92 0x1a43ca8a4f1612 0x1b3c74c841111ee)))))))))) (q (q (q (q (q (q (w 0x1a63e184891dae 0x35b2043c55b0bed 0x3e6440d40ad811a 0x33e16482c711e6) (w 0x1034661851b1e15 0x264401c8031083a 0x10242788cc2850f 0x172409b88e0865b)) (q (w 0xf7c76b41378b62 0x357c2678c7e8823 0x17e41f0822b0992 0x3c4c2b388e10bfa) (w 0xea409d8e99026e 0x3b5c1e183bd1162 0x3e8209bc5530d9e 0x17e41f0822b09b2))) (q (q (w 0x22fa245c5c90bfa 0x1ec47484e78536 0x74c1218e831036 0x21947f381031bfe) (w 0x23dc55b86a707c2 0x8ec74c8553026e 0x21dc4cf83bf0782 0xfc43b9872f0822)) (q (w 0xea476a888906c6 0x213c1de88b103fe 0x4de3678ed70786 0x29ec08181a30279) (w 0x1ddc39283e110ca 0x3b54444836307e2 0xef445881ff0752 0x1b3c76b83c3109e)))) (q (q (q (w 0x3a1445f44f7826e 0x15ec43284611196 0x122c1f08a850ae2 0x3a6427b85f311c2) (w 0x21dc3bd89730276 0xfc43b9872f0822 0xea476a888906c6 0x213c1de88b103fe)) (q (w 0x4dc3678ed70786 0x122e30e88e88277 0x18944a6823d0486 0x23dc56a86bf0cfa) (w 0x104443b81370276 0x1dcc3bb899f1222 0x18241b181ff07e2 0x213c1de88b10752))) (q (q (w 0x22243678ed70786 0x122a09bc8f51daa 0x1afc11e82430c4a 0x1ddc4cf8911129a) (w 0x2b541f8867d0ee6 0x213c1d4860903da 0x3b5444483650786 0x1b3c1de88b111ea)) (q (w 0xf84432413b9dae 0x3b5c43b813b0917 0x4ee76b88f707be 0x44c04682c112d1) (w 0xf8423b88650cee 0x15fc19b86eb1786 0x3a6436586c717ba 0x22241de88b10752))))) (q (q (q (q (w 0x232c25e88771daa 0x8ec1c4863f12ca 0x3b5c36783bf0782 0x4ec27bc137106e) (w 0x22c41e1884f040e 0x104476b86cf077a 0x3c1c74580848af7 0x21942598ea70e82)) (q (w 0x1cbc4b983e10bee 0x1dcc3bd85bd0b7e 0x23cc1648df3154e 0x81c20888770af6) (w 0x213c1de88b10752 0x22243678ed70786 0x1fc7dc457b9daa 0x219461f867d858e))) (q (q (w 0x206c47481e7042a 0x16143ab8c5f0bfa 0x4ec2bd88e10b92 0xef445883a91d32) (w 0x1b3c1df83c10476 0x20dc76a88891dae 0x104c5c1413b826e 0x1e2c25885f48af7)) (q (w 0x1cbc4b98f071d4e 0x158c1f887730ef6 0x206a258c3650aca 0x80c47087958eae) (w 0xc92439c84f040e 0x2ac14a819f0d2e 0x1cbc38e88f703a2 0x1dcc3bb877918be)))) (q (q (q (w 0x289c19f834111d2 0x1fc33e83f313a2 0x206c43282c70b2e 0x17e43ab83e10946) (w 0x97442783a90b92 0x104443b8ed51112 0x20dc09d855310e6 0xefc1e0823b026e)) (q (w 0x3b5c1e183bd1162 0x2ae74c86cf11ea 0x213c245807f0961 0x2ac470841110ee) (w 0x4ec4398ed51112 0xea41e18137106e 0x3b5c36783bd1162 0x1e439585f4833f))) (q (q (w 0x22fc23785bf126a 0x1ec04680ff0e82 0x7440e780850016 0x213c0b2818d031e) (w 0x104443b8ed51112 0xf0c1de88b110e6 0xf0411d803d1d32 0x20dc76b86cf077e)) (q (w 0x3c1c3c54079826e 0x22fc0468c01094a 0x2224427840f1a0e 0x21cc20888771daa) (w 0xef44588137106e 0x3a643678ed70786 0x22fc7a0898a852b 0x153c07f81211d06)))))) (q (q (q (q (w 0x1e419682950a8e 0x67c40d83e110ca 0x1dec397880312e6 0x158c1f888cb0ee6) (w 0xea41b2855b0aca 0x238443b8ed51112 0x154c43984110156 0x22c409b88370276)) (q (w 0x1b3c76b83c3077a 0x48474640799d32 0x3d34005822f01fa 0xcdc06d8cfd07c2) (w 0x13dc608864304fe 0x104405589650e6e 0xf0c1de88b110e6 0x23dc62f83891d32))) (q (q (w 0xefc1e0823b00f2 0x4dc41b8ed70d9e 0x330a0cfc13b0aa6 0x3f40c680e11cee) (w 0x1a9c7178b7881c3 0xa56204840b0b9a 0x3a340ae83e1045d 0x23464e43258712)) (q (w 0x303c4328783117e 0xea420683e108de 0x15542ac88771112 0xc9407f88e11196) (w 0xe240cf829501c2 0x1044055807911ee 0x4ec2a988b110e6 0x8ec76a8137106e)))) (q (q (q (w 0xef41e183bf0782 0xcfe74c86cf1dae 0x119c25f8cdd0015 0x2f0c5e68a4b045e) (w 0x1b3406d833707c2 0x101c3218a170086 0xa540708325067e 0x1e447b8389033e)) (q (w 0x20dc09d85530156 0xefc1e0823b026e 0x1b3c76b83c3077a 0x244454640799d32) (w 0x2b1c33d80ab8e66 0x20dc789836f16c2 0x62c432816511ea 0x3864658e991dae))) (q (q (w 0x4de09e81a507e1 0x3c8c2928aa31e3d 0x3fd447b413b8bfa 0x15c40cfc8371912) (w 0x222436785530ae6 0x7b40b283e91daa 0x62c4328185109e 0x31fa0d2ce991dae)) (q (w 0x2b3a14acd5f0992 0x1032192c549084a 0x48419284f11f4a 0x2c3c2fc82950456) (w 0x6140c583e9034a 0x1bdc0c6818f0016 0x1e437a813b1dae 0x9dce990d9e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(9,18943588268311194510422012578471608343),(13,846849518089030855946956030024),(16,72846304000435343800713398),(23,8486439136440018600103),(25,53337240920210338663359914222584733710),(32,4888595568657767060404891605606545),(35,109412682498185),(38,91284893901607603404111910),(39,117277610963797497126060049),(40,1072074512243033464183229505550),(52,1069653337164744531511286693919),(58,39216363952735839507381492535377657994),(59,544755279439118145865691332752),(60,1982653),(66,7890565457170044954704782051983375),(67,12987052816778589241376),(71,62870046294216918973907080),(77,1013423729169260689),(82,4929197528786737898674918973161646),(83,927837191354318991),(84,963870386419859607),(85,10588976097641707798553),(86,130869134851607621483626527),(91,66498631664601462463430801),(93,9335174025161289031864),(101,708186330525489717430808944659),(103,71335183601373204927881263),(105,1747449987371507729),(109,534854176828936409132123234440),(110,134700644655253),(111,116560246309013),(112,73147907991290126004658208),(128,4482848325663525781442146834940040),(149,9150666050926625734753),(152,1008911879848984609),(153,55616823422433217888854151),(155,53174799136369103457312189370161373206),(157,8929237562552290074689),(169,36558171682005433899783182154179158156),(188,27202970889757340920266758),(190,102814874558598),(201,76473745654660274002067534),(202,981886983952629915),(203,123709286916303),(207,23112760232179908245464910910424508283505854357530),(221,121508719665298),(237,1013430876934234263),(244,864778000343957537),(256,711654513232846881),(261,1499166),(267,1013430876665798801),(271,66498041368780108440174737),(278,2821345113618317567953172514638161029096390794),(281,222104838832168),(288,1094496220117393614),(292,1085494517078286505),(297,1044962122311065646),(300,1035929631336022183),(301,1139543211977072800),(304,1139543210836074669),(305,1139544312226996437),(309,279803767248294670625837031438),(312,1139544310817661106),(322,9150620989088540336225),(323,344402147139288738070549533526488022892679),(324,9334894772295497367691),(327,1523827),(332,386576056749472643801173466243810168381466),(333,8523382166934332252302),(335,139104596893867),(340,7674696810111240904840),(343,37478951172067865624117276),(346,11142342363015744405542),(358,995414828620832910),(360,66499000698567076326113426),(363,569500176249315717874280947744),(378,1080969475564880016),(379,7084382990303170535576),(398,1013428126947156118),(399,7626493056676983223126425174900808),(401,20106885910745437444639725447406624790),(404,139102986346675),(405,1080959577744744497),(406,1139531116678127770),(412,1080969473349263407),(422,69521536658088626178605256),(441,76473745654660274002067614),(447,9187577554022981533865),(455,1116998273120706712),(470,1134992872366907451),(472,123624471534788698534371360),(476,3579078225696647274521),(482,106115557032093),(484,869295894763380881),(513,19647258430245742634549270),(514,216059672625224),(520,1982639),(522,76473745659168822237249724),(534,1139547609620979900),(535,1139544860841803964),(544,1080987069898670224),(559,7564079388915934544008),(564,121510666289355),(570,12987016787981905428497),(579,130302598029450),(581,1531934),(587,66196621656182437750923407),(595,8892371085547207532591),(598,105563586043937),(599,34155733468823776454246414),(606,1121529364296704078),(607,116562259992721),(616,72845344589573134576918664),(617,12987052816778924843040),(621,594276508710496062912792690845),(624,8265006121922442952737),(625,58491163880734216705402806255907102752),(627,8523382166930171478094),(628,8043645194137707954209),(630,1085487920612253835),(643,4868228962808583673061341435002906),(644,846853145309220564801958363154),(647,12987503189936136970272),(651,28110329535413350150782982),(663,73752592536779443454320793),(693,136903762043084),(695,1139534415615697111),(701,4462672361673624434188937089769486),(702,132506251927705),(710,1117015867454570648),(712,1013430876330262673),(713,74961665925842512922214550),(715,2398346971400487747601),(717,222846738377532443350045777935),(731,12987070831177367224352),(732,255032272593907155633241767950),(737,37480131907821365445066780),(745,121510733349021),(748,9187491980133442781341),(754,41875225666782005104206695762565955729),(756,75264524637605818181296335),(760,131945757810735),(775,1042418959786412277015595376678),(776,108202698242195238399959087),(788,13208413748962376736809),(789,42041784819369028507202486142413168672),(791,36271648864101102483046444),(804,9187577558973267247304),(810,616567590700032046229385224337),(816,34156139369260888915304480),(822,15906513073),(830,255035295351214087018631127057),(839,9335147000265996673211),(842,13872496542212319518776),(852,12987516755712211083296),(854,5132063721132078088643744392986760),(856,136901614297260),(859,108203325431494843432378406),(864,76473745663681218024767700),(865,616568194240501072015941640328),(871,2064626),(874,1008911880251736097),(875,56825306493165181198278796),(877,307043587449308484196945321990),(879,307044495029234019142147137554),(892,4888575734109611359928573638164505),(894,213856219643910),(895,8486466158039661658246),(896,216055242899462),(897,216057524879400),(898,14206428078128464511811598),(899,213308745809960),(900,34456525915544702910005266),(901,222652312666118),(902,224851335921670),(903,224853617901608),(904,3449143),(905,34155991687204313848217632),(906,3514655),(907,3547439),(908,1085494518957547689),(909,5131915129334377348525698933186592),(911,123708548259985),(912,3318037),(914,3449113),(915,3514649),(916,3547417),(917,6493907013966452818001),(918,3416349),(919,3383583),(923,1121530462063755417),(924,3547423),(925,9335174031211086225629),(926,9335038901779036364947),(927,3187015),(928,213310893555784),(929,164380478373928),(930,1139547611231617208),(933,3350823),(934,1040449725516931207),(935,945838393240854617),(937,3481903),(939,139103321661585),(940,26297162157928485549760526),(941,3186995),(943,1819518576525467666),(944,96718677764131256539545629),(945,3285347),(946,2892087),(947,29319845682366284873023505),(950,3547447),(951,9150548930945954291766),(952,136355885244595),(958,3547457),(959,3318087),(960,3099395317538511470598),(961,222656742391880),(962,1824024375511933004),(963,220457719136328),(964,76171477306276165937881288),(965,224306009833544),(966,102266997989527),(968,72846340893923491622494343),(970,139103321661456),(971,105563585519647),(972,34156139369251542462447686),(974,3481935),(977,3187027),(980,3383639),(981,3449175),(983,3514711),(986,1103480874954039442),(987,1950094376806252576),(990,10588822942266880737311),(991,34230825868731988208249214549339930655),(992,34156139261156903793066016),(994,34456525915544701768908806),(996,3383655),(997,2941263),(998,3481959),(1000,33853797224871843798065196),(1003,990912328303370379),(1005,36574175493949131160223792),(1006,64987289904618694272794760),(1007,4464634531228745654297),(1008,1400667868462891030),(1014,8486488679886492393677),(1016,36574286124867380446691360),(1017,36573289955642605348159528),(1021,86441553801710807428620317),(1022,76473708761179823231574216),(1023,133605831188693),(1024,9298276030114096889970),(1025,3383631),(1029,9335147007962980720844),(1041,702645109115854879),(1047,963870386016215063),(1062,8486340030308973068315),(1065,9150404801458388541468),(1066,9297870667660967288857),(1076,126456320942227),(1079,6715398548333900587023),(1080,14832836817),(1082,326708294157513406181957256344753058005006),(1084,136355885326525),(1088,963870386419859479),(1098,9150593984536695742522),(1099,8043712773423704948871),(1104,1008911880251703329),(1108,8486466149785069477952),(1116,119860593377358),(1123,1117015867252736089),(1124,8486466127797655748697),(1126,9150666047630171045977),(1127,8302021236950171861131),(1128,123159932829755),(1129,1585388571379499040),(1131,10551893412126692392977),(1134,16913219770),(1142,123158187483167),(1143,9150620988537844391975),(1150,792357796324581029851909455904),(1152,113813011112078),(1153,1445673074652561422),(1154,9150449853946866901047),(1155,9150621011627119288416),(1156,3088695),(1157,871584749913088801011032358944),(1158,10551749296938616537105),(1159,19647110820264355939139598),(1160,3449209),(1161,3088705),(1162,299616552525263421529146122272),(1163,596758433233301089616807788576),(1164,1292599621294161976),(1165,119311441690777),(1166,3383599),(1167,36574286124865180886564896),(1168,12986944725439260139551),(1169,13872496542763753201752),(1170,2892063),(1171,1589788262728384526),(1172,1117024664621293736),(1173,2398324453952576544793),(1174,9150666051479267770566),(1175,972895730972352647),(1176,119311240405195),(1177,977397681265098894),(1179,990912328638808198),(1180,63174011941252126548869255),(1181,11142297321521979711530),(1182,11806425149669892284448),(1183,1022417731935420554),(1184,114363101405199),(1185,954876934013632657),(1186,968386083359498375),(1187,1008911880251637793),(1188,542278793642921171429886263318),(1189,1094477525801844870),(1190,11437526296992653131814),(1191,118211527385238),(1192,8892366588004559020166),(1193,14508844018487257410519057),(1194,18438295676613867996438542),(1195,10551974489564368805902),(1196,837771247731761298),(1197,220455571390504),(1198,8154325639884241059904),(1199,76472675527300427052957836),(1200,1040449725315334286),(1201,1013430877135569050),(1202,1121523864993988761),(1203,1139547611231568050),(1204,19647258394216945615552526),(1205,106115288629401),(1206,1013424278857834649),(1207,8523382168583667310797),(1208,6752269527285920596103),(1209,3514721),(1210,2892097),(1211,1445708812874547232),(1212,1139543211977146528),(1213,9335174031209676677288),(1214,707150362641645626),(1215,34155069282443883503075345),(1216,10551974491763392094230),(1217,3099395317540793450536),(1218,1013431426891784399),(1219,63774084003459423694700566),(1220,1040449725382910154),(1222,1139534414675706009),(1223,139103322218696),(1224,1139531116141191322),(1225,1094495120471548102),(1226,19647110815764054913835025),(1227,113810124980367),(1228,1013430876330262681),(1229,986406526565703831),(1230,120407194820742),(1231,3383607),(1232,36574286156372784414244886),(1233,1445722008624758840),(1234,2629943),(1235,19647073926779507122053142),(1236,26296202859679909463449626),(1237,195611453197918226425913270294),(1238,76472860111866094232944800),(1239,2810143),(1240,1292581477405999126),(1241,12655011433898922795096),(1242,2547999),(1243,1135043461982617789),(1244,1292563332980850710),(1245,7896026205551691227270),(1246,1950085030084919310),(1247,2810191),(1248,139103053766856),(1249,9150593984536427307062),(1250,2892119),(1251,9150593972441799458873),(1252,105565666418721),(1253,986403780940742794),(1254,986402131471908998),(1255,1139547611231699122),(1256,19647258394225192422604814),(1257,986375739971551366),(1258,1860035030454779926),(1259,1139547611231748312),(1260,23879015370789649801011222),(1261,9335174030110903435433),(1262,1139543210634641553),(1263,62871780463815627174445190),(1264,26599578080260235488075790),(1265,1786031),(1266,1786042),(1267,8855450582408893153424),(1268,990912328639307915),(1269,1139531116342124698),(1270,138548934615101),(1271,13208413754460270542886),(1272,66196252509633430609363084),(1273,14508844000472858901004302),(1274,72846340956976084891861126),(1275,132505111175335),(1276,9335169526511208628397),(1277,132505715417264),(1278,3481969),(1279,1040445877024571527),(1280,11806208971939372072977),(1281,8043712772873949134986),(1282,138554371612844),(1283,1135039612819316912),(1284,24181431311140196295327758),(1285,1116998273120780461),(1286,64987400504012844940984455),(1287,7933045819780329840790),(1288,65289669010057027776749704),(1289,113812742193233),(1290,240186966941167111731060932625),(1292,1918659564040838266886),(1293,6862832853051513225232),(1294,13872496542762679066649),(1295,455616342022563348727372857480),(1296,455612715245090992391564951686),(1297,105561236906039),(1298,136352327213111),(1299,19647258394225192691040270),(1300,936862532081139847),(1301,4464580488031405129753),(1302,1441255788969918496),(1303,1116998270905163831),(1304,132505379938511),(1305,85222285721734),(1306,13872496542762075086873),(1307,108202661326189092844003375),(1308,11806461178466844147744),(1309,931005871429744064899861381174),(1310,710654055225011279457386168352),(1311,7084261359569871495198),(1312,1139531116342493384),(1313,109411541598346),(1314,1117027414004408500),(1315,1445686270402904086),(1316,19647258430258388293386262),(1318,139104060407989),(1320,1103514963975757970),(1321,1085481323139809415),(1322,1103514961828012178),(1323,1085497268072218825),(1324,1080987069696835665),(1325,34457706651298202730954770),(1326,1085491220020134095),(1327,1139544860908855483),(1328,542278793642921170876439404566),(1329,11438017184404234190895),(1330,1499182),(1331,8523350638987758936206),(1332,8966131047950527881366),(1333,69521315270132644193656966),(1334,7969961830324536705174),(1335,1094495120404332698),(1336,3449191),(1337,1040449725315760270),(1338,1013423726350508177),(1339,118211594215559),(1340,66800678634040638034854036),(1341,2398346975798534291481),(1342,9150670557827942711496),(1343,139102785249468),(1344,123709622509772),(1345,968389382498336903),(1346,136904298930380),(1347,14508844000472858901004305),(1348,8154433776310325674119),(1349,123709890977992),(1350,13872496542762007986201),(1351,123623216985036756825120782),(1352,1139544862251253964),(1353,1445699466153213966),(1354,58337054090517623562469515),(1355,8302003221998886633617),(1356,132506252378321),(1357,11437787536558037327910),(1358,123709555318944),(1359,9150598488137598763160),(1360,123709823721632),(1362,119310837670039),(1363,29319845722916825407553568),(1364,12987016787981636993041),(1365,1094495120471548054),(1366,42041298039091981039655947453574930446),(1367,1094498968963555482),(1368,1013430326775750810),(1369,12986944727638752886809),(1370,1139544861244612796),(1371,136905573990569),(1372,118211594494102),(1373,36572404367797585294180384),(1374,4316799350066922192914),(1375,26599578134303431016529942),(1376,1085484072322023622),(1377,120410617782426),(1378,6973675491067398676618),(1380,1008889889078911009),(1381,127007620407462),(1382,139104597278893),(1383,990912328639299788),(1384,16926990841650492131688462),(1385,8523377664984039940300),(1386,36574286084320138514333728),(1387,981899081869263046),(1388,15906611389),(1389,1121528813870252208),(1390,1544788004408262688),(1391,29319698144468883111936022),(1392,123709622419609),(1393,1020135437826175646525613670425),(1394,1135039612819579088),(1395,279803768576604364068803043350),(1396,10551803340134145040406),(1397,711654513233231905),(1398,1040449725517127830),(1399,62871780463815627778539664),(1400,114363102093451),(1401,29319698112917294823981078),(1402,26599578080260235488083990),(1403,26599578080272879938953242),(1404,1085494518957400233),(1405,114363102445583),(1406,55616491349509745386070151),(1407,118761685926023),(1408,114363102478471),(1409,1085491219147604103),(1410,8486475169637500305608),(1411,8486479672687237652682),(1412,1069655156383379185081332129824),(1413,1121520017039089872),(1414,10551929453568162258970),(1415,130307229155533),(1416,37481017459623294560436276),(1417,15975389310328250949664),(1418,936862535235281035),(1419,1040455772629557383),(1420,1121530463808970968),(1421,7600770210677578539041),(1422,1040455772696862855),(1423,1139547611231781084),(1424,9298276039463033012434),(1425,36574286156395326617550880),(1426,75264118786712700272099528),(1427,864776900026572833),(1428,986403780672577675),(1429,11437373169657520209951),(1430,123159933567072),(1431,1139544312227045589),(1432,132506990280809),(1433,1139544861982859464),(1434,1040450275608510671),(1435,9187573055923462873261),(1437,96718234826095207838384153),(1438,1135039612819472588),(1439,1094495670428459155),(1440,36271648864106050285371436),(1441,2292179709579346624818027962777617),(1442,1085491220019650705),(1443,123708816728209),(1444,95669055742095),(1445,1445722007819452472),(1446,299615645461891771489036132384),(1447,596758433233301074223644999712),(1448,981886983818403975),(1449,1139540462862344379),(1450,1139531665762771132),(1451,5132046386646391757549858316468368),(1452,118209782145162),(1453,1040449724778430602),(1454,120960977158227),(1455,9187573047126564462797),(1456,26599578134303431016529945),(1457,1445708812874612768),(1458,1950137255880548374),(1459,139104932995265),(1460,1139531116543705242),(1461,1139544860908806301),(1462,12618009843415447429145),(1463,91819019985034),(1465,1020139065046356348182167224352),(1466,849303339624973870246088081440),(1467,1860102650487037974),(1468,9335174029560409325768),(1469,708168201471936029885886365727),(1470,120960977551387),(1471,120960976511003),(1472,9150512907648506642489),(1474,118211594018951),(1475,1139544311555858642),(1476,130306356633800),(1477,131956026589296),(1478,972895731106177177),(1479,139103053611165),(1480,132503232192657),(1481,1139544860908757149),(1482,1085494518957662409),(1483,972895730905047175),(1484,132506990485680),(1485,279798327561762279809043578897),(1486,279794095989347741577211330592),(1487,1441249191900151840),(1488,1139544311555875029),(1489,1044962120432017577),(1490,1139544311555596466),(1491,1135039612752437449),(1492,846853145309220565352855535686),(1493,116008611299462),(1494,131957301805227),(1495,8892371093253520957623),(1496,213864339881990),(1497,127008761258150),(1498,1139540462862295195),(1499,544759812911009264616252735642),(1500,130305752416427),(1501,37222278540424197716425408041853223048),(1502,1040450275608092807),(1503,29319845686869884500394006),(1504,118207768879242),(1506,1085491220020101280),(1507,1085491220020125856),(1508,1089990971021205705),(1509,8117553794013985980554),(1511,9187564034978970435768),(1512,37481017459623292949594152),(1513,8560329705972183711912),(1514,1139544862318362829),(1515,75264155684696748857868422),(1516,132505379938449),(1517,1121523315976560841),(1518,136903761952921),(1519,708168201471382084932696539167),(1520,103916265373864),(1521,1121523865061171353),(1522,1094495670428213395),(1524,14462706746241732370438),(1525,3579060207452397232153),(1526,127008761233513),(1527,65288746528717261354746001),(1528,1085497266461343889),(1529,9335174031210750632136),(1530,10551785325185745502233),(1531,130306826453197),(1532,9335174031209609765079),(1533,53199119357155448965939336),(1534,986403230916870298),(1535,120402764980251),(1536,12322785372643577421855),(1537,12987016787981637378080),(1538,1139544862318100653),(1539,76473745663681218024734920),(1540,76473745663681217957617864),(1541,130304812982440),(1542,1044962122311327951),(1545,10588940058398791647246),(1546,932325396946477190),(1547,113809252556943),(1548,1139547611365736648),(1549,986399382491603083),(1550,114363102224523),(1551,139101174472872),(1552,1008927827197239452),(1553,1842034374364004401),(1554,123624471480745503006031904),(1555,10551929453568162258958),(1556,819750800968704143),(1557,121510599155912),(1558,990912328639078547),(1559,1094493471136735379),(1560,1121529913046376658),(1561,1094495119531794579),(1562,1135039612819472587),(1563,9187564043225576104141),(1564,9298280541962209190092),(1565,1139544311555907797),(1566,1121528812326559913),(1567,1531950),(1568,1117015867454570701),(1569,9150634522432981614804),(1570,8043748804420351656137),(1571,851282596369686674),(1572,133604757094517),(1573,121510196502728),(1574,8117414157133615882380),(1575,34155991763778153507848224),(1576,113808983597127),(1577,15200626059232449781792),(1578,1044962121035997319),(1579,1040449725315375251),(1580,614091710584567810178229362838),(1581,1139543212782157992),(1583,1121523315305160857),(1584,130306356682952),(1585,614092315158198623128081989830),(1586,34155991763778151293124625),(1587,936862535436583047),(1588,119861331747017),(1589,1040451924875403399),(1590,1932097572630626336),(1591,111611974123661),(1592,4381461043096104420541146531512456),(1593,16926990841650492131713038),(1594,1139544311153000629),(1595,8892375600151817486536),(1596,702645114417979425),(1597,8117553800061904339148),(1598,1121520016837714127),(1600,9335137992516986142927),(1601,97318457401482),(1602,5131915129334377353029298560565280),(1603,4612122915974116933661),(1604,1116998272919207993),(1605,8080624277618901082254),(1606,977397131509285006),(1607,968387729405624455),(1608,102266796220470),(1609,279798327561762288056119066655),(1610,10551803340134145040398),(1611,1842004685268148230),(1612,1747432393037717551),(1613,123709890822301),(1615,557138609431271579060576419984),(1616,133605831155925),(1617,932356186829086859),(1618,981904030141407378),(1619,12654903332112488210463),(1620,120960977551507),(1621,614086269680446730454357508248),(1622,34155733468823776722681870),(1623,139102986313901),(1624,1121529913046163637),(1625,1085497266528559277),(1626,10551947455322220896270),(1627,1139547611030061237),(1628,76473081472792229632860314),(1629,1008893188419747873),(1630,710614156725252678529719926816),(1631,7933036814230610911367),(1632,968388282986668167),(1633,1139531116342476954),(1634,1085481323207401670),(1635,1657454962584191024),(1636,571996609764109550677863374870),(1637,1094498968963309715),(1638,9335169526511208620205),(1639,11806461178465904492561),(1640,8265082710607321956496),(1641,98416425255046),(1642,73450582442805770187129014),(1643,130304208887976),(1644,1094498968963571890),(1645,1094498968963571893),(1647,73450582456316567458594962),(1648,8523413684433464967302),(1649,968391031765778567),(1650,67707557569739948162424879),(1651,1040450824424702118),(1652,986406529988247702),(1653,1040455773166624934),(1654,986403230916862106),(1655,986402131404865678),(1656,76472638611294281631244428),(1657,73450766923757856256327884),(1658,69823804979453883109982342),(1659,76473561110659443088392348),(1660,1044962121573064870),(1661,128107534688406),(1663,1441257437901815840),(1664,127008760782983),(1665,9298023790046486437952),(1666,9150666052579047956630),(1668,981902930159935638),(1669,1139531115805270173),(1670,8929210537653239644331),(1671,963870386017198219),(1672,1089992620221554834),(1673,8486511180284925698087),(1674,9335146996416699236506),(1675,1135039611141693582),(1676,1121528813870399654),(1677,1013428677307007133),(1678,1040445877024710791),(1679,8301967189903332810897),(1680,1040450824827379878),(1681,9298167939323516395550),(1682,995394484165582994),(1683,130304812941480),(1684,626467483646515412481471013068),(1685,1139531664621674637),(1686,1859699),(1687,14508844018487257410486286),(1688,927828394320977935),(1689,13577312602188029632529),(1690,7084234306634415071249),(1691,12617969311018801094687),(1692,62871706577752443885592712),(1693,1121514518809747640),(1694,7600896314770914394139),(1695,12987070831177165439005),(1696,26296202859679909463449614),(1697,14508844018487257410486289),(1698,119859653853248),(1699,133055739748507),(1700,8523328107792261324935),(1701,995415378779332754),(1702,65289410570967669760229511),(1703,1786039),(1704,1508759207657734176),(1705,76473708761179823500034248),(1706,9298276039463033053394),(1707,1139547611231781052),(1708,8154397743114857177230),(1709,1139544862250991788),(1710,65289927304997658451706002),(1711,123709286916241),(1712,1139540462124204220),(1713,65289410557456870878118033),(1714,65289410719586457463455889),(1715,1121528814205984944),(1716,160950038534037874867708354574),(1717,626472924402846347590622388377),(1718,130868618266211813188427790),(1719,1085491220020134100),(1720,139104060121269),(1721,990912328639144093),(1722,1117024664621359272),(1723,138553901662310),(1725,1121524415823773900),(1726,1139534413400637597),(1727,8154442779661491069126),(1728,9150422813659485626426),(1729,9150404799260976144438),(1730,1117015863091470423),(1731,75264635367604908268863694),(1732,123159664853081),(1733,1085491218744606873),(1734,981898531710288010),(1735,76171514199764864320585902),(1736,837756402579759239),(1737,1013430323420307610),(1738,8302025744398761451680),(1739,1013428127618662560),(1740,65288783476248604570755208),(1741,1013431426891849943),(1742,1013430876397363345),(1743,1008925627905581208),(1744,1044962118284271751),(1745,120406858768467),(1746,7084252339176946802713),(1747,74961702814824861019668632),(1748,9335146996416430424203),(1749,123705595469969),(1750,1085481323139948679),(1751,75264524642103368145567896),(1752,136354877808745),(1753,1022437525493801114),(1754,1139540463198101692),(1755,8154447287659701821638),(1756,1040455772025438313),(1757,931005871798895159290219675704),(1758,1099011914909573335),(1759,1094495120471548039),(1760,1841989291971141638),(1761,990912328102273181),(1762,995413729243398294),(1763,7674777890850203615367),(1764,139100906021032),(1765,12617969311017995788313),(1766,8486430115490425069607),(1767,8117553796213345206475),(1768,995409880751382663),(1769,1139547611231748280),(1770,9335137981520594567344),(1771,74962293182698311858643142),(1772,75264524642109965081100456),(1773,936862535235395729),(1774,20605326042565582060459735958952312858),(1775,1008893188151312417),(1776,1085481323140030609),(1777,1094495120403939478),(1778,1094502817254269129),(1779,1094495120404390089),(1780,1094502817254269082),(1781,279803768724178316658479456278),(1782,12322780866295170981919),(1783,100949106358957323512569887),(1784,11437373169657520111647),(1785,11806425149670160719904),(1786,11806208974138932191257),(1787,968358042658816138),(1788,936862533624889515),(1789,23878056036510077672480790),(1790,1135043461982863577),(1791,2398328957001978265617),(1792,126456051392551),(1793,8855301948225745174700),(1794,1013431426757140633),(1795,279794095952431733781381193750),(1796,65289927304997659861041304),(1797,9150688561780017922200),(1798,1040445877024596103),(1799,1085484072322023559),(1801,1121530463808970936),(1802,1121530462734844057),(1803,72846304049984285953097870),(1804,810740302440702093),(1805,1013428677307007121),(1806,73148092724472930144239754),(1807,9187577554025263595719),(1808,1139543208688459933),(1809,794833976715789493584905240608),(1810,9335137990317962666160),(1811,9335174031211086291122),(1812,136904835883177),(1813,1013430876934668495),(1814,1860035030454681622),(1816,1396207697464320050),(1817,123709823328401),(1818,1139547611231649980),(1820,9335174030110232223920),(1821,132505983983792),(1822,1121520016233693344),(1823,1121520016233603229),(1824,9335174031211085840553),(1825,9335174031208602861721),(1826,1085497268072161446),(1827,1823983689688825871),(1828,1139544311153205436),(1829,1085491220019675281),(1830,123709823778905),(1831,604188189753721874775044161715),(1832,284752505349182113926925770778),(1833,1139543212715114672),(1835,1139544311555612853),(1836,1085497268072161425),(1837,931043344219167655751412285492),(1838,1085494517279621265),(1840,2064602),(1841,9150512902143969075257),(1842,96718529974000387191210001),(1843,8892317050058059686095),(1844,1085494517682217105),(1845,100063678832697),(1846,100061396852759),(1847,7416487435122425118868),(1848,11806208971389213605905),(1849,113252852031503),(1850,15237406969485557424159),(1852,1049431081818857606),(1854,136343804387383),(1855,75264635291046463315312792),(1857,10551893420373096783894),(1859,139104933027954),(1860,1139547609419391129),(1863,9335174031209408135340),(1865,708166386717913395039578611738),(1866,70126220951324129169359015),(1867,35365286342613526883942406),(1868,1982682),(1869,23878683284360327426474001),(1870,9150404794861318774800),(1871,792356585258722879859044245536),(1872,111225344855148633803726895),(1873,8855419025868774957083),(1874,279803768724178326555694850080),(1875,1837521980522823709),(1876,4316911943906366947368),(1877,1085497268139008167),(1878,12618009843414642122777),(1879,11843201539279130247199),(1880,139104127131760),(1881,14314966168712985772061),(1882,240186664156269352916145717279),(1883,37783396393906147640672288),(1884,76472675437228434505547921),(1885,9798991883),(1886,981886983952621703),(1887,8265136759850902552728),(1888,55617266144289887205113992),(1889,76472675473257231524511897),(1890,1085494517749383337),(1891,160948829755801222776176697354),(1892,34456636623030741790441478),(1893,1085481322938507406),(1894,139104597156028),(1895,113643491624268673533354039),(1896,1121530463137374361),(1897,9003105606937009922230),(1898,1982647),(1899,1982650),(1900,990912328639283339),(1901,11142914363599129722894),(1902,1523837),(1903,123153423212631),(1904,119859250921496),(1905,119859251167286),(1906,8855473044873370263623),(1907,76473561092630749182853276),(1908,55616380669045303061651592),(1909,12470512453668838203399),(1910,123158188507169),(1911,8523418197380820164758),(1912,5132066197314019215469570044534936),(1913,255042247670909137507758366745),(1914,1040445323107950673),(1915,2064570),(1916,5801279234161443803717103689916438),(1917,7121271971551621914777),(1918,72846304009446391815987376),(1919,9150593986187239162008),(1920,279803768576604378913216659487),(1921,1040450275608486038),(1922,8523373161384681005198),(1924,7121285486749087408281),(1926,27202970957311885690724358),(1927,8855328947281171587153),(1928,8966104026349407748235),(1929,117657945710681),(1930,1139543209493766261),(1932,119859250855952),(1933,8043492068451037167649),(1934,133605830647955),(1936,1013424279059169433),(1937,1139534415481405600),(1938,8264843959342521901081),(1939,86871082803233),(1940,1094495670428688586),(1941,86871888822305),(1942,126458468450406),(1943,123159664599129),(1944,136353804386393),(1945,12987016787981636984849),(1946,864776900026048543),(1947,7084387477404552478753),(1948,990912328639299723),(1949,65289853522512868277403784),(1950,1499200),(1951,86867928424477),(1953,8929291605748087439565),(1956,990912328303599755),(1957,990912328505090187),(1959,8302021239699354034383),(1960,8966158070098450620623),(1961,8302021240799134081227),(1962,8929210537655454359691),(1963,58035413048530560877863067),(1964,9335147007962980688079),(1965,1139544311488717007),(1966,100065759666233),(1967,8523391177432659263695),(1968,702645114417717281),(1969,1013430327178821832),(1970,1094495670428672206),(1971,702640711069343769),(1972,1302592),(1973,8523332624586430890122),(1974,8375758671996754477194),(1975,7969961829224621981831),(1976,86441406191734919298015257),(1977,1013430876934234265),(1978,1013428676837245085),(1979,9335065929424584671392),(1980,1302574),(1981,972895731106586825),(1982,9335174031209676808397),(1983,954879131560116373),(1984,534854175943384603354314457224),(1985,968390482144624790),(1986,4807475835878983643132220512919574),(1987,118761685377159),(1988,702640711069343775),(1989,123158188392481),(1990,85772108046369),(1991,105563586494497),(1992,19647258394216945615585294),(1993,105563720744993),(1994,123158188458017),(1995,968372336846889098),(1997,972895726811078794),(1998,2064443),(1999,75264635376620353927921863),(2001,9039999091788108751027),(2002,968386083560824967),(2003,16926990787607296603275286),(2004,65289927079803932852248712),(2005,76473450488742895968469198),(2006,23878683279857277890461727),(2007,96723215973969593341706272),(2008,1139543211641249949),(2009,1786049),(2010,1433658),(2011,1786015),(2013,8486322008206566809616),(2014,1581114),(2015,842270997188419627),(2016,121510397894811),(2017,1013430327178756256),(2018,1044962120432033961),(2019,7121285482350571135129),(2020,1288108110657085466),(2021,8855473083357954695207),(2022,435611610104891252720004529805295803007008),(2023,123323051700608133906350132),(2024,9335147005763957432527),(2025,4219246330294658387534535309074577),(2026,34155069282443334821085215),(2027,29319698144469983294652438),(2028,65289410679054060817121415),(2029,106690101873919229694304270),(2030,279803768724178326555090747423),(2031,19647073926776208520060942),(2032,1139534414742790297),(2033,2398324455051618361358),(2034,279800745413397015364444094489),(2036,10551830369978246414353),(2037,7626953570371634246551086041587743),(2038,62871263855890825760309384),(2039,113813212414094),(2040,864778000343892001),(2041,11806997106822568337440),(2043,42041297796421577016290080999682072602),(2044,9335142493365351112850),(2045,8892344074404670046384),(2046,113643491678320666228826199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x206c64082d511e5 0x1dcc3ab8ae107ea 0x2b3c39780e106ca 0x29447a18b0d11ee) (w 0x222409d88cb082a 0x7b40c681651daa 0x62c4328185109e 0x1bd476b86f71d32)) (q (w 0x3f32070c6cf00f2 0x21dc49e82c906ba 0x23cc32c83df0522 0x4ee4448ed70722) (w 0x36241b181371565 0x23a409d84bd106e 0x1dcc3dc840d17b6 0x122421687250ea6))) (q (q (w 0x23dc39987350e5e 0x3fdc0898b0d159e 0x18244658a511e86 0x6340b28ed51112) (w 0x21940c2884f03da 0x3b5c37b8e990316 0x238436780790dea 0x15ac0c9413b81c2)) (q (w 0x399c2a441a58912 0x20dc31281210cea 0x222474c8a1d0d76 0x152214ac4251daa) (w 0x74407f807b1916 0xa52192c165039e 0x1cbc4888773173e 0x213c0f683250e66)))) (q (q (q (w 0x1a4c0c58865030a 0x238436780790dea 0x63c005842501c2 0x4ec74c8ed7031a) (w 0xa5676a888906ca 0x246c51e8bf5106d 0x23dc1b282950aa6 0x3b5444486cf034a)) (q (w 0x213c0f6816507d2 0x3b5c0c58865030a 0x67a14ac13b1d32 0x1b3c2a985751236) (w 0x5941f48ed51112 0x21940c2884f03da 0x4ec74c8ed70316 0x20dc0908fd8833f))) (q (q (w 0x23dc3578a1d0666 0xb5c43b43258d26 0x2f3c1ef835b066f 0x3b544448ed71f4a) (w 0x3a64278840d172a 0x3fc7ec433f8c12 0x1ce45fa81cf106e 0x1abc19283330ff2)) (q (w 0x13c4206819f067e 0x222414a88bf1f56 0x63c00581651daa 0x219442781ed031a) (w 0x1bd406e86f70316 0x3a640c286cf00f2 0x4ec07088e11dae 0x3e9401b8bba833f))))) (q (q (q (q (w 0x3e1c57f84f1081a 0xa542b58a44852b 0x21dc1648b431036 0x19641ef8caf0472) (w 0x5941f4819f11e6 0x213c0f6818d0016 0x193c37a818b10ca 0x1b3c03c86f7090e)) (q (w 0x3b5c74c8185031e 0x4ee09d80e111c2 0xb2475080ad0fc5 0xf7c5808877117e) (w 0x7b40c6818f0016 0x62c4328185109e 0x384470864f1d32 0x1944479847b0902))) (q (q (w 0x1e476b86f70276 0x25c48040e18d9e 0xf7c43b8fdd117e 0x7b40c6818f0016) (w 0x62c4328185109e 0x168c4e085b11dae 0x3a6407085c911c2 0x25c529413b8d9e)) (q (w 0x154c2108458833f 0x1f0c03485f31196 0x19ac16f8877015a 0x232a14ac0370582) (w 0x11642a486250c22 0x29c43dc85f30aa6 0x74443b87330e5e 0x254014802511d2)))) (q (q (q (w 0xa541168e5d00f6 0x30145ec819f117e 0x1e401b813b11e6 0x5941f48ed51112) (w 0x7b40c6818f0016 0x62c4328185109e 0x27042e885b11dae 0x17244708d470b9a)) (q (w 0x38436786e91d32 0xf7c5a18876806f 0x107456088f305aa 0xdc40d8767117e) (w 0x63c00581650c9e 0x61442781ed031a 0x16c476b818b10ca 0x23842d185cd1382))) (q (q (w 0x1b3c74c80e10b92 0x232c2108a0e806f 0x3fc0818113106e 0x1b0c0af40959112) (w 0x15246c4803b0d5a 0x1aea09dc5530de6 0x23cc31e88f706ca 0x356431288bf0952)) (q (w 0x4ec00f802508b2 0x1bcc06e86931112 0x2efc2518079006e 0x17cc2a987331222) (w 0x2540e7872f0f72 0x2c2e889c11a8e 0x59476a818d031e 0x21940c2884f03da)))))) (q (q (q (q (q (w 0x23842d88ed70316 0x1b3c74c80e10b92 0x138c116822e803f 0x1a4584815b0582) (w 0xa44658d89117e 0xb4210841d0046 0x1ee42f98553003e 0x2efc39787390946)) (q (w 0x1bcc06e8095039e 0x17246a388e1006e 0x3842d885d11382 0x2194427800b03da) (w 0x6340c58185031e 0x3b5c3678e9902ca 0x7e1f48ed500f2 0x14210841d1c39))) (q (q (w 0x27042a78023800e 0x21dc1f082d6806f 0x15ac48d8c8907be 0x12a44798b95006e) (w 0x3b544448ed70c12 0x81c4e085d107d2 0x175442785c911c2 0x1c70e88bf0d9e)) (q (w 0x1a6002801f1d32 0x40c41b891b006d 0x1ce420888771d06 0x222403485f50f86) (w 0x238410385d10b62 0x22fc2ea884f0b92 0x1c70e83e110ca 0x3b5c76a801f000a)))) (q (q (q (w 0xcda01bce990d9e 0x3b5c3048b9507be 0x30fa034ced51112 0xd8c03488f31bd6) (w 0xdc07f8121106e 0x22fc70e83e110ca 0x7c76a88891dae 0x238410389c10b62)) (q (w 0x1b3c2ea884f0b92 0xde00380051d32 0x2404499859f15fd 0x8e4e0802316d2) (w 0x3f7c1ad87dd106d 0x23a412182c7132a 0x31ac43b881b045e 0x740518025012e))) (q (q (w 0xf84432802300f6 0xfa476a88891dae 0x81c2e88079003e 0x175442785c911c2) (w 0x7601b8e990d9e 0x20dc1d380df14f1 0x37fc7ef828306b6 0x8bc08982c71a5e)) (q (w 0x25c43b88651036 0x1ec05180250142 0x17441f480791dae 0x213c2e488e1040e) (w 0x8e74c86cf0baa 0xfcc3e1807f00a1 0x17d4711881b190a 0x219425184bf0672))))) (q (q (q (q (w 0xf7c1f08c6710ee 0x232c0118a5311e6 0x222476b8037003a 0x7c5b483e91daa) (w 0x81c4e085b100f2 0x175442785c911c2 0x116200ece990d9e 0xa4411d86430176)) (q (w 0x206c119803f097e 0x90c4f9807f1c8e 0x32dc47481130592 0x64c5ed886511e6) (w 0x20dc47b83e117ba 0xd8c1b0835d06ca 0x3b54444860906b6 0x1e400f8b6907d2))) (q (q (w 0x238410389c10ba2 0x1b3c2ea884f0b92 0x2c06488cb0912 0x7474c8ed71eaa) (w 0x2f5c47b402390ee 0x267c48888e91fd6 0x3ad43b987770486 0x3b54444860907ea)) (q (w 0x172447082071382 0x3a6436785d5109e 0xde43b801d11ea 0x8b4479865317e1) (w 0x12fc01b82c10592 0x21940898dff1036 0x2da41f48ed51112 0x1b3c2e88079003e)))) (q (q (q (w 0x3a6476b8f551196 0xf841ef802310ee 0x24cc6db40239dae 0x2da401184191202) (w 0x3a644e08079003e 0xa0c38240238d9e 0x39409283a710ca 0xde07f80791dae)) (q (w 0x2b0419589f310c9 0x2c2338091013a 0x33d44748243006e 0x182407f83df10ee) (w 0x2da476a88891dae 0x23841038079003e 0x742ea884f0b92 0x270420c802300f6))) (q (q (w 0x9aa01bc6cf1d32 0x2194479867d075e 0x24404e8ac11036 0x1e400f8b6908ce) (w 0x213c2e488e1040e 0x1ec74c86cf0baa 0x3b5444482430046 0x14424b800a80a3)) (q (w 0x182443b8cf511d2 0x8c00e801f1daa 0x1b3c74c89c10832 0xde76b83df006e) (w 0x23cc47482c90b71 0x156c47b819317b6 0x1cbc3dc85f30aa6 0xf844328113184e))))))) (q (q (q (q (q (q (w 0xdc465841110ee 0x1824244802300f6 0xfa476a88891dae 0x238410389c10b62) (w 0x1b3c2ea884f0b92 0xa845cc40239d32 0xe9c4798c83051a 0x272c43280ed1fba)) (q (w 0x27042d8800907c2 0x213c2e488e1040e 0x21dc45f86cf0baa 0x1e400f802307be) (w 0x39f201bce991dae 0xb0437483f50d8a 0x1dcc33a866f1236 0x24744a78cfb106e))) (q (q (w 0x1c1415d80ff0206 0x23cc5ca88e90486 0x34344328fdd011a 0xe9c14483e10506) (w 0x17442d888890c12 0x172447082071382 0x22fc36785d5109e 0x7c01183df10ee)) (q (w 0x3a6476b80791daa 0x14600e80370016 0xb046b58abb11ed 0x213c2e488e1040e) (w 0x29546ad83270baa 0x2ecc47482430472 0x95c36789c10c12 0x20dc01b830d046e)))) (q (q (q (w 0x14417c88891fc6 0x22fc1f08865011a 0x7401183df10ee 0x3a6476b80791daa) (w 0x2aec7638ad080d3 0x1a471c88f706ca 0x2194474808d0486 0x222430483e11766)) (q (w 0x172447082071382 0x21dc45f85d5109e 0xc4c17c800b0092 0x8e43678a551ab6) (w 0x144186823704ae 0x7401183df006e 0x3a6476b80791daa 0xe9c1ef8bb8803b))) (q (q (w 0x8c0768ff88047 0x7437b85ab0b5a 0x3b5c3678e99003e 0x22c200eced500f2) (w 0x3b5c00e801f87aa 0x232c7898538803b 0x22ac2748402806f 0x17242fe405190be)) (q (w 0x3bbc3034069842a 0x5e203cccd909f2 0x12c05dc00f0342 0x32c09f813d072e) (w 0x1ca41f880c983a6 0x14e43d8877d0e72 0x37e08281f3157e 0x1ce439480c9039d))))) (q (q (q (q (w 0x23dc35e8ad50ff2 0x139434686930d3a 0x3bdc00e810501be 0x21940f989e50b2a) (w 0x2902064c3dd07ca 0x172454080e196aa 0x4ee2c9854b1572 0x4f402483970175)) (q (w 0x2d640e781d3027e 0x1ca4065813b01fe 0x2b543fc83a90e72 0x1a4c34e88f70d7a) (w 0x232c27c82710d1a 0x7445881f30192 0x21944f285951dee 0xd6c1ee883707ca))) (q (q (w 0x107c4e08f388093 0x264c303800b0846 0x336427c8c2f1b7e 0xf744f28ef7003a) (w 0x4ee31b89c08177 0x275c303818b959a 0x3cc44e7869d0d62 0xf5c02485530176)) (q (w 0xf744f28ef7003a 0x4140f98f848093 0x25ec54888cb1162 0x27045f98bf90c72) (w 0x1a742a984530c0e 0x743a28dd3139e 0xf9443289e51dee 0x64e02483dd106e)))) (q (q (q (w 0x3cc4064c36f0191 0x22c447b88371196 0x21da0d0c19307ae 0x1fe43be83e31fe6) (w 0x1a342a986930d7a 0xdbc0d084f90176 0x23dc1eb88b103e6 0x21944f2801d0326)) (q (w 0x64e1ee883707ca 0x290420683a916a9 0x1a4c5d78ad51382 0x13e413886070d1a) (w 0x7406488cb19b2 0x7cc77b819313ca 0x20dc1b783e510ca 0x2ec79840c987ba))) (q (q (w 0x32479e41a18aa6 0x374a064c8f70342 0x1240c980c91c4e 0x1261ee8ef7003a) (w 0x2e4c07f86d51f09 0x2b344bd83590476 0x2fcc20686170c72 0x161c30388cb1382)) (q (w 0x1cdc70a85530afe 0x1d146e989cf0d3a 0x279477b801d06f6 0x1241ee83e510ca) (w 0x1a8c27a868c8193 0x169c36a89868327 0x36a423281650306 0x3be20d0c9c1081a)))))) (q (q (q (q (q (w 0x175439c84990daa 0x14e454887b10b3e 0x3bdc00e84e50d02 0x277a116c86513ca) (w 0x175436a426b962a 0x9ac45f8f391d06 0x1a4c35c87f90e72 0x113c319822d0d1a)) (q (w 0xf9443281a1080e 0x27940c980c911ee 0x189400e83dd1dee 0x68643b86070c2a) (w 0x8b622785830bf1 0x60c2d38f89130d 0x10346d4846502ca 0x6842e48757045a))) (q (q (w 0x64c02483e510ca 0x22c400e8ef713ca 0x1a0459941a187ba 0x10340cb84811e72) (w 0x3cbc2e4822d0bf2 0x232c00581a10aa6 0x3fc08f8123022e 0x185c1ac83e307ae)) (q (w 0x64c06488f70092 0x741ee8ef713ca 0xcac4e841a18c0e 0x2742116c8771f12) (w 0x8b43ab86d50be2 0x10ac0468621047a 0xea42408f4b117e 0x1a0437a86f117aa)))) (q (q (q (w 0x11940c18f290b4e 0x219400e80051b52 0x3bdc4f289c10c0e 0xd6214ac8771162) (w 0x181c49f800b1b42 0x1d5c36a89d085af 0x234657822d019e 0x22fc337823b0752)) (q (w 0x8f412686a50dee 0x1a345fb846108ee 0x13fc6548be506b2 0x21dc14a82d7022e) (w 0x1241f2886507c6 0x10344e081a10c0e 0x7477b89e50326 0x45e1ee83d71162))) (q (q (w 0x16aa116c5f10571 0x17cc2d88a910d02 0x1c544b981d102ca 0x3bdc00e822d0eaa) (w 0xa6c40d424d93ca 0x1ec03f808d117e 0x274214ac60713ca 0x22fa16bc955094e)) (q (w 0x17dc25184ab15de 0x203c1638d6d0f86 0x17ca16fc87710ca 0x1f0c37a830d8b62) (w 0x27446b686a50752 0xb7c72e82c11722 0x1864797824d05ae 0x23dc11e835700f2))))) (q (q (q (q (w 0x23b408b84071162 0xa5447080c907ae 0x64c30383e310ee 0x219400e8ef713ca) (w 0x26c2126c3dd07ca 0x103c0e988cb1e5e 0xd6431080ff0246 0x21944768295049a)) (q (w 0x3bdc0c988f707ca 0x279402483d70342 0xf8c43b80c907ba 0x2b3a091c01d0c0e) (w 0x35bc0cb8a910d02 0x48c2e485830bf2 0x64c0248117080e 0x741ee8ef713ca))) (q (q (w 0x48e0cb8ace822f 0x160c54885f90d02 0x6862e4801d080e 0x290456a84771c99) (w 0xf4434986811f12 0x195c37b8b330752 0x682126c5c9081a 0x1d5c12685831ade)) (q (w 0x29020d0c01d0b92 0x1bc4339868108ee 0x39144e0840d195e 0x1d3a126c653069e) (w 0x330c1688ad501c6 0x1a4c34083a907a2 0x103432b86f10dee 0x2ec79742d79382)))) (q (q (q (w 0xdc411d81a10aa6 0xd6c1ba88b106ee 0x23dc00e8193022e 0xf9443280490192) (w 0x2ee1ee8ef713ca 0x1afc49e83210fa1 0x244443b83f507e2 0x1f0c3dd83e30efa)) (q (w 0x1a4c54885b10be6 0x93405d82910c16 0xb5c21884070c0e 0x21940d088ed11c2) (w 0x22c41bb83710476 0x45c1ad804906ea 0xf9406488f70326 0x741ee8ef713ca))) (q (q (w 0x106c7e4849e8523 0x1a042d58acf02ca 0x16c42518a91147a 0x101c14887f1123e) (w 0x68447088ed05ae 0x23dc1ad83751162 0x2ec1f288650192 0xddc1b8823b049a)) (q (w 0x64c30381170092 0x741ee8ef713ca 0x32bc4fc8dba8177 0x8ec50087771222) (w 0x395c024835b06ee 0x2ec34586931dee 0x3241eb88b1003a 0x45e1f1887707ba)))))))) (q (q (q (q (q (q (q (w 0x1f3c4ca86b70a69 0xd64056823d0f62 0x206c1638fad022e 0x219477b85c90eae) (w 0x139447b804907ca 0x3241eb88b10d22 0x23a420983e310ee 0x279405d8cd91196)) (q (w 0x17ca08bc3dd003a 0x1ee40e8849317fe 0x1eb43d487390f3a 0x238479785350f62) (w 0x23dc4748413022e 0x3364465869109ca 0x32400e89e50176 0xf741f28865011a))) (q (q (w 0x124a08bc3e310ee 0x1ce43ce81d116fe 0x93629a87b10f5a 0xa463f78bed0d71) (w 0x8ec32982610ded 0x123c47984a315f2 0x5942d6845b1e02 0xa44397880303a2)) (q (w 0x395c4f2824d081e 0xb5e0468ef7003a 0x8f41178e590459 0x1f0c1ac8a790e2e) (w 0x34943f885f306b6 0x17444e085d50dd2 0x238479782d70b62 0x395c66588f70092)))) (q (q (q (w 0x139434586931dee 0x2ec66c88cb0d22 0xf5c458801d13ca 0xf94432808d0192) (w 0x45c1f1887707ba 0x1ae42078bec845b 0x128c248424d849a 0x9342a985330bf2)) (q (w 0xb1c056879f0ff2 0x8b42e487571036 0x219477b808d022e 0x1a4c47b804907ca) (w 0x232c34884e50d16 0x744f280bb19b2 0xf7406483d71162 0xb5e07f83e310ee))) (q (q (w 0x2b844c88af10321 0x17240cb8fe10bf2 0x1bdc49e8eb08323 0x8ec3fc83a90efa) (w 0xd6c1bb86bd15aa 0x92c01742df9dee 0xbe7a5800b04aa 0xcac3e1807f1379)) (q (w 0x12fc51885f71036 0xd6411e802f0946 0xf8c43b88b110ca 0x22fc0c88f2f11c2) (w 0x64c66580ff05ae 0x23dc77b83e50092 0x744f280bb19b2 0xb7c1ee80c907ae))))) (q (q (q (q (w 0x21dc45886931cae 0x22fc0c88f2f07c6 0x64c665868b05ae 0x23dc77b83e50092) (w 0x744f280bb19b2 0xbe1ee80c907ae 0x29e47378943045d 0x167c69287f106b6)) (q (w 0x16c42e889c10baa 0x6444708f2f005e 0xf9407f82d7117e 0x332c0c988f70092) (w 0x279466c8ef71cae 0x1a44345869307ba 0x3241eb801d0176 0x206c1958a86805f))) (q (q (w 0x95643b84bf1462 0x37ec3ab8a990655 0x8f412a88bf045a 0x1241f2886506b2) (w 0x7477b89e50326 0xbc1ee83d71162 0x22fa12ac3e310ee 0x206c6af84bf045a)) (q (w 0x219412a835b1bfe 0x3bdc4f2819307ca 0xf741eb88b1003a 0x9561f18877005e) (w 0x17e448885530499 0x45c11687330b92 0x219477b808d1d06 0x1a4c06488f707ca)))) (q (q (q (w 0x232c34884e50d16 0x744f280bb19b2 0xf8c43b802f07ba 0x319c005411784aa) (w 0x1034233822d80f6 0x1ce44c8894903a6 0x14e455f87b102ca 0x22fc0c888e11e5e)) (q (w 0xf944328255022e 0x3bdc0c988f70092 0x232c34884e51996 0x744f280bb19b2) (w 0x45e01780c907ba 0x1ce465c8afb03a5 0x14e455f87b102ca 0x3bdc4708f2f050a))) (q (q (w 0x64646588f713ca 0x17244c6814b0bf1 0x47c4f28ef70322 0x17e40a58f228323) (w 0x1124129414b8b92 0x1ce41488e830856 0xa1429c87b10f52 0x22fc0a588e11e5e)) (q (w 0x23dc4f28ef70322 0x3f5a0a5c11f1196 0x64646588e11e5e 0xea44fe8cc70ded) (w 0xb5446b897f0e6a 0x2a6445f881b11e6 0x6442e481971abe 0xbc08b814b0946)))))) (q (q (q (q (q (w 0xf9443283d71162 0x64c06488f70092 0xf744f28cd91dee 0x1a44272868b0d26) (w 0x22c2017c01d0176 0x357c1eb881b03ee 0x2ee1eb88ec8093 0x79c05d80491e45)) (q (w 0xf944328193005e 0x741ee8ef713ca 0x1ec439c81d4805f 0x232c0408d370226) (w 0x22fc79484e51036 0x65c49889ad1abe 0x17f42a98889003a 0x27942e4896302ca))) (q (q (w 0x64c00e40499dee 0x3264f28ef70177 0x307c08bc1330015 0x3bdc1ad83651162) (w 0x8f46dc86668297 0x21dc0418edb0596 0x103c20988e907ce 0x1c5c3d489fd0a6a)) (q (w 0x1af43fc87ef0fea 0x5ec34986810296 0x232c37b8b330fae 0x1204479881b10ca) (w 0x3ca465484e5153e 0x2f146af8049117e 0x65c49889ad081a 0x222400e88f70192)))) (q (q (q (w 0x154c55084a3005e 0x27942e489630bfa 0x3df454240499dee 0x742e485fd0092) (w 0x1b02024c9e51dee 0x19b432c840d13f6 0x2c7c0c98acd0902 0x279477b801d0d3a)) (q (w 0x9361ed886483ab 0x83c0fc82539162 0xa465ec82559036 0xb5e2408ef71522) (w 0x282c10680db106d 0x79c67883db1162 0x39d216fc9e51dee 0x2b3c3f7832589ca))) (q (q (w 0x206c1ad84bf0d7a 0x219447681f907fe 0xa4432c82ad05be 0xb5c34986a50dd6) (w 0x11446f388cb0ab6 0x1204336840d089a 0x22244f281e7003a 0xa4677b88f711c2)) (q (w 0x20dc06dc38301b5 0x23b40fa8c1f079a 0xb5e4708ef703ce 0x1f7c25f84e5159d) (w 0x36c4f2883718f2 0x3bdc0f38c1f079a 0x36e2068451089a 0xb041f380cf10ed))))) (q (q (q (q (w 0x1af43fc877d07de 0x219406d88b106ca 0x379c465855b05ae 0x10342268451089e) (w 0x238444489e5003a 0x1a4c37b83a9149a 0xe32067cef70de2 0x56c0ae803d183e)) (q (w 0x1fbc3d4853901fe 0x62407e814b0d7a 0x20dc4f28ef71a16 0x36e47b88890fbe) (w 0x23b416b803d183d 0x3bdc0f380db10ca 0x1f7c41b88e10ab6 0x45a06dc8f71112))) (q (q (w 0x307c1e683830312 0x83c0fc88b110ca 0x1f7c41b80db1036 0x16b4465858909ca) (w 0x11dc79485a71952 0x1bc434980cf080e 0x741488a4d0dee 0x22244f28ef703ce)) (q (w 0x75406488f711c2 0x33e0f38049005e 0x81c45881ef0499 0x213c2ea80ce81b7) (w 0x23844f28ef701b6 0xffa067c1e70092 0x72208bc2e70706 0xab41e48fed02a2)))) (q (q (q (w 0x1a9408b823b05c2 0x741e686f70dea 0x52e4f28ef70baa 0x11ac005809918cd) (w 0xa46039806b081a 0x3b0c11d803d011e 0x342c2d58eb909ea 0x52c476886502f6)) (q (w 0x745f285ed03ce 0x3bdc06d884f0baa 0x94a047c25513ca 0x23c41b820d03ea) (w 0x52c79188e08297 0x79c77b89e5019e 0x1bdc01185ac819f 0x52e1e181850baa))) (q (q (w 0x20da129c9c9019d 0x21940f981f70f2a 0x238445880cf07c2 0x94e06783d504a6) (w 0x213c0f7c1ef11c1 0xf54067425590ca 0xb7e34e868885af 0x202a08bc225022d)) (q (w 0x1c53543278816 0xcde4f48f388667 0x1e4219fc4071f49 0x89c53a43418986) (w 0xd5e0f98fde869f 0x9aa1bac40914cd 0x7d41dc426b800a 0x10620480408773))))))) (q (q (q (q (q (q (w 0x4da1f7c40909b5 0x7ec7ee413783fe 0x10560fd8ff68823 0x3e12215cfd51bb9) (w 0x20c019442d8906 0x20e2b383228067 0x2e6a142c6b50509 0x135c020432383ee)) (q (w 0xfbe20583ee8083 0xca04ac4070129 0x1c7c79a4033840a 0x258c6c98a8b03d2) (w 0xf8443288ed03ce 0x94c73082d7019e 0x8140c28796840b 0xb5c73083e110ca))) (q (q (w 0x206a067c0cf04a6 0x2a2c04a871f0b2e 0x222453d88370b42 0x15cc6df409582ca) (w 0x165c08988cb040b 0x20dc04a8e331036 0x2560b2888914f6 0x94e03f82c71f21)) (q (w 0x1cbc6df8b0d1195 0xfcc55387730aa6 0x1ec033872a85af 0x25cc0e881a90bea) (w 0x1dd43bd872f0e5a 0x2140e840678ee6 0x10e42398782890f 0x6a42f985f50a26)))) (q (q (q (w 0x1cbc39687b9034e 0x8cc64c84870e62 0xb1403383f106ba 0xd416b82c10586) (w 0x23842e082531036 0x20dc1ef8877012a 0x61442783b714f6 0x181a033c1651112)) (q (w 0x13e466c85510852 0x2c340e788cb01fe 0x36fa04ac0cf003a 0x19c47c41a78af2) (w 0x33c017801d1162 0x3bdc0c7818d0016 0x2b9c20b40679cc2 0xd2430682470c5a))) (q (q (w 0x1e9439f84ef01b2 0x1e1c3a0874b0fa6 0x16fc2858ea70f06 0x1af20c6c4350be6) (w 0x2a320d4c5391d52 0xdc41b84e51892 0xde47b8531003a 0xb5e77b83d500cd)) (q (w 0x2cac35e80151d2d 0x30521dbc04b1be2 0x12fc730829b1c1a 0x127c207853c88e7) (w 0x124e1638d42890f 0x2c24bc41d0819 0x11cc60e849f0fda 0x1ec04688bf097e))))) (q (q (q (q (w 0x13d427f82831a5e 0x121a239ce61003a 0x1dcc45f87a9097e 0x25a41f9807b011a) (w 0x13d423983a70752 0x3bdc067801d09ca 0x44c16b85311cc2 0x139a239c02f1112)) (q (w 0x34ba243c07b011a 0x181a252c9691f7e 0x1a442d58529090e 0x129400e84730d1a) (w 0xbc44482d70226 0x11ce73080cf1dee 0x359c56d86551409 0x1aec2af862c890f))) (q (q (w 0xec437081a90faa 0xd941f88df11656 0x74305848711ee 0x22240898ef70722) (w 0x1c4448888f31162 0x1cbc3b987330f56 0x22fc3f68bce8763 0xd94209855311ee)) (q (w 0x37c43ac8d3706b6 0x2abc12184e517b2 0xec430388e90d22 0x74c39987110f56) (w 0x14c473080cf003a 0xbc444811305ae 0x23cc16182c50582 0x23e445884730592)))) (q (q (q (w 0x8c155865a8763 0x132c5f8849d08c2 0xec403d808d117e 0x11cc16082c911e6) (w 0xb5c7308ef71162 0x7a1d8cef707aa 0xec440d8ef70926 0x33c01788890226)) (q (w 0xf542cb88b088e7 0x11cc14183a70752 0xb5c77b83b11036 0x30fc01788890226) (w 0xf5477b42d79dee 0x11ce3f888e08763 0x15ac54088f7145e 0x14a467985531236))) (q (q (w 0x19c56185ab0b62 0x181c44480cf0762 0x13e4346869319b2 0xbc16b88cb1cc2) (w 0x19e77b848b003a 0xc6428c80cd0dbd 0xda451a813d068a 0x1db43948561020e)) (q (w 0xb5e3d487ef0f62 0x22d44ae855b1291 0xc3447044878b2a 0xc364f28ab50dea) (w 0x154c252c6bd0d26 0x46c00380fd02be 0x24c41488c6e894f 0x84468581c502c2)))))) (q (q (q (q (q (w 0x2794253817b0baa 0x129e11a811b000e 0x258c0508c4108d5 0x84468581e502c2) (w 0x129c1e9817b0baa 0x1ddc3bd891112e6 0x2794160827507ea 0x23dc08d800507d2)) (q (w 0x12ac2fb44a7846a 0x3cbc45f881b0963 0x258c050809311c2 0x8443bd81e512e6) (w 0xf4c1f8817b0baa 0x46c1f489e50752 0x2bc14844bd846a 0x342c0e281e518de))) (q (q (w 0x8d40bd85d50422 0x22fc4b984b0815f 0xc473280a10ef6 0x16247e984471036) (w 0x46c79188e11882 0xf9c43b823511ee 0x154c099826f13ca 0x12422685888267)) (q (w 0x19c067815b0266 0x32408d802f1112 0x24444b984a48267 0x21dc73287770ef6) (w 0x84c797881b07ce 0x2bc07e8133042a 0x19c06784a7097a 0x32408d800713ca)))) (q (q (q (w 0xbc44488f706ca 0x1d45548eb0815f 0x57c3bd8c4112e6 0x3cbc40d80fd1cca) (w 0x854109821111c2 0x23dc08d8007000a 0x34ac67840758562 0x1d40ac80fd0baa)) (q (w 0x1d608d800713ca 0x1a4c2f985b10de1 0x8542a986bd11c2 0x5640af891112e6) (w 0xfc407e87770ef6 0x4ce1d483d10556 0x154c17a8f150d79 0x57e0ac815f0426))) (q (q (w 0x57c07e821119e1 0xa941fa87771222 0xf9c43b80750582 0x2bc1c6823b0266) (w 0x27942988067019e 0x32408d800707d2 0xf8444488f706ca 0x2aa44794075805e)) (q (w 0x1a4c5998bd511c2 0x24444f289c10d7a 0x2be3bd89730eee 0x27942a980691e5d) (w 0x2bc7328f788267 0x206c11d840d0cae 0x1d401d80350072 0x22241b280c9019e))))) (q (q (q (q (w 0xf8447b8133005e 0x293203ac0670a62 0x3c8a057c9e51382 0x347445f415f842a) (w 0x3de45a6862b11d2 0x2bc240815f11c2 0x27042068bd511e6 0x22241b289e5019e)) (q (w 0x19c00e86a5005e 0xcd40eb8158815f 0x279437a85ad065e 0x1f420ebc01d0d4a) (w 0x14d435f83b30826 0x1ea448883f107ea 0x1f0c3dc87bb0efa 0x75c56c830d0523))) (q (q (w 0x22fc2358d0b109e 0x279432c865d1b5a 0x14c4099811b000a 0x7435283130472) (w 0x75e01d8431080e 0x213c47082910be5 0x22fc1e785b10b92 0x19746d686f30de2)) (q (w 0x74352831313ca 0x85455042918862 0x24f47bc43138b92 0x300c3e1877d066b) (w 0x1e0c3af43cf917e 0x17dc068851508e2 0x25341a386bd0be6 0x1dec4cf891112e6)))) (q (q (q (w 0x8f419a87730eee 0xf3c050841d0062 0xa44479831311c2 0x2bc218803b03ae) (w 0x1d4352868d09ca 0x23dc06483650266 0x14c403380cf003a 0xf844f2802f1112)) (q (w 0x128c7b640758236 0x25cc60185f7117e 0x1c002893d0ef6 0x30242c38b18815f) (w 0x3db445f40d18d3a 0x390c2e8862b03aa 0x1406780af06b6 0x23cc1f38877000e))) (q (q (w 0x1a344e7860701a2 0x7403389e50d3a 0x1a62c2806881a3 0x275c62f818b0475) (w 0x238406885531d12 0x273c34e860700d2 0x2794033801d00ea 0xcbc17b406987c2)) (q (w 0x384c58c89fb061a 0x1ea447987b91812 0xd8c2ae8b6d015e 0xfa434e8889106e) (w 0x181c1f3887709ca 0x275203ac9e5003a 0xfc42fc87730aa6 0x2ad42e483a903aa))))))))) (q (q (q (q (q (q (q (w 0x1a34272807511c2 0x33c00e89cf0d3a 0xd8c08389e500ce 0xf844448069106e) (w 0x39c44ad4075805e 0x1fe417f877d0eba 0x2b541d783b30756 0x5ec349884f151a)) (q (w 0xd142d5868d01b2 0x14e44cf881b09ca 0x17245ba8b73042e 0x19c067801d0cf2) (w 0x20dc1b1810713ca 0x32447b802f1112 0x1a41f080751e62 0x5ec42740af8a62))) (q (q (w 0x1df439485ab026e 0x1fc43fc84e50b62 0x41c4f28a8d0fbe 0xe4c1a240c986c6) (w 0xb5c3be876d07e2 0x1a3427285390f62 0x2bc47080c90d26 0xd8c03a88f71e62)) (q (w 0x19e40348837020e 0x19c36e80cf003a 0xbc1f088890a62 0x145421d898280d3) (w 0x1afc12f831708e2 0xd1c1a285f30d7a 0x1ea43b687b90fde 0x14c40c885390f62)))) (q (q (q (w 0x1d614b855b0bda 0x2be0058bb10e0d 0x792064c2c51ef1 0x60c1088d0b00be) (w 0x27941d7800b109e 0xfc403a83f481a3 0xd9429c87b10efa 0x145458840758ab6)) (q (w 0x17cc2fb843308e2 0x24444b985350d7a 0x1dcc3bb877b0f52 0x32405741338ab6) (w 0x4cc1f883f5052e 0x1c32057c01d0cf2 0x10cc238878b1d76 0x25cc29a85f30bee))) (q (q (w 0x1dcc3bd86990f52 0x2bc06883f115aa 0x41c0868115106e 0x139427f807501fe) (w 0xd944f286dd003a 0x274c2d540af8ab6 0x1fc42d880c9866e 0x156c057868d0d26)) (q (w 0x279403380cf003a 0x222447b836500d2 0x322057c02f07c2 0x3264f280670b92) (w 0x19c10a804902bd 0x2dd429c40d193ca 0x20dc7988107022b 0x172406484e501a2))))) (q (q (q (q (w 0x23dc1b280af11c2 0x22242988067019e 0x1a41f089e5005e 0x1df45168e34815f) (w 0x2db44a487b10b3e 0xd6c4708837020e 0x374c2a9858117ba 0x36a4203863713ae)) (q (w 0x139427f800b0312 0x273c34e868d0c0e 0x33c00e8069015e 0x2794017888900ce) (w 0x2b341bf406987c2 0x273c34e897b0c0e 0x296a057c067003a 0xd147568437019a))) (q (q (w 0x1db43d4813f027a 0x142c3fc87ef0e52 0x247c3f886bd08e2 0x23dc34683690d26) (w 0x1654067801d0cf2 0xbc444810713ca 0x259c064c4e50aba 0x174472140d189ca)) (q (w 0x19c00e8387015e 0x1a47b4413393ca 0x19c0248f2280d3 0x34469b404993ca) (w 0x15742fb87b90f52 0x222403380cf003a 0x3460348865005e 0x4de1ec829510ed)))) (q (q (q (w 0x1a34351801d0d22 0x1ea46138d3709ca 0x17dc3e187b90e72 0x20dc09988f70ab6) (w 0x33c00e84a301a2 0x2224034886500ce 0x34602488e1005e 0xb5c1cd876d1655)) (q (w 0x32469b8b610f62 0x1b74067801d0cf2 0x2194017888900ce 0x25220afc6b500d2) (w 0x1a3437a85a10b3e 0x156c03380cf003a 0x103c0618f0e8317 0x14ec03d8653055a))) (q (q (w 0x1bdc39c87a9184e 0x1af42d887f90fde 0x62c349891f0fe2 0x156c0af883712d6) (w 0x44c4f28067019e 0xbc444806910ca 0xd6c068804911c2 0x29820c8c3fb07ee)) (q (w 0x1a3441b85a10b3e 0x1a741c380af03ab 0x279400e819111ee 0x219402488e10226) (w 0x19c017888900d2 0x4cc73f4191819e 0x19c00e869d015e 0x1ce409b8c268267)))))) (q (q (q (q (q (w 0x1a2c2728d370f62 0x744f281930d1a 0x64409988f70ab6 0xbc444806910ca) (w 0x238429880cf00ce 0x2c7400541378092 0x5620ebc4ff0d02 0x1184071840d0086)) (q (w 0x16ac2d382d101ba 0x34dc4d988e881bb 0x3d2c06e84e503ae 0x19cc4798ae7117e) (w 0xf3437686eb07f2 0x1a4c4f2801d183e 0x44c2ad83d910ee 0x249c55440dd90ca))) (q (q (w 0x38e40d88f300fe 0x38a0ebc11705d2 0x75c11d82e105c6 0x7435280dd07fe) (w 0x44c2ad83d910ee 0xda40af40dd90ca 0x4dc06e883701c7 0x64409988f70ab6)) (q (w 0x12447080d10326 0xbc00e888913ca 0x1a42988067019e 0x156c3f840d187aa) (w 0x374349818a81bb 0x219408980cf11ee 0x16c4017888900d2 0x19c4f285c911c2)))) (q (q (q (w 0x3441fe835b07aa 0x1a741c381d4826f 0x44c067801d026e 0xbc444806910ca) (w 0x19c4f285c911c2 0x1fc123413787aa 0xd2435c881b0c1a 0x1f1434982250e92)) (q (w 0xd9c34688370e16 0x1394064801706be 0x14ec0b48167076e 0x2c346138ae91a6e) (w 0x1ce43b687a91222 0x17cc3e187b90f76 0x4dc09988f70ab6 0x17242ea88e1109e))) (q (q (w 0x33c00e86790b62 0x2794068853100ce 0x222403488650226 0x2792064c02f07aa) (w 0x3bac0c6413396f6 0x34c3d186bd04d2 0x14ec2f985f70b7a 0x1eac3dc86b91a6e)) (q (w 0x1ccc39789110e22 0x86c40d884f0266 0x165400e8679044a 0x4de2ad811313ca) (w 0x156c01780e31111 0xf5406480af11ee 0x16f437e80d281c7 0x309c2f985f700fa))))) (q (q (q (q (w 0x1ec43d487390f72 0x2afc29c816902ce 0x1a4c09b407d8226 0x213c03e84e50d1a) (w 0x20dc112821b1036 0x33c00e855b01c6 0x2194017888901a2 0x32405788f700d2)) (q (w 0x1a4c055407d87aa 0x33c00e868d0266 0x20dc1b4806910ca 0x34403e88e10452) (w 0x222406480af11ee 0xb5a055c02f07aa 0x139455f853902d6 0x20dc798884f0156))) (q (q (w 0x1f447082290446 0x44c06480af11ee 0xbc068888910ca 0x1b74067801d0cf2) (w 0x1f6034853100ce 0x22fa055c56101bd 0x17e447981970646 0x206c08a85531ade)) (q (w 0x1240558837044e 0x13d403a88e10b92 0x19c067801d09ca 0x219408989e50b2a) (w 0xbc444836500d2 0x48a024c07d1162 0x17242d385f908ee 0x1a8c4f285531e5e)))) (q (q (q (w 0x19c29880490d1a 0xc5c50c4075803a 0x97c06b804b002e 0xd1469b853b052e) (w 0xfd45868c27068e 0x1df439c876d0f52 0x2b5435e87f90fde 0x124346869300ea)) (q (w 0x22c4067801d06ca 0x1a4432811300fa 0x22fa024c02f1112 0x238447989911806) (w 0x20dc70a8e131c86 0xea41f88df506b6 0x1ea43be87b9061a 0x2afc29c81650f62))) (q (q (w 0x7434e811313ca 0x10bc6058bf280eb 0x1d144eb8ab70c6e 0x181c27280750aa6) (w 0x23dc4e7869d0d1a 0x279443288b10092 0x33c017801d1112 0x12603e806900ce)) (q (w 0x3f042418bad074d 0x18c46e486f51aae 0x1a744eb8ab70c0e 0x14c4033801d139e) (w 0x154c47b80758092 0x1bd42418d56815f 0x18dc6e4840d0193 0x95a068c69d0c72))))))) (q (q (q (q (q (q (w 0xa347208621000a 0xf7c14f8bad088e 0x3f0424183a7081a 0x14c401786f51aae) (w 0x1d428d80d10d3a 0x19c02489cf0c0e 0x1df467f40d3803a 0xe2444085390f62)) (q (w 0xd6c06983a91b92 0x181c28d80d11ba6 0x2bc47b89cf00ea 0x33c017801d09ca) (w 0x1f4034853100ce 0x9c49940758092 0xcdc59f8acf0016 0x181c3108447080e))) (q (q (w 0x111c229801d0d22 0x2be4b388f6804f 0x74a069c0390501 0x1d405740df9826) (w 0x218203ac01d00ce 0x38e2d885c901ba 0x10345618bf71769 0x19c024868d0d46)) (q (w 0x28fc42b4123803a 0x10fc18b87d08267 0x1dcc35d86bd07e2 0x1cbc16182c91222) (w 0x3a0c4878d410e66 0x2b3a09bc113011a 0x48e2448123080e 0x10441b582c30fa1)))) (q (q (q (w 0x309c35c887d015a 0x1f0c3dd87391222 0x4cc2ad84d3011a 0x22b20afc6b5138e) (w 0x38c06e8885026e 0x10c41ef887702be 0x48c2d889c10b92 0x1a4c34886070c16)) (q (w 0x33c017801d0d1a 0x12403e806900ce 0x4dc442412380ea 0x3974406415f81ba) (w 0x1df40568a010582 0x1044269888b0f86 0x1f9c72d418b910a 0xb24488895b0fa2))) (q (q (w 0x1ccc18c823f0586 0x309c6a089ab121e 0x1b740af818b0226 0x57e046860b0862) (w 0x57c43e8113090d 0x17242d886b50dba 0xebc1d987d082bf 0x24441f883f50d7e)) (q (w 0x3a943e187bb0efa 0x218441f855b09a6 0x17242d8815f10b6 0x30fc30584310baa) (w 0x25d4269415f8cf2 0x216c43083f10317 0x237c20987588323 0x38c06e808d110a))))) (q (q (q (q (w 0xf7c34588770d26 0xbc00e815f0c0e 0x12403e8069019e 0x3f042d884e500ea) (w 0x167c03385c90a62 0x2b461f40e38246 0x397444540ad87d6 0xf7c43b84111d3e)) (q (w 0x221c05683f30582 0x1ea443e85350826 0x1f0c3dc81130efa 0x4cc2ad84d31292) (w 0x33c01780e3138e 0x1ad4024807d00d2 0x3f042d884e500ea 0x167c03385c90a62))) (q (q (w 0x19c2e8840d0246 0x2b600e812309ea 0xfc414b83210fe5 0x8fc046890f026e) (w 0x3a0c39787731356 0x1a0437840e38226 0x22bc4568623161e 0x34dc2a9855b01c6)) (q (w 0x1ccc11e840f0f56 0x26ac23787590af6 0x21dc206808d1d06 0x44c27a84e507be) (w 0x57e1db8c2681c7 0x1ea439c876d0fde 0x75629c8abf0f62 0x1f403380cf01c5)))) (q (q (q (w 0x7409180750092 0x2df428340e3815a 0x17e46b78e3308ee 0x14c42a989c31b06) (w 0x75c5ba853483af 0x2ed45fe41d78d6a 0x270c2fc8b0f08ee 0x2d3c63142118aa6)) (q (w 0x16b423d84770de2 0x84451e81d102ca 0x221c1ef8877011a 0x10340eb840f0826) (w 0x33c01780e310fa 0x1f4034853100ce 0x139403a86b50092 0x2b400e812309ea))) (q (q (w 0x27dc31d862081c7 0x2edc3408dc91522 0x1414484a319c2 0x16b422d846b091e) (w 0x21dc04681d102ca 0x19c067802f07be 0x221c00e84070912 0x200c29a840f0826)) (q (w 0x33c5b98a3d16ea 0x139403a804900ce 0x21f407180ad0246 0x2a4a0ebc07d005e) (w 0xc8c04083f50a66 0x2034251888b05aa 0x360c3ab85f91ade 0x21f40eb85531386)))))) (q (q (q (q (w 0x14c403380cf005e 0x13d403a86b500fa 0x75e056801d0246 0x1d64108c08d187d) (w 0x139402480cf042f 0x241a112c1d70246 0x1ad429888cd0c36 0x21da134c6250ab6)) (q (w 0x187c1ef823d1356 0x206419188ea8523 0x17e426a82911152 0x44c298862504d2) (w 0x9a6209840f0aa6 0x1ce4148ce83187d 0x89413486bb0ff2 0x7454886930d02))) (q (q (w 0x12403e8067019e 0x101c056812300ea 0x8960eb811301c6 0x26ac6e4824910ed) (w 0x1884340823d0dea 0x104c46f86330c36 0x35bc10b8113081e 0x12403380cf044a)) (q (w 0x7409184f509ca 0x154c0eb80e3015a 0x44c0ea80750ab6 0x33c00e867903ae) (w 0x139403a80490722 0x39ac03488650246 0x1f4458802f00ea 0x29747ac85f8815b)))) (q (q (q (w 0x20ac4c88ae081c7 0x34dc55f82d702ca 0x48e2a981130dba 0x1a8c2308c9f1359) (w 0x48c272868d0b4e 0x19e42e4814b01c6 0x1a403380cf003a 0x21f403a80490722)) (q (w 0x1f405688a7005e 0x1ae41b3818c8247 0x244438887b90d7a 0x2bdc00687330e5e) (w 0x21140b2800b161a 0x35cc2d583370d26 0x33c33c84e50d1a 0xbc43e81130b2a))) (w 0x12459f80750ab6 0xc6c01d00fa 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220453289410566),(9,18943588268311194510422012578471608343),(13,846849518089030855946956030024),(14,242),(15,1531968),(16,72846304000435343800713398),(17,8744671025029327503514),(19,544759813981033028476089098418),(23,1499314),(25,794786824587141553511416922129),(27,931034281850569802380910985238),(32,72845750544066088493457553),(35,109412682498185),(36,12483706967),(38,91284893901607603404111910),(39,117277610963797497126060049),(40,4422040710329475402731867395538966),(51,2064562),(52,11946680407),(58,11946360919),(59,544755279439118145865691332752),(60,8966104026350682955926),(62,12953469015),(65,2454453846526542553223684694417430),(66,7890565457170044954704782051983375),(67,12987052816778589241376),(71,936850987342897185),(74,86446276578065225173164058),(77,1013423729169260689),(82,4929197528786737898674918973161646),(83,927837191354318991),(84,963870386419859607),(85,299608693548106155414811566105),(86,120408469332047),(87,1139544310481830008),(91,66498631664601462463430801),(93,139102919499954),(100,9335174031760976093372),(101,708186330525489717430808944659),(103,1458209),(104,76473745663676820716421307),(105,70124486732194071539032199),(109,6509830173),(110,36574286124867380379582496),(111,279803768244540444497489870862),(112,76472675644421508376887484),(113,9335146999716307992783),(128,4482848325663525781442146834940040),(138,42041297796418856933272514776873041942),(139,869298093518168209),(145,68010157828947080208973855),(149,9150666050926625734753),(152,1008911879848984609),(153,7084369466306188484638),(155,164715941464694302614419720960129257177119),(157,9335174025712856965339),(165,1139531114798792861),(169,36558171682005433899783182154179158156),(175,34348745482085125467775979219324438862599016407067),(188,27202970889757340920266758),(190,102814874558598),(197,11843354684208932642848),(198,544759812541669009141711503391),(200,37222278495847171376844260680000602142),(201,1139544311086096562),(202,981886983952629915),(203,123709286916303),(207,1085481323139833991),(208,344403476732454564651113292336939808522271),(210,76473745654659724246352064),(211,9187573043827760636039),(212,511841506800300719987525046715560516452374),(221,121508719665298),(237,1013430876934234263),(244,864778000343957537),(247,123147517157405),(256,711654513232846881),(258,8966131050149953347719),(261,1499166),(264,102809639051279),(271,66498041368780108440174737),(278,7674777890296756781071),(281,222104838832168),(288,1094496220117393614),(294,1581086),(297,19647258389713345988214801),(298,123155906789409),(300,1035929631336022183),(301,1139543211977072800),(304,1139543210836074669),(305,1139544312226996437),(309,7674777888649368551563),(312,1139544310817661106),(322,1035928528602734689),(323,344402147139288738070549533526488022892679),(324,9334894772295497367691),(327,1523827),(328,10552379826725038841878),(330,8375776674842874732559),(332,386576056749472643801173466243810168381466),(333,8523382166934332252302),(335,139104596893867),(340,7674696810111240904840),(343,37478951172067865624117276),(346,11142342363015744405542),(358,995414828620832910),(360,66499000698567076326113426),(363,6957173539756478022558477596229657),(367,1139547611231699154),(378,1080969475564880016),(398,1013428126947156118),(399,7626493056676983223126425174900808),(402,15237960912789815353375),(403,1139544312495481045),(404,139102986346675),(405,1080959577744744497),(406,1139531116678127770),(409,8486488680436113793171),(411,120960977617035),(412,1080969473349263407),(415,118210990121095),(416,8892375597402702815367),(422,69521536658088626178605256),(423,123708950913169),(427,2398324453952106733582),(441,76473745654660274002067614),(442,1040445326866129038),(455,1116998273120706712),(470,1134992872366907451),(472,2064577),(476,436899197472727065),(482,106115557032093),(484,869295894763380881),(503,8855410050012112601245),(513,19647258430245742634549270),(514,216059672625224),(522,5131994359914743288121347778273306),(533,2515298589180368854316871556759578),(534,586849774873455586068528357398),(544,1080987069898670224),(559,7564079388915934544008),(564,121510666289355),(569,67704310532953211710930976),(570,12987016787981905428497),(581,1531934),(585,19646778751849431402987537),(587,954876934147858567),(598,105563586043937),(599,34155733468823776454246414),(607,116562259992721),(616,72845344589573134576918664),(617,12987052816778924843040),(624,8265006121922442952737),(630,1085487920612253835),(644,846853145309220564801958363154),(647,12987503189936136970272),(651,28110329535413350150782982),(663,73752592536779443454320793),(693,136903762043084),(695,1139534415615697111),(702,132506251927705),(710,1117015867454570648),(712,1013430876330262673),(713,74961665925842512922214550),(717,222846738377532443350045777935),(731,12987070831177367224352),(737,37480131907821365445066780),(745,121510733349021),(748,9187491980133442781341),(754,41875225666782005104206695762565955729),(756,75264524637605818181296335),(775,1042418959786412277015595376678),(788,13208413748962376736809),(791,36271648864101102483046444),(804,9187577558973267247304),(816,34156139369260888915304480),(839,9335147000265996673211),(842,13872496542212319518776),(852,12987516755712211083296),(864,76473745663681218024767700),(874,1008911880251736097),(875,56825306493165181198278796),(877,307043587449308484196945321990),(892,4888575734109611359928573638164505),(894,213856219643910),(895,8486466158039661658246),(896,216055242899462),(897,216057524879400),(899,213308745809960),(900,34456525915544702910005266),(901,222652312666118),(903,224853617901608),(904,3449143),(905,34155991687204313848217632),(906,3514655),(907,3547439),(908,1085494518957547689),(909,5131915129334377348525698933186592),(911,123708548259985),(912,3318037),(914,3449113),(915,3514649),(916,3547417),(918,3416349),(919,3383583),(924,3547423),(925,9335174031211086225629),(926,9335038901779036364947),(927,3187015),(928,213310893555784),(929,164380478373928),(930,1139547611231617208),(934,1040449725516931207),(937,3481903),(939,139103321661585),(940,26297162157928485549760526),(941,3186995),(943,1819518576525467666),(944,96718677764131256539545629),(945,3285347),(946,2892087),(950,3547447),(951,9150548930945954291766),(952,136355885244595),(958,3547457),(959,3318087),(960,3099395317538511470598),(961,222656742391880),(962,1824024375511933004),(964,76171477306276165937881288),(965,224306009833544),(966,102266997989527),(968,72846340893923491622494343),(972,34156139369251542462447686),(974,3481935),(977,3187027),(980,3383639),(981,3449175),(983,3514711),(986,1103480874954039442),(987,1950094376806252576),(990,10588822942266880737311),(991,34230825868731988208249214549339930655),(992,34156139261156903793066016),(994,34456525915544701768908806),(996,3383655),(997,2941263),(998,3481959),(1000,33853797224871843798065196),(1005,36574175493949131160223792),(1008,1400667868462891030),(1014,8486488679886492393677),(1016,36574286124867380446691360),(1021,86441553801710807428620317),(1022,76473708761179823231574216),(1023,133605831188693),(1024,9298276030114096889970),(1025,3383631),(1041,702645109115854879),(1047,963870386016215063),(1062,8486340030308973068315),(1065,9150404801458388541468),(1066,9297870667660967288857),(1076,126456320942227),(1079,6715398548333900587023),(1080,14832836817),(1082,326708294157513406181957256344753058005006),(1084,136355885326525),(1088,963870386419859479),(1098,9150593984536695742522),(1099,8043712773423704948871),(1104,1008911880251703329),(1116,119860593377358),(1123,1117015867252736089),(1124,8486466127797655748697),(1127,8302021236950171861131),(1128,123159932829755),(1129,1585388571379499040),(1131,10551893412126692392977),(1134,16913219770),(1143,9150620988537844391975),(1150,792357796324581029851909455904),(1152,113813011112078),(1153,1445673074652561422),(1154,9150449853946866901047),(1155,9150621011627119288416),(1156,3088695),(1157,871584749913088801011032358944),(1158,10551749296938616537105),(1159,19647110820264355939139598),(1160,3449209),(1161,3088705),(1162,299616552525263421529146122272),(1163,596758433233301089616807788576),(1164,1292599621294161976),(1165,119311441690777),(1166,3383599),(1167,36574286124865180886564896),(1168,12986944725439260139551),(1169,13872496542763753201752),(1170,2892063),(1172,1117024664621293736),(1173,2398324453952576544793),(1174,9150666051479267770566),(1175,972895730972352647),(1176,119311240405195),(1177,977397681265098894),(1179,990912328638808198),(1180,63174011941252126548869255),(1181,11142297321521979711530),(1182,11806425149669892284448),(1184,114363101405199),(1186,968386083359498375),(1187,1008911880251637793),(1188,542278793642921171429886263318),(1189,1094477525801844870),(1190,11437526296992653131814),(1191,118211527385238),(1192,8892366588004559020166),(1193,14508844018487257410519057),(1195,10551974489564368805902),(1196,837771247731761298),(1197,220455571390504),(1198,8154325639884241059904),(1199,76472675527300427052957836),(1200,1040449725315334286),(1202,1121523864993988761),(1203,1139547611231568050),(1204,19647258394216945615552526),(1205,106115288629401),(1206,1013424278857834649),(1207,8523382168583667310797),(1208,6752269527285920596103),(1209,3514721),(1210,2892097),(1211,1445708812874547232),(1212,1139543211977146528),(1214,707150362641645626),(1216,10551974491763392094230),(1218,1013431426891784399),(1220,1040449725382910154),(1222,1139534414675706009),(1223,139103322218696),(1224,1139531116141191322),(1225,1094495120471548102),(1227,113810124980367),(1228,1013430876330262681),(1229,986406526565703831),(1230,120407194820742),(1231,3383607),(1232,36574286156372784414244886),(1233,1445722008624758840),(1234,2629943),(1235,19647073926779507122053142),(1236,26296202859679909463449626),(1237,195611453197918226425913270294),(1239,2810143),(1242,2547999),(1243,1135043461982617789),(1244,1292563332980850710),(1245,7896026205551691227270),(1247,2810191),(1248,139103053766856),(1249,9150593984536427307062),(1250,2892119),(1251,9150593972441799458873),(1253,986403780940742794),(1254,986402131471908998),(1255,1139547611231699122),(1256,19647258394225192422604814),(1259,1139547611231748312),(1260,23879015370789649801011222),(1261,9335174030110903435433),(1262,1139543210634641553),(1264,26599578080260235488075790),(1265,1786031),(1266,1786042),(1267,8855450582408893153424),(1269,1139531116342124698),(1270,138548934615101),(1271,13208413754460270542886),(1272,66196252509633430609363084),(1273,14508844000472858901004302),(1274,72846340956976084891861126),(1275,132505111175335),(1277,132505715417264),(1278,3481969),(1279,1040445877024571527),(1280,11806208971939372072977),(1281,8043712772873949134986),(1283,1135039612819316912),(1284,24181431311140196295327758),(1285,1116998273120780461),(1286,64987400504012844940984455),(1288,65289669010057027776749704),(1289,113812742193233),(1290,240186966941167111731060932625),(1292,1918659564040838266886),(1293,6862832853051513225232),(1294,13872496542762679066649),(1295,455616342022563348727372857480),(1296,455612715245090992391564951686),(1297,105561236906039),(1298,136352327213111),(1299,19647258394225192691040270),(1300,936862532081139847),(1301,4464580488031405129753),(1304,132505379938511),(1305,85222285721734),(1306,13872496542762075086873),(1307,108202661326189092844003375),(1308,11806461178466844147744),(1309,931005871429744064899861381174),(1310,710654055225011279457386168352),(1312,1139531116342493384),(1313,109411541598346),(1315,1445686270402904086),(1316,19647258430258388293386262),(1318,139104060407989),(1320,1103514963975757970),(1321,1085481323139809415),(1323,1085497268072218825),(1324,1080987069696835665),(1327,1139544860908855483),(1329,11438017184404234190895),(1330,1499182),(1332,8966131047950527881366),(1334,7969961830324536705174),(1335,1094495120404332698),(1337,1040449725315760270),(1339,118211594215559),(1340,66800678634040638034854036),(1342,9150670557827942711496),(1343,139102785249468),(1344,123709622509772),(1345,968389382498336903),(1346,136904298930380),(1347,14508844000472858901004305),(1348,8154433776310325674119),(1349,123709890977992),(1350,13872496542762007986201),(1351,123623216985036756825120782),(1352,1139544862251253964),(1354,58337054090517623562469515),(1355,8302003221998886633617),(1356,132506252378321),(1357,11437787536558037327910),(1358,123709555318944),(1360,123709823721632),(1362,119310837670039),(1363,29319845722916825407553568),(1364,12987016787981636993041),(1365,1094495120471548054),(1366,42041298039091981039655947453574930446),(1368,1013430326775750810),(1369,12986944727638752886809),(1371,136905573990569),(1372,118211594494102),(1373,36572404367797585294180384),(1374,4316799350066922192914),(1375,26599578134303431016529942),(1376,1085484072322023622),(1377,120410617782426),(1378,6973675491067398676618),(1380,1008889889078911009),(1381,127007620407462),(1382,139104597278893),(1383,990912328639299788),(1384,16926990841650492131688462),(1385,8523377664984039940300),(1386,36574286084320138514333728),(1387,981899081869263046),(1390,1544788004408262688),(1391,29319698144468883111936022),(1392,123709622419609),(1393,1020135437826175646525613670425),(1394,1135039612819579088),(1395,279803768576604364068803043350),(1397,711654513233231905),(1398,1040449725517127830),(1400,114363102093451),(1401,29319698112917294823981078),(1402,26599578080260235488083990),(1403,26599578080272879938953242),(1405,114363102445583),(1406,55616491349509745386070151),(1407,118761685926023),(1408,114363102478471),(1409,1085491219147604103),(1410,8486475169637500305608),(1411,8486479672687237652682),(1413,1121520017039089872),(1414,10551929453568162258970),(1415,130307229155533),(1416,37481017459623294560436276),(1417,15975389310328250949664),(1419,1040455772629557383),(1420,1121530463808970968),(1421,7600770210677578539041),(1423,1139547611231781084),(1424,9298276039463033012434),(1425,36574286156395326617550880),(1426,75264118786712700272099528),(1427,864776900026572833),(1428,986403780672577675),(1429,11437373169657520209951),(1430,123159933567072),(1431,1139544312227045589),(1432,132506990280809),(1434,1040450275608510671),(1435,9187573055923462873261),(1437,96718234826095207838384153),(1438,1135039612819472588),(1439,1094495670428459155),(1440,36271648864106050285371436),(1442,1085491220019650705),(1443,123708816728209),(1444,95669055742095),(1445,1445722007819452472),(1446,299615645461891771489036132384),(1447,596758433233301074223644999712),(1448,981886983818403975),(1449,1139540462862344379),(1451,5132046386646391757549858316468368),(1453,1040449724778430602),(1454,120960977158227),(1455,9187573047126564462797),(1457,1445708812874612768),(1458,1950137255880548374),(1459,139104932995265),(1460,1139531116543705242),(1461,1139544860908806301),(1462,12618009843415447429145),(1463,91819019985034),(1465,1020139065046356348182167224352),(1466,849303339624973870246088081440),(1467,1860102650487037974),(1468,9335174029560409325768),(1472,9150512907648506642489),(1474,118211594018951),(1475,1139544311555858642),(1476,130306356633800),(1477,131956026589296),(1478,972895731106177177),(1479,139103053611165),(1480,132503232192657),(1481,1139544860908757149),(1482,1085494518957662409),(1483,972895730905047175),(1484,132506990485680),(1486,279794095989347741577211330592),(1487,1441249191900151840),(1488,1139544311555875029),(1489,1044962120432017577),(1490,1139544311555596466),(1491,1135039612752437449),(1492,846853145309220565352855535686),(1493,116008611299462),(1495,8892371093253520957623),(1497,127008761258150),(1498,1139540462862295195),(1502,1040450275608092807),(1504,118207768879242),(1506,1085491220020101280),(1507,1085491220020125856),(1508,1089990971021205705),(1509,8117553794013985980554),(1511,9187564034978970435768),(1512,37481017459623292949594152),(1513,8560329705972183711912),(1514,1139544862318362829),(1516,132505379938449),(1518,136903761952921),(1519,708168201471382084932696539167),(1520,103916265373864),(1521,1121523865061171353),(1522,1094495670428213395),(1524,14462706746241732370438),(1525,3579060207452397232153),(1527,65288746528717261354746001),(1531,130306826453197),(1532,9335174031209609765079),(1533,53199119357155448965939336),(1534,986403230916870298),(1536,12322785372643577421855),(1537,12987016787981637378080),(1538,1139544862318100653),(1539,76473745663681218024734920),(1540,76473745663681217957617864),(1542,1044962122311327951),(1547,113809252556943),(1548,1139547611365736648),(1549,986399382491603083),(1550,114363102224523),(1552,1008927827197239452),(1553,1842034374364004401),(1554,123624471480745503006031904),(1555,10551929453568162258958),(1556,819750800968704143),(1557,121510599155912),(1558,990912328639078547),(1560,1121529913046376658),(1561,1094495119531794579),(1562,1135039612819472587),(1563,9187564043225576104141),(1564,9298280541962209190092),(1565,1139544311555907797),(1566,1121528812326559913),(1567,1531950),(1568,1117015867454570701),(1569,9150634522432981614804),(1570,8043748804420351656137),(1571,851282596369686674),(1572,133604757094517),(1573,121510196502728),(1574,8117414157133615882380),(1575,34155991763778153507848224),(1576,113808983597127),(1577,15200626059232449781792),(1578,1044962121035997319),(1579,1040449725315375251),(1580,614091710584567810178229362838),(1581,1139543212782157992),(1583,1121523315305160857),(1584,130306356682952),(1586,34155991763778151293124625),(1587,936862535436583047),(1588,119861331747017),(1590,1932097572630626336),(1591,111611974123661),(1592,4381461043096104420541146531512456),(1593,16926990841650492131713038),(1594,1139544311153000629),(1595,8892375600151817486536),(1597,8117553800061904339148),(1598,1121520016837714127),(1600,9335137992516986142927),(1601,97318457401482),(1603,4612122915974116933661),(1604,1116998272919207993),(1606,977397131509285006),(1607,968387729405624455),(1608,102266796220470),(1609,279798327561762288056119066655),(1610,10551803340134145040398),(1611,1842004685268148230),(1613,123709890822301),(1616,133605831155925),(1617,932356186829086859),(1618,981904030141407378),(1619,12654903332112488210463),(1620,120960977551507),(1621,614086269680446730454357508248),(1622,34155733468823776722681870),(1623,139102986313901),(1624,1121529913046163637),(1625,1085497266528559277),(1626,10551947455322220896270),(1627,1139547611030061237),(1628,76473081472792229632860314),(1629,1008893188419747873),(1630,710614156725252678529719926816),(1631,7933036814230610911367),(1632,968388282986668167),(1633,1139531116342476954),(1634,1085481323207401670),(1636,571996609764109550677863374870),(1638,9335169526511208620205),(1639,11806461178465904492561),(1640,8265082710607321956496),(1641,98416425255046),(1642,73450582442805770187129014),(1643,130304208887976),(1644,1094498968963571890),(1645,1094498968963571893),(1647,73450582456316567458594962),(1648,8523413684433464967302),(1649,968391031765778567),(1650,67707557569739948162424879),(1651,1040450824424702118),(1652,986406529988247702),(1653,1040455773166624934),(1654,986403230916862106),(1655,986402131404865678),(1657,73450766923757856256327884),(1658,69823804979453883109982342),(1659,76473561110659443088392348),(1660,1044962121573064870),(1663,1441257437901815840),(1664,127008760782983),(1665,9298023790046486437952),(1666,9150666052579047956630),(1668,981902930159935638),(1671,963870386017198219),(1672,1089992620221554834),(1673,8486511180284925698087),(1674,9335146996416699236506),(1675,1135039611141693582),(1676,1121528813870399654),(1677,1013428677307007133),(1679,8301967189903332810897),(1680,1040450824827379878),(1681,9298167939323516395550),(1682,995394484165582994),(1683,130304812941480),(1684,626467483646515412481471013068),(1686,1859699),(1687,14508844018487257410486286),(1688,927828394320977935),(1689,13577312602188029632529),(1690,7084234306634415071249),(1691,12617969311018801094687),(1692,62871706577752443885592712),(1693,1121514518809747640),(1694,7600896314770914394139),(1695,12987070831177165439005),(1696,26296202859679909463449614),(1698,119859653853248),(1700,8523328107792261324935),(1701,995415378779332754),(1702,65289410570967669760229511),(1703,1786039),(1704,1508759207657734176),(1705,76473708761179823500034248),(1706,9298276039463033053394),(1707,1139547611231781052),(1709,1139544862250991788),(1710,65289927304997658451706002),(1711,123709286916241),(1712,1139540462124204220),(1713,65289410557456870878118033),(1714,65289410719586457463455889),(1715,1121528814205984944),(1716,160950038534037874867708354574),(1718,130868618266211813188427790),(1719,1085491220020134100),(1720,139104060121269),(1722,1117024664621359272),(1723,138553901662310),(1725,1121524415823773900),(1726,1139534413400637597),(1727,8154442779661491069126),(1728,9150422813659485626426),(1730,1117015863091470423),(1731,75264635367604908268863694),(1733,1085491218744606873),(1734,981898531710288010),(1735,76171514199764864320585902),(1736,837756402579759239),(1737,1013430323420307610),(1738,8302025744398761451680),(1739,1013428127618662560),(1740,65288783476248604570755208),(1741,1013431426891849943),(1742,1013430876397363345),(1743,1008925627905581208),(1745,120406858768467),(1746,7084252339176946802713),(1747,74961702814824861019668632),(1749,123705595469969),(1751,75264524642103368145567896),(1752,136354877808745),(1753,1022437525493801114),(1754,1139540463198101692),(1758,1099011914909573335),(1759,1094495120471548039),(1760,1841989291971141638),(1761,990912328102273181),(1762,995413729243398294),(1763,7674777890850203615367),(1764,139100906021032),(1765,12617969311017995788313),(1766,8486430115490425069607),(1767,8117553796213345206475),(1768,995409880751382663),(1769,1139547611231748280),(1770,9335137981520594567344),(1771,74962293182698311858643142),(1772,75264524642109965081100456),(1773,936862535235395729),(1775,1008893188151312417),(1776,1085481323140030609),(1777,1094495120403939478),(1778,1094502817254269129),(1779,1094495120404390089),(1780,1094502817254269082),(1781,279803768724178316658479456278),(1782,12322780866295170981919),(1783,100949106358957323512569887),(1784,11437373169657520111647),(1785,11806425149670160719904),(1787,968358042658816138),(1788,936862533624889515),(1790,1135043461982863577),(1791,2398328957001978265617),(1792,126456051392551),(1793,8855301948225745174700),(1794,1013431426757140633),(1795,279794095952431733781381193750),(1796,65289927304997659861041304),(1797,9150688561780017922200),(1798,1040445877024596103),(1799,1085484072322023559),(1801,1121530463808970936),(1802,1121530462734844057),(1803,72846304049984285953097870),(1804,810740302440702093),(1805,1013428677307007121),(1807,9187577554025263595719),(1808,1139543208688459933),(1810,9335137990317962666160),(1812,136904835883177),(1813,1013430876934668495),(1814,1860035030454681622),(1816,1396207697464320050),(1817,123709823328401),(1818,1139547611231649980),(1821,132505983983792),(1822,1121520016233693344),(1823,1121520016233603229),(1825,9335174031208602861721),(1827,1823983689688825871),(1828,1139544311153205436),(1829,1085491220019675281),(1831,604188189753721874775044161715),(1832,284752505349182113926925770778),(1833,1139543212715114672),(1837,931043344219167655751412285492),(1838,1085494517279621265),(1840,2064602),(1841,9150512902143969075257),(1842,96718529974000387191210001),(1844,1085494517682217105),(1845,100063678832697),(1846,100061396852759),(1848,11806208971389213605905),(1849,113252852031503),(1852,1049431081818857606),(1855,75264635291046463315312792),(1857,10551893420373096783894),(1859,139104933027954),(1863,9335174031209408135340),(1865,708166386717913395039578611738),(1866,70126220951324129169359015),(1868,1982682),(1869,23878683284360327426474001),(1870,9150404794861318774800),(1872,111225344855148633803726895),(1873,8855419025868774957083),(1875,1837521980522823709),(1877,1085497268139008167),(1878,12618009843414642122777),(1879,11843201539279130247199),(1881,14314966168712985772061),(1883,37783396393906147640672288),(1886,981886983952621703),(1887,8265136759850902552728),(1888,55617266144289887205113992),(1890,1085494517749383337),(1892,34456636623030741790441478),(1893,1085481322938507406),(1894,139104597156028),(1895,113643491624268673533354039),(1896,1121530463137374361),(1897,9003105606937009922230),(1900,990912328639283339),(1902,1523837),(1903,123153423212631),(1904,119859250921496),(1905,119859251167286),(1906,8855473044873370263623),(1907,76473561092630749182853276),(1908,55616380669045303061651592),(1910,123158188507169),(1912,5132066197314019215469570044534936),(1913,255042247670909137507758366745),(1914,1040445323107950673),(1915,2064570),(1917,7121271971551621914777),(1918,72846304009446391815987376),(1919,9150593986187239162008),(1921,1040450275608486038),(1922,8523373161384681005198),(1924,7121285486749087408281),(1926,27202970957311885690724358),(1928,8966104026349407748235),(1929,117657945710681),(1932,119859250855952),(1933,8043492068451037167649),(1934,133605830647955),(1936,1013424279059169433),(1937,1139534415481405600),(1938,8264843959342521901081),(1939,86871082803233),(1940,1094495670428688586),(1941,86871888822305),(1942,126458468450406),(1943,123159664599129),(1944,136353804386393),(1945,12987016787981636984849),(1947,7084387477404552478753),(1949,65289853522512868277403784),(1950,1499200),(1951,86867928424477),(1956,990912328303599755),(1957,990912328505090187),(1959,8302021239699354034383),(1960,8966158070098450620623),(1961,8302021240799134081227),(1963,58035413048530560877863067),(1964,9335147007962980688079),(1965,1139544311488717007),(1966,100065759666233),(1967,8523391177432659263695),(1968,702645114417717281),(1969,1013430327178821832),(1970,1094495670428672206),(1971,702640711069343769),(1973,8523332624586430890122),(1974,8375758671996754477194),(1975,7969961829224621981831),(1976,86441406191734919298015257),(1977,1013430876934234265),(1978,1013428676837245085),(1979,9335065929424584671392),(1980,1302574),(1981,972895731106586825),(1983,954879131560116373),(1984,534854175943384603354314457224),(1985,968390482144624790),(1987,118761685377159),(1989,123158188392481),(1990,85772108046369),(1991,105563586494497),(1993,105563720744993),(1994,123158188458017),(1995,968372336846889098),(1997,972895726811078794),(1998,2064443),(1999,75264635376620353927921863),(2001,9039999091788108751027),(2003,16926990787607296603275286),(2004,65289927079803932852248712),(2006,23878683279857277890461727),(2007,96723215973969593341706272),(2008,1139543211641249949),(2009,1786049),(2010,1433658),(2011,1786015),(2013,8486322008206566809616),(2014,1581114),(2017,1013430327178756256),(2018,1044962120432033961),(2019,7121285482350571135129),(2020,1288108110657085466),(2021,8855473083357954695207),(2023,123323051700608133906350132),(2024,9335147005763957432527),(2026,34155069282443334821085215),(2027,29319698144469983294652438),(2028,65289410679054060817121415),(2029,106690101873919229694304270),(2032,1139534414742790297),(2033,2398324455051618361358),(2034,279800745413397015364444094489),(2036,10551830369978246414353),(2039,113813212414094),(2040,864778000343892001),(2045,8892344074404670046384),(2046,113643491678320666228826199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c52989911a29 0x3ccc233807b1166 0x1ce43dc85ad184e 0x2afc3d887a902ca) (w 0x7459f818d1a6e 0x44c0248067019e 0x2b4453802f10fa 0x48c456855b1022)) (q (w 0x30fa0eac07500fa 0x1f0c39c8c2700fe 0x22b40ea85b109a6 0x12406788110246) (w 0x1f4017887d00ea 0x309c4a0853a8247 0x1f0c3dc87390f52 0x257426984bf0ab6))) (q (q (w 0x1b7406785b10b9a 0x44c2ca807500ce 0x2b4453802f10fa 0x24620eac12300fa) (w 0x38c5868c890aa6 0x22b434981650eae 0x13940c6868d0b56 0x1ad403380cf003a)) (q (w 0x229c017887d00ea 0x754091807d015a 0x119c262822c831b 0x26442d68d15184e) (w 0x2afc3d881650e72 0x44c03380cf1a6e 0x2cfc091802f10fa 0x2b4453804903aa)))) (q (q (q (w 0x48e0c6801d00fa 0x154c2ad80e31159 0x7445381d50246 0x2b403a807d00ce) (w 0x205c7f48c3e8247 0x309c03d8c67097e 0x44c2ad8049019e 0x1d435a802f1386)) (q (w 0x8c37b418d8a62 0x1cbc3b983f10752 0x13d4233800b031a 0x26442d585ad1a2a) (w 0x12459f8123019e 0x19c2a980e3138e 0xbc2ad807d003a 0x105a0c6c0750d6a))) (q (q (w 0x36429e41d58c1a 0x396c17f81d583aa 0x1c1c3bf87eb0eb6 0xecc12f82330e1e) (w 0x1dcc1f883f5062e 0x1cbc00689110f56 0x3e9c005884b0e66 0x63c0c28b0d1352)) (q (w 0x271c089818d02ca 0x19e401780e31386 0x14c403386dd019e 0x2b435a839100fa) (w 0x157c2ad85530246 0x740248b3f00ea 0x204c6ff8c3e831b 0x21fc73187570226))))) (q (q (q (q (w 0x156c0c688bb105a 0x124033802f0ac2 0x48c05680750d6a 0x45451e8bde831b) (w 0x2b5210bc11303af 0x12c34987c5062e 0x309c59580170d1a 0x28f44cf853b09ca)) (q (w 0x10545b98b75022a 0x19c067801d0cf2 0x44c03a80490722 0x21fc7318216822b) (w 0x1ad403380cf005e 0x63409180ad00ea 0x3a9c3be8c24842f 0x3743fc83af0966))) (q (q (w 0x89635e8ad5123e 0x3d2c4068e0d0015 0x1eda116c4a3096e 0x308c38787f90766) (w 0x16f4259878b063e 0x92626985f708e2 0x244449186930d15 0x221c31382490f76)) (q (w 0x33c00e86790c0e 0x214c1b6836b0dba 0x1ad403380490296 0x1d41b2802f1116) (w 0x1ec14d886e8493 0x248416487c31ada 0xf7c116819310ee 0x634067888b0492)))) (q (q (q (w 0x740248217167e 0x1d4091836500ce 0xecc129422d805e 0x28c3878dc110ee) (w 0x67c5298ea71d3a 0x19a124c00d0862 0x120458040bb8176 0x892134c0670de2)) (q (w 0x634067888b045a 0x9a4349814b1082 0x26440b284150016 0x3d2403380750246) (w 0xbc00e8049167e 0x2c707821708c2 0x2cfc05d84611e92 0x9a600e8049042e))) (q (q (w 0x28f418d836d0491 0x3a9c6e08a8f04a6 0xb1c6b687c309a6 0x203403d80a310ee) (w 0x2c006819f14a6 0x10c435a8a311e96 0x2a4434982248493 0x2104124888b045a)) (q (w 0x48c03a80cf005e 0x52c00e8b3f031a 0x2ec134840d0092 0x452112c21700ce) (w 0x48c03a822506ca 0xd940eb4115831a 0x1d403380cf0226 0x3a4a0ebc18d0246)))))) (q (q (q (q (q (w 0x16ac230816515c2 0x5947e442258b4e 0x2b8423089910936 0x14d429c840f105e) (w 0x2dd451e822509ca 0x2c0400542258a62 0x322457084611e92 0x22140718197044a)) (q (w 0x85c59f811503ae 0x33c017801d031a 0x12403e806900ce 0x48c05d80750d6a) (w 0x8f415a888a822b 0x320c43b86210ce2 0xf7c20d86250506 0x1ba430386b9074e))) (q (q (w 0x1a3434886930dda 0x742cf84670b46 0x1c5c4e081230092 0x134c3dd89110f86) (w 0x270c06785b1110a 0x1ad403381150b92 0xbc056887f0a62 0xebc759418d80ea)) (q (w 0x5a466786fd009e 0x74440681110216 0x30cc03d8c1703a6 0x1df439c818d1202) (w 0x21044e084d30f86 0xbc00e887f110a 0x2b403a8049019e 0x17542e485b10246)))) (q (q (q (w 0x57a027c067022a 0x2afc3d887390eda 0x1a4c34684e51a6e 0x33c00e86790d7a) (w 0xd9408980490722 0x42e03a8123009e 0x14ec02580171d91 0xfc46138b0d1656)) (q (w 0x1df439c876d0f52 0x19e408587f90fde 0x1241c880cf003a 0x48c02783650226) (w 0x543e2410b80ea 0x37c459583af0096 0x1db41f88c27161a 0x205a088c77d0e72))) (q (q (w 0xdd414188770926 0x1bb430383a707be 0x24042cf868d0d22 0x309c586807b02ca) (w 0x48c02480cf003a 0x156c4e0804f0226 0x19c2e480750216 0x40ea415f822a)) (q (w 0x1fac3ad8e5b05fe 0x8cc38787070efe 0xfd412f83170766 0x1dcc6f88b2b07e2) (w 0x44c399872f0e22 0x1fe40af818d86ca 0x157c42581110f62 0x7433c810b0ab6))))) (q (q (q (q (w 0x1241c886dd019e 0x4542ea85c9015a 0x48c027836500ce 0x4443e1410b80ea) (w 0x42c45d884709a6 0x17242ea804f06ca 0x19e409181150b62 0xe4403380cf003a)) (q (w 0x13e05680750092 0x18341f889a51299 0x1a6c00d83af0632 0x1e8c3f484e51752) (w 0x1e0c2e1868d0e7e 0x145421d86930e82 0x17dc35f86bd08e2 0x1ec43e187f909a6))) (q (q (w 0x1b74067801d0cf2 0x215c056859500ce 0x1f4027813310b6 0x1d42ad802f00d2) (w 0x1e8473884b88217 0x3a9c2028c230e1e 0x219a08ac5bd08e2 0x12cc206880913ba)) (q (w 0x17dc08a8431096a 0x456160855b09a6 0x4343068abd1299 0x139421a85390036) (w 0x1c3c34687931f9e 0x1afc35e82670d26 0x1ee43dd87a91222 0x19c00e83af022a)))) (q (q (q (w 0x215c05d80490722 0xa5c3b6855b015a 0x42c3be83f107ea 0x1d4027813310b6) (w 0x33c017806900fa 0x8ac60b8c668037 0x2c042308ae1081a 0x3c8c0cb8f4b0016)) (q (w 0x17240718197167e 0x52c41f801b10c2 0x2b405d804f10ba 0x1f40348067003a) (w 0x97c0d4401b8092 0xfd42af83b3009f 0x1fe43b9818d07e2 0x26a47d3872f0f62))) (q (q (w 0xd940b687fb0222 0x97c15740ad8226 0xfc41fa8317052e 0x3e9c586872f0ee6) (w 0x37e205dc1131352 0xb044798e210996 0x42e43b83f5127a 0xdc269875711c1)) (q (w 0x1dec3d4891112e6 0x33c08587730eee 0x37fc40d86b500ce 0x1a4432811310ee) (w 0x22c4017888906ca 0xe9c1ef807500fa 0xf0c05d81650b32 0x19e445f80ad109e))))))) (q (q (q (q (q (q (w 0x19c36e80cf003a 0x22241b280490722 0x1d403e88b1005e 0x4da01bc06910ca) (w 0x90c11f82c3157a 0x2344d5890f1a82 0x2ec0b883df10ee 0xe4403386dd019e)) (q (w 0x1f445883650092 0x1a4432811300ea 0x2b601b802f1112 0x16ec22e84eb0b39) (w 0x6a43ae878505fe 0xecc12f895b0466 0x1dcc1f883f5075e 0x1cbc3d887b30ff2))) (q (q (w 0x1fec08889a91f4e 0x19e401b80ad02da 0x1241c880cf003a 0x1d403e88b106ca) (w 0x222403488650226 0x4dc1234037805e 0x406c853d0826 0x1d1c2ab869b05fe)) (q (w 0x1c0c0d487eb0eba 0xfd412f870f12b6 0xebc1d9872f0ee6 0x1444d48fa7161a) (w 0x1fe43d8819d0226 0x2052056c3650222 0x1dcc39788d70eae 0x238438483af07e2)))) (q (q (q (w 0x6a4546855b1062 0x1fe43d88113157a 0x19e41c883650222 0xebc50c40d9803a) (w 0x3645688a490116 0x30fa06cc11306ca 0x1f44588049058a 0x1cbc0458c26821b)) (q (w 0xfc452487730f8a 0x5a408982310766 0x44c108890e8117 0x43406c411586ca) (w 0x59c0b4808b022a 0x33c00e8679015a 0x1241c880670dba 0x22c4017888906ca))) (q (q (w 0x1a4432807500fa 0x2af2045c01b006e 0x350409b82c301aa 0x26ac121823f121e) (w 0x2ec1ef8877011a 0x19c36e80cf0116 0x22c41b280490722 0x2194089807500fa)) (q (w 0x22e017888900d2 0x267c613859b1655 0x205408587730e5e 0xe9c1ef88771bfe) (w 0x212405d83c302ca 0xe4403386dd019e 0x1f445883650092 0x1a4432811300ea))))) (q (q (q (q (w 0x22fc01b802f1112 0x2382056c01b0116 0x127c25184c9010e 0x37043d38509081e) (w 0x44c6ff8089102a 0x1f0c3d8808b117e 0x1d41b280370222 0x1f4458802f1112)) (q (w 0x19e406780490722 0x21940568167003a 0x30fc03d80690036 0xecc0d440bb8092) (w 0x4343b9855f07e2 0x243c6a0872f031a 0x19c36e80bb184e 0x1fe43d8808b0226))) (q (q (w 0x1d41b280ad0222 0x1f4458802f1112 0x1241c8806910ca 0x2ee00e8679019e) (w 0x1dcc2af804f07e9 0x2c341d9872f031a 0x2ec02889a91f4e 0x67408887b10ff2)) (q (w 0x44c01b808b015a 0x2224458836510ca 0x1241c880750036 0x19e4017806900fa) (w 0x19c36e80cf003a 0x1f4449e8c3e8037 0x1a6c4f2860b0802 0x1a2c3f584f90c0e)))) (q (q (q (w 0x99c349870f0d1a 0x19e43f786bf0d7a 0x6c46580670dba 0xde06783f5003a) (w 0x182c3038cd913c5 0xd0c1598877048e 0x19e438187090e8e 0x12600e801b1196)) (q (w 0x7433c86050c51 0x270466b86f6809f 0x1a3420f82bf0d4a 0x278c27c855100f2) (w 0x1d743b1804f11d2 0xb144a6887705fe 0x1ec024825d04be 0x74407f8109021e))) (q (q (w 0x1cbc4cf87c9039e 0xebc1d982c1006e 0x19e41f883f50752 0x6c4658067019e) (w 0x84445f4037803a 0x2794028c961009f 0x1a3434584f90c0e 0x1af407f807b0d26)) (q (w 0x1cbc48881cf03a2 0x33c01b87730eee 0xde00e801b1196 0x279456a84f91891) (w 0x232c06783910756 0x2222034c01d0036 0xde0178069006e 0x330c52084651465)))))) (q (q (q (q (q (w 0x152c303841f19e6 0x13e466c8dbf1326 0x6c465806704e2 0x4123407d803a) (w 0x1f443848747127a 0x99c1d783b30e06 0xd141f883f5087e 0x244438887730d76)) (q (w 0x73c7d387330e5e 0x3fc03d80508003 0x279406781cf03a2 0x14600d88cb00fa) (w 0x1c0c49e8be90685 0x10fc13387d10e12 0x435d8109021e 0xfc41d983af07ea))) (q (q (w 0x253408482fe8003 0x1d6c4ad825f1f4e 0x144434d87e50fce 0xfd41d783b30002) (w 0x2444388877307e2 0x182c02887330e5e 0x1b74067801d0cf2 0xe44017888900ce)) (q (w 0xdc2a9807d13ca 0x1461218c3e8003 0x7440428c3f13c9 0x1444a6876b0e2a) (w 0xecc13387070e12 0xfc41fa86bb075e 0x33c33c87730fde 0x1f44f283911112)))) (q (q (q (w 0x1a4c47480370aa6 0xbc00086070d16 0xb140244085803a 0x22241d783b3187e) (w 0x1264f28391005e 0x23445f8a310ce9 0x189c47983df10ee 0x1ddc48886bb0c4a)) (q (w 0x33c160804907e2 0x19c47489e504e2 0x232c303868b0d26 0x354a024c01d0036) (w 0x23cc0278a311a12 0x1ddc48886bb0c4e 0x267c0e8804907ea 0x42408780850e5e))) (q (q (w 0x1ad413880cf01fe 0x154c03e888913ca 0x1a4c03388e9006e 0x232c00086070d16) (w 0x12600e802f0036 0x23a402480511f4d 0x1f44f288890002 0xbc06780370aa6)) (q (w 0xde0178e6a8003 0x378c2a8818716b5 0x1c22024c4f91e22 0x20dc12f813d019a) (w 0x3fc08e8347068a 0xfd444488650092 0xecc3be87290eda 0x1af456a87f9075e))))) (q (q (q (q (w 0x181c2a9869300d2 0x13e466c807d0d1a 0x6c46580cf0cf2 0xdc000801d005e) (w 0x13c24589e4809f 0x213a000c0370002 0x494005818913d6 0x336430380490252)) (q (w 0x232c0338fb709f2 0x24da027c01d0036 0x213c04a85d517ca 0x13e4033888910ca) (w 0x74017801b1196 0x1a4c35e87f90e72 0x13e403e868d0aa6 0xdc00e801b1196))) (q (q (w 0x152a028c001009e 0x71c07d8141029e 0x1745398241038a 0x1a6005806300ae) (w 0x9045c78d211669 0x8d415082570dee 0xe9c0348009051a 0x1a44352860702fa)) (q (w 0x6c46582710d1a 0x19c1e183df005e 0x1bd2034c9e5003a 0x181c3408a730482) (w 0x9044808b8e810b 0x206c16389528117 0x7140e380fb0432 0x15c0428ba50116)))) (q (q (q (w 0xe9c5a4828300c6 0x13f400581810512 0x33c1ef887700d2 0x7400d88cb04e2) (w 0x15e03389e50786 0x280421080411035 0x1dcc2a9823b081a 0x1cbc51e8fb10ca2)) (q (w 0x23421581d111e6 0x1bd435286f70dba 0x744f2884f0786 0x1a625f8cc08083) (w 0x206c732807f1205 0x21dc02088bf00d2 0x232c13880cf07be 0x222401b801d0036))) (q (q (w 0x15c03389e5005e 0x40278865109e 0x32f40e7404180a2 0x2b04081856711e6) (w 0xcfc470846d106e 0x2e3c2ef85e3084a 0x15c00280410482 0x232c0338271019e)) (q (w 0x222401b801d0036 0x213c0278865005e 0x297a000c00100a2 0x7c4f240418d26) (w 0x16aa028c001009f 0x1bda02bc3a10dda 0x9c479480271712 0x6c46584f900fa)))))))) (q (q (q (q (q (q (q (w 0x1fc2013c067003a 0x17444ae891b1912 0xf5402b80270b62 0x1ad403386dd019e) (w 0x1f42a985950002 0x14427c868d0d26 0x74017801b1196 0x22fc60188f2804f)) (q (w 0x24c423083f90cea 0x2fdc4708a410dee 0x246c2b985770ba2 0x28d435c88370c4a) (w 0x1ccc39789110f72 0xf6c432829503a2 0xf6443b855309f2 0x9c44488b1003a))) (q (q (w 0x336403e868d0d26 0x33c000805109f2 0x6c465806704e2 0x2ba000c01d005e) (w 0x19c00d88cb09f2 0x3f146e44027803a 0x33da028c60713ca 0x15c40288e350bc6)) (q (w 0x275c6e9853f0ad6 0x1a744b3860701a2 0x9c4f288f7139e 0x232c03382710002) (w 0x356a000c01d0036 0xa7c1208483034a 0x19c34e8e351aae 0xe9c00e801b1196)))) (q (q (q (w 0x2794000816507aa 0x8c5a48a7280a3 0x1bcc14f86070482 0x232c033868b0dea) (w 0xf7c1d3801d0036 0x15e4f2800102ca 0x1a62a9856f08e5 0x1a4c3038681166a)) (q (w 0x21600e82410b62 0x3e6a034c5b100d1 0x24046b0405d80ba 0x24ba031c063183a) (w 0x18c0058d8d1ac2 0x1a4427e806900ba 0x33c12086e9010a 0x7400d88cb00ce))) (q (q (w 0x14447b8037074e 0x40b283d51162 0x17602b869313ca 0x18e4808c610939) (w 0x153c3b98b9f13e9 0x26ac15d80ff123a 0x9c406788e90486 0x19c00e801b1196)) (q (w 0x1a042a34069811a 0x232c0348719083e 0x1a6320801d0036 0x246c1608357106d) (w 0x1944206806913f6 0x22fc0468c9311e6 0x2d24146800500c6 0x1bdc01182a119ae))))) (q (q (q (q (w 0xdc02b86a500ba 0x22c4432805111ee 0xf541f0828310ee 0x9c406783a707be) (w 0x7400d88cb00ce 0x22244f2800102ca 0x5b446a4023805e 0x213c00083e110ca)) (q (w 0x19c4f280230786 0x9c06784728047 0x16ac2e485b10aa6 0x1f4000816500ce) (w 0x8c27c868d0d26 0x3d7400e801b1196 0x1f40138ac31236 0x40b2802309f2))) (q (q (w 0x74017801b1196 0x8e11185fc8003 0x31ea013c47b1521 0xbe7918bc5099a) (w 0x276201bc3c718e9 0x146c5e740518826 0x17679b889880af 0x20ca033c69f1f3d)) (q (w 0x8ea034c2011e4a 0x1540e4407d8652 0x228a02ac19b032a 0x1872042c82906de) (w 0x22c2045c6351d56 0xeb445840418082 0xc243484095913a 0x16c0cd40ad89fa)))) (q (q (q (w 0xd1c18a87c4815f 0x349c58f40bb8692 0x4cc43540cf9c6a 0x356482887a81a3) (w 0x222c459836511f5 0x2f6422284dc81b3 0x3ee33886750ca2 0x42671a82ab163d)) (q (w 0x11d2085c1191dd1 0x1f043bd86e312e6 0x19ba086c2d507e6 0x287a087c67304f2) (w 0x1a945c94111845e 0x48e1818000822b 0x14d202ac0550385 0x2f5454041338826))) (q (q (w 0x187c47441379ade 0x1afc11e86250c4e 0x1ddc4cf89110686 0x23dc0f383f116e6) (w 0x14fc2b985ff1912 0x12041d485530ae2 0x1bc437a88b1161e 0x417c8a5f1522)) (q (w 0x50673088f31112 0x8f41218ceb11d1 0x2dcc0208a348297 0x22241b48e610fde) (w 0x279474c8001060a 0x1a1409b81408083 0x27940008e61060a 0x40c24541379d32)))))) (q (q (q (q (q (w 0x79c020899f068a 0x20dc1b4855305f2 0x418288890ae6 0x15c447b89e51d32) (w 0x2b52020ce610ade 0x22c41d483c31ece 0x1bc45a986f70d26 0x1042ff8d5f0902)) (q (w 0x154c730856f1502 0x15cc41b83690ad2 0x3a6400083051112 0x1062b888f713ca) (w 0x175c4c781971889 0x398474c82410bb6 0xd9407f8a488283 0x22c447b83a90a96))) (q (q (w 0x2d4c58f86f70d0a 0xc1444482f90de2 0x40a085fd03ce 0x1047308e9913ca) (w 0x1a8c1cf86f4829f 0x151c222815f881a 0x1a1c09b41678bf2 0x53c240816709e6)) (q (w 0x398402081410bf2 0x10674c89e50002 0xfc43b9899f14c5 0x1b0443b88f706ca) (w 0x22c41d484ad07be 0x1bd45b58a91172a 0x1a14343840d14be 0x222473082f909e6)))) (q (q (q (w 0x279474c8001060a 0x219209bc04111c2 0x287441b8b8d0522 0x1dac4cf87150fde) (w 0x106445f83051112 0x107c30386890d26 0x151c22489d711ee 0x4730854b01fe)) (q (w 0x1044708e9913ca 0x53e1b2801e8283 0x3a6400083051112 0x300461f416793ca) (w 0x1af41f085ef10ca 0x267c0a0879d0fde 0x1a4c0b383450ed2 0x22fc4eb868911ee))) (q (q (w 0x107c20c84490c0e 0x2384182888905f2 0x103c2a580ff0082 0x473081370a8e) (w 0x39840af8e9913ca 0x4de74c89e50002 0x5064f2839f0001 0x1da43e689ef11d1)) (q (w 0xf7c43b814b0692 0xc1444482f9160a 0x151c207854b01fe 0x57e74c89e50002) (w 0x1da44fe8ea1003d 0x398437b864f13ca 0x7c0a78344803f 0xf7c4c48877117e))))) (q (q (q (q (w 0x152c47980ff02be 0x1a0c23d84810ca2 0x1bd437b88f70d0a 0x4dc20381411c6a) (w 0xc144448e6105f2 0x23844f28e990002 0x7ec245401f8082 0x2cd209bc8b113ca)) (q (w 0x2a220a0c6070d0e 0x3e1c4978d8d08fe 0x3a6400f8241000a 0xd243b285f4829f) (w 0x342456b80ff0946 0x222417c840d0832 0x5045d085b1060a 0xf5409b801f0482))) (q (q (w 0x4730804111c2 0x20520afce9913ca 0x1c5415c8cb5058e 0x59e3b4876b0ea6) (w 0xd0c07f835b02b9 0x3f8c41b81670692 0x2740488865045e 0x12744278d2500f6)) (q (w 0x57c23f84790bc6 0x22c409b814f0016 0x398418482f907aa 0x418288890606) (w 0x90402088e113ca 0x7c4f188771d32 0x53c0a58c3e829f 0x222400f82410282)))) (q (q (q (w 0x279474c8001060a 0x1a0c7668ad2803f 0x29fc43b814b0c0e 0x2224730839f07be) (w 0x279474c8001060a 0x19444794141803e 0xd9441b871b1236 0x21dc04688f71fc6)) (q (w 0xf7c4328e350dee 0xbe473083e1073e 0x3a6400083051112 0x7c02088e113ca) (w 0x5040a5c8bf0482 0x3a641ea88b1026e 0x50602088e113ca 0x3a6400083051c01))) (q (q (w 0x15e441b414f93ca 0x2e741b2836311ee 0x222417c88b1026e 0x279474c8001060a) (w 0x50400f804111c2 0xd944cf8b7282bf 0x52c4584167929a 0x10447083d5026e)) (q (w 0x23da0a5ce9913ca 0xbe473081671c6a 0x3a6400083051112 0x1a746a9416993ca) (w 0x30ac5c7898919ee 0x52c63481690a46 0x29fc43b815f11e6 0x7c2a9839f07be))))))) (q (q (q (q (q (q (w 0xf5409b88b10282 0x4730804111c2 0x16ba0a0ce9913ca 0x306a0a5c5ad1a22) (w 0x864023415f88ce 0x27ba023c0c30182 0x2302060c4910f96 0xb0471d40c39dca)) (q (w 0x2acc3e1877d07ea 0x238441b88cb041a 0xd6c2c385751162 0x374c5b3873b13ae) (w 0x5a631e85b1003a 0x2f8a0b8cc91111d 0x5a477b417d97ba 0x148c4388c7682d3))) (q (q (w 0x6564e089e4831b 0x22220b4cef702d2 0x1ee43d48b6d0696 0x37120cec0011566) (w 0x1e340ce88cb09f2 0x65420380010b62 0x1724470884f01b6 0x39fa0cec01d13ca)) (q (w 0x172434e8dd31bca 0x18847188888834b 0x1f0c223876d0696 0x232c31b8ab313ae) (w 0x139416f8dc50c0e 0x6941ad878d033a 0x65420385b1106e 0x213c06d800105f2)))) (q (q (q (w 0x744f285c911c2 0x13fc30382de81b7 0xdec4eb830b0c6e 0x32dc06d85871c86) (w 0x101c0b489e50002 0x279206dc01d032a 0x1a3206dc0db0baa 0xfc417c877316ee)) (q (w 0x31c0838ac91492 0x6f47708ee31a8a 0x9d41e985d5036a 0x1a7411d8379070a) (w 0x35c41ad83a9003a 0x17cc47041698dde 0x16042a9877b12e6 0x13820cec35b19fe))) (q (q (w 0x6740d2c1e70552 0x232c0b483d10796 0x11342c0857508aa 0x6542d885530b0e) (w 0x23820b4c0db0752 0xfc43bd89731566 0x16c40d288371162 0x115c227835b0752)) (q (w 0x2adc11d83cb07a2 0x36c3778d710d3a 0x6546f288cb0b92 0x67600e816913ae) (w 0x7400086071c9d 0x22b41018816834b 0x6920dacb271096 0x275c31b819d06f6))))) (q (q (q (q (w 0x1bbc6b8869d02d2 0x279406d801d032a 0x374c229874481b7 0x3bdc00e819501b6) (w 0xd4109815a81b7 0x6bc4b8800a82d3 0x22fc1e9815f0356 0x1894185866107ae)) (q (w 0x23cc2d68ca9011e 0x238423d84811ba6 0x16145ee8389180e 0x193c71a85870afe) (w 0x8ec55b8553163e 0x279408480010652 0x7477b869d01b6 0x16b47ab8f22811f))) (q (q (w 0x11ec2408ef107ae 0x18e45bc8607034a 0x2c7c6e984530c7e 0x8ec55b8bf91c6a) (w 0x279408480010652 0x7477b869d01b6 0x2f941e9408f811e 0x23c1c2837912b2)) (q (w 0x279400083290476 0x36c00e8e350212 0x234402e408f9dee 0x36e6a28ee1041a) (w 0x23c45186d911b5 0x65621c829882bf 0x154c2ad8dbf1195 0xef41e181e8833b)))) (q (q (q (w 0x6ae0c28d92834b 0xfba0decd1f0135 0x365c5408d5f09b2 0x13246cb41d5968e) (w 0x3d8a0eac1d5168e 0x1dbc51d41d78bd2 0x222451c88f68407 0x175c6bd42119162)) (q (w 0x355c47a42178bb6 0x8b61b28916844b 0x8c60b0833102b5 0x7ae40d81eb109d) (w 0x2ada123c65314ad 0xbe400042498d3a 0x97e2b08ae284bb 0x2142133c1f31161))) (q (q (w 0xbd20f6c86703da 0x229a134c2a5017e 0x1b8c2fa42839636 0x1dec4fe89730cca) (w 0x17ca144c3f50ef2 0xfcc1f885f5032a 0x1cbc39687730f72 0x720cac3ab0e62)) (q (w 0x9245f041238246 0x3922146ce350e8a 0x262412042918bc2 0x194437b85d108f2) (w 0xa5e5698240852b 0x13e453b8baf04ad 0x8ec35286f5052e 0x91c31089f7057a)))))) (q (q (q (q (q (w 0x103420f863313f6 0x1b22123ca7f052a 0x7fc42542579da6 0xa5621e851683ff) (w 0x2e1214bcbd51795 0x1c7c545429989f2 0xa36084828c853f 0x34646b3826d1bb1)) (q (w 0x1d145428e7e8543 0x39e2152c69d1c86 0x7dc43342a984fe 0x34d2155c8b3103a) (w 0x2012156c8110afa 0xab40f981f70afa 0xb1c03f8d6c855b 0xace28d815a855f))) (q (q (w 0xaee2ec8c7d0bf9 0xaf641d81f310d5 0xc46208527092d 0xbc4136897117de) (w 0xd3c08f80c504d2 0x9a61eb8097006a 0x322086c4b70219 0xf7404740c98d3a)) (q (w 0xb5623f8dd0857f 0xbc61eb83e51141 0x32fa17bc0251451 0x10944a284bf08be) (w 0x79c17fc035012e 0x251a181c11f19c6 0x3b02186c3d707ca 0x148c05b431386e2)))) (q (q (q (w 0x2fc25f80f902b6 0x2de5fd80710546 0xc407c841d0b11 0x8ec125897117de) (w 0xf9436a8313016e 0xc3404b80350606 0x47c15f83d703ce 0xc367ed85f28607)) (q (w 0xc4e1ce839504a5 0x21dc40d889d1ad2 0x1ec04b886507c6 0xa042268c670582) (w 0xf7479e8c430b12 0xddc1258303057e 0xc5e5188dd6862b 0xc5c68282f50501))) (q (q (w 0xc3c14c868719d6 0x28341ac80a307ba 0xc542128a8305fe 0xddc4b881610a4e) (w 0xf5c00382370496 0xbfe1f2811f057e 0x504187c4f90039 0x71218dc11f1506)) (q (w 0x8c47c0823b0546 0x1c620847908fa 0x25c05182f4863f 0x24e412882f48647) (w 0xf5c3238459097e 0x11b2128c41d057e 0xf9408f8ebd063e 0xc6c1ee800505fe))))) (q (q (q (q (w 0x3cbc5a7431f857e 0xd6c51882a711ee 0x8c40b082510476 0x3cf417f8303023e) (w 0x118420682bf0636 0xa9c3374251863e 0x67c52980a305de 0xc8c49940a387ae)) (q (w 0x94462189310146 0xc7c230840d083a 0xafc18d82ff07ae 0x33141918dc68147) (w 0xf5c2c4844d083a 0xf8c17a4251857e 0x47c1eb8323016e 0x8c47c0823b1c1e))) (q (q (w 0x47c00380a304a2 0x3bda051c31b05fe 0x2de15182a70df6 0x56c11d852b0a5a) (w 0xf7417f811f0462 0x2dc11d42518146 0x148c292815906e2 0x47c05182510a4e)) (q (w 0xaca051c3dd05fe 0x35a443540b78a42 0x1d544b984d31146 0xc4c4354251856e) (w 0x2162153c81f1146 0x156c553830d072a 0x353a128c251054e 0xa6464742a788c2)))) (q (q (q (w 0x330c0b286f88567 0x37fc40d819f0996 0x232c055810509ca 0x3bdc2ca801d0566) (w 0xd4c43281f306de 0x20dc1f1887707ca 0x41ee88b111ee 0x2ae15f83d71a9e)) (q (w 0x7dc03f825111c1 0x32bc40d85b10b92 0x28c433982c11722 0x194c15982631196) (w 0xade4328ef7003a 0x43e1318a31021d 0x10341a085830629 0x181c61d82790072))) (q (q (w 0xacc1f2827918aa 0xace0878651023e 0x345420685a5170d 0x3b14320860705ff) (w 0x43c3288b010cea 0xc343348280861b 0x8ec01c810f0566 0xf941a8834b056e)) (q (w 0x22c477b83e310ee 0x2ac1808305023e 0xf5c6a7801d0002 0x12542d34039857e) (w 0x109c58b80310d0e 0xafc22786451382 0x1bda055c27f0496 0x58407e81b30362))))))))) (q (q (q (q (q (q (q (q (w 0x98c20684531fb2 0x2ac58082a70cb2 0x353c01c8007023e 0x8ec13e827f1dee) (w 0x740008301060a 0x154c5cb8f308157 0x1ddc48886bf021f 0x20dc1b781f3127a)) (q (w 0x18941f288650156 0xafc47b83d71162 0x43a055c03911e6 0x3f44791410f857e) (w 0x2d3432781e705e2 0x20dc1b7810f0fb6 0x22c41648ef71a9e 0xafc47b862707ae))) (q (q (w 0x74000830511e6 0xddc06941b18072 0x2ac62a88e90362 0x8ec12583e310ee) (w 0x2ae00e80010602 0xbd410c87570145 0x47c14383e31b22 0x9d41eb83230496)) (q (w 0x28e13c8c5504ee 0x23a405181b114c9 0x2ac13c8c5507ca 0xc046a780390476) (w 0x7400083051dee 0x7cc58987f88147 0xf9431288650d7e 0xdbc0d888e918aa)))) (q (q (q (w 0xf5c4588837021e 0xe447982bf11ee 0x3f2055c3e310ee 0x1c7ec8acd0baa) (w 0x2382069c409023e 0xd6c0d08713096e 0x102443281f701a6 0x24a47b686831036)) (q (w 0x3524312864d1aea 0x1c0028c55162e 0x23dc77b83011a9e 0xb240518235057e) (w 0xf5c45883e310ee 0x74000830511e6 0x1162069c0ab0072 0xc0a01dc41d0076))) (q (q (w 0x313a07ec1e7131a 0x128c7ac88e11e5e 0x22c41648ef7003a 0xa9c17f410f91e6) (w 0x2e5c087803b1602 0xf8c43b8d4f07ae 0x189c11a86470c0e 0xafc47b80d311d2)) (q (w 0x2ac07e803911e6 0x41828ef70146 0x167c566403b803a 0x16c4636410f8d12) (w 0x1dc47fe85ab0fee 0x8646c8810f0d26 0x319440d82690426 0x2b8448d88e11196))))) (q (q (q (q (w 0x21dc6a78b01054e 0x23dc474862707c6 0x3f401c88f3057e 0xc1477b80a30156) (w 0x7401d85530002 0x2382051c0d30c0e 0x28c2518f59189e 0x189c07e803b0aa6)) (q (w 0xb2405580d311d2 0x23dc47983e310ee 0x418288b11dee 0xe415f83d7003a) (w 0x7418280008073 0x7418380008077 0x3b9a051c0390016 0x477b83010ee2))) (q (q (w 0xf5c2d385ad0306 0x2ae233803b011e 0x21dc19582511195 0x1ec048809d18b2) (w 0x106c4808ac11946 0x213c4708207050a 0x17344e085d50b92 0x44588ef711ee)) (q (w 0xec047803907ae 0x7405585b108ce 0x1262051cd4f0146 0x2384142841b1596) (w 0x3bdc05589c10b92 0xd5401d808f11ee 0x353c01c80a3139a 0x2c00e8001060e)))) (q (q (q (w 0xe400e8001060e 0x147c2318ac08073 0x126201dc547179e 0x1c7c7e140a39afe) (w 0x34e6aa8afe8157 0x3f649e89751805 0x3fc40f481bd0da9 0x21e4346410f83ce)) (q (w 0xac647411f988e 0x6866758cf51852 0x3d420d8cf5f0481 0x9040d88a3110e2) (w 0x6ce7bd8b048363 0x2c27e812515d9 0x6f678280a1013a 0x13e4024899b1585))) (q (q (w 0x94670f85468497 0x15ac20680670a8d 0x75611081d480cf 0x9a61e086530ded) (w 0x8341b785671429 0x54e10c815284eb 0x866209855b0a75 0x116c2d88d51091d)) (q (w 0x169a13ec5af0b56 0x1cbc22d87b911a6 0x9f40b281d11412 0x289c00c8f0c84fb) (w 0x1b9c4e8896904a6 0xabc3e185f50b82 0xd1a00cc07f058e 0x15846e5428186d2)))))) (q (q (q (q (q (w 0xa9e1148998850f 0x1ee429d8c510bed 0xace399872f0f56 0x1ff2114c2291e41) (w 0x85c4eb42b7880e 0x379c5454217851a 0xbc62ef85fc857f 0xbd635d83ed0ccd)) (q (w 0x90217fc51f1521 0x32447a42bf857e 0x103420c8dda8193 0x17544af4301897e) (w 0xc1666c88f48607 0x21d2183c5c91a51 0x344c40b811300fe 0x3b42d5430d910a))) (q (q (w 0x1724194830b01d2 0xae2076c9e50002 0x1c4411f8df104ca 0x99639a87530e66) (w 0x96c4bc85c9005d 0x1ec24f8d30805f 0xc4e2038dd48573 0x16aa18ac16d1f4d)) (q (w 0x131c24e431b8b92 0x19fc34888f4863f 0x1872191c4e50c06 0xf346be43319d2a) (w 0xd064b388f4866b 0x1c000894b0039 0x88c0d543438012 0xc1e2ed83068697)))) (q (q (q (w 0x386c05582411c65 0x7cc40240ab8ae6 0x7dc412434f9012 0x23ca1a7c34f0412) (w 0x13e447a43539b62 0xd7e35088f486ab 0x23d21b3c68911e9 0x19e4355436f8d1a)) (q (w 0xdde4a588f486e3 0x23d21bcc68311e9 0x19e4282437b8d0e 0xe1635188f486ff) (w 0x140a1c4c4f511e9 0x1a1447a43938cf2 0xc4633c83108743 0x23d21d3c69f11e9))) (q (q (w 0x29bc47a43098612 0xede33c8a50875b 0x23d21decb2111e9 0xc9c47a43c7965e) (w 0xf3e5af88f4864f 0x23d21f4cba111e9 0x98c47a43eb8ffe 0xfb64c988f484c7)) (q (w 0x2f221f7cbf911e9 0x302447a43f78cf2 0xfee65088f487f3 0x23d21fec68f11e9) (w 0x337c47a440597ca 0x105666d88f48823 0x23d2215ccb111e9 0x273c47a442f9a2a))))) (q (q (q (q (w 0x10d66de88f48867 0x23d221bcdd311e9 0x379c47a44399bd2 0x11266f188f4887f) (w 0x23d2226cde511e9 0x1d1447a44539c6a 0x115e59f88f488ab 0x23d222ecef111e9)) (q (w 0x29a447a427184e2 0x11ae78e88f488c7 0x23d2120c24111e9 0x3d9447a446f99aa) (w 0x11d679488f488e7 0x23d223dccf311e9 0xb7c47a447d8c1e 0x121e4eb88f485bf))) (q (q (w 0x23d2245c73b11e9 0x390c47a448f980e 0x29605288f48923 0x37f2249cfa311e9) (w 0x38c47a44958cf2 0x125e59b88f481c7 0x3a6203cc07911e9 0x19e400e44998cf2)) (q (w 0x69e0d388f4803b 0x23d2024c04911e9 0x30c447a41938326 0x52e33c814a894b) (w 0x23d2084c10911e9 0xdc47a44a79d1e 0x45608a88f4806f 0x23d2067c0cf11e9)))) (q (q (q (w 0x67447a42498492 0x2b605688f4833b 0x23d20d8c1b111e9 0xa4447a4247848e) (w 0xa9615288f48523 0x23d20dec1bd11e9 0x19c47a411f823e 0x81610288f480cf)) (q (w 0x23d2146c28d11e9 0x95c47a44ad9556 0x34e06988f484af 0x23d2258cf5b11e9) (w 0xa6447a424b8496 0x85e10b88f48533 0x23d215fc2bf11e9 0x3a7440840ab8156))) (q (q (w 0xa7e14f8e328967 0x71225cc9e706fd 0x198a0cdcc4d0336 0x213a25ec6651682) (w 0x101c77f44cd9e7e 0x11d41aa8dce89ab 0x102c2958a7889af 0x2fc5ec8e0289b3)) (q (w 0x13941b344db817a 0x88c6ca802289bb 0x17742608d9689c3 0x130611184e11936) (w 0xaee11182bb1c7d 0xcd2270c5cb0481 0x120437b42238446 0xc2a19ac3c31fc2))))))) (q (q (q (q (q (q (w 0x120619486f5073e 0x2f4c319898f11c1 0x21e40458e5305b6 0x8b447b408b9d0e) (w 0x2e3c0da822d9162 0x28c417282e314ae 0x21e41c286931ca6 0x22e04585ed1d0e)) (q (w 0x42411282a31c49 0x113421f866e85b7 0x2e0425584b2889b 0x138e2ad80dd1646) (w 0x138c45689c7122d 0x372271c66f0c4a 0x1a4c47b88e11446 0xb8c15181b50de6))) (q (q (w 0x17542d8865305ca 0x194c4658b990b92 0x194c4e0844d1382 0x23847978b22889b) (w 0x18940da847511ee 0x28c45ec8a9919a2 0x2e6413086710946 0x2b341e582a30d26)) (q (w 0x98c22686f71f62 0x7432982db0ca6 0x22c216dc49904c7 0x83c78c444d9ec2) (w 0xb8c107cd45165a 0x194c72983e104c6 0x13a61718e5289cf 0x139c4a344eb8ca6)))) (q (q (q (w 0x194c72944e789d6 0x1032273c4e705ca 0x362c7c744f38bb6 0x13ac27385df09e6) (w 0x194c37b86f3070a 0x19ca273c2db03ce 0x13ce32983c71532 0xdbc07284d901b5)) (q (w 0xe14378851d023e 0x13cc0da8cb317b2 0xf441e582a3071a 0xcf416d84e70782) (w 0x98c32982350472 0xf0404741b583ce 0x8921c6c1b50473 0x6d41c684e78932))) (q (q (w 0x139a0dac65304c6 0xe361e882630ca6 0x22c4465836501b9 0x98c273c14111c2) (w 0x1bdc2ef85b1036a 0x194c1e886f30d26 0xf44274838d11ee 0xf2c275438d8ca6)) (q (w 0x1aec48983f08797 0x23dc45883d186ca 0x19c431283cb036a 0x98411244e98ca6) (w 0x181c12b42618ca6 0x424743826110e2 0x194c19e84e91ace 0x23da12bc39105b6))))) (q (q (q (q (w 0x1854560426189c6 0xb940da82610116 0x19bc23c85b10796 0x11fc53e81b11196) (w 0x179c16d8c21044a 0x1bdc13186f30a52 0xe3432982570546 0x139c47b408b867a)) (q (w 0xa8c59883d08363 0x194c13486f71146 0xf4447b4257836a 0x179c23f866f0c4a) (w 0x22741e086f30a52 0xe340da82630ca6 0xf2c458808b04ae 0x22c11c82248117))) (q (q (w 0x2792045c2db0ca6 0x1a4c1318c050782 0x122c084408b8116 0x22c19e80ec8473) (w 0x154c56a42578722 0x35444886931ade 0xf1c13486f11146 0x2a6a130c2390ca6)) (q (w 0x1dcc000814f133e 0x98c458836507e2 0x263c52b8ccd10ee 0x2a640da825704c2) (w 0x22c11c8653078e 0x23dc1e5833d05b6 0x22e16d808b0472 0x2a6434981b50459)))) (q (q (q (w 0x89437b86f30a52 0xb6c329808b0752 0x16c434981b10796 0xea437b86f3044a) (w 0x6d41e582db0116 0x339a045c65304c6 0x8340ff41b1888e 0x6d46d288ac836b)) (q (w 0x80443041b5906e 0x11ac072844883ff 0xfc2100c411060a 0x62e0c5820d86ca) (w 0x34b456583890819 0x9431182f71fde 0x8e62e58998845b 0x95e02c80610381))) (q (q (w 0x65c130c01d0711 0xe4073813905ee 0x2194486881a8547 0x23e400c881a85b7) (w 0xe44432830d1162 0x664a388771dee 0x6447c86d31f69 0x12fc518844f02fa)) (q (w 0x741c4828d081a 0x165405488cb17ba 0xbdc2518fef0546 0x9401684a10b3e) (w 0x6601c80e70272 0x23dc470855b1fad 0x232c27280ff02fb 0x4e417b84a30546)))))) (q (q (q (q (q (w 0x6600c803901ce 0x219440d81f911c1 0x66151801903f3 0xbdc00c8261097d) (w 0x8b401c80e70272 0x39c09c802d0056 0xb2c54340198072 0x222440d88e90486)) (q (w 0xb444b426191e6 0x102c01c8139004a 0x6607380190a02 0x702151cca70a71) (w 0xc3c00c42cb8436 0xbda00cc0190282 0x14740ed42e59462 0x76e00c81970a36))) (q (q (w 0x18042ff8a8b1949 0x39c09a821512da 0x18040ec849e842b 0x76c00c85410a8a) (w 0x76417b821483b3 0x641f281db0032 0x76e1f2801883b3 0x14da10ac1d911c1)) (q (w 0x352a187c5f7138a 0x9c378438d8b3e 0x14e42518adc804f 0x4d446383c785ee) (w 0x39c27280ff1196 0x20da1e5c1db03b2 0xf4627288cb16da 0x15042a283ed003d)))) (q (q (q (w 0xd143b587af07a2 0x3fc00e800105f2 0x119c0a0401f842a 0x6407381290016) (w 0x4d42ae83c687a3 0x7c41383d11196 0x76c07384e501fe 0x3fbc02b401f842a)) (q (w 0x4d4050802d05ca 0x15e0ed801901ce 0x1514364803b0015 0x322402b81290a82) (w 0x64073801f06b6 0x8b4501401f83b6 0xb400c80a10056 0x39c0ed81351a1e))) (q (q (w 0x90c4d3402b87a2 0x223c47888b7107a 0x22c41b182888077 0xec4798889106e) (w 0xe2414684bf0672 0x1024324403b8946 0x3de401d8393076e 0x3fc24f83cb191a)) (q (w 0x64050838d042a 0xac0738135005a 0xf44687846d003e 0x1184280401f83b6) (w 0x39c1e8801f0816 0x6200fc01907b6 0x46c4e6802b9f6e 0x7e00c80e7003e))))) (q (q (q (q (w 0x640ef81e319dd 0x265c00f8cee8077 0xc2a02bc01901ce 0x46e0008ef70652) (w 0x640ee801f0941 0x15c0c48a4300ae 0x7e015801901ce 0xe34015c3e10235)) (q (w 0x28401681290942 0x76c00c80e71756 0x312c2908256805b 0x4c40da84c50602) (w 0x128424f8fef07b6 0x76c0ec8d0f0a8a 0xb404e801f03ce 0x352c015401f8032))) (q (q (w 0xac233803a8057 0x39c016801f023a 0x24ca00cc1db0032 0x16ba00fc5430ada) (w 0x151a015c4670306 0x181c237402d8032 0x6401584988077 0x1acc638836e80af)) (q (w 0x6fc295814301ee 0xf5401d40a1838a 0x4e400c8b3500ae 0x47a01dc3d7000a) (w 0x6fc16583bb0932 0x1bc015821b07ae 0xac02d801e8057 0xec0a385791236)))) (q (q (q (w 0x1409781390032 0x26dc1b7401f87ae 0x90402a83cd188e 0x6040c1849907ae) (w 0xae2b685790436 0xeec4f883cd11b9 0xee037821b037e 0x15040a3802b1236)) (q (w 0xf5c002812f0272 0x174c76c402b803e 0xffc1e688dd09e2 0x10c13b840d1e12) (w 0x53409c803b0436 0xee1eb8005025e 0xc442ea83710675 0xdfc120404387da))) (q (q (w 0x1ac1ec82f280af 0x3bec1e281bf00da 0x4bc10d814d0076 0x25aa01dc3d7000a) (w 0x86c01d8163152a 0xac1eb8005025e 0x11a418183b08077 0xf2405381c500ca)) (q (w 0xffc16c806d053a 0x2f8c05040e78436 0xeb41ea89eb00b2 0x16610d83d706aa) (w 0x162032c28b00c9 0x3dc11d8279003a 0x16610d814507fe 0x57c45c82430181)))))))) (q (q (q (q (q (w 0x107c7718f2d1716 0xf542068459081e 0x17f4037844114b2 0x16424c8241038a) (w 0x9e416e88771a62 0xffc073823b022e 0xac00f821b0272 0x3e407b8143028a)) (q (w 0xf5c002812f0076 0xee23280648057 0xeec1eb8c470001 0x1264120402b8056) (w 0x4e202cc14500aa 0x1401581830282 0x18fc4b2402b87ae 0xffc1e68a0680cb))) (q (q (w 0x28610d838305d2 0x1034582852102c5 0x60c01d40c19236 0x29c30388010932) (w 0x9fc060806f09a2 0x19405086350c82 0xf5418583ff079a 0x8dc11a838305d2)) (q (w 0xee1ec821b07ae 0x72469681830481 0x192c0378ce1037e 0x2a942bc891b0aee) (w 0x3dc00282a91b32 0x63403781c880cb 0x140228d991236 0x10c02b406f81ee)))) (q (q (q (w 0x1dc0b1844b0a8e 0x1bc20384090aee 0x8ec07b806512ca 0x3bec1ea82ed05c6) (w 0xf141ec821b07ae 0x6fc0c180588087 0x5144b583d500da 0xac01d83c50086)) (q (w 0x4e4097821b003e 0x37dc00fc3d7000a 0xee0918ef68057 0x4fa021c1070501) (w 0x166238813d052a 0x6659a80191e05 0x1b661b80658ad6 0x1be2e9817f0385))) (q (q (w 0x18e429f8fc5086d 0xe7c11d84a70682 0x6203bc3c1077e 0xc1c2fc40a18ae2) (w 0xa345ea856a814f 0x15f426f40c19d0e 0x1d5c4c683350bfe 0x1ed2073c5df1542)) (q (w 0x47e0e281c7043a 0x30209ac9250b6d 0x7cc41b41438482 0x13ec67441479162) (w 0x21541a588b6829b 0x17e20afc1cb03e6 0x7541a741639abe 0x33020bfc8a103d2))))) (q (q (w 0x148c2c941818996 0x26d461341c38a96 0x20440f8885a838f 0x10da0ecc34f1056) (w 0x2c420edc45d1c52 0x3bda0eec5b50b66 0x57c77b41df87c2 0x77c43681f511ce)) (w 0x239c0ea882082bf 0x21b442a81f503e2 0x3bf 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,178),(1,220453289410566),(9,18943588268311194510422012578471608343),(12,127008090284239),(13,1458263),(14,115),(15,7121154867514808877195),(16,72846304000435343800713398),(17,1013430876934512797),(19,1139544862251253963),(21,64986883959153833083592850),(22,972895730905170071),(23,1139543211977171104),(25,794786824587141553511416922129),(27,1139531664957284466),(28,1695927),(29,2064565),(32,15101280471),(33,11437526309087280939033),(35,515043206896254627164032450700),(36,8523382168580378509426),(38,91284893901607603404111910),(39,1785920),(40,255041945144283810672975011862),(42,4462669911486872350414054800654482),(43,66801195282514881545879698),(44,381131705011954687059855483829009095147526),(46,8265006138415116664865),(49,1067469673812541582),(50,1121523315238363340),(51,75264155635162102235725938),(52,8264852999535111446559),(54,1121528813870309583),(55,66196068168295132548989075),(58,11946360919),(59,76473745609623726764548210),(60,8080642276072411545714),(62,1139531664017686696),(65,2454453846526542553223684694417430),(66,9150422813657874776121),(67,12987052816778589241376),(69,139104395567159),(71,2039994),(74,1135012671697158205),(77,1013423729169260689),(80,1121523315909517519),(81,995415378376646854),(82,4685783854137226491796772124737650),(83,9335092956520511045839),(84,963870386419859607),(85,8302003195060381950066),(86,1017931725836279922),(87,8043618172539877081231),(91,7859263322892843270280),(93,6287829244992428595538186706436102),(96,9335174030110165229682),(97,8855473096552094556231),(100,1139547608681250930),(101,708186330525489717430808944659),(103,9335174018562608398450),(104,9150449851754554531870),(105,76171477238713925323776114),(106,9150449853955188408377),(108,9150666030035837517881),(109,8265123235306245652513),(110,36574286124867380379582496),(111,279803768244540444497489870862),(112,76472675644421508376887484),(113,9335065932173967745138),(115,9335065914028267380889),(118,139103321931958),(125,626470506219332373586554446000),(126,279803768576604373966018437152),(128,4482848325663525781442146834940040),(132,1139547609687761010),(133,64986551913254707258335368),(134,37783101264002722077868049),(135,7637816833862081413153),(136,304924905965468774488509382595634906923144),(138,1139531664151781490),(139,869298093518168209),(141,120958762795154),(143,4969747492410194540301355496652940),(145,1532085),(149,9150666050926625734753),(152,1008911879848984609),(153,12618036865563303231567),(154,10588994101595125514272),(155,119859653124129),(157,9335174025712856965339),(160,1786071),(161,76473745654661374050680946),(163,105563317084191),(165,8080637785666051260531),(166,986406526230118547),(167,126458467311655),(169,4462667441651053929332178511077516),(175,1135027510942375961),(177,1013430876934668433),(179,5131994359914411147643331310567456),(180,65287861012938631364616327),(184,138550948839478),(188,27202970889757340920266758),(190,74961665349310283637850134),(191,7932964729695182004257),(192,1085485721588998279),(197,299610809352780439751368302624),(198,1085495068377948360),(200,37222278495847171376844260680000602142),(201,1139531116543623282),(202,710606902395427608525661249562),(203,123709286916303),(205,4462669911486872350414054800588938),(206,8080281956762583310425),(207,1085481323139833991),(208,69823804979453883109982376),(210,9334903784441547784225),(211,9187464955233519591538),(212,511841506800300719987525046715560516452374),(213,1013430325232271517),(216,127008157278374),(217,8486475169637500330190),(218,1008911880117485601),(221,121508719665298),(222,69823472938063306794721394),(225,74961665952865759953879190),(227,11474266657253639839758),(234,123709487816849),(235,616566985831266862540575596744),(236,864778000075456545),(237,626472923775778646273631125618),(238,307044495029292585181373857844),(239,9298127373939239034905),(244,864778000343957537),(245,85771570913311),(246,8855148809891133005857),(247,123147517157405),(252,123155906691105),(255,8264852999535111446558),(256,8338914727845095194738),(257,7626800098753644282063944331755574),(258,8302021239695461113970),(261,1499166),(262,11806461178467179749408),(263,8265123235306245586977),(264,11807033205447031390240),(267,9335174024612942643314),(268,103367622153040725921095702),(271,66498041368780108440174737),(273,139103321989277),(274,1139547610761625714),(276,1013424279059439769),(280,7969808679346279465096),(281,222104838832168),(284,8302021235297884545177),(288,995415378846400626),(291,626470506182407361891413753970),(292,1139547609419292786),(293,8523382168583465590898),(294,1581086),(296,75264635322574959376261330),(297,19647258389713345988214801),(298,123155906789409),(300,1035929631336022183),(301,1139543211977072800),(302,51),(303,1020135437826175645975857856537),(304,594280738806873760146414362646),(305,1139543211574140983),(306,86743637538542289527496718),(307,105555331112985),(308,1139543211641364653),(309,7674777888649368551563),(312,1139528917520367730),(314,36573585072016539659739153),(318,542281209391555010140188172302),(321,7600923336368410181665),(322,1035928528602734689),(323,12618117929805699014681),(326,1139547609688113266),(327,1523827),(328,1139527816330846322),(331,626471413245720467334988251274),(332,986406525491798130),(333,8523382166934332252302),(335,123709756219537),(336,75264524664630714949877934),(337,240186967199498103152007438358),(338,76473745564587181741637746),(339,1013430876330533017),(341,8855301933380123099169),(342,72846082531392026856136735),(343,15975173127648921772049),(345,710640149700285549333606301718),(346,11142342363015744405542),(347,9335169526511208890573),(348,7674737334260475486223),(349,1121520016166494365),(350,9150296712871999447073),(351,8302030246898474532978),(358,995414828620832910),(360,66499000698567076326113426),(362,121509928083591),(363,6957173539756478022558477596229657),(365,10552249258070979641366),(367,1139547610090717298),(376,1139534415279685789),(378,7627097171416228316218063256559649),(379,114363102060679),(383,9335133486168177008844),(386,1017933926738837618),(387,9335092956520846590159),(388,102816350888050),(390,2676402520823317751747073096962196836840636447),(391,240186967199498103152342990870),(392,837769598262722675),(393,1139543210634739888),(394,225322014140726817328243908630),(395,74962293182698312127078598),(397,1139534415481421978),(398,1013428126947156118),(399,1085491219147604110),(401,97863179329587),(402,15237960912789815353375),(403,1139542662221308018),(404,139102986346675),(405,1080959577744744497),(406,1139531116678127770),(408,8560329705972183736494),(409,8486488680436113793171),(411,120960977617035),(412,1080969473349263407),(415,118210990121095),(416,1139547609016713330),(417,1532051),(422,69521536658088626178605256),(425,136355549855849),(426,120410953375858),(427,2398324453952106733582),(431,136905640812658),(435,134155586912370),(439,134154512908402),(441,76473745654660274002067614),(442,1040445326866129038),(443,842271545871089778),(444,134705409581170),(445,124808731189362),(450,139104664330354),(452,120410819158130),(454,995413179554685074),(455,1116998273120706712),(464,134704335839346),(467,136905641074802),(470,986406529451376754),(472,2064577),(475,1103499570611110003),(476,436899197472727065),(478,9298276030116244635762),(482,106115557032093),(487,9187491979034468393074),(500,1139534964968824946),(501,124259646742642),(502,986407080079966322),(503,9335174018015335997554),(507,981902930294153331),(508,76473745654661923538010226),(509,124259378307186),(510,9335070435223637811314),(513,19647258430245742634549270),(514,990912325082046578),(522,1017933926738862194),(533,1121520564580032626),(534,586849774873455586068528357398),(535,9335038901779036323954),(537,1139547610090455154),(538,1099002568590942322),(539,1139547610493157490),(540,1049459124130234482),(543,986406529921523826),(548,986406526230118514),(550,864776900563828769),(553,1139547609687883890),(554,1139547609419415666),(555,990912327095312498),(559,7564079388915934544008),(561,8302003222002040750194),(569,990912328840626290),(570,990912328974811250),(573,69823546729544850863652978),(574,1042382087290659613793833115686),(576,9335151500564605853842),(579,1139547610493419634),(581,9335174030110500823154),(583,76473745654662473360932978),(584,9335174009766783688818),(585,9039895508444775866482),(586,1135043461982658675),(587,9187564043226246914162),(588,1785971),(594,1121520566325100658),(595,9335174016363585175666),(598,986407080079573106),(599,34155733468823776454246414),(600,1139534414810308722),(601,9150449851753615007760),(604,594279228978066643760893263987),(606,7464223873909382567510261274902572),(607,116562259992721),(608,1013428127551463581),(614,86871888371745),(617,12987052816778924843040),(618,1117015867454496920),(619,8117553798962124275826),(620,8154420248466060157078),(621,35228436569034580907816840072040382600),(622,134155586125907),(624,8302030246898272804978),(630,1085487920612253835),(647,12987503189936136970272),(651,28110329535413350150782982),(663,73752592536779443454320793),(693,136903762043084),(702,132506251927705),(710,1117015867454570648),(712,1013430876330262673),(713,74961665925842512922214550),(731,12987070831177367224352),(745,121510733349021),(754,41875225666782005104206695762565955729),(756,75264524637605818181296335),(791,36271648864101102483046444),(842,13872496542212319518776),(852,12987516755712211083296),(874,1008911880251736097),(875,56825306493165181198278796),(877,307043587449308484196945321990),(895,8486466158039661658246),(896,216055242899462),(901,222652312666118),(904,3449143),(906,3514655),(912,3318037),(914,3449113),(915,3514649),(916,3547417),(919,3383583),(924,3547423),(926,9335038901779036364947),(929,164380478373928),(934,1040449725516931207),(939,139103321661585),(940,26297162157928485549760526),(943,1819518576525467666),(944,96718677764131256539545629),(946,2892087),(950,3547447),(958,3547457),(960,3099395317538511470598),(961,222656742391880),(964,76171477306276165937881288),(968,72846340893923491622494343),(972,34156139369251542462447686),(974,3481935),(980,3383639),(981,3449175),(983,3514711),(990,10588822942266880737311),(991,34230825868731988208249214549339930655),(994,34456525915544701768908806),(998,3481959),(1008,1400667868462891030),(1014,8486488679886492393677),(1025,3383631),(1041,702645109115854879),(1047,963870386016215063),(1062,8486340030308973068315),(1065,9150404801458388541468),(1076,126456320942227),(1080,14832836817),(1088,963870386419859479),(1098,9150593984536695742522),(1104,1008911880251703329),(1123,1117015867252736089),(1124,8486466127797655748697),(1127,8302021236950171861131),(1134,16913219770),(1143,9150620988537844391975),(1150,792357796324581029851909455904),(1152,113813011112078),(1155,9150621011627119288416),(1156,3088695),(1157,871584749913088801011032358944),(1159,19647110820264355939139598),(1160,3449209),(1162,299616552525263421529146122272),(1165,119311441690777),(1166,3383599),(1169,13872496542763753201752),(1172,1117024664621293736),(1173,2398324453952576544793),(1174,9150666051479267770566),(1177,977397681265098894),(1179,990912328638808198),(1181,11142297321521979711530),(1182,11806425149669892284448),(1187,1008911880251637793),(1188,542278793642921171429886263318),(1190,11437526296992653131814),(1191,118211527385238),(1192,8892366588004559020166),(1195,10551974489564368805902),(1196,837771247731761298),(1204,19647258394216945615552526),(1207,8523382168583667310797),(1209,3514721),(1211,1445708812874547232),(1214,707150362641645626),(1216,10551974491763392094230),(1218,1013431426891784399),(1220,1040449725382910154),(1222,1139534414675706009),(1224,1139531116141191322),(1228,1013430876330262681),(1230,120407194820742),(1231,3383607),(1232,36574286156372784414244886),(1233,1445722008624758840),(1234,2629943),(1236,26296202859679909463449626),(1239,2810143),(1242,2547999),(1244,1292563332980850710),(1245,7896026205551691227270),(1247,2810191),(1248,139103053766856),(1249,9150593984536427307062),(1251,9150593972441799458873),(1253,986403780940742794),(1260,23879015370789649801011222),(1261,9335174030110903435433),(1262,1139543210634641553),(1264,26599578080260235488075790),(1266,1786042),(1269,1139531116342124698),(1270,138548934615101),(1273,14508844000472858901004302),(1277,132505715417264),(1278,3481969),(1279,1040445877024571527),(1285,1116998273120780461),(1288,65289669010057027776749704),(1289,113812742193233),(1293,6862832853051513225232),(1294,13872496542762679066649),(1296,455612715245090992391564951686),(1298,136352327213111),(1299,19647258394225192691040270),(1301,4464580488031405129753),(1304,132505379938511),(1306,13872496542762075086873),(1307,108202661326189092844003375),(1310,710654055225011279457386168352),(1312,1139531116342493384),(1315,1445686270402904086),(1316,19647258430258388293386262),(1318,139104060407989),(1321,1085481323139809415),(1334,7969961830324536705174),(1337,1040449725315760270),(1343,139102785249468),(1344,123709622509772),(1345,968389382498336903),(1346,136904298930380),(1349,123709890977992),(1352,1139544862251253964),(1355,8302003221998886633617),(1356,132506252378321),(1358,123709555318944),(1360,123709823721632),(1364,12987016787981636993041),(1366,42041298039091981039655947453574930446),(1368,1013430326775750810),(1372,118211594494102),(1373,36572404367797585294180384),(1376,1085484072322023622),(1377,120410617782426),(1378,6973675491067398676618),(1383,990912328639299788),(1384,16926990841650492131688462),(1385,8523377664984039940300),(1386,36574286084320138514333728),(1387,981899081869263046),(1391,29319698144468883111936022),(1392,123709622419609),(1394,1135039612819579088),(1395,279803768576604364068803043350),(1397,711654513233231905),(1398,1040449725517127830),(1400,114363102093451),(1401,29319698112917294823981078),(1402,26599578080260235488083990),(1403,26599578080272879938953242),(1405,114363102445583),(1406,55616491349509745386070151),(1409,1085491219147604103),(1411,8486479672687237652682),(1413,1121520017039089872),(1414,10551929453568162258970),(1416,37481017459623294560436276),(1420,1121530463808970968),(1425,36574286156395326617550880),(1426,75264118786712700272099528),(1428,986403780672577675),(1429,11437373169657520209951),(1437,96718234826095207838384153),(1438,1135039612819472588),(1442,1085491220019650705),(1443,123708816728209),(1445,1445722007819452472),(1447,596758433233301074223644999712),(1448,981886983818403975),(1451,5132046386646391757549858316468368),(1454,120960977158227),(1457,1445708812874612768),(1458,1950137255880548374),(1460,1139531116543705242),(1461,1139544860908806301),(1463,91819019985034),(1465,1020139065046356348182167224352),(1468,9335174029560409325768),(1472,9150512907648506642489),(1474,118211594018951),(1478,972895731106177177),(1479,139103053611165),(1480,132503232192657),(1486,279794095989347741577211330592),(1489,1044962120432017577),(1491,1135039612752437449),(1497,127008761258150),(1498,1139540462862295195),(1502,1040450275608092807),(1504,118207768879242),(1507,1085491220020125856),(1512,37481017459623292949594152),(1514,1139544862318362829),(1516,132505379938449),(1518,136903761952921),(1525,3579060207452397232153),(1531,130306826453197),(1533,53199119357155448965939336),(1534,986403230916870298),(1542,1044962122311327951),(1548,1139547611365736648),(1555,10551929453568162258958),(1557,121510599155912),(1558,990912328639078547),(1562,1135039612819472587),(1564,9298280541962209190092),(1566,1121528812326559913),(1567,1531950),(1574,8117414157133615882380),(1577,15200626059232449781792),(1579,1040449725315375251),(1581,1139543212782157992),(1583,1121523315305160857),(1587,936862535436583047),(1588,119861331747017),(1591,111611974123661),(1593,16926990841650492131713038),(1600,9335137992516986142927),(1603,4612122915974116933661),(1604,1116998272919207993),(1607,968387729405624455),(1610,10551803340134145040398),(1611,1842004685268148230),(1613,123709890822301),(1617,932356186829086859),(1618,981904030141407378),(1621,614086269680446730454357508248),(1622,34155733468823776722681870),(1627,1139547611030061237),(1628,76473081472792229632860314),(1629,1008893188419747873),(1633,1139531116342476954),(1636,571996609764109550677863374870),(1641,98416425255046),(1650,67707557569739948162424879),(1652,986406529988247702),(1653,1040455773166624934),(1654,986403230916862106),(1655,986402131404865678),(1660,1044962121573064870),(1664,127008760782983),(1665,9298023790046486437952),(1673,8486511180284925698087),(1675,1135039611141693582),(1677,1013428677307007133),(1680,1040450824827379878),(1681,9298167939323516395550),(1687,14508844018487257410486286),(1688,927828394320977935),(1689,13577312602188029632529),(1691,12617969311018801094687),(1692,62871706577752443885592712),(1693,1121514518809747640),(1694,7600896314770914394139),(1695,12987070831177165439005),(1696,26296202859679909463449614),(1698,119859653853248),(1701,995415378779332754),(1702,65289410570967669760229511),(1705,76473708761179823500034248),(1710,65289927304997658451706002),(1711,123709286916241),(1713,65289410557456870878118033),(1714,65289410719586457463455889),(1716,160950038534037874867708354574),(1718,130868618266211813188427790),(1719,1085491220020134100),(1723,138553901662310),(1725,1121524415823773900),(1728,9150422813659485626426),(1730,1117015863091470423),(1731,75264635367604908268863694),(1735,76171514199764864320585902),(1737,1013430323420307610),(1739,1013428127618662560),(1741,1013431426891849943),(1742,1013430876397363345),(1743,1008925627905581208),(1745,120406858768467),(1747,74961702814824861019668632),(1749,123705595469969),(1751,75264524642103368145567896),(1753,1022437525493801114),(1754,1139540463198101692),(1760,1841989291971141638),(1761,990912328102273181),(1766,8486430115490425069607),(1771,74962293182698311858643142),(1772,75264524642109965081100456),(1775,1008893188151312417),(1776,1085481323140030609),(1781,279803768724178316658479456278),(1782,12322780866295170981919),(1783,100949106358957323512569887),(1784,11437373169657520111647),(1785,11806425149670160719904),(1791,2398328957001978265617),(1794,1013431426757140633),(1795,279794095952431733781381193750),(1796,65289927304997659861041304),(1797,9150688561780017922200),(1801,1121530463808970936),(1802,1121530462734844057),(1803,72846304049984285953097870),(1804,810740302440702093),(1813,1013430876934668495),(1814,1860035030454681622),(1822,1121520016233693344),(1827,1823983689688825871),(1829,1085491220019675281),(1832,284752505349182113926925770778),(1838,1085494517279621265),(1840,2064602),(1842,96718529974000387191210001),(1844,1085494517682217105),(1846,100061396852759),(1849,113252852031503),(1855,75264635291046463315312792),(1857,10551893420373096783894),(1859,139104933027954),(1869,23878683284360327426474001),(1873,8855419025868774957083),(1878,12618009843414642122777),(1879,11843201539279130247199),(1883,37783396393906147640672288),(1887,8265136759850902552728),(1890,1085494517749383337),(1893,1085481322938507406),(1895,113643491624268673533354039),(1896,1121530463137374361),(1902,1523837),(1903,123153423212631),(1904,119859250921496),(1907,76473561092630749182853276),(1910,123158188507169),(1913,255042247670909137507758366745),(1914,1040445323107950673),(1915,2064570),(1918,72846304009446391815987376),(1922,8523373161384681005198),(1929,117657945710681),(1932,119859250855952),(1933,8043492068451037167649),(1937,1139534415481405600),(1939,86871082803233),(1941,86871888822305),(1943,123159664599129),(1949,65289853522512868277403784),(1959,8302021239699354034383),(1961,8302021240799134081227),(1973,8523332624586430890122),(1975,7969961829224621981831),(1976,86441406191734919298015257),(1977,1013430876934234265),(1978,1013428676837245085),(1979,9335065929424584671392),(1980,1302574),(1983,954879131560116373),(1984,534854175943384603354314457224),(1985,968390482144624790),(1987,118761685377159),(1989,123158188392481),(1990,85772108046369),(1993,105563720744993),(1994,123158188458017),(1995,968372336846889098),(1998,2064443),(2003,16926990787607296603275286),(2004,65289927079803932852248712),(2006,23878683279857277890461727),(2007,96723215973969593341706272),(2008,1139543211641249949),(2009,1786049),(2013,8486322008206566809616),(2014,1581114),(2019,7121285482350571135129),(2021,8855473083357954695207),(2026,34155069282443334821085215),(2029,106690101873919229694304270),(2033,2398324455051618361358),(2034,279800745413397015364444094489),(2039,113813212414094),(2040,864778000343892001),(2045,8892344074404670046384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd120afc15f1cc1 0x3bda0f1c71104ba 0x2c0c780611482 0x2ae42a880e90852) (w 0x50400083550892 0x7c62ae85f680c3 0x8561a289b5039d 0x16c42e484d311c5)) (q (w 0x8b648486bc8437 0x128c0cb85f511c5 0x84c04c81e484af 0x84e12180428133) (w 0x87468d8e051331 0x365c2ed85fe84ef 0xc6421d81dc84ff 0x1af435f85f30b6e))) (q (q (w 0x1ccc39789110f72 0x7760e78af3042a 0x1a2140c2f90689 0x2400f40698396) (w 0x1a603481fe803f 0x33ba02bc0571a95 0x94c45841ff88ce 0x3fc2129c8651036)) (q (w 0xa3a144c947055a 0x181c100428b87be 0x29cc1ef828b052b 0xa2e01c809f08ce) (w 0x4444178d8515e9 0x44c51284028223 0x222214ec8b11112 0x38541ad889d1ca2)))) (q (q (q (w 0x2541158865053a 0xedc28d8a910bfa 0x65c25d85a70712 0x2418f809b1516) (w 0xe4465849d1202 0x594233809f0516 0x6241ec810f031e 0x63c047409b8306)) (q (w 0x282c0228110853b 0x1bdc43283d3046a 0x240403184bf149a 0x1164658139093a) (w 0x116022840b05fd 0xc3c031caf510c1 0x8dc51088811b0a 0x148437a8ee7065e))) (q (q (w 0x13b4518822f0a3e 0x29044e084e5008a 0x128c651840f1202 0x594233809f093a) (w 0x140048139031e 0x60c0c483d9021e 0xa2c465829d0136 0x2b7c03140458072)) (q (w 0x22c4201886480c7 0x232c03189c3144a 0x3440c8886a80c7 0x18e46580631cda) (w 0x2194444811302f9 0x18c2d885a709ca 0x26c14e8045012a 0x12742518ca3081e))))) (q (q (q (q (w 0xa2c4658467013e 0x43c0c781650072 0x33bc0c1818907b2 0x2182022c467013e) (w 0x7e2031c877061a 0x2560ff809d0122 0x8c15d85211955 0x172c0ec85a90382)) (q (w 0x14c04884670472 0x2540f381ff013a 0x26142e382288047 0x3fc4029caeb054e) (w 0x27404880950046 0x8a4575402383fe 0x172c4c285c71fe2 0x16a47a785fe8137))) (q (q (w 0x79c01180950136 0x7fc04e809108ce 0x25673682608047 0x26e233801d0759) (w 0x27e20787591111 0x24403d80951582 0x26c465802303fe 0x16bc2d6851d09ca)) (q (w 0x11443b803908ce 0x24404f80a48123 0x8c0ff807b008a 0x240a580391196) (w 0x16bc2d684e50136 0x7fc04e886508ce 0x1bfc14782008047 0x16c01c8467000a)))) (q (q (q (w 0x1163038023031e 0x8c048c18f051d 0x13644ac836e812b 0xa6c1c483370a52) (w 0x60c0048cbb00d2 0x16c53989bb031e 0x79c00281890072 0x1a6022802308ce)) (q (w 0x3e4c03484c900a5 0x16c24e81890306 0x14e04a84670046 0x1a6011818910c9) (w 0x23dc2588edf15ed 0x59477b8889011e 0x29cc465849d031e 0x114250840f0072))) (q (q (w 0x14c011805b08ce 0x8e011809100d2 0x162022c3550b55 0xbf43c0405386d2) (w 0x80202dc3450d2a 0x3dc44144069815a 0x3c4a048c89310b2 0x25677b8f2f0eae)) (q (w 0x248c099869309b9 0x238c6d588388137 0x7b415581fb03e6 0x17ca04ec8b310ce) (w 0x1ea44b985391b46 0x5e204fc7730ef6 0x12c09f80cb001e 0x3c2da8516814b)))))) (q (q (q (q (q (w 0x4f42f985f7087a 0x1dac3938973027e 0x31cc1a282150096 0x162068c10303ea) (w 0x17cc2fb800f02ea 0x25cc09f81cf12ae 0x40c0fa87270e2a 0x3cc390875e801f)) (q (w 0x7d409e80cd0a32 0x16c3e240cd8632 0x5d400a85b50876 0x73c4ab85f30bee) (w 0x1c8c394872f0f86 0x1afc1a38319019a 0x3c3fb876b143a 0x159c0fa810301a2))) (q (q (w 0x560fa824c801f 0x16e04684a904f9 0x8c2066c2eb1d89 0x20da079c121006a) (w 0x3caa00ac8e1002a 0x75400a410f87b6 0xfdc6cb4015821e 0x138464d85dd0b96)) (q (w 0x377c57584c103ce 0x3c6a087c3db002a 0x77c00e86d108ea 0x17fc54084770446) (w 0x2bac6ef810f0bfa 0x79c41b83db002a 0x12e4015854c802b 0x138422284511f52)))) (q (q (q (w 0x1804260857d1936 0x43e2b985fd0b96 0x5408781eb10c9 0x74055410f83ce) (w 0x2ae0f38015021e 0x246c23b8bfd11b9 0x6ec0db81530aee 0xac0ac81af02c2)) (q (w 0xe0c7e383cd0216 0x541738117007a 0x1cc7c1403d83ce 0x5440a280bd018a) (w 0x2f61ff805501f2 0x2c0e481551f0d 0x38640e240c580e2 0x44601e83c4821f))) (q (q (w 0xffc1be803d0475 0x45e00a81e70222 0xcfc5fd85d30189 0x31a062c00b006a) (w 0x6fc2e98151129e 0x31400f8183038a 0xffc00a811700e2 0x3592062c1e70222)) (q (w 0x46407a806f0aee 0x79c00a8111018a 0x3ac0ab854a818b 0x1c40cd86d70202) (w 0x2408c80f50476 0x179405780468013 0x10345c784bf00e6 0x153c6b1851d00ae))))) (q (q (q (q (w 0x34e2023c0550a96 0x11c48d815710e2 0x12fc063404780aa 0x43a02ac1b900ae) (w 0x152c02a80bd015e 0x11c07c815502a2 0xac1ff837d0012 0x2ac1ff837d0012)) (q (w 0x31401e81e7002a 0x261ea803d078a 0x902015c12115f9 0x3a419d8495059a) (w 0x1bc62681bf0bc6 0x2d405c85791236 0x42c0ae803f0162 0x90201fc0f70232))) (q (q (w 0xcea023c87115e2 0x2e3c0238311092a 0x7242bc85770306 0x7c035815d037e) (w 0x3dc015803f0016 0xf5411d83d706fa 0xb8401e81e7002a 0x2601e83c50012)) (q (w 0x567c08f3b0a95 0x213a015c0ab03dd 0x2182015c02b0012 0x2ac004802b099a) (w 0x4644e082d08013 0xd541f684ad083e 0x2ac00481f88057 0x15dc0908d4c8013)))) (q (q (q (w 0x261ed8008807b 0x24107403f9f16 0x11c00e8448808f 0xa40f083e1063a) (w 0xd32014c1290126 0xcfc2b98f73177a 0x136c0478a0a808f 0x58400a80b7035a)) (q (w 0x1c0048b8d02d2 0x11c01f803503ca 0xf941f08c8f07ce 0x1560f381290052) (w 0x1ae003847f0235 0x1cc242847516a1 0x117c00e806b017e 0xf841f280551236))) (q (q (w 0x11c01f803503ca 0x79c0948029191e 0x4a400e80608053 0x11e6cd8600807f) (w 0x75454b81990bfe 0x3e5202ac007000a 0xa41f080550012 0x4a404981e703ca)) (q (w 0x3c641048d4480ab 0x11dc23a83e100d7 0x2f1c41b894f09be 0x740948463057e) (w 0x79c00480290262 0xb54120406f80aa 0x4c400e8d970bfe 0x1bc004802900aa))))))) (q (q (q (q (q (q (w 0x181c1de409383ce 0x12b41aa85710ad2 0x4c4037827f0126 0xa401f801d00aa) (w 0xa600481e70252 0x103411d84211421 0x2fa01fc07300e2 0x1560f380351f0e)) (q (w 0x79c02a8601128d 0x228202ac0290012 0x79c02a806f8c02 0x1ba02ac0290012) (w 0x1be014800903ce 0x17ec64d81b90079 0x56c07c803e807b 0x251c01a80f302c2))) (q (q (w 0x1540378121007a 0xf6014800903ce 0x79c01e86010da9 0x3bb201ec0290012) (w 0xf42b9803f8012 0x7540ec403d8052 0xf402ac8a103d2 0x3dd201ec0290012)) (q (w 0x7644a38ff10ae6 0x1144014800903ce 0x7540f4406f807a 0x2403780351142) (w 0x99c43240358052 0x1be41b80290012 0x172c64d80571edd 0x1c07c81970bfa)))) (q (q (q (w 0x15cc090815b007a 0x5401a81e700de 0x79c03781210ae6 0xa401f8035000e) (w 0x3e4a00ac00b000f 0x61c0a640298012 0x357c2264035824a 0x79c2fe86010b8a)) (q (w 0x233c005403d8012 0xd4003803d1502 0x2674674811d1562 0x1c4ce403d800e) (w 0x5601a801480af 0x17c2a78ced0c01 0x17e08e857303ca 0x560f380151f1a))) (q (q (w 0x20446af80471b39 0x2c02f883703fa 0x1c0048015108a 0x15c6c981e7006a) (w 0x560f3803d09e2 0x103201ac0091161 0xfdc64d403d9572 0x2a0468d85fd0482)) (q (w 0x15e0fd88e0808f 0x15202fc2bd1169 0x133c54040558012 0x902037c5ff0bfa) (w 0x1ac03785db1eee 0x5441b88dd0932 0x5602a800903ce 0x1b4c02285d502bd))))) (q (q (q (q (w 0x6d402e817b003a 0x15400a80db106e 0x267422440158012 0x5408e8141000e) (w 0xbc477b4007803a 0x1c00481e71f26 0x1c77680150ae6 0x6ac02340078012)) (q (w 0x15cc3008a9d0052 0x1c00481e702fe 0x1c1f08035007e 0x26202811a800f) (w 0x3bdc4f280158baa 0xf5c1ed83d504aa 0x3bda014c01d0bda 0xf941f08137002a))) (q (q (w 0x3bb4103884f003a 0xa62f680291162 0xd613682790c41 0xf5c0a083d50401) (w 0x2a0a01fc607003a 0x15dc01540478242 0x334c08d801f1382 0x18477b81210232)) (q (w 0xf6c1eb80010282 0x7e1ea803f003a 0x22015c6dd0761 0x747d983d507ae) (w 0x30b408d40098b62 0x3ecc29c84e50002 0x260439987ab0b62 0xf5444e8009109e)))) (q (q (q (w 0x222400f88cb0226 0x261ed886507ae 0x154c2ad828d11ed 0x16c401588f90012) (w 0x2600e801f1196 0x90c00082f90691 0xf6443b8e83082e 0x1e3c3d284ef0802)) (q (w 0x5c06b87010006 0x2c3429c853b0096 0x1ce43b687a9184e 0xa42f987c30f72) (w 0x222400f88cb0226 0x16541ed886507ae 0xe0048fb3003a 0x23dc1c384550761))) (q (q (w 0x7400f88cb0ab6 0x182001c0030aa6 0xa041b7400981fe 0x3743e186930eda) (w 0xf5404740178be6 0x19c204847a803f 0xbec0ee402b8ad6 0x40c00780d102ee)) (q (w 0xda401483db10ca 0x23dc2b383d71112 0x3e0018837003e 0x40c1b4825d0429) (w 0x17cc0088058807f 0x1ee409f83470bee 0x1ccc39787250e22 0x87a02ac56706d2)))))) (q (q (q (q (q (w 0x27ac2ea8b691efe 0x15416d8f9d079a 0xa401f816502e6 0x7c47b83d910ee) (w 0x40c00788d5109e 0x20dc1eb888910ca 0x3e1ed8fbd0006 0x3ecc01d85d5006d)) (q (w 0x40c1264037803a 0x213c01b800e8077 0xf5c01d8888801f 0x2c4201bc003106e) (w 0x3c4077844308e2 0x17cc69f8a350d7e 0x1fbc09e813f0bee 0x1dac4cf872712e6))) (q (q (w 0x400e82f9068a 0xdc01dc56706d2 0x20dc00f88f7001e 0xa41eb88890006) (w 0xa3409d84868007 0xd2417c8322801f 0x212a00fc243146e 0x4402940378baa)) (q (w 0x1ee409f83470be6 0x1ea40b987290eda 0x3ab457b8beb0f62 0x2940d185f28023) (w 0x1ce439487b9027a 0x278400887b10f52 0x461b48ead15ee 0x129201fc77d07e1)))) (q (q (q (w 0xc943dc40538712 0x1ef46134017802e 0x16631a8ba280ab 0x1762a980191129) (w 0x20da033c0191195 0x72c7c98f271b56 0x78c3bb406b83e6 0x1ccc586406f841a)) (q (w 0xd9403781e3072e 0x72c725828880e3 0x134c44c407383ce 0x101449b40939146) (w 0x3974239840c814b 0x65412989dd0b62 0x32540b583ab0582 0x21dc046884f1f5a))) (q (q (w 0x3bdc4f281cb07c6 0x3ec02c40ab917e 0x3eb411d82c10c6a 0x17547d88473022a) (w 0x7444e80ab13ca 0x3bdc1f18877117e 0x1754052405991c2 0x3f5447940a586aa)) (q (w 0x22741f18877117e 0x1660e58eed00b2 0x107c21f82470041 0x1c608980708157) (w 0x232a057c8cb1112 0xe5c03740b18892 0x18417c80ff042a 0x2bc44483650002))))) (q (q (q (q (w 0x16447b801d113a 0x206a02cc1cb1dda 0xe402c40af9dea 0x120452989c0816b) (w 0xde4669802501ca 0x96011820100c2 0x106c26189330041 0xea44c8842f16d2)) (q (w 0x3504037816500f6 0x9446581131352 0x21ec06a800105f2 0x7402c80b511ee) (w 0x9446540b793ca 0x2dc444800100e2 0x7405a805911ee 0x8205bcef713ca))) (q (q (w 0xbda010c41b0986 0x315c579800b0946 0x3fc00c855302ca 0x156c00b84d28173) (w 0x1d941a340178226 0x33e42d8823d0be6 0x3fc05c8439008a 0xd542a9836515da)) (q (w 0x2f601180191112 0x3b3a05fc0b51111 0x21c4cf865f0fde 0x1ddc3dd8b2b07ea) (w 0x227c00081e305f2 0x2fc089836500e2 0x2d402c80bd1196 0x2dc4f2801d11ee)))) (q (q (q (w 0x22c40e58eed11c2 0x1e41c7835880b3 0xb4456283d3024e 0x29452686f70ae6) (w 0x1d3419b8bf70bf2 0xd5426b8045159e 0x366c23d40718b92 0x2d5a03cc5c50b8e)) (q (w 0x6c4206858f053e 0x2a646b7800106a2 0x172423981cb00e2 0x279400e805907c6) (w 0xcac3ab883880e3 0x28f2052c8770592 0x2160488d81010a 0x22fc4798fd51139))) (q (q (w 0x3bdc1f1887700e2 0x1ac02c40719162 0x1ae01c88b100e2 0x162038c55302c5) (w 0x16677b806b01da 0x1e4035cf5308e9 0x3b477b40918032 0x9dc2c881d8816b)) (q (w 0x2a846d340b783ce 0x1d5c0ea82211abe 0x27ac42540bd8bbe 0x172401b40bf8636) (w 0x3160968284806f 0x112418d8899052a 0x31e452816506aa 0x342ca86db1085)))))))) (q (q (q (q (q (q (q (w 0x26fc6f640d1850a 0x16b4272845b0266 0x156c06885d513d6 0xe4449841302ca) (w 0x21dc44d80c71196 0x1e7a068c8a507c6 0x116c4078ded055e 0xbc2d68085044e)) (q (w 0x21dc06888990b92 0x22940b281cb07c6 0x232c01c88930826 0x744f288a3018e) (w 0x2b7a017c0591136 0x156c25484af039a 0x41d08026810b 0x226418d85c90b5a))) (q (q (w 0x104c017889f010a 0x22940b280391126 0x228c06388cb1136 0x9e02c801d13ca) (w 0x16c437a83a10b55 0x83400080170752 0x5e089855b013e 0x228c00b80ed1131)) (q (w 0x9c06a887b1196 0x16445188a5018e 0x5e0b289e5003a 0x27a013c0c50891) (w 0x5941f98a27039a 0x17541d08296805f 0x1442780011396 0xe40b58165050a)))) (q (q (q (w 0x2d1474d881a800b 0xdc470884f117e 0xf8c43b88f7000a 0xe41ce839702d6) (w 0x104c042400591f2 0x72c4268d3d10a2 0x12a40e682a2810b 0xdb4122409f995a)) (q (w 0x1f341f88def0c26 0x1eb4302877d0f3a 0x4cc3e387490f62 0x23ac0618c970e16) (w 0x27e0b78173013e 0xba061cb4b07e1 0xf8c1198877059e 0x1c2c061836b06da))) (q (q (w 0x27c46088bd0c4e 0x27ac2d684e508b6 0x3446580850baa 0x5941428027033a) (w 0xcf40b7817302d6 0x238c08280a4804f 0x21dc7ea8fad00a2 0x22fc22d88e907c6)) (q (w 0xdc1aa85ad1196 0x59447b8027017e 0xe41ce839702d6 0x7402c80051dee) (w 0x2c2002c01713ca 0x2924013c0ff0226 0xde4298841005f 0x23fc0b88365005d))))) (q (q (q (q (w 0xe5c0028037002a 0x279400b816b0736 0x354a002c01d02ca 0xfa451883170832) (w 0x1d5c40c40178c0e 0x354a017c8df106a 0xd9c005838518ce 0x1462078aac806f)) (q (w 0x2162e481d505a1 0x2ae42a885b100a1 0xa140ce80c50be6 0x2d14168405186aa) (w 0x206c02888e10b92 0x23dc45f8fad058e 0x72c0e8872f0f72 0xccc1aa83e310ee))) (q (q (w 0x21dc01c8e730072 0xe541f9409f87c6 0x1d5c35440a59ad2 0x116c41b84e50b4e) (w 0x2546f78ef30266 0x206c47b88e9117e 0x1dcc3dc80a5058e 0x1cd439787ab0f3a)) (q (w 0xe402c81d10e66 0x39cc46583e310ee 0xe41f18877013e 0x7400289e5113a) (w 0x1724038409f80b2 0x14434988e11246 0x23a4303843507d2 0x26a028c039117e)))) (q (q (q (w 0x206c02888cb012a 0x1eac4fe87b91a66 0x1ccc39a872f1222 0x22fc474860703a2) (w 0x12a459140518072 0x2382038c12b033a 0x10d43498071010a 0x21a447b860706aa)) (q (w 0x1c601c88bf11e6 0x1d5c47084a90025 0x104c57a8105106e 0x206c03888cb012a) (w 0x22fc1a980510102 0x27c47b88e911e6 0xe40028059113a 0x3bdc0e589e5003a))) (q (q (w 0xd944d488ca8027 0x2224100803985f2 0x4c30388f70002 0x7402c800513ca) (w 0x345c3c4831e800b 0x3b740024013898e 0x14648d8a6c800b 0x15c002c0051161)) (q (w 0x263405b882280af 0x3b82038c1e70396 0x3e4c02b8f191b56 0x140f981f70396) (w 0x1bc434982f48103 0x200c32789110fb2 0x21624687990f36 0x212017c02f1aed)))))) (q (q (q (q (q (w 0x189c20985a708b6 0x128c02f82830712 0x3c8c3ab80bd013a 0x172c00388cb03ce) (w 0x1cc40d8ef71f26 0xbc00e8f930b96 0x7ec0e5808100ae 0x16400281f703e6)) (q (w 0xbc0388ef6805f 0x72c7c980570b96 0x164588081000a 0xbe1af83810d8d) (w 0x15e1b082d307e9 0xd5474383ef1b0d 0x17e22d8dec80b3 0xaa038c3d70169))) (q (q (w 0x2382015c355079e 0x1f0a001c0710006 0x148c2f98f0516ca 0x8c05c80450b62) (w 0x2bb407f80190aa6 0xa4470407186aa 0x90c04480ba8053 0xb4028404b8096)) (q (w 0xb620684191236 0x1db40e7804b03a5 0x11fc23a40518e72 0x7c2039c96f08c2) (w 0x16c448540818946 0x124125811d159e 0x12610083550c0e 0x2b92042c6271455)))) (q (q (q (w 0x17a40eb85f90c7a 0xac41774089898e 0x26e1588258812b 0x376204ec2b116ad) (w 0xac46c7409f8562 0x2c6158826a814b 0x68205bc2b10541 0xac419840b98562)) (q (w 0x18e15880628177 0x2fe31b8c190d91 0x19a061cba70041 0x1dda033c5530aba) (w 0x354448893d08fa 0x228c3138003067a 0xe645ce40c58486 0xb2412180c51276))) (q (q (w 0x31649e8773123a 0x31e0f382f11f25 0x2a140ec8b4703d1 0x2caa063c0c70b0a) (w 0x1b2a068c3f1134a 0x22c205fcbdd017e 0x1443240d58006 0x3de443240d78006)) (q (w 0x2de206dc003000a 0x842072c9c11322 0x122074c8f30592 0x3e5c0f180230f76) (w 0xa3c19e806101fe 0x192024c08f0002 0x6f2075c4231fde 0x3b603280190816))))) (q (q (q (q (w 0xd9401480c51ef1 0x23dc47988e910ca 0xc002828f1162 0x2640c38f6a818b) (w 0x2aa441b84a31036 0x8c07f8107010e 0x1dec45f81e312e6 0x3de407480fd0eee)) (q (w 0xa402488cb1e5e 0x23cc4f2886506ca 0x31445888f711c2 0x12619e8003000a) (w 0x12204cc5790031 0xe242974049811e 0x3161d385cf0afe 0x21b47f7807b06ad))) (q (q (w 0x3b40328423107a 0x31414d40e98132 0x12419e80b4818b 0x279419e80148093) (w 0x25cc2694015851e 0x25340b3876b0b62 0x80412188cb1e5e 0x35419e860711d2)) (q (w 0xa3c4f288e101b6 0x3b9a076c00105f2 0x62c34985b10652 0x3541b2800315aa) (w 0xdd44e0807c81df 0x22c40d8a1b1cd2 0x122402489e50002 0x16fc25a878280fb)))) (q (q (q (w 0x134c04382330b7a 0x1dec55d8973047e 0xebc03e8e65058e 0x17446580ef0766) (w 0xc0028049004a 0x279447080db01aa 0x54427800105f2 0x9619e828f01da)) (q (w 0x3fc08e803b106d 0x213c14780d700c2 0x270408d405d802a 0x27941898e5d0e7a) (w 0x24a03ec33d0092 0xca43bd85b112e6 0x1f41608b9107ea 0x406b80d50092))) (q (q (w 0x12ac13a80328093 0x12440d8e65058e 0xd9406d80251126 0x3bc1d4884f01aa) (w 0x3b402e8f2f1196 0xeac00088e1002a 0x1744658f2f01de 0x238400a884f01da)) (q (w 0xa447b80d50002 0x36ba00ac33d016a 0x276c13780bf0ad6 0x2dc04f80bb0ca2) (w 0x50a012c6310c3a 0x52014c06d00b2 0x6342474015811e 0x8f41a081b10a36))))))) (q (q (q (q (q (q (w 0x121c5958df105f2 0x232c318843706b6 0x1fb461c40298052 0x5477b40339462) (w 0xc002820b1112 0x352c1464003811e 0x2cc04a4005994a 0x76c73f80ce802b)) (q (w 0x1662c2828c8093 0x15c41aa81b31615 0x1f600282de80bb 0xa047c3910005) (w 0xddc0014093877e 0x27e0c78002812b 0xa05ac1850005 0xf0c00140b78746))) (q (q (w 0x3561ee80028177 0xa06bcc3f0005 0xe9400140db87c2 0x3be1ea800281db) (w 0xa078c39f0005 0xf0400140f38612 0x3de047897c81eb 0xa07ccbb50005)) (q (w 0x2ca400140fb87fa 0x406215800281fb 0xa026c08f0099 0x370c001410588ae) (w 0x42e2498002820f 0xb5a087c08f0351 0x48c0014111811e 0x4660d28002822f)))) (q (q (q (w 0xa056c0ad0005 0x9a4001411b96d6 0x48e1a18002823b 0xa03bc0770005) (w 0x23c025400381ce 0x14604780508097 0x23e22d85b1020d 0xd5403480d30015)) (q (w 0xf44e080e080d3 0x1684229403d9572 0xfac19b40d3816e 0x10d41aa80690d66) (w 0x50401c4069882a 0x4027888910ca 0x48c03e403991ee 0xa1a03ec4990282))) (q (q (w 0x1f473040e18222 0xd5469d8b2481cf 0x10cc06982de820f 0x2242f48c8081a7) (w 0x38f40a48e088113 0x11241828107057e 0x1742b883cf06aa 0x41e101888a80bb)) (q (w 0xfc2092c09f0015 0xd9402a41279d5e 0x4ae0e383488253 0x27f43b9866711f9) (w 0x132096c7350e5e 0x3b2a026c2930e86 0x7c29e413180f6 0xad40268df2803f))))) (q (q (q (q (w 0x8b2026c2c900ae 0x10e021856106d2 0x33ac60682730171 0x24e0498cb680af) (w 0x86205cc9a307e9 0x27fa099ce83135e 0x9405241379252 0x104c00f402581ae)) (q (w 0x46414880bc803f 0x29600e8f9303b2 0x1ccc16481e31115 0x35c0468e83121e) (w 0x42e0858480817b 0x12208cc25d1c0d 0x9747f140499d0e 0x22c444488bf011a))) (q (q (w 0x354432883701ae 0x2f54542828c8273 0x4ee00e8e870916 0x20cc44280090231) (w 0x1e06b8007003a 0x3f92004c7e10689 0x6c479883705f2 0x7403c8044827b)) (q (w 0x4e606d813880f3 0x3574097887105ed 0xde41bd86f50386 0x4be00e80f301aa) (w 0x22bc45a82430109 0x216415887d1166 0x243c0658e470ebd 0x218c41a85390a1a)))) (q (q (q (w 0x23bc12188c90172 0x1c940838345068e 0x1cbc4cf87a91222 0xb2449e87730eee) (w 0x232c64480851102 0x32e07882708173 0x20ac45683b91155 0x1dc064410790b6)) (q (w 0x50203bc01d00ca 0x4fe42d88ad00e2 0x127c08282990015 0x128c2d88ad70162) (w 0x1dec4b985f70be6 0x135409f893d000e 0x154c21180d711e6 0x4e406a8c890032))) (q (q (w 0x2440a04007803a 0x7409c8077000e 0x32607880c880ef 0x181c74384350281) (w 0x1afa09fc01d00ee 0x14431385670ff2 0x22b445788b50206 0x35c42d882b10fa)) (q (w 0x50e00e80d51912 0x267c2c980ff0689 0x1dcc17c888906aa 0x50c49e80010282) (w 0x7406a8c8901ae 0x17240358e088287 0x50c000804106aa 0x1dc30383e9027e)))))) (q (q (q (q (q (w 0x7409c80d511e6 0x60404a800080d7 0x35c6ff8071102e 0xd5457680ff0046) (w 0x4bc0004077803a 0x1dc435806f0752 0x222403680d700ae 0xd5457680ff01aa)) (q (w 0x32c53f4057803a 0x2b4a037c01d1462 0x322426a88b100ae 0x6403780d500da) (w 0x3bf202bc13900d6 0x3d4c236809d0166 0x127c02b830704fe 0x108c03789890162))) (q (q (w 0x1ac09c80d70032 0xfbc29f80a280af 0x28c41b980c105be 0x252037c01d07d2) (w 0xd541828037170a 0x28c403780170046 0x15c30383e9015a 0x5e09c801d00d6)) (q (w 0x34846cf8ebf16f1 0x1241c5826f0492 0x74049813901aa 0x2a140648074806f) (w 0x232c35a8037042e 0x27aa01bc01d002e 0x34dc42284e5016a 0xee445581110076)))) (q (q (q (w 0x20ac43e88ad116a 0xee36e80d510b6 0x16c42e6893d04ad 0x16ac4b98773093e) (w 0x5943b5899f00f6 0x8541a28ad1084e 0x6c17c809506f6 0x15e01180d7003a)) (q (w 0x222c44280831119 0x1ae00e80d7104e 0x24b424f863b1251 0x2542138d010c36) (w 0x7400d802300ae 0xec09e806a80af 0x35c44088cb118e 0x7406a8017006e))) (q (q (w 0x127c0828b6e8077 0x106c6908ad70162 0xc1c053858f080e 0xdc01d84b1064e) (w 0x5c09c801d01ae 0x25c4a48062806f 0x9ec12480310aa6 0xa941c6809b0716)) (q (w 0x39420e8a910b92 0x8c06980951322 0x10cc16f80f3000a 0x232c06b80931d0e) (w 0xdc30380a91102 0x5c00e813901aa 0x14341908bd0800b 0x10c16182c51a6e))))) (q (q (q (q (w 0x24ac09385610222 0x222c41c88fb1f96 0x322404280b910ce 0x1b7406b8037000a) (w 0x7406a80171196 0xea45b48932800b 0xfc403d8165081e 0x1dcc0e981cf0a76)) (q (w 0x1dac4cf87150f5e 0xa444440318aa6 0x384c1ad80d50062 0x4e446588b11d0e) (w 0x3c41a04029803a 0x162c0c6851b08a6 0x18c4432802918d2 0x5c44083730276))) (q (q (w 0x4e4002801d01aa 0x10bc07681928053 0x2642018c01d081a 0x2704018865101f2) (w 0xee473488148063 0x45c41b88e10476 0x222406b8dff0116 0x22c4018886501aa)) (q (w 0x2204465858d0042 0x5c0148c89000a 0x52010c13901aa 0x106c4fd8933006a) (w 0x3c41b740158812 0x163c705851b0dea 0xc1c053811d002a 0xa401084b104b6)))) (q (q (q (w 0x4e400b801d01ae 0x28c461e4015800a 0x4041fd80490716 0x4e406a83730276) (w 0x181c0028017003a 0x2bec02a4021802a 0x22d40088243081e 0x20ac43e88ad115e)) (q (w 0x1e42008cc8910b6 0x45c11d80950c82 0xa600e808b0036 0x2d3c6f0811718b5) (w 0x37fc014888d101a 0xa601180d501ae 0x21ac12f899f0425 0xa4412885710c6))) (q (q (w 0x3ec5188d530022 0x1444088cb0b2a 0x322400a860701ae 0x231c00e813901aa) (w 0x4601080170b1a 0xa60b387c30a1d 0x23dc47082f900a2 0x7400d88e9029e)) (q (w 0xee4442403181ae 0x219401888271106 0x232c4638011020e 0x8400b80151102) (w 0x47c08d401181aa 0x31bc05d80b5022a 0x111c24f80b30456 0x163c08e8ffb020a))))))))) (q (q (q (q (q (q (q (w 0x320407d85c9160e 0xadc12d8607002e 0x4e400e80110962 0xc60028021002a) (w 0x7441b80e111ed 0xc46eb840f1112 0x5401080110962 0x35400b88cb000a)) (q (w 0x1636e801d0272 0x1445080c70149 0x40c09a81d2800b 0x21f445688ab116e) (w 0x16da008c85b1056 0x20cc41880159fb6 0x28406b80e906ae 0x1ec00e806500e6))) (q (q (w 0x5e00c855301d6 0x220c4428015111d 0x28406a80d7002e 0x1ec00e806500e6) (w 0x5600c855301d6 0x348c4308b631675 0xb2400a882510ae 0x1cc03d85530022)) (q (w 0x194075801911e6 0x4e406a80d70142 0x23ca008c005003a 0x5641b80d70232) (w 0x1b2436583a71af5 0x544444017803a 0x6644088b101aa 0x2c62008c0d50022)))) (q (q (q (w 0x19c4a485ab1856 0x2384076837906f6 0x1b446580250036 0x20dc00e80d50186) (w 0x414581800a8043 0x18c42638a8b186a 0x8c00e80d50186 0x1403688810042)) (q (w 0x398409c80d50022 0x21c423a4011800a 0x109414c84610936 0xc146ae80950ad6) (w 0x7406a8355015a 0x181c00c80218046 0x66008813901aa 0x181c02980210065))) (q (q (w 0x1409c801d0032 0x1473040118022 0x1dc00340118022 0x3540088c890122) (w 0x1e458801d0272 0x385c251808719c9 0x1ec66482c113fe 0x1eec7f184271f5e)) (q (w 0x78c17c80950eee 0x23dc41b801b0ac2 0x7406a80d7002a 0x1c46588811112) (w 0x3540088c890046 0x1473088b10272 0x1a4730400790ca 0x4400380050c0e))))) (q (q (q (q (w 0x43a00cc01d01aa 0xb0c48887ab0ac2 0x243c399826511de 0x866138d4100aa) (w 0x23844b98081093d 0x24009876b081e 0x158417c807b1656 0x23dc41b801b0042)) (q (w 0x222406a80d7002a 0x1400c88cb1102 0x4400388b11912 0x51c432813901aa) (w 0x35a002c0db10ca 0x1ec5684007803e 0x167c364849b06b6 0x12008c2f90742))) (q (q (w 0x340c6f5400581de 0x321c4624015914e 0x5457382c9108e 0x1f0c370803e802b) (w 0x6675b85f301ba 0x2c3200dc2930c5d 0x1cbc4cf801f8096 0x86089801d01ae)) (q (w 0xc62e089770ec1 0x7a00cc55b0031 0x1d443aa87110e2a 0x7e089801d01ae) (w 0x1ec474189b5000d 0x35c08980510f9e 0xd944774007803a 0xee48789f3006f)))) (q (q (q (w 0x3eec2598315100d 0x1744067403f902a 0x3c7438bdd1da2 0x3e002801d0126) (w 0x46243844f0021 0xb7c253858707f1 0x74080800504c6 0x12602d80d68087)) (q (w 0x2641aa88f3117e 0x6a025c005003a 0x25a4697812d06ba 0x2342548e831a82) (w 0x44c00a88bf0ab2 0x23cc164800105f2 0xc408680ae802b 0x6e47c884f13da))) (q (q (w 0xfd2018c7e30979 0x6c04a4055948e 0x447980150046 0x35c305801d0d6a) (w 0x238402588cb001e 0x2c645618bdc802b 0x141bc837b01da 0x6e0128001003a)) (q (w 0x23c06f4015802a 0x23e2012c08d1bd6 0x1b94018400f801e 0xb244b48d6d076a) (w 0x1fc062881a8063 0x22fc007803100f6 0xb2402a835d004a 0x7400088f305f2)))))) (q (q (q (q (q (w 0x35c30586b5000a 0x7405a802711c2 0x3502007c01b002a 0x124445f835b011a) (w 0xbe400280d70192 0x56303801d0866 0x161c548841d0021 0x8c0728991012a)) (q (w 0x5400e8e87000a 0x34c21a80271196 0x74743843305be 0x11e42f540118c0e) (w 0xd54005893701fa 0x740298005034e 0x1dcc02640158246 0x27cc00dc021003e))) (q (q (w 0xd7400a88cb0226 0xbe412182c9173a 0x181c00088e911e6 0x46007801101ae) (w 0x116c01689d9117d 0xfb41d68ac3081e 0x35c002857906aa 0x7e00e860700a6)) (q (w 0x2e744f9835d0035 0x23cc17c82430592 0x6e06b800111d2 0x2d4013801f1196) (w 0x46007801d0022 0x2b0c4a884391679 0xd541f6801501ee 0x165400281a70af2)))) (q (q (q (w 0x5600e860700a6 0xcc4748007117d 0x4402180151196 0x22c4007860700a6) (w 0x13a007c889003a 0x26a44cf8ea318a6 0xd0446582f91656 0x10341f5851d04a2)) (q (w 0x121c1ad8637171e 0x8942418bdd017e 0x3b4411d810901ea 0x7400280931d0e) (w 0x460078e6101ae 0x3a1c0458ed10475 0x1400e8631005e 0x4600780111cc2))) (q (q (w 0x3c008860701cd 0x229a007c8651112 0xd545e080490046 0x46002801d00c2) (w 0xacc25b80971021 0x560898b0d15e6 0x1e4c3dc84171c59 0x10c42d88dc109a6)) (q (w 0x27ac66185ab108a 0x4da00fc1650ab6 0x2ecc680861b049e 0x264400f842f06f6) (w 0x34213801502ca 0x2b9c45380230016 0x4446581130ab6 0x7430580010246))))) (q (q (q (q (w 0x22b445988b501ae 0x2540118b80801b 0x3fc090804900aa 0x23cc03083550592) (w 0xbe4002801d01ae 0xb2451280548023 0x56089800105f2 0x5446080d90179)) (q (w 0x15a00ac11301ae 0x232c0898015144a 0x232a00ac0010022 0x15407f811300c2) (w 0x5447189c70592 0x7406b800105f2 0x44c02a400d801a 0xd9416488cb05f2))) (q (q (w 0x23dc47981410002 0x35c007800d009e 0x44470400d9112 0x152008c8b10002) (w 0x23cc1b282f90592 0x44c00ac8f70002 0x35c45880111196 0x3c00688891cc2)) (q (w 0xcb40558cc2801b 0x741aa80ed01e2 0x103c02f8db28023 0xd2411e86210c3a) (w 0x1ccc39a87110f3a 0x33200fc2f91d06 0x2e043df402197b2 0x28c401a8ec4804b)))) (q (q (q (w 0x7c01080251972 0x9c5b486351196 0x3b4078823b0022 0x35c000811705f2) (w 0x34007808b003a 0x25cc2878b72801b 0x2cac2ad876b133e 0x23841b288cb05f2)) (q (w 0x4647b81410002 0x222400788b1001a 0x27c21c801e801b 0x484038800b117e) (w 0x1406b806101fe 0x7e0918001003a 0x103c45f8a13010d 0x2403d808d0f76))) (q (q (w 0x156c5128d4103c6 0xbe400f88cb0226 0x35c47b800111c2 0x347308889001e) (w 0x7e4dc8e82801b 0x3fc01380b70079 0xd5406b801f0043 0x2a013c2f9003a)) (q (w 0x229c0118bc11506 0x35c4578243004e 0x9e00e8355000a 0x1245c08dcd1739) (w 0xdc568402f81ae 0x19da00fc08d003e 0x18945ec80450dd2 0x268469881650582))))))) (q (q (q (q (q (w 0x230c568821500aa 0x35c00f8b811b9a 0xbe421a869307d2 0x84303801d060a) (w 0x7418283e906aa 0x271c48a40218c0e 0x23cc017890711ca 0x10d434983550042)) (q (w 0x2b4182802705f2 0x3c303801d07d2 0x252010c00d01ae 0xc140108023008e) (w 0x181c002801d06aa 0x156c0144021801a 0x373446188bb00a2 0x417c801f117a))) (q (q (w 0x9e089801d01ae 0x25cc69b821b16b9 0x1dac0b282c90f5e 0x156c59589a900aa) (w 0x44c06b88f706ca 0xea014c00105f2 0x67c33a82b90582 0x28c46a98641083a)) (q (w 0xa404580fb0476 0x740008117012a 0x8c08980d70c0e 0x10bc0cf88e28053) (w 0xbe404a8991173a 0x3e9c000881702ca 0xa468989c71bfe 0x44c45880270046)))) (q (q (q (w 0x7406b80211196 0x86444800f001a 0x2314410840f0261 0x646ff80091a82) (w 0x542ad82f90266 0x447088e9144a 0x35c458811311ee 0x8403488cb1112)) (q (w 0x3c0068607003a 0x3c00888b08013 0x2473088890012 0x2677680d510ca) (w 0x1400e8585042d 0x742e4810a801b 0x3e00481230002 0x44c0b68dff1029))) (q (q (w 0x222442788cb06ca 0x3c02088f70072 0x143ab80d71162 0xa006c009001a) (w 0x17e2001c005043a 0x15cc1aa8e2b0366 0x4aa007c005003a 0x1fc00788cb0226)) (q (w 0x20442e480fb0486 0x35c43e804f115e 0x1d5c00082f9003a 0xc0068607000a) (w 0x7402c40118012 0x2dc6da4019800a 0x154c5708991085a 0x44c00f802501c6))))) (q (q (q (q (w 0x1d5c00082f901ae 0x3c4658011000a 0x3400e860701f6 0x242e480190006) (w 0x1fc094400f9112 0x232c08988f7007e 0x1040a7888900fa 0x343038011001e)) (q (w 0x1406b87570006 0x11dc2fc40038012 0x5c1d085c70b4e 0xce402a835b1c2a) (w 0x232c11d8113092e 0x16140158c5f053e 0x7417c800501ae 0x1e41028124801b))) (q (q (w 0x39840918005003a 0x542be89ec801f 0x3c465811301a2 0x1406b800d144a) (w 0x417c81170012 0xc45888891cc2 0x2c04f805c801b 0x141e781a7005a)) (q (w 0x181c73080530246 0x22400d400b803a 0x232c0898007117e 0x22c473080090016) (w 0xc444800d11d2 0x1ec00988be800f 0x23cc0898129003e 0x28940348b9d1196)))) (q (q (w 0x23a4121800711ee 0x2224458800d0c0e 0x7406b80031cc2 0x219400082f90012) (w 0x46d58f928003 0x22c47938009000a 0x3bc06d80d50002 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h53 h59 h61 h95 h117
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3875,(R u1 Z9 1),(R u1 Z9 1)⟩,Z790,(R u34 Z1720 34),(R (R Z2486 u111 111) u128 128)⟩,⟨⟨Z309,Z4039,Z309,Z309⟩,Z1021,(R u98 Z1943 98),Z2946⟩,⟨Z513,Z1265,(R Z2112 u97 97),Z3319⟩,⟨Z652,Z1436,Z2266,Z3632⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3917,(R u65 Z117 65),(R u65 Z117 65)⟩,Z818,Z1781,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z344,Z4062,Z344,Z344⟩,(R u82 Z1109 82),(R (R Z2010 u111 111) u119 119),Z2995⟩,⟨Z547,(R u18 Z1306 18),(R u98 Z2152 98),Z3418⟩,⟨Z677,(R u95 Z1476 95),Z2309,Z3690⟩⟩,⟨⟨⟨Z186,Z3944,Z186,Z186⟩,Z926,(R u34 Z1814 34),Z2692⟩,⟨⟨Z402,Z4110,Z402,Z402⟩,Z1182,Z2042,Z3111⟩,⟨Z592,Z1355,Z2200,Z3493⟩,⟨Z719,Z1535,Z2345,Z3763⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3972,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z972 18),Z1880,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u65 Z441 65),(R (R Z4136 u53 53) u117 117),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1222,Z2061,(R u61 Z3184 61)⟩,⟨Z616,Z1399,Z2233,Z3561⟩,⟨(R u95 Z764 95),(R u127 (R u95 Z1595 95) 127),Z2374,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3897,(R u65 Z28 65),(R u65 Z28 65)⟩,Z794,(R u98 Z1736 98),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117)⟩,⟨⟨Z317,(R (R Z4045 u53 53) u117 117),Z317,Z317⟩,Z1057,Z1958,(R (R Z2959 u123 123) u125 125)⟩,⟨Z524,Z1280,(R u34 Z2119 34),Z3324⟩,⟨Z659,Z1440,Z2270,Z3639⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3924,(R u65 Z127 65),(R u65 Z127 65)⟩,Z822,Z1792,Z2656⟩,⟨⟨Z351,Z4068,Z351,Z351⟩,(R u82 Z1119 82),Z2019,Z3004⟩,⟨Z556,(R u82 Z1319 82),(R u98 Z2160 98),Z3439⟩,⟨Z695,Z1500,(R Z2324 u111 111),Z3716⟩⟩,⟨⟨⟨Z194,Z3951,Z194,Z194⟩,Z950,(R u98 Z1828 98),(R Z2696 u114 114)⟩,⟨⟨Z406,Z4118,Z406,Z406⟩,Z1191,Z2046,(R (R Z3120 u123 123) u128 128)⟩,⟨Z597,(R (R Z1367 u31 31) u59 59),(R Z2218 u111 111),Z3505⟩,⟨Z723,Z1540,Z2358,Z3784⟩⟩,⟨⟨⟨Z262,Z3978,Z262,Z262⟩,(R u18 Z985 18),(R (R Z1899 u97 97) u117 117),Z2897⟩,⟨⟨(R u65 Z449 65),(R (R Z4153 u53 53) u117 117),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1226,Z2068,Z3220⟩,⟨Z620,Z1404,Z2250,Z3577⟩,⟨Z778,Z1606,Z2380,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3903,(R u1 Z91 1),(R u1 Z91 1)⟩,Z804,Z1751,(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z330,Z4050,Z330,Z330⟩,Z1076,(R (R Z1983 u47 47) u55 55),(R (R Z2964 u123 123) u125 125)⟩,⟨Z530,(R Z1287 u81 81),(R u34 Z2131 34),Z3333⟩,⟨Z665,Z1447,Z2274,Z3649⟩⟩,⟨⟨⟨Z139,Z3930,Z139,Z139⟩,(R u18 Z894 18),Z1799,Z2678⟩,⟨⟨Z385,(R (R Z4074 u53 53) u117 117),Z385,Z385⟩,Z1129,Z2026,(R Z3016 u114 114)⟩,⟨Z560,(R u82 Z1328 82),Z2170,Z3462⟩,⟨Z709,Z1513,Z2329,Z3724⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3957,(R u1 Z211 1),(R u1 Z211 1)⟩,Z960,(R u98 Z1838 98),Z2793⟩,⟨⟨(R u1 Z420 1),Z4124,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1199,Z2053,(R u63 (R u61 Z3127 61) 63)⟩,⟨Z605,(R u95 Z1378 95),(R (R Z2222 u111 111) u123 123),Z3539⟩,⟨(R (R Z748 u31 31) u47 47),Z1546,Z2363,Z3794⟩⟩,⟨⟨⟨Z287,Z4019,Z287,Z287⟩,(R u82 Z999 82),(R u34 Z1916 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z472,Z4157,Z472,Z472⟩,Z1230,Z2091,(R (R Z3224 u125 125) u128 128)⟩,⟨Z631,Z1423,Z2255,Z3613⟩,⟨Z782,(R (R Z1629 u31 31) u64 64),(R (R Z2456 u47 47) u64 64),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3912,(R u1 Z102 1),(R u1 Z102 1)⟩,Z814,Z1777,Z2636⟩,⟨⟨Z335,Z4056,Z335,Z335⟩,(R u18 Z1088 18),(R (R Z2005 u111 111) u119 119),Z2981⟩,⟨Z542,(R u18 Z1297 18),(R u34 Z2137 34),Z3357⟩,⟨Z669,(R u61 Z1465 61),(R u61 Z2286 61),Z3680⟩⟩,⟨⟨⟨Z175,Z3936,Z175,Z175⟩,(R u82 Z910 82),(R u34 Z1810 34),Z2682⟩,⟨⟨Z398,Z4104,Z398,Z398⟩,(R (R Z1154 u31 31) u55 55),Z2034,(R (R Z3092 u59 59) u64 64)⟩,⟨Z564,(R u82 Z1334 82),(R (R Z2193 u47 47) u59 59),Z3467⟩,⟨Z715,Z1525,Z2333,Z3758⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3965,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z965 u81 81),Z1850,(R (R Z2802 u114 114) u117 117)⟩,⟨⟨(R u1 Z426 1),Z4130,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1210,Z2057,(R u63 (R u61 Z3140 61) 63)⟩,⟨Z612,(R Z1391 u123 123),Z2228,Z3547⟩,⟨Z755,(R u127 (R u95 Z1588 95) 127),Z2368,Z3826⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4030,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1009 82),(R u98 Z1936 98),Z2912⟩,⟨⟨Z498,(R (R Z4161 u53 53) u117 117),Z498,Z498⟩,Z1235,Z2102,(R Z3228 u125 125)⟩,⟨Z643,Z1429,Z2259,Z3617⟩,⟨Z786,(R u95 Z1634 95),(R (R Z2482 u111 111) u128 128),Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3881,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z791,(R u34 Z1723 34),Z2488⟩,⟨⟨Z310,Z4040,Z310,Z310⟩,Z1023,(R u98 Z1948 98),Z2947⟩,⟨Z518,Z1268,(R Z2114 u97 97),Z3320⟩,⟨Z653,Z1437,Z2267,Z3633⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3918,(R u65 Z118 65),(R u65 Z118 65)⟩,Z819,Z1789,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z345,Z4063,Z345,Z345⟩,(R u82 Z1113 82),Z2011,Z2997⟩,⟨Z548,(R u18 Z1308 18),(R u98 Z2154 98),Z3432⟩,⟨Z678,Z1479,Z2311,Z3697⟩⟩,⟨⟨⟨Z187,Z3945,Z187,Z187⟩,Z935,(R u34 Z1815 34),Z2693⟩,⟨⟨Z403,Z4112,Z403,Z403⟩,Z1184,Z2043,Z3112⟩,⟨Z593,(R (R Z1363 u31 31) u59 59),Z2205,Z3495⟩,⟨Z720,Z1536,Z2354,Z3764⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3975,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z973 18),Z1882,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4137,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1223,Z2062,(R u61 Z3185 61)⟩,⟨Z617,Z1400,Z2235,Z3566⟩,⟨(R u95 Z767 95),(R u127 (R u95 Z1597 95) 127),Z2375,Z3832⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3900,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z795,(R u98 Z1739 98),Z2594⟩,⟨⟨Z318,Z4046,Z318,Z318⟩,(R (R Z1071 u81 81) u117 117),Z1965,(R (R Z2960 u123 123) u125 125)⟩,⟨Z525,(R Z1282 u81 81),(R u34 Z2122 34),Z3325⟩,⟨Z660,Z1441,Z2271,Z3641⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3925,(R u65 Z128 65),(R u65 Z128 65)⟩,Z824,(R Z1794 u97 97),Z2664⟩,⟨⟨Z377,Z4069,Z377,Z377⟩,(R u82 Z1120 82),Z2020,(R Z3012 u114 114)⟩,⟨Z557,(R u82 Z1322 82),(R u98 Z2161 98),Z3445⟩,⟨Z700,Z1503,(R (R Z2325 u111 111) u125 125),Z3719⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3952,(R u1 Z205 1),(R u1 Z205 1)⟩,Z951,(R u98 Z1829 98),(R Z2697 u114 114)⟩,⟨⟨(R u1 Z411 1),(R (R Z4119 u53 53) u117 117),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1192,Z2047,(R (R Z3122 u123 123) u128 128)⟩,⟨Z598,(R u95 Z1368 95),(R (R Z2219 u111 111) u123 123),Z3506⟩,⟨Z724,Z1541,Z2359,Z3787⟩⟩,⟨⟨⟨Z275,Z3979,Z275,Z275⟩,(R u18 Z986 18),(R (R Z1901 u97 97) u117 117),Z2898⟩,⟨⟨(R u65 Z450 65),Z4154,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1227,Z2077,Z3221⟩,⟨Z621,Z1407,Z2252,Z3578⟩,⟨Z779,Z1617,Z2381,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3906,(R u1 Z99 1),(R u1 Z99 1)⟩,Z808,Z1763,(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z331,Z4053,Z331,Z331⟩,(R u18 Z1081 18),(R (R Z1984 u47 47) u55 55),Z2965⟩,⟨Z531,Z1288,(R u34 Z2132 34),Z3335⟩,⟨Z666,(R u61 Z1454 61),Z2275,Z3651⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3931,(R Z165 u2 2),(R Z165 u2 2)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1800 34),Z2679⟩,⟨⟨Z387,Z4075,Z387,Z387⟩,Z1135,Z2028,(R Z3017 u114 114)⟩,⟨Z561,(R u82 Z1329 82),Z2179,Z3463⟩,⟨Z710,Z1514,Z2330,Z3741⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3959,(R u65 Z221 65),(R u65 Z221 65)⟩,Z961,(R u98 Z1839 98),Z2794⟩,⟨⟨(R u1 Z421 1),Z4127,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1200,Z2054,(R u63 (R u61 Z3128 61) 63)⟩,⟨Z606,(R u95 Z1379 95),Z2223,Z3540⟩,⟨(R (R Z749 u31 31) u47 47),Z1547,Z2364,Z3799⟩⟩,⟨⟨⟨Z288,Z4024,Z288,Z288⟩,(R u82 Z1000 82),(R u34 Z1918 34),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R Z484 u2 2),(R (R Z4158 u53 53) u117 117),(R Z484 u2 2),(R Z484 u2 2)⟩,Z1231,Z2093,(R (R Z3225 u125 125) u128 128)⟩,⟨Z632,Z1424,Z2256,Z3614⟩,⟨Z783,(R (R Z1630 u31 31) u64 64),(R (R Z2458 u47 47) u64 64),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z3913 u53 53) u117 117),(R u1 Z103 1),(R u1 Z103 1)⟩,Z815,Z1778,(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z336,Z4059,Z336,Z336⟩,(R u18 Z1095 18),(R Z2006 u111 111),(R Z2990 u50 50)⟩,⟨Z543,(R u18 Z1299 18),(R u98 Z2145 98),Z3359⟩,⟨Z670,(R u61 Z1466 61),(R u61 Z2295 61),Z3683⟩⟩,⟨⟨⟨Z176,Z3938,Z176,Z176⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1811 34),Z2683⟩,⟨⟨Z399,Z4105,Z399,Z399⟩,(R (R Z1155 u31 31) u55 55),Z2039,(R (R Z3093 u59 59) u64 64)⟩,⟨Z565,Z1337,(R (R Z2195 u47 47) u59 59),Z3488⟩,⟨Z716,Z1529,Z2338,Z3760⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3966,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z966 u81 81),Z1852,(R (R Z2804 u114 114) u117 117)⟩,⟨⟨(R u65 Z434 65),Z4131,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1212,Z2058,(R u61 (R Z3149 u53 53) 61)⟩,⟨Z613,Z1394,Z2229,Z3553⟩,⟨(R u95 Z756 95),(R u127 (R u95 Z1589 95) 127),Z2369,Z3828⟩⟩,⟨⟨⟨Z300,Z4034,Z300,Z300⟩,(R u82 Z1010 82),(R u98 Z1937 98),(R u61 Z2918 61)⟩,⟨⟨(R Z509 u66 66),Z4163,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1248,Z2103,(R Z3229 u128 128)⟩,⟨Z648,Z1430,Z2261,Z3618⟩,⟨Z787,(R u95 Z1637 95),(R Z2483 u111 111),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3895,(R u65 Z24 65),(R u65 Z24 65)⟩,Z792,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53)⟩,⟨⟨Z314,Z4041,Z314,Z314⟩,Z1025,(R u98 Z1949 98),Z2948⟩,⟨Z519,Z1274,(R Z2115 u97 97),Z3321⟩,⟨Z654,Z1438,Z2268,Z3635⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3919,(R u65 Z125 65),(R u65 Z125 65)⟩,Z820,Z1790,Z2647⟩,⟨⟨Z347,Z4064,Z347,Z347⟩,(R u82 Z1114 82),Z2013,Z2998⟩,⟨Z551,Z1311,(R u98 Z2157 98),Z3434⟩,⟨Z690,(R u95 Z1485 95),Z2320,Z3703⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3946,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z938 u17 17),(R u98 Z1826 98),(R Z2694 u114 114)⟩,⟨⟨Z404,Z4113,Z404,Z404⟩,Z1187,Z2044,(R (R Z3118 u123 123) u128 128)⟩,⟨Z594,(R (R Z1364 u31 31) u59 59),Z2211,Z3496⟩,⟨Z721,Z1538,Z2356,Z3771⟩⟩,⟨⟨⟨Z244,(R (R Z3976 u53 53) u117 117),Z244,Z244⟩,(R u18 Z981 18),Z1887,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4139,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1224,Z2064,(R u61 Z3186 61)⟩,⟨Z618,Z1401,Z2240,Z3572⟩,⟨(R Z772 u111 111),(R u127 (R u95 Z1598 95) 127),Z2376,Z3842⟩⟩⟩,⟨⟨⟨⟨Z88,Z3901,Z88,Z88⟩,Z796,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2604⟩,⟨⟨Z320,Z4048,Z320,Z320⟩,(R (R Z1072 u81 81) u117 117),(R (R Z1979 u47 47) u55 55),(R (R Z2961 u123 123) u125 125)⟩,⟨Z528,(R Z1285 u81 81),(R u34 Z2125 34),Z3327⟩,⟨Z663,Z1442,Z2272,Z3642⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3928,(R u65 Z129 65),(R u65 Z129 65)⟩,Z826,(R Z1795 u97 97),(R Z2670 u50 50)⟩,⟨⟨Z378,Z4070,Z378,Z378⟩,(R u82 Z1121 82),Z2021,(R Z3013 u114 114)⟩,⟨Z558,(R u82 Z1323 82),(R u98 Z2163 98),Z3452⟩,⟨Z702,Z1504,(R (R Z2326 u111 111) u125 125),Z3721⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3955,(R u1 Z206 1),(R u1 Z206 1)⟩,Z952,(R u98 Z1836 98),(R Z2699 u114 114)⟩,⟨⟨(R u1 Z414 1),Z4120,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1196,Z2051,(R Z3123 u128 128)⟩,⟨Z599,Z1370,(R Z2220 u123 123),Z3517⟩,⟨Z735,Z1542,Z2361,Z3789⟩⟩,⟨⟨⟨Z281,Z3980,Z281,Z281⟩,(R u82 Z997 82),(R (R Z1903 u97 97) u117 117),Z2901⟩,⟨⟨(R u65 Z452 65),Z4155,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1228,Z2080,Z3222⟩,⟨Z622,Z1412,Z2253,Z3579⟩,⟨Z780,Z1623,Z2435,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3908,(R u1 Z100 1),(R u1 Z100 1)⟩,Z810,Z1764,Z2623⟩,⟨⟨Z332,Z4054,Z332,Z332⟩,(R u18 Z1082 18),Z1988,Z2968⟩,⟨Z532,(R u18 Z1290 18),(R u34 Z2134 34),Z3337⟩,⟨Z667,(R u61 Z1456 61),Z2276,Z3661⟩⟩,⟨⟨⟨Z172,Z3934,Z172,Z172⟩,(R u82 Z906 82),(R u34 Z1802 34),Z2680⟩,⟨⟨Z391,Z4077,Z391,Z391⟩,(R (R Z1151 u31 31) u55 55),Z2029,Z3071⟩,⟨Z562,(R u82 Z1331 82),(R (R Z2191 u47 47) u59 59),Z3464⟩,⟨Z713,Z1515,Z2331,Z3745⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3960,(R u65 Z225 65),(R u65 Z225 65)⟩,Z963,(R u98 Z1840 98),Z2795⟩,⟨⟨(R u1 Z423 1),(R (R Z4128 u53 53) u117 117),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1202,Z2055,(R u63 (R u61 Z3136 61) 63)⟩,⟨Z607,Z1381,Z2224,Z3542⟩,⟨(R (R Z750 u31 31) u47 47),(R u127 (R u95 Z1583 95) 127),Z2365,Z3800⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4025,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z1007 82),(R u34 Z1922 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z486,(R (R Z4159 u53 53) u117 117),Z486,Z486⟩,Z1232,Z2096,(R (R Z3226 u125 125) u128 128)⟩,⟨Z633,Z1426,Z2257,Z3615⟩,⟨Z784,(R (R Z1631 u31 31) u64 64),(R (R Z2459 u47 47) u64 64),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3914,(R u65 Z115 65),(R u65 Z115 65)⟩,Z816,Z1779,(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z341,(R (R Z4060 u53 53) u117 117),Z341,Z341⟩,(R u82 Z1103 82),(R (R Z2008 u111 111) u119 119),Z2992⟩,⟨Z545,(R u18 Z1302 18),(R u98 Z2148 98),Z3395⟩,⟨Z671,(R u61 Z1467 61),(R Z2298 u47 47),Z3684⟩⟩,⟨⟨⟨Z184,Z3939,Z184,Z184⟩,Z917,(R u34 Z1812 34),Z2690⟩,⟨⟨Z400,Z4108,Z400,Z400⟩,(R u95 Z1160 95),Z2040,(R (R Z3094 u59 59) u64 64)⟩,⟨Z588,Z1341,(R (R Z2196 u47 47) u59 59),Z3489⟩,⟨Z717,Z1530,Z2342,Z3761⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3969,(R u65 Z232 65),(R u65 Z232 65)⟩,Z970,Z1854,Z2859⟩,⟨⟨(R u65 Z437 65),Z4132,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1213,Z2059,Z3177⟩,⟨Z614,Z1395,Z2230,Z3559⟩,⟨Z761,(R u127 (R u95 Z1592 95) 127),Z2370,Z3829⟩⟩,⟨⟨⟨Z305,Z4035,Z305,Z305⟩,(R u82 Z1011 82),(R u98 Z1938 98),(R u61 Z2919 61)⟩,⟨⟨(R Z510 u66 66),Z4164,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1251,Z2106,Z3317⟩,⟨Z650,Z1432,Z2262,Z3619⟩,⟨Z788,Z1644,(R (R Z2484 u111 111) u128 128),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3896,(R u65 Z25 65),(R u65 Z25 65)⟩,Z793,(R u98 Z1735 98),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117)⟩,⟨⟨Z315,Z4044,Z315,Z315⟩,(R (R Z1048 u17 17) u53 53),(R u98 Z1950 98),Z2958⟩,⟨Z522,Z1277,Z2117,Z3323⟩,⟨Z657,Z1439,Z2269,Z3637⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3923,(R u65 Z126 65),(R u65 Z126 65)⟩,Z821,Z1791,Z2652⟩,⟨⟨Z350,Z4067,Z350,Z350⟩,(R u82 Z1115 82),Z2016,Z3003⟩,⟨Z554,(R u82 Z1316 82),(R u98 Z2158 98),Z3437⟩,⟨Z694,(R Z1498 u125 125),(R (R Z2323 u111 111) u125 125),Z3706⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3949,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z940 u17 17),(R u98 Z1827 98),(R Z2695 u114 114)⟩,⟨⟨Z405,Z4115,Z405,Z405⟩,Z1190,Z2045,(R (R Z3119 u123 123) u128 128)⟩,⟨Z595,(R (R Z1366 u31 31) u59 59),(R (R Z2217 u111 111) u123 123),Z3500⟩,⟨Z722,Z1539,Z2357,Z3774⟩⟩,⟨⟨⟨Z247,Z3977,Z247,Z247⟩,(R u18 Z983 18),Z1893,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4140,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1225,Z2067,(R u61 Z3187 61)⟩,⟨Z619,Z1403,Z2242,Z3575⟩,⟨Z777,(R u127 (R u95 Z1599 95) 127),Z2377,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3902,(R u1 Z89 1),(R u1 Z89 1)⟩,Z797,Z1746,(R (R Z2616 u55 55) u59 59)⟩,⟨⟨Z328,Z4049,Z328,Z328⟩,(R (R Z1075 u81 81) u117 117),(R (R Z1982 u47 47) u55 55),(R Z2963 u125 125)⟩,⟨Z529,(R Z1286 u81 81),(R u34 Z2128 34),Z3328⟩,⟨Z664,Z1446,Z2273,Z3644⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3929,(R u65 Z130 65),(R u65 Z130 65)⟩,Z827,(R Z1796 u97 97),(R Z2671 u50 50)⟩,⟨⟨Z383,Z4073,Z383,Z383⟩,Z1126,Z2025,(R Z3015 u114 114)⟩,⟨Z559,(R u82 Z1325 82),Z2166,Z3460⟩,⟨Z703,Z1512,(R (R Z2328 u111 111) u125 125),Z3722⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z3956 u53 53) u117 117),(R u1 Z207 1),(R u1 Z207 1)⟩,Z953,(R u98 Z1837 98),Z2753⟩,⟨⟨(R u1 Z417 1),Z4122,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1197,Z2052,(R u63 (R u61 Z3125 61) 63)⟩,⟨Z604,(R u95 Z1372 95),(R (R Z2221 u111 111) u123 123),Z3536⟩,⟨(R (R Z747 u31 31) u47 47),Z1545,Z2362,Z3792⟩⟩,⟨⟨⟨Z282,Z4017,Z282,Z282⟩,(R u82 Z998 82),Z1905,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z471,Z4156,Z471,Z471⟩,Z1229,(R Z2089 u33 33),Z3223⟩,⟨Z630,Z1413,Z2254,Z3602⟩,⟨Z781,(R (R Z1628 u31 31) u64 64),Z2453,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3909,(R u1 Z101 1),(R u1 Z101 1)⟩,Z812,(R Z1769 u33 33),Z2624⟩,⟨⟨Z333,Z4055,Z333,Z333⟩,(R u18 Z1087 18),Z1997,Z2969⟩,⟨Z541,(R u18 Z1293 18),(R u34 Z2135 34),Z3339⟩,⟨Z668,(R u61 Z1457 61),(R u61 Z2282 61),Z3670⟩⟩,⟨⟨⟨Z174,(R (R Z3935 u53 53) u117 117),Z174,Z174⟩,(R u82 Z907 82),(R u34 Z1803 34),Z2681⟩,⟨⟨Z395,Z4078,Z395,Z395⟩,(R (R Z1153 u31 31) u55 55),Z2031,Z3091⟩,⟨Z563,(R u82 Z1332 82),(R Z2192 u47 47),Z3465⟩,⟨Z714,Z1516,Z2332,Z3756⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3964,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z964 u81 81),(R u98 Z1841 98),Z2799⟩,⟨⟨(R u1 Z424 1),Z4129,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1205,Z2056,(R u63 (R u61 Z3137 61) 63)⟩,⟨Z611,(R u95 Z1384 95),Z2226,Z3543⟩,⟨(R u95 Z753 95),(R u127 (R u95 Z1586 95) 127),Z2367,Z3823⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z4029 u53 53) u117 117),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1008 82),(R u98 Z1932 98),(R Z2911 u128 128)⟩,⟨⟨Z497,(R (R Z4160 u53 53) u117 117),Z497,Z497⟩,Z1233,Z2097,(R (R Z3227 u125 125) u128 128)⟩,⟨Z634,Z1428,Z2258,Z3616⟩,⟨Z785,(R u95 Z1633 95),(R (R Z2460 u47 47) u64 64),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3916,(R u65 Z116 65),(R u65 Z116 65)⟩,Z817,Z1780,(R Z2644 u123 123)⟩,⟨⟨Z342,Z4061,Z342,Z342⟩,(R u82 Z1107 82),(R (R Z2009 u111 111) u119 119),Z2994⟩,⟨Z546,(R u18 Z1303 18),(R u98 Z2151 98),Z3397⟩,⟨Z676,(R u95 Z1474 95),Z2307,Z3688⟩⟩,⟨⟨⟨Z185,Z3940,Z185,Z185⟩,Z922,(R u34 Z1813 34),Z2691⟩,⟨⟨Z401,(R (R Z4109 u53 53) u117 117),Z401,Z401⟩,(R Z1178 u119 119),Z2041,(R (R Z3096 u59 59) u64 64)⟩,⟨Z590,Z1349,Z2198,Z3491⟩,⟨Z718,Z1533,Z2344,Z3762⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3971,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z971 18),(R (R Z1877 u33 33) u53 53),Z2878⟩,⟨⟨(R u65 Z440 65),Z4135,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1218,Z2060,(R u61 Z3183 61)⟩,⟨Z615,Z1398,Z2231,Z3560⟩,⟨(R u95 Z762 95),(R u127 (R u95 Z1594 95) 127),Z2371,Z3830⟩⟩,⟨⟨⟨Z308,Z4038,Z308,Z308⟩,(R u82 Z1012 82),(R u98 Z1942 98),Z2932⟩,⟨⟨Z512,Z4167,Z512,Z512⟩,(R Z1260 u17 17),Z2109,Z3318⟩,⟨Z651,Z1433,Z2265,Z3620⟩,⟨Z789,(R Z1658 u128 128),(R (R Z2485 u111 111) u128 128),Z3872⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
