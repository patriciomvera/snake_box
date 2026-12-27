import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s1428681 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 9298167940976408625308) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 106113677910161) (lf 139104060407996) (lf 106113677910161) (lf 106113677910161)) (node (lf 102266662445218) (lf 131951596797976) (lf 102266662445218) (lf 102266662445218)) (node (lf 15772262603) (lf 1597632) (lf 15772262603) (lf 15772262603))) (node (node (lf 9731956871) (lf 132506789159081) (lf 9731956871) (lf 9731956871)) (node (lf 1417385) (lf 3539287) (lf 1417385) (lf 1417385)) (node (lf 1531963) (lf 13087522846) (lf 1531963) (lf 1531963)) (node (lf 62127843418129) (lf 1597554) (lf 62127843418129) (lf 62127843418129))) (node (node (lf 1253401) (lf 1657386792527921232) (lf 1253401) (lf 1253401)) (node (lf 129205167055019) (lf 3539321) (lf 129205167055019) (lf 129205167055019)) (node (lf 139101174472885) (lf 14630469667) (lf 139101174472885) (lf 139101174472885)) (node (lf 14295916693) (lf 131956025983066) (lf 14295916693) (lf 14295916693))) (node (node (lf 88521357615247) (lf 1693419988130136120) (lf 88521357615247) (lf 88521357615247)) (node (lf 96768768655502) (lf 9664659472) (lf 96768768655502) (lf 96768768655502)) (node (lf 11953940565911115726914) (lf 131953073193006) (lf 11953940565911115726914) (lf 11953940565911115726914)) (node (lf 121510733373595) (lf 15704408170) (lf 121510733373595) (lf 121510733373595)))) (node (node (node (lf 4765048839) (lf 1585320401054597152) (lf 4765048839) (lf 4765048839)) (node (lf 106113677893777) (lf 3244315) (lf 106113677893777) (lf 106113677893777)) (node (lf 12416606359) (lf 86871887822876) (lf 12416606359) (lf 12416606359)) (node (lf 14832738507) (lf 1876160) (lf 14832738507) (lf 14832738507))) (node (node (lf 11745222791) (lf 129758144512170) (lf 11745222791) (lf 11745222791)) (node (lf 1876141) (lf 3514795) (lf 1876141) (lf 1876141)) (node (lf 846779546229620890) (lf 15369224222) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101206729) (lf 15033172054) (lf 15101206729) (lf 15101206729))) (node (node (lf 85232590957988797898440714) (lf 132507057660081) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11879686315) (lf 86871082516496) (lf 11879686315) (lf 11879686315)) (node (lf 106115557105825) (lf 16107462768) (lf 106115557105825) (lf 106115557105825)) (node (lf 1540279456911474758) (lf 15369764960) (lf 1540279456911474758) (lf 1540279456911474758))) (node (node (lf 1318945) (lf 1024091) (lf 1318945) (lf 1318945)) (node (lf 106114751783085) (lf 10939990040) (lf 106114751783085) (lf 106114751783085)) (node (lf 1745101) (lf 12886425658) (lf 1745101) (lf 1745101)) (node (lf 120960977551514) (lf 16107110512) (lf 120960977551514) (lf 120960977551514)))) (node (node (node (lf 13355835527) (lf 125359560868002) (lf 13355835527) (lf 13355835527)) (node (lf 123708011454609) (lf 3326247) (lf 123708011454609) (lf 123708011454609)) (node (lf 1515577) (lf 13087506460) (lf 1515577) (lf 1515577)) (node (lf 15906611405) (lf 16913006716) (lf 15906611405) (lf 15906611405))) (node (node (lf 114909770817679) (lf 132507057873101) (lf 114909770817679) (lf 114909770817679)) (node (lf 10847144904496058220550) (lf 3482023) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 102816283967642) (lf 10604134430) (lf 102816283967642) (lf 102816283967642)) (node (lf 8855446076609772716176) (lf 16107044950) (lf 8855446076609772716176) (lf 8855446076609772716176))) (node (node (lf 120409073901723) (lf 132506722107568) (lf 120409073901723) (lf 120409073901723)) (node (lf 15906250925) (lf 12886081552) (lf 15906250925) (lf 15906250925)) (node (lf 106115489988768) (lf 12886327342) (lf 106115489988768) (lf 106115489988768)) (node (lf 1777753) (lf 15033319520) (lf 1777753) (lf 1777753))) (node (node (lf 18144022437905) (lf 942139) (lf 18144022437905) (lf 18144022437905)) (node (lf 132504104607919) (lf 10201096216) (lf 132504104607919) (lf 132504104607919)) (node (lf 13490512007) (lf 123157785346106) (lf 13490512007) (lf 13490512007)) (lf 68725987057693))) (node (node (node (lf 1812062219) (lf 1941733) (lf 1812062219) (lf 1812062219)) (node (lf 1400995) (lf 3350935) (lf 1400995) (lf 1400995)) (node (lf 12953526425) (lf 10940039198) (lf 12953526425) (lf 12953526425)) (node (lf 13960298638) (lf 15033983072) (lf 13960298638) (lf 13960298638))) (node (node (lf 47830836387863) (lf 139104127393965) (lf 47830836387863) (lf 47830836387863)) (node (lf 1384489) (lf 3375481) (lf 1384489) (lf 1384489)) (node (lf 139101174472891) (lf 12483584058) (lf 139101174472891) (lf 139101174472891)) (node (lf 14228807874) (lf 123159932829786) (lf 14228807874) (lf 14228807874))) (node (node (lf 1288047087694594070) (lf 139104664330421) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 1360113478899384334) (lf 123154966773776) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 1630403) (lf 123156980039726) (lf 1630403) (lf 1630403)) (node (lf 66526963769369) (lf 1876088) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 53328528777233) (lf 139104127525053) (lf 53328528777233) (lf 53328528777233)) (node (lf 132504104607913) (lf 123155503644696) (lf 132504104607913) (lf 132504104607913)) (node (lf 14564270279) (lf 131953878499386) (lf 14564270279) (lf 14564270279)) (lf 139103053766869)))) (node (node (node (node (lf 1335431) (lf 1843297) (lf 1335431) (lf 1335431)) (node (lf 123708011454623) (lf 3227907) (lf 123708011454623) (lf 123708011454623)) (node (lf 12685058227) (lf 10201481240) (lf 12685058227) (lf 12685058227)) (node (lf 129207314784459) (lf 1572950) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 10671497359) (lf 128108407095464) (lf 10671497359) (lf 10671497359)) (node (lf 1482921) (lf 3375457) (lf 1482921) (lf 1482921)) (node (lf 103916399648939) (lf 10603905054) (lf 103916399648939) (lf 103916399648939)) (node (lf 62128917192721) (lf 1597560) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 7969822186296669536392) (lf 1657386792527921200) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 837765199746654370) (lf 3383707) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 139101174472877) (lf 14631067738) (lf 139101174472877) (lf 139101174472877)) (node (lf 14832836821) (lf 14630666330) (lf 14832836821) (lf 14832836821))) (node (node (lf 87971601793174) (lf 1693419987324829752) (lf 87971601793174) (lf 87971601793174)) (node (lf 96218677297294) (lf 138548129792016) (lf 96218677297294) (lf 96218677297294)) (node (lf 1679555) (lf 11677876270) (lf 1679555) (lf 1679555)) (node (lf 120410684874907) (lf 15704457322) (lf 120410684874907) (lf 120410684874907)))) (node (node (node (lf 13355786375) (lf 123709823844560) (lf 13355786375) (lf 13355786375)) (node (lf 123708011454621) (lf 3440927) (lf 123708011454621) (lf 123708011454621)) (node (lf 1515699) (lf 10940022812) (lf 1515699) (lf 1515699)) (node (lf 15906480331) (lf 15705047146) (lf 15906480331) (lf 15906480331))) (node (node (lf 11745353871) (lf 129207784521898) (lf 11745353871) (lf 11745353871)) (node (lf 1876149) (lf 3539297) (lf 1876149) (lf 1876149)) (node (lf 103366643826858) (lf 10604036126) (lf 103366643826858) (lf 103366643826858)) (node (lf 16175079633) (lf 1876054) (lf 16175079633) (lf 16175079633))) (node (node (lf 102815008792731) (lf 132506990739664) (lf 102815008792731) (lf 102815008792731)) (node (lf 12684992683) (lf 10939924496) (lf 12684992683) (lf 12684992683)) (node (lf 106115288670369) (lf 1335410) (lf 106115288670369) (lf 106115288670369)) (node (lf 1540279456911474710) (lf 15033221216) (lf 1540279456911474710) (lf 1540279456911474710))) (node (node (lf 18144022470681) (lf 1024059) (lf 18144022470681) (lf 18144022470681)) (node (lf 132503030849709) (lf 95667712540696) (lf 132503030849709) (lf 132503030849709)) (node (lf 1876181) (lf 13087752250) (lf 1876181) (lf 1876181)) (node (lf 120410617757850) (lf 983154) (lf 120410617757850) (lf 120410617757850)))) (node (node (node (lf 11208417415) (lf 860261) (lf 11208417415) (lf 11208417415)) (node (lf 8264866511433774596240) (lf 3457327) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12953526453) (lf 15369207836) (lf 12953526453) (lf 12953526453)) (node (lf 14027415751) (lf 1597526) (lf 14027415751) (lf 14027415751))) (node (node (lf 114910844690577) (lf 132507057873069) (lf 114910844690577) (lf 114910844690577)) (node (lf 11745435815) (lf 3506545) (lf 11745435815) (lf 11745435815)) (node (lf 106115557187765) (lf 10604183582) (lf 106115557187765) (lf 106115557187765)) (node (lf 1728595) (lf 933974) (lf 1728595) (lf 1728595))) (node (node (lf 119857371906203) (lf 7852679251) (lf 119857371906203) (lf 119857371906203)) (node (lf 15906349229) (lf 13087408144) (lf 15906349229) (lf 15906349229)) (node (lf 106115221553312) (lf 13087653934) (lf 106115221553312) (lf 106115221553312)) (node (lf 66526963769431) (lf 15033368672) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 53328528793625) (lf 876635) (lf 53328528793625) (lf 53328528793625)) (node (lf 106114751766673) (lf 13087473688) (lf 106114751766673) (lf 106114751766673)) (node (lf 109964519030918) (lf 15369453626) (lf 109964519030918) (lf 109964519030918)) (lf 123709890978005))) (node (node (node (lf 2885902347) (lf 2007269) (lf 2885902347) (lf 2885902347)) (node (lf 1466531) (lf 3342661) (lf 1466531) (lf 1466531)) (node (lf 12416524441) (lf 95668115193886) (lf 12416524441) (lf 12416524441)) (node (lf 13960265870) (lf 1876163) (lf 13960265870) (lf 13960265870))) (node (node (lf 10268893319) (lf 8855504637150434525356) (lf 10268893319) (lf 10268893319)) (node (lf 15637815465) (lf 3424633) (lf 15637815465) (lf 15637815465)) (node (lf 139100906021045) (lf 1573027) (lf 139100906021045) (lf 139100906021045)) (node (lf 14564368595) (lf 15369715802) (lf 14564368595) (lf 14564368595))) (node (node (lf 1288047087694594062) (lf 138554908639412) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 97318524510375) (lf 9664512016) (lf 97318524510375) (lf 97318524510375)) (node (lf 1663171) (lf 15369355310) (lf 1663171) (lf 1663171)) (node (lf 6241869907) (lf 16913309820) (lf 6241869907) (lf 6241869907))) (node (node (lf 53328528744465) (lf 139104597410012) (lf 53328528744465) (lf 53328528744465)) (node (lf 132504104607889) (lf 15369175064) (lf 132504104607889) (lf 132504104607889)) (node (lf 14564335817) (lf 12483182650) (lf 14564335817) (lf 14564335817)) (lf 139103053766861)))) (node (node (node (node (lf 13020446854) (lf 1585320401323098192) (lf 13020446854) (lf 13020446854)) (node (lf 106113677893785) (lf 3482023) (lf 106113677893785) (lf 106113677893785)) (node (lf 12685090997) (lf 10201530392) (lf 12685090997) (lf 12685090997)) (node (lf 15772377291) (lf 14631305306) (lf 15772377291) (lf 15772377291))) (node (node (lf 11745239183) (lf 130307900137643) (lf 11745239183) (lf 11745239183)) (node (lf 1876137) (lf 3473761) (lf 1876137) (lf 1876137)) (node (lf 103916399583387) (lf 119857371365406) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101206733) (lf 16913031292) (lf 15101206733) (lf 15101206733))) (node (node (lf 1269787) (lf 1657386792527724592) (lf 1269787) (lf 1269787)) (node (lf 1053937981860438178) (lf 83572547584016) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 139101174472861) (lf 15033720928) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443449557) (lf 14630715482) (lf 16443449557) (lf 16443449557))) (node (node (lf 87971601793166) (lf 1024115) (lf 87971601793166) (lf 87971601793166)) (node (lf 1450033) (lf 86871619387416) (lf 1450033) (lf 1450033)) (node (lf 1679561) (lf 11677925422) (lf 1679561) (lf 1679561)) (node (lf 120960977617098) (lf 138554169589866) (lf 120960977617098) (lf 120960977617098)))) (node (node (node (lf 10134610055) (lf 123709823844512) (lf 10134610055) (lf 10134610055)) (node (lf 106113677861009) (lf 3473695) (lf 106113677861009) (lf 106113677861009)) (node (lf 1466519) (lf 95667980976156) (lf 1466519) (lf 1466519)) (node (lf 14832771277) (lf 16107700336) (lf 14832771277) (lf 14832771277))) (node (node (lf 783713206245908614) (lf 1941613) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1026919682631073954) (lf 3441009) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 103366643826842) (lf 128653464518686) (lf 103366643826842) (lf 103366643826842)) (node (lf 15101206673) (lf 835670) (lf 15101206673) (lf 15101206673))) (node (node (lf 120407194837147) (lf 132506990739632) (lf 120407194837147) (lf 120407194837147)) (node (lf 15906218155) (lf 95667175669776) (lf 15906218155) (lf 15906218155)) (node (lf 106115490054320) (lf 1335416) (lf 106115490054320) (lf 106115490054320)) (node (lf 1540279456911376406) (lf 128657893703776) (lf 1540279456911376406) (lf 1540279456911376406))) (node (node (lf 18144022470673) (lf 942187) (lf 18144022470673) (lf 18144022470673)) (node (lf 106114751783081) (lf 102264782405656) (lf 106114751783081) (lf 106114751783081)) (node (lf 1026937276964864194) (lf 12482953274) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 1810525) (lf 16912449650) (lf 1810525) (lf 1810525)))) (node (node (node (lf 13355901063) (lf 1876195) (lf 13355901063) (lf 13355901063)) (node (lf 319523) (lf 3506479) (lf 319523) (lf 319523)) (node (lf 12416622745) (lf 131951865233436) (lf 12416622745) (lf 12416622745)) (node (lf 14027415695) (lf 14630469699) (lf 14027415695) (lf 14027415695))) (node (node (lf 1812127763) (lf 139104127639725) (lf 1812127763) (lf 1812127763)) (node (lf 11342766215) (lf 3539313) (lf 11342766215) (lf 11342766215)) (node (lf 106115557187757) (lf 138549069316126) (lf 106115557187757) (lf 106115557187757)) (node (lf 63227757764691) (lf 983126) (lf 63227757764691) (lf 63227757764691))) (node (node (lf 1286173) (lf 2007157) (lf 1286173) (lf 1286173)) (node (lf 1433647) (lf 9664380944) (lf 1433647) (lf 1433647)) (node (lf 581699) (lf 11677646894) (lf 581699) (lf 581699)) (node (lf 53332287348761) (lf 138553498501216) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 53328528793617) (lf 876603) (lf 53328528793617) (lf 53328528793617)) (node (lf 132504104607917) (lf 10201251864) (lf 132504104607917) (lf 132504104607917)) (node (lf 7047028807) (lf 12483084346) (lf 7047028807) (lf 7047028807)) (lf 123709890977997))) (node (node (node (lf 1171471) (lf 57731273252903) (lf 1171471) (lf 1171471)) (node (lf 1859747) (lf 3359063) (lf 1859747) (lf 1859747)) (node (lf 106115288703129) (lf 102265185058846) (lf 106115288703129) (lf 106115288703129)) (node (lf 13557612686) (lf 1597542) (lf 13557612686) (lf 13557612686))) (node (node (lf 10671546503) (lf 9298226494919463764140) (lf 10671546503) (lf 10671546503)) (node (lf 1400875) (lf 3449251) (lf 1400875) (lf 1400875)) (node (lf 139100906021037) (lf 1597603) (lf 139100906021037) (lf 139100906021037)) (node (lf 14832804051) (lf 14630568026) (lf 14832804051) (lf 14832804051))) (node (node (lf 1288047087694561294) (lf 134705476960436) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 96768768688294) (lf 131951059927056) (lf 96768768688294) (lf 96768768688294)) (node (lf 1728707) (lf 11677777966) (lf 1728707) (lf 1728707)) (node (lf 6241869851) (lf 16107044966) (lf 6241869851) (lf 6241869851))) (node (node (lf 106113677910173) (lf 139104597409980) (lf 106113677910173) (lf 106113677910173)) (node (lf 8855234388183685070992) (lf 10201382936) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 15638077641) (lf 12483231802) (lf 15638077641) (lf 15638077641)) (lf 139103053766813)))) (node (node (node (node (lf 4764852231) (lf 1585320401323098144) (lf 4764852231) (lf 4764852231)) (node (lf 123705863938201) (lf 3547567) (lf 123705863938201) (lf 123705863938201)) (node (lf 16443220149) (lf 138548666662936) (lf 16443220149) (lf 16443220149)) (node (lf 14027432139) (lf 15033958496) (lf 14027432139) (lf 14027432139))) (node (node (lf 10671480967) (lf 129758144512202) (lf 10671480967) (lf 10671480967)) (node (lf 1482925) (lf 3490145) (lf 1482925) (lf 1482925)) (node (lf 102816351084699) (lf 123155906297886) (lf 102816351084699) (lf 102816351084699)) (node (lf 14027432081) (lf 14630469718) (lf 14027432081) (lf 14027432081))) (node (node (lf 32437673631771) (lf 1657386792259289136) (lf 32437673631771) (lf 32437673631771)) (node (lf 1053944578930204834) (lf 85771570872336) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 106115557171361) (lf 1335398) (lf 106115557171361) (lf 106115557171361)) (node (lf 16443482325) (lf 138553095848026) (lf 16443482325) (lf 16443482325))) (node (node (lf 87421510402190) (lf 1024107) (lf 87421510402190) (lf 87421510402190)) (node (lf 62125695688721) (lf 10200834072) (lf 62125695688721) (lf 62125695688721)) (node (lf 1745097) (lf 138550143057966) (lf 1745097) (lf 1745097)) (node (lf 120960977617050) (lf 16107061360) (lf 120960977617050) (lf 120960977617050)))) (node (node (node (lf 11208351879) (lf 123709823778976) (lf 11208351879) (lf 11208351879)) (node (lf 123708011454617) (lf 3522847) (lf 123708011454617) (lf 123708011454617)) (node (lf 101167016493206) (lf 12886179868) (lf 101167016493206) (lf 101167016493206)) (node (lf 15906513101) (lf 1572978) (lf 15906513101) (lf 15906513101))) (node (node (lf 97317584773263) (lf 139104396091627) (lf 97317584773263) (lf 97317584773263)) (node (lf 56628003266567) (lf 3457393) (lf 56628003266567) (lf 56628003266567)) (node (lf 103366643761306) (lf 131951999451166) (lf 103366643761306) (lf 103366643761306)) (node (lf 16174948497) (lf 15704342614) (lf 16174948497) (lf 16174948497))) (node (node (lf 120409073885339) (lf 132506990543024) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685025453) (lf 102264245534736) (lf 12685025453) (lf 12685025453)) (node (lf 106115490054304) (lf 16912769148) (lf 106115490054304) (lf 106115490054304)) (node (lf 1540278906820018198) (lf 131956428636256) (lf 1540278906820018198) (lf 1540278906820018198))) (node (node (lf 53328528793629) (lf 942171) (lf 53328528793629) (lf 53328528793629)) (node (lf 106114751783057) (lf 12886147096) (lf 106114751783057) (lf 106114751783057)) (node (lf 1630279) (lf 119859250413626) (lf 1630279) (lf 1630279)) (node (lf 53332555816989) (lf 16912449656) (lf 53332555816989) (lf 53332555816989)))) (node (node (node (lf 92919001391241) (lf 1908965) (lf 92919001391241) (lf 92919001391241)) (node (lf 1368227) (lf 3522863) (lf 1368227) (lf 1368227)) (node (lf 12953526441) (lf 10469916700) (lf 12953526441) (lf 12953526441)) (node (lf 13960298694) (lf 14631329882) (lf 13960298694) (lf 13960298694))) (node (node (lf 5570256915) (lf 139104396091565) (lf 5570256915) (lf 5570256915)) (node (lf 11745419399) (lf 3252619) (lf 11745419399) (lf 11745419399)) (node (lf 106115557187741) (lf 11678277678) (lf 106115557187741) (lf 106115557187741)) (node (lf 63228026216531) (lf 16912449622) (lf 63228026216531) (lf 63228026216531))) (node (node (lf 121506840682651) (lf 68727597867123) (lf 121506840682651) (lf 121506840682651)) (node (lf 1360113478899417102) (lf 119856431841296) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 680003) (lf 119858445107246) (lf 680003) (lf 680003)) (node (lf 66526426882073) (lf 1876082) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 53328528777241) (lf 745531) (lf 53328528777241) (lf 53328528777241)) (node (lf 106114751733905) (lf 119856968712216) (lf 106114751733905) (lf 106114751733905)) (node (lf 14027399367) (lf 128655343566906) (lf 14027399367) (lf 14027399367)) (lf 139103322218715))) (node (node (node (lf 25840603766799) (lf 66528037642343) (lf 25840603766799) (lf 25840603766799)) (node (lf 1384611) (lf 3424599) (lf 1384611) (lf 1384611)) (node (lf 106115288604825) (lf 12886196254) (lf 106115288604825) (lf 106115288604825)) (node (lf 1712209) (lf 16107724912) (lf 1712209) (lf 1712209))) (node (node (lf 86871620378758) (lf 9298240007367613317292) (lf 86871620378758) (lf 86871620378758)) (node (lf 129205167038635) (lf 3506553) (lf 129205167038635) (lf 129205167038635)) (node (lf 139100906021021) (lf 1335382) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443416787) (lf 128657491050586) (lf 16443416787) (lf 16443416787))) (node (node (lf 88521357615255) (lf 1693419988130267224) (lf 88521357615255) (lf 88521357615255)) (node (lf 96768768688270) (lf 9664610320) (lf 96768768688270) (lf 96768768688270)) (node (lf 1859779) (lf 128654538260526) (lf 1859779) (lf 1859779)) (node (lf 6107586587) (lf 933990) (lf 6107586587) (lf 6107586587))) (node (node (lf 106113677910169) (lf 139104597278908) (lf 106113677910169) (lf 106113677910169)) (node (lf 12550840499) (lf 128653061865496) (lf 12550840499) (lf 12550840499)) (node (lf 14698520779) (lf 138550948364346) (lf 14698520779) (lf 14698520779)) (lf 8265136760400524181660)))))
set_option maxRecDepth 65536 in
private def p1428681 : Prog := (q (q (q (q (q (q (q (q (w 0xfc616c80e706b1 0xfce16880e706a1 0x6621fac17b02d9 0x35a1fbc19d02ee) (w 0x87c1e943f9803e 0x69c0cc43cb8796 0xfee15e82ba834f 0xaee15d82bd0559)) (q (w 0x7921fec21f04bd 0x61c1fa43ff830a 0xa3e143828e830f 0xc52071c0c101c5) (w 0xa3218ac3c103de 0x672158c2930562 0x26c00243f582de 0x98c15d82428803))) (q (q (w 0xac6158805a84c7 0x21e0428087070d 0xe4e1c9833f0009 0xe961a783a50009) (w 0x54a201c2a9054d 0xce4002440581f2 0xd0c002433986d6 0xcec0024343872e)) (q (w 0xe64002433b8702 0x3440a84345868a 0xa4a1cbc1430502 0x6940b64293850a) (w 0xa7e15e829e834b 0x101e0e682bd8516 0xa5a14ec2c30539 0x3a40a84287850e)))) (q (q (q (w 0x7ec0b642978286 0xb0e14e82a283f7 0xcfe1d5833f0159 0xeae10c821b04f9) (w 0xd3e1ed834f0159 0x532204c0c101b9 0x3d40a8440b81e2 0x101c02e440d8286)) (q (w 0xc861908004880f 0x103e19b83530009 0x93c126817d0445 0x2cc07680e082fb) (w 0x4cc07f812a8823 0xa1614282ae8827 0xabe1aa81d306c9 0x10560b381690361))) (q (q (w 0x19211ec2190479 0x66a20bc04d00fa 0x6f4100419b802a 0x27410a82108403) (w 0x106e0c2819c8833 0x9ea20ec22f0451 0x7e40fd441f845e 0x972210c1e503f7)) (q (w 0x45c0a64423838a 0x926124823a884b 0x7aa213c1c70501 0x103a214c15b02ba) (w 0x88a215c0270056 0x2ee125824f0176 0x692125c1d704c1 0xba400241a58352))))) (q (q (q (q (w 0x4140a841a985e6 0x27c002410582a6 0x7160e2827a813f 0xaca174c1a30411) (w 0x6140cb42a98552 0x10b60fb827e85e7 0x10be02c82bd0395 0x4b2218c03900b1)) (q (w 0xb0c104443380a2 0x2140a742c3839a 0xa9e15482a6810b 0xaa60e582bd00b9) (w 0x58215ec1370109 0x440cb41618536 0xa9c10240118332 0x440b942058482))) (q (q (w 0x440024173832e 0xd420cbc353066e 0x63c10542418106 0x23c1a8429b8322) (w 0x10660af8418866f 0x97204dc09b0201 0x26406141018436 0x31e04c80c68187)) (q (w 0x6e2062c0990189 0x86c12d415d82ba 0x8ee10c823a8373 0x8fa0c3c15b030d) (w 0x85c111423f8432 0x86e10d84228447 0x2c2108c09d0421 0x8641244095812a)))) (q (q (q (w 0x92618c83208163 0x615b82830001 0x1212dc2990521 0x2740024097812e) (w 0x26604c8004813b 0x1212ec3470009 0xd2400242838696 0xa6618580048523)) (q (w 0x1215bc34d0009 0xc05640058596 0x2b619e80ac8007 0x272108c15f0421) (w 0xe6c056409d82be 0x2c60c780b0815b 0xa0a0c7c39d04b9 0xe7c148425d8742))) (q (q (w 0xa4618882988507 0x1214cc3a3056d 0x88c128400585a6 0x88e11e80d10142) (w 0xc200423d8176 0xb2e029812c856f 0xc6a120c2410635 0xc20742d380b6)) (q (w 0xc4609c82808617 0x72c02281b303cd 0x9bc1ab43198862 0xd6c0b6836303e6) (w 0x9bc1b141f386a6 0xbaa19ec3570643 0x9fa1a3c1d7066e 0x33411f4349837e)))))) (q (q (q (q (q (w 0xd36113822b0697 0xaa21cdc00f012d 0x1c60eb803900e2 0xd7a1cec18503d1) (w 0xe861ff839f84da 0x1140f48185073d 0x72c150828f0862 0xcdc17582410072)) (q (w 0xd541a383a10366 0xd8c0f9820d00d2 0x78e0f181968483 0xc841ab824106c9) (w 0x9040dd83a08483 0xd6c0b6832106ae 0x7ce1b181f306a6 0x90607a813502a1))) (q (q (w 0xa02190c1850699 0x41c0804337820e 0x4dc08c8084820f 0x9ec0838280810b) (w 0x9ee1ad830a820f 0x41e08381c30389 0x47608f811d04f5 0x9ea08fc0fb04a1)) (q (w 0x54c0e2c14101ee 0xd441668397029e 0x89a128c06900f2 0xbaa118c2310306) (w 0x1dc1288351023a 0x9ee12983fc84a3 0x4b2185c139025d 0x2fc11f4347809e)))) (q (q (q (w 0x4ba1a6c22b044e 0x54a1d0c135017e 0x6441a543a381f6 0x7921a5c2270456) (w 0x4f414041e582ba 0xe4161440f846a 0x5a40f942c380e6 0x8b410241f382ce)) (q (w 0x108e2018208840b 0x9f221ac18d02d9 0x4d40a64437846e 0xd2c0b481e48873) (w 0x8c03243218642 0xc6c18682cd009a 0x1a4039807700f6 0x1360dd83fe8047))) (q (q (w 0x6ee00e842b05a5 0x30a0bfc17f03c9 0x8d413e42d3819a 0x71c0df83fe8877) (w 0xc860c28320837f 0x13221ec2a70489 0x78c0f4404d8386 0xfd20e1c18507fe)) (q (w 0x6cc02281c90376 0x6ee0c283ff03d2 0x54c0a780f30389 0x89a08ec11d011a) (w 0xd7420c821f040a 0xabc1b28197033e 0x9bc1ab818506b2 0xd841b1826d06be))))) (q (q (q (q (w 0x8bc1088226832f 0xd5c1af8185032e 0x994137826d06ce 0x53a0cbc35b06c6) (w 0x77c02c41c58112 0x6040d340598396 0x2ec0c582228303 0x72620c8320834f)) (q (w 0xa8c147829d0375 0x67c1ac82090556 0x6ee0cb81ed0386 0x77e1b3826506c5) (w 0xd520f1c0c30451 0xd8c1cf833d0376 0x6ec15783588377 0x8160b4823a8377))) (q (q (w 0x68c17482a7048d 0xc6c21584168447 0xa9e166807506a2 0x1a41a883970239) (w 0x77c19e802305d6 0xd640dd819703da 0x9441cb83508047 0x8c153411d80d2)) (q (w 0xd6419e811d061a 0x77c0dd819703da 0xe40db82a88047 0xd8c0e1839e823b) (w 0x6940ef833d03ee 0x8c1a9835b03e6 0x4401681988047 0x68c21e82e8805b)))) (q (q (q (w 0x69606380dc832f 0x3820dbc039080d 0x1e41844025804a 0x6ee0fd81e680f3) (w 0x3ae05080eb02f9 0x7ac0f481bd0869 0x8ac16982268387 0x6640bb81c283bf)) (q (w 0x6340d84177833a 0x70e07a84388363 0x8ea0f9c0d3047d 0x6f40ae41fb81a2) (w 0x7e41a481ba837b 0x26a0b3c42902ce 0x62c11541038206 0x7c4103418b8452))) (q (q (w 0x8a40f9812e8377 0xc12e41f18316 0xc19c41f387ae 0x25c06e41f986e6) (w 0x25e05680030132 0x94606f839b01b9 0x92619480030491 0xa9e13e81c70201)) (q (w 0xc19d42a98502 0x34c09542af8712 0x2fc108810b0452 0x45608a82ae8423) (w 0x4f411a82a7081d 0xa9e085812a827b 0x3aa157c4270201 0xabc0dc40eb846e))))))) (q (q (q (q (q (q (w 0xabe028812e8373 0x8ea166c133029d 0x64613e827f0322 0x1ee0ec807b032d) (w 0x4e006801301c1 0x532070c21f0485 0xcdc20f42d38272 0x13c0f342eb845e)) (q (w 0xc260c2819883cf 0xc361be81d705d9 0xc6e0e981d705f1 0xc6c18281d507a5) (w 0xea40ec82f48637 0x54a0ecc31b076a 0xc8a17ac0ed022e 0x50c0a6433783aa))) (q (q (w 0x3d4124433981d2 0x1004096433d81f2 0x2c606880b08693 0x842075c0a901d5) (w 0x29c09e42118152 0xb0e0ea82c2827b 0xada0b3c16b02cd 0x33411d416b815a)) (q (w 0x69605981a48477 0xade08981410299 0x25c1a8c1130299 0x85c10c824c86a7) (w 0x40e081810e842f 0x40a126c0b302f9 0x5e41794103801a 0x61e0c381e482f3)))) (q (q (q (w 0x8fa0cdc0290335 0xfaa0c5c2290316 0xa6211fc3df043e 0x24a1aac3d90006) (w 0x25a1abc1af0356 0x89a1acc1350266 0x104a0cac24f032a 0xc42127c0a7018a)) (q (w 0x3e4212435b845e 0x8dc0dc843686bb 0xf5c12b83da846f 0x95c0f9435f87b2) (w 0xd7c0018299074a 0x854001809c84af 0x85607f816a813b 0x4cc20980db0299))) (q (q (w 0x4be029812e81b7 0x57c0ad81630699 0xd36046814e82bf 0x4d409980f70491) (w 0x43a1afc14f02a6 0x8521b0c0fd016a 0x4021b1c0f301ee 0x6460c882a9040a)) (q (w 0x8160c880d10551 0xd960c580d10451 0x5ca1b3c0e70591 0x5660c282f302b2) (w 0x6a209dc13b0259 0x26217dc2fb0006 0x4e409543978006 0xe7e10b80968737))))) (q (q (q (q (w 0xdde138826d06ed 0xf5e1e480030689 0xe321ecc141029d 0x1140bb438d87e6) (w 0x5a40fa817e82ef 0x7d60d1824482ff 0x6661fb81b10331 0x3720d8c2710765)) (q (w 0x9941e1424d849a 0x4144804887b7 0x5540ab81ce8003 0x5560ed842e8093) (w 0xf820abc26907b5 0x10a0e7c26704ca 0x9bc1f64017802e 0x20abc157078e))) (q (q (w 0x73401b8019000e 0xa74218805d0396 0xe415582a3051e 0x660568396800f) (w 0xde137827307c1 0x76e1f4822f07c5 0x99e16f819707cd 0x76e1f5826d03b5)) (q (w 0x1620aac1dd02a9 0xaac151828f053a 0x1640aa820680b3 0xefc13683c280b3) (w 0x9bc1d94037806e 0x99416f4155874e 0xc14841dd85c6 0x9ce0fe828084d3)))) (q (q (q (w 0xddc1bd827507c1 0x64407c816a84eb 0xeba144c1390756 0x8da148c3b304da) (w 0x9b41f242a38286 0x50c0a0809c86ef 0x1bc03a82c6872f 0xd9e1b3832e80eb)) (q (w 0xe9e05180a701f9 0xb221d1c08d0745 0xcc203ac07500f2 0x9ac1f6407984e2) (w 0x9941bd426b84e2 0x27a135c26b06fe 0x74c111415b82b6 0xcbc16483230666))) (q (q (w 0x3e4169437f86ce 0x9bc13b837a875f 0xdbc13883c284ef 0x9bc181427784ee) (w 0x75402c42f785ee 0xc1a140598072 0x53407d80928007 0xeec0014343829e)) (q (w 0x85400c839a8007 0xbec03b82688777 0xf0e08b8404877f 0xc4a1e3c26503e5) (w 0x1de1df82fb00ee 0xcc21dfc18503bd 0x5140e243db84ca 0x3441398092838b)))))) (q (q (q (q (q (w 0x9ce0a7814d01e6 0xae4147829d0631 0x9fc12a824b0582 0x29c151424b8072) (w 0x78e11781e2853b 0x9d4151c29d0832 0x10641df82748573 0xd0a160c27701aa)) (q (w 0x640898133068e 0x8ac10c8233042a 0xfb218cc185044e 0xc640e7c1cf06ee) (w 0xb0402082030832 0x7260e481ce8633 0xd0a18cc1570632 0x4b400c804f0226))) (q (q (w 0xeac14e82150256 0xcc18443478272 0xd440a780fd005e 0x4f411580190226) (w 0x4e41d581850832 0x4e41278190805f 0x8e411d812a8067 0x29c13982a90216)) (q (w 0x3541a3802f0066 0xc6409c80410406 0x15c1a141918582 0x44c12782eb029e) (w 0x854095812d0032 0x8e609c83ab053a 0x53c07e808900a5 0xc096811306a2)))) (q (q (q (w 0x4e41d5813d042a 0x64411c8059006e 0x80c06a82c10632 0x5ca044c0730082) (w 0x5640d3823d02c6 0xd5c049811f0442 0x3e40a9814d026e 0x80c0e48117014a)) (q (w 0xb0404481570082 0x79c0b3815c823f 0xba20acc04f03fa 0xd041ca83c1000e) (w 0x15402c815905ae 0x53c07b80f90126 0x48408f813905a6 0x75404481170582))) (q (q (w 0x1e03980410406 0x10e202cc3c7069d 0x162044c21506c6 0x9941db411f81fe) (w 0x5ce00381638766 0x8e40c8c117075d 0x69c0f18274834f 0x80c06a8419053a)) (q (w 0x10ea0e4c1730082 0x50c11a81b90286 0xecc138836c8373 0x5520f1c00703ab) (w 0x88c16a80f7005e 0xec406a82d301ca 0x44c08b833e83cf 0x87c148813d03ce))))) (q (q (q (q (w 0x7641da83ad0762 0x1c0b981c903c6 0x1e020820300e6 0x1c039c0790639) (w 0x1c1ed833480f3 0xbe017805282e7 0x3dc0448033025a 0x88c16481c501e6)) (q (w 0x3941948333043e 0x4e40a7806905a6 0x1e40b981a7065e 0xcac06a82030082) (w 0xce0038337000e 0x106196826d0661 0x44c08b8249027a 0x1c03c81730066))) (q (q (w 0xce06880fc800f 0x87c0d180e7048d 0x3941fc82c480f3 0x2260a2814d038a) (w 0x5ce17682710605 0x9da0d1c0f704d1 0x9941f541c9877e 0x99418141e387de)) (q (w 0x7f600381e7860e 0x772110c2b101ad 0x3940228221003e 0x104c1a8812d017a) (w 0x70c02c80ff0266 0x7f408c83a30582 0x886189826883bb 0x3f402c81330299)))) (q (q (q (w 0x10e405f83648473 0x8e4099834c817f 0x7740e780bf00b2 0x7f408c82c101aa) (w 0x8040f541dd8832 0x614115812503d2 0x55c0e782310403 0xaf410180f9029a)) (q (w 0x77420c82c10232 0xd2c0f241dd83fa 0x73a0b4c1690306 0x7740c1c1570642) (w 0xaf403a41dd8832 0xb040fe81dd0232 0x4cc09a81a28473 0x214189814f02a6))) (q (q (w 0x774034823900de 0x1be16081fd0232 0x32418880570615 0xb4c0d380fd0066) (w 0x21609c814f0126 0x2bc00d80350001 0x22402d805d04de 0xad4143828f01b2)) (q (w 0xc0c17e830500f2 0x7c04280f90602 0xbc404982c500aa 0x1c10180d505ce) (w 0x1a416980e50242 0xb040378139029e 0x8bc0f082268003 0x6412782eb00a6)))))))) (q (q (q (q (q (q (q (w 0x70c10a839b025a 0xaa200dc1390756 0x106400d83a70066 0xaf409c82d301aa) (w 0xce160806f0002 0xd617081f507d1 0x4e41158185025d 0xa1c06b80bd00a7)) (q (w 0xb8401a801f056a 0x108a01ac2d301ca 0x35c0088295033e 0xec400f81d30506) (w 0x74c16a401185ba 0x100c06b8209003e 0x91415a82b3050e 0x1540cf802c80ab))) (q (q (w 0x14c05e82250022 0xaa4102822d006a 0xcc05180f90832 0x39406a8001057a) (w 0x4e40a7806905a6 0x93a000c2c100de 0xd8c17d812d005e 0x23407d80f301ee)) (q (w 0xb4c0a78001038a 0x4e41d5800701aa 0xc0a000c06f0582 0xbec09e82ff04da) (w 0x40898119022e 0x6160800700de 0x46000833507b6 0xb608c808d06bd)))) (q (q (q (w 0xb4c07c84190035 0xccc10f837e8037 0x1d400d832f0656 0x4640168011057a) (w 0x1c160800105ca 0x9941d2400181aa 0x3541c6400784ba 0xb605381b88023)) (q (w 0x5f2007c00f0205 0x29c11b402f842e 0xd609f81588067 0x5a2029c11301b5) (w 0xf400340558462 0x7b41ce406f8002 0x804013834880eb 0x1f4101841900aa))) (q (q (w 0x144214806f00ce 0x100202ac26b0002 0x1540628131004e 0x35402880670852) (w 0x9ac0e1806f0002 0x4ac10c816a80ab 0x55a037c4130452 0x42c096405580aa)) (q (w 0x15602a814704d6 0x42c10880190255 0x1440ab4085842e 0x413580550113) (w 0x4cc07c805880ab 0x29e120814f02a6 0x1de11080770375 0x3408480990251))))) (q (q (q (q (w 0x12c09b806500c6 0x98415f840300ee 0xd3c1aa825703b2 0x45c0898119015a) (w 0x80c00080a70222 0x12e13580550482 0x19a02ac03d0131 0x7c402a8077804e)) (q (w 0x9ac025815f0832 0x57c0f880990002 0x73c025826b0832 0x2641b0814c814f) (w 0x2fc0c58125024e 0x17c0e7841902be 0x9ac0258081014e 0x47a025c0d50002))) (q (q (w 0x73c044812d0742 0x9ac0258147022e 0x1004098404b8002 0x194031800d00aa) (w 0x360ab80510852 0x12e000826b0096 0x1414c807b0505 0x43403380270352)) (q (w 0x85415480f9045a 0xc2c09680c901fe 0x20402581390756 0x9e000807f01ca) (w 0x34406282890255 0x15609c824f0552 0xef41e080e10789 0x81c152826f050a)))) (q (q (q (w 0xb5c0f782c680c7 0x99c0318315032e 0x3941d382a9045a 0x7fa031c20303b2) (w 0x89c13e818904b2 0x3e4117835b0032 0x4f420c8063083a 0x354013805100aa)) (q (w 0x1a409c83ab0406 0x403f808100fa 0x62013c04b05a6 0xaa41538019819a) (w 0x9c08b811300c7 0x9e02581390756 0x45c089813d0775 0x9c0a7815100aa))) (q (q (w 0x12c06a81390756 0x1961d38204804f 0x7fc0b2818d0175 0x2ac140827d038e) (w 0x1ee10f822280cf 0xdd41be82cf01ce 0x1e41ef408986f2 0xa1416f83e707d6)) (q (w 0x1d410382a504e2 0x354151808904ee 0x1a401382750096 0x403f81d90102) (w 0x9c13a40758406 0x2d40ad822a80f3 0x28c20c809b021e 0x5341cb83be8113)))))) (q (q (q (q (q (w 0x9dc061808901fa 0x17c040802701aa 0x1e4016800100ea 0x2740e440758096) (w 0x45c0898079005a 0x9c02580d500ea 0x9c02580d50572 0x56c01e808880eb)) (q (w 0x406a841903be 0x7e413881f28003 0xb406180010113 0x50406a802700f2) (w 0x60258075029e 0x1d608b81130111 0x12c03c802d0002 0xe9c1a84001804e))) (q (q (w 0x44c1ec40278282 0x1e613783b88097 0x2661ea826507a1 0xb4a04dc0010106) (w 0x6441eb409d822e 0xce09c8033049e 0xabc0ae822503d5 0x19403c805102ce)) (q (w 0x8b4131811105a6 0xc6c1e981390552 0x9c1e883a900fe 0xf3c1e5808107e2) (w 0x9c41b840658106 0x20c1e8806500f3 0x3fc219806680cb 0x4e4019822f0552)))) (q (q (q (w 0x3541e8806500f2 0x26c000808300fa 0x19600080988067 0x79a033c4190305) (w 0x6ac179407d83ae 0x7c0db816f00ff 0x99419a82e3060e 0x26e0338157039e)) (q (w 0x5bc0ab807f039d 0xb7c181801f036e 0x1f4033809b0662 0x23c0f1807d82c6) (w 0xcc03480650122 0x954216832480cb 0x106019804080ff 0xcbc154822d01c1))) (q (q (w 0xccc06a802706ce 0x52c042409b8272 0x4e400d81170226 0x9bc03f83fc810b) (w 0xcbc04d82ad07f6 0x35409c832b010a 0xc9c048808b0666 0xc7203fc3310002)) (q (w 0x194020807f04e2 0xc9c04782e503ae 0xcc419183330002 0x9b41e640418066) (w 0x27203fc00107a2 0x4b400c80cd0512 0x4e415483ab0616 0x8ec085839a8137))))) (q (q (q (q (w 0xa6c10582d306ae 0x7dc216821b00aa 0x4e4154808f0116 0x1fc06a8037049e) (w 0xde13a803300ca 0x24c08e80350771 0xea403481d905f2 0x114185403587a2)) (q (w 0xa3c06b805b017a 0x8b412182b5050e 0xe9c1e782a90796 0x21c169801b01ca) (w 0xb6400f80350232 0xcc034800101aa 0x106a00dc0650272 0xc60b782f30062))) (q (q (w 0xa3c0c281770861 0x6dc0e6801d0542 0xe413783b90062 0x6c04681d905f2) (w 0xf2401b804100d2 0x41e883a90732 0x6e00083d100f2 0xb8416d827b05b9)) (q (w 0x394169403185be 0x2f400c80d7022e 0x97a01ac1390756 0x90c1f483e704a6) (w 0x96c0d0816080ab 0xf7404a81b5048a 0x84c0ba821d07be 0x72c018800900aa)))) (q (q (q (w 0xa3414283fb036e 0x174145829f0092 0x7dc10540098072 0x9bc12283c5033e) (w 0x7440eb83eb03b6 0xb4c07280d90012 0xe6c10a80b9022e 0xa341428293006a)) (q (w 0x8b41d5803900ba 0x4e406a80270552 0x10b40df81008013 0xb7c13782d68063) (w 0x55417b8009003e 0x4e404280270062 0x104019806901aa 0x22c0328037005a))) (q (q (w 0x2600d808f0122 0x9e16f8271059d 0xde41ba827b0395 0xc6138830d06fa) (w 0x1c4019c1b307fd 0xfec14f803107d6 0x9dc01c805d0516 0x7dc0138173003e)) (q (w 0x2415181d504ee 0xdc00d8091011e 0x104032806901aa 0x5fc0fd83108013) (w 0x44c166401b83ee 0x9ac004800c8063 0xd60998058801b 0x83a001c26f0005))))))) (q (q (q (q (q (q (w 0x44c02c4037830e 0x1ac07d807c8083 0x88419e835505f6 0x53c0a981370266) (w 0x2641e182410082 0x4004800d00ce 0xd4135400d84d6 0x4640a78153019e)) (q (w 0x19c00483c3001a 0xd603c83d0801b 0x13405840498002 0x83c1068037020e) (w 0x294024827703ee 0x240a7813902a6 0x4e40a18089001a 0x24006804b029e))) (q (q (w 0x6410a839a806f 0xeac1548205046a 0x83410d827e8093 0x1540fb827680ab) (w 0x45c0a88049006a 0x340258001006e 0x50c04440498012 0xdc08b80490272)) (q (w 0xde004800d0096 0xf5c02a81f70005 0xf0c20681f30002 0x4e415c40018096) (w 0x3406a80370002 0xaec1fe40018012 0x3b4011400381c2 0x43c00980068013)))) (q (q (q (w 0x37406380078246 0x53405080230166 0x3608b80010012 0x9aa004c0010011) (w 0x8c05980dd0182 0xde05984088027 0x2400680010025 0x36060806e8013)) (q (w 0x4e1b681d306e1 0x534074800d04d5 0x57c12840498832 0x1240a5826b0182) (w 0x401181cf0012 0x4d4060818a8013 0x10640e7826b0093 0x2600480010046))) (q (q (w 0x85c04b8233039d 0x102c0788113005e 0x4004835d0046 0x2cc00380dc805f) (w 0x51c011821706b2 0xbc00480010292 0x1040a7400784d6 0x73a004c0e901da)) (q (w 0x2620c80090092 0x54c09a811700b1 0x8c004810502a2 0x261358001000e) (w 0xe7a017c0010045 0xf0c01180f1020a 0x34c065824c8083 0x2a407a81510046))))) (q (q (q (q (w 0x400380090082 0x6403080de8003 0xd4408b82a90136 0x1e09c83ab05a6) (w 0x4ec029805f021d 0x3a40768205042a 0x4e41d580070296 0xa04058819a800f)) (q (w 0x3bc01f809300ae 0x74c03d40098272 0xa0c0c78299000a 0x2401d8393068a) (w 0x3bc072800700d2 0x4ec0a58053021e 0x3b40748215040a 0x409c83ab005e))) (q (q (w 0x22c00d82ca800b 0x3a40768215000a 0xbc00381390756 0x45c03140058002) (w 0xeac00282d306a2 0xda002c0010272 0x4e4016800d01da 0x5440188204800f)) (q (w 0x10640038139000a 0xd4a002c001005e 0x141ae80f101d6 0x409c83ab005e) (w 0x792003c275000b 0x6141848199082a 0x1ec1ba40098056 0x88a006c37d06f2)))) (q (q (q (w 0x3413883e7047e 0x1c0048276801b 0x1401780830102 0x54c07680888013) (w 0xce400280090096 0x22200cc02f0002 0x44c08b8009052e 0xbc00280010032)) (q (w 0x6607681a48013 0x3bc04480b30049 0x24c077814d0282 0xbc0048007005a) (w 0xd200dc001000a 0x5340728027001a 0x1a400d81c5028a 0x1d4000800503b2))) (q (q (w 0x4003802d000a 0x89c13c81e88037 0x7402d8185008a 0xa3c0a080890822) (w 0xba407282ab029a 0x9dc0168419001a 0xde2006c073004e 0x3400ec3e704e2)) (q (w 0x464004802f006a 0x1a4003801b011a 0xdf2006c001000a 0x4a00dc3eb04e2) (w 0xd400d81d30362 0xa006c005001a 0x7dc12a8281045a 0x524137836f085a)))))) (q (q (q (q (w 0x3c04f400381ca 0x5340a080970822 0x92a007c36b06e6 0x4e0348111028e) (w 0x9c41ba8003001d 0x11c019842e8007 0x4c001837b062e 0x5cc04580690072)) (q (w 0x9dc0fb8073011e 0x1400d81d5003a 0x1c0168009005e 0x752001c00d0002) (w 0xc0b9801b03ae 0xe002800d011e 0xa5c17a80050111 0x4001804b005e))) (q (q (w 0x6411781948007 0xadc04b84190822 0xbc07880eb042e 0x600080050006) (w 0xe3a001c11b002d 0x5e2002c38b04da 0x2dc071400782f6 0x3613783848013)) (q (w 0x12007c001071e 0x1b416840058002 0x7aa009c30f063e 0xe3a00bc1e9037a) (w 0x5b200cc36904e2 0x3a003c04d000e 0xe3c136838b030a 0xcec010819d0002)))) (q (q (q (w 0xc24007401b8002 0x6bc136838b003b 0x960008021071e 0x45200ec0210039) (w 0x70411a80430006 0xc840038421044e 0x41c0838902da 0xe1c16182ef001e)) (q (w 0x740cf81ad0326 0x8420c83830302 0x2c00a80250002 0x6c002816f02e2) (w 0x62001c0010676 0x1dc1c7800d00a2 0xcec001831f007a 0x400c40038002))) (q (q (w 0x260148008800f 0x35c1c8822f0021 0x89c11580bd04ca 0xa34149838f0832) (w 0x4c18f801f00b6 0x5c022804f00a2 0x24011800f030a 0xc00382d10676)) (w 0x50002 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1428681 : (runProg 5 (evenMask 217) (s1428681,get4 s1428681 0) p1428681).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h61 h69 h73 h91 h95 h103 h107 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u91 Z3051 91) 123) 127)
  have u121 := (R u127 (R u123 (R u91 Z3057 91) 123) 127)
  have u115 := (R u127 (R u123 (R u91 Z3062 91) 123) 127)
  have good : Claims4 f s1428681 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z2381,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z811,(R (R Z3227 u125 125) u128 128),Z811,Z811⟩,⟨(R (R Z1286 u73 73) u121 121),Z3936,(R (R Z1286 u73 73) u121 121),(R (R Z1286 u73 73) u121 121)⟩,⟨(R u103 Z1881 103),(R Z4066 u32 32),(R u103 Z1881 103),(R u103 Z1881 103)⟩⟩,⟨⟨(R u103 Z333 103),Z2692,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u82 Z906 82),Z3724,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1447,Z3968,Z1447,Z1447⟩,⟨Z2027,(R Z4098 u121 121),Z2027,Z2027⟩⟩,⟨⟨Z565,(R (R Z2880 u55 55) u64 64),Z565,Z565⟩,⟨Z1064,Z3864,Z1064,Z1064⟩,⟨Z1539,Z3997,Z1539,Z1539⟩,⟨(R u98 Z2152 98),Z4129,(R u98 Z2152 98),(R u98 Z2152 98)⟩⟩,⟨⟨Z752,(R (R Z3094 u59 59) u64 64),Z752,Z752⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z3916 u124 124),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z4030,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,⟨Z2311,(R Z4159 u121 121),Z2311,Z2311⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z2460 u47 47) u64 64),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z817,Z3445,Z817,Z817⟩,⟨(R u91 Z1370 91),Z3940,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u98 Z1936 98),(R Z4072 u32 32),(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z2748 u119 119) u125 125),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u82 Z912 82),Z3763,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R Z1494 u95 95),Z3974,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u103 Z2042 103),(R Z4115 u107 107),(R u103 Z2042 103),(R u103 Z2042 103)⟩⟩,⟨⟨Z643,Z2901,Z643,Z643⟩,⟨(R u82 Z1103 82),Z3897,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1646,Z4010,Z1646,Z1646⟩,⟨(R (R Z2191 u47 47) u59 59),Z4134,(R (R Z2191 u47 47) u59 59),(R (R Z2191 u47 47) u59 59)⟩⟩,⟨⟨Z777,(R u63 (R u61 Z3127 61) 63),Z777,Z777⟩,⟨Z1210,Z3921,Z1210,Z1210⟩,⟨(R u98 Z1739 98),(R Z4050 u32 32),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R (R Z2326 u111 111) u125 125),(R Z4163 u124 124),(R (R Z2326 u111 111) u125 125),(R (R Z2326 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z2538 u115 115) u121 121),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z823,Z3506,Z823,Z823⟩,⟨Z1394,Z3948,Z1394,Z1394⟩,⟨(R u98 Z1948 98),(R Z4078 u32 32),(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨Z388,Z2782,Z388,Z388⟩,⟨(R Z941 u27 27),Z3830,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z3978 u121 121),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2063,(R Z4120 u107 107),Z2063,Z2063⟩⟩,⟨⟨Z660,(R (R Z2910 u119 119) u128 128),Z660,Z660⟩,⟨(R u82 Z1115 82),(R Z3903 u32 32),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R Z1656 u95 95) u128 128),(R Z4019 u32 32),(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,⟨Z2223,(R Z4138 u121 121),Z2223,Z2223⟩⟩,⟨⟨Z782,(R u63 (R u61 Z3137 61) 63),Z782,Z782⟩,⟨Z1217,Z3926,Z1217,Z1217⟩,⟨(R u103 Z1779 103),Z4056,(R u103 Z1779 103),(R u103 Z1779 103)⟩,Z2345⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u98 (R u82 Z2586 82) 98),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u82 (R u65 Z862 65) 82),Z3613,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u91 Z1426 91),Z3962,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R (R u103 Z2008 103) u111 111) u119 119),Z4086,(R (R (R u103 Z2008 103) u111 111) u119 119),(R (R (R u103 Z2008 103) u111 111) u119 119)⟩⟩,⟨⟨Z519,Z2799,Z519,Z519⟩,⟨Z970,Z3858,Z970,Z970⟩,⟨Z1530,Z3986,Z1530,Z1530⟩,⟨(R (R (R Z2114 u73 73) u107 107) u121 121),Z4124,(R (R (R Z2114 u73 73) u107 107) u121 121),(R (R (R Z2114 u73 73) u107 107) u121 121)⟩⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z3010,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,⟨(R (R Z1154 u31 31) u55 55),Z3909,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z4025,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2242,(R Z4150 u124 124),Z2242,Z2242⟩⟩,⟨⟨Z792,Z3223,Z792,Z792⟩,⟨Z1226,Z3931,Z1226,Z1226⟩,⟨(R u98 Z1827 98),Z4061,(R u98 Z1827 98),(R u98 Z1827 98)⟩,Z2361⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2435,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z813,Z3321,Z813,Z813⟩,⟨(R u82 Z1319 82),(R Z3937 u121 121),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1886,(R (R Z4068 u32 32) u107 107),Z1886,Z1886⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z2697 u115 115) u124 124),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u82 Z907 82),Z3758,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1478,(R Z3970 u107 107),Z1478,Z1478⟩,⟨Z2031,(R Z4100 u124 124),Z2031,Z2031⟩⟩,⟨⟨Z615,(R (R Z2881 u55 55) u64 64),Z615,Z615⟩,⟨(R Z1070 u69 69),Z3881,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1541,Z3998,Z1541,Z1541⟩,⟨(R u98 Z2154 98),(R Z4130 u121 121),(R u98 Z2154 98),(R u98 Z2154 98)⟩⟩,⟨⟨(R (R Z773 u95 95) u111 111),(R (R Z3096 u59 59) u64 64),(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R (R Z1181 u95 95) u119 119),Z3917,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u98 Z1731 98),(R Z4031 u121 121),(R u98 Z1731 98),(R u98 Z1731 98)⟩,⟨Z2320,(R Z4160 u124 124),Z2320,Z2320⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z2482 u111 111) u128 128),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z819,Z3463,Z819,Z819⟩,⟨(R u123 (R u91 Z1371 91) 123),Z3942,(R u123 (R u91 Z1371 91) 123),(R u123 (R u91 Z1371 91) 123)⟩,⟨(R u98 Z1937 98),(R Z4074 u32 32),(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z2752 u119 119) u125 125),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u82 Z914 82),Z3764,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z3975 u115 115),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u103 Z2045 103),(R Z4117 u107 107),(R u103 Z2045 103),(R u103 Z2045 103)⟩⟩,⟨⟨Z647,(R (R Z2906 u119 119) u128 128),Z647,Z647⟩,⟨(R u82 Z1107 82),Z3899,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1649,(R Z4012 u121 121),Z1649,Z1649⟩,⟨(R (R Z2193 u47 47) u59 59),(R Z4135 u115 115),(R (R Z2193 u47 47) u59 59),(R (R Z2193 u47 47) u59 59)⟩⟩,⟨⟨Z778,(R u63 (R u61 Z3128 61) 63),Z778,Z778⟩,⟨Z1212,Z3922,Z1212,Z1212⟩,⟨(R u98 Z1742 98),Z4052,(R u98 Z1742 98),(R u98 Z1742 98)⟩,⟨(R (R Z2328 u111 111) u125 125),(R (R Z4165 u121 121) u124 124),(R (R Z2328 u111 111) u125 125),(R (R Z2328 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u34 (R u18 Z2557 18) 34),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z825,Z3540,Z825,Z825⟩,⟨(R u91 Z1421 91),Z3954,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u103 Z1985 103),(R Z4082 u107 107),(R u103 Z1985 103),(R u103 Z1985 103)⟩⟩,⟨⟨Z399,Z2783,Z399,Z399⟩,⟨(R u91 Z948 91),Z3831,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1527,(R Z3979 u124 124),Z1527,Z1527⟩,⟨Z2064,(R (R Z4121 u107 107) u121 121),Z2064,Z2064⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R u61 Z2918 61),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u82 Z1120 82),Z3905,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R Z1657 u95 95) u128 128),Z4021,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,⟨Z2229,(R Z4139 u124 124),Z2229,Z2229⟩⟩,⟨⟨Z784,(R u63 (R u61 Z3138 61) 63),Z784,Z784⟩,⟨Z1222,Z3927,Z1222,Z1222⟩,⟨(R (R Z1796 u107 107) u115 115),Z4058,(R (R Z1796 u107 107) u115 115),(R (R Z1796 u107 107) u115 115)⟩,Z2356⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u98 (R u82 Z2587 82) 98),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u82 (R u65 Z864 65) 82),Z3641,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u91 Z1428 91),Z3963,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R (R u103 Z2009 103) u111 111) u119 119),Z4090,(R (R (R u103 Z2009 103) u111 111) u119 119),(R (R (R u103 Z2009 103) u111 111) u119 119)⟩⟩,⟨⟨(R u91 Z546 91),Z2802,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u82 Z1009 82),Z3860,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1533,(R Z3988 u32 32),Z1533,Z1533⟩,⟨(R u98 Z2145 98),Z4126,(R u98 Z2145 98),(R u98 Z2145 98)⟩⟩,⟨⟨(R (R Z748 u31 31) u47 47),(R (R Z3013 u121 121) u124 124),(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,⟨Z1156,(R Z3912 u115 115),Z1156,Z1156⟩,⟨(R u98 (R u65 Z1692 65) 98),Z4027,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u61 Z2282 61),Z4152,(R u61 Z2282 61),(R u61 Z2282 61)⟩⟩,⟨⟨Z795,(R (R Z3224 u125 125) u128 128),Z795,Z795⟩,⟨Z1228,Z3933,Z1228,Z1228⟩,⟨(R u98 Z1836 98),(R Z4062 u121 121),(R u98 Z1836 98),(R u98 Z1836 98)⟩,Z2363⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R Z2456 u47 47) u64 64),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,⟨Z815,Z3335,Z815,Z815⟩,⟨(R u82 Z1325 82),(R Z3938 u124 124),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u103 Z1892 103),(R Z4069 u32 32),(R u103 Z1892 103),(R u103 Z1892 103)⟩⟩,⟨⟨(R u103 Z336 103),Z2736,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u82 Z909 82),Z3761,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1481,Z3971,Z1481,Z1481⟩,⟨(R u103 Z2039 103),Z4102,(R u103 Z2039 103),(R u103 Z2039 103)⟩⟩,⟨⟨Z618,(R (R Z2883 u55 55) u64 64),Z618,Z618⟩,⟨(R Z1072 u69 69),Z3895,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1542,Z4000,Z1542,Z1542⟩,⟨(R u98 Z2157 98),(R Z4131 u124 124),(R u98 Z2157 98),(R u98 Z2157 98)⟩⟩,⟨⟨(R (R Z774 u95 95) u111 111),(R u63 (R u61 Z3125 61) 63),(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨Z1182,Z3919,Z1182,Z1182⟩,⟨(R u98 Z1735 98),(R Z4032 u124 124),(R u98 Z1735 98),(R u98 Z1735 98)⟩,⟨(R (R Z2323 u111 111) u125 125),Z4161,(R (R Z2323 u111 111) u125 125),(R (R Z2323 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z2484 u111 111) u128 128),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z820,Z3464,Z820,Z820⟩,⟨(R u123 (R u91 Z1383 91) 123),Z3943,(R u123 (R u91 Z1383 91) 123),(R u123 (R u91 Z1383 91) 123)⟩,⟨(R u98 Z1942 98),(R Z4075 u32 32),(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩,⟨⟨(R Z347 u69 69),Z2753,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u82 (R Z916 u66 66) 82),Z3828,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3976,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u103 Z2046 103),(R (R Z4118 u107 107) u115 115),(R u103 Z2046 103),(R u103 Z2046 103)⟩⟩,⟨⟨Z648,(R (R Z2907 u119 119) u128 128),Z648,Z648⟩,⟨(R u82 Z1109 82),Z3900,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R Z1654 u95 95) u128 128),(R Z4014 u124 124),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨(R (R Z2195 u47 47) u59 59),Z4136,(R (R Z2195 u47 47) u59 59),(R (R Z2195 u47 47) u59 59)⟩⟩,⟨⟨Z779,(R u63 (R u61 Z3135 61) 63),Z779,Z779⟩,⟨Z1213,Z3924,Z1213,Z1213⟩,⟨(R u98 (R Z1745 u66 66) 98),(R Z4054 u107 107),(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩,⟨Z2329,(R Z4166 u121 121),Z2329,Z2329⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 (R u82 Z2577 82) 98),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u18 (R u1 Z833 1) 18),Z3542,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u91 Z1423 91),Z3957,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u103 Z1988 103),Z4083,(R u103 Z1988 103),(R u103 Z1988 103)⟩⟩,⟨⟨(R u1 Z417 1),Z2788,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z951 91),Z3832,(R u91 Z951 91),(R u91 Z951 91)⟩,⟨Z1528,Z3980,Z1528,Z1528⟩,⟨Z2067,(R (R Z4122 u107 107) u124 124),Z2067,Z2067⟩⟩,⟨⟨Z671,Z2965,Z671,Z671⟩,⟨Z1129,(R Z3907 u107 107),Z1129,Z1129⟩,⟨(R u34 (R u1 Z1663 1) 34),(R Z4023 u107 107),(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩,⟨Z2230,Z4140,Z2230,Z2230⟩⟩,⟨⟨Z786,(R u63 (R u61 Z3139 61) 63),Z786,Z786⟩,⟨Z1223,(R Z3929 u107 107),Z1223,Z1223⟩,⟨(R u34 Z1802 34),(R Z4059 u115 115),(R u34 Z1802 34),(R u34 Z1802 34)⟩,Z2357⟩⟩,⟨⟨⟨Z300,Z2604,Z300,Z300⟩,⟨(R u82 (R u65 Z866 65) 82),Z3716,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1432,Z3965,Z1432,Z1432⟩,⟨(R (R (R u103 Z2010 103) u111 111) u119 119),(R Z4092 u115 115),(R (R (R u103 Z2010 103) u111 111) u119 119),(R (R (R u103 Z2010 103) u111 111) u119 119)⟩⟩,⟨⟨(R u91 Z555 91),Z2804,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1023,Z3861,Z1023,Z1023⟩,⟨Z1535,Z3992,Z1535,Z1535⟩,⟨(R u98 Z2148 98),(R Z4127 u115 115),(R u98 Z2148 98),(R u98 Z2148 98)⟩⟩,⟨⟨(R (R Z749 u31 31) u47 47),(R (R Z3015 u121 121) u124 124),(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,⟨(R (R Z1177 u95 95) u119 119),Z3914,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z4028 u115 115),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u61 Z2286 61),(R Z4154 u115 115),(R u61 Z2286 61),(R u61 Z2286 61)⟩⟩,⟨⟨Z806,(R (R Z3225 u125 125) u128 128),Z806,Z806⟩,⟨Z1231,(R Z3934 u115 115),Z1231,Z1231⟩,⟨(R u98 Z1837 98),(R Z4063 u124 124),(R u98 Z1837 98),(R u98 Z1837 98)⟩,Z2365⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z2458 u47 47) u64 64),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z816,Z3339,Z816,Z816⟩,⟨(R u82 Z1332 82),Z3939,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u98 Z1932 98),(R Z4070 u32 32),(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z2747 u119 119) u125 125),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u82 Z910 82),Z3762,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1490,Z3972,Z1490,Z1490⟩,⟨(R u103 Z2041 103),(R Z4114 u107 107),(R u103 Z2041 103),(R u103 Z2041 103)⟩⟩,⟨⟨Z621,(R (R Z2884 u55 55) u64 64),Z621,Z621⟩,⟨(R Z1074 u69 69),Z3896,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1644,(R Z4006 u115 115),Z1644,Z1644⟩,⟨(R u98 Z2160 98),Z4132,(R u98 Z2160 98),(R u98 Z2160 98)⟩⟩,⟨⟨(R (R Z776 u95 95) u111 111),(R u63 (R u61 Z3126 61) 63),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨Z1192,Z3920,Z1192,Z1192⟩,⟨(R u98 Z1736 98),Z4033,(R u98 Z1736 98),(R u98 Z1736 98)⟩,⟨(R (R Z2325 u111 111) u125 125),(R Z4162 u121 121),(R (R Z2325 u111 111) u125 125),(R (R Z2325 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z2485 u111 111) u128 128),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z822,Z3467,Z822,Z822⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z3946 u32 32),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R u98 Z1943 98),(R (R Z4076 u32 32) u121 121),(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩,⟨⟨Z387,Z2781,Z387,Z387⟩,⟨Z936,Z3829,Z936,Z936⟩,⟨(R (R Z1497 u95 95) u125 125),Z3977,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u103 Z2047 103),(R Z4119 u107 107),(R u103 Z2047 103),(R u103 Z2047 103)⟩⟩,⟨⟨Z654,(R (R Z2909 u119 119) u128 128),Z654,Z654⟩,⟨(R u82 Z1113 82),Z3902,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R (R Z1655 u95 95) u128 128),Z4016,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,⟨(R (R Z2196 u47 47) u59 59),Z4137,(R (R Z2196 u47 47) u59 59),(R (R Z2196 u47 47) u59 59)⟩⟩,⟨⟨Z781,(R u63 (R u61 Z3136 61) 63),Z781,Z781⟩,⟨Z1216,(R Z3925 u32 32),Z1216,Z1216⟩,⟨Z1746,Z4055,Z1746,Z1746⟩,⟨Z2333,(R Z4167 u124 124),Z2333,Z2333⟩⟩⟩,⟨⟨⟨Z184,(R u98 (R u82 Z2583 82) 98),Z184,Z184⟩,⟨(R u82 (R u65 Z859 65) 82),Z3543,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u91 Z1425 91),(R Z3958 u121 121),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R (R u103 Z2005 103) u111 111) u119 119),Z4084,(R (R (R u103 Z2005 103) u111 111) u119 119),(R (R (R u103 Z2005 103) u111 111) u119 119)⟩⟩,⟨⟨(R u1 Z424 1),Z2794,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z960 91),Z3854,(R u91 Z960 91),(R u91 Z960 91)⟩,⟨Z1529,Z3982,Z1529,Z1529⟩,⟨Z2076,(R Z4123 u107 107),Z2076,Z2076⟩⟩,⟨⟨Z701,Z2966,Z701,Z701⟩,⟨(R (R Z1153 u31 31) u55 55),Z3908,(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z4024,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩,⟨Z2233,(R Z4148 u121 121),Z2233,Z2233⟩⟩,⟨⟨Z790,(R u63 (R u61 Z3140 61) 63),Z790,Z790⟩,⟨Z1225,Z3930,Z1225,Z1225⟩,⟨(R u98 Z1826 98),Z4060,(R u98 Z1826 98),(R u98 Z1826 98)⟩,Z2358⟩⟩,⟨⟨⟨Z308,Z2652,Z308,Z308⟩,⟨(R u82 Z901 82),Z3719,(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z1437,(R Z3966 u32 32),Z1437,Z1437⟩,⟨Z2011,Z4096,Z2011,Z2011⟩⟩,⟨⟨(R (R Z560 u73 73) u107 107),Z2805,(R (R Z560 u73 73) u107 107),(R (R Z560 u73 73) u107 107)⟩,⟨Z1058,Z3863,Z1058,Z1058⟩,⟨Z1536,(R Z3996 u107 107),Z1536,Z1536⟩,⟨(R u98 Z2151 98),Z4128,(R u98 Z2151 98),(R u98 Z2151 98)⟩⟩,⟨⟨Z751,(R (R Z3092 u59 59) u64 64),Z751,Z751⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z3915 u121 121),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z4029,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u61 Z2295 61),(R (R Z4155 u115 115) u121 121),(R u61 Z2295 61),(R u61 Z2295 61)⟩⟩,⟨⟨Z809,(R (R Z3226 u125 125) u128 128),Z809,Z809⟩,⟨(R u91 Z1262 91),Z3935,(R u91 Z1262 91),(R u91 Z1262 91)⟩,⟨(R u103 Z1880 103),Z4064,(R u103 Z1880 103),(R u103 Z1880 103)⟩,Z2377⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1428681 ok1428681)
