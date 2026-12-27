import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 16644178040) (lf 155659) (lf 155659)) (lf 123705863954589) (lf 120410416455883) (lf 59930565173323)) (node (node (lf 43432789794823) (lf 15033172003) (lf 43432789794823) (lf 43432789794823)) (lf 15906218155) (lf 941365585509941392) (lf 991319)) (node (node (lf 954862087519248530) (lf 15704342595) (lf 954862087519248530) (lf 954862087519248530)) (lf 3825655861) (lf 53332287348761) (lf 3391773)) (node (lf 50031738740763) (lf 680003) (lf 123709890863261) (lf 3539291))) (node (node (node (lf 9597689991) (lf 136349643374616) (lf 9597689991) (lf 9597689991)) (lf 1859747) (lf 6241755211) (lf 8389501035)) (node (node (lf 6420178585566483398790) (lf 14362722390) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 92487031301390908245950482) (lf 133605361344659) (lf 13872496542763149099064)) (node (node (lf 118208171548823) (lf 138552290541646) (lf 118208171548823) (lf 118208171548823)) (lf 1116994424628641944) (lf 136903762043033) (lf 3244331)) (node (lf 6862900449933387776138) (lf 1876181) (lf 1585320401323032608) (lf 3457387))) (node (node (node (lf 110512261243017) (lf 136349911810076) (lf 110512261243017) (lf 110512261243017)) (lf 127004935774343) (lf 15906480269) (lf 7852679219)) (node (node (lf 1543675923) (lf 123157516910646) (lf 1543675923) (lf 1543675923)) (lf 7852204085) (lf 14564368595) (lf 139104664395965)) (node (node (lf 31337759285257) (lf 136354072559706) (lf 31337759285257) (lf 31337759285257)) (lf 1548349) (lf 1558296054712647706) (lf 3440961)) (node (lf 6936696433977169445004) (lf 127008023044231) (lf 860261) (lf 3211639))) (node (node (node (lf 11476885643) (lf 133051511095326) (lf 11476885643) (lf 11476885643)) (lf 1342104577679573002) (lf 53331750412365) (lf 68727597867093)) (node (node (lf 14161207443) (lf 126456320278586) (lf 14161207443) (lf 14161207443)) (lf 3825655847) (lf 5839052823) (lf 3547567)) (node (node (lf 6789122479188201341064) (lf 16913309820) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 139100905971869) (lf 68725718605853) (lf 3359055)) (node (lf 10805829775) (lf 15638012103) (lf 127558852821158) (lf 10470162460)))) (node (node (node (node (lf 1335431) (lf 11678187544) (lf 1335431) (lf 1335431)) (lf 88521223381137) (lf 120410282221707) (lf 1630362445917274154)) (node (node (lf 113809185431691) (lf 15704342563) (lf 113809185431691) (lf 113809185431691)) (lf 1062952877763674252) (lf 63228026200147) (lf 942135)) (node (node (lf 30238650343447) (lf 16644595832) (lf 30238650343447) (lf 30238650343447)) (lf 8120639513) (lf 66526963769417) (lf 3408159)) (node (lf 87421711769739) (lf 1728707) (lf 9298167940976811344076) (lf 3473761))) (node (node (node (lf 11208351879) (lf 11678220316) (lf 11208351879) (lf 11208351879)) (lf 1417379) (lf 5436448781) (lf 139104127639757)) (node (node (lf 79724190736521) (lf 1876142) (lf 79724190736521) (lf 79724190736521)) (lf 133602810945683) (lf 8929206032956583854226) (lf 136905574121688)) (node (node (lf 100615985488019) (lf 15369683030) (lf 100615985488019) (lf 100615985488019)) (lf 1414163272303001642) (lf 136904298930377) (lf 3473717)) (node (lf 1286173) (lf 56630151028807) (lf 1013430876934635680) (lf 3285391))) (node (node (node (lf 1138699) (lf 100066161770526) (lf 1138699) (lf 1138699)) (lf 6715398561535624495238) (lf 1504246261309063238) (lf 134706483716307)) (node (node (lf 3422740499) (lf 128655075131446) (lf 3422740499) (lf 3422740499)) (lf 12416622771) (lf 14832836821) (lf 139104060407996)) (node (node (lf 84628054252200188107210760) (lf 126458870415456) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 33539064504349) (lf 121510733373595) (lf 3547567)) (node (lf 8117414155484147122316) (lf 1646665) (lf 1908965) (lf 3424633))) (node (node (node (lf 147339658502154) (lf 1425571) (lf 147339658502154) (lf 147339658502154)) (lf 129204361732267) (lf 6510223439) (lf 136905641320661)) (node (node (lf 7748434236364146507923) (lf 138550948364346) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416639155) (lf 119311441649815) (lf 3293453)) (node (node (lf 7969822190145161560200) (lf 138553901154406) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1532087) (lf 123709890978005) (lf 3539279)) (node (lf 1318945) (lf 14027399305) (lf 1908841) (lf 12214992950)))) (node (node (node (node (lf 1597579) (lf 113259898847256) (lf 1597579) (lf 1597579)) (lf 725166411895472272) (lf 129206509461643) (lf 129207851638955)) (node (node (lf 96217938927759) (lf 16644333688) (lf 96217938927759) (lf 96217938927759)) (lf 11745419407) (lf 120410953392339) (lf 13798705061769037660214)) (node (node (lf 47830836371475) (lf 119860592590926) (lf 47830836371475) (lf 47830836371475)) (lf 101717107875993) (lf 123709622509781) (lf 3522847)) (node (lf 102814874558603) (lf 1646787) (lf 9298154428528259072156) (lf 3162467))) (node (node (node (lf 13356032135) (lf 13087506460) (lf 13356032135) (lf 13356032135)) (lf 1876137) (lf 14832738507) (lf 1067481769849749676)) (node (node (lf 114908697043081) (lf 16644423800) (lf 114908697043081) (lf 114908697043081)) (lf 6863008549520194945170) (lf 6241820755) (lf 136904768684216)) (node (node (lf 118208171532423) (lf 136353804124246) (lf 118208171532423) (lf 118208171532423)) (lf 12685107379) (lf 9150593986187843240136) (lf 3391803)) (node (lf 85837127663781805736280076) (lf 127007486189767) (lf 1013430876934635680) (lf 3457393))) (node (node (node (lf 5033287691) (lf 113260301500446) (lf 5033287691) (lf 5033287691)) (lf 12416524455) (lf 114912858300615) (lf 134156727894226)) (node (node (lf 5570453523) (lf 12482797626) (lf 5570453523) (lf 5570453523)) (lf 12685090997) (lf 16443416725) (lf 3195139)) (node (node (lf 101715631349911) (lf 138553498501216) (lf 101715631349911) (lf 101715631349911)) (lf 8389107765) (lf 120960977617050) (lf 3293509)) (node (lf 17044242358287) (lf 4899528713) (lf 7047274595) (lf 3375485))) (node (node (node (lf 95118293082253) (lf 12483584058) (lf 95118293082253) (lf 95118293082253)) (lf 102816082649227) (lf 123709085573325) (lf 134706483601589)) (node (node (lf 46731190542357) (lf 14362894422) (lf 46731190542357) (lf 46731190542357)) (lf 12416639127) (lf 118761685926038) (lf 3277077)) (node (node (lf 32437673631771) (lf 138554706460786) (lf 32437673631771) (lf 32437673631771)) (lf 1499295) (lf 139103053766869) (lf 3342675)) (node (lf 2214846489) (lf 8560262142083443769480) (lf 13282196222757368004680) (lf 13825605710)))) (node (node (node (node (lf 1006706695) (lf 15369175064) (lf 1006706695) (lf 1006706695)) (lf 811043) (lf 8634004080183119200394) (lf 129758144315562)) (node (node (lf 113811198697611) (lf 12483674170) (lf 113811198697611) (lf 113811198697611)) (lf 63225878454323) (lf 133604958691475) (lf 8121131065)) (node (node (lf 87421443301523) (lf 126457662455886) (lf 87421443301523) (lf 87421443301523)) (lf 136901614182553) (lf 136904298930391) (lf 3260709)) (node (lf 120407194820747) (lf 1745097) (lf 53332555800609) (lf 3211625))) (node (node (node (lf 110510650499207) (lf 123155772080156) (lf 110510650499207) (lf 110510650499207)) (lf 1026919682631073954) (lf 15906513101) (lf 202317388120144)) (node (node (lf 936836693155233932) (lf 13087719478) (lf 936836693155233932) (lf 936836693155233932)) (lf 3825639475) (lf 5973385237) (lf 1711436585662906428)) (node (node (lf 7896026205551422750854) (lf 15369715802) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12550824107) (lf 1794139) (lf 3326269)) (node (lf 103914386186381) (lf 127007083520135) (lf 8634112179769926238370) (lf 3539315))) (node (node (node (lf 13624254603) (lf 10604027934) (lf 13624254603) (lf 13624254603)) (lf 15637749897) (lf 114363102478478) (lf 133605831098546)) (node (node (lf 12013707411) (lf 119859250413626) (lf 12013707411) (lf 12013707411)) (lf 16443220149) (lf 5973401671) (lf 3326211)) (node (node (lf 119309428007061) (lf 16241279077) (lf 119309428007061) (lf 119309428007061)) (lf 139100906021045) (lf 53332555817045) (lf 3342663)) (node (lf 1288046537603203086) (lf 5973286921) (lf 128108608643239) (lf 3506557))) (node (node (node (lf 918828892453707914) (lf 14362001443) (lf 918828892453707914) (lf 918828892453707914)) (lf 6862972516324592599178) (lf 123709085573265) (lf 9298262528114529304756)) (node (node (lf 99516339626131) (lf 15033983072) (lf 99516339626131) (lf 99516339626131)) (lf 100617327796375) (lf 1777753) (lf 3424537)) (node (lf 32437673615379) (lf 175925887434784) (lf 139103053766813) (lf 3359067)) (node (lf 53328528777241) (lf 50033081278475) (lf 136904835670185) (lf 1876112))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16912613500) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 88521357598865) (lf 129206509478091) (lf 59930564976683)) (node (node (lf 1216014781350232070) (lf 15033720928) (lf 1216014781350232070) (lf 1216014781350232070)) (lf 12684992653) (lf 1008921229187940496) (lf 991287)) (node (node (lf 1237015) (lf 16241279043) (lf 1237015) (lf 1237015)) (lf 3825655833) (lf 66526426882073) (lf 3490077)) (node (lf 50031738707987) (lf 811075) (lf 139103322218653) (lf 3318163))) (node (node (node (lf 10134560903) (lf 138548666662936) (lf 10134560903) (lf 10134560903)) (lf 434211) (lf 7315497035) (lf 7315742797)) (node (node (lf 7600842271574581174410) (lf 14631157850) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 133602945179827) (lf 8929206034056162730178) (lf 136905641238745)) (node (node (lf 100615582834823) (lf 119861129461846) (lf 100615582834823) (lf 100615582834823)) (lf 1531963) (lf 136904298930389) (lf 3309867)) (node (lf 8043618172539944263826) (lf 1026937276964864194) (lf 1585320401054597152) (lf 3506539))) (node (node (node (lf 756688309946753158) (lf 138548935098396) (lf 756688309946753158) (lf 756688309946753158)) (lf 127005875364007) (lf 8707854109071898132620) (lf 7718330451)) (node (node (lf 1812111379) (lf 12214640694) (lf 1812111379) (lf 1812111379)) (lf 4094074901) (lf 14832804051) (lf 139104597410012)) (node (node (lf 84626873552489231146975240) (lf 138553095848026) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 4094124085) (lf 1558296054712582170) (lf 3473729)) (node (lf 8117288054694580748428) (lf 7896134315035445444742) (lf 893029) (lf 3252619))) (node (node (node (lf 13624369291) (lf 136350046027806) (lf 13624369291) (lf 13624369291)) (lf 1342130965958639626) (lf 5436465229) (lf 68727597867061)) (node (node (lf 12013756563) (lf 128655343566906) (lf 12013756563) (lf 12013756563)) (lf 3825655831) (lf 12617969311018801217558) (lf 3383707)) (node (node (lf 7969714099905612644488) (lf 128658296356966) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139100905906333) (lf 68725987057749) (lf 3408207)) (node (lf 10671579287) (lf 13490512009) (lf 1044962122311188646) (lf 10604380190)))) (node (node (node (node (lf 1597575) (lf 100065759117336) (lf 1597575) (lf 1597575)) (lf 123705863938201) (lf 129206375243915) (lf 1630361895557480490)) (node (node (lf 87420906365063) (lf 16241279011) (lf 87420906365063) (lf 87420906365063)) (lf 11745452199) (lf 63228026216531) (lf 843863)) (node (node (lf 47830836387863) (lf 16912449603) (lf 47830836387863) (lf 47830836387863)) (lf 11511308765289750364184) (lf 53332287234073) (lf 3440927)) (node (lf 120407194837147) (lf 1859779) (lf 8265136760400524181660) (lf 3490145))) (node (node (node (lf 13355835527) (lf 100066027552796) (lf 13355835527) (lf 13355835527)) (lf 1482915) (lf 7315628109) (lf 139104127639725)) (node (node (lf 114908697059469) (lf 15436464230) (lf 114908697059469) (lf 114908697059469)) (lf 133603213631667) (lf 8929206034056095482002) (lf 136905574121656)) (node (node (lf 118208171532435) (lf 126458199326806) (lf 118208171532435) (lf 118208171532435)) (lf 1414163272303001626) (lf 123709622395033) (lf 3359031)) (node (lf 51131384569877) (lf 47834057990151) (lf 123709823844512) (lf 3375473))) (node (node (node (lf 1006739467) (lf 102265185058846) (lf 1006739467) (lf 1006739467)) (lf 8486285992611741450374) (lf 1504246261309063182) (lf 134706483716275)) (node (node (lf 5570224147) (lf 133053121708086) (lf 5570224147) (lf 5570224147)) (lf 12685058227) (lf 16443449557) (lf 1139544861982818492)) (node (node (lf 88520954929301) (lf 128657893703776) (lf 88520954929301) (lf 88520954929301)) (lf 68723570860085) (lf 120410684874907) (lf 3178821)) (node (lf 8117414157133615890572) (lf 5436416071) (lf 1941733) (lf 3449251))) (node (node (node (lf 86321394720907) (lf 12214255651) (lf 86321394720907) (lf 86321394720907)) (lf 102815948431499) (lf 6510223437) (lf 136905641320629)) (node (node (lf 15944596496403) (lf 13825065027) (lf 15944596496403) (lf 15944596496403)) (lf 101717107957927) (lf 118211661586583) (lf 3162383)) (node (node (lf 1269787) (lf 136355146301546) (lf 1269787) (lf 1269787)) (lf 1532079) (lf 123709890977997) (lf 3293521)) (node (lf 18144022470681) (lf 15638143177) (lf 8121032807) (lf 12483428410)))) (node (node (node (node (lf 1335443) (lf 117657945423896) (lf 1335443) (lf 1335443)) (lf 1008894837821505688) (lf 129207314768011) (lf 129758144512202)) (node (node (lf 113810124972175) (lf 16912449571) (lf 113810124972175) (lf 113810124972175)) (lf 96218677297294) (lf 133605092925651) (lf 2039929)) (node (node (lf 30238650327047) (lf 123159127523406) (lf 30238650327047) (lf 30238650327047)) (lf 136901614297257) (lf 136903762043093) (lf 3178789)) (node (lf 120407060603019) (lf 1679555) (lf 9298167940976408625308) (lf 3195235))) (node (node (node (lf 145140366778374) (lf 113260167282716) (lf 145140366778374) (lf 145140366778374)) (lf 1482925) (lf 15906480331) (lf 1135037413527748780)) (node (node (lf 720655664502898824) (lf 16912859260) (lf 720655664502898824) (lf 720655664502898824)) (lf 8929043885775664726162) (lf 7852433491) (lf 2072701)) (node (node (lf 118209782210711) (lf 138552827412566) (lf 118209782210711) (lf 118209782210711)) (lf 12685107371) (lf 8265118743802991411352) (lf 3473723)) (node (lf 103914654638235) (lf 113812943986823) (lf 1859683) (lf 3482023))) (node (node (node (lf 2885902347) (lf 117658348077086) (lf 2885902347) (lf 2885902347)) (lf 15637749927) (lf 114912858300559) (lf 134156727894194)) (node (node (lf 82814444134824463330082835) (lf 13087752250) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12416622741) (lf 9003002018649834406036) (lf 3227907)) (node (node (lf 101715094462601) (lf 15435874405) (lf 101715094462601) (lf 101715094462601)) (lf 8389107741) (lf 120960977551514) (lf 3342661)) (node (lf 1288047087694594070) (lf 5973352521) (lf 7047274567) (lf 3391869))) (node (node (node (lf 112710479126669) (lf 1597603) (lf 112710479126669) (lf 112710479126669)) (lf 129205167055019) (lf 114912858316945) (lf 139104933028053)) (node (node (lf 10182981059645553156114) (lf 14630469699) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 101717107859607) (lf 972895731106496662) (lf 3211543)) (node (node (lf 50029859676187) (lf 138555109113976) (lf 50029859676187) (lf 50029859676187)) (lf 1433759) (lf 121510733455517) (lf 3359063)) (node (lf 53328528793625) (lf 1663051) (lf 136904835915977) (lf 14362476630)))) (node (node (node (node (lf 1543626759) (lf 126454038577176) (lf 1543626759) (lf 1543626759)) (lf 1368227) (lf 8634058123378647646346) (lf 1062978719843958954)) (node (node (lf 113810124955783) (lf 1425475) (lf 113810124955783) (lf 113810124955783)) (lf 32439284424723) (lf 133605361377491) (lf 8121032793)) (node (node (lf 118207768879251) (lf 128656685744206) (lf 118207768879251) (lf 118207768879251)) (lf 833265998702641304) (lf 123709622509721) (lf 3309861)) (node (lf 120409073901723) (lf 1876169) (lf 53332287299617) (lf 3342697))) (node (node (node (lf 110511187370119) (lf 15369207836) (lf 110511187370119) (lf 110511187370119)) (lf 1368103) (lf 14027432077) (lf 1990771)) (node (node (lf 936836693155233928) (lf 113261912113206) (lf 936836693155233928) (lf 936836693155233928)) (lf 3557187605) (lf 7852499029) (lf 1711436585126035516)) (node (node (lf 1253401) (lf 126458467762266) (lf 1253401) (lf 1253401)) (lf 12550758555) (lf 51133398278171) (lf 3350935)) (node (lf 121508719763613) (lf 127008023109831) (lf 8929260084949279064226) (lf 3277173))) (node (node (node (lf 10403045515) (lf 15369224222) (lf 10403045515) (lf 10403045515)) (lf 1044936279962468488) (lf 114363102445710) (lf 2007157)) (node (node (lf 14161191059) (lf 123157785346106) (lf 14161191059) (lf 14161191059)) (lf 16443154581) (lf 5973401623) (lf 3350935)) (node (node (lf 101715631349897) (lf 16242221170) (lf 101715631349897) (lf 101715631349897)) (lf 103916399599773) (lf 53332555817037) (lf 3375433)) (node (lf 88521357615255) (lf 99135754527527676485877768) (lf 128108608413863) (lf 3539325))) (node (node (node (lf 918828892453732493) (lf 14362632278) (lf 918828892453732493) (lf 918828892453732493)) (lf 8633913990596238000266) (lf 123709085556881) (lf 9298276040562678857908)) (node (node (lf 99516339658901) (lf 1876163) (lf 99516339658901) (lf 99516339658901)) (lf 12282290327) (lf 53332287348821) (lf 3490073)) (node (lf 50029859659795) (lf 1597507) (lf 139103322218709) (lf 3391835)) (node (lf 6509830173) (lf 58829174300683) (lf 1049465172316979368) (lf 15436218470))))) (node (node (node (node (node (lf 1138823) (lf 85772107743256) (lf 1138823) (lf 1138823)) (lf 123705863954585) (lf 113813212455051) (lf 1630362445917470794)) (node (node (lf 87420906365067) (lf 15435874339) (lf 87420906365067) (lf 87420906365067)) (lf 15906349229) (lf 1728595) (lf 942183)) (node (node (lf 17044108140563) (lf 16241942642) (lf 17044108140563) (lf 17044108140563)) (lf 8120639543) (lf 66526963769429) (lf 3522845)) (node (lf 50031738707979) (lf 1630403) (lf 139103053717661) (lf 3375457))) (node (node (node (lf 13355786375) (lf 86871887822876) (lf 13355786375) (lf 13355786375)) (lf 160535408967714) (lf 6241787981) (lf 8389501005)) (node (node (lf 7600842271574581174406) (lf 15033811040) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 102816485367955) (lf 8043744303020015894674) (lf 136905641238713)) (node (node (lf 118207768879239) (lf 123159664394326) (lf 118207768879239) (lf 118207768879239)) (lf 33539064487963) (lf 123709622493337) (lf 3326251)) (node (lf 8043618172539944263818) (lf 1630279) (lf 123709890961569) (lf 3539307))) (node (node (node (lf 900812294115631238) (lf 10940039198) (lf 900812294115631238) (lf 900812294115631238)) (lf 127005338427527) (lf 1695823) (lf 7718199347)) (node (node (lf 3422724115) (lf 15369420854) (lf 3422724115) (lf 3422724115)) (lf 7852236853) (lf 16443416787) (lf 139104597409980)) (node (node (lf 84628054144109948558278664) (lf 15033213024) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 4094124061) (lf 1558295504352788506) (lf 3506497)) (node (lf 8117414157133615939732) (lf 8486430125394151096454) (lf 958565) (lf 3277175))) (node (node (node (lf 13624500363) (lf 138549069316126) (lf 13624500363) (lf 13624500363)) (lf 102816082665643) (lf 53331750412361) (lf 112434528969722038816768052)) (node (node (lf 14161240211) (lf 133053390143546) (lf 14161240211) (lf 14161240211)) (lf 3691405335) (lf 119311441748167) (lf 3424519)) (node (node (lf 7969822190145161576596) (lf 133056342933606) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 851282596235411612) (lf 68725987057741) (lf 3457359)) (node (lf 10671546511) (lf 14564335817) (lf 127558852591782) (lf 1335440)))) (node (node (node (node (lf 1204363) (lf 102264782405656) (lf 1204363) (lf 1204363)) (lf 123705863938193) (lf 129207314800843) (lf 130307900334283)) (node (node (lf 96216999387271) (lf 16241680498) (lf 96216999387271) (lf 96216999387271)) (lf 96218744414351) (lf 63228026183699) (lf 843831)) (node (node (lf 47832447000599) (lf 16913031292) (lf 47832447000599) (lf 47832447000599)) (lf 101717107974297) (lf 66526963769369) (lf 3473695)) (node (lf 102814874558611) (lf 696393) (lf 9298167940976811344028) (lf 3514795))) (node (node (node (lf 11208417415) (lf 102265050841116) (lf 11208417415) (lf 11208417415)) (lf 1417385) (lf 6241755149) (lf 130307900154029)) (node (node (lf 88520417992841) (lf 15704899690) (lf 88520417992841) (lf 88520417992841)) (lf 133602945163411) (lf 1744981) (lf 136905573990584)) (node (node (lf 118209782145171) (lf 128657222615126) (lf 118209782145171) (lf 118209782145171)) (lf 1414163272302936090) (lf 136904298930329) (lf 3211577)) (node (lf 85835946946058649289785356) (lf 98531217821732469624815622) (lf 123709823778976) (lf 3408241))) (node (node (node (lf 1812062219) (lf 10603749406) (lf 1812062219) (lf 1812062219)) (lf 8486322021408760414342) (lf 1504246261309030414) (lf 134706483585203)) (node (node (lf 3422773267) (lf 136351656640566) (lf 3422773267) (lf 3422773267)) (lf 12148170901) (lf 16443482325) (lf 3162371)) (node (node (lf 84122774184073) (lf 133055940280416) (lf 84122774184073) (lf 84122774184073)) (lf 68723570860061) (lf 120960977617098) (lf 3195205)) (node (lf 1302559) (lf 5973286983) (lf 2007269) (lf 3187075))) (node (node (node (lf 95118293049483) (lf 12215148598) (lf 95118293049483) (lf 95118293049483)) (lf 129205167038635) (lf 6510223433) (lf 139104664576213)) (node (node (lf 29138736029715) (lf 13826023502) (lf 29138736029715) (lf 29138736029715)) (lf 101717107957911) (lf 118761685926086) (lf 3244303)) (node (node (lf 17044376608787) (lf 138554169589866) (lf 17044376608787) (lf 17044376608787)) (lf 1532063) (lf 139103322218715) (lf 3162451)) (node (lf 2214846493) (lf 14564270217) (lf 7047274569) (lf 1179715)))) (node (node (node (node (lf 1597587) (lf 119856968712216) (lf 1597587) (lf 1597587)) (lf 352291) (lf 8634058124478226456770) (lf 129758144512170)) (node (node (lf 113811198713999) (lf 16912769148) (lf 113811198713999) (lf 113811198713999)) (lf 1466419) (lf 118211795902611) (lf 8121131113)) (node (node (lf 47832447049751) (lf 13825253454) (lf 47832447049751) (lf 47832447049751)) (lf 136901614297241) (lf 119311441764505) (lf 3195173)) (node (lf 120409073885339) (lf 1745091) (lf 1843297) (lf 3309923))) (node (node (node (lf 84122371432583) (lf 117658213859356) (lf 84122371432583) (lf 84122371432583)) (lf 1876141) (lf 13758980237) (lf 7315726417)) (node (node (lf 7674566190327676371080) (lf 102266795671606) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8929061900174174208146) (lf 5704933397) (lf 1711436585663037532)) (node (node (lf 118209782145159) (lf 123159932829786) (lf 118209782145159) (lf 118209782145159)) (lf 103916399648939) (lf 9150562459341049888920) (lf 3506491)) (node (lf 86322065875085) (lf 127008023060679) (lf 106994141352965631956762658) (lf 3506545))) (node (node (node (lf 5033517067) (lf 119857371365406) (lf 5033517067) (lf 5033517067)) (lf 12416524425) (lf 114363102478534) (lf 134156727763122)) (node (node (lf 10134659219) (lf 113262180548666) (lf 10134659219) (lf 10134659219)) (lf 16443187381) (lf 1761367) (lf 3260675)) (node (node (lf 119309428007063) (lf 15436914790) (lf 119309428007063) (lf 119309428007063)) (lf 11658900734477227950108) (lf 120410617757850) (lf 3162439)) (node (lf 1288047087694594062) (lf 5436416009) (lf 6913024071) (lf 3416479))) (node (node (node (lf 112711552868493) (lf 13825064995) (lf 112711552868493) (lf 112711552868493)) (lf 129204361715851) (lf 123709085573321) (lf 139104933028021)) (node (node (lf 86321931657363) (lf 14631329882) (lf 86321931657363) (lf 86321931657363)) (lf 12282388647) (lf 118761685827734) (lf 3277079)) (node (lf 32437539397643) (lf 102266796621982) (lf 139103053766861) (lf 3424599)) (node (lf 6509830175) (lf 50033081294923) (lf 136904835915945) (lf 14630912090)))) (node (node (node (node (lf 4764852231) (lf 128653061865496) (lf 4764852231) (lf 4764852231)) (lf 1400995) (lf 1679437) (lf 129207784521898)) (node (node (lf 113811198697607) (lf 1597614) (lf 113811198697607) (lf 113811198697607)) (lf 63225878470707) (lf 120410953375891) (lf 8120901689)) (node (node (lf 87421443301511) (lf 133054732320846) (lf 87421443301511) (lf 87421443301511)) (lf 1116994424628740264) (lf 136903762043081) (lf 3326245)) (node (lf 120409073868947) (lf 1745101) (lf 1585320401323098192) (lf 3359083))) (node (node (node (lf 92919001391241) (lf 126454307012636) (lf 92919001391241) (lf 92919001391241)) (lf 127005338443943) (lf 15906611405) (lf 7852679267)) (node (node (lf 936836693155217544) (lf 117659958689846) (lf 936836693155217544) (lf 936836693155217544)) (lf 7852171315) (lf 6241820693) (lf 139104664527069)) (node (node (lf 31337759301653) (lf 128657491050586) (lf 31337759301653) (lf 31337759301653)) (lf 102816351084699) (lf 50033349713947) (lf 3375425)) (node (lf 121506572181645) (lf 118211393151111) (lf 8929278099347788546210) (lf 3309941))) (node (node (node (lf 11476787339) (lf 126454441230366) (lf 11476787339) (lf 11476787339)) (lf 1400875) (lf 113813011087502) (lf 68727597867123)) (node (node (lf 10403111059) (lf 12483076154) (lf 10403111059) (lf 10403111059)) (lf 1499191) (lf 5839151175) (lf 3482023)) (node (node (lf 119309428072601) (lf 16643981413) (lf 119309428072601) (lf 119309428072601)) (lf 139100906021037) (lf 68725987057755) (lf 3162443)) (node (lf 10805829787) (lf 14027399367) (lf 127008828350631) (lf 3383707))) (node (node (node (lf 1171471) (lf 14630469667) (lf 1171471) (lf 1171471)) (lf 8633913991695749628042) (lf 123709085524113) (lf 991347)) (node (node (lf 117108525703317) (lf 15435874371) (lf 117108525703317) (lf 117108525703317)) (lf 828762948696850582) (lf 53332287348809) (lf 3522841)) (node (lf 32437673615371) (lf 581699) (lf 123709890928797) (lf 3473755)) (node (lf 6509830169) (lf 58829979607051) (lf 1117020815994978472) (lf 15704653930))))) (node (node (node (node (node (lf 1204359) (lf 86871619387416) (lf 1204359) (lf 1204359)) (lf 123705863954577) (lf 129207314784459) (lf 1630362445917470762)) (node (node (lf 96216999387275) (lf 15436374118) (lf 96216999387275) (lf 96216999387275)) (lf 15906218125) (lf 50033618231379) (lf 942167)) (node (node (lf 17044108140551) (lf 16643981379) (lf 17044108140551) (lf 17044108140551)) (lf 3825639449) (lf 53332287332377) (lf 3359007)) (node (lf 87421711769747) (lf 1663171) (lf 139103053652125) (lf 3408225))) (node (node (node (lf 10134610055) (lf 10940022812) (lf 10134610055) (lf 10134610055)) (lf 1384611) (lf 7315529805) (lf 13429788191944845590604)) (node (node (lf 7600842271574514024582) (lf 1425509) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 133603213615283) (lf 8929188018558074372242) (lf 136905641107641)) (node (node (lf 118209782161559) (lf 14362124374) (lf 118209782161559) (lf 118209782161559)) (lf 33539064422427) (lf 136903762026649) (lf 3162419)) (node (lf 8043618172539877081226) (lf 47834058006599) (lf 123709823844560) (lf 3244397))) (node (node (node (lf 900812294652502150) (lf 11678236702) (lf 900812294652502150) (lf 900812294652502150)) (lf 127005875298439) (lf 44535523139655) (lf 13651113095330339110962)) (node (node (lf 5570207763) (lf 126456051843126) (lf 5570207763) (lf 5570207763)) (lf 93091568025198314593337364) (lf 14295916693) (lf 139104597278908)) (node (node (lf 84628054252200188107210772) (lf 15369764960) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 8389107771) (lf 121510733439179) (lf 3522881)) (node (lf 8117414157133615939724) (lf 8486466154191170060422) (lf 1876195) (lf 3342711))) (node (node (node (lf 7453250302387237781643) (lf 1425443) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 96218878664843) (lf 5436465225) (lf 139104933028083)) (node (node (lf 14161436819) (lf 136351925076026) (lf 14161436819) (lf 14161436819)) (lf 11437233557518980268054) (lf 119311441748119) (lf 3326217)) (node (node (lf 7969822190145161576584) (lf 136354877866086) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1135011022429913260) (lf 68725987057693) (lf 3490127)) (node (lf 720663361889681550) (lf 15638077641) (lf 127008761233574) (lf 1425552)))) (node (node (node (node (lf 1335435) (lf 13087473688) (lf 1335435) (lf 1335435)) (lf 123705863905425) (lf 120410416439435) (lf 130307900137643)) (node (node (lf 113809185431687) (lf 16643981347) (lf 113809185431687) (lf 113809185431687)) (lf 11745452175) (lf 102158438002440724053245970) (lf 712759)) (node (node (lf 30238650327059) (lf 117661569302606) (lf 30238650327059) (lf 30238650327059)) (lf 136901614297269) (lf 103972048106303450790821912) (lf 3490079)) (node (lf 120407060603027) (lf 11953940565911115726914) (lf 9298167940976811278492) (lf 3539297))) (node (node (node (lf 13355901063) (lf 10469531676) (lf 13355901063) (lf 13355901063)) (lf 1482921) (lf 14027432139) (lf 139104127393965)) (node (node (lf 114908697059465) (lf 16241770610) (lf 114908697059465) (lf 114908697059465)) (lf 133603213598867) (lf 5973385299) (lf 1121530463204868280)) (node (node (lf 100615985488007) (lf 133055269191766) (lf 100615985488007) (lf 100615985488007)) (lf 1414162721943142426) (lf 136903761928345) (lf 3359035)) (node (lf 85837127663781805736280084) (lf 118211393167559) (lf 123709555343520) (lf 3441009))) (node (node (node (lf 2885804043) (lf 13087522846) (lf 2885804043) (lf 2885804043)) (lf 8486322024707295297670) (lf 1504245711217672206) (lf 133605898215603)) (node (node (lf 5570256915) (lf 138550679928886) (lf 5570256915) (lf 5570256915)) (lf 16443154611) (lf 14832803989) (lf 3187075)) (node (node (lf 101715094462613) (lf 136354475212896) (lf 101715094462613) (lf 101715094462613)) (lf 4094074909) (lf 990912328639266970) (lf 3227973)) (node (lf 18144022454287) (lf 7047028807) (lf 1892455) (lf 3219847))) (node (node (node (lf 112710479093899) (lf 12482723875) (lf 112710479093899) (lf 112710479093899)) (lf 129204227498123) (lf 12396644407632502292552) (lf 139104664576181)) (node (node (lf 29139004497941) (lf 14362001475) (lf 29139004497941) (lf 29139004497941)) (lf 12416639143) (lf 972895731106496662) (lf 3424531)) (node (node (lf 17044376608779) (lf 136355683172466) (lf 17044376608779) (lf 17044376608779)) (lf 1499311) (lf 123709890977949) (lf 3293523)) (node (lf 53328528793629) (lf 15638012041) (lf 8121032777) (lf 1597584)))) (node (node (node (node (lf 873787397950750854) (lf 123155503644696) (lf 873787397950750854) (lf 873787397950750854)) (lf 417827) (lf 8043708269824413548682) (lf 1062978719843958954)) (node (node (lf 113810124955787) (lf 12215238710) (lf 113810124955787) (lf 113810124955787)) (lf 32439284441139) (lf 133605361361107) (lf 8121131097)) (node (node (lf 84023517546404981246148614) (lf 15369617486) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 136901614280857) (lf 123709622509769) (lf 3227941)) (node (lf 120407194820755) (lf 1679561) (lf 53332555800657) (lf 3342691))) (node (node (node (lf 92918464454791) (lf 119857237147676) (lf 92918464454791) (lf 92918464454791)) (lf 1876149) (lf 14832771277) (lf 893009)) (node (node (lf 936828446616682632) (lf 12214362166) (lf 936828446616682632) (lf 936828446616682632)) (lf 1482805) (lf 7852466261) (lf 1711436585663037500)) (node (node (lf 6715326495144419672198) (lf 14630559834) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103916399648923) (lf 9150593986187708924056) (lf 3522875)) (node (lf 103914386186389) (lf 118210990497927) (lf 133606435250403) (lf 3539313))) (node (node (node (lf 11476770955) (lf 123155906297886) (lf 11476770955) (lf 11476770955)) (lf 15637881001) (lf 936862535504150670) (lf 1099011914909499570)) (node (node (lf 10403094675) (lf 117660227125306) (lf 10403094675) (lf 10403094675)) (lf 12685058197) (lf 5973401683) (lf 3293443)) (node (node (lf 119307280490633) (lf 15705350250) (lf 119307280490633) (lf 119307280490633)) (lf 103916399665309) (lf 1810525) (lf 3211591)) (node (lf 1288047087694561294) (lf 7047159881) (lf 128108608643271) (lf 3473789))) (node (node (node (lf 112711552966797) (lf 13825761358) (lf 112711552966797) (lf 112711552966797)) (lf 129205167022219) (lf 114912858284177) (lf 9150688575524852891828)) (node (node (lf 117108257235091) (lf 15033172035) (lf 117108257235091) (lf 117108257235091)) (lf 12282388631) (lf 118211594469526) (lf 3375385)) (node (lf 50031738724379) (lf 499745) (lf 121510733389981) (lf 3211609)) (node (lf 2214830105) (lf 58829979639883) (lf 128108608430249) (lf 15033565280)))) (node (node (node (node (lf 79187223900077411688054791) (lf 133051108442136) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1466531) (lf 5436448843) (lf 1941613)) (node (node (lf 113811198828687) (lf 13825851470) (lf 113811198828687) (lf 113811198828687)) (lf 63225878437907) (lf 133605092909203) (lf 66528306077785)) (node (node (lf 100615985504407) (lf 136353267253326) (lf 100615985504407) (lf 100615985504407)) (lf 1116994424628740248) (lf 119311441666201) (lf 3162411)) (node (lf 120409073868939) (lf 1876173) (lf 1585320401323098144) (lf 3391851))) (node (node (node (lf 110511187435657) (lf 133051376877596) (lf 110511187435657) (lf 110511187435657)) (lf 127005875314855) (lf 14832738445) (lf 7852679251)) (node (node (lf 1204243) (lf 119858981978166) (lf 1204243) (lf 1204243)) (lf 4094107701) (lf 7852433429) (lf 139104664527037)) (node (node (lf 48932092846103) (lf 133055537627226) (lf 48932092846103) (lf 48932092846103)) (lf 846779546229620890) (lf 1558296054712647754) (lf 3408193)) (node (lf 121508719730837) (lf 127007486173319) (lf 827491) (lf 3342709))) (node (node (node (lf 13624270987) (lf 128653464518686) (lf 13624270987) (lf 13624270987)) (lf 58827831861259) (lf 1712209) (lf 68727329415221)) (node (node (lf 12013723795) (lf 15369453626) (lf 12013723795) (lf 12013723795)) (lf 3825655859) (lf 5839151127) (lf 3514795)) (node (node (lf 119309428007049) (lf 16644874360) (lf 119309428007049) (lf 119309428007049)) (lf 139100906021021) (lf 53332555816989) (lf 3342667)) (node (lf 10805829783) (lf 14564270279) (lf 127558852821190) (lf 10201727000))) (node (node (node (lf 43432789794827) (lf 14631067738) (lf 43432789794827) (lf 43432789794827)) (lf 12684992683) (lf 1008921229322191048) (lf 991335)) (node (node (lf 954862087250813074) (lf 15436636262) (lf 954862087250813074) (lf 954862087250813074)) (lf 1515577) (lf 66526963769431) (lf 3375389)) (node (lf 50029859659787) (lf 614467) (lf 139103322218701) (lf 3490139)) (node (lf 88521357631633) (lf 99739700883462732043010058) (lf 1925227) (lf 16241524850))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11224bac49b09d9 0x253c48f897788d2 0x25ee1f283a292f3 0x25f622e83dd08b1) (w 0x1c1a4bfc68d1199 0x260e39e89818fba 0x11cc3f3498583a6 0x26263ee873c930f)) (q (w 0x11624c5c18103a5 0x263e04a898d88e6 0x26464a4867f129d 0x1f223a3c6e10e8d) (w 0x60446d47c98f96 0x26562db85de9327 0x168a4cbc51f0745 0x26043c2499983ea))) (q (q (w 0x25fa4cec1d71337 0x1a0c463497f8cfe 0x1cba4bfc97f12ce 0x26863c2899f8fba) (w 0x22ac4d1c67f1161 0x269e33f88aa934b 0x5a4d4c67f1291 0x10342a649ab855a)) (q (w 0x26be12985fc935b 0x15324d8c6831191 0x9c22d49b38936 0x26de217897a936b) (w 0x19fc4b149b988b6 0x26f63ee87aa9377 0x26fe23984770745 0x1e9a388c6e10e21)))) (q (q (q (w 0xe3c313874f0f86 0x1d3e34088b08c4f 0x1e9e42382731095 0x2706470867f11cd) (w 0x13d24e1c681129d 0x6040ea49c5824a 0x22824e4c1f5138f 0x23324e5c8b10d02)) (q (w 0x22f24e6c6810d1e 0x273e4e689310d06 0x1fda4dcc9b908b9 0xabc00b49d183ea) (w 0x16dc49d49d3843e 0x275633e867f127e 0xa8438987cd0e4d 0xb5433d42a1844a))) (q (q (w 0xf741f284f48e4f 0x7cc08481d693af 0x276e16482b093b3 0x277613f82810d89) (w 0xca44efc99f0e79 0x27860fa834706f2 0x16ac2d684c1136d 0x17824f1c5530aa2)) (q (w 0x199c32a49e58486 0x1f4c3ea878693cf 0x23c443d801693d3 0x27b637187d093d7) (w 0x1d144f7c78d0f15 0x1d924f9c5a113e3 0x1e343b347658f66 0x27d64f687068ecf))))) (q (q (q (q (w 0x1cfa4fbc99b0b41 0x5a4fcc7d30faa 0x1de24fdc18f0326 0x27fe3c289fd8fba) (w 0x1cc2500c6df0e69 0x280e38487318faa 0x2362500ca010efd 0x2816469887113f6)) (q (w 0x21fe47a887f002d 0x28140ca818d0322 0x281e4fe87d0940b 0x225644a890d002d) (w 0x220e44188f9002d 0x21c64698871002d 0x1c741c786db0ea5 0x282e23a83a29413))) (q (q (w 0x16ac2d7857f0af6 0x283e1dd8454941b 0xe8a505c56b1415 0x154a508c57f0af6) (w 0x265a509c5750802 0xd9436249978a2a 0x8d411b85cb0b9a 0x69400681a2942b)) (q (w 0x69623883a28347 0x285e00880150341 0x28660cb8199002d 0x286e1c383890a99) (w 0xcaa395c7dd0e55 0x1f2c3ba4a1d852a 0x1dce3ee87728eeb 0x287e48f86831175)))) (q (q (q (w 0x2886424868f10a5 0x21b645c886d002d 0x288e45e83051261 0xe8a512c68f119d) (w 0x1dcc3c24a278aea 0x28a63ea87d28ee7 0x1ab236fc6df0e1d 0x1f3c38a470f8a42)) (q (w 0x2492515c2250e5a 0x21ec11c49c39386 0x1d2c1c7487b9252 0x172c2e686c4945b) (w 0x214c3408862945f 0x146c29689ce9463 0x212434188629467 0x89436d871c946b))) (q (q (w 0x1c7607085508db7 0x194a51bc6670d59 0x13da51cc5c70b9a 0x186251dc3850712) (w 0x1a0c4a7427384e6 0x199c3294a3d9182 0x27b64f68760947f 0x1d82520c5b70c29)) (q (w 0x29163c28a438fba 0x1f543bd4a47889a 0x292e33386a89493 0x402526c7650e19) (w 0x133e16b84cf037e 0x116c22a805f0141 0x29461c283c6949f 0x1792529c40f0a99)))))) (q (q (q (q (q (w 0xd144214a558486 0xd144724a57868e 0xd4c4594a59907e 0x28ac1854a5b9052) (w 0x227400b4a2b92ba 0x21dc00b4a5d90d2 0x1734328487791da 0x18b430b4a5f8b8e)) (q (w 0x13c2530c40304d2 0x92a531c515092a 0x1734355424b8436 0x1b743d84a658b92) (w 0x18c30c85bc8dbb 0x13fc45847b18022 0xa1430c4a679142 0xe742414a6984fe))) (q (q (w 0x1f743ce4a6b8732 0x29be1df845a94db 0xc7e190822f063d 0x15e02b805d0165) (w 0xc72190c9890f39 0x1aea3cec22d0466 0x27e41bc49898c42 0x29ce53687d094e3)) (q (w 0x5a53ac25707e1 0x116a53bc1310256 0x277c1954a7988be 0x1b3253ec37914f7) (w 0xc3898a7f8f9a 0x1b340014a81844a 0xf7452846cd8d9e 0x294651487ac8d9f)))) (q (q (q (w 0x1ada541c02f08b5 0x1b3c22c4a858cb6 0x188435b46cf88ba 0x2a262618592950f) (w 0x2a2e18183051041 0xde4546c9df0659 0x2a460cd8550951f 0x1812549c6210d69)) (q (w 0x37400b4a958c42 0x1b8439b4a97804e 0x8842e385ba8dc3 0x1cde4cf87d08b77) (w 0x2a6603080630c39 0x1ada54dc3530d71 0x103422e4a9d8c3e 0x17402f861c953f))) (q (q (w 0x26f64de87609543 0x1534513c571144d 0x1db43e687129547 0x6742a84aa5844a) (w 0x1e863d987a0833b 0x1ece36482d90d85 0x129a3cfc7d50f3d 0x187c3644aa7898a)) (q (w 0xe242aa4aa98682 0x1f343b64aab870e 0x1f343ae476d8e96 0x1d761c783ff0e96) (w 0x2972505c5691415 0x1aa204dc09b013e 0x14441d14aad8bd2 0x2abe27b84f1075e))))) (q (q (q (q (w 0x145c558c3af09e9 0x169c22884f49567 0x2abc1d184c10986 0x126c2aa4ab59566) (w 0x2ae61dd845c956f 0xe8a55dc3af0745 0xc427b4abd8ad6 0x13241d14abf805a)) (q (w 0x10dc4eb84f11583 0x2b1626583a29587 0x2b1e28885170745 0xe8a564c3bd09ed) (w 0x169c27a842f07ba 0x2b3629483a29597 0xe8a567c3df0745 0xb5433c4ad18986))) (q (q (w 0x5a569c6a90d62 0xb2c1b24ad580ba 0x2b662b48abc95af 0x1aa256dc1df0b55) (w 0xc6a56ec5e90cb6 0x95c2fd4adf8592 0x1782570c6a90d5a 0x11d40d24ae38492)) (q (w 0x1b8c3e886ba834b 0xc53f874a8dc7 0xa6c5404a7f871e 0xb6433d4ae5852e) (w 0x130c2d54ae78d82 0x89c00b4ae989e2 0x1aa42e68ad2844f 0x16bc21b85aa95d7)))) (q (q (q (w 0x2bbe2f486aa95db 0x16aa504ca090449 0x1b22578c5ad07ca 0x171c2dc4af38682) (w 0x16341ce858e8b73 0x163e3c687b48b1b 0x1f9a57ac49b09e1 0x101c2a94af7840e)) (q (w 0x265c4e24af98aea 0x2bee2668650938b 0x115257ec4970aa2 0x15b43634aff881a) (w 0x17e428e86a89603 0x1aa412b86ac8bf3 0x13dc1ef84f09607 0x10dc21f80b6960b))) (q (q (w 0x4b409a8016960f 0xa1430686309613 0x1b1c36186510866 0x74c4cd859e9617) (w 0x2adc2a6816b0aae 0x10c42a84b0d8936 0xcdc0d04b0f8aaa 0x42c0e94b1181c6)) (q (w 0x2c561a6832c9627 0x16ea58bc2ab0cb1 0x1f543844b198bba 0xfd41fc8a7e9637) (w 0xf9c1ee85e4963b 0x2c862db8650963f 0x2c4c591ca030659 0x14642784b2582e2))))))) (q (q (q (q (q (q (w 0x15340318418964f 0xd4c1bc4b298aa2 0x16ac10684809657 0x2cb61ce83990b4e) (w 0x14fc371c6e30ef1 0x112c522859c965f 0xf8c0234b3188d2 0x2c6c3bd4b33804a)) (q (w 0x6042a1898b0ef7 0x14ac29283a29637 0x2b362918acc966b 0x2cde1fb81730a85) (w 0x74a59cc99b0b45 0xbbc2f04b3b82e2 0x8402346a58d4a 0x13da59ec0bd0172))) (q (q (w 0x15742a14b3f8776 0x18c02d84589683 0x2d164ff859e9687 0xaac44c4b478a82) (w 0x2d2e31486129693 0x8922c7c58f0f15 0x126c451471b8e36 0x2d3e33485fc969b)) (q (w 0x168c5a8ca450891 0x2d562af882896a7 0x225a5abc20f0fcd 0x2d6e4558b598d1a) (w 0x18e25aecb3903a5 0x7ec4144b5f88d2 0x2d8e035806696c3 0x168a232c4650b45)))) (q (q (q (w 0x1a2c4504b6588d2 0x2da60f9880896cf 0x22825b5c6691345 0x1e1c2cf4b6d8d1e) (w 0x2dc6341889696df 0x22cc5b9c35f1051 0x22aa5bac55d0abe 0x7d44234b778d16)) (q (w 0x2dee23485a096f3 0x17823a9c753071d 0x2d3c2ef8b7d8062 0x19443368633045a) (w 0x13c25bfc39d0b6e 0x19a4289865505ee 0x17ec3574b81934a 0x2e0e15889db045e))) (q (q (w 0x2e1622c807d03ad 0x22825c0cb8116b5 0xd1c44c4b8796ee 0x2e2e04487e69713) (w 0x11e43f34b8d802e 0x2e065c08b86971f 0x9e25c8c27713a5 0x1aea5c9c2b1001a)) (q (w 0x22641a6832b0e6e 0xa540718017033e 0x22744fd882902d6 0x266c0e949fb90d2) (w 0x37c20880169337 0x2e5627684f1078a 0x20a25cbc7471655 0xbc2784b99869a))))) (q (q (q (q (w 0xac22a4b9b89da 0x9c22e4b9d88b2 0x2e225cfcac9077a 0xcaa5c4c84706da) (w 0x163c2ce4ba1869a 0x26f431c4ba38c72 0x2e9e2348977174b 0x9225d4c1e90b59)) (q (w 0x16dc5a785e105f2 0x2eac11686329757 0x22a45bf839d09e2 0x19b432c84cb10d2) (w 0x2eae5c085b70ca2 0xf0c12484111355 0x2d3c30e85df0bc2 0x18cc2db822d0502))) (q (q (w 0x2dfc1ce889d1756 0x19b432c88691152 0x26ae5c085b70ca2 0x2e7c22c8ad50c39) (w 0x2e6c1e284ec95ab 0x11a42ce84f9169f 0x22744348ad5113e 0x7a405c87e695ab)) (q (w 0x2b545b34b7f80fa 0x1f543c38b59055a 0x196432d86b50fa6 0x2b5645588b30ca2) (w 0xf1a5c0c093108d 0x2e321e3c455173a 0x22744348459173a 0x7cc0c08b5c971b)))) (q (q (q (w 0x40c0998809108e 0x13b427b84f90a42 0x2bbc5d14bab9132 0x2eac1e28b9b09f2) (w 0x227c234889d0626 0x2e345b388ab1346 0xab415182ab0472 0x22a4434864b16b6)) (q (w 0x2de25d6c55d1156 0x167c049c7e70126 0x2ec60968b8c975f 0x2ec427884f9175d) (w 0x2ebe44e8459078e 0x8e45d8c3130d61 0x17a42f588b10cd6 0x11a42ce863909f2))) (q (q (w 0x1eb45ac8baf113e 0x1ad43e987d50f0e 0x2b545d686550cb6 0x10e4219861f10d2) (w 0x22cc2ae88ab0c5a 0x22744d583a30c52 0x146457045eb9152 0x2eb628c85a695ab)) (q (w 0x10f45d7c9a316ce 0x26ac1d188ab0872 0x17ac45288a9113a 0x17ac2a688a28bd7) (w 0x26ac1d1843d0866 0x2e4a2f5c8a9113a 0x1784018823f1722 0x8e433d85f50bbe)))))) (q (q (q (q (q (w 0x194432c861d059e 0x18a431685eb0b6e 0x21a44d583a30866 0x2e322f5c89d1152) (w 0x26ae44e83c7093e 0x15045c6c9ff0b41 0x2264423818103ea 0x20225c9c36906e2)) (q (w 0x11a45c94bb3862a 0x15745ad89ab113e 0x121431484391166 0x124c5b349ab8bd6) (w 0x26ac5dac3a316b7 0x22ac2f5889d1152 0x10cc5da49ab914a 0x22ac2f588a9113a))) (q (q (w 0x126c5b349ab9356 0x17ac4d588a3176b 0x10e42d349ab9156 0x2ee61d18bb7887a) (w 0x2d9c5ddc4930a32 0x22a444e85eb1356 0x2d5c29a49ab9156 0x2efe1078808977b)) (q (w 0xe3c3c887cd0e95 0x22ac4d589a28e97 0x7bc0e188289357 0xbac4ed4bc183d2) (w 0x9dc32d86530d5e 0x13943ec80170d6a 0x177c2f0878d0782 0x2e8c2ce85e90f16)))) (q (q (q (w 0x283c2ae889f08d2 0x18a421c861d1166 0x126c1d188a30866 0x22a44348493093e) (w 0x16dc2f5861f113a 0x7d45a34bc39356 0xdc444c88470302 0x12142ae8bc586d2)) (q (w 0x2f1e450868f112e 0x154c030836904f1 0x10cc21e862d0c3a 0x2f262db84970746) (w 0x13045e5c2e90d59 0x18a433383a30ca6 0x2f244518bc71166 0x2f0c450868f112e))) (q (q (w 0x17ac44e88a910d2 0x1ac25e1c9ab0b6e 0x2f1e2fa85e104a2 0x194c356833913b5) (w 0x2e4c5e382390cd6 0x227c23488a910d2 0x10e4316861d141e 0x124c24f83a30866)) (q (w 0x121444e88a91142 0x13e44d585b70bd6 0x18b411c4bcd8aba 0x1ab4262866b0746) (w 0xc545e7c5b7178e 0x1a3c28088971012 0x22744548869179a 0x2f3627c89ab0bd6))))) (q (q (q (q (w 0x22845e8c68f112d 0x22a4434849b1792 0x2f264d585eb113a 0x2f3c32982c90471) (w 0x22cc3158667178e 0x21a45e184f9179a 0x16dc2f5889d1152 0x2f0e5e488a31356)) (q (w 0x18b400682790c39 0x2f361d184a50866 0x2f3c5e9c2e90ca5 0xda45e684c1098a) (w 0x2eec450868f112e 0x21a45e48bc3114a 0x16dc2f5889d1152 0x8fc2f04bbb9356))) (q (q (w 0xa8c3294bc38bea 0x2ecc44b4bc98cd6 0x2f363478bb38a02 0x1f9c5e08b8108b1) (w 0x1504234816b113e 0x1e1c3bc859d0b3e 0x1f4c3e887d50fba 0x196c33d82db0d6a)) (q (w 0x2f06459855d1152 0x1f645e7c6950d69 0x2e8c2ce878b0f1a 0x1294507889f08d2) (w 0x22745e0865301ce 0x16dc29c88b1090a 0x5925e0c8b30aba 0x1e1c27585a103d2)))) (q (q (q (w 0x1f4c2fe87d50bbe 0x19ec16d86b5045e 0x1ad23e9c65b0e4e 0x1a5c528c63914a2) (w 0xf041244bd58d36 0x8e42ef85e10546 0xce41584bd78bfa 0x2f5c11788691726)) (q (w 0x227c23487d30ca6 0x143424f8a0f1012 0x15745e084f914ce 0x18b4220861d1166) (w 0x10cc314843d0872 0x227445488690746 0x16dc2f584850c3e 0x1f4e5dd88b11356))) (q (q (w 0x177c2f080310785 0x2f5e1df85e69783 0x17ac3e984931395 0x26bc2f347d39776) (w 0x17a431c49af8bbe 0x228c24d89ca97b3 0x1f4e5dd85eb0fa6 0x22a424984e51771)) (q (w 0x22944e585eb113a 0x22a42db89af0fa6 0x2e222f5cbbb1356 0xca419787d38302) (w 0xce43c688990e6a 0x11a427c859d0f16 0x974201889f169e 0x22cc2ae86150c26)))))))) (q (q (q (q (q (q (q (w 0x194432c8667052a 0xca24d5c5eb113a 0x3442a04bb9868e 0x1ae41a583250542) (w 0x2ee414a86550cb6 0x1f7439a87d90ef2 0x16743c587850f1a 0x18ec45388670aba)) (q (w 0x2eee33386c2864b 0x2eec459868d0649 0x226422c845f086e 0x186412e827700ba) (w 0x8b412543258806 0x1a9c1b482fd04f2 0xab4096865509e2 0xc9400b8b590497))) (q (q (w 0x1864455889d10d2 0x1682192c403173e 0x22cc3ee855d0f0a 0x10dc4c58bbb0e0e) (w 0x226422c81f308be 0x9dc02e88471012 0x21a45848133024e 0x40c2018619113a)) (q (w 0x2da65b488468e0f 0x21a400b8a770236 0x1c1c5ac4a77913a 0x17ac19284f909e2) (w 0xda45d543259156 0x1a3444b889d078a 0x1a9c17e47079156 0xfcc30c4bab8caa)))) (q (q (q (w 0x2ee44bb8bdb84ba 0x1e343ee87350ec2 0x15742ce878b0f0a 0x29a41b24bb988d2) (w 0x2eec36285870862 0x192c1518bb91166 0xda444c8bab052a 0x2afc09a84f7074a)) (q (w 0x17ac34688970e0e 0x13e444f84691156 0x26ac192889d169e 0xc96454889d0746) (w 0x225c58681091011 0x92c0f784f90a42 0x2a5c00b884709e2 0x11645a186191432))) (q (q (w 0x92e44e8869173e 0x2262383c2ff1655 0x186412e833b162a 0x16743c5878d0e6a) (w 0x227c5a7846909f2 0x289c41488b30496 0x15342ab8577086e 0x228c587840702d6)) (q (w 0x22741d185eb064a 0x2c245ac424b9152 0x100c22c861900ba 0x14642788b4f034a) (w 0x17ac434824b114a 0x22a444e83a31156 0x22640c0832e8497 0xcee52d86b8864b))))) (q (q (q (q (w 0x1e2e203856b0a99 0x92e455824b16cd 0x1f9a4d5c65b0d71 0x11ec3f34a19841a) (w 0x150a584c5a7152f 0x49c29b4b158302 0xe3a5cfc4ed09ee 0x16cc32847518ea2)) (q (w 0x1964167867a9757 0x7dc1bc4bb98ca2 0x92c4d14bdd8612 0x14645a7424b9156) (w 0x13c408d880897bf 0x22625f0c4f90a1a 0x2dce0c0817316e6 0x168a3b6c76d071d))) (q (q (w 0xbdc5c14a47948e 0x2e5400b861904ee 0x144c2788b9b01be 0x9de44e88a910d2) (w 0x2e1a5c1c78d0efd 0x19a432a85eb04ee 0x67c2aa424b8496 0x22641b6884684ef)) (q (w 0x2f8e4548ae0972b 0xa5412e83390649 0x22645c48328864b 0xa5412e8339064a) (w 0x5cc0bb8b94864b 0x2e562888b4e9713 0x6042cf89a10655 0x19420b49a183ea)))) (q (q (q (w 0x11625f2c6150c26 0x92c4d14be78126 0x15ec361424b9156 0x22ca5f4c66d1347) (w 0x2fae2ab855d0d86 0x1b0a5f6c3f30c25 0x17f45e04bef9422 0x5c13c8b9b045a)) (q (w 0x105c2a880e3067a 0x17f4571433d80ca 0x5c13c82ad045a 0x26bc19e83bf13a6) (w 0xe7426584cd0cd2 0xcf603286590ca2 0x2b8e19a827f04f1 0x227445488690679))) (q (q (w 0x169c3518bc0867b 0x1b245dc8bf1975a 0xe8c2188403085e 0x194444e88a9067a) (w 0x1964309806515c6 0x17ac1258a410b6e 0x37c00b433d90d2 0x21a44e584f11736)) (q (w 0x2d025f9c065113a 0x1f443bf86b90fa6 0x1cbc39a87dd0f1a 0x157419c83251132) (w 0x1cbe1dd84ec864b 0x2904265866917e5 0x16dc30986510cb2 0x2d523bfc24b0bd6)))))) (q (q (q (q (q (w 0x38c06c859d0392 0x272c1e0801717c2 0x25dc3b087dd0f0a 0x21a445889af074a) (w 0x227c234889d1152 0x199c19288b28ec3 0x2b8c328865b0ec2 0x1ae2192c8690cb2)) (q (w 0xc9445147618e6e 0x101c2188403086a 0xcf4452877f0746 0x1941f9889d1152) (w 0x92c52085b70c26 0x1f4419d424b8bd6 0x5cc2a087790fba 0x2692192c8b31052))) (q (q (w 0x2e3c2d3433b8a32 0x16ee1c585ba867b 0x16e23bcc3851631 0x87c15a45b98442) (w 0x92610d8248856b 0x1292127c21b049d 0x173433b44a58712 0x19e62e686788cef)) (q (w 0xf0a2dec2210b79 0x87c15943c3870a 0x12a61c484a88567 0x9ea13cc21d04f1) (w 0xe1c20b427b843a 0x128e1c484a2882f 0x12aa253c389094d 0x86c12644ab8712)))) (q (q (q (w 0xf161c283c4849b 0x1c9a158c21f0561 0x173433d47278b9a 0x9f610e827c8cf7) (w 0x18c220dc3870835 0xe1c20c46318b96 0x10561c384148833 0x17ea3bfc387136d)) (q (w 0x17242fe45fb8b92 0x18ce2e586328bfb 0x26a3eec21f13b5 0xe245534097812e) (w 0x21a62668ae68137 0x98a4dbc21f15c5 0xdf41d64263842a 0xffe1bf83fe875b))) (q (q (w 0x19922e0c5c10be1 0xe0424745f18b8a 0x98610a8260891f 0x298a2dac2190b69) (w 0x85c15046658236 0x276e4478a2a8543 0x2cb2515ca3b1585 0x8843d84a638afa)) (q (w 0x2a9e51d8aae8f63 0x2ad2557c37f1639 0x1b5c0014ab59476 0x1b6636c80028daf) (w 0xa368c6d10005 0x1b5400146d38da6 0x7e372801e8007 0x892069c6ef01a5))))) (q (q (q (q (w 0x1c5411246d58e26 0x1bbe38b82248dcb 0xb1a112c7190449 0x1d341c742c78e52) (w 0xf6e3ad83da871f 0x1a42389c7c50d21 0x1f1c34847158f82 0x1c063ea87008d23)) (q (w 0x7a37cc7cb0df1 0x1f2c069401f8f96 0x1bee3c686fa81a7 0x1bf2381c78d0e05) (w 0x1d2438246fd8e92 0x1c5e3e687908e0b 0x1baa38cc7cd0ea9 0x1f3438f46eb8f9a))) (q (q (w 0x1ca63e787928e3f 0x1b92368c7cf0da1 0x1f3c1c746e58f9e 0x1b4e3e186d2871f) (w 0xa377c7c30ddd 0x1ea411240038f52 0x1ba63c186e8844b 0x1dba3a4c7830ed5)) (q (w 0x1e0c36b474d8f06 0x1d463c187508daf 0x1c92373c73b0dcd 0x1cec39c47258e76) (w 0x1b6639d86d88e73 0x5a10dc21b002d 0x88400b422b8456 0x87610e80168443)))) (q (q (q (w 0x5a10fc21f002d 0x211400b42298452 0x1d5644380168e77 0x5a3adc88d002d) (w 0x224400b476b904e 0x5e3f280168edf 0x8e2004c0090471 0x4c11c400f801e)) (q (w 0x8e643982388027 0x16d62df83830b69 0x16f22dfc38b0b71 0x173443445bd8b8e) (w 0x8861c582208f07 0x1cea11cc8fb0471 0x23fc3aa473b909e 0x1d6e482875a8eab))) (q (q (w 0x1dba3b5c8310ed5 0x1fbc00b476f9212 0x1e3603087b0802f 0x2e1a3c8c1eb1649) (w 0x227412583a30926 0x1c1c35647939152 0x1e043a3867f1162 0x16bc5c481e90a82)) (q (w 0x155c2c084371052 0x22cc19d88ab1612 0x17ac454889d17de 0xcee1258793090a) (w 0x10bc2188bad1349 0x1e4c2f586490c26 0x228c5c3833b0496 0xcec24d8b868677))))))) (q (q (q (q (q (q (w 0xce43ee433b8496 0x26bc2f386ad048e 0x105c10e8653077e 0x125c24c84c1098a) (w 0xac2383c0650746 0x9e42f38233048e 0x87c19c84a50782 0x13944d7479381ce)) (q (w 0x1e4c3298bf1177a 0xe7403285a70b5a 0x101c2188403085e 0x22a41258a410e0e) (w 0x17ac2db8613113a 0xf04252433b8676 0x1d8a383c0e7043e 0x5dc5d047939492))) (q (q (w 0x1ec617687dc8f53 0xcec44e85b90ca1 0xe8c4558b6b0f83 0x22ac5ad889d1152) (w 0x1f0e44e88a90746 0x1f1619587370d6d 0x1f1e0078009043d 0x16b23e5ca191051)) (q (w 0x2bdc42347cd8aae 0x1f561a283788f9f 0x15043f2c1771051 0x194a3f7c5570b02) (w 0x1464413c4a501ce 0x16e44d287c117c6 0xcec3e1839d113a 0x22641558b588f83)))) (q (q (q (w 0x22ac3ed86e10f52 0xa5433388b31146 0x269444e85b90cb2 0x20a4549833b0f82) (w 0x196c45685570b02 0x1f044d286671166 0x2d9a422c7c30676 0x21142d38471169e)) (q (w 0x21163e1889d1156 0x2114434c51916cd 0x1ae2422c9a51156 0x21ce2ab85811732) (w 0x1fba443c36916b1 0x226443987d113fa 0x22cc24288a3110e 0xc9e19386088fdf))) (q (q (w 0x269433387ef1611 0x211432d87c31156 0x21a44d247c18f82 0x2eba3e0c8ab0f82) (w 0x15ac455854d085e 0x22ac3e087c3176a 0x42c59d87ca8f83 0x130c57d47c383d2)) (q (w 0x194c26286588fdf 0x21a652681d4908b 0x2f2c44b4873889e 0x221e26a868f1396) (w 0x211a446c7a11529 0x17c20d489183aa 0x269622d845511f7 0xbdc526cb711161))))) (q (q (q (q (w 0x13b427885d70d52 0x1fbc32a88871142 0x2b0e26484c3099a 0x52c17b8adb026d) (w 0x3642d584f11736 0x52c44388a08297 0x272a0a5c65509a6 0x52c443c511159a)) (q (w 0x2a520a5c8a9113a 0xe9422487630f3e 0x117c34088a109da 0x19a42d388b31162) (w 0xfdc0a584cb0cda 0x22b42228b291146 0x227445483a31586 0x52e2d9833b0f82))) (q (q (w 0x1b1c56dc2850c61 0xcf24d1c9a315c7 0x22a41d18ac3110e 0x1f040a5889f113a) (w 0x22644c588468297 0x1a0c44b82ab0266 0x40c22487690e22 0x228427684f1074a)) (q (w 0x2ca445183f70d02 0x117c33488b1113e 0x132c2d581e90b4e 0x52c32888451586) (w 0x227445483a30f82 0x169c5c7833b115a 0x2b0c0a586510996 0x1f0444e88a90746)))) (q (q (q (w 0x221e3bd85448297 0x2e2444c810b1676 0x81c1b48809108e 0x298c24083151052) (w 0x1a3c4e588970d5a 0x1314242889f07ee 0x125c45184931142 0x16ac0f485a7115a)) (q (w 0xe8c561814b0982 0xcec3e0889d1152 0x52c26085a7171e 0x227445483a31586) (w 0x281c2a1414b8f82 0xd342b081770d76 0xeac1d38a7e9587 0x2b9e249872e8757))) (q (q (w 0x2cda57dc3bf14b9 0x12145d54b198ac2 0x2c9657b8aec963b 0x27f43e883530d75) (w 0x2c944238b37165b 0x160441485570c42 0x29b42d98604964b 0x15843718b3696ab)) (q (w 0x1b8e359882914b6 0x2a525adc485167d 0x16cc32c4b6b8b66 0x16d436c8796971f) (w 0x11ec10685ac9733 0x20a43f38ba18b02 0x2dae3d08b6a9757 0xdb4371c6e3108d)))))) (q (q (q (q (q (w 0xfdc0d48ac31132 0x22b4310814b1756 0x27d40ea41a98676 0x22641a681ed0d76) (w 0x27d6347889706d2 0x27d4423837117a1 0x1f45d585611712 0x11c450784591142)) (q (w 0x2e24596854293eb 0x27d41f98bab0ac2 0x52c3e081a9113e 0x6a619d88ad0c42) (w 0xfcc1fb8a0f113d 0x2cb636c877093eb 0x3c009800914b9 0x2eae24286549713))) (q (q (w 0x15fc5844baf852a 0x2a5c5ab85ac976b 0x15fc1ce8bb50a6a 0x14d60d488b30296) (w 0xcac0d680eb0541 0x181c1fe826100d2 0x1ba441485b50c0a 0x1c6c10687170e3e)) (q (w 0x1a3c3f383070daa 0x1cc43cf873d06f2 0x74c38489810e02 0x219c453810b16e6) (w 0x20243e781e90682 0x10e42d385ad0a5a 0x199c5dd86c70c3e 0x173c31d88a10a6a)))) (q (q (q (w 0xcec456841d0f82 0x52c0d488b30afe 0xff654b814a81d7 0x41425885ef14fd) (w 0x1514350807f0036 0x1f240ea81d30a86 0x1cf43a0898113fa 0x196c1a08b7306f2)) (q (w 0x22a444e8bef0d92 0x1074433889b114e 0x52c0d488b30afe 0x12145c745358612) (w 0xcac2a28605052a 0x1cf44cf89fd14da 0x1c7e44c834506f2 0x116c4c0807d03a9))) (q (q (w 0x227c1bc83bb0e7a 0x1b2429a834116e6 0x16b40f484f913ea 0xcec45687c10612) (w 0x169c28d88091162 0x22cc0a5857f07fa 0x1c7a29ac0eb0352 0x5cc341889706d2)) (q (w 0x14d430f8a191052 0xc242d681e913ea 0x202445888ad0f82 0x15fc1fe85a70a36) (w 0x3ac0d488b30296 0xff42d687cf0676 0x6a4459814b0afe 0x2eec21c8bac8a6b))))) (q (q (q (q (w 0x22cc2bf80eb0a6a 0x1812075c14b0352 0xe745de41a98f3e 0xff42b585a70b5a) (w 0x14d60a580eb1146 0x28643d28b971051 0x297238fc1e9152a 0x1c7a3e7c12d026a)) (q (w 0x22a44598bb90b66 0x18d4224471f915a 0x16cc27b8605074a 0x2c440e986590206) (w 0x2972588c16b108e 0x65c27b8b578782 0x1f243508b1103b6 0x1d044c08a4314da))) (q (q (w 0xd040d983790e7a 0x1c7c5f786c90cb6 0x10242008433113e 0x2c3c2a6830907e6) (w 0x14d428d849b1012 0x16b42d381e909f2 0xcec45688a9113a 0x228c2b5839d0f82)) (q (w 0xff4458814b01d6 0xd1c0ca88988367 0x2cac1bc882903b7 0x1adc25d8a0887fb) (w 0x22641d383470d76 0xc1c1b48455113e 0x1cf427183fd074a 0x1c2c4c08a290eea)))) (q (q (q (w 0x229c0858b130e12 0x12140b588671136 0x194229ac54d0aa6 0x296c2d986b70cb6) (w 0x1e7c514820d152a 0x5ac58987090fce 0x22cc31081e9161e 0x1c5c25d8a2c8e3f)) (q (w 0xe9c1a386bb0d6e 0x1dd454a84e30b6a 0x1c24385879f1452 0x107444d88a70f86) (w 0x226225dc10b0c42 0x121425d87c386d2 0xfcc200889f0e3e 0x225c57b88470a6a))) (q (q (w 0x22b431d86210d1e 0x7a4459841d0b9e 0x15ac2d384f90b5a 0x2a5c2d3852d1012) (w 0x10bc2a644bb8ad6 0x14d62b58bad0936 0xf2c302844708dd 0x1d2438b86390b6a)) (q (w 0x1aac38d86d50bd2 0x138c1bc82ff060e 0x1e7c3ba86dd0e7a 0x1c24385870d1302) (w 0x111e0f4810b1626 0x202422381dd108d 0x12140b584f90a5a 0x154c2d685a70682))))))))) (q (q (q (q (q (q (q (q (w 0x10cc21c86c70a9a 0x12ec5dd86670c3e 0x15ac0d985351142 0x219c45380eb1146) (w 0xcec456863b0b2a 0x52c20e87c10b9e 0x52e1e084f681d7 0x6ce075867d115d)) (q (w 0x2aba0eeca290d71 0x1e4c29f433b891a 0x11be1d28448888f 0x15020d9c1b31161) (w 0x27b422444bb940e 0x1c5e31083f70d6a 0x22bc38fc67d1161 0x6a60d487628e93))) (q (q (w 0x1dd631083f7165d 0xbc43c9c689112d 0x1f0634388a109e2 0x1ab24f6c6871141) (w 0x133426184c90f82 0x22bc44e88a90746 0x15023e0c1b301d6 0x12ec35c4aaf8ef6)) (q (w 0x2bde1a681770977 0xde2588c133108d 0x26f42244b139306 0x81c37149bd8c72) (w 0x2e3e0e988468dc7 0x18ca5cbc46f09d9 0x2ef630e8bb58502 0x40c27a4bcb8c26)))) (q (q (q (w 0x1b0c30f863897c3 0x2fbe02f8a5c97c7 0x13c45cd80dd14b9 0x3740318a5c97e3) (w 0x13c45cd854d0aa2 0x29725fac49117e7 0x152e2a58b43173a 0x282257bc56115ed)) (q (w 0x65c52e4bf78c4a 0x28a435b4bf98332 0x2ff6310863897f7 0x6cc29187c10b55) (w 0x2ffe44e88a90746 0x19cc571cae30d85 0x22aa601c8b31803 0x1d843d44c058d0a))) (q (q (w 0x1d862b086450c7e 0x1e04603c6e10f51 0x1d8419285410c82 0x1a2444b83691132) (w 0x211c1a9856102e6 0x120453182071052 0x169c07588af17fe 0x22a41d185230f82)) (q (w 0x228c35981b3113a 0x18ac1688b88864b 0x2c0c35686c30d8e 0x22ca604c8a90ce6) (w 0x148c3e08c09064a 0x227445483a30366 0x298c31086e2864b 0x1f042d3889f0902))))) (q (q (q (q (w 0x227445483a30a46 0x1f046018bff0366 0x227445483a30366 0xcf44518325115a) (w 0xe8c0d985230f82 0x27b2192c89d1152 0xc940d9852317ea 0x227445483a30f82)) (q (w 0x1b0a0d9c0eb115e 0xfcc2a643258ce6 0x1b8e2068bca867b 0x1ab23e0c48509e1) (w 0x2ffe17f8bcb8cb6 0x1502601c65b14a1 0x6ca605c1730ac2 0xb6433b4c0d952e))) (q (q (w 0x71c06b80fe981f 0xac27b4c118396 0x1b0c60786c89827 0x1b1c2f58ada981f) (w 0xe8c336855717d6 0x2cb256dc89d1152 0x97c067848f003a 0x226429f85430896)) (q (w 0xaac1fb860b0892 0x194432a88ad0b66 0x1a0444b84930496 0x27f453686831396) (w 0x2b6c2ce87851486 0x22741d184ad0cda 0x22c4433889b1152 0x2d4a596c469115e)))) (q (q (q (w 0xe94093813316d2 0x305623484ed09e2 0x6044cc89ff0a89 0xda41b88899108e) (w 0x225c60a8485182f 0xfdc45884690d06 0xe342474c159146 0x1b643ac8771075a)) (q (w 0x150c00e804d019e 0x27f460cc9770a7e 0x167459887851486 0x26bc2058b569837) (w 0x92c2db849f0c26 0x272c60a88ad0bd6 0x22bc45888a9134e 0x2d5e44f88a3165a))) (q (q (w 0x2dd41b182790c29 0x2fac36488290c92 0x2e225bac5570abe 0x1db42474b899152) (w 0x192420586128edb 0x14fa5bacbeb16ea 0x2d5c4594c1587ee 0x307600e83ac96af)) (q (w 0x307e234844b12ee 0x2d5a610c9ef0b39 0x1d625abc8a50e3e 0x1234026801d0db2) (w 0x150c4bb844b183e 0x13c2611c4690a7e 0x161c1d14c258242 0x20a43648c278b0a)))))) (q (q (q (q (q (w 0x22a444e817316e6 0x2dcc612884696e7 0x30a629f8543090a 0x27f427984850a7d) (w 0x26f409387ab074a 0x1a0c34d88970c72 0x187c2f588ad07ee 0x13ce234850d1012)) (q (w 0x121430983f30a7d 0x30a2615c24b0b6e 0x30a661588ad07ee 0x7d4616c371108d) (w 0x1e1c618c5a1185f 0x22ac44b8c291492 0x11a4279867f0d06 0x227c28688091146))) (q (q (w 0x1c7c45788b114ce 0x2e9460f44f39166 0x22b41fb867f0d36 0x13fc284861f0bd6) (w 0x2b6c5ba824a9853 0x1d1c3b44b75915e 0x19fc34e8c1f06f2 0xd045ba88ad07ee)) (q (w 0x22bc27f8c290d92 0x1d5c2cb85990aae 0x226c453855b071e 0x1c7c27985090a0a) (w 0x227c45888a516ae 0x1b62279c8b31146 0x14c00e8759019e 0x25dc29f85430a0b)))) (q (q (q (w 0xfdc3048b31183e 0x17ac5d188ad0bde 0x11a4433889b0c3e 0x2d5e24284f68b33) (w 0xfdc4bb853f074a 0x49c2cc8c2b115a 0x22ac44b839d0a6e 0x1a0c4e58681165a)) (q (w 0x29b44fe8a430cfe 0x167433e88af0f0a 0x22c445284f908d2 0x16d40d44b2d9166) (w 0x1d443ab8795183e 0x16cc4d741a9871e 0x1eac1d28a6d0c0a 0x6a42f78639174e))) (q (q (w 0x22b41fb867f1156 0x229c454861f0bd6 0x135423488b11136 0xfdc5a945ef915e) (w 0x13dc0fa88ad074a 0xdc432688470496 0x49c11f831105fa 0x269c5c48683112e)) (q (w 0x2fac364866f06c6 0xe7429b85310bde 0x20a438f88af15b6 0x155c2ad85590abe) (w 0x22c44528469165a 0x14c627c88b3113e 0x13e42f7c4851789 0x228c29884f295b7))))) (q (q (q (q (w 0x14c60fe880889e7 0x225a596c1fd06f1 0x92c24286831726 0x22c4456867d115e) (w 0x13b25bac4690aba 0x14fc60fc3a5090a 0x3842544c2992ee 0x1502619c4f509da)) (q (w 0x49c1244c35890a 0xed42ef4c37805a 0x30ee09384f49873 0x14e42ca844509e5) (w 0x30fe1da84f4987b 0x22ac44b8127187a 0x299c27c867f0d06 0x30f6458850d1012))) (q (q (w 0x2dd4620c39717c9 0x187c31088ad0b6e 0x30f433f8bd51156 0x14e44588445113a) (w 0x2dd6234871f115e 0x1e5261ec12109e9 0x33c2da848f0e9a 0x29b45a0853f0c0a)) (q (w 0x1d3635a87d113fa 0x30762258c1d0891 0x14fc2a189770a0a 0x22b41fb86091662) (w 0xf241da85e9132a 0x226c30f85991746 0x1416455846910ce 0x22742db8c411855)))) (q (q (q (w 0x306459845998a72 0x14142cc88ad07ee 0x22ac52189fd14da 0x19fc4e586810f0a) (w 0x219c44d84690b3a 0x1c7c45788b1088a 0x16dc5dc450596ea 0x740678b988b33)) (q (w 0x150c29f8605009a 0x29b422480cf8896 0x16743c28a4313fa 0x16dc309460987ee) (w 0x19b4249865096eb 0x26543d58bd89733 0x6a460e88ad1486 0x1d5c23488ab115e))) (q (q (w 0x6a644d88a7071e 0xa8c60cc66f0ca5 0x18ac2fb8b891883 0xfdc45685b7132a) (w 0x22bc1e483b50352 0x1114279861f1156 0x156c38f85390b2a 0x14142ae88b30ab2)) (q (w 0x225c34089cb0cfe 0x17920d4c8b10d06 0xd845c4823f0bee 0x1b2445583b506c6) (w 0x14e42ca84f28bef 0x225c0d485f70aba 0x20a433f86831396 0x155c2ae855f1166))))))) (q (q (q (q (q (q (w 0x6a645884450a0a 0x22741d184970495 0xd845c444f39152 0x12740c98a5c8a0b) (w 0x2da22fbc54d0aa6 0x29de53b8131024a 0x2d25b4c1350295 0xbf421a815d02be)) (q (w 0x1f9c3bf8b290a6e 0x132c2db83df0bba 0x29c32a865909ee 0x29745fc80e3025a) (w 0x15440318bf116d2 0x225c457849b0a9a 0x19fc341867d1156 0x22c422288a9113a))) (q (q (w 0x228c4e585570b2a 0x127452e415d8352 0x1776215862682bf 0x1e6a313c49b17e5) (w 0x101c2794b698db6 0x2adc0c9859297e7 0x31161da84ec9887 0x1ae4623c9e90b3d)) (q (w 0xde44f8859e9893 0x16641cc824a9897 0x2f3c31c4c4d9152 0x28a462688ad0c42) (w 0x16743c487870dba 0x22ac0ae86b308d2 0x19f4457849b0cfe 0x6a445189cb1162)))) (q (q (q (w 0x26541f584ec979f 0x2e7a626c24b076a 0xe5c1ce83f308de 0x11be2228b290a9a) (w 0x211c0f98b3b0f85 0x265c08181331012 0xed441484ed09ee 0x11bc51385750af2)) (q (w 0x1e143888a43189a 0x22cc234859d0f1e 0x225c457849b179e 0x19fc341867d1156) (w 0x22c4454889d1396 0x5740d488a30b2a 0xe5c1cc8c4282bb 0x11be24d824b0826))) (q (q (w 0x2bd25e7c193156d 0x19f444b88af024e 0x299c28688090d06 0x6a4451815d09f2) (w 0x2664423415d9162 0xa041cb86328353 0x16dc5ba861d0bd6 0x313e1dc85e69887)) (q (w 0x4740c5808b03cd 0x7ec40488290fce 0x314642381e903fa 0x313e52e8247189d) (w 0x1782629c5b7055a 0x2d4a62ac5e707c2 0xb6433d4c5788d2 0x2dd42188be498b3))))) (q (q (q (q (w 0xf0427a4c5b8b6e 0x317e4fb81d298bb 0x31862a980e5094d 0x169c631c47d0fcd) (w 0x19540b58a1c98cb 0x19845fb4c678aa2 0x198635d86b90cc6 0x1292193c3270a85)) (q (w 0x2f725fbc417001a 0x1f9c5df882914b6 0x2f7663180ea977f 0x18e25dfca19177d) (w 0xf7461946258c4a 0xed46194c698732 0x302c3e54c6b8732 0x13d42428133108e))) (q (q (w 0x22ac44b83b509da 0x1cf44fe867f0d06 0x228c5ee85a9177e 0x145c45988b10c4e) (w 0x22944e5874901d6 0xed44d347cb82ba 0x145c5ee85ae977f 0x22944e5874901d6)) (q (w 0x40c3e04bdd82ba 0x126c5df84ec8f83 0x28642c84bbf9162 0x1f2c5ee8bbf1433) (w 0x3ac1cb83990a2e 0x57445289cb0e92 0x1d2463280ea8f97 0x272a5dfc15d114a)))) (q (q (q (w 0x3ac5df8c6d8a2e 0x2efe3a4815d114a 0x74a3e0c7c10a81 0x211c0b98aaf955e) (w 0x13d424281030266 0x22ac44b83b509da 0x1d3c450867f0d06 0x7a43a480eb1162)) (q (w 0x20a45ee85a50aae 0x2efc2b688a30b06 0x5763e5815d114a 0x2a022d2c6db0f7d) (w 0x1d26082810700fe 0xde40e981d5069e 0xde21a7c7470e22 0x15cc1d1474f85fe))) (q (q (w 0x17cc56947cb8aee 0x187421e8bb4977f 0x1a1c4574bb58c26 0x1bbc390826297bb) (w 0x211c1b8879298df 0x31ce0988c5c98e3 0x1aea638cc71115d 0x27a435d4c7594b6)) (q (w 0x31de2b3834d0b42 0x17842ef80310491 0x31ee27c85a298f3 0xf2463b87cb1051) (w 0x1c841fd85c104c2 0x1bbc54a86070f36 0x1ad432f863d0db6 0x22a444e86210c72)))))) (q (q (q (q (q (w 0x1e145368867114e 0x1e1c51487890dba 0x13d231ec5570b42 0x2972377c3b50a3a) (w 0x13043bf47218256 0x1ac41778c7898fb 0x266263fc5e1178e 0x144c1d14c8189f2)) (q (w 0x18413c4c838a3a 0x3216309861d0c5a 0x30e2643c5f30bbd 0x4d462e4c398be6) (w 0x12740308a5c9913 0x101c2a685530c3a 0x22a444e8c390746 0xed424e84ec9917))) (q (q (w 0x101c20983a314ba 0x31da646c8a9113a 0x67c3c688990c3e 0x17dc24e882914ba) (w 0x322c646854d0aa6 0x2fd434488971912 0x57445188af1152 0x323e45088a508d2)) (q (w 0x74c0ea83070e91 0x1d1c388816b07fa 0x101c404878f0aa6 0x13e464185211332) (w 0x7d434388a1191e 0x229c454889d08d2 0x229445788671136 0x57445988a318e2)))) (q (q (q (w 0x158c27d859c87fb 0x177c1ef8bc08e93 0x14bc29383a2991f 0x22bc1fe8c049923) (w 0x324e6478c7e87fb 0x25ea64ac4cd15a5 0xde24bdc4c9086e 0x22641a386b917fe)) (q (w 0x151c5cb4bff86d2 0x2ffc44b4b9787e6 0x1e1c3a38a290d12 0x22bc0fa85a10f1e) (w 0x57423485571166 0x17401080a6992f 0x84c3f380b9017a 0x10f421f85770c32))) (q (q (w 0x22846418521080e 0x227464b897b0d0e 0x22bc0ae84451152 0x31c41fe88a5039a) (w 0x31842a643fd9146 0x17cc01685e498c3 0x32341d18c5d0782 0x3236454889d080e)) (q (w 0x18ac64bca690d91 0x326e17884f49933 0xe8c2f983b50d62 0x12740d0878d0c52) (w 0x154c64585f706d2 0x225c6468c890a9a 0x302434386891142 0x73445788a9113a))))) (q (q (q (q (w 0x18a41d14c8b82ba 0x184c3c68278991b 0x18a41b48c990c32 0x225c641840715f2) (w 0x322c34386891142 0x57445788a9113a 0x228c63888af180a 0xed464d478d87fa)) (q (w 0x1a1c34488a1112e 0x22a451385f30d62 0x27b2645c15d113a 0x301264ec15d0a3a) (w 0x1e345138c9d1916 0x22bc454889d07fa 0x57c27643fd9146 0x2e9c1d183a50812))) (q (q (w 0x2b4c1f985e90be6 0x22a444e8bf50bee 0x1e361a3837882bf 0x16842b3815f1051) (w 0x228434488971912 0x57445984690d0e 0x2fd4569415f915e 0x1e2436e86390bd2)) (q (w 0x1a1c45081f502be 0x22bc0ae88a908d2 0x322e0c7855082bf 0x17dc2048a5d093a) (w 0x22cc310815e993b 0x139419e8b5282bf 0x31d219ec4f9074a 0x91c64e88290ace)))) (q (q (q (w 0x320c2f4833d0bc6 0x28a445088970c72 0x1e1c34386890dba 0x22a444e85a30f12) (w 0x11a427c815d1166 0x22bc0af862103ea 0x22cc456889d0b7a 0x229445188af180a)) (q (w 0x9220afc3fd18e2 0x178c016825105e6 0x10245f84c7589ea 0x2a025f8c54d0aa2) (w 0xae40408c9f853e 0x1b841bc81d50656 0x327a650c7470e22 0x180404086470532))) (q (q (w 0x18062348977089a 0x49c10980470165 0x1ee430083a509ea 0x22640b88ca10ed2) (w 0x2e24141835d0fce 0x1b2432d86750682 0x229c31c861f0d86 0x5740e688671136)) (q (w 0x180641488a508d2 0xcac17f829505f9 0x13d42ed834506f2 0x1c443708b3b0206) (w 0x67c3db88990e8e 0x154c02d860102d6 0x127452e80490812 0x32744148bf1090a)))))))) (q (q (q (q (q (q (q (w 0x17a42f985f50746 0x32245fa88a9113a 0x31fc0ae88a503ea 0x1a2445088ab112e) (w 0x31c445786870d0a 0x22741fe85bd115a 0x1806451815f02ba 0x2f8a323c4691901)) (q (w 0x1aaa3dcc5e90d46 0x32825f1c675061e 0x22640b8832d04be 0x18bc364834106ba) (w 0x32744148be31712 0x1ee42f18247047e 0x148440481f3067a 0x1a2445088971906))) (q (q (w 0x1e2437086dd0d0e 0x227423486470f1e 0x219c44d88a71152 0x57c3008c0502ba) (w 0x31c445288a3115e 0xff4456889d0b7a 0x11a40fa863c82bf 0x22bc0ae86930b9e)) (q (w 0x22bc60288b3115a 0xed463a86b08c03 0x22844558c830be6 0x289c2ba86870d0a) (w 0xff42de815f0c02 0x22bc0ae88a9113a 0x57e63888a51146 0x1b1a1fec4071695)))) (q (q (q (w 0x2b4a1acc67506b2 0x3034300c39907ce 0x5740af85a71152 0x18de31b86ba8c7b) (w 0x2efc4558685115d 0x18f42b4856b0366 0x22a40ae815f1146 0x191e3108bd88c7b)) (q (w 0x228c31e856d1611 0x318c0d94b0982be 0x18f42b685a71612 0x27b231ec15f1146) (w 0x57431e8b098a32 0x177a0afc8af02be 0x28a45ff463d8bd2 0x16843c787870e8e))) (q (q (w 0x1a2444b81f508d2 0x1574457815d18e2 0x2d2e452815f1166 0x18e23e0c7c103a5) (w 0x1e2436e86b515ba 0x1ab256ec7871452 0x27f43e04bd9861e 0x16843c787850e22)) (q (w 0x1b223e0c18103ea 0x14125f8c62b06c6 0x1e4a282c6c71606 0x2e242fa86b10626) (w 0x20a45f885050cea 0x2262282c5570abe 0xdc41b488470f82 0x1f061898b888f27))))) (q (q (q (q (w 0x20a25d8c5f51761 0xe8c5b98587069e 0x226c45388a9113a 0xde41a086c910ce) (w 0x1e4c44b4bff8e8e 0x228423485050d12 0x2294457815f17ba 0x59a282cb4b02ba)) (q (w 0x19d45c44793807a 0x22bc2828c04981b 0xe641ce81b28a0b 0x10bc2188bac98e3) (w 0x2c1c02e80a698eb 0x81c1078bad1666 0x175c30b87e708f6 0x111457685f50782))) (q (q (w 0xf840d98bb718ea 0x2b4c0af85391866 0x2f744508c711152 0x19e230bc50502ba) (w 0x2b54599c5fb045e 0x2b4c61983e10c2e 0x14e44548bdd1142 0x1414638815d02be)) (q (w 0x284454b8bac8c2f 0x22741f08a978366 0x14e461986171152 0x22842828c7102be) (w 0x325a63ac15d17ba 0x28445c48acb0c52 0x31ac5d882f10366 0x1a1434488ab112e)))) (q (q (q (w 0x31d435486b10cea 0x31c430b8bdd1142 0x574454889d0a0a 0x14160af8539115e) (w 0x2a4a30bca6d1529 0xd8c5c44acb8cb6 0x6041304bdd86c2 0x1b43184c75908e)) (q (w 0x12541ce8a5d0392 0x13b46198c89098e 0x1814321854502d6 0xe943d589fd14da) (w 0x14e430f8ba70c72 0x1a1c45088ad07ee 0x1a2444b86851156 0x2f743648469115e))) (q (q (w 0x17a42ab855f1052 0x22bc34288ab0bea 0x290c4fe8c229903 0x18e45d187ab079a) (w 0x2e9e23483f7174e 0x2c460fa8b1109e1 0x2c42611cb73108d 0x1e2429f85a1090a)) (q (w 0x2c463b187651492 0x1d5c1c784ad1865 0x1e1c2ce83cd183a 0x25dc1d28c291492) (w 0x32045d386231622 0x1a24450889708d2 0x229c2f486870d0a 0x22bc29c88671136)))))) (q (q (q (q (q (w 0x57c28288ad07ee 0x188e0ae8b4b114a 0x31ac1d1862f0d91 0x19d45d88bdd1712) (w 0x228445588970ce6 0x1a1c34286890d52 0x22a42ab855f1052 0x22740af8539115e)) (q (w 0x188c0ae8b4b114a 0x2e9e4fe8c289697 0x11a42d08b110f0a 0x225c18a880903fa) (w 0x1ac434386891142 0x141445683f7115e 0x188c0ae88a502be 0x117c4de46239696))) (q (q (w 0x2c946198bad074a 0x17a431086871142 0x22a45df8ad30366 0x22b41fb8539115e) (w 0x31c40ae815f0a0a 0x22bc60288b30c46 0x22846358a968a0b 0x14e445788a90d0e)) (q (w 0x574311815f113a 0x14164578c050a0a 0x3ca19dc4890675 0x73c0a48145057e) (w 0x40c099884702e6 0x40c0998b8e81e7 0x73e0c08c2c828b 0x1bc451683d101e5)))) (q (q (q (w 0xc36684f70d72 0x121431f8489091a 0x14fc1d2801d009a 0x28a4224844b1682) (w 0x1e1c37e8a4313fa 0x229c2ce878f0f0a 0x22842ae88671136 0x22bc34488970d0e)) (q (w 0xd2c63740f389f2 0x191429e86b9065e 0xfdc43388a70c7e 0x73c2a042bf87f2) (w 0x22bc3448897057e 0x1e144fe878f0dc2 0x15742ce87871452 0x226428284f902be))) (q (q (w 0x225c23480f306d2 0x107429088090d12 0x22bc34388a11906 0x14140ae889d1152) (w 0x2cf43f340f382be 0x161c21f83710426 0x227431486c312f6 0x4cc63a41cf9152)) (q (w 0x1b5c27b860b0e46 0x134242848d0c86 0x150c29f83a5003a 0x290c4fe8a6d0892) (w 0x226c598859d0f0a 0x225c34388a110ce 0x1b1a15fc4690d12 0x155c2af882917ba))))) (q (q (q (q (w 0x73c45682bf07a3 0x13e40af86a30bea 0x225c45280f31166 0x22744548c830d12) (w 0x1a1c45085210a3a 0x73e282815d115e 0x27f427b84850a89 0x2d743c283a50206)) (q (w 0x2dcc23485a316a6 0x18a41b881fd108e 0x3cc45984f902be 0x22a46418689112e) (w 0x1484404851d113a 0x57445786871142 0x61c07f44898a0a 0x7cc0e381cb108e))) (q (q (w 0x2f745a9807703d2 0x177c5e183a51712 0x157c4148be31012 0x22a464184f90aae) (w 0xafc2908513113a 0x2284344889709f2 0x22b42de84690d0e 0x22cc0af81cf0912)) (q (w 0x141445788a501e6 0x20a203bc89d02ba 0x73e2ab855f17e2 0x2ffc36683070da9) (w 0x2d743c78105020e 0x211c5b984690b46 0x226c453837103fa 0x1a2444b84f910ce)))) (q (q (q (w 0x148440485130a3a 0x2284641862907f2 0x57428288af0d0e 0xfdc456889d1152) (w 0x3cc459815f00ee 0x7f42d14077914a 0x22bc03b8c0481e7 0x57445785051612)) (q (w 0x11a43c3859c80ef 0x57e2f58c2b1492 0xafe3468adb112d 0x15740afc15f1156) (w 0xfe61f5824b09f2 0x22843458b751155 0xfe4451849b080e 0x92c2f584c10746))) (q (q (w 0xfe6454889d07d6 0xf7c64784e50495 0x122644e89950b6e 0x228428e82bf0495) (w 0xfe424488ab0d16 0x1574222807702ba 0x228428e824b169a 0xfe424488ab0d16)) (q (w 0xafe0ae8077088a 0x1e1c2258b7f0b41 0x292421a842f0eca 0x11a41f98be50efa) (w 0x17cc62185eb1856 0x14e4222889d0b6e 0x13b21fcc8b30aba 0x14f6125850587c2))))))) (q (q (q (w 0x11a4311cb93090a 0x2a5e3358bd88de3 0x225c459855d0de1 0xafc1fc88ab0d1a) (w 0x2d9c0ae80771166 0x1dc0ae83f91156 0x29c653886b887f3 0x29c43e1c3470f85)) (q (w 0xbfc18a880903fa 0x2c265e38c7895b7 0x225c34688ab0b6e 0x1aa4358865b15b6) (w 0x5742ae83f915b7 0xfe645982bf00ee 0x310a588c49b0a79 0x1a2c45585f317e6))) (q (q (w 0x2d62592cb111142 0x313427888ab0f9e 0x11be313849b08de 0x314c5a5c4a10cb1) (w 0x91c621841314ba 0x22ac2db85e11782 0x2284347868b112e 0xfe44518b2508de)) (w 0x111444e88b3057e 0xafe03b88a502ba 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,80274013634694),(15,127242025229758921382625287),(43,770203506942501000),(59,16241770575),(73,932340789974671393),(75,113810124980367),(77,1103514963975757970),(103,2219312481621981479795329780832748983434424481427839533090),(105,127242468005662085500534803),(117,133605763907758),(121,1585320401054597145),(162,86446129026652080552804378),(165,1040449725516660871),(174,16644423759),(175,330793511121333723531868464797492552859727),(206,990912328639144083),(209,981886983952629915),(210,8412728724089973891266),(212,12987291541094615679056),(217,123708749971630),(231,76473228844061388218015835),(237,8080457616942011752509),(238,1878069771875614780),(269,873790146729820294),(270,873792345753075846),(271,873796743799586950),(272,124804368777350),(274,220458792681506),(275,873791246241448070),(276,873793445264703622),(277,873797843311214726),(284,107214464712872),(292,819750800968704134),(293,1094503916161794222),(294,1035927981128999046),(295,1035927981531652230),(304,163831125205002),(305,163834346430474),(313,1062978718233223343),(315,986403780672577675),(316,837765199746654346),(317,1053944578930204810),(318,1053944579064422538),(336,4206308038458818846738),(344,837769598330101906),(345,1089971177462849682),(346,1089973376486105234),(351,1135036313747439695),(355,128150416794022560659816468),(399,136351858475160),(400,2974017),(402,1139547610761887957),(403,7343088963674035323827095184318523),(413,2332724719933924086383570313297926),(414,4462672396132733200143786464370720),(423,589385676459486513866859748682248730394649),(428,1139547609687875765),(455,14499591248083033849922),(469,16617114724944771795730637837180223498),(470,12027736550504451858438),(481,963883583378350214),(482,1035941177416278150),(483,69521130771167260737863874),(488,76473560885451966210875483),(493,124523196739434889154707464),(510,1139539913509396685),(511,12175256455500821782538),(522,1053962173398221003),(523,981897982156300426),(524,1053955576194228362),(525,1053962173263995018),(547,1508756458811572298),(562,12986944725439193096224),(567,623995230714351888642562777262),(580,73450914556265487559934126),(583,12470512451469814947858),(593,1089990970954121427),(594,981902380739747986),(595,1089988771796639890),(596,1089990970819895442),(597,1089990970954113170),(605,37783211921963461326110746),(615,121508719665298),(633,8966176086145489240238),(642,1049457474863251657),(664,95667712958497),(666,9187573047126564462797),(670,73450914560760840715911342),(677,66196474086762586370695314),(710,1135030266232520860),(711,3023201),(716,623996742166823858302160109778),(722,205065629892642),(730,194621209362531),(732,128658297348290),(733,16242229475),(734,133056612294850),(735,15705358563),(736,1621361843598311496),(750,307042076882518961542083969090),(757,1094505017351143598),(759,63777589276682334312816728),(760,13724918087124272185396),(763,66499000721093871629738118),(764,1121530462063894697),(765,128108541313192),(766,136355079848104),(768,76171514204266814009647305),(772,1271289496079248854074750662761721150151606306),(779,1860055372762202186),(785,330793511445864661124492257111503895486544),(786,1657393389329055821),(787,8966108532151884112046),(792,130307833036972),(793,138554371571884),(795,1711436584052203580),(798,127008761233513),(803,1657452764366463056),(816,7707625170971151912696707281289250),(818,118211795427475),(827,1117027414004367540),(828,1135041812513849524),(829,1135043461982617780),(840,15053083658781287170102),(850,9187582057624823603383),(870,14351864145614343323654),(871,8486466158039661658246),(872,14499438098204019736582),(873,14647012050793696149510),(874,213311967100962),(875,14942159955973048975366),(876,15089733908562725388294),(877,224856839192610),(878,3481969),(879,3514655),(880,3547451),(881,9298217483321558556876),(882,216060746170402),(883,3350793),(884,3318029),(885,3186959),(887,1121523315238314134),(888,330793511445864661124492257111503895486543),(892,3449113),(893,3514649),(894,3547417),(896,3416349),(897,3514653),(898,3547421),(899,571994192429384540482069487754),(903,1121530462063755417),(904,3547423),(905,14757935753601934344246),(906,14462787848422581518390),(907,309520072618131505943558086726),(908,3187015),(909,222108060123170),(910,990912324880752787),(911,16644423795),(912,7932883665451578638470),(914,3350827),(915,1135043461982617785),(916,3219811),(917,3383607),(919,1040450275608510671),(920,3416379),(923,3121467),(924,3350845),(925,711649014735487006),(931,3547457),(932,12987070831177098764368),(933,13097638698481107927106),(934,1393954484870104966915274561697691217997496394),(935,175934276075552),(936,14942313105852063088706),(937,15052993570294320398402),(938,1035908187906162790),(941,1089951383434608754),(942,2028463814962558657141726528421898),(944,37783175023967314756722717),(946,3481935),(947,3514703),(949,702641815480746012),(950,2312442308819152052944432278290450),(951,1116972981198831736),(953,2892119),(954,37782879880570134554337340),(956,133056142303399),(957,2842911),(959,1026940026280878283),(961,136355885326525),(965,1058469622188753101),(966,1441220604195176480),(968,26296350451642499535708185),(969,65288783422205408773849233),(974,136351858475181),(975,3416427),(976,3481963),(979,1058439931279917086),(980,11585118278274758623261),(984,837771247530205330),(985,139104060407989),(988,111230510578571596191703120),(992,9187311815255815209132),(993,100616991907901),(994,37783211994004011390222362),(995,68915929865480813025755282),(996,3449209),(997,8412710713539151020189),(998,123709018079325),(999,968374536876777610),(1001,6420029937636218462235),(1002,1441184320109936669),(1006,837771247731761298),(1010,783712103176822811),(1015,133605831188693),(1043,73753441132045579415355603),(1058,133605831123122),(1076,1508723469435748366),(1078,819735405792378934),(1080,837749804301860922),(1081,23879015370781403396653070),(1083,927821796849270862),(1085,963869287847886934),(1087,981864992377716826),(1089,1008886590141939808),(1091,1292583126337929242),(1094,1914098568290648138),(1096,10552321323360592281614),(1098,1134987379708313724),(1149,1053962173263995023),(1210,1094495120471548102),(1211,1504255607157899334),(1212,100954456531801670307889222),(1213,1026942225639678146),(1214,113813011112078),(1215,16644882614),(1216,3383583),(1217,2629919),(1218,1445673074652561430),(1219,114912858316974),(1220,1711436585058926652),(1221,10551947470165694996502),(1222,932357836364718222),(1223,932357836364963985),(1224,136354878718048),(1225,8264979067335235330075),(1226,1094503917638443206),(1227,8412692696941886718105),(1228,1585320401054597151),(1229,1589788262728417302),(1230,1589788262728384526),(1231,3383611),(1232,240188176272918680973104005151),(1233,76473561155699288189870284),(1234,8634058125577939419334),(1235,15436464249),(1236,126458870571104),(1237,1711502556964552764),(1238,1058466873409683663),(1239,9150625517433353994438),(1240,128655075254378),(1241,1094495670428688586),(1242,936862535235330183),(1243,851278747542053002),(1244,68916778559838786648817806),(1245,128658296479850),(1246,3984965138268276998214),(1247,8412670175645416308881),(1248,136354878406714),(1249,136354475982944),(1250,68916704736828746720551047),(1251,10551947470165694996494),(1252,10551974509357457203214),(1253,16644751534),(1254,16644489303),(1255,16644751542),(1256,123154966257695),(1257,8965991420966902775942),(1258,1058470721632542810),(1259,118211527385238),(1260,10551974489564368805902),(1261,9150125523854927757336),(1262,139104596893867),(1263,2629947),(1264,37782510797050629058805791),(1265,68917073743779359821660314),(1266,1044962122311065775),(1267,1139547611231568050),(1268,3121505),(1269,963850593868234838),(1270,14362722419),(1271,3514721),(1272,2892097),(1273,1445708812874547232),(1274,69823399119540917132550219),(1275,1292586425543950368),(1276,3121473),(1277,542271843057589384330219454556),(1278,3383643),(1279,2892123),(1280,2842939),(1281,2580767),(1282,707150362641645626),(1283,3121499),(1284,30226244885683271100694562),(1285,68917073748282960456048834),(1286,76472970819351584162988192),(1287,1040449725382910154),(1288,9335079445721964413122),(1289,1139531116141191322),(1290,139103590367388),(1291,878304192523108507),(1292,623989790031627763300548591777),(1293,14765744323),(1294,1414228693312036890),(1295,136353267761230),(1296,117659959279646),(1297,1117010367546572857),(1298,138550679928919),(1299,9335079443522806939842),(1300,3416445),(1301,8412710711340798976150),(1302,14315123807345938333762),(1303,16980418748),(1304,136353804435486),(1305,123709622239385),(1306,136351656951838),(1307,1139547611231617208),(1308,16309330098),(1309,14430003350),(1310,136354475720800),(1311,1139547611231699122),(1312,1094504467595583658),(1313,3383631),(1314,2892111),(1315,29319698112943135964528654),(1316,3416411),(1317,1139547611231748312),(1318,16644489390),(1319,62871780463815627174445190),(1320,4612208495364770857040),(1321,990912328639307915),(1322,1044962120432017583),(1323,138548934582331),(1324,1089973374874959933),(1325,138550143320125),(1326,95667310641286),(1327,16309330130),(1328,8670987641972487217325),(1329,1013428677710037149),(1330,16711983288),(1331,1117010367009792089),(1332,129206173802669),(1333,123159598211216),(1334,3383659),(1335,1040445877024571527),(1336,4612208486565724749856),(1337,3121515),(1338,65289669010057027776749704),(1339,7932883661052659376161),(1340,113812742193233),(1341,1445688469694595098),(1342,2213875032012842336282),(1343,2028448957264014187361744988487686),(1344,30225580694789332557447174),(1345,936862532081139847),(1346,1711502556964683836),(1347,1711436585663029308),(1348,9298167940976341516444),(1349,136349642858551),(1350,1445688469694529562),(1351,2213875032012305465370),(1352,990912328639144095),(1353,1711436585663029340),(1354,1630371791766306890),(1355,1121529912375042229),(1356,129207784136843),(1357,1711436585662906397),(1358,1711498158918238268),(1359,1058466322848465038),(1360,129207784038539),(1361,76472970792326687528386754),(1362,186373932220450),(1363,68917073721256414755258518),(1364,139102985756733),(1365,14698438810),(1366,136905573990505),(1367,27808651527870649867649046),(1368,972895730905194646),(1369,1013428127551529110),(1370,68917073721254765286482070),(1371,1094495120404332698),(1372,1040449725315760270),(1373,68916704772862492213305538),(1374,68917073748282960657318082),(1375,118211594215559),(1376,8412710712439907877058),(1377,4612172457219889520669),(1378,9039931536143424225474),(1379,8412728726839155589314),(1380,968389382498336903),(1381,1711502556964675676),(1382,9187505493132019597506),(1383,8412692695292619317442),(1384,8412710709141372993730),(1385,76171514204269013838266580),(1386,75264635318071910108684488),(1387,851282596168302748),(1388,8412728729038447247554),(1389,5050921701201310794859317203574876),(1390,106696891032385978261798992),(1391,833265998635532440),(1392,9187577553475574890696),(1393,1139544861848600780),(1394,247607957310063223078268256262),(1395,8966158070098450620623),(1396,8302007728900605739158),(1397,9298280542513307254996),(1398,123709555318944),(1399,136905573728361),(1400,123709823721632),(1401,139104060407869),(1402,1094495120471548054),(1403,4612208486017445355549),(1404,1139539913039519898),(1405,8523328116589763641482),(1406,1094498968963555482),(1407,1058466322915647686),(1408,1139544861244612796),(1409,136905573990569),(1410,118211594494102),(1411,995408227322675336),(1412,75264192600716640590938286),(1413,76473561196233334103621835),(1414,4929167816411778635369229192519702),(1415,120410617782426),(1416,73450914560762490050502830),(1417,157783945576480),(1418,12765561280205473407007),(1419,1094498968359362743),(1420,104576695564619044209549341),(1421,27808651491856696322809878),(1422,134156726853715),(1423,127007620407462),(1424,1099011915513651410),(1425,1292566082363932698),(1427,1121520016703504534),(1428,70730278001252019864174786),(1429,1441220603993653277),(1430,1441205211099496473),(1431,37782916774058281973399612),(1432,3579082729849184927758),(1433,76171366630316974051852488),(1434,8412728726838417309849),(1435,104576031414278396255133725),(1436,1292586425275514912),(1437,10551803340134145040406),(1438,62871522074282909435568268),(1439,1040449725517127830),(1440,12765709902292852490266),(1441,114363102093451),(1442,1562802403186245664),(1443,29319845736440270149648410),(1444,1094475326778884154),(1445,1094498968963268755),(1446,1094492921112412250),(1447,69521204589670402503540930),(1448,1589814654229102662),(1450,1860111447922401354),(1451,118210788769875),(1452,12215238759),(1453,1040449725315334227),(1454,29319698112917294823981078),(1455,1657384043480358991),(1456,95667981393953),(1457,61057026490673648194666635),(1458,1585320401054588960),(1459,14362722407),(1460,198468560125986),(1461,1914154644591697994),(1462,14362722359),(1463,1873550777474809888),(1464,12215238777),(1465,76473265854643675301404699),(1466,1094504467595583690),(1467,15436464215),(1468,95668115611681),(1469,1585320401323024416),(1470,1044962122311196807),(1472,932340790109265950),(1473,3514715),(1474,86445870880336824852799510),(1475,15436791982),(1476,98967724851368),(1477,113811131588747),(1478,1562802403186180128),(1480,73450914385104509913620614),(1482,569520428081687583222958457026),(1483,827010747474814531909936873551),(1484,1139544311555875029),(1485,118761685926023),(1486,114363102478471),(1487,614085967264501865862003212471),(1488,123708816728209),(1489,3984965147614998364240),(1490,184175446261840),(1491,8377462175544309315155265434804298),(1492,123709823778849),(1493,134156727500883),(1494,1121520017039089872),(1495,134156726722611),(1497,75262458349997606109372470),(1498,1135036313882042570),(1499,130307229155533),(1500,76171477315282266889027794),(1501,1139547611231781084),(1502,9298226495469085360330),(1504,70126220951341723301773506),(1505,1121523315976364201),(1506,55314776151206683164213330),(1508,1121529913046130869),(1509,136903694680181),(1510,9187311810302442152023),(1511,8966104026352293486731),(1512,12215238743),(1513,1099011914909294775),(1514,4612231013362102378576),(1515,1040455772629418119),(1517,129758143275051),(1518,1139514621251879069),(1519,616563661100750440629039333570),(1520,118761685827607),(1521,1139547610493149365),(1522,71335294344911141176180930),(1523,7674777890848391307297),(1524,1139544312227045589),(1525,9003074053146342563931),(1526,129758144512075),(1527,914326391666892934),(1528,1139539913106366621),(1530,8117553799512282800302),(1531,65894353330339971014951115),(1532,986383986577334406),(1533,1878069771875745852),(1534,1657393389530579024),(1536,9335174026261874516172),(1537,9039467605451709579344),(1538,15436464243),(1539,15975443367817631907869),(1540,76473745627640875865252014),(1541,12765709898993713274909),(1542,9335174032306101125288),(1543,9335169527061367455956),(1544,544757697290793403921059741836),(1545,968389378673074311),(1546,12765628834750780817487),(1547,453138646230680643231938117706),(1548,1139544311555596466),(1549,1271281327640704917867956602189496477681205282),(1550,827042477460455760500823244872),(1551,118761684885575),(1552,1932097572630626384),(1553,76473265854643679798190107),(1554,972895731106177177),(1555,9335079443521531822237),(1557,7018315433057865028918591479316571),(1559,100616991678497),(1560,12987332082287355068496),(1561,8929206035155875692742),(1562,1558361475721682970),(1563,7932883670400454828183),(1564,1121523315976626377),(1565,972895730301067417),(1566,972895730300870809),(1567,1040450275608436886),(1568,1139544311555612853),(1569,9298253517067185111214),(1570,1040450275608510665),(1571,1715924790516842528),(1572,37783211944482009621430304),(1573,3579082729847909711904),(1574,8966176092743297286318),(1575,69823804916390293650161802),(1576,8080457604843490779166),(1577,601709892007898259261230530698),(1578,127008761258150),(1579,3579064710502537543712),(1580,1135043461982617789),(1581,601710194387062244390360170690),(1582,1040450275608019079),(1583,29319845686869884500394006),(1584,8929215044004330766538),(1585,123709085524142),(1586,1013430876934578350),(1587,777500098112323837167787278395),(1588,8929206035155875668169),(1589,8929264583050610270409),(1590,1117016417210278062),(1591,3911160132179350274058),(1592,15101239470),(1593,1040450275608092807),(1595,37782916796570231252451357),(1596,8560329705972183711912),(1597,1585386372356243488),(1598,1026940026213769419),(1599,9187523510829668040878),(1601,9187505488733838868674),(1602,71032730754029767500349595),(1603,1121523315976511686),(1604,1040450275608289415),(1605,990912328638898323),(1606,76473302905787504613982402),(1607,70126220951343373106135234),(1608,9187505488733100589209),(1609,616564265785070718623065587886),(1610,623997044472097264001439473880),(1612,1139539913106604205),(1613,972895730301083831),(1614,66499000721095520897179782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x92c2f58beb02bd 0x2d1a0afc4f907d6 0x7f42c388990fca 0x1b145f5848506ba) (w 0x92c4048b891776 0x14845f183130c52 0x228444b8c830a3a 0x1aac455868b0d1a)) (q (w 0x227427c815f0912 0x57e33384451152 0x2a5c5c481cf0de1 0x22940af8b030d52) (w 0x316c5dd43f98cce 0x122644e85f30bd6 0x1a3445083f9112d 0x1aa424488ab0d16))) (q (q (w 0x2294222853902be 0x289c5dd415f8cce 0x22a444e85eb07f3 0x14744ca8b868913) (w 0x2e1a378c3df07d6 0x1bc43548b110be6 0x199c0af88a30912 0x57e0ae8077057e)) (q (w 0x219c44d84691835 0x1bc63108ba2857f 0x2c962f487e588d2 0x2d4e03b863b057d) (w 0x16742e886170f09 0x13545a984690fca 0x157427c88ad07ee 0x11a431086088ba3)))) (q (q (q (w 0x1744450868b0aba 0x18ec433889b1166 0x57c45688a500ee 0x17d41e845d189f2) (w 0x305a15fc8ab057e 0x225c328848508d2 0x22742e7868d0b72 0x182627c88ad07ee)) (q (w 0x185e1bc89f10b45 0x1b1c1a0846903fa 0x1aac5a982ff0aae 0x14844048609057e) (w 0x22b41fb863b09aa 0x1dc0ae866709f2 0x25dc26e853e857f 0x16743c28a4313fa))) (q (q (w 0x17d41e8860988d2 0x18225a9c68b1156 0x228445683f709f2 0x22940af85d1057e) (w 0x2e1e14286c696ff 0x2e245bf855717d6 0x2d4c3558be30626 0xafc450868f112e)) (q (w 0x1dc27c85d10cce 0x22b41fb88a502ba 0x290c5d342bf82be 0x188431c87ab0ba3) (w 0x2dfe2ae83f708d2 0x14fa5c7c5e9115a 0x1f443a689fd095e 0x2b7435a85d30b3a))))) (q (q (q (q (w 0x11a43108b7f0e2e 0x196c26a855d07ee 0x57403b863b0d52 0x1d364598b8f115a) (w 0x25da5bfc5d10f09 0x182426c84d7088e 0x22cc2ae874d1142 0x1b12223c8ad07ee)) (q (w 0xde431c83410c3e 0x1e3c3c487470dba 0xc5440481fd0b42 0x2f745b0460985fe) (w 0x1eac5aa87ee8e9b 0x187c21e86390746 0x16843a686c70d8a 0x1a3445585f316fe))) (q (q (w 0x22742348609112e 0x2c0c35683f71152 0x1dc33386a90bd2 0x182622388ad02ba) (w 0x22843478bb316a5 0x1ab458183d10c12 0xafc22386670d52 0x22940ae807707ee)) (q (w 0x170215fc15f115a 0x173c1c6c5f1071a 0x1b942dc87bb0f32 0x196c1628651044a) (w 0x1e1c51486b50d76 0x11a431087e50b3a 0x4240e944478c76 0x10f4219854c8c13)))) (q (q (q (w 0x219c453844696a7 0x57427c88ad0d26 0x2d5603b849b113a 0x22cc5b0c5751775) (w 0x126c6418b5316aa 0x1dc0ae88a9113a 0x14cc1e485c096ab 0x1aac37283150f32)) (q (w 0x1ad435d865b058a 0x167426087871452 0x11a431087e5088e 0x229c44e84f90d26) (w 0x1a3c44b807710ce 0x228434588b3164a 0x13e415f88a316aa 0x574452815f115a))) (q (q (w 0x11a430f8ba2888f 0x17a41f58a271776 0x1f9627c88a9113a 0x2dc05e81e10425) (w 0x25ec14383ed0fce 0x1b1c3628a270af2 0x1e3c3a383790682 0x20245c481fd0b3e)) (q (w 0x1aac17f83150626 0x111c33387e517c6 0x2d54450868f112e 0x22940ae88a9113a) (w 0x1dc15f88a302be 0x40c27b41e189f2 0x5ac27c833d16ba 0x211c0f984690aa2)))))) (q (q (q (q (q (w 0x14842a888090316 0x1d2c2da433d8936 0x18844de8a95074e 0x154c0c581a8874f) (w 0x29b44f783a707e6 0x17a431c87ab0f6a 0x13e431d889b114e 0x228434585650ac6)) (q (w 0x155c2b38829067a 0x1dc15f88a303c2 0x1884452846902ba 0x185a0d4c15f115a) (w 0x202444c81fd068e 0x195417f83150556 0x111e0ae80770d56 0x91c17e864b1925))) (q (q (w 0x63c2998a5d0246 0x2ca42a883970326 0x48e3538669113a 0x111a30bc1930385) (w 0x225c27c84450246 0x228434588ab0d1e 0x155c2b38829067a 0x57c15f88a303c2)) (q (w 0x2294234815d00ee 0xfec13041238352 0xde454a8607068e 0x1e142da874714da) (w 0x168c39287950f1e 0xf240fe87530ea2 0xbfc18a88090a66 0x13e431d889b114e)))) (q (q (q (w 0x225c34585650ac6 0x20a419e88a10d1e 0x228c0f085570ace 0x11a40ae8077057e) (w 0x57c4568621114a 0x1aac3248c8e84c3 0x227409184c104c2 0x228434588ab088a)) (q (w 0x155c2b38829067a 0x1dc15f88a303c2 0x22cc0d488a502ba 0x126c5a98c828247) (w 0x7ec4f785a28353 0x11a43dc88290f6a 0x98627c85f517ba 0x9845f187c10d55))) (q (q (w 0x1a3c34588971156 0x1b1c14281a91142 0x155c09186671776 0x574454889d03c2) (w 0x1dc15f88a3114a 0x19443108c028247 0xf845a784690bae 0x22b4222889d0bd2)) (q (w 0x78627685571166 0x2fe441481ef108d 0x290c5cb8ab70326 0x168435a8a770fa2) (w 0x155c3548add0cb6 0x126c2788b9b0c4e 0x986459862108d2 0x98219ec4370745))))) (q (q (q (q (w 0x22b4313849b03c2 0x202418a86ac83c3 0x2c9452885010cb6 0x98631084690bd2) (w 0xe9c1f985570a99 0x226c45382610aca 0x1eac53680770c76 0x18e43da89ef0e92)) (q (w 0x57423485e90c42 0x202428080f287f7 0x76c2a940f3862a 0x20a4356865b0d6e) (w 0x28a413085570ace 0x1ed44f780f30f5a 0x11a42f486210c72 0xe8c20e83a707e6))) (q (q (w 0x27bc3a483fb092e 0x18e43d587b514da 0x17a42f984690c42 0x226c45388a9113a) (w 0x22ac03b815d0c76 0x1d1c3e1837883b7 0x3cc404878f03fa 0x1ac40ae82ff062a)) (q (w 0x1a3c44b81db08d2 0x1dc0f088a10d16 0x3ce45688b302ba 0x189c24d8505144d) (w 0x2eea0edc8a9113a 0x17cc5c48a27170e 0x1a2c44b88ab152e 0x2c0c0ed88a10d1e)))) (q (q (q (w 0x48c07986670d52 0x22740af82bf1146 0x22940ae80771152 0x48e2348bfc81e7) (w 0x57e64181a916c1 0x6a65c483170a61 0x22845d68a190b5d 0x19420edcc710d16)) (q (w 0x14e40ed41e1904e 0x17cc45583e7072e 0x1dc07980eb0a52 0x25d45b3426182ba) (w 0x22ac1f082611146 0x3cc07585290be6 0x30e2130c15d00ee 0x318c0ed42bf8b6e))) (q (q (w 0xafc4558529072e 0x574079807701d6 0x22ac2db8c7e83b7 0x14a40ed88a10d16) (w 0x57403b80f301d6 0x27f453680ce83b7 0x1ad42e987d11486 0x18841fb871714a2)) (q (w 0x219c44d81db115a 0x1aa432d88b30c76 0x1dc075852904c2 0x33e451815d01e6) (w 0x7a40edca5b14e1 0x25d42b783dd0b5e 0x1aa432d88b30c4e 0x3ac29486b105fe))))))) (q (q (q (q (q (q (w 0x225c2db86a4874f 0x2284345868f1156 0x14a435886a9074e 0x27ec32c43a781d6) (w 0x2e6c1da85550b72 0x126c3138975172e 0x7a453843fb913a 0x1b942d78351088f)) (q (w 0x17043cc87e708fa 0x290c1fd88a10d16 0x188452886b50fa2 0x219c45383a7115a) (w 0x196c45983c90d26 0x98435882ff0d52 0x57403b80eb0a52 0x76a067c0f3019e))) (q (q (w 0x1f9c2d781e9041a 0x196c45980cf08be 0x98435882ff0d52 0x1dc07980eb0a52) (w 0x155c63240cf82ba 0x1dc0758529019e 0x1e02067c15d01e6 0x211c0b98541069e)) (q (w 0x219c44d88a70266 0x160c41481e905fe 0x20242d3856d1146 0x16bc1f084f502a2) (w 0x199c35686a907ce 0x3cc0758529019e 0x12145ac815d00ee 0x1aa42f988ab0a7a)))) (q (q (q (w 0x1dc07585290cce 0x2d9c06780f302ba 0x199c35485f31156 0x57403b80eb0a52) (w 0x2d620edc0cf01e6 0x76c2dc865305d2 0x17cc45586ad113a 0x14a406786670d52)) (q (w 0x57403b80f301d6 0x1aa41f385a70aae 0x3ac29480cf0cce 0x1de0ae807701e6) (w 0xeec201898708a9 0x1a1445088ab1906 0x22bc454889d0d0e 0x2e02067c077113e))) (q (q (w 0x100c404845903e6 0x22a444e8c830a42 0xe8c2018be681e7 0xe74630415d8a4e) (w 0x2a520edc6e3176a 0x29b44fa853f0c86 0x1a143c288ab13fa 0x22cc45781fd0b3e)) (q (w 0x1bc2130c8a3115a 0x2024130834f88be 0x17a445984f90a42 0x22bc4f680cf115a) (w 0x22ac1a78a0e84c3 0x227464184010d0a 0x13e403b889f1152 0x22b413089ed0bd2))))) (q (q (q (q (w 0x22bc45988a5019e 0xd3e5078c0484c3 0x177a0aec52f02b9 0x27b460283a78776) (w 0x1d721fdc077113e 0xfec457405580aa 0x98444e80cf0b7a 0x98626089ac819f)) (q (w 0x283c21884330d85 0x261c1fdc6851156 0x22bc0678077113e 0x1a8c44e88a91906) (w 0x2e244bd8c988a0b 0x1794201823f141e 0xe9c1dd8be30b7a 0x1a1434488ab112e))) (q (q (w 0x22744548c83115e 0x1dc44f85050a63 0x33e45789ed019e 0x141603e80971121) (w 0xe8a29ec40118c1 0x22453545d38806 0x16f4208845508ba 0x1f3c35682f30bce)) (q (w 0xeec61984f5098a 0x228445588970e5e 0x227434386850d12 0xa0413c42f3915e) (w 0x192e39088468c87 0x1a961de89b509e9 0x1a9e1cc867315c1 0x3022378c08908b9)))) (q (q (q (w 0x30dc2f347178986 0xeec1d385f509ea 0x23c0448a5c8e43 0x1d3431586c48e4b) (w 0x24c22d47498352 0x227c29c82f28e97 0x16823aec0cf00ee 0x7f422f807d133a)) (q (w 0x2024423845508ba 0x40c0938133081e 0x322424e84f514ba 0x22ac44b872f0776) (w 0x1a1c34286891142 0x1f9a3d6c077113e 0x1ee622e87b58e4a 0x14f23e0cc010745))) (q (q (w 0xf9c354453d873a 0x289c19283a28fcb 0x1d743d688a2864b 0x33e06788af114a) (w 0x283c3528bef08b5 0x75c423475d8776 0x76e20681da8f5b 0x154a413c16b0a09)) (q (w 0x75c32548918f96 0x121427b8103004e 0x1e1438889fd0a7e 0x20240fe859f0f1e) (w 0x100c208807d132e 0xeec507845b07e6 0x1dc44f88a9113a 0x38427a464b89f2)))))) (q (q (q (q (q (w 0x1d7639783bb0eba 0x1f408181e50f59 0xe8c3148c0e8f5b 0xe641d78c32930f) (w 0x17602e8458933b 0x9824dac4110c3a 0xec422a42618992 0x227c325875c937b)) (q (w 0x1a9452e464b80ee 0x127441349fb936a 0x286620689ad0aa6 0x154c2a5c0e50a95) (w 0x26ba528c40d135a 0x4b459f4a5b87d6 0xe8c52e82490922 0xfac200840f0052))) (q (q (w 0x22743ae8a0f08b6 0x2a5e12983bb1152 0x3a256ec3e7135d 0x197435c40f781ee) (w 0x14fc53b8b56964b 0x115422d83f300be 0x22bc067871e94ef 0x2d561cc858a819f)) (q (w 0x2d5e15f85eb1855 0x32c5b0c2b90541 0xd1c4c589a106f2 0xdc45e28899108e) (w 0x22ac346889706d2 0x1d1c31d88a716ae 0x1e144fe878f0e22 0x126c28e824a9343)))) (q (q (q (w 0x2684451446f88de 0x33c45988a508de 0x31345ab8b4c9343 0x17be2f784f096af) (w 0x225c40481270a42 0x268434688a303fa 0x22945ab88ab08de 0x26863c289fd019e)) (q (w 0x12141258c530cb1 0x103420888a30a7e 0x225c2db8c4307e6 0x2dfe345868f1156) (w 0x1dc44f89a11142 0x26863c289fd019e 0x228c44b81270bdd 0x22ac452846f0d1a))) (q (q (w 0x2e061f984588bdf 0x3cc404875d0bdd 0x1dc44f80cf03fa 0x16743f3845f0b3e) (w 0x92a079c8a51342 0x2f143a584850762 0x225c621840d1146 0x17be345868f1156)) (q (w 0x92c3a5c4990745 0x22741df83b114ba 0x17bc4504b899152 0x167422f859f01e6) (w 0x227c06788a51342 0x2c7429f40f380ee 0x1efc1c645ef952a 0xb1431c86db0f36))))) (q (q (q (q (w 0x17bc20088a2871b 0x283c3ae83f31906 0x22742e7838d08be 0x18ec43388a71152) (w 0x1e1453689fd1162 0x196c35d87890dba 0x18843c38a290d6a 0x1a3c3e188968bdf)) (q (w 0x28a435d85ef1142 0x1efe45986210f0e 0x228c44c87d30a81 0x225c242849b0556) (w 0x1a3432886531142 0x1efc45585b90d16 0x28a435a86bb0cb6 0x22743c2878713fa))) (q (q (w 0x22b43108077113e 0x148440447bf9166 0x17c23e9c1fd0eba 0x2d623dec7510f7a) (w 0x1f4c4d0c8ab185e 0x2f4258ec077113e 0x2c744508b59985e 0x1efc2cf859d08be)) (q (w 0x22c406788a501e6 0xe8c2018b7481e7 0x227415f8b990bd6 0x228a3dfc5b71152) (w 0xbd45e28c550912 0x16dc329868f112e 0x22843338b21090a 0x2c1412544898f7e)))) (q (q (q (w 0x2f140c08485028a 0x211c1b48899185e 0x2c443544b1d86e2 0x199c454889d02be) (w 0x1a3458e88969623 0x12244558b111146 0x22ac5b38077113e 0x227c3c787110912)) (q (w 0x2c0c3a4448980ee 0x117c404815d0d5a 0x12242cf859d03fa 0x1dc44f88a9113a) (w 0x2d6c29f415d8cce 0x1c4422d89f50f5a 0xeec3c289fd0f1e 0x144c3d689b88913))) (q (q (w 0x22a444e872f167e 0x10e45b947498776 0x275c24188471623 0x11743d68725012e) (w 0x122429f854107e6 0x1e144fe878f0e22 0x121424f8b4d0776 0x12263c787110e92)) (q (w 0x11dc2908ae70745 0x1f4c3f3880908e6 0x2b9e454889d03fa 0x225a244c8a50912) (w 0x126c451868d178a 0x22ac2dc8651090a 0x1dc44f889d0912 0x3cc0ae88ad0cce)))))))) (q (q (q (q (q (q (q (w 0x2c7645280cf1162 0x1b1439282870169 0x6a43a683ef093e 0x1aa45818ae10ca2) (w 0x1f9c29085b90d5a 0x7f422f88090fa6 0x2c742cf859d03d2 0x1dc44f88a9113a)) (q (w 0x22c4079815d0cce 0x262a0aec8a5019e 0xda444c8bc509be 0x1a3c44b8371108e) (w 0x289c585854c8353 0x195417486ab0be6 0xbbc355474d8cce 0x1f4e2f983b10bca))) (q (q (w 0x284c2a5c4390a95 0x1f4c51383a31776 0x6a4451874d092e 0x22a444e868f112e) (w 0x227c3c787110cce 0x6a65bb8b5900ee 0x2b0258ec36d16f1 0x2d642cf4b4d8862)) (q (w 0x3cc0ae88a10352 0x3ce06788a51162 0xc9c5d1845f13e9 0x28a435a86bb0d2a) (w 0x1e143c389fd14da 0x2dac4d7415d8c42 0x27d453b851f0efa 0x7f422f88090eba)))) (q (q (q (w 0xeec0ae859f0b3a 0x1a4c03b889f1152 0x265456e864a82bb 0x227c1dd88a90b6e) (w 0xda45b841a980ee 0x6a4456815d1132 0x33c07988b30d26 0x7f4586415d914a)) (q (w 0x4cc404840f108e 0x1dc44f81270f9e 0x2cfc0d4cb710206 0x574193c8a30936) (w 0x227c07980cf114a 0x1034621415d80ee 0x1a4c0ae89ca8c97 0x269c079415d81e6))) (q (q (w 0xfac4fd415d82ba 0x26544d7849f07ce 0xeec45485b7189a 0x14fc3e78b5a8d2b) (w 0x283c22d89f500be 0x2d2432a47cf8776 0x211c33681fd1316 0x49c0998b9f1012)) (q (w 0x1cbc59f83e50206 0x1ee24fac3bb114a 0x121424f853f07e6 0x1c444fe87cf13ea) (w 0x33c349878f0f0a 0x225c03b889f0776 0x30bc2cf47b98d06 0x229434188970f72))))) (q (q (q (q (w 0x229434a88ad064e 0x33c0ae80f30d26 0x11520aec077113e 0x13cc1d8899507ce) (w 0xc9e2db840d07fa 0x3cc349815d1395 0x22b2079c0f3134e 0x27f445885ef16ae)) (q (w 0x11ac3de415d8f0a 0x1aec35a838d058a 0x229c5bf88ad0c42 0x1dc44f88671136) (w 0x1e144fe88b30c76 0x1e1c51487890dba 0x57445084fd09f6 0x1dc44f88b30b9e))) (q (q (w 0x117c57385a082bb 0x91c44b438d8eba 0xe8c24c8a5d0d1e 0x26542f385f30496) (w 0x310c20184111712 0x92e454889d0b6e 0x211c3ed87111315 0x1f0c1b888990d76)) (q (w 0x1884618859b06d2 0x1c442008b8489e7 0x17cc42387db0746 0x1ac41b886bb0cd2) (w 0x22a444e87c30d5a 0x168422f8077113e 0xc5427988a3185e 0x202434784db112e)))) (q (q (q (w 0x13e41c688a10a02 0x22cc3108077113e 0xe34450824b115a 0x227c27c88b102ba) (w 0x188c56d415d80ee 0x13ce2d285f08497 0x228445984f90495 0x22ac34688970d16)) (q (w 0x12dc279424b9162 0x188435d86b5058a 0x219c453824b115a 0x1e1c51488b30c76) (w 0x28a43e186368497 0x225c459824b0f0e 0x1942125c8ab0d1a 0x126c45685b91596))) (q (q (w 0x228412588a308de 0x22cc458889d0d16 0x33c079815d1156 0x92e3c38a29114a) (w 0x1162162c3e108a9 0x11be3928a5d0822 0x12de24f812d09e1 0x117c352846f0fcd)) (q (w 0x1942279cc2f0b42 0x1696249859b8cd2 0x116422d84051575 0x1a943f38a5d0e4a) (w 0x227461785a108be 0x13cc2dc85a51152 0x1a2c44b88a1096e 0x22c427c889d0d1a)))))) (q (q (q (q (q (w 0xecc23744f39156 0x11be392847708b6 0x227c0ae824b09e5 0x3cc06788a500ee) (w 0x225c64d88a082bb 0x2b84346868b07c2 0x1aa435688a91156 0x7842618bba8497)) (q (w 0x1efc1938b210bd6 0x92c33385f30b6e 0x1aa403b889f0497 0x13e4067815d0cce) (w 0xe32279c8b101e6 0x229403b889f0912 0x57445880f309f2 0xe3627988ad019e))) (q (q (w 0x194c44b82ed09e9 0x2b842dc868d07c2 0x2f34450838d1156 0x1ab445288a9113a) (w 0x33c0ae86670d52 0x13cc45880f309f2 0x225c1dd8c3a819f 0x202433f86831156)) (q (w 0x1a4c0aeca670a1a 0x3cc03b889f09f2 0x2632067c0cf114a 0x11bc39283a30806) (w 0x3ce3f388a9113a 0x13c21c6c40308a9 0x100c1e3446f893e 0x23ec22d43c7872e)))) (q (q (q (w 0xac2244c3bb141e 0x46c27b44f38596 0x17be22d8725093e 0x1aa2311c43115a1) (w 0x130438b46378be6 0x22ac2db865103c2 0x22844e5868b0cce 0x1ee614a86528e2f)) (q (w 0x1f0e31c858f0b45 0x179c2f48a9708be 0x28623e7c3bb074e 0xef43c7845d0e22) (w 0x103422f85f70b46 0x159c414855714a2 0x2294067855d1146 0x22aa433c077113e))) (q (q (w 0x16f434286210f9e 0x227c44e8867115a 0x33c2ae88a300ee 0x1b8a3e7c8af114a) (w 0x9c62e85bb190a 0x17dc0ca83bd08ba 0xe8a2fbc40d0aa6 0x179c1f3802d193a)) (q (w 0xe9c5fa875d09ea 0x16f434288ab0776 0x22743e784f90bee 0x159c41485571152) (w 0x33c459855d1146 0x22bc03b889f114a 0x1c941df845c8f9f 0x3940c98a6b14ba))))) (q (q (q (q (w 0x76c2a98c610b76 0x76e52889ad081a 0x1f3e45787cf13d9 0x22c4564813516e1) (w 0x10040c78c8314ba 0x126c2a68a530aa2 0x155c454889d0c4e 0x1dc44f85671052)) (q (w 0x22cc2ae88a30f9e 0x2dda433c8a5019e 0x1f3c03b889f0c96 0x33c459855d1146) (w 0x192e43388a1114a 0x10042508c4f0745 0x154c2a88afd081e 0x2f5a44cc8a9113a))) (q (q (w 0x64c0c78a5d048e 0x91c2f248999132 0xe8c52e85f30766 0x103c20084970942) (w 0x22a444e85530aa2 0x141453c85a28767 0x1e943d1871113de 0x141247dc077113e)) (q (w 0x2e7422e845f1672 0xefc47d8a9507e6 0x5ac0c9818f14ba 0x225c44c85b30766) (w 0x272c345868f1156 0x228c2b388290aae 0x229406788b30aba 0x22843e78077113e)))) (q (q (q (w 0x192e32588ad10ce 0x191a47dc4a11915 0x74c2f2870d0dba 0x297442383bf048e) (w 0x5ac0c9818b115a 0x225c44c83b30b6e 0x1a2c34784db1156 0x299c03b889f11f6)) (q (w 0x219c450864b0b2e 0x159c45188290f9e 0x155c45288b30aba 0x10e41fd4597819e) (w 0x1a8c2fa8bdd0d96 0x22ac17985311906 0x227433e86851162 0x12a2179c8af1152))) (q (q (w 0x38439743fb8982 0x2cfa298c3bb09ea 0x2282323c0e501ba 0x1dc44f82f385e6) (w 0x157c41485970aae 0x192e45280cf1146 0x1ac23e7ca5b0bbd 0xf42433c5f50632)) (q (w 0x192a0e7c1cf181a 0x3172325c8af0d0e 0x2604013878518f6 0x117402d8a1914ba) (w 0x103422f849d0aa6 0x155c4528a51135a 0x1dc44f83bb019e 0x5ac0a282489133))))))) (q (q (q (q (q (q (w 0x22b62a88b3f157e 0x1004509882708b9 0x22b4248849d0746 0x209e1dd88a9113a) (w 0x284c52e805b08b9 0x13d41d1802d0802 0x168c27c8bf50a62 0xf9c41389810f0a)) (q (w 0x179c54b825308be 0xeec44c85bd074e 0x155c45288a9113a 0x227c2cb864b019e) (w 0x192e45789ed00ee 0xe8a413c3b1190d 0x192c60248998872 0x1efc34a464b915e))) (q (q (w 0x192c03b889f0e2e 0x17e42f546958b2e 0x22c43338bbb039e 0x228c2ab87170cfe) (w 0x165c32586951156 0x29320e7c8a5019e 0x51659f8749028a 0x116c3b680bf0e49)) (q (w 0x168c22f846d0fce 0x14ec0a289810f0a 0x18ec44d88a7090a 0x33c2ac855b0c96) (w 0x227c1dd84d5114a 0x19b4585414580ee 0x13b43d6845d1372 0xeec454889d167e)))) (q (q (q (w 0x141404b8c228bd7 0x283c22d83970866 0x1a561dd88a30912 0x92445886490bf1) (w 0xf9c58f8683074e 0x106c1d18897000a 0x22741f9842f182e 0x117c24988a31152)) (q (w 0x211c58883a28e2f 0x1eb4282809713ae 0x127c34a871708ba 0x22a444e85eb0926) (w 0x14da04bc3bb1146 0xe5c1ce84331776 0x12243ae8a0f0bde 0x1e142d1845f0fce))) (q (q (w 0xeec0a280971302 0x155c4528077113e 0x192c0e788a3019e 0xc4c35540978b2e) (w 0x199c44b83d10bea 0x51645089cb0d1e 0x192c06788a5012e 0x115204bc8a30b2e)) (q (w 0xe8c27284390866 0xf4432885f91606 0x22c45cc86671776 0x2274345867f1142) (w 0x22ac2dc85571152 0x1dc44f889d012e 0x229406785970c96 0xf4204bc8a3039e))))) (q (q (q (q (w 0x22c20e7c6671606 0x1dc44f81cf02ba 0x33c451864b0b2e 0x25e04b84f9114a) (w 0x211c22d845f16b9 0x40c52e8131004e 0x5ac1dd8b3f0c8e 0xebc0d484f682bb)) (q (w 0x5742dc8b990a6e 0x26b44588401132e 0x57c2a68a530aa2 0x2274313849b09f2) (w 0x33c2ab88a51152 0x227c04b85970c96 0x152c3e0415d80ee 0x225c1d987d30e9a))) (q (q (w 0x272c34786671776 0xc9c45088a9113a 0x165c0ae80cf0aae 0x1dc44f80970c96) (w 0x25e0ae88a116ee 0x22c445085210e41 0x17da0aec67d0d0e 0x3ca0d4c1db04c2)) (q (w 0x26b40ed81a9093a 0x3cc2de815c81e7 0x159c4148557113a 0x228c04b81fd1012) (w 0x227c45280cf0aba 0x301445988af00ee 0x103c57d40f3915e 0x2db20aec45908b6)))) (q (q (q (w 0x294c2288a5d138a 0x11dc1d184970a9a 0x1c9444b815d08e6 0x22a444e87e7185e) (w 0x23ec04b81fd1012 0x228c2ab85671052 0x3cc45280cf0aba 0x5764598077113e)) (q (w 0x103c52e83bd16cd 0x23ec3da845908b6 0x228c2b3882901e6 0x33c2ab88b30aba) (w 0x22ac03b889f114a 0x62c5bc415d82ba 0x11dc1d184970aa2 0x22a444e87e708e6))) (q (q (w 0x159c41480f3012e 0x15744518077113e 0x33c2ab88a51166 0x1a1c17940f382ba) (w 0x265c61e415d915e 0x73e03580b88353 0x155c03b815d113d 0x228c2af882901e6)) (q (w 0x29320aec8a5019e 0x26840a28c2f15ce 0x33c07988a5012e 0x228c0ae8077113e) (w 0x4642078a5c81e7 0x62c0f38c510aa6 0x30bc0f4837503ea 0x227c0fe8809163a)))))) (q (q (q (q (q (w 0x33c2ab80f300ee 0x25c04988a5012e 0x20a403b889f114a 0x24e452809703f6) (w 0x2e845668ac71395 0x227c63881a50b5e 0x83444e88a900ee 0x127c27640978126)) (q (w 0x267445040cf875e 0x16f2079c63b0d0e 0xe5c4d784550806 0x25e04b87e6828b) (w 0x6944d383bb0289 0x1dc44f809318e2 0x2b1c458889d1152 0x227445480930a32))) (q (q (w 0xd3a0a2c9ed0c76 0x169c04b85910862 0x22a463881a5028a 0x1dc44f8093113a) (w 0x62e500832c82bb 0x13b20aec15d13d9 0x6941d784550a8e 0x22a403b889f18e2)) (q (w 0x24c2b581b3113a 0x5142d389ed0367 0x22744548c71034a 0x24c0ae8077113e) (w 0x76e2948c6c82bb 0x31c40d285910b4e 0x22744548077113e 0x22bc0758397012e)))) (q (q (q (w 0x3aa04bc09302ba 0x57445781db83b6 0x6cc04b42618126 0x31c40d282610b4e) (w 0x1dc44f889d1152 0xbbc2f240978126 0x17cc44b83b10d62 0x1a2c4e5868f1156)) (q (w 0x98404b81b39142 0x24c0ae88af01d6 0x318204bc077113e 0x57656685190ad6) (w 0x98624d83af09d9 0x22ba177ca11130d 0x3cc5084145828a 0x6940a285a7115e))) (q (q (w 0x227c44e88a918e2 0x3ce04b809300ee 0x1aa20a2c09303b6 0x51407986670496) (w 0x92e04b8077113e 0x272c33f875d1155 0x6940a2824b1162 0x24c44e88a918e2)) (q (w 0x6ca125c077113e 0xe5c12589a5075e 0x6940a280f301d6 0x227c44e88a918e2) (w 0x2c02079c09300ee 0x18c411982850cee 0x5162b68acd181e 0x514200815d0e3d))))) (q (q (q (q (w 0x15b452888af0b4e 0x31c40d2809701e6 0x227c049889d1152 0x15b42d381db00ee) (w 0x31c40d2809701e6 0x227403b889f0126 0x19d435640779152 0x25e0848b1a8127)) (q (w 0x16bc2d685291421 0x51633786c481e7 0x2b320aec7670f45 0x5dc2a041b388e2) (w 0x92e2db89ae83b7 0x86a179c2330c65 0x225a189c02d01c2 0xeec4bf40918122))) (q (q (w 0x2d9445d4327939e 0xece23488ba869f 0x13d21e8c18710d9 0xc2446644778a36) (w 0x152e2db861c8a0b 0x165e22e84730835 0x26e22dcc34d0d75 0x2b241de84f50982)) (q (w 0xf460c483d08bd7 0x17be28683091895 0x17de0bc817d0db1 0xd441bc82c10d71) (w 0x5ec0bf86d68c4f 0x16042be83a282f7 0xd0c18383788c8f 0x1a56201898e8c97)))) (q (q (q (w 0x2314009800f10d9 0x225c04a87e88e2f 0x1c5e00487168e3f 0x194231ec5b30c79) (w 0x16dc390c4cb0982 0x1d3604c845c8e93 0x1b1a3aec4c10949 0xdcc44b47678596)) (q (w 0x1de631d87788f5b 0x15323dac4c91579 0x106a3dfc55301ca 0x27fc29f47d3885e) (w 0x1c5a414c59f0fcf 0x6340e24717918a 0x35c0e540f981f2 0xfbc59e40d7838e))) (q (q (w 0x93244ec0bd04b2 0x16dc5de489f84a6 0xfac1d148a596ea 0x21b44e98b4a914f) (w 0x19ac32948a99172 0x1a7c35a48ab854e 0x3745a1886c8d3f 0x22c60b981d4915b)) (q (w 0x284c459c3b10745 0x26365138550930f 0x2b824d0cc950d51 0xa4a4d3cad31666) (w 0x26be1b2822d049a 0x272e276831309e9 0x27b61d184c90aa1 0xcf24fac0df043d))))))))) (q (q (q (q (q (q (q (q (w 0xcf62aa85530986 0xb3c15849fb87ba 0x286632c86511427 0x13d23e9c7d308b5) (w 0xf12526c45b18fa 0x294627b84f107be 0x196252dc49b0cb1 0x297624d8651059e)) (q (w 0x126c52e82b10cb1 0x27b658789ec94bb 0x922533c4190a9d 0x29de2ef85e704a6) (w 0xef456484c109e9 0x2a5e1da8a7694f3 0x190e30e86430c25 0x2af62788b0513d9))) (q (q (w 0x1162565c3bb0bcd 0xe8a4fdc45d13f6 0xeec53b4ad1876a 0x1b1421e858a95a7) (w 0x13e43544adb8d8e 0xe9c4aa4add8cb6 0x2cfa1d3c5c70b92 0x29361dd8ab9149a)) (q (w 0x13d2573c3bb0bc9 0xc6a57dc3eb07c2 0x2c063568b0305a2 0x2c16014802b0bcd) (w 0x13dc27883b513d9 0x4a44f549ed9476 0x117c5c04129825e 0xa5c1a58328825f)))) (q (q (q (w 0x185431587c68697 0x1f7416485c90672 0x2c2e3568b030d52 0x172c2a38c8303c1) (w 0xcc430a861d0d8e 0x19441c486530672 0x229c3554b0d8cce 0x229e15887dd046e)) (q (w 0x39c1c48b0b161a 0x2c2e33386530ca2 0xb2c30d83350561 0x18a436186c50862) (w 0x18ac1ae86c4866b 0x1f7416485c90f8e 0x186e3568b030d52 0xcd430d87211615))) (q (q (w 0x194c328838901ce 0x8b431943358cce 0xfac355831b0c37 0x18542e58c910746) (w 0xcd445383391156 0x194c32880e70712 0x10cc30e48a78e42 0x13941e14b0b8c2a)) (q (w 0x1413a89b514ee 0x1fcc34787e8961b 0x9405b83c11623 0x87412285e7160a) (w 0xac411982790712 0x17ec58680e70672 0x8bc1cb84390882 0x39c58583390562))))) (q (q (q (q (w 0xa2c2f385fa960b 0x102c0f0827909ca 0x1aac5828613080e 0xac43ee822f0466) (w 0x229c1cb8b0b0672 0x1c84329865101ce 0x2c1623487f0914f 0x167a3e1c4690f85)) (q (w 0x1a3c4914b0d8ace 0xdac03b4b1d917e 0x194407387dd1667 0x229e45386ad0ca6) (w 0x216c004800f0e75 0x58a5a4c85b0026 0xbac18e4b4b89f2 0xf0a18ec2510592))) (q (q (w 0x16dc2f34b5798aa 0x2d6e2db85e096b3 0x58a5b3c4c30949 0x10f4318403b8076) (w 0x1b0a5b5c6c70d8a 0x18ac30a4b6d970e 0x1e5c2da4b7184d2 0xfdc2244b738db6)) (q (w 0x2de61fb844a96ef 0x10625bfc49f14a1 0x2dea20cc555161e 0x16425c0c9fd0f0a) (w 0x1b125c2c5ab15da 0x196c5d54b878cce 0xe5c1cc85909713 0x2e4e310885e971f)))) (q (q (q (w 0x2e5e2788b9b026d 0x2e8e23d847d0745 0x162a5d3c2811691 0x309c21b8a11144e) (w 0x64c2a94bab899a 0x21225d9c4131763 0x214c518868f062a 0x1c843f785a6977b)) (q (w 0x2f1601f8162977f 0x2eae3628bab0d91 0x6825e3c5d709d9 0xfdc42a4bcd80c6) (w 0x2f661fb854297a3 0xf125eec1950aa1 0x2f8e2548c33000e 0xba43568c830eb9))) (q (q (w 0x10cc453865301ce 0x2f4c453475d8c1a 0xdbc4234bd38b6e 0x2fae2ae885497cf) (w 0x2fbe1f583df1329 0x8f4158800d0c85 0x19ac5c88b49047e 0x16dc42786510cb2)) (q (w 0x2fd611e884697e7 0x2fd42f04bf99692 0x16dc3358b490bea 0x16dc21c89b497eb) (w 0x2d224dac41116ea 0x229419a82a31786 0x39c39d8411136a 0xefc2db8bf50ca6)))))) (q (q (q (q (q (w 0x1cec201874a936b 0x26d4140826f16ea 0xec41df885b109e 0xe8c24c873a8e97) (w 0x1d2c30e8b0b0822 0xefc2db885b109e 0x17d42f0474b8762 0x18b45f98b49136b)) (q (w 0xe8c585840316ea 0x1d2c32886690cd6 0xefc2db885b109e 0x9d4423462d8762) (w 0x20925fac61d0e97 0x2b0c14382850392 0x2ff6432861f0c66 0x8b413485fd18f1))) (q (q (w 0xeec3168a3097ff 0x30061568a348c5b 0x300e116836f04f1 0x78433782b10bfa) (w 0x105c1ce87071772 0xee41e08bc110b6 0x18b40328c010e76 0x211a383c5b7109e)) (q (w 0x300c602cb4904d2 0x125c32886710562 0xee438384070746 0x216c4278c010e76) (w 0x1e9a338c0650b6e 0x1292338c6710646 0x1cea383c3c3000e 0x1c1a3d3c3c1093e)))) (q (q (q (w 0x1cea600c3a3080e 0xe5c1dc8be50942 0x196442287a71802 0x213c30780650ce2) (w 0x19c631685b710b6 0x2fdc25084130e75 0xb3c3158bf897cb 0x2f9432886591772)) (q (w 0xe641da83b918aa 0x2c2c30a862d10b6 0xf0a5fbc5b70ce2 0x1c07180df13da) (w 0x2f0411685fc93db 0x27b439d83c10c66 0x104c24b86510cda 0xe8c42286150c5a))) (q (q (w 0x216c3388b0b17ee 0x31e24f6c5b7109e 0x2ff4425836b0556 0x21143f786150bfa) (w 0x213c42d8b0b0746 0x1944268861b0b6e 0x18c1e184931732 0x27b442a8417000a)) (q (w 0x18545858bf70746 0x216c42783f30ce2 0x2292268c62d0b6e 0x186e2db839d1732) (w 0x19c62db84d117e9 0x1e9c30d8c8d1771 0x2dd42db885b109e 0x13463388a3109a2))))) (q (q (q (q (w 0x28c230dc0b70fc5 0x2292268c4d1076a 0x18b41cb83b917ca 0x2e9a338c4d10cd2) (w 0x2f045858b750bea 0x1e9c33883a31802 0x18b42db885b109e 0x19c6268866b0cd2)) (q (w 0x17d42f0803117e5 0x16dc5ba82811692 0x2e4413c49ed89a2 0x17d42f08031047a) (w 0x13442db884f1692 0x20946038768974f 0x36442b81c912ee 0xf0c39d8bad01c6))) (q (q (w 0x72614a8851074a 0x7240038be70561 0x2e9c13f826d1096 0x10bc218843510aa) (w 0x2c2c4f683f3080e 0x18b442d884f0746 0x1964268866b0cd2 0x1a3c42441c98b6e)) (q (w 0x214c39d82ad04db 0x19640e483b50772 0x72643285b70ce2 0x16dc32982a304d9) (w 0x190c3a48c0084db 0xac4174836f0d5a 0x16dc328865301ce 0x19c415588a68ce3)))) (q (q (q (w 0x214c39d83b904da 0x194432987a701ce 0x16dc42d884f0392 0x29020e4c4d10c5a) (w 0x2f0c5a4862b13ba 0x199c19a86530546 0x1d74328426d8b6e 0x1874209885b109e)) (q (w 0x9b40e4826f0c2a 0x186a1dcc5b709a2 0x19a41d183dd07c6 0x187458580590772) (w 0xa8c5e18b4904de 0x724550885b109e 0xee62db84d104da 0x17cc338c36b1611))) (q (q (w 0x2e4458583a307be 0x213c334866b0562 0x3400285b710b6 0xee4268826d0392) (w 0x13442db83b9114e 0xe8c1da8be48773 0x216c427861d1616 0x9b40e480050c5a)) (q (w 0xee4422865909a2 0x9b40e4874b0b6e 0xe5c45241c989a2 0x194c335866f0bfa) (w 0x9bc53b8b490546 0x94c002806504ea 0x7244ca85b70bce 0x39c122873a84df))))))) (q (q (q (q (q (q (w 0x22ac328865304f2 0xda413c42a38cd6 0x8cc1518a350486 0x9bc0e485b70bce) (w 0x16dc2f38253180a 0x186a137c1c9132a 0x91439d8aa100b2 0x17f41f383ef108e)) (q (w 0x26542f3825304da 0x16dc137861d0392 0x90c1b582b084db 0x194c151c8470466) (w 0x94c2fe83990cf6 0x8cc0e489950bce 0x18541368b0b0c66 0x21121dcc5b704de))) (q (q (w 0xee42f983a30546 0x265442d884f0c66 0x2c2c30a81c90bce 0x9b613685b704de) (w 0xa8e1cc86690495 0x2ee41dcc5f30745 0x19445a4862b0546 0x216c42780e70552)) (q (w 0x7244ca85e704a6 0x16dc1378b0b0c2a 0x18ac33d426d84da 0x19bc31942a39692) (w 0xe8c2f982a30466 0x2c2c1368653108a 0x179c129826f0c2a 0x213c2db81c9132a)))) (q (q (q (w 0xbec27a41c990b6 0x11e404a845884db 0xa8e1f385fc84df 0xbee27f8503102d) (w 0xbec4108501129d 0x2494286881285f7 0x193407382b489a3 0xe7424042b5859e)) (q (w 0x134449844ff8732 0xfdc4b642fb85f6 0x13b41f08b4e89a3 0x140e2df86588a03) (w 0xe742bd86310d95 0x18b61f480448c37 0x194406f82f71425 0x2114390849309e2))) (q (q (w 0x18c60e4886085ef 0x19fc33e866f90ba 0x18260f586088d97 0x1d2e27683e10d61) (w 0x1d761b483711095 0x1f8a022c3e30089 0x18a436447a793a2 0x22ae2b789e2908f)) (q (w 0x5a24e8cac70b5d 0x10e456249ed81f6 0xf944bd8bab0d8e 0x1ed628b87b49427) (w 0x2c2608c811d10d9 0x110403983650d91 0xe5c1ce85329693 0x16f61c585bc9723))))) (q (q (q (q (w 0x1c92189c3890625 0x4cc0944725812a 0x2d361c38b4c8253 0x2c22311c3890c45) (w 0xd5c07c411f823e 0x1f1e00987c681f3 0x1d2a584c3e518d1 0x2c4e2474b8a3a)) (q (w 0x2ca650d8b28938b 0x1db25d3ca5f1771 0xe84353476d8702 0x1ef62e287bc8d4f) (w 0x261a19ecaab0679 0x2c2f54987870a 0x2af651d8abc8bd7 0x29203ac0751691))) (q (q (w 0x105a051c0a3000a 0x296309861500ca 0x26723e3c2390f8d 0xd343b0499d8a3a) (w 0x17be0fe85ee8ec3 0x20a03ac43f00e9 0x194a369c6d30dda 0x304a376c8450cf6)) (q (w 0xd4c5384b49804e 0x16dc5be83c29773 0x176c44f43c3932a 0x27bc2cf489f8062) (w 0x194140827a96fb 0xfdc561427b8c1e 0x2f962e580a49787 0x26225f3c3c509e9)))) (q (q (q (w 0x19625f9c7871452 0x31542fe4bf5890a 0x19413c4bf78bc2 0x17025fcc6150c26) (w 0xb643554b6996d2 0x27404c873a97fb 0x185458586329803 0x3c009876e9807)) (q (w 0x179a602c95f0012 0x4a451d4b5796ae 0x4da094c00b13d6 0x281c35c4c0781ba) (w 0x1e2606cc0b1813 0x160456340798882 0x3c0098220981f 0x86a609c5c70012))) (q (q (w 0x131433c4c178026 0x269e26689a68cf3 0xb162fd83e70589 0x187c31082731191) (w 0x308e24d86509837 0x2dea614c49b1735 0x41c36c4bf397e6 0x30b60ca85529857)) (q (w 0x9da617c3531311 0xf7c56042778826 0x2b0627884f71476 0x2e262a08b890d71) (w 0x2184618c1c910bd 0x1840328ab6986f 0x310e5d187de987b 0x2ee2626c3731011)))))) (q (q (q (q (q (w 0x313e32d82ff03d2 0x314600980090439 0x1aaa629c171106d 0xfdc49a4c618cce) (w 0x6046294c639226 0x31961fb8b1a98a7 0x204a634c68d12c9 0x220a636c1150212)) (q (w 0x31d600780130012 0x31ee0bb81811049 0x31b4405810b1179 0x1fde0f987f68217) (w 0x1d5263ac94718e9 0x255400780130012 0x2af624d8abc98fb 0x31fe1f083eb12e9))) (q (q (w 0x32061ee83e512e9 0x37c10f840f0a01 0x30a44ba86550bae 0xe8c5a684cd0fde) (w 0x2aac55e8ab718fe 0x321624d8551161e 0x1b6a643c1710c11 0x27d42784c8d8686)) (q (w 0xc0c0f88378991f 0xc5c18781369927 0x24ba187c00d000a 0x1aa264ac6890d1e) (w 0x2cd264bc5cd0b92 0x24a441a858111e2 0x341584c9b8a36 0x206c0f8885c993b)))) (q (q (q (w 0xe241ca8ba6993f 0x15846064ca18716 0xaac32a4c0d86a6 0x1bde4c086f68557) (w 0x1fca651c6811245 0x32960f4845f0172 0x1892653c7471659 0xb043de446b88d6)) (q (w 0x1adc1bc85650ac6 0x1d4a160c6211312 0x1ee2312c5650ac6 0x104c30e47b98cb6) (w 0x119628484649953 0x197632e866316e5 0x168a331c24517ad 0xf5e236863907ae))) (q (q (w 0x3292236c69f0b39 0x1ac0e0469f80fa 0x329604a87f297af 0x1a3464a85b71255) (w 0x676250819c9957 0x1efa047c08f14dd 0x1d641d64cad881a 0x10345ce4caf8db2)) (q (w 0x1f6434e8b7c9963 0x312a5bec6b914e2 0x2df65be86990d2e 0x24b445e8cab0ca5) (w 0x5f60be86cc9897 0x26d2659c52d0d59 0x32d62db89b5847a 0x32d465bc68d1255))))) (q (q (q (q (w 0x312c4e7866b10f6 0x32544968269117a 0xf5c1604269917a 0x1d1c4f787ab0fa2) (w 0x181c3d287a314da 0x23bc0fa82c18c42 0x82c4f14c4b84ba 0x5c42ab8923106a)) (q (w 0x2624409816b0302 0x1b843e88c93065a 0x181c3d28a6d0e8e 0x1a0c62589250c42) (w 0x23c449486530b66 0x9744298347117a 0x1e9631d88d704d2 0x29b41a58b730c0d))) (q (q (w 0x1adc3ed87d10dc2 0x1e9432d868d0c42 0xd1c45e8879124e 0x18ec46b826904ba) (w 0xd2e03081a084d3 0x9a645e82691929 0xde4224869f089d 0x1d1c52183a505fe)) (q (w 0xa1c48789950d62 0x2fbc2f987db0fa2 0xe8c35b887b104e 0x196c335861f07e6) (w 0x185430e8845196a 0x32ac49588a71616 0x23c449489cf0d1a 0x113e4968347117a)))) (q (q (q (w 0x22f2303c4790b5d 0x113e227869f992a 0x16bc2d5857d1745 0x278e5d08b350f4b) (w 0x152625ccb71179 0xf5c2b285630aba 0x18844c48a950582 0x18ec49388ef088a)) (q (w 0x2b744cc405583ea 0x48c23486b70bd2 0x2a1432942c18c42 0x243c02a85b30c42) (w 0x28a436e89ef0582 0x1cfc3a1874514da 0xde44e786830e7a 0x15645e892503ea))) (q (q (w 0xb942ab8ba91315 0x267c4fe832b0a82 0x1f32160c1811302 0x1f441bc898903d2) (w 0xb061a382c10e7a 0x5ac296810b03a5 0xfcc2ab85530b4e 0x29b45148a951312)) (q (w 0xde439e873f1302 0x16bc64d88128f9b 0x7a40f881ed0b5a 0x22f416089230f9a) (w 0x2ab2160c9cf068e 0x1b745d186390a46 0x24a41bc87430fe6 0x117c310834711e2)))))))) (q (q (q (q (q (q (w 0x1fcc4f188348f9b 0x7c40f68813150b 0x24a416087cd03d2 0x16cc24289cf11e2) (w 0xe8a160c6530caa 0x16c405e8581007e 0x20d443d8ba300e2 0x7b451988670fe6)) (q (w 0x324c1bc881303d2 0x19ac35b87db0e8e 0x1884160865b0cd2 0x23c44948055139e) (w 0x1564298347117a 0x1f0c4878ca51371 0x17a42eb84f90a4e 0x24a432986ab0d5a))) (q (q (w 0x2a52160c1f511e2 0x2d7c23585b507fe 0x1345b487970ebe 0x75c0e983d70db6) (w 0x29b436e89ef1316 0x1f443eb87d90e22 0xb0432d86b70fb6 0x24940fa82e30c42)) (q (w 0x18ec1a38879124e 0xc0418282ff0b9e 0x16ba160c3031026 0x1fcc5d183ff841e) (w 0xb0429686ad0cd2 0xbfc51183031026 0x23c44948c4b00aa 0x1562278853117a)))) (q (q (q (w 0x3252160c20f0fe5 0x235c45e826900aa 0x7b4542892480ab 0x23c449481e903ea) (w 0x2a1a134c1f11026 0x27bc5bd444f8cb6 0x149e1bc874508d7 0x1d7e32c88450949)) (q (w 0x150a02ac37300a9 0x12ea3cbc6bb0c06 0x1ef225dc4850cb6 0xa5c20f84af07a6) (w 0x150435c85a10b3e 0x28a43c2832b1682 0x1c244c087311492 0x29245c447cd8aba))) (q (q (w 0x12fc3de4a859452 0x6bc35c842707a6 0x159c2cf86bb0b42 0x1ef610487f2884f) (w 0x4e2160c2c11249 0xb240b289ed0046 0x1fca166c2a9059a 0x2a1e478892913c6)) (q (w 0xa4a556c1130d99 0x1f411d8add84ba 0x267c0eb82e70652 0x324c39e89810e56) (w 0x22f4409810b0606 0xb02173c3470477 0xde41828301084e 0x1c0c4f7873d0fa2))))) (q (q (q (q (w 0x5c41958735133e 0x7a417387bd106a 0x15414a88bd11de 0x235c31d8853068e) (w 0xc1604086cc8583 0x262c39e82e306f1 0xcac3e6899f0e57 0x1ef634183470302)) (q (w 0x23ec0b1803f0f95 0xb3415880df01b2 0xac23e6c8f11252 0x23ec0e381c305ae) (w 0x14bc64887cb00e6 0x23c449487f30f9a 0x18ec3de8923139e 0x22f402a829510a6))) (q (q (w 0x2ca3e6c8ef11ae 0x23401a8c9100e6 0xac44f587f3059a 0x23c449480e30326) (w 0x1ef449187cd00aa 0xa5445e88ef139e 0x235c160863b00aa 0x1b7c39547bd90a6)) (q (w 0x6041958735133e 0x109a395c8531246 0x27bc39e87d10c4e 0xcac39a899f0e06) (w 0x1a0c41a81710ace 0xa5445e88ef0f7a 0x18ec429834700aa 0x155c4d5442791ae)))) (q (q (q (w 0x288c29685ab0d5a 0x1cf43e8837905fe 0x20d40b8832b133e 0xa542138925150e) (w 0x235c429834700aa 0xfc32344278582 0x36403881630386 0xac443d80df01c6)) (q (w 0x28cc49582cd10ce 0x1fcc41a89cf0d1a 0x109c0fa81ed124a 0x15445e88f11252) (w 0xb9a160c2c110a6 0x235c160881303e2 0x32544298055052a 0x29fa02ac373117a))) (q (q (w 0x12fc060801b07a6 0x168435c84290096 0x6bc0ea81d30b3e 0x1b7c4f787d10362) (w 0xcac39a899f0e06 0xb061a681710ace 0xb360c0855d18bd 0xb9e1b0836310f5)) (q (w 0x1b1c1e9c667139d 0x1543dec933084f 0x21ee5c389ce8f9b 0x26ae02a83d31265) (w 0xb444e78a330d59 0x2a1e361828506ca 0x24c633386831261 0x18244c0873d1925)))))) (q (w 0x24b25b4c34502e2 0x16cc1f9860d0c0a 0x154c4914b898c3e 0xcaa5d4c16b0302) (w 0x2ea40e9899f05ca 0x1cf44c08a6d1712 0x194c361834106f2 0x326e42988bd07a6)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,80274013634694),(15,127242025229758921382625287),(29,65289410570967669760229511),(34,896308694488260742),(42,7896044233145682206806),(43,770203506942501000),(46,936862535503929483),(58,9334975841487306236045),(59,174),(60,1067447680156934282),(71,1040445877024596103),(72,819742553087795254),(73,1139547609419415733),(75,227808473021290068920909422617),(77,1103514963975757970),(81,927837191354318991),(82,8707921672962785788108),(103,8966090515553747280019),(105,127242468005662085500534803),(107,8117414157133615882380),(117,133605763907758),(121,76473745596118426715701408),(123,64383048328715367900954771),(124,8117409665079062012051),(133,963870386016215063),(143,716156463526002742),(145,13577366647034503503951),(148,7195054434899507363926),(151,113808983597131),(162,1139544312226742453),(165,1040449725516660871),(174,2974031),(175,626472924476817990714052501698),(189,122407096840658888262115334),(190,963137300016918435382201303046),(197,1562782060006162458),(206,1094495670428459155),(209,981886983952629915),(210,8412728724089973891266),(212,68916704736828746720600217),(217,75264044999737504878420162),(228,1094503917570736158),(231,7674566196924947480715),(237,12765561280206010277917),(238,1878069771875614780),(240,9003105606939157643476),(269,873790146729820294),(270,873792345753075846),(271,873796743799586950),(272,124804368777350),(274,220458792681506),(275,873791246241448070),(276,873793445264703622),(277,873797843311214726),(284,107214464712872),(285,35560540719119320308332678480199417887),(292,819750800968704134),(293,74962366992199753001402566),(294,1035927981128999046),(295,1035927981531652230),(304,8966104026902922125513),(305,163834346430474),(308,117653515804703),(310,972895730301067431),(311,1013423729169260689),(313,1062978718233223343),(315,1058466323049701515),(316,837765199746654346),(317,130305752514731),(318,1053944579064422538),(336,4206308038458818846738),(337,136355079921832),(341,1099011913835569335),(344,837769598330101906),(345,1089971177462849682),(346,134704335896755),(351,9187573052624927908041),(352,20771215915279992755492794126762762269),(354,1049465170907709608),(355,128150416794022560659816468),(358,309514329630138465305336471574),(371,9335016375532414804054),(375,5132063721132041249219137427275970),(377,138554371571893),(379,1094498968695120058),(381,1117015867252736089),(386,963141229284086599958348816394),(391,9187311814154826997899),(393,116009685147786),(398,136351858450599),(399,136351858475160),(400,2974017),(402,626472924218563573681246240962),(403,136353335009462),(410,9335174031210683580598),(413,2332724719933924086383570313297926),(414,8412701700842472407194),(421,6862958997828122402962),(423,106393073004354200110809120),(428,1139547609687875765),(454,1058460275534569670),(455,14499591248083033849922),(467,125908511481958),(469,16617114724944771795730637837180223498),(470,12027736550504451858438),(473,927841585306673206),(476,75264229494205887253414082),(481,73450914556265487358607560),(482,1035941177416278150),(483,71032878368518053767520450),(488,6715331001493094449206),(489,1139545412208345270),(491,13578388964699202461728),(493,124523196739434889154707464),(508,626472924476854024459007885506),(509,1089990971155439762),(510,1139539913509396685),(511,1013428677374058641),(522,1053962173398221003),(523,981897982156300426),(524,8634062630277010899082),(525,1053962173263995018),(531,9335146996967126040758),(547,5940414605465745850424),(551,1711502556964675644),(562,12987052816778052313120),(565,1932097572630552608),(566,7708187196958688130282974519984208),(567,1094493471136465043),(571,1013428126947156118),(580,70730683825120790760251596),(583,12470512451469814947858),(593,1089990970954121427),(594,981902380739747986),(595,1089988771796639890),(596,1089990970819895442),(597,1089990970954113170),(603,1094493471136735379),(605,74054491540395679445123098),(615,121508719665298),(616,9298212923638247186507),(633,851282596369686674),(639,117112015798416),(640,70428415467721786926940354),(641,1094503367748239538),(642,1116992766971658265),(659,3579082724900107386912),(664,1040450275608486035),(666,9187573047126564462797),(670,8929215044004330725581),(677,1094503917571096746),(710,1135030266232520860),(711,3023201),(715,579421832554398342737652990090),(716,623996742166823858302160109778),(717,1121529913046376658),(722,1121529913046393045),(730,194621209362531),(732,14020088505352482938909),(733,16242229475),(734,16242262243),(735,15705358563),(736,1621361843598311496),(744,1022603762376520148484715307082),(745,71032804572534009650282690),(750,307042076882518961542083969090),(757,8412683685340961161351),(759,544988887400284185),(760,13724918087124272185396),(763,123615100291544634567647238),(764,1121530462063894697),(765,128108541313192),(766,136355079848104),(768,76171514204266814009647305),(771,1013428677307007121),(772,10551785325185745502233),(779,66499000473371151367766155),(781,76473561155699287719903404),(785,1026942225236975816),(786,123315045737123898500644930),(787,14020966716625668972576),(790,941344690761965702),(792,1058472916629209118),(793,138554371571884),(795,1121530463137759433),(798,127006881423459),(801,8670987639222433071242),(803,8412728729037172129949),(805,1441184319908610073),(814,37783396502000237628121122),(816,7707625170971151912696707281289250),(817,1040455772629491847),(818,118211795427475),(823,1058432781501906974),(824,75264192600716640590979254),(827,1117027414004367540),(828,1135041812513841332),(829,1135043461982617780),(840,15053083658781287170102),(842,1058459725644292241),(847,133055269748822),(850,972895730972352647),(851,1139547610359202005),(869,129203220455454),(870,14351864145614343323654),(871,8486466158039661658246),(872,14499438098204019736582),(873,23576488605835282509545478),(874,213311967100962),(875,14942159955973048975366),(876,15089733908562725388294),(877,224856839192610),(878,3481969),(879,3514655),(880,3547451),(881,9298217483321558556876),(882,216060746170402),(883,3350793),(884,3318029),(885,3186959),(886,9298276039463032750258),(887,1121523315238314134),(888,932356186828841099),(891,2351385),(892,3449113),(893,3514649),(894,3547417),(896,3416349),(897,3514653),(898,3547421),(899,65894353330339971014918343),(903,1121530462063755417),(904,3547423),(905,14757935753601934344246),(906,14462787848422581518390),(907,819754099772031030),(908,3187015),(909,222108060123170),(910,990912324880752787),(911,113811668459574),(912,133605831155925),(914,113809252556943),(915,1135043461982617785),(916,3219811),(917,4422095179688621280185104975937568),(919,1040450275608510671),(920,3416379),(923,3121467),(924,3350845),(925,711649014735487006),(931,3547457),(932,1094503917571219669),(933,1121514518809747640),(934,932356186829086859),(935,175934276075552),(936,14942313105852063088706),(937,15052993570294320398402),(938,1035908187906162790),(941,1089951383434608754),(942,12281397278),(943,8966135553199758000274),(944,4612203982417885093917),(946,3481935),(947,1139544860908757171),(949,702641815480746012),(950,282280555275775397087943393298),(951,1116972981198831736),(953,2892119),(954,37782879880570134554337340),(956,124807925784691),(957,2842911),(959,1026940026280878283),(961,136355885326525),(965,1058469622188753101),(966,1441220604195176480),(968,26296350451642499535708185),(969,65288783422205408773849233),(971,7708172341677700124820318760296474),(974,136351858475181),(975,3416427),(976,3481963),(978,68917073725751215135105169),(979,123155906691105),(980,11585118278274758623261),(982,12215115830),(984,837771247530205330),(985,139104060407989),(986,68917073748282960992985282),(988,133605830336563),(990,73450361072854841131237462),(991,120960977551507),(992,626472924144776597936163848386),(993,3984965147614729855008),(994,37783211994004011390222362),(995,1026919683100868776),(996,3449209),(997,8412710713539151020189),(998,601705357908826860750013587542),(999,9150625517433354133702),(1001,70730204160228680669446282),(1002,1441184320109936669),(1006,837771247731761298),(1010,1121530462131069129),(1011,1589821252104241226),(1015,133605831188693),(1019,1008885483583037465),(1043,1121523315976560841),(1044,29319845736440270149992480),(1058,133605831123122),(1059,1139539913106628796),(1075,1121523315305160857),(1076,1508723469435748366),(1078,819735405792378934),(1080,837749804301860922),(1081,23879015370781403396653070),(1083,927821796849270862),(1085,9335147005763219062966),(1087,981864992377716826),(1089,1008886590141939808),(1091,1292583126337929242),(1094,1914098568290648138),(1096,68916852301775236653883546),(1098,1134987379708313724),(1100,8744783628215627874498),(1102,8597119575042276073612),(1103,128106460790951),(1106,9298253517067185127626),(1107,9187577560622870315190),(1108,601707171482019217629267410998),(1109,68917073739262014017216666),(1110,62871780391747587306209334),(1112,10551947455322220896270),(1113,69823878752919380542677186),(1149,1094495670428213395),(1176,9335156016810763665463),(1210,1094495120471548102),(1211,1504255607157899334),(1212,100954456531801670307889222),(1213,1026942225639678146),(1214,113813011112078),(1215,16644882614),(1216,3383583),(1217,2629919),(1218,1445673074652561430),(1219,626467483757186866425871523994),(1220,1711436585058926652),(1221,10551947470165694996502),(1222,76472970792326687394119834),(1223,932357836364963985),(1224,136354878718048),(1225,8264979067335235330075),(1226,1094503917638443206),(1227,8412692696941886718105),(1228,1585320401054597151),(1229,1589788262728417302),(1230,9187568539678377894089),(1231,3383611),(1232,76171514204269013838307544),(1233,76473561155699288189870284),(1234,8634058125577939419334),(1235,5111783788315420777692592915284168),(1236,126458870571104),(1237,74055672532888446846754902),(1238,1058466873409683663),(1239,38219138714800128892264596842663231622),(1240,128655075254378),(1241,1094495670428688586),(1242,1121523315976298665),(1243,851278747542053002),(1244,68916778559838786648817806),(1245,128658296479850),(1246,1040445877025063113),(1247,8412670175645416308881),(1248,136354878406714),(1249,136354475982944),(1250,8412683683694915035271),(1251,10551947470165694996494),(1252,10551974509357457203214),(1253,7969961822627082592394),(1254,16644489303),(1255,16644751542),(1256,68917073721255315042222240),(1257,8965991420966902775942),(1258,1058470721632542810),(1259,118211527385238),(1260,10551974489564368805902),(1261,9150125523854927757336),(1262,139104596893867),(1263,2629947),(1264,37782510797050629058805791),(1265,68917073626653331433922705),(1266,1044962122311065775),(1267,1139547611231568050),(1268,3121505),(1269,963850593868234838),(1270,65288783476248604570755208),(1271,3514721),(1272,2892097),(1273,1445708812874547232),(1274,873796744135131270),(1275,1292586425543950368),(1276,3121473),(1277,68916852324294334302339214),(1278,3383643),(1279,2892123),(1280,2842939),(1281,2580767),(1282,707150362641645626),(1283,3121499),(1284,30226244885683271100694562),(1285,68917073748282960456048834),(1286,76472970819351584162988192),(1287,1040449725382910154),(1288,9335079445721964413122),(1289,9335079441323112546492),(1290,139103590367388),(1291,878304192523108507),(1292,8966135548799832473746),(1293,14765744323),(1294,1414228693312036890),(1295,136353267761230),(1296,117659959279646),(1297,1117010367546572857),(1298,138550679928919),(1299,9335079443522806939842),(1300,3416445),(1301,8412710711340798976150),(1302,14315123807345938333762),(1303,16980418748),(1304,136353804435486),(1305,123709622239385),(1306,136351656951838),(1307,1139547611231617208),(1308,16309330098),(1309,14430003350),(1310,136354475720800),(1311,1139547611231699122),(1312,1094504467595583658),(1313,3383631),(1314,2892111),(1315,29319698112943135964528654),(1316,3416411),(1317,1139547611231748312),(1318,8523422700980246069390),(1319,62871780463815627174445190),(1320,8486470663288824971398),(1321,990912328639307915),(1322,1044962120432017583),(1323,138548934582331),(1324,1089973374874959933),(1325,1094498968963571890),(1326,73450582456316567458594962),(1327,16309330130),(1328,8670987641972487217325),(1329,1013428677710037149),(1330,16711983288),(1331,579422437386256546727319519370),(1332,129206173802669),(1333,123159598211216),(1334,3383659),(1335,1040445877024571527),(1336,4612208486565724749856),(1337,3121515),(1338,65289669010057027776749704),(1339,8523413684433464967302),(1340,968391031765778567),(1341,1445688469694595098),(1342,2213875032012842336282),(1343,2028448957264014187361744988487686),(1344,30225580694789332557447174),(1345,936862532081139847),(1346,1032515441575152628765896966170),(1347,42041784831780771982724015863952015513),(1348,9298167940976341516444),(1349,136349642858551),(1350,1445688469694529562),(1351,2213875032012305465370),(1352,990912328639144095),(1353,1711436585663029340),(1354,1630371791766306890),(1355,69823804979450584575099014),(1356,129207784136843),(1357,1711436585662906397),(1358,1711498158918238268),(1359,1058466322848465038),(1360,129207784038539),(1361,76472970792326687528386754),(1362,186373932220450),(1363,68917073721256414755258518),(1364,139102985756733),(1365,14698438810),(1366,963137299869344482792256454666),(1367,27808651527870649867649046),(1368,972895730905194646),(1369,1013428127551529110),(1370,68917073721254765286482070),(1371,1094495120404332698),(1372,1040449725315760270),(1373,68916704772862492213305538),(1374,8966144560948835467414),(1375,118211594215559),(1376,8412710711340798935190),(1377,4612172457219889520669),(1378,9039931536143424225474),(1379,8412728726839155589314),(1380,968389382498336903),(1381,1040455773166624934),(1382,9187505493132019597506),(1383,8412692695292619317442),(1384,69823878766432928203858114),(1385,69823804979453883109982342),(1386,75264635318071910108684488),(1387,851282596168302748),(1388,8412728729038447247554),(1389,76473561110659443088392348),(1390,96218408665131),(1391,833265998635532440),(1392,9187577553475574890696),(1393,1139544861848600780),(1394,247607957310063223078268256262),(1395,1044962121573064870),(1396,8302007728900605739158),(1397,9298280542513307254996),(1398,123709555318944),(1399,136905573728361),(1400,123709823721632),(1401,139104060407869),(1402,1094495120471548054),(1403,4612208486017445355549),(1404,1139539913039519898),(1405,128107534688406),(1406,1094498968963555482),(1407,1058466322915647686),(1408,9187577545776375971992),(1409,136905573990569),(1410,113259362132049),(1411,995408227322675336),(1412,1089990971021205705),(1413,129207784546474),(1414,12987070831177165439005),(1415,120410617782426),(1416,14362787984),(1417,157783945576480),(1418,12765561280205473407007),(1419,1094498968359362743),(1420,104576695564619044209549341),(1421,27808651491856696322809878),(1422,119861130215514),(1423,127007620407462),(1424,1099011915513651410),(1425,1292566082363932698),(1426,14020088512500852293692),(1427,1121520016703504534),(1428,8634067138824709456076),(1429,1441220603993653277),(1430,1441205211099496473),(1431,37782916774058281973399612),(1432,3579082729849184927758),(1433,187),(1434,8412728726838417309849),(1435,104576031414278396255133725),(1436,1292586425275514912),(1437,10551803340134145040406),(1438,62871522074282909435568268),(1439,1040449725517127830),(1440,12765709902292852490266),(1441,114363102093451),(1442,1562802403186245664),(1443,29319845736440270149648410),(1444,118211594018951),(1445,5903647236803349512281),(1446,1026942225639629000),(1447,69521204589670402503540930),(1448,1589814654229102662),(1449,130306826453197),(1450,8265136760399987286172),(1451,8523413693231168536710),(1452,1094503917571063974),(1453,1094503917638443174),(1454,29319698112917294823981078),(1455,1657384043480358991),(1456,4206308040108220506130),(1457,61057026490673648194666635),(1458,1585320401054588960),(1459,995415378779332754),(1460,265742616665235481),(1461,1139544861848338604),(1462,139104597278893),(1463,1873550777474809888),(1464,1139539913509036205),(1465,4206317070949995151394),(1466,1094504467595583690),(1467,12322906976431257542726),(1468,12322906976431257542670),(1469,1585320401323024416),(1470,4612231007314788188192),(1471,73450730012249808406995078),(1472,1562802403186171936),(1473,3514715),(1474,76170628652458287555674268),(1475,1139547611231781052),(1476,13356510187286334890070),(1477,113811131588747),(1478,1562802403186180128),(1479,1135028616763613340),(1480,1008925627905581208),(1481,1053929182612791326),(1482,569520428081687583222958457026),(1483,65289927304997658451706002),(1484,1139544311555875029),(1485,118761685926023),(1486,114363102478471),(1487,614085967264501865862003212471),(1488,123708816728209),(1489,8412728724089973784721),(1490,184175446261840),(1491,9298276039463033012434),(1492,66498816195042559985442843),(1493,76473265980763713637466300),(1494,1121520017039089872),(1495,134156726722611),(1496,990912328102027403),(1497,1058466873409249419),(1498,1135036313882042570),(1499,130307229155533),(1500,4612208486565456117789),(1501,1139547611231781084),(1502,963872035687309342),(1503,1094498969366208720),(1504,70126220951341723301773506),(1505,37782916841612276182507549),(1506,65289410570967669760229521),(1507,8597223194671640666322),(1508,1121529913046130869),(1509,136903694680181),(1510,7490215850328657715346),(1511,8966104026352293486731),(1512,8043492043707663343646),(1513,9187577560622870356153),(1514,4612231013362102378576),(1515,56825417187140972093513867),(1516,12765628834750780792858),(1517,129758143275051),(1518,990912328639144093),(1519,616563661100750440629039333570),(1520,118761685827607),(1521,4908912642396202648349303235002568),(1522,8671001163217602461900),(1523,69521204589668203077222534),(1524,1139544312227045589),(1525,8043492053604476100638),(1526,129758144512075),(1527,1094503917571219657),(1528,1139539913106366621),(1529,37782879903088682245521440),(1530,133605830836307),(1531,1117019716348870822),(1532,8707921672960638042284),(1533,1878069771875745852),(1534,1121523863249158325),(1535,614089292400864661346956189867),(1536,7637740263321761865758),(1537,1135036313881641130),(1538,1116991675178483832),(1539,6715326496793754263686),(1540,1562817797959680060),(1541,12765709898993713274909),(1542,4612208486017445126173),(1543,68917073748281861346967709),(1544,544757697290793403921059741836),(1545,124806650757288),(1546,12765628834750780817487),(1547,564559297457987292910505246854),(1548,1139544311555596466),(1549,61057653792573688533327926),(1550,827042477460455760500823244872),(1551,118761684885575),(1552,1932097572630626384),(1553,1099011914909573335),(1554,972895731106177177),(1555,9335079443521531822237),(1556,1094495120471548039),(1557,1012654900665982928595003260938),(1558,990912328102273181),(1559,1711436585058926621),(1560,1094501713648107550),(1561,8929206035155875692742),(1562,1558361475721682970),(1563,1040418382992457758),(1564,1121523315976626377),(1565,972895730301067417),(1566,1094495120404078731),(1567,1040450275608436886),(1568,1139544311555612853),(1569,68917073707745065244491800),(1570,1040450275608510665),(1571,1715924790516842528),(1572,37783211944482009621430304),(1573,126458199982166),(1574,10671554584),(1575,9039737850567819231261),(1576,68915929865476964667949194),(1577,981870484633411611),(1578,127008761258150),(1579,3579064710502537543712),(1580,1135043461982617789),(1581,601710194387062244390360170690),(1582,1040450275608019079),(1583,29319845686869884500394006),(1584,1139547611231748280),(1585,8265123242997524987979),(1586,264946977058585753522872246294),(1587,777500098112323837167787278395),(1588,133056342933559),(1589,8929264583050610270409),(1590,963853886832238615),(1591,3911160132179350274058),(1592,15101239470),(1593,1040450275608092807),(1594,1008905284121591904),(1595,37782916796570231252451357),(1596,8560329705972183711912),(1597,711654509138894875),(1598,1035926881885814886),(1599,1094502817254269129),(1600,1094495120404390089),(1601,9187505488733838868674),(1602,8966167083895043580058),(1603,10551803352778528759833),(1604,1040450275608289415),(1605,990912328638898323),(1606,1842027227270045730),(1607,65289927305004256930644102),(1608,9187505488733100589209),(1609,1441184869798633497),(1610,16242098231),(1611,16711983320),(1612,1139539913106604205),(1613,2821375058632881767327470266352576082695618592),(1614,837769598330101899),(1615,1035914785915191329),(1616,138555110088899),(1617,119861129715802),(1619,1950111968992362521),(1620,1058470171944239243),(1622,1058466873409659027),(1623,2069018727022511956627962493747206),(1624,1058466322915647623),(1625,1121530462734844057),(1626,9187573052624927580329)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3244652c6290b7d 0x31843568bbb0bea 0xbfc5118667147e 0xb9c47889291936) (w 0x3845a58b469937 0x24940c08485094a 0x160c49180410caa 0x309c36081bb037e)) (q (w 0x326c2ab85790b0a 0x214c478892905ce 0x1c44172898a8083 0xf4c32a41bb8f02) (w 0x1cac0dd8541090a 0x214c4918181117a 0x1aa42f9892a837f 0x2d1c27c89cf0d1a))) (q (q (w 0x1b0645e8655090a 0x60436086bd10f5 0x309c2c18923124a 0x10421385570af2) (w 0x214c46b88f11252 0x1b0a020c0551266 0x2ea449886531712 0x1cf44c08a6d03a6)) (q (w 0x324c1a084268d83 0x22f4409810b0d82 0x1cae0d285a68d83 0x15442986c11265) (w 0x279c17d46c191ae 0x1e142a0859f090a 0x262c38489811492 0x160c49189250302)))) (q (q (q (w 0x42c36085570af2 0x24cc42988d70082 0x157c0ed404180aa 0x10cc4c7890e85f7) (w 0x17a427c8c910f86 0x273c63086ad0fe6 0x187c142836505a2 0x249447889290d86)) (q (w 0x26ac02a8933084e 0x24cc54386c6884f 0xf4c020842700aa 0x29fa213c0551266) (w 0x44c02584b90852 0x6bc2d0859f021e 0x27bc59d81d50362 0x1cfc3a289810e02))) (q (q (w 0x1ab2214c1710e7a 0xde417f8a230a5e 0x6fc51383c90852 0x24a449388ef124a) (w 0x214c45e88f110f2 0xcaa0dfc557068a 0x76c3c086e10376 0x12140df856d1246)) (q (w 0x5c41a288bd0caa 0x109c1e9855710a6 0x10441a80551266 0x2da440941bb91ae) (w 0x1040dd8853106a 0x1a7c020c8bd11ae 0x19442fa8ca48377 0x2c0c0738c611922))))) (q (q (q (q (w 0xd8417382b10632 0x273c3338bbb0d8e 0x24cc47889290d3e 0x2b5a0dfc0550376) (w 0x199c5dd86c7050a 0x24cc0df869f139e 0x24ba0ddc0550376 0x235c14a829d0082)) (q (w 0x8ec4294041917a 0x6fc1a087bc837f 0x235c02a80410376 0x6fe12282928377) (w 0x6ee45e81bb1929 0x144257841f14fd 0x167c2d0810f0226 0x262c4e38b150a82))) (q (q (w 0x1cd436f8b8313de 0xf2449281810656 0x15e461385831246 0x21e4494892711de) (w 0x8ee2ab885311e2 0x1b321e9c17114f5 0x75408781130096 0x6c436a81711676)) (q (w 0xcac39a87030dbe 0x249c47783790602 0x5c42ab88bd10f2 0x22f411d883507a6) (w 0x280458a404b90a6 0x1b340278051065e 0x74c0ea810f0226 0x249c47786d50302)))) (q (q (q (w 0x107c504404f90f2 0x15042cf85a1095e 0x26045248785162a 0x24940c0804f0e12) (w 0x309c2c189230792 0xd141a188350af2 0x24a449388ef0096 0x214c45e88f110f2)) (q (w 0x235c02081bb0aae 0xb9a020c0551266 0x28cc33387cd1606 0x160c0f88813139e) (w 0x15449981ed106a 0x214c02081f5124a 0x1061b988bd192a 0x16ac2d685251745))) (q (q (w 0x13e33386c68097 0x1461bc82df0655 0x2ab202ac17902f9 0x1604566417d821e) (w 0x22820d8c5ad0b5e 0x16dc19a40418082 0x8ee07382b08377 0x2a12173c10b10a5)) (q (w 0x1021e9c55d0302 0x27ea20fc8a106de 0x109e30e8aa100c2 0xf4e0c08a1d07a5) (w 0x143a214c3f71629 0x2d8225cc38f0eee 0x3361968329019a 0x143e16a82d10d89)))))) (q (q (q (q (q (w 0xc542f9852f0d61 0x17a422786aa8d3f 0x1b065318ba2889f 0x12a381cacd0b55) (w 0xc344f6404b841e 0xd5c1ad8716861b 0x1ef634088008eef 0x266a3e6c55d0fe9)) (q (w 0x204e5a3859f09be 0x204c26b84db155d 0x21e62ae86b89027 0x193e326864f114d) (w 0x230243dc36f00ed 0x17d42f248a18d1e 0x1a3c34588c6917b 0x13241f5853291af))) (q (q (w 0x202a299c6ad0d56 0x201a282ca8b0a0a 0x43626a810b021a 0x243e11c800f18a1) (w 0x248e33a83170d59 0x1862493ca5f12b5 0x163c5af49298826 0xfdc5a0458f96f6)) (q (w 0x1f363e688029257 0x204a497cbeb10c9 0x1cb418548138302 0x24440bb88328617) (w 0x20ac34188408e5b 0xe2c1c285de9263 0x26ae03881c6931f 0xa22504c2cf0f8d)))) (q (q (q (w 0x60445a4a238682 0x2a1e03981c294f7 0x26aa545c6730d59 0x3f40e149ab86c6) (w 0xd840e245738ae6 0xc443c94aad81f6 0x1bce37981168623 0x2604398873d00a1)) (q (w 0xd8c5c340518e12 0x1ac05a47938c56 0x1a34344866e955f 0x150c19d85408cdf) (w 0x2b5e2ae89688677 0x70a5a5c6211235 0x3f40b44b6992f6 0x24ce51289329707))) (q (q (w 0x1aaa46bc8d71895 0x2172512c3190bea 0x20ca5c4c8630cfe 0xa0c0e14ba983f6) (w 0x39c3ee4beb86ce 0x2cda073c6510ca6 0x1a243ad4c4b8abe 0x1c5c004800f0026)) (q (w 0x3186344884898a3 0x1a144634c9b90c2 0x31a44654ca58d12 0x4c3af4c69994a) (w 0x27dc4584cab8f8e 0x1a0c45f48b18abe 0x1f1c3af4cb79282 0x233c34189729973))))) (q (q (q (q (w 0x32f60f78b3a9977 0x239a337c66f1091 0x330645a8cbf8d06 0x330e0fa81fd100d) (w 0x3316405868d1035 0x32e60098c131971 0x331e2a5828116e9 0x33263f181f30fbd)) (q (w 0x20d2651cca31281 0x1aea41ac8410d02 0x28fa665c9211696 0x10c40334ccd8f8e) (w 0x23a40c08942999f 0x334e1ce853699a3 0x335609681350441 0x259633e867f12c9))) (q (q (w 0x1bc266bc68512dd 0x335c4b346f18822 0x17242ef496592ca 0x335e1dd84f492cf) (w 0x3c11c8009182d 0x13dc1ef85368473 0xe1c4dc4c1789e2 0x33661dd8ab91373)) (q (w 0x11725f0c3b517c1 0x262c41b49b99372 0x87430e4cdb9676 0x337e33f895499bb) (w 0x338649d867f1281 0x126c0cc8a5f1579 0x339633f896a99c7 0x300203cc28700f1)))) (q (q (q (w 0x17246424c01813e 0x43616e810c990b 0xf1a094c0110251 0x15ec4d143c78726) (w 0x18061cd86009347 0x177210cc2190cb9 0x8244f145c38b86 0x197655588908bbb)) (q (w 0x2b92160c1ef0581 0x540944217842e 0x224633689a28253 0x862300c3e50c01) (w 0x7bc45842198b8a 0x268e140890e9163 0x252a3dec7bd0fe5 0x5dc42147f38c42))) (q (q (w 0x23642b0882c93c7 0x339e0f58b3a95cb 0x33a63ef81eb0fc1 0xcb2675c67f12d1) (w 0x2ebc0ed4ced84ba 0x33be4cf89fd0656 0x126c3c58ac7169d 0x33c60b8832a8f17)) (q (w 0x2b1c5744cf3869a 0x2ba623d8a3b1746 0x2e9a622cc450745 0x33a43f14cf58fde) (w 0x33de12e832899d3 0x157c5bd89ff17b1 0x314c42a4cf982ee 0x5dc5ec4cfb98f6))))))) (q (q (q (q (q (q (w 0x33fe06e821c99fb 0x300a392c72508b5 0x7f44064c03843a 0x157462388789a03) (w 0x340e2348b7690f3 0x305a5ebc20917ad 0x123c08b84ad0276 0x1b6400187710dea)) (q (w 0x262c4e3801b0196 0x2d1c3c784850e22 0x45e0c085950b3e 0x6c04186eb0da9) (w 0x262c4e38b7b0686 0x1d1c388878506f2 0x6042a0878113fa 0x12b613a8ca88107))) (q (q (w 0x702375c4930ca9 0x7d441246f58412 0x7d44284b4783f6 0x34162bc85509953) (w 0x19fc683c1f510b9 0x342e0fa873a9a13 0x2f9a686c03f0169 0x2f9e25483990982)) (q (w 0x294202ec06500b9 0xd1c5be4be797ce 0xb3e16787669a1f 0x270433f8d0f12d1) (w 0x337650d8cdc8ecf 0x24ea687c2d106c9 0x2b5e33f876715ae 0x344607180e50cb1)))) (q (q (q (w 0x216a689c7ef0b11 0xd1c1e94d1583ea 0x10045664d178e62 0x29e42548ac89a33) (w 0x19b43754a79800e 0x346e02f845a8dd7 0x2a9a68ec66915a9 0x2a9e23881a50926)) (q (w 0x19625c5c0991715 0x69268fc2ad093e 0x15323fcc4790ff2 0x131c0b14d218812) (w 0xe141c384549a47 0xe241c284ec9a4b 0x1f3e4b387ce9a4f 0x2b2a4b3c3871a31))) (q (q (w 0xeec29889cb0442 0x34666908b288a63 0x21444198cf311a9 0x2ca4209854c9a43) (w 0x34ae24881a49a53 0x299e00680dd14cd 0xb9a0a5c1030295 0x40c59f410d821a)) (q (w 0x283c208853085cf 0x24241d14d2d8d4a 0x34be28c851712be 0x1222698c5191a4d) (w 0x2842699ca0f0862 0x188c5da4d35875e 0x2b8269bc7ef174e 0x28dc5c749a7934e))))) (q (q (q (q (w 0x2ca269cc20b02a2 0x11ba69dc39d092e 0x8a4601446f8256 0x34f63a387d49807) (w 0x300a277c3b709dd 0x349c5684c038442 0x196c5384d3f92ea 0x350635886a905fe)) (q (w 0x1ab45818adf0ca5 0x238c61788e895bf 0x1cbc56a4d43905a 0x146464b84c3099a) (w 0x351e1ee84ec9a8b 0xe2c1c480151431 0x352e0b5832a9a93 0x4026a6c0db01fd))) (q (q (w 0x4060b1816705a6 0x250a6a7c4390c25 0x35464b6892117b2 0x10524f1c9e31285) (w 0x262449e44158862 0x29246a885411aa7 0x17145524d559452 0x1ae4259848f0c4e)) (q (w 0xac01384f48967 0x2f0e3108bc2954b 0x2154428885f104a 0x356606884b29aaf) (w 0x2cdc4fe87d11a85 0x1f8259bc8e3105a 0x2f0c40a47e183da 0x355c0f5881d1022)))) (q (q (q (w 0x20760c0854083d7 0x24625e1c20d0fd5 0x20726adc91f0cfe 0x24ea6aec98b0ef6) (w 0xd1c4c44d5f8cfe 0x318c04b88569ac3 0x25e460894b102e 0x332440b87f710ad)) (q (w 0x32a665489128fef 0x205a664c1f51295 0x3241504d6383e2 0xcac15c82e31acb) (w 0x1c4437083791316 0xd1c66587db0e8e 0x214448a89110302 0x281e50389889acf))) (q (q (w 0x318c42b8347162a 0x21526b4c9351296 0x332442f4d6b83ea 0x27f451487969993) (w 0x2a3c3c6873d0e7e 0x204432383090e5a 0x146c28b8347123e 0x248448b89110a32)) (q (w 0x1cb62ab89131236 0x20ca3cbc9f90f19 0x145c323881103ee 0x246e48989170a36) (w 0x20124fcca0717b1 0x7ac6ab880583e2 0x2a3e0fe8cc483d7 0x35863c38a291ac1)))))) (q (q (q (q (q (w 0xd1c6a94d6d8b3e 0x308661087d89aa7 0x200a6b7cd5308d2 0x32a46b34d7183fe) (w 0x32c2594d679242 0x22244c5881d068e 0x27f45148d6d10be 0x1e143c387470e22)) (q (w 0x2622259c59f0f1e 0x33241a384691842 0x12ce2ca8d6f0966 0x16424d8c9b112d5) (w 0x316c2db843d0fde 0x35b61b980769843 0x35ce64981091309 0x2a125f2c5c717c9))) (q (q (w 0xe642c44a1d943a 0x1a344b44a85872e 0x175c08d8a189aeb 0x21226bbc4ed09e2) (w 0x24d26bcc85d0d1a 0x10f46894d7b9ad6 0x2872689cc5b0b6e 0x287639e873f133e)) (q (w 0x62e0c0818b1039 0x35da67ac5b319e9 0x1a3445f4d778986 0x35fe1a38cca9afb) (w 0x247c34183711175 0x20026c1c8511b03 0x361e3f48d858d06 0x2b42622ca5f1889)))) (q (q (q (w 0x297c276857d0b02 0x1dd456184851262 0xd1c4d883f70c42 0x360c1b88d898aae) (w 0x1dd42428c449b17 0x217c2be8581068e 0x155c6c18d8b1aae 0x133415b867a9b07)) (q (w 0x34424286550542 0x27f4195881d052a 0x1a0c3ed87d10dc2 0x245448f8d7f068e) (w 0xade0c0863b0aae 0x360c15b887b1b11 0xcac3dc86b8856f 0x1b843e883470f73))) (q (q (w 0x60440e878113fa 0x12144bf83711712 0xadc2df87ef174e 0x90c17e42b78aae) (w 0xa5403b82ff0206 0xcac0f68b2b1676 0x360e1a38c53106e 0x20540f883090f19)) (q (w 0x191c1da84f5024e 0x24ec1b888551b06 0x1c443708cb70cfe 0x354c4a087db0e8e) (w 0xade2ab82b71272 0x360631d8d811acd 0x13b452183a516ed 0x1dd44c484850fa2))))) (q (q (q (q (w 0x28f44d88d8388d2 0x36261a3855706e2 0x28d44d88a070851 0x18842348bd48853) (w 0x2dea503c85f10c6 0x345c0fa8bd58f0e 0x35a42598a071b17 0x18ec26a8d811b12)) (q (w 0x1a6c0914a078aae 0x24f46b787d70dba 0x24d44888d531282 0xade2ab82b7140e) (w 0x1a6e24283f3165d 0x7b460686990f19 0xdc43c086cb0e8e 0x25fc41e848503b6))) (q (q (w 0x155c5c78c21169e 0x1a6a34cc2b70cfe 0x316c62288a50c3e 0x327c4c5469b8aae) (w 0x12142788103024e 0x1f4438889fd0a82 0x23f44a986610fb6 0xf243658181110a)) (q (w 0x25fc4aa864706e2 0x15f42c085570d36 0xd1c15b867f0d32 0x189c09e89da8cc3) (w 0x7b466d878d035e 0x218c38887050fa2 0x76c1b8878113fa 0x5dc24282dd143a)))) (q (q (q (w 0x30844208b4f12fe 0xd1c15b8557171e 0x1b7c4c546998cc2 0x208419581f10e6a) (w 0x19540818127052a 0x262a365c18109e2 0x6f414447359aca 0x58c1868c05099e)) (q (w 0x2084093803f0622 0x1cd40f481f11002 0x1c44370832b057a 0x20740c5878104ba) (w 0x18ec32d86cb090a 0xb744af864712ba 0x155c1a38181096e 0xcb45ed85428317))) (q (q (w 0x1f6c3e886e113fa 0x155c30f818b0d72 0x20820c5c181068e 0x40c093898b03e2) (w 0x27f42a0848509e2 0x1aec3ed87d10e22 0xdc443181810316 0x15f42c0869b12fe)) (q (w 0x155c33083470d32 0xdc4683418b856e 0x25fc33f894915ae 0x362c43142898646) (w 0x253c48f897f06e2 0x155c0c58d130512 0x127c158418b856e 0x315412180768513)))))))) (q (q (q (q (q (q (q (w 0x32dc33f893b1a6e 0xaf64a0893913aa 0x1aa20c5c2b70316 0x15f42c08c970772) (w 0x8043f281b0856f 0x7a40d8430d95aa 0x1aa417f83e70f1a 0x19245da43b98d5a)) (q (w 0xb8c15d8734899f 0x336c59581af1a42 0x7b438887050dc2 0x24546bf88330fb6) (w 0xd1c63d8d570646 0x7ac6bb8b848577 0x1aa417f878d03d2 0x23220f5c3230d5a))) (q (q (w 0x336c5388bd905c6 0x1f440f4871113fa 0x133435c8b850fb6 0x1dc1b781eb0cb6) (w 0x31ec1a38a1d0576 0x18ec2ab8c211aae 0x177a0f5cd6d0316 0xaee2f983b50c92)) (q (w 0x160415b8647188a 0x325c0f5857d0a87 0x356419541eb8316 0x1e3c3c386e11aaa) (w 0x28745bd89e916f6 0x222442f818103ea 0xe9431e46618c76 0x1b745bb86050246)))) (q (q (q (w 0x1f443eb8a4314da 0xfdc4c4862108d2 0x19866c186608c7b 0xd1c6b68d691ace) (w 0x155c26a81eb1a26 0x1a3445d41eb8c76 0xc0c53846999232 0x81c32d8cc50fd2)) (q (w 0x2e1457081e9040a 0x81664b8557171e 0x1a6e4b1868d1191 0x1f444fe853f07ee) (w 0x814186865b0d72 0x16fc3f78a19090a 0x11bc1b886990aae 0x7ac191818b192e))) (q (q (w 0x2b8431184ce840b 0x325c0f58b8f17be 0x133a365c2050316 0x27f439ac53f07e6) (w 0x1ae427687d1090a 0xc342d7865b07ba 0x81436586470402 0x7ac0c58c970aae)) (q (w 0x302440e4205868e 0x2f7c57084850cb6 0x325c2ab8b8f1aae 0x207414a8bf4861b) (w 0x60437089fd0656 0x35fc42887db0fa2 0x1b843e887b88d97 0x1ec23dcc78113fa))))) (q (q (q (q (w 0x1d2c32c87d781be 0x1ee440e47e589e2 0x12143ba885f0302 0xc3432386cb0fca) (w 0x7ac19185570b7e 0xc36102818b192e 0x2b821dccc970771 0x2e3c63d8bdf0976)) (q (w 0x1f8a25dcc970aae 0x28740d88181041a 0x325c35483b907ce 0xbfc22381b08773) (w 0x325c276874b07ba 0x111c2428734888f 0x196c35c87d113fa 0x325c32385570772))) (q (q (w 0x62c0f5830d0976 0x28c0334205840a 0x8161a382048147 0x14fc1fb8bb50d35) (w 0x192435c87d113fa 0x2b8424285570cb6 0x1624218839f0316 0xdc434c8b4f0986)) (q (w 0xd1c0f58205150a 0x5940de80b8861b 0x1fc422f88110412 0xbfc03e8103027e) (w 0x27244c5859f0b42 0x287438487870f1a 0x32a41a381811a2e 0xe7e2ab891310a2)))) (q (q (q (w 0xee626a86611ad1 0x162421884cf169d 0xe7c1dc8a85099a 0x7ac102830d0b1a) (w 0x325c570430d8aae 0x7ac0c5830d073f 0x7ae1a38205150a 0x1c24102c73107a5)) (q (w 0x10dc21f889c861b 0x1aa42eb86508773 0x111e34687e887a7 0x215445f8c871029) (w 0x1fd41b9836f041e 0xf4c27644bb80ee 0x198626184cd099f 0x354c3ed87110975))) (q (q (w 0x155c41b8c21170a 0x24e40c586610a86 0xdcc6b5418b83d6 0x1f644f7807716f6) (w 0x62c49a8d131aa6 0x62e0f589110aae 0x1a3425dc87b117d 0x7ac0c585439276)) (q (w 0x7ae12e86188317 0x19841bc81e91709 0xdbc4678cbb05be 0x1d1c370832b00ee) (w 0x278c52b8d510f02 0x19860c585571842 0x208c43281f11ab9 0x4ce08181270266)))))) (q (q (q (q (q (w 0x4cc65d82bb056d 0x31141da848509ea 0x19842be85810c8e 0x62c4a189610aae) (w 0x7d45c68b148267 0xaec6b888648577 0x2484234896d07ee 0x208a330c94312a2)) (q (w 0x2140fe81e70242 0x17443c2880316f6 0x31cc44a81890cc2 0xfdc15d886508de) (w 0x2544689846912da 0x24842ab81330b1a 0x233a099c18b1286 0x17464b4868d10f6))) (q (q (w 0x1cb2099c18b0266 0x21ec214418b9236 0x14642ab8d6d068e 0x4cc2ca8c210316) (w 0x10a65148d528317 0xc240fb8b2b0e7e 0x62c4a08815106e 0x146c28c85571842)) (q (w 0x1dd44ab418b8266 0x297c62d8485068e 0x303c2e58939122e 0x62e09985570316) (w 0x25fa330c1ed1009 0x4cc28c86cb90f6 0x337c4af418b8316 0x344c2ab8d808e5b)))) (q (q (q (w 0x12cc6b447358316 0x1cd43dccd6d0967 0x13e431d855709aa 0x1cd6099818b1a26) (w 0x218c68b81f516dd 0x7f46234805929e 0x221648988111afe 0x22263a383031659)) (q (w 0x1cd429087b91109 0x18ec2ab84d51a26 0x1cd60c5813309f2 0x26ec3dcc3470ee9) (w 0x22143dc896a910b 0x2e9c2428d5b19c2 0x345c5b747b98b7e 0x25fa442c8511952))) (q (q (w 0xc8c3b3489d86e2 0x227440289a91a12 0x1ee415e84f90aae 0x62c09984c90aae) (w 0x221448842bd8e6a 0x305442f47359226 0x35b425987348ecf 0x13e431d855709aa)) (q (w 0x332259c1330316 0x1e340f5832905be 0x1e3c2e287470dc2 0x3361a3859f1892) (w 0x7c46b9887b1181 0x215c40b83470302 0x33239ac521126a 0x155c27c8431087a))))) (q (q (q (q (w 0x12cc6b687351986 0x162431d82bd0a42 0x33609984c90316 0x24420c5c03d0179) (w 0xfdc54a42bd88d2 0x1cd66be893a8967 0x27f46a88c2119d5 0xc240fb83790e7a)) (q (w 0x278c421855714ae 0x146c60789731046 0x3344b081330a32 0x7d45a28b148613) (w 0x21941b88cba8f73 0x24844b683f70f72 0x33aa402c94312a2 0x155c4b988051a26))) (q (q (w 0xc24066813309f2 0x51c25a848e900b 0x233c08187710606 0x741b884f70db2) (w 0x12145988977074a 0x6040c1853f10ca 0x25b46a883f7030a 0x242c449863b09aa)) (q (w 0x1e3c37e89431242 0x167c3c289fd1486 0x13e4290882303fa 0x344c2e844b58aae) (w 0x4cc4a88805096a 0x2142066c0cd0612 0x28d2099c9111aba 0xc2665b89b118ca)))) (q (q (q (w 0x13d4081813310f6 0x12d662283b5090a 0x1b2a2e8cce512c5 0x11f42d744b5896a) (w 0x12d625a81e919d2 0x40c09383090265 0x31141da848509ea 0xffe23e83fe8613)) (q (w 0x1b12184c3090d95 0x19c03d82870506 0xc4c14582910c92 0xf741f38b1f0bbe) (w 0x49c03b897f13ae 0x16bc1ee89d709da 0x12d41ff830903d2 0x10542ab8d6d0346))) (q (q (w 0x2854508857b0afe 0x1ee06683230b06 0x26c2143c3b71389 0x27f465b893119fa) (w 0x28f40fd89308613 0x26c467c8a3c896b 0x1a74041457b9262 0x13c40248485022e)) (q (w 0x322425b812710ee 0x356c50f86831022 0x214465483450bde 0x23ac43a891f1066) (w 0x18ec26a8913122a 0x45e43d857a8107 0x2d1c41c81ed10ad 0x15ec08b80828af7))))))) (q (q (q (q (q (q (w 0x45e43d8cb68107 0x35b403d85570106 0x286406f86588107 0x2f84632457f89e2) (w 0x244c4a58857184e 0x309a2f7c557128e 0x155c48b813317c2 0x2e0440e87668d8b)) (q (w 0x311424285ef0d8a 0x155c06685870b0a 0x19fc4bb89488b0b 0x13d43b283a512f2) (w 0x31945ec81030efa 0x2e242e8818107ee 0x16162ab85851ab6 0x7c41da8c3b102d))) (q (q (w 0x251c51e8857184e 0x49c0fa8a348ba3 0x330c61383b509ea 0x26422e8c5d11a2a) (w 0x17442f7cb8903ea 0x35b403d80cd0b0a 0x58a03dc1170106 0x2e22041c0f50236)) (q (w 0x295403b458583ea 0xe8c1b88a968ba3 0x172c21e8b9906e6 0x1b1662d85b718e6) (w 0x121427a81031ab9 0x1d9e0e48c45076a 0x1ec06686c51139 0x2e643b383a2900b)))) (q (q (q (w 0x316c2db85cb087a 0x1b2c3b3c0cd0aae 0x162a419c07b100a 0x316c2db843d1732) (w 0x31d46208a3c90eb 0x18ac62a899504a6 0x33462d85b7076a 0x31541368cb690ef)) (q (w 0x357c2db8885876a 0x24e44a089351422 0x20ce03d80cd1066 0x1b2a449c39716a9) (w 0x1ec066889d90ea 0x20ce41989158b2a 0x171c2e682b10ca5 0x246e1b88c27046e))) (q (q (w 0x1d9c2e58885184d 0x1b2c0668c5b0b6e 0x1d9e03d8833100a 0x28441f383dd1329) (w 0x316c43a85cb0b5e 0x264450a8a10900b 0x49c4bf48338646 0x2e8c4eb8d6d19d2)) (q (w 0xe641cd88930b5e 0x1ec06688051066 0x26a2402c76703d2 0x251c4a78c2710ee) (w 0x1ec06688050b06 0x246a419c915100b 0x21de6138d1508de 0xc743e3803f13d9))))) (q (q (q (q (w 0x1e9c661899504a6 0x179c31586bd0ca6 0x316c2db86c5076a 0xc761cd859503d2) (w 0x21dc18e8d6d0b09 0x1d9c40288330646 0xde203dc0cd00f6 0x33bc39e83730af6)) (q (w 0x20e40bb834500ee 0x2b7a18ec667126a 0x3cc69c865305da 0x17cc1f38afb0b7e) (w 0x1aa464b8a371422 0x48418d45858cce 0x175c56d84f505a2 0xdc43ee8a3f0dd6))) (q (q (w 0x199c58186a9146e 0x1f7432946c588de 0x11bc36285bf06e2 0x8a2362ca370cce) (w 0x32241b783b90146 0x28e21f82130636 0x35744128cf910bd 0x21546298c5e8773)) (q (w 0x4cc05e8b050772 0x13d4081815302a2 0xc543ee8a3f0bae 0xb441b289dd0146) (w 0x162c56d8437087e 0x133c242849f0986 0xbfc18e84151606 0x155c33386a9146e)))) (q (q (q (w 0x1ec2c286c50346 0x199c1cf8323019a 0x33403d85851126 0x161419186c50af6) (w 0x1ec2051c0cd00f6 0x16fc2808653093e 0x28c61385f315f6 0x1aa464b8a370646)) (q (w 0x28e066807b0cce 0x1e02099c66717a5 0x35742a088251a7a 0x2c4c59d415398f6) (w 0x54c41b8855068a 0x3cc08181e903be 0x155c50883e715f6 0xbfc33386a9192e))) (q (q (w 0x224c1cf4153946e 0x28dc099866702a6 0xbc43374153890a 0x68e2a181031aba) (w 0xc54178c68d1181 0x252442b81f1102e 0xcd43c98c12863b 0xc746618317062a)) (q (w 0x309c57d8d6d0346 0x140424281530b06 0x28dc2ab80a30266 0x199c3548b03192e) (w 0xcaa03dc0cd00f6 0x145c50840a398f6 0x167c18487848267 0x28f20a9c4b5143e)))))) (q (q (q (q (q (w 0x285409941a390f6 0x33403d81a30613 0xdbc0a941a38646 0x155c0d1807709f2) (w 0x1ec19180cd0612 0xc8c0668309113a 0x17444a4415380f6 0xf7c4a78a3d0cfe)) (q (w 0x1ec4a38c2707d6 0x68e06681530b06 0x1b442da82150c15 0x1d5c0c281830e52) (w 0x30745ec837d003a 0x290c4fe8a6d12ee 0x11a4598859d0f0a 0x26c450f85cf07ee))) (q (q (w 0x14dc1e4887b12fe 0x13e431d855709aa 0x13943e741838992 0x265c2e38a5f0e5a) (w 0x161c2c1807b0306 0x60e0d180cd02a6 0x132429b8bef0d95 0x172c62d872c830b)) (q (w 0x1ec0c18185132e 0x3340a985870b06 0x1dc52a8cb68307 0xfac1ef867f1276) (w 0x60c49c8941184e 0x54e03d80cd02a6 0xdbc1b9857b012d 0x25e290851900ee)))) (q (q (q (w 0x167c2ce84691751 0x28c5d785408307 0x27f43c786e118f6 0x1dc1b980a38f0a) (w 0x25c27c81858306 0x199c2648adb0682 0x33403d81530a32 0xc0c25d40978aae)) (q (w 0x68e3c78747165a 0xd0427c85570b3e 0x33433384c915b6 0x148440a883703f2) (w 0x54c28c8097126a 0x329c3c0409780f6 0xbfc1fb83410a7e 0x255c40c8a2f090a))) (q (q (w 0x24e448b8a5f14ca 0x155c04b8c27128e 0x14742908519019a 0xf6a04bc07b02a6) (w 0x1d4c23383a90bda 0x3c41bc86db0282 0x1cf437f81af01de 0x25240bb81f719de)) (q (w 0x220448988171072 0x146427c894511ee 0x6141a085210cce 0x3be1a0866709f2) (w 0xd0427c81a30305 0x3bc49a8521102a 0x132456d858b083a 0x33404b88750cce))))) (q (q (q (q (w 0x1ec0a985190aae 0x161c5f28c2681df 0x54c28e809701de 0xcaa03dc0cd00f6) (w 0x339c3848731068a 0x28ec28d8103101e 0xe542c5876b1a4e 0x5400580110726)) (q (w 0x4a44278181052a 0x162204bc8f509aa 0xe4c1ca8ca11a62 0x199c2c18b9e819b) (w 0x19643288097019a 0xe241c283951a92 0xc8c03d838b0722 0x2e9c2d984b280f7))) (q (q (w 0x1dd43e8848514da 0x23a441683531a86 0x3aa04bc8d511c6 0x1ec04b80ef86d6) (w 0x25e5c7858d0aae 0x198440381f71049 0x24c41a98cba81e3 0x32ec4fc89b08253)) (q (w 0x5cc4984141943e 0x4a60948a350282 0x20b42598a73185d 0x50646a88e311d2) (w 0x504155836d0251 0x130c26687ef0b66 0x25e03d8557012e 0x2702094c4c31729)))) (q (q (q (w 0x50604b8c2100f6 0x10c40a0827301d5 0x30840948591087a 0x25e5c7858d012e) (w 0x32da0a0c1ed1085 0x16345c780eb06de 0x35d44674097812e 0x235459b884a82a7)) (q (w 0x155c075836b06e6 0x3ae2c68b8f00f6 0x1ec07580ef11b1 0x184a075c58d171e) (w 0x164421e839f0c92 0x30845ef81290c46 0x25c28c8c9701d6 0x252204bcb8f0b1a))) (q (q (w 0x86435a40eb85e2 0x27f43d087d10966 0x18841fb853f0efa 0x16046078c4481df) (w 0x11b409141298afa 0x29b44f787ab0fa2 0x60e23486210f46 0x236c0c18cf50965)) (q (w 0x239c07784850252 0x237c46a88e311d2 0x12ca077c5cf0aae 0x3ba094c77d0f42) (w 0x1ec04b807706d6 0x192461c864681df 0x146415b8c45192e 0x2dea0c1c57d0b02))))))))) (q (q (q (q (q (q (q (q (w 0x6163d189ef06ee 0xd440c28b731529 0x23a446d83f70c7a 0x21bc46a88e311ba) (w 0x8f445e41858b9e 0xf0412285e68347 0x155c1b581848433 0x3bc0c1807b0c76)) (q (w 0x2542077c077012e 0xdac45141838fe6 0x3be03d80ef11b2 0x27020c2c1250a6d) (w 0x1dc03d80ef06d6 0x1f741768afa8557 0x196c32986ad0d52 0x14fc4fe87d10d6a))) (q (q (w 0x191c3f28485093e 0x22d215bc5570a32 0x175425942ed8d1a 0x1e145218a6d12ee) (w 0xdc442581f516f6 0x238c1fb855705da 0xadc46d88e911aa 0x23a447083f70c42)) (q (w 0x16fc46f88d511c6 0x3bc155807b1666 0xda46be42ab812e 0x1ec15588d91276) (w 0xdbc66040ef81de 0x9ca155c07700f6 0xaaa15bc43d0862 0x2d3a155c07706d6)))) (q (q (q (w 0x1faa178c4c30992 0x325c5e181b11746 0x25c2be807b0a32 0x238204bc2ab1666) (w 0x344c03d82ab85da 0x1da176c09701de 0xbc42c482ed056e 0x25c54280ef1a26)) (q (w 0x161465f409790f6 0x3be46f8133116a 0xc3c5528079016d 0xc6c09b8211170e) (w 0x127c69c81df1602 0xfbc1f3850101e6 0x28dc2fc86a915f6 0x28446608667057e))) (q (q (w 0x3bc2c188df0266 0x312a03cc07b012e 0x3be1b9884b1702 0x2222099c68d11c1) (w 0x2b6c406878f0682 0x13e426485210b3e 0x236c41681fb0aae 0x7ec077807683bf)) (q (w 0x236c46c8557105a 0x309c641863681df 0x199c09980ef0b0e 0x235446f80971982) (w 0x1ec4718079116a 0x4ce03d8cc081df 0x199c44981df073d 0x187c680858e83bf))))) (q (q (q (q (w 0x1aa428783170bd2 0x320c2fc8c13146e 0x77c2c38c270f26 0x236c45a88df0aae) (w 0x4cc0dd83350cce 0x1ec46a807901de 0x225a03ccb33012e 0x7d4431409786d6)) (q (w 0x7d442440ef929e 0x9cc03b41339182 0x9ce34180ee83bf 0xade6618d6310ad) (w 0x3332176cbd110bd 0x6440e043099826 0x1e643d8078861f 0x21b218ec5e90f85))) (q (q (w 0x4400a8b170d06 0x24241c583890016 0x234c06686510cce 0x1ec03c838b0712) (w 0x1ee3f087e280f3 0x1e45a782f117c5 0x1a0c344896e819b 0xcd633e88cc85e3)) (q (w 0x31aa1a8c2f11196 0x2c921bbc647181e 0x21221d4c32b0e6e 0x32aa086c10b021a) (w 0x23821dcc1e10cd6 0x2aaa1edc83d069a 0x28040ed43eb942e 0xfbe2008a0e83b7)))) (q (q (q (w 0x320c2de89cb1595 0x24144ad8401081a 0xa4c03b44158776 0xb42f385bd0c22) (w 0x1420a8a79004e 0x31a464a83bb05e2 0x2543ff441585ba 0x336420185bd14ee)) (q (w 0x24144ad85131906 0x31a464a83bb05e2 0x25c2233c41505ba 0x1f0458d894d0aba) (w 0xdac3ff88e508f2 0x40c1f9890512b6 0x24fc2de8a7709ea 0x26744ad872f0c46))) (q (q (w 0x14c420889a505e2 0x30cc1ce8415120a 0x31a464a83bb08ce 0x70c41f446d85ba) (w 0x18c23681e903da 0x1054482853100b2 0xbc44ce895b0c46 0x1cbc1dd8c33098e)) (q (w 0x325416e8c6908ce 0x12d61b9886088db 0x16f41dd8a7708da 0x241423385310822) (w 0x325416e8c69082a 0x24142338531081e 0x105464a82dd18d2 0xeec3a688ae882b)))))) (q (q (q (q (q (w 0x325416e8c69082a 0x11b6552853088cf 0x256c64184730ffd 0x105450782f1120a) (w 0x12ee64a82dd18d2 0x2ae425d846708d9 0x31a464a8905082a 0x5b4182441585ba)) (q (w 0x74c0eb86d502de 0x29f20b6c2e30602 0x14459d82e505c6 0x239441f8a5902e2) (w 0x5bc10487fe82df 0xb741b9836b1936 0xdac0b7430583d2 0xc1618288ae88cf))) (q (q (w 0x5b62b389f702d9 0x1e3425dc36b11c9 0x2ec2267c78f0e8e 0x12443ad83a30812) (w 0x157441f893f093a 0x133c2d085570ace 0xed4482895b05fe 0x31a464a807708d2)) (q (w 0x1ab420a891d05ba 0x13c427a8c5d0cf2 0x31a464a85210d66 0x1ab2267c2dd05e2) (w 0x133c18b816505b6 0xc141788c950a42 0x1054293891c85b7 0x24fc0368616899f)))) (q (q (q (w 0x155c2b3855d107e 0x2394036830e8a1f 0xd041a98347107e 0x53c628850f099e) (w 0x256c17f83170632 0x1d6c18282f105ba 0x325416d81250236 0xc3e1a384ba80db)) (q (w 0x133a18bc06b0385 0x240c4ac856702da 0x105448e84691116 0x28a45e586b882db) (w 0x1dc1878b7b0f0e 0x14840368415123a 0x2ca036c2f1192a 0x1ac04381c3029a))) (q (q (w 0x157449f81930ffe 0x5b441f806d0aae 0x4943ad8077061e 0xc1464a82db0236) (w 0x1b616e8d6d1936 0x18043238b3302dd 0x1b44a685ab0b5e 0x256c3598d6d1936)) (q (w 0x325429082dd120a 0x922036c30505e2 0x31ac143857908ce 0x1484036897110ce) (w 0x326c17885f30bca 0x241463483b50352 0xb741cb8c9512b6 0xdac0b784b482db))))) (q (q (q (q (w 0x1b44b8816d184e 0x5b6457890512b6 0x31441b1835d02dd 0x256c36486c305b2) (w 0x219c0b6816f85ba 0x1b44b882dd18d2 0x6a664a82f10a42 0x6a4317862b0f81)) (q (w 0x248c628816d120a 0x31a4036897110ce 0xbc464a852105ba 0x18ac0b741a992b6) (w 0x5b40d48c390b7a 0x25c4433892318a2 0x148416e8c6900da 0x1b64ad82f1192a))) (q (q (w 0x21840b6c373115d 0x177441f406d80da 0x7d40f6894d0ffe 0x256c0368d6d1936) (w 0xdda036c2dd120a 0x24144ad816f8ade 0x16ac10687fe8353 0x146416e8c690352)) (q (w 0x7c42338c9505e2 0x6a6457806d103e 0x1b6401980ed0285 0x142c3a986e70db6) (w 0x266403f80810a0e 0x260437c89ef13b2 0x42439e87410e8a 0xb6e23481f10606)))) (q (q (q (w 0xbc6283850b0ea5 0x20416180c31501 0x1bf44ec814700fe 0x2d742d1878f0e22) (w 0xd0c25d42c38212 0xbc464986db060b 0x253403b888b05b6 0x2474036881f0352)) (q (w 0xb6e4ac8903082a 0x1b7460e842316bd 0x11a43c287891486 0x10ac5d28c1c861f) (w 0x17041878b7b0842 0xc3e23487590f36 0x1b6c03b83051925 0x222c34781f1061e))) (q (q (w 0x1b440f81a9129a 0x1a343418415123a 0x30c0a1430592b2 0x1fc04086d90066) (w 0x260437c89d903a6 0x1b9c182873d0e82 0x222c28582db061e 0x25340f881090d1e)) (q (w 0x1b440f83030352 0x1a343418415123a 0x1d1c64940339206 0xcc2d182c30f1e) (w 0x222c481895908d2 0x7c41818415123a 0x6a44a6806d103e 0xc6a019c2dd1936))))))) (q (q (q (q (q (q (w 0x5b4019406d85aa 0x12bc26b876c8067 0xbf41b482b48287 0x156c2d0416d8d5a) (w 0x19d45b541a988c2 0xb0e57d85fa856b 0x1b6216ac17103a9 0xdbc46542db820a)) (q (w 0x30c53f40338066 0xcc45740c3897a 0xc1652285a08067 0xc3e0e1897b02d1) (w 0xd760b1897b0179 0x2f21bbc089155d 0x70a20ac1c302ae 0x75a0c4c06b0312))) (q (q (w 0xfb402344218e22 0x108e181837887db 0x1172215c5471769 0x4a458c44618fa6) (w 0x119e12185e68253 0x19d435682d10d8d 0x12d614180bc895f 0xc6c58082330c35)) (q (w 0x81c5d185ac8977 0x160c10685aa897b 0x135e69388f0899f 0x112a251cbe30945) (w 0x263c5e0450f90d2 0x60444389c68a4f 0x151e51386c68a87 0x1616309842f0149)))) (q (q (q (w 0x35ca2c5c5570b41 0x137c0e9458d83e2 0x1756206855489bf 0x9a420f836d10a5) (w 0x16062c08a8684d3 0x17b601a81e90179 0x2f22fcc0730179 0x15742cf46019746)) (q (w 0x6d401381628c17 0x185e01a80bd0176 0x70a30dc0ab16d1 0x1a3c464463781ea) (w 0xb445fe463d925a 0x19e62eb86a88cc3 0x1ac2020cb330081 0x28da036c6a900da))) (q (q (w 0x100445946b59922 0x1b164df845908b6 0x28441ffc52b07fd 0x8cc15a452b8096) (w 0x1b9e1fb8544856b 0x2122375cad90b55 0x13f43a946fd83ae 0x1bdc0a344fb89f6)) (q (w 0x123c06580c703a6 0x116c1ef8b4c818f 0x2f342a844fd88b2 0x56c02146f78a9a) (w 0x116c12880ad0042 0x16bc35883f10bca 0x8629485f30762 0xde2021c1ed0fa9))))) (q (q (q (q (w 0x7b442040ad930a 0xfc61f2848282b7 0x120e364827f0c29 0x185620882750c39) (w 0x1c72213c40d084d 0x8245e2471d81ba 0x1d5e4f889988e5b 0x1d423acc46911a9)) (q (w 0x6340e0446388c6 0x1d6e22f8a6e8ea3 0x1aac3398acf0d61 0x154c54485548d57) (w 0x25240f9881a8ecf 0x1a1c019476d90ba 0x2e8410687028f37 0x6cc07947038c8e))) (q (q (w 0x131425440f3941a 0x148e2918a8a8367 0x11323d0c92f10ad 0x137c60544d989b2) (w 0x137e4fe898102e6 0x1aec26f81c91725 0x1e6c39e873f1452 0x137c42e83530ac2)) (q (w 0x28823cdc68b0e7a 0x21aa3d5c4d510f6 0x17c43dd822510f6 0x2a6c31384bf0b8a) (w 0x137c37f87d1035e 0x1a1c34787ab02e6 0x1e6c1a985610d02 0x12fe2ae8812844b)))) (q (q (q (w 0x2ccc347887b1169 0xf2c1e7863889bf 0xe141c3845c8797 0x1174217845a8b8b) (w 0x127c09684f68be3 0xe2458b412d8776 0x1da31cc21d0442 0x15d429e427184e2)) (q (w 0x1bfe1228c548a7b 0x2741de840108b9 0xe6433985468f37 0xe64248898c8a8f) (w 0x172e2e589a28f57 0x25423d8cd050af5 0x144469747bb83ea 0x1f7633386508f8f))) (q (q (w 0x2242010c4750041 0x7fc0c447e1873a 0x7fe10685808313 0x272a2a3c3a10a8d) (w 0x294c68c45819a4e 0x1fce5298d288fcb 0xa1a3ffc3991a89 0xe843d54287872e)) (q (w 0x20166938b4e8f57 0x140240dcc971341 0x28bc5d545019a4e 0x20ce1cc8d1c903f) (w 0x299a41bcd271a59 0x854637483981c2 0x185e1048616907f 0x34e2355c3850d55)))))) (q (q (q (q (q (w 0x349c06648438a5a 0x218664b89a6819b 0xa1a2a3c3950a8d 0xe8441942878736) (w 0x109e00884268743 0x2d92419c42f0b4d 0x10f45c3486793de 0xf0411048698d8e)) (q (w 0x338c55e84f7032e 0x226422c48758936 0x188463b487792fa 0x214a444c469110b) (w 0x1952445c85d0d16 0x19a41e948918fae 0x4f609e81ae87a7 0x75244cc3411925))) (q (q (w 0x27222a0c5410ef6 0x22fa186c347061a 0x7123bdc8150212 0x1a0c405489d97d6) (w 0x86403b48a39042 0x1b9e0c086e6915f 0x9e2223c4470ff5 0x2a640d348b3993a)) (q (w 0x127c1578658917b 0x237e02d81a69197 0x21b2268c4d11285 0x23963aa88e18d1a) (w 0x15ea478ca490dcd 0x2eea481c1e9038e 0x1e1a482c04f050a 0x1e32214c5a10852)))) (q (q (q (w 0x574225491385c6 0xd1c2c6415d8c0a 0x245e2af87b8922b 0x21e248dcb3903a9) (w 0x265c041491d868e 0x24e62ae8920925b 0x23a2074c11b01d1 0xd4e52b882d06a6)) (q (w 0x13b249cc9391221 0x24ee26a84d71a6a 0x172e30985cb0c39 0x14bc49183190611) (w 0x10ac328439b8736 0x14be2098bce8857 0x1862309cacd0d61 0xac431983710696))) (q (q (w 0x17ec071822f045a 0x125c26686af0caa 0x1f2c2db83a30ece 0x10345da838b0b8e) (w 0x2adc67f84f08697 0x18645ce805d0936 0xd2c21e8437078e 0x10345da85b70716)) (q (w 0xf1e04a87ea8697 0x224c35a87930735 0x2f24453439b872e 0x88432c466b8cd6) (w 0x13c42a889f501ba 0x26cc24d8b9b0826 0xd410181628ecf 0x1e4e33585ca8407))))) (q (q (q (q (w 0x224e07280e313cd 0x132c60b8cd512fd 0x101c4cb8c83158e 0xa5452d85bf0ece) (w 0x319c031816b0656 0x23fc4aa89b30aa2 0x320c614493f8936 0x37c66a821f12fe)) (q (w 0x2adc55e8b0f0826 0x16fc14a832b02d6 0x1ae432d86510caa 0x255424d893f0aae) (w 0x24fe514873111fe 0x20fa4a0c3471a81 0x14e195832900a6 0x61508001107d))) (q (q (w 0x1c0a455c1951155 0x2d320d8c1b108fa 0x9bc303804b07fe 0x1c0e07a875088fb) (w 0x1cde35d87370659 0x2e844e88ac70d81 0x133c5788ac48d83 0x11e44e847518b06)) (q (w 0x140a360c6c11742 0x4b6156849f025a 0x283a281cc0100ed 0x1cbc26181a51a36) (w 0x12dc28149478776 0x116c2188aba896f 0x213c42d81a508b2 0x2e2428c84b69297)))) (q (q (q (w 0x140a0e4c1c90cde 0x251c236412d825a 0x28d4346851910ba 0x1e40e4812d1092) (w 0x4b642d884f15b2 0x1cba236c7ff1295 0x116c23a897b0c46 0x11b45c483bb1572)) (q (w 0x2122236c84f10b6 0x122442e868d096e 0xe5c23a851704c2 0x4b623681c9025a) (w 0x1ac43548c4f13a1 0x31fc69f88251712 0x15bc43285171902 0x15b456c856b0ad2))) (q (q (w 0x213c42d812d00f2 0x3c4595412d8aae 0x118c5bb41c9904a 0x16d426e84870f2a) (w 0x21541fb84b30a7e 0x27f453681c90ade 0x1f6c3e887471486 0x219417f865b1526)) (q (w 0x17cc52586b10d52 0x216442683c90d3e 0x30c434585570c76 0x1884561875c8393) (w 0x2154432882507ee 0x216c56c8a110c8e 0x14a40e44463909e 0x3c20e4cc3108c6)))))))) (q (q (q (q (q (q (w 0x1dc0f4807b08fa 0x21544328825044a 0x8456c8a110c8e 0x288451881c910a2) (w 0x216c09688531116 0x176c0b6412d909e 0x49c18a84f509e2 0x21ec0968c9a82db)) (q (w 0x118e18a8cb28393 0x724236c1ed1075 0x11b6236885a88fb 0xb4e0b382d302c5) (w 0x23640b98c7b1059 0x17cc508417398a6 0x12263338b02890f 0x2082259c1ed1061))) (q (q (w 0x17c22144b79926 0x140e53d88be89bb 0x283c22d805f0a61 0xebc2e945318d4a) (w 0x20dc22d84590d4e 0x19be55b80788ba7 0x120a34fc00716fd 0xb4418444838c56)) (q (w 0x13c51b8489192e 0x1d762db8d108613 0x1e561a28a8d0085 0x13c2034c42d00d1) (w 0x3152216c4930a2a 0x16dc1da8bef0b02 0x21143908c8e8fff 0x1ab2412c493072a)))) (q (q (q (w 0xf5406140e781ce 0xf5624d8b488187 0xc22416c3ff15b1 0x2b342994309920a) (w 0x14ce33386b5146e 0x134245848d195d 0x11245ec853f003a 0xfdc52189fd16f2)) (q (w 0x136208874c803b 0x122e3a48bef0745 0x476045811d03cd 0x1ac07f82d7038d) (w 0x6042a240ff801a 0x20840f8886285af 0x1d2633388688d6b 0xd9a41bc4311739))) (q (q (w 0x10dc41b44b5896a 0x1e344c1898a906f 0x214e0138a829077 0xd9242cca2306f1) (w 0x1da42dc6c716da 0x185403b48698e9a 0x104402e86188c2b 0x38406e85d480bb)) (q (w 0x16ac23e8ae89117 0x146c03d81e90b5e 0x49c23ec57b01e2 0x25403b494781e2) (w 0x56e33e815a9297 0x1baa3b5c1ed0ed5 0x135441a43ff87fe 0x118c347882a8dd7))))) (q (q (q (q (w 0x12c5c284cd0dd6 0x11b4418852b03d2 0x118e2bd807b01e2 0x1da137c26f00ed) (w 0xfcc3dc46eb810e 0x65c0cd8a5c8f73 0x195243acabd10ea 0x2b0a3c1c4f30f06)) (q (w 0x35b4431494d8c42 0xd1c02848638d06 0x255e2f883a280a3 0x14c46998bef1699) (w 0x256603c83bb08aa 0x217466285211849 0x10434681ef03f2 0x256e16e897f0d1e))) (q (q (w 0x1e1a4afc5190b5d 0x25861ed893f927e 0x195a4b1c8910d59 0x1a9232bc6ad0fae) (w 0x13c241bc8371906 0x25be249866912c6 0x124c334865709e1 0x196406f869e8caf)) (q (w 0x2a3c4a449719432 0x144c249880492f3 0x351c40249838732 0x108e1a38422930b) (w 0x26144bd877f0a99 0x15dc4b0859c930b 0x101c4b489b30aae 0x255427c8c8302be)))) (q (q (q (w 0x1a3448c846911fe 0x25fc24d89710b7e 0x10434480330646 0x2d424b0c2dd0d1e) (w 0x1db43378b7b07e6 0x1d54237811b031e 0xe5c52585930a5e 0x201428083a50aae)) (q (w 0x2bd44ba8c290ece 0x25c423485bf12c2 0x23fc4bf83231232 0xb7434780410936) (w 0x1a344a486890066 0x10dc5a1875488df 0xe8c4d685d51116 0x30a42bf82610b7e))) (q (q (w 0x126c47f895515ea 0x256c49f8b0c8a03 0x26cc3e5883d07b6 0x320c0af840112d2) (w 0x11bc28084f90a3a 0x23fc4aa897f0646 0xb7434780410936 0x1a344a486890066)) (q (w 0x1f5c1a589ac87b7 0x169457a86550b7e 0x144c33486a71306 0x25fc19183db0732) (w 0xb7434780410936 0x20f21a5c6890066 0x155c2b781e91772 0x25a43b385af05fe)))))) (q (q (q (q (q (w 0x199c2df89850e96 0x15fc28083a30cb6 0x14d41d08b2712c6 0x10424d834b0a32) (w 0xc8c34480330d1e 0x23fc4aa82dd12fe 0x2e8c223434b8d1a 0x23fc1a58079175a)) (q (w 0x1a24019897f1306 0x1a344aa868f0082 0x35b468343db85ba 0x11be34683db1292) (w 0x189c4c482df00a5 0x1a344a9834706f2 0xb741a587350aba 0x1e1c3a386e11452))) (q (q (w 0x15742378b7b0f1e 0xc244b483db1292 0x1e434689190e6a 0x1a24019897f0696) (w 0xf6e16e868f0082 0x1d1c29084231989 0x1cd42ae859d0f1e 0x246423484f90696)) (q (w 0x25fc1ed85191292 0x1a3416e868f0082 0x1a3428c897888df 0x1a3c020897f0a42) (w 0x1984144450185ba 0x16fc2f487dd0ca6 0x199c30f86290f86 0x11bc0a98bbb009e)))) (q (q (q (w 0x146464189490a02 0x246403c83db09f2 0x1a24019868f0082 0x255416e897f0646) (w 0xa261a5868d11fe 0x1f74329849f09e5 0x27c13c43db8cce 0x167c02e84fd0146)) (q (w 0x2eec2ab8437184e 0x100c3148a690c32 0xc8c1a083db0b7e 0x199c144834b0e6a) (w 0x147427c86890066 0x255434780411906 0xb744bf868d11fe 0x13c6138ada80bb))) (q (q (w 0x10428e851300ba 0x1a3447f89550d1e 0x1a2401986670696 0x1762ca82dd12fe) (w 0x12146ae81e510b9 0x13b404fc1030ba6 0xf8457d83e70b7e 0x292c1cf80e70aae)) (q (w 0x1a3c020805d0612 0x1a3447f89550646 0x199c144834b0e6a 0xb744bf86890066) (w 0xe6c0f2876c80bb 0x2bec1f385bf0ba6 0xc24525839f01ce 0x1042ca805d0a02))))) (q (q (q (q (w 0x23fc4aa83230d1e 0x199c144834b0d1a 0xb744bf86890066 0x24ec04f85be80bb) (w 0x39c0f48ab30aae 0x6945068ad50612 0x1744a485190742 0xcc34780410cce)) (q (w 0x25544bf83230d12 0xd2c39a868d11fe 0x4da02ec28905ba 0x33c4218201106e) (w 0x1cac2d78b8f1566 0x14641d081a515aa 0x1cfc489898a813f 0x341c0c0820500a2))) (q (q (w 0x1cd4344803310ba 0x25a41a382dd0696 0x300a051c68d00ba 0x16fc16286a50822) (w 0x2c0c35480cf07ce 0x1a3c020839f01ce 0x25fc19186890066 0xa2434688ff05ba)) (q (w 0x4244c540cf80ba 0x1e3c3a3842281cf 0x1484280859f198a 0x25242ae80cf09f2) (w 0xcc3478041013e 0x23fc4aa897f0d12 0xa2416e834b0e6a 0x27e346805d12d2)))) (q (q (q (w 0x28a067c9bf088d 0x81c22340a39ada 0x1a3405189490b5e 0xb8c4c541e585ba) (w 0x25a41a3805114e2 0x27c32d868d00ba 0xb741a587350302 0x155c0f481e510ba)) (q (w 0x28c4a4872b0b5e 0x1a3414488ff12aa 0xb744bf809f0cd2 0x255406786890066) (w 0x19a4144868d11fe 0xcc16e897f013e 0x24744a440a38d12 0x28c27c85190a02))) (q (q (w 0x1744b4809f0cb6 0x1a344bf834b0e6a 0x17616e868f0082 0x4c409581990441) (w 0x171c24d8875161e 0x28e3c68802813f 0x255a067c3db009d 0x13b20f2c3bb074e)) (q (w 0x224435742018cf2 0x124c5e386568513 0x297404f86f6858b 0xf4c276409f8936) (w 0x15fa191cc830746 0x13da1a5c4ed0bae 0x194432a85d701be 0x737)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,34458297019150210945146923),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,80274013634694),(14,562165579976300144974562315531499812175906),(15,127242025229758921382625287),(16,1121523315909451977),(25,1982578),(29,65289410570967669760229511),(32,14362787926),(33,1441184320109928477),(34,896308694488260742),(37,8412728728487013326993),(38,1058459725174530187),(39,1139547611231649980),(40,10588994080701988208666),(41,94904587999884968685109298),(42,117570471193471488694116358),(43,770203506942501000),(46,15435522103),(52,147340799352842),(54,9187523502580377649304),(58,9334975841487306236045),(59,174),(60,1094496220117393614),(61,86871888756769),(65,65289927079803932852248712),(71,1040445877024596103),(72,819742553087795254),(73,1139547609419415733),(75,12550848566),(77,1103514963975757970),(79,40379986153345077082535585059506978962),(81,11807051193449007480864),(82,8707921672962785788108),(86,2213861508018545573910),(97,136128400686889749762659555718424179056646),(99,460080703361113733852280054855622233112601),(102,69521389070625237620080840),(103,626472924476808984064419119286),(105,127242468005662085500534803),(107,8117414157133615882380),(115,86441553675610017862246425),(116,64987511238522682488291475),(117,126458871070816),(119,1117015863494377505),(120,86871888822305),(121,76473745596118426648592544),(123,64383048328715367900954771),(124,8117409665079062012051),(127,4462655047742850250367179798225035),(128,534854175943384603354314457224),(133,963870386016215063),(134,963870386419859479),(139,16644784218),(142,5903674260600472608903),(143,716156463526002742),(145,13577366647034503503951),(148,37782879907591732116840477),(150,1094498419341508638),(151,113808983597131),(153,1008906382692761633),(158,5760432126540293277546574053056535),(160,1134992876326101023),(161,34458075608697675058839570),(162,1139544312226742453),(165,1040449725516537879),(169,138553901629564),(173,1116978477212639263),(174,32644945174223510810738702),(175,626472924476817990714052501698),(182,75264229494199290384801945),(183,599232802892935526924194168989),(185,8043618172539943247899),(189,122407096840658888262115334),(190,117570471175457090184601610),(193,1135035763991093344),(194,614085967338302354055234773127),(196,8117283551094550700171),(197,7674606730971398152332),(206,1094495670428459155),(209,1121523314097250473),(210,8412728724089973891266),(212,12986944727088460570656),(216,75264044999724857205956753),(217,1103514964244193426),(221,9335174031210683621558),(223,1040427732599685255),(228,123709890478110),(231,7674566196924947480715),(237,11621863147636018077725),(238,1878069771875614780),(239,129758144315579),(240,9003105606939157643476),(242,571993285735001815661434486886),(245,129758144315435),(255,8301958157414907936913),(256,75264635322574959376261330),(257,65287861012938631364616327),(258,1032515439619671655611281924127),(267,30225580726326077035724806),(268,1040455773166362759),(269,873790146729820294),(270,873792345753075846),(271,873796743799586950),(272,124804368777350),(274,5829734127279257419805),(275,873791246241448070),(276,873793445264703622),(277,873797843311214726),(284,1026919682631073959),(285,950361788171845811),(292,819750800968704134),(293,74962366992199753001402566),(294,1035927981128999046),(295,1035927981531652230),(304,8966104026902922125513),(305,163834346430474),(308,14362001441),(310,972895730301067431),(311,123708951314577),(312,12550758539),(313,1117015863493845025),(315,1058466323049701515),(316,837765199746654346),(317,130305752514731),(318,1053944579064422538),(323,118210990121095),(324,616567893005278442977163165847),(336,4206308038458818846738),(337,136355079921832),(341,126456320933946),(344,837769598330101906),(345,1089971177462849682),(346,1139547610627408053),(347,123155906756641),(349,29319845736435871566487583),(350,981897974974726225),(351,9187573052624927908041),(352,2535548817783202240660741470543901),(353,1049465171444301974),(354,616567590404884154246386852026),(355,128150416794022560659816468),(358,309514329630138465305336471574),(359,139102986346675),(361,7969808679346279465096),(362,10551803340134145040398),(363,12765556771658043711519),(365,1012654900665982928595003195398),(371,1040449725517127703),(374,8634058098081557733406),(375,5132063721132041249219137427275970),(376,123314123386405014953541657),(377,138554371571893),(379,1094498968695120058),(381,12765583798204147130397),(386,1508759207657734176),(388,1139547611231650008),(389,14462787817083278622744),(390,73446855664506345344983054),(391,310372248648528833011484091986929035346056),(392,65288746528717261354746001),(393,116009685147786),(395,66496823744058005491163275),(398,8596669180440627240992),(399,136351858475160),(400,2974017),(401,5050921699992237396808295236829378),(402,626472924218563573681246240962),(403,136353335009462),(410,136351656599606),(413,57491443542417847953778846112267059206),(414,8412701700842472407194),(421,601709287545056023535320252598),(423,106393073004354200110809120),(424,16644980918),(425,138550948626493),(428,1139547609687875765),(430,37887480772761607317813633261193232520),(443,62871780292669494613074056),(454,1058460275534569670),(455,14499591248083033849922),(461,73753441163577923699622035),(463,1121530463070650568),(464,9187573049875746185429),(468,309521584070553912365539541018),(469,16617114724944771795730637837180223498),(470,12027736550504451858438),(473,927841585306673206),(476,5050921699085469258634026959601832),(481,73450914556265487358607560),(482,1035941177416278150),(483,932347389192298554),(485,202317387866183),(488,6715331001493094449206),(489,75264598429080764441837767),(490,1094495120403849351),(491,13578388964699202461728),(501,986395533261389980),(502,977373488317800582),(503,8523382168583667310797),(504,1008925627570028688),(508,626472924476854024459007885506),(509,1089990971155439762),(510,1139539913509396685),(511,564568668072133516712740069521),(522,4462667441650463633521819805425804),(523,981897982156300426),(524,8634062630277010899082),(525,1053962173263995018),(527,14362820694),(528,1950076232918024206),(531,8670996659618042208395),(532,4746623626894130250691623292198944),(533,76171329741333525503385819),(534,1094492921246458006),(551,114857140170669537048207420),(560,8634058125027579117706),(561,65894426874091641418031132),(562,12987052816778052313120),(563,1040455772025577647),(565,1932097572630552608),(566,125904685858849),(571,1013428126947156118),(574,968360791773462561),(577,1139539913509404845),(579,626472924107896624987082825922),(580,1139547611231617193),(581,73450914551760238665105602),(583,12470512451469814947858),(593,599232500292505204447992463560),(594,981902380739747986),(595,1089988771796639890),(596,1089990970819895442),(597,1089990970954113170),(598,1058470171944280203),(599,1139547609688113333),(601,107212852961311),(602,623984650916158647625929859208),(603,96723215838844011999059999),(604,2434136767347830231678982132613144),(605,344407132494845897770919681258654033838232),(606,68917073743775511530954897),(607,37782510941182860168790047),(615,1139534415279661201),(616,9298212975317508284491),(619,14497112150),(620,12322825909438941618190),(622,71334740861516985543000203),(623,712762),(631,7969961829224621981831),(633,851282596369686674),(637,123314123386405015691821122),(638,8412710712440176369806),(639,117112015798416),(641,8043618185727237677083),(642,136351656902713),(647,24181431311140196295327758),(657,1139547610023633080),(659,8560329705974331457736),(661,9335079445720152088721),(663,8966176086146227085451),(664,69823436044572960352682178),(665,5132066197314092988935067343012024),(666,9187573047126564462797),(670,9335142492817743012045),(672,27808651527870649867649038),(673,27506087995559712257204238),(675,1139547609620979900),(677,1094503917571096746),(697,66196547657538609962229900),(701,123155906789409),(703,73450582442805770187129014),(704,972895730300936330),(706,8707921672962785812686),(709,1585388571379499040),(710,270246216292581401),(711,3984965147614998290464),(715,579421832554398342737652990090),(716,623996742166823858302160109778),(717,1121529913046376658),(722,1121529913046393045),(730,194621209362531),(732,14020088505352482938909),(733,16242229475),(734,16242262243),(735,15705358563),(736,1621361843598311496),(737,37480722275694266527842370),(738,13893132430),(741,1058470170803470504),(744,127558852591799),(745,42041886268590008952327052337996120206),(746,1058466323049865370),(750,8412728714190879137937),(757,8412683685340961161351),(758,7674534665130150518817),(759,1117019166458757153),(760,113813212414094),(763,123615100291544634567647238),(764,7674768860558251925640),(765,128108541313192),(766,136355079848104),(768,564568667813780001796299784328),(771,1013428677307007121),(772,10551785325185745502233),(773,12987070831177367224352),(777,75264192587205291147804856),(778,129207784562827),(779,65289668811875002524770439),(781,37887399680271670017446015595208384655),(785,1026942225236975816),(786,123315045737123898500644930),(787,14020966716625668972576),(790,941344690761965702),(792,1058472916629209118),(793,138554371571884),(795,66496823744058005826723980),(796,73449143448125039587704966),(798,128657223237738),(801,8670987639222433071242),(803,8412728729037172129949),(805,1441184319908610073),(807,9187573052623585460403),(814,8412701696994047139994),(817,1040455772629491847),(818,118211795427475),(821,1121529913650462901),(823,8966113033551817031834),(824,75264192600716640590979254),(827,1117027414004367540),(829,1135043461982617780),(840,15053083658781287170102),(842,1058459725644292241),(844,126457663111246),(845,128658296979562),(847,8966153565948462940307),(850,972895730972352647),(851,1139547610359202005),(853,76473745614134474224230584),(858,1116979579208007713),(864,68917073721247615507734673),(866,571997215002192502084613578894),(869,2031846),(870,14351864145614343323654),(871,8486466158039661658246),(872,14499438098204019736582),(873,23576488605835282509545478),(874,213311967100962),(875,14942159955973048975366),(876,15089733908562725388294),(877,224856839192610),(878,3481969),(879,3514655),(880,3547451),(881,9298217483321558556876),(882,216060746170402),(883,104576031409769848825667615),(884,3318029),(885,9731956875),(886,9298276039463032750258),(887,1121523315238314134),(888,1058459725174284427),(889,118477903405421912725274630),(890,56825306493165181198278796),(891,66499000698567076326113426),(892,3449113),(893,3514649),(894,86444911428887246354432014),(895,1040455772226838663),(896,3416349),(897,56826413324833400894414988),(898,3547421),(899,65894353330339971014918343),(903,1121530462063755417),(904,3547423),(905,14757935753601934344246),(906,14462787848422581518390),(907,819754099772031030),(908,3187015),(909,222108060123170),(910,120960977133715),(911,113811668459574),(912,133605831155925),(914,936862535235289233),(915,1135043461982617785),(916,3219811),(917,68917073743777711762563266),(918,65289410557456870878118033),(919,1040450275608510671),(920,3416379),(922,126458468417626),(923,37782916774041237999403034),(924,3350845),(925,711649014735487006),(931,3547457),(932,1139547611231527100),(934,932356186829086859),(935,175934276075552),(936,5132056289260196125301374752891025),(937,15052993570294320398402),(938,1035908187906162790),(939,1445708812606111775),(940,927843784329928762),(941,1040445322906624081),(942,1094503917570711699),(943,8966135553199758000274),(944,4612203982417885093917),(946,3481935),(949,5756041752418271371295),(951,1116972981198831736),(953,2892119),(954,37782879880570134554337340),(955,6973711533059362496566),(956,124807925784691),(957,8043600154838469697559),(959,1026940026280878283),(961,614091709883496945490031198354),(965,40380067307745012927016967075641491650),(966,1441220604195176480),(968,26296350451642499535708185),(969,9187573052624592257192),(970,2176968025368684634138),(971,1715940181464776736),(973,8080642292017880490119),(974,136351858475181),(975,3416427),(976,9298167939323516395550),(978,68917073725751215135105169),(979,123155906691105),(980,11585118278274758623261),(981,9335038907827223019674),(982,12215115830),(984,76472823218374094898806817),(985,139104060407989),(986,68917073748282960992985282),(988,61356564428173929672564767),(989,1135030259721445407),(990,16644751504),(991,120960977551507),(992,626472924144776597936163848386),(993,3984965147614729855008),(994,37783211994004011390222362),(995,1013429227600052344),(996,3449209),(997,8412710713539151020189),(998,1135026962529263709),(999,1117019716349272262),(1001,70730204160228680669446282),(1002,1441184320109936669),(1006,1139547611231699154),(1008,1139544312092827861),(1010,1053963273782313099),(1011,1589821252104241226),(1015,133605831188693),(1017,990912328639283339),(1019,1008893188151312417),(1020,1013426478418354370),(1023,8966176092743297212554),(1026,8486475169637500305608),(1033,29319845736439718850330655),(1037,9298280542513307295960),(1038,12765561280206010277919),(1039,9335115465721481019580),(1042,8966135551550423122054),(1043,1121523315976560841),(1044,29319845736440270149992480),(1046,68917073748282959448973457),(1049,1013430876934611147),(1050,136353804419100),(1052,70730278001249820706267283),(1053,37782289436121743336136726),(1055,477436539572674570),(1058,133605831123122),(1059,1139539913106628796),(1065,114363102060679),(1068,96722773211589328304013344),(1069,9335151500564874297500),(1072,76171514204267913856876744),(1073,16643448862),(1075,1932097572362117152),(1076,113813011087499),(1078,819735405792378934),(1080,837749804301860922),(1081,23879015370781403396653070),(1083,71637267482341324170477710),(1084,37783211944481459865616416),(1085,183),(1087,981864992377716826),(1089,1008886590141939808),(1090,37782879903082083833348125),(1091,1292583126337929242),(1092,37782879903081534077534237),(1093,1058466322848080019),(1094,1914098568290648138),(1097,1139547611231117459),(1098,1134987379708313724),(1100,1441255788298625049),(1102,623988277582909994478114914452),(1103,128106460790951),(1104,123157516910679),(1105,136351656902680),(1106,9298253517067185127626),(1107,9187577560622870315190),(1108,601707171482019217629267410998),(1109,68917073739262015829180573),(1110,62871780391747587306209334),(1111,127008761372807),(1112,3579078221848289452046),(1113,56221766037669437796352171),(1118,71032730812567764683939986),(1125,1094498968694907027),(1131,15436791990),(1135,8043618172539877081231),(1136,819735405792378983),(1138,1035927979652366470),(1144,126034464707929516676702239),(1149,1094495670428213395),(1153,67707963312575267686416417),(1154,1139547611231649965),(1159,1026919682631098536),(1161,11806479189566818615319),(1162,4611951761044053114905),(1163,29319808829433625723527197),(1165,29319698112917294823981070),(1169,1139547609419391129),(1171,15369650290),(1172,1062978719373934731),(1173,104576695564622343550132250),(1174,4624921765511848427887129443590280),(1175,9298140884736309698590),(1176,136351656935452),(1177,138552827887740),(1180,9298140911124588765262),(1184,75264192533107112520671264),(1187,968374535803076641),(1189,13892722831),(1190,4612167953620262150173),(1196,601708682971488271426215608514),(1199,1121520016703488160),(1202,16644980966),(1203,75264044999738604926918859),(1207,9187573042178493685946),(1210,1094495120471548102),(1211,1504255607157899334),(1213,1026942225639678146),(1214,113813011112078),(1215,16644882614),(1216,3383583),(1219,626467483757186866425871523994),(1220,1711436585058926652),(1221,10551947470165694996502),(1223,15571148995),(1225,8264979067335235330075),(1226,1094503917638443206),(1227,8412692696941886718105),(1228,1585320401054597151),(1229,1589788262728417302),(1230,9187568539678377894089),(1231,3383611),(1234,8634058125577939419334),(1237,76472675437228434505547921),(1239,38219138714800128892264596842663231622),(1240,136355146809450),(1241,1094495670428688586),(1242,1121523315976298665),(1243,851278747542053002),(1244,8412692695292820635790),(1246,1040445877025063113),(1247,8412670175645416308881),(1249,136354475982944),(1251,10551947470165694996494),(1254,16644489303),(1255,16644751542),(1256,68917073721255315042222240),(1257,8965991420966902775942),(1259,118211527385238),(1260,10551974489564368805902),(1263,2629947),(1264,37782510797050629058805791),(1266,1044962122311065775),(1267,1139547611231568050),(1269,963850593868234838),(1271,3514721),(1273,1445708812874547232),(1274,873796744135131270),(1276,37782879880570134352855066),(1277,68916852324294334302339214),(1278,3383643),(1279,2892123),(1281,2580767),(1282,707150362641645626),(1284,1103507265045233832),(1285,68917073748282960456048834),(1286,76472970819351584162988192),(1287,1040449725382910154),(1288,9335079445721964413122),(1289,9335079441323112546492),(1292,8966135548799832473746),(1293,14765744323),(1295,136353267761230),(1296,117659959279646),(1298,1121530463137374361),(1299,9335079443522806939842),(1300,3416445),(1301,8412710711340798976150),(1302,14315123807345938333762),(1304,136353804435486),(1305,123709622239385),(1306,136351656951838),(1308,16309330098),(1309,14430003350),(1310,136354475720800),(1311,1139547611231699122),(1312,1094504467595583658),(1313,3383631),(1315,29319698112943135964528654),(1316,3416411),(1317,1139547611231748312),(1318,8523422700980246069390),(1319,62871780463815627174445190),(1320,8486470663288824971398),(1325,1094498968963571890),(1326,73450582456316567458594962),(1328,8670987641972487217325),(1329,1013428677710037149),(1333,123159598211216),(1334,3383659),(1335,1040445877024571527),(1338,65289669010057027776749704),(1339,8523413684433464967302),(1347,66498483964537087903039633),(1352,990912328639144095),(1354,1630371791766306890),(1358,1711498158918238268),(1359,1058466322848465038),(1360,129207784038539),(1361,76472970792326687528386754),(1362,118761685377159),(1363,601707776166416069465973735574),(1364,139102985756733),(1366,76472675473257231524511897),(1367,62870046285209169762017416),(1368,972895730905194646),(1369,1013428127551529110),(1370,68917073721254765286482070),(1371,1094495120404332698),(1372,1040449725315760270),(1374,8966144560948835467414),(1375,118211594215559),(1376,8412710711340798935190),(1377,4612172457219889520669),(1379,8412728726839155589314),(1380,968389382498336903),(1381,1040455773166624934),(1382,9187505493132019597506),(1384,69823878766432928203858114),(1385,69823804979453883109982342),(1388,8412728729038447247554),(1390,96218408665131),(1393,1139544861848600780),(1394,8043618171438351753274),(1395,1044962121573064870),(1397,9298280542513307254996),(1398,123709555318944),(1399,136905573728361),(1401,139104060407869),(1402,1094495120471548054),(1403,4612208486017445355549),(1404,1139539913039519898),(1406,1094498968963555482),(1407,1058466322915647686),(1411,995408227322675336),(1412,1089990971021205705),(1413,129207784546474),(1414,12987070831177165439005),(1415,120410617782426),(1416,14362787984),(1418,12765561280205473407007),(1421,27808651491856696322809878),(1422,119861130215514),(1423,127007620407462),(1424,1099011915513651410),(1425,1292566082363932698),(1427,1121520016703504534),(1428,8634067138824709456076),(1433,187),(1434,8412728726838417309849),(1437,10551803340134145040406),(1438,62871522074282909435568268),(1439,1040449725517127830),(1440,12765709902292852490266),(1441,114363102093451),(1445,1053955570891857998),(1446,1026942225639629000),(1448,1589814654229102662),(1449,130306826453197),(1451,8523413693231168536710),(1452,1094503917571063974),(1453,1094503917638443174),(1454,29319698112917294823981078),(1455,1657384043480358991),(1456,4206308040108220506130),(1457,61057026490673648194666635),(1458,1585320401054588960),(1459,995415378779332754),(1464,1139539913509036205),(1466,1094504467595583690),(1467,12322906976431257542726),(1468,12322906976431257542670),(1469,1585320401323024416),(1470,4612231007314788188192),(1473,65289853400915678606860424),(1475,1139547611231781052),(1477,13892706443),(1480,1008925627905581208),(1481,1053929182612791326),(1483,65289927304997658451706002),(1484,1139544311555875029),(1485,118761685926023),(1488,123708816728209),(1489,8412728724089973784721),(1491,9298276039463033012434),(1494,1121520017039089872),(1496,990912328102027403),(1497,1058466873409249419),(1498,1135036313882042570),(1499,130307229155533),(1500,4612208486565456117789),(1501,1139547611231781084),(1502,963872035687309342),(1503,1094498969366208720),(1505,1013412181545558074),(1508,1121529913046130869),(1513,9187577560622870356153),(1514,1873550777474736160),(1515,56825306493165181198278795),(1516,12765628834750780792858),(1518,990912328639144093),(1523,599232500292500697545736077446),(1524,1139544312227045589),(1526,129758144512075),(1528,1139539913106366621),(1529,37782879903088682245521440),(1531,1117019716348870822),(1532,8707921672960638042284),(1533,1878069771875745852),(1535,614089292400864661346956189867),(1537,9298217465724473000070),(1538,1116991675178483832),(1539,6715326496793754263686),(1544,544757697290793403921059741836),(1545,124806650757288),(1548,1139544311555596466),(1549,61057653792573688533327926),(1551,118761684885575),(1553,1099011914909573335),(1555,9335079443521531822237),(1556,1094495120471548039),(1557,1012654900665982928595003260938),(1558,990912328102273181),(1561,8929206035155875692742),(1562,1558361475721682970),(1563,1040418382992457758),(1564,1121523315976626377),(1565,972895730301067417),(1566,1094495120404078731),(1567,1040450275608436886),(1568,1139544311555612853),(1569,68917073707745065244491800),(1572,37783211944482009621430304),(1574,10671554584),(1576,8929251052458102587560),(1578,127008761258150),(1579,3579064710502537543712),(1580,1135043461982617789),(1581,601710194387062244390360170690),(1582,1040450275608019079),(1583,29319845686869884500394006),(1584,100066162270238),(1585,8265123242997524987979),(1586,264946977058585753522872246294),(1587,777500098112323837167787278395),(1589,8929264583050610270409),(1590,963853886832238615),(1592,15101239470),(1596,8560329705972183711912),(1598,1035926881885814886),(1599,1094502817254269129),(1600,1094495120404390089),(1601,9187505488733838868674),(1602,1094502817254269082),(1605,990912328638898323),(1606,1842027227270045730),(1609,1441184869798633497),(1612,1139539913106604205),(1616,138555110088899),(1617,136354073329754),(1618,15436529779),(1620,1008919576832491553),(1622,1058466873409659027),(1624,1058466322915647623),(1626,9187573052624927580329),(1627,136354073067610),(1628,73450656238788712510881960),(1629,138555109589116),(1630,10551974491763392094230),(1632,136351925583930),(1634,126456052252696),(1635,1094503917571096749),(1636,1053965468711075873),(1637,114857251076358489888112700),(1639,66800715464475091397607563),(1640,9298140900131283918875),(1641,9150593986187239162008),(1643,1040450275608486038),(1644,69823878775441777262977166),(1646,581900130890490747562029564038),(1651,10551803339584254976022),(1654,1414224295265525786),(1656,11584825526706189361181),(1657,11585118260681968443421),(1659,1414224295265525810),(1661,981871590654828571),(1665,12322906979730530623558),(1666,1139531116342124698),(1667,1035914782559707169),(1669,5829828728713110102049),(1670,62871558931738411075223692),(1671,851282596570955932),(1672,133605830647955),(1679,1094498968694874259),(1681,65289853522512868277403784),(1682,13960339651),(1683,14497276099),(1685,564568668072129022462250311874),(1693,8966171583096624423118),(1695,601708682971479263127449272524),(1700,133603750527158),(1701,1414215499172503602),(1702,954879131560116373),(1703,1058470171273437386),(1710,27808651527885493341773846),(1712,1589839395119923259),(1717,981871586695659553),(1718,159),(1724,126456052301854),(1725,1008926173902356513),(1730,16644177975),(1731,16644489360)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13b41a585d71195 0x1faa1a5c39b0d46 0x8343604207840e 0xf6e1048414874f) (w 0xfcc2ab83050895 0x1532182c5550aa2 0x26041f987850b16 0xc140b581d50a1e)) (q (w 0x33cc50182d4860b 0xb6e16d82f085ab 0x16aa20ac4710719 0xdcc42744238ade) (w 0x202c1b78808888f 0x1464410868308df 0x14061d387de88e3 0x195219bc3370d91))) (q (q (w 0x14c22aac4cd0986 0x121c525458b8776 0x206428044878612 0x1a242374501901e) (w 0x1404078446f8066 0x10dc4ac4501989a 0xb142f983a315b2 0x310a2cec5571282)) (q (w 0x203c40c86a90cd2 0x195e23885a708de 0x169c32b82c51885 0x206424388230b3a) (w 0x11bc280880d101e 0xdbc45142c588e2 0x3312162c809058a 0x2ccc03b82c506de)))) (q (q (q (w 0x11be5ac8032858b 0x11c62ac855b1459 0xe8a280c7490065 0xca2cecc8312de) (w 0x814019465794b6 0x198608482c4840b 0x15422e6c5cd1411 0x196401946798ada)) (q (w 0x1d2628c88048cb3 0xd261a482990655 0xca3a5cc5b0065 0x1e45dd476793ce) (w 0x19863308c6c8edb 0xca049cc830125 0x1e4025469f8d3e 0x181e28d860707fe))) (q (q (w 0x28d21ffc52d07fd 0x1ab23ebca31128e 0x16c45de8ba30cd2 0x1f5c427852d0c0e) (w 0x9a2096c1e9025a 0x3c4418860708c6 0x15ec03d81ed08da 0x20d429683ff03d2)) (q (w 0x4b40f688310c0e 0x3c403d846d03d2 0x91403b412d8af6 0x1f8c0f887de848b) (w 0x6041a3832a87ff 0x11b60438b6288c7 0xca0f7c1ef1109 0x16dc33545b19482))))) (q (q (q (q (w 0x126e24d80328c0f 0xca153c2a70065 0x194c01942a98552 0x194632880328ca7) (w 0xca32ac6550065 0x18ec33b45b78b6e 0x19de4e980328cd7 0xca2dec63b0b79)) (q (w 0x18ec15946498c92 0x12a631d84a88567 0xca333c6670065 0x124c019466d8cda) (w 0x125e24b80328927 0x129a24cc4990065 0x18ec25544a78c76 0x128625080328957))) (q (q (w 0xca24fc49f0065 0x19a4019464d8c9a 0xabe15780328cd3 0xca156c2ad0065) (w 0x18ec04d47d7956e 0x16ee31d85ba8137 0xca3efc63b15d5 0x2e9c019480595fa)) (q (w 0x20665dd80329013 0xca418cbe90065 0x14d401947e18fc2 0x16662cc80328a6b) (w 0xca41ac63b1865 0x265401948379732 0x1fbe3f78032907b 0xca421c8450065)))) (q (q (q (w 0xafc01945a58b4a 0x21165ba8032857f 0xca42ec63b18d5 0x57c019487592ea) (w 0x2246633803282bf 0xca451c63b1611 0x18ec17741e183c2 0x92e125803285df)) (q (w 0xca390c7210065 0x18ec4ce426184c2 0x23ee47d803291ff 0xca48cca5d0065) (w 0x229401948a7914e 0x22a64548032914b 0xca40dc63b1035 0x2efc019491d97a6))) (q (q (w 0x24fe51f80329277 0xca376c6ed0065 0x30a401943c38786 0x254e61180329283) (w 0xca4aacb870065 0x306401942f785ee 0x2566650803292af 0xca4adca190065)) (q (w 0xfe40194961987a 0x258e642803287f3 0xca4b4cc810065 0x31fc0194971957a) (w 0x13e027803292eb 0xca4bccc410065 0x1d7c01949839792 0x6ee0dd80328ebf)))))) (q (q (q (q (q (w 0xca2a5c54b0065 0x32d4019419d833a 0x263631d8c50930b 0x25924c8ccc70065) (w 0x2c8401949658c76 0x1e2e3c58032932b 0xca1d0c3a10065 0x2a9c019499d9a3e)) (q (w 0x268e31d8be69343 0xd424d3cd110065 0x1e401943518c76 0x15fe2bf803280f3) (w 0xca4d4cd3b0065 0x34fc01949ad9366 0x26ee6a480329367 0xca430c63b10c1))) (q (q (w 0x32e4019464f8c9e 0x128e31d84a29383 0xca1dcc3b90065 0x292c01947dd8fba) (w 0x27265ad8032938b 0x14f231cc6390065 0x18ec1fd453d8c76 0x272e51c803287f7)) (q (w 0xca0d9c63b0365 0x166c01943d387a6 0x241648280328b37 0xca449c8930065) (w 0x1224019466f8cde 0x14be29780328913 0xca465c8cb0065 0xc34019442b8856)))) (q (q (q (w 0x1e4e3c98032861b 0xca067c0cf0065 0x1ffc019409f813e 0x14ce29980328fff) (w 0xca3aec75d0065 0x122c019439b8736 0x1e0e3c180328917 0xca191c3230065)) (q (w 0xc2401942898512 0x25be4b780328613 0xca412c8250065 0x10b401949d395ea) (w 0xd2e1a58032885b 0x5ba1eac3d50065 0x1554019416f8c76 0x121e24380328aab))) (q (q (w 0xca2cec59d0065 0x1db40194145828a 0x4b609680328c77 0x12a019c6070065) (w 0xf3c5bb4607905a 0x1e142c78a43003a 0x232446785a10c42 0x21ac46088bb117e)) (q (w 0x763428689116e 0x1fa20edc1db0f51 0x121437343cf8d12 0x35c0d381c68b1f) (w 0xf1e1e3807681af 0x22ea3b6c6891169 0x7623d4c8c91a06 0x2e43f441d98102))))) (q (q (q (q (w 0x23240f5832e905b 0x5dc17d8bd90c8a 0x10f42ab8575117e 0x33dc30c41778862) (w 0x221462488c90c82 0x11a40bb88cf069a 0x283c37089fd1176 0x167c652878f0f0a)) (q (w 0x10f421888c103f2 0x148464185191016 0x13e42ab88b506a2 0x20ac46288b912f6) (w 0xf0412085e482ef 0xe5c28c82ee83d7 0x2ccc0bb41f9873a 0x22fc48b884882ef))) (q (q (w 0x32641f9840706e6 0x5dc3d986c906ca 0x18a459988b509f2 0x231445c81f91182) (w 0x2cc3f441779056 0xa0c35185e10522 0x1ecc36486c30e2e 0xc742ef41f9936a)) (q (w 0x2d4c50784e51176 0x7e430f84390866 0x8644da8213008e 0x157c45f8ca506e6) (w 0x16f41cb84f90aae 0x20ac0fd859502ee 0x32f20bbc3510a42 0x212209ec171027a)))) (q (q (q (w 0x1c141bc813d06e6 0x167c3c787470e22 0xd44290880b02ee 0x20ac1a284f903f6) (w 0xd4209ecb33116a 0x4f40bbc8c10a32 0xd4209ec8cf00ee 0x7e645c88c51906)) (q (w 0xcac4c48175107d 0x19043708a290652 0x31243c787870cbe 0x230c0fd8567161a) (w 0x22d4415834509f2 0x5dc0fc813d1666 0x5d61cb8cd2827b 0x4f40bbc6870081))) (q (q (w 0x7e629587e8827b 0x19f4466851902ed 0x129c64183348507 0x71c0e2843501b6) (w 0x4f40ca88b9118a 0x10d464140db8982 0xd5c6a681c3066a 0x30b45ee84c101b6)) (q (w 0x4f40ca88b9118a 0x1f2c28e835081b7 0x22e4462817701b6 0x148419a40db827a) (w 0xd4206dc17701b6 0x3042177c1770a42 0x161c36483590882 0xd441af8c830a26))))))) (q (q (q (q (q (q (w 0x10409e88b9118a 0x52c43642fb8d0e 0x71c0b5819103a6 0x3e41fd87e900e6) (w 0x1e3c3888ca5027a 0x233c1a88c830c16 0x230427c80db117e 0x3e646288b90506)) (q (w 0x3e460880730fd1 0x231445c8c83027a 0x7cc17d83510a26 0x230440586870082) (w 0x306c03b40f98506 0x1aec31f882907e6 0x28a42ae834110f2 0x720a5c60b0f0e))) (q (q (w 0x283c45d846903be 0x3e44bd843d0862 0x32941a88c830296 0x10417d88cf0aba) (w 0xbbc40581f30d0e 0x22e446280db117e 0x212414188c109f2 0x271c03e882c803b)) (q (w 0x320c2bb843f117e 0x1a1c3c7841f0e22 0x230409e84f90b3e 0x7445a88490506) (w 0x231445c897b0aae 0x212414188c103ea 0x7dc415401d86a2 0x7f4460858301b7)))) (q (q (q (w 0x7e446040f99016 0x52e45c88c503f6 0x19fc46340f981f2 0x7de3d6813283bf) (w 0x3e607c882b0b06 0x22e4462852b0265 0xf4431b886c83f3 0x2ae05580850116)) (q (w 0x284c10141fb8166 0x79c1e881b50372 0x2ac0fd806b023e 0x24405d88b9118a) (w 0x26ac55687168157 0x2ac01a803d07a2 0x2ae07c81e903f2 0x2ae055814b1055))) (q (q (w 0x36e05580db1015 0x13043f0899503bd 0x12f43a88283119a 0x23045d084cf0362) (w 0x7a445c88c503fa 0x36c055880b01f2 0x36c0f8884881b7 0x2ae3f480ab1016)) (q (w 0x7b406dc7ad1091 0x7a405d40f99056 0x21b408e81328297 0x1ac0f481b501ea) (w 0x47c09941ed81f2 0x1ac0f481ed02c2 0x2e0c5d141ed81f2 0x231421d81ed166a))))) (q (q (q (q (w 0x7b607c81e91172 0x52e0f4814b0166 0x22e042808b10d9 0x17740a580f50266) (w 0x7e646288b901f2 0x3740fdc02710d9 0x7e4187816100b6 0x7a445c88c503da)) (q (w 0x2cd20f6c14b01f2 0x21b406e813303fe 0x3e445c88c5023e 0x7a40b0802702d2) (w 0x7433741f98296 0x17c02d81390386 0x34042806b0112 0x5a40b0802703f2))) (q (q (w 0x760a580f903d2 0x3e40f6806b0179 0x23444b416983d2 0x7407a816910da) (w 0x12d200ec0f90296 0x79c37a861b05a2 0x5640aa836d030e 0x39407186548297)) (q (w 0x7fc141872702ab 0x23140a581330362 0x3e405581e91172 0x5a61ce801d02b2) (w 0x7a445c88c50c01 0x22c0594187873a 0x5a40c3813303db 0x52c0f6416983d2)))) (q (q (q (w 0x23140b48b350266 0x3e405581e91172 0x2cd40fb414b803a 0x22e4462814b00e6) (w 0x474436414b81f2 0x47c0b180f5036a 0x3e4035814b03d2 0x4742ee8132823b)) (q (w 0x47607c88b9118a 0xd9c0c881fb0165 0x70c0e580dd05a2 0x23140d8857d0f3a) (w 0x3e405581e91172 0x47c04280b282d3 0x4740f481690266 0x4ca00ec01d029e))) (q (q (w 0x231408f80858c02 0x47400e81e91172 0x740438896803b 0x7608e81e90166) (w 0x53e0f4811d0165 0x23140a7808b0109 0x3d407e811d1172 0x52c0f4801d02c6)) (q (w 0x244099401d81f2 0x31640aa886c810b 0xf6c29281cb00b6 0x191c2d4815706a2) (w 0x2bc05480850362 0x2ac0f488b9118a 0x7401a803f01f2 0x3e445c85dc80b7)))))) (q (q (q (q (q (w 0x2cd42d44085918a 0xfc32380730162 0xe8c21b80b88117 0x231432a87830cd2) (w 0x2d9c34384f31172 0x1040c4806b0f96 0x534090811f0232 0x1ddc09983d103ce)) (q (w 0x3e40f488b9118a 0x7401e8035007e 0x47a048c08500b6 0xf440f3814d17ae) (w 0x7401a80f903d2 0x214099809100b6 0xa5432a401d8fd2 0x2160d889ce80b7))) (q (q (w 0x231445c83a703d2 0x2302048c7e901f2 0x74405809103fa 0x2a610687a48123) (w 0x231410683a70109 0x124c0d240859172 0x1fa2055c4ed0a62 0xd4403c4085810a)) (q (w 0x2fec39f40af939e 0x3e628d85aa8163 0x235a08cc36b18f1 0x273a08ec97f0a32) (w 0x23e208fcacd158e 0x48600580111a16 0x29da099c0151259 0x52e002801115a2)))) (q (q (q (w 0x77a0a7c6790f61 0x25fa0aac8c51366 0x15c42ba81550916 0x55646688b9118a) (w 0x195c4d380df12e1 0x320c4bf40df9232 0x126c58788c51172 0x11a45a885a082af)) (q (w 0xbfc5dc41698122 0x20ac46788090c26 0x5a446080850ada 0x21d413083a51176) (w 0xe8c2ab83f302ae 0x20142a887d7161e 0x126c45c809112c6 0x23142df89530cb6))) (q (q (w 0x2d4c19b8b0e82af 0x146456388090ad6 0x61e39086570936 0x14dc4ba85e312fd) (w 0x21d40c387210fba 0x22a4092802d1172 0x231406f8551033e 0x2c320c4c49b09ee)) (q (w 0x21240c488cf1336 0x1544548882b02d6 0x13dc081809117ba 0x61c46084f90936) (w 0x22e446280df10ea 0x21b413b81568313 0x2c3c64189411366 0x195c157849b1172))))) (q (q (q (q (w 0x1fa20dac8c501be 0x1f427b8025016e 0x2440e981d50206 0x1e140cd89811092) (w 0x10fc4a084f90b3e 0x67c2c988a9086e 0x20240da816b032a 0x231406f849b0122)) (q (w 0x66e3f785570b2a 0xedc46685e303bd 0x66c51387dd12ea 0x250455f81871182) (w 0x126c45c819f1152 0x55a0cdc8c501be 0x2afc01785e302aa 0x2024462897112c6))) (q (q (w 0x55624d87ef036a 0xdac13b814b02ad 0x126c587815510da 0x231406f8657055e) (w 0x23020a5c19b0fde 0x61c45d815598ae 0x22a44a083bd09f2 0x6241f9819f074a)) (q (w 0x37c0a589ad0aa2 0x126c46288b90122 0x16fc3c581548297 0xe941db83c11176) (w 0x22e404884f71592 0xfcc0a5849b118a 0x5564a084f9135a 0x13e44d6840d069d)))) (q (q (q (w 0x1bdc04288c11282 0x74c4c08785000e 0x24404b81311092 0x15440b581550206) (w 0x29bc1a741578936 0x2d7422f81570b7e 0x2144c088c10f0a 0x4c442486f703a6)) (q (w 0x13e404b81550206 0x24400383d51282 0x126c2a8816b0296 0x1354349871282ab) (w 0x181431a86a082af 0x290c53687c90892 0x14143ea873d0e82 0x233462b88c10a36))) (q (q (w 0x1fc040800302ae 0xf1446488730b9e 0xe8c20084071176 0xf7c27c865b0996) (w 0x274c4158655074a 0x38c45a884909ee 0x6740cb80dd11f6 0x18c0aa886d017e)) (q (w 0x26b42a883f302d6 0x22e404888b710d6 0x52c2d9849b118a 0xcac32d805a8007) (w 0x24445a834d1892 0x19bc0b58097119e 0x1f2c5138b4d1056 0x1e3c37085570936)))))))) (q (q (q (q (q (q (q (w 0xc3da88c116ca 0x13e445d88b9118a 0x16dc464405b8122 0x16cc4678a9512fe) (w 0x20ac67380da81c7 0x1c440a580e30af2 0x2d943c28a6d0f1e 0x22ec45c87b51182)) (q (w 0x202c28e809109f2 0xe5c56081030a3e 0x231424d800300b6 0x2122071c097116a) (w 0x19bc0b58c5f03c6 0x2b0408180e307e6 0x244234805b072e 0x1ed446085570936))) (q (q (w 0x22ec45c88c50006 0x40c09586fc80b7 0x152420789710442 0x167c3c787110296) (w 0x22e446287b51182 0xc2ab84f90122 0x38e1ea807d00b6 0x75411081971091)) (q (w 0x38c3eb816b1686 0x52c27e807d07aa 0x167c3c7871112f6 0x22e446287b51182) (w 0xc2ab84f90122 0x317c424405b80b6 0x21b4456819908be 0x23042ea888b02d6)))) (q (q (q (w 0x9843978ad90b7e 0x126c46288b90122 0x250400185570296 0x38e02d89d30206) (w 0x233c2b68b7b1181 0x260451487850b72 0x186459d861f0e12 0x258445a88491056)) (q (w 0x21b413b81990a5e 0x155c048854901ba 0x274c08189410006 0x126c02d80e31176) (w 0xc2ab816882ab 0x38c43a88bb074a 0x16c0aa87d707e6 0xd340ee870882af))) (q (q (w 0x225c1b588b51676 0x2142b6882b119e 0x212432d81571182 0x8844fa812b0caa) (w 0x2440aa87d70826 0x155c0a5849b1172 0x274c08189410006 0x11ac3ec412b80b6)) (q (w 0x22ec2ab80910d72 0xd3456c88c101c6 0x289c46787cb1056 0x21d40a585bf076a) (w 0x22e400188c500b6 0xa245be88cc81c7 0x22d41a680e30cb6 0x274c2ab849b0122))))) (q (q (q (q (w 0x23043e5882b0bae 0xed451388cf15b2 0x16c43a814b0b7e 0x4ac45c8003118a) (w 0xbfc3c64003812e 0xd44641804080b7 0x38e46288b90d0e 0x4ae0c7819310d9)) (q (w 0x19141e58aa90655 0x1e3c370854518ae 0x1e2436e878513fa 0xd04676414b96ca) (w 0x232431486c90c32 0x233c0a583f307ee 0x230c2ab855d08e2 0x1e3c37088b5116e))) (q (q (w 0xcba0a5c09116ca 0x20745ec864504c6 0x1b3436b87230296 0x1e1408286e113fa) (w 0x11a45b28b5d0f1e 0x336445d808100fe 0x24445b886b00fa 0x32940c0839d118a)) (q (w 0x22d40bb85211016 0x23040718849012e 0x33620a5c4f90506 0x11a445d87e9012a) (w 0x604652814b1236 0x2304462809109f2 0x225c071839d0506 0x5dc04b88b51092)))) (q (q (q (w 0x117c1f783b28297 0x1b74227812282ab 0x48e3c38a290f12 0x101c3208a9d0885) (w 0x48c46188c900a6 0x1e3417f87e900e6 0x202c467864b068e 0x1b8409e85770a42)) (q (w 0xfbc45d87871452 0x5542d1878f0e8e 0x13e404880e302ee 0x22fc65282831182) (w 0x14e04b88b50296 0x246c0eb810700a9 0x1b5403980b700fa 0x22dc43588c30fd2))) (q (q (w 0x1e3c3a3864b0e22 0x26d41f680910b46 0x202c42485bd0432 0x38c0aa813d0a42) (w 0x22d414188c109f2 0x52c45f8177012e 0x110a05bc897194a 0x101c31488470372)) (q (w 0x15dc02980b715f2 0x52c45f80e3027a 0xd8c0d1871680a7 0x1ecc551881f09ca) (w 0x6fa05bc8c51172 0xcb4436807d04ba 0x5ac0c983471236 0x1b84462833d0f7e)))))) (q (q (q (q (q (w 0x233c04885a30f1e 0x14c21c842f016e 0x230427c8ca502aa 0x212444b83970506) (w 0x4f42bb8097116a 0x5dc0a588bf01c6 0x14e44b837306a2 0x249a04bc687083d)) (q (w 0x2de11b89cb0476 0x23144f2868518f9 0x8c42e382370d12 0x2da071c5c9046a) (w 0x2ccc03b80e306de 0x38e1068422816f 0x22409ecd0b1105 0x1f9c2d0414b8f4e))) (q (q (w 0x2244df845682ab 0x262c0c0888682af 0x2c7c24b83a282d3 0x2a7c42985f10b7a) (w 0x2dc01385e70712 0x16403181c2830f 0x24d40b488da8313 0x55e05b8156832f)) (q (w 0x235a0ccc209062d 0xbc016818710f6 0x61e43d80e10272 0x5520cdc46f11ad) (w 0x214c22e845f07e6 0x106a0aac027005e 0xb4002845d0336 0xe742558027005e)))) (q (q (q (w 0x38409c8187094a 0x26fc392413990f6 0x124c27580e10712 0x5a0c3c0b70272) (w 0x61c03b80e10132 0x5a0cdc139024a 0x4940cd845d0822 0x61c09c84eb01c2)) (q (w 0x6762ae81548337 0x5120cfc6110525 0x96c48789570596 0x67c5b8829304f6) (w 0x51605b89c5063e 0x51439a819d02a5 0x61c3fb848501d6 0x1174016846f0046))) (q (q (w 0x9c2f883a307ce 0x1a941c4849309d6 0x1dc1b5813909ce 0x38443d819b026e) (w 0x24bc0aa4145816e 0x236a0aac85710aa 0x32920c3c5a11aba 0x20d41c48a6b0b16)) (q (w 0x13602680768337 0x13ac0a2887b0335 0x26320cdc13909ce 0x67e11382290456) (w 0x38443d8389024a 0x6d605b8139028a 0x5a40ce8b3311d1 0x2ccc0cb419d8206))))) (q (q (q (q (w 0x22fa0cbc103033a 0x5540cb819d8d12 0x11741f98145090a 0x21ec0da8137004e) (w 0x55609c84eb01c2 0x1a9c565860d0d85 0x9c22e815506a2 0x6cc43d81b5026e)) (q (w 0x51441a84c301c2 0xc4c09c84e709d6 0x5140da82b6828b 0x4e4275819b0de2) (w 0x874110861c828b 0x2a7c2068027009a 0x13ac0708389028a 0x2b2c652404d8272))) (q (q (w 0x21ec0aac313028b 0x4e4026849b0b7a 0x65e09c84eb10d2 0x16f40cb840f02a9) (w 0x13409c887b0936 0x65e013846082ab 0x1f8a0cdc87b1af1 0x2dc1c48493137e)) (q (w 0x66c27584e70a62 0x21ec63081390712 0x250c0b488e88337 0x22fc0b488b4836b) (w 0x2b4c12741b98d12 0x6e20dfc02d06d6 0x18c0cc81bf0af6 0x29ac044845d07e6)))) (q (q (q (w 0x16040168137134a 0x66c43d84850206 0xe7402685bd01c2 0x13ac41a84c3098e) (w 0x18e0aa813909ce 0x6260f481890af5 0x16f409c80630289 0xe7a031c87b009a)) (q (w 0x357439a41458cce 0x155c24281b98556 0x33046ae8cb6837f 0xe8c2c483e7138a) (w 0x155c0df8531086e 0x2dc1c48493090a 0x1dc1f9874c837f 0x1e144fe853f0397))) (q (q (w 0x117c4df87f5030e 0x124c24281b90a62 0x1f320c3c0b70712 0x32dc2988309137e) (w 0xe2424989350e6a 0x18c59981bf030e 0x139c27581550336 0x2dc081887b0272)) (q (w 0x72e0e581688373 0x33042ae830911d1 0x12140dc81cb11b6 0x18c59981bf030e) (w 0x139c27581550336 0x61e081887b0272 0x101402c8d0d0745 0x2dc4df808902ae))))))) (q (q (q (q (q (q (w 0x22602e82aa80b3 0x61c0f480590f4d 0x3841c48005026e 0x18c24984eb10f6) (w 0x65c00b40638272 0x1340aa84eb01c2 0x11820abc13900c6 0x18c0ab8077012a)) (q (w 0x4e4275804d02aa 0x18e04a8016809b 0x116a0aac0e1004e 0xe240aa84611a56) (w 0x2dc026813909d6 0xdac438415580ee 0x7a410785430142 0x115443f83f313a2))) (q (q (w 0x13ac2428aff071a 0x21ec09b807d0272 0x1340aa80270e76 0x28605b838901c2) (w 0x88405084530c39 0x3841c48027043a 0x3840cf40a182aa 0x116c0d2849310f6)) (q (w 0x13ac0508389009a 0x2120aac0b70272 0x11e42d582110d12 0x69424984750c46) (w 0x116c22e80b70712 0x21ec0508155024a 0x13409c84eb09ce 0x54438783508143)))) (q (q (q (w 0x188c24984c50b56 0x1d3422d8475034a 0x1409b80770132 0x139c275804d0142) (w 0x3841c4887b0272 0x138a026cd6d016e 0x102050c5a30ee6 0x14544dc41398d1e)) (q (w 0x233a0a8c0b709d2 0x230445f88b5059a 0x1e20aac8490122 0x333c0e341578952) (w 0x2dc1d1406f80de 0x65e05b877e830f 0x28420cdc0b71419 0x2dc4cb419f816e))) (q (q (w 0x6e605b8a2a834b 0x289a0dfc0b71569 0x2dc56341cb816e 0x78e05b89b883bf) (w 0x16620f3c0b71599 0x2dc00941ed816e 0x3e05b800e8027 0xc92004c0b70011)) (q (w 0x2dc64141f7816e 0x7ee05b87c083f3 0x25ea0afc0b702bd 0x2dc3e541fd816e) (w 0x80e05b824a83ff 0x17aa104c0b7184d 0x2dc5264231816e 0x8de05b89fa846b))))) (q (q (q (q (w 0x261a125c0b71545 0x2dc5d1424f816e 0x98605b8a0a84b7 0x2b02131c0b70c45) (w 0x2dc1fc4277816e 0x12e05b804a84f7 0x243a141c0b70bb9 0x2dc4c642af816e)) (q (w 0xbbe05b865c85a3 0x259a17dc0b71341 0x2dc4d9430f816e 0xc5e05b8ad88627) (w 0xd7218ec0b70c8d 0x2dc4e0431f816e 0xca605b83b8864b 0x14aa197c0b709f9))) (q (q (w 0x2dc4df4335816e 0xcf605b8426866f 0x1aaa11cc0b70471 0x2dc079434f816e) (w 0xd6605b887681e7 0x184a1aec0b71155 0x2dc0d8435f816e 0xdb605b86c48363)) (q (w 0xe9a1c6c0b70ba5 0x2dc360439f816e 0xe9e05b85328747 0xc8a1dcc0b70915) (w 0x2dc3954323816e 0xf4605b84868797 0x16721edc0b70c0d 0x2dc0b743ed816e)))) (q (q (q (w 0x24e05b809282df 0x2a2045c0b70115 0x2dc05540a9816e 0x47e05b811e8157) (w 0x37a099c0b70265 0x2dc3da40df816e 0xfe62428766816f 0xf7c34785d11181)) (q (w 0x7e42648925030e 0x10f433388f90d52 0x22821efc04f12aa 0xe9c261876705d2) (w 0x17cc1f68187124a 0x255421e88f907be 0x30c0a442e9809e 0x335a061c425028e))) (q (q (w 0x7e41efc72f009a 0xe041bf82d687f7 0x6e40818c5e85af 0x1fb40d888f68373) (w 0xdec426812d03ea 0x14641ef440583d2 0x2741de81e28827 0x105620a81de877b)) (q (w 0x1d9411a897711d5 0x5a43be807d0206 0x213420282d70a86 0xdf41b5837311a2) (w 0x1a2444d838106fe 0x1a0c483868d11fa 0x2c3a16bc68f11de 0x7e4290879b180e)))))) (q (q (q (q (q (w 0x242a20dc3df167e 0x21d454a85d7138a 0x315c3b184f90f3e 0x240420d88eb12ee) (w 0xdcc06f84050b6e 0xdec1bf837d06d6 0x23f444d82dd0706 0x126c34189070d1a)) (q (w 0x1a3c47782d711e6 0xdac06f42d78d12 0x10cc0c344058b6e 0xafc2c28a630f26) (w 0x240441785b7130a 0x1e7c29f8a950ac2 0x117c22487631492 0xdf44798079175a))) (q (q (w 0x226c1c0838306fe 0xf4448583df11d6 0x1a2434788ef0a32 0x1a3447e8683120e) (w 0xdf616b88f706f6 0x21d41b583b507d9 0x23dc28c837d0a6a 0x23f448388ef05ae)) (q (w 0x1a3434486830d1e 0x22da16bc37b1136 0xb5e44d82d706de 0x166a1bdc57103f5) (w 0x117c0dc437d892e 0xd1467841b98aae 0xf7c0fe8a0e86ff 0xf7c28881e28703)))) (q (q (q (w 0x193c10143838776 0x106e2db83991086 0x169a122c24508dd 0xee40c3807907ce) (w 0xbdc4dd8b0b0706 0x11bc1b5828b0522 0x9142db8a77107a 0xe0e24c859a85ef)) (q (w 0x105c22d87f90546 0x1292151c2530436 0xa8c006895b0836 0xa444dd854b1616) (w 0x20f4237836b0516 0xbdc12285b714ee 0x16dc17a865885ef 0xbd442143e788de))) (q (q (w 0x106e17b846f0b6e 0xf9c20d826d0949 0x11bc2db8b0b0772 0x9b6006801105ee) (w 0x17f41f3c3971149 0x1942e5898312f2 0x20f412985b704da 0x328a136c2f708de)) (q (w 0x160c31881730a82 0x1b241b881e90aae 0x1f437684850336 0x183c119827f0cb2) (w 0x9e415684170546 0xe5c1b4821b0c86 0x1f3c2fe85810722 0x91441e82530b6e))))) (q (q (q (q (w 0x9b423782f70486 0x1a8c13188328337 0xe1c3298659030e 0x16dc2f9879305ea) (w 0x20f4237819b04a6 0xab410d419b85ee 0x293a131c3951086 0xdc435e85910152)) (q (w 0x2ac3fc81e10796 0x2c2c1c384170772 0x98c0cd85b10a96 0x91417b824304da) (w 0x7b2055c5b708de 0xbac2e6835f0c56 0x61c62a85b1047e 0x169a0cdc5b71616))) (q (q (w 0x19c40f6423f8d7a 0x12940cd895b047e 0x105c0f0800d0ebe 0xec41ee83e1076a) (w 0xee42a585b1030e 0x2ac1c285b71616 0x19a448e86ac8337 0x2ac1c28b0b0772)) (q (w 0xf0a121c5b70336 0x17f4018821b0822 0x16dc319822d17ee 0x12642498031870a) (w 0x2ac585854b0b62 0x90c2db819b0732 0xbe408c895a848b 0x8b42788bf70bfa)))) (q (q (q (w 0x152c2d886330062 0x2ac1c28b0b0772 0x16dc0cd88430732 0x24ea018c2450486) (w 0xc4006841708a2 0x66c0558b0b0a96 0x298c1b240318b6e 0xb3c2d3833108a2)) (q (w 0xc4315866d0d8e 0xee40cd88430fde 0x16dc2d8854b1616 0x216a018c0ab070a) (w 0x12040c384cf0cda 0xe142d382cf07ba 0x1af403c81e08233 0x31c208cc1190fde))) (q (q (w 0x265424c821d04ea 0xefc1d881870cda 0xc42db83390232 0x2ac1c286290772) (w 0x8fc1ee81868233 0xee408c86531086 0x2ac1c285b70c52 0x66e3fc85848233)) (q (w 0x169c11fc4e50e0d 0x66c052874b072e 0x2ac1c281191062 0x100c0c342438b6e) (w 0x3612122c3850762 0xd941b78085041a 0x16b432c8333136e 0x1b2440c84830f66))))))))) (q (q (q (q (q (q (q (q (w 0x66c122874b0486 0x464418884500ca 0xc405583850b6e 0x2eb435183c280cb) (w 0x16dc11f865103da 0x4662d380650156 0x914052874b072e 0x2ac1c285b70336)) (q (w 0x11442d3419b908a 0xe7439087ef014a 0x2ac2db88450336 0x1941ce88a4814b) (w 0x66e01880a50c1e 0x61c21e84390231 0x66c05280ab070a 0x183c03283e68233))) (q (q (w 0x1da106c031014a 0x83408c8359051a 0x29430780ab070a 0x19ea11fc19b0062) (w 0x2fda117c22f0bea 0x7842f0822f0652 0x83408c83bb047e 0x19405282810336)) (q (w 0xc62db80ab0062 0x19603f817f03a9 0x29616b81051855 0x242055c25b1759) (w 0x353c65841198d1a 0x16a20cdc6e3081a 0x12440c341e184b6 0x154c3df81a0841b)))) (q (q (q (w 0x84e10980ba8343 0x1a7a117c49f0439 0x8fe24f84f7075e 0x90e078839f07fd) (w 0x125407b4245856e 0x98e59181d281ef 0x9b642781f1101d 0x98a140c0150241)) (q (w 0x7c4432428d8302 0x274c1fe83b88547 0x30fa156c5b71476 0xbae51d81870772) (w 0x28ec2788c5d045d 0x80c35188a6845f 0x1ffc41e846f048e 0x16dc0028c5d0782))) (q (q (w 0x2fe411e82ae8407 0xe5c5ff423d97fe 0x28f462b8a1e848f 0x96412b816103d2) (w 0x8f44e48247055e 0x13dc15480d9074a 0x127c465899d0cb2 0x8bc10e817509f2)) (q (w 0xfcc201840b0c76 0xe5c5858629108a 0x20dc15682eb0062 0x36610185b71476) (w 0x3424f882503d9 0x124c27841618b6e 0x5d651d83b905d6 0x8740f6c27500ed))))) (q (q (q (q (w 0x2c2c1018a3b02c2 0x2c2a0b0c5b702ea 0x7b62db817503da 0xa2c124822d1165) (w 0xd2c32c89c90552 0x87424f88cb133a 0x80c51d816103da 0x3642db81751616)) (q (w 0x1afc5778b5e81b3 0x13642d141618c3e 0xb5c1d541758ed2 0xb41e0846e83db) (w 0x1f4c55c42038406 0x20c12a8164845f 0x59607a851b0416 0x9da0f5c5f503d5))) (q (q (w 0x280c1bf423d8236 0x27cc3c64247997a 0x15f43fc42498aba 0x3a212bc5af0b56) (w 0xb5c36c4259893e 0xa2e16b8a2c84ef 0xe3a154c2d70ea5 0xb5c36642ad85ae)) (q (w 0xbae16b86d0855f 0x17da0bdc2d702f5 0xb5c31242f585ae 0xb0616b82c085ef) (w 0x85a0bec2d702f9 0xb5c02a421785ae 0xbe616b85c280ab 0x12e2178c2d705e1)))) (q (q (q (w 0xb5c27d433185ae 0xce616b86d28667 0xb6a1a5c2d708e1 0xb5c06142db85ae) (w 0x51c0d5859e8187 0x1c2c4c086f90f0a 0xc0c084858d0c12 0xb74044414783ea)) (q (w 0x5ce0e681728113 0x1b220abc15716cd 0x12441ac87b3135e 0x25f4008824b0396) (w 0x21ec030819306d6 0x264002840f1572 0x92e43d8ca48357 0xb5e04c840f1572))) (q (q (w 0x18642aa82f30561 0xc5c21b85bf0b26 0x6ac16b89ad01be 0x3400880610326) (w 0x2ae41b5845912fa 0x8dc43d8099081e 0x6ae04c840f0022 0x1aa4158c89f0525)) (q (w 0x206a04dc09b0982 0x26c3f281fd0562 0x26e030800d0022 0x125c3f281fd07a5) (w 0x2c4204dc09b0022 0x11643a6809b066e 0x2640d586cf10f6 0x26e008840f000a)))))) (q (q (q (q (q (w 0x7ec21c853d04f5 0x25f4008809b0396 0x6ac207809908b2 0x233c0f788c08137) (w 0x7be46488b51056 0x6ac020809b1399 0x1de4149409b90f6 0x1d3404d833d0a96)) (q (w 0x18420780990d9e 0x26411b81ab000a 0x235a04cc40f0022 0x1da04dcca501be) (w 0x32b466e40998132 0x1efc04c82210132 0x25440fa88648357 0x9ee24d8550846f))) (q (q (w 0xc742d4825b1005 0xa8c411851b0282 0xe5c43281e9121a 0xac643287bb073a) (w 0x5040fa80a912a1 0xa8c41181a510ca 0x2a6401890d0562 0x6d204ec09d0461)) (q (w 0x219405484850212 0x14841b984f71046 0x54c65d8c5d0782 0x13dc24d84d1119e) (w 0x24841b781530782 0x13440da409d813a 0x33420a0c4850936 0x11a45ae816b0832)))) (q (q (q (w 0x13b427c851912a2 0xfb42f889210282 0x32ec15185e50be6 0x4d4432882302a6) (w 0x494013802f005a 0x243404e81030262 0xdbc0a94027800a 0x30a013c0270406)) (q (w 0x167c2d1801902fe 0x27bc0a481d313b2 0x4240f986fb0dbe 0x271424482c28033) (w 0xbe15786d4805b 0x212a04ec5b712b5 0x1a2404840c383ea 0x5064dd821c8263))) (q (q (w 0x22e40a4c46700ed 0xe14110868902ff 0x264413c41f3843a 0x7cc0a0846704fa) (w 0x8741c383850442 0x8741c281488283 0x94c11c41498442 0x29dc4c785e704ca)) (q (w 0x11a418241f3870a 0x7cc15386588463 0x8740a086890712 0x5060a4886d0442) (w 0x5043aa863911c1 0x5260a087550d0a 0x7ce0a086850ea9 0x1dc10e80630b89))))) (q (q (q (q (w 0x2422031c21d11da 0x1a2c33f89eb0e92 0x94e3aa83890722 0x21c444a83470519) (w 0x28ec31c87dd0206 0x19fc4f588b91212 0x9740f9868b0d1a 0x5043aa83890442)) (q (w 0x874223821d10fe 0x50447241f380ee 0x94c090426586e2 0x8740a08063088a) (w 0x26a031c1f304ca 0x18c0a4822106de 0xfaa031c14100ee 0x24a20a0ca1b0af2))) (q (q (w 0x148462e414984ea 0x7ce14381250bfa 0xb6c39c822306a9 0x41c2ae855b05e2) (w 0xfd438c828a843b 0x290c226844b075a 0xde410e85a10f0a 0x271c0eb8107027e)) (q (w 0x141c3a3871100ca 0x87623488b10a16 0x1e642e082f916bd 0x6a42d082ad0aba) (w 0x1da43c787b716f2 0x11a42858507043a 0x16844ff833a8353 0x3b4069870a843b)))) (q (q (q (w 0x19405281d281a7 0x3b617586f2814b 0x1944e3898b0102 0x88e5f888c880cb) (w 0x2302129c29f005d 0xd416942658d12 0x144c4b74279824a 0x13543e384d684fb)) (q (w 0x348c278428b8726 0x72c37b41018202 0x21d44e983b50236 0x1484491428d8936) (w 0x8d40a883de8547 0x147c092803a82a3 0xa9e1da81868077 0x2ca156c40905dd))) (q (q (w 0x77a05dc0bb0876 0xac61ff800b0bf2 0x29d201bc0371679 0x1c40c38009076e) (w 0xc72161c00b00e6 0x17b43d385a9050e 0xb4e6b6800b03d2 0xc7401c8aa50169)) (q (w 0xb4c15b83ff0b52 0xe66b6800b03d2 0x35b40f485af056d 0xc740de803a816b) (w 0xb0a01dc00b0b52 0x9e40b3816301fa 0x49401d87a7006a 0x35b40f48039016a))))))) (q (q (q (q (q (q (w 0x49401a81008073 0x7a401c80f100f6 0x252201ccd6d000e 0x30c46d403b9a0e) (w 0x1e9c01a85f8816b 0x7a428d81a50af6 0x30e01c8d6d0016 0x7a415b82b10071)) (q (w 0xdc6b680c301e2 0xffc28b81df00e6 0xe406182b701e2 0xde6b6800b03d2) (w 0x1ec28d831d0b55 0x2c0f483ff0f4e 0xe601b83e91ada 0xadc12d851109e9))) (q (q (w 0x940118039006a 0x8e01b8d6d0016 0xd42012cc5d12c9 0x2e6c2498025026a) (w 0xffc0d8825b0a22 0x35b400581e901e2 0x55c2774025806e 0x1fe42d5856f063a)) (q (w 0xdc005800701fa 0x9428d812502c6 0x146c080802303d2 0x1c0f48025024a) (w 0x2ec0c340258046 0x58c07e8aa5050e 0x15ec15b8023024a 0x940f487a70016)))) (q (q (q (w 0xac05d40359ada 0xd40d2802303d2 0x2c01287a7056e 0x49427b402b9ada) (w 0xe66b68025056e 0xd4290867f01dd 0x30e6b68025056e 0x57463183f71ad5)) (q (w 0xa42fe85e30b66 0xd9c05d822d00fa 0x70c66480fb0c42 0x7a425481a701b2) (w 0xf942bd802308be 0xcdc654843b0a42 0x1405487a70a2a 0x10e436180c30076))) (q (q (w 0xe4003803703fa 0x2c01a81a50056 0x35b401282b7024a 0xa633e89ac8047) (w 0x148407781fd0046 0xadc01a8515032e 0x35b401280370016 0xae34180908047)) (q (w 0x3bc092824105fa 0x9415b80350a42 0xf0427b864d1ada 0x70c0ac867f0076) (w 0xd8c4d68009034e 0x8c16c8c590cd6 0x15ec003800503d2 0x148407781fd024a))))) (q (q (q (q (w 0x14540d2843b032e 0x2c01282b7006a 0x1e5998d6d006e 0x1c599802901ad) (w 0x69407781970876 0xd40fe85210a2a 0xdc01282b70af6 0x7a4002800b1ada)) (q (w 0x12740c7854e800f 0x8c5d8813c8047 0x11b2011c57b000e 0x4f40f4807700ae) (w 0xadc01f857b000e 0x8c09081ff0f4e 0x15ec003813d0326 0x7fc0d2872c804b))) (q (q (w 0x9400a811b01ea 0x15ec15b80230aee 0x53c05440238f4e 0x962bd849d031e) (w 0xa60c3803f0165 0x62402f840901fa 0x8dc09e857900d6 0xadc00381e9004a)) (q (w 0x8c1c387a70af6 0x10242b98028804b 0xadc0f4806b00be 0xa61c387a70af6) (w 0x15dc0ff803f0265 0x714165889c806b 0x3d424e80e9006a 0x1c0f48029027a)))) (q (q (q (w 0xe1c3d3857b056e 0x63c09e40298d66 0x8c01280290326 0x38a011c0070af6) (w 0x7c400b82c50a36 0x3e2012c0070e76 0xa6011856f03d2 0x70c07f84c70fc9)) (q (w 0x2ecc01483ff00d6 0x7a42b780250326 0x441ed40258046 0x1cea014c0f100f6) (w 0x1c01280290ed6 0x46c27840258046 0xa624e80f10a36 0x1274014856f1915))) (q (q (w 0x8e6b68023004a 0x16ac03c88a30639 0x4c2012c1df04ae 0x35b4014c12d128e) (w 0xde0f483a2806b 0xdc136851b1a4d 0x18b201acd6d006a 0x7a408d808302ca)) (q (w 0x16aa01bc51b000e 0x8c0f4868900f2 0x35b401a83ff0a36 0x1d8c47887e28073) (w 0xc43fe87eb16ee 0xe941e284850952 0x49c4eb84f509e2 0xdc27f80390122)))))) (q (q (q (q (q (w 0x1ec3fa87f10a36 0x8c003803507fe 0x14fa01ac45f1ada 0x1d8c52486e70f42) (w 0x12a201ccb7707ee 0xe7421b843b0c6e 0xadc290827280af 0x13ac344809c8153)) (q (w 0xf1443d80910236 0xd415b83dd000e 0x39425440bb9ada 0x36423f839d00ae) (w 0xadc0f480bb09e2 0xf7400383c50af6 0x8c43d80910152 0x85a02bcd6d006a))) (q (q (w 0xcac4a2885703b2 0x2ee1fb83471682 0x12405d853b1311 0x13c4081811b027a) (w 0x1c443708a491452 0xe43b48763090a 0x2a402b8cc916ee 0xadc22f8237068e)) (q (w 0x32a40118d7b016a 0x1c1d28d6d006a 0xc2202bc87b0122 0x1a2407780bb8a42) (w 0x824061c2b70d06 0xf7443d809100ae 0x35b401a857b070a 0x35e43d809080af)))) (q (q (q (w 0x35b401a80a98152 0x1a2424984ec81c7 0x9342d88cc881d3 0x1842a2829307ee) (w 0x11fc0e1843902d6 0x2cc01e803f029a 0x32a415b81e9010e 0x1863d3857b00d6)) (q (w 0x3e63d08775186d 0x118c14b829b005d 0x1e0438886e103b2 0x22044a2807700c2) (w 0xd1c07c81f50302 0x55c04480c3046e 0x32a40118d7b106a 0x12415b8c3b0122))) (q (q (w 0x40c05a8007027a 0x38c276848509ea 0x3a402b8d6d006a 0x15c0718c3b0122) (w 0xbe6b68035056e 0x38c017811b09e9 0x35b401a82b700ae 0x74093842c805f)) (q (w 0xec00ec68d0d0a 0x11cc19b81a507be 0x35b415b87a70502 0x743fd4035805e) (w 0x443fc851b07be 0x1ec01b8007002e 0xbc23c8d6d07fe 0x134276401d806a))))) (q (q (q (q (w 0xd655983af005f 0x146c2d484d7063a 0x13541ff87a700f6 0x56c096405783d2) (w 0x16a401a81c9063a 0x1866b6801d03d2 0x24609e814b039d 0x1866b680610bdd)) (q (w 0x182061c49f09e1 0x2e2030c01d1a4a 0x1cc0f48077012a 0xa0428f8515030e) (w 0x146c2bd801d00ae 0x3c2030cd6d00c2 0x18415b826d073e 0x15e00e8d6d00ae))) (q (q (w 0x18615b826d0485 0xf8c05e40e39ada 0x17ba074c4f5078a 0x53405e40f19ada) (w 0x16a207cc06b017b 0x259403c80f10a36 0x8c0f4805701c6 0xc5408c4057803a)) (q (w 0xf401f85fb0d62 0x15ec15b81e906ee 0x30a01dc03b0f4e 0x1e401d813d0236) (w 0x257c15b8521000e 0x824430403b83d2 0x1484140857b11fe 0xec0f4895f056e)))) (q (q (q (w 0x268c09381308187 0xe5c01f813301c7 0x1c01d80c3019a 0xadc29087a70af6) (w 0x38a01dc1e912be 0x1cb425140c3800e 0x46c07a866514a2 0x1e9c2bd80070186)) (q (w 0x2a1a061c2b70a42 0x1994278818701ca 0x244066c11b01ea 0x15ec00380c311fe) (w 0xadc29082810f4e 0x15c0f4895f0076 0x30e0118d6d003a 0x1e9c2bd81e90121))) (q (q (w 0x46c11f80cc8123 0x39646f80b881c7 0x3e2078c06b0332 0x1ac07880e903d2) (w 0x30c071813d0122 0x15ec01180070076 0xadc29082810f4e 0x35b40f4801d12be)) (q (w 0xdbc098403b80ae 0x1c0f480b9014e 0x1e46b6800d003a 0x61c03984310702) (w 0xec33280150046 0x24628f872c80af 0x3bc03b836f0055 0x15c066851b0a42)))))))) (q (q (q (q (q (q (w 0x546b681e90122 0x20a015c0f50236 0x146c0b28477008a 0x1c0f4802b0f4e) (w 0x46c23e811b1ada 0x56c0e4402b9ada 0x257c2d4807902de 0x746b6802303d2)) (q (w 0xec26a84d707be 0x206c0b68130808b 0xea414e80d680af 0x35ec0c0805701de) (w 0x8dc05a83470aae 0xf7c03c885d0412 0xec26a84d70046 0x15e6b680450af6))) (q (q (w 0x3bc40d816d18c1 0x217410480570cfa 0x135c01183df00f2 0x1142bd803b09aa) (w 0x3940e140579ada 0x1ac011801d03d2 0x15ec003802b027a 0x15c6b680450f4e)) (q (w 0x740f480bc8107 0x1c015813d00d6 0x1142bd80830f4e 0x137405c40919ada) (w 0x61c0c5800f050a 0x7a404884f5076a 0xec26a84d7003a 0x1c015813d00d6)))) (q (q (q (w 0x3f407d80570f4e 0x35b4022857b0106 0xec07289028077 0x1e9c09e806b00ae) (w 0x1c0f480450af6 0xac00e8d6d0046 0xac375813c8047 0x8c28d87a7000e)) (q (w 0x4f403580b91ada 0x8c28d857b0f4e 0x35b400381e90056 0x766b68061003a) (w 0xfc4b4805f155d 0x2c3c11e81ff027a 0x65424d827b0fae 0x15ec15b800703d2))) (q (q (w 0x8e00e82810f4e 0x19dc0c680f504b1 0xadc00e8007027a 0x1da015c2810af6) (w 0x1e9c015819108da 0x70201dc57b003a 0xaa01fc0fb06ae 0x2ca022c01d04e2)) (q (w 0xebc0c34057807a 0x1bc03c80fd00b2 0x3c1ad81c70382 0x11401d805f00ae) (w 0xac0c8806b007e 0xadc00e81e90046 0x8e14087a70af6 0x9ac1b482b3067d))))) (q (q (q (q (w 0xd6c381813d0322 0x1c0f4823300e2 0x1e9c2bd82b7003a 0x49c188402b8046) (w 0x8c3d380a90262 0x15ec0c8803f001e 0xac0f4801d056e 0x4c01e831e801f)) (q (w 0x46c07a803f0386 0x7a4007813d031a 0x15ec15b801d000e 0x3e01582810f4e) (w 0x61c00982a501ed 0x46c07a872d007a 0x4f40d28133031a 0xac007806b00e6))) (q (q (w 0xadc2bd87a70502 0x3e00e800703d2 0x4e28d8d270115 0x4cc011cd270455) (w 0x1c0f480730026 0x8a009c00f0a36 0x7a41ab80130e06 0x3c28d801d000e)) (q (w 0x8e259884e8027 0x8c115811b08f9 0x16ba009c0070026 0x135c0f4866504b6) (w 0x1bb2011c51b09aa 0x1dac0d88c050cfa 0x8a439d8221043e 0x135426b83350046)))) (q (q (q (w 0x3c28d800703d2 0x8c11340138026 0x1c26a801309ae 0x16ba009c00f0a36) (w 0x4c03d8017006e 0x3c00381e90a36 0xd74012400780c2 0x146c2d78aed0052)) (q (w 0x3c00e81e9048a 0x1e6b680070022 0x165a007c6291031 0x16002808f077e) (w 0xc4a009c5570fc9 0x5e0fc83230732 0x72a00ec4bf09bd 0x8e18489c50be6))) (q (q (w 0xde2012c32106f1 0x264c49a40298e8e 0xe1c031861c8057 0x245ab4037802a) (w 0x20ac44488c88013 0x5d201dc8bb116a 0xf64c087110f0a 0xfe26d84e1148d)) (q (w 0x14c464858f09e1 0x236c49588e2808b 0x45406c841e80af 0x86c56540598206) (w 0x18643d835080bf 0x1052031c3df083d 0x19a037c3df0776 0xfcc03582751542)))))) (q (q (q (q (w 0x127c0b4876f117a 0x16dc101857f090a 0x307c5bb4067839a 0x24c4033896b0dce) (w 0x157c27c8a490eca 0x317c5ae87090e1a 0x6044e78a3d1316 0xf345b240679982)) (q (w 0x27f43b2878516ee 0x1dc424786e70efa 0x1fc0be82770696 0xfdc15d850f0ab2) (w 0x164089810f12d6 0x2334400807700ce 0x11a44e6895d111e 0x33040c08a1f147a))) (q (q (w 0x2b464682a880cf 0x15642ad869d0a12 0x1ae0c08c5f16ba 0x2d9423280cb0285) (w 0x260452487850dce 0x1d9416340718e12 0x30436d89770686 0x19415483a50192)) (q (w 0x1a74286850909ea 0x40c34184f90d2e 0xaec2ad855900d6 0x163c27b406588d2) (w 0x315c3c283a513fa 0x156c038806516ca 0x36446483f70576 0x230c435806b0206)))) (q (q (q (w 0x330423480670d06 0x28f450f89cf139a 0x196030811710f6 0xe7c28280431081) (w 0x14439e8cbb066a 0x233448489cf1302 0x83c21681e080cf 0x262c41081031466)) (q (w 0x2334400806701ce 0x1ae0c089cf1212 0x158428283351975 0xd140c08c65015a) (w 0x2c5425880c680e3 0x9dc4fe87710dce 0x41c27c873d04be 0x169c0218795020a))) (q (q (w 0xcd412d85051016 0x22e40c083f70fc2 0x1ce042882b10d6 0x1c4039894d119d) (w 0x22e404287e91056 0x33041fb806b0d06 0x32dc50f89cd015e 0x194018887b1362)) (w 0x6580c2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,34458297019150210945146923),(1,986406528108871734),(2,70730683825116388485349511),(3,1761313),(4,571996610354788217590283305126),(7,9335174026811630264434),(9,1053962723421937757),(11,616563963110844415401684123762),(12,71281879755114352782148243267682295833),(14,4612122917624860639263),(15,127242025229758921382625287),(16,1121523315909451977),(17,76473745609625927599800434),(18,199565387431968),(19,76170259573439080132739186),(20,238048294404128),(21,8265123232001669980187),(22,76473745605120678637518962),(23,972895730905170071),(24,1058472921126355058),(25,1121525515335147634),(26,1013428677844263113),(27,1058470170333364358),(28,343041848662144463806124594928179883851835),(29,4746593934772442385430269997269024),(30,86744006617557096286388238),(31,29319661219454985995214862),(32,14362787926),(33,1441184320109928477),(34,470989680098624262520963309167350720675871),(37,1013430875457790097),(38,14161666199),(39,1139547609687883890),(40,10588994080701988208666),(41,119309226369078),(42,14351832620417824284678),(43,7018293146508572174869041974296602),(44,71032915135853724371771415),(45,1441253593973219360),(46,15435522103),(47,571996610391686217032166097030),(48,2031731),(49,1040450275071443030),(50,74961924193767043591569439),(51,47691084943493591707999052306726510618),(52,147340799352842),(54,9187523502580377649304),(55,8671010169866900070594),(58,9334975841487306236045),(59,174),(60,995415378846400626),(66,123707273224246),(68,15436562487),(73,76473745537560085748187317),(75,14362820723),(76,14698537099),(77,1035952173807517878),(78,71032915243979706371031154),(79,38385921050684973731394383802470121586),(80,240186967199498103152342990870),(81,11807051193449007480864),(82,8296213657101981575848109505986585),(85,75263934296753965173850257),(86,2213861508018545573910),(88,1445724207648178236),(91,8302030249098034733250),(93,9335174018564957085810),(103,626472923849592661209804882034),(105,710602367484690443780088840211),(107,442401),(108,1058472920454709362),(109,12214255646),(111,8338914727845095194738),(115,86441553675610017862246425),(117,126458871070816),(118,212942008510136900825406062598),(119,1117015863494377505),(121,9335174021313199620256),(133,963870386016215063),(134,963870386419859479),(142,126458938466486),(143,1013429226861772982),(145,874060930156714312653825761340),(148,37782879907591732116840477),(149,8080493645739030790198),(150,86871888511009),(151,113808983597131),(156,14362787895),(160,1139531115335729310),(162,9335174024062582718578),(163,29319698000326754249687065),(164,1062978719373975691),(168,1040449725315358862),(169,138553901629564),(170,5111721883151140974732571075592214),(175,76473745555581632492617842),(176,911200342659676513356296757327),(180,27506087995559712257204246),(185,981886983817388059),(187,14362787955),(189,14942272545964605792262),(191,1040455772025675830),(193,1135035763991093344),(194,614085967338302354055234773127),(195,116561924391106),(205,9298217483321558556807),(206,119858982183002),(207,1139534415615557826),(208,66499000662538279307149450),(209,1121523314097250473),(210,977399330331181209),(212,1338183563734858697760227699148863162317742094),(213,8670960626971927199878),(217,1103501769634365555),(218,5111707018196975146580953457221654),(220,547234484875516184432147161114),(221,9335174026812368273522),(223,8302003220902328230038),(229,1139532216458084546),(237,37782326473739374294351901),(238,1878069771875614780),(241,977397681265098894),(242,571993285735001815661434486886),(243,1121520016837673154),(245,1121523315238051975),(246,2028456387322359838346022978994186),(247,5111746643765315411758913308508191),(249,8597223188071349166215),(251,76473745632143924931395778),(252,1121515618656944322),(253,76473745623137275432468674),(254,121510599205058),(255,995415927595483293),(256,75264635322574959376261330),(257,1058472920454586482),(258,1032479775902164654429017956383),(259,1013412181545574458),(260,1139532215182966941),(262,8080642294216836841666),(265,554660007572344096278596141192),(268,1040455773166362759),(270,1282428977981034861928598644399261375155879942),(272,124804368777350),(273,76472675477767977977069622),(274,5829734127279257419805),(279,579425761895389517357620773002),(280,66196436693304502038814734),(282,1040449725315334286),(284,98967590600871),(285,950361788171845811),(291,3578934090167539179542),(292,37782510941179011878289440),(293,1884275),(295,76473081472792229632860314),(297,284756434358077844874344873990),(301,1013426478418247825),(304,8302030249097497796802),(305,18136064199188913963876374),(306,123157517066336),(308,14362001441),(311,123708951314577),(315,1841990940500246534),(317,990912328974418034),(318,1121514519010951282),(321,1013416579323601041),(324,616567892599378012461369319538),(325,123709488128120),(326,344404141224750572754373286016339504472178),(336,4206308038458818846738),(337,1139547609352282265),(339,8523364152535621886146),(340,1837523629186318408),(341,126456320933946),(342,8080597252170094690443),(343,1751918947952836614),(346,1139547610627408053),(349,29319845736435871566487583),(350,981897974974726225),(351,9187537021627811831922),(352,309515236545769524621889232925),(354,123709487775768),(358,309514329630138465305336471574),(359,139102986346675),(360,819754099772031091),(362,37781108803955435071840270),(365,16617317561419300461217300369379508230),(371,1040449725517127703),(372,626472924034078101502002348128),(374,8634058098081557733406),(375,986399382491603098),(376,15052993577442018426905),(378,15089702383366206349318),(379,15053106169082507141192),(381,68010010394640720778674290),(388,1139547609688113266),(389,14462787817083278622744),(390,37783138157505163081015310),(391,9187491979034602627275),(393,69823546729544850863652978),(395,1013431426891710658),(402,8043744285425212391538),(403,136353335009462),(404,616562451916671906465533198450),(407,995414828620832910),(408,297135835857889432578000748568),(409,15052993577442018517068),(410,1139534413803233425),(412,2877845207782632013830),(420,11585073224685896048666),(421,14315123814493904920648),(423,9335174025161289031864),(425,138550948626493),(431,9187523507529656582328),(438,69823546711526053099217038),(445,626472924144736061691226816706),(446,1121520566727778418),(447,1414162721943052317),(449,1121520566324584562),(454,5132066194895798600823143866581134),(461,73753072219680453824766066),(464,9187514500331140194418),(467,626472923665098192828168077426),(473,927841585306673206),(478,8006855318471955570823),(483,113811936895034),(487,12214993011),(488,76473745609629226134683762),(490,986406525491798130),(491,13578388964699202461728),(493,1013430325701976209),(495,127008090284239),(502,75263565289806649399656562),(503,8523382168583667310797),(504,1008925627570028688),(508,1139547606868705363),(509,9187518998432672481474),(510,1139539913509396685),(514,71032915284528045936205938),(521,1121523315909517519),(527,14362820694),(528,1950076232918024206),(532,4746623626894130250691623292198944),(533,76171329705299780346536050),(534,968391028141899890),(561,11585118278274758623263),(577,1139539913509404845),(585,118211795902578),(587,120410819158130),(589,120410953375858),(591,118211661160562),(592,120410684416114),(598,1058470171944280203),(599,1139547609688113333),(603,96723215838844011999059999),(605,344407132494845897770919681258654033838232),(607,37782510941182860168790047),(616,9298212975317508284491),(640,1139547608681250930),(641,8043618185727237677083),(647,24181431311140196295327758),(657,1139547610023633080),(659,8560329705974331457736),(666,9187491979034468393074),(675,1139547609620979900),(703,68312278770055771986509938),(704,972895730300936330),(710,270246216292581401),(722,1121520566459342962),(730,194621209362531),(731,129208120270962),(733,15436898419),(734,15705333875),(735,15705358563),(738,13893132430),(741,1058470170803470504),(760,113813212414094),(773,12987070831177367224352),(778,129207784562827),(779,65289668811875002524770439),(787,14020966716625668972576),(797,76473745632143375913828466),(798,128657223237738),(804,134705409843314),(808,134155586912370),(810,134154512908402),(812,124258908258418),(816,1013393482733314071),(817,1040455772629491847),(819,139104933027954),(820,136905641074802),(840,15053083658781287170102),(842,1058459725644292241),(844,126457663111246),(845,128658296979562),(858,1116979579208007713),(869,2031846),(874,213311967100962),(877,224856839192610),(878,3481969),(880,3547451),(882,216060746170402),(884,3318029),(887,1121523315238314134),(895,1040455772226838663),(896,3416349),(904,3547423),(906,14462787848422581518390),(909,222108060123170),(910,120960977133715),(911,113811668459574),(916,3219811),(920,3416379),(922,126458468417626),(923,37782916774041237999403034),(931,3547457),(935,175934276075552),(939,1445708812606111775),(940,927843784329928762),(941,1040445322906624081),(942,1058472916428152946),(944,4612203982417885093917),(946,3481935),(950,102266796138554),(951,1116972981198831736),(957,8043600154838469697559),(966,1441220604195176480),(968,26296350451642499535708185),(969,9187537018878160076914),(971,1715940181464776736),(976,9298167939323516395550),(980,827014676003959746272273416246),(981,9335038907827223019674),(985,139104060407989),(988,61356564428173929672564767),(990,16644751504),(991,120960977551507),(993,3984965147614729855008),(994,37783211994004011390222362),(998,1135026962529263709),(999,1117019716349272262),(1006,1139547610090717298),(1007,9298280537014675341427),(1010,1053963273782313099),(1017,990912328639283339),(1026,1017933926604423282),(1033,29319845736439718850330655),(1036,1139547610761887858),(1038,12765561280206010277919),(1043,1121523315976560841),(1052,70730278001249820706267283),(1053,37782289436121743336136726),(1055,477436539572674570),(1068,96722773211589328304013344),(1069,9335151500564874297500),(1070,8523377665534265466995),(1073,16643448862),(1075,1932097572362117152),(1078,819735405792378934),(1082,986407080079966322),(1085,183),(1087,981864992377716826),(1090,37782879903082083833348125),(1094,1914098568290648138),(1096,777500097263769101223275757627),(1097,1139547605325471858),(1098,1134987379708313724),(1100,1441255788298625049),(1104,123157516910679),(1111,127008761372807),(1112,3579078221848289452046),(1131,15436791990),(1149,990912325082046578),(1154,1139547609687761010),(1161,11806479189566818615319),(1162,4611951761044053114905),(1165,29319698112917294823981070),(1177,138552827887740),(1180,9298140911124588765262),(1183,1139547610090455154),(1184,986407080079450226),(1189,13892722831),(1196,138555109695602),(1197,8338874179505261527154),(1216,3383583),(1218,9187537021625127215218),(1220,1711436585058926652),(1221,10551947470165694996502),(1228,1585320401054597151),(1231,3383611),(1236,8634067138824910782578),(1238,990912328974811250),(1242,1121523315976298665),(1245,107214867447922),(1246,1040445877025063113),(1249,136354475982944),(1251,10551947470165694996494),(1255,16644751542),(1257,986407080079573106),(1263,2629947),(1264,37782510797050629058805791),(1274,873796744135131270),(1276,37782879880570134352855066),(1278,3383643),(1282,707150362641645626),(1287,1040449725382910154),(1296,117659959279646),(1298,1121530463137374361),(1300,3416445),(1305,123709622239385),(1309,14430003350),(1313,3383631),(1328,8670987641972487217325),(1354,1630371791766306890),(1368,972895730905194646),(1372,1040449725315760270),(1377,4612172457219889520669),(1390,96218408665131),(1393,1139544861848600780),(1394,8043618171438351753274),(1395,1044962121573064870),(1401,139104060407869),(1403,4612208486017445355549),(1411,995408227322675336),(1413,129207784546474),(1415,120410617782426),(1421,27808651491856696322809878),(1422,119861130215514),(1427,1121520016703504534),(1428,8634067138824709456076),(1433,187),(1437,10551803340134145040406),(1439,1040449725517127830),(1445,1053955570891857998),(1454,29319698112917294823981078),(1456,4206308040108220506130),(1458,1585320401054588960),(1469,1585320401323024416),(1477,13892706443),(1480,1008925627905581208),(1481,1053929182612791326),(1483,65289927304997658451706002),(1485,118761685926023),(1494,1121520017039089872),(1498,1135036313882042570),(1499,130307229155533),(1505,1013412181545558074),(1514,1873550777474736160),(1526,129758144512075),(1528,1139539913106366621),(1529,37782879903088682245521440),(1537,9298217465724473000070),(1545,124806650757288),(1551,118761684885575),(1562,1558361475721682970),(1563,1040418382992457758),(1564,1121523315976626377),(1582,1040450275608019079),(1583,29319845686869884500394006),(1609,1441184869798633497),(1612,1139539913106604205),(1618,15436529779),(1629,138555109589116),(1632,136351925583930),(1637,114857251076358489888112700),(1661,981871590654828571),(1666,1139531116342124698),(1671,851282596570955932),(1683,14497276099),(1701,1414215499172503602),(1712,1589839395119923259),(1718,159),(1731,16644489360)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x544117800d026d 0x1dc04a8005046a 0xc9c0e68d87000b 0xf7c3e785b7139e) (w 0x19403089cf064e 0xa0c35a400d90f6 0x1a044e187bd1212 0x734096800704d2)) (q (w 0x36006806103ea 0x273a032c007139d 0x16dc006887b01be 0x1a3c20f406b80c2) (w 0x1ce34488ba80e3 0x201424b875d0139 0x9844de407b8b6e 0xab41064083862e))) (q (q (w 0xfba045c1930aa2 0xa2047c1a508be 0x2d945ae878f05c6 0x32ec410828d09f2) (w 0x5c41a288850b1a 0x239c48481cd1082 0xa64e78469119a 0xf045cd818509ed)) (q (w 0x2ca43f2876f072e 0x24624d89a911f6 0x15e45bd8d6112e5 0x273c01480910aae) (w 0x247c4b5894f11ce 0x7340778061001a 0x2082014c87b00d6 0x5c40a38b5d011e)))) (q (q (q (w 0x23e1ef84f91212 0x147c3c78747096d 0x24242ab81ff0b3e 0xb9c047409189f2) (w 0x23e46689cf0936 0x1dbc5ae83d50eb5 0x15e468288fb02d6 0x40c1ef84f90132)) (q (w 0x74a04ec49b167e 0x9ec0b580a780a2 0x2744b983470122 0xf7c24d8b3f0206) (w 0x23c42088cd139e 0x239c4a7887b0052 0x3403081cd01de 0x23e08981d68053))) (q (q (w 0x2464e786830005 0x21ec0148061001a 0x2760a089588053 0x15a42b580b70625) (w 0x198451989d28153 0x200403381d30206 0xc054827b02d6 0xa44e78cc10122)) (q (w 0x34030809d10f6 0x2541b6400d839a 0x21ec032800c8053 0x15449b86d4801b) (w 0x2c41bc40558302 0x3600686ca80c3 0x1cc423182b90001 0x20ec4c582630e12))))) (q (q (q (q (w 0x2d82000c181068e 0x1cf4231878d0192 0x19638489810e62 0x61a033c17b0e35) (w 0x2c6a048c1a51562 0x2762ae82cd025e 0xbec22c8403037d 0x2be34480528153)) (q (w 0x2c603b836f079d 0x2ce344887b0765 0x2ce059887b04c9 0x140a05ac6890765) (w 0xa7c06940b78d12 0xabc05286db091a 0x156c1a582a905b6 0x141c03f8081043a))) (q (q (w 0x88a052c50b0352 0x143c41583f70412 0x2fc43d440b99162 0x1d94198882b079a) (w 0x155c2ac855b0abe 0x2f64c58c5f0e1a 0x176c43682670525 0x40c07684f5017e)) (q (w 0x1f403f8081017a 0xa8c0f982d10172 0x1a2443580a51016 0x349c26a85cf0d26) (w 0x1a2446140c18bea 0x175c5f685448187 0x13c427a8045090a 0x1e14081861f13fa)))) (q (q (q (w 0x26645ae87c30d12 0x67406185e90182 0x217443d876d016e 0x30643d876c808b) (w 0x3b427880bf0365 0x2d7205fc4d50206 0x1fc04080bf017a 0x1b4168813b0172)) (q (w 0x19d469384d50d26 0x1a2443588bf0d52 0x2c1c579837880db 0x246c3c7807d0e8e) (w 0x16f405286291332 0xc644da82551016 0x1a2445f886b00da 0xbfc26a85cf0d26))) (q (q (w 0x1aa433981870d62 0x2dc0618d2710ba 0x2cc43d80450182 0x21ec039800d0162) (w 0x2bc43d826500ee 0x233a022c09710f6 0x27f461a406d8d12 0x40c029878509e2)) (q (w 0xb34344841f0b42 0x1ce0c084bf0aba 0x672052c30100a9 0x2d43b6806d00e6) (w 0x116022887b04ca 0x14841a0858d1021 0x1c403c8309009e 0xaf43ac818108d2)))))) (q (q (q (q (q (w 0x1e405d406d8766 0x163440b807100e7 0xac46082e90682 0xc0c00c87a2815f) (w 0x203427c85b30c0a 0x1cc18480cf0c3e 0x21bc46e80790c76 0x236446a83f7116a)) (q (w 0x1c645a88e300e2 0xae446186db0d21 0xcb419582e3042a 0x1e3c3a386e106f2) (w 0x13e41a0899916ba 0x135403c8309009e 0x290c3d440b18d26 0x2d74347878509c2))) (q (q (w 0x155c18484f91332 0x604058841f1026 0x1d5c649407180e2 0x13c40a84f90682) (w 0x2c7403c80730612 0x2bc0368071117e 0x1b62e7887b0376 0x16417187971995)) (q (w 0xd1c0c080511316 0x1d6423489391242 0x19a038c3b3057a 0x20404740678c4e) (w 0x15c02c8c5e811f 0x27f4514808f00ce 0x1e143c387470e22 0x22d42ae85a10f1e)))) (q (q (q (w 0x237443788e911aa 0x107c06c88c880af 0xd1c25f855d13f2 0x55446788bb0206) (w 0xb32033c181039a 0x2252057c24905c6 0x61c24f8b0b04ea 0x16dc15f85a50afe)) (q (w 0x307c22440b1921a 0x9c05884d1036a 0x1c3427c876500ee 0x2bc0c0898b16ba) (w 0x12141d280388163 0x208c29084f109ea 0x40c02c810912da 0x24cc05781cd0162))) (q (q (w 0x19c0578921015e 0xe6036807100ae 0x21fc4fa849f0cb1 0x16940c38b0b04ea) (w 0x16dc15f80d90406 0x7c3d7405791ea 0xf341ec83d70102 0xc04170833100aa)) (q (w 0x7e1a3878d1926 0x23c1eb82f50551 0x1cf43a189810dba 0x29200fc999003e) (w 0x1d1c388878d011e 0x158c053801f0f1e 0x24f431084290aca 0x34349807700ae))))) (q (q (q (q (w 0x135446c893710fa 0xa4c2ed86a8803f 0x21fc32d825d010e 0xb9424f806113c2) (w 0x13d403b87f505c6 0x14843108c5d09e2 0x40c02c877b127a 0xd1c45f800d003e)) (q (w 0x24444a18b1d11b2 0x11403680710072 0x262a00fc87b001a 0x277c231403980a2) (w 0xe417182e50f1a 0x24d401589511182 0x1b443d801f11b6 0xaea00fc00d008a))) (q (q (w 0xc2201cc3f70aba 0x3292007c00f03f2 0x2f52022c87b003e 0x54c1a3855d040a) (w 0x235c03c800f0d32 0x11439a82ab1376 0x15643d801f001a 0x1a640a983b30071)) (q (w 0x1e4067805d0d36 0x1cd446b82ab0b7e 0x7c0068055008a 0x7c43d80eb10f6) (w 0x5040af80228073 0xfc01e81d6808b 0x196c0b587c4807b 0x19643288551052a)))) (q (q (q (w 0x7b419980a0807f 0x2040bc81d105ea 0xae4195405580fe 0xccc38486db0e62) (w 0x15e5ae81d3015a 0x28ec6938521026d 0x343a00ac00b002a 0x134c31586ad036e)) (q (w 0x19cc2a387ab0922 0x1660e5818703ee 0x326411081eb05a1 0x101c0a487b30f7e) (w 0x14c0e580590c52 0x522033c5bd0d12 0x19d42c082390c56 0xed435485e50346))) (q (q (w 0x16f41ba80670be6 0x19e34480530282 0x1661fe8c3900b1 0x1b6c37282f10615) (w 0x91c0568b5d0532 0x204129406d82e2 0x267c0ea834906fe 0xbfc42c873d1302)) (q (w 0x21c14985db0d62 0x13d424e886d0092 0x5c4036810309e2 0xd041b1827f1056) (w 0xb4403a862f0d92 0x72c0fd841d095e 0x230c4da82191872 0x164349886b0fd2))))))) (q (q (q (q (q (q (w 0x7340a0805300ce 0xecc03b8689001a 0x162024c6891176 0x30202cc3fd03f2) (w 0x25c01c887b0092 0x1c62dd809a8093 0x12643d80390092 0x133438e87f30441)) (q (w 0x124410084f11736 0x1f7c2f9818680eb 0x2b74131407580ea 0xbbc110816b011a) (w 0x1b441581ff0116 0x13d4276810301c2 0x101c3ef85d90bae 0x1d41cb839d083a))) (q (q (w 0x230c0e680150d26 0x233c1a3805310d6 0xecc3f485bd116a 0x7fc23f821280db) (w 0x46c2a88b0f008e 0x8c4278807d01ba 0x7342568c03093a 0x154424e886c808f)) (q (w 0x7bc0ff812b0116 0x30e44da8219008e 0xecc3f4807700da 0x12401c88bb00a6) (w 0x734006887b002a 0xe403880970d12 0x155c04f404790f6 0x5ac50280dd18be)))) (q (q (q (w 0xa243348313161e 0x250443a81030bae 0x37c24d853913a6 0x4240b58b5c8093) (w 0x7e4406806d961e 0x1d6402484f90a42 0x126001849b1376 0x1c6587816b0b19)) (q (w 0x37462f80130441 0x19a41898b0f02d6 0x21d408185d70512 0x4e2db849b13a6) (w 0x14840fc806d1045 0x126c013801309f2 0x4a013c1cd008a 0x244c5ae40139282))) (q (q (w 0x2c3c3c7816b0e8e 0x4c27c81f916ca 0x126c2348077004e 0x2c3c3708d4a8027) (w 0x18418987db05be 0xa2432d86690d6e 0x126c4e988750bae 0x1c44084027868e)) (q (w 0x2d2c013852103f2 0x1240098921068e 0xc06f80450b6e 0xe44dd81cd0936) (w 0x4e006804710f6 0xe9c41582ff0085 0x582021c5790aea 0x13c40c83410e9e))))) (q (q (q (q (w 0x1e243a386dd0086 0x8c27c8b650f1e 0x15c30b810c8087 0x2ca40b5812b085e) (w 0x230c0e685510a9a 0x16c357404990d6 0x1f0c3c785e90e8e 0x15402b84db16ca)) (q (w 0x159402484850c92 0x18845f985570ac6 0x230c2db863d0076 0x233c1a387e910d6) (w 0xf445a89bb0086 0xee45d83b3083e 0x2dec32d81dd0f0d 0x1542024c5570856))) (q (q (w 0x1e4a02dc95b0eba 0x300c37f8187080e 0x1ec024805b0942 0x233c1a389bb095a) (w 0x149a024c9b5116a 0x1f0c17b85e90792 0x15c08884db04ee 0x159401f848500aa)) (q (w 0x18845f985570ac6 0x21ac46180490c7a 0x26ec02188cf068e 0x1dc03f8081116a) (w 0x22ec1d9841f007a 0x1e3417f8122807b 0x13e45b2878f0e8e 0xf42db803b0c7a)))) (q (q (q (w 0x22ec02188cf068e 0x107c34788b51376 0x11c43d80390026 0xc46b4013801a) (w 0x158432081da8077 0x14d400b403d95ee 0x186446440178936 0x117c28783f30c06)) (q (w 0x9742ab861f175a 0x190413186b90d6e 0x20ac0b882d5069a 0x1244153403f810a) (w 0x17a021c4f109ea 0x144c0f240498442 0x1562e285cf07be 0x2ae4507809507e1))) (q (q (w 0x27d432c405787be 0x1dec210405b809a 0x246c2d181810f1e 0x694017809080bf) (w 0xda017c187075e 0x26b2005c00b0022 0x461f78401086e 0x18a01bc5bf0135)) (q (w 0x1e8a030c0530d0e 0x8ec3ee406390ce 0x2640d0406d927e 0x1c62068083081a) (w 0x1da03ac28f00ed 0x298403b407b8522 0x20e34a80768103 0x1da043c98500ed)))))) (q (q (q (q (q (w 0x198c03b408b936a 0x23e2028076811b 0x1da048c3bd00ed 0xa403b405780ae) (w 0x1a3c00382688053 0x2e1c5800a800f 0xf2004cc130011 0x10b4017403d8ec2)) (q (w 0x66c5da81aa805f 0x1f404e4077881a 0x1ac4314095861a 0x9441a7406b8112) (w 0x25e2fa85e10bbe 0x8e42e5840d0011 0x120c0f38097095e 0x2c2b683fd00b2))) (q (q (w 0xfec1c380568013 0xca404081868017 0x300c02d80d90706 0x1dc043808d0c2a) (w 0x15e0dd85b7104e 0x1a2416e806b1376 0x4c46d40598112 0x1a24047813880b7)) (q (w 0x16400f82dd0112 0x22434485ff186e 0x5c09c401f9ada 0x1ac4dd801f0062) (w 0x1c34482dd0112 0x1661cc837a803f 0x148440683030031 0x6646e886f09f2)))) (q (q (q (w 0x24fc03682cb0569 0x1ae344801f05ba 0x3403bcd6d1095 0xf4428c81388103) (w 0x204035808d8b7e 0x7c469868905ba 0x1d1444c880c8103 0x2c00c85210a02)) (q (w 0x11402d88d907be 0x33040208d6d1096 0x20446d868f0556 0x78a00cc68905ba) (w 0xf7c1dd8513078e 0x1a3c0208cc100b6 0x16e03b82dd0556 0xd4c0b98ae513f1))) (q (q (w 0x23a400f88e31786 0x81c425407791b2 0x235403c85ab00ee 0x16c2098519002e) (w 0x1a3c1558cc10082 0x234c34482dd0032 0x344314019800e 0x1de29083de80b7)) (q (w 0x124573849f0735 0x2442f88b8b00f6 0xe400583bb07be 0x1a3c020827d008a) (w 0x35b416e89bb0cce 0x7c03585bf0d12 0x143f1400b80b6 0x1ee6b683bb0093))))) (q (q (q (q (w 0xc0c1a080250c09 0xbb4403804f0c3e 0x214403980790c76 0x217c510804500f6) (w 0x35b42d982dd0016 0x1a2400f806b0b7e 0x200a005c00700b6 0xfec1dd8011000a)) (q (w 0x5400f88650026 0x1ee43fa402585ba 0x17c22f87cd141e 0x17c400284f900fa) (w 0xfec1dd83df0022 0x1a2400f801300ee 0x10400a80890016 0x35b402d82dd0d1e))) (q (q (w 0x4402440058032 0x1a2400f83fb0776 0x1a3c02080150112 0x566b6805b05ba) (w 0xfcc27c80631529 0x37c4d685b3004e 0x21445f985570f42 0x1461b8b93002a)) (q (w 0x1a2400f8025068e 0x35b4044805b0016 0xb7434780410032 0x440158914800b) (w 0x1a2403b83fb102e 0x254447c805b0032 0x5ac48a40118016 0x14840fc8817161e)))) (q (q (q (w 0xe406f849b004e 0x35b402e88570022 0x60c4a888a10082 0x1a2416e800511f2) (w 0x16c00f800b0032 0x26ec0464005800e 0x7c16e805b00d6 0x28a005c0050d12)) (q (w 0xb94171832b13be 0x440e987e28023 0xd4c67d880300a2 0x35b4005804b0416) (w 0x104c03c85190b56 0xa2c00c805d002e 0x1a4c16e868f0082 0x4602d8689000a))) (q (q (w 0x1cf44c080e70fe9 0x4416283030146 0x104145805d002e 0x1434982dd0d1e) (w 0x64005805b0d12 0x2e5a005cd6d0fc6 0x124c2698b2701aa 0x44005825b0cd2)) (q (w 0x104c28c80790b4e 0x174020828b002e 0x16c3498d6d0d1e 0x1400c868905ba) (w 0x24c1d34005800e 0xb2416582cf0a02 0x2122003c93f00da 0x35b4006800510f6)))))))) (q (q (q (q (q (q (w 0x46197838c8017 0x7f40dc804d0059 0xc00785030022 0x16fc42488c111ae) (w 0x1445c824b000e 0x3e002871f0016 0x4fc041802f1015 0x1e1c3c6860b0fd2)) (q (w 0x25410281030e7e 0x92c46b8003117e 0xd1c42488c11172 0x1445a800f119e) (w 0x118c068881c8023 0x6c37089fd0672 0x271c3ed87d104be 0x157403289890e6e))) (q (q (w 0x188445f8503013a 0x442df88c90136 0x230c435824b088a 0x233c1a388491182) (w 0x1c7c00288b5001e 0x3e6b6887b000a 0x3c008c00500c1 0xe5c02a401590f6)) (q (w 0xe7402c401787f6 0x93c449886c8033 0x26400c81e3077e 0x2e4200cc8b90046) (w 0x20ac1b08325144a 0x13c184890515c6 0x22fc40985570abe 0x22d400b841f0032)))) (q (q (q (w 0x199c00288c11172 0x5445c80570e3e 0x66002800b001e 0x22441f9888d0e65) (w 0xb0441581ff0a9a 0xdf432a85b3052a 0x21ac1cc8669092e 0x1fa200dc8b91186)) (q (w 0x6c014401f800a 0x5c20f801d117e 0x233c1a3801f1296 0x232446088b50032) (w 0x3c00a88b900ae 0x1406d80050016 0x3e00280d710f6 0x5140818001119d))) (q (q (w 0x146401a80a9117e 0x22e446185ff0006 0x2edc03a86188003 0xd41f680010806) (w 0x3434288d7023a 0x3c46388b9116a 0x21ec00280db000a 0x9ba000c00501ae)) (q (w 0x1cd456187e907e6 0x1c4678621006e 0x20ac45c85bf001a 0x22d44648ca5010a) (w 0x36c002800f0002 0xc2000c87b000a 0x1bc042807102ee 0x1445c800f0002))))) (q (q (q (q (w 0x9bc10840079ada 0x20640fd852d0866 0x84079819f07a2 0xc3c18b85a6802b) (w 0x1fa445f826f08f2 0x4400a88cf044a 0x342098021083e 0x20ac45c80011092)) (q (w 0x14003800f010a 0x1406b887b1ada 0x212402388c08003 0x1e43d8001000a) (w 0x230401c80130075 0x21ec00080051092 0xea003cd6d000e 0x3e125887b000a))) (q (q (w 0x235c1d080790155 0x22e4424800d0fd2 0x92c0008007000a 0x366b6887b001e) (w 0x1a1c20f80670011 0xc5c23d8bac8013 0x20fa007c6ef0086 0xc1c514803f00fe)) (q (w 0x2cec05682630e12 0x24467800f0206 0x22ec46183db1016 0x20ac0b883450002) (w 0x14c45a8849010a 0x17fc343841f000a 0x96c339885a8013 0x233c0cf8bad095e)))) (q (q (q (w 0x2445f885d007a 0x14c042882b116a 0x26343841f000a 0x4dc5d6847b1071) (w 0x3e1ed800f062e 0x96c29186730975 0x233c19a819f175a 0x30e400788bf007a)) (q (w 0x242de808b115e 0x40298687083e 0x20ac45a800d0016 0x260028007010a) (w 0x101c0c385f306bd 0xdf42e583db0636 0x16dc04380310066 0x6b403481ae801f))) (q (q (w 0xcac37482a1018a 0xc1c38087310e36 0x2cec056825f0e12 0x107c085880b0f22) (w 0x230c435800307b6 0x2144158171068a 0xe00287e9116a 0x1ca446785b50251)) (q (w 0x135428c871507a2 0x21441586930b9e 0x216c16583f88023 0x42c0cf850102d2) (w 0xf4419a8529023e 0x107c11288cf0cce 0xc45f83f70022 0x1fa4004800f1192)))))) (q (w 0x21445d88491056 0x2c0008005116a 0x35b443d800d000e 0xe2c1c2817e8003) (w 0x35c002800d0002 0xb33000a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h32 h56 h59 h95 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3916 u8 8),(R u1 Z12 1),(R u1 Z12 1)⟩,Z807,Z1880,Z2706⟩,⟨⟨Z318,Z3999,Z318,Z318⟩,(R u82 Z1109 82),(R Z2060 u120 120),(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨(R Z510 u66 66),Z4093,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u32 Z1395 32),Z2230,Z3452⟩,⟨Z634,(R u34 (R u1 Z1668 1) 34),Z2370,Z3741⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3938,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 (R u65 Z866 65) 82),(R u34 Z1910 34),(R u56 Z2755 56)⟩,⟨⟨Z347,(R Z4023 u23 23),Z347,Z347⟩,Z1259,Z2109,(R Z3097 u64 64)⟩,⟨⟨Z545,Z4113,Z545,Z545⟩,(R Z1445 u96 96),Z2259,Z3521⟩,⟨Z665,(R u98 Z1742 98),(R (R Z2459 u47 47) u64 64),Z3806⟩⟩,⟨⟨⟨Z187,Z3959,Z187,Z187⟩,Z953,(R u98 Z1950 98),(R u59 Z2916 59)⟩,⟨⟨(R u1 Z408 1),Z4041,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1303 18),(R u98 Z2145 98),Z3222⟩,⟨⟨Z579,Z4131,Z579,Z579⟩,Z1500,(R (R Z2299 u47 47) u61 61),Z3616⟩,⟨Z718,Z1792,(R u34 (R u18 Z2557 18) 34),Z3852⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3978,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1044 u22 22) u23 23),Z2013,Z2977⟩,⟨⟨(R u65 Z447 65),Z4059,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u59 Z1350 59),(R u59 Z2190 59),Z3339⟩,⟨⟨Z612,Z4152,Z612,Z612⟩,Z1545,Z2339,Z3680⟩,⟨(R u95 Z758 95),(R u98 Z1828 98),(R (R Z2642 u119 119) u123 123),(R Z3896 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3922 u23 23),(R u65 Z26 65),(R u65 Z26 65)⟩,Z814,Z1887,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z330,Z4007,Z330,Z330⟩,(R Z1126 u88 88),Z2070,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z518,Z4100,Z518,Z518⟩,(R u32 Z1413 32),Z2240,Z3462⟩,⟨Z646,(R u98 (R u65 Z1694 65) 98),Z2376,Z3761⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3943 u23 23),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z902 82),(R u34 Z1918 34),Z2787⟩,⟨⟨Z380,(R Z4027 u23 23),Z380,Z380⟩,Z1271,Z2115,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z550,Z4117,Z550,Z550⟩,(R (R Z1469 u31 31) u61 61),Z2266,Z3568⟩,⟨Z671,Z1752,(R Z2483 u111 111),Z3823⟩⟩,⟨⟨⟨Z194,Z3964,Z194,Z194⟩,Z964,(R (R Z1979 u47 47) u55 55),Z2946⟩,⟨⟨(R u1 Z420 1),Z4045,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1316 82),(R u98 Z2154 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z590,Z4135,Z590,Z590⟩,Z1506,Z2311,Z3620⟩,⟨Z722,Z1799,(R u98 (R u82 Z2583 82) 98),Z3860⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u22 22),(R Z3982 u23 23),(R (R (R Z270 u2 2) u8 8) u22 22),(R (R (R Z270 u2 2) u8 8) u22 22)⟩,Z1053,(R u56 Z2019 56),Z2994⟩,⟨⟨Z455,Z4064,Z455,Z455⟩,(R u95 Z1368 95),Z2205,Z3378⟩,⟨⟨Z617,Z4157,Z617,Z617⟩,(R u127 (R u95 Z1592 95) 127),Z2356,Z3688⟩,⟨Z777,(R u98 Z1838 98),Z2647,(R Z3901 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3928,(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z824 u96 96),Z1894,Z2745⟩,⟨⟨Z334,Z4014,Z334,Z334⟩,(R u95 Z1172 95),Z2091,(R u59 Z3042 59)⟩,⟨⟨Z525,Z4104,Z525,Z525⟩,Z1428,Z2250,Z3467⟩,⟨Z652,(R u98 Z1730 98),Z2380,Z3765⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3948,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z909 82),(R u98 Z1936 98),(R Z2802 u120 120)⟩,⟨⟨Z392,(R Z4032 u23 23),Z392,Z392⟩,Z1282,(R u34 Z2122 34),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z556,Z4122,Z556,Z556⟩,(R u95 Z1474 95),Z2270,Z3591⟩,⟨Z695,Z1778,(R Z2487 u128 128),Z3829⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3969,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z998 82),Z1985,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u1 Z426 1),Z4051,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1325 82),(R u98 Z2163 98),Z3319⟩,⟨⟨Z597,Z4140,Z597,Z597⟩,(R u32 Z1513 32),(R (R Z2325 u111 111) u125 125),Z3639⟩,⟨Z735,(R u34 Z1803 34),(R u59 Z2596 59),Z3873⟩⟩,⟨⟨⟨Z287,Z3986,Z287,Z287⟩,Z1063,Z2039,Z3001⟩,⟨⟨Z472,Z4082,Z472,Z472⟩,(R u95 Z1373 95),(R (R Z2219 u111 111) u123 123),Z3417⟩,⟨⟨Z621,Z4166,Z621,Z621⟩,(R u127 (R u95 Z1598 95) 127),Z2361,Z3706⟩,⟨(R u32 Z783 32),Z1850,(R Z2671 u20 20),(R Z3906 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3933,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 (R u1 Z840 1) 18),Z1901,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z342,(R Z4018 u23 23),Z342,Z342⟩,Z1242,Z2100,(R u59 Z3075 59)⟩,⟨⟨Z539,Z4108,Z539,Z539⟩,Z1440,Z2255,Z3493⟩,⟨Z659,(R u98 Z1736 98),Z2448,Z3794⟩⟩,⟨⟨⟨Z174,Z3952,Z174,Z174⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1943 98),(R (R u56 (R Z2880 u55 55) 56) u64 64)⟩,⟨⟨(R Z403 u88 88),Z4037,(R Z403 u88 88),(R Z403 u88 88)⟩,(R u18 Z1290 18),(R u34 Z2132 34),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z564,Z4126,Z564,Z564⟩,(R u95 Z1484 95),Z2276,Z3604⟩,⟨Z705,Z1782,Z2537,Z3841⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3973,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1012 82),(R (R Z2008 u111 111) u119 119),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z440 65),Z4055,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1332 82),(R u59 Z2178 59),Z3327⟩,⟨⟨Z607,Z4147,Z607,Z607⟩,Z1533,Z2330,Z3651⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1814 34),Z2624,Z3878⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3995,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1070,Z2046,Z3016⟩,⟨⟨Z491,Z4086,Z491,Z491⟩,Z1381,Z2223,Z3434⟩,⟨Z630,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2365,Z3733⟩,⟨Z790,Z1867,Z2693,(R Z3911 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3917 u8 8),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z808,Z1881,Z2710⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z4000,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,(R u82 Z1119 82),(R Z2063 u120 120),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z512,Z4097,Z512,Z512⟩,(R u32 Z1400 32),Z2233,Z3456⟩,⟨Z637,(R u34 (R u1 Z1669 1) 34),Z2371,Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3939,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z887 18),(R u34 Z1911 34),(R u56 Z2756 56)⟩,⟨⟨Z350,(R Z4024 u23 23),Z350,Z350⟩,Z1265,Z2111,Z3111⟩,⟨⟨Z546,Z4114,Z546,Z546⟩,Z1447,Z2261,Z3524⟩,⟨Z667,(R u98 (R Z1745 u66 66) 98),(R (R Z2460 u47 47) u64 64),Z3808⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3960,(R Z188 u66 66),(R Z188 u66 66)⟩,Z961,Z1955,(R u59 Z2926 59)⟩,⟨⟨(R u1 Z411 1),Z4042,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1305 18),(R u98 Z2148 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z586,Z4132,Z586,Z586⟩,(R u32 Z1501 32),(R (R Z2300 u47 47) u61 61),Z3617⟩,⟨Z719,Z1794,(R u34 (R u18 Z2560 18) 34),Z3854⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3979,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1046 u22 22) u23 23),(R u56 Z2014 56),Z2978⟩,⟨⟨(R u65 Z449 65),Z4060,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u59 Z1351 59),(R Z2192 u47 47),Z3341⟩,⟨⟨Z613,Z4153,Z613,Z613⟩,Z1546,Z2341,Z3682⟩,⟨(R u95 Z762 95),(R u98 Z1829 98),(R Z2644 u123 123),(R Z3897 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3923,(R u65 Z27 65),(R u65 Z27 65)⟩,Z816,Z1888,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z331,Z4011,Z331,Z331⟩,(R u95 Z1166 95),Z2076,(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z519,Z4101,Z519,Z519⟩,(R Z1418 u20 20),Z2241,Z3463⟩,⟨Z648,(R u98 (R u65 Z1695 65) 98),Z2377,Z3762⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3944,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z903 82),(R u34 Z1922 34),Z2788⟩,⟨⟨Z383,(R Z4028 u23 23),Z383,Z383⟩,Z1274,Z2116,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z551,Z4118,Z551,Z551⟩,(R (R Z1470 u31 31) u61 61),Z2267,Z3572⟩,⟨Z690,Z1764,(R (R Z2484 u111 111) u128 128),Z3826⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3965,(R u1 Z195 1),(R u1 Z195 1)⟩,Z966,(R (R Z1982 u47 47) u55 55),Z2947⟩,⟨⟨(R u1 Z421 1),Z4047,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1319 82),(R u98 Z2157 98),(R Z3229 u128 128)⟩,⟨⟨Z592,Z4136,Z592,Z592⟩,Z1507,Z2320,Z3632⟩,⟨Z723,(R u34 Z1800 34),(R u98 (R u82 Z2586 82) 98),Z3861⟩⟩,⟨⟨⟨Z275,Z3983,Z275,Z275⟩,Z1057,(R u56 Z2025 56),Z2995⟩,⟨⟨Z460,Z4079,Z460,Z460⟩,Z1369,Z2211,Z3382⟩,⟨⟨Z618,Z4160,Z618,Z618⟩,(R u127 (R u95 Z1594 95) 127),Z2357,Z3694⟩,⟨Z778,(R u98 Z1839 98),(R u56 Z2652 56),(R Z3902 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3929,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z826 u96 96),Z1898,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z335,Z4015,Z335,Z335⟩,(R (R Z1178 u88 88) u119 119),Z2093,Z3071⟩,⟨⟨Z529,Z4105,Z529,Z529⟩,Z1429,Z2252,Z3488⟩,⟨Z653,(R u98 Z1731 98),Z2381,Z3767⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u20 20),Z3949,(R (R (R Z164 u2 2) u8 8) u20 20),(R (R (R Z164 u2 2) u8 8) u20 20)⟩,(R u82 Z910 82),(R u98 Z1937 98),(R Z2805 u120 120)⟩,⟨⟨(R Z400 u88 88),(R Z4033 u23 23),(R Z400 u88 88),(R Z400 u88 88)⟩,Z1285,(R u34 Z2125 34),Z3177⟩,⟨⟨Z557,Z4123,Z557,Z557⟩,(R u95 Z1475 95),Z2271,Z3594⟩,⟨Z700,Z1779,Z2488,Z3830⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3970,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1000 82),Z1988,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z429,Z4052,Z429,Z429⟩,(R u82 Z1328 82),Z2166,Z3321⟩,⟨⟨Z599,Z4141,Z599,Z599⟩,(R u32 Z1516 32),(R (R Z2326 u111 111) u125 125),Z3641⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1810 34),(R u59 Z2602 59),Z3874⟩⟩,⟨⟨⟨Z288,Z3992,Z288,Z288⟩,Z1064,Z2041,Z3003⟩,⟨⟨(R Z484 u2 2),Z4083,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1375,(R Z2220 u123 123),Z3424⟩,⟨⟨Z622,Z4167,Z622,Z622⟩,(R u127 (R u95 Z1599 95) 127),Z2362,Z3716⟩,⟨Z784,Z1852,Z2681,(R Z3907 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3934,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 (R u65 Z859 65) 82),Z1903,(R Z2751 u125 125)⟩,⟨⟨Z344,(R Z4020 u23 23),Z344,Z344⟩,Z1247,Z2102,(R u59 Z3079 59)⟩,⟨⟨Z542,Z4109,Z542,Z542⟩,(R Z1441 u96 96),Z2256,Z3495⟩,⟨Z660,(R u98 Z1737 98),Z2453,Z3800⟩⟩,⟨⟨⟨Z176,Z3954,Z176,Z176⟩,Z917,(R u98 Z1944 98),Z2912⟩,⟨⟨(R Z404 u88 88),Z4038,(R Z404 u88 88),(R Z404 u88 88)⟩,(R u18 Z1296 18),(R u34 Z2134 34),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z565,Z4127,Z565,Z565⟩,(R u95 Z1487 95),Z2283,Z3613⟩,⟨Z713,Z1789,Z2538,Z3847⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3974,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1021 u88 88),(R (R Z2009 u111 111) u119 119),Z2965⟩,⟨⟨(R u65 Z441 65),Z4056,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1334 82),(R u59 Z2180 59),Z3328⟩,⟨⟨Z608,Z4148,Z608,Z608⟩,Z1534,Z2331,Z3652⟩,⟨Z751,Z1824,Z2630,Z3879⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3996,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1074,Z2052,Z3017⟩,⟨⟨Z497,Z4090,Z497,Z497⟩,(R u95 Z1384 95),Z2224,Z3437⟩,⟨Z631,Z1659,Z2367,Z3735⟩,⟨(R u32 Z793 32),Z1868,(R Z2696 u120 120),(R Z3912 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3918,(R u65 Z24 65),(R u65 Z24 65)⟩,Z810,Z1882,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z328,Z4005,Z328,Z328⟩,(R u82 Z1120 82),Z2064,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z513,Z4098,Z513,Z513⟩,(R u32 Z1401 32),Z2235,Z3458⟩,⟨Z638,(R u98 (R u65 Z1689 65) 98),Z2374,Z3758⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3940,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R u34 Z1916 34),(R u56 Z2767 56)⟩,⟨⟨Z351,(R Z4025 u23 23),Z351,Z351⟩,Z1267,Z2112,Z3112⟩,⟨⟨Z547,Z4115,Z547,Z547⟩,Z1453,Z2262,Z3525⟩,⟨Z668,Z1746,Z2474,Z3809⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3962,(R Z190 u66 66),(R Z190 u66 66)⟩,Z962,Z1958,(R u59 Z2928 59)⟩,⟨⟨(R u1 Z414 1),Z4043,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1306 18),(R u98 Z2151 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z587,Z4133,Z587,Z587⟩,(R u32 Z1503 32),(R (R Z2302 u47 47) u61 61),Z3618⟩,⟨Z720,Z1795,(R u34 (R u18 Z2561 18) 34),Z3855⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3980,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1051,Z2016,Z2989⟩,⟨⟨(R u65 Z450 65),Z4062,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u59 Z1357 59),Z2198,Z3343⟩,⟨⟨Z614,Z4155,Z614,Z614⟩,(R Z1547 u96 96),Z2343,Z3684⟩,⟨(R u95 Z767 95),(R u98 Z1836 98),(R (R Z2645 u119 119) u123 123),(R Z3899 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3924,(R u65 Z28 65),(R u65 Z28 65)⟩,Z818,Z1892,Z2732⟩,⟨⟨Z332,Z4012,Z332,Z332⟩,Z1167,Z2083,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z522,Z4102,Z522,Z522⟩,Z1423,Z2242,Z3464⟩,⟨Z650,(R u34 Z1720 34),Z2378,Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3945,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z906 82),(R u34 Z1923 34),Z2789⟩,⟨⟨Z384,(R Z4029 u23 23),Z384,Z384⟩,Z1277,Z2117,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z554,Z4119,Z554,Z554⟩,(R (R Z1471 u31 31) u61 61),Z2268,Z3582⟩,⟨Z692,Z1770,(R (R Z2485 u111 111) u128 128),Z3827⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3967,(R u1 Z205 1),(R u1 Z205 1)⟩,Z967,(R (R Z1983 u47 47) u55 55),Z2948⟩,⟨⟨(R u1 Z423 1),Z4048,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1322 82),(R u98 Z2160 98),Z3317⟩,⟨⟨Z593,Z4138,Z593,Z593⟩,Z1510,(R (R Z2323 u111 111) u125 125),Z3633⟩,⟨Z724,(R u34 Z1801 34),(R u98 (R u82 Z2587 82) 98),Z3866⟩⟩,⟨⟨⟨Z281,Z3984,Z281,Z281⟩,Z1058,(R u56 Z2028 56),Z2997⟩,⟨⟨Z462,Z4080,Z462,Z462⟩,Z1370,(R (R Z2217 u111 111) u123 123),Z3385⟩,⟨⟨Z619,Z4161,Z619,Z619⟩,(R u127 (R u95 Z1595 95) 127),Z2358,Z3697⟩,⟨(R u32 Z780 32),(R u98 Z1840 98),(R u56 Z2653 56),(R Z3904 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3930,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 (R u1 Z836 1) 18),Z1899,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z336,Z4016,Z336,Z336⟩,Z1235,Z2094,(R u59 Z3073 59)⟩,⟨⟨Z531,Z4106,Z531,Z531⟩,Z1430,Z2253,Z3489⟩,⟨Z654,(R u98 Z1732 98),Z2435,Z3773⟩⟩,⟨⟨⟨Z172,Z3950,Z172,Z172⟩,(R u82 Z912 82),(R u98 Z1938 98),(R u56 Z2871 56)⟩,⟨⟨Z401,Z4034,Z401,Z401⟩,Z1286,(R u34 Z2126 34),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z558,Z4124,Z558,Z558⟩,Z1478,Z2273,Z3595⟩,⟨Z702,Z1780,Z2512,Z3831⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3971,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1010 82),(R (R Z2005 u111 111) u119 119),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z434 65),Z4053,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1329 82),Z2170,Z3323⟩,⟨⟨Z601,Z4142,Z601,Z601⟩,(R Z1525 u22 22),(R (R Z2328 u111 111) u125 125),Z3642⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1812 34),(R u59 Z2608 59),Z3875⟩⟩,⟨⟨⟨Z289,Z3993,Z289,Z289⟩,Z1065,Z2042,Z3004⟩,⟨⟨Z486,Z4084,Z486,Z486⟩,(R u95 Z1378 95),(R (R Z2221 u111 111) u123 123),Z3427⟩,⟨Z626,(R (R u95 Z1600 95) u96 96),Z2363,Z3719⟩,⟨(R u32 Z787 32),Z1854,Z2682,(R Z3908 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3935,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 (R u65 Z862 65) 82),Z1905,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z345,(R Z4021 u23 23),Z345,Z345⟩,Z1248,Z2103,(R u59 Z3081 59)⟩,⟨⟨Z543,Z4111,Z543,Z543⟩,(R Z1442 u96 96),Z2257,Z3496⟩,⟨Z663,(R u98 Z1739 98),(R (R Z2456 u47 47) u64 64),Z3801⟩⟩,⟨⟨⟨Z184,Z3955,Z184,Z184⟩,Z950,(R u98 Z1948 98),(R u59 Z2914 59)⟩,⟨⟨(R Z405 u88 88),Z4039,(R Z405 u88 88),(R Z405 u88 88)⟩,(R u18 Z1297 18),(R u34 Z2135 34),Z3220⟩,⟨⟨Z568,Z4128,Z568,Z568⟩,Z1490,Z2294,Z3614⟩,⟨Z715,Z1790,Z2539,Z3848⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3975,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1023,(R (R Z2010 u111 111) u119 119),Z2966⟩,⟨⟨(R u65 Z443 65),Z4057,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1341,(R u59 Z2184 59),Z3335⟩,⟨⟨Z610,Z4149,Z610,Z610⟩,Z1535,Z2332,Z3661⟩,⟨(R u95 Z753 95),(R u98 Z1826 98),Z2636,Z3881⟩⟩,⟨⟨⟨Z300,Z3997,Z300,Z300⟩,Z1075,Z2055,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z498,Z4091,Z498,Z498⟩,(R Z1391 u123 123),Z2228,Z3439⟩,⟨Z632,(R u34 (R u1 Z1663 1) 34),Z2368,Z3738⟩,⟨(R u32 Z796 32),Z1872,(R Z2699 u120 120),(R Z3913 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3919,(R u65 Z25 65),(R u65 Z25 65)⟩,Z812,Z1886,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z329,Z4006,Z329,Z329⟩,(R u82 Z1121 82),Z2065,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z517,Z4099,Z517,Z517⟩,(R u32 Z1406 32),Z2236,Z3460⟩,⟨Z645,(R u98 (R u65 Z1692 65) 98),Z2375,Z3759⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3942,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z901 82),(R u34 Z1917 34),(R Z2778 u22 22)⟩,⟨⟨Z352,(R Z4026 u23 23),Z352,Z352⟩,Z1268,Z2114,Z3113⟩,⟨⟨Z548,Z4116,Z548,Z548⟩,Z1455,Z2265,Z3553⟩,⟨Z670,Z1751,(R (R Z2482 u111 111) u128 128),Z3813⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z3963 u23 23),(R Z191 u66 66),(R Z191 u66 66)⟩,Z963,Z1959,(R Z2937 u61 61)⟩,⟨⟨(R u1 Z415 1),Z4044,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1311,(R u98 Z2152 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z588,Z4134,Z588,Z588⟩,(R u32 Z1504 32),Z2307,Z3619⟩,⟨Z721,Z1796,(R u98 (R u82 Z2577 82) 98),Z3857⟩⟩,⟨⟨⟨Z244,(R Z3981 u23 23),Z244,Z244⟩,Z1052,(R u56 Z2017 56),Z2992⟩,⟨⟨(R u65 Z452 65),Z4063,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1362 u31 31),Z2200,Z3359⟩,⟨⟨Z616,Z4156,Z616,Z616⟩,(R Z1548 u96 96),Z2345,Z3686⟩,⟨(R Z772 u111 111),(R u98 Z1837 98),(R (R Z2646 u119 119) u123 123),(R (R Z3900 u8 8) u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3927,(R u65 Z29 65),(R u65 Z29 65)⟩,Z821,Z1893,Z2736⟩,⟨⟨Z333,Z4013,Z333,Z333⟩,(R u95 Z1169 95),Z2088,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z524,Z4103,Z524,Z524⟩,Z1424,Z2247,Z3465⟩,⟨Z651,(R u34 (R Z1729 u2 2) 34),Z2379,Z3764⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3947,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z907 82),(R u98 Z1932 98),Z2799⟩,⟨⟨Z386,(R Z4031 u23 23),Z386,Z386⟩,Z1280,(R u34 Z2119 34),(R Z3121 u123 123)⟩,⟨⟨Z555,Z4121,Z555,Z555⟩,(R (R Z1473 u31 31) u61 61),Z2269,Z3589⟩,⟨Z694,Z1777,(R (R Z2486 u111 111) u128 128),Z3828⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3968,(R u1 Z206 1),(R u1 Z206 1)⟩,Z969,(R (R Z1984 u47 47) u55 55),Z2958⟩,⟨⟨(R u1 Z424 1),Z4049,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1323 82),(R u98 Z2161 98),Z3318⟩,⟨⟨Z594,Z4139,Z594,Z594⟩,(R u32 Z1512 32),(R Z2324 u111 111),Z3635⟩,⟨Z726,(R u34 Z1802 34),Z2594,Z3868⟩⟩,⟨⟨⟨Z282,Z3985,Z282,Z282⟩,Z1059,(R Z2033 u8 8),Z2998⟩,⟨⟨Z471,Z4081,Z471,Z471⟩,(R u95 Z1372 95),(R Z2218 u111 111),Z3405⟩,⟨⟨Z620,Z4165,Z620,Z620⟩,(R u127 (R u95 Z1597 95) 127),Z2359,Z3704⟩,⟨Z781,(R u98 Z1841 98),(R u56 Z2664 56),(R Z3905 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3931,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 (R u1 Z838 1) 18),Z1900,(R Z2749 u119 119)⟩,⟨⟨Z341,(R Z4017 u23 23),Z341,Z341⟩,Z1236,Z2096,(R u59 Z3074 59)⟩,⟨⟨Z536,Z4107,Z536,Z536⟩,Z1436,Z2254,Z3491⟩,⟨Z657,(R u98 Z1735 98),Z2446,Z3774⟩⟩,⟨⟨⟨Z173,Z3951,Z173,Z173⟩,(R u82 Z914 82),(R u98 Z1942 98),(R u56 (R u24 Z2875 24) 56)⟩,⟨⟨(R Z402 u88 88),Z4036,(R Z402 u88 88),(R Z402 u88 88)⟩,Z1288,(R u34 Z2131 34),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z559,Z4125,Z559,Z559⟩,Z1479,Z2275,Z3596⟩,⟨Z703,Z1781,Z2525,Z3832⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3972,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1011 82),(R Z2006 u111 111),(R Z2962 u123 123)⟩,⟨⟨(R u65 Z437 65),Z4054,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1331 82),(R u59 Z2173 59),Z3325⟩,⟨⟨Z606,Z4144,Z606,Z606⟩,Z1532,Z2329,Z3644⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1813 34),Z2623,Z3877⟩⟩,⟨⟨⟨Z293,Z3994,Z293,Z293⟩,Z1069,Z2044,Z3015⟩,⟨⟨Z489,Z4085,Z489,Z489⟩,(R u95 Z1379 95),(R (R Z2222 u111 111) u123 123),Z3432⟩,⟨Z628,(R u32 (R u24 Z1620 24) 32),Z2364,Z3726⟩,⟨(R u32 Z789 32),Z1866,Z2683,(R Z3909 u8 8)⟩⟩⟩,⟨⟨⟨⟨Z113,Z3937,Z113,Z113⟩,(R u82 (R u65 Z864 65) 82),(R u34 Z1906 34),Z2753⟩,⟨⟨Z346,(R Z4022 u23 23),Z346,Z346⟩,Z1254,Z2106,Z3085⟩,⟨⟨Z544,Z4112,Z544,Z544⟩,(R Z1443 u96 96),Z2258,Z3517⟩,⟨Z664,(R u98 Z1740 98),(R (R Z2458 u47 47) u64 64),Z3803⟩⟩,⟨⟨⟨Z185,Z3958,Z185,Z185⟩,Z952,(R u98 Z1949 98),(R u59 Z2915 59)⟩,⟨⟨Z406,Z4040,Z406,Z406⟩,(R u18 Z1299 18),(R u34 Z2137 34),Z3221⟩,⟨⟨Z575,Z4130,Z575,Z575⟩,(R Z1498 u125 125),(R (R Z2297 u47 47) u61 61),Z3615⟩,⟨Z716,Z1791,(R u34 (R u18 Z2551 18) 34),Z3849⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3976,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1043,Z2011,Z2972⟩,⟨⟨(R u65 Z446 65),Z4058,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u59 Z1345 59),(R u59 Z2186 59),Z3337⟩,⟨⟨Z611,Z4150,Z611,Z611⟩,Z1536,Z2333,Z3670⟩,⟨(R u95 Z756 95),(R u98 Z1827 98),(R (R Z2641 u119 119) u123 123),(R Z3895 u8 8)⟩⟩,⟨⟨⟨Z315,Z3998,Z315,Z315⟩,(R u82 Z1107 82),(R Z2058 u120 120),(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨(R Z509 u66 66),Z4092,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1394,Z2229,Z3451⟩,⟨Z633,(R u34 (R u1 Z1666 1) 34),Z2369,Z3739⟩,⟨Z805,Z1874,Z2700,(R Z3915 u8 8)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
