import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s2521676 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 12483543070) (lf 90119) (lf 90119)) (lf 88521357598865) (lf 56630687948871) (lf 136904835915945)) (node (node (lf 112710479126669) (lf 15369420854) (lf 112710479126669) (lf 112710479126669)) (lf 12416589993) (lf 15906480269) (lf 1693419988130267192)) (node (node (lf 14161207443) (lf 16107913328) (lf 14161207443) (lf 14161207443)) (lf 106114751766673) (lf 14832836821) (lf 3424567)) (node (lf 120409073901723) (lf 7084382990303170461848) (lf 1810525) (lf 3539321))) (node (node (node (lf 4764917767) (lf 12214255651) (lf 4764917767) (lf 4764917767)) (lf 8265006124671624773776) (lf 1035941177416278150) (lf 129758144315562)) (node (node (lf 96216999387275) (lf 16107651184) (lf 96216999387275) (lf 96216999387275)) (lf 6862972516324592599178) (lf 53331750412365) (lf 139104597278908)) (node (node (lf 47830836371475) (lf 16644874360) (lf 47830836371475) (lf 47830836371475)) (lf 837768498751226002) (lf 118761685926086) (lf 3293509)) (node (lf 103914386186389) (lf 139101174472891) (lf 123709890863261) (lf 123154966773776))) (node (node (node (lf 92918464454791) (lf 15436374118) (lf 92918464454791) (lf 92918464454791)) (lf 1482925) (lf 15638143177) (lf 1974385)) (node (node (lf 7600842271574514024582) (lf 14362001475) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 12685025453) (lf 132506252353743) (lf 3326217)) (node (lf 118209782210711) (lf 1499191) (lf 53332287234073) (lf 3490135)) (node (lf 1288047087694561294) (lf 1532087) (lf 123709823844512) (lf 113259898847256))) (node (node (node (lf 2885902347) (lf 123156980039726) (lf 2885902347) (lf 2885902347)) (lf 127005875364007) (lf 1053955576194228362) (lf 7852417075)) (node (node (lf 6493974569610265067656) (lf 136353267253326) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1450033) (lf 5839151123) (lf 3309861)) (node (lf 7969822190145161576596) (lf 66524816023607) (lf 123709622395033) (lf 3211625)) (node (lf 53328528793625) (lf 869298094524989600) (lf 128108608643271) (lf 105563585773596)))) (node (node (node (node (lf 1335431) (lf 117658348077086) (lf 1335431) (lf 1335431)) (lf 88521223381137) (lf 98531217821732469624815622) (lf 132506789159081)) (node (node (lf 43431850270731) (lf 136351656640566) (lf 43431850270731) (lf 43431850270731)) (lf 15637881001) (lf 1504246261309063182) (lf 136905641238713)) (node (node (lf 86321931657363) (lf 126458870415456) (lf 86321931657363) (lf 86321931657363)) (lf 132503030800529) (lf 16443416725) (lf 3277117)) (node (lf 8043492070650799079562) (lf 12685107379) (lf 123709890978005) (lf 83572547584016))) (node (node (node (lf 11208302727) (lf 12885426211) (lf 11208302727) (lf 11208302727)) (lf 417827) (lf 7047094345) (lf 1639370194458083372)) (node (node (lf 113809185431687) (lf 113262583201856) (lf 113809185431687) (lf 113809185431687)) (lf 4094009387) (lf 53331750412305) (lf 3187075)) (node (node (lf 87421443301523) (lf 131956831289446) (lf 87421443301523) (lf 87421443301523)) (lf 93091568025198314593337364) (lf 118761685827734) (lf 3342663)) (node (lf 121506572181645) (lf 139100906021037) (lf 8265136760400524181660) (lf 131951059927056))) (node (node (node (lf 110512261111943) (lf 16107462768) (lf 110512261111943) (lf 110512261111943)) (lf 1368103) (lf 1663051) (lf 1657386792527724592)) (node (node (lf 97316511015053) (lf 1916995) (lf 97316511015053) (lf 97316511015053)) (lf 15906349229) (lf 123709085556881) (lf 3424537)) (node (lf 1253401) (lf 1396146674501828630) (lf 136903762043093) (lf 3318163)) (node (lf 10805829775) (lf 1499295) (lf 128658163130530) (lf 10201374744))) (node (node (node (lf 10403045515) (lf 15704899630) (lf 10403045515) (lf 10403045515)) (lf 1384489) (lf 7315497035) (lf 8121131093)) (node (node (lf 7674638256168252850312) (lf 14362124374) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695688745) (lf 120410953375891) (lf 3309863)) (node (lf 1269787) (lf 66524816023593) (lf 8265118743802991411352) (lf 3285391)) (node (lf 18143888220177) (lf 811075) (lf 1044962122311188646) (lf 14631010332)))) (node (node (node (node (lf 89070240874630) (lf 15369224222) (lf 89070240874630) (lf 89070240874630)) (lf 123705863938193) (lf 127008023060679) (lf 9150634525732254580904)) (node (node (lf 43433863553039) (lf 13825949774) (lf 43433863553039) (lf 43433863553039)) (lf 1342096881098178570) (lf 114912858300559) (lf 136904768684216)) (node (node (lf 117110136348821) (lf 16913268832) (lf 117110136348821) (lf 117110136348821)) (lf 8855301943827497320592) (lf 1540279456911474758) (lf 3473729)) (node (lf 15944730714125) (lf 12550824107) (lf 139103053766869) (lf 95667175669776))) (node (node (node (lf 13355835527) (lf 13825761358) (lf 13355835527) (lf 13355835527)) (lf 1859747) (lf 7047028745) (lf 139104127639757)) (node (node (lf 113811198697611) (lf 12885729344) (lf 113811198697611) (lf 113811198697611)) (lf 7315267629) (lf 62128917192777) (lf 3350935)) (node (node (lf 100615985504407) (lf 16644915320) (lf 100615985504407) (lf 100615985504407)) (lf 16443154611) (lf 53332287348809) (lf 3359055)) (node (lf 8117414157133615939732) (lf 139101174472861) (lf 1585320401323032608) (lf 86871619387416))) (node (node (node (lf 110512261243017) (lf 2064547) (lf 110512261243017) (lf 110512261243017)) (lf 56628540203047) (lf 129206509478091) (lf 132506990739664)) (node (node (lf 114908697059465) (lf 117661569302606) (lf 114908697059465) (lf 114908697059465)) (lf 1360113478899417126) (lf 132505178546321) (lf 3440927)) (node (lf 101715094462613) (lf 12416639143) (lf 123709622509721) (lf 3490145)) (node (lf 720663361889681550) (lf 35738222010417) (lf 1908965) (lf 131951596797976))) (node (node (node (lf 13624369291) (lf 12483739702) (lf 13624369291) (lf 13624369291)) (lf 3825606697) (lf 14027432139) (lf 136905641074869)) (node (node (lf 1812127763) (lf 131955757547606) (lf 1812127763) (lf 1812127763)) (lf 62126769446957) (lf 1744981) (lf 3309867)) (node (lf 120407194837147) (lf 136901614297257) (lf 121510733439131) (lf 3482023)) (node (lf 53328528777233) (lf 1876169) (lf 66528037642343) (lf 15704752156)))) (node (node (node (node (lf 1543626759) (lf 136350046027806) (lf 1543626759) (lf 1543626759)) (lf 123708011454617) (lf 118211393151111) (lf 130307900137643)) (node (node (lf 25840603750407) (lf 1523813) (lf 25840603750407) (lf 25840603750407)) (lf 129204227498123) (lf 114363102478478) (lf 139104664395965)) (node (node (lf 30238650343447) (lf 1917157) (lf 30238650343447) (lf 30238650343447)) (lf 3691405331) (lf 119311441748167) (lf 3178821)) (node (lf 51131384569883) (lf 35738221977629) (lf 139103053766813) (lf 9664225296))) (node (node (node (lf 7305658333200028598407) (lf 1786019) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1482915) (lf 13490512009) (lf 132507057627309)) (node (node (lf 6420178585566483398790) (lf 131954281152576) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 11879686315) (lf 114912858316945) (lf 3547567)) (node (node (lf 118209782161559) (lf 16913465464) (lf 118209782161559) (lf 118209782161559)) (lf 12685058197) (lf 66526426882073) (lf 3539279)) (node (lf 1302559) (lf 1581243) (lf 123709890896033) (lf 100065759117336))) (node (node (node (lf 1812045835) (lf 11677491246) (lf 1812045835) (lf 1812045835)) (lf 88859811120682653817520134) (lf 120410416439435) (lf 1085497268139327664)) (node (node (lf 97316510998665) (lf 15369617486) (lf 97316510998665) (lf 97316510998665)) (lf 11879702699) (lf 8855378520966094717072) (lf 3178789)) (node (lf 119309428007061) (lf 35737953558581) (lf 136904298930389) (lf 3424615)) (node (lf 35736342749213) (lf 1441187618913386528) (lf 1612345848116297798) (lf 10940022812))) (node (node (node (lf 24740957921293) (lf 117659958689846) (lf 24740957921293) (lf 24740957921293)) (lf 7046766601) (lf 15906513101) (lf 1135041811574325428)) (node (node (lf 12013707411) (lf 1785957) (lf 12013707411) (lf 12013707411)) (lf 132503030849709) (lf 14564368595) (lf 3506479)) (node (lf 120407060603019) (lf 106115288604825) (lf 990912328639266970) (lf 3375481)) (node (lf 53330676293657) (lf 125358554317000) (lf 136905372803303) (lf 10603487262))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 105563719991326) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 123705863954585) (lf 47834057990151) (lf 128108608430249)) (node (node (lf 918828891648401546) (lf 126456051843126) (lf 918828891648401546) (lf 918828891648401546)) (lf 11879653513) (lf 1695823) (lf 1693419988130136120)) (node (node (lf 14161240211) (lf 16644784248) (lf 14161240211) (lf 14161240211)) (lf 132504104607917) (lf 16443449557) (lf 3473719)) (node (lf 120409073868947) (lf 9150449853405433594024) (lf 53332555767837) (lf 3187075))) (node (node (node (lf 4765048839) (lf 12215148598) (lf 4765048839) (lf 4765048839)) (lf 8265006124671624741008) (lf 1035945575462789254) (lf 1062978719843958954)) (node (node (lf 113809185431691) (lf 16644522104) (lf 113809185431691) (lf 113809185431691)) (lf 8633913991695816810658) (lf 62127843434573) (lf 139104060407996)) (node (node (lf 30238650327047) (lf 2064485) (lf 30238650327047) (lf 30238650327047)) (lf 1482805) (lf 972895731106496662) (lf 3342661)) (node (lf 103914386186381) (lf 103916399665309) (lf 139103322218653) (lf 15369109520))) (node (node (node (lf 110510650499207) (lf 1916963) (lf 110510650499207) (lf 110510650499207)) (lf 1876141) (lf 14564270217) (lf 62129454063665)) (node (node (lf 82209907429036952849072140) (lf 1785923) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11879686285) (lf 123709085573265) (lf 3457297)) (node (lf 118209782145159) (lf 31339772698647) (lf 66526963769369) (lf 3539287)) (node (lf 1288046537603203086) (lf 1532079) (lf 123709823778976) (lf 117657945423896))) (node (node (node (lf 5033517067) (lf 11677769774) (lf 5033517067) (lf 5033517067)) (lf 6715398561535624495238) (lf 1053962173263995018) (lf 811059)) (node (node (lf 7674566190327676371080) (lf 16913121358) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416622125) (lf 120410953392339) (lf 3326245)) (node (lf 7969822186296669536392) (lf 66524279136297) (lf 136904298930329) (lf 3309929)) (node (lf 35736342749201) (lf 581699) (lf 128108608643239) (lf 10469531676)))) (node (node (node (node (lf 1204363) (lf 14631026718) (lf 1204363) (lf 1204363)) (lf 106113677893785) (lf 118211393167559) (lf 136904835670185)) (node (node (lf 43431850270727) (lf 16912924726) (lf 43431850270727) (lf 43431850270727)) (lf 15637749897) (lf 1504246261309030414) (lf 136905574121688)) (node (node (lf 117108257235091) (lf 15705309280) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607889) (lf 9003002018649834406036) (lf 3350935)) (node (lf 8043618171440365453450) (lf 12685107371) (lf 123709890977997) (lf 85771570872336))) (node (node (node (lf 13355786375) (lf 12886237248) (lf 13355786375) (lf 13355786375)) (lf 1368227) (lf 5436416009) (lf 139104396091627)) (node (node (lf 113810124972175) (lf 117660629778496) (lf 113810124972175) (lf 113810124972175)) (lf 3020251149) (lf 62127843434513) (lf 3227907)) (node (node (lf 100615582834835) (lf 136354877866086) (lf 100615582834835) (lf 100615582834835)) (lf 12416622771) (lf 118211594469526) (lf 3162443)) (node (lf 121508719730837) (lf 139100906021021) (lf 1843297) (lf 136349106503696))) (node (node (node (lf 92919001391241) (lf 16643981347) (lf 92919001391241) (lf 92919001391241)) (lf 30239724216359) (lf 43435877294091) (lf 1657386792259289136)) (node (node (lf 114908697059469) (lf 16107044931) (lf 114908697059469) (lf 114908697059469)) (lf 15906218125) (lf 132505178579089) (lf 3522841)) (node (lf 84628054252200188107210772) (lf 1396146674501730326) (lf 119311441764505) (lf 3375457)) (node (lf 10671579287) (lf 1433759) (lf 860261) (lf 15369175064))) (node (node (node (lf 11476787339) (lf 131953073193006) (lf 11476787339) (lf 11476787339)) (lf 3288670247) (lf 6241787981) (lf 8121131061)) (node (node (lf 7674638256168252833928) (lf 15369683030) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622097) (lf 117661972979858) (lf 3326247)) (node (lf 17044376608787) (lf 66524816023577) (lf 9150562459341049888920) (lf 3375473)) (node (lf 35736342732825) (lf 11953940565911115726914) (lf 127558852591782) (lf 123155772080156)))) (node (node (node (node (lf 1105927) (lf 126454441230366) (lf 1105927) (lf 1105927)) (lf 123708011454621) (lf 118210990497927) (lf 9150666052578913616040)) (node (node (lf 25840603750411) (lf 14362820694) (lf 25840603750411) (lf 25840603750411)) (lf 129204361732267) (lf 113813078204559) (lf 1121530463204868280)) (node (node (lf 954862087250813074) (lf 15435874405) (lf 954862087250813074) (lf 954862087250813074)) (lf 8855301943827497287824) (lf 1540279456911474710) (lf 3506497)) (node (lf 51129237069845) (lf 12550758555) (lf 121510733455517) (lf 100065222246416))) (node (node (node (lf 11208417415) (lf 14362001443) (lf 11208417415) (lf 11208417415)) (lf 10773348927599370633250) (lf 14027399367) (lf 139104127639725)) (node (node (lf 113810124955783) (lf 15369502784) (lf 113810124955783) (lf 113810124955783)) (lf 4094009357) (lf 62128917192721) (lf 3449251)) (node (node (lf 118208171548823) (lf 2064618) (lf 118208171548823) (lf 118208171548823)) (lf 12685090997) (lf 66526963769431) (lf 3440975)) (node (lf 8117414157133615939724) (lf 139100905971869) (lf 1585320401054597152) (lf 10200834072))) (node (node (node (lf 900812294115631238) (lf 100067235512366) (lf 900812294115631238) (lf 900812294115631238)) (lf 56628003266567) (lf 129207314784459) (lf 132506990739632)) (node (node (lf 97317584773263) (lf 14631419982) (lf 97317584773263) (lf 97317584773263)) (lf 1360113478899417102) (lf 132506252353681) (lf 3473695)) (node (lf 119307817394327) (lf 12282290327) (lf 136903762043081) (lf 3514795)) (node (lf 1318945) (lf 35737953509409) (lf 1941733) (lf 136349643374616))) (node (node (node (lf 13624500363) (lf 105565330604086) (lf 13624500363) (lf 13624500363)) (lf 7046832169) (lf 14832738507) (lf 139104664330421)) (node (node (lf 3422773267) (lf 136353804124246) (lf 3422773267) (lf 3422773267)) (lf 35737416572945) (lf 6241853525) (lf 3359023)) (node (lf 102814874558611) (lf 106115288703129) (lf 121510733373595) (lf 3506545)) (node (lf 53330676293661) (lf 1745101) (lf 66528037642313) (lf 131951865233436)))) (node (node (node (node (lf 2617368583) (lf 16912728094) (lf 2617368583) (lf 2617368583)) (lf 123708011454609) (lf 127007486173319) (lf 129207851638955)) (node (node (lf 43432789794823) (lf 1876154) (lf 43432789794823) (lf 43432789794823)) (lf 129205167055019) (lf 114363102445710) (lf 139104127525053)) (node (node (lf 47830836387863) (lf 16107044965) (lf 47830836387863) (lf 47830836387863)) (lf 102816485367955) (lf 119311441748119) (lf 3195205)) (node (lf 51131384569877) (lf 35738221912093) (lf 139103322218709) (lf 113259361976336))) (node (node (node (lf 13745036271623) (lf 15033720928) (lf 13745036271623) (lf 13745036271623)) (lf 1417385) (lf 14564335817) (lf 139104127393965)) (node (node (lf 7600842263877932630150) (lf 136352327729216) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 12684992683) (lf 123709085573321) (lf 3178761)) (node (lf 118208171532435) (lf 16443220149) (lf 66526963769429) (lf 3359063)) (node (lf 10551681742394114621454) (lf 1581239) (lf 123709622460577) (lf 12483493912))) (node (node (node (lf 1812062219) (lf 113261375242286) (lf 1812062219) (lf 1812062219)) (lf 100617059377319) (lf 129206509461643) (lf 958563)) (node (node (lf 97317584773261) (lf 126457662455886) (lf 97317584773261) (lf 97317584773261)) (lf 11879702695) (lf 8855446076609772716176) (lf 3195173)) (node (lf 119309428072601) (lf 66524279136309) (lf 123709622493337) (lf 3457383)) (node (lf 53328528793629) (lf 1441187618644951072) (lf 1612345848116297766) (lf 95667980976156))) (node (node (node (lf 42333143965709) (lf 14631223350) (lf 42333143965709) (lf 42333143965709)) (lf 11879653543) (lf 14027432077) (lf 2039929)) (node (node (lf 14161191059) (lf 1876186) (lf 14161191059) (lf 14161191059)) (lf 97318524493969) (lf 14832804051) (lf 3522863)) (node (lf 120409073885339) (lf 136902151184553) (lf 120960977617050) (lf 3424633)) (node (lf 53330676293649) (lf 1630279) (lf 132506789404873) (lf 10940039198))))) (node (node (node (node (node (lf 1138823) (lf 10603749406) (lf 1138823) (lf 1138823)) (lf 123705863954577) (lf 56630151012359) (lf 136905372803273)) (node (node (lf 918828892453707914) (lf 15704965174) (lf 918828892453707914) (lf 918828892453707914)) (lf 15637815465) (lf 44535523106831) (lf 1693419987324829752)) (node (node (lf 14161436819) (lf 2064602) (lf 14161436819) (lf 14161436819)) (lf 132503030833297) (lf 16443482325) (lf 3506487)) (node (lf 120409073868939) (lf 9150449853405433594008) (lf 53332555702301) (lf 3219847))) (node (node (node (lf 9597689991) (lf 1523747) (lf 9597689991) (lf 9597689991)) (lf 319523) (lf 1646665) (lf 129207784521898)) (node (node (lf 87420906365063) (lf 2064570) (lf 87420906365063) (lf 87420906365063)) (lf 8633859947400709554314) (lf 53331750412361) (lf 1139544861982818492)) (node (node (lf 47830836371463) (lf 2064613) (lf 47830836371463) (lf 47830836371463)) (lf 4094074931) (lf 118761685926038) (lf 3162439)) (node (lf 103914654638229) (lf 139100906021045) (lf 139103053717661) (lf 126453501706256))) (node (node (node (lf 92919001325703) (lf 1917091) (lf 92919001325703) (lf 92919001325703)) (lf 1876149) (lf 15638012041) (lf 1657386792527921232)) (node (node (lf 82209907429036952849072136) (lf 15033172035) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 15906250925) (lf 132505178595473) (lf 3490065)) (node (lf 6715326495144419672198) (lf 30239992635415) (lf 103972048106303450790821912) (lf 3277145)) (node (lf 88521357615255) (lf 1532063) (lf 123709555343520) (lf 14630977560))) (node (node (node (lf 9597722763) (lf 15369355310) (lf 9597722763) (lf 9597722763)) (lf 8486322024707362447522) (lf 1679437) (lf 679987)) (node (node (lf 7674638247921714299016) (lf 14631485526) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62125695688749) (lf 118211795902611) (lf 3162407)) (node (lf 7969822190145161576584) (lf 66524279136281) (lf 136903761928345) (lf 3342697)) (node (lf 53328528793617) (lf 614467) (lf 127558852821190) (lf 113260167282716)))) (node (node (node (node (lf 1335435) (lf 123155906297886) (lf 1335435) (lf 1335435)) (lf 123705863938201) (lf 127007486189767) (lf 9150666052579048063144)) (node (node (lf 25840603766799) (lf 12886425664) (lf 25840603766799) (lf 25840603766799)) (lf 8560118009301034123400) (lf 1504245711217672206) (lf 136905574121656)) (node (node (lf 99516339658901) (lf 131956428636256) (lf 99516339658901) (lf 99516339658901)) (lf 7084346957107568115856) (lf 1761367) (lf 3375425)) (node (lf 8043618172539877081226) (lf 12685107355) (lf 139103322218715) (lf 86871082516496))) (node (node (node (lf 10134610055) (lf 1335363) (lf 10134610055) (lf 10134610055)) (lf 1400995) (lf 7047159881) (lf 132507057873101)) (node (node (lf 113811198713999) (lf 14631305280) (lf 113811198713999) (lf 113811198713999)) (lf 7315234859) (lf 62128917192781) (lf 3293443)) (node (node (lf 118207768879251) (lf 16913317990) (lf 118207768879251) (lf 118207768879251)) (lf 12685058227) (lf 1777753) (lf 3244363)) (node (lf 6936696433977169445004) (lf 139101174472885) (lf 1585320401323098192) (lf 16912613392))) (node (node (node (lf 110511187435657) (lf 16644333688) (lf 110511187435657) (lf 110511187435657)) (lf 56628003282983) (lf 1486229663507824650) (lf 132507057856721)) (node (node (lf 88520417992841) (lf 16643981379) (lf 88520417992841) (lf 88520417992841)) (lf 1433647) (lf 132506252353737) (lf 3244315)) (node (lf 84628054252200188107210760) (lf 1396146124410372118) (lf 123709622509769) (lf 3440993)) (node (lf 10671579279) (lf 864793395251757214) (lf 893029) (lf 126454038577176))) (node (node (node (lf 13624270987) (lf 136351119769646) (lf 13624270987) (lf 13624270987)) (lf 3825541159) (lf 7315529805) (lf 139104933028053)) (node (node (lf 1204243) (lf 126458199326806) (lf 1204243) (lf 1204243)) (lf 62126769446959) (lf 119860996235410) (lf 3162411)) (node (lf 17044376608779) (lf 136901614297269) (lf 9150593986187708924056) (lf 3441009)) (node (lf 53328528777241) (lf 1679561) (lf 127008761233574) (lf 15369207836)))) (node (node (node (node (lf 1543577607) (lf 15704768542) (lf 1543577607) (lf 1543577607)) (lf 106113677861009) (lf 127007083520135) (lf 130307900334283)) (node (node (lf 43432789794827) (lf 1786042) (lf 43432789794827) (lf 43432789794827)) (lf 102815948431499) (lf 114363102478534) (lf 139104664527069)) (node (node (lf 954862087519248530) (lf 15436914790) (lf 954862087519248530) (lf 954862087519248530)) (lf 1466419) (lf 1540279456911376406) (lf 3522881)) (node (lf 33537051025421) (lf 846779546229620890) (lf 139103053766861) (lf 12483428368))) (node (node (node (lf 13355901063) (lf 14362632278) (lf 13355901063) (lf 13355901063)) (lf 1384611) (lf 14564270279) (lf 139104396091597)) (node (node (lf 113811198697607) (lf 126456722931776) (lf 113811198697607) (lf 113811198697607)) (lf 7315365933) (lf 123709085573325) (lf 3482023)) (node (node (lf 100615582834823) (lf 136355548954736) (lf 100615582834823) (lf 100615582834823)) (lf 12416622741) (lf 53332287348761) (lf 3457359)) (node (lf 8117414155484147122316) (lf 139100905906333) (lf 123709890961617) (lf 10939990040))) (node (node (node (lf 900812294652502150) (lf 12483674158) (lf 900812294652502150) (lf 900812294652502150)) (lf 88858040197222780681601030) (lf 120410282221707) (lf 132506990543024)) (node (node (lf 114909770817679) (lf 123159127523406) (lf 114909770817679) (lf 114909770817679)) (lf 1360113478899384334) (lf 8855446076609906966728) (lf 3490079)) (node (lf 101715094462601) (lf 828762948696850582) (lf 119311441666201) (lf 3539297)) (node (lf 18144022470681) (lf 1441187618913452080) (lf 2007269) (lf 16912678936))) (node (node (node (lf 7453250302387237781643) (lf 12214362166) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3825541129) (lf 15906480331) (lf 1135043461982748852)) (node (node (lf 10134659219) (lf 16913186902) (lf 10134659219) (lf 10134659219)) (lf 62126769446953) (lf 7852499029) (lf 3440943)) (node (lf 120407060603027) (lf 136902151184565) (lf 120410684874907) (lf 3539313)) (node (lf 35736342700049) (lf 1876173) (lf 108807456308923179341512744) (lf 136349911810076)))) (node (node (node (node (lf 4764852231) (lf 11677319203) (lf 4764852231) (lf 4764852231)) (lf 7084274890716363292816) (lf 127008023044231) (lf 129758144512202)) (node (node (lf 43433863536647) (lf 15436562534) (lf 43433863536647) (lf 43433863536647)) (lf 129204361715851) (lf 113813011087502) (lf 139104597410012)) (node (node (lf 47832447000599) (lf 16108003440) (lf 47832447000599) (lf 47832447000599)) (lf 102816619585683) (lf 119311441649815) (lf 3227973)) (node (lf 103914654638235) (lf 1423171020843745308) (lf 123709890928797) (lf 117657408552976))) (node (node (node (lf 9740205152083657170950) (lf 1876131) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1482921) (lf 15638077641) (lf 8855504637150434525356)) (node (node (lf 7600842271574581174410) (lf 16913006656) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 11611234445) (lf 132505178595529) (lf 3211529)) (node (lf 118209782145171) (lf 16443154581) (lf 53332287332377) (lf 3424599)) (node (lf 1288047087694594070) (lf 1581231) (lf 123709823844560) (lf 105563317338136))) (node (node (node (lf 2885804043) (lf 117659421818926) (lf 2885804043) (lf 2885804043)) (lf 96218610196615) (lf 129207314768011) (lf 958547)) (node (node (lf 114910844559501) (lf 15705161806) (lf 114910844559501) (lf 114910844559501)) (lf 11745452175) (lf 1728595) (lf 3227941)) (node (lf 6789122479188201341064) (lf 35737953558569) (lf 136903762026649) (lf 3506535)) (node (lf 18144022437905) (lf 12953559201) (lf 1612345848116068390) (lf 100066027552796))) (node (node (node (lf 86321394720907) (lf 123157516910646) (lf 86321394720907) (lf 86321394720907)) (lf 12416524455) (lf 15906611405) (lf 66527500640313)) (node (node (lf 10403111059) (lf 15436824678) (lf 10403111059) (lf 10403111059)) (lf 132503030849705) (lf 16443416787) (lf 3424565)) (node (lf 120407194820755) (lf 136902151184537) (lf 120960977551514) (lf 3449251)) (node (lf 88521357631633) (lf 47834058006599) (lf 132506789404841) (lf 95668115193886))))) (node (node (node (node (node (lf 1204359) (lf 113260301500446) (lf 1204359) (lf 1204359)) (lf 123708011454623) (lf 98531217785703672605851654) (lf 136905372803241)) (node (node (lf 1171471) (lf 131953610063926) (lf 1171471) (lf 1171471)) (lf 12416524425) (lf 1504246261309063238) (lf 136905641238745)) (node (node (lf 7748434236364146507923) (lf 15369764960) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607913) (lf 14832803989) (lf 3522871)) (node (lf 6862900449933387776138) (lf 9150449853405433495704) (lf 1567303803253391388) (lf 3383707))) (node (node (node (lf 10134560903) (lf 1523875) (lf 10134560903) (lf 10134560903)) (lf 352291) (lf 4899528713) (lf 1941613)) (node (node (lf 96216999387271) (lf 12885450816) (lf 96216999387271) (lf 96216999387271)) (lf 1417261) (lf 62128917192783) (lf 3162371)) (node (node (lf 47832447049751) (lf 15705358438) (lf 47832447049751) (lf 47832447049751)) (lf 4094107701) (lf 972895731106496662) (lf 3211591)) (node (lf 103914654638221) (lf 103916399599773) (lf 139103053652125) (lf 15704653840))) (node (node (node (lf 110511187370119) (lf 16107044899) (lf 110511187370119) (lf 110511187370119)) (lf 1026919682631073954) (lf 8560262142083443769480) (lf 1657386792527921200)) (node (node (lf 79724190736521) (lf 15435874371) (lf 79724190736521) (lf 79724190736521)) (lf 12684992653) (lf 132506252353741) (lf 3522833)) (node (lf 7896026205551422750854) (lf 1396146674501828646) (lf 123709622509781) (lf 3244381)) (node (lf 10805829787) (lf 1499311) (lf 126459139874978) (lf 123155503644696))) (node (node (node (lf 10403029131) (lf 126455514972206) (lf 10403029131) (lf 10403029131)) (lf 8486322024707295297670) (lf 6241755211) (lf 2007157)) (node (node (lf 7674638256168252850316) (lf 123159664394326) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416622121) (lf 120410819158163) (lf 3211559)) (node (lf 7969822190145161560200) (lf 66524816023605) (lf 9150593986187843240136) (lf 3244397)) (node (lf 53330676293663) (lf 680003) (lf 127558852821158) (lf 117658213859356)))) (node (node (node (node (lf 1335443) (lf 10604027934) (lf 1335443) (lf 1335443)) (lf 106113677893777) (lf 113812943986823) (lf 8855486620552901755048)) (node (node (lf 43432789811215) (lf 1523779) (lf 43432789811215) (lf 43432789811215)) (lf 1400875) (lf 114912858300615) (lf 136905573990584)) (node (node (lf 117108525703317) (lf 136354475212896) (lf 117108525703317) (lf 117108525703317)) (lf 8855301943827497320616) (lf 47834326425623) (lf 3440961)) (node (lf 1286173) (lf 103916399583387) (lf 123709890977949) (lf 10939924496))) (node (node (node (lf 11208351879) (lf 13825064995) (lf 11208351879) (lf 11208351879)) (lf 1466531) (lf 5973286921) (lf 132507057873069)) (node (node (lf 113810124955787) (lf 123158187999296) (lf 113810124955787) (lf 113810124955787)) (lf 4094042157) (lf 53331750395921) (lf 3326211)) (node (node (lf 87421443301511) (lf 16108044400) (lf 87421443301511) (lf 87421443301511)) (lf 12148170901) (lf 53332287348821) (lf 3342667)) (node (lf 8117288054694580748428) (lf 139101174472877) (lf 1585320401323098144) (lf 85772107743256))) (node (node (node (lf 110512261177481) (lf 2064419) (lf 110512261177481) (lf 110512261177481)) (lf 30239724199943) (lf 120410416455883) (lf 132507057856689)) (node (node (lf 97316511015049) (lf 2064451) (lf 97316511015049) (lf 97316511015049)) (lf 25841409253391) (lf 123709085524113) (lf 3359007)) (node (lf 84122774184073) (lf 101717107957927) (lf 136904298930391) (lf 3473761)) (node (lf 10671546511) (lf 1581121) (lf 1876195) (lf 15704719384))) (node (node (node (lf 11476885643) (lf 16912859182) (lf 11476885643) (lf 11476885643)) (lf 2751782921) (lf 7315628109) (lf 139104933028021)) (node (node (lf 1812111379) (lf 15705227350) (lf 1812111379) (lf 1812111379)) (lf 62125695688721) (lf 119861130453138) (lf 3244331)) (node (lf 1270030489893355530) (lf 101717107875993) (lf 121510733439179) (lf 3457393)) (node (lf 35736342732817) (lf 1745097) (lf 1908841) (lf 126454307012636)))) (node (node (node (node (lf 2617319431) (lf 131951999451166) (lf 2617319431) (lf 2617319431)) (lf 123705863905425) (lf 127008023109831) (lf 130307900334251)) (node (node (lf 43433863536651) (lf 15033909344) (lf 43433863536651) (lf 43433863536651)) (lf 129205167038635) (lf 936862535504150670) (lf 139104664527037)) (node (node (lf 1237015) (lf 1917029) (lf 1237015) (lf 1237015)) (lf 3691421747) (lf 1540278906820018198) (lf 3547567)) (node (lf 51129237069837) (lf 1548349) (lf 121510733389981) (lf 105562780467216))) (node (node (node (lf 13356032135) (lf 1785891) (lf 13356032135) (lf 13356032135)) (lf 1417379) (lf 15638012103) (lf 139104396091565)) (node (node (lf 113811198828687) (lf 15705047104) (lf 113811198828687) (lf 113811198828687)) (lf 7315234829) (lf 132505178595533) (lf 3514795)) (node (node (lf 118207768879239) (lf 16913399920) (lf 118207768879239) (lf 118207768879239)) (lf 16443187381) (lf 66526426882121) (lf 3490127)) (node (lf 8117414157133615890572) (lf 7084401006900703232156) (lf 123709890961569) (lf 95667712540696))) (node (node (node (lf 1138699) (lf 105564793733166) (lf 1138699) (lf 1138699)) (lf 88859811084653856798556166) (lf 129207314800843) (lf 132506722107568)) (node (node (lf 114910844559503) (lf 13825253454) (lf 114910844559503) (lf 114910844559503)) (lf 1360112928808026126) (lf 8265082710607389065360) (lf 3522847)) (node (lf 119307280490633) (lf 1515577) (lf 136903762043033) (lf 3359079)) (node (lf 18144022470673) (lf 1441187618913452064) (lf 1892455) (lf 86871887822876))) (node (node (node (lf 15944059559947) (lf 113261912113206) (lf 15944059559947) (lf 15944059559947)) (lf 7046897705) (lf 14832771277) (lf 1117027413064843444)) (node (node (lf 10403094675) (lf 15034171488) (lf 10403094675) (lf 10403094675)) (lf 62126769446929) (lf 6241820693) (lf 3457327)) (node (lf 102814874558603) (lf 136901614280857) (lf 120960977617098) (lf 3252619)) (node (lf 53328528744465) (lf 1876181) (lf 108807751456828358694338600) (lf 16912711708)))) (node (node (node (node (lf 2617434119) (lf 11678277678) (lf 2617434119) (lf 2617434119)) (lf 8265006124671624773784) (lf 963883583378350214) (lf 129758144512170)) (node (node (lf 43433863667727) (lf 1917114) (lf 43433863667727) (lf 43433863667727)) (lf 129205167022219) (lf 1712209) (lf 139104597409980)) (node (node (lf 30238650327059) (lf 16643981413) (lf 30238650327059) (lf 30238650327059)) (lf 819754100241744018) (lf 118211661586583) (lf 3260741)) (node (lf 86322065875085) (lf 106115557187741) (lf 139103322218701) (lf 14630912016))) (node (node (node (lf 84122371432583) (lf 15435874339) (lf 84122371432583) (lf 84122371432583)) (lf 1876137) (lf 14027399305) (lf 9298240007367613317292)) (node (node (lf 7600842271574581174406) (lf 13825065027) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 15906218155) (lf 114912858284177) (lf 3293449)) (node (lf 118208171532423) (lf 9002857885867424759956) (lf 66526963769417) (lf 3473751)) (node (lf 1288047087694594062) (lf 1581215) (lf 1013430876934635680) (lf 10201096216))) (node (node (node (lf 5033287691) (lf 14631157806) (lf 5033287691) (lf 5033287691)) (lf 127005338443943) (lf 981897982156300426) (lf 958515)) (node (node (lf 114910844690577) (lf 131955220676686) (lf 114910844690577) (lf 114910844690577)) (lf 792729753094504590) (lf 5839167571) (lf 3260709)) (node (lf 7969714099905612644488) (lf 35737953558553) (lf 136904298930377) (lf 3539303)) (node (lf 35736342749209) (lf 12953460897) (lf 1612345298024710182) (lf 12483526684))) (node (node (node (lf 95118293082253) (lf 12214640694) (lf 95118293082253) (lf 95118293082253)) (lf 15637749927) (lf 14832738445) (lf 1693419988130267224)) (node (node (lf 12013723795) (lf 1917146) (lf 12013723795) (lf 12013723795)) (lf 132503030849681) (lf 14295916693) (lf 3359031)) (node (lf 120407194820747) (lf 136901614182553) (lf 120410617757850) (lf 3506553)) (node (lf 123705863954589) (lf 56630151028807) (lf 136904835915977) (lf 100066161770526))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24ee3d082ef10c1 0x215a49ec5cd0c51 0x1e5a49fc2ef05ee 0x250649f879105da) (w 0xfe24a1c4a7090d 0x10cc24c49458876 0x2341694947893a 0x1d5e3c387569293)) (q (w 0x1c34367c7870d9d 0x1bd24a6c1bd1297 0x25463ac894f8efa 0x254e48485f1121d) (w 0x2e24aac7870e19 0x12e424c495780d6 0x1c5635c871492b3 0x1adc389495b87b6))) (q (q (w 0x1dea4aec6d507b6 0x2586387895f8efa 0x25961ed89638d02 0x1db63bd877d0ed9) (w 0xfe24b3c43b0ad9 0x1e1c37949698aaa 0x1dec3be874c92d7 0x25be34185b312db)) (q (w 0x19fa4b8c1e70b65 0x1b3c3a549738be2 0x1de24bbc1c112eb 0x1dec34149798f0e) (w 0x1e1c3a5477b8d66 0x205c259878c92f7 0x25fe35a875a92fb 0x1bfa379c9550de5)))) (q (q (q (w 0x115c2bb497992f2 0x260e13f86129303 0x25124c2c02d0935 0x262624d898788e2) (w 0xfe24c5c7870ed5 0x1b5a4c6c4b9097e 0x1ddc3b346d78d72 0x264631486dd131f)) (q (w 0xfac314898f0e39 0x1b163a986c48c53 0x1daa4c7c25105a1 0xbb41ed499392d6) (w 0x1bdc3b886d2932b 0x26661fd849c932f 0x12724cdc1370a51 0x78c3d049899312))) (q (q (w 0x19f4325499d83ce 0x1d2c3b583db0b66 0x105c47e467d8e1a 0x130c24d499f91ca) (w 0x268e1b083469343 0x2696219843b0a51 0x7024d3c997037d 0x22f24d4c1e10232)) (q (w 0x26ae45688af0b1a 0x261a4d6c62b0ca1 0x17042e189af89f2 0x1a424d8c57d0af6) (w 0x18ac30e49b38aae 0xf644a581c0936b 0x22f41cf88a4936f 0xec41d5888c873f))))) (q (q (q (q (w 0xef43fe439f873e 0x20d400849b9877e 0xdbe1b7815c9377 0x1c4c4dec7530ea1) (w 0x1cd63b88734937f 0x1cda4e0c4cd0b89 0x270e37c87378ea6 0x16c24e2c6b30e01)) (q (w 0x5e400849c792ea 0x209c44a89c982ea 0x20e641c80109397 0x272c0bd817302ee) (w 0x273642880109397 0x42415c82b0021 0x209c008483b9076 0xfac3588722904f))) (q (q (w 0x12ec1fc49cf8dc6 0x17142cf859b13a3 0x105c24a49d38b82 0x27462c589d093ab) (w 0xfe42cf84b50b85 0x275e4e985610ab6 0x27662cf859b07f1 0x276e2ca844f0af9)) (q (w 0xf624b4c54b12d1 0x275c46949dd937e 0x1ad437b49df91f6 0x278638882d50def) (w 0xfe24f1c3570695 0x22cc45489e5896a 0xfe441e801093cf 0x27a63c386fe907b)))) (q (q (q (w 0x1c324f5c9610d05 0x27be1a589ed93d2 0xd2c4f8c6b70e09 0x175434e49f38daa) (w 0x1df439e49f58ba6 0x14544fbc6d10e7b 0x27ee3c3873a93f3 0x271436849fd8ef2)) (q (w 0x192c35c877493ff 0x1b544f8834c9403 0x280e07e814693e3 0x1bea411c8230021) (w 0x281616a86b98d72 0x23ca503c73d0e65 0x2826455887906c2 0x2222505c59507f1))) (q (q (w 0x283643e88790a66 0x1b52507c9fb0e95 0x155c34746b78d6e 0x1cee4aa873a8dab) (w 0x21f44578361121d 0x23ac41a824692ab 0x284638c83ea906b 0x284e2e985d50d3d)) (q (w 0x21464928851048d 0x1ac611986b10dc5 0x1d2a371c1010af5 0x13a4292492592d6) (w 0x26464c88232942b 0x1cc250bc9e107b1 0x28663a587878f0e 0x24da0ddc9ff0375)))))) (q (q (q (q (q (w 0x177250dc92d0bf2 0x1cd43694a1d8eb2 0x1ace3598a1c943f 0x1c0250ec6350ca9) (w 0x6ac08a4701929e 0x2e20d5c3390a0e 0x253e24d849500da 0x1cca510c9f90381)) (q (w 0x11642bb4a238efa 0x98613085ea944b 0x702513c5f10bb9 0x207c0084a2992ba) (w 0x20c64188010903f 0x702515c32f0229 0x195a516c2d5132e 0x1842517c27b04fe))) (q (q (w 0x28c632a8653087a 0x28ce2e885d50d19 0x28d621d84410cad 0x172251bc6b50edd) (w 0x21b251cc0710c42 0x188251dc85d0a66 0x18fa51ec2bb0592 0x136a51fc5d308f2)) (q (w 0x126a520c3ef07e6 0x8f41c24a438836 0xbac1ed4385870e 0x29164c98646870f) (w 0x291e11d82410705 0x15ec2bf847308c1 0x292e140830c9493 0x148a526c4190071)))) (q (q (q (w 0x106424e4a4f92d2 0x294e144844694a3 0x1a9a52ac70105ad 0xc36c8a578f06) (w 0x19a43414a598466 0x296e2a186828cd3 0x297616986f307b1 0x1a9e35486a70005)) (q (w 0x1aa61a589790d09 0x1f4a4bcc39707ad 0x99252fc35f06c2 0xd8442b42658456) (w 0x15ea531c85314c3 0xfec2914a658302 0x272405a82a094cf 0xfe24e4c06b02f6))) (q (q (w 0xd943414a69897a 0x296e1b28a5a94d7 0x171a536c2510bbd 0x1c0a2e3c2310b9e) (w 0x1c43124a6f8d6a 0x115c24e4a7180de 0x195421e84d694e7 0x1b43124a758ca6)) (q (w 0x18ac30f4a7780d6 0x1cc64c5873094f3 0x293235ac6b50e21 0x1dba4c5c27b0506) (w 0x1dbe1ed86b58d6a 0x25a40b24a4d8c92 0x29f61cb86a094f7 0x18ac34e4a7f8cce))))) (q (q (q (q (w 0x2a0e1b088029503 0x15dc505c5911415 0x291652282d2950b 0x2a1e0c184e90afd) (w 0xd22544c5030ced 0x2a361eb8a8b93da 0xd9408c81bb0691 0x25a409685228377)) (q (w 0x2a460c1857a951f 0x2a4e351833b0d39 0x1a723adca6f0eb5 0x13f42754a6f8c4e) (w 0x2a5e25e849a952b 0x1a8a2f4c25f0bd1 0x2a6e1cb8a998c4e 0xb4a54ec5fb0ca1))) (q (q (w 0x14143514a9f9326 0x1cae3c1872a9543 0x16f24e8c58913a1 0x2dc40f4aa38982) (w 0x115c2bf40b78166 0x21ac17587a8954b 0x2aa616682ed154f 0x1daa553c941154d)) (q (w 0xd9445d4aab93f6 0x2abe206849a955b 0x1272558c77d0eb1 0x12ec4f34ab3882e) (w 0x162c2be49e79152 0x2ade0348498956b 0x15da55cc58b07f1 0xdc2954abb8b16)))) (q (q (q (w 0x14041fc4abd8066 0x2b062058494957f 0x1492561c0fd0a49 0x11cc2bd4ac5886a) (w 0x26be4d78528958f 0x194432a82850c21 0x2b2e28183f89593 0x2b362a3854d07f1)) (q (w 0x14aa567c2c1076d 0x7fc2e14ad18832 0x2b562ba852495a7 0x14a4238843307f1) (w 0x14042bd4ad78b7a 0x157c1fc4ad987f2 0x2b7621a83f895b7 0x1a2c34883370cf1))) (q (q (w 0x2b862c48ab895bf 0xc42571c5390d05 0x1702188c3130476 0x27a43b54313838e) (w 0x17743ad834a95cb 0x2b9e27d84ec8eb7 0x1a2c34782890c1d 0x2bae22e857e95d3)) (q (w 0x19224f2c4bb13c9 0x280437d4a9f953e 0x1ed63da80108df7 0xfac0018a570e31) (w 0x149427d85c08e33 0x8d611a80109403 0xfe252bc4cd07f1 0x11dc2e04aed887a))))))) (q (q (q (q (q (q (w 0x273c1194aef8b8a 0x170c21d85c0939f 0x2bce281869c95e3 0x13e11f804f07f1) (w 0x16ca57ac9dd0b5d 0x1d4c3b94af78966 0x1654229857c95f3 0x2bf64b4899a95f7)) (q (w 0x2bae4348aeb10bd 0x16ba57fc4570929 0x16343504b018a6a 0x182c2a9868a9607) (w 0x1a2c144868e960b 0x2b16562852a960f 0x1e4a584c9ed07b5 0x27dc2894b0b811a))) (q (q (w 0xadc4e74b0d837a 0x273e563857e856f 0x170a563c11b0379 0x17aa587c21b0992) (w 0x1182588c43d0866 0x2c4e2bd857700e2 0x2c561a489ff0381 0x13624f5c9eb07ad)) (q (w 0xfbc2de85c10422 0xc1c3294b1787e6 0xac21c80549633 0x2c6e2fc865680ab) (w 0x2c7628a8a0f0b65 0x2c7e2b0855b07f1 0x1a1417085ef0cad 0x2b6a590c36b07b6)))) (q (q (q (w 0x131c52b4adb8ab2 0x2c8e4ba85b294af 0x23c2548b25837e 0x46c29a89f8964f) (w 0x138c22f49f9958e 0x75c3d74b2987f2 0x105c2954b2b8f12 0x2ade0388ab6965b)) (q (w 0x1d42597c6310c39 0x2864243475195f2 0x27fc1a44af98b66 0x144c4fb81c09663) (w 0x2cd659181bc9667 0x16ca59bc4a70c89 0x76c3ed4b39894a 0x2cf61d587da9677))) (q (q (w 0xfaa59fc0e50f21 0x4e43db47238e46 0x1bfe4bd86fe9683 0x2c724bdc64d0d15) (w 0x1d025a1c11d03f2 0x1db432247418ea6 0x219c43585f112e6 0x1c1e38b87068ea7)) (q (w 0x2d1629080350a49 0x12525a3c49f0929 0x1d4a5a4c4990062 0x16b23a9c86b094e) (w 0x170a5a5c6450ea2 0x10842904b4d83a6 0x2ac3fe4b4f968a 0x2d242114b518f22))))) (q (q (q (q (w 0x129c3244b53892a 0x2d5e2a785bc96ab 0x6f25acc1e70ff9 0x11e42de4b5b824e) (w 0x6043fe4b5d88fa 0x17c42ec4b5f90aa 0x1d3439e85128bb3 0x179c13e869096c3)) (q (w 0x1c741f54b638c02 0x179c01b841e8e3b 0x260c2f64b658bca 0x17e434549838bca) (w 0xd9410c87b696cf 0x215a5b4c85314c6 0x7ec0f28b6b9372 0x2dbe2288b5296db))) (q (q (w 0x2aea5b8c3c510a9 0x1c841f54abb88a6 0x18a615886288e43 0x199c2d6896d0cfd) (w 0x2dce351869f0b02 0x2d460f381fb16a1 0x150c292812d0f6d 0x28642d84b758a5a)) (q (w 0x2de60478b778912 0x15fa5bdc3d910ad 0x49c1a44b7d830a 0x7840fc8b6a96ff) (w 0x1874039845e9703 0x17644354b838c3e 0xdac5a045d990ce 0x1d625a0c85714c6)))) (q (q (q (w 0x49c42947599446 0x2e162c489809447 0x14825c3c4011285 0x17e43284b89882e) (w 0x2e364fe85109717 0xf6a5c7c08f037d 0x23c3c84b9186be 0x28ae07c8a2a9727)) (q (w 0x98a190c22f0641 0x8ac13342638456 0x19de2ea867684cf 0x172233cc5d50cf1) (w 0x8bc18f45c98462 0xa8611682a0863f 0xa92151c22d0545 0x175433a42a5845a))) (q (q (w 0x18f62e9863c8ceb 0x183a306c5d10c19 0x1744309460f8ba2 0x18fe2e9863e8c27) (w 0x2a9a308c5d10c21 0x2bc05b4aa7879e 0x2a262ea8a88816f 0x10222fac5cb0be9)) (q (w 0xf94226440987c6 0xa461138290889b 0x9522fbc5cb0bed 0x89412c4255844a) (w 0x95e112825684b3 0x2722203c3e3080d 0x167458b49c9845a 0x28e61188a38962f)))))) (q (q (q (q (q (w 0xa5a1c5351685 0x1abc00146ad8d5a 0xe35580028d5f 0x8ca355c6d90465) (w 0x1b7411946d98db6 0x1b7636f82328db7 0xca2119c6e10465 0x1c6c1f543298dfa)) (q (w 0xfae38f83ea8dbf 0xca2364c77d0d91 0x1dc436143298efa 0x1b1e38b86c68d87) (w 0x1c92365c7170d95 0x1e0c37246e18f06 0x1bb63c186ec8dcb 0x1b7a36cc7850db1))) (q (q (w 0x1ddc00146df8f0a 0x1b6e3bb86da8007 0x1b7237ec7770e39 0x1da41f546dd8ed2) (w 0x1afe3a486be87d7 0x1c82356c7490d59 0x1c2c36047178e92 0x1bae38586ea8d83)) (q (w 0x42357c70b0d5d 0x8e4008422b8456 0x8c611880108473 0x42116c22d0021) (w 0x8dc008422f845e 0x1c2e4168010846f 0x4238dc7fb0021 0x2124008471d9082)))) (q (q (q (w 0x1c863ec80108e3f 0x42392c84d0021 0x1e3c0084749908a 0x2600482468023) (w 0x91a006c00d048d 0x173c2e4400f801e 0x17260378a38848f 0x27e23b4c1e5164d)) (q (w 0x2e344b9477183c2 0x1df623e86548eef 0x19223c1c71507b1 0x27f428947858d6a) (w 0x287c0df478f8d06 0x1ff23fdc48d0fb3 0x1b4231482d837e 0x18f2420c49b092a))) (q (q (w 0x1922422c6a10592 0x212624f84c31282 0x70409281210d5d 0x134c5c98488909b) (w 0x28dc32449f9893e 0x132410885c293fb 0x1e141ec4a398b42 0xf6c4b08684964f)) (q (w 0x194417085ef12c3 0x2440f4b8d8caa 0x17aa5c9c00d001e 0xe843514b958492) (w 0x26e41dd8a22972f 0x1f6c0b887fc9447 0x15ea5ccc1eb03be 0x144c5cdc16909ba))))) (q (q (q (q (w 0x2e7e08d8b0c973b 0x1e3a5d0c3fb090d 0xdec5c9478f823a 0x217a5d1c86506ea) (w 0x2e9643283f90b12 0x1b400284230935 0x2152231cb5308c6 0x13f43504ba78782)) (q (w 0x2eae0de87fc9753 0x14825d6c3ab0d41 0xafc31f4ba19742 0x2ec630e8625175f) (w 0x144a5d9c1170a51 0x189c3224bb5823a 0x1e3e1b2878e976f 0x21ba3b1c7170ec5))) (q (q (w 0x18ac5c14bb99502 0xf5c53f86829777 0x27ec38a8779177b 0x2ee443447798e86) (w 0x1b643b085f49773 0x1d86036881e8beb 0x15f25dfc4570af9 0x2f0e3fe8bc18302)) (q (w 0x21225e2c98110d1 0x189c1ec8711146e 0x21bc581869d072e 0x250426c8bc509fa) (w 0x1edc10c821710ae 0x2e9443283f90a72 0x207a424c1d310d6 0x2f1e2928b4501fa)))) (q (q (q (w 0x138c2bb857b00e2 0x2e9443283f91793 0x1b4432e877a9797 0x21ba5e6cac7173e) (w 0x15ec26e85130ef2 0x46c1b58bcd02d2 0x85c3fe88570f6e 0x74c26c82050436)) (q (w 0x16f45e5885d1092 0x12725e7cba50b82 0x5a41fd81bf010e 0x1b3c4fd857d0a22) (w 0xf6431e870d08ae 0x2c0c34e83970592 0x215c4a087fd10de 0x130c0e982190406))) (q (q (w 0x2f464358bc509ba 0x5a42be845710d1 0x144c3a186d7158e 0xfec5394bd38236) (w 0x1de416485110c7a 0xdac4378b030d3a 0x1ff410380b710ae 0x139c5e887b717a6)) (q (w 0x2f3c5e284dd09fa 0x74c5e5885d1092 0x21941fc85c10b7a 0x2d2440f4207974a) (w 0x21b2424c575156e 0x27e2103c85f040e 0x23c0df86d30e6a 0x2a8c42d81c70ffa)))))))) (q (q (q (q (q (q (q (w 0x134c3c885c103a6 0x11240b48ba50b7a 0x27e65d285770af6 0x2ee25e5c3c110a5) (w 0x21941fc89f909fa 0x81e42f8207174a 0x21bc58183a110a9 0x2e645e68b5e93f3)) (q (w 0x215a5afc16906d6 0x14b42bd8b5f13f2 0x257c3868b2093f3 0x1eda590c6d10d9e) (w 0x156c281885d13f2 0x217c103854709f2 0x21b45d2886507f2 0x2a3c09b881e840f))) (q (q (w 0x18cc1998b9293f3 0x2c1c347869d0d42 0x1a72547c8650cda 0x2d7e3368845908a) (w 0x81c2ac8a8f10dd 0x21a443283f9174a 0x2e66336869c840f 0x2ec25d2c4490aed)) (q (w 0xe3c1504bb188ae 0x2f3e2fc8b649773 0x2f461ed86b50c95 0x1a8a5e9c4e30a49) (w 0xcec33b4bd58676 0x2f6634e86a317af 0x2e4a5edc4730c39 0x742044b9390ca)))) (q (q (q (w 0x2f7604d8718803b 0xfe25efc1330a49 0x1a8c5f0c5a50b4e 0x79c3ed88570762) (w 0x2bca5f1c86503b6 0x2f965ec8af38a02 0x13b25f3c1f907ad 0x2fa629485210202)) (q (w 0x17ec2f24beb8822 0xfbc5f54bed8822 0x2fbe09c826297d7 0x2fc621b84330ca1) (w 0x2fce32a843d0ca5 0x121a5fac33d02c5 0xf6a00ec489003a 0x10744cd4bf785c2))) (q (q (w 0x2fe618586569337 0x100c28a80190919 0x215c5a083da8033 0x18d458944038a56) (w 0x7cc5b54bfb8c56 0x11d42304b6b83b6 0x105620a881e97fb 0x161a5ffc62b17b1)) (q (w 0x2f1a2c3c6fd0e8e 0x15ec22e845312d2 0x18723a3c8650aee 0x2f22600c62d08a6) (w 0x18ac5408bd90a06 0x121c02f844c9807 0x11bc314405f8916 0x17c4314c6450c96))))) (q (q (q (q (w 0x11745dc857a980b 0x187430f84fd0576 0x18ac5408bd90d46 0x21644318c0510d6) (w 0x171c437858110da 0xfec2944bb98bae 0x30265b587da980f 0x282a3b2c6b10ec9)) (q (w 0x302e54089ad0bf6 0xf5c606c9bf0b5d 0x17ac13d8bee981f 0x17ec5f98afd0a52) (w 0x300c50585950822 0xa825f7c62b10ca 0x1a8c1c78c118576 0x27e42914c138af6))) (q (q (w 0x304c5058bf113f3 0x15bc5ec4c1390ca 0x114c22e8c1309c6 0x2fbc2e3861d0c3e) (w 0x10445054bef8c56 0x1d1e43285210e8e 0x10444a18a0b1749 0x144a5d2c52107f6)) (q (w 0x1c1c4fd83490cca 0x127c2d987550e96 0x1ff409381e7171a 0xf1442b8a6310a6) (w 0x21bc31583b90782 0x1aba609c86910aa 0x1b5c39181bf012a 0x2be43aa812107fa)))) (q (q (q (w 0x76c00985b3166a 0x1ff440f85830b0a 0x5ec0c081830fb6 0x15ec224845d02d2) (w 0x216443185810aee 0x6145754c15903a 0x2e544d14aeb90aa 0x1a0c342865f0bde)) (q (w 0x2e9c531c85314c6 0x1d5438383b910ae 0x30542d6874d12be 0x304c43584a710aa) (w 0x60c20a4b9590d2 0x11242bb857f1416 0x2bac5ca83fb1286 0x30542d6874b0f0e))) (q (q (w 0x129c42a886f10ca 0x10564348c1310d6 0x26f41e289710ff9 0x15f23bfc77f172b) (w 0x305e0c28ba788ba 0xf04531ca6310ad 0x306642a83b910da 0x25c422485811785)) (q (w 0x1cd43a689430b5a 0xfec288873f0e7a 0x1dfc5ca87051832 0x21ac253841509ba) (w 0x21b442e8a3b1826 0x105642a83b910ae 0x257c288865d12e5 0x19763a5874d13f6)))))) (q (q (q (q (q (w 0x1cfc32d897f0bb1 0x305426e85110eee 0x21ac253865d0b5a 0x105443384011826) (w 0x215451d885d10da 0x19cc5ec441590d2 0x17f41828a0b1726 0x302c4d686550bf6)) (q (w 0x12a443587910c56 0x1976432849f094e 0x1dde2f684370bcd 0x16ba3bfc38d0d45) (w 0x1cc1524b6196c2 0x127c3284b95857e 0x302e04a87189787 0x14aa20ac41510bd))) (q (q (w 0x2be459a83fb022e 0x11243ed87fd03b6 0x15dc0b4817b0302 0x257c5314c158af6) (w 0x25c43aa874d0e0e 0x21541e083c50ffa 0x1074531c3b910ae 0x30242d94c1990aa)) (q (w 0x1dcc35089bd0756 0x189c3a986450cce 0x219c2f884a717b2 0x207c60c886d10d6) (w 0x21b460a84e909c6 0x305c601886b094e 0x1054437886910aa 0x1dac5dc85b08ea7)))) (q (q (q (w 0x121c39a87870e9e 0x76c09b852307f6 0x219c3ed87fd103e 0x5ec0c081830892) (w 0x129c2bd85770e8e 0x21bc60b8c0310d6 0x2ee620e85288e8f 0x14a2601c32d063d)) (q (w 0x219431883f90826 0x305c40f852d10de 0x4dc5ec886910aa 0x1d1c27484e3103e) (w 0x14fc29d85430f6e 0x21a460b87530a5a 0x1054436886f10aa 0x1d4e5f885208e8f))) (q (q (w 0x2e32604c9c70379 0x148c42b8b4116d6 0x26b43c884410616 0x2fc45f9849f0952) (w 0xee42014c158c56 0x10ec22089ac8807 0x306e32f83489833 0x1d5438a8b6b0805)) (q (w 0xb845f88c150b5a 0x21bc434862b17e6 0x171c32e8a628807 0x1604201856f0c3a) (w 0x16643ed886d10aa 0x1d1c505862b17e2 0x1054434886f10ca 0x30645f787b70a86))))) (q (q (q (q (w 0x282c434841510da 0x100e432874710de 0x1b941d08a6104a9 0x9c420286ab16e6) (w 0x17642ed82b10c4e 0x19ac32586450d0a 0x219c4b985f10cb6 0x21bc40e886314c6)) (q (w 0x25ca12ac86b094e 0x10442ec88670cb6 0x28dc4af825507f6 0x1d2c3a7874d0eae) (w 0x21ac25382558b5a 0x101643289f88563 0x10142098b75103d 0xac429685430f6e))) (q (q (w 0x160412a42b195d6 0xd2212ac86b094e 0x1d541ca8707062a 0x7cc31085b10d36) (w 0x2d0442b829f10a6 0xee440f81170272 0x16044328afd0a52 0x17661dc8856880b)) (q (w 0x2edc311465d83e6 0x219c2e3829f0be2 0x10142098411103e 0x19742d8874f146e) (w 0x95429685430f6e 0xac4274856f0ae2 0x1f6c201886b094e 0x21a450585950b32)))) (q (q (q (w 0x21542c0886510de 0x95643684150e8e 0xac63158c190ea5 0x100e09b812d103d) (w 0x13aa12ac25510bd 0x2aec202c57d0206 0x10561f9858b08a6 0x18fa32eca570b85)) (q (w 0x1d1e312861d052e 0x1d4e32e85470b81 0x16f426684c7040d 0xfbc2198be893f3) (w 0x298e224857c94c3 0x81c23c83f317b1 0x217a55dcaf10b86 0x21bc55d8aeb8b1a))) (q (q (w 0x21a255dc25510c2 0xfcc4378bd90c62 0x2dce31a8bd89683 0x9544308b41040d) (w 0xf6c1e08b689683 0x250432487750e2a 0x954430886d10ae 0x21541dc8b6983a6)) (q (w 0x21ac24f84cf16eb 0x189c55d89f90b7a 0x954430886f17b2 0x15f25dbcb4107de) (w 0x2c081846188c2 0x2c0a5f7cb1309d6 0x2e745e64c15872e 0x12ac5b44c1d8236))))))) (q (q (q (q (q (q (w 0x30743fe82050f22 0x74c42b836b0ef2 0xfbc4378bd90c4e 0x2d042b087b710aa) (w 0x2edc296825510c2 0x21541dc886d1576 0x2f645f7862b10d6 0xfbc1f6886f0906)) (q (w 0x2da642f885d1682 0x2aec5ec862716e9 0x27e4435849f07de 0x2da42a685bd099e) (w 0x9544308b4110de 0x2e0c2fd85c69577 0x2aea5a0c62b135a 0x954430886f15d6))) (q (q (w 0x59c07a811484ab 0x29fc1eb40f582ca 0x165c2c983f894ff 0x2aec2ff8ade9577) (w 0x7cc2c9c7db0b26 0x2bae43289b910ae 0x1874312847d175d 0x2dd609f8bb896d3)) (q (w 0x207c209813f0a51 0x2dea5d7c45d1652 0x18145f98b1905c2 0x114c15d83f91726) (w 0x187c336866f072e 0x18ac54086a30c3a 0x1cac5084b7b90ca 0x13a45d74bb780be)))) (q (q (q (w 0x21942bd857d15f6 0x2dac59e82a0975f 0x187430f845d0576 0x26b259ec62b0d46) (w 0x127c253886b0c0a 0x1d8e3b185f696d7 0x179c2f2803704c5 0x307e29685b2983b)) (q (w 0x2b7a5b8cb710ff9 0x30862fc8b6709fa 0x2d8c34883511839 0x48428b4c238bce) (w 0x18141fc412189c2 0x12942508c0a984b 0x1444243848d09be 0x302e20080190242))) (q (q (w 0x309e2a9854907f1 0x1792614c06f0541 0x50c5dc4c2b8bfe 0x10442748520985b) (w 0x114c22e83f9103e 0x10d45b24c2f90ca 0x15741fc4c318bca 0x2f7261ac5651867)) (q (w 0x302c246852f012a 0x128425284010242 0x302e2828ade97bb 0x251261bc5f916ce) (w 0x30a24a2c50108ee 0x181456f4c298726 0x18b43284c3987de 0x21940ed85929877))))) (q (q (q (q (w 0x11242b78ba08b27 0xb041408b929743 0x1a8c329866f0d22 0x30f63158a810bf2) (w 0x17aa202c4050aed 0x2ee420e85ff0066 0x21942298c2f07f2 0x18cc51e86a2985f)) (q (w 0x19bc1bf8b92987f 0x18a42f7868b0d22 0x13cc29a85310f6e 0x216443185b10b66) (w 0x310631883f88c53 0x1e0c42b4c438d46 0x2e4c2d98b190eaa 0xe5c17082c1093e))) (q (q (w 0x194c328866f17c6 0x2a042fc8c190d46 0x2dea3c1c52d0c56 0x30a43124b19967a) (w 0x1a4259ec57d187e 0xc0c42b4b7b86fa 0xb8414083db1726 0x2c4a5f1c35717e6)) (q (w 0x30fe1f98c2989fa 0x1d0439b8bdd090d 0xdb434647418802 0x1ab43744bdd8cde) (w 0x2cbe2298b2e8dd3 0x311631983a90d45 0x19bc623c3a50d41 0x15f40c1881e9893)))) (q (q (q (w 0x2174617841d182e 0x17ac42b83fb1686 0x9f45d187b710a6 0x1804348837f06e2) (w 0x129c6228c491726 0x30f65478c3d10d6 0x1b6404d86e704ad 0xbc41cc81c10696)) (q (w 0xf6c1eb812705ea 0xee41e0885710a6 0xd5c2eb881d10c6 0x2f8c43587070dae) (w 0x2dac2d887550e2a 0x16643ed81db0b02 0x1b9e12a88651416 0xa7c01984030289))) (q (q (w 0x14a42f584e90782 0x30bc2088ba50c42 0x2f8c43586e710ba 0x1d543a587150f0e) (w 0x76c19b86950b62 0x17fc3ed86910d16 0x1644505859916d6 0x6e44328c3d0b02)) (q (w 0x11243a0440384aa 0x18ac58c861d0e26 0x95440e885910c6 0x1dcc3a786288dcf) (w 0x218c5c387410e6a 0x18a6253881d10b2 0x215c3db8b4310a5 0x1d065d1837f06e2)))))) (q (q (q (q (q (w 0x18a4431c4490809 0x21ac42e8869151e 0x100c43385c70dce 0x21844348c4510ba) (w 0x79c2ec462984aa 0x21bc42a88610c52 0x1a8c1c786228bb3 0x18a62298afb0c62)) (q (w 0x15ec1ca84e9063d 0x2c642ba8bc69633 0x21544348c170c32 0x187a58cc86f0d2e) (w 0x2c643518b438716 0x21a442a886f167a 0x23c07087909633 0xdc458c4ba5810e))) (q (q (w 0x18a41fc860b0d22 0x2e4c2ec8bc9160e 0x9544328c451892 0x215443484030b8e) (w 0x21aa2ecc86110de 0x18a62f786050c8a 0x188c14b87411725 0x1a2c348866f0d2a)) (q (w 0x1cbc02f84690c52 0x112404a809b0d5e 0x1004243848b0242 0x100c433881d10b2) (w 0x28dc3a589fb0f0e 0x1f6c0ed85b10e9e 0x21945058b6b0b32 0x160412a886910be)))) (q (q (q (w 0x23c0428b3e80bf 0x70414b829f010e 0x192c08b862305c2 0x18a443585290c4e) (w 0x181421b8445087a 0x26a2090c2550bde 0x1edc10f8853174a 0xdfc1b88281050e)) (q (w 0xa7c5c98ba3010a 0x19bc34a8623052e 0x2e84090868b0d22 0x1e1c51b805f10ba) (w 0x1d543a5874f0dae 0x2dac3ed81db0b62 0x160450585950b32 0x219420185c70bb2))) (q (q (w 0x2dc40dc886110be 0x954437886910aa 0x2cd44fd8b9c80bf 0x79c4b881270e96) (w 0xee41e0885710a6 0x14b43c1886b094e 0x2c72090c85d04aa 0x30ca201c1e10236)) (q (w 0x100c3db8565165e 0x1004373886b094e 0x217409088670b8e 0x486296825510ca) (w 0x11a657d86310efd 0x9544328121184e 0x9241a68bca8243 0x100433288670bd6))))) (q (q (q (q (w 0x100c38389fb0a26 0x21743aa874b0236 0x11042a985ad0f6e 0x282c5b584350aca) (w 0x17c29681210b02 0x2dc4437885510d2 0x217c12a886510c2 0xfbc21e8ade80bf)) (q (w 0x121c1f788628243 0x217420a8401040e 0x7160e28bae8bb3 0x95c18c80890dd1) (w 0x176424384890046 0x27a43c3834b0692 0x1edc1ed811d0e1a 0xdfc42b894110a6))) (q (q (w 0x21641ab8ba306e2 0x21ac2e081d3103a 0x2e4c134849f13f2 0x217442a8c49188a) (w 0x9542de84cf0f22 0x81c1f784050892 0x21bc2c68869082a 0x10f4348885f00be)) (q (w 0x16f44348415040e 0x217c12a886f0b1a 0x23c514408980be 0x1ff442b89410bb3) (w 0x45c0e283571746 0x133c4d286910f22 0x2242348207087a 0x27e42de81d310d6)))) (q (q (q (w 0x21a42c68c450b82 0x954241886f10aa 0x21a2044c85f00be 0x22456d854f082a) (w 0x954432885f00be 0x2262f785dc80bf 0x1a8a0e2c33b0cf1 0x1a2a12ac633076a)) (q (w 0xdc434846298cda 0x1a42374c6010dcf 0x18ac30386530502 0xfbc1f982068e83) (w 0x183c11e8678840f 0x207652b89ac8f07 0x16f231dc63b0d45 0x5045d54863893e))) (q (q (w 0x127c32b4141822e 0x2c6652b8c3a93f3 0x6f259fc3050cb1 0x76c3fe4b6b8232) (w 0x2e4e23b83f896e3 0x10125cec6370d3d 0x17845d88b6907e6 0x115c5a984950bf2)) (q (w 0x2e8e2cb8b3a9743 0x15fc0b481cd1059 0x1b5c4fd851109ba 0x21c2d787550e96) (w 0xfe45d18404974b 0x1edc42b855d1372 0x10d45d28b8116a2 0x219424a849907f6))))))))) (q (q (q (q (q (q (q (q (w 0x2174296805f10b6 0x2eae20b85e49747 0x20b25d7c4f91301 0x262405bc087016e) (w 0x14642d787550dae 0x15dc0b48b8109d2 0x165422789db0f6e 0x219461385570a92)) (q (w 0x1ede296805f10b6 0x17c42d84571745 0x2e062278404905b 0x15942ae8a0b07f2) (w 0x20b641688689747 0x25142b484f91789 0x1edc5d1882d0876 0x17c42d886510be))) (q (q (w 0xfe23dbc86f10c2 0xafc150482d88a2 0x10644c285289747 0x2f163368ae8930b) (w 0xfbc5e24bc787f2 0x2f2e27e83f8978b 0x2f8e05480a3103d 0x16c2617c48f0c39)) (q (w 0x1e443fe81e512ee 0x127c0438be3039e 0x216c22b8495093a 0x21a4619c11700be) (w 0x2e2420b84e90a52 0x30ee02f885b10ba 0x21945058a8f0809 0x141427e8980987b)))) (q (q (q (w 0x2e843458adf1897 0x219424a840d187a 0x49c4f14ba188ae 0x214c3fe82490d22) (w 0xf041e28b110bfe 0x14344378855187a 0x2ed629a8bb493c7 0x12722c9c59315d5)) (q (w 0x2ec43458be30bc2 0xfcc27e84e71482 0x164c4c084051842 0x1d5438389e28b27) (w 0x30ec22b850d1742 0x217c430805f10b6 0xd4413149e38f6e 0x1a44017827d15d7))) (q (q (w 0x103458885ff093a 0x278c2c985b09843 0x2e8424f8c21187a 0x17c42d886508ae) (w 0x1edc42f8c3b0a1a 0x139c5f1459390c2 0x278e24c84050aee 0x2e025afcb5f07f1)) (q (w 0x282c5af8ba187e6 0x91c61185ff0bf2 0x30ec286859310de 0x218402f885b10ca) (w 0x15fa2c9c85f0f6e 0x207c15084e90726 0x30864c2849900d6 0x25ec1fc85051791))))) (q (q (q (q (w 0x11e44328a3f0242 0x1a5421e868a9877 0x30ec59e8a0b189b 0x187431282bf1842) (w 0x2174434886508ae 0x308642f805f10b6 0x1014345869515bd 0x2d4c24a83ef086e)) (q (w 0x2d4e2e384570c3a 0x28fc1fc8c4b12f5 0x30f2090c4790242 0x2d4c0908b3d189a) (w 0x115c30e8625057e 0xfe2090c5c710ca 0x21a25a9ca0b1732 0x171c610850d0242))) (q (q (w 0x17c42d885f0b26 0x1d8424d41218f6e 0x164e20b89d5130a 0x1d860df816d1099) (w 0x108c01a802b02c5 0x1ede0b480b68847 0x14a2426cabb0af9 0x2e2420b85930202)) (q (w 0xfe43188bd88b27 0xfbc2058be8930b 0x306457985669733 0x13a46194c218c56) (w 0x216c20b8b890a52 0x13e44c24c3b80be 0x30f621d89451302 0x171c2058a0b1679)))) (q (q (q (w 0x313622b89d5092a 0x269429081011865 0x171c59e8a0b0816 0x21bc6268c3d1876) (w 0x17c42d845710ca 0x2ebe2808bae9867 0x2cea61ec40d0929 0x215c4f189b91576)) (q (w 0x2e945b68b510f22 0x125424c83fb081a 0x217402f885b10ca 0x14445f189989373) (w 0x261426e81031482 0x219450589810afa 0x7343fe49e388ae 0x1374287857f0382))) (q (q (w 0xda401e41cd810e 0xf6c06286c106d6 0x101c42b893f0e52 0x73428980211446) (w 0x1e440438b6d174a 0x109420684bf093a 0x1b5c36389fb13c6 0x16b43aa874b0e2a)) (q (w 0x21ac2eb89b9093e 0x115c51d886f10ba 0x484436805f10b6 0x2dc45d2402190c2) (w 0x12643c883fb0156 0x1f6c24f84b3092a 0x2cf431385991696 0x219c2e385f10c3a)))))) (q (q (q (q (q (w 0x217451d886f0042 0x21b4430886b1866 0x216c42f84570242 0x25a44b3402180be) (w 0x275461d84b7175e 0x216c22b886110ca 0x18ac43740ab80be 0x48405585c70c3a)) (q (w 0x17c42d885f08ae 0x28ec60940ab8042 0x218401080ab10ba 0x1eda010c12110da) (w 0x115c4c0857d09d2 0x15f408188488157 0x2662090c4571302 0x5a40818511016e))) (q (q (w 0x115c4c0857d09ba 0x138c09e8b2c816f 0xbc1fc881f04c6 0x126c220844f08b2) (w 0x105c432859313aa 0x42c08341cd84fe 0x8601088688217 0x1ac2203c96d0b5d)) (q (w 0xd22287c2f105ea 0x49c0e045938cc2 0x1e4624f89ac8d83 0x98a3edcb5910ad) (w 0xf143ed4849805e 0x11cc55f47db8772 0x219e228895890af 0x17e44ea84750ca1)))) (q (q (q (w 0x114424a486b896e 0x12de25b8a6890db 0x2dba49fc4bd1581 0x3cc353495987da) (w 0x2bcc1fc496d8d56 0x1d524ccc62b1832 0xa0432b49b992b6 0x288e3a885b293c7)) (q (w 0x27ec05b4a418c8a 0x16cc3aa874b0dae 0x1604090849f10c2 0x2de02f885b0042) (w 0x13b2534c4e70af5 0x4045c44ac189f2 0x1a8a59dc4170a52 0xfcc5b94b4b88ea))) (q (q (w 0x2d661bf869096a3 0x307c5dc4b6d8c02 0x207c367802d0e96 0x15f424e80690156) (w 0x260422b849f09d2 0x842c088610242 0x2ae02f885b082e 0x2af40b4814104c5)) (q (w 0x12720a0c57b165a 0xfe422789db0f6e 0x21940a084e309d2 0x1a424e4141882e) (w 0xcc22789db103e 0x2f2459d852907f2 0x1b3c3a585b30a5a 0x9fc24f843d0282))))) (q (q (q (q (w 0x91c5d585ed039a 0x218443284170156 0x21bc42f80210b02 0x28ea055c05f10b6) (w 0x2dc202852d151e 0x842c0886108ae 0x21bc42f805f10b6 0x30aa055c0ab10ba)) (q (w 0x2ac43440b7881a 0x160422b8b3c8157 0x21bc42f805f10b6 0x8601080ab0b8e) (w 0x21a2055c47907f1 0xfcc31e40218042 0x7363a8864a8283 0x21a23dbc40f0935))) (q (q (w 0x1f6c42a41218242 0x2e02010c8610042 0x15bc29047db8b16 0x153c2c58404903f) (w 0x27644c2485595b6 0x10d460c884090c3 0x1a54345486987da 0x217c2c68120930b)) (q (w 0x219410389e510de 0x8602f885b0042 0x1a3202fc66f0d1d 0x251434541218cde) (w 0x1a7242fc69d040f 0x46458a46878d0e 0xfe423e865090cb 0x18d4343865090df)))) (q (q (q (w 0x19b44bd8b528d0f 0x28ee52b84c7099a 0x8aa547c58d1545 0x14a255ec0330202) (w 0x15442944b3d8832 0x14ac249857e96df 0xdac4444b7189d2 0x2e062ba849c96e7)) (q (w 0x106429484f91311 0xdac6074ba595a2 0x1bcc1694bc98a86 0xb8c17386aa97c7) (w 0x16842ce83f8981f 0x28762658a1c9827 0x307e17182e70465 0x2204007800d1045))) (q (q (w 0x166e2cd86a29857 0x1a8a615c0091855 0x171c3124c338756 0x3136058849c9877) (w 0x1a82627c4790c41 0xefc439432d865a 0x140455c4c518ffe 0x15f408185769573)) (q (w 0x31561df87fe98a7 0x1222510c11b1441 0x22046154c579432 0xeac0b981b09857) (w 0x39c141805498b3 0x17c44b0405581c6 0xb14351496185da 0xb0432a4c5b8582))))))) (q (q (q (q (q (q (w 0x6c4163808298bb 0x10341fc4c5f835e 0x318e0f887d698c3 0x126a632c0b90931) (w 0x15ea633c4190152 0x1a6c1ca4c699416 0x302e605868a98d7 0x1e0e56f878315d1)) (q (w 0xc7a56fc4bd0929 0x2af42944c6d8662 0x1bec16a4c6f8a42 0x27be4f783da8df7) (w 0x8ba560cac10a51 0x13ec5c94c7181fe 0x126a5c9c57f0afa 0xaa452c49af935e))) (q (q (w 0x2b664e78ad898e7 0x20e24f7c35f13dd 0x98a63ac13f0276 0x9fe2f285ed04fe) (w 0x106456884f90a51 0x243426287a098ef 0x2b6263cc2ed05d6 0x187263dc525158a)) (q (w 0x17aa5d1c6251746 0x105c2f64c7d8882 0x12642198b9298ff 0x105c13f4c81893a) (w 0x321622b86249907 0x2962560cac10a55 0x16a2126c253049a 0x94e350869f08fa)))) (q (q (q (w 0x2b4463b800709d9 0x31de177879495a3 0x1124643c6270c41 0x322e51989209913) (w 0x2452646c6ed0d55 0x24562e785d11756 0x2cb25c8c2ed1721 0x26be20b8ab3135e)) (q (w 0x17aa379c6f305a1 0x10dc2944bab933e 0x27a41a34c8f8882 0x1a640e24c918e1a) (w 0x15f423e8622838b 0xc42f6462388a6 0x32561238c93805e 0x14ac292841115b1))) (q (q (w 0x5c42cc857c992f 0x326e27d84ea9933 0x327e5be8c9d8afa 0x1922643c28f190d) (w 0x32742bf4ca1893e 0x328e1288908993b 0x31a254bc40f152d 0x32961f785911752)) (q (w 0x31f2653c5f90bcd 0x1e452c4c7d881a 0x1814328407780ee 0x187c23a862480f3) (w 0x29161768a4494b3 0x32a6048809f0f19 0x32a4403808d0f35 0x32b6255864a9957))))) (q (q (q (q (w 0x21f2520c4a71481 0x315c2d94ca39946 0x49c2894c57894e 0x200c0f28796995f) (w 0x114c55a4cb1915e 0x32ce317861e956b 0x122265ac1271629 0xbb44544cb7894e)) (q (w 0x191432384a71973 0x1ace35987329977 0x1cce454809f1005 0x226c0068009104d) (w 0x15c45734cbd801e 0x24006871a997f 0x3306408800f1022 0x330e34f85050ced))) (q (q (w 0x3c4154cc58d46 0x331e4598009001a 0x107a203c4070d05 0x10044554cc98eee) (w 0x330c6224ccb916a 0x19da661c3a90c66 0x11c0af4aa19542 0x333e319861e999b)) (q (w 0x2a8433a4cd18526 0x12a425988de8ceb 0xc8608283209543 0x194a669c7870911) (w 0xc45604cd58c56 0x3366200887699af 0x384074847b0109 0x1a8423e863c99b7)))) (q (q (q (w 0x2d140a24cdd8d3e 0x188440a4cdf8a4a 0x132426783f899c3 0x276450585a899c7) (w 0x16a62828be108ee 0x339622e81790af9 0x5e21780170079 0xaac00b86bf0465)) (q (w 0x135a155c0c3018a 0xa04329442f87e6 0x1afe25385b089af 0xbb4673c5f10c8d) (w 0xc141848cc099d3 0x33b6026815e99d7 0x281e2888a07090d 0x2f563158bd51501))) (q (q (w 0x16a634f85a90d45 0x3382677c5f90ca5 0x1d2c3c384890892 0xae43fe8cab0b62) (w 0x1f5c0f88bf305f2 0x1a8c2c0880b0b32 0x1334406849f0c6e 0x13443c684bd100e)) (q (w 0x1ff41608bf28ffb 0x1c40c347fd8c6e 0x16a41d4880099c3 0x1ff631b88110ffa) (w 0x33c633783a50d3d 0x195c3028a0b1015 0x81a679cc491022 0x16ba103c8110c9a)))))) (q (q (q (q (q (w 0x1ec440181f91372 0x14b461a835706ea 0x19bc408868b0d1a 0x157c345464d8b02) (w 0x193c326880d13b2 0x11f41038cf305c2 0x20443378c4919e2 0x1a4434a84d6840f)) (q (w 0x278a326c607160e 0x20444a289e38c0e 0x1a3434a865099e7 0x2044326894519e6) (w 0x295c2de464d8c0e 0x33d6315881499e7 0x1c4c4de8bc30b65 0xf6417086529787))) (q (q (w 0xeac3eb81f31786 0x14b467a86a3072e 0x200a5e1c64d0c0e 0x1a1a5e1cbc30772) (w 0x2f0c4068adb098e 0x2052326c64d1022 0x81c660864d0e82 0x1936315869e840f)) (q (w 0xfe2103c2071001 0xb844ad4bc389a2 0x33de0bd857a99eb 0x13b45f480070841) (w 0x33ee4e182d499f3 0xfe23c7c5390f1d 0x1a8a67ec62d0bf6 0x1ff432a4cff8b02)))) (q (q (q (w 0xd4e1a985288ffb 0x1eea680c4570931 0x1f1a681c8a30a72 0x243a682c5330a72) (w 0x341668287d30a6a 0x341e47385430f85 0xc82684c5430f61 0xfcc26c43218662)) (q (w 0x11c45f744d987de 0x341c4794d0b880a 0x11542bc4d059a0a 0x10dc5a745798b16) (w 0x14d43e74d078a42 0x12040414d0d9216 0x6c40db86a300ce 0xfb458f89c080cf))) (q (q (w 0x2dae0ea8b6a9a1f 0x344629084370d21 0x172c1f183fd0ec5 0x344e1e488008ec7) (w 0x7ec4064d158782 0x19224cec99d0f1a 0x1a8a68bc5811532 0x129c43b4d198c62)) (q (w 0x163c4d84d1b910e 0x313e2388c4e9a3b 0x59a68fcacd0b89 0x27c43b4d21821a) (w 0x34962068afe9a47 0x21c2693c67307f1 0x11e45654d298772 0x10ec4a285a90d42))))) (q (q (q (q (w 0x30d41bb8d209597 0x34b62a68ab89a57 0x4a6094812f1045 0x170a097c3b70d45) (w 0x14140e24d2f840a 0x32fe0818cbe838b 0x32c2698c3bb1a51 0x9bc00b499d933a)) (q (w 0x4a60988128802f 0x1722098c4bd00f1 0x10ec530426f8b9e 0x29861f88c388b93) (w 0x330a434c43b10d1 0x174c67e4c398482 0x330e2a98d109963 0x100a5e2c3f71789))) (q (q (w 0xfdc65244038a6a 0x1d8e2008762994b 0x93267ec2451a55 0x156442a424d844a) (w 0x2f400280be8ab3 0x2fe2a98b98817b 0x2f2242ac3ed1681 0x16542344b4183f2)) (q (w 0x24440ed87f688d3 0x2f2644d8cbc9733 0x32f60028007030d 0x1772688c4571901) (w 0x11c422f4d2b8802 0x17442e986529a67 0x238c200892c9a6b 0x34e60f687e09a6f)))) (q (q (q (w 0x34ee2f387770c25 0x34f649685f11271 0x187c30e80730541 0x22e04580c49a7f) (w 0x23522fbc7650bed 0x20623b2c7a10956 0x296431f4d418be2 0x3c3924d438c3e)) (q (w 0x1c964908009001a 0x1ff2490ccc90bd9 0x3f40c447fd8c6e 0x351607e81449993) (w 0x2e5a240c4810109 0x19d45ce4b978c56 0x163435146758c6e 0x35262d08acc9a8f))) (q (q (w 0x24006800f0461 0x3c1154d4b8b9e 0x353e27e86789a9b 0x1e0a36ec6dd0e11) (w 0x17c434047098a0a 0x5b40b586ae8f07 0x354e0bd857c9aa3 0x2afa5bec45d16f9)) (q (w 0x3556292852b086a 0x337466281410ced 0x19b4280868e8283 0x10f421d86909aaf) (w 0x356e177878c9ab3 0x201a6aec0fd0e35 0x4743544d5f8802 0x1ed2354c3650a72)))))))) (q (q (q (q (q (q (q (w 0x243e5800d001e 0x243a44d618f96 0x358e48c800f001a 0x359600780090459) (w 0x3c00680091061 0x94443b4d6791b2 0x1a5c3294d6991b6 0x2b2c32b4d6b8d1a)) (q (w 0xc1c3038d6d8d22 0x322c6b64d6f847e 0x16a432a4d6d8cf6 0x35c633683f90c6a) (w 0x1a8431a8d5707f1 0x35b43028d710d3e 0x1a32645c67b1916 0xb526abc69f0c9e))) (q (q (w 0x355c645495192a2 0x35b62fc8c1c9aaf 0x241168a791ac5 0x35c66a5800f001a) (w 0x35bc6ab85d50cde 0x2f22645cc8b0606 0x322c1d683af0742 0x35be61a86929aaf)) (q (w 0x355c18386071ad5 0x27642e04c8b9916 0x18ac31b8d629aaf 0x322c1bd83751ad7) (w 0xdec1dc8bc89ae7 0x2e726bacc8b06ea 0x322c3298d778d12 0x35cc6ba83af0606)))) (q (q (q (w 0x49c08c87c28607 0x1d6e128875a9917 0x1eec400811b1125 0x1ee408d88789ae7) (w 0x7843d04d759916 0x340084d7983ba 0xb4c4e184889af7 0x2224128892a9387)) (q (w 0x1afc04f89769afb 0x35fe04f848c92ef 0x49c1a54d818802 0xb4402e8c729b07) (w 0x1dbc6744d8585aa 0x196c2ed476f85da 0xa5c667465b8d02 0x362617683d89b0f))) (q (q (w 0x362e1af81df07ad 0x363609681370459 0x141bb836d0289 0x27c46a436d8016) (w 0x364604f8a2c9b1f 0x364e175808d1451 0x14a6cac5990d41 0x1a2a029c43f01a2)) (q (w 0x22e2068c5d50ba2 0xc3a4a0caa91282 0xa0c1874aa98502 0x359a6cbc0e701c6) (w 0x2e426ccc37706fe 0x122a545c35f1516 0x2344044d9b8802 0x367e1b58be69b3b))))) (q (q (q (q (w 0x189202ec05d0521 0x17416a4da188ba 0x14fc59c405d85a2 0xb4c00d82589673) (w 0xd6c3584da385a2 0x5cc4dd435b86c6 0x1ac60bd8bbe86c7 0x368a5dfcc531375)) (q (w 0xa426d1c6ab0dca 0x290a12cc2590002 0x115c6294a438152 0x369e22b8b489b4b) (w 0x18826d4c5f90d19 0x36b63168dab88a6 0x338a6d7c4c30b89 0x2c7c2e285c10b3a))) (q (q (w 0x1e743f3859d9472 0x79c0f181d911ce 0x77c3e188eb03a6 0x1de03b80c29b63) (w 0x1a9a3edc3f30fb5 0x17f466a4db38246 0x16c43138cfe9b6b 0x1c4c51b89bd0c92)) (q (w 0x2fcc5054db78e22 0x36ee23c8b1e9b73 0x170a6dec9e50b79 0x1a4a6dfc5c11596) (w 0x1a826e0c37f0c0e 0x156c6714dc38a06 0x2fca6e2c5c10b86 0x371e3028a35130a)))) (q (q (q (w 0xfe26e4c49f1715 0x372e32a8a3508fa 0x2b6a6d9c11f1b65 0x37362e185c50b42) (w 0x268a6e7c66d096d 0x2b961288ce915ca 0x1ab26e8cb111539 0x19526e9c0990126)) (q (w 0x35d44044dd58c56 0x372e2808dca9baf 0x170c2e08dbb17c9 0x265c1694dbb8b1a) (w 0x29dc0378c809bb3 0xb143104ddb8c4a 0x18e46124ddd8572 0x2f0a31cc6550cae))) (q (q (w 0x18e631c8bc38996 0x309618483051069 0x377e19b83330d3d 0x2d4a4fcc2e113f1) (w 0x4ac4dd4de19802 0x378e2688a9c8257 0x37962fd84d10cad 0x17026f3c66f19b9)) (q (w 0x85c6e24de995b6 0x37ae1b087dc9b8b 0x5ba6f6c3fb0bd5 0xb5a001c0030d9a) (w 0x3920b7c1c1132e 0xf9c28b46cd893e 0xbcc1ed499787c6 0x1b741ce42f386ba)))))) (q (q (q (q (q (w 0x1b7604689b6873b 0x29b260fc359183d 0x26c0014def8802 0x27ec6574df1812a) (w 0x37d630586909be7 0xb046774df787f2 0x129458e42c98592 0x1b726fcc3fd0a62)) (q (w 0x129c3d446dd85d6 0x17aa550caa10f36 0x1bfc1a44dfb8c02 0x37f618486568dff) (w 0xfe26ffc4c50c0e 0x348c3ff4e018102 0x297c5b987b89a47 0x297c55687bc96e7))) (q (q (w 0x380e1248dec955b 0x14346ba811d0f61 0x381e04f81c09c0b 0x346b24e098236) (w 0x19bc1bb868e9acb 0x383604c8d509c17 0x12c707c37f02c5 0x3104416861c9c23)) (q (w 0x307613d8c1c905b 0x31060498db31421 0xda41b3839b0465 0x384e176899507b2) (w 0x3856175809114b9 0x1eae3d583610f25 0x1b4a70bc665195d 0x18645fe49fd93fa)))) (q (q (q (w 0xbb45aa4bfd80e6 0x386e22e86209c33 0x1afa70ec3091b69 0x2cda70fce190ea2) (w 0x1cca3a8c6bf0ea2 0x142408a4e2185da 0x73435f4e2381ee 0x26fc4ca41cd894e)) (q (w 0x9b41ce4e258d7e 0xe72713c3270552 0x11bc2264e298552 0x38ae70c8cb70d7e) (w 0x38b62c285830e45 0x1c0616b87011345 0x366a717c3570d21 0x1a0a67dc25119f6))) (q (q (w 0x9ec3294e318cbe 0x38d62fc86909c67 0x38de472812710f5 0x9d635382750d55) (w 0x38a4f6c9ed1b05 0x38e661a84b90102 0xf6a71dc5ff088d 0x38a24f6c1e713da)) (q (w 0x3752714c35906ba 0x5dc1b14e3d898a 0x38fe4ca893686c7 0x35ea720c0610005) (w 0x6ba6bdc009001e 0x307c1eb4e438102 0x303e6d98c0e983f 0xd32722c52d0a15))))) (q (q (q (q (w 0x1f40714a5594aa 0x7cc0fd878a9c8f 0x34ae1288d2a9c93 0x392e280850702bd) (w 0x1afa726c945035d 0xe8c41a4e4f937e 0x1fd66f587f49ca3 0x23826f5c3611205)) (q (w 0x1c92729c87706c2 0x2f2272acc2b06c2 0x1a8a1d9c3b50766 0x3c38f4e578b32) (w 0x37da72cc00d0012 0x137c38c4df7978a 0x39760ed87e09cb7 0xa1472fc2b91ac9))) (q (q (w 0x398e0ed87de9cc3 0x228a732c3af0ce9 0x399e44e88a10f06 0x39a60ed81e50f15) (w 0x206a6adcd5b102d 0x318c3c64e6b9732 0x27c4004c639cd2 0x31dc4504e699122)) (q (w 0x39b62f585c698ef 0x2a7e1478627153d 0x8d2737c1d70fd5 0x7e445c4e7188ba) (w 0x7843de4e738fa2 0x7e43d84e7583ce 0x2441c4e7783ce 0x1eba73cc00f001a)))) (q (q (q (w 0x1f5a73dc1e103b6 0x39ee73d87b103da 0x24a272cc91d1cb1 0x150c4704e7d8802) (w 0x23ec73c4e7f8f82 0x3a062a188a29cf3 0x24e26bdc7a31af5 0x1eea741c7d50a86)) (q (w 0x7dc3d84e819d02 0x7843c44e8583ca 0x2e8a742ce850f1a 0x9047324e8788ae) (w 0x34fe3158d3e9ccb 0xa32744c49f15fd 0xfcc2b64e8b8c0e 0x3a3e24f89d49d1b))) (q (q (w 0x6c2748c09f18ad 0x12a46694e93872e 0x105c2944cd38e96 0x3a5e14f86249d2b) (w 0x353600680091a99 0x24cc60b8c9b16f9 0x8b43124c9b920a 0x269e4d382d29d33)) (q (w 0x3a6e3e8853511e1 0x3a7624f849b1541 0x224a686cd0d11dd 0x120274fc7bb0a6a) (w 0x9402942cb8596 0x120619e8e2280a7 0x38124a0c2cd1281 0xeac1d94e058682))))))) (q (q (q (q (q (q (w 0x388e1818e648767 0x326a58cc3f51631 0x34d45184c9b8016 0x17de2e585f69463) (w 0x167233ac2410ce9 0x78c36e459d8412 0x364e0f18d928dbb 0xaaa31cc2430c71)) (q (w 0xfc468742ab844e 0x326e64d88a49a1f 0x18e26e5cd351b95 0x12a42444639860a) (w 0x10be1f7842e9ccb 0x13ac27d83f308c1 0x339c48044619492 0x3a8e15f8d649d43))) (q (q (w 0x1e7a752c4fd0d39 0xae41524ea78966 0x3aae65f8d549d53 0x16f26afcd5f1025) (w 0x312c26c4ead8b1a 0x3ac668188929d5f 0x1e2a759c58914ad 0x2cac3d84eb583ba)) (q (w 0x206c0ea87f69657 0x205c0ea87f29d6f 0x170c4c384049d73 0x2cac0ea8eb49d77) (w 0x17042ad865c9d6b 0x16345f285c09d7b 0x3b062f2889c9d7f 0x1f3a4cbc9971181)))) (q (q (q (w 0x170a761c8ef0a72 0x1db44b94ec58b1a 0x14cc44b476d99ce 0x39bc40649739126) (w 0x23d2631cc630f42 0x1f42737c9110a66 0x7543f54eb99d72 0x3b261fd8bb29d8f)) (q (w 0x13246718acd1401 0x3a8675089029403 0x1e32765c9d90d45 0x3ad459587d703d2) (w 0x23c4299890c9657 0x25cc4514eb5926a 0x3b360f28af692e7 0x366a50ac13d1429))) (q (q (w 0xdac4b04ecf894e 0x39d473b88029da3 0x7de0fb87969da7 0x69e07481a701c9) (w 0x38861688e2105ad 0x3b5644681f90f75 0x125a76bc3c11149 0x15f428f8a0b097e)) (q (w 0x125e05184590afe 0x3b6620589db07f1 0xf62095c1390255 0x16045b041398de6) (w 0x1bce2bf857d09ba 0x2252511ca230c95 0x32044484b618782 0x18742c085d3039a))))) (q (q (q (q (w 0x227c22e8a770afa 0x8417685f10b8e 0xeec5b0888d113a 0x79c68941cd8782) (w 0x1ef276dc88d1a27 0x3b6c0e641f783ee 0x22320e6c3c10776 0x57276dc3c10776)) (q (w 0x3b7e0848edd8412 0x22442e38e87113d 0x288c25388951dc3 0x3b8e01085f105da) (w 0x224c44a8a15104d 0x2274771852d0a66 0x344c76d81cd0782 0x224a0e6c3c11db6))) (q (q (w 0x3b6e29685330a4a 0x227a72ece5d1005 0x1c403785c70c4a 0x3b82038c3c1039a) (w 0xbb42f88a23094e 0x1ed2770c021113a 0x209a095c0fd0256 0x150c0958edb0206)) (q (w 0x1c444a8ee10a66 0xeec1e081cd111a 0xf041dd888d1a26 0x40e1e088a080e3) (w 0x12c006407180e2 0x73614e8da08257 0x1f5a038c3c700e1 0x344e72e81f303ce)))) (q (q (q (w 0x397645481e7100d 0x1c6a76dc5990af5 0x228a770c82b03ce 0x38a038c0710782) (w 0xaec33a4ee3810e 0x2b2269fcd3f14f2 0x12541f683f508ea 0x1a6c6dc43f59082)) (q (w 0x36e627184b69083 0x2842196c3310659 0x15c27586a709e2 0x10e40b143318016) (w 0x332c45444f1886a 0xf0469f889e9997 0xf1c76b85c700e2 0x1824027844680e3))) (q (q (w 0x3b9e25b84949dcb 0x117a67accf50ea9 0x7e43c44ee98922 0x79c4564eeb83f6) (w 0x7c43cb4eed9016 0x22ca777ce490fc2 0x396a778c81103ce 0x12ec2de4e5b89c2)) (q (w 0x3bce1e48cbc8977 0x2bfa77ac44f15b5 0x2c0a77bc4571726 0x3b443d84ef9833a) (w 0x1c66b4efb902e 0x3bf6036849a99af 0x327e0058185193d 0x29a277fc4ff02bd)))))) (q (q (q (q (q (w 0x11d42024a6982fa 0xa6c1864f0187e6 0x17442e986509e07 0x11540c2857c8ba3) (w 0x116455b857c88ab 0x265417689e09e0b 0x31bc1188c7e9e0f 0x2a42784c4171676)) (q (w 0xd4c2f54f0b89d2 0x3c362fd841106a7 0x2c4c787c45d0aed 0x2b3423c8be49e23) (w 0x10f41a94f138a9e 0x3c5627189e486a7 0x327a3bfc77f0af9 0x38146eb4f1788b2))) (q (q (w 0x3816313876e9baf 0x28bc16d802904c5 0x17ec32b85eb088e 0x1c263848ae8945f) (w 0x2182574c1ef0f11 0x1f0278cc54713ea 0x7d43c54f1b8a72 0x2ba43d74f1d83d6)) (q (w 0x3c7e1e2889295d3 0x3c8611582351a75 0x2e9a791c4130a45 0xb0c0424ba782fe) (w 0x30c2161c0e301d2 0xae47814c318bf2 0x195430f8651050a 0x3c9610185c09e07)))) (q (q (q (w 0x2f62793c4330a41 0x3ec0894f298c4e 0x3cb620d8a729e57 0x3cbe2e785d30c39) (w 0x57c0b283350229 0x3cce23c861c9e63 0x1f7a574cf1d15d1 0x21ca78ec7bb03d6)) (q (w 0xb42944f35955a 0x7643c54f378062 0xd7c2ec478b83c6 0x1eec3ca82f70232) (w 0x84c1068211111a 0x35e440645d983a6 0x23526bcce850f8e 0x79c45b4e5d9cba))) (q (q (w 0x7ec3cd4e859216 0x205279cc8d51152 0x7643f44e859d0a 0x7544014f3b9016) (w 0x1eba79ec7e10f7a 0x380c16a47af83be 0x362c08c894c9c07 0x24466985b0929b)) (q (w 0x7d43d04cd38952 0x2e3a775ceeb0f8e 0x39e279fc4a9138e 0x1df27a0c309060a) (w 0x11cc6ee847788ee 0x78408c89768efb 0x1ebe0ec87ae9e87 0x17127a2c4cf0b89))))) (q (q (q (q (w 0x2bf27a3c4cf042e 0x7644064f498826 0x344e68988af0fd6 0x57a7a5c9f30379) (w 0x2fca7a6c109025a 0x129c40b4f4f8c56 0xbb41ea4f51900e 0x3bac0fb88ae9ea7)) (q (w 0x265435a8cba83ef 0x3d1610d8f449dd7 0xf6a7aac54d13b1 0x129c7394f5796e6) (w 0x1ec40f587d69ce7 0x22f23d7cf3d0f5e 0x285a79ec7f703b2 0x12a45bc4f5984a2))) (q (q (w 0xc141848bc896f3 0xfe427d8d549eb7 0x47c09180029ebb 0x97e12f8dfa9ebf) (w 0x2e426fdc2a50729 0x21dc3e081f9181a 0x303646a88a911be 0x2d3a5bcc1e516f1)) (q (w 0x221a7b0c4fb0a02 0x1afa7b1c92904a2 0x39a41694925924a 0x17bc3a84f6585da) (w 0x27ce4f98e069ecf 0x3da626782050b89 0x3dae04782f71451 0x250425580910df5)))) (q (q (q (w 0x27ca7b6c8b90f2e 0x7bc3c64f6f8232 0x79c3ff47d78fae 0x9447b74f7190fa) (w 0x3dce40a89270f9e 0x284c31585a91591 0x3dde30386509eeb 0x3de64548a29100d)) (q (w 0x33e23ebc78b0fad 0xb7a5a7cb4f1ec2 0xd2c17080870492 0x1b5c38383db0382) (w 0x1a1c56d4cf98e2a 0x3dee1288a2c9ec3 0x1ffa5a7cae1169d 0x19526ebcd751bae))) (q (q (w 0x145a7bec62f1bba 0x100428b49f793ee 0xc401284469eff 0x11de23b83f89f03) (w 0x23b27c1c2511b21 0x3e1640488791ef6 0x7026cecd9d0f39 0xad42fb4f87811e)) (q (w 0x7027c4c64b0c92 0x309c7844f8b811a 0x2acc4ea84b90146 0x3e3e0168cd69f1b) (w 0x353a4eec9dd0b61 0x353e5b38e35066e 0x26da7c8c07d035d 0xe027c9c08f05ee)))))))))) (q (q (q (q (q (q (w 0xfec2454381866e 0x3e5e4df85b29f2b 0x36247ccc3c70041 0x3e76051849a9f37) (w 0x1dac2d8846f0c91 0x382256c4ad0e96 0x18145e54f9f843e 0x122a5e5c6910d1e)) (q (w 0xf041904fa1813e 0x312190c68f06aa 0x287c65b43558966 0x3e965f081b69f47) (w 0xf6a7d3cc8f0c1d 0x37640e04fa99b6e 0x2c8a7d5c08d1bb3 0xb427d6ce07094e))) (q (q (w 0x3bc38c4faf84da 0x5413a40ef89ee 0x6fc07880590566 0x2340e080c3018a) (w 0x9b46394015864e 0xb4c0788061003e 0x1ae40e081bf05aa 0x2cb202cc3270dae)) (q (w 0x184357427589d2 0xb5416980f1003e 0x1b3c4b58e07037e 0x18dc62e42b3813e) (w 0x1c663368b6689ef 0xb165c582c51635 0x368a2fbc2770bed 0x1641ec4c5d9f5e)))) (q (q (q (w 0x38a639c71507b6 0x53e0a7810f1786 0x67c1f080d902b9 0x25140754da38346) (w 0x168c6df4faf82be 0x391e0518e469b7f 0x3ec649984151209 0x2040d7815701d5)) (q (w 0x6c40fe808282af 0x1b5c0e041fd836a 0x1c3453f8ae29f67 0xdac36886cf12be) (w 0x257c3868bbc94ff 0x25ba5dec6d10d9e 0x389c1ec4fb58966 0x1bdc38682d507b6))) (q (q (w 0x6fc4d386d30d9e 0x1882713c2ed013e 0x31b43504fb78c62 0xeac14f83950782) (w 0x339444a8177120a 0x11c47744ce58016 0x3ede2288fb69dd3 0x360a39dc73b17cd)) (q (w 0x2bfa5f3c6d1138a 0x25227dcc43b086a 0x1cc4244494985de 0x18ac7a78eca8e63) (w 0x1a3c19986a09d97 0xb1c0754fbb8cde 0x81c40c4fbd8582 0x3f06239845e9f7f))))) (q (q (q (q (w 0x5a42438a1f16b5 0x3f0e2bb857b0892 0x14927e2c3cb0041 0xddc6b24fc781f6) (w 0x2e2c4ac4fc986fe 0x256609884b707f2 0x195c31a860508c5 0x118e6ea86551636)) (q (w 0x282c09886051309 0xddc349413181a2 0xa940398c9e930b 0x327e5b98f3480e7) (w 0x170a79ac58d17dd 0x38227e5c20519c6 0x8442e04fcd83be 0x27c7cc4fcf8b46))) (q (q (w 0x8147b48d569fa3 0x19bc1998b029fa7 0x3f5e08a815e9fab 0x3f662d181ff0b81) (w 0x355a7edc66d0d25 0x1a242234d579382 0x3f7e4bd869c9fbb 0x3f863288bf10b51)) (q (w 0x3f8e5c585d514ad 0x16344ec85b910a9 0x1f663ec84889fcb 0x15dc634844902d2) (w 0x25ee336897a9fcf 0x16342de89f51475 0x1ce03982a29477 0x91a151c62b1bc1)))) (q (q (q (w 0x3f8a6f0cb630e82 0x16c27f1cb670e32 0x1c4c67fc9bd19fe 0x3ce417c885b070e) (w 0x33bc24f879b11aa 0xb1431c82c91fc6 0x1c644548d670c6e 0xd5c5b3866f1bc2)) (q (w 0x2dc41e42c99c6a 0x3c00680090c6a 0x12dc1628b8b1a96 0x37842ea866f0592) (w 0x358a164cb670e32 0x1a2c31b89e30cde 0x18e64d686510d22 0x20f631c86071ad5))) (q (q (w 0x18e430385d11ae1 0x2adc4ed88fe93c7 0x35dc347866d07f2 0x195415c85c714f2) (w 0x181441e89e309ee 0x6fa4edc5d10c72 0x276c11b4b67811a 0x11cc63249db93c6)) (q (w 0x171c53c889e98cb 0x19544f182b91ad7 0x31941fc42b9907a 0x1a7c351866d078a) (w 0x17444ed800b0572 0xbe418286390c0a 0x20f44f184f70caa 0xfe42398b488573)))))) (q (q (q (q (w 0x174434f86a30cda 0x13dc15c86390c0a 0x37ea15cc83d13c6 0x35541e2836d1992) (w 0x94c27d83c308c6 0x276431a862b0c9e 0x3124678813117c2 0x90431c86050ba2)) (q (w 0x19bc34783330656 0x18ac44f41318572 0x282c35041318262 0x1a3c0988dde86db) (w 0x29a2098c2b90cde 0x142a15cc3f91416 0xce619c823909ce 0x23da098c2c90261))) (q (q (w 0x25ec25b44638b62 0xccc34746398b52 0x3f7c2ea8dce907b 0x7ec17089dc92f7) (w 0x1e8c69a8581072e 0x22cc4fa89071426 0x181c26b86928f47 0x3c505883889af)) (q (w 0x12f441e8009001a 0x127c26284c10f46 0x135e34d869909ae 0x135c1d482bb1ad5) (w 0x1e8c25e863889af 0x135c24f84c50982 0x18e631585a889af 0xb2409884d712f5)))) (q (q (w 0x18742388b828263 0x1e8e1e0889089af 0x236446e82a311a5 0x1e8e09887a28547) (w 0x16c241ecbfb0d39 0xe5c67f497b8b02 0x35a416881390df2 0x235479c829b10b6)) (q (w 0xb8424f8bc31122 0x18147a78079103a 0x29e4151828f07de 0x171c31588a911b2) (w 0xa8e16481310f46 0x164c13111ba 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,19948530528354027813552134),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,26127374804763130214761429541334613198299161944081),(11,1188999232510689289),(12,103375480398456633684475911),(14,827042477460455760500823244872),(16,1425454),(39,954875282531164297),(41,114910240563337),(42,62871485144761566481203340),(44,589385676195802809921743210661550512922638),(46,11143175519600959127590),(47,1139547609419415733),(51,626464157735231702525732356240),(56,1117019163707097185),(57,8634062632473886818475),(59,203543699298603833271004418297796624095009789440016390),(60,1121528814205796553),(68,1612416766616059942),(69,673463562802440916150167601159),(85,1067478470241165512),(91,1121523315976560841),(94,927837191354318991),(95,1121516168412782793),(104,16711983320),(119,16617236399593237087901235419493253126),(122,534854176828936409132123234440),(129,16107626608),(133,64383048328715367900954771),(144,1139547610493157557),(148,716156463526002742),(149,68915413320603656676008073),(151,626468994619191868047584755868),(152,76473745654660274002067534),(156,19647258394225192691089440),(160,76473708756678421285077164),(167,40047618158598491807209221849269518476),(171,36558171682014199202284711022618157201),(183,14206428078128464511811598),(211,62871116281940435107168392),(213,121508719665298),(221,299598114081900267279946555406),(226,16443482301),(230,1058470171944280203),(251,1008911879848984609),(254,4462635249165255846428144173219978),(259,9335174030106943537182),(277,91819019944070),(278,94018043199622),(279,98416089710726),(280,124804368777350),(281,14905419600110310195234),(282,92918531571846),(283,95117554827398),(284,99515601338502),(291,1917155),(294,2089335797133173826439968242941962),(297,76473561110659443088392348),(298,1139539913106366621),(299,10847144907794660253702),(300,737901123225207328692987297831),(303,1121523314097250473),(304,1044962120432017583),(305,819750800968704134),(306,1035927981531660455),(307,1035927981531652230),(311,129757607059595),(314,8523382168583599734931),(319,8523413684433464967302),(328,163830185680906),(336,837765199746654346),(337,76473745654670719966511182),(338,1053937981860438154),(341,24846642993039092099235815724867576661325478240270),(344,9335137998014275797193),(345,8377647825138995449960361045000223),(347,18112759891526742782501742838389424141),(348,76472970792323388858949779),(353,515044717463179285298995609736),(354,1121528813870252205),(356,9335174030109896605774),(357,130302598029450),(377,11806208971389213605905),(385,139104932995265),(392,1080969475564880016),(393,1013430876934234267),(399,100067639189650),(400,75263602214811197378969750),(404,127243722429311588778786836),(406,139102986346675),(408,35561128819850426973691768547032842246),(412,4949452703104951727475511396483206),(425,69823436044573509705842871),(426,673473537104535523494402834440),(429,123617129618052973334986786),(433,7896048723000072126550),(438,9335151504965135564988),(439,55314591967526261657600136),(448,9039769388963176186008),(450,1116998273120780440),(451,11806208971939372072977),(462,30225396227354094496661532),(463,12684861504),(473,139100905865373),(501,14794739153262386675778),(506,614091105900292572028834799814),(513,3579060207452397232153),(514,990912328907784394),(515,36574286124867380446691360),(516,12027736550504451858438),(522,1058469622188785869),(529,569517707961641409315949715604),(535,1008923428546789520),(550,181424519471114),(554,990912328303599755),(560,70730241085243671794827402),(561,12987516754060997427232),(564,1139539913039519931),(571,8892357585753307938992),(576,134700644655253),(587,5132014196578408406846446394024075),(598,15200626076826045120544),(603,1085492868750647503),(605,1013430876934627529),(619,8707921672962785812686),(620,1080981022584717456),(632,7416487435122425118868),(635,1139543210836074669),(647,123616834470152191827386402),(684,9187505493132153921738),(700,8302021236950171861131),(707,30226576963107594317611036),(713,11437508292489815449622),(717,1139540463198052540),(718,1026944420635943057),(724,9335115476167445512380),(739,1884387),(740,119861197545673),(744,16175112400),(748,557129238669591922964911546399),(756,8560329705973257461929),(762,2271889873848535090615370251567138),(763,297137347494716231541116469282),(774,1117024664621465768),(775,1080992019110232232),(776,1117020816129196200),(777,1117024664621220008),(785,8670987648569556943002),(788,1139547610493419733),(796,76473450479740094089068732),(797,1139531665762648237),(798,1080994218401956012),(799,1135039063399170220),(806,1139544862318485692),(813,113652235457524654890483750),(814,8892357587952868163744),(820,1693419986251063352),(826,1139547061341356205),(827,136355885252788),(828,138554908508340),(830,1020099166546597742856454406176),(835,76473745654662473696542925),(851,14351864145614343323654),(852,4464580488031405129753),(853,14315123789751604543522),(854,14942159955973048975366),(855,15089733908562725388294),(856,8670960626971927077021),(857,1508763056686546982),(858,3023169),(859,3514655),(860,3547439),(863,12987016787981905813536),(864,10551929453568162258958),(865,3481873),(866,3514641),(867,3547409),(868,3449113),(869,3547417),(870,6493907013966452818001),(871,3383583),(874,1121530462063755417),(875,3547423),(876,14499591230488700059682),(877,14647165183078376472610),(878,2398346971400487747601),(879,14499591248083033849922),(880,3187015),(881,990912324880752787),(882,3186983),(883,1121523865061089449),(884,1121523315305275561),(885,3350823),(886,3186987),(889,542278793642921171429886263318),(891,3481903),(893,34155991687194967395319822),(894,14647165200672710262850),(895,1589801458478759958),(896,299601136580997818180438376462),(899,3547447),(900,623997044287575777869322453192),(901,80273610948675),(906,3547457),(907,14942313105852063088706),(908,9335174030110903435477),(909,711649014735487006),(910,1035908187906162790),(911,1080944184179867760),(912,702641815480746012),(913,15052993570294320398402),(914,1116991675178483832),(917,3187019),(920,1661872248267030542),(921,7600923336362504347663),(922,3481935),(923,3514703),(925,12654903319466762240025),(926,3449175),(928,9335174030111171870889),(931,76171182131347189529133243),(932,128652659474566),(936,34156139369260889183739936),(937,8892357587952868188320),(939,3383655),(940,2941263),(941,31435871654542306642878486),(944,8296213655892576140887563882962958),(945,297137346941367964621597106216),(946,8265069165717538734161),(948,3579064710499651502097),(950,36574286196933771584536624),(951,299615645646426766220542205984),(952,3579060201952221806617),(955,127008761258150),(956,849303339624973870246088081440),(957,1896081971361808440),(958,1085496717645291693),(959,9335115471770070106299),(961,13872496542763753201720),(962,1445717610041311280),(963,3383631),(965,702640711069343775),(967,4464634531228745654297),(968,1139543212648366161),(981,9150404794861318774800),(983,864778000343957537),(986,684627416971264024),(987,936862535436583047),(1003,711654512695713825),(1004,24181431311140196295327758),(1005,1013430327044595917),(1018,9150404801458388541468),(1021,23879015370781403396653070),(1022,9335137965575863779358),(1038,76473450479742294387597524),(1039,8154447287659701821638),(1041,819735405792378934),(1043,102264380407942),(1045,864771402066083904),(1046,76473229087284912872612040),(1048,927821796849270862),(1050,963869287847886934),(1052,119856566452358),(1053,1008886590141939808),(1054,76473561187221736735260878),(1056,76473450448211049077776560),(1058,9335151511563212128460),(1060,819750800968704143),(1062,8412701696994047139994),(1064,138550546104488),(1066,76473450479734596463870153),(1067,1026942225639629000),(1071,76473745668182069678473425),(1072,76473708734157127096631496),(1073,123709823844433),(1074,16926990841650492131713038),(1075,1058459725644046478),(1076,9335137988668561154249),(1077,9187564043225576104141),(1078,1058460275534569670),(1079,72846340947973834312122568),(1162,125908511481958),(1168,8523413693231168536710),(1170,11179235868758369755168),(1181,8264925050529462878257),(1182,200118431744044),(1183,1085485721589465289),(1184,1080969473349263407),(1185,12322934001327489499206),(1186,125359158403281),(1187,113813011112078),(1188,11142342353119804121105),(1189,2629919),(1190,19647258425742143007178777),(1191,62871780463815627174445190),(1192,1616818657659502606),(1193,9150621011627119288416),(1194,9150593972441799458873),(1195,6420237140058287759494),(1196,616566986052672832369568940239),(1197,1950094376537817120),(1198,1292568830941724704),(1199,3449209),(1200,299615645461891771489036132384),(1201,1445722008624889912),(1202,36574286156377732283760672),(1203,9150593986187708997784),(1204,1026940026482163865),(1205,3383599),(1206,16616688715106468934918845048620662790),(1207,36574286124865180886564896),(1208,12986944725439260139551),(1209,1117015867253014617),(1210,2892063),(1211,279803768724178316658479456278),(1212,1441255788969918496),(1213,1585388571379499040),(1214,8855148803293056737310),(1215,3481959),(1216,1058466873409683663),(1217,74962256293719262832951494),(1218,9187577554574280925337),(1219,1026940026280878283),(1220,8412692695292820635790),(1221,64987400553562886739443847),(1222,1026937277300465809),(1223,11142297321521979711530),(1224,32946918275615548856664098),(1225,3023151),(1226,11806425149669892284448),(1227,188030850195478),(1228,9335137998015148269772),(1229,1040450275608043655),(1230,1008911880251637793),(1231,981898531575742550),(1232,1013423728900579470),(1233,11437526296992653131814),(1234,118211527385238),(1235,14508844018487257410519054),(1236,10551974489564368805902),(1237,121508920557632),(1238,1139543212648366288),(1239,8523422700980246069390),(1240,8412728728488691105946),(1241,1121523864993988761),(1242,1139543212648317130),(1243,19647258394216945615552526),(1244,1589806406348177440),(1245,963850593868234838),(1246,3514721),(1247,2892097),(1248,1085491219751575712),(1249,24181431311148993462222862),(1250,3449143),(1251,1292586425543950368),(1252,66196326350660617758793871),(1253,10537361542),(1254,138548264124550),(1255,120410617782426),(1256,8412728729038447321295),(1257,9335079445721628926112),(1258,1040449725382910154),(1259,9335079445721024561305),(1260,1139536065151606984),(1263,9335065931070697578574),(1264,1445681871819423758),(1266,1026944424327389391),(1267,8301989711202151415872),(1268,3383607),(1269,36574286084320138514333728),(1270,240186664156269352916145717279),(1271,19647073926779507122053142),(1272,1292563332980850710),(1273,195611453197918226425913270294),(1274,16980418780),(1275,1292580927314640918),(1276,132506721067057),(1277,3383639),(1278,1292595222710714416),(1279,2547999),(1280,68917073721255861844885649),(1281,7896026205551691227270),(1282,1950085030084919310),(1283,26599578134329822517215302),(1284,9150548936445525671993),(1285,1139536064883155144),(1286,9150593984536427307062),(1287,2892119),(1288,14315123807345938333762),(1289,16980418748),(1290,986407080079843475),(1291,19647258394225192422604814),(1292,2892111),(1293,1135044010932306022),(1294,1139543210634641553),(1295,2744607),(1296,26599578080260235488075790),(1297,34155991763778153507848224),(1298,990912328639307915),(1299,13208413754460270542886),(1300,19647110820264355939139598),(1301,116560246309013),(1302,14508844000472858901004302),(1303,72846304000435343800713398),(1304,9150670557827942449320),(1305,16711983288),(1306,132505715417264),(1307,3481969),(1308,123708816728209),(1309,9335174030110500806872),(1310,129206173802669),(1311,1135039063399211180),(1312,34156139369260888915304480),(1313,1040445877024596103),(1314,34156139369243293977493518),(1315,1116998273120780461),(1316,8634062630277010899082),(1317,7084382987553988771984),(1318,34156139261156903524630560),(1319,68916704763853643288092822),(1320,968387732895285383),(1321,65289669010057027776749704),(1322,16624574905800796888285198),(1323,1085492869623087313),(1324,129207784546474),(1325,13872496542762679066649),(1326,19647258394225192691040270),(1327,1116976274834137143),(1328,1135044011470029001),(1329,120960977158219),(1330,990912328639144095),(1331,972895731106103367),(1333,13872496542762075086873),(1334,13208332681418425950255),(1335,139104597278829),(1336,129207784136843),(1337,1058466322848465038),(1338,72846488503903778604712080),(1339,129207784038539),(1340,1139543212648317098),(1341,564565645204038024048273440904),(1342,139104597278781),(1343,710654055225011278907630157849),(1344,1139544862318485724),(1345,7084261359569871495198),(1346,9335079442422691348680),(1347,986406529451647123),(1348,136355885293748),(1349,279794095952431733781381193750),(1350,19647258430258388293386262),(1351,9335137992516986142927),(1352,990912328639144083),(1353,139104060407989),(1354,134704537428114),(1355,1085481323139809415),(1356,139102986403949),(1357,139102985756733),(1358,1085497268072218825),(1359,71635164107590728847581198),(1360,1080977169931051089),(1361,1085491220020134095),(1362,1058466323049865370),(1363,1080959577744744497),(1364,8855301948225745174700),(1365,3023191),(1366,1116998270905163831),(1367,1040445877025054862),(1368,3449191),(1369,1040449725315760270),(1370,1058469622188712090),(1371,114363102093451),(1372,8412728729038447386824),(1373,1026942225773822109),(1374,116009685147786),(1375,1026942225639637192),(1376,981902929555538066),(1377,972895731106144403),(1378,118211594494102),(1379,10551929440923711389721),(1380,74962293209726508034818248),(1381,1139536064614637756),(1382,1026944424662982860),(1383,7084401006900703273116),(1384,981902930159517831),(1385,1013430876397363357),(1386,8080646800015419990166),(1387,564568668109027016408521334934),(1388,8412701705241055789210),(1389,1121521666642092236),(1390,1026940026280837319),(1391,1085481323207401670),(1392,1026944424931451080),(1393,13872496542762007986201),(1394,299615645646426766220475121711),(1395,121510666330258),(1396,702645114417717281),(1397,833261599850815622),(1398,1049464071731683532),(1399,123709555318944),(1400,123709823721632),(1401,139104060383445),(1402,29319845722916825407553568),(1403,12987016787981636993041),(1404,29319698112943136233275424),(1405,1139539913039519898),(1406,8412683683694915035271),(1407,1058466322915647686),(1408,12986944727638752886809),(1409,1139544861244612796),(1410,1121530462063894697),(1411,136905573990569),(1412,1400655221998616608),(1413,6715263390866586460175),(1414,26599578134303431016529942),(1415,1013430876196315281),(1416,127007620407462),(1417,8634067138824709456076),(1418,16926990841650492131688462),(1419,8855450584058294812829),(1420,8892389116998885998797),(1421,1121528813870252208),(1422,29319698144468883111936022),(1423,1026944424662892697),(1424,710650428004830577800832614425),(1425,1292586425275514912),(1426,29319698112917294823981070),(1427,34156139261156903793066016),(1428,564565645462391544464620978314),(1429,711654513233231905),(1430,1040449725517127830),(1431,1139539913509396685),(1432,1292563883072307222),(1433,26599578134303431016497166),(1434,29319698112917294823981078),(1435,13577312604388730871887),(1436,12987052816778052313120),(1437,1040450275608486035),(1438,972895730904776839),(1439,8892393620597372199057),(1440,4464548965583463874585),(1441,1062978719843852475),(1442,118761685926023),(1443,113813011087441),(1444,114363102478471),(1445,1139531665762771132),(1446,123709823778849),(1447,569521335145023207765188395208),(1448,1139547061341618381),(1449,76473745632148873740386504),(1450,13577312604388260962352),(1451,1121520017039089872),(1452,1121523865060974745),(1453,10551929453568162258970),(1454,130307229155533),(1455,626472924366164552817562976456),(1456,1786039),(1457,1121523315976634537),(1458,8560329705974331457736),(1459,10551749296938616569873),(1460,9298240006267967611082),(1461,10551785325185745502233),(1462,1121523315305160857),(1463,1013428126947156118),(1464,66196621656182437750923407),(1465,1116992773347090489),(1466,1040450275608092807),(1467,29319845686895725909377038),(1468,3579082724901046706193),(1469,1121523865061171353),(1470,1058466323049701515),(1471,11437373169657520209951),(1472,8080624277618901082254),(1473,8707921672962785788108),(1474,8670983144970466771151),(1475,100949475365906288218857546),(1476,1040450275608510671),(1477,1121528814205984976),(1478,596758433233301074223644999712),(1479,10551893412126692425745),(1480,96718234826095207838384153),(1481,8412701700842472407194),(1482,1067481768171782315),(1483,9335137998014611202235),(1484,1135030261868929055),(1485,120960976576539),(1486,1139544862318100653),(1487,26599578134303431016529945),(1488,990912328907743437),(1489,8670987639222433071242),(1490,8412683685340961161351),(1491,1058466873409265803),(1492,1139531666299707580),(1493,70126220915309075306954838),(1494,1139544860908806301),(1495,1058466323519676623),(1496,76171182131347190535807180),(1497,118761685827607),(1498,12618009843415447429145),(1499,6774572421017909044438524787998786),(1500,1040450275608019079),(1501,76473450479738995181469900),(1502,710654055225011279457386168352),(1503,66499000716590269586260054),(1504,990912328102273183),(1505,1085492868750647441),(1506,9335174029561080512725),(1507,626472924366146538418785059016),(1508,102266662387880),(1509,75264524628593670587252920),(1510,299608089085079236366292959257),(1511,75264524642109967228846280),(1512,34155991687204313848217632),(1513,986407080080089238),(1514,1139543212648267957),(1515,136355885252797),(1516,1139547061006074068),(1517,1062978719844114637),(1518,1139547610493149365),(1519,972895731106177177),(1520,1139536064882999453),(1521,1445681871819456526),(1522,1139547061006074073),(1523,10588822942266880737311),(1524,981903480452710598),(1525,1040451375187288265),(1526,1085494518957662409),(1527,70730278001254219290099916),(1528,132506990485703),(1529,132506990485680),(1530,74054676273597726984421512),(1531,1441249191900151840),(1532,1085495067505336465),(1533,76473450488742895968469198),(1534,130305953980587),(1535,9335169526511544533204),(1536,1085496717980950733),(1537,103916064104594),(1538,61146942257473754413815136910865662018),(1539,118761685434439),(1540,29319845686869884500394006),(1541,9298280537015480721624),(1542,39881383643388025501506792008601681967),(1543,136123914217833424300824916365043906568202),(1544,851282595832750218),(1545,1026944424931295389),(1546,1139544861244612669),(1547,1058466873409495179),(1548,1139543212648243401),(1549,1396180209673625622),(1550,70126220951324129169359015),(1551,67132504405819075231679726134323593248),(1552,76473708761182573084483798),(1553,9187523510829668040878),(1554,8892294512816187121750),(1555,1121521666105204940),(1556,74055340518534861861535948),(1557,819754099772031030),(1558,1040450275608289415),(1559,8707921672962181816519),(1560,75264524642109967430238414),(1561,1139540462862295197),(1562,1121521666105114777),(1563,76171514199764864455123160),(1564,1139547060938694829),(1565,129208052957354),(1566,1040445877025063113),(1567,9039958559391462629582),(1568,136126905203972540194504757103782497804303),(1569,76473229087281614337671356),(1570,1139539913106481325),(1571,1139544860908806325),(1572,1139547609687875765),(1573,1103511116020621519),(1574,932356186829086859),(1575,129206643695786),(1576,100059853537310),(1577,120960977551507),(1578,106115086336030),(1579,34155733468823776722681870),(1580,76472675500278829288685715),(1581,139102986313901),(1582,411078048925822023393198867443441444667426),(1583,544755278406032920444406988938),(1584,8523422699330979070151),(1585,1008893188419747873),(1587,968388282986668167),(1588,9335079442422691332250),(1589,76473302842714567560478874),(1590,134702389682322),(1591,972895730300936330),(1592,98416425255046),(1593,71946493676246668789299004826024402958),(1594,981902926938300554),(1595,1080966174814380079),(1596,67707557569739948162424879),(1597,8412701704141543784598),(1598,1040450824827379878),(1599,1040455773166624934),(1600,8412701699742960402574),(1601,69823804979453883109982342),(1602,1058470171944542378),(1603,129206173147179),(1604,129204025663563),(1605,963853886832238615),(1606,11031603344631304355874),(1607,128107534688406),(1608,1445686270402904102),(1609,127008760782983),(1610,128658363768967),(1611,69823878784448976383066262),(1612,1139531115805270173),(1613,16913186955),(1614,986405979695562898),(1615,1116998272919207993),(1616,1657439569421631536),(1617,8486511180284925698087),(1618,1139531116543705242),(1619,1121528813870399654),(1620,711647911263723535),(1621,927828394320977935),(1622,13577312602188029493265),(1623,12617969311018801094687),(1624,8892398125847945208020),(1625,1085496717980573866),(1626,26296202859679909463449614),(1627,12322934001327489499150),(1628,7600923311624432263215),(1629,911186135677808726171221499951),(1630,837756402579759239),(1631,14832787611),(1632,810742502202261534),(1633,1121514518809747640),(1634,1139547061005811892),(1635,864790096045736000),(1637,8486466157489234174016),(1638,65289410570967669760229511),(1639,1139539913509019818),(1640,1139539913509036205),(1641,29319845682389375690997777),(1642,1139543212648366256),(1643,981902926334255239),(1644,7600878270131204579382),(1645,435806883542358030672054009992),(1646,9335151511563211866284),(1647,65289927304997658451706002),(1648,7490215850328657715346),(1649,1026944424327389329),(1650,129207381500043),(1651,13577348635934797389872),(1652,111225640025577860217970735),(1653,8892141388778314014750),(1654,65289410570967669760229521),(1655,1121528814205984944),(1656,1139547610761617589),(1657,8892357587952868196564),(1658,1589867979603378208),(1659,990912328639144093),(1660,8782716688776668839248514517295126),(1661,255041945181199821217651351566),(1662,75263159357832243644145800),(1664,1058466322915647630),(1665,1116994972370542679),(1666,1117015867252736089),(1667,8597218685024632193230),(1668,5829855740962542395422),(1669,70730278001254219290124494),(1670,1053965472469549145),(1671,1085491218744606873),(1672,8670996655768945770638),(1673,1008911880251736097),(1674,1499166),(1675,111230510303786039700488240),(1676,1139539913106628796),(1677,8855364996965891448886),(1678,8412728727934975844506),(1679,8412728725739174199456),(1680,65288783476248604570755208),(1681,7600878300365559554063),(1682,8671010166567895425225),(1683,9335156008563756302517),(1684,12953501750),(1685,108202698242195238399959087),(1686,8412728729038447386839),(1687,1013430876397363345),(1688,1581110),(1689,981899631557959818),(1690,16175112368),(1691,1135033563759697991),(1692,7084252339176946802713),(1693,9150666051479267508390),(1694,1135043460975173737),(1695,76473708761182573218447534),(1696,9150296691430516383774),(1697,9298240006267967209642),(1698,6715326496793754263686),(1699,1139540463198101692),(1700,8412728729038313152669),(1701,124806650757288),(1702,1026919682631073959),(1703,9298280541963484332243),(1704,123615100178952994481725446),(1705,990912328102273181),(1706,8412710711340798935190),(1707,9335137994166656237728),(1708,136903225057464),(1709,8855148803289835233310),(1710,5829869268256850755614),(1711,8486430102296889712670),(1712,810742502202212376),(1713,128654941454504),(1714,1026919682631098536),(1715,927840490828922958),(1716,8486430115490425069607),(1718,75264524642109965081100456),(1719,75264635327079107953885337),(1721,963872585443115031),(1722,963870386016215063),(1724,1008893188151312417),(1725,810742502202146832),(1726,9150620988537844391975),(1727,12322780866295170981919),(1728,100949106358957323512569887),(1729,11437373169657520111647),(1730,3367548648892260790728930442054176270729756678),(1731,1139539913509134509),(1732,11806425149670160719904),(1733,11806208974138932191257),(1734,968367938397724810),(1735,8265069139324829949967),(1736,23878056036510077672480790),(1737,2398328957001978265617),(1738,1139544860841705629),(1739,4868293345967603203088656224075916),(1740,9187406391946964574286),(1741,12322888959833724805134),(1742,7895918111459421577231),(1743,11806461196059701379097),(1744,1058470171944239243),(1745,3914960663802055172129359112839309),(1746,1058466873409659027),(1747,1058466322915647623),(1748,1121530463808970936),(1749,1062978719374221482),(1750,1085496717511073962),(1751,1013428677307007121),(1752,963817603619627039),(1753,117570471175457090184601610),(1754,9335137998015349260457),(1755,794833976715789493584905240608),(1756,72846193333485549387391183),(1757,76473708702630280034517145),(1758,8412728728488490205391),(1759,9335079445719749492893),(1760,9187577559522083152025),(1761,1139531666568159420),(1762,1026944424863801489),(1763,9335174030110232223920),(1764,1121528814205984849),(1765,1085489020795486384),(1766,9187505493131415257245),(1768,1085497268072161446),(1769,122406174417886809864421391),(1770,1139543212648169648),(1771,963870386419859479),(1772,14508844018487257410486286),(1773,71032804635591001771688075),(1774,129206173704365),(1775,139104060121269),(1776,9335174030110903435433),(1777,1085497268072161425),(1778,1085494517279621265),(1779,76473745650166568704188588),(1780,9187505493132220924064),(1781,1117012558717853751),(1782,127558852329543),(1783,108202661326189092844003375),(1784,195614474737631948811117150223),(1785,15237406969485557424159),(1786,1121515067961442473),(1787,5132066196407472442726687203328169),(1788,3579060206902842753046),(1790,1085495067505139857),(1791,1121528812259319953),(1792,8412670170694258139277),(1793,91282459710525253729247246),(1794,586820152796741659992583954464),(1795,10551893420373096783894),(1796,86441406191725022686732313),(1797,1139547609419391129),(1798,1012654901145611788609271324687),(1799,75263602025642968384438408),(1800,75263602025642968384438417),(1801,67132504457827065467285634022837059613),(1802,23878683284360327426474001),(1803,12617969311016989122591),(1804,111225344855148633803726895),(1805,1062978719373934731),(1806,9335137998015349203089),(1807,279807093454708262015361998880),(1808,747778050492341194612722188326),(1809,139104395731117),(1810,279803768724178326555694850080),(1811,18777373877036474857614573520034168858),(1812,247607655152404305114694959132),(1813,4103816289604221638392339583088330153618685962),(1814,123314123386407213708361757),(1815,136904768684089),(1816,1693419986250825779),(1817,1085497268139008167),(1818,1121528813870317752),(1819,981902378725007383),(1820,41376846295523683989673003941455052936),(1821,75264155639664602150125704),(1822,9335137998013738647697),(1823,96723363809083132045811744),(1824,19948862596769502709563398),(1825,66498483964537087903039633),(1826,9003002017000365129817),(1827,62871780292669494613074056),(1828,702640713217089569),(1829,8154420235271450837128),(1830,564566249851307184059699069068),(1831,11843318655411913613344),(1832,64684505060910222651138134),(1833,9150512902143969075257),(1834,74960116241692341310070841),(1835,1139540462795194525),(1836,1080962878159519856),(1837,2028456387020017684960776139390982),(1838,8265069192108837552161),(1839,1026919682966642856),(1840,1049464069583937707),(1841,837755299107708959),(1842,12322861933837510909966),(1843,113648177709826069249294392),(1844,927843788423290895),(1845,1135030262004154401),(1846,127558584156326),(1847,1135030265761964121),(1848,8670956114573656211590),(1849,72542633411202530060918817),(1850,864774697848676383),(1851,711652310518341665),(1852,119858848432296),(1853,711654513232846881),(1854,8855473044873370263623),(1855,9150512885652569923662),(1856,1116994972370608217),(1857,1135043455740551257),(1858,1053965470993203233),(1859,71032730817082911062605962),(1860,1058466322848464977),(1861,75264524430413293931511944),(1862,9150593986187239162008),(1863,1040449725315760209),(1864,279803768576604378913216659487),(1865,8117288054694580748349),(1866,1040450275608486038),(1867,1058470170803527819),(1868,8670987639219748421766),(1869,8855401009271242760281),(1870,8855328947281171587153),(1871,963872585040011353),(1872,111230326070590208595517488),(1873,1067478468093370536),(1874,1139540462862508243),(1875,981863891188064337),(1876,1053939631262097546),(1877,8412710711340395880598),(1878,1139534415481471184),(1879,74055561947017740786737296),(1880,1117010367815549017),(1881,8892357587952935330001),(1882,9150666047630171045977),(1883,1134993977985212441),(1884,8855148809893817745441),(1885,564568668109040528307049365664),(1886,8892357587952867737753),(1887,9335169523762094366880),(1888,1044959371652972646),(1889,1053959970750406745),(1890,1139534415481405600),(1891,8264843959342521901081),(1892,118761684787223),(1893,76473450479740095162712240),(1894,12987016787981636984849),(1895,100949475365906288218857486),(1896,299615645461891771488432029721),(1897,864778000075071521),(1898,864793393237860385),(1899,2064567),(1900,626466576730762747728709083290),(1901,1139531116342124698),(1902,55616380669045303128760456),(1903,55616380669045303061651592),(1904,58034269170230913495998497),(1905,7674566190327542120463),(1906,4888595568657767060404891605606545),(1907,8892357580805170086086),(1908,981899631356141706),(1909,34231515393912578560979619022712987680),(1910,981890282487029793),(1911,864776900026572833),(1912,1031429878388105249),(1913,837770146475106439),(1914,75264044999738604926918859),(1915,71032804604059206840533146),(1916,76473561115163589048770715),(1917,39880044870635198900265773264640671774),(1918,936862535571259531),(1919,65289853522512868277403784),(1920,1067474072664457421),(1921,596758434229898198144056254608),(1922,990912328505090187),(1923,34154552733070276633559054),(1924,8523368657784717525126),(1925,990912328974688403),(1926,8892371093803612315831),(1927,1058466873409683595),(1928,8117553796213143863435),(1929,76472970819353783857504465),(1930,68917073739273562312286415),(1931,986405980031377547),(1932,626472621950201671628279701704),(1933,7600743172038122463310),(1934,837755302798958625),(1935,14362599510),(1936,74962256293718157952106630),(1937,7969961829224621981831),(1938,1013430876934234265),(1939,972895731106586825),(1940,1139547059932266605),(1941,954879131560116373),(1942,8671010166567827783815),(1943,15772459210),(1944,534854175943384603354314457224),(1945,1058470171273437386),(1946,626468390340871114055342473420),(1947,118761685377159),(1949,981871590654877729),(1950,1135012669682884639),(1951,29319845682366284873023505),(1952,1085487369044762769),(1953,279803768724178321057532600345),(1954,1013428676904624273),(1955,1013428676904296593),(1956,8412683683695116361863),(1957,16926990787607296603275286),(1958,65289927079803932852248712),(1959,1139543212648112304),(1960,8855364983771751915550),(1961,11806425149670160793647),(1962,9335079445721964552407),(1963,96723215973969593341706272),(1964,255035295351214087569393582094),(1965,1085469776858718353),(1966,8412710711340396249238),(1967,163424709170208121433509519370),(1968,626472924403031017717950521552),(1969,8855473083357954695207),(1970,747778050270980265729415569450),(1971,70424098443154900029923360),(1972,1013428676904345745),(1973,279798327561762279809043578897),(1974,594269252609454745176567570470),(1975,195611453197918226425913270297),(1976,8264961087019841667105),(1977,4746653347430740194921531081875488),(1978,76473708761182573486997692),(1979,1121528814205796521),(1980,4178651795082777512440015679045646),(1981,255032272593907155633241767950),(1982,1085496716772851885),(1983,12618036865013211848726),(1984,8560262142083443318919),(1985,255039526407083772286255489046),(1986,38219645765129442846264554911344803854),(1987,10551893412126692392977),(1988,500915584819723041118006952914951292125218),(1989,10551749296938616537105),(1990,616563963442885807079053992070),(1991,119861197004935),(1992,66496823744058005491163275),(1993,279798327561780294207553060881),(1994,1504311682318065678),(1995,1445708812606111776),(1996,1499182),(1997,11806740428032691372064),(1998,936862535235281035),(1999,37222278540424197716425408041853223048),(2000,12322785372643577421855),(2001,10588940058398791647246),(2002,626466576029664847147148935308),(2003,8855486620552029077654),(2004,5131915129334377353029298560565280),(2005,14508844018487257410486289),(2006,279803768576604364068803043350),(2007,37887480728195765903539943364824760456),(2008,138553566347469),(2009,1950076232918024206),(2010,299616552525231908976138125329),(2011,1139539912234213546),(2012,1058466323519627465),(2013,1139547609688113333),(2014,7674696810111240904840),(2015,9335137963375833579550),(2016,995415378242396298),(2017,36558212251749499808948746898611896351),(2018,1302574),(2019,972895727079563411),(2020,9187505471138766872729),(2021,8412728728488221335697),(2022,86441406191734919298015257),(2023,1139534415279661201),(2024,100610615795727),(2025,9335079445721628532881),(2026,9335174021314004852917),(2027,4381525415372983356216728001593480),(2028,1139534415279677597),(2029,9335174025162094452920),(2030,616568194240501072015941640328),(2032,76473450484245894014755004),(2033,76473745654671270729228504),(2034,626470506330030859575153508513),(2035,344403642784541989143871938779887058542606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521676,get4 s2521676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd2c08c83c5100d 0xbb416886f5138a 0xa3c14d885b1ad2 0x187c3e088771122) (w 0x1b9c34883571b32 0x237c4548d670c16 0x23645a98cf10592 0x23744698891165e)) (q (w 0x1e8c14b861e8f47 0x27ba3d1c8dd1122 0x359a4edc11903be 0x1f047058d991bea) (w 0xfe46b482ed13b6 0xf0c5e2887710b6 0x23641e288070782 0x234c4488b2f11be))) (q (q (w 0x1e8c45482c90c66 0x22423d1c5c711ba 0x17fc1b649dd8786 0x278e33783a50d16) (w 0x1c3446889e916fd 0xd5c07f8995192e 0x1a4443b831518da 0x17fc72e83c1072a)) (q (w 0x16342b9856f100e 0x188434f83c51416 0x18cc1d48297188a 0xb2446f88d91152) (w 0x224446989dd10b6 0x23524f7c7a311ba 0x16042c68c0d0a6a 0x18542024a698f82)))) (q (q (q (w 0x199428b4c0d8d46 0x7ac4fd8a8b18cb 0xeac1ea87e50e1a 0x4745348c0d072e) (w 0x22a446f82ed11a2 0x1f0443b889111a6 0x104423483f88fcb 0x9f42f583fb0fca)) (q (w 0x2c1c348866d06ae 0x18043748b6316da 0x22444f189ef1ace 0x277442d88dd11a6) (w 0x1ba646c82c90f46 0x7640498db30379 0x1f960ef894c8f47 0x179242dc2ed17a1))) (q (q (w 0x22a24a6cb650866 0x46c28949dd9ca6 0xbdc32449e38a72 0x29a60ef8ac693df) (w 0x825b2c09f0385 0xf144044c0d8786 0x33fe26286549993 0x5a42248b9311c9)) (q (w 0x1b5c3c381bf0912 0x79c2d887550e96 0x21741e28809013e 0x35ae24f88eb0786) (w 0x35c64048d9d037d 0x224a6bbc3b91155 0x224a664cdb11992 0x33244558d998772))))) (q (q (q (q (w 0x36c62d08e429993 0x343e6878c131d79 0x4d6022813506dd 0xdbe449817b11c9) (w 0x373e4788c2501d5 0x3a40cf802d02bd 0x39426fdc03f01d6 0x23ac2ce4e43874e)) (q (w 0x32e0658e4c8b3b 0xf5c19282af0739 0x2c5451486cf0e1a 0x57c1ab81170382) (w 0x332441988e902ce 0x22ac134818f10f2 0x21c40488930772 0x16046a988e49c9b))) (q (q (w 0x21745e188f11c4a 0xd5c14080eb11a2 0x1f405180a100da 0x23ac0a3823502ca) (w 0x224c1dc88ab1992 0x12c7268109021e 0x3946104859d11ce 0x3ac700c4471c01)) (q (w 0x6fc08f8e409cbb 0x25ac16986cf1c0e 0x2f0c47882ed0cfa 0xa244798e5d093e) (w 0x23440b2837f0502 0x2a4016803110ba 0x43c7288013014e 0x23ac46088331c9a)))) (q (q (q (w 0x8240c788791992 0x22ac025859d11ce 0x21c40488930772 0x13d415987229c83) (w 0x28241ed86830e1a 0x30940ab8c3511e6 0x129c250858111e2 0x16cc2d7849f094a)) (q (w 0x23a463987550f02 0x332447588c11066 0x8f42ce88e70412 0xdbc44983b91156) (w 0x17f432b41578a5a 0x5740878566894b 0x195a27ac2890882 0x13d414681590196))) (q (q (w 0x3a2a0acc04b0412 0xbb4478815906fe 0x2174468815705c2 0x29c054802d005e) (w 0x22ac025859d11d6 0x21c1b788930772 0x20426580ea82b3 0x32c0878bc28acf)) (q (w 0x3ecc3c04e4d8412 0x17bc27a8685022e 0x23cc5048e4d0cae 0x33244758567186a) (w 0xee4025859d0412 0x14b4043836f1126 0x16ca27ac8091c82 0x1d2c34283db0c86)))))) (q (q (q (q (q (w 0x1b44367895f0e1a 0x16bc2c08c589c9b 0xbb4639875511ea 0x20cc47483c310ba) (w 0x8d40848cc91182 0x1674473820900ca 0x21c44983b91156 0x202472081590a5a)) (q (w 0x2172728c4f511e2 0x8d438a80a11b12 0x6cc0848755072e 0x127c4a280cb12e2) (w 0x13d44788e5101d6 0x239c1048cc911d6 0xee4455804b0b3a 0x564296836f1126))) (q (q (w 0x6ba065c8091c82 0x391c2c082350212 0x55c3aa88d10b5e 0x32406b885d18e6) (w 0x56406582e105f6 0x23a40438e410a5a 0x82466488c11066 0x22ac025859d11ce)) (q (w 0x20241b788930772 0x42462c88f48197 0x25844768a43046a 0x20461a88f31412) (w 0x160407188d100fa 0x16cc2d7849f094e 0x239c1048cc911d6 0xee4455804b0b3a)))) (q (q (q (w 0xbec42e80cb1126 0x282471c88d081af 0x1c546398995013e 0x20cc47480d70eaa) (w 0x82466488eb1182 0x224c1dc88ab0096 0x217417080cb1012 0x1a4450440d785f6)) (q (w 0x55e4558cc9132a 0x16cc24f8e0101c5 0xd40ab8713137a 0x5940878109028e) (w 0xa1442e80d702ce 0x332447582fb0502 0x12c2ce88e70412 0x35e06588930772))) (q (q (w 0x192c1ab85ef02ad 0x22ac66482ed132a 0xe40a8828c82b3 0x8d421e843304ba) (w 0x13d6087810907f2 0x45c4798c1b12dd 0x59c0af835706fe 0x23ac0ac802109ea)) (q (w 0x1c1c38a88791992 0x25c43a78a370eaa 0x224c1dc88ab093e 0x43c74983d682b3) (w 0x10ec61a83f91412 0x1d5438a8159128a 0x127c03e808112e2 0x23ac06b80e901c2))))) (q (q (q (q (w 0x167447382091992 0x224c1dc88ab0096 0x35e065880906de 0x30d40d88a0912f1) (w 0x22ac66488eb128a 0x45c7038c0c82b3 0x1c5436b815902be 0x25c408788d10eaa)) (q (w 0x3a424f8bc3098a 0x35c4788c250ace 0x239c1048cc911d6 0x22ac025823d0b3a) (w 0x20241b788930772 0xc944b640d78196 0xd241a5801b00b6 0x1d5436b87070382))) (q (q (w 0x6c42c085b11812 0xf6c1eb8397055e 0x16c079800282b3 0x6f41a4834b0036) (w 0x1c3436789e90382 0x45c074849f02b2 0x59c0af83570502 0x3324460883311d2)) (q (w 0x239c104818f10f2 0x22ac02582690b3a 0x20241b788930772 0x16e06b852d0196) (w 0x8d41fc84330071 0x9f4070807d0102 0x12c10481510502 0x2bb2079c109021e)))) (q (q (q (w 0x546070828d0102 0x234438686cf1c0d 0xa1442e898d02ae 0x51c019815105f6) (w 0x23c40798165022e 0x82466488eb1786 0x202402588930772 0x43c06b852d0196)) (q (w 0x111a079c05b0212 0x8d41fc8151806a 0xa1403e808102ca 0x3cc07480e30502) (w 0x14b402d810f0212 0x82447580cb01ae 0x224a02dcf1f0096 0xd5c71240cb8786))) (q (q (w 0x23c4468816501af 0x38c5e1898d128a 0x22ac23983f9009a 0x51c14a83b900ea) (w 0x43c08485811376 0x23ac03f81ad0366 0x390c78f88e71992 0xdbc42e889300b6)) (q (w 0x1d6104859d0196 0x25142d78cf501d1 0x6f2079c5810a5a 0x24c04c86cf0006) (w 0x55e1ed8a290e1a 0x13442628d6b11a1 0xb8417680e911e2 0x3cc0af811702ae))))))) (q (q (q (q (q (q (w 0x23044198cfd1412 0x239c0c78cc911d6 0x160442e8f1f1012 0x22ac07681b108fe) (w 0x6b403e89bb0772 0x16741b78835021a 0x224c02d8e430412 0x41a0abc0cb00ea)) (q (w 0x141427d833f02aa 0xc6c0ab804d07f2 0x6b423f807d1376 0x1d441a810d0362) (w 0x224c02d8e4311d6 0x56203ac20906de 0x1d5438a83db05ce 0x27c51441078b62))) (q (q (w 0x3a424d82e111a2 0xdcc4558107093e 0x230441988e906ae 0x3c7c40488791992) (w 0x160401a811710ba 0x1d401f807f106a 0x32c1b781ad0362 0x224c02d8e430412)) (q (w 0x3ca083c59d11ce 0x34841dc88ab1412 0x1fc41a8cfd020e 0x23ac0d881ad08fe) (w 0x16c72188e71992 0x8242ce836f1126 0x2342083c075007e 0x16044c688f112ee)))) (q (q (q (w 0x1fc0d980e3029e 0x41c087810d106a 0x239c66488eb022e 0x16c7218f1f1012) (w 0x32c1b7885d1126 0x1d401f82090b3a 0x234406b88aa820f 0x2634180816511e2)) (q (w 0x3842c089451786 0x20d403f81b301c6 0x3324475810f021a 0x3cc45540d78412) (w 0x1fc1ab883506e6 0x6c40d6815d02be 0x1d401f810701ae 0x390c4738cc911d6))) (q (q (w 0xdbc42e889300b6 0x1d6104859d0196 0xd2c157826b0739 0x22ac50483db07ae) (w 0x20d41dc832319fa 0x6b423f807f018e 0x4244e2870d0362 0xd8c0a386d10d9e)) (q (w 0x23a408b802d0382 0x63c43c8cc91066 0x390c78f88090412 0x1d4043889300b6) (w 0xabc139839c81af 0x257c1ed83d70d0a 0x16bc3aa874d0e2a 0x14b41ab88f31156))))) (q (q (q (q (w 0x5741918cfd06e6 0x1fc063883502be 0x6c40d6858108fe 0x63c664883311d2) (w 0x390c2ce88e70412 0x35c03a889300b6 0x127c2538dce818f 0x3ac5e188f081af)) (q (w 0x1d5463982e105da 0x217446880d70b62 0x23a401f80a70152 0x332447588c11066) (w 0x3d7c0df40f3810e 0x16c43aa86d70382 0x21e466488c11066 0x33c0268476820f))) (q (q (w 0x41c25380d711e2 0x26ec02b80a311a2 0x16041dc88ab01e6 0x43441a807f0366) (w 0xdbc063810f0212 0x3c7c4048075010e 0x1674473805b1c86 0x224c475818f0412)) (q (w 0x1c3460f89b680b7 0x3f5a03ac1c10d9e 0xc3a063c3ef0876 0x1a42067c23d0482) (w 0x2f8a06bc68b0702 0x3ce1768995013e 0x30ea083c2ed13b5 0xa3c477814f88ae)))) (q (q (q (w 0x2654386896b05a2 0x234412885d71992 0x108a0aac2ed013e 0x251c4c68a8509fe) (w 0x115c6808a73186a 0x23d447788eb10ce 0x94408387c30bae 0x21e445581551412)) (q (w 0x27c4688d9d010e 0x239442e8f1f1012 0x56618c834c82af 0x55e44983b902ad) (w 0x3e140df816d1b65 0x332446088331012 0xe6c35583c510f2 0x1f0c35b805b0fce))) (q (q (w 0xd7c1ae83590df2 0xbb478382d5142e 0x20cc47488931156 0x21e412885d71992) (w 0x224c1dc81b390ba 0x10c401e426b82ae 0x8cc1ac8f06807b 0x22ac50b82f30736)) (q (w 0x1c34664883311d2 0xee417782d512d6 0x20cc449816d0d5a 0x1adc6b880f11182) (w 0x48c12882d50df2 0x1e7417781571f0a 0x33242eb885d04d6 0x3732179c80910f2)))))) (q (q (q (q (q (w 0x127c25988e7041a 0x3c1c50b8a09002a 0xbcc3f383b91156 0x224c4048f851bae) (w 0x3324460883311d2 0x1adc36285d711d6 0x1e7417782d50df2 0x217443c825104d6)) (q (w 0x13cc15b401582ae 0x16c406182790862 0xd5457b86fb0c92 0x26f436284b3095a) (w 0xb544b5876b0df2 0xf1400a415785de 0x113c63040159126 0x9ae4c684990936))) (q (q (w 0x320413cc38d0d41 0x164447784571896 0x27c46888e504d6 0x23b442e88eb010e) (w 0x23d478f8809002a 0x9e42be42b79126 0x9e622b85911896 0x9e44c68d2507f1)) (q (w 0x163435f88e684f3 0x28a2179ccc90b02 0x1f0c6eb830186be 0xc9640488791992) (w 0x32dc31384490efd 0xc946e288e71c32 0x11a413c88d105e6 0x1d543ba88ef11ca)))) (q (q (q (w 0x23a415b8c730e72 0x23ac66488c11066 0x3c7c404801511da 0x21746cc88ab05da) (w 0xc7a15bc89311ea 0x106c5df42f3820a 0x16c219fca7308ae 0x163447243638966)) (q (w 0xd8c47388f506df 0x31cc3aa879d0b02 0x202447482b71b3a 0xbb441988c11e3e) (w 0x366442e8cc91156 0x2db47578bd88703 0x189c549869d106a 0x2c7c2de849f0c92))) (q (q (w 0x23bc62288e5082a 0x1904475889311ea 0x1dd4192801511da 0x23a415b8d9d18e6) (w 0x20cc4608f1f1012 0x217466488ab05da 0x35c200ac3811b32 0x1f9c36781231aa2)) (q (w 0xe5c1d5867d0dba 0x23d43a286a30a8a 0x189c21683eb0e46 0x192432584f308de) (w 0x239c76684b306c6 0x1dd40a48381002a 0x367463983250eaa 0x22ac17682b70f3a))))) (q (q (q (q (w 0x224c78f88091b32 0x3324460883311d2 0xd5200ac85d10f2 0x31215bcecd002e) (w 0x5e296801710c6 0x23444eb815b0b79 0x56e475849f0956 0xf6325803d0189)) (q (w 0x239c01e836f02b5 0x92c6d986bb056e 0x3c1c03081230232 0x35c46c98949064a) (w 0x230441988091b3a 0x25ac36782ed10f2 0x1c443618a370e1a 0xd5c4ca8713137a))) (q (q (w 0x1e74664885d002a 0x275a01ec893078a 0x27c6eb88d1042e 0x21e412881b30696) (w 0x1c344f483cf11d6 0x217400a8357132a 0x3c7c404803d1992 0x16f477a88e482b7)) (q (w 0x126c24c840d13b2 0x381c04388d10986 0x33246eb8325070a 0xade40483cf11d6) (w 0x27641aac5611e8d 0x23b415b836f9b8a 0x1b3c17688eb02b6 0x541ab89950e1a)))) (q (q (q (w 0x3c7c01e8cc910ba 0x234413c88ee82b7 0x3544472872f1c56 0x6fc169812300c2) (w 0x23ac46088331452 0x1e1c4b586cf05da 0x26f43888a370e1a 0xfb466489950e26)) (q (w 0x234425f8aae84f3 0x239c13c8087013e 0xd5c44988790fce 0x3c7c404885d002a) (w 0x9e601e815b00b6 0x21e40d9815511c9 0x217400a8357079e 0x115c71588d082ab))) (q (q (w 0x1846a8857d0e5e 0x6fc169812302d2 0xbb446088331452 0x1c343c3896b0d9e) (w 0x1c4c4de8711146e 0x6ce4728cc9132a 0x21c04f833f11a1 0x282c4778c170366)) (q (w 0x16c3f3827911ca 0xd5c42e88eb10f2 0x239c0aa88ed002a 0xf478f880902b6) (w 0x115c477403d9126 0x239404388eb1902 0x381c0de88d102d2 0x202401e8dd7064a)))))))) (q (q (q (q (q (q (q (w 0x265438686cf1e3e 0xd5c42e8cc905da 0x23d44498d77002a 0xf625385b2802b) (w 0x16f4350866d13c9 0x5561208de680b7 0x5644983c30029 0x17d20adcddf1989)) (q (w 0x83468741b384e6 0x2764247842e84e7 0x309458885eb07f2 0x17f46da827b135a) (w 0x11cc1d283a9106a 0x18ac4758a810d3e 0x107c01a816284f3 0x123c4cc83250a12))) (q (q (w 0x17ac2388d9d07f2 0x26b41708c251622 0x36d413d82830502 0x9e4475823d0bfa) (w 0xade449801511e2 0x378c4738b790f39 0x16a41518fe30b02 0x23ac1d48c39188a)) (q (w 0xc96123862b0b8e 0x16a45e1830d1e9d 0x20d41d28673067f 0x23ac2388999064a) (w 0xc9622482470c56 0xe0617085ef12c9 0x195432888f31412 0x199c15b83251716)))) (q (q (q (w 0xee440488ab04f2 0x21746648621078a 0x18ac44985c70196 0x9e600a88f1048e) (w 0xade32a83810ca1 0x19bc4798a09067e 0x22ac4758cc9106a 0x1a7c35185050cce)) (q (w 0xc9600a88f10c56 0x36d413d8fe10bd5 0xee41c583250bfa 0x54478862b11d6) (w 0x378219fc893052e 0x18ac3518cc5128a 0x171c2fe89ad047a 0xe941924381848e))) (q (q (w 0x9e2192c893106a 0x171c12380cb067e 0x2aec358427991ea 0x134427e8c68867f) (w 0xe3c70a879d1786 0x2e5c35188ab072e 0x23ac66488931502 0x54478862b10ba)) (q (w 0x334c3ce4385851e 0x16442c68bc311ce 0x115c46883850b02 0x29e4315861d0892) (w 0x332447788f511ca 0x217400a88f111d6 0xc921c2c2790196 0x26b414b82850772))))) (q (q (q (q (w 0x23c447a8a791baa 0x224c13c80cb002a 0x193c6b74015870a 0x31243378cf108fa) (w 0x5600a88ee8197 0x31a13cc3c51bad 0x3542063c43f0442 0xc960df81c10246)) (q (w 0x32321c2c4490911 0x263c02e835d044e 0x222a1f5c25107b6 0x3647d2441f8b1a) (w 0x153478c40d9809a 0x15dc670857a8847 0x11be764848c8863 0x11de1d283a91cb1))) (q (q (w 0x2232256cf3b1159 0x2ae227ac8a306c2 0x15166d78dc506aa 0x15162a289d71209) (w 0x22ba2b3c3b91129 0x18dc518459d9cea 0xbb416845f58476 0xa8e4cc82a285a3)) (q (w 0x19f644a8d01113d 0x2252358c62d12b1 0x386235dc8a50b1a 0xe1431046b58d6a) (w 0x3854386828f0f0e 0x1d1635183971b12 0x12dc5058c4b1501 0x19404244bd897a)))) (q (q (q (w 0x12cc4fe81be8eff 0x314c11a479d811a 0x340422b8f050062 0x15c22647c395fe) (w 0x13410f47e78e56 0x282c04280e701ca 0x376a073c58d0b32 0x1cc4324483388ae)) (q (w 0x1b8e07e86e28e63 0x2c5a41ac5811e85 0x227c4268a8108ae 0x13f435083ab112a) (w 0x1ad635a8d8890bb 0x58a431cc6d0729 0x8246764879808e 0x77c53f8a689157))) (q (q (w 0x239e58b84d491a3 0x23a66ea82851359 0x1eec740836b12dd 0x19cc0888e4491d7) (w 0xbec4468bc912e2 0x26f43ca8021077a 0x1cc43b9808f013e 0x112444884a70c92)) (q (w 0x22542cc8a851302 0x18cc31382e11136 0x44644f862b1142 0x16640b888011752) (w 0x36c0414773912a 0x3b6c27f81b50362 0x166444f86330ee6 0x166435183f3112a)))))) (q (q (q (q (q (w 0x239c2de40db912a 0x166c62585030c56 0xfcc06d88971606 0x36e44a8599113e) (w 0x1dce44d85991885 0xb7a476ce571129 0x1eea479c0a704ba 0x3a440e981e11bf6)) (q (w 0x1da43ca88f30042 0x225c5a2880112e6 0x272c0b884490c32 0x239c5e48b1702d2) (w 0x140c2bd8a851122 0x13f4625866d0ce6 0xfcc44d88950b32 0x227c31588a10c66))) (q (q (w 0x1dcc06d88ed0d42 0x36e44a8599113e 0xfec20089831139 0x225c44884a7140e) (w 0x1854583889312e6 0x138c42e844908ae 0x3b6c2be84dd09f2 0x228444d88950b32)) (q (w 0x3aa339c89f0c56 0x1da426a87950082 0x18ac1f985ab0222 0x1eea088c891113e) (w 0x2c7c44988a311a2 0x44444b8acd15b6 0x115c2ba850b0a5a 0xfcc44d8599113e)))) (q (q (q (w 0x5c440089cb02d2 0x57a088c8950ce6 0x2c343dd8117008a 0x25cc44b81e7173e) (w 0x138c2e08b071126 0x4442bb84dd09f2 0x6840ce81a31002 0x19cc0b489cb02e2)) (q (w 0xe7c44a85990d2e 0x59c3dd40458766 0x199c4f5835706d6 0x3b8c62b41118a16) (w 0x4444cc88a109aa 0x226c3b487950082 0x22544c0889107e6 0x1060f385ab113e))) (q (q (w 0x1042968b4512e5 0x2a1422488a30b56 0x225a020c8951136 0x200475280411d7e) (w 0x5c40d0819d0346 0xe7c1cb81691396 0x16640228b530766 0x1061f9889b112a)) (q (w 0x1140208ea51db5 0x10606d88950b32 0xa2c144813702b9 0x1f9420e85eb0f76) (w 0x97459788710b8e 0x188440082a1078e 0x5c40d0819d080a 0x2bec22981691396))))) (q (q (q (q (w 0xecc02083f90c62 0x36c1cb83b5073e 0x226c44a8599113e 0xa842ba86208083) (w 0x21c40a183c70a56 0x3d2420987bb0fca 0xfb444d889f112a 0x1e44450404582d2)) (q (w 0x22647348e270fb2 0x3a7206dc891104a 0xb747e18f4f01c2 0x21c430f840105b2) (w 0x97c1e385c7113a 0x2f6430580db0042 0x1241f7889f112a 0x2004578889703ce))) (q (q (w 0x57c3dd41119122 0xd421a877104bb 0x112422b811107f6 0x114449840509d6) (w 0x5a41f7889f112a 0x2bc444b88010092 0x21c43f287ba808b 0x6740d180448223)) (q (w 0x272c0b881750342 0x227c0208255031e 0xe7c1cb88950b32 0x1f9443840458766) (w 0x3d241e3811082eb 0xfb444d800709d6 0x1f9412e411187de 0xf1c0d388710876)))) (q (q (q (w 0x228425387d9010e 0x317c02782fb1e9e 0x44411a810101f6 0x2f6430580db0042) (w 0xe5c1f783ed031e 0x22442248edb0766 0x227c022857d08ae 0x2bc444b81e70372)) (q (w 0xe7c44a85990082 0x5d61e38174809f 0x14b412d83710641 0x13743f28b9f10e2) (w 0x14461a8e0e8347 0x40444981a30f76 0x84088823509d2 0x6945ec860b01b6))) (q (q (w 0x226c0c7804f03a6 0xe5c02083ef07da 0x112476d83b3073e 0x1664022857d08ae) (w 0x13e0dc8895113e 0x13ac08080fb02c5 0x14461a837f1366 0x36e30583ef07da)) (q (w 0x1b3c18c8df10381 0x4641af870d151a 0x315a088c1df1b16 0x13ac45080ed1be2) (w 0x157c2a98c19112e 0x44443886e70a5a 0x182c06d87bb03be 0x223c44d889f17b2))))))) (q (q (q (q (q (q (w 0x25c20d1c3ef104a 0x1eec7408d9f137e 0x3d2427541a59146 0xfbc1f6889b104e) (w 0x63c0d1804e834f 0xecc1cf83970082 0x115c44884491db6 0x227c2cc80450afa)) (q (w 0x36c5ec404f912a 0xe20d1c3ef1136 0x309c6378f37027e 0x209c27580490826) (w 0x1261f783ed1136 0x21c41ab873b1769 0x3f643738691112e 0x129c7cb8d8884b7))) (q (q (w 0x306444b88a11daa 0x8412d852d0abe 0x182c3dd889f0796 0x2f6402484e91126) (w 0xe7c1d8839707de 0x15f422b889109ba 0x13c40081a3113e 0x1041d980451db6)) (q (w 0x7f2022c8950b32 0x129c475404982e2 0x115c04188910412 0x227c2be81b50362) (w 0x12440081e71146 0x23ac451404f912a 0x166402286a28347 0x45c76e4045912a)))) (q (q (q (w 0x7f63b48b350f2a 0x14b44b9813702c5 0x115c21d8b4884b7 0x7f408b889110f2) (w 0x11c44f8895166a 0x129c6d3889083fb 0x11c12d81fd093e 0x79c02781691396)) (q (w 0x124400889f0b56 0x2bc20fec89507da 0x17ac44e425d841a 0xd4019876d0882) (w 0x272c6d1825b1a42 0x19c0db82e101b2 0x223410583e10362 0x226c12e889703fa))) (q (q (w 0x189c44a859904aa 0x199c44f862b1142 0xcdc45180450d2e 0x1041f78677067a) (w 0x19f47d6889081b3 0x8406e80c90232 0xeec1de83e110e2 0x115c4a340dd83c2)) (q (w 0x6fc448808703fb 0x68c105ce4d094e 0x5a406e888d06d6 0x9540d88067036e) (w 0x228c44a8599113e 0x19e3dd81e11d02 0xdac0d181690415 0x3a04451889f009e))))) (q (q (q (q (w 0x12440087bb03c2 0x3ed2027c89507da 0x83c438879506ca 0x19c027888d0776) (w 0x18ac4508e8103c2 0x200419b88a30cce 0x1a5c33b833d0092 0x227c1f78255008a)) (q (w 0x22542cc804107da 0x3a52027c0d90f76 0x224444981170a5a 0x2b1c0de86831cce) (w 0x1c3c367895f171e 0xdac1ed81690e1a 0x20c44682f7036a 0x8440e982130f2a))) (q (q (w 0x1eec027889715e2 0xcf4024880101b2 0x9541f688a30cee 0x22542cc804107de) (w 0x199c44f862b1142 0x21c2027c0450d2e 0x1b9c44888010bb2 0x2bc456d805b03fe)) (q (w 0xfb444d88950b32 0xc5c1a440678c16 0x1f94368839d138a 0x209a06cc119037a) (w 0x15f4274861911e6 0x8406c81691db6 0x88c7d482ed05e2 0xd5c1bd8281111a)))) (q (q (q (w 0x22642cc818f0d22 0x9a431588a1104a 0x1b9c43881e10372 0x10045b1889c81bb) (w 0x224c20284030c2a 0x1eec30580dd0347 0x2f240338897094e 0x16641f782550cde)) (q (w 0x10434b804f112a 0x227c022862b1142 0x18542008ec081bb 0x10d444984050806) (w 0x129c06e81b58aa6 0x2f2403388970c16 0x16641f782550cde 0x228434b804f112a))) (q (q (w 0x10444f80450c56 0x309c79b40dd8f76 0x15f420289471396 0x6de1f783ed08ae) (w 0x3b6c0d884e90225 0x3ea417880d902d2 0x1a441ab837b111a 0x209444c8599031e)) (q (w 0x1b9c43881e104d2 0x166412a8bc90346 0x18ac45084a7112a 0x3740da87bb113e) (w 0x6dc44884a70c16 0x2f2403388971136 0x16641f782550cde 0x10434b804f112a)))))) (q (q (q (q (q (w 0x227c022862b1142 0x3cac76d40678f76 0x19c40081710092 0x1041f7825507da) (w 0x1a5c44a8599113e 0x126027866f008a 0x182c0248c3516b1 0x226c027866f1792)) (q (w 0x1664020825507da 0x2252024c89f112a 0x3d22027c0491b2a 0xd642fb406787da) (w 0xf641eb82f106c2 0x1cd43868b87166e 0x1b4c3678891146e 0x10145ad844908ae))) (q (q (w 0x4d443880671126 0x5a44e581a1033a 0xfbc412889b113e 0x79c1d98397084a) (w 0x22542cc825d112e 0x17a444e40d9873e 0x2be42f785f107f6 0x69a06ec4a71482)) (q (w 0x8406e897309d2 0x185445188910d6a 0x15f406d844908ae 0x225c0f380d91db6) (w 0xe5c1cf83b304ba 0x226c44a8599009e 0x18ac45086270082 0x161a06cc89f008a)))) (q (q (q (w 0x2d040d2866908d6 0x257c44788991d02 0x228c1b583d70e1e 0x328206ec7bb03be) (w 0x15343ca85bd05ee 0x37444b8af10422 0xdac1eb8711146e 0x10940c78b051146)) (q (w 0x21c206ec7bb03be 0x1b3c1e38ac70222 0xf64734870d0042 0x6e4412888f136e) (w 0x5d2088c89103be 0x44e412888f1be2 0x182c29686e710e1 0x1c3445185131b16))) (q (q (w 0x1b443678a7f0e7a 0x3b6c26e81130382 0x23cc11a89cb01da 0x44417082ed0042) (w 0x18644488f930f2a 0x224c2028d7308ae 0xe7c1d981df01ba 0x22542cc818f072e)) (q (w 0x2284313804107de 0x12444f80450c56 0x1a8406c87bb0372 0x12602488950b32) (w 0x4a206cc1ff15e1 0x74445183d506c2 0x1dd404380db0e2a 0x386439881d31daa))))) (q (q (q (q (w 0xf2c01082ed0d6a 0xecc06c8897094e 0x13c1cb83b1073e 0x3b6c22484571122) (w 0x12440081711932 0x114313862b1142 0x227c2cc889b0082 0x38dc7d54041912a)) (q (w 0x270a022c79f1016 0x31cc3aa4049851e 0x13e04f82ed0d7e 0x3661af81191451) (w 0x3761b08b091345 0x22541d283a91cf1 0xf0c44a4111920a 0x9f41a782628227))) (q (q (w 0x39b430f4129805e 0x18843448fc10926 0xa5c31986a30d3e 0x22540888e790706) (w 0x4d62b388ff120a 0x23f20bac1df10c9 0x3bb45728cb51756 0x240c66288f70c4e)) (q (w 0x5d43e2837f06de 0xe2440580b90182 0x8447d8895078a 0xc542b388ad010e) (w 0x2404003887b06ae 0x4d4140828919aa 0x44c094831f0016 0x4a647f89050656)))) (q (q (q (w 0x94471b8b2d11f9 0x4d643d8f07162a 0x74c77689df11ed 0x5d424187c5026a) (w 0x84482880b0182 0x159c45680870226 0x3354480413590f6 0x22541e08128833b)) (q (w 0x26dc1a18a168253 0x1e7c76688f68343 0x94a0d1c209041a 0x68c19685010b6e) (w 0x1d540ae81630a5a 0x241406c8c730f8a 0x21c41b88c311f2 0x300c405887b0252))) (q (q (w 0x2d8418f832f18da 0x22b41768025005a 0x68e08980210ace 0x2afa0bac35f02e9) (w 0x5760ae81610886 0x32d42788f5d11c9 0x240c2e383610bd6 0x191c2f7868d14ee)) (q (w 0x31cc41c82630eea 0x23ec0ae81d30346 0x4a441b88c311f2 0x21ec40581750f8a) (w 0xcbc11e8087062a 0x22b4326890105da 0xcb408980210ace 0x1a7c3188627063e))))))))) (q (q (q (q (q (q (q (w 0x23fc5b08c0318da 0x6b425641a3920a 0x240c1b08b1503a6 0x25a403480650d1e) (w 0x45c01681471072 0x241434f86310346 0x1f1409488fb11fe 0xc5443d880b02ea)) (q (w 0x300c0438567115a 0x2d8418f832f18da 0x58c066816080cb 0x240c1b08134819b) (w 0x3344cc8c351202 0x3e405c80c11f6e 0x1c005810501fe 0x202c0ba87c500ca))) (q (q (w 0x44c47d88ff120a 0xc542b388ad010e 0xf145b0887b0252 0x19644a8391112a) (w 0x8b41e08cd71c6d 0x5a408b8395053e 0x8447f89a71bb2 0x4a603280870226)) (q (w 0x4d63cf836f11ed 0x77c0f18eed0f8a 0x22b40d1c8fb120a 0x22520d2c80b0ace) (w 0x38a44db41298252 0xb466b8e371452 0x20dc47c818f1396 0x1a40c4887b010e)))) (q (q (q (w 0xf04094828f072a 0x202c03288950253 0x842b388ad05da 0x11320c4c1a50226) (w 0x234c24681a78946 0x127c21489d50812 0x20e4324864700da 0x94466b82ad11fa)) (q (w 0x21ec71b8291024e 0x1ca439783c10de2 0x3c40308d510d5a 0x45c00f86cf037e) (w 0x285c52e87e90e1a 0xe5c1d58d89136e 0x31cc39c87750312 0x225448282ed034a))) (q (q (w 0x8441b88c311f2 0x159c45680870226 0x1b4774401f9016 0x29741708db48313) (w 0x188430e828f0b8e 0xe5c08888e90312 0x22b404381130042 0x241447f862b0ace)) (q (w 0x2f0c25b80bc8313 0x37541708128817b 0x1a8c3268505017a 0x44c47d88950312) (w 0x202c0328567115a 0x23fc00f89010c56 0x6b200fc1a5120a 0xd8443d40bd82e6))))) (q (q (q (q (w 0x2f479d82b70782 0x19344818667067a 0x3d04069811119e2 0x33fc26283090192) (w 0x22b448288950c56 0x2c06080b90ace 0x23fc089801f000e 0x25a41478fb68193)) (q (w 0x23f44b58b3b05a6 0x265471b82510e1a 0x23fc4828a291e0e 0x1c00580c111f6) (w 0x21ec06c87c5003e 0x32448082ed1016 0x22b404381130042 0x155c06640d38ace))) (q (q (w 0x3f1a094c1171c6e 0x45c71b81290aae 0x3f461a80cc8253 0xa3c1ca8fb701ee) (w 0x6841cb81291bb2 0xd5c1b087c51206 0xf0443d80d301b2 0x23ec47f8905112a)) (q (w 0x2e44058065010e 0x7c003800b0182 0x22b4064890105da 0x19608980210ace) (w 0x1f14064c9d711ed 0x1940e981df1dda 0x7c003800b0182 0x44c47d89051016)))) (q (q (q (w 0x218200fc567115a 0x7a032c55b0ac2 0x240200fc895078a 0x1884313862b0c92) (w 0x23fc48284890892 0x129c1768fa881a7 0x197c332878e81ef 0x19944fd8bb48253)) (q (w 0x6265c88a8b0e1a 0xada0d2c3c51129 0x6d6678890306c2 0x12b477685a311ed) (w 0x10342d48498836f 0x179c2f586170c36 0x263c04f88fd11a6 0x23ec47f890505a6))) (q (q (w 0x202c00f81130042 0x3462104c28f034a 0x14b461a85af0b02 0x240c1b7869111ee) (w 0xf6c5c883610f8a 0x8447d88ff120a 0x26f42b388ad0226 0x82e4b5870d0df2)) (q (w 0x12b47768dbf11ed 0x3462106c8fb03a6 0x2b2c61a8d9708fe 0xd843e289030d22) (w 0x23ec47f83db1722 0x22b400f81130042 0x24140d28567041a 0x2b74348420f9202)))))) (q (q (q (q (q (w 0x23f2111c68d0cda 0x189c30a876f0bce 0x88c4818cc506c2 0x23ec7db84990936) (w 0x1ce43ba80d284a7 0x23e404f84a718e6 0x44c01088371186 0x159c45681a51016)) (q (w 0x37c6db820e84ab 0x9544698253093e 0x22b400f802111fe 0x8341058209019e) (w 0xc445548905034a 0xc3c142827b1202 0x37e17085670226 0x27c46984c304a5))) (q (q (w 0x23dc1b787c501b2 0x9ec105820901be 0x23fc554830f050a 0x202c00f802111f6) (w 0x69410682e1115a 0xc440678901120a 0x2aba067c1130ace 0x9bc43140df931a)) (q (w 0xfe406f8fc10016 0x187c28284730b8e 0x18cc62d8ddd0d3e 0x225418880cf052e) (w 0x44c47d88ff120a 0x33e43d8567003e 0x23ec7a08bc30369 0xc343be83f881bf)))) (q (q (q (w 0x118a0dac8e910aa 0x1d540da849f14ae 0x2414469809f18e6 0x230c47c88fb11fe) (w 0x202c0898021106e 0xb842b388ad034a 0x17842e341b58b02 0x12dc4d68f030936)) (q (w 0x141433380df036a 0x33c31586a30c9a 0x23fc4828895041a 0x22b40d2801f11f6) (w 0x234a067c87b0ace 0x2342f58489091e 0x1e7c24f85c70892 0x3d044748a790c42))) (q (q (w 0x8447f89050c56 0xa140d2880b0226 0xd841a440df84f6 0x49c28b89030cca) (w 0x234c433899f0446 0x175c2f583fb1afe 0x188430f84490b8e 0x8447d88ff120a)) (q (w 0x694405801f0226 0x11320dac567115a 0x128c079872f00c6 0x234c104c2b31afe) (w 0x17ac30a83fb0932 0x3a841b088fd0bce 0x1924346849f1206 0xc440da86270d2e))))) (q (q (q (q (w 0x23fc1c580df1202 0x44c01088371186 0xa041d2880b003e 0x27a4088827b050a) (w 0x28dc38689fb0f0e 0xeac79d83d90e22 0xb840d28895120a 0x33c2b388ad072e)) (q (w 0x23451640cf90f6 0x26cc0258e370f3e 0x39e206fc37f051a 0x374c11982a70242) (w 0xd341ac835d0632 0x239471b8d83145a 0x20dc46188f91366 0xddc62481b710f6))) (q (q (w 0x12c3cf41219cf2 0xdfc06f828d03c6 0x4866c38120836b 0x33c433786311add) (w 0x171c090420b86ee 0x41c3e282ed0bae 0x202c0678cd51202 0x44c0108251034a)) (q (w 0x23fc43d8567115a 0x37ba090c895120a 0x836128809f12a2 0x23ec0e98eed0191) (w 0x263461a8fda8193 0x1e7c107c49b10ce 0x234c0648a2d011a 0x38dc1a68663041a)))) (q (q (q (w 0x4841bf89b311ca 0x240417681070f8a 0x7c47d88ff19aa 0x159c45681a51016) (w 0x44c0108251019e 0x2f1a090c90510f6 0x114421e82a3186a 0x175c47d849d0936)) (q (w 0xd7c1a5420d8906 0xf4c0e042538232 0x1d7c35c86d705aa 0xd341a586630bb6) (w 0x155c294425584a2 0x95408b8e3704b7 0x1f1410688d3013e 0x241409085ef04a6))) (q (q (w 0x694405801f11fe 0x841288567115a 0x1f12090c87b0226 0x45c71b811904b6) (w 0x95643d81a51016 0x82c107837f1cf1 0x234106879f1b0e 0x3bb470381c111a6)) (q (w 0x23fc482889511ee 0x7c089802111f6 0x171c2b381a51016 0x48438286b70bae) (w 0x78c7c5420d84aa 0x23ec1b7820c84b7 0x95412d879f120a 0x22b409087050d6e))))))) (q (q (q (q (q (q (w 0x840d2880b0ace 0x38f4469420d8226 0x41c703825d9202 0x1e7c10687c503be) (w 0x1c1435b825504b6 0x202c47f89050242 0x33c2b388ad034a 0x21ec089802104a2)) (q (w 0x381c4ca825c8243 0x364c3cf88ff120a 0x69440581130042 0x2402106c567115a) (w 0x1a8c765862719d2 0x3bb40db83ab11ee 0x1adc386820d095a 0x1c0c38289e9146e))) (q (q (w 0x23fc48288950696 0x94406781a511f6 0x22b41b081130042 0x4d2106c87b0ace) (w 0x95647d81e31dda 0xbac04689e1070d 0x17bc2f8819c84b7 0x132c67f8b82833b)) (q (w 0x310212ec62b1baa 0x2f4429f853b08da 0xbb44b0876f1e0e 0x2dbc47b825d1202) (w 0x45c41b88c311f2 0x9441b0825b0f3e 0x4643e28255033a 0x484481820d1c6e)))) (q (q (q (w 0x23fc48285d70b8e 0x69440581130042 0x33c43d8567115a 0x2dfc2998e308243) (w 0x28446a887a2833b 0x38b419285850132 0xeac21686cf0fd2 0x26547d48bd10e1a)) (q (w 0xbb441b88c311f2 0x312473c420d89e6 0xd843e2890316da 0x1604622820d06be) (w 0x8447f8905112a 0x3bb4456880b0226 0x8362968567034a 0xd841ae842d1f11))) (q (q (w 0xf6c6c4864b06b2 0x1d543a78715146e 0x23f441b820d0b62 0x44c01088ad05da) (w 0x8362b381a51dda 0x129c12ec49b11a5 0x240a12fc01f093e 0x1f143cf88d3041e)) (q (w 0x23404f835706c2 0x1c5463983db1722 0x16cc51187550bde 0x2414776825f041a) (w 0x230c47c88fb11fe 0x694405801f106e 0x842b388ad05da 0x83643d81210226))))) (q (q (q (q (w 0x240c33381a113d5 0x166c314869d072e 0x126c2dd89e50b72 0xdbc3cf808d13ae) (w 0x15545f5420f91f6 0x1d1414789d9008a 0x17bc10788d301a6 0x1dd4324864b0c4e)) (q (w 0x1e7c0468c730e72 0x23e447d890506de 0x202c00f88371186 0x22b417688ff034a) (w 0x23f408980210ace 0x83447b887b0242 0x1e7c4d088d2808b 0xd7c06c8d93013e))) (q (q (w 0x7c02287c50232 0xbb443d81a51016 0x44c0108567115a 0x972022c20d11ee) (w 0xdbc3e240d3803e 0x27c25580d90f3e 0x2414022849f01a6 0xbb40d2880b11f6)) (q (w 0x44c0108567115a 0x11610688f710f6 0x6dc3e28dc50f3d 0x23ec48281df03c6) (w 0x159c45681a51016 0x5a107c20d11ee 0x1e7c2ff86bd13b2 0xdbc36185eb0db2)))) (q (q (q (w 0x92412583590552 0x26dc6ec87c50da6 0x3643608a2d1452 0x20dc47c88fb120a) (w 0x22b417681a51016 0x5e08980210ace 0x1e7c46984c301a5 0x44c010808d013e)) (q (w 0x37aa069c1a51016 0x239471b8a29002e 0x11443d81a51016 0x159c45682ed041e) (w 0x23dc06981130042 0x5e09088fd041a 0x276427e8a7d0db9 0x14845f4879f022e))) (q (q (w 0x5c1b7852917d6 0x14b406980d90f8a 0x83447b820f008a 0x8447d890505da) (w 0x22b40d2880b0226 0x48447e887b0ace 0x36d408885a8802f 0x24043158dd51e9e)) (q (w 0x241409088fd002e 0x5e06788fb11fe 0x36d42e38c2f09ad 0x37547a785a90222) (w 0x23ec47f89050c56 0x1a4a022c017019e 0x30d41fc866d06fe 0x289c7db85ef1206)))))) (q (q (q (q (q (w 0xa3c3ab88d30bba 0x285c09c870d013e 0xeac0888f3b1b12 0x23fc4828895072e) (w 0xbb400b83fb11f6 0x8412881070f8a 0x24040d2880b0226 0x21ec2b388ad008a)) (q (w 0x33141b08e0481a7 0x15745e241119206 0x23ec0648111105a 0x8f447e85c71202) (w 0x6d43af80888193 0x95401b8c730222 0x3244698421013e 0x23e447f8905047a))) (q (q (w 0xfec06788371186 0x41c3e282ed002e 0x202c089802104a2 0x22b40228901034a) (w 0x23f4069887b0ace 0x2266c38e78806f 0x289c3af825512b5 0x5c1fd890506c2)) (q (w 0x94408387c505da 0x69440581130042 0x159c45680451202 0x182c4d940c990f6) (w 0x382c044803706fe 0x23fc48288950aae 0x94408387c50b8e 0x69440581130042)))) (q (q (q (w 0x159c45680451202 0x23f4064890310f6 0x99c06f808881a7 0x225421b840f0416) (w 0x33c47d88ff120a 0x41c3e285c7002e 0x364446980c91206 0x23f412880d31c6e)) (q (w 0x11448082ed10f6 0x44c0108567115a 0x222069c1a51016 0x225401b860f0416) (w 0x171c47d88ff120a 0x8412881070f8a 0x24040d2880b0226 0x21ec2b388ad008a))) (q (q (w 0xde47e80c91206 0x74c0f180e90f3d 0xdc219843901a6 0x22b40d2880b003e) (w 0xde00b80cf0ace 0x1c343c382091f41 0x2dfa064c2ed07b6 0x105c4cf8e3718ca)) (q (w 0x27a44fd80c911a6 0x20dc46183db0e1a 0xfec43d81a51016 0x11448082ed002e) (w 0x44c0108567115a 0x202a064c0370bae 0x159c45681a50346 0x129c2558134819f))))) (q (q (w 0x27c63987391f42 0x230c47c88fb120a 0xfec0d2880b106e 0x11448082ed002e) (w 0xd7c3e281130042 0x159c45680cf0192 0x311473c40d390f6 0x158c4ec8e0b16da)) (q (w 0x23ec47f8905112a 0xd84481835f0f8a 0x159c45680cf0192 0x34c469840d10f6) (w 0x6fc017006e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,19948530528354027813552134),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,14362787926),(11,14631354550),(12,103375480398456633684475911),(14,827042477460455760500823244872),(15,1785999),(16,1425454),(27,15436824758),(30,12987016787981637378080),(32,139100704448650),(34,16175022262),(36,51684530623402246461054990),(39,153824247165833033334017361607349995044895),(41,114910240563337),(42,62871485144761566481203340),(44,589385676195802809921743210661550512922638),(45,626472923923402158253572481212),(46,11143175519600959127590),(47,1139547609419415733),(50,76473708734157127096672409),(51,1026938926030594183),(56,1117019163707097185),(57,8634062632473886818475),(58,549912921612689062071761653171611609776142),(59,203543699298603833271004418297796624095009789440016390),(60,1121528814205796553),(68,76473229078273313893417128),(69,673463562802440916150167601159),(85,1067478470241165512),(91,1121523315976560841),(94,56826413324833400558870668),(95,1121516168412782793),(99,304927730919790497906926357888542570594448),(100,119858981699616),(101,5132066196709629925988871207002265),(102,65288783350142316842197135),(103,1785889),(104,16711983320),(105,14631223375),(107,75264192533143952200892568),(108,19647073926776208520060942),(109,9187505485434364174489),(110,36572404367797585294180384),(111,15101280438),(115,23112537226093539078874450393362455304819704971402),(119,16617236399593237087901235419493253126),(121,279798327561762288056119066655),(122,534854176828936409132123234440),(123,5131915129334377348525698933186592),(129,16107626608),(131,34154552728566677006180377),(133,64383048328715367900954771),(148,544983387359043609),(149,68915413320603656676008073),(151,626468994619191868047584755868),(152,76473745654660274002067534),(156,19647258394225192691089440),(160,76473708756678421285077164),(167,1058472370967797930),(168,70125667467947568205463687),(170,9335174029561348718773),(171,153824247165768652291024141555170449432590),(172,1396146123604934675),(173,1139547061005811897),(174,564567458592767445992035500180),(183,14206428078128464511811598),(186,2398324455051618361358),(196,2292152471876795022750956793307158),(206,931024605758175063319261929503),(208,1318505194271295110744755803512846),(210,1786015),(211,12175360039941720072202),(213,121508719665298),(217,2271889873848535090615370587144226),(219,9335047916674335621153),(221,299598114081900267279946555406),(226,16443482301),(230,1058470171944280203),(251,1008911879848984609),(254,1058466322848489614),(259,9335174030106943537182),(261,626472924181688104878997938329),(273,76473745614134474224230584),(277,91819019944070),(278,94018043199622),(279,98416089710726),(280,124804368777350),(281,14905419600110310195234),(282,92918531571846),(283,95117554827398),(284,99515601338502),(291,1917155),(294,2089335797133173826439968242941962),(297,11437274089914821238809),(299,10847144907794660253702),(300,737901123225207328692987297831),(301,19647110815764054913835025),(304,1044962120432017583),(305,819750800968704134),(306,1035927981531660455),(309,69823878784447326914224270),(311,129757607059595),(313,1085492869622636697),(314,8523382168583599734931),(316,963873136809541655),(319,8523413684433464967302),(328,163830185680906),(336,837765199746654346),(337,626472924403062544563535609934),(338,1053937981860438154),(341,24846642993039092099235815724867576661325478240270),(344,9335137998014275797193),(345,8377647825138995449960361045000223),(347,596758433233301089616807788576),(348,76472970792323388858949779),(353,515044717463179285298995609736),(354,1121528813870252205),(356,9335174030109896605774),(357,130302598029450),(360,11142342363015744405542),(377,116010692018355),(384,160948829608150700196339302414),(385,139104932995265),(393,1013430876934234267),(399,100067639189650),(402,8296213649545309759541139105619982),(404,127243722429311588778786836),(406,139102986346675),(408,35561128819850426973691768547032842246),(412,4949452703104951727475511396483206),(415,71032804604059206840443037),(425,69823436044573509705842871),(426,123708548259985),(429,123617129618052973334986786),(433,12987016787981905428497),(438,9335151504965135564988),(439,1139536065151049873),(448,9335137994166790226089),(450,1504313881341321230),(451,11806208971939372072977),(462,30225396227354094496661532),(473,139100905865373),(501,435611610104977910638374690750139797438496),(506,614091105900292572028834799814),(514,990912328907784394),(515,36574286124867380446691360),(516,12027736550504451858438),(522,1058469622188785869),(527,1013431426891563062),(529,76473708734155477493686487),(535,1008923428546789520),(536,66499000698567076326113426),(550,181424519471114),(554,990912328303599755),(560,70730241085243671794827402),(564,1139539913039519931),(567,100953275899578734174461966),(571,9335133469124001595504),(576,134700644655253),(587,5132014196578408406846446394024075),(594,1085494517749383337),(603,1085492868750647503),(605,1013430876934627529),(606,76473450479740094760231119),(619,8707921672962785812686),(620,1080981022584717456),(632,7416487435122425118868),(634,1116998273186865207),(635,1139543210836074669),(647,123616834470152191827386402),(674,8412728721337906045073),(684,9187505493132153921738),(691,1786049),(700,8302021236950171861131),(713,11437508292489815449622),(718,8265006119717513207839),(724,9335115476167445512380),(739,1884387),(740,119861197545673),(744,16175112400),(748,557129238669591922964911546399),(762,9335169526511208628397),(763,297137347494716231541116469282),(774,1117024664621465768),(776,1117020816129196200),(777,1117024664621220008),(785,8670987648569556943002),(788,1139547610493419733),(796,76473450479740094089068732),(797,1139531665762648237),(798,1080994218401956012),(799,1135039063399170220),(806,1139544862318485692),(813,113652235457524654890483750),(814,8892357587952868163744),(826,1139547061341356205),(827,136355885252788),(828,138554908508340),(835,76473745654662473696542925),(851,14351864145614343323654),(852,4464580488031405129753),(853,14315123789751604543522),(854,14942159955973048975366),(855,15089733908562725388294),(856,616566986015747811328042590413),(857,1508763056686546982),(858,279807093454649707523289243680),(859,3514655),(860,3547439),(861,15101305018),(863,12987016787981905813536),(864,10551929453568162258958),(865,3481873),(866,3514641),(867,3547409),(868,3449113),(869,3547417),(870,6493907013966452818001),(871,3383583),(874,1121530462063755417),(875,3547423),(877,14647165183078376472610),(878,2398346971400487747601),(879,14499591248083033849922),(880,3187015),(881,120960977133715),(882,3186983),(883,1121523865061089449),(884,9335174016365330169934),(885,3350823),(886,3186987),(889,542278793642921171429886263318),(891,3481903),(893,34155991687194967395319822),(894,14647165200672710262850),(895,1589801458478759958),(896,299601136580997818180438376462),(899,3547447),(900,623997044287575777869322453192),(901,80273610948675),(906,3547457),(907,14942313105852063088706),(908,9335174030110903435477),(909,711649014735487006),(910,1035908187906162790),(911,1080944184179867760),(912,702641815480746012),(913,15052993570294320398402),(914,1116991675178483832),(917,3187019),(921,7600923336362504347663),(922,3481935),(923,3514703),(926,3449175),(928,9335174030111171870889),(930,2821365533219031979407115230928592283971493902),(931,76171182131347189529133243),(932,128652659474566),(936,34156139369260889183739936),(937,8892357587952868188320),(939,3383655),(940,2941263),(941,31435871654542306642878486),(944,8296213655892576140887563882962958),(945,297137346941367964621597106216),(946,8265069165717538734161),(955,127008761258150),(956,849303339624973870246088081440),(957,1896081971361808440),(959,918828892453724301),(961,13872496542763753201720),(962,1445717610041311280),(963,3383631),(965,702640711069343775),(974,2292179709579346624818027962777617),(977,529526884168629542562048714466003387629583),(981,9150404794861318774800),(983,864778000343957537),(986,684627416971264024),(987,936862535436583047),(993,8670960626971994349737),(1003,711654512695713825),(1004,24181431311140196295327758),(1005,1013430327044595917),(1010,2398346975798534291481),(1011,213864340357195),(1018,9150404801458388541468),(1021,23879015370781403396653070),(1022,9335137965575863779358),(1038,76473450479742294387597524),(1039,8154447287659701821638),(1041,819735405792378934),(1043,102264380407942),(1045,864771402066083904),(1046,76473229087284912872612040),(1048,927821796849270862),(1049,8670996659618042208395),(1050,547203653097566359689537773593),(1053,1008886590141939808),(1054,76473561187221736735260878),(1056,76473450448211049077776560),(1058,9335151511563212128460),(1060,819750800968704143),(1062,8412701696994047139994),(1064,138550546104488),(1067,1026942225639629000),(1069,34155991687204313848209440),(1071,76473745668182069678473425),(1072,76473708734157127096631496),(1074,16926990841650492131713038),(1075,1058459725644046478),(1076,9335137988668561154249),(1077,9187564043225576104141),(1078,1058460275534569670),(1079,72846340947973834312122568),(1084,65289410679054060817121415),(1109,65289410557456870878118033),(1139,594276508710496062912792690845),(1140,1139543212648169641),(1145,6494042137350382952583),(1162,125908511481958),(1168,8523413693231168536710),(1170,11179235868758369755168),(1181,8264925050529462878257),(1182,200118431744044),(1183,1085485721589465289),(1184,1080969473349263407),(1185,12322934001327489499206),(1186,125359158403281),(1187,113813011112078),(1188,11142342353119804121105),(1189,2629919),(1190,8560329705974331482318),(1191,62871780463815627174445190),(1193,9150621011627119288416),(1194,9150593972441799458873),(1195,6420237140058287759494),(1198,1292568830941724704),(1199,3449209),(1201,1445722008624889912),(1203,9150593986187708997784),(1204,1026940026482163865),(1205,3383599),(1209,1117015867253014617),(1210,2892063),(1211,279803768724178316658479456278),(1213,1585388571379499040),(1214,8855148803293056737310),(1215,3481959),(1216,1058466873409683663),(1218,9187577554574280925337),(1219,1026940026280878283),(1220,8412692695292820635790),(1221,64987400553562886739443847),(1222,1026937277300465809),(1223,11142297321521979711530),(1224,32946918275615548856664098),(1225,3023151),(1226,11806425149669892284448),(1227,188030850195478),(1228,9335137998015148269772),(1229,1040450275608043655),(1230,1008911880251637793),(1231,981898531575742550),(1233,11437526296992653131814),(1234,118211527385238),(1235,14508844018487257410519054),(1236,10551974489564368805902),(1237,121508920557632),(1238,1139543212648366288),(1239,8523422700980246069390),(1240,8412728728488691105946),(1241,1121523864993988761),(1242,1139543212648317130),(1243,19647258394216945615552526),(1244,1589806406348177440),(1246,3514721),(1247,2892097),(1248,1085491219751575712),(1249,24181431311148993462222862),(1250,3449143),(1251,1292586425543950368),(1252,66196326350660617758793871),(1254,138548264124550),(1255,120410617782426),(1256,8412728729038447321295),(1257,9335079445721628926112),(1258,1040449725382910154),(1260,1139536065151606984),(1262,9150512907648506642489),(1265,12618117929806504124441),(1266,1026944424327389391),(1267,8301989711202151415872),(1268,3383607),(1269,36574286084320138514333728),(1270,240186664156269352916145717279),(1271,13577312604387119996945),(1272,1292563332980850710),(1273,195611453197918226425913270294),(1274,16980418780),(1275,1292580927314640918),(1276,132506721067057),(1277,3383639),(1278,1292595222710714416),(1279,2547999),(1280,68917073721255861844885649),(1281,7896026205551691227270),(1282,1950085030084919310),(1285,1139536064883155144),(1286,9150593984536427307062),(1287,2892119),(1288,14315123807345938333762),(1289,16980418748),(1290,986407080079843475),(1291,19647258394225192422604814),(1292,2892111),(1293,1135044010932306022),(1294,1139543210634641553),(1295,2744607),(1296,26599578080260235488075790),(1297,34155991763778153507848224),(1298,990912328639307915),(1299,13208413754460270542886),(1300,19647110820264355939139598),(1301,116560246309013),(1302,14508844000472858901004302),(1303,72846304000435343800713398),(1305,16711983288),(1306,132505715417264),(1307,3481969),(1308,123708816728209),(1309,9335174030110500806872),(1310,129206173802669),(1311,1135039063399211180),(1312,34156139369260888915304480),(1314,34156139369243293977493518),(1315,1116998273120780461),(1316,8634062630277010899082),(1317,7084382987553988771984),(1318,34156139261156903524630560),(1319,68916704763853643288092822),(1320,968387732895285383),(1321,65289669010057027776749704),(1322,16624574905800796888285198),(1323,1085492869623087313),(1324,129207784546474),(1325,13872496542762679066649),(1326,19647258394225192691040270),(1327,1116976274834137143),(1328,1135044011470029001),(1329,120960977158219),(1330,990912328639144095),(1331,972895731106103367),(1333,13872496542762075086873),(1334,13208332681418425950255),(1335,139104597278829),(1336,129207784136843),(1337,1058466322848465038),(1338,72846488503903778604712080),(1340,1139543212648317098),(1341,564565645204038024048273440904),(1343,710654055225011278907630157849),(1344,1139544862318485724),(1345,7084261359569871495198),(1346,9335079442422691348680),(1347,986406529451647123),(1348,136355885293748),(1349,279794095952431733781381193750),(1351,9335137992516986142927),(1352,990912328639144083),(1353,139104060407989),(1354,134704537428114),(1355,1085481323139809415),(1356,139102986403949),(1357,139102985756733),(1358,1085497268072218825),(1359,71635164107590728847581198),(1360,1080977169931051089),(1361,1085491220020134095),(1362,1058466323049865370),(1363,1080959577744744497),(1364,8855301948225745174700),(1365,3023191),(1366,1116998270905163831),(1368,3449191),(1369,1040449725315760270),(1370,1058469622188712090),(1371,114363102093451),(1373,1026942225773822109),(1374,116009685147786),(1376,981902929555538066),(1377,972895731106144403),(1378,118211594494102),(1379,10551929440923711389721),(1380,74962293209726508034818248),(1381,1139536064614637756),(1382,1026944424662982860),(1383,7084401006900703273116),(1384,981902930159517831),(1385,1013430876397363357),(1386,8080646800015419990166),(1387,564568668109027016408521334934),(1388,8412701705241055789210),(1389,1121521666642092236),(1391,1085481323207401670),(1392,1026944424931451080),(1393,13872496542762007986201),(1395,121510666330258),(1396,702645114417717281),(1397,833261599850815622),(1399,123709555318944),(1400,123709823721632),(1401,139104060383445),(1402,29319845722916825407553568),(1405,1139539913039519898),(1406,8412683683694915035271),(1407,1058466322915647686),(1408,12986944727638752886809),(1409,1139544861244612796),(1411,136905573990569),(1413,6715263390866586460175),(1415,1013430876196315281),(1416,127007620407462),(1417,8634067138824709456076),(1418,16926990841650492131688462),(1420,8892389116998885998797),(1421,1121528813870252208),(1422,29319698144468883111936022),(1423,1026944424662892697),(1424,710650428004830577800832614425),(1425,1292586425275514912),(1426,29319698112917294823981070),(1427,34156139261156903793066016),(1428,564565645462391544464620978314),(1429,711654513233231905),(1431,1139539913509396685),(1432,1292563883072307222),(1433,26599578134303431016497166),(1434,29319698112917294823981078),(1435,13577312604388730871887),(1436,12987052816778052313120),(1438,972895730904776839),(1439,8892393620597372199057),(1440,4464548965583463874585),(1441,1062978719843852475),(1442,118761685926023),(1443,113813011087441),(1444,114363102478471),(1445,1139531665762771132),(1446,123709823778849),(1447,569521335145023207765188395208),(1448,1139547061341618381),(1449,76473745632148873740386504),(1450,13577312604388260962352),(1451,1121520017039089872),(1452,1121523865060974745),(1453,10551929453568162258970),(1454,130307229155533),(1455,626472924366164552817562976456),(1458,10551893420373029634070),(1459,10551749296938616569873),(1460,9298240006267967611082),(1461,10551785325185745502233),(1462,1121523315305160857),(1463,1013428126947156118),(1464,66196621656182437750923407),(1465,1116992773347090489),(1466,1040450275608092807),(1467,29319845686895725909377038),(1468,3579082724901046706193),(1469,1121523865061171353),(1470,1058466323049701515),(1471,11437373169657520209951),(1472,8080624277618901082254),(1474,8670983144970466771151),(1475,100949475365906288218857546),(1476,1040450275608510671),(1477,1121528814205984976),(1478,596758433233301074223644999712),(1479,10551893412126692425745),(1480,96718234826095207838384153),(1481,8412701700842472407194),(1482,1067481768171782315),(1484,1135030261868929055),(1485,120960976576539),(1486,1139544862318100653),(1488,990912328907743437),(1489,8670987639222433071242),(1490,8412683685340961161351),(1491,1058466873409265803),(1494,1139544860908806301),(1495,1058466323519676623),(1496,76171182131347190535807180),(1497,118761685827607),(1499,6774572421017909044438524787998786),(1500,1040450275608019079),(1501,76473450479738995181469900),(1502,710654055225011279457386168352),(1504,990912328102273183),(1505,1085492868750647441),(1506,9335174029561080512725),(1508,102266662387880),(1509,75264524628593670587252920),(1510,299608089085079236366292959257),(1511,75264524642109967228846280),(1513,986407080080089238),(1514,1139543212648267957),(1515,136355885252797),(1516,1139547061006074068),(1517,1062978719844114637),(1518,1139547610493149365),(1519,972895731106177177),(1520,1139536064882999453),(1521,1445681871819456526),(1522,1139547061006074073),(1523,10588822942266880737311),(1524,981903480452710598),(1526,1085494518957662409),(1527,70730278001254219290099916),(1528,132506990485703),(1529,132506990485680),(1530,74054676273597726984421512),(1531,1441249191900151840),(1532,1085495067505336465),(1533,76473450488742895968469198),(1534,130305953980587),(1535,9335169526511544533204),(1536,1085496717980950733),(1538,61146942257473754413815136910865662018),(1539,118761685434439),(1540,29319845686869884500394006),(1541,9298280537015480721624),(1542,1531950),(1543,136123914217833424300824916365043906568202),(1544,851282595832750218),(1545,1026944424931295389),(1546,1139544861244612669),(1547,1058466873409495179),(1548,1139543212648243401),(1549,1396180209673625622),(1550,70126220951324129169359015),(1552,76473708761182573084483798),(1553,9187523510829668040878),(1555,1121521666105204940),(1556,74055340518534861861535948),(1557,819754099772031030),(1558,1040450275608289415),(1560,75264524642109967430238414),(1561,1139540462862295197),(1562,1121521666105114777),(1563,76171514199764864455123160),(1564,1139547060938694829),(1566,1040445877025063113),(1567,9039958559391462629582),(1570,1139539913106481325),(1571,1139544860908806325),(1572,1139547609687875765),(1573,1103511116020621519),(1574,932356186829086859),(1575,129206643695786),(1576,100059853537310),(1577,120960977551507),(1578,106115086336030),(1579,34155733468823776722681870),(1581,139102986313901),(1582,411078048925822023393198867443441444667426),(1585,1008893188419747873),(1587,968388282986668167),(1588,9335079442422691332250),(1589,76473302842714567560478874),(1590,134702389682322),(1591,972895730300936330),(1592,98416425255046),(1593,71946493676246668789299004826024402958),(1594,981902926938300554),(1595,1080966174814380079),(1596,67707557569739948162424879),(1597,8412701704141543784598),(1598,1040450824827379878),(1599,1040455773166624934),(1600,8412701699742960402574),(1601,69823804979453883109982342),(1602,1058470171944542378),(1603,129206173147179),(1604,129204025663563),(1605,963853886832238615),(1606,11031603344631304355874),(1607,128107534688406),(1608,1445686270402904102),(1609,127008760782983),(1610,128658363768967),(1611,69823878784448976383066262),(1613,16913186955),(1614,986405979695562898),(1615,1116998272919207993),(1617,8486511180284925698087),(1618,1139531116543705242),(1619,1121528813870399654),(1620,711647911263723535),(1621,927828394320977935),(1622,13577312602188029493265),(1623,12617969311018801094687),(1624,8892398125847945208020),(1625,1085496717980573866),(1626,26296202859679909463449614),(1627,12322934001327489499150),(1628,7600923311624432263215),(1629,911186135677808726171221499951),(1630,837756402579759239),(1631,14832787611),(1632,810742502202261534),(1633,1121514518809747640),(1634,1139547061005811892),(1635,864790096045736000),(1637,8486466157489234174016),(1638,65289410570967669760229511),(1639,1139539913509019818),(1640,1139539913509036205),(1641,29319845682389375690997777),(1644,7600878270131204579382),(1645,435806883542358030672054009992),(1646,9335151511563211866284),(1647,65289927304997658451706002),(1649,1026944424327389329),(1650,129207381500043),(1651,13577348635934797389872),(1652,111225640025577860217970735),(1653,8892141388778314014750),(1655,1121528814205984944),(1656,1139547610761617589),(1657,8892357587952868196564),(1659,990912328639144093),(1660,8782716688776668839248514517295126),(1661,255041945181199821217651351566),(1663,1085497266461343889),(1664,1058466322915647630),(1665,1116994972370542679),(1666,1117015867252736089),(1667,8597218685024632193230),(1668,5829855740962542395422),(1669,70730278001254219290124494),(1670,1053965472469549145),(1672,8670996655768945770638),(1673,1008911880251736097),(1674,1499166),(1675,111230510303786039700488240),(1677,8855364996965891448886),(1678,8412728727934975844506),(1679,8412728725739174199456),(1681,7600878300365559554063),(1683,9335156008563756302517),(1684,12953501750),(1685,108202698242195238399959087),(1686,8412728729038447386839),(1687,1013430876397363345),(1688,1581110),(1689,981899631557959818),(1690,16175112368),(1691,1135033563759697991),(1692,7084252339176946802713),(1693,9150666051479267508390),(1694,1135043460975173737),(1695,76473708761182573218447534),(1696,9150296691430516383774),(1697,9298240006267967209642),(1698,6715326496793754263686),(1699,1139540463198101692),(1700,8412728729038313152669),(1701,124806650757288),(1702,1026919682631073959),(1703,9298280541963484332243),(1704,123615100178952994481725446),(1705,990912328102273181),(1706,8412710711340798935190),(1707,9335137994166656237728),(1708,136903225057464),(1709,8855148803289835233310),(1710,5829869268256850755614),(1711,8486430102296889712670),(1712,810742502202212376),(1713,128654941454504),(1714,1026919682631098536),(1715,927840490828922958),(1716,8486430115490425069607),(1718,75264524642109965081100456),(1722,963870386016215063),(1724,1008893188151312417),(1725,810742502202146832),(1726,9150620988537844391975),(1727,12322780866295170981919),(1728,100949106358957323512569887),(1729,11437373169657520111647),(1730,3367548648892260790728930442054176270729756678),(1731,1139539913509134509),(1732,11806425149670160719904),(1733,11806208974138932191257),(1734,968367938397724810),(1735,8265069139324829949967),(1736,23878056036510077672480790),(1737,2398328957001978265617),(1739,4868293345967603203088656224075916),(1741,12322888959833724805134),(1744,1058470171944239243),(1746,1058466873409659027),(1747,1058466322915647623),(1748,1121530463808970936),(1749,1062978719374221482),(1750,1085496717511073962),(1752,68009641239055374371422353),(1753,117570471175457090184601610),(1754,9335137998015349260457),(1755,794833976715789493584905240608),(1756,72846193333485549387391183),(1757,76473708702630280034517145),(1758,8412728728488490205391),(1759,9335079445719749492893),(1760,9187577559522083152025),(1761,1139531666568159420),(1762,1026944424863801489),(1763,9335174030110232223920),(1764,1121528814205984849),(1765,1085489020795486384),(1766,9187505493131415257245),(1768,1085497268072161446),(1769,122406174417886809864421391),(1770,1139543212648169648),(1771,963870386419859479),(1772,14508844018487257410486286),(1775,139104060121269),(1776,9335174030110903435433),(1777,1085497268072161425),(1778,1085494517279621265),(1780,9187505493132220924064),(1782,127558852329543),(1784,195614474737631948811117150223),(1785,15237406969485557424159),(1786,1121515067961442473),(1787,5132066196407472442726687203328169),(1788,3579060206902842753046),(1790,1085495067505139857),(1791,1121528812259319953),(1793,91282459710525253729247246),(1795,10551893420373096783894),(1796,86441406191725022686732313),(1797,1139547609419391129),(1798,1012654901145611788609271324687),(1800,75263602025642968384438417),(1801,67132504457827065467285634022837059613),(1803,12617969311016989122591),(1804,111225344855148633803726895),(1805,1062978719373934731),(1806,9335137998015349203089),(1807,279807093454708262015361998880),(1808,747778050492341194612722188326),(1809,139104395731117),(1810,279803768724178326555694850080),(1814,123314123386407213708361757),(1815,136904768684089),(1816,1693419986250825779),(1817,1085497268139008167),(1818,1121528813870317752),(1819,981902378725007383),(1821,75264155639664602150125704),(1823,96723363809083132045811744),(1828,702640713217089569),(1829,8154420235271450837128),(1831,11843318655411913613344),(1833,9150512902143969075257),(1834,74960116241692341310070841),(1836,1080962878159519856),(1837,2028456387020017684960776139390982),(1839,1026919682966642856),(1840,1049464069583937707),(1841,837755299107708959),(1842,12322861933837510909966),(1843,113648177709826069249294392),(1844,927843788423290895),(1845,1135030262004154401),(1847,1135030265761964121),(1848,8670956114573656211590),(1849,72542633411202530060918817),(1851,711652310518341665),(1853,711654513232846881),(1854,8855473044873370263623),(1855,9150512885652569923662),(1856,1116994972370608217),(1857,1135043455740551257),(1858,1053965470993203233),(1859,71032730817082911062605962),(1860,1058466322848464977),(1862,9150593986187239162008),(1863,1040449725315760209),(1864,279803768576604378913216659487),(1866,1040450275608486038),(1867,1058470170803527819),(1868,8670987639219748421766),(1869,8855401009271242760281),(1871,963872585040011353),(1873,1067478468093370536),(1875,981863891188064337),(1876,1053939631262097546),(1877,8412710711340395880598),(1878,1139534415481471184),(1880,1117010367815549017),(1881,8892357587952935330001),(1882,9150666047630171045977),(1883,1134993977985212441),(1884,8855148809893817745441),(1885,564568668109040528307049365664),(1889,1053959970750406745),(1890,1139534415481405600),(1891,8264843959342521901081),(1893,76473450479740095162712240),(1895,100949475365906288218857486),(1896,299615645461891771488432029721),(1897,864778000075071521),(1898,864793393237860385),(1899,2064567),(1900,626466576730762747728709083290),(1901,1139531116342124698),(1903,55616380669045303061651592),(1904,58034269170230913495998497),(1906,4888595568657767060404891605606545),(1907,8892357580805170086086),(1909,34231515393912578560979619022712987680),(1911,864776900026572833),(1912,1031429878388105249),(1913,837770146475106439),(1915,71032804604059206840533146),(1916,76473561115163589048770715),(1917,39880044870635198900265773264640671774),(1918,936862535571259531),(1919,65289853522512868277403784),(1920,1067474072664457421),(1921,596758434229898198144056254608),(1922,990912328505090187),(1923,34154552733070276633559054),(1924,8523368657784717525126),(1925,990912328974688403),(1926,8892371093803612315831),(1927,1058466873409683595),(1928,8117553796213143863435),(1929,76472970819353783857504465),(1930,68917073739273562312286415),(1931,986405980031377547),(1933,7600743172038122463310),(1934,837755302798958625),(1936,74962256293718157952106630),(1937,7969961829224621981831),(1938,1013430876934234265),(1939,972895731106586825),(1940,1139547059932266605),(1942,8671010166567827783815),(1943,15772459210),(1944,534854175943384603354314457224),(1945,1058470171273437386),(1946,626468390340871114055342473420),(1947,118761685377159),(1950,1135012669682884639),(1951,29319845682366284873023505),(1953,279803768724178321057532600345),(1954,1013428676904624273),(1956,8412683683695116361863),(1957,16926990787607296603275286),(1958,65289927079803932852248712),(1959,1139543212648112304),(1960,8855364983771751915550),(1961,11806425149670160793647),(1962,9335079445721964552407),(1963,96723215973969593341706272),(1964,255035295351214087569393582094),(1965,1085469776858718353),(1968,626472924403031017717950521552),(1969,8855473083357954695207),(1970,747778050270980265729415569450),(1971,70424098443154900029923360),(1972,1013428676904345745),(1973,279798327561762279809043578897),(1974,594269252609454745176567570470),(1975,195611453197918226425913270297),(1976,8264961087019841667105),(1977,4746653347430740194921531081875488),(1978,76473708761182573486997692),(1979,1121528814205796521),(1980,4178651795082777512440015679045646),(1981,255032272593907155633241767950),(1982,1085496716772851885),(1983,12618036865013211848726),(1984,8560262142083443318919),(1985,255039526407083772286255489046),(1987,10551893412126692392977),(1990,616563963442885807079053992070),(1991,119861197004935),(1992,66496823744058005491163275),(1994,1504311682318065678),(1996,1499182),(1997,11806740428032691372064),(1998,936862535235281035),(1999,37222278540424197716425408041853223048),(2000,12322785372643577421855),(2001,10588940058398791647246),(2003,8855486620552029077654),(2004,5131915129334377353029298560565280),(2005,14508844018487257410486289),(2006,279803768576604364068803043350),(2007,37887480728195765903539943364824760456),(2008,138553566347469),(2009,1950076232918024206),(2011,1139539912234213546),(2012,1058466323519627465),(2013,1139547609688113333),(2014,7674696810111240904840),(2015,9335137963375833579550),(2018,1302574),(2020,9187505471138766872729),(2021,8412728728488221335697),(2022,86441406191734919298015257),(2023,1139534415279661201),(2024,100610615795727),(2025,9335079445721628532881),(2026,9335174021314004852917),(2028,1139534415279677597),(2030,616568194240501072015941640328),(2033,76473745654671270729228504),(2034,626470506330030859575153508513),(2035,344403642784541989143871938779887058542606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521676 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2db434885e10111 0x219c75340899c16 0x2242968c35163a 0x267c71b80df11ee) (w 0x240c06988d3082e 0xd5c1af83610f8a 0xdc2eb80cf0192 0x5c1fd80451202)) (q (w 0x23fc482889510f6 0x694405801f11f6 0x22541e08567115a 0x7e2748234802f) (w 0xde3af87810cb5 0x1b02022c21501d5 0x238a044c12713ee 0x25146e540c99b36))) (q (q (w 0x34e520880c819f 0x167206fc5c70e8d 0x1f1c40680eb83be 0xff472d41119da6) (w 0x28e41088de88227 0xea431d41219826 0xbb440141358b3e 0x3a6c48641a3902e)) (q (w 0x6d614f8620834b 0x22f2069c0d3102d 0x237a104c93705da 0x287c6bf420d9972) (w 0x5dc7c8420f9c0e 0x9560e98d13133a 0x243212ec09f1025 0x187a12fcaa10eca)))) (q (q (q (w 0x10a42fb42678536 0x28d452b8568850b 0x36a471a8b1b0a06 0x11c424d42899a6a) (w 0x28b4406428d893a 0x2762178c90d1276 0x274c76285c310d2 0x1442187c4c10ba2)) (q (w 0x2b8c3de431189ba 0x257c38683d71176 0x3cd2190c6d10d9e 0xfe42c68adb0976) (w 0xdc62ca8ba0869f 0x2fba1c8c9631329 0xe7e5a88b1309fa 0x2d6a1e9cbbd16d5))) (q (q (w 0xcb418f4403977a 0xd8429984028853 0x30d42ab83708807 0x246447f88dd0592) (w 0x33ca164c9330606 0x1a7a220c58d159a 0x56e0ad8cc517ea 0x2d7a231cc911329)) (q (w 0x308a239ca0b08aa 0x10d613f85ff086a 0x11fe1d482950729 0x16142988763176d) (w 0x1afc2d9864b09e6 0x1dd43aa8739094e 0x17bc3148d0a891f 0x16342de849f0c96))))) (q (q (q (q (w 0x44a249c93311fe 0x2b1c28a851302da 0x11243e780190236 0x2b6c2ac856308ca) (w 0x123c48584930a5a 0xf643f8870d0d9e 0x24cc47f83970756 0x210c48b889f1232)) (q (w 0x1ce4241850d1192 0x6633d87750e86 0x16343518f01069d 0x129c68b86be8227) (w 0x337433681131216 0x24cc47f892f0032 0x1dd43aa850d1232 0x12a46fe87a68033))) (q (q (w 0x2d64686411b893e 0x16ca1a7c6070a5a 0x14342d5834f0236 0x28ea08dc6070eaa) (w 0x246449984c715b6 0x3d842de434f91fe 0x46c485858d069e 0x23fc6b182690032)) (q (w 0x44a00cc9191266 0xdb2089cb030cda 0x24ba08dc3ef0cda 0x1a845ce85810d7e) (w 0x196418287a6869f 0x24bc24f84a90c0a 0x282c34a86bf0b62 0x2d5449743058b02)))) (q (q (q (w 0xc1435186270c6e 0xea4089890b069e 0x227c48c893311fe 0xd3e3ba87550a1a) (w 0x16bc3e7852d1309 0x282c302890b1602 0x19bc0aa81130b02 0xd3c00c83a51892)) (q (w 0x227c48c893311fe 0x16ba00cc7550a1a 0x242c2c0834f8a66 0x24cc47f8b030d42) (w 0x16041cf892e891f 0x14cc2d985af094e 0x120c286893311fe 0x18f2249c9310eaa))) (q (q (w 0x1634351839f1e02 0x23fc24784931216 0x1d54241850d1266 0x30fc33b439f9262) (w 0xe9424188ff038a 0x1182251c89f1266 0x494213807b0662 0x30c0b480f10916)) (q (w 0x2e3c0478f87018a 0x16f424f84d30f4e 0x211458984e709f2 0x163434e8f011e6a) (w 0x210c48b893311fe 0x1ee241850d1192 0x26c2428e5b0a21 0x12847168761012a)))))) (q (q (q (q (q (w 0x2ce429985b30b5e 0x1b0c251807b1216 0x1fc438687110d9e 0x24cc1cb83ab07b2) (w 0x23244218917113e 0x24c43aa87430e72 0x4d4614407b8032 0x90448586770b1a)) (q (w 0x1ec247839f0926 0x24cc47f80191262 0x663aa8483113e 0x227a03dc09f18e5) (w 0x138c63440c58782 0x2d04485413587de 0x227a198c5810b1a 0x138c589439f8786))) (q (q (w 0x130c67184c9084f 0x17042de83c5043a 0xcc476185431216 0xe5c0a4891911fe) (w 0x227c1d583a1116e 0x2d7a198c52d1266 0x87426984cf0992 0x16342e085bd078a)) (q (w 0x249c13588dc890b 0x94470387a7010e 0x94c08c8d930382 0x2c1c33683c5102a) (w 0x23fc29683311262 0xe941d48d631232 0x1b3c1cf802113d2 0x22141af83d70e1a)))) (q (q (q (w 0x22dc0f58397018a 0x227c1d587f10742 0x64c0a542539266 0xf1440a87e50232) (w 0xd7c1eb870f0d92 0x7ac1cb80c5110a 0xeac3f883a1116e 0x64e1298933113e)) (q (w 0x113c4778e0911b9 0x2b6c2a78559102a 0x16bc4858485078a 0x52448c88ff0326) (w 0xe7c0108713137a 0xd7c1eb870d0d9e 0x7ac1cb80c5110a 0xeac3f883a1116e))) (q (q (w 0x64e1298933113e 0x944135c5e7124d 0x197c2f789a30492 0x64c49889eb0d0a) (w 0x257c1cf802104a6 0xf5c386870f13d2 0xe5c123835f03d6 0xeac3f883a1116e)) (q (w 0x3144428933113e 0x9442f7826a8327 0x257c4d186850492 0x197c386870f13d2) (w 0x91c0ec89eb07ae 0xd841d587f1072e 0xe8445b80c5110a 0x2052129c89f1266))))) (q (q (q (q (w 0x84129826b878a 0x227c49883c3113e 0xcc670b8b7e84a7 0x49c04f82e1136d) (w 0xf1423888150cb2 0x15740e28697080a 0x23fc348868d186a 0xe8445b83971232)) (q (w 0xb2401080c5110a 0xdfc30389b311de 0x24cc1d283a91ac6 0x11c60c987cf113e) (w 0xeac3f881f304a6 0x227c49983a1116e 0x38343d14485873e 0x12c47168a11064a))) (q (q (w 0x26f41e285b3102a 0x1c4c2c185850d9e 0xbb46c48af50e1a 0xe7c0108485125e) (w 0x2324421891703e6 0x1fc41d088b7072e 0x2214499889f0756 0x2347ac4485818a)) (q (w 0x2054606848f85d6 0x1e9c49381d30406 0x158c1b78b6d0b82 0x94c242890b0b1a) (w 0x22dc1cb891911fe 0xe941d48d630742 0x314442889f1266 0x16c2129c1930f9e)))) (q (q (q (w 0xc947168723095e 0x1c3438986cf137a 0xd8429f853b07ae 0x242c1b787a6890b) (w 0x128e3f881f303de 0xaac0c8866b0651 0x1b0c49881bf0186 0x1c3c3888b6d0d9e)) (q (w 0x6841a289270e1a 0x123c1ec8a1714ba 0x205417586dd011a 0xdbc1e2849f0f4e) (w 0xe5c48b858d0b7a 0x31444282690fe2 0x14b4251839f0042 0x358c0c987cf04a6))) (q (q (w 0xe8445b83a50752 0x24cc48c889f0756 0x234242419191fe 0x2324421891704d6) (w 0x242c1cf80210fe2 0x128c06288850322 0xeac0c987cf04a6 0xe8445b83971232)) (q (w 0x16c2135c89f1266 0x16144c580850d9a 0x45c50888dd08ca 0x1e8c3a48087013e) (w 0x60c0c281bf037a 0x2324421891702d2 0x8406288850fe2 0xe8445b84a3073e))))))) (q (q (q (q (q (q (w 0x12c47f89190756 0x24cc1d283a91ac6 0xca60c987cf113e 0x3e8425083250e45) (w 0xfec76c88dd013e 0x1fc44648843122e 0xe7c01080c5110a 0x22dc0c987cf0946)) (q (w 0x246444f83ab0742 0x7a192c8ff1266 0x4dc70388dd092e 0xc942908529022e) (w 0xf1440a8329026a 0x1e1c4de826b0f4e 0x5438687130d9e 0x14cc29f853b07ae))) (q (q (w 0x314442839706c2 0xe7c0c8890b0042 0x1f3c129852d0946 0xe941d48d630326) (w 0x227c1d583a1116e 0x7e47f89331232 0x88408a81371c21 0x11cc1e28f0b0e92)) (q (w 0x182c14581c501ea 0x26cc36a8471178a 0x22dc251839f0322 0x23fc48c83ab0742) (w 0x7c4988b6d06fe 0x24cc1d283a91ac6 0x14b40c987cf113e 0x37d4634426b84a6)))) (q (q (q (w 0xc9608a818301f6 0x16443368dc116bd 0x882194c3ef07e6 0xdfc7088161078a) (w 0x237404f8074868b 0x11941b888150e2e 0x210c48b83f9078a 0x8444283971192)) (q (w 0x242c477852f0a62 0xca41928345022e 0x7c498837f04d6 0x22dc251839f0322) (w 0x64c3e782530a5a 0xe941d48d63018a 0x246444f83a10756 0x1d2203ac8ff1266))) (q (q (w 0x88422c898d02a2 0xf142028bef1522 0x14434980f5038a 0x1d41f6860b01b6) (w 0x9ac1948325068a 0x64400f893106fe 0x64c3e782530a5a 0xe841d283a91ac6)) (q (w 0x24cc48c889f0756 0x257c571401f91fe 0x3b0c1b58bcc80a3 0x60440a81690f9e) (w 0x1d647788ff113e 0x3d60a5819b07ad 0x3aea0a8c5951d55 0x170476285031e26))))) (q (q (q (q (w 0x327c1e989308323 0x15442a781938f9e 0x31444289330a5a 0x1fc40ec8169079e) (w 0x227c0c0881502f6 0x130c213419b91fe 0x1064589425399c6 0x3d241fc426b8a46)) (q (w 0x87409b826b09c6 0x66c5ae85bd04a6 0x1d240bd8181079e 0x227c3518183030a) (w 0x246400f86a10322 0x24ba0c8c8ff1266 0xf6c3d38a8f05ee 0xd84386836f163e))) (q (q (w 0x24c458986cf00ea 0x44c54a8f0116b6 0x221448c819111de 0x7640c18169018a) (w 0x60440a817b0fe2 0x1a8444f86a311fe 0xfaa03ac933003e 0x844ca82ed06b2)) (q (w 0x24bc31e83c3054e 0x44e4428917113e 0x34341af80f51601 0x249c08982c90f9e) (w 0x1c343a583f9016e 0x120c08d86c90dee 0x24c436886d30d9e 0x100c0938b5b1626)))) (q (q (q (w 0x91c4778a951e02 0x5a406288851232 0x5ec3f881d90306 0x1a8c47f8181102a) (w 0x24cc00f86a1113e 0x4c207ac0751216 0x148a089c483184e 0x17bc09b86571b72)) (q (w 0x23fc52d86810f9e 0x106406288851232 0x21c5c085228323 0x5a40de81bf022e) (w 0x1c345fb81908337 0x66c36886cf12be 0x20540bd87f103b2 0x7c35086670302))) (q (q (w 0x106403a890b1266 0x227c0c181850e92 0x22141b080f511fe 0x2dac3e74191818a) (w 0x6442968969177a 0x24cc089893106c2 0xf3c06288851232 0x5ec3f881d902d2)) (q (w 0x23fc44f8181102a 0x25a40c9411381ea 0x2464499852d0aa6 0x5a41e780c5110a) (w 0x20540bd87f103b2 0x3d447f889f0302 0x1f3c09b88788323 0x24c433b8a5b066e)))))) (q (q (q (q (q (w 0x3dcc01041938cce 0x2f2c1e183570337 0x314442889f1e92 0x23fc27183f917da) (w 0x21e2129c2471232 0x2dac0de87cf022e 0x64c19b87810dae 0xfe40c882530cee)) (q (w 0x44c46e8bfb09c6 0x5a406288851232 0x7640c181850e92 0x1a8c0c088150fe2) (w 0x24cc00f86a10902 0x242c44f88ff02f6 0x3e7a089c0f500ea 0x138c1fc8f490086))) (q (q (w 0x2a220c8cf37168a 0x1e743d38191184e 0x316c120802105da 0x44c497863d0786) (w 0x1d240b483cf1232 0x20543f881d90306 0xb2c31386a10302 0x614499801f0d46)) (q (w 0x242c44f88ff02f6 0x1dd207ac0f500ea 0xbb470c811380f6 0xf0c5a4802111ba) (w 0x1d244648843122e 0x1fc40ec8183030a 0x23fc0c0881502f6 0x11e403a890b0c4e)))) (q (q (q (w 0x3d431a892f08ea 0x24cc00f889f0d46 0xbdc4fe8b8e80eb 0x2374054894681eb) (w 0x245c1e18021009e 0x6143a488c91086 0x5ec3f881d90306 0x160444f8181102a)) (q (w 0x242c2b989191416 0x24cc47f80750b1a 0x64e0548a968323 0x542968413088d) (w 0x1ec3aa80190b5e 0xb8432782ff0042 0x10c4648843122e 0x17bc69588ee84a7))) (q (q (w 0x16bc29684470a46 0x1b443678ab10e96 0xb449381bf0042 0x379404380a70062) (w 0x64c46e825301ce 0x6444978b9d1786 0x314442801f0086 0x6143a48169079e)) (q (w 0x5ec3f881d90306 0x160444f8181102a 0x164448c8a0b0b2a 0x23fc2c6890b197e) (w 0x29e03a89330d2a 0xbdc1e1879d0041 0x23742078ee7125e 0x189c05387a71e7e))))) (q (q (q (q (w 0x60c0c2874902d2 0x20540bd87f103b2 0x282c2c0889f0302 0x242c2b985911232) (w 0x24cc47f80750b1a 0x542098a4e814f 0x45c08c81270f9e 0x3f740b14191910a)) (q (w 0x148c686804702b6 0x1a02023c52d0d3e 0x24bc302893106c2 0x126c2f788dd094e) (w 0x11c013802d088e 0x1a7c2408667110a 0x302424f801f014e 0x16bc29686d112be))) (q (q (w 0x6440de86cf0e96 0x1d242ca8a0b197e 0x24640628183030a 0x5ec3f881d902d2) (w 0x160444f8181102a 0x23fc03a858d1216 0x39c11040479266 0x124c0af82e1060a)) (q (w 0x23bc68688dd0032 0x104c207802b0062 0x16bc2968047006a 0x1b3c36b849f0e96) (w 0x12040c881bd1812 0x32fc48580a70d3e 0x16042ca8a0b0b1a 0x1fc43a481d900ea)))) (q (q (q (w 0x6040bd8185102a 0x24cc47f81690306 0x31400f889f1232 0x103c2304019879e) (w 0xae00380050826 0x3dca023ca0b0a52 0x327c1e18021078a 0x2fb40238c2712d2)) (q (w 0x227c12384a7125e 0x16541e780c5110a 0x242c0f989191416 0x24cc2cc87f10b1a) (w 0x23fc003846111ba 0x11a03ac0050032 0x381c08c87cf12d2 0x1d5436b839f0042))) (q (q (w 0x221448c80750b62 0x242c0f985950b02 0x23742cc87f10b1a 0x1c23083c5102a) (w 0x227c0628019000a 0x66a023c8ff1266 0x227c1238bed0786 0x303203ac0c5110a)) (q (w 0xd7c03a892f12ee 0x11c08b81370f9e 0x237423083c5102a 0x640628885113e) (w 0x7cc48c8a0b0b02 0x16643f8858d1216 0x1c00288ff1266 0x26242b78b44808f)))))))) (q (q (q (q (q (q (q (w 0x282c0158ca5128e 0xd5c53d87ce8057 0x944175825b01b2 0x843d38221124e) (w 0x2d401680a9192a 0x20540158087004a 0x221444f8919078a 0x7c00c83cf018a)) (q (w 0x163448581f30b2a 0x23fc49985990fe2 0x28ac0ae402b808e 0xa3c1ab87cf072a) (w 0xbac6ec8d9301b2 0x20543d38221024e 0xb405980a90042 0x227c48c8087016a))) (q (q (w 0x7cc2ca83cf003e 0x16643f8858d1216 0x16203ac8ff1266 0x3ea41ec8755011a) (w 0x25042d88db70f4e 0x8440a849f131a 0x24bc1e183c50f6e 0xac4778075152e)) (q (w 0x210c48b889f008e 0xf3c06288851192 0x160400f8019194a 0x242c0f989191416) (w 0x24cc2cc87f10b1a 0x88c223402b91fe 0x26341538d630c16 0x374c3d38233009a)))) (q (q (q (w 0xbb41288a2d011a 0x24bc0aa8927024e 0x30d409880b7102a 0xd843e78931078a) (w 0xd5c1af835d06b2 0x23244218917048e 0x32941e780c5110a 0x282c2ca801f0032)) (q (w 0x163448581f31232 0x120c49985990fe2 0x3c5c3a480ed11de 0x8401588ff113e) (w 0x67421a8930808f 0x9444f4895f124e 0xf6c4f6870d0e1e 0x282c0628885048e))) (q (q (w 0x163448581f31232 0x23fc49985990fe2 0x33fa02cc0210056 0xbb4073892f0c6e) (w 0x1e9c4c6805905c2 0x246440a81271b26 0x32941e780c5110a 0x24cc2ca801f0032)) (q (w 0x23fc44f8f1711de 0xf141e180470042 0x262440f4047913e 0x3294023840b128e) (w 0x2464505801f0032 0x5ba023c93311fe 0x4ec1ca8815051e 0x45c00f889f01fe))))) (q (q (q (q (w 0x2a9c516881480b3 0x116405180af1dce 0x249c12880590e92 0x45c1e180211906) (w 0x314442889f048e 0x7cc00f8019194a 0x16643f8858d1216 0x102c02380870056)) (q (w 0x24cc47f89191416 0x123c1cc815680b3 0x3b9c3d38815125e 0x246422c80a3015e) (w 0x32944648843122e 0x242c0f9801f0032 0x24cc2cc87f10b1a 0x944023808711fe))) (q (q (w 0x1d2203ac0c5110a 0x320c493807516e2 0x6406282470042 0x282c20580470056) (w 0x16449988ff1232 0x3dea02cc89f0786 0x2dc497892705da 0x14b429989310262)) (q (w 0x1b04367874b0b5e 0x841e28815024e 0x21c02c88ef073e 0x227c1238483008e) (w 0x16041e780c5110a 0x242c0f989191416 0x24cc2cc87f10b1a 0xafc5f9404791fe)))) (q (q (q (w 0xe544978ea9054a 0x292440a8105009e 0x210c48b800b078a 0x246450585811192) (w 0x1fc42c6890b03e6 0x8446e89330b32 0x7c00c80470786 0x24c202cc8ff113e)) (q (w 0x1a541ed868b06c2 0x195c328896905c2 0x269464787cf0e1a 0xb5c08b811912d6) (w 0x2fb4493825102de 0x2054027809f125e 0x11fc1e2828f00e6 0x210c48b8247072a))) (q (q (w 0x16542c088851192 0x242c0f989191416 0x24cc2cc87f10b1a 0x11c1e1802111ba) (w 0x227c00f80c50032 0xac02c874911fe 0x32c06e893080e7 0x163448581f305c2)) (q (w 0x337419585990fe2 0x249c128824118da 0x246450582470eee 0xc7c11e82631266) (w 0x22140ba87cf00b2 0x205404f8073062a 0xf0c01088dd078a 0x7c062802b008e)))))) (q (q (q (q (q (w 0x2c5203ac8ff113e 0x24c41b080dd181e 0x27c12880751b8e 0xf143bb8815124e) (w 0x23244218917048e 0x7cc48c8a0b110a 0x16643f8858d1216 0x1d2402b802111ba)) (q (w 0x31b466e8323062a 0x8f413182411266 0xf0c02c8073063e 0x7c062802b008e) (w 0x2e52015c8ff113e 0x10a2023c3950786 0x15ec2be8047020a 0x23fc00c802b0d46))) (q (q (w 0x31400f889f1266 0x641dc88b68033 0x174c7514019913e 0x80c2c685c0803f) (w 0x11e7ce894e8057 0x16621e85610b79 0x3b12039cedb1a25 0x1d62c685bd02a6)) (q (w 0x1f8440181d70f2d 0xfcc58c40a38fae 0x2be0a480ea814f 0x2d4205ac2971965) (w 0xbec47940b78b2a 0x32e1088db0818b 0x3c0206ec3f70235 0x289478840e788fa)))) (q (q (q (w 0x3fe10b854481d7 0x96a06cc1df01b1 0x34d4067411b83c6 0x4c61fb8134819f) (w 0x302a09ac5d11591 0x284c2d4415381a2 0x55e2e581b282ab 0x36a0adc3030545)) (q (w 0x91410540db847e 0x1962b180648323 0x3b92023c005008d 0xf3c775419387de) (w 0x67631a86a28337 0x239a0d9c33b0671 0x173c1c0420387de 0x3d625580f48417))) (q (q (w 0x13a068c0d10e11 0x282c7f3404f83ce 0x1c633d80708447 0x3daa033c3f100cd) (w 0x13440c9425383c6 0x96e2a784228327 0x3d2101c3f30405 0x16d478940f583c6)) (q (w 0xa8e296803c84d7 0xa9e1bc83730011 0x144a164c9951f89 0xe946a542fb8ef2) (w 0x3e8c0e043058752 0xca654187fe864b 0x3dfa0abc2e302ad 0xf44064337824e))))) (q (q (q (q (w 0xcee4c68c668673 0xd161c686990af5 0x2ae4a380ab0931 0x2c4a1b8c4e30881) (w 0x197426384f91332 0x366a1c0cec513ea 0x2e4a1cfc4010d66 0x225a1e9c06900da)) (q (w 0x4f411b43eb9daa 0x3b1c3e343f18286 0x398432843f79cf6 0x296431684d70caa) (w 0x1eec1b588a28807 0x17f471985e6881f 0x32dc50c86be8847 0x10d61948818884f))) (q (q (w 0x24d2220c4f510e1 0x118644388b906c2 0x2432201c4031775 0x11c640688d501e6) (w 0x11ce4098efb1031 0x3d3223ac12d1dbd 0xbdc7d4447f92d2 0x123e6c7880c890b)) (q (w 0x1f044708e7f1da1 0x237a249c8db11be 0x189224bc817013e 0x289a00fc61d003e) (w 0x20aa250c48b0eb2 0x237a251c17f02fa 0x49c40944ad9cfa 0xdec1db44af9106)))) (q (q (q (w 0x2f2225dc3331792 0x1326122823f0486 0xf1c68a8fcd0041 0x1d5436b83bb111a) (w 0xaec02083b68997 0x18843518a9300de 0x114c318859515f6 0x135e4528019002e)) (q (w 0x16ac26583eb0079 0x1eec61388930a5a 0x13241dd84d7186a 0x2b6c44b89991142) (w 0x229400c83bb09ae 0xf2c40044cb8992 0x1c1c4fd80210662 0xd7c3aa874b0312))) (q (q (w 0x1eec1f5803d023a 0x30d444988971142 0x135c6138adb1332 0x13244528019111a) (w 0x62626588710a5a 0x3eb4198c3bf1001 0x140e45283031142 0x5c2cc8ce50081)) (q (w 0x309a020c8a50032 0x1bc20286210c62 0x11742bb857d09f2 0x1a8c60886208a17) (w 0x140a28ac4530c62 0x224c3dd811d03da 0x14b42648c27186a 0xef401084cb10e2))))))) (q (q (q (q (q (q (w 0x132e02087df0312 0x140e2ca850b0a29 0x140c56d84cb112d 0x6400b8189077a) (w 0x140a0c4c4c9114a 0x3ee41fc84d7077a 0x5c0c48891175e 0x62626488a50032)) (q (w 0x135c03783bd0a29 0x18c4310859515f6 0x6400b8453114a 0x228476a87508997) (w 0x10f421b8aff1122 0x193431388970b02 0x3f542f786a106da 0x1a2c1998ddf06ea))) (q (q (w 0x6400b8e0b00be 0x229433781890992 0x18cc25d868e8667 0xfe45a9866d01ba) (w 0x1aec2de843d06db 0x13244528019002e 0xdd602084cb0312 0x229400c836d002d)) (q (w 0x10426581890992 0x646678bc886db 0x200226bc5c7114a 0x8dc4388f43027e) (w 0x363427483f10f76 0x228400b8d071f4e 0x229466880211122 0xfc600c82990b8e)))) (q (q (q (w 0x21c04880e50f29 0xeec1e48d128a07 0x9443a588710b62 0x140c6cd839f0f0e) (w 0x1a8c2c083f11126 0x135c72f82bb057a 0x334431984a70042 0x227457f8bc91122)) (q (w 0x10dc222860b0b8e 0x225c1b685ff087a 0x6400b85ef06ea 0x1040c484c9114a) (w 0x389215ec8a10666 0x375c7d6436d83e6 0x3a7c4008e7b0776 0xdb4446837d077e))) (q (q (w 0x62434883570fbe 0xdd615e88a10082 0x1043ef836d1119 0x22942c688970b02) (w 0x3d0c198436d802e 0xeec5bd88710f76 0x624348835706da 0x225c2c082bd1142)) (q (w 0x224400b88a50b1a 0xaec35182930042 0x641998bc90c66 0xbc5754331914a) (w 0x171c20686910bd6 0xcc422b89471d0e 0xaf40c482990526 0xccc5e4863316a6))))) (q (q (q (q (w 0x132426588a50032 0x3ef43514293802e 0x2ec1df81c906da 0x17ac7c084390182) (w 0x224431988491622 0x2ee01088a50032 0x3940f987450f29 0xb1c253888d0a06)) (q (w 0x316c3518897075e 0x229400c86330b7a 0x225a0e4c0410fbe 0xa662c0858d06ea) (w 0x10cc20884390392 0x132c5a988a10312 0x188422b88910992 0xccc5e486330526))) (q (q (w 0x72600b8019114a 0xa664528299002d 0xebc0e3815f01ad 0xa6435184310af6) (w 0x1c01984eb022a 0x17ac131802918de 0x62401080bb0392 0xfbc15e88a10082)) (q (w 0x117426484cb16a6 0xa4c31084571122 0x5c1998bc90c66 0x1afa014c8a50032) (w 0xdbc1eb88970332 0x27a43aa87950e1a 0x360c67c82531e96 0x9246378893024e)))) (q (q (q (w 0x76426488a50bd6 0x250c1b788968177 0x33e412987390f2a 0xfec2088893024e) (w 0x35c44681d90176 0xa41e583bd1002 0x228402081890fbe 0x13242658b53057a)) (q (w 0x115c448845d0892 0x2f2431982930c42 0x5c00c88a50666 0x171c30f402990e2) (w 0x2f2431980290526 0xd5c45280190666 0x1a8c1cb8f528053 0x2ee44688a506da))) (q (q (w 0x20042e38ded1afd 0x11241a883c90c3e 0x6431084571122 0x2ec3868787002e) (w 0xa41dd83c70042 0x115c44882bd1142 0x2f2431982930c42 0x5c00c88a50666)) (q (w 0xaf40c4869106ae 0xb7c0438cb68053 0x1afc010874b0f0e 0x112422b889106da) (w 0x225c2c080190c42 0x2ee00b88a50b1a 0x3a7a08ac4b30909 0x111c44885af0816)))))) (q (q (q (q (q (w 0x1c4c24f84a7137a 0x7e42c083db1f52 0x5c452858d112e 0x87c66d41c98f76) (w 0xf2c16e829d0527 0x640e482ed0042 0x7e408a87950082 0x5c2c688970f76)) (q (w 0x7e405d88a5111a 0x5c351858d112e 0x2ee44687bb114a 0x1bc0c383cb0541) (w 0x72630c8c530afa 0x224462984490649 0x2840568119046a 0xb7c0628801010e))) (q (q (w 0x1f0a050c0170796 0x3dc7d48891093e 0x1e54050802105da 0x229400c8017022a) (w 0x1e5417b8a4c8143 0x225c2de84cf093e 0x10478e40a18142 0x189c0e480a0818b)) (q (w 0x21c445080190d46 0xd5c15e81890dce 0xfe43dd828104fa 0x10411d84bb01ba) (w 0x132426588a5002e 0xdfc1bd888d018a 0x1a5405d40a18052 0xaf445081890d16)))) (q (q (q (w 0xdec1bf827d06ae 0x3741fc82870502 0x104014823b0976 0x132426588a5002e) (w 0x62415e86910142 0x1c5471783da8053 0x1a8c2c085b10eaa 0xb8444b8e49159e)) (q (w 0x2fcc40e849f1786 0x2d4c1f7860500f2 0xa4181862b111a 0x62426580410666) (w 0x5c00c88a50992 0x14044a2886e8053 0x16bc73985ac80f3 0x22bc0f787a08143))) (q (q (w 0x22a205dceef0fd6 0x1a42062c8b9094e 0x129c45040f795b6 0xfc100815e822b) (w 0x119c1f28bb68313 0x336425741c9890e 0x357c2898511195e 0x8646dd42018a22)) (q (w 0x2d146ae8524850f 0x12dc77e893e8533 0x6741fc42bd8816 0x5ec68e419d97c2) (w 0x37342678120858f 0x2f608480bc8243 0x2b3467184d30405 0x347a101ca391a3e))))) (q (q (q (q (w 0x80e1018a390986 0x1e62fc8079186d 0xb7640889d91035 0xcc620081270eb5) (w 0xcce04882ef19f5 0xcd60b2833502bd 0x3e821a8c77f01d1 0x1e4a1b6c5eb07f6)) (q (w 0x13ba1bac87303c6 0xbf46da437b8202 0xdf625589ee85fb 0x1ec21bfc2ed0c91) (w 0x2b321cfc8190a72 0x2c7c01540a7814e 0xebe1f986b08057 0x26f41b181970185))) (q (q (w 0x1faa0cbc4b30d8a 0x2dc4cc43f183d6 0x2ebc7dc83f8890b 0x12ee1e1888c8967) (w 0x197c680808710c9 0x22f44d680c5115a 0x1e0452d86850bde 0x127c2d580af0a86)) (q (w 0x24c21580ee89a7 0x5340a5834b0036 0x1b2c38389a9037a 0x16bc23584d30dae) (w 0x20a445388b10b66 0x4642d580af0a86 0xd2432f8a5a8037 0x1d543a6870712be)))) (q (q (q (w 0x46425d80210036 0x327c43988bb0f7a 0x4b409b882a8037 0x2be6098ad28127) (w 0x3be6ea88e90619 0x2eea0a5c35515c1 0x35b20a6c62b17b6 0x9ee6538cef04f6)) (q (w 0x10ae30e8a9f0c49 0x31321bac3750ffd 0x6c401446b88b6 0xbac0468c728037) (w 0x134e27c815e8977 0x2b4426bca730031 0x12dc1fa44f98832 0x134e27f84d287eb))) (q (q (w 0x2c9a281c2ed1445 0x274c1cb862703a6 0x2ebc17b86a10d3a 0x27944c0879509fa) (w 0x5c24f86bb0986 0x1c7798c9c8a17 0x5c020801908ae 0x3bdc0598cbc8a2b)) (q (w 0x50c20c8ba5134a 0x6400b80410a2a 0x14546d380168a2b 0x5a28ac3c10032) (w 0x1454797852388ae 0x281401045158032 0x984124875505ee 0x10f458885ad0f2a))))))))) (q (q (q (q (q (q (q (q (w 0x2bfc450849f131a 0x3c2420689731dce 0x7f47dc8071010e 0x164435d8a0b112e) (w 0x115c1168c530b02 0x5c26488a3111a 0x14541dd8019114a 0x2e2038c3c10052)) (q (w 0xf1c1e48aff131a 0x1644505840d0156 0x18843128c530b8e 0x229400b84c908ae) (w 0x145403888270032 0x3a5464e40718782 0x2c0fe8fb900d2 0x27ec288426188b2))) (q (q (w 0x142c1bf89730ed6 0x228444983fb0042 0x26bc53983c70c4e 0x1a4137849f097a) (w 0x282c26e857d1e0a 0x20cc2e38261150a 0x6445284c9111a 0x11641e080290776)) (q (w 0x145a038c01700e2 0x3f455242619556 0x1454413450b8202 0x1c400b850b0782) (w 0x3bdc21d83528a23 0x2acc20b89d500d2 0x9841bf435388ae 0xfec54288a109ba)))) (q (q (q (w 0x127c25e86270042 0x9bc1e38a7303fa 0x224c64e8069156e 0x229444685c706a6) (w 0x3cbc28585111066 0x45c1e083bb08ae 0x1c600c801700e2 0xb7445981d90fd9)) (q (w 0xd542e285c11402 0x1ebc2a880a303a6 0x18bc31042619a26 0xfec043808885bb) (w 0x26544df803c86a7 0x144620b85ea8a17 0x14566a68d4b194d 0x105c48a828d07f1))) (q (q (w 0xee01d808a851b 0x21f43e386a9121d 0x80e10882028117 0x347a108c3651edd) (w 0x5a29cc7531d66 0x1be22a2c019154a 0xbbc4a489a7032e 0xd945984197811a)) (q (w 0x2d9a2adc11916d6 0x20cc743455d83ae 0x158608c8e068abf 0x1a8a2b3c5991aa5) (w 0x3ec22b4c3a90c6e 0x6458f855100ca 0x11242c08b7680cb 0x15da2c3c57f0af6))))) (q (q (q (q (w 0x1b3c224874b12f6 0x161c0b481bf0fb2 0x3bc27b86748b37 0x167e236899081df) (w 0x2a022d4cbfd0d45 0x3d3c31c45ad9082 0x74000844c8b6b 0x2edc370872b0812)) (q (w 0x14ec2c28c051422 0x26f42d985b11672 0x1c443898787146e 0x2a92000c4a70e1a) (w 0x5c00c807105e6 0x16de2da8dd4803b 0x21b22dcc40d15bd 0x18d409a45bb896a))) (q (q (w 0x7747c3413587da 0x151c43087d48ba3 0x1f3c2a687cb0a9e 0xaf61f782bc8bbb) (w 0x1ed2111c4e30445 0x3ac2928b4501fa 0x33cc26384e30262 0x17743e5858d0b7a)) (q (w 0x1eea2f4c0170faa 0x168c2e045fd878a 0x18a60e987af0c1f 0x18b63ea858d0f89) (w 0x88e3e582230f89 0x88c317c09f1819 0x130c67184cf0f82 0x18a43dd87b10f96)))) (q (q (q (w 0x177431685bd093e 0x12ec60642238bfa 0x133e17b86490eea 0x127c26783ab1531) (w 0x16f42e08789043a 0x1efc3d982230c52 0x17f43d887bd0f92 0x17a43e887bb0c5a)) (q (w 0xee410ec7d50bba 0x15aa267c7bb0447 0x15ae3158c1915e6 0xfaa02ac08100a9) (w 0x39dc1e783eb878a 0x17c404545dd8f8e 0x243c6518909121a 0x1f4408e88868117))) (q (q (w 0x360c13882d48bd3 0x1bdc36889c50496 0x16341c042718da6 0x88a187c30f1aae) (w 0x133a111cdd70232 0x16342bd43818232 0xfbc21b83f48bfb 0x2fcc0aa43f58c22)) (q (w 0x30742f341558caa 0x18a61d88dbe8c23 0x187430f84490091 0x28cc6138df68093) (w 0xe061c08c8a8c5b 0xcca02fcc2700bd 0x84c16343338956 0x17762ee87bc8427)))))) (q (q (q (q (q (w 0x18ee3c681df0f11 0x18ec0fa81e30f61 0x8a41128a5483eb 0x342440c4229844e) (w 0x18f63d587968c77 0x24420a5c14b1b89 0x129c43e464f9d06 0x1a8431a8d268ca3)) (q (w 0x192232bc2450d46 0x196640b880d12fa 0xe0232dc9f10385 0xa1432342198432) (w 0x7cc62842858c92 0xee4439465d83b6 0x222c2ca80168cd3 0x3032335c881184e))) (q (q (w 0xee44398c9f1c4a 0x15547dc888710ee 0x6450585951332 0x3d5443e8581002e) (w 0xf143ff46739102 0x21f4339867d83b6 0x19ac44588811eaa 0x11a400c466b8fba)) (q (w 0x22046138673802e 0x18c46d546899116 0x31744b4828f0d1b 0x26541cc839b1eae) (w 0x221c4398d8905da 0x1ae444584850772 0x1d5400b80190e2a 0x2204410887f0b5e)))) (q (q (q (w 0xf0c01087dd0a5a 0x288a34cc5d70d12 0x16ca258c5f30962 0x44de88771d12) (w 0x12c438b8e130e26 0x221c439841d05da 0x305c24283b91046 0x21d4410887f0032)) (q (w 0x2224286852d1102 0x160c43d8f0b1116 0x19ac3ee86990b0a 0x19f434483c30042) (w 0x2c3c43944b18fba 0x17ce0f481eb0f26 0x21f456686731115 0x4d2258c8810962))) (q (q (w 0x3b44443888b098e 0x22241e180210a5a 0x17cc25888830d12 0x22045668551099e) (w 0x4d633487dd0cd6 0x3b4444389990031 0x14b444089690f72 0x62263c8731112)) (q (w 0x288c2538877105a 0x2d4444382ed0be2 0x222c26383ed07e6 0x21f41dc887303e6) (w 0x12c444185c7026a 0xf0c01086891112 0x1f7429688810cd6 0x12c61f68e8c826b))))) (q (q (q (q (w 0x221209ac13510e1 0x131e2d581351842 0x131c00c86871331 0x14b42d9849f110e) (w 0x62263c8810b02 0xf443b8ba10966 0x4d42968881098e 0x3032263c87b0b02)) (q (w 0x2a6c32445f385da 0x17ce25385f307b2 0x1012335cba10965 0x266433ec3f308a6) (w 0x19ac43b85f3110e 0x21c400c83b910e6 0x1d543a78715146e 0x160409a8881098e))) (q (q (w 0x131e3ee865d10f6 0xfcc22985950809 0x1ffc176807a880b 0x21dc1e183c50042) (w 0x10144cc84b3110e 0x220443a882110fe 0x1d5409a88710032 0x34a443981f30b5e)) (q (w 0x21ec263852d0fba 0x17ce1b78792898f 0x2204438806504f1 0x9e609a84c710fa) (w 0x29940b481bd0ffd 0x29fc17d84dd0af6 0xee44398c9f03d6 0x22242c6801510e2)))) (q (q (q (w 0x2f940738b1f0f72 0x16343ee852d1102 0x4d4263887d10f6 0x101400c427984f2) (w 0x21f443d827915b6 0x4d609a8881098e 0x39c61942799116 0x153c56d8041002e)) (q (w 0x222c13c85a31102 0x13ac082839481cf 0x96c67b8619194a 0x2f941d5817b1aa6) (w 0x168c02080170032 0x39e13c888b01ce 0x21c2263cd3110e5 0x12ec334454f878a))) (q (q (w 0x21fc5e187930cbb 0x19ae44088751042 0x21d4410887f0cb9 0x21dc02786688cbb) (w 0x221c32e8793131a 0x76c2d887550cd6 0x21fc2c885990fba 0x1ffc24f88751042)) (q (w 0x222c43888810b02 0x107c43e465d802e 0x2c8a20fc0170cba 0x21f232ece090a6a) (w 0x2f844ec87dd03da 0x7e4628466b9102 0x4d47b4468783c2 0x7a40ea87930ffe))))))) (q (q (q (q (q (q (w 0x1a1c43e85a30fba 0x21f2335c7b90cd6 0x7cc0f785f38be6 0x75c2f946879102) (w 0x21cc62a888103b6 0x21ea2f9c66b0d0e 0x17ce2f987dd0b32 0x22041b78f71098d)) (q (w 0x4d47e9454f8a9e 0x7540f687ff10fa 0x153c3dc88810fba 0x21f40738fce83db) (w 0x1ee41df887303f2 0x21ca335c1ed0a9e 0x7840ef887d0c52 0x1ee40f6866b0ffe))) (q (q (w 0x7b60e988810a9e 0xdd60f68d3106e9 0x39c7ec454f877e 0x153c43981fb10fa) (w 0xdd60f6879306ea 0x1ffc43e81351e49 0x7a40eb81f10f72 0x7b43c983750fba)) (q (w 0x7b644581358be6 0x3840718bc31551 0x29842ff80de83e3 0x114c6a940df82a6) (w 0xdd64af868082a7 0xa22a7c4d1167d 0x17ce2e38019016a 0xcc06383c50051)))) (q (q (q (w 0xbe406b8263000e 0x2e2c6778dd1128a 0x8ec12083410be6 0x90c50586050a9e) (w 0x388c2cc858d0c6e 0x31c2b48028818f 0x19d416085f4818f 0xf2c68940d7818e)) (q (w 0xc8217cc1d3061e 0x543608163193e 0x21c0298cbd1406 0xb7c63485210ffa) (w 0x9041c182f90796 0xe5c711823b0682 0x121427b83b50752 0xaec30f85e30bc2))) (q (q (w 0x13f428486670ca6 0x16b45f980b707f2 0x90c00c80d70c6e 0x14e06386750582) (w 0x31c33a83a90799 0x14e711834100a6 0x341444689eb1145 0x71c0e5830f02c2)) (q (w 0x9041c1805318d2 0xe5c711823b0682 0x142433384850752 0x2fcc05b83f909fa) (w 0x90c00c86370b5a 0x14e06386750582 0x72c0c48f1d1119 0x344c15c8c690462))))) (q (q (q (q (w 0x14c0e9830f0176 0x142427e852109ea 0x11742f085ad07f2 0x64310861f090a) (w 0xaec06b8bf30ca6 0x19d41d483b50582 0x90c71180c7016e 0xea466240538c6e)) (q (w 0x14c00b40c78482 0x225c0fd879481af 0x7cc44b4161911a 0x6da0e3c88d0fbe) (w 0x30407442b98b32 0x2fe4304844507ea 0x16dc0ce8bc31bca 0x1c18583bd1a6a))) (q (q (w 0x6761d883030016 0x5741b98379001d 0x4240d680fd1426 0x35c0ce8d790106) (w 0xae41dd83b1026a 0x74c2d285990b4e 0x76c3f6419d8016 0x11215cc9071022)) (q (w 0xc2c5e183f9009a 0x1142c887e8808b 0x287217cc00b010a 0x164447b43038616) (w 0xfdc17c804503b6 0x318c18180850572 0xeec09a80d70016 0x202a17cc19d1a26)))) (q (q (q (w 0x203473d80450b22 0xae4181808505f2 0x318c1dd813501ae 0x676005819d1a26) (w 0xbe6153803f02cd 0xc3e1b983790019 0xf840b383ad0255 0x141c17c871b061e)) (q (w 0x1341a8412b8a02 0x4ac5e183f9008a 0xae40ce880d1cf6 0x74c63183030616) (w 0x344c1dd813501ae 0x3414581668257 0x6ac1d680cf0ca6 0x33e18783e10d36))) (q (q (w 0x6ae41d81db0e41 0x114725802d19b5 0x33c04281ab007e 0x4d406b812b07ee) (w 0xae41dd830b0606 0x6740e98d1318c6 0xc2c2db889e808b 0x20ec0f280108257)) (q (w 0x2418383e08023 0x6b40868011054e 0x74c0c6812b0106 0xec42d38599033a) (w 0x4d406b80450772 0x10e45f440118776 0x5740a3896902ce 0xfe4183800d021a)))))) (q (q (q (q (q (w 0x44002830f019e 0x16642d2819d03a6 0x4d406b80450b4e 0xee4095400d8776) (w 0x3402283b11af2 0x360228599036e 0x3402285991015 0x461dc8800801b)) (q (w 0x241c77883b11425 0x1eea006c045001a 0xee43f4804583aa 0xfdc2c681b90f5e) (w 0x166400b40838372 0x42041c083019f 0xfc2008c083077e 0x34e4457408383f2))) (q (q (w 0x5a041c5dd0106 0x33c041812b8b1a 0x4d673d880c819f 0x318a008c011019d) (w 0x2ee09580bb077e 0x442c688fb06dd 0x76c44b40bb8176 0x33e1dc87df0772)) (q (w 0x2ec68983b91002 0x160421389aa8257 0x1ce2fe807282bb 0x5a02cc58d00b1) (w 0xe720b3c0190966 0x140c15a8277064e 0x129c70c89951b12 0x1d3c51b87550e2a)))) (q (q (q (w 0x221c4298669007a 0x222c43b89990786 0x14b4438801902ce 0x22040f6882110fe) (w 0x39c43e8279031e 0x5ec229884c81cf 0x22044388019002e 0x39e07383ed04f2)) (q (w 0x1e1c0c6ce030915 0x22a40ae88b8831f 0x6761b083d682bb 0x6ae5e78c3114c1) (w 0x6de0be817f104d 0x21420eac58d13e9 0x7961228243047e 0x19120f6c2ad0521))) (q (q (w 0x15445ef4277893e 0xa2e2c78cf684f3 0x8fc47d81d510a1 0x18720eac243048a) (w 0xa9e2e985cf08ae 0x1fb40f98e4f07b1 0x27d41cb83b30b02 0x91411f8cc71426)) (q (w 0x7560ea89070486 0x17c44c786b9006d 0xa9c0ea88d88573 0x173c133802105da) (w 0x91411f8cc70ba6 0x13240f2891d0486 0x19320eac019002e 0x2f2442880191686))))) (q (q (q (q (w 0x175411f85cf048a 0x7560ea85d30486 0x7560ea83b91135 0x3b8441d41e586de) (w 0x130c10b85be847f 0xb401a84d6842f 0x51e0388101028e 0x13ba121ce6f1271)) (q (w 0xc020a3c101028e 0x1eb445e808d05d6 0x1eea122c7d51116 0x99e1dc880103c2) (w 0x28dc0e08d5b0cb1 0x16c43aa874f0dae 0x28fc2cc8c6305e2 0x189c12482630476))) (q (q (w 0x15f43108b110b02 0x1ac1e985c70042 0x115c419846b00d2 0x2bfc24f8a73010e) (w 0x8c4312406b83aa 0x263403582a7845a 0x115c57f802d1dce 0x45c00b84e314e6)) (q (w 0x51c28f80710202 0xf0c447406b83aa 0x1ae035801885e3 0xbe60ea8f150935) (w 0x146c57f8ae70b79 0x1ac00c81470a3e 0x124431243018202 0xb411682310602)))) (q (q (q (w 0x5a180c0190202 0x147c00c830114e6 0x138c00b4301828e 0x147c02381d513ca) (w 0x11e0a3806b0602 0x11c05882f9002d 0x51c28f806b0602 0x6422b837a808f)) (q (w 0x6422b845b18ea 0x73c640406b808e 0x1ac0ea80470396 0x152c4c44047802e) (w 0x102035c1d50a3a 0x75410140b18772 0x7546138cde828f 0xfcc2cb84ec8397))) (q (q (w 0x646008016839f 0xbe60ea83f88407 0x274a180c1d5130d 0x7544ec430383aa) (w 0xc2e0ea8968860f 0x282a187c1d51361 0x7544f2432183aa 0xdbe0ea8afc86a3)) (q (w 0x2b5a1b9c1d51599 0x754594437983aa 0xe0e0ea8a5686f7 0x2b6a1cec1d51311) (w 0x75458f43ad83aa 0x3e0ea800e8763 0x30da004c1d50011 0x7545a943b383aa)))))))) (q (q (q (q (q (w 0xf4e0ea8c26876b 0x1d4a1f0c1d51331 0x7544a243f183aa 0xfe60ea8aba87eb) (w 0x217a213c1d510c1 0x75461a443983aa 0x116e0ea8558888b 0x26ba235c1d518f5)) (q (w 0x7545c9449183aa 0x13260ea8ad88937 0x31a226bc1d51509 0x75464b44ef83aa) (w 0x13de0ea8ce289eb 0x2742280c1d519e5 0x75425b450383aa 0x141e0ea8856896f))) (q (q (w 0x355228ec1d51595 0x7546dd454f83aa 0x15a60ea8d648ab3 0x21322cbc1d51401) (w 0x75477345a583aa 0x9ae0ea826a8b4f 0x3b622e7c1d51ded 0x75457045d383aa)) (q (w 0x17760ea8d488bab 0x3f222f0c1d51825 0x7545e145e383aa 0x18160ea8f8c8be7) (w 0x18e2304c1d51f5d 0x754765462983aa 0x18e60ea8fd28c6f 0x2d3a322c1d51f95)))) (q (q (q (w 0x7546ab465383aa 0x19a60ea8fe48cb3 0x9ca335c1d51795 0x75419f427383aa) (w 0x19d60ea8d1e867f 0x16a07fc1d501fd 0x75472f405b83aa 0x1a260ea898c8d0f)) (q (w 0x3aca25ec1d50979 0x754419469983aa 0x56e0ea815a8d53 0x347219dc1d50675) (w 0x7541b846b183aa 0x5460ea815086e3 0xaa055c1d50155 0x754143402b83aa))) (q (q (w 0xb1e0ea82c6850f 0x29a07bc1d501ed 0x75409040a783aa 0xebe0ea83ae8243) (w 0x100a359c1d51a21 0x75403c440383aa 0x16d60ea85b480f3 0x36f228ac1d50a29)) (q (w 0x75405746bd83aa 0x1960ea8064815f 0x16b22afc1d50abd 0x75425945ad83aa) (w 0x12160ea84848967 0x52a29cc1d50a71 0x7542db414b83aa 0x84e0ea82128b6f))))) (q (q (q (q (w 0x17a15ec1d50579 0x7540f8405f83aa 0x11fe0ea847e83e3 0x59a362c1d51a59) (w 0x49c4cb416783aa 0x11c74a41d59182 0xf1440246c99712 0x1b22366cd7f0d97)) (q (w 0xe5c2db46d587a6 0xd841ed819d05c2 0x1b765d785a68db3 0x2243f181db1189) (w 0x103446083f90baa 0x13ec25b85a713aa 0x1acc552857d010e 0x23241f383e308ae))) (q (q (w 0x1b2420b86dc896f 0x1b7600b84fb88ae 0x108c1908bd50ad1 0x108e3158bed14f2) (w 0xc840aa8de30619 0x1b8611e8a93074a 0xe5c170836107a9 0x37841058db5119a)) (q (w 0xf8421186e11a96 0x233c06b862b0ce6 0x35fc39c8715002e 0xee445386dd117e) (w 0xbc442c83e507c6 0x1c2a1eac8c9111e 0x233c0c184bd1b4e 0x232400b84b71e2e)))) (q (q (q (w 0x1cd46bf88bf111e 0x230409389970e7e 0xf8c178885907aa 0x21ac5f243d587ca) (w 0x108e364862b07c2 0xf5440283c5111d 0x604046880487ab 0x22fc26286b30f32)) (q (w 0xf941f1849f090e 0x1b3445f4487810e 0xf8c04384871a02 0xa3c0a7448787ca) (w 0x121c24682d7117e 0x223c3ae873707ca 0xfa42ef875f0d72 0xbc442c825107c6))) (q (w 0x232446183d5118e 0xfa41f18a6c829f 0x23140f287be85e3 0x78c0f381df0f32) (w 0x7ab 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53337727782236466855428567070469783581),(1,19948530528354027813552134),(4,98967590600839),(6,9335137991967364071457),(7,98967590600851),(8,139103053217825),(10,14362787926),(11,218),(12,234),(13,614089290961820442122248790080),(14,113811534536858),(15,1058470170803470504),(16,1425454),(20,2039994),(21,9335065931623406231705),(27,15938531872421481742374),(29,673463562802440916150704545799),(30,12987016787981637378080),(32,1523869),(34,837753095789469725),(35,14161666199),(36,584378731272890501937238499342),(39,18777373921610477701906416211834716191),(40,15532703509395867631641),(41,1139543211574140983),(42,515045021133498247701884706958),(44,9335101963719967056025),(45,76473745582604879591497916),(46,11143175519600959127590),(47,9335174015815440072885),(50,15101272217),(51,118210990121095),(53,8006855315719552426126),(56,1695927),(57,76472638710391065552306209),(58,9335065931623674618007),(59,203543699298603833271004418297796624095009789440016390),(60,9298280541963484373192),(61,71946493708433412669367604883407241247),(65,1008911880117485601),(68,26297162157928485549760526),(69,5030631862445970836595770831593519),(73,7932964726946336424000),(80,871582330290318916059782643791),(81,864778000343892001),(83,8892389116998886039767),(85,1067469673812541582),(87,1013424278790725789),(88,1581213),(90,1085496717980688557),(91,1139547061341610189),(93,1139534415615197217),(94,56826413324833400894414988),(95,1121516168412782793),(98,8855365002463449587776),(99,1139547061005803693),(100,100954604024632839628259342),(101,8301958157414907936913),(102,65288783350142316842197135),(103,1008912429872324639),(104,76171514195260714602135752),(105,4868332949770555592031013840355358),(107,139104395567159),(108,2398324453952106733582),(109,1121512319182250137),(110,1139547609620979900),(111,5111783785292331402341333979439291),(115,14564114486),(117,990912328639283339),(119,626472622171607629910320201872),(121,279798327561762288056119066655),(122,34156139256653302219358225),(123,1121523865665241272),(127,123708950913169),(129,16107626608),(131,34154552728566677006180377),(133,64383048328715367900954771),(136,1008911880251703329),(137,61312669742154085686137148401164484639),(138,1080966171660525647),(141,2398328957002448101393),(144,1121520013012082833),(148,544983387359043609),(149,1139532212364083233),(151,626468994619191868047584755868),(152,1139531116678127770),(154,8264852999535111446558),(156,19647258394225192691089440),(160,76473708756678421285077164),(163,123709487816849),(165,123709756219537),(166,76473450479738995382894798),(167,16173785143),(168,9335047917225634914454),(169,8670960626971792859293),(170,1139543212715114672),(171,2271889873847502041422045460684834),(172,1396146123604934675),(173,9335174030111171772494),(174,594278019609439530396498001934),(176,1008911882130685985),(179,14564319436),(183,14206428078128464511811598),(186,2398324455051618361358),(196,65287861012938631364616327),(198,6775072593529606585026371066912782),(199,8377382952218088548518203918508046),(200,76473745627647470988599449),(201,72845750544066088493457553),(203,279803767063804708592002768913),(205,4178456185445957092522482012119072),(206,11806461178467179749408),(208,1318505194271295110744755803512846),(209,8855301933373747224606),(210,8855446079355061403737),(211,12175360039941720072202),(213,76171514199764864320848078),(217,544759813944144032382082695302),(218,1062978718233223307),(219,986390583647101062),(221,299598114081900267279946555406),(226,16443482301),(227,1008911882130784289),(228,826974172819597133426425659462),(229,616559127075475008566062153874),(230,1058470171944280203),(231,995411529884213394),(234,1540348724801626143),(242,139103321661585),(246,163834547757066),(248,35228436569034580907816840072040382600),(250,711652313672458273),(251,1008911879848984609),(254,1058466322848489614),(256,846820507706706249576388157522),(257,16175087821),(259,9335174030106943537182),(260,1135039060378001455),(261,1139543212111134889),(262,8855365002462174257199),(263,23879015370789649801011222),(264,299605367821352953635194265625),(265,1013430325635145885),(267,8302025743848468324497),(268,8301904116411758010391),(270,1013428126544494616),(273,557129541675814602756499693591),(276,247723820377620494),(277,91819019944070),(278,94018043199622),(279,98416089710726),(280,124804368777350),(281,14905419600110310195234),(282,92918531571846),(283,95117554827398),(284,99515601338502),(287,67706930159792552986853409),(289,1135043460573347929),(290,5111642644107039784068490752942102),(291,1917155),(294,2089335797133173826439968242941962),(297,34155069282441684479819793),(298,554663635604321152065554440225),(299,10847144907794660253702),(300,737901123225207328692987297831),(301,9335110970919289037015),(302,8486213898727913283599),(303,1080987069696835665),(304,7932964729695451136033),(305,819750800968704134),(306,1035927981531660455),(307,869281599702442017),(309,1139534415347245265),(311,129757607059595),(312,86743637538542289527496718),(313,132506251927705),(314,8523382168583599734931),(315,1657439569421631592),(316,1013428127752511641),(317,75264524664630714949877934),(319,8523413684433464967302),(322,61146921975065661993044060364001869858),(323,9335169517714377547929),(324,75264524642103368145567896),(325,1013430326775996573),(326,69823399137573463825432678),(328,163830185680906),(329,304924905803189690618667448613309835722888),(332,65289927304984464110731294),(336,837765199746654346),(337,12987485171139580911648),(338,1053937981860438154),(339,1058456972905496710),(341,24846642993039092099235815724867576661325478240270),(344,9335137998014275797193),(345,8377647825138995449960361045000223),(347,596758433233301089616807788576),(348,2454451367622636755377072265052198),(350,1085485721589457035),(353,515044717463179285298995609736),(354,1121528813870252205),(355,1013430325232271517),(356,11806632341641634447392),(357,130302598029450),(360,11142342363015744405542),(366,1085496716369961130),(376,1612345295944212527),(377,116010692018355),(380,14228750536),(381,42041297796418856933272514776873041942),(382,9335137998015349252265),(384,119311240405195),(385,1139534415280070816),(386,1139535512979595432),(387,139103322218696),(389,119311441690777),(391,1013430877135569050),(392,1540347076943732806),(393,1013430876934234267),(399,100067639189650),(400,139103053766856),(402,279803768244540444497489870862),(404,7084369466306188484638),(406,139102986346675),(408,257522661221303457866307723295),(409,34155954825249060334985233),(410,7969808679346279465096),(411,103366957998188231465033759),(412,871577493332486215196691660830),(413,968390482009923719),(415,8670956116774760177821),(418,9335156003616356540603),(423,12987052816778924843040),(424,123709286916303),(425,60149335686491133622616095),(426,123708548259985),(429,123617129618052973334986786),(433,12987016787981905428497),(438,827014072463315075702471385119),(439,968386083359498375),(440,76473450434699150415782092),(441,123709622509772),(442,1896081971361939512),(444,68010194893611054520688790),(445,64987548258139110620332170),(446,13577312604387052888081),(447,13577312604387119996975),(448,1013393482733314071),(449,132506252378321),(450,1504313881341321230),(451,11806208971939372072977),(456,299616552525263421529146122272),(462,977397681265098894),(463,9150296712869919252510),(470,136904298930380),(471,9187564045424532250829),(472,123709622419609),(473,9298280541963484373208),(474,9335174027361318961352),(489,136903762043084),(490,1139447543726612511),(496,1139543212648243404),(501,1008911880318812193),(504,1085491220020125856),(506,14832836817),(507,8264852999535111446559),(508,121510733349021),(513,76473450479738995181469876),(514,1139539913039593677),(515,36574286124867380446691360),(516,12027736550504451858438),(519,1116994972370346041),(522,1058469622188785869),(527,8154402232967904018479),(529,76473450479741744094830799),(531,9335169523212338495688),(532,1139531664219070610),(533,581900130225930512271197724686),(535,1008923428546789520),(536,66499000698567076326113426),(538,9150449851754554531870),(540,9335174031760506552529),(544,1116998273187889209),(546,136903761952921),(550,181424519471114),(554,990912328303599755),(557,1121520016971997386),(560,9150666030035837517881),(561,279794095989347741577211330592),(564,1139539913039519931),(565,986406529988247702),(567,100953275899578734174461966),(568,39881383643377746458808254021031510048),(569,41210936217137444710276021427191939102),(570,64986551913254707258335368),(571,9335133469124001595504),(575,64987289796530653948436616),(576,134700644655253),(578,9335169526511544525017),(583,8265069173412978876431),(584,1040449725315334286),(585,41210936217151951820151936521968410656),(587,8855364983772758269967),(589,986403230916870298),(592,299615645461855750389538013198),(593,8080538682834816122944),(594,1085494517749383337),(598,8855473096552094556231),(599,8486322015906839584791),(600,1117015867454496920),(601,1058466323519627468),(605,8782530966338704681682979587874833),(606,9335137998014544224463),(611,12214337590),(612,986407629500252314),(613,1679546),(615,123709487775768),(617,7859263322892843270280),(619,1139531116342493384),(620,1080981022584717456),(631,1139531116342476954),(632,7416487435122425118868),(634,8523382168583801094294),(635,123709286916241),(636,968387729405624455),(637,8892389116448727556303),(640,1085491220020134100),(641,1013431426891784399),(643,121510599155912),(645,279803768576604373966018437152),(647,123616834470152191827386402),(648,1044962121573064870),(650,9187564043223227007144),(654,139102785249468),(657,15772278987),(668,8892344073855115559072),(674,14094557338),(679,995413729243398294),(684,9335169517714377277593),(685,36572035410387666330664985),(686,10551749296388726538257),(687,8670987648569691291822),(688,86441110935733452277014553),(691,1139531115805499549),(692,98967590625448),(693,76473708761182572614697112),(700,8302021236950171861131),(707,542281211494560396289652293646),(713,11437508292489815449622),(715,8302003221998886633617),(717,542281209391555010140188172302),(718,8265006119717513207839),(719,32946918298133546993516578),(722,986399382491603098),(723,1085484072322023622),(724,9335043406478376927403),(726,76473561187229983072297136),(730,9335137998013872963760),(731,1139543212648005808),(732,1085494517682487497),(733,1058469621383405766),(739,1884387),(740,119861197545673),(743,8670956116774760267930),(744,10551893411576533925905),(745,76472638732920062094139546),(746,123709890977992),(748,557129238669591922964911546399),(750,1013431426757615773),(752,123709890822301),(753,1121498023584948377),(756,8855256894083166822423),(761,132505379938449),(762,9335169526511208628397),(763,297137347494716231541116469282),(766,1139534415481421978),(770,75264155635160452833616006),(772,4482848325663525781442146834940040),(774,1117024664621465768),(775,1139534415279685789),(776,8560329705972183736494),(777,1117024664621220008),(785,8670987648569556943002),(788,9335137998013873062076),(790,626472924366146531271154008233),(791,102809639051279),(795,9335137998014946705584),(796,1139534415279677585),(797,9150296712870456139806),(798,9150449851753615007760),(799,1135039063399170220),(802,1013430876665798801),(806,1139544862318485692),(807,1135043460572840025),(808,8264961062281903988790),(809,69521536658088626178605256),(811,9335137989766931775669),(812,1139543211977146528),(813,16624574865262352122691598),(814,240186664709775253519741476889),(820,76473450479738445626982561),(821,9187564034978970435768),(825,16980222139),(826,1013428127618662560),(827,136355885252788),(828,138554908508340),(830,1058466873409716429),(835,98967926169768),(836,116562259992721),(838,1139539913039519914),(844,1085491220087267537),(851,14351864145614343323654),(852,1058470171944542347),(853,14315123789751604543522),(854,14942159955973048975366),(855,15089733908562725388294),(856,1013430323420307610),(857,1058466322848104590),(858,279807093454649707523289243680),(859,3514655),(860,3547439),(861,15101305018),(862,1013430876934668495),(863,12987016787981905813536),(864,10551929453568162258958),(865,3481873),(866,1013431426891849943),(867,3547409),(868,127008090284239),(869,12549906462),(871,3383583),(874,1121523315238363340),(875,3547423),(876,792358098593123057195991621664),(877,14647165183078376472610),(879,14499591248083033849922),(881,120960977133715),(882,3186983),(884,9335174016365330169934),(885,3350823),(886,3186987),(889,542278793642921171429886263318),(891,3481903),(893,34155991687194967395319822),(894,14647165200672710262850),(895,1589801458478759958),(896,299601136580997818180438376462),(906,3547457),(908,9335174030110903435477),(909,711649014735487006),(910,1035908187906162790),(911,1080944184179867760),(912,702641815480746012),(913,15052993570294320398402),(914,1116991675178483832),(921,7600923336362504347663),(922,3481935),(923,3514703),(926,3449175),(928,9335174030111171870889),(931,76171182131347189529133243),(936,34156139369260889183739936),(939,3383655),(957,1896081971361808440),(961,13872496542763753201720),(962,1445717610041311280),(963,3383631),(965,702640711069343775),(983,864778000343957537),(1004,24181431311140196295327758),(1005,1013430327044595917),(1011,213864340357195),(1018,9150404801458388541468),(1021,23879015370781403396653070),(1043,102264380407942),(1045,864771402066083904),(1048,927821796849270862),(1050,547203653097566359689537773593),(1054,76473561187221736735260878),(1064,138550546104488),(1069,34155991687204313848209440),(1078,1058460275534569670),(1109,65289410557456870878118033),(1140,1139543212648169641),(1168,8523413693231168536710),(1170,11179235868758369755168),(1182,200118431744044),(1184,1080969473349263407),(1189,2629919),(1190,8560329705974331482318),(1193,9150621011627119288416),(1194,9150593972441799458873),(1195,6420237140058287759494),(1198,1292568830941724704),(1199,3449209),(1203,9150593986187708997784),(1205,3383599),(1209,1117015867253014617),(1210,2892063),(1211,279803768724178316658479456278),(1213,1585388571379499040),(1215,3481959),(1216,1058466873409683663),(1223,11142297321521979711530),(1225,3023151),(1226,11806425149669892284448),(1229,1040450275608043655),(1230,1008911880251637793),(1234,118211527385238),(1235,14508844018487257410519054),(1236,10551974489564368805902),(1237,121508920557632),(1238,1139543212648366288),(1241,1121523864993988761),(1242,1139543212648317130),(1243,19647258394216945615552526),(1244,1589806406348177440),(1246,3514721),(1247,2892097),(1248,1085491219751575712),(1249,24181431311148993462222862),(1250,3449143),(1251,1292586425543950368),(1252,66196326350660617758793871),(1254,138548264124550),(1255,120410617782426),(1258,1040449725382910154),(1262,9150512907648506642489),(1265,12618117929806504124441),(1267,8301989711202151415872),(1268,3383607),(1270,240186664156269352916145717279),(1273,195611453197918226425913270294),(1275,1292580927314640918),(1276,132506721067057),(1277,3383639),(1279,2547999),(1286,9150593984536427307062),(1287,2892119),(1288,14315123807345938333762),(1290,986407080079843475),(1291,19647258394225192422604814),(1293,1135044010932306022),(1296,26599578080260235488075790),(1299,13208413754460270542886),(1300,19647110820264355939139598),(1302,14508844000472858901004302),(1303,72846304000435343800713398),(1307,3481969),(1308,123708816728209),(1310,129206173802669),(1314,34156139369243293977493518),(1315,1116998273120780461),(1316,8634062630277010899082),(1317,7084382987553988771984),(1320,968387732895285383),(1321,65289669010057027776749704),(1324,129207784546474),(1326,19647258394225192691040270),(1327,1116976274834137143),(1328,1135044011470029001),(1329,120960977158219),(1331,972895731106103367),(1333,13872496542762075086873),(1334,13208332681418425950255),(1335,139104597278829),(1336,129207784136843),(1337,1058466322848465038),(1338,72846488503903778604712080),(1340,1139543212648317098),(1344,1139544862318485724),(1347,986406529451647123),(1349,279794095952431733781381193750),(1352,990912328639144083),(1353,139104060407989),(1354,134704537428114),(1358,1085497268072218825),(1361,1085491220020134095),(1362,1058466323049865370),(1363,1080959577744744497),(1364,8855301948225745174700),(1366,1116998270905163831),(1368,3449191),(1369,1040449725315760270),(1370,1058469622188712090),(1374,116009685147786),(1376,981902929555538066),(1377,972895731106144403),(1378,118211594494102),(1383,7084401006900703273116),(1386,8080646800015419990166),(1396,702645114417717281),(1399,123709555318944),(1400,123709823721632),(1405,1139539913039519898),(1407,1058466322915647686),(1409,1139544861244612796),(1411,136905573990569),(1413,6715263390866586460175),(1415,1013430876196315281),(1416,127007620407462),(1418,16926990841650492131688462),(1421,1121528813870252208),(1424,710650428004830577800832614425),(1426,29319698112917294823981070),(1429,711654513233231905),(1431,1139539913509396685),(1433,26599578134303431016497166),(1434,29319698112917294823981078),(1435,13577312604388730871887),(1436,12987052816778052313120),(1438,972895730904776839),(1442,118761685926023),(1443,113813011087441),(1445,1139531665762771132),(1446,123709823778849),(1451,1121520017039089872),(1453,10551929453568162258970),(1458,10551893420373029634070),(1460,9298240006267967611082),(1461,10551785325185745502233),(1462,1121523315305160857),(1463,1013428126947156118),(1465,1116992773347090489),(1466,1040450275608092807),(1468,3579082724901046706193),(1470,1058466323049701515),(1474,8670983144970466771151),(1475,100949475365906288218857546),(1477,1121528814205984976),(1478,596758433233301074223644999712),(1480,96718234826095207838384153),(1484,1135030261868929055),(1485,120960976576539),(1488,990912328907743437),(1489,8670987639222433071242),(1491,1058466873409265803),(1494,1139544860908806301),(1496,76171182131347190535807180),(1497,118761685827607),(1499,6774572421017909044438524787998786),(1500,1040450275608019079),(1502,710654055225011279457386168352),(1504,990912328102273183),(1508,102266662387880),(1513,986407080080089238),(1514,1139543212648267957),(1515,136355885252797),(1516,1139547061006074068),(1518,1139547610493149365),(1519,972895731106177177),(1521,1445681871819456526),(1522,1139547061006074073),(1523,10588822942266880737311),(1528,132506990485703),(1534,130305953980587),(1535,9335169526511544533204),(1536,1085496717980950733),(1539,118761685434439),(1540,29319845686869884500394006),(1542,1531950),(1546,1139544861244612669),(1547,1058466873409495179),(1548,1139543212648243401),(1549,1396180209673625622),(1557,819754099772031030),(1558,1040450275608289415),(1564,1139547060938694829),(1566,1040445877025063113),(1570,1139539913106481325),(1571,1139544860908806325),(1572,1139547609687875765),(1573,1103511116020621519),(1575,129206643695786),(1577,120960977551507),(1579,34155733468823776722681870),(1589,76473302842714567560478874),(1590,134702389682322),(1591,972895730300936330),(1592,98416425255046),(1593,71946493676246668789299004826024402958),(1595,1080966174814380079),(1596,67707557569739948162424879),(1598,1040450824827379878),(1599,1040455773166624934),(1602,1058470171944542378),(1603,129206173147179),(1604,129204025663563),(1606,11031603344631304355874),(1607,128107534688406),(1609,127008760782983),(1613,16913186955),(1614,986405979695562898),(1615,1116998272919207993),(1617,8486511180284925698087),(1618,1139531116543705242),(1620,711647911263723535),(1621,927828394320977935),(1622,13577312602188029493265),(1623,12617969311018801094687),(1624,8892398125847945208020),(1626,26296202859679909463449614),(1627,12322934001327489499150),(1629,911186135677808726171221499951),(1630,837756402579759239),(1631,14832787611),(1632,810742502202261534),(1633,1121514518809747640),(1634,1139547061005811892),(1635,864790096045736000),(1637,8486466157489234174016),(1638,65289410570967669760229511),(1641,29319845682389375690997777),(1647,65289927304997658451706002),(1651,13577348635934797389872),(1652,111225640025577860217970735),(1653,8892141388778314014750),(1655,1121528814205984944),(1656,1139547610761617589),(1660,8782716688776668839248514517295126),(1664,1058466322915647630),(1665,1116994972370542679),(1666,1117015867252736089),(1667,8597218685024632193230),(1673,1008911880251736097),(1674,1499166),(1677,8855364996965891448886),(1681,7600878300365559554063),(1687,1013430876397363345),(1689,981899631557959818),(1691,1135033563759697991),(1693,9150666051479267508390),(1694,1135043460975173737),(1695,76473708761182573218447534),(1696,9150296691430516383774),(1697,9298240006267967209642),(1698,6715326496793754263686),(1699,1139540463198101692),(1701,124806650757288),(1703,9298280541963484332243),(1704,123615100178952994481725446),(1708,136903225057464),(1711,8486430102296889712670),(1712,810742502202212376),(1715,927840490828922958),(1716,8486430115490425069607),(1718,75264524642109965081100456),(1722,963870386016215063),(1724,1008893188151312417),(1725,810742502202146832),(1726,9150620988537844391975),(1727,12322780866295170981919),(1728,100949106358957323512569887),(1730,3367548648892260790728930442054176270729756678),(1731,1139539913509134509),(1732,11806425149670160719904),(1733,11806208974138932191257),(1734,968367938397724810),(1736,23878056036510077672480790),(1739,4868293345967603203088656224075916),(1741,12322888959833724805134),(1744,1058470171944239243),(1746,1058466873409659027),(1747,1058466322915647623),(1750,1085496717511073962),(1753,117570471175457090184601610),(1754,9335137998015349260457),(1761,1139531666568159420),(1764,1121528814205984849),(1768,1085497268072161446),(1770,1139543212648169648),(1771,963870386419859479),(1772,14508844018487257410486286),(1776,9335174030110903435433),(1777,1085497268072161425),(1784,195614474737631948811117150223),(1785,15237406969485557424159),(1788,3579060206902842753046),(1791,1121528812259319953),(1795,10551893420373096783894),(1797,1139547609419391129),(1800,75263602025642968384438417),(1804,111225344855148633803726895),(1805,1062978719373934731),(1806,9335137998015349203089),(1807,279807093454708262015361998880),(1808,747778050492341194612722188326),(1810,279803768724178326555694850080),(1814,123314123386407213708361757),(1815,136904768684089),(1816,1693419986250825779),(1818,1121528813870317752),(1821,75264155639664602150125704),(1823,96723363809083132045811744),(1833,9150512902143969075257),(1834,74960116241692341310070841),(1836,1080962878159519856),(1841,837755299107708959),(1842,12322861933837510909966),(1843,113648177709826069249294392),(1844,927843788423290895),(1845,1135030262004154401),(1848,8670956114573656211590),(1856,1116994972370608217),(1858,1053965470993203233),(1863,1040449725315760209),(1864,279803768576604378913216659487),(1867,1058470170803527819),(1868,8670987639219748421766),(1878,1139534415481471184),(1880,1117010367815549017),(1882,9150666047630171045977),(1883,1134993977985212441),(1884,8855148809893817745441),(1895,100949475365906288218857486),(1899,2064567),(1901,1139531116342124698),(1916,76473561115163589048770715),(1919,65289853522512868277403784),(1921,596758434229898198144056254608),(1923,34154552733070276633559054),(1925,990912328974688403),(1926,8892371093803612315831),(1927,1058466873409683595),(1933,7600743172038122463310),(1934,837755302798958625),(1936,74962256293718157952106630),(1937,7969961829224621981831),(1938,1013430876934234265),(1939,972895731106586825),(1940,1139547059932266605),(1942,8671010166567827783815),(1944,534854175943384603354314457224),(1945,1058470171273437386),(1947,118761685377159),(1950,1135012669682884639),(1953,279803768724178321057532600345),(1954,1013428676904624273),(1957,16926990787607296603275286),(1959,1139543212648112304),(1960,8855364983771751915550),(1965,1085469776858718353),(1969,8855473083357954695207),(1970,747778050270980265729415569450),(1971,70424098443154900029923360),(1974,594269252609454745176567570470),(1975,195611453197918226425913270297),(1978,76473708761182573486997692),(1979,1121528814205796521),(1980,4178651795082777512440015679045646),(1982,1085496716772851885),(1985,255039526407083772286255489046),(1987,10551893412126692392977),(1991,119861197004935),(1994,1504311682318065678),(1996,1499182),(1997,11806740428032691372064),(2005,14508844018487257410486289),(2006,279803768576604364068803043350),(2009,1950076232918024206),(2011,1139539912234213546),(2013,1139547609688113333),(2015,9335137963375833579550),(2018,1302574),(2024,100610615795727),(2028,1139534415279677597),(2033,76473745654671270729228504)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521676 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b221f4c6c9117d 0x22fc463867302ce 0x1cd44bf8d7f05e2 0x75438883e507c6) (w 0xf541ed870d13f6 0x121e0a788cb05da 0x12de46683610d96 0xf8c6bf83e903a9)) (q (w 0x231c4fd878707ca 0x233a178c75705e2 0x11a446743e9896e 0xbc40ea801707a6) (w 0x129c45f41d593f6 0x10f432588c515fe 0xbe42f7843700b2 0x233c00b86731366))) (q (q (w 0x21c0fe88be85e3 0x49c04482f9041e 0x37417888c1080a 0x2e441ab83970f7e) (w 0x233c1ea848707b2 0xf9c1f283e3002e 0x1c340a788cb05da 0x201442c81d50ed6)) (q (w 0x229c1f483c5114e 0x223c1dc88591192 0xdca0a7c88f0786 0x306428041d58b76) (w 0x223a178c3ef0b1a 0x53e0a788750782 0xf5636483f513a9 0x5a1f1c5d51545)))) (q (q (q (w 0x52c3d743e5858e 0xf3c00b83e50f16 0x19521f2c1d30372 0x114c00b43e78be6) (w 0x6fa1f4c3930c42 0x1bb412c43ef92ba 0xd9c1b486ab0dca 0x362416a82598552)) (q (w 0x20941768f65132a 0x1a8a21bce691132 0x9241cb8dd10642 0xb72243c2d507b2) (w 0x1f645e484490576 0x1954190849f17aa 0xb847a781551b6a 0x10dc450862b090e))) (q (q (w 0x1b4c36786f70e1a 0x22944518e69037e 0x6e4014888d1122 0x1c41dd8341002e) (w 0x642eb83c70042 0xaee33882f882ab 0x181c05a8c0110a2 0x298434786910b8e)) (q (w 0x229400c80171c6a 0xdec2fd85ea85bb 0x2d1420e8bb9157a 0x10442ea864e886f) (w 0x13a427a8521025a 0x12de29681831e16 0x6ec368865f06e9 0x54c0b48eb7037e))))) (q (q (q (q (w 0x193c1b2858b156a 0x229400c80171272 0xfa21bac7d51036 0x162c5ab8ab508f2) (w 0x1cd42048bb687d3 0x26a436f86d30e4e 0x244425385410a7a 0x11941ba8a1b07d2)) (q (w 0x248c452850d002e 0x1b2447180190bae 0x17bc3ea881b0a5a 0x306c3404375829e) (w 0x16fa1f4c95f138a 0x7040e98eb70b1e 0x193c1b283e90da2 0xbe42ff8b111272))) (q (q (w 0x1f542f7809f06ea 0xf0c09b85eb0042 0x2af440d888b022e 0x2dd46168bb909c6) (w 0x27340098b45083a 0x1b2447188a5002e 0xbcc1ca43758a5a 0xf0431f8241147a)) (q (w 0x64310847d114a 0x13344ce89f28813 0xf1451781931036 0xf0c1b0802104c6) (w 0x22f445280051116 0x64e2fd85eb0492 0xee41e08d4f1272 0x104429481170812)))) (q (q (q (w 0x1884271847d05f2 0x61422e8b7d182e 0x229400b8375053e 0x14b436488e30032) (w 0x847a1891086eb 0x1f5440d83c30baa 0x4b409d8411126e 0x1604290888b0766)) (q (w 0x13a450a84b709ea 0x238c1ba81831e16 0x14b445280170d92 0x147c2a2842086eb) (w 0x20d43ea4421806a 0x4dc2be89111036 0x27342298ab5027e 0x5c27184e905f2))) (q (q (w 0x238c29084b78032 0x14b400b84210b9e 0xdd41e18021126e 0x22f2210c8a50032) (w 0x1f5408384c58772 0x273409f81371036 0x133649b888b114a 0x2444107828b1d6d)) (q (w 0x206c7a183fb0892 0x1604290857f0faa 0x3c2c274812d0276 0xfb45d888e3099a) (w 0x14b400b81170842 0xf0c0108251126e 0x24b445280190b8e 0x1492210c88b06ea)))))) (q (q (q (q (q (w 0xf1445244cd8a5a 0x39ac49282d689eb 0x169414789110b02 0x114c3118ab50afa) (w 0x27c294841305f2 0x24dc29684f51036 0x8412884cd09c6 0x229400c85c70786)) (q (w 0x5c4458375125a 0x14f459e88e28a7b 0x108426684e9139a 0x369a210c52d002e) (w 0x13365d884571e66 0x74c3d6803f1e61 0x2dac0df855d0faa 0xa3c52c453d8fee))) (q (q (w 0x14f436986f705ae 0x171c296801907e6 0x1d1c1ba892d04a2 0x5c26688e3013e) (w 0xdd42e383c30042 0x14b456a88a50032 0x206c0c1817b02d2 0x14f600b88a50302)) (q (w 0x27cc2f78e2f1a79 0x198c75b8ab10bb6 0x70c32d87d50da2 0x27c29e8117026e) (w 0x273440d84cd11c6 0x5a40bd81830302 0xf0c01082510842 0x229400c8017126e)))) (q (q (q (w 0xdd449685c70a5a 0xd5c16e41c39116 0x8444f982dd9272 0x1f5412888e31d6e) (w 0xb409b802114e6 0x6408b83c3006a 0x5ec1ba892d0a5a 0x5c45281811036)) (q (w 0x15d453387fa8843 0xb5c14786250892 0x27c0df86d30dee 0x2e6229ec16904a2) (w 0x169a29cc1d30a72 0x106422b852709c6 0x8429c853d11c6 0x60440d84210786))) (q (q (w 0x24b429688a502f6 0x5c00c8c011116 0x14a2210c3750b8e 0x2f4c17c453d8a5a) (w 0x171c600853d0826 0x5c00c852d06ea 0x15061e2881a8a7b 0x15760ef835f13e5)) (q (w 0x206c471858b898a 0x4dc09f86b30faa 0x94429e8117005a 0x273421083c30042) (w 0x70c445892d114a 0x10861ba80170032 0x4ec3ea858b1035 0x15144718117025a))))) (q (q (q (q (w 0x229400b818309d2 0x300449682510a9e 0x3c2c1ba85c70032 0x303400b88a509d2) (w 0x222c45281c30842 0x70c22e8e968387 0x171c4528019002e 0x70e45283c106ea)) (q (w 0x362a1bac3c31149 0x10860ef85611296 0x1b3c3c3846f1c0d 0x67416e446f813e) (w 0x1124237870d07ae 0x238c21087d50616 0x114c76b888b08ae 0x244216ec019002e))) (q (q (w 0x74c29c81e70d62 0xf1445e881b05ba 0x5c22988a50772 0xb761ba80210032) (w 0x22940f383e51221 0x13121f2c8a5098a 0xdcc237870d1b12 0x27c1f28c571222)) (q (w 0x114c22481c3114a 0x8400b845711c6 0xe5c16e893706ea 0xe3445285410032) (w 0x257c53542dd914a 0x6ec1f2c6d10cbe 0x1f5449c809f0ac2 0xc2c1e980211cd6)))) (q (q (q (w 0x27345a283c306e6 0x5a40bd81830aea 0x114c76b888b0386 0x6422b88e308ba) (w 0x5c45283c51036 0x2d14033837a8377 0x14e6274846a88df 0xc2c23789cd18e2)) (q (w 0xc5404f81750faa 0xee41ca8021117a 0xf1440d81bb06ea 0x117422b88e305ba) (w 0x229400c801708a6 0x64a0ddced71116 0x238c49c84111766 0x102415e8a610b8e))) (q (q (w 0xee427182f90c4a 0x640c28b7d182e 0x5c45281bb1dae 0x24e42688b208327) (w 0x37c20481c1048a 0x15f41dc88bd03be 0x1f544528019002e 0x2c445178e3e848b)) (q (w 0x189445e85c706be 0x222c45280190772 0x2d9475b86cf0e1a 0x27c122816902f6) (w 0xf0c09f80211036 0x31bc3ea88e3022e 0x104c03381fd0a52 0x2d1479b84e305f2))))))) (q (q (q (q (q (q (w 0x3b5c0e18193139a 0x22940dd8a870032 0xf942ad4193802e 0x6043fb881b16d6) (w 0x229400b816902f6 0x206c5908560848b 0xf1401081f90812 0xee41e183f5117a)) (q (w 0x24e4122857f0afa 0xf4c47189110faa 0x64c0b383730616 0x6ec76b888b0386) (w 0x2c920c9c017114a 0x244473584a70c5e 0x16f215ec81b02d2 0x24e412287d50aa2))) (q (q (w 0x369c47182bd16ae 0x54c2be8bc1139a 0x313c23e8937182e 0x3b5c44581c31b5a) (w 0x6ec54380190c42 0x64e0c98017114a 0x101c2d7865f0dfd 0xd9408c81e10377)) (q (w 0x15841f28b14848b 0x3adc24e88e3013e 0x24441b9858f1e6e 0x840e18365048a) (w 0x104c2be85810536 0xbe403387d50232 0x2a1c116857f09c6 0x64452829f002e)))) (q (q (q (w 0x206c76b888b0326 0x154c06f42bd89ea 0x138c17c82bd1272 0x229400b857f0afa) (w 0x64c45283930032 0x2d1427182f881bf 0xe4c45242bd80ce 0xb7600b857d0326)) (q (w 0x24dc25b8bb901a1 0xa6c0108ed71116 0x3cdc52888e307da 0x2a1c1168b450ae2) (w 0x64452829f002e 0x34606f82dd0326 0x3446008d4f0b8d 0x5c543822d168a))) (q (q (w 0x64c00c88a5053e 0x1e42be40d181be 0x5c60085c70726 0xb761f688a50032) (w 0xf4043839d11c5 0x1c4c4b589bd05a6 0x8240fc8b910e1a 0x171c20e83b9117a)) (q (w 0xa3c76b888b0386 0x2a1c116829b0042 0xfcc00c88a5053e 0x1f5400b845b1222) (w 0xb7449b80d10aae 0x206a0fcc19301be 0x82470c87af0226 0x189c0a98bc1117a))))) (q (q (q (q (w 0x213c30e8b690772 0x1334471814f1246 0x244416e893703f2 0x84068845b0aae) (w 0x5c543822d0536 0x64c00c88a5053e 0x65c40d40d181be 0x65e1dc88a48227)) (q (w 0x1c0437a865f0ef5 0x15020fcc36105ae 0x70c0fc82dd813e 0x841478ed71116) (w 0x6445281930536 0x65c45e80d11272 0xbac1f387ac83f3 0xb7416982e10412))) (q (q (w 0x185c34287810d72 0x10742f585ed0bde 0x7e41248251125a 0xa6c010828f0386) (w 0xa7c00b8a87045a 0xfcc0c98019114a 0x65c45e836101be 0x34449c8ed71116)) (q (w 0x24dc089891081a3 0x2cc3d6899d0fee 0xcec19f85a7096a 0x238c20c8da7093a) (w 0xfb41f9819701a2 0x5c543822d01be 0xa6c010829f051e 0x2ce00c88a50326)))) (q (q (q (w 0x127c2558f03126d 0x186c45e82eb0092 0xa6c010809f17fa 0x115c47188a50326) (w 0x1eb400c80170166 0x10da024c8a50772 0x9443ea892d0616 0x1ae436b82d70ac2)) (q (w 0x24b2068c8e3013e 0x37e12482510bda 0x5bc08c836f0fa9 0x1ce424683fb01be) (w 0x70c748893701a2 0xa7c1478ed71116 0x27c30d84530892 0x22940c9829b0042))) (q (q (w 0x5c059845711c6 0x79c26240d18032 0x22f2068c8a501a2 0x6e40ef8eb70426) (w 0x83c1fd80de8227 0x88c08980df82de 0x344488814b0faa 0xa3c76b888b0092)) (q (w 0x27c0dc861b0892 0x22940c9829b0042 0x5c059845711c6 0x27c06f40498032) (w 0x784089891081a3 0x153a068c11901a2 0x13a406887d51b1a 0x222c02489cd1e16)))))) (q (q (q (q (q (w 0x8414f828f1dae 0x114c22488a50536 0x115c47181930c36 0x150400c80170166) (w 0x444b4049914a 0x22843ca8995040a 0x8444689ad0122 0x74c22089a5191e)) (q (w 0xbe444883cb077e 0x2bec35981d10792 0x12428680190262 0x1f7c44c80291146) (w 0x5c04383c50082 0x2ee42e340b3829e 0x6400b8d3f090a 0x2652068c0290092))) (q (q (w 0x228c44b81c70002 0x22343ef88990052 0x96c31c40df829e 0x1e5406888a101be) (w 0x110401088910122 0xf2c1df84f902a2 0x12428680191a2a 0x6dc02080290372)) (q (w 0x5c04383c50166 0x15f462981868123 0x3462b7854e8167 0x115c2af8ab30b8d) (w 0x6400b80211cd2 0x3a0412240df810e 0x13a441380670f76 0x1aec190854f112e)))) (q (q (q (w 0x228c02480170b02 0xb6c07241518052 0xb2c20980430072 0xdec5ec8827134a) (w 0xa402484e309d2 0x5c22b84cb0082 0x2dac3dd40e58032 0x14b41858169177a)) (q (w 0x1e54072852508d6 0x2cc22b8891011e 0x984220887102a2 0xef41e384cb111a) (w 0x228c02087df01be 0x6400b80291002 0x39604880870092 0x2b141c68dc305f1))) (q (q (w 0x205a0a8c52508d6 0x27c06988131a82 0x189c30a85e50926 0x1464247811117ca) (w 0x14b412d830b07a6 0x115c39984530092 0x1c6a069c019002e 0x14a42098831013e)) (q (w 0x269464789ad01a6 0x84785815106f6 0x1241dc83c301a2 0x115c22980e50122) (w 0x87a069c019002e 0x32ac0a8c2c30772 0x9746b44193810e 0x124c04f84728387))))) (q (q (q (q (w 0x81610f82c283f3 0x64a109c36f12ce 0x16344d280670086 0xe4c098857d05f2) (w 0x294465585670c4a 0x34c1e180210122 0x6400b8469010e 0x84a111c0e50092)) (q (w 0xf4c271856d0086 0x2ee4295836f06e6 0x11a411185c7083a 0x32ac02485670772) (w 0xf0c010809114a2 0x21c07280d3002e 0x34c54382a70032 0x34e00c801701ca))) (q (q (w 0x20c2072ca87054d 0x187a111c71b0c5e 0x27c31d425d98d6 0x3c9a0fcc49303f2) (w 0xac410f8d970a3a 0x974042838b0772 0x4b427480871b0e 0x16642c681830786)) (q (w 0x9766558f0b0642 0x148418084430585 0x171c1dc8411043e 0xc840108cab04ba) (w 0x4c41e1858d0b32 0x60c78584e9025a 0x39422984570446 0x12400c801718e2)))) (q (q (q (w 0x88e1e280d3010e 0x225c122c5430489 0x21c440087bb0b02 0x4ec096857b0bfa) (w 0x209c27480fd027a 0x12400b80291146 0x7e207ec0d30446 0x10f421d8aa90d22)) (q (w 0x64c10f84d501c2 0x2146558087091e 0x13da09ec7af0e66 0x138c66f41f989c6) (w 0x1c12d85bd09ee 0x4f6588813c8447 0x29cc019802709aa 0xf0c0108087006a))) (q (q (w 0x5c0bd813f0032 0x97606980fd026e 0x9745ea83090011 0x88c1dc821f01c2) (w 0x29cc1e180211956 0x9c09b8087006a 0x3f40698143027e 0x5ec04280190092)) (q (w 0x640248c45002e 0x32ac111817b02a2 0xd453983c30042 0x4fc0138137010e) (w 0x12407e80d30286 0x5a0a8c0170032 0x84a111c0190d1a 0x32fc0e58cdf0772)))))))) (q (q (q (q (q (q (q (w 0x88c0a8858d0b22 0x9c0a180070092 0xf0c0108cab026e 0x3f401a8a73027e) (w 0x5ec043801901a6 0x4f20a8c393002e 0xcc01382050be6 0xf0c0108cab026e)) (q (w 0x34c01a8a73027e 0x2bec09882f9010e 0x3f400b801902a2 0x1241d483ab0772) (w 0x84e27b85bc8397 0xf0c0108cab0396 0x6401a8a73027e 0x3f40248131010e))) (q (q (w 0x5c0a8857b0a36 0x10a41ca425d81a6 0x15f412e86a317fa 0xd45398143000e) (w 0x544043801901a6 0x97607e8049002e 0x4f60c983b90279 0x9c09f86330c56)) (q (w 0xd453981370066 0x34c1e18021010e 0x54457d813105f2 0x16642c680fd0032) (w 0x64e024801704ba 0x31b409e82970729 0x72c102869f0be6 0x9c0a180070772)))) (q (q (q (w 0x8465581370066 0xd4539813f0786 0x4c417c808701a6 0x3f400c815115f6) (w 0x5c12e85990b1a 0x156a013c1930092 0x53c6a886af0632 0x53c7168244827b)) (q (w 0x163412d821282a3 0x109409e8151112e 0x23c04a82f90f2a 0x22443ef813115f6) (w 0x32f443888010f76 0x228c41288990082 0x4dc53980270052 0x4c0a1813f006a))) (q (q (w 0x6400b80d301fa 0x10c2009c0870092 0x163412d85bd03f2 0x5ac7a540278016) (w 0xb7c6d986a70492 0xe6417082f50d56 0x40ce83db055e 0x26c3ca8027112e)) (q (w 0x21c444881d9011e 0x2acc450888d0882 0x171c31583bd078e 0x37c14e81cd0c42) (w 0x21c024850d1002 0x5c009845d00ae 0x209401488a30032 0x53c02087df1132))))) (q (q (q (q (w 0x225c74081ba806b 0x1aec008887106ca 0xf2408b87bb0b02 0xd40488133174e) (w 0x6400b80291146 0x66a01ac0130092 0x17bc24b8e1f13ba 0x98c2e384110bd6)) (q (w 0x123c11e805f1d2e 0x8418f832b0e66 0xf0c1e083950256 0x189c315869b078a) (w 0x1acc2c0858d0642 0x159c11186210772 0xd414f8185182e 0x4c002800b08ba))) (q (q (w 0x12400c8017010e 0x27741e986908027 0x21da01ac3570782 0x2461cb81a10782) (w 0x189c65d85ef0069 0x31cc3ba83cf15f6 0x53c41788d705da 0x1ba41e08e52806b)) (q (w 0x1a8c2c085af0a5a 0x4c1478a5d072e 0x2772069c3cf0092 0x1a8c1e0856f1986) (w 0x2bec09882f906ae 0x6431080170092 0x1d5401a80d30122 0x5c1e782ed18e6)))) (q (q (q (w 0x235c00980490032 0x22a201ac14f105e 0x277201ac0350772 0x2bec0ad83c10772) (w 0x24401a88de8123 0x5c0248019100e 0x330c2538460806b 0x3952048c3570b0e)) (q (w 0x1174738882b0472 0x37e74b80e481a7 0x1a3c30f86970729 0x34c116822f07a6) (w 0xd5c6c380df08ba 0x3d9c2f540df95f6 0x8f402f826308c2 0x189c34d8395063e))) (q (q (w 0xa7c60b86210b02 0x171c118841108ba 0x244274835701be 0x6457d813105f2) (w 0x24600b80130092 0x17fc00485c71b0d 0xf4c348805f0c16 0x3f61ab8067193e)) (q (w 0x31c06981b50461 0xac4274866b01be 0x3f4048862b07c2 0x8401a83c10772) (w 0x2bec35982f90786 0x12400c80170262 0x34c072403586ae 0xc2c15e83b90782)))))) (q (q (q (q (q (w 0x6400b8c39193e 0x12433983b90782 0x330c2ba80e48123 0x24406e82f901fa) (w 0x6140c183570032 0xe341dc83c1002e 0x1a8a048c0490ce6 0x24401a40c78ae6)) (q (w 0x19c0218292806b 0x127c10f8d968087 0x13a406885871b1a 0x214021822d01ca) (w 0x4c1c586a30b32 0x16ac14b829b053e 0x6457d813105f2 0x392042c049002e))) (q (q (w 0x2145fe85670086 0x2bec35982f911be 0xa7c02480170262 0x10e2d58019052e) (w 0x200a042c4e50215 0x7d43de879703ba 0x7ec4dc83628123 0x37e587837281a7)) (q (w 0x78448881131149 0x1eb2072c4f51036 0x7840ee8911028e 0x5a07ec81b1d6e) (w 0xf1440b40e581ca 0x2f52085c7d103be 0x2ff45ec4113829a 0x50e29985b2827b)))) (q (q (q (w 0x100a0a6c3c710e1 0x13a400b41138226 0x54609685570a4a 0x14342f481a50de5) (w 0x27fc0de4193921a 0xd3c486419b8692 0x24320d0c5810b1a 0x10c1ca41b58b1a)) (q (w 0x10843d482e1072e 0x2de401a815d1452 0x4ac06083b90fa2 0x45c09d812d102e) (w 0x344010890d11be 0x3b6c2a284490b02 0x3c2c57d83c30bfa 0x2df438f8183150e))) (q (q (w 0x24dc00b8103110e 0x1a6c31040358026 0x61460b845d072a 0xd4274871f053e) (w 0x157201ac017126e 0x60c45040438232 0x24340a587a88183 0x205c75c81db03ae)) (q (w 0x163c48640d18fe6 0x24340d280a08207 0x2c638846a8143 0x5760608105000e) (w 0x3440f3828b1219 0xc6c00e41bb902e 0x384200ec0c11142 0x39643e88461088a))))) (q (q (q (q (w 0x125c3198175196a 0xf141c4869f102e 0xf0c0108cd30f52 0x1fcc48688b903e6) (w 0x24dc76d85fd0772 0x237c524815d11e2 0x16044438449003a 0xc7418d89cf0afe)) (q (w 0x31c408288a11522 0x2c003831501f2 0x13471d401d8182 0x6840508935088a) (w 0x127c1fd84ad0e96 0x1b042cd820f0d9e 0x205c24b8887024e 0x334c3d483c50782))) (q (q (w 0x23c446f8581121a 0x17f42778afb0143 0xf0c0108a91126e 0x15142bf84490032) (w 0xee401a80f98182 0x57600e8019000e 0x83c1fd827f0959 0x1a7422488df0c2a)) (q (w 0x304003857d1b4a 0x68644381270042 0x36c2ff85c7003d 0x14b475a8e0b0d16) (w 0x23c42d581930de6 0x49c0d0856f036a 0xf141e08817110e 0x13a427388f105f2)))) (q (q (q (w 0x30457d83c302ba 0x2eb20aec9370032 0x5741e280d10b32 0xee445c415d926e) (w 0x620c9c81703ce 0xf0c45041a18d66 0x1c05c81a0836b 0xf140da80c10016)) (q (w 0x1acc1a98afe8343 0x72e26e8019036b 0x163c06583b1042d 0x64c068810b121a) (w 0x22e41e288170396 0x139c06086890772 0x221c27488f101f6 0x151445081a10782))) (q (q (w 0x17f405040cb8182 0x11240dd82f90cf2 0x273c2bf88b90a0a 0xf141dc846b1522) (w 0x1c0058c710182 0x32c18d801d020a 0x3e200ec3c30042 0xee445c83c50376)) (q (w 0x64c08181b08143 0x3461e281d301a2 0x17fc2be858d1d69 0x24842f582f90c36) (w 0x9247b183fb080a 0x2ccc0448019126e 0x139c07d80d102de 0x23c409380a109ba))))))) (q (q (q (q (q (q (w 0xa3c00383c1110e 0xf1440b809f072a 0x30400e83c30042 0x2922050c0cb11be) (w 0x7405084e9006a 0x32c060800b000e 0xd61e08886803b 0x740ae81c50af5)) (q (w 0x108401a40a18182 0x101417c80db0fa2 0xf1440b83c30042 0xe9433b88b91cb2) (w 0x24dc0ae83a10752 0xe5c06588df0032 0x28427384e9003a 0xec03b401d9142))) (q (q (w 0x4b42924035829e 0x1de0a786ac8077 0x2842050c14f0df9 0x53c39140c1829e) (w 0x3460a786a68197 0x354207cc14f0499 0x53c6c24103829e 0x42e0a78db2820b)) (q (w 0xa0aec14f1c59 0x53c6f84003829e 0x6860a78c728327 0x13a0ddc14f0565) (w 0x53c03d404f829e 0x7160a784ba80f7 0xfda000c14f0001 0x96a09ac1350372)))) (q (q (q (w 0x78432e414f8d8a 0x776002846e8397 0x78609389f716b5 0x7ce2e386a90031) (w 0x7d622c857d07aa 0x6d4360849f138d 0x2c0fa8c9c836b 0x61444f41f588b2)) (q (w 0xc0c44b41f983ea 0x88c3ef84b303b6 0x614037889f114a 0x20040fa817903a6) (w 0x5e60fa817f030a 0x7d40c2817f1001 0x1604604889683b7 0x78426e8981170a))) (q (q (w 0xfec0c28169024e 0x5e424c849f093a 0x1c4559801503b6 0x7e403786210156) (w 0x7cc0fa806908b2 0x1c40fa818510e2 0x1a46d28e9880d3 0x1be62980690462)) (q (w 0x1a0a0bcc1971179 0xa20cbc3610b26 0x241426e84c90302 0x14345d041818aca) (w 0xfd424a41db920a 0x76e482844f03b6 0x1bac50d8fad04ad 0x10041fe80cb0bd6))))) (q (q (q (q (w 0x79c0ed88e31a6e 0x244423281811036 0xd7c3ea8563088a 0xd24124802304da) (w 0x137c2968923069a 0x160433e402387f6 0x1b3c3a585af0032 0x64a0c0c1e70a1a)) (q (w 0x7040de809b0206 0x79c6fc80cb0302 0x158c222891108ca 0x137c296884f1246) (w 0x82081c90509c2 0x222a0c0c09f06ea 0x19944e280230782 0x288459986d1114a))) (q (q (w 0x238c29681810382 0x2cca011c7d503be 0x40c48881e70302 0x14b447180230ac6) (w 0x40e2c68bd48047 0x1ba0c0c0d10d55 0x22f20c9cda708ae 0x7a0edc81b03ce)) (q (w 0x129c2cd401f9a96 0x7ce14e8e1a83c3 0x7d636484b10965 0xf4193842d0bed) (w 0x1c343a583d907b6 0xd9408c819a83f3 0x7ee5ea8c2a8337 0xcd2102c3090949)))) (q (q (q (w 0x2002107c137007e 0xefc13342179cc6 0x8be26787c6843f 0x9363d681e90fed) (w 0x51c10f83b9112d 0x96e2a68f4484af 0x3f206fc0df0b81 0x96c0e980df060e)) (q (w 0x87c1178257026a 0x172433a40df877e 0x74c2f085a10b1e 0xefc06f8d791656) (w 0x170c135804881fb 0x37c6bc80fd0b82 0x178206fc1d3077e 0x163c2e280fd8b92))) (q (q (w 0x12209ac5510b82 0x15442e081350176 0x149205dc1d301be 0x33a06fcf311dfe) (w 0x85a067c0b10176 0x2ec067880d0772 0x155c70540b18162 0x124403586c88177)) (q (w 0x155409b8ccc80d7 0x4d620882f8819f 0x582058c3bf0161 0x29401883c516de) (w 0x582018c13f0162 0x194a0b0c0b1078a 0x19c2a88f2516ea 0x7c40148a46843f)))))) (q (q (q (q (q (w 0x59406f84d3033e 0x1c0588bdf0312 0x87c0b0803f03a2 0xf241e284f90796) (w 0xc60e9813f0062 0x386074847b01c1 0xf1401884cb0615 0x640a783ea8063)) (q (w 0x2dd420e8ac10092 0xc409f80070162 0x440a785c081d3 0x7dc0e98049002e) (w 0xc405280190162 0x29636285c48023 0x51c2cb818b0b86 0x2ba0b0c007000a))) (q (q (w 0x5c45608d330826 0x2be09f8007000a 0x2ba43cb81e90fc1 0x2c40fb84cf015e) (w 0x2e8c27c81d10062 0x3a42e380050032 0x4fc00883c50796 0x15422f40af83a6)) (q (w 0x20c0b88ac11a66 0x645d180af02c2 0x7441e583c509f2 0x2c40e985c70022) (w 0xc409f8007000a 0x19c1fc400581d2 0x1405881111a26 0x2d34008c1d3014a)))) (q (q (q (w 0x1560bd80408063 0x54c74240839a26 0x10405880051a26 0x44468980110616) (w 0x4605880050062 0xbe4004841314a5 0x38a057c08100fe 0x43c05780e99e6e)) (q (w 0x44107815f02ca 0x344c4ce8137007e 0x2c40e980310222 0xfc0744011800a) (w 0x17144ce403183a6 0x1405881d30062 0x3a62e281108063 0x1405881d30062))) (q (q (w 0x2c40e980e88063 0x6a406740e9800a 0x2ba067c5bf0bc2 0x83c0b2815f021e) (w 0x4dc067899d007e 0x2c40e9803101d2 0x17146894031800a 0x1405881d30062)) (q (w 0x38c0088f8e8063 0xc2c04081d3007e 0x1544058899d1a26 0x242008c0050062) (w 0x444018c7af028e 0x4600280b10022 0x28c2a885e10b81 0x2c40e98091133a))))) (q (q (q (q (w 0x2be008843f000a 0xfc08881470f5d 0xfe00280b1015e 0x2be00280b10061) (w 0x163c2f084ed1e45 0x57c003810f0b82 0x74c0578551026e 0x4dc2a880df007e)) (q (w 0xfc00381d3015e 0x11e43518048815f 0xa0400482c1019f 0xbe4070820f02ca) (w 0x57c0878f3700ce 0x344c088803f026e 0x74c058899d0022 0xbe40e78005015e))) (q (q (w 0x43c0038067168a 0xfc0e9813702be 0x140578d130222 0x1a7402440098162) (w 0x24185847907ea 0x2bc05880110222 0x152c2ab8bd7000a 0x1405781110012)) (q (w 0xc2c1fa80cf0162 0x2bc08880090022 0x2442002c0b1000a 0x5f429c400983b6) (w 0x163c2bd40118276 0x162427b824c807f 0x133c0e985c10b8a 0x15e4574882a815f)))) (q (q (q (w 0x151c1b986c50c8a 0x17f40088005015e 0x2c42358133007e 0x7ac13c821c807f) (w 0x5fc0b884a30e42 0x4400280b1007e 0x2be00281b6807f 0x7ac6b0814b1af5)) (q (w 0x8e411b823503de 0x33e00880050e42 0x14a42e284330935 0x4cc2a881d100da) (w 0x13dc0528d2e80db 0x33c0368ae9014b 0x2943cb40cf83a6 0x20ac03684cf03d2))) (q (q (w 0x1405880cf0fc2 0x2bc35881d30022 0x460e9803f09c6 0x170201fcac505f1) (w 0x206a036c37301fa 0x76440040a59e7a 0x4400b40af8fbe 0x33e02081c68023)) (q (w 0x2232008c0110162 0x44057c041015e 0xe8c0d640118162 0xc7c1ca40df821a) (w 0xa54071c3c101c3 0xe9c05e823f02ee 0x140e9824100fe 0x267468981110022))))))))) (q (q (q (q (q (q (q (q (w 0x37c071407f8162 0x2205ec1d30022 0x5dc00580bd0756 0x4405881111a26) (w 0x2c14f8e848017 0x1822005c0b10022 0x3c02584750502 0x4b408480df035e)) (q (w 0x74c005823f02e6 0x344c0888011000a 0x2e03f80b1133a 0xbe4007831b0109) (w 0x4b408488ab0096 0x8fc185847f02e6 0x1fc005807d0102 0x74c0888d13133a))) (q (q (w 0x1600880050162 0x2c400281490061 0x8740f280488017 0x3e05880050016) (w 0x171457782c700d9 0x87400780a30aa2 0x74c00880050016 0x1600883c50162)) (q (w 0x22ba005c50902c5 0x127c5c6400f8036 0x1cf40cb85128023 0x5ba00dc95f138a) (w 0x1c3436c4031813e 0x89c11282d68097 0x1afc1a788e080db 0x1fe5f386c080fb)))) (q (q (q (w 0x3e1a040c53b0195 0x21638687950d9e 0x22a447086d910ed 0x306428383d48147) (w 0x28ba058c6c90846 0x8ac63f40bd8822 0x14b4364897281bf 0x3a60438b2481c7)) (q (w 0x3f6364841703a9 0x1b24035852d01d1 0x129c0fc864a81d3 0x43e27e84ee821b) (w 0x16dc7a782f90b5a 0x16045ec412d816e 0x3bc254842f0b62 0x18ac44888970f2a))) (q (q (w 0xc845ea4133914a 0x1d540998de31eb6 0x5a409682e100f6 0x2264412862b0042) (w 0x2294448814d02aa 0x2f5209bc341002e 0x1c4c5e489bd12f6 0x4ee36c82fd00a6)) (q (w 0x4ec38989bd0265 0x1e5425488a50db2 0x22444518871112e 0x2f2209dc137002e) (w 0xc845ea8f5b1b6a 0x14e31580531bc6 0x4dc00b8871114a 0x13c7cc41378276))))) (q (q (q (q (w 0x55402087df0332 0x4ee44c88251142 0x1c4c00089bd0285 0x1f7c09d8f9b0003) (w 0x129c45188990082 0x4ee4508891112e 0x3eca000c4a70001 0x42c06887550136)) (q (w 0x6640b6816b0d7e 0x2cd429f815c81a3 0x14fc040413f9812 0x2543ec8b250896) (w 0x1aac068813f0216 0xe6c1cc82f50a1e 0x4040c19d07b6 0x21c422080410fbe))) (q (q (w 0x228c41288990276 0x22844488897094e 0x1dac0864095826e 0x112439c8cb681a3) (w 0x39a4176842b0342 0x129c41288990372 0x4ee0388094826f 0x4fe25e83210325)) (q (w 0x21c40a3c1270035 0x224c299834f0e9a 0x52622b858107aa 0x5240a9c0410165) (w 0x225c03484570372 0x5c04a813b1146 0x5a40744095911a 0x27542aa85cf093e)))) (q (q (q (w 0x3a622b86c9082e 0x175428084e30aed 0x3df4150413b9e1a 0xe0c6008dad04de) (w 0x151c1b9857d1962 0xf1c09d86c5014e 0x285461688268277 0x4ec229845d06e6)) (q (w 0x5262c688a48277 0x5242be816902a9 0x34ea0aec017012a 0x30b473882310456) (w 0x114c22e8373142a 0x5c04a813b02ba 0x2a040b4810e8277 0x22940aa82f117fe))) (q (q (w 0x43e00b80950292 0x127c3dd83b10b79 0x1ce43a1848913c6 0x8426e82ed00f6) (w 0x5540b483c70af6 0x22444508fd10292 0x228c20a8899104a 0x25409d8893021e)) (q (w 0x43e0ae8449002e 0x1a642ea86c50179 0x36b416c8654817b 0xe0c05383731962) (w 0x9cc0c340a78a02 0x149407586e31a8a 0x151c271857b168a 0xf3405e80a707e6)))))) (q (q (q (q (q (w 0x1b640298084814f 0x22444388127114a 0x43c05388a31126 0x21600b80950372) (w 0x109c22e8abd1621 0x4c42be857b06f2 0x1e52053c14f0b7a 0x9bc013862701ea)) (q (w 0x9e0b481b914e2 0x2cc0c385751585 0x17042ec80a7004e 0x52445281b9029e) (w 0x25444888a110e2 0x9e0878085002e 0xbec0948b9b0335 0x49c0f28d030f76))) (q (q (w 0x5241298795114a 0x22844388441024e 0x228c01388931122 0x25400b810f010a) (w 0x2162dc83e2804f 0x15f40598c4b1df1 0x115c2c683030d7a 0x140c61e40eb80d2)) (q (w 0x115c03481530baa 0x6e400b8095004e 0x6e40574027911a 0x1252013c027012b) (w 0x24d2057c40d097e 0x2cda03ec34f00fa 0x62087c5cb0b9a 0x48c0e0413b804e)))) (q (q (q (w 0x89416888468247 0x2a9c0f287d08293 0x34fa0a9c02105da 0x6409d85c7029a) (w 0x32f40d983b6829b 0x16dc53a85f30ae6 0x12143158dd5025a 0x1e540478e6482ab)) (q (w 0x1e1c020815505fe 0x228c44b86d90e1a 0x35c59781b91122 0x44c69f81f3029a) (w 0x171c315861d0892 0x26d2089c0190276 0x44c09d85c70a46 0x4dc01041138032))) (q (q (w 0x228444885c7078e 0x21c42208080826f 0x1043ef8001026e 0x22644518891094e) (w 0x4ec08988a1104a 0x1e5417b80d28103 0x16042c880ab015a 0x10403880b30882)) (q (w 0x157c03484570c3a 0x6e42e388a10102 0x225c09d8113002e 0x167a038c8a50032) (w 0xf44673864b056a 0x2062f8836706d2 0x3aa055c62704ed 0x17d41db40ad8966))))) (q (q (q (q (w 0xbc40818f75159e 0xe045fe8cf881a7 0xf1c0e688710166 0x399c1c887810042) (w 0x2b402085c7081e 0x6e400b80190996 0x1a8c44e88a10be2 0x229435d86a10cce)) (q (w 0x65436380c281d7 0x32b407a808f0eea 0x7943ca84ab05ee 0xe5c351862701d6) (w 0x224402087df0d76 0x6445284cb015a 0x22842f881b9002e 0x2ac2de40c3913a))) (q (q (w 0x1a14333852d0d3a 0x1c444af8a370f06 0x2ae2f883d70e1e 0x1e540e287751959) (w 0xf1c0f2802102a6 0x2ac220840f06d6 0x34c45085f10186 0x209426580ad1122)) (q (w 0x227435d88a51132 0x228c00b80190082 0x2234038813b0372 0x2ae68d814280e3) (w 0x24243e681e50f49 0x24d40f0890e8187 0x160424f819281d7 0x1aca07ac34f0286)))) (q (q (q (w 0x5a43794113810e 0x2540384137837a 0x10e433685f280e3 0x35b204ac62b135a) (w 0x81428a82ff17ba 0x4ee2fc82c51636 0x17cc4a685490e31 0xbe209dc5f90276)) (q (w 0x1b40d0414d8cda 0xbd41ed41538d72 0x45608a889082ab 0x48a0aac35d02a9) (w 0x11143e0409b8136 0x122c1ff80a08247 0x1b4c22687350e5a 0x1c2050c1c1064a))) (q (q (w 0x91c09d415d8052 0xbe204ac5f9012a 0x10442ea413b8bfe 0x8641c08b6f0b82) (w 0xbbc01a415f822e 0x92c45083170632 0x156c3ca86370d86 0xf7c0b486d30422)) (q (w 0x1eec10d849f07ba 0x16f405381c10042 0xef43ef82870b82 0x229435d80190026) (w 0x226400b815f0082 0xd644888a3104a 0xd601a84cb06e5 0x57e187821b0f29))))))) (q (q (q (q (q (q (w 0x66c65a8169011e 0xa1c3dd812906ca 0x228c44888a50d76 0xd600b80351126) (w 0x23e2e08f450ba9 0xd61dd803510e1 0xd2047c21b011d 0x298a01ac8970052)) (q (w 0xfec2088d7f0642 0x14a4271813482c3 0x5c618581358a4a 0x46444987bb0996) (w 0x5ce00b8117024e 0x45425480530f29 0x2ca0bbc019114a 0x160c22480c10fce))) (q (q (w 0x16c424485810b0a 0x1cd43a58b3902ee 0x381c73486d30d9e 0x1043ef83bd0042) (w 0xd40b988991146 0xa444880170372 0x37a01ac3bb10e2 0x8ec4e440c18462)) (q (w 0x173c1ea80b3189e 0x115c57f84b30c26 0x91c2888c7d09f6 0x9d40608c93005e) (w 0x105c248801700d2 0x45c09388930d92 0x62059c0350372 0x1b244528897029e)))) (q (q (q (w 0x59c07484b08183 0x1b2406085ab0032 0x1f6c05640c1806a 0x37e45288970032) (w 0x3d409bc975026d 0x228c00c897308ae 0xd40dc80de82e7 0x5ca06fc0170182)) (q (w 0x30444980df0b56 0xd601a80b3002e 0x175c36485490519 0x21c401480348167) (w 0x14cc09b40358776 0x2382060c45701ea 0x198402840df9e36 0x1b045998b150da2))) (q (q (w 0x2602028c365024e 0xebc03c84b31a9e 0x1e622b84fb0b72 0x225c09bc041042d) (w 0x166409541738372 0x5ee0eb87f682ef 0x1120b9c1730069 0x10445287df050e)) (q (w 0x5cc01a8017008b 0x49c06040358052 0x13742c081b482e7 0x8540268f3082fb) (w 0x13a42718c7705f2 0x132c0f086fb0616 0x4c2af8891022a 0x225c2e380170082))))) (q (q (q (q (w 0xa445188a10be2 0x22741de802104a2 0x49c4498117006a 0xeec43881190f76) (w 0x171c2af801682ff 0x119c03180a0830f 0x3eb40b7832509e6 0x224408a8e6912ee)) (q (w 0x22640dc817f030e 0x8412888a1112e 0x22741dd8871077a 0x6e409b8019006a) (w 0xef469f4021912e 0xa4050c5c7114a 0x8600c8021006a 0x224c2a886bb0b81))) (q (q (w 0x8409383810432 0x2b208ac3bb10e2 0x6e400b88a50996 0x5a40af40ad8042) (w 0xfa436881bd0ba2 0x1aec14387bb06ca 0x21c40108017114a 0x45401488a30776)) (q (w 0x228c2f880ad1122 0xd444e88a10052 0x2b401a80a0815b 0x11401040358052) (w 0x6400b8029006a 0x2bfa010c3bf1002 0x12f409f862b17e2 0x100408781c8806b)))) (q (q (q (w 0x14c429784a70d7e 0xee274803a808b 0x1782050c0bf0165 0x2b61f885dd1382) (w 0x99205fc2311e41 0xb3405c410f859a 0x45616689568173 0xc3209bc2cd0549)) (q (w 0xb34525413f859a 0x5fe1668d6c82bf 0x157a0c3c2cd1a7d 0xb3413d4189859a) (w 0x3be16680ee8317 0x4ca0c9c2cd0c21 0x5343474133859a 0x1c4400414d8bfe))) (q (q (w 0x6247e240718042 0xfec51341898b8e 0x1c40c48016832b 0x65e010888c8313) (w 0x1f7c0e380010591 0x225c45088910082 0x65c1b080211132 0x626451818900e2)) (q (w 0x171c0c481871f89 0x27ec188418780e2 0x29cc3a584d707f6 0x14cc22b80f503fa) (w 0x14cc00881428313 0x61e0c388a48023 0x74c307812b0b81 0x67e7e280708337)))))) (q (q (q (q (q (w 0x7fc05682730ad5 0x1c5401b40ad9fb2 0x228401bc5f1132a 0x22740cb836104a2) (w 0x34c00b419f833e 0x61c010819f015a 0x3c72069c8a500e2 0x132c00b80410056)) (q (w 0x1c40c38197033f 0x1c645188a501a6 0x2002069c62d198d 0x28e43d741879f8a) (w 0x66c2b183ad0122 0x1c601480708123 0x115c2668b6900dd 0x15f4043817c8337))) (q (q (w 0x5f622b86b3154a 0x1c40108027030d 0x544df8010830f 0x16cc74780148353) (w 0x224407180f508ae 0x228c44c88970002 0xc4a071c713137a 0x6a053c0a7029e)) (q (w 0x29c00a8eb1023a 0x1aec265802b0f76 0x10438787df01c6 0x22844ca88a5002e) (w 0xd04451888d0882 0x1c401381871002 0x84067402b8042 0x2292053c02b0083)))) (q (q (q (w 0x115c64e40cf833e 0x200406780a681c7 0xac0108071004e 0x2f54663402b832e) (w 0x212053c0d711d2 0x3f420a84570966 0x5c0298132810b 0x1b640588713137a)) (q (w 0x228c0c3802100e2 0x229431586d90352 0xd044518441112e 0x14e0cb802b0042) (w 0x5c35d8103025d 0xac06b862b015a 0x1c4013880100a6 0x104015c8a50042))) (q (q (w 0x9c06788008083 0xac010888d00e2 0x111470540278082 0x11140a686908057) (w 0x14e17686468083 0x3eec54986310759 0x19b458882f880e3 0x3dc58385bd04fa)) (q (w 0x9a056c601075a 0x57440040278052 0xecc2bb40218042 0x1c64e40299a9e) (w 0x4763138284819f 0x1eb2097c5570075 0x206c05281e30242 0x424275412183a6))))) (q (q (q (q (w 0x166476d81b109fe 0x9e013889e8213 0xa22099c5570d91 0x378413e804107a6) (w 0x62c0bf81930c6a 0x2ca0a6c5f90bce 0x21c2059c6d507da 0x2e2013c3c9004e)) (q (w 0x1bc19081fd015e 0x452034c06908ae 0x2842288fb70c0a 0x56a037c0690daa) (w 0x82050c483075e 0x2e1c4064021804e 0x17bc02940279b02 0x53e1dc8020815f))) (q (q (w 0x820aec3a50041 0xa7c010417f852e 0x6160c28020830f 0x820c1c1830041) (w 0xeac010418b872a 0x65e1e080208327 0x820cfcc0d0041 0xe4c01041a9878a)) (q (w 0x6be1c58020835b 0x820d8c38d0041 0xe3c01041b38752 0x6de60b8020836b) (w 0x820dcc4690041 0x312401041bd988a 0x71e61c8020838b 0x820e4ccf10041)))) (q (q (q (w 0xd1401041cd88aa 0x74612a8020839f 0x820eac3050041 0x2d401041d79b0e) (w 0x6460c88020816b 0x820ecc2c70041 0x2a1c01041db8ce6 0x7ae2b3802083d3)) (q (w 0x820f7c4770041 0x38401041f1988e 0x7ac2cc85a88043 0x2d2c26b40e18326) (w 0xfe562803f0642 0x2064495833711c1 0x541008a0d0a66 0x7de0ae8cc683e7))) (q (q (w 0x15f2022c0450079 0x1e3209ec58d027a 0x139c5ec41f983ca 0x6020fec58d0bfa) (w 0x67449a409b8136 0x1fa0c0c8871172 0x1bcc045419d86c2 0x7a400a8d051bae)) (q (w 0x3274033822c8117 0x11c470f849283ff 0x7fc19d8c9f001e 0xa3c0cf81e9045a) (w 0x22443941e9830e 0x2f8c4ca40899006 0xd5c1fd808905da 0x1a2404380cd15fe)))))))) (q (q (q (q (q (w 0x3360cf86b30966 0x543998ccb0111 0x1bd439e81f28113 0xbb452282d312a6) (w 0x1f450781f28403 0x3340448201091e 0x327407d81010116 0x5dc26e81e9002a)) (q (w 0x1a84581857f0b02 0x19dc17c86270c32 0xa3c0cf8ca5198a 0x1f60a781af15f6) (w 0x160448682450fa1 0x18643508b0303fe 0x3294662867705f2 0x205c443801d126a))) (q (q (w 0x61c57d81af00fa 0x22bc0f287bc80fb 0x1f603e80168117 0x6bc66282bf0281) (w 0x3cdc067407d80fa 0x67c35981670172 0x97c655842a8173 0x19dc30c8b030172)) (q (w 0x25042e38ca5198a 0x2bec0c3819f00fa 0x46a05cc14f035e 0x3d8c3d488b908c2) (w 0x53c0cf80b9102e 0x1f600b801900fa 0x34f447183610661 0x222c40d892d117a)))) (q (q (q (w 0x12449c88f5126e 0xb4c4c781c28173 0x2e2066c2ed05a2 0x67c2e380b98336) (w 0x1f400c814f002e 0xc2c6038a2680fb 0x1bd43de80151562 0x388408b8119024e)) (q (w 0x21cc399825102de 0x67c40188b51176 0xbcc2fe80ea819f 0x27741b0818b013e) (w 0x1c346c48995072e 0x5c64280cd12d6 0x1dd404040eb8b8e 0x348c03d80f314ba))) (q (q (w 0x21fc441888910ee 0x5c64280eb1042 0xae2075c2ed0b8e 0x1ffc40c832904a2) (w 0x33c17680eb1026 0x53c00b8c850446 0x3ae2e3807d033e 0x25ac1cb870d0301)) (q (w 0x7424b82d70042 0x5c64280eb1ec6 0x171c03e819f029e 0xfec25384a081d7) (w 0x7941858529115e 0x27cc3de8015022e 0x21cc1288f6f0662 0x1f6207dc5f1033e))))) (q (q (w 0x331a031c06300c2 0xc2c01d86251ce2 0xfec04481b306de 0x137417984a10316) (w 0x79445781e1094e 0x17c47b680fb193e 0x21cc39988a904a2 0x88c40188b51176)) (q (w 0x67c0a78017190a 0xdf2080c5c700fa 0x437880c303da 0xc51b891300ee) (w 0x944127811f00c2 0x28a41f787111ad2 0x89c1b089951e0e 0x60cf82ed01b2))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2821357361623003680415747057209636162382323726),(2,1761313),(4,1135030264285872161),(5,74054676404203765445607560),(6,9335137991967364071457),(7,614089292142457112030476435520),(8,7140004938915411448747889822990368),(9,1761295),(10,14362787926),(11,218),(12,234),(13,127243907022870158676254742),(14,131956093378672),(15,1058456975187476648),(16,6936795525814429106322),(17,623997043438917386561585930262),(19,6774879452513997074818643173916719),(20,76171514199764863851102410),(21,1139547608614084761),(24,23878019120503932116525078),(26,1139543212648259791),(27,299615645461788183749200232480),(29,986407080079597715),(30,12987016787981637378080),(31,76472638732920062295376022),(32,9335174024611533095065),(33,23878683261842329021177881),(34,7464798344880946989632405675565088),(35,14161666199),(36,2064599),(37,1020139065821633027777430478880),(39,2292159902540341516345447108853791),(40,299608089085074732766665580558),(41,13577312604388730609711),(42,14698127515),(44,9335101963719967056025),(45,76473745582604879591497916),(46,11143175519600959127590),(47,9335174015815440072885),(49,24181431171528607846744075),(50,15101272217),(51,118210990121095),(52,626468692793686942745235603503),(53,1040449725315358862),(54,166029410197518),(55,5132066194896352003144802108489775),(56,9335174026811965931701),(57,76472638710391065552306209),(58,9335065931623674618007),(59,1823976541990764550),(60,76171514199767063679688911),(61,8782530970267713599941270992846879),(62,614090803521047522106546569370),(63,26296202859673312393682958),(64,7464226349789276661827273373458466),(65,8265127738903993999393),(66,8892389116449130242255),(68,38219645824560844143699809809333608480),(69,9334917272146524241944),(71,1013430327178698897),(72,9335174021312192692257),(73,7932964726946336424000),(74,9335174030110903353489),(77,3189142689463889604288301895218075610520895498),(80,9335174030111171854543),(81,53174251895117464725847500555589107744),(82,1135012669818109985),(83,626470506329994821430338388023),(85,7140002453970639841746503871152160),(86,76473745609629226403201193),(87,13577853039093062574127),(88,9335137998015349579983),(89,1121523315238363278),(90,132506923581613),(91,1139547061341610189),(92,343045836792535509779580195343011933306927),(93,1139547609352282265),(94,72846304040974888480727222),(95,9150666051473898553478),(96,4766908537161725260207902129643542),(98,8855365002463449587776),(99,9335115471219240435867),(100,100954604024632839628259342),(101,1837523629186318408),(102,50183022305175722226365433067197554730),(103,337598327469131288010440805486488222777376),(104,560805281397808215825753889614347641307168),(105,344407132413706352813241351050181804916800),(107,139104395567159),(108,2398324453952106733582),(109,1121512319182250137),(110,1139547609620979900),(111,9150512885652033036366),(112,1139531116073803933),(113,8670956120623520366738),(114,16911704089),(115,14564114486),(116,4766938251352914051496491885002783),(117,344406966260219263631810204635173520490528),(119,626472622171607629910319956015),(121,279798327561762288056119066655),(122,871580820129416288927610495008),(123,1121523865665241272),(124,255045873156951779398740230154),(125,189335712380291098141409755230407542458748747030716430),(126,1058472921126330575),(127,123708950913169),(128,2821381867603716207671789196371341484623396896),(129,9335137998014946959541),(130,411077715827796721407849408258558233034758),(131,34154552728566677006180377),(132,626463856463079548295373340825),(133,14351814606019314769930),(134,4594454426482128090202614164124268826668056608),(135,1035927981128998959),(136,1008911880251703329),(137,1058466322848104463),(138,6309498121124226056239),(142,61149295034321960945753504327458455586),(144,76171514127685825241554977),(145,9187455943089884610584),(148,544983387359043609),(149,1139532212364083233),(150,76473708761182572748603546),(151,1121516718168154259),(152,1139531116678127770),(153,1121523315238363289),(154,8523382169133892862102),(155,1053936882281431087),(156,19647258394225192691089440),(157,1121524415823773900),(158,626472621581239764157539377306),(159,7084346956007787855919),(161,12987052816778589241376),(163,127243907022870158676254751),(164,11142914320168420458531),(165,123709756219537),(166,76473745654668521614262319),(167,193),(168,136903627317395),(169,1072086299564922611997035716622),(170,11806425149669825126432),(171,2271889873847502041422045460684834),(172,1396146123604934675),(173,9335174030111171772494),(174,16980091061),(175,7084382987553854324783),(176,55500400845644456337817044060641550367),(179,14564319436),(183,14206428078128464511811598),(184,8523382168583398432918),(185,4766908537161725260207903673155615),(186,2398324455051618361358),(187,1139532216457740321),(188,2064448),(189,1134992870219178001),(190,4766908537162942745316768503562271),(191,15772000427),(193,14698111123),(194,14698111115),(195,15771984011),(196,5132031527738662961512994283642912),(197,103366039781530),(198,6775072593529606585026371066912782),(199,8377382952218088548518203918508046),(200,9335174026812435374233),(201,16980091037),(202,13208765039629923311654),(203,183),(205,9298240006267967594703),(206,299607786041963093164753674254),(207,46),(208,8782530966035846037480816169443342),(209,8855301933373747224606),(210,8855446079355061403737),(211,12175360039941720072202),(212,159),(213,76171514199764864320848078),(214,1400987),(215,1548459),(216,1548443),(217,16980091053),(218,12684976283),(219,129207382007947),(220,139103993290957),(221,1022662088029581465168818470943),(222,139103993299117),(226,139104932823221),(227,139104865837229),(228,139104932954293),(229,29319661219454987001913369),(230,120960977576075),(231,1139545410597699773),(232,67707963330589665793237025),(234,139103456174248),(235,139103993348269),(236,123709756276893),(237,2072781),(238,65289927286995357590036615),(240,542281209981927381692559122446),(242,139103321661585),(245,139102919409821),(246,163834547757066),(247,1139542659805020272),(248,139104597278901),(250,614089292400855664595276783768),(251,9334917296340881178688),(252,9335065898084877975568),(253,626470506329994807135345901622),(254,76473708738659077053431955),(257,16175087821),(259,9335174030106943537182),(260,1135039060378001455),(261,1139543212111134889),(262,8855365002462174257199),(265,1013430876934668433),(273,16980222122),(276,247723820377620494),(278,94018043199622),(279,118207701319704),(281,14905419600110310195234),(289,1135043460573347929),(300,20106642489634080200457628971310571554),(312,86743637538542289527496718),(313,132506251927705),(322,61146921975065661993044060364001869858),(328,163830185680906),(332,65289927304984464110731294),(337,12987485171139580911648),(341,24846642993039092099235815724867576661325478240270),(344,9335137998014275797193),(347,596758433233301089616807788576),(349,1121531011081502901),(360,11142342363015744405542),(376,9335137998014946959561),(377,116010692018355),(380,14228750536),(389,119311441690777),(391,1013430877135569050),(399,100067639189650),(400,139103053766856),(402,279803768244540444497489870862),(404,7084369466306188484638),(406,139102986346675),(409,34155954825249060334985233),(410,7969808679346279465096),(412,871577493332486215196691660830),(413,968390482009923719),(423,12987052816778924843040),(424,123709286916303),(426,123708548259985),(429,123617129618052973334986786),(438,827014072463315075702471385119),(439,968386083359498375),(440,76473450434699150415782092),(441,123709622509772),(446,13577312604387052888081),(447,13577312604387119996975),(450,1504313881341321230),(451,11806208971939372072977),(463,9150296712869919252510),(472,123709622419609),(474,9335174027361318961352),(489,136903762043084),(496,1139543212648243404),(500,15532703502796717482006),(503,19647110820264355939172366),(514,1139539913039593677),(527,8154402232967904018479),(528,23878683284364725808521241),(531,9335169523212338495688),(533,581900130225930512271197724686),(538,9150449851754554531870),(540,9335174031760506552529),(546,136903761952921),(560,9150666030035837517881),(561,279794095989347741577211330592),(565,986406529988247702),(576,134700644655253),(578,9335169526511544525017),(579,3568530334905864208099545302053484225104183310),(583,8265069173412978876431),(587,8855364983772758269967),(589,986403230916870298),(598,8855473096552094556231),(599,8486322015906839584791),(611,12214337590),(619,1139531116342493384),(620,1080981022584717456),(631,1139531116342476954),(632,7416487435122425118868),(640,1085491220020134100),(645,279803768576604373966018437152),(674,14094557338),(684,9335169517714377277593),(692,98967590625448),(718,8265006119717513207839),(730,9335137998013872963760),(731,1139543212648005808),(739,1884387),(745,76472638732920062094139546),(753,1121498023584948377),(766,1139534415481421978),(774,1117024664621465768),(788,9335137998013873062076),(790,626472924366146531271154008233),(798,9150449851753615007760),(806,1139544862318485692),(808,8264961062281903988790),(811,9335137989766931775669),(812,1139543211977146528),(813,16624574865262352122691598),(820,76473450479738445626982561),(835,98967926169768),(836,116562259992721),(852,1058470171944542347),(853,14315123789751604543522),(857,1058466322848104590),(858,279807093454649707523289243680),(859,3514655),(860,3547439),(863,12987016787981905813536),(864,10551929453568162258958),(865,3481873),(868,127008090284239),(871,3383583),(874,1121523315238363340),(876,792358098593123057195991621664),(877,14647165183078376472610),(884,9335174016365330169934),(886,3186987),(891,3481903),(909,711649014735487006),(910,1035908187906162790),(911,1080944184179867760),(914,1116991675178483832),(921,7600923336362504347663),(922,3481935),(923,3514703),(926,3449175),(928,9335174030111171870889),(936,34156139369260889183739936),(939,3383655),(957,1896081971361808440),(962,1445717610041311280),(963,3383631),(983,864778000343957537),(1018,9150404801458388541468),(1045,864771402066083904),(1054,76473561187221736735260878),(1064,138550546104488),(1069,34155991687204313848209440),(1078,1058460275534569670),(1140,1139543212648169641),(1182,200118431744044),(1184,1080969473349263407),(1194,9150593972441799458873),(1199,3449209),(1205,3383599),(1211,279803768724178316658479456278),(1223,11142297321521979711530),(1225,3023151),(1226,11806425149669892284448),(1229,1040450275608043655),(1234,118211527385238),(1235,14508844018487257410519054),(1237,121508920557632),(1238,1139543212648366288),(1242,1139543212648317130),(1243,19647258394216945615552526),(1246,3514721),(1249,24181431311148993462222862),(1250,3449143),(1254,138548264124550),(1262,9150512907648506642489),(1267,8301989711202151415872),(1268,3383607),(1270,240186664156269352916145717279),(1273,195611453197918226425913270294),(1276,132506721067057),(1286,9150593984536427307062),(1291,19647258394225192422604814),(1300,19647110820264355939139598),(1302,14508844000472858901004302),(1307,3481969),(1326,19647258394225192691040270),(1327,1116976274834137143),(1328,1135044011470029001),(1334,13208332681418425950255),(1335,139104597278829),(1337,1058466322848465038),(1340,1139543212648317098),(1344,1139544862318485724),(1349,279794095952431733781381193750),(1353,139104060407989),(1354,134704537428114),(1358,1085497268072218825),(1362,1058466323049865370),(1366,1116998270905163831),(1368,3449191),(1400,123709823721632),(1405,1139539913039519898),(1407,1058466322915647686),(1411,136905573990569),(1413,6715263390866586460175),(1416,127007620407462),(1418,16926990841650492131688462),(1431,1139539913509396685),(1436,12987052816778052313120),(1443,113813011087441),(1453,10551929453568162258970),(1462,1121523315305160857),(1465,1116992773347090489),(1468,3579082724901046706193),(1477,1121528814205984976),(1478,596758433233301074223644999712),(1480,96718234826095207838384153),(1514,1139543212648267957),(1516,1139547061006074068),(1528,132506990485703),(1546,1139544861244612669),(1557,819754099772031030),(1573,1103511116020621519),(1575,129206643695786),(1591,972895730300936330),(1596,67707557569739948162424879),(1602,1058470171944542378),(1603,129206173147179),(1604,129204025663563),(1606,11031603344631304355874),(1613,16913186955),(1614,986405979695562898),(1617,8486511180284925698087),(1618,1139531116543705242),(1620,711647911263723535),(1621,927828394320977935),(1623,12617969311018801094687),(1626,26296202859679909463449614),(1632,810742502202261534),(1634,1139547061005811892),(1635,864790096045736000),(1647,65289927304997658451706002),(1652,111225640025577860217970735),(1653,8892141388778314014750),(1655,1121528814205984944),(1664,1058466322915647630),(1667,8597218685024632193230),(1673,1008911880251736097),(1677,8855364996965891448886),(1681,7600878300365559554063),(1691,1135033563759697991),(1697,9298240006267967209642),(1698,6715326496793754263686),(1699,1139540463198101692),(1708,136903225057464),(1711,8486430102296889712670),(1715,927840490828922958),(1716,8486430115490425069607),(1722,963870386016215063),(1726,9150620988537844391975),(1727,12322780866295170981919),(1728,100949106358957323512569887),(1732,11806425149670160719904),(1736,23878056036510077672480790),(1741,12322888959833724805134),(1744,1058470171944239243),(1747,1058466322915647623),(1754,9335137998015349260457),(1764,1121528814205984849),(1770,1139543212648169648),(1771,963870386419859479),(1772,14508844018487257410486286),(1777,1085497268072161425),(1785,15237406969485557424159),(1791,1121528812259319953),(1795,10551893420373096783894),(1797,1139547609419391129),(1804,111225344855148633803726895),(1806,9335137998015349203089),(1807,279807093454708262015361998880),(1810,279803768724178326555694850080),(1816,1693419986250825779),(1833,9150512902143969075257),(1836,1080962878159519856),(1848,8670956114573656211590),(1878,1139534415481471184),(1895,100949475365906288218857486),(1923,34154552733070276633559054),(1927,1058466873409683595),(1940,1139547059932266605),(1942,8671010166567827783815),(1953,279803768724178321057532600345),(1957,16926990787607296603275286),(1959,1139543212648112304),(1960,8855364983771751915550),(1969,8855473083357954695207),(1979,1121528814205796521),(1980,4178651795082777512440015679045646),(1985,255039526407083772286255489046),(1991,119861197004935),(1994,1504311682318065678),(2005,14508844018487257410486289),(2006,279803768576604364068803043350),(2011,1139539912234213546),(2015,9335137963375833579550),(2033,76473745654671270729228504)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2521676 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x540c582f308d5 0x285c08b8127072e 0x46be88e11b22 0x67c17685c7190a) (w 0x30e0f288d48007 0x41c4ee87c113da 0x4c167809f002a 0x5c64280031956)) (q (w 0x3ac2e3807d029e 0xe0cf810105da 0x127c68d8ead10f9 0x6842f887750c96) (w 0x220c07388891a46 0x5c642800310fe 0x3ac11385c700fa 0xe0cf810105da))) (q (q (w 0x20641948251006d 0x40400188130ffe 0x39c2001c19f029e 0x54312830b03ba) (w 0x840ce87d103de 0x22e446f84970086 0x221c7b1801d126a 0x88c6428003102e)) (q (w 0x53c0cf85c7002e 0x344a001c01900fa 0xbcc0c58193061e 0x5c0e9807302ee) (w 0xe03e814f0006 0x171c00b80b90031 0x53c0cf8003006f 0x8407681048007)))) (q (q (q (w 0xaa4646805c80e7 0x46406d87bc80bb 0x21c2be816f0642 0x67c2a286b308ae) (w 0x18b203ec019002e 0x1ef405cc0150bc6 0x1ccc0b78119024e 0xa3c0bf8cc700fa)) (q (w 0x6400b8afb0006 0x21cc45a82511006 0x331a03ec19f029e 0x8417c81b301b6) (w 0x111409781310a4a 0x46409387bd002a 0x6400b8afb022e 0x6cc06940eb90e6))) (q (q (w 0xc54332818b0112 0x1b441ab89c5069a 0x22a40758e0713e6 0x21cc128807d190a) (w 0x171c0cf8803116a 0x5c57d8003029e 0x15943e0407d8032 0x21c04f86b30dd2)) (q (w 0xd5c31680150d82 0x1c34652899505f2 0x1be44b583970d6e 0x9444c781070272) (w 0x34e0cf82ed15f6 0x36419080db0f99 0x1acc22b80870afa 0x3ae00c80170a8a))))) (q (q (q (q (w 0xe6c0b5816d0135 0x1adc52e89a706b2 0x1be404f80f30fde 0x3ac06688db01c2) (w 0x9a4069883f1226 0x53c147817f0ad2 0xbb400c80170006 0xfa04dc19f00fa)) (q (w 0x54652802109d2 0x285c08b8127072e 0x1ba201fc19f145a 0x41c01f809f0246) (w 0xbb400c801715f6 0xd0c6ec403f833e 0x34e04f82ed01e6 0xbe40338da10e39))) (q (q (w 0x171c00a813102a2 0x3ae00c801715f6 0x1a4417c80591945 0xaa41ab8ca5021a) (w 0x1b3c4db8a29072e 0x34c07586c1024e 0x54c3e68775088a 0x94404f891301b2)) (q (w 0x321401f82251ad2 0x19ec0a785c70136 0x6400b8afb0006 0xfe0cf807d05da) (w 0x18742be8695160d 0x16600c801708ae 0x8cc00a812500ed 0x5b4078839b0c5a)))) (q (q (q (w 0x37643ee8357064e 0x3840798a5d134e 0x9a402c88771a46 0x171c147817f1856) (w 0x6400b8afb0006 0x20840cf807d05da 0x16601f80e710fe 0x182c03bc1d71855)) (q (w 0xe5c65282f90d22 0x2bec0798a5d06ae 0x321443b819f05da 0x122c0d38d7e8137) (w 0x6ec294872f07f6 0xfbc386811700c2 0xd5c17689951452 0x20840cf80150c5a))) (q (q (w 0x21f424f8eac80c3 0x1dc0308ecf1b36 0x348c03d87390136 0x39c02c8c8510ee) (w 0xfc410887f1106 0x5c57d80030b8e 0x67c03e82ed0032 0x201c2248026807f)) (q (w 0x5455285fd0afe 0xd5c3d8862d01b6 0x32944ca8b9105f2 0x25ac1cb87370e1a) (w 0x263c09c8cc10df2 0x2bec001828f02fe 0x1f41768019002e 0xfc3ff881304a2)))))) (q (q (q (q (q (w 0x1a543474027833e 0xbcc222861f0af6 0xd5c1af818b0f62 0x2bec50b8f07072e) (w 0x1663ff819f05da 0xbe43d883551019 0x1dac6528b91008a 0xe5c39b89bd0e1a)) (q (w 0x263c09c86f912d6 0x1de0cf825105da 0x1c34331875714d9 0x1ee128899508c6) (w 0x26e1568c8d03d9 0x1dd41cb86b900e5 0x3d4404d837f0d6a 0xd7c3d8814b101a))) (q (q (w 0x1dc03d835906ba 0x25c04e80151abe 0x201c02c80131956 0x1ffc1288027190a) (w 0xfc3fc880f1026 0x6457d807d05da 0xc0cf85c7002e 0x32744d2849a804f)) (q (w 0x151422b8da7008e 0x49c05c403f802e 0x125c021816f0fa2 0x8b472c803f11be) (w 0xc147818702fe 0x22e47b18887102e 0x5c00e8afb029e 0x2c1a01fc027033e)))) (q (q (q (w 0x187c3e88697088a 0x62c46f81ef0086 0x7418f803f190a 0xc2e3801715f6) (w 0x67c7b18887102e 0x640a780271172 0x238c0938f82804f 0x222c104881b125a)) (q (w 0x5c02488f50336 0xd1a01fc0190b8e 0xfa023c31706b2 0x9e0a7819f004e) (w 0x44401fc1930211 0x140e980911a26 0x22f4090800880b3 0x9c00b805900e7))) (q (q (w 0x3312001c14f0006 0x9e53c862b035e 0x37fc3d640778b8e 0x32203ec85111c6) (w 0x1b4c1478735190a 0x49c12886c102de 0x22f40ce8938813b 0x6403b804911ea)) (q (w 0x1acc01388e28173 0x67c05c8087013e 0x2e600c80170b8e 0x3d3c24f82e11385) (w 0xa3c2b48f770892 0x18ac0ad89b5076a 0x32605a819f14f2 0x27430389f91459))))) (q (q (q (q (w 0x12447a8851024e 0x2d410180170192 0x34e0cf82510032 0x27c046815b00f9) (w 0x9440a780b901a6 0x6405a8203033e 0x32403b407d8b8e 0x222c01a8d2300ef)) (q (w 0x171c1018017033e 0x1da05cc0030032 0x24b401a88db013e 0x80c00b819f00fa) (w 0x9a03bc0190b8e 0x2e403b881b040e 0x171c0018019016a 0x29413987d480ef))) (q (q (w 0x9a03ec0e50012 0x1dc0a7807d00b2 0x171c00180170032 0x9e2f781908007) (w 0x350a029c0530f9a 0x17bc32340778482 0x72433786270d26 0x21fc41080811112)) (q (w 0x298415d40a586ae 0x2d61bb84450d1e 0x22d205cc11f02b1 0x12bc00a40c9829e) (w 0x2fc404f85211bb2 0xa3c190856f11b6 0x2f541f089b5006a 0x204c0cf8a790c56)))) (q (q (q (w 0x1dd402940d395f6 0x22d4313815301b2 0x244c0cf814f0392 0x321400040539252) (w 0x1c344b582d3051e 0x53c45a8361132a 0x24a40cf80531256 0x27c35988da80a7)) (q (w 0x14a06dc19f010e 0x14e40980db01a6 0x16dc49482ed0191 0x24b40ae805305c2) (w 0x44c4714053833e 0x23d40938d91145a 0x6400b819f0092 0x28c6c080148193))) (q (q (w 0x25ac39b870d0562 0x15bc4c7814f0df2 0xa3c0e483210892 0x18ac5ea89b5006a) (w 0x94400b80c914f2 0x200a051c019033e 0x263c0a7896b0096 0x206c7df8a79051e)) (q (w 0x64120819f0146 0x14a40ca88ba8097 0x22e43de830b1c16 0x102c5a3842a8147) (w 0x66402740d388ae 0x4f407089550fea 0x14a2027ce53002e 0x5740c5832f09e2))))))) (q (q (q (q (q (q (w 0x1f4c18580d3009e 0x17c48f884b126a 0xf6c1ec835706c2 0x6fc09882f90146) (w 0x2ac435b870d002a 0x25ac08b8119024e 0x28b40a786f50df2 0x9440648afb05aa)) (q (w 0x13e00c8017033e 0x27b44ee84450dd1 0x41c3e081e511aa 0x53c3cd88df1152) (w 0x27c04686b3002a 0x2bec02780870026 0x6400b85c70192 0x2ba027c19f04a2))) (q (q (w 0x1ec40e481910c4e 0x200c7838b91086a 0x25ac386876b029e 0x205c0cf825105aa) (w 0x163470f880c80bf 0x7240e286270b02 0x357c401807b086a 0x1acc00a814f100e)) (q (w 0x206c02f80870026 0x67c025804f102e 0xc00b801900a6 0x2d43ea404b8b8e) (w 0x1fc0ce835f1272 0x238a027c04911ea 0x13c043809f0d66 0x6400b819f117a)))) (q (q (q (w 0x13c0ae85b6809f 0x13e00c8203029e 0x49c147803111c5 0x12447a80770336) (w 0x52018c019002e 0x5f43448aff0ba6 0x1d4401387bc80bf 0x26ac02f88a91e86)) (q (w 0x71406e86270b02 0x9e0ae819f0392 0x15f42c8805f1355 0x314457407788ae) (w 0xa44556806303ca 0x1dc45480cf01f6 0x1b6c37780271176 0x20a445882e905ca))) (q (q (w 0x250457d83231172 0x1f42013c19f029e 0x17c46f80430056 0x71406e858d121a) (w 0x2bec0ae819f04a2 0x1aa419d822c80bf 0x3542234077990a 0x15c38f84130072)) (q (w 0x42c2aa804d066a 0x10c4f987d1022e 0x4c417c807711be 0x24d4230819d002a) (w 0x74355805f0c1a 0xb9c17188471236 0x43c191802705da 0x2bec0298251047a))))) (q (q (q (q (w 0x9e0cf814f1282 0x21c04f86b30419 0x13c018814f004e 0x5c00c805304a2) (w 0xb840cf85c70006 0x16dc0d140278096 0x9c40d815d029e 0xc0cf804b05c2)) (q (w 0x283433f40278032 0x1bd42f78d0712be 0x348c1698889135a 0xb84333841f0ade) (w 0x26d401a828f0392 0x16dc3268bd50206 0x5740cf8a790c56 0x5b41cd80f88063))) (q (q (w 0x29746ec87dd01e2 0x115c14781eb134e 0x21f201cc87f190a 0x714313858d1c32) (w 0x351c43e404b8392 0x33a432586271a36 0x21dc02588890be2 0x3c1a026c88702ba)) (q (w 0x13401c8a17014a 0x21fc19181530eea 0x1acc6914039910e 0x21ca026c19f010e) (w 0x5c0cf814f0072 0x13e44580e70032 0x13402782ed098d 0x39c4458031110e)))) (q (q (q (w 0x6401388830ffe 0x67c00185c7002e 0x9c0a7807c804f 0x342d1812a8063) (w 0x2bc40e88136801b 0x7c432b818b067a 0x53c0068bd5065a 0x9040cf803102ba)) (q (w 0x3601381d30006 0x9c0a78073006d 0x62a006c19f001a 0x5741968a930c32) (w 0x3400b81770afa 0xe00c80270006 0x29cc24f80870139 0x145c1fd8d3715fe))) (q (q (w 0x271439e834d0cca 0x49c1288b5b0da2 0x23d4496881b1116 0x171c0cf80170092) (w 0x29e2006c00302d2 0x3212013c5c7035a 0xc62e38017035a 0x18ac4da81b5018d)) (q (w 0x47430f403794f2 0xa3c00083590736 0x3344ca8d8905da 0x67c49488b50fde) (w 0x1c3436986f7146e 0xbb425640018d9e 0xb5433280890a2e 0x8a400082510cb6)))))) (q (q (q (q (q (w 0x53c0188055033e 0x171c0068017006e 0x1bdc368873d024e 0x5a400a8b5b0da6) (w 0x2e4082404d8006 0x36241768155008e 0x1ccc6b488d7105e 0x13404f8099092e)) (q (w 0x1b3c4e286f70e1a 0x545ad86d10da6 0x53c0188169033e 0xc0068017006e) (w 0xfec6bf40478b8e 0x67c1e986e90a42 0x45c1858526809b 0x11840218f4b0fa2))) (q (q (w 0x2ab2021c19f1172 0x22ec41580fb06de 0x35fc1fd804305da 0x11242ba804d041a) (w 0xb5c4a0828f0c4a 0x1b4000825105aa 0x6fc36986f70e6a 0x67c59780470026)) (q (w 0x6140c1805502d2 0x5c01b814f0062 0x62e38003001a 0x554168805d1b11) (w 0x264c324403185da 0xa3c24f8627131e 0x115c6428da70c3a 0xccc0fc880c8087)))) (q (q (q (w 0x52023c19f1d9e 0x2cbc17c804700ce 0xe5c39b80dd0f62 0x285c37c843506be) (w 0x201c12882d51e0e 0x67c40182ed0086 0xc404d8784808f 0x112018c2ed05a2)) (q (w 0x25ac39b89bd0ed6 0x20347a880310df2 0xd7c1ac87b103ca 0x546af807b06ba) (w 0x11c0098cab012e 0x205c1768043100e 0x60c0c280370e36 0x9440a78803002e))) (q (q (w 0x43fc880f1026 0x3400185c7033e 0x11246c080608003 0x75c31288891856) (w 0x32146c488770102 0x1dd4147870d0446 0xe41f786cf0e72 0x171c0df81a1134e)) (q (w 0x220c073887f1042 0x67c44382ed002e 0x21f40c488888063 0x1a2426181b501ba) (w 0x2c2c6808015190a 0xc404380131a46 0x9c00b814f10e6 0x67c00680010ffe))))) (q (q (q (q (w 0x600181690b8e 0xe11381491051 0x3e52000c0010031 0x9244d685eb093e) (w 0x45c1f4834b0bde 0x135a006c017026a 0x16f427e849f070a 0x19a428082f11502)) (q (w 0x2024008880d0cb2 0x5c05b8485001a 0x1c3c103862b100e 0x26f4386878713d2) (w 0x35c7df86d90e26 0xe7a006c14f1006 0x13040778b8d01fe 0x2c44048011101a))) (q (q (w 0x18ac0a78803033e 0x33046758db4804f 0x378c00b832117aa 0x9c403800d1952) (w 0x10d436c8713137a 0x35c31582071f7e 0x640a78803033e 0xdcc19c400d8002)) (q (w 0x3c3c14c40278a5a 0x104428f832109de 0x45c1f485ef0bd6 0x1c3c00b8027026a) (w 0x200c4ca8713137a 0xce2013c19f029e 0x50a018c52d0762 0x3ca41be40379ea2)))) (q (q (q (w 0x7942de878d09b2 0xc640388170062 0x1ec46eb81291515 0x20342c680310073) (w 0x88c0138809006e 0x28dc4de82d3051e 0x1c44389824912d6 0x20644ca8f070e1a)) (q (w 0x205c00b82ed086a 0x640a78803001a 0x9e403819f0002 0x1c40de80ad1981) (w 0x25ac0c740318b1a 0x265442d870d0bde 0x1043d8404385da 0x10c022c35706be))) (q (q (w 0x6e4018880d1ea2 0x205c00b8807004e 0x640a78803001a 0xdfa013c19f0002) (w 0x25ac51b82d3190e 0x11e176870d0e22 0x10d409984050081 0x2e441c387b106ae)) (q (w 0x127c054878d008e 0x1a420d8da714e6 0x67c00b802708ae 0x400c814f1006) (w 0xe2013c00d102e 0x26f401b880d03ca 0x10d440c89950e26 0x4c4048cab1006)))))))) (q (q (q (q (q (q (q (w 0x67c0068817029e 0x2db46604037804e 0x14d40de81c50f62 0x389428585810a5a) (w 0x123c022814f1006 0x202420280370062 0x200c40380170026 0x205c0008019029e)) (q (w 0x36013819f001a 0x202c018cf2d00d1 0x67c0138087001a 0x4d2006c0010032) (w 0x1c92013c0b7090a 0x36d46ea85b502ba 0x1c3436c848705c2 0xde36986cf0dee))) (q (q (w 0x67c01381170382 0x1b0201cc62b01ae 0x67c01c8015006e 0x188201bc62b01ae) (w 0x20f201cc45d030e 0xdc405e8d47039e 0x53c0138093001e 0x1163158039016e)) (q (w 0x36d46ea81f70b69 0x2a74190404d829e 0x1124244849f014e 0xb84169828f0c42) (w 0x1b4c37b8735009a 0x22a402280150d82 0x53c0cf8017006e 0x18ac06b800d0002)))) (q (q (q (w 0x199c15b40378032 0x116315864d0c52 0x1140ae8e1d1acd 0x32ac47089dd1bc6) (w 0x67c01b809f0e66 0x35c0068001029e 0x313a01bc0190c56 0x82c6ac82f9035e)) (q (w 0x10e409f815f0cda 0x33bc5c585f9012a 0x35c3158037029a 0x400c814f033e) (w 0x11657d8170806f 0x14b436886670ef5 0x6d44cd81bf0d4a 0x2bec111871f02d2))) (q (q (w 0x5c43188595039a 0x13600b87d1003a 0x8bc027c22302e1 0x10c07984a7051e) (w 0x67c08b8119009a 0x10b40ab404d802e 0xc5c4af83e90d06 0x2c5436882ed0cbe)) (q (w 0x1340e082291452 0x13a026c19f0bae 0x28a414787d3022e 0x24d417680f301b2) (w 0x13600b819f009a 0xa12027c1b9002d 0x26dc02b82a90136 0xec08b80bf1bb2))))) (q (q (q (q (w 0x13c18581711336 0x212c48f81a10eea 0xd741ac8a5f05da 0x175c026846106c2) (w 0x13600b819f029e 0x1f040b481170089 0x277406c83ef1ef2 0x53c0cf804d041a)) (q (w 0x640068037002e 0x14dc0ab404d8002 0xc5c49a86830d02 0x32d451489950cbe) (w 0x1c34368895f024e 0x351a029c6c10d9e 0x344142890f0c4e 0x36246ec83970552))) (q (q (w 0x11841b0835905da 0x28dc38680531ca6 0x1b0411486d30d9e 0x5c0268015024e) (w 0x34000814f0bae 0xa8a026c19f006e 0x1b3c4cd88af0e96 0xfcc0df80bf084e)) (q (w 0x5a40c1818507da 0x4643de804502e2 0x1160a788b9022e 0x9242f7864306d9) (w 0x32a02ec9f307d2 0xc9459c853b08ce 0x79445789771f5a 0xb9402e8aad06b6)))) (q (q (q (w 0x22c4414819f1282 0x1b440a788bb1172 0x1b3c3a586d30e6a 0x1d4457405d8382) (w 0x127c25381351a8a 0x634296841d02c2 0x197c2f786830bd6 0x5c0a78b1507d2)) (q (w 0x1cd437b86d112be 0x28b412481c10da6 0x67c6ec828f0446 0x26aa02fc001001a) (w 0x24c0db85810d7e 0x88c02f8aad02e2 0x1d2c02e8dd9051e 0x5c02281c10d9e))) (q (q (w 0x22e4454819f001a 0x53c02688bb006e 0x22a022c0010032 0x32d471881290a66) (w 0x17636086d112be 0x17202fc0c50285 0x67c4a081e5155a 0x127c155405d9176)) (q (w 0x14b40f285bd0f2e 0xc5c09486830f7a 0x257c4588cb50cbe 0x1b0436986c30da2) (w 0x1364794864880c3 0x19431e85bd0956 0x28b40308aad03ca 0x22bc4d5805d1bb2)))))) (q (q (q (q (q (w 0x9c451b874b00be 0x49c36086d30d9e 0x22e445d8045002a 0x340a7804d1152) (w 0x30a022c19f006e 0x49c00d80df0a66 0x4c1ed80150e1e 0x32ac10688e113ba)) (q (w 0x53c022809f0e66 0x6e0cf8037001a 0x1c7c01cc6330071 0x2ec5b6899b1cb2) (w 0x4ec2f54045803a 0x337c20e803309c6 0x4d400e8045028a 0x344117403387a6))) (q (q (w 0x37641ab82a90082 0xbb44ca8d891722 0x8a4367870d0066 0x1ba409a81170382) (w 0x175c00b81db07a6 0xdc0068019029e 0x6c000867b033e 0x842b986208067)) (q (w 0x39640bf81bd0c66 0x11140158b6d03de 0x1634109401d803a 0x32bc06e852d034a) (w 0x5d42108665072e 0x834176801d0fa2 0x540a7819f1282 0x1f1a00ec017080a)))) (q (q (q (w 0xbe408685ff01ee 0x10406e87c10fa2 0x37641ab83970552 0x7406c83db07b2) (w 0x1cf451b870d080a 0x1b4436986cf002e 0x5409386c10452 0x3400c85d70066)) (q (w 0x6c33d819f006e 0xe4663401d8002 0x53c05d8b6d0126 0x2b40de8cc68043) (w 0x53c45789ab00e2 0x31bc30185ea8057 0x6dc0de801f05f2 0x1124271851f038a))) (q (q (w 0x3d0c19281e10b02 0x45c01087bd0056 0x5c0ed83d3026a 0x7a010c14f033e) (w 0x1ef40e281bd16da 0x72c2c0852d0892 0x3144bb8fad064a 0x49c00b84050056)) (q (w 0x22a445c8021002a 0x400c814f003a 0x6c0cf8037001a 0x1c343328df2803b) (w 0x49c3e08b911516 0x101400a852d088a 0x125c00b80130dd2 0x6c00e809f0e66))))) (q (q (q (q (w 0x640a7819f006e 0x6e47c7401b801a 0x67c05986d500de 0x21c01888ac803b) (w 0x6c4190805a803f 0x59c0718b1109b6 0x1c6d380a9005e 0x5c0348031080a)) (q (w 0x7600e80a1033e 0x8600d80010032 0x3edc43684b90229 0x1ac18580e91f1e) (w 0x53c0cf800f115e 0x6407e8021001a 0x6c00086c9082e 0x31e402383da801f))) (q (q (w 0x3a424f890d12aa 0x105c22b81f515fe 0x3f40078013002e 0x640a7819f0162) (w 0x8400d800d0002 0x4e6258a6e801f 0x127c4a089e70c92 0x369c05488af1356)) (q (w 0x28dc03480310182 0x120c36086d3002e 0x7c0a788b9024e 0x7e0a788bb033e) (w 0x53c00f80351159 0x8400d80010032 0x7e006800f002a 0x38c11084811829)))) (q (q (q (w 0x59c0b281631b12 0x1c01680a9004a 0xd5c2308a5f03d6 0x115c0348031080a) (w 0x6c2eb801700a6 0x1b3c386801f0042 0x1b0436986f70006 0x53c0078015001a)) (q (w 0xe0cf80010032 0x1e0438031002d 0x400c819f0006 0xd400b40038036) (w 0xe00c801b0006 0xe5c34880dd0275 0x3651489b706ae 0x5c0dc8135022e))) (q (q (w 0x53c43982ed01ce 0x1634328400f833e 0x30ac1ab81bd0086 0x346ba8b6d0082) (w 0x3c00b804f0096 0x39c17681a10eea 0x53c439887f1042 0x2de2006c19f10ee)) (q (w 0x1a8c31085810892 0x754343879310fa 0x2547f187410392 0x221c315814d19de) (w 0x67c43b8d23001a 0xc3ff80e70032 0x400c801d0002 0x1bb402b8290801b))))))) (q (q (q (q (q (w 0x266c01d86ab017e 0x9b45b983670552 0x364451489b71bb2 0xbb40278135022e) (w 0x3762007c19f002e 0x364451489b704b2 0x16f426c8bd88037 0x7943c9837d0c4e)) (q (w 0x35d4055887d0b1a 0x1dd400780150036 0xbb40d080170eaa 0x208407385d7110e) (w 0x22240a7887310fe 0x16d2007c19f10ee 0xb840968dd50362 0x6e0cf801b002e))) (q (q (w 0x6c08b8027002d 0x175c00d401d8bae 0x16d40ae8c2a8037 0x2a0200fcdb51baa) (w 0x17f40fe858d152a 0xfbc008816910fa 0x4600a862b1112 0x127c2c088e903f5)) (q (w 0x2a010c143069e 0x14046158a810506 0x441ab81030b1a 0x8443e82e101ce) (w 0x5c44481c7002a 0x7c17081a10eaa 0x7400d81171aea 0x21dc691800f038e)))) (q (q (q (w 0x21fc41087ff033e 0x400c814f10e6 0x2e001800d1112 0xd4420f801306fd) (w 0x3d46d3887d093e 0x5c3aa877500d2 0x1ffc0cf82ed0342 0x53c439887f1042)) (q (w 0x5400688890032 0x39c000800b0d92 0xd443d400d8006 0x2c00c800d110e) (w 0x6400580070006 0x18a001c001033e 0x1d9c04d893d08da 0xd6415486db050a))) (q (q (w 0x8244ca8d8905a6 0x1bdc386892311c6 0x1b3c1388937146e 0x49c36082290da6) (w 0x12400a4007879e 0x175c33d8179000e 0x90c01e4007833e 0x3222005c8e31222)) (q (w 0x3eac2448649051e 0x1f52006c2ef0956 0x23c0a5852d00a2 0x238c005800d0f5a) (w 0x28dc39a874b117a 0x1b4c36789371272 0x12400a81270d82 0x40018007033e))))) (q (q (q (q (w 0xd84029400b802e 0x12449c884f11ea 0x175c0cf80070016 0xc40d80030002) (w 0x18546e48488800f 0x238c01180290892 0x1b043698735002e 0x12400a81ab024e)) (q (w 0x5e2005c14f117a 0xc5c0ab400d8006 0x32d451483e90a6e 0x1b4449c8361028e) (w 0x5409386c10452 0x19042eb819f0092 0xc000800d0016 0x1e001881b000e))) (q (q (w 0x1c001809f11c5 0x64001881b033e 0xaa408e8620800f 0xb4c1b08359051e) (w 0x22f41048d89132a 0x1bdc386814f109e 0x1b0436986cf146e 0x115c49b85d7033e)) (q (w 0x12447a8019002e 0x60c20d89cc8017 0x2c04386b314e6 0x5c00c80491936) (w 0x2e0008003000e 0x5448881731271 0x5c024808500f2 0x400180070016)))) (q (q (q (w 0x222c001881b0032 0x162000c1970006 0x22f4001c0910106 0x2442003c0170002) (w 0x1c0f380030242 0x1e00b8001029e 0x1674005c055007d 0x140e9814f1a26)) (q (w 0x1eba006c00102f2 0x74c0a7855903b2 0x5ec3d6400f8002 0x3943ea814b03b2) (w 0x40e9800d001e 0x52c3d6400d800e 0x3400b40118faa 0x344c0058110801b))) (q (q (w 0x400281d3001e 0x40088008800b 0x78c1e78007000a 0x5c000800d03be) (w 0x40018004800f 0x53c00380171036 0x352 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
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
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h57 h59 h61 h95 h97
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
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
  have u62 := (R u63 (R u61 (R u57 Z3125 57) 61) 63)
  have u53 := (R u63 (R u61 (R u57 Z3135 57) 61) 63)
  have u45 := (R u63 (R u61 (R u57 Z3136 57) 61) 63)
  have u29 := (R u63 (R u61 (R u57 Z3137 57) 61) 63)
  have good : Claims4 f s2521676 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3965 u29 29),(R u1 Z8 1),(R u1 Z8 1)⟩,Z808,Z1763,Z2682⟩,⟨⟨Z288,Z4043,Z288,Z288⟩,(R u82 Z1007 82),(R u98 Z1950 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u65 Z447 65),(R Z4129 u45 45),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1222,(R u98 Z2154 98),Z3575⟩,⟨Z660,Z1441,Z2329,Z3864⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3983,(R u1 Z103 1),(R u1 Z103 1)⟩,Z827,(R Z1795 u97 97),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z329,(R Z4061 u29 29),Z329,Z329⟩,Z1070,Z2013,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z525,Z4150,Z525,Z525⟩,(R Z1286 u121 121),(R (R Z2217 u111 111) u123 123),Z3639⟩,⟨Z703,Z1530,Z2370,Z3909⟩⟩,⟨⟨⟨Z173,Z4006,Z173,Z173⟩,(R u82 Z910 82),(R u98 Z1839 98),Z2859⟩,⟨⟨Z352,Z4081,Z352,Z352⟩,(R u82 Z1113 82),Z2045,Z3359⟩,⟨Z557,Z1341,Z2241,Z3722⟩,⟨(R (R Z749 u31 31) u47 47),(R u127 (R u95 Z1592 95) 127),(R (R Z2484 u111 111) u128 128),Z3928⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4025,(R u1 Z211 1),(R u1 Z211 1)⟩,Z961,(R Z1901 u97 97),(R u57 Z2922 57)⟩,⟨⟨Z400,Z4112,Z400,Z400⟩,Z1182,(R u57 Z2080 57),Z3495⟩,⟨Z614,Z1401,Z2267,Z3794⟩,⟨Z784,(R Z1658 u128 128),Z2623,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3970,(R u65 Z26 65),(R u65 Z26 65)⟩,Z814,Z1770,Z2692⟩,⟨⟨Z304,Z4048,Z304,Z304⟩,(R u82 Z1011 82),(R (R Z1982 u47 47) u55 55),Z3112⟩,⟨⟨Z486,Z4135,Z486,Z486⟩,Z1227,(R u98 Z2163 98),Z3602⟩,⟨Z666,(R u95 Z1474 95),Z2356,Z3895⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3987,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 (R u1 Z838 1) 18),(R u34 Z1811 34),(R (R Z2778 u53 53) u62 62)⟩,⟨⟨Z333,Z4067,Z333,Z333⟩,(R u18 Z1081 18),Z2020,Z3318⟩,⟨⟨Z539,Z4154,Z539,Z539⟩,Z1311,(R (R Z2221 u111 111) u123 123),Z3651⟩,⟨Z715,Z1535,Z2377,Z3914⟩⟩,⟨⟨⟨Z177,Z4010,Z177,Z177⟩,Z917,Z1852,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z382,(R Z4093 u53 53),Z382,Z382⟩,(R u82 Z1120 82),Z2052,Z3434⟩,⟨Z565,(R (R Z1364 u31 31) u59 59),Z2252,Z3756⟩,⟨(R u95 Z758 95),(R u127 (R u95 Z1598 95) 127),(R (R Z2539 u97 97) u121 121),Z3932⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4029 u53 53),(R u65 Z231 65),(R u65 Z231 65)⟩,Z970,(R u34 Z1911 34),(R u57 Z2968 57)⟩,⟨⟨Z404,Z4116,Z404,Z404⟩,Z1189,Z2103,Z3505⟩,⟨Z618,Z1412,Z2271,Z3823⟩,⟨Z788,(R u34 (R u1 Z1669 1) 34),(R Z2643 u119 119),(R Z3951 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3974,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z818,Z1780,Z2697⟩,⟨⟨Z310,(R Z4053 u29 29),Z310,Z310⟩,(R (R Z1048 u29 29) u53 53),Z1988,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z504,(R Z4140 u62 62),Z504,Z504⟩,Z1232,(R (R Z2191 u47 47) u59 59),Z3617⟩,⟨Z676,(R u95 Z1484 95),Z2361,Z3900⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3994,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 (R u65 Z866 65) 82),(R u34 Z1815 34),Z2787⟩,⟨⟨Z342,Z4071,Z342,Z342⟩,(R u18 Z1089 18),Z2028,Z3328⟩,⟨⟨Z544,(R Z4160 u53 53),Z544,Z544⟩,(R u82 Z1323 82),Z2228,Z3680⟩,⟨Z720,Z1542,(R (R Z2459 u47 47) u64 64),Z3919⟩⟩,⟨⟨⟨Z187,(R Z4016 u62 62),Z187,Z187⟩,Z935,Z1881,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z386,Z4103,Z386,Z386⟩,(R (R Z1151 u31 31) u55 55),Z2056,Z3463⟩,⟨Z594,(R u95 Z1372 95),Z2256,Z3762⟩,⟨(R Z772 u111 111),Z1617,(R u98 (R u82 Z2583 82) 98),Z3936⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4034 u29 29),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z981 18),(R u98 Z1932 98),Z3007⟩,⟨⟨(R u1 Z417 1),Z4120,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1197,Z2117,Z3524⟩,⟨Z648,Z1429,Z2309,Z3830⟩,⟨Z792,(R u98 Z1737 98),Z2652,(R Z3956 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3979,(R u1 Z99 1),(R u1 Z99 1)⟩,Z822,Z1790,Z2736⟩,⟨⟨Z317,(R Z4057 u29 29),Z317,Z317⟩,Z1059,(R (R Z2008 u111 111) u119 119),Z3222⟩,⟨⟨Z518,(R Z4144 u53 53),Z518,Z518⟩,(R u57 Z1251 57),Z2198,Z3632⟩,⟨Z681,Z1512,Z2365,Z3904⟩⟩,⟨⟨⟨Z139,(R Z3998 u45 45),Z139,Z139⟩,(R u82 Z903 82),(R u98 Z1829 98),Z2795⟩,⟨⟨Z347,Z4075,Z347,Z347⟩,(R u82 Z1103 82),Z2041,Z3339⟩,⟨⟨Z548,(R Z4167 u62 62),Z548,Z548⟩,(R u82 Z1331 82),Z2233,Z3688⟩,⟨Z724,(R u127 (R u95 Z1583 95) 127),Z2476,Z3923⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4020,(R u1 Z199 1),(R u1 Z199 1)⟩,Z941,Z1893,(R Z2911 u128 128)⟩,⟨⟨Z391,Z4107,Z391,Z391⟩,(R u95 Z1157 95),Z2060,Z3488⟩,⟨Z607,Z1395,Z2261,Z3787⟩,⟨Z780,(R (R Z1630 u31 31) u64 64),(R (R Z2615 u55 55) u59 59),Z3942⟩⟩,⟨⟨⟨Z261,Z4039,Z261,Z261⟩,(R u18 Z986 18),(R u98 Z1943 98),(R Z3016 u121 121)⟩,⟨⟨(R u65 Z440 65),(R Z4125 u45 45),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1212,(R u98 Z2145 98),Z3542⟩,⟨Z653,Z1437,(R Z2324 u111 111),Z3858⟩,⟨Z796,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2678,Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3966,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z810,Z1764,Z2683⟩,⟨⟨(R Z296 u66 66),Z4044,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1008 82),Z1958,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u65 Z450 65),(R Z4131 u45 45),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1223,(R u98 Z2157 98),Z3577⟩,⟨Z663,Z1442,Z2342,Z3866⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3984,(R u1 Z104 1),(R u1 Z104 1)⟩,Z828,(R Z1796 u97 97),(R Z2751 u125 125)⟩,⟨⟨Z330,(R Z4063 u29 29),Z330,Z330⟩,Z1071,Z2014,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z529,(R Z4151 u62 62),Z529,Z529⟩,Z1288,(R Z2218 u111 111),Z3641⟩,⟨Z705,Z1532,Z2371,Z3911⟩⟩,⟨⟨⟨Z174,(R Z4007 u53 53),Z174,Z174⟩,(R u82 Z912 82),(R u98 Z1840 98),Z2878⟩,⟨⟨Z377,(R Z4083 u45 45),Z377,Z377⟩,(R u82 Z1114 82),Z2046,Z3395⟩,⟨Z558,Z1349,Z2242,Z3724⟩,⟨(R (R Z750 u31 31) u47 47),(R u127 (R u95 Z1594 95) 127),(R (R Z2485 u111 111) u128 128),Z3929⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4026,(R u1 Z213 1),(R u1 Z213 1)⟩,Z964,(R Z1903 u97 97),(R u61 (R u57 Z2930 57) 61)⟩,⟨⟨Z401,(R Z4113 u62 62),Z401,Z401⟩,Z1184,Z2091,Z3496⟩,⟨Z615,Z1403,Z2268,Z3799⟩,⟨Z785,(R u34 (R u1 Z1663 1) 34),Z2624,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3971 u45 45),(R u65 Z28 65),(R u65 Z28 65)⟩,Z815,Z1777,Z2693⟩,⟨⟨Z307,(R Z4049 u62 62),Z307,Z307⟩,(R u82 Z1012 82),(R (R Z1983 u47 47) u55 55),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z489,(R Z4136 u53 53),Z489,Z489⟩,Z1228,Z2166,Z3613⟩,⟨Z669,(R u95 Z1475 95),Z2357,Z3896⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3988,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 (R u65 Z859 65) 82),(R u34 Z1812 34),Z2781⟩,⟨⟨Z335,Z4068,Z335,Z335⟩,(R u18 Z1082 18),Z2021,Z3321⟩,⟨⟨Z541,Z4156,Z541,Z541⟩,(R u82 Z1316 82),(R (R Z2222 u111 111) u123 123),Z3661⟩,⟨Z716,Z1536,Z2435,Z3916⟩⟩,⟨⟨⟨Z184,Z4013,Z184,Z184⟩,Z922,Z1856,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z383,Z4095,Z383,Z383⟩,(R u82 Z1121 82),Z2053,Z3439⟩,⟨Z588,(R (R Z1366 u31 31) u59 59),Z2253,Z3758⟩,⟨(R u95 Z762 95),(R u127 (R u95 Z1599 95) 127),(R u34 (R u18 Z2557 18) 34),Z3933⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4030,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z971 18),(R u34 Z1916 34),(R u57 Z2969 57)⟩,⟨⟨Z405,Z4117,Z405,Z405⟩,Z1190,(R (R Z2114 u97 97) u121 121),Z3506⟩,⟨Z619,Z1413,Z2273,Z3826⟩,⟨Z789,(R u34 (R Z1729 u2 2) 34),(R (R Z2645 u119 119) u123 123),Z3952⟩⟩⟩,⟨⟨⟨⟨Z88,Z3975,Z88,Z88⟩,Z819,Z1781,Z2699⟩,⟨⟨Z314,(R Z4054 u29 29),Z314,Z314⟩,Z1053,Z1997,(R Z3123 u128 128)⟩,⟨⟨(R Z509 u66 66),Z4141,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1233,(R (R Z2193 u47 47) u59 59),Z3618⟩,⟨Z678,(R u95 Z1487 95),Z2362,Z3901⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3995,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1826 98),Z2788⟩,⟨⟨Z344,Z4072,Z344,Z344⟩,(R u18 Z1093 18),Z2031,Z3333⟩,⟨⟨Z545,(R (R Z4161 u53 53) u62 62),Z545,Z545⟩,(R u82 Z1325 82),Z2229,Z3683⟩,⟨Z721,Z1545,(R (R Z2460 u47 47) u64 64),Z3920⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4017,(R Z190 u66 66),(R Z190 u66 66)⟩,Z936,Z1886,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z387,(R Z4104 u45 45),Z387,Z387⟩,(R (R Z1153 u31 31) u55 55),Z2057,Z3464⟩,⟨Z598,(R u95 Z1384 95),Z2257,Z3763⟩,⟨Z777,Z1623,(R u98 (R u82 Z2586 82) 98),Z3938⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4035,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z983 18),(R u98 Z1936 98),Z3010⟩,⟨⟨(R u1 Z423 1),Z4122,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1199,(R u34 Z2128 34),Z3536⟩,⟨Z650,Z1432,Z2311,Z3831⟩,⟨Z793,(R u98 Z1739 98),Z2664,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3980 u62 62),(R u1 Z100 1),(R u1 Z100 1)⟩,Z823,Z1791,Z2745⟩,⟨⟨Z318,(R Z4058 u29 29),Z318,Z318⟩,Z1064,(R (R Z2009 u111 111) u119 119),Z3223⟩,⟨⟨Z519,Z4145,Z519,Z519⟩,Z1267,Z2200,Z3633⟩,⟨Z690,Z1514,Z2367,Z3906⟩⟩,⟨⟨⟨Z146,Z4000,Z146,Z146⟩,(R u82 Z906 82),(R u98 Z1836 98),Z2799⟩,⟨⟨Z349,Z4077,Z349,Z349⟩,(R u82 Z1107 82),Z2042,Z3351⟩,⟨Z551,(R u82 Z1332 82),Z2235,Z3716⟩,⟨(R Z745 u31 31),(R u127 (R u95 Z1586 95) 127),Z2479,(R Z3924 u29 29)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4022,(R u1 Z205 1),(R u1 Z205 1)⟩,Z948,Z1894,(R u61 (R u57 Z2917 57) 61)⟩,⟨⟨Z393,Z4108,Z393,Z393⟩,(R u95 Z1160 95),Z2063,Z3489⟩,⟨Z610,Z1398,Z2262,Z3789⟩,⟨Z781,(R (R Z1631 u31 31) u64 64),(R (R Z2616 u55 55) u59 59),Z3943⟩⟩,⟨⟨⟨Z262,(R Z4040 u45 45),Z262,Z262⟩,(R u82 Z997 82),(R u98 Z1944 98),Z3071⟩,⟨⟨(R u65 Z441 65),(R Z4126 u45 45),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1214,(R u98 Z2148 98),Z3543⟩,⟨Z654,Z1438,(R (R Z2325 u111 111) u125 125),Z3860⟩,⟨Z797,Z1746,Z2679,Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3967,(R u65 Z24 65),(R u65 Z24 65)⟩,Z812,Z1765,Z2690⟩,⟨⟨(R Z298 u66 66),(R Z4045 u53 53),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1009 82),Z1965,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u65 Z452 65),(R (R Z4132 u45 45) u62 62),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1224,(R u98 Z2160 98),Z3578⟩,⟨Z664,Z1443,Z2344,Z3868⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3985 u29 29),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 (R u1 Z833 1) 18),Z1799,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z331,(R (R Z4064 u29 29) u62 62),Z331,Z331⟩,Z1072,Z2016,(R Z3229 u128 128)⟩,⟨⟨Z530,(R Z4152 u62 62),Z530,Z530⟩,(R u18 Z1293 18),(R (R Z2219 u111 111) u123 123),Z3642⟩,⟨Z709,Z1533,Z2374,Z3912⟩⟩,⟨⟨⟨Z175,(R Z4008 u53 53),Z175,Z175⟩,(R u82 Z914 82),(R u98 Z1841 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z378,Z4085,Z378,Z378⟩,(R u82 Z1115 82),Z2047,Z3397⟩,⟨Z559,Z1355,Z2247,Z3729⟩,⟨Z751,(R u127 (R u95 Z1595 95) 127),(R (R Z2486 u111 111) u128 128),(R Z3930 u45 45)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4027,(R u65 Z221 65),(R u65 Z221 65)⟩,Z965,Z1905,(R u61 (R u57 Z2931 57) 61)⟩,⟨⟨Z402,(R Z4114 u45 45),Z402,Z402⟩,Z1186,Z2094,Z3498⟩,⟨Z616,Z1404,Z2269,Z3800⟩,⟨Z786,(R u34 (R u1 Z1666 1) 34),(R (R Z2641 u119 119) u123 123),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3972,(R u65 Z29 65),(R u65 Z29 65)⟩,Z816,Z1778,Z2695⟩,⟨⟨Z308,(R Z4050 u29 29),Z308,Z308⟩,Z1021,(R (R Z1984 u47 47) u55 55),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z497,Z4137,Z497,Z497⟩,Z1229,Z2170,Z3614⟩,⟨Z670,(R u95 Z1476 95),Z2358,Z3897⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3991,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 (R u65 Z862 65) 82),(R u34 Z1813 34),Z2782⟩,⟨⟨Z336,(R Z4069 u45 45),Z336,Z336⟩,(R u18 Z1083 18),Z2025,Z3325⟩,⟨⟨Z542,(R Z4157 u62 62),Z542,Z542⟩,(R u82 Z1319 82),Z2223,Z3665⟩,⟨Z718,Z1539,(R (R Z2456 u47 47) u64 64),(R Z3917 u62 62)⟩⟩,⟨⟨⟨Z185,Z4014,Z185,Z185⟩,Z924,(R (R Z1877 u45 45) u53 53),Z2897⟩,⟨⟨Z384,Z4099,Z384,Z384⟩,Z1129,Z2054,Z3445⟩,⟨Z590,(R (R Z1367 u31 31) u59 59),Z2254,Z3760⟩,⟨(R u95 Z764 95),(R u95 Z1600 95),(R u34 (R u18 Z2560 18) 34),Z3934⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4032,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z972 18),(R u34 Z1917 34),Z3003⟩,⟨⟨Z406,Z4118,Z406,Z406⟩,Z1191,(R (R Z2115 u97 97) u121 121),Z3517⟩,⟨Z620,Z1424,Z2275,Z3828⟩,⟨Z790,(R u98 Z1735 98),(R (R Z2646 u119 119) u123 123),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z3976 u53 53),(R u1 Z90 1),(R u1 Z90 1)⟩,Z820,Z1782,Z2732⟩,⟨⟨Z315,(R (R Z4055 u29 29) u45 45),Z315,Z315⟩,Z1057,(R (R Z2005 u111 111) u119 119),Z3220⟩,⟨⟨(R Z510 u66 66),Z4142,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1235,(R (R Z2195 u47 47) u59 59),Z3619⟩,⟨Z679,(R Z1498 u125 125),Z2363,(R Z3902 u29 29)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3996,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z901 82),(R u98 Z1827 98),Z2793⟩,⟨⟨Z345,Z4073,Z345,Z345⟩,(R u18 Z1094 18),Z2039,Z3335⟩,⟨⟨Z546,Z4163,Z546,Z546⟩,(R u82 Z1328 82),Z2230,Z3684⟩,⟨Z722,Z1546,Z2472,Z3921⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4018 u29 29),(R Z191 u66 66),(R Z191 u66 66)⟩,Z938,Z1887,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z388,Z4105,Z388,Z388⟩,(R (R Z1154 u31 31) u55 55),Z2058,Z3465⟩,⟨Z599,(R Z1391 u123 123),Z2258,Z3764⟩,⟨Z778,(R (R Z1628 u31 31) u64 64),(R u98 (R u82 Z2587 82) 98),(R Z3939 u62 62)⟩⟩,⟨⟨⟨Z244,Z4036,Z244,Z244⟩,(R u18 Z984 18),(R u98 Z1937 98),(R Z3013 u121 121)⟩,⟨⟨(R u65 Z434 65),(R Z4123 u62 62),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1200,(R u34 Z2134 34),Z3539⟩,⟨Z651,Z1433,Z2320,Z3832⟩,⟨Z794,(R u98 Z1740 98),Z2670,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3981,(R u1 Z101 1),(R u1 Z101 1)⟩,Z824,Z1792,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z319,(R Z4059 u29 29),Z319,Z319⟩,Z1065,(R (R Z2010 u111 111) u119 119),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z522,Z4146,Z522,Z522⟩,Z1273,Z2205,Z3635⟩,⟨Z700,(R (R Z1525 u29 29) u62 62),Z2368,Z3907⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4004,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z907 82),(R u98 Z1837 98),Z2802⟩,⟨⟨Z350,(R Z4078 u62 62),Z350,Z350⟩,(R u82 Z1108 82),Z2043,Z3352⟩,⟨Z554,(R u82 Z1334 82),Z2236,Z3719⟩,⟨(R (R Z747 u31 31) u47 47),(R u127 (R u95 Z1588 95) 127),(R (R Z2482 u111 111) u128 128),Z3925⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4023,(R u1 Z206 1),(R u1 Z206 1)⟩,Z949,Z1898,(R u61 (R u57 Z2918 57) 61)⟩,⟨⟨Z395,(R Z4109 u53 53),Z395,Z395⟩,(R u95 Z1169 95),Z2064,Z3491⟩,⟨Z612,Z1399,Z2265,Z3791⟩,⟨Z782,(R u95 Z1635 95),(R (R Z2619 u55 55) u59 59),Z3944⟩⟩,⟨⟨⟨Z275,Z4041,Z275,Z275⟩,(R u82 Z998 82),(R u98 Z1948 98),Z3091⟩,⟨⟨(R u65 Z443 65),(R Z4127 u45 45),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1215,(R u98 Z2151 98),Z3566⟩,⟨Z657,Z1439,(R (R Z2326 u111 111) u125 125),Z3861⟩,⟨Z805,Z1751,Z2680,Z3963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3969,(R u65 Z25 65),(R u65 Z25 65)⟩,Z813,Z1769,Z2691⟩,⟨⟨Z300,Z4046,Z300,Z300⟩,(R u82 Z1010 82),(R (R Z1979 u47 47) u55 55),Z3111⟩,⟨⟨Z455,Z4134,Z455,Z455⟩,Z1226,(R u98 Z2161 98),Z3579⟩,⟨Z665,Z1445,(R (R Z2354 u45 45) u62 62),Z3881⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3986 u29 29),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 (R u1 Z836 1) 18),(R u34 Z1803 34),Z2753⟩,⟨⟨Z332,Z4065,Z332,Z332⟩,Z1076,Z2019,Z3317⟩,⟨⟨Z531,(R Z4153 u53 53),Z531,Z531⟩,(R u18 Z1299 18),(R Z2220 u123 123),Z3644⟩,⟨Z711,Z1534,Z2375,(R Z3913 u53 53)⟩⟩,⟨⟨⟨Z176,Z4009,Z176,Z176⟩,(R u82 (R Z916 u66 66) 82),Z1850,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z380,Z4091,Z380,Z380⟩,(R u82 Z1119 82),Z2051,Z3399⟩,⟨Z564,(R (R Z1363 u31 31) u59 59),Z2250,Z3745⟩,⟨(R u95 Z753 95),(R u127 (R u95 Z1597 95) 127),(R (R Z2538 u97 97) u121 121),Z3931⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4028,(R u65 Z225 65),(R u65 Z225 65)⟩,Z969,(R u34 Z1910 34),Z2965⟩,⟨⟨Z403,Z4115,Z403,Z403⟩,Z1187,Z2097,Z3500⟩,⟨Z617,Z1407,Z2270,Z3813⟩,⟨Z787,(R u34 (R u1 Z1668 1) 34),(R (R Z2642 u119 119) u123 123),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3973,(R u65 Z31 65),(R u65 Z31 65)⟩,Z817,Z1779,Z2696⟩,⟨⟨Z309,(R Z4051 u29 29),Z309,Z309⟩,Z1023,Z1985,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z498,Z4139,Z498,Z498⟩,Z1230,Z2185,Z3616⟩,⟨Z671,Z1481,Z2359,Z3899⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3993,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 (R u65 Z864 65) 82),(R u34 Z1814 34),Z2783⟩,⟨⟨Z341,Z4070,Z341,Z341⟩,(R u18 Z1087 18),Z2026,Z3327⟩,⟨⟨Z543,(R Z4158 u53 53),Z543,Z543⟩,(R u82 Z1322 82),Z2224,Z3670⟩,⟨Z719,Z1541,(R (R Z2458 u47 47) u64 64),Z3918⟩⟩,⟨⟨⟨Z186,(R Z4015 u62 62),Z186,Z186⟩,Z934,Z1880,Z2898⟩,⟨⟨Z385,(R Z4101 u62 62),Z385,Z385⟩,Z1141,Z2055,Z3460⟩,⟨Z593,Z1369,Z2255,Z3761⟩,⟨(R u95 Z767 95),Z1606,(R u98 (R u82 Z2577 82) 98),(R Z3935 u53 53)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4033 u62 62),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z973 18),(R u34 Z1922 34),Z3004⟩,⟨⟨(R u1 Z411 1),(R Z4119 u53 53),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1192,(R (R Z2116 u97 97) u121 121),Z3521⟩,⟨(R (R Z643 u29 29) u45 45),Z1428,Z2307,Z3829⟩,⟨Z791,(R u98 Z1736 98),Z2647,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3977,(R u1 Z91 1),(R u1 Z91 1)⟩,Z821,Z1789,Z2733⟩,⟨⟨Z316,(R Z4056 u29 29),Z316,Z316⟩,Z1058,(R Z2006 u111 111),Z3221⟩,⟨⟨Z512,(R Z4143 u53 53),Z512,Z512⟩,(R u57 Z1239 57),(R (R Z2196 u47 47) u59 59),Z3620⟩,⟨Z680,Z1500,Z2364,Z3903⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3997 u45 45),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z902 82),(R u98 Z1828 98),Z2794⟩,⟨⟨Z346,(R Z4074 u53 53),Z346,Z346⟩,(R u18 Z1095 18),Z2040,Z3337⟩,⟨⟨Z547,(R Z4164 u62 62),Z547,Z547⟩,(R u82 Z1329 82),Z2231,Z3686⟩,⟨Z723,Z1547,Z2474,Z3922⟩⟩,⟨⟨⟨Z194,Z4019,Z194,Z194⟩,Z940,Z1892,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z389,Z4106,Z389,Z389⟩,(R (R Z1155 u31 31) u55 55),Z2059,Z3467⟩,⟨Z606,Z1394,Z2259,Z3784⟩,⟨Z779,(R (R Z1629 u31 31) u64 64),Z2594,Z3940⟩⟩,⟨⟨⟨Z249,Z4038,Z249,Z249⟩,(R u18 Z985 18),(R u98 Z1942 98),(R Z3015 u121 121)⟩,⟨⟨(R u65 Z437 65),(R Z4124 u45 45),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1202,(R u34 Z2135 34),Z3540⟩,⟨Z652,Z1436,(R (R Z2323 u111 111) u125 125),Z3854⟩,⟨Z795,(R u98 Z1742 98),Z2671,(R Z3960 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3982,(R u1 Z102 1),(R u1 Z102 1)⟩,Z826,(R Z1794 u97 97),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z320,(R (R Z4060 u29 29) u53 53),Z320,Z320⟩,Z1069,Z2011,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z524,Z4149,Z524,Z524⟩,(R Z1285 u121 121),Z2211,Z3637⟩,⟨Z702,Z1529,Z2369,(R Z3908 u45 45)⟩⟩,⟨⟨⟨Z172,Z4005,Z172,Z172⟩,(R u82 Z909 82),(R u98 Z1838 98),Z2805⟩,⟨⟨Z351,Z4079,Z351,Z351⟩,(R u82 Z1109 82),Z2044,Z3357⟩,⟨Z556,Z1337,Z2240,Z3721⟩,⟨(R (R Z748 u31 31) u47 47),(R u127 (R u95 Z1589 95) 127),(R Z2483 u111 111),Z3926⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4024 u45 45),(R u1 Z207 1),(R u1 Z207 1)⟩,Z950,(R Z1900 u97 97),(R u61 (R u57 Z2919 57) 61)⟩,⟨⟨Z399,Z4110,Z399,Z399⟩,(R Z1178 u119 119),(R u57 Z2067 57),Z3493⟩,⟨Z613,Z1400,Z2266,Z3792⟩,⟨Z783,(R u95 Z1640 95),(R (R Z2620 u55 55) u59 59),(R Z3945 u29 29)⟩⟩,⟨⟨⟨Z287,Z4042,Z287,Z287⟩,(R u82 Z1000 82),(R u98 Z1949 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u65 Z446 65),(R (R Z4128 u45 45) u53 53),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1218,(R u98 Z2152 98),Z3572⟩,⟨Z659,Z1440,(R (R Z2328 u111 111) u125 125),Z3863⟩,⟨Z807,Z1752,Z2681,Z3964⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
