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
private def s2521676 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 12214992912) (lf 286727) (lf 286727)) (lf 53328528793617) (lf 1581121) (lf 1013430876934635680)) (node (node (lf 86321394720907) (lf 15436333086) (lf 86321394720907) (lf 86321394720907)) (lf 1384489) (lf 99739700883462732043010058) (lf 132507057627309)) (node (node (lf 10134659219) (lf 113262180548666) (lf 10134659219) (lf 10134659219)) (lf 11745419407) (lf 132506252353741) (lf 3260675)) (node (node (lf 50031738724379) (lf 16644833376) (lf 50031738724379) (lf 50031738724379)) (lf 136901614297269) (lf 123709622493337) (lf 3227973))) (node (node (node (lf 4764852231) (lf 10939990040) (lf 4764852231) (lf 4764852231)) (lf 123705863954585) (lf 1679561) (lf 127558852821190)) (node (node (lf 25840603750407) (lf 1753123) (lf 25840603750407) (lf 25840603750407)) (lf 12416524425) (lf 6241755211) (lf 132506722107568)) (node (node (lf 99516339658901) (lf 12885729344) (lf 99516339658901) (lf 99516339658901)) (lf 132503030849705) (lf 120410953392339) (lf 3490065)) (node (node (lf 120409073901723) (lf 16644915306) (lf 120409073901723) (lf 120409073901723)) (lf 33539064422427) (lf 121510733439179) (lf 3211609))) (node (node (node (lf 22541666230281) (lf 86871887822876) (lf 22541666230281) (lf 22541666230281)) (lf 319523) (lf 127007486173319) (lf 8855486620552901755048)) (node (node (lf 113811198697607) (lf 16912769148) (lf 113811198697607) (lf 113811198697607)) (lf 129205167038635) (lf 1695823) (lf 139104664330421)) (node (node (lf 118209782161559) (lf 14362984526) (lf 118209782161559) (lf 118209782161559)) (lf 1466419) (lf 16443416787) (lf 3195173)) (node (lf 121506572181645) (lf 68723839311925) (lf 53332555767837) (lf 3309929))) (node (node (node (lf 2885804043) (lf 131951865233436) (lf 2885804043) (lf 2885804043)) (lf 1482925) (lf 14027399367) (lf 68727060930667)) (node (node (lf 97316510998665) (lf 12483739706) (lf 97316510998665) (lf 97316510998665)) (lf 15906218155) (lf 62128917192783) (lf 1711436585662906428)) (node (node (lf 84628054252200188107210760) (lf 16107880560) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12416622741) (lf 118761685827734) (lf 3211577)) (node (lf 10805829787) (lf 139101174472861) (lf 139103322218701) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 113259361976336) (lf 1204359) (lf 1204359)) (lf 53328528777241) (lf 1441187618644951072) (lf 1859683)) (node (node (lf 95118293082253) (lf 138549069316126) (lf 95118293082253) (lf 95118293082253)) (lf 3825606697) (lf 129206509478091) (lf 9298240007367613317292)) (node (node (lf 10403111059) (lf 12483076154) (lf 10403111059) (lf 10403111059)) (lf 62125695688749) (lf 123709085524113) (lf 3482023)) (node (node (lf 50029859659787) (lf 15705350250) (lf 50029859659787) (lf 50029859659787)) (lf 136901614297257) (lf 136904298930329) (lf 3211591))) (node (node (node (lf 10134560903) (lf 105563317338136) (lf 10134560903) (lf 10134560903)) (lf 106113677893785) (lf 1876173) (lf 127008761233574)) (node (node (lf 87420906365067) (lf 15033172003) (lf 87420906365067) (lf 87420906365067)) (lf 1400875) (lf 7315496973) (lf 958515)) (node (node (lf 1237015) (lf 131954281152576) (lf 1237015) (lf 1237015)) (lf 132504104607917) (lf 119861130461395) (lf 3211543)) (node (node (lf 8043618172539944263826) (lf 16913465468) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 1414162721943142426) (lf 990912328639266970) (lf 3539291))) (node (node (node (lf 92918464454791) (lf 12215091228) (lf 92918464454791) (lf 92918464454791)) (lf 1466531) (lf 1035945575462789254) (lf 59930564976683)) (node (node (lf 7600842271574514024582) (lf 11677491246) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 6862972516324592599178) (lf 1504245711217672206) (lf 136905641238745)) (node (node (lf 118209782210711) (lf 15369617486) (lf 118209782210711) (lf 118209782210711)) (lf 102816485367955) (lf 14564368533) (lf 3326245)) (node (lf 8117288054694580748428) (lf 95509714816837451367415836) (lf 105181121517887267174711324) (lf 3539307))) (node (node (node (lf 10403029131) (lf 10940039198) (lf 10403029131) (lf 10403029131)) (lf 1368103) (lf 14564335817) (lf 68727060930605)) (node (node (lf 6493974569610265067656) (lf 1753270) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12684992653) (lf 53331750395921) (lf 139104664527037)) (node (node (lf 119309428007063) (lf 14630559834) (lf 119309428007063) (lf 119309428007063)) (lf 16443154581) (lf 53332287234073) (lf 3522875)) (node (lf 10671579287) (lf 9298023808194401697964) (lf 139103053652125) (lf 3375485)))) (node (node (node (node (lf 1335443) (lf 15436218384) (lf 1335443) (lf 1335443)) (lf 35736342700049) (lf 12953460897) (lf 893029)) (node (node (lf 918828892453707914) (lf 1491107) (lf 918828892453707914) (lf 918828892453707914)) (lf 7046766601) (lf 129207314800843) (lf 1657386792527724592)) (node (node (lf 14161436819) (lf 131953878499386) (lf 14161436819) (lf 14161436819)) (lf 62126769446959) (lf 8265082710607389065360) (lf 3178761)) (node (node (lf 120407194837147) (lf 2031845) (lf 120407194837147) (lf 120407194837147)) (lf 136901614280857) (lf 9150593986187708924056) (lf 3244363))) (node (node (node (lf 11208351879) (lf 119856968712216) (lf 11208351879) (lf 11208351879)) (lf 123708011454621) (lf 43435608825863) (lf 136905372803303)) (node (node (lf 96216999387271) (lf 1884195) (lf 96216999387271) (lf 96216999387271)) (lf 32438747488267) (lf 13758980237) (lf 679987)) (node (node (lf 87421443301523) (lf 1753155) (lf 87421443301523) (lf 87421443301523)) (lf 132503030800529) (lf 119861130453138) (lf 3522845)) (node (lf 51129237069837) (lf 35738222026805) (lf 1810525) (lf 3408225))) (node (node (node (lf 756688309946753158) (lf 113260167282716) (lf 756688309946753158) (lf 756688309946753158)) (lf 368681) (lf 7047028807) (lf 1630361895557480490)) (node (node (lf 79724190736521) (lf 123156980039726) (lf 79724190736521) (lf 79724190736521)) (lf 7315234859) (lf 936862535504150670) (lf 136905574121688)) (node (node (lf 7896026202252887867526) (lf 16644685902) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1482805) (lf 9003002018649834406036) (lf 3326247)) (node (lf 8117414157133615890572) (lf 139100906021045) (lf 123709890977949) (lf 3285391))) (node (node (node (lf 11476787339) (lf 105563719991326) (lf 11476787339) (lf 11476787339)) (lf 127005875314855) (lf 14564270217) (lf 139104396091627)) (node (node (lf 7674638256168252850312) (lf 1876150) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 26941189349391) (lf 132505178595533) (lf 139104597278908)) (node (node (lf 7969714099905612644488) (lf 131956025983066) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107859607) (lf 119311441764505) (lf 3375425)) (node (lf 18144022470681) (lf 1581215) (lf 1843297) (lf 3506557)))) (node (node (node (node (lf 2617319431) (lf 138548129792016) (lf 2617319431) (lf 2617319431)) (lf 88521357631641) (lf 614467) (lf 2007269)) (node (node (lf 43432789811215) (lf 12886237248) (lf 43432789811215) (lf 43432789811215)) (lf 15637749927) (lf 981897982156300426) (lf 132506789224625)) (node (node (lf 86321931657363) (lf 113262583201856) (lf 86321931657363) (lf 86321931657363)) (lf 62126769446929) (lf 8855446076609772716176) (lf 3326221)) (node (node (lf 120407060603019) (lf 16108011632) (lf 120407060603019) (lf 120407060603019)) (lf 136901614182553) (lf 1558296054712647754) (lf 3408207))) (node (node (node (lf 13356032135) (lf 15436283928) (lf 13356032135) (lf 13356032135)) (lf 123708011454609) (lf 127008023060679) (lf 136904835915945)) (node (node (lf 113811198713999) (lf 16107462768) (lf 113811198713999) (lf 113811198713999)) (lf 90068884478223274941366282) (lf 15906611405) (lf 8389566517)) (node (node (lf 100615985504407) (lf 15704342595) (lf 100615985504407) (lf 100615985504407)) (lf 8855234388183685070992) (lf 5973385237) (lf 3473695)) (node (lf 86322065875085) (lf 33539064504349) (lf 53332555816989) (lf 3514795))) (node (node (node (lf 1006739467) (lf 10469810204) (lf 1006739467) (lf 1006739467)) (lf 1417379) (lf 7047159881) (lf 129758144315562)) (node (node (lf 97316511015049) (lf 128654538260526) (lf 97316511015049) (lf 97316511015049)) (lf 7315365933) (lf 1712209) (lf 136904768684216)) (node (node (lf 31337759301641) (lf 1753189) (lf 31337759301641) (lf 31337759301641)) (lf 7852204085) (lf 118211661586583) (lf 3408175)) (node (lf 1288047087694594062) (lf 106115557138589) (lf 121510733389981) (lf 3482023))) (node (node (node (lf 13624500363) (lf 119857371365406) (lf 13624500363) (lf 13624500363)) (lf 127005875298439) (lf 50033081294923) (lf 139104127639725)) (node (node (lf 1812127763) (lf 2031798) (lf 1812127763) (lf 1812127763)) (lf 1360112928808026126) (lf 114912858284177) (lf 3162371)) (node (node (lf 1269787) (lf 15369764960) (lf 1269787) (lf 1269787)) (lf 35737953542169) (lf 136903762043081) (lf 3522881)) (node (lf 18144022437905) (lf 1499311) (lf 1585320401054597152) (lf 85771570872336))))) (node (node (node (node (node (lf 548871) (lf 102264245534736) (lf 548871) (lf 548871)) (lf 53330676293663) (lf 1441187618913452080) (lf 123709823844512)) (node (node (lf 95117487743115) (lf 128653464518686) (lf 95117487743115) (lf 95117487743115)) (lf 3825541159) (lf 99740291179273090748661770) (lf 139104127393965)) (node (node (lf 10403094675) (lf 14362820666) (lf 10403094675) (lf 10403094675)) (lf 792729753094504590) (lf 123709085556881) (lf 3293443)) (node (node (lf 32437673615379) (lf 138553498501216) (lf 32437673615379) (lf 32437673615379)) (lf 106115288719513) (lf 136903762026649) (lf 3293509))) (node (node (node (lf 2617434119) (lf 95667712540696) (lf 2617434119) (lf 2617434119)) (lf 123705863954577) (lf 1745097) (lf 127558852821158)) (node (node (lf 43432789794823) (lf 1753251) (lf 43432789794823) (lf 43432789794823)) (lf 15637881001) (lf 7315529805) (lf 1085497268139327664)) (node (node (lf 117108525703317) (lf 15369502784) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607919) (lf 118211795902611) (lf 3522833)) (node (node (lf 120409073868947) (lf 138554169589866) (lf 120409073868947) (lf 120409073868947)) (lf 1414163272303001642) (lf 121510733439131) (lf 3359067))) (node (node (node (lf 40133852274697) (lf 10469269532) (lf 40133852274697) (lf 40133852274697)) (lf 352291) (lf 127008023044231) (lf 9150666052578913616040)) (node (node (lf 113811198828687) (lf 12215238702) (lf 113811198828687) (lf 113811198828687)) (lf 129204227498123) (lf 1504246261309063238) (lf 1135043461982748852)) (node (node (lf 118208171532435) (lf 119860592590926) (lf 118208171532435) (lf 118208171532435)) (lf 3959857203) (lf 14295916693) (lf 3227941)) (node (lf 121508719730837) (lf 35738221912093) (lf 68725987057741) (lf 3342697))) (node (node (node (lf 2885902347) (lf 16644276252) (lf 2885902347) (lf 2885902347)) (lf 1876141) (lf 14564270279) (lf 62129722712141)) (node (node (lf 114910844559501) (lf 12886392896) (lf 114910844559501) (lf 114910844559501)) (lf 12685025453) (lf 53331750412305) (lf 1711436585126035516)) (node (node (lf 84122774184073) (lf 2031830) (lf 84122774184073) (lf 84122774184073)) (lf 16443187381) (lf 118211594469526) (lf 3359035)) (node (lf 10805829783) (lf 139100905971869) (lf 123709890863261) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 14362476560) (lf 1335431) (lf 1335431)) (lf 35736342732817) (lf 12953559217) (lf 126459139874978)) (node (node (lf 112710479126669) (lf 11677319203) (lf 112710479126669) (lf 112710479126669)) (lf 7046832169) (lf 113813212455051) (lf 1974385)) (node (node (lf 14161207443) (lf 15369453626) (lf 14161207443) (lf 14161207443)) (lf 35737416622121) (lf 132505178546321) (lf 3514795)) (node (node (lf 50031738740763) (lf 16107044965) (lf 50031738740763) (lf 50031738740763)) (lf 136901614297241) (lf 136903761928345) (lf 3342663))) (node (node (node (lf 11208302727) (lf 10201096216) (lf 11208302727) (lf 11208302727)) (lf 123705863938201) (lf 1876181) (lf 1908841)) (node (node (lf 96216999387275) (lf 15033720928) (lf 96216999387275) (lf 96216999387275)) (lf 32438747504683) (lf 14027432139) (lf 7852417075)) (node (node (lf 17044108140563) (lf 16644571200) (lf 17044108140563) (lf 17044108140563)) (lf 132503030833297) (lf 981902380739747986) (lf 3522841)) (node (lf 8043618172539944263818) (lf 12685107355) (lf 120960977617050) (lf 3244381))) (node (node (node (lf 110511187370119) (lf 102265050841116) (lf 110511187370119) (lf 110511187370119)) (lf 1859747) (lf 1646665) (lf 1630362445917470794)) (node (node (lf 1187857) (lf 113261375242286) (lf 1187857) (lf 1187857)) (lf 1417261) (lf 114912858300615) (lf 136905641238713)) (node (node (lf 118209782145159) (lf 15436726350) (lf 118209782145159) (lf 118209782145159)) (lf 837769598330101922) (lf 16443482325) (lf 3162407)) (node (lf 8117414157133615939732) (lf 106115557187741) (lf 123709890978005) (lf 3244397))) (node (node (node (lf 11476770955) (lf 95668115193886) (lf 11476770955) (lf 11476770955)) (lf 1324080283297005574) (lf 15638077641) (lf 110016382146554406048989228)) (node (node (lf 7674566190327676371080) (lf 14631223386) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 15906349229) (lf 62128917192777) (lf 139104664395965)) (node (node (lf 119309428007061) (lf 15369715802) (lf 119309428007061) (lf 119309428007061)) (lf 9002857885867424759956) (lf 1549287205720621080) (lf 3277117)) (node (lf 10671546511) (lf 1581243) (lf 9298167940976811344076) (lf 3391869)))) (node (node (node (node (lf 89070240874630) (lf 128652524994576) (lf 89070240874630) (lf 89070240874630)) (lf 53328528744465) (lf 106115557171361) (lf 1876195)) (node (node (lf 1171471) (lf 12482723875) (lf 1171471) (lf 1171471)) (lf 11879653543) (lf 120410416439435) (lf 1657386792259289136)) (node (node (lf 7748434236364146507923) (lf 16644522042) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62125695688721) (lf 8855378520966094717072) (lf 3211529)) (node (node (lf 102814874558611) (lf 16912449637) (lf 102814874558611) (lf 102814874558611)) (lf 106115288604825) (lf 1794139) (lf 3293515))) (node (node (node (lf 13355835527) (lf 123155503644696) (lf 13355835527) (lf 13355835527)) (lf 106113677861009) (lf 1468213065706651654) (lf 132506789404873)) (node (node (lf 113809185431687) (lf 1884323) (lf 113809185431687) (lf 113809185431687)) (lf 58827831894059) (lf 14832771277) (lf 6644457523)) (node (node (lf 100615582834835) (lf 14630469699) (lf 100615582834835) (lf 100615582834835)) (lf 132504104607889) (lf 1744981) (lf 3359007)) (node (lf 85837127663781805736280084) (lf 35738222026797) (lf 53332555817045) (lf 3440993))) (node (node (node (lf 900812294115631238) (lf 14362574876) (lf 900812294115631238) (lf 900812294115631238)) (lf 434217) (lf 4899528713) (lf 130307900334283)) (node (node (lf 97316511015053) (lf 11677769774) (lf 97316511015053) (lf 97316511015053)) (lf 4094042157) (lf 114363102478478) (lf 136905574121656)) (node (node (lf 7896026205551422750854) (lf 138552290541646) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3825639475) (lf 119311441748167) (lf 3244331)) (node (lf 1302559) (lf 103916399599773) (lf 139103053766869) (lf 3375473))) (node (node (node (lf 13624270987) (lf 10603749406) (lf 13624270987) (lf 13624270987)) (lf 127004935774343) (lf 15638012041) (lf 132507057873101)) (node (node (lf 7674638256168252833928) (lf 1884342) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1360113478899417126) (lf 114912858316945) (lf 139104060407996)) (node (node (lf 7969822190145161576596) (lf 16644784218) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12282290327) (lf 123709622509769) (lf 3408193)) (node (lf 18144022470673) (lf 1532087) (lf 1585320401323098192) (lf 3539325)))) (node (node (node (node (lf 4764803079) (lf 85772107743256) (lf 4764803079) (lf 4764803079)) (lf 88521357631633) (lf 680003) (lf 128108608643271)) (node (node (lf 43433863553039) (lf 1335363) (lf 43433863553039) (lf 43433863553039)) (lf 12416589993) (lf 1053955576194228362) (lf 132506990739664)) (node (node (lf 117108257235091) (lf 14362869824) (lf 117108257235091) (lf 117108257235091)) (lf 97318524526737) (lf 1728595) (lf 3244303)) (node (node (lf 120409073885339) (lf 2031846) (lf 120409073885339) (lf 120409073885339)) (lf 7084382990303170461848) (lf 1558296054712647706) (lf 3457359))) (node (node (node (lf 1122313) (lf 131951596797976) (lf 1122313) (lf 1122313)) (lf 7084274890716363292816) (lf 118210990497927) (lf 136905372803273)) (node (node (lf 113810124955787) (lf 2031651) (lf 113810124955787) (lf 113810124955787)) (lf 96218878664843) (lf 14832738445) (lf 139104933028053)) (node (node (lf 118208171548823) (lf 16107044931) (lf 118208171548823) (lf 118208171548823)) (lf 8855301943827497320592) (lf 7852433429) (lf 3490079)) (node (lf 103914386186389) (lf 68723570860085) (lf 51133398229021) (lf 3539297))) (node (node (node (lf 1812045835) (lf 15369207836) (lf 1812045835) (lf 1812045835)) (lf 1417385) (lf 5973286921) (lf 1062978719843958954)) (node (node (lf 114908697059465) (lf 131953073193006) (lf 114908697059465) (lf 114908697059465)) (lf 7315234829) (lf 53331750412365) (lf 2072701)) (node (node (lf 48929945346057) (lf 1876182) (lf 48929945346057) (lf 48929945346057)) (lf 12685058227) (lf 118761685926086) (lf 3457327)) (node (lf 1288047087694561294) (lf 139101174472885) (lf 139103053766813) (lf 3506545))) (node (node (node (lf 7453250302387237781643) (lf 123155906297886) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 6715398561535624495238) (lf 58829979639883) (lf 130307900154029)) (node (node (lf 3422740499) (lf 16912924796) (lf 3422740499) (lf 3422740499)) (lf 11879702699) (lf 132506252353743) (lf 3187075)) (node (node (lf 32437673631771) (lf 15436873824) (lf 32437673631771) (lf 32437673631771)) (lf 35737953443865) (lf 119311441666201) (lf 3547567)) (node (lf 35736342749209) (lf 1499295) (lf 123709890961569) (lf 86871082516496))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 105562780467216) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 18143888220177) (lf 1441187618913452064) (lf 123709823778976)) (node (node (lf 112709673787531) (lf 131951999451166) (lf 112709673787531) (lf 112709673787531)) (lf 2751782921) (lf 99740291233316286277107722) (lf 8855504637150434525356)) (node (node (lf 12013707411) (lf 119859250413626) (lf 12013707411) (lf 12013707411)) (lf 1450033) (lf 132505178579089) (lf 3326211)) (node (node (lf 50029859659795) (lf 1884261) (lf 50029859659795) (lf 50029859659795)) (lf 136902151184567) (lf 136904298930377) (lf 3342661))) (node (node (node (lf 4764917767) (lf 12215058456) (lf 4764917767) (lf 4764917767)) (lf 123708011454623) (lf 1876169) (lf 1044962122311188646)) (node (node (lf 43433863667727) (lf 14630469667) (lf 43433863667727) (lf 43433863667727)) (lf 15637749897) (lf 5436448781) (lf 958563)) (node (node (lf 954862087250813074) (lf 15436611648) (lf 954862087250813074) (lf 954862087250813074)) (lf 132503030849681) (lf 120410819158163) (lf 3424531)) (node (node (lf 120409073868939) (lf 16644964464) (lf 120409073868939) (lf 120409073868939)) (lf 1414163272303001626) (lf 120410684874907) (lf 3391835))) (node (node (node (lf 9740205152083657170950) (lf 10940022812) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1368227) (lf 963883583378350214) (lf 1925227)) (node (node (lf 6420178585566483398790) (lf 102266258800686) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 129205167055019) (lf 1504246261309063182) (lf 1117027413064843444)) (node (node (lf 118209782145171) (lf 123159127523406) (lf 118209782145171) (lf 118209782145171)) (lf 3959840787) (lf 14832836821) (lf 3260709)) (node (lf 121508719730829) (lf 68723839311917) (lf 53332555702301) (lf 3359083))) (node (node (node (lf 5033385995) (lf 138548935098396) (lf 5033385995) (lf 5033385995)) (lf 1876149) (lf 15638012103) (lf 62129722712109)) (node (node (lf 114910844559497) (lf 1491011) (lf 114910844559497) (lf 114910844559497)) (lf 11879686285) (lf 62127843434513) (lf 14020088509751603462204)) (node (node (lf 101715094462613) (lf 16913186940) (lf 101715094462613) (lf 101715094462613)) (lf 12685058197) (lf 1777753) (lf 3391803)) (node (lf 10805829775) (lf 139100905906333) (lf 139103322218653) (lf 3187075)))) (node (node (node (node (lf 1204363) (lf 119856431841296) (lf 1204363) (lf 1204363)) (lf 53328528777233) (lf 12953526449) (lf 128658163130530)) (node (node (lf 112711552868493) (lf 11678277678) (lf 112711552868493) (lf 112711552868493)) (lf 3825541129) (lf 129207314784459) (lf 1657386792527921232)) (node (node (lf 12013756563) (lf 15436562490) (lf 12013756563) (lf 12013756563)) (lf 62125695688745) (lf 132506252353681) (lf 3547567)) (node (node (lf 87421711769747) (lf 16108003440) (lf 87421711769747) (lf 87421711769747)) (lf 106115288703129) (lf 9150593986187843240136) (lf 3424585))) (node (node (node (lf 13355786375) (lf 113259898847256) (lf 13355786375) (lf 13355786375)) (lf 106113677893777) (lf 125358554317000) (lf 62129453998121)) (node (node (lf 113809185431691) (lf 1335397) (lf 113809185431691) (lf 113809185431691)) (lf 58827026571307) (lf 14832738507) (lf 811091)) (node (node (lf 17044108140551) (lf 138551351017536) (lf 17044108140551) (lf 17044108140551)) (lf 106114751733905) (lf 117661972979858) (lf 3391773)) (node (lf 8043618172539877081226) (lf 846779546229620890) (lf 120960977551514) (lf 3318163))) (node (node (node (lf 92919001391241) (lf 105563585773596) (lf 92919001391241) (lf 92919001391241)) (lf 368675) (lf 5436416071) (lf 1630362445917470762)) (node (node (lf 82209907429036952849072140) (lf 14362722350) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3288703019) (lf 114912858300559) (lf 136905641107641)) (node (node (lf 6715326495144419672198) (lf 128656685744206) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 819754100241744018) (lf 14832803989) (lf 3211559)) (node (lf 8117414157133615939724) (lf 139101174472891) (lf 123709890977997) (lf 3309933))) (node (node (node (lf 13624254603) (lf 12215107614) (lf 13624254603) (lf 13624254603)) (lf 127005338443943) (lf 14027399305) (lf 110016824868412175078228012)) (node (node (lf 7674638247921714299016) (lf 15033876576) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8707709976289488486540) (lf 62128917192721) (lf 139104597410012)) (node (node (lf 101715631349897) (lf 15436824666) (lf 101715631349897) (lf 101715631349897)) (lf 12416639143) (lf 123709622509781) (lf 3326269)) (node (lf 720663361889681550) (lf 1581239) (lf 8265136760400524181660) (lf 3416479)))) (node (node (node (node (lf 1105927) (lf 131951059927056) (lf 1105927) (lf 1105927)) (lf 53330676293657) (lf 869298094524989600) (lf 1908965)) (node (node (lf 43431850270727) (lf 12483584058) (lf 43431850270727) (lf 43431850270727)) (lf 12416524455) (lf 129206509461643) (lf 132507057856721)) (node (node (lf 29138736029715) (lf 138550948364346) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446957) (lf 8855446076609906966672) (lf 3178765)) (node (node (lf 120407060603027) (lf 16913309820) (lf 120407060603027) (lf 120407060603027)) (lf 136902151184553) (lf 51133398212635) (lf 3342667))) (node (node (node (lf 11208417415) (lf 10201374744) (lf 11208417415) (lf 11208417415)) (lf 123705863905425) (lf 118211393167559) (lf 132506789404841)) (node (node (lf 96217938927759) (lf 15704809578) (lf 96217938927759) (lf 96217938927759)) (lf 58827831861259) (lf 15906513101) (lf 1666395640378834994)) (node (node (lf 118207768879251) (lf 15033172035) (lf 118207768879251) (lf 118207768879251)) (lf 7084346957107568115856) (lf 6241853525) (lf 3408159)) (node (lf 85837127663781805736280076) (lf 35738222026781) (lf 53332555817037) (lf 3473761))) (node (node (node (lf 900812294652502150) (lf 119857237147676) (lf 900812294652502150) (lf 900812294652502150)) (lf 10773348927599370633250) (lf 5973352521) (lf 129758144512202)) (node (node (lf 114908697059469) (lf 15369355310) (lf 114908697059469) (lf 114908697059469)) (lf 3288702989) (lf 114363102445710) (lf 136905573990584)) (node (node (lf 1253401) (lf 14631485530) (lf 1253401) (lf 1253401)) (lf 4094107701) (lf 119311441748119) (lf 3309867)) (node (lf 18144022454287) (lf 139100906021037) (lf 121510733455517) (lf 3408241))) (node (node (node (lf 11476885643) (lf 113260301500446) (lf 11476885643) (lf 11476885643)) (lf 127005875364007) (lf 8560262142083443769480) (lf 132507057873069)) (node (node (lf 1204243) (lf 15704965226) (lf 1204243) (lf 1204243)) (lf 1360113478899417102) (lf 123709085573321) (lf 1139544861982818492)) (node (node (lf 7969822190145161576584) (lf 138553095848026) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 828762948696850582) (lf 136904298930391) (lf 3473729)) (node (lf 35736342749213) (lf 1532079) (lf 1585320401323098144) (lf 3383707)))) (node (node (node (node (lf 1543626759) (lf 86871619387416) (lf 1543626759) (lf 1543626759)) (lf 123705863954589) (lf 811075) (lf 128108608643239)) (node (node (lf 25840603750411) (lf 13825064995) (lf 25840603750411) (lf 25840603750411)) (lf 11879653513) (lf 1053962173263995018) (lf 132506990739632)) (node (node (lf 99516339626131) (lf 119859653066816) (lf 99516339626131) (lf 99516339626131)) (lf 132503030849709) (lf 6107603027) (lf 3375377)) (node (node (lf 120407194820755) (lf 16913318012) (lf 120407194820755) (lf 120407194820755)) (lf 9150449853405433594024) (lf 1558296054712582170) (lf 3490127))) (node (node (node (lf 13745036271623) (lf 16644243480) (lf 13745036271623) (lf 13745036271623)) (lf 8265006124671624773784) (lf 127008023109831) (lf 136905372803241)) (node (node (lf 113811198697611) (lf 2031779) (lf 113811198697611) (lf 113811198697611)) (lf 129204361732267) (lf 15906480269) (lf 139104933028021)) (node (node (lf 100615582834823) (lf 2031683) (lf 100615582834823) (lf 100615582834823)) (lf 8855301943827497287824) (lf 14564368595) (lf 3522847)) (node (lf 103914386186381) (lf 68723570860061) (lf 68725718605853) (lf 3178857))) (node (node (node (lf 5033271307) (lf 15436316700) (lf 5033271307) (lf 5033271307)) (lf 1482921) (lf 7047028745) (lf 129207784521898)) (node (node (lf 97317584773263) (lf 16644423726) (lf 97317584773263) (lf 97317584773263)) (lf 11879686315) (lf 62127843434573) (lf 1711436585663037532)) (node (node (lf 48932092846103) (lf 1884374) (lf 48932092846103) (lf 48932092846103)) (lf 16443154611) (lf 972895731106496662) (lf 3506479)) (node (lf 1288046537603203086) (lf 106115557073053) (lf 139103322218709) (lf 3539313))) (node (node (node (lf 1155085) (lf 10604027934) (lf 1155085) (lf 1155085)) (lf 8486285992611741450374) (lf 50033081278475) (lf 139104396091597)) (node (node (lf 3422773267) (lf 105565599039546) (lf 3422773267) (lf 3422773267)) (lf 11879702695) (lf 123709085573265) (lf 3195139)) (node (node (lf 50029859676187) (lf 128657893703776) (lf 50029859676187) (lf 50029859676187)) (lf 1405154423310975000) (lf 136903762043033) (lf 3178821)) (node (lf 53328528793625) (lf 1433759) (lf 123709890896033) (lf 10939924496))))) (node (node (node (node (node (lf 1138823) (lf 9664225296) (lf 1138823) (lf 1138823)) (lf 35736342732825) (lf 1441187618913386528) (lf 123709555343520)) (node (node (lf 95118293049483) (lf 16644292638) (lf 95118293049483) (lf 95118293049483)) (lf 7046766631) (lf 120410416455883) (lf 9298226494919463764140)) (node (node (lf 14161191059) (lf 123157785346106) (lf 14161191059) (lf 14161191059)) (lf 35737416622125) (lf 132506252353737) (lf 3350935)) (node (node (lf 32437673615371) (lf 1884389) (lf 32437673615371) (lf 32437673615371)) (lf 101717107875993) (lf 123709622395033) (lf 3162439))) (node (node (node (lf 9597689991) (lf 102264782405656) (lf 9597689991) (lf 9597689991)) (lf 88521223381137) (lf 1745101) (lf 127558852591782)) (node (node (lf 81605370651179753903570950) (lf 14631067738) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 8560118009301034123400) (lf 7315628109) (lf 958547)) (node (node (lf 954862087519248530) (lf 128655746220096) (lf 954862087519248530) (lf 954862087519248530)) (lf 106114751766673) (lf 120410953375891) (lf 3277077)) (node (node (lf 6862900449933387776138) (lf 138554572243056) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1414163272302936090) (lf 120960977617098) (lf 3490139))) (node (node (node (lf 84122371432583) (lf 95667980976156) (lf 84122371432583) (lf 84122371432583)) (lf 1400995) (lf 1035941177416278150) (lf 59930565173323)) (node (node (lf 7600770206283894702214) (lf 105564793733166) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 129204361715851) (lf 1504246261309030414) (lf 1135041811574325428)) (node (node (lf 118208171532423) (lf 13825253454) (lf 118208171532423) (lf 118208171532423)) (lf 100617462112403) (lf 16443449557) (lf 3309861)) (node (lf 6936696433977169445004) (lf 68723839311901) (lf 68725987057693) (lf 3391851))) (node (node (node (lf 9597722763) (lf 10603487262) (lf 9597722763) (lf 9597722763)) (lf 1026919682631073954) (lf 13490512009) (lf 68727060930637)) (node (node (lf 114910844690577) (lf 13825917006) (lf 114910844690577) (lf 114910844690577)) (lf 15906250925) (lf 62128917192781) (lf 139104664527069)) (node (node (lf 101715631349911) (lf 123159932829786) (lf 101715631349911) (lf 101715631349911)) (lf 16443220149) (lf 53332287332377) (lf 3506491)) (node (lf 87421577519247) (lf 7084401006900703232156) (lf 139103053717661) (lf 3219847)))) (node (node (node (node (lf 1335435) (lf 123154966773776) (lf 1335435) (lf 1335435)) (lf 53330676293661) (lf 12953526433) (lf 860261)) (node (node (lf 112711552966797) (lf 1490979) (lf 112711552966797) (lf 112711552966797)) (lf 7046897705) (lf 120410282221707) (lf 1657386792527921200)) (node (node (lf 14161240211) (lf 128655343566906) (lf 14161240211) (lf 14161240211)) (lf 35737416622097) (lf 8855446076609906966728) (lf 3383707)) (node (node (lf 87421711769739) (lf 2031717) (lf 87421711769739) (lf 87421711769739)) (lf 136902151184565) (lf 8265118743802991411352) (lf 3162443))) (node (node (node (lf 10134610055) (lf 14362542104) (lf 10134610055) (lf 10134610055)) (lf 123705863938193) (lf 1630279) (lf 1621353596925313064)) (node (node (lf 87420906365063) (lf 1876131) (lf 87420906365063) (lf 87420906365063)) (lf 58827831877675) (lf 15906480331) (lf 811059)) (node (node (lf 1252013892092182534) (lf 13825065027) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 132504104607913) (lf 119860996235410) (lf 3490077)) (node (lf 1286173) (lf 1548349) (lf 120410617757850) (lf 3375457))) (node (node (node (lf 110511187435657) (lf 10469531676) (lf 110511187435657) (lf 110511187435657)) (lf 434211) (lf 5973286983) (lf 1630362445917274154)) (node (node (lf 82209907429036952849072136) (lf 119858445107246) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4094009387) (lf 114363102478534) (lf 136904835801273)) (node (node (lf 7895918115861830975622) (lf 131955220676686) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 837768498751226002) (lf 16443416725) (lf 3309863)) (node (lf 8117414155484147122316) (lf 103916399665309) (lf 139103322218715) (lf 3342701))) (node (node (node (lf 10403045515) (lf 102265185058846) (lf 10403045515) (lf 10403045515)) (lf 100616656707719) (lf 15638143177) (lf 110016824881924623227781164)) (node (node (lf 7674638256168252850316) (lf 1491045) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1433647) (lf 123709085573325) (lf 139104597409980)) (node (node (lf 6789122479188201341064) (lf 128657491050586) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416639127) (lf 136903762043093) (lf 3350935)) (node (lf 1318945) (lf 1581231) (lf 9298154428528259072156) (lf 3473789)))) (node (node (node (node (lf 1543577607) (lf 16644177936) (lf 1543577607) (lf 1543577607)) (lf 53330676293649) (lf 581699) (lf 1941733)) (node (node (lf 25840603766799) (lf 12885426211) (lf 25840603766799) (lf 25840603766799)) (lf 11342766217) (lf 129207314768011) (lf 132507057660081)) (node (node (lf 10182981059645553156114) (lf 12885450816) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 62126769446953) (lf 8855446076609906933904) (lf 3195149)) (node (node (lf 102814874558603) (lf 15705358442) (lf 102814874558603) (lf 102814874558603)) (lf 136902151184537) (lf 50033349713947) (lf 3359055))) (node (node (node (lf 13355901063) (lf 15369175064) (lf 13355901063) (lf 13355901063)) (lf 123708011454617) (lf 127007486189767) (lf 136904835915977)) (node (node (lf 113810124972175) (lf 16107044899) (lf 113810124972175) (lf 113810124972175)) (lf 90067113590792198824411146) (lf 14027432077) (lf 2007157)) (node (node (lf 87421443301511) (lf 1884227) (lf 87421443301511) (lf 87421443301511)) (lf 8855301943827497320616) (lf 7852466261) (lf 3440927)) (node (lf 103914654638235) (lf 68723839311931) (lf 68725987057755) (lf 3490145))) (node (node (node (lf 1138699) (lf 123155772080156) (lf 1138699) (lf 1138699)) (lf 1384611) (lf 7047094345) (lf 129758144512170)) (node (node (lf 88520417992841) (lf 15436464174) (lf 88520417992841) (lf 88520417992841)) (lf 7315267629) (lf 113813011087502) (lf 1121530463204868280)) (node (node (lf 31337759301653) (lf 15034138720) (lf 31337759301653) (lf 31337759301653)) (lf 3825639445) (lf 119311441649815) (lf 3359023)) (node (lf 1288047087694594070) (lf 139100906021021) (lf 139103053766861) (lf 3457393))) (node (node (node (lf 13624369291) (lf 14362591262) (lf 13624369291) (lf 13624369291)) (lf 127005338427527) (lf 1663051) (lf 139104127639757)) (node (node (lf 1543675923) (lf 16107618416) (lf 1543675923) (lf 1543675923)) (lf 1360113478899384334) (lf 132505178595529) (lf 1139544861982818492)) (node (node (lf 7969822190145161560200) (lf 15033213024) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1515577) (lf 123709622509721) (lf 3506497)) (node (lf 53328528793629) (lf 1532063) (lf 1585320401323032608) (lf 83572547584016)))) (node (node (node (node (lf 2617368583) (lf 10200834072) (lf 2617368583) (lf 2617368583)) (lf 88521357598865) (lf 11953940565911115726914) (lf 128108608413863)) (node (node (lf 43432789794827) (lf 13825761358) (lf 43432789794827) (lf 43432789794827)) (lf 15637815465) (lf 1679437) (lf 132506990543024)) (node (node (lf 117108525670547) (lf 123158187999296) (lf 117108525670547) (lf 117108525670547)) (lf 97318524493969) (lf 6107586579) (lf 3457297)) (node (node (lf 120407194820747) (lf 131957099724906) (lf 120407194820747) (lf 120407194820747)) (lf 1531963) (lf 1558295504352788506) (lf 3539279))) (node (node (node (lf 40133852209159) (lf 138548666662936) (lf 40133852209159) (lf 40133852209159)) (lf 8265006124671624741008) (lf 118211393151111) (lf 136904835670185)) (node (node (lf 113810124955783) (lf 16912449571) (lf 113810124955783) (lf 113810124955783)) (lf 102815948431499) (lf 8707854109071898132620) (lf 136905641074869)) (node (node (lf 118207768879239) (lf 16912449603) (lf 118207768879239) (lf 118207768879239)) (lf 8855301943827363070096) (lf 14832804051) (lf 3178789)) (node (lf 103914386137229) (lf 35738221977629) (lf 68725987057749) (lf 3211625))) (node (node (node (lf 1812062219) (lf 128653330300956) (lf 1812062219) (lf 1812062219)) (lf 1876137) (lf 99135754527527676485877768) (lf 1941613)) (node (node (lf 114910844559503) (lf 138550143057966) (lf 114910844559503) (lf 114910844559503)) (lf 12684992683) (lf 53331750412361) (lf 1711436585663037500)) (node (node (lf 84628054144109948558278664) (lf 15705227370) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12685090997) (lf 118761685926038) (lf 3522863)) (node (lf 88521357615255) (lf 139101174472877) (lf 123709890928797) (lf 3539315))) (node (node (node (lf 9887797121271134789642) (lf 15369224222) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 8486322024707295297670) (lf 58829174300683) (lf 139104396091565)) (node (node (lf 82814444134824463330082835) (lf 12482797626) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 97318524477583) (lf 132505178595473) (lf 3227907)) (node (node (lf 32437539397643) (lf 131956428636256) (lf 32437539397643) (lf 32437539397643)) (lf 101717107974297) (lf 136904298930389) (lf 3195205)) (node (lf 35736342749201) (lf 864793395251757214) (lf 123709823844560) (lf 95667175669776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26ae407831311a1 0x231a4d6c6110cd9 0x20124d7c3130632 0x26c64d787ff0622) (w 0x10b24d9c4e10985 0x118426949b588d2 0x25c17a49b789ae 0x26ee3fa87329373)) (q (w 0x1fd43b849bd8ee2 0x27064de8406937f 0x3124e1c18b03ad 0x13cc26949c580e2) (w 0x1de63868778938f 0x1c2c3bb49c98812 0x241a4e5c73b0812 0x15ec21649cd8316))) (q (q (w 0x27463fa8756939f 0x24324e9c2030bf1 0x1eba4eac96d0316 0x27660ed89d79376) (w 0x20423b1c7f50ec5 0x1fea4edc99909da 0x1d5a4eec88509da 0x12442d34757937e)) (q (w 0x277e14c8642937f 0x26d24f0c02f09a9 0x279626a89e38956 0x10b24f3c7f50fa5) (w 0x10b24f4c4f309f2 0x1c3439e49eb8916 0x1f2a4f6c1d90e7b 0x107c33687810fc2)))) (q (q (q (w 0x1c863dc87208cdb 0x27443e949ef8fb6 0x27ce188840893e3 0x27d63ad87d90e71) (w 0x15824fbc3b510c1 0x62c0ec49f9827e 0x27964f284d693f7 0x27f64cc827111ed)) (q (w 0x203a4ffc2b305e9 0x100a500c20303fe 0xac02a4a03876e 0x118423485608057) (w 0x281e4fa81d8940b 0x24b2504c7630ee1 0x282e48e891f0b9e 0x278a506c6710d35))) (q (q (w 0x180c3028a0f8a7a 0x188a508c5ad0b56 0x15f436c4a1384ea 0x101c4de81da942b) (w 0x28662c48176942f 0x1ec250dc5870c0d 0x21aa50ec7eb0fda 0x4a50fc3f107de)) (q (w 0x1c3c3f44a219146 0x4ec2bd81709447 0x21c41f08888944b 0x28a63dc87b6944f) (w 0x28b62fb8a2b8eee 0x181a3cdc7d90f35 0x1ee43ce4a2f8a0e 0x1cca518c75d0f3b))))) (q (q (q (q (w 0x275c2fb4a239446 0x1fac3f687729467 0x6540cc8012946b 0x28e63fa87a2946f) (w 0x1c2c3b34a3b8f5e 0x28fe3f68764947b 0x28f43d34a418e6a 0x225451b89048f4f)) (q (w 0x229e4538012946f 0x28dc0cd8193032e 0x28f651c87e8946f 0x4a521ca2d080d) (w 0x22640094a459182 0x22ae45580129133 0x1e1244ac8950025 0x291e3a4841f0e0e))) (q (q (w 0x1774524c4f50859 0x292e30186070bc2 0x2922526c43d099d 0x17742164a498b9a) (w 0x121c2d64a4f8bc2 0x15c44e74a518bae 0x294e5158406939f 0xbdc3adc7090eb5)) (q (w 0x340d44a558eea 0x13bc21641a98356 0x10b445780128357 0x185c30c86ec915f) (w 0x1cce4f3873294af 0x1f7252cc4b50dd9 0x54a52dc6930e1a 0x22440094a5d8212)))) (q (q (q (w 0x297e386875e9123 0x1faa530c5d70859 0x1c2c39d47eb8fda 0x1cee2be86d48e17) (w 0x9543b087e70e81 0x256c451826694c7 0x29963be841e9147 0x299e30b86190ddd)) (q (w 0x23064ca88c104cd 0x29a62bb858912c5 0x1c1e12a87070e91 0xd5e20f83570f0a) (w 0x23823a4c10b0b55 0x149c2af4a6b87ee 0x29be33e869a94db 0x101a538c2c50cb1))) (q (q (w 0x1fd43cb4a7394aa 0x1e9253bc7af14eb 0x14042ff4a798fda 0x1aec31d8a4f085a) (w 0x269a53dc6d50db2 0x286253ec99d0c62 0x1e6c39c4a19872e 0x2572540c4c714ff)) (q (w 0x312541c9610c62 0x2a1626a84cf00e6 0x189a543c4930b4d 0xed44324a8984ea) (w 0xed442e4a8b876e 0xf1c46f4a8d921a 0x272c0ed4a8f908e 0x263c531837c9523)))))) (q (q (q (q (q (w 0x2236446801294c7 0x76a44fc89f0025 0x73a549c2f713ea 0x157a54ac5e907ca) (w 0x15c62b88a978a46 0x1a8213ec24504f9 0x217254cc2930532 0x2a6e486888102f6)) (q (w 0x2a7630a86190da5 0x2a7e234846f0d41 0x1832550c7090fad 0x259a551c0770cb2) (w 0x2a9642b89830b7a 0x2a9e16f82eb0cb1 0x2aa630b84b50d11 0x2aae21184270a31))) (q (q (w 0xe9a3e2c7f50f89 0x1022556c3bd0566 0x29542044aaf861e 0x2ac64f8868e94ab) (w 0x3a2559c4ab0939 0xe7255ac06b00e2 0xcd255bc25b04c2 0xa8c23a4ab98536)) (q (w 0x2af630b86869577 0x1cfc55fc7e50df1 0xbe2560c255000a 0x3640b74ac38566) (w 0xbd43ab8406958b 0x1bec37c8004958f 0x1bee3f587d48df3 0x1d62564c03709a9)))) (q (q (q (w 0x1d963b28acb8fda 0x2372504ca09074d 0x10b2566c9130566 0x1c343b44acf89ee) (w 0x92c309860a8e1b 0x1da63b187e88c17 0x2b4603a80770cb9 0x135a569c65f0dbd)) (q (w 0x1cc32e4ad58922 0x19c432b4ad780e2 0x1e5e4f3879695b3 0x1c263eb87090ee9) (w 0x29823ebc6710dd9 0x29862d389e78ba6 0x16aa558cab105e9 0xd9c3764adb8346))) (q (q (w 0xacc3274add8de6 0x2b863f687c695bf 0xebc571c65f0de5 0x2b9e319869a95cb) (w 0x1f1a4f8c9f105e9 0x152c37947c79596 0x1e3e3f2878e9597 0x2ba620f84810efa)) (q (w 0x17fa524c5cb1491 0x30c4464aeb89f6 0x12442d74aed817e 0x2bc635d86f095df) (w 0x2bce2338465054d 0x2bd646d830f1029 0x2bd257bc2ef0622 0x19843714af59362))))) (q (q (q (q (w 0x2bee31586d095f3 0x157c57ec463088d 0x19843484aff8ac6 0x2c0e21e84d69603) (w 0x10b2582c06f09a5 0x17342d34b078b9a 0x2c2e1de884c9613 0x2c3601a80390ac5)) (q (w 0x133a587c5450859 0x118c2af4b11886a 0x2c5625685aa9627 0x10b258bca0f0ac1) (w 0x15cc2164b198a8e 0xb8c1f34b1b8ada 0x2c7e21f8562963b 0x158425584610859))) (q (q (w 0x15142d54b218bfe 0x16142164b23885a 0x2c9e231842c964b 0x10b2594c2b311f9) (w 0xd8c3634b2b8a7e 0x2c1a596c6d10db2 0x96c19d4b2f8b96 0x121c268433b867a)) (q (w 0x18ac35b86d0867b 0x2cce31586d89663 0x14fc2974b3586ee 0x1b541518640966f) (w 0x13d40d54b398da2 0x2cee4f886908357 0x1d7a59ec4fb099d 0x2084009475f94b6)))) (q (q (q (w 0x1c3c3f486e29043 0x1455f877c8e1f 0x14fc301477d883e 0x95c0094a5b8abe) (w 0x2afe283842c84af 0x2cfe36886191659 0x2d0630384b30c05 0x9525a1c62b0da5)) (q (w 0xebc3794a47948e 0x2d1e2a386ec968b 0x214a5a4c53d0b4d 0x11125a5c9550302) (w 0x294c2fa4b4d88c6 0x2d4627685f8969f 0x16b23edc7b90fb5 0x27e25a9c5d7091a))) (q (q (w 0x124426749f9939e 0x2d5e2e786f096ab 0x2d6636882a30da9 0x2002589cb130ac5) (w 0x3b25adc8c3012e 0x291a5aec4b30976 0x275c2fa42db85b6 0x2c5658a85ae96bf)) (q (w 0x18125b0c7ed0e69 0x1df25b1c2390a06 0x189a5b2c47908fa 0xe9a5b3c46b08c2) (w 0x15d42af4b699482 0x2db617586ec96d7 0x16ac2d380770935 0x2dc61e3840496df))))))) (q (q (q (q (q (q (w 0x17fc301822f0a25 0x1a1a5b9c4270846 0x1c3c3d146878972 0x131453b85f28e1f) (w 0x19843254b7589c2 0xb4233805496ef 0x1a825bcc2a108cf 0x2d843d24b7b8c62)) (q (w 0x62c2ce89c316c3 0x161c2c0842c96fb 0x2c962bf8b2496ff 0x167255fc501157d) (w 0x1a1a5c0c47b02fa 0x1a1e350869b05ce 0x2a7c34e86810859 0x275e4eb85f89707))) (q (q (w 0x2642718b8583b2 0x2e260bd81d6970f 0x2e2e365836d0c45 0x2e3621685210931) (w 0x3cc077802700a9 0x2e4621e8562971f 0x2a125c9c5b70b39 0x2c125cac4d50062)) (q (w 0x28ec2fa4b0580ee 0x1e525ccc59b172f 0x1424187050ede 0x2e7633b86549737) (w 0x1f6c3db4b9f8912 0x17e453b84c28f6f 0x2e864eb81d68fb7 0x188a5d1c4e10d19)))) (q (q (q (w 0x9f25d2c2710c6a 0xf5c423427d8526 0x1e163c2841e974f 0x1b425d4ca350dc5) (w 0x1de45b846958d2a 0xdc2af4bab8f76 0x13642674bad8ab6 0x134c01984ce975f)) (q (w 0x2ece1de83a49763 0x2ed634687b70be5 0x13844d987970d19 0x2ee60f78604976f) (w 0x2eee5d684470ab5 0x2ef62678bb10891 0x1a425dfc3ed118d 0x15d459c4bc189c2))) (q (q (w 0x2f162ba85fe9787 0x17fa5e3c20310d5 0x1b625e4c4b9096a 0x2f2e31c8623052a) (w 0x2f3631c82710c45 0x1b723c0c781083d 0x11125e7c68d0df6 0x2f4631086230072)) (q (w 0x18a25e9c4410c51 0x1b424efc62113be 0x11dc32c4bd58c62 0x62c1d44bd78552) (w 0x287e50f88c697b3 0x231a5edc4891779 0x178c5eec225151e 0x2f725efc5ff0c0e))))) (q (q (q (q (w 0x2f7c2598603043a 0x2c262468b0897bb 0x16725efc2990c81 0x1e0c20f4be18316) (w 0x2f8e24685a68f07 0x17da5f2c2251681 0x2645f3c4c514ee 0x5f45d388c497d3)) (q (w 0xccc3ff4ba78316 0x2fae1018201118e 0x287a5f6c1a50b5d 0x17d250fc1fd042a) (w 0x1e424c4bab9756 0x237a5f7c6570caa 0x2fc62d885b70dda 0x156a5f9c4770ca9))) (q (q (w 0x1da43704bf5887a 0x2fde318869a8ed3 0x2fe646382390ffd 0x1b840ec8a8f0132) (w 0x1fd43f687e90e6a 0x5f42cd87a30f4a 0x1e8e0f788df108e 0x7623d2c09903b1)) (q (w 0x1ffa3fac0991502 0xa5c0154a818132 0xa5e124834e8057 0x9fa13dc24504f5) (w 0x1864362427f848a 0x1b1630c86c6869f 0xd32306c24b0c19 0x91c164434d8492)))) (q (q (q (w 0x1b0e30c86c28593 0x1a121a5c2490695 0x185432046858c2e 0x190e30a86428c83) (w 0x2bd2344c6170d11 0x2ec57646c78802 0xae612182b895db 0x1212219c4170865)) (q (w 0x106424144858832 0x120620c84808907 0x19ba317c60f0c5d 0x1844335466f8c22) (w 0xade12182b68cd7 0x15c2135c24104d5 0x23c54a4571826a 0x286611b8a18952b))) (q (q (w 0x2dca531c8bb14c5 0x10645cd4af58bbe 0x2a8e1258aa296e7 0x29ea5b2c41916c9) (w 0x1c0c0024a7b953a 0x1c1638280048e07 0x1237ec6fd0009 0x1c0400246ff8dfe)) (q (w 0x3fe39280fe800b 0x952380c73f04a9 0x1d0c12a47258e82 0x1d063a282548e7f) (w 0x107a12ac74704a9 0x1e3422f441f8efe 0x1cb63f6872c88bf 0x117a07fc7e301fd)))))) (q (q (q (q (q (w 0x1f6438f445f8fc6 0x1cbe3dc872e8e3f 0x1caa391c77b0e45 0x1dec398472b8ef6) (w 0x1d0e3f287868e63 0x1c5a3a2c7e50e95 0x1f9c37e47178fce 0x1c963f387248dfb)) (q (w 0x1bfa20fc7e7083d 0x1f8439f46ff8fc2 0x1d1e3f087808e7f 0x1d02002c7d10009) (w 0x1eb43c947418fa2 0x1c0e3d687028e97 0x1c623bdc7ad0f05 0x1dbc3a847198ede))) (q (q (w 0x1db63b7876c8ea3 0x4a382c76f0e09 0x92c0094245848a 0x91e12380128497) (w 0x4a124c2490025 0x226c009425984b2 0x1dfe45680128edf 0x4a3c0c8690025)) (q (w 0x22e400947839166 0x1e3642280128f0f 0x4a3c9c8bd0025 0x1ff400947ad916a) (w 0x2e00582668027 0x99a007c00f04cd 0x184c30640118022 0x183603a8aa284cf)))) (q (q (q (w 0x2eca3dcc201170d 0x2c12447d18302 0xed42024249801e 0x1f8638486908fb3) (w 0x7623f1c3fb10d5 0x1f9e26487e594fe 0x1ffc423809902fa 0x1fb60f782390462)) (q (w 0x12723fec1d910d5 0x1354267884580e6 0x1a841738abc90d3 0xbac342489b8d36) (w 0x1a42459c6f1115b 0x22d626c84fd1362 0x22e61db8709080d 0x13f446389b1116a))) (q (q (w 0x143454084c4916b 0x16f45c048bd89b2 0x2a8e55086909503 0x1ffc4d887ef09ca) (w 0x2f945ee82230dc6 0x2fe23f7cb410db6 0x7643718099078e 0x1ea451c873d0fd2)) (q (w 0x1fbc435817d1702 0x16c45a081ef0cc2 0x2e023f7c5e3108e 0x211c54785bd0e1e) (w 0x2ea4203470f8db6 0x140c1178604970f 0x1f842034b9b8bc6 0x21ac38788c68fc3))))) (q (q (q (q (w 0x11ec52688ca8e1f 0x5e40e64bb388ee 0x44005888c97bb 0x1f942624bf9801e) (w 0x2fee04c84e50fcb 0x2e1a5fec6310d0d 0x1a6c350865f060a 0x52c4464b878c62)) (q (w 0x110c2b14bff828a 0x2d9628f8b649803 0x166a601c42f0985 0xdbc4614a3d947a) (w 0x151436a88cd0abe 0x2354216854b0a7e 0x28f43704c0591ba 0x21aa51ec3bd0302))) (q (q (w 0x112426a4c078292 0x1274604c073000e 0x1aac2cd4c0b977a 0x130a606c6e10fa2) (w 0x1c3a3cbc68d0f2e 0x2312387c2230472 0xfec4614c0f87e6 0x21aa609c86b1823)) (q (w 0xb843444c1583ae 0x306632a865d182f 0x156c5fa84cb0c16 0x306e60286028997) (w 0x1a3260ec1290ac1 0x303a60fc6ed0cbe 0x19c45f74c21876e 0x19ac3bd87cc9847)))) (q (q (q (w 0x2232612c2d90f9b 0x4244464c2780e6 0x1dc614c55f175a 0x30ae29085a70b56) (w 0x16945828bb11119 0x23141f988c28b4b 0x30be53f87a4985b 0x22f628687ff117a)) (q (w 0x223251ec5bd1479 0x1b7a618c19f033a 0x19843464c338fd6 0x23742bf8c1a986b) (w 0x1f4260dc8d5085a 0x16f435886a70ed2 0x1ea438687d0986f 0x30dc3d1859b0d52))) (q (q (w 0x5f446183f3118a 0x21ac46383c70b7a 0x2bd41118239108e 0x17fc4658c1b0a26) (w 0x2354216857f180a 0x157a3d1c6db11ba 0x18c42a086d906de 0x230c46688d717aa)) (q (w 0x10b446e857f0f46 0x2fe23d1c8cf11aa 0x1bb4378867906be 0x235435d8b590daa) (w 0x30e43d188de9873 0x10b446e857f180a 0x198438747a391aa 0x232c46d851315ea)))))))) (q (q (q (q (q (q (q (w 0x10b42bf8c050bfe 0x30b2387c8dd11aa 0x304443588bd0316 0x11ec60d81ef0e1e) (w 0x15fc60285ff1196 0x1c3e46e88d5085a 0x1bb437886951159 0x17fc38788df0d76)) (q (w 0x10b446e857f180a 0x233c3d188d911aa 0x1e8e1f688c28e1f 0x1584456c36f0da9) (w 0x235c265843d0a82 0x2bac61c88c3119a 0x303a265c57f0bfe 0x19843d188c3116a))) (q (q (w 0x23642ff88db03de 0x1c3c5758c1b0996 0x10b446e857f180a 0x22cc37647a391aa) (w 0x1e8c46f88b38d76 0x30143878aeb0996 0x235421688dd0afe 0x1c3e0bc85ac8997)) (q (w 0x1aec37647a388ee 0x132c61588cc916b 0x2354216857f180a 0x11dc2d344cb91ba) (w 0x30162488c18917b 0x157a607c63117a1 0x1adc36a4c198a36 0xdc42af4c1b86ee)))) (q (q (q (w 0x16f40c08c0c985b 0x10243848692981b 0x5f42de859a9877 0x30fe1b386f2987b) (w 0x492620c367069d 0x310e0e881cd0206 0x31063768c410de5 0x1952622c1fd10d5)) (q (w 0xb443374c47895a 0x23545fc466f8c96 0x31261078b4e97f3 0x26cc625c0210865) (w 0x1df2626c4e1098a 0x1c143c54c4f8146 0x313428f805f0042 0x16642ce89b3098a))) (q (q (w 0x4ec2af4c4d89c2 0x179c2f4842c98a3 0x211c62ac6f318a7 0x2e9e46a817d174e) (w 0x2fe25a3c545168d 0x2d1c6204c578656 0x316e10a840498b3 0x1664217851b0ab5)) (q (w 0x42c2974c5d9366 0x10e462fc5610ab6 0x19ae3e5866a98c3 0x318e21c86330c41) (w 0x1882630c42318c1 0x118434d4c658872 0x11ac34e4c6788ca 0x312c2614c698d3e))))) (q (q (q (q (w 0xccc3504c4b898a 0x31b6138862698d7 0x189a637c1410ac1 0x10bc3104c718872) (w 0x31d61f18bf898e7 0x17263a387ab0b91 0x1eae339848d0ca9 0x16b429381991119)) (q (w 0x52c6004c778b4e 0x31ee293888c98f3 0x17d263ec7070f85 0x32063708c7f943a) (w 0x3192641c2df0591 0x19dc346842d0c56 0x16b2642c6550cbe 0x1341534c87892e))) (q (q (w 0x18a423286229913 0xeae1d586f29917 0x1a6a646c3b51891 0x110c2b04c8f89b2) (w 0x324e51981d69923 0x3256234846f1419 0x325e2d6810f0a59 0x109c2e6848d1612)) (q (w 0x326e55f86049933 0x180a64ec6670d19 0x132a64fcc9b0ada 0x32862ff85070a02) (w 0x328e211846118bd 0x16b260cc1291831 0x19f46204ca588ee 0x43c24d85ac994f)))) (q (q (q (w 0x32a65b7852d001a 0x28345f786330c15 0x30642cd4cab8ce2 0x4b404f8ac09833) (w 0xefc18b812b195b 0x10240eb81d905a6 0xefe3bc873d080a 0xe8a657c3770809)) (q (w 0x17542164cb18552 0x18dc5964cb38bb2 0x211c2ea8cb3196b 0x197425c8c16996f) (w 0x15e42164c178caa 0x32ee35b86d29973 0x1fac20286e106ee 0x17dc3dd87b10ef2))) (q (q (w 0xae265ecb8709b2 0x324265fc73f0ea6 0x18c465e4cc1828e 0x17dc50e86e2997b) (w 0x9ea661c5c7077a 0x331631186210072 0x236a663c5650bf1 0x13642708bfd97fa)) (q (w 0x32cc4234cc991aa 0x18bc15b844b1986 0x19343e1875308fe 0x1a94383873f16ee) (w 0x1b8c14582d30d72 0x198434686910dba 0x1f1444588d311aa 0x1fac3da8aa10f5e)))))) (q (q (q (q (q (w 0xa2e2d885f70f62 0xb4e21c85790ac1 0x149c2928b4d1659 0x18843118039111a) (w 0x1504596447f91aa 0x283c292c63117aa 0x125c23f86530d36 0x18c446a85ab0b5a)) (q (w 0x1b641b68cc488ff 0x10b23e1c6231796 0x154c2b785a7091a 0xe43e18b4d08c6) (w 0x144201cc6210c46 0x1a7434d829b18ae 0x1afc2d38653141f 0x1b642928423084e))) (q (q (w 0x18c401c8bd5165a 0xddc369452591aa 0x231c2a3840918af 0x1a6c182833313c6) (w 0xcce46a86530d3a 0x332e33985050d35 0x2fac2fc8a2b0665 0xcce2b286530d3a)) (q (w 0x43c29e8cb90a59 0x323c1994beb8b4e 0x1ffc6658beb0ca6 0xe40bc85650f72) (w 0x2354318847f0a4a 0xe646888dd0982 0x10b2199c63b0859 0xb2223fc5790ade)))) (q (q (q (w 0x195432e867b00ea 0x18343f58ad28a4b 0x1b5444687350d6e 0x4a41b7814b03ae) (w 0x5e4292861b0ac2 0x12342d385ad0a4e 0x30ac5968637085a 0xfcc46283b711aa)) (q (w 0x2fae1f688c711be 0xc541a980fb1959 0x75c0ec83a5062e 0x1c340bc8407080a) (w 0x1eec2d687790e7a 0x15f44e9848d1046 0xedc5f5856508fe 0x231c46284e10406))) (q (q (w 0xe41f683f311b6 0x235446688d71186 0x237444588c911a6 0x237c4678c1311a2) (w 0x323e31b86208073 0x3242632c63718c9 0x1d44464cad8296 0x169c2d6865d0a4e)) (q (w 0x2354632842d091a 0x10e4293855a9973 0x123424b842d111a 0x118c5e84ccd91aa) (w 0x160c2164ccf8c42 0x27c6274cd18b16 0x334e2a58b2c989f 0x26d266ac63117aa))))) (q (q (q (q (w 0x2cb24dac5450966 0x1a6a66bc4230c76 0x11fc4da8cd98ce6 0x233446b863119aa) (w 0x32da66dc8dd11aa 0x101265bc8d503ee 0x33761db86e11836 0xfb41f988c7118a)) (q (w 0x1de43f588c319bf 0x32dc2fb87bb0f62 0x236c27085b111be 0xe9a670c8dd19b6) (w 0x231c4628a8f02f6 0xaa442383ed07e6 0x123425c85d90cb2 0x2334461870d08fe))) (q (q (w 0x33842b285f30f76 0x13842d888dd11aa 0x235c4688cdb11b6 0xe64678c130072) (w 0x1b64171829b17f1 0x18c4379869d0d7a 0x169a66dc6710fae 0xd43134c97992e)) (q (w 0x10b464884430c6e 0x333646a848d199a 0x19e4670caa70de5 0x33961b7856099c7) (w 0x10b431b84390db2 0x149c0d3860d0cee 0x16b465c8c7707e6 0x230c6668cad0b4e)))) (q (q (q (w 0x74c46a8c39119a 0x18341644c3991ba 0xfcc67186590caa 0x11fc2468b530cee) (w 0x235461c88cd1186 0x233c60988d711ba 0xca44634c398072 0xc1414d840917f2)) (q (w 0x339265cc37718d2 0x1b6446688c30872 0x237446a89e70c6e 0x23742bc88cc999b) (w 0x339466688d699cb 0x235401c8c3913ce 0x14846164039919e 0x2f4436c8623198a))) (q (q (w 0x18c466b8bcb165a 0x123c63d855a985b 0x18dc5db842d085e 0x31dc59684770c56) (w 0x76a61cc8d51856 0x10120adc0cf02b6 0x30e44234c7b876e 0x230c65685f70b8e)) (q (w 0x237446f84e1119a 0x33361018bbe9873 0x1a343158c2b1659 0x333461c87b51542) (w 0x236c27088cd1186 0x237446a84c1185a 0x149c0ca85aa9873 0x339663b848f111a))))))) (q (q (q (q (q (q (w 0x30b446d86611871 0x237446f84c111aa 0x278c2e38b869873 0x169c4638847151e) (w 0x11fc46f83ed19ca 0x101a547c56f11aa 0x2a3c4614b87876e 0x154c221882303fa)) (q (w 0x18c466786210afa 0x99c61c88dd0982 0x22f43ed4a8f91b2 0x22f62b2842f0aa6) (w 0x2334346862b0c42 0x15942fc87b51542 0x15f44664ce789c2 0x33a646e81fd1046))) (q (q (w 0x2a3c46d866119ce 0x237c46c82671872 0x304c46888cf11ae 0x18c43e14a8f8072) (w 0xa541b8827a9873 0x339e2b08625006a 0x169c2d5848f1851 0x33ae1a28ac09853)) (q (w 0x7641d283530146 0x1de439e870d080a 0x1ad41a18cea86a7 0x26cc26386470146) (w 0x3a2323c66509c2 0x15840a0823d00aa 0x1e7c3ef8647085e 0x231418b817b06a6)))) (q (q (q (w 0xba41ea88c71362 0x1af41d78bf907be 0xc1437686f30d6e 0x1a34349865f0cca) (w 0x74c44588c911a6 0x211c46884e111ba 0xd061a083748c8f 0xed420283a506ee)) (q (w 0x158430f83ed118e 0x1cf43868b890252 0x6943ee88c50ef2 0x16b4037864702f2) (w 0x149c4468057091e 0x33944238c290a36 0x18ac31b8639085a 0x33346568c2b11aa))) (q (q (w 0x236c3e188dd11a2 0x233446b88c31872 0xe413388d91826 0x191e4678a8f11ba) (w 0x169c33e89e30d35 0x333c2a9847f0ade 0x17e235ac6310c42 0x1f7e270856519d2)) (q (w 0x307e31586c9183d 0x30a635e83810da5 0x101c18b82b506a5 0x231c462817b074e) (w 0x1bcc1d783df07aa 0x30a45fc82cb0d06 0x9e41388ce5108e 0x7f445e8c1f0c4a))))) (q (q (q (q (w 0x230c23f857d1046 0x1de43868aa1119a 0x13843ef87bb0f6a 0x234c46a86b511b6) (w 0x2374260888b1192 0x233c547864711ae 0x23641338c1311a2 0xa2c46d43538072)) (q (w 0x23546648c2d196e 0x236413388dd0982 0x2ff2323c8d711be 0x15f441181fd0516) (w 0x236446e8cc9119a 0x235c46a89b511be 0x339c36c428b8c8e 0x18dc35ac4390c8f))) (q (q (w 0x175c46688d708fe 0x99c1a9828b13ce 0x233c46e88d50072 0x2e7201ccc1311a2) (w 0xf44378428b891a 0x19dc1d543538d7a 0x11ac59643ab96a6 0x2fac46147df8846)) (q (w 0x23543ef84cb1932 0x304443585ff03de 0x237401c88cf0c06 0x1e9460948bd91ae) (w 0x5e434687dd0e7a 0x2cb43ff85ad0c56 0x132c21385030956 0x180c0f788d50fbe)))) (q (q (q (w 0x198446e85ff09b2 0x236c46f88bd11b2 0x22f601c88cf1942 0x2a3e46389b1170d) (w 0x17342658cb511ad 0xe446788bd0b96 0x196a45ec8d511ba 0xf9c64882df0c16)) (q (w 0x2f940d08c3103be 0x6860db848d1932 0x3214656860d1119 0x1ce455088d71186) (w 0x1af40d0886b0f4a 0x1bb437987ff02f2 0x19dc2818b53021e 0x109c64c848d1612))) (q (q (w 0x136430181ef11aa 0x328446d88dd0bfe 0xe446788bd0b9e 0x230c1b88b668343) (w 0x233450286d911ae 0x17fc0d084cb08d6 0x233c45e85cf11ba 0x18e45fc41a18072)) (q (w 0x8ec1c283df0db2 0x235c46185610282 0x78443587f5085e 0x325c35e8179036e) (w 0x1ffc37686f30b5a 0x109c28184b50956 0x17fc26c860303de 0x233c45e85cf11ba)))))) (q (q (q (q (q (w 0x339c46b41b78072 0x11ac2308ca90db2 0x99c0db84cb0846 0x22f42e785ff0342) (w 0x233c01c88dd0982 0x6de2ba88cc8343 0xe646e80390342 0x1ec43bc87eb19bd)) (q (w 0x236c27085f70f76 0x231446383b7197a 0x230c66683f307da 0x16dc46e8c1311ae) (w 0x686468803911be 0x1a320efcc1903ad 0x1ed455086dd1662 0x1b120f0c7b10fd6))) (q (q (w 0x28e40ef465b86ce 0x17dc3dd87af0e7a 0x22f61f286f283bf 0x28ac65c4b098cf2) (w 0x1ffc46382170bee 0x283c5fc850b0652 0x1af414d84d90966 0x1a7434d85b10db2)) (q (w 0x19c466d863117aa 0x283e46e88d10982 0x2cc63788b5918e9 0x18e436c83891185) (w 0x2c2459886bd17f2 0x2cc62d885b9108e 0x2314666818b03bd 0x77e1fd83f310d6)))) (q (q (q (w 0x18e45cec3890db1 0x17a41df884697cb 0x234c46a842d174e 0xebc379888b1192) (w 0x230a1dfc779080a 0x236c2708b3103be 0x234401c88cd141e 0x1b620efc1a111ba)) (q (w 0x19c431e869d0536 0x2cc60268174941f 0x132a0efc1df11ad 0x19525f5c423084e) (w 0x18c433984ad0c16 0x2ff623284cb1942 0x304625584ad1789 0x195245cc8b90d25))) (q (q (w 0x2f246088c138c36 0x164c62f84650996 0x2fac46a8b2d0072 0x30660ef88dd119a) (w 0x307e320825d0d89 0x11945fe8c191786 0x23544668b2d18be 0x2fac46e80390b26)) (q (w 0x304c46b4bc383be 0x119426586771822 0xe42c98c5f1786 0x237446681df17d6) (w 0x2c8433b8ce097fb 0xdbc2658a4f17f2 0x235c4618c6117ca 0x2ff436886d90d7a))))) (q (q (q (q (w 0x77c5f58bc3119a 0xe42c988dd11aa 0x1a943e28b7683bf 0x19843468bcf0fa6) (w 0x235c31888db09c2 0x236423d88dd0c56 0x2fe2352c0390b6e 0xada5e1c3e307ca)) (q (w 0x1a1215bc86b0316 0x109c44681cf010e 0x317c65685430a46 0x1ab42cf81790ab6) (w 0x1f4c51c87c50c96 0x197c5db868d085e 0x233446c847b0b26 0x236c27088c311ae))) (q (q (w 0x16e44238bc30de6 0x18e4318862b0b62 0x28e46264bfd91ae 0x2ed43e9844f14ea) (w 0x138423d8bb70d1a 0x3334603855e976f 0x1ed42cc85f70a36 0x301e3cc879b14f2)) (q (w 0x1e2420f853318bd 0x1ec42f9844f1896 0x26cc2178c5d14f2 0x2ff45db8663180e) (w 0x230c31888db09c2 0x234c31588cd11ae 0x11ec2c9888b1192 0x234401c81df11b2)))) (q (q (q (w 0x300a299c8dd0342 0x2ede34d862109b2 0x10b45fec6830de5 0x2f945e18bf918c2) (w 0x235c46186bb0d7a 0x16e442386d1119a 0xe42c988d50b62 0x14cc46e81a111a2)) (q (w 0x2edc26c8c069807 0x2f945fc86830d36 0x1b4435d842d0d7a 0x28e462e4c1191aa) (w 0x13842fb8c070f5e 0x231c10a8c1111b6 0x31841c583851046 0x164c36c88cd1186))) (q (q (w 0x77c46c847b04ce 0x23740d088d10072 0x68646b8c030a66 0x2f1421784d90f2d) (w 0x198446687ef18be 0x132c315863111b6 0x164c46a8cb5165a 0xe40ef88d908f6)) (q (w 0x237c0d08beb11ba 0x1fb4435453391ae 0x1f4c34989b1044a 0x140c21784c314ea) (w 0x2f143018c5f09b2 0x236c2658a4f119a 0x235431586310c6e 0x77c46c847b0b26))))))))) (q (q (q (q (q (q (q (q (w 0x14cc0d08beb0072 0x77c13387c311ba 0x2d920d0c8d711ba 0xd5408b41df8a3a) (w 0x5f40ea816102be 0x45e094814910d6 0x1b8400287270ac6 0x147428f842f08a6)) (q (w 0x8402f851b0d4e 0x2e4c2cc84c3189a 0x233444588c916ea 0x29d43dd872b1186) (w 0x1ec43f587af1472 0x57e2db84e10be6 0x58609481491829 0x5820eacc130ac5))) (q (q (w 0x165c0ea8149188a 0x1f8a0eac4770a36 0xfcc46285338316 0x28e40af81d50b36) (w 0x1eec3d7865f0e7a 0x236c27085f3176a 0x159431586a50c62 0x208c46180390b6e)) (q (w 0x68446e88cd0afa 0x2994229811682bf 0x1be42b186e10e4e 0x1a9c28e851f000a) (w 0x10bc010805f0a36 0x130c2628b930b32 0x1cac53a8a390fd6 0x17cc3dd87af0f62)))) (q (q (q (w 0x16dc44588c911a6 0x2d3a002c8c3119a 0x159435083051842 0x208c63588c7042a) (w 0x138c46d87ff0afa 0x1208bc4d909c2 0x18b422f40058aca 0x1d1c39f803f0862)) (q (w 0xeec15c87530dfe 0x1b7437083a90cd2 0x147428f86b10b2e 0x222c46488d30d4e) (w 0x2d3a01fc47d08f6 0x14cc2cd41d5876e 0x11fc24f88c3007e 0x23342be882311aa))) (q (q (w 0x1eec38687b311ba 0x1ec43f587af1472 0x159401c85b70be6 0x2e1c5df403f8342) (w 0xc1428287ff0426 0x236c339869d0d36 0x1de41f988c5007e 0x23642b285f30f76)) (q (w 0x230c08b800508f6 0x15f4411815f0b6e 0x2354466847f093e 0x1601c81a111ba) (w 0xcdc5a78b8f1361 0xebc553823d118e 0x12ec1f683fb143e 0x1bbc4da84ad0bd2))))) (q (q (q (q (w 0x235433b8bf10dda 0x236c41188d10aca 0x1d540a482b6807f 0x1ab438185630ca2) (w 0x8402f851b0a3e 0x130c2ce8599085e 0x1ebc53a8a390f8a 0x2dd45da85f30cca)) (q (w 0x230c466888b1192 0x2f0c378411789c2 0x45c2d885b9108e 0x18e446d803f11b2) (w 0xe431586c90c62 0x234400288df0aca 0x15e446a847f1186 0x68446e88cd0afa))) (q (q (w 0x158c28d859e82bf 0x1ebc21781291472 0x13842fc87db1742 0x1ee43ff8ccb11b6) (w 0xfec50f886b174e 0x237c2b280390cee 0x235423f88c3000a 0x23342be88230af2)) (q (w 0x313215bc1a111ba 0x29d451c84c308a2 0x23242f981170f5e 0x63409241179116) (w 0x7f40e681d110d6 0x2f0c3ed808f03de 0x18845e6842f17f2 0x16e44238c291046)))) (q (q (q (w 0x235423f85650b62 0x2eda229c57d0ade 0x1ebc46d8a750cfa 0x159422985f3022e) (w 0x2354466847f1186 0x138453788da822f 0x2364133811709b2 0x237c01c815f056e)) (q (w 0x233423f88d1000a 0x45e46a88dd0342 0x1b243188639007d 0xde41d98700807f) (w 0xefc37c83a706f6 0x1eec095812d0e1a 0x236c27085f91742 0x1ee43ff803f1996))) (q (q (w 0x287c463886b174e 0xfcc46283ed07f6 0x159444588c911a6 0x208c2b785791186) (w 0x1964154847d0afa 0x684466847f0cee 0x236423b88d511ba 0x237c01c811708f6)) (q (w 0x1646b88d1000a 0x1201ccabf19b1 0x1646e81a1036e 0x2ed201fcbcb1989) (w 0xcac35141178cc2 0x6861db8cbc82bf 0x169a15bc7b70bed 0x10b21dfc4b9095e)))))) (q (q (q (q (q (w 0x138461a44538966 0x11f633f86ee88bf 0x2a8434983ed135d 0x13cc2f987ff0f6a) (w 0x122426788db09b2 0x230c23f843d0c62 0x159446a88cd11ae 0x14ce00288cb0c56)) (q (w 0x2dda2cbc3bd1819 0x2ecc46d85990d5a 0x235c51c87c50c62 0x237c50f85f50f5e) (w 0x236a316c8cf11b2 0x18b426c84f1022e 0x235423f857d1046 0x237c2b280051196))) (q (q (w 0x233429988d90c56 0x236c26c81168c5b 0x121c46b8631149a 0x1446588d508fe) (w 0x18b4466862b0aca 0x237c468853311b2 0x14ce52688d6822f 0x18b646a847f0912)) (q (w 0xfcc46283ed151d 0x1eec10987791186 0x13cc2f988db0ffe 0x208c31684d909e2) (w 0x159446a847f0afa 0x17ce46680051196 0x1882316c6730859 0x233446b86a3887a)))) (q (q (q (w 0x17cc13380051196 0x45e468811711be 0x17ce26784631779 0x1bb2352c53d137d) (w 0x235c52684ad095e 0x1c9c4da8a588e4f 0x11fc08b80051196 0x338a395c6c911aa)) (q (w 0x9c45268bf9136a 0x30a413386270912 0x235c46186a3087a 0x1cac3a9c8d508fe) (w 0x233408b80051196 0x24c57687fc822f 0x1e5e2438c968e57 0x133c26b80ad1555))) (q (q (w 0xdc43148267092a 0x15045ff86d517aa 0x2fd421e8c5f0ac2 0x1ece46688d71186) (w 0x15823f1c2e10591 0x2ce23f6c43f13c2 0x135a3f7c4230d76 0x150421647fd815a)) (q (w 0x29943c784828fff 0x232c2c987b28907 0x17da445c117000a 0x287c26c809313b2) (w 0x208c43584cf09ae 0x4a40a081490926 0x32b42938561111a 0x235c4618bf5087a))))) (q (q (q (q (w 0x208e00288cb119a 0x23162a58541137d 0xfe36c838b007d 0x1e5a459c8b30859) (w 0x22d42164797884e 0x208c46748b593ce 0x45e08b88d11116 0x29343f68c2709a9)) (q (w 0x4741b54823887a 0x1cae0bc872a86d7 0x16b2445c7b70d21 0x42c2b048d39966) (w 0x208e5fa843d1046 0x26be21686771881 0x2786211843518bd 0x1a9250fc07109a5))) (q (q (w 0x45c46e46a58a8a 0x16b4293872a822f 0x169252cc491137e 0x12444df85ad021e) (w 0x14840a28b908b4b 0xc4216888d04f6 0x135423784870926 0x10f446a8823149a)) (q (w 0x46c0894a6f8532 0xc5418b87068237 0xfec5e388c6951f 0x12b45874aed87da) (w 0x271e24489c696cb 0x29345bac4af0d35 0x133a5bbc4f10c62 0x13c45674ba78912)))) (q (q (q (w 0x13dc31d889a959f 0x2d7c4fd4bb3885a 0x2c4627b8b1096bf 0x10b25dac42117b5) (w 0x2ede3388c95168e 0x1a825dec9c90f75 0x211426a4bbf8536 0x226a422c43d149a)) (q (w 0x12b45954b7596ea 0x2f1e3db85f89657 0x29bc26c8bdb8d1a 0x10f435186290c56) (w 0x2fe631886a297e3 0x29625ffc8dd11ae 0x10fc3dd84d70e7a 0x124426c8c770bf2))) (q (q (w 0x171c42385b10b4a 0x234408b85b7119e 0x235a601c0051196 0x2364133866117e2) (w 0x233c00288cb1806 0x236c46881170b6e 0x182c2928c0491b3 0x10fc26b802f1922)) (q (w 0x12442d68c770336 0xd4672842c8a4b 0x208c2b0862908d6 0x235c21e86a31856) (w 0x23642b2852504ce 0x171c42385b111aa 0x45c46f85b7119e 0x233400288cb11a2))))))) (q (q (q (q (q (q (w 0x10b429088cc8a4b 0x16944df84f109ee 0x16dc46785b111aa 0x1446588d1022e) (w 0x232c5ff88cc9047 0x14944118267000a 0x9e45e9452591be 0x9e422086269047)) (q (w 0x1bdc25a872691b3 0x11fc36486391786 0x237446b87b30ea6 0x14f4297472791aa) (w 0x2fd23d9cb910ea7 0x236e21e85610216 0x237e08781091721 0x23325e1c3710da9))) (q (q (w 0x16c400288cb0e4e 0x233c2dc88470a4a 0x277a393c8d1022e 0x329a423c62108de) (w 0xe6436c48cf884e 0x331c6484bd38c72 0x22344dd802f0f5e 0x16b426b806f14b2)) (q (w 0x26fc24884d90a4e 0x45c2d888d10b4a 0x169600288cb087a 0x2c340bc816104f5) (w 0x135a0b0c5ab1722 0x10b42438a510e56 0x23540b085210a4e 0x1bc26b4161887a)))) (q (q (q (w 0xd42438a51111a 0x30ac46d8561085a 0x26ec3d785f90aca 0xa6426c846b02c2) (w 0x99c351862914de 0x234446a843d0b4a 0x149439381170b62 0x45e46680051196)) (q (w 0x2b020b0c437191d 0xa4c13d42b5856a 0x169625a842c8a4b 0x1a4a08bc11711ad) (w 0x13b45a887278f6e 0x45c57688c28e57 0x6340f6411791a2 0x234659288dc911b))) (q (q (w 0x45c0dbc1b711b9 0x6de0db85fe91af 0x232c08b8beb0356 0x181a46ec8d5000a) (w 0x232c5f581ab11a2 0x23742f188d5000a 0x278446648d1822e 0x29be297855c94b3)) (q (w 0x17ec0028a591195 0x178c2e884cb11a2 0x99a2fdc11711ba 0x14ca468c4cf0912) (w 0x17fc2fd85ef095a 0x23545f581ab11ae 0x14ce08b80051196 0x23322fdc7a7074d))))) (q (q (q (q (w 0x16842ad45338a66 0x6ac21a84cf0b43 0x235400288cb17d6 0x233408b85cd0996) (w 0x2fac0d588d70bfe 0x14cc00288cb11aa 0x293c4d744cb822e 0x118c64a88688a67)) (q (w 0x296452748dd8842 0x2fac0d588d70bfe 0x132c46a80051196 0x173c0db48d7822e) (w 0x2fac0d584cb11ae 0x14465811711aa 0x45e35e86d4800b 0x1b420dbc54b0859))) (q (q (w 0x293a265c6ed136a 0x235630386050b0a 0x1a6a46bc6c90dd9 0x1a6a4d7c42d0972) (w 0x2c9246bc67d11ae 0xe5436c4a5989de 0x2c362a386c495db 0x222e276888b16a1)) (q (w 0x9125f5c1810b35 0x15825f8c0350216 0x16dc0ea4bff887e 0x129429c835683ab) (w 0x6d40d9828905aa 0xd5e0c6889085ab 0x158229cc65911e9 0x171c5d54c038aee)))) (q (q (q (w 0xf1c2e38b4e9757 0x301e33088f4980b 0x28b62db8a2d170d 0xd5a606c3bd0dc5) (w 0x2ea45c34357831e 0x304e23d88ea9823 0x1c1260ac75705e9 0x1b8260cc183030e)) (q (w 0xd661e0840506b2 0xf061db8a09170d 0x30862f185df0859 0x16e46464c278bfe) (w 0xec41bc84049857 0x179e2f38af0985b 0x30c6183830b04a9 0x119c5bc82a50db1))) (q (q (w 0x44007889096f3 0xbfc2924c4591e2 0x16e45cc42ff8062 0x31160058c448a4b) (w 0x238a625c3fd10d9 0x2f426b4c4d87de 0x14ae29e852a98bb 0x238a63ac4b50cb1)) (q (w 0x85c63bc86d07e2 0x15145834c858402 0x16b408785a6960f 0x323e1f186f0991b) (w 0x2c9264ac3f110d9 0x1662650c57f0072 0x32d62fa8ca79476 0x311265bca770989)))))) (q (q (q (q (q (w 0x13f43024c4591e2 0x331e0c981ca9973 0x3ac077829d08cd 0xf741ec8c449993) (w 0x331e08e8cc69997 0x40e0e6810303a1 0x3cc1528473171d 0xb8c17386f2999b)) (q (w 0x2cc056889099b3 0x337e171869e99b7 0x138440080b711cd 0x2c144484ce189da) (w 0xe4c6224ce58212 0x5f40ec4ce7871a 0x33ae25c865899d3 0x134a676c20d1081))) (q (q (w 0x2cc26a4cef818a 0x279c2d54cf1887e 0x33d613482f699e7 0x135c4da806f0b51) (w 0x1b4267bc493099e 0x307c59c4cd399a6 0x2fc42b04c1f965a 0x1d7c17b4cf98ab6)) (q (w 0x2c0415989f08ebf 0x33ee255851093e3 0x1582504ca09080d 0x14fc2294cfd8ea6) (w 0x1352229c5af0b5a 0x2c5c26a4ab39566 0x2bfe2938afe962f 0x2c8a560c2cf1581)))) (q (q (q (w 0x126c2d44b23962a 0x18a414c827a99ff 0x82c2034d018c42 0x14f42b04d03876a) (w 0x203a682c43f163e 0xc44187897f09fe 0x157c5898b229a0f 0x342e22186289a13)) (q (w 0x1f8e32e87e30ca9 0x189a3e3c7c70c9d 0x10f43144d0d88de 0x134c23084529a1f) (w 0x10f46804d1189ae 0x33f667e85629a03 0x1bc437784b90bd9 0x3414004852e9a27))) (q (q (w 0xc4c4014d15963e 0x346632f86589a2f 0x261a68dca9d1321 0x347630986150d46) (w 0x2e4268fc49504cd 0x2c5e21e8b03162e 0x1582690c75705e5 0xe6a691c46f08ca)) (q (w 0x1b545ac835f0826 0x196e375865a8827 0x158c2af803315f9 0xc401986288dd7) (w 0x157c21c8b228063 0xc3c5c34afd8ac6 0x6442ed85ac9647 0x16b429f852c9a4b))))) (q (q (q (q (w 0x34625f6cbed1a4f 0x54268cc6910552 0x23b2694c007001a 0x349c2d74d2b87f6) (w 0x226c23284d49a4f 0x18c43114d2d89ee 0x34c62ef81aa9a5f 0x181a699c6030c0e)) (q (w 0x178c3024d358356 0x34e621b8d0c9a6f 0x1122316ca9f0c59 0x2dfc303444988c6) (w 0x34f631d869a9a77 0x34fe32b84af0cb9 0x1fea558c3111561 0x20226a0c09b014a))) (q (q (w 0x35066a08875012e 0x2f6a6a1c4e50d25 0x32dc2fc4bdb89c2 0x8044024cb789c2) (w 0x21426a2c91f10e2 0x351e480887502f6 0x2444442817b10c1 0x352e2e385f49a93)) (q (w 0x13126a6c6750cad 0x2944384d4f89c2 0x168c59b4d519232 0x2c00787808b47) (w 0x354e43f801110fe 0x2c00780111131 0x12d455e4d559246 0x2f9a55ec69d0d42)))) (q (q (q (w 0x11126abc4e308f6 0x2b2c1a74d599916 0x12e0258170869f 0x2b2e15e86790cad) (w 0x1b0a6adc62b0c4d 0x13b44a7434f869e 0x16e443246c389c6 0x44414b4d5d8b6e)) (q (w 0x358613386229abf 0x130a6b1c6710d39 0x11ec2624d6588f6 0x181425b81d09acf) (w 0xcc67e4d698bc6 0x21542e3897499fb 0x2d042f74d5d9aba 0x12e434245ef8c06))) (q (q (w 0x2a966ae8aa49ad7 0x35763778d6b0de1 0x35ae28185090859 0x12cc52789e70bd9) (w 0x16b22f6c54b18a6 0x35be24b8d6d8332 0x6622d80190089 0x11628a84210a2d)) (q (w 0x1a7228ac4270a21 0x13842fb45178536 0xcac1988d529ae3 0x35d602781709ae7) (w 0x1a8433f82931aa5 0xa4c20a4d778d36 0xca46344d79852a 0x289c6bc8d530cfe)))))))) (q (q (q (q (q (q (q (w 0x83410b884110e2 0x1c02513c6db03de 0x6c21983550e86 0x131c2048407051a) (w 0x1c843ce8771019e 0x350417b875d13a2 0x35dc26c8acf10ea 0x21fc211844b0c66)) (q (w 0x1fec134887d10ce 0x19c461f87d68037 0x19fc57388808f3b 0x21ac00d8870987f) (w 0x289c182831d0652 0x1fec440862718d2 0x30fc23584610a16 0x6e33f82cb04c2))) (q (q (w 0x17b637785ed0de5 0x2204513c6310d39 0x17b46bcc2e3110e 0x35e26bdc67f10fe) (w 0x35046ab4d798cfe 0x2934105888310ea 0x1fec43588710cb2 0xc7419482dd10ee)) (q (w 0x2104256869f1ae6 0x2204216887b10f2 0x152c52789e718a6 0x35e437786f30b62) (w 0x19fc130887f1af6 0x6c55f887a90d7 0x21fc4358423187e 0x21ae03b81a68037)))) (q (q (q (w 0x30fe35e83d10ddd 0x21c410a8bbd0be9 0x33441bb838f103a 0x21fc36886d30aca) (w 0x145a6abc5b10d7a 0x18f45ac86d90dce 0x2efe31e8bbe8a2f 0x1a6a6bcc87f136a)) (q (w 0x26d46bc86d30dce 0x145e31e887f0a2e 0x21b2373cabf0bfd 0x35e631e86d90712) (w 0x21b26bdc6bb16b1 0x19c43774d7d8702 0x1af46be86d49aff 0x22026bccd791aa6))) (q (q (w 0xc146ab4d7d8c62 0x19f4592887b0d42 0x26d434d887f136a 0x145c6a94d5790fe) (w 0x145e6be8d791aae 0x99c6bb86231101 0x294c2fc4d57941a 0xebc55f887b042e)) (q (w 0x159443f85ed168e 0x1fec438846909b2 0xc146b9832f0d2e 0x315c2024a539aae) (w 0x8542fc87bb0ef2 0x21c41ca86d298af 0x1aec37883af18ae 0x2c94216881d10f6))))) (q (q (q (q (w 0x294c34e867d19a2 0x11a426c856510fe 0x35f46bc8d531aae 0x1af43764a538a2e) (w 0x1bc41af86d298af 0x35f428b8a530d7a 0x294e23d859c8a2f 0x27226abc50b0859)) (q (w 0x66c2d549c9860a 0x317c00484469ae7 0x175c3764d778a5e 0xa8c23786429af3) (w 0x17c1d342a38d9e 0xacc4e8876305ea 0x1936159864c88df 0x188a6bec5b710f1))) (q (q (w 0x18cc2164d818c72 0x16c43794d838ce6 0x361e1b985609b0b 0x1bda6c4c49109a5) (w 0x190a6c5cc5307ca 0xd746af4d8d88d6 0x108c213851286bb 0x334c59685ff1abf)) (q (w 0x268e23d89a2965b 0x363e2ad84651775 0x1bda6c8c5410a5d 0x177621385dd0d0a) (w 0x1a162108b7f145d 0x364e27d850d1a81 0x2af436985470c59 0x1084696462d8db2)))) (q (q (q (w 0x2af631e8abc9a5b 0x1d1420f800304d5 0xa1c31787bd0f7e 0xfec43740038c1e) (w 0x85c43d4d9587e6 0x5da500ca010ff6 0x38604580e1139e 0x23a2571cae30d21)) (q (w 0x2972070c8f101c2 0x11c40b780eb005e 0x2b14269458d8b1a 0x273c67884ad19ca) (w 0x2dfa52ec8f1136a 0x151452e858d1ad2 0x71c0e888f1136a 0x16361f8841501c2))) (q (q (w 0x5dc01480e519c9 0x424562402982e6 0x176425681ad09a6 0x26d42c68b0519a2) (w 0x71c0e888f10052 0xfac1f8841501c2 0xcbc1948c448053 0x239c25884d281c3)) (q (w 0x24c0528b5b01d6 0x19dc37940e59186 0x171c47a88fb0b1b 0xbd42fa82b30b62) (w 0x1ce44dd875b0f5e 0x7dc0bd856503b2 0x2b162be88e894bb 0x239c196846709a9)))))) (q (q (q (q (q (w 0x24c0528b5b01ca 0x21b41f788c30822 0x2d9467540e587e2 0x23d452e88ed0c0a) (w 0x1d6c17a82a90566 0x5ec0f881d90e72 0x102c208830511e2 0xfc443683ef1186)) (q (w 0x108441283eb11c2 0x23aa233cac501ca 0x23c42d88cb316be 0x23dc27088e696bf) (w 0x92c3398bb116cb 0x16b464686590332 0x23aa672cd3f091a 0x17e42fa8ce50b6e))) (q (q (w 0xacc47a858d11f6 0x1d6c3d782f50552 0x33962b287391376 0x23ac2d684b10399) (w 0x33940ec89fb02f2 0x34dc47681fd16be 0x108407284671092 0x230c2058411060a)) (q (w 0x23841f8886d07de 0x2b14412856507d6 0x2d7e23f88e888cf 0x1962233c8f108ce) (w 0x13cc4734ce58552 0x33ae46180a516b6 0x29740ec8bdd1091 0x17e43dd873d19d6)))) (q (q (q (w 0x209425b88ed03fa 0x23a42be847f0aea 0x159423384d9136a 0x102c208830511e2) (w 0xfc443683ef1186 0x14e2233c3eb11c2 0x297c17a82a90566 0x12ac25a86930fba)) (q (w 0x29764618ceb09b2 0x180c62283270a31 0x2974216854b0d7e 0x23c4235869911ee) (w 0x21b41f78411060a 0x1b541f588e107e2 0x119c36c829f0c56 0x27b43ee4a5d881a))) (q (q (w 0x13b4424869302f6 0x2d6c40081d10402 0x153c622832705ca 0x27b6182854b0d7e) (w 0x5e40bd81cd1091 0x1a4c3ee873d03b2 0xce410084ed05ca 0x23dc1828b5b1002)) (q (w 0xade15b869296b7 0x2d6c10084ed0b62 0x23ca5adc3271002 0x23dc4f6842d0c6e) (w 0x21b41f7840b11e2 0x1b541f588e107e2 0x103436c829f0c56 0x119c52e860711da))))) (q (q (q (q (w 0x1afc21649ed8822 0x23c44f680e10c76 0x103423386d90daa 0x1afe31888f281c3) (w 0x23ac4248cb30395 0x7644fd817902f6 0x2e2442449ed91e2 0x239c0b980290252)) (q (w 0x102c4f680a501ca 0xda407084211186 0x1afc14f82610672 0x1b5436c841114ba) (w 0xfac470840d08ce 0x3961f783f110da 0x239c47a843d174d 0x1a3c270866111d2))) (q (q (w 0x27b639c8aa10d26 0x239c0bc80a503b9 0x5cc01481c70252 0x7f442488250116) (w 0x23ec4f680e503ee 0x98435e83690672 0x1904315840b060a 0x23dc14f80e10842)) (q (w 0x297430388ed0d7e 0x119c36a86d90822 0x230c1f8886d081a 0x2d6c622402987de) (w 0x23b435f88f70052 0x18ac14f8a5d0c0e 0x104418284670db2 0x21b41f7840b081a)))) (q (q (q (w 0xa61f588e107e2 0x386193832d1889 0x31d2072c5d11421 0x2c6c303432d8956) (w 0x102e09081768673 0x10b2206c0a511cd 0xa447c44118d82 0x1b542a586028053)) (q (w 0x12d458c44678afe 0x11a44da85ed0de2 0xed41078a428c83 0xd7c0f481c68d7f) (w 0x102e090840b02e2 0x2242360c573160d 0x1bca4f6c131026e 0x284625e808b07ce))) (q (q (w 0x168a32dc54b0cb5 0xfb401445a3821e 0x290e30a8bde8053 0x35121c1c38319cd) (w 0xa1400c4a019402 0x4e609c89ec8033 0x9224f6c3cf198d 0x13dc69e42498022)) (q (w 0x1836309860c94bb 0x335a583c4691945 0x11a446e4b19884a 0x2d6e30b8d8291bb) (w 0x120a3f7c42b0fdd 0x83c60244838832 0x2f7e1318d8a97bb 0x102a55ec25b1579))))))) (q (q (q (q (q (q (w 0x98c5c142198432 0x2360468a108817 0x30da508c57913c1 0x10846554b83877a) (w 0xeae2eb83aa980b 0x2192046c4bb0119 0x69a61bc98303ee 0x126263ac0070012)) (q (w 0x185c34e4ca38956 0x1fac57c4cab8c2a 0x335e0c8891c998f 0x339e3118c8b0c85) (w 0x195c32a80790591 0x25604a80ce9a6f 0x1b4a63ecc7d0c5d 0x13944a24d4586ce))) (q (q (w 0x2f43c04d83901e 0x34fc3444d8b8182 0x443c94d978cae 0x36664c8800b001e) (w 0x19426accd590c51 0x12f444d4d9b88f6 0x11cc02a489b8d36 0x19fc1a7847c88e7)) (q (w 0x367e2f18b1a9b3b 0x92a4f7c9ef019d 0x184c005800f0022 0x368e00882449b43) (w 0x1daa362c5410d89 0x11dc2ce47418e82 0x36962a58c1e8ed7 0x197c3308a7111e9)))) (q (q (q (w 0x36a609687049b4f 0x331a6d5c19b0b59 0x2c02663c7b10b8e 0x35c237dcaf90df6) (w 0x2a3c3c241e183c2 0x36be03787809b5b 0x157c2b18463161d 0x1aec2a286d49b63)) (q (w 0x11ac23486d89b67 0x36be0178dae9b6b 0x2c026dbc3130ff5 0x2c3436c4db98fa6) (w 0x18e46ddc6d3161b 0xe246d04dbd872a 0x444104dbf8702 0x20dc0058837001e))) (q (q (w 0x2db65b686f09b83 0x1d5e17a87570805 0x370e008800b048d 0x44007800b113d) (w 0x1ba434e4dc59292 0x19043504dc78da6 0x1a7a6e4cd1b0db2 0x1aec216867d0bda)) (q (w 0x19f46d9842c9b97 0x18ec6e586ef0de2 0x21526d9cd1b1b92 0x7644fd8dc982f6) (w 0xacc3e389fe9b97 0x37363188cc48f8f 0x31126d9c0291b65 0x36cc1ed83df07da))))) (q (q (q (q (w 0x251423d896687b7 0x37260c58dc89b9f 0xf6c197863d1b8d 0x293c301432f9b66) (w 0x36ce33f8c4487b7 0xcbc1ca8385071e 0xe541c28c449b8f 0x11f21c2c32f071e)) (q (w 0xcbc34e838f8d96 0x371c1c283df0652 0x238415988f48653 0x4400588aa865f) (w 0x62c4204385801e 0x5f442543958302 0x23d46b388e687bf 0x7e40fe880e88fb))) (q (q (w 0xbd44fa89fa9b8f 0xe164bc83849ba3 0x3c008800b0f05 0x28c42624dd3930e) (w 0x11dc3274dd585ea 0x376604b8dd09baf 0x101a6edc4ff0d41 0xa1c3174ddd8622)) (q (w 0x2bb631c8aec850f 0x2a426efc0a51289 0x1b426f0c30f012e 0x24a26f1c6190c2a) (w 0x280a4d8caf71362 0xa6c19b4a039752 0x2ea6330864c95ef 0x167250dc2211435)))) (q (q (q (w 0x16c40e645fb8bf6 0x379e04b81d89bcb 0xacc6ec4de98316 0x37ae2df877a9bb3) (w 0x1e1264ec4e71939 0x19726f6c5c30b7e 0x170c6f54def892e 0x37c61478c7c9bd7)) (q (w 0xbcc17a801f04d5 0x1a3422c85f89be7 0x13845744df589d6 0x37d42db85c30b7e) (w 0x2a845148af91602 0x1dcc3ba87770fd6 0x71a574c661080e 0x1d146f94df78102))) (q (q (w 0x129c33647458e02 0x37e62db85f68cdb 0x10ca6fdc4911919 0x2fc23c5c7050f16) (w 0x12445d84dfd8926 0xe9c3d186509bff 0x134a3d1c7630f8a 0x380e0568e018926)) (q (w 0x1b4a702c1870df1 0x234c2954e078c62 0x256c36986d50c6e 0x38262c486d48a57) (w 0x19aa6c0c26d1b01 0x18ac311466b8e7e 0x25540c58b929c17 0x19625c9c4770922)))))) (q (q (q (q (q (w 0x181a706c673091a 0x177c6b54e0f89fa 0x2dfc708c6070c06 0x202c4298e139736) (w 0x80c0ff81f512ae 0x7ec417895b03de 0x385e18c8d429c2b 0x77270cc7af1ae1)) (q (w 0x37e20eec3a71482 0xaa41814df989da 0x7422a877c9c37 0x129402c853b01ee) (w 0x75c2fa85f70dc2 0x1fa40da81b303b2 0x1d8c397870b1452 0x5ec2e383a50ece))) (q (q (w 0x16dc6494059877a 0xf9445140f78316 0x18d46b144a587c6 0x17dc32f8d848a77) (w 0x1ddc5508a290d22 0x2dfc301472f8eea 0x36b62738dac8efb 0x5e40c585ad12a9)) (q (w 0x387e0d585fe9c3b 0x1812710c5b917d5 0xc0a711c6030c82 0x15fc3014e2584ee) (w 0x16046b54e279936 0xad2714c6030c0a 0x13645fb42af855e 0x159436f89d30cbe)))) (q (q (q (w 0x2a0c70386d90d6e 0x2f5215ac95d12c2 0x1b7c4e986b70aca 0x289c350865f09b2) (w 0x38ae4ae89611506 0x18b436c85470815 0x25845418a271c0e 0x2502205c95d12b6)) (q (w 0x2e4c6884e2d814a 0x256c04980a51282 0x2e4e0c5895502f2 0x28ba702c1831c09) (w 0x2c943034e2f964a 0x38c62ef85e30356 0x181430385e31649 0x38d635d8ace9c67))) (q (q (w 0xbda71bcb6715cd 0x353c4a04e39860a 0x1c0a71dc4770922 0x1a7a71ec0a1013a) (w 0x202c2868e3f8ce2 0xc14188830f12c2 0x202c1178c9a9c83 0x256c188830f12c2)) (q (w 0x1bdc35e81249c87 0x35a425b84b50206 0x180c59285890afe 0x214c2f2821d1c66) (w 0x39164ad83af076a 0x3062723c9f505e9 0x39260eb81db0146 0x3442725c3fb11d1))))) (q (q (q (w 0x2b5e32e8ad700ea 0x21da726c3f911d1 0xe244514e4f87f6 0x4b460c4e518702) (w 0x39262b48ded1c92 0x15ae20f87a10ad5 0x1e8616e82e70cb1 0x19842378ae90c9d)) (q (w 0x101c3b887c50566 0x280a327c3b70622 0x387432c85b10cbe 0x26ec3ab81d90552) (w 0x80c1db84070ee2 0x136468c475792ae 0x24c5c98d890782 0x1dd455087711472))) (w 0x80c1db8311080e 0xa038922 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,472924145463132199),(2,1425454),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(12,1188999232510689289),(13,1139543208487010334),(20,1581233),(21,109962371203209),(24,127008760782983),(28,72846451646456524242059469),(31,75264192600716640590872729),(34,1080987069898670224),(37,65289410570967669760229511),(44,20771215915279992755492794126762762269),(70,76472122120488911333630093),(74,673463562802440916150167601159),(112,869294795721678993),(114,8412728727934975844506),(123,309514329630138465305336471574),(127,127242468005662085500534803),(129,8117414157133615882380),(139,1139547609419415733),(141,64383048328715367900954771),(156,87421443301514),(173,47525417885100442990887960881211252750),(175,8892393620597372199057),(176,1121523315976560841),(208,5050916748228279694518374927654944),(212,981886983952629915),(213,1026944424327389391),(219,1103507267864068296),(234,309514329630174497402702397472),(238,18136064199188363872485390),(239,247615513981987629636415406086),(240,41376602678799061265625369024492331040),(268,65288672696703320975310984),(290,91819019944070),(291,94018043199622),(292,1026919683100868776),(293,124804368777350),(298,14905419600110310195234),(299,92918531571846),(300,95117554827398),(307,1917155),(309,161630893957126),(317,819750800968704134),(318,1035925232752582790),(319,1035927981531652230),(323,197919140020263),(325,1139539913509396685),(331,102266662445202),(337,131957033476281),(343,17780452848009533727295386665674227718),(346,517287688802490886024017141875320778358815),(347,34155991763780352531103776),(348,10994736874783114616842),(356,837765199746654346),(361,1121523315238314134),(362,212523165492200682788326650029407069528578917757329434),(365,18112759891526742782501742838389424141),(383,100067437764751),(404,139104932995265),(406,129206643695786),(407,1053944579600277547),(409,9187564044325960188108),(412,8412728725739174199456),(413,1080969475564880016),(414,8080610766820489085070),(416,828762947891413043),(421,102266796671155),(422,100067639189650),(423,1117027413601517748),(425,1139547609687875765),(427,819742553893200006),(428,114859759342597481028821024),(430,134704335896755),(437,73751411801025943633633427),(449,106115288629401),(450,1008905284121591904),(455,76473745654669618575777965),(458,711654509138894875),(469,1139539913039519931),(479,130306826453197),(480,37781330205425513064038426),(493,9335079445721628868768),(495,6862891406993494630427),(517,9298280527116922912880),(518,927841581950820367),(520,9335156008563756302517),(521,75264635255000071962632344),(527,14499591248083033849922),(537,179225227747334),(548,1035947225669755014),(553,8412701700842472407194),(559,111225787599529900205940815),(563,1121520016569073824),(567,124825538748690652589318155),(569,1049431082355728518),(574,100953939941889617062133774),(575,1121521666105204940),(576,12175256455500821782538),(577,262473514573395310948597170186),(578,12175328519691929477130),(594,1139528366153859229),(613,76473745668182069678473425),(650,8265100726655300206736),(651,9335174030106943537182),(658,29319808829438021958082586),(661,41377170848741781018345334940548415634),(665,76473708734157127096631496),(668,1062960574949048426),(669,9335137998015349260457),(693,30226429389155004641198104),(696,118211795427475),(710,1139539913106628796),(715,114860719424487787185266717),(720,8154447287659701821638),(721,14832787611),(722,1067478470241165512),(740,2515266406971510306941989988876316),(750,626471413208890032881357258924),(755,1139547609218121885),(758,9335115476167445512380),(759,76170628652458287555674268),(761,8486479672687237652682),(765,27808651491857247890653210),(773,1884387),(774,129757607059595),(790,5111783787106310499644423416447148),(791,197919140020264),(800,1139536064614637756),(801,1117024664621220008),(803,616564265785070719723181228206),(806,13355929156955920621615),(807,20771479611373918284407259527203119136),(813,16443482301),(821,2271899778577775211286597128749090),(822,2515288693821595332952751874785324),(823,7383693401798483610300883088785451),(834,8892357587951592669337),(835,76171219020335037466517712),(836,1135039063399170220),(842,9187577559523492823249),(849,1044962122311327951),(850,1058466323519676623),(858,616564265785070719723181252782),(863,29319845686888028321480733),(864,8412728729038447386839),(865,1080977166776803345),(866,138554908500148),(867,1080959577744744497),(883,8892357587952868196564),(885,8486470663288824971407),(892,14351864145614343323654),(893,37783101309053563100954672),(894,14499438098204019736582),(895,14647012050793696149510),(896,14315123789751604543522),(897,14942159955973048975366),(898,15089733908562725388294),(899,15089887040847405711394),(900,3023169),(901,3514655),(902,3547451),(903,120960977551387),(907,3219725),(908,3350797),(911,3481873),(912,3514641),(913,3547409),(914,14499591230488700059682),(915,1589832797848731696),(917,34155991763778151360233489),(918,3416349),(919,794833976715789493584905240608),(920,3547421),(921,3023135),(925,1121530462063755417),(926,3547423),(927,14647165183078376472610),(928,11695686131284848214050),(929,3187015),(930,6125535304028468298201679662481442),(931,14647165200672710262850),(932,990912324880752787),(933,3318091),(936,3350823),(937,119861331779730),(939,2620642489389055623484804361168752665692463118),(941,3481903),(943,34155991687194967395319822),(945,3383611),(946,2580783),(948,1418702609883824188),(949,1558357077675171866),(950,3350845),(951,80273610948675),(956,3547457),(957,14942313105852063088706),(958,8412728728487684472985),(959,80273610948709),(960,711649014735487006),(961,126453636219014),(962,15052993570294320398402),(963,1080944184179867760),(965,21763284487978060213207046),(966,702641815480746012),(967,3187019),(969,136349240868998),(971,990912328907743437),(973,3481935),(974,1139543212648267957),(976,129206173704365),(977,1022604971449958754996294475818),(978,10551893412126692425745),(979,2842939),(981,1085496717980950733),(982,1053922586415644778),(985,69823509840560302735933586),(987,3023201),(988,3579064710499651502097),(993,9187523510829668040878),(994,3383659),(995,32644945066125572801159182),(998,2271899778577775247328590166507564),(1000,11585118278274758623261),(1003,1139544862318485724),(1004,11806208973589243494429),(1005,29319698112943136233275424),(1007,9298280534815652061385),(1008,34156139261156903793066016),(1009,8670987639222433071242),(1010,24181431311140196295327758),(1011,23879015370781403396653070),(1013,3416445),(1014,972895730972352647),(1015,9335174029561080512725),(1018,24181431293125797785845777),(1022,932356186828841099),(1023,1103507267192979656),(1040,684627416971264024),(1041,1040455772629557383),(1058,70730683825120790760251596),(1059,74962256293719262833090758),(1076,8634058125577939419334),(1077,7490215850328657715346),(1093,34156139337730741036646417),(1094,5903674262249538740366),(1096,100065357152390),(1098,837749804301860922),(1100,864771402066083904),(1101,9298244509318241714317),(1103,927821796849270862),(1105,117659825176744),(1107,981864992377716826),(1109,1008886590141939808),(1110,1121530462130856087),(1111,7822338331537795268742),(1113,626472924366164552817562976456),(1114,76473745632148873740386504),(1116,309519165813032273038830600224),(1118,1139540462862180509),(1120,1135006073687965820),(1122,1103511116020621519),(1127,1139547061341618381),(1128,1022431478515605702),(1129,8412701696994047139994),(1130,9335174022963675136160),(1131,76473745654662473696542925),(1132,1044962121035997319),(1133,1040450275608486035),(1134,9335137988668561154249),(1135,1040449725315375251),(1233,9298212923638247186507),(1237,8264925050529462878257),(1238,13429788191944845393964),(1239,72846340947973834312122568),(1240,8855301942176215605295),(1241,12322934001327489499206),(1242,125359158403281),(1243,113813011112078),(1244,11142049619144025038865),(1245,3383583),(1246,2629919),(1247,1058466873409683663),(1248,1292568831210160160),(1249,10551947470165694996502),(1250,6420237140058287759494),(1251,1058459725644046478),(1252,1950155949793017888),(1253,1292568830941724704),(1254,8264979067335235330075),(1255,1026940026482163865),(1256,3383599),(1257,12986944725439260139551),(1258,1035947773545144347),(1259,1292586425275514912),(1260,1589788262728384526),(1261,1080990364070584401),(1262,8855148803293056737310),(1263,74962256293719262832951494),(1264,981903480452669641),(1265,1026940026280878283),(1266,8412692695292820635790),(1267,1139536064883155144),(1268,1026937277300465809),(1269,8412670174545636294795),(1270,8117409665079062012051),(1271,111526358554691710335696904),(1272,309519165923712734181814820878),(1273,11806425149669892284448),(1274,2482463),(1275,8855139778499468304443),(1276,8412683683694915035271),(1277,10551947470165694996494),(1278,131952738099312),(1279,11142315338119512449038),(1280,1008911880251637793),(1281,2620635683741818616778061863857187362567348239),(1282,118211527385238),(1283,1364608281359892494),(1284,19647258443765338347929626),(1285,8154325639884241059904),(1286,1139543212648366288),(1287,9335174030111171870889),(1288,1121516168412782793),(1289,1044962122311065775),(1290,1121523864993988761),(1291,19647258394216945615552526),(1292,9187491964736656015496),(1293,1013424278857834649),(1294,3121505),(1295,936862535503929483),(1296,117657543196806),(1297,3121439),(1298,64987179116067311202762888),(1299,1121528814205984944),(1300,3514721),(1301,2892097),(1302,309514329630138468605683433504),(1303,1085491219751575712),(1304,2744623),(1305,1292586425543950368),(1306,3121473),(1307,707150362641645626),(1308,3383643),(1309,2892123),(1310,4612208486017445355549),(1311,3416379),(1312,2580767),(1313,1080992019110232231),(1314,1134987379708313724),(1315,2028448957264014187371642338213922),(1316,8412728729038447321295),(1317,9335079445721628926112),(1318,1040449725382910154),(1319,1139536065151606984),(1320,1139531116141191322),(1321,12765628834750780792858),(1322,19647110820272602746191886),(1323,16980418780),(1324,9187505493132019638479),(1325,8302007728900605739158),(1326,1121528814205788361),(1327,3547439),(1328,9335079442422691348680),(1329,9149841794328953159704),(1330,14315123807345938333762),(1331,16980418748),(1332,15101272217),(1333,12215115834),(1334,986407080079573139),(1335,65894427130827613953769618),(1336,1062978718233223343),(1337,19647258394225192422604814),(1338,3383631),(1339,2892111),(1340,3416411),(1341,9335174030110500782264),(1342,1135044010932404336),(1343,2744607),(1344,104576695564619044209549341),(1345,136904835776624),(1346,62871780463815627174445190),(1347,990912328639307915),(1348,1044962120432017583),(1349,1134992872366907451),(1350,1035930179346112573),(1351,123616834470152191827386402),(1352,19647110820264355939139598),(1353,14508844000472858901004302),(1354,9334975834338937225364),(1355,972895731307430035),(1356,132505111175335),(1357,1035930179481075739),(1358,16711983288),(1359,132505715417264),(1360,3481969),(1361,1914091971287842864),(1362,1135030266030686301),(1363,129206173802669),(1364,1135039063399211180),(1365,1080987070167130256),(1366,94905289007684416478355482),(1367,11806208971939372072977),(1368,34156139369243293977493518),(1369,70730204160228680669446282),(1370,6494024117452704669832),(1371,1116998273120780461),(1372,7084382987553988771984),(1373,65289669010057027776749704),(1374,9298280541963685331113),(1375,1085492869623087313),(1376,16616688737389691836617105506075492358),(1377,11142315338119445266446),(1378,136903761772697),(1379,19647258394225192691040270),(1380,936862532081139847),(1381,1139539913509036205),(1382,1116994973847085099),(1383,1085492868750647503),(1384,129207784136843),(1385,1711498158918238268),(1386,1058466322848465038),(1387,71032804635591001771688075),(1388,1139543212648317098),(1389,990912328639144083),(1390,139104060407989),(1391,13355929156954310008879),(1392,3416427),(1393,111230510447942460804562992),(1394,139102985756733),(1395,1085497268072218825),(1397,1085491220020134095),(1398,1121523315305357481),(1399,1058466323049865370),(1400,1139547609688088764),(1401,7416487435123968778406),(1402,8855450584058294812829),(1403,8855301948225745174700),(1404,14020088508102268911676),(1405,136905573990505),(1406,69823878784448976383066262),(1407,69521315270132641979064454),(1408,13577366650333239574576),(1409,1040449725315760270),(1410,114363102093451),(1411,119861197545673),(1412,1139539913106366621),(1413,7084252354570109820987),(1414,9298280544162574434484),(1415,1026942225639637192),(1416,1085485721589465289),(1417,118211594494102),(1418,120410617782426),(1419,8523422700980246069390),(1420,1135044011470029001),(1421,1026944424662982860),(1422,7084401006900703273116),(1423,968389382498336903),(1424,564568668109027016408521334934),(1425,96718677547955175890878481),(1426,1121521666642092236),(1427,1026940026280837319),(1428,7084387452663326171179),(1429,1026942225236975816),(1430,5111783786803894559283983398060176),(1431,1026944424931451080),(1432,65288783422205408773849233),(1433,136903694680169),(1434,136903694032953),(1435,121510666330258),(1436,75264635363109006095352008),(1437,34156139261147557071765518),(1438,1085491219147604166),(1439,1135044010866049236),(1440,123709555318944),(1441,136905573728361),(1442,139104060407869),(1443,139104060383445),(1444,990912329109119178),(1445,981902376980406299),(1446,977398780709625990),(1447,29319845722916825407553568),(1448,12987016787981636993041),(1449,1139539913039519898),(1450,1058466322915647686),(1451,1139544861244612796),(1452,136905573990569),(1453,8892398125847945208020),(1454,8154384215269987958920),(1455,1121521666105114806),(1456,2842911),(1457,1013430876196315281),(1458,1080977172481187921),(1459,127007620407462),(1460,1292566082363932698),(1461,1121520016703504534),(1462,139104597278893),(1463,8634067138824709456076),(1464,11806479192865420607517),(1465,262466865186225991416331452422),(1466,9298244509318241714379),(1467,9187564043225576104141),(1468,1121515067826962569),(1469,1121528813870252208),(1470,27808651491856696322809878),(1471,1026944424662892697),(1472,104576031414278396255133725),(1473,562999986770894877),(1474,29319698112917294823981070),(1475,11806479192865622065184),(1476,10551803340134145040406),(1477,9187582057624823603383),(1478,564565645462391544464620978314),(1479,515043509127709532471063355532),(1480,1040449725517127830),(1482,62871780463815627778539664),(1483,1562802403186245664),(1484,29319845736440270149648410),(1485,123708816728209),(1486,1121523865061089449),(1487,1139539913509298381),(1488,29319698112917294823981078),(1489,13577312604388730871887),(1490,1085494518957400233),(1491,1058460275534569670),(1492,109412398870107956040917039),(1493,37782510927659966457446429),(1494,118761685926023),(1495,113813011087441),(1496,114363102478471),(1497,623997044324487280414646984908),(1498,8671005660219488985293),(1499,9335137998015148269772),(1500,123709823778849),(1501,8486475169637500305608),(1502,1589806406348177440),(1503,1121528812326559913),(1504,13577312604388260962352),(1505,9187577545775973195927),(1506,1121520017039089872),(1507,1661881594719895584),(1508,130307229155533),(1509,1121523315976634537),(1510,1121523315976364201),(1511,37783212016548400826384464),(1512,8560329705974331457736),(1513,1121523315305160857),(1514,1121530463808970968),(1515,129758143275051),(1516,11584965138294637936671),(1517,34156139369260888915304480),(1518,4612122915974116933661),(1519,9335151509361906786461),(1520,12765561280205473407007),(1521,1058466873409683661),(1522,1121523315305275561),(1523,29319845686895725909377038),(1524,240188175867049786649616834577),(1525,12765561280206010277917),(1526,66196584740194434405253259),(1527,8707921672962785788108),(1528,116009685147786),(1529,129758144512075),(1530,1040450275608510671),(1531,1121528814205984976),(1532,9187564043226314367183),(1533,34155069322960886986653713),(1534,1139531665762648237),(1535,972895730904776839),(1536,1040449725516660871),(1537,1013428126947156118),(1538,76473450479734596463870153),(1539,1053942376752357485),(1540,69521130771167260804972683),(1541,579425459663930110651060027592),(1542,14020088505352482938909),(1543,75264524642109967228846280),(1544,309517654212968340240143351840),(1545,981884781506191435),(1546,1445681871819456526),(1547,9298240006267967611082),(1548,123615100291544634567647238),(1549,136903694131257),(1550,118761685827607),(1551,623997044287575777868986876104),(1552,1026944424931295389),(1553,76473450479738995181469900),(1554,2271899778577775247328590166507581),(1555,8412728726288929980573),(1556,1139547610493149365),(1557,29319808829428677921341469),(1558,11806208973589042167833),(1559,12359674331350228484113),(1560,122105197422654854925770786),(1561,1878069771875745852),(1562,13577366650333239771216),(1563,9298167905236373741599),(1564,9187564043226314375342),(1565,34155991687204313848217632),(1566,12765709898993713274909),(1567,1139547610761617589),(1568,1139547061006074068),(1569,544757697290793403921059741836),(1570,100067639132328),(1571,1062978719844114637),(1572,29319845722916825407553565),(1573,12215246878),(1574,12215246912),(1575,16617053865335653605904364094353457167),(1576,972895731106177177),(1577,1139536064882999453),(1578,9335115476166841434269),(1579,1139547610761887925),(1580,1139547061006074073),(1581,11806353092076122865689),(1582,932356186829086859),(1583,981903480452710598),(1584,1040451375187288265),(1585,1085494518957662409),(1586,1121523315976626377),(1587,132506990485703),(1588,132506990485680),(1589,1085495067505336465),(1590,1044962120432017577),(1591,972895730301067417),(1592,1044962121573015718),(1593,127558852821063),(1594,837756402579759239),(1595,12214337566),(1596,1040449725516931207),(1597,11806479192865622130720),(1598,31737992437986521172475938),(1599,1715924790516842528),(1600,37783211944482009621430304),(1601,851282595832750218),(1602,100062067957777),(1603,1058466873409224843),(1604,70124486732194071539032209),(1605,127008761258150),(1606,120960977551507),(1607,1139544860908757149),(1608,1040450275608019079),(1609,29319845686869884500394006),(1610,12953501726),(1611,990912328907784394),(1612,1058469622188785869),(1613,8892357587952868163744),(1614,13577366650333038387277),(1615,8892357587952868188320),(1616,75264524660127665212891353),(1617,981899631557959818),(1618,120960977158219),(1619,1589821252104241226),(1620,70730278001254219290099916),(1621,16175112368),(1622,1040450275608289415),(1623,1441253589946695712),(1624,1414224295265525810),(1625,1026942225773822109),(1626,29319845736440270149992480),(1627,34155733468823776722681870),(1628,1013430876330262673),(1629,136904768422005),(1630,5050916748228279694518374927663136),(1631,2150183021712667094620374800023562),(1632,1040450275608092807),(1633,37782916796570231252451357),(1634,8560329705972183711912),(1635,106692315775975040330727453),(1636,62871485144761566481203340),(1637,869298644146520221),(1638,70427603630808318149271692),(1639,8560329705974532849870),(1640,1121521666105114777),(1641,9298280537015480721624),(1642,76171514199764864455123160),(1643,7084265882967285121088),(1644,139102986313901),(1645,932345188222902415),(1646,7708108006276379231926934898696224),(1647,1085497266528559277),(1648,6715330993793694179409),(1649,1139539913106604205),(1650,129758144315435),(1651,9150666051479267508390),(1652,10551947455322220896270),(1653,7711662360801438851087),(1654,5829873742162616893457),(1655,515045625707151570402731442310),(1656,968388282986668167),(1657,9335079442422691332250),(1658,1360178899908419598),(1659,68916852369334729495330955),(1660,972895730300936330),(1661,8265082710607321956496),(1662,8043748772530420310151),(1663,579422437386256546727319519370),(1664,69823804979453883109982342),(1665,11806208973588706598929),(1666,968391031765778567),(1667,67707557569739948162424879),(1668,8412701704141543784598),(1669,1040455773166289031),(1670,1040450824424702118),(1671,1040455773166624934),(1672,8412701699742960402574),(1673,76473561110659443088392348),(1674,981902930159517831),(1675,6862837375892594237487),(1677,1876152),(1678,15369691343),(1679,124808462950539),(1680,1445681871819456550),(1681,128107534688406),(1682,1139531115805270173),(1683,986405979695562898),(1684,963870386017198219),(1685,15033688160),(1686,9298244509316563935374),(1687,1121528813870399654),(1688,8412728729037776216221),(1689,8412728726288862544029),(1690,8412728726289198473376),(1691,8707921672960638042284),(1692,1040450824827379878),(1693,8412728721890614706329),(1694,1121528814205796553),(1695,129207784546474),(1696,927828394320977935),(1697,13577312602188029493265),(1698,1121523863249158325),(1699,7600896314770914394139),(1700,8855274911783164182555),(1701,12987070831177165439005),(1702,1085496717980573866),(1703,12322934001327489499150),(1704,7600923336362504347663),(1705,810742502202261534),(1706,864790096045736000),(1707,8892357580805304320145),(1708,8523413693231168536710),(1709,127006881923177),(1710,9335151511563211866284),(1711,1080981022584717456),(1712,128658431598758),(1713,1139543212648366256),(1714,12322906976431257542726),(1715,12322906976431257542670),(1716,8301958174457740894356),(1717,1026944424327389329),(1718,990912328102027403),(1719,1058466873409249419),(1720,12987016787981905813536),(1721,990912328639144093),(1722,65289410570967669760229521),(1723,569518312498405754068423786696),(1724,1139544861982810317),(1725,1139547609419653289),(1726,8043492053604476100638),(1727,1139544862318485692),(1728,1121523315976298665),(1729,8265069165717538734161),(1730,139104060145757),(1731,972895730301067431),(1732,1058466322915647630),(1733,7637740263321761865758),(1734,1117024664621293736),(1735,8597218685024632193230),(1736,134704805863570),(1737,8892344068353730928655),(1738,12281397278),(1739,9298240006267967209642),(1740,136351522848936),(1741,13355924648408021327914),(1742,9335169526508390088877),(1743,8412728729038313152669),(1744,124806650757288),(1745,68915413320611904489603206),(1746,5111783788315346990716298077077704),(1747,61057653792573688533360749),(1748,1012654900665982928595003260938),(1749,990912328102273181),(1750,153824247165813226898073070772647151149090),(1751,5829869268257387700254),(1752,8412710711340798935190),(1753,9335137999111572586664),(1754,136903225057464),(1755,5829819707764255350814),(1756,15200680128819680116784),(1757,1135044010865787060),(1758,9298280536463375761577),(1759,1121521114201645228),(1760,810742502202212376),(1761,8412526040113959207050),(1762,927840490828922958),(1763,1008885483583037465),(1764,981870484633411611),(1765,86446239585456102966550542),(1766,75264524642109965081100456),(1767,8265123242997524987979),(1768,225322920576877649162462814222),(1769,126455918198952),(1770,24181431311148993462222862),(1771,1630414672786972714),(1772,264946673646399610962649014289),(1773,1085495067438088337),(1774,11806425149670160719904),(1775,8265069139324829949967),(1776,19647110815760756311769105),(1777,16711983320),(1778,6936696433977169379421),(1779,10551749296938616569873),(1780,86441553675605619815735313),(1781,122408351372412926619615298),(1782,123315045737123898500644930),(1783,1058470171944239243),(1784,31737992437989270488449058),(1785,11143157505202449629224),(1786,111234162421339913628229664),(1787,56825417187140972093513867),(1788,106390084321065885076029457),(1789,1058466873409659027),(1790,8080624277619236724887),(1791,1058466322915647623),(1792,986402681496125579),(1793,986402681496150155),(1794,117570471193471488694116358),(1795,1121530463808970936),(1796,1121530462734844057),(1797,127008760971369),(1798,1085496717511073962),(1799,1013428677307007121),(1800,8412728726285708402833),(1801,8412728695499181465745),(1802,117652106518559),(1803,13577312602188029632529),(1804,15200626076827052007456),(1805,792729752825872427),(1806,8117531273807094079515),(1807,8412728728488490205391),(1808,12765583798204147130397),(1809,9335079445721897205920),(1810,8523188491806907154567),(1811,9187564041576979857568),(1812,8412728728484731625617),(1813,517287688802490883606165502646062428946463),(1814,963883573109317647),(1815,75264524628598617919791264),(1816,75264044999739703767072925),(1817,9187505493131415257245),(1818,76473745672688417816322255),(1819,1085497268072161446),(1820,1360184397399375886),(1821,827014978715174169309684178958),(1822,122406174417886809864421391),(1823,1139543212648169648),(1824,76473229073767507054436399),(1825,557139516494661241293930635311),(1826,626472923812672120670174814267),(1827,1292559484488859662),(1828,214022026854349728736427705981523735232604053363187737),(1829,1753247),(1830,1753263),(1831,14362796062),(1832,1121513967376064684)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521676,get4 s2521676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a7c35086810665 0x1a062828d568667 0x16c470e43338666 0x2e4e15983a295d3) (w 0x202c198832b1145 0x34661828ac70136 0x1ddc3f58a291c55 0x355e1db89570ee6)) (q (w 0x2332715c08901dd 0x682729c8e907f2 0x35340e6860b0b62 0x7640bc817b10a6) (w 0xb94405823f012e 0x394419582dd05c6 0x394c4b188e90716 0x101c3b889bb10ee))) (q (q (w 0x240c4b283b7060a 0x28a415a891b12ae 0x101c3b987770fd6 0x25941db8957060a) (w 0x21dc48d89631206 0x289c4ae4d4d92c2 0x258c4748e510cea 0x258c4b08d4d0816)) (q (w 0x3ec2738b729a9b 0x35c41d280a1013a 0x27ec4e18a2d17c2 0x1d8c4dd85b70316) (w 0x1ddc51487711472 0x3ee1db8311080e 0x38b62488e2d1c75 0x35c40ec8e490bf1)))) (q (q (q (w 0x1d5a71dc0a509c2 0x20bc71d89411406 0x256449883770716 0x28a44dd896311d2) (w 0x3ec4aa8e2d0eee 0x1dc453a88a10c8a 0x25941db8311080e 0x1d5e4ab8e531206)) (q (w 0x214c088835d0a55 0x5ec134837515de 0x76417b812902f2 0x23a44b18a0303b6) (w 0x38b44ae89d11376 0xedc203877114ea 0x259432280fb12aa 0xc44450890312ae))) (q (q (w 0x35c457481d88223 0x1d5c0888941014a 0x28a407d89551c5a 0x1dc43bb89bb14ea) (w 0x19146a68311080e 0x25941db89571142 0x21dc48d8e531206 0x27fc04b880a81f7)) (q (w 0x355c4e883050656 0xddc72884050ee2 0x240c4b283b711d2 0xad2088c96112c6) (w 0x1dcc3bb87eb1452 0xad61db8957080e 0x44415a83050815 0x240c4af896312ca))))) (q (q (q (q (w 0x3ec4af864f1ca6 0x240c4ac893110ee 0x246c729896512ae 0x80c72740fb9c96) (w 0x246c47480fb0223 0x4cc51040fb92ae 0xad62b28b328267 0x28e41d38bd70b39)) (q (w 0xed420387710ec6 0x314c4aa8b4b10a6 0x14ae2d8895b13ce 0x32ba3abc50b15cd) (w 0x1243e482a70ef2 0x2d9c22286090c9a 0x376c31186270cbe 0x18d4138869d0d42))) (q (q (w 0x214c0bd8e4e8093 0x1962304c8e91206 0x394415486d913c6 0x25041d782e31a32) (w 0x2ef24f1c95b159e 0x16c46da85f706ee 0x1aec4f186f30bda 0x358c26c84cb060a)) (q (w 0x30a44ad8671141a 0x278e474895d0c62 0x274417982691ac1 0x280e15984070ee2) (w 0x202c33f80491145 0x280c182830f144e 0x23a43188c291206 0x38d45ef404992be)))) (q (q (q (w 0x19fc5fb8c6717a2 0x99c5e686211146 0x278c02483b510a6 0x256c4ae86311852) (w 0x278e47489571206 0x23425f84891281 0x17e421684d909c2 0x15945a3865b08c6)) (q (w 0x9c45f286d30c4e 0xcec19b825d0c72 0x1ddc51482ef12b6 0xc444ae83af080e) (w 0x3ec72989e312c2 0x258c728891b12ae 0x134405465b91d2 0x2d1c5798b510b1e))) (q (q (w 0x2f9431382a70aca 0xa9e4ab863904e2 0x1af431b852b0dd9 0x196c15388a31852) (w 0xebc20387771452 0x278c4b0831112ba 0x240c48d80fb1ca6 0xa9e47489631ca2)) (q (w 0x197c3748b430d1d 0x2a844748e51054e 0xc441d784070eea 0x3ec4b189e312c2) (w 0x21da153c91b1ca6 0x38844aa83fb1c5a 0x214c30483a50d62 0x28e415383e5154e)))))) (q (q (q (q (q (w 0x101c3b8876314ea 0x255c4748903075e 0x258c4f189610622 0xa9e07d8e531236) (w 0x228c2fa856517c9 0x1bbc37986bd0b62 0x9c469c858e8cb7 0x1b6445186bb19a2)) (q (w 0x1a3c3158c290da6 0x250432d865f0cee 0x1cbc5508a2909c2 0x255c4ad87750eee) (w 0x118c313465b9ca2 0x18dc1388be515d3 0x1bcc35e852b1146 0x2bce48188e90dde))) (q (q (w 0x33441388ae90b1d 0x1b4c36c88a30d76 0x2ba6728895b1852 0x2bc62168c5315e1) (w 0x2bcc33b8ae90c6e 0x196c20383b510a6 0x196e474890312b6 0x250421b836d0c4d)) (q (w 0x1cbc2b284e10db2 0xc444748407169e 0x120c2ce4ae98c6e 0x9a417982b10742) (w 0x25042b384370c4e 0x28a427084e70bea 0x1ddc39789d11472 0xe2c204882f0ee2)))) (q (q (q (w 0x23a4481895906ee 0x120e31b844b0622 0xaa41d0876b0cb1 0x9a452f8a3905e6) (w 0x17d431387bb0f5e 0x120c36c856508c6 0xed442985db12aa 0x16c4295863715d2)) (q (w 0x257432d86790de6 0x255c4818645054e 0x258c4f189610622 0xa9e729891b01f6) (w 0x138442981810901 0x1a4c25286510cc6 0x18ac31c86af0d1e 0x1bfc3c8895d1406))) (q (q (w 0xe9c1d1801f01fa 0x1f142378aa105e6 0x1dc43ba89d10ec6 0x24c41d78407158e) (w 0x257c15983111142 0x1af46ae44839206 0x99c5e688a30a57 0x278c4b0848312ba)) (q (w 0x120232dc95711d2 0x1abc05386510316 0x13b437f871b0f22 0x7c07e866309c2) (w 0xe9c1d1868f0d26 0x1f142378aa105e6 0x1dd431589d10ec6 0x101c5638a030ee2))))) (q (q (q (q (w 0x288200fc2b30622 0x12fc113848b0206 0x314c047880b09b2 0x163c2168b510bf2) (w 0x1aec2b28463199e 0x10241bb86d30db2 0x1d744e88a290ee2 0x1884134827905e6)) (q (w 0x23a44ab895b0c46 0x29e4f189610622 0x256c053863718a9 0x1a3c6fa8df0814f) (w 0x28a43b887d30812 0x2bc207ec75d13a2 0x3f417982691916 0x99c053865f0d06))) (q (q (w 0x7c1da83b110a6 0x120c4ae865b0596 0xc44153895f0566 0x394c4b189e312c2) (w 0x22844ad89591262 0x3ec48d89571206 0x29e3ab8c54803f 0xe2c31b858b0db1)) (q (w 0x23a4088801e81f7 0x381200fc91b12ae 0x2944fd40fd8046 0x13f41178e328223) (w 0x37a4052880b1282 0xa9e4ad818b03b2 0x364c237ca75098d 0x1dc4217894109b2)))) (q (q (q (w 0x10143138aeb0bfe 0x1b641bb836d19aa 0x256c4ae86311942 0x240c4b283b7003e) (w 0x393446689631236 0x762240c8e907f6 0x17fc04985d10c12 0x16f45f544839b12)) (q (w 0xa9c1d288530d62 0x379c405465b8316 0x120c52484fd1c3a 0x120e481895b0922) (w 0x2bd42ff87df0859 0x2940ec86090ba2 0x326459284831282 0x1d8c51c865b12aa))) (q (q (w 0xc445c387711376 0xfec43b848112c2 0x25941db801f12b6 0x23a44b1891b1206) (w 0x3872240ce4d119a 0x182648186090ba2 0x2a0c51383051405 0x1b7c5d4865f12c2)) (q (w 0xe8c4ae86a90d5e 0x1dcc3b187c50fd6 0x240c15983b70ee2 0xddc205465b92be) (w 0x2e1c20283050622 0x240c4b283b70cb6 0x394c24089631236 0x17fc2d88be08817))))))) (q (q (q (q (q (q (w 0x271c2698b2508ee 0x25c4a0880b09fa 0x27ec4668093014a 0x256c1fd887707f2) (w 0x28e44dd88e91206 0xe9c1da88528903 0xfec43b818b054e 0x246c72688cd0566)) (q (w 0x240c3b189bb11d2 0x258c4aa848112be 0x11dc3044481803e 0x136405284c503b2) (w 0x2c9424185ff1282 0x21dc2e7895b1932 0x23a41fc88cd07f6 0x197c6eb8c968907))) (q (q (w 0x173c5ab86f30d76 0x25745e684a48c13 0xebc1d3817b10a6 0x257c15982670c12) (w 0x21dc1fc88cd0906 0x29d43e2848107f6 0x7c48189bb0ec6 0x120647489630816)) (q (w 0x2c942168db50bfd 0x214c2f285e70b1a 0x10241d783b506ee 0x2334720895b080e) (w 0x7c48d890307f2 0x2572241c8e90816 0x101c18889610092 0x228c04784be8093)))) (q (q (q (w 0x1aec35e842d0356 0x5842f2895b0dee 0x11dc23d865f1282 0x25742cf864d179a) (w 0x2b841d486b10d5e 0x62c39a8a3f14f2 0x39144298877054e 0x99c02483af076a)) (q (w 0x255400f891b11d2 0x393446682b30816 0x1dc4241895f1206 0x29ea153c9630902) (w 0x19f433f8b251ca2 0x12448d44a592b6 0x233424087710906 0x23a44b1840b07f2))) (q (q (w 0xa0c22b8c7c8093 0x1024179868f0d22 0x12947218a5f12c2 0x214c35d87c90cbe) (w 0xec45ab86090de6 0x1241d783b3076a 0x1f4c48d88a112b2 0x2334159801f0b9e)) (q (w 0x23a420582a707f2 0x1dc4241895f1206 0x2b7a00fc9630902 0x2c94301404988f6) (w 0x102e2848a4e854f 0x393a240c2351c51 0x7c241c8e91c2a 0x2afc719401f9236))))) (q (q (q (q (w 0x1d941d344a58bbe 0x1a72304c2b313fe 0x26c17a462d8c5a 0x1a7621786268cb7) (w 0xbe237fc6351bb5 0x23da38dc1db13ea 0xf22397cc450c7a 0x16dc37047418e82)) (q (w 0x1d9633d86588eaf 0x1dae17582e3144d 0x23da160c2c10ec9 0x20523b2c8f30c62) (w 0x1b0e361880909c2 0x1a823c8c6390c4d 0x1f2627f863d0662 0x1a72206c40d10d9))) (q (q (w 0x2940ed480b84d2 0x214e0078dc2905f 0x228635e83910da9 0x1ca2466c2931989) (w 0x922481c12f0dfa 0x2b1a124c32b0662 0x1ce24a0c30f0136 0xc445e049559546)) (q (w 0x256624b865892af 0x257e4ab87b71ae1 0x1ede6b887b71745 0x35c24b2c3111aa1) (w 0x2032393c4e10e4e 0x14424e3c8190b6e 0x35f444449e38966 0x21841e389a69407)))) (q (q (q (w 0x35c451589f29493 0x29ee55c86d89457 0xdf2541c73d19d1 0x604428437d8ec2) (w 0xbc41d347619286 0x1ddc3b384071547 0x2ba631886d895bf 0xa3637c828d0e01)) (q (w 0x1b7437084a31849 0x2bc61958e2a8947 0x3ca579c0890399 0xebc1764b3389b2) (w 0x2d0e0c588e085db 0x1b525a3c08b0391 0xf945794b4b8d76 0x175409181c895e7))) (q (q (w 0x2d5e090816e8bab 0x72a5d4c30f1bb1 0x227a5e0c12107c6 0xf9a612c199032a) (w 0x268262ac6ed06ce 0xe1c5984acd959a 0x322e22186269663 0x1bfa097c729025d)) (q (w 0x77c2cd46ff8662 0x85c3fc41df8b3a 0x19844a74729841e 0x26d40e44c99929a) (w 0x34660918176995f 0x3c00580110f19 0x2c00887868f1b 0x24ec5234d39801e)))))) (q (q (q (q (q (w 0x722523c8b71316 0x1b826a6c3e905d2 0x7dc42647f38fe6 0x2f661598bd89aaf) (w 0x214a6aec67d17ed 0x35f614f8d6185ba 0x2022541ca830f51 0x33a26e1c8751bd2)) (q (w 0x1fe26ebc5b91466 0x22126ecc1f70402 0x5ec5564db79b6e 0x244c4d48863110e) (w 0x24044ff894c9bb7 0x30de61b88889bcf 0x37a648882b3133d 0x1fea540ca831501))) (q (q (w 0x21ba541cdd919da 0x2442676c901014a 0x7dc5c44d179a2e 0xaa432f8b3a9bb3) (w 0x37c60f988569677 0x37d610181fd1051 0x385610182151039 0x44007800b114d)) (q (w 0x34e64c68d389c3b 0x56a70ec96b1c39 0x45a0adc73d0e46 0x171c4314e298702) (w 0x21442e389529c57 0x269c2e388609c5b 0x38ae71589a89c77 0x84e10082131039)))) (q (q (q (w 0x84c3fd81fd0fed 0x390664c89528427 0x32664a98c990dc5 0x71c0e6854d0249) (w 0x8b419384149c87 0x1f8e24887e2864f 0xc9a722c6711a6d 0x1564314432787ba)) (q (w 0x24540c5897487bb 0x392e42385609c93 0x200a726c179039d 0x75c04b880d0316) (w 0x109c2c84e4f83b6 0x5140a5824a9ca3 0x376e6ed89a09ca7 0x250a72ac1990b51))) (q (q (w 0x218a6e1c9011b86 0x22ec4c789a900b2 0x25c272bc913127a 0x32da72cc91113f6) (w 0x34747254e5b814a 0x12543fe4e4b887a 0x31846fe8a4c8ffb 0x211c4ef8d8d17ea)) (q (w 0x339c21e8d1d0d46 0x277e25785ac908f 0x10f45fa854118bd 0x37f621e856099cf) (w 0x368e007800b1b45 0x294676818b1285 0x164272ec1db03ae 0x16462af856308c6))))) (q (q (q (q (w 0x1e4a72fc43d13c9 0x12bc4344e61995a 0x398e21e8a4d0d3e 0x155e01b85571699) (w 0x2d36425817d1209 0x1caa732c1950f25 0x270c42a472b8626 0x15045fa4e679712)) (q (w 0x9c414f86229cd3 0x39b6123865c9cd7 0x1e32503ca0705e9 0x13b4430478d90b6) (w 0x11b402a4e6f8ff2 0x11ca738c0e901de 0x30c6c542a5854a 0x11ce17789b08187))) (q (q (w 0xe20f3c1e71b5d 0x9746de40398852 0x1f7e21287de9363 0x367263ec60f18f9) (w 0x18443e64d8b84c2 0x19ae308866a8f9b 0x384a336c6110cd9 0x7fc6f04d9d844e)) (q (w 0x1660fb80589b5f 0x56a199c2630665 0x32ac316415b83f2 0x79e08481e68c5b) (w 0x1f7a342c4250d09 0xcac19947df88d2 0x2eae1078baa8667 0x13126dec1f71bad)))) (q (q (q (w 0x108c28a4dd789c6 0x20342dc87f88a2b 0xb8617088529bc3 0x11d2292c1810a49) (w 0x172c55f4e13885e 0x22240f888649ce7 0x180c2c08c9a9ceb 0x39de2e786048b03)) (q (w 0x2a0c4078df110f5 0x30762178c1c9507 0x26026f8c2a9074d 0xa644234e579cae) (w 0xa663518d0f1c96 0xef4423c17b0749 0x182605286089c97 0x140c6b58b1b14b5))) (q (q (w 0x35c451d8a5294b7 0x21e273cc1810b72 0x217273dc3951b92 0x365a73ec8811712) (w 0x5145364d97848e 0x37d470a887094db 0xbcc4b282f89c2b 0x16dc63f875692cb)) (q (w 0x39fe1fd888098ff 0x3592740c19911a5 0x89c6fb4e8389c2 0x1bd632f86f49bef) (w 0x3a1621a8a510859 0x101a099c1410265 0x2f1c3494d219a42 0x464113816e978f)))))))) (q (q (q (q (q (q (q (w 0x72c1f180109d0f 0x1340278c5315e6 0x355c4384e898232 0x37be1638dee9aaf) (w 0x2102745c227038d 0x355e6ab820f0406 0x3a3648c820310e9 0x2202747c5db0b55)) (q (w 0x1e02748c9250406 0x287a749c8990406 0x11dc5d7407980f2 0x2b6416f8e44943f) (w 0x3a5656784ce975f 0x3a5e49685c71099 0xf9a4e4c9c90f75 0x124c2674e9986be))) (q (q (w 0x213410688049d37 0x80c49147298e52 0x13fc7014e9d90fe 0x3a7e2438b249c07) (w 0x3a86248845316a9 0x3a8e32c87a10591 0x135267ec00919f9 0x6945f64ea580e6)) (q (w 0x15d46f14bed801a 0x27862b989e09d4f 0x144a754c54302e1 0x185c34d4eab8fbe) (w 0x51457f4ead8c2a 0x123c0d285ac95ff 0x33e41258d0e834b 0x2b6a46dc43d11b6)))) (q (q (q (w 0x392c4804adb8a4e 0x189a757c87510a2 0x3ace21c8eb19b0e 0x125c2d34eb58c66) (w 0x11ac7584eb796de 0x3aee29081aa9d73 0x33fe006810919fd 0x2c6a5f6c49317d9)) (q (w 0x4a46004ebd8912 0x15cc4c8842c9803 0x12b44224ebf8aea 0x369459c4ec1949a) (w 0x15b452b85329b4b 0x3b160f786069d87 0x15726cbc2591b2d 0x92c6cb455d8876))) (q (q (w 0x321e0cf8c869b2f 0x3ac07882e50121 0x3b1e1e38af88123 0x317a0f2c1e51b11) (w 0x385c47b4ec9885e 0x333a765c8e71002 0x3ab45d94ccf8c62 0x188c1498abc9767)) (q (w 0x180a766cdcd0c62 0x8843014ecf8aee 0x3b4661086028443 0x3b4e13383fd1a01) (w 0x126a76ac4610ab5 0x26342164ed78956 0x3b6e32f8c409db3 0x1df276ec7090805))))) (q (q (q (q (w 0x41c092477d89de 0x23dc45c88e09dbf 0x14fc6284ee191f6 0x5d41b081269dc7) (w 0xbc2b0412782e2 0x7d43fc40338066 0x62c2cd47f983fe 0x3b9e4e18b611dcb)) (q (w 0x84c4198dc710f5 0x371e74689448427 0x3a364be8203124d 0x2022774c2031239) (w 0x3bae4a28919042e 0x220a774cee910f1 0xc443e34e8d9d1a 0x20a40f888708f8f))) (q (q (w 0x7ec40d4eed909a 0x6041de85fa9ddf 0x202c17b45fb88f6 0x17ee15985fa9de3) (w 0x259a779cb6114a5 0x18f45ce4ee99dd2 0x2ce66f18b38973b 0x1962777c1f51ddd)) (q (w 0x1c5c3df4ef58592 0x250c27089708e2f 0x259c088887a9def 0x80c5cb8be09df3) (w 0x2f862848606972f 0x142477dc2350c0d 0x27e621d89f89dfb 0x247c42b81f510f5)))) (q (q (q (w 0x4d40b84d579aae 0x19c46344eff8232 0x386651c8e1898d3 0x293a5f0c23917c1) (w 0x27dc4944f018ae6 0x2074103884093ef 0x24b2776ceed1dde 0x3772777c86503ea)) (q (w 0x138c5f44a35946a 0x3bce77981d897d3 0x1e42781c5770c0d 0x9dc314426d84da) (w 0x28d457c42778886 0xd5416c87448f23 0x28ac4af8ddd0c1e 0x257e12083110e4e))) (q (q (w 0x29c2515c20117d1 0x2eea51ac4b9095a 0xbd25f4c53f0a8a 0x88c3034f059a82) (w 0x82c3fd4f078a12 0x80c4434f099082 0x80c4364f0b9302 0x18f434d4f0d91da)) (q (w 0x3c463158bda9e1f 0x35da3fcc7f91e11 0x31825f4cbbb17d2 0x221a6cfcc211b3e) (w 0x19fc5864e579cae 0x2c365138e070c62 0x3a7a5f4cb2f17d1 0x15d427d85f31d5a)))))) (q (q (q (q (q (w 0x19d43d0869e8be7 0x3c260fc88049d3f 0x2faa789cb2f0bfd 0x270c1ef47a78f4e) (w 0xfb447443df83ae 0x3c5604c81da97d7 0x293278bc09703b5 0x11fc46d4f19890e)) (q (w 0x2c0c52684f3015a 0x33f60178cfc9e37 0x131a78ec3c70dc1 0xd8c3624f1f983a) (w 0x722790cbd515d2 0x173c5834f238102 0x367e2e88d9e9e4b 0x3c9e2b385690f09))) (q (q (w 0x3752794c3630735 0x39c2795c47b0566 0x3572796c30500d2 0x26f463d4f2f8a02) (w 0xfe40024f3193f6 0x1dc279acddd1e67 0x26f40ec446f88de 0x135279bc17b1a06)) (q (w 0x51454b4f39815a 0x3b4044823c952f 0x17dc25386909e77 0x3cf627387af0fa6) (w 0x1ffa5ffc14b17fd 0x1ffe36c86d50c76 0xd7279fc0a5098d 0xd7636a837507e6)))) (q (q (q (w 0x3d0626d85b50bed 0x1afa7a1c4ed019d 0x5ec0ec4f458b72 0x3d2609587049e8f) (w 0x275a723ce4703b5 0xbca4ebc82f09c2 0x5c1464f4b8506 0x8c1418ac0802f)) (q (w 0xbdc17a80f900c6 0x1cf452f81db03b2 0x149c5c8428d86aa 0x8c03187049583) (w 0x76417b82f501f2 0x2944dd89d1105e 0x337e33f8cde9e9b 0x322279dcf3b01e1))) (q (q (w 0x9c61388635070e 0x2dea1c3c6bb17a9 0x289a644cbf705ce 0x2e1c4d64f4f8cea) (w 0xa3c63e4f518566 0x1d167a587449ea7 0x1de4204828d080d 0x1194521835c851b)) (q (w 0xe2c2b0855f0db2 0x26d40bb4a438afa 0x26d40794f4b8392 0x38c0e84f5582e2) (w 0x388e2f28e229eaf 0x3d66040818f0391 0x1527adc6770cb1 0x2943f34f5d88e2))))) (q (q (q (q (w 0x17e453b84c69ebf 0xebc37a4f6189c2 0x1de4550840712ae 0xc442fc87bb0f6a) (w 0xf1c6ee46f589c2 0x3d6e2448f5a9ec7 0x3d96234846316a9 0x135a4dcc3131371)) (q (w 0x9d43144f679566 0x3da627d8c8884eb 0x1b547b5c35f0de1 0xba40794f6d8d7a) (w 0x2d842cf4f6f85c6 0x18c46508bd49ee3 0x3dd625684989ee7 0x17727bbc3fd0009))) (q (q (w 0x104e1cd841304c2 0x2b3c2168bf71769 0x18ec60545dd94ba 0x1a7c5bd86a10cfa) (w 0x2efc36c4bb59c7e 0x196417d8a269817 0xe9a17dc2670c16 0x233a7bcc2d905a2)) (q (w 0xfec47b4f7b8bc2 0x179411786029efb 0x3e0679988e29eff 0xf6a7c1c0a51e65) (w 0x9ea7c2c2231e0e 0xff46da83fb052a 0x36d623584610c4e 0x3e1e2f2821d0c05)))) (q (q (q (w 0x1bb21edca2f07b5 0x35dc2944f898d2a 0x2fdc30c8abe9aef 0xbc617880049f17) (w 0x173c52785fd1809 0x301661784c48bfb 0x1f9a34ac6bb0d29 0x169c679847702f2)) (q (w 0x22f633f88bc985f 0x2f2e5e58a0f04cd 0x3e360c58f7113f5 0x3e2e5ea83871f15) (w 0x1e6c2ff84d90989 0x76477987390b62 0x36142fb4f8f88f6 0x232c55787771452))) (q (q (w 0x20244a28eeb063a 0x1dac7c58a2709b2 0x371433f8c890666 0x1af45e583871232) (w 0x232e574837717aa 0x2c33e8161115d 0x2fdc6d08011001e 0x1af44658acf1912)) (q (w 0x2f541c38bcb0c32 0x2efc35e8dd2915f 0x1a6c36c86d10cfe 0x18f433f8dd29197) (w 0x18f46e94bbf9196 0x3b8c1cd4d859196 0x10b435d86d50dee 0x134c604848b07f6))))))) (q (q (q (q (q (q (w 0x2a3450b4c098176 0xa5c1ba81291102 0x2c1403d809307e6 0x12fc6298a4f1402) (w 0x1aec365842d0916 0x1b2c1c786d48d97 0xb94195830511e6 0x1a7c16e831d04fa)) (q (w 0x361466f82591812 0x232c31d863d177e 0x33ba12cc9251d5a 0x1aec21683fb095a) (w 0x18ec75686ef0de6 0xcac12c88f3001a 0x361466f831d1196 0x2ec212ccbbf0d3e))) (q (q (w 0x1bcc35d842d095a 0x232c31d8ead0dde 0x2efc6c28cdf04b2 0x1b541c088f284b3) (w 0x96612c827d8d7a 0x38021c7c9e70de1 0x22bc12c46cb8176 0x28a42fb897a84b3)) (q (w 0x280449284050eee 0x13fc27d84d9075e 0x2b3a465c8af04b2 0xc146558bbf9696) (w 0x13ec5008d55080e 0x2efa604c3af09fe 0x1eec3bc8c0904c6 0x13fc50084d90bee)))) (q (q (q (w 0x25e45df4c0989f6 0x13ec46583771812 0x1a5456748cb84b2 0x232c27b8a670bda) (w 0x35ec567469584b2 0x1a5612c869504be 0xf7e73383df1209 0x9f6457827d0d29)) (q (w 0x3e2430cc6191c69 0x96612c827d0b62 0x17b213ec3fb11e5 0x9f412c46958ce2) (w 0x12ac5f748cb915e 0x22bc4a54bbf8caa 0x16c42fb48af9196 0x30261888c3a97df))) (q (q (w 0x2f465e884610c41 0x7a66fc3f50009 0x2fac48d401f97d6 0x178c5a344838906) (w 0x1a14610858097d7 0x1a162db85f48b03 0x1b3636683630739 0x1a82657c0d5195d)) (q (w 0x4640e44cef8c6a 0x35161af8d449af7 0xcda6c2c61b0da1 0x1b62700c25d04c2) (w 0x305271ac6d11e52 0x305618889f3014a 0xa4422e853505b5 0x1d7c34885f7019a))))) (q (q (q (q (w 0x13b479e8f4316a2 0x1f4c3ae8a290e42 0xa4618982f713a2 0x17da16dc5b71ae1) (w 0x161c77e4e6789da 0x3bae2408a4f1dc7 0x167277ec4e10bf1 0x984295459d8b72)) (q (w 0x160611585808a57 0x167a765cecb11c5 0x2cbc3014f2988f6 0x301604c8c049e7b) (w 0x1ed22cec1810b39 0x3e2606685f90e3e 0x16aa2b9c5731d85 0x2fa2435c5a710d6))) (q (q (w 0x1425f4cbc50aea 0xa5406b802702da 0x1b6423a862709aa 0x161431b84370c0e) (w 0x1b0c23d8c04804f 0x14640a899f129e 0x1e1a06bc1f50fb1 0x383a0b6c1450296)) (q (w 0x62c488458594d2 0x37d448f47d992e2 0x3b0e18882f29beb 0x22ba7c8ca411c95) (w 0x11a428c4f93976e 0x107432589389f2b 0x19cc2ee464b8832 0x1c2638489568bbb)))) (q (q (q (w 0x3e5e37982df0cad 0x62c5be8a1f1925 0x1254163865c943f 0x279c46287d696fb) (w 0x76227bc4f7159e 0x231604b84ed12aa 0x1d224aac49115ad 0x1c246ee47498212)) (q (w 0x2b5e1138d748e13 0x26da6bacaf50a1d 0x10844fc4f998922 0x37561548dd493f3) (w 0x4ca7cdc097140d 0x11c45874133827a 0x121209ec16f02e6 0xc1429d4b0f89ba))) (q (q (w 0x3e760c981c68a77 0x1b62073c0e71ead 0x2c9e36986bb164e 0x3c5a7abc0a50991) (w 0x8cc0794f1783fe 0xc644e087a48467 0x15d4704814e9f3f 0x3c162398f049c13)) (q (w 0x20cc43d81fb1be9 0xc445804df59c2a 0x2e6c11782a69603 0x29643f742a79842) (w 0xf545fe4a598356 0x29242034bfd8bc2 0x364436a4e159252 0x15fc5a54fa18ea6)))))) (q (q (q (q (q (w 0x2d2e70486d48aff 0x3d5a501ca0310f5 0x25e2704c82f14fe 0x360c4bf4e9d9d3a) (w 0x347c5814d838d86 0x20c7384d1f9a1e 0xb1432b4083800e 0x3e8e23d87e4858b)) (q (w 0x17ec42b4fa592fa 0x259c4be8983128a 0x122fdcaa5120e 0x13942634f5f9ebe) (w 0x115e22b8f529f4f 0x1b624ecc09313b1 0x163a7d4c38b0b12 0x2dec2a38a9f157e))) (q (q (w 0x151e6558e0715d2 0x113622684510d19 0x163e01780bd1121 0x1a3626b84ab09a9) (w 0x25fc4d58a9310f5 0x2a7e7c88b889357 0x293a7c8c17b1f35 0x292c73b860511ba)) (q (w 0x1d5a73bc4fb1d5a 0xe94355cee50d56 0x1cd451f8a790fd6 0x1d5e2db89fb0316) (w 0xe3a3cbc5d70f2d 0x33ca1c7c4230d76 0x2dba679c4230a42 0x232a7cdc5030a42)))) (q (q (q (w 0xb82465c4c108fe 0x3ce454242e18c2e 0x3eb61888de89f57 0x20127d7ce8f1aad) (w 0x1fe4426887103e6 0xe621380389f63 0x22ba75fc56d1d7d 0x13d40134fb38652)) (q (w 0x233e2eb88ce804f 0x9c257fc00915fd 0x86c7ac42718662 0x2fae1178bea9eb3) (w 0x3ada1c7c42b071d 0x8d42c24a87950e 0x20e12d8082846b 0x1a1a2c2c42b19e5))) (q (q (w 0x378c66946879d5a 0x17b653385ec99a7 0x33fa679c1d31cb9 0x90c65f4cff8216) (w 0x39760fa8f36997f 0x3eaa75bc3291f25 0x19f43794f37800e 0x35d62118d749f27)) (q (w 0x369260fcde3183d 0xb447a84da59bc6 0x231618988c49ea3 0x27e24afc95f1d85) (w 0x98458649f9884a 0x15ce2ba8572961b 0x290a6bac4271ae9 0x27040ec4a438282))))) (q (q (q (q (w 0x124e0c097061e 0x28a477e4fab814a 0xf541e88da09f6b 0x1c72f8cf887a3) (w 0x34046878031087a 0x26dc2d284d29f6f 0x8c611886028b4b 0x1ace2cf86b31b35)) (q (w 0x167c2cc81791bc9 0x3ee63308cc29bcb 0x259c6e7818b1809 0x28dc4254c058982) (w 0x164c2d885c70b5a 0x3016602880e9b9f 0x3eee037807308a5 0x7620abc1570365))) (q (q (w 0x166a0d9c59b16c2 0x35f434d4b618a36 0x34fc3398bbf0d3e 0x6a403481d0977f) (w 0x35340e541a9835a 0x166e70c859a9a7f 0x201440c8a2d1019 0x62c480480d9006)) (q (w 0x3ca26a6c8751286 0x2d340ec4d7d8316 0x27444ff4b4d9b96 0x386603781ac9b97) (w 0x25144be8c05120d 0x268c4ba4c0590f6 0x3c2e785892a9347 0x255a5dfcbbf1845)))) (q (q (q (w 0x25127dec1110e66 0x3e9643d89671f4a 0x21ec4a28c1512fd 0x35042398a069f7f) (w 0x203c361880c9f83 0x20362dc8b968d87 0x21c444283190ff5 0x3f0e09a8e86972f)) (q (w 0x3bfa7e2c2271dfd 0xaa45034fc7939e 0x377e6ef887a9f93 0x253a7e5c5b712a5) (w 0x44a7e6c885014a 0xf1c48a4fcf826a 0x72a545ca8b1096 0x3f2c4a141a98352))) (q (q (w 0x1a3c2708e409f97 0xedc6084e418d26 0x1954170865c9823 0x3a062498e8085c3) (w 0x328401381b70bfd 0x18c427d80391ee6 0x16dc3eb892c804f 0x19dc23f41b78b62)) (q (w 0x14f403a8c970cb2 0x328624b85a70b5a 0x1bcc641cc830cb1 0x32842468f738cee) (w 0x26d44d74ca18bae 0x82c40749af8a8a 0x1ca63948857123e 0x3f4649484e11231))))))))) (q (q (q (q (q (q (q (q (w 0x3c3a7e9c4e11221 0x87c0b84f0f8ce6 0x1de46ee421f808e 0x137c6f64fd58f76) (w 0x32fa7ebc5f50bf2 0xe941d18063059a 0xb5622a82d4859b 0x10d45678ea51621)) (q (w 0x314c7c9842c9d4b 0x3f660cd80e49f27 0xa9e7198509054d 0x35d27cec1191f39) (w 0xce458d8d6b0a1a 0x13f419c4d759736 0x3c4a5cdcd751736 0x26bc66a4f138be6))) (q (q (w 0x15d443b4fdb8c62 0x157c30f835c9fbb 0x3f7e0a0838b0ac2 0x28e43f585971b29) (w 0x3cd43b887730ec6 0x334c43b8fdf1dda 0x21e47ed88851fba 0xfb443883c7165e)) (q (w 0x293c4448c211082 0x383a6cac88710fe 0x7bc3fc8eed0b12 0x22046ca886c8ff3) (w 0x18ac01d8e129b2b 0x1e6c70b80cf1f4e 0xc642728aa10e3e 0x5d41b081708077)))) (q (q (q (w 0x5f41ca884a86c3 0x24621cacdc9120a 0x253238fc851076a 0x1e944004dc98566) (w 0x7fc7cf4e0f91ce 0x238c0ff88009c27 0x43408281c89f3f 0x2d0c4754105852e)) (q (w 0x20540ff828c821b 0x22dc4c5893b08e6 0x7d44304b439252 0x3b743484fdd910a) (w 0x3f8618886909dbb 0xb9617280eb0675 0x2c6a7f1c5650d09 0x1cc46d40398072))) (q (q (w 0x2c6e3f68a4d09aa 0x17d27b5c3631ed5 0x101c20285f705aa 0x26ec39687710f5e) (w 0x3e5a16ac3b50e6a 0x12d45bd4f978cf2 0x109c2ee4fe5944e 0x247c1f688ec8bbb)) (q (w 0x21ec18980971cba 0x269a7f3c97f10ae 0x26ec27687af1a96 0x25c0bd8f47170a) (w 0x21c41f6886c9fd3 0x36dc4448bdd1fd7 0x1c527f4c0cb1fd2 0x1fc17b81db01fa))))) (q (q (q (q (w 0x2e1452f873d00b6 0x1eec33486671f12 0x2d44189888b012e 0x2104432884f1086) (w 0x3f9c7f488611cde 0x1f3202dc0cb1506 0x24ec29b84e908aa 0x303437085f70556)) (q (w 0x171c55683a71cce 0x1fac51f817b077a 0x3d1c4dd87af0e6a 0x116433640fd812e) (w 0x1a4c4ff8f790b82 0x13b418988c51cce 0x1ebc07e893f134e 0x26ec51f8aa10eb6))) (q (q (w 0x5ec7a387350e72 0x1afc7f540fd812e 0x222444285c709da 0x3f606580fd1b6e) (w 0x640118e050e21 0xbdc0ed81d91e86 0x297c39e872302b6 0x18ba22ac0970626)) (q (w 0x1f04143829104a6 0x399c34984591bd6 0x25c22a87bb0fba 0x213c42c88430626) (w 0x2184737884110ca 0x2a0c7f3805b01fa 0x27bc349405b8196 0x241a065c45908b6)))) (q (q (q (w 0x215c43d891f1cba 0x94e0ff89c081fb 0xa463528f650859 0x2cba22ac769074d) (w 0x311c611445b9dc6 0xa4c6e644e98ce2 0x204229bcd2f144e 0x29404d88811e0e)) (q (w 0x7641f98a9a8e23 0x1dc44dd88f30e2b 0x7bc42e899d1ec6 0x22044c38b250c0e) (w 0x19d406e8a7a8ed3 0x18ec52e8d890d42 0xbbc3b489991766 0x2c940d586070802))) (q (q (w 0x1e444cc4769930e 0x26746c489971a5a 0x173c0f28bb28f83 0x2c942e581ab0c0e) (w 0x7944cb47cd8b9a 0x1da43e689990f22 0x181c0f787c10126 0x2cbc2e585b10356)) (q (w 0xf1c4c385cd164a 0x174442e85cf133a 0x88c38a888083cb 0x26ec01d88f31022) (w 0x7bc7b187710eea 0x1c4442e899d0c0e 0x2cfa01dc987164a 0x173c2e5803b08d6)))))) (q (q (q (q (q (w 0x2c940f2894b0ba2 0xee4c38b2f0b9a 0x1fac372865f1a79 0xddc35b84050ee6) (w 0x18ec0f786d90da2 0xec4cc8e73145e 0x267442e8b25078e 0x173c2e885cd165e)) (q (w 0x1e2a01dc5b1130e 0x1664010805f0a3e 0x28e46b384c314a6 0x1972010c47b14ea) (w 0x21b202fc6551676 0x125462e41e59f3e 0x130e34a8a0c88d7 0x1666057813703d9))) (q (q (w 0x20409283650399 0x25c1464365801a 0x22c44c285cb861e 0xfa2372c811126e) (w 0xfcc00f47119ede 0x2434327899c8e2b 0x1da649b898512f6 0x4123c8c63111b1)) (q (w 0x12dc1ba82c904c2 0xa8c2be823f065a 0x14846488575085a 0x31d465989bf0e2a) (w 0x2cc05f80c1005e 0x2b5475083f316aa 0x9e41f6800704ce 0x1e4431b88230882)))) (q (q (q (w 0x3452060c8d90c2a 0x41641180071ca6 0xfb4220c3fb1be9 0x30408287148f23) (w 0x1c542ba8bfe8183 0x1f060178ac8820b 0x2ec423f84870ea5 0x1c545ff814b163e)) (q (w 0x27223e6c0091d5a 0x32ac3c885f906ee 0x15f44918979153a 0xfb45ff856508fe) (w 0x1f3427884d9020a 0x1b9473f47cd8e2a 0x1f344ed85f90f76 0x2ffc00f46e58182))) (q (q (w 0x1b961f986e50aca 0x261c23f89e90679 0x52c21f8d051a2a 0x1b9405980c117fe) (w 0xbb2059c0c112ba 0xbb62048405060a 0x1408280b312f5 0x2492059c0c107f2)) (q (w 0x2ce05983ed0182 0x1e4438a857d17fd 0x2d5a059c1050166 0xc445e340c186fe) (w 0x1bc45b683e6820b 0x3a842348eb8867b 0x2c0c21e8a4d00de 0x296c303443f8922))))) (q (q (q (q (w 0x7d442d46e59bc6 0x180c52d8d951246 0x3ec40f78ee30c0e 0x1c566ab8eed0aee) (w 0x1e461f68eed0282 0x122c042807900f5 0x355a03cc0ad160a 0x1ee7d88eed046a)) (q (w 0x3b8c79e423587da 0x1f3633a86588917 0x189a421c3f31515 0x1df43024859887a) (w 0x63c05481ec8efb 0x13645e28d8290b7 0xa1e14382f6918b 0x34ba46cc3130d26))) (q (q (w 0xea2491cda31b42 0x1a34216493f8552 0x276e2ba86069393 0x2eea31ec63d1815) (w 0x86c42d49ef9daa 0x1eb43278898945f 0x29143c3877f0ede 0x1eb668e8fb68eff)) (q (w 0x272621e8d1d1391 0x25252ecd850ab5 0x8bc5cd403d807a 0x180c5b18b24812b) (w 0x1c4e37e871294f7 0x389c2e68e2f165d 0x1f8e4aa87e28b9b 0x2f9a54ec1c102ed)))) (q (q (q (w 0x16bc2d584770b62 0x1ebc5f785a69593 0x7643f289bb08ee 0x5a564cac902f2) (w 0xd641e280f90312 0x101c0ed81d9019e 0x1cf439187eb155e 0x17dc3dd87b10ef2)) (q (w 0x5e04b830f0b6e 0x392c1e2ca411e8d 0x2cee6348694963f 0x2d5e644863117a1) (w 0x38fa5b1cf491e4d 0x2647984b3b9676 0x2e6e2778ba696db 0x231a11bc2371a75))) (q (q (w 0xfa2463c3ed07f2 0xfac4134bb18ed6 0x15d441e4bb39052 0x2fbe2118ea497cf) (w 0x3c5441482251039 0x7bc3bc873d16e2 0x302e1fd8824844b 0x13ec58dc43d1635)) (q (w 0x17fc66a883c981b 0x308e5f38839106e 0x1fcc1de83c71765 0x209a112c5bd044a) (w 0x20745b68daf19be 0x206c118821d1052 0x20e4606882d044a 0x20fc611850d0fee))))))) (q (q (q (q (q (q (w 0x4a45f3860303de 0x3c841bb86b716d6 0x20f45748bd519aa 0x8965f38839106e) (w 0x2eb454387491041 0x20c459785210abe 0x20dc55f8be7044a 0x89661185010a0e)) (q (w 0x157c5d681091041 0x14042908585150e 0x20dc2e785ff0dce 0x20f2280c22517ce) (w 0x318452786e7070e 0x20e45f38225106e 0x172c79942258a02 0x3bb46cf86028a03))) (q (q (w 0x302c5f3883703de 0x1841a289028a0f 0x392c3f9c3a7003a 0x20860bd8b891e8e) (w 0x2cfc3688e691659 0xc6426c88b90c56 0x2546cf87f70bfe 0x26ec3b188211036)) (q (w 0x20fc1db8f350ee2 0x2f9c41b882b103e 0x207441482251076 0x141c41e88251816) (w 0xc6457148219072 0x240e41482251076 0x136448185010fb9 0x17941f287f70bfe)))) (q (q (q (w 0x20d4415881f012a 0x302c40e8829106e 0x2f947148dc10a0e 0x1fcc1d2450197ce) (w 0x26ec3b18b891e8e 0xed40bd8f350ee2 0x141c41085011036 0x207c4128839107a)) (q (w 0x20a4112883b1056 0x8964138c0b103a 0x89611283f31049 0x3cca280c5cb19bd) (w 0x3c7c78a45078622 0x3c9428947f38132 0x209240dc4b31d56 0x299240fc22507da))) (q (q (w 0xd92410c5b30b6a 0xd960c78f590a92 0x1526400809911cd 0x20ae40b809912a1) (w 0x20d643a8b851289 0xf6e1ed8f01193d 0x16aa481c1f31f21 0x2da47a34ae38b9e)) (q (w 0x2db627d84d2965b 0x29ea466c8cd0c45 0x102e11c88d50816 0xe9246ac3e11c45) (w 0x37521dcc3b90686 0x29ee32a865708ee 0x188426a86991b19 0x2f9e3c888e29767))))) (q (q (q (q (w 0x16242454c0b9236 0x198461987988917 0x7ec3fb45899ace 0x7fc40e47f78ff6) (w 0xe923fbc7f70422 0x1d5a611c18b076e 0x7dc7dc4c47876e 0x124c6598e5498d3)) (q (w 0x2df65be87e298eb 0x244222dc45b0901 0x3f7c50a49f793ee 0xe2c521857d1a0b) (w 0x1ace23d86b29a2b 0x29d401084511ac9 0x17dc33087af0f6e 0x23ac47b88f511f6))) (q (q (w 0x239444788ed11ce 0x34b632f86e28f6f 0x2bf60ce852715f9 0x10423d3c7a70fa1) (w 0x99437986f10cfa 0x1f4635486de8823 0x1a4269dc51b1af9 0x2776442887b13ba)) (q (w 0x40e08181ad0399 0x6b634884570d1d 0x2f7a22bc4eb1b59 0x13843ed4bdf8d06) (w 0x23dc74188e68fb7 0x24fc32c4d8591ea 0x388452986b111ea 0x16c42eb88eb0302)))) (q (q (q (w 0x196249fc4ad0972 0x320447a86a91962 0x24fc47d83bd1f72 0x28e447b88e709c2) (w 0x1ebc5fb8a4d0e1a 0x8242fa88f30f76 0x209425c84ad11da 0x23e42be847f0aea)) (q (w 0x26d42b285b111c2 0x238a49fc84911e2 0x147b18cb187d6 0x32c26c6ca351b13) (w 0x23dc6c688f51d8e 0x26d447d88f317ee 0x1de4478847f0972 0x17d43d887eb0f76))) (q (q (w 0x21242be88250412 0x15d447685650b62 0x1c9c1788d9a9b1b 0x21b422886ad07fa) (w 0x11ec5c08021196a 0x223c47a8d8508fa 0x1f1451c8a7511ca 0x13842b285f50f5e)) (q (w 0x32c2010c8f711ce 0x3114154828112be 0x28d41608659000a 0x293447b88e70042) (w 0x30fc47588f317ee 0x1de452f8d8d0bae 0x23b410485f50f76 0x15d441284b9095a)))))) (q (q (q (q (q (w 0x15942d8857d08fe 0x23e442488f1136a 0x171c65e88f28503 0x188447942c1878e) (w 0x1bc41df86c90aa6 0x11fc1d582670de6 0x293447942f191e2 0x23dc37a88e70e4f)) (q (w 0x19f425a84af0dd2 0x110c13986268dd3 0x1bb436488f304e7 0xbc41ea8c450dd2) (w 0x69444883eb11c6 0x23b4002856515b6 0x23c423f83530aea 0xf567f288f685e3))) (q (q (w 0x238c5a78ddd060a 0x1eec3bc83af079a 0x293401043cd8bea 0x19dc33e84b5095e) (w 0x16e447983cd0de6 0xa042b282f111d6 0x23c423f83f5000a 0x20942ba88ed0412)) (q (w 0x238a010c8490afa 0xb047f282818052 0x23cc478847f11ee 0x23b4104802111f6) (w 0x21242be88250aea 0x352c3dd87791b12 0x23b4104802111f6 0x15942be8575104a)))) (q (q (q (w 0x8647c83f51092 0x99c33e853711e5 0x239a178c8fb11f2 0x5e45148a511dfa) (w 0x30ac504877711d6 0xbc447b83111bba 0x21241da8565041e 0x8419788fb11c2)) (q (w 0x15d447c42f1800a 0xbc4374c8ed079b 0x10842ba853285e3 0x60456f4533884e) (w 0x3bf465b88eb1452 0x239c23b848d11ee 0x3d6c32c832d141a 0x1bb41f382df0d92))) (q (q (w 0x10042b28add0de6 0xed410788f90cee 0xf5237ac8e11092 0x312447983050622) (w 0x23b447c86f50b62 0x23c400282f10a66 0x238442483b50aca 0x24fa178c8fb0042)) (q (w 0x203443646f58042 0x11dc24683fd11d6 0x2b7437983e719c6 0x8447085650dea) (w 0x14cc47686770802 0x3152299c84911e2 0x1bd633e86f30ed6 0x239c07487b91001))))) (q (q (q (q (w 0x1b2431186a30602 0x1bb462282e305d2 0x36042b28add0de6 0x1882174c3fd10da) (w 0x29342a988e71e22 0x197c25a84af077e 0x5ec37a88f705d2 0x3604436823d00aa)) (q (w 0x23ac47983fd04ee 0x23842b285b10b72 0x14cc13384210802 0x15f4424820f0be2) (w 0x3762174c02111f2 0x1014625817b02ae 0x1eec3bc873d0e62 0x15f441282e90bea))) (q (q (w 0xed42b2820f11f2 0x1ba401088e11092 0x23e20abc8fb05e2 0xbc647882e988fe) (w 0xc5457c817f197d 0x1fac1d183a50622 0x1ae435488f70e1a 0xa2416087bb0f62)) (q (w 0x2f7447c8d4b1902 0x23bc10785c71756 0x238442483b50aca 0x1ba417881570042) (w 0x5fe2108e5082af 0x1f143d18ae50c99 0x5e44ef86f28583 0x1abc1d183a9075e)))) (q (q (q (w 0x1eec3d7870d0582 0x1eb419788e71dfa 0x23c44f383ef000a 0x23d447988e10aca) (w 0x331c6a542c184ce 0x159416088fb077a 0x55c471802111c2 0x21241e688ed0412)) (q (w 0x15e42b788f108fe 0x3b32160c8f511f2 0xbc61948fe50646 0x397c68783010f59) (w 0xb044758e7911ce 0x23d413382f111ee 0x23b4104802111c2 0x23c423f8849079a))) (q (q (w 0x55c47188f90ade 0x2f5c2ce42c191e6 0x1ebc3868a390752 0x16e435885f50f76) (w 0x23aa0c0c1810a4a 0x19dc1f781811942 0x238c01088e10aca 0xf34476820902ae)) (q (w 0x23c447c847f1092 0x392c64a41818582 0x1eec640870d0d52 0x23ec1de8d4b0b8e) (w 0x21242b282090302 0x55c471802111c2 0x3252010c3cd11da 0x15f447c415783ee)))))))) (q (q (q (q (q (q (q (w 0x8601088250303 0x2002160cb49192d 0x8447442f19dd6 0xa601484148043) (w 0xc0647c857511d1 0x12c408382e90a59 0x66c47881cd0396 0x11fa174c53d0042)) (q (w 0x3b7c0e488f90962 0x35cc29e82e9079e 0x840cd88f11b56 0x32cc2bc88f885d3) (w 0x8447888e905d2 0x35ea1d1c18105d3 0x1764469852d0962 0x33442c58583162a))) (q (q (w 0x66c17483a311f2 0x23a20cdc02111e2 0x12f462141818302 0x15bc2f486f306a6) (w 0x23c447c83d708fe 0x2002174c8e90042 0x239444788ef0a02 0x22421a9c3eb11c6)) (q (w 0x5e40cb81d71802 0x1d4c1a9808b039a 0x1cf4479802113da 0x23e423f86850f76) (w 0x15940cd88eb11f6 0xd4e478830111da 0x33453886c711c5 0x23143db85491362)))) (q (q (q (w 0x2fdc5268801188a 0x12f425b808b011e 0xd4c621807d0962 0x1c8c47985b70042) (w 0x23c423f86850f76 0xba447d88f90ade 0x209447481fd0aca 0xc04476819b11d6)) (q (w 0x37746d3800480fb 0x32f465a88f708ee 0x31fc37188e30d4e 0x23cc2db83af0796) (w 0x1fac3dd877911f2 0x189a047c6850f62 0xc144008269199a 0xbd44dc82f9085e))) (q (q (w 0x1415480a51e7e 0x13843db8a710cb2 0x3f6c52688f711ce 0x26d425c84ad0976) (w 0x11fc2bc808f00fa 0x23cc47c8a5f14ea 0x16dc34287bb0f5e 0x7f447482e911f6)) (q (w 0x66c4758181104a 0x23b4010856511e2 0x158a03ec86d0602 0x1524094851b1992) (w 0x27ec4e18ee50126 0x12b425d88eb149a 0x28e42be847f0bb2 0x1eec3d7801f0e7a))))) (q (q (q (q (w 0x23b401085650bea 0x1f4470886d0602 0x1f647889b50b62 0x209447183970051) (w 0x23ca047c1fd0406 0x134119407d80fa 0x7141ec8ccb01c2 0x23c41288e31002)) (q (w 0x1f40fe82030402 0x21b418088ed0042 0x1f647c88f1136a 0x606182831507a9) (w 0x2ad42c48659132d 0x239c469889111d6 0x27a42558ceb005e 0x3a421684d9096a))) (q (q (w 0x6ec0df81230466 0x18fc39786b70202 0x2d640ba817715da 0x23ec0268ac50db2) (w 0xc9c1f083d91996 0xfbc43681f71092 0xe5c20a83f1075e 0x23b2080c1ef11e2)) (q (w 0x314c52788490412 0x85463b419b91e2 0x8478341c583fa 0x8140f8880110da) (w 0x71447685e51092 0x23b20cdc8250336 0x83c105823385e2 0x7cc11942e991e2)))) (q (q (q (w 0x238c64a88f103ee 0xba60cd823385d2 0x21242f28c8511d9 0x27e444842f185d2) (w 0x4ec2bd8fc510b6 0x20409c4327809e 0x23a21a9c1ed01d6 0xc9e4788c53064e)) (q (w 0xf84047c08f11f1 0xe8e4368f0d11c6 0x23b41788801064e 0x66c17488490bca) (w 0x7bc1d1419b83de 0xba64788eeb11da 0x2bc1ab8d7b1121 0x23a206ac0d50152))) (q (q (w 0xc9e0f682f18276 0x2bdc0ba43a381aa 0x4e41fe864119b2 0x1a041d1818f0376) (w 0xe8e1f888f10246 0x4e4622829b02dd 0x7447ac83e307ca 0xe8e06a80e90746)) (q (w 0x6e40de8641043d 0x20409c81ed06ae 0x35647880d50746 0x5bc378829b0d99) (w 0x6e40de8139043e 0x3ac1a9808106ae 0x35606a83f101e2 0x3a1c622839911f1)))))) (q (q (q (q (q (w 0xd5c4488af31782 0x35405480af0272 0x2bcc5e08c4481ab 0x354023804d06ae) (w 0x3560cd81ef05d2 0x35606a82331091 0x21b447680211f09 0x23c442481f10412)) (q (w 0x3dfa104c0d5104a 0x238c10a88ed0602 0x82406a882507e2 0x23b446a88e2843f) (w 0x87c43681fd03f6 0x23c406a88250412 0x5ac6b440d583de 0x23b4301802916fe))) (q (q (w 0x7e410083e1104a 0x7bc478886d03ca 0x7ee06a88010336 0xc047c3420987e2) (w 0x824471821711da 0x7ee06a880103f6 0x21b447680210441 0x8140f9820d104a)) (q (w 0x35440081fb1092 0x55c47640d58336 0x119c47c41579092 0xe5c47c419b83de) (w 0x181c6b5819b03f7 0x23a40f788f10aee 0x7c441281f31002 0xfc4436884902ae)))) (q (q (q (w 0x14fc62888e882af 0x116c2408a690bde 0x7d44368207104a 0x82c40081ef01aa) (w 0x55c471820f11da 0x4f20abc8f11092 0x180209ec4270a9a 0xa020cdcb7f153a)) (q (w 0x7bc0b781391e1a 0xd4c78688e283e3 0x7c409081b901c2 0x3c404580810336) (w 0x55c0f788f101d6 0x238c2cc8f0c81e3 0x6e408c84151122 0x55c04081ef037e))) (q (q (w 0x7c64e788e8837f 0x7bc47881bf02ee 0x35aa071c0e3096e 0x12dc0718b7f1a32) (w 0x38e0ab81ef11e2 0x4e2102c3d901c1 0x8144718f0d1eb2 0x5dc0b789b501ce)) (q (w 0x81e0ab81ef11e2 0x3a8a104c1ef064d 0x1bec21688f5096a 0xff40ba85b708d2) (w 0x64409c88eb1946 0x23841db8209031e 0x23dc4718f0d07ee 0x4844f4868101c2))))) (q (q (q (q (w 0x367447682070246 0x136407180e9060a 0x23ec0f788f101e2 0x2242078c15701aa) (w 0x23e2057c0a9015e 0x3c3447182078202 0x3c406f8119015e 0x23c40ab8d9d11da)) (q (w 0x826017889081bf 0x5bc106c06f0212 0x23c407180df1e96 0x37e078815703de) (w 0x3a2a071cbeb16fd 0x55c0f780f3040a 0x8140698206840b 0x38c4768f0d11c6))) (q (q (w 0x23c409c88910212 0xbc0bb80df02ae 0x34e07881ef02de 0x204037807d0391) (w 0x7bc0bb80d30152 0x3c3203ec0f102ae 0x3cc07088e31aea 0xbc0a988910102)) (q (w 0x48406f81ef11e2 0x1f408c8cdb015e 0x3c32069c0f102ae 0x38447180e38602) (w 0x22c0cd81be82a7 0x55c0f788f101e6 0x54a06fc07d01be 0x5d406f81570242)))) (q (q (q (w 0x1f408c80af01a6 0x1f60ab81ef01e2 0x3846658f5503a1 0x7bc478838d0726) (w 0x34e0b5816902ae 0x3a4075868115ed 0x32bc1af871081bf 0xfdc0c681ed1d16)) (q (w 0x23c4071816b02d2 0x1f40ab80d503de 0xd7c62240e391c6 0x3cc0e880f18536) (w 0xa9c6b585e3156e 0x109c0ab81ef11e2 0x26d417180e682a7 0x2bc07480eb01be))) (q (q (w 0x38c0a98f0d07fa 0x55c0f788f1084e 0x7c4471807d02d6 0x22c0f840e391e2) (w 0x38e0ab88f101c6 0x38c1c1808901a5 0x2242069c07d02ae 0x5c408c81b90b32)) (q (w 0x20406981ef0272 0x367478640e382ae 0x2241c188e301c6 0x38e03e815711e2) (w 0xa6c0cb820901d1 0x4241af8c4507d2 0x177c55b81c903a2 0x3540f788f1054e))))))) (q (q (q (q (q (w 0xb8c1f4415382ae 0xfdc10c8e8b02d3 0x4e4054818f01d2 0x7bc20081531e1a) (w 0x38c069815701aa 0x71a0a9c07d02ca 0x38466580e9041a 0x55c0f7838d0726)) (q (w 0x3c407940e182ca 0xa9c6b58e8b156e 0x4e44488f0d0212 0x5940ab81ef11e2) (w 0x38c07088e302a6 0xa9c47c40f180fa 0xbc07880a91e1a 0x238c0ab81ef11e2))) (q (q (w 0x3c603e80e301c2 0xff474582e301bd 0x35ac786813706ae 0x54c07880e901d6) (w 0x23c40b280e111c6 0x38c03e815703de 0x3b743d08c0681bf 0x23840c883b71946)) (q (w 0x3c341fb885b03da 0x1a046b58c4511ee 0xc1414d84d913d2 0x23ec47880e901d6) (w 0x38c03e837701aa 0x37c0b8812306c2 0x3860ab80d303de 0x35ac1ce829b01e5)))) (q (q (q (w 0x3840578f0d054e 0x38c03e88f10802 0x5c408c812306c2 0x55c06981ef01be) (w 0x34c0fd88e281a7 0x11ec3e3407d80fa 0x1a7c47a88f70cc2 0x44a069c2eb154e)) (q (w 0xd6c09e873b0a52 0x34c622839106ce 0x7246598f7511d6 0x230c53588e71d16) (w 0x2dc1ab81310232 0x3c3405780b50152 0x23b447c810111c6 0x35447d81ef11e2))) (q (q (w 0x134023804f02ae 0x34406c80db0126 0x55c4788d9d00fa 0x23c46ce8156815f) (w 0x3c341ab8326816b 0x55c0f78ccb11c6 0x2bc03e804d008e 0x37dc09c40d1816a)) (q (w 0x7bc1ab81ed02c6 0x2bc03e804702ae 0x23c436407d81a2 0x34405a88ed00fa) (w 0xc04301407d83de 0xfc4436820111da 0x23e03e880103de 0x85c47683010441))))) (w 0x200404788e303ca 0x8f80fa 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,472924145463132199),(2,1425454),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,1393932703973667667987760962823637930990624785),(12,1188999232510689289),(13,1139543208487010334),(15,1753274),(16,14564114588),(19,75264524660127115457077455),(20,106115490054304),(21,109962371203209),(24,127008760782983),(25,118761685377159),(28,72846451646456524242100439),(29,75264118786715999409807407),(30,673463562802440916150704545799),(31,75264192600716640590872729),(34,1080987069898670224),(36,109411771653779054783848495),(37,65289410570967669760229511),(40,39881586467469552325583787078661169178),(44,2535548817783202240660741470543901),(45,623994323613861535828511416337),(47,581900130225930512271197724686),(60,936862535705043083),(61,932350686586437665),(62,100065826971681),(65,53199119357152700186869899),(70,76472122120488911333630093),(71,120958494122017),(72,515044717463179285298995609736),(74,1026944424528289937),(83,626470506366937860168507170961),(89,136903090692231),(96,55315034689386229911437448),(97,932341339932188702),(101,279801350429790208583092281358),(107,11806208973589243486237),(114,8412728727934975844506),(115,66498631664601462463430801),(123,309514329630138465305336471574),(125,1121523314298642585),(126,4543735176413940246811616043212814),(127,127242468005662085500534803),(129,4462669911486872350414054800588938),(130,279805884528870633537433624608),(134,981886985562218523),(136,86441553765684210439553055),(139,1139547609419415733),(141,64383048328715367900954771),(147,534854175943384603354314457224),(151,1765424249612419078),(153,100615582834826),(171,12215091233),(173,1072082975572320985181528924174),(175,8892393620597372199057),(176,1121523315976560841),(180,9298023808194401697969),(182,8855405529915917942896),(191,1117015867454496920),(192,75264155590110703469862957),(208,5050916748228279694518374927654944),(210,990912328303599755),(212,4462669911486872350414054800654482),(213,1026944424327389391),(214,911158025053197449290488053794),(217,27808651527870649867649038),(219,604187585622731814663048880192),(226,100062067957785),(234,309514329630174497402702397472),(238,18136064199188363872485390),(239,7017961338679986557122570189225990),(240,41376602678799061265625369024492331040),(242,864791194617643041),(243,85222285762590),(265,1008893188151312417),(274,1013428126544494616),(280,1013430876934512797),(282,932345738784112673),(283,8412728721890614976665),(290,91819019944070),(291,94018043199622),(292,8892357563211104788625),(293,124804368777350),(297,2398346971400487780369),(298,14905419600110310195234),(299,92918531571846),(300,626472924402976964624937893966),(307,1917155),(309,161630893957126),(310,1121523314097250473),(312,8892371075658583056529),(313,1044962121572753543),(314,1040455772025577647),(315,1040455773166362759),(317,819750800968704134),(318,1884319),(319,1035927981531652230),(323,108814466071654692806844430),(325,1139539913509396685),(326,71946493676246668789299004826024402958),(328,8670996655769617293516),(331,102266662445202),(332,9150666051479267893455),(337,131957033476281),(338,128103306305670),(339,9187505493128194007185),(343,17780452848009533727295386665674227718),(346,136901546549337),(347,34155991763780352531103776),(348,10994736874783114616842),(352,990912329109127370),(354,1062978719843836079),(356,837765199746654346),(358,52174349017582079009859655311515041832),(361,1121523315238314134),(362,390660774542806199975480254115423709274138),(365,106390084321065885076414496),(368,1058470170803470504),(370,4868293345967713892567445568340104),(374,792352958149339777467081490464),(376,100066229690519),(381,9187564045975160438959),(383,100067437764751),(384,15101272246),(404,139104932995265),(406,129206643695786),(407,1053944579600277547),(409,1121528812594897041),(412,8412728725739174199456),(413,1080969475564880016),(414,76473561092630749182853276),(416,828762947891413043),(421,102266796671155),(422,100067639189650),(423,1117027413601517748),(427,819742553893200006),(428,114859759342597481028821024),(430,75263602214811197378969750),(432,7969808679346279465096),(434,544759207414955676838015410315),(437,73751411801025943633633427),(446,1765442393500614680),(450,1008905284121591904),(451,9335174030110903435477),(455,1139547609620979900),(458,8043618172539943247899),(469,1139539913039519931),(476,1414162722144362522),(480,37781330205425513064038426),(482,11621714496409299034126),(488,1139535512979595432),(493,9335137994166656229536),(494,8523413693781259894935),(495,86446239720617418101612566),(517,9335174022963675013265),(518,927841589400035343),(520,9335137989766931775669),(521,189339823433544426766560141252318317118371581629046936),(527,14499591248083033849922),(537,179225227747334),(543,581901642342913178178770362507),(544,1008911881929424929),(548,1035947225669755014),(550,1657386792527667271),(553,8412701700842472407194),(554,37783211921946417352228890),(555,18777373921608059924054163248659177506),(557,1026944424796692625),(559,111225787599529900205940815),(565,1058459725174530187),(567,1445699466153213966),(569,1080969473349263407),(574,100953939941889617062133774),(575,1121521666105204940),(577,1753121),(578,12175328519691929477130),(581,75264044999738601101271185),(593,517249969260297448407461202620828797698114),(594,75264524628598619060306077),(609,76473450479742294387392700),(613,76473745668182069678473425),(628,76473450479738995382894798),(635,76473450479740094760231119),(643,100612897775665),(650,1008923428546789520),(651,9335174030106943537182),(661,9335174029561348718773),(667,75264524664630714949877934),(668,1062960574949048426),(669,9335137998015349202993),(675,75264524642103368145567896),(676,927841588460380175),(683,119310837670039),(686,7969961829224621981831),(693,30226429389155004641198104),(696,118211795427475),(697,9335110970919289037015),(703,1139547610023633080),(704,1085492869622636697),(706,1139531116678127770),(710,1139539913106628796),(711,7637771797865337864335),(712,74961665925842512922214550),(715,114860719424487787185266717),(717,279803768724232379098615513114),(720,8154447287659701821638),(721,14832787611),(722,8744783628215493673102),(740,2515266406971510306941989988876316),(741,8782530966338704681682979587874833),(742,9187564041576979849376),(746,66196547657538609962229900),(750,75264524660125465249964237),(755,1139547609218121885),(758,1139540462124204220),(761,75264524637605818181296335),(765,5111746643766496111482519551737903),(766,626470506330030859575153508513),(772,264943046905883795369207521306),(773,1884387),(774,129757607059595),(780,9335174032310597722319),(790,76171514199765411257778348),(791,197919140020264),(798,1121528812863619241),(800,1139536064614637756),(801,1117024664621220008),(803,616564265785070719723181228206),(805,199027308986435),(806,13355929156955920621615),(807,20771479611373918284407259527203119136),(813,11142189231282564972561),(821,277331515939561726010775109666),(822,307042076882487431396084695084),(823,7383693401798483610300883088785451),(832,1085492868750647441),(834,12987070831177367224352),(835,9298244509318241820880),(836,1135039063399170220),(838,113813212414094),(842,76473450479740094089068732),(846,127558852329543),(849,1044962122311327951),(850,1058466323519676623),(853,63145347823020697107979014712485896223),(857,896373164474025087224644976666),(858,616564265785070719723181252782),(863,29319845686888028321480733),(864,8412728729038447386839),(865,343044507239979073989135416893476788502544),(866,138554908500148),(867,1080959577744744497),(869,986402681496264843),(882,75263934278739563174346897),(883,8892357587952868196564),(885,8486470663288824971407),(892,14351864145614343323654),(894,14499438098204019736582),(895,1085494517682217105),(896,14315123789751604543522),(897,14942159955973048975366),(898,15089733908562725388294),(899,15089887040847405711394),(900,279807093454649707523289243680),(901,3514655),(902,3547451),(903,120960977551387),(905,9777071615334374522886),(906,7932964729695451136033),(907,2957581),(908,3350797),(909,14206428078128464511811598),(911,7600923335263932358715),(912,3514641),(913,3547409),(914,14499591230488700059682),(915,968388282987135158),(916,1008911880117420065),(917,34155991763778151293124625),(918,3416349),(921,3023135),(925,1121530462063755417),(926,3547423),(927,14647165183078376472610),(928,2515266397298923014271456770277404),(929,3187015),(930,6125535305539773151177804836323362),(931,14647165200672710262850),(932,120960977133715),(933,3318091),(936,3350823),(939,309514329630048393312789061646),(941,3481903),(943,34155991687194967395319822),(944,8043708243427744768027),(945,3383611),(946,136904835514480),(948,5111736740245000817941400785379360),(949,1121528813870096557),(950,3350845),(951,80273610948675),(956,3547457),(957,14942313105852063088706),(958,8412728728487885799577),(959,343044507442738779007729504566237886537760),(960,711649014735487006),(961,126453636219014),(962,15052993570294320398402),(963,1080944184179867760),(965,21763284487978060213207046),(966,810742502202245148),(967,3187019),(968,968374535803076641),(969,136349240868998),(971,1139531116610969805),(973,3481935),(974,1139543212648267957),(976,129206173704365),(977,1022604971449958754996294475818),(978,10551893412126692425745),(979,37782326473739374294351901),(981,1085496717980950733),(982,69823804979456633566838958),(985,69823509840560302735933586),(988,3579064710499651502097),(992,114363102060679),(993,9187523510829668040878),(994,3383659),(996,1121528812259319953),(998,1085496716369961130),(1000,1711436585125773363),(1003,1139544862318485724),(1004,8855419042361449373723),(1005,34155733468823776722993184),(1007,138555176919241),(1008,34156139261156903793066016),(1009,71032804635591001771557038),(1010,24181431311140196295327758),(1011,23879015370781403396653070),(1013,3416445),(1014,972895730972352647),(1015,9335174029561080512725),(1017,6775032974612055878588697816588305),(1018,24181431293125797785845777),(1019,711652313672458273),(1020,616562149279289524306938699809),(1022,1058459725174284427),(1023,75264524628593670587252920),(1029,127558851551271),(1037,616566683415326501548720767120),(1039,123709487775768),(1040,117269494288334069109948482),(1041,1040455772629557383),(1045,1117005966949474319),(1047,10551893420373096783894),(1050,4543769830269976613703121300045838),(1057,1135007721880821821),(1058,70730683825120790760251596),(1059,11584825526706189361181),(1065,1026919682631098536),(1068,1044962121573064870),(1076,8634058125577939419334),(1077,66499000698567076326113426),(1093,34156139337730741036646417),(1094,5903674262249538740366),(1096,100065357152390),(1098,837749804301860922),(1100,864771402066083904),(1101,9298244509318241714317),(1103,927821796849270862),(1104,1139547609419391129),(1105,117659825176744),(1107,981864992377716826),(1109,1008886590141939808),(1110,1121530462130856087),(1111,9335174030109896605774),(1113,626472924366164552817562976456),(1114,76473745632148873740386504),(1116,309519165813032273038830600224),(1118,1139543211641249949),(1120,1135006073687965820),(1122,75264487699076176057335889),(1123,12281446446),(1125,626472924403031012219519860928),(1126,8560329705972183736494),(1127,1139547061341610189),(1128,1022431478515605702),(1129,8412701696994047139994),(1131,76473745654662473696542925),(1132,7464818142250168895203232654172174),(1133,8523368657784717525126),(1134,9335137988668561154249),(1135,1040449725315375251),(1153,17833426938439130755080209),(1169,75264524642111064458494120),(1184,23878683284360327426474001),(1194,8670996659618042208395),(1195,111225344855148633803726895),(1196,1062978719373934731),(1202,747778050492341194612722188326),(1233,9298212975317508284491),(1237,326708294157513406181957256344753058005006),(1238,13429788191944845393964),(1239,8892375604000712237256),(1240,1135044010798751913),(1241,12322934001327489499206),(1242,125359158403281),(1243,113813011112078),(1244,11142342353119804121105),(1245,3383583),(1246,2629919),(1247,1058466873409683663),(1248,19647258389713345988214801),(1249,10551947470165694996502),(1250,6420237140058287759494),(1251,9298140877039728304144),(1252,8523364152535823220878),(1253,1292568830941724704),(1254,8264979067335235330075),(1255,1026940026482163865),(1256,3383599),(1257,12986944725439260139551),(1258,1035947773545144347),(1259,279803768576604364068803043350),(1260,1589849285690908694),(1261,1121520016703488160),(1262,911196412728069753011326812190),(1264,1013429777355890889),(1265,8265136755452319170704),(1266,8412692695292820635790),(1267,1139536064883155144),(1268,1026937277300465809),(1269,8412670174545636294795),(1271,8486475169637500330190),(1272,309519165923712734181814820878),(1273,11806425149669892284448),(1274,2482463),(1275,8855301948774091194429),(1276,118210990121095),(1277,10551947470165694996494),(1278,131952738099312),(1279,11142315338119512449038),(1280,1008911880251637793),(1281,9298167939323516395550),(1282,118211527385238),(1283,14508844018487257410519054),(1284,19647258443765338347929626),(1285,8154325639884241059904),(1286,1139543212648366288),(1287,9335174030111171870889),(1288,1121516168412782793),(1289,1044962122311065775),(1290,1121523864993988761),(1291,19647258394216945615552526),(1292,9187491964736656015496),(1293,1013424278857834649),(1294,3121505),(1295,4198949041531298524770264944992278),(1296,117657543196806),(1297,3121439),(1298,64987179116067311202762888),(1299,1121528814205984944),(1300,3514721),(1301,3579082724901046706193),(1302,309514329630138468605683433504),(1303,716158662482206859),(1304,2744623),(1305,1292586425543950368),(1307,707150362641645626),(1308,3383643),(1309,2892123),(1310,4612208486017445355549),(1311,3416379),(1312,2580767),(1313,9187559539076192723097),(1314,1134987379708313724),(1315,594245071879327059109264850984),(1316,9298239962829606625341),(1317,9335079445721628926112),(1318,1040449725382910154),(1319,1139536065151606984),(1321,12765628834750780792858),(1322,19647110820272602746191886),(1323,16980418780),(1324,626472924366146538419389079759),(1325,68917073721255861844885649),(1326,75264635322574959376261330),(1327,3547439),(1328,9335079442422691348680),(1329,9149841794328953159704),(1330,14315123807345938333762),(1331,16980418748),(1334,986407080079843475),(1335,65894427130827613953769618),(1337,19647258394225192422604814),(1338,3383631),(1339,2892111),(1340,3416411),(1341,584378731272890501937238499342),(1342,1135044010932404336),(1343,2744607),(1344,309517351944682983435171766286),(1345,1008893188419747873),(1346,62871780463815627174445190),(1347,990912328639283339),(1348,1044962120432017583),(1349,1135009371148263485),(1350,1035930179346112573),(1351,123616834470152191827386402),(1352,19647110820264355939139598),(1353,14508844000472858901004302),(1354,9334975834338937225364),(1355,972895731307700371),(1356,132505111175335),(1357,1035930179481075739),(1359,37781108803955435071840278),(1360,3481969),(1361,94902890714776554564698127),(1362,1135030266030686301),(1364,1135039063399211180),(1365,1080987070167130256),(1366,94905289007684416478355482),(1367,11806208971939372072977),(1368,34156139369243293977493518),(1369,70730204160228680669446282),(1372,7084382987553988771984),(1373,65289669010057027776749704),(1374,9298280541963685331113),(1375,1085492869623087313),(1376,8523382168583599734931),(1377,11142315338119445266446),(1379,19647258394225192691040270),(1380,542281209391555010140188172302),(1381,1139539913509036205),(1382,1117021362932006955),(1383,1085492868750647503),(1384,129207784136843),(1385,1711498158918238268),(1386,1058466322848465038),(1387,65289410557456870878118033),(1388,1139543212648317098),(1390,139104060407989),(1391,1059696320886729280101571313679),(1392,3416427),(1393,1139534415481421978),(1394,139102985756733),(1395,1085497268072218825),(1396,1121528813870317752),(1397,1085491220020134095),(1398,1121523315305357481),(1399,1058466323049865370),(1400,72845455256526777952116878),(1401,76472675437228434505547921),(1402,8855450584058294812829),(1403,8855301948225745174700),(1405,136905573990505),(1406,69823878784448972960481427),(1407,8486488680436113793171),(1408,111225787599529898595065903),(1409,1040449725315760270),(1410,114363102093451),(1411,119861197545673),(1412,1139539913106366621),(1413,7084252354570109820987),(1414,9187564043223495475373),(1415,817074581993870206836018864138),(1416,1085485721589465289),(1417,118211594494102),(1418,120410617782426),(1419,8523422700980246069390),(1420,1135044011470029001),(1421,1040450275608494287),(1422,7084401006900703273116),(1423,37781108803955435071840270),(1424,564568668109027016408521334934),(1425,96718677547955175890878481),(1426,1121521666642092236),(1427,76473745614134474224230584),(1428,7084387452663326171179),(1429,1026942225236975816),(1430,148570637919755583192276615182),(1431,1026944424931451080),(1432,65288746528717261354746001),(1433,6493974569610130817105),(1434,136903694032953),(1435,121510666330258),(1436,9187577558973267247304),(1437,9335137998015148032176),(1438,1085491219147604166),(1439,1135044010866049236),(1440,123709555318944),(1441,1072128616654514500039738646542),(1442,139104060407869),(1443,66498483964537087903039633),(1445,616567892340979451651708567686),(1446,86446239720617418101612558),(1447,29319845722916825407553568),(1448,12987016787981636993041),(1449,1139539913039519898),(1450,1058466322915647686),(1451,75264524642109967228846253),(1453,8892398125847945208020),(1454,8154384215269987958920),(1455,1121521666105114806),(1456,1558361475721682970),(1457,136129065463146919049809389030130734678022),(1458,1080977172481187921),(1459,127007620407462),(1460,1292566082363932698),(1461,1121520016703504534),(1462,1085491219147604110),(1463,8634067138824709456076),(1464,11806479192865420607517),(1465,262466865186225991416331452422),(1466,9298244509318241714379),(1467,9187564043225576104141),(1468,1121515067826962569),(1469,1121528813870252208),(1470,71032804635591001771557003),(1473,562999986770894877),(1474,29319698112917294823981070),(1475,11806479192865622065184),(1476,10551803340134145040406),(1477,9187582057624823603383),(1478,564565645462391544464620978314),(1479,515043509127709532471063355532),(1480,1040449725517127830),(1481,11585037196439035723823),(1482,62871780463815627778539664),(1483,8855301933380122583070),(1484,29319845736440270149648410),(1485,1058469621383405766),(1486,1121528812863414441),(1487,1139539913509298381),(1488,29319698112917294823981078),(1489,13577312604388730871887),(1490,1085494518957400233),(1491,1058460275534569670),(1492,264946673867810079443064709137),(1494,118761685926023),(1495,76473450479738993235148974),(1496,623997044324473749823011897524),(1497,614088083290492036487918715022),(1498,626472924402985975673557475504),(1499,9335137998015148269772),(1500,123709823778849),(1501,8486475169637500305608),(1502,1589806406348177440),(1503,626470506330030860124707995828),(1505,9187577545775973195927),(1506,1121520017039089872),(1507,34155991763778153507848224),(1508,130307229155533),(1509,9335174030110903435433),(1510,1121523315976364201),(1511,37783212016548400826384464),(1512,8560329705974331482318),(1513,1121523315305160857),(1514,1121530463808970968),(1515,129758143275051),(1516,94904624852840169098043423),(1517,34156139369260888915304480),(1519,9335151492319476555933),(1520,1013428676904624273),(1521,1058466873409683661),(1522,1121523315305275561),(1523,7932964729695450431521),(1524,616563661211475943816483684552),(1526,986405980031377547),(1527,8892357582454437519499),(1528,116009685147786),(1529,129758144512075),(1530,1040450275608510671),(1531,1121528814205984976),(1532,9187564043226314367183),(1533,34155069322960886986653713),(1534,1139534414541709485),(1535,972895730905047175),(1537,1013428126947156118),(1538,38884462676264130927647717288361721888),(1540,34155991687204313848209440),(1541,864778000343236641),(1542,8892371098751481864399),(1543,75264524642109967228846280),(1544,37782916774043986778521632),(1545,981884781506191435),(1546,279798327561762288056119066655),(1547,9298240006267967611082),(1548,123615100291544634567647238),(1549,136903694131257),(1550,118761684787223),(1551,76171514195260714266558664),(1552,1026944424931295389),(1553,94905288935630121780789279),(1554,8080601732130087682126),(1555,8412728726288929980573),(1556,1139547610493149365),(1557,29319808829428677921341469),(1558,11806208973589042167833),(1559,344403642784541989143871934271339628847118),(1560,122105197422654854925770786),(1561,1878069771875745852),(1562,13577366650333239771216),(1563,9298167906338033598497),(1564,9187564043226314375342),(1565,34155991687204313848217632),(1566,12765709898993713274909),(1567,1139547610761617589),(1568,1139547061006074068),(1569,544757697290793403921059741836),(1570,100067639132328),(1571,309514329630070911310925914126),(1574,12215246912),(1575,16617053865335653605904364094353457167),(1577,1139536064882999453),(1579,1139547610761887925),(1580,1139547061006074073),(1581,11806353092076122865689),(1582,932356186829086859),(1583,981903480452710598),(1584,1040451375187288265),(1585,1085494518957662409),(1586,1121523315976626377),(1587,132506990485703),(1588,309519165923789306921090277405),(1589,1085495067505336465),(1590,1044962120432017577),(1591,972895730301067417),(1592,1044962121573015718),(1593,127558852821063),(1594,68916852337807882366197899),(1595,12214337566),(1596,1040449725516931207),(1597,11806479192865622130720),(1598,3874140543242431954978),(1600,37783211944482009621430304),(1601,71335294236808805858263178),(1603,1058466873409265803),(1604,1121528813870252205),(1605,1044962121572728967),(1606,120960977551507),(1607,1139544860908757149),(1608,1040450275608019079),(1609,29319845686869884500394006),(1610,12953501726),(1612,940910601039015841510602686524),(1613,8892357587952868163744),(1614,13577366650333038387277),(1615,8892357587952868188320),(1616,5132066194896241340700259073343662),(1618,120960977158219),(1619,1589821252104241226),(1620,70730278001254219290099916),(1621,16175112368),(1622,1040450275608289415),(1624,12550848576),(1625,1026942225773822109),(1628,1013430876330262673),(1629,136904768422005),(1630,5050916748228279694518374927663136),(1631,262473513392659557448776220682),(1632,1040450275608092807),(1633,37782916796570231252451357),(1634,8560329705972183711912),(1636,62871485144761566481203340),(1637,869298644146520221),(1638,70427603630808318149271692),(1639,75264524642109967430238414),(1640,1121521666105114777),(1641,1135044010866090200),(1642,76171514199764864455123160),(1643,7084265882967285121088),(1644,139102986313901),(1646,7708108006276379231926934898696224),(1647,1531950),(1648,6715330993793694179409),(1649,1139539913106604205),(1650,129758144315435),(1651,9039945047492867580111),(1652,10551947455322220896270),(1654,7600896314764337471503),(1655,1085494517749383337),(1656,968388282986668167),(1657,708167596529302768272017711126),(1658,1360178899908419598),(1659,68916852369334729495330955),(1660,972895730300936330),(1661,8265082710607321956496),(1662,119861197004935),(1663,70730278001249820706267283),(1664,69823804979453883109982342),(1665,11806208973588706598929),(1666,75264155639668449299849369),(1667,67707557569739948162424879),(1668,8412701704141543784598),(1669,1040455773166289031),(1670,1040450824424702118),(1671,1040455773166624934),(1672,8412701699742960402574),(1673,76473561110659443088392348),(1674,1121528263040491673),(1675,8855274904080005603375),(1677,1876152),(1678,15369691343),(1679,8523364149784292212875),(1680,19647258394225192691089440),(1681,128107534688406),(1682,1139531115805270173),(1683,986405979695562898),(1684,963870386017198219),(1685,15033688160),(1686,1711498158918041660),(1687,1121528813870399654),(1688,8412728729037776216221),(1689,8412728726288862544029),(1690,8412728726289198473376),(1691,8707921672960638042284),(1692,1080962878159519856),(1693,104579868404599722252656671),(1694,1121528814205796553),(1695,5111711971772808855189187672096916),(1696,927828394320977935),(1697,13577312602188029493265),(1698,136904768463029),(1699,7600896314770914394139),(1700,8855274911783164182555),(1702,8043708259925788049435),(1703,12322934001327489499150),(1704,7600923336362504347663),(1705,810742502202261534),(1706,864790096045736000),(1707,1008911880251736097),(1708,8523413693231168536710),(1709,127006881923177),(1710,9335174030110903369933),(1711,1080981022584717456),(1712,1026919682966642856),(1713,1139543212648366256),(1714,12322906976431257542726),(1715,12322906976431257542670),(1717,1026944424327389329),(1718,990912328102027403),(1719,1058466873409249419),(1720,12987016787981905813536),(1723,69521278381151396816339144),(1724,1139544861982810317),(1725,66496823744058005826723980),(1726,104576031409769848825667615),(1727,1139544862318485692),(1728,1121523315976298665),(1729,1080987069696835665),(1730,827016490425814969464474263622),(1731,972895730301067431),(1733,1139547061341356205),(1735,8597218685024632193230),(1736,134704805863570),(1737,8892344068353730928655),(1738,1013431425616298014),(1739,9298240006262598221958),(1740,136351522848936),(1741,13355924648408021327914),(1743,8523422706478744264861),(1744,124806650757288),(1745,1026919682631073959),(1746,76171514195260714602135752),(1748,1012654900665982928595003260938),(1749,990912328102273181),(1751,2398328957001978265617),(1752,8412710711340798935190),(1753,9335137999111572586664),(1754,9187518995133734576262),(1755,8855148803289835233310),(1756,15200680128819680116784),(1757,1135044010865787060),(1758,3579078221848289452046),(1759,1121521114201645228),(1761,5801308950768048777645503533146144),(1762,927840490828922958),(1763,8265069192108837552161),(1764,8634004010904221769771),(1765,15237492522483032907790),(1766,75264524642109965081100456),(1767,542278794823679445675146977338),(1768,225322920576877649162462814222),(1769,126455918198952),(1771,12322861933837510909966),(1772,10551974491763392094230),(1773,777502516148493539412584661039),(1774,11806425149670160719904),(1775,8265069173412978876431),(1776,8043483056850581823504),(1777,16711983320),(1778,856711332602670283501880361034),(1779,747786513489713412628992614414),(1780,8855491099955487432747),(1782,123315045737123898500644930),(1783,1058470171944280203),(1784,1414224295265525786),(1785,11143157505202449629224),(1786,1008911880251703329),(1788,106390084321065885076029457),(1789,1058466873409659027),(1790,1040450275608486038),(1791,1058466322915647623),(1792,1080969475833340078),(1793,1085487920612253835),(1794,117570471193471488694116358),(1795,1121530463808970936),(1796,23879015370789649801011222),(1797,127008760971369),(1798,1085496717511073962),(1799,86445796980738653493125146),(1800,8412728726285708402833),(1801,34155069282443883503108113),(1802,792357796324581029851909455904),(1803,13577312602188029632529),(1804,8043618172539877081231),(1805,792729752825872427),(1806,981883686357368922),(1807,8412728728488490205391),(1808,12765583798204147130397),(1810,8523188491806907154567),(1811,9187564041576979857568),(1812,1139547609419407541),(1813,1135043456008986717),(1814,9298086840441269624910),(1816,75264044999739703767072925),(1817,9187505493131415257245),(1818,75264192533143952200892568),(1819,1085497268072161446),(1820,1360184397399375886),(1821,9298239962829606887517),(1822,122406174417886809864421391),(1824,7464550728467797728579036809797680),(1825,465519862336850895076083253388),(1826,76473450479738993033724076),(1827,14508844018487257410486286),(1828,9298140900131283918875),(1830,8117414155483744403483),(1831,708167595791243854139286085654),(1833,1022435325195247754),(1835,623996741465626866982448414752),(1836,708174246064032542235635736590),(1837,279803768576604378913216659487),(1838,19647221500728248306376718),(1839,69823878775441777262977166),(1840,74961924184764791938760842),(1841,596757829619378413292138127536),(1842,9150571435200397525126),(1843,12987016787981905428497),(1845,1040455771018895529),(1846,8670987639219748421766),(1848,435805674616520401644369838214),(1850,9297870667660967288857),(1851,1139543211977072800),(1852,279806791223248854758038175773),(1853,981871590654828571),(1854,86446682316374399376424982),(1856,8412701699742826209419),(1858,626466576730762747728709083290),(1860,5132014178744612506526785484234889),(1862,8634085138376321482785),(1863,1139531116342124698),(1864,1035933478015475745),(1865,58034269170230913495998497),(1866,8892357580805170086086),(1867,9298023790046486437952),(1868,7084401006901038776476),(1869,986402681496584331),(1870,1031447472856350753),(1871,1085496716772851885),(1872,71032804604059206840533146),(1875,136904567431383),(1876,65289853522512868277403784),(1879,777488611213829415970521333810),(1880,8560329700476840362167),(1881,8560329700476840386743),(1882,8892371093803612315831),(1883,76473745654670720771915854),(1885,68917073739273562312286415),(1886,71032804631086303169601739),(1887,123709622509772),(1888,70730683838633239379574991),(1889,11142342363015744405542),(1890,123709555343393),(1892,981903480452710471),(1893,111230030769548353227325544),(1894,623997044324487282064853745838),(1895,1013430876867133593),(1896,8412728726288392781981),(1897,70730683811605592086405254),(1899,1053957225595887754),(1900,1080980472493310064),(1901,1139547059932266605),(1903,954879131560116373),(1904,5111761487560843624708091878440992),(1906,12765561280206010277919),(1907,27808651527885493341773846),(1908,8265123235304366096417),(1909,1139536065151049873),(1910,864778000343957537),(1911,9298023790048297885727),(1912,91282459710525253729247246),(1913,264946977058585738679398121486),(1914,71335294236807155785498762),(1915,8855419053355559501905),(1916,5801323809674264364125649811922976),(1917,1013428677374058641),(1918,12987016787981637378080),(1919,65289927079803932852248712),(1921,1013428127618302105),(1922,747788326878469900157426458666),(1924,7084198277837396107289),(1925,1117015865776390177),(1927,9187564045424129581225),(1929,5050916747929848845424482691178696),(1930,10551893412126692392977),(1931,10551830369978246414353),(1932,8523382168583667310797),(1933,616563963442885807079053992070),(1934,14020088509750529499165),(1935,100953275899579284265820174),(1936,9298280541963484332243),(1937,66496823744058005491163275),(1939,123314123386405014953541657),(1940,12765628834200420999194),(1941,264946674421302480245042307086),(1942,3407841001077535926276414782881841),(1943,9335174030110903509197),(1945,1499182),(1946,11806740428032691372064),(1947,7674777888649368551563),(1948,936862535235281035),(1949,37222603098597378193688949778312970376),(1951,12322785372643577421855),(1952,12986944727088460570656),(1954,29319808793399880902377501),(1955,10551803340134145040398),(1958,8377647825138995449960361045000223),(1959,9187564045425672847533),(1960,60486364449180741304786930597185806368),(1961,3874140545991747928098),(1962,37887480728195765903539943364824760456),(1963,12322780866295170981919),(1965,1139539912234213546),(1966,977373488317800582),(1967,52591188072104872689000474),(1968,34155733468823776454246414),(1970,1058466323519627465),(1971,8634058125027579117706),(1972,9187564043226247192749),(1973,139102986379445),(1974,1139547609688113333),(1976,1292583126337929242),(1977,626468692387795519981942587530),(1978,995415378242396298),(1979,1302574),(1980,1414190210337841178),(1981,1139547061341659341),(1982,16107430000),(1984,12885426222),(1985,100610615795727),(1986,9335079445721628532881),(1987,1139534415279677597),(1989,76473745654671270729228504),(1990,27506087995559712257204238),(1991,4564076983260720467581598351704078),(1993,76473450448206100000374941),(1994,8855446081008154804368),(1995,1139539913509404845),(1996,1058466322848489614),(1997,4746640986771170021427282699731089),(1998,56826413324833400894414988),(2000,1121516168144158866),(2001,264946674421302465400494309390),(2002,38884462676264129894350790795062362126),(2003,12322933991431280402446),(2004,1121523865665069209),(2005,95662813470735),(2006,72544183090809514660061227),(2007,626465367804920604102992543777),(2008,864778000343892001),(2009,1139547611097399374),(2010,15827815375332908326944),(2012,309519165923789306921090285597),(2013,8412701700842337722507),(2014,18777536180887004683810397234389057567),(2015,39881383643377746458808254021031510048),(2016,39881018525342561399556333858569052186),(2017,64986551913254707258335368),(2019,564565645203929936007949082760),(2020,51683349887643250088689678),(2021,9298140911124588765262),(2022,8855364983772758269967),(2023,64987511238522682488291475),(2024,8855365002463449587776),(2025,8855274878243026100282),(2026,13023910258534991126560),(2027,8276094665860160089353458796740640),(2028,8412728727936787808413),(2029,76171514199764864455123144),(2030,8855148809891133005857),(2031,75264229494199290384801945),(2032,13577312604387119996975),(2033,12987485177736650776608),(2034,1121528813870227632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521676 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x286c2368a2511d1 0x79410b88ed1842 0x55c0f788f111c6 0x2be047807d1002) (w 0x144c2368a1911f1 0x12cc03e80af008a 0x80464a40b5811e 0x2d42c080d191da)) (q (w 0x2bc03e880102ae 0x34440040b591e2 0x55c47880b51a62 0x2d6057808f00fa) (w 0x2d406885e3046d 0x55c478808f015e 0x23a2047c07d1002 0x281461040af9806))) (q (q (w 0x15dc09d86030c0e 0x238c10b88ed11d2 0x55c0f788f107e2 0x2ba05ac07d1002) (w 0x3084014846102ca 0xc0430186070386 0x23b40f2808f03de 0x200405a886d0402)) (q (w 0x1f6478815700fa 0x31da047c7df1da1 0x142440081f90422 0x23c430186071842) (w 0x1f4412815703de 0x71447640af8602 0x1f603e8825015e 0xc04057c22f1c21)))) (q (q (q (w 0xd5c0f640b591e2 0xc047c3808e81a3 0x23c410e88f91c66 0xc1432f8c10811f) (w 0xddc3158c3a81a7 0x23dc36a86d10632 0x2fd46068e1f0a82 0x2f1426c807d11e2)) (q (w 0x26ec53a87f281ab 0x18ac3188eca81b3 0xfd463d88e081b7 0x230c47b8bcb11f6) (w 0xddc2048aaf0632 0x1f4c06d86d91c6a 0x35447380d90ee2 0x180c26c88e30456))) (q (q (w 0x367c5e288010462 0x23c447c88e9016a 0xc04047886d00fa 0x30cc3b9408f91e6) (w 0x356285815e816b 0x314c45e40df8c76 0x37e33f826301be 0x96c513831d1b99)) (q (w 0x19f4278869e81c3 0x22ac100801281c7 0x4062318d0c81e3 0x156a098c3fb00f9) (w 0x4de0758cc908e2 0x3eba09cc3af14cd 0x159c251413d95c6 0x1fa42fb85f51ae2))))) (q (q (q (q (w 0x3b3447c41538f5e 0x55e13388f70db6 0x57e4788b5f11f1 0x1d020b1c8d7119d) (w 0x41416c828f06aa 0x13844ab89f31bba 0x1ed455087bb0ef2 0x5ae65881659dfa)) (q (w 0x23c43d68ca104cd 0x23ec474815f084e 0x2c2477a416f91e6 0x17a424686771ade) (w 0x6460bc8b8482ef 0x3494469886d081a 0x238a0cdc8f100fa 0xebc1f08efd1faa))) (q (q (w 0x12bc5fb86f311ee 0x6e62f4807d0956 0x138447b867d0a6d 0x5dc13381b90336) (w 0x1594479816f11ce 0x108418088ed0042 0x23e447d88c302be 0x17e453b847c82df)) (q (w 0x1eb447384e30136 0x230c03e826711e6 0x136478788f682ef 0x1ddc51485f916a2) (w 0xf84471830f080e 0x2b743798c45075e 0x17a403e86771612 0x23ec461842702ee)))) (q (q (q (w 0x19f45fb88f282ef 0xc0447684e111ee 0x23ca0cdc4d902be 0x70e13381bf8f5a) (w 0x1c9c0af84270912 0x23e426c819b11ce 0x23420cdc8fb11d2 0x109c4f481bf087a)) (q (w 0x6e477a41c591e6 0x17a446186771612 0x2e4c1d78de48373 0x11ec6cd86af0d5a) (w 0xd940dc88f5065e 0x239c088886d0436 0x1c3451c87c5038a 0x1eec3d788f30e7a))) (q (q (w 0x2004045819b0bf2 0x23ac47c857d02ee 0x1f42b288e102de 0x230c18088ed11e2) (w 0x57c01088fb0bd2 0x23bc0b5416f91d2 0x5ae1cf807d111e 0x23dc0b581c311cd)) (q (w 0x23c421084271f26 0x6bc18088ed1186 0x1bcc33b88e90aca 0x842f4816f07ae) (w 0x131a0b5c15f11f6 0x297c53a816f9de2 0x20043dd87af0136 0x2fdc26c85050bf2)))))) (q (q (q (q (q (w 0x3f9433988e7060a 0x23dc3b2815716ee 0xc04476807d0aca 0x23e40b588c302be) (w 0xcb20abc8e911e6 0x9a417981778552 0xc145e3862b0c4e 0x1eec52f84e11186)) (q (w 0x4120cdc07d1dfa 0x3a4471802b1ab6 0x24c206821b07e2 0x6e627084c100fa) (w 0x238c665822d0051 0x18ac1518639020a 0xa6345807d0aca 0x189c134817705f1))) (q (q (w 0x230c210819b0372 0x1f477e87bb14be 0x86c0684177896e 0x110c2638093081a) (w 0xa40bb842f0aae 0x230c0af8021008a 0x23e4474857d11e6 0x29d427084c10d16)) (q (w 0xc044768efd0f5e 0x1162b2807d02ae 0x3324075802b0c4d 0xbfc01580f281a3) (w 0x24c7b0842f0c4e 0xc44146402b81a2 0x86c471886d081a 0x22c014802b045a)))) (q (q (q (w 0x1084472888f11de 0x3bf43dd84e10982 0x2362014c56500fa 0x19a402e807f0e2e) (w 0x3340678dd708ba 0x1cac189888b0136 0x2a8402280291002 0x1ed452f872314ea)) (q (w 0x138477e87bb0f5e 0x840d7807d0aca 0x57c24f830111da 0x23a42be816b1186) (w 0xa6479815711f2 0x18ac52f8cf510b1 0x2d4439583130f76 0x397c0e280931002))) (q (q (w 0x23b4478807d0aca 0x230c0af84270602 0xae0ab88e911e6 0x18ac47189b11989) (w 0x99c550845f1602 0x3bf401487b511ea 0x55c01588e709c2 0x23b403e856511e6)) (q (w 0x5ac36d88c30602 0xc947f2402991f2 0x1161fa80288057 0x138c47b802b1001) (w 0x224202ec8e709c2 0xe92068c1950332 0x1f6c358844d15ca 0x28e43dd870d0b3e))))) (q (q (q (q (w 0x3bf43da8aa10f5e 0x19641d78df081e7 0x11ec47a86770de6 0x208447d80f308ee) (w 0x239447785b10b6e 0x3bf43dd870d11c2 0xb3c15c40f380fa 0x294c35883a50752)) (q (w 0x1c0c3aa80f31dca 0x4ac3868a390df2 0x3bf45d087bb0f5e 0x27c01588f709c2) (w 0x397c47385490146 0x1f4472888f0126 0x23cc0c5842711e2 0x2384474857d104a))) (q (q (w 0x57c177886d008a 0xa42b2830111da 0x200405c8e5e8057 0x23dc27084ed11ce) (w 0x1ebc34288fb1aba 0x27ec5c289bb09b2 0x15940c588f30056 0xc0447688f100fa)) (q (w 0x21b4014815f084e 0xae474804511c2 0x17626c8f1900b9 0xc141918b8711c5) (w 0x1f40b18fe511f6 0xa40af80210bb2 0x1f45c38c4c8173 0x55e1f7802881e7)))) (q (q (q (w 0x19843158cbb0dbd 0x1fac3da8aa108be 0x2b4c25f41638f62 0x23d4166848d0d52) (w 0x2004045816311de 0x31ec18b831906ee 0x55c4718c2d076e 0x209417788fb01e6)) (q (w 0x1c3401085d90afa 0x3c6447387b10fd6 0x1eec3bc80b911ee 0xa4474805d0bf2) (w 0x23b42b2807d02be 0xac47588f30602 0x3812079c04511c2 0x24c5c281db025a))) (q (q (w 0x2004380808b01da 0xdec18283190302 0x223c4778c5b080e 0x1de4616873d11ca) (w 0x3b603e85f90f76 0x1bcc29586831889 0x36047ae80ed075e 0x2094436826704ee)) (q (w 0x23dc01085d90afa 0x17e43dd87790172 0x159403e815f00ba 0x114470830111da) (w 0x23a407983ef11c6 0xa4479802b11d6 0x16340de84be8173 0x2e45a9848d0cee))))))) (q (q (q (q (q (q (w 0x57c01085d901e6 0x311205cc02b11d6 0x17b42a983e504da 0x3b64788add14c2) (w 0xc1404982a91c49 0xedc5c283a71122 0x238c0bc8199170e 0x23c41f78453191a)) (q (w 0x17e43dd870d0ef2 0x12ac07688fb00fa 0x23cc02e80b9096a 0x108418088ed0aca) (w 0x114470886d0052 0x23ac0af80210bb2 0xff447c88e90056 0xd6c1a540218052))) (q (q (w 0x2f541b189228053 0xae190831d15d2 0x1166078ccf1631 0x1765458b0b1259) (w 0x2e636d83b719ae 0x97c4c88ea71145 0x3cfa076c26504c6 0xfdc43f40f39016)) (q (w 0x57e1f988f082af 0x55a0b1c3f911e1 0xb140028a7b014a 0xf9a0abc6170c26) (w 0xfdc74e416b8bb6 0x144468e88a282ef 0x109434d8cab064a 0x3b430b86150852)))) (q (q (q (w 0x606132826304be 0x3a746a980a5158d 0x262415988f107f6 0xcd427f89491a6e) (w 0x184c34d8cab060a 0xedc07686170c2a 0x23046aa815f1216 0x14132826304be)) (q (w 0x85469041818302 0xe2c311883704d2 0x23c44c88d1b130e 0x26241598cab060a) (w 0x185430980051c8a 0x98c132825f1aaa 0xe7c0c080ed12f2 0x144468e895a8337))) (q (q (w 0x66c34d8cab064a 0x185c30a8429084a 0x4e60c0813901da 0x4e609c815f1215) (w 0x994533816b14ad 0x28c46b2415f84c6 0x9a421784e11d86 0x347431186211292)) (q (w 0x1854309896b130e 0x98c132825f1aaa 0x4e44c680ed12f2 0x57c4ad80050566) (w 0x184c0b18d371312 0x57e48582630c2e 0x25243bb82151f69 0x1a8c2b28403106e))))) (q (q (q (q (w 0x261c59f83770716 0x23c44c88d1b12b6 0x10ac30980050622 0x263407689790c2a) (w 0x57c46083b70272 0x98c132825f1aaa 0x5da0afc1631216 0x28520b5c15f01da)) (q (w 0x299c4ca41778716 0x2a846ee8b01075e 0x3bf43dd87b50ef2 0x26240b58de30aca) (w 0x1a8c4a484e102ae 0x184c4c8895b130e 0x57c07689790c2a 0x99412f8d550622))) (q (q (w 0x1409c898d04c6 0xfb447840ed82c6 0x4e677580ed81da 0x14c20abce931155) (w 0x1e0403981e71a4e 0x1b520afc02f0216 0x3b421f836f19ce 0x57c2aa8781110e)) (q (w 0x58e0858881005e 0x9a4442862b0ebd 0x5ae6878bf90d46 0x221c0b5816304cd) (w 0x1e040398a4d09b2 0xc3c440802f02be 0x143fd83ed10e2 0x30e049810b0186)))) (q (q (q (w 0x3bea0afcbed0a61 0x3a6c62f416389fa 0x2ffc3c085590356 0x3b408588770aaa) (w 0xddc5a5888682d7 0x30ec57d88868303 0x13f43fb8b970302 0x2bac44285ff09b2)) (q (w 0x21c40b585410a7e 0x15545ff814107da 0x347a0b5c10b10ee 0x2f5428c80ad1786) (w 0x150444088871636 0x1e040b58423084e 0x21dc2aa810b17fe 0x60665385f682d7))) (q (q (w 0x3b45f789eb1d29 0x5ac249852e8337 0x42c2aa8bff0f02 0x30c26b41af90ee) (w 0x30e43b8559035e 0x30c05689e909a1 0x15643c0816b035e 0x42c43b855517fe)) (q (w 0x236c3c140c381da 0x42c26b80ad02d7 0x1a4a0d7c55517fe 0x114a0dcc8590c56) (w 0x6f60768b1b16ce 0x24345be82b3132d 0xfcc0e1c0ed0c16 0x2a4c7238269037a)))))) (q (q (q (q (q (w 0x7bc69a8a00837b 0x1bc62f81bd01da 0xfe400280c508e6 0x2ffc1f681291d2a) (w 0x24c06181af0aaa 0x1f5c42141bd81da 0x292c61e89a8838b 0x2d2c11d886312e6)) (q (w 0x2a441d78377039e 0xfb4085851b142e 0x29e40a0855517fe 0x4a406181db0e6a) (w 0x6e449241e581da 0xfb459e81e51252 0x9a40ed87391542 0x1bc03380051526))) (q (q (w 0x150c2a0853f18ba 0x24c06181af0a42 0x21320dcc1bd0252 0x79648e891f1b7a) (w 0x99c3ff8d0f1335 0x285c54881c506ee 0x8fc28c81c903ca 0x5041f684d90372)) (q (w 0x1bc0338a9304d2 0x14842a185410a7e 0x6bc0de8423084e 0x317400281290aaa) (w 0x133c07680930186 0x7bc0e48fb08373 0xc3c6f085f6838b 0x13640e481e51a0e)))) (q (q (q (w 0x1ebc59e84cf047e 0x76c0dc89bb08e6 0x1bc0338005038a 0x5041f6812918ba) (w 0x148404980c3035e 0x6e60de853f0a86 0x6e40dec3f90189 0x135c0d7855517fe)) (q (w 0x6e60c58f70835f 0x7164cb89ff1219 0x124444a8f8d114d 0x146c1f981c5092a) (w 0x3c5c39c875b08ee 0x2494408830f012e 0x3c2440f41c587da 0x347a0f3ca010fee))) (q (q (w 0x79c0e288db1b0e 0x2ffc0a081af07da 0x4a408580c30aaa 0x6e60dc89c28187) (w 0x6f2061c0c31e65 0x15545ff80c300e6 0x347c4cd40c3835e 0xdbc08583731f42)) (q (w 0x6bc24980c3015a 0x42c2aa8bff02d6 0x53c059899a8187 0x4ce09980c30216) (w 0xbc3148ad504cd 0x18a41258531029f 0x2fc4061810b0266 0x1b403b81c88267))))) (q (q (q (q (w 0x57e0af801e80db 0x30e061810b0266 0x4ce402805b11f9 0x30c2ac810b02bd) (w 0x5ae1138f2282bf 0x14c20d7c6c7080d 0x57c51041bd8ab2 0x42c0618559006e)) (q (w 0x23f20afc8e90187 0x17da02ec05d1516 0x6020e2c80f138e 0x1f0426b84d908ee) (w 0x23b42db802f006e 0x1f5c0c0c8eb11f6 0x53410987ed1556 0x42c6c880c30a36))) (q (q (w 0x15542ac8c5f0a7e 0x6dc2fb41e782be 0x5c47d41b7923e 0x23bc44788e511da) (w 0x13644dd87af036e 0xbbc04b8a8503b6 0x17dc4ec84d6836f 0x4c40789c7092a)) (q (w 0x1454281b709b2 0x4e6c883eb07ea 0x241a0dbc2290391 0x23ea0f6c5f71dce) (w 0x1ebc0f688ed0b6e 0x393c54289bb09b2 0x287a0f6c51b05de 0x22ac52288950b6e)))) (q (q (q (w 0x4c0f6800508d6 0x2c6c479401391d6 0x317c00981ed9556 0x19c0db401390da) (w 0x6de24a84d700de 0x2a0c0db80f10f01 0x1f5c0f640f19402 0x79c09f80f10026)) (q (w 0x42c6c880c30252 0x156462f853f0a86 0x2242009c15f0aaa 0x57c08580c3027e) (w 0x53428d818081e3 0x60608580c301e2 0x1fbc68786530dd9 0x13fc26b818111f2))) (q (q (w 0x3c40a68cf1005e 0x14fc0858d910186 0x57c2aa855918be 0x30c03e8bf10026) (w 0x57c2ac80130ffa 0x76c6db89dc8027 0x1eec3da873d1542 0x176c54189ab0bee)) (q (w 0x9a413d825b1552 0x19645b385b10cbe 0x3eec30580050b5a 0x2554235806f00e2) (w 0x136456a80930922 0x1972078c0ed16aa 0x27a407882470496 0x12445aa802f1d2a)))))))) (q (q (q (q (q (q (q (w 0x4a4009852115aa 0x57c2ac80c30216 0x343c479401381da 0x30c0c0cbf101e3) (w 0x6de0af801304ce 0x30c0db8c5d037d 0x57c13385210ab2 0x124c0c041b78026)) (q (w 0x57c0618267036e 0x30c43641818026 0x23ac0dc88e0836f 0x11dc1f78a01037f) (w 0x99c6808c5d07ea 0x21a467c88f309fe 0x9fa0f3cc5f084e 0xd41fa81ed9a02))) (q (q (w 0x6fc1f78d5683e3 0x1dc0b581ed03e2 0x2aac05684d708ee 0xd40a6886903ce) (w 0x30c28d812919f2 0x4c133810b036e 0x317c29f8543084e 0x6040af85550ab2)) (q (w 0x7bc0368d5680ef 0x99c03b80f080db 0x4e009815f0186 0x1de061810b0b1d) (w 0x3d9c078cebb09a9 0x4c0af855900ee 0x3b4078407781da 0x13bc24e84d681e3)))) (q (q (q (w 0x312078c0f109aa 0x3c4017814d02c6 0x1554061810b00ee 0x1de009815f0ab2) (w 0x15545aa8b370bfd 0x4c03b815f0ab2 0x133432e40f18216 0xbc123824b01e2)) (q (w 0x2242017c0770216 0x3c606180778216 0x13f4207808f0475 0x58c36a88f882c7) (w 0x1504078813f0c06 0x135c27a81ab1656 0x1554061802f09aa 0x3b4009815f0ab2))) (q (q (w 0x3c606188f8805f 0x57c01785591e6d 0x3e840b3860282c7 0x58c0d585210a7e) (w 0x4c0af855501e2 0x30c0178007029a 0x23e2078c0ed0216 0x150430181670e76)) (q (w 0x135427a81ab1656 0x53407880bd18ba 0x1564009802f000e 0x42c061815f0aaa) (w 0xbe1fd801381da 0x1de009814700ee 0x1dc24a8ed311e5 0x1de0178013028e))))) (q (q (q (q (w 0xd44ae814f1565 0x54401b8013017e 0xbc03b8d290216 0xd42488530806b) (w 0x4c178810b00ee 0x7ac6884035805e 0xd4076801303d2 0xdc08581bc806f)) (q (w 0x135c05d889080ef 0xdc03b8531028e 0xbc009810b006a 0x238407b88fa8027) (w 0x21b403e88ed11d6 0xde0768c26806b 0x10b203bc0ed0129 0x3b4527409581da))) (q (q (w 0x30e07689ce817f 0x6aa078c0ed13cd 0x3b4590414781da 0x5460768b8c829f) (w 0x27920afc0ed157d 0x3b4592416381da 0x46076801082cf 0x2a007c0ed001d)) (q (w 0x3b466a400b81da 0x6ae07688b48303 0x22ca0dbc0ed08fd 0x3b45db41bd81da) (w 0x79e0768c9e837f 0x26d20f5c0ed1935 0x3b465941ed81da 0x7ee07684ca83e3)))) (q (q (q (w 0x3422102c0ed19a1 0x3b4629420781da 0x8360768cf68413 0x114a107c0ed162d) (w 0x3b4688421181da 0x8560768a608427 0x1b9a10cc0ed1ad5 0x3b4567421f81da)) (q (w 0x8a607686408443 0x29a116c0ed1b61 0x3b471840a781da 0x91e07688528467) (w 0x234a12dc0ed14b5 0x3b474a425f81da 0x9960768ea084c7 0x3af213fc0ed1d09))) (q (q (w 0x3b4124428181da 0xa3e0768b2e8493 0x1a02151c0ed1841 0x3b478d42b981da) (w 0xb360768f54858b 0x1a52174c0ed185d 0x3b47c242eb81da 0xbce07685fc85e3)) (q (w 0x358217fc0ed0671 0x3b45f4432181da 0xc9e07689e88647 0x3ada19cc0ed09ed) (w 0x3b46d1434b81da 0xd9e0768b2686a7 0x29621c1c0ed1f75 0x3b4072438d81da)))))) (q (q (q (q (q (w 0xe4e07688ca81cb 0x3c4a1cec0ed0b49 0x3b47c9439f81da 0xefe0768fd88747) (w 0x9a1e5c0ed135d 0x3b401c402781da 0xa9e07682a68073 0x17721e6c0ed1d01)) (q (w 0x3b45df43d581da 0xf660768fda87af 0x248a1f0c0ed0985 0x3b43be43e981da) (w 0x100e07687e287eb 0xa42207c0ed0b99 0x3b4713429181da 0xf6e07683da882b))) (q (q (w 0x116a205c0ed0815 0x3b46cf442581da 0x10ae076848a8853 0x1292216c0ed1675) (w 0x3b463a443f81da 0x8de07682368887 0x3a22229c0ed15f9 0x3b4057445b81da)) (q (w 0x11760768d32815f 0x1b02231c0ed1f8d 0x3b4015446781da 0x7640d8807e8057) (w 0x1fe390870b019a 0x1efc03f875d050d 0x198c3c2841f0e32 0x1a4434986110cca)))) (q (q (q (w 0x1fe18980cb0a6a 0x8c07c87130031 0x76c0ec80cf0482 0x1cf4391815b05ee) (w 0x17dc03f87dd14be 0x9aa00cc31316a2 0x3e414287030e9e 0x76406782410046)) (q (w 0x1cf439182f703b6 0xc4c00c87bb14be 0x23fc1f988e48033 0x2b8432882b300ff) (w 0x32e20e84190eb2 0x1fe06589ff00fd 0x32e5fa80131bf9 0x3b65bb80cd836e))) (q (q (w 0x32c21e86a504c5 0x15d4065415b8922 0x98e5cd8ebe8363 0x6f2142c3fb10e5) (w 0x3f8c66e42878ba6 0x11ae1fd88e4883b 0x211a238c3f311fd 0x83c498447d876a)) (q (w 0x6e47c681290126 0x21cc101841b0832 0x23941f6891708d6 0x1dba23fc937126a) (w 0x2b045268f650706 0x24c405980cb1606 0x124449b88e5127a 0x24c21c1c47f1266))))) (q (q (q (q (w 0x16c464984d9149a 0xbc57789bf02f2 0x21cc10183830252 0x23941f6891708d6) (w 0x24cc2488937126a 0x16aa1c1c8ff08fe 0x125c23fc48d02a2 0x1206169825f03e2)) (q (w 0x5e40bd8933109e 0x1f9c7c6893d1262 0x24bc70480a50252 0x106420b88ff0706) (w 0x11ac43982030836 0x24dc49a83ed122e 0xe0e47283f311ca 0x122e06581ed1499))) (q (q (w 0x83449981b908e1 0x514065843d0ede 0x1064094802f1262 0x11ac43982030836) (w 0x208c49a83ed122e 0xe0c133893711ca 0x245c188807e805f 0x24f203fc8e507da)) (q (w 0x24c03f893b17f2 0x99c49b8939041e 0xbe1c1802f1262 0x197c1348e39144d) (w 0x2b8449d864b1a5e 0x1e6403f893d14be 0x24bc7ab80a50f3e 0xe0c49c8267005e)))) (q (q (q (w 0x11ac4398419082e 0xfe4472402f926e 0x53a017c02f1192 0x24c42d685210aea) (w 0x213c2e885ab127a 0x23fc0888f471266 0x1f9c094817907e6 0x1cf4472802f1c12)) (q (w 0x106420b84c90f3e 0xa1203fc8e5050a 0x1fe472807f014a 0x10f4065856d02c5) (w 0x32c2ba893c829f 0xbc03f892f1262 0x524372880680ff 0x10a442787910416))) (q (q (w 0xfb448b85750c06 0x24f401781ef11ca 0xbe464893100fe 0x24da03fc2811499) (w 0xbe47283f9005e 0x58e04f818903b1 0x626017812b1b51 0x1a7a0dcc2191789)) (q (w 0x2f946aa420b8572 0x19e433b81b71c52 0x18e41c48dba8503 0x16f45c181b2850b) (w 0x21c40c5884d1816 0x3f440f0438391fa 0x247c68a8df50b6e 0x318404a838315ea))))))) (q (q (q (q (q (q (w 0xa04496865f0b26 0xfcc48c86751252 0x6dc06588c71aa2 0x18dc66941e18cf6) (w 0x1f421c1cd6f03e2 0x2c7c0ec87350fd6 0x2134605805d02f6 0x247453688990706)) (q (w 0x197c4388d5103c2 0x32b447e8281125a 0xfcc33d81b70196 0xa146aa83fb118e) (w 0x29b444c41e18502 0x16dc74b891d1ade 0x2f2448f8fd1179e 0x1a2431586b70972))) (q (q (w 0x2ba436c86d51252 0x24b432f80cb195a 0x7841c082610502 0x21c42268f3e850b) (w 0xc342db80b918fa 0x1b7436f81cf0612 0x1fac35b83690d22 0x35143698a751542)) (q (w 0x21343d787b50f62 0x2f6c66185f90c56 0x293448c8fd10882 0x12bc25a84bd1252) (w 0x15f448f86730972 0xa142b28575036e 0x23f40f083510702 0x231c32f889707e6)))) (q (q (q (w 0x1e2a05cc281125a 0x3e4012845100ca 0x396c4eb8f61170a 0x9601784e1014a) (w 0x1965c782e3066d 0x7860eb89bd0809 0x1bca140c9cb03b1 0x9a41d78e3701e2)) (q (w 0x252142c2f7080e 0x404290825f091a 0x4066568c7904f2 0x2521c1c527040d) (w 0x32340d344178a42 0x8f404841a78b5a 0x21ac29082188123 0x173c2b985ff0833))) (q (q (w 0x1dc3fb441b801a 0x46a220cdf51dda 0x14fc116411b8a46 0x2da40eb444d8bd6) (w 0x20140fc887088d7 0x1b72238c7f71052 0x12762db8685143a 0x85e10b8bbd1ccd)) (q (w 0x2062251c1451581 0x7f40fc898300ee 0x83a0fcc8891cea 0x86c44644a58252) (w 0x12ee2be883a8963 0x2cfa25ec4e90f39 0xf5a261cb7b0a2a 0x348c63843d7897a))))) (q (q (q (q (w 0x2b475f8f94897b 0x132626b84cf0ab6 0x5ca265c38b1a09 0x15dc1158eff0542) (w 0x18e413944cd8232 0x76451186e284e7 0x269c4428fdd1492 0xd64254866a89a3)) (q (w 0x292445b84d1036a 0xa2439a87eb0e5a 0x385443089a716e2 0x22140ec89bb0ee2) (w 0x385426882d70802 0x10040ec89bb0ee2 0x1aa464041b5910a 0x16c44d38059077a))) (q (q (w 0x6dc24681a7042a 0x26942af8b130aca 0x4244c588b7001a 0x7dc0d18911021e) (w 0x22140ca886112fe 0x1664b0802f033a 0x30b41d38289055d 0x1de438680d7080e)) (q (w 0xfe47af40d7805e 0x17d471d821508ee 0x24a44fb80d70f76 0x3d409688f707da) (w 0x43c0bc898b116e 0x21840fb81a31222 0x35e0ce8885032a 0x38ec2e08c4f05d1)))) (q (q (q (w 0x136c3d785f50b62 0x75c5d089bb09be 0x266446f894f01ae 0x157c589842f0aca) (w 0x22dc07a899f0ac6 0x43c08481791316 0x22140ca886103ee 0x23da06bc02f033a)) (q (w 0x16406b41a39e66 0x2dac4d240598be2 0x166087805912fe 0x258402c84bb0abd) (w 0x1660878109134a 0x2584293816d040d 0x16602c800d11ee 0x11f206bcd490369))) (q (q (w 0xa8a0d3cdd91482 0x8ac1fa845d0b0e 0x108423682fe83ef 0x14e77f84cd00a6) (w 0x1812103c9c11e65 0x366a115c2ff0bc2 0x1c0a157c47b0cde 0xbc38242d7805e)) (q (w 0xd6601785c885ff 0x1dea1fac02f0e8d 0xbc5324401805e 0x12a6017878488bb) (w 0x1be220fc02f083d 0xbc37e44bb805e 0x13460178c18899b 0x193a26bc02f1bd9)))))) (q (q (q (q (q (w 0xbc71e44e9805e 0x13be0178e0489db 0xa3227ac02f0cd9 0xbc793428d805e) (w 0x14060178f4c89ef 0x115a282c02f0ad5 0xbc7eb4457805e 0xb5601782d48a13)) (q (w 0x172a00bc02f002d 0xbc410450b805e 0x14660178b628a27 0x620a9c02f02a5) (w 0x1dc42024019805e 0x14964dd81d8805f 0x22ba1cac1d30729 0x74c11a452987da))) (q (q (w 0x14b62338572846b 0x10521c9c3290725 0x13ec1c6443f887e 0x14c60e98fc0871b) (w 0x62299c7b30195 0x249c438891f012e 0xe8417a4019900a 0x14f41064097880e)) (q (w 0x66e21e80cb0336 0x66e0cd8bed003d 0x8362498b110799 0x2f41d0c2530009) (w 0x1b2c26988811536 0x1cf473e453d8926 0x52439485f70f76 0x15bc2e3855f0252)))) (q (q (q (w 0x13ec110897b0a42 0x83442e853d09b2 0x2494408899d076e 0xfb400f899b121a) (w 0x66e1f9819b1c06 0x247c40789c110f5 0x21dc58181c2841b 0x124c438886f1412)) (q (w 0x67c037817907da 0x70c581801e8a7b 0x124c4e088031412 0x11cc29e806f02f2) (w 0xc441e0453d87da 0x26640e1890d133a 0x5e4249801f1606 0xfe4002819b00de))) (q (q (w 0x246c58189248783 0x1bc1f684930782 0x1ee1f6819f00f6 0x3ec4776842b110d) (w 0xfb41fd81ef1aae 0x6c4440419f846a 0x21bc43b805b110e 0x6c400f42358ff6)) (q (w 0x10ae56381c30783 0x196448d80b90385 0x213448182b3124e 0x124c21588fd100a) (w 0x3974431442b87da 0x10ac49588171226 0x397440a442b87da 0x150e494891110c2))))) (q (q (q (q (w 0x70c00f848b0b59 0x10ac0998493158e 0x2f40028473046a 0x24c05680710176) (w 0x17403d819f0336 0x124c10940bb87da 0x132203dc07b0176 0x124c2218421086a)) (q (w 0x2f650284ce8177 0x2ec00983cd086a 0x124c0068d270926 0xfcc0cd807b0332) (w 0x3c413f80bc80f7 0x16bc2d685850026 0x1ec249800d1a4e 0x1354234855a8177))) (q (q (w 0x2f62d180f1086a 0xebc29e80191251 0x88419381470bda 0x2c144db839d09b2) (w 0x169c00985210e2a 0x2c0c3058403017a 0xfec1f6849300ae 0x66400283f300f6)) (q (w 0xfcc00f80bb00de 0x66479801387f2 0x212447d8c6911d9 0x6203dc8f511c2) (w 0x349c24985ad0916 0x23a205dc493001a 0x2ec03780191606 0x39b2009c4930026)))) (q (q (q (w 0x4c12580131bf6 0x15dc5a04019991a 0x2ee0f781f9107e 0x1b540b983690d89) (w 0x26a42be83970abe 0x80c0fe892d107e 0x22240f780bb1306 0x25421d8a448177)) (q (w 0x291205ec123020e 0x5c404a802d0ae2 0x15842af80bd15ae 0x2ec06181ef186e) (w 0xb412d8236805b 0x260a016c0bb03de 0x24b47778203015e 0x20fc0618889005a))) (q (q (w 0x29ba016c0bb03f2 0x177c23684611dfe 0x8c411b85d10546 0x804432892d1306) (w 0xb440c81f303fe 0x2ec0fc883f0186 0x1f9a016c88903de 0x196a057c9a31c92)) (q (w 0x66412f40bb861e 0x18c401584c2817b 0x51e59489268267 0x620cdc4bb0e01) (w 0x21ba0cfcdff0922 0x24b20e1c8fd0406 0xb820f9c8890406 0x138456441f99b42))))))))) (q (q (q (q (q (q (q (q (w 0x16dc51989fa83fb 0x806163895883ff 0x4fc321857d1921 0x5fc148420393f2) (w 0x50c229417f8196 0xd5422c8f528427 0x1ebc20384091dfa 0x28742fb42218ee2)) (q (w 0x6dc5ea42318dba 0x2c3431642359fca 0x6dc57442378c62 0xd8c11a425b9fca) (w 0x26ec0eb425b84b6 0xf8c104841084ff 0xb1e27585128523 0xc141888b7b129d))) (q (q (w 0xc9e1bb89f2861f 0x33a1cbc33119dd 0xf220acc40902b2 0x13dc28c876d049e) (w 0x93e09685b70b6a 0x10cc23c874308b9 0x1ebc53a84c7098a 0x101418a824f0bee)) (q (w 0x76c096815d0812 0x1de439e816313f6 0x13846de85690ace 0x18bc27a8ba2849f) (w 0x8821cec317062a 0x101c349869105b2 0x26ec0008771073a 0x1d0c3df81d90866)))) (q (q (q (w 0x117420f85b70b2a 0x13146b38f410bee 0x1e7c3dd87dd098e 0x13842b48567049e) (w 0x359427a86908003 0xf22127c79f0fba 0x10241bc815d1386 0x93c3bc873d080e)) (q (w 0x1a4c39981d6849f 0x62417f862f030a 0x10cc127824d04a2 0x107c3a1876d0f7e) (w 0x16e42da851309ee 0x13842b485670b6e 0x61600080a3013e 0x77e2fb8a3b03bd))) (q (q (w 0x3fe08a80ff0e6d 0x4560b1818903ad 0x23ec32f85b70461 0x18f45e58a2709b2) (w 0x2ba471a86b70536 0x58e47b876517aa 0x255c2b3856909e9 0x1eec3ee8efd0bee)) (q (w 0x13840528311051a 0x24740c588fc8463 0x4be266812e849b 0x342a127cb0911e9) (w 0x11c1b0425184f2 0x207c4194361827e 0xf2658382a2873b 0x49e0938ea90abd))))) (q (q (q (q (w 0x12a1e6c57d1141 0x252025c57b027e 0x123c12f44118872 0x110e1f6807c8857) (w 0x7c2229c4670c0d 0x110c6fa8d5713f2 0x2ee40f784530262 0x11a62be8f0a88a7)) (q (w 0x4c422984799bea 0x10ec55d44938886 0x22c04480950016 0xce01980ea8877) (w 0x5c40ba81230876 0x4fc023849306c2 0x114c6fa8d571402 0x114e098844303de))) (q (q (w 0xce0f780470065 0x7bc01986071401 0x37d2019c1310886 0x7bc01984938c0e) (w 0x124a019c1310886 0x124e098844303de 0x180415181c10095 0x5c4091843a8097)) (q (w 0x2804023836102ea 0xcc249813f0096 0xce098844303de 0x7bc01986071aad) (w 0x25ea019c1310886 0x70c483404b9d22 0x3ac2298cfc8383 0x30c04581ef008e)))) (q (q (q (w 0x15dc2218a011aae 0x11c2019c1310066 0xd8677681c380ee 0x110c019843b9bea) (w 0xa8c30140338262 0x11c45008fb10aee 0x11b4098844303de 0x1dc77640338066)) (q (w 0xcc02384539bea 0xd82019c1310886 0x1572023c1310886 0x180c2e882a30a5e) (w 0x4fc0b880090246 0xcc0f780470aee 0x11c09f8577024e 0x26019800903de))) (q (q (w 0x37d409f8c910095 0x11a409880090886 0x110c09880091bea 0x149c0ca85a88013) (w 0xcc6b681568067 0x11e2218d570012 0x12c03e814105a5 0x355c6fa81f11e16)) (q (w 0xb2023c0470886 0x4d42938195027a 0x110c6ab8df5001a 0x49e0f98982805b) (w 0xa6c0ba814100f9 0x254007804f01d2 0x4840918af30186 0x1b40cc8073091e)))))) (q (q (q (q (q (w 0x49c0ab85db0102 0x37d400481ef005a 0x11c2218a011aae 0x7340908168805b) (w 0x11842d0808102d6 0x25402780eb01d2 0x1cc24785d50186 0x355c6fa81ef0102)) (q (w 0x1b636d84431402 0x17640f8804f08c5 0x72c1ad8d3e827b 0x4642938fcf027a) (w 0x240f7806d02ae 0x110c5008d571bea 0x6540ab406d8db6 0x11c016806d0332))) (q (q (w 0xb600484431aae 0xb42e881ef1d9d 0x11e01684430386 0x110c77684251f61) (w 0xe0a016c02d008e 0xb2023c143033a 0x1594065402d8262 0xa601481ca80db)) (q (w 0x3ac077829d00a9 0x4fe5898094827b 0x3afc0b8c3c90c05 0x65653f8f3e82eb) (w 0x1dc0cec79100f9 0x7bc0b841c38262 0x11c47d88577005a 0x5c622181310386)))) (q (q (q (w 0x12cc25b8d7b0a5d 0x5ac0ab41c3884e 0x2542268a970246 0x355c00481ef0386) (w 0x110c6fa81411402 0x143c7908f0a8387 0x70c087852f084e 0x24223802d0db6)) (q (w 0x110c098817108c2 0x1f5c28741c38aa6 0x7ce2978d91084e 0xa7677f810f08b5) (w 0xe0e1f283e3001d 0x11ec3cc8a791bca 0x2040f98e8d1aca 0x49c104829d02ae))) (q (q (w 0x146c2a98b310386 0x28046ab84d903de 0x10bc6e3802d1dd2 0x37d40a084610012) (w 0x49e221813102e2 0x50409384690abd 0x4c422181711bea 0x70e091816a824f)) (q (w 0x11e2093c12700f9 0x7ce221813102e2 0x49c0f98c6f00f9 0x110c09881711bea) (w 0x30c065804a824f 0x110c6fa8a0109e6 0x3ec20b8c1270262 0x5c427e847103ee))))) (q (q (q (q (w 0x49e0988443024e 0x7bc2388f031401 0x49c76241718886 0x110c098804b03e7) (w 0xa742bb804a853b 0x5c422981310886 0x5c609381310886 0x2d1a14ec3f900f9)) (q (w 0x15c42af8095021e 0x3ba1e4c1350232 0x6a40b581691c32 0xa74064416b8102) (w 0x71c1af816901de 0x7bc2af8173021e 0x4d400681270012 0x11a409884430232))) (q (q (w 0x25404584ad0916 0x4c422182a30412 0x2b5a077c1710ae2 0x15dc234429d8af6) (w 0xa7407783c90547 0x4d4098844303de 0x15dc02940ef8232 0x110c0f780ef1402)) (q (w 0x1c5409a81310012 0x14e0988443026a 0x3c2c6698fdf00f9 0x5c40168c610412) (w 0x110c09881f31aae 0xd7c1c1816a81df 0x14bc09181730352 0x7bc0a08b310abe)))) (q (q (q (w 0x28046ab8127005a 0x4c402981f302ae 0x1f407784430012 0x10ec09884430546) (w 0x71a016c4430262 0x252029c121079e 0xd341d640ef886a 0x55c0cb82bf07e6)) (q (w 0x98404483d31f3a 0x37d4016800903de 0x48e2218a011aae 0x2cc2093c44308f1) (w 0x2804093807d0282 0x355c0cb8053001e 0x7bc01684431bea 0xa6c16641278246))) (q (q (w 0x724008804d1f86 0x64c09a811900a6 0x240f7812702ae 0x28046ab8df5005a) (w 0x46a029c1230886 0x13404a80110692 0x64c09a811915ae 0x22c0ab80c308c6)) (q (w 0x280409180530102 0x110c0f78df51aae 0xd82004c02d0012 0x46221800902aa) (w 0x110c5f380770011 0x14e1df8174809b 0x3ec42bb86071682 0x240088225009a))))))) (q (q (q (q (q (q (w 0x4622181ef005a 0x181c5a080530339 0x110c0f784410aee 0xfdc0088009005a) (w 0xfec4484009805a 0x9f40108cc08023 0x2d1a008c01107f6 0x722016c4991eea)) (q (w 0x348c04a808b0972 0x13615c820b0d42 0x22c124835b038d 0xfa2026c13f009a) (w 0xae45bd83330662 0x46408e811f0b22 0x1342a2802880a7 0xfec10d80530226))) (q (q (w 0x50c2af818d07ee 0x239c7b088ec8053 0x157c2b18565085e 0x8247b9404d8012) (w 0x3cac04a88fb11ea 0x239c1698311145a 0x238447588ed19c2 0x23cc47c802d11c6)) (q (w 0x240268523020e 0x141f883f707f6 0x63410d804707fa 0x50c25880b70126) (w 0x19f404a402d8022 0x841698bf71e42 0x148c47988f90572 0x11c01486ea808f)))) (q (q (q (w 0x12c405b802d1efa 0x461fd80110286 0x23e2014c1370279 0x11e2ad802d96f2) (w 0xcc434c8e3511f1 0xa41fd804701d2 0x2a40408a2f0276 0xd92023c21b000e)) (q (w 0x23e2026c21b03da 0xe0c57b829f0db2 0x3804721816905c6 0x63c00683fb0436) (w 0x14e517813b0102 0x11c029802d01d1 0x86c014804d0ab6 0xff41f883f707f6))) (q (q (w 0x4ec04080a9000e 0x38d2014c011145e 0xb615286d90542 0x23e4016805301d1) (w 0xfc41fb83fb0436 0x204054800707fa 0x28bc01485550276 0x1a6471a40478022)) (q (w 0xb407480eb0662 0xa42aa804711f2 0x1c1f883fb0436 0x28bc09d80810152) (w 0x377c7d240078022 0x2ba41b18bd48023 0x11e1d984068053 0x17d2026c5db10ad))))) (q (q (q (q (w 0x18ac08240538b62 0x2a61d78f348103 0x259a05bc2d70e9d 0x1643c340e9939a) (w 0x90c12082f881d7 0x2e0058d588227 0x4663b8812904fd 0x7c42fb804f1665)) (q (w 0xbda08dc2270b62 0x3cca08ec2f91f5a 0x16e416a811f8222 0x25cc4c0891310c6) (w 0x24ac47c898f1176 0x48e1ca81d31aae 0xcd2093cc471351 0x35fc053834f04ba))) (q (q (w 0x29e3388d8b085a 0xf94203853b1b31 0x4de05383af07c6 0x268456686b317b1) (w 0x4fe00289130316 0x1dc409f8137024d 0x26ec51f8a7915c2 0x1405281110e6a)) (q (w 0x2604785891307f2 0x74c49588f912e6 0x2b746d041238246 0x34ec2af4127917a) (w 0x23e20a0c02111ea 0x186c6b1415787f2 0x1bb458e85410ab6 0x1bcc56e8c4118b2)))) (q (q (q (w 0x4dc33883d705e6 0x29e45708771027e 0x44439a89bb147e 0x24ac1ed8157000a) (w 0x244c09184c112c6 0x1dc2cb8862827f 0x205c51f8a790fd6 0x1408882530e6a)) (q (w 0x23e44d483b707f2 0x4fc0c589631256 0x120a091c1231226 0x25cc091813f8012) (w 0x270c04984a48247 0x16e416a8f4712c6 0x1bfc40b41578316 0xf8c1f289c11b32))) (q (q (w 0x55c43180a7075e 0x144c788bb1302 0x29e489892b0316 0x2b9c0b4c0bf0bfd) (w 0x29c7bd84fb037e 0x48c33883f912a2 0x48e0918950814f 0x3ce404580dd0205)) (q (w 0x21147318ec11766 0x2822081c4ff087a 0x40c73183af060a 0x218c5d4881709fe) (w 0x26044d08acd02ae 0x74c4b1898f1176 0x24ac0c5800504ce 0x48c1fc8ba51226)))))) (q (q (q (q (q (w 0x2e52081c0a704ce 0x343c21e8e6301ba 0x7c0a7c4fb029e 0x48c1fc81031cee) (w 0x23e40e980a704ce 0x40e5148ade814f 0x159400287570d0a 0x32c0c583f9076e)) (q (w 0x24ac4c089131352 0x29c091815792c6 0x13ec03f8c0c814f 0x1fe09180a7003e) (w 0x15b40a78ec103d5 0xfe400f84fb181a 0x48c03f8267014e 0x40a03fc8f903a6))) (q (q (w 0x8a441a85f9075e 0x31b2053c94509b2 0x91468741038c6a 0xe5402e81e08247) (w 0x4fc03f8972829f 0xbd4168822080ff 0x3ef4550875b0d26 0x26ec45d84e10622)) (q (w 0x29408889a50e72 0x26044a883f9000a 0x23e403f891312e6 0x385c2288f5282d7) (w 0xa041d983b11542 0x13943fa8e130e72 0x20ac40b89fb0632 0x47a0b8c8bb0316)))) (q (q (q (w 0x5d679a87711376 0x5c403b8863076a 0x244c4a889a512c6 0x25cc47c816b00fe) (w 0x6b42d984f482d7 0x13ac3dd87dd0bea 0x5c61888b85051a 0x83c58184951ca5)) (q (w 0x5c41d88f34831b 0xa044dd82ab0ee2 0x63404989fb1ba2 0x19141fc80050622) (w 0x55c2b282670db6 0x260406582990316 0x26944c788bb12e6 0x244c0b5807f12c6))) (q (q (w 0x6360c6829882af 0x99a0c7c0cb003d 0x10f414c8ebf1736 0x1fc0ab89630196) (w 0x10f4131407f82d6 0x16ec5b941578196 0x4fc03f88f882d7 0x884349407f9256)) (q (w 0x16cc200419389c2 0xfe4566419784aa 0x5ec1da8206833b 0x2a2428580048353) (w 0x17dc31984390f76 0x1ee20dfc5b103e2 0x32b4080856502f2 0x218c0df8d6f0f26))))) (q (q (q (q (w 0x138c56485270352 0x22ec48989811056 0x258c4a88817131e 0x34b432c41a980fe) (w 0x1c46b784970b62 0x170c2fb41bf8192 0x13dc28441c789b6 0x71c1bc87070393)) (q (w 0x2bc42ea82b883d7 0x3664044c2270112 0x20f4531827106a2 0xedc63d81bf03d6) (w 0x4dc18583071352 0x1d6c3b887af012e 0x1cd439c89bb0fd6 0x5e400288bb131e))) (q (q (w 0x19c42c28c4083db 0x29ca0f9c9630bb6 0xdec1bc826b1862 0x71c28c8508840f) (w 0x81c63d87771452 0x62426682d70e9a 0x46a103c3b7025a 0x6fc6b787f11452)) (q (w 0x30a033c0c900ce 0x13c0b9825f091a 0x3664060837f0242 0x29cc18280670112) (w 0x4bc13882270046 0x26a41db8207107a 0x7b40ed812903e6 0x61c0c188630202)))) (q (q (q (w 0x25440e9817902f6 0xfe400288bb131e 0x10c43f3404f92c6 0x1d2c16b8401090a) (w 0xd142e085c50562 0xb541d384071862 0x28fc1da83b908fa 0x7644dd87710e6a)) (q (w 0xd0c0f58a6280cf 0x31ec1d2830b060e 0x4dc4d483b7170e 0x1dc43d7806710c6) (w 0x76439a89bb147e 0x25443228593009e 0xfe400288bb131e 0x26041fc8005014a))) (q (q (w 0x6a403f89511226 0x35bc23f825e809f 0x13e02788f880cf 0x1e4a044c7d30325) (w 0x16ac08080c18a4e 0x3e0c0ec40c39ade 0x26ec4b180c302f2 0xed443185db0112)) (q (w 0x30e4d288bb0766 0x13d41ac817b1ef1 0x3bf422c8535094e 0x2a8451486931ae2) (w 0x1dc43ba87770ec6 0x164c0618f350fc2 0x13844c786db0c8a 0x1fc4d28507134a)))))))) (q (q (q (q (q (q (w 0x254447c8913009e 0x18ac3cf80f28187 0xedc45c828d14e6 0x26944d484e10622) (w 0x14052898f1176 0x244c02788f907f2 0x13e4c089510186 0xa3423b879f1a9d)) (q (w 0x74c676831100be 0x17e27088931212 0x11e3b880470111 0x13c03f815b12c5) (w 0x24c26c81908187 0x29342b2857b04ca 0x5fc065843d031a 0x1fc4c089630922))) (q (q (w 0x13e47c80c3009e 0x30e19c80f1033d 0x169a027c04f1255 0x3ad4147821f0a42) (w 0x183474f82c88193 0x2d6c0af87ab1c1a 0xe42b68ebf0b5a 0xe61fc80c908ce)) (q (w 0x125c75f8a6d1cc1 0x46479a40c9891a 0x218c02e856102f6 0xa3c2e885cf0872) (w 0x3d1a079c91300fe 0x3cd405287711376 0x218c1fc83b5000a 0x32b43c980f31ade)))) (q (q (q (w 0x1fc027891314da 0x1dc4052852481e7 0xedc1fc8f35000a 0x14b42d689a902f2) (w 0xe44d280f308ce 0x13c4a889130192 0xe647c896300fe 0x13c01c8157003d)) (q (w 0x13e426740399256 0x4fc01c404f886e 0x3c463189628073 0x2b3422a40c984ce) (w 0x395c0bd86a907f2 0x3ce0e989a910c6 0x1fc48980c900ba 0x3eaa064c5b10072))) (q (q (w 0x5ec16a8f4704ea 0x22ec4c088630872 0x4664b18951131e 0x13840788fb91351) (w 0x4644c089a110c6 0x3244898951134a 0x1fc2d8803904ce 0x318c00f40c991f2)) (q (w 0x1208cc03904ce 0x26a421c84e904ea 0x26944c789811342 0x23e4489826712c6) (w 0x3242ed81f10232 0x74c785803900fe 0x1fc290801e8193 0x32a463180948233))))) (q (q (q (q (w 0x1fc4678b6f0232 0x260208cc03904ce 0x46402e80f31c56 0x3ce06480391226) (w 0x4662118c631951 0x6642d5842b082d 0x31e473285aa8237 0x31ea060c11b0182)) (q (w 0x4863b887af03d6 0x99c4b182510181 0x1fc01c80c901e6 0x30421081188183) (w 0x32401c826700fe 0x233c20b8b6e8183 0x30606088f88193 0x1dc43b1819d074d))) (q (q (w 0x244c0bd83b51e6a 0x11c4e882f481e7 0x269456680a50622 0x22ec4a889131302) (w 0x30401c83f9000a 0x24ac0e98f0b11f2 0x1e4c251801e8183 0x1fc00982671046)) (q (w 0x4de47c81198072 0x4c68784a30489 0x4dc06041579046 0x294188828c8183) (w 0xf146ed4137800a 0x250440b822f10c6 0xfe40028acd014a 0x3240f389a9076e)))) (q (q (q (w 0x99c0e98c63051e 0x326489895112c6 0x6b44d485851db5 0xecc1db83b102f2) (w 0xa345638a070fba 0x2941888c150852 0x3cc0028acd10c6 0x244c06489a507f2)) (q (w 0x258c4a8898f1176 0x24ac01c80c100fe 0xb040cc8ed68193 0x1744302860301ca) (w 0x240fa886301cb 0x39460540f383de 0xe403f81d301e6 0x32400481ef0182))) (q (q (w 0x11c2004c8f90232 0xe60f781f71972 0x85a03fc5b50951 0x1aac61140c18632) (w 0x1dcc3b18a390fd6 0x1012064c3b70ee2 0x266a05ac65f016a 0x16b412640098012)) (q (w 0x282c37940e582f2 0x3a3c42b40f3925a 0x173c026411995c6 0x23d479488e6809b) (w 0x26f46ee415b91d6 0x5fe619873482e7 0x7620c6c2090b19 0x2ae4574419185aa)))))) (q (q (w 0x2fdc33981b70266 0x2b1a099cc8916f6 0xebc15480051a82 0x33ec175832d05f6) (w 0x358c5838511060a 0x66633883d7141a 0x254c40c8e490f71 0x56478a419d9306)) (w 0x2e1c40188270132 0x5663bc873d0e46 0x3a41fc83b70741 0x67e0e289d3120e)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,153824247165830560476732955221043043311630),(1,472924145463132199),(2,1425454),(3,1008924524702572689),(4,136352328269855),(5,571996610354788217590283305126),(7,98967590600843),(8,38884462676264129894350790796069044250),(9,14698537099),(11,170157800778035604002375252347094693044241),(12,8670960626971927199878),(13,1139543208487010334),(15,1753274),(16,1777846),(18,2292172281940586796185709946601503),(19,9187564045425673248975),(20,1121528813870317749),(21,9187564043225642967215),(22,75263602129241702866690182),(23,1855518784631537696),(24,127008760782983),(25,8117553798961654112403),(26,623989487689348263517159555094),(27,1013428677374443677),(28,68010194853066009866379297),(29,75264118786715999409807407),(30,673463562802440916150704545799),(31,75264192600716640590872729),(34,76171514199764864320848078),(35,8356632560472732714593212921298976),(36,109411771653779054783848495),(37,1035951072483721249),(38,1139532216457232412),(39,1040445326933696657),(40,39881586467469552325583787078661169178),(41,1585388571379564576),(44,131956093378672),(45,623994323613861535828511416337),(46,1135012671697158205),(47,2620645210318438446953048970153113181942448159),(50,326705636228948679571119993354664251891852),(51,581898317464849825274986209434),(54,127008023109721),(59,123709487816849),(60,936862535705043083),(61,5111746643765315411758915523313695),(62,1490977),(63,123314123386407214983577672),(64,576914214040456032428866527264),(65,53199119357152700186869899),(68,8356632560472732714587165338910752),(70,76472122120488911333630093),(71,15100985501),(72,304927564827138246954231443308949397389448),(74,14228750536),(75,6491118808599484406086204083363854),(83,23112492619156962571219679635065836938779682930714),(84,11806767488116583833632),(87,41875428490870181241535359303859560462),(89,136903090692231),(90,71633467020638500919115808),(91,1328580582980009990),(92,616565777089941708046163435584),(93,11142189240628413808657),(94,986399382491603083),(95,139103322218696),(96,4169401060404111015953),(97,9335137998014544208072),(100,794795287732159825144460042271),(101,127008090284239),(102,1121523315238363340),(104,986388384489627782),(105,71635385522569407101362208),(106,8892393620596902437009),(107,343044506469098941131133110599278781530126),(108,1022603762376443580140264611857),(109,911199133143534076117038579856),(111,9335174030107010637969),(112,75264524664630714949877933),(113,1139543210769096880),(114,66498373428203770599432219),(115,66498631664601462463430801),(116,8265123232001669980187),(117,1080984316354281584),(118,1121528813870309583),(119,968390482010407111),(120,139103053766856),(121,71333707753732331885248576),(123,309514329630138465305336471574),(125,1121523314298642585),(126,4543735176413940246811616043212814),(127,710602367484690443780088840211),(128,581901642010853752857947226247),(129,1085494517078352041),(130,279805884528870633537433624608),(134,981886985562218523),(136,86441553765684210439553055),(137,166029410197518),(138,8296213657101981575848109505986585),(139,1139547609419415733),(140,9335038905074483724316),(141,8117553798961519894667),(142,747788327911460495553596801038),(143,86444948020647964447080479),(144,4594123668698086373045265703370791723213258777),(145,69823804979453880693768326),(147,76473450484243144698560669),(151,1254486696048898162694),(152,1302561),(153,343046002966317392799873628664603369537680),(155,8782714195670688714652947769983007),(156,139103321661585),(158,515043508537341656271311437958),(159,33),(160,7018293143788341619373527339065375),(163,8633941019883402027051),(167,41875103907943641952497364479131246614),(168,64987548258139110620332170),(169,560806112226162714636802317919660936527897),(171,8523413695980551921847),(172,589399967141250242280861625374190352990239),(173,104580717454789900361154586),(175,132506252378321),(176,1121523315976560841),(177,41376907140272082205924159075878920224),(178,1382800026556064457905028199057750219362140188),(179,136904298930380),(180,1139534415280079048),(181,17614157433571938891911315331521527814),(182,8855405529915917942896),(183,6775072593529606585026371066912782),(184,51016316426779123938551250401593988385049268740731902206528405518),(185,10588940040805330313248),(186,3711960759423111458087899108737055),(187,1121523864993980569),(191,1292601820317581372),(192,9298280541963484373208),(194,1260128232782524521199386660859652375734116377),(196,15089589791725851959306),(198,9335110959922830344349),(199,127008090218682),(200,136129065523966911064279942117222217105422),(201,68462705989461079513761997090720071712),(202,10588791429714879569951),(203,16617317571327355797035062049118683170),(204,23112771411143371946911439375888426362233774678048),(205,247603725516224686323537100806),(206,5111721883151878862502224338812959),(207,32155846220104105056024217900511593667868758376479),(208,5050916748228279694518374927654944),(209,16107044910),(210,990912328303599755),(211,29318849468124207614500886),(213,9335174027361318961352),(214,911158025053197449290488053794),(215,96722920790031218923503648),(216,1121523315909517519),(217,27808651527870649867649038),(218,343044505901186507170323757452610307833870),(219,136903762043084),(220,9187491979584224264337),(222,76473745650166570851860680),(224,8265006138415519318049),(225,66498779098929819039178891),(227,12987070831176561827872),(228,8276094665860160089348510792810521),(234,309514329630174497402702397472),(238,18136064199188363872485390),(239,136129065524031290294843721980588562006022),(240,19647258430245742634549270),(242,554663031141271690275927089166),(248,121510733349021),(252,1058456975187476648),(253,9335174031760506552529),(254,542281209981927381692559122446),(255,309514329630138465305336471566),(256,1062978719373975691),(257,72544146400065821831536775),(258,136903761952921),(259,766322608178010415645745852732874846604558307564498042890),(260,139103053611165),(261,1085497266796888209),(262,4543735167950942730439379034308634),(264,986403230916870298),(265,1040451924875534483),(266,1139531116342493384),(268,123709286916241),(271,1085491220020134100),(274,1013428126544494616),(277,1139534415212970144),(278,995413729243398294),(280,11327897825714555488300619905713611238129463975961),(281,9187491980133442781341),(282,9187577559523090161840),(283,9298280541963484070064),(290,91819019944070),(291,98967590625448),(293,124804368777350),(294,8043645209524696244251),(295,9335043393282223874154),(296,1040455773166428295),(298,14905419600110310195234),(299,92918531571846),(300,626472924402976964624937893966),(301,9187564043225575891120),(303,986399382491603098),(307,1917155),(309,161630893957126),(310,1121523314097250473),(313,1121523315238051975),(315,1040455773166362759),(317,819750800968704134),(318,1884319),(320,19647110820264355939172366),(322,3568530334905864208099545302053484225104183310),(323,626472924366164547869290889416),(325,1139539913509396685),(326,8782530966035846037480816169443342),(327,123709890977992),(328,1139543210299138205),(331,102266662445202),(332,9150666051479267893455),(338,128103306305670),(339,1121520013012082833),(343,7383693401798483610300884095459404),(346,136901546549337),(347,34155991763780352531103776),(348,132505379938449),(354,75264155635160452833616006),(355,117269973917192983598030929),(361,1121523315238314134),(363,1823976541990764550),(365,106390084321065885076414496),(368,1058470170803470504),(370,4868293345967713892567445568340104),(372,42041298039091981039655947453574930446),(374,792352958149339777467081490464),(376,1139534415279677585),(383,1841990940500246534),(384,15101272246),(391,616563962704975440806330900527),(400,98967926169768),(401,75264118786712700137881800),(403,11806749435231946006560),(404,139104932995265),(406,129206643695786),(407,1053944579600277547),(409,1121528812594897041),(412,9335137998014544224463),(413,1080969475564880016),(414,76473561092630749182853276),(416,828762947891413043),(421,9335174030111171772494),(425,98967590600871),(427,819742553893200006),(430,75263602214811197378969750),(435,9335174025161289031864),(437,73751411801025943633633427),(446,1765442393500614680),(450,1008905284121591904),(451,9335174030110903435477),(454,9335174024063186772175),(455,1139547609620979900),(457,9335174030109829619916),(458,981886983817388059),(459,1085494517749325969),(462,118207701319704),(463,616566985831266862540575596744),(465,9335137985368885264541),(469,1139539913039519931),(476,1414162722144362522),(480,1121523315909451962),(485,1085495068377948360),(486,1139547609352282265),(488,1139535512979595432),(490,9187564045424532250829),(491,9335137998015014060238),(492,9298280541963484373192),(494,8523413693781259894935),(495,86446239720617418101612566),(496,9335137998015416565948),(500,9187564043223227007144),(506,1787984033285242952),(513,8670987648569691291822),(517,1139547610023469201),(518,927841589400035343),(519,1121528813467689120),(520,1040449725651321031),(521,189339823433544426766560141252318317118371581629046936),(522,1121528813467697312),(524,37389000053846286974290467902796742801),(525,42041602290094036923115258635026047115),(526,517287690242628605853346771535619414253600),(527,1769969634775760968),(530,123709756219537),(532,1040455223813529757),(534,1139543212648005808),(537,179225227747334),(543,1121528813467205789),(548,1035947225669755014),(555,2292159902540046377447467346436130),(558,1747451636638908488),(559,111225787599529900205940815),(565,18136064199188913963876374),(567,1445699466153213966),(569,1080969473349263407),(574,11584848044704326213661),(576,5050901892951276789328367901163670),(578,12175328519691929477130),(581,1040453024387555530),(590,37783211994024354503131168),(596,1837523629186318408),(605,1751918947952836614),(606,1040449724912812182),(613,9187518998982964994201),(616,15089702383366206349318),(619,15053106169082507141192),(628,2535581007247792759326507889188896),(630,14942074387581001416719),(631,14351832620417824284678),(634,37480722275694266527842348),(635,15052993577442018426905),(640,1022662088029581465168818470943),(642,3689749681293335527448),(649,14315123814493904920648),(650,1008923428546789520),(651,9335174030106943537182),(652,16617317561419300461217300369379508230),(660,9335174030109896532046),(661,9335174029561348718773),(664,4868288394206338693908301862920218),(665,8523377664983972364434),(667,75264524664630714949877934),(668,1062960574949048426),(673,4868253730072293132584077790273550),(675,75264524642103368145567896),(676,927841588460380175),(683,119310837670039),(703,1139547610023633080),(706,1139531116678127770),(710,1139539913106628796),(715,114860719424487787185266717),(717,279803768724232379098615513114),(721,14832787611),(755,1139547609218121885),(761,75264524637605818181296335),(765,5111746643766496111482519551737903),(772,264943046905883795369207521306),(773,1884387),(774,129757607059595),(780,9335174032310597722319),(790,76171514199765411257778348),(791,197919140020264),(803,616564265785070719723181228206),(806,13355929156955920621615),(835,9298244509318241820880),(838,113813212414094),(846,127558852329543),(849,1044962122311327951),(858,616564265785070719723181252782),(863,29319845686888028321480733),(865,343044507239979073989135416893476788502544),(866,138554908500148),(867,1080959577744744497),(882,75263934278739563174346897),(899,15089887040847405711394),(900,279807093454649707523289243680),(901,3514655),(903,120960977551387),(909,14206428078128464511811598),(911,7600923335263932358715),(914,14499591230488700059682),(926,3547423),(927,14647165183078376472610),(929,3187015),(930,6125535305539773151177804836323362),(932,120960977133715),(936,3350823),(939,309514329630048393312789061646),(941,3481903),(943,34155991687194967395319822),(944,8043708243427744768027),(945,3383611),(948,5111736740245000817941400785379360),(949,1121528813870096557),(956,3547457),(959,343044507442738779007729504566237886537760),(960,711649014735487006),(961,126453636219014),(963,1080944184179867760),(966,810742502202245148),(967,3187019),(971,1139531116610969805),(973,3481935),(976,129206173704365),(977,1022604971449958754996294475818),(978,10551893412126692425745),(979,37782326473739374294351901),(981,1085496717980950733),(993,9187523510829668040878),(994,3383659),(996,1121528812259319953),(998,1085496716369961130),(1004,8855419042361449373723),(1007,138555176919241),(1008,34156139261156903793066016),(1010,24181431311140196295327758),(1013,3416445),(1015,9335174029561080512725),(1017,6775032974612055878588697816588305),(1018,24181431293125797785845777),(1020,616562149279289524306938699809),(1037,616566683415326501548720767120),(1047,10551893420373096783894),(1096,100065357152390),(1100,864771402066083904),(1101,9298244509318241714317),(1103,927821796849270862),(1109,1008886590141939808),(1110,1121530462130856087),(1116,309519165813032273038830600224),(1118,1139543211641249949),(1122,75264487699076176057335889),(1126,8560329705972183736494),(1131,76473745654662473696542925),(1134,9335137988668561154249),(1184,23878683284360327426474001),(1202,747778050492341194612722188326),(1238,13429788191944845393964),(1241,12322934001327489499206),(1244,11142342353119804121105),(1245,3383583),(1248,19647258389713345988214801),(1249,10551947470165694996502),(1250,6420237140058287759494),(1252,8523364152535823220878),(1256,3383599),(1257,12986944725439260139551),(1258,1035947773545144347),(1261,1121520016703488160),(1264,1013429777355890889),(1265,8265136755452319170704),(1271,8486475169637500330190),(1272,309519165923712734181814820878),(1273,11806425149669892284448),(1274,2482463),(1275,8855301948774091194429),(1277,10551947470165694996494),(1278,131952738099312),(1279,11142315338119512449038),(1280,1008911880251637793),(1281,9298167939323516395550),(1283,14508844018487257410519054),(1284,19647258443765338347929626),(1286,1139543212648366288),(1287,9335174030111171870889),(1288,1121516168412782793),(1289,1044962122311065775),(1291,19647258394216945615552526),(1299,1121528814205984944),(1300,3514721),(1301,3579082724901046706193),(1302,309514329630138468605683433504),(1307,707150362641645626),(1308,3383643),(1310,4612208486017445355549),(1311,3416379),(1313,9187559539076192723097),(1315,594245071879327059109264850984),(1322,19647110820272602746191886),(1326,75264635322574959376261330),(1327,3547439),(1334,986407080079843475),(1337,19647258394225192422604814),(1338,3383631),(1340,3416411),(1342,1135044010932404336),(1344,309517351944682983435171766286),(1346,62871780463815627174445190),(1347,990912328639283339),(1350,1035930179346112573),(1351,123616834470152191827386402),(1352,19647110820264355939139598),(1353,14508844000472858901004302),(1354,9334975834338937225364),(1355,972895731307700371),(1356,132505111175335),(1357,1035930179481075739),(1359,37781108803955435071840278),(1360,3481969),(1361,94902890714776554564698127),(1362,1135030266030686301),(1366,94905289007684416478355482),(1368,34156139369243293977493518),(1372,7084382987553988771984),(1374,9298280541963685331113),(1376,8523382168583599734931),(1377,11142315338119445266446),(1379,19647258394225192691040270),(1380,542281209391555010140188172302),(1381,1139539913509036205),(1384,129207784136843),(1388,1139543212648317098),(1390,139104060407989),(1392,3416427),(1396,1121528813870317752),(1398,1121523315305357481),(1402,8855450584058294812829),(1407,8486488680436113793171),(1412,1139539913106366621),(1415,817074581993870206836018864138),(1418,120410617782426),(1420,1135044011470029001),(1422,7084401006900703273116),(1423,37781108803955435071840270),(1425,96718677547955175890878481),(1430,148570637919755583192276615182),(1434,136903694032953),(1436,9187577558973267247304),(1439,1135044010866049236),(1441,1072128616654514500039738646542),(1442,139104060407869),(1446,86446239720617418101612558),(1447,29319845722916825407553568),(1449,1139539913039519898),(1450,1058466322915647686),(1451,75264524642109967228846253),(1454,8154384215269987958920),(1456,1558361475721682970),(1458,1080977172481187921),(1459,127007620407462),(1460,1292566082363932698),(1461,1121520016703504534),(1462,1085491219147604110),(1466,9298244509318241714379),(1469,1121528813870252208),(1473,562999986770894877),(1474,29319698112917294823981070),(1475,11806479192865622065184),(1476,10551803340134145040406),(1477,9187582057624823603383),(1480,1040449725517127830),(1481,11585037196439035723823),(1484,29319845736440270149648410),(1486,1121528812863414441),(1487,1139539913509298381),(1488,29319698112917294823981078),(1491,1058460275534569670),(1492,264946673867810079443064709137),(1494,118761685926023),(1495,76473450479738993235148974),(1496,623997044324473749823011897524),(1498,626472924402985975673557475504),(1501,8486475169637500305608),(1506,1121520017039089872),(1507,34155991763778153507848224),(1509,9335174030110903435433),(1510,1121523315976364201),(1512,8560329705974331482318),(1513,1121523315305160857),(1514,1121530463808970968),(1515,129758143275051),(1516,94904624852840169098043423),(1517,34156139369260888915304480),(1519,9335151492319476555933),(1520,1013428676904624273),(1521,1058466873409683661),(1522,1121523315305275561),(1529,129758144512075),(1531,1121528814205984976),(1533,34155069322960886986653713),(1534,1139534414541709485),(1538,38884462676264130927647717288361721888),(1540,34155991687204313848209440),(1541,864778000343236641),(1545,981884781506191435),(1547,9298240006267967611082),(1549,136903694131257),(1550,118761684787223),(1551,76171514195260714266558664),(1554,8080601732130087682126),(1556,1139547610493149365),(1557,29319808829428677921341469),(1558,11806208973589042167833),(1562,13577366650333239771216),(1564,9187564043226314375342),(1565,34155991687204313848217632),(1567,1139547610761617589),(1569,544757697290793403921059741836),(1570,100067639132328),(1579,1139547610761887925),(1583,981903480452710598),(1584,1040451375187288265),(1586,1121523315976626377),(1587,132506990485703),(1589,1085495067505336465),(1590,1044962120432017577),(1593,127558852821063),(1597,11806479192865622130720),(1601,71335294236808805858263178),(1603,1058466873409265803),(1604,1121528813870252205),(1605,1044962121572728967),(1606,120960977551507),(1607,1139544860908757149),(1608,1040450275608019079),(1609,29319845686869884500394006),(1610,12953501726),(1612,940910601039015841510602686524),(1614,13577366650333038387277),(1618,120960977158219),(1622,1040450275608289415),(1630,5050916748228279694518374927663136),(1631,262473513392659557448776220682),(1632,1040450275608092807),(1638,70427603630808318149271692),(1639,75264524642109967430238414),(1641,1135044010866090200),(1644,139102986313901),(1647,1531950),(1649,1139539913106604205),(1650,129758144315435),(1652,10551947455322220896270),(1654,7600896314764337471503),(1657,708167596529302768272017711126),(1660,972895730300936330),(1661,8265082710607321956496),(1663,70730278001249820706267283),(1664,69823804979453883109982342),(1665,11806208973588706598929),(1671,1040455773166624934),(1673,76473561110659443088392348),(1674,1121528263040491673),(1675,8855274904080005603375),(1680,19647258394225192691089440),(1685,15033688160),(1687,1121528813870399654),(1692,1080962878159519856),(1694,1121528814205796553),(1696,927828394320977935),(1697,13577312602188029493265),(1698,136904768463029),(1699,7600896314770914394139),(1700,8855274911783164182555),(1702,8043708259925788049435),(1703,12322934001327489499150),(1704,7600923336362504347663),(1705,810742502202261534),(1707,1008911880251736097),(1710,9335174030110903369933),(1711,1080981022584717456),(1713,1139543212648366256),(1714,12322906976431257542726),(1719,1058466873409249419),(1720,12987016787981905813536),(1723,69521278381151396816339144),(1724,1139544861982810317),(1726,104576031409769848825667615),(1728,1121523315976298665),(1729,1080987069696835665),(1730,827016490425814969464474263622),(1735,8597218685024632193230),(1736,134704805863570),(1737,8892344068353730928655),(1738,1013431425616298014),(1739,9298240006262598221958),(1744,124806650757288),(1746,76171514195260714602135752),(1749,990912328102273181),(1751,2398328957001978265617),(1753,9335137999111572586664),(1754,9187518995133734576262),(1756,15200680128819680116784),(1757,1135044010865787060),(1758,3579078221848289452046),(1759,1121521114201645228),(1761,5801308950768048777645503533146144),(1762,927840490828922958),(1764,8634004010904221769771),(1765,15237492522483032907790),(1766,75264524642109965081100456),(1767,542278794823679445675146977338),(1768,225322920576877649162462814222),(1769,126455918198952),(1771,12322861933837510909966),(1774,11806425149670160719904),(1775,8265069173412978876431),(1779,747786513489713412628992614414),(1780,8855491099955487432747),(1783,1058470171944280203),(1784,1414224295265525786),(1785,11143157505202449629224),(1786,1008911880251703329),(1788,106390084321065885076029457),(1795,1121530463808970936),(1797,127008760971369),(1799,86445796980738653493125146),(1801,34155069282443883503108113),(1803,13577312602188029632529),(1805,792729752825872427),(1806,981883686357368922),(1808,12765583798204147130397),(1812,1139547609419407541),(1814,9298086840441269624910),(1818,75264192533143952200892568),(1821,9298239962829606887517),(1824,7464550728467797728579036809797680),(1826,76473450479738993033724076),(1827,14508844018487257410486286),(1830,8117414155483744403483),(1831,708167595791243854139286085654),(1836,708174246064032542235635736590),(1845,1040455771018895529),(1848,435805674616520401644369838214),(1851,1139543211977072800),(1852,279806791223248854758038175773),(1853,981871590654828571),(1868,7084401006901038776476),(1879,777488611213829415970521333810),(1880,8560329700476840362167),(1881,8560329700476840386743),(1882,8892371093803612315831),(1887,123709622509772),(1888,70730683838633239379574991),(1889,11142342363015744405542),(1892,981903480452710471),(1894,623997044324487282064853745838),(1900,1080980472493310064),(1903,954879131560116373),(1904,5111761487560843624708091878440992),(1906,12765561280206010277919),(1913,264946977058585738679398121486),(1915,8855419053355559501905),(1916,5801323809674264364125649811922976),(1918,12987016787981637378080),(1922,747788326878469900157426458666),(1934,14020088509750529499165),(1935,100953275899579284265820174),(1936,9298280541963484332243),(1942,3407841001077535926276414782881841),(1943,9335174030110903509197),(1945,1499182),(1946,11806740428032691372064),(1949,37222603098597378193688949778312970376),(1951,12322785372643577421855),(1952,12986944727088460570656),(1954,29319808793399880902377501),(1955,10551803340134145040398),(1959,9187564045425672847533),(1960,60486364449180741304786930597185806368),(1963,12322780866295170981919),(1965,1139539912234213546),(1972,9187564043226247192749),(1973,139102986379445),(1974,1139547609688113333),(1979,1302574),(1982,16107430000),(1984,12885426222),(1985,100610615795727),(1989,76473745654671270729228504),(1990,27506087995559712257204238),(1991,4564076983260720467581598351704078),(1995,1139539913509404845),(1996,1058466322848489614),(1997,4746640986771170021427282699731089),(2001,264946674421302465400494309390),(2003,12322933991431280402446),(2004,1121523865665069209),(2005,95662813470735),(2009,1139547611097399374),(2015,39881383643377746458808254021031510048),(2020,51683349887643250088689678),(2021,9298140911124588765262),(2022,8855364983772758269967),(2024,8855365002463449587776),(2025,8855274878243026100282),(2032,13577312604387119996975),(2034,1121528813870227632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521676 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1de40ac8b871201 0x840ce819f0f76 0x2cfc18285650afa 0x1f7c28885151fca) (w 0x7c0cc813309b2 0x566004863103a6 0x28340fd86bb0571 0x6dc01441998ce2)) (q (w 0x2fdc1cb867307d2 0x3d3c1f440299912 0x53c5d88b9d01ce 0xddc1b1854f006a) (w 0x157c5748bd50252 0xae41ec856f1e42 0x7c01484d90fbe 0x24318819903a6))) (q (q (w 0xe1c04a40e782b2 0x27d45a6414f836e 0x8fc6a08c4305ee 0x1dac18e8177000a) (w 0xa4c62b835301c2 0x19f425984b7060a 0x53c2138fe51aba 0x9a431881d318ca)) (q (w 0x2ae2070c0091a5e 0x333c5bd8ae90056 0x5663188bd116ae 0x2dec54c82fd0669) (w 0x9846dd419d9912 0xa4c17e836d066a 0x144459f8fe50042 0x3194070819d0a2a)))) (q (q (q (w 0x99c697863102b2 0x3732070c00901ce 0xe5c1f483251852 0x6763188c8916f6) (w 0xae45e8856f070d 0x17ea0cec631033a 0x67e552805d169e 0x2be4a980a5015d)) (q (w 0x250c4b783b70c11 0xedc53941a9920a 0x6a424e89071bbe 0x67c0e78179015e) (w 0x159470386b706d2 0x1476687c306da 0xc14192865f1a8a 0x2fdc44d839707d2))) (q (q (w 0x9a40e98c8916f6 0x18c4310842f1a5e 0x6740228c6507b2 0x24073826701c2) (w 0x4a41b98034815f 0xae42b78f210abe 0x67402280af09b2 0x39c1338d2f01c2)) (q (w 0x252057c00903a6 0x1bbc25680e18d76 0x336417182e70f42 0x39e31b8639067e) (w 0x1dc44dd810d1c1d 0x39c36c83770812 0x24182833b07f2 0x4a464988ec81cf))))) (q (q (q (q (w 0x344c33b853f045a 0x8241ca8e990dde 0x3dac622419f8b62 0x1cc063419f833e) (w 0x187418186590406 0x2b2c15e86790736 0x74c1fc819f04c2 0x18e431b80af1b06)) (q (w 0x1f6414040738012 0x143638d411812 0x74c36a837700e6 0x18ac05780e71b06) (w 0x3e5c12340738012 0x186c32a8657095a 0x1aec04a8c5f0cee 0x18e431b80730d7a))) (q (q (w 0x23b2039c01f0012 0x16c447b88010182 0x29d47d340c186ee 0x23dc40088e70a92) (w 0x1632063c4050ee2 0xfe406383af0182 0x3b7c54a40c186ee 0xa042af8179072a)) (q (w 0x35046df8d1506de 0x1436387c307fe 0x317c04a842f0182 0xddc05781d318c2) (w 0x1b4435d86bd0db2 0x1ce00f800900e6 0x200447380d90fa5 0x1444b840c181b6)))) (q (q (q (w 0x3cfc6f340518fb2 0x1f743e98a5f14ea 0x143638d410d26 0x317c21780c107f2) (w 0x1aec315800903a6 0x302063c0090daa 0xddc61d86c707f2 0x24315801f018e)) (q (w 0x4343fa405180a2 0x2e2c060c80111ce 0x99c0048c5f085e 0x1b6436886bb003e) (w 0x74c0398c0500a2 0x14600480af1b06 0x1ce5e387d91709 0x25fc14687dd1c2d))) (q (q (w 0x22a44bb8945101e 0x143638d4100e6 0x82039cd8303a6 0x39e03980c787f2) (w 0x2bc02885650c56 0x297c089828c833f 0x3f41d7818c8227 0x274c074880f041a)) (q (w 0x350430781130f76 0x74c00286c700e6 0x15e40db80c71b06 0x240288565015e) (w 0x35043078112818f 0x1436380730f76 0x99c6028a1313a6 0x67c010801f018e)))))) (q (q (q (q (q (w 0x360c0e980510aca 0x262c00b4051815e 0x5e4b889a7116e 0xadc3e980d91f95) (w 0x1b1c36180170d26 0x1ce0578d83000a 0x260c4bf83b71c25 0x241c4a280e9101e)) (q (w 0x23ac0ff88e0818f 0x2a4a0c6c8fb0a92 0xc2828a5502ba 0x17dc25384590a6a) (w 0x1eec3ee8fe113a6 0x1b0c3078113002e 0x1436380731a82 0x360c063801f03a6))) (q (q (w 0x31c0c683f9015e 0x5e0578d8300a2 0x5c057856501cd 0x1b1c6a0811280e7) (w 0x1cc30783f9000a 0x15944e987bb0042 0x360c02880c7002e 0x1bca00bc0af03a6)) (q (w 0x1461d789f70412 0x1ac452385b30365 0x101420383a50512 0x28fc3b88c2d00a2) (w 0xb2c33c87351376 0x3f3426d84df0222 0x253c4888d391076 0x1ce77b81d30fb2)))) (q (q (q (w 0xde438384f702e1 0x31e188828106f6 0x336417282090479 0xb2c06380931e76) (w 0x22746a68dc5105a 0x74c27084e7128e 0x18e431b84d90db6 0x191400280af1dee)) (q (w 0x5c05780730012 0x1400486390c6e 0x28fc3588bd8818f 0x44423d87351f1a) (w 0x253c488899f1f9a 0x82466c40e783a6 0x2824049871f1e76 0x37144a682b3140e))) (q (q (w 0x138418889011a9a 0x1431b84d903a6 0xfe465682a5018e 0x2d9471484cb0c72) (w 0x39c00480af002e 0xfe41528005018e 0x2d947148cad0996 0x31e00480af1dee)) (q (w 0x5c639f87cb1ea1 0xdec1bc87710d1e 0xa3414089bb0fba 0x377c77c8311140e) (w 0xe7416583f9000a 0x74c71484cb070a 0x22a448386390c56 0x25fc074894512ee))))) (q (q (q (q (w 0x25144bf84dd11da 0x7c0578009018e 0x1ebc02986ec818f 0x76407389bb0cee) (w 0x138405287d91db2 0x323c6e240539dee 0x30ac428820917be 0x14c480830f036e)) (q (w 0x18e431b84d91dee 0x142b786c90aca 0x6b2029c00907f2 0xaac1bd837902e2) (w 0x281c1408aa10ee2 0x137418887391376 0x3a44bf839d13f6 0x22a44bb894512ce))) (q (q (w 0x14c0b8cddf120e 0x2bc0e983f9000a 0x8406380090afa 0x39a029c01f018e) (w 0x17d2039cef700e6 0x4ac28c84bb0a26 0x2844dd8a291386 0xa043b88777013a)) (q (w 0x240444e8d4d105a 0x13ac18889f3128e 0x1cc063c1d309c2 0x318477b83f9000a) (w 0x6360048be50996 0x146ef83110501 0x634074897f07f2 0x1b641bb80af03a6)))) (q (q (q (w 0x318404a849f0d7a 0x2402986d10d76 0x6345b288ec831b 0xd041d2418d815e) (w 0x14451f8557033f 0xe2433b87350c4e 0x1cc073811113fa 0x1f644a789111db2)) (q (w 0x1ce77b80091852 0x28245a782ab032d 0x14742d98b9881cf 0x39c1d987070952) (w 0x20b4063837b06f2 0x251c480889d1a9a 0x138427384eb0622 0x159477b807303a6))) (q (q (w 0x74c1fc800502e2 0x15e42b78053015e 0x84004818d0afa 0x592029c01f031a) (w 0x224c48888270002 0x22b2039c0a51212 0x10bc62f85610d76 0x44439c879b098e)) (q (w 0x132c36d8dbd00e6 0xacc7234073814a 0x3024188823102ba 0x20c44b882cb020a) (w 0x241445289691c3a 0x2f9436d80a500e6 0x1fa039c4cb1c52 0xdec1bc82b70e0e))))))) (q (q (q (q (q (q (w 0xc4416585690ace 0x20b46e281051812 0x250c4a3894f113a 0x132c7148be500e6) (w 0x1cf44f98e5880e7 0x29479f879f0ef2 0x33cc28c89d280ff 0x27405089bb1452)) (q (w 0x27cc14087710eee 0x22746a6882d0622 0x10bc24f807f129e 0xddc35d8c5f012a) (w 0x183c31586d90da2 0x132c63081d300e6 0x11dc6728dd080e7 0x443f283110cf2))) (q (q (w 0x259c074897f070a 0x1cc6ef8907128a 0x2f9471483f9000a 0x3f345c2407383a6) (w 0x3d4203fc1d30fb2 0x20b40c487450f9e 0x33b4052809d113a 0x183c1aa82d90226)) (q (w 0x4144f98ddd1fc2 0x6dc24f807f0622 0x297c39e8aa119e6 0x274c3dd87b50ef2) (w 0x1fe2be856503a6 0xc446e8867717ad 0x377c0db80110fca 0x25144b380e912fe)))) (q (q (q (w 0xfe4002807f120e 0x4600f81d300e6 0x2a3c28f834501fd 0x12a428c84bb022a) (w 0x77c0c285b50a26 0x42b3809f0146 0x82412740018ad2 0x36f43f2884908f6)) (q (w 0x113c5848d8480e7 0x16e43cd85051092 0x1ce42d885b30b6a 0xc0a03fc9c31926) (w 0x3d430f88910576 0x1fc094812f0ac2 0x1cc049809f0146 0xf341018c450636))) (q (q (w 0x18e44478001104a 0x186c5f9859e818f 0x157c2b081410a36 0x1ebc094865f1472) (w 0x31c4e98ba117b6 0x43447588ef0c56 0x31e630801111c2 0x3642073c01111c1)) (q (w 0x4a4097855f01ea 0x3d403f8ba081eb 0x554039809f0146 0x1b4435e8e35188a) (w 0x101203fc88f11d6 0x24c3bc8b5d168a 0x19dc4e98b850f76 0xa8441282670002))))) (q (q (q (q (w 0x1fc1cc8d81063e 0x1b641bb88eb111e 0x318436886bb012a 0x31c073810d11de) (w 0x5c029801111ee 0x4447380af0012 0xffc00480af00a6 0x14c00881d311da)) (q (w 0x440108009015e 0x7c00480af00a6 0xfe47d587568003 0x13844d38911076e) (w 0xedc0648f348023 0x253c48089531f96 0x4677b8011002f 0x260c4bf83b702e9))) (q (q (w 0x14e483894512ce 0x17dc3dd83f9026d 0x241448a89110b6e 0x7fa03fc9091126) (w 0x31e4b889a71f06 0x28b44dd88bf008d 0xfe400283110222 0x62405181da81cf)) (q (w 0x135a07ac18709a2 0x140479f88b908a2 0x17dc1fc80050622 0x1dc43bb8a751452) (w 0x25a44ba83b71e6a 0x1fc06380e7114a 0x1fc00b894280ff 0x2d82008c0530022)))) (q (q (q (w 0x843d7855f1472 0x3dc00f85f70252 0x23ec475818b0b6e 0x444768b6511c2) (w 0x2402000c0af0002 0x3e0c77940119fa6 0x1ab415740178316 0x14e53c8ae11afa)) (q (w 0x1f2c0298735023d 0x261400b85b307ea 0x136c26f868b132e 0x11ec7c187e4802f) (w 0x252c00b818b132e 0x182c36d83d7121a 0x1d5c7c1894a802f 0x5c486899d076e))) (q (q (w 0x44b640178002 0xc440234017802e 0x4444dd89991162 0x44a5890d1e66) (w 0x5e000896d002e 0x1eec39e8f1f03b5 0x25ea029c7af14ea 0x23ca00bc0170002)) (q (w 0x7e2000c0170002 0x10bc2d88ce30206 0x375c79f85f708ee 0x1364146879f0f76) (w 0x283461483051006 0x224c4848d630332 0x5e1fc80050c62 0x1fe1ec85790301)))))) (q (q (q (q (q (w 0x3c84057c48d036d 0x31e03f85ab0b5a 0x1742b28cad146d 0x39e48a8cbd0bea) (w 0x28dc07bc2791915 0x1ebc07385c71096 0x31c0bc81d91376 0x245400486310b26)) (q (w 0x33b40048017003e 0x24040e983f9000a 0xba42a98c38802f 0x39e632842f01e2) (w 0x2b242d384d916e9 0x3fe3188c390aa6 0x8d40db86c50abd 0x1fc07f41039fca))) (q (q (w 0x99c3108a1301ce 0x6740ac40ff8c62 0x1467680ff008a 0x24040e982671426) (w 0x5e00b80090c62 0x274c3498dbf0569 0x8c43dd87dd0596 0x17c1888827051a)) (q (w 0xfe40028d1519da 0x224c48481d30db6 0x191400889111202 0x15946568dce808b) (w 0x13144e985f708ee 0xc44146879f0f76 0x224c48483f9000a 0x33b4799405f9222)))) (q (q (q (w 0x74c022891500be 0x5c00889010012 0x18ac32340458002 0x274c349842f0aca) (w 0x1e7c3dd87dd1e7e 0x146768311051a 0x224c48481d307f2 0x2402282671202)) (q (w 0x400b80111222 0x15947584011803e 0x1eec79f89d3085e 0x297c14240178f3e) (w 0xc1426c80170ef2 0x2943388d63141a 0x1882022c3f9000a 0x11402fc26701ce))) (q (q (w 0x18c41fc8005014a 0x13640148132808b 0x2940ec873d002e 0x31c1fc8179000a) (w 0x29407f41158c62 0x4541338a13000a 0x400f8631008a 0x1c3c05340458012)) (q (w 0x140788d5d0956 0xfe42b28579036e 0x3dc61240a79f66 0x40a07fc631018e) (w 0xc1411b825b06e2 0x1415981159a42 0x25346978a1304d2 0x68471680ff04ce))))) (q (q (q (q (w 0x18c40538953076e 0x40e98045003e 0xcda022c0110012 0x125c67140a799b2) (w 0x38a43c38d3901ff 0x35e208fc059195a 0x4ce0db86c90cee 0x38a412580ff1b41)) (q (w 0x3c40998cad14da 0x3c207fc6370c72 0x47c1b6836f097a 0x12fa09bcbe50db2) (w 0x3c433b848d011a 0x138409b8579036e 0x4de61484d91b06 0xb4c5a983111db1))) (q (q (w 0x7640948179012e 0x1de452f873d105e 0x4dc56480170a42 0xfe400280a50022) (w 0x7f200bc0090002 0x47c170800f02a2 0x3c4714828b1f2e 0x18dc31c813301fe)) (q (w 0xfe400280a5002e 0x3332007c0090002 0x1e1c08d8085047a 0x3c41fc8251014e) (w 0x13646c184e100b2 0x6f41338bcd1a2a 0x240e9863701e2 0x1a47388530802f)))) (q (q (q (w 0x16b46a4823d00de 0x37a43c3848f0236 0xf741ae406983a6 0x1d7c2b2837704d2) (w 0x1a418881051812 0xfe40028251014e 0x2407881bd179a 0x5c56480010a4e)) (q (w 0x29468a862b0c6e 0x99c00083f9000a 0x5e0048045001e 0x3524034c19110c1) (w 0xf9411e8064810b 0x6f404686830de6 0x25e2bc86b480cb 0x360c27080651a71))) (q (q (w 0x154c3e1406589b2 0x19456480a78c42 0x5c614809701e2 0x2940078267179a) (w 0x74c1fc80051a2a 0x3e02280090002 0x5e2d881f101ad 0x1966a48e3b0369)) (q (w 0x1cd451f86cf033d 0x5b40bc8cad03b2 0x19408d806701d6 0x18dc32281d3002e) (w 0x18747c18a7d076e 0x2b4460b85ac802f 0x5c1288d97092e 0x44c3ee401780b2)))))))) (q (q (q (q (q (q (q (w 0xc4445c86931326 0x138479980d7814a 0x5e004862b002e 0x1b5c4dd86b702a5) (w 0x189c0948371105e 0x7c42bc843905a6 0x35bc08fc6450b62 0x5dc052883b00ca)) (q (w 0x269c3c383f9000a 0x138426f80591316 0x4de07b864503a6 0x35bc05e844b023d) (w 0x5dc052883b00ca 0x1e1c24b83f9000a 0x74c02c898b134e 0x16600480f70c8a))) (q (q (w 0x121429a878f08b9 0x274c2fb844f0942 0x1eec02b8f3f098a 0x149c0898d970f3e) (w 0xc4406b81fd0c1e 0x1641fc8005014a 0x164c00b80f7026e 0x3c02280110012)) (q (w 0x21200bc0010c8a 0x22dc0e985b103e2 0x38ec03440599316 0x262c45b81d31a92) (w 0x1a612880ea80cb 0x1a2042c12b040d 0x99c02c80650236 0x1405280090c6e)))) (q (q (q (w 0x114007801707f2 0x35a02cc0010022 0xfe4002805909c2 0x16600780110c56) (w 0xc1c41789bb0241 0x15c56380850616 0x269c034883b076e 0x99c45b898b1bd2)) (q (w 0x31cc79f4065814a 0x35c30781130f3e 0x29403284e10622 0x99c509800502ee) (w 0x24007801700b2 0x7c02280110002 0x3e5c7148dc4801f 0x18e407f813301e2))) (q (q (w 0xd9c63640178c6e 0x18346e28dbf0cee 0x30a424b85ad19c6 0x29b40578c8c80b3) (w 0x1645e682e080cb 0x30a4032889f092e 0x3aca02cc01701ee 0x5c02c80f10af2)) (q (w 0x1b843548eae802f 0x1a62d881f100b3 0x2160bc80671a8d 0x1426b84eb0209) (w 0xbfc09785190dc2 0x74354834507f2 0xe9c0eb83a500c2 0x3274034808503b2))))) (q (q (q (q (w 0x251c0e9862b0c6e 0x1dc43b189bb113a 0x1dd455087730fd6 0x5c4a983b71e6a) (w 0x189c1b886d6803b 0x15e421c82d30d6e 0x254c2d880690dc2 0x38b402c4061802e)) (q (w 0x1840328d971ade 0x1d8c3f5801d01ee 0xedc79a87710ee6 0x253c0e9801712a6) (w 0x1bcc3418dc4802f 0x1abc5c9401d8a56 0x3cd43b887630f46 0x3c40de801d075e))) (q (q (w 0xacc1338bcd129e 0x18dc04b401d929a 0x99c1fc8005003a 0x16fc35c8456803b) (w 0x326436f8c351c82 0x284c3f58aa10c56 0x3cd400287730eea 0x254c1db84e90cc2)) (q (w 0x5c133894d003a 0x7c44e894f128e 0x40048045001e 0xb74216400f8022) (w 0x465d78ad91c8a 0x22c442e8a9b0321 0x176c00bc1d3130a 0xe3c1d1401d8b62)))) (q (q (q (w 0xdd2022c3af151a 0x1e0c1c4814b04de 0x37c08d82971ba6 0x2a6c59640598522) (w 0x2504408805910ba 0xacc05281d3008a 0x143058011132e 0x2504408404587f2)) (q (w 0x19fc45e80d5151a 0x18ec5ce8e291ba6 0x265c15980450af2 0xfe43058011000a) (w 0x2944868aff003a 0x7c00483f9000a 0x14842b78bba803b 0x5c2e3885c808b))) (q (q (w 0x1662bc8b18802f 0x82a030cb6903b1 0x2540f885ad095e 0x2044182806102f2) (w 0xedc00b8941158e 0x1eac4cb899d0566 0x182c02c8045012a 0x241fc8005014a)) (q (w 0x4007801d121a 0x1284242401d803e 0x353c3ca8d71030e 0x14043dd81d913fe) (w 0x44c4dd89d114ea 0x140528311008e 0x26644c288b107f2 0x3c00e890d0b26)))))) (q (q (q (q (q (w 0x3e007894b0002 0x18ec69e80d30d41 0x95a00ec5b103e2 0x176c09380651ade) (w 0x3dc182880f01fa 0x446b181990ce2 0x377c02f83f90c62 0x25140e983f9000a)) (q (w 0x18b2008c0090c62 0xa43e686971b7e 0x1d424b8ad10c1a 0x1940bc88ab041a) (w 0x1fc31880c701ee 0x40a014c3f9000a 0xc1438d825b0252 0xacc6978ac704d2))) (q (q (w 0x377c014897d04ce 0x260c1db83f9000a 0x2400081d30022 0x22aa008c00f120e) (w 0x215c02685271ade 0xa60bc817b0232 0x6dc3e7849f1359 0xdec36c8707035a)) (q (w 0xa04155837706f2 0x22a407b8029140e 0xc4408987dd0db6 0x19141fc800512ee) (w 0xa2c32f81aa8053 0x18ac31b80ff0d1e 0xc4408987dd0052 0xa61fc800512ee)))) (q (q (q (w 0x61c0c1812d0335 0x391c1bc837b0766 0xacc7df8ac7140e 0xc44419802912fa) (w 0xfe40028d151bbe 0x25fc4bb88a903a6 0x215c240897c8053 0x3d1c4ff812902f2)) (q (w 0x377c188882f03b2 0x26ec4e883f9000a 0x260c1db8f350ee2 0x74c008897f0052) (w 0x251448380010012 0x3c4bd801f001e 0x664133819c801f 0x36cc51340118c62))) (q (q (w 0x2ba40158e350722 0xa631880211796 0x2d4513404587fe 0xedc1bb86b7009b) (w 0x23ec5748bd50056 0x1141ff802b8042 0x23cc470800903a6 0x3c4704045801e)) (q (w 0xc6406c804680bf 0x1b540dd8e9880c3 0x161429085510cf2 0x2540d586bb071e) (w 0x9cc622406981e2 0x2b746468ce30496 0x1a433b848d0402 0x1d6133802101e2))))) (q (q (q (q (w 0x33e41a986790401 0x1b44313826d0d7a 0xffc03a86370872 0x1a203ac02104ce) (w 0x26ca042c28b18ca 0x29d432481d7183a 0x11c3f08a091376 0x1c9427b837c815f)) (q (w 0x7845d08343151e 0x2d618b817b034e 0x28c12a834505ad 0x1d8c0ec83b908fa) (w 0xddc17687711376 0x2ac181861f0db2 0x1584293889100ae 0xc5c05a81290abe))) (q (q (w 0xb7c424817b015e 0x1a0c37983af07ca 0x311404682cb0636 0x3c40de849f1eda) (w 0x23bc6c0827718ca 0x223c47b80611002 0x8403a808511ea 0x11a046c00903a6)) (q (w 0x1418880a51b96 0x1d404288f5011a 0x223c01088f716ca 0x2360e9800911ce) (w 0x21614581b70109 0x17a051c6bd191d 0x4022800f011a 0x17e00788f3003e)))) (q (q (q (w 0x152c3a48a870495 0x148452e855f175a 0x2ae31b8094811b 0x11aa046c08d167e) (w 0x92c0bc80b11c36 0x21240f8811b04be 0xc54094810b016a 0x3b842b0855b060a)) (q (w 0x2cfc315861d0c36 0x1084213849f091a 0x8444788ef011a 0x238447d83b711ee) (w 0x2d94030880104ce 0x239c447802111ee 0x16fc00140af91c2 0x29cc3338d7108b2))) (q (q (w 0xc443848053004a 0x2c61db80a501ae 0x1540f8850f0121 0x42409a85ab162a) (w 0x149c0fe855f0126 0x1560e98def1b2e 0x33fc0a681c30935 0x254290855f0b52)) (q (w 0x306c36f409183e2 0x1f543bc87eb18f6 0x2cfc315845f0fba 0x2442138661076e) (w 0x15447a807b01a2 0x2bc6328d8104ee 0x18440080b1000a 0x8447d88f716ca))))))) (q (q (q (q (q (q (w 0x447388e1111e 0x24007805f008a 0x3c479801f03a6 0x1161f688f88003) (w 0x8e43018be1051d 0x16f435487a680ab 0x2314060405f947a 0x23ec2058329017e)) (q (w 0x158428d842f00be 0x212447583010abe 0xfb4470801f011e 0x3046af8ec880c3) (w 0xca405f88c5178a 0x1fac2cb88fb0816 0xf7c39a8a3f14f2 0x7c63080610252))) (q (q (w 0xc0447588e11092 0x18602283ed011e 0x1f9423b86490a71 0x16c432f8bc509b2) (w 0x11ac37086df0552 0x5ec58f83bd0d52 0x339203dc08f1092 0x26e419784770cf2)) (q (w 0x3db40028bfb188a 0xca42e783ef11ee 0x1e9439c875b15da 0x5ec18080551002) (w 0xfb4470808f1092 0x10bc46284c68123 0x157c2b085b11e42 0x1ec35481290dc2)))) (q (q (q (w 0x24447d8b1f077a 0x1ce43f5879b003e 0x20042a487a50e6a 0x2384424805502f6) (w 0x184047830111ce 0x23da030c3ed008a 0x23ec79085b70b36 0x442048c51b0042)) (q (w 0x2d941f78005032a 0x158421780910652 0x8447388eb0abe 0x31ac400409187da) (w 0x13645b284e30c62 0x3112057c3ed11ce 0x1405280730146 0x16c42dc884907de))) (q (q (w 0x4a405780351926 0x2bb400f8c610122 0x4344708021008a 0xfb447688eb11ce) (w 0x329201ac06103a6 0x10bc21c8f5701e2 0x1584290841080e7 0x1c3c0ec40918abe)) (q (w 0x1e7c2fb873d0b62 0x142068f3f00a6 0x149c448848f07de 0x2442b0855f085e) (w 0xfb447381d31922 0x4a400f80a3815e 0x23b40228021006a 0x532058c3ed00c2))))) (q (q (q (q (w 0x1e240aa8433002a 0x156c20f85050a4e 0x1314217844f0942 0x17e43cd85351e7e) (w 0x20bc02987390bee 0x28c1f78005081a 0x23bc473803503a6 0x23b402280af0042)) (q (w 0x7c05883ed00c2 0xd61258122802b 0x116065856f1391 0xfb4030c021031d) (w 0x2b0401a4015802a 0x1f400a40358026 0x18ac34e401587da 0xbdc6a18fa704d2))) (q (q (w 0x1f64888d171006 0x5600a83ed11e5 0x200c48a8df91221 0x319c5aa40a3920a) (w 0x2be19c80c30ce2 0x180a058ca110089 0xbbc13d40b59036 0x30617780c4817b)) (q (w 0xcd2061c2ef1389 0xbbc1ff40c585de 0x34e1778a8481a3 0x30e201fc2ef007d) (w 0xbbc68040d585de 0x37e1778dcc81af 0x3b3207ec2ef0805 0x3604002410385de)))) (q (q (q (w 0x42e13b80048213 0x2332086c2ef0a6d 0xbbc0d7411985de 0x4861778c82823f) (w 0x29a04bc2ef012d 0xbbc07340a785de 0xa6014800481cf 0x1b52002c02b0009)) (q (w 0x2a015c63701c2 0x5464a400b9b42 0x2e0c02f401587da 0x386286881080bf) (w 0x252068c01501a1 0x48e50881b70fde 0xe2093c22f054d 0xd2a01cc1ef0466))) (q (q (w 0x1072096c4c1173e 0x1d8c51487710fd2 0x24c058412f8ece 0x81401586d88267) (w 0x1bcc64381208057 0x48633b85d7091a 0x188c310829506cd 0x124400541358c72)) (q (w 0x4d47b6835305c2 0xa2c0428f9702ce 0x21ba005c0150b9e 0x5447e89070002) (w 0x2360db808c826b 0x4de00a81c10269 0x2ba45e9839107d1 0x3c842af4141840a)))))) (q (q (q (q (q (w 0x2cfa0a5c57d0276 0x18c40a0857d084e 0x54e32f81ac82a3 0x55600a80391815) (w 0x156a0acc423050d 0x3be0db815901de 0x3bc21084870429 0x8ac2818ebe81df)) (q (w 0x32a0aec22305e2 0x6dc2a341658afa 0x19f45e582950056 0x188c08680df0232) (w 0x87421f402b8c62 0x92c1228d2e81bf 0x46679988f2821b 0x4620b6c0c9170d))) (q (q (w 0x1120b8cf3300c2 0x5620bac0cd0842 0x149c5b54159884e 0xe340b44145828a) (w 0x2520b4c5751422 0x60e02c81b7152e 0x61600a8009110d 0x51a0c3c8f907f6)) (q (w 0x3440b84147802a 0x62e00a892481a3 0x61c5cf8123003d 0x6360b8860b01fa) (w 0x25b44ce85b702d9 0x182c07e89990622 0x634440897b02e2 0x28a0b6c90d0316)))) (q (q (q (w 0x24c05681130f76 0x23f448883111212 0x302051c171002a 0x640788f99009e) (w 0x30a027c0130922 0x2c42448f5b058a 0x5c400f804f019a 0x5b40c380d10166)) (q (w 0x64245801e809f 0x61c06880b30922 0x13640ff401982da 0x2c421e8093174e) (w 0x24b448e891b019a 0x5447e8871123e 0x64027816d030e 0x28c16280c0815b))) (q (q (w 0x7c06680b10912 0x2cc0b8886f120e 0x13c0b6818701a2 0x73402e40a38032) (w 0x14cc0948a17075e 0x30411f800d00de 0x2e9c162848b096e 0x10f404980cd0912)) (q (w 0xc4400f81650162 0x3440598171002a 0x64027816d030e 0x4cc00f40b1815a) (w 0x269c4b883b70eae 0x5b40c380b112fe 0x28c0568019009e 0x21dc03681d48163))))) (q (q (q (q (w 0x21ec43c88890622 0x2b405180b1110a 0x5b40b8804f0032 0x640b4801e8033) (w 0x5c430580fd030e 0x270427e8810809f 0x27546d283b7178a 0x25742ba89e1133a)) (q (w 0x13c0c5890d030e 0x640b8860b01fa 0xf040c3404f9102 0x6609f8019009e) (w 0xe60aa80390ff1 0x257407785270f05 0x61c00c80130166 0x1da44cb404f81a2))) (q (q (w 0x5c40c5804f00db 0x61c05980eb0032 0x17e2051c01301a2 0x1ac425d8b99058e) (w 0x270c5ec812b0a32 0x1ddc4dd87631452 0xd145ec40ad8ee2 0x9543ac84ed147e)) (q (w 0x2b44f9837b0e8a 0x28404e83b10766 0x374441c849f1412 0x26144bd896d13aa) (w 0xacc52181231162 0x26644cb895d0622 0x5c400c80d1030e 0x2204051818b121a)))) (q (q (q (w 0x62c0368998813b 0x1b604e801902e2 0x9a40ec89f51585 0x55c6878093049a) (w 0x5c4133891b02ea 0x5449388fd030e 0x276036801901a2 0x3042d8808b039d)) (q (w 0x3408385f5075e 0x2d340748f35019a 0xd42998b910fb2 0x7640ed81790252) (w 0x27443858a290ee2 0x9a4049811d0eba 0x32c68780450aca 0x2cc1338161003e))) (q (q (w 0x1b404e8171030e 0x22aa006c0d10032 0x3b0437b40358efe 0x2ac41d784d90cbe) (w 0x1b240498d21178e 0x55c134862b0aca 0x343c35180cb02ea 0x2224188826710ee)) (q (w 0x21ec44184e90566 0x21bc43e8871110a 0x61c00a806d001a 0x360b8801901a2) (w 0x61c027816912b9 0x340c383c1001a 0x61c1e089988033 0x5144ae4045801a))))))))) (q (q (q (q (q (q (q (w 0x34405980130f06 0x2672027c00d030e 0x1b64dd8771170e 0x13f45b581291c9d) (w 0x307c59c8bc50a82 0x5c42ba89e11b4a 0xc44036895d030e 0x5c4486804f0316)) (q (w 0xf040228019001a 0x21da00cc00d030e 0x340c388810362 0x2672006c13f0032) (w 0x61c305800d025a 0x4bc5518b868033 0x25b42db87570192 0x62c1db89d512f6))) (q (q (w 0x5c407e890d0032 0x235a00cc60b030e 0x25741c984f10bae 0x61c006801504b2) (w 0xd1c1b540458982 0x1e0c6e983af151a 0xccc50486cf0d92 0xc1434d87c900f2)) (q (w 0x38c278867d1022 0xacc1c9856f1752 0x25744ea892512da 0x9644868045132e) (w 0x34405984c1002a 0x640c3800d02e2 0x5c00e8032808b 0x13c424384d30126)))) (q (q (q (w 0x25ec49287830306 0x4c4ae890d133a 0x61c06880b3002a 0xe9a009c045001a) (w 0xacc1db85b7025e 0x26744ea897b12da 0x4c0c58997121a 0x61c0b88019008a)) (q (w 0x18841b683668027 0x2bc3cb82671a5e 0xd2a00bc0ed0c62 0x1bda00cc4c107aa) (w 0x19fc644876b0c32 0x99c6978bcd06a6 0x5c46e83cb0032 0x18c426082591852))) (q (q (w 0x3b400f401781da 0x4e00681870026 0x3b443b40199102 0x340c380130032) (w 0xe7c2948b188027 0x6627d84c10be6 0x2db400ec0dd0189 0x5c5ba82671cd6)) (q (w 0x18c47b4802716f6 0x6627d840f0032 0x112434680dd01a5 0x39dc0b48bb502ce) (w 0xce27d84c104b2 0x16402f803710b9 0x25744b6899d0aea 0x13ec0598033121a))))) (q (q (q (q (w 0x34400680130032 0x6600a8171030e 0x39ac5b6801d0829 0x5c5ba868704ce) (w 0x18c47b4802716f6 0x5c406880150032 0x3400984fb030e 0x22c6a281d08027)) (q (w 0xf2c0a083e906d2 0x322407d8ae91c0e 0x13fc3e4804b0c62 0x37d46ab8a010716) (w 0x61c00680d1002a 0x4c01c801303de 0x9f4006c187002a 0x361fd800c8027))) (q (q (w 0x3600680610025 0x21b4000c00111d9 0x4e006801511c6 0x2f9412340179e66) (w 0x19645a982c3036e 0x30a444c84970c1a 0x149c04280ff01ee 0x2b24492891b0172)) (q (w 0x54004800d1232 0x761048b088033 0x2f947148c6103f2 0x246c23b8565124a) (w 0x9340f287e5170a 0x247c00689190032 0x201200cc0150012 0x84402d823d027a)))) (q (q (q (w 0x1c4035842104be 0x195432c808d0c1a 0x365c24b8d150172 0x5ec080884c804f) (w 0x32b42b28b8502f2 0x246c4928527004e 0x24b40ff891d1592 0x3f446a880090032)) (q (w 0x544388919123e 0x3400b81370026 0x9e6b787808033 0xf9a019c5db00ca) (w 0x1bcc3c08b1d0106 0x1c242d8865f00ca 0x210411e83b50d7e 0x5bc0498d410066))) (q (q (w 0x21407f80f71852 0x21d4270888110ee 0x3c09b831110f6 0x354a019c015001a) (w 0x8242b28b091c52 0x18ac31b8639178e 0x1bcc3bc80a88073 0x3bf433b85e90f76)) (q (w 0x354a022c565036e 0x1145f28c61003a 0xc4427080391852 0x747a28840803b) (w 0x274453a803310f2 0x21dc44080471a2a 0x1384443831110ce 0x4dc442887b10ea)))))) (q (q (q (q (q (w 0x3400b8019001e 0x210200ec013002a 0x16c42e38065004e 0x18ac51480f71ae2) (w 0x22e4440877710f2 0x222443b8b87145a 0x13841888887003a 0x3c43a888510f6)) (q (w 0x5409b80130032 0x25a00cc00d002e 0x1bc796401d8c6e 0x3942d68a070a62) (w 0x226408d848f047a 0x24a40fe8527028e 0x3448c891f1aa2 0x640ac809501e2))) (q (q (w 0x94400a88710012 0x249400e8d15179a 0x240098f331236 0x64133801510e2) (w 0x9347d1891c804f 0xce00a800d1232 0x76c35c83bb02fd 0x71a01cc1890e0e)) (q (w 0x1162b284f700a6 0x112012c02517b5 0xd441480570072 0x15945368d15195a) (w 0x27c41868309004a 0xcc013892d0cc2 0x3ccc6a8891b124a 0x247c4938fd10012)))) (q (q (q (w 0x248449488711232 0x4d40098015112e 0x37ca004c00d0032 0xc3a88c0906f6) (w 0xc442b3856909ee 0x947058104804b 0x99c07881bd093e 0x202013c26909c2)) (q (w 0x10bc3318625004a 0x9c43c8d650092 0x1f1440e896504d2 0x345400e89d114ea) (w 0x222443b8881008e 0xacc18884e9110e 0x21ec44184e1002e 0x219c43e8875110a))) (q (q (w 0x4c09a8009001e 0x3400c801504ce 0x242009cf770013 0x212471088eb0242) (w 0x131c04d8801000e 0x15842af842f0a36 0x5e00688e711c2 0x36d431b843908e9)) (q (w 0x48403440199982 0x179c0924025802a 0x212408b82090396 0x27cc1d783b506ee) (w 0xaac76140279bba 0x159c2b484f50006 0x1a4c6b88f411dfa 0x1ddc5508a291fc2))))) (q (q (q (q (w 0x9447580270eea 0x7a4412802d0032 0x5c0a1813b03c6 0x29d44e88cc10db6) (w 0x239c47080471472 0x19144478311001a 0x238c01088f911e6 0x321c4484003802a)) (q (w 0x18ac4758cd30426 0xc47d8ee1145a 0x23cc660831111c2 0x23dc0068b6511f2) (w 0x24009801511c6 0x1abc3d140038042 0x1afc4758b930b62 0x1c4248e79076a))) (q (q (w 0xcbc47a80bb1002 0x11c4e887630006 0x239c004888f11c2 0x340098b650622) (w 0x7c47b801511c6 0x346e489008007 0x1c38f8a08800f 0x3400a89010ec2)) (q (w 0x241fd8002800f 0x2042001c0091a56 0xedc42e8e1300ee 0x264019400980be) (w 0x21c448c8805124e 0x2132009c00d002a 0x23f44388d511e8e 0x1b6200bc00d002a)))) (q (q (q (w 0x3643158771064e 0x8643ee88110d26 0xc4426c85210226 0x15d45e289ef014a) (w 0x220449289850076 0x266c4cc895d1296 0x4640068003002a 0x964f78bc48033)) (q (w 0x317c6c784651aed 0x26741bb87ef0db2 0x15d400480a50502 0x24344b689d50622) (w 0x344cc895d1296 0x61400c80030232 0x23cc1fd88810316 0x5403a800a8013))) (q (q (w 0x140c5e24019803e 0x9e1698091051e 0xdec168809f197d 0x1aa43f586df00f6) (w 0x11ac54f873506f2 0x9c0948b8903c2 0x1094412801911f6 0xed400688e711de)) (q (w 0x21240bd801511c6 0x84470886d011e 0xcf200cc645003e 0x3db4016c2190d76) (w 0x17c47d80bf178a 0x5400c88eb18c2 0x84047884911c2 0x140c67f4019803e))))))) (q (q (q (q (q (q (w 0x9c147814d178a 0x1aec2094033884a 0x2f1430182190afe 0x17c47d8139017e) (w 0x42c632803311d6 0x7c00c82670212 0x61c00680150042 0x23c42488e10012)) (q (w 0x5ec70988010006 0x239c4368849076a 0x5447188e1011e 0x667998003001a) (w 0x21241da81731e8d 0x2384047886d081a 0xce006801511c6 0x125c02e8df10cb1))) (q (q (w 0x5ec53688990836 0x5447e8871109a 0x2fc0168bc4806b 0x318402f892d1c52) (w 0x32b405c8035123a 0x213447e801f0aea 0x3ca016c127002a 0x1abc1d7864d0cbe)) (q (w 0xea41d38f8f155a 0x2b840168147124e 0x213439a817b147e 0x21c448c8d51002e) (w 0x17c4006801511fa 0x5e093801f0aea 0x18dc14784191789 0x29b4013836f0db2)))) (q (q (q (w 0x1bca016c1270aea 0x1741e180bf02a6 0x1dc41bc8f35075e 0xe543ee89bb0502) (w 0x33b4425828d169a 0x54449890910de 0xd61888033001a 0x2144772816b0b3d)) (q (w 0x2d3405280a11286 0x338c0fc4039801a 0x167c44484771c52 0x21e44208d9500be) (w 0xe941a286b10072 0xac44dd87631472 0x377450487710486 0xc4400f85750066))) (q (q (w 0x1bca01cce7b0c8a 0x38a405f878d0cf2 0xe41d783b500ba 0x2f940168c61006a) (w 0x542ba84cb044a 0xcc00b8127003e 0x2f147cd8218806b 0xc0c3800d051e)) (q (w 0x243c1ca8f8e8073 0x344378ced120a 0x220c088896e808b 0x28243b882b31376) (w 0x3e3a023c3111bba 0x210442f8855014a 0x11473d8047076a 0x99c00e8039000e))))) (q (q (q (q (w 0x49c00b8311006a 0x15d400c80330012 0x1e0018187003e 0x1d0c27784330fe9) (w 0x10c020862f0f7a 0x1f4c067803d1a86 0x201427280d90e3a 0x23f444b88711232)) (q (w 0x5e00f800d002a 0x1f743f989f500f9 0x200c14684e50f3e 0x224c484886f1202) (w 0x54239801f0012 0x2a01ac00d1a82 0x61c0018d970496 0x10a46b7400b8012))) (q (q (w 0x15d405a89da8073 0x29b401c800a807b 0x61c00f8575195a 0x1a4a005c0090006) (w 0x1dc43e989f3166a 0x10bc2638dc28073 0x346a0801f18be 0x204c06c894c8083)) (q (w 0x1044ff800b1106 0xe44dd89d114ea 0x8ec2148af5118a 0x350400b8035007a) (w 0x132c112800708e6 0x3400a801f0aea 0x6401981870012 0x5e0d180078006)))) (q (q (q (w 0xb400584730a85 0x61c0048003002a 0x5c7e6888511ee 0x2e00f800d000e) (w 0x35244fb812903b9 0xc00a8127004e 0x221448881870012 0x37a400f800d1f9a)) (q (w 0x6600b80070016 0x1e7c3ae870b0fe5 0x6440a8b431e0a 0x741478bc509b2) (w 0x7c0058de904ce 0xc0c38009002a 0x5c7e68885129e 0x7a005c00d000e))) (q (q (w 0x660c380030aea 0x269c2bf80bf0371 0x2184202859706ee 0x54494812713ee) (w 0x1cd43f58a79147e 0x244408889bb0ee2 0x5c4a7801f18c2 0x61c4428971001a)) (q (w 0x2c0048003000e 0x12d402840278032 0x2bd401b89a71db2 0x11cc2a1811f170e) (w 0x1dc400f8c61004e 0x2c4b881111376 0x221400b8fcd0032 0x1c4948911129e)))))) (q (q (q (q (q (w 0xc004800d002a 0x5ba005cf77000f 0x274453a8aa101b6 0x26c68187710eea) (w 0x239c400884909ca 0x3400a88e311c2 0x11cc01e821d07f6 0x238c1888ee0802f)) (q (w 0x136466981490c56 0x5744ed86030dca 0x15d400380150446 0x2c0018187003e) (w 0x5400f800b002e 0xc0c38009001a 0x4fc0038f7d000e 0x1e00a8f808007))) (q (q (w 0x3400a800f0001 0x2631d8cd28003 0x2e00a80011249 0x87c19185cf0011) (w 0xc006852102be 0xec01240098aea 0x24942ba800d0012 0x2c8c0704009802a)) (q (w 0xf5c02c899d0646 0x3e3c4dd89970ee2 0x244b689d50222 0x252c0528925121a) (w 0xc00680150c16 0x2c08c81850aea 0x2382004c881003e 0x3ccc014400b9e66)))) (q (q (q (w 0x12007c003002a 0x2c003800f1e66 0x15e475a40058006 0xcb40728fc8800f) (w 0x1c0a78cfb13c6 0x18c45068d63060a 0x34008801511c6 0x39c31040078006)) (q (w 0x246c00382670026 0x18c4008880509c6 0x354448f89190006 0x240028015001a) (w 0x18340534007830a 0x1940638ac9021a 0x2fdc26c81ff123a 0x246431880b901ee))) (q (q (w 0x1fc496800d11c6 0x2e00180151236 0x76407a81c70391 0xbe43ae870b1452) (w 0x99c0a38d2f04d2 0x246c0bb88290016 0x247c6a88007125a 0x225c490891911c6)) (q (w 0x4dc0018631002a 0x340c28009000a 0xddc01740018002 0xed47a38ae91376) (w 0x23c20688490042 0x3400a88e311c2 0xfa2003c0050006 0x59c5ce8f8b0cfe))))) (q (q (q (q (w 0x2e3188c291e5e 0x10bc0438e4d0fe9 0x201411d810d1762 0x153c1c083e90ab6) (w 0x3c8426c850d152e 0x87c5748bd5173a 0x15d46568415178a 0x2c3188fa900fe)) (q (w 0x24640018001000e 0x6140048015001a 0x654404400f803e 0x4a42178daf03b6) (w 0x364c1bb8b6b0ab6 0x2ba479084d90a1a 0x3403f8575178a 0x4003800b000a))) (q (q (w 0x3c00181850012 0x6c28b4001803e 0x35bc08640078006 0x2e31880f700ca) (w 0xacc69782690229 0x22241db888304ce 0x280c0058840801f 0x222443d81a10b8e)) (q (w 0x31ec217846e8017 0x13646c983770ab6 0x15d45e28ae91e42 0x21dc007807f0016) (w 0xc00280071112 0x21bc43681850012 0x443a801510e2 0x3ddc000c13f001a)))) (q (q (w 0xf840a58444800b 0x32243b5862716ce 0xfc1f480bd04ce 0xd8c318800d17a6) (w 0xc0108ae917aa 0x189c0338444800f 0xa5458c8181157a 0x38d44758bcb0536)) (q (w 0x18c4574800702c6 0x3400a835711e6 0x23b400281310d16 0xc0c3800101be) (w 0x98042 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523870),(1,1966266),(2,1523758),(3,616563961893210659708180938799),(4,102266796482694),(8,9335174030110903353489),(10,1581242),(14,9187519004480523280431),(15,1753274),(16,1777846),(21,76473745654668521614262319),(24,127008760782983),(38,41377110001501482094820368448185892896),(41,874050957662197947152369704974),(42,1013430327178698897),(57,55500400845644456337817044060641550367),(63,9298280541963484373207),(68,8356632560472732714587165338910752),(70,76171514154726668554133708),(71,15100985501),(72,8523382169133892862102),(74,14228750536),(85,1121524415823773900),(91,1328580582980009990),(95,139103322218696),(101,127008090284239),(106,9187564043226314375215),(107,69823804979453883109654575),(108,1022603762376443580140264611857),(129,623997044324487282064853745711),(137,1072086299564922611997035716622),(139,1139547609419415733),(152,1302561),(159,33),(168,76171514199764863582306457),(173,104580717454789900361154586),(177,41376907140272082205924159075878920224),(186,1121523315238363278),(195,2031802),(201,68462705989461079513761997090720071712),(210,990912328303599755),(214,911158025053197449290488053794),(217,27808651527870649867649038),(222,76473745650166570851860680),(254,542281209981927381692559122446),(307,1917155),(309,161630893957126),(318,1884319),(320,19647110820264355939172366),(326,8782530966035846037480816169443342),(327,123709890977992),(332,9150666051479267893455),(365,106390084321065885076414496),(400,98967926169768),(455,1139547609620979900),(469,1139539913039519931),(488,1139535512979595432),(518,927841589400035343),(640,1022662088029581465168818470943),(650,1008923428546789520),(721,14832787611),(926,3547423),(1008,34156139261156903793066016),(1013,3416445),(1047,10551893420373096783894),(1096,100065357152390),(1245,3383583),(1273,11806425149669892284448),(1287,9335174030111171870889),(1291,19647258394216945615552526),(1299,1121528814205984944),(1301,3579082724901046706193),(1337,19647258394225192422604814),(1344,309517351944682983435171766286),(1352,19647110820264355939139598),(1379,19647258394225192691040270),(1396,1121528813870317752),(1415,817074581993870206836018864138),(1439,1135044010866049236),(1458,1080977172481187921),(1506,1121520017039089872),(1509,9335174030110903435433),(1514,1121530463808970968),(1521,1058466873409683661),(1534,1139534414541709485),(1545,981884781506191435),(1567,1139547610761617589),(1570,100067639132328),(1584,1040451375187288265),(1604,1121528813870252205),(1608,1040450275608019079),(1632,1040450275608092807),(1647,1531950),(1652,10551947455322220896270),(1703,12322934001327489499150),(1720,12987016787981905813536),(1749,990912328102273181),(1756,15200680128819680116784),(1818,75264192533143952200892568),(1827,14508844018487257410486286),(1934,14020088509750529499165),(1936,9298280541963484332243),(1951,12322785372643577421855),(1959,9187564045425672847533),(1963,12322780866295170981919),(1989,76473745654671270729228504)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2521676 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x8400f8cc111e5 0x41fd80090002 0x2e13e80008013 0x2f2c14d804d11f5) (w 0x7c66080071c6a 0x2ba45ea83770d6e 0x23840108849076a 0xc318801511c6)) (q (w 0x240c3800107f6 0x4098800b000a 0x2001c3eb0003 0x337c000400587e6) (w 0x261fb8000800f 0x2005c3ab0001 0x694000400d987e 0x4e6d58000801f))) (q (q (w 0x200acbfd0001 0xf1c203400187a2 0x238c047884911f6 0x131c5878f56802f) (w 0x14042b08795085e 0xa043b8812900c6 0x6618889f31522 0xa6200dc00311c5)) (q (w 0xc406b401f82ea 0x3d5a00fc007003e 0x158421780731826 0xac47c4025800e) (w 0x9e003826711e6 0x56c448800f0379 0x146c08785a302f2 0x84648855f004a)))) (q (q (q (w 0x99c00e88e711ea 0x963d4879f000e 0x23b432f80bf0de5 0xebc1aa8089035a) (w 0x2a4450b89bb055a 0x9409481db1c8e 0x223c188828d0fba 0x1c133801d11de)) (q (w 0x23dc47388f911d2 0x23a200dc01b11ea 0x23cc013801b003e 0x23a200dc86d04ce) (w 0x6c206801f8196 0x6e47980070042 0xebc36c838f0155 0x4a45488a1706ee))) (q (q (w 0x3112005c00b0122 0x18e44768095002a 0x45c36c81930d76 0x26ec1bb82cf0daa) (w 0x20bc5488a171c8e 0xc4414687dd0042 0x5600388ef111e 0x138447680bf1789)) (q (w 0x15842178f3f09b2 0x2c63080150252 0xc44146879f0042 0x23bc447800311c6) (w 0x2e47388e9000e 0x19642d884771455 0xc8440088ed0de6 0x3e2c507800d0002))))) (q (q (q (q (w 0x19c40158a270022 0x239c206800b11ee 0x21b4010801b000e 0x23cc010801f11e6) (w 0x4c424400191f2 0x35c42e384770b62 0x2e3dd879f1a9e 0xa0c13580f9016d)) (q (w 0x76400c80630046 0x26ec5638a73142e 0x5c4248771078e 0x164c00588ed011e) (w 0x44c3cf88fb111e 0x3647188ef0622 0x21243b889bb19d1 0xb6c476808f002e))) (q (q (w 0x23a43dd800d11d6 0x8447183110226 0x23dc00188fb11de 0x36322800711ce) (w 0x3547908be30119 0x1c47c88e900fe 0xcac28a40118042 0x54459f8c891e9e)) (q (w 0xc474863102c6 0x1a2c01088ed11f2 0x1fac78e88e28027 0x6cc39a86a70006) (w 0x21240be85bd19d2 0x444758013011e 0x3a001c8fb001a 0x14c44885f70b62)))) (q (q (q (w 0x23a42938c910122 0x2c39e882f0252 0x239c0108b6503fa 0x1f82005c8f7000e) (w 0x36e2006c311078e 0x154400831301b2 0x2f1426c800d11c6 0x23e4474801d051e)) (q (w 0x2c476808f1092 0x99c00388e70042 0x2e47a88f70cc2 0x23b45b2805305b5) (w 0x2a044748849011e 0x8447b800b11d6 0xc47a88e711f6 0x2c08188f88017))) (q (w 0x1c206800304ce 0x7c000886d11e6 0x4fc00288f30042 0x12) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h57 h59 h95 h97
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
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
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u60 := (R u63 (R u59 (R u57 Z3019 57) 59) 63)
  have u51 := (R u63 (R u59 (R u57 Z3029 57) 59) 63)
  have u43 := (R u63 (R u59 (R u57 Z3030 57) 59) 63)
  have u27 := (R u63 (R u59 (R u57 Z3031 57) 59) 63)
  have good : Claims4 f s2521676 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3901 u27 27),(R u1 Z10 1),(R u1 Z10 1)⟩,Z786,Z1606,(R Z2483 u111 111)⟩,⟨⟨Z275,(R Z3975 u51 51),Z275,Z275⟩,Z970,Z1874,Z2795⟩,⟨⟨(R u65 Z434 65),Z4053,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u95 Z1172 95),Z2051,Z3323⟩,⟨⟨Z628,(R Z4139 u60 60),Z628,Z628⟩,Z1424,Z2262,Z3635⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3921,(R u1 Z101 1),(R u1 Z101 1)⟩,Z810,(R u98 Z1735 98),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z317,(R Z3995 u43 43),Z317,Z317⟩,(R u82 Z1010 82),(R u34 Z1910 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z497,Z4071,Z497,Z497⟩,Z1215,Z2091,Z3397⟩,⟨⟨Z660,(R Z4160 u60 60),Z660,Z660⟩,Z1455,Z2307,Z3726⟩⟩,⟨⟨⟨Z158,Z3940,Z158,Z158⟩,(R u18 (R u1 Z833 1) 18),Z1791,Z2696⟩,⟨⟨Z345,Z4016,Z345,Z345⟩,Z1058,Z1958,Z3010⟩,⟨⟨Z548,(R Z4103 u43 43),Z548,Z548⟩,Z1235,(R u98 Z2151 98),Z3489⟩,⟨Z715,Z1513,Z2342,Z3799⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3957,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z910 82),(R u98 Z1826 98),Z2755⟩,⟨⟨Z391,(R Z4034 u27 27),Z391,Z391⟩,(R u82 Z1109 82),Z2019,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z590,(R Z4120 u43 43),Z590,Z590⟩,(R u82 Z1328 82),(R (R Z2221 u111 111) u123 123),Z3582⟩,⟨(R u95 Z753 95),Z1542,Z2369,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3906,(R u65 Z25 65),(R u65 Z25 65)⟩,Z790,(R (R Z1631 u31 31) u64 64),Z2488⟩,⟨⟨Z287,Z3980,Z287,Z287⟩,(R u18 Z981 18),Z1881,Z2805⟩,⟨⟨(R u65 Z443 65),Z4057,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1186,Z2055,Z3335⟩,⟨⟨Z633,Z4144,Z633,Z633⟩,Z1429,Z2268,Z3644⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3925,(R u65 Z116 65),(R u65 Z116 65)⟩,Z815,(R u98 Z1740 98),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z328,Z3999,Z328,Z328⟩,Z1023,(R u34 Z1924 34),(R u59 (R u57 Z2916 57) 59)⟩,⟨⟨Z512,Z4075,Z512,Z512⟩,Z1223,(R (R Z2111 u97 97) u121 121),Z3424⟩,⟨⟨Z667,(R Z4167 u60 60),Z667,Z667⟩,(R (R Z1473 u31 31) u61 61),(R Z2324 u111 111),Z3741⟩⟩,⟨⟨⟨Z173,(R Z3944 u27 27),Z173,Z173⟩,(R u82 (R u65 Z864 65) 82),(R Z1796 u97 97),Z2710⟩,⟨⟨Z352,Z4020,Z352,Z352⟩,Z1070,(R (R Z1984 u47 47) u55 55),Z3111⟩,⟨⟨Z557,Z4107,Z557,Z557⟩,Z1267,(R u98 Z2158 98),Z3496⟩,⟨Z719,Z1525,Z2354,Z3809⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3962,(R u65 Z225 65),(R u65 Z225 65)⟩,Z917,(R u98 Z1836 98),Z2768⟩,⟨⟨Z400,(R (R Z4039 u27 27) u43 43),Z400,Z400⟩,(R u82 Z1119 82),Z2026,Z3221⟩,⟨⟨Z601,Z4125,Z601,Z601⟩,(R u82 Z1334 82),Z2241,Z3596⟩,⟨(R u95 Z762 95),Z1548,Z2375,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3912 u51 51),(R u65 Z31 65),(R u65 Z31 65)⟩,Z794,(R u95 Z1640 95),(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨(R Z298 u66 66),(R Z3984 u27 27),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z986 18),Z1892,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4061,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1191,Z2059,Z3351⟩,⟨⟨Z648,(R Z4150 u60 60),Z648,Z648⟩,Z1436,Z2275,Z3665⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3930,(R u65 Z126 65),(R u65 Z126 65)⟩,Z819,Z1753,Z2678⟩,⟨⟨Z332,(R Z4005 u51 51),Z332,Z332⟩,Z1037,(R u98 Z1938 98),(R u59 (R u57 Z2928 57) 59)⟩,⟨⟨Z539,(R Z4081 u43 43),Z539,Z539⟩,Z1227,(R (R Z2116 u97 97) u121 121),Z3458⟩,⟨Z680,Z1501,Z2329,Z3759⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3949,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 Z890 18),(R u34 Z1802 34),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z380,Z4025,Z380,Z380⟩,(R u18 Z1083 18),(R Z2006 u111 111),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z562,(R Z4112 u60 60),Z562,Z562⟩,Z1288,Z2166,Z3506⟩,⟨Z723,Z1533,Z2359,Z3823⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3966,(R u65 Z232 65),(R u65 Z232 65)⟩,Z952,(R u98 Z1840 98),Z2781⟩,⟨⟨Z404,(R Z4043 u27 27),Z404,Z404⟩,Z1132,Z2040,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z613,Z4129,Z613,Z613⟩,Z1375,Z2253,Z3614⟩,⟨Z778,(R u127 (R u95 Z1589 95) 127),Z2435,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3917,(R u1 Z91 1),(R u1 Z91 1)⟩,Z804,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z309,Z3988,Z309,Z309⟩,(R u82 Z1000 82),(R Z1900 u97 97),Z2904⟩,⟨⟨Z486,Z4067,Z486,Z486⟩,Z1202,Z2063,Z3380⟩,⟨⟨Z653,(R Z4154 u51 51),Z653,Z653⟩,Z1440,(R (R Z2297 u47 47) u61 61),Z3682⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3934 u51 51),(R u65 Z130 65),(R u65 Z130 65)⟩,Z823,Z1780,Z2682⟩,⟨⟨Z336,Z4010,Z336,Z336⟩,Z1046,(R u98 Z1948 98),(R u57 Z2972 57)⟩,⟨⟨Z544,Z4093,Z544,Z544⟩,Z1231,(R u34 Z2132 34),Z3464⟩,⟨Z702,Z1506,Z2333,Z3763⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3953,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z902 82),(R u34 Z1813 34),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z385,Z4029,Z385,Z385⟩,(R u18 Z1094 18),Z2011,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z573,(R Z4116 u43 43),Z573,Z573⟩,(R u18 Z1303 18),Z2211,Z3538⟩,⟨(R (R Z748 u31 31) u47 47),Z1538,Z2364,Z3830⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3971,(R u65 Z239 65),(R u65 Z239 65)⟩,Z963,Z1854,Z2788⟩,⟨⟨(R u1 Z417 1),(R (R Z4048 u27 27) u60 60),(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1155 u31 31) u55 55),Z2044,Z3317⟩,⟨⟨Z618,Z4134,Z618,Z618⟩,Z1406,Z2257,Z3619⟩,⟨Z782,(R u127 (R u95 Z1597 95) 127),(R (R Z2460 u47 47) u64 64),Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3902,(R u1 Z11 1),(R u1 Z11 1)⟩,Z787,(R (R Z1628 u31 31) u64 64),(R (R Z2484 u111 111) u128 128)⟩,⟨⟨Z276,Z3976,Z276,Z276⟩,(R u18 Z972 18),Z1875,Z2799⟩,⟨⟨(R u65 Z437 65),(R Z4054 u43 43),(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1178 u119 119),Z2052,Z3325⟩,⟨⟨Z630,Z4140,Z630,Z630⟩,Z1426,Z2265,Z3639⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3922,(R u1 Z102 1),(R u1 Z102 1)⟩,Z812,(R u98 Z1736 98),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z318,(R Z3996 u43 43),Z318,Z318⟩,(R u82 Z1011 82),(R u34 Z1917 34),(R Z2911 u128 128)⟩,⟨⟨Z498,Z4072,Z498,Z498⟩,Z1217,Z2094,Z3399⟩,⟨⟨Z663,Z4161,Z663,Z663⟩,(R (R Z1469 u31 31) u61 61),Z2309,Z3733⟩⟩,⟨⟨⟨Z159,Z3941,Z159,Z159⟩,(R u18 (R u1 Z836 1) 18),Z1792,Z2699⟩,⟨⟨Z346,(R Z4017 u27 27),Z346,Z346⟩,Z1059,(R (R Z1979 u47 47) u55 55),(R Z3013 u121 121)⟩,⟨⟨Z551,Z4104,Z551,Z551⟩,(R u57 Z1242 57),(R u98 Z2152 98),Z3491⟩,⟨Z716,Z1514,Z2343,Z3800⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3959 u60 60),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z912 82),(R u98 Z1827 98),Z2756⟩,⟨⟨Z395,(R Z4035 u27 27),Z395,Z395⟩,(R u82 Z1113 82),Z2020,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z593,(R (R Z4122 u43 43) u60 60),Z593,Z593⟩,(R u82 Z1329 82),(R (R Z2222 u111 111) u123 123),Z3589⟩,⟨(R u95 Z756 95),Z1545,Z2370,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3907 u43 43),(R u65 Z26 65),(R u65 Z26 65)⟩,Z791,(R u95 Z1634 95),(R (R Z2538 u97 97) u121 121)⟩,⟨⟨Z288,Z3981,Z288,Z288⟩,(R u18 Z983 18),Z1882,Z2859⟩,⟨⟨(R u65 Z447 65),Z4058,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1187,Z2056,Z3337⟩,⟨⟨Z634,Z4145,Z634,Z634⟩,Z1430,Z2269,Z3651⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3926,(R u65 Z117 65),(R u65 Z117 65)⟩,Z816,(R u98 Z1742 98),Z2647⟩,⟨⟨Z329,Z4000,Z329,Z329⟩,Z1025,(R u98 Z1932 98),(R u57 Z2922 57)⟩,⟨⟨Z513,(R Z4077 u60 60),Z513,Z513⟩,Z1224,(R Z2112 u97 97),Z3439⟩,⟨Z668,(R u95 Z1476 95),(R (R Z2325 u111 111) u125 125),Z3745⟩⟩,⟨⟨⟨Z176,Z3945,Z176,Z176⟩,(R u82 (R u65 Z866 65) 82),Z1799,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z353,Z4022,Z353,Z353⟩,Z1076,Z1985,Z3112⟩,⟨⟨Z558,(R Z4108 u51 51),Z558,Z558⟩,(R Z1283 u121 121),(R u98 Z2160 98),Z3498⟩,⟨Z720,Z1529,Z2356,Z3813⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3963,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z941 u27 27) u51 51),(R u98 Z1837 98),Z2776⟩,⟨⟨Z401,(R Z4040 u27 27),Z401,Z401⟩,(R u82 Z1120 82),Z2028,Z3222⟩,⟨⟨Z607,Z4126,Z607,Z607⟩,Z1337,(R (R Z2247 u43 43) u60 60),Z3602⟩,⟨(R u95 Z767 95),(R u127 (R u95 Z1583 95) 127),Z2376,Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3913,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z795,Z1644,(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨Z300,Z3985,Z300,Z300⟩,(R u82 Z997 82),Z1893,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z455,(R Z4063 u60 60),Z455,Z455⟩,Z1192,Z2060,Z3352⟩,⟨⟨Z650,Z4151,Z650,Z650⟩,Z1437,Z2276,Z3668⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3931,(R u65 Z127 65),(R u65 Z127 65)⟩,Z820,(R (R Z1770 u43 43) u51 51),Z2679⟩,⟨⟨Z333,(R Z4006 u51 51),Z333,Z333⟩,Z1038,(R u98 Z1942 98),(R u57 Z2932 57)⟩,⟨⟨Z541,Z4083,Z541,Z541⟩,Z1228,Z2117,Z3460⟩,⟨Z694,Z1502,Z2330,Z3760⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3950 u43 43),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z891 18),(R u34 Z1803 34),Z2732⟩,⟨⟨Z382,Z4026,Z382,Z382⟩,(R u18 Z1087 18),(R (R Z2008 u111 111) u119 119),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z564,Z4113,Z564,Z564⟩,(R u18 Z1290 18),Z2198,Z3521⟩,⟨Z724,Z1534,Z2361,Z3826⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3967,(R u65 Z233 65),(R u65 Z233 65)⟩,Z953,(R u98 Z1841 98),Z2782⟩,⟨⟨Z405,(R (R Z4044 u27 27) u51 51),Z405,Z405⟩,(R (R Z1151 u31 31) u55 55),Z2041,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z614,(R Z4131 u60 60),Z614,Z614⟩,(R u95 Z1384 95),Z2254,Z3615⟩,⟨Z779,(R u127 (R u95 Z1592 95) 127),(R (R Z2456 u47 47) u64 64),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3918,(R u1 Z92 1),(R u1 Z92 1)⟩,Z805,(R u34 (R u1 Z1668 1) 34),Z2623⟩,⟨⟨Z310,Z3991,Z310,Z310⟩,(R u82 Z1007 82),(R Z1901 u97 97),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z489,(R Z4068 u43 43),Z489,Z489⟩,Z1211,Z2064,Z3385⟩,⟨⟨Z654,(R (R Z4156 u51 51) u60 60),Z654,Z654⟩,Z1441,(R (R Z2299 u47 47) u61 61),Z3684⟩⟩,⟨⟨⟨Z141,Z3936,Z141,Z141⟩,Z824,Z1781,Z2690⟩,⟨⟨Z341,(R Z4013 u60 60),Z341,Z341⟩,Z1052,(R u98 Z1949 98),Z3003⟩,⟨⟨Z545,Z4095,Z545,Z545⟩,Z1232,(R u34 Z2137 34),Z3465⟩,⟨Z703,Z1507,Z2338,Z3764⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3954,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z906 82),(R u34 Z1814 34),(R Z2751 u125 125)⟩,⟨⟨Z386,Z4030,Z386,Z386⟩,(R u18 Z1095 18),Z2013,Z3177⟩,⟨⟨Z574,(R Z4117 u43 43),Z574,Z574⟩,(R u82 Z1319 82),(R (R Z2217 u111 111) u123 123),Z3540⟩,⟨(R (R Z749 u31 31) u47 47),Z1539,Z2365,Z3831⟩⟩,⟨⟨⟨Z244,Z3972,Z244,Z244⟩,Z964,Z1866,Z2789⟩,⟨⟨(R u1 Z420 1),(R Z4049 u27 27),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u95 Z1157 95),Z2045,Z3318⟩,⟨⟨Z621,(R Z4135 u51 51),Z621,Z621⟩,Z1411,Z2258,Z3620⟩,⟨Z783,(R u127 (R u95 Z1598 95) 127),Z2474,Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3903,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z788,(R (R Z1629 u31 31) u64 64),(R (R Z2485 u111 111) u128 128)⟩,⟨⟨Z277,Z3977,Z277,Z277⟩,(R u18 Z973 18),Z1877,Z2802⟩,⟨⟨(R u65 Z440 65),Z4055,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1182,Z2053,Z3327⟩,⟨⟨Z631,(R Z4141 u51 51),Z631,Z631⟩,Z1427,Z2266,Z3641⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3923 u27 27),(R u1 Z103 1),(R u1 Z103 1)⟩,Z813,(R u98 Z1737 98),(R Z2644 u123 123)⟩,⟨⟨Z320,Z3997,Z320,Z320⟩,(R u82 Z1012 82),(R u34 Z1918 34),(R u59 (R u57 Z2914 57) 59)⟩,⟨⟨(R Z509 u66 66),(R Z4073 u51 51),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1218,Z2097,Z3405⟩,⟨⟨Z664,(R Z4163 u60 60),Z664,Z664⟩,(R (R Z1470 u31 31) u61 61),Z2320,Z3735⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3942,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 (R u65 Z859 65) 82),(R Z1794 u97 97),Z2700⟩,⟨⟨Z347,Z4018,Z347,Z347⟩,Z1064,(R (R Z1982 u47 47) u55 55),(R Z3015 u121 121)⟩,⟨⟨Z554,Z4105,Z554,Z554⟩,(R u57 Z1254 57),(R u98 Z2154 98),Z3493⟩,⟨Z717,Z1515,Z2344,Z3801⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3960,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z914 82),(R u98 Z1828 98),Z2757⟩,⟨⟨Z398,(R Z4036 u27 27),Z398,Z398⟩,(R u82 Z1114 82),Z2021,(R Z3203 u64 64)⟩,⟨⟨Z594,(R Z4123 u43 43),Z594,Z594⟩,(R u82 Z1331 82),Z2223,Z3591⟩,⟨(R u95 Z758 95),Z1546,Z2371,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3908,(R u65 Z28 65),(R u65 Z28 65)⟩,Z792,(R u95 Z1637 95),(R (R Z2539 u97 97) u121 121)⟩,⟨⟨Z289,Z3982,Z289,Z289⟩,(R u18 Z984 18),Z1886,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u65 Z449 65),(R Z4059 u51 51),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1189,Z2057,Z3339⟩,⟨⟨Z645,Z4146,Z645,Z645⟩,Z1432,Z2270,Z3654⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3928,(R u65 Z118 65),(R u65 Z118 65)⟩,Z817,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2666⟩,⟨⟨Z330,Z4003,Z330,Z330⟩,Z1027,(R u98 Z1936 98),(R u59 (R u57 Z2926 57) 59)⟩,⟨⟨Z517,Z4078,Z517,Z517⟩,Z1225,(R (R Z2114 u97 97) u121 121),Z3452⟩,⟨Z670,(R Z1498 u125 125),(R (R Z2326 u111 111) u125 125),Z3756⟩⟩,⟨⟨⟨Z184,Z3946,Z184,Z184⟩,(R u18 Z886 18),(R u34 Z1800 34),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z377,(R Z4023 u43 43),Z377,Z377⟩,(R u18 Z1077 18),Z1988,Z3113⟩,⟨⟨Z559,Z4109,Z559,Z559⟩,(R Z1285 u121 121),(R u98 Z2161 98),Z3500⟩,⟨Z721,Z1530,Z2357,Z3816⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3964 u27 27),(R u65 Z227 65),(R u65 Z227 65)⟩,Z950,(R u98 Z1838 98),Z2778⟩,⟨⟨Z402,(R Z4041 u27 27),Z402,Z402⟩,Z1126,Z2031,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z608,(R Z4127 u51 51),Z608,Z608⟩,(R u95 Z1372 95),Z2250,Z3604⟩,⟨(R Z772 u111 111),(R u127 (R u95 Z1586 95) 127),Z2377,Z3875⟩⟩⟩,⟨⟨⟨⟨Z88,Z3914,Z88,Z88⟩,Z796,(R Z1658 u128 128),(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨Z307,Z3986,Z307,Z307⟩,(R u82 Z998 82),Z1894,Z2897⟩,⟨⟨Z462,Z4064,Z462,Z462⟩,Z1197,Z2061,Z3372⟩,⟨⟨Z651,Z4152,Z651,Z651⟩,Z1438,Z2285,Z3670⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3932,(R u65 Z128 65),(R u65 Z128 65)⟩,Z821,Z1777,Z2680⟩,⟨⟨Z334,Z4008,Z334,Z334⟩,Z1043,(R u98 Z1943 98),(R (R u57 Z2937 57) u61 61)⟩,⟨⟨Z542,Z4085,Z542,Z542⟩,Z1229,(R u34 Z2128 34),Z3462⟩,⟨Z695,Z1503,Z2331,Z3761⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3951,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 (R Z900 u2 2) 18),(R u34 Z1810 34),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z383,Z4027,Z383,Z383⟩,(R u18 Z1088 18),(R (R Z2009 u111 111) u119 119),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z565,(R Z4114 u43 43),Z565,Z565⟩,(R u18 Z1299 18),Z2200,Z3524⟩,⟨Z726,Z1535,Z2362,Z3827⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3969,(R u65 Z237 65),(R u65 Z237 65)⟩,Z961,Z1850,Z2783⟩,⟨⟨Z406,(R Z4045 u27 27),Z406,Z406⟩,(R (R Z1153 u31 31) u55 55),Z2042,(R Z3228 u125 125)⟩,⟨⟨Z616,Z4132,Z616,Z616⟩,(R Z1391 u123 123),Z2255,Z3617⟩,⟨Z780,(R u127 (R u95 Z1594 95) 127),(R (R Z2458 u47 47) u64 64),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3919,(R u1 Z99 1),(R u1 Z99 1)⟩,Z807,(R u34 (R u1 Z1669 1) 34),Z2624⟩,⟨⟨Z314,Z3993,Z314,Z314⟩,(R u82 Z1008 82),(R Z1903 u97 97),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z491,Z4069,Z491,Z491⟩,Z1212,(R u57 Z2070 57),Z3392⟩,⟨⟨Z657,(R Z4157 u51 51),Z657,Z657⟩,Z1442,(R (R Z2300 u47 47) u61 61),Z3686⟩⟩,⟨⟨⟨Z146,(R Z3938 u60 60),Z146,Z146⟩,Z826,Z1789,Z2691⟩,⟨⟨Z342,(R Z4014 u60 60),Z342,Z342⟩,Z1053,(R u98 Z1950 98),Z3004⟩,⟨⟨Z546,(R Z4099 u60 60),Z546,Z546⟩,Z1233,(R u98 Z2145 98),Z3467⟩,⟨Z705,Z1510,Z2339,Z3793⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z3955 u51 51),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z907 82),(R u34 Z1815 34),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z387,(R Z4032 u60 60),Z387,Z387⟩,(R u82 Z1103 82),Z2014,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z575,(R (R Z4118 u43 43) u51 51),Z575,Z575⟩,(R u82 Z1323 82),(R Z2218 u111 111),Z3542⟩,⟨(R (R Z750 u31 31) u47 47),Z1540,Z2367,Z3832⟩⟩,⟨⟨⟨Z247,Z3973,Z247,Z247⟩,Z966,Z1867,Z2793⟩,⟨⟨(R u1 Z423 1),Z4050,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u95 Z1160 95),Z2046,Z3319⟩,⟨⟨Z622,Z4136,Z622,Z622⟩,(R (R Z1418 u27 27) u60 60),Z2259,Z3632⟩,⟨Z784,(R u127 (R u95 Z1599 95) 127),Z2476,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3904,(R u65 Z24 65),(R u65 Z24 65)⟩,Z789,(R (R Z1630 u31 31) u64 64),(R (R Z2486 u111 111) u128 128)⟩,⟨⟨Z281,(R Z3979 u60 60),Z281,Z281⟩,(R u18 Z974 18),Z1880,Z2804⟩,⟨⟨(R u65 Z441 65),Z4056,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1184,Z2054,Z3328⟩,⟨⟨Z632,(R Z4142 u51 51),Z632,Z632⟩,Z1428,Z2267,Z3642⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3924,(R u65 Z115 65),(R u65 Z115 65)⟩,Z814,(R u98 Z1739 98),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z322,Z3998,Z322,Z322⟩,Z1021,(R u34 Z1922 34),(R u59 (R u57 Z2915 57) 59)⟩,⟨⟨(R Z510 u66 66),Z4074,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1222,Z2103,Z3417⟩,⟨⟨Z665,Z4164,Z665,Z665⟩,(R (R Z1471 u31 31) u61 61),(R (R Z2323 u111 111) u125 125),Z3739⟩⟩,⟨⟨⟨Z172,Z3943,Z172,Z172⟩,(R u82 (R u65 Z862 65) 82),(R Z1795 u97 97),Z2706⟩,⟨⟨Z348,Z4019,Z348,Z348⟩,Z1065,(R (R Z1983 u47 47) u55 55),(R Z3016 u121 121)⟩,⟨⟨Z556,Z4106,Z556,Z556⟩,Z1264,(R u98 Z2157 98),Z3495⟩,⟨Z718,Z1516,Z2345,Z3803⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3961,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1829 98),Z2767⟩,⟨⟨Z399,(R Z4038 u27 27),Z399,Z399⟩,(R u82 Z1115 82),Z2025,Z3220⟩,⟨⟨Z597,Z4124,Z597,Z597⟩,(R u82 Z1332 82),Z2236,Z3595⟩,⟨Z761,Z1547,Z2374,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3909,(R u65 Z29 65),(R u65 Z29 65)⟩,Z793,(R u95 Z1638 95),(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨Z293,(R Z3983 u27 27),Z293,Z293⟩,(R u18 Z985 18),Z1887,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4060,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1190,Z2058,Z3341⟩,⟨⟨Z646,(R Z4149 u60 60),Z646,Z646⟩,Z1433,Z2271,Z3661⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3929 u43 43),(R u65 Z125 65),(R u65 Z125 65)⟩,Z818,Z1746,(R (R Z2671 u51 51) u60 60)⟩,⟨⟨Z331,Z4004,Z331,Z331⟩,Z1032,(R u98 Z1937 98),(R u59 (R u57 Z2927 57) 59)⟩,⟨⟨(R (R Z536 u27 27) u43 43),Z4079,(R (R Z536 u27 27) u43 43),(R (R Z536 u27 27) u43 43)⟩,Z1226,(R (R Z2115 u97 97) u121 121),Z3456⟩,⟨Z671,Z1500,(R (R Z2328 u111 111) u125 125),Z3758⟩⟩,⟨⟨⟨Z185,Z3947,Z185,Z185⟩,(R u18 Z887 18),(R u34 Z1801 34),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z378,Z4024,Z378,Z378⟩,(R u18 Z1081 18),(R (R Z2005 u111 111) u119 119),Z3117⟩,⟨⟨Z560,Z4110,Z560,Z560⟩,(R Z1286 u121 121),(R u98 Z2163 98),Z3505⟩,⟨Z722,Z1532,Z2358,Z3817⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3965,(R u65 Z231 65),(R u65 Z231 65)⟩,Z951,(R u98 Z1839 98),Z2779⟩,⟨⟨Z403,(R Z4042 u27 27),Z403,Z403⟩,Z1129,Z2039,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z612,Z4128,Z612,Z612⟩,(R u95 Z1373 95),Z2252,Z3613⟩,⟨Z777,(R u127 (R u95 Z1588 95) 127),Z2380,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z3916 u60 60),(R u1 Z90 1),(R u1 Z90 1)⟩,Z797,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨Z308,Z3987,Z308,Z308⟩,(R u82 Z999 82),Z1898,Z2901⟩,⟨⟨(R Z484 u2 2),Z4065,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1200,Z2062,Z3373⟩,⟨⟨Z652,(R Z4153 u51 51),Z652,Z652⟩,Z1439,Z2294,Z3680⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3933,(R u65 Z129 65),(R u65 Z129 65)⟩,Z822,Z1778,Z2681⟩,⟨⟨Z335,Z4009,Z335,Z335⟩,Z1044,(R u98 Z1944 98),Z2965⟩,⟨⟨Z543,(R Z4091 u51 51),Z543,Z543⟩,Z1230,(R u34 Z2131 34),Z3463⟩,⟨Z700,Z1504,Z2332,Z3762⟩⟩,⟨⟨⟨Z194,Z3952,Z194,Z194⟩,(R u82 Z901 82),(R u34 Z1811 34),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z384,(R Z4028 u51 51),Z384,Z384⟩,(R u18 Z1089 18),(R (R Z2010 u111 111) u119 119),(R Z3121 u123 123)⟩,⟨⟨Z568,(R Z4115 u43 43),Z568,Z568⟩,(R u18 Z1302 18),Z2205,Z3536⟩,⟨(R (R Z747 u31 31) u47 47),Z1536,Z2363,Z3829⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3970 u43 43),(R u65 Z238 65),(R u65 Z238 65)⟩,Z962,Z1852,Z2787⟩,⟨⟨(R u1 Z408 1),(R Z4046 u27 27),(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1154 u31 31) u55 55),Z2043,(R Z3229 u128 128)⟩,⟨⟨Z617,Z4133,Z617,Z617⟩,Z1394,Z2256,Z3618⟩,⟨Z781,(R u127 (R u95 Z1595 95) 127),(R (R Z2459 u47 47) u64 64),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3920,(R u1 Z100 1),(R u1 Z100 1)⟩,Z808,(R u34 (R Z1729 u2 2) 34),Z2630⟩,⟨⟨Z315,Z3994,Z315,Z315⟩,(R u82 Z1009 82),Z1905,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z492,Z4070,Z492,Z492⟩,Z1214,(R u57 Z2083 57),Z3395⟩,⟨⟨Z659,Z4158,Z659,Z659⟩,Z1447,(R (R Z2302 u47 47) u61 61),Z3688⟩⟩,⟨⟨⟨Z150,Z3939,Z150,Z150⟩,Z828,Z1790,Z2693⟩,⟨⟨Z344,Z4015,Z344,Z344⟩,Z1057,Z1955,Z3007⟩,⟨⟨Z547,Z4101,Z547,Z547⟩,Z1234,(R u98 Z2148 98),Z3488⟩,⟨Z714,Z1512,Z2341,Z3794⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3956,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z909 82),Z1824,Z2753⟩,⟨⟨Z389,Z4033,Z389,Z389⟩,(R u82 Z1107 82),Z2016,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z587,(R Z4119 u43 43),Z587,Z587⟩,(R u82 Z1325 82),(R (R Z2219 u111 111) u123 123),Z3543⟩,⟨Z751,Z1541,Z2368,Z3841⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3974,(R Z272 u2 2),(R Z272 u2 2)⟩,Z969,Z1868,Z2794⟩,⟨⟨Z429,Z4051,Z429,Z429⟩,Z1161,Z2047,Z3321⟩,⟨⟨Z626,Z4137,Z626,Z626⟩,Z1423,Z2261,Z3633⟩,⟨Z785,(R u95 Z1600 95),(R (R Z2482 u111 111) u128 128),Z3900⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
