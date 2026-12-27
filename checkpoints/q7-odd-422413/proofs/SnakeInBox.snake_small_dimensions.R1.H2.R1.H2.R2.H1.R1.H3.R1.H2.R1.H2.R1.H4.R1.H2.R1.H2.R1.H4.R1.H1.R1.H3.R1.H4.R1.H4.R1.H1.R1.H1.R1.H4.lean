import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s2404612 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3342709) (lf 155655) (lf 155655)) (lf 1368103) (lf 50033081294923) (lf 59930564976683)) (node (node (lf 43432789811215) (lf 102265050841116) (lf 43432789811215) (lf 43432789811215)) (lf 61026049810447) (lf 14027448525) (lf 9298262528114529304756)) (node (node (lf 1237015) (lf 102266795671606) (lf 1237015) (lf 1237015)) (lf 65424633258023) (lf 1777753) (lf 3187075)) (node (node (lf 120407194820747) (lf 136354072559706) (lf 120407194820747) (lf 120407194820747)) (lf 139100905971869) (lf 139103322218653) (lf 3350935))) (node (node (node (lf 1543626759) (lf 3383707) (lf 1543626759) (lf 1543626759)) (lf 2751782921) (lf 8634058123378647646346) (lf 68726792478765)) (node (node (lf 113810124955783) (lf 10603749406) (lf 113810124955783) (lf 113810124955783)) (lf 1450033) (lf 120410953392339) (lf 136904835801273)) (node (node (lf 118208171548823) (lf 117660227125306) (lf 118208171548823) (lf 118208171548823)) (lf 1515577) (lf 123709622509721) (lf 3457297)) (node (node (lf 1302559) (lf 136355146301546) (lf 1302559) (lf 1302559)) (lf 614467) (lf 6376054815) (lf 3457359))) (node (node (node (lf 1138699) (lf 117657408552976) (lf 1138699) (lf 1138699)) (lf 102816082665643) (lf 14832738445) (lf 15906709713)) (node (node (lf 14026940559) (lf 12482723875) (lf 14026940559) (lf 14026940559)) (lf 32439284441139) (lf 5704933397) (lf 1135040162709586106)) (node (node (lf 10330573028832560988180) (lf 15033983072) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 16711622809) (lf 51133398278219) (lf 3522847)) (node (lf 1302673) (lf 1745101) (lf 1594329250314862626) (lf 3440987))) (node (node (node (lf 7453250302387237781643) (lf 13087473688) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4094042157) (lf 114363102478534) (lf 133605898215603)) (node (node (lf 14161240211) (lf 16912449571) (lf 14161240211) (lf 14161240211)) (lf 7852171315) (lf 48934106587159) (lf 1056887)) (node (node (lf 32437673615379) (lf 16242032718) (lf 32437673615379) (lf 32437673615379)) (lf 33539064504349) (lf 51133398294557) (lf 3162419)) (node (lf 811043) (lf 7896134315035445444742) (lf 15571108006) (lf 3309929)))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (lf 10846928731713944436742) (lf 50033081278475) (lf 13355938164705535279146)) (node (node (lf 43432789794823) (lf 117658213859356) (lf 43432789794823) (lf 43432789794823)) (lf 91277957943850287122169870) (lf 14027448465) (lf 7986667575)) (node (node (lf 47830836387863) (lf 117659958689846) (lf 47830836387863) (lf 47830836387863)) (lf 93696104730989123407855638) (lf 53332287348761) (lf 3293443)) (node (node (lf 8043618172539944263826) (lf 16242180192) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 4228341791) (lf 8265136760400524181660) (lf 3227973))) (node (node (node (lf 9597689991) (lf 3506559) (lf 9597689991) (lf 9597689991)) (lf 15637749927) (lf 7315529805) (lf 13429788191944442740780)) (node (node (lf 7600770206283894702214) (lf 119857371365406) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 11879702701) (lf 133604958691475) (lf 136904768684216)) (node (node (lf 118208171532435) (lf 15369453626) (lf 118208171532435) (lf 118208171532435)) (lf 66524279021593) (lf 136904298930389) (lf 3424537)) (node (node (lf 10551960982613777367054) (lf 138555109113976) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 1663171) (lf 70925010313297) (lf 3293521))) (node (node (node (lf 2885804043) (lf 128652524994576) (lf 2885804043) (lf 2885804043)) (lf 129205167038635) (lf 44535523139599) (lf 15839592624)) (node (node (lf 3422724115) (lf 13825064995) (lf 3422724115) (lf 3422724115)) (lf 102816619602099) (lf 14564368595) (lf 14020102025498824900700)) (node (node (lf 12416393367) (lf 1982531) (lf 12416393367) (lf 12416393367)) (lf 11584834534455804051498) (lf 12765570287955624935450) (lf 3309861)) (node (lf 1286297) (lf 1630279) (lf 860261) (lf 3318163))) (node (node (node (lf 9887797121270329483274) (lf 123155503644696) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 12684992683) (lf 113813011087502) (lf 68727597867061)) (node (node (lf 15944596496403) (lf 11677491246) (lf 15944596496403) (lf 15944596496403)) (lf 12416622771) (lf 103366625961301253300994070) (lf 974959)) (node (node (lf 50031738740763) (lf 123159664394326) (lf 50031738740763) (lf 50031738740763)) (lf 68723570860061) (lf 68725987057741) (lf 3359031)) (node (lf 1859747) (lf 5973352521) (lf 1908841) (lf 3457387)))) (node (node (node (node (lf 1335435) (lf 3187075) (lf 1335435) (lf 1335435)) (lf 12282306727) (lf 120410416455883) (lf 15906726091)) (node (node (lf 96216999387275) (lf 16241623068) (lf 96216999387275) (lf 96216999387275)) (lf 97318524510351) (lf 14027399313) (lf 113643749955258445950943320)) (node (node (lf 30238650327047) (lf 15369420854) (lf 30238650327047) (lf 30238650327047)) (lf 101717107957911) (lf 66526963769417) (lf 3449251)) (node (node (lf 1286173) (lf 15705350250) (lf 1286173) (lf 1286173)) (lf 11732412989545260630046) (lf 6510338139) (lf 3162439))) (node (node (node (lf 11208417415) (lf 85771570872336) (lf 11208417415) (lf 11208417415)) (lf 1400875) (lf 14027432139) (lf 16980484301)) (node (node (lf 1187857) (lf 128653464518686) (lf 1187857) (lf 1187857)) (lf 1450159) (lf 8043744303020015894674) (lf 2072795)) (node (node (lf 118209782210711) (lf 138550948364346) (lf 118209782210711) (lf 118209782210711)) (lf 12416639129) (lf 136903761928345) (lf 3391773)) (node (lf 10671546511) (lf 827469) (lf 12987084341976450695248) (lf 3342675))) (node (node (node (lf 11476770955) (lf 85772107743256) (lf 11476770955) (lf 11476770955)) (lf 129204361715851) (lf 61028197556295) (lf 16443662563)) (node (node (lf 5570256915) (lf 14630469667) (lf 5570256915) (lf 5570256915)) (lf 102816619585683) (lf 16443449557) (lf 14020088509751603462204)) (node (node (lf 14564139161) (lf 16912449603) (lf 14564139161) (lf 14564139161)) (lf 11584834533905444192282) (lf 14698569883) (lf 3260711)) (node (lf 1253521) (lf 12027664485213765386246) (lf 1908965) (lf 3473761))) (node (node (node (lf 918828891648401546) (lf 16241590296) (lf 918828891648401546) (lf 918828891648401546)) (lf 15906250925) (lf 53331750412361) (lf 136905641320661)) (node (node (lf 86321931657363) (lf 119858445107246) (lf 86321931657363) (lf 86321931657363)) (lf 12685090997) (lf 119311441748167) (lf 909375)) (node (node (lf 85232590957988797898440714) (lf 16242098262) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 12685107373) (lf 123709890977997) (lf 3522871)) (node (lf 1482915) (lf 14027399367) (lf 1908905) (lf 3260781)))) (node (node (node (node (lf 873787397950750854) (lf 3416479) (lf 873787397950750854) (lf 873787397950750854)) (lf 12282290311) (lf 120410416439435) (lf 15772442795)) (node (node (lf 96217938911371) (lf 10940039198) (lf 96217938911371) (lf 96217938911371)) (lf 96768768688294) (lf 50033618231379) (lf 113643749955257345633878072)) (node (node (lf 100615582834835) (lf 138550679928886) (lf 100615582834835) (lf 100615582834835)) (lf 101167352135846) (lf 136903762043093) (lf 3383707)) (node (node (lf 10478164998020038557708) (lf 16644874360) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 1515697) (lf 6376087639) (lf 3342667))) (node (node (node (lf 22541666230281) (lf 100065222246416) (lf 22541666230281) (lf 22541666230281)) (lf 58827831894059) (lf 14832771277) (lf 7449960527)) (node (node (lf 10035389090457605750796) (lf 11677319203) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 11879653521) (lf 1744981) (lf 1990843)) (node (node (lf 7896026202252887867526) (lf 14362894422) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 16711622837) (lf 9150562459341049888920) (lf 3408159)) (node (lf 1302685) (lf 1745091) (lf 15101305041) (lf 3490135))) (node (node (node (lf 13624270987) (lf 95667712540696) (lf 13624270987) (lf 13624270987)) (lf 8633913990596238000266) (lf 100949364644900102929465358) (lf 134706483585203)) (node (node (lf 10403111059) (lf 15704809578) (lf 10403111059) (lf 10403111059)) (lf 8929061900174174208146) (lf 9003002018649834406036) (lf 139104664527069)) (node (node (lf 50029859676187) (lf 123159127523406) (lf 50029859676187) (lf 50029859676187)) (lf 12550824091) (lf 53332555817037) (lf 3440943)) (node (lf 1008893188419813520) (lf 14430101703) (lf 15638225063) (lf 3162467))) (node (node (node (lf 43431850270731) (lf 10469269532) (lf 43431850270731) (lf 43431850270731)) (lf 1433647) (lf 53331750363153) (lf 139104933028021)) (node (node (lf 117110136348821) (lf 128654538260526) (lf 117110136348821) (lf 117110136348821)) (lf 16443220149) (lf 118761685926086) (lf 8658067553)) (node (node (lf 120407060603019) (lf 14630559834) (lf 120407060603019) (lf 120407060603019)) (lf 16980091061) (lf 139103322218709) (lf 3506491)) (node (lf 1482925) (lf 15638077641) (lf 16712016041) (lf 3285391))))) (node (node (node (node (node (lf 155659) (lf 3252619) (lf 155659) (lf 155659)) (lf 30239724216359) (lf 58829174317131) (lf 61030076604459)) (node (node (lf 43433863553039) (lf 10469531676) (lf 43433863553039) (lf 43433863553039)) (lf 91276186993368266130636814) (lf 123709085573321) (lf 9298276040562678857908)) (node (node (lf 17044108140563) (lf 12214362166) (lf 17044108140563) (lf 17044108140563)) (lf 65424633258007) (lf 53332287348821) (lf 3195139)) (node (node (lf 120409073901723) (lf 138553095848026) (lf 120409073901723) (lf 120409073901723)) (lf 9298010295745849426076) (lf 139103053717661) (lf 3547567))) (node (node (node (lf 2617368583) (lf 3408255) (lf 2617368583) (lf 2617368583)) (lf 7046766601) (lf 5436448843) (lf 59930564993069)) (node (node (lf 113811198697607) (lf 13087522846) (lf 113811198697607) (lf 113811198697607)) (lf 26941189365777) (lf 133605092925651) (lf 136905574121688)) (node (node (lf 118207768879239) (lf 119859250413626) (lf 118207768879239) (lf 118207768879239)) (lf 31339772715033) (lf 136903762043081) (lf 3522833)) (node (node (lf 17044242358287) (lf 138554169589866) (lf 17044242358287) (lf 17044242358287)) (lf 680003) (lf 6375989279) (lf 3490127))) (node (node (node (lf 1006739467) (lf 119856431841296) (lf 1006739467) (lf 1006739467)) (lf 96218878664843) (lf 1695823) (lf 15906709681)) (node (node (lf 1204243) (lf 12483584058) (lf 1204243) (lf 1204243)) (lf 32439284424723) (lf 7852466261) (lf 2072701)) (node (node (lf 10330573028832560988168) (lf 1876163) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 9150418326558640242840) (lf 51133398278171) (lf 3178789)) (node (lf 15100797073) (lf 1876173) (lf 16309379299) (lf 3473755))) (node (node (node (lf 15944059559947) (lf 113259898847256) (lf 15944059559947) (lf 15944059559947)) (lf 7315365933) (lf 936862535504150670) (lf 1099011914909499570)) (node (node (lf 14161436819) (lf 16912769148) (lf 14161436819) (lf 14161436819)) (lf 7852204085) (lf 65426915254295) (lf 1056879)) (node (node (lf 50029859659795) (lf 136353267253326) (lf 50029859659795) (lf 50029859659795)) (lf 68723570860085) (lf 51133398229021) (lf 3277107)) (node (lf 1368227) (lf 5436416071) (lf 127558517047462) (lf 3359083)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (lf 100617059377319) (lf 58829979607051) (lf 13355938164155175485482)) (node (node (lf 43433863536647) (lf 119857237147676) (lf 43433863536647) (lf 43433863536647)) (lf 91277957943850287122137102) (lf 15101206733) (lf 1684412239320891446)) (node (node (lf 47830433718279) (lf 119858981978166) (lf 47830433718279) (lf 47830433718279)) (lf 93696104730989123407757334) (lf 66526426882073) (lf 3326211)) (node (node (lf 8043618172539944263818) (lf 136354475212896) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 4228309039) (lf 9298167940976811344028) (lf 3260741))) (node (node (node (lf 10134610055) (lf 3539327) (lf 10134610055) (lf 10134610055)) (lf 12416589993) (lf 5436448781) (lf 16980484331)) (node (node (lf 7600842263877932630150) (lf 123155906297886) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 11879702697) (lf 133605361377491) (lf 1121530463204868280)) (node (node (lf 118209782145171) (lf 128655343566906) (lf 118209782145171) (lf 118209782145171)) (lf 12416639157) (lf 136903762026649) (lf 3490073)) (node (lf 86441664369572064459407374) (lf 1728707) (lf 106390194929471084095537232) (lf 3162451))) (node (node (node (lf 2885902347) (lf 16241524752) (lf 2885902347) (lf 2885902347)) (lf 129204227498123) (lf 61028331806791) (lf 15839396016)) (node (node (lf 3422740499) (lf 13825761358) (lf 3422740499) (lf 3422740499)) (lf 100617462112403) (lf 14832804051) (lf 14020102025498824900668)) (node (node (lf 14563877015) (lf 1982659) (lf 14563877015) (lf 14563877015)) (lf 11584834534455804051482) (lf 12765570287405265141786) (lf 3326245)) (node (lf 15100780697) (lf 47834058006599) (lf 893029) (lf 3375457))) (node (node (node (lf 95117487743115) (lf 10201374744) (lf 95117487743115) (lf 95117487743115)) (lf 11611234445) (lf 1712209) (lf 13724918087123332661300)) (node (node (lf 29139004497941) (lf 13087653934) (lf 29139004497941) (lf 29139004497941)) (lf 12685058227) (lf 103367511432038939215151126) (lf 974943)) (node (node (lf 50031738707987) (lf 14362124374) (lf 50031738707987) (lf 50031738707987)) (lf 68723570810909) (lf 68725987057693) (lf 3408183)) (node (lf 335907) (lf 7047094345) (lf 1621353596925313064) (lf 3506539)))) (node (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (lf 100617059360903) (lf 129206509478091) (lf 15906726059)) (node (node (lf 96216999387271) (lf 136349911810076) (lf 96216999387271) (lf 96216999387271)) (lf 97318524477583) (lf 15101206673) (lf 113643749955258445950943288)) (node (node (lf 47830836371463) (lf 128655075131446) (lf 47830836371463) (lf 47830836371463)) (lf 101717107859607) (lf 53332287234073) (lf 3482023)) (node (node (lf 51129237069845) (lf 1982565) (lf 51129237069845) (lf 51129237069845)) (lf 12685090993) (lf 6510338135) (lf 3211591))) (node (node (node (lf 13355901063) (lf 86871082516496) (lf 13355901063) (lf 13355901063)) (lf 32438747504683) (lf 14832738507) (lf 16980484269)) (node (node (lf 44531361898509) (lf 16241639454) (lf 44531361898509) (lf 44531361898509)) (lf 11879702673) (lf 8929188018558074372242) (lf 2072763)) (node (node (lf 118209782145159) (lf 13825065027) (lf 118209782145159) (lf 118209782145159)) (lf 16711622839) (lf 9150593986187843240136) (lf 3490077)) (node (lf 87421510402190) (lf 11953940565911115726914) (lf 12987084341976450662480) (lf 3359063))) (node (node (node (lf 13624254603) (lf 86871619387416) (lf 13624254603) (lf 13624254603)) (lf 129205167022219) (lf 61028197556239) (lf 16443662547)) (node (node (lf 5570453523) (lf 14631067738) (lf 5570453523) (lf 5570453523)) (lf 133603213631667) (lf 14564368533) (lf 16980549869)) (node (node (lf 7969822186296669536392) (lf 16913031292) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916399648939) (lf 990912328639266970) (lf 3309863)) (node (lf 15100747921) (lf 118211393167559) (lf 1941733) (lf 3490145))) (node (node (node (lf 1171471) (lf 136349643374616) (lf 1171471) (lf 1171471)) (lf 15906349229) (lf 44535523123217) (lf 136905641320629)) (node (node (lf 99516071190675) (lf 123156980039726) (lf 99516071190675) (lf 99516071190675)) (lf 12416622741) (lf 119311441748119) (lf 778303)) (node (node (lf 87421711769747) (lf 136353804124246) (lf 87421711769747) (lf 87421711769747)) (lf 12685107357) (lf 139103322218715) (lf 3359035)) (node (lf 1417385) (lf 14564270279) (lf 16712016073) (lf 3309933)))) (node (node (node (node (lf 1006706695) (lf 3506557) (lf 1006706695) (lf 1006706695)) (lf 6715398561535624495238) (lf 129206509461643) (lf 1062978719843958954)) (node (node (lf 113810124955787) (lf 95668115193886) (lf 113810124955787) (lf 113810124955787)) (lf 96768768688270) (lf 50033618214931) (lf 136905641238745)) (node (node (lf 118207768879251) (lf 12482797626) (lf 118207768879251) (lf 118207768879251)) (lf 101167352135830) (lf 119311441764505) (lf 3391755)) (node (node (lf 12684861595) (lf 16912449637) (lf 12684861595) (lf 12684861595)) (lf 12617973936) (lf 6376087631) (lf 3457357))) (node (node (node (lf 40133852274697) (lf 102264245534736) (lf 40133852274697) (lf 40133852274697)) (lf 58827026554891) (lf 15906513101) (lf 7449960495)) (node (node (lf 10035389090457605750792) (lf 11678277678) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1450153) (lf 5973385299) (lf 1925339)) (node (node (lf 7896026205551422750854) (lf 14630469699) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136901614280857) (lf 9150593986187843141784) (lf 3440927)) (node (lf 15100797085) (lf 1679561) (lf 15101272273) (lf 3539287))) (node (node (node (lf 11476885643) (lf 100065759117336) (lf 11476885643) (lf 11476885643)) (lf 1417261) (lf 100949364644900102929432590) (lf 16309313747)) (node (node (lf 12013723795) (lf 1982499) (lf 12013723795) (lf 12013723795)) (lf 1482805) (lf 1761367) (lf 139104664527037)) (node (node (lf 50029725442067) (lf 13825253454) (lf 50029725442067) (lf 50029725442067)) (lf 12550758555) (lf 68725987057755) (lf 3457327)) (node (lf 319523) (lf 118211393151111) (lf 15637995687) (lf 3309923))) (node (node (node (lf 17043571204103) (lf 10940022812) (lf 17043571204103) (lf 17043571204103)) (lf 61026184060971) (lf 12396644407632502292552) (lf 136905641074869)) (node (node (lf 810733705035423890) (lf 16241770542) (lf 810733705035423890) (lf 810733705035423890)) (lf 9002857885867424759956) (lf 118761685926038) (lf 8658034785)) (node (node (lf 102815008776339) (lf 15369715802) (lf 102815008776339) (lf 102815008776339)) (lf 12684992669) (lf 123709890928797) (lf 3522875)) (node (lf 1876141) (lf 15638143177) (lf 1925227) (lf 3482023))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3342711) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 30239724199943) (lf 58829979623499) (lf 13355938164705535475786)) (node (node (lf 25840603750411) (lf 13087506460) (lf 25840603750411) (lf 25840603750411)) (lf 91277957943850287122169894) (lf 14027448521) (lf 8121147479)) (node (node (lf 17044108140551) (lf 13087719478) (lf 17044108140551) (lf 17044108140551)) (lf 65424633159703) (lf 53332287348809) (lf 3227907)) (node (node (lf 120409073868947) (lf 15369764960) (lf 120409073868947) (lf 120409073868947)) (lf 4228341815) (lf 139103053652125) (lf 3178821))) (node (node (node (lf 4764852231) (lf 3441023) (lf 4764852231) (lf 4764852231)) (lf 11879653543) (lf 7315497035) (lf 68726792233005)) (node (node (lf 113811198828687) (lf 113260301500446) (lf 113811198828687) (lf 113811198828687)) (lf 26941189333009) (lf 118211795902611) (lf 136905574121656)) (node (node (lf 118209782161559) (lf 123157785346106) (lf 118209782161559) (lf 118209782161559)) (lf 66524279136297) (lf 119311441666201) (lf 3178773)) (node (node (lf 10551960982613777399830) (lf 16644980856) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 811075) (lf 1843297) (lf 3539279))) (node (node (node (lf 2885787659) (lf 123154966773776) (lf 2885787659) (lf 2885787659)) (lf 129204361732267) (lf 44535523139655) (lf 15638077617)) (node (node (lf 1543675923) (lf 1335363) (lf 1543675923) (lf 1543675923)) (lf 11289650596080848748562) (lf 6241820693) (lf 68727329235005)) (node (node (lf 10330573028832560971784) (lf 15704342595) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 1531963) (lf 12765570287955625001034) (lf 3195173)) (node (lf 1843359) (lf 1876181) (lf 8929278099347788546210) (lf 3490139))) (node (node (node (lf 24740957921293) (lf 117657945423896) (lf 24740957921293) (lf 24740957921293)) (lf 7315234829) (lf 114363102478478) (lf 2007157)) (node (node (lf 7748434236364146507923) (lf 100067235512366) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7852236853) (lf 65426781003799) (lf 1056863)) (node (node (lf 32437673615371) (lf 138552290541646) (lf 32437673615371) (lf 32437673615371)) (lf 33539064438813) (lf 68725718605853) (lf 3309875)) (node (lf 1400995) (lf 5973286983) (lf 15570878630) (lf 3391851)))) (node (node (node (node (lf 1597575) (lf 3506553) (lf 1597575) (lf 1597575)) (lf 11745435815) (lf 99739700883462732043010058) (lf 15906726115)) (node (node (lf 43433863667727) (lf 123155772080156) (lf 43433863667727) (lf 43433863667727)) (lf 91277957943849737030778894) (lf 14027432081) (lf 2039929)) (node (node (lf 47832447000599) (lf 123157516910646) (lf 47832447000599) (lf 47832447000599)) (lf 93696104730988573316399126) (lf 66526963769429) (lf 3350935)) (node (node (lf 8043618171440365453450) (lf 138553498501216) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 4228309023) (lf 9298167940976811278492) (lf 3293509))) (node (node (node (lf 11208351879) (lf 3309953) (lf 11208351879) (lf 11208351879)) (lf 15637815465) (lf 7315496973) (lf 15906726093)) (node (node (lf 7600842271574581174410) (lf 10604027934) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 11879702697) (lf 120410953375891) (lf 2072819)) (node (node (lf 100615985488007) (lf 16241868858) (lf 100615985488007) (lf 100615985488007)) (lf 136901614297269) (lf 136904298930377) (lf 3522841)) (node (lf 10671579287) (lf 1859779) (lf 12986944728738600517712) (lf 3277139))) (node (node (node (lf 80396297311661228071944203) (lf 136349106503696) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 102816082649227) (lf 44535523106831) (lf 15570960560)) (node (node (lf 5570224147) (lf 14362001443) (lf 5570224147) (lf 5570224147)) (lf 133602945179827) (lf 16443416787) (lf 14020102025498824769596)) (node (node (lf 14563877013) (lf 16643981379) (lf 14563877013) (lf 14563877013)) (lf 11584834534455803985946) (lf 121510733439179) (lf 3162407)) (node (lf 1286289) (lf 47834057990151) (lf 958565) (lf 3408225))) (node (node (node (lf 95118293049483) (lf 15369175064) (lf 95118293049483) (lf 95118293049483)) (lf 15906218155) (lf 53331750412365) (lf 13724936101521842143284)) (node (node (lf 46731190542357) (lf 113261375242286) (lf 46731190542357) (lf 46731190542357)) (lf 12148170901) (lf 103367511432038939215052822) (lf 974911)) (node (node (lf 50031738707979) (lf 15369683030) (lf 50031738707979) (lf 50031738707979)) (lf 68723570745373) (lf 68725718491165) (lf 3424567)) (node (lf 10773348927599370633250) (lf 5436416009) (lf 2040041) (lf 3539307)))) (node (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (lf 12282355879) (lf 113813212455051) (lf 130307900137643)) (node (node (lf 96217938927759) (lf 138548935098396) (lf 96217938927759) (lf 96217938927759)) (lf 96218744414351) (lf 8265082710607389065360) (lf 113643749955258445950812216)) (node (node (lf 47832447049751) (lf 16241836086) (lf 47832447049751) (lf 47832447049751)) (lf 100617327796375) (lf 66526963769369) (lf 3514795)) (node (node (lf 10478164998020038606868) (lf 1982693) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1548473) (lf 6510338127) (lf 3293511))) (node (node (node (lf 13356032135) (lf 10939924496) (lf 13356032135) (lf 13356032135)) (lf 58827026571307) (lf 15906480331) (lf 15906480301)) (node (node (lf 44533509398537) (lf 136350046027806) (lf 44533509398537) (lf 44533509398537)) (lf 11879686289) (lf 8929206032956583854226) (lf 1990891)) (node (node (lf 6715326495144419672198) (lf 13826023502) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 136901614297257) (lf 8265118743802991411352) (lf 3522845)) (node (lf 10671595673) (lf 1646787) (lf 123709890961617) (lf 3408215))) (node (node (node (lf 10403045515) (lf 10200834072) (lf 10403045515) (lf 10403045515)) (lf 8633913991695816810658) (lf 61028197523471) (lf 16443662515)) (node (node (lf 10134659219) (lf 15033720928) (lf 10134659219) (lf 10134659219)) (lf 133602945163411) (lf 16443482325) (lf 16980484317)) (node (node (lf 1269787) (lf 117661569302606) (lf 1269787) (lf 1269787)) (lf 12685107379) (lf 1810525) (lf 3326251)) (node (lf 1843353) (lf 13893181639) (lf 2007269) (lf 3514795))) (node (node (node (lf 17043571204107) (lf 138548666662936) (lf 17043571204107) (lf 17043571204107)) (lf 15906218125) (lf 53331750412305) (lf 134706483601589)) (node (node (lf 117108525670547) (lf 11677769774) (lf 117108525670547) (lf 117108525670547)) (lf 16443187381) (lf 119311441649815) (lf 14093888997944969642046)) (node (node (lf 87421711769739) (lf 138552827412566) (lf 87421711769739) (lf 87421711769739)) (lf 16980091067) (lf 121510733455517) (lf 3391803)) (node (lf 1482921) (lf 15638012103) (lf 16712016041) (lf 3342701)))) (node (node (node (node (lf 2617319431) (lf 3539325) (lf 2617319431) (lf 2617319431)) (lf 1384489) (lf 8043708269824413548682) (lf 1941613)) (node (node (lf 113811198697611) (lf 100066161770526) (lf 113811198697611) (lf 113811198697611)) (lf 96768768655502) (lf 12470386349580669698066) (lf 136905641238713)) (node (node (lf 87421443301511) (lf 13087752250) (lf 87421443301511) (lf 87421443301511)) (lf 101167352037526) (lf 123709622509769) (lf 3244301)) (node (node (lf 12684861589) (lf 16913309820) (lf 12684861589) (lf 12684861589)) (lf 1597507) (lf 6376087583) (lf 3359055))) (node (node (node (lf 756688309946753158) (lf 13087408144) (lf 756688309946753158) (lf 756688309946753158)) (lf 58827831861259) (lf 14027432077) (lf 7449731119)) (node (node (lf 9731956873) (lf 12214255651) (lf 9731956873) (lf 9731956873)) (lf 1450129) (lf 6241820755) (lf 1925307)) (node (node (lf 1253401) (lf 14631329882) (lf 1253401) (lf 1253401)) (lf 12416524441) (lf 9150593986187708924056) (lf 3473695)) (node (lf 1302681) (lf 1745097) (lf 123709823844560) (lf 3359067))) (node (node (node (lf 13624369291) (lf 102264782405656) (lf 13624369291) (lf 13624369291)) (lf 3020251149) (lf 100949364644899552838074382) (lf 16309313715)) (node (node (lf 14161207443) (lf 1982627) (lf 14161207443) (lf 14161207443)) (lf 4094074931) (lf 48934106587207) (lf 139104664395965)) (node (node (lf 50029725442059) (lf 15369617486) (lf 50029725442059) (lf 50029725442059)) (lf 846779546229620890) (lf 53332555816989) (lf 3506479)) (node (lf 352291) (lf 13893165191) (lf 15235342503) (lf 3342691))) (node (node (node (lf 43431850270727) (lf 95667980976156) (lf 43431850270727) (lf 43431850270727)) (lf 61026184060967) (lf 12396576851988690042896) (lf 9298276040563618513076)) (node (node (lf 954862087519248530) (lf 136351119769646) (lf 954862087519248530) (lf 954862087519248530)) (lf 1499191) (lf 118761685827734) (lf 1729453183732744288)) (node (node (lf 120407194820755) (lf 128657491050586) (lf 120407194820755) (lf 120407194820755)) (lf 16980091053) (lf 139103322218701) (lf 3162431)) (node (lf 1876149) (lf 8560262142083443769480) (lf 61030211084363) (lf 3178869))))) (node (node (node (node (node (lf 1138823) (lf 3375481) (lf 1138823) (lf 1138823)) (lf 10846892702916925472774) (lf 58829979639883) (lf 13355938164705535475754)) (node (node (lf 43432789794827) (lf 113260167282716) (lf 43432789794827) (lf 43432789794827)) (lf 91277957880799342247591950) (lf 15101206735) (lf 8121147447)) (node (node (lf 30238650343447) (lf 113261912113206) (lf 30238650343447) (lf 30238650343447)) (lf 93696104730989123407855654) (lf 66526963769431) (lf 3260675)) (node (node (lf 6862900449933387776138) (lf 128657893703776) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 4228341807) (lf 9298167940976811344076) (lf 3195205))) (node (node (node (lf 4765048839) (lf 3473791) (lf 4765048839) (lf 4765048839)) (lf 12416524455) (lf 6241787981) (lf 13429720636300764741676)) (node (node (lf 6420178585566483398790) (lf 117658348077086) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 11879702701) (lf 133605361361107) (lf 136905573990584)) (node (node (lf 100615985488019) (lf 12483076154) (lf 100615985488019) (lf 100615985488019)) (lf 66524279136281) (lf 136903762043033) (lf 3375385)) (node (node (lf 10551960982613777399822) (lf 16913416316) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1630403) (lf 53332555800657) (lf 3244369))) (node (node (node (lf 1812062219) (lf 15369109520) (lf 1812062219) (lf 1812062219)) (lf 102815948431499) (lf 61028331806795) (lf 15839592656)) (node (node (lf 1812111379) (lf 1597603) (lf 1812111379) (lf 1812111379)) (lf 11289668610479358230546) (lf 7852433429) (lf 68726792364093)) (node (node (lf 10268893321) (lf 15705071722) (lf 10268893321) (lf 10268893321)) (lf 33539064487979) (lf 12765570287955625000986) (lf 3227941)) (node (lf 10537345169) (lf 1026937276964864194) (lf 827491) (lf 3539291))) (node (node (node (lf 42333143965709) (lf 119856968712216) (lf 42333143965709) (lf 42333143965709)) (lf 11879686315) (lf 114363102445710) (lf 68727597867093)) (node (node (lf 1220629) (lf 102266258800686) (lf 1220629) (lf 1220629)) (lf 7852171285) (lf 103367511432038939215151174) (lf 1056831)) (node (node (lf 50029859659787) (lf 119861129461846) (lf 50029859659787) (lf 50029859659787)) (lf 68723570860077) (lf 68725987057749) (lf 3326259)) (node (lf 1466531) (lf 7047028807) (lf 15168225446) (lf 3441003)))) (node (node (node (node (lf 1204363) (lf 3539321) (lf 1204363) (lf 1204363)) (lf 100616656707719) (lf 99740291179273090748661770) (lf 130307900334251)) (node (node (lf 87420906365067) (lf 128653330300956) (lf 87420906365067) (lf 87420906365067)) (lf 97318524510375) (lf 15101206729) (lf 66528440393817)) (node (node (lf 30238650327059) (lf 12214640694) (lf 30238650327059) (lf 30238650327059)) (lf 101717107957927) (lf 53332287332377) (lf 3416479)) (node (node (lf 8043618172539877081226) (lf 15704342629) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 4228243487) (lf 9298154428528259072156) (lf 3342661))) (node (node (node (lf 13355835527) (lf 83572547584016) (lf 13355835527) (lf 13355835527)) (lf 15637881001) (lf 100344827939109294114947084) (lf 15906726061)) (node (node (lf 7600842271574581174406) (lf 15369224222) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 11879702673) (lf 133605092909203) (lf 2072811)) (node (node (lf 118208171532423) (lf 136351925076026) (lf 118208171532423) (lf 118208171532423)) (lf 12416639145) (lf 136904298930329) (lf 3244315)) (node (lf 10671579279) (lf 696393) (lf 12987084341976450695256) (lf 3293523))) (node (node (node (lf 9597722763) (lf 138548129792016) (lf 9597722763) (lf 9597722763)) (lf 129205167055019) (lf 61028331806735) (lf 129757943038128)) (node (node (lf 3422773267) (lf 14362632278) (lf 3422773267) (lf 3422773267)) (lf 102816485367955) (lf 14832836821) (lf 14020102025498287898684)) (node (node (lf 12416393353) (lf 16644595832) (lf 12416393353) (lf 12416393353)) (lf 11584825526706189451290) (lf 120410684874907) (lf 3211559)) (node (lf 1843357) (lf 12027628456416746422278) (lf 1876195) (lf 3440993))) (node (node (node (lf 112710479093899) (lf 128653061865496) (lf 112710479093899) (lf 112710479093899)) (lf 12685025453) (lf 44535523155985) (lf 139104933028083)) (node (node (lf 10182981059645553156114) (lf 117659421818926) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 16443154611) (lf 103367511432038389123694614) (lf 909407)) (node (node (lf 85231410240267290920763402) (lf 128657222615126) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 12685107381) (lf 123709890978005) (lf 3506487)) (node (lf 1417379) (lf 7047028745) (lf 1908937) (lf 3244397)))) (node (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (lf 11745419399) (lf 129207314800843) (lf 15772442827)) (node (node (lf 113811198713999) (lf 10603487262) (lf 113811198713999) (lf 113811198713999)) (lf 792729753094504590) (lf 1728595) (lf 113643749955258445145505848)) (node (node (lf 87421443301523) (lf 136351656640566) (lf 87421443301523) (lf 87421443301523)) (lf 828762948696850582) (lf 123709622509781) (lf 3547567)) (node (node (lf 10478164998020038606860) (lf 16643981413) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1548465) (lf 6510338079) (lf 3162443))) (node (node (node (lf 13745036271623) (lf 95667175669776) (lf 13745036271623) (lf 13745036271623)) (lf 32438747488267) (lf 13758980237) (lf 9298226494919463764140)) (node (node (lf 10035244958226898321416) (lf 138549069316126) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 1450157) (lf 8929206034056095482002) (lf 1990875)) (node (node (lf 7895918115861830975622) (lf 14362001475) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12416622745) (lf 9150593986187843240088) (lf 3359007)) (node (lf 10671595665) (lf 1679555) (lf 15101305049) (lf 3424599))) (node (node (node (lf 11476787339) (lf 10939990040) (lf 11476787339) (lf 11476787339)) (lf 8633859947400709554314) (lf 100949364644900102929465414) (lf 134706483716307)) (node (node (lf 12013707411) (lf 15704342563) (lf 12013707411) (lf 12013707411)) (lf 8929043885775664726162) (lf 16443416725) (lf 16980484285)) (node (node (lf 32437673631771) (lf 119860592590926) (lf 32437673631771) (lf 32437673631771)) (lf 12550824107) (lf 53332555817045) (lf 3408175)) (node (lf 1843345) (lf 14430052551) (lf 15638225095) (lf 3539297))) (node (node (node (lf 25839664226315) (lf 86871887822876) (lf 25839664226315) (lf 25839664226315)) (lf 8707709976289488486540) (lf 53331750395921) (lf 139104933028053)) (node (node (lf 117108525703317) (lf 15369355310) (lf 117108525703317) (lf 117108525703317)) (lf 12685058197) (lf 118211661586583) (lf 8658067577)) (node (node (lf 120407060603027) (lf 123159932829786) (lf 120407060603027) (lf 120407060603027)) (lf 12685058205) (lf 121510733389981) (lf 3473723)) (node (lf 1876137) (lf 14564335817) (lf 16712016073) (lf 3162479)))) (node (node (node (node (lf 4764803079) (lf 3359103) (lf 4764803079) (lf 4764803079)) (lf 3288670247) (lf 8634004080183119200394) (lf 68726792478797)) (node (node (lf 96217938911367) (lf 102265185058846) (lf 96217938911367) (lf 96217938911367)) (lf 96218677297294) (lf 12470404363979179180050) (lf 136905641107641)) (node (node (lf 100615985504407) (lf 113262180548666) (lf 100615985504407) (lf 100615985504407)) (lf 100617260679318) (lf 136904298930391) (lf 3326221)) (node (node (lf 8117414155484147122316) (lf 16242262122) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 581699) (lf 6376054863) (lf 3408207))) (node (node (node (lf 900812294115631238) (lf 113259361976336) (lf 900812294115631238) (lf 900812294115631238)) (lf 90068884478223274941366282) (lf 15906611405) (lf 1648378493627121710)) (node (node (lf 11879456911) (lf 12215148598) (lf 11879456911) (lf 11879456911)) (lf 1466419) (lf 7852433491) (lf 1794235)) (node (node (lf 10330573011789929414664) (lf 15033172035) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 16711622825) (lf 1794139) (lf 3490079)) (node (lf 15100797081) (lf 1876169) (lf 1859683) (lf 3391835))) (node (node (node (lf 13624500363) (lf 10201096216) (lf 13624500363) (lf 13624500363)) (lf 7315234859) (lf 114912858267791) (lf 16309182643)) (node (node (lf 12013756563) (lf 16644333688) (lf 12013756563) (lf 12013756563)) (lf 3557187605) (lf 65426915254355) (lf 1139544861982818492)) (node (node (lf 50031738724379) (lf 128656685744206) (lf 50031738724379) (lf 50031738724379)) (lf 1548349) (lf 68725718605909) (lf 3522863)) (node (lf 417827) (lf 14430036103) (lf 15571108038) (lf 3178857))) (node (node (node (lf 25840603766799) (lf 100066027552796) (lf 25840603766799) (lf 25840603766799)) (lf 61026049810471) (lf 123709085573325) (lf 9150688575524852891828)) (node (node (lf 954862087519273109) (lf 138550143057966) (lf 954862087519273109) (lf 954862087519273109)) (lf 30239992635415) (lf 118211594469526) (lf 3162371)) (node (node (lf 102815008776331) (lf 16242131034) (lf 102815008776331) (lf 102815008776331)) (lf 16980091037) (lf 123709890863261) (lf 3277119)) (node (lf 1026919682631073954) (lf 1663051) (lf 61030211084331) (lf 3309941))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf1a4d5c4ab09f1 0x11ac23249ad87ee 0x11a41f88464935f 0x26ce1e484f89363) (w 0x20224dac8210e6d 0x5a449249b79016 0x26ee2e185de9373 0x1f3a292c525078d)) (q (w 0x16cc404c8091016 0x26fe4da87ca937b 0x207c37a49c18352 0x208440349c38e32) (w 0x271e41087ca938b 0x1f2c40fc821103d 0x16cc4e5c6f51393 0x1dce4108772939b))) (q (q (w 0x207c40349cf8f96 0x27464e28768903f 0x26b24e9c02b08cd 0x275e23389d58862) (w 0x1bd24ecc7170e81 0x1c5c41549db9052 0x1cf23a0c7410dea 0x119a4eec75b0ff6)) (q (w 0x40418d49df8792 0x16442c9896693c3 0x25a42cc897693c7 0x5a40d349e393c6) (w 0x23f434288ee93cb 0x1a14344891693cf 0x25cc343890893d3 0x275c23449eb93d2)))) (q (q (q (w 0x16442cb88a893af 0x25dc2ce88aa93db 0x8e414449ed93da 0x27c644d889f13df) (w 0x1d824f9c3d912cd 0xb143a187619022 0x4c40d949f583da 0x120420a846093ef)) (q (w 0x27ee17a868293f3 0x1bdc33483630d95 0x193421d864893fb 0xfc41fb84fc93ff) (w 0x280e4ee81a69403 0x28161c681070351 0x1922503c62b0c8d 0x8542f04a098bda))) (q (q (w 0x205c40c87cc9417 0x283e2fb86a2941b 0x284649c88cf0031 0x284e47280a5120d) (w 0x241445f80990031 0x1c6440a4a1591ca 0x285e1bf88b68e33 0x1e8250cc7d50fa5)) (q (w 0x1f543d147a18ff6 0x1c46388876c9437 0x16c238cc7190e6d 0x16644544737937e) (w 0x28761c2889e8edb 0x1f2c3dec8210f79 0x288638a8778943f 0x1ce4511c8190ee9))))) (q (q (q (q (w 0x288651087c4944b 0x234e49e88d30031 0x62513c7bd1029 0x62514c8e312a6) (w 0x62515c8d51282 0xf1a461c91d1186 0xf642304a2d8906 0x28b62b88a2c945f)) (q (w 0xf1a412c8250de9 0x22c22bec57d0af2 0x146c2924a318472 0x28ce10a82988a4b) (w 0x1c4c3ad4a358562 0x28ac04d8958946f 0x16542cf89689473 0x62c00781889477))) (q (q (w 0x62e23f83c68313 0x28f645b85a112e9 0x28fe45285a112a9 0x28fc2d1859f114d) (w 0x26142c8897a947f 0xc2c38a876e9483 0x202c3db4a438e7e 0x13b4522c73b0f6f)) (q (w 0x1ece41087b2948f 0x29264ba86851351 0x241a525c7110e75 0x229a526c9630d0e) (w 0x62527c89d0d12 0x1d7a45fc905117e 0x90c14d475f8e2e 0x294e10a831e94a3)))) (q (q (q (w 0x24344848507122d 0x295e3d987ca94ab 0x1cfa40bc819102d 0x8a40ff4a598e2a) (w 0x25a4342898a94b7 0x1c543e985b094bb 0x297e052829a8fa7 0x1cfc14587150eb9)) (q (w 0x25b446781fe8e7f 0x29863c283b2919f 0x238e4ce88e303fd 0x26764908685125d) (w 0x298e45386851169 0x299644e86871169 0x1c360f6870d0e95 0x1d2e2d085931155))) (q (q (w 0x1aa42ea867314b5 0x234a52dc1e30d4e 0x23b2533ca2b0b22 0xc7a534c09b0132) (w 0x234a535c1e303ce 0x29b60c1817f02f6 0x5fc537c0990365 0xe9c1d584fe94e3)) (q (w 0x29d605281b294e7 0x29de48686871315 0xa7253cc2b10735 0x29f61588a7b842a) (w 0x1e7253fc5930b61 0x2a0e3e58a819042 0x20643df4a8588b6 0x2a2637b88b6950f)))))) (q (q (q (q (q (w 0x23fa545c3d908cd 0x19bc3514a8d8562 0x2a4622d88a4951f 0x262a549c7a10e79) (w 0x192a54ac6f90dee 0x17c42f24a978c62 0x6a45484a99841a 0x1c4c38a873d0f46)) (q (w 0x23ba389c75b0eba 0x29a38ac89b0b42 0x1d6e233846100b2 0x1e8e45785a112d9) (w 0x182548ca470351 0x18621985710312 0x2a6e44d838911cd 0x2a6c1c78387113d))) (q (q (w 0x23b42d1889a9537 0x1db63b688a6953b 0x1db42d0859d12cd 0x228c2d089388edb) (w 0x229431c88b0953f 0x2a8e35c88b29543 0x2a961d383ad0bcd 0xaa4325826d0531)) (q (w 0x23ac00c4aa7890e 0x29ac00c48bb9176 0x232c00c4a6b94e6 0x165c45348cb926a) (w 0x3f23a5c74b12d2 0x165c4c240fd85da 0x165c44c4aa9915e 0x5644bb48d591aa)))) (q (q (q (w 0x93414d4aab911a 0x6a2557c09d155b 0x2ac61c7828b13ba 0x2ace28d84a509f5) (w 0x2ad6177865505b1 0x2ade10582ab0539 0x6a2414c7d51051 0x175435247418e82)) (q (w 0xfec3264ab98ba2 0x141c47e4abb87ee 0x18ec4c34abd91de 0x15944bb4abf91e6) (w 0xff2560c88d131a 0x1f8a561c4850bde 0x8e41a647e39042 0x7e41a1482186d2))) (q (q (w 0x18743244ac583e6 0x192421d8636958f 0x8be0fb822f0c9a 0x119a564c8070d2d) (w 0x174c31b4acb88d6 0x25642cd8976959b 0x2b4640886fe959f 0x2b4e0f680050e86)) (q (w 0x1a5211ac2350476 0x1bfc0024ad58a2a 0xcc23346ff8e02 0x2b5e158829c8e03) (w 0x1a5a56cc17d1455 0x9624e8c30b13a2 0x20643ab4adb84ce 0xe0c1cd4add8eea))))) (q (q (q (q (w 0x7cc0fa8adf8576 0x24bc11c88fc95c3 0x26242ca896095c7 0x16442ca895695cb) (w 0x12141e34acf959e 0x1c5e38b877a95cf 0x2b523bdc3690d99 0x4040d94ad5864e)) (q (w 0xc9c0de886895d3 0x105c2344aeb9316 0x2bbe1ee846895db 0x192432583f90929) (w 0x25642c9895495e3 0x28ee51d89e3082e 0x2292579c8090d2d 0x22aa57ac5950b2e))) (q (q (w 0x2bd657a89590b46 0x2bde429859710d1 0x2be648685971139 0x228a57dc48508c1) (w 0x235400c8a2b0b2e 0x2bf6268867e91ab 0x1ddc3f4c7fb0fd1 0x9a4137829a95ff)) (q (w 0x2c0e02d829e9603 0xd32582c2390c11 0x1f9257fc60915fe 0xcbc1cd47e59032) (w 0xd7c3ba834c960f 0x1c5c1a4470f8e1e 0x2c262f786468eeb 0x2c2e49185911249)))) (q (q (q (w 0x191a586c17d02f6 0x16444be4b0f8c3a 0x20443d54b11930e 0x20443cb47ab8f0a) (w 0x28b62b78a2c8f2f 0x22ea589c4870b79 0x1a5a58ac0a1014a 0x8041854b178bd2)) (q (w 0x2c6e15f831a9633 0x39417984d301fd 0x2c7e1ec8468963b 0x13fa590c571078d) (w 0xf1a591c031006a 0x2942324b25899e 0x2ca61e98460964f 0xf1a3cec9c50f39))) (q (q (w 0x13fa4e2c5170a3a 0x14b41e34b2b87b6 0x1aa417a8680965b 0x15bc5904b2f8d46) (w 0x2cc613482969643 0x62a599c7e90c11 0x121c230418b8906 0x1ddc51b8288966b)) (q (w 0x2ce60528468966f 0x215e43088570031 0xecc0028ad10f09 0x3a401d80370f0b) (w 0x3b60a0814301da 0x2b4616082c315a5 0x1b7636e82f90d05 0x2cba59dc48f078d))))))) (q (q (q (q (q (q (w 0xc7a59ec6a30baa 0x57c4444b3f85a6 0x16644784b4192ce 0xfcc1f04b4391de) (w 0x162c1e0858c968b 0x163625584fa8b17 0x16ba5a3c41708c1 0x2d2e0d28b49937e)) (q (w 0x69256ac68715a9 0xc6a5a6c5a10212 0x206439c4b4f8596 0x1bd440f869496a3) (w 0x272e4e585ae903f 0x15145a9ca871045 0x1be42ad8b558dea 0xca40a14b578b22))) (q (q (w 0xfc42f24b598072 0x28941a64b5b87f2 0x6a25aec157169a 0x18da5afc3091496) (w 0x13d426c4637887e 0xaec3244b6189ee 0x2d962f6864c96c7 0x2d9e2768a570b65)) (q (w 0x2da60b483890349 0x2da43dfcb510f7d 0x1e125a8c1690a92 0x2cb25b5c49b0932) (w 0x122c59d4b2d8a52 0x101c0ac85489677 0x191c138863696db 0x90c0ff4b6f8c9a)))) (q (q (q (w 0x2dc610b820d0032 0x19245b9c635078d 0x1ad425a4b759576 0x26fc2d94b778d76) (w 0x20423a81a716f3 0xe240ab81a496f7 0x14544de869696fb 0x4242848a46937b)) (q (w 0xf6427f4b7f969a 0x2e0e2ad85489703 0x2e16233802d0eb5 0x2e1e02e805508c9) (w 0x2e262a38a1f0b5d 0x2e2e2d98a8308ad 0x6a25c6ca4b0611 0x6925c7c4eb148a))) (q (q (w 0x291c0d24b9196f2 0x1782523c38d022a 0x16ca5c9c2110be2 0x14542d74b9588e2) (w 0x1bd441487b8972f 0x208c37a482989da 0x2e662b589ca9047 0xeca5cdc55b1395)) (q (w 0x271c3b4478f8f1e 0x271e32086a28ed3 0x1ee25cec3270d2d 0xe3441447b98faa) (w 0x11ac22b4829822a 0x2e8638b882a973f 0x6925d1c6f506a2 0x1e0c3b84ba5937e))))) (q (q (q (q (w 0x1bd4184882b0ee3 0x2ea60868327174f 0x2eae27c803309f5 0x11825d6c46b08c1) (w 0x11a25d7c465005e 0x2ec659583db0056 0x2eba5d9c3690695 0x26fc0d34baf890e)) (q (w 0x16f25dbc5b1176b 0x71454d4bb98a3e 0x2ef650f85b09777 0x4540d24bbf8a8e) (w 0x10fc21d85bc9783 0x2f160e2889a9787 0x19b43c687c90ffd 0x1edc2754bc78766))) (q (q (w 0x37418d4bc98f9e 0x178411386a89797 0x1e241d94bcd8bea 0x178401a83e08f13) (w 0xf742f34bcf8bbe 0x2f4e2f686a297a3 0x239419381d510b1 0x2f5e3e585b097ab)) (q (w 0x15225ecc16906a1 0x295c2d54bdb82d2 0x49429e4bdd89da 0xeca5efc4f909fe) (w 0x167437a478d8f1a 0x116454185b097c3 0xeca5f2c08117c7 0x2a142d947ab8f56)))) (q (q (q (w 0x2f9e15e8836950b 0x1bd23e2c7d50f89 0xe144734ba19742 0x156c3e785ae97d3) (w 0x2fb65d0834a97d7 0x156c5f089c90b61 0x1bd45a985469393 0x2f862f4864896a7)) (q (w 0x13e25f7c32710b1 0x17b43234bf187b2 0x2fd604081a697e7 0x1a9a5fbc3c908b5) (w 0x35c07e4bf98666 0xb660f382d881fb 0x12c210dc1e30435 0x175433f44b18756))) (q (q (w 0x1a062ea86808cff 0xf822e2c1e90b89 0x79c16b43e1874e 0x12d61d584b485af) (w 0x96212ac1e504a9 0x79412b425983ca 0x10761d4841c84af 0x12da259c3ab0965)) (q (w 0x175433e44b78756 0x27ee2ea89fa8cfb 0x1082341c5d50d05 0xea420f44218752) (w 0x27561d489d4883f 0x2c5255ac1e71569 0x175457e4b158136 0x2b6e0f28ada95fb)))))) (q (q (q (q (q (w 0x1b725a2c3a71689 0xeac5bb46dd89aa 0x8fe0ee823e96ef 0x19b22f5c5c90bd5) (w 0xe7c1e8466d8b9a 0x103e1d0840e87a3 0x19aa206c3a10819 0x77c163466b8b9a)) (q (w 0xb160ef82c4858f 0x189a314c5cb0c51 0xe8c24f46278b96 0x12761d1849c893f) (w 0x81a104c1db0411 0xe7c1e741db83b6 0xf3e0f085c0840f 0x2aca2e0c5971409))) (q (q (w 0xf545614a058236 0x2b0e37d8ad49567 0x2e0a56ac59d16d1 0xe345e04b698b22) (w 0x27d60ef89f49707 0x27c25b8c1e516e1 0x15fc03049f19536 0x8d60ee823480c3)) (q (w 0x2d9a5afc38d16bd 0xe245ae4b678b26 0x2e2e2ca8b8a96bb 0x2e6a5bdc5a316f5) (w 0x165c5bf4b9b8b22 0x2dae1d18b6a96ff 0x2e425e0c59317b9 0x16445c44b918b2e)))) (q (q (q (w 0x20a634488289713 0x2ea24e4c5971391 0x16445f54ba98d12 0x1c26384800497bb) (w 0x12385c70b0009 0x1c1400247038e06 0x1638380048e0b 0x7b2026c71b0099)) (q (w 0x1d140f647078e86 0x1d0e3a381ec8e37 0xe420f6c74903d9 0x1df41c847458efe) (w 0x1d1e3c383b28723 0x10ba1d9c78b0765 0x1fdc31f442f8f36 0x1a2e402868a8c7f))) (q (q (w 0x1bd23a4c82b0de9 0x20b437e46f5904e 0x1cc640c87308dfb 0x1ca2026c8190099) (w 0x1fec39047299016 0x10be3fd842e8e43 0x1cca395c7d50e55 0x1e0c39147338faa)) (q (w 0x1cb63c1872c8e47 0x1f6239ac7830e69 0x20443c8477d9022 0x1d36408874c8eff) (w 0x18fa1c8c8110721 0x204c381463f9022 0x1c6e409871a8e07 0x1c123a3c8130e8d))))) (q (q (q (q (w 0x200c3a147059006 0x1e0e40187888e87 0x1fc23a8c7f90ea1 0x1fe400247878ff2) (w 0xece3fc83b2800b 0x1ea23c4c7c90f29 0x1f243d7478b8f92 0x1c263e487088f23)) (q (w 0x1c7a3c6c7c90f19 0x1e043aa471f8f02 0x1d9e3c087668eab 0x62385c7810e15) (w 0x7c400c41e383c6 0x7a60f4801883e3 0x620f2c1e50031 0x7bc00c41e783ce))) (q (q (w 0x1e06462801883df 0x623cac8990031 0x21ec00c479b91ba 0x1ebe46f80188f53) (w 0x623e4c8d90031 0x2c0ff4019906a 0x4600881fe8017 0x7fa00ac01503fd)) (q (w 0xe941e741ff918e 0x173c2e243cf8b8e 0x1b762ea86dc8b8b 0x1e020f4c3ad03d1) (w 0x250c0ff439d873a 0x1e06451879483ff 0x1ea23cac94b0f35 0x253c3d7479b910a)))) (q (q (q (w 0x1ebe4a387c88f53 0x2e0a00cc83d0031 0xe1c41047c98b42 0x1f662ce8b508fab) (w 0x2e6a030c44100c1 0x168441444418df2 0x1fde37c89c88fe3 0x523fcc6f917b9)) (q (w 0xf2423047fb85f6 0x2016543879e9007 0x202e1c2833311c9 0x2392408c15f1765) (w 0x20661c288138262 0x23fa410c6b91775 0x2c0f348278d5a 0x73c43e48298022))) (q (q (w 0x208c51188111057 0x20d621f864a905b 0xb1424e87910ec9 0x152430086d0907b) (w 0x288c5438817069a 0x1d9638487648da3 0x226c43dc1590f91 0x2a4c0d3489990fa)) (q (w 0x16421048c588ba 0x23662338461118f 0x2b3246ecbf111d9 0x237e323864d04e2) (w 0x250e25384a31685 0x27264f388211045 0x226c0e180b3106d 0x115c22e87d9032e)))))))) (q (q (q (q (q (q (q (w 0x13e427d83c90202 0x1cd43d08bd31392 0x15243e387c3150e 0x135443e836902be) (w 0x1554267857b0996 0x2ce203863911ce 0x57c3678a270a91 0x1f624e4c3690aca)) (q (w 0x226c42c85650212 0x73c0e281d510fa 0x2f4a5a8c8ef144f 0x204c44d4b838ce2) (w 0x276437a8ad50d0e 0x40422b87a50f42 0x128c27c84fb0792 0x20845c188fd16a2))) (q (q (w 0x2d42409c5bd08d6 0x101c05988130a2e 0x1ad447c88ed0c72 0x23fc47588f7078e) (w 0x23c435c88e70d5a 0x17f436740b38d6e 0x288c3b98823102a 0x175c33182bf0696)) (q (w 0x2e0c46f89e71042 0x23e41ff8487166a 0x132c5f884d50aaa 0x21f40af88ff06d2) (w 0x2fc44778a270af6 0x1b3a409c8ff0996 0x57c5a687198e32 0x226c42c83690aca)))) (q (q (q (w 0x73c0e281d510fa 0x204e4098b129737 0x1764190831917a9 0xafc40386630d2e) (w 0x1ab447f882d1386 0x1adc47886b911ce 0x17f45cd482d8bd2 0x237c410882d144e)) (q (w 0x23bc47e89e7090e 0x145c2648b2d09a2 0x23e405988130a02 0x23ac47b83c70d6a) (w 0x1ae447386ad11fe 0x2372059c6b711e2 0x250c5a1859b0a2e 0xf1c35b88f10166))) (q (q (w 0x2db2059c8eb11ee 0x37425848138aca 0xf3c38587dc905b 0x101c51788ec91bb) (w 0x2f9c326494387fe 0x5400588ba9767 0x8042f24bd58022 0x122c0594bdd8bd2)) (q (w 0x21f40ac8b4c97d7 0x2fee0ea81cf10b2 0x23bc5cd860116b9 0x71444d83691286) (w 0x23b25cdc1d510b2 0x1f1c51789d917ea 0x2e6c513854911de 0x7140eb889b106e))))) (q (q (q (q (w 0x15fc21c887d02be 0x23e405985550866 0x239c35688ff0d6a 0x14e2513c8210d72) (w 0x23e44a18b9b83aa 0x16f405983c10d6a 0x23fa5feca2717d6 0xe6458d4bff96a2)) (q (w 0x1c5c472864b0696 0x18743e38101020e 0xda44e485490fb2 0x226c43e81690aca) (w 0x148442c81c5039e 0x2fac2de8bfd17fe 0x1ab447f8821144e 0xc6a513c6b911ce))) (q (q (w 0x1c6258dc2d5024e 0xda45ae81a70c02 0x2ff62f68b6e8e33 0x1c644154bff91ee) (w 0x1cec3db84e90a82 0x226c0b48109034e 0x71442c807311de 0x2ffc2de85010a5e)) (q (w 0x23b423284610792 0x23e41ff84071286 0x2ee45a844e991fe 0x20845f584e917fe) (w 0x1ae447f88e7144e 0x13aa274c6b50d5a 0x1adc4784541892e 0x13fa274c4e90e33)))) (q (q (q (w 0x2c540948821895e 0x226c23f83d908ce 0x2d0c2cd859d11da 0xf7c27f482b91e2) (w 0x13a435b882a9287 0x14a45c140b38166 0x209c37b88fd09d3 0x2cc47588f7078e)) (q (w 0x1bdc5fe88fc9057 0x23dc475857d11fe 0x2cc415848b0d6a 0x1ce433286d0944f) (w 0x5a42b283690d4a 0x226c43e839917f6 0x7140e789ff11de 0x1bdc47e85ed0a3e))) (q (q (w 0x16f447f88e711e2 0x289c35686b90d6e 0x1b94373882b0916 0x2ce35a88f90166) (w 0x1b464ed8a590349 0x23ea415c8050a89 0xcfc5ea4a278166 0x151a5a1c8f70672)) (q (w 0x18743254b518f7e 0x239c40c8a9a97d7 0x2ffe3d0845c9033 0x192a405c80b11cd) (w 0x2fec44d4c018c5e 0x40427e4bfb838a 0x301601681e29807 0x2e3e2858109171d)))))) (q (q (q (q (q (w 0x1fce313878d0fe5 0x277a603c0591175 0x13ea4efc4ed00e6 0x18bc3244c09892e) (w 0x5642b285469817 0x303e01784fe981b 0x304634885e90c8d 0xde45eac8f717a9)) (q (w 0x1eae3d5849c9827 0x2d5631c840716a9 0x139c2a284450b55 0x276c3db8a871432) (w 0x16aa60ac8251046 0x1edc3e684e70896 0x139a3e0c7c1150e 0x111c22885ab14ae))) (q (q (w 0x114660a87c10a8a 0x192a3e0c02507a1 0x2f9e235847517ce 0xf1a60ac12109f5) (w 0x276a2c1c5830b0a 0x1f0422b4c178fa6 0x1c343fa47c188b2 0x306e35688fa9833)) (q (w 0x125c27c4c1d91fe 0x30862a28c1f8792 0x13f427c80dd0969 0x1fbe3f786269847) (w 0x30961eb85ef0bbd 0x1a4436485e9161d 0x30a61eb85de984f 0x226c0b187ad0939)))) (q (q (q (w 0x11b460a85490766 0x208c60b8497150e 0x23d431c840716aa 0x34424e4c1591d2) (w 0x30b635a88fa9857 0x30be32583f90c91 0x3054618c6b511f1 0x143428385110a02)) (q (w 0x145442c88fb157a 0x1e443ed4c1591fa 0x181406883cf093a 0x1ef43f18b690a8a) (w 0x209c619c6c9102a 0x187435a88f9080e 0x30ac2a2482791f6 0x2f9c3e04c2b96d2))) (q (q (w 0x1eb461587c30f42 0x187c3a383b30f26 0x101c47488f51866 0x30ae198831a8767) (w 0x1ad447c83b31839 0x3054374868f104e 0x23ec28685070a22 0xaf4326482791fa)) (q (w 0x1b2431888fe982b 0x23ac25c84bf078e 0x309461ac61d11ee 0x16fc238846d0f56) (w 0x152430285ab01a2 0x2a1c3f288171432 0x101c5aa882313b6 0x187461688f90c72))))) (q (q (q (q (w 0x30de26d88e911ea 0x11b43d584bf1821 0x16ac068846b08e2 0x26dc5438a190a92) (w 0x2d54412882313b6 0x30b447c8639080e 0x23a447a84db186e 0x117225fc82711fa)) (q (w 0x30461e684ed0042 0x1bfc02583cf0c15 0x1e3453087db1822 0x15242d5847108da) (w 0x2a1c3f28a1b1432 0x209441189db0f6e 0x30b447c8639080e 0x23bc228849b0932))) (q (q (w 0x22e447488f5097e 0x34446e404b904e 0x15143028047004a 0x1f8c22b84590a92) (w 0x16ac3e58a810f7a 0x28642d74451880e 0x30d461bc81b097f 0x15242a280d10f56)) (q (w 0x1b2261ac8e911ea 0x1f6c60e878d0cce 0x1fa440a8605079e 0x23d461a87c30f7a) (w 0x1ad447c88fd11d2 0x237a61ac61d11f6 0x30d41dd85ef0d5a 0x1144235847108da)))) (q (q (q (w 0x209c45c88e90c3a 0x23e420386850dd2 0x23ec02588fd0d6a 0x12741d787c088a3) (w 0x1438187ad0f26 0x1514023802501a2 0x1ef422b84590a92 0xebe2d587cb1502)) (q (w 0x23e4203845117ce 0x12c37486850d6a 0x23f445c88e9104e 0xb8c336404b91f6) (w 0x3072171c6910d2e 0x226a025c04b0ab6 0x7240dc88590212 0x1c0e35888f088a3))) (q (q (w 0x23c43e0c6b711f5 0x23fa025c04b104f 0xddc0084be78d62 0x250e0998942986b) (w 0x54a61bcc370d99 0xfd42f040fd81fa 0x2f242d741538bce 0x30e61908b169793)) (q (w 0x281a61dc3df09f9 0x692503c3f707f6 0x46c45d47378e6e 0x37c18d4c3d8246) (w 0x31061e485de987f 0x30b4621c5ef11bd 0xeec47b88eb1676 0x23cc47d80b3077a))))))) (q (q (q (q (q (q (w 0x4243a0404b8096 0x311e3be83ce988b 0x308a624c48f144d 0x308a625c3bd07e2) (w 0x310a626c3bd07ae 0x4046044c438776 0x205c4db8c26989f 0x2d465a881a4984f)) (q (w 0xf1a025cc1b0095 0xe6a2bac5770aea 0x283436745778666 0x15ac1b485b1141b) (w 0x177c01a821a98a3 0xba416c4c538bc2 0x86462ac31f063a 0x1cc5fb4c57825a))) (q (q (w 0x27525fbc1b309fa 0x14641e34c598992 0x17cc6144c5b8a46 0x31760998c3a9853) (w 0x317e2ef83f3179d 0x14c6298852b078d 0x17b45e984d5165d 0x133c21c89ac98c3)) (q (w 0xef42fb8b2e935b 0x3196316864698c7 0x1aa2633c22b17a9 0xcb43524c698682) (w 0x4245b34c6b8cf2 0xef41fc8b2e98db 0x31c6168831e98df 0x31ce2fa83350d51)))) (q (q (q (w 0x193263ac3bd144d 0x2cec6324c7788d6 0x31e62f6804a98cb 0xccc2e18bcd18a5) (w 0xfec4dd4bcd8d52 0x13cc18d4c7b87e6 0x11ac23a8bb298fb 0x1ba445c88e9075e)) (q (w 0x23e420384db075f 0x2ece63c855b0a02 0x23ec32883330d49 0xfdc6214c7f8096) (w 0x1a2463f88e49903 0x2ecc4778c7918be 0x110c4798c2d11fe 0x2f525d9cc1b11d6))) (q (q (w 0x101c1d746358c6a 0xebe47f855b11f2 0x143c619861d0765 0xece2ad84070a26) (w 0xebc1d9834110b1 0x199435484db0dd2 0x23e447f8c790d46 0xccc35443af8096)) (q (w 0x23942f6804b0767 0x12c1d788ef0d12 0x30ce3378bd2875f 0x12c47d8bb3075e) (w 0x6921d7cc2d11e6 0xebc38c4bb3820e 0x18e422043af91f6 0x23cc47d86b511f2))))) (q (q (q (q (w 0x1c642808c7f875e 0x23ec35688fb11fe 0x1b242358b0e9907 0x156c3e588150b56) (w 0x30c631c8c30961f 0x1eac23883e508ad 0x187c5b484bb01a2 0x1ad447c840716aa)) (q (w 0x1f1435186650d92 0x270c4ed88151436 0x12c47d88e911ea 0x23cc2ad8c83075e) (w 0x23ec6188c7918fe 0x1a8c02543e591fe 0x13745cf4c319906 0x1b2430e8b0f0c8e))) (q (q (w 0x101c5aa855b102a 0x30c43328c2d11f2 0xebc4e189db1436 0xebe63c88f30ab6) (w 0xebc31c8bcd11f1 0x12c47d83e518f2 0x319a1d7c8ff1906 0xf96323864d0c5e)) (q (w 0x30cc47d83af0e31 0xebe02588fb1906 0x30a226ec3710735 0xf9446f47198b86) (w 0x17dc35186a90ce6 0x31d447b88eb1676 0x23ec059852d0776 0x283a587c04b075e)))) (q (q (q (w 0x14b45878a0f8cde 0x12c47d83af0166 0xebe1ff88028097 0x1ecc3de84e70a8a) (w 0x2c3e31683c69007 0x1a9a5cfc3d90bbd 0x274c27e4bcd8cf6 0x1e5c20749d387b6)) (q (w 0x301c2334c2d94c2 0x301e1ec8a2f13a6 0x22660e481bd1131 0x13f2618c1171629) (w 0x2fc41ec8c0701ba 0x1f3461387ce980f 0xef41e98c22984f 0x319e02b84649867))) (q (q (w 0x16ba63cc12b1701 0xdf460948099012 0x31fe08a81a89827 0x86a641c3ff08c9) (w 0x1ffc3354c85805a 0x10cc5924c878f1a 0x322e2f485e49913 0x15225eecbdd0d2d)) (q (w 0x321a646c9db0f8a 0x1192172c2e50986 0x4ac27d4c8f8836 0xb943644c91895e) (w 0x10d432342e58d9e 0x12042f68a2f1927 0x26c4f2889a992b 0x325e20a846500e6)))))) (q (q (q (q (q (w 0x23dc4758c9518b5 0xc6a64cc04b11da 0x19c432a85350296 0x326e2f683330d4a) (w 0x1a2447286b51902 0x327647d8c9911de 0xf241908b190bc9 0x43433884ed0d4a)) (q (w 0x226447788590a6a 0x23944ec87710f66 0x16bc64d87d70f96 0x23c42f688ef11e6) (w 0x326435a8c810d6e 0x305264cc8fb193a 0x104c2304c9b8912 0x327e2408ae6993b))) (q (q (w 0xf1c24285f711bd 0x2ca62428b289943 0xf92651c2bb17a9 0xf9635186a90ce6) (w 0x237c339822b0c69 0x2f4c35486470c9a 0x328231ac6b50bda 0x1ad431a84811706)) (q (w 0x23b447b88eb1932 0x18d264cc8fb0096 0xf1a31ac8fd0a02 0x18d424084851706) (w 0x23dc4758c990a02 0x23f402588ed11f6 0x3266115864c8c6b 0x18d647d86ad0c69)))) (q (q (q (w 0x196c45d802d0bcd 0x27e461e8b81095e 0x23dc47583d913ae 0xeec1e0853d0782) (w 0x18d4346804b11da 0x231c2334c3d91f6 0x30f4463c3d9145e 0x23b447d86b70d6a)) (q (w 0x2f741854c3d8096 0x4c44728687064e 0x2e040808ad51136 0x1adc47388f107b2) (w 0x26dc02588ed0d72 0x216425189d90ee2 0x14941e387d70f9e 0x11ac24084850b56))) (q (q (w 0x23cc47b88eb187a 0x18d402588ed11f6 0xf042994bdd8a02 0x30c42334c3d8776) (w 0x13b456a83c91136 0x6d444d4c318202 0x204408a887d194b 0x30c4276831d11ca)) (q (w 0x1ecc4db86970642 0x1f2c3e789d90e2e 0x12c47685af0fae 0x175c2ed8663057e) (w 0x237c2f488d90792 0x1ad447f804b11da 0x1adc47886b911ce 0x20440e4887c9863))))) (q (q (q (q (w 0x1a5c190831b057e 0x19746154ca78bd2 0x1ae44738ca70bbe 0x2392615c6b711e2) (w 0x45456a48999132 0x21f42fe8c50994f 0x6f444d4ca98a92 0x32b64728ca71957)) (q (w 0x239c47f814b1856 0x276435b88f10d72 0x1f3c4db87d70e2e 0x30ae280846b0b56) (w 0x1d8c1a889fd0589 0x152400286030bfa 0x27940b4811300ea 0x23a417e8cab0227))) (q (q (w 0x1c5c4ec88ff1172 0x205c3e587bd0fae 0x32b428085ab0f9a 0xf245e084e7019a) (w 0x23c435c88e71856 0x20dc35a88f90d6e 0x276402588ed0912 0x1f2c4e187b30fae)) (q (w 0x30c4280846b0b56 0x14cc29d84d10992 0x23ec47986b51902 0x30f44f388ef0a02) (w 0x14ce31a868d17ba 0x27f636785ff0691 0x2fc460384a3193d 0x23625eec8f711d6)))) (q (q (q (w 0x2f744764c0787a6 0x6e443e4bdd8096 0x226c618c15f1857 0x1cc1ff89e50a92) (w 0x12c476846708c2 0x29c0de88589957 0x10d44728465021a 0x17743238c15063e)) (q (w 0x4041ee86630bae 0x329c6528858995b 0x2044472887d021a 0x1ae447382bf05aa) (w 0x22ec65686b711e2 0x32ac1e483dd09da 0x239c02588ed192e 0x325e35b88f10d72))) (q (q (w 0xafc408845110f9 0x175c1e4866309da 0x199464b88df11b2 0x276438b87b30f7a) (w 0x16bc3eb87cb184e 0x239c47f804b11da 0x114635b88f10d72 0x199434889b70ff1)) (q (w 0x279c22888ee8ff3 0x114635a868d157a 0x125c40187cb0b5d 0x23b435b88f108a2) (w 0x2af44f388ef0096 0x324c46f44518d1a 0xafc1af89fc9007 0x1fe419086630736))))))))) (q (q (q (q (q (q (q (q (w 0x177c2f486450d2e 0x1f3440b87d70e2e 0x1f2c4e187cf136e 0x1ae4473846b0b56) (w 0x2fba3fcc6b711e2 0xc8418c88e51132 0x23bc2f485d90d2e 0x22663468abd13ce)) (q (w 0x2b5408980cd1711 0x2c6a4fecca702d2 0xadc10d8bd50656 0x30aa5f7c64916c6) (w 0x11ac47f861d18a2 0xb45f78b14984f 0xffc618854897df 0x17946138bef08d2))) (q (q (w 0x26dc3fc865d1132 0x23c44fe889b0f9e 0x205c35c88e70d6e 0x1ef44f389c30f9a) (w 0x1f5c4ec87170f96 0x122441b846b0b56 0x23e402588ed08a2 0x23bc3468abd0d6a)) (q (w 0x1fe647488b911fe 0x2c5444cc3ff08d1 0x1fe424b84a90a8a 0x23ac47b8481078e) (w 0x1adc47889fd1136 0x122441b89d90f7a 0x22e4477804b11da 0x205c35c88e711d2)))) (q (q (q (w 0x279c3e589c30f9a 0x11ac2d587d70e2e 0x23e43468abd08a2 0x32a23fcc8ff0d6a) (w 0x4040d981b902aa 0x1fe41e4845f09da 0x22e447489fd1136 0x23b4244883711de)) (q (w 0x1f5c38b89d90096 0x1f2c4e187bd0f66 0x279c47f86b511f2 0x11ac2d587cd102e) (w 0x239c3468abd08a2 0x114635b88f10d72 0x1ad446c83f511bd 0x1fe624283bb0d6e))) (q (q (w 0x5a42a487bf0355 0x2f743fc84509173 0x23b447d88f30a66 0x23ec35686350096) (w 0x14ce3c687fe88a3 0x2e7a31ac5070b65 0x8645e847ff8bda 0x23fc2ad882691d3)) (q (w 0x1792228c45111e6 0x132425a48278bda 0x13f406e8bf093cf 0x3645c049fd87b2) (w 0x89410d4abd81c2 0x114660d845097a3 0x2f761ff83c91669 0x2fbe1e989d30eb5))))) (q (q (q (q (w 0xd32613c1cf08a1 0x26ec46c4a219442 0x163c2de83fb07e6 0x12c4768c750316) (w 0xeec61388eb11ee 0x12e22888fb0166 0x23ac2fb83e51941 0x12a1f2c3bb11ee)) (q (w 0xc62025c8fb0d6e 0x281c46c4451857e 0x12a503c3bb07e6 0xf5446c404b9836) (w 0xe5c34d86de984f 0xe6a615c64b0c8e 0x1b5c5a186a50c86 0x1522618c6d30c66))) (q (q (w 0x21f43e5815f0f7a 0x133c1e385850b5a 0x140461583fb0aaa 0x1acc47388f711d6) (w 0x1be447f8c310c8e 0x1a9a2c2c6fb11fa 0x16145a18c2b8cf2 0xaf45ea883708ea)) (q (w 0x192c323822d056e 0x1abc47c84071862 0x1be447f86fb11fa 0x2f5433c86aa8b0b) (w 0x193431982bb1686 0x304c1cd4c758c8e 0x324e32286a10bf2 0x304c5ea86790dbd)))) (q (q (q (w 0x324c3248b63056e 0x30c447b88eb135a 0x325e08387d89927 0x10e424a81c11136) (w 0x1b7c47288590aaa 0xe6c34e83330682 0xfe432285f91826 0x101c35988e71862)) (q (w 0x1a7647686af11f2 0x192435482b71685 0x1a766188c930d3a 0x1612609c4d5078d) (w 0x1bec47e88ed0d3a 0x23c447986f911fe 0x1bdc2f688fc8b0b 0x14b4513469d8096))) (q (q (w 0x328637b88fd1927 0x2f0c0e7867b0b1d 0x2f5465085bd0d56 0x193415b82bb1686) (w 0x23f42c2869d0c8e 0x312402588ff0dee 0x2d7a2c2c04b0b0a 0x306c2c2469d820e)) (q (w 0x1aae15b8ca28b0b 0x191a5afc7170699 0x3072651c3c7087e 0x30ac5ea4ca58df2) (w 0x17e432582b71686 0x12a615cc751862 0x32840254c31994a 0x328621f8bf298eb)))))) (q (q (q (q (q (w 0x31d66188c7511e5 0x23ec05983bd07c9 0x1bdc47e848718ea 0x23cc2c2804b11fe) (w 0x324c47940b39862 0x31d65c285e687cb 0x281c6188a2711e5 0x30c44798585090e)) (q (w 0x283c47d4a278166 0x16f447588f70afa 0x2cc61888f3144e 0x15241d784ec941f) (w 0x1ce439d8a870f6e 0x23bc2858bfb0212 0x216444d815917de 0x23f40ea81c503ae))) (q (q (w 0x15f42c0887d141e 0x12c37085bd0aaa 0x2cc47b8a2711e2 0x30c4479858511d6) (w 0x161461888f3090e 0xebe2f685de8167 0x12c5f386f907c9 0x1bdc5f343e58166)) (q (w 0x2cc02583e511fa 0x23f461588fe87cb 0x2cba2c0c6fb0df2 0x1bdc47e85f70d6e) (w 0x15bc2b888ff078e 0x160447985bd0ae6 0x2cc02588f711d6 0x1be44798c4907ca)))) (q (q (q (w 0x1aa2025c04b11fe 0x1ac402543e5867e 0x15cc589404b8166 0x15ac50685ae8167) (w 0x161626886808b03 0x15ac61b489b8d4a 0x1c621b807091d7 0x78a21bc15f0a8d)) (q (w 0xa7247bc03101ba 0x18e44834a0d842e 0x1eb424f4a0f9226 0x1eb6157829c893f) (w 0xa6a513c3690d9d 0x153c2344b2f8462 0x275a5f3cb2b07b6 0x2cac1ed84fd0992))) (q (q (w 0x5840b2870a97df 0x58c0b3870897f7 0x15fc2bd83c69857 0x5400888be8af7) (w 0x26ec48a457f9222 0x30c623a88389377 0x30de47282b11575 0x2f46016829317a1)) (q (w 0x26ee1f983fb1375 0x26ec489863b186d 0x30de2578b809377 0x312612c82b10531) (w 0x324e1e086b711b1 0x10d4652c2b10c95 0x118448a8c93078e 0x23944dd8911120a))))) (q (q (q (q (w 0x244c31c89070c76 0x32a62ae8b889927 0x24522bfc00b0afd 0x324e6498cab8d6a) (w 0x1bc4371816916f5 0xa6c02f842096f7 0x177c039864508d2 0x1ab448085c513ca)) (q (w 0x239437889050d66 0x276429f84810c76 0x140437785b30fae 0x18e44838487121a) (w 0x11ac3718cab1226 0x1cc44c4cad9926 0x1ae448089e517b6 0x241c37786f1122a))) (q (q (w 0xa6a44cc9130c72 0x156c44c4caf8552 0x1f2c3de8cad1232 0x1bbc2d987d713b2) (w 0x121c486846b0dc6 0x244c31c89071926 0xa6a44cc5011956 0x32c602f8cad8562)) (q (w 0x22745098b390842 0x18ec472853f1132 0x244c31c89070902 0x22fa44ccc931956) (w 0x324e27f812f0252 0x177c659c6b70b89 0x1adc48a4cb58bda 0x226644c890b196f)))) (q (q (q (w 0x32b265cc09d08d1 0xf1c264855300b6 0x11944d689bb0902 0x32ee4828911013a) (w 0x44c42d852b122d 0x139c44e80cd18da 0x1ecc3de88170366 0x1f3408089d90e2e)) (q (w 0x16ac5e087d70f96 0x22f448189190ab6 0x1ba437886e30a02 0x242c44c83c90dde) (w 0x2452066c9011226 0x16c06681138d5a 0x24246568251049a 0x11ac04e889907b2))) (q (q (w 0x122441c8487121a 0x24444dd8481078e 0x32ec04e8465120a 0x2f061588b648a57) (w 0x14ae04e8cb10a55 0x18ec658ccab1225 0xa7a295c52b11ca 0x30f265dc29d15b6)) (q (w 0xf644dd83c11736 0x1acc12c4b9b9132 0x176c14c826d159a 0x2e6c158864d0c96) (w 0x18ec472852b1132 0x198a5cdccab1226 0x2b6c06f829d0bba 0x245435c8cad019a))))))) (q (q (q (q (q (q (w 0xf64484863b11ca 0x32dc29583dd117e 0x243444c845f08d6 0x13442448839090e) (w 0x244c24083c70992 0x241448889bb1956 0x42454840cd8226 0x3345e08b9a8a57)) (q (w 0x32ac489863b11ca 0x14a46328b2c819b 0x26ee10685e09133 0x33448386391961) (w 0x2a46309864a819b 0x20b256dc0a508cd 0x10c4210482d8992 0x30f654184589737))) (q (q (w 0x14de29b83bd0a75 0x15fa171c53305c5 0x83414c45339222 0xdc41b785328a77) (w 0x284c04a8c308aff 0x57c3ea4c3191ca 0x5642ce81a69957 0x32fe0538464997b)) (q (w 0x33062a980d911a9 0x1d2c095813311a9 0x1d2c5d88cc091ab 0x154a5d8c9ed15ea) (w 0x118423489ad00aa 0x26b45d84cc18832 0x13e447b84fc9763 0x331635b88b29987)))) (q (q (q (w 0x27e41e34cc793da 0x17a410089d09993 0x32cc665c5df0bce 0x146457b898b064e) (w 0x1bac37986e50a36 0x2be428081010d76 0xf645f88cc111aa 0x27b466385971282)) (q (w 0x2bd43a58b811552 0x2bde35b89ec91ab 0xf1c2088bb1145d 0x2bdc2e285df07f6) (w 0x2fc435d8cc111aa 0x1d2c55483d91702 0x165c4a089ed15ea 0x12ac4c448d5998e))) (q (q (w 0x165c3a589ed11aa 0x27fc24a474b998e 0x2b3c35b8ae491ab 0x2aa63a580a513db) (w 0x2b3e094817d0365 0x2cac4f3c9e709f9 0xac45574ae587b6 0x27b409781291456)) (q (w 0x2bd64f1874b124a 0x5fc51586b915c9 0x278c57a81b3161a 0x24944f68aa90e96) (w 0x2bde06d81e695eb 0x2bd649286bf15e9 0x32ea57cc6b71311 0xcc0188b391476))))) (q (q (q (q (w 0x28ee3a58007025e 0x2ce4586cb9b08cd 0x278c4f683d91737 0x2ec6554874b15f2) (w 0x174659c3d91671 0x2be44f189ed1762 0x2ec6554874b0366 0x31662338c5909f9)) (q (w 0x33061ed8b2b1672 0x2ec4663c6b51311 0x333602f8cb29763 0x1d2c0948a2b053e) (w 0x2ec451d8af913c6 0x2aa44f68af5068a 0x33460dc874a999f 0x288c1a682311959))) (q (q (w 0x22340af8aa90de6 0x2be457a897719a2 0x296c27a8b38995b 0xac414d824300be) (w 0x1dac185832115d6 0x1bac3798989195a 0xd1451d81291456 0x333c1008aa913da)) (q (w 0x2be44f18131121a 0x1d2c57a8bb10202 0x2aa6356898894b7 0x296c1b48bb1931a) (w 0x296e57a8cd1111a 0x178257ac2150639 0x1adc14e85c50c8a 0x106459382150d76)))) (q (q (q (w 0x49c09689391422 0x6cc52d85930262 0x32b63a589ed014a 0x32ca667c1bd0271) (w 0x6cc0078ccf0832 0x32b43a589ed014a 0x32ce2c98970995b 0xa7a667c6b714b6)) (q (w 0x2ce2668c1e503c6 0x3342669c3a70752 0x2946568ccf159e 0x32b63a589ed19a6) (w 0x6cc65686bf1475 0x32b64f6874b014a 0xf6c595854f1671 0x5f46688a3b199e))) (q (q (w 0x29465681830302 0x153e3a589ed19a6 0x28ee052812f1981 0x6cc02e8abd11a5) (w 0x164c4b38a3b014a 0x296c2c8854f12f6 0x2ce2656c74b13da 0x164c65689f393e6)) (q (w 0x27b452d85910a9e 0x333414d4cad8e96 0x17c4f94cc1814a 0x234c05282b10536) (w 0x259c51d8cad0252 0x16442a7897b0b26 0x153e3a589ed14b6 0x177c2f382290435)))))) (q (q (q (q (q (w 0x27ce56e834c8b27 0xf6c59584c909f9 0x28ee0c08ad887b7 0x179252dc5bf0c15) (w 0xf642f34ad987f6 0x32b61ec859295bb 0x6040be86b70f29 0x333e4f384fe999b)) (q (w 0x3334533805d163d 0x2fba666cabd0e96 0x6b46668a731482 0x6b46668be70e96) (w 0x2ae44cc4be78e96 0x33563af8284999b 0x335e434859110cd 0x3366479859111e1))) (q (q (w 0x336e2e785d1173d 0x2c7c2c9841903d1 0x16444854cdd87b2 0x153c66c4cdf921a) (w 0x2c7c62c8b8099b3 0x16444bf4c5987b2 0x290462c4ce19312 0x119c4fc8ae699c7)) (q (w 0x2b4a573c3d90026 0x3382672c3a50b8e 0x2b9c1ec84f90946 0x338c097812914ce) (w 0x1372673ca410e96 0x16444c54ce9856e 0xf642f24ceb9302 0x1a5c2f4820119db)))) (q (q (q (w 0x1f9c3b889b70616 0x2c2c11c860b0fda 0x32b42df85c50d72 0xc9c1ff841b1622) (w 0x140427a8ceb08d2 0x1b945738ce70a32 0x153c37586ef0de6 0x2f9c4fb8cdf1482)) (q (w 0x48466b810119b2 0x4bc0948a670026 0x3372372c74b19c6 0x1b944fb8129025e) (w 0x153e3a5854f17ce 0x1b962e885d30c8d 0x1d2c5f3854f0365 0xfec1fa84fc8a9f))) (q (q (w 0x153e2a789ec9483 0x1c76382871d00d1 0x299e016802f0bcd 0x301a573c53d09f5) (w 0x3382585c3bb1402 0x179c32d81e9095a 0x26c0d883d91702 0x1d2c2a789ed0142)) (q (w 0x2e042578ce09623 0x27b4050809b03c6 0x2c443a581b114e6 0x12b45c04be78a9e) (w 0x2c440f18be7180f 0x29cc4f6809b0142 0x153e3a5854f0362 0x1d2e09681271421))))) (q (q (q (q (w 0x27b6003800f0271 0xa141a4820108a1 0x2bda228c75f0e2e 0x2c4618e8319025a) (w 0x121446f83f508cd 0x2f9e2f685e087eb 0x335e15082010509 0x2be62a78af913c5)) (q (w 0x2be266cc5e90c99 0x153c4f186b71966 0xb041b183488a9f 0x7142a749e3870a) (w 0x32ce35a897e95f3 0x153a66ec6170841 0x32845964cdf890e 0x2b661ea8ad89943))) (q (q (w 0x1db2587cabb161d 0x1945694ce195f2 0x3a40ca406580c6 0x17dc3234ad382b6) (w 0x20c046883299c7 0x229403f883e99cf 0x2a740254ce799ce 0x33ae0468740953b)) (q (w 0x33be08a868909d5 0x247c4528157110d 0x33ce2b585ae99e3 0x15223bac7750e91) (w 0x1bcc373855d177a 0x440058794977b 0xa9c0054cf5932a 0xa9c4144cf78556)))) (q (q (q (w 0x9a412c4cf98556 0xa6267dc39b0532 0x7fc008800b03ca 0x33f6008800b03c6) (w 0x24a4008800b1185 0x33f60ff8cfc99ff 0x340645f83851185 0x340e49183851215)) (q (w 0x2fa250eca1d1139 0x201422c4be98716 0x1ad44964d058a92 0x17442e986489a0f) (w 0xa6402a8c049a13 0x1ae448a4c058536 0x3436551838d1a17 0x2402687c331037a))) (q (q (w 0x33fa688c38d0712 0x6f450e4d13802a 0x343e1988d0f1a22 0xb5e1ae86b905ad) (w 0x33f2688cd111439 0x443c04cfd802a 0x22bc00a88af0016 0xa64187835c9a2b)) (q (w 0x193421d8acc9a2f 0x11d45de4d198c92 0x27c0f84d1b880e 0x27c0f24d1d8132) (w 0xaa414c829d0486 0x34860af8d1a9a3f 0x1b9c23a840717c5 0xf825f1c6f30de2)))))))) (q (q (q (q (q (q (q (w 0x1f4c4064d2382a6 0x34962e185e68fa7 0x349e11582270531 0x34a614f82451975) (w 0x2e22695c55d17c5 0x157444a4d2d892e 0x346c4914d2f8ab6 0x24ac48f883b1102)) (q (w 0x5540bf81811a63 0x5ec0be8d309a67 0x346c5364d3182aa 0x1ebc465879b1186) (w 0x5546998d310032 0x5fc0bd8a2a8f37 0x23cc1c38a6d924a 0xf0424a864c9a63))) (q (q (w 0x7141cc81c10a7a 0x343c55e85db0666 0x13ec1f980df063e 0x4c453580e109fe) (w 0x34d610a80aa9a67 0x1252654c6e71951 0x235269bc3c107b2 0x280427e85db163e)) (q (w 0x34e6264853c91ab 0x21f246aca0111aa 0x1e6c1c388f11952 0x12d410a8d310d6a) (w 0x140427884c908c6 0x6040ba800f02aa 0x15402e88d5092e 0x1932231cd0f0262)))) (q (q (q (w 0x34ee27e84f18bb6 0x14544284d3d8262 0x14544334d3f9126 0x118c69e4d419302) (w 0xccc02e8d0f11aa 0x1540e08399038a 0x1932231c1311a66 0xfcc2ed853d1a6e)) (q (w 0x70423184fb09fe 0x343c19981c50732 0x346c47c44638262 0x21f4476883711ab) (w 0x1ad43cd838711e2 0x6040ba8d3102aa 0x704007846318aa 0x71458f81311a66))) (q (q (w 0xa7c699805500ba 0x34cc02a805b08c6 0x118e59d864c82eb 0x1bc437384751509) (w 0x7144924a858de6 0x14041e48a851a63 0xc7c07184fb09fe 0x247c0988073042a)) (q (w 0x27dc04a883b014a 0x5d44fb809914d6 0x38c5294d338262 0x27dc04c8a6b09f6) (w 0x57c6544d378262 0x125c25688431953 0x107c2a986c09a7b 0x133c6a1c6df083f))))) (q (q (q (q (w 0x9b412283c109a2 0xc7c14c853d05aa 0x34f427f8d3507e6 0xe641ca8831002a) (w 0x6e4199832b065e 0x2546878845108e 0x27dc04c8a6b014a 0x34cc69b85010262)) (q (w 0x9146a1484782ea 0xa641e084cf04da 0xe5457e853d002a 0x2574199832f0732) (w 0x13fc1e483f3150a 0xc7c17482d501c6 0x1cc2808d0f042a 0x27dc04c80a50262))) (q (q (w 0xf0424a864a9a67 0x9b427f83f30a7a 0x85418f829901c6 0xcac1978399002a) (w 0x211c69989850666 0x29404a8d0f1a6e 0x5d44fb809914d6 0x32a2423c1c50262)) (q (w 0x21f442c88f30a2a 0x32a61c388fd11e2 0x2494699c5151509 0x217448f883b125e) (w 0x23cc6998a689a6b 0xe1c47e8859106e 0xf241ec80ab1a6a 0x34de039813109fa)))) (q (q (q (w 0x2e0425684971951 0x23fa654c387162a 0x9dc30e8c510c66 0x23b4027805708ea) (w 0x21f437986e70156 0x32a41c388f3106e 0x4c4687838717aa 0x32a6197832b0666)) (q (w 0x13fc5c083c91a69 0x132455d853c9a7b 0xe5469b8ca91a7a 0xccc0e283990382) (w 0x27dc03988470372 0x5d60988d0f02ea 0xf7c18f86610bcd 0x4c462b82191286))) (q (q (w 0x6ca0bac1750012 0xa72330c0991606 0x1984680809f0732 0x264680466182ea) (w 0xe142994847813e 0x4bc3304b0399fe 0xa9c14b82431a02 0xce419f88471606)) (q (w 0x3c694466182ea 0x171432e80e49953 0x146435085e101fe 0x20e2680c01709f6) (w 0x244c483890d17c6 0x24ac5f1883a9a6f 0x34dc1c2891f124a 0x24942ae88809a7b)))))) (q (q (q (q (q (w 0x24342ae887e9a87 0x340c69e8d43070a 0x2940d78d01095a 0x7040e28ca900e6) (w 0xce468782450372 0x32a6330812902ea 0x5429983851251 0xa9c65482989a03)) (q (w 0xce419f86611a02 0xf24542466182ea 0x2a1627d84ff0a02 0x340c0af855d177d) (w 0x30c45428497095a 0x6e40e2887f121a 0x1cc09486f30dce 0x20e45dfc3851426))) (q (q (w 0xe1413c829b012a 0x32a4423829a9953 0xe1429982a71953 0x35160ba8339067e) (w 0x2c8c0d985510319 0x241a2a8c1e50062 0x340c62c8b239a42 0x24342a88129159e)) (q (w 0x7040e2887f1072 0xa5412289130372 0x24142998d450486 0xce419f83851222) (w 0x1e6a488c66102ea 0xa6c0d98c59048a 0x24a400481291a02 0xa6c1218550959f)))) (q (q (q (w 0x7144928acf1606 0x6e419f83390382 0x5d41cc8661123a 0x12bc49645519222) (w 0x6c448f8a850cc3 0x154403980a5108e 0x7040e2883b124a 0x24022a8c1751222)) (q (w 0x15445f4880b070e 0x1cc542455182ea 0x27c14d49118536 0xa6c5df8a14959f) (w 0x70441c8399159e 0x5d41c2838711ca 0x2b3e1c28cb6942b 0x1b9c1b48ac70d9d))) (q (q (w 0x33045914bbf8bd2 0x246435782591226 0x205c4db8697177e 0x15742d787cd0f9e) (w 0x1bb43738acf1a06 0x6e443f8399158a 0x20e40e2890d0a2a 0x245c1c388e50382)) (q (w 0xe14687885b0aa2 0x2854379832102ea 0xf2430c85e6942b 0x26414a8d3504b2) (w 0x3392567c073014a 0xdc30586090c46 0x2d640a1840301d2 0x1cb43f180ed0282))))) (q (q (q (q (w 0x11d42d987d70f96 0x33040d9891f0202 0x24ac12c804100b6 0xb6c0dc88811a0e) (w 0x2b3c14e82270686 0x1bcc37886e70462 0x249c48d8ac50642 0x5d44808be91182)) (q (w 0x24bc28a85a50162 0x343c50a885d0aa2 0x4a433089108083 0xa6c0528847123e) (w 0x5d44808be90082 0x24045f482b1142a 0x115a020ca1502ea 0x101c22c40e9880e))) (q (q (w 0x28540208d308807 0x1040e0883a8083 0x26400c4041942a 0x6222bc09f012a) (w 0xe6414d40198382 0x4bc00c824d0aa3 0xa6a00cc4570082 0x640d9839906b6)) (q (w 0x13ea00cc04108ae 0x1ae44254457963a 0x4a40d980950c47 0x66020801902f6) (w 0x1986097809f0365 0x22444c48d2b12c1 0xd5c22b484792fe 0x19840f281291a1e)))) (q (q (q (w 0x52488c041049a 0x34da50ac985067e 0x242c48c890d0ad6 0x2ffc3e14acf90fe) (w 0x211a58ec5450792 0x640e2899f00e6 0x29402086bf049e 0x244425781290366)) (q (w 0x104126866103ca 0x1f8c5f58608908f 0x11d42ae85b10f96 0xe640e28941092a) (w 0x2c437986f10dce 0x101c44283b7076a 0x251c49e8cd3126a 0x93c1188019108e))) (q (q (w 0x241a423c0410d7e 0x21fc48589131a36 0xd6c4234885921a 0x15421adc1b90082) (w 0x84c14b45518132 0xa5e0988a6b013e 0x211e1ae82e905ad 0xe5414b829b035e)) (q (w 0x1041ad85510732 0x28544c28b74852f 0x13ec28c8017150a 0x24464ff8c5a8aa3) (w 0x71400b855112ba 0x640d98073014a 0x38c27f85db09f6 0x14ec1a182990252))))))) (q (q (q (q (q (q (w 0xb4468782e90732 0xd6c0bd839506ba 0x2e7a00cc2970082 0x271214bc9fd0d42) (w 0xe2c5a1435b886a 0xcfc19c83330a66 0x28560418ace8aa3 0x2b3e1ae80e305ad)) (q (w 0x15440fd86a11221 0x24461d583990032 0x6cc2e28cad0155 0xeac0048129095e) (w 0x2d0e01781b29647 0x2c8c0f2812f09fa 0xeac5678249048e 0x20e450a89068493))) (q (q (w 0x23544794a158716 0x20dc47888ed10fa 0xe2c442883891ab 0x30ec0f7488591aa) (w 0x9240d6817f02f6 0xce419980411222 0xe540e080190aa2 0x2ac0d942498756)) (q (w 0x4bc5a148ed95ee 0x1a8410d85e49223 0xcfc27f84f9025e 0x2b3e00c83330492) (w 0x79422bc12908ad 0x2dd21abc24706ae 0x4a427d85190d42 0xe9c488835705ae)))) (q (q (q (w 0xccc0208d0f159e 0x642a881fb0672 0xd5e12483950732 0x7bc59586bd1109) (w 0x6b40bf817b14e6 0x92435f835702aa 0xccc02081c1038a 0x9260dc80190aa2)) (q (w 0xeec1e084b515cd 0x212c542896086af 0x1a5c3ce845c8aa3 0x25644bb898b080e) (w 0x17842f48551130e 0x13ec27f85010792 0x1bcc37886ed0dce 0x29cc2e280730642))) (q (q (w 0x1e76415845c8aa3 0x25644bb8ac1080e 0x20ae37986f1130e 0x1e7637986f10f39) (w 0x21244378d331341 0x34bc4b0879d080e 0x34cc4c0479d9a1e 0x1e744ab88671086)) (q (w 0x132427e83c91056 0x1af42a88497096a 0x1cc04d830f0d66 0x27dc35c835d0d7e) (w 0x4c4535817f048e 0x9240208d0f158a 0x7141ca81c10372 0x23c41c5890a8aa3))))) (q (q (q (q (w 0xcbc19580108f3b 0x1afc469897b0f3a 0x12d23cec0190082 0xf1429e84fb0d72) (w 0xcac5358011077e 0x20ae0e28131065e 0x2852442c2270bc1 0x1ae42e288fb195a)) (q (w 0x7140e0801904a6 0x343c124853f1056 0x4c0dc85510f3a 0x20ac0bf88470082) (w 0x15441ca879d0a7e 0x94e68780410492 0x211e45d838b117d 0x211a45dc38b1a15))) (q (q (w 0x1e7429f882b04a6 0x6468782490aa2 0xe2c48642538082 0x1acc129455191e6) (w 0x38c5c042538082 0x1294585853c8f3b 0x1af422b86bf13fa 0x115e094817b05a2)) (q (w 0x1ae422b88bb11f5 0x5ec09481b30156 0x1046878253001e 0x7040dc82490032) (w 0x1ae447d4249838a 0x115e00c804104a7 0x34bc445856b1305 0x20c5f1899e9057)))) (q (q (q (w 0x211e425897f1056 0x2582488c51510e1 0x70435e86bf108e 0x1040dc84570d72) (w 0x27dc0c184b4908f 0x211c59580a107b6 0x10422b88bb0d72 0x926124812f0012)) (q (w 0x9241edc6b91311 0x1622124c1c50082 0x1acc1244457899e 0x1ae466742498082) (w 0x23ec1c589148b13 0xd7435e8256908f 0x211e35c884684af 0x1bcc37686e71791))) (q (q (w 0x20dc1c588389177 0x10242008b6a942b 0x2b064158ac0950b 0x2b3e14c824f1a31) (w 0x2b9e27d8bab0269 0xa72591ca671419 0x2bdc595c02b0062 0xab41548d149687)) (q (w 0x2f261e08494977f 0x2f8e14e805704b1 0x8ac11381f31a4e 0x2fae1ba839a97d3) (w 0xef41da8b3b1885 0x333e2358c1697ff 0x16f21f2c5f907c9 0x1c4c1454d079676)))))) (q (q (q (q (w 0x2a6c1bc8a788e27 0x349e19f86a49a37 0x346a697c6ad1165 0x1522699ca1d0656) (w 0x28c57b4d35880e 0xa7418c831d013a 0x351611c86069a6f 0x17826a3c55b1151)) (q (w 0x24c57b4d498bea 0x24e14e831d0632 0x140428386a91169 0x35362f68ac49a97) (w 0x26a26a7c33309b9 0x354654a898d0df6 0x32361c3815f1919 0x354e497850b10b9))) (q (q (w 0xbe435485f90a65 0x344448480410d4e 0x32a2299c385068a 0xac41cd853304d2) (w 0x243428489090082 0xe1c4728501038a 0x1061c283451a22 0x1454299c1c51219)) (q (w 0x216c6888041122e 0x21a2020c385068a 0x262a353c5070a16 0x32a635388730a12) (w 0x35564b4851510c9 0xb626abc51510a5 0x1966177865901c6 0x35660be818103c5)))) (q (q (w 0x16c0c681b9031d 0x356e1d580e1180a 0x35766548d5512e5 0x37c18d8d5f8666) (w 0xa6c27d805b031a 0x6e40e281af035a 0x22d26adcd5b0a02 0x22ac1cd85150666)) (w 0x214c0c481cf0336 0xe2402082b11ab6 0x189868a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,968375636455579711),(32,819738701038346299),(37,95663820357678),(38,126033247002113479417102347),(48,557139818393957665187208216715),(50,16616688715103144019930474951534026758),(56,914325292021031050),(73,480376352582730880333418471562),(89,1139534415481471183),(102,119309226336310),(116,826977195650700046106884694086),(118,3122240455364105195389349438561857214248787978),(126,534854176828931903333271257224),(137,16980033590),(169,15168250022),(186,7932937722942905901119),(196,65892914227564599463895099),(197,8412728724089973891266),(237,1324083581899038726),(241,873790146729820294),(242,873792345753075846),(243,873796743799586950),(244,124804368777350),(246,14905419600110310195234),(247,873793445264703622),(248,873797843311214726),(255,107214464712872),(259,1468216364308684806),(260,1324087979945549830),(269,819750800968704134),(279,9298212957179056849065),(282,2170465435547780508135207559380998),(287,10994736874783114616842),(292,118209916428351),(297,12550783022),(298,1053944579064430763),(299,56826413405907541311045770),(300,1053944578930204810),(331,9187496480434535473299),(354,1378131176279400466),(355,1378133375302656018),(363,56826413423925238221193362),(364,1089973376486105234),(369,4192714342501109069515531197592107008643366978),(370,517250467903357361828870051258463081267266),(427,5030636812392518036413970671386770),(429,71637267540893617756922050),(456,14351850648012016959518),(462,80273610948675),(471,16711958726),(473,136904768684215),(487,2900067),(488,1468220762355195910),(493,15033917536),(496,963883583378350214),(498,16711876777),(506,9298212969275564040334),(513,826977195650700046106884694030),(518,12175256455500821782538),(519,12175328513094859710474),(526,981897982156300426),(527,41875590789771370754909655534960590986),(528,1053962173263995018),(535,128452353245149422426865676),(539,104575551798932480008347677),(544,37783285790007848596078654),(552,71948197688344945654431659903735423018),(555,8265136760400859725980),(561,8560316194625559216304),(590,1522263958689046546),(591,1801489334609272850),(600,981902380739747986),(601,1089988771796639890),(602,1089990970819895442),(603,1089990970954113170),(607,15827882929327721644120),(622,102816686669997),(628,136905506955477),(632,114362565394599),(658,8412692696941886718105),(661,2393557092557860841794184849596430),(664,9187505488733100589209),(665,100066229223478),(667,1117015867454570648),(669,96768768688297),(672,103370942634526338850676758),(679,1835103),(680,1008906383766847551),(698,8412710713539151020189),(699,136901815623856),(701,8412728729037172129949),(702,9335079445721964413122),(703,851283146125410358),(704,316950432973853928303956033565),(705,9335079443521531822237),(706,1135041812513890484),(708,8043748798921450897554),(709,1135030266232520860),(710,1094495120471548054),(713,1017922379652120710),(736,10551974489564368805902),(738,133056612294850),(757,197919140020264),(785,12550537232),(787,1639370194860736556),(788,1639378441399271468),(794,106390195037559124554080336),(795,9298226494919463903404),(799,1751961285056643118),(812,134704335896755),(816,968370137823658119),(821,1675405039931916340),(822,1675407238955171892),(830,1135043461982863540),(831,1117027414004367540),(832,1135041812513849524),(833,1135043461982617780),(837,1837534626651488310),(846,292182261094393750386645344270),(851,1008889887535603799),(853,98967926194222),(872,316948317427443050602844864534),(878,136355885326525),(882,1876176),(890,15643415500136571977790),(894,1819525176280154208),(895,14351864145614343323654),(896,936862532081139847),(897,139099898593326),(898,14647012050793696149510),(899,14315123789751604543522),(900,14942159955973048975366),(901,15089733908562725388294),(902,15089887040847405711394),(903,15385435771892159299610),(904,3449143),(905,2297191832183339903323989119398439990690234382),(906,963865988372881454),(907,3547451),(908,1121529913650372809),(909,14499591230488700059682),(910,1541626551262151097847801211600902),(911,3350797),(912,3481873),(913,3547409),(916,3449113),(917,3514649),(918,3547417),(920,3416349),(921,3514653),(922,3547421),(923,2596388618048186500213983888490518),(927,86744486120295427716988942),(928,316948317427443050602844831758),(929,14647165183078376472610),(930,14757679017633627095070),(931,14499591248083033849922),(932,15938563405315924803646),(933,7896030709700805869654),(934,3186983),(936,3285287),(938,3350827),(941,62871780463815627174445190),(943,3547439),(944,3186995),(946,11326598117525976858630),(947,3350835),(948,2892087),(950,119861130018911),(952,3547447),(953,3383611),(954,2596440616365613470554450263687210),(957,114852675792886372512522269),(958,3187043),(959,3187015),(960,711649014735487006),(961,14647165200672710262850),(962,2028448957264014187361744988487686),(963,3285357),(964,3318087),(965,3318097),(966,14942313105852063088706),(967,15052993570294320398402),(968,3318099),(970,133050705985670),(971,3187019),(973,38884097446799227845398842472791531578),(974,968387731351847059),(976,3481935),(977,125908443971679),(980,1116972981198831736),(981,247614002861624614445631684626),(982,96218408689806),(983,1053922586415644778),(985,3383639),(987,3449175),(988,3514711),(990,3383643),(991,2842911),(992,14698266670),(994,3514715),(996,1288077325875011610),(1001,13909421545661928276048),(1002,94905289007684416478355482),(1004,3394610777814538117142),(1009,3383659),(1010,3416427),(1012,3481963),(1015,1783485382936592428),(1016,38689684907728950354436127),(1017,269902968788159846498022473772),(1019,309520677191744295698539462687),(1020,138554774249673),(1021,4949472500775224442290482588057747),(1023,136904366022863),(1025,1135035764528775371),(1026,2842959),(1028,13909421545661928276056),(1029,9187316319954550644782),(1032,94905288935628472513347613),(1033,856692290065372727563801321501),(1035,3416445),(1036,7932937716893443678254),(1039,2596448046424512694996076985827384),(1040,1094492920239800467),(1041,15348267594957219151934),(1042,15495841547546895564862),(1043,16711729318),(1044,68915929865480813025755282),(1045,1135026963334570077),(1046,981904030141407383),(1050,121509995192496),(1054,25995004548547369836634130),(1059,102816552435775),(1067,684627416971264024),(1085,10551947485560401289245),(1090,127558516940969),(1100,75264303285685782591512770),(1101,76171514204269013099806900),(1116,1906774311216278323432960368492558),(1117,29319845722928921511976982),(1119,819735405792378934),(1121,837749804301860922),(1122,2231297813008084768923774747885582),(1123,8634058129426297249996),(1125,927821796849270862),(1127,963869287847886934),(1129,981864992377716826),(1130,38884462676264130484916852317862871066),(1132,8634058125577939419334),(1134,3652752582862803386374),(1135,1135035764528775372),(1137,1135006073687965820),(1140,124258706972807),(1141,316950433269001833483308859421),(1142,4178656753193337445729113929236614),(1147,950366185211486346),(1160,1089954680828338265),(1185,118211594346631),(1230,1117010367815278650),(1237,1094495120471548102),(1238,1026942225639678146),(1239,113813010628689),(1240,113813011112078),(1241,118761685925959),(1242,3383583),(1243,3449209),(1244,8264979067335235330075),(1245,127558516859049),(1246,2596448046424069914591512263852057),(1247,2892063),(1248,13023824688490857283598),(1249,15237587130514961842238),(1250,8412728726839155589314),(1251,1121530463540412625),(1252,316950432973840415854866948125),(1253,316948317427456578998007169086),(1254,316948317427456578997738668094),(1255,2892091),(1256,21270102396305980408148146756421730326),(1257,972895730972352647),(1258,1026940026280878283),(1259,68916778559838786648817806),(1260,3547423),(1261,15790989452726248390718),(1262,2482463),(1263,6937099130071479023229522543820815),(1264,101167352135703),(1265,11585118260682304167978),(1266,86441664500193498298048526),(1267,73148055835491134084399250),(1268,136351656632407),(1269,136353804632183),(1270,963870386017198219),(1271,747749033136291575730931097614),(1272,6125748266591521449312779784929294),(1273,11179006164834193850394),(1274,30225137972940911122120722),(1275,968374535870169230),(1276,113813212414091),(1277,1135043461982617785),(1278,118761685901459),(1279,15570935984),(1280,118211527385238),(1281,11179150281119902154766),(1282,118211795427475),(1283,9335034405326771839177),(1284,16712040624),(1285,127558516924591),(1286,96768768458887),(1287,1053955574717079606),(1288,963850593868234838),(1289,6715330993791345016878),(1290,819750799357239312),(1291,851267201528725534),(1292,3514721),(1293,3514703),(1294,837769596852756510),(1295,2892123),(1296,12802319643320634392602),(1297,3416379),(1298,2580767),(1299,114852675792881974466011165),(1300,1134987379708313724),(1301,1008886590141939808),(1302,68917073748282960456048834),(1303,118211460325578),(1304,8633787827675942182942),(1305,100617126535338),(1306,12282355882),(1307,3481903),(1308,67705712620638843091812430),(1309,8265127720761850642528),(1310,1135024764445753439),(1311,117661569892447),(1312,128107534688406),(1313,86744781268205005653196822),(1314,2810143),(1315,292182262275129497288859443226),(1316,1135043459901522039),(1317,2547999),(1318,1117005969500332110),(1319,963870386419589150),(1320,792729753295634571),(1321,100617260753046),(1322,9150593984536427307062),(1323,2892119),(1324,3514655),(1325,13356465086961449254954),(1326,1117015867252465760),(1327,932341891634380959),(1328,14315123807345938333762),(1329,1117010365936230430),(1330,1116992773750186014),(1331,15167774855),(1332,716150965162065966),(1333,7932924192900087103622),(1334,8264857502583775559738),(1335,788217356300238987),(1336,842269348257251467),(1337,14430003350),(1338,932341340804694166),(1339,1117015865104982112),(1340,12617973935),(1341,100617126535310),(1342,12282355854),(1343,12987084341976316436560),(1344,3383631),(1345,2892111),(1346,2028466291749516073564784185065478),(1347,3416411),(1348,1134993976173994014),(1349,118211460325518),(1350,138550344384558),(1351,1139547611231748312),(1352,129206576349355),(1353,2744607),(1354,136354475286653),(1355,139102181236912),(1356,13288988841),(1357,102266259619903),(1358,927837191353647150),(1359,117660831694943),(1360,1053955573106466846),(1361,12550651934),(1362,1597606),(1363,1013423727357304998),(1364,16980377696),(1365,8265123215508995563547),(1366,842269899086741643),(1367,932347939015483531),(1368,272375220170643725414817775630),(1369,118761148981384),(1370,134702658117778),(1371,100617059377294),(1372,16711983288),(1373,14564270256),(1374,118211392790675),(1375,1053965469784858720),(1376,1135030266030686301),(1377,13872496542762679066649),(1378,1116994424628682904),(1379,15570698349),(1380,124524082331790107717861432),(1381,113812742193233),(1382,1135037413930401964),(1383,76170886767241738325426342),(1384,16616688732438838669006218255830958086),(1385,85837127803408787347546131),(1386,1288079525166702614),(1387,11745411214),(1388,119310904795302),(1389,936862535235526815),(1390,124259244040358),(1391,76169189653278356986470556),(1392,1135009373028163740),(1393,9150422825756194070571),(1394,73148055835488931839885447),(1395,65289927304997658451706002),(1396,87421510336535),(1397,9150593954294085918775),(1398,1058466322848465038),(1399,113813010628743),(1400,8707872122370828664976),(1401,106692426492474327390945336),(1402,101167352111254),(1403,873796744135131270),(1404,1302623),(1405,113813011112134),(1406,1117027414004408500),(1407,2231332483791665460843981494894618),(1408,103915594293390),(1409,56221766037665589102788671),(1410,109411845445267745006903343),(1411,103366375375017),(1412,15839396041),(1413,8634058129426230091926),(1414,70730204160228680669446282),(1415,71637525808821448371355824),(1416,7158165463547197513866),(1417,123709823844559),(1418,932332543839166510),(1419,113647623803040771749904440),(1420,93697912764113224678694934),(1421,1094475876803010707),(1422,4036471886348476569751980345999374),(1423,118211393175694),(1424,8412728729038447247554),(1425,124256626532487),(1426,8412710712439907877058),(1427,936862535503962271),(1428,118211393175753),(1429,96768768532615),(1430,9187505493132019597506),(1431,96768768458795),(1432,6973661989615506342030),(1433,15680227917992938782762),(1434,123708951314630),(1435,95206966857597831939964942),(1436,932356186829086879),(1437,1026944424327389378),(1438,9298280542513307254996),(1439,1094477526070509718),(1440,8043744272225300602907),(1441,7158142941701373878410),(1442,977398780709625990),(1443,1058466322915647686),(1444,10589007612394208985176),(1445,2596388618048186536242780907454486),(1446,10551929457416385806361),(1447,828762948898046099),(1448,232760536037179378823577419798),(1449,2596440616365613605679483058634778),(1450,2596440615458919240968511177744446),(1451,309520677191744295698673778750),(1452,84629271881429188815798289),(1453,14027399334),(1454,26296350451642499535708185),(1455,15975159623998677270554),(1456,73752592532275843088703636),(1457,15839592617),(1458,16711811248),(1459,316948316947800696835816341526),(1460,12765709902292852490266),(1461,2028466291749516060052333485178886),(1462,856686849419560108616812060701),(1463,9298212983021070164176),(1464,68915929865478613935382674),(1465,8744783628215023845549),(1466,70126110230343784080998573),(1467,129206845071506),(1468,10589007612394208952400),(1469,274852008530183857402108174353),(1470,10551960980964509982742),(1471,292183168932524154519998906393),(1472,118211594543254),(1473,136905506881749),(1474,62871780463815627778539664),(1475,114363102093451),(1476,38689205310399632647012378),(1477,316945899096161463729109155910),(1478,86744781268205005653295126),(1479,2454463744304090334784361051922446),(1480,316941969755170284161674199062),(1481,15168102569),(1482,106390194929471083827028041),(1483,106390195037559124554121241),(1484,2596457949944605558562596508385309),(1485,579421832480570821402724253834),(1486,930969599633477182631983898649),(1487,127558517186767),(1488,11622025292067889725502),(1489,2596440616365613470553899903827994),(1490,13023824688490857316374),(1491,2596440616365613470552250971996182),(1492,2596448044005849295427189585887257),(1493,118761685926023),(1494,113813011087441),(1495,123708951314567),(1496,15033401440),(1497,86441664369585258934517785),(1498,13023824688490857316366),(1499,2596388618048186500213983888490510),(1500,1121520017039089872),(1501,123707541798975),(1502,29319808793404828972982298),(1503,810745251451093022),(1504,16711811247),(1505,130307229155533),(1506,123706735443998),(1507,307044494512725194975226642484),(1508,8265100726655300206736),(1509,950360688727310483),(1510,1121515068766748853),(1511,8560307181378587918530),(1512,100067437764751),(1513,16712106200),(1514,810743601982406702),(1515,15200693630821596889168),(1516,94904034426425421198606367),(1517,104575551798932479471476767),(1518,123708950274119),(1519,614085967264501865862003212471),(1520,15839133801),(1521,70729023428980979902275750),(1522,21269879237803836422893505246585413649),(1523,16711958694),(1524,1053944579802652841),(1525,139100771778736),(1526,2596440616365613470554450263687194),(1527,68916704750337343626526855),(1528,118761685926095),(1529,16712040656),(1530,86441664446150300890513425),(1531,55499650356856903830861492215396040783),(1532,136905573990583),(1533,123615100291544634567647238),(1534,9298280538114992349392),(1535,1135035764260479177),(1536,129206576349357),(1537,118761685827607),(1538,7158129430352400441490),(1539,986406529786888339),(1540,118761685434451),(1541,129208186962093),(1542,104576695506072249255059485),(1543,968389378673074311),(1544,56831271436799871424332747846074318855),(1545,9039931538342447481026),(1546,15570960529),(1547,316948317427456578998007103550),(1548,13466573562360965169186),(1549,16979968046),(1550,11677958190),(1551,118761684885575),(1552,856719797112265680849350508615),(1553,8929206035155875692742),(1554,15168364745),(1555,8634058125577939419337),(1556,136904366022857),(1557,122407096840658888262115334),(1558,2150183031385254387290908018622474),(1559,15839338672),(1560,55011991501149145550733358),(1561,8929206035155875651785),(1562,8412566572510404124811),(1563,1094492920843780243),(1564,113647624059749799002292312),(1565,118761685434503),(1566,106691762288069591509319694),(1567,828762947153215635),(1568,15571107911),(1569,138554170278089),(1570,2596440616365613583145538580324366),(1571,3186787),(1572,8633913992245572583562),(1573,8929206035155875668169),(1574,1089990971088363721),(1575,118761684885527),(1576,316950432973853928303419154461),(1577,1044959370579132584),(1578,8929061901822569136274),(1579,8929061901822099341447),(1580,1026938926433222798),(1581,9187505488733838868674),(1582,118761685704839),(1583,8560307183028392280258),(1584,9298280542513038860504),(1585,9298280542513038819529),(1586,71032952218554089573294274),(1587,936862535503929483),(1588,136904768684185),(1589,1139547610493149365),(1590,2596440612436383308479007469854745),(1591,76171514204266814009647305),(1592,842273746773524627),(1593,136903694672041),(1594,68311983586115197739450512),(1595,15570698321),(1596,968389382498607251),(1597,133606435135689),(1598,8006855317920656318642),(1599,86441664482179099520131086),(1600,138554170351817),(1601,114363101986891),(1602,819750800968704143),(1603,297140974198442152776033648692),(1604,8412710712439840768194),(1605,13288915049),(1606,21270041529267106657726320818088435741),(1607,1058460275534053515),(1608,1094493471136735379),(1609,64987511328610068601061430),(1610,136903627759821),(1611,27808651491856697866313753),(1612,127557308981417),(1613,15570952337),(1614,1058460275534569670),(1615,1026937277300465858),(1616,75264044999739704438554818),(1617,70126110248358183530201282),(1618,15839396015),(1619,10551947485560669921311),(1620,1117015863091470423),(1621,94905289007702009469853725),(1622,8338896709048270700678),(1623,96218878656654),(1624,12214681654),(1625,15772368986),(1626,1121524964774166722),(1627,14698332214),(1628,932356186829086859),(1629,8633913992245169733770),(1630,10551947471814895312910),(1631,515045625707151570402731442310),(1632,7933032293586741485707),(1633,7969961822627082592394),(1634,14698135582),(1635,15772418144),(1636,68916594069876203125751947),(1637,37554707114974620857205136166666821654),(1638,15369437304),(1639,517497626401443673728512393278),(1640,7158124910807975280774),(1641,113812541137055),(1642,130870278536229392593797158),(1643,91280430280468210943123498),(1644,13960085609),(1645,15369691343),(1646,1022436975872401546),(1647,14027448415),(1648,14631485535),(1649,136905037054153),(1650,245127845437653925773738852358),(1651,927828394320977935),(1652,12550865069),(1653,2596440616365613547116742635151382),(1654,127557778923686),(1655,103366625961301253300871199),(1656,7600896314770914394139),(1657,106390195055573523063570461),(1658,1089970077414260882),(1659,1026919682966675591),(1660,68915929865480813361356946),(1661,70729023465010326878339210),(1662,8412526042313250930856),(1663,6862999537922155364410),(1664,56221766037665589102796863),(1665,981886985562701887),(1666,2231297816937720917015170698657806),(1667,8412728728488490205378),(1668,1876144),(1669,12550848566),(1670,102816552304703),(1671,12416393279),(1672,102266796490815),(1673,8412553066109837049914),(1674,810742502202261534),(1675,465521978879489530049099808922),(1676,1135035764528513196),(1677,9334890271994941784127),(1678,7158151948349799022735),(1679,7158124925652993040530),(1680,264948488215860274010175807505),(1681,8338892204900028301446),(1682,133606434980006),(1683,136905574121641),(1684,6862977020473640075402),(1685,264948488215860274008162443278),(1686,63775559788054306108407834),(1687,16979836958),(1688,102265252479034),(1689,9334890270344130060318),(1690,104576031423286146071388186),(1691,62569069330520607659778214),(1692,9150593986187641815192),(1693,7969961828123432771734),(1694,38884462646547525208063485972811603982),(1695,9150287705671201398812),(1696,9150566928848098377817),(1697,8264979100320718872634),(1698,109411845445267746617516079),(1699,8043492053604476100638),(1700,136904365645990),(1701,70124486651089690659840030),(1702,1049440430218125464),(1703,1121499123834814637),(1704,138555109933185),(1705,9150422813659485626426),(1706,8265105198913141022806),(1707,5829855740962542395422),(1708,8080547694432385982598),(1710,1117015867252736089),(1711,8265105217059244146777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404612,get4 s2404612 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404612 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x66e431850912a9 0xc6a6adc2ef0631 0x284232cc4fb0cb2 0xccc4b94d6194d6) (w 0x3584109831d0032 0x358e0d6817d0302 0x7646b2c2af0535 0x1e040bc805b00aa)) (q (w 0x2fe432c81330256 0x358c45a88a70666 0x358e28085150a12 0x641998ca910c9) (w 0x60442b8213063a 0x60642981ad02fa 0x641998ca912d1 0x6b451d8213063a))) (q (q (w 0x6060c08d631156 0x215e18d80df1569 0x36409b8007030d 0x22d41998bf910ae) (w 0x214c28088a70a16 0x28ee10a829e90af 0x13ea6b1c05b00aa 0x358c0c3812b01c2)) (q (w 0x6040e281cf10ae 0xe241a285010312 0x85418c40e18082 0x61e1c48cc48303) (w 0xc7404c84ad03c5 0x29cc4fb866109f6 0x21ba0bac13102ea 0x26220c4c9870a12)))) (q (q (q (w 0x10242bc8710a12 0x49c55a4d63842a 0x2fe46b1831d0632 0xd1407081751aba) (w 0x14040208187038a 0x7140ba8d5d0666 0x1041a28501030e 0x646af417581c2)) (q (w 0x2640718a6a8033 0x27dc33084fb0636 0x2cc41c141878262 0x7fc67c4661872e) (w 0x19841cd82ab054e 0xc5417782d90cde 0x2cc600881e28cc3 0x49c0d886610301))) (q (q (w 0x2ae40dc834515ea 0x640c38d5d17f2 0x140402081c501c2 0xa9c1be839a8033) (w 0x192c1398cfc81c3 0x28642d8846b0bf2 0xe5c17c86cd1036 0x22bc2ad8a7906be)) (q (w 0x15c14c41878cca 0x82c55b80930cc3 0x285c1be81d91a2a 0x24e45b88a3072e) (w 0x19e40498bbf0735 0xccc4558187116e 0x145445a8bf90766 0x22a442985011156))))) (q (q (q (q (w 0xc6406d82d88127 0x17b41d94187863a 0x61c1058d14942f 0x3841c483451a36) (w 0xbac0c04bbf8d5a 0x28ca0c0c04114f2 0x29e41c18cf984d2 0x73c5df81810562)) (q (w 0x1b9c37980410126 0x5d41c48019068a 0x2a9c12180a88303 0x317410a829d0532) (w 0x34541cc81d70a02 0x142c453832b065e 0x214c0c08333116a 0x1040ba80190126))) (q (q (w 0x6637386f30712 0x202c5fc81310cb1 0x145428488fd11de 0x2a6c42c81c511e6) (w 0xd1428080410032 0x1060de8019870e 0x141c6a585ed1169 0x22ac57a8125114e)) (q (w 0x287400c8d0f03aa 0xd140208a9b0712 0xdec1bb8d148033 0x24e04e8a8a8083) (w 0x34520bac6610539 0x29920c0c2bb056e 0x124c67342438bda 0x1ad44594659890e)))) (q (q (q (w 0x1a942688b0e8cc3 0xc62405c6a91a32 0xa7250ec18706aa 0x3582116c22d0452) (w 0x4c44fb817f02f6 0xfd61dd83f493ef 0x26c61dd84211361 0x11ac2a48a1f14fd)) (q (w 0x29459c846707fe 0x17e468c45998b32 0x33f41208d1694ff 0x2c3e1cd832f0656) (w 0x35725dfc0991559 0x232a68bc5010d52 0x1e6268dc1e319a6 0x17b435447998eaa))) (q (q (w 0x27be31d89ee9a97 0x23da2e2c3ad0b89 0x13cc41648f78756 0x14e0298070905b) (w 0x1d2a038c5d30c6d 0x1a9c6aa46378262 0x1d2e1d48c888d4f 0x20a25edc59d17b5)) (q (w 0x16846774829802a 0x2c0e6808b029913 0x30325b6c59b16d9 0x168c5fa4c0d8b3a) (w 0x204e2cd881297eb 0x2792625c3f71895 0xefc63149e58b3a 0x281e1fb8a0698c7)))))) (q (q (q (q (q (w 0x339263fc5a118fd 0xe8c3d54ce583c2 0x315e0048c568f57 0x31b2643c5cd190d) (w 0xe846164c6d8a12 0x29fe0f98a7e985b 0x2dd245cc3891171 0x167c6084b7583f6)) (q (w 0x2e3e2d08b8e8b3f 0x2fba475c6f911d5 0x16842954bef801a 0x11461c384508a57) (w 0x2ba608c6871995 0x20a2056c0ad000e 0xe244f240af83fe 0x148e2918c329053))) (q (q (w 0x16224f2c38d18fd 0x18ec6a245898d7e 0x22e62ce88b89867 0x2e3a5aac59b16a9) (w 0x1be46284b8f8d0a 0x2e6e0528b9a98a3 0x303a63fc9291a25 0x84c62a4c0f8056)) (q (w 0x1a843244ccb9a22 0x324c0af8d2c8d43 0x1b9c35d82511216 0x21fc0e2890d0032) (w 0x23941a28d110372 0x340a128c385070e 0x20e46588d21196e 0x21fc0e2890d0382)))) (q (q (q (w 0xd1468883850372 0x94402f82589927 0xa6c58083d9163e 0x324c4838a130736) (w 0x15ac124838711ca 0x21fc0e2890d1232 0xe141a28d110372 0xe141c388e50562)) (q (w 0x44a128c3850226 0x176c14e4113870a 0x16641588649196f 0x245435b890b02be) (w 0x2464628856b0c3a 0x1b9c12889090226 0x21fc0e2890d0de6 0xd146888a130372))) (q (q (w 0xe1c4728c93120e 0x2b141cd4113870a 0xe1c56b88e484a3 0x13c42334599870a) (w 0x44c677c46b1427 0x16641c28c93120e 0xe141c388e50562 0x166461885328b33)) (q (w 0xe1c1a28d110226 0x33f45ea4113870a 0x193432585d104e6 0x20342b584be8a67) (w 0x23f4319869711fe 0xcbc199832b17aa 0x1bcc37686e70642 0x16660898019070e))))) (q (q (q (q (w 0x160637986e70b01 0xd7c2c086d711fd 0x23cc43e85990736 0x19342f481b90032) (w 0xe1c0e2864b0c3a 0xde41cd459988d6 0x11d442748e58656 0x11d44434c3192ca)) (q (w 0xda42c04c939062 0x344e13682589a03 0xa6c30ac61500be 0x44a690c0a5164e) (w 0x2a445194d2d94f6 0x44a519c46b0226 0x344c14c4d45842a 0x34b404c8a331a8a))) (q (q (w 0x11ac1a2864b0b32 0x28ce00c8d008b33 0x340614c81751a25 0x2a6c0898d13842a) (w 0xcac1cd4d2d868a 0x22bc0208cfd1a8b 0x21dc696862f0be2 0x187432681131466)) (q (w 0x11ac1a28a9b0c96 0x35561c48599116e 0xe6c1c182eb0631 0xcbc1958cfc9abf) (w 0x358c10a8d5e9ac7 0xe2445781130c5e 0x34b41a28a9b0c96 0xe246aa88ab039e)))) (q (q (q (w 0x34b623585990c96 0x34cc680820b19f9 0x192c69686330c56 0xd142cc8a9b115e) (w 0x166623581130712 0x23fa5a7c127169d 0x34b630e863318a2 0x2f52699c2eb0635)) (q (w 0x1a5a6aac32f0656 0x34b43e789b717c2 0xccc6aa88fd0b66 0x1bcc37686e70642) (w 0x21f42cc81130032 0x18041a74d2d870e 0x57c5698bbd13ea 0x1a5c47c88f10652))) (q (q (w 0x17a447d86b50d6e 0x28cc2b588eb0cd2 0xdf413988ff0c92 0x23d41c286ed04b6) (w 0x1f5c38b873506be 0x642d987cf136e 0x23f437985990dce 0x1504331425b870e)) (q (w 0x20642ec88fb11de 0xbac18d83190202 0xd1437986ed17aa 0xe1c1cd81130032) (w 0xe0a1a7c6490cca 0xd141a781f51836 0x642d987cb0f66 0x96c37985990dce))))))) (q (q (q (q (q (q (w 0x34b41cd81bd10b2 0x6e443e81c511e6 0x314460e434f870e 0x1a441a783858c3a) (w 0x1f3c4db887d0dda 0x1b9c00c81b90b66 0x71447986f30b32 0xe121a7c38711fa)) (q (w 0xd3a1c2c6f3070e 0xe1432485e90bda 0x16640dc887d11e6 0x44c53d8387038a) (w 0xe6c0d88d32869f 0xe161a781130656 0xe1467e8cf90225 0x19742e245419a12))) (q (q (w 0xc7c14c85e7048a 0x206661783e1042a 0x92440c862f1a25 0x33f42a0839b0362) (w 0x34240898345070a 0xe161a7809f014a 0x82c2a0c1b10639 0xd3c0898385065e)) (q (w 0xd3c6968540870b 0x15061c281130372 0xe1c089821117a9 0xe6c1c3887d04b6) (w 0x8a4324425b9a5a 0x20661c18bd50dae 0x96c40c82731411 0x6f40d888591a66)))) (q (q (q (w 0x23cc69685410736 0xd141c281b9038a 0x96e1a78113070e 0x9b405480c10c95) (w 0x29ec10a829902ea 0x2a6c1c488af1ac6 0xd3e089834504b6 0x17141c2c45f0bcd)) (q (w 0x91413682d50c96 0x150610a8299063e 0x29ec1a7809d0f02 0x2a6c1c488af1ac6) (w 0xd3e089834504b6 0x299a40cc5b31155 0x23e618f88f58cba 0xd3c00482131996))) (q (q (w 0x44c12d8a9b14f6 0x286440c434f868a 0x1a5c054880d154e 0x192432585e90182) (w 0xc4c14c817504da 0x358c53d834f0056 0x1bcc37686e70642 0x22bc2cc81130032)) (q (w 0xe2445a83451536 0x5c69b434f84b6 0x5d414e87810152 0x306e015831c9467) (w 0x85414e80c11466 0x184c6804a338c96 0x2a6c1a78a330532 0xd141c4811304b6))))) (q (q (q (q (w 0x96c54d8113042a 0x16ec6a5434f868a 0x2a6c10a81869467 0xd3c199825b068a) (w 0x17b43524c1d8226 0x3074696c2f91a27 0x44c1a783330736 0x34de5b2834e983b)) (q (w 0x22da519c3331465 0x1874332866f0d96 0x17b437386490d4a 0x22ac2d987cd102e) (w 0xd7c69b8c1d1466 0x96c1a783330736 0xe2437986e70b32 0xc7a12dc1130032))) (q (q (w 0xe1c47d434f85aa 0x440ff81e28713 0x1b2e02d8c048b33 0x5230cc6190b89) (w 0x311c3034a33969e 0x17142ef4c058e0e 0x2eee1a28bba983b 0x2a321c4c6ad0711)) (q (w 0x1c0e2b5855d0e06 0x6437986e70b5e 0x311e3e5838704b6 0x21f46238bbb11e5) (w 0x1aac12d4bbb870e 0x2c5423446ab870e 0x198c46a83190bba 0x1aac5a786b5059a)))) (q (q (q (w 0x643738b89092e 0x57c2a483ff057a 0x23c45dd87bd0de6 0x44c43e88f30e06) (w 0xe1c12d83451536 0x1bcc475866511f6 0xe1c43e88f306d2 0x661c387c10032)) (q (w 0x96c00c83891519 0xd1454d81c5070e 0x6415b8d548033 0x6e41c3811304b6) (w 0x78a00cc3451536 0x3342089cb110426 0x1a921c3c127025a 0xbbc18d438985f2))) (q (q (w 0x5466846ab8d4a 0xaac0ff8cf70022 0x543d44703854e 0x1f064cc800b0022) (w 0x30fa43ecd230bcd 0xe1c53a88d5824e 0x44e66980a50226 0x34508863714e5)) (q (w 0x2c56203860a91e7 0x6600c82b104b5 0x346212dc5f1159d 0x227a567c2290d7a) (w 0x1a5a5ddc0191546 0x133427d48099012 0x2b3e5678298987f 0x96a623c5f11a31)))))) (q (q (q (q (q (w 0xdbc00a825b8416 0x3424587837106ea 0x82c63f4b0f8562 0xe541bb837b19f6) (w 0x1f4c34b4cf78032 0x67c2f4846b0aaa 0x340413586490c96 0xc846b183130532)) (q (w 0x33dc2bb8a79125e 0x342437986ed0dce 0x35406c800f0562 0x217409589210a12) (w 0xa6206ac0190232 0x34246b18313048a 0x82c18c47d38562 0x29e41bb837b18fe))) (q (q (w 0x36c58780d50fa6 0x24c206ac01901b2 0x6430e862b0b02 0x33ee0608a7a99ef) (w 0x14cc2c083791261 0x82c1898a7906be 0x192c30e82790032 0xd7c53c45338562)) (q (w 0x14cc68087d319ee 0x22040ec8cfb0c96 0xac4492850901aa 0x4ac587885d1242) (w 0x35600c811901b2 0x9143e9862b1abd 0xac432582991a02 0x2a453d4119842a)))) (q (q (q (w 0x4640eb82b1090e 0x2cac58780d5039e 0x35606c800f0562 0x35408ccd0d1a21) (w 0x5d412088c281ab 0x646b183130532 0x14ce1588b2b1a12 0x14cc53c82b119f1)) (q (w 0x8540ba47d381aa 0x3541588b2b1186 0x96c67e4a7b8032 0x1f4c53d8beb06de) (w 0xac4684853314f2 0x2b3c2bf425b81aa 0x343c53c84dd17d6 0x344445f8135049a))) (q (q (w 0xac459580d504b6 0x26f206acbbb071a 0x1bcc37686e708ea 0x14ce0518a0c84b7) (w 0x15fe244848703b1 0x1f4e14e85db08cd 0x26f61b8836f19f9 0xc5a506ca350231)) (q (w 0x29e41a989bd0416 0x342450682411ac6 0xc5e08c80d50562 0x358a1a9c2150231) (w 0x2bd41588d090a82 0xa7400c80a31186 0xc722a0c2b102ea 0x283606a811906a6))))) (q (q (q (q (w 0x2a400488f51995 0x9b418f864b0182 0x34242a08a0d1ac6 0xa6418b811901aa) (w 0xac41a98175053a 0x46615b8d4e81ab 0x95e00780d904ad 0x1ae4459838f11f5)) (q (w 0x2c1a06ac0d51536 0x49418d43178576 0x125c0aa8b8886a7 0x15362a684f88a83) (w 0x265447ac01519e9 0x4400a81e8941b 0x2ba53dc5cf0016 0x540f14a9b8592))) (q (q (w 0x7fc583c011159f 0x137615384dc961f 0x26025ddc4cd0d01 0x25fa665c8930aca) (w 0x2bba67bc8910aca 0x4143854aef8146 0x83c54d831a99f3 0x1b9c5cb420f8062)) (q (w 0xfcc59246f38de6 0x2c9627d84ff14e6 0x1aa260dc02d1835 0x4da1fcc3f907ee) (w 0x1a0267dc51f0a5e 0x214a340c2d30592 0x4ac18d4d0d824a 0xc741088a9a9a47)))) (q (q (q (w 0x11ac22d4d378636 0x226e44d83b29a9f 0xaac29d4d5f8bf2 0x359e33481ec8a77) (w 0x1aa26b4c6b51161 0xcfc2fa86a50b0a 0x142c08689d08b0b 0x57c68249d1864e)) (q (w 0x1bae37586e9080e 0x1a94693833914f5 0x349e05287d29a0b 0x54008800b0f5d) (w 0x2c0f24d6b9322 0x2c4654d6d802a 0x35be4ae80150022 0x16b26b8c2bb0735))) (q (q (w 0x16b60418407187a 0x239a61ec2cb0631 0x222a6b9c04b0032 0x69c4148d7582ae) (w 0x35e62f68c529aef 0x1754337867911e9 0xe6c15b8d711a26 0x543568cf48cdf)) (q (w 0xdf43468ccd0cf3 0x2d8a67ac66f06f2 0x19bc2fc86a50db6 0x18ec57f466f99ea) (w 0x16b236dc0190472 0x248c41d891f0aba 0x153c4958881124a 0x256420389768b5b)))))))) (q (q (q (q (q (q (q (w 0x641c5890095ff 0x35c60b48d7499eb 0x19e26bac4070fb1 0xcfc19c85d30c66) (w 0x9e46bc46798cde 0xce419f8a7b0666 0x342467e4d7b8cde 0x35ec5ea82b11afb)) (q (w 0x2f56337833f0672 0x19e45ea82b71411 0x2f5604189608cf3 0x35ee08a810710c9) (w 0xadc2ea82f511e9 0x1ab45b186490dbe 0x1bec28a89ca96c7 0x35fe2a7898910e2))) (q (q (w 0x23d26c0c5c518a5 0x28aa6c1cd810656 0x361600880150016 0x174c11582b11b05) (w 0x17144428d829b0f 0x25845cf8970910b 0x27341858639021a 0x24b443886870032)) (q (w 0x1f5c3b88915133e 0x17144d286fb0b66 0x26926c1c54f0642 0x360e1008d831222) (w 0x1c01682590535 0xcdc6c189889b13 0x358c5f48d0119fa 0x21da442c5d3110a)))) (q (q (q (w 0x22926c1c15f02d2 0x3a26c5c59b0b3a 0x362c4b080e98c72 0x168c31c845a9b1b) (w 0x210c45489570102 0x2ecc4524d8d9b1a 0x152c2038863120e 0x5644404d8f9b16)) (q (w 0x363c6c1889f1b23 0x1e7c4ec8a8712fe 0x125c4cf8d8d0f4a 0xd0c1e382f309b2) (w 0x177c11383c9074e 0x24826c6c5c50bc2 0x363e42e889f0212 0x35ec42d81091211))) (q (q (w 0x244c20189069b27 0x11ac2e98d8c9b2b 0x123e249848f090e 0x101c39c87e50c11) (w 0x234c31d82391052 0x31fc6b78d150cb2 0x4400a800b1ad6 0x358c197832b1aaa)) (q (w 0x73c2dd80d5091e 0x22140ea8487038a 0x1b4c6c3864d08d6 0x174c30e86330c62) (w 0x1acc357867916c6 0x1922247c6ad0d62 0xe4e1c988858dae 0x6414489dd1051))))) (q (q (q (q (w 0x35564c28d8496c7 0x123c36a83990c91 0x22141cd43938726 0x16745e2448f8726) (w 0xd32442cd7311e2 0x8e46c18659166e 0x1ab43578d8091e3 0x2cde24782b10576)) (q (w 0x220403f873f1979 0x20ec0e281cf113e 0xd444148a308e7f 0x1d5c3ae8a2314b2) (w 0x8e44cf4a318516 0x2f163ab8a2306a2 0x8e4424807f1161 0x360c5188bc5050a))) (q (q (w 0x1784100873f039e 0x221435686af0b8a 0xa8415e86b10562 0x191a518c6b3091e) (w 0xde436b8d6b11e2 0xa84357835f06fe 0xaec1588885056e 0x23c635986b1091e)) (q (w 0x121c32c8d8b0e25 0x134c3fd471388d6 0xfcc27a8539026e 0x174c36a86d30b7a) (w 0x23c40ea87130c8e 0x28c415f831b0202 0x8641e4873f038a 0x19e42f085df0402)))) (q (q (q (w 0xa8435686af0b8a 0xac444282b7057a 0x1ac41c9848f0576 0x18ec4cf46d38d66) (w 0x1ab435786d30e27 0x1ac424782b1110a 0x71406a46d38d66 0x168c5cf89568e7f)) (q (w 0x29640e78d770eda 0x22a403f89ef0eba 0x25f44918843038a 0x1acc442873f0da6) (w 0x1ab435785c50d62 0x123c15882bd0542 0x1fee03f8b628da7 0x1ab459b86d31311))) (q (q (w 0xa1410085e08da7 0x18ec00c8777146e 0x13b44b948858472 0x28642d786e10df6) (w 0xf243ac875d0f6e 0x8042ef8d17050a 0xc64080811f0262 0x22141a882bf0636)) (q (w 0x18ec00c85a50a9e 0x1574448411f8472 0x224208fc11f050b 0x47e08f875982be) (w 0x314a442ccd50e91 0x171433c899f023e 0xaec15086ad0d5e 0x1b4c2d2854f1ae6)))))) (q (q (q (q (q (w 0x6e424782b10d66 0x11d42d6411f8726 0x24ac31d85a5123e 0x47c49643939076) (w 0x1ac44bf86b30d5a 0x8e43fd411f8d5a 0x212c45985ad8c76 0xaf415088f1933e)) (q (w 0x35cc08f897f125a 0xac436985a50a9e 0x1acc35886ad091e 0x1224326411f8d5e) (w 0x1b4e2d188c4891f 0x2eca462c1150615 0x645f64a3182ae 0x2d8e1998318966f))) (q (q (w 0x2f1631e808d1561 0x276c1a6827f0615 0x1cec52c8a230e22 0x1d9c400427f8e72) (w 0x19ae17082c50cd6 0x1a8a3b3c68912e1 0x257a400c5d50ba2 0x35925f6c63d0c76)) (q (w 0x28842a44cd5812a 0x345e03f81a69443 0x159c3c74d6382d2 0x14445ca4d818ad2) (w 0x320e0398c82972b 0x2ab23a6c74d03b5 0x27414d4aad8122 0x361e1128c529b0b)))) (q (q (q (w 0x1bfa347c68f0d99 0x8346a44d8d82ca 0x1d0e3a187ee9a93 0x34623f7c1571111) (w 0x365e2f68a0904da 0x1db25afcb5f0e91 0x2e0a6ccca3f082e 0x15545894d9b8a02)) (q (w 0x157c24e4d9d8a02 0x1c2c2a4854b0f62 0x43c08880490c06 0x1ef456a8829069a) (w 0x5a400c89b50ee6 0x157e35d89668093 0x22242b58475182d 0x1b3c30085488c07))) (q (q (w 0x12ec1f487aa8c03 0x151c2d785b10846 0x30c54387cb16d2 0x20a45088739136a) (w 0x25ac039809d0146 0x156c0b486ef0dc6 0x1ec62748b3a8ddf 0x7246c94d9f96ca)) (q (w 0x73c4b44da195aa 0xd340398b2e9b47 0x321a597c019034e 0x1b3421483e9098e) (w 0x16bc36785b1032a 0x1f4c32644298ad6 0x16c46d2c46b190f 0x2554371855b0dde))))) (q (q (q (q (w 0x1bbe4b782b10c72 0x25cc3678d9d0d2d 0x192c2f485ed0c3a 0x1bbc4b484870c9a) (w 0x1243e58807102a 0x1ba437188cd126e 0x25bc158863912aa 0x25a43e586ee9b3b)) (q (w 0x22246d081cf136a 0xc9c4b94da786d2 0x75432688650bda 0x1f2c3778969090e) (w 0xac46d380491b3a 0x233449b863912aa 0x2cba024c96f1212 0x2f4a377c9d90e2e))) (q (q (w 0x1b344f585010cca 0x1f5c40e87490b5e 0x1be42ad82b10dde 0x2d9240ec1690032) (w 0x204c4aa8b2f890e 0x27ac6cec1cf1112 0x1bdc6ce89729b4f 0x1bbc3e38da70e92)) (q (w 0x6440e89690562 0x259c024816912de 0x2fca377c6b50d6e 0x27ac34382e50c3a) (w 0x1d2420283e908d6 0x156c5b485af0b62 0x24244b589370df2 0x2a1c40b87cb1b46)))) (q (q (q (w 0x368439c89b513b2 0x12437783691112 0x259c3b6896f02d2 0x248400c86b70d6a) (w 0x6aa024c971114e 0x641a686ef944a 0x19242f68342903b 0x9a41368a791b3b)) (q (w 0x17c59c4da1919e 0x7e468c82590bb6 0xa6c14e820d1b42 0x25bc31c8955014a) (w 0x1b0c4b881bd0d6a 0x192a6d0c2b10092 0x11ac23a89551a42 0x222437c856b182e))) (q (q (w 0x6e42a789691082 0x248400c81c50382 0x255423a86ea9a43 0xa6a375c073014a) (w 0x259c4b786eb1b2e 0x1d9c2b586b70d6a 0x25a4420888913d6 0x7140e081b91a42)) (q (w 0x12449086c31212 0x1bfa024cda10562 0xfa43c246eb8222 0x10c26380c50042) (w 0x16bc2d886cd0856 0x65c0ca81a7034a 0x1ccc52c8a19102a 0x15ac1a587790ee6))))))) (q (q (q (q (q (q (w 0x165c00c836902ae 0x156c39b40438df2 0x1be42cb801902d2 0x10ae35b876c818b) (w 0x34860b486b712cd 0xba617582e914f1 0x20540ca80eb0851 0x1de43b987331432)) (q (w 0x1cce1068d008853 0x2fd46d0c7bf16d9 0x369e0c585bc9b47 0xa6a6d4c55d086d) (w 0x17dc2314dab80e6 0x36be35689709b5b 0x25d236cc6d90d45 0x2fd2024c0491b5e))) (q (q (w 0x157460b4daf93b2 0x13445ba4db18032 0x2824689880b0d52 0x36ce49c896d0bda) (w 0x25b649c896d1b3d 0x192c55d843f078d 0x18841e78c32887f 0x25bc35a89709b3f)) (q (w 0x1ad44b74db58c76 0x23bc6dcc63b1b6f 0x23ba6ddc9710092 0x34841a64db59b6a) (w 0x36f64b782390032 0x18743638ccf0c95 0x1c343ee83cf1866 0x27bc14682a10406)))) (q (q (q (w 0x1f943af88cd12d6 0x1c5c11c89e31046 0xd9c00c86f90e92 0x5841618ba2999f) (w 0x7344204dbf8032 0x22246678dc180fe 0x1ad44b78dbd06d2 0x1c5c02488ef1212)) (q (w 0x25a437c89eb0e92 0x248400c854f12ea 0xa340d1830c999f 0x229c66789709b87) (w 0xd046d94ccf9b76 0x371617f81aa9b67 0xa326d9cdb310c9 0x37145d14dc19b82))) (q (q (w 0x1c1c37f8165010a 0x22246e082050406 0x1ad46de836906ce 0x29643af871713c6) (w 0x24dc4ed87491b7e 0x242400c88cd12d6 0x1be4490804911de 0xc0c0d4408592ea)) (q (w 0x1d745118a590692 0x36ca6dec0190eae 0xd243bc8a590b82 0xa2414682a10602) (w 0x123a6d9c0191b7a 0x21044aa82bd0bda 0x36cc247c08d00fe 0x214490804911de))))) (q (q (q (q (w 0x5846c64db39212 0x584377835082c3 0xc1418082030e0e 0x2192180c019040a) (w 0x1d7452c85c10392 0x25ac49b8301051a 0x24244778019119a 0xda4444836306ce)) (q (w 0x23bc0428db3091e 0x21649089750092 0x214180c2391b6d 0x153c02488ef1242) (w 0x584383408592d2 0x370c1b382050406 0x1d7c5d1834913c6 0x643a487170ee2))) (q (q (w 0x333c0428970860b 0x1aa2042c8a71b76 0x10ac41143639132 0x36d400c834d1446) (w 0x24844538d210092 0x25d44b986f713d6 0xda40e788888857 0x25d4490842b091f)) (q (w 0x43c375442b810a 0x23bc180842a8dd7 0x25b2215c9210092 0x2102377c2890542) (w 0x28dc377807f03ae 0xd32377c8a70eee 0x348400c86ef091e 0x80c568448f914e)))) (q (q (q (w 0x8de1198237040a 0x31a2377c2b71801 0xc0424747778bda 0x25d40428db50856) (w 0x25c402488ef1242 0x22246ae8b98810b 0x1be42a781b9037a 0x14442d5430192d2)) (q (w 0x646dc83008857 0x214490804911de 0xc064b889eb12ea 0x24840dc86b71681) (w 0x1be4214448f810a 0x1f546db44298ad6 0x222443283690852 0x10a649b81b9037a))) (q (q (w 0x10a22d5c55b0d99 0x1244778921091e 0x25a42a7808512ea 0x1dd2024c3010d1a) (w 0xc0600c863b0472 0x367a024c04912e1 0x71402444298fba 0x1264b886ad010a)) (q (w 0x192a042c2a10515 0x364c453448f8c56 0x10fe267843e8eeb 0xa223eec4870c99) (w 0x8e41a4486593ba 0xc640ba8b428693 0x1162477c21515ea 0x130c33649098106)))))) (q (q (q (q (q (w 0x18a2261c6930d2e 0x124432646299832 0xbc418c44918bde 0x234414466d85d6) (w 0x18f42038b0492db 0x2bd6641860892e7 0x27ce11c89f313dd 0x642ad8b491ac5)) (q (w 0x202c3244b058df2 0x114132871c9017 0x1b3c0818105085a 0x205c5be8197069a) (w 0x1f344ec87350e2e 0x55c1b480190fae 0x267c31c896084cb 0x2d0634289a48e3b))) (q (q (w 0x26023b2c765058d 0x258a5a1c9a90ab6 0x16bc2d8850708ea 0x1c1439781709833) (w 0x6a44ee828c82e3 0x320e31d89ca93bb 0x333e1cf83a309dd 0x33e0ef80cf0ec9)) (q (w 0x1f223b2c24f14fd 0x2e92690c115171a 0x13965c485af09ca 0x139426f84e316a1) (w 0x138e35a8aa089bf 0x1396332850111d5 0x9be139826f1411 0x33aa475c0a3053d)))) (q (q (q (w 0x3046b24b518c7a 0x33ae1778d12974b 0x209a6c6c07313c9 0x21326cfc2010792) (w 0x306660c85af0a0e 0x36ce4498c930c69 0x15ac4d48c310c69 0x224231acc191b66)) (q (w 0x1c0c67e4c198ad6 0x2d2e0ac8b4a9b67 0x36d604086390e81 0x16cc2ad847512ad) (w 0x4344294dbb8b5e 0x1a026dec4db1b26 0x17b468986a909a2 0x36fe04681a88d03))) (q (q (w 0x18f44b04dc18212 0x371602589cb1b87 0x35b60ff80111ad9 0x21ee43d855d1691) (w 0x13863e284e10a8d 0x1b426e3c6330c95 0x137c4e589db09c2 0x13862ae8b4a89bf)) (q (w 0x1b443dc854309d5 0x31da2a1c9db1396 0x78c18c4b4b8bd2 0x213c2ad884298ef) (w 0x351e6a388b69b93 0x36862ae8da11979 0x372e11882010519 0x137a6e6c9d91979))))) (q (q (q (q (w 0x5a43684dcf82d2 0x353e1e48d4e9ba3 0x1a426e9c211030d 0x224a2e4c5cd0b92) (w 0x177a6eac87f0d0e 0x24026ebc3ad074e 0x79c63b4dd982d2 0x1e0c3d3847c98ef)) (q (w 0x16bc25e83e30ab2 0x172466784eb09da 0x26d44db87b70f96 0x141c56a8b910e76) (w 0x156c6e7447d82d2 0x1e0e4c089a9097b 0x18223d3cae31341 0x1cbc0b7440d881a))) (q (q (w 0x1e52068c0d10e0a 0x25c20b7c00d002e 0x11c421547059682 0x19241398d188857) (w 0x268c2ad897c8e5f 0x2d063398d1295c7 0x2f6a6edc6730d49 0x8e45ec4805900a)) (q (w 0x37763188bf297b3 0x25d26efc2730c91 0x1f1a301c8410c06 0x19e44d04dcd9b9a) (w 0x358c4244de19346 0x20fa6f1c92b1162 0x35da41fc8a51ac6 0x248c4ab88a9011a)))) (q (q (q (w 0x379e15b8a7a9bcb 0x37a64c086871215 0x37ae1be83790f81 0x26a44498cab1301) (w 0x1f526f6c92f1342 0x224c45a8def82ae 0x34626f8c92f1352 0x32f46f24df38bda)) (q (w 0x247c4f7895e9beb 0x24c441488b69bef 0x246434389a89bf3 0x37366e688129bf7) (w 0x3f609280fd06a5 0x23c64bf88f11259 0x37f648f808d113d 0x22026ffc4751095))) (q (q (w 0x380e6bb8e019bea 0x38164808687125d 0x227a703c68512c5 0x16c46498df51022) (w 0x28646f28df90df2 0x1d5c3ae8a2314b2 0x10c443475799ce 0x24cc4ad88a512ca)) (q (w 0xa0c31e81dd123e 0xa0e67387570516 0x25f23abc7ef1241 0x327c32547ef9bc6) (w 0x373c6c884de9bc7 0x15746b1883089bf 0x276c26f8a591a86 0x1a142ae88929beb))))))))) (q (q (q (q (q (q (q (q (w 0x2df26facdf509be 0xadc1cd4e098202 0x383606a804a9c17 0x1b3406484c10cd5) (w 0x205c0ca8811181a 0x1ce43988a23150e 0x19ae1b4807f197a 0x219c42e896d10a5)) (q (w 0x4242a14e0f90c6 0xccc33745438a12 0x4400588d29c23 0x4244394e13802a) (w 0xaf40ec4e158d0a 0x14544b14e178736 0x3547014e1990c6 0x20ec4b688429c07))) (q (q (w 0x26040b4892e9c37 0x384e4bd8e129c3b 0x25b470fc515125d 0x383e6a08e191c1e) (w 0x11d44268515105d 0x38862d785b11c32 0x22244908db112cd 0x1a143c1899c9c47)) (q (w 0x238a3c1c4db0dd2 0x11ac2ad8ae30dde 0x276c2d985af0c76 0x14fc4da8a590f96) (w 0x6a403f883a8ddf 0x21d428a89a89c4b 0x227c6fe8e009c4f 0x380670f885c9bfb)))) (q (q (q (w 0x1a145318dc110e5 0x30045f64e1f89b6 0x18f470f89c29c53 0x387e3eb89d90f96) (w 0x2592715c56b1125 0x20ba716c8870ad6 0x38be0b48d63169a 0x136c7178d8f1c49)) (q (w 0x16bc2ad8c309c4b 0x4245a84e2f8b66 0x259446482649c63 0x1f5c4ec896d110e) (w 0x38842ad8e269c67 0x21d428489749c6b 0x38ae71589a89c6f 0x20ba717ce351c5d))) (q (q (w 0x2d360d38b4d00fe 0x345e4208d17114d 0x66e0cd8e2d0b5d 0x359a2bfc57f0c95) (w 0x230448d892f1856 0x6a40d38829020a 0x381c4aa45cd8b9a 0x9e43828dc49857)) (q (w 0x260434289669acf 0x2224655896e9b8b 0x255c04188429c0f 0x37b43428e069c5b) (w 0x29266e28a49133a 0x19242f486971349 0x18741fc8b089c0f 0x199426886c90a6a))))) (q (q (q (q (w 0x38d62f68d130d52 0x2d262ad8b4915a9 0x258271cc3771add 0x17b460a4e3b8d6e) (w 0x11d435b87051096 0x16cc23584db1c76 0xc6c10c81369c7b 0x1aec5f64e3f8632)) (q (w 0xe6c15e8ce70e82 0x38e2720c8a501aa 0x66c0848e4106f6 0x38e609e84db114a) (w 0x390606a8e311065 0x73406a8e3110ed 0x38e423a8e319c82 0x38e62d9856b1c7a))) (q (q (w 0x7346738e290e81 0x30ac6b78109056e 0x136c06a88a50336 0x1c120cdc46b027a) (w 0x38a626d8c2b8d6e 0xccc0cd84751c62 0x15ac2d98e390656 0x38ec6e08cc48337)) (q (w 0x38c63eb89d901aa 0x19ec29a419b8336 0x344c2f6889b0766 0x1adc35d87051886) (w 0x38ee66680ae9c73 0x4f426d85a51c71 0x1edc4ef4e3d88d6 0x31d24efc8250e82)))) (q (q (q (w 0x212403f852b0792 0x171463ac0d504f2 0x7344ef863b0d76 0x223a720c10901aa) (w 0x39044ef863b0d76 0x390e06a8e418212 0x114403b86c70819 0x1aec458823913e2)) (q (w 0x227c221853f04f2 0x1d2441187e50ebe 0x1aec458407781aa 0x1e5c03b840d8c76) (w 0x20cc150847914c2 0x21dc02081cd0736 0x159c72188a1115a 0x66c71e846b0ad2))) (q (q (w 0x212a03bc6b70ad6 0x114671c86b70912 0x35408481a900fe 0x159e662813d09b6) (w 0x18ec363c4891091 0x1fc35d89db08ce 0x31b40d483c900e6 0x1f5c4ec8a190212)) (q (w 0x10344ed47978b66 0x28644ec85670f2e 0x169403b85b30fae 0x38a203bc19b01aa) (w 0x1adc720440d8666 0x15ac3cb846b01aa 0x3540cd8077081a 0x38c42d74077998a)))))) (q (q (q (q (q (w 0x136c228419b80ee 0x2bb43638466881b 0x1ecc64184ed0792 0x30aa228c5af0f96) (w 0x1fc228840d0666 0x169408481a900e6 0x276409e84db01aa 0x66c03b85af0fae)) (q (w 0x1adc4d34077998a 0x4245a889648337 0x273423589de881b 0x1de03b819a88a3) (w 0x19442b3cc5f0765 0x25fc363cd130bda 0x37023cbc333127a 0x16bc48f87d713b2))) (q (q (w 0x136c3cb855b1b9e 0x14d41d947978dd2 0x344c2f687f90ce2 0x3892456c33312fe) (w 0x16bc0e687d713b2 0x1694456855b09be 0x3543c186e909b6 0xdec1bb8e1289bf)) (q (w 0x137e26f8796915b 0x35403b8783027a 0xc6466b85768f2f 0x2f641a682bf06be) (w 0x2b8c5118a370472 0x5a435a87390e7a 0x260c4d38dcf15aa 0x1e0c19987971262)))) (q (q (q (w 0x42403b80d50dd2 0x247c5a489568f2f 0x14d41ea8b84927b 0xbbc33d8319193e) (w 0x17b40e6889b0766 0x25f24efc3331a26 0x354228863b1966 0x2d4449e855b0212)) (q (w 0x1dc08480d50f2e 0x17e435b889a93e3 0x1e5c714832f03ea 0x1e0a576c5090d86) (w 0x3543618aed09be 0x1e5a26fc509027a 0x1c123c1c5091c22 0x136c3c18aed8d5a))) (q (q (w 0x2f623c1c5090f2e 0x268c39c82bf1446 0x84435a8ad50632 0x24c40cd89a71306) (w 0x2bb20cdc32f0212 0x66c19784db0cde 0x66e06a84df0f06 0x38d226fc6b90e09)) (q (w 0x16bc3e68783902e 0x1afc4bf855b0f2f 0x169419986b9134e 0x66c28484db027a) (w 0x30ac26d84de9857 0x66e0cd86b30336 0x1dc2068b511279 0x66c084850901aa))))) (q (q (q (q (w 0x30ae199866f09bf 0x18ec57187971345 0x1e5e26d85a508a2 0x150c4e589f11305) (w 0x1ad403b87968a87 0x142409e80d50d5a 0x30ac199819b0212 0x38fc00b89de8f2f)) (q (w 0x226c17c82ef1c2e 0xccc55c8d130bda 0x32ce2d2827913bf 0x1e5c61584db027a) (w 0x11f2337c3330cde 0x25f44d0892b160a 0x150a3cbc63b1346 0x142403b819b01aa))) (q (q (w 0x150c35a87968a87 0x35403b84df0886 0x19bc0cd81090a12 0x389442145438d5a) (w 0x1fc1e484670912 0x1ecc0d484ed00e6 0x3543eb87cb13b2 0x16bc4f889a69857)) (q (w 0x66c084813d1856 0x137c28480770a86 0x27c65a8896089bf 0x150c0cd810901aa) (w 0x31d4058847c998b 0x17144be89a11256 0x16cc31d846b0d5e 0x142409e8c2b08a2)))) (q (q (q (w 0x66c35884430212 0x150c26f8cc501aa 0x137e35c847d8cde 0x267a2a1c10913e1) (w 0x1144337c63b0d7a 0x35426f85438a86 0x11f40cd81090a12 0x142449e840c88fb)) (q (w 0x1142206c10916a2 0xaec35a8a7f0f2e 0x35435b8b51081a 0x11f40cd81090a12) (w 0x11460fa8dd2881b 0x1ab423e832f081a 0x137e1978450881b 0x1ae4206c47d081a))) (q (q (w 0x42428480d50a86 0x22220cdc40d0336 0xadc021839b06f6 0x233449b896b1242) (w 0x33c2206c8cf12ea 0x11f60d481a5011a 0xe0c1cd82b903b1 0x36da15cc1f303ea)) (q (w 0x25b439c8a871a6a 0x24844aa81690ab6 0x9da1c1c96712ea 0x150e1bd806d0732) (w 0x380471380c51a81 0x27c61ff87d88f2f 0x37244c18d411b75 0x37b2615ce211c5e))))))) (q (q (q (q (q (q (w 0x26d451187cb172e 0x2e5e2d28ac10e72 0x37f46f281691711 0x16945608b971c1e) (w 0x2e22662c13d01aa 0x1f042ad81690a2a 0x2e2670988e318fe 0x30aa66bcdf91305)) (q (w 0x270606a8ce71382 0x35064b28e191279 0x4046dbc1cd1381 0x31f45fc4dc18636) (w 0x198a63ec6530cbe 0x177a6e9c6a50bb2 0xeca6fcc4f90d36 0x19446fc84f50bb6))) (q (q (w 0x31f418d8b631ba6 0xc5427a85e69ba7 0x383e2ed84fe9bf3 0x2fe43528df9063a) (w 0x31f46e9865d0caa 0x35040468e0298fb 0xc6c6e08101172e 0x2e5c0d44dc1827a)) (q (w 0x27046a081cd011a 0x4f406a81011ba7 0xadc6ef839a9bf3 0x379403f8e329bbf) (w 0x37961d18e031bfa 0x14f41e28ddf015d 0x13ec1eb8e118bb6 0x197c6fc831d09fe)))) (q (q (q (w 0x169463e8dc1059a 0x66c35b8383027a 0x13dc2f34dc18d6a 0x176c4ff4df98626) (w 0xadc29e83c709fa 0xc7c712c1fb184a 0x128c32d8b891bf2 0x4f42d283ab092e)) (q (w 0xcac0cd86b70706 0x374a6fccdc10666 0x198a6e9c13d01aa 0x177429e8e2989a2) (w 0xc7c27f84fb07ae 0xe0c09e85a51bf2 0xccc6e981010336 0x37e635b86b51b82))) (q (q (w 0x5546738bb51855 0xdec036819f039a 0x37942d74bb581aa 0x2ed45608b97198a) (w 0x140426984cf015e 0x13ec29e85d114d6 0xc3c0a985e11286 0x37e416a865d0cbe)) (q (w 0xcac1998dd30202 0x4f406a85a51b82 0x1ad40cd86b70706 0x31f46db82b8976b) (w 0x1694108831d0202 0x73415c4cc5865e 0xe0c6628bb48573 0xe0e35b819b027a))))) (q (q (q (q (w 0x34c28785130f55 0x1f2c5ec85470b5e 0x26d42118a23150e 0x2b543ec80c50e72) (w 0x10325dac1690ab6 0x40418d82bf059a 0x248435a896f176a 0x33164b3897512d6)) (q (w 0x36de49881691305 0x194464f80f905f5 0xe6c3228b9f075a 0x29ec5cf40f986ee) (w 0x31fa17dc2b70c8a 0xdec45688e3018a 0x11ac07c82fb0736 0x210c4f8883a85f7))) (q (q (w 0x6a4039807f08d2 0x27c62d28ac1172e 0xf645c28cdb05f6 0x1adc66282790632) (w 0xe0c35a80d50336 0xc5432e8adc85f7 0x66c6628c7d05f6 0x40435b838301aa)) (q (w 0x28bc21a864a85f7 0x122415e865d918e 0x16661bb8598972f 0x331435a8b9705f5) (w 0x3540cd86b70706 0x370632f8b8085f7 0x331417d8dd38636 0xe0c35b819b01aa)))) (q (q (q (w 0x24845da896e85f7 0x2ed64b3897512d6 0x1b45c88155033d 0x134c267846b06f6) (w 0x2e5c29e875b13e2 0x29ec5f8850115b2 0xf6456e865b03d2 0xcac09e85a504f2)) (q (w 0x4cc17d83130666 0x1ad40808bb50256 0x3540cd86b70706 0x2e240fd8c9e93e3) (w 0x2b661d584970946 0x67a5c4c4390b0d 0x2222036c37b00da 0x16bc4208265039a))) (q (q (w 0x24846ae855b160a 0x259c4ba88cd126e 0xc7a132c13d0b4a 0xf645cb8ad9170a) (w 0x9e435a8b811b82 0xccc13289f10706 0x66c35b82fb0656 0x150c02d806c85f7)) (q (w 0x1b606a87ee80b7 0x1ad41c1c2bb188d 0x5a441d454383e6 0x6a40d2807f1086) (w 0xbee2a182fa8fdf 0x150e095813303d1 0x1ce217dc6b905f5 0x259c56a855b0f06)))))) (q (q (q (q (q (w 0x1e0e2d289751242 0xa845e2893d12c9 0xecc17c85010aee 0xccc2f68d131136) (w 0x316a17cc20105f6 0x1ffc64a83b3075a 0x11ac517493d8bda 0x28a446983a9018a)) (q (w 0xbe24f8c8c303c6 0x4f435d8783127a 0xccc5b18ab90336 0x24e42f6856685f3) (w 0xebc27a83b28acf 0x2344ee47838bda 0x230c46587af0472 0x1e0c2b3493997da))) (q (q (w 0x1e0c65945678b8a 0x4f417c85c50ace 0xbe608082fb0336 0x7344208b050abd) (w 0x25ac49080431112 0x157e4ba88cd126e 0xbe406d8ceb05b1 0x259a17cc2fb0666)) (q (w 0x24846ae86bb1692 0x26922b3c5a512ea 0x26d43e585af0a2a 0x7340468ac10352) (w 0x3542d289c11a82 0x1e5c5bc48cd827a 0x28bc039846b0352 0x27c420d8797963e)))) (q (q (q (w 0x4ac18c86bb119a 0x40417c85670266 0x35409e819b05f6 0x2b7430b879692d7) (w 0x35435d88cd0d76 0xc4c3cbc101027a 0x66c09e856712d6 0x25ae17c810105f6)) (q (w 0x27063828b5112a9 0xe6c0ec837b1869 0x339c55882a11a12 0x11f606a847c93e3) (w 0x269a56ccdf11341 0x14542d78b499832 0x26d451187cb15b2 0x27c40e6847d0e72))) (q (q (w 0x2fb44e0812b1272 0x66c09e80d50b4a 0x166249cc2fb0202 0x19041cd857f06f6) (w 0x2e7c66d875b0c8a 0x9e44b8812b07b2 0xbec2e2819b027a 0x104423045998062)) (q (w 0xe6c2ed8273159a 0x122415e8c9b0c96 0xbec36089390b32 0x24e6018820105f2) (w 0x21044f8c07f0e81 0x1d5c3684b798e0a 0xc625dac705039a 0x192a49cc96b1272))))) (q (q (q (q (w 0xadc2358b6116e6 0x50450685b301ce 0x116a5b0c67d0202 0xf245b08e190b4e) (w 0x30942e88aa50bce 0x38842aa813d0bc2 0x26d439487a10f96 0x339c0d4873b0e7a)) (q (w 0x4f406a8bed1382 0x171417c81010336 0xcac19082fb12d6 0x25c22d3c9390626) (w 0x169c5b9c5c515ba 0xc4c17d896b0336 0x15545b045a79272 0x26d439487cb0b5e))) (q (q (w 0x4040e6847d0e76 0x6a45128ad888fb 0x145470c808d039a 0x54c2f385d108fa) (w 0x4f406a85e1154a 0x3544e085c50202 0x18ec5da41538202 0x54c56e847d92de)) (q (w 0x4040cd80d50b4e 0xbec4b585c505f2 0x24e4189832b0642 0x4f43cb856682a7) (w 0xc5417c81010336 0x154a2b3c15305f6 0x13dc0bc845d07fe 0x2a942f381e70792)))) (q (q (q (w 0x37dc710855501b6 0x26d451b87a10f96 0x339c09981a90e7a 0x3545f688cd1382) (w 0xc54080819b027a 0xaf45b982fb0b8a 0x66c09e85a51c2e 0x19b46a282a10622)) (q (w 0xbec06d82d9062a 0x54e17c81530ace 0x79e19986ab1135 0x79a17ccdff12c1) (w 0x20fc4ab45678bda 0x16aa2d3c0d5123e 0xe6c1af88ad0b9a 0xa2c15082a50546))) (q (q (w 0x335c2d3863d1c36 0x1d7c4ec88171c06 0x339c61587d70f9a 0x157a2d5c13d01aa) (w 0x279a2afc5a51aba 0xb2c2af8b8107b2 0x10322afc31b057e 0xafc2af82d90f3a)) (q (w 0x159c2d586bb0636 0x80409e819b05f6 0x157e35d8153063a 0x10346ef80e31c1d) (w 0x342417580af05b2 0x157c2e6c2bd0736 0xafc18e819b05f6 0xf1a2afc1530636)))))))) (q (q (q (q (q (q (w 0x86461281f100de 0x14c2a984a103fa 0x5542aa8a73033e 0x1bd40d38e210e0a) (w 0x1d7451b8a591432 0x351470b82a10516 0x7e417582cb05da 0x80418d80d50b4a)) (q (w 0x339c5f685c5063a 0x13ec6128e1080a7 0xb6420684ad09fe 0x159c2d285ab00a6) (w 0xc6c15f813d0336 0x17140a9831d0402 0x2212029c2fb0abe 0x25bc38282390c76))) (q (q (w 0x19145cf406f9242 0x8646b08419145e 0xb2c6a282a100de 0x1be2e2820105d6) (w 0x1bc16c8c070819 0xc6c15f831d0d82 0x10342e68052881b 0xc6c18e82bf0abe)) (q (w 0xbec0a9856701aa 0x68c1a840538336 0x276438b8e031bfa 0x73430d87d70462) (w 0x175c466841d0b66 0x19245c0846b092a 0x2bc15b862f0c96 0x140429e83c50782)))) (q (q (q (w 0xafc27f84fb07e6 0x315418f800f01c6 0x1aec13280d50b4a 0x54c2b380530656) (w 0x10360cd813d05f6 0x192c13b843d0929 0x18bc1bd8231185e 0x18f4506828d056e)) (q (w 0x1d7c4ec8e030b4e 0x16946158ce70fae 0x132464f441d81aa 0xf6466d8b8509fa) (w 0x107421eca731702 0x9da20ec20104f2 0x1ac125862f072a 0x1ae15e8d090022))) (q (q (w 0x176c1e384a509fd 0x18bc3258649091a 0x124403581e3002a 0x3424539832b0432) (w 0x994206841d057a 0xbec0a985670d76 0x14c195813d0336 0x171456e841e80d7)) (q (w 0xfcc29e84cf0782 0x37c07184ff09f6 0x92e62a831f001e 0x128424a84f109fd) (w 0x283415b8e250782 0x4f42d28279087a 0x9962e28c2514e6 0x24b44d38c511121))))) (q (q (q (q (w 0x3054324846b0c3a 0x73425084ff0bb6 0x4f42d28a0d1c4a 0x99415e8a730b8a) (w 0x4f4195824b0d82 0x14c03589710b4a 0x66c17d81530ace 0x24c411c89a280a7)) (q (w 0xbec26f805280d7 0xfcc3c1853480a7 0xebc18d83b309a2 0xccc34085ed1a26) (w 0x9961b78a0c82a7 0x267c4bf82f90805 0x30ac3e58a8112c2 0x2346d0427799ce))) (q (q (w 0x267c4bf88910807 0x35413b81cd12c2 0x1af42e281530d7e 0x169409e805305f6) (w 0x9de189859882a7 0xbec35e819b16e6 0x2e5c4b8440d80a6 0x10f456e441d8d7e)) (q (w 0x54c20e840d12e2 0x1af42e2819b04f2 0x10f20a9c05305f6 0x25bc56e8b9704ee) (w 0x1afc0a9863b17da 0x66c13c86bd0b8a 0xe6a029c05305f6 0x84450e4153810a)))) (q (q (q (w 0xcbc15d839b03ea 0xcbc0fa8d5e84ef 0xbec13b8052881b 0xbee1ec84fc80a7) (w 0x23c220ec37d1c15 0x385c1cd81cd0542 0x2b3a20fc6b10b4a 0x129600881ff0016)) (q (w 0x107420f8379143a 0x107e08f85d104ee 0x23420381690da5 0x2fb44b0899f12fe) (w 0x13c64e18ac889bf 0x2de226fc4df1259 0x2b7423e896f0c76 0xc4c2f383c909be))) (q (q (w 0x19e406a8101083e 0x1ac435686af0b8a 0x1b7c0098582883f 0xbbc6b08e170c86) (w 0x8641bc82cb1a8a 0x107418d831d015e 0x11f608f85ef0ba2 0x25b4426848912c5)) (q (w 0x16cc3eb89d91ac6 0x18cc15b864b08d6 0x19e449787c11302 0x28342648e248abf) (w 0x179c27e84ff14e6 0x137c27883c90e0a 0x10f226fc5c517da 0x13c22b3cadd172e)))))) (q (q (q (q (q (w 0x159c382896f0c76 0xc84195855f09be 0x47c2f4841f08fa 0x169413c82770d62) (w 0x1abc2e2867901aa 0x190c08f441f8d5a 0xde46a282ef0dbe 0x66c20f805288fb)) (q (w 0x66e02986b3027a 0x145433c86ad1349 0x14f2029c0530336 0x66e27d84ff07e6) (w 0x2c7c20fc3a913ad 0x12fc3bc44df87b2 0x157e6a18922897f 0x159e57e8c3f0cfd))) (q (q (w 0x14c45183330d8d 0x166602988b309b6 0x229c2d3c33318f9 0x14c45980530b32) (w 0x20cc19782b88b33 0x16cc6a3847500ee 0x3542d28e1f0b5e 0x2f7a03bc053027a)) (q (w 0x22c25c845d0792 0x1f6c3c88709093a 0x125c2df83cf184a 0x1514305816d02d6) (w 0x2a043de87e31a6a 0x351c20385af0f96 0x22842d286b71152 0x8e4453863d112e)))) (q (q (q (w 0x1dc44f86b51162 0x22cc02988a50b32 0x285c45a407780a6 0x14c03b85010a2a) (w 0x14d43fc89de80ef 0x344c49e83b309a2 0x169413c83330bda 0x1dc02988af027a)) (q (w 0x1d6c16680f88117 0x374c1cd81330302 0x1061ec88af0082 0x236207cc1f30705) (w 0x5ae325813d886a 0x1e042f2864100b5 0xc4c09589ad09a6 0x128c5c08bf11286))) (q (q (w 0x60468a865d193e 0x21dc07c80410656 0x1f5c1ec87171956 0x18ec22085af14c6) (w 0x1adc45888a91a8e 0x22bc06a82790d6a 0x145445b889f1146 0x1dc029808b116a)) (q (w 0x16e5c28adc8083 0x10602980411165 0x351c5cb8a631905 0x35435a86b71162) (w 0x145403b80411166 0x1ab4029808b116a 0x14c55180531166 0x31fc25e88ce8083))))) (q (q (q (w 0x377c3398e1311c6 0x17b468986b701f2 0x3822029c6b50b4e 0xafc3eb831b13b2) (w 0x223c2b580430b5e 0x251446b898f0392 0x14a03bc92b1346 0x13d45a2405381aa)) (q (w 0x1954352408b8066 0x5b610885f516c6 0x1b44be86730ddd 0x1adc2f68d131936) (w 0x14c374863b17da 0x14e06a86b502da 0x1adc4178b0510cd 0xd320b6c39b057a))) (q (q (w 0x156c0b485af139e 0xe0e35b88668573 0x8e40b6835f0572 0x35442e887510de) (w 0xa0a0b6c6b50082 0xc7415f8dc10402 0x1fbc524810106a6 0x272c3eb89d90e2e)) (w 0x169435b8ac10b5e 0x72435a805301aa 0xa0e1cd82a103a2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,516155),(32,55314185995010661887107097),(33,2535548817783202240660741470543901),(36,117660227911766),(37,95663820357678),(38,126033247002113479417102347),(41,23021427561524306954759843976230019566894821269535),(45,559613885194574059221913157776),(48,557139818393957665187208216715),(50,16616688715103144019930474951534026758),(53,9298212957725321977899),(54,5801348568476083368658189708673071),(55,12455253473810327593247209192076913360044444967195762617729071),(56,1135037413930541228),(59,2810212430218579832733968687251128072335458335),(66,91280430023736642897231886),(69,119310837670039),(73,968388282986913931),(86,927837191354318991),(87,1026919683100868776),(89,1139534415481471183),(98,37782510941179011878084630),(102,119309226336310),(103,19949416080169151672434694),(104,1683603422718953213516427619811334),(106,1294399),(112,139100570378413),(116,100949253964441708053258310),(118,3122240455364105195389349438561857214248787978),(124,16913350825),(126,534855084556336815274632355976),(137,7637780809464249835658),(140,136901748514989),(143,2072808),(158,71637488870292356540752070),(169,747772610030788822782422859790),(176,117570471193471488694116358),(181,70730204164734479656075440),(182,23021360581703999377573195051452896315966111473695),(183,16241942666),(184,1825580289944514897476308764278790),(186,96768768655499),(192,98967926063134),(195,8929061902373466046630),(196,8634085116382599127127),(197,8412728724089973891266),(205,74961665925842512922214550),(237,1324083581899038726),(241,873790146729820294),(242,873792345753075846),(243,9298280542513306984598),(244,124804368777350),(246,14905419600110310195234),(247,873793445264703622),(248,873797843311214726),(255,107214464712872),(259,1468216364308684806),(260,1324087979945549830),(263,68915671629080378624761991),(269,819750800968704134),(278,128104850071694),(279,9298212957179056849065),(282,2170465435547780508135207559380998),(283,2028404386284037923464322595741730),(287,10994736874783114616842),(289,1049438779339628574),(292,118209916428351),(293,343045836833097851293010259015054686093462),(296,9150431837357253959832),(297,12550783022),(298,1053944579064430763),(299,56826413405907541311021203),(300,1053944578930204810),(301,299612925157396176192720281617),(306,1089975026223251624),(311,16711655597),(315,16241844393),(319,3200331180169027579156622137924456163884351510),(321,1544937356555244589262489019078973270678131595508252532767),(322,1089956878240948315),(331,9187496480434535473299),(354,1378131176279400466),(355,1378133375302656018),(363,56826413423925238221193362),(364,1089973376486105234),(369,4192714342501109069515531197592107008643366978),(370,517250467903357361828870051258463081267266),(372,12148170927),(380,1089984369185792081),(381,118761685901462),(384,316948317316762585062955171887),(386,95792390601553408898453790999291722044790856873164831),(395,12617965737),(420,94904624722236330264117295),(423,1094475325906272403),(425,968375087236792473),(427,5030636812392518036413970671386770),(429,71637267540893617756922050),(433,75264303285685782591324344),(449,133600864059416),(450,1017928428643729551),(451,58639654547857848767987850),(452,1121523863249158325),(456,14351850648012016959518),(457,38884340952089902338810253204984905775),(462,80273610948675),(471,16711958726),(473,136904768684215),(487,2900067),(488,1468220762355195910),(493,15033917536),(496,963883583378350214),(498,16711876777),(506,1135035762850996366),(508,136903225057464),(513,264948488215860273459614703645),(518,1135044011536867497),(519,12175328513094859710474),(526,16980050093),(527,68916778559838786984394894),(528,1053962173263995018),(532,123323789606410322788605997),(533,871548477747684348347361648713),(535,128452353245149422426865676),(539,104575551798932480008347677),(542,64987400540050988882641040),(543,8412710712440176263344),(544,37783285790007848596078654),(552,1089973376754573481),(555,8265136760400859725980),(561,8560316194625559216304),(574,1139531664286195891),(583,139103993200816),(584,13490323601),(591,1801489334609272850),(594,1026919682631073959),(600,981902380739747986),(601,1089988771796639890),(602,1089990970819895442),(603,1089990970954113170),(607,11622025280521943875672),(609,7627107077052457967527538069012532),(622,102816686661805),(623,8412692696942423695502),(624,2596388618048149642754633488375830),(625,1094487969752801310),(626,74054712901327312940138525),(628,136905506955477),(632,2596448046424291307045594706985016),(657,9187568539678377894089),(658,8412692696941886718105),(661,292180448849430021604355809294),(664,9187505488733100589209),(665,113811266068615),(667,1117015867454570648),(669,11745444009),(672,63776556051848623718883416),(673,1022435325195247754),(678,8154447287659701821638),(679,1835103),(680,1008906383766847551),(687,8265123232005697019962),(691,9150688575523980214422),(698,8412710713539151020189),(699,136901815623856),(701,8412728729037172129949),(702,9335079445721964413122),(703,8707795544681401778328),(704,37782916796574629567627293),(705,9335079443521531822237),(706,1135044011536842921),(708,968382784086392978),(709,1135030266232520860),(710,1094495120471548054),(713,1017922379652120710),(719,6937411064062484277705970576605191),(723,136905506873527),(726,32342123247851515010080785),(736,10551974489564368805902),(738,16242262243),(740,13872528070710259392600),(757,197919140020264),(768,517286689427102108695301729244003095109658),(769,2810185202643809740895327940639520220598886462),(778,130305752514731),(780,16242204843),(785,12550537232),(787,1639370194860736556),(788,307042076661049923723839471650),(794,58491143595836943550005854831098183767),(795,824246153117778006),(799,1751961285056643118),(812,1013424825727049743),(814,8634058129426297249968),(816,15771877406),(821,11693407058572955599430609969902205123538729517073),(822,103916131229862),(823,133053457227823),(828,2072825),(830,1135043461982863540),(832,9298280512273515995315),(833,1135043461982617780),(837,1837534626651488310),(839,940873120095347696466341339196),(846,292182261094393750386645344270),(848,1121526064151470256),(851,1008923974476701785),(869,7158129430351393734795),(872,316948317427443050602844864534),(873,272370687658154458373878398990),(876,9335174027911947329752),(877,32644945066126123295170586),(878,136355885326525),(882,1876176),(885,117570471175457090184601610),(889,12987052816778924646425),(890,15643415500136571977790),(894,1819525176280154208),(895,14351864145614343323654),(896,936862532081139847),(897,1026919682966675598),(898,136355683942519),(899,14315123789751604543522),(901,15089733908562725388294),(902,15089887040847405711394),(903,15385435771892159299610),(904,3449143),(905,133056611344431),(906,963865988372881454),(907,3547451),(908,1121529913650372809),(909,14499591230488700059682),(910,133056612122735),(911,3350797),(912,3481873),(913,3547409),(916,3449113),(917,3514649),(918,3547417),(919,1135035764528619696),(920,3416349),(921,8744810635517526139049),(922,3547421),(923,2596388618048186500213983888490518),(927,1843263),(928,316948317427443050602844831758),(929,269902968788123804504984715298),(930,14757679017633627095070),(931,14499591248083033849922),(932,15938563405315924803646),(933,1026942225639629000),(934,1751925546499235846),(936,3285287),(938,3350827),(939,7896044218846057586715),(940,1089956877838016539),(941,62871780463815627174445190),(943,3547439),(944,3186995),(946,76171513956540244450173097),(947,133055269232695),(948,2892087),(950,119861130018911),(952,3547447),(953,3383611),(954,7896026205551489368087),(955,16711876761),(957,114852675792886372512522269),(958,3187043),(959,3187015),(960,711649014735487006),(962,2028448957264014187361744988487686),(963,3285357),(964,3318087),(965,3318097),(966,14942313105852063088706),(967,15052993570294320398402),(970,133050705985670),(972,2711851),(973,38884097446799227845398842472791531578),(976,3481935),(977,125908443971679),(979,9150639005139001606187),(980,1116972981198831736),(981,30226318708694410943070226),(982,96218408689806),(983,1053922586415644778),(984,9187573048776234508482),(985,3383639),(987,3449175),(988,3514711),(990,3383643),(991,2842911),(992,1116991675178483832),(994,3514715),(996,1288077325875011610),(1001,8597119600882410184846),(1002,94905289007684416478355482),(1004,3394610777814538117142),(1006,127558450012336),(1009,3383659),(1010,3416427),(1012,3481963),(1016,38689684907728950354436127),(1017,269902968788159846498022473772),(1019,309520677191744295698539462687),(1020,138554774249673),(1021,272374313882111892612714848273),(1023,136904366022863),(1024,16711983320),(1025,1135035764528775371),(1026,12359732910583863271455),(1028,2596448046424069914591513069420600),(1029,623997043992418846796533858476),(1032,94905288935628472513347613),(1033,104576695564619044209549341),(1035,3416445),(1036,871577493332553772490241474590),(1038,232750863449850680044907839502),(1039,2596448046424512694996076985827384),(1040,1094492920239800467),(1041,15348267594957219151934),(1042,15495841547546895564862),(1043,16711729318),(1044,1288079525166702606),(1045,1135026963334570077),(1046,119861331779735),(1050,121509995192496),(1054,25995004548547369836634130),(1055,47524079416921671912502485365801050159),(1059,102816552435775),(1067,1089994265327247447),(1074,86744486120295427717021710),(1085,2596388618048149642768378994352157),(1086,1017931177355690118),(1090,2596440616365613470547852388548646),(1100,75264303285685782591512770),(1110,981888633891168346),(1116,27808651491856696255627278),(1117,29319845722928921511976982),(1119,819735405792378934),(1121,837749804301860922),(1122,767558490878627124790486679583),(1123,8634058129426297249996),(1125,927821796849270862),(1129,981864992377716826),(1130,828762947421692051),(1132,8634058125577939419334),(1134,3652752582862803386374),(1135,1135035764528775372),(1137,1135006073687965820),(1138,139100503318704),(1140,124258706972807),(1141,932341341542989959),(1142,4178656753193337445729113929236614),(1143,873799495061995695),(1145,7195054434899507363926),(1146,1089996466230231208),(1147,116009685147786),(1148,8965941869824183492743),(1156,826977195171021643198180483089),(1160,1089954680828338265),(1185,118211594346631),(1206,10551947481162623344671),(1209,109411771653779054783848495),(1230,1117010367815278650),(1237,1094495120471548102),(1238,1026942225639678146),(1239,113813010628689),(1240,8634058125027780444298),(1241,118761685925959),(1242,3383583),(1243,3449209),(1244,8264979067335235330075),(1245,127558516859049),(1246,8412566580757278351528),(1247,2892063),(1249,15237587130514961842238),(1250,8412728726839155589314),(1251,1121530463540412625),(1252,316950432973840415854866948125),(1253,316948317427456578998007169086),(1254,316948317427456578997738668094),(1256,2596448046424069869537922126233625),(1257,972895730972352647),(1258,1026940026280878283),(1260,3547423),(1261,15790989452726248390718),(1262,2231297807869153785267636733657102),(1264,101167352135703),(1265,11585118260682304167978),(1266,1288077325875011598),(1267,73148055835491134084399250),(1268,136351656632407),(1269,136353804632183),(1270,963870386017198219),(1271,91277847263391892245962766),(1272,2596440616365613470547301558829073),(1273,264937908971150433195214979086),(1274,30225137972940911122120722),(1275,64986662710816038026526806),(1276,113813212414091),(1277,1135043461982617785),(1278,118761685901459),(1279,15570935984),(1280,118211527385238),(1281,11179150281119902154766),(1282,118211795427475),(1283,1139530567056482505),(1284,16712040624),(1285,127558516924591),(1286,133052987965608),(1287,1053955574717079606),(1288,963850593868234838),(1289,936862533759066254),(1290,819750799357239312),(1291,16711876791),(1292,3514721),(1293,3514703),(1294,8929075413172348158118),(1295,2892123),(1296,1906774311216278323433512003518490),(1297,3416379),(1298,2580767),(1299,114852675792881974466011165),(1300,1134987379708313724),(1301,1008886590141939808),(1302,68917073748282960456048834),(1303,118211460325578),(1304,708130114515660468784554287129),(1305,68915560944106289157628051),(1306,12282355882),(1307,3481903),(1308,67705712620638843091812430),(1309,100617059385486),(1310,1135024764445753439),(1311,117661569892447),(1312,128107534688406),(1313,86744781268205005653196822),(1314,2810143),(1315,292182262275129497288859443226),(1316,52177310615867057922161622702686658607),(1317,2547999),(1318,1117005969500332110),(1319,963870386419589150),(1320,792729753295634571),(1321,100617260753046),(1322,9150593984536427307062),(1323,2892119),(1324,3514655),(1325,13356465086961449254954),(1326,1117015867252465760),(1327,932341891634380959),(1328,14315123807345938333762),(1329,1117010365936230430),(1330,1116992773750186014),(1331,15167774855),(1332,716150965162065966),(1333,7932924192900087103622),(1334,8264857502583775559738),(1335,788217356300238987),(1336,842269348257251467),(1337,14430003350),(1338,932341340804694166),(1339,1117015865104982112),(1340,12617973935),(1341,124806650757288),(1342,12282355854),(1343,1135044010999939241),(1344,3383631),(1345,2892111),(1346,2028466291749516073564784185065478),(1347,3416411),(1348,1134993976173994014),(1349,118211460325518),(1350,138550344384558),(1351,1139547611231748312),(1352,129206576349355),(1353,2744607),(1354,136354475286653),(1355,139102181236912),(1356,13288988841),(1357,8412557571359201657000),(1358,927837191353647150),(1359,117660831694943),(1360,1053955573106466846),(1361,12550651934),(1362,1597606),(1363,1013423727357304998),(1364,16980377696),(1365,8265123215508995563547),(1366,842269899086766219),(1367,932347939015483531),(1368,272375220170643725414817775630),(1369,118761148981384),(1370,134702658117778),(1371,100617059377294),(1372,16711983288),(1373,14564270256),(1374,118211392790675),(1375,1053965469784858720),(1376,1135030266030686301),(1377,13872496542762679066649),(1378,1116994424628682904),(1379,15570698349),(1381,113812742193233),(1382,1135037413930401964),(1384,16616688732438838669006218255830958086),(1385,85837127803408787347546131),(1386,1288079525166702614),(1387,11745411214),(1388,6369300612288459074867893543829551),(1389,936862535235526815),(1390,124259244040358),(1391,76169189653278356986470556),(1392,1135009373028163740),(1393,9298212975316300472413),(1394,73148055835488931839885447),(1395,65289927304997658451706002),(1396,87421510336535),(1397,9150593954294085918775),(1398,139104865665143),(1399,113813010899079),(1400,8707872122370828664976),(1401,106692426492474327390945336),(1402,896331460222682781599624675343),(1403,873796744135131270),(1404,1302623),(1405,113813011112134),(1406,1117027414004408500),(1407,8265123242997524987979),(1408,103915594293390),(1409,6863008549519725232191),(1410,2535541389237194631481143540834321),(1411,68915929865476964466614406),(1412,15839396041),(1413,8634058129426230091926),(1414,70730204160228680669446282),(1415,8412526040113757872262),(1416,7158165463547197513866),(1417,123709823844559),(1418,109411845440759198718222378),(1419,113647623803040771749904440),(1420,93697912764113224678694934),(1421,1094475876803010707),(1422,4036471886348476569751980345999374),(1423,118211393175694),(1424,8412728729038447247554),(1425,124256626532487),(1426,8412710711340798935190),(1427,936862535503962271),(1428,118211393175753),(1429,96768768532615),(1430,9187505493132019597506),(1431,136904298848432),(1432,564559297457987292910505312390),(1433,15680227917992938782762),(1434,123708951314630),(1435,316948317427443049505212481562),(1436,932356186829086879),(1437,1026944424327389378),(1438,9298280542513307254996),(1439,1094477526070509718),(1440,136905506619573),(1441,9298276025712023183453),(1443,1058466322915647686),(1444,1135040157474103389),(1445,11812020305),(1446,5801145523941118382712246482755610),(1447,828762948898119827),(1448,316948316837079686250802438166),(1449,2596440616365613605679483058634778),(1450,316948317316753594907674402878),(1451,309520677191744295698673778750),(1452,84629271881429188815798289),(1453,14027399334),(1454,26296350451642499535708185),(1455,2596440616365613470554450263621658),(1457,136901480038566),(1458,16711811248),(1459,316948316947800696835816341526),(1460,12765709902292852490266),(1461,2028466291749516060052333485178886),(1462,104576031414278396255133725),(1463,9298212983021070164176),(1464,68915929865478613935382674),(1466,8560266647881624453293),(1467,129206845071506),(1469,274852008530183857402108174353),(1470,10551960980964509982742),(1471,292183168932524154519998906393),(1472,118211594543254),(1473,136905506881749),(1474,62871780463815627778539664),(1475,114363102093451),(1476,9298167940976811344081),(1477,316945899096161463729109155910),(1478,86744781268205005653295126),(1479,36573216146140614382264334),(1480,316941969755170284161674199062),(1481,15168102569),(1482,106390195037559124554014793),(1483,1053962174002225297),(1484,2596457949944605558562596508385309),(1485,70730204160225930347012234),(1486,930969599633477182631983898649),(1487,127558517186767),(1488,11622025292067889725502),(1489,2596440616365613470553899903827994),(1490,114910710546577),(1491,2596440616365613470552250971996182),(1492,2596448044005849295427189585887257),(1493,118761685926023),(1494,113813011087441),(1495,123708951314567),(1496,15033401440),(1497,86441664369585258934517785),(1499,2596388618048186500213983888490510),(1500,1121520017039089872),(1501,1135041812513841332),(1502,29319808793404828972982298),(1503,842269899086880907),(1504,16711811247),(1505,130307229155533),(1506,28412671562706054902177814),(1507,307044494512725194975226642484),(1508,8265100726655300206736),(1509,950360688727310483),(1510,1121515068766748853),(1511,8560307181378587918530),(1512,100067437764751),(1513,16712106200),(1514,1089984362675576847),(1515,15200693630821596889168),(1516,777458686794480180998057615391),(1517,12765561280205473407007),(1518,123708950274119),(1520,15839133801),(1521,70729023428980979902275750),(1522,21269879237803836422893505246585413649),(1523,16711958694),(1524,1053944579802652841),(1525,139100771778736),(1526,128656685785135),(1527,8412683685340961161351),(1528,118761685926095),(1529,16712040656),(1530,10551893428619366842385),(1531,55499650356856903830861492215396040783),(1532,136905573990583),(1533,123615100291544634567647238),(1534,9298280538114992349392),(1535,1135035764260479177),(1536,129206576349357),(1537,118761685827607),(1538,60149798141751235873543760498569576482),(1539,986406529786888339),(1540,118761685434451),(1541,129208186962093),(1542,12765709898993713274909),(1543,118211594018951),(1544,4584314833370925262485765973532694),(1545,9039931538342447481026),(1546,15570960529),(1547,316948317427456578998007103550),(1548,1089956880120029277),(1549,101167351849095),(1550,133056612335814),(1551,118761684885575),(1552,856719797112265680849350508615),(1553,8929206035155875692742),(1554,15168364745),(1555,8634058125577939419337),(1556,136904366022857),(1557,58491143595840572172175143684769849438),(1558,262473514573395310948597170186),(1559,15839338672),(1560,9298086833846011830353),(1561,13355929156955920621615),(1563,1094492920843780243),(1564,113647624059749799002292312),(1565,118761685434503),(1566,828762948898177171),(1568,15571107911),(1569,138554170278089),(1570,2596440616365613583145538580324366),(1571,1135035760770384041),(1572,8633913992245572583562),(1573,1089990971021205705),(1574,1089990971088363721),(1575,118761684885527),(1576,37782916796577929243353117),(1577,1044959370579132584),(1578,8929061901822569136274),(1579,1089973376687267975),(1580,1026938926433222798),(1581,9187505488733838868674),(1582,118761685704839),(1583,8560307183028392280258),(1584,9298280542513038860504),(1585,1135044011537137865),(1586,71032952218554089573294274),(1587,936862535503929483),(1588,136904768684185),(1589,1139547610493149365),(1590,316948316947796189387226865689),(1591,76171514204266814009647305),(1592,842273746773524627),(1593,136903694672041),(1594,21376981713321215396732900289880409060856943599641),(1595,7158165463545855164550),(1596,968389382498607251),(1597,133606435135689),(1599,837768498281513018),(1600,138554170351817),(1601,2596440615459029930440702848122927),(1602,819750800968704143),(1603,936862533759131790),(1604,12617969311018801094687),(1605,13288915049),(1606,21270041529267106657726320818088435741),(1607,1058460275534053515),(1608,1094493471136735379),(1609,7600761199081552486428),(1610,136903627759821),(1611,27808651491856697866313753),(1612,127557308981417),(1613,15570952337),(1614,1058460275534569670),(1615,1026937277300465858),(1616,75264044999739704438554818),(1617,70126110248358183530201282),(1618,15839396015),(1619,10551947485560669921311),(1620,1117015863091470423),(1621,94905289007702009469853725),(1622,8338896709048270700678),(1623,96218878656654),(1624,12214681654),(1626,1121524964774166722),(1627,1049448126396883086),(1628,932356186829086859),(1629,8633913992245169733770),(1630,10551947471814895312910),(1631,515045625707151570402731442310),(1632,7933032293586741485707),(1633,7969961822627082592394),(1635,15772418144),(1636,68916594069876203125751947),(1637,9150566931049000927325),(1638,15369437304),(1639,12618104422856248549398),(1640,7158124910807975280774),(1641,113812541137055),(1642,96218677239953),(1644,13960085609),(1645,15369691343),(1646,1022436975872401546),(1647,14027448415),(1648,14631485535),(1649,136905037054153),(1650,29922832695026112912244742),(1651,927828394320977935),(1652,12550865069),(1653,136901547172019),(1654,127557778923686),(1655,932341891097280593),(1656,7600896314770914394139),(1657,106390195055573523063570461),(1658,102266795712559),(1659,1089990967061094493),(1660,1012654900665982928595003260938),(1661,75263934283211826116313222),(1662,8412526042313250930856),(1663,6862999537922155364410),(1664,8744810635517526139046),(1665,981886985562701887),(1666,1121530463204958380),(1667,8412728728488490205378),(1668,1876144),(1669,12550848566),(1670,7932924197298468274200),(1671,12416393279),(1672,102266796490815),(1673,16712106168),(1675,5801299032739074844463299578683418),(1676,1135035764528513196),(1677,52896666536813259746492494),(1678,7158151948349799022735),(1679,7158124925652993040530),(1680,292180145695574860019785785370),(1681,968375087236792467),(1682,133606434980006),(1683,8597119600882410184863),(1684,6862977020473640075402),(1685,264948488215860274008162443278),(1686,136901882740917),(1687,16979836958),(1688,102265252479034),(1689,851281496925184150),(1690,104576031423286146071388186),(1691,8412557571909225906326),(1692,9150593986187641815192),(1693,7969961828123432771734),(1694,38884462646547525208063485972811603982),(1695,9150287705671201398812),(1696,2810231491348485608866204468810543277118054422),(1698,103366375415984),(1699,9298140884736309698590),(1700,136904365695145),(1701,16711876792),(1702,1049440430218125464),(1703,100953017573121151975677966),(1704,138555109933185),(1705,9150422813659485626426),(1706,1008905284121591904),(1707,5829855740962542395422),(1708,8080547694432385982598),(1709,1103483076057931942),(1710,1117015867252736089),(1711,76171514204242622539006121),(1713,708130115585585138058687406097),(1714,96218677125262),(1715,337600321473389174627671317541239417978927),(1716,133601266843678),(1717,1053941280395296874),(1718,1026919682631098536),(1719,927840490828922958),(1720,981870484633411611),(1721,102266259095598),(1722,32342160285471893740576790),(1723,708167594684214037983493611534),(1724,1121520564244431016),(1725,963853886832238615),(1726,810744701695393960),(1727,599230684468377671126143959102),(1728,123315045737123898500644930),(1729,711654509138894875),(1730,932341891634380939),(1731,8560307163784455504039),(1732,70729023428980979902242951),(1733,113260301639771),(1734,1288108114348269599),(1735,7896044219949998620695),(1736,6862891406993494630427),(1737,963870386016215063),(1738,55500015417953798553689371923616022542),(1739,1135044010999939243),(1740,1058463573800632415),(1741,136905506857049),(1742,71333449472324493882228888),(1743,16710688807),(1745,2170445636063934506369618433753105),(1746,932341891634151505),(1747,68917073743777711762563266),(1748,104575662488404121520398365),(1749,96768768688143),(1750,75264044999734755562373296),(1751,15975236186289975017489),(1752,2596440616365724295151124436443165),(1753,8412526041763293757582),(1754,2596440615458919182405769680306193),(1755,9298140900131283918875),(1756,1094492364644991023),(1757,7139947984606919054668846657634321),(1758,6715326495140123959319),(1759,86441664446150301964296214),(1760,1094492920844017814),(1761,133054732296239),(1762,1117012568717582426),(1763,139102180999341),(1764,9298140877039728304144),(1765,91280208919539326428504078),(1766,309517351944682999927846182926),(1767,21269879237803836422943049239727923231),(1768,2596440616365613601159938968903702),(1770,1116992773615968284),(1771,1900739),(1772,6863008500583537827867),(1773,1121529913448792245),(1774,139104932724941),(1775,15570763949),(1776,128651182932074),(1777,8707890140068074504368),(1779,124806650798248),(1780,1117012566570098778),(1781,1139547057851531384),(1782,6369300612288459218998474782474287),(1783,94905289007684416478371869),(1785,1135044010999939244),(1786,185596094998833025171692899604545414167310741960777759),(1789,1135043457754038391),(1790,47524322924691855586526016936161525807),(1792,9150422813660022513722),(1793,47524322924691855586526016935154671630),(1794,1116994974384054330),(1795,7626800102381233370612283508195384),(1798,95668115587118),(1799,1049456924771541142),(1801,981883686357368922),(1802,9150269673130078494743),(1804,9150512885652569923662),(1806,9150566947541339070491),(1808,7140022261010161706786314215211100),(1809,296761784576860048901110726738142323982416),(1810,41210652248564942522481761119953420438),(1811,9298275989428407902297),(1812,8966135552649935339698),(1813,9298275991627162722397),(1814,8043708236831480209423),(1815,58491143595836943402431902241421770843),(1819,9298122867041077305433),(1821,6789212565475876470904),(1823,64684320575458384909893778)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404612 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xafc6e083491bf9 0x1c5c524812506a6 0x16bc4e587d713b2 0x3542d281c91582) (w 0xa0c03b835f00a6 0x14e35b86b502da 0x25f458281d11091 0x1adc437892b1346)) (q (w 0x10435a80530c76 0x1de15f804280a7 0x5b606a87571a2d 0x380a141c41f08d1) (w 0x56449142b999ce 0x69c6bb83499102 0x1f5c4ec884b00fe 0x16940e48ac10b5e))) (q (q (w 0x14c35d887101aa 0x10443881d10082 0x52c0f3441f80a6 0x22421d9c5ed0766) (w 0x236c4c9892d00ee 0x1de38283531292 0x269c03b8c191395 0x21c41d987130392)) (q (w 0x107c029804101aa 0x1de03b89a680a7 0xa8439c870f0735 0x5a411c85ad1ac6) (w 0x34fc2018e18883f 0x107c41781cd172e 0x217443788671aba 0x13ea201c0d50b4a)))) (q (q (q (w 0x127609283530cbe 0x16942838df51301 0x259c20f8920897b 0x26822ccc96f1082) (w 0x166428384bd0c76 0x100c0e881c9093a 0x10406a86b50d6e 0x100e0298501142e)) (q (w 0x49415c843d0639 0x12f44ed897114b2 0x285c0e480d504f2 0x19aa15cc1d10a02) (w 0x2134449898102ae 0x10a24ec9a9125e 0x247c499895b1192 0x10f415f8965110e))) (q (q (w 0x25c40928353063a 0xae431e849d0a0e 0x7440e48ac100ee 0x9e417e86bb10e2) (w 0x285c02080d50b4a 0x10e20180530a02 0xae6201804110e1 0x13ec01f84a101f9)) (q (w 0xfe0928c5d184a 0x268456c863b1741 0x288c3ea40fd81aa 0x1d5c490843d8e72) (w 0x5b44b7888912ea 0x1dc01f80fd0a0e 0x1b0415c81d10392 0x100c22880430b8a))))) (q (q (q (q (w 0xfe0298501142e 0xfc02081c910a5 0x285c2728d128087 0x22dc44f887706d2) (w 0x4946e0835280a7 0x2d7c2038a63114a 0x1adc4548d831442 0xda402986b51162)) (q (w 0x8e402188770ad6 0x35435a88b10c76 0x227c45b804110a6 0xfe01f88b3007e) (w 0x151c20280d30f55 0x288c5438bd916d2 0x373c28685110e72 0x156c58281691ac6))) (q (q (w 0x21bc41783830c76 0x21ac06a86b5039a 0x21d4199887310a6 0x10401f833110ba) (w 0x10401f833110e2 0x205434785ae8087 0x2d7c3bc87731432 0x15ac31d82390faa)) (q (w 0x1ad4438405386d2 0x21440ab805310de 0x217443a88730086 0xfc198833310a6) (w 0x21c201fc04101aa 0x10e01f80410d5a 0x222a029c6ad007d 0x212a03bcb7d15aa)))) (q (q (q (w 0x24b44cf897f083e 0xcc406a81d10d62 0x14c01f86af0086 0x10c697803e8087) (w 0xfc35c8870807f 0x1c143a040418082 0xd4c080863b00fe 0x2a6c69b89a1109a)) (q (w 0x33a41d981d104ee 0xcc435c86bd199a 0x10e01f804101aa 0x34da029c47508b5) (w 0x1c144ca812519d2 0x1a3402083310d72 0x21207ec03f0086 0xf64100839b19ce))) (q (q (w 0x13f418e835503a2 0x141c4b8812506a6 0x1d244e5875f0a02 0x2b0402186b901aa) (w 0xcc40e485a50d7e 0x1c4c07e803f0082 0x10601f86bd0d72 0x1f2c31a860312a9)) (q (w 0x280c14440439386 0xfc3598040810b 0x14d201fc03f1546 0x344c2d38c810ce2) (w 0x12fa020c6b5142e 0x16945608a491aba 0x2bc1e2819a81fb 0x4c418d82cd0cbe)))))) (q (q (q (q (q (w 0x357407e89ca8573 0x383a1a9c5a51582 0xc6c18e8ddf0cbe 0xfa15cc1310572) (w 0x11e405d43558372 0x1fcc140827b0076 0x12641a6825d085a 0x10dc0af81970d9e)) (q (w 0x1c5c3de881706d2 0x21244be87230e6a 0x268c4a2898f111e 0x1f2c3e6886f1256) (w 0x16bc31d8db90fae 0x1adc1aa8ac106a6 0x1ad407c82b91aba 0x2ee2d28041007e))) (q (q (w 0x182c09f80370469 0x198c26c85bf01ce 0x11a41e383ff0cea 0x126c1e4809b13f2) (w 0x2d642768c77092e 0xc6c080812d1176 0x1bb458d82db059a 0x1ecc3eb872d0de2)) (q (w 0x4fe37987cb0fc6 0x125c32f89e11175 0x19943258c9f09b2 0x17a41cd869104e6) (w 0x3ec67f8ddf056e 0x162c1c987f9027e 0x1bcc3e789b70372 0x248c490892f0ab6)))) (q (q (q (w 0x2474498883b1256 0x24a442e89271236 0x14dc05d80190dda 0x3e402082b91aba) (w 0xfc58d85a50d6e 0x7cc56f40bb8d6a 0x2c2430683ae827f 0x4c429a83f907e6)) (q (w 0x17b468981e709a2 0x106c63b4235942e 0x5bc63b427b8752 0x13b41e484690136) (w 0x404093827b02df 0x26c64f84648503 0xbb426c87950026 0x9ec16c8ab503fa))) (q (q (w 0x283213dc6bb096e 0x18bc6f142b9969e 0xae426c81fb056e 0x2d3c06b80e30cfa) (w 0xa0418d827b002e 0x359c3e587b312e2 0x1c146ae85370b5e 0x162c560827718ae)) (q (w 0x169401f82350d76 0x213c408883084f7 0xa060418e2d1076 0xb6400788d511d9) (w 0xa2c150839b1a66 0x1f5c3af87170502 0x315c13c8e2112c2 0xafc2d28ac1007e))))) (q (q (q (q (w 0x1ba418e82010636 0x13240718b768503 0xae61ec8b8109fa 0xa043e58dc31385) (w 0xc6c53982b91c42 0x6e4560827b0262 0xfc05d82350d76 0x6449642358b4a)) (q (w 0x8d605d823504f7 0xa0626884f50a69 0x344c1d78c8103ce 0xae62e28a170bda) (w 0xbb61d4841918ed 0x118404d83a718ed 0xf1a176c2ed08ca 0x154c15084111a12))) (q (q (w 0x35c071828b09b2 0xc6c33e820100e6 0x49c5a78b110366 0xbb400b800f02fa) (w 0x1d7c559846b0aaa 0x1d2402189cd1396 0x1c146ae85370e26 0x1b040dc8c57007a)) (q (w 0x8d415c803f04ee 0x54a021c5a50176 0x1f5c16c875f05d6 0x9e40558e21001e) (w 0x12b416c40d780e6 0x1be26d8b8100de 0x1bc5f68b4901ad 0x29cc1008d590366)))) (q (q (q (w 0x10c098831b063a 0xfc36081b918ae 0x169405d82350572 0x324a021c0bb04f6) (w 0x25ba037cc310ad6 0x142449040bb8312 0x70402140d790ba 0x8645884043807e)) (q (w 0x6f4021415398ee 0x156c6414043807e 0x1ad435b87af11a6 0x28a43d486370d0a) (w 0x62609388c30032 0x196c5ad84d9078d 0x19942f089ff0c9a 0x37b434b86950bd2))) (q (q (w 0x1f5c3e78717136e 0x2b042c580fd0b5e 0xd5419086b71a12 0x169429b8d5d0732) (w 0x1ad402183310666 0x3ec0c48013046b 0x4c409383131aba 0xccc195803f0b4a)) (q (w 0x626021833106aa 0x24ac4d18c51111d 0x42c1f7878485d7 0x5040a2823b080a) (w 0x16fc07386070c0a 0x327c254866309b2 0xe4c33380c305aa 0x247449888c31246))))))) (q (q (q (q (q (q (w 0x6442e88c11236 0xbac31d83531c46 0x1934324846b0c3a 0x1a5c34a85e90cca) (w 0x1f8c4db8ded0b92 0x1f2c3e7872d0e2e 0x14dc07e85af0fae 0x162c5608d091aba)) (q (w 0x177471440e78b4a 0x324418f84ff0336 0x39c53582d5095e 0xcc419085a50d6e) (w 0x10c1cc83550666 0x1362073c6b50312 0x26c64f81b30a82 0x270c00c89230726))) (q (q (w 0x11ac30e82eb0c76 0x17a4332864d0c92 0x26dc6f686970d2a 0x1f5c3e587cf0e2e) (w 0x2b042c580fd0b5e 0xc8401f86b71a12 0x3ec00981890732 0xcac1aa80e7001e)) (q (w 0x169429b8d5d0d6a 0x3f602183310666 0x222c4478973110d 0x260c4b989648217) (w 0x1f8c0858a271346 0x42e3e688170f96 0x12542ec83c11c49 0x18743258c2f0c92)))) (q (q (q (w 0x31620a2cac10216 0xf040cd423b8136 0x192c617865f092a 0x42c0a2861d063e) (w 0x1ad41cc83330662 0xe4c085c6b71582 0x2b0435a80130b5e 0x441aa85a50d6e)) (q (w 0x342411d832b065e 0x39c07e80430732 0x38020a2c03f0312 0x8ec0a28c2b0216) (w 0x169435b8d090022 0xcbc199832b007e 0x10c1cc833106aa 0x3f407380130312))) (q (q (w 0x8d432f894281cf 0xd5400480fb001a 0xc7c021832b0662 0xfc073812d0432) (w 0x1a5a073c03f0382 0x201c715846b19b2 0x3ee4e189cb139a 0x283207ec6bb0e25)) (q (w 0x269434b85e91816 0x1b042d787cf136e 0x1c1407d80fd1582 0xcbc19585a51aba) (w 0xfc0dc827b0732 0xc84198833301ce 0x16405540fb8086 0x12845928b810aa6))))) (q (q (q (q (w 0x12b459840fd8782 0x6cc07e819b1c4a 0x1aec2e2824b1ab2 0x3f60988a7318ae) (w 0x19a46d4883d1021 0x25fc4d3892d0cce 0x1f3c4db86991122 0x1c5c3e587bd134a)) (q (w 0x169456085b10fae 0x11ac2f489a51222 0x54317864b0c92 0x42e684827b0186) (w 0x4411d862f15e1 0x42c62a81e306ae 0x4c453980fd0d82 0xbf468480fb09b6))) (q (q (w 0xcac19085a504f2 0xe6419783330662 0x39c62b81b90086 0x70401f4043807e) (w 0x1af415c40438086 0x49c3ca40e78666 0x2134041896281f7 0x17a462084ec81fb)) (q (w 0x1f2c3d9869712e2 0x26942d787cf136e 0x2f54425410b8e0a 0x5140b78970828b) (w 0xa84118805f050e 0xc641cd835d0402 0x1d7c38282c906de 0x16bc3e587b30fae)))) (q (q (q (w 0x49c08086bd0e26 0x357409680fb035a 0x6e456081bd01ce 0x169402186b90d7e) (w 0x1ae413b8a0d007e 0x34da07dc04319d2 0x1ae467480fb132a 0x91c6b640fb8086)) (q (w 0xc3c0d9835d0156 0x2ae1a2887d0f36 0x5ec1ae826d1c0d 0x26c0d9416f85a2) (w 0x1714055879502fe 0xc7c1ac81b28157 0x2aa0bfc21914ce 0x404506817f02de))) (q (q (w 0xe541cc810b1a12 0x270c07d83210656 0x1f2c3e789b70e26 0x39c6ae87050b5e) (w 0x1af42e28277037a 0x1afc56082790d72 0xfc0dc85a50086 0xf1425a819a8157)) (q (w 0x33a418d8d3705a2 0x14c4b040fb8d7e 0x29ac2c4823b0792 0x136c4fb80730262) (w 0x31c46e5835c8217 0x4c4425810b05a2 0xfc26d89f700e6 0x1d7c3898a810086)))))) (q (q (q (q (q (w 0x42e2d787d70f96 0x1f2c4258a8100a5 0xf645f68c2b1c32 0x42c28084fd0792) (w 0xe541cc82491a12 0x27dc03981af01f6 0x2ac26d813102fe 0x1af42e286bf1582)) (q (w 0x1ae40de80e70372 0x10e2d28043007e 0xd2a029c2fd1b79 0x641a640ab8032) (w 0x42e00c835081cf 0xe420b7c0190e89 0xefc5ff417f8032 0x8d600988f28313))) (q (q (w 0x3a211dc01913dd 0x16446d440e98b36 0xa1e2cb8b7c848f 0x95a15cc3c318c9) (w 0xe345d9425781b6 0xbb634488c485d7 0x2f12187c1f50b09 0xe3451843138b46)) (q (w 0xd362ca8b948697 0x10aa1a8c01913e5 0x19e420643538df6 0xd661df8c6e86ab) (w 0x1fca1c1c68713a1 0x646bb43918b96 0xece00c8a208727 0x1d0a1dfc38f1ac5)))) (q (q (q (w 0x164458243c58b96 0xfce1de8dac87df 0x348211bc1df046d 0x16845234403871a) (w 0x10362c8887a880b 0x2e8a20fc5cb0c51 0x165c39b442b8032 0x126e0ef8ad088a3)) (q (w 0x2d4224ec59109c1 0x645af44a98b46 0x12de684880a895b 0x9fa171c5c905c5) (w 0x5c11a427f8716 0xae61db82b8846b 0xd32176c38d05d9 0x16541a9434d8df6))) (q (q (w 0x12f62cd8d3486a7 0xefa1acc3f706b1 0xed41f943bf8b3a 0xfce3448402876b) (w 0x2f62201c6890809 0x342421f44058032 0x12a61c784a8887f 0x10e01f81c10085)) (q (w 0x66225fc47508b1 0xef45e440eb81d6 0x4b409381e48333 0x54e008815289b3) (w 0x1386607802f13cd 0x10a272c26d1ad9 0x9ec4e545378d66 0xa2c34880fc8a83))))) (q (q (q (q (w 0x8043af89b708ce 0x1d2441285db0362 0x6418d83190cca 0x15542af847d0dbe) (w 0x190c32287130a82 0xaec08f8a0d0bd2 0x1c1429b86b1083a 0x6f46ae81c10372)) (q (w 0xe6c15085a5007e 0x150602186af0086 0xde450685c51725 0x1506021854106fa) (w 0x20222c2c6af0085 0x1ac408f855f0bd2 0x28322c4c5a5125e 0x1c144e6846b1b8e))) (q (q (w 0xe642c480190e26 0x1504190832f0656 0x1c1429b80430b0a 0xfc0de8d5d0372) (w 0x28cc0a945378b4a 0x19e429b415383fe 0x1a1442641ff8086 0x1ab40ff45379082)) (q (w 0x2e0447641ff8086 0xb6400780df01c6 0x2cdc0af888e85b3 0x115c27e45418602) (w 0x54c23e85db06ae 0xc6c20e831d1466 0x1ac40de81b90262 0x47c2e886ad04ee)))) (q (q (q (w 0x13f469c84fe82a7 0xcac16c831f0bb6 0x47c62b8a4102a6 0x169413c86b30d5a) (w 0x136c11a81310086 0xfc0de81c103fe 0x262201fc0430cf2 0x54e01f8043838a)) (q (w 0x12b40af86b712ed 0x2afc492823906d2 0x54c35a86b9130e 0x6e44468279131a) (w 0x7fe01f81c514ba 0x7fe0ff86ad02a5 0x55c43481c91119 0xfc4c442358212))) (q (q (w 0x214403f8c4485b3 0x185c2f343579062 0x267c2438b35170a 0x1d24254863b12c2) (w 0x14ac0d483c913b2 0x212c438807f0212 0x1c1406a82791166 0x10742858870883b)) (q (w 0x75c0ea89a512e2 0x2afa20ec1ff05b2 0x2aaa22bc2790d6a 0x211223ec6d10d6e) (w 0x1d0423e807f039a 0x25a406a88690212 0x115c0ff88ab14ba 0x249223ec03f083a)))))))) (q (q (q (q (q (q (q (w 0xc6c0d382d302ae 0x1d044ed810114b2 0x724422888d00fe 0x115c23e833103a2) (w 0x35401f8a5d1156 0x22a223ec41d03fe 0x1ae435b889f1956 0x1ad445b88b10b0b)) (q (w 0x21dc06a87490e2e 0x1fc35c883a8b13 0x16464ed8a590352 0x55c2c886b91b1d) (w 0x276c1ab8a59169a 0x75c0ea858901aa 0x7fc20e847d039e 0x165635c816c8b23))) (q (q (w 0x164406a89db14b2 0x73c20e81ff0b12 0x22e22c4c47d03ae 0x1fc2b2852b17ba) (w 0x25f4495850b0212 0x268c4af896f1162 0x2684437888f1092 0x18ec35a86b70d72)) (q (w 0x7fc06a85890c7a 0x7540eb81cf083a 0x1ae456c458988fa 0x38540d487391446) (w 0x1fc35a80d50d0a 0x1ae435b8a488b23 0x165435a87391446 0x162453185370b22)))) (q (q (q (w 0x11f40e781d703aa 0x22ca20ec1ff083a 0x11f620e86ad03fe 0x20ea29bc6b30839) (w 0xd5c0ab8d8f13e2 0x276c52c816d169a 0x73c0eb81d50a6e 0x11f40ff80d505b2)) (q (w 0x1d0411a81a682db 0x261a11ac9db14b2 0x142c63a43578d5e 0x2684437896f090e) (w 0x1abc31d85c517da 0x18ec1ab81d703aa 0x10740ff803f02da 0x2bb420e86ad08fa))) (q (q (w 0xccc020416d883a 0x8d20ffc1bd0083 0x21140ff88ab00fe 0x249400c845712d2) (w 0xfc0b682d90d72 0x22340848b7c846b 0x7440e688ab10d2 0x276c52c82350382)) (q (w 0x25a435c89250032 0x1ab401f82d908ae 0x10f40d3423585b2 0x1040e4888d02ae) (w 0x1ad44c3884500fe 0x1064c686b9124a 0x21a4446836916b9 0x22ac02081d1039a))))) (q (q (q (q (w 0x261c11c898d03fe 0x1ab435c89250d6a 0x25a411a86ed1312 0x19aa020c16d007e) (w 0x226450b41ff8aca 0x7fa1abc5ed046b 0xe5c12b41ff82ae 0x1a0468c8d371c7e)) (q (w 0x9e435e8ce90bda 0x7140ea83331572 0x32fa20ec16d0082 0x2f3c09b8435001e) (w 0xe9c01983c717e6 0xebc26881e70b76 0x62468985ed142e 0xccc55c82790b8a))) (q (q (w 0x7140b681d503ae 0x7fc4bf41e78082 0x1aec4d3884b125a 0x1a3417e841d03ce) (w 0x224406a81d702da 0x1040e288b3039e 0x38fa0f3c16d0cf2 0x19cc32a8ddf002a)) (q (w 0x2ae45708d130bda 0x79c0e786b90666 0x5b402081d5038a 0x2482020c16d0cf2) (w 0x1594440416d9aa6 0x1fc65e41e79246 0x212c4bf889103ff 0x1f0220ec0d51166)))) (q (q (q (w 0x99221ec37106de 0x15044be426586e2 0x141c49243018602 0x19b450e447d9242) (w 0x85455288ee8a6f 0x6f453c8e0c8a83 0x30e450545898662 0x1f3c4db88fb14f2)) (q (w 0x33f22c8c9890b5e 0xcac14c85958482 0x23f453c82150562 0x2b042c845979332) (w 0x34242ca45918372 0x854158832b0532 0x165c2c88e0d14f2 0x1c1435e86bf0b8a))) (q (q (w 0x1042c48d5d062e 0x179c22f887c8b13 0x9b430c8a670c96 0xa6414e8d0919fa) (w 0x29e410a82b10656 0x10418b85891ae6 0x23ec10a8a1c8b13 0x16241ca804106de)) (q (w 0x14de10a85368b23 0x16241ca85911ae6 0xe5429b45898082 0x2a42e28a668a6f) (w 0x5d455382450b23 0x33f410a8299053a 0x34240eb83171a8a 0x71406a804b0562)))))) (q (q (q (q (q (w 0x12c29b85890082 0x1042c481c501aa 0x26342838974862f 0x13641a78d1e8a6f) (w 0xa7459588f8869f 0x114226cc2b1042a 0x37145318a5d02d2 0x20244924589933a)) (q (w 0x6a440c4595925e 0x203c40689d91432 0x22d406289a88b2f 0x165c34b898b1302) (w 0x67c2aa85890b2a 0x357407a810101b2 0x2a9c2bf8c9f063e 0x13640f280a905aa))) (q (q (w 0x9ac060834f01aa 0x17a4235832104d2 0x192c477825900e6 0x2a940ba829d0c92) (w 0x8546848d010532 0x1adc35c8d730562 0x3d618b86b50082 0x35cc16ac2b10a81)) (q (w 0xc5c07a83310d72 0x1fc42440f58082 0x162612480d4862f 0x22322cac3c91805) (w 0xa9c1cd45979a7e 0x55c055459986f6 0xaac47740ab86d2 0x1404604459b865e)))) (q (q (q (w 0x23fc01f898c8b4f 0x17261df88448b57 0x22444968def133d 0x7140de80fa8b9b) (w 0x3ee06a85890262 0x1cc32c8a8b19cd 0x17d61ec8b348b13 0x15244b0860387fe)) (q (w 0x15940ac8a8716da 0x22cc20e897f0e72 0x75c4d38891133e 0x1af435f81531312) (w 0x2e12302c0f5007e 0x2b74243861b838a 0x73c4c4462987b2 0x12c01f86050c6b))) (q (q (w 0x35ca07dc0f501f6 0x35ca0a9c0fb02a6 0x19a441e42d985b2 0x2b4c60686cd0cce) (w 0x2ac35d897f0aca 0x288c54388170b9a 0x55c0d387390e62 0x224449688b306d2)) (q (w 0x16a302c9a710e2 0x2fb402dc3d9090e 0x162430246378b8a 0x35416c81d503ae) (w 0x3d426d82fd02a6 0xfc31a80fb1ae6 0x3ee4d280fb1ae6 0x15bc2b88189078d))))) (q (q (q (q (w 0xcbc09f41538d76 0x7fc41d413f83ea 0xefa0fac9231102 0x125c21b41ff944a) (w 0x1de457f87c51702 0xda40af8cab0766 0x261c4bb8ac10472 0x6e449285ab111a)) (q (w 0x35cc01f8131038a 0x29645cb85c885b3 0x32ac1d9877915fe 0x2b04555823906d2) (w 0x22ac446898712ee 0x35cc01f89250b56 0x17d441f443785b2 0xecc52c83ff080e))) (q (q (w 0x16146c185650ef2 0x22c4454823906d2 0x161644f8877116e 0x204c2a48603123d) (w 0x7d40ac8739150e 0x248c0f388811256 0x410441f59262 0x77c38d89f50e9e)) (q (w 0x171c2e58c328413 0x98416e821f0412 0x8ec20280e7051a 0x1e1c3b142098472) (w 0x10b417382c50c4e 0x2b4c36786cd0466 0x15940738197032a 0x223c43783690156)))) (q (q (q (w 0x18ec10441959346 0x1f54445421f832a 0x35c410f898312fa 0x288c3f28817146e) (w 0xe4c39c873d0e62 0x75c2c4858503ea 0x35cc17e843703aa 0x87e35a82d901aa)) (q (w 0x288c3f28a370411 0xefc104c7390e7a 0x25dc422816900fe 0x115c49288ab130e) (w 0x35410f81cf039a 0xfc35a82fd05b2 0x18ec104421f9ae6 0x1adc10f420982d2))) (q (q (w 0x3ee07a80fb0d72 0x2a409881c50495 0x87e30c8add14ce 0x79405484af18f1) (w 0x30410f84d9069e 0x139412082450c96 0x23bc195833119fa 0x2a9414e81750b36)) (q (w 0xac468482150532 0xa6207ac0f501f6 0xaac10580fb97c6 0x87e23e892e83cb) (w 0x8ce6c18d711151 0x23400c820912d9 0x35cc01f8aa8848b 0x371a125c0f50d66))))))) (q (q (q (q (q (q (w 0x80450685e71a9e 0x1e84150828d11ca 0x258439e8085146e 0x8e445983931ae2) (w 0x16c4cf80d5125a 0x73c0eb85890c6e 0x9dc358824b038a 0x10435786ad0b8a)) (q (w 0x10607a86b31ae6 0x71407181990335 0xf8409580a9063e 0x7bc19880c108be) (w 0xa740c38dc7005e 0x33f455285e702ea 0x104158821511ca 0x9dc2e285d10bde))) (q (q (w 0x1abc35686b3023e 0xf24636404181ea 0x3d66698cd080b7 0x4ae48f8dd112ad) (w 0x35920c3c05f18cd 0xffc5d640918122 0x7be0d883868337 0x1182071c0e31795)) (q (w 0x1224233424b993e 0x22c42d0896e84c3 0xaae2e288e884ef 0x362c45485a312ad) (w 0x1aec35b82aa858b 0x179a155caf9147e 0xf7c25582d98b8a 0x1aec15582191286)))) (q (q (q (w 0x25ea173cce10557 0x2b92198c8af0b3a 0x24270434f8012 0xf8632d85e6870f) (w 0x31741ef8517096a 0xaac17382191286 0x3d2155c54f0012 0x167446940f5814a)) (q (w 0x16423342e78f02 0x1c0c5288010880b 0x28442d08780886f 0x22cc2d1896088af) (w 0x25fc2ce88b289b3 0xe9c1d4846089c3 0xeac1d384f88b13 0x4c00b82e68b37))) (q (q (w 0x2ca41e9854c85cf 0xda436d454d878e 0x16843ab89211112 0x38a2ceca3d1166) (w 0x1324259853902a2 0x10645c3855281c7 0xffc0e7859c8aa7 0x75c2a7459d8a9e)) (q (w 0x29c2ce84648b47 0x16762d18a3f0e2a 0xadc1cc8c3d0029 0x1874401864b0bb6) (w 0x1d6c053859d08ca 0x1afc2d182770f46 0x154c22b85c51726 0x1aec3588c4301c6))))) (q (q (q (q (w 0x1db42a78b130d6e 0x312213bc2ab147e 0x154c13b8215154e 0x1aec35b8c4301c6) (w 0x2c4c3b686bf0d62 0x154a071c54f147e 0x282c053800f0966 0x2fc35b82778b8a)) (q (w 0x226421a864d08ca 0x2fcc2f68529165a 0x1db41558b1301c6 0x153c51f87a3153e) (w 0xf546cc8afa81c7 0x15c42b783c70312 0x2a7c3d180e30ae6 0x2be42a78a3f0eda))) (q (q (w 0x115e04d8c8e81c7 0x27f466181e915b9 0x150c41044b387b2 0x18a22a1c5c503d2) (w 0x2b7410a865d017e 0x27142088c9d0a86 0x119c1d480590966 0x153c66d8a2f07b2)) (q (w 0xc7a071c0e30556 0x13ec27e865f0bb6 0x38c57c84d88557 0x38c57c82c50d6e) (w 0x54e2b9815281c7 0x150e2a7848709b1 0x121c16286b701c6 0x2fc2071c0e30a9e)))) (q (q (q (w 0x2be407145538946 0xea420889c481c7 0x153c26c86e5145e 0x1242d088b28b3b) (w 0x337c35f80e30b3a 0x13642a78b1309b2 0x10d45e8864a8b3b 0x28bc56e84df118e)) (q (w 0xea420989c48b43 0x13822d1cb13145e 0x3417344e18b3a 0x167635b84e085cf) (w 0xc2c2d5c0530ee9 0x2fc158875a8b8f 0x10d432d8c0f0c96 0x28bc1ec85a109be))) (q (q (w 0x145c27082c501c6 0x1db419882e7138a 0x153c2de854f0b3a 0x1674162854f090e) (w 0x28bc20d84b281c7 0x168c2a744e193a6 0xb14071876d0662 0x167416284870b3a)) (q (w 0x166c2a640e38a9e 0x15bc2b886e50b6e 0xcc626c80e30a9e 0x14744cc894f078d) (w 0x1adc19844d98a3e 0x622198c6b70a86 0x28b42b983d5168e 0x15c43d183c7147e)))))) (q (q (q (q (q (w 0x2a7c2a780e30ade 0x10cc46343318662 0x153c243851d945e 0xcc4162876d01c6) (w 0x1db42db84e08a87 0x38c17382c50a86 0x153c24383310a9e 0x153c0e28331058a)) (q (w 0xb162f68c5e81c7 0x17b42f0822514fd 0x135433142e79af2 0x1a1c48943318996) (w 0x268407e835089ab 0x25144c7823689c3 0xc0438882390616 0x38c3438825095a))) (q (q (w 0xd4604183508603 0x150e48389131072 0x268c427835112c9 0x13842a183010dee) (w 0xda46fd430197da 0xda444943519baa 0x150e193886e89c3 0x1a4a2a6c5db1985)) (q (w 0xc0456c83510dee 0x1cec1508a23136e 0x1dc6b8839b0e72 0xcc433286dd13f6) (w 0x175c57b86630b0a 0x1ab435a803309ee 0x4042f486b91a22 0xf8427c430181c6)))) (q (q (q (w 0xc042a1891286a3 0x21403582390f4e 0x2fb467385851ae2 0x46c35c8d11153a) (w 0x13dc331868303e2 0x1b945b785d70662 0x1ab457b85b90d6a 0xa8415e80e30066)) (q (w 0x227c15e81f4810b 0x163c5e1864b010a 0xcc57b85d70662 0x1b945b7854d06a2) (w 0x344454e85b90d5a 0x38c35a86b9038a 0x1a1c37b8b54810b 0x22fc3d78a290f52))) (q (q (w 0x12bc61d88cb11a6 0x1ad42aa84fb092e 0x340432541f18d5a 0x32ec05480bf0603) (w 0xd440f88033010a 0x153435c81c51a22 0x1ad435686e516de 0x1ad43728bfd0b72)) (q (w 0x13f2042c5b90d5a 0x223a0f8c02f0056 0xda4443888b097a 0x1ce45118a8701ce) (w 0xcc60718d7100ee 0x192c13382b104a9 0x132c2c78bc300c2 0x3c2dc81d515ce))))) (q (q (q (q (w 0x18635c86b50d5a 0x13f415885db02e9 0x7540eb8135015a 0x2dbc030800f000e) (w 0x16e435a86ad0dca 0x1ad43568bfc80c3 0x71403040ad8dca 0x1bdc0204061810a)) (q (w 0x95607188b5010b 0x8e437b819512f9 0x35c400c8a9d0f4e 0x1cc45118817146a) (w 0x1dc19887390462 0xaac080812504aa 0xbf435c86b50d5a 0x16e4056412581c6))) (q (q (w 0x25946ba8982832b 0x49408088b71346 0x1b945b781950556 0x1842dc86ad0d6a) (w 0x24ba092c555038a 0x1ae43568931010a 0x1ad43568bfd01c6 0x49435c89290b72)) (q (w 0x204421406180c2 0x4ac0718dd10e82 0x5a42a3408581c6 0x73c030412581c6) (w 0x4ae0dc858a80c3 0x2e220cac6ad00c2 0x308407442558332 0x38c2038a810f7a)))) (q (q (q (w 0x38c5fe8d4084cf 0x194c5fc80408557 0x40408384fb120e 0x229443186f90556) (w 0x65403086b912b2 0x38c35a86ad0dca 0x2bfc64b88aa8557 0xcc6486898710d2)) (q (w 0x101c4ed8bdb0485 0xd4607180190c72 0x22c4424816917e9 0x28644ec87bd06a2) (w 0xcc471087d70f96 0x36d2198c0e30032 0x25f44218867020e 0xcc46f488a91216))) (q (q (w 0x354402080e30032 0x15540e482ab015a 0x1b945b781950b16 0x1ad4356806104aa) (w 0x201425f425581c6 0x213c31c84070102 0x22dc4d189651306 0x1ab42aa8255131a)) (q (w 0x38c0ca80610d6a 0x1ab4030858b039a 0x38c1338bd6832b 0x15540e6883b08ea) (w 0x24ac48f89230b16 0x18449286f90d6a 0x1ae435681951262 0x57c1b483b280c3))))))))) (q (q (q (q (q (q (q (q (w 0x1820cac40701c6 0x1ab409582558b6e 0x21146d787c684cf 0x22ac0e68bdb02d2) (w 0x25dc4ac898715fe 0x1ab42aa82550b16 0x95613380190d6a 0x14f2133c4d51341)) (q (w 0x162c35a81c917fa 0x161c21c83c30776 0x133c35682550b4a 0x16dc095425580c2) (w 0x15ec0fa412b8d5a 0x24a44d68b6f07f6 0x2a0c2d741f581c6 0x7d449286f9097e))) (q (q (w 0xac441d8a9d0102 0x155421f80d5057a 0x26b435689310a02 0x18e449184071252) (w 0x4ac44f86b51256 0x95435c8061123e 0xc9c608406181c6 0x7d607180408257)) (q (w 0x21840fa812b117d 0x6428f85210dee 0x161c26c85010202 0x254c2cd8a73123a) (w 0xee40098017076e 0x1841d6800d074e 0x652030c6ad0d72 0x19cc5e942558472)))) (q (q (q (w 0x30c4484884e8557 0x255a198c0e312ca 0x12f21a8c97d0c72 0x10e441a43b38f7e) (w 0x38c0208a76876f 0x25dc4b688aa8083 0x7dc2e88c528773 0x18e44c343c38b9e)) (q (w 0x290c0d243e192b2 0x1bec4b143fb81c6 0x1bec4c3443992b2 0xd146b982390f4e) (w 0x8e452d44d581c6 0x150e0ac8da289b3 0x311a2a6c47517c9 0x1f4068454f83e6))) (q (q (w 0x11642a284bd008e 0x16c43e58a810f7a 0x38c203863908ea 0x1536071854c81a3) (w 0xece07183b3034d 0x2c722b7c50d0f55 0x38c27d84fd092e 0x256437c89648ae3)) (q (w 0xf7c10b85e68ae7 0x161604683b287bf 0x26922c3c0e316a5 0x163e48a858b8d0e) (w 0x16764b186391341 0x16864b286391345 0x38c2298447176d 0x69c22785b088a7))))) (q (q (q (q (w 0x1f1c3de89d90f96 0x114e07184530a92 0x6a20d2c0e30349 0x38c27341a981c6) (w 0x168e07185b289cf 0x69a2d7c0e30b5d 0x38c0d541a781c6 0x152607185488357)) (q (w 0x15122a3c0e30a8d 0x38c2d8454581c6 0x13b607184ec8b63 0x13aa277c0e309dd) (w 0x38c2a544eb81c6 0x116607184588a97 0x117222dc0e308b5 0x38c3a0445d81c6))) (q (q (w 0x16de0718ab08b67 0x2df22e4c0e31395 0x38c5d345cb81c6 0x180e0718ba88beb) (w 0x207a302c0e31385 0x38c3a4461981c6 0x18de07188248c53 0x276a329c0e31045)) (q (w 0x38c37a465581c6 0x10ae071842a8cb3 0x272232fc0e30da1 0x38c5fb466381c6) (w 0x19a60718c508ccf 0x2732025c0e30095 0x38c646466b81c6 0x19c60718c168cdb)))) (q (q (q (w 0x3652175c0e305d5 0x38c1c9467581c6 0x19f60718d728727 0xd2a13fc0e304fd) (w 0x38c300434b81c6 0xc1607183048c03 0x36c233fc0e31039 0x38c442468181c6)) (q (w 0x1a3e0718dce8d07 0x12b2348c0e31b75 0x38c66744ad81c6 0x1aae0718db48d33) (w 0x38ba363c0e31c41 0x38c34e46d181c6 0x1b6071806c8d3b 0x277201fc0e3007d))) (q (q (w 0x38c25f46db81c6 0x1de0718076897f 0x13c236ec0e319e5 0x38c5cc44f181c6) (w 0x1bce0718dd08ddf 0x1952071c0e31b7d 0x19e44d346f58f8a 0x252c2be8c608e07)) (q (w 0x252c4ca8ca1132a 0x7144594705890e 0xf24039852b0e13 0x1b8421a846108ca) (w 0x21c45f984870dce 0x1404596852f12e2 0x26543828b131772 0x2c4a297c4871296)))))) (q (q (q (q (q (w 0x338c2fb8c630db2 0x14be243852f0a5a 0x19342e2839906c5 0x14ac1e485ed0bbe) (w 0x252c4ca86e70dc2 0x25840eb884b0102 0x22cc0ea88710a5e 0x31842de4363838a)) (q (w 0x19e41b18501132a 0x17de35f897e86c7 0x25c428f8c611771 0x19e41b186d9932a) (w 0x8043178d0086c7 0x20c14d804a8e0b 0xce45e6470f80e6 0x1c4c1378a0c8e27))) (q (q (w 0x265459d852907ca 0x282238ac3631296 0x367c22d471b8c5e 0x1cf438887a10616) (w 0x22cc08381a90e76 0x15dc19081c5122a 0x1c4c50682b70736 0x1b9c37186e107ca)) (q (w 0x2cec29481d510e2 0x2584235894b132a 0x1c561b187150a5e 0x212c38a80810e11) (w 0x14bc4b083630926 0x14be33c830e86c7 0x16ae6c985ab1139 0x1932166c2cd1c75)))) (q (q (q (w 0x12a384c5bb0732 0x1c2468947158562 0xe9c16247098bda 0x8945834723875e) (w 0x1784243858907ba 0x377c68c8723075e 0x1ab428f86b50ca2 0x1a7c34d86730baa)) (q (w 0xe9c1d745d58e12 0x200468383ad875a 0x13a61b184e90baa 0x20042dc86b517f9) (w 0x16e627483630d5a 0x16e42da80ad06c5 0x3c57340ad89d2 0x171410b80a9179e))) (q (q (w 0x18bc14c829b038a 0x31a467e84e5099a 0x124c596871317a6 0x375c326843b08c6) (w 0x17b41878a09165e 0xd8e68483b50cf2 0xed639c8a870a8d 0x13a619f833919f9)) (q (w 0x16d60d28ad51b21 0x16e61cd8ab91379 0x28ba2eac0810351 0x70424a46738822) (w 0xd8c34dc64d13fe 0x35e461487ff0562 0x125234fc5ed0b8a 0xd8c32689ff1896))))) (q (q (q (q (w 0x22421b1c5ed0562 0x34140dc86650ef6 0x1b843068a09056e 0x24b433c89a70bda) (w 0xd8a384c58b0d7a 0x282430987ff19aa 0xd8e2978d790562 0x327c28086911311)) (q (w 0xce433d86a91676 0x286442588f51a0a 0x191c40d82bd056e 0xd8c30687091412) (w 0x14bc2f689a70d3e 0x1b844a589950cf2 0xd8e3b3858b05fa 0xbf41ec821b104d))) (q (q (w 0x327a10dc58b0ece 0x86c65c84b30a32 0x162c187894b132a 0x86e3b38a2f07b2) (w 0x2c7c10d802b070d 0x10c466e421b8ece 0xac01884670bce 0x1c3b383d9069e)) (q (w 0x17146618adc869f 0x2654208841718b6 0xd3c1c3c3d91296 0xd3e3b3858b000e) (w 0xe1a309c55b134d 0xdfc36043878832 0xa4c1cd85b903b2 0x352414b8adb012e)))) (q (q (q (w 0x104c2e2859315ba 0x149c62d84df13aa 0x1e54259851f0a32 0xe1c1ec894b132a) (w 0x352438984368527 0x171462d83c70b26 0xa4c20d841500b2 0x26541a783870a46)) (q (w 0x1d9c1ec858b1296 0x1abc10d429385fa 0xf6465c8cad0b8a 0xbf43b380070526) (w 0x7c60f884b28437 0x252c4ca85190495 0x1d9c14983d90b16 0x86c250824a852f))) (q (q (w 0x2c7c14b8bf103e2 0x252c4ca83d90526 0x149c3bb421b8ece 0xa5e2c587670527) (w 0x16c21a7c59508b5 0xbd45dd437f937e 0x25fa17acbd31a96 0x26cc22d43878ab6)) (q (w 0x143c289878e882b 0x25fc35d85c48833 0x16c41e4855b0bbe 0x1ba4370847508b6) (w 0x162c2f6821b12c2 0x11ac20a44a1934e 0x262428f86d905ea 0x26d43d087cb0942))))))) (q (q (q (q (q (q (w 0x1bb404081a90e7a 0x1a243b3858b0dd2 0x21c4083821b12c2 0x2e946bc4297852e) (w 0x23d4272862f0b8a 0x12341e38c5b0e26 0xaf460a84911412 0x19e429782971096)) (q (w 0x162c4a589950bda 0xa5e45982fd0ece 0x35e461282b10d35 0xd8a17ac5ed0b8a) (w 0xbd435d897f0ab6 0x1d9c33c852f134e 0x162c14b821b05fa 0x86e14b80430b4a))) (q (q (w 0xa5e10d8a171229 0x7140e782770839 0xa2c05f875d14b2 0x23ec232820100e6) (w 0xb142f082a1175e 0x118c5fe88031416 0x2264294848b0b8a 0x265414b851f165a)) (q (w 0x245437486ed1296 0x377205fc5ed0436 0x18cc5f942778916 0x31cc33b8a0d1676) (w 0x31ac13b8b2d17a6 0x252c4ca85ed017e 0xb6205fc21b122a 0x315c10c83dd0d7a)))) (q (q (q (w 0x1b8405f81f48433 0x348a05fc21b122a 0x23422d42778596 0x11b42ac85b0852f) (w 0x245437081f4858b 0xccc47742cb8436 0xfc02582b10596 0x245437686e11296)) (q (w 0x2fe05f89890436 0x67a10dca9308b5 0x55c0d3427584ea 0x1fc43281a88597) (w 0xcb46ad8d1285eb 0xf7602f8b1e86c7 0x10564da87cb0b45 0x116e26280c70f09))) (q (q (w 0x9c65f9827116c9 0x40c0a080c70349 0x47408b8794818f 0xcf419b8a0c822f) (w 0xcf64ec8628823b 0x10aa246c00f0d95 0x6dc44844918472 0x1cec38882ec836f)) (q (w 0x131638189a48943 0x16c2287c6fb0df2 0x2c34234451388ea 0x14a652b84ec8a47) (w 0x1bb437385090dba 0x16c454184be8b17 0x1bc4373859588ea 0x18be10a85e68b73))))) (q (q (q (q (w 0x152a33bc073195d 0x22645e946918f7e 0x86c2ea469b8bda 0x86e37386e30102) (w 0x39a34fcc9f17e5 0x116212fc26304be 0x1edc3d084eb150a 0x1cec39e83cd0796)) (q (w 0x1b8c37081a90436 0x2fd2131c0810dce 0x20a21e5c4591526 0x1162365c1690d22) (w 0x15543d085bd08d6 0x101c0d383b30e7a 0x1c0e03f81a68db3 0x248a384ca2501cd))) (q (q (w 0x177a03bc0770b6a 0x13aa2dacbcf07e2 0x2c5a389c50b0212 0x1e6411f4723864e) (w 0x1ee4277440f881e 0x82c0ba80a88e6f 0x5641754741956e 0x1d16244864a8e87)) (q (w 0x16ba3a4cb330cb1 0x18e42a6474f8ab6 0x1a24489454d880e 0xbc41c4475792de) (w 0xe2619c8dda85e3 0x15223b3c7e90cb1 0x85c475476d8aba 0x193422f85e2842f)))) (q (q (q (w 0x17bc2314773853a 0x2e6a231c57d0af2 0x19522bcc0a5196e 0x2f4423347759436) (w 0x18e420387488ef7 0x1b3c2fe85488e93 0xab411482988bfb 0x1e0e57986dc8f03)) (q (w 0x12602486b912e1 0x29e23c2ca891169 0x101c2a54337866e 0x140c282878e8f0f) (w 0xf2e04083ca8f23 0x6323cbc2b11655 0x63600480070372 0x1e6637c856b0ce1))) (q (q (w 0x29823b6c15f0ed9 0x16f23cdc47708f2 0xdb4383479d938a 0x53c01e436b86d6) (w 0x119c11380bd0052 0xf5435483fd0bca 0x107a014c52d0be6 0x1594447403d884a)) (q (w 0x1d9c30540bd9346 0x24544f288b2829f 0x191402f829a844f 0x2640498b9f163e) (w 0x441b78d448127 0x642a889250422 0x28940554211930a 0x82e10589bc86db)))))) (q (q (q (q (q (w 0xf5635886af0841 0x1a0a1fec45509d9 0x24b405f899f0472 0x1f640cd845088ab) (w 0x31644b8419b82d2 0x2654080811508a3 0x1bdc05689a48a5b 0xadc15d8a0c8be7)) (q (w 0x6408386f28c17 0x1d9e52b84ea8d07 0x16da3d1c0a5044d 0x26b421f45b780fe) (w 0x1efe1698354887f 0xb243df8ce9015d 0x12d2188c3111572 0x351c45544b5899a))) (q (q (w 0x2bc19a8d5e8f7f 0x12a164c2c905a6 0x4240d4433581aa 0xcf619e88288fb7) (w 0x22323f7c55b0a99 0x261c4c6895904aa 0x956560892512ee 0x1e9c26a86fb1249)) (q (w 0x10e433c857289ab 0x15ce37c88b68873 0x1a3a2c4c5891269 0x8240d3468f8ab6) (w 0x1ec413847f382d2 0xcb45a047b183f6 0x1c5338d28865b 0x14d23fcc21510fa)))) (q (q (q (w 0x2d942688abb1676 0x20166848d131a96 0x2b5a2c5c10d0b15 0x1adc4964035806a) (w 0x13b2404c6bf0032 0x203e284880b821a 0x1ecc40783d90091 0x249442e85b10f96)) (q (w 0x6e40e281bd0abe 0xbf437686e70032 0x2c9c2358b390792 0x27b22afc0d51012) (w 0x1ae442b480987b2 0x3344094804916ce 0x1b9c08080331012 0xf240528cd30dda))) (q (q (w 0x35417e81bd038a 0x5ec01a8cd09013 0x334c40481b314e2 0x2c9c2358b39014a) (w 0x13a41cd480981aa 0x204614d89bd0482 0x157c0e2880907b5 0x7141ed455f81aa)) (q (w 0x33441588bbe9013 0x20663cb80a519a6 0xa745578b2b1a35 0x224240ec2b1014a) (w 0xf2443889a70b16 0x1ae435986bf1736 0x3c35e81bd0372 0x207417e81290092))))) (q (q (q (q (w 0xac452f458b9012 0xd4291824f1013 0x29c40c1817b19a2 0x294669858b0366) (w 0x5f45de8922806b 0x230a0bec01902aa 0xa6c02f80190a66 0x24ba0c1c0a50562)) (q (w 0x19242f485ed173a 0x185437686e70032 0x35c2d187cf136e 0x33bc0be8a750252) (w 0x6e40de888110ba 0xa6c0c181c5124a 0xffc01a82b1053a 0x1b9c00c80a50abe))) (q (q (w 0x1ae44b0403581aa 0xd601a8019123e 0xbf400c884711cd 0x239a01ac0350716) (w 0x8620bec01904a6 0x25644928a6d05a6 0xccc00c831b038a 0x60e0d686e703ea)) (q (w 0x7141cb83710421 0x327c2688d12835b 0x6b41ae8187142e 0x7144a089591456) (w 0x49c69883110632 0x1a346668019025a 0x60c37381f50666 0x24941688a38835b)))) (q (q (q (w 0x6cc0e2831b1836 0x7d41998183035a 0x1b9c01f86e70032 0x6468589008307) (w 0xd40be8183035b 0xd40d6417d81aa 0x10dc10a8362806b 0x7d41998ab90226)) (q (w 0x29401a86e7156e 0x2582089c17d01aa 0x5ec6688213167e 0xd400c891f126a) (w 0x6cc08980d502fa 0xb44529418381aa 0x247c0c1809f1196 0x5f406a80190226))) (q (q (w 0x5f406a8a71006a 0x60e00c8113123e 0x29a40d6c24d1475 0x60c09681271196) (w 0x9e401a8113123e 0xd600c80d502fa 0x44e234843108cd 0x16da096c36d0b95)) (q (w 0x5f641d889f1b1e 0x2144444807f0fb5 0x33ea0c1c8771062 0x2ad46894211838a) (w 0xccc5b1831d01b6 0x260c03f87f281b7 0x84e498884f1346 0x213456c81ff1301)))))))) (q (q (q (q (q (q (w 0x1adc10986f7125e 0x1f020ffc7850d6a 0xc6419583991802 0x288c56c80ab057e) (w 0x224c03f82cb0e72 0x75c37b892f109a 0x35440e28785039e 0x73c0e281ff134e)) (q (w 0x354424382fd03ae 0x7fe37b88e28157 0x36c05542138f82 0x36c0fa40ab806a) (w 0xccc67540ab8156 0x4dc27a875a81b7 0x115c1fa8534826f 0x31dc09b81b10262))) (q (q (w 0x2ae464f814b0422 0x184440142198666 0x49c05382d188ca 0x327c5f98219001e) (w 0xeb450b8d130cf6 0x36c18d85ed0062 0x36e1998ab9057a 0xccc06d8d2d0aed)) (q (w 0xc41378b0e81b7 0x9bc71d41278636 0x2ae43468577024e 0xadc25241278666) (w 0x36c1998ab9024e 0x2964165818281b7 0xb42093c28b0eba 0x191c0be812700e6)))) (q (q (q (w 0x2e142ee85db173e 0x7540e781c50f0a 0x80402582a1057a 0x7d46a884870dc6) (w 0x75c30d412781b6 0x121c09387dd0bb6 0x2ac06d81f51aa2 0x269a055c0350096)) (q (w 0x35440fa40db8be6 0x14bc35a8a7e824f 0x4fc15d81cf024e 0x299c05340ab8156) (w 0x7d4356850e814f 0x2ac35689890cf2 0x5f61ea8464827f 0xc7c0eb81b1014d))) (q (q (w 0x2c0088b0f02fa 0x192c3198631015e 0x121c37286ad0b8a 0x2e1cc832f0656) (w 0xc6c13b8133026d 0x134457e82ef0a72 0xe5c08f86430dbe 0x192a008c6790d5a)) (q (w 0x2c4c008839b0dae 0x121c37281d50afa 0x7140eb86af0016 0x463588a068017) (w 0xeec00880b3184d 0x4fc24385890016 0x2582005c0ab0d5e 0x258a008c00b0d5a))))) (q (q (q (q (w 0x2ae0fa80a78dee 0x257a057c2b71add 0x1ce451187d506ae 0x22946788ce70596) (w 0x75c0e781c5110e 0x12c00889650156 0x247c4ae8935006a 0x10e401f40118016)) (q (w 0x12c005801112b2 0xccc2a0400b806a 0x460fa800b0562 0x306c3a040b38872) (w 0x3844728cfd156e 0x71405680ab12ca 0x2c1588d0903ae 0x1642008c0110166))) (q (q (w 0x714357829d02ea 0x2594356821503ae 0x2cc00883330156 0x2a9a008c00b0562) (w 0xcac1978cfd042a 0xa72055c2b11a12 0x371c10a85c5070a 0x2ac6a886ad0d5e)) (q (w 0xccc19781f519fa 0x15041588d090656 0x2e00582b10022 0x465b183110639) (w 0x1ae400540ab8666 0x8440a582808167 0x285c68983af1902 0x1af453c85c504ae)))) (q (q (q (w 0x2cc1aa8b0f06de 0x464164820f0636 0xccc55c86790156 0x1acc09340ab8016) (w 0x10f2059c0ab0016 0x2a099c36f03fe 0x7d405980db0d66 0x2e00586b90156)) (q (w 0x1392055c5070b5d 0x291427640b38ba6 0x4fe1e082b8826f 0x1b72014c4830051) (w 0xe3c071417d8df2 0x106370804081c7 0x12320c1c63d052d 0x1a1438940138026))) (q (q (w 0x83e37c874e83ff 0x1ec2108c0190595 0x1a244074219875a 0x9de2cd8cc284af) (w 0xd2140cd2b0069 0x7cc0f2425b84b6 0x6562b2819483cb 0xd2145c3ad0d35)) (q (w 0x342421f42978b72 0x4ce1ba81328573 0x1b6a165c6e516dd 0x6437942d1871e) (w 0xbbe1c683fa85a7 0x16d217ac38f05e9 0x1be437743119bae 0xc7e37d8782863b)))))) (q (q (q (q (w 0x32d2195c6b90cf9 0x2fc6bf432f875a 0x82600c820886ab 0x1b621abc6e308a5) (w 0x93c14d43638c72 0xdd631c8b1486db 0xd5a195c2b10655 0x153406843578de2)) (q (w 0xe163e4804881a3 0x12da1c6c7e10bd5 0x137c13b438f8bda 0x2b7453383d9000e) (w 0x195c27c4277995a 0xeee32b8bf0875f 0x2a21eac15f1119 0x159c1ef80c103de))) (q (q (w 0x1fe436f829d02ea 0xfd66e38633042a 0x192c14e80c10929 0xac410a83b7185e) (w 0x49c36a800b0886 0x10c6554812687f7 0x22d421bc1b91125 0x2764543896d0eda)) (q (w 0xeca21cc7a50f3e 0x7040e688b51b06 0x12fc22c884d0b52 0x101c37d86e70dc6) (w 0x3f40e088b4887b 0x110c21c843d011a 0x33f207ec4070df6 0xfec6f588e507ea)))) (q (q (q (w 0x3f402581e50562 0x26046f0892f129e 0x17142e884310df6 0x1b9c54a86af023e) (w 0x49c35686b30d62 0x3f6005844303ea 0x36a093c6b501b5 0x1ac407e81f50d6e)) (q (w 0x7d4697878483cb 0x26821fac0fd038a 0x26a444989811026 0x332c2a189a087f7) (w 0x26a4449884d1302 0x260437b89828863 0x158c2b0878c8873 0x1e4c00083d0887b))) (q (q (w 0x11cc2a587470f56 0x1b4c2b18561150e 0x101c1d987390796 0x213c4d18159197a) (w 0x1bdc4a8899b112a 0x2c06d86b50862 0xfd407e81d7039e 0x7d421c86e70dc6)) (q (w 0x2132000c4db03ca 0x10c21e8c84f0dee 0x1b9c0e786f7024e 0x3f40eb81f503ca) (w 0x93c3f50016 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1135043459969114126),(2,14794586003383372562438),(5,1499214),(8,1121499123901980838),(9,96768768565387),(10,1026919682631073939),(12,516155),(20,136904298848457),(26,639039),(30,37480722136060135406370850),(31,100613904670767),(32,136354475204704),(33,16241647712),(36,14362787926),(37,11677450286),(38,126033247002113479417102347),(41,711652309847171095),(45,492738825615677515936875929625),(48,1094496220117393614),(50,16616688715103144019930474951534026758),(53,9298212957725321977899),(54,708172432675303145588157923375),(55,76169927396920719559073873),(56,1135037413930541228),(59,86446239720617420114878486),(66,296760455348834553424294973785240661909526),(69,119310837670039),(72,96218677125259),(73,8338896709047800815755),(83,1117005965943611470),(85,12987084355170791555159),(86,16711950465),(87,927840491164467278),(89,130304208887976),(93,8634085150470546735193),(94,9298212941231439978587),(95,1982583),(98,37782510941179011878084630),(99,708186330525516752222712700947),(102,119309226336310),(103,19949416080169151672434694),(104,174242352255585656570465707583884746784785),(106,1294399),(107,7896044216647773003834),(109,138554707288193),(112,139100570378413),(113,1288072927291629590),(115,1414163272302936090),(116,12322906976431257542726),(117,85837127663793350608363532),(118,3122240455364105195389349438561857214248787978),(122,7637740263871517638790),(124,16913350825),(125,8633913992795529773222),(126,16644833463),(133,1414162721943142426),(137,113813212414094),(139,1089958531266961546),(140,136901748514989),(142,133053323509913),(143,2072808),(146,12765561280206010277919),(147,138555109597309),(149,4584314833370925262485765906178070),(150,4611951758295274070038),(153,9150436343705391923329),(155,10588962571449663012886),(158,71637488870292356540752070),(159,129208187363533),(162,1089984369185382415),(167,316948317427501617192095957034),(169,1026944424931451074),(176,117570471193471488694116358),(181,70730204164734479656075440),(182,9150548933144977547322),(183,1801474489188728862),(184,1825580289944514897476308764278790),(186,96768768655499),(190,1585335794821431325),(191,1751934893287653406),(192,98967926063134),(193,12322785372643577421855),(195,114363102224523),(196,138554170417353),(197,8412728724089973891266),(198,981886984019730567),(202,37782879876059936313393181),(204,1008923428546789520),(205,34397790624978191144923725589639323670),(210,1288063580369010710),(211,1288063580369010702),(212,1288063580368977934),(213,10551816850382935736334),(214,842273747377438859),(219,133051578458140),(237,1324083581899038726),(241,873790146729820294),(242,16644792503),(243,8043618171438351753274),(244,124804368777350),(246,14905419600110310195234),(247,7158160955549053804682),(248,7969961827574884720778),(250,16644497536),(255,12618117929806504124441),(259,1468216364308684806),(260,710609924673056132605642268686),(261,68915745429567472613580967),(263,1585335794821455960),(264,1288061931101593614),(265,9298276004824792498305),(267,113811198918791),(268,136905506955437),(269,38990809517446439962329105),(271,9150593984536695742522),(275,10552627581337849225230),(278,128104850071694),(279,9298212957179056849065),(281,981871590654828571),(282,75264303285685782591324343),(283,247607957310063223079140941863),(285,11142315338119512449038),(287,10994736874783114616842),(289,1049438779339628574),(290,32342123337929555341336607),(291,12765583798204147130397),(292,118209916428351),(293,8412670174545569169602),(296,9150431837357253959832),(297,12550783022),(298,5111746643766496111482519551737903),(299,12618009843414642122777),(300,1053944578930204810),(301,36573843402993666351112209),(303,1414190210337841178),(304,113812742217870),(305,175602318527068736271817242003670432923665),(306,133053592068264),(307,1117021362663121002),(311,16711655597),(312,16711811245),(314,71636972226331059042861204),(315,68917110614745661685809326),(317,16241868863),(319,47688650789385109689850340366119813142),(320,32342344752903832729690126),(321,8412692695292820635790),(322,1089956878240948315),(323,10551974491763392094230),(325,1121530463406293217),(329,16711868569),(331,3579082722151529324558),(341,136905506881717),(348,121510599082160),(354,12987084341976249262157),(355,1378133375302656018),(356,76171514141193877023252652),(357,1135035764528881872),(358,73449032767664997121982584),(360,33247194222517308153315342),(361,38689980154715519794274326),(362,12349530287),(363,56826413423925238221193362),(364,133056612057254),(369,511805950012342415712345062848172661473346),(370,517250467903357361828870051258463081267266),(371,9298280538114857812142),(372,12148170927),(373,1288059732078313497),(374,11437373169657520111647),(375,35665377961686688430506006),(376,136904768463029),(378,33247231138525652732526609),(380,1089984369185792081),(381,118761685901462),(384,8634013077484957196454),(386,11693407055853687609605208276125465695437935886367),(391,138555177189545),(392,1044959372726902990),(393,2914801762269296582678),(395,8633724803119682150415),(398,37783285790007848394539037),(399,309521584181288440346236616733),(405,16308903982),(406,136905506611381),(407,136904902926534),(408,6774948791664450684210395380006959),(410,11678236718),(411,103366241149081),(414,316948317427429539805841842190),(420,8043618171433854951451),(421,10551803352778528759833),(422,1585333595798102089),(423,827009236169488605247933964302),(424,1053962173397459034),(425,12987052816778924777545),(426,73148276912643758145372222),(427,33551270577037458050113562),(428,1135044011537080521),(429,71637267540893617756922050),(433,4564076983260720467598091026120718),(437,117270416639030957860732957),(438,1058448728581857422),(442,13355924648408021327914),(447,1292603468309823568),(449,316949223900415307494430392345),(450,10552501480541370179610),(451,1089990964980490333),(452,136905507012789),(454,222108395831336),(455,9298280516121806635180),(456,32947139672586426409041964),(457,10552519480646496935950),(462,80273610948675),(470,2040003),(471,9039999095636198351046),(473,264946977058585755172072538126),(474,1292583676697788442),(475,14832738480),(476,708169410360627974136431861807),(477,9039999095636198351055),(479,10551947470166701629457),(481,15369420974),(482,32947139636544433371283490),(485,272370990074094817166777073681),(487,2900067),(488,1135043455203942416),(490,8264843959346414444571),(493,15033917536),(494,968387730814910603),(495,124259243778183),(496,1053965471932342368),(498,16711876777),(503,309514329630174494103362068497),(505,3209985700644520189978),(506,16644497438),(508,136903225057464),(509,7018337719605312672548291732955167),(510,846786654278452288556441452559),(513,3247018808627060531226),(514,936862535571259531),(518,316941969865886791146456473629),(519,262466865186225998015146319882),(522,1292603468309790800),(524,123314123386405014953541657),(526,86447125308449252069998639),(527,37480722140563735033741346),(528,1053962173263995018),(532,123323789606410322788605997),(533,38689980154697927004340250),(535,128452353245149422426865676),(536,41875712484228386209494762579682639903),(539,136350113136668),(540,1135043460169998426),(542,122407429003680743806222365),(544,37783285790007848596078654),(552,8929251066199984422998),(554,4908922536241863274557060963229734),(556,12322920481182758551566),(557,16617236399593237087901235419493253126),(558,12322920480632667160590),(561,9335079445721964363952),(574,8265105217604838694970),(583,139103993200816),(584,316948317427501595750008479770),(589,2028404386284037923462673126735878),(590,316941969865886777400950497302),(591,1801489334609272850),(592,10588822942266880737311),(594,1026919682631073959),(596,4722897951059538599958),(598,38689980154698477364133914),(600,981902380739747986),(601,7969961827574884679814),(602,1103514964244193426),(606,12765628834750780792858),(609,7627107077052457967527538069012532),(610,16241361016),(618,74962034901242087692312619),(620,109416161992388192296722479),(622,102816686661805),(623,8412692696942423695502),(624,9150287690829337698363),(625,1094487969752801310),(627,12618104419557713788998),(628,9187505471139035340972),(629,12618104419557713788950),(630,12618104419557713690646),(631,12618104419007622332438),(632,316949224417027747441686331448),(647,16241401953),(649,12987084341976316370961),(654,8634071641874916573391),(657,8634058125027579117706),(658,8412692696941886718105),(660,13023932789179323826198),(661,292180448849430021604355809294),(662,8929156454867305488407),(664,9187505488733100589209),(665,113811266068615),(667,9298167937122211668057),(669,11745444009),(672,101167352119471),(674,1558296054712647754),(675,1558296054712647706),(676,1558296054712582170),(677,1558295504352788506),(679,138554170015913),(680,1008906383766847551),(681,1094493471136981199),(695,2454419179369444230807677804544018),(696,4381532833944430458716821853388814),(697,1134993976173797406),(698,8412710713539151020189),(699,136901815623856),(700,579426366358263278831215566986),(701,8412728729037172129949),(702,9335079445721964413122),(703,8707795544681401778328),(704,37782916796574629567627293),(705,9335079443521531822237),(706,264946977058585755173146320922),(707,316948317427434059349931573274),(710,1094495120471548054),(711,136355683680375),(713,1017922379652120710),(714,316945899096179477577526812686),(715,9150593952648576835612),(716,101166815223965),(717,14497276099),(718,1117021364273741935),(719,6937411064062484277705970576605191),(720,1135035762783256687),(721,1585337444088873040),(723,118207567044691),(725,963870386419859479),(726,32342123247851515010080785),(727,1585337444088905816),(728,1585337444088905808),(729,38689980154699574996549646),(736,10551974489564368805902),(738,16242262243),(739,51511925722978604010588103465673089062),(740,38689980154718820544217150),(741,1288061931101593622),(742,777499493317219479498776764447),(746,10551893428619366809617),(757,197919140020264),(762,316948317427298932117844934678),(763,16241877082),(766,63145347830456800525476948755438075930),(768,63145347830456800377835441619514777626),(769,316949224121776236378945110041),(770,1860057022767939646),(773,16241819825),(777,1135040153514647643),(780,316949224417054772337985437752),(785,12550537232),(787,1639370194860736556),(788,1945625415687979070),(791,124258102993071),(794,16241631328),(795,1891582220159533118),(799,1751961285056643118),(809,1873567821650051134),(810,1927611017178497086),(812,1909596618669015102),(814,8634058129426297249968),(815,38689980154699574996582422),(816,15771877406),(817,38690238400125353480118301),(819,6774859662702258768415709498835023),(820,4612172460518827057181),(821,38689980154718820275716158),(822,2596440616365539814190241200594973),(823,133053457227823),(824,38689980154718820544151614),(825,986406529854464205),(826,6774904225824438300009259652792334),(827,96218878656527),(828,2072825),(830,12483674158),(831,18136064199188363872485390),(832,316948317427456577347934183453),(833,316948317427429538156305965081),(837,1837534626651488310),(839,2596457947526274276961973910855711),(840,1292583126337929242),(844,1540295949585768470),(846,35665377961693285500264462),(847,9187541523577970483394),(848,1121526064151470256),(851,1008923974476701785),(853,316948317316695032166176964625),(867,871584748658467005222938746972),(869,3357676757270472679438),(872,7140032177226189380179675566579803),(885,117570471175457090184601610),(890,1562819447361486910),(894,1819525176280154208),(895,14351864145614343323654),(896,936862532081139847),(897,10551816859179364335633),(898,8744594457237787090983),(899,14315123789751604543522),(900,1292566082363932698),(901,15089733908562725388294),(902,15089887040847405711394),(903,6494019569317285339151),(904,3449143),(906,11878776878),(907,3547451),(908,1121529913650372809),(909,136904969683117),(910,133056612122735),(911,3350797),(912,3481873),(913,931001334194510002175217164313),(916,3449113),(917,3514649),(918,3547417),(919,1135035764528619696),(920,3416349),(921,8744810635517526139049),(922,3547421),(923,15827837887833084313622),(927,1843263),(929,10551947467966604615705),(930,129756265054353),(932,316948317353714637049302597674),(933,1026942225639629000),(934,1751925546499235846),(936,3285287),(938,3350827),(939,1053959972763656298),(940,1089956877838016539),(943,3547439),(944,3186995),(946,76171513956540244450173097),(947,13023932789179323924502),(948,2892087),(950,12765583798203610259485),(952,3547447),(953,8560307177528283750566),(954,1508776251833040958),(955,16711876761),(957,7674777888649905578151),(958,3187043),(959,3187015),(960,128104850079913),(962,1135043456143466526),(963,12765628834200420999194),(964,3318087),(965,3318097),(966,14942313105852063088706),(967,15052993570294320398402),(968,123314123386405015691821122),(970,133050705985670),(971,11745288327),(972,37783285790007847857668125),(973,117269494288329120636485649),(974,68917073743777161738289346),(976,3481935),(977,708174850121096000172169289742),(979,9150639005139001606187),(980,1116972981198831736),(981,30226318708694410943070226),(982,96218408689806),(983,1053922586415644778),(985,3383639),(987,3449175),(988,3514711),(990,3383643),(991,9298167939323516395550),(994,3514715),(996,1288077325875011610),(1001,8597119600882410184846),(1004,3394610777814538117142),(1006,127558450012336),(1009,3383659),(1010,3416427),(1012,3481963),(1015,316950432936960438506665271313),(1016,38689684907728950354436127),(1019,309520677191744295698539462687),(1021,272374313882111892612714848273),(1023,136904366022863),(1024,16711983320),(1025,1135035764528775371),(1026,9187442425692591358104),(1028,113811198918815),(1029,103367511405016790554042393),(1032,75264044828578176767950990),(1033,104576695564619044209549341),(1035,3416445),(1036,7637794315864011628690),(1044,1288079525166702606),(1045,1135026963334570077),(1046,119861331779735),(1067,1089994265327247447),(1100,75264303285685782591512770),(1110,981888633891168346),(1116,27808651491856696255627278),(1123,8634058129426297249996),(1129,981864992377716826),(1132,8634058125577939419334),(1134,3652752582862803386374),(1135,1135035764528775372),(1137,1135006073687965820),(1147,116009685147786),(1206,10551947481162623344671),(1209,109411771653779054783848495),(1237,1094495120471548102),(1238,1026942225639678146),(1239,113813010628689),(1240,8634058125027780444298),(1242,3383583),(1243,3449209),(1244,8264979067335235330075),(1245,127558516859049),(1246,8412566580757278351528),(1247,2892063),(1250,8412728726839155589314),(1251,1121530463540412625),(1257,972895730972352647),(1260,3547423),(1265,11585118260682304167978),(1266,1288077325875011598),(1268,136351656632407),(1269,136353804632183),(1270,963870386017198219),(1279,15570935984),(1280,118211527385238),(1282,118211795427475),(1284,16712040624),(1286,133052987965608),(1287,1053955574717079606),(1289,936862533759066254),(1290,819750799357239312),(1291,16711876791),(1292,3514721),(1293,3514703),(1295,2892123),(1297,3416379),(1299,114852675792881974466011165),(1301,1008886590141939808),(1303,118211460325578),(1307,3481903),(1309,100617059385486),(1317,2547999),(1318,1117005969500332110),(1319,963870386419589150),(1321,100617260753046),(1322,9150593984536427307062),(1323,2892119),(1324,3514655),(1327,932341891634380959),(1328,14315123807345938333762),(1330,1116992773750186014),(1331,15167774855),(1335,788217356300238987),(1337,14430003350),(1338,932341340804694166),(1339,1117015865104982112),(1340,12617973935),(1341,124806650757288),(1342,12282355854),(1343,1135044010999939241),(1344,3383631),(1347,3416411),(1349,118211460325518),(1350,138550344384558),(1351,1139547611231748312),(1352,129206576349355),(1355,139102181236912),(1356,13288988841),(1360,1053955573106466846),(1361,12550651934),(1362,1597606),(1366,842269899086766219),(1369,118761148981384),(1373,14564270256),(1374,118211392790675),(1375,1053965469784858720),(1376,1135030266030686301),(1377,13872496542762679066649),(1378,1116994424628682904),(1379,15570698349),(1381,113812742193233),(1382,1135037413930401964),(1385,85837127803408787347546131),(1386,1288079525166702614),(1387,11745411214),(1388,6369300612288459074867893543829551),(1389,936862535235526815),(1390,124259244040358),(1392,1135009373028163740),(1393,9298212975316300472413),(1396,87421510336535),(1397,9150593954294085918775),(1399,113813010899079),(1401,106692426492474327390945336),(1402,896331460222682781599624675343),(1403,873796744135131270),(1408,103915594293390),(1409,6863008549519725232191),(1413,8634058129426230091926),(1417,123709823844559),(1420,93697912764113224678694934),(1423,118211393175694),(1424,8412728729038447247554),(1425,124256626532487),(1427,936862535503962271),(1428,118211393175753),(1431,136904298848432),(1434,123708951314630),(1436,932356186829086879),(1437,1026944424327389378),(1438,9298280542513307254996),(1441,9298276025712023183453),(1445,11812020305),(1450,316948317316753594907674402878),(1451,309520677191744295698673778750),(1452,84629271881429188815798289),(1453,14027399334),(1458,16711811248),(1459,316948316947800696835816341526),(1460,12765709902292852490266),(1461,2028466291749516060052333485178886),(1464,68915929865478613935382674),(1466,8560266647881624453293),(1469,274852008530183857402108174353),(1471,292183168932524154519998906393),(1472,118211594543254),(1473,136905506881749),(1477,316945899096161463729109155910),(1478,86744781268205005653295126),(1479,36573216146140614382264334),(1480,316941969755170284161674199062),(1483,1053962174002225297),(1485,70730204160225930347012234),(1487,127558517186767),(1493,118761685926023),(1496,15033401440),(1502,29319808793404828972982298),(1503,842269899086880907),(1504,16711811247),(1505,130307229155533),(1507,307044494512725194975226642484),(1513,16712106200),(1520,15839133801),(1523,16711958694),(1524,1053944579802652841),(1525,139100771778736),(1526,128656685785135),(1527,8412683685340961161351),(1528,118761685926095),(1530,10551893428619366842385),(1533,123615100291544634567647238),(1538,60149798141751235873543760498569576482),(1539,986406529786888339),(1543,118211594018951),(1545,9039931538342447481026),(1548,1089956880120029277),(1550,133056612335814),(1551,118761684885575),(1553,8929206035155875692742),(1554,15168364745),(1558,262473514573395310948597170186),(1560,9298086833846011830353),(1563,1094492920843780243),(1574,1089990971088363721),(1575,118761684885527),(1577,1044959370579132584),(1580,1026938926433222798),(1581,9187505488733838868674),(1585,1135044011537137865),(1588,136904768684185),(1590,316948316947796189387226865689),(1597,133606435135689),(1599,837768498281513018),(1600,138554170351817),(1602,819750800968704143),(1603,936862533759131790),(1604,12617969311018801094687),(1605,13288915049),(1610,136903627759821),(1612,127557308981417),(1613,15570952337),(1614,1058460275534569670),(1615,1026937277300465858),(1617,70126110248358183530201282),(1618,15839396015),(1619,10551947485560669921311),(1620,1117015863091470423),(1622,8338896709048270700678),(1623,96218878656654),(1624,12214681654),(1628,932356186829086859),(1630,10551947471814895312910),(1632,7933032293586741485707),(1635,15772418144),(1636,68916594069876203125751947),(1638,15369437304),(1645,15369691343),(1650,29922832695026112912244742),(1652,12550865069),(1653,136901547172019),(1654,127557778923686),(1658,102266795712559),(1659,1089990967061094493),(1660,1012654900665982928595003260938),(1662,8412526042313250930856),(1664,8744810635517526139046),(1665,981886985562701887),(1666,1121530463204958380),(1668,1876144),(1670,7932924197298468274200),(1671,12416393279),(1673,16712106168),(1676,1135035764528513196),(1678,7158151948349799022735),(1682,133606434980006),(1683,8597119600882410184863),(1692,9150593986187641815192),(1693,7969961828123432771734),(1694,38884462646547525208063485972811603982),(1700,136904365695145),(1701,16711876792),(1702,1049440430218125464),(1704,138555109933185),(1705,9150422813659485626426),(1706,1008905284121591904),(1707,5829855740962542395422),(1710,1117015867252736089),(1714,96218677125262),(1716,133601266843678),(1717,1053941280395296874),(1720,981870484633411611),(1722,32342160285471893740576790),(1724,1121520564244431016),(1725,963853886832238615),(1726,810744701695393960),(1728,123315045737123898500644930),(1729,711654509138894875),(1730,932341891634380939),(1731,8560307163784455504039),(1732,70729023428980979902242951),(1734,1288108114348269599),(1739,1135044010999939243),(1741,136905506857049),(1742,71333449472324493882228888),(1746,932341891634151505),(1747,68917073743777711762563266),(1749,96768768688143),(1753,8412526041763293757582),(1755,9298140900131283918875),(1763,139102180999341),(1764,9298140877039728304144),(1766,309517351944682999927846182926),(1772,6863008500583537827867),(1776,128651182932074),(1779,124806650798248),(1780,1117012566570098778),(1785,1135044010999939244),(1789,1135043457754038391),(1792,9150422813660022513722),(1794,1116994974384054330),(1801,981883686357368922),(1804,9150512885652569923662),(1806,9150566947541339070491),(1811,9298275989428407902297),(1819,9298122867041077305433),(1821,6789212565475876470904)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404612 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18e031823d0099 0xf344d1893116d6 0x1ae42378473088a 0x1ce4131852b0d6a) (w 0x142c0848b8f01b6 0x22544ba8159197a 0x23844cd89a910ea 0xf440408001024e)) (q (w 0x7d437086e70872 0x73c0ea81e50016 0x61fa80fd03ae 0x1acc5b580631259) (w 0xf2c2cf856308e6 0x264c20383b30a16 0x267c4b8887111b6 0x1b8400586ad1096))) (q (q (w 0x1edc39c81590dc6 0x32f439e87a10e76 0x2e3c43740638dce 0x18c2a5840712de) (w 0x56465e8739150e 0x2242031c6e70016 0x1ab44bf41278d5a 0x794093806304c7)) (q (w 0x3f40eb81cf03aa 0x2031c00107ea 0x1abc03141278d5e 0x79413140638002) (w 0x16b402542638002 0x267c49682a10562 0x1ab4359864b1096 0x1b9c00083f503ae)))) (q (q (q (w 0x1e721e6c26301fa 0x10e6356894b0daa 0x252c0ac89c506c5 0x10e21b1c99f1122) (w 0x3f400083cd0c62 0x1ab44ca43cd80c6 0x122c35683628873 0x1b9c1fa81cf079a)) (q (w 0x18c21c826301fa 0x4357800b0002 0xf2c239843c80c7 0x98e0ac84070766) (w 0x1bf413181271341 0x265c449884d1302 0x1b8c3738063129a 0x73c0f285a50016))) (q (q (w 0x1b0c1fa80fd03ae 0x20da000c1f50002 0x1cc046808114fa 0x2c0eb83f50002) (w 0x1bdc498400181fa 0x129418c4063925e 0xccc3468ccd1c76 0x19e464040fd8002)) (q (w 0xa8468c41278002 0x4c445581e58626 0x1a9426881270a6a 0x2c50b85ed0296) (w 0x40400882010d7a 0x19e408c82c90636 0x4199868d199a 0xac41058a7883eb))))) (q (q (q (q (w 0xccc008868d199a 0x79445b420b8002 0xcd40fa803f0df2 0x49c26885350262) (w 0x285c2f6814b0d4a 0xb2418d81010416 0x4408c86bd0402 0xccc3468ccd0016)) (q (w 0xe3a008c0010cf2 0x19e4199811984de 0x254c093c0010aee 0xfa0f2c0010cf2) (w 0x250409341f58df2 0x3072093c1e503ea 0x17b450b832d0116 0xccc00584430636))) (q (q (w 0xadc15d80fd0002 0x2c16689888017 0xaec199868d198e 0x22e0008127056e) (w 0x1a3400582cd0a1d 0x415b82bb0666 0x1ad428741e5807e 0x49c045803f03ca)) (q (w 0xfc16a867c807f 0x4600083330022 0x17b400583ad0469 0x4199868d199a) (w 0xaec07e8ceb0022 0x2e0008333056e 0x15dc008c3ad0231 0x419986790016)))) (q (q (q (w 0x19ac03785c88003 0x38dc2ad88668017 0x136c2d185b10a12 0x1be579820e807f) (w 0x22e43381071215 0x3f634383270c31 0x247a08cc7811375 0x49e452895702d2)) (q (w 0xe4a0f2c1690f0d 0x69a0facd710e12 0x63a105c3930692 0x3c054418f80aa) (w 0x15cc45542358012 0xaee25d87aa84c7 0x1252164cd830959 0x156c2c242cd87e2))) (q (q (w 0x37a46fd8a4d04ce 0xc4e235827085ab 0xdd218cc1070189 0x63c0cf431b8f4e) (w 0x1dfc3ef404f809e 0xcb631d8490831f 0x22640148c130b79 0x17b4243813f0516)) (q (w 0x4fe67b89a68053 0x328a145c53118d1 0x122199c4cf135a 0x11c46c043358002) (w 0x34321a4c5af0b46 0x101459441318262 0x1e121b1c3d3193e 0xeec3ff438f815a)))))) (q (q (q (q (q (w 0x299419986a300c2 0x228c4578243149e 0xc042ed88d88487 0x18ec02582b1076e) (w 0x1802199c0d509c6 0x194c1648815150e 0xb2a164cd830c0a 0xb2427184870666)) (q (w 0x90c35c889f06d2 0x22a42aa80d5071e 0x21dc2be88b71642 0x445788a30af6) (w 0x90e45986b51ad2 0x1162165c6f50979 0x18e44474333880e 0x5646c18880871f))) (q (q (w 0xeee6b889230727 0x221a1dac3b50349 0x3764485438f871e 0x81c3bf87248797) (w 0x130416f803b01de 0x34c39481410286 0x142c0d48b8f0e76 0x7c394814285bf)) (q (w 0x1a740d482df0e76 0xc9c2858689020e 0x119c02c84b2803f 0x2d9216fc9d3145e) (w 0x92453c43cd8e2a 0x198c2f683d087a7 0x11ac325864d0c3a 0x1e8414d80730666)))) (q (q (q (w 0x12f402587c30562 0x6540af82310472 0x1b0c311883b0032 0xfd62b284070c72) (w 0x1016504843b16c9 0x116a21cc0f91bcd 0x104c125443d87da 0xbec1ec85250a36)) (q (w 0x11161488a90887f 0x12cc1ec841b1971 0x114e23a866a8837 0x378222bc02b0e01) (w 0x221a237c6fb0df2 0x2b444944738c72 0x120e37c86f7111a 0x5845fd84290e0d))) (q (q (w 0xc144f182ff0356 0x19643f4871713b2 0x1d7c14682050406 0x58631d838b0c52) (w 0x6ae09781290f51 0x2fa17fc6b7017d 0x70442643058d6a 0x1ef43e585b108ea)) (q (w 0x101c370855d0eda 0x37a434383051342 0x29da214c2fd05fe 0xac4009448b838a) (w 0x258c2148436891b 0x1db421b44298d0e 0x11ac2d887cb0f7a 0xf6458f846707fe))))) (q (q (q (q (w 0x2d0c6f486e10852 0x1a2402480bf0d5a 0x10a634382ff05fa 0x1a1c21486b9125d) (w 0x10a617e848b017e 0x26c0d58c370f51 0x1ab405f44378142 0x299c32d8c0e8923)) (q (w 0x1a2402480bf0852 0x2d0c2ca44b785fa 0x1cc24586e90dc2 0x10a421b8963080e) (w 0x26843448049017e 0xbfc6f48687060a 0x16ba245c2fd0922 0xf2422e8a810f96))) (q (q (w 0x15c4257850109fe 0x29dc0d587a91686 0x122c42681c3011e 0x1cc37486e1096e) (w 0x10a421b8963080e 0x26843448049017e 0xbfc6f48687060a 0x22d4047c2fd0922)) (q (w 0x286410741ab8d0e 0x140411c83750fd6 0x6e412a41c38b7e 0x1bb4158804b0386) (w 0x147c22180bf0d72 0x14fc17e86890092 0x70c15882e68387 0xcc454641c385fa)))) (q (q (q (w 0x30c42d187cb1502 0x263415e86e90dc2 0x14042fd84070386 0x2fc22186ad0a3e) (w 0x23c17e86890092 0xe2415b8d6a8387 0x1ad435681c301f2 0x70e05f808f0bda)) (q (w 0x3e41c482b71c25 0x1ad40e186b70d5a 0x70e05f808f0bda 0x17b407c8389015d) (w 0x316a057c6b50d5a 0x9561d68c9519b6 0x2574182c40518b5 0xc12057c3ad015e))) (q (q (w 0x95405781c31a12 0x2fc17e86890092 0x3092057c08f075a 0xeb420283c70ca2) (w 0xfc41d78c248387 0x10e212ac8df078e 0x17b435a8a8f0556 0xb9c15484a4860b)) (q (w 0x1ad411583050bc2 0x17b454782ab1a96 0x2f4c40081c31002 0x12404780af1706) (w 0x23e05f82fd0d12 0x2a3c1e3871904a9 0x101462d8b8317a6 0x2be2f683ad1a12))))))) (q (q (q (q (q (q (w 0x70e2528a7b17cd 0x1ab42e183890871 0x12405f80af0bda 0x1782115c2fd0d12) (w 0x2bc2f6822b1b0e 0xbf43448049017e 0x1a2402480af0562 0x2132115c0bf05fa)) (q (w 0x1adc6f482bd0ff6 0x95435a87a684ab 0xd1405f82fd0dd2 0x23c343822b116a) (w 0x956376804b0542 0x2e7c56e86450ef5 0xac412a42a987b2 0x1fbc0e78a7684ab))) (q (q (w 0x213435a89a10862 0x37a405f86ed0dc2 0x37ec0478687116a 0xfea182c22b05fa) (w 0x42a198c687039a 0x1cc181829b0462 0x276438b882915aa 0x2fc35a83310f8e)) (q (w 0xbf46f4816904aa 0x23c343822b116a 0x2fc3568303860a 0x73c16a8a76860b) (w 0x1e9c0ca88930dda 0xd1405f86b51342 0x1bb40258de902d2 0x1a1c4b1808f116a)))) (q (q (q (w 0x1ab411582fd1bf6 0x8ac05f8963060a 0xc45f742d58d0e 0xc1656e8cad190a) (w 0x121c08080c514ed 0x22d42338c5908d6 0x1a1c1158999011e 0xbf4344804907b2)) (q (w 0x29dc2dd865c8663 0x14043e5820f0d6a 0x27441484b3136a 0x1a24024833100e6) (w 0xbf46f4894f017e 0x8ac12a8687116a 0x44c1e34331811e 0xcc43568dfa875f))) (q (q (w 0x2e7c2f8830507be 0x8ac4cc80bf05aa 0xbf434480490d0e 0xc6a16ac0bf0d6e) (w 0x26842df83450606 0x37a434380bf0b86 0xbf411582d505fe 0x121c1078a768607)) (q (w 0x258c5f8865d0a02 0x26d43f287cb0606 0x1a2402486870e72 0xb5417f8de90b86) (w 0x2fc3568dfb04aa 0x1492181c22b05fa 0x13ec43985d713fe 0x253c080810709fe))))) (q (q (q (q (w 0xc0c0d2431b9332 0xbfc6f481690dda 0x22d412a82d50636 0x1a24024822b011e) (w 0x2fc32d868705fa 0x31ec3a5408f85aa 0xf6423082df0a3a 0x26b42a9422b80c2)) (q (w 0x186030822b193e 0x9562fc8c990d51 0x2e0216ac10715a9 0x7a425782ff8252) (w 0x173c26f80a10136 0xf6466d83ae8607 0xddc1bd80148637 0x7bc0d881ac802b))) (q (q (w 0x19f20d6c215154a 0x1af433a41ef99ea 0x110c378838b0106 0x11d42d887cb1502) (w 0x2b0401a81c1142a 0x1544373853f0372 0x7bc36180d5038a 0x40f782530002)) (q (w 0x7be1cb89bc8107 0x94e35a86bd04f5 0x636097818d0365 0x70413686771a79) (w 0x401a84430c92 0x24942ad85ed054e 0xcfc19c8b030e7e 0x94c000808301aa)))) (q (q (q (w 0x1cbc53c427b8032 0x94c04186c30562 0x160213dc5ed04f6 0xd7c49288811c02) (w 0xe6c0e281b9037a 0x96a153c0d50032 0x217432483270bd2 0x6f441d861d124a)) (q (w 0xac40e082a7038a 0x4480808301aa 0xa9e00c827b125e 0x79c41d8a190a25) (w 0x6e40e0880d124a 0x34642f48697038a 0x5b419086c30562 0xa9c1248d0f158a))) (q (q (w 0x6429f827b125e 0x35401a86ed0dce 0x5b612980830002 0x145412486a91341) (w 0x79e28089870176 0xd4204815d1779 0x268453f81ee82bb 0x2644190832714f2)) (q (w 0x7bc1e9427b8562 0x26840868a7f0092 0xac413d825b01da 0x7044c789911092) (w 0x36ca153c0d50002 0x1884672822d05b6 0x90430483751a32 0xac4684829b0462)))))) (q (q (q (q (q (w 0x94c04186f10d86 0xcc601a840702da 0x12f4039802502b6 0x57415380e90666) (w 0x94c04180350de2 0x3540e281b91582 0x1f5c396853f0d86 0x1f2c3f187bd1502)) (q (w 0x21221bdc16d041e 0x704129803507ea 0x2b4c198438b81aa 0xdac0748073004a) (w 0x5fc48789130cea 0x1cd454087e306f6 0x1bc410787d70f96 0x20c13c81a10886))) (q (q (w 0x7140dc8ac104a6 0x57429f86c301aa 0x401a838b08ea 0x3a460f854482ff) (w 0x7bc53c4331880e 0x26440f389a10bf2 0x142402482490662 0x71401a85010a2a)) (q (w 0x1f2c3de8a81037a 0x79e00086e70b62 0x1bfc383836b01d5 0x10bc0ad80250c4a) (w 0x19c5de8b8b052e 0x1bc40bf83b10802 0x1f5c39a87d102ba 0x11d40f386e70b62)))) (q (q (q (w 0x6e456080350716 0x94c0b6853f038a 0x3ae36180d50106 0x7740f0837511ad) (w 0xe7c074894482ff 0x1f8c0bf80eb03bb 0x11d42d887cb1502 0x94c01a86e70716)) (q (w 0x3540e281b91582 0x223a075c53f0d86 0x21e4441883101a2 0x2ba4191814281a3) (w 0x5540ad800502de 0xccc25e8073004a 0x68401a86f101d2 0x1cc408415b83d6))) (q (q (w 0x96c20089a1052e 0x264413d82a70562 0x87413c815b1226 0x3440ae803903d6) (w 0x1f5c39680190382 0x16c43e587bd1502 0x6e4560803508ea 0x1b9c29f80d5038a)) (q (w 0x1f2c54081dd0002 0x3ac23a85b103ce 0x1b9c00c80d10716 0x7041298083006a) (w 0x5b40e281b91582 0xf6c29f86c301aa 0x3ae06a816d038a 0xc8412486a7063d))))) (q (q (q (q (w 0x7bc4088a7910e6 0xa6c1208d19045a 0x214414082b100e6 0x21a4436886f105e) (w 0x94c04186ed01d6 0x6f40e081b9038a 0x3ae36180d502da 0xd0c33283f7138d)) (q (w 0x7cc26e86c9092a 0x346430e843b03f2 0x436186490c9a 0x16c43e688170562) (w 0x64068838b08ea 0x20c01a84430dce 0x2b040de81c104a6 0x3540b681c50372))) (q (q (w 0x3ac2f4853f0d86 0x2dd459e834281a3 0x6640fc81f309ba 0xac43268d190d72) (w 0x3ac2f480d11282 0x5b40e281c1037a 0x110c000808304a6 0x20e361803501aa)) (q (w 0x17142ef845f0599 0x90465780c10d72 0x19243268d190876 0x8d402a82d68183) (w 0x32bc0de802d0152 0x7e412083710532 0xcdc67e402d8002 0x3e402acd0903de)))) (q (q (q (w 0x152016c02d01a3 0x15653f834119d2 0x21fc52a831f122d 0x1c4455182ed121a) (w 0x1244f582270e76 0x80403982fb0d72 0x32bc190814902a2 0x412084dd0532)) (q (w 0x7240de80c10bd2 0xb406886c300aa 0x1454037402d8d86 0x1f2c38e860480ab) (w 0x1be04186c30da2 0x148a068c05510e1 0x3ae56e83d9052a 0x26240adc0d11349))) (q (q (w 0x1ae42c786c31aa2 0x7641b98a790642 0xb406085e90002 0x163c037415d8d86) (w 0x15e41ed80010d72 0x3046a8815d177e 0x17b401686c30a7e 0xf6a016c6c30182)) (q (w 0x354435c858f02b6 0x17a4684800109d2 0x304190802d03a2 0x7440008d4d0d86) (w 0xb636180c1005a 0xb453c80f903dd 0xb2a016cd090d86 0x1be4c3895907c2)))))))) (q (q (q (q (q (q (q (w 0xa6a060c327063d 0x4c027819f00a2 0x4fc165404f801e 0x1464bf80bf01b6) (w 0x56e20b8487164d 0x1e520aec17b0f29 0x17da0b7c09f0132 0x24b435989a70106)) (q (w 0x1aec4cf417b8032 0x267c31d85f482ff 0x143c3a1897f0d76 0x75c0e689891122) (w 0x1dbc03f8a591096 0x5ec05f83090d3a 0x6660008915020e 0x16ca0ecc50702f9))) (q (q (w 0xc9c4d241dd8cde 0xbac1938b8c83c3 0x18ec32a41e7820e 0x1af44d3899f0dee) (w 0x5ec05f8a590d66 0x212a0f5c9a511f6 0x5ec0f581d10e06 0x5642fb41eb91f6)) (q (w 0x7ae0f581c91122 0x7ae0f581bd1165 0x19e435e85c505cd 0x17da0f5c1eb0002) (w 0x734448421d8aba 0x448a8743046b 0x2fc31489d912fe 0x75c4c4424982f6)))) (q (q (q (w 0x2694193805504a7 0x267c31585ed134e 0x70445982490c76 0x326c15e87450bd2) (w 0x21c40008915017e 0x41c0ee424992fe 0x5ec05f81dd80fe 0x212c4388001122a)) (q (w 0x96e47d81eb0492 0x1af44b885c50ffd 0xd542e489a510ae 0x26240bd80bf0cde) (w 0x22cc0e28989043a 0x224447d81eb04b6 0x6e40ee88b2843b 0x24540bd80bf043a))) (q (q (w 0x92442588710002 0x269a0eec8fb03d6 0x1acc4d3421d8d5e 0x16ca12dc55b0493) (w 0x9ee31e8107011a 0x70417c825b0b61 0x9ec45981c51312 0x258431e86551432)) (q (w 0x5ec05f897f03ba 0x21c4000891511f6 0x18a20eec6bf03d6 0x5ec05f899f0c76) (w 0x96e35980da83d7 0x7760ee850f1312 0x126c4cf840b0099 0xa2403282a30d5e))))) (q (q (q (q (w 0x28dc1028203046e 0x1cf416182c105de 0x66403f81070e72 0x22cc20e8d831122) (w 0x7140e783271096 0x236c0ea887103ae 0x5ec05f89931292 0x25fc4968001122a)) (q (w 0x2b44d280db0dc6 0x107a0ccc50f1312 0xd944b9828d0406 0x1f9451b856306c2) (w 0x1ce439e83b303ea 0x57c11c896d011a 0x8de357899e83eb 0x6660ee819911f5))) (q (q (w 0x75c0e281cf0839 0xa062fd81eb13b2 0x13401d842308f5 0x126c05b80b90f16) (w 0x80c13e806503da 0xb041a38365040a 0x79c13f830b0586 0x1c8401489a5064e)) (q (w 0x1cec39e89610e22 0x41c03f86830e72 0x224420e8d8304f6 0x7140e788711166) (w 0x264c4a488db03aa 0x5ec05f894b132a 0x16944bf8001122a 0xa044cf892d1096)))) (q (q (q (w 0x75c47d81dd0332 0x21c419380d0809b 0x18ac4d289a703a2 0x1d142448b650bd2) (w 0x18ec4cf82bd1936 0x1960008915017e 0xcf432f80730a59 0x24540bd80bf00ca)) (q (w 0x23ec0b489610002 0x22cc02689890332 0x2de4bf81dd125a 0xfbc206801f0989) (w 0x448a885716fe 0x26240bd807f02d2 0x66a00fc871017e 0xf6435780b98c26))) (q (q (w 0x21c4083801f12e2 0x7ac4b08001122a 0x26240bd83bf13b2 0x1abc08080b8803f) (w 0x252c4ca83d9087e 0x97c1c840b982f6 0x108c282850305ca 0x2da410780c50156)) (q (w 0x5a44c989490ab6 0x2e44b88115043a 0x205c3e581eb003e 0x276431d8a23150e) (w 0xefc19e8739136a 0x22cc05b884b00fe 0x245447d817b017e 0x25fc0ee892d0002)))))) (q (q (q (q (q (w 0x258402689890332 0x23ec31d8236803f 0x15740dc8890816f 0x286433c89a50156) (w 0x2e60bd80bf0caa 0x2e2068c1bd10e1 0x26240cc897f016e 0x215a05bc01f009a)) (q (w 0x5ec05f8441037a 0x19ec68240b99312 0x282434f82b70c16 0xc3c2f68d790c1a) (w 0x66e000894b132a 0xf9c103818f0bd5 0x95c1858055040a 0x141c086832716b2))) (q (q (w 0x1ecc3eb87710e5a 0x3442ad80ab0f96 0x267c425819b134a 0x269c05c863b00ca) (w 0x23ec0bd80bf016e 0x6644bf8001122a 0x258400f804d1312 0x1eac0018c2c80cb)) (q (w 0x11dc23c85c90976 0x15743368681048e 0x6e40e088911096 0x2fc32a87c51326) (w 0xb0c3d5400382f6 0x11e419685c90976 0x1574340824708ee 0x704448884b02be)))) (q (q (q (w 0x448a89930372 0x5ec05f86550f8a 0x632001c97f0006 0x132417f40a18142) (w 0x92c04d81f10f2a 0x2846568617163e 0xc31d899f07b2 0x258400f806512e2)) (q (w 0x447d894b132a 0x26240cc81dd125a 0x70417c4003809a 0x6e44488681003f) (w 0x19605f863d0886 0x25fc0ee896d1259 0xc31e865514b2 0x5ec05f819911f6))) (q (q (w 0x28403288b28143 0x66402689890006 0x77449688fb12fe 0x13635889a68007) (w 0x70444882f90f32 0x110c0bd80bf0372 0x19600188fb0c7a 0x5ec05f81070b65)) (q (w 0x143c31e8001122a 0x72444840a1811a 0x21c432a8a590422 0x194459808d0142) (w 0x24b40bd80bf0a1e 0x19647d863d03ba 0x288c35d85cd0099 0x22cc44882110e72))))) (q (q (q (q (w 0x75c0e281cf028a 0x23ec22180651312 0x19600181dd125a 0x143c4c486b101b5) (w 0x6a44ec86bb03d6 0x23ec0bd810700fe 0x2360018001122a 0x1062050c6bb0005)) (q (w 0x22443cc831d08ee 0xa94151870d0372 0x278c4c9894911b6 0x262428786531446) (w 0x18ec05f817b038a 0x245400186b1134e 0x2844cf82390002 0x774496808d1166))) (q (q (w 0x95c4b840b791f6 0x8042f38add0792 0x18dc3db80b708aa 0x2fc0e289890a1e) (w 0x1714000891502f6 0x22cc050899f0c76 0x7740328961011a 0x1fa457a406591f6)) (q (w 0x94a046c6590b66 0xd2c11a40a18a1e 0x212a05bc001122a 0x7aa05cc0650382) (w 0x22cc05b89d90d76 0x19442580a10172 0xc0ee892d11f6 0x1940e8887080cb)))) (q (q (q (w 0x236c11c81608143 0x5fc05f89931292 0x23ec0de88b300fe 0x7744968001122a) (w 0x212c03288710006 0xe001804d0142 0xc28781d51311 0x38a001c06510e2)) (q (w 0x11c43c7404d820e 0x10642e4866b0aae 0x19632a8a19058a 0x25c420d812305f5) (w 0xc4a585010a0e 0x83c1e485288143 0xc05f897f1736 0x114c3d6884a816f))) (q (q (w 0x5ec05f89610e3a 0x215c40c850f0006 0x27c097803112e2 0x45c2d280030012) (w 0x2dc4d340098d7a 0x1af408086b30d7e 0x45c094897110ae 0x27e00487950b4a)) (q (w 0x25fc425855d036d 0x1c7435f85c908a6 0x25c442b809f12c2 0x1af400487950252) (w 0x16940bd80bf022e 0x24417c40098a1e 0xc0bd80bf0cd6 0x1af438e409f8a1e))))))) (q (q (q (q (q (q (w 0x27e001824d013e 0x361205bcd4b1349 0xc126809f0562 0x141c0a480b6813f) (w 0x6b4049897113da 0xc35e85c50a02 0x2de2ed88028127 0x24e0048093013d)) (q (w 0x1afc3388387134d 0x1c7404882f90d66 0x934287817b017e 0x1af404980030012) (w 0x246154813a8013 0x24e2e280031476 0x9346c285c50121 0x24003800f0006))) (q (q (w 0x3592048c0010d7a 0x1aac2d9884b00e6 0x2fc04889610e3a 0x22cc287810102f6) (w 0x267c001824d0012 0x9941ae40918d7a 0x8940188af7013f 0x554039829b053e)) (q (w 0x2fc4a5865f0b66 0x2e6080800302f6 0x2bdc29d80d9013d 0x2e438e82170f2a) (w 0x2e628780031296 0x17c410682ad0ee5 0xb6158802c81a3 0x13b403983c90a45)))) (q (q (q (w 0x1f2c4ec87b30352 0x38e28380ab0fae 0x17b45f3828f1a31 0x156c4b880e3134a) (w 0x269c35f897f01d6 0x5ec05f871d0d66 0x9042e2850f0202 0xc00488b30172)) (q (w 0x1ec42541238122 0x1eac42b8b6b038e 0xffc30f8b570976 0x264c46d8465011a) (w 0x11c039899f0b4a 0x1fdc1f4846b0b66 0x25fc0ac88910882 0x2fc287817b0cbe))) (q (q (w 0x2d545b582ba80f7 0x1ec4b08089058a 0x1fdc220855b07d2 0x267c4c988db12fe) (w 0x16cc02386050f96 0x2fc287817b0cbe 0x30c05c82310d7e 0x40409180910f2a)) (q (w 0x1e5c12480091166 0xa004c6bd0006 0x1754459407b891a 0x36145df884b12c2) (w 0xc126817b155a 0xc541868914811b 0x4040bd80bf057e 0xa7c112809f0402))))) (q (q (q (q (w 0x71445985b300e6 0x18a452c8771011a 0x4040bd80bf0caa 0x27b2046c003049a) (w 0x24c51d82a9037e 0x262438e8d85013a 0x3c35e85c50012 0x232048c003049a)) (q (w 0x262403d809104b6 0x2dc232407b8012 0xd7408c8264811b 0x2bdc35e85c50006) (w 0x1ec3ca80d91296 0x24e0a585388123 0x1c45668b130782 0xa541488be70c96))) (q (q (w 0x369a04fc189090e 0xf0421985ed0126 0x27c23284211006 0x1c7407584870312) (w 0x244c4894b132a 0x90403d86bd0b8a 0x1afc35980030122 0x13d42f685388127)) (q (w 0xf042198da70296 0x121c23284211006 0x252c4ca85231362 0x262435986bf00f6) (w 0x237204fc6bd0012 0xccc425807900fa 0x252446d846b0926 0xdd43a4861d194a)))) (q (q (q (w 0x267c001809f12c2 0x8c403d87950186 0x286c35f897f0122 0x24c32c87e90caa) (w 0x244c486b301b6 0x1e605f86bd02f6 0x1cc2d981b11165 0x1acc06d809300f2)) (q (w 0x2624080817b017e 0x1e5c00140098012 0xc9c18540098012 0x143c06d898880f3) (w 0x6ec0aa805080f7 0x1cc04088b30366 0x1464bf817b0666 0x22ca03ec5411229))) (q (q (w 0x5ec08081170352 0x1c740688a0c8123 0xc12782410b8a 0x26242b585b08127) (w 0x113c040884b03a6 0xd2c296887112c2 0x296450c85cb0422 0x12b407389150ef2)) (q (w 0xa6c14e8231042a 0x55c1b48003017e 0x224445989a700f6 0x27e00182b1125a) (w 0x4fa05bc2b10005 0x1d543fa40b98d76 0x19c2ff823f0c4e 0x65c367825d008a)))))) (q (q (q (q (q (w 0xc9c08380ec81b7 0x8f44d288710a02 0x267c59781d51626 0x15b42b580b91312) (w 0x25c42580db0aaa 0x9e44c9894911b6 0x1cec39488170e62 0x1ce451180e7016e)) (q (w 0x296432a836902ae 0x5ec05f807b0422 0x1cc00089150006 0x1fd2076c9a71122) (w 0x10b403486270e3e 0x1b3c06d825d008a 0x1c7431c80b9032e 0x1cc413c80ed12c2))) (q (q (w 0x1ce451180e7102e 0x19544d3836902ae 0x22cc039821114b2 0x5ec05f807b1122) (w 0x1a6496809f0006 0x56c243808d08cd 0x269c09f856b1312 0x23600180a51122)) (q (w 0x1dc450481e10615 0x16c433487d70c3a 0x1ec4d3817b017e 0x4040868450813f) (w 0x2654509846b013e 0xa741008001122a 0x21c404680030562 0x7140de829d1312)))) (q (q (q (w 0x294448892d0562 0x103a046c0690006 0x152412e804500ce 0x288c543819701ce) (w 0xac45f040458e62 0x2fc19385150d2e 0xe6468940678006 0x26dc03389a51412)) (q (w 0x187400f85b10f9e 0x15ac36686cf0cca 0x269200fc8911312 0xbe428a82b316ca) (w 0x28642d8817d08d6 0x85448a801f1036 0x26242b5800315ae 0xda40de88711122))) (q (q (w 0x142c40540679122 0x2e60e28068813f 0x6f448a801f10e1 0x16c43e688170002) (w 0x19c2b5809505f2 0x1a404680b91312 0x24b4001889106d2 0x1e5200fc07b134e)) (q (w 0x7a033c17702f2 0x265450681ef01c2 0x16ba034c3950006 0x262456185150d8a) (w 0x4744d28871039e 0x453c891509d2 0x39c1af83691122 0x26d451189b70f96))))) (q (q (q (q (w 0xc4ca87390e76 0x7a05cc6c300f6 0x69c45940ed839e 0xc0bd8073014a) (w 0x1b0c1a280ec822f 0x22cc5fa884a8233 0x5ec00f81b9039a 0x4be35d897e8247)) (q (w 0x5162d8813f8ab6 0x39c3bc8a590245 0x56e4b086c3068a 0x19544bf86bb0e39) (w 0x22cc52c88710632 0x2fc0dc81230392 0x1b0c03d834502f6 0xbe4000891512c2))) (q (q (w 0x56c1b48891039a 0x69208cc1191312 0x48e08b817b0a5a 0x41c504870505dd) (w 0x72419088710686 0x2e40fc81f30b32 0x2fc05281171166 0x24540018119068a)) (q (w 0x36720adc0b70002 0x7e42cc81c904da 0x6e445941618002 0x8340b080b90246) (w 0x4640ad829d0536 0x2dc00089150006 0x2e63618345003e 0x25c4438812118b1)))) (q (q (q (w 0x11ac2d185070a2a 0x48c14e88b31426 0xc4ca871d022e 0x448a8a1914b2) (w 0x19e44d286af0233 0x56e2438c868243 0xc357871d022e 0x296405b81211312)) (q (w 0x2e44d380e70ef2 0x2b6c09188b28243 0x1c7410a85db122a 0xc247864d0602) (w 0x25c41ee84b282c3 0xa6c4d285070a66 0xc4a581170cf2 0x4344b841778a02))) (q (q (w 0x1ac40da804e82f3 0x21c44b880f70966 0x19e44d285150a0e 0x26242c185a30a02) (w 0x121c2428c9f0a66 0x265423586af0e3a 0x171a027c0031296 0x47469388c70e22)) (q (w 0x1c7431882010e76 0xc0435881611b8e 0x2fc247864b0c9a 0xc84000891502f6) (w 0x16c207bc00314f2 0x2624235804f050a 0x13e357871d090e 0x21c41858b9f02f1))))))))) (q (q (q (q (q (q (q (q (w 0x1a5c0de82010bd2 0x45c0bb88b3053a 0x24540bd80bf0246 0x171453c83210002) (w 0x262408c876f101a 0x19e44d2871d090e 0x25fa08cc0030d5e 0x26d43e5804f0d62)) (q (w 0xac41af80f70232 0x269c1a280030242 0xf3c303404f8172 0x262207bc99f0c3a) (w 0x11ac2aa84630ce2 0x1df407b864b0dbe 0x1a4c26186650ffa 0x2654357811f0bd2))) (q (q (w 0x1fa431b89b71296 0x269405f817b0cb2 0x269c53c83210cf2 0xd7c16e80b70006) (w 0x2fc02784ad0856 0x8a407d40f78172 0x80407d411983e6 0xc84459810705de)) (q (w 0xcdc53c81c510e2 0xac405f8a0d06f2 0x48600089150006 0x48407081d51589) (w 0x2624357811f0232 0x143c00086790562 0x2e44d3834501ee 0x28443840b98006)))) (q (q (q (w 0x2e449640a18a2a 0x13e027892c81c3 0x141c4d2833b1a95 0x3de2d2850110ae) (w 0x47e13885ed0621 0x486234805f0a45 0x5cc4b881290ccd 0x6d40b7896110ae)) (q (w 0x1cc19e88b314be 0xc0bd80bf0536 0x586280850f0b4a 0xa6c52f8073044d) (w 0x4fc4d341738006 0x5ec05f86710d5e 0x5a405c413f8a1e 0x5840da82311166))) (q (q (w 0x1acc2ae892d1122 0x145443886b112fe 0x19ac32c87a1134a 0x143c0bd80bf0ce2) (w 0x135c13a41618cf2 0xf1c033872f1a32 0x2c8c2f68a0917a6 0x252c4ca8c63080a)) (q (w 0xc33585550a02 0x1e64448813f0b8a 0x5844d3855b12fe 0x143c0bd80bf0ce2) (w 0x14540e4887080cf 0x1e644488067134a 0x2fc3358161134e 0x19e05b850f02f6))))) (q (q (q (q (w 0x2dc09fc46b16c9 0x1454278416180ce 0xe6c19b832110e2 0x2fc3198a0d06f2) (w 0x2694287800302f6 0x19342f4864b02c2 0x5de033846b016e 0x7440e68c1906a9)) (q (w 0x5844d285a502f6 0x19c17c8177134e 0x5de2e0887082c3 0x1cc04a81d11166) (w 0xbe43268161045a 0x143c32a8a590006 0x2dc235817b017e 0x2560338001122a))) (q (q (w 0x149204bc097190d 0x176c23084b3086a 0x25fc35f892c82c3 0x22440ac821102f3) (w 0x1f4c08b80730392 0x1cc0bb80030c9a 0x193469388b30fa6 0x2dc0008915012a)) (q (w 0x195452c806708d6 0x143c001817b017e 0xc03987a280cf 0x14cc6038794812b) (w 0x1ac404641178006 0xd1405c815f12fe 0x22440018a5f0462 0x2efc0ae8a7482ef)))) (q (q (q (w 0x5da0aec0030012 0x14cc0ae892d0372 0x7a0aec0b70006 0x1c740dc81778d5e) (w 0x5fe0ae834500ce 0x5fc0c6c6bd1259 0x576033815d0e3a 0x17c10a8b1f0275)) (q (w 0x14cc0078175013a 0x52c0a38ab282ff 0x9a4135819f0aea 0x5fc3ca825901e2) (w 0x55c0b4889112fe 0x2654004892d0172 0x14cc0ae88b31296 0x8c403380030e3a))) (q (q (w 0x17bc242864e828f 0x5a40cf897f0aea 0x2e4134826d04d6 0x252c4ca892d04b2) (w 0x454071414b8462 0x3ac4d2855b12e2 0x269c6cb891512fe 0xb3c3598a530d7e)) (q (w 0x2fc078814b0126 0x574459850f02f6 0x14cc3ca81470b8a 0x38e00180670e3a) (w 0x5644b881150769 0xc0bd897f01d6 0x1c742e2815d1166 0x1d9c0ec40f180ce)))))) (q (q (q (q (q (w 0x45c4b8811501ee 0x125c2b589a501e2 0x3944d38d97122a 0xb3c07986b314a6) (w 0x57445980bf0126 0x1c742998795028e 0x38c448800300ce 0x24b40ab80b881e3)) (q (w 0x38c44880f101e7 0x38e118815d1166 0xf2429680f716cd 0x11ac234891512e2) (w 0x17c5b8821518b2 0x3c0ba809d030e 0x252c4ca814701c6 0x22cc2878003017e))) (q (q (w 0x38e033871d02ba 0x11ac234805b12e1 0x61c02f817f18b2 0xc05f8995013a) (w 0x1c740ae88b30a1e 0x14fc24f405b80ce 0x9403a8121000a 0x24540d480951912)) (q (w 0x1f2c31789d90f66 0x12e442583c90fae 0x327c2448c6d0b46 0x26544a488db08d6) (w 0xc0bd80bf1296 0x19c38e85c50a1e 0x160ae88b30212 0x19c38e8c870005)))) (q (q (q (w 0x178c3918914804b 0x1cec1e489b70c5e 0x1cc14a81a90a56 0x145b289a5004a) (w 0x5ec05f88570212 0x574459850f0b4a 0x16c3ca80c30b8a 0x19c38e853310e2)) (q (w 0x40409540058006 0x14044d28117122a 0x12cc3ff80eb0c5e 0x16c002897107b2) (w 0x5ec4a580e310e2 0x1c7429985c50a1e 0x42002c0670006 0xc9c4d2839b0cf2))) (q (q (w 0x1cec388830b0642 0x5ec05f81070b82 0x177a012c15d1166 0x16e5b285ed08be) (w 0x25c40b985070829 0x26542358c9f140a 0x23203ac50f1296 0x192c4de86d7002a)) (q (w 0x265417683210736 0x1c440ae88b30006 0x25c40b0864a802b 0x252c4ca873b002a) (w 0x245429987950402 0x197200ac003042a 0x89c0488971022e 0x1d4068815d002a))))) (q (q (q (q (w 0x21c42e2805b134a 0x1cc1008915004a 0x14cc6c287950536 0x1c740018299042a) (w 0x45409b401580ce 0x25c41e481730a0e 0x2fc00a8b9f0bbe 0x85448a815d1166)) (q (w 0xa6c02d89a50532 0x19c2e2871d0006 0x4ba002c005002b 0xdb4496802582d2) (w 0x5ec0d481a500e6 0x14001815d1166 0xdb4118804e80b7 0xc03981a30536))) (q (q (w 0x57445980670a1e 0x69c012818c809f 0x22cc0bd805b009e 0x2692012c00502ba) (w 0x156c05085b1027e 0x269c097850f041e 0x1f2c002804f8d5e 0x632012c025136a)) (q (w 0x25fc2ad835702d2 0x258435789a70d76 0x5744598067004a 0x1f2c0274005800a) (w 0x294c48a8123136a 0x14cc3ca80d901be 0x140aa80030026 0x83a012c15d1166)))) (q (q (q (w 0x24c4bf89a701ee 0x2e449681850d66 0x2af44b880150462 0x245409189b50f96) (w 0x1e5406c80df14a6 0x55400180130a66 0x940ae88b3000a 0x2da4097401580ce)) (q (w 0x113c0d38739150e 0x574459817b088e 0x1abc4d3800502aa 0x19c00a871d12c2) (w 0xdb411880e0804b 0x512027c0030536 0x1cc0d389b50f96 0x1abc4d38025009e))) (q (q (w 0x140aa80150e3a 0x22cc033850f02f6 0x3272002c0b702ba 0xe043ac401588fe) (w 0x26541188b710172 0x22ca012c0031296 0xa6c387816f0d96 0x37425a86df004a)) (q (w 0x13f427c8641092e 0x17140bd85df0bce 0x258420386b3125a 0x25fc357899f1626) (w 0x212c00189710d62 0x2dc23185bd0926 0x144c489951296 0x21c416a88b2804b))))))) (q (q (q (q (q (q (w 0x40ea81c5122a 0xf2407487a513b2 0x16f44b0846b004a 0x24b4357899f1626) (w 0x118c358897f0d66 0x252c0028989016e 0x16ec54b4025932a 0x252c4ca8025138a)) (q (w 0x2dc4b880051312 0xc84193807c804b 0x10d4517871d09e2 0x269432585e90c5a) (w 0x147c2dd887113fe 0x26542808521138a 0x2dc0bd80bf1296 0x144c4802500f6))) (q (q (w 0x3b2027c00312e2 0x144c480250d7a 0x1b04004805080b7 0x1e844cf80051312) (w 0x2fc0bd807b0cb2 0x14435f80ec80a3 0x124c425805b0e3a 0x2c4c2de896108d6)) (q (w 0x144c48025009e 0x13ec004801e809f 0x31341e3857b0996 0x13c0a983b70572) (w 0x144c4894b132a 0x2601280b712e2 0x7a012c0050c69 0x1af40bb401f86f2)))) (q (q (q (w 0x13e0028989039e 0x1a2021c0050085 0xe6c0f781cf003e 0x144c48003132a) (w 0x55c0ac8178803f 0x1440e7889080a3 0x83400f832105de 0x262400180bf0402)) (q (w 0x10c4598115000a 0x14600089150012 0xe43b1875103b5 0x50c42582c7004e) (w 0x142c0eb80d309da 0x269443882db03fe 0x13a408e8a0d068a 0x13c13c899504b2))) (q (q (w 0x5d414c80051312 0xc2417687b70e52 0x24544598115017e 0x1cc113873b0e22) (w 0x240008051053a 0xc00f817b0086 0x9c12080f2804f 0xa6411880431166)) (q (w 0x94448800300a2 0x13b41e48a98804b 0x7544d288710a16 0x144c480bf1a92) (w 0x22cc08a804f0b8a 0x89c39d87b7122a 0xc028829d00e6 0xe02180090002))))) (q (q (q (q (w 0xc00f83210049 0x8ec1954003816e 0xa8443786b910ba 0xc26f80730cba) (w 0x28bc20886290ebe 0x271443185170316 0x1601a886d10c2 0x21cc37b86ad10e9)) (q (w 0x12c158865c8013 0x1a1c00480050c76 0x1044001800110b6 0x21cc4e2886f145e) (w 0x218c0c580350a3e 0x1628b886d10c2 0x62c0028413145d 0x21b443089c510c6))) (q (q (w 0x1ad400140058a2e 0x21d404188668013 0x6442e86b30d7e 0x9635c8002803f) (w 0x2162013c6b70005 0xac4428885303ea 0x18c432581cf038a 0x2154000885b1676)) (q (w 0x21bc31c8517138a 0x9442e801f000a 0x1b0c01388670012 0x373201cc86d10c2) (w 0x20bc42888530102 0x7c0eb81cf038a 0x21bc002802710ce 0x1601c88750012)))) (q (q (q (w 0x346201cc22b0005 0x4158872f04a2 0x13e1de83628087 0x121c028c3d905bd) (w 0x1864d5806080b7 0x132c03081531845 0xe2030c5bd09f2 0x16f403083d71642)) (q (w 0xe6430800510da 0x18631c877501d1 0x216c4ec85d50261 0x18407486870f4a) (w 0x218c43786b710ce 0x7c35a81010dee 0x21cc27d84f90792 0x20bc0018b830946))) (q (q (w 0xe423584931676 0x2184436887500b6 0x1600186ad000a 0x7e040834f0ba9) (w 0x298201ccd250005 0x21ca02dc5570ab2 0x1be443a86fb0cf2 0x20e4040890680c3)) (q (w 0x186030886880cf 0x168a034c6ad0005 0x19e426a40758df6 0x11bc056898680f7) (w 0x1bdc034806a80fb 0x1f613c807d0f4e 0x268c37b80ad1341 0x11bc4c3807d0d66)))))) (q (q (q (q (q (w 0x249437c806a80fb 0x1f411c827900f6 0x254c37b894e80d7 0x7f40fb821280f7) (w 0x23605389648107 0x2466aa86f911c5 0x18a049c1070009 0x8e403580ad00d2)) (q (w 0x3e4099406b80fa 0x1ae012806a80fb 0x25643a86f710e5 0x242050cd5103aa) (w 0x261a053c37106de 0x1be448c40b788de 0x245a05cc001121a 0x41c05fc9190dee))) (q (q (w 0x2843c283d105ea 0x437181c5015a 0x1fc34e80be8187 0x1b843c283d10142) (w 0x2b40eb81c50002 0x2fe00080be81a3 0x34e49286f91261 0x354407c826f0121)) (q (w 0x3666a885ed05e2 0x17b417383890b89 0x354413c80df8002 0x38e2f68d5081c3) (w 0x2dc3718ac70c0d 0xf1c6cd84ec81d3 0x8042f28b5b0792 0x1dc43db830b01d7)))) (q (q (q (w 0x1843f687e7021a 0x1240de80e90642 0x19342df84050736 0xeb421c80af1a12) (w 0x1b9c370800305ce 0x354403582790002 0x38c07080d90172 0x386241889481b3)) (q (w 0x38e44a86f91119 0x1dc43db80eb05d9 0x20143f687e70642 0xa2c30380490b56) (w 0x1714202861d015e 0xf0c324864d0b7e 0xb9c1d680df0872 0x437186e10bda))) (q (q (w 0x354405c80d904c6 0x2de0358279016e 0x1f6056837100f9 0x19fa06cc0ad016d) (w 0x1e1403f8157020e 0x2840e2889301d3 0xd7c03586f7039e 0x36403183d1017e)) (q (w 0x2252075c0b700fa 0x73c05081c501d2 0xf440758063017e 0x2dc035807d01b2) (w 0x1f605b81d706be 0x1bdc4cd8c051345 0x77c03586e315b2 0x2d40c1808c81b3))))) (q (q (q (q (w 0x179c0a183050792 0x2f0c2e285010a72 0x2b341e080d90d72 0x20c13c80010c3a) (w 0xb4410082a50546 0x1f9451186e300d6 0x1e8439d87290e72 0x2fc08381a90e7a)) (q (w 0x2d6373878500fe 0xf2074c6b905b1 0x3a456c80d90dee 0x11ac10d84590792) (w 0x2d42bf864b011a 0x1cf451187e50f42 0xb440d482010e72 0x1fc08381df0312))) (q (q (w 0xa8c15280d105b6 0xf4405f83430f0a 0x7140618321158a 0x73c0eb80ad0142) (w 0x1b9c371839b03aa 0x1f405b806b0002 0x1bdc4d0403d81f2 0xaf4061407d9346)) (q (w 0x1ac05b803d0542 0xea459a8934807b 0x1a401e406b874e 0xe6c0ea8342807b) (w 0x2401e407f8002 0x2861b7839a807b 0x254a041c1fb0105 0x98a05ac9410df2)))) (q (q (q (w 0xce404840b7837a 0x24c6bd40c3867e 0x1b9c01e87148127 0x464399864881a3) (w 0x2b840048be881b3 0xf40258d51039e 0x10a074c0690dce 0xf402581d50d7a)) (q (w 0x1a46a880e90dce 0x56c04640e98be2 0xac46a880730102 0x1b9c01e804b00d2) (w 0x1241ad8a2e8103 0x1d4c3c482070a56 0x88401d803703b6 0x1ec00085010286))) (q (q (w 0x121c39480950106 0x6840e7808d0afe 0xc2c01e804b0562 0x2040d4873b0e22) (w 0x354404981d707a2 0x1b9c3708069017e 0x16f42228070806f 0xc2c1008299006e)) (q (w 0x6a439d87110dc2 0x24c0eb83d10102 0x6840e7857f017e 0x35443ee84870fa6) (w 0x1b9c01e804b0562 0x2cd201bc069011a 0x1ad42ed8acd086a 0x39c00182310532)))))))) (q (q (w 0x224c497835f02ae 0xc841938a790142 0x288c04a81f9006e 0xf4404081a90e72) (w 0x1f7405f809303ae 0xac40d081cf0afe 0x234373803d0096 0x1fa01bc0691aa2)) (w 0xdc01dc21304e6 0x12c158808d0afe 0x68407486e7007a 0xde0348d51039e))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,183),(1,242),(2,123709487775768),(4,235),(5,41874860429884020550019996056736694334),(8,1135044007980105904),(9,96768768565387),(10,1058469621383405766),(12,516155),(15,55501070128021962864207786376295604241),(18,187),(19,219),(20,9187537019979215528130),(22,8634085135628683419739),(26,639039),(27,1116976279129276447),(28,15772205222),(29,623996741945417865380335255681),(30,1056815),(31,871585958027008468822969213008),(32,136354475204704),(33,9298276034515633037464),(34,567608602161276519391595796364699631829009),(36,14362787926),(37,11677450286),(38,10551893424772149927961),(39,8412683685344384139403),(40,972895730972352706),(41,711652309847171095),(42,2596457950851595102705594602553369),(45,117269494288334069109948482),(48,123155503915032),(49,1135043458022514746),(50,555362092856500841292458282514893916061721),(51,7600878292668978028559),(52,253),(53,15101091918),(54,708172432675303145588157923375),(55,38884462646529993422279659632841965594),(58,1585333595798175824),(59,86446239720617420114878486),(60,767559398716689967781463138326),(62,1135043461243740266),(63,9150598473842270011560),(64,1116963628168388623),(66,296760455348834553424294973785240661909526),(69,8043600154838469697559),(71,7986438199),(72,9298167918433735606401),(73,1013393482733314071),(74,1135043455740813336),(75,936862533759131793),(79,103367622220589221632466969),(83,9298167923382544564353),(85,12987084355170791555159),(86,16711950465),(87,136905506873520),(89,130304208887976),(90,138553499082881),(91,1135030261668388894),(92,138553498542134),(93,8634085150470546735193),(94,9298212941231439978587),(95,138555109154870),(96,2535600817613114903316370297167897),(97,9298280532614548127873),(98,37782510941179011878084630),(99,708186330525516752222712700947),(102,119309226336310),(103,19949416080169151672434694),(104,1450113),(105,1135030263882981434),(106,1294399),(107,7896044216647773003834),(108,1053944579198673065),(109,4237528169759824091595887519643173113796182033),(111,1135044010999980206),(112,138548935139356),(113,1135030261869715484),(115,1414163272302936090),(116,16644382849),(122,7637740263871517638790),(124,16913350825),(125,8633913992795529773222),(126,316949224343240762349010214937),(133,1414162721943142426),(137,113813212414094),(143,1121520566392176813),(144,8634058125027579355278),(146,12765561280206010277919),(147,8043708259925788049435),(149,4584314833370925262485765906178070),(150,4611951758295274070038),(158,71637488870292356540752070),(159,16711549009),(167,316948317427501617192095957034),(181,70730204164734479656075440),(182,102262970736703),(184,1825580289944514897476308764278790),(186,96768768655499),(190,1585335794821431325),(192,98967926063134),(202,37782879876059936313393181),(210,1288063580369010710),(211,1288063580369010702),(212,1288063580368977934),(213,136347428249630),(225,1121521663621824680),(241,873790146729820294),(242,104576031409769848825667615),(244,124804368777350),(247,1026924631440089256),(248,7969961827574884720778),(260,710609924673056132605642268686),(261,86446239720617420114878478),(263,1585335794821455960),(264,1288061931101593614),(268,136905506955437),(269,38990809517446439962329105),(271,9150593984536695742522),(279,9298212957179056849065),(281,981871590654828571),(289,1013431425616298014),(290,32342123337929555341336607),(291,12765583798204147130397),(298,136903694876841),(299,12618009843414642122777),(300,1053944578930204810),(303,1414190210337841178),(304,113812742217870),(305,1135030262003933214),(307,1117021362663121002),(312,16711811245),(315,68917110614745661685809326),(319,47688650789385109689850340366119813142),(321,8412692695292820635790),(323,10551974491763392094230),(325,9187523509178924023961),(329,16711868569),(341,136905506881717),(354,12987084341976249262157),(355,1378133375302656018),(356,1761971228151061419728731993964924503232839739),(361,38689980154715519794274326),(362,10551947470167238500377),(367,7969961828125513400514),(369,511805950012342415712345062848172661473346),(371,9298280538114857812142),(372,12148170927),(374,11437373169657520111647),(375,35665377961686688430506006),(381,118761685901462),(384,8634013077484957196454),(385,73450619340797517367992479),(393,16711524433),(395,8633724803119682150415),(397,7933054828628986577038),(398,37783285790007848394539037),(399,309521584181288440346236616733),(407,136904902926534),(410,1753174),(411,103366241149081),(414,316948317427429539805841842190),(420,8276094666767776804783863443873858),(422,1585333595798102089),(424,1053962173397459034),(425,12987052816778924777545),(427,33551270577037458050113562),(428,1135044011537080521),(447,1292603468309823568),(449,316949223900415307494430392345),(450,10552501480541370179610),(452,136905507012789),(454,222108395831336),(455,1053955572972249116),(457,6862900449929091866651),(462,80273610948675),(470,2040003),(473,264946977058585755172072538126),(476,708169410360627974136431861807),(477,8043618172539943247899),(482,32947139636544433371283490),(485,8043618185727237677083),(486,136903156809774),(488,1135043455203942416),(490,8264843959346414444571),(496,1053965471932342368),(498,16711876777),(503,309514329630174494103362068497),(505,3209985700644520189978),(508,136903225057464),(509,7018337719605312672548291732955167),(510,846786654278452288556441452559),(513,3247018808627060531226),(514,16711786672),(518,316941969865886791146456473629),(528,1053962173263995018),(540,1135035764193001649),(542,136128400686889749762659555718424179056646),(544,37783285790007848596078654),(553,316948317427456575698599657489),(555,114363102060679),(557,16617236399593237087901235419493253126),(558,12322920480632667160590),(569,927827292595249180),(574,8265105217604838694970),(590,316941969865886777400950497302),(592,10588822942266880737311),(596,4722897951059538599958),(598,38689980154698477364133914),(600,981902380739747986),(606,12765628834750780792858),(620,109416161992388192296722479),(622,102816686661805),(624,9150287690829337698363),(627,12618104419557713788998),(628,9187505471139035340972),(629,12618104419557713788950),(630,12618104419557713690646),(631,12618104419007622332438),(632,316949224417027747441686331448),(658,8412692696941886718105),(661,292180448849430021604355809294),(665,113811266068615),(667,9298167937122211668057),(675,1558296054712647706),(676,1558296054712582170),(679,138554170015913),(695,2454419179369444230807677804544018),(707,316948317427434059349931573274),(710,1094495120471548054),(713,1017922379652120710),(715,9150593952648576835612),(716,101166815223965),(717,14497276099),(718,1117021364273741935),(720,1135035762783256687),(721,1585337444088873040),(723,118207567044691),(725,963870386419859479),(727,1585337444088905816),(728,1585337444088905808),(729,38689980154699574996549646),(736,10551974489564368805902),(740,38689980154718820544217150),(741,1288061931101593622),(746,10551893428619366809617),(766,63145347830456800525476948755438075930),(768,63145347830456800377835441619514777626),(769,316949224121776236378945110041),(770,1860057022767939646),(788,1945625415687979070),(795,1891582220159533118),(799,1751961285056643118),(809,1873567821650051134),(810,1927611017178497086),(814,8634058129426297249968),(815,38689980154699574996582422),(816,15771877406),(820,4612172460518827057181),(821,38689980154718820275716158),(824,38689980154718820544151614),(825,986406529854464205),(828,2072825),(830,12483674158),(831,18136064199188363872485390),(837,1837534626651488310),(839,2596457947526274276961973910855711),(840,1292583126337929242),(844,1540295949585768470),(846,35665377961693285500264462),(848,1121526064151470256),(867,871584748658467005222938746972),(869,3357676757270472679438),(885,117570471175457090184601610),(900,1292566082363932698),(901,15089733908562725388294),(904,3449143),(907,3547451),(909,136904969683117),(917,3514649),(918,3547417),(919,1135035764528619696),(920,3416349),(923,15827837887833084313622),(934,1751925546499235846),(939,1053959972763656298),(944,3186995),(946,76171513956540244450173097),(948,2892087),(950,12765583798203610259485),(952,3547447),(955,16711876761),(962,1135043456143466526),(966,14942313105852063088706),(967,15052993570294320398402),(968,123314123386405015691821122),(972,37783285790007847857668125),(973,117269494288329120636485649),(983,1053922586415644778),(985,3383639),(987,3449175),(988,3514711),(990,3383643),(991,9298167939323516395550),(994,3514715),(996,1288077325875011610),(1004,3394610777814538117142),(1006,127558450012336),(1010,3416427),(1015,316950432936960438506665271313),(1016,38689684907728950354436127),(1026,9187442425692591358104),(1028,113811198918815),(1033,104576695564619044209549341),(1035,3416445),(1044,1288079525166702606),(1045,1135026963334570077),(1046,119861331779735),(1110,981888633891168346),(1116,27808651491856696255627278),(1129,981864992377716826),(1147,116009685147786),(1239,113813010628689),(1242,3383583),(1243,3449209),(1244,8264979067335235330075),(1247,2892063),(1250,8412728726839155589314),(1260,3547423),(1266,1288077325875011598),(1268,136351656632407),(1269,136353804632183),(1270,963870386017198219),(1280,118211527385238),(1284,16712040624),(1287,1053955574717079606),(1292,3514721),(1293,3514703),(1295,2892123),(1297,3416379),(1299,114852675792881974466011165),(1301,1008886590141939808),(1303,118211460325578),(1317,2547999),(1322,9150593984536427307062),(1323,2892119),(1324,3514655),(1327,932341891634380959),(1328,14315123807345938333762),(1331,15167774855),(1335,788217356300238987),(1337,14430003350),(1339,1117015865104982112),(1340,12617973935),(1343,1135044010999939241),(1347,3416411),(1349,118211460325518),(1360,1053955573106466846),(1373,14564270256),(1375,1053965469784858720),(1376,1135030266030686301),(1377,13872496542762679066649),(1378,1116994424628682904),(1381,113812742193233),(1386,1288079525166702614),(1387,11745411214),(1390,124259244040358),(1393,9298212975316300472413),(1396,87421510336535),(1397,9150593954294085918775),(1399,113813010899079),(1408,103915594293390),(1413,8634058129426230091926),(1417,123709823844559),(1420,93697912764113224678694934),(1423,118211393175694),(1427,936862535503962271),(1431,136904298848432),(1434,123708951314630),(1436,932356186829086879),(1441,9298276025712023183453),(1445,11812020305),(1450,316948317316753594907674402878),(1453,14027399334),(1458,16711811248),(1459,316948316947800696835816341526),(1460,12765709902292852490266),(1469,274852008530183857402108174353),(1471,292183168932524154519998906393),(1472,118211594543254),(1473,136905506881749),(1480,316941969755170284161674199062),(1483,1053962174002225297),(1485,70730204160225930347012234),(1493,118761685926023),(1496,15033401440),(1504,16711811247),(1507,307044494512725194975226642484),(1513,16712106200),(1524,1053944579802652841),(1525,139100771778736),(1526,128656685785135),(1527,8412683685340961161351),(1528,118761685926095),(1533,123615100291544634567647238),(1539,986406529786888339),(1575,118761684885527),(1577,1044959370579132584),(1580,1026938926433222798),(1581,9187505488733838868674),(1590,316948316947796189387226865689),(1599,837768498281513018),(1600,138554170351817),(1603,936862533759131790),(1605,13288915049),(1610,136903627759821),(1613,15570952337),(1615,1026937277300465858),(1619,10551947485560669921311),(1620,1117015863091470423),(1623,96218878656654),(1624,12214681654),(1628,932356186829086859),(1632,7933032293586741485707),(1636,68916594069876203125751947),(1654,127557778923686),(1660,1012654900665982928595003260938),(1664,8744810635517526139046),(1665,981886985562701887),(1668,1876144),(1678,7158151948349799022735),(1682,133606434980006),(1692,9150593986187641815192),(1693,7969961828123432771734),(1704,138555109933185),(1705,9150422813659485626426),(1706,1008905284121591904),(1707,5829855740962542395422),(1710,1117015867252736089),(1714,96218677125262),(1717,1053941280395296874),(1722,32342160285471893740576790),(1726,810744701695393960),(1732,70729023428980979902242951),(1734,1288108114348269599),(1739,1135044010999939243),(1746,932341891634151505),(1749,96768768688143),(1755,9298140900131283918875),(1764,9298140877039728304144),(1766,309517351944682999927846182926),(1776,128651182932074),(1785,1135044010999939244),(1789,1135043457754038391),(1794,1116994974384054330),(1804,9150512885652569923662),(1806,9150566947541339070491),(1811,9298275989428407902297)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404612 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a4158803b1aa1 0x3a4373803d0096 0x1ad435b83fa8077 0x80418583270006) (w 0xac437080718532 0x73c04a803d0096 0x1cec3888739150e 0x75c1e880810352)) (q (w 0x1a405f8d510126 0x38203dc0370dce 0x2040e7867f02ae 0x354404981d707a2) (w 0x1c2041c069017e 0xdbc03180830462 0x12c15886e106be 0x2a1c0e78095007a))) (q (q (w 0x6a439d87110e72 0x24c0eb83d10102 0x1b9c03480bf1aa2 0x183c2f34071806e) (w 0x2a401782991a02 0x68401b844302ea 0xc841858201053a 0x1c4401d807114f2)) (q (w 0xf4404081a90e76 0x2fc6a8809303ae 0x12c03482b10dc2 0x299a017c6e7007a) (w 0x93c03e86070b7e 0x5d411880a9005e 0xc2c1008299053a 0xec0388a790642)))) (q (q (q (w 0xac437186e10c3a 0x1f940d0803d0096 0x6a439d87110e72 0x24c0eb83d10102) (w 0x1b9c03480bf1aa2 0x962017c0370886 0x80400181751a4a 0x29e40fc83210616)) (q (w 0x18c041835f00fe 0x1c443708231004a 0x3a404081a90e76 0x192c235821b0792) (w 0xf402582b1005e 0x24c0eb83d10dce 0xdc03480bf1aa2 0x1a46a881d500f6))) (q (q (w 0xbc0e28784805f 0x2da017c0691aa2 0x47a01bc06903aa 0x280435180c30ca2) (w 0x12541ac8abb07f2 0x1a42f6840516ca 0x7040d88a5f005e 0x34414d80ad04c6)) (q (w 0x1a4373803d0096 0x441cd403b805e 0x1cec388830b0642 0xa2c03081070352) (w 0xbc37085ed080a 0xa641008d090076 0x12c158829b00e6 0x2d405c86e7007a))))) (q (q (q (q (w 0xee01780ad00d2 0xec158826d1411 0xbc373803d0096 0xaac1f2809080c3) (w 0x18e01780ad00d2 0xa038c765014d 0x1c2030c06100c6 0x12c158803b00d2)) (q (w 0xbc05686e7007a 0x9b43508a7880c7 0x1b9c01e804b04d2 0x186030803b005e) (w 0x2d403080c31009 0x1c60178069015a 0x172a01bc1a1006e 0x18c06981570e12))) (q (q (w 0x4541cd80e306be 0x2e413180c30392 0xdc056806100e2 0xec118802f00d2) (w 0xde06880010092 0x12c01b82b1015d 0xc01786e7007a 0x9c415581c2805f)) (q (w 0x1ecc1fe89e4806f 0x4543eb87cb13b2 0x2a1c40b85fc8077 0x5b4498403d805e) (w 0x1752030c0191a06 0x18e017847506fe 0xa038cd571169 0xbc2d1407b8956)))) (q (q (q (w 0x1fe01785ae80fb 0x1a5a040c02f0d29 0x128c0014083805e 0x2462538002811b) (w 0x1b3a04ac4af0005 0xbc2d840a1805e 0x2a601785b2814f 0x1722056c02f16cd)) (q (w 0xbc30140b5805e 0x2e60178b90816f 0xa05fc02f0fe1 0xbc30240c39706) (w 0x34e017862881a3 0x194a070c02f0c6d 0xbc32a40e3805e 0x3ae0178b5481d3))) (q (q (w 0x31b2076c02f0cbd 0xbc33540f1805e 0x3de01782e281e7 0xe0a084c02f0ce1) (w 0xbc13f4117805e 0x47601786008233 0x127208fc02f0819 0xbc2544123805e)) (q (w 0x4c601784ac825f 0x13c2099c02f0d8d 0xbc5134137805e 0x51e01782d2828b) (w 0x4aa0a5c2ab0005 0xbc2c3412b805e 0x216017808482a7 0xa0aac02f0589)))))) (q (q (q (q (q (w 0xbc0a741598712 0x2ae01780aa829f 0xfa0adc02f0d1d 0x864001403f805e) (w 0x2e017800a82bb 0xb220b0c02f0fdd 0xbc07e416d805e 0x5be017833c81fb)) (q (w 0xa0b9c02f0691 0xbc03741778606 0x196017806480df 0xa02ac02f00a9) (w 0xbc06d41798b1a 0x2be057800281b7 0xa017c02f08a5 0x29462c4003806e))) (q (q (w 0xac40088a78806f 0x7cc11740118cf2 0x67417b80fe82f7 0x13ec072814d09a6) (w 0x47407340ff812a 0x4760af856506d2 0x2c7c07a805f14bd 0x18e449540f5814a)) (q (w 0x141c4c0414d923e 0x18ec025417f92ee 0x91c44941838de2 0x75404941859316) (w 0x61e0398aca8127 0x16aa0c4c0691231 0x38120c5c10105f6 0x15741c7418d811e)))) (q (q (q (w 0x47c44f418f86a2 0x2204491892508fa 0x26020cbc2fd0092 0xf544bb4185830a) (w 0x1d652b80748333 0x262a0cdca1f014d 0x1594239419d9686 0x16720cfc5a1017a)) (q (w 0x68e3788bed079a 0x6b63de88170239 0x173c68482b118a5 0x6ce00085d103ee) (w 0x13e0d9804f1991 0x6de56a81690d21 0x44c5ad8091078d 0x6cc01583ab08ae))) (q (q (w 0x6fe39b80e88377 0x71e0258183062d 0x13aa0e9c5371351 0x26844c3850700ea) (w 0xcc01881ba83b3 0x6ee00080dd0276 0xcc003842108d1 0xcc01880390056)) (q (w 0x12c41e080010276 0xe209dc0dd0376 0x2d6c18d40318062 0x13cc16f88f703e2) (w 0x13a01cc3ab09ee 0xeac09d84f7011a 0x20ec0928842809f 0x6cc64f84568377))))) (q (q (q (q (w 0x234027803883b7 0x13e0e280398276 0x4ee1e084110961 0x409c80330061) (w 0x2440ed403181ba 0x27b409d80310842 0x406e83ab0272 0x2460c2892e8063)) (q (w 0xeac0d88c9f08cd 0xc40d984f70072 0xe40de8031011a 0x11a401585928063) (w 0x13bc024408d8002 0x125c08083c909ee 0x76404d89ae8277 0x30e0c180c30f5e))) (q (q (w 0x6642a380691581 0x2b20c2c977124a 0x9404881850a0e 0x2c9c2358bd3036a) (w 0x110c01a81bf0186 0x13c01c84970202 0x1241e4882d0062 0x9c25884cd0272)) (q (w 0x2a1c01984f701ba 0xce000813b0f6a 0x240198bd313d1 0x13dc02484b1099a) (w 0x9c416800101ba 0xac04d81e88067 0x2ce406e808d08d2 0xae01c80310066)))) (q (q (q (w 0x242c48080c51231 0x4d2018c89d121a 0x1e00080070392 0x2712019c1b30a49) (w 0x6cc14140358366 0x13e0d98c5a8073 0x3162046c1b317dd 0x6cc64f40918366)) (q (w 0x30e0d984e88137 0xa2a06ec1b304ed 0x6cc014413b8366 0x6160d981c28053) (w 0xa0dac1b303dd 0x6cc01b40038366 0x6ce0138976806f 0x205438b81bf823a))) (q (q (w 0x3a406880d30f8a 0x66601381988387 0x22340ecc1bf1761 0x1f1440a87170372) (w 0x2afc07480d101a6 0x23c00c89870562 0x76e4928001121a 0x261a03cc10d00f1)) (q (w 0x205407487c503b2 0x2afc069871701a2 0x4486808f0032 0x7640dc888c83b3) (w 0x23c00c81c283b3 0x297a0e1c001121a 0x26340e183e11b2e 0x44c38069158a))))))) (q (q (q (q (q (q (w 0x330409c41dd83b2 0x3624007801314de 0x29452f829d04b2 0x15c5748b188273) (w 0x77e12c801302ea 0x1e407280950091 0x80468e81b1035e 0x1c440ef82990536)) (q (w 0x262c09c83e101c2 0x35f406182e905e6 0x2fa40de886903ba 0x23c00c89410642) (w 0x6e44468001121a 0x3960ed892503b2 0x43415f80ff0091 0x23c00c830b060e))) (q (q (w 0x2bac33c8df281ff 0x28ac070871101fe 0xf8404c81b1035e 0x297c14d82011b12) (w 0x243404780190532 0x6f4434839b0002 0x24940ed81d901ca 0x3fe33c8d968133)) (q (w 0x1dac511819901cd 0x80407f8aeb0616 0x4c0ba805715d2 0x6404c823104b2) (w 0x6e4000890d011e 0xe6c1af892503b2 0x70a009c1db01ca 0x9a44c68a5f07c2)))) (q (q (q (w 0x3941cd801306fa 0x76c0ec81b9111a 0x1acc009c925130e 0xb435f89768133) (w 0x2644c6801301cb 0xbb405780488133 0x8040d4873b0e22 0x365c657829900e6)) (q (w 0x30c1a08869020e 0x448680d50642 0x19e415880991156 0x29e42f6872e8273) (w 0x4e615886790272 0x288c5438817037d 0x5d603982110e72 0x2c044c68925111a))) (q (q (w 0x261c03484dd0b32 0x66653c80991156 0xe120bac1750535 0xf843bc8b1f14b2) (w 0x4c4073805700be 0x55c0ba823104b2 0x35544928377111a 0x261c4c680f9036a)) (q (w 0xac404c88ab121a 0xd7c000813914ee 0x355202bc19914f2 0x15c1bc8beb01b2) (w 0x15e1588a790332 0x17e03480e51319 0x41c17781690365 0x3ec19b820110d2))))) (q (q (q (q (w 0x264455890d1aaa 0xc8409c800114ee 0xac4034817b072a 0x36602f892500ae) (w 0xf40248739194d 0x2b04037816d05f6 0xda40ab802712ee 0x7240a48151111a)) (q (w 0x17c49280d9158a 0x3544c38069131a 0x29dc04c88ab121a 0x15e02b80010272) (w 0x50a02fc9870306 0x1be2138141087a 0x47411983690089 0x37c21c40458aca))) (q (q (w 0x53a04cc2e71412 0xe8433e81830472 0x35648d8019074a 0x24fc283807509cd) (w 0x3fc2358487129a 0xe7c0528a5f190e 0x369203ac2b10746 0x4544f280ad00e6)) (q (w 0x364284885e81b3 0xe7c14388830392 0x1a643dd89d90562 0x36648d808f022a) (w 0x15c2438d8d190d 0x1a643dd89d901b2 0x23c03a88a1022a 0xca03ac2b11236)))) (q (q (q (w 0x144517864b086a 0x2fc401582fa80a3 0x6dc013893a8057 0x22841d183a10202) (w 0xe74603893a81b3 0x244039809d0d96 0xe8c1d088a101b2 0xdc09480f4813b)) (q (w 0x3662f4831e806f 0x1d449b80370139 0xde15885331236 0x286c1188dab08b9) (w 0x24cc31c80e9029e 0x23c06a82b1006e 0xe7c012891b0032 0x662fd83a50742))) (q (q (w 0x325401bc04f0055 0x4438d80c2809f 0x244a240758562 0x5401a40198032) (w 0x640008902802b 0xac28b80388033 0x59c0d3403987b2 0x40c67c409d810e)) (q (w 0x155c5e340d58032 0x122072c0190ab2 0x2fe1e483d9017e 0x4013806900c1) (w 0x142403e4061804a 0x274375805a81eb 0x3cc05a8a5908e2 0x3fe030801901d2)))))) (q (q (q (q (q (w 0x1841848a4b0349 0x4c64df80aa8253 0x39209cc03d0e71 0x20403f820f05c2) (w 0x26d41f189b70f96 0x100c05c83f30e76 0x18408a86890f92 0xb841f580e48293)) (q (w 0x204041807f041e 0x1cec4da89b70f96 0x1840d280b90252 0x39603081a48103) (w 0x69a0a7c0610351 0x184184415180c2 0x5b6030830a82af 0x2d2054c0610151))) (q (q (w 0x18422040b580c2 0x5ee0308b7e82eb 0x2e205bc061016d 0x18406840b980c2) (w 0x34e03080d281a3 0x38a070c06101c1 0x18407440e380c2 0x3ae03080ea81d3)) (q (w 0x1e320ccc0190e15 0x6453041a58032 0x6a600c878e834f 0x12a076c06101d9) (w 0x645fd404b80c2 0x3ce03080f2835f 0x14aa07bc01901ed 0x18408441b180c2)))) (q (q (q (w 0x45e03081168213 0x5c20d9c0190dd5 0x18409141718032 0x33e00c80ce8247) (w 0xc7209bc061026d 0x18409541b580c2 0x54e03081528257 0xeca042c0610109)) (q (w 0x18403b41b780c2 0x6fe00c845a80ef 0x1e42063c061018d 0x643cd41c38032) (w 0x76e030879883b3 0x37320adc06102b5 0x18400541dd80c2 0x3f603080fc8017))) (q (q (w 0x5ca0b7c06102dd 0x18410541738032 0x64030806483bf 0xbe030802e80cb) (w 0x7a02dc01900b5 0x184031401f80c2 0x71e03081c680c7 0x1ba03cc06100f1)) (q (w 0x18404e40198032 0x1be0d083ba80c3 0x1a04ec1a10725 0xbf40c64007801e) (w 0x27e342809e801f 0x37a03cc68500f1 0xd1404240df8cf2 0x21dc0ed88b6810b))))) (q (q (q (q (w 0x1134276418d9156 0x79e193801883c3 0x282046c0a30119 0x5c2050c36704be) (w 0x11c0a180c70036 0x6c2ac81be8147 0x50403f807d07da 0x1dbc3958a190286)) (q (w 0x1a740ab8129008e 0x59c00c40c7820e 0x170403f807d0036 0x296450c814301ca) (w 0xb1a00cc1070e56 0x131c07787250ec2 0x6e17081410192 0x59c011c023019d))) (q (q (w 0x1c9c4da80e50b82 0x2b0c0b682e10036 0x31c00c880d0ede 0x2fb200cc515020e) (w 0xc9c431401b8012 0x18e403540c792c6 0xd340d9805a80d7 0x266c52c8a1900c2)) (q (w 0x192064c55b11c2 0x40c45e890f0332 0x184097804d020a 0x662026c0e914b2) (w 0x2a4076808902c6 0x22f4487806501aa 0x1960748a5900c2 0x33e03080d501c9)))) (q (q (q (w 0x6cc07f850d034d 0x3560748a5900c2 0x6ea002c00510d1 0x140401540ef9b92) (w 0x40e0348ae281ff 0x4161008c8b026d 0x4a64be855d0211 0x4be034802715c5)) (q (w 0x1ddc4d04157816a 0xa4c13341678a0e 0x54a0b8c0010eae 0x1eba0a9c0ed189e) (w 0x13ec5d5811b000e 0x268c016897c800f 0x35208dc6b30d7e 0x3443e5814702aa))) (q (q (w 0x55e0b88156834f 0x1c08085cb111d 0x69c4be807b02f2 0x1404288802b12be) (w 0x235c0748a5902ae 0x22c40008913131e 0xa4c4d08171037a 0xfbc4d140079256)) (q (w 0x197415880690096 0x140401988490902 0x6f4458802b172e 0x63a019c94712fa) (w 0xcc4af83570392 0x1c013897d02d2 0x9449581bd1162 0x1f2c081807e800f)))))))) (q (q (q (q (q (q (q (w 0x944958ca7136a 0x4489800712de 0xce4be81bd1162 0x25bc019850102cd) (w 0x6640e14007800e 0x1e01380068067 0x4da03dc089035d 0x22c209bc0f31696)) (q (w 0x113c0d841578b82 0xee01d80f50896 0x378409bc327026d 0x21bc000891302ea) (w 0x1520b3c97d000e 0x268c02181718bd2 0x25f4346832700d2 0x244c003886f004e))) (q (q (w 0x19a444741798002 0x11ac30e892b0372 0x37840d18a09005a 0xec45881791342) (w 0x169422182b102ce 0x21bc4b7802712fa 0xee0008913000e 0xb540598a5f1161)) (q (w 0x24ac0ac864913b2 0x83c01685ed0fae 0xac433c8a7f1bc2 0x21bc013897d0b4a) (w 0x26840008913000e 0x27b402e8a6e805b 0x257a02ecb9b1672 0x1d3402d402d805a)))) (q (q (q (w 0x20c1f6801d0446 0x201c0a180790156 0x1ecc39687710f96 0x43404f80ad0f76) (w 0x5a40a4405b864e 0x174458811f0032 0xb4193805b0792 0x25f413c898f11ae)) (q (w 0x1c437896f004e 0xec4af80011226 0x9c1588166805b 0x212431f81d88077) (w 0x9e44c78557039a 0x55a02dc02712fa 0x44898073014a 0x2a2c02ec00710de))) (q (q (w 0x16c03f87d713b2 0x257c01d802d08d6 0xa6c1ec812080b7 0x276402e80b38562) (w 0x9c02d807d0fae 0x2c7a02dc95f005a 0x94495876d07fe 0x1f2c4ec87bd00ba)) (q (w 0x223c2ae807f0fae 0x9c4be895f00b6 0x17a4060405b805a 0x2bc4d180431342) (w 0x4489888f00d2 0xb4158800710de 0x7345bd8848805b 0x24ac01681b91162))))) (q (q (q (q (w 0x169402d803b0236 0x2ba016c02712fa 0x2ec28a89a10562 0x1c43785a5005a) (w 0x94047892a805b 0x4489802d0077 0x11ac3398102805b 0x26d43e5807f00fa)) (q (w 0x5dc4588107029e 0x146408980dd00e6 0xac1ec80370a02 0x21bc0008913128e) (w 0x1b201bc02d000e 0xf2419781b913b2 0x3d4056888f0fae 0x2d94495846b0cd2))) (q (q (w 0x10e464d861d004a 0x37c2f680991bc2 0xb4025867905ce 0x169405d87570d1a) (w 0x21bc01b896f021a 0xde0008913000e 0xee000803b1225 0x4a423a81c11091)) (q (w 0x13445881b9111e 0x4013897d0076 0x257c003886f17da 0xde016804b006e) (w 0x41c00c81690101 0x263c46b81b91162 0x4489832704ce 0x21bc01b89a10a2a)))) (q (q (q (w 0x25f201dc88f000e 0x34e201dc03b004e 0x2fb417d8b811616 0x16944be855d016a) (w 0x1454133802d0096 0x40401d80371342 0x1c437810d12de 0x14f2026c0011226)) (q (w 0x2e0435884c91902 0x16e0258bed05f6 0x16c0da86b11345 0x99c01685a5009a) (w 0xec01b89a10a2a 0x244c086896f0202 0xee003886f0002 0x17944b783c9013d))) (q (q (w 0x20c10085e919da 0x1dc43d989b702da 0x2fb43eb87cb0f9e 0x12c09780b500fe) (w 0xec28a8327005a 0x21bc01b89a104ce 0x1e0008913000e 0x62016c16301d9)) (q (w 0x249c0cb889f0322 0x3da00cc9011182 0x12642ac81a5071a 0xf8c275807f041e) (w 0x2e44db87b70f96 0x5a439d89b502f6 0x242c480889d15aa 0xee1938329121e)))))) (q (q (q (q (q (w 0x5b403f801d03cd 0x1cb43b887cb0286 0x3c43dd87b302ca 0x78200ec2570806) (w 0x3cc07480a90f72 0x28c0c9807e809b 0x276439687cb0282 0x6c400e87bb0f66)) (q (w 0x7619382570806 0x261a02dc9bf00fd 0x5d443a4037806e 0x1b64dc897680bb) (w 0x24ba040c9d9029d 0x329a041c901032e 0x12844f240998262 0x4242248548813f))) (q (q (w 0x24041a680d48147 0x28640aa8927125e 0x32448c40ad81d2 0x3b4051819d0ab6) (w 0x28e0748a5902a2 0x3aa056c0ad1249 0x24ac05583530ade 0x156c1078927125e)) (q (w 0x5a40b18db702aa 0x156c1ab40bb80da 0xcd2060c90d1232 0x9840e340c981fe) (w 0x78c56e40d580e6 0x37e104882881bb 0x674653813902b5 0x3ae0b489171316)))) (q (q (q (w 0x156c107803d0f99 0x5a452a890d02b6 0x1404015821e81e3 0x141c015833481ef) (w 0xf6400a41038a02 0x15a405340158056 0x140400f410d88da 0x3a407989d91436)) (q (w 0x5ca00fc47501a6 0x4341a681a90a1a 0x44e088814e821b 0x3b208dc76902d9) (w 0x66203dc0a900f6 0x43e03d8111021e 0x28a043c08702a1 0x28e07487c502d2))) (q (q (w 0x156c0ba850102a5 0x151c2d3820e823f 0x1ce44da8a870f96 0x95400141298ab6) (w 0x22604481128007 0x29cc2cd85270269 0x1da006c00d002e 0x296400bc1cf0126)) (q (w 0x221a089c08f01d2 0x2202097c95f023a 0x247c49589311026 0x1ce454381131246) (w 0x2400b8069039e 0x1cc6b28066802f 0x24640ca81dd0462 0x21fc122804b00d2))))) (q (q (q (q (w 0x241c48081cf1226 0x400480171216 0x7344214017804e 0x2ba089cad500ee) (w 0x52c1f28c7f056a 0x48c0e688808263 0x18c41d81310a02 0x24c4491855b123e)) (q (w 0x18e00b892500d2 0x58429381311075 0x24083803710ba 0x248c48f893100c6) (w 0x18e0348017124a 0x296404280b10225 0x744077408581d2 0x7944bb808b003e))) (q (q (w 0x1f1400084fb092e 0x21a200fc10101d2 0x1404293808b00ba 0x25942ad812480bb) (w 0x7c24b895712b2 0x41c01b805d09f6 0x1f1404281010012 0x1a4031808f01d2)) (q (w 0xca00fc0170002 0x134044802d02aa 0x296449388c11246 0x1b409380470f96) (w 0x3b406880e9010a 0xcd408a86890152 0x7e00b81a1003e 0x1a44c1402d801e)))) (q (q (q (w 0x34403d87cb021a 0x255c0a3897911a2 0x5c0a3898112ee 0x2ea019c02d003e) (w 0x34407687cb00d2 0xcc491891f0012 0xce016801f002e 0x1761dc80570095)) (q (w 0x43408781af010d 0x260446889791306 0x296406887cb0146 0x402e806901d2) (w 0x296408880090342 0x1a44b2405d81d2 0x255c4ac8127023e 0x7c00b81a100ba))) (q (q (w 0x247a02ec02d0066 0x1744608923015a 0x7c00b80010066 0x1344ab4033805a) (w 0x1760a3897702fe 0x87c492804d123d 0xcc19a811500ba 0x7e00b801f005a)) (q (w 0x83c23585010005 0x242c48689190062 0x26d43e581a100d2 0x4480890b15aa) (w 0xb60348dfa8007 0x46ba80338ab6 0x1760048006809b 0x242c4868003009a))))))) (q (q (q (q (q (q (w 0xe0008901120e 0x33c41c81d110b5 0x244c48c812902c2 0x136c004868b00d2) (w 0x22f41e589071216 0x622026c68d0002 0x13419a806382b6 0x4480890b121a)) (q (w 0x5c00f80030202 0x664065810a809b 0x1f2c14d810d0462 0x1cc01082af0e2e) (w 0x18441c87c70f7a 0x4a40b08b69036e 0x12c03489190ab6 0x244898245080e))) (q (q (w 0x404026891713d6 0x242c00b890d0006 0x240448783cb120e 0xe000801f117a) (w 0x5bc42d81d100cd 0x241c480800300ca 0x400f890d1216 0x372001c027002e)) (q (w 0x11ac079401783d2 0xe4280846700da 0x3ca00fc02b07b2 0x8605f80a9030e) (w 0x448080631215 0x1340ea890c809b 0xcd42d58001004e 0x5a026c1a10002)))) (q (q (q (w 0xffc0258aef1972 0x125c04a86cb01be 0x2e04485891300e6 0xf6401380090122) (w 0x24140018101009a 0xf2a00bc0011202 0x1364f580ed004e 0x1404000803300fd)) (q (w 0x47401640338056 0x73c00a887f1226 0x205c3e580330082 0x1ce44da8a23150e) (w 0x9c485814715aa 0x24140018017009a 0x240200ac0011202 0x4485833500c6))) (q (q (w 0x244c08e8188805b 0x24340e7800910fe 0x288c5438817005a 0x9c4858ad50e72) (w 0x13c00b80011202 0xc0008905002a 0x1f5c0398080802b 0xb62838020802f)) (q (w 0x5408a80030002 0xc9c05f81048067 0x72c433850b00f2 0x384076871100de) (w 0x51c4c0803312ee 0x44f580270006 0xce00a8335022a 0x44f5802d0005))))) (q (q (q (q (w 0x24bc00a8335022a 0xb84011402d8066 0x354c05b80fd00f2 0x11c04e81cb10ba) (w 0x38405480ed0e22 0x24bc491802d124a 0xcd44f581150066 0x8e01380150002)) (q (w 0x23453384d90095 0xffc02c816f11a6 0x1c5178073012a 0x2423580911702) (w 0x8407987e50202 0x9c00a800101c6 0xc011802b0a02 0x14840b78976805b))) (q (q (w 0x41c048800500e6 0x7a002c02b0202 0x1405480ed00e6 0x9c0118015005a) (w 0x1600a800f0006 0x14040ba80691261 0x248c00180230056 0x40028e05004e)) (q (w 0x73c03981de801f 0x296400789250072 0x8c0028e0501d2 0x160018001004e) (w 0x35a007c1c910cd 0x142400781690392 0x1bc0e7806d0042 0xcd408a868901da)))) (q (q (q (w 0x9c00a80030002 0x4006804e801f 0xc00781a1000a 0x1dc560805a8007) (w 0xf2409540058b4a 0x23444bc8867003a 0x3608a8e1d02d2 0x132404d80510a79)) (q (w 0xac55d8b8114e6 0x560c1805c801f 0x62c072401d8006 0x1f5c43f89d90392) (w 0x2464078820f06d2 0xf2c0048069000e 0x40668a551216 0x169401380030342))) (q (q (w 0x5ac230401f866a 0x100c05c83c908d6 0x2b1407d4021822a 0x3445685d90736) (w 0x724021802102d2 0x9c3748001000a 0x1a4158854f022a 0x1600e80090006)) (q (w 0x74c07581c909c1 0x140bf85071952 0x7c0348009000e 0xcd42d280270002) (w 0x217401d8018800b 0x3dc04181150392 0x1449789231202 0x1ba40d08001066a)))))) (q (q (q (q (q (w 0x162d280270006 0x11ac03e80170165 0x2400781010cba 0xac28080150562) (w 0x16940138003000a 0xf2c35780c0800b 0x450789071216 0x5c2006c5a50006)) (q (w 0x3e0218863018e 0x14042358d3b0539 0x1fc05380730202 0x1ce43e6815101ca) (w 0x7244438369007a 0x156c04c8335001e 0x1c2d081690c72 0x241a8859d029a))) (q (q (w 0x12c00680690562 0xc37480050036 0xc941e24005804e 0x2841608119084a) (w 0x4b41b481450fb2 0x5a446b89a3017a 0x223c39c88171446 0xcd40e78115194e)) (q (w 0x364be89a11256 0x2f404983ff1171 0xf640e78a2f01aa 0x25f42438069001a) (w 0x12c3748abf1256 0x1400181831962 0x360048001004e 0x192c2ed813d1669)))) (q (q (q (w 0x15c24387dd0602 0x9c00682b10012 0x2402f400d800a 0x2a1c511812e801f) (w 0x36c4244015902e 0x223c1b481d701ce 0x288c40b80150c72 0x24c56a87390e62)) (q (w 0x1a42d081cf033e 0x5345078bed02d2 0x34007800906a2 0xc0008027000a) (w 0x361d6804e800b 0xdc07c815d1ad5 0x56433c81830012 0x80404f40178bda))) (q (q (w 0x32bc680803100e6 0x28246cb846b0b56 0xc841a080c3165e 0xac45e08075004e) (w 0x3419a80170022 0x19e400181a10002 0x6c0254017800a 0x574062800e8033)) (q (w 0x5342d083510b56 0xd0406180af08d6 0xac45e08075004e 0x19e400b80190022) (w 0x6840008003000a 0x1600389868007 0x2592003c489012d 0x322007c957002a))))) (q (q (q (q (w 0x3a450c80b50156 0xcd423580f4802b 0xc00988aa802f 0x3e007891e8027) (w 0x210a00cc0a515ad 0x764278831023a 0x72441984750319 0xbc443401f83a2)) (q (w 0x76a010c8310b2e 0x20ec440891f08ea 0x15ac09940239262 0x2e00580211c4e) (w 0x7400784750211 0x34c38b80e31056 0x3e01180d1102a 0x7444298071026d))) (q (q (w 0x357200ec1ab057a 0x9c3df402181fe 0x23c03488b5002a 0x214a00ac003113e) (w 0x1014235813b01ea 0x56419a818116ca 0x286400a85ed001a 0x227c04788a301d2)) (q (w 0x11445440158006 0x9c38b87bd102e 0x5f43eb87cb0f9a 0x8e31d844310ee) (w 0x17a402a80271151 0x7244298043064e 0x22dc45a81030046 0x20cc44f808f00d2)))) (q (q (q (w 0x540c182b1000e 0x1e0018009000a 0x14c01f82010235 0x11ac19083411a02) (w 0x445048027066a 0xac4003800d1782 0x1a400280150306 0xc44f808f0012)) (q (w 0x1c40178832800f 0x5a008c8b5003a 0x5640c08b65015e 0x286442980110bda) (w 0x2a8445280e9003e 0xc44f808f000e 0x2b02003c00900d2 0x6ac01080b5004e))) (q (q (w 0x6e40de80690006 0xc4c0844011800e 0xcd441581850d12 0x17b4006802702b2) (w 0x2403480f90022 0x2a006c0070372 0x2e0d580e91432 0x3a43e28027001d)) (q (w 0x2bc15b8184801f 0x3c344833502b2 0xc006800b0bda 0x2403480f9000a) (w 0x1c0dc81c1037a 0x176c01381208017 0x202400c8d970086 0xac40de8069014a))))))))) (q (q (q (q (w 0x24002800b0306 0x31c06c400d800e 0x1ba470c80430b3a 0x1874334400f8b42) (w 0x221c0078a09027e 0xac4006814d0b42 0x6e400586390306 0x140348007037a)) (q (w 0x2400940058012 0xac40254005800a 0x2e180804a800f 0x32c2006c0750095) (w 0x122007c0050002 0x4628085090056 0x1f2c3e687170359 0x242c008817d0fae))) (q (q (w 0x24040348919004e 0x216c0dc887f121a 0x14001889d037a 0x12f2008c00f0002) (w 0x242c0af855d0336 0x444838475004e 0x70443f8839001e 0x240444e890d0372)) (q (w 0x160018001000a 0x20543e287170239 0x34407480d310ee 0x1a445b808f039e) (w 0xc44f88b11152 0x7140028009004e 0x5640c2400f800a 0x4607c85ed02ba)))) (q (q (w 0x45c21a8035114d 0x90c4298b351626 0x17bc0ea82010bb6 0x192c326800b0bd2) (w 0x2a8431d8487000e 0x3c00280031162 0x71400188b50cc2 0xa400d4007800a)) (q (w 0x1c33c8011001a 0x251a003c00f000a 0x3c003806b0012 0x71444e4007800a) (w 0x40018005000e 0x4a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h57 h80 h95 h96 h115 h120 h125
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u56 := (R u120 Z2859 120)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404612 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3849,(R u1 Z9 1),(R u1 Z9 1)⟩,Z917,Z1854,Z2710⟩,⟨⟨Z309,Z3945,Z309,Z309⟩,Z1145,(R u120 Z2040 120),Z3016⟩,⟨⟨Z512,Z4034,Z512,Z512⟩,Z1356,Z2223,Z3318⟩,⟨⟨Z659,Z4131,Z659,Z659⟩,Z1545,Z2371,Z3613⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3881,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z973 18),Z1903,Z2762⟩,⟨⟨Z344,Z3967,Z344,Z344⟩,Z1182,Z2091,Z3117⟩,⟨⟨Z545,Z4054,Z545,Z545⟩,Z1394,Z2256,Z3395⟩,⟨⟨Z724,Z4160,Z724,Z724⟩,(R u34 (R u1 Z1666 1) 34),(R u63 Z2401 63),Z3684⟩⟩,⟨⟨⟨Z194,Z3907,Z194,Z194⟩,Z1051,(R u98 Z1949 98),(R u120 Z2897 120)⟩,⟨⟨(R u80 Z388 80),Z3985,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1236,(R u34 Z2126 34),(R u125 Z3175 125)⟩,⟨⟨(R Z588 u16 16),Z4086,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u96 Z1439 96),Z2281,Z3467⟩,⟨(R u96 (R u80 Z811 80) 96),(R u98 Z1739 98),(R (R Z2512 u51 51) u57 57),Z3737⟩⟩,⟨⟨⟨Z244,Z3927,Z244,Z244⟩,(R u18 Z1087 18),(R (R Z2005 u111 111) u119 119),Z2958⟩,⟨⟨(R u65 Z450 65),Z4015,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1297 18),Z2174,(R u63 Z3233 63)⟩,⟨⟨Z630,(R Z4111 u57 57),Z630,Z630⟩,Z1506,Z2336,Z3553⟩,⟨(R u18 (R u1 Z840 1) 18),Z1794,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z941 u51 51),Z1867,(R Z2724 u61 61)⟩,⟨⟨Z318,Z3950,Z318,Z318⟩,Z1153,(R u120 Z2047 120),(R u63 Z3037 63)⟩,⟨⟨Z519,Z4039,Z519,Z519⟩,Z1364,Z2230,Z3325⟩,⟨⟨Z667,(R Z4138 u57 57),Z667,Z667⟩,(R u63 Z1569 63),Z2377,Z3635⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3885,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1000 82),(R u34 Z1917 34),(R Z2779 u56 56)⟩,⟨⟨Z348,Z3971,Z348,Z348⟩,(R u120 Z1212 120),Z2100,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z551,Z4058,Z551,Z551⟩,Z1414,Z2261,Z3434⟩,⟨⟨(R Z749 u16 16),Z4167,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u98 (R u65 Z1692 65) 98),Z2449,Z3694⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3913,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1058,Z1962,(R (R u120 (R Z2907 u119 119) 120) u128 128)⟩,⟨⟨(R u1 Z414 1),Z3993,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1262,(R u98 Z2145 98),(R Z3198 u61 61)⟩,⟨⟨(R u80 Z597 80),(R Z4097 u57 57),(R u80 Z597 80),(R u80 Z597 80)⟩,(R Z1469 u61 61),(R Z2300 u61 61),Z3495⟩,⟨(R u96 (R u80 Z815 80) 96),Z1746,(R u34 (R u18 Z2557 18) 34),Z3756⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3931,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1107 82),(R (R Z2010 u111 111) u119 119),Z2978⟩,⟨⟨Z460,Z4020,Z460,Z460⟩,(R u82 Z1316 82),Z2192,(R u63 Z3241 63)⟩,⟨⟨Z634,Z4115,Z634,Z634⟩,Z1510,Z2343,Z3572⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1810 34),Z2647,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3866,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u115 Z952 115),Z1880,(R u125 Z2734 125)⟩,⟨⟨Z329,(R Z3958 u57 57),Z329,Z329⟩,Z1158,(R u120 Z2056 120),Z3092⟩,⟨⟨Z529,Z4043,Z529,Z529⟩,Z1370,Z2240,Z3333⟩,⟨⟨Z671,Z4144,Z671,Z671⟩,(R Z1574 u32 32),(R u63 Z2385 63),Z3642⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3896,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1023,(R u98 Z1932 98),(R u120 Z2793 120)⟩,⟨⟨Z353,Z3976,Z353,Z353⟩,(R u120 (R u96 Z1217 96) 120),Z2112,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z557,Z4064,Z557,Z557⟩,(R u96 Z1426 96),Z2269,Z3452⟩,⟨(R u80 Z755 80),(R u34 Z1724 34),(R Z2459 u16 16),Z3706⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3918,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1065,Z1970,(R u125 Z2943 125)⟩,⟨⟨(R u1 Z424 1),Z3997,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1273,(R u98 Z2157 98),(R Z3202 u61 61)⟩,⟨⟨(R u80 Z610 80),Z4101,(R u80 Z610 80),(R u80 Z610 80)⟩,(R Z1473 u61 61),(R u125 Z2321 125),Z3503⟩,⟨(R u96 (R u80 Z820 80) 96),(R Z1770 u51 51),(R u98 (R u82 Z2583 82) 98),Z3761⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z3937 u57 57),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1115 82),Z2016,Z2994⟩,⟨⟨Z486,Z4024,Z486,Z486⟩,(R u82 Z1325 82),Z2198,(R u63 Z3245 63)⟩,⟨⟨Z643,(R Z4121 u57 57),Z643,Z643⟩,(R u96 Z1528 96),Z2357,Z3579⟩,⟨(R u82 Z903 82),(R u98 Z1826 98),(R u120 (R u115 Z2680 115) 120),Z3814⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3875,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u115 Z963 115),Z1893,(R u125 Z2744 125)⟩,⟨⟨Z340,Z3962,Z340,Z340⟩,(R (R Z1177 u95 95) u119 119),Z2065,Z3097⟩,⟨⟨Z541,Z4049,Z541,Z541⟩,(R (R Z1389 u95 95) u123 123),Z2252,Z3341⟩,⟨⟨(R Z697 u16 16),Z4150,(R Z697 u16 16),(R Z697 u16 16)⟩,(R u96 (R u80 Z1649 80) 96),(R u63 Z2394 63),Z3670⟩⟩,⟨⟨⟨Z158,Z3901,Z158,Z158⟩,Z1038,(R u98 Z1942 98),(R u63 Z2820 63)⟩,⟨⟨(R Z377 u16 16),Z3981,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u96 Z1225 96),Z2117,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z562,Z4082,Z562,Z562⟩,(R u96 Z1433 96),Z2273,Z3462⟩,⟨(R u96 (R u80 Z806 80) 96),(R u98 Z1732 98),(R u80 Z2476 80),Z3722⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3922,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1074,Z1982,Z2948⟩,⟨⟨(R u65 Z443 65),Z4008,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1286,Z2166,Z3220⟩,⟨⟨Z622,Z4105,Z622,Z622⟩,(R u125 Z1492 125),Z2331,Z3539⟩,⟨(R u80 Z825 80),(R u115 Z1789 115),(R u115 Z2624 115),Z3765⟩⟩,⟨⟨⟨Z304,Z3941,Z304,Z304⟩,Z1129,Z2029,Z3004⟩,⟨⟨Z504,Z4029,Z504,Z504⟩,(R u82 Z1332 82),(R (R Z2217 u111 111) u123 123),(R u63 Z3267 63)⟩,⟨⟨Z653,Z4125,Z653,Z653⟩,(R u96 Z1539 96),Z2367,Z3595⟩,⟨(R u82 Z910 82),(R u98 Z1837 98),(R u120 Z2691 120),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R u1 Z12 1),(R u1 Z12 1)⟩,Z922,Z1855,Z2716⟩,⟨⟨Z310,Z3947,Z310,Z310⟩,Z1150,Z2042,Z3017⟩,⟨⟨Z513,Z4036,Z513,Z513⟩,Z1357,Z2224,Z3319⟩,⟨⟨Z660,Z4132,Z660,Z660⟩,Z1551,Z2374,Z3620⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3882,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z986 18),(R u34 Z1906 34),Z2763⟩,⟨⟨Z345,Z3968,Z345,Z345⟩,Z1185,Z2093,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z547,Z4055,Z547,Z547⟩,Z1402,Z2257,Z3399⟩,⟨⟨Z735,Z4161,Z735,Z735⟩,(R u34 (R u1 Z1668 1) 34),(R u63 Z2402 63),Z3686⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3908,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1052,Z1958,(R u120 Z2898 120)⟩,⟨⟨Z406,Z3986,Z406,Z406⟩,Z1247,(R u34 Z2131 34),Z3177⟩,⟨⟨(R Z590 u16 16),Z4090,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1444,Z2283,Z3488⟩,⟨(R u80 Z812 80),(R u98 Z1740 98),(R u115 Z2525 115),Z3738⟩⟩,⟨⟨⟨Z249,Z3928,Z249,Z249⟩,(R u18 Z1094 18),(R Z2006 u111 111),(R Z2962 u123 123)⟩,⟨⟨(R u65 Z452 65),Z4016,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1303 18),Z2180,(R u63 Z3234 63)⟩,⟨⟨Z631,Z4112,Z631,Z631⟩,Z1507,Z2338,Z3559⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1800 34),(R (R u115 Z2643 115) u119 119),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,Z948,Z1872,(R Z2726 u61 61)⟩,⟨⟨Z319,Z3951,Z319,Z319⟩,Z1154,(R u120 Z2051 120),(R (R Z3042 u51 51) u57 57)⟩,⟨⟨Z521,Z4040,Z521,Z521⟩,Z1366,Z2233,Z3327⟩,⟨⟨Z668,Z4139,Z668,Z668⟩,(R u63 Z1571 63),Z2378,Z3637⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3886,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1007 82),(R u34 Z1918 34),(R u120 Z2781 120)⟩,⟨⟨Z349,Z3972,Z349,Z349⟩,(R u96 Z1213 96),Z2102,(R Z3123 u128 128)⟩,⟨⟨Z554,Z4060,Z554,Z554⟩,(R u96 Z1421 96),Z2265,Z3437⟩,⟨Z750,(R u98 (R u65 Z1694 65) 98),Z2456,Z3697⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3915 u57 57),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1059,Z1964,(R (R u120 (R Z2909 u119 119) 120) u128 128)⟩,⟨⟨(R u1 Z420 1),Z3994,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1264,(R u98 Z2148 98),(R Z3199 u61 61)⟩,⟨⟨(R u80 Z598 80),(R Z4098 u57 57),(R u80 Z598 80),(R u80 Z598 80)⟩,(R Z1470 u61 61),(R Z2302 u61 61),Z3496⟩,⟨(R u80 Z816 80),Z1751,(R u34 (R u18 Z2560 18) 34),Z3758⟩⟩,⟨⟨⟨Z276,Z3932,Z276,Z276⟩,(R u82 Z1108 82),Z2011,(R Z2989 u57 57)⟩,⟨⟨Z471,Z4021,Z471,Z471⟩,(R u82 Z1319 82),Z2193,(R u63 Z3242 63)⟩,⟨⟨Z637,Z4116,Z637,Z637⟩,Z1519,Z2345,Z3574⟩,⟨(R u18 Z885 18),(R u34 Z1811 34),(R (R Z2670 u51 51) u56 56),Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3868,(R u65 Z30 65),(R u65 Z30 65)⟩,Z960,Z1881,(R u125 Z2735 125)⟩,⟨⟨Z332,Z3959,Z332,Z332⟩,Z1161,(R u120 Z2057 120),Z3093⟩,⟨⟨Z530,Z4045,Z530,Z530⟩,Z1375,Z2241,Z3335⟩,⟨⟨Z678,(R Z4147 u57 57),Z678,Z678⟩,(R u96 Z1643 96),(R u63 Z2388 63),Z3644⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3897,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1025,(R u98 Z1936 98),(R u120 Z2794 120)⟩,⟨⟨Z357,(R Z3978 u57 57),Z357,Z357⟩,(R u120 Z1218 120),Z2114,(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z558,Z4079,Z558,Z558⟩,(R u96 Z1427 96),Z2270,Z3456⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),(R Z2460 u16 16),Z3716⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3919,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1069,Z1974,(R u125 Z2944 125)⟩,⟨⟨(R u1 Z426 1),Z3998,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1274,(R u98 Z2158 98),(R u125 Z3208 125)⟩,⟨⟨Z615,Z4102,Z615,Z615⟩,Z1478,(R Z2324 u111 111),Z3505⟩,⟨(R u80 Z821 80),Z1777,(R u98 (R u82 Z2586 82) 98),Z3762⟩⟩,⟨⟨⟨Z300,Z3938,Z300,Z300⟩,(R u82 Z1120 82),Z2018,Z2995⟩,⟨⟨Z488,Z4025,Z488,Z488⟩,(R u82 Z1328 82),Z2200,(R u63 Z3246 63)⟩,⟨⟨Z645,Z4122,Z645,Z645⟩,(R u96 Z1529 96),Z2358,Z3589⟩,⟨(R u82 Z906 82),(R u98 Z1827 98),(R u115 Z2681 115),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3878,(R u1 Z89 1),(R u1 Z89 1)⟩,Z964,Z1894,(R Z2749 u119 119)⟩,⟨⟨Z341,Z3963,Z341,Z341⟩,(R (R Z1179 u95 95) u119 119),Z2077,Z3111⟩,⟨⟨Z542,Z4051,Z542,Z542⟩,(R (R Z1390 u95 95) u123 123),Z2253,Z3363⟩,⟨⟨(R u80 Z700 80),Z4151,(R u80 Z700 80),(R u80 Z700 80)⟩,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u63 Z2396 63),Z3675⟩⟩,⟨⟨⟨Z159,Z3902,Z159,Z159⟩,Z1039,(R u98 Z1943 98),(R u63 Z2821 63)⟩,⟨⟨(R Z378 u16 16),Z3982,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u120 (R u96 Z1226 96) 120),(R u34 Z2119 34),(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z564,Z4083,Z564,Z564⟩,Z1436,Z2274,Z3463⟩,⟨(R u80 Z807 80),(R u98 Z1735 98),(R u80 Z2479 80),Z3724⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3923,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1076,Z1983,(R u125 Z2955 125)⟩,⟨⟨(R u65 Z446 65),(R Z4011 u57 57),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1288,Z2170,Z3221⟩,⟨⟨Z625,Z4106,Z625,Z625⟩,(R u125 Z1493 125),Z2332,Z3540⟩,⟨(R u18 (R u1 Z833 1) 18),Z1790,(R u115 Z2630 115),Z3773⟩⟩,⟨⟨⟨Z305,Z3942,Z305,Z305⟩,Z1133,(R Z2032 u56 56),Z3007⟩,⟨⟨(R Z506 u66 66),(R Z4031 u57 57),(R Z506 u66 66),(R Z506 u66 66)⟩,Z1337,(R (R Z2219 u111 111) u123 123),(R u63 Z3270 63)⟩,⟨⟨Z656,Z4126,Z656,Z656⟩,(R u96 Z1540 96),Z2368,Z3596⟩,⟨(R u82 Z912 82),(R u98 Z1839 98),Z2700,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3857,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z934,Z1860,(R Z2721 u61 61)⟩,⟨⟨Z314,Z3948,Z314,Z314⟩,Z1151,(R u120 Z2043 120),(R u63 Z3024 63)⟩,⟨⟨Z517,Z4037,Z517,Z517⟩,Z1361,Z2228,Z3321⟩,⟨⟨Z663,Z4134,Z663,Z663⟩,(R u63 Z1566 63),Z2375,Z3632⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3883,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z997 82),(R u34 Z1911 34),Z2773⟩,⟨⟨Z346,Z3969,Z346,Z346⟩,Z1188,Z2094,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z548,Z4056,Z548,Z548⟩,Z1403,Z2258,Z3412⟩,⟨⟨(R Z747 u16 16),(R Z4165 u57 57),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u34 (R u1 Z1669 1) 34),Z2435,Z3688⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3909,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1053,Z1959,(R u120 Z2904 120)⟩,⟨⟨(R u1 Z408 1),Z3991,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1259 u57 57),(R u34 Z2135 34),Z3196⟩,⟨⟨(R Z591 u16 16),Z4093,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1447,(R Z2297 u61 61),Z3489⟩,⟨(R u96 (R u80 Z813 80) 96),(R u98 Z1742 98),Z2539,Z3739⟩⟩,⟨⟨⟨Z261,Z3929,Z261,Z261⟩,(R u18 Z1095 18),(R (R Z2008 u111 111) u119 119),Z2965⟩,⟨⟨Z455,Z4017,Z455,Z455⟩,(R u18 Z1306 18),Z2186,(R u63 Z3235 63)⟩,⟨⟨Z632,Z4113,Z632,Z632⟩,Z1508,Z2339,Z3560⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1801 34),(R (R (R u115 Z2645 115) u119 119) u123 123),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3863,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u115 Z950 115),Z1874,(R u125 Z2731 125)⟩,⟨⟨Z320,Z3952,Z320,Z320⟩,Z1155,(R u120 Z2053 120),Z3071⟩,⟨⟨Z522,Z4041,Z522,Z522⟩,Z1367,Z2235,Z3328⟩,⟨⟨Z669,Z4140,Z669,Z669⟩,(R u63 Z1572 63),Z2379,Z3639⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3891,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1009 82),(R u34 Z1924 34),(R u120 Z2782 120)⟩,⟨⟨Z350,Z3973,Z350,Z350⟩,(R u120 Z1215 120),Z2103,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z555,(R Z4062 u57 57),Z555,Z555⟩,Z1424,Z2266,Z3439⟩,⟨(R u80 Z751 80),(R u98 (R u65 Z1695 65) 98),(R Z2457 u16 16),Z3703⟩⟩,⟨⟨⟨Z218,Z3916,Z218,Z218⟩,Z1063,Z1965,(R (R u120 (R Z2910 u119 119) 120) u128 128)⟩,⟨⟨(R u1 Z421 1),Z3995,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1265,(R u98 Z2151 98),(R Z3200 u61 61)⟩,⟨⟨(R u80 Z604 80),Z4099,(R u80 Z604 80),(R u80 Z604 80)⟩,(R Z1471 u61 61),Z2307,Z3498⟩,⟨(R u96 (R u80 Z817 80) 96),Z1764,(R u34 (R u18 Z2561 18) 34),Z3759⟩⟩,⟨⟨⟨Z281,Z3933,Z281,Z281⟩,(R u82 Z1109 82),Z2013,(R Z2990 u57 57)⟩,⟨⟨Z472,Z4022,Z472,Z472⟩,(R u82 Z1322 82),Z2195,(R u63 Z3243 63)⟩,⟨⟨Z638,Z4117,Z638,Z638⟩,Z1520,Z2349,Z3575⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1812 34),(R u120 (R u115 Z2678 115) 120),Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u115 Z961 115),Z1882,Z2736⟩,⟨⟨Z334,Z3960,Z334,Z334⟩,Z1167,Z2059,Z3094⟩,⟨⟨Z531,(R Z4047 u57 57),Z531,Z531⟩,Z1381,Z2242,Z3337⟩,⟨⟨(R Z694 u16 16),(R Z4148 u57 57),(R Z694 u16 16),(R Z694 u16 16)⟩,(R u96 (R u80 Z1644 80) 96),(R u63 Z2390 63),Z3649⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3899,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1027,(R u98 Z1937 98),(R u120 Z2795 120)⟩,⟨⟨Z372,Z3979,Z372,Z372⟩,(R u96 Z1222 96),Z2115,(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z559,Z4080,Z559,Z559⟩,Z1429,Z2271,Z3458⟩,⟨(R u80 Z804 80),(R u98 Z1730 98),Z2472,Z3718⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3920,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1071,Z1977,(R u125 Z2945 125)⟩,⟨⟨(R u65 Z434 65),Z4000,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1277,(R u98 Z2160 98),(R u125 Z3211 125)⟩,⟨⟨Z618,Z4103,Z618,Z618⟩,(R u125 Z1480 125),Z2329,Z3525⟩,⟨(R u96 (R u80 Z822 80) 96),(R u115 Z1778 115),(R u98 (R u82 Z2587 82) 98),Z3763⟩⟩,⟨⟨⟨Z302,Z3939,Z302,Z302⟩,(R u82 Z1121 82),Z2020,Z3001⟩,⟨⟨Z492,Z4026,Z492,Z492⟩,(R u82 Z1329 82),Z2205,(R u63 (R Z3247 u61 61) 63)⟩,⟨⟨Z646,Z4123,Z646,Z646⟩,(R u96 Z1530 96),Z2362,Z3591⟩,⟨(R u82 Z907 82),(R u98 Z1828 98),(R u115 Z2682 115),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3879,(R u1 Z91 1),(R u1 Z91 1)⟩,Z970,Z1900,Z2753⟩,⟨⟨Z342,Z3964,Z342,Z342⟩,(R (R Z1180 u95 95) u119 119),(R Z2088 u57 57),Z3112⟩,⟨⟨Z543,Z4052,Z543,Z543⟩,(R (R Z1392 u95 95) u123 123),Z2254,Z3375⟩,⟨⟨(R u80 Z709 80),Z4152,(R u80 Z709 80),(R u80 Z709 80)⟩,Z1659,(R u63 Z2398 63),Z3680⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3905,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1043,(R u98 Z1944 98),(R u63 Z2826 63)⟩,⟨⟨(R u80 Z384 80),Z3983,(R u80 Z384 80),(R u80 Z384 80)⟩,(R u120 (R u96 Z1228 96) 120),(R u34 Z2122 34),(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z565,Z4084,Z565,Z565⟩,(R u96 Z1437 96),Z2275,Z3464⟩,⟨(R u96 (R u80 Z809 80) 96),(R u98 Z1736 98),(R (R Z2482 u111 111) u128 128),Z3733⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3924,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1082 18),Z1984,(R u125 Z2956 125)⟩,⟨⟨(R u65 Z447 65),(R Z4012 u57 57),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1293 18),Z2172,Z3222⟩,⟨⟨Z627,Z4107,Z627,Z627⟩,(R Z1494 u95 95),Z2333,Z3542⟩,⟨(R u18 (R u1 Z836 1) 18),(R u115 Z1791 115),(R u115 Z2636 115),Z3774⟩⟩,⟨⟨⟨Z307,Z3943,Z307,Z307⟩,Z1136,(R Z2034 u56 56),Z3013⟩,⟨⟨(R Z510 u66 66),Z4032,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1341,(R (R Z2221 u111 111) u123 123),(R (R Z3290 u32 32) u56 56)⟩,⟨⟨Z657,Z4128,Z657,Z657⟩,(R u96 Z1541 96),Z2369,Z3606⟩,⟨(R u82 Z914 82),Z1850,Z2703,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3858,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z940 u51 51),Z1866,(R Z2722 u61 61)⟩,⟨⟨Z315,Z3949,Z315,Z315⟩,Z1152,(R u120 Z2045 120),(R u63 Z3025 63)⟩,⟨⟨Z518,Z4038,Z518,Z518⟩,Z1363,Z2229,Z3323⟩,⟨⟨Z665,Z4136,Z665,Z665⟩,(R u63 Z1568 63),Z2376,Z3633⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3884,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z998 82),(R u34 Z1916 34),(R Z2776 u56 56)⟩,⟨⟨Z347,Z3970,Z347,Z347⟩,(R u96 Z1210 96),Z2096,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z550,Z4057,Z550,Z550⟩,Z1404,Z2259,Z3432⟩,⟨⟨(R Z748 u16 16),(R Z4166 u57 57),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u98 (R u65 Z1689 65) 98),Z2446,Z3691⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3911,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1057,Z1961,(R (R u120 (R Z2906 u119 119) 120) u128 128)⟩,⟨⟨(R u1 Z411 1),Z3992,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1260 u57 57),(R u34 Z2137 34),Z3197⟩,⟨⟨(R u80 Z596 80),Z4094,(R u80 Z596 80),(R u80 Z596 80)⟩,Z1452,(R Z2299 u61 61),Z3491⟩,⟨(R u80 Z814 80),(R u98 (R Z1745 u66 66) 98),(R u34 (R u18 Z2551 18) 34),Z3741⟩⟩,⟨⟨⟨Z262,Z3930,Z262,Z262⟩,(R u82 Z1103 82),(R (R Z2009 u111 111) u119 119),Z2977⟩,⟨⟨Z459,Z4018,Z459,Z459⟩,(R u18 Z1308 18),Z2191,(R u63 Z3236 63)⟩,⟨⟨Z633,Z4114,Z633,Z633⟩,Z1509,Z2341,Z3561⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1802 34),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3864,(R u65 Z28 65),(R u65 Z28 65)⟩,Z951,Z1875,Z2733⟩,⟨⟨Z328,Z3956,Z328,Z328⟩,Z1156,(R u120 Z2054 120),Z3074⟩,⟨⟨Z524,Z4042,Z524,Z524⟩,Z1369,Z2236,Z3331⟩,⟨⟨Z670,Z4143,Z670,Z670⟩,(R u63 Z1573 63),Z2380,Z3641⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3895,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1011 82),Z1929,(R u120 Z2783 120)⟩,⟨⟨Z351,Z3974,Z351,Z351⟩,(R u96 Z1216 96),Z2106,(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨Z556,Z4063,Z556,Z556⟩,(R u96 Z1425 96),Z2268,Z3445⟩,⟨(R u80 Z752 80),(R u34 Z1720 34),(R Z2458 u16 16),Z3704⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3917,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1064,Z1968,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u1 Z423 1),Z3996,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1267,(R u98 Z2154 98),(R Z3201 u61 61)⟩,⟨⟨(R u80 Z608 80),Z4100,(R u80 Z608 80),(R u80 Z608 80)⟩,(R Z1472 u61 61),Z2320,Z3500⟩,⟨(R u96 (R u80 Z819 80) 96),(R Z1769 u51 51),(R u98 (R u82 Z2577 82) 98),Z3760⟩⟩,⟨⟨⟨Z282,Z3935,Z282,Z282⟩,(R u82 Z1113 82),Z2015,Z2992⟩,⟨⟨(R Z484 u2 2),Z4023,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u82 Z1323 82),Z2196,(R u63 Z3244 63)⟩,⟨⟨Z639,Z4119,Z639,Z639⟩,(R u96 Z1527 96),Z2356,Z3578⟩,⟨(R u82 Z902 82),(R u34 Z1815 34),(R u120 (R u115 Z2679 115) 120),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u115 Z962 115),Z1892,(R u125 Z2743 125)⟩,⟨⟨Z336,Z3961,Z336,Z336⟩,(R Z1176 u95 95),Z2064,Z3096⟩,⟨⟨Z539,Z4048,Z539,Z539⟩,(R Z1388 u95 95),Z2250,Z3339⟩,⟨⟨(R Z695 u16 16),Z4149,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u96 (R u80 Z1646 80) 96),(R u63 Z2392 63),Z3661⟩⟩,⟨⟨⟨Z146,Z3900,Z146,Z146⟩,Z1037,(R u98 Z1938 98),Z2804⟩,⟨⟨(R Z374 u16 16),Z3980,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u120 (R u96 Z1223 96) 120),Z2116,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z560,Z4081,Z560,Z560⟩,(R u96 Z1432 96),Z2272,Z3460⟩,⟨(R u80 Z805 80),(R u98 Z1731 98),(R u80 Z2474 80),Z3719⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3921,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1072,Z1979,Z2946⟩,⟨⟨(R u65 Z440 65),Z4007,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1285,(R u98 Z2163 98),(R u125 Z3212 125)⟩,⟨⟨Z621,Z4104,Z621,Z621⟩,(R u125 Z1491 125),Z2330,Z3538⟩,⟨(R u96 (R u80 Z823 80) 96),(R u115 Z1780 115),(R u115 Z2623 115),Z3764⟩⟩,⟨⟨⟨Z303,Z3940,Z303,Z303⟩,Z1126,Z2026,Z3003⟩,⟨⟨Z498,Z4027,Z498,Z498⟩,(R u82 Z1331 82),Z2211,(R u63 Z3265 63)⟩,⟨⟨Z651,Z4124,Z651,Z651⟩,(R u96 Z1538 96),Z2364,Z3594⟩,⟨(R u82 Z909 82),(R u98 Z1836 98),(R u120 Z2690 120),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3880,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z971 18),Z1901,Z2761⟩,⟨⟨Z343,Z3965,Z343,Z343⟩,(R (R Z1181 u95 95) u119 119),(R Z2089 u57 57),Z3113⟩,⟨⟨Z544,Z4053,Z544,Z544⟩,(R (R Z1393 u95 95) u123 123),Z2255,Z3380⟩,⟨⟨Z722,(R Z4159 u57 57),Z722,Z722⟩,(R u34 (R u1 Z1663 1) 34),(R u63 Z2399 63),Z3682⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3906,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1046,(R u98 Z1948 98),(R (R Z2829 u51 51) u56 56)⟩,⟨⟨(R u80 Z387 80),Z3984,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1235,(R u34 Z2125 34),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨(R Z587 u16 16),Z4085,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u96 Z1438 96),Z2276,Z3465⟩,⟨(R u80 Z810 80),(R u98 Z1737 98),Z2488,Z3735⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3926,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1083 18),Z1991,(R u125 Z2957 125)⟩,⟨⟨(R u65 Z449 65),Z4014,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1296 18),Z2173,(R Z3229 u128 128)⟩,⟨⟨Z628,Z4109,Z628,Z628⟩,Z1500,Z2335,Z3543⟩,⟨(R u18 (R u1 Z838 1) 18),(R u115 Z1792 115),(R (R (R u115 Z2641 115) u119 119) u123 123),Z3793⟩⟩,⟨⟨⟨Z308,Z3944,Z308,Z308⟩,Z1142,Z2039,Z3015⟩,⟨⟨(R Z511 u66 66),Z4033,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1355,(R (R Z2222 u111 111) u123 123),Z3317⟩,⟨⟨Z658,(R Z4130 u57 57),Z658,Z658⟩,(R u96 Z1542 96),Z2370,Z3610⟩,⟨(R u82 (R Z916 u66 66) 82),Z1852,Z2704,Z3848⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
