import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s2572665 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 128653061865496) (lf 155655) (lf 155655)) (lf 11342766217) (lf 129206375243915) (lf 1135039063399416012)) (node (node (lf 783713206178758790) (lf 131954281152576) (lf 783713206178758790) (lf 783713206178758790)) (lf 62126769446959) (lf 118211795902611) (lf 13872496542763149099064)) (node (lf 84628054252200188107210772) (lf 35737953558581) (lf 136903761928345) (lf 3309861)) (node (lf 8117414157133615890572) (lf 9298023808194401697964) (lf 1859683) (lf 3539297))) (node (node (node (lf 10134610055) (lf 136349911810076) (lf 10134610055) (lf 10134610055)) (lf 96218878664843) (lf 7315628109) (lf 1990771)) (node (node (lf 14161191059) (lf 128657222615126) (lf 14161191059) (lf 14161191059)) (lf 100617462112403) (lf 5973385237) (lf 16980549853)) (node (lf 50029859676187) (lf 101717107875993) (lf 120410617757850) (lf 3309875)) (node (lf 35736342749209) (lf 178126521466952) (lf 127558852821158) (lf 3457393))) (node (node (node (lf 2885902347) (lf 119858445107246) (lf 2885902347) (lf 2885902347)) (lf 4094042157) (lf 1504246261309063182) (lf 68727329415253)) (node (node (lf 1237015) (lf 136354475212896) (lf 1237015) (lf 1237015)) (lf 7852204085) (lf 5973401623) (lf 1843393)) (node (lf 102814874558603) (lf 103916399648939) (lf 139103053766869) (lf 3195205)) (node (lf 1008911880453062808) (lf 127008023044231) (lf 1080992019110232232) (lf 3416479))) (node (node (node (lf 94568470126730) (lf 113262180548666) (lf 94568470126730) (lf 94568470126730)) (lf 1360113478899417126) (lf 62128917192783) (lf 991287)) (node (lf 118208171548823) (lf 3825655847) (lf 53332287348761) (lf 3211543)) (node (lf 85837127663781805736280076) (lf 68723570860061) (lf 9298154428528259072156) (lf 3277139)) (node (lf 127005875364007) (lf 14027399305) (lf 1941613) (lf 1884262)))) (node (node (node (node (lf 1204363) (lf 86871887822876) (lf 1204363) (lf 1204363)) (lf 15637815465) (lf 129207314768011) (lf 1974385)) (node (node (lf 927837191354310790) (lf 117661569302606) (lf 927837191354310790) (lf 927837191354310790)) (lf 132503030849709) (lf 120410953375891) (lf 136905641107641)) (node (lf 119309428007061) (lf 66524279136281) (lf 1558296054712647754) (lf 3309863)) (node (lf 1288047087694594062) (lf 1441187618913452080) (lf 16242229475) (lf 3342691))) (node (node (node (lf 13355901063) (lf 105563719991326) (lf 13355901063) (lf 13355901063)) (lf 129204227498123) (lf 15906480331) (lf 64329148424243)) (node (node (lf 12013756563) (lf 138552827412566) (lf 12013756563) (lf 12013756563)) (lf 102816619585683) (lf 14832804051) (lf 16980353213)) (node (lf 32437673615371) (lf 106115288604825) (lf 68725987057755) (lf 3473723)) (node (lf 53328528777241) (lf 14228750536) (lf 1908841) (lf 3309941))) (node (node (node (lf 11476770955) (lf 105565330604086) (lf 11476770955) (lf 11476770955)) (lf 7315234829) (lf 114912858267791) (lf 13724918087124272185396)) (node (node (lf 47830836387863) (lf 133056342933606) (lf 47830836387863) (lf 47830836387863)) (lf 12685058227) (lf 119311441748167) (lf 3195139)) (node (lf 120407194820755) (lf 846779546229620890) (lf 139103053766813) (lf 3211591)) (node (lf 1417385) (lf 1646665) (lf 59930564976683) (lf 3383707))) (node (node (node (lf 43432789794827) (lf 126456320278586) (lf 43432789794827) (lf 43432789794827)) (lf 97318524510375) (lf 132505178595533) (lf 843863)) (node (lf 100615985488019) (lf 3691307031) (lf 53332287234073) (lf 3375389)) (node (lf 103914386186381) (lf 95509714816837451367415836) (lf 1585320401323098192) (lf 3359067)) (node (lf 1035923583082487942) (lf 1663051) (lf 68726792478765) (lf 2031736)))) (node (node (node (node (lf 2617368583) (lf 113260167282716) (lf 2617368583) (lf 2617368583)) (lf 8560118009301034123400) (lf 1053962173263995018) (lf 1657386792259289136)) (node (node (lf 3422740499) (lf 128656685744206) (lf 3422740499) (lf 3422740499)) (lf 1080961229026328744) (lf 1089988771796639890) (lf 136904835801273)) (node (lf 7969822190145161576596) (lf 66524816023593) (lf 1558295504352788506) (lf 3309867)) (node (lf 87971601793174) (lf 12953559225) (lf 7047274535) (lf 3391851))) (node (node (node (lf 110512261243017) (lf 123155906297886) (lf 110512261243017) (lf 110512261243017)) (lf 129205167022219) (lf 14027432077) (lf 133605898215603)) (node (node (lf 86321931657363) (lf 131956025983066) (lf 86321931657363) (lf 86321931657363)) (lf 837769598330101906) (lf 16443449557) (lf 2072817)) (node (lf 50031738707979) (lf 9150449853405433594024) (lf 68725718605853) (lf 3350935)) (node (lf 106113677910173) (lf 118211393167559) (lf 13282196222757367775272) (lf 3252619))) (node (node (node (lf 13624270987) (lf 123157516910646) (lf 13624270987) (lf 13624270987)) (lf 12685025453) (lf 114363102478478) (lf 139104664576213)) (node (node (lf 47830836371463) (lf 133056611369066) (lf 47830836371463) (lf 47830836371463)) (lf 12416622741) (lf 118761685926086) (lf 3326211)) (node (lf 120409073868947) (lf 102816283967642) (lf 123709890863261) (lf 3244363)) (node (lf 1368103) (lf 7047094345) (lf 1630361895557480490) (lf 1425454))) (node (node (node (lf 9961593105863866925062) (lf 136351925076026) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 96768768688294) (lf 1080978823360118984) (lf 2039929)) (node (lf 118208171532423) (lf 100617327796375) (lf 119311441764505) (lf 3408159)) (node (lf 121508719763613) (lf 103916399665309) (lf 12986944727638820388896) (lf 3539291)) (node (lf 3288670247) (lf 12175256455500821782538) (lf 13429788191944845393964) (lf 100065759117336)))) (node (node (node (node (lf 9597689991) (lf 126454307012636) (lf 9597689991) (lf 9597689991)) (lf 58827831861259) (lf 7315497035) (lf 16175145169)) (node (node (lf 5570453523) (lf 138552290541646) (lf 5570453523) (lf 5570453523)) (lf 1466419) (lf 5973385299) (lf 1711436585663037500)) (node (lf 1269787) (lf 136901614297269) (lf 120960977617098) (lf 3457327)) (node (lf 1318945) (lf 12953526433) (lf 128108608643239) (lf 3244397))) (node (node (node (lf 1006739467) (lf 136350046027806) (lf 1006739467) (lf 1006739467)) (lf 1417261) (lf 8707854109071898132620) (lf 1099011914909499570)) (node (node (lf 117110136348821) (lf 126458870415456) (lf 117110136348821) (lf 117110136348821)) (lf 4094074931) (lf 16443416725) (lf 2040033)) (node (lf 102815008792731) (lf 1414163272303001642) (lf 123709890978005) (lf 3473729)) (node (lf 106113677893785) (lf 127007083520135) (lf 136904835915977) (lf 3187075))) (node (node (node (lf 7453250302387237781643) (lf 133053121708086) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906218125) (lf 53331750412365) (lf 1135043461982617780)) (node (node (lf 100615582834835) (lf 136355548954736) (lf 100615582834835) (lf 100615582834835)) (lf 16443154581) (lf 1777753) (lf 3514795)) (node (lf 8043618171440365453450) (lf 35738222026781) (lf 9298167940976811344076) (lf 3457359)) (node (lf 100616656707719) (lf 15638012103) (lf 129758144512170) (lf 1687630))) (node (node (node (lf 96217938911367) (lf 119859653066816) (lf 96217938911367) (lf 96217938911367)) (lf 1450033) (lf 1728595) (lf 8121032761)) (node (lf 7895918115861830975622) (lf 828762948696850582) (lf 136903762043081) (lf 3178789)) (node (lf 8117288054694580748428) (lf 139100906021021) (lf 15101272273) (lf 3440993)) (node (lf 7046832169) (lf 129206509478091) (lf 139104127639757) (lf 117657945423896))))) (node (node (node (node (node (lf 141838208024582) (lf 131951596797976) (lf 141838208024582) (lf 141838208024582)) (lf 15637749927) (lf 129207314800843) (lf 1135039063399415980)) (node (node (lf 927828394254614662) (lf 133053792796736) (lf 927828394254614662) (lf 927828394254614662)) (lf 62126769446957) (lf 133605361361107) (lf 16712114409)) (node (lf 119307280507029) (lf 35737953558569) (lf 9150593986187843240136) (lf 3326245)) (node (lf 1302559) (lf 9298023808193998979228) (lf 194621209362531) (lf 3162467))) (node (node (node (lf 11208351879) (lf 138548935098396) (lf 11208351879) (lf 11208351879)) (lf 129204361732267) (lf 7315496973) (lf 7852679267)) (node (node (lf 10403111059) (lf 131955757547606) (lf 10403111059) (lf 10403111059)) (lf 133602945179827) (lf 6241820693) (lf 16980549821)) (node (lf 50031738724379) (lf 136901614297257) (lf 1810525) (lf 3473717)) (node (lf 53328528793625) (lf 1679561) (lf 1044962122311188646) (lf 3482023))) (node (node (node (lf 5033385995) (lf 126455514972206) (lf 5033385995) (lf 5033385995)) (lf 3288702989) (lf 1504246261309030414) (lf 68727329415221)) (node (node (lf 17044108140563) (lf 138553498501216) (lf 17044108140563) (lf 17044108140563)) (lf 7852236853) (lf 5839151127) (lf 1135043461647171776)) (node (lf 120407060603019) (lf 103916399648923) (lf 121510733455517) (lf 3227973)) (node (lf 368681) (lf 963883583378350214) (lf 1117020816129196200) (lf 3473789))) (node (node (node (lf 112161729912970) (lf 117660227125306) (lf 112161729912970) (lf 112161729912970)) (lf 1360113478899417102) (lf 62128917192781) (lf 942183)) (node (lf 100615582834823) (lf 3825655831) (lf 66526426882073) (lf 3277079)) (node (lf 88521223397525) (lf 68723839311925) (lf 9298167940976408625308) (lf 3342675)) (node (lf 127005338427527) (lf 15638143177) (lf 68727060930667) (lf 1917034)))) (node (node (node (node (lf 9799024774) (lf 100066027552796) (lf 9799024774) (lf 9799024774)) (lf 12416524425) (lf 1053962173398221003) (lf 1657386792527921232)) (node (node (lf 1204243) (lf 119860592590926) (lf 1204243) (lf 1204243)) (lf 106114751783081) (lf 133605092909203) (lf 16712016089)) (node (lf 119309428072601) (lf 35737953542169) (lf 12765561280206010400794) (lf 3326247)) (node (lf 1288047087694561294) (lf 1441187618913452064) (lf 16242262243) (lf 3309929))) (node (node (node (lf 13356032135) (lf 113260301500446) (lf 13356032135) (lf 13356032135)) (lf 102816082649227) (lf 13758980237) (lf 134706483716307)) (node (node (lf 14161240211) (lf 123159932829786) (lf 14161240211) (lf 14161240211)) (lf 133603213631667) (lf 16443416787) (lf 139104664395965)) (node (lf 50029859659787) (lf 136902151184537) (lf 53332555816989) (lf 3506491)) (node (lf 53330676293661) (lf 1630279) (lf 66528037642343) (lf 3342709))) (node (node (node (lf 13624254603) (lf 113261912113206) (lf 13624254603) (lf 13624254603)) (lf 11879686315) (lf 113813078204559) (lf 139104933028083)) (node (node (lf 47832447000599) (lf 136354877866086) (lf 47832447000599) (lf 47832447000599)) (lf 12148170901) (lf 119311441748119) (lf 3227907)) (node (lf 102815008776331) (lf 103366643826858) (lf 139103322218709) (lf 3342663)) (node (lf 1482921) (lf 5973286983) (lf 1630362445917470794) (lf 1245208))) (node (node (node (lf 25840603750407) (lf 128655343566906) (lf 25840603750407) (lf 25840603750407)) (lf 97318524477583) (lf 123709085573321) (lf 843831)) (node (lf 118208171532435) (lf 101717107957927) (lf 66526963769369) (lf 3391773)) (node (lf 121508719730843) (lf 106115557187765) (lf 1585320401323098144) (lf 3391835)) (node (lf 1035927981128999046) (lf 58829979639883) (lf 68727060930637) (lf 2064508)))) (node (node (node (node (lf 4764852231) (lf 117658213859356) (lf 4764852231) (lf 4764852231)) (lf 1400875) (lf 1053962173398212746) (lf 16175177937)) (node (node (lf 5570224147) (lf 131955220676686) (lf 5570224147) (lf 5570224147)) (lf 1080969475564880044) (lf 1089990970819895442) (lf 1121530463204868280)) (node (lf 7969822186296669536392) (lf 66524816023577) (lf 121510733439179) (lf 3326251)) (node (lf 87971601793166) (lf 12953559217) (lf 6913024071) (lf 3457387))) (node (node (node (lf 109961364447366) (lf 126454441230366) (lf 109961364447366) (lf 109961364447366)) (lf 837765199746654346) (lf 15906611405) (lf 134156727894226)) (node (node (lf 99516339626131) (lf 133055537627226) (lf 99516339626131) (lf 99516339626131)) (lf 1089973376486105234) (lf 14564368533) (lf 2072801)) (node (lf 85232590957988797898440714) (lf 9150449853405299277976) (lf 68725987057749) (lf 3375425)) (node (lf 123705863954589) (lf 127007486189767) (lf 136905372803303) (lf 3342711))) (node (node (node (lf 11476885643) (lf 126456051843126) (lf 11476885643) (lf 11476885643)) (lf 15906250925) (lf 114363102445710) (lf 139104664576181)) (node (node (lf 47832447049751) (lf 136355146301546) (lf 47832447049751) (lf 47832447049751)) (lf 16443187381) (lf 118761685926038) (lf 3350935)) (node (lf 120409073868939) (lf 1548349) (lf 139103322218653) (lf 3342667)) (node (lf 10847144912192706764806) (lf 7047159881) (lf 130307900137643) (lf 1490998))) (node (node (node (lf 96217938911371) (lf 138550948364346) (lf 96217938911371) (lf 96217938911371)) (lf 96768768688270) (lf 1080987069898670284) (lf 8121131097)) (node (lf 118209782210711) (lf 828762948696850582) (lf 123709622509769) (lf 3473695)) (node (lf 121508719730837) (lf 139100906021045) (lf 15101305049) (lf 3318163)) (node (lf 3825541159) (lf 12175328513094859710474) (lf 13429788193594314162220) (lf 102264782405656)))) (node (node (node (node (lf 10134560903) (lf 128653330300956) (lf 10134560903) (lf 10134560903)) (lf 10994520702001000833034) (lf 6241787981) (lf 16175145137)) (node (node (lf 10134659219) (lf 119861129461846) (lf 10134659219) (lf 10134659219)) (lf 63225878437907) (lf 7852433491) (lf 1711436585662906428)) (node (lf 17044376608787) (lf 106115288719529) (lf 990912328639266970) (lf 3506479)) (node (lf 18144022470681) (lf 12953460897) (lf 128108608413863) (lf 3285391))) (node (node (node (lf 1812062219) (lf 138549069316126) (lf 1812062219) (lf 1812062219)) (lf 3288703019) (lf 1695823) (lf 133605831098546)) (node (node (lf 954862087250813074) (lf 128657893703776) (lf 954862087250813074) (lf 954862087250813074)) (lf 7852171315) (lf 1761367) (lf 2040001)) (node (lf 120407194837147) (lf 1414163272303001626) (lf 123709890977997) (lf 3506497)) (node (lf 123705863938201) (lf 127008023109831) (lf 136904835915945) (lf 3219847))) (node (node (node (lf 95118293049483) (lf 136351656640566) (lf 95118293049483) (lf 95118293049483)) (lf 8707709976289488486540) (lf 62127843434573) (lf 991347)) (node (node (lf 118207768879251) (lf 138554572243056) (lf 118207768879251) (lf 118207768879251)) (lf 9002857885867424759956) (lf 53332287348821) (lf 3547567)) (node (lf 8043618172539877081226) (lf 68723839311931) (lf 8265136760400524181660) (lf 3490127)) (node (lf 127005875314855) (lf 13490512009) (lf 1062978719843958954) (lf 1753174))) (node (node (node (lf 113810124955783) (lf 123158187999296) (lf 113810124955783) (lf 113810124955783)) (lf 35737416622125) (lf 12470512451469814947858) (lf 8120901689)) (node (lf 7896026202252887867526) (lf 101167352037526) (lf 119311441666201) (lf 3195173)) (node (lf 8117414157133615939732) (lf 106115557138589) (lf 15101272225) (lf 3473761)) (node (lf 7046897705) (lf 113813212455051) (lf 139104127639725) (lf 119856968712216))))) (node (node (node (node (node (lf 1138823) (lf 136349643374616) (lf 1138823) (lf 1138823)) (lf 12416589993) (lf 120410416439435) (lf 1080994218401956012)) (node (node (lf 927837190347636870) (lf 136352327729216) (lf 927837190347636870) (lf 927837190347636870)) (lf 62126769446953) (lf 133604958691475) (lf 16712114393)) (node (lf 119307817394327) (lf 35737953558553) (lf 9150593986187708924056) (lf 3162407)) (node (lf 17044242358287) (lf 1581121) (lf 133606435250403) (lf 3195235))) (node (node (node (lf 13355835527) (lf 100066161770526) (lf 13355835527) (lf 13355835527)) (lf 102815948431499) (lf 14027432139) (lf 7852679251)) (node (node (lf 12013723795) (lf 133055269191766) (lf 12013723795) (lf 12013723795)) (lf 133603213615283) (lf 7852433429) (lf 16980484317)) (node (lf 32437673615379) (lf 136901614297241) (lf 53332555817045) (lf 3359035)) (node (lf 53330676293663) (lf 1745097) (lf 127558852591782) (lf 3506545))) (node (node (node (lf 9597722763) (lf 136351119769646) (lf 9597722763) (lf 9597722763)) (lf 7315267629) (lf 1504245711217672206) (lf 68727597867093)) (node (node (lf 17044108140551) (lf 128658296356966) (lf 17044108140551) (lf 17044108140551)) (lf 93091568025198314593337364) (lf 5839052823) (lf 3162371)) (node (lf 120409073885339) (lf 103916399583387) (lf 139103053766861) (lf 3293509)) (node (lf 434217) (lf 1035941177416278150) (lf 1117024664621220008) (lf 3506557))) (node (node (node (lf 1171471) (lf 119859250413626) (lf 1171471) (lf 1171471)) (lf 1360113478899384334) (lf 62128917192777) (lf 942167)) (node (lf 118207768879239) (lf 3691405351) (lf 53332287332377) (lf 3375385)) (node (lf 121506840682651) (lf 68723839311917) (lf 1843297) (lf 3359063)) (node (lf 127005875298439) (lf 15638012041) (lf 62129722712141) (lf 1966192)))) (node (node (node (node (lf 1105927) (lf 102265050841116) (lf 1105927) (lf 1105927)) (lf 15637881001) (lf 981897982156300426) (lf 1657386792527921200)) (node (node (lf 1543675923) (lf 123159127523406) (lf 1543675923) (lf 1543675923)) (lf 132503030849705) (lf 133605361344659) (lf 16712016057)) (node (lf 6789122479188201341064) (lf 66524816023605) (lf 1558296054712647706) (lf 3162411)) (node (lf 88521357615255) (lf 1441187618913386528) (lf 1892455) (lf 3342697))) (node (node (node (lf 7305658333200028598407) (lf 117658348077086) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129205167055019) (lf 14832771277) (lf 134706483716275)) (node (node (lf 14161436819) (lf 126458467762266) (lf 14161436819) (lf 14161436819)) (lf 133602945163411) (lf 14295916693) (lf 1139544861982818492)) (node (lf 50031738740763) (lf 136901614182553) (lf 68725718605909) (lf 3522875)) (node (lf 53330676293657) (lf 56630151028807) (lf 66528037642281) (lf 3162487))) (node (node (node (lf 10403045515) (lf 117659958689846) (lf 10403045515) (lf 10403045515)) (lf 12684992683) (lf 114363102478534) (lf 136905641320661)) (node (node (lf 47830836371475) (lf 138553901154406) (lf 47830836371475) (lf 47830836371475)) (lf 16443154611) (lf 119311441649815) (lf 3260675)) (node (lf 120407194820747) (lf 103366643826842) (lf 123709890928797) (lf 3162443)) (node (lf 1482925) (lf 7047028807) (lf 1630362445917470762) (lf 1277980))) (node (node (node (lf 43432789794823) (lf 131953878499386) (lf 43432789794823) (lf 43432789794823)) (lf 96218744414351) (lf 132505178595529) (lf 712759)) (node (lf 118209782145171) (lf 101717107957911) (lf 123709622509781) (lf 3490077)) (node (lf 103914654638229) (lf 106115557187757) (lf 1585320401323032608) (lf 3473755)) (node (lf 1035927981531652230) (lf 58829174300683) (lf 68727060930605) (lf 85772107743256)))) (node (node (node (node (lf 2617434119) (lf 119857237147676) (lf 2617434119) (lf 2617434119)) (lf 58827831877675) (lf 1679437) (lf 16175177905)) (node (node (lf 3422773267) (lf 133054732320846) (lf 3422773267) (lf 3422773267)) (lf 1080969475564880040) (lf 1089990970954113170) (lf 2072701)) (node (lf 7969822190145161576584) (lf 106115288719541) (lf 121510733439131) (lf 3359023)) (node (lf 87971601760398) (lf 12953559201) (lf 6912794663) (lf 3506539))) (node (node (node (lf 109962438189190) (lf 128653464518686) (lf 109962438189190) (lf 109962438189190)) (lf 1053937981860438154) (lf 14832738445) (lf 134156727894194)) (node (node (lf 99516339658901) (lf 136354072559706) (lf 99516339658901) (lf 99516339658901)) (lf 1482805) (lf 16443482325) (lf 2072769)) (node (lf 87421711769747) (lf 1531963) (lf 68725987057741) (lf 3408193)) (node (lf 106113677910169) (lf 127008023060679) (lf 132506789404873) (lf 3424633))) (node (node (node (lf 13624369291) (lf 128655075131446) (lf 13624369291) (lf 13624369291)) (lf 12684992653) (lf 113813011087502) (lf 1117027414004367540)) (node (node (lf 84023517546404981246148614) (lf 138554169589866) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 12685058197) (lf 118761685827734) (lf 3449251)) (node (lf 6862900449933387776138) (lf 35738222026805) (lf 139103053717661) (lf 3359055)) (node (lf 100617059377319) (lf 14027399367) (lf 129207851638955) (lf 1523770))) (node (node (node (lf 113810124955787) (lf 113262583201856) (lf 113810124955787) (lf 113810124955787)) (lf 96768768655502) (lf 1080987069898670280) (lf 8121131065)) (node (lf 118209782145159) (lf 101167352135846) (lf 136904298930391) (lf 3490079)) (node (lf 121508719730829) (lf 103916399599773) (lf 15101305041) (lf 3375457)) (node (lf 7046766631) (lf 12175328519691929477130) (lf 132507057873101) (lf 105563317338136)))) (node (node (node (node (lf 11208302727) (lf 131951865233436) (lf 11208302727) (lf 11208302727)) (lf 10994736881380184383498) (lf 7315529805) (lf 132506789224625)) (node (node (lf 10403094675) (lf 123159664394326) (lf 10403094675) (lf 10403094675)) (lf 11289920813158069854226) (lf 6241853525) (lf 1711436585126035516)) (node (lf 17044376608779) (lf 106115288719513) (lf 120960977617050) (lf 3522863)) (node (lf 35736342749213) (lf 869298094524989600) (lf 127008828350631) (lf 3375473))) (node (node (node (lf 2885804043) (lf 113261375242286) (lf 2885804043) (lf 2885804043)) (lf 4094009387) (lf 44535523139599) (lf 2007157)) (node (node (lf 954862087519248530) (lf 131956428636256) (lf 954862087519248530) (lf 954862087519248530)) (lf 4094107701) (lf 5973401683) (lf 1974497)) (node (lf 102814874558611) (lf 1414163272302936090) (lf 139103322218715) (lf 3522881)) (node (lf 1008911880453079196) (lf 118211393151111) (lf 136904835670185) (lf 3375485))) (node (node (node (lf 112710479093899) (lf 138550679928886) (lf 112710479093899) (lf 112710479093899)) (lf 1433647) (lf 53331750412361) (lf 991335)) (node (node (lf 87421443301511) (lf 136355683172466) (lf 87421443301511) (lf 87421443301511)) (lf 1499191) (lf 53332287348809) (lf 3383707)) (node (lf 1286173) (lf 68723570860085) (lf 9298167940976811344028) (lf 3539279)) (node (lf 127004935774343) (lf 14564335817) (lf 129758144315562) (lf 1785946))) (node (node (node (lf 113811198697607) (lf 126456722931776) (lf 113811198697607) (lf 113811198697607)) (lf 35737416622121) (lf 120410953392339) (lf 66528306077785)) (node (lf 7896026205551422750854) (lf 100617260679318) (lf 136903762043033) (lf 3227941)) (node (lf 8117414157133615939724) (lf 106115557073053) (lf 15101206689) (lf 3490145)) (node (lf 11879653543) (lf 129207314784459) (lf 130307900154029) (lf 123155503644696))))) (node (node (node (node (node (lf 1204359) (lf 138548666662936) (lf 1204359) (lf 1204359)) (lf 11879653513) (lf 129206509461643) (lf 1135039063399170220)) (node (node (lf 927837191354310794) (lf 138551351017536) (lf 927837191354310794) (lf 927837191354310794)) (lf 106114751783085) (lf 133605361377491) (lf 16712114361)) (node (lf 119307817394325) (lf 66524816023607) (lf 1794139) (lf 3211559)) (node (lf 1288047087694594070) (lf 35738221944865) (lf 15705358563) (lf 3309923))) (node (node (node (lf 11208417415) (lf 102265185058846) (lf 11208417415) (lf 11208417415)) (lf 129205167038635) (lf 14832738507) (lf 7852679219)) (node (node (lf 14161207443) (lf 136353804124246) (lf 14161207443) (lf 14161207443)) (lf 133602810945683) (lf 14564368595) (lf 16980484285)) (node (lf 50029859659795) (lf 136901614280857) (lf 53332555817037) (lf 3391803)) (node (lf 35736342732825) (lf 1745101) (lf 127008761233574) (lf 3539313))) (node (node (node (lf 10403029131) (lf 102266795671606) (lf 10403029131) (lf 10403029131)) (lf 7315365933) (lf 114912858300615) (lf 68727597867061)) (node (node (lf 30238650343447) (lf 131956831289446) (lf 30238650343447) (lf 30238650343447)) (lf 12416622771) (lf 12617969311018801217558) (lf 3187075)) (node (lf 102815008776339) (lf 102816351084699) (lf 121510733389981) (lf 3342661)) (node (lf 160532187676712) (lf 1035945575462789254) (lf 1925227) (lf 3539325))) (node (node (node (lf 25840603750411) (lf 123157785346106) (lf 25840603750411) (lf 25840603750411)) (lf 1360112928808026126) (lf 123709085573325) (lf 942135)) (node (lf 118209782161559) (lf 3691405335) (lf 66526963769417) (lf 3244315)) (node (lf 121506572230805) (lf 68723839311901) (lf 53332555800657) (lf 3539287)) (node (lf 819750800968704134) (lf 8560262142083443769480) (lf 68726792478797) (lf 1982578)))) (node (node (node (node (lf 1543626759) (lf 105563585773596) (lf 1543626759) (lf 1543626759)) (lf 15637749897) (lf 1053955576194228362) (lf 1657386792527724592)) (node (node (lf 1812127763) (lf 126457662455886) (lf 1812127763) (lf 1812127763)) (lf 132504104607919) (lf 981902380739747986) (lf 16711884985)) (node (lf 7969714099905612644488) (lf 35737953443865) (lf 1558296054712582170) (lf 3195179)) (node (lf 88521357615247) (lf 1441187618644951072) (lf 7047274567) (lf 3359083))) (node (node (node (lf 110511187370119) (lf 119857371365406) (lf 110511187370119) (lf 110511187370119)) (lf 129204361715851) (lf 15906513101) (lf 134706483585203)) (node (node (lf 7748434236364146507923) (lf 128657491050586) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 133603213598867) (lf 14832836821) (lf 2072825)) (node (lf 50031738707987) (lf 7084382990303170461848) (lf 68725718605901) (lf 3277117)) (node (lf 88521357631641) (lf 12027736550504451858438) (lf 62129453998121) (lf 3211639))) (node (node (node (lf 11476787339) (lf 119858981978166) (lf 11476787339) (lf 11476787339)) (lf 15906218155) (lf 936862535504150670) (lf 136905641320629)) (node (node (lf 30238650327047) (lf 131957099724906) (lf 30238650327047) (lf 30238650327047)) (lf 12685090997) (lf 118211661586583) (lf 3293443)) (node (lf 120409073901723) (lf 103366643761306) (lf 139103322218701) (lf 3195211)) (node (lf 12081004712) (lf 5973352521) (lf 1630362445917274154) (lf 1294366))) (node (node (node (lf 43433863667727) (lf 133053390143546) (lf 43433863667727) (lf 43433863667727)) (lf 792729753094504590) (lf 132506252353743) (lf 13798705061769037660214)) (node (lf 100615985488007) (lf 101717107859607) (lf 136903762043093) (lf 3359007)) (node (lf 121506840682645) (lf 106115557187741) (lf 1585320401054597152) (lf 3490139)) (node (lf 1384489) (lf 58829979607051) (lf 13429734148749316948012) (lf 86871619387416)))) (node (node (node (node (lf 4764917767) (lf 123155772080156) (lf 4764917767) (lf 4764917767)) (lf 58827831894059) (lf 6241755211) (lf 132507057660081)) (node (node (lf 5570256915) (lf 136353267253326) (lf 5570256915) (lf 5570256915)) (lf 1080969475564863656) (lf 1744981) (lf 1711436585663037532)) (node (lf 7969822190145161560200) (lf 101717107974297) (lf 120410684874907) (lf 3408175)) (node (lf 87421510402190) (lf 12953526449) (lf 128108608643271) (lf 3539307))) (node (node (node (lf 1138699) (lf 131951999451166) (lf 1138699) (lf 1138699)) (lf 1053944578930204810) (lf 15906480269) (lf 134156727763122)) (node (node (lf 117108525703317) (lf 138553095848026) (lf 117108525703317) (lf 117108525703317)) (lf 3825639475) (lf 14832803989) (lf 2040049)) (node (lf 87421711769739) (lf 33539064422427) (lf 68725987057693) (lf 3440961)) (node (lf 123705863954585) (lf 118210990497927) (lf 132506789404841) (lf 3539321))) (node (node (node (lf 13624500363) (lf 131953610063926) (lf 13624500363) (lf 13624500363)) (lf 15906349229) (lf 1712209) (lf 1135041812513849524)) (node (node (lf 87421443301523) (lf 133057014022256) (lf 87421443301523) (lf 87421443301523)) (lf 16443220149) (lf 118211594469526) (lf 3482023)) (node (lf 8043492070650799079562) (lf 35738222026797) (lf 139103053652125) (lf 3408207)) (node (lf 127005338443943) (lf 14564270279) (lf 129758144512202) (lf 1572928))) (node (node (node (lf 113811198697611) (lf 117660629778496) (lf 113811198697611) (lf 113811198697611)) (lf 96218677297294) (lf 1080987069898653896) (lf 8121032793)) (node (lf 6715326495144419672198) (lf 101167352135830) (lf 123709622509721) (lf 3522847)) (node (lf 6936696433977169445004) (lf 139100906021037) (lf 15101304993) (lf 3408225)) (node (lf 3825606697) (lf 120410416455883) (lf 132507057873069) (lf 113259898847256)))) (node (node (node (node (lf 13355786375) (lf 133051376877596) (lf 13355786375) (lf 13355786375)) (lf 102816082665643) (lf 5436448781) (lf 1085497268139327664)) (node (node (lf 12013707411) (lf 126458199326806) (lf 12013707411) (lf 12013707411)) (lf 102816619602099) (lf 7852466261) (lf 16980549869)) (node (lf 32437673631771) (lf 136902151184567) (lf 120960977551514) (lf 3162419)) (node (lf 53328528793629) (lf 630857) (lf 127558852821190) (lf 3408241))) (node (node (node (lf 5033287691) (lf 117659421818926) (lf 5033287691) (lf 5033287691)) (lf 7315234859) (lf 1504246261309063238) (lf 68727597867123)) (node (node (lf 954862087519273109) (lf 133055940280416) (lf 954862087519273109) (lf 954862087519273109)) (lf 3825639445) (lf 5973401671) (lf 1974465)) (node (lf 120407060603027) (lf 1414162721943142426) (lf 123709890977949) (lf 3178821)) (node (lf 1008911880453079192) (lf 127007486173319) (lf 1117024664621465800) (lf 3391869))) (node (node (node (lf 112711552966797) (lf 105565599039546) (lf 112711552966797) (lf 112711552966797)) (lf 26941189349391) (lf 62127843434569) (lf 991319)) (node (node (lf 100615985504407) (lf 138555109113976) (lf 100615985504407) (lf 100615985504407)) (lf 3825655859) (lf 66526963769431) (lf 3162383)) (node (lf 85837127663781805736280084) (lf 68723570860077) (lf 9298167940976811278492) (lf 3162451)) (node (lf 100617059360903) (lf 15638077641) (lf 129207784521898) (lf 1835104))) (node (node (node (lf 113811198828687) (lf 128655746220096) (lf 113811198828687) (lf 113811198828687)) (lf 62125695688745) (lf 133605092925651) (lf 66527500640313)) (node (lf 1253401) (lf 1515577) (lf 136903762026649) (lf 3260709)) (node (lf 8117414155484147122316) (lf 139100905906333) (lf 1013430876934635680) (lf 3514795)) (node (lf 12416524455) (lf 120410282221707) (lf 132507057627309) (lf 126454038577176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23863e882810fad 0x225c471c461087d 0x231a472c8d91182 0xea2473c8d90cba) (w 0x114c1fc88e987ba 0xf5422848eb88aa 0x39400548ed88aa 0xec426884d50916)) (q (w 0x23be20383f90752 0x231c478c8e10c21 0x2362479c7a10cba 0x23c63d088f311e2) (w 0x23ce465866b10b5 0x23cc47ac65d0fc1 0x1bba47cc6af11ef 0x23f639988fb8f92))) (q (q (w 0x4b41c788ff830e 0x22b44198869034a 0x16ac45c867f0b56 0x24063f288e111e6) (w 0x134c1dd80e711f1 0xea41fc85d70c56 0x136434f86510762 0x64c0bf81c09207)) (q (w 0x14c02480f70176 0x2402482c009009e 0x2c07580a3069a 0x2302480c0c1120a) (w 0x1ffa483c8b90b56 0x1cca484c5ab09d6 0x23f41c6490b8f92 0x4b41ac890d830e)))) (q (q (q (w 0x20e44388821034a 0x23844838909116a 0x22f42758802920f 0x5fc483490991b2) (w 0x2c02982310092 0x240407680f30176 0x242406083f90bba 0x241e09681869203)) (q (w 0x22d441c8871034a 0x244632e87fe921f 0x2302489c90f09d6 0x244c48ac8b90cba) (w 0x23c647886d70de6 0x2a489c04f0101 0x23c407689178462 0x244c228845711ee))) (q (q (w 0x1abc35980c10d6a 0x241400548f18d62 0x23c2482c0f301d6 0x241435886af1202) (w 0x1acc35a83f90bba 0x1cf636d873c91e3 0x23cc480c4eb0f95 0x1b6439d48f3922a)) (q (w 0x23ca48cc6f5071e 0x23c4117800b01da 0x18b426985191206 0xfe42ee85d70c56) (w 0xeec1d883bd0752 0x1a8434f86b30d5e 0x136432986510d46 0x23ce48087e891e3))))) (q (q (q (q (w 0x18ac2eb88ef0fbe 0x1abc26c88f109a2 0x23c6328869f0d66 0x1412480c12d10cd) (w 0x18ac268890387ba 0x1acc35785d7089a 0x1eda48dc6510d3e 0x16142cf47b78db6)) (q (w 0x247e245800a923b 0x114c26884d50042 0x1f7a490c3df07c6 0x13c2ee49238d66) (w 0x3941d4800b07f2 0x135c27d88eb01b6 0x13ec1d4492589a2 0x175c1fc88ef124f))) (q (q (w 0x194434f89250c56 0x24963e4871491df 0x98c34085ab1085 0x1b7436a87150f6a) (w 0xc4c1c787330e6e 0x23843f48911035a 0x23ac032807d11ce 0x6942b747378c7a)) (q (w 0x1de63bc87cf1087 0x1fbc2d583130d01 0x4b443445ab9066 0x4641a6865d115a) (w 0x1dd436e86ef030e 0x1ed42d581a51086 0x239c3f487790daa 0x6c07883e708ae)))) (q (q (q (w 0x2c39b84d50182 0x1abc31e848b0c5e 0x23c435186b50d62 0x24842cf84031246) (w 0x101c32883f90752 0x176410988ef1236 0x8400545ab8d3e 0x23ac39bc0a50dab)) (q (w 0x16ac26884d70c76 0x23bc48d84070ca2 0x1de647d87748b57 0x3b447b47b58316) (w 0x135c47580210016 0x16ac2c2862b09a2 0x1abc477891b080e 0x1de442145ab8ca2))) (q (q (w 0x1c92473c839121e 0x23ae3ba87258f92 0xbda477c3bb11f1 0x2c07682fd03fe) (w 0x243e1138231039e 0x7fc0e7822303d1 0x239a488c2fd05ee 0x13c228845711ea)) (q (w 0x39c48280ed0016 0x23bc48789110182 0x1a8c35a86b30d5e 0x1a7c2ee83bd0776) (w 0xea41fc86a10a32 0x197445c48e78762 0x18b4473891491df 0xea41fc85d70c56)))))) (q (q (q (q (q (w 0x23c42d583bb0762 0x194434f86b30d5e 0xab400545ab8ca6 0x114c111802303ce) (w 0x167c10183df039e 0x197444f83b30b4e 0x1abc453865311cf 0xea42d584070bb2)) (q (w 0x194434f85d707f2 0x1c743db868091e3 0x79c17b826705fe 0x114c1118065107e) (w 0x80c2d483df039e 0xecc2d3859f03a2 0x227a340c2130c7a 0x29c34087b78cba))) (q (q (w 0x23c431d848f000e 0x176435788a70ca6 0x100c32883f90752 0x1a0634f85ab0bae) (w 0xe3c478c90b0e29 0xbfc41f828104ce 0x44c11180650332 0xf940e78453021e)) (q (w 0x167c0e8820307be 0x197444f83b30b4e 0x194c24780a1014e 0x1ac445186af114e) (w 0xfe41d485d90426 0x16ac2eb84030ca2 0x239c31d483f8d3e 0x136427587f9107e)))) (q (q (q (w 0x101c1fc83a90d02 0x194c32885d70bb2 0x1acc44e86af114e 0x1462340c69f0b56) (w 0x16143db483f8806 0x1abc2d588a70d02 0x1a0617f82f68b57 0x17123dbc3df0b89)) (q (w 0x16ac3f148e78406 0x241601084528b57 0x23a2487c0510015 0x246e2298911884a) (w 0xea2490c7c90f39 0xab417b49238872 0x167417e492981b2 0xea2495c2ad0c76))) (q (q (w 0x23d43f4492d87f6 0x1bde36d86f6925f 0x17c43a187b10f31 0x8b413b45f18742) (w 0x24ce35787e89263 0x1e7249ac2ab05ed 0x197c4994937924a 0xe3a2d5c5ab1267)) (q (w 0x14ac40e49398502 0x1e8c379493b9162 0xd6440e493d8e32 0xabc0a3834c927f) (w 0x250e32f87e89283 0x23024a2c65f11b1 0x16ac3eb49478cbe 0x39426a45ab8d6a))))) (q (q (q (q (w 0x197432f889e9293 0x232c33488a69297 0x4b40c4494d9296 0x216a4a8c1a5129f) (w 0x21324a9c65f0cda 0x25564a988a70cc2 0x147a48dc91b08a9 0x255e2028455009a)) (q (w 0x76c2d2820d05e9 0x256e10b826292b3 0x18424aec1a50fbd 0x1e741c7856f0cfe) (w 0x169233fc7330eea 0xabc005495f83c6 0x226c1dd88ac92c3 0x1be43dc871e92c7))) (q (q (w 0x65a38fc1c7053a 0x12c4319496581e6 0xe224b3c47f09a6 0xb4c32c496986b6) (w 0x9fc2d6860c92d7 0xf541ee84d484ff 0x25be49e818892db 0x25c60d180c70315)) (q (w 0x1cca4b9c2c70561 0xe640ca49758e4a 0x2446253891092ef 0x62a4bcc1e10b41) (w 0x25f61c6897b91fa 0x25fe3df87c10eed 0x6424c0c0e10329 0x1fc0c9498381c2)))) (q (q (q (w 0x261e039800a930b 0x1df24c4c6dd0f79 0x263639d898b8efe 0x1e8c3ac498f8ada) (w 0x1c6c3bf875a8eb3 0x1bba4c8c4430eb7 0x1de42b646ef9312 0x1efc3e087349313)) (q (w 0x4fc0a1800a9327 0x265e0a0800a932b 0x1f243b44999827a 0x1caa4cec7751337) (w 0x1f04393499f8db2 0x1dba4d1c6f11343 0x2654432499f933e 0x266c3de49a59332))) (q (q (w 0x26a64c7838c934f 0x1d1a4d5c1370015 0x26b638183a10da6 0x11324d7c46b0751) (w 0x14ec4d749b18776 0x26ce244800a935f 0x152e2a7854b0751 0x153e2a283f70a3d)) (q (w 0x1342493c4f1124d 0x1fc44549b5890e 0x1b5c38c49b79082 0x26e639c82650e33) (w 0x1c5636e871504c9 0x2a4ddc4670751 0x26fe0a489bd829a 0x1d924e0c2990675))))))) (q (q (q (q (q (q (w 0x197c46f47658f92 0x1b6c3d349c39152 0x198442549c58c22 0x19b442449c7912e) (w 0x1b6c38e49c990ee 0x2736336885c9397 0xea24e7c1e105f9 0x137c42d49d18a8a)) (q (w 0x1efa4e9c851109a 0x1b6437a47bf8f82 0x1bd610181ce8db3 0x214443d83071181) (w 0x251e4a3889c93ab 0x52c4ebc0750325 0x276e14381ce93b3 0x2a4eec07f04e5))) (q (q (w 0xe824efc84b13b2 0x197c43849e18e7e 0x197c41c49e390c6 0x198441c49e5905a) (w 0x1b4c38149e7904a 0xafc3a386d3838e 0x1dc13b42bf8742 0x27a6202851e8e07)) (q (w 0x6424f5c0730325 0xa2c4ed49ed81ae 0xd34029834a93b7 0x27c6027835093df) (w 0x9944f9c9250ee9 0x26341c649f58ada 0x27e60a7819693ef 0x134a4fdc22b0015)))) (q (q (q (w 0x1cc41e49fd8912 0x51c00549ff80ea 0x8b41384a018296 0x281603981969407) (w 0x8b42ee4a078296 0x282e03f81969413 0x2836442865b1105 0x283e42486611109)) (q (w 0x284642886611181 0x220e43b86651105 0x2a509c0a90015 0x192c31a4a15880a) (w 0x28662c285d8942f 0x64250dc9b90719 0x1f243aa4a1d8292 0x110c510c775143f))) (q (q (w 0x28963e0876a9447 0x236a513c5850c75 0x1bca514c8cd0b66 0x5cc05e4a2b8eb2) (w 0x202516c2d5096e 0x28be229844d00a2 0x1692518c4050a31 0x78413b4a3383c2)) (q (w 0x11441e38057146b 0x208a51bc07708a6 0x206251cc35b06b2 0x62a51dc86906b2) (w 0xb2c05e4a3d9232 0x205c09088aa947f 0x99449e818a9483 0x88c2fe85da9487))))) (q (q (q (q (w 0x198c45245db87f2 0x47c40c4a458cd2 0xd2a523c8691066 0xbda524c36b053e) (w 0x293606c8a4b8552 0x11541ee842508ed 0x1b5c3d04a4f88a6 0x230c29888aa94a3)) (q (w 0x95c2ee4a53902e 0x10bc3034a55849a 0xe941d3847694af 0x1f263e4878e94b3) (w 0xcf252dc3bf08a5 0xe3a52ec361042e 0x10942084a5f9372 0x298e229845514c3))) (q (q (w 0x384532c1af0321 0x29a6485878e94cf 0xcc60e481cd0661 0x14742908427081d) (w 0x29b6154834c94d7 0x2a016c3bd0059 0x264c1c54a6f80f6 0x29ce3e487bc94e3)) (q (w 0x29d607880eb0015 0x26f605180f11379 0x29de16382cf0699 0xcea53cc24b039d) (w 0x73a53dc38b12ea 0x9dc10f8a7d840a 0x93411a4a7f84ea 0x1b12540c34d06a2)))) (q (q (q (w 0xc37c8a838f72 0x53c3ee4a85838e 0x2a2610b8266950f 0x1f4545c0770015) (w 0x98c478838c951b 0x1b1c3628002951f 0x1b1e1ea83c68d8b 0x2a4607780e90015)) (q (w 0x2a4e36e878f0b99 0x1e7a3c7c78f0b9d 0x1b743c7479f8f7e 0x2a5601484528f1f) (w 0x1b1e22a86c708a1 0x1c5a54bc24b046d 0x1c9e3938a998f82 0x2a5e13b8a9704e9))) (q (q (w 0x73a54dc1710381 0xc1c4024a9d86e2 0x25d41c54a9f860a 0x2a8e4ba833c9543) (w 0x211643882171089 0xea2552c0570015 0x28c0054aa788da 0x1b6e36d872c9553)) (q (w 0x652396c7250f79 0x1542ef4aab80f6 0x100c22a4aad80a6 0x13c02885de955f) (w 0x1d5649087549563 0xb236bc6d70e71 0x1e82016c1fd040e 0x1e400542078dae)))))) (q (q (q (q (q (w 0x14c02781928daf 0x24862a089d08f43 0x122429049d18a32 0x54428e4ab382a2) (w 0x2ade3d18792956b 0x9ca55cc5d10e52 0x9ca55dc24d04a2 0x14c13b4abd83fa)) (q (w 0x2b0610b85ce957f 0x98a561c2c90561 0x2a643c84937926e 0x1cfc3dc875e8f23) (w 0x2a6603f87d08ebf 0x1cfc3a6c7b90e99 0x26ba562c3a107e2 0xa043f249af8a72))) (q (q (w 0x2b2647087e4958f 0x18d2565c5e30d39 0xa5c1394acd8cb2 0x2b461848884959f) (w 0x134c1d884ed0751 0xf5c1e24ad389ae 0x2b5e26b84d315ab 0x135256cc0ab0015)) (q (w 0xcca56dc4f30762 0x121c2904add85a6 0x2b862f1860e95bf 0x1152571c2b305ed) (w 0xec41d44ae58776 0x2ba629d83a895cf 0x135a575c361101d 0xea2576c0270056)))) (q (q (q (w 0x25b42698aef895e 0xec42264af1885a 0x2bd60e6829695e7 0xea2488c91109a9) (w 0x135a57bc4ed09e6 0x2ac0ac4af9877a 0x2bf60e4833295f7 0x2ba257fc4a90751)) (q (w 0x7241494b018a72 0x15dc0c94293852a 0xa5402a8450852b 0x2c0e1178276852b) (w 0x183a4ddc46b1375 0x1fc22a4b05926e 0x2c26237844c960f 0x7a238ec9c50e39))) (q (q (w 0x2c2e17b89c583fe 0x1ef434e4b0d85fa 0x2a0c39f46dd8dba 0x196239fc3a10006) (w 0x1aae3558a8385ae 0xd42587c2ab05f9 0xdb41a74b118556 0x26b64d681c69627)) (q (w 0x15aa58ac3d70785 0xe9c2af4b1793ee 0x15422a455d8aba 0x2c663bf87a48abf) (w 0x134a58dc1ff039d 0xff428f4b1d890e 0x249c4a44b1f8a8a 0x2c8625a86329293))))) (q (q (q (q (w 0x2a591c4830a3a 0x1132592c04d0046 0xf5c2694b278806 0x3d40054b2989ae) (w 0x9cc5644b2b81da 0x1de42b54b2d84f2 0x1484213851c965f 0x2cce06481869663)) (q (w 0x162259ac2ab0c75 0x1f043784b378b3a 0xf7c1ea85a49673 0x2cf64d1833c9677) (w 0x147428c8055081d 0x2d061b3838a967f 0x1956166862f0ca9 0x1da25a1c14f0699))) (q (q (w 0x15a236ec5090dba 0x2d1623084411442 0x1daa5a3c5e30b95 0x143c483876b9672) (w 0x4842874b39825a 0x1e8c3b64b4987d6 0xfac2e885090f26 0x2c11081ce8f27)) (q (w 0xd2a3d1c1e303ae 0x15ba5a5c2cd05ae 0x2d3e0c48b4d8ef2 0x23025a8c11f030d) (w 0x10325a9c8c30d5e 0x135a5aac3a908fa 0x14a42874b578776 0x2d6e2d5863696b3)))) (q (q (q (w 0xe0a55ecabd04ed 0x28ba5aec6c10d66 0x11425afc4530046 0x15aa5b0c055009a) (w 0x2d962868b63933a 0x1df25b3c5f90bad 0xa14306477d9632 0x2da615586349633)) (q (w 0x10fa2d6c5ad1631 0xd3a58cc56f1442 0x2d340c34b6b86a6 0x2dbe230860a96db) (w 0x16825b8c2311621 0x15ba5b9c1db0b6e 0x1ddc2b54b7588ba 0x2de6127823296ef))) (q (q (w 0x2dee0ec832105f5 0x73a3a3c7470741 0x264c34e4b7d8636 0x181c12785de96ff) (w 0x2e0e11889609703 0x2e1615880090465 0x61a5c3c1b701f5 0x101c0054b898ef2)) (q (w 0x1e0439e8b409717 0x2e3e0cc8192971b 0x134a5c8c0510325 0x11325c9c4d10052) (w 0x11525cac451004a 0x2e5e57c83bd0042 0x181a5ccc3610675 0xf142684b9b839a)))))))) (q (q (q (q (q (q (q (w 0x11843074b9d9726 0x2e8601381e8973f 0x2e825d1c2f505ee 0x196417a82f70396) (w 0x26742b64ba192d6 0x2e9e0698186974b 0xbea5d4c323039d 0xc6c17a4bab840a)) (q (w 0x2ebe05382f6975b 0x16825d8c2c7039d 0x2ed62dd8bb383b6 0x2ede32782a30c69) (w 0x1a5a3a1c7430741 0x15a25dcc60b0f3e 0xac1e14bbb8eea 0x2efe2cf8bbd8b42))) (q (q (w 0x169a5e0c3bf0b4d 0x182a473c59f11ce 0x8c2294bc38b52 0x2f1e34482f6978b) (w 0x17025e4c12d067d 0xa8c31b4bcb8406 0x4b42874bcd8c9e 0xfe01f83f4979f)) (q (w 0x134426b80e70a09 0x1d163a283a097a3 0x18da5e9c3fd0a31 0xb3432c4bd58cb2) (w 0x19225ebc6330c76 0x1d7c1d047a98f52 0x2f66511856e8ebf 0x14823b7c77f0edd)))) (q (q (q (w 0x242c3b44bdb82a6 0x242e1d384708ed3 0x15aa5eec4ed1739 0x15c2064b8d971a) (w 0x20fa5efc5d90bae 0xdbc1a64be18a72 0x2efe2e28bbe97c7 0x2f961a0824d0465)) (q (w 0x13425f3c0a50015 0x2f9c2694be98776 0x2fb61d5844297d7 0x28fa5f7c305071d) (w 0xe145644a3f813e 0x1aae25a86aa9593 0x2dea5f8c0731605 0xe145964b7b81c6))) (q (q (w 0xa5603a8294965b 0xa367c6cf0005 0x1b2400146d18da2 0x1b2e36580028d93) (w 0x71a001c6cd0005 0x1bec0e346cd8df2 0x1bee37e81c68df3 0x71a37ec6ff038d)) (q (w 0x1c8c16241c78e02 0xe863a083a0858b 0x19ba37fc7af0cdd 0x1eb433747018f66) (w 0x1bae3e086ea8cdf 0x1e0a376c77f0dd9 0x1ee436f47238f72 0x1c163dc87048dbf))))) (q (q (q (q (w 0x19ba386c7b90e19 0x1eec3c2466f8f72 0x1c3e3dd870e8e83 0x1b223a7c7bb0e9d) (w 0x1eec37c46c98f76 0xe863dd83a08df3 0x1bea365c7b10d95 0x1ec43a146fb8f62)) (q (w 0xe3cd80028e87 0x1b3a37ec79b0df9 0x1dcc3a246cf8ee6 0x1c2e398870a8e8b) (w 0x1b42389c7310e25 0x12ac32a46d18e62 0x1cc60028a368cab 0x73a3b9c2db039d))) (q (q (w 0x28943ab477f8c9e 0x1e160918b988f07 0xbf23cdc2ed12e5 0x9440e747ad8046) (w 0x1ec61ac838a8f5f 0x2c323d9c0530469 0x2a023dcc007014e 0xe323ddc0090156)) (q (w 0xcdc2e747c18e7a 0x28de103860e92e7 0x2c825ccc3ff0a3d 0x12ac31d4b218952) (w 0x28ac0c44bf38c6a 0x10425fbc44517eb 0x114c2268bf980a2 0x34406686d097f7)))) (q (q (q (w 0xd9436940cd8316 0x2ff60a5800a81a3 0x48c34e89a70a1d 0x2a5ffc3610a62) (w 0x1140bc4c0183ca 0x1a72601c1370326 0x29c24746ef8dde 0x301e056848e980b)) (q (w 0x2ea604c5810c75 0x5e40be809b05aa 0x8342e24c0b8322 0x303e0278234981b) (w 0x18da51bca370719 0x304e14c8c1188f2 0x302260ac00702b1 0xbda604c29908f2))) (q (q (w 0x1a0260bc2ad01d2 0xf0400546818532 0x135a60cc14909ae 0xf0426b4c1b8916) (w 0x307e39e838a983b 0x30862f183eb0db9 0x1112611c76b0a19 0x23f41c54c258eb2)) (q (w 0x30a61278606984f 0x1352615cb810bad 0x1d143c54c2d8182 0x30c6071800a985f) (w 0x145c5b08b950015 0x30d60db89809867 0x26b21bdc37b039d 0x26b22f6c5ed0bd6)))))) (q (q (q (q (q (w 0x1efc34c4c378bd2 0x30ee2f1860a9873 0x30f61f481190a3d 0x134a615c4031855) (w 0x81c3084c3f88f2 0x14c42864c41871e 0x2b43dc4c438242 0x311601284d68f73)) (q (w 0x11ea623c1ab162d 0x117422c875f8ebe 0x312e1f585089893 0x4c1d74c4d88f2) (w 0x31464c58568989f 0x314e00986d10e95 0xea262ac0e109a5 0xe2a62bc5550aae))) (q (q (w 0x1efc34b4c59835a 0x31762f1869698b7 0x14241d5847909a1 0x29c2494c5f91c6) (w 0x17ba630c4d509a2 0x16d42cf45ef8f32 0xc840e74c63876a 0x319e1da859e98cb)) (q (w 0x10fa634c58518c5 0x2f5a627c441189e 0x16142eb4c6b8b0a 0x194423f863298db) (w 0x31be07384d48ca3 0x103a638c6530c69 0x29c005440f8852 0x17d41fe85d698e7)))) (q (q (q (w 0x110c01f843e98eb 0x307607a8c1c807f 0x134263bc6d30f19 0x25fc2b54c79876a) (w 0x15aa63ec69b18f7 0x32061c58c7f931a 0x2b7a641cb2117ad 0x102428f4c858286)) (q (w 0x73a644c153190f 0x28fc0894c8b859a 0x323e1f48440991b 0x1682648c085032d) (w 0x8d2649c5a707b2 0xd3264ac35106ee 0xd646234c97828a 0x31b42138bde988f))) (q (q (w 0xf0426a4c998b0a 0x32764c481869937 0x8c464fc141069d 0x39406d800a9943) (w 0x329605482f69947 0x329e142831112d1 0x1a6a3ddc0ad0f75 0xa141c44ca986a6)) (q (w 0x191c32285ed0622 0xd3a2f6c69d0d36 0x182a322c36d044e 0xed46304cab8bd6) (w 0xb3c58d4cad874a 0x32c615582f4995f 0x45408b809b0179 0x32d61bb81ce9967))))) (q (q (q (q (w 0x61a65bc0f10015 0xdcc65a4c239846 0x1eae36987aa996b 0xea265cc02118e5) (w 0x30a265dc5470a86 0x30a62eb85df0866 0x135265ec0f11935 0x1d344f04cbf81e2)) (q (w 0x1352661c03f1983 0x30bc2d84cc5876e 0x15b44bf869c998f 0x79a664c53706c2) (w 0x332e2d0859f0056 0xbf417d82c70565 0x333e07781e5199b 0x33461da84f909a9))) (q (q (w 0x65c26a806517d9 0x334e2fa85d697db 0x335627c84ef0751 0x319a66bc5b90b3d) (w 0x3d464d4c678b72 0x14cc26d856899b3 0x140427f83a899b7 0x12bc21688e889ff)) (q (w 0x23a619681ce8a03 0x147266ec35b0715 0xd6c1c64cdf827e 0x2d9e1fe8b6699c3) (w 0x338e366870d0435 0x2a672c5a90b3d 0xaa417e4a6d94da 0x33a6026800a99cf)))) (q (q (q (w 0x2a675c59905f5 0xd6c58b4ced8552 0x33c614f81ce99df 0x26742874cf383b6) (w 0x33ae3488cea99eb 0x1a6a5e3cbc70c69 0x123431d4a7194e2 0x287c4cd8c5e99ef)) (q (w 0x307e1a98c1e98bf 0x146267cc0c7030d 0xdea67dc4330852 0x10b41d4437b86fa) (w 0x33fe155834c99fb 0x18da680c4611875 0x18d2681c64f054a 0x2e8a603c633180e))) (q (q (w 0xeec2cf4d058556 0x3426253883e9a0f 0x1352685c3f90751 0xfca482c3bd120a) (w 0x15b21f9c9e10e9a 0x12ac41f474d8f6a 0x243c2294d0d896a 0x344617f86929a1f)) (q (w 0x147a689c2d70699 0xec46304d159976 0x13c2284d17874a 0x346e20385df1a33) (w 0x1132684c4af1a11 0x3040c54d1d8766 0x195632a86ac9a3f 0x30ca669c3f919a5))))))) (q (q (q (q (q (q (w 0x100c41f851f0156 0x34861d2855a9867 0x348e14182850da5 0x1c7a692c0d30315) (w 0x54c0054d27856e 0x8c0f34d2982a2 0x1ea63a287a89a57 0x1922696c42715dd)) (q (w 0x127c3d446498f56 0x54c5b842c38586 0x34be20384508f57 0x34c624580ed09a5) (w 0x11fc699c64d0c65 0x1a7416186969a6b 0x12340a885208587 0x34e61fc844c9a6f))) (q (q (w 0x2bca553c469154d 0x122c2694af388da 0x26c45fc84529a77 0xe9c2814bf98776) (w 0x1540c945038746 0xec45fd4d3d88aa 0x350615783509a7f 0x18d257fc42715fd)) (q (w 0x1df42b74d438532 0x172a6a3c60b1a8b 0x8642e843f187e2 0x35260f28bc08433) (w 0x16926a5c48d19bd 0x124a6a6c1e5077e 0x29c5f44d4f894e 0x2d5a6a8c3bb09aa)))) (q (q (q (w 0x239a6a9c0ab0146 0x335a6aac59f07c6 0x7f40f34cd78766 0x356621783a89aaf) (w 0x18a6adc77d0c21 0x35760bc817b04aa 0x6426afc9610699 0x267c19e4d6181d2)) (q (w 0x35961d884d09ac7 0x6526b3c36b039d 0x8242e24d6981be 0x10ac0314d6b87c6) (w 0x35b6091850c8857 0x19626b7c58511cd 0x31ca34fc69f1736 0x78c2c34b9b804e))) (q (q (w 0x65a6b8c22d04ea 0xef426a4d7381e2 0x177430a82729aeb 0x33be2948cee9aef) (w 0xafa6bcc22b069d 0x7dc121841f0942 0x1352121c16102be 0x14dc5c642bf89ee)) (q (w 0xd9c29b8b168943 0x35ee189885a971b 0x2f626bec0e10fe1 0x134c26b84d90756) (w 0x360611683509aff 0x360e294898f19c1 0x216c4e984eb1af9 0x16142ef49d38aca))))) (q (q (q (q (w 0x36161b0869c9afb 0x361e26a84a71235 0x33826c4caf9077a 0x8c41a84b7f96fe) (w 0x363603b84509b17 0x363e27583131901 0x2a726c8c8f104c5 0x4a43684d9386ea)) (q (w 0xd8c1c54d95824a 0xb0434d4d97861a 0x1b326ccc3630716 0x33826cdc27b04fa) (w 0x13526cec35b1546 0x4ac3674ae795ce 0x26742854d9f824e 0x15341d44da18ada))) (q (q (w 0x14ac6234da38aa2 0xd54185838a9b4b 0x9ec13e81c69b4f 0x36ae16483509b53) (w 0x5141a74dad869e 0x8c1358d569b5f 0x355e2458b5684d7 0x18ca672c58119c9)) (q (w 0xd3a6d8c4b1094e 0x33d42b44db3845a 0x16146d84cf5825a 0x36de14482729b6b) (w 0x123a6dcc07708a9 0x7ac13b4dbb894e 0x75c0e74dbd957a 0x370601582769b7f)))) (q (q (q (w 0x1462574c4af15d1 0x16826e1c51f0156 0x6cc0c94dc583ae 0x30126e4c1391b8f) (w 0x26742844c05894e 0x10326e6c56b1b97 0x177c6e7c5d90852 0x374e51084409ba3)) (q (w 0x2e026eac2af0699 0x18d25c0cc6d0b0a 0x1a5a6ebc2a50c9e 0x9426a467d8cfa) (w 0x75c1384dd9832a 0x359e1b68d669bb7 0x37761a780a90695 0xea26efc1210311))) (q (q (w 0x28c6744de18766 0x275427e87fc9bc7 0xe343eb49d5860a 0x29743968aca9bcb) (w 0x248428e472d86c2 0x1404026851a9bcf 0x37a6202844d08aa 0x134a236c46d0899)) (q (w 0x2e6c26a4deb9552 0x1c741324ded89a2 0x2b8410b89368e3b 0xea4257851c926f) (w 0x37c6551838c9bdf 0x9446f9c2c90705 0x37de6a784d49beb 0x148428f84a919f9)))))) (q (q (q (q (q (w 0x18cc16682b099fb 0x29842294df98c76 0x73a6fdcb0714c3 0x14c54b4dfd849e) (w 0x244648884529bff 0x18ea50ec0eb1439 0xb3431d4e01890e 0x2a12701c4870c66)) (q (w 0xac431d4a85847a 0x1412702c4871c06 0x2cc46f74e078216 0x38260f082fa9bdf) (w 0x2c1a147c28f0381 0x7fc02b81eb0776 0x2c1e03f827504e6 0x79a69ec0751a79))) (q (q (w 0x382e2cf85a70406 0x1fea6c3cd8709ad 0x27544284e0d835a 0x2be425384d493ab) (w 0x10cc3034e0f877a 0x384e39383389c23 0x2de62ef8b790bad 0x169270ac0eb0321)) (q (w 0xeec2d34e1787c6 0x11441ea8cfc9c33 0xed41d44e1b88aa 0x387e1dd8e0a9c3b) (w 0x7a40e581ff15c5 0x1df42b84ae3999a 0x1c34366457195c2 0x388e21684769c43)))) (q (q (q (w 0x2d5a5f7c28117dd 0x24461dd8ae51222 0x1692478c8f104c1 0xf6426a4e258776) (w 0x96402c4e2787c6 0x9456a4e29849e 0x181a56ac4d709a6 0x8c6664e2b84ae)) (q (w 0x942d34e2d95c6 0xed46f74e2f8046 0x13526f7c4d709a6 0x153c1d44e31876a) (w 0x38d626c84d49c67 0x34fe1d1896d1a7d 0x147a71bca390fa9 0x169a71cc13b0a92))) (q (q (w 0x32541a64e3b8052 0x1244254851e992b 0x2407d4e3d97b6 0x2a440cb4e3f800a) (w 0xbd40778be69c83 0x12a42484e4385f6 0x391605386368923 0x391e1d484831bcd)) (q (w 0xf1a724c3b31c2d 0x192c5b44e4b87b2 0x176421485de9c9b 0x394603787ce9c9f) (w 0x19ac4244e538fb2 0x223a72bc87d1cab 0x231a72cc84b0cd6 0x351a72dc8570cd6))))) (q (q (q (q (w 0x19ac45c4d4788c2 0x374c2b74e5d90a2 0xd9c40b4dd388c2 0x19a4335884c9cbf) (w 0x227c33688529cc3 0x2a1c0c84e619cc2 0x6643fd81a3105e 0x20ec09c8190950f)) (q (w 0x14ac40388230346 0x15bc0cc8a870a52 0x2fba543c4610ad2 0x29443064e63835a) (w 0x20ac08f88109ccb 0x14dc2b54e6790c2 0x39ae0638a3c9cd3 0x226a736c5f70bb1))) (q (q (w 0x22a2737c84f0cda 0x25743eb49cd939a 0x39ce33488c69ce3 0x39d6412866b1065) (w 0x39de466866b10b9 0x110273cc66b0fc1 0x19a44474e7b88c2 0x39fe14088749cfb)) (q (w 0xd3a739ce731145 0x38ae72785d91c56 0x3a061ee83df0d25 0x3a0e43a806f1051) (w 0x3a1610d86cf0e21 0x652743c14f06a1 0x1102744c0dd00f2 0x2c941384e8b8f06)))) (q (q (q (w 0x1cc36b4b2584e6 0x261e4c381928daf 0xd3a746c21f039d 0x52c1a74e8f93f6) (w 0xd3c6ee8b249d23 0x73c74ac21f1d27 0x145425484929d2f 0x77c07182fc9d33)) (q (w 0x18d45f9896a9d37 0x315408581949d3b 0x3a8664983c29d3f 0x1692751c3db0069) (w 0x169a752c3e507b6 0x16142d04ea78b0a 0x3aae167834a9d53 0x3ab610281ff04e1))) (q (q (w 0x37fc13b4eaf839e 0x3ac6254848e9bff 0x2a5a759c0a905f9 0x176275ac2770446) (w 0x2aec1a74eb78bf6 0x3aee0e78eb9843e 0x9ba755c2c71d55 0x208a75ec20503fe)) (q (w 0x65275fc5290a56 0x307456a4ec1836e 0x3a7e06f8e9e9d87 0x1f42762c317039d) (w 0x121c0ac4ec7843e 0x3b2e18a81ce9d93 0x3b3641084eb0fd9 0x3b3e45a84eb0ff5))))))))) (q (q (q (q (q (q (q (q (w 0x248a2e1ce270b85 0x1a24319492388ea 0x2afc0cb4ed189a6 0x1b4c3c48582957f) (w 0x3b561f5843e9da7 0x385276bc3eb0881 0x122c56b4ed9826a 0x38560a38e149db7)) (q (w 0x3b76576802b1bed 0x3b7e0788079032d 0x14241d58c250ed9 0x3b860ef82fc984b) (w 0x341a771c52916c9 0xea2772cd510d22 0x37dc7614ee78902 0x53c005807b004a))) (q (q (w 0x53c1a74ec38296 0x3bae53b81ce9dd3 0x22da765c31b1d95 0x3afe75f88150a6e) (w 0x52c0c9804f069d 0x3bbe6d88bd69ddb 0x1cde0c987370699 0x1cda778c20514f1)) (q (w 0x16a42d047379dda 0x37461168dd09ddb 0x3042779c22d0bbd 0xe942b04c118c7a) (w 0x3afc5294ef58746 0x3754055863694a7 0x3be62f188349def 0x3bee2698b9301ed)))) (q (q (q (w 0x3bf6010802704e9 0xa3477fc289039d 0x95c1298e949e03 0x10240a1851e9d2b) (w 0x176402b85d69e07 0x11cc1d184749e0b 0x11d6029834c88e7 0x8da783c4610ad9)) (q (w 0x3ab4784c275009e 0x3c2e10281ff0392 0x5526d7c3791b5d 0xfac287415580aa) (w 0x3c3e0a2851c9e1b 0x1a4410683e30b89 0x74c0e2829c9e23 0x25436787090e42))) (q (q (w 0x98c19c833d0022 0x1ccc492872504c2 0xcf20e2c2170712 0x249439282630076) (w 0xe240e287330077 0x85c01d41c5842e 0xa7610b85cc8077 0x2472390c529105d)) (q (w 0x1682789c3e307ae 0x17146654f158b76 0x3c660e482231e2f 0x3c6e1e18007091d) (w 0xbea78ec4090015 0xe9c2064f1f8d1a 0x17d42da83a89e43 0x3c9620184509e47))))) (q (q (q (q (w 0x1ff2793c0ef0015 0x2302271c4df09c6 0x138e271880509c2 0x3ca644e84eb0ff1) (w 0x3582795c4eb0fdd 0xaca759c0e91d66 0x3cb6166862f015a 0x229a485c3a51215)) (q (w 0x2222794c4e31e52 0x2a797c7f709c2 0xf645ce4f3181da 0x13844004f3389a2) (w 0x13c1384f359176 0xbd405282b29e6f 0x7540e74f3985f6 0x3cf61f080349e77))) (q (q (w 0x9d279fc02b1d45 0x80c13a4f379e6e 0x28044b24f418412 0xe8c20888ec9e87) (w 0x33e60cd8cf89e8b 0x2f9a525c0e91495 0x3d1e1a6834f0456 0x4527a4c1f5198d)) (q (w 0x1f3a79fc4d51e7e 0x1184425495d92ba 0x84c2ee4f4b90ae 0x3d3e037884a9e9b) (w 0x26a27a8c4610add 0x2ba24d4c3590356 0x132c6024ae989e6 0x3a660558e98980b)))) (q (q (q (w 0x1f5a215c04b0855 0x15d414a4f5392ba 0x3b8607a8ee0852b 0x333a4eac38513a9) (w 0x145834ccf800e 0x2e360d58b8c960f 0x21e04380050111 0x3bda044c4f91a2d)) (q (w 0x6b46c74d17855e 0x37ee03f8dfa9b1f 0x2b32302c24f0c09 0x846224acd97e6) (w 0x3bde0ef8ccc988b 0x6527aac66910d1 0x16145de4f57804e 0x3d040e74bbd923a))) (q (q (w 0x65c0028c149eb3 0x3d6e2018e1a982b 0x2ffa7aec98b0ad5 0xdf47654f5f87d6) (w 0x3d8e16482f69ec3 0x2ea27b2c02105f5 0x1efc5654ba98632 0x4d46b04f678eee)) (q (w 0x3a415682fc9ed3 0x3db62f185cc9ed7 0x37ec7a2cf45078d 0x3dbe13987d09bf7) (w 0x2c927b8c69b0fd5 0x324c2e24f7380a6 0xeac5194f758b42 0x32946b04f778b52)))))) (q (q (q (q (q (w 0x4dc0c94f7981d2 0x3df629587dc9ef7 0x2e6672389211731 0x642723c6310b11) (w 0x15c1194f7f81be 0x16c27c0c5d90bae 0x77c0054c7798ee 0x393c3034f839c86)) (q (w 0x3a842d34f858bb2 0x32960748ca49d43 0x3e1e00284070d8d 0x3e0c5488ca51415) (w 0x162c3188520994b 0x3e2e1f585109f13 0x55a7c6c3eb0ba1 0x840414f8f8146))) (q (q (w 0x2a7c8c2751e6e 0x269c34d4f939e6e 0x4f40054f959886 0x3e66051834c9f2f) (w 0x73452487b30699 0x39c17b4f9b86d6 0x3e7e1558e9c9f3b 0x3e8656681db0b0d)) (q (w 0x2bda7d1c2ab1962 0x7f46584fa58aa2 0x12ac32b4fa79a0a 0x1cbe37e872e9f53) (w 0x37741a7805502ad 0x3eb624386329f57 0x1b427d7c4871725 0x3c1a08dc11d0236)))) (q (q (q (w 0x51428f411d9ece 0x3ec62048bda9ecf 0x1e7e565879f15c1 0xd441a7837519e1) (w 0xdc414f83489f67 0x3ede1f485dc9f6b 0xd227dcc2ab0695 0xbea1a4c36f027a)) (q (w 0x9c17b4fbb8052 0xbda7dec2ab1962 0x3efe01381d919e2 0x1d1a7e0c77d15c1) (w 0x846f14fc39a46 0x135c1eb8aee9bc7 0x3b847984aef89a6 0x3f161e085a49e63))) (q (q (w 0x8c7b24fc78b0e 0xaac14f86569ecb 0xd440268aba8caf 0x3d940054fc98696) (w 0x3e1412985d89f97 0x3f3e07682f69f9b 0xbea7e8c1e105e9 0x1a6a679c2f719e6)) (q (w 0xbea608c50d1822 0x5445924fd381ea 0x3f5e0798e089fab 0xd32757ceab1d5d) (w 0x344c5b44fd986e6 0x14c02b8ade9a27 0x35466a8800a9fb7 0x37727eec5e31001))))) (q (q (q (q (w 0xa8417a4fdf843e 0x3f8e33188ac9fc3 0x253c7f2c11f1029 0x198c4344fe78312) (w 0x3fae10b87e29fd3 0x3fb644683eb1155 0x23227f7c6630fcd 0x3fc67f788530cce)) (q (w 0x23447f9c6631189 0x3f960968fe49feb 0x3cda7fbc3eb1671 0x1fe27fcc00b03d6) (w 0x1ffa3fcc0d3018e 0x19ac4564ffb8cd6 0x198c33388529ffb 0x40060d487ca9fff))) (q (q (w 0x400e46e866710b5 0x400c32d866110b1 0x400e32d88c090b3 0x4b44045005917e) (w 0x48440650078246 0x209c0648862a013 0x324426500b8fe6 0x212a3fcc7f90fe2)) (q (w 0x1f7a426c8551dae 0x24f44a7500d8346 0x27cc131500f84c6 0x4046332888893e7) (w 0x1f9c809c65b0fd1 0x2cc4577851ca02b 0xf8c4da5017890e 0x1014799501987b2)))) (q (q (q (w 0x18dc2cb80a50016 0x12d45908faf136a 0x2b7c80c83a91a5a 0x121c28e8b31202e) (w 0x3c1c03787b49e67 0x406e0378444a033 0x1342ee86a50a3d 0xd4280ec409009e)) (q (w 0x54c11885df1c8e 0xa946384e4797b6 0x3ade1138eb6a03f 0x12341a885d51669) (w 0x2da2810c1511a6e 0x3ee2811cf9f0d0e 0x12c44b55025844e 0x31145768930a04f))) (q (q (w 0x840c85029890e 0xa041c6502b8326 0xc140d0838aa05b 0x176430a8fcca05f) (w 0xbf401189768c2b 0xbda4bbc0ef05ee 0x3912818c2ad1c8a 0x10dc3034e4597ce)) (q (w 0x16440fa85b0886f 0x40d6037888ca067 0x310a81bc06f1485 0x238444050398ed6) (w 0x178c14e503b958e 0x1ffc0d08832a07b 0xdb41128fb88fff 0xd9c2988f94a07f))))))) (q (q (q (q (q (q (w 0x23a619388e89f2b 0x134a820c2ab0c6d 0x73457e5043814a 0x41166b1850e95fb) (w 0x3162823c5330e89 0xd8c06850498626 0x412e4d5819281a3 0x32aa39bc7370321)) (q (w 0xabc67b4cab88c6 0x413e0298b4aa09b 0x414629a85330e8d 0x2d2a6a1c63d1a85) (w 0x32c45668b9b0462 0x2da41558b35126a 0x139c5ba49359f3e 0x411e29a904696eb))) (q (q (w 0xbea709ce1304c1 0x41560f2905381c6 0x3b4a82bc6211e71 0x2f0231fc63f0c8e) (w 0x3bf47c9464783c6 0x31da5e0ce0903c2 0x440e94ed383f6 0x15ba008c26104c6)) (q (w 0x4166232860b07a6 0x2f0470480a505e9 0x3dd4104820d1783 0x15a282dc97903c2) (w 0x1184562467d8cfa 0x2b1629485350a66 0x2b127e4c22b1f91 0x262c5658ae120b2)))) (q (q (q (w 0x1ce439d87bf14a2 0x2b162f1838d0e6a 0x41764b08f970699 0x424f6c13513d9) (w 0x61a382c6cd0e0a 0x8bc381505f8182 0x4186650800a8e07 0x17c2831c48d1569)) (q (w 0x8bc13945f18842 0x1dc13950659562 0x4142834c22f20cf 0x1d2c1d7506b8da2) (w 0x110a837c6d120db 0x10247234f779eee 0x41c603e8a969c8f 0x1f4839c1df04e9))) (q (q (w 0x41ce7b29072a0eb 0x2e5283bc4051735 0x39b40e750798806 0x1f1433d8f5ca0f7) (w 0x3202538c69b14e2 0x29c653886750ce6 0x1f2419e8c3d0ba1 0x10142284c3d8e4a)) (q (w 0x2c0118b0e9903 0xe541cd8e929ebb 0x41fe09486c4a0fb 0x161478ac1d71e29) (w 0x17be37d85eea103 0x420e2fa83fd0bb9 0x421631d8bf3091d 0x30463df8a251821))))) (q (q (q (q (w 0xd2843c06504e9 0xf3c39f508987ca 0xe4252808d001e 0x15ac2b6869b083e) (w 0x5840af8189030e 0x1bb436c898b0f7a 0x14dc19d872b0e4a 0x327201cc361023e)) (q (w 0x3f0a20fc12d0a52 0x1dac5a4473f88c6 0x422e47d81889f87 0x412a846c52b1ad9) (w 0xb7c19d504b9d12 0x388c228508f8716 0xb9419c4e2391da 0x4246492872504c2))) (q (q (w 0x25a416f82e11c25 0x25a61ad90910e66 0x1b34092c12520fd 0x41fe294869a9c27) (w 0x424603580670d9d 0x183c30683d10b61 0x20b22d8c241048e 0x24f413150938ff2)) (q (w 0x14a40968c10a12b 0x426674e82f6a12f 0x177c55880531c35 0x4b44e09096a137) (w 0x42761f58bcea12f 0x177284fc2230bb9 0x173a850c24b04a6 0x85c2f1803b158a)))) (q (q (q (w 0xa041c687330f92 0x85c19c403b86b6 0xce404a8d26958b 0x3044834095867a) (w 0x2f060f08bc09a4f 0x2a452c65b1149 0x8345d950a381b2 0x42961518c709767)) (q (w 0xbd2853c25d0525 0x253a854c2c9059e 0x92c5d850ab80de 0x2b061f58ac09763) (w 0xcf2856c1d51e71 0x1c9e10b895b0e4e 0x237632f866511b9 0xd3c3c083530f81))) (q (q (w 0x1ed42b747c18ade 0x327e1158c9ea15f 0xd341a8824d0705 0x1b2c3738132a163) (w 0x62c49e82668267 0x1b9e03e82748d97 0x1f427accf590fa1 0x9d43e850b3845a)) (q (w 0x42de29487dca16b 0x2e2285cc2710fa1 0x2e265b2856b0986 0x2e2425e84c11845) (w 0x308e33687d29713 0x5fa1b4c72f06d1 0x17f42ee472f8092 0x42ee1b388108bfb)))))) (q (q (q (q (q (w 0x1f3285eceb90fa1 0x19943f350bf86ce 0x430e11385fca183 0x1f92862c07d04ed) (w 0x1f92863c7d91e0e 0x432e3ec90c988c2 0x1692866c9fb06a1 0xa943f350cf8b76)) (q (w 0x434e25a8656a1a3 0x1f2a86ac9fb0fa1 0x43663e990d7860a 0x1fc27a7cf4f1049) (w 0x1fd26bdca9f1af6 0x1fba54fca9f15a2 0x32e25d87f90196 0x62a568ca350fa1))) (q (q (w 0x437606490db80de 0x1b8286fcd0b0bad 0x324a370c0d50d92 0x367c6d450e183ba) (w 0x439633087d2a1c7 0x174c20750e78fd2 0xa045cf440f80ae 0x43a620485dc973f)) (q (w 0x37963c0873d1bc9 0x43ae5cf877d1e0d 0x3c1a876c2811d05 0x2d626adc4611ab6) (w 0x42dc3f550ef87d6 0x1dd4879c56d21e3 0x43de1408d5aa1eb 0x20ea87cc1890f9d)))) (q (q (q (w 0xd9c46d47218e42 0x48445850fb903a 0x263449c50fd903a 0x1f4a880cf0721ff) (w 0x19843f451039cf2 0x14ac7e18ddea20b 0x4426291856ca20f 0x1f9a4fac1d113e9)) (q (w 0x1bdc6ef510b8cb6 0x2e260968b88a21b 0x1faa887cc230fb5 0x43c42b5511186b6) (w 0x445633487e0a227 0x204288bc3590f99 0x3ce288cc88b0246 0x250c3ed4f3983b6))) (q (q (w 0x446e10b887e9287 0xe3c0e882ff05f5 0xd6c84b511d84ca 0xe3412f833ca23f) (w 0x208212fc73b0e56 0x32c2890c80b0cc2 0x16a4308512383b6 0x449e22b8c9ca24b)) (q (w 0x44a6002800702ad 0x43ea452c8a5114d 0x3f62453c38b1272 0x41427ecc1cf19e2) (w 0x1c0ad512b81a2 0x4b43ea415b800a 0x44be336884aa25b 0xbea898c0b50219))))) (q (q (q (q (w 0x14a45c451338402 0x211642288d2a26b 0x40da89bcd9520a1 0x1c5289cc2e105c6) (w 0x1c5651e873305d2 0xf1289dd139071e 0x196c44a513d800a 0x45062948a70a27f)) (q (w 0x23ec4d08733211d 0xa8c7ce508f8de2 0x19844275143862e 0x451e0ff85a0a28b) (w 0x14228a4c66d0fb5 0x6ac3e6514b8ed2 0x453e7298262a29b 0x22928a8c1471801))) (q (q (w 0x38c85148a591ba 0x3006600858691bb 0x224a851c5291199 0x23628a9c8910bc6) (w 0x199446451559e0e 0x20ca44fca45113e 0x2042522c8390cba 0x14a445751578356)) (q (w 0x9540bc515991aa 0x44cc08a515b8702 0x7740e751338642 0xea42fc90dea2bb) (w 0x457e0cf880ea1bf 0x2d225e4c2171791 0x269c34b4b498a56 0x458e0378266a2c3)))) (q (q (q (w 0x1f4a8b2c11f0311 0x44343b851678cce 0x234a5a4cb49033e 0x377a886c871042e) (w 0x22d28b4c52b1312 0x3fac3ea5145a28a 0x8240fe85a0a2d7 0x45be0cf87cca2db)) (q (w 0x43e28b8c1e71ee9 0x45bc3e751738dee 0x21b410b88cea2eb 0x1fac49b87e4a2ef) (w 0x237a8bcc7d50fc6 0x21528bdc85d0cc2 0x3dc28bec7eb15c2 0x32347ce4f718f7e))) (q (q (w 0x1bc4134c8d81ce 0x45a43ee517f90c2 0x460e0cf8b50a303 0x4616423866110e1) (w 0x15aa8c3c9cb04c5 0x43e28c3d1870f02 0x43e6131871b0db2 0x2c128c4c1d10421)) (q (w 0x1f32582c2130bc2 0x44543ed5181a302 0x178430787e4a317 0x463e3368856a31b) (w 0x21428c8c7bd1595 0x197c45a51938cda 0x200c0d68880a32b 0x6940d187f4a32f)))))))) (q (q (q (q (q (q (q (w 0x6940d687eea333 0x1fcc85587eea337 0x23628cec7f70ff6 0x1fc28cfc8570cc2) (w 0x43043ed4ffb9ff6 0x468e0d187caa343 0x1fb28d2cf8f05ed 0x20228d3c1a3033e)) (q (w 0x469e8d387ef0352 0x46a63fb84eb112d 0x46ae44786631129 0x46b644b865f1111) (w 0x15ba8d7c65f0fb5 0x42ac3ee51b1a196 0x46ce3c086f70faa 0x42ac8dac4eb10e1))) (q (q (w 0x467676791a9233a 0x250a479c8f30ad5 0x465444d51b7863e 0x3df67be87cca32b) (w 0x31b2800d0010f99 0x237a8dccd7d049e 0x1fca8ddc80709d6 0x14dc41051b5a36a)) (q (w 0x204429b8898a37b 0x468e8d187cea37f 0x470646d85371039 0x470e40384e11151) (w 0x225a8ded1bd11bd 0x1bc6ef51c5a27e 0x24228e3c8231132 0x15ac2b691a908c2)))) (q (q (q (w 0x19a445651c98aca 0x19a4466489b9136 0x454c44c51cb9152 0x25164a288a2a39b) (w 0x6a640181a91039 0x473e44c91530d39 0x5dc0be84b70175 0x14a45978906a3a3)) (q (w 0x475635d87e8a3a7 0x1aec45251d78cbe 0x21848e9888aa3b3 0x394c86590aea3a7) (w 0x24d62c28934a3b7 0x2c3a8eec36d2049 0x18c461451df8042 0x38028f0c51f0a42))) (q (q (w 0x3dd4635896705e2 0x2b5a8f1c4870b0a 0x479617d84d70056 0x148c0c387792391) (w 0x47848f3c5190232 0x47a42048be6a3d3 0x2e8c8f280c101ea 0x1f6c35d848723c6)) (q (w 0x3fc0d191d70d7e 0x479c29051e984ba 0x26d426c91daa3cf 0xbd431d80c10b3a) (w 0x399a8f5c48705ee 0x1bdc0c5818700de 0x47241da87811976 0x3ccc29182f10b4a))))) (q (q (q (q (w 0xffc02a8b3f202e 0x121c60e800b23ce 0x167477751ed855a 0x30417d8b1d09ae) (w 0x1aec24391eb23da 0xe942588b9ca3d7 0x161c7d68bd723db 0x1aec24391eba3d6)) (q (w 0x475c35f91e90fb6 0x25aa8f4c0ff0346 0x35fc3ec51eda3da 0x18dc1768e532196) (w 0x2cfa8f6c48723da 0x47be4b583a7096a 0x146412d843315dd 0x405c7ed8055008e))) (q (q (w 0x73c15682ed0016 0x30748f191ef0c6e 0xe5c1c8848723da 0x47a418a831f0fb6) (w 0x11e8eb81a30d7e 0x3e128f4d1d70fb5 0x2eb417d8be71fb6 0x7240ed8c1d0b0a)) (q (w 0x479a8f6c4870636 0x30407a80ed1e3a 0xc6c35d91ed23ca 0x1aec8f54f1d890e) (w 0x1afc8f484871e3a 0x68c07f80470636 0x3048938b60808f 0x7a45d182fb17ce)))) (q (q (q (w 0x34344b54f1d8232 0x2c5788b60a24f 0x449c31b82ad05da 0x1aec8f185231e3a) (w 0x100c41f8b9715be 0x2a41fc4870d7e 0xeec5f480ed1bd2 0x380278ecc1d16ae)) (q (w 0x2c847d78a3117ce 0x161c5eb8db112ce 0x20fc35d8f1d224f 0x343432c483f890e) (w 0x478e52b85dc9a1b 0x40c40058fdb16c2 0x100c56f8b971a1a 0x1aec78e9127090e))) (q (q (w 0x20fc0e581c90636 0x11c35f87db090e 0x11e8eb81a304ba 0x15ba41fc5292031) (w 0x343686587d92366 0x46d48dd841f1d9d 0x449e5ec87d89e3b 0x474a479d0f111e5)) (q (w 0x135a8d9c8992352 0x479e17d91d38b3a 0x1e0437b919d1a19 0x1aec0d180ff11e6) (w 0x1f8a686c0470d7e 0x1b6c3ee87d51792 0x22da8ced1130f02 0x1fa28f5c873025a)))))) (q (q (q (q (q (w 0x68c8ce91ed89d6 0x43d28f7c299233b 0x241c3ee50f591f6 0x2d7c22b87d521ea) (w 0x9745d182f50776 0x16943db8a2ea1eb 0x18c426851f18776 0x115452c8ab11206)) (q (w 0x444a8f9c407145e 0x62c47d877523da 0x11dc697911380ca 0xec40e782290bfa) (w 0x2c8ce840723e6 0x97487a82990546 0x3040d180ff0aca 0x34343ed80ed01ea))) (q (q (w 0x1aec35f91d7008e 0x47d66aa84d4a1eb 0x47de5ab83bb0c62 0x383c6f6890308a5) (w 0x7a400283bd1eca 0xbec35f86bb23ee 0x9743ed90f505ee 0x34348eb80ff0aca)) (q (w 0x21a432e8870a1eb 0x11c8f79098a3f3 0x294c2b551ef8b0e 0x12d43ba817f23da) (w 0xea431b88fb0972 0x1941d884cf0316 0x15946978a2f16c2 0x1d3225cc0c10346)))) (q (q (q (w 0x23b40c0806514a6 0x296423b80bb0ab2 0x177412c84b908ae 0x161c20382290bfa) (w 0x68c07f856523e2 0x3a745be800b0182 0xbb417780f501da 0xe441cc86bf062a)) (q (w 0x8c6c444b9863e 0xbf484c8585161a 0x1bdc7f391f88e9b 0x194529856b0f02) (w 0x12cc69784d90302 0xea423b84d315de 0x17741d8863104b2 0x8a48f985fd0bbe))) (q (q (w 0xab42b2800b080e 0x21922fec74d23ee 0x1bdc4cd8fe70a12 0x294c2b587810eea) (w 0xfa41fc85591aba 0x2ec0328b7909b2 0x362423c863109aa 0x2be41de815b1c1e)) (q (w 0xab40e785fd000a 0x68c07f85650e9a 0x11fc28284d48bfb 0x34fc8f78b570776) (w 0xc5407f85650bfa 0xe441cc86bf063e 0x43d48eb87db0972 0x12e612e80471a1a))))) (q (q (q (q (w 0x1f722fec0650f69 0x1bdc3a6c187225a 0x133c5ea47b58f02 0x101c697845514b2) (w 0x68c2b2911316fb 0x2c06086bf0396 0x2f5607686bb01ea 0x2944308859104c1)) (q (w 0x1dec87e8a471396 0x294c2b68c9d0f02 0x10c42ee81810426 0x296423b8a570176) (w 0x15946978e2308ae 0xe6c1c99113080e 0xcc2df821104f2 0xbc48f983b10776))) (q (q (w 0x3fc2b2825d17aa 0x72c68680470346 0x30435f831b0392 0x1aec25c80f50016) (w 0x8468eb87db01da 0x14147c0863109a5 0x14122dfca5914ae 0x134c3038a47874e)) (q (w 0x346c48986310bba 0x47cc1d885bf1a5e 0xab40ec800b080e 0x97410882f705f6) (w 0x72468680ff0aca 0x1f6c35f84b90636 0x2eb2108c6bb23ae 0x46722dfc1cb1f42)))) (q (q (q (w 0x8442df8299008e 0x432a023c4b90d76 0x1345298c9d16fa 0x72c1b7811902a6) (w 0x2c5d189ef16e2 0x1f6c35d8fcf126a 0x3b2c7de82f70182 0xaac2b286bf23ba)) (q (w 0x79448f84d68423 0x40fc5958b0f0b3a 0x1aec5668587039e 0xaac1088f9b0fb6) (w 0xc6c35d8fa28973 0xaac1088f9b0972 0x475c0d1825d008e 0x14dc08f872c808f))) (q (q (w 0x62c78e8b4c8423 0x2b944d8806508ae 0x232225cc00b080e 0x1f6a464c65b0cba) (w 0x50c28d491f9c32 0x2eb633187e096fb 0xe44104bd58fce 0x1fa201cc87111be)) (q (w 0x196c46b4d0d9192 0x3e860378dd29e3b 0x235287ac3bb23e9 0x15ba889c873042e) (w 0x12e422b8aaf0bfa 0x9748ed83bb145e 0x12e60d180ff23da 0x17f678e8461227d))))))) (q (q (q (q (q (q (w 0xeec68387b708a5 0x1b2c032806f112e 0x15ba8cec25d108a 0x1bc89f45fd8bfa) (w 0x17f43c086f70316 0x32b483b89b08bfb 0x355447387b717d2 0x41de7ba83bb1a0e)) (q (w 0x467483b84eb0bf9 0x12e42c58f7503a2 0x3d468680c10346 0x1f6c35f804701da) (w 0xeba25cc6bb23ae 0x20843a58cbb0792 0x46408f8d950a3e 0x62422180c5116a))) (q (q (w 0x1bdc50f818b2156 0x15bc1f487810eea 0x68c03784611f42 0x22d40968ee2a27f) (w 0x13542538903164e 0x225c5ab83bb08f2 0x68c07f8565227e 0x31489b4ee38b1a)) (q (w 0x1dd40c581892392 0x110c3ae8a1f0dee 0xeec8d4806f08c2 0x136427484d50756) (w 0x21c446f88d91dc6 0x2782771c1a301fe 0x224c29986c508ba 0x226220dc41b11b6)))) (q (q (q (w 0x106c230846520d6 0xfd220dc56b0ade 0x1d2c3a983af073e 0x11847d090ab0886) (w 0x21bc44a86d100de 0x1bdc50f8f1d0cb6 0xe7e20d87810eea 0x21821d7c6bf2361)) (q (w 0x62409480431ba6 0xebc3c086f71e3a 0x30c062839f00ce 0x171c2c681a30bfa) (w 0x1aec25c8ee309d6 0x475c02386bf0fb6 0x14145af8e488253 0xeec26a84a71206))) (q (q (w 0x159412e812916ae 0x1aec8eb87db01fe 0x44fc44b41298972 0x458a3a5c87111b2) (w 0x196c4378895042e 0x106c1cf87811396 0x99c0208188873f 0xebc3c089cb0dee)) (q (w 0x30c062839f00ce 0x475c0d1874b0bfa 0x162c7ba81d10b1a 0x1afc35d80470252) (w 0xeac4c88266873f 0x1354422806f08c2 0x136427589092352 0x3dd40e890f5073e))))) (q (q (q (q (w 0x159412e81290b16 0x1f6c35f804701fe 0x4a625c86bb23ae 0x4a435d80471a19) (w 0xe7e0e58f388253 0xe7c1d7c6bb1a19 0x4a602381290636 0x42ba20dc06f220d)) (q (w 0x476a25cc06f08c2 0x3c442d145fd8182 0x89400583c11936 0xd341a782a905d6) (w 0xdac23a800a8e97 0x73a1b5c29f1492 0x37dc8f344758c8a 0x54c02a85df166e))) (q (q (w 0x2c14f823108ea 0xbdc15482fb03ca 0x84c5898cf28ea7 0x272c8b982670232) (w 0x394c865856f0f02 0x2362437c2fb03a2 0x162c3a548959e3a 0x1bdc0c481190c8a)) (q (w 0x2254230856f0f02 0xe440e791c500de 0x1f6c2fe886f062a 0x11c09486bf0d76) (w 0x11d22fec1a323ae 0xdac2038ae5009a 0x3d4076858b1656 0x124a1b5c7db20ee)))) (q (q (q (w 0xbac2ea8fab0692 0xe44724844d164e 0x129c3a985051206 0x43d45ab84d50b16) (w 0x17f41b587db0776 0x475c07f85650d76 0xebc35f8129008e 0x196c46c42eb808e)) (q (w 0x11d633188c68693 0x478c4d845fd91ae 0x38642c584070462 0x3b400591db0c8b) (w 0x76c67980c101ea 0x1f6c686831b0392 0x4a417586bf23ae 0xbae02386bb0346))) (q (q (w 0x26943ac8c8f0a3d 0x14a48de86f31d9e 0xcd480c818b0a46 0x1d2e230806f2376) (w 0x4cc76780371365 0x6248e485370a52 0x1d7450f86f70eea 0x134c26a83ab0886)) (q (w 0x1d2c06080c3018a 0x46a466c806f08c2 0x1aec8dd8f2911b2 0xcd40d180ff0aca) (w 0xbac27584d90252 0xeec26a41338d7e 0x1aec794836b10df 0x11c07f85650266)))))) (q (q (q (q (q (w 0x475c17584d90252 0x4ce02383af0d7e 0x2f9c3a58645112d 0x3ca446c80c101ea) (w 0x76c35d8cf305ea 0xdae18d81c90aca 0x177a322c6631199 0xdac1d7474b8462)) (q (w 0xbac27581330d7e 0x68c07f80470252 0x45fc096888a808f 0x4a60c5818700de) (w 0x1412099c65d111d 0xbae26984d707ae 0x246a023c6b5008d 0xed4616436b8776))) (q (q (w 0x223e66c800a875f 0x18fa023c0470f9d 0x9fc565869706be 0x1f2452887bf207a) (w 0x15ac3ba877b0eee 0x161c7cf427f8bc6 0x11c3e54895a04a 0x1f5410887cc91af)) (q (w 0x8463f287e30fd6 0x240e01484cd1629 0xbec3f480e7235d 0x94c14849b383b6) (w 0x6e41bd839c9493 0xe8c8a18bbe86f7 0x295c30381cf1a36 0x394c8c04b378b0a)))) (q (q (q (w 0x974524837b2196 0x2cdc8dc84070812 0x1afc2c2800b1e0a 0x46ba524d0551252) (w 0x50c0be4b5fa286 0x1f9413f8523216e 0x16c3f187eb0faa 0x1afc2c681b906fa)) (q (w 0x2d7c0e7800b0422 0x1afc82a89290fd2 0x84635d88d71492 0x2cdc12b82530739) (w 0x1afc2c2800b1e0a 0x24da13fd0551252 0x3e748fb90cb1ca6 0x9e432f87db01ce))) (q (q (w 0x1fac3ea87e506f6 0x1afc8b787e90fc6 0x235c108819904fe 0x1aec46b89b30d76) (w 0x203409088648423 0xdee35d901484ff 0x39c79f42118422 0xd4165811286fb)) (q (w 0x12b451f49378566 0x39c7ce84d30222 0x6e401a8c8c9367 0x11fc0ed837d076a) (w 0x336426982fb09aa 0x137c3e587db01ce 0x84402384d90fd2 0x2b449b40358d76))))) (q (q (q (q (w 0x336426a84d3076a 0x137c3ed80e71f3a 0xe7c26c87e90f96 0x11c10886bb006a) (w 0x84635d892e806b 0xac0f44035806a 0xd601a87ce86fb 0x11c01a831d0f95)) (q (w 0x241c40a40358d6a 0x40fc0e7404796a2 0x24d42df8f9b0016 0x8242d049378556) (w 0x265c5894a4983b6 0xdbc1ce82910496 0x41842c58a4904ba 0x29341b781b9073a))) (q (q (w 0x106c8e24291863a 0x23440a990f51166 0x8943a98b130b16 0x39c17d8cf303b6) (w 0x196c452881f0016 0x293482a89370d7e 0xa4412e8671063a 0x293435f9055126e)) (q (w 0x4754338803504ba 0x98a148c8d7063a 0x3e744a5441b92de 0xe723a9c31d0556) (w 0x232240fc36f0372 0x475446b82910ea6 0x207c8b74291806a 0x3ef452689371f4e)))) (q (q (q (w 0x235c148910b063a 0x97401a91d50ce2 0x20b201ac7cf0d6a 0x19a445042918cca) (w 0x140ac4753918a 0x232655384509167 0x234640184e11145 0x228246bcacb1161)) (q (w 0x4dc4eb494b9e6a 0x2064334881292df 0x1fcc27088629027 0x42344cf878490c7) (w 0x1e84119499f9d9e 0x65409b8fca8f43 0x3cc4a149d78322 0x305c0d889d71493))) (q (q (w 0x46e2526c6bb006a 0x2ac44b281cf00aa 0xa8c0f281db0016 0x305c07982f705f6) (w 0x1aec01a89430b0a 0x2cde03a8d2e9627 0x2be452c8b5f8016 0x2efe07991e505d6)) (q (w 0x1f543e68d6d0fb9 0x294c2b587751336 0x25345df8479090e 0x1aec01a8c170aca) (w 0x1afc5898a4d2002 0x11e414c899e991b 0x3cc5df82f7163a 0x46ec76691b51e52)))))))))) (q (q (q (q (q (q (w 0x15945898c8d09b2 0x1aec01a8c170d7e 0x46480b499f949a 0x1e1419d8ac5115e) (w 0xa643ea87cd06c2 0x1e043f586db05ee 0xbdc8fb90cb0ade 0xd435d91e901e6)) (q (w 0x1afc4cf8a4d2002 0x23cc4758784933f 0xbdc58e82991d9e 0x3b348da8f2901e6) (w 0x15944cf84d92376 0x293480086bb006a 0xdee1bd86bb125e 0x1e1660b8f2713ad))) (q (q (w 0x23ae00581e51c85 0x3f2a4cfc0f30329 0x6440ca804d1ef2 0xdec0da80df13af) (w 0x3da4005437b806a 0x4742526c0350362 0x4dc0c980451ec2 0x6c47b4831d062a)) (q (w 0x2efe8db837a9627 0x3236456865d1169 0x15a43ba899b0a1a 0x11e4318859f21e2) (w 0x135462284d91e22 0xbf435f90cb1286 0x46409d8023004a 0x3bc5558191032a)))) (q (q (q (w 0xd40d88b13149a 0x2442526c37b063e 0x53480b4b1380ea 0x374e32e88d2991f) (w 0xdea721c6310b45 0x354c0054e498732 0x3072766c04d010a 0x13476680071d92)) (q (w 0x2efc0798191032a 0x3924526803504ba 0x1c0f48eb2977f 0x3c762438c449dc7) (w 0x65402681590016 0x3b8c4a680f30322 0x9745268e49177e 0xdec18d831f006a))) (q (q (w 0xdee1bd831f202a 0x3cc0c88ecd0329 0x2efe03a8196949b 0x10da724c0191e79) (w 0x97481d443784b2 0x27b60d789ec9d9b 0x3e62065c2dd0195 0xa7c6894ee3814a)) (q (w 0x3c9e15790209a27 0x3d8a722c0071c89 0x70c2d84f39859e 0x3cfe0e58fa28b63) (w 0x18ca7b0c1c91ff1 0x6d44c04f638b0a 0x12860d584a0836b 0x6520cfc19f22d1))))) (q (q (q (q (w 0x260670a81911d86 0xbdc0c683950699 0xdec8ec83990556 0xc7c452418d806a) (w 0x52c5b885be9d87 0xaac49b800b1a0a 0x476435d8c171f7a 0x16fe1bd803504ba)) (q (w 0x25dc00549379d86 0xdb481f8737028e 0x16fc49b82ab1d96 0x6361bd8035031a) (w 0x2c0278395069d 0x3cc17b82a91eca 0x3b747a1439592ca 0x63e079818f029e))) (q (q (w 0xbec17b82a9072a 0xdec01a839901e6 0x946fb4395831a 0xe544c045bf988a) (w 0xd40c680f306f6 0x22548a8834c872b 0x3b2c18f836d207e 0xe541558b0f05ee)) (q (w 0xd41bd818d01e6 0x63633287da806b 0x2b5a18fc6b50069 0x275a1b6cad5182a) (w 0x178c45d437b81e6 0xc7e18f87de872b 0x2aaa44acf7911d5 0x1b0418f493781de)))) (q (q (q (w 0x25de36087de863f 0x280a4c0c2571f09 0x7847ba49d783aa 0x30565e087d09407) (w 0x3e1a6fbd1750fbd 0x14a42b54ec380ee 0x3de60cd88169dbb 0x30b27cccfbf0015)) (q (w 0x43c43ef4c2d8756 0xe601c88c09f37 0x266c19d8c131ad9 0x11fc5ce4c138e4a) (w 0x3e9e0e590ac9f47 0x386487a820320ed 0x121c28c4fab9a0e 0x3fe62988c109f97))) (q (q (w 0xd8480ac11f0675 0x1c7648c44a043 0x409c31c4ec9809a 0x34c415684d70b3a) (w 0x3b24005848b1d66 0x3cc0c88195009a 0x26ae4d581908c73 0xf047888e4305f9)) (q (w 0x2c6228c9b03ca 0x3da40c88137032a 0xea2721c0f306f6 0x31e41d44ec99c62) (w 0xc6c1458bc098f3 0x356c50f8f76a077 0x23cc86591b30eea 0x4b45b648f38fbe)))))) (q (q (q (q (q (w 0x22f448488b12196 0x23ce3e788f310da 0x18e61bd8e430c71 0x349a484c4d9187d) (w 0x40e94c3f8dee 0x7c437c871f0e0e 0xcf413382410572 0x1c6410b895b1792)) (q (w 0x4b437886f31342 0x7c633288a28003 0x22d2120cf0904e1 0x267478642b98a56) (w 0x48c2958f070df3 0x390e0918f0c8e0f 0x3c2603780012155 0x1f427bbc2a91f9d))) (q (q (w 0x27bc554431f863e 0x27ec83e4aa9869a 0x27ee1cd839920e6 0xc6c1cb83151d2d) (w 0x9a41a543158722 0xa1c1458cf105ea 0xaa455482f68723 0xe441ce907313f6)) (q (w 0xbd45f382fa8723 0x359c83981d51e6e 0xc7c18a83910726 0x115c69790ca862b) (w 0x27ee0ea8f368723 0x23ca554c2ad1f9d 0x28cc75f83c301ce 0xe8c21985c50a3e)))) (q (q (q (w 0x5dc2ee8df70c0e 0x194022804d00a2 0x2c0c5f8822f0e06 0xc5436086b50016) (w 0xe6c13c903b0182 0x162c1658393050e 0x382405289db0546 0x78482d82f51782)) (q (w 0xa1e49786bf063e 0xa8c14380f51149 0xbd45e08e0913b6 0x4014497831f03c2) (w 0xbd45e089db0546 0xc7c360892f03c2 0x18dc25882ea850f 0x122c69882ad01da))) (q (q (w 0xe4e07689fc862b 0xc743608315235d 0x9c476582230b16 0x24bc501839703c2) (w 0x1afc143831b063e 0x18c460e91ae8e07 0x1c0c0058efd05fa 0x3b2c111858b1e6e)) (q (w 0x280c1cb81e104e2 0xa1c18d831f125e 0x68c0c547038d7e 0x3acc17e89e50182) (w 0x28ca18ac2ad062a 0x1f401290cb1786 0x1bdc3ce83150016 0x178c2e687970f92))))) (q (q (q (q (w 0x237c46c880511a6 0x84c111858b0e06 0x9c42c08ecb00ca 0x7845018f3704ea) (w 0x1b0435f86b5125e 0xc741cc8397063e 0xa1e4bb82870636 0xc568cc919b1051)) (q (w 0xc6e13090ed04cd 0xc7642f81ad0fe5 0x161c18fcd131599 0x2c3a1cbc2ab16e2) (w 0xe5a1ccc2ab1616 0x3b458647038296 0x94c52b48f38552 0x1dc13985dd08a2))) (q (q (w 0x370a4bbc22f080e 0x2b466649db8806 0x197443e49fd85fa 0x2c2e0a18d149607) (w 0x2f0e1a783771fb1 0x73c0ea8ebd1961 0xd441b98377009a 0x2fc6155822b1f72)) (q (w 0x2f0e5e182251fb1 0x38ca697c3130f95 0x4e439b4d678762 0x13c86587c09c67) (w 0xd4c54747c180ea 0xd441a68e978426 0x52c0a088089d7b 0x23c6478838c9d7f)))) (w 0x1842765c73d1271 0x19e47654d459a8a 0xa042b78d450f02 0x1d97)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,47688366808428672603897123629693132814),(1,220453289410566),(8,747804643539490373091471999016),(22,64987400553562886739443847),(26,1135013221251162159),(28,5111781306086415285293226949607455),(29,309519165923789298674753200160),(31,827043686533867342118183862342),(35,86446239585456102966550550),(67,113261375897743),(68,9187568539678377894089),(74,6368958884011645846577117779017768),(101,711652309847171095),(102,123623216985036756824997898),(104,1842040971433844776),(141,1841989291971141638),(142,309519165923789313519502458912),(146,1751932692720738310),(148,5801308950768048777592174132060182),(153,126457662611534),(170,7490215850328657715346),(173,981886983952621703),(198,1753203),(199,4908875494824631283617992176525458),(207,3579078221848289452046),(212,8855139800492855271457),(218,968380033428299918),(226,18943669410322057190275958781503733807),(227,222104838832168),(248,131955757572208),(259,3023169),(264,1884353),(268,13355924648406880313355),(288,8633913992795529773222),(289,386576056749472643801173466243810168381466),(303,1059696320886729280101571313679),(309,100067437764751),(319,8043618171433854951451),(323,16644579511),(327,72846045570359781772984472),(328,117658348314654),(329,131954281685166),(330,1013431426086068363),(334,13355929156955920621615),(348,9150566911255912357917),(351,1013428126947156118),(353,7707625170669437038695704552898632),(354,128150416794022560659816468),(373,74961665925842512922214550),(394,864778000075071521),(397,747778050492341194612722188326),(398,7084387477404552478753),(399,623996742166783301713237786778),(408,1116998273120780461),(420,136355548913776),(436,37478951172067865624117276),(437,8523373161384681005198),(438,4665494015684523987948788457373846),(445,968375087236645023),(446,1035937327380496551),(456,8855495579367671341137),(457,986407080079843475),(458,8634085101539662078048),(459,623996742166801316111747072139),(460,73450729886136376067539078),(463,8929264565456276480169),(464,216059672625224),(471,1040450275608436759),(504,7343049349592778218679346689310730),(505,32039633624114613744893962),(519,130305953980587),(525,14508844018487257410519054),(527,309514329630138465305336471574),(533,13624508557),(539,138554573168781),(566,1085481323207401670),(569,131956429430990),(570,131956831314032),(584,1089992620221554834),(592,4612122915974116999197),(604,279803768576604364068803043350),(625,1117015863091470423),(639,136903761952921),(640,14832836817),(641,1117015867454570701),(677,139103322218696),(679,1139531116141191322),(686,1135030266232520860),(687,932353984919879819),(696,2535581007247682056356713288040480),(725,1139545412208287850),(726,13577348635934797078569),(728,111234457600773039487164461),(735,73148055835457595490033799),(737,9150634525731381903510),(749,8670987641972487217325),(758,7708107968796173888456230609363004),(759,33853944816841031007174696),(760,37480722275694266527842348),(766,133057014972528),(770,1080994218401956011),(778,1135036313881682090),(796,41875712506517958775970890909167648927),(799,37783396502000237560561704),(802,138553901154419),(803,1040455772629491847),(804,36272091640008663774887976),(808,1139544311555875029),(810,76473708738656327737770163),(811,9298262511619103187123),(823,14352107383980324208694),(830,7708187196958688130282974519984208),(831,1020099166546597742856454406176),(832,100615380738099),(847,9150688574425945243852),(853,136355885326525),(866,213856219643910),(867,8486466158039661658246),(868,216055242899462),(869,14206428078128464511811598),(870,213308745809960),(871,222652312666118),(872,224851335921670),(873,224853617901608),(874,83022926962826),(875,96217938935951),(876,3514655),(877,3547451),(878,37782916774058281973399612),(879,3186959),(880,25993897478173524536410118),(883,932341891634348167),(885,3416349),(886,3514653),(887,1292601819780579388),(890,128105185640615),(891,3547423),(892,13023883251782714515482),(893,218256548134952),(894,220455571390504),(895,14462787848422581518390),(896,15053083658781287170102),(897,623996742166801316111747113099),(898,6125540256393235927987932551790632),(899,279806791223248854758038175773),(901,3350823),(902,3186987),(903,3219755),(905,3350827),(906,6510814431904284138174343830298638),(908,3481903),(910,34155991687194967395319822),(911,34456378341592113233592338),(912,9298140884736309698590),(913,3187043),(914,3383611),(915,32340979549718945017839630),(918,309519165923766777377276010522),(919,66497856824778177679360139),(920,64685206127272410331078795),(923,846779545021571226),(926,3547457),(927,279803768429039432424491483185),(928,3219811),(929,218258695880776),(930,222656742391880),(931,224306009833544),(933,1058470170803527819),(934,10552519497137359413270),(935,3219787),(937,128658297241706),(938,3023183),(940,3481935),(941,2744623),(943,34457559077345613054541842),(946,3383639),(948,2842945),(949,2842911),(951,3514715),(953,73751411801024293963628692),(956,2892063),(958,3023201),(959,1121531013698519208),(961,2842959),(962,73449032767654550889013386),(967,1860046026913169450),(968,2973999),(969,32342381650910976496230442),(973,837771247530205330),(975,37783101309053563100954672),(976,6862972516324592582815),(977,8523206506205483950226),(980,36272091640008665385730100),(981,8966176086144348250251),(982,824256598411174023),(983,103915929870504),(984,11806208973589243494429),(985,1053937981860438171),(986,13024383203014439329814),(987,1117024664621293736),(988,1035943925054292115),(989,1053958323832209555),(991,3416445),(992,326702146173786853070310927129844400914464),(996,3383659),(1020,963870386016215063),(1023,8486213926217247629345),(1033,126458199769116),(1039,7121285486749087408281),(1055,2535581004225146087821917471105046),(1057,12986944725439260139551),(1058,9150639005139001606187),(1062,827014676003959742973000204302),(1068,16644980918),(1073,7896044216647773003834),(1079,1040450275608486038),(1089,133055269830720),(1095,8523368657783106977930),(1098,8523224525001301680266),(1101,126458468679770),(1103,16242229462),(1106,16644980950),(1107,792357796324418850233786949664),(1113,8043618171440365453447),(1124,1085484072322023566),(1128,8855401009271242760281),(1131,940906973449409311594649436220),(1134,100615582834826),(1136,105564794134577),(1137,12322934001327489499206),(1138,827018908498896205596313862214),(1139,9150666051479267770566),(1140,136901614207129),(1141,8523224525001234464906),(1142,113813011112078),(1143,126458870571104),(1144,19647258394225192691089440),(1145,69521167570066619963170950),(1146,1884281),(1147,16644882614),(1148,16980426934),(1149,3383583),(1150,2629919),(1151,1445673074652561430),(1152,8264979067335235330075),(1153,119310837670039),(1154,972895730972352647),(1155,10551947470165694996502),(1156,118207567044691),(1157,131955691233486),(1158,19647258394216945615585302),(1159,111610229284998),(1160,1040449725315334286),(1161,783720354011013254),(1162,136354878718048),(1163,1058448728246075526),(1164,1292568830941724704),(1165,977397681265098894),(1166,1094503917638443206),(1167,1040455772629418070),(1168,139103053766856),(1169,4868362680282907021925142939369612),(1170,3383599),(1171,119311441690777),(1172,1094475876802961555),(1173,73450766883216111613165715),(1174,954876934080757899),(1175,2031846),(1176,1058448728514674830),(1177,2072663),(1178,76171477315286115515064503),(1179,932345738918355079),(1180,11806425149669892284448),(1181,8855419025868775497821),(1182,2482463),(1183,8855139778499468304443),(1184,1094478076094701715),(1185,2031830),(1186,136355549724784),(1187,136354475982944),(1188,968386083359498375),(1189,8634085150470546735193),(1190,16644882646),(1191,10551947470165694996494),(1192,86441775180659589822799886),(1193,16644489303),(1194,16644751542),(1195,990912328437907595),(1196,1040440377856114857),(1197,11142315338119512449038),(1198,123155906043937),(1199,1044962120431952007),(1200,1094477525801844870),(1201,8043712770668483002454),(1202,968374535870169230),(1203,1094498968695120022),(1204,37781330205429361757511722),(1205,1135043461982617785),(1206,118211527385238),(1207,932333094467510411),(1208,10551974489564368805902),(1209,109411771653769707727052827),(1210,2629947),(1211,9298240006266692165771),(1212,1044962122311065775),(1213,1445673074652528654),(1214,19647258394216945615552526),(1215,3121505),(1216,76171182140359338062487722),(1217,968361891486449817),(1218,932341340871843994),(1219,6457081089160232714374),(1220,1292586425543950368),(1221,3514721),(1222,2892097),(1223,1445708812874547232),(1224,1364634672860545038),(1225,3121473),(1226,120407060603014),(1227,842259452384133254),(1228,102814874558598),(1229,3383643),(1230,2892123),(1231,968374535937319054),(1232,3416379),(1233,2580767),(1234,707150362641645626),(1235,3121499),(1236,29319845686888028321480733),(1237,5903674262249538732166),(1238,3099395317540793450536),(1239,1013431426891784399),(1240,1040449725382910154),(1241,65289927187904618030137497),(1242,1094495120471548102),(1243,8043496567099238236206),(1244,1445681871819423758),(1245,123709286916303),(1246,986406526565703831),(1247,120407194820742),(1248,1414228693312036890),(1249,138555109851260),(1250,1035929630799093894),(1251,136353267761230),(1252,117660630564928),(1253,3547439),(1254,138552827887740),(1255,1040432131183337622),(1256,1139531116342493384),(1257,74960116147105199498666038),(1258,67707852753721205614714937),(1259,8670811988390934077609),(1260,932347937941610635),(1261,1058466873409659027),(1262,932341891634380959),(1263,463044586721198944640872071222),(1264,213310893555784),(1265,136353804664890),(1266,136353804435486),(1267,136351656951838),(1268,990912328437547147),(1269,788217906391629963),(1270,87421711753363),(1271,103366643826827),(1272,842270997189091467),(1273,1589797059895312398),(1274,413501292967003890497974697998),(1275,1589806406616612896),(1276,986391133402873998),(1277,824255500577480843),(1278,8929174493463661822102),(1279,716150965162065966),(1280,102815008776326),(1281,74962256293718160435437736),(1282,788217356300238987),(1283,842269348257251467),(1284,1062978718233223343),(1285,932341340804694166),(1286,136355683762240),(1287,136352328237120),(1288,136354475720800),(1289,98416693690502),(1290,986402131471908998),(1291,1139547611231699122),(1292,1094504467595583658),(1293,19647258394225192422604814),(1294,986406526632845459),(1295,3383631),(1296,2892111),(1297,1589814654229069838),(1298,3416411),(1299,1094503917571162290),(1300,9298280537558256320614),(1301,2744607),(1302,121508719665298),(1303,7674777888649368551558),(1304,990912328639307915),(1305,1044962120432017583),(1306,1040432130981970062),(1307,34156139261156903793066016),(1308,1134992872366907451),(1309,8486340029205837258813),(1310,19647110820264355939139598),(1311,116560246309013),(1312,8265123215508995563547),(1313,14508844000472858901004302),(1314,136354878177310),(1315,9150593986187239162008),(1316,136351724069015),(1317,842274297670262931),(1318,69823399006950930005614726),(1319,8855446081008020537486),(1320,3481969),(1321,1135030266030686301),(1322,129206173802669),(1323,1135039063399211180),(1324,131956429463761),(1325,1040445877024571527),(1326,94905289007684416478355482),(1327,19647110820272602746191886),(1328,70730204160228680669446282),(1329,8634058125027579117706),(1330,716158662750707862),(1331,968361341596418201),(1332,2974017),(1333,8634062630277010899082),(1334,6936818045460759527558),(1335,932332543839166602),(1336,37783396411922745173442592),(1337,3121515),(1338,118208171532426),(1339,102816753819802),(1340,98967926169768),(1341,19647258443769736931311642),(1342,101716906614956),(1343,6899915548466227757198),(1344,8633918497494601515146),(1345,1135043461982617789),(1346,18438037404183536125165574),(1347,58491143521554798647692929610321428559),(1348,11142315338119445266446),(1349,932341339932188806),(1350,113811198722191),(1351,19647258394225192691040270),(1352,100615985488010),(1353,1860046026913366058),(1354,936862532081139847),(1355,8633913992245169733770),(1356,113810124955694),(1357,8265136746105329164440),(1358,851283145454321821),(1359,1116998270905163831),(1360,1418669620776599584),(1361,1445688469694529562),(1362,111611907031174),(1363,132505379938511),(1364,1094492919300546707),(1365,932333094467453063),(1366,129207784136843),(1367,1058466322848465038),(1368,129207784038539),(1369,986406529451647123),(1370,990912328639144083),(1371,3481963),(1372,1418692713071067178),(1373,103915594293390),(1374,96218677321870),(1375,6457108110757728469131),(1376,109411771653779054783848495),(1377,851282596369686674),(1378,11585037196439035723823),(1379,131945757810735),(1380,131953072807985),(1381,14020088508102268911676),(1382,9298276039463032750258),(1383,72542633514826559149899918),(1384,1040432130646196270),(1385,8302003222551797006486),(1386,8486470663288824971407),(1387,8486470663288824971398),(1388,116008879734918),(1389,1013428127551529110),(1390,9150688548034176155800),(1391,1094495120404332698),(1392,13577366650333239574576),(1393,599232499111764944048062873734),(1394,1040449725315760270),(1395,7969961830324536705174),(1396,1013431426891849943),(1397,7084252354570109820987),(1398,118211594215559),(1399,995413729243398294),(1400,995413729243439254),(1401,1085485721589465289),(1402,1080969475833340072),(1403,123709622509772),(1404,968389382498336903),(1405,8043730777923791315082),(1406,1116998273120706712),(1407,121510196502728),(1408,123709890977992),(1409,126456723087424),(1410,71635164107590728847581198),(1411,532376785629993634439898587275),(1412,1085491219147604166),(1413,986399382491603083),(1414,8486326530506415587462),(1415,1094477526070509718),(1416,1094477526070542490),(1417,8523364149783822516363),(1418,977398780709625990),(1419,29319845722916825407553568),(1420,29319698112943136233275424),(1421,101716906573991),(1422,1094495120471548054),(1423,1139539913039519898),(1424,133605831188693),(1425,1094498968963555482),(1426,792729753094414482),(1427,1058466322915647686),(1428,118211594494102),(1429,118209782145162),(1430,1080957378587271217),(1431,1292586425544015904),(1432,120410617782426),(1433,10551929440923711389721),(1434,1094498968359362743),(1435,1058460275534192779),(1436,27808651491856696322809878),(1437,127007620407462),(1438,1292566082363932698),(1439,8634067138824709456076),(1440,11806479192865420607517),(1441,986391685037965471),(1442,34155733486843123370377230),(1443,13356005721448725102666),(1444,32342344752912628957028366),(1445,134702725243050),(1446,1292586425275514912),(1447,29319698112917294823981070),(1448,10551803340134145040406),(1449,123153624793184),(1450,64987548258139110620332170),(1451,1040449725517127830),(1452,12765709902292852490266),(1453,9335146991469098057834),(1454,1013413832088191132),(1455,8670906577176107303046),(1456,114363102093451),(1457,1562802403186245664),(1458,29319845736440270149648410),(1459,1139539913509396685),(1460,1099011914909311159),(1461,102815746965565),(1462,29319698112917294823981078),(1463,13577312604388730871887),(1464,8966176068551893532811),(1465,1085494518957400233),(1466,12987052816778052313120),(1467,1873550777474809888),(1468,8670987639222433071242),(1469,100616656593031),(1470,8117553796212875042955),(1471,309517654212968340240143351840),(1472,76171292834334579537576138),(1473,8966176068551625236614),(1474,56221766037669437796352171),(1475,557137701925110516157045162118),(1476,29319845736439718850330655),(1477,1058459725509836934),(1478,4612122915974116933661),(1479,87421510336545),(1480,914318695958003851),(1481,118761685926023),(1482,114363102478471),(1483,968389382498762887),(1484,9335146996416430424203),(1485,116009685147786),(1486,8486475169637500305608),(1487,111225344855148633803726895),(1488,623996742240588306150480822446),(1489,8486331036855090659496),(1490,1562802403186180128),(1491,10551929453568162258970),(1492,136901614297260),(1493,824256049930616982),(1494,1884275),(1495,950360688727310483),(1496,833264349233897640),(1497,1040455771153162409),(1498,1121523315976364201),(1499,1121529913046130869),(1500,37783212016548400826384464),(1501,1855536378965327952),(1502,73450914556265487358607560),(1503,932332544376094859),(1504,1040432681274704047),(1505,9334894775043940892811),(1506,936862535235461255),(1507,75264598406563314047271062),(1508,94904624852840169098043423),(1509,1080992019110232231),(1510,1121529911972389045),(1511,12765561280205473407007),(1512,614085967264501865862003212471),(1513,1058466873409683661),(1514,1982694),(1515,9298276039463033012434),(1516,29319698112943135964528654),(1517,986403780672577675),(1518,69521536631065378811396296),(1519,8707921672962785788108),(1520,8670983144970466771151),(1521,869297544366366874),(1522,851278747542053002),(1523,98416425255046),(1524,1040450275608510671),(1525,7969961829223145488518),(1526,827009236169709322316370542671),(1527,96718234826095207838384153),(1528,9335146978823103701131),(1529,133605831123122),(1530,1508723469435748366),(1531,23879015370781403396653070),(1532,70730683825120790760251596),(1533,8634058125577939419334),(1534,842260551895761030),(1535,4612172457219889520669),(1536,8634098644228005576842),(1537,8117288055794293702795),(1538,119861331779735),(1539,9003105606939157643476),(1540,133597307232307),(1541,544757696257681158551681302668),(1542,1117024664621220025),(1543,1053937981860438159),(1544,1032515441575152628765896966170),(1545,8377239354492949303023205873852442),(1546,1040432681274703918),(1547,1094475876803010707),(1548,571994494771515382989143064714),(1549,1094492920239800467),(1550,1040449725516931207),(1551,1950162546862784544),(1552,309519165923766794971811274812),(1553,1491031),(1554,60147454136610015368790030),(1555,1292568831210225696),(1556,9298240006267967611082),(1557,76171182131347190535807180),(1558,118761684787223),(1559,198467486580808),(1560,824242854582960266),(1561,1058466873409667279),(1562,1013428124329910414),(1563,309517956997911143298609086504),(1564,1878069771875745852),(1565,13577366650333239771216),(1566,1022604971449958754996294475818),(1567,15975560461407943393311),(1568,34155991687204313848217632),(1569,12765709898993713274909),(1570,118211594018951),(1571,29319845722916825340444701),(1572,282279648581410686116397965330),(1573,12765628834750780817487),(1574,12766097217358431739983),(1575,827042477460455760500823244872),(1576,1932097572630626384),(1577,1472716112021020682),(1578,972895731106177177),(1579,139103053611165),(1580,11806353092076122865689),(1581,1878069771875745884),(1582,14020088509751939129436),(1583,8377170021389043374715695199281226),(1584,8929206035155875692742),(1585,1085494518957662409),(1586,833266548458487961),(1587,1121523315976626377),(1588,8966203116541158547657),(1589,76171477315286115515269330),(1590,1094504467595583690),(1591,972895730301067417),(1592,1139544311555596466),(1593,116008611299462),(1594,1085496717980950733),(1595,36271648864101102147436584),(1596,8523368657785053659340),(1597,1715924790516842528),(1598,37783211944482009621430304),(1599,1445708812874612768),(1600,986402681496125579),(1601,9298276039463033086162),(1602,8966104026352293486731),(1603,1058466873409224843),(1604,1058466873409495179),(1605,134702188298408),(1606,136354878668890),(1607,8966104026349407748235),(1608,62266099893248066636038278),(1609,127008761258150),(1610,76473192009122789901680778),(1611,986391685037965469),(1612,73450951463264434129682638),(1613,1040450275608019079),(1614,29319845686869884500394006),(1615,846779546028187787),(1616,1058449279075721355),(1617,118207768879242),(1618,7637780809464249835658),(1619,96718677800186443045756969),(1620,1711471770639171676),(1621,13577366650333038387277),(1622,8929264583050610270409),(1623,103916265373863),(1624,1094477526137757862),(1625,534854176828936409132123234440),(1626,139100906021032),(1627,968361341193699466),(1628,116008611340426),(1629,121510733349021),(1630,1040450275608092807),(1631,972895730300870791),(1632,181974812164168),(1633,6774587278111916776881606179225670),(1634,972895730502123655),(1635,36271648864107700828045352),(1636,37782916796570231252451357),(1637,8560329705972183711912),(1638,8929061901822569136274),(1639,8929264565456209174663),(1640,1121523315238314134),(1641,1085496717980852429),(1642,136903762043084),(1643,1121523315976560841),(1644,1040450275608289415),(1645,12987070831177098764368),(1646,11806479192865622130720),(1647,990912328638898323),(1648,11806479192865622065184),(1649,17531343052985563827470346),(1650,127006881423459),(1651,842273746773524627),(1652,85221950218374),(1653,75264229494205337832972438),(1654,842273747645841542),(1655,309514329630174497402702397472),(1656,842273747646120104),(1657,8523238036351483216022),(1658,240188176272918691969226989599),(1659,1094498968963268755),(1660,10551785325185745502233),(1661,130306826453197),(1662,986403230916870298),(1663,1094478076094898330),(1664,111225787599529900205940815),(1665,1121529911972421813),(1666,73450729886136926427529384),(1667,1044962122311327951),(1668,1058466323519676623),(1669,1058462474557808840),(1670,16644980966),(1671,7674777891399758135430),(1672,1121530463204868153),(1673,8966135536155247419546),(1674,986399382491603098),(1675,1099011912359174291),(1676,936862535503929483),(1677,1058470171206344843),(1678,1040445877025063113),(1679,1288112508703596558),(1680,8265136760399987286172),(1681,1842034374364004401),(1682,10551929453568162258958),(1683,10552217703737335218207),(1684,120409073868934),(1685,819750800968704143),(1686,121510599155912),(1687,83571004416057),(1688,1094493471136735379),(1689,1121529913046376658),(1690,1121529913046393045),(1691,1094495119531794579),(1692,1058460275534569670),(1693,1094493471136465043),(1694,932353985255563403),(1695,8634058129426230091926),(1696,1094477525197996179),(1697,133605830336563),(1698,34155991763778153507848224),(1699,34156139369260888915304480),(1700,1040455772629557383),(1701,1094495670428213395),(1702,1044962121035997319),(1703,1089990971155439762),(1704,8523368657784717525126),(1705,1040449725315375251),(1706,9150666051479267909830),(1707,8966158069548157419667),(1708,130306356682952),(1709,34155991763780352463994912),(1710,66498447071048940483936394),(1711,8965964399367460831366),(1712,824246703410593939),(1713,1562782060006162458),(1714,972895731106570441),(1715,76472638732920062094139546),(1716,824246703410585742),(1717,1117024664621359281),(1718,12765561280206010277917),(1719,74962367014719950362837190),(1720,68613440138143526198296711),(1721,968361341394993287),(1722,972895730904776839),(1723,8892389100502855794830),(1724,846779546028163211),(1725,1116992773347090489),(1726,1094503917571096746),(1727,532377691032703401500782886926),(1728,1058448728716075162),(1729,309514329630138468605683433504),(1730,14020088505352482938909),(1731,968387732626915470),(1732,968387729405624455),(1733,1058448728715903115),(1734,936862535503962251),(1735,4464548965583463874585),(1736,1445681871819456526),(1737,103916399558813),(1738,1842004685268148230),(1739,11806479223652350337056),(1740,114859759342597481028821024),(1741,1747432393037717551),(1742,37781330205425513064038426),(1743,1824007878944710662),(1744,240188176272891670371462545434),(1745,123709890822301),(1746,29319808829428677921341469),(1747,11806208973589042167833),(1748,1819489987075645487),(1749,851283146058317978),(1750,102816485294234),(1751,1139531114798727325),(1752,133605831155925),(1753,1058449279075868826),(1754,1094503917571219669),(1755,1085463729074946190),(1756,932356186829086859),(1757,981904030141407378),(1758,8486322025257252274310),(1759,1040430481714544807),(1760,896312544523829383),(1761,120960977551507),(1762,1044962122311000233),(1763,1013397337870123150),(1764,1013412731167154318),(1765,1589821252104241226),(1766,29319845736440270149992480),(1767,71032730812578762820239498),(1768,71032730812578761746538634),(1769,136355146186855),(1770,1094478076094660755),(1771,1121529913046163637),(1772,7969961801734012715143),(1773,1040428282691272873),(1774,103366643761299),(1775,10551947455322220896270),(1776,1040448076048335047),(1777,10403111055),(1778,1589876225604976672),(1779,1139531116342476954),(1780,8080651300866537078923),(1781,7969961829221534875782),(1782,972895730300936330),(1783,8523382168583801094294),(1784,19647258443765338347929626),(1785,9298023808193931870364),(1786,9298023808193931911324),(1787,123155906789409),(1788,8966135548799832473746),(1789,38884584370724171464149310769110007942),(1790,130304208887976),(1791,8633913992245169840270),(1792,1094498968963571890),(1793,1094498968963571893),(1794,73450582456316567458594962),(1795,74961665934849711506137249),(1796,1040432681274695830),(1797,8523413684433464967302),(1798,8043465016613079097377),(1799,968391031765778567),(1800,1135039063399309484),(1801,17833574498879822037737478),(1802,968376734960574611),(1803,1040450824424702118),(1804,1040455773166624934),(1805,986402131404865678),(1806,1040449725651321031),(1807,69823804979453883109982342),(1808,164380478373928),(1809,8855446083207043825806),(1810,1044962121573064870),(1811,128107534688406),(1812,8744666513181148037259),(1813,76171182131347188388020378),(1814,599232499111764944048062873743),(1815,127008760782983),(1816,1040450275608436886),(1817,846779545021571229),(1818,118210788769881),(1819,1135009371148263485),(1820,1139531115805270173),(1821,1040455769877831815),(1822,599229175598864247485581377675),(1823,963870386017198219),(1824,824246153319137418),(1825,104576031414278396255363101),(1826,1099011909875818634),(1827,1058472370967634059),(1828,114910240563337),(1829,1049465171377447046),(1830,9335174031210079281335),(1831,129207784546474),(1832,86866720579599),(1833,113260301246479),(1834,105565330923584),(1835,126456723587136),(1836,126457663111246),(1837,131956831862896),(1838,126458871070816),(1839,8264843975289668640829),(1840,15436791990),(1841,96718234970215894009372697),(1842,1914091971288039472),(1843,7600896314770914394139),(1844,12987070831177165439005),(1845,160949132097932079029763121166),(1846,1085496717980573866),(1847,119861130215514),(1848,123158187483167),(1849,131956832125040),(1850,126456052301854),(1851,138553901629564),(1852,1884215),(1853,12322934001327489499150),(1854,126457662333006),(1855,7600923311624432263215),(1856,1121530461661241528),(1857,7600923336362504347663),(1858,17531121683048928624328710),(1859,986391134678106271),(1860,788217906391621767),(1861,1562793056464879630),(1862,842272098110234792),(1863,6936818041062713081990),(1864,846779545692659851),(1865,846779546095444138),(1866,130304678682797),(1867,57128054056024804384047118),(1868,133055739748507),(1869,824256600088977543),(1870,9298276039463032791218),(1871,64987511270063823201181838),(1872,8523413693231168536710),(1873,109412682375302),(1874,127007083249801),(1875,1094503917571063974),(1876,1094503917638443174),(1877,102816753819818),(1878,101716571013289),(1879,842274846889312426),(1880,995415378779332754),(1881,824250002012627091),(1882,6862977020473640075402),(1883,1139539913509134509),(1884,842269349196808334),(1885,6899893027718841974926),(1886,463043377573595008880301309966),(1887,842258351797813276),(1888,1013397337601654926),(1889,8671005660219421614219),(1890,833266547921584281),(1891,102815948431406),(1892,8523368657785053610134),(1893,299615645240530850851462701088),(1894,131954280636463),(1895,9150566928848098377817),(1896,75264598406562216347639958),(1897,36271648864101102483046444),(1898,12322906976431257542726),(1899,12322906976431257542670),(1900,968361891486474387),(1901,73450730012249808406995078),(1902,12987070831177367224352),(1903,968370137823658119),(1904,968374537145409671),(1905,103366643605651),(1906,75264155684704447117074579),(1907,968389932053233811),(1908,986391685037899935),(1909,842274846687953050),(1910,127008760971369),(1911,9298276039463033053394),(1912,101716906614955),(1913,1058470170803527855),(1914,1135028616763613340),(1915,73146875099735434166681735),(1916,8633787863964255625246),(1917,65289927304997658451706002),(1918,96768768532615),(1919,1085466478122492072),(1920,132503232192687),(1921,1058466873409249419),(1922,129758144512139),(1923,12987016787981905813536),(1924,18943669410329915909079727572120764447),(1925,1053944579802652841),(1926,12765628834750780792858),(1927,990912328639144093),(1928,131957033476281),(1929,1094503917571219657),(1930,1121523315976298665),(1931,614090803558139179633424580776),(1932,5030631863957386563715866889134251),(1933,65894353330339971014918343),(1934,1094495120403849351),(1935,1121524412602171542),(1936,981901830581215370),(1937,8892398125847945208020),(1938,1058466322915647630),(1939,8966176086144348250259),(1940,1117015867252736089),(1941,5829855740962542395422),(1942,134704335896755),(1943,7896134288640320413774),(1944,7932924208295196156042),(1945,1094502817254269082),(1946,8634085116382599127127),(1947,96768768655499),(1948,103916131229846),(1949,824257699600760999),(1950,114910240514182),(1951,623996742166819330510323900585),(1952,128104850071694),(1953,7932942225441410891910),(1954,4746653365566915461945481910894726),(1955,6936818041062713122950),(1956,36271648864107700828045351),(1957,8855364996965891448886),(1958,129758144315435),(1959,7600878300365559554063),(1960,12987016787981637378080),(1961,123158188507169),(1962,126456320155706),(1963,752189109372567687),(1964,1049437680767713326),(1965,1058466322848104590),(1966,73449143448113494715654282),(1967,37782916841612276182507549),(1968,69519950035413761118060678),(1969,1099011915513651410),(1970,101167351849095),(1971,990912328102273181),(1972,824246703410618515),(1973,1094475325906346131),(1974,13356005721448725102634),(1975,96768432914478),(1976,1878139590863978556),(1977,792729752087707787),(1978,9150666051479267508390),(1979,968376736571383955),(1980,8264843959342521901081),(1981,720663362090942603),(1982,119857237205085),(1983,824246703410593945),(1984,8707921672960638042284),(1985,6789226074074862731402),(1986,9298240006267967209642),(1987,8671005660219421343883),(1988,8634098664021563957402),(1989,12765628834200420999194),(1990,13355924648408021327914),(1991,8043492070650799120522),(1992,7600851288121161269399),(1993,792729752825905286),(1994,37783211917454912755327005),(1995,842259452384067718),(1996,56524071293056340049674378),(1997,138553499271261),(1998,968375087236792473),(1999,76171477315281164759933111),(2000,279803768576604378913216659487),(2001,73450730016758360065032392),(2002,1013431426757615773),(2003,8929061902373466005673),(2004,1135041812513841332),(2005,74962330121229603585056975),(2006,1099011914909573335),(2007,1094495120471548039),(2008,1058466323049701515),(2009,6899906535768945041562),(2010,6899906541816393212058),(2011,129758144053323),(2012,1094478076094898346),(2013,896317493198766215),(2014,1094477526137757831),(2015,6899911046515666509959),(2016,13023964328121953026096),(2017,86744375574962615928217629),(2018,1044962121572728967),(2019,8634121186418619629703),(2020,842270998598623371),(2021,1094495670428688586),(2022,9298240006267967250602),(2023,968375087236792467),(2024,1040432681274720431),(2025,968375087236694151),(2026,8080516174183870578843),(2027,8523364137141049614495),(2029,1094495120404078731),(2030,8633760842366491402264),(2031,846779546028318867),(2032,828762948898177171),(2033,126458467868762),(2034,981870484633411611),(2035,86446239585456102966550542),(2036,126456320385082),(2037,128646820257835),(2038,8265123242997524987979),(2039,1982567),(2040,16242229430),(2041,128658296430698),(2042,133056612319338),(2043,264946977058585753522872246294),(2044,1032515441575152628214060523546),(2045,126456052252696),(2046,126458467663927),(2047,15436529779),(2048,85772108308513),(2049,136354475171936),(2051,711654509138894875),(2052,6862891406993494630427),(2053,7896044219949998620695),(2054,123147517157401),(2055,225322920576877649162462814222),(2056,117661569540174),(2057,2031731),(2058,11584825526706189361181),(2059,1094495120403939478),(2060,279803768724178316658479456278),(2061,12322780866295170981919),(2062,1139539913039011979),(2063,1139544311555645621),(2064,11585118260681968443421),(2065,9298253512116429856951),(2066,8966176069101918019757),(2067,1135043461982658745),(2068,73450914497709894297575559),(2069,87971601793159),(2070,11806425149670160719904),(2071,11806208974138932191257),(2072,1099011912090706067),(2073,1621361843598065703),(2074,8265069139324829949967),(2075,23878056036510077672480790),(2076,10588994098295986184221),(2080,1099011913835569335),(2081,972895731106341011),(2082,27808651491857247890653210),(2083,1824026575072108616),(2084,11806461196059701379097),(2085,52896408282402276133453966),(2086,1094498968963342483),(2087,1103484725190942859),(2088,1837537373954220104),(2089,828762947891437703),(2090,1040432681274515591),(2091,6863017558368784269427),(2092,111234162421339913628229664),(2093,9150666051479267631279),(2094,8965964399367662157958),(2095,1288112508703596570),(2097,1094495670428459155),(2098,1058470169058599051),(2099,932341891634380939),(2100,1058459723698135179),(2102,15053002578592818323462),(2103,30830781564451929039388678),(2104,70729798237268071574225031),(2106,932345739992227975),(2108,1058466322915647623),(2109,8892389113697330872488),(2111,14020088509750865256508),(2112,9187573052624927580329),(2113,1085496717511073962),(2114,8966135553199758000274),(2115,96768768655375),(2116,128104380047494),(2117,1860004240370647054),(2118,12765583798204147130397),(2119,86742825904327642453377050),(2120,1823983689688825871),(2121,7896026205551489368087),(2122,1292559484488859662),(2123,8458542304514273450104985848602655),(2124,76171477315281164491440278),(2125,8670987648569691422859),(2126,104576031414278396255363103),(2127,1062978718233125037),(2128,129206173704365),(2129,9298194897145512566875),(2130,1139544311555612853),(2131,131954281685039),(2132,103916131229862),(2133,86441553765684210439553055),(2136,76169411027718040785748122),(2137,129205167022126),(2138,96768164479022),(2140,96768433111086),(2141,7600761188634916823101),(2142,842268248410013742),(2143,85770296107069),(2144,1982551),(2145,1058458625931436205),(2146,932341341542989959),(2147,12987588805058301231136),(2148,131947905556559),(2149,131955220553809),(2150,6899884020518647644294),(2151,1121523314097201318),(2152,102816485367922),(2153,9298262516566905512115),(2154,842267148361449518),(2155,83567246254135),(2156,100065759207481),(2157,10551893420373096783894),(2158,86441406191725022686732313),(2159,9335110971468507898056),(2160,1040455772226789511),(2161,225324734113190033643867955206),(2162,1491065),(2163,2031798),(2164,1062978719373934731),(2165,279807093454708262015361998880),(2167,104576695564622343550132250),(2168,138553095626845),(2169,12987642854850899345440),(2171,279805884528888647386187292704),(2172,47754340973901202896142350),(2173,9298239962829606625341),(2174,8855419025868774957083),(2175,13023910258534722691104),(2176,279803768724178326555694850080),(2177,1884342),(2178,2031671),(2180,1585388571379499040),(2182,9150639005135377129515),(2183,1753270),(2184,138542827675707),(2185,9298212957725321977899),(2186,1884247),(2187,85766269542459),(2188,8043708243427744768027),(2189,8633940952812857188395),(2190,6491118844266153468700924303376398),(2191,8458542304514273450104986184146975),(2192,136351656935452),(2193,8966158054153451397289),(2194,1657452763560935472),(2195,62263258774864454521978894),(2196,981871590655615111),(2197,37782510950181813489213480),(2198,102260688543771),(2199,113261912186958),(2200,55617266144289887205113992),(2201,7969817691493806317718),(2202,37782510941182860168790047),(2204,23878388113937700028153887),(2205,195614173281016867888986054670),(2206,1035941177416278155),(2208,37783396411922195417628704),(2209,1094492919233421465),(2210,136354073067610),(2211,1044962122311082153),(2212,1753143),(2213,1445706064028385354),(2214,85768417058849),(2215,11142761248908447703082),(2217,8855491110951476633678),(2218,871584749912701461206173081632),(2219,7600761173241754034209),(2220,9298212975316300472413),(2221,41875144472763757057525538908229812372),(2222,1040430481513177223),(2223,7084252339176946802719),(2224,1562817797959811164),(2226,10551803340134145040398),(2227,1491059),(2229,128655343083563),(2230,127008761061545),(2232,614090803558139169737283010694),(2233,1950145502217715726),(2234,86871888371745),(2235,8855491099955487432747),(2236,623994323982922476310088769550),(2237,138555109589116),(2238,911200039874571547719789625392),(2239,7600896314764337471503),(2241,10551974491763392094230),(2242,136351925583930),(2243,240188176162058065397785296910),(2244,8560118009301033877543),(2245,1884374),(2246,1657456620173131824),(2247,131953610063959),(2248,15200680128819680215100),(2249,123157516910679),(2250,136354073329754),(2251,8855301930079440609313),(2252,864774697848676383),(2253,711652310518341665),(2255,136355549462640),(2256,1982678),(2257,86871619936289),(2258,539797474468438131381311332490),(2259,711654513232846881),(2261,133056343687246),(2262,136353804828750),(2263,1753209),(2266,9150422813660022513722),(2268,1094503917571096749),(2269,9298275989428407902297),(2271,9298086840441269624910),(2272,9298239962829606887517),(2273,9298122867041077305433),(2274,136355683876942),(2275,5801393130689613225708247631265823),(2276,871584749913088801011032358944),(2277,138553901891708),(2278,9298240005716868702286),(2279,940910601039015841510602686524),(2280,465519862336850895076083253388),(2281,8523418197380820164758),(2282,1581176),(2287,8965959893569615552647),(2288,623995230898868868974619549850),(2290,69521167673662056447795350),(2293,9298140900131283918875),(2300,136354878406714)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2572665,get4 s2572665 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2572665 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18447ecc2071271 0x401614086770cf6 0x1f6a81dc40316f1 0x457c414503d89a6) (w 0x136426f903ca07f 0x41860ca8f52a07b 0x143c286849b07e5 0x41ae07387ca8a1f)) (q (w 0x35424b80ff05d5 0xc3b186e308f6 0x253c00780930da2 0x1e0423c86f7120e) (w 0x4b42b2856b16ca 0x1c436f86cc8007 0xa141418355001e 0xe2c483894f1e0e))) (q (q (w 0x1cf437b8775071e 0x4b428687711336 0xe3c33c861080e3 0x8b4154835081ab) (w 0x6ac0d2880881ff 0x69441542eba07e 0x152428e449790ea 0x21f40d288328cf3)) (q (w 0x21e47c588748dbf 0x197436f46e390fe 0x40fe1ac8d8e8ec7 0x5fa839c8450679) (w 0x1cc4b250778596 0x33de1568cf6a0fb 0x73a3c1c7831da9 0x6bc7bf50ada286)))) (q (q (q (w 0x346602b8d18a15f 0x2a85bc8f30015 0x1ac418f40ff81fe 0xaac1a8822d0b0e) (w 0x43b61ad8a70863f 0x30fc3c050f58a52 0x177261fc56b0006 0x101c8348d8d0c2e)) (q (w 0xa344fd4617845e 0x8bc30a906493f7 0xa340ea82708c2b 0x29b66bc8a6c851b) (w 0x2b8a056c0ad175d 0xe5c0054baf8f72 0x21f487688cc872f 0x11326bcd1f90cba))) (q (q (w 0x14dc4075065954e 0x1343635069910e 0x428c456510780aa 0x18ea885c65d1af2) (w 0x35da89bc0a90156 0x35de02a804d00a6 0x20aa89fc1ad0f95 0x15628a8c8351e1a)) (q (w 0x45343eb515f9642 0x447e4d0911ea29b 0x1cac1c586810675 0x6cc0ca46818e76) (w 0x45a614c8ac4a2c7 0x45be2018cfd164d 0x3ef28c0c2cf05e5 0x77c838519d9f3e))))) (q (q (q (q (w 0x46c601584d4a353 0x72417c8cf30565 0x33ce2e28f110396 0x1c707849315f1) (w 0x16fe00385be9c1f 0x18c42d28f1105f1 0x5345df51b39c32 0x46f61158350a36f)) (q (w 0x3cda8ebc05108a5 0x2ec0bf51d984f2 0x26ec23f8ad2a3b7 0x122c31d51dd88ce) (w 0x2ab44b251e3855a 0xaa464a51e79562 0x240a98e3c992b 0x2b6c7738ad29c7b))) (q (q (w 0x3b9e1ff851895a7 0x27a28f4c4ad021d 0x122448749e9829a 0x47be0548964a3db) (w 0x47c62028b610a3d 0x26e649c82811371 0x162c0058b2b1835 0x2ad62448ab49837)) (q (w 0x1832773cee7167d 0x52c4f851f38502 0x21824f8cf430556 0x3d0e41588112042) (w 0x47d659f84090a31 0x146a8fbc47d1375 0xe7a28dca9700a6 0x37ac28e439f9766)))) (q (q (q (w 0x1e3e109878e9bd7 0x424a71ec4051c79 0x178c62d40cb8196 0x2f5c57f8c2898b7) (w 0x53c39b50939642 0x22bc3968864a3f7 0xe9c2418b3e8e5b 0x47fe0d387cca3fb)) (q (w 0x34ea900ce150015 0x3745554d3b81d6 0x321e0a68c86a407 0x26d2902c3671595) (w 0x178c2e752079c3a 0x21b49028872a413 0x36f2905c80d10d6 0x104422a520d8456))) (q (q (w 0x484608c833aa41f 0x65a050c0a10175 0xb4405e521380f6 0x175a90ac10f022a) (w 0x47fc3e55217885e 0x1f44140919ea3ff 0x3c3290cc27904e6 0x2a7c42447838f06)) (q (w 0x226478688b6953f 0x109c205521b91aa 0x211c33588688817 0x2a86550833ca43b) (w 0x143446bc8d7115d 0x486e3df8a252436 0x8ec3b081f70df9 0x126c23d8ce11b32)))))) (q (q (q (q (q (w 0x135223dc38b0d36 0x3d7a37ec0250042 0x21d444387618bc6 0x2204407887910fe) (w 0x20243b088369ebf 0x1d86417882b106a 0x486c19d809908f5 0x268451c921f867a)) (q (w 0x1bc447d87330f7e 0x48863b08fe51fce 0x234a911c19d0f99 0x4b428652258cc2) (w 0x4ce0998896a44f 0x48a6483876b244d 0x234c467835b0bd9 0xfac3df873310fe))) (q (q (w 0x241c59c86f111f6 0x1f5c1ad8aca9673 0x266c3de87e30fca 0x3042698479244e) (w 0x1bf41e24b399672 0x48ae079896509aa 0x15b27fecffd109d 0x43d43f4522d8332)) (q (w 0x1ff48068830a45f 0x19ac462500da346 0x125c446523190aa 0x22ec0d2887e892f) (w 0x48d60d28878a467 0x21523c1c12d0f05 0x24438f5225a44a 0x7dc14182b705c6)))) (q (q (q (w 0x33841c589070676 0x1f1c39e86f70db6 0x21d4096835b239e 0xade41588931116) (w 0xd6c5e789a71595 0x22ac45d8fed1062 0x1a0291bc87b117a 0x20ba91cc0c10ede)) (q (w 0x48cc41a5235a46a 0x48ee4cd8f0ca467 0x338489087330246 0x48fe4c98cdca47b) (w 0x84c34092192479 0x411403280c10ede 0xd6c9108ff7179e 0xfac7af8761200e))) (q (q (w 0x1ef4565919ea433 0x66c41452219336 0x1fb20cdc80f0fea 0xd84822523d8342) (w 0x6b472b52418246 0x383443c52439ff6 0x21fc0d688009c1b 0x22042308570a48b)) (q (w 0x17a4324457199de 0x41fc34e81f70936 0x126e1ad8d9919ba 0x220456585e312e5) (w 0xfac28485710936 0x266c3c0873d1e1a 0x1ddc3df87750f92 0xd6c46b449b8ad6))))) (q (q (q (q (w 0x31443e2457190f2 0x22c42b8846118a3 0x226424b82b6a48f 0x2f3c87a8828856f) (w 0x1dd44cd83eb0936 0x24c23d50f58ad6 0x241c913835b067a 0x43d441a887f025a)) (q (w 0x1bdc36d899b0f7e 0x1e043ba87770e7a 0x3144565447b8ad6 0xd6c0d2883708c2) (w 0x20a42308cf498a3 0x48cc1f58c511102 0x11ee2b2924708f6 0x1596458909d106d))) (q (q (w 0x266c1f589731e19 0xa243e84c518f92 0x10cc590856099eb 0x23fa87acc990b0a) (w 0x3042817d02f018e 0x1bf400549c19382 0xe8c1d28558a467 0x48ce09b9232a493)) (q (w 0x2b142e88c090a11 0x266c39283eb042e 0x1bf40424c098f92 0x38474489aa810b) (w 0x15740d78d3b0aba 0x48be91787de9357 0x22d2925c6b70d7a 0x148c92588ab14e2)))) (q (q (q (w 0x492e1ad86b70d7a 0x26ac89fd13f0fbd 0x65409b80849357 0x66489f80e10322) (w 0x21141f59044810b 0x493619a866111a6 0x157492589ab0109 0x4dc7bf49ab8d7a)) (q (w 0x33643fa800b035e 0x11e46e6910b09d6 0xcd450780f309a6 0x21e41f5888510f6) (w 0x1afc4d587d6a217 0x29c444b49ab8fd6 0x29c43f4524b911a 0x3c32928ca11249f))) (q (q (w 0x97c4a752538ed6 0x489c3b8876f0dee 0x48d44555255825a 0x1614219915ea4af) (w 0x1c944e0515f9932 0x42aa4e0c7330e6a 0x3e4a92cc73311f6 0x3c3292dc1e119b2)) (q (w 0x22ec5088ff72472 0x1a0442d5239825a 0x337406082e30ede 0x234c39a8ff71e1a) (w 0x492c91c8a71223e 0x3d4c1ad87cf025a 0x497635b87d70a46 0x358e0968d63244d))))))) (q (q (q (q (q (q (w 0x221292fc35b148a 0x84c92f8b039606 0x156421984270bba 0x457c5ce84790952) (w 0x26ac924852324ba 0x22d292ec6b70d7a 0x22ac43c923521da 0x1af429186b724ba)) (q (w 0x160464149ab9356 0x26ae35f89aa9907 0x1faa92ec66b109d 0xd6c8e749ab9356) (w 0x15dc31c525f90ea 0x26ac19a90e724c3 0x15342a88e1ca4c7 0x2ffc23c912109a2))) (q (q (w 0x48941f585e31842 0x148c507919f06b6 0x308423c8c7897ff 0x20d42a6855106b6) (w 0x498c3b088371052 0x1d864d585230fb2 0x1c7c25a82b50cb1 0xa6404c84790c6e)) (q (w 0xcf419d9227042a 0x1cf436d899b194e 0xd6c33087c70f7a 0x224443a889724be) (w 0x4b431085231126 0x488c90c87e28133 0x41aa10ac1830c42 0xed459c84d50342)))) (q (q (q (w 0x15342a883a90792 0x26ac29184bb042a 0x1f440f78a02842b 0x1a5c1af85810c7e) (w 0x1ef461085cb1582 0x1db44cd8479156e 0xfac2f18f0d18f2 0x221443f854d0aa2)) (q (w 0x2ffc10a8f5f1102 0x16343b0812d0132 0xf1204cc9ab0a46 0x135477a922b1166) (w 0x48cc0c8421581e6 0x3cc10a81b3032a 0xcec6a1869a842b 0x1c7c1ad8b028e3f))) (q (q (w 0x1dc44cd86db0f7a 0x1d86522812d244e 0x11e424588f7042a 0x2642c38b2117ae) (w 0x498204cc3350a46 0x78417c48b3866a 0xa643e882ff0182 0x1cb40ce8b4116a2)) (q (w 0xcd47f288150676 0xc4c66e472d86b6 0x135407387fb0342 0x20bc3968da3076a) (w 0x451432e88ad1166 0x1f1c39e86f70db6 0x22c443c8571116a 0x2664d585230132))))) (q (q (q (q (w 0x19840cc86391095 0xadc44b81332496 0x1cb61ad83350c42 0x287c459c3ab1da9) (w 0x2b2c23c87bd09a2 0x4894560c4611842 0x48ba59cca11233e 0x2ffe19a86390332)) (q (w 0x329e1e281651bb1 0x3cc26a8bff2456 0x2ffe1ad85231672 0x279c91292212139) (w 0x19cc33b8bb89a87 0x20e42f184611773 0x45526ecc835106e 0x447c0d28a710eee))) (q (q (w 0x2ffc91b847b1bb2 0x188425d835b0e5a 0x1cb629192490aba 0x34ec31c81992215) (w 0x2ee423d4639866a 0x19742f1887d0c72 0x221443f8a0f08c2 0x1cb443a887b1102)) (q (w 0x157431085230976 0x294433b8d008c73 0x22d445792470f86 0x22ac44588b10ae2) (w 0x26ac29180990c72 0x271a31cc6c10133 0x19f463b472d850e 0x182c57083d303f2)))) (q (q (q (w 0x1dd43ce87bd0ad2 0x11842c685e318a2 0x467c912835d06be 0xa1c59c8a1111ee) (w 0x26ac29186390e5a 0x1b7204cc7dd0132 0x337231cc47907d2 0x1cf40ce8f950cea)) (q (w 0x35b410a87710f9e 0x206443e84790916 0x3bd487a8b9d11ee 0x26432e83350a46) (w 0x2e042f086388ceb 0xd6c64c8c6b0c73 0x1b762918881118e 0x148c64c863918f1))) (q (q (w 0x39c3ff89068c73 0x143423c84d30182 0x1f1c3de86f71336 0x270443e812d0bda) (w 0x8541e487cf025a 0x18e447b8d311b46 0x154436e83350a46 0x26432e86750a9a)) (q (w 0xbc456642159356 0x181c64984d5039a 0x368c64c8585076a 0x8541ad8a0f10fa) (w 0x26432e86750aa2 0x3c1a10ac7e91356 0x457c49745ed8eee 0x1b0404c82150c73)))))) (q (q (q (q (q (w 0x2663ee80990c72 0x8565658c090f79 0x31da31cc6b90131 0x11743d4467587a6) (w 0xfac24d8da1093e 0x1b5c82591968dbb 0x18dc23c86dd0332 0xaec2f3863d117a)) (q (w 0x1a7434d8acb0532 0x1b6c3de87d10676 0x41143b8899b042e 0x1b7631083eb1e1a) (w 0x1e043bb86db243d 0x1ffe783897f1e0e 0x1d7a36ec6dd0fc5 0x262c284856d08ba))) (q (q (w 0x25fe399873b1336 0x33846cc81f70c91 0x126c24f897f19ba 0x1a6c2f385e907d6) (w 0x126462445e78d3a 0x266c4c585090ada 0x126c2f387bd0f8a 0x260c8cb45e787d6)) (q (w 0x12ec45e85e70332 0x3cc2c08df88bd3 0x11e43e484d3168e 0x17a45658c210f7a) (w 0x34ec19a862107d6 0x1b7408c812f0fc6 0x2b0443d45e99a76 0x1f642f4888110fe)))) (q (q (q (w 0x34040fc86748bd3 0x1dd43ce8ae10ad2 0x21ec2f18c5108c2 0xd7c43a888110fe) (w 0x17a40fcc35b06ba 0xcea1afc6710b1a 0x241c2f386db0122 0x447c0d287710de2)) (q (w 0x188441b8565025a 0x179e25d8ac11102 0x4b40d289c10ffd 0x1884467887f106a) (w 0x34041d58ce48bd3 0x1f245288ed50b96 0x11843de87c3143e 0x19d61f58acb0bc6))) (q (q (w 0xadc2f3c5e70bd1 0x457c0fc835f246e 0x12ec2c686390aba 0x19c44d586210a46) (w 0x2943cd42b78132 0x178c8b08f0c86bf 0x48ac65384d48bd3 0x2b2467046dd81e6)) (q (w 0x492436e91028f37 0x1f0e15b86390aba 0x19c425d85e7246d 0x1ffe1928f9c8bcf) (w 0x17741098d630f9d 0x12a42ac8433084e 0x148c2f38b9d08f2 0x1f6492482b70132))))) (q (q (q (q (w 0x179e4d586390f86 0x25fe56589a71e19 0x15641d684150f51 0x2c843c185e9093e) (w 0x148c2c3887f08f6 0x2204230887d0c42 0xeb6414812d10f6 0x1dd43ff91991e0d)) (q (w 0x489c614899b0c62 0xeb45ce847915fe 0x21f443d866b1092 0xd6c1ae88811052) (w 0x49243e187d90bce 0x148c25d82b70c72 0xade04c86711356 0x1bc41aec9a1212d))) (q (q (w 0x68c0639018875b 0x179e77c8836893f 0xada31cc06f0fa1 0x2663ee80990d76) (w 0xade0d28ba5179d 0x1f4204cc0990fd5 0x15cc04c47839dc2 0x269e0ce923c8f87)) (q (w 0x48da4d5c2872289 0x18c417e447b88f6 0x311471780231383 0xd6c9264aff8016) (w 0x1f4c0058e89141e 0x65408c813715fe 0x27b40d780e10322 0x29c491c88309673)))) (q (q (q (w 0x2e963eb8f5306b6 0x20e488f81a516ed 0x2e945dcc8851182 0x148c3ec84d91672) (w 0x12bc282915f0aba 0x1f7404c87c32492 0x497c0d68c7a9673 0x2e9644688750fee)) (q (w 0x22ea1cac3951179 0x465a10ac8bd042a 0x188424d8c092322 0xa040d68d8297ff) (w 0x233c400846110fe 0x8560fc821517fe 0x465a5ffd2471155 0x3162604c49b0cea))) (q (q (w 0x1e0439e887f060a 0x233c40084610ad2 0x3f5c3e987df1812 0x7e410a87d10d1e) (w 0x1adc5d2847b17fe 0x457c59c867109fa 0x188429184bb0b1a 0x7e63e1809909b2)) (q (w 0x1f4419f835b2235 0x1ef403c82990e3e 0x266c00590990db6 0x4dc28688f70ee2) (w 0x6bc0c881950232 0x161c3b042158b0e 0x301424587dd042a 0x14142c38bd708f2)))))))) (q (q (q (q (q (q (q (w 0x125c88f8b76842b 0xbf4198471f9056 0x6401187a1021a 0x2b54005863100f2) (w 0x6440ca804f02ce 0x6bc4f685d70bba 0x12bc282833501c2 0x1d8c19a8d788663)) (q (w 0x148c1988bb911de 0x1f74213843309b2 0x49242ae8523042a 0x1f0c04c84af0ab2) (w 0x1adc5d2421583f2 0x44fc24d87e28663 0x19c426c86210a46 0x1944cf476189fa))) (q (q (w 0x126c5a281992486 0x1d8443f888107d6 0x19c431086b70fbe 0x85427e81f90662) (w 0x148c04c84d90f86 0x7e435b8bfe83f3 0x1f0c26c85230662 0x7e604c821509fa)) (q (w 0x2234445871f10e9 0x126e62588348663 0x7e419886b708f5 0x136431085230976) (w 0x7e604c82150f86 0xcc619c82df0129 0x1a740fb82451e9a 0x1cf436d87bf19ba)))) (q (q (q (w 0x15ac58b87810eee 0x1364291913f06b6 0x5940ca447b89fa 0x1f5a38fc0f312ca) (w 0x7e431087df08f6 0x15642198427042a 0x7e604c84af0f86 0x143400584791889)) (q (w 0x118435f919e842b 0x8544cd87750ad2 0x4d43ee8287138e 0x3840c88119026e) (w 0x7e20dac1b9036a 0x1afc0fc42158e5a 0x11846288bba88f7 0x467c9128d430bc6))) (q (q (w 0x6d4143821508f6 0x1f7c92484af0a0a 0x13643e1855d03f2 0x1aec3ee85230132) (w 0x1184458409983f2 0x31c3e941b59116 0x1f0c8af8210842b 0x233a04cc1f90132)) (q (w 0xfac5a341f98aca 0x26604c87ea8423 0x11ee0d28b63179d 0x69c18982171541) (w 0x20443fb889106b2 0x159643a88972232 0x34ec26980f31bf1 0x222c914882a8e5b))))) (q (q (q (q (w 0x1d8e6e988c48ec3 0x25223d0c6b30131 0x1dbc84643b7876e 0x315419e84790e56) (w 0x22442b28359042e 0x222c43a91191022 0x390c9124565911a 0x1f0e4cd91452242)) (q (w 0x284450781ab2241 0x56489e84d4918b 0xe8c47b922b01e6 0x5662c386510ab6) (w 0x3092477c6b10131 0x1c7c1f584d500ca 0x148c47b876301e6 0x27b692288ba933f))) (q (q (w 0x267e099899f1919 0x271c83e80531469 0x159400587d113fe 0x1c1c5084565997a) (w 0x27fe8cf9121244a 0x27060f089c120b5 0x134c4e081c11499 0x2a8665e89ff01e6)) (q (w 0x85c09183592089 0x2ce645d88171fda 0x20745b1d0051d95 0x2ce486589a91042) (w 0x203c383888096ef 0x2ddc43d8ba590fe 0x27fc4e087d11d9a 0x15945508c5501c2)))) (q (q (q (w 0x27043e84aa19a76 0xa048a28c5501c2 0x11846c789a90ff6 0x205445588b106b2) (w 0x159455088b510f2 0x270426945659a76 0x2a8665e80f3149a 0x5642b28199118a)) (q (w 0x1e8419a80990a46 0x271a0acc8ef1a76 0x315c1da84d501e6 0x3c1c62f87748acb) (w 0x489450883eb16ef 0xed462b4bb9a33e 0x148c5dc80f309aa 0x274c33088049777))) (q (q (w 0x238c1d584d501c2 0x1db43ba87590ad2 0xfac0d6850918be 0x283c9128a1108c2) (w 0x2eec0cc8aa1233e 0x155463c84790a46 0x45122b2c5650aae 0x315c1da84d501e6)) (q (w 0x56447787a10aca 0x267c0ac45658132 0x15942c3872d08f2 0x19ec0384159866a) (w 0xdc23c800324aa 0x34c4073800b09a6 0x271c33087f719b2 0x224c1ac8d8f0266)))))) (q (q (q (q (q (w 0x225c408882b092e 0x188425d888d10ea 0x20c41ac92388007 0x2002038c87b102e) (w 0x3c3440d88d3207e 0x15968e487751336 0x23641ac867b0715 0x1cf43ba8f07103a)) (q (w 0x14345b287711336 0x159407384d308f2 0x401c4ff8071174a 0x205c0ce883080e3) (w 0xa175c2eb10f6 0x4512001c2eb00e2 0x32744c580c10d02 0xd647f284611e0e))) (q (q (w 0x2054455882f1162 0xbac001888b10f2 0x5643d0852311de 0x315c1d78ff68007) (w 0x148c44688bb1062 0x1d841d78c5680e3 0x489c24d43af8a46 0x47240738ec88937)) (q (w 0x2ee424d899b0eea 0x31e423c8071075e 0x148c04c85570aaa 0x22e447188c680e3) (w 0x1d641d588e50cba 0x3c34060876d09aa 0x1d8c09683eb1fee 0x148c0388133148a)))) (q (q (q (w 0xed463787fc80e3 0x21ec4188c570342 0x69450743af9422 0xed426a80e713ce) (w 0xebe1d7831518ae 0x291458181a51229 0x1e8404c8071075e 0xe477800302b2)) (q (w 0x9e4140925b0fa1 0x294469888ad01aa 0x1dec8a2865d0e7a 0x48d42308f070f02) (w 0x22d443c88ab1162 0x56447780031116 0x1a02001c5230f42 0x363c3b787ef01ce))) (q (q (w 0x20d44f383591e1a 0x401c40488291072 0x2c406d810e80e3 0x5663528c9881ab) (w 0x161421986510ab5 0xe8c69043af9932 0xc0ac892e8937 0x3d466240038132)) (q (w 0x155611787d082b3 0x1f5a2adc5530fbd 0x309c5a84565a27e 0x26435780028e5b) (w 0x13540138e0a8007 0x16143b0c3b51926 0x39ec6298c4e8f43 0xfac76a8131025e))))) (q (q (q (q (w 0x20e441a91510cba 0x1ad400148c788c2 0x13cc2a540038132 0x152e59c887a89e7) (w 0x1dd2472d15710e9 0x23144e3856b0f86 0x1cf413c83888f87 0x1dc410982ff04e2)) (q (w 0x3c348228e0903c2 0xd643e880e71172 0x141432e8fed0246 0x21ec40b854b1422) (w 0x126c46088bb111a 0xc27984af0a46 0x262c340454b8132 0x23941ac856b118b))) (q (q (w 0x239643a91191022 0xdb63b18c4d06d9 0x3acc74f807315fd 0x38240f089c10216) (w 0x15a43ba899b06da 0xdb607384d92196 0x1bdc7f38069187d 0xbac2b580710f02)) (q (w 0xcd431084bb06da 0x1f0c07388e505ba 0x48c3e6407189b2 0xa046d2436d9e1a) (w 0x245643f881b119e 0x15ac3ba899b06d9 0x24fe49f888086db 0x19408c8b45208a)))) (q (q (q (w 0xdb40cc81951efe 0xdb610b83eb01ce 0xbac80386f90ad5 0x1c43e8891506da) (w 0x152c3e180e711ca 0x141447784d90a46 0x26427984af0936 0xebc49740718006)) (q (w 0x264279807106db 0x382447a40718006 0xbfc183884f01ce 0x1e043e8873d0716) (w 0xd64623856b0502 0x22ac40a88b10356 0x141403888b510f2 0x26429184f30936))) (q (q (w 0x23bc00184af09b2 0x6ae04c855b00e3 0x1d24098812f0d91 0x238c6278f0d0026) (w 0x15a43ba8a1f1336 0x16341f58461168a 0x23dc91289c7233e 0x15ac87f87d08027)) (q (w 0x4cc0d683131466 0x21d444b88930fee 0x4c6519892e825f 0x15a458b833713e5) (w 0x3b34865913f16ca 0x1c7c577806508f2 0x7e2183c52301e6 0x287c4cd90ab118e))))))) (q (q (q (q (q (q (w 0x15ac3c087750dee 0x148c25d83072336 0x19438f8e8283f3 0x21fc44083eb168a) (w 0x4bc09887d103f2 0xf241f183d70026 0x136429184bb0a0a 0x23bc0018927095e)) (q (w 0x26403885570aa6 0x3c4c49740138356 0x4c49384af0a0a 0x1c42ab85530006) (w 0x28cc8a240138132 0x197488088ad0fa2 0xf5c70687fb0626 0x22c462b892707c6))) (q (q (w 0x222c45a88791156 0x1c42a985570026 0xc04c852311de 0x4e51987d08007) (w 0xe04c86b50005 0x18ca038c461232d 0x161c9188e59189a 0x4c60918c12825f)) (q (w 0xe04c86af0005 0x23dc5b482ab1741 0x6ae35e855c8133 0x1f245eb85810421) (w 0x482c61087bd08f2 0x203442f886d06ce 0x7e6430886b10e6 0x48948cf92052241)))) (q (q (q (w 0xe2c39a87bf22f6 0x1cd2183ca0f1af6 0x43f41898b411822 0x236440e8803106e) (w 0x179c0378ebc866f 0x30448e7869d0232 0xa041c687350f7e 0x3f0c8e34337866e)) (q (w 0x226441188d51076 0x20a4090897e875f 0x21d4440887f101e 0x202219bc3af066e) (w 0x283a0d3c7ef034e 0x269c0d343afa3fe 0x280439b419b8336 0x2a8465e830706a6))) (q (q (w 0x126e85d8898834f 0x13ce890836722f5 0xc1e2918a0f060e 0x7847e490a916b9) (w 0xcdc3e8454b93de 0x2c4f783530a96 0xc1c6988cd90556 0xc0d581f9034e)) (q (w 0x15742b985770a46 0x2b34827800a866f 0xaac8ce839716d2 0x161c5ce848b060e) (w 0x6ac0fc8ef5066e 0x15742b985230006 0xcde8ff87d6860f 0x1bf45004307860e))))) (q (q (q (q (w 0x6dc0708c350322 0x15dc2ae41b789ee 0x48944bf919e8a97 0x44822adc9c722f6) (w 0x13cc3e7855b0242 0x156e29184f3941e 0xbf426a859d2131 0x13dc2ad82ab01ce)) (q (w 0x26ca2adc55d036e 0x156c2c388f71f3e 0x7e418384f70a96 0x148c2ae81ab0006) (w 0x44840ce89e683f3 0x29cc9024307941e 0x203442f886d0422 0x156e430886b10e6))) (q (q (w 0x13ca0d3c1a71df5 0xeba0d3c1a7036e 0x152c0d3830718aa 0x1604052855b2082) (w 0x13b45778b9d0c6e 0xe9c25484b51642 0xc29181ab03f2 0x1f520d3c55d1dea)) (q (w 0x12a45ee41ab8006 0x2c3c8d88398836f 0x1c0c7ae819483f3 0xc1e70a88f701e6) (w 0x72c53b8ba311ed 0x8c40ab834d16ba 0x30a42ee90c30c62 0x282435e8b9d0916)))) (q (q (q (w 0x158421984270356 0x3bd42ae90f5036e 0x6ac1838573034e 0x152c2ae81a721ea) (w 0x69e2ae86c10fba 0x215a0dbc9f10015 0x40b2183c803060a 0x454c34b43af9326)) (q (w 0x157435c81a689e7 0x152e0398058834f 0x3a322adc6b721cd 0x410c77d465d854a) (w 0x1be677e8c9a8d93 0x326a381cc9f1abd 0x33fc87347c381ca 0x5c400186b70faa))) (q (q (w 0xd32411c1a702ca 0x3aba32ec34f0cba 0x39c0058afd0456 0x3b8417e8cb101da) (w 0x439c463c2ab03c2 0x45ea472c6b70356 0x6dc1a987d724a2 0x4e470a87372056)) (q (w 0x62492987e2836f 0x33fc1a9924e91df 0x1f643e788ef0232 0x439c3eb87eb1ca6) (w 0x1adc0db87d10fbe 0xc29187d50d7a 0x6de4728823034e 0x2bba472d2530311)))))) (q (q (q (q (q (w 0x258454049158952 0x135423c8c2492ff 0x3d4587499f89a6 0x14c7cb49a783ca) (w 0x29c24d9cfb919fe 0x45144d389b306a6 0x22ac35b8865116a 0x6dc45b88790d7a)) (q (w 0x6de0d380030a46 0x1f5c0c880e1227d 0x208c0db86bd0272 0x1af43ea8f53034e) (w 0x265a0dbc1b70006 0x47e4873831f233a 0xc5eb848b034e 0xc7e0db85871642))) (q (q (w 0xc18f809923f1 0x6de0db85871642 0x1b7415580f3178d 0x39d40d28e54863f) (w 0x33fa36ece5d0dbe 0x266c08c87bd1952 0xfac037850911ca 0x230c44688bb1062)) (q (w 0x23966028bc69047 0x299a0dbc6b7036d 0x6c471949978272 0x1afc0db41b186de) (w 0x1a5c2d6863e836f 0x294455b87bd0422 0x14241b2876d1336 0x16b62f183eb1842)))) (q (q (q (w 0x15342a88fa518f1 0x1ef433e8d008c7f 0x1e543e4898b0f3a 0x84233ec4610bc6) (w 0x18fc433867d1906 0x21b443885ad08f2 0x2184435887310be 0x261a2d6c58d0a46)) (q (w 0x8424c3c139197a 0x14248cf876d156e 0x271c8bd922507d6 0x270623c85230b02) (w 0x37b40eb8d93193d 0x15cc6d183b51926 0x231c2b98c791382 0x1f5a2b9c5510a9a))) (q (q (w 0x98c49287330712 0x3cfc17f8ecd1ca6 0x1f441a881cf0426 0x5041a9837106ea) (w 0x269c0798c1b1366 0xed431884d51382 0x15cc7d28da30c7e 0x3e943b08da28c7f)) (q (w 0x26ca2b9c63f0ae6 0x15cc4d38b690d56 0x3e5c38145738c7e 0x15cc361463f993e) (w 0xc0d381b70b5a 0x16b623088ce8ae7 0x1e74783838715c1 0x11843ca87c91316))))) (q (q (q (q (w 0x10491d879c870f 0x1c4c691821b15c2 0x2d1c2e785830f12 0x11841b28363070e) (w 0x219c1f586750bc6 0x21ac439885f10da 0x1c0e12e858d10c2 0x32f44c381710c7d)) (q (w 0x4ac67147619a76 0x61c2e683010506 0x1bdc3e4838b071a 0x1f1c3de81ef0e7a) (w 0xd4c1ba91cf039e 0x134c5c980c10c7e 0x22442c0825d1a06 0xc06449889922a6))) (q (q (w 0x87c34685bb0ee5 0xd2c1e0895f02ce 0x2a4a0b3c63f069a 0x473c1a887bd0426) (w 0x18ac0b3835302d6 0x125c41583010c62 0x21d444891531096 0x1c0c3b085811132)) (q (w 0xc0629186210d72 0x22f41088a731595 0x1f923b9c8c31176 0x29fc349479596ee) (w 0x62c83f80650c7a 0x1e043bb86f70f7e 0x235441a88cf1e0e 0x1dcc7a9879507d6)))) (q (q (q (w 0x18fc2ce859706a6 0x134c5c984d10182 0x160435c85231a06 0x18c40b347618ec2) (w 0x3f1c00541678c56 0x73c11587a30b76 0x5ac1b8837506a2 0x59e245863102ce)) (q (w 0x1c0c0b387610601 0xc0629186210d72 0xd9414283ef19c5 0xe2c1c78b470b9a) (w 0x1cf43e487bf1b32 0x15ac3c087750eee 0x212c3fb81ad060a 0x21d444891531126))) (q (q (w 0x257a1f7c88d1132 0x4e42a547618782 0x1948658d7e8a97 0x1dcc07b831500b2) (w 0xd4c1a0854b02d6 0xfbc3b0863f0016 0x1a2c21a8637055e 0x136427e8cd50d0a)) (q (w 0x59c2c0825d0602 0x148c31086b90e06 0x7843438cb08603 0x1c0c0b383012082) (w 0x59e29186210d72 0x226444891530b99 0xfbe47787ce8603 0x169a3cac1d7219d))))))))) (q (q (q (q (q (q (q (q (w 0x73a3d1c3c103c6 0x1e8c31f83751e2a 0x148c38181671bae 0x6dc20580030c42) (w 0x59e0d385730d72 0xa0423083870f3d 0x21b443387d10422 0x2184435887310be)) (q (w 0x1fdc39e8e62870f 0x1a4c180832d0f2e 0x27bc1a7862d0426 0x1604771800b0282) (w 0x2582381c1cf1126 0x231e1a5834f0282 0x231c477c22520b9 0x223443a884b0e06))) (q (q (w 0x13442cb84d31a06 0x1c0e5c989b30fa2 0x1f5c3f291010fbd 0xbfc19691d10332) (w 0x27bc024862d0d26 0x73c77182350282 0x23bc3e884d31a06 0x165c3818b93118e)) (q (w 0x59c2c0838709a2 0xc0db81a70d72 0x2fba381c5730a46 0x1fdc0d688c798fe) (w 0x223443a88931096 0x844534893891df 0x22ec43d88bd13aa 0x2fbc40049879186)))) (q (q (q (w 0x3e3443f8855119e 0x1e043ba873d0f92 0x84c0cc89870ad6 0x2c0a0834f23a2) (w 0x37524e0c4d90b02 0x16b24e0c9c1027a 0x16b6222844307d6 0x1d6e2d6875b04c5)) (q (w 0x26cc3e889c111dd 0x136468186b90a46 0x270666a843509fa 0x4647a98e5307dd) (w 0x84441b43ef8a46 0x1f2486d883b106a 0x15ac3c087750dee 0xfbc8e88199130e))) (q (q (w 0x30407887d111de 0x1c1e089a709ae 0x13f466a84351382 0xe1c681870309b2) (w 0x15cc35c81670b02 0x148c00181b7034e 0x233c24f880087df 0x26641a6449f90aa)) (q (w 0x1cd43df82c28e07 0x23bc24b8bef09d2 0x454c449884b0fee 0xb0e446889910ea) (w 0x1dc47a98e5322e5 0xd3429181190a1a 0x15aa4c3c7d1197a 0x230a4e0c8bb13da))))) (q (q (q (q (w 0xc542b54395872a 0x27041f585cb072a 0x1db44cd8ab70eea 0xd3408c81390a1a) (w 0x261c26c84fd11de 0x18c438189a70fa2 0x16041c383ef08f2 0x69c2b986b902ce)) (q (w 0xfbe2918003036e 0x3b347a98e5321f1 0x3c3424f91508b97 0xa04865879e893f) (w 0x21d44488893107a 0x2202381c88d1132 0xe243f5887f1582 0xbfc2d6875d0e7a))) (q (q (w 0x18b426886930756 0x303c1a88ecd0c62 0x16043b9819300ca 0x24540479f8fa2) (w 0x2a3a4c3cefb0d92 0x1e4c43f8ecd1ca6 0x11e431883510426 0x1f440018387130e)) (q (w 0x148c2c08773062a 0x394c75e87d69383 0x1a4c3168ecd1ea6 0x1f443cf89c1065a) (w 0xc1c387030b76 0xbd23cfc5230b02 0x27061558ba903b6 0xc2c083870f3e)))) (q (q (q (w 0xe2443f479f8a46 0x110442683eb05c2 0x1cf44e58a1f04ca 0x432c2b487810eea) (w 0xe260c980651d9a 0x18f47c68c7d11a9 0x1f241a886370426 0x16b2426c56b0eea)) (q (w 0x16426b80650756 0xabc4b0834101ee 0x1dd450f8353109a 0x40b446745ad8ad6) (w 0x11e46e683eb10fe 0x15ac3c0873d0b5a 0xd4c2c08389062a 0x221c81688da8713))) (q (q (w 0x23bc1c487728b5b 0x102c3cf84d909fa 0x5c40ba816b06a6 0xdc40e789c10fa2) (w 0x16041c383ef06ea 0xc0db81a70d72 0x5d60b385730a46 0x16921c4c97d0fad)) (q (w 0x16ec0ba83c103ba 0xfbc1b88375039e 0xc2918581070e 0x69c2b986b9036e) (w 0x13f462f417582ce 0x2b84875879d063a 0xfac14084610bc6 0x217c43688670fa2)))))) (q (q (q (q (q (w 0xc76430886b10e6 0x664865898f17dd 0x4e44cb87370fee 0x18f427943879126) (w 0x1f242dd86930f7a 0x89418081cf11d2 0x37541a7800b0426 0xebc56543ef9132)) (q (w 0x73c0f780d0875f 0x2c2c182250f12 0x26646ea834f07de 0x1f0c44c858d0c42) (w 0xe1c1618497075e 0x375c33886211096 0x224443a8899111a 0x26ca161c83d1126))) (q (q (w 0xb0e1618387934e 0x148c16183530e05 0xbfc8c442c38d72 0x1cf44e5838f04c2) (w 0x1f7c865922d0f02 0x8943eb81cf0b76 0x3b3401989610426 0xd341a781990526)) (q (w 0x1f4409c89970e6e 0x18bc8a386928067 0x1f3a1f7c5bb1df6 0x3047668f53206e) (w 0x168431781d109a6 0x16ec1f7832d0d26 0xd3c4b08225039e 0x1ae44cc8dd5069a)))) (q (q (q (w 0xb0c6eb80331bae 0x105429186b9063a 0x37b42d343ef8fa2 0xe1c1f780050782) (w 0xe1e29186b9063a 0x21ec45e8085075d 0x15b2042c8c31176 0x2b0444343ef9bca)) (q (w 0xfbc89f919713da 0x265c76680852196 0x3d4c1d740858fa2 0x230c45d887b117a) (w 0x2b043f543ef8fa2 0xfbc24bc7e50fc6 0xb0c1c38353010a 0x148c35c831d082a))) (q (q (w 0xb0e4cc897e810b 0x1ff4140806f1cd5 0x214445e89d51062 0x31c86d438790f6) (w 0x215c41b880307df 0x91c170870489e7 0x4404875902d057a 0x22cc43f47378502)) (q (w 0xc6c0e887370b46 0x1bdc50f84f308c2 0x1e043ba873d1396 0x7bc2dd83870ad6) (w 0x84c1128199039e 0x2664004834f23a2 0x23bc6eb858d0586 0x13f44d984d90fa2))))) (q (q (q (q (w 0xe1a019cdd70066 0x21ec41887fd0342 0x15ac4ce849e83df 0x46409c81ef062a) (w 0x1f7a18dc4d911de 0x65c1098065230e 0x664078834f1d9a 0x1f4418d91d1037e)) (q (w 0x148c0198007134e 0x13646eb84350d72 0x3dc438b403389fa 0x18f42d181d104ca) (w 0x73c3198ecd0b76 0x64403284cd180a 0xc6e3e88dd70326 0x13cc8168acb10fd))) (q (q (w 0x1cf437b87bf0b5a 0xc542b587810eee 0x13643e8831b03de 0x2cd218dc70309fa) (w 0xc6c1c3c2ab11ca 0xd4c0b5837502e2 0x156418e80850066 0x49240b381751642)) (q (w 0xc29185730d72 0x3c1a019c1b7034e 0xcc3ee40859316 0x2c01b821a8067) (w 0x1e8c3c4848b0e26 0x160c11e8b2117ae 0x19f45a385cf0b02 0x219c1f585e30cea)))) (q (q (q (w 0x21ac439886d10e2 0x1634310852310c2 0x18c4622416784ba 0x8341ce8165069a) (w 0x16942e2828b1e82 0x18fc1e081e30f46 0x596360816706de 0x219c3e880352309)) (q (w 0x9e4729875a806b 0x134419483ab103e 0xdbc1a78213130e 0xeac3ad41678fa2) (w 0x40c13c84d71ca6 0x6e41948177103e 0x28440b384af0a0a 0x84c1a68631138e))) (q (q (w 0x59e3e8836f069e 0x207a0bac1991771 0x37548e8832922da 0xa94161834f0092) (w 0x86e1b78999069a 0x86c0dc850502e9 0x148c0b38b21138e 0x2664161834f0092)) (q (w 0x73c1b789b30362 0xa94161834f044a 0x59e1b78999069a 0x5d63e980c70f95) (w 0x49240b281670069 0xcc00181b70d82 0x468c5dc4167834e 0x148c5088c9b01ca))))))) (q (q (q (q (q (q (w 0x84c3c992248437 0x135c23c86310696 0x86c257850501ca 0x269c4e383c12492) (w 0xdbc47385810a46 0xc01a92490782 0x49240b280350362 0x6dc01981a70d82)) (q (w 0xcc4d581670006 0x23da019c0330d76 0x161c8fc863f233a 0xd600181a70066) (w 0x161c3558b6911ed 0x59401a809882cb 0xcc2c38b2123f2 0x4e46b940358006))) (q (q (w 0x59609c8ede8133 0x1c7a0b3c66b108d 0x164c10841b18dae 0x1dd450f87c911c6) (w 0x6c441381a51e0e 0x217c18e816723c6 0x218443583eb0a46 0x1aec433887310da)) (q (w 0x59e2c388690d72 0xd20d8c96106a1 0x8ac2a5421b8d72 0xa2c0b892008517) (w 0xd3a145c1650c7e 0x1a5c08c87bd0f1e 0xa962f183eb0bd2 0x266c72e8775150d)))) (q (q (q (w 0x161c319812f180a 0x3dc56b412f89b2 0xc6e1c6887a8587 0x3a147a9823b1e0e) (w 0x1046a082c3001a 0x173c23c80970426 0x1cf43e4898b1842 0x1f1c3de87c506a6)) (q (w 0x17a434b82a50232 0x396c2f1812f0c7a 0x48c473b825d07d6 0x163c36f409789fa) (w 0x1dd476a860b0ada 0x178c2308a510eb2 0x142472d876d1336 0x3974918812f87d6))) (q (q (w 0x25c5ce8e7708f2 0x10d4924840b0516 0x161c59085591cb2 0xd400181670436) (w 0x148c0d381b70066 0x178c875887c812f 0x396c91892430cd6 0x8ee4cb87d31cee)) (q (w 0x15ac72d8c5b0eed 0x18cc5ce863d09b2 0x39dc918812f08f2 0x161c72e823b0dba) (w 0x148c72c80970fa2 0xc0d3803502ce 0x6dc019821b2492 0x26cc0b590cc812f))))) (q (q (q (q (w 0x208a097c2ab1dc2 0xd4c3818f53092e 0x148c0fc80f51366 0x2cd423c8b690c7a) (w 0x161c8f1812f0fa2 0x59c04b831f070e 0xc0d381b7006a 0xcc2c3821b2492)) (q (w 0x4ba04bc0350d76 0x22b40d3925d23c6 0x161c001809710ca 0xc7c91a41678066) (w 0x492445590eb24ba 0x222c29188790d72 0x178c456800310ca 0x59c42086bb116e))) (q (q (w 0xd404b88af1162 0x69c0db80330b0e 0x5944f581b08007 0x18c46e840338272) (w 0x18fc64f834b1726 0xc408b4035845a 0x3abc09786310d92 0x38ac6a08351039e)) (q (w 0x5ac1b8817306ea 0xea42bb8033006a 0x15342a886bd15ee 0xc6001822d034e) (w 0xce21984271411 0x12a425a904111ed 0xc48af80330ab2 0x1e82018c1ab0006)))) (q (q (q (w 0x23dc2c290931f4a 0x69c00180310d7a 0x5644cc8396806b 0x24d47d28da31a62) (w 0x6ac00181a7006a 0x12a42578b9c806b 0xd48af88f6812f 0x764856412f8006)) (q (w 0x2cac0fc8b0f0a0a 0x430c2ee8231216e 0x25c2ac8433084e 0x4bc001915f2492) (w 0xc60d58031006a 0x5c477140358d72 0x2640c981970016 0x1f043ef412f8272))) (q (q (w 0x64c078800b227e 0xd3c6a081710322 0x1f7a0acc13909b2 0x5ce0cc81679e0e) (w 0x5cc0c88e15196d 0x194131871b1316 0x5641098231025e 0x4e43e885230502)) (q (w 0x27ca097ce5b1cae 0xc14880415980de 0x46420d4173835a 0x1f3c03781a51d7a) (w 0x396472d82811cba 0x2c37e80991cae 0x1f445ce848b0c62 0x3c1a04cc2310426)))))) (q (q (q (q (q (w 0xa048cd87cf02b2 0x4bc72d8e5703de 0x26426c84fd11de 0x177410987d10a46) (w 0x6ac01986b70bae 0x109c2198031034e 0xc8af80970ab2 0xc435d80352492)) (q (w 0xa048bf82628067 0x3ef47bb89168133 0x17740d590c31752 0x25c2ac8433084e) (w 0xd48af92490062 0x2caa001c0330006 0x10345044031845e 0xde42ab8c9f0d4a))) (q (q (w 0xd635790e68067 0x3a2c28440978006 0x14c7dc412f87d6 0x269c005415999fe) (w 0x2da482085870916 0xaac35486a113de 0x69e04b80030356 0x40920d8c6b30005)) (q (w 0x6c41b641b786ee 0x1f420d8c1a70006 0x46409c82130b96 0xde40198cff1f72) (w 0x6ac35881b10aa6 0x1ad40018097034e 0xe00186af0006 0x32b2019d2230f9d)))) (q (q (q (w 0xbf204bcda31f4a 0xe441c41a79e62 0xbfc14c8a7a8073 0x6ae0f08e0905fa) (w 0xbc4005802104ed 0x32c41241b18552 0x14c492040cb8ff2 0x7e60158fba83df)) (q (w 0x1fc210dc77f180d 0x241c804423b8cda 0xfdc4d8428b830e 0xb0e01085be854b) (w 0x24e218ec6fd1aa1 0xa0489c82810e2a 0xd9c34d431f80de 0xdb661684428653))) (q (q (w 0x25a1b7cc1f0f01 0x13a43a340978a7e 0x23f466e438789ca 0x9e460a4397929e) (w 0xe34816838b05fe 0x102e0e888f0873b 0x1d7a150c2a11f9d 0x35d221ac499097a)) (q (w 0x1bc221449781ea 0x1164293856c8933 0x134c1668fa8893f 0x2b2a166c6af05ee) (w 0x389c2e044af8a46 0x30e06186d0899b 0x3e9a272c1451f65 0x42540c544f3840a))))) (q (q (q (q (w 0x1400480f88a97 0x154e0f982608a9b 0x10400a81f31509 0x6241328263011e) (w 0xaf437b89cb0316 0x15ce2448b568aaf 0x23c00a80410da1 0x436c0c4826504c6)) (q (w 0x15de03788fb124a 0x2b5a2c9ca210ad9 0x1c122d6c0070f72 0x155c1c645bf8aa6) (w 0x44722abc73d071e 0x1a4a2e0c73d1396 0x392408742cd859a 0x17a60a58d8a8b97))) (q (q (w 0x3dca305c42f0bb9 0x1bdc0c5467d8012 0x1aa62fc85dc8d43 0x2f6235ac1cb0b89) (w 0xd9c81646c988c2 0x1aa61fc86a88dbb 0x2c9a36fc281162d 0x147a381c3dd07ae)) (q (w 0x1eb45864705829e 0x1c568628a8a8e27 0x1c5e15480a306a1 0x12ba38fc56f10f5) (w 0x2af40e744af86a6 0x110239bc22b1d72 0xc8c17b47558eaa 0x1d7e0f085a68eb7)))) (q (q (q (w 0x33fc17b824d195d 0x1db61558b0f1622 0x51c7de818f05f5 0xc5c17b418f81e2) (w 0x1dfe1f588d28ee7 0x1f42288c76b0a21 0x88c6db476b9f06 0x4642864789839e)) (q (w 0x1e4e59287d08f1f 0x2a7a3cfc2770fa1 0x25e43e847a19af6 0x1eb649887d08f47) (w 0x11023dcc6d7152d 0x14444a747c197ea 0x3c2c3e847c5825a 0x1fe67f287d48fe3))) (q (q (w 0x1f7a40fc0751901 0x198c45f48238ada 0xa2c432483d9172 0x29048174047808e) (w 0xa2e43d88510ffa 0x2106800913f10f5 0x3102426c1a1205d 0x4f484248b38502)) (q (w 0x23960d08b32917f 0x1f5a261c4c3030d 0x48467c48e794be 0x23be201852091d3) (w 0x440248bc90b1815 0x19b442a493585fe 0x2b6468149879142 0xe3c1708260933b)))))))) (q (q (q (q (q (q (w 0x297a4d5c73d1396 0x44ea174c2e305d2 0x1bc6c849c180de 0x3c1a4e9c2811272) (w 0x78c86249d58a52 0x27b60e58af493cf 0x114a38ac71504ed 0x1ecc1a5426b84d6)) (q (w 0x2ac24747b3869a 0x99a4f9c4a90a2a 0x43143e849ffa2d6 0x136c26e87469413) (w 0x14640aa851c9443 0x29060ce87b082ab 0xe2a539c2971e6d 0x1340d84a8591fe))) (q (q (w 0x2cd20d8c2f104ee 0x32c40f08b9b0b0e 0x2082543c22b045a 0x21b20cec885033a) (w 0xa1a545c8b1025a 0x466443d42878d76 0x2a7e2438ff09527 0x2a8650880f3128d)) (q (w 0x1f3a130c28104c1 0x2b6637b8ac18316 0x11da474d03911d1 0xd546914aef87ba) (w 0x81e1038b9e95eb 0x2bfe203822f0bbd 0x426a592c47d1d91 0x1ccc8164b398806)))) (q (q (q (w 0x1d563aa860e968b 0x240a887bb14d5 0x81e103902c8f77 0x23b25bbc02f0225) (w 0x46d47a84ba18806 0x2ee61828e6a974b 0x8b413981fd1261 0x2f1e1188e909777)) (q (w 0x42d25e7c56d1155 0x2f525ebc2790502 0x2e7444f4bdd8556 0x195c1d3860697eb) (w 0x162c48186930bba 0x2f7478a87950b76 0xbb415581c9051a 0x2f7603b80510456))) (q (q (w 0x29ca5ffd0cb0fbd 0xbc45368f3704a2 0x302677f827094db 0xbc414f8bdd14da) (w 0xa1c026822b0042 0xa7c1468c0894db 0x3026766914e97bb 0xaac67680f52341)) (q (w 0x20c40d08a929827 0x3b7218ac3150ffa 0x264c83f47798ef2 0xa045704993871a) (w 0x182e212860a9527 0x22f260dc1411f65 0xaac8d048d191a2 0xd9c1d74c1f81e6))))) (q (q (q (q (w 0x20cc5a48818984b 0x20667f78ff5115a 0x25f25a4c22504b5 0x309e41588750936) (w 0x30b644090fb0719 0x204444c86dd10e9 0x39fc4494c3f9126 0x20cc03788189893)) (q (w 0x20c487b88289033 0x21ea625c8371056 0x436c25c88fb168a 0x20c43908c4a968b) (w 0x313680c91aa9897 0x3fbc399902d10f9 0x3132628d0db11f6 0x2264445888d0a52))) (q (q (w 0x314662585fd18a2 0x309c2228f710ead 0x29541f48ecd1ca6 0x16942d083ab0b16) (w 0xaac5298df317ea 0x11161a982f10182 0x1bdc1c690db1051 0x1c844184a558e7a)) (q (w 0x436c515901a8e43 0x314e14089929457 0x20c4414883b105e 0x314c4454c57906e) (w 0x224c44c888d10ea 0x162c7db8a2a98a7 0x2e742688bb50756 0x315c62990c10fb6)))) (q (q (q (w 0x11141ba8fb30c0e 0x1aec06083530686 0x1a0c342863d183e 0xe9c8fa83a50d72) (w 0x304c14f8fa90cae 0x1adc15586af21a6 0x12641c887de888b 0x13442d083ab0b16)) (q (w 0x43043ac87db173a 0xe4606081870de6 0x202441d836718ad 0x126c6294b9d9052) (w 0x5045ce839110ea 0xd3a1c8c119009a 0x434c8fa8391088a 0x3ea432b83a5074e))) (q (q (w 0x18f43428683053e 0x307c35d86b90d5e 0xaac1788c130d6e 0x73c5da8bf48723) (w 0xe4411882250b16 0x3ea432b83a50d0a 0xaac3578c13053e 0x8ac53682768723)) (q (w 0x11163578c1305e2 0x16a462885bb1f65 0x17f232bc34f06a6 0x1b7c4144a6d968a) (w 0x21a36fc8371062 0x2232043cc1f088a 0x1b7c2fe8c4d14da 0x2234294888a8dbf)))))) (q (q (q (q (w 0x14743908a6d1132 0xd4c7a986df0a46 0x46aa536c4d9069e 0x21ea40ccfef1032) (w 0x20645a98b459cbe 0x2ab452982eb0dbe 0x132c53681530282 0x1abc35c80c10ce2)) (q (w 0x227c2c484d90d76 0x1b7e3e889030b4a 0x1f4435c8f530721 0xe4660f86bb088a) (w 0x3c3c1d4847d113d 0x16ec68a8cbb07fe 0x1abc7d986570b7a 0x1aec35c8f530fa2))) (q (q (w 0x1d745ff844087ff 0x3b347298c2714aa 0x37cc12a805907d2 0xaac1a7835307fe) (w 0x1f4435786b70182 0x1ae40438f53088a 0x1666098c1f0d76 0x30fc76681671859)) (q (w 0x61c47d87330eea 0x54c0a08a531896 0x16a47a980590232 0x1abc35c8c130182) (w 0x307c35d84450fa2 0x1b7c34940598d6e 0xbc417682ab00b2 0x111460f86b71826)))) (q (q (q (w 0x152c3e740598722 0x84c7a98ecd1ca6 0x1ae422287d100b2 0x307c35b80c10d76) (w 0x15b41408fc080b3 0x17f445c887d119a 0x22e2043cfef1fea 0x21c7f789632146)) (q (w 0x115c2dd8e4b0976 0x346470d81cf08aa 0xd1c112823100ae 0x1414f82ab009e) (w 0x1ae402c86b71826 0x1aec22287d10d5e 0x430448f808682cf 0xebc3eb40878b16))) (q (q (w 0xd4c3f287e30fd6 0x21c22b8b61069e 0x430448f88cc810f 0x50452942259fde) (w 0x178c7fa425582a6 0x29443ed860d1c32 0xa0481687392182 0x28547b342ed8b16)) (q (w 0x148c83488790723 0x22c41c8881c87ff 0x14a429b83ff05da 0xbb443d43918a46) (w 0xd3c1a98391117a 0x162c043822504aa 0x1f4435786b9000a 0x43c5a90d76))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,47688366808428672603897123629693132814),(1,1094496220117393614),(8,747804643539490373091471999016),(9,1044962120432017454),(22,64987400553562886739443847),(24,8670938089180433309847),(25,86871888109601),(26,2072758),(28,5111781306086415294320222111416352),(29,309519165923789298674753200160),(31,827043686533867342118183862342),(35,86446239720617418101612566),(44,9187406393047214612631),(56,72542633411202530060918817),(66,15827815375333176762400),(67,22747317947841155759236606095985860274436902576160),(68,9187568539678377894089),(74,6368958884011645846577117779017768),(75,8929264586899236511901),(76,6125797787819870336855373083172906),(80,954879131560116373),(86,116010826260627),(97,15089576277628300640262),(101,963870386419859479),(102,123623216985036756824997898),(104,1842040971433844776),(106,65289927079803932852248712),(127,71031291808897980798419078),(141,1841989291971141638),(142,309519165923789313519502458912),(146,1751932692720738310),(148,5801308950768048777592174132060182),(151,32342160285473544417697806),(152,1022612225890252600466699935773),(153,136354878570574),(170,66499000698567076326113426),(172,1094478076094898315),(173,981886983952621703),(178,7932942221043364503687),(179,616564566393018469766139142176),(185,279803768724178326555627741209),(186,100065758928919),(198,1753203),(199,532370740964006568498822340743),(205,864778000343957537),(206,9150449837458353037343),(207,3579078221848289452046),(211,7932924208295196278922),(212,8855139800492855271457),(213,4685689757393953241241532473016346),(216,56524034381555443589931159),(218,8855419053355559501905),(219,9335147005211651268781),(226,18943669410322057190275958781503733807),(227,222104838832168),(247,4612095886679368613917),(248,131955757572208),(252,109413756493959),(259,279807093454649707523289243680),(264,109412398870107956041179215),(266,100057638707223),(268,13355924648406880313355),(269,616567590146571189319584022696),(285,100065759387672),(288,8633913992795529773222),(289,386576056749472643801173466243810168381466),(298,9298167922280885215325),(303,1059696320886729280101571313679),(304,11142342363015744405542),(309,7674777888649905578151),(319,8043618171433854951451),(323,1581239),(325,37222805922695227471906260298668179487),(326,1085468127255675049),(327,72846045570359781772984472),(328,117658348314654),(329,131954281685166),(330,1013431426086068363),(334,13355929156955920621615),(336,968375087236817043),(338,8523382168583667310797),(347,240188176272882659873069162527),(348,9150566911255912357917),(351,1013428126947156118),(353,1089990971020664967),(354,128150416794022560659816468),(358,616567288136468207895427080342),(372,19647073926784454924361742),(373,1008911880251736097),(384,896344759624742151614636867626),(387,8855256894083166642233),(394,1008911880251703329),(397,96722330575259264895811616),(398,8523368657784717566090),(399,34155069282441135797829663),(404,14020088509750529499165),(408,777460801270952862130324717608),(411,105563586494497),(420,136355548913776),(430,1032515439619671655611281924127),(431,102266997989527),(436,37478951172067865624117276),(437,8523373161384681005198),(438,100953275899579284265820174),(439,1589874576673144864),(445,968375087236645023),(446,1035937327380496551),(451,1837521980254421017),(452,58030653166981421912473614),(457,986407080079843475),(458,9298240005718076661856),(459,309512515282083774287235506190),(460,73450729886136376067539078),(462,96722588789153246367678496),(463,8929264587446643253417),(464,216059672625224),(470,710651029405472784137509625887),(471,309519165923766780676683456544),(475,968386083560824967),(503,86441110935733452277014553),(504,7343049349592778218679346689310730),(505,32039633624114613744893962),(517,50475051315882719361450016),(519,130305953980587),(525,14508844018487257410519054),(527,309514329630138465305336471574),(533,13624508557),(538,4206258514807447158802),(539,138554573168781),(546,9187320822455002849431),(566,1085481323207401670),(569,131956429430990),(570,131956831314032),(573,240188176272918688670088126495),(584,1089992620221554834),(587,972895730905047175),(588,12322785372643577421855),(589,9298086840439994327101),(591,12986944727088460570656),(592,4612122915974116999197),(599,14020520895449146466411),(604,279803768576604364068803043350),(609,10551929468961325047834),(614,8855486620552029077654),(625,1117015863091470423),(626,8080516178031825715357),(633,8929061901823307538601),(639,136903761952921),(640,14832836817),(641,1117015867454570701),(647,57491484122092335728539755907505143818),(648,1292583126337929242),(653,38884381549102805915778324874065657998),(677,14508844018487257410486286),(678,963857191877664907),(679,1139531116141191322),(681,11142090152090762821673),(682,129204093018158),(683,130868618266211813188427790),(685,1974454),(686,1135030266232520860),(687,932353984919879819),(690,123158188458017),(696,7707909931336695836263705259753531),(697,8523382168583599734931),(699,124836680667673518697349151),(713,1508759207657734176),(725,1139545412208287850),(726,69521167655635012883234963),(728,111234457600773039487164461),(735,6125540257300004097690147737665578),(736,1072111387911702669827462397966),(737,9150634525731381903510),(741,534853269544185811960295751823),(749,8670987641972487217325),(755,8855491084563197567006),(756,1058448728715944075),(758,15348200029416728420384),(759,33853944816841031007174696),(760,37480722275694266527842348),(770,1080994218401956011),(773,129206643695786),(778,1135036313881665675),(779,1085496716705521803),(796,95662813470735),(799,8965964399368870273158),(802,138553901154419),(803,1040455772629491847),(804,36272091640008663774887976),(808,1139544311555875029),(810,76473708738656327737770163),(814,8965964399368870363290),(823,14352107383980324208694),(826,4685546137609459657245335354990652),(828,1139531116342124698),(830,96768768565387),(831,1020099166546597742856454406176),(832,1059731987518848873676346228762),(847,9150688574425945243852),(848,1950076232918024206),(852,1139539912234213546),(853,136355885326525),(858,1117024664621220021),(866,213856219643910),(867,8486466158039661658246),(868,34155733468823776454246414),(869,14206428078128464511811598),(870,213308745809960),(871,222652312666118),(872,224851335921670),(873,224853617901608),(874,83022926962826),(875,96217938935951),(876,3514655),(877,3547451),(878,96718677764131256539545629),(880,25993897478173524536410118),(881,856725237389638869256136818714),(883,932341891634348167),(885,3416349),(886,3514653),(887,1292601819780579388),(890,128105185640615),(891,3547423),(892,8523368657782637453447),(893,218256548134952),(894,118761685377159),(895,14462787848422581518390),(896,15053083658781287170102),(897,1058466323519627465),(898,990912328102273183),(899,279806791223248854758038175773),(901,3350823),(902,3186987),(903,3219755),(905,8486326530506415587471),(906,932341341542989970),(907,842273747041968275),(908,3481903),(910,34155991687194967395319822),(911,106393737132171901589258272),(912,9298167939323516395550),(913,3187043),(914,3383611),(915,32340979549718945017839630),(918,160950341171361675045633237014),(919,66497856824778177679360139),(920,64685206127272410331078795),(923,6899893027717902352523),(926,3547457),(927,279803768429039432424491483185),(928,3219811),(929,218258695880776),(930,222656742391880),(931,224306009833544),(933,1058470170803527819),(934,10552519497137359413270),(935,3219787),(937,128658297241706),(938,34156139261164601313984526),(940,3481935),(941,1121496924475957398),(943,1040455772025577647),(944,1044962121572802695),(945,136355147202666),(946,3383639),(948,2842945),(949,6789226065277897228334),(950,1094477526070411414),(951,3514715),(953,824258249557745814),(956,10588994101595125514272),(958,3023201),(959,9150638968849547518027),(961,968374537145081902),(962,73449032767654550889013386),(964,8892389088408227872910),(967,1558330689396105298),(968,2973999),(969,792727003308638254),(970,1121523314097250473),(973,96722920790020773563031584),(975,93469629595694),(976,1116998272919207993),(977,1044962122311065646),(980,36272091640008665385730100),(981,8966176086144348250251),(982,1058448727910498350),(983,103915929870504),(984,11806208973589243494429),(985,8633923006042299809964),(986,13024383203014439329814),(987,1117024664621293736),(988,70729023424472431599960202),(989,8634062628076712738963),(991,3416445),(992,24181431311140196295327758),(993,1040450275608043655),(994,27506087995559712257204238),(996,3383659),(1016,1053944579802603566),(1020,981886983817388059),(1023,1121514516997619865),(1033,126458199769116),(1039,986402681496264843),(1041,1585390220311396384),(1054,133056343834720),(1055,2535581004225146087821917471105046),(1056,1008911880117485601),(1057,12986944725439260139551),(1058,9150639005139001606187),(1062,2398346975798534291481),(1068,16644980918),(1073,7896044216647773003834),(1079,1040450275608486038),(1089,133055269830720),(1095,8523368657783106977930),(1098,8523224525001301680266),(1101,126458468679770),(1103,16242229462),(1106,16644980950),(1107,792357796324418850233786949664),(1113,34155991687204313848209440),(1119,601707171445247329423250923675),(1122,874040981626041832441477595162),(1123,2292152473388800892537029227970585),(1124,1085484072322023566),(1128,8855446079355061403737),(1131,940906974040123966614305194044),(1134,100615582834826),(1136,105564794134577),(1137,12322934001327489499206),(1138,10551929459065653248025),(1139,58030505593037079043112974),(1140,37782289539703984942719001),(1141,8523224525001234464906),(1142,113813011112078),(1143,1058466323049865370),(1144,19647258394225192691089440),(1145,69521167570066619963170950),(1146,1884281),(1147,16644882614),(1148,16980426934),(1149,3383583),(1150,2629919),(1151,1445673074652561430),(1152,8264979067335235330075),(1154,972895730972352647),(1155,10551947470165694996502),(1156,118207567044691),(1157,131955691233486),(1158,19647258394216945615585302),(1159,111610229284998),(1160,1040449725315334286),(1161,783720354011013254),(1162,995413729444724886),(1163,39881302521181481559280850763831771276),(1164,1292568830941724704),(1165,977397681265098894),(1166,1094503917638443206),(1168,139103053766856),(1169,4868362680282907021925142939369612),(1170,3383599),(1171,119311441690777),(1172,1094475876802961555),(1173,73450766883216111613165715),(1174,954876934080757899),(1175,2031846),(1176,1058448728514674830),(1177,2072663),(1178,458071970269077539887304269856),(1179,932345738918355079),(1180,11806425149669892284448),(1181,8855419025868775497821),(1182,2482463),(1183,8855301932278463569979),(1184,1094478076094701715),(1185,2031830),(1186,136355549724784),(1187,136354475982944),(1188,968386083359498375),(1189,8634085150470546735193),(1190,16644882646),(1191,10551947470165694996494),(1192,86441775180659589822799886),(1193,16644489303),(1194,16644751542),(1195,990912328437907595),(1196,1040440377856114857),(1197,11142315338119512449038),(1198,123155906043937),(1199,1044962120431952007),(1200,1094477525801844870),(1202,968374535870169230),(1203,1094498968695120022),(1204,37781330205429361757511722),(1205,1135043461982617785),(1206,118211527385238),(1207,932333094467510411),(1208,10551974489564368805902),(1209,109411771653769707727052827),(1210,2629947),(1211,9298240006266692165771),(1212,1044962122311065775),(1213,1445673074652528654),(1214,19647258394216945615552526),(1215,73450877460084016599351430),(1216,76171182140359338062487722),(1217,968361891486449817),(1218,932341340871843994),(1219,128657223237738),(1220,1292586425543950368),(1221,3514721),(1222,2892097),(1223,1445708812874547232),(1224,1364634672860545038),(1225,309520072249192106574746091552),(1226,120407060603014),(1227,968376734893449369),(1228,102814874558598),(1229,3383643),(1230,75264598230903135491145862),(1231,534855082268526168386226962446),(1232,3416379),(1233,2580767),(1234,707150362641645626),(1235,8966158069546815512711),(1236,29319845686888028321480733),(1237,130868618297737561342558240),(1238,3099395317540793450536),(1239,1013431426891784399),(1240,1040449725382910154),(1241,8965964399369407144070),(1242,1094495120471548102),(1243,8043496567099238236206),(1244,34154552733070276633559054),(1245,123709286916303),(1246,986406526565703831),(1247,120407194820742),(1248,23878683261842879380979743),(1249,138555109851260),(1250,1035929630799093894),(1251,136353267761230),(1252,117660630564928),(1253,3547439),(1254,138552827887740),(1255,1040432131183337622),(1256,1139531116342493384),(1257,279798327561762288056119066655),(1258,106390084321065885076414496),(1259,8670811988390934077609),(1260,932347937941610635),(1261,1058466873409659027),(1262,932341891634380959),(1263,463044586721198944640872071222),(1264,213310893555784),(1265,136353804664890),(1266,136353804435486),(1267,1040445325121503367),(1268,990912328437588107),(1269,788217906391629963),(1270,131954281717937),(1271,103366643826827),(1272,73450176483814163774267526),(1273,121510397894811),(1274,413501292967003890497974697998),(1275,1589806406616612896),(1276,986391133402873998),(1277,1085468127255666827),(1278,8929174493463661822102),(1279,11142887365091109683214),(1280,102815008776326),(1281,74962256293718160435437736),(1282,788217356300238987),(1283,842269348257251467),(1284,932338592495231022),(1285,932341340804694166),(1286,136355683762240),(1287,136352328237120),(1288,136354475720800),(1289,98416693690502),(1291,1139547611231699122),(1292,1094504467595583658),(1293,19647258394225192422604814),(1294,986406526632845459),(1295,3383631),(1296,1837521980254511180),(1297,1589814654229069838),(1298,3416411),(1299,1094503917571162290),(1300,9298280537558256320614),(1301,23879015370789649801011222),(1302,121508719665298),(1303,7674777888649368551558),(1304,990912328639307915),(1305,1044962120432017583),(1306,1040432130981970062),(1307,34156139261156903793066016),(1308,1134992872366907451),(1309,8486340029205837258813),(1310,19647110820264355939139598),(1311,116560246309013),(1312,11806208973589243486237),(1313,14508844000472858901004302),(1314,136354878177310),(1315,9150593986187239162008),(1316,136351724069015),(1317,842274297670262931),(1318,69823399006950930005614726),(1319,8855446081008020537486),(1320,3481969),(1321,1135030266030686301),(1323,1135039063399211180),(1324,131956429463761),(1325,1040445877024571527),(1326,94905289007684416478355482),(1327,19647110820272602746191886),(1328,70730204160228680669446282),(1329,8634058125027579117706),(1330,716158662750707862),(1331,968361341596418201),(1332,2974017),(1333,8634062630277010899082),(1335,932332543839166602),(1336,37783396411922745173442592),(1337,72542633514826559015665803),(1338,118208171532426),(1339,102816753819802),(1340,98967926169768),(1341,19647258443769736931311642),(1342,101716906614956),(1343,6899915548466227757198),(1344,8633918497494601515146),(1345,1135043461982617789),(1346,19647258430245742634549270),(1347,73449143452635238231269527),(1348,11142315338119445266446),(1349,8855419042361449373723),(1350,113811198722191),(1351,19647258394225192691040270),(1352,100615985488010),(1353,111225787599529898595065903),(1354,936862532081139847),(1355,8633913992245169733770),(1356,113810124955694),(1357,8265136746105329164440),(1358,851283145454321821),(1359,1035948325248590006),(1360,1117015863561740384),(1361,1445688469694529562),(1362,111611907031174),(1363,132505379938511),(1364,1094492919300546707),(1365,932333094467453063),(1366,129207784136843),(1367,1058466322848465038),(1368,129207784038539),(1369,986406529451647123),(1370,990912328974688403),(1371,3481963),(1372,1418692713071067178),(1373,103915594293390),(1374,96218677321870),(1375,6457108110757728469131),(1376,1288116356994220046),(1377,851282596369686674),(1378,11585037196439035723823),(1379,131945757810735),(1380,131953072807985),(1381,14020088508102268911676),(1382,9298276039463032750258),(1383,72542633514826559149899918),(1384,1040432130646196270),(1385,8302003220902327795859),(1386,8486470663288824971407),(1387,8486470663288824971398),(1388,1950145502217682958),(1389,1013428127551529110),(1390,9150688548034176155800),(1391,1094495120404332698),(1392,13577366650333239574576),(1393,599232499111764944048062873734),(1394,1040449725315760270),(1395,7969961830324536705174),(1396,1013431426891849943),(1397,7084252354570109820987),(1398,118211594215559),(1399,1080987070435565772),(1400,995413729243439254),(1401,1085485721589465289),(1402,15089945594790528114737),(1403,123709622509772),(1404,968389382498336903),(1405,8043730777923791315082),(1406,1116998273120706712),(1407,1058470171138973835),(1408,123709890977992),(1409,136354878455872),(1410,71635164107590728847581198),(1411,532376785629993634439898587275),(1412,1085491219147604166),(1413,986399382491603083),(1414,8486326530506415587462),(1415,1094477526070509718),(1416,1094477526070542490),(1417,8523364149783822516363),(1418,977398780709625990),(1419,29319845722916825407553568),(1420,29319698112943136233275424),(1421,101716906573991),(1422,1094495120471548054),(1423,1139539913039519898),(1424,133605831188693),(1425,1094498968963555482),(1426,69823546729544850796544150),(1427,1058466322915647686),(1428,118211594494102),(1429,118209782145162),(1430,1080957378587271217),(1431,1292586425544015904),(1432,120410617782426),(1433,10551929440923711389721),(1434,1094498968359362743),(1435,1058460275534192779),(1436,1058470171944542347),(1437,127007620407462),(1438,1292566082363932698),(1439,8634067138824709456076),(1440,11806479192865420607517),(1441,986391685037965471),(1442,8265006121920630620221),(1443,13356005721448725102666),(1444,71333560175304735051579531),(1445,134702725243050),(1446,1292586425275514912),(1447,29319698112917294823981070),(1448,10551803340134145040406),(1449,123153624793184),(1450,64987548258139110620332170),(1451,1040449725517127830),(1452,12765709902292852490266),(1453,9335146991469098057834),(1454,1013413832088191132),(1455,8670906577176107303046),(1456,114363102093451),(1457,36574175444396339576037408),(1458,29319845736440270149648410),(1459,1139539913509396685),(1460,1099011914909311159),(1461,102815746965565),(1462,29319698112917294823981078),(1463,13577312604388730871887),(1464,8966176068551893532811),(1465,1085494518957400233),(1466,12987052816778052313120),(1467,65289410679054060817121415),(1468,8670987639222433071242),(1469,100616656593031),(1470,8117553796212875042955),(1471,309517654212968340240143351840),(1472,76171292834334579537576138),(1473,8966176068551625236614),(1474,56221766037669437796352171),(1475,557137701925110516157045162118),(1476,29319845736439718850330655),(1477,1058459725509836934),(1478,4612122915974116933661),(1479,87421510336545),(1480,914318695958003851),(1481,118761685926023),(1482,114363102478471),(1483,968389382498762887),(1484,9335146996416430424203),(1485,116009685147786),(1487,111225344855148633803726895),(1488,1058466322848489614),(1489,8486331036855090659496),(1490,7140022254965532469084536254709792),(1491,10551929453568162258970),(1492,136901614297260),(1493,824256049930616982),(1494,1884275),(1495,599232500034115663481835536518),(1496,833264349233897640),(1497,1040455771153162409),(1498,1121523315976364201),(1499,1121529913046130869),(1500,19647073926776208520060942),(1501,1058448728514699406),(1502,73450914556265487358607560),(1503,932332544376094859),(1504,1040432681274704047),(1505,9334894775043940892811),(1506,936862535235461255),(1507,1058449279075737739),(1508,94904624852840169098043423),(1509,1080992019110232231),(1510,1121529911972389045),(1511,106393737249267691595366432),(1512,614085967264501865862003212471),(1513,1058466873409683661),(1514,1982694),(1515,747675611052908593),(1516,29319698112943135964528654),(1517,986403780672577675),(1518,72844680538322124993282214),(1519,8707921672962785788108),(1520,8670983144970466771151),(1521,869297544366366874),(1522,851278747542053002),(1523,98416425255046),(1524,1040450275608510671),(1525,7969961829223145488518),(1526,827009236169709322316370542671),(1527,96718234826095207838384153),(1528,9335146978823103701131),(1529,133605831123122),(1531,23879015370781403396653070),(1532,70730683825120790760251596),(1533,8634058125577939419334),(1534,842260551895761030),(1535,131956429406289),(1536,8634098644228005576842),(1537,8117288055794293702795),(1538,119861331779735),(1539,9003105606939157643476),(1540,91282754745906970233266218),(1541,544757696257681158551681302668),(1542,1117024664621220025),(1543,1053937981860438159),(1544,1032515441575152628765896966170),(1545,842273747645948042),(1546,1040432681274703918),(1547,1094475876803010707),(1548,571994494771515382989143064714),(1549,6899906535768945041547),(1550,1040449725516931207),(1551,842273747646013591),(1552,309519165923766794971811274812),(1553,1491031),(1554,309519165923766780675810918429),(1556,9298240006267967611082),(1557,76171182131347190535807180),(1558,792357796324581029851909455904),(1559,198467486580808),(1560,824242854582960266),(1561,1058466873409667279),(1562,1013428124329910414),(1563,309517956997911143298609086504),(1564,1878069771875745852),(1565,13577366650333239771216),(1566,1022604971449958754996294475818),(1568,34155991687204313848217632),(1569,12765709898993713274909),(1570,118211594018951),(1571,29319845722916825340444701),(1572,8855365002462174257199),(1575,827042477460455760500823244872),(1577,343044507239979073989135101605219794280480),(1578,972895731106177177),(1582,14020088509751939129436),(1584,8929206035155875692742),(1585,1085494518957662409),(1586,833266548458487961),(1587,1121523315976626377),(1588,8966203116541158547657),(1589,76171477315286115515269330),(1590,1094504467595583690),(1591,972895730301067417),(1592,1139544311555596466),(1593,116008611299462),(1594,1085496717980950733),(1602,8966104026352293486731),(1603,1058466873409265803),(1604,1058466873409495179),(1605,134702188298408),(1607,8966104026349407748235),(1608,62266099893248066636038278),(1609,127008761258150),(1610,626468388938756412872705859722),(1611,986391685037965469),(1613,1040450275608019079),(1614,29319845686869884500394006),(1616,1058449279075721355),(1617,118207768879242),(1618,7637780809464249835658),(1621,13577366650333038387277),(1624,1094477526137757862),(1625,534854176828936409132123234440),(1626,139100906021032),(1627,968361341193699466),(1628,116008611340426),(1629,121510733349021),(1630,1040450275608092807),(1631,972895730300870791),(1632,181974812164168),(1633,6774587278111916776881606179225670),(1635,36271648864107700828045352),(1636,37782916796570231252451357),(1637,8560329705972183711912),(1638,8929061901822569136274),(1639,8929264565456209174663),(1640,1121523315238314134),(1641,1085496717980852429),(1642,136903762043084),(1643,1121523315976560841),(1644,1040450275608289415),(1645,12987070831177098764368),(1646,11806479192865622130720),(1647,990912328638898323),(1648,11806479192865622065184),(1651,842273746773524627),(1652,85221950218374),(1653,75264229494205337832972438),(1654,842273747645841542),(1655,309514329630174497402702397472),(1656,842273747646120104),(1657,337600322000798704219003710184697560744082),(1658,132503030833198),(1659,1094498968963309715),(1661,130306826453197),(1662,986403230916870298),(1663,1094478076094898330),(1665,1121529911972421813),(1666,73450729886136926427529384),(1667,1044962122311327951),(1668,1058466323519676623),(1669,1058462474557808840),(1670,16644980966),(1671,7674777891399758135430),(1672,1121530463204868153),(1673,8966135536155247419546),(1674,986399382491603098),(1675,1099011912359174291),(1676,114363102224523),(1677,1058470171206344843),(1678,1040445877025063113),(1679,1288112508703596558),(1681,1842034374364004401),(1682,10551929453568162258958),(1683,10552217703737335218207),(1684,120409073868934),(1685,819750800968704143),(1686,121510599155912),(1687,83571004416057),(1688,1094493471136735379),(1689,1121529913046376658),(1690,1121529913046393045),(1691,1094495119531794579),(1692,1058460275534569670),(1693,1094493471136538771),(1694,932353985255563403),(1695,8634058129426230091926),(1696,1094477525197996179),(1698,34155991763778153507848224),(1699,34156139369260888915304480),(1700,1040455772629557383),(1701,1094495670428213395),(1702,1044962121035997319),(1703,1089990971155439762),(1704,8523368657784717525126),(1705,1040449725315375251),(1706,9150666051479267909830),(1707,8966158069548157419667),(1708,130306356682952),(1709,34155991763780352463994912),(1710,66498447071048940483936394),(1712,824246703410593939),(1714,972895731106570441),(1715,76472638732920062094139546),(1716,824246703410585742),(1717,1117024664621359281),(1719,74962367014719950362837190),(1720,68613440138143526198296711),(1723,1085496714557874315),(1725,1116992773347090489),(1726,1094503917571096746),(1727,532377691032703401500782886926),(1728,1058448728716075162),(1729,309514329630138468605683433504),(1730,14020088505352482938909),(1731,968387732626915470),(1732,968387729405624455),(1734,936862535503962251),(1735,4464548965583463874585),(1737,103916399558813),(1738,1842004685268148230),(1739,11806479223652350337056),(1740,114859759342597481028821024),(1741,1747432393037717551),(1742,37781330205425513064038426),(1743,1824007878944710662),(1745,123709890822301),(1747,11806208973589042167833),(1748,1819489987075645487),(1749,851283146058317978),(1750,102816485294234),(1751,1139531114798727325),(1752,133605831155925),(1753,1058449279075868826),(1754,1094503917571219669),(1756,932356186829086859),(1757,981904030141407378),(1758,8486322025257252274310),(1759,1040430481714544807),(1760,896312544523829383),(1761,120960977551507),(1762,1044962122311000233),(1763,1013397337870123150),(1764,1013412731167154318),(1765,1589821252104241226),(1766,29319845736440270149992480),(1767,71032730812578762820239498),(1768,71032730812578761746538634),(1770,1094478076094660755),(1771,1121529913046163637),(1773,1040428282691272873),(1774,103366643761299),(1775,10551947455322220896270),(1776,1040448076048335047),(1777,10403111055),(1779,1139531116342476954),(1780,8080651300866537078923),(1781,66499000725604620498452614),(1782,972895730300936330),(1783,8523382168583801094294),(1784,19647258443765338347929626),(1786,9298023808193931911324),(1787,123155906789409),(1788,8966135548799832473746),(1789,38884584370724171464149310769110007942),(1790,130304208887976),(1791,8633913992245169840270),(1792,1094498968963571890),(1793,1094498968963571893),(1794,73450582456316567458594962),(1795,74961665934849711506137249),(1796,1040432681274695830),(1797,8523413684433464967302),(1799,8929206034605582499975),(1800,1135039063399309484),(1801,17833574498879822037737478),(1802,968376734960574611),(1803,1040450824424702118),(1804,1040455773166624934),(1805,986402131404865678),(1806,1040449725651321031),(1807,69823804979453883109982342),(1808,164380478373928),(1809,8855446083207043825806),(1810,1044962121573064870),(1812,8744666513181148037259),(1813,76171182131347188388020378),(1814,599232499111764944048062873743),(1815,127008760782983),(1816,1040450275608436886),(1818,118210788769881),(1819,1135009371148263485),(1820,1139531115805270173),(1821,1040455769877831815),(1822,8929210537655454359691),(1823,963870386017198219),(1824,824246153319137418),(1826,1099011909875818634),(1827,1058472370967634059),(1830,9335174031210079281335),(1831,129207784546474),(1832,86866720579599),(1833,113260301246479),(1835,126456723587136),(1836,126457663111246),(1837,131956831862896),(1838,126458871070816),(1840,15436791990),(1842,1914091971288039472),(1843,7600896314770914394139),(1844,12987070831177165439005),(1846,1085496717980573866),(1847,119861130215514),(1848,123158187483167),(1849,131956832125040),(1850,126456052301854),(1851,138553901629564),(1852,1884215),(1853,12322934001327489499150),(1854,126457662333006),(1856,1121530461661241528),(1857,7600923336362504347663),(1858,17531121683048928624328710),(1859,986391134678106271),(1863,6936818041062713081990),(1865,846779546095444138),(1866,130304678682797),(1867,57128054056024804384047118),(1868,133055739748507),(1869,824256600088977543),(1870,9298276039463032791218),(1872,8523413693231168536710),(1873,109412682375302),(1874,127007083249801),(1875,1094503917571063974),(1876,1094503917638443174),(1877,102816753819818),(1878,101716571013289),(1879,842274846889312426),(1880,995415378779332754),(1882,6862977020473640075402),(1883,1139539913509134509),(1885,6899893027718841974926),(1887,842258351797813276),(1888,1013397337601654926),(1889,8671005660219421614219),(1890,833266547921584281),(1891,102815948431406),(1894,131954280636463),(1895,9150566928848098377817),(1896,75264598406562216347639958),(1897,36271648864101102483046444),(1898,12322906976431257542726),(1899,12322906976431257542670),(1900,968361891486474387),(1901,73450730012249808406995078),(1902,12987070831177367224352),(1903,968370137823658119),(1904,968374537145409671),(1905,103366643605651),(1906,75264155684704447117074579),(1907,8634067138824709456011),(1908,986391685037899935),(1909,842274846687953050),(1910,127008760971369),(1911,9298276039463033053394),(1912,101716906614955),(1913,1058470170803527855),(1915,73146875099735434166681735),(1918,96768768532615),(1920,132503232192687),(1921,1058466873409249419),(1922,129758144512139),(1923,12987016787981905813536),(1924,18943669410329915909079727572120764447),(1925,1053944579802652841),(1927,990912328639144093),(1928,131957033476281),(1929,1094503917571219657),(1930,1121523315976298665),(1931,614090803558139179633424580776),(1932,5030631863957386563715866889134251),(1933,65894353330339971014918343),(1934,1094495120403849351),(1935,1121524412602171542),(1936,981901830581215370),(1937,8892398125847945208020),(1938,1058466322915647630),(1939,8966176086144348250259),(1940,1117015867252736089),(1941,5829855740962542395422),(1942,134704335896755),(1943,7896134288640320413774),(1945,1094502817254269082),(1946,8634085116382599127127),(1947,96768768655499),(1948,103916131229846),(1949,824257699600760999),(1950,114910240514182),(1951,623996742166819330510323900585),(1952,128104850071694),(1953,777488611213829415970521333810),(1954,4746653365566915461945481910894726),(1955,6936818041062713122950),(1956,36271648864107700828045351),(1957,8855364996965891448886),(1958,129758144315435),(1959,7600878300365559554063),(1960,12987016787981637378080),(1961,123158188507169),(1962,126456320155706),(1963,752189109372567687),(1964,1049437680767713326),(1965,1058466322848104590),(1967,5111761502069282085085689812615227),(1968,69519950035413761118060678),(1969,1099011915513651410),(1970,101167351849095),(1971,990912328102273181),(1972,824246703410618515),(1973,1094475325906346131),(1974,13356005721448725102634),(1975,96768432914478),(1978,9150666051479267508390),(1979,968376736571383955),(1980,8264843959342521901081),(1981,720663362090942603),(1982,119857237205085),(1983,824246703410593945),(1984,8707921672960638042284),(1985,6789226074074862731402),(1986,9298240006267967209642),(1987,8671005660219421343883),(1988,8634098664021563957402),(1989,12765628834200420999194),(1990,13355924648408021327914),(1991,8043492070650799120522),(1992,7600851288121161269399),(1993,792729752825905286),(1996,56524071293056340049674378),(1997,138553499271261),(1998,968375087236792473),(1999,76171477315281164759933111),(2000,279803768576604378913216659487),(2001,73450730016758360065032392),(2002,1013431426757615773),(2003,8929061902373466005673),(2005,74962330121229603585056975),(2006,1099011914909573335),(2007,1094495120471548039),(2008,1058466323049701515),(2009,6899906535768945041562),(2010,6899906541816393212058),(2012,1094478076094898346),(2014,1094477526137757831),(2015,6899911046515666509959),(2018,1044962121572728967),(2019,8634121186418619629703),(2020,842270998598623371),(2021,1094495670428688586),(2022,9298240006267967250602),(2024,1040432681274720431),(2025,968375087236694151),(2026,8080516174183870578843),(2027,8523364137141049614495),(2028,13614206068893428342816),(2029,1094495120404078731),(2030,8633760842366491402264),(2031,846779546028318867),(2032,828762948898177171),(2033,126458467868762),(2035,86446239585456102966550542),(2036,126456320385082),(2037,128646820257835),(2039,1982567),(2041,128658296430698),(2043,264946977058585753522872246294),(2044,1032515441575152628214060523546),(2045,126456052252696),(2046,126458468417626),(2047,15436529779),(2049,136354475171936),(2053,7896044219949998620695),(2054,123155906756641),(2055,225322920576877649162462814222),(2056,117661569540174),(2057,2031731),(2058,11584825526706189361181),(2059,1094495120403939478),(2060,279803768724178316658479456278),(2062,1139539913039011979),(2063,1139544311555645621),(2064,11585118260681968443421),(2065,9298253512116429856951),(2066,8966176069101918019757),(2067,1135043461982658745),(2068,73450914497709894297575559),(2070,11806425149670160719904),(2072,1099011912090706067),(2073,1621361843598065703),(2074,8265069139324829949967),(2075,23878056036510077672480790),(2077,71032730817082911062605962),(2078,945838393240854617),(2080,1099011913835569335),(2083,1824026575072108616),(2084,11806461196059701379097),(2086,1094498968963342483),(2088,1837537373954220104),(2089,828762947891437703),(2090,1040432681274515591),(2091,6863017558368784269427),(2092,111234162421339913628229664),(2093,9150666051479267631279),(2095,1288112508703596570),(2096,8265006124121331974177),(2097,1094495670428459155),(2098,1085484072322023622),(2099,932341891634380939),(2100,9298023790046486437952),(2102,15053002578592818323462),(2103,30830781564451929039388678),(2104,70729798237268071574225031),(2105,6369290704535133481679323430084634),(2106,932345739992227975),(2107,66497856869826268782346380),(2108,1058466322915647623),(2109,8892389113697330872488),(2110,7932924206644854997131),(2111,14020088509750865256508),(2112,9187573052624927580329),(2113,1085496717511073962),(2114,8966135553199758000274),(2115,96768768655375),(2116,128104380047494),(2117,1860004240370647054),(2119,86742825904327642453377050),(2120,1823983689688825871),(2124,76171477315281164491440278),(2127,1062978718233125037),(2128,129206173704365),(2130,1139544311555612853),(2131,131954281685039),(2132,103916131229862),(2133,86441553765684210439553055),(2135,824246153520562329),(2136,76169411027718040785748122),(2137,129205167022126),(2138,96768164479022),(2140,96768433111086),(2142,842268248410013742),(2143,85770296107069),(2144,1982551),(2147,12987588805058301231136),(2148,131947905556559),(2149,131955220553809),(2152,102816485367922),(2154,842267148361449518),(2155,83567246254135),(2156,100065759207481),(2157,10551893420373096783894),(2158,86441406191725022686732313),(2159,9335110971468507898056),(2160,1040455772226789511),(2161,225324734113190033643867955206),(2162,1491065),(2163,2031798),(2164,1062978719373934731),(2165,279807093454708262015361998880),(2166,37783396411922745173434400),(2167,104576695564622343550132250),(2168,138553095626845),(2169,12987642854850899345440),(2173,9298239962829606625341),(2174,8855419025868774957083),(2176,279803768724178326555694850080),(2177,1884342),(2178,2031671),(2179,8486466158036507517062),(2180,1585388571379499040),(2182,9150639005135377129515),(2183,1753270),(2184,138542827675707),(2185,9298212957725321977899),(2186,1884247),(2187,85766269542459),(2193,8966158054153451397289),(2194,1657452763560935472),(2195,62263258774864454521978894),(2196,981871590655615111),(2197,37782510950181813489213480),(2198,102260688543771),(2199,113261912186958),(2200,55617266144289887205113992),(2201,7969817691493806317718),(2202,37782510941182860168790047),(2203,133605830647955),(2204,23878388113937700028153887),(2208,37783396411922195417628704),(2209,1094492919233421465),(2210,136354073067610),(2212,1753143),(2213,1445706064028385354),(2214,105563586043937),(2217,8855491110951476633678),(2220,9298212975316300472413),(2221,41875144472763757057525538908229812372),(2222,1040430481513177223),(2225,1013397337870090382),(2226,10551803340134145040398),(2227,1491059),(2228,11585361481450796834863),(2231,8670956116774760267930),(2232,614090803558139169737283010694),(2234,86871888371745),(2235,8855491099955487432747),(2236,623994323982922476310088769550),(2237,138555109589116),(2238,911200039874571547719789625392),(2240,6973693518111768363158),(2241,10551974491763392094230),(2242,136351925583930),(2245,1884374),(2246,1657456620173131824),(2247,131953610063959),(2249,123157516910679),(2250,136354073329754),(2254,76171477315281164759916679),(2255,136355549462640),(2256,1982678),(2258,539797474468438131381311332490),(2259,711654513232846881),(2260,70729798237272470224715911),(2261,133056343687246),(2262,136353804828750),(2263,1753209),(2265,330794342172799683370721218246018749218966),(2266,9150422813660022513722),(2267,986402128519151755),(2268,1094503917571096749),(2269,9298275989428407902297),(2270,842270998598467723),(2271,9298086840441269624910),(2272,9298239962829606887517),(2273,9298122867041077305433),(2274,136355683876942),(2277,138553901891708),(2278,9298240005716868702286),(2279,940910601039015841510602686524),(2280,465519862336850895076083253388),(2281,8523418197380820164758),(2282,1581176),(2283,936862535571259531),(2284,96218408640561),(2285,4462655056206179551408873255616652),(2286,8966131047950527881366),(2287,8965959893569615552647),(2288,623995230898868868974619549850),(2289,1094498968694874259),(2290,69521167673662056447795350),(2291,8670987646369057202315),(2292,65289853522512868277403784),(2293,9298140900131283918875),(2294,8080642294216769265798),(2295,7932924208843878195342),(2296,990912328505090187),(2297,13577312604388730609711),(2299,8302021239699354034383),(2300,136354878406714),(2301,986391685037818015),(2302,8966171583096624423118),(2303,85772108046369),(2305,932333094467477639),(2307,73450766923757856256327884),(2308,13356005721448724906026),(2310,69520134529876093897367686),(2311,70730204160229230425260170),(2312,1414215499172503602),(2313,932332544376094855),(2314,534854175943384603354314457224),(2315,1058470171273437386),(2317,69291121041790809157195973726378098714),(2318,126456320933946),(2321,85766269313055),(2323,12765561280206010277919),(2324,27808651527885493341773846),(2328,128658296979562),(2335,14056981969858187427872),(2347,8265123235304366096417),(2348,97019654687312215718232095)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2572665 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x73c0268257069d 0x16242cb85bb08aa 0x21c20385dd0e96 0xa7c15482ab02ce) (w 0x16435b8c1305e2 0xeec8d04087888a 0x101c3a585890b4a 0x16460982f10556)) (q (w 0x16845ea4059810e 0x21c15580590b16 0x1aec35c8f5305e2 0x101c2c54059983e) (w 0x113a043ce1915ca 0x2ab471541678862 0xa7e88088a2844b 0x1dca176c22d0bb1))) (q (q (w 0x12fc22143918546 0x4842618c4287ff 0x1f3c222c99b11f6 0x14c8d2444f8e66) (w 0x203467f8fb90556 0x40b417f8ce106a6 0x1a5440e88a70502 0x36a420544c38d6e)) (q (w 0xd4c85482b50426 0x33fc8588b112122 0x62c08c81270556 0x1ccc47d8b33008e) (w 0x202441080c90986 0x66c40587ed101e 0x141c32f90c10cda 0x129432440478d2a)))) (q (q (q (w 0xca46cc869d0492 0x1ba43de816102be 0x19943e78121088a 0xe340fb85310cbe) (w 0x217a090cb4106ce 0x84c1f48b6903de 0x57e50c8c6d0b0a 0x21fc2f186b71101)) (q (w 0x1a6c2f0863d02be 0x57e44285310d3a 0x18f443f8c5d1101 0x44dc31b85850d6e) (w 0x33fc0ac81570156 0xd4c1b0885f0556 0x21f422287bd02be 0x48444288491052))) (q (q (w 0x19b40ae8531089e 0x141c32f86692182 0x4b400081888243 0x57619191228003) (w 0x1bdc49c8187106d 0x1154449415f8e7a 0x17447b68f8d07d2 0x842c08fb90426)) (q (w 0x2c0f28b0f0052 0x141c15584bb210a 0x43040ac8cff027a 0x20d447f893883df) (w 0x57c3cb81ef119e 0x79417f8b0f0182 0x1f4435b800b1f7a 0x3ee408c813d043e))))) (q (q (q (q (w 0xdd48128cff02b2 0x3f247c7413da182 0x23ec82f41ef939e 0xc9439982f70493) (w 0x7bc3e880470986 0x4f440490b10232 0x1f5c09086950a0e 0x11e86082ab039a)) (q (w 0x409467f8587117d 0xaac25d881306ea 0x38c587413da182 0x26cc7de81e50666) (w 0x4f4023882106ea 0x430409085070cbe 0x19b43e981c9039a 0x4f61e88ed2808f))) (q (q (w 0x1ccc08c88fb1665 0xe3c41c8a77100a 0x2ea453f831704f2 0x784658827505fe) (w 0x1d6c10d41ef8b0e 0x2fcc05380ad12d6 0xaac5b48b35210a 0x204c0ef8998856b)) (q (w 0x7bc2c289311b02 0x4304155865f0976 0x19a42c287e083df 0x1adc4104361a182) (w 0x73c1408371103a 0xd4c0e881db11e2 0x31942a6440b8426 0x102c6588b0f2152)))) (q (q (q (w 0x197c25d8a811622 0x430415587b30fa2 0xe2c47f8838888b 0x2c3c17f8ba90182) (w 0x3014349444f9962 0xb3c5a58f39179a 0x16644cc81cf1042 0xd1422781e503b6)) (q (w 0x161c1a984450232 0x1940f783610f66 0x7be86082ab0cbe 0x23ec3e887330985) (w 0x2024410818b03c2 0xbdc4cc80c11026 0xaac32f84bb1f7a 0x7944cc4361a182))) (q (q (w 0xd845d488cb1042 0xad40f7865f0cd2 0xd8625d90c10d2a 0x266413c8efd0469) (w 0x28f40ac8fb90b0a 0xd4c41c88cb1042 0x113c17f8ba90182 0x4641b08cb1161e)) (q (w 0xad40f7865f0cd2 0xd8625d90c10d2a 0x3041c5897b1071 0x32c458782ff1752) (w 0x113e0ff8eea888b 0x1f44365840b1065 0x113c17b8a870182 0xd4c109844503a2)))))) (q (q (q (q (q (w 0x7bc1b08cff1622 0x11c61182ab056a 0x197c33490c10976 0x1f5c09086950a0e) (w 0x48603286a0808f 0x3ad2023c0470fa9 0x78475080051c5e 0x44d435c88b883df)) (q (w 0x20cc25d894d0cd2 0x28c0ca42b58cd2 0x28d21b0c07f130a 0x3cc5488ec3045e) (w 0x14883440b80fe 0x14c51a9106888b 0x130e0f087d0894b 0x9060e781d50481))) (q (q (w 0x19a444d82b51199 0x11542128452856b 0x7a41be8bc48a63 0x489c314907e83d3) (w 0x28943df833b06fb 0x253c09686f11342 0x166c5e545bd8a52 0x17f602c82fa8ba3)) (q (w 0x73c40883751365 0x21d417f83210942 0x1adc8d64629850e 0x1adc4d381328c93) (w 0x121c78746578c92 0x363c29185291116 0x128440889b306a6 0xa1c43a84eb0626)))) (q (q (q (w 0x18a42ce8e348dbf 0x3e740738acd05fa 0x24bc36f87f72286 0x226444b86490cae) (w 0x1ac435e82ab111a 0x475c83246298d6e 0xeec5f4847f154e 0x122c07684d68c93)) (q (w 0x2d841a846578776 0x129c82046df9a32 0x1b7c3248aa70962 0x192615586570016) (w 0x3914818844f05f9 0x33fc588824d0556 0x1adc32489428dd3 0x410405586e88c93))) (q (q (w 0x1adc324892e8dd3 0x8430c8a5a8c93 0x7941df8b0f0b4a 0x1f2c9018f528ee7) (w 0x6b63eb8199035a 0x20360158029161d 0xdbe2b7836f1f71 0x114c22a84570baa)) (q (w 0x38c07a80211e52 0x204e4068fbd05fe 0x1f6c2ea84df06dd 0x7a46c4845508ae) (w 0xbf40ec81df0046 0x1fa40d687d71026 0x161c7de82ff0556 0x1ac435b919d0ee6))))) (q (q (q (q (w 0x18a43ef8649101a 0x17120d6c2870d7a 0x25642d28b3b0d1a 0x145c3518cfe86df) (w 0x161c59a86352046 0x3ef400282ab0822 0xdd45d486c289bf 0x3ee41a88f8f06f2)) (q (w 0x137c55790850baa 0x114c298845506de 0x9c07a80ef0042 0x3ef400380050556) (w 0x142c5e74629901a 0x1ccc39d899b1316 0x41040cc88a708f2 0x294c3438aab0fae))) (q (q (w 0x6dc1ba86c32252 0xd447558119039e 0x3ef417f85d51f72 0xfa40ef87d103b2) (w 0xaac17e8023155e 0x16ac811450b901a 0x115c2e3850b0c6a 0x7a4298845509be)) (q (w 0x7640ef802303ca 0x3ef4155862905fa 0x16144a6450b901a 0x137c0f2836e8c53) (w 0x11542bc84970c52 0x203415584530a62 0x142c35990230d72 0x8c8ef436f9f7a)))) (q (q (q (w 0x2bf453f87b289bf 0x408c34386530d46 0x46b2285c2ab0c6a 0x142c2c385a50d1a) (w 0xc8c0994579850e 0x29dc12681cf12b2 0x239408c8b1119fe 0x1f4449c873311f6)) (q (w 0x20ac0d085791262 0x3d407787f71112 0x20341558b0f01c6 0x224c26f8fbd05fe) (w 0x20422bcc28710ea 0x3cbc250902506ea 0x22340e78ded1132 0xc6434783250d5e))) (q (q (w 0x203400281330d72 0x76443a8fbd05fe 0x137c1b7857903ca 0x4ca314c1ad050e) (w 0x18a42c386350d0e 0x137c1b7857903ca 0x6b415582871f7a 0x1c5c1268ee28267)) (q (w 0x15e6771800a86df 0x1cf43ba839d0e3d 0x11e426387670eca 0x138c36186a32082) (w 0x37245ae462986a6 0x2b943ed854d0c52 0x42a4060850b0b0e 0x18a66588ba902b2))))))) (q (q (q (q (q (q (w 0x142c2c38ae5128a 0x1532324ccb11752 0x161c5728649171e 0x11541d58c650a16) (w 0x934118804f00ae 0xaac36f8457068a 0x142e0ac90a91962 0x672324d223106d)) (q (w 0x39c3ed87cf0cbe 0x66e175819b0d72 0x1acc43d852b1939 0x61c3788ff9110e) (w 0x6764148879101e 0x20ec1bb8c650c51 0x3afc41785dd1ff2 0x23ec30781870bc2))) (q (q (w 0x24e414087330e6a 0x1e9c1d580552152 0x5040a9819d02be 0x30408c815906a6) (w 0x13413b87d10296 0x32c417f82ab06a2 0xe2c47f883682bf 0x11540cd819d02be)) (q (w 0x52c0a98055009a 0x142c1a881190282 0x5641a98cb105fe 0x30415586df08ae) (w 0x14c596838c82bf 0x15b20cdc733009a 0x20ec35988310a56 0x1cd439d8ff91316)))) (q (q (q (w 0xdde33e87d0833b 0x6741c6902d04f2 0x61c41b8ebf105e 0xaac019819b11f6) (w 0x46422b815906a6 0x1f5c0a9814b0282 0x66e06082ab0dbe 0x1b1c2c384cf1669)) (q (w 0x344c0e7419d88aa 0x11540ce81db0b3a 0x2dc4126804f00ae 0x5640af819b1622) (w 0x2c44126844e82bf 0x18d435190228337 0x3f244e2419d8556 0x11540ce859d039e))) (q (q (w 0xb3c0cd8055009a 0x57c17e82f703fe 0x483a0afc2ab02b2 0x2aec1cc8a270b3a) (w 0x7fc16981cf0c56 0xe9c17e819b02a2 0x1ba434386a312d6 0x113e15582f70016)) (q (w 0x20ea285c9cf0101 0x62441788091ff2 0x14ae399873511f6 0x221c0c48ff90de1) (w 0xe2c414880f10f2 0x172c2bf452b8a56 0x113c032852b0332 0x274361896b0962))))) (q (q (q (q (w 0xdd408c8151028e 0xd4c0cd86a30d56 0x73c343833305fe 0x57c00586e905a6) (w 0xaac17e82f703fe 0x16742858a62813b 0x250481281510732 0x73c04e8cff1fbe)) (q (w 0x57c00586e905a6 0xaac17e82f703fe 0x33fc89b800a813b 0xaac17b809d033a) (w 0x2e6c658409d82be 0x1b1a0cdcb35033a 0x8d40cec5d50102 0x2cac6588a8703b6))) (q (q (w 0xdbc0e7871701d2 0x66c00586e905ae 0x113e0af809d0af2 0x67611a85850339) (w 0xe2c11ac65f1109 0x66456088fb0e66 0x67453f80651aba 0x1a1c3558659074e)) (q (w 0x42c422782ff05de 0x26c1b782d70d46 0x1ba438b80a301d2 0x66c595800b0fb6) (w 0x274060857906a6 0xa1c09987d902be 0x2e3204dc1ad0556 0x1f2c3f587cd09c2)))) (q (q (q (w 0x2763ed87df0fae 0x4ce19284ff16ed 0x11520afc3451fa9 0x66e03e83bd07ee) (w 0xbd20cec1511929 0x240ce41ad8bfa 0xe9423e8de6833b 0x1e4077819686df)) (q (w 0xc8c0d6444f829e 0x77c3e844b183b2 0x121c8e985868a17 0xa048bb452b9c02) (w 0x17561bc8c968b97 0x3912019c0330fad 0x192c31945fd8012 0x192e1138e6c8c53))) (q (q (w 0x15e2329c00711e5 0x28c4773457982b2 0x1aae00289f08cfb 0x32521dbc3a3076d) (w 0x6845dc46df8012 0x1c5e74a82ec8dd3 0x6c2094c1830251 0x13425241b1868e)) (q (w 0x1c7e0028a2e894b 0x1cda3b9c07f1bf5 0x46cc5ab47378296 0x63e0c7837a8f67) (w 0x16b2252c0050949 0x1cc39b45ad81da 0x4ce07181328e6f 0x33ca3d9c3bb0f65)))))) (q (q (q (q (q (w 0x14a433a43e387c6 0x204e27b8fae8ceb 0x3d4240cc4fd1f5d 0x4ec532482b89b2) (w 0x232e0a991bc917f 0x421a05ec1630179 0x6f408a416384f2 0x73c7a08dc491cb)) (q (w 0x323c60c901691e7 0x14044d848ff890e 0x247e33e800a9207 0xeec002836b1bd9) (w 0x250670f8e191c5e 0x25664768d5908a1 0x20e2064c0c90ff5 0x7543e849638cb6))) (q (q (w 0xf661ec85d092f7 0x174633482b510d1 0x2716026805119f9 0x1ff24f8c35f0c6d) (w 0x254250ad1a71ef2 0x2f7a1d6c35b075a 0x31c4274a318c0e 0x14a48bd4a558ff6)) (q (w 0x5ee8ad817a94cb 0x235445b8f0910e5 0x21c2536c8991076 0x376a53fc7f30626) (w 0x1f72104cdc50412 0x1f543eb87eb1b06 0x3e2a555d0cb150f 0x12c40e74ac1825a)))) (q (q (q (w 0x3f9c13f8188965b 0x122c157863a84ff 0x7f60fe8baa9697 0x20a555caab0fbd) (w 0x2b02041c0070012 0xc4c3fe4b5d944a 0x6640be82ea96ef 0x394c766841a971f)) (q (w 0x2eae1718cdc973b 0x155a5dcc35b1099 0x1bc062818921c6 0x1e041b186f70252) (w 0x46d42948edd14e2 0x19c443288610fe6 0x275c1028cb0818b 0x40d441841d583aa))) (q (q (w 0x2f16294889893af 0x2f3e41b806f1125 0x43b25dccbb910f5 0x1f543f487eb21e2) (w 0x2f165e2888a97ab 0x184430684612399 0x147c248852097eb 0x2dfe1ad8b7e8923)) (q (w 0x30162eb8dfd0bbd 0x3462585c4051615 0xa043e84c1388de 0x15ac03885689833) (w 0x15a68a687de80e3 0x307e440846110e9 0x21b2613c4091909 0xff466a4c3f88c2))))) (q (q (q (q (w 0x2e4c2048dea9897 0x452626cfcb090e 0x38c192802f017a 0x1174828402f8266) (w 0x1b3205ec56b0ade 0x7dc34e8d99048a 0x20e2099c38d0716 0x3cc628c7ef0626)) (q (w 0x315e17f82f71f3a 0x2bca121c3cf0485 0x2bce1d88aa723ae 0x122c32b85870c75) (w 0xa8c7804c59855a 0x43a62dcbc11fa2 0x21d262fc11505a2 0x459a632c81106b2))) (q (q (w 0xc1443c4c77850e 0x9243994c798ff6 0x31ee40683c28493 0x76c658820d0b49) (w 0x31fe140860e98fb 0x26c422980511aa1 0xa1c4074c81920a 0xc2618483131016)) (q (w 0x4152641c1a10f95 0x90c2b54c85864a 0xe341c58c8d8ada 0x23ec37587330eea) (w 0xa647c3590de2 0x1c76d4c9595be 0xc2618487ec992f 0x475264cd0410fcd)))) (q (q (q (w 0x329e3e98c9f8cc2 0x1abc3f54ca9850e 0xa1c3eb835b195b 0x1f2c0d08046995f) (w 0x269c64287cf0fb6 0x5144d981390fba 0x1abc3f583670f9a 0x1f5c65787d519fe)) (q (w 0x40ca657c353050e 0x28c4e74cc58cee 0x161489b4ce3855a 0x2ece5d98f7499cb) (w 0x29061ac8aa31481 0x13c623f84f109a5 0xed47898ded1925 0x36c45f54aa38b0a))) (q (q (w 0x25a25f5c47f17e6 0x1c0c1d44969842e 0x2d845df47039a12 0x33e603e87d099e7) (w 0x177a680c46f1d99 0x42222efc5d7160a 0xc948294b05841e 0x344e2038db89a13)) (q (w 0x3552690cd510776 0xea26a1c59f0d16 0x1f426accdb51e26 0xa1c3eb495f92be) (w 0x66449b83149abb 0x3b345704d5f850e 0x3c7c6064d639102 0x2abc30c80211eca)))))))) (q (q (q (q (q (q (q (w 0x7941df8d4d1676 0x468230cc403172a 0x6b25cac43b0136 0xbfc0d64c0d8d1a) (w 0xbf41068cf09adb 0x68441c4cf185f6 0x3ad40e741a1900a 0x1f40ef8005172a)) (q (w 0x10ac21b85d69ae7 0x10ac0b38062886f 0xe040ad809d23a2 0x7e435781bf155e) (w 0xa1c6b982051f06 0x2e5454b8eb5000e 0x77c13a8279000a 0xa1c14b409d80fa))) (q (q (w 0x77c0e5807d04ea 0x1f40ef8eb50d6e 0x34245ca8005013a 0xad4433409d83be) (w 0x17443ed41678fb6 0x8161fc8b7883f3 0x12dc0b786af0ac5 0x38c27f8113022a)) (q (w 0x8c298801d064a 0x59a0b7cd090056 0x3a04317851d150e 0x2b2451f802f215e) (w 0xb2c1598a5908ee 0x115c14386b71746 0x664089816f03d2 0x7940ec84ff022a)))) (q (q (q (w 0x14c40038d5d172a 0x7404e802b0046 0x1abc19280e31a12 0x21a401d88cc803b) (w 0x1d4c334802f9172 0x2cca089c7db1ce6 0x21b441b8da71c26 0x16cc6a641679006)) (q (w 0x9ec35b816682df 0x3449c838f04fa 0x1f445ca87db1aba 0x3d5215ac01d013a) (w 0x9ec140816702de 0x115c52d4167801a 0x5bc2d4886d1a8a 0x59c33488691a9a))) (q (q (w 0x209c187818b00ca 0x1fcc43388632016 0x1f445ca87db1aba 0x59e15a801d013a) (w 0xad60f280ef1e3d 0x2b148bb83e91571 0xa643e8845506b6 0xbd4838802111b6)) (q (w 0x1478f868d0d5e 0x21b46a485811a9a 0xefc0f28ea7119e 0xec3f542cb82de) (w 0xd5488985be8857 0x1bdc0b3902d19c2 0x18443d3873d1396 0x115c16582811882))))) (q (q (q (q (w 0x1f4452d8d5d0472 0x3d46af82a3039e 0x415417a90710042 0x3c7c34686af0d72) (w 0x10ec04d8ea7056a 0x7942c682dd000a 0x35342d485bb077e 0x162a11cd1a102cf)) (q (w 0x59e6a481670c32 0x2cac64d87b31c1d 0x59c11c81e5000a 0x23f4483416782de) (w 0x1c77b416f99ba 0xad627a84968473 0xad43ed81672229 0xb2e0108a94856b))) (q (q (w 0x26a25bc1670fc1 0x1abc54345b38876 0x97435b8ac9050e 0x1f6c07a8af9090e) (w 0x12dc7f786690b66 0x174634784968b67 0x174417d81d903d1 0x1f6c07a85b308ae)) (q (w 0x12dc12e81670cd2 0x125c1de8a4e82cf 0x1adc15a807d013a 0xad40b387de813b) (w 0x2766ae809d0fa2 0x357c00e84fd092d 0x44c200ec2b5013a 0x964356409d862e)))) (q (q (q (w 0x46a20b3c37f0302 0xa046a241e9800a 0xad683a87d084b3 0x421405580a70ed9) (w 0x17721bfc2ab166a 0x23ba25bc4071a32 0x48322d9c0a70146 0x9c22e8c00500ee)) (q (w 0xa260ef821f0512 0x34c230cc2870065 0x1f4247ecaa90d1e 0xa047b74a3f9dfa) (w 0x1541a74a4f84f2 0x1a9e50c8d7d0d4e 0x296e1a981591c6d 0x2a1e1a9834f1c6d))) (q (q (w 0x38bc13a861b0b41 0x3bbc5c94a9583c6 0x2ae60138e3a9553 0x2b160f28bb305f5) (w 0x2be62d0820d1ee9 0xf961f2820f0b89 0x24ae245892b09ad 0x65c17e834704ed)) (q (w 0x3d42599c07903be 0x17625cac939131a 0x1c5c7c249819302 0x382c2678df88e2f) (w 0x1cdc1158daa9767 0x355c00547379e8e 0x342603d807514ea 0x4412698c6851ec5)))))) (q (q (q (q (q (w 0x1adc3f44d458d6e 0x386430e826a9a9b 0x423a135c3bb1a0e 0x9c6c44d5786b6) (w 0x34ae70c8e1f1a56 0x3e8a6afc5310751 0x241a6b9c3a509de 0x14a445c4d75818e)) (q (w 0x85c7c683009af3 0x1dd43e487dd0fc6 0x362e502800a8603 0xc1419d81230fd9) (w 0x1b6c1c582df18f2 0x15ac51c87810e7a 0x1abc6a28a531ebe 0x441427e84f509b2))) (q (q (w 0x161464f866d0fb6 0x1fb673c86670fce 0x2cc251ccd0906d5 0x26f624388ff137a) (w 0x2b0e1588ac320ed 0x2b0c26586850c6d 0x3c4005805d026e 0x26f43f6800301d6)) (q (w 0x44142778a3919aa 0x1f6c33387e71cf2 0x31e616e83350cda 0x35145ff83010add) (w 0x28143e886af0603 0x160427a84d9026e 0x33544de87ed0b0a 0x39e488284ef1472)))) (q (q (q (w 0x199c3f3866d0fb6 0x1abc88247ed98f2 0x364634587609a13 0x34246c883010fa1) (w 0x160427a84d90016 0x16142778a390fda 0x39e48828cd5137a 0x19b43ed86670fce)) (q (w 0x13d426c83009b23 0x33544de85850b02 0x39e488284ef1472 0x199c3f3866d0fb6) (w 0x449a180d1050d5e 0x1f4454b806517fe 0x135c1d5859d0602 0x31e43f68d910916))) (q (q (w 0x199c3f385851472 0x136473c8d45066a 0x1f6c88284ef09ea 0x33743f543018cda) (w 0x21e263cd0d70fdb 0x21fc43a88ff1daa 0x1dd439e8a1f18f2 0xeac5ff856f0f02)) (q (w 0x135c698862916ae 0x199c3f3848b01d6 0x13d426c8e791a8a 0x19b43ed910509fa) (w 0x19d26c8c301193e 0x178c1f58b5912e6 0x221c43f887510f2 0x266c3e48c791102))))) (q (q (q (q (w 0x15bc3c087750e7a 0x25ce73c8d4517fe 0x350a1b5c07f06d5 0x25ca264cd310992) (w 0x38141b584c90d5e 0xcd433387e71b22 0x13d426c8e791a8a 0x1f6c88284ef09fa)) (q (w 0xc0464f82dd0cda 0x5240758dee86d7 0x21fa4b9c4871c0a 0x132463c88871ac6) (w 0x1e043bd873d14a2 0x25043578bff0ade 0x327c180836b0fa2 0x39e46a286670fce))) (q (q (w 0x13bc27e84f509b2 0xb7433687db220a 0x1f6c88284f50fbe 0x185400543018cda) (w 0x357a1b5c6af0b0a 0x19d43ee44c98776 0x337233ac35b1cf2 0x1cf436d82130662)) (q (w 0x1f1c1418285149e 0x19d45e291cf16fe 0x32f469d836b0bc6 0x351473c91050602) (w 0x199c3f3866d0fb6 0x1dd4863433186b6 0x14a41f585091336 0x351419888b11126)))) (q (q (q (w 0xfac6e58f068663 0x220443a88790a52 0x441435d8d450662 0x133c341859e8663) (w 0x4dc56181970c6a 0xea438387cd00ba 0xcc444c88db116e 0x1ae46fc84790fbe)) (q (w 0x13240018d451a76 0x44146338d3500e6 0xcd473c89730602 0x1f9c16e866d0fb6) (w 0x32f41b587e30cce 0xc0469d91051cf2 0x19b43ed86670fce 0xc0465e8d3b0016))) (q (q (w 0x1f6c33387e71cf2 0x11fc26443318cda 0x27c4349467597d2 0x1a0c32689228d07) (w 0x15c02480030c06 0x165c13b8fdb0442 0x13445f483b50b3a 0x2afa383c6af09a6)) (q (w 0x248e039859d099e 0x4c43df8571116d 0xd643d887330e6a 0x5fc52987cd1ebe) (w 0x15c0248b07192a 0xbfc243826900a6 0xcbc16882cf0b4a 0x3c2c49184d501c2))))))) (q (q (q (q (q (q (w 0x1c1c31586930d76 0xdac00580730d72 0xcd46a28cbd1a76 0x39e488286af0662) (w 0x1f9c16e866d0fb6 0x73456783010cce 0x1aec3498f0b065e 0x248c26a80e10c56)) (q (w 0xdac03986b90e0e 0x32f400583351a8a 0x441435783311a76 0x199c3f383011cf2) (w 0x4c616e866d0fb6 0x3cdc13b8221052d 0x248c09887950b32 0x1cc35c86bb0e0e))) (q (q (w 0xdac35783310016 0x32f48828d45066a 0x1f9c1808d3b1cf2 0x4c633687db0cce) (w 0xb4624389bd02a9 0x3e0c17e81fd1761 0xdae0d98f688663 0xcc22b8c2a32109)) (q (w 0xde47dc426984d2 0x1c1e11687168663 0x40ea38bc14517c5 0x4ec53347b19672) (w 0x25ce2a48f669247 0x11024dec73d0db9 0x14741f485230b26 0x442428c45938a42)))) (q (q (q (w 0x1f0447d83e90eea 0x27c62c981190312 0x9d255fc13713d5 0x84498428f851e) (w 0x268c8b24ac3804e 0xb6a583d021159f 0xbda16dc0b5064e 0xb1c4e74327864a)) (q (w 0x2f8e06f8e089763 0x31e622a805714c5 0x339a061c0c3070d 0x15cc0054d5f83c2) (w 0x36462d9800a9ac7 0x3686670876916b1 0x34e2236c3b308d9 0x9447574da588ce))) (q (q (w 0x7841388fd10696 0x2c06c8afc9b57 0x2b7211bc287046e 0xd3a56ec6370d0e) (w 0xfa4109851f095e 0x12be2f18b470b9a 0x2bca2e6ca970fa1 0xeec6404af3874a)) (q (w 0x36d614c8fd0968f 0x1f426dbc14b0e6d 0x3a9c3f34ac39586 0x149429389e09b8b) (w 0x150c66a92069b93 0x38043f34dd38a8e 0x376e6ac8c4c9bb3 0x110a1aec35d0fcd))))) (q (q (q (q (w 0x1abc4aa4de58eba 0x37ce56a81969bd7 0x3aea31dc63b0fcd 0x37ee1168dad1776) (w 0x1f9a6a0cd410fcd 0x1a8c5414c97992e 0x18d45f98dd50d47 0x17ba6fec2af226e)) (q (w 0x36043e844238846 0x36062f3883a8bdf 0xcea641cc830f9d 0x2df2700c12d06b6) (w 0x14625bec4051976 0x383620291f123ee 0xa541d88d8d0e3d 0x10147068b01135e))) (q (q (w 0x363657f87b0852b 0x20e250cca190fcd 0x121c3f34e0d9e56 0xace31082b2890f) (w 0x1f9a151c2a30fcd 0x193c3f342a7854e 0x18d631a87e68c9f 0x1f9a319c6330fcd)) (q (w 0x16143f346378c6e 0x25864b087e68b0b 0x1f9a2c5c6210b15 0x18c43f3462d8c5a) (w 0x18ae31587e68c63 0x1f9a249c6210925 0x11fc3f345ab8b56 0x120e24187e688ff)))) (q (q (q (w 0x1252242c4850fcd 0x12343f344958c42 0x122e24587e6891b 0x1f9a317c62f0fcd) (w 0x19343f342ab8556 0xabe15787e68c9b 0x1f9a156c2ad0fcd 0x1884441496792ce)) (q (w 0x28363108a0c9107 0x162256fcadf0fcd 0x2cd43f345898c42 0x2c8e59187e6966b) (w 0x1f9a5c1cb830fcd 0x2c3c3f34b7196e2 0x2f365e687e6961f 0x1f9a5adcb5b0fcd))) (q (q (w 0x18846304c6b98d6 0x194632887e698c3 0x1f9a634cc690fcd 0x305c3f3491d923a) (w 0x2c8659087e6982f 0x1f9a5f9cbf30fcd 0x31b43f34d359a6a 0x26d64da87e698db)) (q (w 0x1f9a667c621199d 0x34143f34c07980e 0x34de69b87e69a0b 0x1f9a6b7cd6f0fcd) (w 0x18840444db19b62 0x352e6a587e68113 0x2b8a702ce050fcd 0x380c3f34ae38c42)))))) (q (q (q (q (q (w 0x33363108ccc9c07 0x1f9a707ce4d0fcd 0x375c3f34b819702 0x384e3108e2c9baf) (w 0x3a62713ced10fcd 0x37543f34e2d8c42 0x345e68b87e69bab 0x1f9a719ce9d0fcd)) (q (w 0x3e7c3f34a17942e 0x2b3656687e69c6b 0x1f9a5decbbd0fcd 0x3eb43f34e3b9f5e) (w 0x2e665cc87e69c87 0x1f9a722cfbd0fcd 0x3ee43f34b6996d2 0x32c665887e69c93))) (q (q (w 0x1f9a725cf3f0fcd 0x340c3f34c7198e2 0x37e66fc87e69a07 0x1f9a726cfdb0fcd) (w 0x40943f34e55a052 0x398e79987e69cbf 0x1f9a735d0170fcd 0x408c3f34e7fa03e)) (q (w 0x3a2e79387e69d13 0x1f9a746d04d0fcd 0x42943f345fd8bfa 0x2ede5db87e69d23) (w 0x1f9a74ad0850fcd 0x35f43f34c119822 0x3a6684c87e69afb 0x1f9a74ed0630fcd)))) (q (q (q (w 0x42043f349299252 0x3a9e8a187e69d3f 0x227a452c6211149 0x46e43f3489f8c42) (w 0x34363108d0c9d67 0x46aa75cc6211f55 0x18848e24ebb8c42 0x3afe7b187e69d7b)) (q (w 0x1f9a3c2c7850fcd 0x18847d34ec9a3c2 0xe661cc87e69d97 0x1f9a768d1e30fcd) (w 0x18845d74cf799ee 0xb0e31082c2975f 0x1f9a4fec62113f9 0x47743f347b38f66))) (q (q (w 0xf8e31083e29db7 0x1f9a771d19d0fcd 0x18841cf4bf197e2 0x1aae35587e6873f) (w 0x1f9a71ec6211c79 0x188442c4ee7a26e 0xe00187e690b3 0x1f9a4d3c9a70fcd)) (q (w 0x47f43f3463f8c7e 0x3bbe7e587e69dd7 0x1f9a0acc1590fcd 0x19743f349b39366) (w 0x6de0db87e68cbb 0x1f9a77ad2070fcd 0x25fc3f34d3b9a76 0x2c4658887e692ff))))) (q (q (q (q (w 0xb32279c62109e5 0x86c3f342cd8c42 0x18a631487e68437 0x1f9a4cec99d0fcd) (w 0x3aa43f34a27944e 0x33fe67f87e69d53 0x1f9a41ec6211079 0x5743f3409b8136)) (q (w 0x3bde7fc87e682bb 0x1f9a3b6c76d0fcd 0x18846a745798af2 0x14ae29587e69a9f) (w 0x1f9a40cc8190fcd 0x188404348ff91fe 0x137e26f87e6810f 0x1f9a32bc6570fcd))) (q (q (w 0x34cc3f3480d901a 0x124631084909a67 0x1f9a63ecc7d0fcd 0x32543f34c4d989a) (w 0x32be65787e6992b 0x1f9a613cc270fcd 0x2d2c3f34c5998b2 0x31ee63d87e69697)) (q (w 0x1f9a0eac1d50fcd 0x1a9c3f343ad875a 0xb4616887e68d4f 0x1f9a52dca5b0fcd) (w 0x2a8c3f343318662 0x15c62b887e69547 0x1f9a672cce50fcd 0x35643f3492b9256)))) (q (q (q (w 0x28e651c87e69ab3 0x8e25d9cbb30fcd 0x1a0c3f342398c42 0x204e40987e68d07) (w 0x1f9a33ac6750fcd 0x1eac3f34beb97d6 0x2c7658e87e68f57 0x1f9a278c4f10fcd)) (q (w 0x23f43f34ce399c6 0x2aa655487e691fb 0x1f9a6b9cd730fcd 0x34c43f3437f86fe) (w 0x3be67b587e69a63 0x25a77dcf1d0fcd 0x316c3f340978c42 0x2b7656e87e68c43))) (q (q (w 0x1f9a62dcdd30fcd 0x37f43f34dd39bb6 0xe461c887e69bb7 0x22c4457821704c1) (w 0x2f2443f47e790ca 0x2f2643c882910be 0x2cca6fec1350ad1 0x259c1d44efd81e2)) (q (w 0x104c1db84391ffe 0x70403087611f8e 0xa5c7a0802d08e6 0x9d4498821f0c06) (w 0x3c40ca800504ee 0x1ae40b2855d0d6e 0x53c77e80790d5e 0x13f40e0402d9dbe))))))))) (q (q (q (q (q (q (q (q (w 0x1ae4016802b1bda 0x3c40ca8165000a 0xae4460402d80f2 0x1d8430d8d6a82cb) (w 0x11e4371421f997a 0x1f4c01691048573 0x1aec47b402d9dfa 0x104e0168efd03c6)) (q (w 0xb4209839b04e9 0xb603c80f1032a 0x2ff21cdcdd51d1d 0x29aa209c147005a) (w 0xb5405f46e3890e 0x2bc08384b302da 0xabc6ea848b09a6 0x2c057c0eb1c2a))) (q (q (w 0x2fe209802d0cce 0xaa4673826d06a1 0x2c07581970fa6 0x2fe209802d017e) (w 0x281c209802d0e6d 0x12246f7402d817e 0x4dc50240bf8292 0x5b676f8d8a820f)) (q (w 0x2b94005805713b9 0x14c39742af80fe 0x2ce059817e85ab 0xca05cc0b902fd) (w 0x11e456044138326 0x1cbe572818c8967 0x78443c87e70fa1 0x183239bc1d1050e)))) (q (q (q (w 0x1cfa09ec60f027a 0x118458c473f88ca 0x259e1d18a468fcf 0x2d324eec0790fa1) (w 0x18da502d0dd09c2 0x9441c04a478152 0x178c1f587549633 0x320423f89ba8eab)) (q (w 0x30e439a4b4d89a2 0x30e61a9838c97fb 0x332a6b5c2ff1479 0x16143834d8b8e0e) (w 0x3a3e11090669bab 0x48e41081231169 0x382a77ec07f0f9d 0x385a70ec0051c3a))) (q (q (w 0x17842ee43d787ae 0xa0473287389c2f 0x2947354e65a05a 0x2967028dd91dce) (w 0x91c0fd82bd06d1 0x2e7c49c902d04b2 0x29443c0873d08c2 0x3ffa123cf510ef6)) (q (w 0x13642b743699282 0x3bfe1f588b49c0b 0x2bae71b8aeb110d 0x3152786c23f0439) (w 0x3d411c4c5589ee 0xc9427e82cc9e1f 0x178c8754f1381ce 0x1d436a4f1d8a52))))) (q (q (q (q (w 0xeec2658b4c8dab 0x26c71e84949e4f 0x1adc52c4f2b8876 0x372e6e5856c9e5f) (w 0x24b6579892d20c9 0x1c3430685e30439 0x338443486cd0b22 0x178422b860e8c1b)) (q (w 0x256c3b185dd089a 0x18343f586af23f2 0xaf401b81f3047a 0x244c0408a430a96) (w 0x9745638939205a 0x1ccc379871914a2 0x1836032818b11f6 0x1832307c0771655))) (q (q (w 0xa1c06087d71906 0x26c3e880e7092e 0x41943f290650876 0x1b368928e248c1b) (w 0x1bcc0e8917714a2 0x115c0c58a430a96 0x3c9c5a38d7d062a 0x39c060809b0c1a)) (q (w 0x132c24b891300ca 0x10ec30787d11d9a 0x183683287cf050e 0x1c365a38b3b19f9) (w 0x21a46c682171fe5 0x35b44adc5890cc6 0x1c34686887d147a 0x290c2a581d10cc6)))) (q (q (q (w 0xa547a9470d850e 0x18340268c610e1a 0x183c3e880811d9a 0x125c14380c120ca) (w 0x183603287cf0996 0x237a307c6b1150d 0x208445a86b31886 0x25f41a9817f0d72)) (q (w 0x62c3788a2508f2 0x21f2386c0c10f9e 0x2c2438688810d9a 0x62c3798a51050e) (w 0x198c3e88a4303a2 0x36e402680450cb6 0x1f3c23e84ad0952 0x183423f80c100ca))) (q (q (w 0x21ec0cf880e8d9b 0x183c4be470d90f2 0x6fc23b81790e1a 0x39c14384570d9a) (w 0x12a4026804f008a 0xe941d3847d095a 0x1943e780c10c1a 0x5e4019460f889a)) (q (w 0x3df42b646cd8332 0x6fc22b81790fbe 0x3b343ba8b09089a 0x1b340c5860f11f6) (w 0x36e402680450fa2 0x1f3c07382870182 0x12a4256847d00ca 0x125c053800b0c1a)))))) (q (q (q (q (q (w 0x198c04d460d8996 0x183630684548c1f 0x1d34288c12d0a21 0x183c386c7dd0faa) (w 0x10ec00587e1080a 0x1f5a307c47907d2 0x2cec33a4a879906 0xd443864087810e)) (q (w 0x15c02a808705e2 0x11e43078d51080a 0x114c1438a8707d2 0x132c24b80e70c1a) (w 0x183e06080a70f9e 0x183a288c511120d 0x132c24b80a7121e 0x744a644978c1a))) (q (q (w 0x237424b80a701f2 0x2cec24183a88c1b 0x2abc16585310b16 0x483a307c0210b4e) (w 0x123c24a83a71b8a 0x183400580210c1e 0x18365cd8497014e 0x18647a9853f12ad)) (q (w 0x114366490f850e 0x1540bc46cd809a 0x1b3422a49578096 0x664143803312ae) (w 0x243c758848f095a 0x243e0dd89568d9b 0x11e406083e90e19 0x183479587cf0d9a)))) (q (q (q (w 0x1f82386c0a7092e 0xcf43348943195e 0x1f8c3ee8217025a 0x1f6c3a686f11342) (w 0x255e3ea8db90fa2 0x11544898d7d2229 0x36e43ed800512ae 0x1b3424a8f2b0e1a)) (q (w 0x1f3c30680a7092e 0x13422a470d8182 0x115c4dd882292af 0x1152411cdb90e3e) (w 0x208c090c7810242 0x10144ab851f0a46 0x1f3c36680c10906 0x18343868497014e))) (q (q (w 0x125e24b87db0cca 0x1fac61686dd0fad 0xecc7668cbb0f9a 0x1adc3cd460d8d6e) (w 0x1834466887d10d2 0x19a439989430d5e 0x1dc0c587d111f6 0x386c3ed828700ca)) (q (w 0x3d4a306c515080a 0xa1c30686190a7e 0x2b8436e887e8c1b 0x3b3461687cd0fd6) (w 0x250c22b8aa70d5e 0x19a43f08d7d23e2 0x1bcc47d8a510e66 0x50c3e88033030e))))) (q (q (q (q (w 0x147c08c84a500a6 0x101414384830c1a 0x3cac3ed86650fb6 0x133c05387cf0182) (w 0x10ec04d460d892e 0x1b3683989e28c33 0x1cac36c86190e99 0x1e6e35c89428e1b)) (q (w 0x1c36143870d1ea6 0x1ccc5e48ac90719 0x16c12d88fb06a6 0x73c14c86010e9a) (w 0x346c3e88293037a 0x346408b85711d2a 0x2c142cb85bb0e62 0x1abc35b86931e5e))) (q (q (w 0x3d4c30c8943064a 0x12ac1e3870d0f36 0x12541d283a7095a 0x3043068dbb091e) (w 0xa407c87cf050e 0x2c24b84cf014e 0x16e05384970052 0x38dc42f40f99cc2)) (q (w 0x183c07c425b95d6 0x29c07e8029004e 0x371473040f980b6 0x1422a84110527) (w 0x3f40108029004e 0x123c1d3849500b6 0x1f7a07cc0a701f2 0x10463ba80fda1e6)))) (q (q (q (w 0x115422b83e91b95 0x125e01080290596 0x12ae69085851c15 0x132c26780e511ee) (w 0x39d2300c05b01f2 0x3d4c76687d7147a 0xea474082ff0656 0x24b42ee862b085e)) (q (w 0x28bc48984071562 0x12ac23f87d10102 0x3043008a8d00ca 0x133c265805b014e) (w 0x1152195c0f901ca 0x29c072832b1716 0x125a195c0f9099e 0x1f7c3ee87eb0a52))) (q (q (w 0x11e447c900d092f 0x3dc26780271b8a 0x3e4053805b0656 0x296435884968657) (w 0x11e407b900d120a 0xcac63080a700b6 0x125e07c84cb099e 0x12ae69085d10015)) (q (w 0x43c420381210ad9 0x28bc22b800b0fbe 0x6e40bc41218956 0x15b4914886682f3) (w 0x23ec22b84108373 0x104612e874d145e 0x10443e88d130015 0x5e2090c7cf0242))))))) (q (q (q (q (q (q (w 0x101c22a804d008a 0x5e67a98df70016 0x29642298a8d145d 0x3940bc81210d62) (w 0x29c02d80c1092e 0xcac63084a9095a 0x48607c84cb099e 0x1f7c2b68ad90f01)) (q (w 0x72452b85491bee 0x177459d852303ce 0x13c4e285890a3e 0x100c59c8d13009a) (w 0x2c9c22b8aaf00ca 0x100c01090650016 0x484243847d155e 0x133c02d80a70182))) (q (q (w 0x38647ff412181f2 0x16c195cb9b02f3 0x3e409084870b16 0x10446dc83688823) (w 0x162c23e84cf00b6 0xda609080f9090e 0x162c1b484050655 0x48407c805b090e)) (q (w 0xc7459d84c88657 0x133c2658c811736 0x1dc63c9066863b 0x9ae2c58e1f04d6) (w 0x7b403b8c791b79 0x2fec52c8ded04d6 0xe9c090805b004e 0x3e426584cf18c2)))) (q (q (q (w 0x16c2c581790656 0xd420bcc12101f2 0xf7c68381ed8c62 0x320422a867500ae) (w 0x13c0f68e1e84d7 0x7b6135800500ee 0x440c0f6804d0abd 0x3e426781790996)) (q (w 0x48a47fe41ed80b6 0x1ed40dc426ba43a 0x9ac64084570fba 0x1abc87841b988f2) (w 0x7b40dc88ab228a 0x132c267832b0f9e 0x9ae060805b01f2 0x3fac19f82e50fa5))) (q (q (w 0x4b4572806513fe 0xb9447c8e7685cb 0x36e43e887df0a52 0x1bcc1f489a10e32) (w 0xb9648385110de2 0x461429486af10e5 0x11e413582e510ce 0xcac3e781ed0372)) (q (w 0x3e426584cf0242 0x3d4a090c0c100b6 0x16c09087d3193e 0xc7402d91028243) (w 0x3e40bc847f0242 0x11fc35c88588243 0x16c65c84531376 0x5e609080f9099e))))) (q (q (q (q (w 0x1c7c4dd885908fd 0x48407c84cf0d72 0x36f20dcc05b02f2 0x11fc2c586b91d72) (w 0x114c02b89bb08de 0x6e468980771b72 0x133c0908179000a 0x443a07cc05b01f2)) (q (w 0x34f2090c9bb08fe 0x459c0904179899e 0x64c2678b868243 0x31cc03a8b6108a6) (w 0x48407c80a70596 0x21140918d9c8243 0x6e632f89e31386 0x1cc43e88ecd046a))) (q (q (w 0x64c6e383a50332 0x1d47958b61091e 0x2d7c3ed800b103e 0x29c35986b90d7a) (w 0x48407980ef050e 0x47fc0dc41ed81f2 0x12943e88d01046a 0xf1c0c984951702)) (q (w 0x300c03a89e9088e 0x1f6c00589d91a7a 0xa1c35986b90afa 0x12b4233846f08d6) (w 0x1f6a0dcc9bb0952 0x7b2135c0f901e6 0x37c07780f30372 0x48607c80a70242)))) (q (q (q (w 0x123c0dcc4051c35 0xe9c23b873083db 0x2c25281ed074a 0x3bc09080a700fe) (w 0x7b2165c0f901e6 0x29c52c848f029a 0x7b607c80f30242 0x7b2172ca9101f1)) (q (w 0x7b607c82e500ea 0x218c8e1803b0fe9 0xb9646884e11296 0x5fc7668c390fad) (w 0x1cf43ba856b14a6 0xb9426387670eca 0x12c25681991266 0xeac2478eb10326))) (q (q (w 0x114c40f8b6108a2 0xa1c09084790182 0x1d43e8826b01be 0x2cdc05380f31e56) (w 0x9ae16580f903da 0x230c2e78a6919c1 0x66455086af072a 0x2d84228819307d2)) (q (w 0xa1c43d828100ea 0x3cac4338217117a 0xb2c3e880a701e6 0x7b459b826b1176) (w 0x3e4548812101f2 0x9ae35b894283db 0x7b607c81ed01e6 0x1f7a165c5131d61)))))) (q (q (q (q (q (w 0x199c23f42e58242 0x3c42678d0f154e 0xc7613580f9014e 0xc7618e81ed0fa5) (w 0xcae07c80f118e5 0xcfe68383df08ed 0x283c1b4cb6310b5 0x7fc7409105233e)) (q (w 0xf1e22b87d103ce 0x1f4c1978e812209 0xf1c1578abd13da 0xcfc2c5862b0cea) (w 0x440c03a8b47010e 0xcac20383fb00ae 0x3e405380f10996 0xc7417281ed0242))) (q (q (w 0x39843078a60810f 0x3e403d802703da 0x7b407d8e3f0052 0xa4a090c087014e) (w 0xa40908403092a 0x29c04380fb004e 0x7b4653408783da 0x7b48874087810e)) (q (w 0x3e404380e101f7 0x48654f8e60810f 0x443a149c6d508a9 0xa4a157c1ed099e) (w 0x3e404382af014e 0x3e407880fa810f 0x5e471f40a798e6 0x29c043819903da)))) (q (q (q (w 0x3848a4408781f2 0x7b43e980f9010e 0x1f42053cd65010f 0x124c00140f984de) (w 0x162c70e8ffe81f7 0xe9c2a380fa82f3 0xc647df81ac81f7 0x21c43741ed839a)) (q (w 0xa4e66a826f97d2 0xabe2c28cd31ab1 0x390c1d484b51ba5 0xb962c28c6918ea) (w 0xc7657880c11939 0x1ec2195c1dd1b89 0x13d4137432f8b0a 0x9bc6d88940867f))) (q (q (w 0xef448d43c78b0a 0x8240e7441180fa 0x37541168e7f1d6e 0x161405282098b0a) (w 0x1024556851e888f 0x148c22b831c88cf 0x11de2fb909e863b 0x11de23b828d039d)) (q (w 0x147224ac3592029 0x9ba24bc3fd16aa 0x58c0c544ab9206 0x58e39e86f7071e) (w 0xeec13784ed1235 0x131e0f68b2c895b 0x37b41d2848f18d5 0x1af435c8d431ade))))) (q (q (q (q (w 0x1c0028dc50b0a 0x18546f645118d66 0x371435e86b31a86 0x144e28885851c16) (w 0x1a7c2ec826d08a5 0xe945c08c07081a 0x18542e287b70746 0x80c35e86b90d66)) (q (w 0x16147058dc5123a 0x31aa289c5130a22 0x17ec35c8d6f074a 0x18cc31d8c8b1cda) (w 0x371448e82030b0a 0x39b46b7455f9432 0x11fc2b881cf0d72 0x24741018585074a))) (q (q (w 0x1766289855f1b8a 0x16e4178869f0c69 0x123c1d48f2309aa 0x393c6ac855f0bb2) (w 0x24746e285851432 0x2e022afc0090a26 0x2fcc79185c50746 0x30141518bb71d22)) (q (w 0x16142af805718da 0x144c6e2891d0406 0x7343598acc8abf 0xdfc0058233055a) (w 0x14442c28d551bda 0x157c6e2851303c2 0x2a119c6b90d7a 0x301a2eccbf3055a)))) (q (q (q (w 0x35647918b4d0d3e 0x28646be8e4f081a 0x157c2ec86b90466 0x161448e85110a26) (w 0x1acc35c8c6a8467 0xed42068009091e 0x393c6be83a90766 0x2ef2288c2330b0a)) (q (w 0x1714015800b080e 0x161430381c91eea 0x121423f86bd0a27 0x8cc7278d7d1432) (w 0x1ae42c28511074a 0xbc46c58df88abf 0x7242698f750b8a 0x286435e86070a26))) (q (q (w 0x8cc7278d591afa 0x16142888bf3074a 0x3c5a2afc55f0d72 0x181c7e682730392) (w 0xab4206844b0d7a 0x35f450c855f0012 0x2fcc1d282331c9e 0x1acc35c85850a22)) (q (w 0x14461d98d0a84e7 0x2a2afc2fb0561 0x3c6c1e085d98916 0x2f7c1d186b918d6) (w 0x1acc11985850a22 0x14461398c6d00ae 0xa9c78c88f31709 0x2e0c00586b9055a)))))))) (q (q (q (q (q (q (q (w 0x2f7c35e844b077e 0x14441d283a717e6 0x8cc2c28c6d00ae 0x1af45c0451184e6) (w 0x174c35983a70bef 0x332a2fdc2730a22 0x18062c281cb0546 0x180460281db0561)) (q (w 0x157a300c5851d52 0xf642e28af90396 0x3c5a1ecc5850c02 0xf645668e990396) (w 0x122c00586150462 0x31ac78d84cf0782 0x16141d485f50d72 0x14442e986b30466))) (q (q (w 0x17da1ecc5fb04e6 0x14442e986b30746 0x1ae432c455f84e6 0x8141bf81e70396) (w 0x346c1df86b304da 0xeec60383a9085e 0x157c1ec89590b0a 0x9cc28885d30466)) (q (w 0x16ec32c41e78bf6 0x86c7ba45d38396 0x79c60385a10ba6 0xea41ec8cd30776) (w 0x144412785fb0abe 0x161411982730d66 0x8ce2b18b3e83cf 0x1a6034812b0311)))) (q (q (q (w 0x41ba095ca9d0cb9 0x23c00b83cd0086 0x3e8425c86c9169e 0x3b12021c46100de) (w 0x2cac4a6424f96f6 0x38d40ec8585161e 0x7667228b2d039e 0x38d42c389a71285)) (q (w 0x26647228b2d03b2 0x3924198837106ea 0x24640c441d98282 0xe340d88b6a84e7) (w 0xbfc39982f505f6 0x9e40c4827311f6 0x8b4498827100ca 0xd2a0d8c1e11aba))) (q (q (w 0x15fa198c1cf2302 0x485c83c43cd8a7e 0x3e621eccc2b0806 0x37ba288c231044e) (w 0x157e2d6848901da 0x135c81e83ab0fcd 0x24c45dd81ea8b43 0x24542ac41eb8fa2)) (q (w 0x17de59e81868ba7 0x2d122fdce9f0fa1 0x18361a988c30c7e 0x32422b9c0ed0ae5) (w 0x3a409a8009000e 0x2c745b38d588c1f 0x356471846198b0a 0x326c2ec462b8752))))) (q (q (q (q (w 0x29946e645d989a6 0x4182319ca11228a 0xfa435f86330332 0x79c6b785f518da) (w 0x121c3458d6f0d62 0x371426b81e508f2 0x2a8c26c8d59123a 0x1464d83c11c5e)) (q (w 0x36fc7c046338b0a 0x3c6233ac6b11e32 0x271a34fc3a30d62 0x664508919f0fce) (w 0x16dc107820d021a 0x19d4754869f039e 0x135c153809f0756 0x122c5a58ed10c76))) (q (q (w 0x1764005896709b2 0xfa41fc84010d5e 0xe8c72785f918da 0x194430c862b03ce) (w 0x31aa04fc6330b0a 0x1614004848b17d6 0xac435a8600821b 0x2b340e59170841b)) (q (w 0x393c214822f041a 0x37e423f862b0746 0x18cc086800b0b0a 0x18ac23f84d2841b) (w 0x1d2c106420f9ab2 0x16142fa800b0852 0x836319810d041e 0x2e7472985df1515)))) (q (q (q (w 0x2e3c214cbff1d9a 0x1f442c281e70702 0x9fa2dbc7cf050e 0x314c0378267127a) (w 0xb645c782d504b6 0x18d40e8863d1506 0x16dc0e582a31eea 0x83414389650f9e)) (q (w 0x12464a87d10bea 0x31b42178d1b1562 0x15c11782290462 0x18cc086800b00a6) (w 0x83c7278213074e 0x1f3a086c1e70b0a 0x1aec0cb8f530852 0x16145588aad03ce))) (q (q (w 0x24442eb87d10bea 0x2ac4200822f0462 0x16141078e4f0426 0x34c2106c09f021a) (w 0x83400585d90916 0x27e04f8633021a 0x39347358a131bb1 0x18cc1078e4f013e)) (q (w 0x1f247c6409f8b0a 0x8367e887d0821b 0x15ba016c02d0fa1 0x15ba107c75d07fe) (w 0x33dc005422989c2 0x1f4c768800a84ff 0x19a4331866b0fb6 0xb667f0905685ab)))))) (q (q (q (q (q (w 0x2bba1ffc3c11b89 0x100622684d115ee 0xffa214c4f71ea5 0x3552013c633004e) (w 0x13f475c43ff8776 0x82c08845b784de 0x2c427b81bb01aa 0x161402a8e2a8163)) (q (w 0x892088c2311afa 0x1bbc0c441bb8462 0x236c41b864921f6 0x5846cc84228417) (w 0x1efc37590fb0416 0x236c5a081f70de2 0x23ec3998c2d103a 0x9141c288370312))) (q (q (w 0x23ec3998c2d0416 0x58641b83850312 0x252105c9cf0fa1 0x1b6c1c6838b03ee) (w 0x18fc3e842258e7a 0x22f446880708847 0x460c4d1849480e3 0x175e0f08ef8892b)) (q (w 0x15aa2ecc0eb013d 0x33720d4c93b0352 0x409a2fac529131e 0x18dc2e388fd16b6) (w 0x34ec60b82ad18b2 0x23440d445f98916 0x31c419941a9917a 0x69489a4601942e)))) (q (q (q (w 0x186606d84d2834b 0xbf20ecc1d91621 0x32d4361462b81ea 0x18fe0c18a148c67) (w 0x2cca324c0ed1255 0x8c4353467581de 0x68e0d18a048d3f 0x36da145c63f0515)) (q (w 0x353c5ab463f800a 0x79466646a784de 0x46dc04385208d6b 0x360235fc405029a) (w 0xe542b784c1030e 0x1c944c586cd0d5e 0x28dc399873b11f6 0x1f6c32f87d1205a))) (q (q (w 0x1f341ac88708d9b 0x197c3668e370d5e 0x26ec76687d70fb6 0x1f846be845108ae) (w 0x4643ed84050cd2 0xcc3f2804d00a6 0x1afc2418143050e 0x12943e8843b0136)) (q (w 0x101402688c9090e 0x2b7c13546cd8906 0x14fc4ae46d5880a 0x27d459d46ef8066) (w 0x44c1d9844d08ae 0x230a089c43b0136 0x44c1ca886716fe 0x2b243e8843b0136))))) (q (q (q (q (w 0x2e0476487128227 0x6e403280770226 0x148c02d8adf0a92 0x14846ae86ef0daa) (w 0xa1c35f84050a3e 0xc2441041138746 0x286c49f83591372 0x1abc90a81d10faa)) (q (w 0x113428083e11676 0x1f448c58ac90766 0xa1c004806500ee 0x6e40de843b0136) (w 0x2b7c1d181130ac6 0x357437786d500b6 0x101428f85210906 0x1f8a02dc2870d7e))) (q (q (w 0x2a3c8bb9113075e 0x147c29180651592 0x12dc70d87d1080a 0xea4398825b0866) (w 0x16c5cc8cfd1616 0x1b5456f843b0136 0x14842418d5d0dde 0xa1c35f84050a3e)) (q (w 0x462c1d9871e80b7 0x26ec58081b900ee 0x147c56f848300b6 0x16e35f84050a42) (w 0x16c026840511d9 0x21cc1d7886a8227 0x2d820dcc85f10da 0x1afc0048155085a)))) (q (q (q (w 0x50c21d809b0d9a 0x184c711430980b6 0x2c842c38f250bba 0x13402983090752) (w 0x5540898b01080a 0x16c36680090286 0xc2635f843b0136 0x1ccc2b6839d10f5)) (q (w 0xcec39587251316 0xcc08c87e50372 0x274412d8b010a46 0x28d43e88d7d050e) (w 0x18dc14c845700a6 0x114421683a9096a 0x44c202804d0612 0x26c004814302aa))) (q (q (w 0x16c36686bf0876 0x1adc32f803887c3 0x12d431b829907c2 0x11443ed842d0752) (w 0x2744580830915ca 0x1b340aa80330226 0x1afc02d8143009a 0x1014004843b0136)) (q (w 0x129c6f44039850e 0x6341dd826f125a 0x1af47a9405b8072 0x16c5d680388227) (w 0x1f5466487cc80b7 0x37c4397895a8613 0x46401c84050faa 0x1f5c1438ecd009a))))))) (q (w 0xf86143825b00b6 0xf843e88a351759 0xcc02680530072 0x104a1f0c287029a) (w 0x209c199050e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,18943669410329915171187442776304508942),(1,995415378846400626),(8,747804643539490373091471999016),(9,1044962120432017454),(14,136903090692231),(19,1058472920454586482),(22,118210050646062),(23,41875347376087046700575975576000913440),(24,8670938089180433309847),(25,105563720744993),(26,2072758),(28,986402130129674354),(29,309519165923789298674753200160),(31,827043686533867342118183862342),(33,18777475346039407842518329999451488287),(35,58034269075629479643529248),(44,1121499123834839191),(45,1085487920612565131),(52,10551947481160811274251),(56,7140002459411986941418864359735375),(65,113260302065807),(66,15827815375333176762400),(67,14161666199),(68,9187460451637516640371),(74,6368958884011645846577117779017768),(75,8523409193480435769459),(76,6125797787819870336855373083172906),(77,102816619053134),(78,55315034689386229911437448),(79,1058472920454709362),(80,954879131560116373),(82,8338914727845095194738),(83,972895730905194647),(86,116010826260627),(87,7932942212246935855218),(88,68010010214469245141696659),(89,66497856869814173953056908),(92,66498779238556251163148428),(94,123323420671523352985853984),(95,8523382168580378509459),(97,240187269024894923367306575878),(98,2431061650217814913501919617662676736611188767),(100,8043465012764586795031),(101,963870386419859479),(102,123623216985036756824997898),(104,1842040971433844776),(106,65289927079803932852248712),(124,792727004046802990),(125,66801084584032741841150098),(126,12987642858157554401312),(127,71031291808897980798419078),(131,788217356501565579),(134,15237492543926395592746),(136,76171182131349937166835826),(137,132504037343265),(141,1841989291971141638),(142,309519165923789313519502458912),(144,126458535764150),(145,9150566931048664883227),(146,1751932692720738310),(148,708167596529302768272017711126),(149,56523739202121217682391154),(151,32342160285473544417697806),(152,788217349924118560),(153,960756330244797690802749276192),(158,7464223873909382567510261274902572),(170,66499000698567076326113426),(172,846779546564911218),(173,981886983952621703),(174,9187518983037898793074),(175,8080525187430506422427),(176,343044505901186507170323757452610307833870),(177,1072108970650359255324858507286),(178,9150593986731289845789),(179,76473561092620302077370516),(182,7932888169051407433874),(183,309512515282083774287235506198),(185,279803768724178326555627741209),(186,100065758928919),(188,579420925970700576615000268915),(189,5111711971772808855189187672096916),(198,1753203),(199,64986662715332832934453383),(205,8080642292017880490119),(206,76473192153242926384005267),(207,3579078221848289452046),(208,9150296712871999447073),(209,29319661219454987001913369),(210,37782510941182860571664415),(211,7932924208295196278922),(212,871582331471207838678326116464),(213,4685689757393953241241532473016346),(214,1121499123901980838),(216,581901640830118012546023940122),(218,8855419053355559501905),(219,9335110950026084720754),(220,41875550224943700084874300167228350496),(221,9298240006267967332491),(226,18943669410322057190275958781503733807),(227,222104838832168),(234,8670811988390866919538),(236,842273747042017394),(243,1058472921126355058),(244,8634008573885799587975),(245,71032878246906565814698030),(246,1121499123834855559),(247,571996610354788220889556443309),(248,131955757572208),(252,76170813119897923394715680),(254,100617193595030),(258,71032730763038616022532234),(259,279807093454649707523289243680),(260,8855495628299160641650),(261,1040432131183132718),(262,1040432681274720302),(263,1069686582993754852333218693134),(264,109412398870107956041179215),(266,100057638707223),(268,13355924648406880313355),(269,616562451916671906465533198450),(271,74961924180240301053698183),(274,8782565628357388804040473824280608),(276,12986944724889504055321),(281,5111746643766533032005462230925468),(282,136352327458880),(283,5030616993865876554747850454548614),(284,6863013050369096867955),(285,100065759387672),(288,70729023460508926341406892),(289,47189460052425859396275059923991371802),(291,20605326087138375573040540156894117916),(292,1445738495661563930),(295,833266547921461383),(298,9298167922280885215325),(300,279805884528870633537433624608),(301,1135012671697158205),(303,1059696320886729280101571313679),(304,11142342363015744405542),(308,453139555803097756709925568650),(309,1974486),(311,127008090284239),(313,19647110820264355939172366),(319,8338914710249687531634),(323,1581239),(324,8892172917275381571719),(325,4543799551110257259754182165364767),(326,1085468127255675049),(327,596754805238559823592804253838),(328,117658348314654),(329,1121523315238363340),(330,1013430327111704715),(334,13355929156955920621615),(335,39881180549390833732995647108125417504),(336,968375087236817043),(337,100617462112370),(338,8523382168583667310797),(339,99517816004722),(341,102816619585650),(342,100617327632498),(343,8892389116448593272946),(345,837768498751094899),(346,932345739991900206),(347,240188176272882659873069162527),(348,856725237389661394958237040666),(351,1013428126947156118),(353,981902925864427635),(354,128150416794022560659816468),(357,995413179554685074),(358,616564265231618840321659682931),(360,4685781378257443082445601746600050),(362,124254076059751),(364,6863017558367844589683),(365,75264635128894884081279129),(370,8892389116448727556210),(372,19647073926784454924361742),(373,1008911880251736097),(374,1062978719843836079),(384,977368534273679392),(387,8855256894083166642233),(388,56220806559240587563368480),(394,1008911880251703329),(397,96722330575259264895811616),(398,547234484875516184432147161114),(399,34155069282441135797829663),(403,1121496924475826326),(404,14020088509750529499165),(405,8671010155020405497970),(407,71032915284523648158122098),(408,463044889616795194943287378070),(411,105563586494497),(415,1121523315909517519),(420,136355548913776),(430,1032479775902164654429017956383),(431,102266997989527),(432,932341340871843987),(436,5030488226035647576346263380418592),(437,1013410532143898771),(438,100953275899579284265820174),(439,1139531116678127770),(443,96767426256942),(445,968375087236645023),(446,517286689366230118061172669833153459150879),(447,8338910223695779127410),(451,1837521980254421017),(452,58030653166981421912473614),(456,824258247879999602),(457,986407080079843475),(458,9298240005718076661856),(459,309512515282083774287235506190),(460,69520134534379144305754226),(461,6936818041062712983666),(462,96722588789153246367678496),(463,8523413677836462268531),(464,216059672625224),(470,309519467786282299260091490318),(471,309519165923766780676683456544),(475,118210990121095),(483,71032915266509249380204658),(486,8302021240248908120221),(491,127008157278374),(492,76171182131347190535807111),(496,623987976126245376158703247499),(497,41210936224587150240700897138117329011),(498,136355549880457),(503,86441110935733452277014553),(504,7343049349592778218679346689310730),(505,32039633624114613744893962),(511,74962256293718162717466831),(512,72543482222699180482707654),(517,8670902060383414247575),(519,130305953980587),(520,8006855318471955570823),(521,824244504051695649),(525,14508844018487257410519054),(527,309514329630138465305336471574),(529,6936818031165765992494),(532,8006855307473550778401),(533,623955935902275888499130753056),(538,4206258514807447158802),(539,9298240006267967209613),(546,1035945575932190859),(547,594282251772267059997515833458),(551,8080516178032161185927),(563,1058470172011749515),(566,1085494517682487497),(569,131956429430990),(570,131956831314032),(571,72846451511323793389117610),(573,240188176272918688670088126495),(575,118211795902578),(577,120410819158130),(578,117112149532786),(579,120410953375858),(581,118211661160562),(582,120410684416114),(584,8080637785666051260531),(585,981901281160478835),(586,29318849468124207614500886),(587,4766911016672049768654339180806282),(588,12322785372643577421855),(589,9298086840439994327101),(591,12986944727088460570656),(592,4612122915974116999197),(594,7896138809287613046923),(597,1040453024387555530),(598,1040455223410811022),(599,7708211984171665776226566818062434),(600,1121499123834757255),(601,104579868404599722252656671),(604,279803768576604364068803043350),(609,127005875298350),(611,1121499123834781831),(612,8523364152535823220878),(614,8855486620552029077654),(623,842273745229897842),(625,1117015863091470423),(626,8080516178031825715357),(632,968391028141899890),(633,6863013051470286495859),(639,136903761952921),(641,1117015867454570701),(645,100616522227758),(647,57491484122092335728539755907505143818),(648,71031291813405979613388946),(649,23021416407076794149391889443272594995096633622642),(653,38884381549102805915778324874065657998),(661,70730241089731879131857010),(664,113813212414094),(677,14508844018487257410486286),(678,963857191877664907),(679,1139531116141191322),(681,11142090152090762821673),(682,129204093018158),(683,130868618266211813188427790),(685,1974454),(686,1135030266232520860),(687,66196621651694782652825747),(690,123158188458017),(692,123158188490785),(696,68312352552513623454531698),(697,8523382168583600005267),(699,124836680667673518697349151),(700,6936818045460558168178),(706,129208120270962),(708,15436898419),(709,15705333875),(713,542281211494560396289652293646),(720,4361238044940791857438637930659872),(725,1139545409791606890),(726,8486470661088258408595),(728,111234457600773039487164461),(729,1058466322848080019),(731,72544072590571531473723507),(734,2535585955985303143781221217329166),(735,6125540257300004097690147737665578),(736,1072111387911702669827462397966),(737,9150634525731381903510),(741,72544183090809514660061227),(742,8633913987295756763182),(744,8486434621845811880075),(745,76170591772482038731997334),(746,1139531114798792861),(747,8523220017003560591474),(748,8671010164365583343730),(749,8670987641972487217325),(751,581900130225930512271197724686),(755,8855491084563197567006),(756,1058448728715944075),(758,15348200029416728420384),(759,1058448728715903022),(760,37480722275694266527842348),(762,309514329630138468605683499040),(763,18136064199188913963876374),(764,7933032297433958342770),(765,9187537021624724111406),(766,134150553231474),(768,626465971271593633750669525106),(770,1080994218401956011),(773,129206643695786),(774,5111721875293160009187239610023997),(775,7600882812768327278739),(778,1135036313881665675),(779,1085496716705521803),(780,972895731106128019),(784,8892371076209278574706),(788,1139547610090717298),(789,968374537145335943),(790,134705409581170),(791,134704335839346),(792,124808731189362),(793,74962256262174271748923560),(794,134155586650226),(795,134154512908402),(796,95662813470735),(797,124258908258418),(799,842269348257259659),(802,138553901154419),(803,1040455772629491847),(804,1040449723704696946),(805,1085496717980688557),(806,136905641074802),(807,136905640812658),(808,1139534964968824946),(809,8486470650642897944723),(810,76473708738656327737770163),(811,8523364149785433104498),(814,6936818041063652671602),(823,14352107383980324208694),(826,842273747377578119),(828,1139531116342124698),(830,1053963273782313099),(831,1020099166546597742856454406176),(832,1059731987518848873676346228762),(833,616567892599378012461369319538),(847,9335110974215608688754),(848,1950076232918024206),(849,136355885252797),(851,69823509831548701609443443),(852,1139539912234213546),(853,7932942225441410867314),(858,69822329095781459772366963),(863,120410416078987),(866,213856219643910),(867,8486466158039661658246),(868,34155733468823776454246414),(869,14206428078128464511811598),(871,222652312666118),(872,224851335921670),(873,224853617901608),(875,96217938935951),(876,3514655),(877,3547451),(878,96718677764131256539545629),(879,76473192009125538680750227),(880,25993897478173524536410118),(881,70730241089747271422132338),(883,932341891634348167),(884,2398324453952106733582),(885,3416349),(886,3514653),(890,128105185640615),(891,3547423),(892,8523368657782637453447),(893,218256548134952),(894,118761685377159),(895,14462787848422581518390),(896,15053083658781287170102),(897,1058466323519627468),(898,990912328102273183),(899,9298240006267967332527),(901,3350823),(903,3219755),(906,932341341542989970),(907,986394433817034909),(908,3481903),(910,34155991687194967395319822),(911,7674777888649368551563),(912,9298167939323516395550),(913,3187043),(914,3383611),(915,32340979549718945017839630),(918,160950341171361675045633237014),(920,64685206127272410331078795),(923,6125881982252345275668867631603802),(926,3547457),(927,34155733450810477121011761),(928,3219811),(929,218258695880776),(930,222656742391880),(931,224306009833544),(933,1058470170803527819),(935,3219787),(937,128658297241706),(938,309519165923762285324668370958),(940,3481935),(941,1121496924475957398),(943,1040455772025577647),(944,1044962121572802695),(945,136355147202666),(948,2842945),(949,6789226065277897228334),(950,842273745968218226),(951,3514715),(953,4746653365566915461932288912212102),(956,10588994101595125514272),(958,3023201),(959,9150638968849547518027),(961,968374537145081902),(962,55617339931267281823285362),(964,8892389088408227872910),(967,1558330689396105298),(968,2973999),(969,792727003308638254),(970,1121523314097250473),(973,1843414),(975,93469629595694),(976,1116998272919207993),(977,1044962122311065646),(980,36272091640008665385730100),(981,8670956105778502656114),(982,1058448727910498350),(983,103915929870504),(984,8670987648569691291822),(985,4868350298766709493825410859974770),(988,70729023424472431599960202),(989,8634062628076712738963),(991,3416445),(992,24181431311140196295327758),(993,1040450275608043655),(994,27506087995559712257204238),(996,3383659),(1011,34155733468823776722993184),(1014,11807051150018298183712),(1016,1053944579802603566),(1020,981886983817388059),(1023,1121514516997619865),(1030,896319142465953906),(1033,8302021239695461113970),(1036,9187464955233519591538),(1045,12987485171139580911648),(1054,126458870521952),(1055,2535581004225146087821917471105046),(1056,1008911880117485601),(1057,12986944725439260139551),(1062,2398346975798534291481),(1068,16644489331),(1089,117660630016064),(1095,8523368657783106977930),(1098,8523224525001301680266),(1101,126458468679770),(1103,15436791923),(1106,16644751475),(1107,792357796324418850233786949664),(1113,34155991687204313848209440),(1119,986375740105891990),(1122,874040981626041832441477595162),(1123,2292152473388800892537029227970585),(1125,986391134678147211),(1128,8855446079355061403737),(1131,940906974040123966614305194044),(1134,100615582834826),(1136,105564794134577),(1137,12322934001327489499206),(1138,4543794599350173914218779511013512),(1139,58030505593037079043112974),(1140,37782289539703984942719001),(1141,8523224525001234464906),(1143,1058466323049865370),(1144,19647258394225192691089440),(1146,1884281),(1147,16644882614),(1148,16980426934),(1149,3383583),(1150,1121514516997365874),(1151,8523382168580378509426),(1152,8264979067335235330075),(1155,10551947470165694996502),(1156,118207567044691),(1157,131955691233486),(1158,19647258394216945615585302),(1159,68010194835032369567793291),(1160,1040449725315334286),(1161,783720354011013254),(1163,39881302521181481559280850763831771276),(1166,1058473471284658290),(1167,8634067138824708964486),(1168,139103053766856),(1169,986406526565720217),(1170,3383599),(1171,119311441690777),(1172,828762947018973298),(1175,2031846),(1176,1058448728514674830),(1178,458071970269077539887304269856),(1179,932345738918355079),(1180,11806425149669892284448),(1185,2031830),(1186,136355549724784),(1187,136354475982944),(1188,968386083359498375),(1189,8634085150470546735193),(1190,16644882646),(1191,10551947470165694996494),(1192,86441775180659589822799886),(1193,16644489303),(1194,16644751542),(1196,1067469673812541582),(1197,569518614397688619871133622315),(1199,1044962120431624238),(1200,842271545871089778),(1201,136350045986846),(1202,968374535870169230),(1203,1117015867454496920),(1204,37782879758955350617096239),(1205,1135043461982617785),(1206,118211527385238),(1207,932333094467510411),(1208,10551974489564368805902),(1209,1139531115805499549),(1210,2629947),(1211,9298240006266692165771),(1212,1044962122311065775),(1213,100616656707630),(1214,19647258394216945615552526),(1215,70729060313450380912541810),(1216,9298240006267967348906),(1217,968361891486449817),(1218,932341340871843994),(1219,128657223237738),(1220,1292586425543950368),(1221,3514721),(1222,2892097),(1224,1364634672860545038),(1225,309520072249192106574746091552),(1226,120407060603014),(1227,968376734893449369),(1228,102814874558598),(1229,3383643),(1230,75262532168530987465097330),(1231,534855082268526168386226962446),(1232,3416379),(1233,2580767),(1234,707150362641645626),(1235,8523364138790316728434),(1236,29319845686888028321480733),(1237,130868618297737561342558240),(1238,3099395317540793450536),(1239,1013431426891784399),(1240,1040449725382910154),(1241,6936818045460960821362),(1242,986407080079966322),(1243,8043496567099238236206),(1244,34154552733070276633559054),(1245,123709286916303),(1246,130870832168244530724995101),(1247,120407194820742),(1248,23878683261842879380979743),(1251,136353267761230),(1252,117660630564928),(1253,3547439),(1254,138552827887740),(1255,1040432131183337622),(1257,279798327561762288056119066655),(1258,106390084321065885076414496),(1259,8265069173412978876431),(1261,1058466873409659027),(1262,87420772081710),(1263,463044586721198944640872071222),(1264,213310893555784),(1265,136353804664890),(1266,136353804435486),(1267,1040445325121503367),(1269,788217906391629963),(1270,131954281717937),(1271,103366643826827),(1272,542281209391555010140188172302),(1273,121510397894811),(1275,1589806406616612896),(1276,986391133402873998),(1277,1085468127255666827),(1278,7785363769252576936051),(1280,102815008776326),(1281,74962256293718160435437736),(1283,842269348257251467),(1284,932338592495231022),(1285,932341340804694166),(1286,136352327688256),(1287,136352328237120),(1288,136354475720800),(1291,1139547610090455154),(1292,1062978720179241074),(1293,19647258394225192422604814),(1294,986406526632845459),(1295,3383631),(1296,1837521980254511180),(1297,1589814654229069838),(1298,3416411),(1299,1058472920119394418),(1300,9298280537558256320614),(1301,23879015370789649801011222),(1302,121508719665298),(1304,623994324019996184319509495980),(1305,1044962120432017583),(1306,1040432130981970062),(1307,34156139261156903793066016),(1308,69823472938063306794721394),(1309,8486340029205837258813),(1310,19647110820264355939139598),(1311,96767157788718),(1312,19647221536763092773609498),(1313,14508844000472858901004302),(1314,136354878177310),(1315,1098993768202395762),(1316,136351724069015),(1317,842274297670262931),(1318,69823399006950930005614726),(1319,765690009562390577),(1320,3481969),(1321,1135030266030686301),(1322,8043600154838469697559),(1324,131956429463761),(1325,76169078846690581281251389),(1326,94905289007684416478355482),(1327,19647110820272602746191886),(1329,8634058125027579117706),(1331,968361341596418201),(1333,8634062630277010899082),(1334,2810212435535938036314063761064562042285187104),(1335,932332543839166602),(1336,37783396411922745173442592),(1337,72542633514826559015665803),(1338,118208171532426),(1339,102816753819802),(1340,98967926169768),(1341,19647258443769736931311642),(1342,101716906614956),(1343,9150422813657874776121),(1344,8633918497494601515146),(1345,1135043461982617789),(1346,19647258430245742634549270),(1347,105563720712225),(1348,11142315338119445266446),(1349,8855419042361449373723),(1350,113811198722191),(1351,19647258394225192691040270),(1352,100615985488010),(1353,111225787599529898595065903),(1354,1085494518957334663),(1355,8633913992245169733770),(1356,113810124955694),(1357,8265136746105329164440),(1362,111611907031174),(1363,132505379938511),(1364,76171477238713925323776114),(1365,5111761499046967536049118888984608),(1366,129207784136843),(1368,129207784038539),(1369,986406529451647123),(1370,990912328974688403),(1371,3481963),(1372,127008760848519),(1373,103915594293390),(1374,96218677321870),(1375,788217906391654539),(1376,104576031409769848825667615),(1377,1058448726903808046),(1378,74962256293718160435232903),(1379,131945757810735),(1380,131953072807985),(1381,14020088508102268911676),(1382,9298276030114096889970),(1383,11621714496409299034126),(1384,1040432130646196270),(1385,8302003220902327795859),(1386,8486470663288824971407),(1387,8486470663288824971398),(1389,1013428127551529110),(1390,63475689912756135013843058),(1391,986406529451376754),(1392,13577366650333239574576),(1393,569508639874179046496250413171),(1394,1040449725315760270),(1395,7969961830324536705174),(1396,1013431426891849943),(1398,118211594215559),(1402,15089945594790528114737),(1403,123709622509772),(1404,9150666051479267647654),(1405,8043730777923791315082),(1406,1116998273120706712),(1407,1058470171138973835),(1408,123709890977992),(1409,136354878455872),(1411,37781108803955435071840270),(1414,8486326530506415587462),(1415,842273746773524594),(1416,842273747041992818),(1417,8523364149783822516363),(1418,977398780709625990),(1419,29319845722916825407553568),(1420,9298023808194401697969),(1421,101716906573991),(1422,986407080079573106),(1423,1139539913039519898),(1424,124259646742642),(1425,1017933926604423282),(1426,69823546729544850796544150),(1428,118211594494102),(1429,118209782145162),(1431,1292586425544015904),(1432,120410617782426),(1434,1017928977057505394),(1436,1058470171944542347),(1439,8634067138824709456076),(1440,11806479192865420607517),(1441,986391685037965471),(1442,8265006121920630620221),(1444,71333560175304735051579531),(1445,1017931725836279922),(1447,29319698112917294823981070),(1448,10551803340134145040406),(1449,123153624793184),(1451,1040449725517127830),(1452,12765709902292852490266),(1454,126034464707929516676702239),(1456,114363102093451),(1457,36574175444396339576037408),(1458,29319845736440270149648410),(1459,1139539913509396685),(1460,1099002566443196530),(1462,29319698112917294823981078),(1463,13577312604388730871887),(1464,8670811988389457387634),(1465,1085494518957400233),(1466,12987052816778052313120),(1467,8264825958692135903289),(1468,8670987639222433071242),(1469,100616656593031),(1470,8080619774019407945867),(1471,37782916774043986778521632),(1476,29319845736439718850330655),(1477,1058459725509836934),(1478,4612122915974116933661),(1480,914318695958003851),(1481,118761685926023),(1482,279803768576604373966018437152),(1483,968389382498762887),(1487,111225344855148633803726895),(1488,1058466322848489614),(1489,8486331036855090659496),(1490,7140022254965532469084536254709792),(1491,10551929453568162258970),(1492,136901614297260),(1493,96718677547955176427749399),(1494,1884275),(1495,569516195771272647961903939699),(1496,8523229028602338467990),(1497,38386042735230309766337391595998986354),(1498,1121523315976364201),(1499,1121520564311597170),(1500,4543735157975533664551676160458777),(1502,71032952232058840738758770),(1503,932332544376094859),(1504,1040432681274704047),(1505,9334894775043940892811),(1506,9298140911124588765262),(1507,1058449279075737739),(1509,1080992019110232231),(1510,1121511768218574962),(1511,8855364983772758269967),(1512,614085967264501865862003212471),(1513,1058466873409683661),(1514,76171477202669177802334240),(1515,747675611052908593),(1516,29319698112943135964528654),(1517,986403780672577675),(1518,72844680538322124993282214),(1520,8670983144970466771151),(1521,8523224525002308313241),(1522,851278747542053002),(1523,98416425255046),(1526,827009236169709322316370542671),(1527,96718234826095207838384153),(1528,9334894775044410531954),(1529,124259109585010),(1530,7464550728467797728579036809797680),(1531,23879015370781403396653070),(1532,70730683825120790760251596),(1533,8634058125577939419334),(1534,1445724207648178236),(1535,131956429406289),(1536,8634098644228005576842),(1538,1058470170803470504),(1539,9003029041347177382002),(1540,91282754745906970233266218),(1541,544757696257681158551681302668),(1542,1121524412870746278),(1543,1053937981860438159),(1544,1032495794575179479632694444058),(1545,1085491219147350155),(1546,1040432681274703918),(1547,828762947421626482),(1548,95665095450673),(1549,6899906535768945041547),(1550,1040449725516931207),(1551,8855365002463449587776),(1552,309519165923766794971811274812),(1553,1491031),(1554,309519165923766780675810918429),(1555,8670956121169920614514),(1556,9298240006267967611082),(1558,792357796324581029851909455904),(1559,198467486580808),(1560,824242854582960266),(1561,1058466873409667279),(1562,1013428124329910414),(1563,309517956997911143298609086504),(1565,13577366650333239771216),(1566,1022604971449958754996294475818),(1567,8855274878243026100282),(1568,34155991687204313848217632),(1570,118211594018951),(1571,29319845722916825340444701),(1572,8855365002462174257199),(1573,9187537015030876397771),(1574,8670960626972531286130),(1575,827042477460455760500823244872),(1576,9150296712868308394014),(1578,1013428127752511641),(1579,74961333740315296645193758),(1580,8634044614227690414194),(1581,75264155662188648540119154),(1582,14020088509751939129436),(1583,7969808679346279465096),(1585,1085494518957662409),(1586,7600923335263932358715),(1587,1121523315976626377),(1589,76171477279255118197964914),(1591,972895730301067417),(1592,1139534962686836850),(1595,1581171),(1596,8634058125027579355278),(1597,64685132308770368613965938),(1598,8523287577596651708530),(1599,13577312604387119996975),(1602,1121523313090437255),(1603,1058466873409265803),(1604,1058466873409495179),(1606,58491792259051910611248842437237645338),(1607,710606902395427608525661249562),(1609,127008761258150),(1610,8154429267762761384050),(1611,8486470661086043594866),(1612,1098993770350174322),(1613,1040450275608019079),(1614,29319845686869884500394006),(1616,1058449279075721355),(1617,118207768879242),(1618,7637780809464249835658),(1620,193),(1621,13577366650333038387277),(1622,2039932),(1624,842274297670320242),(1625,534854176828936409132123234440),(1626,139100906021032),(1627,968361341193699466),(1629,121510733349021),(1630,1040450275608092807),(1631,972895730300870791),(1632,181974812164168),(1633,6774587278111916776881606179225670),(1634,1621353596187115559),(1635,36271648864107700828045352),(1637,8560329705972183711912),(1638,6863013045421294633075),(1639,8523233532200489115763),(1640,1121523315238314134),(1641,1085496717980852429),(1642,136903762043084),(1643,1121523315976560841),(1644,1040450275608289415),(1645,12987070831177098764368),(1646,11806479192865622130720),(1647,990912328638898323),(1648,11806479192865622065184),(1649,8523220017003292156018),(1650,1058472916428152946),(1651,842273746773524627),(1652,85221950218374),(1653,75264229494205337832972438),(1654,842273747645841542),(1655,309514329630174497402702397472),(1656,8597025012095827361942),(1657,936862532618076299),(1658,132503030833198),(1659,1017933924591100018),(1660,113809051148334),(1661,130306826453197),(1663,846779546565034098),(1665,1121511768487010418),(1666,69520134538887693346340978),(1667,1044962122311327951),(1668,2072631),(1670,16644882547),(1672,1121530463204868153),(1674,986399382491603098),(1675,1098981675721973874),(1676,114363102224523),(1678,1040445877025063113),(1679,1288112508703596558),(1680,71032915271017248731816070),(1681,1842034374364004401),(1682,10551929453568162258958),(1683,10552217703737335218207),(1684,120409073868934),(1685,69823804979453883109982376),(1686,121510599155912),(1687,83571004416057),(1689,1121520566325100658),(1690,1121520566459342962),(1691,986399381619105906),(1692,1058460275534569670),(1695,8634058129426230091926),(1696,842266599142613106),(1698,1974327),(1699,34156139369260888915304480),(1700,1040455772629557383),(1701,990912325082046578),(1702,1974392),(1703,981904029939548275),(1705,1040449725315375251),(1706,9150666051479267909830),(1707,86745039536134485736423450),(1708,1058472920589369458),(1709,34155991763780352463994912),(1710,1499200),(1711,8523238035801190350995),(1712,824246703410593939),(1713,69823546725036849028481158),(1715,76472638732920062094139546),(1716,824246703410585742),(1717,55915217450096557952253966),(1719,74962256311735308865028210),(1720,68613440138143526198296711),(1721,9187514494833447780466),(1722,86441553675610017862246425),(1723,1085496714557874315),(1724,8486511148949247336539),(1725,1116992773347090489),(1726,1058472919582457970),(1727,532377691032703401500782886926),(1729,309514329630138468605683433504),(1730,14020088505352482938909),(1731,968387732626915470),(1732,968387729405624455),(1735,4464548965583463874585),(1736,8670956116771471442054),(1737,103916399558813),(1738,1842004685268148230),(1739,11806479223652350337056),(1740,114859759342597481028821024),(1741,1747432393037717551),(1742,37781330205425513064038426),(1743,1824007878944710662),(1744,2535541388329872973888874172645402),(1745,123709890822301),(1746,1058469621383405766),(1747,11806208973589042167833),(1748,1819489987075645487),(1749,8523238035801391882410),(1750,102816485294234),(1751,1139531114798727325),(1753,1058449279075868826),(1754,1040432681274695731),(1756,932356186829086859),(1757,981904030141407378),(1758,8486322025257252274310),(1760,896312544523829383),(1761,120960977551507),(1762,1058472919313989746),(1764,1747449987975569480),(1767,71032730812578762820239498),(1768,71032730812578761746538634),(1771,1121520564580032626),(1772,1017933926738837618),(1773,1117016964952383602),(1774,103366643761299),(1775,10551947455322220896270),(1776,1040448076048335047),(1777,10403111055),(1778,1945599024791339022),(1779,1139531116342476954),(1781,16980295862),(1782,972895730300936330),(1784,19647258443765338347929626),(1785,69521167673662054769836182),(1786,9298023808193931911324),(1787,123155906789409),(1788,8338874179505261527154),(1789,1058448728514576526),(1790,8265006123571911745569),(1791,8633913992245169840270),(1792,94905288935630121780789279),(1793,1017933926738862194),(1794,1585386372356243488),(1795,74961665934849711506137249),(1796,1040432681274695830),(1797,8523413684433464967302),(1798,9150296712870456139806),(1799,9335174021861613166706),(1800,1135039063399309484),(1801,569508639874179046496250486899),(1802,968376734960574611),(1803,129206173646957),(1804,1040455773166624934),(1805,986402131404865678),(1808,164380478373928),(1809,8855446083207043825806),(1810,1044962121573064870),(1811,75263971167721363864731762),(1812,8744666513181148037259),(1813,76171182131347188388020378),(1814,121510196109427),(1815,127008760782983),(1817,9298276030114432434290),(1820,1139531115805270173),(1821,986407080079450226),(1822,8080637788417044865139),(1824,824246153319137418),(1825,1099002568590942322),(1826,842274297670066290),(1827,1058472370967634059),(1828,846779546565165170),(1829,623996741834566266351730892914),(1830,986406527370879090),(1831,129207784546474),(1832,86866720579599),(1833,113260301246479),(1834,71032472544640484764606578),(1835,126456723587136),(1836,126457663111246),(1837,131956831862896),(1838,126458871070816),(1839,8670816494190054449266),(1840,15436791990),(1841,1049459124130234482),(1842,34156139369243294849949728),(1843,7600896314770914394139),(1844,12987070831177165439005),(1845,986406526230118514),(1846,1085496717980573866),(1847,119861130215514),(1848,123158187483167),(1849,131956832125040),(1850,126456052301854),(1851,138553901629564),(1852,1884215),(1853,12322934001327489499150),(1854,126457662333006),(1855,1139534963089514610),(1857,7600923336362504347663),(1858,17531121683048928624328710),(1859,986391134678106271),(1860,9298176929482153582706),(1861,8670956105778502721650),(1862,1017933924859535474),(1863,932341891634405515),(1865,846779546095444138),(1866,8338910223695174844530),(1867,57128054056024804384047118),(1869,824256600088977543),(1870,990912327095312498),(1872,8523413693231168536710),(1873,109412682375302),(1874,127007083249801),(1875,968374537346556018),(1876,1058473471284396146),(1877,102816753819818),(1878,101716571013289),(1879,842274846889312426),(1881,1058472919582482546),(1882,6862977020473640075402),(1883,1139539913509134509),(1884,74962256293718162583183475),(1885,126457662562382),(1886,136353267212366),(1887,1099007517198532722),(1888,1013397337601654926),(1889,8671005660219421614219),(1891,102815948431406),(1893,6863017558368448749683),(1894,131954280636463),(1895,9150566928848098377817),(1897,36271648864101102483046444),(1898,12322906976431257542726),(1899,12322906976431257542670),(1900,968361891486474387),(1901,8302003222002040750194),(1902,12987070831177367224352),(1903,968370137823658119),(1904,968374537145409671),(1905,76171477238698530349047922),(1906,75264155684704447117074579),(1907,124255217016946),(1908,986391685037899935),(1909,8634067138824910782578),(1910,127008760971369),(1911,990912328974811250),(1912,101716906614955),(1913,1058470170803527855),(1914,69823546729544850863652978),(1915,1032495794575179479080858001434),(1916,824250001945419890),(1917,986406525491798130),(1918,113811198697502),(1919,9150566911256583331915),(1920,132503232192687),(1921,1058466873409249419),(1922,129758144512139),(1923,12987016787981905813536),(1924,18943669410329915909079727572120764447),(1925,1053944579802652841),(1926,10994750418568285085706),(1927,7932937721842857205875),(1928,131957033476281),(1929,9187523502030688821363),(1930,1121523315976298665),(1934,2535581007247682051848164851703840),(1935,1121524412602171542),(1936,981901830581215370),(1938,1058466322915647630),(1940,1117015867252736089),(1942,134704335896755),(1946,8634085116382599127127),(1947,96768768655499),(1948,103916131229846),(1949,824257699600760999),(1950,114910240514182),(1953,777488611213829415970521333810),(1954,4746653365566915461945481910894726),(1956,36271648864107700828045351),(1957,8855364996965891448886),(1958,129758144315435),(1959,7600878300365559554063),(1960,12987016787981637378080),(1961,123158188507169),(1963,752189109372567687),(1964,1049437680767713326),(1965,1058466322848104590),(1968,69519950035413761118060678),(1970,101167351849095),(1971,990912328102273181),(1972,824246703410618515),(1978,9150666051479267508390),(1979,968376736571383955),(1981,720663362090942603),(1983,824246703410593945),(1984,8707921672960638042284),(1987,8671005660219421343883),(1988,8634098664021563957402),(1991,8043492070650799120522),(1992,7600851288121161269399),(1993,792729752825905286),(1997,138553499271261),(1998,968375087236792473),(2000,279803768576604378913216659487),(2002,1013431426757615773),(2008,1058466323049701515),(2009,6899906535768945041562),(2010,6899906541816393212058),(2018,1044962121572728967),(2024,1040432681274720431),(2025,968375087236694151),(2026,8080516174183870578843),(2027,8523364137141049614495),(2028,13614206068893428342816),(2030,8633760842366491402264),(2031,846779546028318867),(2033,126458467868762),(2036,126456320385082),(2041,128658296430698),(2043,264946977058585753522872246294),(2045,126456052252696),(2046,126458468417626),(2047,15436529779),(2049,136354475171936),(2055,225322920576877649162462814222),(2056,117661569540174),(2057,2031731),(2060,279803768724178316658479456278),(2062,1139539913039011979),(2070,11806425149670160719904),(2073,1621361843598065703),(2075,23878056036510077672480790),(2078,945838393240854617),(2083,1824026575072108616),(2084,11806461196059701379097),(2088,1837537373954220104),(2091,6863017558368784269427),(2092,111234162421339913628229664),(2093,9150666051479267631279),(2100,9298023790046486437952),(2102,15053002578592818323462),(2109,8892389113697330872488),(2110,7932924206644854997131),(2113,1085496717511073962),(2117,1860004240370647054),(2120,1823983689688825871),(2128,129206173704365),(2131,131954281685039),(2132,103916131229862),(2133,86441553765684210439553055),(2135,824246153520562329),(2137,129205167022126),(2138,96768164479022),(2140,96768433111086),(2142,842268248410013742),(2143,85770296107069),(2148,131947905556559),(2149,131955220553809),(2152,102816485367922),(2154,842267148361449518),(2156,100065759207481),(2157,10551893420373096783894),(2159,9335110971468507898056),(2160,1040455772226789511),(2162,1491065),(2163,2031798),(2164,1062978719373934731),(2165,279807093454708262015361998880),(2166,37783396411922745173434400),(2167,104576695564622343550132250),(2168,138553095626845),(2173,9298239962829606625341),(2174,8855419025868774957083),(2176,279803768724178326555694850080),(2177,1884342),(2178,2031671),(2180,1585388571379499040),(2182,9150639005135377129515),(2183,1753270),(2184,138542827675707),(2185,9298212957725321977899),(2187,85766269542459),(2196,981871590655615111),(2197,37782510950181813489213480),(2198,102260688543771),(2199,113261912186958),(2201,7969817691493806317718),(2204,23878388113937700028153887),(2208,37783396411922195417628704),(2210,136354073067610),(2212,1753143),(2213,1445706064028385354),(2217,8855491110951476633678),(2220,9298212975316300472413),(2222,1040430481513177223),(2225,1013397337870090382),(2226,10551803340134145040398),(2227,1491059),(2228,11585361481450796834863),(2231,8670956116774760267930),(2234,86871888371745),(2235,8855491099955487432747),(2236,623994323982922476310088769550),(2237,138555109589116),(2238,911200039874571547719789625392),(2242,136351925583930),(2245,1884374),(2246,1657456620173131824),(2247,131953610063959),(2249,123157516910679),(2250,136354073329754),(2255,136355549462640),(2262,136353804828750),(2263,1753209),(2269,9298275989428407902297),(2271,9298086840441269624910),(2272,9298239962829606887517),(2273,9298122867041077305433),(2277,138553901891708),(2278,9298240005716868702286),(2279,940910601039015841510602686524),(2284,96218408640561),(2285,4462655056206179551408873255616652),(2290,69521167673662056447795350),(2291,8670987646369057202315),(2292,65289853522512868277403784),(2293,9298140900131283918875),(2294,8080642294216769265798),(2295,7932924208843878195342),(2297,13577312604388730609711),(2300,136354878406714),(2301,986391685037818015),(2303,85772108046369),(2308,13356005721448724906026),(2312,1414215499172503602),(2313,932332544376094855),(2314,534854175943384603354314457224),(2317,69291121041790809157195973726378098714),(2328,128658296979562),(2335,14056981969858187427872),(2347,8265123235304366096417),(2348,97019654687312215718232095)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2572665 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa1c20980750065 0x1f6c255851e8827 0x1014547866512b6 0x1f4476687d70072) (w 0x104c02d806500ee 0xf86143825b07c2 0x198c3ed8ae50fc1 0x13cc14b44138cca)) (q (w 0x10142094297850e 0x2b8a1f0c3e10072 0x1dc70d4413810e 0xf840a184050867) (w 0xe8c1d88400889b 0x2eba200c40516fa 0xe40028401010e 0xe225ac039113e))) (q (q (w 0xb2415944b7831a 0x3c440df82f702fa 0x21c2c58d070b6e 0x1d42538f031376) (w 0x12ac4d88401008a 0x12d425b8ae504de 0x241f08143089a 0x16c01c8287080a)) (q (w 0x1f5c1d786448567 0xd4c7f987e50fa2 0xa540278f53069e 0x148c35f82871c36) (w 0x38f42558e4700b6 0x54c202851f0072 0xacc0a984330566 0x3354497405b880a)))) (q (q (q (w 0x21c6b384ab09aa 0xa562a7836f0a3e 0x101471e815317b6 0x1482159c05b0072) (w 0x10140048491052a 0x134214ac05b0072 0x24841d8845307ba 0x104c28c42c99c5a)) (q (w 0x240028ae50592 0xacc02d8039080a 0xe40c68295009a 0x28d43578d0c852b) (w 0xa5403b8e1b00a6 0xe6202803900b6 0x230c40b8d8510cd 0xe4887405b872a))) (q (q (w 0xa543338ade852b 0xa5601c87d3080a 0x37dc3e7831d0fbd 0x2564777848717c2) (w 0x17747928f870b12 0x14c08c84051672 0xa540a6804d0286 0x3ffc0528e608567)) (q (w 0x54c01c82b30b0e 0x2b9488742b3852a 0xa542028039009a 0x276c00540398566) (w 0x121c28e42958072 0xb265a580a48567 0x307218ec07d1b11 0x1f121b7c5870c62))))) (q (q (q (q (w 0x165422143dd88f2 0x1e744e58a1f04ca 0x264413243e18f4e 0xf8430885910b1e) (w 0x39142bc82f687c3 0x4dc12d44018556 0x17e464b44058296 0x36743f5441381d2)) (q (w 0x17141d1840c8867 0x7f467886b92142 0x9c42c485a50d7a 0x146e8822d09be) (w 0x1f4010802503be 0x1c35a81e683fb 0x840fe8238889b 0x2a1c15f894c8473))) (q (q (w 0x15ec0bd87cc8923 0xc583847f0142 0x1fac26b82bf09aa 0x12444a691f9148a) (w 0x1ae435982990546 0x56c226823905fa 0x1940ef828703fa 0x1f403c8021004a)) (q (w 0x28635c894c80fb 0x77c77d815b9b8a 0x33320fec07d004a 0x7f4003802103be) (w 0xa345ee833083fb 0x1f3a11cc1df0512 0xd3c2c481190362 0x1acc12880330e0e)))) (q (q (q (w 0x1e475681cf09ca 0x1f411c89ed09be 0x8b413882870042 0x867b281df03fa) (w 0x1f613a8a7d05f5 0x1f413a828713d9 0x8449880051d6a 0x632010c6bd03be)) (q (w 0xa40ad802101ea 0x860ef802101ea 0xcea0adc3ed0431 0x2a0d8c3390082) (w 0x16146fc41fd9eae 0xcb427f81168433 0x8b623089f0822f 0x8e62948989129d))) (q (q (w 0x326a117c22f21d1 0xedc07285c509fa 0x9bc4b387028513 0x1a2c10f8274851b) (w 0x1d8403c83c1197e 0x2fe07580be843f 0x1cc71486a51c21 0x321c1178409029a)) (q (w 0x2c0f1821e865b 0x3b4a10fc0bf065a 0xe3c7a882bd07a6 0xcb63998775071a) (w 0x9ca198cbb11c11 0x29e417f8a3500ca 0x784279827920ae 0x25f4122869c87db)))))) (q (q (q (q (q (w 0x1ccc6cc80d1038e 0x62c37887bf11f6 0x9e46d48c14848b 0x155c3d38610889b) (w 0x155c3c044918502 0x241c03686e0896b 0x18da25bc069129e 0x18da153c2a70c9e)) (q (w 0x302a163c2d3058e 0x332a279c4ed1f4a 0x85c3e844ff8b0a 0x48548f484d28a03) (w 0x153e4938b1c8a43 0x1f422bdc48b148d 0x112421c458f8dae 0x18bc0b344498896))) (q (q (w 0x1bf20b3c109039e 0x59c17d444b89fa 0x1f4c5bd809d05fa 0x8c00c8199220a) (w 0x4bc3ee41678ad2 0x115c3f187df21e2 0x944126861f1cda 0x17fc71781810b86)) (q (w 0x73c318810900be 0x2dec04e82fd05f6 0x8c00c80650332 0x311423c85691292) (w 0xafc22586c30586 0x59c8738ca9004a 0x15a407d88bf0586 0x32fc4a48c450fb2)))) (q (q (q (w 0x3c40038ca9057e 0x66225807b004a 0x17e26a8d4f09ad 0x66407880190329) (w 0xbf41a191fa8033 0x459c0f28ccf0322 0x3c4003819900be 0x4e419b407b8782)) (q (w 0x3c465481990322 0x1acc888409d8032 0x1f5c3ea87e30e4e 0x1e435e87d11d9a) (w 0x6640ca856500ca 0x27400c80f11952 0x1ec078809f0232 0x1e607881990322))) (q (q (w 0x1e403dc6b9125d 0x6665480190aca 0x3d4a03cc4f7150d 0xedc6d1409d9952) (w 0x32a40cc8f530afe 0x646548a870032 0x3ee6548a8681e3 0x3c401941098032)) (q (w 0x10a2078c0191952 0x2a1c07880191952 0x3d4a078c0191952 0x646548a87057e) (w 0x9da00dc01b003e 0x1d8a00fc2751de2 0x1d744e58c091e9a 0x238472984430eaa))))) (q (q (q (q (w 0x38ec3ee801f0fa2 0xea4212842f1a1a 0x1bf43f583ab0056 0x1ae435982bf076e) (w 0x1f6462f811508ae 0x2dc3f28c9b1376 0x66427b80e5021e 0x42435e80f10036)) (q (w 0x13dc2908ca90032 0x1c0cc810901ca 0x32a400c8f530036 0x5e200dc00b0033) (w 0xe042cf80e71ec2 0xf7c1ea896d1632 0x12c05a847102fa 0x147c23e890f084a))) (q (q (w 0x13dc2bf86b30cfa 0xacc2c580191952 0x3c0c0cc86bd0286 0x27400d80390a7e) (w 0xca00dcca9150e 0x6c01940b79952 0x14fc66f401b9952 0x27400d8489016e)) (q (w 0x39665483368037 0x47fa078c019137d 0x32a43eb81991306 0x14fc5c8851e8213) (w 0x6407881090016 0x1592078c199143a 0x6c0788ca91246 0x6c0788ca90ad2)))) (q (q (q (w 0x3c665485688037 0xea2084c4d904dd 0x66476c410f9652 0x64208ac0190016) (w 0x3840cc8115026e 0x4be0788ca90aca 0x15842548c55066d 0x196c00141679952)) (q (w 0x643f4800b12de 0x15fc0b381991db2 0x6643598af70d72 0x4dc02e84f282cf) (w 0x3b642bf800b09ee 0x17600c81990aa2 0x30d40c8804d15f5 0x39607280e118aa))) (q (q (w 0x1740b341798332 0x1af448b405d82f2 0x3dec022857514ce 0x66408a813712de) (w 0x6c0cc80e500ba 0xa044b4405d825e 0x3540588f3c81cb 0x13dc00c819901b6)) (q (w 0x4be35c9104822b 0x3b543ab8b5d0f9d 0x124c0f387e30faa 0x134c1d583c508f2) (w 0x1f4c073896d09aa 0x45435e890b025e 0xcc3ee87d909ee 0x6c00c8ca9150e))))))) (q (q (q (q (q (q (w 0x134208ac45700ba 0x4547a9412f88fe 0x27208acca900ba 0x39c278416780ba) (w 0x5e633586630fa6 0x1f820c0c64d0c6d 0x26ec27b826f02f2 0x45402e8ca9150e)) (q (w 0x21c268411582ce 0x368c0538ada82f3 0x3d4c01984f70afe 0x1746548199150e) (w 0x68444240a7822a 0x3ee02e80fa8343 0xc0b384f70afd 0x66405380fb1a1a))) (q (q (w 0x3d4a053c1150036 0x32a405380fb8d72 0x25c01940a780ba 0x32a40cc857f0006) (w 0x9bc08a805d0036 0x1746548f53014e 0x6e02e8ca90852 0x2a1a053c2570c05)) (q (w 0x6e654805d0036 0x5da02ecc270015 0xafa05ac0b506e2 0x36c06a80b11d46) (w 0x66427b80330016 0x2a1c04e80191952 0x9bc03d40b19952 0x2746548079013a)))) (q (q (q (w 0xf5463790e680f3 0x32a454384f70d72 0x1ae487340d5813a 0x44ca08ac09d01b7) (w 0xdd40e7811501ce 0xea421880b502fa 0x6642ba890b01aa 0x6c0a086bd00f2)) (q (w 0x32a454384f70162 0x25c68640b1813a 0x2c41e6857f0006 0x32a40cc8a8709ee) (w 0xcc04e86b900f2 0x3cc06d40799952 0x66400d814b0322 0x385400c800b00f2))) (q (q (w 0x6600d80790332 0x265c2b2409781e2 0x6c03c8019012e 0xd843e840199952) (w 0x122407584d28037 0x25e291867c80f3 0x21e445b8b8d1155 0x7dc2a940b1902a)) (q (w 0x3560a98bc2816b 0xe3206dc7950fa1 0x128c3a240eb86ae 0x4042b5849f089a) (w 0x1b943ba8da7071e 0x26341ce40f18e66 0x456291856a8203 0x19720a0cdfb0fa1))))) (q (q (q (q (w 0x1f42095c12b06ea 0x120c69941678412 0x7de2d4825882ef 0x1f42104c2ff0389) (w 0x240445542bf9de6 0xcde08c8b4e8587 0x280a1c0cce10fd5 0x3674461439f873e)) (q (w 0x45645c443b78586 0x7c70443c5915e 0xf561d183c2879b 0x2f621efc32517c5) (w 0x1f6a212c4c1098a 0x172c1324235846a 0x6ac3e8442984ce 0x78419883cc885f))) (q (q (w 0x27c1af8e32879b 0x2a541e1435f8b0a 0x18843af8c9306be 0x2842225c58503c2) (w 0x216c8bd835b2282 0xe5c3f5444d941e 0x3e6c7fb447185fe 0x1941e680c10fc6)) (q (w 0x3574310844b08e2 0x10ec35887d5089a 0x312238cd452026 0x4614439809f01ce) (w 0x219c42f887113c6 0x22141d688de818b 0x201c18980f08927 0x1dd45ba83ad2376)))) (q (q (q (w 0x221c2758edc81e3 0x30407380f10fea 0x197c3ed809f06be 0x34ba078c7750926) (w 0x230c04f839701ce 0x3c443d89471182 0x1bc21d80c5089a 0x219c877886a818b)) (q (w 0x234c8ac90ec81e3 0x3c478488bb10fe 0x23ec51280c514da 0x1ac489681890de2) (w 0x351423887d100de 0x404c21d858d0306 0xd7e0c18112818b 0x3c047c940c5818a))) (q (q (w 0x3044e78331055a 0x784006806d0316 0xcec0488a84801b 0x56c0068d950d8a) (w 0x278482887230b06 0x1c943e4898b16ea 0xe2c399873b11f6 0x188422582ff115e)) (q (w 0xd6c45a843b0b1a 0x22dc29a853310ca 0x23ec3999048801b 0x30407381290ff6) (w 0x54092833c872f 0x249439281291512 0x26b46cb873311f6 0x8943c08b7513c2)))))) (q (q (q (q (q (w 0x85c547827d04f6 0x1bc1cb809f115e 0x14cc29a800d0fa2 0x1ac445b835b14e2) (w 0x10ec8ca8d45228a 0x495c43c88b510ca 0x60c80980c51156 0x31606081aa801b)) (q (w 0x3332006c6bd0019 0xbfc6da41298106 0x1bc44d0816f1c02 0x4b41ad80c5120e) (w 0x34c04f87da872f 0x262c12f444b8182 0x3600687d884bf 0x101c2b88eb3039d))) (q (q (w 0x2472226c5850012 0x2fcc1d483b30b6a 0x9bc226800b055a 0x2dcc6a48cd31ab2) (w 0x31e451a444d8b0a 0x11c60f4800b00ee 0xfa403283dd17a1 0x26c422983a3074e)) (q (w 0x1f7a1eec3bb17f2 0x11fc5ab80c116da 0x4b41ee8457154e 0x113435e826f09b2) (w 0x250c3ea9013001a 0x11e46518b568927 0xfec1f480650f8a 0x2fe44d8845312ce)))) (q (q (q (w 0x230a24fc3bb04de 0x2d5c0608b6d02de 0x2a9c493847f0f42 0x136424f845708d2) (w 0x1af4096826f055e 0x1ac48099185141e 0x2552006c493001a 0x363ee800d0926)) (q (w 0x5be1dd865708e1 0x360c181130019 0xc61e680311469 0x2caa089c00d0fc9) (w 0xabe4888ae5080e 0x19447d8d270799 0x4b41c782730e66 0x2bdc6d2858a88d3))) (q (q (w 0x229413783bb1d72 0x11fe00c818c88e3 0x1e02249c0191149 0x29fc5d2816382c6) (w 0x18c41f585a0893f 0x38244e7886b15f2 0x128e0f08871013e 0x128c06080e7093d)) (q (w 0x11845b187d103c2 0x2184438886713c6 0x11841968610893f 0x348c5108700865b) (w 0xe741ab8355065a 0x23ec2938a510e66 0x241c64e8b6d0de6 0x118409682dd0b1a))))) (q (q (q (q (w 0x1f4403283cc8947 0x16341f58f090f82 0x1f42254c12d05ba 0x19403784c5879a) (w 0x234c04f87db084a 0x118425180c10952 0x12a2279c8971182 0x9c479b85c7046e)) (q (w 0x2dbc0f08bc10be2 0x1f4413c828319b2 0x19fc29284d90cee 0x3d445ba8b63083e) (w 0x197c3ed84611e0e 0x23ec3ba86f314a2 0x127c27987df120e 0x1ab41298f36846f))) (q (q (w 0x18b40e7836f0016 0xd4c57c8f0b055a 0x382419889cf11aa 0x1f440f083970356) (w 0x4b42308b630952 0x1f7c32f87db013e 0x1f6c00182370182 0x1f6424f84f30cbe)) (q (w 0x2a1457a8746846f 0x149c33d84e70cfe 0x32745b688fb0a4a 0x10d2129c12d120e) (w 0x2b047a88b750126 0x1bc447d8a250eea 0xd543ac82c48127 0x2440468d2311c6)))) (q (q (q (w 0x310425b87470756 0x19ec27584e709aa 0x198426c86770ce6 0x149c29282530182) (w 0x135a046c461056e 0x1dd41d5899b0966 0x24c0468f510fce 0x21541f582b70a4e)) (q (w 0x198412980c1013e 0x254c8c284610fd2 0x8dc50889c712aa 0x2462c2905a811b) (w 0x3b3c18981631ea1 0x28f2049c8b50ff6 0xab41b7800b23b2 0x273c03282ff15f2))) (q (q (w 0x24c07383cd1c12 0x35fa049c09103c2 0x19457c81638c62 0x3041e68e09139e) (w 0x2d8c3e881e10126 0x22ac8ca9145036a 0x236046888b116a 0x232049c0910fa1)) (q (w 0x2360899013001a 0x2341cb86b30fd5 0x1acc88942378faa 0xa040378ce1201e) (w 0x23ec39982370fa2 0x404c04681e70226 0x3041e6408d8faa 0x241c3e8811380ca)))))))) (q (q (q (q (q (q (q (w 0x1f5404690ab129e 0x23687387dd0fb2 0x2db403280c11b0d 0xf743e884570002) (w 0x35542c288cf02de 0x22f413783bb09b2 0x16344368a8b128a 0xffc137423785ba)) (q (w 0x1fa432f87db04a7 0x234809800d0b0a 0x11942d7825884e3 0x115c5b187de8507) (w 0x1f6c0b783dd0fa2 0x1f5413887e90cbe 0x234809800d046e 0x19400087d0846f))) (q (q (w 0x251446784ad02de 0x79c16e858d10da 0x74406087b28003 0x29fc4dc8281147a) (w 0x5bc27b80650fa2 0x79c4f1826f095a 0xa04189827284e3 0x13dc03287d10f96)) (q (w 0x1f6c13784ad02de 0x9c409687e90cbe 0x3411b81e70002 0x439c3ee808d2026) (w 0x644a140018fae 0x273a000c001001b 0x644aa408d81b2 0x78409483cc846f)))) (q (q (q (w 0x116429a856c8253 0xade1c380bc84e3 0xb16138830b0da6 0xc2e78184971a29) (w 0x29ca196c79d0659 0xe7c3e8436f839a 0xfa43ae8e7a873f 0xf7614085df0aae)) (q (w 0x404c00082e51285 0x236423083dc87ff 0x194477a43dd80de 0x16145b38d59235e) (w 0x1f441ee86c30002 0xffc80985850122 0x1ccc075832c87bb 0xcb6052895481d7))) (q (q (w 0x404c2c2800107ba 0x4172894687bb 0x28f21ffc3dd2026 0x27c06080e716ee) (w 0x1f440378281128e 0x284445e88c10122 0xf7680983dd07fe 0xb9600082e52359)) (q (w 0x2f9c7548aad1cc5 0x27c0138dd905e2 0x2ffc5b143ff8b0a 0x1f444468435912e) (w 0xf7417288930122 0xb961ee89c72026 0x27f466680a911dd 0xcda054c1e1139e))))) (q (q (q (q (w 0x13ec8b7806508ae 0xeec15789b109b2 0x2294201828d04de 0x196c17280011182) (w 0x3394477428d90b2 0x1ec4323800b091a 0xb9401c828d0b0a 0x223a146c7d70002)) (q (w 0xff42048af70726 0x47c124839c855f 0xed4410825b09aa 0x4580853f0a7a) (w 0x23ec8b2424990e2 0x1f441ce806f0e66 0x1344108a3506b2 0x92428f8f0300a6))) (q (q (w 0x21c41c98cd90016 0x926000828d055e 0x1f44399806f2115 0x132c1ad81ab073a) (w 0x147c28c88df0232 0x23641248ae90d66 0x225c43882af0d7a 0x229432d8001051a)) (q (w 0x1af4146424990b2 0x30a41658c6a855f 0x3e02165c5850a72 0x324c7ba85130392) (w 0x2c1fe81e51b8a 0x161467b83ff16f2 0xb2c23380918122 0xffc67b82af0d66)))) (q (q (q (w 0x9242c28001051a 0x120c6728218855f 0xcb2165c5851646 0x41248585055e) (w 0x2c044d78d1c8493 0x11bc2388d6e855f 0x30cc14a846b077e 0xa341248403055e)) (q (w 0x39c4124c7d70002 0xabe2498248851b 0xd7c11b86b30121 0xa34019853f1e06) (w 0xabc00081830492 0x92626789fc846f 0xa3651a8057152d 0x6ac64780c116a1))) (q (q (w 0xabe1ad811f0a6e 0x352401c85730015 0x78416c800a85cb 0x28843a2824485b3) (w 0x91626084db0ace 0xe42438b2b16ad 0xab40468adc865b 0x18840058f0b091a)) (q (w 0x1f32046c03903d2 0xcde31082ff0e5a 0x15ac291864902a9 0x1ccc3ba838b0cf6) (w 0xcdc3e890db11f6 0x1f543f486b104b6 0x48098183090e 0x17dc19b850086bf)))))) (q (q (q (q (q (w 0xd7c4488e6718ca 0x1f5480982370306 0x1dd408a8eee86bf 0x6245fb88fb07d2) (w 0x96c0d587d100de 0x1fa481e87d50d62 0x135c1d58e6b0232 0x4243835f0182)) (q (w 0x17cc14e4115a026 0x1e647348583082a 0x2adc4c58723124e 0x9ec6cd87f70df6) (w 0xc4c18687290e56 0x290419e8df10622 0x31940d587d1042e 0x46408a88911022))) (q (q (w 0x30458e8e6b207a 0x1fa411b858d06be 0x424386090faa 0x50c7354115a026) (w 0xccc32480e70016 0x30743108f0b058e 0x352c48f41ab890e 0x136459790da853b)) (q (w 0x151c5948ef50182 0xa742918cbb0a86 0x2262186c487183a 0xacc33c852321da) (w 0x6ac3e8830d132a 0x1f543f48237022a 0x404c0008487183a 0x3160628336822b)))) (q (q (q (w 0x1f444eb8acf14b9 0x60c40b811f018a 0x74436540c586b6 0xed459485a50182) (w 0x32ec4eb82170b6a 0x3140d5829d0fa2 0x45445d86b11186 0x8dc0c18487183a)) (q (w 0x46bc3ea90130002 0xf5c77a40c58fd2 0x19f42a289210a82 0x121c3248c1d0016) (w 0x47e0f091af022b 0x6ae03790c913e1 0x85c186c2811be1 0x22447338c651126))) (q (q (w 0xa72188c1830356 0x307418884870a92 0x47c3e891af090e 0x404c36182370002) (w 0x47e06287d50fd2 0x4560f08115128d 0x251c06081191cd5 0x85c140854b0836)) (q (w 0x1b0a189c18313ae 0x22f418987d1022a 0x1f54062811f1176 0x3d4c80982370002) (w 0x33c0c540c58306 0x1fa406290e4819f 0x45673587da818b 0x404c062832d235d))))) (q (q (q (q (w 0x1fa487287e90002 0x47e35980c58fae 0x14e429d8ae91de9 0x14ac4b582f88627) (w 0x55459582ad0af6 0x3bac159867d053a 0x250c2438c1d0626 0x404c0628237023e)) (q (w 0x2292062c1830002 0x8dc2c5800105ca 0xcb44a1411f818a 0x439c00080c5023e) (w 0x1efc1be8e008003 0x1ccc39a87251336 0x2ff41c540c586b6 0x3040698114823f))) (q (q (w 0xbec151801e822b 0x55607a81df1dc2 0x63f4800111e9 0x1f420efc31d0fa1) (w 0x3bec0aa41e983d2 0x13642918c4c846f 0x2a14ecf511e0e 0x114420383f915a6)) (q (w 0x242476e42f99db6 0x23ec51287750a1a 0x73a189c5290de2 0x249c573431d858e) (w 0xbec1518f3a865b 0x1940c4433785ee 0xbe66c482f886bf 0x21bec0191299)))) (q (q (q (w 0x262c07e43dd8d6e 0x1abc00040fd8e76 0xbfc6208a8a882b 0x9e44f6905707da) (w 0x60c0f081291f22 0xf745648aaa87db 0x11641f6916688b3 0x16a420a83dd17fe)) (q (w 0x1946b5905687db 0x3e44018827913da 0x60c0f081290182 0x4a42c589788253) (w 0xfb433387d308b2 0xf7420a86650fb6 0xe7492c87d08253 0x230c45e835b072e))) (q (q (w 0xfb6433888d1156 0x18e2142c285071d 0x2d3a11cc239072e 0x2182089cb6d0226) (w 0x2f3c1d64459987e 0x60c46d83970fa2 0x119e1ae8734875b 0x118444c835b073a)) (q (w 0x11ae0da8459075a 0x356c3e885a912f1 0x21ac69180990b0a 0x8446cc8365043a) (w 0x1f243df839d00d2 0x160c39e89cb0dee 0x1c3c3c087750eee 0x1bfc380856d0e82))))))) (q (q (q (q (q (q (w 0x21844368529008e 0x4338818310e6 0x372204cc2dd0b1a 0x2db464e880709d2) (w 0x4b406080e7083e 0x12a411c88d48423 0x16343378211013e 0x360a108c4bb05ba)) (q (w 0x18e211cc3971832 0x1f6c26084250226 0x8e444c82110946 0x19c404c83ad025a) (w 0x30ec01f40998002 0x1d3c1d083cb07a6 0x27840928186807f 0x83c26e84c100da))) (q (q (w 0x9c4299803f0dfe 0x29444c588430ada 0x1cec39e88fb143e 0xd6c1ce87330e72) (w 0x219444588b71162 0xb741f6846b0132 0x4a4357858d0ce2 0x337201fc00107ba)) (q (w 0x10f41718b590ed2 0x236c6ab8951120e 0x473a04cc12d08c2 0x241c22582e3247e) (w 0x22641ad812d1aae 0x6d422c8099178a 0xc0c14240999e96 0x71c2d881328227)))) (q (q (q (w 0x36646cf86c50f16 0x1b40674125824e 0x3c42258c9c819f 0x1a408980cf024a) (w 0x1bdc4cd8a510f7e 0x1dd43bd87770e7a 0x211c294856d0f02 0x1634439886110da)) (q (w 0x17d4171841e819f 0x19c406787d30fd6 0x4a43ee86af0132 0x26601f800107ba) (w 0x3802067cd57120d 0xb8c1738cdd12ea 0xb0c4618851019e 0xfc04c88671156))) (q (q (w 0xa8201fc0010d5e 0x30446240998632 0x3c60768c96819f 0x44e08c817b0ff1) (w 0x107a092c6af0c89 0x11d42308f07019e 0x4b4092835b0a52 0x401f8ebb1fd2)) (q (w 0x33e01f8fe307ba 0x1e0437b836d0315 0x15b2092c775143e 0xd6c294835d0eee) (w 0x3382094cbff195a 0x1f52099c35b08ce 0x33c1ee80010252 0x440a067c7df0fba))))) (q (q (q (q (w 0x3f12067c0cf007e 0x7bc0e7412983ca 0x147a0bdcbb70fa2 0x96c08042119852) (w 0x4062918cbb1e0e 0x1a3416c836f20ad 0x124211cc5bb1e1e 0x78411c428580de)) (q (w 0x1f9423082850fa2 0x27c211cc0010b52 0xc412482a180ca 0x3302018c1e11466) (w 0xf2c20b83f5093a 0x126422088430ada 0x2c3ae8781006e 0xa0411684890aae))) (q (q (w 0x1f9401887d100de 0x141c11c812917fe 0xc606785c707ba 0x1d7426986f71a3d) (w 0x1184364844309b2 0x28d4146851a8473 0x1f94080823900ca 0x7843af83ab0492)) (q (w 0x8e600085b90b16 0x2a3a124c2490b4d 0x28a48bb835b1d9a 0x1f4403780010b1a) (w 0xf7420a80310472 0xa12171c0cf0faa 0x8e43e882e308c2 0x10541ee80cf0b52)))) (q (q (q (w 0xeac2cf42398062 0xa042ab875d0932 0x1f4403787e508c2 0xc411c858b12f2) (w 0x370a018c18d07ba 0x3d0a11cc3931896 0x32ec142c69b0c4e 0xc2c73342e38a46)) (q (w 0x119412c42e78232 0x30c34d87d120a2 0xa6c1e686d10dc2 0xf4060800f0c4e) (w 0xcf40c3833b00ca 0x32ac17182e70312 0xb740c185a90b72 0x1ccc39288fb0976))) (q (q (w 0x1ce452887350f7e 0x1abc44c835b073a 0x16941778692801f 0x13e41da8cd10c7a) (w 0x226429182e30d36 0x46fc142403d8d5e 0xf411c800b1e06 0x1c943df800f0252)) (q (w 0xd6c1ce87330e6a 0x224c0c186af1132 0x14cc321873e801f 0x473c34c8c3b17ea) (w 0x25e43df8a510b52 0xe743e887350e72 0x22641ad803b0bc6 0x3c2c588910d5e)))))) (q (q (q (q (q (w 0xf74018818d1126 0x3e3ea80cf0002 0xc4446d82af0fa1 0x121c62d8101103a) (w 0xc600086af07fe 0xe8c1d284f91de9 0x1f440f0828c807b 0x1f94116806500de)) (q (w 0x121c35b80311dde 0xc6000803d07fe 0x3aa46e280291e3d 0x3014204800b03ca) (w 0x16145da8cf7176e 0x18c45ff82a08053 0x73c53c81ef146a 0x1a345e08fd10546))) (q (q (w 0x9454b40c38b76 0x30c51983c3000a 0x30e35b802903c2 0xa042ab8781041d) (w 0x1bc3f2810188c2 0x1adc3ed80c30fa2 0x1f5400780310002 0x288c78340c3819e)) (q (w 0x3f420f7c7e508c2 0x92c0a18ba91f12 0xa3451a8275152e 0x148c2b181ef00ca) (w 0xc942a641e183c2 0x18c40058fd1139e 0xee40f08b3f091a 0x60c4bc8a330756)))) (q (q (q (w 0x7862dc83a50746 0x9c40f7c2450ad5 0x9ec1128781041e 0x45dc1ad8a8f04fa) (w 0x406211cc06f11b6 0x1bc11c8461084a 0x3344d180948473 0x1e5c399815b0716)) (q (w 0x9ec2c18225187a 0x411c547878704fa 0x236c8bb905106b6 0x8e4291806f119e) (w 0x7843e8806f0202 0x1adc20a80c30792 0x163416e80010052 0x1f5400780310fb6))) (q (q (w 0x6c41f84031819e 0x1e1c3a882bb0b06 0x14cc82387430f52 0x473c34c90590a6a) (w 0x1f243df8a511316 0x1cd439c873b0e4a 0xd6c8a9839d0e66 0x1adc44986af1132)) (q (w 0x3c01480311122 0x4338858d0faa 0x2eb4007c0cf0a0e 0x2561918eca8063) (w 0x148c26c8e3b123d 0x30e2438c9d16da 0x121c35b8bff13e1 0x3360008031019e))))) (q (q (q (q (w 0x376472682f104ed 0x3d402e85870dc6 0x14747358b310ac6 0x121c3578d7301e2) (w 0x1784184410180ca 0x1745ff87eb045e 0x207202ec2370016 0x50c24a80c308c2)) (q (w 0x121c56b82d50182 0x161c6ec82990232 0x3d434491e48187 0x161c72180c31c76) (w 0x1f84066810100ba 0x1adc24380f10d5e 0x3c01887d50002 0x176007918b019e))) (q (q (w 0x6aa061c3ab1369 0x1f448c584870d6e 0xc4007800100ba 0x3e3ef87d9019e) (w 0x148c1684031a2ce 0x4644d280a3193a 0x1a0c3268ef51662 0x38ec4da80c10b2e)) (q (w 0x2942438507163a 0x31c08c8b6c80bb 0x13f466a87f31662 0x121c22c805d09b2) (w 0x464426405d8fa6 0x25c00540cd9662 0x2cc408c80a3193a 0x165c341864d1dea)))) (q (q (q (w 0x121c58e89b50182 0x2db204bce3b0b0a 0x1e0408c873d1756 0x136466a8f511662) (w 0x1f942308cad012e 0x1b6c9084097890e 0x3bd43e382df1662 0x18f43268699023e)) (q (w 0x2c744da85970d06 0x1fda080c35b090e 0x40427e8cd5019a 0x25c44c835b22a6) (w 0x1abc2c286b700ba 0x33c24387d3014a 0x443c0008031001e 0x3b740da4031801e))) (q (q (w 0x2c94269405d8ade 0x9bc27784c8812f 0x50e01c8d62819b 0x356204bc927012d) (w 0x2f9c31d415b8a06 0x295435041ab810e 0x2d3c2b7812d0f02 0x6d600c91488363)) (q (w 0xeac2d241e18fa6 0x11546e08dbc844b 0x249c0bc832c845f 0x153a0bcc3a90762) (w 0x7f46ff4237a106 0x7f64c2807f06c2 0xa941fb842d1ddd 0x9164b7800a8473))))))))) (q (q (q (q (q (q (q (q (w 0x186210fc21f0fa1 0x38bc0ca424b8912 0x22406642599572 0x1f4403f828e8113) (w 0x88e11187d080ff 0x2020f1c1e30fa1 0x974489408184ba 0x8ae11587d084eb)) (q (w 0x1f42039c0730fa1 0x1dc3e8426d84da 0x75e0eb87d080ef 0x1f42110c2210fa1) (w 0x176c3e842778e62 0xa3e55d87d0850b 0x2f9214dcabd0fa1 0x97466542a184ba))) (q (q (w 0xabe12e8d04854b 0x2de215dcd710fa1 0x97457142d184ba 0xb7e12e8b0c85ab) (w 0x384a171c25d1c15 0x3a4c3e842e784ba 0xc0e75a87d085df 0x1f42184cead0fa1)) (q (w 0x3a6c3e8430b9ba2 0xcb679b87d08623 0x1f4219eca8d0fa1 0x32943e8435d9416) (w 0xdb63b987d086c3 0x1f421b7cfd70fa1 0x9745d143939caa 0xeb67ef87d0872f)))) (q (q (q (w 0x1f421d8ceaf0fa1 0x416c3e843c39faa 0xf3612e8f808797 0xe621eec25d181d) (w 0x974329439984ba 0xfc612e87b087db 0x1f421facdb90fa1 0x27ac3e843f792ee)) (q (w 0x105612e8a4c87ff 0x1f4220bd07d0fa1 0x185c3e844259aee 0x10f676187d0885b) (w 0x1f42220c9fb0fa1 0x18543e840ff81fe 0x119e50387d088b3 0x1f42235c65d0fa1))) (q (q (w 0x974540446f9e2a 0x124612e897e88e3 0x1f4224ac6f90fa1 0x69c3e844978ec2) (w 0x127e3c487d0834f 0x1f42251c25d0b59 0x97436f44a99b66 0x12ce4c287d0895b)) (q (w 0x1f42176c2ed0fa1 0x9743dd44b795fe 0x13264f387d08983 0x1f42267c8cb0fa1) (w 0x113c3e844a5894a 0x57e0af87d0889f 0x1c7a120c2410fa1 0x66c3e844e784ba))))) (q (q (q (q (w 0x67612e819c8337 0x1f42205c40b0fa1 0x7543e844e98e2a 0x13ce12e8d2a83ab) (w 0x1f4227cc25d1765 0x9a43e841318262 0x13ee3dc87d084d3 0x1f42280cd210fa1)) (q (w 0x18fc3e845038ba2 0x144e55f87d08a0f 0x1f4228ccce30fa1 0x974102451b8e0e) (w 0x147633a87d0840b 0x1f42290c6e70fa1 0x357c3e845359dbe 0x14ee6d587d08a73))) (q (q (w 0x1f4229ecbf10fa1 0x5b43e8453f8c42 0x150677e87d082db 0x1f422a1c6470fa1) (w 0xe6c3e845459d1e 0x41e08387d08737 0xf1a2a3cdff0fa1 0x111c3e843c784ba)) (q (w 0x11de23b87d0888f 0x157a095c12b0fa1 0x18343e8454f84ba 0x154e12e860e8aa3) (w 0x1f42208c4110fa1 0xa5c3e8455f8bae 0xf7e1ef87d0852f 0x1f4203ec07d0fa1)))) (q (q (q (w 0xcc43e8401f803e 0x13fe12e84fe8663 0xcba010c0210fa1 0x2543e8425d84ba) (w 0xa3614687d0812b 0x1f42054c0a90fa1 0xb643e8432f866e 0x7f60fe87d085b3)) (q (w 0x1f42117c22f0fa1 0x2343e8416f82de 0xcde78787d0811b 0x1f420aac1550fa1) (w 0x643ed446988d2 0x159e03a8f868ac3 0xb4417183d50819 0x32a400087ce87ab))) (q (q (w 0x15fe65487d68aeb 0x160e06b8dfd0321 0x2a121c2430ad9 0x30a414a459199f2) (w 0x2a1ecc40307b2 0x176427c407980f2 0x13e62c28027013e 0xa922cacdcf1af9)) (q (w 0x16141f28ea90402 0xa9603280888403 0x4f21f2c14906b9 0x74411245978bc2) (w 0x167e2428d32844b 0x167c10d82850751 0x12dc00581ab013e 0x335c1ec85fb0a86)))))) (q (q (q (q (q (w 0xf1c8a441ab8b0a 0xb7488286af0356 0x219a10dce790cce 0xa16654885f0062) (w 0x107c43c84471391 0x107e43d8887183e 0x39e433384472291 0x32a420f803f05ba)) (q (w 0x112c16e91050d5e 0x199c3e7821b050a 0xc7c446403f9cf2 0xfc2bf8031117a) (w 0x39e465487cf0436 0x86e27c9148807f 0x86c01f81310fa9 0xb7473c8667007e))) (q (q (w 0xea201fd1050d72 0x816004859f040a 0xe9c10dc6070799 0x3a54158848f039a) (w 0x335c0d582050432 0xa162c286af07b2 0x15921e6c09d007d 0x2c672819101ae)) (q (w 0x32a41e6845904b2 0x39e488285850d5e 0x1ae401f81990cce 0x53410840d7a20a) (w 0x72410d42598812 0xff41d485b909fe 0x1abc165825905a2 0x734518421b8b0a)))) (q (q (q (w 0x3a5424782b1074e 0xf5210cc5850432 0x161410c80070012 0x86c35c83cc8433) (w 0x6414280d70432 0x39e488286af007e 0x441435b866705ba 0x21c66a84d0807f)) (q (w 0x35e0ef83bd0336 0x15920cdc4fd0495 0x8660cc858f0b06 0xa162f183650279) (w 0x28e2158ca3904dd 0xb2e149826f074e 0x9ba168cca90061 0xfa423d43a789fa))) (q (q (w 0x115c87889b10fba 0x14c426c80650362 0xa4c1dd826f0472 0x199c6548031074e) (w 0x1f6c73c857f1a12 0x1f5488282dd0cda 0xc63ea81310f9e 0x1ff411c82c31771)) (q (w 0x199c65483a70526 0x342446191050faa 0x2cc408c8bb88363 0x40427e8cd50ffa) (w 0x6c406780a5090e 0x1f6c0988e791062 0xc41ca88c32326 0x1f5433382dd1952))))) (q (q (q (q (w 0x15fc882803f1a12 0x14c403286e88063 0xa4c1dd88071076 0x3312052c3a70596) (w 0xf4c24e8261185e 0x3d4478385e5124a 0x22645fa8b9f01d6 0x26ac3c087a7014a)) (q (w 0x1f5433388d52226 0xfc88286711a12 0x15fc1408e790b1a 0x33e33687db0062) (w 0x20d411c8d75115d 0xe9c16582931002 0x45640618cc28203 0xc046c183d30a66))) (q (q (w 0x11847a88f0704e2 0xb444488bf50f9e 0x287c528898b0202 0x1ccc39c873b11f6) (w 0x1f6c0678ce112d2 0x1f5433382810cda 0xc42bf91051a12 0x25a2061ce79007e)) (q (w 0x30c46d88cf158e 0xc42bf8d090faa 0x39446140c3807e 0xc406188bd1176) (w 0x15fc68487d5007e 0xc688286b9036a 0xfe47d87330fd9 0x30e54c854706b9)))) (q (q (q (w 0x352a018cd450061 0x27b403e40cf9976 0x2c28582b50606 0xd7454c8ca9026a) (w 0x3960008a4480fb 0xc43e941019952 0xad41348a088263 0x4d600280070a16)) (q (w 0x131203ec10700f9 0x2a6409881b18816 0x21620dac92f0aea 0x24bc0da858b073e) (w 0x9a604987d2836b 0x262c19c856f10cd 0xe34399873b0e4a 0x8340bf829906a6))) (q (q (w 0x27b452c801f0176 0x3ca422b81c11c46 0x12468c84b304f2 0x42d407980df0426) (w 0x2b442e68547051a 0x130c6ae855f098a 0x9a42ba8a990262 0xc4654892f036a)) (q (w 0x9a603e81c0836b 0xe454883e50015 0xb0e1928928856b 0x23f4363840303f1) (w 0x2eb435783f70016 0xb4609881b5003a 0x902180c03904fd 0x3cb434942418a8a))))))) (q (q (q (q (q (q (w 0x13f417d84d31796 0xc0e3ff832501ce 0x2b2c20c83cf0a1d 0x33bc6c1899316fe) (w 0x1f74294812d1b42 0x1ccc39a899b0f7e 0x1fac3eb8ce106b6 0x1f3c01b843b1952)) (q (w 0x36742e48b7e8673 0x236c54585291b42 0xce444088cf1162 0x1f543ef87cf1952) (w 0x3164005824104f2 0x741808bb70d5e 0x6d45d682d10b0e 0x161c18081f90262))) (q (q (w 0x4c4357801d05a2 0x18da168c1b5175a 0x16cc24682f70d0e 0xce600e800b055a) (w 0x7419c858704fd 0x2c47e81f884ff 0x1abc03b827f003a 0xb440da8bad0262)) (q (w 0xb0c134801a84ff 0x32a41fb800b0816 0x70200dc01d0d5e 0x65403e8d3f0606) (w 0xad454c8ca901e6 0x476a03ec01b003a 0x18dc0e0864d0ab2 0x1e7c04380df05e2)))) (q (q (q (w 0x12c1fd835d1632 0x11141ff824100ae 0x1f4363836d0012 0xad400d8587176e) (w 0x2a64098801d0d5e 0x6d46548bad04fe 0x12e0628ce08037 0x1f62c58e190319)) (q (w 0x155453c831905b1 0x130c04a8ad1216a 0x38940768cea818b 0x742808e190016) (w 0x364405442698986 0x28f423480c88153 0x73c11190b904f2 0x1f3c0328d5d0986))) (q (q (w 0x1f5413487db0152 0xb6417f83250632 0x25400e80c500ee 0x2a60da801b0262) (w 0x1f2064c221052d 0x6c09884c30152 0x42d406485cc80fb 0x742618ad1018a)) (q (w 0x6c03e8a990262 0xe8c066407d836a 0x1fc456e40a98526 0xab424682c3041a) (w 0x7401c800b1952 0x21cc02388648193 0x96c2fb42699952 0x40c082811302fe))))) (q (q (q (q (w 0x1f3c711862d0d06 0x73c58c8f5908de 0x1534192820d0546 0x84c11084a50092) (w 0x173414680c1010e 0x32a42628ad1216a 0x3240b787db04d2 0x4c435784c30356)) (q (w 0x40e0da807d0036 0xbfc060803f0315 0xcf4156820d0416 0x9a408180650f9e) (w 0x3240b787db1aba 0x6d403e86af0356 0x5fa01fc01b0262 0x388c0e080bb1632))) (q (q (w 0x34640248a5913da 0x42d42e6828d0966 0xf7c2af85470f3e 0x1abc0d5803f1532) (w 0x6c03e81310986 0x65200dcca9036a 0x3d4c10c803f8816 0x1f4c0cc8ca900fb)) (q (w 0xffa064c0310036 0x640cc81fd088a 0x32a40648f530207 0x66403e40c98036) (w 0x4162a384b280fb 0x130c03e809d0432 0x6c0cc87d30192 0x1ae400dc0311952)))) (q (q (q (w 0x1ae4072407d8aea 0x3432064c01b1952 0xc72072c01b0d72 0x3be40558afd03fe) (w 0x1ae421e800b06c2 0xd7476080e505f2 0x840648a990816 0x32600d8ca90262)) (q (w 0x298a01fca99007d 0x316400541139e8a 0x2c76d8cf28357 0x1f405085f901e6) (w 0x6c09881e901ca 0x2a640d840a18192 0x4c4050807d0193 0x6c62c5839e81cb))) (q (q (w 0x151c68c857d0965 0x1f454c879f0b9a 0x6c09884c301ca 0x2a64082401b8142) (w 0x6c35b810080fb 0x6c35b8d0c8143 0x73c67a824081cb 0x44a080c01b0882)) (q (w 0x12140c041058356 0xb1c4bd849e8227 0x2c1b080ab1df2 0x102c216835d026a) (w 0x41c0e041359532 0x2a640798ea7032a 0x41400481010ae2 0x7a42c386bd056a)))))) (q (q (q (q (q (w 0x2a6400d8ca9026a 0x28609880e50142 0x324654800112c5 0x1502064c0a10262) (w 0x3242e68ca90002 0x39605081310986 0x394196861d04ed 0x162c3d18e191926)) (q (w 0x284261801b0192 0x32600d86b70262 0x2792072c1350f9d 0x4072808d02de) (w 0x4c400d80c91952 0x15ac4a341018142 0x2e439d85231316 0x42a4794807f071e))) (q (q (w 0x12cc06f8279154e 0x7c2e68c130092 0x30c85a828d08a2 0x40454c879f0a8e) (w 0x4072808d02de 0xbfc2618d5d1952 0x6c05080c90a7e 0x12600d86b70262)) (q (w 0xfe0cc803f1489 0x1f4c01f81030f9d 0x32a400080310092 0x130c03e8574807f) (w 0x32a4000803f01ca 0x1243e981990036 0x6c35b80c90062 0x3a415682de8003)))) (q (q (q (w 0xfe2b3800b0037 0x12140058aad177d 0x16ac75f8c07010e 0x9743618d4904a6) (w 0x171c0008ca90b0a 0x4c48098575125e 0x23bc2ce89fc8093 0x2c236814922de)) (q (w 0xfc401c84031522 0x15d44978ccf0002 0x18c79c80b280fb 0x174c0e08afd0666) (w 0x76c0c88d390216 0x27f405680ab154e 0x2d5c2538b130d4e 0x32a41dd826f01e6))) (q (q (w 0x1f42ba892f0d62 0x412e844c80c7 0x18c452407d925e 0x126024813100fa) (w 0x12040558e071ac1 0xb9426b86a7015a 0x9bc0798eb918c6 0x1242c588a50776)) (q (w 0x18e2ba8131125e 0x31645898a6f1221 0x76c56e407d81e6 0xab460b848d1df2) (w 0x18c03e894280ff 0x24bc2ba80490262 0x18e7b482448093 0x1f6c13784ed0561))))) (q (q (q (q (w 0x15d4497865b0cbe 0x18c2b440498092 0x1fa2031c199126e 0x198c43e40498092) (w 0x122050cca9011b 0x14a402540b38d5e 0x198c14088ad119a 0x42c483f108ea)) (q (w 0x2e633188328097 0x2cc05c804b1079 0x3c12025c7d50142 0x101c69a8ab112b2) (w 0x84c18687d68143 0x96c2b18cfb0bba 0x44c4778119027e 0x1f9400582ad091a))) (q (q (w 0x32a401c8403052a 0x2e6024801d0002 0x2e43ee81330fd5 0x15fc3ef80010502) (w 0x12c05981310faa 0x2e82025c7cf0fca 0xe414a89210102 0x22413a86a88173)) (q (w 0x40c680b90526 0x12c0248131003a 0xa54255818c8173 0x124098801d0806) (w 0x5f412d40c38096 0x1a9c060897d06a6 0x2040df8009009a 0xfe469c84ab0862)))) (q (q (q (w 0x2241dd80650526 0xa0433287db074e 0x4c400e80011952 0x30c05c804b0092) (w 0xa943ed40898afe 0x22c41ad81a50b7a 0x12404488bd11b6 0x15fc06180b90096)) (q (w 0x42467740898faa 0x20bc41d82810522 0x1f5404488371062 0x405c80c30afe) (w 0x2e2c60240898096 0x2ed466b8bb7040a 0x12c04480b98b0a 0x124098801d0002))) (q (q (w 0x32a47a980490d72 0xba025c0490d72 0x15fc0598ff30cc6 0xbe3f2804b0002) (w 0x124098801d0601 0x226017804b0b0e 0x1194231899b0a1d 0xdc09687331326)) (q (w 0x22bc670835b1b06 0x22ec46a800b22b2 0xedc21580008187 0x7e462c80c3042e) (w 0x421d82810166 0x15fc3ea8049003a 0x4c4025802f0112 0xa12017c7cf0fca)))))))) (q (q (q (q (q (q (w 0x240404089857a 0x62c06081430d4e 0x194214871b0db2 0x1f6c70c80cd03a2) (w 0x742c5866519ae 0xbc2bf80010092 0x206a040c1310096 0x1a6c29185371a96)) (q (w 0xd6c67087350f7e 0x1f7a064c8bb11aa 0x18f406487eb0076 0x2c156848d0c6e) (w 0xa04024801d0072 0xec8f540c98002 0x85c1db8433019b 0x12400e843b0186))) (q (q (w 0x2cc06480010502 0x12c2bf80810faa 0xf1445d40c38262 0x2884141874681cb) (w 0x1b440e385270a4a 0x42441aa83571712 0x37c445b806b00ce 0xedc0668d9d0836)) (q (w 0x195c3ed80e5042e 0x2cc06480c30116 0x12c09882810faa 0x2042bf802f0002) (w 0x1abc41d402f8fca 0x20dc41888350076 0x32a401788271052 0xbe000804b0092)))) (q (q (q (w 0x27401786b90091 0x122017c0490d72 0xa9a017c02f0d6e 0x13bc4ac404b8916) (w 0x18c402985dd09a6 0x2efc20380750142 0x17e4079800b05be 0x4c400e803f003a)) (q (w 0x1245d6802f0002 0xec357885c807f 0x211c428885710aa 0x40188ca91092) (w 0x6e2029c03f0092 0x259443284050a52 0x19a403a80390fb6 0x21a443388730016))) (q (q (w 0x7401780011952 0xfc02980b30092 0x16c646881c8103 0x1ef4453902d071a) (w 0x1bb44c587250e66 0xa643408a530676 0xb7c08c8137080a 0x1d42bf80f312ca)) (q (w 0x2040058039005e 0x14c00e803f0166 0x16e65480010092 0x19a41ad8d79075d) (w 0x39cc3a991cb1136 0x2c01c805b0fb6 0x12400e80010102 0x15fc01f80530166))))) (q (q (q (q (w 0x2eb4029801d0036 0x6e01780490002 0x2b40e882ff11cd 0x17c0328ecd13fa) (w 0x3cc054814316ae 0x32a433287db0776 0x74017801b0002 0x7405c80490262)) (q (w 0x6c02480010262 0x14e0798b56807f 0x12f426d83f30a11 0x360c677846508c6) (w 0x266c01d88af22b2 0x1f543f58ce10e66 0xdc000843b0502 0x30da02dc7db0072))) (q (q (w 0x136c0f982c1083a 0x7145bf8993079e 0x2b1c6c18cef11e2 0x45dc467852906b6) (w 0x16c43688b111b6 0x199401c80010062 0xf447a4405b8fb6 0x28dc732852f0a5a)) (q (w 0x85c1ad88f116fe 0x22ec45588c30502 0x16c43388bd072a 0x1d401c80a90afe) (w 0xbc33880b30016 0x401f801b0b1a 0x16e0248131003a 0x199460b832500fd)))) (q (q (q (w 0x12465485730fb6 0x3b940564075805e 0x1f603e80530b16 0x85c889894b1db9) (w 0x24944c582610e6e 0x74449c87330e76 0x305c77c82ff064a 0x15fc3ea80750cca)) (q (w 0x1f6c05987e50002 0xfc098805b00fa 0x1d6024802f0036 0x19941ad8209182d) (w 0x21ec45d88c30502 0x1f43ed807510ce 0x4c402d87e50166 0x32a400d858d007e))) (q (q (w 0xbc02480010062 0x12435c80490d6e 0x1f4c35c80628003 0x12401780010062) (w 0x3c3e740019952 0x15fc65481310002 0x9941128442801f 0xbe0218d468037)) (q (w 0x13641d586c91d79 0x19426984d70fca 0x3cc26184c513fa 0x4c44a18001125e) (w 0x116403c403f801e 0xb3417f85f5115a 0x1abc466858901e6 0xbfc056816c8087)))))) (q (q (w 0x1cf43408cdd0232 0x13647a887811316 0x21a4466835b0086 0x2b5c2668ebb0cc6) (w 0x1abc04a857f0002 0x3c0798337007e 0x360c4db40438262 0x1b2413c88611132)) (q (w 0x88c26c83ab2172 0x73c05f84d309ae 0xcc466689fd00ca 0x402184c3018a) (w 0xfc35780950afe 0x4c400780f3066e 0x10e0c6800117fe 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1695930),(1,995415378846400626),(6,2031649),(7,123157785853984),(8,747804643539490373091471999016),(9,1044962120432017454),(12,1761313),(13,6775072593529606585026371066912782),(14,136903090692231),(15,833264898251276334),(16,1058469619772219438),(19,1058472920454586482),(20,9187537021628080119922),(22,118210050646062),(23,18777536193268218797529601841205346335),(24,1523767),(25,105563720744993),(26,2072758),(28,14698537099),(29,309519165923789298674753200160),(30,9187519000632232583282),(31,614090803299704571881446555680),(33,4868360204401573635667282698289184),(35,58034269075629479643529248),(37,1121514516863148146),(41,8523364151436311453855),(44,1121499123834839191),(46,871582331249792817666055667744),(47,8043748798918967836787),(52,10551947481160811274251),(56,7140002459411986941418864359735375),(57,87420772114478),(59,113809051181102),(61,1884385),(62,616564870247930982491917377683),(65,113260302065807),(66,15827815375333176762400),(67,14161666199),(68,61147023404446352143336132103339712560),(70,126456723038272),(72,41875712499088807383002105371813822578),(73,74962256311735307723489326),(75,8523382168583398432918),(76,1121514516997644435),(77,102816619053134),(79,1058472920454709362),(82,41875732759209444812566014132010541104),(83,1135039063399415997),(84,1121523315238363278),(86,116010826260627),(87,7932942212246935855218),(88,623989487689375270816709279792),(90,1360118426701742121),(91,10604478497),(94,123323420671523352985853984),(95,1040451924875534483),(101,963870386419859479),(103,986398280094212210),(104,1842040971433844776),(106,9335038892432046751883),(107,9187464955237143470126),(109,1121523314097201198),(117,68457675951880885720917222854052151328),(120,8486470661088258187378),(124,792727004046802990),(125,136902083854369),(126,11843944725587562201120),(127,71031291808886434852552750),(131,716158662482157614),(134,15237492543926395592746),(135,968390482211733654),(136,76171182131349937166835826),(138,8080367521303252688919),(139,75263159303789047847223432),(141,1841989291971141638),(142,309519165923789313519502458912),(143,37783211994006760236449824),(144,126458535764150),(145,9150566931048664883227),(146,874050957662197947152369704974),(148,1044962121572868231),(149,6899838974626769027118),(151,972895731307823218),(152,1523894),(158,7464223873909382567510261274902572),(160,1058448727105191982),(170,7932924188501302198318),(172,846779546564911218),(173,74962071826276326110314610),(174,9187518983037898793074),(175,8080525187430506258478),(176,343044505901186507170323757452610307833870),(177,37721205541689645991482902957818904590),(178,9150593986731289845789),(179,8855495628299160141870),(185,279803768724178326555627741209),(186,100065758928919),(187,1121520566727778418),(188,968390482010407065),(189,41376907165037532969236521997139066926),(198,1753203),(199,64986662715332832934453383),(205,1121516718168154259),(206,76473192153242926383783983),(207,3579078221848289452046),(208,9150449838560012861473),(209,29319661219454987001913369),(211,7932924208294592069678),(212,871582331471207838678326116464),(214,1121499123901980838),(216,614090803668842154377303973934),(219,9335110950026084720754),(221,9298240006267967332491),(226,18943669410322057190275958781503733807),(234,8670811988390463815726),(235,127004935774254),(236,842273747042017394),(239,968387729405567022),(240,1490977),(241,127004801294382),(243,1058472921126355058),(245,71032878246906565814698030),(246,1121499123834855559),(247,32154429949899618616473267434784763488225103962126),(248,131955757572208),(251,576914214040456032428866527264),(256,614090803705735640322612805679),(259,279807093454649707523289243680),(262,1040432681274720302),(263,1069686582993754852333218693134),(264,76171182131347190535766170),(266,100057638707223),(269,41377089729012024955755890010665926703),(271,72544220187044318847164462),(272,95119232557102),(276,12986944724889504055321),(277,102815813951534),(278,542281209981927381692559122446),(279,69520872489714884996612142),(281,5111746643766533032005462230925468),(282,136353804714048),(283,596758131408097923638817374322),(284,8523382168583600185458),(285,100065759387672),(289,479164762186153260492173425954497633689626),(291,20605326087138375573040540156894117916),(292,571996610391704227035112325235),(293,986407080079597715),(295,833266547921461383),(298,9298167922280885215325),(300,76171182131347190535413899),(301,1135012671697158205),(303,874005314993922238866702680079),(304,11142342363015744405542),(309,1974486),(310,94019452526638),(311,127008090284239),(312,12987070831176561827872),(313,19647110820264355939172366),(323,1581239),(324,72544146400065821831536775),(325,4543799551110257259754182165364767),(326,579425761341856577560853463086),(327,103915459821614),(329,1121523315238363340),(333,93469830922286),(334,7139990078500473355283763900833824),(335,39881180549390833732995647108125417504),(336,851278747340455983),(337,100617462112370),(341,102816619585650),(343,69520134538887692943245359),(344,8523364152535822884978),(345,990912328974418034),(347,1010265462141119302712112185369),(348,856725237389661394958237040666),(349,68613440138141325228826670),(351,1058470170803527726),(354,58488567355921001171205125268318715929),(355,115461137539186),(356,8338914727844826472562),(357,9187518998432672112754),(358,616564265231618840321659682931),(362,569508639874070957905364803631),(365,75264635128894884081279129),(369,8523413684433464639535),(370,8523413695980551921847),(371,569508639874070957905968783407),(372,19647073926784454924361742),(373,1008911880251736097),(374,1062978719843835950),(375,846779546095403054),(387,8855256894083166642233),(388,101716235460654),(389,71032730812578761746235438),(392,824256598612434990),(393,710642567847198789508945674266),(394,1008911880251703329),(397,96722330575259264895811616),(399,34155069282441135797829663),(403,1121496924475826326),(404,14020088509750529499165),(405,8671010155020405497970),(406,96768164454446),(407,6789226072424991047726),(415,1121523315909517519),(420,136355548913776),(431,1288108110657085466),(436,5030488226035647576346263380418592),(437,1013410532143898771),(439,8523364137141049483310),(443,96767426256942),(445,968375087236645023),(446,16644882465),(447,8338910223695779127410),(448,11807051150018298118176),(451,1837521980254421017),(452,58030653166981421912473614),(456,824258247879999602),(457,71032472544640482080079918),(458,9298240005718076661856),(459,8486331036855090610223),(460,69520134534365949092315183),(461,6936818029516498550830),(462,96722588789153246367678496),(464,216059672625224),(467,1121523315238363289),(470,846779545893888046),(471,309519165923766780676683456544),(472,842274846687969326),(481,8080516174183534911534),(483,71032915266509249379713071),(485,9150666051479267631150),(491,127008157278374),(492,9298240006267967594703),(494,1053936882281472047),(496,34155954793723862473629710),(497,41210936224587150240700897138117329011),(502,8486470650642897723439),(503,86441110935733452277014553),(506,932356186828791854),(512,846779546632380530),(514,9298023791699646570557),(519,130305953980587),(520,8006855318471955243054),(521,8486470648442263855218),(522,69823399006943233356906543),(523,7932924197848426307630),(529,6936818031165765992494),(530,1085496713215565870),(535,4685689749835030899639020742246426),(538,41210936202296669909881335473833893920),(539,9298240006267967209613),(548,71334740857013389673750668),(551,8080516178031087247406),(563,842260551560159278),(565,6936818037214422122542),(567,1121523315976249390),(568,8633918497493259206703),(569,131956429430990),(570,131956831314032),(571,72846451511323793389076526),(575,942113),(577,120410819158130),(579,120410953375858),(582,120410684416114),(584,70729060223369592003510319),(585,16643940385),(586,8523368657782637125678),(587,1044962121572474926),(588,12322785372643577421855),(589,9298086840439994327101),(592,4612122915974116999197),(593,8486470661088258187311),(596,1058449279075696686),(598,76473192009125537338515503),(599,7708211984171665776226566818062434),(600,1121499123834757255),(602,106690101873919229694304270),(603,1058470171138678830),(604,279803768576604364068803043350),(608,8634062628076712517679),(609,127005875298350),(610,1040432129304018990),(611,1121499123834781831),(612,1040445324785672238),(615,986391134677852206),(623,842273745229897842),(625,1117015863091470423),(626,8080516178031825715357),(627,7674777888648294653999),(628,932338592495321134),(632,968391028141899890),(633,69823804979453883109933103),(637,70729023383936185790447662),(641,8486434621845811585070),(643,842260551627268142),(645,100616522227758),(648,71031291813405979613388946),(649,720663362090917934),(652,8523220006007638736942),(653,9298240006267967332398),(654,842273746303639598),(656,932341891030114350),(661,70730241089731879131857010),(666,968361341394935854),(668,8523238035799512604718),(669,8523238035801391841326),(670,9334894775041994407982),(675,8633913987296629211182),(677,14508844018487257410486286),(679,66196621651694781310591023),(680,5111721875293159824528658563309614),(681,7600882804521855770671),(683,130868618266211813188427790),(685,1974454),(686,1135030266232520860),(687,8523220008206661992494),(688,704545),(690,123158188458017),(692,123158188490785),(698,16644522142),(699,124836680667673518697349151),(700,6936818045460558168178),(701,1098996516981465202),(703,64),(706,129208120270962),(708,15436898419),(709,15705333875),(711,87420973473838),(712,932325396812218414),(713,542281211494560396289652293646),(714,581901642269121693334019063922),(715,7464513553994379998260925821222956),(735,6125540257300004097690147737665578),(736,1072111387911702669827462397966),(746,1139531114798792861),(748,8671010164365583343730),(755,8855491084563197567006),(756,1058448728715944075),(758,15348200029416728420384),(759,1058448728715903022),(765,9187537021624724111406),(766,134150553231474),(768,626465971271593633750669525106),(770,1080994218401956011),(773,129206643695786),(788,1139547610090717298),(789,968374537145335943),(790,134705409581170),(792,124808731189362),(793,74962256262174271748923560),(794,134155586650226),(795,134154512908402),(797,124258908258418),(804,1040449723704696946),(805,1085496717980688557),(806,136905641074802),(807,136905640812658),(808,1139534964968824946),(810,76473708738656327737770163),(828,1139531116342124698),(830,1053963273782313099),(832,1059731987518848873676346228762),(833,616567892599378012461369319538),(847,9335110974215608688754),(849,136355885252797),(851,69823509831548701609443443),(853,7932942225441410867314),(868,34155733468823776454246414),(869,14206428078128464511811598),(871,222652312666118),(872,224851335921670),(878,96718677764131256539545629),(881,70730241089747271422132338),(884,2398324453952106733582),(885,3416349),(890,128105185640615),(891,3547423),(894,118761685377159),(896,15053083658781287170102),(898,990912328102273183),(901,3350823),(907,986394433817034909),(908,3481903),(910,34155991687194967395319822),(912,9298167939323516395550),(914,3383611),(926,3547457),(933,1058470170803527819),(940,3481935),(941,1121496924475957398),(949,6789226065277897228334),(950,842273745968218226),(951,3514715),(956,10588994101595125514272),(958,3023201),(959,9150638968849547518027),(961,968374537145081902),(962,55617339931267281823285362),(967,1558330689396105298),(968,2973999),(969,792727003308638254),(973,1843414),(975,93469629595694),(976,1116998272919207993),(977,1044962122311065646),(981,8670956105778502656114),(982,1058448727910498350),(983,103915929870504),(991,3416445),(993,1040450275608043655),(996,3383659),(1023,1121514516997619865),(1030,896319142465953906),(1033,8302021239695461113970),(1036,9187464955233519591538),(1045,12987485171139580911648),(1055,2535581004225146087821917471105046),(1056,1008911880117485601),(1068,16644489331),(1089,117660630016064),(1095,8523368657783106977930),(1098,8523224525001301680266),(1103,15436791923),(1106,16644751475),(1107,792357796324418850233786949664),(1113,34155991687204313848209440),(1123,2292152473388800892537029227970585),(1128,8855446079355061403737),(1131,940906974040123966614305194044),(1134,100615582834826),(1138,4543794599350173914218779511013512),(1140,37782289539703984942719001),(1141,8523224525001234464906),(1144,19647258394225192691089440),(1147,16644882614),(1148,16980426934),(1149,3383583),(1151,8523382168580378509426),(1158,19647258394216945615585302),(1166,1058473471284658290),(1167,8634067138824708964486),(1168,139103053766856),(1170,3383599),(1175,2031846),(1178,458071970269077539887304269856),(1180,11806425149669892284448),(1185,2031830),(1186,136355549724784),(1187,136354475982944),(1190,16644882646),(1194,16644751542),(1199,1044962120431624238),(1200,842271545871089778),(1202,968374535870169230),(1203,1117015867454496920),(1205,1135043461982617785),(1208,10551974489564368805902),(1209,1139531115805499549),(1213,100616656707630),(1214,19647258394216945615552526),(1216,9298240006267967348906),(1219,128657223237738),(1221,3514721),(1225,309520072249192106574746091552),(1228,102814874558598),(1229,3383643),(1230,75262532168530987465097330),(1231,534855082268526168386226962446),(1235,8523364138790316728434),(1236,29319845686888028321480733),(1241,6936818045460960821362),(1242,986407080079966322),(1244,34154552733070276633559054),(1246,130870832168244530724995101),(1247,120407194820742),(1248,23878683261842879380979743),(1251,136353267761230),(1252,117660630564928),(1253,3547439),(1254,138552827887740),(1257,279798327561762288056119066655),(1258,106390084321065885076414496),(1259,8265069173412978876431),(1262,87420772081710),(1263,463044586721198944640872071222),(1265,136353804664890),(1266,136353804435486),(1270,131954281717937),(1271,103366643826827),(1273,121510397894811),(1275,1589806406616612896),(1276,986391133402873998),(1280,102815008776326),(1286,136352327688256),(1287,136352328237120),(1288,136354475720800),(1291,1139547610090455154),(1292,1062978720179241074),(1293,19647258394225192422604814),(1295,3383631),(1298,3416411),(1299,1058472920119394418),(1301,23879015370789649801011222),(1302,121508719665298),(1304,623994324019996184319509495980),(1307,34156139261156903793066016),(1309,8486340029205837258813),(1310,19647110820264355939139598),(1311,96767157788718),(1313,14508844000472858901004302),(1314,136354878177310),(1316,136351724069015),(1317,842274297670262931),(1319,765690009562390577),(1320,3481969),(1321,1135030266030686301),(1324,131956429463761),(1325,76169078846690581281251389),(1327,19647110820272602746191886),(1329,8634058125027579117706),(1333,8634062630277010899082),(1338,118208171532426),(1339,102816753819802),(1340,98967926169768),(1341,19647258443769736931311642),(1345,1135043461982617789),(1346,19647258430245742634549270),(1347,105563720712225),(1352,100615985488010),(1353,111225787599529898595065903),(1357,8265136746105329164440),(1362,111611907031174),(1364,76171477238713925323776114),(1365,5111761499046967536049118888984608),(1366,129207784136843),(1368,129207784038539),(1369,986406529451647123),(1370,990912328974688403),(1372,127008760848519),(1377,1058448726903808046),(1378,74962256293718160435232903),(1382,9298276030114096889970),(1384,1040432130646196270),(1386,8486470663288824971407),(1387,8486470663288824971398),(1391,986406529451376754),(1392,13577366650333239574576),(1398,118211594215559),(1404,9150666051479267647654),(1409,136354878455872),(1415,842273746773524594),(1416,842273747041992818),(1418,977398780709625990),(1419,29319845722916825407553568),(1421,101716906573991),(1422,986407080079573106),(1423,1139539913039519898),(1424,124259646742642),(1425,1017933926604423282),(1432,120410617782426),(1434,1017928977057505394),(1440,11806479192865420607517),(1441,986391685037965471),(1442,8265006121920630620221),(1444,71333560175304735051579531),(1445,1017931725836279922),(1447,29319698112917294823981070),(1449,123153624793184),(1452,12765709902292852490266),(1456,114363102093451),(1457,36574175444396339576037408),(1458,29319845736440270149648410),(1460,1099002566443196530),(1464,8670811988389457387634),(1469,100616656593031),(1481,118761685926023),(1482,279803768576604373966018437152),(1483,968389382498762887),(1487,111225344855148633803726895),(1491,10551929453568162258970),(1492,136901614297260),(1494,1884275),(1498,1121523315976364201),(1499,1121520564311597170),(1502,71032952232058840738758770),(1503,932332544376094859),(1505,9334894775043940892811),(1506,9298140911124588765262),(1507,1058449279075737739),(1510,1121511768218574962),(1511,8855364983772758269967),(1513,1058466873409683661),(1514,76171477202669177802334240),(1515,747675611052908593),(1517,986403780672577675),(1526,827009236169709322316370542671),(1527,96718234826095207838384153),(1529,124259109585010),(1530,7464550728467797728579036809797680),(1533,8634058125577939419334),(1535,131956429406289),(1536,8634098644228005576842),(1538,1058470170803470504),(1539,9003029041347177382002),(1540,91282754745906970233266218),(1542,1121524412870746278),(1544,1032495794575179479632694444058),(1547,828762947421626482),(1549,6899906535768945041547),(1550,1040449725516931207),(1551,8855365002463449587776),(1552,309519165923766794971811274812),(1553,1491031),(1554,309519165923766780675810918429),(1558,792357796324581029851909455904),(1560,824242854582960266),(1568,34155991687204313848217632),(1571,29319845722916825340444701),(1572,8855365002462174257199),(1574,8670960626972531286130),(1575,827042477460455760500823244872),(1576,9150296712868308394014),(1579,74961333740315296645193758),(1581,75264155662188648540119154),(1582,14020088509751939129436),(1587,1121523315976626377),(1591,972895730301067417),(1592,1139534962686836850),(1595,1581171),(1597,64685132308770368613965938),(1598,8523287577596651708530),(1599,13577312604387119996975),(1602,1121523313090437255),(1603,1058466873409265803),(1604,1058466873409495179),(1609,127008761258150),(1610,8154429267762761384050),(1611,8486470661086043594866),(1612,1098993770350174322),(1614,29319845686869884500394006),(1616,1058449279075721355),(1617,118207768879242),(1620,193),(1624,842274297670320242),(1625,534854176828936409132123234440),(1626,139100906021032),(1627,968361341193699466),(1630,1040450275608092807),(1633,6774587278111916776881606179225670),(1635,36271648864107700828045352),(1638,6863013045421294633075),(1639,8523233532200489115763),(1640,1121523315238314134),(1641,1085496717980852429),(1642,136903762043084),(1644,1040450275608289415),(1645,12987070831177098764368),(1648,11806479192865622065184),(1651,842273746773524627),(1652,85221950218374),(1654,842273747645841542),(1655,309514329630174497402702397472),(1659,1017933924591100018),(1660,113809051148334),(1663,846779546565034098),(1665,1121511768487010418),(1667,1044962122311327951),(1670,16644882547),(1672,1121530463204868153),(1675,1098981675721973874),(1679,1288112508703596558),(1682,10551929453568162258958),(1684,120409073868934),(1686,121510599155912),(1690,1121520566459342962),(1691,986399381619105906),(1695,8634058129426230091926),(1696,842266599142613106),(1702,1974392),(1703,981904029939548275),(1705,1040449725315375251),(1709,34155991763780352463994912),(1710,1499200),(1716,824246703410585742),(1721,9187514494833447780466),(1725,1116992773347090489),(1727,532377691032703401500782886926),(1729,309514329630138468605683433504),(1735,4464548965583463874585),(1737,103916399558813),(1750,102816485294234),(1751,1139531114798727325),(1757,981904030141407378),(1762,1058472919313989746),(1771,1121520564580032626),(1772,1017933926738837618),(1773,1117016964952383602),(1774,103366643761299),(1775,10551947455322220896270),(1776,1040448076048335047),(1777,10403111055),(1778,1945599024791339022),(1779,1139531116342476954),(1781,16980295862),(1782,972895730300936330),(1785,69521167673662054769836182),(1786,9298023808193931911324),(1793,1017933926738862194),(1794,1585386372356243488),(1798,9150296712870456139806),(1799,9335174021861613166706),(1800,1135039063399309484),(1803,129206173646957),(1804,1040455773166624934),(1808,164380478373928),(1811,75263971167721363864731762),(1813,76171182131347188388020378),(1815,127008760782983),(1817,9298276030114432434290),(1820,1139531115805270173),(1821,986407080079450226),(1824,824246153319137418),(1825,1099002568590942322),(1826,842274297670066290),(1827,1058472370967634059),(1828,846779546565165170),(1829,623996741834566266351730892914),(1830,986406527370879090),(1831,129207784546474),(1832,86866720579599),(1833,113260301246479),(1835,126456723587136),(1836,126457663111246),(1837,131956831862896),(1838,126458871070816),(1839,8670816494190054449266),(1840,15436791990),(1841,1049459124130234482),(1844,12987070831177165439005),(1845,986406526230118514),(1847,119861130215514),(1850,126456052301854),(1851,138553901629564),(1852,1884215),(1853,12322934001327489499150),(1854,126457662333006),(1855,1139534963089514610),(1857,7600923336362504347663),(1858,17531121683048928624328710),(1859,986391134678106271),(1860,9298176929482153582706),(1861,8670956105778502721650),(1862,1017933924859535474),(1866,8338910223695174844530),(1867,57128054056024804384047118),(1870,990912327095312498),(1872,8523413693231168536710),(1873,109412682375302),(1874,127007083249801),(1875,968374537346556018),(1877,102816753819818),(1883,1139539913509134509),(1884,74962256293718162583183475),(1885,126457662562382),(1886,136353267212366),(1891,102815948431406),(1894,131954280636463),(1895,9150566928848098377817),(1899,12322906976431257542670),(1902,12987070831177367224352),(1905,76171477238698530349047922),(1907,124255217016946),(1908,986391685037899935),(1910,127008760971369),(1915,1032495794575179479080858001434),(1917,986406525491798130),(1919,9150566911256583331915),(1922,129758144512139),(1923,12987016787981905813536),(1926,10994750418568285085706),(1928,131957033476281),(1929,9187523502030688821363),(1934,2535581007247682051848164851703840),(1936,981901830581215370),(1940,1117015867252736089),(1946,8634085116382599127127),(1956,36271648864107700828045351),(1957,8855364996965891448886),(1959,7600878300365559554063),(1960,12987016787981637378080),(1961,123158188507169),(1964,1049437680767713326),(1965,1058466322848104590),(1971,990912328102273181),(1972,824246703410618515),(1979,968376736571383955),(1983,824246703410593945),(1991,8043492070650799120522),(1998,968375087236792473),(2000,279803768576604378913216659487),(2008,1058466323049701515),(2009,6899906535768945041562),(2010,6899906541816393212058),(2025,968375087236694151),(2028,13614206068893428342816),(2030,8633760842366491402264),(2041,128658296430698),(2045,126456052252696),(2046,126458468417626),(2047,15436529779),(2049,136354475171936),(2056,117661569540174),(2057,2031731),(2060,279803768724178316658479456278),(2062,1139539913039011979),(2070,11806425149670160719904),(2073,1621361843598065703),(2075,23878056036510077672480790),(2092,111234162421339913628229664),(2100,9298023790046486437952),(2102,15053002578592818323462),(2109,8892389113697330872488),(2131,131954281685039),(2135,824246153520562329),(2137,129205167022126),(2140,96768433111086),(2142,842268248410013742),(2143,85770296107069),(2149,131955220553809),(2152,102816485367922),(2154,842267148361449518),(2156,100065759207481),(2157,10551893420373096783894),(2159,9335110971468507898056),(2160,1040455772226789511),(2163,2031798),(2165,279807093454708262015361998880),(2173,9298239962829606625341),(2174,8855419025868774957083),(2176,279803768724178326555694850080),(2177,1884342),(2178,2031671),(2180,1585388571379499040),(2182,9150639005135377129515),(2183,1753270),(2185,9298212957725321977899),(2187,85766269542459),(2196,981871590655615111),(2197,37782510950181813489213480),(2199,113261912186958),(2204,23878388113937700028153887),(2210,136354073067610),(2212,1753143),(2213,1445706064028385354),(2222,1040430481513177223),(2225,1013397337870090382),(2227,1491059),(2228,11585361481450796834863),(2234,86871888371745),(2236,623994323982922476310088769550),(2237,138555109589116),(2238,911200039874571547719789625392),(2245,1884374),(2246,1657456620173131824),(2247,131953610063959),(2249,123157516910679),(2250,136354073329754),(2255,136355549462640),(2262,136353804828750),(2271,9298086840441269624910),(2272,9298239962829606887517),(2273,9298122867041077305433),(2277,138553901891708),(2278,9298240005716868702286),(2290,69521167673662056447795350),(2291,8670987646369057202315),(2294,8080642294216769265798),(2295,7932924208843878195342),(2297,13577312604388730609711),(2308,13356005721448724906026),(2313,932332544376094855),(2317,69291121041790809157195973726378098714),(2328,128658296979562)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2572665 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e8c124869109a5 0x3cc5d684c306de 0x162c01f8131001e 0x1f7c3f2818d0086) (w 0x2c80e8964807f 0x479a021c0bf137e 0x3334005805f0b3a 0x126667804301e6)) (q (w 0x154c41081651351 0x21c400080430092 0xfc65486c3199e 0xbf2021c00f0262) (w 0x7440328ccd23de 0x10c886826104c6 0x21c414080eb124a 0x2834686866308c2))) (q (q (w 0xfc6548ebd0cb6 0x4c400780f30002 0x379c8f6851e8087 0x3d4451d825e8093) (w 0x249426c813b04ca 0x74426a805f0232 0x3334015896501d6 0xb541738ebb10d2)) (q (w 0x198c07980010946 0x2484024405b8502 0x321c5ff91088093 0x45e2031c0bf0016) (w 0x17043c0806317fe 0x26fc4b2804900ca 0x16c66780f319a2 0x15fc140800f0ce2)))) (q (q (q (w 0x10c01f81310002 0x16e4158bec8093 0x2aaa031c5c11bc9 0xa0402480758d5e) (w 0xfc65480430afe 0xfe3f2818d0002 0x3cc0328ecd0b81 0xfe01f87de8087)) (q (w 0x157c262807309f5 0x3cc49780930986 0x2b5c56a81548093 0x27740aa4079890e) (w 0x11e43c7841680ff 0x2060798ad70016 0x3c1c3ba899b00fe 0x218443988650a52))) (q (q (w 0x222a03fc4130002 0x1dbc4c580811e0e 0x101408c8a530d02 0x32a40058417020e) (w 0x29ea040c0f30002 0x46414c835b05fe 0x14d43c187eb0ed6 0x1abc03f8081000a)) (q (w 0x15fc000841300f2 0xfc098804901e6 0x163c2624049801e 0x3cc024855f00f3) (w 0x126007803f0262 0x1f342918c4713c5 0x1dd203fce390a3e 0x46547a888d3021a))))) (q (q (q (q (w 0x138c03f91ad0cbe 0x151c5eb80df0426 0x1cc2628ad1051a 0x15fc1e5858109f6) (w 0x157c26180490fb6 0x24bc0988093001e 0x32a43618001007e 0x206024918a80ff)) (q (w 0x42c285fb02f5 0x1a0c58a80da8117 0x18c43168a791eb2 0x8845d4820d0546) (w 0x13ec039832d15a2 0x22c03c80ef1d42 0x1fc04084c30abe 0x3c00080490262))) (q (q (w 0x148c58b4049807e 0x4ec2c38bd304b6 0x4794713810f09b2 0x1abc2438b1d1cd6) (w 0x46b980f31952 0x24bc2bf828100ea 0xfc0078ca90262 0x39f203fc0010092)) (q (w 0x12fc66140818002 0x262c7a88cdb09ba 0x287c103873b0bd6 0x360c075835b19c2) (w 0x19a48e588690076 0xa0404084610d5e 0x1f6c49786710afe 0x26fa03fc04900fe)))) (q (q (q (w 0x2062438e6b183a 0x1242bf80010869 0x2d40fa88b28117 0x1c2c492801104c2) (w 0x21c4380910d01d6 0x27c045846116c6 0x15fc140813101e6 0x12401f800f0062)) (q (w 0x4625d807f0b1a 0x2262040c0f30101 0x22e448803b0d5e 0xa04098808100e9) (w 0x3c65480110afe 0xfc03f80010092 0x1d67a583688023 0x213a049c0111285))) (q (q (w 0xec6c188550436 0x211c7a586af10ba 0xfc00780010062 0x1242bf828100fe) (w 0x12f48a540958126 0x30146778ce107d2 0x2edc4458899178a 0x161401486af176a)) (q (w 0x1fc00088610116 0xa0400887db007e 0x25404980490afe 0x305c78288ea8117) (w 0x440487582ff0bc2 0x161401488650a52 0x1fca014c6af10e6 0x8a4432813b215e)))))) (q (q (q (q (q (w 0x81c4c5852904b6 0x2a4c2f187a521d6 0x32a4439802910d6 0x3aa014c6af08c2) (w 0x247204ec281143e 0x10fc1d584bf03ee 0x2ed45db8c0507d2 0x201a050c4610b0a)) (q (w 0x96c64282071fba 0x5240a6813b0016 0x12fc0318065032e 0x11841408ca909c2) (w 0xa404e80a10d5e 0x22c338858d001e 0x1f6c2bf8093012a 0xfc024807f0022))) (q (q (w 0x3384889826080c7 0xbec39e89cb03a2 0x2e547a882ff0f02 0x284357828100c6) (w 0x16340078029013a 0x24c04a808b0ce2 0x1fc00887db0afe 0x3cd2031c03f0092)) (q (w 0xe0201dd1c30076 0xec7a887810e7a 0x284357828101be 0x16340078029013a) (w 0x24c04a808b0ce2 0x1fc00887db0afe 0x2aaa007c03f0092 0x24c35782811952)))) (q (q (q (w 0x18c02480010afe 0x63ef87e5001e 0x744392916905e9 0x714478873305fe) (w 0x3e10b8281205a 0x163c00580ef22c5 0x460d9836b0a26 0x242014c07b0001)) (q (w 0x16140f386b304b2 0x10ba01dc0290002 0x87c07983590246 0x6c445288711042) (w 0x440148d5d0cb6 0x1e2008c0010aea 0x4c4008855f1492 0x4c2008c5750052))) (q (q (w 0xee2ba90130076 0xc43f19117001d 0xbf431885a2801f 0x940118c1d1e22) (w 0x458c20a837b0dfa 0x4079800f0366 0xec4a180290b1a 0x4c42bf90130faa)) (q (w 0x1ae43f285750022 0x3b9c00540018002 0x460068000801f 0x40088ca901f5) (w 0x1e1444a82e68047 0xc9406f8d690ed6 0x15947b490af026e 0x1f4c0cc8ca90ad2))))) (q (q (q (q (w 0x4401186b90062 0x4635b80018002 0x9c415b40238aea 0x4600890128053) (w 0x250a018c6b72025 0x4c449780110102 0x2f543ef40118046 0x4400086b10afe)) (q (w 0x1adc00680010d7a 0x3619a80018002 0x1642008cd5d11ed 0x140c201822f1a6e) (w 0x18ca011c0012166 0x23dc6868e4903aa 0x48598011070a 0x162404d80228023))) (q (q (w 0x421d8403057e 0x1624357851a8047 0x1f6201dc0010022 0x164c3ef403f8046) (w 0x17bc032863117fe 0x12600080230282 0x54400583931cc1 0x146c723803f0092)) (q (w 0x401d80110d5e 0xee00886bb1ea6 0x57c12884c70015 0x16247248b111d16) (w 0xec3578e470a36 0x4600090b30022 0x152433c840f0ca9 0x5141bc89730baa)))) (q (q (q (w 0x4344000403b8002 0x1261b98000807f 0x2031c3710001 0x8c40004079844e) (w 0x1fe859800080f7 0x2040c9610001 0x544000408b82a6 0x24e0a280008123)) (q (w 0x204ac14f0001 0xd1c000409d8296 0x2ce1a180008143 0x205ac1390001) (w 0xd2c00040b9828e 0x30e1a78000817f 0x2062c34d0001 0xd4400040c986f2))) (q (q (w 0x396006821c819b 0x2075c2ab0001 0x8ac00040fb9d8e 0x40e15480008203) (w 0x2082c3410001 0xd14000410786ea 0x4364ef80008213 0x2087ca010001)) (q (w 0x27bc0004113966a 0x4b65b880008247 0x2098cb0f0001 0x328400041339912) (w 0x4de1578000826b 0x209cc2bb0001 0x383c000413b9a82 0x50e6ee8000827f))))))) (q (q (q (q (q (q (w 0x20a2ce2b0001 0x375c000414797b6 0x52e0068e848293 0x20a6cee90001) (w 0xc2c000414f85de 0x54e68b800082a3 0x20aac7ad0001 0x36bc000415fa17a)) (q (w 0x5b6673800082cb 0x20b7ca770001 0x3ed4000417b9d56 0x6067d9800082fb) (w 0x20cacfb10001 0x392400041a596d2 0x6c665880008357 0x20d9ce4b0001))) (q (q (w 0x340c00041b59932 0x6fe72f80008373 0x20e2c3ad0001 0x3a2400041c79cfe) (w 0x7de1d8800083d3 0x20fcce8b0001 0xf0c00041fd9d1a 0x82674e8000840b)) (q (w 0x2105cd290001 0x2664000420d996a 0x8666c98000842f 0x210dc3990001) (w 0x2f0c000421d87da 0x8867bb8000843f 0x2111cee30001 0x119c00040ff81fe)))) (q (q (q (w 0x89e5258000844b 0x2115c9a70001 0x564000422f8846 0x8c64d9800082b3) (w 0x2120c46b0001 0x1244000424588e2 0x94e7b380008493 0x212cc74b0001)) (q (w 0x12a4000425b9622 0x97e2f4800084bb 0x2130c5ef0001 0x1c14000426989ca) (w 0x63e0c7800084eb 0x213bc4ad0001 0xbb4000427f933a 0xa1667f80008507))) (q (q (w 0x11a146c4c10001 0x306c0004047801a 0xa565e380008523 0x214bcab50001) (w 0x133c000409b8136 0xa8e75b80008533 0x20aec15d0001 0x113c00042a58962)) (q (w 0x6b60d68000854f 0x202cc0590001 0x2d2400042a98eda 0xab62bc80008557) (w 0x212ac2550001 0x2d0c00042af8c96 0xade26f8000856b 0x20cec19d0001))))) (q (q (q (q (w 0x31f400042bb901a 0xb065a58000857f 0x2161cc7b0001 0x1a7c00041d583aa) (w 0xb563d5800085a3 0x216cc5030001 0x146c00042df8a0e 0xbb638b800085cf)) (q (w 0x2177cc0d0001 0xdfc00042f18a3a 0xbe6561800085eb 0x2180c6ab0001) (w 0x12bc00043038a72 0xc366ed80008617 0x218ec53b0001 0x6dc000432d9b5a))) (q (q (w 0xcc629e8000836f 0x2199ce870001 0x435400043359c8a 0x91e0068246866f) (w 0x2006c00d1e19 0x2bc00043398736 0xb60168000815f 0x20f6c1ed0001)) (q (w 0x33b4000416782ce 0xcf626380008677 0x2095c12b0001 0x144400041d983b2) (w 0xd0e55980008683 0x21a2c9f90001 0x25cc00041eb83d6 0x5060a08000868f)))) (q (q (q (w 0x21a5c5510001 0x6ec00041118222 0xd3620080008377 0x73a000c0d50001) (w 0x57e0af80d58536 0xa6e469920911bd 0x7f400580d71cc1 0x3ffc008858711ee)) (q (w 0x284371434f8202 0x4041a78e611bb2 0xd3e7ff80110b0e 0x121c1648aa90015) (w 0x376406b808086a3 0x161c47b8e610072 0x19f206bcfff0022 0x121c1a886591642))) (q (q (w 0x45a1a8ce031c86 0x5c44da81cf07b6 0x8cc66a83a9020e 0x2cc400280f7145a) (w 0x30c3718e6b0566 0x1a1471d4117890e 0x5dc08b808b0102 0x37647218e0306a2)) (q (w 0x3ffc00885870592 0x398447c80d7069e 0x45e35d8f5281af 0x34340758dd91299) (w 0xb2600880d70b0e 0xd3e191897b0359 0x33dc0e78099113d 0x161c07d833d066e)))))) (q (q (q (q (q (w 0x35c164834f0022 0xd563c1800a86a3 0x94428582b701f1 0x2edc14c83830016) (w 0x3ac09f8cf70356 0xd3c1a88269175a 0xa1c00885870592 0x1adc497401181ae)) (q (w 0x298a008c01101af 0x33e40af402b8056 0x3e609d832d0016 0xa6c44b8eff11a5) (w 0xb040ef83368277 0x13a467c802a827f 0xae05f81430102 0x7aa0a1caad02a1))) (q (q (w 0x8f40a5415183be 0x3e3c17c82168297 0xc4c1af815083bf 0x1f3c7308e771ffa) (w 0x3e416c81df0232 0xb6447c801100fe 0x10445c941519ffe 0xb0409f800b010e)) (q (w 0xea209fce611a6a 0x35426a8d3f0892 0x41c34280870c06 0x3a545f9816b02d2) (w 0x2cc0ab86350c76 0x52407c802b1dce 0x3ffc0a88587027e 0x23e447b801105b2)))) (q (q (q (w 0x46403281408057 0x982043c1870316 0x30408c818502c6 0x7ac576815481f3) (w 0x624286806508f2 0x1bdc4cd808701f2 0x14a42b687810eea 0x396473b8ffd08c2)) (q (w 0x3ffc1738e5b1cc2 0x21e00888f90056 0x173c03681270295 0x1f240348ed716b2) (w 0x1dd437b8a1f1336 0x14a42b6811d0f02 0x3ff423085e307d6 0x396c72c92311cee))) (q (q (w 0x23e40158e75010e 0x1f7c47b81170022 0xac35b88f68057 0x25ac79084768057) (w 0x2ac17b81b5059e 0x1b0c212800b1f1e 0x76421d9129041a 0x3ac12d81d50356)) (q (w 0x4403f8d0d0136 0x2a0a034c02b050e 0x3c400581590662 0x69421d8bf30f06) (w 0x343404d80eb05ea 0xac00880690b0e 0x73c18c81ac80d3 0x1b61a780fb04da))))) (q (q (q (q (w 0x21e07d833d066d 0xe3407cc065149d 0x3bdc41788790312 0x1e043bb873d0dee) (w 0x4641a98a531e0e 0x6ac0ec87eb0f9a 0xa1c03f86af04c2 0x1adc3f280eb0136)) (q (w 0x294c90d85ec822f 0x6ac0ec811906a6 0x3c423c808704b6 0x161c50b82f50226) (w 0x10ec0758011022e 0x2eb435b87e50136 0x377a08bc02b00d2 0x1cd4378838d01f2))) (q (q (w 0x1f3408c83531dee 0x9840d581d90fd6 0x1f94075807f0d5e 0x95461040f98d6e) (w 0x3ec005834b04b6 0x1fac078878308f2 0x285c17a8113039e 0x3e42c388bb0292)) (q (w 0x45c41888ab10f6 0x3ac1a782870022 0x1adc3f2809b0876 0x460158069175a) (w 0xbac18882170255 0x2eb40758011062a 0xac1438069069e 0xae016894c8023)))) (q (q (q (w 0x1cc19d40698022 0x1ce0a0826113ba 0x3c6008802d1cc1 0x4040368a910689) (w 0x164112833a81f3 0x3e615380f90666 0xbd2089c2270ed5 0xb40398587113e)) (q (w 0x4403480f101f2 0x3e6016889e80e7 0x6ac0e782510f25 0x44c043831901f2) (w 0xd3c039809d0172 0x46008806901e2 0x18d2034c32d02bd 0x21e08280739506))) (q (q (w 0xddc3c981df192d 0x1cc05f40f180fe 0x25ec18482f280e7 0x3240248f8f039e) (w 0xb9a024c07f017e 0x2fc12b80490d7a 0xa0c25b833b01fe 0x10ec011809b0b12)) (q (w 0x1fc88180110042 0xcec2c48ab08047 0x840a0826104b6 0x12603f91030022) (w 0x440c00880210415 0x243458140f98092 0x7dc19780c1148a 0x2534078827904a2)))))))) (q (q (q (q (q (q (q (w 0x6ac35c803306a6 0x3e40a18589042e 0x440c0088021050e 0x12408c802300fe) (w 0x8e35980108043 0x3ac1428bf3010d 0x842c39103175a 0x343412d40498046)) (q (w 0x4435c91030092 0x3434111800e8093 0x842c391030046 0x2532007c0490202) (w 0x3ac773833106aa 0x440c02485871a1a 0x2fcc03940238042 0x440c0118d0d01d6))) (q (q (w 0x1ae400780210b0e 0x4435c802b0022 0x1f7c1769174801f 0x862468a6a8023) (w 0xcc05086c10021 0x2ac26b40118126 0x186c4af40238146 0xe9435185fc8057)) (q (w 0xafc15b82c30016 0xa140b781cf003e 0x26c21d81b10262 0x130c07581a701f6) (w 0x2a144f240498202 0x443f587cd06ce 0x181424786ad0126 0x17144f983a3074a)))) (q (q (q (w 0xafc2d282c705a6 0x2c15b82bb003e 0x12408c85190212 0x30417f8101034e) (w 0x3ac09881b1063a 0x35741e590130b0a 0x4600790e70986 0x2c15d802b147d)) (q (w 0xc7408080490a32 0x4480980eb0262 0x4600790e70986 0x2174425811d10a1) (w 0x2a015c85710aa 0x39ba024c28f00ee 0x33c039c9cd008e 0x1abc1d983bb0fb6))) (q (q (w 0x459c00880db0d76 0x3f41c6407f801e 0x20c5ff87d717ae 0x1aec35c86af0fca) (w 0x84007801103ae 0xce41a9838300fe 0x59c35d86af066e 0x3ec0e7810122ce)) (q (w 0x443a010c00f0022 0x36c010807f8782 0x3c00880fb039e 0x335464a84388043) (w 0xc243168693162a 0x180c23780db0b76 0x30c35781070432 0x1ae4239804500a2))))) (q (q (q (q (w 0x1a4066808100ee 0x18c46334083801e 0x3c09784d10752 0x34d41d4408799aa) (w 0x10e4043859d076a 0xaa043c00f192a 0x147c29180cf8cda 0x294c06740f18fb6)) (q (w 0x42e404387db01e2 0x20c1c18df504ae 0x1dc028804508e6 0x1aec35c86af0102) (w 0xd4c06681670022 0x3c01080690186 0x36c3d74077a2ce 0x1dc0f180252172))) (q (q (w 0x4401080c300d2 0x134c8874021801e 0x28c05581530d0a 0x459c0088109066e) (w 0x3ec0e780db00fe 0x1a6010800f0022 0x20405f82170705 0x1aec35780d5009a)) (q (w 0x1de00784c90022 0x2a203fc107045d 0x2722041cd5319d2 0x1bc43df89cd0652) (w 0x294c3e7863d0312 0x19405580910c6e 0x1abc059828f0092 0x1f3408c86bb0d72)))) (q (q (q (w 0x44041916700fe 0xd2c1454049801e 0x1a1c65980cb193a 0x16747518c070d0a) (w 0x1f3c1fa845714b2 0x22c02a8b6104aa 0x1240e2800b09d2 0x72403f81bd0106)) (q (w 0x1ae435784c900ee 0x3c8b380110d76 0x12603480210232 0x73c02681d70f3d) (w 0x3c1c180bf0102 0x3b9c2ce802280ef 0x8e00790b90f26 0x1f5c2b6836713ed))) (q (q (w 0x2c12a87df0fd6 0x9e41288bff038a 0x1f6a03fc0110d5e 0x8c5298353019e) (w 0x1dc03f8205029e 0x1ae435782170f9a 0x3c0b380110d76 0x459c02480690042)) (q (w 0x1a2c37e910e8043 0x1e7c011c02512be 0x44034802103c6 0x1aec35c8f53001e) (w 0x1cc3ed40218022 0x2c025848d0093 0x4040dc86bb0d5e 0x459c0088021065a)))))) (q (q (q (q (q (w 0x78c4f685208097 0x226447487f680d3 0x294c1458d5b1116 0x16a4529802b0f9e) (w 0x1f9424b82890dc6 0x1f34120835302ce 0x3d2c2f18a368057 0x27344e4885710a2)) (q (w 0xac3ed866d130e 0xae120835302ce 0xac13c80230271 0x4ac080804b00d2) (w 0x1aec35c86af065a 0x11e40a4800f0396 0x459c00880210372 0x2c45b2831a8047))) (q (q (w 0x1a4c90d84d90e6a 0xd4c2ce859908aa 0x9540bd879f04f2 0x15402683770246) (w 0x9fc10b83370416 0x3c35d86b90d5e 0x11e4327803f0292 0xae0dc80ab0232)) (q (w 0x125c34589ed0929 0xac35780930092 0x1aec01081670046 0x12e8b3800f0022) (w 0xee475283d707cd 0x18421c83a90b72 0x120c28b851508e6 0x78c034804b02ae)))) (q (q (q (w 0x8c055802b000a 0x180c0dc86bb0d72 0x443578021039a 0x8e007916702ce) (w 0x2dc18a806305b5 0x8401f864f0046 0x448b386b90d76 0x37d2010c0110d6e)) (q (w 0xa1c130825d0302 0x162c17787a28047 0x1abc1a790b90046 0xc6400f806d04b6) (w 0x3c00884c3035a 0xbbc00940238042 0x378c181800b004a 0xc6400f8023009a))) (q (q (w 0x842618011035a 0xb40c64011801e 0xb488740138022 0xb7c005401f8022) (w 0x4c2af813105e2 0x3c008801f0986 0x8fc710800c801f 0x4649c87e4801b)) (q (w 0x16a44928a1f0035 0xa0449c88b30e66 0x102403d85dc8027 0x7e58f80968037) (w 0x73a006c00d0279 0x70c072402180f2 0x1b3c384871103a6 0x274c4dc82730082))))) (q (q (q (q (w 0xfa470b40238502 0xb626c899e8057 0x3864683820309e5 0x148c129880a8083) (w 0x39ec783853707d2 0x377a025c7810eba 0x4ca026c73311f6 0x4940058f070a46)) (q (w 0x8b4244846119b2 0x46c1e4906c80ab 0xd1c00f87cd0a0a 0x2d3c00b83e90232) (w 0x132c25c86c91f42 0x8b423e805509b2 0x1abc2c6800f08c2 0xf8c09440178fb6))) (q (q (w 0xcec0f280f519b2 0xec0b2401f8206 0x3c03780168077 0x19941a48ebd1182) (w 0x5e8b386af0cb6 0x32426c8135111d 0xbfc41082470442 0x283445a8013033e)) (q (w 0xa1c03784610cb6 0x3c75e86af0d2a 0x459c35790030d5e 0x22943578349002e) (w 0x95c70840178d5e 0x22c03d801b0186 0xbbc094401b8266 0x2442a7405583ca)))) (q (q (q (w 0x63400780550016 0xa1c00b86c30036 0x353c6bf401ba2ce 0x406434780c10442) (w 0x21e44ea8529024a 0x11840378287110e 0x1c6c529808480c3 0x76c1a082650522)) (q (w 0x8840d6800b03a2 0x184140801305fe 0x154007806f08c2 0x512030c2870d86) (w 0x134c03c859d0156 0x1d6c34781cf09aa 0x3b40b682210132 0x15602a800b0676))) (q (q (w 0x18e1a981350935 0x1efc284802b0d39 0x1ccc39a86251336 0x2f14031902d1326) (w 0x226443a8c491116 0x15403d800f00c2 0x6b2015c2870d86 0x1b72030c32303b6)) (q (w 0x275c455887b009a 0x6c007802b1186 0x1ec03082910f9a 0x5c14386c300aa) (w 0x43f40b0402ba2ce 0x294c0158bcf1102 0x3c02a807b0522 0x1b0c030801b0b8e))))))) (q (q (q (q (q (q (w 0x6348b38287002e 0x2c0f2862a802f 0x5bc0ed80208037 0x8617b82fd019a) (w 0x297a015cd5d22cd 0x5b411081d105fe 0x1bc75e404d81da 0x8840e882ff1372)) (q (w 0x18e076816d0fca 0x6e35c801f0035 0xd8c1b281f30019 0x25f481b854b147a) (w 0x1bc14085570f4e 0x23c00a8022801b 0xa04037827314be 0x286c14890be802b))) (q (q (w 0xbfc17d81d103b6 0x237c00680c1002a 0x171c16e82810cb6 0x1bc03d80370b1a) (w 0x18c00d8ebd0692 0x1ae4359800f0056 0x1ae44529167002e 0x2e4a006c7cf002e)) (q (w 0x393c66a840d0a2e 0xcf46028079028a 0x6ec00582a503da 0x3410e85890d5e) (w 0x346869167001e 0x223a006c00d113e 0x21e426c819d0002 0x1d743c08ed71ea2)))) (q (q (q (w 0x1692000c28710fe 0xf0466c8fd31e22 0x9dc10f800b03ca 0x437b81890232) (w 0x40308a0c8003 0x21ec60f8883011a 0x614388751d06 0x17940fd83d3198d)) (q (w 0x15b463f8611093a 0x1e043d380130ade 0x234c460855708c2 0x1634140806f0cb6) (w 0x1abc68680159d7a 0x3400791670002 0x2a9413440018fca 0x41a443c829704a6))) (q (q (w 0x49478389d50a46 0x178c01784d919b2 0x221c43f887b183e 0x12ec037858d050e) (w 0x262c41582cc802f 0x1c7438d80c10b52 0x6b40e882651486 0x1bc230801305fe)) (q (w 0x2244dc40138502 0x47a00dc2811436 0x19043c682ff01a2 0x3d2481981f5035a) (w 0x117c22d801b03a2 0x155c3d38c7f23e6 0x4c1ca88bb1186 0x163433880170502))))) (q (q (q (q (w 0x4e0c6806f00c2 0x3d2432085330d2d 0x31fc82c801b08c6 0x1e043d387c717ea) (w 0x15c14840178aae 0x1a5c29191bf0a3e 0x2c105830b0c46 0x7e4488899051a)) (q (w 0x1b4431281270a19 0x1745e2838718ba 0x1fdc094801f1116 0x31fc2d484631e26) (w 0x1e5c3d387c717ea 0x19c03087710f02 0x22348e6801700d6 0xa1c43a8c491122))) (q (q (w 0x7e338858d1132 0x84c0f282910015 0xbfc2df81ad0442 0x24e41b1849b06ca) (w 0x7c39e89cb073a 0x2264030858d05ba 0x3c1438c4910ea 0x3c8b380132022)) (q (w 0x5a009c001001a 0x198c46688b90bc6 0x3aec140806f1fe6 0xa1c3388013011a) (w 0x4006800f22ce 0xa1c00a8a0c8027 0x3c8b380131a1a 0x166c0d64013801a)))) (q (q (q (w 0x200c26a83251e26 0x22f405e838709b2 0x3c1438ecc802b 0x540738802802f) (w 0x22f413880bd070e 0x39c2cd84d4802b 0x200c00fc4fd1e26 0x34417f830f035a)) (q (w 0x15dc399838d071e 0x5c2ab8781002a 0x220446d8893001e 0x7c41a48475050e) (w 0x459c0008013179e 0x347c2e04001801e 0x34434c40138dee 0x7d47a4878d0c82))) (q (q (w 0x47cc22f845b2066 0x562f18a930036 0x283200bc6b90001 0x8e8b38017050e) (w 0x234c359801511bd 0x4c32d87a70f8e 0x8c3ec828100de 0x3400791670b1a)) (q (w 0x5c68680170002 0x635b87cf0fca 0x152c1a98213017d 0x36060805912fa) (w 0x9f416280d10715 0x1ccc3ba802904f6 0x60009012802b 0x154273804f0c15)))))) (q (q (q (q (q (w 0x3c1dd80a90526 0x459c35b80010d5e 0x8e0dd800a802f 0x1f6c00b8589043a) (w 0x3c35786b70cca 0x5e8b38001003a 0x74435380c11485 0x3c1728e19009a)) (q (w 0x74477691f28057 0x22a4450801b0bc6 0xa0400987a70056 0x198c3328671001e) (w 0x4e357858b1aba 0x4c4518ecd0055 0x35743328287001e 0x2a43ed40138b16))) (q (q (w 0x5c332801300ca 0x2eb435b91670002 0xcec1224001a026 0x962009c00f0072) (w 0x43e74017880e 0xc940d6400188fe 0xae1e0805e8037 0xbe1998e970189)) (q (w 0x6a01bc5371849 0x4634155401f803e 0x7040be81cf020e 0x3b345ff87a7003e) (w 0x13c0228043214e 0x25946ae84150016 0x7e33287db00c2 0x19417f89b91ab9)))) (q (q (q (w 0x5b472082f703a2 0x2408187e501d2 0x32f43ed4009803e 0x390401285a51e22) (w 0x1400381e511d6 0x459c000800f0012 0x38145f640058cca 0x2594021875d0f02)) (q (w 0x21f445c846101e6 0x1475d889f08ea 0x459c000800f0cc6 0x227414f8888800b) (w 0x23ac17f802b1106 0x4548800b001e 0x24d40c740098cca 0x227c23a887d1172))) (q (q (w 0x198c00580091d76 0x25405a80b914a6 0x1abc8b38005013a 0xba002c001001e) (w 0x8403e400980ca 0x2efc005833b043a 0x63400e800f01e6 0x43c8b380050002)) (q (w 0x40029167003a 0x7642c800588fe 0x118402d401f9aba 0x3af43ae87811182) (w 0x3cc4b280430cb6 0x40078025914a 0x1f9400e801f000a 0x3d6c1408008805f))))) (q (q (q (q (w 0xe400987e50676 0x40c0104009801e 0x9bc079858b1a9e 0x343445280531d72) (w 0x400f802f0012 0x532004c01d000a 0x40b413183530426 0x92009c73d1396)) (q (w 0x1f9407787d72426 0x14000800f0012 0xac6864009803a 0x229407780950172) (w 0x7404e80b90016 0x600280010012 0x600080050925 0x160cc8f7f0ac9))) (q (q (w 0x663b80310001 0x404a004c4030685 0xb8a000c0010d72 0x40078585076a) (w 0x27c16080f6803b 0x447b801f8b0a 0x9c47b40218d5e 0x255400086af0042)) (q (w 0x9c00f40218d5e 0x2c55c8ac4803f 0x1ac42c282d1061a 0x38345ca40258002) (w 0x464154402b9062 0x3c86d81890182 0x3c03780010136 0x24ba017c0010136)))) (q (q (q (w 0x1abc0108025804a 0x1fd460f81a28043 0x3d3a018c87b10ea 0x1f6c1408a3d0cda) (w 0x23ec00a40438196 0x236c42b8d25147a 0x2f3c45e88931006 0x10e06587db0086)) (q (w 0xaf452885971431 0x25f43798213047a 0x403790db0a96 0x13600782810b1a) (w 0x14e3fb83051095 0x10c029804d060d 0x1f3c010800f0062 0x400f80cb0fb6))) (q (q (w 0x255433886b7062a 0x2552021c001003e 0x400f80430d72 0x23ec86d8e58803f) (w 0xa2021c9390e66 0x39dc72e8ffb0aee 0x262c39982811cb2 0x395c73a89390e76)) (q (w 0xc54007801f0042 0x24c15940298fca 0x214c7a583e080ab 0xa0403791391cba) (w 0x14e029800f0fca 0x14c3f783051049 0xc5400f80291cae 0x397400a8ffa8053))))))))) (q (q (q (q (q (q (q (q (w 0x28f486d88fb1cee 0x8547fd405380de 0x1f3c72c800f00a6 0x14c35b8d7a80a7) (w 0x7c72b83150052 0x1af472d40298042 0x395c0ba800f0086 0x43643e7801f0052)) (q (w 0x7e543801f1cae 0x76c16b907b1301 0x2b40d8834d0682 0x161451381a503d2) (w 0x21e2014c00101d6 0x21dc3f2829d13aa 0x1dd458186690d6e 0x21ec43e802f11f6))) (q (q (w 0x43f5809b1052 0xc54010801f0052 0x99c10981d88087 0x72c0e481d10706) (w 0x409b81b1069a 0xcf44a64053801e 0x74409882ad01ea 0x6ac0df821304ce)) (q (w 0x14c17f838b06a6 0x1bcc47d87190e66 0x404d806f005e 0x20e202cc029001e) (w 0x2e5432f88370d6e 0x3c000809b09c2 0x1c8426c8c4c80b7 0x1f948808b950a46)))) (q (q (q (w 0x16c4168a450d6e 0xa4000809b001e 0x23c202dc8310fde 0xe0c14081d90426) (w 0x7240e88353106e 0x6c41a686b70396 0x16c17f8c51026e 0x418a804300b2)) (q (w 0x8400f8029001e 0x14c17f80108087 0x1bcc47d87190e66 0x26c007806f005e) (w 0xa43eb87cf0002 0x7c02186bd0042 0x26d443c4011950e 0x15bc76b83ab09b2))) (q (q (w 0x1ac4018401f8932 0x7c00740218fb6 0x1adc60f401f8002 0x21ec50789c9003e) (w 0x1d64741801110fe 0xfbc47d87750de6 0x1fd443a88491052 0x2842021c315001e)) (q (w 0xc7c3e9405980ea 0x25c202dc00f0fca 0x2704402801511f6 0x45ec3e9806f0cc2) (w 0x3c02d86b71422 0xd402183150fb2 0x3f645cf40358f9e 0x10e00785e70fca))))) (q (q (q (q (w 0x1f9202dc6b9141d 0x3c330831f1a9a 0xd402d87d90fa6 0x307a01ac7cf150e) (w 0x3c037801f0d62 0x1bcc3ac80010136 0x16e01788fb0eea 0x3c43d887f0042)) (q (w 0x8618a80350022 0x99417f81d10361 0x400782811272 0x18e35887e480bf) (w 0x1c64399802100be 0xbc03786f311f6 0x401a809b001e 0x1ac441b4021862a))) (q (q (w 0x3c3578c570056 0x401a809b01d6 0xae0108829062a 0x8401586af13c9) (w 0x21e429180548043 0x39a476e856b101e 0x307c35b888509d6 0x21ec3fa887f003e)) (q (w 0x1bc01087eb0022 0x1d64000809b001e 0xbc47d87750de6 0x1f7200fc035062a) (w 0x96c08c808b1dee 0x86413387cd0426 0xbfc0d881b303a2 0x2c0ac83530716)))) (q (q (q (w 0x1fac075822b0c92 0x17c3f286b70de2 0x1bcc38c88fb0e66 0x26c007806f005e) (w 0x14a015c3150002 0x1adc01585871c66 0x4400f805f0fca 0x3c037802101d6)) (q (w 0x1bcc38c80010136 0xc5401788fb0e66 0x1adc442401f806a 0x3c43b865f0062) (w 0x24c154402b803e 0x17400a91c1001a 0x200c46888bd00e2 0x7c3ba80210fd6))) (q (q (w 0x23ec399802b00be 0x1bc01786f30e32 0xd418a80010136 0x912006c6b7001e) (w 0x764049825300ae 0x15ac3e691950a46 0x3ca44a38e691dba 0x23ec3ba801f001a)) (q (w 0x3ac0078011005e 0xd401087eb062a 0xd4c1a6400d8002 0x1f94021820705fe) (w 0x404d800f0bce 0x563f588310d6e 0x39341a987211b1d 0x202400581d90462)))))) (q (q (q (q (q (w 0x383411584a10c92 0x5462b8a451072 0x1fbc00087eb01d6 0x1df47a840159062) (w 0x1adc2f38837173e 0x5441689e509c2 0x343f788291062 0x3c18a80210fd6)) (q (w 0x401a809b0022 0x466ae8034801b 0x23ec38c873300bd 0x3c017806f0de6) (w 0x1f3c00ac0010136 0x4400c86bd0fca 0x32008c00d006a 0x1af44a2401f8d72))) (q (q (w 0x197c0d04021802a 0x3400f80210ac2 0x1f3c3eb80350022 0x1abc0138022801b) (w 0x435b85850bb2 0x9c168800a8023 0x2a44154401f8bb2 0x32da010c001012a)) (q (w 0x121c0578e6b032a 0x27547fe4023812a 0x1cec4c58e5d1cee 0x29d414a8353205a) (w 0x19474b402b8032 0x3c0cb80c5019a 0x70421b817e8063 0x2ec0a280790542)))) (q (q (q (w 0xc4318803f1562 0x640c881971be6 0x1f9414086af1ae6 0x8c001800f0fae) (w 0x40068011192e 0x1e044de880a8007 0x3fec73b8f0702e6 0xc05a8a531cba)) (q (w 0x643eb800f0056 0x8c00886af0fca 0x4472c8001001a 0x43840e74003801a) (w 0xff403c800b0752 0x5140a481fd1646 0x42c281110422 0x1abc04a8e610047))) (q (q (w 0x2ef2015c00d0006 0x28c40e783a30b76 0x16542c2814900f2 0xac73085850222) (w 0xe00080030d5e 0x1b0c47b8001003d 0x165200fc003001a 0xd140cb8e950142)) (q (w 0xc340058e2f1572 0x23dc000858505a2 0x1b0c00f8003001a 0x344488040038006) (w 0xea42918d2d0c9a 0xf41598e631662 0x3c04a848715be 0x24e200fc0190002))))) (q (q (q (q (w 0xae230801901fa 0x1c042f180d1040d 0xc14187885510ba 0x1f9400c84bb001e) (w 0x3c743fd40318002 0xac01888071002 0x64338800f003e 0x1f7c357858d0fca)) (q (w 0x7e00687d70006 0x1ce452890cb15c1 0x212c44c889117de 0x1abc00f888d0fee) (w 0x1f9414080190006 0x64a00fc00f0fae 0x144119814d02e2 0xacc3718b3100ae))) (q (q (w 0xc604a848715be 0x396401583051ff5 0x1abc3e980311cba 0x343f2801f1ae6) (w 0x4001800f0fae 0xc14528917c803f 0x13841148b950ef6 0x44bc11d84610502)) (q (w 0x1594357918f2326 0x3c3eb801f0fb6 0x2d8c3bf401f8006 0x313c1f482751d9e) (w 0x12741e983a10e92 0x3d4462085230842 0x12ec2309101173e 0x262c3998a1f0502)))) (q (q (q (w 0x24e439c8a510e76 0x163450889c70032 0xc00787d7001a 0x23dc3f2801f0f42) (w 0x1adc00f8955003e 0xe87386b921ce 0xf7413a8a9b0325 0xad4096824d00ae)) (q (w 0x3c04a80210666 0x400180eb001a 0x963578024803f 0x7fc300402b8006) (w 0x4c417b80b91802 0x3c18080f3048a 0x400180eb001a 0x25145ca89468063))) (q (q (w 0x76c10640359e52 0xd417f81b1069a 0x1abc01882f50b0e 0x26c3eb800f0056) (w 0xae00f80010006 0x205c4558b451ded 0x294c39a91010063 0x46405a82ff071e)) (q (w 0x1f9415482f70502 0x26c075800f01e6 0xc201ac0010fd6 0x1cec4c581a91e0e) (w 0xbfc52988a70e6a 0xaa417b8119016a 0x1fac04d80eb001e 0x7c01580350002))))))) (q (q (q (q (q (q (w 0xc600687d70006 0x193c5e68dbb0d25 0x1840d881cf0b32 0x9344a182f51752) (w 0x27412f825b0b0e 0x3bc07482ad1522 0xac01a82f50062 0xc07587d7001a)) (q (w 0x1200fc01f0002 0x3400f8841016a 0x304445540058006 0xd9c26c87350942) (w 0x294c3e68ded1682 0x86c08c80b50576 0x3cc62b81310552 0x1fac0758183001e))) (q (q (w 0x1adc4a680210002 0x4075825f0052 0x38cc3448dec803f 0x2c60082bb034a) (w 0x91409882f70172 0x3ac007830101e6 0x7c13580218002 0x1435887d7001a)) (q (w 0x1acc002c5650006 0x37b427a892e803f 0x128c098800b0576 0x462c000800f01e6) (w 0x4075825f0052 0xac010879a8057 0x14001800d003e 0x3c1e388f68007)))) (q (q (q (w 0x1abc000843b0136 0x457417140058006 0xa8c86f83b31926 0x3c2c28c7117e6) (w 0x36000843b0136 0x2040e783bf0655 0x340e380170546 0x37aa006c0010b0a)) (q (w 0xc000843b0136 0x26c5074005800a 0x3bec005401f8876 0x2fec27384530412) (w 0x15bc2b584570a46 0x24e4508873b1316 0x3c3f28967003e 0x1e8413784d90776))) (q (q (w 0x4001843b0136 0x23e400286af0d66 0x4001843b0136 0x10ec04d8deb0d62) (w 0x1654380010006 0x221c06387790315 0x1fd4424887b10f2 0x12d476e401f9052)) (q (w 0x1ba43fe87fb0043 0x8e419f800f014a 0x2a403280010526 0x2172015c26f09b2) (w 0xac42788510042 0xcfc21d809b001e 0x19400082930472 0x8613784d90152))))) (q (q (q (q (w 0x209439088c71061 0x7c14080210fde 0x1f9411c806509b2 0xcfc14980a904de) (w 0xc21d809b001e 0xf62002c0050002 0x26c611401f8b0a 0x143ed80010876)) (q (w 0x2e5a002c6b70006 0x26c3e94021890e 0xc73c80010876 0x3782002c0050057) (w 0x3c04082e317e6 0xc6000843b0136 0x24746e2803f0de9 0xc400383bf1d2a))) (q (q (w 0x10ec04d90e6800f 0xc00280318002 0x24010800a800b 0x2600080390806) (w 0x4522002ca870009 0x14010c7d30596 0x4001843b0136 0xe01580030062)) (q (w 0xa002c06f0459 0xa1c3e991050d76 0x65404040038006 0x16142438dd9004e) (w 0x654651402b8002 0xc27e8487163a 0x41a480c40318002 0xc4730403590ea)))) (q (q (q (w 0xfe0ca800a807b 0x39a201ac0351101 0x30b48e090fb0486 0x13444c404391b6) (w 0xd445380430dba 0x1b745a94035801e 0x1dd401a887b117a 0x1bc447d86eb0e66)) (q (w 0x1f3400780d3174e 0xa042ab804a806b 0x215c4258f4f10ba 0x24c01a884910a2) (w 0x3c3e780230232 0xc43ed86af0ce2 0x2be44724023807a 0x2c0e78ab903ba))) (q (q (w 0xb440fe82a3038e 0x1614015820102b6 0xec0018001001e 0x8e01188f70d86) (w 0x4004801f1cc1 0x3447b40098046 0x2601180090d5e 0x2435b802b12a9)) (q (w 0x2600486b711ee 0x3ac0018c31064d 0x93c19a400d8002 0x3436181b70016) (w 0x2532006c0030002 0xc5c0e78079046e 0xa419a80e316f6 0x3435886b70016)))))) (q (q (q (q (q (w 0x400481f905aa 0xb0400540098006 0x1240008585004e 0x1abc00480010222) (w 0x290c1708a3c801b 0x360069102803f 0x2c1d4807b1c9d 0x9c1608651003a)) (q (w 0x28aa00ec0010b0a 0x20fc8bd402387d2 0xf1c00e80c1138e 0x28448cf9145013e) (w 0x400787cf12aa 0x3447b800d0012 0xe0a00ec025001b 0xd040e581c903b2))) (q (q (w 0x36407182ad072e 0x3c19383250036 0xa400080eb0006 0x36006801d0d86) (w 0x8c12c401d8d6e 0x304171800b0756 0x271c04f80270582 0x161400e800f12aa)) (q (w 0x5c00340238002 0xabc011804119a6 0x24000800f0b0a 0x1f3c00e88f7001a) (w 0x1ac401480d6800f 0x1ae4003c007001a 0x121c125803e8013 0xc000881309ee)))) (q (q (q (w 0x23da006c007221e 0x1c000800d03ce 0x3041c440098012 0x7440d5813106a6) (w 0x1c6460482650426 0x394421d802f0de6 0x3c76680010136 0x2400386bd0f9e)) (q (w 0x2646e8002800f 0x4c417b83911635 0x76403d80790012 0x784001800101d6) (w 0xaca003c0070066 0x26049800118b6 0x2262002c005001d 0x224424d91bf075e))) (q (q (w 0xe9c24387e5000a 0x1abc00780030002 0xe9c4464005a292 0xa048c989c10fb6) (w 0xc0078005117a 0x248a440058d6e 0x4843144005800a 0x158a004c5870002)) (q (w 0x20448f8147084e 0x2064243819b1bb2 0x398400081770006 0x2600280090b0e) (w 0xfa40bc8a2b1cb1 0x26d456f8b310756 0x3c00184fd090e 0x3984000858702ee))))) (q (q (q (q (w 0x40048093022a 0x1f4c00387d7000a 0x21d4092856c800b 0x13f41d38c1f1d06) (w 0x14a4024800f0006 0x1443d8879110e 0xa044e087d88013 0x3c00183a70fca)) (q (w 0x1abc00486af0092 0x1688186b7000a 0x1f4a004c2e9003d 0x1f4c88287cf000a) (w 0x197c02d8876800b 0x10ec43d888510fe 0x3635780010136 0x14006801500c5))) (q (q (w 0x22c12d400d800e 0x1b2c00580178426 0x6c06080e303a2 0x1bc0758003064e) (w 0x76000809b001e 0xc073852b0261 0x7ba00fc00101d6 0xe3c1c5827d2256)) (q (w 0x2c00b82668047 0xbfc0d8833503a2 0x1f6c107845d0046 0x7c4a38271046a) (w 0x1bdc21d828d003a 0x1c6447d87750e66 0x26c037802f0de6 0x1f6a00bc00f0002)))) (q (q (q (w 0x294c46b801d808e 0x76c1a982190d6e 0x6c3ff834d00a6 0x1bc0758003064a) (w 0x1bcc38c86f10f7e 0x5c007809b005e 0x14000800d0fd6 0x39c016401b800e)) (q (w 0x8d476e83eb0a52 0x8e43d887f10f2 0x15ec1c58a5b0015 0x25ac2c381e5042e) (w 0x4c415484f105fe 0x3a9c0738f9d159a 0x9600080eb0006 0x8c012801d2329))) (q (q (w 0x343f580170036 0x1bc47d87330eea 0x26c0038003005e 0x1f3c0078001000a) (w 0x57419081b2800b 0x12006c0030002 0x3b3400440059ea6 0x5e35c80048013)) (q (w 0x394c3e986bd0011 0xc00784f704de 0x5c4aa87d7000a 0x260f087cf2206) (w 0x1ae411a80151289 0xae200bc009000a 0xaa426980150232 0x13dc073801f0fca)))))))) (q (q (q (q (w 0xbc3788a25002e 0x10ec00380050006 0x5600080090136 0x5e04982190509) (w 0xa0409d879104c5 0x5c11a89450cbe 0x1acc0ec800d0426 0x5400c85610066)) (q (w 0x1435c843b0d7a 0x26c007806f000e 0x52003c0010012 0x1c1be80050d7a) (w 0x163e780050d72 0x23fa003c0dd2425 0x26001800101c2 0x360028011221d))) (q (q (w 0x19b44e6804b0219 0x64c06e80650026 0x1f6c04a80030322 0x202a008c00f0502) (w 0x19b44c389cd006e 0x464c00881af0027 0x3c14687db0006 0xe400382488023)) (q (w 0x1f6c3eb918f0022 0x400780950012 0x1400686af0006 0x1f0c0878190800f) (w 0x1400180e109fa 0x29c0614009a21e 0x144022804f0872 0x43c1d48249032e)))) (q (q (q (w 0x13f43e18cd109e2 0xc000800f01c2 0x464a008c0050d5e 0x11cc00887db0026) (w 0x6bc2ae87d7001e 0x3435780030012 0x40108007000a 0x162003c7e5000a)) (q (w 0x1f9427882b1220a 0xc000800f01c2 0x1f5c4aa8007000a 0x440c0f0855b000e) (w 0x2532003d0e70d72 0x7946b4810b18de 0x2e400582b70576 0xaa417b8327013a))) (q (w 0x1c07580df0262 0x32a40018001000a 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h8 h59 h72 h95 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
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
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have good : Claims4 f s2572665 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3935,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z999 82),Z1888,(R Z2800 u114 114)⟩,⟨⟨(R Z347 u72 72),Z4075,(R Z347 u72 72),(R Z347 u72 72)⟩,Z1191,Z2094,(R Z3097 u64 64)⟩,⟨Z588,Z1395,Z2269,Z3495⟩,⟨Z723,Z1548,Z2488,Z3764⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3959,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1052,(R u34 Z1922 34),Z2912⟩,⟨⟨(R u65 Z441 65),Z4119,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1264,(R u34 Z2132 34),(R u128 Z3215 128)⟩,⟨Z622,Z1428,(R (R Z2328 u111 111) u125 125),Z3560⟩,⟨Z783,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2642 u119 119) u123 123),Z3829⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4024,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1087 18),(R (R Z1982 u47 47) u55 55),Z2971⟩,⟨⟨Z512,Z4139,Z512,Z512⟩,(R u18 Z1303 18),(R u59 Z2180 59),(R u128 (R u127 Z3300 127) 128)⟩,⟨Z652,Z1478,Z2361,Z3633⟩,⟨(R Z829 u72 72),Z1792,(R Z2696 u114 114),Z3875⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z4053,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,(R (R Z1151 u31 31) u55 55),Z2019,(R u63 (R u59 Z3025 59) 63)⟩,⟨Z545,(R u59 Z1350 59),Z2230,Z3424⟩,⟨Z695,Z1510,Z2380,Z3703⟩,⟨Z961,(R u98 Z1838 98),Z2753,(R (R Z3912 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3940,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1009 82),Z1898,Z2859⟩,⟨⟨(R Z351 u72 72),Z4103,(R Z351 u72 72),(R Z351 u72 72)⟩,Z1212,Z2103,Z3113⟩,⟨Z607,Z1404,(R (R Z2297 u47 47) u61 61),Z3505⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1628 u31 31) u64 64),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3774⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3966,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1059,(R u98 Z1937 98),Z2922⟩,⟨⟨(R u65 Z449 65),Z4123,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1273,(R u98 Z2148 98),(R u128 Z3219 128)⟩,⟨Z632,Z1437,Z2332,Z3594⟩,⟨Z790,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2647,Z3848⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4035,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1095 18),Z1991,(R Z2989 u50 50)⟩,⟨⟨Z519,Z4155,Z519,Z519⟩,(R u82 Z1319 82),Z2198,Z3319⟩,⟨Z657,(R Z1494 u95 95),Z2365,Z3644⟩,⟨(R u82 Z906 82),Z1799,Z2710,Z3881⟩⟩,⟨⟨⟨Z315,Z4059,Z315,Z315⟩,Z1156,Z2040,(R u63 (R u59 Z3035 59) 63)⟩,⟨Z550,(R u59 Z1361 59),Z2241,Z3451⟩,⟨Z705,Z1525,(R (R Z2456 u47 47) u64 64),Z3733⟩,⟨(R Z966 u81 81),Z1852,Z2762,(R (R Z3916 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3949,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1021,(R Z1903 u97 97),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u1 Z420 1),Z4109,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1231 u72 72),(R Z2114 u97 97),Z3117⟩,⟨Z614,Z1412,(R (R Z2302 u47 47) u61 61),Z3524⟩,⟨(R (R Z773 u95 95) u111 111),(R u128 Z1645 128),(R u59 Z2603 59),Z3803⟩⟩,⟨⟨⟨Z187,Z3972,Z187,Z187⟩,Z1069,(R u98 Z1944 98),Z2958⟩,⟨⟨Z486,Z4129,Z486,Z486⟩,(R Z1282 u81 81),(R u98 Z2157 98),(R u128 (R u127 Z3292 127) 128)⟩,⟨Z638,Z1442,Z2339,Z3613⟩,⟨Z806,Z1777,(R Z2671 u50 50),Z3854⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4041,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1113 82),(R (R Z2008 u111 111) u119 119),Z2997⟩,⟨⟨Z530,Z4159,Z530,Z530⟩,(R u82 Z1328 82),(R (R Z2217 u111 111) u123 123),Z3327⟩,⟨Z663,(R (R Z1499 u95 95) u125 125),Z2370,Z3665⟩,⟨Z917,(R u34 Z1811 34),(R (R Z2726 u55 55) u61 61),(R (R Z3900 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z323 u8 8),Z4063,(R Z323 u8 8),(R Z323 u8 8)⟩,(R (R Z1177 u95 95) u119 119),(R Z2060 u72 72),Z3071⟩,⟨Z556,Z1381,Z2253,Z3462⟩,⟨Z713,Z1532,(R Z2461 u64 64),Z3741⟩,⟨(R u18 Z971 18),(R Z1874 u33 33),(R Z2778 u50 50),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3955,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1043,(R u34 Z1911 34),(R u128 Z2902 128)⟩,⟨⟨(R u1 Z426 1),Z4113,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1235,(R u34 Z2119 34),(R (R Z3199 u61 61) u64 64)⟩,⟨Z618,Z1424,(R (R Z2323 u111 111) u125 125),Z3540⟩,⟨Z777,(R u128 Z1651 128),Z2624,Z3813⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3979,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1076,Z1955,(R Z2962 u123 123)⟩,⟨⟨Z504,Z4135,Z504,Z504⟩,(R u18 Z1293 18),(R u98 Z2163 98),(R u128 (R u127 Z3296 127) 128)⟩,⟨Z647,(R (R Z1469 u31 31) u61 61),Z2356,Z3617⟩,⟨Z815,Z1782,Z2681,Z3866⟩⟩,⟨⟨⟨Z244,Z4047,Z244,Z244⟩,(R u82 Z1121 82),Z2013,(R Z3017 u114 114)⟩,⟨⟨Z541,Z4163,Z541,Z541⟩,(R u82 Z1334 82),Z2223,Z3337⟩,⟨Z669,Z1503,Z2376,Z3684⟩,⟨Z951,(R u98 Z1828 98),(R (R Z2748 u119 119) u125 125),(R (R Z3906 u8 8) u72 72)⟩⟩,⟨⟨⟨Z343,Z4069,Z343,Z343⟩,Z1182,Z2064,(R u59 Z3080 59)⟩,⟨Z560,(R Z1391 u123 123),Z2257,Z3488⟩,⟨Z719,Z1536,(R u128 Z2478 128),Z3760⟩,⟨(R u18 Z983 18),Z1881,Z2787,Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3936,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1000 82),Z1892,(R Z2801 u114 114)⟩,⟨⟨(R Z348 u72 72),Z4076,(R Z348 u72 72),(R Z348 u72 72)⟩,Z1197,Z2096,(R u128 Z3108 128)⟩,⟨Z595,Z1399,Z2270,Z3496⟩,⟨Z724,Z1552,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3765⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3960,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1053,(R u34 Z1924 34),(R u59 Z2914 59)⟩,⟨⟨(R u65 Z443 65),Z4120,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1265,(R u34 Z2135 34),(R u128 Z3216 128)⟩,⟨Z628,Z1429,Z2329,Z3568⟩,⟨Z784,(R u98 Z1735 98),(R Z2644 u123 123),Z3830⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4028,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1088 18),(R (R Z1983 u47 47) u55 55),Z2972⟩,⟨⟨Z513,Z4140,Z513,Z513⟩,(R u18 Z1306 18),(R u59 Z2186 59),(R u128 Z3316 128)⟩,⟨Z653,Z1479,Z2362,Z3635⟩,⟨(R u18 Z890 18),(R Z1794 u97 97),(R Z2697 u114 114),Z3877⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4054,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,(R (R Z1153 u31 31) u55 55),Z2025,(R u63 (R u59 Z3029 59) 63)⟩,⟨Z546,(R u59 Z1351 59),Z2233,Z3427⟩,⟨Z698,Z1513,Z2381,Z3706⟩,⟨Z962,(R u98 Z1839 98),Z2755,(R (R Z3913 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3944,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1010 82),(R Z1899 u97 97),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z406,Z4104,Z406,Z406⟩,Z1213,Z2106,(R u128 Z3114 128)⟩,⟨Z610,Z1406,(R Z2298 u47 47),Z3506⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1629 u31 31) u64 64),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3799⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3969,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1063,(R u98 Z1938 98),Z2946⟩,⟨⟨(R u65 Z450 65),Z4124,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1274,(R u98 Z2151 98),Z3222⟩,⟨Z633,Z1439,Z2333,Z3595⟩,⟨Z793,Z1746,Z2652,Z3849⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4038,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1103 82),Z1997,Z2992⟩,⟨⟨Z522,Z4156,Z522,Z522⟩,(R u82 Z1322 82),Z2200,Z3321⟩,⟨Z658,(R (R Z1495 u95 95) u125 125),Z2367,Z3651⟩,⟨(R u82 Z907 82),(R u34 Z1801 34),(R (R Z2721 u55 55) u61 61),(R (R Z3895 u8 8) u72 72)⟩⟩,⟨⟨⟨Z317,Z4060,Z317,Z317⟩,Z1161,Z2042,(R u63 (R u59 Z3036 59) 63)⟩,⟨Z551,Z1369,Z2242,Z3452⟩,⟨Z707,Z1527,(R (R Z2458 u47 47) u64 64),Z3735⟩,⟨(R Z967 u81 81),Z1866,Z2767,(R (R Z3917 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3950,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1023,(R Z1904 u97 97),(R u128 Z2899 128)⟩,⟨⟨(R u1 Z421 1),Z4110,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1232 u72 72),(R Z2115 u97 97),(R Z3121 u123 123)⟩,⟨Z615,Z1413,Z2307,Z3525⟩,⟨(R (R Z774 u95 95) u111 111),(R u128 Z1647 128),(R u59 Z2608 59),Z3806⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z3975,(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,(R Z1070 u81 81),(R u98 Z1948 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z491,Z4130,Z491,Z491⟩,(R Z1286 u81 81),(R u98 Z2158 98),(R u128 (R u127 Z3293 127) 128)⟩,⟨Z643,Z1446,Z2341,Z3614⟩,⟨Z807,Z1778,Z2678,Z3857⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4044,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1115 82),(R (R Z2009 u111 111) u119 119),Z2998⟩,⟨⟨Z531,Z4160,Z531,Z531⟩,(R u82 Z1329 82),(R (R Z2219 u111 111) u123 123),Z3328⟩,⟨Z664,Z1500,Z2371,Z3670⟩,⟨(R Z941 u17 17),(R u34 Z1813 34),Z2736,(R (R Z3901 u8 8) u72 72)⟩⟩,⟨⟨⟨Z340,Z4064,Z340,Z340⟩,(R (R Z1179 u95 95) u119 119),(R Z2061 u72 72),(R u59 Z3074 59)⟩,⟨Z557,(R Z1388 u95 95),Z2254,Z3464⟩,⟨Z716,Z1533,(R u128 Z2473 128),Z3756⟩,⟨(R u18 Z972 18),(R Z1875 u33 33),(R Z2779 u50 50),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3956,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1044 u17 17),(R u34 Z1916 34),(R u128 Z2903 128)⟩,⟨⟨(R u65 Z434 65),Z4114,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1254,(R u34 Z2125 34),(R (R Z3200 u61 61) u64 64)⟩,⟨Z619,Z1425,(R Z2324 u111 111),Z3542⟩,⟨Z778,(R u128 Z1652 128),Z2630,Z3823⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3980,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1077 18),Z1958,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R Z509 u66 66),Z4136,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1297 18),Z2170,(R u128 (R u127 Z3297 127) 128)⟩,⟨Z648,(R (R Z1470 u31 31) u61 61),Z2357,Z3618⟩,⟨Z816,Z1789,Z2682,Z3868⟩⟩,⟨⟨⟨Z281,Z4048,Z281,Z281⟩,Z1126,Z2014,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z542,Z4164,Z542,Z542⟩,Z1337,Z2224,Z3339⟩,⟨Z670,Z1504,Z2377,Z3686⟩,⟨Z952,(R u98 Z1829 98),(R Z2749 u119 119),(R (R Z3907 u8 8) u72 72)⟩⟩,⟨⟨⟨Z344,Z4070,Z344,Z344⟩,Z1184,(R Z2088 u33 33),(R u59 Z3081 59)⟩,⟨Z562,(R (R Z1392 u95 95) u123 123),Z2258,Z3489⟩,⟨Z720,Z1538,(R u128 Z2480 128),Z3761⟩,⟨(R u18 Z985 18),Z1882,Z2788,Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3938,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1007 82),Z1893,(R Z2802 u114 114)⟩,⟨⟨(R Z349 u72 72),Z4077,(R Z349 u72 72),(R Z349 u72 72)⟩,Z1200,Z2100,(R u128 Z3109 128)⟩,⟨Z598,Z1400,Z2275,Z3498⟩,⟨Z735,Z1606,Z2525,Z3767⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3964,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1057,(R u98 Z1932 98),(R u59 Z2915 59)⟩,⟨⟨(R u65 Z446 65),Z4121,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1268,(R u34 Z2137 34),(R u128 Z3217 128)⟩,⟨Z630,Z1430,Z2330,Z3589⟩,⟨Z787,(R u98 Z1736 98),(R (R Z2645 u119 119) u123 123),Z3831⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4032,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1089 18),(R (R Z1984 u47 47) u55 55),Z2977⟩,⟨⟨Z517,Z4153,Z517,Z517⟩,Z1311,(R u59 Z2190 59),Z3317⟩,⟨Z654,Z1481,Z2363,Z3639⟩,⟨(R u18 Z891 18),(R Z1795 u97 97),(R Z2699 u114 114),Z3878⟩⟩,⟨⟨⟨Z300,Z4055,Z300,Z300⟩,(R (R Z1154 u31 31) u55 55),Z2028,(R u63 (R u59 Z3030 59) 63)⟩,⟨Z547,(R u59 Z1356 59),Z2236,Z3432⟩,⟨Z701,Z1515,Z2435,Z3716⟩,⟨Z963,(R u98 Z1841 98),Z2756,(R (R Z3914 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3945,Z88,Z88⟩,(R u82 Z1011 82),(R Z1900 u97 97),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4105,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1215,Z2109,(R u128 Z3115 128)⟩,⟨Z612,Z1407,(R (R Z2299 u47 47) u61 61),Z3517⟩,⟨Z751,(R (R Z1630 u31 31) u64 64),Z2594,Z3800⟩⟩,⟨⟨⟨Z139,Z3970,Z139,Z139⟩,Z1064,(R u98 Z1942 98),Z2947⟩,⟨⟨(R u65 Z452 65),Z4127,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1277,(R u98 Z2152 98),(R Z3228 u125 125)⟩,⟨Z634,Z1440,Z2335,Z3596⟩,⟨Z796,Z1752,Z2665,Z3850⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4039,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1107 82),(R (R Z2005 u111 111) u119 119),Z2994⟩,⟨⟨Z525,Z4157,Z525,Z525⟩,(R u82 Z1323 82),Z2205,Z3323⟩,⟨Z659,(R (R Z1496 u95 95) u125 125),Z2368,Z3661⟩,⟨(R u82 Z910 82),(R u34 Z1802 34),(R (R Z2722 u55 55) u61 61),(R (R Z3896 u8 8) u72 72)⟩⟩,⟨⟨⟨Z318,Z4061,Z318,Z318⟩,Z1167,Z2043,(R u63 (R u59 Z3037 59) 63)⟩,⟨Z554,Z1370,Z2250,Z3456⟩,⟨Z709,Z1528,(R (R Z2459 u47 47) u64 64),Z3738⟩,⟨(R Z969 u81 81),Z1868,Z2768,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3951,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1032,Z1905,(R u128 Z2900 128)⟩,⟨⟨(R u1 Z423 1),Z4111,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1233 u72 72),(R Z2116 u97 97),Z3177⟩,⟨Z616,Z1421,Z2309,Z3536⟩,⟨(R (R Z775 u95 95) u111 111),(R u128 Z1648 128),(R u59 Z2614 59),Z3808⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z3976,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,(R Z1072 u81 81),(R u98 Z1949 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z497,Z4131,Z497,Z497⟩,Z1288,(R u98 Z2160 98),(R u128 (R u127 Z3294 127) 128)⟩,⟨Z645,Z1447,Z2343,Z3615⟩,⟨Z809,Z1780,Z2679,Z3860⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4045,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1119 82),(R (R Z2010 u111 111) u119 119),(R Z3015 u114 114)⟩,⟨⟨Z536,Z4161,Z536,Z536⟩,(R u82 Z1331 82),(R (R Z2221 u111 111) u123 123),Z3333⟩,⟨Z665,Z1501,Z2374,Z3680⟩,⟨Z948,(R u98 Z1826 98),Z2745,(R (R Z3902 u8 8) u72 72)⟩⟩,⟨⟨⟨Z341,Z4067,Z341,Z341⟩,(R (R Z1180 u95 95) u119 119),(R Z2062 u72 72),(R u59 Z3075 59)⟩,⟨Z558,(R (R Z1389 u95 95) u123 123),Z2255,Z3465⟩,⟨Z717,Z1534,(R u128 Z2475 128),Z3758⟩,⟨(R u18 Z974 18),(R Z1877 u33 33),Z2782,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3957,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1048 u17 17),(R u34 Z1917 34),Z2904⟩,⟨⟨(R u65 Z437 65),Z4115,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1259 u17 17),(R u34 Z2128 34),(R (R Z3201 u61 61) u64 64)⟩,⟨Z620,Z1426,(R (R Z2325 u111 111) u125 125),Z3543⟩,⟨Z780,(R Z1653 u95 95),Z2636,Z3826⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4022,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1081 18),Z1962,Z2965⟩,⟨⟨(R Z510 u66 66),Z4137,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1299 18),(R u59 Z2173 59),(R u128 (R u127 Z3298 127) 128)⟩,⟨Z650,(R (R Z1471 u31 31) u61 61),Z2358,Z3619⟩,⟨(R Z827 u72 72),Z1790,Z2693,Z3873⟩⟩,⟨⟨⟨Z282,Z4049,Z282,Z282⟩,Z1129,Z2016,(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z543,Z4165,Z543,Z543⟩,Z1341,Z2228,Z3341⟩,⟨Z671,Z1507,Z2378,Z3688⟩,⟨Z953,(R u98 Z1836 98),(R (R Z2750 u119 119) u125 125),(R (R Z3908 u8 8) u72 72)⟩⟩,⟨⟨⟨Z345,Z4073,Z345,Z345⟩,Z1187,Z2091,Z3085⟩,⟨Z564,(R (R Z1393 u95 95) u123 123),Z2259,Z3491⟩,⟨Z721,Z1540,(R u128 Z2481 128),Z3762⟩,⟨(R u82 Z997 82),Z1886,Z2789,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3939,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1008 82),Z1894,(R Z2805 u114 114)⟩,⟨⟨(R Z350 u72 72),Z4078,(R Z350 u72 72),(R Z350 u72 72)⟩,Z1210,Z2102,(R u128 Z3110 128)⟩,⟨Z604,Z1401,Z2276,Z3500⟩,⟨(R (R Z747 u31 31) u47 47),Z1620,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3773⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3965,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1058,(R u98 Z1936 98),(R u59 Z2916 59)⟩,⟨⟨(R u65 Z447 65),Z4122,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1271,(R u98 Z2145 98),(R u128 Z3218 128)⟩,⟨Z631,Z1436,Z2331,Z3591⟩,⟨Z789,(R u98 Z1739 98),(R (R Z2646 u119 119) u123 123),Z3832⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4034,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1094 18),Z1985,Z2978⟩,⟨⟨Z518,Z4154,Z518,Z518⟩,(R u82 Z1316 82),(R Z2192 u47 47),Z3318⟩,⟨Z656,Z1490,Z2364,Z3641⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1796 u97 97),Z2700,Z3879⟩⟩,⟨⟨⟨Z314,Z4056,Z314,Z314⟩,(R (R Z1155 u31 31) u55 55),Z2039,(R u63 (R u59 Z3031 59) 63)⟩,⟨Z548,(R u59 Z1357 59),Z2240,Z3445⟩,⟨Z704,Z1516,Z2446,Z3724⟩,⟨(R Z964 u81 81),Z1850,Z2761,(R (R Z3915 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3946,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1012 82),(R Z1901 u97 97),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4108,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1217,(R Z2112 u97 97),(R u128 Z3116 128)⟩,⟨Z613,Z1411,(R (R Z2300 u47 47) u61 61),Z3519⟩,⟨Z752,(R (R Z1631 u31 31) u64 64),(R u59 Z2602 59),Z3801⟩⟩,⟨⟨⟨Z176,Z3971,Z176,Z176⟩,Z1065,(R u98 Z1943 98),Z2948⟩,⟨⟨Z455,Z4128,Z455,Z455⟩,Z1280,(R u98 Z2154 98),(R u128 (R u127 Z3291 127) 128)⟩,⟨Z637,Z1441,Z2337,Z3602⟩,⟨Z804,(R Z1770 u33 33),Z2666,Z3852⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4040,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1109 82),(R Z2006 u111 111),Z2995⟩,⟨⟨Z529,Z4158,Z529,Z529⟩,(R u82 Z1325 82),Z2211,Z3325⟩,⟨Z660,(R (R Z1497 u95 95) u125 125),Z2369,Z3663⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1810 34),(R (R Z2724 u55 55) u61 61),(R (R Z3897 u8 8) u72 72)⟩⟩,⟨⟨⟨Z320,Z4062,Z320,Z320⟩,(R Z1176 u95 95),Z2045,(R u59 Z3042 59)⟩,⟨Z555,Z1375,Z2252,Z3460⟩,⟨Z710,Z1529,(R (R Z2460 u47 47) u64 64),Z3739⟩,⟨Z970,Z1872,(R Z2776 u50 50),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3952,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1038,(R u34 Z1910 34),Z2901⟩,⟨⟨(R u1 Z424 1),Z4112,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1234 u72 72),Z2117,(R (R Z3198 u61 61) u64 64)⟩,⟨Z617,Z1423,Z2320,Z3538⟩,⟨(R (R Z776 u95 95) u111 111),(R u128 Z1650 128),Z2623,Z3809⟩⟩,⟨⟨⟨Z194,Z3977,Z194,Z194⟩,(R Z1074 u81 81),(R u98 Z1950 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z498,Z4132,Z498,Z498⟩,(R u18 Z1290 18),(R u98 Z2161 98),(R u128 (R u127 Z3295 127) 128)⟩,⟨Z646,Z1455,Z2345,Z3616⟩,⟨Z810,Z1781,Z2680,Z3864⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4046,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1120 82),Z2011,(R Z3016 u114 114)⟩,⟨⟨Z539,Z4162,Z539,Z539⟩,(R u82 Z1332 82),(R (R Z2222 u111 111) u123 123),Z3335⟩,⟨Z666,Z1502,Z2375,Z3682⟩,⟨Z950,(R u98 Z1827 98),(R (R Z2747 u119 119) u125 125),(R (R Z3903 u8 8) u72 72)⟩⟩,⟨⟨⟨Z342,Z4068,Z342,Z342⟩,(R (R Z1181 u95 95) u119 119),(R Z2063 u72 72),(R u59 Z3079 59)⟩,⟨Z559,(R (R Z1390 u95 95) u123 123),Z2256,Z3467⟩,⟨Z718,Z1535,(R u128 Z2477 128),Z3759⟩,⟨(R u18 Z981 18),Z1880,Z2783,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3958,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1051,(R u34 Z1918 34),(R Z2908 u119 119)⟩,⟨⟨(R u65 Z440 65),Z4118,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1262,(R u34 Z2131 34),(R u128 Z3214 128)⟩,⟨Z621,Z1427,(R (R Z2326 u111 111) u125 125),Z3553⟩,⟨Z781,(R u34 Z1719 34),(R (R Z2641 u119 119) u123 123),Z3827⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4023,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1083 18),(R (R Z1979 u47 47) u55 55),Z2966⟩,⟨⟨(R Z511 u66 66),Z4138,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u18 Z1302 18),(R u59 Z2178 59),(R u128 (R u127 Z3299 127) 128)⟩,⟨Z651,(R (R Z1473 u31 31) u61 61),Z2359,Z3632⟩,⟨(R Z828 u72 72),Z1791,(R Z2694 u114 114),Z3874⟩⟩,⟨⟨⟨Z293,Z4050,Z293,Z293⟩,Z1132,Z2017,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z544,Z4167,Z544,Z544⟩,(R u59 Z1345 59),Z2229,Z3382⟩,⟨Z694,Z1509,Z2379,Z3697⟩,⟨Z960,(R u98 Z1837 98),(R (R Z2752 u119 119) u125 125),(R (R Z3909 u8 8) u72 72)⟩⟩,⟨⟨⟨Z346,Z4074,Z346,Z346⟩,Z1189,Z2093,Z3091⟩,⟨Z565,Z1394,Z2265,Z3493⟩,⟨Z722,Z1546,(R Z2483 u111 111),Z3763⟩,⟨(R u82 Z998 82),Z1887,Z2795,Z3934⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
