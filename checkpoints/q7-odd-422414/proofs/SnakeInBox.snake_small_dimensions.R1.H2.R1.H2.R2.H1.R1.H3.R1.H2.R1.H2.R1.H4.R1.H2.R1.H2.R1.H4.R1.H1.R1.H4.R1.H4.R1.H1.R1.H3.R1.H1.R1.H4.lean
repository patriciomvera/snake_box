import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s790427 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 103366643761306) (lf 3227941) (lf 9518817198302440800262)) (node (lf 14161240211) (lf 129206509478091) (lf 95667712540696) (lf 14161240211)) (node (lf 88521357615255) (lf 1558296054712647706) (lf 113261375242286) (lf 88521357615255)) (node (lf 8633859947400709554314) (lf 139104396091627) (lf 15033221216) (lf 8633859947400709554314))) (node (node (lf 11208417415) (lf 16980091037) (lf 3440987) (lf 11208417415)) (node (lf 1253401) (lf 5436465167) (lf 10940022812) (lf 1253401)) (node (lf 53328528777233) (lf 123709890978005) (lf 15369453626) (lf 53328528777233)) (node (lf 11879702701) (lf 876591) (lf 131957099724906) (lf 11879702701))) (node (node (lf 95118293082253) (lf 1630403) (lf 3449251) (lf 95118293082253)) (node (lf 87421711769739) (lf 132506252353741) (lf 13087522846) (lf 87421711769739)) (node (lf 8264866511433774596240) (lf 1585320401323032608) (lf 16107724912) (lf 8264866511433774596240)) (node (lf 1482805) (lf 1666395641519816786) (lf 1482805) (lf 1482805))) (node (node (lf 113811198828687) (lf 98531217785703672605851654) (lf 102264245534736) (lf 113811198828687)) (node (lf 8043618172539944263826) (lf 14564368533) (lf 13825064995) (lf 8043618172539944263826)) (node (lf 11342766215) (lf 7047274595) (lf 1876054) (lf 11342766215)) (node (lf 1515701) (lf 139104597410012) (lf 1515701) (lf 1515701)))) (node (node (node (lf 1204363) (lf 68723570745373) (lf 3522875) (lf 1204363)) (node (lf 954862087519248530) (lf 129206509461643) (lf 113259898847256) (lf 954862087519248530)) (node (lf 87971601793166) (lf 120960977617098) (lf 15369355310) (lf 87971601793166)) (node (lf 15906218155) (lf 139104127639725) (lf 138553498501216) (lf 15906218155))) (node (node (lf 900812294115631238) (lf 12685090993) (lf 3490145) (lf 900812294115631238)) (node (lf 7969822190145161576596) (lf 114363102445710) (lf 10469687324) (lf 7969822190145161576596)) (node (lf 10805829785) (lf 139103053766869) (lf 12483231802) (lf 10805829785)) (node (lf 11879702673) (lf 13503521123394619293742) (lf 16107061360) (lf 11879702673))) (node (node (lf 43433863553039) (lf 630857) (lf 3375485) (lf 43433863553039)) (node (lf 120407060603027) (lf 8265082710607389065360) (lf 123155906297886) (lf 120407060603027)) (node (lf 1466531) (lf 123709823844512) (lf 13825130574) (lf 1466531)) (node (lf 12685058197) (lf 68727597867123) (lf 12685058197) (lf 12685058197))) (node (node (lf 82209907429036952849055752) (lf 14564270279) (lf 123154966773776) (lf 82209907429036952849055752)) (node (lf 121506840682651) (lf 1540279456911474710) (lf 14631067738) (lf 121506840682651)) (node (lf 15637749927) (lf 66528037642343) (lf 933974) (lf 15637749927)) (node (lf 12416524441) (lf 3326211) (lf 12416524441) (lf 12416524441)))) (node (node (node (lf 873787397950750854) (lf 16980091067) (lf 3342663) (lf 873787397950750854)) (node (lf 87421443301523) (lf 14027432139) (lf 10201374744) (lf 87421443301523)) (node (lf 18144022470681) (lf 120410617757850) (lf 11677876270) (lf 18144022470681)) (node (lf 1433647) (lf 9298226494919463764140) (lf 1876082) (lf 1433647))) (node (node (lf 10403029131) (lf 103366442483872) (lf 3244397) (lf 10403029131)) (node (lf 1269787) (lf 53331750363153) (lf 10469818396) (lf 1269787)) (node (lf 10805813401) (lf 139103322218701) (lf 1597526) (lf 10805813401)) (node (lf 11879653521) (lf 7584161873) (lf 16912449656) (lf 11879653521))) (node (node (lf 96216999387271) (lf 1745091) (lf 3506557) (lf 96216999387271)) (node (lf 102815008776339) (lf 63228026216531) (lf 131951999451166) (lf 102815008776339)) (node (lf 1417385) (lf 106993846205060452603936802) (lf 13825261646) (lf 1417385)) (node (lf 12416606359) (lf 1693419988130267224) (lf 12416606359) (lf 12416606359))) (node (node (lf 6493974569610265067656) (lf 15638077641) (lf 131951059927056) (lf 6493974569610265067656)) (node (lf 6936696433977169445004) (lf 53332287348761) (lf 15704809578) (lf 6936696433977169445004)) (node (lf 8560118009301034123400) (lf 130307900137643) (lf 15369715802) (lf 8560118009301034123400)) (node (lf 1414163272302936090) (lf 3522833) (lf 1414163272302936090) (lf 1414163272302936090)))) (node (node (node (lf 11208302727) (lf 12685058205) (lf 3424599) (lf 11208302727)) (node (lf 10268893319) (lf 15906513101) (lf 10201481240) (lf 10268893319)) (node (lf 53328528793625) (lf 68725718605853) (lf 113262180548666) (lf 53328528793625)) (node (lf 96768768688270) (lf 925775) (lf 16107044966) (lf 96768768688270))) (node (node (lf 11476885643) (lf 12349472928) (lf 3252619) (lf 11476885643)) (node (lf 32437673615379) (lf 123709085573321) (lf 138548935098396) (lf 32437673615379)) (node (lf 10805780625) (lf 9298167940976408625308) (lf 835651) (lf 10805780625)) (node (lf 1466419) (lf 132506990739632) (lf 1466419) (lf 1466419))) (node (node (lf 113811198697611) (lf 1745101) (lf 85771570872336) (lf 113811198697611)) (node (lf 120409073901723) (lf 14832804051) (lf 11677319203) (lf 120409073901723)) (node (lf 1876141) (lf 1876195) (lf 13825409102) (lf 1876141)) (node (lf 1368215) (lf 1711436585663037500) (lf 1368215) (lf 1368215))) (node (node (lf 10403094675) (lf 15638012041) (lf 85772107743256) (lf 10403094675)) (node (lf 1288047087694594070) (lf 123709622395033) (lf 1335416) (lf 1288047087694594070)) (node (lf 129205167055019) (lf 129207784521898) (lf 14630666330) (lf 129205167055019)) (node (lf 102816351084699) (lf 3408159) (lf 102816351084699) (lf 102816351084699))))) (node (node (node (node (lf 1138823) (lf 102816283967642) (lf 3391803) (lf 1138823)) (node (lf 14161436819) (lf 129207314784459) (lf 102264782405656) (lf 14161436819)) (node (lf 88521357615247) (lf 1558296054712582170) (lf 11677646894) (lf 88521357615247)) (node (lf 8633913990596238000266) (lf 132507057873101) (lf 131956428636256) (lf 8633913990596238000266))) (node (node (lf 13356032135) (lf 139100905971869) (lf 3375457) (lf 13356032135)) (node (lf 31337759285257) (lf 114912858300559) (lf 95667980976156) (lf 31337759285257)) (node (lf 53328528744465) (lf 123709890977997) (lf 12483084346) (lf 53328528744465)) (node (lf 132503030849709) (lf 843855) (lf 15704408170) (lf 132503030849709))) (node (node (lf 1171471) (lf 1663171) (lf 3506553) (lf 1171471)) (node (lf 102815008792731) (lf 123709085556881) (lf 113260301500446) (lf 102815008792731)) (node (lf 811043) (lf 1585320401054597152) (lf 1597554) (lf 811043)) (node (lf 12416622771) (lf 1666395641519816754) (lf 12416622771) (lf 12416622771))) (node (node (lf 6420178585566483398790) (lf 113812943986823) (lf 13087408144) (lf 6420178585566483398790)) (node (lf 8043618172539944263818) (lf 16443482325) (lf 13825761358) (lf 8043618172539944263818)) (node (lf 11745419399) (lf 57731273482311) (lf 835670) (lf 11745419399)) (node (lf 1515689) (lf 139104597409980) (lf 1515689) (lf 1515689)))) (node (node (node (lf 1335435) (lf 12685107381) (lf 3350935) (lf 1335435)) (node (lf 1237015) (lf 8043708269824413548682) (lf 10201251864) (lf 1237015)) (node (lf 87971601760398) (lf 990912328639266970) (lf 11677777966) (lf 87971601760398)) (node (lf 12685025453) (lf 139104396091597) (lf 1876070) (lf 12685025453))) (node (node (lf 900812294652502150) (lf 12685090977) (lf 3514795) (lf 900812294652502150)) (node (lf 7969822186296669536392) (lf 113813011087502) (lf 119857237147676) (lf 7969822186296669536392)) (node (lf 123705863954585) (lf 139103053766861) (lf 138550948364346) (lf 123705863954585)) (node (lf 16174686383) (lf 1974385) (lf 16107110512) (lf 16174686383))) (node (node (lf 43433863667727) (lf 11953940565911115726914) (lf 3391869) (lf 43433863667727)) (node (lf 102814874558603) (lf 8855378520966094717072) (lf 15369224222) (lf 102814874558603)) (node (lf 1859747) (lf 123709823778976) (lf 119860592590926) (lf 1859747)) (node (lf 16443220149) (lf 139104664330421) (lf 16443220149) (lf 16443220149))) (node (node (lf 97316511015049) (lf 15638012103) (lf 15369109520) (lf 97316511015049)) (node (lf 103914386186389) (lf 1540279456911376406) (lf 15033720928) (lf 103914386186389)) (node (lf 12416589993) (lf 132506789159081) (lf 983126) (lf 12416589993)) (node (lf 1531963) (lf 3514795) (lf 1531963) (lf 1531963)))) (node (node (node (lf 4764917767) (lf 139100906021045) (lf 3342667) (lf 4764917767)) (node (lf 10268893331) (lf 14832738507) (lf 15369175064) (lf 10268893331)) (node (lf 18144022470673) (lf 1810525) (lf 11677925422) (lf 18144022470673)) (node (lf 97318524510351) (lf 9298240007367613317292) (lf 1876088) (lf 97318524510351))) (node (node (lf 10403045515) (lf 12617973936) (lf 3211631) (lf 10403045515)) (node (lf 32437673631771) (lf 62128917192721) (lf 131951865233436) (lf 32437673631771)) (node (lf 10805813393) (lf 123709890863261) (lf 14631329882) (lf 10805813393)) (node (lf 16174686377) (lf 132507057856721) (lf 16174686377) (lf 16174686377))) (node (node (lf 113810124972175) (lf 1679561) (lf 3539325) (lf 113810124972175)) (node (lf 120407194820755) (lf 119860996235458) (lf 10604134430) (lf 120407194820755)) (node (lf 1482921) (lf 125359560868002) (lf 128656685744206) (lf 1482921)) (node (lf 1515699) (lf 1693419988130136120) (lf 1515699) (lf 1515699))) (node (node (lf 7674638256168252850316) (lf 14027399305) (lf 9664610320) (lf 7674638256168252850316)) (node (lf 8117288054694580748428) (lf 66526426882073) (lf 16107044899) (lf 8117288054694580748428)) (node (lf 1400875) (lf 129758144512202) (lf 14630568026) (lf 1400875)) (node (lf 103916399648939) (lf 3522841) (lf 103916399648939) (lf 103916399648939)))) (node (node (node (lf 10134610055) (lf 16980091061) (lf 3539287) (lf 10134610055)) (node (lf 10671546515) (lf 15906611405) (lf 10201530392) (lf 10671546515)) (node (lf 53328528793617) (lf 68725987057749) (lf 12482953274) (lf 53328528793617)) (node (lf 96768768655502) (lf 925743) (lf 933990) (lf 96768768655502))) (node (node (lf 13624369291) (lf 581699) (lf 3375481) (lf 13624369291)) (node (lf 32437673615371) (lf 132505178595529) (lf 10940039198) (lf 32437673615371)) (node (lf 123705863905425) (lf 1843297) (lf 1597542) (lf 123705863905425)) (node (lf 12550840499) (lf 132506990543024) (lf 12550840499) (lf 12550840499))) (node (node (lf 96217938911367) (lf 1026937276964864194) (lf 86871082516496) (lf 96217938911367)) (node (lf 120409073868947) (lf 16443416787) (lf 11678277678) (lf 120409073868947)) (node (lf 1876149) (lf 1908965) (lf 138552290541646) (lf 1876149)) (node (lf 101167016493206) (lf 1711436585662906428) (lf 101167016493206) (lf 101167016493206))) (node (node (lf 10403111059) (lf 1663051) (lf 86871619387416) (lf 10403111059)) (node (lf 1288047087694594062) (lf 119311240331416) (lf 16912769148) (lf 1288047087694594062)) (node (lf 129204361715851) (lf 1941613) (lf 14630715482) (lf 129204361715851)) (node (lf 846779546229620890) (lf 3440927) (lf 846779546229620890) (lf 846779546229620890))))) (node (node (node (node (lf 1204359) (lf 1548349) (lf 3440955) (lf 1204359)) (node (lf 7748434236364146507923) (lf 129207314800843) (lf 10201096216) (lf 7748434236364146507923)) (node (lf 88521357582479) (lf 121510733373595) (lf 119858445107246) (lf 88521357582479)) (node (lf 11879686315) (lf 132507057873069) (lf 15033319520) (lf 11879686315))) (node (node (lf 1122313) (lf 139100905906333) (lf 3408225) (lf 1122313)) (node (lf 84628054252200188107210760) (lf 114363102478534) (lf 13087506460) (lf 84628054252200188107210760)) (node (lf 10805829789) (lf 139103322218715) (lf 131953878499386) (lf 10805829789)) (node (lf 11879702697) (lf 843823) (lf 15704457322) (lf 11879702697))) (node (node (lf 25840603766799) (lf 1728707) (lf 3539321) (lf 25840603766799)) (node (lf 120407194837147) (lf 132506252353737) (lf 10603905054) (lf 120407194837147)) (node (lf 1368227) (lf 123709890896033) (lf 1597560) (lf 1368227)) (node (lf 12685058227) (lf 1666395641519685682) (lf 12685058227) (lf 12685058227))) (node (node (lf 7600770206283894702214) (lf 109964519030918) (lf 113259361976336) (lf 7600770206283894702214)) (node (lf 8043618171440365453450) (lf 14832803989) (lf 1335382) (lf 8043618171440365453450)) (node (lf 783718705347707014) (lf 6913024071) (lf 15704342614) (lf 783718705347707014)) (node (lf 1515673) (lf 139104597278908) (lf 1515673) (lf 1515673)))) (node (node (node (lf 1597579) (lf 12685107373) (lf 3547567) (lf 1597579)) (node (lf 47830836387863) (lf 8634004080183119200394) (lf 119856968712216) (lf 47830836387863)) (node (lf 87421510402190) (lf 120960977617050) (lf 128654538260526) (lf 87421510402190)) (node (lf 15906250925) (lf 139104396091565) (lf 15705350250) (lf 15906250925))) (node (node (lf 5033385995) (lf 12685025441) (lf 3539297) (lf 5033385995)) (node (lf 7969822190145161576584) (lf 1712209) (lf 123155772080156) (lf 7969822190145161576584)) (node (lf 10805829777) (lf 139103322218709) (lf 13825065027) (lf 10805829777)) (node (lf 11879686289) (lf 7584194665) (lf 138554572243056) (lf 11879686289))) (node (node (lf 87420906365067) (lf 1646787) (lf 3416479) (lf 87420906365067)) (node (lf 120407060603019) (lf 8855446076609772716176) (lf 10604036126) (lf 120407060603019)) (node (lf 10773348927599370633250) (lf 123709555343520) (lf 123159127523406) (lf 10773348927599370633250)) (node (lf 9002857885867424759956) (lf 138554908639412) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 97317584773263) (lf 13490512009) (lf 9664512016) (lf 97317584773263)) (node (lf 121508719763613) (lf 1777753) (lf 835619) (lf 121508719763613)) (node (lf 15637815465) (lf 128108407095464) (lf 16912449622) (lf 15637815465)) (node (lf 1414163272303001642) (lf 3547567) (lf 1414163272303001642) (lf 1414163272303001642)))) (node (node (node (lf 9597689991) (lf 139100906021037) (lf 3359063) (lf 9597689991)) (node (lf 87421443301511) (lf 15906480331) (lf 10201382936) (lf 87421443301511)) (node (lf 53328528793629) (lf 68725987057755) (lf 138550143057966) (lf 53328528793629)) (node (lf 96218744414351) (lf 925803) (lf 16913309820) (lf 96218744414351))) (node (node (lf 11476787339) (lf 12617973920) (lf 3359091) (lf 11476787339)) (node (lf 50029859676187) (lf 123709085573325) (lf 10469916700) (lf 50029859676187)) (node (lf 123705863938193) (lf 8265136760400524181660) (lf 15033983072) (lf 123705863938193)) (node (lf 16174686353) (lf 132507057660081) (lf 16174686353) (lf 16174686353))) (node (node (lf 113811198713999) (lf 1745097) (lf 3383707) (lf 113811198713999)) (node (lf 102815008776331) (lf 116562394103954) (lf 10604183582) (lf 102815008776331)) (node (lf 1876137) (lf 827491) (lf 131955220676686) (lf 1876137)) (node (lf 1515687) (lf 1693419987324829752) (lf 1515687) (lf 1515687))) (node (node (lf 1812127763) (lf 15638143177) (lf 9664659472) (lf 1812127763)) (node (lf 8117414157133615939724) (lf 66526963769369) (lf 16107462768) (lf 8117414157133615939724)) (node (lf 102816082665643) (lf 129758144512170) (lf 128657491050586) (lf 102816082665643)) (node (lf 103916399648923) (lf 3522845) (lf 103916399648923) (lf 103916399648923)))) (node (node (node (lf 11208351879) (lf 12684992669) (lf 3359067) (lf 11208351879)) (node (lf 10671546503) (lf 1695823) (lf 138548666662936) (lf 10671546503)) (node (lf 18143888220177) (lf 68725987057741) (lf 119859250413626) (lf 18143888220177)) (node (lf 96218677297294) (lf 876647) (lf 983142) (lf 96218677297294))) (node (node (lf 13624500363) (lf 614467) (lf 3408249) (lf 13624500363)) (node (lf 50031738740763) (lf 132506252353743) (lf 95668115193886) (lf 50031738740763)) (node (lf 15100813465) (lf 1585320401323098192) (lf 15705071722) (lf 15100813465)) (node (lf 12550824083) (lf 132506722107568) (lf 12550824083) (lf 12550824083))) (node (node (lf 113810124955783) (lf 1630279) (lf 10939924496) (lf 113810124955783)) (node (lf 120409073868939) (lf 14832836821) (lf 12483584058) (lf 120409073868939)) (node (lf 1026919682631073954) (lf 1941733) (lf 14630469718) (lf 1026919682631073954)) (node (lf 1515577) (lf 1711436585126035516) (lf 1515577) (lf 1515577))) (node (node (lf 14161207443) (lf 99740291179273090748661770) (lf 10200834072) (lf 14161207443)) (node (lf 1288047087694561294) (lf 1794139) (lf 11677491246) (lf 1288047087694561294)) (node (lf 129205167022219) (lf 68727060930667) (lf 138553095848026) (lf 129205167022219)) (node (lf 103366643826858) (lf 3490079) (lf 103366643826858) (lf 103366643826858))))) (node (node (node (node (lf 1335431) (lf 68723570860061) (lf 3506491) (lf 1335431)) (node (lf 954862087250813074) (lf 120410416439435) (lf 13087473688) (lf 954862087250813074)) (node (lf 87971601793174) (lf 120410684874907) (lf 123156980039726) (lf 87971601793174)) (node (lf 12684992683) (lf 139104127639757) (lf 15033368672) (lf 12684992683))) (node (node (lf 900803498022609030) (lf 9298010295745849426076) (lf 3440993) (lf 900803498022609030)) (node (lf 6789122479188201341064) (lf 114363102478478) (lf 113260167282716) (lf 6789122479188201341064)) (node (lf 88521357598865) (lf 123709890977949) (lf 12483182650) (lf 88521357598865)) (node (lf 97318524493969) (lf 647215) (lf 138554169589866) (lf 97318524493969))) (node (node (lf 43432789811215) (lf 1859779) (lf 3219847) (lf 43432789811215)) (node (lf 102814874558611) (lf 132506252353681) (lf 119857371365406) (lf 102814874558611)) (node (lf 1400995) (lf 123709823844560) (lf 16913031292) (lf 1400995)) (node (lf 12685090997) (lf 2007157) (lf 12685090997) (lf 12685090997))) (node (node (lf 7600842263877932630150) (lf 14027399367) (lf 119856431841296) (lf 7600842263877932630150)) (node (lf 85837127537679366701088780) (lf 1540279456911474758) (lf 14630469667) (lf 85837127537679366701088780)) (node (lf 11879653543) (lf 1908841) (lf 16107044950) (lf 11879653543)) (node (lf 12416622745) (lf 139104060407996) (lf 12416622745) (lf 12416622745)))) (node (node (node (lf 1335443) (lf 12685107357) (lf 3342661) (lf 1335443)) (node (lf 47830836371463) (lf 8634058123378647646346) (lf 123155503644696) (lf 47830836371463)) (node (lf 1318945) (lf 120960977551514) (lf 131953073193006) (lf 1318945)) (node (lf 15906349229) (lf 8855504637150434525356) (lf 16108003440) (lf 15906349229))) (node (node (lf 9597722763) (lf 12416589985) (lf 3195235) (lf 9597722763)) (node (lf 7969822190145161560200) (lf 53331750412305) (lf 15369207836) (lf 7969822190145161560200)) (node (lf 15100813471) (lf 123709890928797) (lf 13826023502) (lf 15100813471)) (node (lf 16174686381) (lf 7584194641) (lf 16912449650) (lf 16174686381))) (node (node (lf 87420906365063) (lf 1679555) (lf 3441021) (lf 87420906365063)) (node (lf 120409073885339) (lf 1728595) (lf 128653464518686) (lf 120409073885339)) (node (lf 1482915) (lf 63229100089443) (lf 15369617486) (lf 1482915)) (node (lf 12416606375) (lf 134705476960436) (lf 12416606375) (lf 12416606375))) (node (node (lf 114909770817679) (lf 14564335817) (lf 128652524994576) (lf 114909770817679)) (node (lf 121508719730837) (lf 66526963769431) (lf 1335398) (lf 121508719730837)) (node (lf 15637881001) (lf 1925227) (lf 123159932829786) (lf 15637881001)) (node (lf 1414163272303001626) (lf 3383707) (lf 1414163272303001626) (lf 1414163272303001626)))) (node (node (node (lf 10134560903) (lf 139100906021021) (lf 3408215) (lf 10134560903)) (node (lf 10671562903) (lf 14832771277) (lf 131951596797976) (lf 10671562903)) (node (lf 18144022437905) (lf 53332555816989) (lf 13087752250) (lf 18144022437905)) (node (lf 96768768688294) (lf 925799) (lf 15704342630) (lf 96768768688294))) (node (node (lf 13624270987) (lf 12617908384) (lf 3424627) (lf 13624270987)) (node (lf 50031738724379) (lf 132505178595533) (lf 10469965852) (lf 50031738724379)) (node (lf 15100813469) (lf 9298154428528259072156) (lf 1876163) (lf 15100813469)) (node (lf 8855234388183685070992) (lf 132506990739664) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 113810124955787) (lf 1876169) (lf 83572547584016) (lf 113810124955787)) (node (lf 120407194820747) (lf 14564368595) (lf 138549069316126) (lf 120407194820747)) (node (lf 1482925) (lf 893029) (lf 13825359950) (lf 1482925)) (node (lf 1466519) (lf 1711436585663037532) (lf 1466519) (lf 1466519))) (node (node (lf 10134659219) (lf 14564270217) (lf 138548129792016) (lf 10134659219)) (node (lf 10551681742394114621454) (lf 123709622493337) (lf 1335410) (lf 10551681742394114621454)) (node (lf 129205167038635) (lf 129758144315562) (lf 131956025983066) (lf 129205167038635)) (node (lf 103916399583387) (lf 3359007) (lf 103916399583387) (lf 103916399583387)))) (node (node (node (lf 13355835527) (lf 16980091053) (lf 3391835) (lf 13355835527)) (node (lf 711652314142883974) (lf 5436465223) (lf 86871887822876) (lf 711652314142883974)) (node (lf 53328528777241) (lf 68725987057693) (lf 123157785346106) (lf 53328528777241)) (node (lf 1450033) (lf 876623) (lf 16912449638) (lf 1450033))) (node (node (lf 42333143965709) (lf 811075) (lf 3424633) (lf 42333143965709)) (node (lf 87421711769747) (lf 132505178595473) (lf 102265185058846) (lf 87421711769747)) (node (lf 15100813457) (lf 1585320401323098144) (lf 16107044931) (lf 15100813457)) (node (lf 837768498751226002) (lf 64329148424243) (lf 837768498751226002) (lf 837768498751226002))) (node (node (lf 113811198697607) (lf 56630687948871) (lf 95667175669776) (lf 113811198697607)) (node (lf 8043492070650799079562) (lf 16443449557) (lf 1597603) (lf 8043492070650799079562)) (node (lf 11745435815) (lf 2007269) (lf 15033172054) (lf 11745435815)) (node (lf 66524279021593) (lf 139104127525053) (lf 66524279021593) (lf 66524279021593))) (node (node (lf 12013756563) (lf 120410416455883) (lf 10939990040) (lf 12013756563)) (node (lf 1288046537603203086) (lf 1558296054712647754) (lf 13087653934) (lf 1288046537603203086)) (node (lf 6862972516324592599178) (lf 110016382146554406048989228) (lf 15369764960) (lf 6862972516324592599178)) (node (lf 103366643826842) (lf 3522847) (lf 103366643826842) (lf 103366643826842))))))
set_option maxRecDepth 65536 in
private def p790427 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ce1cb83990aa1 0x16d61558267054d 0x16de2cc839b0a15 0x16dc1cb83a50a1d) (w 0x16e622a83f68b6f 0x10fa2ddc03500c5 0x110421345bd8882 0x10fe1a1843f0b7f)) (q (w 0x108a2e0c36907a1 0xacc23645c38b72 0xa1418445c58b32 0xffe1f683fe8b8f) (w 0x17262bb83170965 0xd0a2e5c25d0555 0x16622e6c2b30246 0x3ea2e7c395073a))) (q (q (w 0x9ac1b645d1817a 0x1756097810a8ba7 0x5722ebc381076d 0x113421245d983ce) (w 0xaf41a645db8896 0x14c427280108bbb 0xfbe1f784488a63 0x8e2214c42b0851)) (q (w 0xb141a6442b8366 0xfbe1f783f68bbf 0x32606480cd0021 0x108c066c4550839) (w 0x100e226840287ef 0x32428e441d87f2 0x42064c51709ba 0x32c274c53309d2)))) (q (q (q (w 0x32606480cf018e 0x42299c0cd0891 0x422a3c4fb0a8e 0x42275c4eb0a6a) (w 0x89a26ec51709ba 0xcb412d45178316 0x63411b43318662 0x176229ac21f07ce)) (q (w 0x1842a545d983d2 0x2407045e18a0a 0xad412d40e181c6 0xad6220841881c7) (w 0x179617585e387f6 0x29a20ac4550829 0x8da2f3c1e5012e 0x96a2f4c21f0342))) (q (q (w 0x1054211432b8656 0x17b6226844a8bd7 0x5721f5c3eb07f9 0x1394281820b034a) (w 0xff60c5851b0ac2 0x57207bc5e501ed 0xf8a272c56109ca 0x5722b0c35d06be)) (q (w 0x65a27dc59509f6 0x6ac11945ef82f2 0x17ce226841e8be3 0x17de18085f5882e) (w 0x17e62ad82bd0b59 0x87c2fdc1af046d 0xb9407780888bfb 0xdc03140ef8392))))) (q (q (q (q (w 0x9922ffc2a9054a 0xa4c12d46018482 0x180e1a582a50486 0x1502302c5e501f9) (w 0x3ba303c53b072e 0x2bc056834900ee 0x1e4075808880ef 0x1dc08382e10392)) (q (w 0x4f411a80970bce 0xe8c261407783ca 0xb442b94089899a 0xe7c26740ad8b36) (w 0x13fc00840eb8986 0xe8c2b140ef89b6 0x138c00845e78a92 0x5140b244e38a5e))) (q (q (w 0xee4138836c82cb 0xe5c2d046098776 0x6940cd460b873a 0x2cc258460d82be) (w 0x7f2307c523099a 0xef2308c20b0376 0x143a309c26f04ea 0x1432287c5a10742)) (q (w 0xe56287839b072a 0x143e28182ef0a25 0x12b42c483190add 0x61c0c783768b43) (w 0x95412c82cc86ef 0x10de22084368c2b 0x89a21ac4550869 0xd741c84441838e)))) (q (q (q (w 0x11562f6843c8723 0xa230bc3c909a9 0x185c26b427784ee 0xa9c13386008c2f) (w 0xc14386198556 0x3140928108850f 0xce616c83388c37 0x54c0d982270465)) (q (w 0xfb4204461d82a2 0x52c1ac835287db 0x187e18f83d68813 0xb22310c2850555) (w 0x188e1dc83bb04e2 0x189601a803706f1 0xf82313c38106e9 0xca419546298702))) (q (q (w 0x61c0c581988653 0x18ae0f182328657 0xeda316c2110401 0xb8c1f3462f86f6) (w 0x90c12283108c63 0x18d609781068c67 0xd1a31bc3c90ab5 0x1840774639857a)) (q (w 0x16c271463b80ba 0x1784069863b0a02 0x16e08581070066 0x9b6136826b02e1) (w 0xdb22f0c061054d 0x18f61db83bb02da 0xf4a20bc44d082d 0xae4071463f85e6)))))) (q (q (q (q (q (w 0xae603082aa81c7 0x42320c2bd0549 0x8da23fc48708fe 0x96a321c239038e) (w 0x1340844645858a 0x42403d85d48c8f 0x192e04d81068c93 0x62c11a464d81a6)) (q (w 0x9bc1a4464f8472 0x9b413246518696 0x194e159834284db 0xcfa32ac2850549) (w 0x196607c86578b86 0x196e18882930619 0xfe232ec08d01f1 0x10740f8444d889a))) (q (q (w 0xd0a32fc0b30cba 0x3e22f5c2eb0bd6 0x4c411a4661817a 0x107e226841e8cc7) (w 0x113617c82f704b5 0xd0a160c2c10c89 0x2cc07c45c38b86 0xbd421f83d48c8b)) (q (w 0xbc42f2436986d2 0x11e221fc65d011a 0xa9a2f2c4570226 0xcfa01dc03b0066) (w 0x104a1fbc30107ee 0x413e83e90816 0xe1e1c3837284fb 0x104e20c85bf067d)))) (q (q (q (w 0x106617485e301f9 0x59207cc5c301f1 0x88411a416782ce 0x145410b84a28b7f) (w 0x198a10bc315062e 0x103c12545c3841e 0x112c20b82ea8497 0x105e0138170881f)) (q (w 0x422225c5d90471 0x7c15245d9806e 0x81c0f7401f854e 0xef40b7823883df) (w 0x7c132416f8366 0x4bc25e4265854a 0xd2409f82ca8ccb 0x6d422542cb868e))) (q (q (w 0x46c08c845f0902 0x112e28484db021e 0x8e226dc2b505d1 0x4f42404667876a) (w 0xa0614082648cd3 0xc22335c25b01c6 0xc42336c2830646 0xbcc33440dd81ba)) (q (w 0xdcc01e828a8cd3 0xb741a6466f86ea 0x61c0bf46718696 0xd9c1e8467383e6) (w 0x19de10883e68ceb 0x6fa204c2470811 0xd7c1e741bf8292 0x5fe0a3817e879f))))) (q (q (q (q (w 0x6020c1c1470305 0x90c1454181828e 0xb4e12282d28517 0x174a122c24505a9) (w 0xd7c1e642d586b6 0xa3e121828e86bf 0xa321c7c35d071d 0xd741c9428d8486)) (q (w 0xdb61ad836c8727 0xd4a1e6c0570c75 0x52433943538296 0xdfe1ab837e8ba7) (w 0xd4211dc23b04c1 0x15c14341438286 0x986120826c80af 0x198211ec23d04f9))) (q (q (w 0xfa4000426d822e 0x536200814c8003 0xfc213ec4330751 0x10341f94287881a) (w 0xea620683f486a3 0x5321f4c447085d 0x102c000414d8872 0x5160a280108003)) (q (w 0x420a7c14f0021 0x51c008414b8296 0x5260a48010828f 0x421f8c4bb0021) (w 0x13dc00843f389de 0x100627a801087eb 0x42205c4a10021 0x13c4008440d89f2)))) (q (q (q (w 0x4622e8010885f 0x572003c00702b9 0x3c0ae400b8016 0x57626f815c801f) (w 0x50e1aa823f0285 0xd4a0b4c16905a9 0x91c0a5423f848e 0x57629b815c8297)) (q (w 0xfca16ac4c107e1 0x150c1fa43538a76 0xfc62a0840086ab 0x10321f9c4a50815) (w 0x14f421743f58a8a 0x4623180108803 0x10fa205c1110cbd 0x974152440d8232))) (q (q (w 0x5441b683bc885f 0x18f4219c391031a 0x7be05b81ee8873 0x10fe00580070291) (w 0x602223c3130695 0x7fc0fe81570072 0x118e07d84bc88bb 0xaa41528037051d)) (q (w 0xef40c68390851f 0xbc07944a1876e 0x8da079c0c10212 0xfbc1ee44a5843a) (w 0xb0c09a834a87df 0xd40c042c38666 0x3c00380ee8977 0x79c0d784df8016))))))) (q (q (q (q (q (q (w 0x142411a823703d2 0x128c05a865c89df 0x43c09e81370902 0xfec17984da89e3) (w 0x2c4167830c89b7 0x120227ac65d05d2 0x144c28182f303ca 0x113c0ee85bd07a6)) (q (w 0xdec1da83d70472 0x144c1e484ff0cde 0xed615e84090a22 0xed427bc39d0a19) (w 0xd1419685150626 0x96c19085b70a16 0xf5a196c4ff0a12 0x14cc180434586f6))) (q (q (w 0xc042fa82e8876b 0x13e616882f3011a 0x12f424080b50a06 0xc4c1a6812f027a) (w 0x141419784a305ba 0x142412d85110642 0xb76289832d09fe 0x2d432e841f0601)) (q (w 0x4bc09e84bd0902 0xdec1dd432d821e 0x2dc1da83da865f 0xefc18043b5840e) (w 0xeea0f7c3db03de 0x6241c943bf870a 0x14ce1b98379083f 0xb44278808d09b5)))) (q (q (q (w 0x4f4240812f097a 0x740a244db8a06 0x23408b841889e3 0xb741a4453785e6) (w 0x774333866e8a77 0x10ec1ce83d30a1a 0x142c12f82e7082a 0xbf428484ff047e)) (q (w 0x143229ec2bd0a02 0x14541f08381073e 0xaf429e85010792 0xb7c17682dd0ce2) (w 0x142412d850305a2 0x144c29d851109fe 0xd941e042df8b6e 0x136c16f436585ce))) (q (q (w 0x42a16fc5110a26 0x11c07b404f809e 0xb7416540f784be 0x14ee2e383948597) (w 0x2c418782850729 0xba420d83ff0cba 0x4f42408665011a 0x19a4165853b059e)) (q (w 0xb741a4810f0a06 0xec00f80ee8597 0xb2c2894307860e 0x142a165c2df0a0a) (w 0x12f4179808d01ee 0x43c09e812f0902 0x18e4280830d0162 0xd1c163845f0692))))) (q (q (q (q (w 0x11c29b441b85ba 0x4f40978481097a 0x18e4280841b059e 0xd1c163845f0692) (w 0x144c165850305ba 0x1972165c2df0a0a 0xe8c285441b822e 0x142a29dc5010a6f)) (q (w 0x171c286c50d073a 0x141416582d70a76 0x13fc284825b05be 0xc641da42cb85ba) (w 0x35c06980ee85bb 0x6bc106823681a7 0xb7e142853281df 0x7be18c80b703dd))) (q (q (w 0xf3a1dac1cb07cd 0x79433141cb8396 0x72c1f34533841e 0x142426f41cb87c2) (w 0xc4c10b83e687c3 0x8e40f483e0842f 0x10c41bf44df8436 0x10c622584bc86ff)) (q (w 0x884225c1b5046d 0x48c08f845f0946 0x884277453b821e 0x7a40f383e08a7b) (w 0xeec13883b883d3 0x15060da83bc84e3 0x117c0da84df09dd 0x14ec240810f0242)))) (q (q (q (w 0x86c0d883e089bf 0x14d411a82390a8b 0x17d6087812108be 0xe0e1c1828306e5) (w 0x4cc31cc1b50471 0x17d40f484808c77 0x176c19f45f5823e 0x33c0ff465f87b6)) (q (w 0x9bc13a85d6819f 0xc3c040824484df 0xc8c141866d0ccb 0x5dc1c9466784b2) (w 0xf02334c37906e6 0xe2c0e541438286 0xde414d841e8397 0x176c1ee438b86e6))) (q (q (w 0x17d629a85f4883f 0xe1a332c6650611 0x8541f343878506 0x2342f5466d8712) (w 0x8941f345eb8232 0x964165466f8712 0x8941f0467384aa 0x19bc25142238446)) (q (w 0x96a112c313062e 0xab4317466f852e 0x108c224833d07ae 0x104038462f862a) (w 0x19e61c683e28083 0x10ba33dc20d0465 0x81c0f7442f84f6 0xb9c21782fe83df)))))) (q (q (q (q (q (w 0x1992217c415019a 0xb7e16f838b04b2 0x117c06280530211 0x47c09184bd0946) (w 0x118a33ec10f0232 0x8ea33fc043079a 0x411e84110492 0xc04009802d00ea)) (q (w 0x4e17482e705fe 0xc4405880d308c5 0x97402182e7059e 0xb615282a7003e) (w 0xdca03ac18902fd 0xe241f140d38812 0xb8c16d85c68477 0x92614282de847b))) (q (q (w 0xf5a048c0910799 0xb6e1e483d1075a 0x18ba009c2d10025 0xd415342df8cea) (w 0xb7a1d6c28906f2 0x10d41b242df8876 0xb441e482df082a 0x10d41f4814286cb)) (q (w 0xf241b282df04fa 0x34a0a1c2d10756 0x16f416d427d84f6 0xcf421284270bda) (w 0xc3c040830685b7 0x172a16fc2850b8e 0x2c404082e70cfe 0xa142e3830f059e)))) (q (q (q (w 0xd961e483da860f 0x8e411a81ad0a89 0xd161a2851487d3 0xf421f4c13907d1) (w 0xebc1d883d708aa 0x10ba16dc3c905b6 0xd141db43af85a2 0xf4415683670bae)) (q (w 0x108c21d8449067a 0xdec14280d2868b 0x14040a183d70a0a 0x144421285ed06de) (w 0xca411e862881a7 0x4c1b083c08287 0x96c0a1850505a2 0x14542eb82b70576))) (q (q (w 0x16f41e8836701a6 0x13f428484ff084e 0x10541b7850109b2 0x14441a28435019a) (w 0xddc02d843081a7 0x97417584ef0116 0xa1433e82a50902 0x16e08785010a0a)) (q (w 0xcfc19e82ad075e 0x14041a2841501a6 0xbfa069c5110a6e 0x50e06682d104fa) (w 0xca415d805b0059 0x10540a18505050a 0x13fc216842307fe 0xe0428885010a12))))) (q (q (q (q (w 0x88c26f84a2805b 0x175c1dd816d0316 0xb419f833d055a 0x14541c0862907c6) (w 0x16dc06983c70792 0x140c28885130a6e 0xfa2016c5070a1e 0xb4286405b83d2)) (q (w 0x34e0998234805b 0x10ca0a1c2530501 0x128a0b6c63d052a 0x120408781210a7a) (w 0x33400941e98a76 0x4e19f8423082a 0x922111c37b06e5 0xc1a11ec3950812))) (q (q (w 0x10b421183ff082a 0xb7c15685070686 0x14dc280802d0626 0x1414281850f04fb) (w 0x1434283802d062a 0xa240bf42818a2a 0x89410b837306ea 0x140420485b70702)) (q (w 0x141c01682810a6e 0x9640e542178a0a 0x85e10b850c8397 0x13dc10b827d0a05) (w 0x143c28342178a16 0x9641c74217842e 0x5bc10e83e0844b 0x41a0b7c4ef0432)))) (q (q (q (w 0x12f4062861b0122 0x19f4240810f0236 0x31616f850c8123 0x145418a85050626) (w 0x14dc2808507005a 0x9f415f823c84fb 0x14dc280809108be 0x128c18a8505042e)) (q (w 0x141c0168515063e 0x246048845e84fb 0x16a140c2d105d1 0xb44173405b8a6a) (w 0x1204087816e856f 0x128c2db82bf0a76 0xb413e8505062e 0x141c10b85370a02))) (q (q (w 0x85c2db81e908be 0x16a0b7c27d0a0e 0x43c2fa405b821e 0x19f402d848083d3) (w 0x9f40b785370a02 0x141c0168313042e 0x5bc0f484a30122 0xc4c28385370a02)) (q (w 0xb613e8217005a 0x17cc17f82d10a21 0x12f404680fd07f2 0x15042db405b8a06) (w 0xd3416182cb04ea 0x14dc280867301c6 0xb409a84ff0a12 0x23416884188123)))))))) (q (q (q (q (q (q (q (w 0x38c09b834a826b 0x14dc280802d0ce6 0x192a0b7c4ff0a12 0x7a61e680bf817e) (w 0x1204282831300b6 0xaa40218327089a 0xd3413482a504f6 0x38c0b783330596)) (q (w 0x14dc280802d0ce6 0x12f202dc4ff0a12 0xaa402d811703d2 0xd3422682690902) (w 0x14dc280867301c6 0x24422f84ff0a12 0xb40b783330596 0x99202dc02d026e))) (q (q (w 0xd2c19b82530526 0x1404016867301c6 0x16c27f85090a6e 0x140c168832c8123) (w 0xb428283190122 0x16e28a805b0946 0x9d413486550941 0x142433980e30596)) (q (w 0x914185409189fe 0x4ec03180090076 0x7c15382fb0256 0x94c191827f0696) (w 0x19cc07185b70122 0x142429b8501005a 0x16ea004c05b09fe 0xef41bc806d025e)))) (q (q (q (w 0xa94153826b0812 0x19cc0718285003e 0x16dc28684ff0a12 0xd341a383230596) (w 0x19cc071805b0012 0x142429b8501005a 0x72a004c51109fe 0x13fc28482cb0662)) (q (w 0xa3a00fc02d0012 0x7c129826904de 0xb433980e30b6e 0x13fc28485370a02) (w 0x136c289401f8012 0x7c288834d0a0a 0x13fc284867301c6 0x7e01685370a02))) (q (q (w 0x2400f83250189 0x13fc284867301c6 0x2601685370a02 0x197a00fc41f067d) (w 0xf82016c31f0242 0x81c1ee403b83c2 0x2e405d800080b7 0x18e18b83f68003)) (q (w 0x1b615b82d10bed 0x20618780810611 0xa2a048c08d0c09 0x2e61bc8375052a) (w 0x2ee10c81e70469 0x8d2062c1ad0949 0x1540cd413b8432 0x72e2de85c082df))))) (q (q (q (q (w 0x79e100807f03f9 0x127a0f4c0b501f5 0x68c30442178242 0xb6433741a382a2) (w 0x672137c311061e 0xdca0cec147028a 0x9ba03ac37900ea 0x99e15582a704ce)) (q (w 0x19ea137c2970599 0xb641874275835e 0x180206ec0dd048a 0x9ac300427d8576) (w 0x9fe0e281be84d7 0xde2145c34f0785 0x116a147c375052a 0x1192024c0490096))) (q (q (w 0x12602484c3008a 0x146426180b3094d 0x134405984b2852b 0xc7c19f42978a4a) (w 0x2c0038354856f 0x68400342c38b22 0x1c26e42cb834a 0x65a16cc5210016)) (q (w 0x2c0038147028a 0xcc278414582ba 0xfda16fc199032e 0x3c16c42e785a2) (w 0x79e0f382de85b3 0x8020a2c00f0289 0x2c16a41e783ce 0x132c00784cb000e)))) (q (q (q (w 0xf8c17183ce85ff 0xe42183c3e705c7 0xa661dc83bd0532 0xc2616883c905b9) (w 0xc8e00e806102c9 0x7f2041c0830621 0x8fc0e98375031e 0xb4416e417782ee)) (q (w 0xe24171866c847f 0x49c0274215842a 0xb7631883ce824f 0xd7a171c38d0345) (w 0xc5c25c42dd85ba 0x4ac0854329862a 0xcb615983688257 0xa36188865b0519))) (q (q (w 0xca4255831f0af9 0xcc631b85568653 0xcce23b83c908e5 0x80219ec3c90af1) (w 0xd1606a8109006a 0xe3a1a7c4130501 0x95419b429b8536 0xca42d0433784a6)) (q (w 0xd7e19b86508653 0xa6e1f1829b07c9 0x8600d80210335 0x60a1b4c39d0999) (w 0x8ca1bbc19b006a 0xed4314438f8422 0xb041a343b18702 0xed60d9838e868f)))))) (q (q (q (q (q (w 0x120a1dbc285054d 0x18221e6c52905e6 0x123a1f2c159031e 0x161a1f3c2ef05e6) (w 0xf9e1f3849b05e2 0xbd62af82f50915 0xfa60d281e30471 0xbd61f382f50ad5)) (q (w 0xf9e0d0821f0465 0xa201ac035032d 0xbbc26a441184e6 0x86417f4413898a) (w 0xd40cd4419843a 0x94c22685de806b 0x6cc0d782fe883f 0xc4c1868328885f))) (q (q (w 0x2ee09880ba861b 0x49a218c00f087d 0x5641714095812a 0x5de0ac8176824f) (w 0x17aa10ac1570429 0x57421842e385e2 0x68e0ac81a28863 0xb9a16cc52105b1)) (q (w 0x99a173c317016e 0x86c1194267850a 0xabc23b443383c2 0xabc253443f8ab6) (w 0x94c1b642af88b2 0x78411942538722 0x51222fc14508ab 0xd1a231c1e303c2)))) (q (q (q (w 0x9f415c4337866e 0x78c01d427d8bc2 0xd6c1ae83b88077 0xee4138836c8573) (w 0x156c12f859e868f 0xee60af860886b7 0x1400d827f03b5 0x1196312806484ff)) (q (w 0x81c240c3c90059 0x128630b84d28917 0xdd41b9803d02fd 0x5fe09285be807b) (w 0xeba09dc1250275 0x2740ce4447888e 0x106411a44a38136 0x132e1038364894b))) (q (q (w 0xa3e1ba828f0725 0xd4a1c9c07f03b5 0x684165800b001e 0x2740ed42cb834a) (w 0x78416544d982c6 0x3c1fa44db8b16 0x137e2c980070016 0xe00182890c31)) (q (w 0x16142b782810abd 0x15a41e4856c8513 0x13c60f981da89df 0x13de15f82bd0281) (w 0x13f6106820b0289 0x13fe1dd82a306e5 0x76a22ec20b08b9 0x16002807b02ca))))) (q (q (q (q (w 0x18aa280c3810ced 0xb7433c45038366 0x6240fe438d871a 0x74c0fe450583a6) (w 0x13e618c84f88a0f 0x1652231c35908c5 0x14262c985910792 0xfd42a383c90585)) (q (w 0x1424003800b001e 0x2c007814a8a13 0x10c20a5c359000e 0x68433d43598376) (w 0x16b41e485a88a17 0x65c0af84fc8a1b 0x69411981f30466 0x20c0ff450f82aa))) (q (q (w 0x93c334408381b6 0xbfa06dc2470486 0x8e4106820b0362 0x43c090845b046a) (w 0x83c06381fa8487 0x14461798280848f 0xa6c1838225079d 0x94e1298298844b)) (q (w 0x12f414dc3a50999 0x82c17f815f079f 0x5c01344bd841a 0x6cc1de8171058a) (w 0x13dc19783d8802f 0xf4421e80890bda 0x11ec179801706ce 0x6cc11c813d027e)))) (q (q (q (w 0x5c1cb84d0802f 0x176c1b24017899a 0x90c209831f067e 0x127c10280170992) (w 0xbfc0f184d3041e 0x1314250820d0416 0x76c10884d709aa 0x82c17f81e3097a)) (q (w 0x143c1e74017841a 0x83410582ff03c6 0x9041324017802e 0x7fa013c2850caa) (w 0x176418841718426 0x3c23f421381ae 0x124c00384930016 0x2c00384008483))) (q (q (w 0x51a121c58d001e 0x138a197c00f000e 0x153c007800b000e 0xe941d08596879f) (w 0x174405984aa8803 0x8440fe441381f6 0x124e15c814488ff 0x2c007800709d5)) (q (w 0x48408f84568943 0x12fc046851a8243 0x15fc25044bd8906 0x12fe00383528943) (w 0x13162c5800b001e 0xb0a271c21b0469 0xe842a942c3801e 0x98c154450f874e))))))) (q (q (q (q (q (q (w 0x3ea071c0e300ba 0x92a131c0bd008a 0x14c2125c31d0636 0xc541a040c7818e) (w 0x30606086468637 0x13920a6c14d06fd 0x3fa18ec219043a 0xc6a07fc1f1083a)) (q (w 0x70c2f841f18566 0x9cc1de41c3838a 0x6413b427984f2 0x71c0e480a9014e) (w 0x29e1cb85628033 0xa9a054c39d0ac5 0x1392137c5b504de 0x6bc1df4277843e))) (q (q (w 0x9de10d8276854f 0x65a18dc3810775 0xe9c2a443418772 0x54c00c81da86ff) (w 0xf2425c4019838a 0x182c2cb41c5896a 0xe7c2ab43b98b9e 0xb441e2439f8b46)) (q (w 0xf161ce85a4877f 0x92e1a182b10495 0xac626882db09a5 0xb6e1d383a50aa1) (w 0xd3a05ac0b50cb1 0xe94009441d862a 0x152c2ab83150742 0x3f225ac52d09c2)))) (q (q (q (w 0x156a270c08d0096 0x12d600483a7096a 0x69e0d3815f0335 0xcbe0ae800b065d) (w 0x2d2289c5e30501 0x164416140b5862e 0xe9c1cd85548587 0xf161e2859c862f)) (q (w 0x158a063c0cb018d 0x3c1f940cb85de 0xfc228ac00b000e 0x14860058007001e) (w 0x14b62d383150ae9 0x158411281b30861 0x87c1c642258422 0x45408d84588a6b))) (q (q (w 0x14ac2e884d68a6f 0x54c0ab81b68a77 0x151609c86388a7b 0x85e29b821708b5) (w 0xfc229bc1130959 0x1c27445498736 0x11e2274c00f0016 0x127a2a7c119022a)) (q (w 0x153e2a7847b023e 0x8d411981b50281 0x14862c785208aa7 0x12fa274c57109d1) (w 0xcbc23f44bf8016 0x15d62b0857186b2 0x48423c812308b1 0x90408f85148243))))) (q (q (q (q (w 0x16b415384fa8aff 0xe6c15683150a5a 0x108c1a1833f0742 0x1182153c2fd0b72) (w 0x197217ec0fd008a 0x12da14ac489052a 0xc7c2ad4461863e 0x197422b4489894e)) (q (w 0xbf2131c0bd04c6 0x1482131c263097a 0x16c217ec1ad036a 0xa9c330446188c2) (w 0x46c091847a854f 0x48e0f1842a8237 0x10ae0c884b506fd 0x15fc120811f095d))) (q (q (w 0x15ac27783da823f 0xb9404344b58ada 0x1982043c0f101ea 0xf3a078c3150cae) (w 0x4cc11a864f0432 0xa5404680fd0092 0x1d207ac0a10986 0x10041d68075850a)) (q (w 0xb9615681910812 0xafc23743ad85b6 0xffc04684f488df 0xd0c2118415085a) (w 0xc4c1d6829b09df 0xb9617284ee875b 0x12940f080c505fd 0x153c08d811908b6)))) (q (q (q (w 0x31605083ad021e 0xf3c01281ad0081 0x7740f08133014a 0xa5407a80430092) (w 0x28404684e101fa 0x941d384c2804b 0xcfc216835107fe 0x11bc1544025818a)) (q (w 0x18841ca40418c42 0xe84175825d0082 0xcfc21184150322 0x23407e8043008a) (w 0x31419f842d07fe 0xac2012c29b004a 0x106422d84d50896 0x43c2a7811b0232))) (q (q (w 0x9605080c5004a 0x156c025835b0121 0xe942cf40418232 0x152a012c0250093) (w 0x15ca025c51901e2 0x2960128315074a 0x12a062c22101a5 0x4640128041074e)) (q (w 0x4a020c08d05e2 0x15dc29f84f3014a 0x119a025c5ad0b52 0x97415482bf04c6) (w 0x3f41758043008a 0x10b421183ff082a 0x11dc022813481a7 0x29431d85af0afa)))))) (q (q (q (q (q (w 0xcec069833f0652 0x9404681190142 0x12a078c04105e2 0xa7417880250232) (w 0xe6c1d083a50082 0x14ac153857c8097 0x3c419f81e1014a 0x94020804b01a6)) (q (w 0x23417881190142 0x1060ab8534804b 0x10420483810079 0x2960c884010097) (w 0x16da069c6250005 0x3c60c880a5814a 0x960c880a50049 0x78410580cf0aa5))) (q (q (w 0xd741c28359065e 0x1004142837306f2 0xb6c050833b0812 0x64416d823d004a) (w 0x166c18a8012819f 0x15cc2cf84ed0a72 0xe9c1d283a10027 0x15dc20e85a881eb)) (q (w 0x33c07a411b8b5a 0x154a067c2f10232 0x11741d8823501d2 0x7f40ff832f03c2) (w 0x8442b0804106b2 0x9406785b70083 0x96050833b0322 0x8cc11380ed05c9)))) (q (q (q (w 0xbc408c81b30472 0xb6c0f1815102a6 0x9241ca40cf804a 0x10240c882db019e) (w 0x294178811901ea 0x93c13240a58322 0xdac013816d0872 0x83c27b81410a82)) (q (w 0x5540d982390466 0x28419d823d03c6 0x4640c882db01ea 0x9e052802505e2) (w 0xe3c050c1b30b6d 0x940f180a5004e 0x14ec2be40258322 0x2960538566804f))) (q (q (w 0x94067c3a50ac5 0x3b60dd845c804b 0x171423883330b81 0x78c1da40f588ea) (w 0x87c11d40418082 0x17241fb85768233 0xb7408c4155852e 0x16da08cc21f0712)) (q (w 0x9414d41ad8322 0x2ec10e8520804b 0x8860c681b6843f 0x1252118c2270461) (w 0x8f6012823b874a 0x3c131c3a506a5 0xf41ae80070016 0x198c11c821d0366))))) (q (q (q (q (w 0x3e0c881310176 0x11b4258848b0b39 0xe94291859f0b36 0xe94065859c84cb) (w 0x10242db800f04ca 0x8c2007c191047a 0x32e0a981510362 0x3c11d85450b6d)) (q (w 0x3e20080250322 0x3c01281e50475 0x8c61cd8496801f 0x6b20d8c1b10a29) (w 0x100400781910096 0x9961d2859c801f 0xa142f682230c3d 0xbbc19f8013084a))) (q (q (w 0x158c2a8831f0792 0xe9c2cf859b0962 0x170c132836f074a 0x1024007823d03ca) (w 0xa9e25785148447 0xb2111c2230801 0x11b42b183c905de 0xb62cf859b0962)) (q (w 0xce418842b1874a 0xa141bc81f7061e 0xa0c1c58664857f 0xa2c2c5428384b2) (w 0x7942e182168517 0xb76007823d0446 0x8e4105820d0361 0x45429984af046a)))) (q (q (q (w 0x794111810f05ba 0x18b20d8c00f047a 0x8840c2867701d2 0x5041c78041036e) (w 0x8c2020c211046a 0xcec0c880410366 0x3c0d8838f004a 0xe0418283728083)) (q (w 0xe407683b101be 0x11fc0ff832f000a 0x8442b0827506b2 0x14f41108306800b) (w 0xe3c0c88409000a 0x6c402085c30422 0xe3c0c880a1001e 0x8c201cc00f0362))) (q (q (w 0x8d401c8139036a 0x3c1088025071e 0x141418340398362 0x7840f281e30482) (w 0x940d882110072 0x1572007c29b001e 0x15a4254856d03de 0xe9c00940258a36)) (q (w 0x10b41f68025074a 0x10942f68423019a 0xbd419d8329067e 0x1c13140258676) (w 0x6cc01e835d0016 0x4ec11a8239043a 0x10240c88125017e 0xf602b80748073))))))))) (q (q (q (q (q (q (q (q (w 0x10240c8802505b6 0xe4012c12106de 0xc7c1574039801e 0xe42004041887e) (w 0x2740274039835a 0x8e40da85b6809f 0x3c0c88039025a 0x76c00e81668073)) (q (w 0x2fc05d8239037e 0x1d609480970216 0x8d411c80190a2d 0x37e04b812900ea) (w 0x15140b283930a91 0x37c04a80750196 0x25c083810b0066 0x3c0c880390252))) (q (q (w 0x1cc139802a8067 0x94200402b80e2 0x7940078125004b 0x8742fd40398066) (w 0xe942c584be80e3 0x78400780bf00e2 0xe6019803903c6 0x79401c8025001d)) (q (w 0x960c885b70066 0x13c05f80c104c5 0xe41f284408073 0xcc0f1844b036a) (w 0xe60078025025a 0x26c0858053062d 0x3c0128039025a 0xac1cd82fc80a7)))) (q (q (q (w 0x152402681090062 0xe4096804f00a6 0x3c0f081e3004a 0x13a2012c03303ca) (w 0x162c165402b8a22 0xce0ab81188063 0x9fa01cc24f0285 0x93420f404d803a)) (q (w 0x14e0ab838c809f 0x62039c3570299 0x9540714019838e 0x256097864880eb) (w 0x2d2027c257009d 0xe0c14140b5822a 0xfd424085468183 0x461aa83f30022))) (q (q (w 0x814008817d0801 0x4940eb820303fe 0x4a419d82f5025a 0x3c04d809d0202) (w 0x5240ff40cb804a 0xa1415f805d0106 0x3041d383a50aa2 0x49419d84090c4a)) (q (w 0x36431980cb021a 0xcfa041c025001e 0x372020c3430082 0xe4431140c1806e) (w 0x174146824504b2 0x8b40de80c10292 0x20c25d82010406 0xcec06c810d0c66))))) (q (q (q (q (w 0x32c007812d0322 0xcba02ec02504ea 0x6cc0dd83a50b16 0x9d411981ff0402) (w 0x174c00e81da8107 0x4a00ec0b900ce 0x189400e829d074a 0x434204819106de)) (q (w 0x20c10284b50802 0x10942f680cb025a 0x49402e8329067e 0xcec01282f5021e) (w 0x10c200ec00f0252 0x18441ba81fd06ba 0x1a405180e68107 0x8240ef8073007e))) (q (q (w 0xf241b2863f07ae 0x15f42bd84ab0382 0x119c246855d09d2 0xab418184e70af2) (w 0x8c15582a904f6 0x20c0fc81db02ca 0x8cc0cf81b30856 0x32c09684090756)) (q (w 0x10b41d4828704ea 0x10942f68423019a 0xca419f84270b7a 0xbd4087812500ba) (w 0x2c4094833b0322 0xdbc007801d0206 0x5840034023804a 0xfe00881db0572)))) (q (q (q (w 0x8140fa822d0416 0xbd409681250046 0x9d406581290676 0x3c00e80d101aa) (w 0x14241454023804a 0x6e421882430586 0x9d411981fd0366 0x7d4116803e80d3)) (q (w 0x3b40c08069040a 0x7406a80d10046 0xca419f8423086a 0x494087827500ba) (w 0x64401282f5025a 0x32c00781290676 0x5dc19781fc803b 0x8ac20082b903a6))) (q (q (w 0x740f181e1045e 0xac426f401d804a 0x83c10581b3036a 0x3bc11a8239040a) (w 0xa9c08f82b68047 0xbc0a381fa807f 0x41c043801b03a2 0x30c10780bf0212)) (q (w 0xf4c2218429007e 0x13ec26f850905ea 0x78c0f081e502ba 0xcec007802303ba) (w 0x76012801d01de 0x1424153837d0c3d 0x8e121852109f6 0x9604e809b028d)))))) (q (q (q (q (q (w 0x3d200ec01d0359 0x143431f402f8566 0xfe24b85ab0ace 0x30401281490405) (w 0x424083864b0036 0xd6200dc0d90c66 0x18b40ff81850142 0x7410885610322)) (q (w 0x60411281fc804b 0x8440768307031a 0xa4c1e5833480bb 0x1404197837307c6) (w 0x16dc31381b30702 0x35402e82150812 0xcec0c8802501b2 0x3c09282110ac2))) (q (q (w 0xcba012c01d071e 0x78418385070312 0x8442b0802503c6 0x8542b84025803a) (w 0x8dc02e81e303c2 0x15840128345046a 0x7400781910422 0x9605b8062801f)) (q (w 0xb0c15382e705b1 0x7202ec4e909ca 0x90a007c00f01e2 0x784271401d8742) (w 0xf441b183c080c7 0x1b421085bd086e 0x1602034c2d10602 0x3c097806d874a)))) (q (q (q (w 0x21e007806c80e7 0x167c25884f90929 0x195204dc60f0ae6 0x4d4048857304ba) (w 0x11b424a82bd008a 0xe9426684010aa2 0x166a050c1ad074e 0x8ea050c0a1074a)) (q (w 0x28606780a105e6 0x21c09f813d04ca 0x1912039c073021e 0xe5c2c140a3811a) (w 0x19c417d40b78b02 0x15da060c34d0173 0x1ac11c40cb83de 0x25c0f280770256))) (q (q (w 0xc0418c82a680d7 0x22c31a80b10186 0x10ec20a80cd0a22 0x13a4272863f05a2) (w 0x13ec120850909be 0x30e0ee81e10586 0xc0404580b10c69 0x112420a80cd0a22)) (q (w 0x139418c82d106ca 0x13ec12084df09d2 0x83c10582a70586 0x30e0618235040a) (w 0x4ac00a806b0051 0x48c04b804f00ee 0x3bc00d80c2802b 0x111a00dc0150246))))) (q (q (q (q (w 0xe9c21d83cf057a 0x13a427282f30c7e 0xb0c120850909be 0x8dc0ee81e1035e) (w 0x6b400a8123046a 0xd4a035c073010e 0x30412b80750016 0xe9c1d283cf057a)) (q (w 0x48c0ae8227017e 0x1cc11c818b002a 0x27402685d48017 0x1de11f84a680eb) (w 0x27628c854b0662 0xdfc1d385590ab6 0x4ec1af80c1057a 0x6c03580150016))) (q (q (w 0x2e0438073035a 0x30415e83a70aad 0xb0c09d80bf86be 0x48c11c818b0016) (w 0x1cc04381ad002a 0x2742ac400b80d6 0xd7c06082bd0bf2 0x184c05c409d8756)) (q (w 0xf3c2ee82bd0173 0x2761d3809d00e2 0xd7c06082bd06fd 0x2fa04ec09d063a) (w 0x8a404e82c300e2 0x6c00a812303c2 0x1ac0398087035a 0x3cc033400b8016)))) (q (q (q (w 0x194415e82fb05c2 0x186c193834b0692 0x15c126814e80cf 0x15e32682bd0182) (w 0x9141268213029d 0xc2a035c6710182 0x53c06b8109006e 0xd2417d82d704a2)) (q (w 0xb041d3852e806f 0x1ac16280370642 0x19c113815b00ae 0x8e403a818b036a) (w 0x193400a8191046a 0xf3c01e8242802b 0x6440a583a70742 0x6bc1f28236806f))) (q (q (w 0x2c00a81e1006e 0x21c0d681230036 0x6f4123400b80e6 0x6e08b8458802b) (w 0x12e4022811303d1 0xde26b84770afa 0x12ca01ec5e508f5 0x137a022c4d10222)) (q (w 0x28202bc20d0416 0x116c20c849f023a 0x1cc091800b08f6 0x44400d4067835a) (w 0x6e00580a1007a 0xc9c015406780ce 0xaf421d834b082a 0xf3c00d808d0c7e))))))) (q (q (q (q (q (q (w 0x139428484df0482 0x6bc21784a10586 0x8dc22581dd03c2 0x48c005800f046a) (w 0x6e1d381ad00e6 0xb1c0da80b90699 0x9a400385fe8057 0x177415e80c104ae)) (q (w 0xac0388219079e 0x1c033859c800f 0x64400d806d0056 0x1cc091800b001e) (w 0x1e1d283a7035a 0xaf401c858b0899 0x57412183cf0bba 0x8e40c581230416))) (q (q (w 0xf6a00dc1e5046a 0x180c189825d081e 0x152a015c2bd0696 0xf24015851900ee) (w 0xdc289857c8073 0x199c12d40378072 0xf24015850f0a5e 0x56c10280370092)) (q (w 0x2bc17b82ed0116 0x13c00c80990052 0x160400d82270392 0x33c00782390316) (w 0xe9c1d283a1046a 0x7942a280730246 0x166c00581ad000e 0xebc224400b874a)))) (q (q (q (w 0xc4c19383db09d2 0x177415e82ed0696 0xb0c27d8509079e 0x6e10280bb063a) (w 0x160400d800b0b39 0x79411a82390316 0x48c1d383a5000e 0x1e039800f035a)) (q (w 0x15d4005c04b0039 0x18c09185fd0322 0x3c108800a801f 0x6440d685fd0246) (w 0x1e039800700c6 0x14c41fa82ef0021 0x694004400b89d6 0x107426b400f800e))) (q (q (w 0x46a00dc4c70992 0x108c1448343005e 0xfec2dc85bd056a 0x3f400d84d2803b) (w 0xd842b9401b803a 0xf241e883c3077e 0x11cc0f88578803b 0x9c00e85850b52)) (q (w 0xfac21485bd086e 0x6e40f68407080a 0x6c04584bd03b6 0x6e17a8205014a) (w 0x16ac00ec3970b39 0x194124801b004f 0x1340988133024a 0x10c0b98179044e))))) (q (q (q (q (w 0x57c0cd8197006a 0x5440a9810f0012 0x6e20481e30466 0x24015c15f0bdd) (w 0x1c00d8137044e 0x8cc1dc815102a6 0x20a007c1e3001e 0xe5c009401b82f2)) (q (w 0x132c29240138732 0x4c2d485ad0966 0xca419f84250bda 0x125c046811a805f) (w 0xbc092801309a2 0x4e05282f5021e 0xbc0524037816e 0xbc17780a4805f))) (q (q (w 0x147c18484ac805f 0x16242af85850ade 0xdc331802f805e 0xe8c2aa4037821e) (w 0x92401cc5b30b32 0x10241b780370093 0x8cc0d0801b004e 0x36c0f340378812)) (q (w 0x124009404b82f2 0x2dc009c40906de 0xdc117804b03ca 0x1c00483b9001e) (w 0xbcc24b4037804e 0xbcc24a404f8ace 0x68402540678ac6 0x1ae004804b8036)))) (q (q (q (w 0x147412f82490a31 0x10ec20a828105d6 0x12f417983c90b82 0x14ac29385250a46) (w 0x102429484830a36 0x158c124809a80db 0x166c26683990aa2 0x32a038c409072e)) (q (w 0x100c2f985ed0492 0x106c07b83f90aaa 0xa5c26884b3011a 0x16b42b38471092e) (w 0x102403885990b52 0x1264265849c80e7 0xe5c027407788f2 0x1b6036807300ce))) (q (q (w 0x9a033c39700cd 0xee4035806d80da 0x3c08780070812 0x4fc097813d026e) (w 0x5e41474037806e 0x124017406b841a 0xdbc204810f005f 0x87400984a08093)) (q (w 0x9c02481310432 0x2420483b900d6 0x4e01b800f000e 0x113c2de85c10989) (w 0x9041be82f307b2 0x139428484fb0a42 0x814105820d0486 0x134405184b28093)))))) (q (q (q (q (q (w 0x1ac1f04073892e 0xee4036820b041a 0x4bc09f806d8812 0xdc0098137027a) (w 0x3e0878007001e 0x6640e7810303f5 0xae40a28189032e 0x17c40d581e1068e)) (q (w 0x512009c0090a06 0x7841a382b90a0a 0x4c00485530356 0xde0078503000e) (w 0x20e0f285f10011 0x150c24381350981 0x7ec16f80c9018e 0x58c0e78043002a))) (q (q (w 0x6240cb8199006e 0x7841a382b9028a 0x4c00485f10356 0xbd4281810f03d6) (w 0x4e003800f0106 0x10425682070a3d 0x110c2f6842907b2 0x561e483d3087a)) (q (w 0xde2d3839d0b3d 0xc8c1e2839f002a 0xbd40878125025a 0xa541d1860e802b) (w 0x179c22283ff01f6 0xf1417a83d501d6 0x15403783bd06ce 0x10c0d5810f0282)))) (q (q (q (w 0x26e1b484ce810f 0x11f424280010495 0x23c24784570922 0x3ec1eb84bd011a) (w 0xffc2f6842901fa 0xf4c222843d0886 0x168c1ce859a8003 0x61e48000811f)) (q (w 0xdc00080a90ac9 0x4cc1e2809b011e 0x6640218015010e 0xdec0c48385032e) (w 0x7841a382b9028a 0x242f881ab03ba 0xbd4281810f0026 0x6003800f0106))) (q (q (w 0x18340cb810509e1 0x8ac15c84fd02be 0xfbc01b4013845a 0x27c03e80fd061a) (w 0xeec0ed837b0116 0x14400b81f303ee 0x18340cb804300de 0x50427e802b02be)) (q (w 0x1c00480130572 0x8ac102800f021e 0x4e000820f045a 0x76c01080930015) (w 0x57c0cb803503e6 0x4e400482b909fa 0x83c116822b040a 0x400780070026))))) (q (q (q (q (w 0x4e12983468017 0x129c24485ed00b5 0x1041d184250a32 0xe8c2a64015805a) (w 0xe8c2ad40178b02 0x5c0168015006f 0x241b8827d002b 0x52016c37b000e)) (q (w 0x24016819900c2 0x7a016c37b000e 0x7e2c385b108c2 0x2409684d90059) (w 0x43c1bd801f000e 0xffc07e8088805b 0xd3c2be404188a6 0xf7425a85af0b12))) (q (q (w 0x1ec188830d0082 0x134045809f00fa 0x76c0b783710086 0xbd41bd81970336) (w 0xc7c0e24051840a 0x125202dc3dd07b2 0xa8414f83a30122 0xffc21482950686)) (q (w 0x179c02d845308a2 0x102c28f405b8112 0x157c24784c9095a 0x5cc1b8861900b6) (w 0x5a03dc37b0332 0x43c03d805500b6 0xd6a00bc14106f6 0x15f4156825d0caa)))) (q (q (q (w 0x2cc05a80f9081a 0x135c24e852b011a 0x5c2c4856d0972 0xb40a0805102c6) (w 0x89c0e18013003e 0x43c1a3837b031e 0x1c004822d040a 0x8ac005861d05ea)) (q (w 0x105a00bc00f0002 0xdc415283b30576 0x1940c1826109fe 0x18340cb8035009a) (w 0x86410e814502be 0xae400b8133024a 0x2c0048409045a 0x3c000822b000e))) (q (q (w 0x4600884ea802f 0xd40ed804d0126 0x1862016c2050336 0xb4a028c19906e2) (w 0xef4042836d04aa 0xde414282a301c2 0x16400884090126 0x58c00a8051032a)) (q (w 0xdec102801f005a 0x63c11381c90026 0x2cc07f4011868e 0x24c16a84dd07e6) (w 0x5cc021804d0116 0x65c0cd803503b6 0x9e40144015840a 0x7c0ec80aa803f)))))))) (q (q (q (q (q (q (w 0x44176801502c6 0x63c11381c30392 0x4a4098861d068e 0x2c00480170272) (w 0x1c000822b045a 0x141a000c00f021e 0x17c422a814502ea 0x2e0d582b90a06)) (q (w 0x19432084f702d9 0x7cc0ed802104c2 0xa640cb803506d6 0x13f4015815f0c1a) (w 0x4dc005822b041a 0xae409f812f027a 0x6240d1400b8356 0x11540a281d5032e))) (q (q (w 0x6ac15c85030be2 0x4600780070012 0x190427b826b0779 0xd41b8804d00ca) (w 0xcda00ac1970336 0x195412682550c26 0x13dc1de816906da 0xc640e240178572)) (q (w 0x12f200fc3dd07b2 0x114c02083ff0826 0xf6400f833c8043 0x11c1d1846c803f) (w 0xa414a85e68053 0x7c229802107fe 0xdc2cf401f8112 0x2041aa401f803e)))) (q (q (q (w 0xf741ec83130792 0xa430780fa8043 0x179c04482950746 0x7c010845307fe) (w 0xd6c0238090803f 0x135c23b849d0ab6 0x102c29440218ada 0x15ac25b849b09aa)) (q (w 0x127417980208053 0xdc4014801f0ada 0x1c004817302f6 0x11940cc401f86f6) (w 0x540b18017003e 0x10241a3818f0026 0x44102822b0c3a 0x4fc00481ab0016))) (q (q (w 0x409b813d025e 0x6003810f001e 0x694204801b0771 0x12402b400b8342) (w 0x694005800f80d6 0x1ac1dc400b8812 0x2e204800b046e 0xc422782ef0395)) (q (w 0x128401184df0a12 0x82c03583fd0a42 0x8e411a850b034a 0x24204800b03ca) (w 0xe74121400b83d6 0x68426d804b0023 0x8d411b81e102d6 0x4204800b041e))))) (q (q (q (q (w 0x1482005c0070012 0x6940f084db072e 0x48401740138342 0x9c1b78409016e) (w 0x132200ac1a90772 0x5e10b84690a6e 0xdbc00b8409005d 0x6404b83b9004e)) (q (w 0x540f28235044e 0xee200ac1a90342 0x61c0c7840906ea 0x543218237044e) (w 0x5e1cb8030802b 0x8610c801f8a42 0x69400a8013046a 0x5c10f40238342))) (q (q (w 0x162c0a240178176 0xa60f18521072e 0x190c11b8239043a 0x2400580150046) (w 0x22005c001000e 0x4426d4015800e 0x69411a804b03c2 0x540d2800f0342)) (q (w 0x7a007c0010812 0x62c1058011834a 0x3c0f28235002a 0x1ac024400f8002) (w 0x78c01d846309be 0x8dc11c820d03ca 0x4003800f0c86 0x254001819c801f)))) (q (q (q (w 0x1d4303803900c2 0x2400982350772 0x4005800f000e 0x12c408884cc803f) (w 0x1b401e8045072e 0x8d40d281a9003e 0x400380090026 0x69400982350042)) (q (w 0x400380090342 0xe402c80028027 0xe1cb83f10772 0x7e1a68411015d) (w 0x341dc866b0071 0xbdc17c800306a6 0x640498099003e 0x694113815b0392))) (q (q (w 0x79411a81a10352 0x240d2800b002e 0x79411a8007001e 0x4d2001c0010026) (w 0x1842688577008a 0x16a42b384970086 0xe41cb832b0492 0x1da006c4090772)) (q (w 0x4e25a83cd05e6 0x113c2de8397007d 0xbb41a483130026 0x1c2006c205001a) (w 0xee401c832b00c2 0x9c113800d0b32 0x240058029043a 0x8dc3218007001e)))))) (q (q (q (q (q (w 0xc11c81e503ba 0x190c24940038002 0x2e09180090356 0x240c781870681) (w 0x2c0ac81af046e 0x600380010006 0x125425880a30999 0x1492001c5630a46)) (q (w 0x1602003c56700e6 0x4bc19a400985de 0x141e583050526 0xe0407483e306e6) (w 0x5c407681e10a02 0x14c2ba835900c6 0x84428185610812 0xaa002c0010b6e))) (q (q (w 0x844019801b034a 0x400284090772 0x6ac093845e801b 0x14006800f8a06) (w 0x1600082110ac2 0xedc13786150cc9 0x148a006c061050a 0x15da009c525072e)) (q (w 0x159c2d485c900d2 0x15ca00bc3970b56 0x2b42588019804a 0x7341e380170ac6) (w 0x2dc009805d0436 0x2c4072807f00f2 0x34251810d0c1a 0x181c01c80d300c2)))) (q (q (q (w 0x4bc096812905ea 0x5fc1f38005021e 0x41dc80150812 0x18c0088238801b) (w 0x5400083e7001a 0x1284196846a801b 0x148426f8145098a 0x41dc80330482)) (q (w 0x7940f081dd002a 0x4b4097810f03c6 0x1312008c00d045e 0x17a400bc521072e) (w 0x340f081e30022 0x65a006c0150002 0x460d2815f06ee 0xbfc120840b054d))) (q (q (w 0x81410d827702e6 0x15411981a70332 0x188200dc1410352 0xffc2b980fd0086) (w 0xb8c21680bd04ba 0x171404685cd01f2 0x1254266858108da 0x7e01c83970ac6)) (q (w 0x2c42bb804304cd 0x163c32e826d01fa 0xc4c2e34021811a 0xba419f8577059e) (w 0x16e415a84230a22 0x11c4046802107f6 0x16a42c184d1092e 0x31400f85ab0ace))))) (q (q (q (q (w 0x181c01c80130036 0xcc087800d000a 0xbd400083b9002a 0x7840f180168037) (w 0x41dc80330036 0x6605680188037 0xa141db85b50599 0x10c00c8387003f)) (q (w 0x194c21683ff01f6 0x1604258860f08da 0x10241cb8563099a 0x552009c0130072) (w 0x20200cc57705a2 0x17c11983f107be 0xde41b9801f0326 0x160c00c8387050a))) (q (q (w 0x34c00985670b52 0x54204800d0072 0x6c09c813103ca 0x4002810f0772) (w 0x159c17785828027 0x242ce40198b56 0x4c00c83970ac6 0xb3c19285c68013)) (q (w 0x144417485730027 0xfec15a8495011a 0x16742cd84cd0006 0x4dc0878039072e) (w 0x15da001c0a7027a 0x144417480390026 0x125c1fd808d056a 0x159c2d4800709a2)))) (q (q (w 0x4dc08780030b56 0xee40068005027a 0x72001c0090002 0x13c2d5400780ce) (w 0x2409e8003000e 0x17a41f480168007 0x54000800300c6 0xb2409780648007)) (q (w 0xdcc138806f0522 0x1341c0831b09fe 0x57c3068011006a 0x2c007840903c6) (w 0x49c15c8433028a 0xc00a81910356 0x1000a 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok790427 : (runProg 5 (evenMask 217) (s790427,get4 s790427 0) p790427).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h91 h96 h123 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u95 := (R u127 (R u123 Z3259 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u91 Z3051 91) 123) 127)
  have u121 := (R u127 (R u123 (R u91 Z3057 91) 123) 127)
  have u115 := (R u127 (R u123 (R u91 Z3062 91) 123) 127)
  have u107 := (R u127 (R u123 (R u91 Z3063 91) 123) 127)
  have good : Claims4 f s790427 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1497 u95 95) u125 125),Z3491,(R (R u1 Z18 1) u2 2)⟩,⟨(R u65 Z450 65),Z1881,Z3922,(R u65 Z450 65)⟩,⟨Z751,(R (R Z2299 u47 47) u61 61),Z4022,Z751⟩,⟨Z1072,Z2781,(R Z4135 u115 115),Z1072⟩⟩,⟨⟨(R u65 Z128 65),(R u96 Z1542 96),Z3737,(R u65 Z128 65)⟩,⟨Z565,(R u55 Z1968 55),Z3942,Z565⟩,⟨Z792,Z2356,Z4058,Z792⟩,⟨(R u96 Z1210 96),(R u63 (R u55 Z2821 55) 63),Z4158,(R u96 Z1210 96)⟩⟩,⟨⟨Z287,(R u98 (R u65 Z1689 65) 98),Z3861,Z287⟩,⟨Z646,Z2051,Z3968,Z646⟩,⟨Z825,(R (R Z2459 u47 47) u64 64),Z4096,Z825⟩,⟨Z1288,(R (R Z2933 u59 59) u61 61),Z1288,Z1288⟩⟩,⟨⟨Z346,Z1769,Z3902,Z346⟩,⟨Z667,(R u98 Z2158 98),Z3993,Z667⟩,⟨(R u91 Z951 91),(R u55 Z2595 55),(R Z4117 u107 107),(R u91 Z951 91)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R Z3224 u125 125) u128 128),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1520,Z3596,(R u65 Z28 65)⟩,⟨(R Z510 u66 66),Z1894,Z3928,(R Z510 u66 66)⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z2323 u111 111) u125 125),Z4027,(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1109 82),Z2788,Z4140,(R u82 Z1109 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u96 Z1643 96),Z3762,(R Z190 u66 66)⟩,⟨Z614,(R (R Z2009 u111 111) u119 119),(R Z3950 u107 107),Z614⟩,⟨(R u96 Z809 96),Z2361,(R Z4063 u124 124),(R u96 Z809 96)⟩,⟨(R u96 Z1216 96),(R u55 Z2829 55),(R Z4162 u121 121),(R u96 Z1216 96)⟩⟩,⟨⟨Z310,(R u34 Z1719 34),Z3873,Z310⟩,⟨Z651,Z2059,Z3972,Z651⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2484 u111 111) u128 128),(R Z4103 u107 107),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1331 82),Z2966,(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨Z379,(R u98 Z1827 98),Z3909,Z379⟩,⟨Z701,(R (R Z2193 u47 47) u59 59),Z3998,Z701⟩,⟨(R u82 Z1000 82),Z2652,(R (R Z4121 u107 107) u121 121),(R u82 Z1000 82)⟩,⟨(R u96 Z1437 96),Z3327,(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u96 Z1530 96),Z3651,(R (R u65 Z34 65) u66 66)⟩,⟨Z539,(R u98 Z1932 98),Z3932,Z539⟩,⟨Z778,(R (R Z2328 u111 111) u125 125),(R Z4031 u121 121),Z778⟩,⟨Z1129,Z2804,(R Z4148 u121 121),Z1129⟩⟩,⟨⟨(R u65 Z225 65),(R u96 (R Z1653 u95 95) 96),Z3813,(R u65 Z225 65)⟩,⟨Z618,Z2029,(R Z3955 u115 115),Z618⟩,⟨(R u96 Z815 96),Z2369,(R Z4082 u107 107),(R u96 Z815 96)⟩,⟨(R u96 Z1225 96),(R u55 Z2865 55),(R Z4167 u124 124),(R u96 Z1225 96)⟩⟩,⟨⟨Z332,(R u98 Z1732 98),Z3878,Z332⟩,⟨Z656,Z2076,Z3977,Z656⟩,⟨(R u82 Z906 82),Z2511,(R Z4108 u115 115),(R u82 Z906 82)⟩,⟨(R u91 Z1370 91),(R (R Z3092 u59 59) u64 64),(R u91 Z1370 91),(R u91 Z1370 91)⟩⟩,⟨⟨Z400,(R u98 Z1837 98),Z3914,Z400⟩,⟨Z718,Z2230,Z4008,Z718⟩,⟨Z1021,Z2736,Z4126,Z1021⟩,⟨(R (R Z1471 u31 31) u61 61),Z3399,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u96 Z1538 96),Z3719,(R u65 Z117 65)⟩,⟨(R u91 Z546 91),(R u98 Z1943 98),(R Z3937 u121 121),(R u91 Z546 91)⟩,⟨Z784,Z2339,Z4053,Z784⟩,⟨(R (R Z1179 u95 95) u119 119),(R u63 (R u55 Z2814 55) 63),(R Z4154 u115 115),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z237 65),(R (R u96 (R Z1657 u95 95) 96) u128 128),Z3854,(R u65 Z237 65)⟩,⟨Z630,Z2042,Z3960,Z630⟩,⟨(R u96 Z820 96),Z2381,(R Z4091 u115 115),(R u96 Z820 96)⟩,⟨Z1235,(R (R Z2907 u119 119) u128 128),Z1235,Z1235⟩⟩,⟨⟨Z342,(R u98 Z1739 98),Z3896,Z342⟩,⟨Z660,(R u98 Z2148 98),Z3981,Z660⟩,⟨(R u82 Z912 82),(R u98 (R u82 Z2577 82) 98),(R Z4112 u124 124),(R u82 Z912 82)⟩,⟨(R u123 (R u91 Z1387 91) 123),(R (R Z3199 u61 61) u64 64),(R u123 (R u91 Z1387 91) 123),(R u123 (R u91 Z1387 91) 123)⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1841 98),Z3918,(R u65 Z437 65)⟩,⟨(R (R Z747 u31 31) u47 47),Z2267,(R Z4014 u124 124),(R (R Z747 u31 31) u47 47)⟩,⟨Z1064,(R (R Z2752 u119 119) u125 125),(R Z4130 u121 121),Z1064⟩,⟨Z1490,Z3462,Z1490,Z1490⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1499 u95 95) u125 125),Z3591,(R u65 Z24 65)⟩,⟨(R u65 Z452 65),Z1886,Z3924,(R u65 Z452 65)⟩,⟨Z752,(R (R Z2300 u47 47) u61 61),(R Z4023 u107 107),Z752⟩,⟨Z1074,Z2782,Z4137,Z1074⟩⟩,⟨⟨(R u65 Z130 65),Z1545,Z3758,(R u65 Z130 65)⟩,⟨Z579,Z1988,Z3943,Z579⟩,⟨Z795,Z2357,(R Z4059 u115 115),Z795⟩,⟨Z1212,(R u63 (R u55 Z2823 55) 63),(R Z4159 u121 121),Z1212⟩⟩,⟨⟨Z300,(R u98 (R u65 Z1692 65) 98),Z3863,Z300⟩,⟨Z647,Z2052,Z3969,Z647⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2460 u47 47) u64 64),(R Z4098 u121 121),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1316 82),(R (R Z2934 u59 59) u61 61),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z347,Z1779,Z3905,Z347⟩,⟨Z668,(R u98 Z2160 98),Z3994,Z668⟩,⟨(R u91 Z960 91),Z2597,(R (R Z4118 u107 107) u115 115),(R u91 Z960 91)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R Z3225 u125 125) u128 128),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u96 Z1527 96),Z3613,(R u65 Z29 65)⟩,⟨Z512,Z1900,(R Z3929 u107 107),Z512⟩,⟨(R (R Z775 u95 95) u111 111),(R Z2324 u111 111),(R Z4028 u115 115),(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1113 82),Z2793,(R Z4142 u115 115),(R u82 Z1113 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u96 Z1644 96),Z3763,(R Z191 u66 66)⟩,⟨Z615,(R (R Z2010 u111 111) u119 119),Z3951,Z615⟩,⟨Z810,Z2363,Z4064,Z810⟩,⟨(R u96 Z1217 96),Z2859,(R Z4163 u124 124),(R u96 Z1217 96)⟩⟩,⟨⟨Z320,(R u34 (R Z1729 u2 2) 34),Z3874,Z320⟩,⟨Z652,Z2060,Z3974,Z652⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2485 u111 111) u128 128),Z4104,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1332 82),Z3010,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z385,(R u98 Z1828 98),Z3911,Z385⟩,⟨Z703,(R (R Z2195 u47 47) u59 59),Z4000,Z703⟩,⟨(R u82 Z1007 82),Z2692,(R (R Z4122 u107 107) u124 124),(R u82 Z1007 82)⟩,⟨Z1447,Z3337,Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1533,Z3670,(R u1 Z103 1)⟩,⟨(R u91 Z541 91),(R u98 Z1936 98),Z3933,(R u91 Z541 91)⟩,⟨Z779,Z2329,(R Z4032 u124 124),Z779⟩,⟨Z1158,Z2805,(R Z4150 u124 124),Z1158⟩⟩,⟨⟨(R u65 Z231 65),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z3820,(R u65 Z231 65)⟩,⟨Z621,Z2031,Z3957,Z621⟩,⟨(R u96 Z817 96),Z2370,Z4084,(R u96 Z817 96)⟩,⟨(R u96 Z1226 96),Z2897,(R u96 Z1226 96),(R u96 Z1226 96)⟩⟩,⟨⟨Z335,(R u98 Z1735 98),Z3879,Z335⟩,⟨Z657,(R (R Z2111 u107 107) u121 121),(R Z3978 u121 121),Z657⟩,⟨(R u82 Z907 82),(R (R Z2538 u115 115) u121 121),Z4109,(R u82 Z907 82)⟩,⟨(R u123 (R u91 Z1371 91) 123),(R (R Z3094 u59 59) u64 64),(R u123 (R u91 Z1371 91) 123),(R u123 (R u91 Z1371 91) 123)⟩⟩,⟨⟨Z403,(R u98 Z1838 98),(R Z3915 u121 121),Z403⟩,⟨Z719,Z2233,Z4009,Z719⟩,⟨Z1023,(R (R Z2747 u119 119) u125 125),(R Z4127 u115 115),Z1023⟩,⟨Z1478,Z3439,Z1478,Z1478⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u96 Z1539 96),Z3724,(R u65 Z125 65)⟩,⟨(R u91 Z550 91),(R u98 Z1948 98),(R Z3938 u124 124),(R u91 Z550 91)⟩,⟨Z786,Z2341,(R Z4054 u107 107),Z786⟩,⟨(R (R Z1180 u95 95) u119 119),(R u63 (R u55 Z2815 55) 63),(R (R Z4155 u115 115) u121 121),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z238 65),(R u34 (R u1 Z1663 1) 34),Z3858,(R u65 Z238 65)⟩,⟨Z632,Z2043,Z3962,Z632⟩,⟨Z821,Z2435,(R Z4092 u115 115),Z821⟩,⟨(R u91 Z1262 91),(R (R Z2909 u119 119) u128 128),(R u91 Z1262 91),(R u91 Z1262 91)⟩⟩,⟨⟨Z343,(R u98 (R Z1745 u66 66) 98),Z3897,Z343⟩,⟨Z663,(R u98 Z2151 98),Z3982,Z663⟩,⟨(R u82 Z914 82),(R u98 (R u82 Z2583 82) 98),Z4113,(R u82 Z914 82)⟩,⟨(R (R u91 Z1388 91) u95 95),(R (R Z3200 u61 61) u64 64),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩⟩,⟨⟨(R u65 Z443 65),Z1852,Z3919,(R u65 Z443 65)⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z2273 u107 107) u124 124),Z4016,(R (R Z748 u31 31) u47 47)⟩,⟨Z1065,Z2753,(R Z4131 u124 124),Z1065⟩,⟨(R Z1494 u95 95),Z3463,(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1500,Z3593,(R u65 Z25 65)⟩,⟨Z455,Z1892,Z3926,Z455⟩,⟨Z755,Z2311,Z4024,Z755⟩,⟨(R u82 Z1103 82),Z2783,(R Z4138 u121 121),(R u82 Z1103 82)⟩⟩,⟨⟨Z141,Z1546,Z3759,Z141⟩,⟨Z590,(R (R Z2005 u111 111) u119 119),Z3948,Z590⟩,⟨(R u96 Z806 96),Z2358,Z4061,(R u96 Z806 96)⟩,⟨(R u96 Z1213 96),(R u63 (R u55 Z2824 55) 63),(R Z4160 u124 124),(R u96 Z1213 96)⟩⟩,⟨⟨Z308,(R u98 (R u65 Z1694 65) 98),Z3864,Z308⟩,⟨Z648,Z2054,(R Z3970 u107 107),Z648⟩,⟨(R u82 (R u65 Z859 65) 82),Z2476,(R Z4100 u124 124),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1319 82),(R (R Z2935 u59 59) u61 61),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z348,(R (R Z1796 u107 107) u115 115),Z3906,Z348⟩,⟨Z669,(R u98 Z2161 98),(R Z3996 u107 107),Z669⟩,⟨(R Z966 u115 115),(R u55 Z2606 55),(R Z4119 u107 107),(R Z966 u115 115)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R (R Z3226 u125 125) u128 128),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u96 Z1528 96),Z3620,(R u65 Z30 65)⟩,⟨Z519,Z1901,Z3930,Z519⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2325 u111 111) u125 125),Z4029,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1115 82),Z2794,Z4144,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u96 Z1646 96),Z3764,(R u1 Z212 1)⟩,⟨Z616,Z2011,Z3952,Z616⟩,⟨(R u96 Z811 96),Z2367,Z4079,(R u96 Z811 96)⟩,⟨(R u96 Z1222 96),(R u55 Z2860 55),Z4164,(R u96 Z1222 96)⟩⟩,⟨⟨Z328,(R u98 Z1730 98),Z3875,Z328⟩,⟨Z653,Z2063,(R Z3975 u115 115),Z653⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2486 u111 111) u128 128),Z4105,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1337,(R (R Z3013 u121 121) u124 124),Z1337,Z1337⟩⟩,⟨⟨Z387,(R u98 Z1829 98),(R Z3912 u115 115),Z387⟩,⟨Z713,Z2223,(R Z4005 u115 115),Z713⟩,⟨(R u82 Z1009 82),(R (R Z2697 u115 115) u124 124),(R Z4123 u107 107),(R u82 Z1009 82)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3339,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1535,Z3716,(R u65 Z115 65)⟩,⟨Z543,(R u98 Z1937 98),(R Z3934 u115 115),Z543⟩,⟨Z781,Z2332,Z4033,Z781⟩,⟨Z1167,(R u63 (R u55 Z2808 55) 63),Z4152,Z1167⟩⟩,⟨⟨(R u65 Z232 65),(R (R u96 (R Z1655 u95 95) 96) u128 128),Z3833,(R u65 Z232 65)⟩,⟨Z622,Z2039,(R Z3958 u121 121),Z622⟩,⟨Z818,Z2377,Z4086,Z818⟩,⟨(R u96 Z1228 96),Z2901,(R u96 Z1228 96),(R u96 Z1228 96)⟩⟩,⟨⟨Z336,(R u98 Z1736 98),Z3881,Z336⟩,⟨Z658,(R (R Z2114 u107 107) u121 121),(R Z3979 u124 124),Z658⟩,⟨(R u82 Z909 82),(R u34 (R u18 Z2551 18) 34),Z4110,(R u82 Z909 82)⟩,⟨(R u123 (R u91 Z1376 91) 123),(R (R Z3096 u59 59) u64 64),(R u123 (R u91 Z1376 91) 123),(R u123 (R u91 Z1376 91) 123)⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1839 98),(R Z3916 u124 124),(R u1 Z417 1)⟩,⟨Z721,Z2242,Z4010,Z721⟩,⟨Z1051,(R (R Z2748 u119 119) u125 125),Z4128,Z1051⟩,⟨Z1479,Z3458,Z1479,Z1479⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u96 Z1540 96),Z3733,(R u65 Z126 65)⟩,⟨(R u91 Z555 91),Z1958,Z3939,(R u91 Z555 91)⟩,⟨Z788,Z2343,Z4055,Z788⟩,⟨(R (R Z1181 u95 95) u119 119),(R u63 (R u55 Z2817 55) 63),(R (R Z4156 u115 115) u124 124),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z239 65),(R u34 (R u1 Z1666 1) 34),Z3859,(R u65 Z239 65)⟩,⟨Z634,Z2045,Z3963,Z634⟩,⟨(R u96 Z822 96),(R (R Z2456 u47 47) u64 64),Z4094,(R u96 Z822 96)⟩,⟨(R u91 Z1273 91),(R (R Z2910 u119 119) u128 128),(R u91 Z1273 91),(R u91 Z1273 91)⟩⟩,⟨⟨Z344,Z1746,Z3899,Z344⟩,⟨Z664,(R u98 Z2154 98),Z3986,Z664⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 (R u82 Z2586 82) 98),(R Z4114 u107 107),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1394,(R (R Z3201 u61 61) u64 64),Z1394,Z1394⟩⟩,⟨⟨(R u65 Z447 65),Z1875,Z3920,(R u65 Z447 65)⟩,⟨(R (R Z749 u31 31) u47 47),Z2276,Z4020,(R (R Z749 u31 31) u47 47)⟩,⟨Z1069,Z2755,Z4132,Z1069⟩,⟨(R (R Z1495 u95 95) u125 125),Z3465,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1510,Z3595,(R u65 Z26 65)⟩,⟨(R Z509 u66 66),Z1893,Z3927,(R Z509 u66 66)⟩,⟨(R (R Z773 u95 95) u111 111),Z2320,Z4025,(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1107 82),Z2787,(R Z4139 u124 124),(R u82 Z1107 82)⟩⟩,⟨⟨(R Z189 u66 66),Z1551,Z3760,(R Z189 u66 66)⟩,⟨Z612,(R (R Z2008 u111 111) u119 119),Z3949,Z612⟩,⟨Z808,Z2359,(R Z4062 u121 121),Z808⟩,⟨Z1214,(R u63 (R u55 Z2826 55) 63),Z4161,Z1214⟩⟩,⟨⟨Z309,(R u98 (R u65 Z1695 65) 98),Z3868,Z309⟩,⟨Z650,Z2057,Z3971,Z650⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2482 u111 111) u128 128),Z4102,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1325 82),Z2965,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z349,(R u98 Z1826 98),Z3908,Z349⟩,⟨Z693,(R (R Z2191 u47 47) u59 59),Z3997,Z693⟩,⟨(R u82 Z997 82),Z2647,(R Z4120 u107 107),(R u82 Z997 82)⟩,⟨(R u96 Z1432 96),(R (R Z3227 u125 125) u128 128),(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1529 96),Z3641,(R u65 Z31 65)⟩,⟨Z530,Z1903,Z3931,Z530⟩,⟨Z777,(R (R Z2326 u111 111) u125 125),Z4030,Z777⟩,⟨(R u82 Z1120 82),Z2802,Z4146,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u96 Z1649 96),Z3767,(R u65 Z221 65)⟩,⟨Z617,Z2020,Z3954,Z617⟩,⟨(R u96 Z813 96),Z2368,Z4080,(R u96 Z813 96)⟩,⟨(R u96 Z1223 96),(R u55 Z2862 55),(R Z4166 u121 121),(R u96 Z1223 96)⟩⟩,⟨⟨Z331,(R u98 Z1731 98),Z3876,Z331⟩,⟨Z654,Z2064,Z3976,Z654⟩,⟨(R u82 Z903 82),Z2499,Z4107,(R u82 Z903 82)⟩,⟨(R u91 Z1369 91),(R (R Z3015 u121 121) u124 124),(R u91 Z1369 91),(R u91 Z1369 91)⟩⟩,⟨⟨Z388,(R u98 Z1836 98),Z3913,Z388⟩,⟨Z716,Z2229,(R Z4006 u115 115),Z716⟩,⟨(R u82 Z1011 82),Z2700,Z4124,(R u82 Z1011 82)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3341,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1536,Z3718,(R u65 Z116 65)⟩,⟨(R u91 Z544 91),(R u98 Z1942 98),Z3936,(R u91 Z544 91)⟩,⟨Z782,Z2333,Z4052,Z782⟩,⟨(R (R Z1177 u95 95) u119 119),(R u63 (R u55 Z2811 55) 63),(R Z4153 u115 115),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),(R (R u96 (R Z1656 u95 95) 96) u128 128),Z3837,(R u65 Z233 65)⟩,⟨Z628,Z2040,(R Z3959 u124 124),Z628⟩,⟨(R u96 Z819 96),Z2380,Z4090,(R u96 Z819 96)⟩,⟨Z1231,(R (R Z2906 u119 119) u128 128),Z1231,Z1231⟩⟩,⟨⟨Z341,(R u98 Z1737 98),Z3895,Z341⟩,⟨Z659,(R u98 Z2145 98),Z3980,Z659⟩,⟨(R u82 Z910 82),(R u34 (R u18 Z2560 18) 34),(R Z4111 u121 121),(R u82 Z910 82)⟩,⟨(R u123 (R u91 Z1383 91) 123),(R (R Z3198 u61 61) u64 64),(R u123 (R u91 Z1383 91) 123),(R u123 (R u91 Z1383 91) 123)⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z1840 98),Z3917,(R u65 Z434 65)⟩,⟨(R Z746 u47 47),Z2262,(R Z4012 u121 121),(R Z746 u47 47)⟩,⟨Z1058,(R (R Z2750 u119 119) u125 125),Z4129,Z1058⟩,⟨Z1481,Z3460,Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u96 Z1541 96),Z3735,(R u65 Z127 65)⟩,⟨(R Z560 u107 107),(R u55 Z1964 55),Z3940,(R Z560 u107 107)⟩,⟨Z790,Z2345,Z4056,Z790⟩,⟨Z1182,(R u63 (R u55 Z2820 55) 63),(R Z4157 u115 115),Z1182⟩⟩,⟨⟨Z262,(R u34 (R u1 Z1669 1) 34),Z3860,Z262⟩,⟨Z645,Z2047,Z3965,Z645⟩,⟨(R u96 Z823 96),(R (R Z2458 u47 47) u64 64),Z4095,(R u96 Z823 96)⟩,⟨(R Z1286 u121 121),Z2922,(R Z1286 u121 121),(R Z1286 u121 121)⟩⟩,⟨⟨Z345,Z1763,Z3900,Z345⟩,⟨Z666,(R u98 Z2157 98),Z3992,Z666⟩,⟨(R u91 Z948 91),(R u98 (R u82 Z2587 82) 98),(R Z4115 u107 107),(R u91 Z948 91)⟩,⟨Z1414,Z3223,Z1414,Z1414⟩⟩,⟨⟨(R u65 Z449 65),Z1880,Z3921,(R u65 Z449 65)⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z2297 u47 47) u61 61),Z4021,(R (R Z750 u31 31) u47 47)⟩,⟨Z1070,Z2776,Z4134,Z1070⟩,⟨(R (R Z1496 u95 95) u125 125),Z3467,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p790427 ok790427)
