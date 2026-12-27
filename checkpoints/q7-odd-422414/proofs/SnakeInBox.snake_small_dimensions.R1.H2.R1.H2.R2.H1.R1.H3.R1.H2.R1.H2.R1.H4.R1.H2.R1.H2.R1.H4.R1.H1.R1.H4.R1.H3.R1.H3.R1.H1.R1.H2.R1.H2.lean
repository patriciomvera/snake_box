import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s1778656 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 138553297944732) (lf 128657491050586) (lf 141838208024582)) (node (lf 121506572230797) (lf 16309174450) (lf 121506572230797) (lf 121506572230797)) (node (lf 133602945163411) (lf 3408175) (lf 133602945163411) (lf 133602945163411)) (node (lf 7047028807) (lf 85771570872336) (lf 7047028807) (lf 7047028807))) (node (node (lf 10470137994) (lf 63229100089443) (lf 131957099724906) (lf 10470137994)) (node (lf 6510092319) (lf 2039992) (lf 6510092319) (lf 6510092319)) (node (lf 1515577) (lf 3293509) (lf 1515577) (lf 1515577)) (node (lf 936862535504150670) (lf 1277980) (lf 936862535504150670) (lf 936862535504150670))) (node (node (lf 14161436819) (lf 1925322) (lf 14161436819) (lf 14161436819)) (node (lf 127005875298439) (lf 2072764) (lf 127005875298439) (lf 127005875298439)) (node (lf 1548349) (lf 3408231) (lf 1548349) (lf 1548349)) (node (lf 7852433491) (lf 123157516910646) (lf 7852433491) (lf 7852433491))) (node (node (lf 32437673631771) (lf 70926084153393) (lf 32437673631771) (lf 32437673631771)) (node (lf 35737416622125) (lf 8658034801) (lf 35737416622125) (lf 35737416622125)) (node (lf 1532087) (lf 3449251) (lf 1532087) (lf 1532087)) (node (lf 104576584825608357357895706) (lf 1572928) (lf 104576584825608357357895706) (lf 104576584825608357357895706)))) (node (node (node (lf 13355786375) (lf 6376087631) (lf 126458870415456) (lf 13355786375)) (node (lf 1302559) (lf 8121147495) (lf 1302559) (lf 1302559)) (node (lf 3825639475) (lf 3522863) (lf 3825639475) (lf 3825639475)) (node (lf 129206509461643) (lf 1179664) (lf 129206509461643) (lf 129206509461643))) (node (node (lf 43433863536651) (lf 108203214782563847118798886) (lf 138555109113976) (lf 43433863536651)) (node (lf 6510092317) (lf 8389615707) (lf 6510092317) (lf 6510092317)) (node (lf 66524816023593) (lf 3359067) (lf 66524816023593) (lf 66524816023593)) (node (lf 1712209) (lf 119857371365406) (lf 1712209) (lf 1712209))) (node (node (lf 30238650343447) (lf 68726792478765) (lf 30238650343447) (lf 30238650343447)) (node (lf 32438747504683) (lf 1056879) (lf 32438747504683) (lf 32438747504683)) (node (lf 68723839311931) (lf 3391851) (lf 68723839311931) (lf 68723839311931)) (node (lf 14161600663) (lf 131953610063926) (lf 14161600663) (lf 14161600663))) (node (node (lf 32437673615371) (lf 111225898279995991730552880) (lf 32437673615371) (lf 32437673615371)) (node (lf 35737416622097) (lf 8657838145) (lf 35737416622097) (lf 35737416622097)) (node (lf 1499295) (lf 3391869) (lf 1499295) (lf 1499295)) (node (lf 120960977551514) (lf 136352327729216) (lf 120960977551514) (lf 120960977551514)))) (node (node (node (lf 9664798854) (lf 106390194929471084095537232) (lf 1884262) (lf 9664798854)) (node (lf 2080612377) (lf 7986798647) (lf 2080612377) (lf 2080612377)) (node (lf 65424633258023) (lf 3522871) (lf 65424633258023) (lf 65424633258023)) (node (lf 1695823) (lf 113259898847256) (lf 1695823) (lf 1695823))) (node (node (lf 113809185431687) (lf 1892518) (lf 113809185431687) (lf 113809185431687)) (node (lf 160532187676712) (lf 8255332411) (lf 160532187676712) (lf 160532187676712)) (node (lf 1531963) (lf 3539291) (lf 1531963) (lf 1531963)) (node (lf 132505178595473) (lf 128653464518686) (lf 132505178595473) (lf 132505178595473))) (node (node (lf 12282159251) (lf 7584210991) (lf 12282159251) (lf 12282159251)) (node (lf 1433647) (lf 974959) (lf 1433647) (lf 1433647)) (node (lf 139100906021021) (lf 3441009) (lf 139100906021021) (lf 139100906021021)) (node (lf 14094483606) (lf 1523770) (lf 14094483606) (lf 14094483606))) (node (node (lf 120407194837147) (lf 16174940336) (lf 120407194837147) (lf 120407194837147)) (node (lf 132504104607889) (lf 3449251) (lf 132504104607889) (lf 132504104607889)) (node (lf 11806492703664571351088) (lf 3359103) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 68725987057749) (lf 126457662455886) (lf 68725987057749) (lf 68725987057749)))) (node (node (node (lf 13624270987) (lf 15101296856) (lf 2031736) (lf 13624270987)) (node (lf 4362330137) (lf 113643749955258445950943288) (lf 4362330137) (lf 4362330137)) (node (lf 11437512780695877238806) (lf 3522875) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 100949364644899552838074382) (lf 100066027552796) (lf 100949364644899552838074382) (lf 100949364644899552838074382))) (node (node (lf 936828446616682632) (lf 13282196226605859799080) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 30239724199943) (lf 114852675792889672658419804) (lf 30239724199943) (lf 30239724199943)) (node (lf 11585104750433446215706) (lf 3514795) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 16309248211) (lf 1425454) (lf 16309248211) (lf 16309248211))) (node (node (lf 972861642219094152) (lf 7449927759) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11142328842871013425166) (lf 8658067577) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1581243) (lf 3391859) (lf 1581243) (lf 1581243)) (node (lf 16711884953) (lf 138550948364346) (lf 16711884953) (lf 16711884953))) (node (node (lf 120407194820755) (lf 111830139851395168316571698) (lf 120407194820755) (lf 120407194820755)) (node (lf 32439284424723) (lf 3383707) (lf 32439284424723) (lf 32439284424723)) (node (lf 15503843527) (lf 3473791) (lf 15503843527) (lf 15503843527)) (node (lf 139103053766813) (lf 138552290541646) (lf 139103053766813) (lf 139103053766813))))) (node (node (node (node (lf 1138823) (lf 6510338139) (lf 136354072559706) (lf 1138823)) (node (lf 990895282651873428) (lf 68727597867123) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 102266796662930) (lf 3440943) (lf 102266796662930) (lf 102266796662930)) (node (lf 58829979639883) (lf 86871082516496) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 1171471) (lf 194621209362531) (lf 136355146301546) (lf 1171471)) (node (lf 4362313753) (lf 16711876792) (lf 4362313753) (lf 4362313753)) (node (lf 35737953558553) (lf 3408207) (lf 35737953558553) (lf 35737953558553)) (node (lf 114363102478478) (lf 100066161770526) (lf 114363102478478) (lf 114363102478478))) (node (node (lf 10201768082) (lf 1925290) (lf 10201768082) (lf 10201768082)) (node (lf 100067236438150) (lf 16980345020) (lf 100067236438150) (lf 100067236438150)) (node (lf 35738222026805) (lf 3424615) (lf 35738222026805) (lf 35738222026805)) (node (lf 14564352199) (lf 1490998) (lf 14564352199) (lf 14564352199))) (node (node (lf 50029859676187) (lf 111225898279995991999184976) (lf 50029859676187) (lf 50029859676187)) (node (lf 62125695688749) (lf 8658034785) (lf 62125695688749) (lf 62125695688749)) (node (lf 1532079) (lf 3473785) (lf 1532079) (lf 1532079)) (node (lf 121510733373595) (lf 126456722931776) (lf 121510733373595) (lf 121510733373595)))) (node (node (node (lf 13355901063) (lf 6376087583) (lf 128657893703776) (lf 13355901063)) (node (lf 2080563215) (lf 8121147447) (lf 2080563215) (lf 2080563215)) (node (lf 31339772796967) (lf 3408183) (lf 31339772796967) (lf 31339772796967)) (node (lf 119860593516682) (lf 85772107743256) (lf 119860593516682) (lf 119860593516682))) (node (node (lf 25840603750407) (lf 108203214782563847118569510) (lf 25840603750407) (lf 25840603750407)) (node (lf 4362280977) (lf 8389615675) (lf 4362280977) (lf 4362280977)) (node (lf 136901614297241) (lf 3391835) (lf 136901614297241) (lf 136901614297241)) (node (lf 62128917192783) (lf 123155906297886) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 10671562903) (lf 7584211051) (lf 10671562903) (lf 10671562903)) (node (lf 32438747488267) (lf 1056863) (lf 32438747488267) (lf 32438747488267)) (node (lf 68723570860085) (lf 3441003) (lf 68723570860085) (lf 68723570860085)) (node (lf 14497235142) (lf 136351656640566) (lf 14497235142) (lf 14497235142))) (node (node (lf 50031738740763) (lf 1974480) (lf 50031738740763) (lf 50031738740763)) (node (lf 62126769446959) (lf 3162371) (lf 62126769446959) (lf 62126769446959)) (node (lf 1433759) (lf 3416479) (lf 1433759) (lf 1433759)) (node (lf 120410617757850) (lf 138551351017536) (lf 120410617757850) (lf 120410617757850)))) (node (node (node (lf 10201669766) (lf 123709890961617) (lf 1917034) (lf 10201669766)) (node (lf 2080612369) (lf 2039929) (lf 2080612369) (lf 2080612369)) (node (lf 11437512781245968695334) (lf 3359035) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 100949364644900102929465414) (lf 123155503644696) (lf 100949364644900102929465414) (lf 100949364644900102929465414))) (node (node (lf 113810124972175) (lf 15503769766) (lf 113810124972175) (lf 113810124972175)) (node (lf 1368103) (lf 8255266907) (lf 1368103) (lf 1368103)) (node (lf 33539064422427) (lf 3318163) (lf 33539064422427) (lf 33539064422427)) (node (lf 132506252353681) (lf 131951999451166) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 10671546503) (lf 7449960551) (lf 10671546503) (lf 10671546503)) (node (lf 26941189349415) (lf 974943) (lf 26941189349415) (lf 26941189349415)) (node (lf 139101174472861) (lf 3457393) (lf 139101174472861) (lf 139101174472861)) (node (lf 1777753) (lf 126456320278586) (lf 1777753) (lf 1777753))) (node (node (lf 120407060603027) (lf 1990771) (lf 120407060603027) (lf 120407060603027)) (node (lf 105564995960976) (lf 3482023) (lf 105564995960976) (lf 105564995960976)) (node (lf 106115557171377) (lf 3383707) (lf 106115557171377) (lf 106115557171377)) (node (lf 68725987057741) (lf 128656685744206) (lf 68725987057741) (lf 68725987057741)))) (node (node (node (lf 13624369291) (lf 15101296848) (lf 2064508) (lf 13624369291)) (node (lf 6509813785) (lf 113643749955258445950812216) (lf 6509813785) (lf 6509813785)) (node (lf 12416639155) (lf 3375425) (lf 12416639155) (lf 12416639155)) (node (lf 114912858267791) (lf 105563585773596) (lf 114912858267791) (lf 114912858267791))) (node (node (lf 10403094675) (lf 109412288176133265261609002) (lf 10403094675) (lf 10403094675)) (node (lf 56628540203047) (lf 114852675792889672658419772) (lf 56628540203047) (lf 56628540203047)) (node (lf 11585104749883086422042) (lf 3162467) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14698569875) (lf 105565330604086) (lf 14698569875) (lf 14698569875))) (node (node (lf 972878684850667656) (lf 7449927727) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 11142328842320922066958) (lf 8658067569) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1581239) (lf 3424627) (lf 1581239) (lf 1581239)) (node (lf 136904298930329) (lf 113262583201856) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 120407194820747) (lf 1990866) (lf 120407194820747) (lf 120407194820747)) (node (lf 63225878470707) (lf 3178789) (lf 63225878470707) (lf 63225878470707)) (node (lf 13893165191) (lf 3506559) (lf 13893165191) (lf 13893165191)) (node (lf 139103322218653) (lf 123159932829786) (lf 139103322218653) (lf 139103322218653))))) (node (node (node (node (lf 9799024774) (lf 6510338127) (lf 138553095848026) (lf 9799024774)) (node (lf 990895282651873420) (lf 68727597867061) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 133053390700723) (lf 3457327) (lf 133053390700723) (lf 133053390700723)) (node (lf 129207314800843) (lf 105562780467216) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 43432789811215) (lf 1892455) (lf 138554169589866) (lf 43432789811215)) (node (lf 4362313745) (lf 8389615731) (lf 4362313745) (lf 4362313745)) (node (lf 66524816023607) (lf 3457359) (lf 66524816023607) (lf 66524816023607)) (node (lf 114363102445710) (lf 105563719991326) (lf 114363102445710) (lf 114363102445710))) (node (node (lf 10470203538) (lf 15772237994) (lf 10470203538) (lf 10470203538)) (node (lf 7046832169) (lf 1056891) (lf 7046832169) (lf 7046832169)) (node (lf 35738222026797) (lf 3457383) (lf 35738222026797) (lf 35738222026797)) (node (lf 14564352151) (lf 126456051843126) (lf 14564352151) (lf 14564352151))) (node (node (lf 50031738724379) (lf 111225898279995991999184944) (lf 50031738724379) (lf 50031738724379)) (node (lf 35737416622121) (lf 8658034753) (lf 35737416622121) (lf 35737416622121)) (node (lf 1532063) (lf 3187075) (lf 1532063) (lf 1532063)) (node (lf 120410684874907) (lf 128655746220096) (lf 120410684874907) (lf 120410684874907)))) (node (node (node (lf 13356032135) (lf 6375989279) (lf 136354475212896) (lf 13356032135)) (node (lf 17044242358287) (lf 7986896999) (lf 17044242358287) (lf 17044242358287)) (node (lf 65424767508531) (lf 3424567) (lf 65424767508531) (lf 65424767508531)) (node (lf 128657491845258) (lf 86871619387416) (lf 128657491845258) (lf 128657491845258))) (node (node (lf 43433863536647) (lf 108203214782563297027211302) (lf 43433863536647) (lf 43433863536647)) (node (lf 6510092313) (lf 8255332459) (lf 6510092313) (lf 6510092313)) (node (lf 105565532897432) (lf 3473755) (lf 105565532897432) (lf 105565532897432)) (node (lf 132506252353743) (lf 1294366) (lf 132506252353743) (lf 132506252353743))) (node (node (lf 100615582834823) (lf 7584211047) (lf 100615582834823) (lf 100615582834823)) (node (lf 58827831894059) (lf 1007735) (lf 58827831894059) (lf 58827831894059)) (node (lf 68723570860077) (lf 3457387) (lf 68723570860077) (lf 68723570860077)) (node (lf 14497235094) (lf 113262180548666) (lf 14497235094) (lf 14497235094))) (node (node (lf 50031738707987) (lf 1974448) (lf 50031738707987) (lf 50031738707987)) (node (lf 62126769446929) (lf 3187075) (lf 62126769446929) (lf 62126769446929)) (node (lf 1581121) (lf 3441021) (lf 1581121) (lf 1581121)) (node (lf 1810525) (lf 123159127523406) (lf 1810525) (lf 1810525)))) (node (node (node (lf 13624254603) (lf 123709823844560) (lf 1966192) (lf 13624254603)) (node (lf 4362330141) (lf 66528306077785) (lf 4362330141) (lf 4362330141)) (node (lf 11437512781245968695318) (lf 3391803) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 100949364644900102929465358) (lf 1245208) (lf 100949364644900102929465358) (lf 100949364644900102929465358))) (node (node (lf 113810124955787) (lf 66528037642343) (lf 113810124955787) (lf 113810124955787)) (node (lf 30239724216359) (lf 8255266875) (lf 30239724216359) (lf 30239724216359)) (node (lf 11585104750433446281258) (lf 3375457) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 123159329751184) (lf 136350046027806) (lf 123159329751184) (lf 123159329751184))) (node (node (lf 12282159239) (lf 7449960527) (lf 12282159239) (lf 12282159239)) (node (lf 11142328842871013457958) (lf 909407) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 105565801365660) (lf 3482023) (lf 105565801365660) (lf 105565801365660)) (node (lf 16711950553) (lf 128655343566906) (lf 16711950553) (lf 16711950553))) (node (node (lf 120407060603019) (lf 111830139851395719213367378) (lf 120407060603019) (lf 120407060603019)) (node (lf 1466419) (lf 3514795) (lf 1466419) (lf 1466419)) (node (lf 178126521466952) (lf 3408255) (lf 178126521466952) (lf 178126521466952)) (node (lf 139103322218715) (lf 131955220676686) (lf 139103322218715) (lf 139103322218715)))) (node (node (node (lf 13624500363) (lf 15101264080) (lf 128658296356966) (lf 13624500363)) (node (lf 4362330129) (lf 113643749955258445145505848) (lf 4362330129) (lf 4362330129)) (node (lf 12416639143) (lf 3522881) (lf 12416639143) (lf 12416639143)) (node (lf 113813078204559) (lf 113260167282716) (lf 113813078204559) (lf 113813078204559))) (node (node (lf 14161191059) (lf 109412288176133265261412394) (lf 14161191059) (lf 14161191059)) (node (lf 56628003266567) (lf 114852675792889672121417788) (lf 56628003266567) (lf 56628003266567)) (node (lf 12685107379) (lf 3309923) (lf 12685107379) (lf 12685107379)) (node (lf 16309182611) (lf 113261912113206) (lf 16309182611) (lf 16309182611))) (node (node (lf 972878684850651272) (lf 7449731119) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 97318524510375) (lf 8658067553) (lf 97318524510375) (lf 97318524510375)) (node (lf 1581231) (lf 3375481) (lf 1581231) (lf 1581231)) (node (lf 104576584825608357357961290) (lf 119859653066816) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 86322065875085) (lf 1990834) (lf 86322065875085) (lf 86322065875085)) (node (lf 63225878437907) (lf 3309861) (lf 63225878437907) (lf 63225878437907)) (node (lf 15503777927) (lf 3539327) (lf 15503777927) (lf 15503777927)) (node (lf 138553499295962) (lf 1785946) (lf 138553499295962) (lf 138553499295962))))) (node (node (node (node (lf 1105927) (lf 6510338079) (lf 1835104) (lf 1105927)) (node (lf 990895282651824268) (lf 8121147507) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 133053122240658) (lf 3506479) (lf 133053122240658) (lf 133053122240658)) (node (lf 120410416439435) (lf 123154966773776) (lf 120410416439435) (lf 120410416439435))) (node (node (lf 25840603750411) (lf 108203214782563847118798918) (lf 136355548954736) (lf 25840603750411)) (node (lf 6509797393) (lf 8389615723) (lf 6509797393) (lf 6509797393)) (node (lf 66524279136281) (lf 3490127) (lf 66524279136281) (lf 66524279136281)) (node (lf 113813011087502) (lf 113260301500446) (lf 113813011087502) (lf 113813011087502))) (node (node (lf 1237015) (lf 68727060930667) (lf 1237015) (lf 1237015)) (node (lf 1400875) (lf 1056887) (lf 1400875) (lf 1400875)) (node (lf 35738222026781) (lf 3309929) (lf 35738222026781) (lf 35738222026781)) (node (lf 14564253847) (lf 128655075131446) (lf 14564253847) (lf 14564253847))) (node (node (lf 32437673615379) (lf 111225898279995991998988336) (lf 32437673615379) (lf 32437673615379)) (node (lf 62125695688745) (lf 8657969249) (lf 62125695688745) (lf 62125695688745)) (node (lf 1499311) (lf 3375485) (lf 1499311) (lf 1499311)) (node (lf 120960977617050) (lf 131954281152576) (lf 120960977617050) (lf 120960977617050)))) (node (node (node (lf 84122371432583) (lf 1843297) (lf 138553498501216) (lf 84122371432583)) (node (lf 87421510402190) (lf 7986896951) (lf 87421510402190) (lf 87421510402190)) (node (lf 65424767508519) (lf 3473719) (lf 65424767508519) (lf 65424767508519)) (node (lf 7315497035) (lf 105563317338136) (lf 7315497035) (lf 7315497035))) (node (node (lf 43433863667727) (lf 1892550) (lf 43433863667727) (lf 43433863667727)) (node (lf 6510092305) (lf 8255332443) (lf 6510092305) (lf 6510092305)) (node (lf 136352328261814) (lf 3490139) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709085573265) (lf 126454441230366) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 10671546515) (lf 7584211023) (lf 10671546515) (lf 10671546515)) (node (lf 102266259726474) (lf 1007711) (lf 102266259726474) (lf 102266259726474)) (node (lf 139101174472891) (lf 3375473) (lf 139101174472891) (lf 139101174472891)) (node (lf 14497136790) (lf 119859250413626) (lf 14497136790) (lf 14497136790))) (node (node (lf 50031738707979) (lf 16174940336) (lf 50031738707979) (lf 50031738707979)) (node (lf 132503030849681) (lf 3293443) (lf 132503030849681) (lf 132503030849681)) (node (lf 4362543153) (lf 3539325) (lf 4362543153) (lf 4362543153)) (node (lf 68725987057755) (lf 1687630) (lf 68725987057755) (lf 68725987057755)))) (node (node (node (lf 10403045515) (lf 123709823844560) (lf 1982578) (lf 10403045515)) (node (lf 6509813789) (lf 113643749955258445950943320) (lf 6509813789) (lf 6509813789)) (node (lf 11437512781245968597014) (lf 3506491) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 100949364644900102929432590) (lf 86871887822876) (lf 100949364644900102929432590) (lf 100949364644900102929432590))) (node (node (lf 113810124955783) (lf 66528037642313) (lf 113810124955783) (lf 113810124955783)) (node (lf 56628003282983) (lf 8255135803) (lf 56628003282983) (lf 56628003282983)) (node (lf 11585104750433446281242) (lf 3490145) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1728595) (lf 119858445107246) (lf 1728595) (lf 1728595))) (node (node (lf 828746454143238280) (lf 7449960495) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11142328842871013457934) (lf 14093889000144529899614) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 138551351550138) (lf 3359091) (lf 138551351550138) (lf 138551351550138)) (node (lf 15101272217) (lf 136351925076026) (lf 15101272217) (lf 15101272217))) (node (node (lf 120409073885339) (lf 111830139851395719213367346) (lf 120409073885339) (lf 120409073885339)) (node (lf 32439284441139) (lf 3547567) (lf 32439284441139) (lf 32439284441139)) (node (lf 1630279) (lf 3441023) (lf 1630279) (lf 1630279)) (node (lf 123709890977949) (lf 136353267253326) (lf 123709890977949) (lf 123709890977949)))) (node (node (node (lf 9664831626) (lf 123709823844560) (lf 136354877866086) (lf 9664831626)) (node (lf 6509813777) (lf 2040024) (lf 6509813777) (lf 6509813777)) (node (lf 12282388647) (lf 3547567) (lf 12282388647) (lf 12282388647)) (node (lf 114363102478534) (lf 123155772080156) (lf 114363102478534) (lf 114363102478534))) (node (node (lf 14161207443) (lf 109412288176132714901618730) (lf 14161207443) (lf 14161207443)) (node (lf 127005875364007) (lf 2072796) (lf 127005875364007) (lf 127005875364007)) (node (lf 12550824107) (lf 3359079) (lf 12550824107) (lf 12550824107)) (node (lf 133055538421906) (lf 119858981978166) (lf 133055538421906) (lf 133055538421906))) (node (node (lf 1269787) (lf 70926084186217) (lf 1269787) (lf 1269787)) (node (lf 1450033) (lf 8658067521) (lf 1450033) (lf 1450033)) (node (lf 1581215) (lf 3424633) (lf 1581215) (lf 1581215)) (node (lf 104576584825608357357961242) (lf 123158187999296) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 121506572230805) (lf 16309174450) (lf 121506572230805) (lf 121506572230805)) (node (lf 133603213631667) (lf 3359023) (lf 133603213631667) (lf 133603213631667)) (node (lf 126457663250566) (lf 83572547584016) (lf 126457663250566) (lf 126457663250566)) (node (lf 123160135155868) (lf 126458467762266) (lf 123160135155868) (lf 123160135155868))))))
set_option maxRecDepth 65536 in
private def p1778656 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcfa113c289044d 0x2841d7433f86e6 0xd0c1b083028857 0xc7617b831c8607) (w 0xd42216c36106bd 0xbfa1a8c35f06c2 0xa2414b42ff86e6 0xdc416b435f846a)) (q (w 0xdcc1b8442f85f2 0x10c619f835c86e3 0xd12189c3730625 0xdc41ae434585e6) (w 0xdc605d80d486bb 0xf3a1bdc37b05ad 0xf12219c2b3056a 0x107a1e2c2890516))) (q (q (w 0xf161e283cb0522 0x44a06bc0cd01ad 0x5240b843cb824a 0xa140a582ba883f) (w 0x6b4135428585b2 0x2fe05f8230886b 0x1660eb804b00b1 0xa8a192c3550649)) (q (w 0xce419342a383b6 0xc3221bc307064f 0xdcc19442f185e2 0xf6219ac335061b) (w 0xc5a1ecc3cf0552 0xdac18a42f585ea 0xbd617a832e862f 0x67a207c2df081d)))) (q (q (q (w 0xddc16b419f82f2 0x10e6179830486ef 0xff221dc1550581 0xef2101c4070406) (w 0xde221ec3f70516 0xc1616b830506aa 0xbdc184443f81b2 0x11061b583688613)) (q (w 0xf041ef81250819 0x7260e481a68887 0xfa2222c1bb0399 0xcaa223c3bb0516) (w 0xb641f4432b86d6 0x6b41f7444985be 0xf7c17183e88897 0xba4172840c889b))) (q (q (w 0xadc200440d889a 0x8aa219c43307aa 0x81c203422b846a 0xbcc1a94207875a) (w 0xd5e1b9835685e7 0x417d836505d5 0x24c1c343738162 0xd661b58358889b)) (q (w 0x2227c0cd01b5 0xd02175c2ed05d6 0xdac18042ed862e 0x2a41d04315862a) (w 0xd06054839c862f 0xf6a17bc2f70631 0x29c1c143198292 0xd541a64383872e))))) (q (q (q (q (w 0xe5e066823c869b 0xc2c1a4c36b0691 0xd6c1b0834a873b 0xd6e17b81348697) (w 0x12228c0bb0225 0x91c15e4037806e 0xd0e1b0834288a7 0x74200bc0170345)) (q (w 0x10c4114436182f6 0xfbc10483fc8863 0xbe41b382bc88ab 0x3dc07c837285f3) (w 0xb7417483ea86e7 0x23c00d81a688af 0xd7414d4459806a 0xa6e143828305ae))) (q (q (w 0xb5c0ee832b06e9 0x77417c832886bb 0x4e004801285f3 0x9f200bc01b002d) (w 0x6ac13140ff81fe 0x116e1ba82d68653 0xb5c1b4836b06e9 0xdae1b382ba86d3)) (q (w 0xdf210ac1a90429 0xb5c09d837585ee 0xd7c1a882628277 0xc4618f831086a3) (w 0x2e0e5800b0399 0x2e005817f0395 0xd5418fc37905ad 0xde60e981ca86ab)))) (q (q (q (w 0x89a1a9c35506a5 0xce41bd4227846a 0x5d219bc211066e 0xce419741758642) (w 0xcbe1ba82d68643 0x90c120801d0315 0xcbe19781368317 0xd7a19cc035006d)) (q (w 0xaac142435585c2 0xbe615482f8850b 0x2c2000c2ef0001 0xbf405842ef85f6) (w 0xb5e1be82d68163 0x217dc3650675 0xccc0ba40018666 0xbf616f841e82eb))) (q (q (w 0x872199c28b0795 0xcac191433b83aa 0x99e1a982668647 0x9ea00cc0190319) (w 0x6dc13f4353836e 0x99a1afc0f504ff 0x60c17c4267848e 0x5d41a342f9848e)) (q (w 0xd960c28240868f 0x21c042803b0085 0x9540c1835c8077 0x21e05982308087) (w 0xcde12781ab066d 0x6fa1aec2470571 0xfe0e781cb007e 0x8ba0dfc28306b9)))))) (q (q (q (q (q (w 0x14c0e741cb82ee 0x8bc00680c286bb 0x5e4117400d8462 0xdd60dc827a8187) (w 0x98a0c4c1890345 0x10bc15c834f052a 0x7320d1c24706d2 0x640d241cd837a)) (q (w 0x9f200cc179033e 0xbd409c417981ea 0x98e17b8138833f 0x73a07ec0fd05d5) (w 0x6740f5429583ae 0x69a0cec1bb03a2 0x69e1b0817b03ca 0xe20f2c2a708a5))) (q (q (w 0x7641c940138026 0x69201cc1230886 0xf82018c17b0062 0x34c11d4123815a) (w 0xd141a682650452 0xb4c16a82cb05e6 0x92415d40d3859e 0x5fe0bf81d08493)) (q (w 0x7461c380a5073d 0x8ca01cc0390781 0xc5409a417d82fa 0x101c10283ee8467) (w 0xae6103833904cb 0xf8215dc207009e 0x1e40ce42f582be 0x81c13282030572)))) (q (q (q (w 0x69c1a0419d8576 0x1c42038205000a 0xf84101808f00f6 0x69e103819d02be) (w 0x7aa132c15f0245 0x140c3807b0392 0x9941c8405380a6 0x81c0d3804b00a6)) (q (w 0x67420382050406 0x1e4027808e80a7 0x80c103819d00a6 0x1e60c2824480a7) (w 0x10620c2c22104e9 0xc2406a419d8542 0x7260618410834f 0x4d20f5c1b101e5))) (q (q (w 0x6920a5c0f70296 0x23c10d80810026 0x20602981af0066 0x61616782d30309) (w 0x40c13e813f0485 0x4fe13e827b0082 0xfb41d380a107b5 0x81e22883b88407)) (q (w 0xb5a122c2e70651 0xaac0a4826586b6 0x656191819484eb 0x29e1cd80a70709) (w 0xe920c9c1830325 0x78215cc38d015a 0x33411d42bb8306 0xc8e155831e859f))))) (q (q (q (q (w 0xca622b840f07bd 0x35a19cc0150041 0x5400f40d784ae 0xd6e0ad83c28683) (w 0x52a122c24f0489 0xb6c0f2414b8556 0xe60b6803883cb 0x6fa0b6c2b5059d)) (q (w 0xb6414d41bf855a 0xb3e17383368537 0x5b2021c2b30085 0xb840df416d84ae) (w 0xa6e152829a837f 0x10a102c205059d 0xb7c13a40438412 0x6c0f1818c84eb))) (q (q (w 0x78e11082288037 0x90c120801d019d 0x5ce0b982c0803b 0x106420b82830835) (w 0xb3e11a82988483 0xdec190827f03bd 0x3ec08a427f8552 0xcde10e805285cf)) (q (w 0x8840b6834b04ed 0x5741dc434b8562 0xda6149819c86c3 0x44a09cc2b50271) (w 0x88405d816d073a 0xd1a1bec0fb051e 0x31411c818f0382 0x8fc13c82770302)))) (q (q (q (w 0xdf406a8229045a 0x96c1568221019a 0xc3c1a683450872 0x3ec089830b06b2) (w 0x9b20c0c2910176 0x64a0b9c36902e6 0x69c16b418f84aa 0x69e0d8826e8327)) (q (w 0xfca0d8c2db0645 0x5b20e0c25d04ae 0x67c0f0416d848e 0x7c40ba419f856e) (w 0x786063824282eb 0x3520bac1f302e9 0xcf411141f18466 0xa9c125826683e7))) (q (q (w 0x1a603482ea8453 0x872116c26305ad 0x7b410f4233835e 0x5d60ba80b0843f) (w 0x4d211cc2e1059d 0xbfc18980d50222 0x43408781f08223 0xaac088831b05fa)) (q (w 0x3c40d3410d8292 0x36c0468118821f 0xbbc03380688223 0x4440a680b9016a) (w 0xc2409d81350296 0xaac16b82f70622 0x95c066826480cf 0x2d6081827c80d3))))))) (q (q (q (q (q (q (w 0x9e01580270001 0xe5a015c0410205 0x2e612e82b70306 0x33406b83150271) (w 0xa9c15484008223 0x95412583f48233 0x96c05d843e8273 0x9ec20b414b8522)) (q (w 0x7c607a832e834f 0x8fe15b82ab0809 0x98e14780fb065d 0x99605480af0701) (w 0x46420282b30849 0xfcc12383f48233 0xf0c092841884cf 0xed414483ae84df))) (q (q (w 0x1b4037800084ef 0x1b605d81e28003 0xe02037c28b0831 0x9e61c18097013e) (w 0xf62131c2b104c5 0xaac20d423f847e 0x11341cf42ab87a2 0xe3a13cc2790756)) (q (w 0x109a04dc0a10136 0xaea156c3c90516 0x99c15e42bb8566 0xa241eb426787f2) (w 0xa9420d42bd87a6 0xb3e1448410854b 0x63a175c15107a1 0xa3c173418f8412)))) (q (q (q (w 0xbfe146834a85cf 0x432034c2b500d1 0xa44103410d85a2 0x89e1268226840f) (w 0x8a2104c2090575 0x13402b422985b6 0x176008805c80af 0x111215ac25507e1)) (q (w 0x26c15c42bb80a2 0xae60d5818e8137 0xf8a185c1690759 0xad420e430f8856) (w 0xc4e079826c856b 0xad4129825907e5 0xeb405083e0856b 0x29e13280a6862b))) (q (q (w 0x14c132c1d5053d 0xcf60fa82be8647 0x34c1b1434580a6 0x8d41aa8221048e) (w 0x105c20a841b0482 0xee420c84110826 0xdd419180d383a6 0x59c02a817b039e)) (q (w 0xeb410683ee80ab 0x5a41a28055039f 0xc40ad831280ab 0x73c02981ad02ce) (w 0x5f2018c16900aa 0x1e2018c0310182 0xc400181cf019e 0xe0b4816702c2))))) (q (q (q (q (w 0xc61d6820b07f9 0x9ea001c1690006 0xdd40184055838a 0xd14018407982d2) (w 0x5dc0db83788183 0x10b41138185052e 0xd9c1b6833f06ae 0x8d411082d30596)) (q (w 0x5f60018004819f 0xaec0ea816701a5 0x30403c805302fa 0xd940bf40c18062) (w 0xc00280510376 0xeb2001c0310182 0xf840d78389013a 0x7a4029815b002e))) (q (q (w 0x6fa001c003030e 0x106c1208419019e 0x105400bc4170826 0x7b403c80518822) (w 0x14c001834504ca 0xd940e74003839e 0xd42001c0310006 0x104c20d8241048e)) (q (w 0x1e611a82d50596 0x14a001c1690005 0xe00180c1886a 0x73a067c21b00a5) (w 0x622001c1690006 0x30c00140d3806a 0x1052001c169039e 0xd94061841100f2)))) (q (q (q (w 0x14c0e981d50832 0x33c0d481ad0432 0xc415f8053039e 0x14203cc03106ea) (w 0x75403c81f503da 0x9ac061836500a6 0xdd4029821d039e 0x7241b2801680a3)) (q (w 0x7d40f68415053e 0x73c02981ad0426 0xc41ba805100f2 0x28c052837e802f) (w 0xe04055838a8063 0x28c1d040318062 0xbd402981f700a3 0x14c0eb8395002e))) (q (q (w 0xcdc067845500f3 0x116401b81a08147 0x15413d81bd0386 0xd40474037802e) (w 0xdc00d818d00aa 0x28c00b8053043a 0xd60b580168037 0x6e029801b0435)) (q (w 0x49c05d84310539 0x75c01a83950772 0x88411a821d03a6 0x640608411082a) (w 0x10641e18413082e 0xb4c16a82cb0036 0x66051800300a6 0x5c00dc04f0399)))))) (q (q (q (q (q (w 0x4c0408020806f 0x34c01981a5038e 0x4e02981d7002e 0x4c1c480ab05e9) (w 0x14c19b81d7072a 0x4e0518019002e 0x14c19b80790435 0x5ec1ae40138026)) (q (w 0x4b41504019802e 0x4c19d80528067 0x14c0eb82188027 0x14c0d78388809f) (w 0x5c17a80ab0026 0x4bc02e405588aa 0x8040af808f00fe 0xe5402582950336))) (q (q (w 0x6bc00b800300aa 0x4c02982130032 0xc41f0405588aa 0xdc022815f00b2) (w 0x6bc00881fb002e 0x4c02982130032 0x9a407682f48033 0x5dc113833f069e)) (q (w 0x6420b803f0442 0x104c20a8389046a 0x84c02a84190392 0x6a400b82d50596) (w 0x4c02981af035a 0x2ac1ca401988aa 0x4c0d783890063 0x64029804f08aa)))) (q (q (q (w 0xe8200cc01705ea 0x99400c4037814a 0x7dc01b401980a6 0x13c018403f80a6) (w 0x10540d98389007e 0xbd400c801300a6 0x342084013802e 0xee407d82ff0063)) (q (w 0x91c0b2816b07a2 0x106c1ba84170506 0x4c20c83c30826 0xcf400c80170006) (w 0xee2001c01900a6 0xc8c001401382d6 0xc01a801c8007 0xee2001c01702ca))) (q (q (w 0xa2c1e3401782ce 0x4e412784208033 0xb6416d8426806b 0xf0c0248394807f) (w 0xe9c02183b0808b 0x1ac0ef40498752 0x654104404f8006 0x1ac12a8183004a)) (q (w 0xfbc1d684130712 0xc0d481b307fa 0x10a012c1ed043a 0x2841f240538522) (w 0x2841ee40558816 0x4cc0f240598752 0xc841b3823d0412 0x6c41bd842f069a))))) (q (q (q (q (w 0x176001824705b6 0x56c00cc0190845 0xc0f8827e80f3 0x2060d9831280ff) (w 0x28e0af816b043a 0x92052c1690169 0x960fe80a30316 0xebc1d182910091)) (q (w 0xa4418280da8093 0x40a051c0030176 0x52413340ab82b6 0x5241f240b587b6) (w 0x116c195807f0412 0x60c02e40c18006 0x2d402ec4150826 0x9401f845b0882))) (q (q (w 0xc0f68131047e 0xa2c0b483bc819f 0xbe2069c3a707ee 0x6406dc3530006) (w 0x7b422382ad0292 0x34c0b48019807e 0x36a076c025019e 0xecc1d283b10292)) (q (w 0x7b406780d301da 0xc62067c025007e 0x13a03fc07f0182 0xbdc186813706be) (w 0x2d40a4836f06ce 0x1ac01f81ed07b6 0x34e0bc81368183 0x6dc027833105ee)))) (q (q (q (w 0x8fc0f6814904f6 0xee206dc06b0262 0xd3405c80ed817e 0xf941238209065a) (w 0x30400c80db07ce 0x7b4067806b00fe 0x9401f8131047e 0x2d40c184128033)) (q (w 0x116c195844103ba 0xfe001803f03da 0x5241f4828907c5 0x13c19882f701a6) (w 0xf140b4827700d6 0x6413d81b7007e 0x94098823f03da 0xd41f9401987fa))) (q (q (w 0x9400c80358272 0x7b402e83ee8033 0x9401a8131047e 0xd3405c8360806b) (w 0x9ec0db81dd065a 0xab4123843d0306 0x7b40ad803500f2 0x640128131047e)) (q (w 0x68c10240198006 0xff2012c0030356 0x6614f818b0032 0x6dc01ac0430825) (w 0x6420d403f84f6 0x9ec0e1822e8033 0x62c209404f8032 0x6dc144804300bb)))))))) (q (q (q (q (q (q (q (w 0xfbc13d84190822 0x7b4224804f07fa 0x2aa00cc01903aa 0x13e13d827d037a) (w 0x106c0fe81310032 0x640fd843a8033 0x5a400640798262 0x7b401a407f82d6)) (q (w 0x3940708372806b 0x64c089802d0052 0x33409280bb0146 0xf7420083ff077e) (w 0xb5c18880350806 0x6dc1f78169078a 0xee40e0807f04f6 0x1034098843302d6))) (q (q (w 0x101a014c00300f2 0xa403c802d862a 0xd616784188053 0x1e600c81310875) (w 0x6403c81fb080d 0xc5400d80a480f3 0x13a00dc13100f2 0x6e00d804f8262)) (q (w 0x106203cc1530581 0xfba03fc40705c6 0x62c014403f807e 0x7540ff4029809e) (w 0x48a027c01b0052 0x101c1ca82c102a6 0x7640ea8019009e 0xfaa00cc01b0052)))) (q (q (q (w 0x6e224842905ca 0xa620282df07b9 0x13e00c816307a1 0x641e88161001a) (w 0xfec0b28058814b 0xaf40214059879e 0xfa021c3cd07aa 0x6dc0218161078a)) (q (w 0x64052801b04f6 0x641e8401b83da 0x102402983c08087 0x59402140ab8816) (w 0xe407a8206816b 0xddc005828105e2 0xf040558291036e 0xc15a83df0812))) (q (q (w 0x15402983ba8073 0x2c0db80490142 0xe4187809b03b2 0x13c08c81ed0406) (w 0x29400d82650652 0x2e0218161016a 0x2ec17881790665 0xedc0b083bf06ee)) (q (w 0xf3c201828902c6 0xc01483ff07ba 0x6c13280588037 0x6405282b50016) (w 0x75c10e400b8232 0xa60ac83d08037 0x2e0c5800b0032 0x10641f082e5007d))))) (q (q (q (q (w 0x7b420c828b07fa 0x59404a83a28033 0x10c00c83990776 0x54416040198316) (w 0x56400580190086 0x66019800b8086 0x6401cc1d9053d 0x58402181590016)) (q (w 0xc0ee400b8086 0xfe00182108033 0x662021c003032d 0xc14d40498006) (w 0x14e001842e809f 0xdda02ac00305ad 0xc22d40598006 0x286001831e8137))) (q (q (w 0x9d2052c0030275 0xc19740ab8006 0x2e6001819e816b 0x1a2060c0030361) (w 0xc11440698006 0x19e0018066819f 0x52a069c0030325 0xc11640db8006)) (q (w 0xe001826281c3 0x106a072c11b0205 0x292089c41505b6 0xba420340a5819a) (w 0xb941f0411987c2 0x4640ea81238832 0x49605d83b88233 0x46608c829f0245)))) (q (q (q (w 0xf7a057c0af0711 0xdaa053c0a703a2 0xa9c12382db00a6 0x49e12d83708247) (w 0x41e0dd81b9020d 0x352096c2b100a5 0xac41e840d581d6 0x4de15783fc8267)) (q (w 0x1062067c1ab019d 0x106a09cc41505c2 0x10a09dc41905b2 0xacc1fe40438352) (w 0x934115414b8826 0x28e12d80a282a3 0x92036c25300d9 0xa240a8402585c6))) (q (q (w 0x35612880d482a3 0x48a036c29100d9 0x93c01241238496 0x5360a68248804b) (w 0x5e620b800b057d 0x292041c1570105 0xadc1e840a584ae 0x4ac151417b87fa)) (q (w 0x5fe126841082fb 0x6161d0809507c1 0x104a0c3c1fb0741 0x42c17e418984aa) (w 0x14c03480d30636 0x42e0a480cd021a 0x2761f0809d0711 0xeb2086c16102f5)))))) (q (q (q (q (q (w 0x9c0f94185830a 0x35e06680d7024e 0xbec01380a30445 0x38c07382ef0162) (w 0x9e066816d01ae 0x62051c16b0019 0xa0c0914019866a 0x5bc13440d7850e)) (q (w 0x50416040e38532 0x3340c180b901cf 0x95c06680668173 0x3dc07c802680cf) (w 0x19c184834d01f6 0x9e12b80550142 0x104c06680290231 0x101c16e841a80cf))) (q (q (w 0x49c181806c81ef 0x3dc0b9807e80db 0x10413d407f8232 0x56c0ac8103020a) (w 0x24c1c440418232 0x3e613e84168127 0x3de09d826501ed 0x9aa081c35b0231)) (q (w 0xbb409a41058896 0xb1c16280fb03c6 0x41403f41238592 0x19603280b8826b) (w 0xff205cc2c101ed 0xafc0f681f500ca 0x54c20983d10742 0x46407b80b9029e)))) (q (q (q (w 0xa82032c07f026a 0x8ec12f81810242 0x88403683010692 0xa4c16482c5024e) (w 0x1b4130812280db 0x10541e884110176 0x50403280670826 0x40c08c82c1029e)) (q (w 0x34408c815b001a 0x19409c804101f2 0x72020c0650226 0x4640ac804101a2) (w 0x1960ac801c8083 0x10608c804106c1 0x5c2024c1830091 0x10401f40678082))) (q (q (w 0x1b60808416807f 0x152029c04100a5 0x10402c40558082 0x1fe020809a80b3) (w 0x105a04dc0410141 0xdd420b40a1827e 0x34613982408173 0x2d207bc0ff082d)) (q (w 0x10403440b58082 0x34e02080d280d3 0x38206dc04101b5 0x10400140e18082) (w 0x2e00584168007 0x53207fc0410259 0x10405241018082 0x40e020810a814b))))) (q (q (q (q (w 0x9a071c04101c5 0x5fc20a40278082 0x42e12b83b88083 0xb0a089c0ad0729) (w 0x1e40164119830e 0xeb404b83a08247 0x48e0918097880e 0x48a03cc079012d)) (q (w 0xe82091c08903f6 0x24609183950122 0x1e60fd815f00f1 0x101a091c1690785) (w 0x1e41ca83e1015a 0x1441ca407983f6 0x57c03c83e100a3 0x9e203cc091075a))) (q (q (w 0xe22048c0a702be 0xde0af83e1006e 0xdc0c380930759 0x39c00140378122) (w 0xfbc0d98415049e 0x18c0eb8233043a 0x7d41fe815907a2 0x2541f0815b0786)) (q (w 0xdc1d68079030e 0x6241f74037812e 0x15418e806680c7 0x794220807e80cf) (w 0x5ac1d640798496 0x106a048c0f3013a 0x5040a481470232 0xafc0fd81548127)))) (q (q (q (w 0x2fc20840958582 0x9c40d98388812f 0x3ac20a80df01d2 0x1ac088805c814f) (w 0xfbc1e8802f0126 0x106414380c301ee 0xee413280a707fa 0x5a41d683e1017e)) (q (w 0x3ce132803481d3 0x3d407c40e981d2 0x964082841481ef 0x33400b4105849a) (w 0x38406382430826 0xf840498411020a 0xff40bd83d100d6 0x5840748169075a))) (q (q (w 0xe540d9801a802f 0xeb41f08099013a 0x206040826a8037 0x21e017808701b1) (w 0x10e404380c307dd 0x1054128810d0136 0x2fc1dc80a70102 0x5a41d680e9002e)) (q (w 0x87c104401787c2 0x45c022808d03ae 0x1fc0d482f10656 0x52c12a818f00b2) (w 0x106414583fd0826 0x26a03fc3c304ca 0x52c03f8255064a 0x9bc145818b0826))))))) (q (q (q (q (q (q (w 0x30c1f782650832 0x8c405983c307c2 0x11203fc1cb002e 0x9bc08b8047052a) (w 0x21e1e183e104ca 0x23609082a104dd 0xce01981db053d 0x3e420d813d0581)) (q (w 0xff409b817b0552 0xfbc0c58188813b 0x164063c1050392 0x106414582f1013a) (w 0x36600b83c30066 0x72403f804907dd 0x72402e83fd0822 0xc9400d841502a2))) (q (q (w 0x31c02c809b0686 0x364043809d02ee 0xf0c01984190516 0x2a024c089002e) (w 0x8640048011035e 0xa540eb805b043a 0xcc0978047008a 0x3dc08a4009802e)) (q (w 0xa2c1f0808d0012 0x5c1e180330832 0x2e11884108013 0x23400480d10472) (w 0x10b402480b307c2 0xcc20c828b00b2 0x27400d84150786 0xda004c0170112)))) (q (q (q (w 0x22415f801183f6 0x7240b18124806f 0x2401b8179012a 0x2602480170786) (w 0x22005c1050015 0x274005805905e2 0x106414580490166 0x2600b83c30066)) (q (w 0x24c03380a70025 0xf84046816507a2 0xf0c01984190516 0x241d6809d002e) (w 0x41405184108027 0x241d68013002e 0x85c04580428013 0x2cc0bb81f7022e))) (q (q (w 0x8c411783ad030a 0x10440e4816b07de 0x23402781d30786 0x99420c80b907c2) (w 0x4e004833d0836 0x9ac13681b30121 0x2340098239082a 0x164178842d07c2)) (q (w 0x2e4068809b064a 0x99420c8009067a 0x75c10a80e28027 0x7dc20a8395046a) (w 0xeb40c2801b0132 0x4c05f841102d2 0x2e413280d10832 0x16404d842d05e6))))) (q (q (q (q (w 0x4e004833d07c2 0x2fc1e1803300dd 0x45a009c01301e6 0x104405d80db0116) (w 0xf440b283ad001a 0x16403382f10126 0x23401984190516 0x4c1dc80a70786)) (q (w 0x75c02d400d87c2 0x484002800f009a 0xf4404182fd007a 0x106c04c839502c2) (w 0x4c1dc80a7067a 0x14c18d800d07c2 0xd0419c81e701e6 0x34185800903d2))) (q (q (w 0x5840ab8084802f 0x2419e8169030a 0x6c00a80168037 0x56006800903d2) (w 0xe54090800f00ad 0xf44002809905fa 0x1c403b8073075a 0x3e010807d003e)) (q (w 0x32417780fd01f1 0x42409480f50196 0xbf405a80e1000e 0x1cc1e880050126) (w 0x29c19e841b00ee 0x5a40c2400580be 0xf8420c8005000f 0x3400983b90012)))) (q (q (q (w 0x55a002c0530636 0x5f4028803b00ee 0xcf420d800f000a 0x4c1dc80a70012) (w 0x14c18d800d07c2 0x1ec03a8184800b 0x3cc0048015000a 0x24006800703ee)) (q (w 0x67406b80f8800b 0x104c08e811f0126 0x58400e823107a2 0x340028081082a) (w 0xcf420d83e10026 0x94420a40058012 0x104a003c3b90102 0x93c12583ef06ca))) (q (q (w 0x90c031400d882a 0x34136843501ba 0x1e004800b000e 0x14005c2a50171) (w 0x16004833d000e 0x1e16082eb062d 0x4c4002840707c2 0x4cc05c40098016)) (q (w 0x552004c09d0012 0x2e41fe400b83f2 0x3e0958112801b 0x4e002816b0059) (w 0xf8400ac0ef015d 0x5e1368005080e 0xb200ac01504d9 0xb200dc00502ca)))))) (q (q (q (q (q (w 0x7241f7401f82d2 0x3e401581a68043 0x9b40f583ee8057 0x5c1dc825d04d6) (w 0x7e002801e8067 0x7420981030786 0xf44004826d01be 0xee420d83e10036)) (q (w 0xb200bc033002e 0x1a407d80338246 0x67201bc3b9000a 0xa1c1e18419001e) (w 0x742098037051e 0x4c4002840707c2 0x1420383e1002a 0xa82007c01701ce))) (q (q (w 0x30c034803501ca 0xee400e841302f2 0x5040aa816703f2 0xafc16080f500da) (w 0x4c400780f90056 0x101c00b8007002e 0x104a003c3e1000a 0x3b2007c01d0216)) (q (w 0x1c20a804104a2 0xfbc15c83fc802b 0xc1c19380c30172 0x8bc059817701aa) (w 0xf8400284070462 0xa8200bc007082a 0xff201dc0f90236 0xb0c0fc80b10002)))) (q (q (q (w 0x5141d080b7017a 0x29406981410286 0xec01a80690152 0x104c06680170822) (w 0x240028407003a 0x5407c80f507a2 0xf841dc80eb0056 0xaa000c007082a)) (q (w 0x6000801782ce 0x2e160800b057d 0xd614680e7006d 0x6ac06a8437031d) (w 0x8bc1f780b302ee 0xd420881c90462 0x1420383e107fa 0xee40668007082a))) (q (q (w 0x4c00e84130016 0xf0a000c00107a2 0x2e147828d012e 0xee401180eb01b5) (w 0x4c1ca804b011e 0x101c1f080ad005a 0x1c20a8009000a 0x7c1e1800300be)) (q (w 0xf84000841b0292 0x1054208824d07a2 0x784055401f800e 0x106c1e883e10047) (w 0x93c010402d8002 0x2fc1e180fb005a 0xf440038415003a 0xda00fc01f044a))))) (q (q (q (q (w 0x52400f84130026 0xf441f080010836 0x1e40f7800c803f 0x10540048005080e) (w 0x420d8149000e 0x3600f83d107c2 0x3e400a80f50045 0x7c00684130056)) (q (w 0xf441f080010836 0x740058016801b 0x40c019400b801a 0x104c00983b901d6) (w 0x106c00682d10016 0x141f083d10002 0x6c00384150012 0x160af83ac8003))) (q (q (w 0xf0c015800300c2 0x5040ac83d102b6 0x416081530742 0x1c0ae800e800f) (w 0x2003c00102b2 0x41c1fe400982b2 0xa9415480f9034e 0x1c20d800102b6)) (q (w 0x60c00c803e8017 0x104c0d581ef03a6 0x2841f783fd053e 0x10640e481b70172) (w 0xa3c1458291034e 0x40ad83c3059a 0xd82006c0070836 0xac0e4822102da)))) (q (q (q (w 0xf4420d80c1069a 0x105400680070496 0x3e000815b0012 0xa1411b810102e9) (w 0xaac20c80d1004a 0x91406780c506ce 0x3fc1a7800f07de 0xac00683d10496)) (q (w 0x91c000815b0012 0x3e20a80070836 0x48417380450009 0xc4400782a10072) (w 0x341e1824b00aa 0x1c15583d1082a 0x40ad80090056 0x40ae8064800b))) (q (q (w 0x14006c413000f 0x9b407881b4800b 0x4002820f04d6 0x57c000400f8322) (w 0x4c04f83ac8027 0x3c1f7810f0712 0x104a002c001000a 0xcf41b2841b054e)) (q (w 0x3e0028407013a 0x3ca00ac15d0001 0x5e00284070186 0xee4013800907a1) (w 0x10540ad83c3002a 0x142038001086a 0x341d68017001e 0x5640ad802a8013))))))))) (q (q (q (w 0x44161400d8002 0x92c00680030282 0xff403580070826 0x106c0ac833d07a2) (w 0x56c1e183ad0012 0x101c0008435082a 0xe000815f000a 0xa2003c0650001)) (q (w 0xbc1e180bb089e 0x1541848013075a 0x56c1dc825d0016 0x104c00183ef0002) (w 0x40ad8031000e 0xa2c13284188007 0x101c000815b0786 0x540014001800a))) (w 0x2 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1778656 : (runProg 5 (evenMask 217) (s1778656,get4 s1778656 0) p1778656).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h43 h95 h97 h114
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u84 := (R u114 (R u82 Z909 82) 114)
  have u86 := (R u114 (R u82 Z912 82) 114)
  have u90 := (R u114 (R u82 Z914 82) 114)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u114 (R u98 Z1737 98) 114)
  have u102 := (R u114 (R u98 Z1740 98) 114)
  have u106 := (R u114 (R u98 Z1742 98) 114)
  have u50 := (R u114 Z2541 114)
  have u113 := (R u114 (R u98 (R u82 Z2577 82) 98) 114)
  have u116 := (R u114 (R u98 (R u82 Z2583 82) 98) 114)
  have u118 := (R u114 (R u98 (R u82 Z2586 82) 98) 114)
  have u122 := (R u114 (R u98 (R u82 Z2587 82) 98) 114)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u114 Z4002 114)
  have u81 := (R u114 Z4004 114)
  have u33 := (R u114 Z4088 114)
  have u107 := (R u114 (R Z4117 u43 43) 114)
  have good : Claims4 f s1778656 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z2380 u102 102) u106 106),Z4128,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z706,(R (R (R Z2964 u113 113) u123 123) u125 125),Z706,Z706⟩,⟨Z1277,Z3538,Z1277,Z1277⟩,⟨(R u34 Z1802 34),Z3896,(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u86 86) u102 102),Z2499,Z4158,(R (R (R Z298 u66 66) u86 86) u102 102)⟩,⟨(R u16 Z787 16),(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1394,Z3639,Z1394,Z1394⟩,⟨(R Z2006 u111 111),(R u114 Z3954 114),(R Z2006 u111 111),(R Z2006 u111 111)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R (R Z2747 u113 113) u118 118) u119 119) u125 125),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z963,(R (R (R (R Z3225 u118 118) u122 122) u125 125) u128 128),Z963,Z963⟩,⟨Z1500,Z3786,Z1500,Z1500⟩,⟨(R u34 Z2125 34),Z4041,(R u34 Z2125 34),(R u34 Z2125 34)⟩⟩,⟨⟨Z621,Z2877,Z621,Z621⟩,⟨Z1184,(R u63 Z3269 63),Z1184,Z1184⟩,⟨(R u127 (R u95 Z1592 95) 127),Z3861,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨Z2300,(R u114 Z4072 114),Z2300,Z2300⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u63 Z2396 63),Z4135,(R u65 Z118 65)⟩,⟨Z724,(R u63 Z3023 63),Z724,Z724⟩,⟨(R u18 Z1290 18),Z3543,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z1894,(R u114 Z3911 114),Z1894,Z1894⟩⟩,⟨⟨Z316,Z2616,Z4167,Z316⟩,⟨(R u16 Z793 16),(R u63 Z3127 63),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1412,Z3733,Z1412,Z1412⟩,⟨Z2011,Z3971,Z2011,Z2011⟩⟩,⟨⟨Z518,Z2762,Z518,Z518⟩,⟨Z1025,(R u63 Z3234 63),Z1025,Z1025⟩,⟨Z1504,Z3803,Z1504,Z1504⟩,⟨(R u107 Z2211 107),Z4046,(R u107 Z2211 107),(R u107 Z2211 107)⟩⟩,⟨⟨Z632,Z2884,Z632,Z632⟩,⟨Z1190,(R u63 Z3274 63),Z1190,Z1190⟩,⟨(R u127 (R u95 Z1598 95) 127),Z3874,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R (R Z2326 u111 111) u125 125),Z4077,(R (R Z2326 u111 111) u125 125),(R (R Z2326 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),Z2456,(R u114 Z4142 114),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨(R u16 Z778 16),(R u63 Z3036 63),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1356,Z3579,Z1356,Z1356⟩,⟨Z1958,Z3928,Z1958,Z1958⟩⟩,⟨⟨Z333,(R (R (R (R Z2642 u113 113) u116 116) u119 119) u123 123),Z333,Z333⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u63 Z3137 63),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1447,Z3741,Z1447,Z1447⟩,⟨Z2047,Z3976,Z2047,Z2047⟩⟩,⟨⟨(R u107 Z554 107),(R u63 Z2815 63),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1129,(R u63 Z3241 63),Z1129,Z1129⟩,⟨Z1536,Z3828,Z1536,Z1536⟩,⟨(R (R (R u107 Z2222 107) u111 111) u123 123),(R u114 Z4058 114),(R (R (R u107 Z2222 107) u111 111) u123 123),(R (R (R u107 Z2222 107) u111 111) u123 123)⟩⟩,⟨⟨Z648,(R (R (R Z2911 u116 116) u118 118) u128 128),Z648,Z648⟩,⟨Z1228,Z3333,Z1228,Z1228⟩,⟨(R Z1628 u31 31),Z3880,(R Z1628 u31 31),(R Z1628 u31 31)⟩,⟨Z2341,Z4108,Z2341,Z2341⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z2484 u80 80) u111 111) u128 128),(R u114 Z4150 114),(R u65 Z233 65)⟩,⟨(R u16 Z783 16),Z3093,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1367 u31 31),Z3596,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z1984,Z3944,Z1984,Z1984⟩⟩,⟨⟨(R Z401 u80 80),(R Z2673 u50 50),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z934,Z3198,Z934,Z934⟩,⟨(R Z1471 u31 31),Z3763,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u107 Z2102 107),(R u114 Z4027 114),(R u107 Z2102 107),(R u107 Z2102 107)⟩⟩,⟨⟨(R Z613 u80 80),(R u63 Z2823 63),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1154 u31 31),(R u63 Z3265 63),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u127 (R u95 Z1583 95) 127),Z3835,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R u107 Z2259 107),Z4064,(R u107 Z2259 107),(R u107 Z2259 107)⟩⟩,⟨⟨Z657,Z2938,Z657,Z657⟩,⟨Z1247,Z3341,Z1247,Z1247⟩,⟨(R u107 Z1789 107),Z3884,(R u107 Z1789 107),(R u107 Z1789 107)⟩,⟨Z2365,Z4113,Z2365,Z2365⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z2385 63),Z4131,(R u65 Z24 65)⟩,⟨(R Z720 u80 80),Z2966,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1282 u81 81) u90 90),Z3539,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z1866,Z3897,Z1866,Z1866⟩⟩,⟨⟨Z300,(R (R (R Z2512 u17 17) u33 33) u50 50),Z4160,Z300⟩,⟨(R u16 Z789 16),(R (R (R Z3123 u116 116) u122 122) u128 128),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1400,Z3682,Z1400,Z1400⟩,⟨(R (R Z2008 u111 111) u119 119),Z3964,(R (R Z2008 u111 111) u119 119),(R (R Z2008 u111 111) u119 119)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u90 90) u106 106),(R (R (R (R Z2748 u113 113) u118 118) u119 119) u125 125),(R (R (R Z509 u66 66) u90 90) u106 106),(R (R (R Z509 u66 66) u90 90) u106 106)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R (R Z3229 u118 118) u122 122) u128 128),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1501,Z3787,Z1501,Z1501⟩,⟨(R u107 Z2198 107),(R u114 Z4043 114),(R u107 Z2198 107),(R u107 Z2198 107)⟩⟩,⟨⟨Z622,Z2880,Z622,Z622⟩,⟨Z1186,(R u63 Z3270 63),Z1186,Z1186⟩,⟨(R u127 (R u95 Z1594 95) 127),Z3862,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨Z2311,Z4073,Z2311,Z2311⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u63 Z2398 63),Z4136,(R u65 Z129 65)⟩,⟨(R u16 Z729 16),(R u63 Z3025 63),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1343,Z3574,Z1343,Z1343⟩,⟨(R (R Z1900 u97 97) u102 102),Z3918,(R (R Z1900 u97 97) u102 102),(R (R Z1900 u97 97) u102 102)⟩⟩,⟨⟨Z317,Z2619,Z317,Z317⟩,⟨(R u16 Z794 16),(R u63 Z3128 63),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1430,Z3735,Z1430,Z1430⟩,⟨Z2019,Z3972,Z2019,Z2019⟩⟩,⟨⟨(R u107 Z545 107),(R u63 Z2808 63),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1037,(R u63 Z3235 63),Z1037,Z1037⟩,⟨Z1507,Z3805,Z1507,Z1507⟩,⟨(R (R (R u107 Z2217 107) u111 111) u123 123),Z4048,(R (R (R u107 Z2217 107) u111 111) u123 123),(R (R (R u107 Z2217 107) u111 111) u123 123)⟩⟩,⟨⟨Z634,(R (R (R (R Z2906 u116 116) u118 118) u119 119) u128 128),Z634,Z634⟩,⟨Z1191,Z3317,Z1191,Z1191⟩,⟨(R u127 (R u95 Z1599 95) 127),Z3875,(R u127 (R u95 Z1599 95) 127),(R u127 (R u95 Z1599 95) 127)⟩,⟨(R (R Z2328 u111 111) u125 125),Z4078,(R (R Z2328 u111 111) u125 125),(R (R Z2328 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),Z2472,(R u114 Z4144 114),(R (R (R Z191 u66 66) u84 84) u100 100)⟩,⟨(R u16 Z779 16),Z3071,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R Z1363 u31 31),Z3589,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z1979,Z3931,Z1979,Z1979⟩⟩,⟨⟨Z335,(R (R (R Z2646 u113 113) u119 119) u123 123),Z335,Z335⟩,⟨Z917,(R u63 Z3138 63),Z917,Z917⟩,⟨Z1455,Z3756,Z1455,Z1455⟩,⟨Z2057,Z3977,Z2057,Z2057⟩⟩,⟨⟨(R u107 Z556 107),(R u63 Z2817 63),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1130,(R u63 Z3242 63),Z1130,Z1130⟩,⟨Z1542,Z3829,Z1542,Z1542⟩,⟨Z2223,Z4059,Z2223,Z2223⟩⟩,⟨⟨Z651,Z2912,Z651,Z651⟩,⟨(R (R Z1229 u84 84) u86 86),Z3335,(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨Z1643,Z3881,Z1643,Z1643⟩,⟨Z2343,Z4109,Z2343,Z2343⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R (R Z2485 u80 80) u111 111) u128 128),(R u114 Z4152 114),(R u65 Z238 65)⟩,⟨(R u16 Z784 16),Z3094,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u95 Z1368 95),Z3614,(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z1991,Z3946,Z1991,Z1991⟩⟩,⟨⟨(R u65 Z437 65),Z2722,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z935,Z3199,Z935,Z935⟩,⟨(R Z1473 u31 31),Z3765,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u107 Z2103 107),Z4035,(R u107 Z2103 107),(R u107 Z2103 107)⟩⟩,⟨⟨(R Z616 u80 80),(R u63 Z2824 63),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1155 u31 31),(R u63 Z3266 63),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u127 (R u95 Z1586 95) 127),Z3837,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨Z2268,Z4067,Z2268,Z2268⟩⟩,⟨⟨Z659,(R (R (R (R Z2959 u113 113) u122 122) u123 123) u125 125),Z659,Z659⟩,⟨Z1248,Z3488,Z1248,Z1248⟩,⟨(R u107 Z1790 107),Z3885,(R u107 Z1790 107),(R u107 Z1790 107)⟩,⟨Z2371,Z4124,Z2371,Z2371⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u63 Z2390 63),Z4132,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R Z721 u80 80),Z2978,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1283 u81 81) u90 90),Z3540,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z1892,Z3903,Z1892,Z1892⟩⟩,⟨⟨Z309,Z2594,Z4161,Z309⟩,⟨(R u16 Z791 16),(R u63 Z3125 63),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1401,Z3684,Z1401,Z1401⟩,⟨(R (R Z2009 u111 111) u119 119),Z3966,(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩⟩,⟨⟨(R (R (R Z510 u66 66) u90 90) u106 106),(R (R (R Z2752 u113 113) u119 119) u125 125),(R (R (R Z510 u66 66) u90 90) u106 106),(R (R (R Z510 u66 66) u90 90) u106 106)⟩,⟨(R u18 Z983 18),(R u63 Z3232 63),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z1502,Z3789,Z1502,Z1502⟩,⟨(R u107 Z2200 107),Z4044,(R u107 Z2200 107),(R u107 Z2200 107)⟩⟩,⟨⟨Z628,Z2881,Z628,Z628⟩,⟨Z1187,(R u63 Z3271 63),Z1187,Z1187⟩,⟨(R u127 (R u95 Z1595 95) 127),Z3866,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨Z2320,Z4074,Z2320,Z2320⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u63 Z2402 63),Z4139,(R u65 Z130 65)⟩,⟨Z735,(R u63 Z3029 63),Z735,Z735⟩,⟨Z1345,Z3575,Z1345,Z1345⟩,⟨(R (R Z1903 u97 97) u102 102),Z3919,(R (R Z1903 u97 97) u102 102),(R (R Z1903 u97 97) u102 102)⟩⟩,⟨⟨Z319,Z2620,Z319,Z319⟩,⟨(R u16 Z796 16),(R u63 Z3135 63),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R Z1441 u84 84) u90 90),Z3738,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2045,(R u114 Z3974 114),Z2045,Z2045⟩⟩,⟨⟨Z546,(R u63 Z2811 63),Z546,Z546⟩,⟨Z1038,(R u63 Z3237 63),Z1038,Z1038⟩,⟨Z1509,Z3806,Z1509,Z1509⟩,⟨(R (R (R u107 Z2219 107) u111 111) u123 123),Z4053,(R (R (R u107 Z2219 107) u111 111) u123 123),(R (R (R u107 Z2219 107) u111 111) u123 123)⟩⟩,⟨⟨Z637,(R (R (R (R Z2907 u116 116) u118 118) u119 119) u128 128),Z637,Z637⟩,⟨Z1202,Z3318,Z1202,Z1202⟩,⟨Z1606,Z3876,Z1606,Z1606⟩,⟨Z2329,Z4105,Z2329,Z2329⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z2482 u111 111) u128 128),(R u114 Z4146 114),(R u65 Z227 65)⟩,⟨(R u16 Z780 16),Z3085,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1364 u31 31),Z3591,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z1982,(R u114 Z3933 114),Z1982,Z1982⟩⟩,⟨⟨Z341,Z2652,Z341,Z341⟩,⟨Z922,(R u63 Z3139 63),Z922,Z922⟩,⟨(R Z1469 u31 31),Z3758,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R (R Z2059 u100 100) u102 102),Z3979,(R (R Z2059 u100 100) u102 102),(R (R Z2059 u100 100) u102 102)⟩⟩,⟨⟨(R u107 Z558 107),(R u63 Z2820 63),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1151 u31 31),(R u63 Z3244 63),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R (R Z1547 u86 86) u90 90),Z3830,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u107 Z2255 107),Z4060,(R u107 Z2255 107),(R u107 Z2255 107)⟩⟩,⟨⟨Z653,Z2933,Z653,Z653⟩,⟨Z1235,Z3337,Z1235,Z1235⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3882,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,⟨Z2358,Z4110,Z2358,Z2358⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z2486 u80 80) u111 111) u128 128),Z4153,(R u65 Z239 65)⟩,⟨(R u16 Z785 16),Z3096,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u95 Z1372 95),Z3619,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z1997,Z3949,Z1997,Z1997⟩⟩,⟨⟨(R u65 Z441 65),Z2724,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z936,Z3201,Z936,Z936⟩,⟨(R u95 Z1474 95),Z3773,(R u95 Z1474 95),(R u95 Z1474 95)⟩,⟨(R u107 Z2106 107),Z4038,(R u107 Z2106 107),(R u107 Z2106 107)⟩⟩,⟨⟨(R Z617 u80 80),(R u63 Z2826 63),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1156,(R u63 Z3267 63),Z1156,Z1156⟩,⟨(R u127 (R u95 Z1588 95) 127),Z3858,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨Z2297,Z4069,Z2297,Z2297⟩⟩,⟨⟨Z702,(R (R (R (R Z2960 u113 113) u122 122) u123 123) u125 125),Z702,Z702⟩,⟨Z1254,Z3495,Z1254,Z1254⟩,⟨(R u107 Z1792 107),Z3886,(R u107 Z1792 107),(R u107 Z1792 107)⟩,⟨(R (R Z2376 u102 102) u106 106),(R u114 Z4126 114),(R (R Z2376 u102 102) u106 106),(R (R Z2376 u102 102) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨Z88,(R u63 Z2392 63),(R u114 Z4134 114),Z88⟩,⟨(R Z723 u80 80),(R u63 Z3019 63),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R (R Z1285 u81 81) u90 90),Z3542,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z1893,Z3909,Z1893,Z1893⟩⟩,⟨⟨Z314,Z2615,Z4163,Z314⟩,⟨(R u16 Z792 16),(R u63 Z3126 63),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1404,Z3686,Z1404,Z1404⟩,⟨(R (R Z2010 u111 111) u119 119),Z3969,(R (R Z2010 u111 111) u119 119),(R (R Z2010 u111 111) u119 119)⟩⟩,⟨⟨Z512,Z2755,Z512,Z512⟩,⟨Z1023,(R u63 Z3233 63),Z1023,Z1023⟩,⟨Z1503,Z3799,Z1503,Z1503⟩,⟨(R u107 Z2205 107),Z4045,(R u107 Z2205 107),(R u107 Z2205 107)⟩⟩,⟨⟨Z630,Z2883,Z630,Z630⟩,⟨Z1189,(R u63 Z3272 63),Z1189,Z1189⟩,⟨(R u127 (R u95 Z1597 95) 127),Z3873,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R (R Z2325 u111 111) u125 125),Z4075,(R (R Z2325 u111 111) u125 125),(R (R Z2325 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨Z172,Z2435,Z4140,Z172⟩,⟨(R (R Z772 u80 80) u111 111),(R u63 Z3031 63),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1350,Z3577,Z1350,Z1350⟩,⟨(R u34 Z1911 34),Z3925,(R u34 Z1911 34),(R u34 Z1911 34)⟩⟩,⟨⟨Z320,(R (R (R (R Z2641 u113 113) u116 116) u119 119) u123 123),Z320,Z320⟩,⟨(R u16 Z797 16),(R u63 Z3136 63),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R (R Z1442 u84 84) u90 90),Z3739,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2046,Z3975,Z2046,Z2046⟩⟩,⟨⟨(R u107 Z551 107),(R u63 Z2814 63),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1070 u81 81) u86 86),(R u63 Z3239 63),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1530,Z3826,Z1530,Z1530⟩,⟨(R (R (R u107 Z2221 107) u111 111) u123 123),Z4055,(R (R (R u107 Z2221 107) u111 111) u123 123),(R (R (R u107 Z2221 107) u111 111) u123 123)⟩⟩,⟨⟨Z638,(R (R (R Z2910 u116 116) u119 119) u128 128),Z638,Z638⟩,⟨Z1218,Z3325,Z1218,Z1218⟩,⟨(R u16 Z1623 16),Z3879,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2332,(R u114 Z4107 114),Z2332,Z2332⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z2483 u80 80) u111 111),(R u114 Z4148 114),(R u65 Z231 65)⟩,⟨(R u16 Z781 16),Z3092,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R Z1366 u31 31),Z3595,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z1983,Z3940,Z1983,Z1983⟩⟩,⟨⟨Z344,Z2664,Z344,Z344⟩,⟨Z924,(R u63 Z3140 63),Z924,Z924⟩,⟨(R Z1470 u31 31),Z3762,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2064,Z4024,Z2064,Z2064⟩⟩,⟨⟨(R Z612 u80 80),(R u63 Z2821 63),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1153 u31 31),(R u63 (R Z3247 u31 31) 63),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R (R Z1548 u86 86) u90 90),Z3833,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u107 Z2256 107),Z4063,(R u107 Z2256 107),(R u107 Z2256 107)⟩⟩,⟨⟨Z654,Z2934,Z654,Z654⟩,⟨Z1236,Z3339,Z1236,Z1236⟩,⟨Z1746,Z3883,Z1746,Z1746⟩,⟨Z2359,Z4112,Z2359,Z2359⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u86 86) u102 102),(R (R Z2487 u80 80) u128 128),Z4156,(R (R (R Z296 u66 66) u86 86) u102 102)⟩,⟨(R u16 Z786 16),(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u95 Z1378 95),Z3620,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R (R Z2005 u111 111) u119 119),Z3952,(R (R Z2005 u111 111) u119 119),(R (R Z2005 u111 111) u119 119)⟩⟩,⟨⟨(R u65 Z447 65),Z2726,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z961,(R (R (R (R Z3224 u118 118) u122 122) u125 125) u128 128),Z961,Z961⟩,⟨(R u95 Z1484 95),Z3784,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R (R Z2115 u97 97) u106 106),Z4040,(R (R Z2115 u97 97) u106 106),(R (R Z2115 u97 97) u106 106)⟩⟩,⟨⟨Z618,Z2870,Z618,Z618⟩,⟨Z1182,(R u63 Z3268 63),Z1182,Z1182⟩,⟨(R u127 (R u95 Z1589 95) 127),Z3860,(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨Z2299,Z4070,Z2299,Z2299⟩⟩,⟨⟨Z704,(R (R (R Z2961 u122 122) u123 123) u125 125),Z704,Z704⟩,⟨Z1274,Z3536,Z1274,Z1274⟩,⟨(R (R Z1795 u97 97) u100 100),Z3895,(R (R Z1795 u97 97) u100 100),(R (R Z1795 u97 97) u100 100)⟩,⟨(R (R Z2377 u102 102) u106 106),Z4127,(R (R Z2377 u102 102) u106 106),(R (R Z2377 u102 102) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1778656 ok1778656)
