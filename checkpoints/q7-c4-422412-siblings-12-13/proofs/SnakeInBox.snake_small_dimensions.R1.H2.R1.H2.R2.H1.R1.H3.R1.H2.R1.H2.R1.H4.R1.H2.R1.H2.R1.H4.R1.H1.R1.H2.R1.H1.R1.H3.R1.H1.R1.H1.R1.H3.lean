import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2559922 : Store4 := (node (node (node (node (node (lf 155655) (lf 11585104750433446281242) (lf 3326269) (lf 155655)) (node (lf 12013756563) (lf 15906611405) (lf 100065222246416) (lf 12013756563)) (node (lf 1482925) (lf 67626206978123) (lf 1482925) (lf 1482925)) (node (lf 401453) (lf 111830139851395168316571698) (lf 401453) (lf 401453))) (node (node (lf 11208417415) (lf 4094009373) (lf 3440975) (lf 11208417415)) (node (lf 118207768879251) (lf 133605092925651) (lf 1753174) (lf 118207768879251)) (node (lf 3825541159) (lf 6241869853) (lf 3825541159) (lf 3825541159)) (node (lf 133603213615283) (lf 1684411689229533238) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 13624270987) (lf 14430052551) (lf 3473761) (lf 13624270987)) (node (lf 3959660571) (lf 14832836821) (lf 3959660571) (lf 3959660571)) (node (lf 129205167038635) (lf 16242262243) (lf 129205167038635) (lf 129205167038635)) (node (lf 16443220149) (lf 3187075) (lf 16443220149) (lf 16443220149))) (node (node (lf 79174434898054) (lf 6107521035) (lf 3424627) (lf 79174434898054)) (node (lf 88521223397525) (lf 118211594469526) (lf 88521223397525) (lf 88521223397525)) (node (lf 15906250925) (lf 13355992207350703931434) (lf 15906250925) (lf 15906250925)) (node (lf 101167352135830) (lf 3195173) (lf 101167352135830) (lf 101167352135830)))) (node (node (node (lf 1204363) (lf 103916399648923) (lf 3506497) (lf 1204363)) (node (lf 954862087519248530) (lf 22414966798) (lf 117657945423896) (lf 954862087519248530)) (node (lf 1324087979945549830) (lf 12765696388745191309338) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 97318524493969) (lf 133605898215603) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 92919001391241) (lf 103915929829532) (lf 3277139) (lf 92919001391241)) (node (lf 118209782145171) (lf 120410953375891) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416524455) (lf 121510733455517) (lf 12416524455) (lf 12416524455)) (node (lf 133602945163411) (lf 1908953) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 7453250302387237781643) (lf 117661167575174) (lf 3162467) (lf 7453250302387237781643)) (node (lf 3959644171) (lf 65426915254343) (lf 3959644171) (lf 3959644171)) (node (lf 129205167022219) (lf 15235342503) (lf 129205167022219) (lf 129205167022219)) (node (lf 31339772698647) (lf 3482023) (lf 31339772698647) (lf 31339772698647))) (node (node (lf 7674566190327676371080) (lf 129206375243915) (lf 3342711) (lf 7674566190327676371080)) (node (lf 121508719730837) (lf 5973401625) (lf 121508719730837) (lf 121508719730837)) (node (lf 1360113478899417126) (lf 129758144315562) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 3825655861) (lf 3211559) (lf 3825655861) (lf 3825655861)))) (node (node (node (lf 2617368583) (lf 103366643826842) (lf 3195205) (lf 2617368583)) (node (lf 3691192343) (lf 14027423888) (lf 1425454) (lf 3691192343)) (node (lf 100616656707719) (lf 120960977617098) (lf 100616656707719) (lf 100616656707719)) (node (lf 32439284441139) (lf 133605831098546) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 1138699) (lf 696393) (lf 3539287) (lf 1138699)) (node (lf 963870385950048390) (lf 1089988771796639890) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8560118009301034123400) (lf 121510666272924) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1089973376486105234) (lf 8255332443) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 139279) (lf 14564270279) (lf 3391851) (lf 139279)) (node (lf 120407060603027) (lf 12618104419557713788950) (lf 120407060603027) (lf 120407060603027)) (node (lf 4094009387) (lf 15570878630) (lf 4094009387) (lf 4094009387)) (node (lf 11437512781245968695334) (lf 3424531) (lf 11437512781245968695334) (lf 11437512781245968695334))) (node (node (lf 1812127763) (lf 128656552321162) (lf 3416479) (lf 1812127763)) (node (lf 19193348110) (lf 119311441764505) (lf 19193348110) (lf 19193348110)) (node (lf 96218744414351) (lf 130307900154029) (lf 96218744414351) (lf 96218744414351)) (node (lf 12416639157) (lf 3506479) (lf 12416639157) (lf 12416639157)))) (node (node (node (lf 13355786375) (lf 4094124085) (lf 3211591) (lf 13355786375)) (node (lf 5838659603) (lf 63228026216531) (lf 1490998) (lf 5838659603)) (node (lf 11745419399) (lf 120410617757850) (lf 11745419399) (lf 11745419399)) (node (lf 102816619602099) (lf 134706416484532) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 5033517067) (lf 1745101) (lf 3539291) (lf 5033517067)) (node (lf 7969822190145161560200) (lf 14564368595) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 102816082665643) (lf 2883672) (lf 102816082665643) (lf 102816082665643)) (node (lf 12685058227) (lf 8255135803) (lf 12685058227) (lf 12685058227))) (node (node (lf 122887) (lf 1663051) (lf 3457393) (lf 122887)) (node (lf 120409073868947) (lf 118211661586583) (lf 120409073868947) (lf 120409073868947)) (node (lf 11879686315) (lf 1908937) (lf 11879686315) (lf 11879686315)) (node (lf 101717107957911) (lf 3473695) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 12013707411) (lf 7315628109) (lf 3441023) (lf 12013707411)) (node (lf 368681) (lf 14564368537) (lf 368681) (lf 368681)) (node (lf 96218677297294) (lf 24696946736) (lf 96218677297294) (lf 96218677297294)) (node (lf 12416524441) (lf 3506487) (lf 12416524441) (lf 12416524441))))) (node (node (node (node (lf 141838208024582) (lf 11585104750433446215706) (lf 3350935) (lf 141838208024582)) (node (lf 14161240211) (lf 14832738445) (lf 1179664) (lf 14161240211)) (node (lf 12081004712) (lf 51133398212635) (lf 12081004712) (lf 12081004712)) (node (lf 401449) (lf 134706483716307) (lf 401449) (lf 401449))) (node (node (lf 13355901063) (lf 11658617006051033448476) (lf 3457359) (lf 13355901063)) (node (lf 100615582834823) (lf 133605361361107) (lf 1785946) (lf 100615582834823)) (node (lf 3825606697) (lf 6241820701) (lf 3825606697) (lf 3825606697)) (node (lf 133602810945683) (lf 2007273) (lf 133602810945683) (lf 133602810945683))) (node (node (lf 11476885643) (lf 118210990497927) (lf 3490145) (lf 11476885643)) (node (lf 6107144219) (lf 16443449557) (lf 6107144219) (lf 6107144219)) (node (lf 102816082649227) (lf 15638225095) (lf 102816082649227) (lf 102816082649227)) (node (lf 9002857885867424759956) (lf 3326211) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 95667176464522) (lf 12175328519691929477130) (lf 3342709) (lf 95667176464522)) (node (lf 121506572230805) (lf 1777753) (lf 121506572230805) (lf 121506572230805)) (node (lf 12684992653) (lf 130307900334251) (lf 12684992653) (lf 12684992653)) (node (lf 101167352037526) (lf 3260709) (lf 101167352037526) (lf 101167352037526)))) (node (node (node (lf 9799024774) (lf 103916399583387) (lf 3522881) (lf 9799024774)) (node (lf 1237015) (lf 22414934030) (lf 128653061865496) (lf 1237015)) (node (lf 100617059377319) (lf 12765696388194831515674) (lf 100617059377319) (lf 100617059377319)) (node (lf 97318457409704) (lf 134156727894226) (lf 97318457409704) (lf 97318457409704))) (node (node (lf 110512261177481) (lf 21475328056) (lf 3359063) (lf 110512261177481)) (node (lf 118209782145159) (lf 133605092909203) (lf 118209782145159) (lf 118209782145159)) (node (lf 12416589993) (lf 121510733389981) (lf 12416589993) (lf 12416589993)) (node (lf 133603213598867) (lf 1908921) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 112710479126669) (lf 5973286983) (lf 3211625) (lf 112710479126669)) (node (lf 6107127819) (lf 65426915254295) (lf 6107127819) (lf 6107127819)) (node (lf 837765199746654346) (lf 15571108038) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 65424767508519) (lf 3514795) (lf 65424767508519) (lf 65424767508519))) (node (node (lf 7674638256168252850316) (lf 129207314768011) (lf 3449251) (lf 7674638256168252850316)) (node (lf 8117288054694580748428) (lf 5973385241) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1360113478899417102) (lf 129207784521898) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 3825655849) (lf 3162411) (lf 3825655849) (lf 3825655849)))) (node (node (node (lf 4764852231) (lf 103366643761306) (lf 3227973) (lf 4764852231)) (node (lf 5838675991) (lf 14027391120) (lf 117659958689846) (lf 5838675991)) (node (lf 12282306727) (lf 990912328639266970) (lf 12282306727) (lf 12282306727)) (node (lf 32439284424723) (lf 204517015191604) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 1812062219) (lf 178126521466952) (lf 3359067) (lf 1812062219)) (node (lf 48932092846103) (lf 1089990970819895442) (lf 48932092846103) (lf 48932092846103)) (node (lf 1400875) (lf 121510263619740) (lf 1400875) (lf 1400875)) (node (lf 4094074931) (lf 8255332411) (lf 4094074931) (lf 4094074931))) (node (node (lf 3154255887) (lf 15638012103) (lf 3244397) (lf 3154255887)) (node (lf 102814874558603) (lf 12618104419557713690646) (lf 102814874558603) (lf 102814874558603)) (node (lf 7315234859) (lf 15168225446) (lf 7315234859) (lf 7315234859)) (node (lf 11437512781245968695318) (lf 3359007) (lf 11437512781245968695318) (lf 11437512781245968695318))) (node (node (lf 5570224147) (lf 128657491845258) (lf 3359103) (lf 5570224147)) (node (lf 19193315342) (lf 14564384969) (lf 19193315342) (lf 19193315342)) (node (lf 96768768688294) (lf 15906717868) (lf 96768768688294) (lf 96768768688294)) (node (lf 12416639145) (lf 3522863) (lf 12416639145) (lf 12416639145)))) (node (node (node (lf 10134610055) (lf 4094124077) (lf 3162443) (lf 10134610055)) (node (lf 3691175943) (lf 63228026183699) (lf 119859250413626) (lf 3691175943)) (node (lf 12282290311) (lf 1810525) (lf 12282290311) (lf 12282290311)) (node (lf 100617462112403) (lf 7986896983) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 9597722763) (lf 14228750536) (lf 3244381) (lf 9597722763)) (node (lf 1269787) (lf 14832804051) (lf 1269787) (lf 1269787)) (node (lf 96218878664843) (lf 1859683) (lf 96218878664843) (lf 96218878664843)) (node (lf 12148170901) (lf 1007735) (lf 12148170901) (lf 12148170901))) (node (node (lf 385039) (lf 6107537483) (lf 3482023) (lf 385039)) (node (lf 120409073868939) (lf 118761685926086) (lf 120409073868939) (lf 120409073868939)) (node (lf 12684992683) (lf 1908905) (lf 12684992683) (lf 12684992683)) (node (lf 101717107859607) (lf 3490079) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 10403111059) (lf 14832738507) (lf 3506559) (lf 10403111059)) (node (lf 160532187676712) (lf 14564270233) (lf 160532187676712) (lf 160532187676712)) (node (lf 1450033) (lf 24696913968) (lf 1450033) (lf 1450033)) (node (lf 1531963) (lf 3522871) (lf 1531963) (lf 1531963))))) (node (node (node (node (lf 1138823) (lf 11585104749883086422042) (lf 3375425) (lf 1138823)) (node (lf 14161436819) (lf 8707854109071898132620) (lf 100065759117336) (lf 14161436819)) (node (lf 1368103) (lf 12765696388745191374922) (lf 1368103) (lf 1368103)) (node (lf 401425) (lf 134706483716275) (lf 401425) (lf 401425))) (node (node (lf 13356032135) (lf 103916399665309) (lf 3490127) (lf 13356032135)) (node (lf 118207768879239) (lf 120410819158163) (lf 1917034) (lf 118207768879239)) (node (lf 7046897705) (lf 6241755165) (lf 7046897705) (lf 7046897705)) (node (lf 102816619585683) (lf 2007257) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 13624369291) (lf 13490512007) (lf 3514795) (lf 13624369291)) (node (lf 3959644179) (lf 16443482325) (lf 3959644179) (lf 3959644179)) (node (lf 129205167055019) (lf 15638225063) (lf 129205167055019) (lf 129205167055019)) (node (lf 1499191) (lf 3350935) (lf 1499191) (lf 1499191))) (node (node (lf 95667176464518) (lf 129207314784459) (lf 3162487) (lf 95667176464518)) (node (lf 121508719730843) (lf 5973401685) (lf 121508719730843) (lf 121508719730843)) (node (lf 15906349229) (lf 129758144512202) (lf 15906349229) (lf 15906349229)) (node (lf 100617260679318) (lf 3326245) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 1105927) (lf 102816351084699) (lf 3547567) (lf 1105927)) (node (lf 1677910035) (lf 183623408467982) (lf 1245208) (lf 1677910035)) (node (lf 96218610196615) (lf 121510733439179) (lf 96218610196615) (lf 96218610196615)) (node (lf 97318323159184) (lf 134156727894194) (lf 97318323159184) (lf 97318323159184))) (node (node (lf 900812294115631238) (lf 21475328048) (lf 3424599) (lf 900812294115631238)) (node (lf 819738705199775878) (lf 133605361344659) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11879653513) (lf 121510666338508) (lf 11879653513) (lf 11879653513)) (node (lf 837769598330101906) (lf 134155989614776) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 1171471) (lf 7047028807) (lf 3342697) (lf 1171471)) (node (lf 6107389979) (lf 65426780905495) (lf 6107389979) (lf 6107389979)) (node (lf 1053937981860438154) (lf 15571108006) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 65424767508503) (lf 3547567) (lf 65424767508503) (lf 65424767508503))) (node (node (lf 7674638256168252833928) (lf 128657491853515) (lf 3187075) (lf 7674638256168252833928)) (node (lf 1812127759) (lf 5973286937) (lf 1812127759) (lf 1812127759)) (node (lf 1360113478899384334) (lf 1941613) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 3825655833) (lf 3359023) (lf 3825655833) (lf 3825655833)))) (node (node (node (lf 2617434119) (lf 102816283967642) (lf 3342661) (lf 2617434119)) (node (lf 47832447000599) (lf 1728595) (lf 119858981978166) (lf 47832447000599)) (node (lf 100617059360903) (lf 120960977617050) (lf 100617059360903) (lf 100617059360903)) (node (lf 63225878437907) (lf 16443662549) (lf 63225878437907) (lf 63225878437907))) (node (node (lf 5033287691) (lf 1679561) (lf 3391835) (lf 5033287691)) (node (lf 7969822186296669536392) (lf 7852433491) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 58827831894059) (lf 23623073880) (lf 58827831894059) (lf 58827831894059)) (node (lf 4094107701) (lf 8255266907) (lf 4094107701) (lf 4094107701))) (node (node (lf 122891) (lf 13490512009) (lf 3285391) (lf 122891)) (node (lf 120407060603019) (lf 12618104419007622332438) (lf 120407060603019) (lf 120407060603019)) (node (lf 4094042157) (lf 1908841) (lf 4094042157) (lf 4094042157)) (node (lf 11437512781245968597014) (lf 3408159) (lf 11437512781245968597014) (lf 11437512781245968597014))) (node (node (lf 82814444134824463330082835) (lf 1679437) (lf 3383707) (lf 82814444134824463330082835)) (node (lf 10805805208) (lf 119311441666201) (lf 10805805208) (lf 10805805208)) (node (lf 96768768688270) (lf 15906472108) (lf 96768768688270) (lf 96768768688270)) (node (lf 12416639129) (lf 3162419) (lf 12416639129) (lf 12416639129)))) (node (node (node (lf 11208351879) (lf 4094124061) (lf 3359055) (lf 11208351879)) (node (lf 5838659591) (lf 12470512453668838203410) (lf 1523770) (lf 5838659591)) (node (lf 1384489) (lf 6241869909) (lf 1384489) (lf 1384489)) (node (lf 133602945179827) (lf 7986896951) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 10403045515) (lf 1630279) (lf 3342685) (lf 10403045515)) (node (lf 1946378259) (lf 16443416787) (lf 1946378259) (lf 1946378259)) (node (lf 129204361732267) (lf 23757406307) (lf 129204361732267) (lf 129204361732267)) (node (lf 16443154611) (lf 25636585590) (lf 16443154611) (lf 16443154611))) (node (node (lf 96216999387275) (lf 7181279307) (lf 3506545) (lf 96216999387275)) (node (lf 837755303000948874) (lf 118761685926038) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 15906218155) (lf 1925227) (lf 15906218155) (lf 15906218155)) (node (lf 100617327796375) (lf 3522847) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 12013723795) (lf 15906480331) (lf 3539327) (lf 12013723795)) (node (lf 1417385) (lf 977398781112287384) (lf 1417385) (lf 1417385)) (node (lf 3288719377) (lf 1990771) (lf 3288719377) (lf 3288719377)) (node (lf 33539064487963) (lf 3391803) (lf 33539064487963) (lf 33539064487963))))) (node (node (node (node (lf 1204359) (lf 103916399648939) (lf 3473729) (lf 1204359)) (node (lf 29138736029715) (lf 22414966854) (lf 102264782405656) (lf 29138736029715)) (node (lf 30239724216359) (lf 12765696388745191374874) (lf 30239724216359) (lf 30239724216359)) (node (lf 97318524526737) (lf 134706483585203) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 110511187370119) (lf 103916399599773) (lf 3539279) (lf 110511187370119)) (node (lf 118209782161559) (lf 133605361377491) (lf 1982578) (lf 118209782161559)) (node (lf 11879653543) (lf 12839352759550854397980) (lf 11879653543) (lf 11879653543)) (node (lf 133603213631667) (lf 2007225) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 13624500363) (lf 14430036103) (lf 3539297) (lf 13624500363)) (node (lf 6107127827) (lf 1761367) (lf 6107127827) (lf 6107127827)) (node (lf 129204361715851) (lf 15637995687) (lf 129204361715851) (lf 129204361715851)) (node (lf 31339772796951) (lf 3449251) (lf 31339772796951) (lf 31339772796951))) (node (node (lf 88520417992841) (lf 120410282221707) (lf 3252619) (lf 88520417992841)) (node (lf 121508719763613) (lf 5973401673) (lf 121508719763613) (lf 121508719763613)) (node (lf 26941189316623) (lf 129758144512170) (lf 26941189316623) (lf 26941189316623)) (node (lf 1515577) (lf 3162407) (lf 1515577) (lf 1515577)))) (node (node (node (lf 1543626759) (lf 103366643826858) (lf 3178821) (lf 1543626759)) (node (lf 1677910023) (lf 14027423944) (lf 1277980) (lf 1677910023)) (node (lf 11745435815) (lf 120410684874907) (lf 11745435815) (lf 11745435815)) (node (lf 1466419) (lf 134156727763122) (lf 1466419) (lf 1466419))) (node (node (lf 900812294652502150) (lf 21475295280) (lf 3490135) (lf 900812294652502150)) (node (lf 963853893275631750) (lf 981902380739747986) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 15637815465) (lf 121510666338460) (lf 15637815465) (lf 15637815465)) (node (lf 1089971177462849682) (lf 8255332459) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 3154255887) (lf 7047159881) (lf 3359083) (lf 3154255887)) (node (lf 102814874558611) (lf 12618104419557713788998) (lf 102814874558611) (lf 102814874558611)) (node (lf 1053944578930204810) (lf 127558517047462) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 65424633159703) (lf 3383707) (lf 65424633159703) (lf 65424633159703))) (node (node (lf 1204243) (lf 119860459298954) (lf 3219847) (lf 1204243)) (node (lf 19193348118) (lf 14564384981) (lf 19193348118) (lf 19193348118)) (node (lf 1360112928808026126) (lf 1639370194860736556) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 3825639449) (lf 3457327) (lf 3825639449) (lf 3825639449)))) (node (node (node (lf 9597689991) (lf 1548349) (lf 3162439) (lf 9597689991)) (node (lf 3691175955) (lf 63228026200147) (lf 128655075131446) (lf 3691175955)) (node (lf 12282355879) (lf 120960977551514) (lf 12282355879) (lf 12282355879)) (node (lf 11289920813158069854226) (lf 16443662517) (lf 11289920813158069854226) (lf 11289920813158069854226))) (node (node (lf 2885902347) (lf 1745097) (lf 3490139) (lf 2885902347)) (node (lf 7969822190145161576584) (lf 6241853525) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 10994736881380184383498) (lf 2883676) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 12416622771) (lf 8255266875) (lf 12416622771) (lf 12416622771))) (node (node (lf 3154239495) (lf 15638143177) (lf 3375473) (lf 3154239495)) (node (lf 120409073885339) (lf 119311441649815) (lf 120409073885339) (lf 120409073885339)) (node (lf 7315365933) (lf 197919140020264) (lf 7315365933) (lf 7315365933)) (node (lf 11437512780695877238806) (lf 3440927) (lf 11437512780695877238806) (lf 11437512780695877238806))) (node (node (lf 10134659219) (lf 6241755211) (lf 3408255) (lf 10134659219)) (node (lf 10805805200) (lf 14564384921) (lf 10805805200) (lf 10805805200)) (node (lf 96768768655502) (lf 24696946792) (lf 96768768655502) (lf 96768768655502)) (node (lf 12416622745) (lf 3424567) (lf 12416622745) (lf 12416622745)))) (node (node (node (lf 13355835527) (lf 4094074909) (lf 3408207) (lf 13355835527)) (node (lf 5838921751) (lf 120410953392339) (lf 119861129461846) (lf 5838921751)) (node (lf 3288670247) (lf 6241869901) (lf 3288670247) (lf 3288670247)) (node (lf 102816485367955) (lf 7986667575) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 11476787339) (lf 1468220762355195910) (lf 3375457) (lf 11476787339)) (node (lf 1946378251) (lf 14295916693) (lf 1946378251) (lf 1946378251)) (node (lf 102815948431499) (lf 16309379299) (lf 102815948431499) (lf 102815948431499)) (node (lf 12685090997) (lf 3162371) (lf 12685090997) (lf 12685090997))) (node (node (lf 96216999387271) (lf 7181393995) (lf 3539313) (lf 96216999387271)) (node (lf 981870491076804746) (lf 118761685827734) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12685025453) (lf 13355992207901063725098) (lf 12685025453) (lf 12685025453)) (node (lf 101167352135846) (lf 3178789) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 14161207443) (lf 14832771277) (lf 83572547584016) (lf 14161207443)) (node (lf 1482921) (lf 1794139) (lf 1482921) (lf 1482921)) (node (lf 401455) (lf 111830139851395719213367346) (lf 401455) (lf 401455)) (node (lf 33539064422427) (lf 3522875) (lf 33539064422427) (lf 33539064422427))))))
set_option maxRecDepth 65536 in
private def p2559922 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1014254c47507a5 0x12b623a84048957 0x1022205c3cd0815 0x12be1ed822f0796) (w 0x8ea258c33f0695 0x11d41f642f585ea 0x12d6254843e8967 0x11cc1de44b781e6)) (q (w 0x11d423944b9879e 0xce425dc3bd087e 0x12fe25683ec897b 0xf72260c47508ad) (w 0x131607884c3879a 0xdbc209846708a5 0x5140bc436f8466 0x131e0d381e088a7))) (q (q (w 0x8ba264c4b308ad 0x11ec1de44cb82fe 0xef41e6847c88f7 0x116c1ec43dd87ba) (w 0x29416f44cd87de 0x134606680f0899f 0xd42269c13502d5 0x6ac00544d58232)) (q (w 0xf7c23683f489af 0x3c20cbc0fb032e 0x24407943f5899a 0x136e0db81ac89b3) (w 0x3ca26ec1170699 0x110a26fc22d0956 0x138e20484e1888a 0x1092211c45b0845)))) (q (q (q (w 0xf1c1fb4425888a 0xfde25a8336878f 0x34606880d50015 0x10fc219c4750865) (w 0xff623883fc88b7 0x2a068c0d10935 0x34424dc0cf01a6 0x11e623c83bc81a3)) (q (w 0xb6a178c2f105e9 0xf241f742f5854e 0x1396203816d07df 0xf3e1e783ed02d9) (w 0x10b21f6c3cb07f1 0x10b61eb83f988d6 0xf4a215c4750855 0xf1c1eb43d38982))) (q (q (w 0xdec1e6845e8983 0xf6c1f681d689cf 0xfb61e683f283af 0x792274c39f0931) (w 0x10ac21f44eb822e 0xf2e1e583da89db 0xf921edc40f0465 0x83a1e2c0fb078a)) (q (w 0xb721f2c2110086 0x5141b444ef8552 0x13ce19f836689e3 0x1072272c4e50459) (w 0x13d621f841d88ea 0x11c421a44f78516 0x13ee19f839089f3 0xd4227ec42307b1))))) (q (q (q (q (w 0x45c0bc44ff822e 0x140e10e848e8a03 0xef411684ad08e5 0x12b625780f288e7) (w 0x14160b684cd01e5 0x1162283c3dd01e5 0x5941b445098792 0x11d4227450b82b6)) (q (w 0x11862358460889f 0x11d60db81bf0421 0xf7c286c46d077d 0x8b2287c0fb0006) (w 0xa288c16b097e 0x53a1dfc3c1077e 0xaec199414f82b2 0xf361e683fe8783))) (q (q (w 0xffe021804506d5 0xf2622c83c9080d 0x101e06c82a90631 0x5d222cc0d90629) (w 0x1142289c15b02be 0x13240b5445188e2 0x106e236841a8993 0x145612a82530261)) (q (w 0xb8228bc2a70631 0x8ea28cc021004a 0x4040c6451b8582 0x132626483788a3b) (w 0x103a1f9c4e707e5 0x103e11980030a1a 0x6460c881930a1d 0x8520c9c1a703c9)))) (q (q (q (w 0xac11d44e7834e 0x143612882488057 0xcbe19782390661 0xb72198c44508b9) (w 0xbc4267445d854e 0x133e162838a85e3 0xc5228fc2e90669 0x3ba290c31904f6)) (q (w 0x11c41ea45238126 0x12ee25d833488e3 0x98612d8261081d 0xc54188804504e1) (w 0x74c26080f2881f 0xb4c27683388983 0x149e06680ee8a4b 0x40a21ac4710869))) (q (q (w 0x464087800b0276 0x11c625a83388277 0x5c01744b581e2 0xcd200bc06d00d6) (w 0x110a294c30708b6 0x69c1c643318662 0xce427a82868887 0x14b610b82128a57)) (q (w 0xef2297c47101dd 0xe541c5447788ee 0x105620a82328a63 0x10ba299c43f066d) (w 0xf3423e442f888a 0xfee20683fa8a6b 0x74e1de81d308fa 0x103616d802305b9)))))) (q (q (q (q (q (w 0x78229bc09f01dd 0x44c1a6453980fe 0x6741c6453b86b6 0x104c119453d872e) (w 0x14fe25c85328827 0x961a680250491 0x33410245418696 0x150e27b8338840b)) (q (w 0xc6221bc445086d 0x14d41de444581b6 0xd94023826e8a6b 0x14d4100454586ce) (w 0x151e03e800a8a6b 0x8ba2a4c05101e1 0xf0c001454b83da 0x1d61e880748007))) (q (q (w 0x3ea1e1c3df01f5 0xf8c07d43d187c2 0x8ce208823281f7 0xe821efc4690741) (w 0x11f41de43a188ca 0x1d62358074877b 0x105a1f0c46d0891 0x11b41f343e388da)) (q (w 0xfae23683ea87cf 0xf421d0c46d0741 0x11bc11943d188de 0x104623384128467) (w 0x100207dc45501f5 0x100c00144018806 0x100e0ec84da8007 0x532209c21d0455)))) (q (q (q (w 0x105e10a821102b6 0x3c2224c2bb099d 0x264001445589fa 0xb8204cc0f3013a) (w 0xf2c077409d848e 0xa6c130446588f6 0x119e0ae837484c3 0x22c16f446986d6)) (q (w 0x11b600e800a88d7 0xf2611783c906f5 0xb6a237c01f05c1 0xc1423ec23d052a) (w 0x9041a54305850e 0x136e19f8364899f 0xa722a6c0a705bd 0x1ce16782d300e6))) (q (q (w 0xa76208843b064d 0xa2c143803504c5 0xb3e055809c806b 0xc5a208c3c50899) (w 0xd4a21dc0db04d6 0xd32226c11b048a 0x15122a7c35304a6 0x154619f84db04f6)) (q (w 0x6ba2a9c24705bd 0x155610a82130372 0x8ba2abc3f701dd 0x34c1094559880a) (w 0xd2a2aec1490ab7 0x9c418b455f847a 0x158e0d381de8ac3 0xca619583290475))))) (q (q (q (q (w 0xd941b5828108cd 0x106e20d83da8657 0x6dc0d84035806a 0x8ea233c1e503c6) (w 0x52a177c2f305de 0xd941b583710086 0xdc61ac84ce85e7 0x1502267c0ab0aa5)) (q (w 0x8ea2b2c34b04a2 0xce217cc2fb05f2 0x2040d7456789c2 0x14922b4c20f0426) (w 0x7041cc45258126 0x98614b82608ad7 0x12c214bc2ad0721 0xc122b6c25104ae))) (q (q (w 0x842182c41d0866 0x6841c7456f834e 0x8f42584571872e 0x15d628582128ae7) (w 0x52a2bbc33f06e1 0x2fc04c414b82ba 0xca418b409981e2 0x6040c183c48af3)) (q (w 0x15f604f80f28af7 0x14c228dc27b0a35 0x6ac10a457f8542 0xace15c82b28b03) (w 0x8422c1c33106f5 0x244260458589ae 0x8403f800a8b0f 0x162608c817680ff)))) (q (q (q (w 0xb84171823d0a85 0x51410a458b85ba 0x163e19f836a8b1b 0xa25fc4bf02d5) (w 0x8522c8c0c50192 0xe2a2c9c2130372 0x5da15cc2c30572 0x51410942c380be)) (q (w 0xae619f82b88b2b 0x53e0bb814f02f1 0x165e18b80830621 0x9ba2ccc10f0699) (w 0xa22137c36704fa 0x6ac108459b89ea 0x136c19f84688b3b 0x159412b823a88d3))) (q (q (w 0xe322cfc33f0572 0x5ca2d0c1a1072e 0x20410745a3821e 0x30c07845a58426) (w 0xb6c03f82de8187 0xfce1f9816c8b4f 0x16a611d82c10629 0x57c0dcc1b90451)) (q (w 0xe2c0de81ac8b57 0xa9c1c845ad8722 0xe2c0de83908b5f 0x54428745b1854e) (w 0x16c40d683908a1f 0x50c2aa41ad854e 0x16a629085a88b63 0xdd22d9c11703c5))))))) (q (q (q (q (q (q (w 0x52c1b245b58502 0x90411d414b86d6 0xfae1f583c28b6f 0xdd22a5c17f0a95) (w 0x7c1a945b982ca 0x9042d445bb803a 0xb7a2d4c2e105ba 0xaec18b45bd8482)) (q (w 0xdaa2dfc4450562 0x141a13ec36704fa 0x166c19c45c180b6 0x27c1cf82d08b37) (w 0x171604f84c08b87 0x9f41b385b90425 0x5cc01e846c8b73 0x84c2d2846d82ea))) (q (q (w 0x153e2a782488b8f 0xd322e4c33f06a5 0x6fc10745cb867e 0x4ac09481728b9b) (w 0x5e409e814e8b9f 0x4e428982128ba3 0x17360db85cc8a27 0xa1a2e9c321091d)) (q (w 0x97c14445d584be 0xc6429082708baf 0x176608a81e484e3 0xe3a2e9c5d30945) (w 0x2b22edc59d0106 0x16222eec2dd081a 0x43416145df8b76 0x17861a0834c821b)))) (q (q (q (w 0x178e00d802102ed 0xa4614882350525 0xc2206ec04501b9 0xd6c1a6429384be) (w 0x179e1d581e28bcb 0x5ca2f4c25f0949 0x1f40d845eb807e 0x5da0d8c1e303be)) (q (w 0x43c08145eb8bd6 0x84c0a185468bdb 0x9441a845ef8422 0x8e417e45f184ae) (w 0xb142b542fd846a 0x176605585d88ad7 0x192292c2e90a49 0x176a031c063000a))) (q (q (w 0x242d840658356 0x11be00d846e8b63 0x922edc11508cd 0xd5a012c4b1067e) (w 0x45c0ef44118822 0xd9c13e83748be7 0x153e2a783528beb 0x17de1a083890631)) (q (w 0x8421b0c25f06c1 0x29c0f045f980f6 0x17f60cc81028bf7 0x70a2ffc2bd0731) (w 0x103215ec2bf057a 0x2f400142bf854e 0x23c00140bd817e 0x18061358444817f))))) (q (q (q (q (w 0x85410982270bf9 0x181602f81788c07 0x83a303c25906d1 0x840f04609834e) (w 0x782305c1a70ac6 0x44601081110bfa 0x17f60c78217041d 0x78a306c24706a1)) (q (w 0xe62307c01d0036 0xd9a1ccc1a70332 0x7820b0c5f502c2 0x36423646118152) (w 0x18560f981028c27 0x11c28b461783e2 0x4e42d246198086 0x66e0cd81de8b4b))) (q (q (w 0x1222101c3b70405 0x124a244c09f0122 0x121624484850126 0x16a2244c5d7092d) (w 0x95c17a4493854e 0xd0c17a425384a6 0x94c11d851b0892 0xa9c18a85210a2e)) (q (w 0x95e02d84b684a7 0x27c0ea44b7866e 0x110e1d3844283ab 0x8aa28dc17f0459) (w 0x16c282461b83da 0x187e02d80f28c3b 0x1ac034812d0315 0x1ae0d3838e80d3)))) (q (q (q (w 0x214096c07d05b9 0x5840b285c68317 0x5860a283670bea 0x171e08d80a303c5) (w 0x4220d8c37d0361 0x460b4816b0022 0x1886067819f0421 0x42311c0cf0421)) (q (w 0x2a008c3c307ce 0xf9e2f5817700be 0x2a1b7c27906dd 0xf9e1f386258232) (w 0x1792064c0c9077d 0x26c1df45e5821e 0xad615a83928c4f 0xf0c062c0c50191))) (q (q (w 0x25e04b86268193 0xcf41bf82b50701 0xf0c1e283e108c6 0xcf6266816a856b) (w 0x77c2f585e30a8d 0x13421bfc1170b66 0x89c081438180b6 0x50c2ad4393844a)) (q (w 0x8540ad8228878b 0x13340b743e18422 0x44c0ef446381e6 0x156e0bb8490899b) (w 0x5ec026810502ce 0x189e0f483c282cf 0x40a302c1450c09 0xec4253462986b6)))))) (q (q (q (q (q (w 0xd6c1a8462b8946 0x18be0b281b88c5b 0x187a318c2c50731 0x14c28846338126) (w 0x5fc1bc405382fa 0x5f4198833682fb 0xcc62c1833682fb 0x160e19b84e30995)) (q (w 0xc8e19283230829 0xc9606683b908c9 0x8bc08281e703c5 0x27c24a463582da) (w 0xee42514495893e 0x72c0e6861c893f 0x10140e783ce839b 0x18de094834c879f))) (q (q (w 0x9861848261060d 0xc2625183b50949 0x81231cc4e90941 0x5640814205826a) (w 0x18f61d784a48c77 0x12721dbc3b70939 0xecc253449f893e 0xdb426443b3893a)) (q (w 0xed414944c98266 0x163c0ae84da8527 0x190600d81928c7f 0x1292321c63d094d) (w 0x33425143b7876e 0x2ac0054645893a 0xb5c28646478152 0xfd40b542d78046)))) (q (q (q (w 0x1886112862087eb 0x7522fcc07d0bf1 0xed410241d5873e 0x9861d88260840b) (w 0x17121dac33f0715 0x8e42b04649873e 0xac613882b10576 0x30a0aec15d0205)) (q (w 0x120c251848f009e 0x30e0b285f4809f 0x11aa15dc1a50015 0xa9c188446b847a) (w 0xfa400081088ac3 0x6cc08f83d1032e 0x814101816f02aa 0xff41f7813509a6))) (q (q (w 0xe0406683d507b2 0x694308400180b6 0x47e09c81028213 0x5a209ac0a909dd) (w 0x214233415582fe 0x85c288416983ca 0x5be10a82110266 0x65e0a281a50429)) (q (w 0x14e20d4c1a9052d 0x95405a41b3810a 0x20c1c8420384a2 0x112419642058102) (w 0x5e4095811e84a3 0x36c2df429782ee 0x99c18843d58012 0xfa6154845884cf))))) (q (q (q (q (w 0xc42133c267081d 0xc4a1fec40f04d6 0xbd2189c14f0086 0xa4c25144598b6e) (w 0x9ec13644d3894a 0x7c00d82de84db 0xcfc140825084f7 0x1f420142518aa2)) (q (w 0x13be0fa85fa8807 0xcda29cc091096d 0xc14299455189c2 0x134c2198532860b) (w 0xc6c25180cd04a2 0xbc612182f08867 0xb742d6807d0721 0x47e0d0811e8a67))) (q (q (w 0x154a096c12d0bb9 0xf142c245b78bc6 0x84c08f82108b0b 0xb0e08c82c2823f) (w 0x64a2dfc4d7082d 0x2a2f1c11b0156 0x15bc02185f5819e 0x17d42c245fb8c12)) (q (w 0x17a418243c5878a 0x7e401480b8860b 0x2e618d83048053 0xeac1ad81c30205) (w 0x91c26a80e30272 0xe241e28211041e 0x183400540e38706 0x40c0a1813b06b6)))) (q (q (q (w 0x3941128227042a 0x38e155838901c6 0x162a09dc24709a9 0x3940568049009a) (w 0x4ec1e2800b040e 0xea4141838f0356 0x2e417b82ef074a 0x158a05cc49d01c6)) (q (w 0x2e40358117074e 0x18b2035c49d01c6 0x4641a940b9821e 0x179408140e3848e) (w 0x168407183c5044e 0xc24219849d00d6 0x135a035c32f04da 0x70e107821301a6))) (q (q (w 0xe141d681f90bb9 0x40c2fc814d07ca 0x2a103c2dd0ae2 0x81c09f84d70c46) (w 0xd0c20685fb0386 0xcbc035849d05b6 0x152c24541c38866 0x102c2278361092e)) (q (w 0x4cc19a8447087e 0xcec00580d30426 0x33c2ce420785c6 0xc6c2fd8491040e) (w 0x95c19a40cf85ee 0x91c170808b0922 0xc240e182e3019e 0x10cc197806b093a)))))))) (q (q (q (q (q (q (q (w 0x14e424540cf8636 0x16c26241c3892e 0xc6c05d83070872 0xa541c484910422) (w 0x1ac24e8309019e 0xa4c0e140cf8866 0x4b400484168387 0x16c288412d8bba)) (q (w 0xe2410a813302fe 0x1244219849d025a 0x5fc02d816e825b 0x4b40fc83ad070a) (w 0x10cc24e835b0922 0x69c30b84cc825b 0x4b6219849d025a 0xcd4223840b0a35))) (q (q (w 0x4b41718217040f 0x40c24880e5042e 0x12740678227044a 0x1ac18d8433065e) (w 0x4b62f185fa819f 0x17741c386370759 0x5fc30e425786b6 0xe1c08282dd0116)) (q (w 0x95c0fc83ad069a 0x135c09f810306b6 0x126c2ce82110426 0xa4e248849d0b42) (w 0x1412385a706a5 0x4b624e812d0526 0xfc02980690905 0xa4031403f8266)))) (q (q (q (w 0x2410a804904ae 0x16842df8103007e 0xa611382170922 0xa401fc53b0205) (w 0xd3a014c2270b42 0x91c08185a706b6 0x89c0738029000a 0x9fc09680e501d2)) (q (w 0xa624e85a10506 0x42029c49b0b7d 0x146c0da81570396 0x5540bf858302fa) (w 0xcd4223840b07da 0x4fc081811d0976 0x14c24d82130266 0x4617184910b42))) (q (q (w 0x2ec19a845b0385 0x73c244405385c6 0x84a034c05b096e 0x107403481550266) (w 0xcd4223843f07da 0x178c24880530976 0xbdc171831b0022 0xb8c10384908023)) (q (w 0x12740148011042e 0x1ac0678449065a 0xc2419784330636 0x2a008c4a304da) (w 0x51c32340298286 0x46128801080a7 0x10e2b780430c11 0x5e2034c4ab0a35))))) (q (q (q (q (w 0x6940ee800b0036 0x33e0ba849080d7 0x3ca072c42d05a9 0xf3c25640e780a2) (w 0x3a60e6817f0996 0x187a08ec05b02fe 0x11ac145412d8986 0x1440c284de82ab)) (q (w 0xbac176841482fb 0x5ec1bf84908387 0x8b428d822b03ce 0x153c09e83408397) (w 0x4f60c382c302e6 0x3ca0e6c34106a5 0x16c145415582aa 0x94618f8336840f))) (q (q (w 0x78416e81bd0bfd 0x95e0468002837b 0x3ca136c0d70c05 0x240574283867a) (w 0x11c430f40af800a 0x54090850e8527 0x5b40b58071006e 0x130c1f680f301e2)) (q (w 0x13d419b4015836a 0x486092841080e3 0x102c11780150459 0x102c1f68634802b) (w 0x6f60de83ac824b 0x852182c26505dd 0x158a0d2c1a500f6 0x45415d432d822e)))) (q (q (q (w 0xe3a19dc1e303c2 0x45c1a9433d874e 0x57c0b1806c869f 0xd8621a830a80db) (w 0x7de0fc81f70205 0x12420fcc4dd0921 0x13f42a4438388a6 0x115414443878512)) (q (w 0xf1625c8558874f 0xcda183c299060d 0x5fc1e443cf8636 0x104621782d487cb) (w 0x3ba216c23d06a1 0x20c00544338956 0x179424844358ae2 0x132c02d84be8873))) (q (q (w 0x2140d7444982fe 0x6be1128102810b 0x1052185c25f0615 0xe1a227c2e505ce) (w 0x37418a438780a2 0x1740c640dd8622 0x50c22ac5eb02f2 0x10ce219822a88d7)) (q (w 0x7740bc803d00d5 0x86c06480f080d7 0x130c04d81e903d6 0xef428383c508e6) (w 0x80410c83c28193 0x189a04bc0ed012e 0x25c23281d3018a 0x25e1de83cd0322)))))) (q (q (q (q (q (w 0x7ac062c05500b2 0x8b411780c90436 0x2d2064c4b9080a 0x2e424840ed804e) (w 0x74e11a82f08323 0x80619b83010511 0x5140ba812708a5 0x5140c485a282eb)) (q (w 0xc060f6858685e3 0x83c05d813307e9 0x1a407843c382de 0x5bc1e180bb042e) (w 0x16c146406982fe 0x27c072857c8787 0xc5c1e0831881cb 0xe6411c83748783))) (q (q (w 0xd0416b83ad06d2 0x3f42f280b906b6 0x1040a181d9034e 0x11ac0af85ee8173) (w 0x2e401e801b06fe 0x11fa05cc1dd03b2 0xba414943cd85d2 0xe6c25343f5891a)) (q (w 0x22c1fa84a088d7 0xfd615d80ab0146 0xfd424884530399 0x76430781dd034e) (w 0x180a0e6c2bb0046 0x130c02743f581a6 0x1b402d828d084e 0x142c01780f504b2)))) (q (q (q (w 0x8f41248341014e 0x6e407e8351069a 0xf0a017c1dd034e 0xd04303861f09fa) (w 0x128416d853b047a 0x180c1ba85c108d6 0x22c104802f044e 0xa3c1d183a5000a)) (q (w 0x8e41fe862b046e 0x7340cc85ff0732 0x81a017c1a70c62 0x108c25082db047a) (w 0x3bc23283d908d6 0x13e31580bb0116 0xff4027802f0425 0x17fc1cc82390c62))) (q (q (w 0x69c0e683a50332 0x4fc1a0803e805f 0x7340cc802f0292 0x2e40bc402f834e) (w 0xfe0e681dd0286 0xd42027c35b0c05 0x13c036c3ad05ae 0x3d400b40b9807a)) (q (w 0xf5411a827f014e 0x3ca00bc32f0782 0x5c18b85d307ee 0x2e42d581b901fa) (w 0x76404581a7005e 0x104026849103ba 0x84c01f80630076 0x124200bc1cd007a))))) (q (q (q (q (w 0xa22017c03f005e 0x96402d812d084e 0x13c0dc81630092 0xfc248808b0426) (w 0x155a00bc1cd002e 0x2ec06d80d30ba6 0x1b40e6808b002e 0x5e01781dd03b2)) (q (w 0x4fc0a486290bc1 0x7740cc81a7002e 0x34c2e94017839a 0xb24145402f81b6) (w 0x1261ee84d0807f 0x40a027c0510901 0x1742031c12908ea 0x45c2a780050b76))) (q (q (w 0xba404a82d280db 0x2e600b81e2812b 0x17e200ec01d0c81 0x18a069c1a502b6) (w 0x2a031c4e702b6 0x18c2b740f58bf2 0x18e0d381e103ca 0x3b60fa82f901d9)) (q (w 0x52034c05b00d1 0x2e40ef412980b6 0x4b606d83088173 0x57c081413f8016) (w 0x10e02180f482c7 0x45c0d280d30299 0x16c23140d38016 0x1244099808b020a)))) (q (q (q (w 0x7842b180d30286 0x139a07ac6430c16 0x78406980f5025a 0x34e321860b0ac6) (w 0x148c25484050455 0x34c0f384a1091a 0x4fc05580a3042e 0x182427381a50176)) (q (w 0x132c24840f58c86 0x7c40f386150272 0x123429184a9080a 0x2ac07a80d30942) (w 0x105a096c0bb0146 0x740968475052e 0x34c0ed8643000a 0x6fc0ad8614803b))) (q (q (w 0x190c07a801d0086 0x46c005401d81a6 0x64c18480db01b2 0xedc321801d00c6) (w 0x2561cf8094803b 0x1aa069c39f01c9 0x28c076406b841a 0x22c153809c81cb)) (q (w 0x190c29b80ef0942 0x3b617b82be813b 0x5ec16181850905 0x3d40bf849081eb) (w 0xedc06d80d90016 0x93c03940f58612 0xdec1ab8231049a 0xbfc321837d0776))))))) (q (q (q (q (q (q (w 0xf6428483d707f2 0xf4422580fb0852 0x123c1168221043e 0x7ac18483b701ae) (w 0x3d42548405045e 0x126404e80ed0942 0x36c06c800b003a 0x190c18480bb076e)) (q (w 0x7b407a822e80e7 0x12a42028073091a 0x2c00e8499013a 0x2ec1db80db01b2) (w 0xb8c19c40738612 0x3b60a18490813b 0x3402b80f58016 0xf9c20b4057876e))) (q (q (w 0x16c24840fb876e 0x50c0348490825b 0xedc039821501f6 0xe8c015813081f7) (w 0xcf42f68103072a 0x16fc2b8838f0a42 0x3ec0038009055a 0x8440ad86430612)) (q (w 0xae1db8073042a 0xac07dc17d0905 0x1cc1088217013e 0xae1db801d0932) (w 0x2f41738323066d 0x10ac27085370b86 0x101420480570952 0xa54247822d09be)))) (q (q (q (w 0xedc3218571044a 0x15e0bd8217013e 0xa0a05ec18901f5 0x4cc04f849100b6) (w 0x7424c8073042a 0x4fe015817b076e 0x27c02b80bd0205 0x9c202bc15b042e)) (q (w 0x4fc0a18057055a 0x84418486430056 0x7424c8073042a 0xbbc22c401d876e) (w 0x1cc2908315058a 0x128418482a7071e 0x22200ec643003a 0x59c0ea402b81c2))) (q (q (w 0x1ce1e580f080af 0x14aa044c403071d 0xdd42a240bd85d2 0x166409785a281c3) (w 0x4fe048861e825f 0xe420a1c0cd0615 0x1820a6c2ab0356 0x128a0adc0070012)) (q (w 0xee402441678bd2 0x5f6281849c8093 0x5761b2815d06d5 0x64e1db85730765) (w 0x123404a84ed0a3d 0xe442a380790406 0x1284135830d0016 0x116419f8469048a))))) (q (q (q (q (w 0x127c18d83b30962 0x64c11b8235076e 0xedc1d9856d06b2 0x6a4135800a80f3) (w 0xecc19f8469089a 0x126411a83b7093e 0xb141da407980f2 0xedc1d983330546)) (q (w 0x136a04ac49f0652 0xecc04a82650502 0x126204ac3b7093e 0x6a40c783fb03a2) (w 0xa1c0058391084e 0x9ac1868245020a 0x64c25885cb04b2 0xeec1ac833f08d2))) (q (q (w 0x8d41db849f0766 0x1e604a807903ce 0xecc17d83a90049 0xbf204ac3b705ee) (w 0xecc2cf8095058e 0x158204ac2c7076e 0xecc04a84a1060a 0x2561db849f00f2)) (q (w 0xb7418a807b0015 0x1584153840d04d6 0x9c01580b68333 0xae05e848c804f) (w 0xeca05ec259050d 0xaa0d2c3b7067e 0x7d4013402b84b2 0x1282013c0e50146)))) (q (q (q (w 0x1e404a81990056 0xae24f83b70766 0xac051c3590325 0x8ec1cb800b004e) (w 0x694298838b0b5a 0x9ac13283b3012a 0x127c03c8315076e 0x9c19f8204804f)) (q (w 0xedc1d98079062a 0x24c16a4027893e 0xeec05e842107f2 0x1e404a81990942) (w 0xa8c11d80a3052a 0xedc13283b3004e 0x171a015c48d093e 0x27c24c809383ea))) (q (q (w 0x2c21083f905aa 0x66425083bb017a 0xa541358079012a 0xa8c11d80a3055a) (w 0xedc13283b3004e 0x1492013c02b093e 0x2540cc84a10776 0xecc03c849f076e)) (q (w 0x18941a9402b891a 0xcfc23483ff05e6 0x9c18b85970147 0x127c1db802b047a) (w 0xe32015c3b300f2 0x2d408183970376 0x7dc2f280190046 0x28c1ff814b0016)))))) (q (q (q (q (q (w 0xedc1d9833f0c7e 0x165c18b802b012a 0x6603c8027093e 0x42013c14708a9) (w 0x68400e40118a2e 0x138c0e5402b8c86 0xdd41b1857480f3 0xdaa04ac32b0502)) (q (w 0xd2a051c3650992 0x15b411d40b58752 0xeac05c40bd8572 0x52e00385da81cb) (w 0x14720c9c1170921 0x84c0be419981fe 0x15c2be41a5842e 0x102c26183fb045e))) (q (q (w 0x30e061836680af 0xeb20d5c3a50769 0xa9c06e40898112 0x6e609483bc81bb) (w 0x96418d80710511 0xc42038c319062a 0x12a412c843f079e 0x1c405d80f1074e)) (q (w 0x8400d845280e3 0x6de0db84ea8037 0x129a0ddc2570385 0xc7c1ed41bf8b92) (w 0x16bc25341cd863a 0x754091816c83a3 0xfbc1eb83c7020e 0x75c073410787b2)))) (q (q (q (w 0x1ce039847a8247 0x1c00e84d70c85 0x160425341d58012 0x7662c6849083af) (w 0x129a039c05b00e5 0xa9c25341db89e6 0x6760ce84a683cb 0x129a0d0c1a1094d)) (q (w 0xe5c25341a38346 0x7de1c784a683d7 0x129a101c33f094d 0xdf41a0420989ae) (w 0x8861c284a6843f 0x129a118c389094d 0xab425342398542 0x95e15584a6849b))) (q (q (w 0x129a0d3c1a7094d 0x12c4253427f872a 0xa3e2bf84a6851b 0x129a14bc577094d) (w 0x6b425342a185ea 0xa8e1be8466835b 0x16c2153c5a1094d 0xdf42b542ab86fa)) (q (w 0xae62ce84a6855b 0x129a032c065094d 0xafc2534025804a 0xb1630584a6857f) (w 0x129a164c563094d 0x186425342d38ae2 0xb5e26384a685ab 0x129a129c253094d))))) (q (q (q (q (w 0x110c25342f38926 0xbe629e84a685eb 0xeca17dc58f094d 0x6a425342fd86fa) (w 0x5a61be81688353 0x129a102c205094d 0x47c25343058a66 0xc2e22c84a6823f)) (q (w 0xac2186c4e7094d 0xdf40de42b186fa 0xc461be8568837b 0x4f218cc33d094d) (w 0x10d4253413d86fa 0xc8e19684a6863b 0x129a195c5cb094d 0x10c253406380c6))) (q (q (w 0xcb61be85548087 0x18aa159c37d0565 0x44253432f86fa 0x5360a684a68023) (w 0x129a06ec0dd094d 0xdf40a540bd817a 0x22604484a68297 0x21219ec45d094d)) (q (w 0x6ac253408586fa 0xcfe27d84a68357 0xa615c80290425 0x11c215cc1e504e1) (w 0x582174c63305d2 0x1f417943418406 0x6b60d681d1040a 0x4da092c08b0249)))) (q (q (q (w 0x2ac0a5413782a6 0x149c06683608297 0xd86208847a8697 0xd2e251834b0939) (w 0x7260e781c90789 0x32e02a80cb01e1 0x47a046c08d017d 0x12bc07840bf835e)) (q (w 0x8b4035852c835f 0x79c20281df03c6 0x5ec07881af0952 0x5142298173009a) (w 0x1ae31e8019022e 0x1064211823f0069 0xbac26c823307b2 0xebc1d8827505da))) (q (q (w 0x8ea01ac48d058e 0x124402d803506b2 0x126400d80a506a2 0x133c2a9829f00fe) (w 0x2c006840d048e 0xb8c31e82fd065e 0xda404a82fc801b 0x36c135843b0c7a)) (q (w 0xbf4197800d0292 0x14e4248400d8c7a 0x2842a3848d0b1a 0x4d42d4831b0932) (w 0x2406c83e90552 0x18f4197800d000e 0xcb2004c2e305fa 0x18d2006c63d028a))))))))) (q (q (q (q (q (q (q (q (w 0x12a41f7840502fe 0x124402d80f107b2 0x36c00580ab00d6 0xbf419780bb01b2) (w 0x52400b8214806b 0xd431e80ab0016 0x5e17e81e70212 0x5240a081110015)) (q (w 0x6940bf84e480d7 0x5c0f1806b020a 0xd431e81e70212 0x44c136407f85fa) (w 0x5c0f1806b00fe 0x18f419781e70212 0x138c19a401785fa 0x157418d82170456))) (q (q (w 0x2a42d4407f8876 0x99411d40958552 0x46c2f8829f0af2 0x25400584cf059e) (w 0x2431e832f00fe 0x1fe00b803505fa 0x18f4109862f06d1 0x4cc22440a185fa)) (q (w 0x11d41f080a1014b 0x1ac05040a985fa 0x18f405481e103c6 0x5c05240a985fa) (w 0x107414440a580b6 0x2940d2822b080a 0x1c05580a904b2 0x16c03f8017006a)))) (q (q (q (w 0x29604a800a802f 0x52413580a10429 0xcbc03f8017014a 0x16c01a82fd0c7a) (w 0xc5c28585b4802f 0x63203fc59509e2 0xcec0b985cf02be 0x2c05581150c0a)) (q (w 0x65c2ca807f04d6 0xd400b8491028a 0x5e17e863d065e 0x3403e82a90b51) (w 0xcbc00b82fd0b1a 0x12ac30d400d8c7a 0x16c2cd4035827e 0x124412c800900ff))) (q (q (w 0x1fc248400d801a 0xbf428c846f08a6 0x2c31e82590012 0xbf400680d9061e) (w 0x18f4006c32f04d6 0x5c06d832c80ff 0xcbc17e807f080e 0xd42fe83008143)) (q (w 0x6c248805b0776 0x90c0e982df091a 0x2c206829f0476 0x18f400b84990142) (w 0xcbc17e807f080e 0x5ec309401b85de 0x142402d83790922 0x2ec19c8441096a))))) (q (q (q (q (w 0xdb40048281062e 0xbf403f863d06d2 0xa4a00dc01b065e 0x51424880090116) (w 0x154c00d863d05fa 0x52419784070016 0xd600d863d05fa 0x242a585670811)) (q (w 0x51424880170932 0xbdc246863d05fa 0x18f4006801b006a 0x3612b800a8013) (w 0x91c00580db076d 0x79417982e10102 0x16f200bc309003a 0x3200dc23b017a))) (q (q (w 0xa32006c2dd0aa6 0xd62a982470752 0x2f400d823905b9 0x5fc02d80a28037) (w 0x9a40a384910406 0x6e101801b04fa 0x2c00682570355 0xce2006c0350036)) (q (w 0x6e21383bd007e 0x6fa01fc19b0361 0x8601a8021048e 0xd611381410621) (w 0x1fe0ba82f102b5 0xbec10180450b71 0x40401a40458292 0x20604580f2806b)))) (q (q (q (w 0x123414a80910695 0x154c12382f705c2 0x8c416740a18932 0x282051c5d901c6) (w 0x91c17081e502ce 0xd2a050c3b70146 0x28e14a81e502ce 0x14bc05d82710c89)) (q (w 0x8c05182db05c6 0xeec00280a10116 0x2ec0d740a18042 0x69c0f3817f02de) (w 0x1412051c49d00b6 0xb24045810502fe 0x127402d80a305ae 0x782051c1fb0922))) (q (q (w 0x10e0d382c50086 0x13aa052c3230145 0x85c05d84330116 0x40c09c820f061a) (w 0x2940f381f103e6 0x1192051c0a3034e 0x482052c535038e 0x8bc19c81b5049e)) (q (w 0x2a6202843f045a 0x6ba055c1b70b65 0x9dc29f40bd809a 0x44623d84250512) (w 0x456047831f0375 0x8fc12d83e307b5 0x10fc20e828b0512 0x3cc0478115066e)))))) (q (q (q (q (q (w 0xbb417584c30196 0xd5c1b78376811f 0x2a208ac1830302 0x8b41bd837902ae) (w 0x3c42548405022a 0xcdc11983030896 0x117c14485d704a2 0xbac0478427088e)) (q (w 0xdbc1bc408f85da 0x456213845f0baa 0x7bc05985270445 0x102c261822d045e) (w 0xf4c07740b3822a 0xd5c063811586f6 0x2cc07c808d0006 0xf8c200844b047e))) (q (q (w 0xc7c0e681c30466 0x15417682eb0642 0x982059c08f00b2 0xf5a063c33708b6) (w 0x3ba03ac08700ea 0x7da043c0cb011a 0x5a046c1a303d6 0x4ac31d4017801a)) (q (w 0x50a065c17702f2 0x3be2ea841f09f2 0xa8a07cc23905b5 0x15340fa81bd068e) (w 0x541de412b814e 0xc6c133413582fe 0x4e609c8490827f 0x8b20a1c5130921)))) (q (q (q (w 0x89c08f41578436 0xd0424840bf817e 0x9e080802682b7 0x6a080c0cb0b65) (w 0x14425484c3087e 0x1461cf848101ce 0x5be16582cd0a85 0x1461cf804f00a2)) (q (w 0x2ae08b80ab0201 0x5d60458101809a 0x11ec1e5846501e2 0x27c00684a0832f) (w 0x14c280419b8116 0x65c24840538156 0x2a41bd407380e6 0x15ec22783de8153))) (q (q (w 0x72c10d82190152 0x12a418f8509080a 0x149c2ab852f07b2 0x1242055c0cd038a) (w 0x97c00083a70202 0x2a2000c0cd038a 0x60c06240a988ae 0x31606485070302)) (q (w 0x40620281570151 0x151c19583ff04a5 0x3401081d103ba 0xb640b441578406) (w 0x1404023814e82d3 0x45c01f800a808f 0x8740528412807f 0x29625c84050182))))) (q (q (q (q (w 0x45c28082d5029d 0x1c4026805b0922 0x26c079419783ca 0x3ce02d81348137) (w 0x25a0d1c17b08e5 0x32402a81830302 0x17e02f8490812f 0x3e024800f012d)) (q (w 0x12621e8111064d 0x15ec14d819500e9 0x10540dd83bf010e 0x31c059831f039a) (w 0x23c175805500b2 0x62c095405585da 0x5d425a407589de 0x1d424640878a5e))) (q (q (w 0xb1c04382e300aa 0x12a40804055819a 0x154248817f0702 0x1ca02ac49d0946) (w 0x154250839b0c8a 0x3c23240558032 0x128c24c8645073a 0x3e00c8055093a)) (q (w 0x155c24682ed0399 0x33404580a70a5e 0x3400084a480ab 0x71403983a100aa) (w 0x4b2000c2c7019a 0x1284165816f010e 0x33403980010156 0x3c2518019093a)))) (q (q (q (w 0x15602c809a8003 0x95c13e81470015 0xa5c14783050476 0x11f414340758406) (w 0x28403a81670696 0xb8c08e84230922 0x149c297832507b2 0x3ba03ac0cd0032)) (q (w 0xb7416f8295047a 0x244252848d05ee 0x6403a808b0336 0x18e404f80c480eb) (w 0x126400c80750942 0x400784a3093a 0x111c26181548003 0x1832007c43f083a))) (q (q (w 0x55c0cb40758236 0xcdc0be8078810f 0x6c203cc31b0652 0x52c1d5803f004e) (w 0x5422f402786b6 0xfe02d817f06f6 0xfc2488117004d 0x134038402786aa)) (q (w 0x13fc0298169011f 0xadc20d4053822e 0xcdc125827704c6 0xc410382890672) (w 0x540058427088e 0x16c0bf80710552 0x9c03a80530922 0x9e000835d05fe))))))) (q (q (q (q (q (q (w 0x109c16e84c30101 0xc62a1828b05c6 0x13428080470625 0x8f40b480790062) (w 0xd6410f8117069e 0xc401f84908063 0xc6013800106aa 0x54213855f040d)) (q (w 0x1374248805b02fe 0x9e0138031043e 0x7f405481830569 0xd740e582190436) (w 0x118425c8405093a 0x12841cd807308f2 0xd7a018c019004e 0xa74252825d04f2))) (q (q (w 0xcdc17282e703fe 0x101417f84bd0396 0x1cc06084b9087e 0xc400c84a10736) (w 0x12841cd847708a2 0x12740008019004e 0x6fc01185e6804f 0x9ac005811b0656)) (q (w 0x14ec0d482f902ba 0x8c404740238406 0x40c31d806d0a02 0xeac1bf85f3033a) (w 0x7c0a7403186b6 0xc427f8249000a 0x6a018c023022e 0x16c0bf8015088e)))) (q (q (q (w 0x6401880158922 0x401380870942 0xc627b83368037 0x35430b85f70be5) (w 0x14040bb814f02b2 0xccc018804d008e 0x2ba018c1170636 0x2c2f984eb03ea)) (q (w 0xc4207824d0462 0x137427f823d048a 0x541ac8237046a 0x128400c80230036) (w 0x560008027010e 0x15404b859101e1 0x12200dc47b0796 0xcdc04b801b056e))) (q (q (w 0x29425c843f097a 0x6e23d83cb00aa 0x6a013c0150931 0xbfc00c849d073a) (w 0x37200dc001004e 0x34403d85570636 0x9fc18585210176 0xa8404583430112)) (q (w 0x79417f833d057e 0x2ec2974027835a 0x121c018c5210122 0x9c17182f705de) (w 0x2a013c49903ca 0x2ec03d8557027e 0x22413f830b0a42 0xcf4150808b0686))))) (q (q (q (q (w 0x123201fc20303ca 0xb8c17b82ef0062 0x12440f280a1007e 0x25c0384031823a) (w 0xc423d83cb00aa 0x6b401381e50032 0x6c00a80010932 0x16404b849c8003)) (q (w 0x12641cf809f0a0e 0x5400c80010942 0x5608584908003 0x124200cc1450921) (w 0x1354248401b8232 0xc60b98490804f 0x124201fc1790921 0x174248404782e2))) (q (q (w 0x14e08784908093 0x124202ac1890921 0x16242484059830e 0x1b6155849080bb) (w 0x1242039c5a30921 0x173c248407988da 0x21e2d284908103 0x1242044c6130921)) (q (w 0x38c248408f823e 0x25e16184908123 0x124204dc5b70921 0x165424840a18276) (w 0x29e09e8490814b 0x1242054c10d0921 0x177c24840ab825e 0x2ce0b08490815f)))) (q (q (q (w 0x1242014c0290921 0x1fc24840bf817e 0x306065849080ff 0xbea062c3070941) (w 0xdb41bc40c784de 0x32e082842c8193 0xe1a066c18508e5 0x232068c48302ce)) (q (w 0x32c145408d84ae 0x7ec00040cb82da 0x3760cf800081ab 0x2071c1a10001) (w 0x50400040ef844a 0x42e0a480008203 0x200cc0190001 0x36c000410d8412))) (q (q (w 0x36606c800081b7 0x206bc0d70001 0x83c000410f841a 0x45e10980008223) (w 0x208cc2110001 0x69c000411f842a 0x4b609c80008257 0x2076c0ed0001)) (q (w 0x82c000412f844e 0x4ee21d80008273 0x209ec1d70001 0xa9c000413f888a) (w 0x1b603680008283 0x2032c0650001 0x50c00041458706 0x51e23a80008287)))))) (q (q (q (q (q (w 0x20a4c5cd0001 0x1804000414b8c06 0x5561648000829f 0x20abc2d30001) (w 0xbd40004087810e 0x576310800082b3 0x2044c0890001 0x126c00041098212)) (q (w 0x23e047800082c3 0x20b3c30d0001 0x29400041698622 0x5be0ec8000814b) (w 0x20b8c31d0001 0xfd400041738726 0x2e605c800082eb 0x2031c0630001))) (q (q (w 0xbc0004177865a 0x1a60348000805f 0x2015c02b0001 0x2cc000414d829a) (w 0x39607280008167 0x20bcc1d50001 0x3d4000417d8b26 0x35606a813681eb)) (q (w 0x2014c0290001 0xaec000413782b6 0x2fe05f800082b7 0x2035c06b0001) (w 0x1fc0004035806a 0x116022800080ff 0x2051c0a30001 0x33424040018086)))) (q (q (q (w 0x2a602a80a88087 0x560f980150171 0x10c4261857d0931 0x130c29b8498819b) (w 0x27c0214181877a 0xacc17040438a0e 0x7c405c418385be 0x5409680470206)) (q (w 0x3d41548270808f 0x49c08141858032 0x5f40a180cf007e 0x3c429b804e819f) (w 0x49e1268270809f 0xac2039c05500e5 0x87c07680f50122 0x22c26041438032))) (q (q (w 0x1ec04182e0830f 0x26422784bc8313 0x62e04f84988133 0x4c0198003089d) (w 0x62c1b082d108ca 0x11ec21783cb0132 0xe1ac823b04ea 0xe6c00185650759)) (q (w 0x61414a82a50942 0x1bc31e80ed04e2 0x7040ae848f028e 0x40c07a80dd0232) (w 0x64096821f0872 0x12641ce853e8007 0x57400180138ba6 0x10e408180f50c7a))))) (q (q (q (q (w 0xe0968019043e 0x18f425c845706f5 0x1262019c01902f6 0xce019806f873a) (w 0x27c1b082990945 0x128411e839b0932 0x6c04883530286 0x6431e821f000e)) (q (w 0xe6c0c040038006 0x36407a80910942 0x2ec00c863d043e 0xd5401940918006) (w 0x87c00d80af069a 0x58400940338032 0x6431e80910066 0x171424c40038006))) (q (q (w 0xd1416083ad03ce 0x40c0b980a70666 0x9c403080b300e6 0x16a415684a10736) (w 0x21402683150a42 0x45c067807d031e 0x5f40bb811f00da 0x1fc08140138006)) (q (w 0x45a00cc03502ee 0x87c0558103025e 0x14fa00cc0030032 0xcbc00c80338ba6) (w 0xc0be806f0026 0x36406d800a8027 0xd240c481828033 0x22c078804d028a)))) (q (q (q (w 0x2ec23d84650796 0x31424a4035865e 0x11dc232803509f2 0x1bc059832f0176) (w 0x174c26940358ba6 0xcbc05d847b086e 0x640b0803500de 0x57c0b440138026)) (q (w 0x7c0c8818d0332 0x6c01f803100be 0x156a001c0030026 0x85c021804d0346) (w 0x3aa01ac4a10027 0x12c098855b00ce 0x22c03b80fb00aa 0xe9413f82dd0476))) (q (q (w 0x95c12081f70632 0xd6c02981910022 0xa5406984988097 0x4c42ad8319009a) (w 0x14401a40618942 0x4b4081806100aa 0x12c12482550942 0x85c114812704e6)) (q (w 0x3d4014810d02f2 0x14c0768003026e 0x40c0c8823d06b6 0x1440094029825a) (w 0x12841188119003a 0x27c07384828027 0x14423d84990796 0x4c13840358612)))))))) (q (q (q (q (q (q (w 0x2a412384a1006a 0x10e40c880530052 0x4dc09680ed0206 0x4414240138006) (w 0x8841d6850d05de 0x10e40c8835b0102 0x45c097817306e6 0x124148803b0082)) (q (w 0xa6067811f021a 0xb6c11d823106e1 0x8ea025c2ef01f2 0x12c1a48241051e) (w 0xf32008c011050a 0x2dc2e184850246 0xe7c05a83ab019a 0x12641248541005a))) (q (q (w 0x4fc1e08295046a 0xb6250818f0bee 0xc24019c4e90065 0x4425080b1005a) (w 0x3f40b28031020a 0xa407b82290b56 0x124020803b0522 0x47c09e8137021a)) (q (w 0x4c067804d022e 0x6440b140118006 0x4400d801f0062 0x460098117019e) (w 0x92401a80550a29 0xc641d282dd0942 0x1ec041806501b2 0x43c09c813701ea)))) (q (q (q (w 0x4e00180530322 0x91c25080510301 0x64400e80130152 0x4dc0968103021e) (w 0x4e00880bb0006 0x40c01e8053007d 0xa61148111021a 0x1e410283490311)) (q (w 0x36c068402d8062 0x1640af80870016 0xcc25040358176 0x22401683090067) (w 0x4dc0b08029006a 0xa600180130022 0xb61ec850906f5 0xea413d84a1009e))) (q (q (w 0x7c02f802706aa 0x6c03c803f02f6 0x2ec0098029000e 0x93401940078022) (w 0x4dc015800b011a 0x2fc0be80ed02ae 0x46001800701fe 0xae41aa85d30661)) (q (w 0x11ca009c1370142 0x23c10b80130c72 0x128402880428027 0x7c01383a904f6) (w 0x5ec02e8097009a 0x3b410b80110026 0x3fc0be808f017e 0xc00381370056))))) (q (q (q (q (w 0xb8c29484a28023 0x52401f8345075a 0x3d400c803d005e 0xac0f5814102e2) (w 0x55c04180bb052a 0x154c04581148027 0x5ec05083550752 0x79c02b4019812e)) (q (w 0x18e415e83bd0932 0x6e01584a1055e 0x641d481990135 0x3bc06b801b0142) (w 0x4c04180bb01c6 0x1c0ab81370022 0x18e40c040198006 0x6406f81e50942))) (q (q (w 0x2ec0418013000a 0x1c01581570022 0x16aa001c003026e 0x160b780a50296) (w 0x87c0fc83550791 0x79c00a8167000a 0x304023803102f6 0xc0c980b903e2)) (q (w 0x5ec0f380bc800b 0x1405d80470062 0x64c05c81f10182 0xdc1d340038006) (w 0xfac06a40058072 0x7240b6400782a6 0x12cc20e80ca8023 0x132c1f2840506aa)))) (q (q (q (w 0x42c1b4401382fe 0x5fc008401584d6 0x241de850707da 0xde400280068013) (w 0x5fc265816b03d2 0x41c28483ef080a 0x162be83d90952 0xe7400280090941)) (q (w 0xa002c00306ba 0x4d2002c00500b6 0xc1ce80050c7a 0x1624c800300b6) (w 0x5408b81650b69 0x1e09d80db0216 0x2608d80e500e9 0x2400580d90129))) (q (q (w 0x56c049848c8023 0x14001806905d2 0x1400380110942 0xfc42e98550800f) (w 0x44c035816d02ea 0x42405c800b020a 0x16c0bf801303ce 0x1400380090006)) (q (w 0xcbc1cd80f28013 0xc00380090942 0xef409285c0800f 0x2740de400980b6) (w 0xfc4045835509c2 0x4140b6850507e6 0x16c00981e70172 0xe6c250401182fe)))))) (q (q (q (q (w 0x18f4008817f0012 0x160038003000a 0x80c006814d0159 0x2ec03140078042) (w 0xc30f80f10116 0x26001805b000a 0x4cc28480c903b5 0x16c30f828307b2)) (q (w 0x36001817f000a 0x1e0028007090a 0x554000806b0185 0x80c19f81590366) (w 0x600380050256 0x5c0c781870931 0x126424681ed003a 0x14001805b0372))) (q (q (w 0x1262003c00302fe 0x3a2008c003023a 0x44003401380b6 0x63c18040078002) (w 0x170424c801d091a 0x121431c800300b6 0x552000c001000e 0x132c0b681e7020a)) (q (w 0x1014002800302fe 0x241ec83ef0952 0x6001800100b6 0x40c11a835b0049) (w 0x80c0a0810101c2 0x1e1018045018e 0x432004c05b00e1 0x7940e88021029e)))) (q (q (q (w 0x32008c0050406 0x442508499013e 0x460a88120801b 0x3600280230019) (w 0x4a400784270401 0x5fc251805b01e6 0x840a6800a801f 0x11400380050406)) (q (w 0xa003c00d000a 0x2600281e50012 0xa0c01681e90021 0x16c30f864909be) (w 0x63c04f829305ce 0x1704001817f003a 0x24250839f013e 0x2624c80070006))) (q (w 0xbdc0bf8013001d 0x1702000c0030002 0x42508639013e 0x2400383090006) (w 0x1405140018932 0x2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2559922 : (runProg 5 (evenMask 217) (s2559922,get4 s2559922 0) p2559922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h15 h16 h31 h62 h79 h97 h103 h112 h115 h120 h124 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u32 := (R (R (R Z4078 u62 62) u96 96) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u39 := (R (R (R Z4113 u62 62) u103 103) u126 126)
  have u48 := (R (R (R Z4140 u62 62) u112 112) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u56 := (R (R (R Z4164 u62 62) u120 120) u126 126)
  have u40 := (R u56 (R u48 (R u39 Z2019 39) 48) 56)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have u55 := (R u63 (R u56 (R u39 Z2814 39) 56) 63)
  have good : Claims4 f s2559922 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z1470 u31 31),Z3604,(R u1 Z9 1)⟩,⟨(R u65 Z449 65),(R u98 Z1948 98),Z3901,(R u65 Z449 65)⟩,⟨(R u82 Z910 82),Z2284,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2938,(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1514 32),Z3683,(R u65 Z128 65)⟩,⟨Z542,Z2093,(R (R Z4123 u62 62) u126 126),Z542⟩,⟨(R u18 Z972 18),(R u48 Z2333 48),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1268,(R (R Z3042 u51 51) u60 60),Z1268,Z1268⟩⟩,⟨⟨(R u65 Z233 65),(R u115 Z1780 115),Z3761,(R u65 Z233 65)⟩,⟨(R u15 Z621 15),(R u98 Z2154 98),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1058,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1058,Z1058⟩,⟨(R u82 Z1332 82),Z3318,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u39 Z1867 39),Z3837,(R (R Z348 u79 79) u103 103)⟩,⟨Z698,(R (R Z2222 u111 111) u123 123),Z698,Z698⟩,⟨(R u82 Z1115 82),(R Z2726 u55 55),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3489,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1479,Z3618,(R u65 Z28 65)⟩,⟨(R Z510 u66 66),(R (R (R (R u39 Z1982 39) u40 40) u47 47) u55 55),Z3929,(R Z510 u66 66)⟩,⟨(R (R Z941 u17 17) u51 51),(R Z2300 u47 47),(R (R Z941 u17 17) u51 51),(R (R Z941 u17 17) u51 51)⟩,⟨Z1214,Z2958,Z1214,Z1214⟩⟩,⟨⟨Z184,(R (R Z1552 u96 96) u126 126),Z3703,Z184⟩,⟨Z554,Z2103,Z554,Z554⟩,⟨(R u82 Z998 82),Z2362,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1277,(R u128 (R u124 Z3114 124) 128),Z1277,Z1277⟩⟩,⟨⟨Z244,(R (R Z1794 u97 97) u103 103),Z3765,Z244⟩,⟨(R u15 Z632 15),Z2178,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1069,(R u115 Z2636 115),Z1069,Z1069⟩,⟨Z1349,Z3335,Z1349,Z1349⟩⟩,⟨⟨Z401,Z1888,Z3857,Z401⟩,⟨Z716,(R u48 Z2230 48),Z716,Z716⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2750 u119 119) u125 125),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨(R u32 Z1395 32),Z3500,(R u32 Z1395 32),(R u32 Z1395 32)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1496 u95 95) u125 125),Z3633,(R u1 Z100 1)⟩,⟨(R u15 Z518 15),(R (R (R Z2061 u103 103) u112 112) u120 120),(R (R Z4033 u62 62) u126 126),(R u15 Z518 15)⟩,⟨Z951,(R (R Z2323 u111 111) u125 125),Z951,Z951⟩,⟨Z1236,(R (R Z2964 u123 123) u125 125),Z1236,Z1236⟩⟩,⟨⟨Z194,(R u34 Z1720 34),Z3724,Z194⟩,⟨(R Z564 u79 79),(R Z2114 u97 97),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1021,(R (R Z2379 u112 112) u126 126),Z1021,Z1021⟩,⟨(R Z1286 u81 81),(R u63 Z3136 63),(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u98 Z1827 98),Z3803,(R u39 (R u15 Z309 15) 39)⟩,⟨Z651,(R Z2193 u47 47),Z651,Z651⟩,⟨(R u18 Z1081 18),(R (R (R u115 Z2645 115) u119 119) u123 123),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R Z1363 u31 31),Z3405,(R Z1363 u31 31),(R Z1363 u31 31)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1901 u97 97) u103 103),Z3875,(R u1 Z417 1)⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z2253,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨Z1167,Z2789,Z1167,Z1167⟩,⟨(R u124 Z1424 124),Z3542,(R u124 Z1424 124),(R u124 Z1424 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u32 Z1501 32),Z3644,(R u65 Z118 65)⟩,⟨(R u15 Z525 15),Z2076,(R (R Z4049 u62 62) u126 126),(R u15 Z525 15)⟩,⟨(R u115 Z962 115),(R (R Z2328 u111 111) u125 125),(R u115 Z962 115),(R u115 Z962 115)⟩,⟨Z1262,(R (R Z3016 u114 114) u126 126),Z1262,Z1262⟩⟩,⟨⟨(R u1 Z213 1),(R u98 Z1739 98),Z3741,(R u1 Z213 1)⟩,⟨Z617,(R u98 Z2145 98),Z617,Z617⟩,⟨Z1051,(R (R u48 (R (R (R Z2460 u16 16) u40 40) u47 47) 48) u64 64),Z1051,Z1051⟩,⟨(R u82 Z1319 82),(R u63 Z3140 63),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1852,Z3829,(R u39 (R u15 Z318 15) 39)⟩,⟨Z663,Z2211,Z663,Z663⟩,⟨(R u82 Z1103 82),(R u124 (R u115 Z2681 115) 124),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1370,Z3464,Z1370,Z1370⟩⟩,⟨⟨(R u65 Z440 65),(R u34 Z1922 34),Z3883,(R u65 Z440 65)⟩,⟨(R u18 Z890 18),(R u124 Z2265 124),(R u18 Z890 18),(R u18 Z890 18)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R u56 (R (R Z2883 u40 40) u55 55) 56) u64 64),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u124 Z1440 124),Z3578,(R u124 Z1440 124),(R u124 Z1440 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1471 u31 31),Z3613,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z450 65),(R u98 Z1949 98),(R (R Z3917 u62 62) u126 126),(R u65 Z450 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2285,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2946,(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1525 u62 62),Z3684,(R u65 Z129 65)⟩,⟨Z546,Z2096,(R (R Z4132 u62 62) u126 126),Z546⟩,⟨(R u18 Z981 18),(R u48 Z2342 48),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1271,(R u128 (R u124 Z3108 124) 128),Z1271,Z1271⟩⟩,⟨⟨(R u65 Z237 65),Z1781,Z3762,(R u65 Z237 65)⟩,⟨(R u15 Z622 15),(R u98 Z2157 98),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1063,(R u115 Z2623 115),Z1063,Z1063⟩,⟨Z1337,Z3327,Z1337,Z1337⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z1877 u33 33),Z3849,(R (R Z350 u79 79) u103 103)⟩,⟨Z704,Z2223,Z704,Z704⟩,⟨(R u82 Z1119 82),Z2733,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3493,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1481,Z3619,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z512,(R (R (R (R u39 Z1983 39) u40 40) u47 47) u55 55),Z3935,Z512⟩,⟨Z948,(R Z2302 u47 47),Z948,Z948⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z2959 u123 123) u125 125),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨Z186,(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),Z3716,Z186⟩,⟨Z558,Z2106,Z558,Z558⟩,⟨(R u82 Z1007 82),Z2364,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1280,(R u128 (R u124 Z3115 124) 128),Z1280,Z1280⟩⟩,⟨⟨Z288,(R u34 Z1801 34),Z3794,Z288⟩,⟨(R u15 Z633 15),Z2180,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1070 u81 81),(R (R (R u115 Z2641 115) u119 119) u123 123),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z1350,Z3337,Z1350,Z1350⟩⟩,⟨⟨Z403,Z1898,Z3861,Z403⟩,⟨Z719,(R u48 Z2236 48),Z719,Z719⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2752 u119 119) u125 125),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R u32 Z1399 32),Z3517,(R u32 Z1399 32),(R u32 Z1399 32)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1497 u95 95) u125 125),Z3635,(R u1 Z101 1)⟩,⟨(R u15 Z519 15),(R (R (R Z2062 u103 103) u112 112) u120 120),Z4039,(R u15 Z519 15)⟩,⟨(R u115 Z952 115),(R Z2324 u111 111),(R u115 Z952 115),(R u115 Z952 115)⟩,⟨Z1247,(R (R (R Z2991 u50 50) u60 60) u62 62),Z1247,Z1247⟩⟩,⟨⟨(R u1 Z205 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3733,(R u1 Z205 1)⟩,⟨Z575,(R Z2115 u97 97),Z575,Z575⟩,⟨Z1023,(R (R Z2381 u112 112) u126 126),Z1023,Z1023⟩,⟨(R u18 Z1293 18),(R u63 Z3137 63),(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨(R u39 Z310 39),(R u98 Z1828 98),Z3813,(R u39 Z310 39)⟩,⟨Z652,(R Z2195 u47 47),Z652,Z652⟩,⟨(R u18 Z1083 18),(R (R (R u115 Z2646 115) u119 119) u123 123),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R Z1364 u31 31),Z3460,(R Z1364 u31 31),(R Z1364 u31 31)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1904 u97 97) u103 103),Z3880,(R u1 Z421 1)⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u124 Z2257 124),(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R (R Z2801 u114 114) u120 120) u126 126),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u124 Z1429 124),Z3543,(R u124 Z1429 124),(R u124 Z1429 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u32 Z1502 32),Z3661,(R u65 Z125 65)⟩,⟨(R u15 Z529 15),Z2083,Z4055,(R u15 Z529 15)⟩,⟨(R u115 Z963 115),Z2329,(R u115 Z963 115),(R u115 Z963 115)⟩,⟨Z1264,(R u63 Z3030 63),Z1264,Z1264⟩⟩,⟨⟨(R u65 Z221 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3745,(R u65 Z221 65)⟩,⟨Z618,(R u98 Z2148 98),Z618,Z618⟩,⟨Z1052,Z2488,Z1052,Z1052⟩,⟨(R u82 Z1322 82),(R u63 Z3237 63),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u39 Z1854 39),Z3830,(R u39 (R u15 Z320 15) 39)⟩,⟨Z664,(R (R Z2217 u111 111) u123 123),Z664,Z664⟩,⟨(R u82 Z1107 82),(R u124 (R u115 Z2682 115) 124),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1375,Z3465,Z1375,Z1375⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1936 98),Z3885,(R u65 Z443 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u124 Z2269 124),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1182,(R (R u56 (R (R Z2884 u40 40) u55 55) 56) u64 64),Z1182,Z1182⟩,⟨Z1447,Z3579,Z1447,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1473 u31 31),Z3614,(R u65 Z24 65)⟩,⟨(R u65 Z452 65),Z1955,Z3923,(R u65 Z452 65)⟩,⟨Z917,(R Z2297 u47 47),Z917,Z917⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2947,(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨(R u65 Z130 65),Z1532,Z3686,(R u65 Z130 65)⟩,⟨Z547,Z2097,(R (R Z4161 u62 62) u126 126),Z547⟩,⟨(R u18 Z985 18),(R u48 Z2344 48),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1273,(R u128 (R u124 Z3109 124) 128),Z1273,Z1273⟩⟩,⟨⟨(R u65 Z238 65),(R u115 Z1782 115),Z3763,(R u65 Z238 65)⟩,⟨(R u15 Z630 15),(R u98 Z2160 98),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1064,(R u115 Z2624 115),Z1064,Z1064⟩,⟨Z1341,Z3328,Z1341,Z1341⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1886,Z3850,(R (R Z351 u79 79) u103 103)⟩,⟨Z707,(R u48 Z2224 48),Z707,Z707⟩,⟨(R u82 Z1120 82),(R (R Z2747 u119 119) u125 125),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3496,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z88,Z1490,Z3620,Z88⟩,⟨(R u15 Z513 15),(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z3939 u62 62) u126 126),(R u15 Z513 15)⟩,⟨Z949,Z2307,Z949,Z949⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z2960 u123 123) u125 125),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨(R Z190 u66 66),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z3719,(R Z190 u66 66)⟩,⟨(R Z559 u79 79),Z2109,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u82 Z1008 82),(R (R Z2376 u112 112) u126 126),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R Z1282 u81 81),(R u124 (R Z3121 u123 123) 124),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨Z300,(R u34 Z1802 34),Z3800,Z300⟩,⟨(R u15 Z634 15),Z2190,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1072 u81 81),(R (R (R u115 Z2642 115) u119 119) u123 123),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z1351,Z3339,Z1351,Z1351⟩⟩,⟨⟨Z405,(R (R Z1899 u97 97) u103 103),Z3866,Z405⟩,⟨(R u15 Z735 15),(R u48 Z2241 48),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2753,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R u32 Z1400 32),Z3536,(R u32 Z1400 32),(R u32 Z1400 32)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1499 u95 95) u125 125),Z3641,(R u1 Z102 1)⟩,⟨Z522,Z2064,Z4040,Z522⟩,⟨Z960,(R (R Z2325 u111 111) u125 125),Z960,Z960⟩,⟨Z1254,(R u124 Z2994 124),Z1254,Z1254⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1735 98),Z3735,(R u1 Z207 1)⟩,⟨Z615,(R u34 Z2125 34),Z615,Z615⟩,⟨Z1038,(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),Z1038,Z1038⟩,⟨(R u18 Z1299 18),(R u63 Z3138 63),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u98 Z1829 98),Z3823,(R u39 (R u15 Z315 15) 39)⟩,⟨Z653,(R Z2196 u47 47),Z653,Z653⟩,⟨(R u18 Z1087 18),Z2647,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R Z1366 u31 31),Z3462,(R Z1366 u31 31),(R Z1366 u31 31)⟩⟩,⟨⟨Z429,Z1905,Z3881,Z429⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),Z2258,(R (R (R Z826 u79 79) u96 96) u112 112),(R (R (R Z826 u79 79) u96 96) u112 112)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R (R Z2805 u114 114) u120 120) u126 126),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u124 Z1430 124),Z3553,(R u124 Z1430 124),(R u124 Z1430 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u32 Z1503 32),Z3680,(R u65 Z126 65)⟩,⟨(R u15 Z530 15),(R Z2089 u33 33),(R (R Z4064 u62 62) u126 126),(R u15 Z530 15)⟩,⟨Z970,(R u48 Z2330 48),Z970,Z970⟩,⟨Z1265,(R u63 Z3031 63),Z1265,Z1265⟩⟩,⟨⟨(R u65 Z231 65),Z1746,Z3749,(R u65 Z231 65)⟩,⟨(R u15 Z619 15),(R u98 Z2151 98),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1053,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51),Z1053,Z1053⟩,⟨(R u82 Z1323 82),(R (R u63 (R (R (R Z3247 u31 31) u47 47) u55 55) 63) u64 64),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z329,(R u39 Z1855 39),Z3831,Z329⟩,⟨(R Z665 u79 79),(R (R Z2219 u111 111) u123 123),(R Z665 u79 79),(R Z665 u79 79)⟩,⟨(R u82 Z1109 82),Z2700,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1381,Z3467,Z1381,Z1381⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1937 98),Z3886,(R u65 Z446 65)⟩,⟨(R u82 Z906 82),(R Z2271 u112 112),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u32 Z1190 32),Z2912,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1453,Z3591,Z1453,Z1453⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1478,Z3617,(R u65 Z25 65)⟩,⟨Z462,(R (R (R (R u39 Z1979 39) u40 40) u47 47) u55 55),Z3924,Z462⟩,⟨Z922,(R Z2299 u47 47),Z922,Z922⟩,⟨Z1211,Z2948,Z1211,Z1211⟩⟩,⟨⟨Z176,Z1534,Z3688,Z176⟩,⟨Z548,Z2102,(R (R Z4166 u62 62) u126 126),Z548⟩,⟨(R u82 Z997 82),(R Z2354 u62 62),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1274,(R u128 (R u124 Z3110 124) 128),Z1274,Z1274⟩⟩,⟨⟨(R u65 Z239 65),(R u115 Z1792 115),Z3764,(R u65 Z239 65)⟩,⟨(R u15 Z631 15),Z2170,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1065,(R u115 Z2630 115),Z1065,Z1065⟩,⟨Z1344,Z3333,Z1344,Z1344⟩⟩,⟨⟨Z384,Z1887,Z3854,Z384⟩,⟨Z713,(R u48 Z2228 48),Z713,Z713⟩,⟨Z1135,(R (R Z2748 u119 119) u125 125),Z1135,Z1135⟩,⟨Z1394,Z3498,Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1495 u95 95) u125 125),Z3632,(R u1 Z99 1)⟩,⟨(R u15 Z517 15),(R (R (R Z2058 u103 103) u112 112) u120 120),(R (R Z3960 u62 62) u126 126),(R u15 Z517 15)⟩,⟨(R u115 Z950 115),Z2320,(R u115 Z950 115),(R u115 Z950 115)⟩,⟨Z1235,(R (R Z2961 u123 123) u125 125),Z1235,Z1235⟩⟩,⟨⟨(R Z191 u66 66),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),Z3722,(R Z191 u66 66)⟩,⟨(R Z560 u79 79),(R Z2112 u97 97),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u82 Z1009 82),(R (R Z2378 u112 112) u126 126),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R Z1285 u81 81),(R u63 Z3135 63),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨(R u15 Z308 15),(R u34 Z1813 34),Z3801,(R u15 Z308 15)⟩,⟨Z650,(R Z2191 u47 47),Z650,Z650⟩,⟨(R Z1074 u81 81),(R (R u115 Z2644 115) u123 123),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z1361,Z3341,Z1361,Z1361⟩⟩,⟨⟨Z406,(R (R Z1900 u97 97) u103 103),Z3868,Z406⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u124 Z2252 124),(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2778 u50 50) u62 62),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨(R u32 Z1406 32),Z3540,(R u32 Z1406 32),(R u32 Z1406 32)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1500,Z3642,(R u65 Z115 65)⟩,⟨(R u15 Z524 15),Z2070,Z4045,(R u15 Z524 15)⟩,⟨(R u115 Z961 115),(R (R Z2326 u111 111) u125 125),(R u115 Z961 115),(R u115 Z961 115)⟩,⟨(R Z1259 u17 17),(R u124 Z2995 124),(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩,⟨⟨(R u1 Z211 1),(R u98 Z1736 98),Z3739,(R u1 Z211 1)⟩,⟨Z616,(R u34 Z2128 34),Z616,Z616⟩,⟨(R Z1048 u17 17),(R (R u48 (R (R (R Z2459 u16 16) u40 40) u47 47) 48) u64 64),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u82 Z1316 82),(R u63 Z3139 63),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u15 Z317 15),(R u98 Z1839 98),Z3826,(R u15 Z317 15)⟩,⟨Z654,Z2205,Z654,Z654⟩,⟨(R u18 Z1094 18),(R (R (R Z2671 u50 50) u51 51) u60 60),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R Z1367 u31 31),Z3463,(R Z1367 u31 31),(R Z1367 u31 31)⟩⟩,⟨⟨(R u65 Z434 65),(R u34 Z1910 34),Z3882,(R u65 Z434 65)⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u124 Z2259 124),(R (R (R Z827 u79 79) u96 96) u112 112),(R (R (R Z827 u79 79) u96 96) u112 112)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R u56 (R (R Z2880 u40 40) u55 55) 56) u64 64),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u124 Z1436 124),Z3575,(R u124 Z1436 124),(R u124 Z1436 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u32 Z1512 32),Z3682,(R u65 Z127 65)⟩,⟨(R u15 Z531 15),Z2091,Z4114,(R u15 Z531 15)⟩,⟨(R u18 Z971 18),(R u48 Z2331 48),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨Z1267,(R u63 Z3037 63),Z1267,Z1267⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1770 u33 33) u51 51),Z3758,(R u65 Z232 65)⟩,⟨(R u15 Z620 15),(R u98 Z2152 98),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1057,(R u115 Z2525 115),Z1057,Z1057⟩,⟨(R u82 Z1325 82),Z3317,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z332,(R u39 Z1866 39),Z3832,Z332⟩,⟨(R Z666 u79 79),(R (R Z2221 u111 111) u123 123),(R Z666 u79 79),(R Z666 u79 79)⟩,⟨(R u82 Z1113 82),(R Z2724 u55 55),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3488,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1942 98),Z3895,(R u65 Z447 65)⟩,⟨(R u82 Z907 82),Z2276,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2934,(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩,⟨Z1455,Z3596,Z1455,Z1455⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2559922 ok2559922)
