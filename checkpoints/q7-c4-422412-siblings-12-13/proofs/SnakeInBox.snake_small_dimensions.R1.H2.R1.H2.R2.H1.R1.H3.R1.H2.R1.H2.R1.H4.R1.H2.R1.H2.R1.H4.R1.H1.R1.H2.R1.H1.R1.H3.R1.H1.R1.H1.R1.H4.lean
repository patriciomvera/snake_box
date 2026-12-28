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
private def s2559923 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3416479) (lf 90119) (lf 90119)) (lf 3825606697) (lf 50033081294923) (lf 7449960527)) (node (node (lf 112710479126669) (lf 548899) (lf 112710479126669) (lf 112710479126669)) (lf 11142328842871013457958) (lf 101553901283135817486237712) (lf 8255266875)) (node (node (lf 47832447000599) (lf 639043) (lf 47832447000599) (lf 47832447000599)) (lf 12148170901) (lf 118211661586583) (lf 3227941)) (node (lf 88521223397525) (lf 35738222026781) (lf 778331) (lf 3277139))) (node (node (node (lf 4764852231) (lf 102264245534736) (lf 4764852231) (lf 4764852231)) (lf 32438747504683) (lf 128657491845258) (lf 65428794531891)) (node (node (lf 96216999387271) (lf 16241279011) (lf 96216999387271) (lf 96216999387271)) (lf 62125695688745) (lf 133605092925651) (lf 1007727)) (node (node (lf 819738705199775878) (lf 119861129461846) (lf 819738705199775878) (lf 819738705199775878)) (lf 11437512781245968695334) (lf 14564384921) (lf 3457327)) (node (lf 157236471218190) (lf 175926223011896) (lf 1876069) (lf 3318163))) (node (node (node (lf 9740205152083657170950) (lf 10201186328) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 102816082649227) (lf 15906611405) (lf 134156727894194)) (node (node (lf 1812111379) (lf 12214337590) (lf 1812111379) (lf 1812111379)) (lf 63225610018867) (lf 7852433491) (lf 3514795)) (node (node (lf 7969822190145161576596) (lf 917600) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953558553) (lf 121510733439131) (lf 3506491)) (node (lf 434221) (lf 125358554317000) (lf 15570878630) (lf 3359083))) (node (node (node (lf 10403029131) (lf 117658213859356) (lf 10403029131) (lf 10403029131)) (lf 11879686315) (lf 100949364644900102929465358) (lf 2007257)) (node (node (lf 14161436819) (lf 12483035194) (lf 14161436819) (lf 14161436819)) (lf 133603213598867) (lf 65426915254355) (lf 3522841)) (node (lf 102814874558611) (lf 11585104750433446281242) (lf 6510321749) (lf 3162439)) (node (lf 100617059377319) (lf 5973352521) (lf 129758144512170) (lf 3391859)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (lf 7046766601) (lf 58829174300683) (lf 62129856946225)) (node (node (lf 1140973579) (lf 14362001443) (lf 1140973579) (lf 1140973579)) (lf 97318524510351) (lf 1728595) (lf 8255283261)) (node (node (lf 3691175943) (lf 1876035) (lf 3691175943) (lf 3691175943)) (lf 16443220149) (lf 118211594469526) (lf 3162407)) (node (lf 121508719730843) (lf 4094124061) (lf 53332555800657) (lf 3424599))) (node (node (node (lf 9597689991) (lf 119856431841296) (lf 9597689991) (lf 9597689991)) (lf 58827831894059) (lf 7315497035) (lf 65428660183091)) (node (node (lf 95667109314694) (lf 11677466670) (lf 95667109314694) (lf 95667109314694)) (lf 35737416605713) (lf 133604958691475) (lf 1720442135784570974)) (node (node (lf 31337759301641) (lf 128657222615126) (lf 31337759301641) (lf 31337759301641)) (lf 101717107957927) (lf 1794139) (lf 3162419)) (node (lf 10805805208) (lf 614467) (lf 958565) (lf 3473761))) (node (node (node (lf 110511187435657) (lf 10201374744) (lf 110511187435657) (lf 110511187435657)) (lf 6862972516324592599178) (lf 44535523139655) (lf 7852679253)) (node (node (lf 3422773267) (lf 119858981978166) (lf 3422773267) (lf 3422773267)) (lf 63225878437907) (lf 7852499029) (lf 3211529)) (node (node (lf 1269787) (lf 917605) (lf 1269787) (lf 1269787)) (lf 101717107974297) (lf 990912328639266970) (lf 3408193)) (node (lf 1417385) (lf 47834057990151) (lf 1621353596925313064) (lf 3539307))) (node (node (node (lf 13624270987) (lf 15369207836) (lf 13624270987) (lf 13624270987)) (lf 11879686285) (lf 53331750412365) (lf 1908921)) (node (node (lf 99516071190675) (lf 12483166266) (lf 99516071190675) (lf 99516071190675)) (lf 8929061900174174208146) (lf 65426915254295) (lf 3375389)) (node (lf 120409073885339) (lf 103916399648923) (lf 121510733455517) (lf 3162443)) (node (lf 12282306727) (lf 99135754527527676485877768) (lf 7584194667) (lf 3309941)))) (node (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (lf 15637749927) (lf 99740291233316286277107722) (lf 62129454063665)) (node (node (lf 43433863553039) (lf 786467) (lf 43433863553039) (lf 43433863553039)) (lf 96768768688294) (lf 63228026216531) (lf 7852499005)) (node (node (lf 84023517546404981246148614) (lf 14362001486) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 31339772796951) (lf 53332287348761) (lf 3162411)) (node (lf 6936696433977169445004) (lf 103916399665309) (lf 1585320401457315920) (lf 3211609))) (node (node (node (lf 10134610055) (lf 133050571571216) (lf 10134610055) (lf 10134610055)) (lf 90068884478223274941366282) (lf 7315628109) (lf 111830139851395719213367346)) (node (node (lf 88520417992841) (lf 119858445107246) (lf 88520417992841) (lf 88520417992841)) (lf 62126769446929) (lf 133605361344659) (lf 3227907)) (node (node (lf 10330573011789929414664) (lf 14630559834) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 101167352135846) (lf 67626206978075) (lf 3408183)) (node (lf 352291) (lf 696393) (lf 2007269) (lf 3162467))) (node (node (node (lf 1812045835) (lf 10469269532) (lf 1812045835) (lf 1812045835)) (lf 3288703019) (lf 44535523106831) (lf 16443662517)) (node (node (lf 10403094675) (lf 128655075131446) (lf 10403094675) (lf 10403094675)) (lf 100617462112403) (lf 16443416787) (lf 3457297)) (node (node (lf 6107144219) (lf 15704391786) (lf 6107144219) (lf 6107144219)) (lf 12416639129) (lf 1810525) (lf 3522881)) (node (lf 1876141) (lf 13490512007) (lf 61030211084363) (lf 3375473))) (node (node (node (lf 7453250302387237781643) (lf 11677319203) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906218125) (lf 62128917192783) (lf 1007731)) (node (node (lf 117110136348821) (lf 14362001472) (lf 117110136348821) (lf 117110136348821)) (lf 7852171315) (lf 103367511432038939215151174) (lf 3359007)) (node (lf 981870491076804746) (lf 103366643826858) (lf 121510666272924) (lf 3359055)) (node (lf 11745419399) (lf 14564335817) (lf 7584194605) (lf 3252619)))) (node (node (node (node (lf 2617319431) (lf 85771570872336) (lf 2617319431) (lf 2617319431)) (lf 15637881001) (lf 129207314768011) (lf 13577312605488242360368)) (node (node (lf 5301723143) (lf 15704342563) (lf 5301723143) (lf 5301723143)) (lf 1450033) (lf 102157552558725185994768402) (lf 1711434936395464764)) (node (node (lf 118207768879239) (lf 1876046) (lf 118207768879239) (lf 118207768879239)) (lf 65424767508503) (lf 14564384981) (lf 3326251)) (node (lf 8117414155484147122316) (lf 103916332482716) (lf 13060808269526108487714) (lf 3473755))) (node (node (node (lf 13355901063) (lf 100065759117336) (lf 13355901063) (lf 13355901063)) (lf 129204361732267) (lf 15906480331) (lf 134706483716275)) (node (node (lf 7674638256168252850316) (lf 128654538260526) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318457409704) (lf 1089990970954113170) (lf 3326211)) (node (node (lf 101715094462613) (lf 133055537627226) (lf 101715094462613) (lf 101715094462613)) (lf 100617260679318) (lf 104576584825608357357961242) (lf 3211577)) (node (lf 1400995) (lf 1745097) (lf 15235342503) (lf 3178857))) (node (node (node (lf 2885902347) (lf 102265050841116) (lf 2885902347) (lf 2885902347)) (lf 3288702989) (lf 61028197556239) (lf 7986896951)) (node (node (lf 12013723795) (lf 12482797626) (lf 12013723795) (lf 12013723795)) (lf 133602810945683) (lf 16443482325) (lf 3326229)) (node (lf 3959644171) (lf 1531963) (lf 53332555816989) (lf 3227973)) (node (lf 30239724216359) (lf 5436416071) (lf 109412288176132714901618730) (lf 3482023))) (node (node (node (lf 95117487743115) (lf 12482723875) (lf 95117487743115) (lf 95117487743115)) (lf 61026184060971) (lf 53331750395921) (lf 8255332459)) (node (node (lf 1677910035) (lf 1876032) (lf 1677910035) (lf 1677910035)) (lf 4094074901) (lf 103367511432038389123694614) (lf 3490079)) (node (lf 33537051025421) (lf 102816283967642) (lf 6510338127) (lf 3490127)) (node (lf 3288670247) (lf 14564270217) (lf 130307430383788) (lf 3187075))))) (node (node (node (node (node (lf 548871) (lf 3473789) (lf 548871) (lf 548871)) (lf 3288670217) (lf 58829174317131) (lf 7449960495)) (node (node (lf 774704907479523466) (lf 1335363) (lf 774704907479523466) (lf 774704907479523466)) (lf 11142328842871013457934) (lf 14027423944) (lf 8255135803)) (node (node (lf 3691175955) (lf 14362001475) (lf 3691175955) (lf 3691175955)) (lf 16443154611) (lf 118761685926086) (lf 3260709)) (node (lf 121506840682651) (lf 4362575931) (lf 6376054863) (lf 3342675))) (node (node (node (lf 2617434119) (lf 9664200720) (lf 2617434119) (lf 2617434119)) (lf 58827026571307) (lf 1679437) (lf 64329148555347)) (node (node (lf 79174434898054) (lf 16241680498) (lf 79174434898054) (lf 79174434898054)) (lf 35737416622097) (lf 118211795902611) (lf 1007711)) (node (node (lf 963853893275631750) (lf 14362083414) (lf 963853893275631750) (lf 963853893275631750)) (lf 11437512781245968695318) (lf 14564368537) (lf 3506479)) (node (lf 157236471185422) (lf 175926223011888) (lf 827491) (lf 3375457))) (node (node (node (lf 84122371432583) (lf 117657945423896) (lf 84122371432583) (lf 84122371432583)) (lf 129205167055019) (lf 14832738445) (lf 134156727763122)) (node (node (lf 1812127763) (lf 12214362166) (lf 1812127763) (lf 1812127763)) (lf 63225878454323) (lf 6241853525) (lf 3547567)) (node (node (lf 7969822186296669536392) (lf 16241279072) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953542169) (lf 121510733373595) (lf 3522875)) (node (lf 10773348927599370633250) (lf 1630279) (lf 15168225446) (lf 3391851))) (node (node (node (lf 11476770955) (lf 119857237147676) (lf 11476770955) (lf 11476770955)) (lf 12684992683) (lf 100949364644900102929432590) (lf 2007225)) (node (node (lf 7748434236364146507923) (lf 12483076154) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 6863008549520194945170) (lf 48934106587159) (lf 3244315)) (node (lf 120407060603027) (lf 11585104750433446215706) (lf 6510321741) (lf 3211591)) (node (lf 96218610196615) (lf 7047094345) (lf 129758144315562) (lf 3424627)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (lf 11879653543) (lf 58829979607051) (lf 62129856716849)) (node (node (lf 1140973575) (lf 14362632278) (lf 1140973575) (lf 1140973575)) (lf 97318524477583) (lf 50033618231379) (lf 8255152189)) (node (node (lf 5838659591) (lf 15704342595) (lf 5838659591) (lf 5838659591)) (lf 9002857885867424759956) (lf 1777753) (lf 3211559)) (node (lf 121508719763613) (lf 4362575925) (lf 12986944728738600517712) (lf 3473751))) (node (node (node (lf 10134560903) (lf 9664462864) (lf 10134560903) (lf 10134560903)) (lf 58827026554891) (lf 6241787981) (lf 65428660052019)) (node (node (lf 1187857) (lf 11677491246) (lf 1187857) (lf 1187857)) (lf 62126769446957) (lf 133605361377491) (lf 3162371)) (node (node (lf 48929945346057) (lf 14362214486) (lf 48929945346057) (lf 48929945346057)) (lf 101717107957911) (lf 67626206978131) (lf 3277107)) (node (lf 10805805200) (lf 680003) (lf 1876195) (lf 3490145))) (node (node (node (lf 900812294115631238) (lf 128653061865496) (lf 900812294115631238) (lf 900812294115631238)) (lf 8633859947400709554314) (lf 61028331806795) (lf 7852679221)) (node (node (lf 5570256915) (lf 12214599734) (lf 5570256915) (lf 5570256915)) (lf 92487031301390908245950482) (lf 7852433429) (lf 3326217)) (node (node (lf 1946378259) (lf 1876080) (lf 1946378259) (lf 1946378259)) (lf 12416639157) (lf 120960977617050) (lf 3440961)) (node (lf 1482921) (lf 12027628456416746422278) (lf 1908937) (lf 3244397))) (node (node (node (lf 11476885643) (lf 128653330300956) (lf 11476885643) (lf 11476885643)) (lf 15906250925) (lf 62127843434573) (lf 1777849)) (node (node (lf 99516339626131) (lf 133053390143546) (lf 99516339626131) (lf 99516339626131)) (lf 8929061901273685835922) (lf 65426781003847) (lf 3391773)) (node (lf 120409073868947) (lf 103916399583387) (lf 121510733389981) (lf 3195211)) (node (lf 11342766215) (lf 14564270279) (lf 7315742797) (lf 3342709)))) (node (node (node (node (lf 89070240874630) (lf 3506559) (lf 89070240874630) (lf 89070240874630)) (lf 12416589993) (lf 129207314784459) (lf 13577312605488510992464)) (node (node (lf 3154239499) (lf 1335392) (lf 3154239499) (lf 3154239499)) (lf 96768768688270) (lf 50033618214931) (lf 7315628093)) (node (node (lf 100615582834835) (lf 14630469710) (lf 100615582834835) (lf 100615582834835)) (lf 65424767508531) (lf 53332287332377) (lf 3195179)) (node (lf 8117288054694580748428) (lf 103916399599773) (lf 1585320401323098192) (lf 3359067))) (node (node (node (lf 11208351879) (lf 85772107743256) (lf 11208351879) (lf 11208351879)) (lf 90068884532266470469812234) (lf 7315496973) (lf 111830139851395719213236274)) (node (node (lf 6493974569610265067656) (lf 11677728814) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 91882494582086001678942224) (lf 981902380739747986) (lf 3260675)) (node (node (lf 10330573028832560988180) (lf 15369715802) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 101167352135830) (lf 50033349713947) (lf 3424567)) (node (lf 417827) (lf 696397) (lf 15638225095) (lf 3195235))) (node (node (node (lf 1812062219) (lf 10940022812) (lf 1812062219) (lf 1812062219)) (lf 4094009387) (lf 61028331806735) (lf 16443416757)) (node (node (lf 12013707411) (lf 12214730806) (lf 12013707411) (lf 12013707411)) (lf 133602945179827) (lf 14295916693) (lf 3490065)) (node (node (lf 50031738724379) (lf 133056611369066) (lf 50031738724379) (lf 50031738724379)) (lf 12416622745) (lf 53332555817045) (lf 3547567)) (node (lf 1876149) (lf 14430036103) (lf 109412288176133265261609034) (lf 3408241))) (node (node (node (lf 1155085) (lf 11678277678) (lf 1155085) (lf 1155085)) (lf 1433647) (lf 53331750412305) (lf 1007723)) (node (node (lf 954862087250813074) (lf 14630469696) (lf 954862087250813074) (lf 954862087250813074)) (lf 4094107701) (lf 103366625961301253300994070) (lf 3408159)) (node (lf 8043618171440365453450) (lf 103366643826842) (lf 121510263619740) (lf 3408207)) (node (lf 12282290311) (lf 15638077641) (lf 110016382146554406048989228) (lf 3277175)))) (node (node (node (node (lf 4764803079) (lf 9663963152) (lf 4764803079) (lf 4764803079)) (lf 15637749897) (lf 128657491853515) (lf 1990771)) (node (node (lf 5301985295) (lf 15704809578) (lf 5301985295) (lf 5301985295)) (lf 35737416622125) (lf 102158438002440724053245970) (lf 1711434935858593852)) (node (node (lf 118209782161559) (lf 15704342606) (lf 118209782161559) (lf 118209782161559)) (lf 65424633258007) (lf 119311441764505) (lf 3359023)) (node (lf 8117414157133615890572) (lf 103915929829532) (lf 106994141370980030466244642) (lf 3490139))) (node (node (node (lf 13356032135) (lf 102264782405656) (lf 13356032135) (lf 13356032135)) (lf 102815948431499) (lf 13758980237) (lf 134706483585203)) (node (node (lf 7674638256168252850312) (lf 11677859886) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318323159184) (lf 1744981) (lf 3350935)) (node (node (lf 88520954929289) (lf 827488) (lf 88520954929289) (lf 88520954929289)) (lf 1515577) (lf 104576584825608357357895706) (lf 3359035)) (node (lf 1466531) (lf 1876169) (lf 15571108038) (lf 3211625))) (node (node (node (lf 5033385995) (lf 10469507100) (lf 5033385995) (lf 5033385995)) (lf 7315267629) (lf 61028197523471) (lf 7986667575)) (node (node (lf 14161207443) (lf 12482887738) (lf 14161207443) (lf 14161207443)) (lf 102816619585683) (lf 9003002018649834406036) (lf 3211543)) (node (lf 6107127819) (lf 33539064487963) (lf 6241869909) (lf 3260741)) (node (lf 30239724199943) (lf 5973286983) (lf 130307900334251) (lf 3506545))) (node (node (node (lf 112709673787531) (lf 12483584058) (lf 112709673787531) (lf 112709673787531)) (lf 26941189316623) (lf 62128917192777) (lf 8255332443)) (node (node (lf 1677910023) (lf 15704342592) (lf 1677910023) (lf 1677910023)) (lf 7852236853) (lf 119311441748167) (lf 3522847)) (node (lf 51131384569877) (lf 1548349) (lf 794719) (lf 3539279)) (node (lf 3825541159) (lf 15638012041) (lf 7584211051) (lf 3219847))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3506557) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7046832169) (lf 58829979639883) (lf 7449731119)) (node (node (lf 918828892453707914) (lf 639011) (lf 918828892453707914) (lf 918828892453707914)) (lf 11142328842871013425166) (lf 14027423888) (lf 8255348845)) (node (node (lf 5838659603) (lf 14630469699) (lf 5838659603) (lf 5838659603)) (lf 12685090997) (lf 118761685926038) (lf 3309861)) (node (lf 86322065875085) (lf 4094124085) (lf 778327) (lf 3359063))) (node (node (node (lf 4764917767) (lf 9664315408) (lf 4764917767) (lf 4764917767)) (lf 58827831877675) (lf 5436448843) (lf 64329148555315)) (node (node (lf 95667176464522) (lf 100067235512366) (lf 95667176464522) (lf 95667176464522)) (lf 62126769446959) (lf 133605361361107) (lf 974959)) (node (node (lf 963870385950048390) (lf 14362124374) (lf 963870385950048390) (lf 963870385950048390)) (lf 11437512781245968597014) (lf 14564270233) (lf 3522863)) (node (lf 1288081172219478030) (lf 175926222979120) (lf 860261) (lf 3408225))) (node (node (node (lf 110511187370119) (lf 119856968712216) (lf 110511187370119) (lf 110511187370119)) (lf 129204361715851) (lf 15906480269) (lf 133605831098546)) (node (node (lf 3422740499) (lf 12214452278) (lf 3422740499) (lf 3422740499)) (lf 32439284424723) (lf 7852466261) (lf 3383707)) (node (node (lf 7969822190145161576584) (lf 15704342629) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953443865) (lf 120410684874907) (lf 3350935)) (node (lf 1417379) (lf 47834058006599) (lf 1908841) (lf 3457387))) (node (node (node (lf 10403045515) (lf 10469769244) (lf 10403045515) (lf 10403045515)) (lf 15906218155) (lf 100949364644899552838074382) (lf 16443449529)) (node (node (lf 10182981059645553156114) (lf 15369453626) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 8929061901273753084066) (lf 65426915254343) (lf 3293467)) (node (lf 102814874558603) (lf 11585104749883086422042) (lf 6510321693) (lf 3342663)) (node (lf 11745435815) (lf 7047159881) (lf 129207784521898) (lf 3473779)))) (node (node (node (node (lf 1204363) (lf 3408255) (lf 1204363) (lf 1204363)) (lf 12416524455) (lf 99739700883462732043010058) (lf 62129722695729)) (node (node (lf 3154255887) (lf 14630469667) (lf 3154255887) (lf 3154255887)) (lf 96218744414351) (lf 47834460741651) (lf 7852630109)) (node (node (lf 5838921751) (lf 917571) (lf 5838921751) (lf 5838921751)) (lf 1499191) (lf 53332287348821) (lf 3309863)) (node (lf 121508719730837) (lf 4362575917) (lf 1585320401457348696) (lf 3490135))) (node (node (node (lf 11208302727) (lf 128652524994576) (lf 11208302727) (lf 11208302727)) (lf 58827831861259) (lf 7315529805) (lf 63228563054643)) (node (node (lf 10035389090457605750796) (lf 11677581358) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 35737416572945) (lf 120410953375891) (lf 3187075)) (node (node (lf 48932092846089) (lf 133055269191766) (lf 48932092846089) (lf 48932092846089)) (lf 101717107859607) (lf 51133398278171) (lf 3309875)) (node (lf 10805772432) (lf 811075) (lf 1908965) (lf 3514795))) (node (node (node (lf 900812294652502150) (lf 10201464856) (lf 900812294652502150) (lf 900812294652502150)) (lf 8633913990596238000266) (lf 44535523139599) (lf 13724904574675183108148)) (node (node (lf 5570453523) (lf 12214640694) (lf 5570453523) (lf 5570453523)) (lf 92487031319405306755432466) (lf 14564368595) (lf 3178765)) (node (node (lf 1946378251) (lf 16241279077) (lf 1946378251) (lf 1946378251)) (lf 101717107875993) (lf 120960977551514) (lf 3473729)) (node (lf 1876137) (lf 12027664485213765386246) (lf 1908905) (lf 3309933))) (node (node (node (lf 13624369291) (lf 10469900316) (lf 13624369291) (lf 13624369291)) (lf 12684992653) (lf 53331750412361) (lf 15638143161)) (node (node (lf 117108525670547) (lf 548928) (lf 117108525670547) (lf 117108525670547)) (lf 1482805) (lf 65426781003799) (lf 3490077)) (node (lf 120409073868939) (lf 102816351084699) (lf 121510666338508) (lf 3244363)) (node (lf 100617059360903) (lf 15638012103) (lf 7315742765) (lf 3162487)))) (node (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (lf 11879653513) (lf 120410282221707) (lf 13577312605488510992432)) (node (node (lf 5301723147) (lf 1876003) (lf 5301723147) (lf 5301723147)) (lf 96768768655502) (lf 63227757748243) (lf 1711434936395595868)) (node (node (lf 118207768879251) (lf 786510) (lf 118207768879251) (lf 118207768879251)) (lf 31339772698647) (lf 53332287234073) (lf 3244331)) (node (lf 8117414157133615939732) (lf 103916332548268) (lf 1859683) (lf 3391835))) (node (node (node (lf 13355835527) (lf 10200834072) (lf 13355835527) (lf 13355835527)) (lf 102816082665643) (lf 14027432139) (lf 111830139851395168316571698)) (node (node (lf 7674566190327676371080) (lf 11677769774) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318524526737) (lf 1089988771796639890) (lf 3285391)) (node (node (lf 10330573028832560988168) (lf 128657491050586) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 828762948696850582) (lf 67626072694811) (lf 3506487)) (node (lf 811043) (lf 11953940565911115726914) (lf 15638225063) (lf 3309923))) (node (node (node (lf 2885804043) (lf 95667980976156) (lf 2885804043) (lf 2885804043)) (lf 7315234859) (lf 61028197556295) (lf 1103514964915290292)) (node (node (lf 14161191059) (lf 133053121708086) (lf 14161191059) (lf 14161191059)) (lf 102816485367955) (lf 14832836821) (lf 3522833)) (node (node (lf 3959644179) (lf 16241279088) (lf 3959644179) (lf 3959644179)) (lf 12416524441) (lf 53332555817037) (lf 3178821)) (node (lf 1026919682631073954) (lf 117661167575174) (lf 109412288176133265261609002) (lf 3441009))) (node (node (node (lf 9887797121271134789642) (lf 12214255651) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 26941189349415) (lf 62127843434513) (lf 1007707)) (node (node (lf 954862087519248530) (lf 786496) (lf 954862087519248530) (lf 954862087519248530)) (lf 3825639445) (lf 103367511432038939215151126) (lf 3440927)) (node (lf 981886983751221386) (lf 103366643761306) (lf 6510338139) (lf 3440975)) (node (lf 6715398561535624495238) (lf 14027399305) (lf 130307900154029) (lf 3342711)))) (node (node (node (node (lf 1543626759) (lf 95667175669776) (lf 1543626759) (lf 1543626759)) (lf 8560118009301034123400) (lf 119860459298954) (lf 65428794531939)) (node (node (lf 81605370723237347941498886) (lf 917539) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 62125695688749) (lf 102158438020455122562727954) (lf 1711431637323710524)) (node (node (lf 118209782145171) (lf 917582) (lf 118209782145171) (lf 118209782145171)) (lf 65424633159703) (lf 14564384969) (lf 3408175)) (node (lf 1812127759) (lf 35738222010417) (lf 16309379299) (lf 3539291))) (node (node (node (lf 7305658333200028598407) (lf 10201071640) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129205167038635) (lf 14832771277) (lf 133605898215603)) (node (node (lf 7674638256168252833928) (lf 133052584837166) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1466419) (lf 5973385299) (lf 3449251)) (node (node (lf 6789122479188201341064) (lf 1876064) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953558581) (lf 104576584825607806998102042) (lf 3391803)) (node (lf 1859747) (lf 1745101) (lf 15571108006) (lf 3309929))) (node (node (node (lf 5033517067) (lf 10469531676) (lf 5033517067) (lf 5033517067)) (lf 7315365933) (lf 100949364644900102929465414) (lf 1684411689229533238)) (node (node (lf 12013756563) (lf 117660227125306) (lf 12013756563) (lf 12013756563)) (lf 133603213631667) (lf 1761367) (lf 3277079)) (node (lf 6107389979) (lf 33539064422427) (lf 6241869901) (lf 3293509)) (node (lf 10846892702916925472774) (lf 7047028807) (lf 129207851638955) (lf 3539313))) (node (node (node (lf 95118293049483) (lf 524323) (lf 95118293049483) (lf 95118293049483)) (lf 61026184060943) (lf 53331750363153) (lf 8255332411)) (node (node (lf 3691192343) (lf 917568) (lf 3691192343) (lf 3691192343)) (lf 12416622771) (lf 119311441748119) (lf 3178789)) (node (lf 10478164998020038606868) (lf 35738222026805) (lf 6376087639) (lf 3244369)) (node (lf 2751782921) (lf 8560262142083443769480) (lf 7584211023) (lf 3375485))))) (node (node (node (node (node (lf 1138823) (lf 3539325) (lf 1138823) (lf 1138823)) (lf 7046897705) (lf 50033081278475) (lf 62129856946257)) (node (node (lf 1171471) (lf 1335374) (lf 1171471) (lf 1171471)) (lf 11142328842320922066958) (lf 14027391120) (lf 8255283293)) (node (node (lf 47832446984211) (lf 786499) (lf 47832446984211) (lf 47832446984211)) (lf 12685058197) (lf 118761685827734) (lf 3326245)) (node (lf 121506572230805) (lf 4094124077) (lf 778319) (lf 3408215))) (node (node (node (lf 79187223900077411688054791) (lf 117657408552976) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 32438747488267) (lf 6241755211) (lf 64329148424243)) (node (node (lf 95667176464518) (lf 102266258800686) (lf 95667176464518) (lf 95667176464518)) (lf 62125695688721) (lf 120410819158163) (lf 974943)) (node (node (lf 1253401) (lf 15369683030) (lf 1253401) (lf 1253401)) (lf 11437512780695877238806) (lf 977398781112287384) (lf 3211569)) (node (lf 88521223381137) (lf 581699) (lf 893029) (lf 3440993))) (node (node (node (lf 92919001391241) (lf 10201333784) (lf 92919001391241) (lf 92919001391241)) (lf 129205167022219) (lf 8707854109071898132620) (lf 2007157)) (node (node (lf 5570224147) (lf 117659958689846) (lf 5570224147) (lf 5570224147)) (lf 63225878470707) (lf 5973385237) (lf 3424519)) (node (node (lf 7969822190145161560200) (lf 15705350250) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11511025036863824265240) (lf 120960977617098) (lf 3375425)) (node (lf 1482915) (lf 43435608825863) (lf 62129453998121) (lf 3506539))) (node (node (node (lf 11476787339) (lf 10469810204) (lf 11476787339) (lf 11476787339)) (lf 12685025453) (lf 1712209) (lf 1908953)) (node (node (lf 86321931657363) (lf 128655343566906) (lf 86321931657363) (lf 86321931657363)) (lf 8929043885775664726162) (lf 48934106488855) (lf 3326235)) (node (lf 120407060603019) (lf 103916399648939) (lf 105180088500219139439820828) (lf 3424585)) (node (lf 100616656707719) (lf 5973286921) (lf 1941613) (lf 3277173)))) (node (node (node (node (lf 1335435) (lf 3441023) (lf 1335435) (lf 1335435)) (lf 11342766217) (lf 99740291179273090748661770) (lf 62129722499121)) (node (node (lf 5301739535) (lf 14631067738) (lf 5301739535) (lf 5301739535)) (lf 792729753094504590) (lf 63228026200147) (lf 7852630077)) (node (node (lf 47832446984199) (lf 16241279043) (lf 47832446984199) (lf 47832446984199)) (lf 31339772796967) (lf 53332287348809) (lf 3326247)) (node (lf 121508719730829) (lf 4362575901) (lf 1585320401457348688) (lf 3539287))) (node (node (node (lf 13355786375) (lf 9664593936) (lf 13355786375) (lf 13355786375)) (lf 90067113590792198824411146) (lf 5436448781) (lf 111830139851395719213367378)) (node (node (lf 10035389090457605750792) (lf 117659421818926) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 62126769446953) (lf 133605092909203) (lf 3195139)) (node (node (lf 10330428896601853558792) (lf 14630518874) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 100617327796375) (lf 51133398212635) (lf 3359031)) (node (lf 319523) (lf 598083) (lf 1941733) (lf 3539297))) (node (node (node (lf 1138699) (lf 133051108442136) (lf 1138699) (lf 1138699)) (lf 1417261) (lf 61028331806791) (lf 16443662549)) (node (node (lf 10134659219) (lf 15369420854) (lf 10134659219) (lf 10134659219)) (lf 102816619602099) (lf 14832804051) (lf 3244303)) (node (node (lf 3959660571) (lf 16242221170) (lf 3959660571) (lf 3959660571)) (lf 12416639145) (lf 120410617757850) (lf 3506497)) (node (lf 1482925) (lf 14430052551) (lf 1925227) (lf 3285391))) (node (node (node (lf 13624500363) (lf 133051376877596) (lf 13624500363) (lf 13624500363)) (lf 15906349229) (lf 62127843434569) (lf 134155989614776)) (node (node (lf 99516339658901) (lf 639040) (lf 99516339658901) (lf 99516339658901)) (lf 3825639475) (lf 65426780905495) (lf 3522845)) (node (lf 837755303000948874) (lf 846779546229620890) (lf 121510666338460) (lf 3342667)) (node (lf 12282355879) (lf 13490512009) (lf 7584194637) (lf 3211639)))) (node (node (node (node (lf 1006706695) (lf 83572547584016) (lf 1006706695) (lf 1006706695)) (lf 15637815465) (lf 129206375243915) (lf 13577312605488510795824)) (node (node (lf 3154239495) (lf 1335397) (lf 3154239495) (lf 3154239495)) (lf 96218677297294) (lf 63228026183699) (lf 1711434936395595836)) (node (node (lf 100615582834823) (lf 827470) (lf 100615582834823) (lf 100615582834823)) (lf 65424767508519) (lf 12691760790363645214744) (lf 3309867)) (node (lf 8117414157133615939724) (lf 103916332548252) (lf 13060772240729089523746) (lf 3440987))) (node (node (node (lf 11208417415) (lf 95667712540696) (lf 11208417415) (lf 11208417415)) (lf 96218878664843) (lf 14832738507) (lf 134706483716307)) (node (node (lf 7674638247921714299016) (lf 15369355310) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318524493969) (lf 1089990970819895442) (lf 3293443)) (node (node (lf 84122774184073) (lf 14630649946) (lf 84122774184073) (lf 84122774184073)) (lf 101167352037526) (lf 104576584825608357357961290) (lf 3522871)) (node (lf 1368227) (lf 1679561) (lf 15637995687) (lf 3342691))) (node (node (node (lf 5033287691) (lf 100066027552796) (lf 5033287691) (lf 5033287691)) (lf 4094042157) (lf 43435743043599) (lf 7986896983)) (node (node (lf 10403111059) (lf 12482773050) (lf 10403111059) (lf 10403111059)) (lf 133603213615283) (lf 16443449557) (lf 3277077)) (node (lf 6107127827) (lf 833265998702641304) (lf 6510321755) (lf 3195205)) (node (lf 1368103) (lf 1646665) (lf 109412288176133265261412394) (lf 3457393))) (node (node (node (lf 86321394720907) (lf 12215148598) (lf 86321394720907) (lf 86321394720907)) (lf 26941189349391) (lf 62128917192781) (lf 1007675)) (node (node (lf 1237015) (lf 827456) (lf 1237015) (lf 1237015)) (lf 7852204085) (lf 103367511432038939215052822) (lf 3473695)) (node (lf 1286173) (lf 846779546229620890) (lf 6510338135) (lf 3457359)) (node (lf 1384489) (lf 15638143177) (lf 130307833233580) (lf 3449251)))) (node (node (node (node (lf 2617368583) (lf 100065222246416) (lf 2617368583) (lf 2617368583)) (lf 1400875) (lf 128656552321162) (lf 65428794531923)) (node (node (lf 96216999387275) (lf 1335408) (lf 96216999387275) (lf 96216999387275)) (lf 35737416622121) (lf 120410953392339) (lf 1007735)) (node (node (lf 118209782145159) (lf 16241279054) (lf 118209782145159) (lf 118209782145159)) (lf 11437233557518980268054) (lf 119311441666201) (lf 3440943)) (node (lf 157236471218198) (lf 1441187618913452080) (lf 1089999767986790562) (lf 3244381))) (node (node (node (lf 40133852209159) (lf 10201096216) (lf 40133852209159) (lf 40133852209159)) (lf 129204227498123) (lf 15906513101) (lf 134156727894226)) (node (node (lf 1204243) (lf 102266795671606) (lf 1204243) (lf 1204243)) (lf 32439284441139) (lf 6241820755) (lf 3482023)) (node (node (lf 7969714099905612644488) (lf 15704342624) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953558569) (lf 121510733439179) (lf 3440955)) (node (lf 368681) (lf 1876173) (lf 127558517047462) (lf 3342697))) (node (node (node (lf 9597722763) (lf 10469621788) (lf 9597722763) (lf 9597722763)) (lf 7315234829) (lf 100948774286038799349235726) (lf 2007273)) (node (node (lf 14161240211) (lf 119859250413626) (lf 14161240211) (lf 14161240211)) (lf 133602945163411) (lf 48934106587207) (lf 3424537)) (node (lf 85232590957988797898440714) (lf 11585104750433446281258) (lf 6241869853) (lf 3342661)) (node (lf 10846928731713944436742) (lf 4899528713) (lf 129758144512202) (lf 3359091))) (node (node (node (lf 95118293082253) (lf 1335360) (lf 95118293082253) (lf 95118293082253)) (lf 61026049810447) (lf 62128917192721) (lf 8255266907)) (node (node (lf 5838675991) (lf 16241279040) (lf 5838675991) (lf 5838675991)) (lf 12685058227) (lf 119311441649815) (lf 3195173)) (node (lf 10478164998020038606860) (lf 35738222026797) (lf 6376087631) (lf 3162451)) (node (lf 7046766631) (lf 1663051) (lf 7584210991) (lf 3391869))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x255e15382b11151 0x255c40e82a51045 0x17f42bc845c92af 0xfc41e0495988e2) (w 0x256e046828287e3 0x1d1c4aec80b0de1 0x1c7a4b0c19f12bf 0x202c3a3471f8fee)) (q (w 0x1d46361875092c7 0x1be41d286c10e9d 0x259e0a4837292cb 0x16ea4b4c15d11c1) (w 0x147c1e0496b8b3a 0x25b6405871a8a3f 0x1e8a4b7c57b0b21 0x25ce0d1897192ba))) (q (q (w 0x25d636288090d51 0x20224bbc80b0f45 0x25e635487a31016 0x202c39d497b8b22) (w 0xce410683328e77 0x25fe4b1871a92fb 0x20244c0c80b0fa1 0x261636186fa9307)) (q (w 0x1eb436949878342 0xa5a4c4c7db0da7 0xb74199498b8486 0x263e4b687d0931b) (w 0x1aa24c8c2a50749 0x1b0c40a49939026 0x1bda37dc6fb0d52 0x21b24cac7210fb2)))) (q (q (q (w 0x3dc19949978702 0x266e23f85909333 0xa0a4cec15d0341 0x7c42e0499f8452) (w 0x6ec17080129343 0x1bf43fc87289347 0xe7a165c1c30596 0x26540d0439f8706)) (q (w 0x6841bd89668e53 0x1afc3a386f70742 0x259e38d87210d8a 0xb8a4d2c0fd0345) (w 0x1cec3a349a785fa 0xe844d5c35f1353 0x1fc43ac49ad8706 0x159e2b383b50f3e))) (q (q (w 0x68a3cfc1ef0b79 0x1e924d7c3a312be 0x163c4d8c7ff1002 0x26d644580129367) (w 0x1eaa4dbc6c50ff9 0x26ee3a789b98f5a 0x1f643bb49bd8b1e 0x1de63d68778937f)) (q (w 0x1af439949c18e46 0x270e4db86f08d7b 0x1d224e2c9710b1d 0x4a4e3c7ff1002) (w 0x1e4a4e4c16302ce 0x27363d189cb9016 0x1d024e7c67511bd 0x200439e49d18d82))))) (q (q (q (q (w 0x1e6a4eac6f313a7 0x272446f49d193a2 0x223c00949d790f6 0x5a40b08165111f) (w 0x272c3fe49d793ae 0x276e4de83a293b3 0x4a43fc87f0025 0x21ec00948939126)) (q (w 0xed435d875e90f7 0x203c35449dd8e0e 0x146e28d851e901f 0x1c8228fc4ab0a05) (w 0x1d3414287218d7e 0x1b1438d828493bf 0x1cbe405872e8e37 0x278e19289e18e8e))) (q (q (w 0x1cd24f2c2bd06c1 0x1fdc3c449e78d82 0x1e124f4c6f50f13 0x260437847859016) (w 0x27ae35e86f48de3 0x27b630c86c30fb9 0x27be37c89e7064d 0x27c6478865b1181)) (q (w 0x1c9243bc8770025 0x8dc14949f38d86 0x27de0f7833893eb 0x1ffa4fcc7850f45) (w 0x1b0437c49fb9002 0x1ce43fd86fe8d83 0x19c434c46f98386 0xb3435a872a93fb)))) (q (q (q (w 0x222c0ea46b58e06 0x1d541da472b924e 0x23f42fe88ee9117 0x70c35d870693ff) (w 0xed417a875f0d77 0x4c032829685eb 0xdd41b880dd0652 0x16c43204707846a)) (q (w 0xdc2501c5ab1403 0xe8a502c37300d6 0x12b42824a079376 0x6dc0dd83389413) (w 0x283612182909417 0x23fa507c2430bc5 0x1dc2508c8f10cae 0x16742f04a13936e))) (q (q (w 0x285e4ef83a2942b 0x1e8c50cc80b0ee1 0x1e5250ec4631437 0x16743224a1f9002) (w 0x288e4df86f69443 0x170238fc71f0e65 0x7bc14b473383de 0xe8c4b18808944b)) (q (w 0xe044754a278d52 0xe3c42a4a2990de 0x28b61c7886a9457 0x28be454860511dd) (w 0xd1a518c9650345 0x21cc00946f98df2 0x282e50580129467 0x64a443c8870025)))))) (q (q (q (q (q (w 0x5444974a358ad6 0x16c431f4a3790ca 0x9041494a398b56 0xa144ca81a29477) (w 0x204e3d68812947b 0xcca51fc6fb0345 0x1f5a520c11305b6 0x180c45d4a438d7e)) (q (w 0x17ec45c4a4592a2 0x167a522ca450bfe 0x24ba523c06d0bc6 0x178a524c8650abe) (w 0x1f02525c26304de 0xa8c1d24a4d9016 0x29464ef83a4949f 0x1cfc3f1c7f70fc5))) (q (q (w 0x29564c087c094a7 0x1f02405c80b0fbd 0xb6c1b94a5792c6 0x296e4e383a094b3) (w 0x1f7a52eca4d0ff9 0xc141b947df936e 0x26a41b049b785fa 0x1c7c1434a5f8742)) (q (w 0x29863fc86aa8e3f 0x298e0e180050dfa 0x1f82532c2230456 0x1d1c1d147e19002) (w 0xa0c4bf83a294cf 0x1ab4355800494d3 0x1b143e085d48d57 0x1f064fd87d28d5b)))) (q (q (q (w 0x1c72535c2610499 0x133c2b94a6d9002 0x29c64d4836294df 0x23ba361c6c30e85) (w 0x1cec3fe47438706 0x1ac03685e494e7 0x87c2f385e094eb 0x1a42f24a778d2e)) (q (w 0x26043b84a7980ce 0x1d324c0c6190ee3 0x161c48a46bf8d7e 0x87c14b4a7b8af6) (w 0x1afe35f87d694fb 0xc8a3ebc2c70c69 0x152a53fc3a113c2 0x1f643e24a8182d6))) (q (q (w 0x98c13382929507 0x2a1e1638360950b 0xd7a544c8010f85 0x263c1414a8b8d86) (w 0x1f0e53687c2931f 0x1dfe3aa87f90efd 0x1d543b4c7f90ed1 0x872536c3b5081a)) (q (w 0x20ba546c3ef07da 0xa94547c8bb0546 0x255c5474a9184e6 0x2a4e2f4869a951f) (w 0x185a54ac4ab0a9d 0xe2442d4a978bd2 0xdc01d85089533 0x2a7626a83c09537))))) (q (q (q (q (w 0x1e1a54fc1cf0575 0x175a39ec73d1002 0x263c30b47879506 0x1c964f687249543) (w 0x1b144f6c7fd0d35 0x1453087548d8b 0xb145314a61876a 0xb7419c4aa3857e)) (q (w 0x2a9e16e8378954b 0x20da4eec9dd0385 0xf52554c8a50682 0x281c2c64aab87d6) (w 0x15bc1de8570955b 0x15c63d687da8adf 0x18fa557c4ab0a09 0x12942a58ab189b2))) (q (q (w 0x29fe34f8a7e9567 0x2ad635185110b19 0x2da35ac6b50385 0x13d255bc43d0886) (w 0x1a8c34f819f13d2 0x67c4b8858c8d47 0x153c21b854a9573 0x161407f819e9577)) (q (w 0x2afe16e8644957b 0x1632560c8010de5 0x287c406497992f2 0x2b1635485371587) (w 0x2982563c5750aae 0xd8a200c401080e 0x1b420f4ac993aa 0x68a565c54b0a8e)))) (q (q (q (w 0xe824f5c32313d6 0x1b143c94acd871e 0x17a42e946c58a6e 0x132567c6730bf6) (w 0x1642568c02f07de 0x67a569c4f713f2 0x13a42c64ad582ba 0x1e56560879495af)) (q (w 0x122e249848b14c1 0x19fc20281510a75 0x1f143ec87989583 0x1f1620285d90a6e) (w 0x794009823703a9 0xc241b84ad983e2 0x25c42c84adb8606 0x23c23981a115bb))) (q (q (w 0x2b860a7819e95bf 0x2b8e1e0849f0839 0x2f405c80290099 0x19d42ab853a95cb) (w 0x2ba64e6858c95cf 0x1d143b74aeb8a72 0x2bb6002840f0d72 0x19022b8c5710f55)) (q (w 0xd0c28b4aef85ba 0x1ffc40087490742 0x1e440e1838b0d36 0x1d5c3d087fb0e0a) (w 0x1172578c3b50eba 0x1e32579c5911436 0xdec1ba49e793ce 0x2b7656e819e95eb))))))) (q (q (q (q (q (q (w 0x1c257bc4710c25 0x91c5534af980ee 0x2bf623888ba95f7 0x13dc35488130f19) (w 0x2bfe3d2858c9027 0x25e2580c80d0d51 0x193c31f4b038aca 0x79c1a68336960b)) (q (w 0x2c262ab8978960f 0x1aa43ff88011019 0x1d7c1da480d8d2a 0x2c2e3fe86968ebf) (w 0xcc2586c59d1609 0x19d45844b0f8c72 0x2c464e3869a9613 0x163a589c10115a5))) (q (q (w 0x25dc2c54b158f46 0x1eb43c648099012 0x204e08688128f1b 0x9224bbc2471345) (w 0x205258bc2e3001a 0x1aa41b28b198d86 0xd84539869a9637 0x5b445386770712)) (q (w 0x52415e80dd0026 0x272643989c910aa 0x2b3258ec971033d 0x1cda58fc7af0ea2) (w 0xc8c40a87378ea6 0xe42824b218d52 0x15c42c54b238a06 0xdb41244b258c26)))) (q (q (q (w 0x2ca61b888a6964f 0x2cae2c789710341 0x2c9a596c4710c2d 0x25dc58b4b2780d6) (w 0x16ec2de803b03d2 0x179418181d50b9a 0x17d42ce863f0c8a 0x21cc58683c10872)) (q (w 0x27342c74977916e 0xdec1c18b28962f 0x2cbe1ba88a69653 0x1aa2598c10d033d) (w 0x1fe43aa49839306 0xcda3aac3b50f62 0xca44d34b338426 0x91c32386410cde))) (q (q (w 0x13ec40280130d2a 0x16ec2de87ad07a6 0x2c942c585c50f56 0x17942ab88ad08e2) (w 0x12ac1e088b10872 0x22dc43984a1095e 0x1a942ce89770bce 0xcca59ac6a70d3e)) (q (w 0x198c2598b3781b6 0x179259cc4d10c76 0x2cee362826507fe 0x229c1de83830bf2) (w 0x190407082dd0966 0x14a42ab88a91672 0x1a7c24485e7116e 0x22bc32d88a50d4e))))) (q (q (q (q (w 0x170c01c8338967b 0x4c12481f305ba 0x17d42f2854d00d6 0x12c41e084390882) (w 0x22c259fc59d094a 0x196c4528b3f167a 0x22dc4398b35115e 0x2cd645d859d12ee)) (q (w 0xaac10284c515e1 0x184c30b869507ca 0x1eac3d687db100a 0x1a9c34f86a50b1e) (w 0x108c45684711152 0x22ac45784a10782 0x179c45b88b510e2 0x7523d5c55712ee))) (q (q (w 0x134432883c10bea 0x7541c18b3a95e3 0xb7416985cd114e 0x2ce445486410cde) (w 0x1444452883706a2 0x155c3d584dd0cb6 0x179c45b88730a52 0x1a7c2ce89770912)) (q (w 0x22923d5c50b0d4e 0x12ac59f88af0cb6 0x2ce64bb88b710e6 0x22c445d87ab1669) (w 0x16f23d5c8b31672 0x2ce62e68b3583d2 0x2cee32882d30c81 0x1ffe3ff880115fd)))) (q (q (q (w 0x17d42f28b270a99 0x12941e084390882 0x1d641da4aff8b3a 0x2c564ba8b148eb3) (w 0x19d445685fd08e2 0x1eac45d85570aea 0x7ac00947ab9166 0x15342e6806b0b7a)) (q (w 0x10e42208af10bca 0x12c457f83c10c82 0x21cc3d588b1094a 0x1eae2ce8977116e) (w 0xc8a4bbcae90a6d 0x1f0434a4ae9821a 0xec1ea4af18c26 0x2c9e2dd8aff8b7a))) (q (q (w 0x19941994b3d8b8a 0x155c33a8b148ccb 0x19441698642967f 0x2d0e0ae853a9683) (w 0x2d1627b89f90b15 0x190a3aec75d0769 0x20243544b478ca2 0x2d2650d858e9013)) (q (w 0xed25a5c08f08c2 0x28742c8477f8efe 0x1e6e3d6879a943b 0x1aa25a6c16d0a9d) (w 0x258c3c94b199632 0x258e58f858c8f27 0x17842ef806f0839 0x2d3e0eb8330963f)))))) (q (q (q (q (q (w 0x14e25a8cb1906c1 0x4a561c6a91586 0x2c9c54d850501b2 0x18fc330865f0b7a) (w 0x177c03788730c8a 0x21ce3d58a150b3a 0x118a5a9c08f0341 0x1f6428387770786)) (q (w 0x1aa451f881101ee 0x2d561a083a48eef 0x2d5e19980370661 0x7d2174c1bb05d1) (w 0x16c432a41f5836e 0x167e0de859e8cab 0x922173c1bb05cd 0x6e412642498372))) (q (q (w 0x92e0dc824a849b 0xb92175c1bb05d5 0x6ec17142e58376 0x17e62d785f885c7) (w 0x269a2fbc5af0bed 0x6e453549a78376 0x8c60d8823094d7 0x10421e6c3a70799)) (q (w 0xea420744118752 0x10361d4840c881f 0x1722119c1b10465 0x16a432645c98b4a) (w 0xb360d982cc8c9b 0x12722f9c5a70be5 0xeac24c449d8756 0x126e1d5849a8933)))) (q (q (q (w 0x77a117c1b1045d 0x6bc0ee41df835e 0xf2e1d383ca83bb 0x165a2ccc1b50b31) (w 0x6d42cd4597836a 0x26962bd89a48b37 0x2c1a56ac58115a9 0x15d45734b07822e)) (q (w 0x2b5e2bb8ad695cf 0xb2a5acc57b1339 0x19d456342cb8366 0x2b660dc8ad8958f) (w 0x291a576c3a915d9 0x6c45324a47837a 0x2b4e2bb8ad294cb 0x1b12200c3a90801))) (q (q (w 0x15e457946c58cea 0x2b7e2c38ade95e7 0x122a584c5751611 0x15dc5a2448b8756) (w 0x2b762bd8adc968b 0x204a575c57515d5 0x71438348138cb6 0x2cfe2bd8b3e8e0f)) (q (w 0x12589c5111625 0x1ae400246b78d6e 0x1abe35780048d73 0x12358c6b10009) (w 0x1b1c01340058d66 0x1ace37e81c2804f 0x70a363c6ff0385 0x1c0c0e146fd8e02))))) (q (q (q (q (w 0x70e38281c28dff 0xed2380c7570769 0x1d9c1f443b58eb6 0x1c0e3f9865c87d3) (w 0x1972382c7ef0cb9 0x1fb432e47578fea 0x1d6e40a86a88cbb 0x1baa354c8110d51)) (q (w 0x1fdc36f46eb9002 0x9e3fb80268dbf 0x1b421f4c7f707d1 0x1eb437646d18fb2) (w 0x1b563a986d48ddb 0x1bba370c7530dc1 0x1fe43d846ef8ea6 0x1d863fc87608ea7))) (q (q (w 0x1c42384c7f90e11 0x1fe432e47118ff2 0x1d9e3fd87b28cbb 0x1daa389c7fb0e25) (w 0x1fec357476b8ff6 0x1b1e3fd86c68d5f 0x1ac2380c7fb0e01 0x1fc437e46b18fe2)) (q (w 0x1d663f887588dfb 0x1bfa002c7cf0009 0x1f3c1da46ff8f9e 0x1b963d086e4876b) (w 0x1d7235bc7a10d6d 0x1d14365475d8f42 0x1b663a286d88d97 0x1c3a373c7450dcd)))) (q (q (q (w 0x1d1438c470f8e8a 0x1ae63a286b88e33 0x4a0dbc1b70025 0x6f400941c7838e) (w 0x6e60dc8012837b 0x4a0ddc1bb0025 0x220c00941c5838a 0x1e8644b80128e8b)) (q (w 0x4a3d6c8a30025 0x214c00947b1913e 0x4e44d80128f67 0x752005c00b03a9) (w 0x440ea400f801e 0x7561d685988023 0x166a2cbc3ad0b2d 0x168c0ea4599875a))) (q (q (w 0x165e2d1859683ab 0x167a2ccc5a30b31 0x1614598459b8b56 0x1f3e33b89ac8b3f) (w 0x204a3ecc06b148d 0x196c58947ed8b0a 0x13e40ce84648fdf 0x287c3c489bf0a7a)) (q (w 0x1fc6580880f0d52 0x269a3f9ca1f0ee5 0x2c0dd47f58656 0xe041d047f7801e) (w 0x1fee035824a8ff3 0xde41b982630495 0x204600680df1003 0x185a409c9750e8d)))))))) (q (q (q (q (q (q (q (w 0xd742eb48159306 0x214e35f861686bb 0xcda396c6b70e59 0x5442cf488383ae) (w 0x226e2678ab0912f 0x227e32084d10c89 0x1194451ca230341 0x2b3c54186a8935b)) (q (w 0x291e45c88bb148a 0x68c08581050d71 0x2c4e1c686ba9563 0x2cc64ab8a2b0745) (w 0x2d6e1e483c514c1 0xe0c5aec6bf0745 0x2b062af8ac096bf 0x2cf25b0ca430c2d))) (q (q (w 0x1f4456786130b2a 0x17a43b98a191512 0x2d8e06d84b2967b 0x1eda5b2c0e10965) (w 0x1a6a5b3c1d50d72 0x214c1d14b6986f6 0x204e40983a490a7 0x28ca5b5c6b90f05)) (q (w 0x2db600780110016 0x11825b7c4890c85 0x228e04784751146 0xcc2112c22513b9) (w 0x17a440a4b718b6a 0x47408f8a32902b 0xe0c0b488a696e7 0x2dd656683a110aa)))) (q (q (q (w 0x67a5bbc3d30a11 0x10025bcc9930d82 0x14e429d8b7b892e 0x14da5bec57f0cf6) (w 0xf0c22e47f38fe6 0x2e063a883a096ff 0x101434a8a1308b9 0x1b12509c5fd0bd2)) (q (w 0x14e2362c5e9080a 0x26fc2324b838f2a 0x184c3b8845c970b 0x189c34c4b878bfa) (w 0x2dfe5bf85029713 0x17945c5c2650bf1 0x2e3e07b8506971b 0x6da5c8c10109e9))) (q (q (w 0xaf44cc4b938066 0x2e563ae87bc9333 0x2e5e2f9875d0f99 0x35c5194b9984ba) (w 0x2e762828b231737 0x152c06b806d1465 0x2e7e2828b230a8e 0x17bc4ee4ba1893e)) (q (w 0x260c30949dd8be2 0x2e8e2f486129307 0x2e9635c87650795 0xffc5d3c1490a99) (w 0x2eae1ff85469753 0x18625d6c4890a09 0x14e25d7c3a50d7e 0x3ca5d8c1510abe))))) (q (q (q (q (w 0x3460cd819701a2 0x2db20cdc3b10935 0x1dfc24d4b6d916e 0x18042028ac48eff) (w 0x14dc224858a958b 0x1e2450f89b909e2 0x11264078b011326 0x1e94278844f0b15)) (q (w 0x1e5e3cb8a1f0f12 0x11542c589f909e1 0x11243cb85370896 0x115601083cc8893) (w 0x20223cbc9b90b15 0x1122404c5fd08e2 0xffc29b44498922 0x21cc2ce84890bbe))) (q (q (w 0x2ed62f486949767 0x14dc1e184890a05 0x36c25b4bb792b2 0x2df25dcc5070a06) (w 0x17ca5bec1a1003a 0x2df456a47cb8f96 0xf3c2dd4b7d82ba 0x118422a845c9777)) (q (w 0x840658b6688ab 0x14ec29b85d300a6 0x272c526845d08c2 0x10142c587a31432) (w 0x2ef62ce85de96cf 0x11725dfc11b0a0d 0x1ae25e0c42b084e 0x118c22e8057003a)))) (q (q (q (w 0x13dc063849c9787 0x2f0c3c14bc589e2 0x13c427b80c7093a 0x2f2623683c5178f) (w 0x1e0443983d70769 0x22d42788bc50912 0x21ca5e2c8bd1156 0x2f2e45b83c1094a)) (q (w 0x18c431780cd0931 0x12b40b38a328933 0x10425e6c5470a9a 0x2f3e231845d00ae) (w 0x69c28d843b0169 0x142407c802f106e 0x21c04a80f70d72 0x11b43af81a1033e))) (q (q (w 0x22ac45a88b708ce 0x21542b0856310e2 0x20742c880150aca 0x58c5198b9d15be) (w 0x151c2a5814900da 0x159442a85510956 0x2b7e08f8b76903b 0x1efa5cfc4ab173d)) (q (w 0x104c5e54bd18d76 0x2a540b385729797 0x2f563ff869897a7 0x140a5ebc9bb0b19) (w 0x21cc1e7896b07ee 0xedc1dc8bd297b3 0x2f4e25588730832 0x18c424c80cd16d5)))))) (q (q (q (q (q (w 0x59c54a44998c5e 0x5b420c854c96d7 0x2f7638681dc97b7 0x1eac13283b70bf1) (w 0x2f7e2ce8bbd0bca 0x2f860f983d10b85 0x2f8e2ce82df1466 0x2f962e183ed0b79)) (q (w 0x16325f3c6b717b9 0x10dc58f4be98aca 0x141a5f5c59d177a 0xbfc1734bed87a6) (w 0x67a5f7c37906ea 0x1d1c1d24bf1938a 0x2fd60b2837497e7 0x37c25a4bf7848e))) (q (q (w 0x3741994bf98a9a 0xf0c2dd4bfb81ae 0x27925ffc5c517fb 0x30062a586430292) (w 0x289a5ffc59517fd 0x42c2004c038706 0x14e427c853702ae 0x20460708810980b)) (q (w 0x184a598cb311151 0x30262358c078bde 0x302e1dc83cf1771 0x15325d6c0f71759) (w 0x107c2a64c0d87fe 0x304616e8330981f 0x14e2609c5fd1175 0x2e0c0cf4c15975a)))) (q (q (q (w 0x305e35d87ea9707 0x30662b585690781 0x177c2f284411715 0x1bf438a82309717) (w 0x307633385c09837 0x307e5e787691115 0x158c5cacb950b91 0x814610c3e50ac2)) (q (w 0x184c30b858f0b22 0x1aa44c98a431372 0x163c4d8869a9847 0x309e2b28389184b) (w 0x16f42dd803b03e9 0xcdc17e82e883eb 0x306442a4c298672 0x172411783d7184e))) (q (q (w 0x17543df87150812 0x187435d86fd159e 0x1a6c10282570c96 0x17a430986170d2a) (w 0x180443888b5116e 0x1ea452187a3149a 0x15442c787a513f6 0xf3c28e85069857)) (q (w 0x30be57e858e985b 0x30c628e85190781 0x17942fa806b0491 0x137c3174c338bbe) (w 0x1d4c3b48597179e 0x1434287868d1116 0x26e42f7896f0b1e 0x264c61187e3137e))))) (q (q (q (q (w 0x17f432b880f0d52 0x172c2dd44df88e2 0x104c4ac83c10786 0x126261ac5df07fe) (w 0x15843468c350b2a 0x179c04a80990b1e 0x1ddc3f189bf1372 0x203c35489931846)) (q (w 0x2eea24cc4710bfa 0x47c5f6468d8b96 0x12b40358a328eef 0x104c2a3854d0bca) (w 0x2eee45b868d0782 0x28cc1e784ad0a05 0x22dc20984190782 0x229c2f38c26986b))) (q (q (w 0x2154519816d0fb2 0x151c2a68bcd095a 0x22943bb8bbb186a 0x22dc5d084990cb2) (w 0x22f443888ab116a 0x22bc45984711162 0x28ac15583a28933 0x7cc35b8bcd0386)) (q (w 0xd0c07c80fb012a 0x6842e083451552 0x13ec0a48b75033e 0x151c2a68751130a) (w 0x25bc20988370f5e 0x142c3338c310a42 0x11c426f88af0932 0x22d445b88bb1152)))) (q (q (q (w 0x22cc45e88711156 0x162a24cc8b10b9e 0x2c9a26fc5610a1a 0xf02554c5bb07d6) (w 0x16425ddc5250a46 0x11c44bd4c359372 0x135421e83f0986f 0xffc29f8b7e87e3)) (q (w 0xe0c4e48b2e96ff 0x17e434d8a4b1652 0x15442f384410bb6 0x1f645ce45db9716) (w 0x27f23ecc8b70a9e 0x229c1c1835f0c42 0x1f642568a33048e 0x2e2c2ed85e3043e))) (q (q (w 0x22943bb88a916fe 0x27ec32b8659115e 0x1e943618a1912ea 0x22f42c787af0f46) (w 0x22ec23885fd0aa2 0x19c01480a88bb7 0xe8c14c80b9017a 0x22a40d48b311456)) (q (w 0x1104221856b0bc6 0x1d4461885210826 0x162c32b87af115e 0x176c28583f11012) (w 0x11c42a888bd116e 0x22c424c88b31176 0x176e5fc85468933 0x1f6645588b51845))))))) (q (q (q (q (q (q (w 0x2726057812b0345 0x2e52594c3830741 0x185c1f28b2f840a 0x58c2a54b318c26) (w 0x105451984ad17f3 0x15946124bcd979a 0xf045e688551456 0x1ddc5d0868d1152)) (q (w 0x195c32c88af114a 0x22ec23885e90fb2 0x2e8630088bd116e 0x2bca5e6c3830745) (w 0x142c1e184fb1756 0x184c2e285bb1757 0x1ea432b8a43115e 0x22ac45a85911846))) (q (q (w 0x22ec2f484710a16 0x18042cd88bd1742 0x126445988b11172 0xcd615e83349743) (w 0x22ec61585e90fb1 0x22e430088bd15fa 0x22cc45884991742 0xdd406e82e68933)) (q (w 0x3fc56947d986e2 0x22f433884989743 0x308e307869a8933 0x8ba612c6b90edd) (w 0x18ba615c6b30e22 0x100261cc80f0fc6 0x301429c83c902ae 0x264c563878d0f36)))) (q (q (q (w 0x124443888b51826 0x155c224850d0a1e 0x22f424c867b0cae 0x11c42c744019166) (w 0x25d43d18c2e8893 0x13442db866e980b 0xd442828507066e 0x2fdc0544c3b8236)) (q (w 0x28ac02680b7114e 0x9ac13889570706 0x185c34d81c904de 0x22a445d85e70bf2) (w 0x115c28a83e8987b 0xe8434d860d0252 0x2b545ac8b7d15ce 0x19ec0ae8383179a))) (q (q (w 0x1ebc4c287510f4e 0x1e944fd87a31396 0x4a62ab84710b1e 0x2fdc0a48a591465) (w 0x187c1bd8a2b0a72 0x229433d86950d36 0x30540cf4a598cb2 0x140c1e1895896fb)) (q (w 0x38a60ac4890a66 0x128c076811d05b6 0x229c2f182471466 0x30ec41b8c3d0252) (w 0x22dc1e084830976 0x1ea45218871116a 0x14a460587a513f6 0x54442a81490eee))))) (q (q (q (q (w 0x2df460a853707fe 0x17f44ba8659114a 0x19ec50c87af130a 0x163c3d189cb117a) (w 0x12642ab88bb08e2 0x22cc20088af1152 0x4a616d833881db 0x16e41238a33023a)) (q (w 0x29642f385df0bc6 0x5741de88a71772 0x305429b83ff01da 0x1964452877716fa) (w 0x28644e5897513f6 0x1ebc3d187a5130a 0x22a42fe84710b1e 0x14a420088af1176))) (q (q (w 0x12642ab88bd0cf6 0xc2432a40ed9166 0x128e5af86188803 0x11c42f4862315e1) (w 0x101430088bb148e 0x126433d8557158a 0x12ee2e288b9117a 0x1f4430e8a4d159d)) (q (w 0x11c42f4861315e2 0x19ec2e284bb1176 0x22e42028601117a 0x174a25dc4990aae) (w 0x2a2435486238c3a 0x284c4ac8773137e 0x11c42f485bb0786 0x19ec2ab84bb1176)))) (q (q (q (w 0x1014300859b117a 0x22cc24c80ed1172 0x12ee2478b7a81db 0x19ec509c8091175) (w 0x155c076850b117a 0xbcc0724a478932 0x3dc0a881350262 0x296607b819e8263)) (q (w 0x1b5c44583df0261 0x14355850913fa 0x122430f848f092e 0x14dc1e1802100a6) (w 0x27ec22e846115ce 0x1e943708a191396 0x22d42c587af0f46 0x155c33d88711156))) (q (q (w 0x22f432b88af0d4a 0x171c1f441318a16 0x1d6437e803f078e 0xe1411887150d62) (w 0x1a544fe83650be2 0x123c24b862b0a66 0x21c445588b50c3e 0xfe20384050cf6)) (q (w 0x14e21efc3831559 0x19ec01f83e982ba 0x20dc45b8c310846 0x22f432b88af0a42) (w 0x272c3d786c30f4e 0x162c3d289fb0f46 0x3b428584990aae 0x14242dc85de807f)))))) (q (q (q (q (q (w 0x1a5452c85e7066e 0x19ec244861f0a66 0x19644528657115e 0xb3c5b6440787fe) (w 0x2dcc19b833303d2 0x2da2247c247047a 0x123c2f183750bce 0x229c20385390292)) (q (w 0x19ec33588bb007e 0x1e8c4e587af130a 0x142c2c587a513f6 0x4c420288b907fe) (w 0x155c32c88a515fa 0x30c42118521106e 0x22dc45e8657115e 0xfe24c80ed148e))) (q (q (w 0x184c076cc350fb5 0xfe01f88b28263 0xfac55484fb10e5 0x1902203c96b0b3a) (w 0x11c458b448f8cca 0x172c45d87ab1766 0x126601f85570d3e 0x2562299ca5b0d31)) (q (w 0xf0c1ff85c79692 0x22ec238896b17be 0x126601f85570932 0x172c332cbcb17bd) (w 0x1e9e2558bd88daf 0x2f8c3d5c4b10c89 0x7cc5ef84191466 0x22942ce85bd164e)))) (q (q (q (w 0x1b5c3d388af0cb6 0xfc45984991162 0xfac1fb896a8933 0x11c42f48b248f4f) (w 0x11c42f48b66948f 0x21c445588bb0aae 0x1a94459803f0c36 0x142c24c88b90d3e)) (q (w 0x2564275853694b3 0x162c3d18a191396 0x2eda275c4710d3e 0x1e8c52dca191396) (w 0x1a7c45d84710b1e 0x2bc62ab88b9080a 0x139427087f312b1 0x2bc445788bb09d6))) (q (q (w 0x22e4202869f0aae 0x13ae24c88b314b2 0x1eec32683b10b91 0x95c37f86c70fce) (w 0x1a5434d820505f6 0x1e9452189fb0c2e 0x17a4523858b0f52 0x67a3f9c61b08e2)) (q (w 0x10e42a34a4781fa 0x142c3f94a598882 0x1a7c43888b51176 0x1a9424c88b9007e) (w 0x3dc2844af19166 0x5242858bab15ba 0x2bf62558afd0a96 0xf143aac75503a9))))) (q (q (q (q (w 0x2c5e2f48b87159e 0x1f1a592c1670325 0xffc567896f1372 0x142c45c88b30a8e) (w 0x2b3c61a87c696bf 0x28cc0b3854d07fe 0x12c431e833103e6 0x19ac554859516be)) (q (w 0x142c45c84710cce 0x2bf4457865b114a 0x2bc42a8856510aa 0x1a9424c84eb1162) (w 0x215645d803f1166 0x2a5451581671739 0x28644fd8b7f0d36 0x22a42c787a30f4a))) (q (q (w 0x154425584710bd2 0x10f41e04a2b973e 0x1a9451588ba95e3 0x1a6a515c8b90d3e) (w 0xffc1c185470aa2 0x165416e8acf114e 0x197c454863f0c86 0x27ec3e88a4d007e)) (q (w 0x17a423886130fa6 0x164257ec5c51176 0x2d7e1a888370a22 0x2e9a5b3cb710c81) (w 0xe0c34d83610aa2 0x2d9c15e82dd114e 0xffc5af865f1152 0x12941e08423162e)))) (q (q (q (w 0x26e44fd84df15fa 0x1f6c3e986c3149a 0x17a430987dd0fa2 0x17142e588bb08e2) (w 0x186c45588b5116e 0xb741b948b7807e 0xdec1c188a715fb 0x1ebc3a883a116ea)) (q (w 0xfc19d8b5f1152 0xccc0f98b9a962f 0x2c9c1e186390b82 0x10541db8b3d12b2) (w 0x151c565854b07fe 0x2cc259ec4711172 0x290c4ac84038806 0x200c28684e51432))) (q (q (w 0x154434a87f30ffa 0x21c445588b5167a 0x196c452869f0d4a 0x22e42f48471115e) (w 0x137c20147f38c8e 0x290c4dc895909e6 0x200c4028a190f0a 0x100e2f484710ffa)) (q (w 0xdec1c18a05114d 0x3dc51984030d2e 0x16ec19983c307a2 0x12c431b863b164e) (w 0x191c45487f30912 0x11c42f48b170cde 0x229445b88ab116a 0xfc51588af0cb6))))))))) (q (q (q (q (q (q (q (q (w 0x22ec352869f1172 0x126427588b110aa 0x155c50944039166 0x142c20188b30cea) (w 0x101e203803e8933 0x1e8c360881d12f1 0x19cc30089751326 0x12ac28e88731172)) (q (w 0x22c428584031166 0x22c2275c03f0932 0x11c45d146658cca 0x25d43e888bb0fe7) (w 0x304c33288b90ce6 0x100c45985c507ee 0x190a332c03f0932 0x101a40ec65105ae))) (q (q (w 0x2f2459744078cca 0x202426f86170ac6 0x1e8c23885e90fe6 0x1e343bc89750fa2) (w 0x137e30086731326 0x22bc20388b91176 0x22ac45a849909d6 0x22cc01f861b10e2)) (q (w 0x3012203c50b0806 0x22cc2ab86750806 0x30bc45944999826 0x13ae20189750f46) (w 0x25aa332c6d71161 0x1b5c45c48558786 0x25d43e888b30fe6 0x12644588c130806)))) (q (q (q (w 0x1b5e45d85c5007e 0x2f143b6850f0eb1 0x22d42e78855179e 0x137a439c61b1156) (w 0x21cc45c85e91662 0x21c445588b508e2 0x1de44ba87d10c36 0x158420189930f1a)) (q (w 0x2e7c45788b30ac6 0x22c460984eb0aa2 0x1b5c203803f0932 0x21cc2c48bc489bf) (w 0x22ea275c61b10aa 0x199445c44df89be 0x11c42e346658ce6 0xf0c54a83ff1176))) (q (q (w 0x12ac5e98503173a 0x10422e3c8b3173e 0x741d9848d184a 0x118c5e384f100ae) (w 0x1e8c50c878512b2 0xece238858b168a 0x2dd411e8a4b06e9 0xd4c1aa88a916da)) (q (w 0x2ca246c66f0676 0x18dc5c546d780fe 0xe745ba854d0a9e 0x1234323869d1152) (w 0x1d4452189fb0c2e 0x163c3d787a90f4a 0x256460f83ff0bde 0x14342878471116a))))) (q (q (q (q (w 0x21541d98511106e 0x22ac438861b1826 0x19dc45385c7115e 0x199445886731172) (w 0x22cc201849909be 0x11c45a4803f080e 0x2f7a1d9c8bb1166 0x22e44df895907fe)) (q (w 0x28643e88b30891b 0x12343c58bc509d6 0x186c45588b508e2 0x158c2b086871826) (w 0x15445cf88af10aa 0x19cc45c88b10766 0x101c24c84df0cca 0x22ec01f88b30806))) (q (q (w 0x18fc5b28640807f 0x100e2ce868c8767 0x922203c0070241 0x1b1c393448d84ca) (w 0x14445c842b38566 0x137e19d866e8933 0x53455844eb8c8e 0x15c430b45c78342)) (q (w 0x1c9e60c854c8ccb 0xb0632582c10c61 0x1e2e15582af0d75 0xb2a41bc10d0345) (w 0x1fa4326487185de 0x14d40cf48738eba 0x10dc54e453589ea 0x22ce60b864c914f)))) (q (q (q (w 0xbee17d84c510e5 0x141245ac16d15f5 0x2c1245bc4af023a 0xbec34a48b98942) (w 0x5ac2a742fb8d36 0x12bc28248bb8962 0x28ae17f82e29427 0x174a519c2e106f1)) (q (w 0x8b42ec4afb881a 0x2c5e2588bf8845b 0x1862597c4cd096d 0x124427a4b318ae2) (w 0x2d164d18372967b 0xcc24e8c9d106c5 0xfc4564b49857a 0x2d7e07e89ea807f))) (q (q (w 0x266a5b2c6c306c5 0x1752332c47f0cca 0x36c0db4b67843e 0x7c414a4b69806e) (w 0x2dc6388823296db 0x2dce46886011189 0xdd21efc55707bd 0x131c17a4b758482)) (q (w 0x5f41008259085e 0x15944b1425982fe 0xe3c2b28aac85eb 0x142c1e18a1c885f) (w 0x131e2bc85050a12 0x2f324b1c24306f1 0x17924dec557137a 0x17ec54b4a1d8b3a)))))) (q (q (q (q (q (w 0x2c465888bcc952f 0x2a4a5bdc677117d 0x1afc54b4a938ce6 0x5540ac86b896fb) (w 0xe8417b869896ff 0xa7c3594b878716 0x29c45e64b918536 0x2e6e1c1867714e3)) (q (w 0xa5a5a1c6831685 0x2e760f885c30bba 0x2e7e0ab815b0d6d 0x2e9e1be83430741) (w 0x2eae14d829f0385 0x2ece1ba82ff06f1 0x233c008800f10ed 0x23142fe88d2976f))) (q (q (w 0x2ede0058bb69773 0x2f1626b84cd0c7d 0xdd25e3c0a10529 0x16745e24bc98486) (w 0x2f2e26684b2978b 0xa5a5e9c7a312dd 0x151a535c29514d6 0x1a5a5ecc54d01be)) (q (w 0x16f25efc5911362 0x13345b14be383ca 0x178421c841c96c7 0x301650d8460883b) (w 0x2eda601c6771805 0xb841b94bb7919e 0x304e0b081949817 0x2d405c821515a1)))) (q (q (q (w 0x3ae0758c1295a3 0x2f410d83fb15c9 0x305623888c49827 0x2e365de859d1719) (w 0x2f1455483f70781 0x268c3d54c178b3a 0x19443204c1f90ee 0x7941484c2585ae)) (q (w 0xdd406e8370985f 0x2cf632b8b3c986b 0x30ee0a885810341 0x30f619b866b0a0d) (w 0x30fe1a08521108d 0x141a620c6470cdd 0xa12621c50316d2 0x8a44c747258e4a))) (q (q (w 0x13542a5498f952e 0xbfc1cd4c458782 0xe92624c267188f 0x3640dd49e393c6) (w 0x15342678af09897 0xc0c1714af18a9e 0x1912626c6450c7e 0xc0c3224c4f8956)) (q (w 0x298a628c4ab0c7e 0xb8c3224c5384a6 0x2fba628c4ab18a2 0x2aec6224c558482) (w 0xac45be8bcc988b 0x315e0f7833696fb 0x31660dc81b7052d 0x232a4f1c34113c5))))) (q (q (q (q (w 0xf4c2e14c3f987e 0x317622085f898b7 0x12362f2848d0bbd 0x164a62fc3cf0781) (w 0x178a2c9ca970ae2 0x1aca630c3ff0bce 0x1f843194c638e22 0x31964f982808c67)) (q (w 0x2d52633c2c70641 0x25fc1404b55854a 0x1d1c397832092ff 0x31ae13785f898d3) (w 0x31b601980350b85 0x142428283cf1889 0x31be1e78506988b 0x2d3425a84cf0a99))) (q (q (w 0x153c2208a6e98e3 0x190a639c5e30a9a 0xe141af4c7581b6 0x10e42f24c77857e) (w 0x23441244398bc2 0x11d430c4c798136 0x4c6238813098f7 0x164263ec09b147d)) (q (w 0x13d2602c471180a 0x219263fc10d0cb6 0x53c42f4c81871e 0x17f40984c8391b6) (w 0x23a40a7886c8263 0x321e07e8a30990b 0x3226464865b1241 0x1182645c10d13d5)))) (q (q (q (w 0xa944774c8d88e2 0x17846358374991f 0x2a2c3ad4c6b8872 0x324633b83831517) (w 0x1eb2649c09b11dd 0x32564a7800f0016 0x2394007800b10f5 0x6e40db8290992f)) (q (w 0x2e4a64cc00f0016 0x2e4e149829100ca 0x2e4a64bc011192d 0x4464c4c9b986a) (w 0x326e64d83749933 0x2c64ec01110fd 0x327e47c82350482 0x23e4005800f1939))) (q (q (w 0x3286070854e993b 0x1702651cbe507a9 0x170a652c3fb07de 0x16742de4ca78b3a) (w 0x32ae18283709953 0x32b6109820d0521 0x29aa657c3c30b85 0xdd2658c2970472)) (q (w 0x32aa659c235150a 0x8341474cab85fa 0x11fc48e4cb58426 0x28642304cb788e6) (w 0x1aec3db81d49973 0x32f6202845c9977 0x107a65fc40508c1 0x1e62660c54f1576))))))) (q (q (q (q (q (q (w 0x2e1629b83c3170a 0x218a661c1ed0671 0x2a52662c5570aca 0x17142de4cc780d2) (w 0x2dbe3238b6e9993 0x1752524ccc51491 0x37c3214ccb8b2a 0x2c8c0904ccd9816)) (q (w 0x31b45b64ccf8a0a 0x78e0f18bc699a3 0xa52669c59b0b79 0x153266ac031006e) (w 0x336620c8cd782ce 0x336e2f0806f0bbd 0x10266ec5ff0c31 0x121a00cc3e70032))) (q (q (w 0x932242c485076e 0x102126c29500ce 0x164423183e70036 0x5ba00dc473015e) (w 0x19e44ba404180da 0x337e202853a890f 0x260a670c1690a95 0x29ec1ef49838bd2)) (q (w 0xa0c029836287bf 0x180c340896d0e76 0x8a42ea4ce38452 0x339e2e685bc99cb) (w 0xcda674c6770d51 0x1b40ba4ceb8cd2 0xcc40508c4a82eb 0xe62676c295066e)))) (q (q (q (w 0x204a1cbc397039e 0x144448843998682 0x1f7c34b48139082 0x213c28889428fbf) (w 0x33c6033829099df 0xcdc19880d905d1 0x33c6678829499e7 0x84610b82110529)) (q (w 0xdcc1ba82411895 0x15442a58a4899eb 0x1c0400181de99ef 0x17243dc87bb0e12) (w 0x234a001c5a503fe 0x26c4624cf988fe 0x234a67ec8a519f7 0xfac2e04c15982a))) (q (q (w 0x3bc0a34cff87ee 0x267e301899e9a03 0x34024edc38113b5 0x149a681cbbb06a6) (w 0x2d8a682c3b7077a 0x136420044fd89fa 0x660fe80188803 0x2bda0fec5811685)) (q (w 0xe440754af78bfa 0x1fde00887f681d7 0x31fa5a1c67718ed 0x15f459e4b638b0a) (w 0x2cf608f8cc28afb 0x2d4a5d8c5811761 0x15fc5604b538b0e 0x30262fe8c089583))))) (q (q (q (q (w 0x267224cc65b0931 0x29ec01f499d8b02 0x20de2c2883698ef 0x323263fc57b1325) (w 0x15e40984c8d8bfa 0x31ee2fe8c7a8263 0x1fba661c68119c9 0xeac3bf47ef8aee)) (q (w 0x21ce2d488728eff 0x30125d0c5111741 0x74c6814c058bfa 0x1f162bf87c499cb) (w 0x228a562c67f1589 0x19dc61348a38b0e 0x27762d389dc984f 0x260a4dec5751379))) (q (q (w 0x161455849838bf6 0x263e301898e9563 0x6a3f8c5870fe1 0x1c053401b8af2) (w 0x19d45d840a5814a 0x12662bb8498814f 0x11222bbc5791919 0xb8466644498af2)) (q (w 0x32363018cc29763 0x30123f9c6010fe5 0x3462a4c058af2 0x1f1630087c498ab) (w 0x2b12404c5791011 0x17f44514ac58afe 0x260e33989829147 0x272243c657090d)))) (q (q (q (w 0x325a04ec6b10d9e 0x7b461446cf91ca 0x1c004816e992f 0x33362a8854a9987) (w 0x2bfe4b5859d15fd 0x340e40c847310bd 0x341e4308c271245 0x2a4a684c2ff0665)) (q (w 0x712685c7a513f6 0xb4c16f8c9d046e 0x34362f485d4846f 0x922687c06b1725) (w 0x9262f085df00de 0x24525e8cbd10b91 0xcc2688c82b08ea 0x10e42fc4d1383de))) (q (q (w 0x4462c4d158bc2 0x328e65185c29a2f 0x34662cd863d0a9d 0x5c268dc4050bb1) (w 0xc40514d1d81ae 0x48268fc29519e2 0xfec0264d2181ae 0x348e03280a287f7)) (q (w 0xcca692c0d706e5 0x12443174d278236 0x34a611a8c9a8c5f 0x6f24c4c989015d) (w 0x16ac005800f0022 0x34b616787f69a57 0x3c697c011036d 0x34ce26886549a63)))))) (q (q (q (q (q (w 0x17469ac2531855 0x34e604788c49a6f 0x134626984d10615 0x32860b58ca106e5) (w 0x179c2f48a0f11a1 0x34f61218c9a9a77 0x26c42244d3f91a2 0x350e255863e9a83)) (q (w 0x11226a2c4ab1645 0x3ec35c4d0b9a16 0x35260b4854c9a8f 0x2a5a6a5c4191699) (w 0x34b23e0ca930f82 0x35361bc83750726 0x178a6a7c0a1052d 0xb741b84d5187fe))) (q (q (w 0x2d5e6968b569aa7 0xb7460880370665 0x79c69683329aab 0x1e2c3af4d57806e) (w 0x14241f58a9c9ab3 0xf4c2e04d5b8a0a 0xcc01883369abb 0xb7416786549abf)) (q (w 0xde40328a849ac3 0x35960f682969ac7 0x17826b1cd6306e1 0xcc26b3cd1504d6) (w 0xffc2a74d69859e 0x35b608e83329ad7 0x34b2666c4891999 0x35be199833703d2)))) (q (q (q (w 0x1a626b8c1e91945 0x1ff45b7c53916de 0x19d44c989750f36 0x35d60b58b929ae7) (w 0x18c26bbc2c70645 0x34aa3efc6710fbe 0x34aa6bcccab195a 0x2a526bdc34b069e)) (q (w 0x68a6bec06b00de 0x2c0094d7f89de 0x36064a38011001e 0x6e26c1c2351869) (w 0x221a6c2c0110016 0x2464008800f0016 0x362616883309b0f 0x26746c5c14f10c5))) (q (q (w 0x10144974d8d8342 0x1a041b14d8f922a 0x362e0ae8d8a9b23 0x239a6c9c21f0521) (w 0x210a33cc67d0cf2 0x32f26cac10d01fa 0x54442c4cbd8c02 0x20ec07f88dc9b2f)) (q (w 0x20e407f88c69b33 0x32fc4624d959b2a 0x4464a4cbf91a2 0xa0c4e08460992b) (w 0x366e1ff85d69383 0x3112632cc650eb5 0xfdc28f4d9d8956 0x16cc28f43ed87da))))) (q (q (q (q (w 0xfb41e088a71136 0x12ac2a58abb152a 0xfde04d897287db 0x161c4d649738892) (w 0xc960868324935b 0xa14140805518a5 0x36860a78a469b3f 0x354a6d1c66315dd)) (q (w 0x87c1404da5847a 0x36a615283a29b4f 0xc9a6d5c3410741 0x17c434b4dad858a) (w 0x19043db86470d76 0x8c22ccc5950b32 0x36be1af836100b2 0x36c616f8c750665))) (q (q (w 0x17e263acc4b18e9 0x7fc2e44db3888a 0x45408c81b89b6b 0x36e604d89149b6f) (w 0x36ee302809b1479 0x29ec6dec09b0345 0x37063ca80a69b7f 0x25026e1c0930d6d)) (q (w 0x36ba6e2c93f0bf6 0x1824155869714e6 0x371e1c186a10bf6 0x372632c865b1259) (w 0x255e548895711f9 0x2a4630286031235 0xae2646c5e91919 0x85605c80b5042a)))) (q (q (q (w 0xae61a983551b0d 0x14126e5c2dd0c85 0x373e0708dcd81b2 0x274634189d10a75) (w 0x2c4a6e8c5610eb9 0x359c64d4b138716 0xdec1c188dd0486 0x26d45838b569ba7)) (q (w 0x249c2f08cdb047a 0x11dc6034b079482 0x359c1378c9a96af 0x301e12185e11a2a) (w 0x1faa6b3c21f1b35 0x1afc1d24d9b8f16 0xb843d54dd58c2a 0x376657b89109baf))) (q (q (w 0x2c526edc0550465 0x25d43fe8c239846 0x377e3a38bcc9bbb 0x37862b185610ebd) (w 0x1d3452187f31221 0xbdc6cd864c9bc7 0x163c34b85611b37 0x1f6c3e989b913f6)) (q (w 0x11c448847db8c26 0x24941d087db1bcb 0x378c2f486731112 0x379e10f8d148fb7) (w 0x36bc1af8de9849e 0x37b620c85e49bd7 0x376e1408ddb0509 0x24ac6f7c5fd1221)))))))) (q (q (q (q (q (q (q (w 0x37462b18dd09be3 0x29ec3a38df112e9 0x37ce5e68df18cee 0x37d639582390bc1) (w 0x1a5c0fb8df78bce 0xafc32386510b32 0x18a449687050c82 0x24944958deb057a)) (q (w 0x1d9c49485951112 0x19dc2cb87b70e32 0x1d244fd87470e76 0x29dc1af4599915e) (w 0x19dc2ca86290c3a 0x1d244fd87470e76 0x87c0e78d148c53 0xaf4070835f05c6))) (q (q (w 0x178253bc6410c7e 0x16f42f381d71b4e 0x29dc323865f0d2e 0x1a9433b8705061a) (w 0x27ec2cc8629125a 0x1d1c3a4896d0e76 0x165c3b389290b2a 0xe0c6f98bcd11ba)) (q (w 0x1654603462991ba 0x24aa6f5c6291252 0x1d1c53d89750bfe 0x17226f9cdeb115e) (w 0x171423d81f503ee 0x1a1457786150c2e 0x1caa342c6a10c8e 0x376c11e81d719ce)))) (q (q (q (w 0x16542f385f10bc2 0x165c3db87191252 0x37426fcc92b06b2 0x1a746fdc61708f6) (w 0x309449586851bf2 0x1ed42ca89251206 0x25b42cb87530f72 0x290c3a489fb0e8e)) (q (w 0x24b435088af0e9a 0x248c6f58df30ce2 0x2bf446346858c52 0x24b449081d902d2) (w 0x1a8433886751bb6 0x22bc43086bb1be6 0x374c1c5838f071a 0x1d1c4b6868506f6))) (q (q (w 0x24a42ca8889124a 0xd642cb87b70e32 0x45c19b46858c52 0x29044da875383e6) (w 0xcfc1a288c71086 0xe3443086bb17ee 0xe8c1bd838b071e 0x222449283a50676)) (q (w 0xd2c1678b4e8f73 0x1a5c2f88df91bb6 0x1c6432c861d118e 0x1a941ac85970f6e) (w 0x301c457892b0d3e 0x1a6a5a7c5951252 0x24b46128df91bf6 0x24ac60388af169e))))) (q (q (q (q (w 0x24a42ca89251206 0x1a7c35285970f6a 0x37e43348d68969f 0x7646ea85bd118e) (w 0x376c0fd81ff03ae 0xe2c1c688af0d76 0x1a945a7892b180e 0x1a144b689fb1486)) (q (w 0x1ee43a387490e9a 0x2494491862906b2 0x1c6449485951112 0x22ba314c5970f6e) (w 0x1a164958c07054a 0x16546f88b4f91ba 0x36ba6b4c6291252 0xbdc1778dc71632))) (q (q (w 0xa94155878b0742 0x22244928a7b1256 0x2c661c186770e32 0x35a431485970f6e) (w 0x18a44948595169e 0x1664152892a969f 0x16665a786290706 0x7bc6b4c61b19e5)) (q (w 0xcec19e88c70e0a 0x1e2c45782ed0742 0x2224492892b054a 0x23741c185991b8f) (w 0x1d9c3148b4f0d0a 0x165449485970f6e 0x24ac2fd89748b33 0x1ed40ea462994f6)))) (q (q (q (w 0x19cc31487468d0b 0x18a46ef4b4f8b32 0x37c62cc8deb8ce6 0x11ec4c183e512f5) (w 0xe8417b878b1bc2 0x248c3fe8a930d2e 0x2494481862914f6 0x17a42fd86731112)) (q (w 0x16644958df11be7 0x37c646e8383169e 0x37e64958df30745 0x7bc66a8cf11369) (w 0x37e42cc4dfb98ae 0x81c5e84dfd969e 0xe9454b861508f6 0x17a42fd8889124a))) (q (q (w 0x380622489109bff 0x15442ab8d491241 0x87c2eb83ff1c02 0xa6415288af1936) (w 0x17a43548a831bfe 0x24ac3d187d10bf6 0x19cc3148a7b1246 0xa0c00f81de9c07)) (q (w 0xb541b94e058502 0x380c4304e0782c2 0xdec1c5838f071a 0x16645a78df11bfa) (w 0x187423d8754969f 0x1a5c54b85630ac2 0x1d344fd8a431526 0x249448183a30e92)))))) (q (q (q (q (q (w 0x16642f48b4f0ce6 0x18741f287549be3 0x1a5c2c885630ac2 0x27ec4dc86111526) (w 0x240c3a4874f1bc6 0x17a43538673124a 0x187417b8cba8eab 0x184c1f285909bc7)) (q (w 0x37f635386a508f6 0x37f46f087011b8d 0x26e470085630ac2 0x1a5c40188051486) (w 0xabc3aa83a11bc6 0x240c4918df10556 0x2d3c3398889124a 0xe0c2cc892b0bd2))) (q (q (w 0x379454b4dc791ba 0x380e491874d1486 0x24b419f8aef118d 0x2494323861d1bc6) (w 0xdd26f1c5951112 0x24840b4854d1ace 0x378c34a85510aae 0x1f443e98a4d13f6)) (q (w 0x218470183a51bfe 0xdec1c5838f071a 0x1a9433989231be2 0x24ac3e9c5e9169e) (w 0x37626b3cdc70b32 0x37f46e887bd0b92 0x201452189b91c02 0xe846f186971006)))) (q (q (q (w 0x19cc49289030eaa 0xabc15585990bd2 0x2d3c6e38d671246 0x19a419847559256) (w 0x1e7c0f78dd99a5a 0x75432c88c71672 0x326c3c582350f6e 0xa643aa837b0716)) (q (w 0x222449389251ace 0x371c4958b4f0b2a 0x371c3e985988eab 0x24ac3aa88af054a) (w 0x1d5601181dc8b33 0x1f4e1408de91bb5 0x328a2ccc59911e1 0x33ac5a7c5c30072))) (q (q (w 0x29b26b3c79f03de 0x155c2b1856108e2 0x358e1208d6294db 0x16f42f381e51be9) (w 0x191c32f86510d2e 0x37bc6018dc914ee 0x1d1c3a4873b13f6 0x374c46e83a30cee)) (q (w 0x371e53d88c7180e 0x2a4c54b8dfd14d9 0x290c4dc805d14db 0x1d3c56785d513f6) (w 0x2f3452687490e9a 0x240c1c18ddf1bd6 0x19cc4918599124a 0x34da6e9c5e90bf6))))) (q (q (q (q (w 0x2b3c2ea833f067a 0x1d1c54183a50746 0x222449289750d52 0x17a42fd86730b32) (w 0x290c4dc8a6c9bbf 0x1d243a6874f13f6 0x16f2536c5e90746 0x37544d185c503e2)) (q (w 0x34d4430833f02ca 0xe2c1c7837506e2 0x17410f8a6d06f6 0x24944818acf0baa) (w 0x19cc13985991112 0x372446e85e90bf6 0x37561c68bd09a6b 0x37f430a833f067a))) (q (q (w 0x26e43e883a50746 0x1f243e38a4d0ea2 0x17ec44489251a6a 0x24a46e98ddf0bd2) (w 0x9cc53d89231b8e 0x5844da4d35918e 0x359c69a4dc786e6 0x18c44964d3591e2)) (q (w 0xcc460882bd1acf 0xe8c0eb833b0d1e 0x1f843a38281074a 0x1aa458089750e42) (w 0x29ec60188dd0b32 0x35546b8872a9bbf 0x19c44968c251b46 0x178410f823d1bbe)))) (q (q (q (w 0x300c46e88af0bce 0x144c4bc4d7194f6 0x1ce46e8875d068e 0xe2c1c686c70386) (w 0xe8c1f18477040e 0x1d1c30a8617074a 0x240c35489751486 0x248c53d8889124a)) (q (w 0x304445a8b68868f 0x248455f8da3131a 0xd1c3388675125a 0x17fc60188dd1ae2) (w 0x1ce61868a7b115e 0xe0c534809b1221 0x26360eb8cc8916b 0xa044c68de50c31))) (q (q (w 0x1d1c3a6896d1486 0x179c2f0821f0bfe 0xc344b68e04931b 0x145428989dc9993) (w 0x1c2466487a30b1a 0x2c1c42183450d66 0xe8c19d838b0d26 0x22d446e898d074a)) (q (w 0x179c2f885e1043e 0x17fc44489251206 0x210e4918a7b115e 0x290c45acde50c2d) (w 0x2482583c5ff0e9a 0xffc0a4816915ce 0x35c649185e518d6 0x7ec35987091991))))))) (q (q (q (q (q (q (w 0x272c6b8821f0502 0x377e444892512da 0x1d7434a84c50b19 0x81c23b81c31ba2) (w 0x1ff46fe86150c2e 0x21846ef87a30fa2 0xe2c1c7838d11ba 0x2c1c1d283a3179a)) (q (w 0x248c39c869f1086 0x2224492890314f6 0x34d447888af0bfe 0x22d43438e008e73) (w 0x1d343a78a431372 0x210e45785ff0746 0x29ec45785ff144d 0xe92421c9231086))) (q (q (w 0x87c1408317131a 0x248c2ff85e70bc2 0x369c68a48b592da 0x7d42de81c903ae) (w 0x17145ae8614931b 0x17fc4b688b5131a 0x299c4638843115e 0x1cac2e6898c9087)) (q (w 0x19c411e892d184a 0x25b44e589751ae2 0x359a45aca7b115e 0x1854395868f184a) (w 0x8f44c685c50b9a 0x1f843e98d71061e 0x1d6c58089f3143e 0x1f4453d88c70b32)))) (q (q (q (w 0x17fc49488dd116a 0xf8c2e44a67915e 0x1a24583c6150c2e 0x1b1c38887bb14ce) (w 0x1f441d2833f0d66 0x222449288b50e8e 0xe2c46388af0bfe 0x21841c188dd071a)) (q (w 0x22d64948843071e 0x35c42e6823d0e55 0x22bc4b689cb131a 0x299e0b08372931b) (w 0x16f401d89a31b8d 0x8f439585cd0b76 0x1f4c38e8a1f1ae2 0xcfc18b86b30e22))) (q (q (w 0x30944c68747074a 0x21845fb88b51b92 0xe0c1c7838d11ba 0x2494421837b0716) (w 0x24a445785ff1112 0x23c44948739118e 0xd1c478471d9a6a 0x19cc69a88af0bfe)) (q (w 0xd1e186871d0bd2 0x5a449084051221 0xdec1c7837510c2 0x1f4e10f873994da) (w 0x240c56785d500ba 0x17a43398599124a 0x210e4918dd311ba 0x37f4103838b1ba9))))) (q (q (q (q (w 0x1f441d283a30c2a 0x1f1c52687511372 0x249449188430f92 0xd1c2f485ff1112) (w 0x1c7469a88af11e2 0x20342628978868f 0x11ec0e18dd10eba 0xcfc19e838d08ee)) (q (w 0x1f441d28df9152e 0x18a453d89230e8e 0x19cc44489251206 0x22bc2ff88f10bd2) (w 0xd1c463871d1a6a 0x1743e988dc901b 0x240c5678c8d0baa 0x19cc2ff8599124a))) (q (q (w 0xe341d147d38bd2 0x1f441d2833d1bfe 0x1f4c3e48a4d0ea2 0xd1c463880d1246) (w 0x34d445788f10e3a 0x1acc3848e04868f 0x1f4e53d89748e3b 0x1a1c2c7480d8cee)) (q (w 0x26e43a68a430c2e 0x5a443048438e9e 0xe8c1bd838f06ea 0x19d44908de51086) (w 0x90c53d892312ea 0x37bc478880d11ba 0x1f4a406c929115e 0x167449648438bfe)))) (q (q (q (w 0x20341a388430ce2 0x3dc097480d9252 0x81c104833901ca 0x145c15e82c30592) (w 0x1b643c88daf0b92 0x378438087170f7a 0xf942b285611ba2 0x16442c785ef0be2)) (q (w 0x1b7c1c184a30c2e 0x26e43a68a430e96 0x3762072cbcd0e9e 0x283c399826b0b9a) (w 0x15dc23183ff0786 0x262c1488911010e 0x379407288dd0486 0x240c49681ef1246))) (q (q (w 0x286439d8927124a 0x1a9c34f86a51252 0x396494859d115e 0x2442097c59d1b91) (w 0x1d84113841108aa 0x1d6444582810eda 0x17bc1f285610006 0x128c30b85910b1e)) (q (w 0x25b44928903137a 0x26e43a68a431432 0x37944918bcd0e9e 0x231c07286a70d4a) (w 0x1b66494812f1246 0x374400187171bb5 0x17bc2f883e50ac2 0x337430b85910b1e)))))) (q (q (q (q (q (w 0x1d343a78a431372 0x24441ed8bce8ec3 0x155c2b18de11087 0x249448185910b1e) (w 0x411945918ede 0x1c246ed8cc903be 0x81c37e86b30e2a 0x16443d48a4319ba)) (q (w 0xe8c1d2838b071a 0x249448187610f72 0x24a450c896d1112 0x379446e8923118e) (w 0x1a9c35289230db2 0x24a409788c701ca 0x3961a388f1101a 0x1b6607286730c51))) (q (q (w 0x23723b0c4b11501 0x1ce4491480d9ba6 0x17a42ea821f00ba 0x16644928903159e) (w 0x1b64406869f0bf6 0x1764788a4d01ca 0x1743a38bcd11e1 0x25e425e8c3881cb)) (q (w 0x11ec3af8de10c92 0x1ee44df859108ee 0x240c53d89230d52 0x19c44948599124a) (w 0xd1c478859d125a 0x237402e87a30e8e 0x3964948def01ca 0x379430b86930b1d)))) (q (q (q (w 0x1a9435389230746 0x1e8c3a388f101ca 0x37fa072c05d0fa2 0x248c1d1838b071a) (w 0x17407287d10e8e 0x210c4bd405d91e2 0x2c643af876f1bca 0x1d442ab85630ac2)) (q (w 0x33a43ad8ddd137e 0x249448186770706 0x23c402e892314f6 0x15446ee40e59bde) (w 0x24b407086711502 0x24846ba8a3306f2 0x26d44888471167e 0xa4c1bd8033013e))) (q (q (w 0x23741218c9b0522 0x29ec4918def01ca 0x209c15288af0532 0x24a4478805d0562) (w 0xa5405089b481cb 0x914149434799e2 0xf5236cca790b23 0xa545f285c318da)) (q (w 0x19446fb86968e73 0x231c6e48a770c8e 0x1a7c39c81e503de 0x27ec3a3873b06b2) (w 0x35ec5a447b98e92 0xa4410f823906be 0x1ee409788c703de 0x1ee634f87470e76))))) (q (q (w 0x15944908b1710c1 0x163a406c5510aae 0x2034421c69b0c1e 0x1d0439d89b90ffa) (w 0xcf437e87151b5e 0x26d44638dc90626 0x1b6439c81f103de 0xaac14c8889124a)) (w 0x1a9c34f8929055e 0xe0c15288af1246 0xdb3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,3874194599633979097127),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,1053922586415644778),(12,1188999232510689289),(13,3925385817382702731896105212894076246614482958),(19,127242025229758921382625287),(31,11677712430),(32,914332989407846546),(46,117655328178224),(78,1582191371073917348503010435743750),(82,11678122127),(83,190221619183645),(104,544757697290793403921059741836),(114,963835199027494998),(117,8117409665079062012051),(118,1661881595122614352),(148,842273746773524627),(151,1058470721364090935),(152,4169450606599229603919),(186,981896331680506002),(205,12470512451469747757074),(219,91819019944070),(220,94018043199622),(221,98416089710726),(222,124804368777350),(225,14905419600110310195234),(226,95117554827398),(227,99515601338502),(234,23757471843),(238,1324083581899038726),(239,1324087979945549830),(241,792729753027223687),(250,1044959370579132584),(254,1558296054712582203),(264,128104850071694),(266,62870562861605474578579596),(274,145657470096019569166547312004427082432546),(278,896305464738879200474060775435),(279,10994520702001000833034),(280,10994736874783114616842),(281,10994736881380184383498),(283,601694174053664785228046057536),(292,8707921672960638042284),(293,1053937981860438154),(294,70729023428980979902275750),(300,25942769225122153660684405521167855167062856146970),(345,2271877479334687806636249575604240),(348,101716369547342),(352,111830139851395168316350517),(357,282280554095039643588122443794),(358,11289920815357093109778),(369,837769598330101906),(370,1089973376620331187),(371,1089971177462849682),(372,1089973376486105234),(373,1089973376620322962),(378,3579091737047499997213),(381,63140804536038123110682049433687359554),(402,11437512798288466075686),(410,828762947891413043),(419,64684025391517810662973526),(430,7342534367140935344304050072412187),(459,12685099164),(460,302093036956018488954933608473),(463,1441187618846343216),(473,9003105606939157643476),(474,14794739153262386675778),(485,1468216364308684806),(486,1468220762355195910),(495,3579078226248617910320),(500,104576584825608357357961275),(502,8966167083895043580058),(504,125359158403281),(507,1589822350810275862),(509,1049431082355728518),(512,134706416558269),(513,133606435119305),(515,819738705199775883),(518,12175256455500821782538),(519,12175328513094859710474),(520,12175328519691929477130),(526,8670987648019666911370),(535,3579091737047499931677),(540,129207784546474),(548,1585329197751697487),(554,6775131977774200404179329579827272),(578,1712272),(579,15237528579321558188119),(581,2028466291749516060052333485178886),(582,8670987639222433071242),(583,8966135552647921811606),(588,12618009843415447429145),(589,12470512451469814947858),(590,12470512453668838203410),(593,34156213156227836361007152),(605,2332724719933924086383570313297926),(611,532377691032761957641855033358),(616,7859263338288086687922),(623,134155989614649),(629,127557845295161),(638,119861331779735),(653,1026940026482163865),(655,1094495120471548102),(665,4501528022123803017272),(666,6937292223330165330646843473453078),(691,2028478672963555933725056765018140),(695,14832844956),(696,3023201),(699,12322934001327489499150),(702,12618090910408166268950),(712,1058442681200525451),(713,34156102444244795325546544),(715,23757406307),(716,14362107990),(717,16242262243),(719,157236001693722),(739,1012721393799923246164617699342),(740,197919140020264),(749,8929215044004330766538),(761,13429734148749316948012),(763,15906717868),(764,15906472108),(785,7342534369861350515878883870203978),(788,15237974442282475937878),(791,916112505662633731795905634391),(793,126035018231867612016033842),(806,1675403390463148084),(810,134706416484532),(814,1751965683640090678),(818,279807698323468965197577060369),(828,128655343706227),(834,27112915043),(838,15168364745),(849,4538295406734017249302),(852,1909593320134131806),(853,14351864145614343323654),(854,124826092376219787239112746),(855,14499438098204019736582),(856,14647012050793696149510),(857,14315123789751604543522),(858,2312442300355490579888528234397714),(859,14942159955973048975366),(860,15089733908562725388294),(861,15089887040847405711394),(862,3449143),(863,3023169),(864,3514655),(865,3547451),(866,279806791112572900514021892156),(867,14499591230488700059682),(869,3350793),(871,837768498281513018),(872,3481873),(873,3514641),(874,3547409),(875,53199119357155448965939336),(876,37555031611242940282424981797338554417),(879,3449113),(880,3547417),(882,3318043),(883,3350811),(885,3416349),(886,3514653),(887,3547421),(888,3023135),(892,247605237042488134778759692312),(893,1292600171184373854),(894,14647165183078376472610),(895,14794739135668052885538),(896,14499591248083033849922),(897,1801505279541166134),(898,1765476482522202166),(899,56826413437437686706446470),(900,3186983),(903,3350823),(904,3186987),(905,3219755),(908,3350827),(909,15237506027234533883918),(910,411079378153810380064225570703699037454370),(911,11474370235647693996046),(912,3481903),(914,279807698175818426122716364814),(915,8412701696994047139994),(916,166582320054286),(917,963869287847886934),(918,11326598117525976858630),(919,3383607),(921,127556637876399),(923,3547447),(924,1017931175342497958),(925,3383611),(926,2810171),(929,5234991163),(930,80273610948675),(936,3547457),(937,101167351931015),(938,1324083581899038743),(939,1837534076560130102),(940,14647165200672710262850),(941,1945622117153095774),(942,14942313105852063088706),(943,15052993570294320398402),(944,1094495670428459155),(947,3219811),(948,3187019),(949,3219787),(952,3023183),(955,118761685704839),(956,3514703),(959,282280555275775397087943393298),(962,3383639),(963,128452869835063674763034666),(964,3449175),(965,123616834470152191827386402),(966,3514711),(969,2842945),(970,2842911),(971,15827743316089871466576),(973,3514715),(975,127558516924591),(976,80273610948709),(979,133606435135689),(981,1094498968963268755),(982,1089951383434608754),(984,80273610948720),(985,702641815480746012),(988,6511235379274675726308238363689019),(992,4169446096401391386672),(993,2973999),(994,302089711967283698051882541098),(997,14610325769466728251436),(999,292766415130607658),(1001,227057339383918),(1003,916112505662629218849355423799),(1004,8929070911221921120426),(1005,2386334923779669394552603599980367626489004081),(1007,35667591841229998622474290),(1008,3416435),(1009,3449203),(1014,4501500998328492015671),(1015,3579060207452397428761),(1016,2474746158743592880148411153203270),(1017,13577312603838975057999),(1018,837771247530205330),(1019,1026919683100868776),(1020,1441187618846343197),(1021,1053937981860438171),(1023,1715924790651093080),(1024,8633918497494601515146),(1028,36876591438807675664269391),(1029,3383667),(1030,8966081470963714334806),(1031,1891578921624649822),(1032,1053958323832209555),(1033,963853889651286094),(1034,302093037066771034083590537264),(1038,133604757168309),(1051,157236001693710),(1057,7708187196051698568121179735294001),(1065,34156213174242234870497328),(1066,133606435258439),(1080,282280554205729115229634494482),(1081,35365286459720864111280180),(1083,819735405792378934),(1085,837749804301860922),(1087,80273610948672),(1089,101167351906343),(1091,80273610948686),(1093,14315123807345938333762),(1095,981864992377716826),(1097,80273610948704),(1099,1288079527045947421),(1101,133605831188693),(1103,133605831123122),(1105,508950193568432145),(1107,1026942225639629000),(1113,289712427268365146958739079202),(1115,1094493471136735379),(1116,133605831139541),(1117,1094495119531794579),(1195,95667175694383),(1196,12322934001327489499206),(1197,11142328842871013457937),(1198,3383583),(1199,2629919),(1200,176477924704278),(1201,1058448728716075162),(1202,157784281120816),(1203,91583030719784142437285902),(1204,102261024579611),(1205,133606435258566),(1206,3383599),(1207,193520556769360),(1208,2892063),(1209,34155733495852521648152598),(1210,1860053724233056350),(1211,302086689505160708889672040522),(1212,36876591425296876916408408),(1213,36876591425296876916375632),(1214,100617260703894),(1215,11843305117671976419366),(1216,12359827496623411953712),(1217,4353940566984199225424),(1218,3547423),(1219,238050575859726),(1220,13614057440757258764296),(1221,1058448728514674830),(1223,34156102367665457033764878),(1224,1441214007528063023),(1225,1927607718643613790),(1226,2482463),(1227,702623118883528763),(1228,101167351095319),(1229,12987016787982040104977),(1230,157236270161934),(1231,11142315338119512449038),(1232,127556637810823),(1233,1094477525801844870),(1234,1288082823433101326),(1235,837771247731761298),(1236,2629947),(1237,11843359167465380003882),(1238,4058639521273291685902),(1239,3468280652821745025038),(1240,3121505),(1241,1715924790651093072),(1242,963850593868234838),(1243,102816753819802),(1244,3514721),(1245,2892097),(1246,3579078221850571399216),(1247,3481935),(1248,2231297813310500709274872139038734),(1249,3121439),(1250,1292586425678266448),(1251,3121473),(1252,5801442614438789629821725043728398),(1253,3383643),(1254,2892123),(1255,119859250683962),(1256,232760536037143348928926007322),(1257,3416379),(1258,2580767),(1259,707150362641645626),(1260,3121499),(1261,240188780772685950386870550557),(1262,279807395206457740615961870370),(1263,11843305117671976386574),(1264,2629943),(1265,35665710003085513230327830),(1266,11585361489697134043162),(1267,2810167),(1268,2810143),(1269,35666779918749237107671054),(1270,1855550123934449724),(1271,10588962553305237864470),(1272,117659958960192),(1273,3547439),(1274,792729753295634571),(1275,100617260753046),(1276,2892119),(1277,3416445),(1278,1711431637793472572),(1279,909376),(1280,133606032556210),(1281,16309330098),(1282,103366643826827),(1283,194068164870192),(1284,986407080079573139),(1285,824241204979908742),(1286,1058448728581857446),(1287,1062978718233223343),(1288,133055269232704),(1289,1094493471136465043),(1290,133606502391978),(1291,33247858386374253621854222),(1292,3383631),(1293,2892111),(1294,133606435012778),(1295,3416411),(1296,133606435078322),(1297,2744607),(1298,100617059385486),(1299,36876591425295225702547504),(1300,8929061886975671803965),(1301,851282596369686674),(1302,1053928081825734717),(1303,11677851712),(1304,3468280650622721769486),(1305,1094477525197996179),(1306,66196252509633430609363084),(1307,119857237196827),(1308,16309330130),(1309,842269899086741643),(1310,33248928243486782887477262),(1311,4501537039220608253966),(1312,842274297670213779),(1313,3481969),(1314,15704899695),(1315,1288081174165667865),(1316,14631010397),(1317,129206173802669),(1318,3383659),(1319,1441187618644942865),(1320,33247858368359855112372238),(1321,3039547),(1322,3023211),(1323,2974017),(1324,130306826453197),(1325,562182363670296690680491524056165521154122),(1326,3121515),(1327,36874635845224189064003610),(1328,2028448957264014187361744988487686),(1329,2028404384168011861222355525255174),(1330,2170465435547780508135207559380998),(1331,846779546229514387),(1332,33247858386374253621886990),(1333,8633913992245169733770),(1334,161993184170272615463075325368711321616394),(1335,121510196510876),(1336,36874635845224188527067162),(1337,3121467),(1338,129207784136843),(1340,129207784038539),(1341,95),(1342,96218408665131),(1343,37176867300126197023129622),(1344,990912328639144083),(1345,3481963),(1346,103915594293390),(1347,94905178363249321801343002),(1348,3416427),(1349,302093036956018486206422990890),(1350,7416487435123968778406),(1351,95667175825457),(1352,15704383535),(1353,1711429987989159996),(1354,1094495120404332698),(1355,1657386792460615728),(1356,85766202433595),(1357,118211594215559),(1358,1026942225639637192),(1359,99517681959056),(1360,279807698323392378712392810510),(1361,16616688732438838669006218255830958086),(1362,1094477526070509718),(1363,1094477526070542490),(1364,127558517203158),(1365,119311374540934),(1366,29319919527920163474604080),(1367,1094495120471548054),(1368,123623216985055448723996682),(1369,1094498968963555482),(1370,12987061823978179584025),(1371,8154384215269987958920),(1372,3579091739248066510870),(1373,120410617782426),(1374,157236001456153),(1375,1094498968359362743),(1376,1558304301049831453),(1377,302093036956018503800756781082),(1378,4353913537139225280591),(1379,4353927050686886461514),(1380,10588980570453130428442),(1381,1053963273782313164),(1382,175926222979101),(1383,1630365194696540234),(1384,62871485144761566481203340),(1385,35666890743346461640540182),(1386,157236270161942),(1387,12987043809579670102039),(1388,8412526041763226640530),(1389,134702725243050),(1390,436897547735482390),(1391,118211594346631),(1392,1288081174434127894),(1393,68916704768357243251392650),(1394,515043509127709532471063355532),(1395,1558298803491651610),(1396,11437512798288466075698),(1397,36875816580977688884953114),(1398,262466865186225991416331452422),(1399,1099011914909311159),(1400,8412701700842472407194),(1401,33249039104113354933354566),(1402,102815746965565),(1403,13577312604388730871887),(1404,61057026490673648194666635),(1405,492783700431071373973815463213487700410378),(1406,1094478076094898330),(1407,1094503917638303944),(1408,1873564523115167838),(1409,36876591425296876916375581),(1410,133605831123154),(1411,111234457569246193230676008),(1412,531485235679551576),(1413,1855550124471451708),(1414,133606435102930),(1415,9039999095634050605222),(1416,36876222409333014964690992),(1417,15089887047995372142626),(1418,36876591425296876916408400),(1419,1094495670428213395),(1421,302093036956018485656063131674),(1422,194070110748694),(1423,1062978719844090060),(1424,302093036956018484007131299862),(1425,118761685926023),(1426,66499000473371151367766155),(1427,127558517178568),(1428,175926223003704),(1429,3579091739247529639950),(1430,111225344864161881580494896),(1431,1089990971155439762),(1432,13023910283276955811888),(1433,824256049930616982),(1434,127558516924585),(1435,950360688727310483),(1436,15168102569),(1437,133605830877365),(1438,968374537145409671),(1439,531485235679551568),(1440,133604757135541),(1441,1414162722278776874),(1442,8965964399367460831366),(1443,133604757119154),(1445,272376128562311576244175061009),(1446,986403780672577675),(1447,124259176595607),(1448,302093036956018486206422990874),(1449,157235464585233),(1450,11806425149669825175577),(1451,13577312605488242499661),(1452,1288082825849298958),(1453,16617114724944771795730637837180223498),(1455,35666779918749237107695630),(1456,15680241429891399680048),(1457,1540279456911474743),(1458,15975429839976319500314),(1459,109414096011096783904923746),(1460,116009685147786),(1461,8966104026352293486731),(1462,96768768458887),(1463,63145348115199028233994128645255823386),(1464,14352044302795322777610),(1465,128655075172406),(1466,846779546028163211),(1467,118211594076295),(1468,4501537039220608286742),(1469,102266796204086),(1470,4169446089803314978833),(1471,15089733922307694616582),(1472,238048629981240),(1473,36875705900513246224531478),(1474,33067021121496649636429308666470547470),(1475,14020966714976401629237),(1476,114852454386908296980693043),(1477,129207784677578),(1478,133606435029194),(1479,118761685827607),(1480,117269494144196338226946082),(1481,792729753094414482),(1482,31737992492042912719716392),(1483,2271899778577775247328590166507564),(1484,2271899778577775247328590166507581),(1485,292766414593671194),(1486,8670884054231241834631),(1487,14942272563556993163270),(1488,4353868498393434210329),(1489,13577312605488443883600),(1490,193140409413007300944476585990),(1491,1441187618846318617),(1492,120960976511003),(1493,122105197422654854925770786),(1494,118761684885527),(1495,34156213156227836360982576),(1496,1099011912359174291),(1497,102816485294234),(1498,14020074998953057017948),(1499,819754099772031030),(1500,12214722614),(1501,125358889861273),(1502,133606502392010),(1503,972895730301067417),(1504,100949364644907249755070534),(1505,556757449782777159774275282973507859963922),(1506,133606435135701),(1507,792729752825897095),(1508,1058449279075868826),(1509,981904030141407378),(1510,175926223003696),(1511,55501962291568291390370549320192196678),(1512,31737992437986521172475938),(1513,226505905602640),(1514,36876517579772137520693308),(1515,1445708813008863320),(1516,120960977551507),(1517,1058466873409495179),(1518,1819479540909793286),(1519,302092432419335232089523617852),(1520,124258304319623),(1521,127558516859049),(1522,15168250022),(1523,163421989308510949497330810886),(1524,1585320401457315869),(1525,1094504467595501786),(1526,118761685434503),(1527,8929066404872709161106),(1528,3579091739247529639958),(1529,226503757856816),(1530,846779545692643467),(1531,1058449279075721355),(1532,990912328638898323),(1533,101167351947411),(1534,15571107911),(1535,7047241799),(1536,6369280803736156874078517545369659),(1537,4353927049035874000944),(1538,4169401058206027431950),(1539,129207784399023),(1540,1657386792259280973),(1541,1094478076094660755),(1542,120960977158219),(1543,8634067138824306376842),(1544,1094477526137757862),(1545,70427603630808318149271692),(1546,100062068351030),(1547,8966176091094164095180),(1548,1026942225773822109),(1549,2150183021712667094620374800023562),(1550,14564245670),(1551,601707171482019217629267410998),(1552,31737992550599054865219624),(1553,63140804545943154951197012141529333809),(1554,133605830910133),(1555,3984933620767533785117),(1556,8929061901822569136274),(1557,2028384577127457100133599765872650),(1558,14430052502),(1559,96768768688297),(1560,125358889951436),(1561,71032730754029767500349595),(1562,103366643761299),(1563,302093037066771028586032463951),(1564,302093037177474018173520691282),(1565,157236269916174),(1566,968382783818088598),(1567,8006855301971831169081),(1568,127557845844085),(1569,972895730300936330),(1570,8412701704141543784598),(1571,103915862720668),(1572,103915862761628),(1573,98416425255046),(1574,8966135548799832473746),(1575,1094498968963571890),(1576,73450582456316567458594962),(1577,16616688737389691836617105506075492358),(1578,8929066404873044705419),(1579,101167352111254),(1580,788210208669253766),(1581,124259243704455),(1582,15906611372),(1583,1026938926769209543),(1584,129204025663563),(1585,11031603344631304355874),(1586,302093036956018479608547852326),(1587,93696104969681552993083430),(1588,11843341150867578830886),(1589,1058470169796755610),(1590,15167774855),(1591,118761685852310),(1592,599229175598864247485581377675),(1593,8670956114023967588506),(1594,9003105565702706249862),(1595,1425454),(1596,9664061455),(1597,13577312602188029493265),(1598,36876591425295226641965078),(1599,1927607718643613793),(1600,85768349950013),(1601,102265051004955),(1602,102265051283483),(1603,28412155089905186771247118),(1604,981902378725728346),(1605,35666780058361375647744014),(1606,13355951674954057474095),(1607,62127641862191),(1608,35667370385701879815749674),(1609,4295352335),(1610,8929251051358054056050),(1611,73146875099735434166681735),(1612,8412526042313250930856),(1613,846779546095444138),(1614,98967590600768),(1615,6899893027719043416128),(1616,986399381686542483),(1617,124259176595590),(1618,13490241673),(1619,133606434980006),(1620,133606435258534),(1621,102816753819818),(1622,101716571013289),(1623,15167963207),(1624,6862977020473640075402),(1625,842269349196808334),(1626,833262149740863630),(1627,6510223377),(1628,124825649582289029129912334),(1629,34458075653716626754568226),(1630,100949253964441708053258310),(1631,6774904218568226979117276391194638),(1632,1053962723422060682),(1633,102265051635847),(1634,119857237205085),(1635,8966104026349072146571),(1637,109416162046433039374704682),(1638,120406858768467),(1639,7969961829223346929810),(1640,124256626532487),(1641,133056612335782),(1642,96768768532615),(1643,990912328102027403),(1644,1058466873409249419),(1645,129758144512139),(1646,13577312602188096602159),(1647,856691383371008017142481805338),(1648,990912328639144093),(1649,124825538748690652589318155),(1650,7527086821577518686344),(1651,15167987878),(1652,1909591120573874235),(1653,128105386918038),(1654,55617340003333672558272650),(1655,1089954680358510679),(1656,96768768655499),(1657,8929061902373466046630),(1658,6936818041062713122950),(1659,115459191160925),(1660,819708463931637777),(1661,100059182391311),(1662,100067235512335),(1663,14564270246),(1664,65288783476248604570755208),(1665,702640713217220636),(1666,119311374590104),(1667,64683287219974100801421371),(1668,851281496925184150),(1669,4169446099150975918140),(1670,109412288189645163655348266),(1671,792729752087707787),(1672,79172421288017),(1673,101167352135855),(1674,129207784276138),(1675,564555066033151200969620537478),(1676,8634098664021563957402),(1677,896305464738879200475201789994),(1678,981870491076845706),(1679,792729752825946256),(1680,819740354534367366),(1681,85221816000646),(1682,846779546229465235),(1683,968375087236792473),(1684,846779546095444141),(1685,124806650757288),(1686,8412557571359201657000),(1687,68915413320611904489603206),(1688,8412526040113757872262),(1689,134706416476340),(1691,2028426669809318655084077496205346),(1692,100059182145551),(1693,61057653792573687728021558),(1694,1058449279075877039),(1695,56826413423923039533088822),(1696,1715933586945441871),(1697,1099011914909573335),(1698,1094495120471548039),(1699,123615100178949695544115210),(1700,990912328102273181),(1701,1058466323049701515),(1702,68915671624569631903293594),(1703,788223404419457159),(1704,129758144053323),(1705,1094478076094898346),(1706,1094477526137757831),(1707,68915671629080378624761991),(1708,18777373889419200718953653516160606242),(1709,8412710711340798935190),(1710,127557778587783),(1711,101167351849095),(1712,1103498469489172659),(1713,842270998598623371),(1714,824254950485901447),(1716,6863017558368784269427),(1717,120410617364555),(1718,968375087236792467),(1719,8412557571909225906326),(1721,4929066276008711894113771521015834),(1722,8080516174183870578843),(1723,93696104969681552993083414),(1724,8375664084311025746090),(1725,124806986391724),(1726,1094495120404078731),(1727,10552073590200406171662),(1728,1053941280395296874),(1729,846779546028318867),(1730,8412526040113959207050),(1731,98967590600782),(1732,828762948898177171),(1733,119857236893723),(1734,10552519480648845975566),(1735,119853948862539),(1736,11585037196439035658266),(1737,96768768655403),(1738,117659959230487),(1739,837755298705260571),(1740,963872585039691799),(1741,2373324208112046637570628149190690),(1742,8966144560948835467414),(1743,27587070081730625902063692719007721929571882385414),(1744,10551960980966120595481),(1745,1094498966815842487),(1746,8966176069101918019757),(1748,1441214007528095791),(1749,1441187618913443865),(1750,93696104717477773628850195),(1752,1099011912090706067),(1753,15906209933),(1754,197919140020263),(1755,968367938397724810),(1756,6442835983),(1757,3468343696619391467542),(1758,1288081175776452630),(1759,157235464757270),(1760,157786026164253),(1761,122406174417886808991981574),(1762,15704383584),(1764,133055269232695),(1765,1099011913835569335),(1766,972895731106341011),(1767,118761685672083),(1768,14942313113000029519938),(1771,1094498968963342483),(1773,6126025545815589565057008316809254),(1776,15052993577442286829634),(1779,129207784276011),(1782,1058470171944239243),(1785,6490900947172829803145439740395569),(1789,64684320575457286539067478),(1790,111234162448364260909916233),(1795,846779546430840979)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2559923,get4 s2559923 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2559923 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7bc6fd8d8919e5 0x1b64097859d118e 0xa643dc83a10676 0xa9445780e51252) (w 0x23c41c1835900ba 0x27ec4dc88428db3 0x1a9c34f87490e9e 0xa440f788c68f73)) (q (w 0x23746038243025e 0xa9445782990db2 0x39449488f100ba 0xe2c1c18d3681cb) (w 0x2a0c6f98acf0baa 0x17a431486a90e8e 0x22244928a7b0ce6 0x17415782a50b32))) (q (q (w 0x4be07285fb11e2 0x26d2314c09f1475 0x2e521a3c34703e2 0x26e42b185611bfa) (w 0x1d343a787b91486 0xe0c32c83a10fb6 0x7bc49188c70bd2 0xa6449289030e72)) (q (w 0x17415288af055e 0x1a9c07285fb11e2 0x19345ef46d9825e 0xec63f583b107ca) (w 0x1f6c3c58bd10c22 0x231c2f48659067a 0x249439c81ef1246 0xabc15582991112)))) (q (q (q (w 0x3942fd82a5115e 0xe7409786a70d3e 0x33b2421c8f100ba 0x27c4fa48b599e2) (w 0x1b6642186d8931b 0x24841a383ff19ad 0x15442ab880d159e 0x1d1c3dc8d07149a)) (q (w 0xe0c3ed83a10c22 0xa642cc89230bd2 0xac441382a5115e 0x1a9c2fd88f100ba) (w 0x1b642cd861b025e 0x22d22ccc0e50b9e 0xec45e847b983de 0x1ee4463833d0f16))) (q (q (w 0xe742f487db0c22 0x186c2cc89230676 0x222449286d90b36 0x22bc15782ab0532) (w 0x1741588827054a 0x3942fd85cf11e2 0xec609786a70d3e 0x191411a80df1465)) (q (w 0x372461282e10e56 0xd1c0f281ef118e 0x21822ccc6290e72 0xdec1c7837302c2) (w 0x2a4c30889b28db3 0x248c40686d90fb6 0xb8430d86a70bf6 0x16642cd8629068e))))) (q (q (q (q (w 0x22bc1588827025e 0x17414c88f1054a 0xec446e80e50b9e 0x39654185d480bb) (w 0x2052097c5570b1d 0x37821a3c6730bf6 0x1d941e643b18d72 0x7b414a43cd8d72)) (q (w 0x2ea42ec45999abe 0x184639d8a4d06c6 0x1aaa02ec05d1255 0x79467346d982b2) (w 0x1f2a39cc59d0e57 0x39467447b98dfa 0x39633b85fb0bd2 0x32423e5cb650eb5))) (q (q (w 0x227c25947db94f6 0xa64149480d8c8a 0x27ec50f8b6e902b 0x210e0438294904f) (w 0x2574444c7a30891 0x22d66e881c2915f 0x1aaa097c47f025d 0x26435548c78212)) (q (w 0x26d60aa81591367 0x15ec0ae855717e1 0x28ee23b8d5893eb 0x2a1a53bc7090d65) (w 0xc4c1b04a878cfa 0x1cec5434b198742 0x1bec5a94b498e8e 0x67419346fb8bfa)))) (q (q (q (w 0x55436c4b5d850e 0x7645b2c6b30db3 0x2d0c5ae838703b6 0x1cdc4f98b1b06be) (w 0x76633b875b0d86 0x2a2a0edc103118d 0x370a463c6030452 0x3841714a8b812e)) (q (w 0x95c12e8b0696bb 0x2dbe4ca8282960f 0x19dc2ab815d104d 0x2ea633b815d13ca) (w 0x1c0a5efc40503f9 0x1e4428b43b5876a 0x9ac2f145178e02 0x29b42eb479184c2))) (q (q (w 0x19dc11485e919c6 0xa941d18747149a 0x3244384a6d8706 0x1e7a438c36306be) (w 0x33546254c918b8a 0x7bc62b833119e2 0x2b544cc83609993 0xe8c3a3895d0e76)) (q (w 0x86459a499982ba 0x338e0d38196966b 0x339e17f83050661 0x33b62ff82a51805) (w 0x33ca683c09b1339 0x1a43c84d3583c2 0x254c300891e9a6f 0x19cc33a89349ab3)))))) (q (q (q (q (q (w 0x35c633889389acf 0x2eda166c72d0599 0x70a396c3910726 0x9045fa4da7973e) (w 0x36be238882e97eb 0xdcc1bc82630735 0x1ac4371815e9b87 0x1a74338864c8d63)) (q (w 0x1d743f5842d0d36 0xcfc19e8bab0d76 0x2654143469d8536 0x19c443746e38346) (w 0x209e33a8826932b 0x1e0a6e3c1e90661 0x32c24e815f0dce 0xe9c1d584f8893b))) (q (q (w 0x9ec14a803e8dcf 0x374e14c808703ae 0xb360d980c90599 0x2c726eac08f1235) (w 0x1a7c575858d09da 0x13842748b82963b 0x14ac3514b1d963a 0x155c33a86988a57)) (q (w 0x17d62fa85e28d47 0x35c25c1c33d1755 0x19c44a94d718cea 0xe3c42f4dd98ce6) (w 0x377e2fe886c9bbb 0x1aca6f1c47112a9 0x2643584de5867a 0x1e145b14de9812a)))) (q (q (q (w 0x90c6a74deb8f46 0x18142ff891c9a9f 0x143c2368ad29bdf 0x8f42fa4df1878a) (w 0x28bc6498a3e9be7 0x181463e4a2f807e 0x37d62fd893698fb 0x24726efcddf10bd)) (q (w 0x20926fbc6010bf6 0x1fda6d7ccb71b5e 0x16b45934df98b9a 0x2ae26fdc5ab0776) (w 0x19cc49f4ab982a2 0x38062e685c09bff 0x28fa701c097173d 0x13646b04e058c02))) (q (q (w 0x38160478e049c13 0x382e11a82b50525 0x36f2706c5fd1099 0xa945134e0f81fe) (w 0x36160078d849c23 0x138e3cd84e30a71 0x384e008800f02e1 0x2de270ac1eb17c9)) (q (w 0x138e4bc899309c6 0x138e271869f1639 0x13d255cc5591571 0x25e45bc878d0a5a) (w 0x28e44a74b1d9326 0x385e4f488369473 0x29a264ac94f1929 0x234a70cc2a30122))))) (q (q (q (q (w 0xa945964e1b88e2 0x387620c85e2965b 0x112270fc1b70661 0x2bda710cb2d0ae2) (w 0x324a711c4490ae2 0x2cc42244e25854a 0x10145734b3188e2 0x38a62ab88289c4f)) (q (w 0x21b2715cd111281 0xe844c88e2d871e 0x21b40a889369c5f 0x11244dd89909c63) (w 0x1fdc6c283789c67 0x38de4c28c3a9c6b 0x138e0ae868309c5 0x38e60ae868316f1))) (q (q (w 0x1d1c1b182790745 0x1a84379895d13a6 0x38ee15e8b5084f3 0x21ba71ec09b1239) (w 0x7a46794e3f8cae 0x9f413f8b9a9c83 0xe0c0ae8279133a 0x1b0413b899c9737)) (q (w 0x2e6c4c98c030f96 0x2e6e341815d0706 0xe940eb833b066d 0x1b2400d4e43850a) (w 0x248408688c88037 0x39160ab8a608d93 0x1a5434c842d1731 0x2e661c582cc885b)))) (q (q (q (w 0x14d2295c5310a55 0x1ebc3d189850f0a 0x14c4295858c8a63 0x287c212853a8a57) (w 0x14c62aa8b01162a 0x14d60b6816b110d 0x2912723cb131bc1 0x19dc4744a458b3a)) (q (w 0x59c0b188869c93 0x387e0dd8e1e9c97 0x36ea207c05b081d 0x1c6a726c3170632) (w 0x44238dc747063a 0x2e0c1d046db8db6 0x393e23888e89707 0x25744e987471631))) (q (q (w 0xf8c4394b198de6 0x1c7e38f83269ca3 0x2d42729c20d0b79 0x14e272ac659058e) (w 0x254225dc53b0976 0x19d449b4e578ce6 0x396e02a86b69cb3 0x397648d85e91239)) (q (w 0x361a72fc9bb0891 0x1eca730c85f0722 0x398e007800b0022 0x1ec271fce3f10c1) (w 0x3996007800b0022 0x64a733c5571269 0x14f2734c39504da 0x39ae33f815b0816))))))) (q (q (q (q (q (q (w 0x3612736c9d90d29 0x19643d64e6f84c2 0x2edc005800f0022 0x54445188d29ce3) (w 0x234442b881f080a 0x38de71b879c9ce7 0x39d620281511145 0x39de3fb80111019)) (q (w 0x239a73cc7f71019 0x1a044684e7b8cee 0x8a44a84e7d917e 0x38dc5604e7f91d2) (w 0x3a0604d88da9c6f 0x273a72ac67d1ca9 0x19dc36749cf8cee 0x19dc33888ea9d07))) (q (q (w 0x87c2f38aa09d0b 0x2c74288852a9543 0x39e2295c51101fe 0x223a58ec0111a56) (w 0x39e6008800f0016 0x3992743cd1d0665 0x19fc66f4e659296 0x39e64998e7899bf)) (q (w 0x27264c286d51391 0x3a2650e82651779 0x21b2745c56510bd 0x2f2c5a04e8d8aca) (w 0x3a3e72e869a9797 0xffc2028e8911f5 0x3a4e0a48abc9d23 0x2a9273dc6731cf5)))) (q (q (q (w 0x35c2a74e958062 0x39060e58e409d2f 0x3a6608e811f0379 0x3a6e48f84731061) (w 0x247a602c09b1809 0x11cc65c4e9d8ce2 0x91c2f24cb98f46 0x3c0058d2e9d3f)) (q (w 0xe427f8aaa9a5f 0x21640a888de89ff 0x3a8e23f8a969d43 0x3a965708ad510c5) (w 0x16f224ac4950d61 0xa0a753c1e9042e 0x21a473147298e52 0x104c5c585da9cc7))) (q (q (w 0x14444954ea9877a 0x2a4c49b4eab909a 0x20ec28888dc9d5b 0x20cc288886091bb) (w 0x2e41fa804c9d5f 0x86c1fd43f58166 0x36ce1388db287f7 0xfb24abc27312ad)) (q (w 0xe4470343ed8b5a 0x263615a898c9c0f 0x32f2633c65918cd 0x15ec5704cbd8afe) (w 0x16062c08e6a9d63 0x34923e2c67f0f89 0x196c1924d2581b2 0x35de32c8d76864b))))) (q (q (q (q (w 0x35fa6ddc5871b75 0x2463a4d7f8d4e 0x4be2ba812e98eb 0x3422574c65b15d1) (w 0x16945e84d09860a 0x30ae0d88c2a97a3 0x322a5cbc5a7172d 0x1a044634c8b8b0a)) (q (w 0x1ee62d387b8918f 0x2cb2598c5fd1661 0x160c7074b2d8c0a 0x1a9e3538e4c8b07) (w 0x2fc2707c6051c31 0x18144e0457b8af6 0x15e62bc89729383 0x2a8a0dfc1bf160d))) (q (q (w 0x17f471049738366 0x2ae62ba8ab89547 0x1bea583c58718f9 0x16142e345878b0e) (w 0x171e3018a6c8b0b 0x184225dc67b0975 0x15d45d446118d02 0x1bee2ce863e8aeb)) (q (w 0x322a536c57f19bd 0x15fc25d4ba98cb6 0x133c1de8c0e8977 0x36122bfccc1096a) (w 0x17a449f426584ca 0x21bc0468c3a97e3 0x240a607c8311272 0x9bc68a46e78dce)))) (q (q (q (w 0x440db8ca298fb 0x2832645c00b001e 0xb6c0dd4a0d83c2 0x3866338895499bf) (w 0x2e3a710c08f123d 0x87c1b14b8f8786 0x34d60e58d349c9b 0xd82735c4ab0a8d)) (q (w 0x3ad61c48eb3829e 0x23a2126c24d0521 0xb6c6b64eb78cfa 0x3aee11a8d849d73) (w 0x331a75ec2df1ad9 0x331e6be82931726 0x34522c8c09f0b21 0x4745044ebf8372))) (q (q (w 0xa0471282869d83 0x338e03b8ce29c4b 0x277644c890b13b9 0x3b0e2ab87ff0d45) (w 0x3b1619c80e11851 0x29a2763c4711979 0xde41b9821f06f6 0xdcc16d81b89d93)) (q (w 0x25fc1d14ecb86ea 0x3b60768cdc92ff 0x3b3607381a70279 0x396a6f6c2451bd9) (w 0x308a72dc1c3003a 0x1ff460183830aae 0xc040cc497592ea 0x1eae16f87aa9847)))))) (q (q (q (q (q (w 0x3b3e0d981b50c69 0x2cda5bacb751d95 0xfbc0a14b3781c2 0x159442d4ed187d6) (w 0x3b5614c8b929da7 0x191276bc5510a8d 0x15b276cc0dd01be 0xe0c2ba4edb9136)) (q (w 0x84c75d4edd93a6 0x31c275dc295052e 0x151a638c00d02da 0x13ec2a34edf882a) (w 0x264415289de9dc3 0x3b8e2568a8093bf 0x185276fcedf1595 0x3ad446d4ee5854a))) (q (q (w 0x10642a34ee790be 0x1ac2a44ee99596 0xa646c94eeb94d6 0x2a1c52986349b27) (w 0x3bb607b8b7694a7 0x2772777c2290bb1 0x129456549dd8bd2 0x71475f4ef1877a)) (q (w 0x9a40424ebf837a 0x2a4a042c0b50176 0x317c28f4ef3871e 0x254c5be88ea98bf) (w 0x5241b04ef59062 0x3ce06a80f29def 0x22fa77cc2470371 0x106a77dc8d30946)))) (q (q (q (w 0x17f44a8441b886e 0x3ab449a4efd9bee 0x27ec50f85391d5b 0x80437f4eff94f6) (w 0x2e1c12885a90f02 0x1a64260849b179a 0xc4283449b8742 0x33424d4781806a)) (q (w 0xfa653d83e8819b 0xbbc18c80c50595 0x2b541b082010556 0x26143618bcd0742) (w 0xe0c74788070ea2 0x23bc6fb897502ba 0x245c48d891d1226 0x2a4a165ca7b122a))) (q (q (w 0x363c1c181fd13b2 0x23d44a0892f127e 0x25d64e58a6c83fb 0x29ec0a9838913a1) (w 0x23f4238859282a7 0x17b445943df87be 0x80444e89490982 0x2ca454986a30d36)) (q (w 0xd72260c383170e 0x130447e8a930bd2 0x29b4202853707be 0x29344e587af0ea2) (w 0x16343d289fb0f46 0xe0c75643df94f6 0x1e5c40244c191e6 0x29ec49b84c108e2))))) (q (q (q (q (w 0xd8c063849a8b27 0x57456a83e90706 0x27ec1ef889911f6 0x1d444c286c31396) (w 0x16343d787a30f4a 0x2702063c59314f6 0x2f7c49b449b8122 0x10141ae8a6c8b27)) (q (w 0x35ca1aeca4d1396 0x25823cbca7b1c76 0x258653d8dab01fa 0x163a4f2c9e5104d) (w 0x29ec23980911972 0x23bc30088fa97bf 0x35ce6fa89349973 0x2fac2ce84411db5))) (q (q (w 0x1d2439d89e497d7 0x257468349e58e8e 0x27145a94d078e8e 0x3a3a4e2ca7b08e6) (w 0x23ea6c7c8ef0706 0x287c3cb8a6d0706 0x1b126faca7b1602 0x37d43a146c594f6)) (q (w 0x3bf448d47438f2e 0xf0c65e47979bee 0x1ff42818a191beb 0x11c43628a930912) (w 0x279653d89e48d8b 0x15443cb815d0e85 0x1d0e5f58359139e 0xd8271dc3e517a1)))) (q (q (q (w 0x1b0c77f8363019a 0x273c22487af0f4a 0x33622489b106b2 0x163c76dc46d0efd) (w 0x1d3c4e589b90a6e 0x22ca780ca7b0e8e 0x2ca45e68b870402 0x10141ef84c51e02)) (q (w 0x1a6c34c85eb0bda 0x12f42348eda8bd7 0x26e429b858f1167 0x17ac3fe88051396) (w 0xf7e53d840507be 0x162c3f982051c75 0x11c43d187d1152e 0x23ec47a85e906ba))) (q (q (w 0xe1c43e88ef11fa 0xd7653d8383070a 0xf7c36180c506c1 0x3b743ce86f315aa) (w 0x22744a4859302ba 0x137436288fd0c36 0x5744f280cc870f 0x186c44c895111f6)) (q (w 0x1fca066c359139e 0x290c65e85d317fe 0x1ff44018a19149a 0x101454985e908e2) (w 0xb2c1c380cc87bf 0x13745f5835d03fa 0xd644e7861b0aa2 0x1fd2066c7430d4a)))))))) (q (q (q (q (q (q (q (w 0x39b453642cb81b2 0xd44693435d8bd2 0x2a4c4ec8a6c870f 0x15d64e985748b17) (w 0x3f42bc45938de6 0x1d0e4dc84488bd7 0x24bc5f58d410981 0x33449b89130aa2)) (q (w 0x222453d8a5a819b 0x200e4e588888feb 0x363a063c0c703f9 0x7f653d89150ffe) (w 0x31a3ffcbf11281 0x13745f581fd0f2e 0xd644e7861b0aa2 0x24da063c0cd0a16))) (q (q (w 0x25e2066c91308e2 0x101456741fd94f6 0x25e634183e89113 0x16324cbc99711f9) (w 0x11d424d49d994f6 0x23ec47e8823080a 0x234a24dca7b12ae 0x36a24f2c84d0682)) (q (w 0x397434a4a5b938e 0x2f7e2028bde97e3 0x2ffe16b82350fed 0x333a5a5c4731695) (w 0x33545f64d279b9a 0x2d165fa8b449a83 0x2d2a6c7c11917d9 0x2ffc1b94b4b94f6)))) (q (q (q (w 0x7c45e34bff86ea 0x23ec5ef8822978f 0x20025efca9111de 0x22cc2c64dcd9346) (w 0x26fc3d1853708c2 0x1bcc37b895d143e 0x12245c248b394f6 0x2e1653d85050a0e)) (q (w 0x38ee0f9811f1549 0x2bf403581610371 0x13f42474e6d9aa6 0x1e645418888891f) (w 0xdec10f83769db7 0x3c060b081bc9dbb 0x2542781cbf5168a 0x1d0c3e34f0588e2))) (q (q (w 0x1644ba87d09e0f 0x1c643c5822f152e 0x2b3c2eb81d50f6e 0x11c41c6838b1e0e) (w 0x238420283df0bd2 0x239c47188d711d2 0x9cc3cb887911b6 0xaac0ad8c2a92eb)) (q (w 0xe8c0cf85d5067a 0x1d444c28a4d0742 0x34ac40387fd03ee 0x3c0c1bd83931d1e) (w 0x20742828b2301ee 0x245c2ca82730f2e 0x29ec48e8e5d1236 0x17341858d869e13))))) (q (q (q (q (w 0x26840c382350cd2 0x3c0c1b9837107a6 0x1ff410f86ac9e17 0xdec0c48e8f06f2) (w 0x3c2431e86371e16 0x23bc48d8e5d118a 0x186c4ba85950f2e 0x297454946ad8aa2)) (q (w 0x297649f89411112 0x21c05f88b30345 0xadc3148295037a 0x29ec4a48b4b105e) (w 0x1fd630d84dd0fea 0x21c3238ebb0cdd 0x26144fd81a30d46 0x254422487af0f4a))) (q (q (w 0x29ec2d587f5080a 0xd5402381468feb 0x34ac3fa8a5c9167 0x16e42d9837b0726) (w 0x2c8c28180f71e06 0x16542a8881d0a0a 0x17341858d2a8feb 0x26840c382350cd2)) (q (w 0x3c0c1b9837107a6 0x6f20c3c6370c7a 0x90456c85cd1aba 0xe441c983791b0a) (w 0x12bc31e81870312 0x1fd435641878b56 0x186c4ba81870f2e 0x102c61546ad8aa2)))) (q (q (q (w 0x2b3c2ea838d055e 0x27ec5c383a1074a 0x1e8c3d28751149a 0x21041a0858d0f5e) (w 0x246c72e891d118a 0x1e5c48a891711de 0xf4c4d0440b94f6 0x21c6d784c68feb)) (q (w 0x30bc0908071056e 0xd9c0c4800f14ba 0x3c0c0de837b0726 0x190c170840b0fea) (w 0x30c433086670886 0x1e5c356850b0a42 0x20742d5859504e6 0x154430d8975030e))) (q (q (w 0x7bc3318c108817 0x25d40c3840b1b96 0x17520c3c5510c36 0x102e3cb891b1cba) (w 0x170a356c1e51c01 0xdc256cc3d303e2 0x30ae4d181610372 0x38d25a2cbf5168a)) (q (w 0x2d140c483930e56 0x30942b683bf15b2 0x15444ba81871136 0x106c6b380c70c36) (w 0x3c1c44441878ade 0x236c47388e911c2 0xdd40b289a292eb 0xd546674bf586e2)))))) (q (q (q (q (q (w 0x92c50286390cde 0x141440e8d2b1a4a 0x268c53381b88497 0x39b45fa824b0476) (w 0x25d428185b31646 0x31c2b781870b2a 0x2f5c5aa424b8aa2 0x23bc48e88c51082)) (q (w 0x2642533ca7b122a 0x250461f888914ae 0x212a5ebc93f11ea 0x23ec468895116aa) (w 0x1e8c3a88a4d1a36 0x87c5eb858d0f5e 0x16540de816506ea 0x302a5faca7b0a16))) (q (q (w 0x3c025facbf502c2 0x10147824e0182ca 0x38d653d846508c6 0x39b401f8bf514cd) (w 0x148428587970aa2 0xfdc2c64bf594f6 0x3dc01f8a6717ae 0x2fd41e98e3b0a12)) (q (w 0x359c125850b0a42 0x15bc0c3859512ea 0x92e53d8551018e 0x23444a885eb1095) (w 0x17ae3e2893f07ef 0xbea5ebca050379 0x2d5428a874913f6 0x2474462884114ce)))) (q (q (q (w 0x245c48088ef1cba 0x31e44c34bf5922a 0x60c29c80b50f3a 0xdcc53d85510292) (w 0xfc5f687810056 0x163449f402b94f6 0x16343ff418394f6 0x1e8c0c184050ba6)) (q (w 0x14e43cc89cb1506 0x17aa0c1ca7b0292 0x299c0c18377043e 0xfc015850b0a42) (w 0x10f42218bd71c76 0x12bc267863d0ada 0x1e5c6b3824b0912 0x15bc0c3859512ea))) (q (q (w 0xae53d8551018e 0x3a3a0c1ca6d07ed 0x23bc48e88ad14b6 0x349c00688008497) (w 0x31e453443f7999e 0x1f1410a88fb12ae 0xde421e821f00ce 0x133c31e81bd0ada)) (q (w 0x1e5c1fb8489095e 0x165401f80c712ea 0x2f7a1fbca7b0aa2 0x11c4ab8c791d92) (w 0xd5433781470c72 0x17343cb803f07ee 0x31c4ba824b14ba 0x29ec2a885951ace))))) (q (q (q (q (w 0xb746bd8dc687ef 0x16544ba83f70ba7 0x2f521fbc551018e 0x17ae53d86430c8e) (w 0x142404383c31c69 0x268c1b3812100e2 0x28641bd85eb05c2 0x17ae53d858d0f46)) (q (w 0x101447d8da912a1 0x1d442f5848912ee 0xdec3cb858d0f5e 0x14845338a5d14f6) (w 0x106c6b383f70a16 0x6340c7818906f6 0x34ac2e9803f0316 0x25d401583930722))) (q (q (w 0x1544063856f0b2a 0x17020c7ca7b030e 0x17340c783d303d6 0xac1c883931a56) (w 0x31c2a8859512ea 0x17a4551402b8ade 0x235c47488e1007e 0x63e53d88db11ce)) (q (w 0xfde0b28161110d 0x19bc3fe864717e1 0x361415c8a4d0b9a 0x221c10f823b0816) (w 0x2a4a15ccc0b06ea 0x7dc58945d394b6 0x75411d87b71b0a 0x302c1ba82b9110e)))) (q (q (q (w 0x221448b861b07ee 0x186c5fa85d31b1e 0x247448d88ef184a 0x38ec73642b9915a) (w 0x92a15cc2b90bd7 0xae62a882b906f6 0x19ba456c1651855 0x1734667863b1ca6)) (q (w 0x3dc4ab8dba92eb 0x82c1078505156e 0x19bc2de863b03ae 0x36142e6897506aa) (w 0xdd44d180670476 0xefc4568c0b06e6 0x15440c782b9184a 0x29ec01f83bf0846))) (q (q (w 0xf4c62185c28c77 0x63c2f5863b000e 0x174c4a045eb8aa2 0xfc49f88f50c77) (w 0x1b14416498794f6 0x19c7078215105e 0x22cc05246c5843e 0x341bc807112ea)) (q (w 0x854362849a9167 0x3c459821f00ce 0xfc61289871b9a 0x8561c9837b14f6) (w 0x8546e68b39001d 0x16fa10ac393184a 0xf4c0058c430b9a 0xe4c0c58215000e))))))) (q (q (q (q (q (q (w 0xae42f58189031a 0x110c21e8423077e 0x6262a8818f184a 0x321a0c6c8ad1b99) (w 0x30fc42382a50136 0x29ec47a88cb1282 0x213407e8dbc842b 0x1c7215cca7b11a6)) (q (w 0x1694179825d062e 0x2cc47198aa31b52 0x23ea24dc1af054a 0x75c24d85bf1bea) (w 0x286415c84711c4a 0x1e8c3a889f3130a 0x8540fe858d0f5e 0x8ec6c281f70b9a))) (q (q (w 0x6344568375043e 0xfc5338c250f2e 0x29ec2908e6d0a16 0x16344e68182831b) (w 0x142c5338149042a 0xc7465f418394f6 0x29ec238809b0af2 0x389410f837483ef)) (q (w 0x261450c82b903ee 0x16343d787a313e6 0x299c0c1821503fa 0x15440c68e3b007e) (w 0x148428583bf0f2e 0x2a4c47d418394f6 0x26144fd82b91b52 0x16343d787a50ea2)))) (q (q (q (w 0x1484285803f042a 0xfe53d8d670496 0xfc16e848f157d 0x63c0c4818306f6) (w 0x61c015889b0ada 0x359c2b780c70aa2 0x1714711402b8836 0x2d141e981f10b82)) (q (w 0xa442ca8b66807f 0xa640f2872b149a 0x3ab43e08e790ffa 0xfc1bd83910726) (w 0x24dc23889350bd2 0xfc55188b0807f 0x24d449b85e9125e 0xac48988df11e6))) (q (q (w 0x359c2b780c70aa2 0x9040dc402b8f2e 0xa641bd8c9a807f 0x10dc50740c78742) (w 0x3a0414141838882 0x91474c4187854a 0xae5f5802a8313 0x29ec04782b11461)) (q (w 0x31e06383a4831b 0x20aa0c7ca7b1585 0x219449f89411cea 0x5940c841f7925e) (w 0x2bf40358d52842b 0x11642258b2a8497 0x114c2c743bf94f6 0x272c4c287a30342))))) (q (q (q (q (w 0x29ec1df853b0f3a 0x2cf408e81b8877f 0xaf452f441b8672 0x7bc62b83390676) (w 0x67e53d819e8897 0x13c20d1ca7b0345 0x29ec0d0448f94f6 0x69653d81a48343)) (q (w 0x14e224dca7b0a75 0x29ec29b44f194f6 0x14e653d858e8a6f 0x13e227bca7b09ed) (w 0x29ec27a44f994f6 0x14ee53d853c89eb 0x1182279ca7b09e5 0x29ec231446194f6))) (q (q (w 0x117e53d845e88c7 0x119222eca7b08b9 0x29ec4d7446594f6 0x15b653d89668a7b) (w 0x28f22c6ca7b147d 0x29ec518458f94f6 0x17ae53d89ea8b7f 0x266a362ca7b1559)) (q (w 0x29ec57047c194f6 0x22c653d8b20915b 0x203a3adca7b0eb5 0x29ec580480f94f6) (w 0x259e53d89929167 0x2f3a354ca7b0d51 0x29ec22a497594f6 0x261e53d8bc288ab)))) (q (q (q (w 0x2de24c9ca7b1635 0x29ec5e0499b94f6 0x27ae53d8c26935f 0x300a332ca7b0cc9) (w 0x29ec4bd4a3194f6 0x10be53d842e92f7 0x30e24c1ca7b1305 0x29ec1cc4a3d94f6)) (q (w 0x121e53d84868733 0x2c524edca7b13b5 0x29ec5234a3f94f6 0x270653d89c0948f) (w 0x2d4252dca7b1b19 0x29ec4e84a5d94f6 0x299e53d8da093a3 0x392556ca7b19d1))) (q (q (w 0x29ec46340e594f6 0xd1e53d8346918f 0x289a55bca7b19d9 0x29ec4134a2794f6) (w 0x76653d81d8904f 0x138a561ca7b18c9 0x29ec17a44e394f6 0x2b8653d8dd285eb)) (q (w 0x14c2517ca7b145d 0x29ec3e5453194f6 0x2c0653d8e048f97 0x2e6a4e4ca7b1391) (w 0x29ec2954b1594f6 0x2c6e53d8b5e8a57 0x3952590ca7b1c21 0x29ec3944b2b94f6)))))) (q (q (q (q (q (w 0x1b8e53d86e28e53 0x2fa25a8ca7b1d49 0x29ec5814b5f94f6 0x1b9e53d86e69607) (w 0x3b0a076ca7b01d9 0x29ec5ea4b6794f6 0x2e6e53d8c3696f3 0x25da5e0ca7b1c71)) (q (w 0xc414b497794f6 0x29ee16d832f0376 0x259a5e1c0311ac9 0x26140cf4bcf8f36) (w 0x2f5e1498c7697ab 0x54a5efc78d09ed 0x194473b41538abe 0xa5463b4be98766))) (q (q (w 0x27a64f484f897d7 0x2fc64888ba91189 0x2fd63798a1f09e1 0x300e0cf8ad51b2d) (w 0x2f42613c08f0345 0x30ae30c861704ba 0xa944c8871b0b7d 0x26c15286a70d4a)) (q (w 0x30de4c28dbe8e37 0x1a6261cc985184d 0x26ca61fc69f071e 0x68c359814d0296) (w 0x26ce18c833d033e 0x297a58cc69f1631 0x2c64456831b0632 0x1a7c4378a29029e)))) (q (q (q (w 0x2e3c2314a2991d6 0x20c4047818d14bf 0x14e42b2886f034e 0x1d1c3a78a191372) (w 0x23fc6e485210d4a 0x247c4aa894308e2 0x21bc0d3883098cb 0x31941d28acd0562)) (q (w 0x14e2632c95511fe 0x15944d98c8792e2 0x1b1c00d49b3867e 0xe3436889bf0f46) (w 0x309c29e86f712ba 0x6e352808f0562 0x26cc29c82ab140d 0x69c437838f0aca))) (q (q (w 0xcf419f801b1062 0x243c4a68c650632 0x11c447f81271142 0x319648f89551286) (w 0x23ac0438e0b1061 0xe9459484630562 0x1ebc3d187511432 0x105466b4cbf8d4a)) (q (w 0x12b424f87ad0782 0x15942ab886f1272 0x39c465f85390aa2 0xf0c4a7833b06aa) (w 0x1c6c63b8471079e 0xc3447f8dc912aa 0xad46784cbf923e 0x16dc738804b0f5a))))) (q (q (q (q (w 0x504337821b01aa 0x253c6998cbf028a 0x141c1e78bed18ca 0x14144aa871b18ee) (w 0xc3447f8dc90a42 0x2814514421b923e 0x3a407783070f5a 0x86c1a981410602)) (q (w 0x23fc6e4852117da 0x397c4aa40e998ca 0x2c9210dc91f0742 0x155c437893900fa) (w 0x852183c5510aca 0xe0c43788eb00fa 0xc1c10d837b071e 0xd4c1aa81391ce2))) (q (q (w 0x23fc186894f0676 0x46408a87ad18ca 0x33d203ecdc901d2 0xe0c43788eb02ca) (w 0x33d209cc37b071e 0xcfc00d42158722 0x154403b821b1062 0x22844a681950322)) (q (w 0x4e407b8c65024e 0x247c4aa871b18ee 0x3a408c81150f5a 0x64a0c8cdc911fe) (w 0x12c60c830780ee 0x644184866f0b96 0x85447589f51272 0x4543d680f7129e)))) (q (q (q (w 0x31dc23880e90232 0x247c47f89550e36 0x340407782ed0396 0x3724290807d18ca) (w 0x15ec2ab893880fb 0x3dc03e814902ce 0x3a408c81150f5a 0x247c6e4895508e2)) (q (w 0x17c41558b6080fb 0x86c22489b30f52 0x2284487894d0aca 0x64648f84710d4a) (w 0x2a4c14c859112a5 0x1d444fd88310746 0xcfc3d787a50036 0x253410d8449067a))) (q (q (w 0x4e407b81271142 0x247c4aa871b18ee 0x3a408c81150f5a 0x39c200dcdc911fe) (w 0x4dc05982b5056e 0x4de03b809f0326 0x85604782b10a79 0x24e40b381371062)) (q (w 0x1f400d85510aae 0x31dc09c819110de 0x4643d689550e36 0x253c07480f7022a) (w 0x319447f8dc9123e 0x1d7a00dc943061a 0x118a03ec5130a2a 0x109c03e40e98786))))))))) (q (q (q (q (q (q (q (q (w 0x36ac4b784491626 0x26fc3a387a308c2 0x16fc37b895d055e 0x11c407e86a50346) (w 0x26bc03e41378682 0x36ac4b784491626 0x11c435287470f46 0x382c1768e708273)) (q (w 0xc7c4b988eb059a 0x4e44ae872f033e 0xabc570829503ca 0x31dc4a782990556) (w 0xd040c688310e36 0x26404a808701fa 0x250c4aa88ff026e 0x243c450801b109e))) (q (q (w 0x4e6186891f129a 0x283c4758b7f00f9 0x2a5c2f3842912a6 0x2284487894d0c2e) (w 0x25bc3ee83ff0d4a 0x1d444ae89b9033e 0x6461d287470e9e 0x2ca40cf8b99063d)) (q (w 0x1d444c287371b56 0x64457081390ef6 0xd0423880fd08ae 0x26404a871b18ee) (w 0x250c4aa88ff026e 0x243c450801b109e 0xc7a09cc91f129a 0x67c1c58ae1059a)))) (q (q (q (w 0x1cdc6d58b29074a 0xd0407e8751130a 0x1c043b184548323 0x144c28a85630437) (w 0x1dec3d7896f0892 0x25404c81390322 0x255447f8471026e 0x2284487894d1286)) (q (w 0x213c48f865b0d4a 0x332463b41378036 0xcec0c8c2990273 0xa641538138863f) (w 0x36a418f83a08273 0xbcc37c431f8746 0xe8c1d2825d03f6 0x1c843a38615050a))) (q (q (w 0xa9437b895d1486 0x328c11c859a8853 0x1be615a8bc70522 0x32541a782b71991) (w 0x4dc46a81ef0df2 0x26be2cd85c28ec7 0x29424d9c1d712fd 0x297c0d14a298d4a)) (q (w 0x1a944ae8a1914a3 0x2d861688d6c964b 0x2e525ccc2a511fd 0x2bc29c84310412) (w 0x1b443d186170c32 0x68c37b895d1486 0x20c409c8e2108fe 0x250c352890f129a))))) (q (q (q (q (w 0x4dc46a835112aa 0x328c122859a8273 0x315c19881171896 0x26c63b81ef144a) (w 0x82609b88d5123e 0x6461d18da90321 0xadc6968bcd11d5 0x33241988299056a)) (q (w 0x235447f835103de 0x30aa5cac94f026e 0x7fc00182f308ee 0x2e642c784291322) (w 0x1d1c0c88b95117a 0x68c37b895d1486 0x255435288a1129a 0x23544a188ff06a2))) (q (q (w 0x21c1044191826e 0x144428781390322 0x137427489430a1a 0x4dc46a8cef06a2) (w 0x14e421886168273 0x64623b87a30fa2 0x118a104c09b123d 0x155429c44298136)) (q (w 0x11fc057443188d2 0x14141818d32972b 0x8e414843038666 0x32fe08e87ac98cb) (w 0x1e8c057812d12dd 0x2574158818d0da2 0x20c474d891f0dee 0x250c043809f0346)))) (q (q (q (w 0x10d424140af91fe 0x335e2a88a92825b 0x2352674ca230aed 0x340609b8ced9992) (w 0x128a65fc11f197d 0x25544758d6588e2 0x1ab413085c51a5a 0x312c01c8bc30e66)) (q (w 0x1a944a781ef0662 0x340414c813711aa 0x363648f894311fe 0x3a6c5e9c95d17a5) (w 0x2894043809f0346 0x7bc651859b048a 0x4dc46a892d0272 0x35926cbc0071286))) (q (q (w 0x23ac2cd879f0b8a 0x2bc5128241048a 0x340414c86a512aa 0x213c48f894311fe) (w 0x3dc6c68d970236 0x235462b813711aa 0xd2c3b140af826e 0x1d8e09b88d5015e)) (q (w 0x16fc41882b112a9 0x32fc65880870ec6 0x325419d833901ee 0x2354057834f0696) (w 0x68265fc8ff026e 0x3e435c4d01829e 0xd2c1748cbe9acb 0x23543d681ed015e)))))) (q (q (q (q (q (w 0x166c3cf4cbf826e 0xd3c1a58c950472 0x2bc334813711aa 0x365e224891e9b1b) (w 0x1d8c4184da18aae 0xd444968cef0f82 0x250c09b88d5015e 0x179c70e476392aa)) (q (w 0xac423f86171dea 0x3b0465f898d1062 0x26e46d089390ec6 0x2ca43a6874f1486) (w 0x325419d86a511d6 0x4dc46a834f0696 0x2bc33588ff1286 0x35323b1cd8d12aa))) (q (q (w 0x15946cb4cbf82d2 0x368449c8cbf10de 0x1d8c063874f1372 0xcec1a789551b1a) (w 0x23fc4a1894f015e 0x34d2057c13711aa 0x2dbc0d147638426 0x33be238891e96df)) (q (w 0x3636003800d0245 0x36866df847117a5 0x22f407b8139123e 0x29826dec943015e) (w 0xa0225fc4bf0196 0x36f44aa4a6183f6 0x82445e4dbd925a 0x144c1da4dc7815e)))) (q (q (q (w 0x25bc29c84270a2a 0x247c6f186a508c2 0x13744a1890f129a 0x23546de811b109e) (w 0x1e8c37b89bf026e 0x3dc6e381a312ba 0x8c0fd8c52876b 0xa1414180c300b2)) (q (w 0x26144f981a30342 0x16435c4c5385e6 0xa1414180c30046 0x25744b68dbf0342) (w 0x314c3bd40238136 0x1d1c21483a50746 0x25342838b250786 0x23fc35288a1121e))) (q (q (w 0x4e4496850b076a 0x4e605788bd0136 0x376a592ca1b0a71 0x2e6435283590bd2) (w 0x23ac44180af117a 0x9743598711179a 0x185c19d82f3040e 0x27cc52183a50746)) (q (w 0x25bc3d787a90ea2 0x1a94450894d01da 0x23fc4a1813711aa 0x22f44aa8b99076a) (w 0x81c5e843b5815e 0x1c76530871c8e23 0x25544a18cef0769 0x250c2388138876b))))) (q (q (q (q (w 0x2bc45e89551732 0xe8a057c91f076a 0x4e63a883a518a6 0x3e409980c1033d) (w 0x1d444f98e428183 0xc0e181866e876b 0x22ca441c9850eb5 0x346874a6193f6)) (q (w 0x314e4c281a29733 0x26b2677c4131861 0x286c2314d0f8136 0x11c46dec96f1437) (w 0x37261c78da89b8f 0x14aa6e6c53f1715 0x17fc5904dd38bfe 0x17fc153895a9beb))) (q (q (w 0x38162ab853692b7 0x384616d80d706f1 0x38860b580db1981 0xa5a712c77108c5) (w 0xcbc69682911a6e 0x3b6c5604d378482 0x38e60f78c109583 0x335a721c11f10fd)) (q (w 0x198c3214cd786f6 0x395650f85369ca7 0x170a73ac77108c1 0x12440c74e7983de) (w 0x9b405e4e998cf6 0x1e5429d4e9b84ce 0x1dec4c281a09d4b 0x3c0058d169d87)))) (q (q (q (w 0xd541a98d849a2f 0x3b6e16388e89d93 0x225e0a88ea5112d 0xc9a77ac0d710fd) (w 0x1e7c63b4f01858e 0x3c164c58c769e07 0x3c1e2308a2316a5 0x2672761cec308c1)) (q (w 0x2fca752c15d1d4a 0x12442784bf38fa6 0x23843fc88649e13 0x300c46f4f0b91ea) (w 0x28dc4b04b5196a2 0x300e47a88cb108e 0x278a786c5510a71 0xa945d749e381fa))) (q (q (w 0x90c0634f0f9bde 0x3c461588616818f 0x13e2789c59d0f2d 0x13b40cf4f158f1a) (w 0x18ce31988b29e2f 0x156c29d85811c89 0xf241e28a1f0aba 0x10143f888b3158a)) (q (w 0x16a42d18a3c878b 0x6c40da85d88793 0xf241d383c48ab7 0x2a242ad84910fe2) (w 0xf1633a84051166 0x14ec0d2845709f1 0xf260a88a46834b 0x30ea2adc3c30b81))))))) (q (q (q (q (q (q (w 0x1d6a2aec74712ba 0x31c63b45819702 0x1e1c35440c7949e 0x1fc62ab89d88f0f) (w 0x2ec0c28031027d 0x67a09fc043017a 0x18045a5418592be 0x79414a4a3d880a)) (q (w 0x2e060738192949f 0x25743a38b830a79 0x196c4684b838346 0x37c0e34c3b9252) (w 0xc745144e45903a 0x3c6604d86a70b7e 0x2ffa78dc149033d 0xc641bd819f0292))) (q (q (w 0x1d444c283a50746 0x3c7e54186a89e3b 0x19cc2f487d31615 0x3c863958c769617) (w 0x1702791c95d16a5 0x85c04380e981d2 0x3c960f28c2f052e 0xb9a793c5570891)) (q (w 0x11fc29c4f2981c2 0x6600c8b949e57 0x3a8a796c47112dd 0x1443584ea38562) (w 0x19fc20287869e5f 0x1fec1b847878c02 0xe4464c47fb86e6 0x298434d4f318726)))) (q (q (q (w 0x1036212840c9e67 0x3cd6286850f0ebd 0x1d7a783c08f1e0d 0x28fa79bc46f08d6) (w 0x2f7c4b34f398aca 0x3cee33e87d297bf 0x298a5cdc5fd1735 0x80c00b825705f2)) (q (w 0x4d41d280c10266 0x19dc79940178346 0x1b443d441358706 0x222a101c0ad12de) (w 0x152a17cc47908fa 0x1192020c5470082 0x5943d84479971e 0x99c732447d82c2))) (q (q (w 0x298e1828291195a 0x2e3e62b824103de 0x1c14b806516e9 0x2e3e0f78241171e) (w 0x166c799cc6d1449 0xd3c7328235154a 0xb6c3d882cf18ae 0x2d4a79ec1ef171e)) (q (w 0x20bc0a480c712be 0x3cf46a78a631792 0xd3c7328235123a 0x1ec447e8c570676) (w 0x2e3c0f782db059e 0xd241a68e64818f 0x31e06389f694c7 0xaea00bc0170741))))) (q (q (q (q (w 0x2e3e6788297013e 0xd3c7324f3d8482 0x6141d04f3f8696 0xde41bd81491e83) (w 0xcac19d80f706e2 0x23f479f8235018e 0xa5c0328a7a9e7f 0x3cfc71c4a7b865e)) (q (w 0x31c0f78b4e9e87 0x2d3e7a1859b09ba 0x3d0e08e811f0f61 0x31c7a18b4f1255) (w 0x38445e187b0969f 0x2d3e5a780c70486 0xa645ba837b0a79 0xa4453d88fd010e))) (q (q (w 0x31c07b8331052e 0x2d3c12080071e7e 0xe0c4e840c783de 0x29ee2fd896693a3) (w 0x23a25a7cf1f0bb1 0x264a5bac93702ba 0xa024c9c659058e 0x1a946864281854a)) (q (w 0x37041e44f3f8d3e 0x3d164ea8eb49b83 0x299e33882c714ce 0x3d1e6bb89e11651) (w 0x19327a4c45b09ed 0xe0c09a86970992 0x2cb27a5c7d30ffa 0x17f448f4f4d8d7e)))) (q (q (q (w 0xdfc5b281a09e9f 0x2614084833d067e 0x1d6c2c68bf3144e 0xd841be86b296cb) (w 0x37927a8c19d03b6 0x3d444cd88b10db2 0x25ce3ad86c312e6 0xdfc19f80950132)) (q (w 0x1d1c1d183a516ca 0x2540ed4b658fa6 0x3d463a38da89bcb 0x185a7a9c0f7033d) (w 0x20446604e759cea 0x247a7aac00d02d6 0x3d346d44f579bc6 0x3d6602281429e9b))) (q (q (w 0x27027adc6ad18ed 0x4e43d74f5d843e 0x26c35082a50892 0xa4c105898a9ebf) (w 0x185c4aa4f618486 0x3d964dc85389ec7 0x3d9e12182b7185d 0x2a7258dc3411635)) (q (w 0x50609e814107f2 0x11921fcc971033d 0xa945f54a9d8136 0x27a441b4f698532) (w 0x29bc2a749e9821a 0xef42fc4a6f8a9a 0x13fc33785e31ac2 0x1cac35685cd0b36)))))) (q (q (q (q (q (w 0x90419582dd0392 0x99c67a4f6b80d2 0x1940188cc91e7a 0x3cf6197832b1ed6) (w 0x13d27b5c471068d 0x266c3c48093092a 0x19c4581880f0b1a 0x2114490892f0a22)) (q (w 0xe8c4e386a2892b 0x195c3388b069243 0x248e4a18923122a 0x13d240bc511102d) (w 0x203c3c481fd199a 0x3dbe1528a969edb 0x2c1c0a488131ed9 0x19c44274f719336))) (q (q (w 0x14446d08e9c9ee7 0x2ba70cce191ee6 0x37bc7b84e9d8cae 0xb7402e8e191d3a) (w 0x337c08f811701ee 0xb7407b89229c33 0x248e70c8cdf023e 0x31dc4d7c98b135d)) (q (w 0x357c19782dd1246 0x248e66f80390656 0xe341c583451b4d 0x2c841528bf31336) (w 0x24bc4a088f50bfe 0x24ec4838891108e 0x20d435c8f349643 0x374c0ab87f11092)))) (q (q (q (w 0x24e44468494906b 0x3aac23b8834892b 0x266c24a8b3f0fe2 0x163404989671372) (w 0x35c440787890dce 0x31dc5908def1d3a 0xd6402e8e9d135e 0x357c00a832f01ee)) (q (w 0xe408f81170656 0x337c16e89231ae2 0x20d60b28d4c892b 0x23d44a087ff1dc9) (w 0x248e75589409093 0x26be4778ddd0a79 0x2c8647e8e2d0745 0x247442f8dc911dd))) (q (q (w 0x323e647891c9b4f 0x24da6e9c4170bc5 0x38664a0886d1572 0x36844ae8f5111e9) (w 0x2ae44894f519b7e 0x38647a8885f122a 0x27ec4fe8c0e9573 0x11943bd8773130a)) (q (w 0x3a6c4ab8c79135e 0x292c02681a907fe 0xf0c1ea859b0236 0x311c0e485c10b7a) (w 0xcbc07b82dd1492 0x2a72232c37b1bde 0x2482511cdbf1446 0x24544778913054a))))) (q (q (q (q (w 0x35445114c0f923a 0x140c59c83c30b36 0x303c5838e9d00ba 0x11941c98d4d0bf2) (w 0x1c07b837b06d2 0x197c33085b10c8e 0x3ba46b883b90906 0xb3c6998d61077a)) (q (w 0x37bc16e8e09092a 0x36bc6888b2088cb 0xf0c568842912ae 0x17408d85030352) (w 0x257474e89bf0e8e 0x3dc0cf899b0dee 0x37746074ad19bde 0x1840b28ad111de))) (q (q (w 0x2b466b8814900ca 0x3ba4568846506e9 0xee41de84831c12 0x19841678d331ac2) (w 0x119616e84950c8e 0x8ec2cd8b390fed 0xb3c2d88465048e 0xa5a232c2dd092a)) (q (w 0x125419782411e7a 0x16b42e68d4c95a3 0x354627f85c09a67 0x1946998d618cde) (w 0x46c0d48ae49c13 0x29bc63883b7087a 0x38d449b456f8ade 0x1e8c74788490892)))) (q (q (q (w 0xf0c4fd8a43137e 0x170c37986f712ba 0x37642cd8def0346 0x19bc2858ab89093) (w 0x153452488490b8a 0x311c0e48a4b0ade 0xb742328e091892 0x31dc197832b01ee)) (q (w 0x29402f8069010e 0x1941ba837b15a2 0x320447a40a5892a 0x2b442328c768adf) (w 0x21266d78e2a88cb 0x26bc61b877b08c2 0x26be6f7895718f2 0x6a2096c3f30259))) (q (q (w 0x4b405c80b70276 0x9b403883ff135e 0xdd46998c49188e 0x2945688c7701ee) (w 0x1864590412d892a 0x2d414c84670277 0x344466e40b38166 0x2cc4ab8b210892)) (q (w 0x369c08d83fb0352 0x290c3a387a300ba 0x266c37b895d1d3a 0x5946b88a49033e) (w 0x4b40a4816d00c2 0x1c07b82dd0b8a 0x2b4463b8def092a 0xcbc1958d61014a)))))))) (q (q (q (q (q (q (q (w 0x16b46fc406188ca 0x18411d824719a6 0x125419782cf05ba 0x2960a48af480c3) (w 0x2ce0b681651491 0x1e6003807907e9 0x68a096c2430bc1 0x1394231426d92e2)) (q (w 0xfce2028ec28657 0x28f21fac8831339 0x3c5c05343fb8aae 0x11964e5895d02a2) (w 0x354c16e806b1d0d 0x2f341bd885915fa 0x38bc1528da90676 0x2eac4d9449590da))) (q (q (w 0xdec67382ed043e 0x2bf46e18aa71516 0x68c0a4815705ba 0x1d1c4ae8abd16a2) (w 0x217443380ff092a 0x215c419885b10a2 0x14a474e865b0d4a 0x25c623287469107)) (q (w 0x1bfc44e831f10e9 0x132c2d4864d0fce 0x30fc5c3869b04be 0x1ba43fe817f02fa) (w 0x196c34f815108ca 0xe8c100855f0cae 0x235a0becacd071e 0x87c1ff8aef02a6)))) (q (q (q (w 0x54e50a8bbd0b3a 0x23ec12fc5e911f9 0x1a642f3864702a6 0x23f20a9c55f0d36) (w 0x167432388fb176a 0x5c406f8ed90c86 0x235c16e8afd0496 0x1ff40a9837b0712)) (q (w 0x25c40be88c108ca 0x196c34f81770abe 0x6620a9c5291d3a 0x134c25484cf02ea) (w 0x5d62ce86fb0766 0xffc2448c931d49 0x67c276853a82fb 0xd943a086c10f36))) (q (q (w 0x5740be8645057a 0x8e411e8c7711ae 0x2ce459d8e7702fb 0x2ef42ce821f07fe) (w 0x179c12f88fb142a 0x14a474e84dd0d3e 0x97e47c865b1182 0xffc34f821f02f9)) (q (w 0x23e426e8e771d12 0x23042ce8b3b1672 0x5f674e85290cb6 0x23bc1e18d0f18ed) (w 0xf042e5896b0f3e 0x5d446b864f02ba 0x10e4138826f1b4a 0x3a241ff817d0bc2))))) (q (q (q (q (w 0x167459c8b3b1cee 0x14a474e84dd0d4a 0x5d647c865b1182 0x23d40bec55709c5) (w 0xe4c6a942718d4a 0xd3c1a58b1d193e 0xece47c81ef1822 0x58410f8ccb1019)) (q (w 0x1a7c3528afd1aa6 0x119674e82dd09ba 0x12a61a781e91821 0x132e3fd83911939) (w 0xd444c28e931079 0x39b42328d550f92 0x12a4265839315fa 0x9c446b82dd0766))) (q (q (w 0x230412f817511f6 0x3a7432d84dd10b6 0x24720bac1530a52 0x1a7c3528f3f1a36) (w 0x20342ca8d53043e 0x58429482dd09ba 0x264212fce9d15fa 0x1f2412f8951030a)) (q (w 0xcec55280f717aa 0x31dc0de8d5503e6 0x5240b08235101a 0x369457e824b1aa6) (w 0xb7429484dd0726 0x358c68e425f9d3a 0x25747a9427193ee 0x12541a887470666)))) (q (q (q (w 0x5241388c771106 0x54c294825f1b86 0x3a7416e81cf02ea 0x17a43b6840e84bf) (w 0xbec3ac853709e2 0x11dc23d850d09c2 0x201c29c89d90892 0x195c34f879d0f5e)) (q (w 0x155c32d88cd1186 0x31dc2bc88c48767 0x26140cf814917fe 0x72474e88d30766) (w 0x54c42b839303a2 0x196c12f88cb0aae 0x31dc14f8138881f 0x1aac5ff8b870d66))) (q (q (w 0x5240ce875113f6 0x2bac3d787a500b6 0x42c2768ad712ee 0x155c207810509d2) (w 0x5d434f86a51196 0x93c0e881c91d3a 0xe4c46688751186 0x54c32d825f10ae)) (q (w 0x103e23a846284bf 0x119630a83e30e21 0x411985e91ede 0x1bf4385871503be) (w 0x163c1c581fb0d8e 0xa944c88da916de 0x25743a386f71486 0x371c46244958346)))))) (q (q (q (q (q (w 0x26140d18d7f09d2 0x196c35288cb0766 0x207a1d9c65b11a6 0xa5415b84cb9a72) (w 0x33f432d808703ca 0x295c79f44cf8cb6 0xa6419d88d3074a 0x12cc10f8b6d09a2)) (q (w 0x33f45a28bb106e2 0x20742ca859d11a2 0x1cb432882d7184a 0xecc04384cf176e) (w 0x14a432d84dd10ae 0x35ec60843b39d3a 0x2fa2269c1ef099f 0x227c2d880db12fa))) (q (q (w 0xb745778abf101a 0x134e2698e9c89c3 0x21b2271c59d1d39 0x25fc6c282a50722) (w 0x87c1bd81d703d2 0x36341a68b1c89db 0x13b46088aa519ce 0x13743528801154e)) (q (w 0x3a7416e87fb18ee 0x2d0427e866e869b 0x2c741828adb1a12 0xdac26781e90b6a) (w 0x134c27187fb069a 0x16ac74e82dd09ba 0xd3626e8e9d09c2 0x133e10689b71b09)))) (q (q (q (w 0x14a412f834d0765 0x2f2a0a9c17502a6 0x34ac328866f1b62 0x97e6bd81e90b6a) (w 0x35421a6c2d30661 0x2c3c33743b38b9a 0x2c742e683370766 0x97c6bd88e5069a)) (q (w 0xd36740849484bf 0xece32d8331117d 0x236a269c57911b5 0x31dc66482991662) (w 0x238407b855709a6 0x22fc33785c519d6 0x3a7431c88e90cb6 0x1f740438c5289a7))) (q (q (w 0xa641308615144a 0xd3463b44e19992 0x22fc35285c509c2 0x93c47188790cb6) (w 0xd3647480f71aa2 0x18543ee8e810271 0xd3419b44e1854a 0xecc47485e909a6)) (q (w 0x1674473865b117e 0x1542ea434d9d3a 0x1b8452681a3002e 0x1ebc3d18751130a) (w 0x1a942ab88dd13b2 0x238c46c88790d3e 0xcec2f488e11076 0x97c1a683511b32))))) (q (q (q (q (w 0x239c294865b117e 0x54c2ca8e9d0b3a 0x54c47484dd02ea 0x222409c87c884bf) (w 0x236443c88db1d02 0x165435282a511c6 0x31dc74e859d11ce 0x5d412f81ef11d2)) (q (w 0x97e0a9865b117e 0x4e43d78f2711c1 0x236443c88db1d02 0x1e7c63b82a511c6) (w 0x196c45f88e90d4a 0x236443c84e0869b 0x31b465843b391c6 0x134e0f78ca3000e))) (q (q (w 0x239c54e83ff1d11 0x12542f4877b09de 0xa9474083b30272 0x93c46d84d318ee) (w 0xd342e285cd0d9e 0x238c12f88e91676 0x54c45f887911b2 0x3a7432d84dd0d4a)) (q (w 0x26d44cd415382ea 0x13da0bac5fd0b1a 0x6e212fc5110202 0x784126434d81ba) (w 0x3a745ef424d9932 0x12567a288ac8767 0xfa4270c6270d45 0x274c50f89fb06c2)))) (q (q (q (w 0x155c4ce815d0de6 0x138e030833687d3 0x13f601d80391549 0x1702019c0331d29) (w 0x13f66aa84fd0cd2 0x13f2313c39310bd 0x10bc31344fd83e6 0x141c44388130496)) (q (w 0x372c2ce85b91022 0xd4448a8d3115de 0x13f41a5866b0cc6 0x31dc152820d1232) (w 0x23bc19682dd13ee 0x98c6924627923a 0x1f0c20546c79c22 0x19cc48e85ff0502))) (q (q (w 0x157c2e9440b9236 0xde4374c5351226 0x2474730840b043e 0x217a205c37b1236) (w 0x8ec1c983790dd2 0x246c125837b0816 0x372c2ca859d16d2 0x23bc48e82dd15de)) (q (w 0x7bc63b81e903ae 0xde429a8c0e8817 0x221c125823b06f6 0x191c3288d310d8e) (w 0x7bc0f48c770816 0x189c199891909fa 0x3b5463b440b85ba 0x25743a38da90746))))))) (q (q (q (q (w 0x38441bc8149033e 0x189e07b88ef05ba 0x1ba65028d25110d 0x189c131834f1b0d) (w 0x3044374837b060a 0xb7448e840b154a 0x34ac500440b89fa 0xb745538263099e)) (q (w 0x6e2267c305041a 0x2bf227ecd531a4a 0xb741998339099e 0xd445dd8f58899f) (w 0x1ba60b687ac8c4f 0x1ba237ec1f117c9 0x26c09c46e982d6 0x5e479747158d42))) (q (q (w 0x309c05680c30216 0x33220bccb53011e 0x138c19847c386a2 0x1f9e15b8a4e89c7) (w 0x79e0f3834f09c5 0x37643fd834b1c71 0xa944a847fb839e 0x2a9c10f86a112fe)) (q (w 0x6f40f7816d18ee 0x372c6aa81d70962 0x339c47d8d6715de 0x1fec1bd8309060a) (w 0x12a46c043059bb2 0x12a61828dd904c6 0x6843fdc09b1235 0x23ec1d0874712ba)))) (q (q (q (w 0x5ac0098d550676 0x52463b837b02da 0x359c6ec84a9154e 0x20360b68d668953) (w 0x35541998e110026 0x35e2408c36b1bb2 0x5ac76c816104e2 0x99c6c042719bb2)) (q (w 0xcc0f68cb5051e 0x204440682710026 0x12a41828dd906d6 0x38e41a78d8084e3) (w 0x9c4553828f846a 0x9c61828dd90952 0x9c46a98305051d 0x2b34435428f9bb2))) (q (q (w 0x25746b3874702d2 0xcec0a488fb157a 0x47c08b89291096 0x37641258afd09fa) (w 0x1a841408950860b 0x12a43fd856c8953 0x75c10f88fb0676 0x31dc6a98305154a)) (w 0xa3e6ec8271051e 0xa3c6aa84fd0665 0x9c66ec82710496 0x125c24b09f9)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,3874194599633979097127),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,1053922586415644778),(11,3568508561317665567577734331429801237109981194),(12,45199106692626272333079598353061388302),(13,1089955230450073655),(17,1022662089173419219773559267362),(19,127242025229758921382625287),(21,133605495619799),(25,1094477526070321287),(31,842269349062525062),(32,8117553796211801292946),(46,1753174),(48,102816619585687),(60,435807186068978857755702050955),(62,123314123386405014953541657),(66,515044717463179285298995609736),(78,1582191371073917348503010435743750),(82,102815746203675),(83,190221619183645),(87,16241320050),(89,102814740209757),(96,10552798666439797186579),(99,102816619552880),(102,119853277724753),(104,544757697290793403921059741836),(114,4353940566983796285482),(116,100953865974729753972301838),(117,8117409665079062012051),(118,34155991763778153507848239),(121,954879131560116373),(148,842273746773524627),(150,1062978719843836079),(151,1585329197751689233),(152,4169450606599229603919),(154,4353927056734267383867),(155,133048893849655),(156,8782555735415396830573463855185934),(157,111232982023375080175304752),(159,4381515510643743258064598974210183),(160,564567458592767445992035500180),(169,65427049472058),(186,7890159428857566426315433554755606),(188,3189376805560668810597962135899516404234469393),(190,495449291432321083),(193,1058467422225785007),(194,21542158358),(195,747772002948441358651084890154),(196,71032767692543465094471831),(198,4169319980766807113745),(199,36876591425294127935930394),(200,15200626083974213115952),(205,12470512451469747757074),(207,19193348118),(208,19193348110),(209,19193315342),(210,471007626116469878267509846384612095508502),(219,91819019944070),(220,94018043199622),(221,98416089710726),(222,124804368777350),(223,13578424996245872812077),(225,14905419600110310195234),(226,95117554827398),(227,99515601338502),(234,23757471843),(236,19608344250491868119141010866161664034),(237,14351864157160289263626),(238,1324083581899038726),(239,1324087979945549830),(241,792729753027223687),(243,102816619503751),(250,1044959370579132584),(251,8634058096986408353871),(254,4501537039220810154072),(257,29319698112926089977380876),(260,133048557756431),(264,128104850071694),(266,4169319980767075549201),(269,454635521119769741222639077463092131070018),(274,145657470096019569166547312004427082432546),(278,896305464738879200474060775435),(279,10994520702001000833034),(280,10994736874783114616842),(281,10994736881380184383498),(283,601694174053664785228046057536),(292,8707921672960638042284),(293,8965964399369407094918),(294,579424854020289055635369484460),(300,25942769225122153660684405521167855167062856146970),(303,103367511445549187200376857),(306,1067478468093370536),(310,23689609230),(312,8633918500243648766058),(316,86744523027300971893350426),(320,91278068840496857342099494),(345,2271877479334687806636249575604240),(348,10552357348864445505583),(352,111830139851395168316350517),(357,102266997989527),(358,282270278373146871828672757766),(369,837769598330101906),(370,1089973376620331187),(371,1089971177462849682),(372,1089973376486105234),(373,1089973376620322962),(378,436897546729095197),(380,117269494288329120636485649),(381,63140804536038123110682049433687359554),(385,73148572348830995663216790),(387,66496823744058005491163275),(399,1441252493656334396),(402,1396163716999208998),(405,826979915844452123267624984590),(410,828762947891413043),(419,531486885617991728),(422,806238351946498182),(430,302092432603847707723582529562),(451,118209782366361),(459,12685099164),(460,36876591425279282112757785),(463,1441187618846343216),(472,2028481148842970340611066358218758),(473,73144513587683393561739286),(474,1072111387911905341156610138126),(479,36876333112330300846366746),(482,35667554925223302841163855),(484,1288079524898250777),(485,1468216364308684806),(486,212947450041573385342862573574),(495,2474733779343790367197515504803900),(500,36876480686282338686427150),(502,1094502817254269082),(504,125359158403281),(505,33249408052505628006105102),(506,4501537039220407230478),(507,842259452384034894),(508,23689642006),(509,481938492550144017),(512,134706416558269),(513,133606435119305),(515,819738705199775883),(517,133603213631566),(518,12175256457150223441930),(519,100949475397421588864442382),(520,12175328519691929477130),(525,64986515114354248252702858),(526,8670987648019666911370),(532,12322920481182758518831),(534,517249470799799029064008863693181192568898),(535,436897546729029661),(536,1585320401255915597),(540,129207784546474),(548,1585329197751697487),(549,453138950417630017645032464410),(554,827042477755603665680176070728),(558,12322920481182758551622),(559,12322785372643846045710),(560,12322920481182758551566),(561,12322920481182758518798),(562,61146779990770795420875559988046954530),(572,827009236169488604697842606094),(574,842259452384034928),(578,1712272),(579,1860049875405463639),(581,2028466291749516060052333485178886),(582,8670987639222433071242),(583,12618104419557713788998),(586,549471593487900694),(588,12618009843415447429145),(589,12765696388745191309338),(590,282277532887434866873424109578),(593,34156213156227836361007152),(605,57491443542417847953778846112267059206),(607,16617236416925606785221221818539524102),(608,14020579458185006104635),(611,532377691032761957641855033358),(613,100065222246415),(615,1094477526070411414),(616,7859263338288086687922),(617,8338892193903838355629),(623,134155989614649),(624,114852196051425921998487603),(625,102816686727334),(629,127557845295161),(630,310368925436560031243455594942199253819420),(632,12765696388745191374874),(633,12617969311018801217558),(634,12618104419557713788950),(635,12618104419557713690646),(636,12618104419007622332438),(639,14564253847),(651,247614909629780805311978291224),(653,1026940026482163865),(655,1094495120471548102),(661,4353927050686886502425),(664,36876591425296876714958874),(665,4501528022123803017272),(666,986391133134307406),(667,12765696388745191374922),(668,193520556802128),(669,12765696388194831515674),(670,292766964349321230),(685,15570616391),(686,176477723402254),(691,2028478672963555933725056765018140),(695,10469769277),(696,3023201),(698,15385678985515638423611),(699,12322934001327489499150),(700,4169401060405050466326),(701,436899746758737942),(702,12618090910408166268950),(703,73148646149317537614151818),(704,4501537039218662408248),(705,1288077327485755417),(706,123623216985055448724119566),(707,4501537040868869095441),(709,34156102421726246828736538),(710,549504033107394574),(711,4058499894839288709134),(712,1058442681200550027),(713,10589525526351155003451),(715,23757406307),(716,828762948562706567),(717,16242262243),(719,157236001693722),(735,292764765326065678),(739,2413886549625882736783374540038191),(740,197919140020264),(745,4169446096400384753711),(749,8929215044004330766538),(757,4353683833214512316430),(761,13429734148749316948012),(762,1058458625931321514),(763,15906717868),(764,15906472108),(776,8377179926118172841947374037721130),(785,7342534369861350515878883870203978),(787,564562320547349111927666278535),(788,842269899086766219),(791,916112505662633731795905634391),(793,36876591452328371358941234),(797,3948035627919969058863),(806,1675403390463148084),(810,134706416484532),(814,1751965683640090678),(818,34156213174251582262738961),(828,128655343706227),(834,27112915043),(838,15168364745),(846,284358893970282417376535748159319813009581750503202850),(849,1711431636585504828),(851,4390680905253208326191),(852,233104653336686),(853,14351864145614343323654),(854,13288988841),(855,14499438098204019736582),(856,1825580289944514897476308764278790),(857,14315123789751604543522),(858,2312442300355490579888528234397714),(859,14942159955973048975366),(860,15089733908562725388294),(861,15089887040847405711394),(862,3449143),(863,3023169),(864,3514655),(865,3547451),(866,3579082729848245289008),(867,842273747243294867),(868,981902378725490711),(869,3350793),(871,837768498281513018),(872,3481873),(873,3514641),(874,3547409),(875,53199119357155448965939336),(876,14351864159359312551942),(877,118477903405421912725274630),(879,3449113),(880,3547417),(881,4058495388490882269198),(882,3318043),(883,1540348728224276502),(884,8929210522808557289586),(885,3416349),(886,3514653),(887,3547421),(888,3023135),(892,8929187998214558892177),(893,134156727967954),(894,124258304254087),(895,14794739135668052885538),(896,14499591248083033849922),(897,1801505279541166134),(898,1765476482522202166),(899,56826413437437686706446470),(900,3186983),(903,3350823),(904,3874140545991747928098),(905,3219755),(906,8782587921856897870319473224179746),(908,3350827),(909,4390834039735837974575),(910,411079378153817808309071771250501725012002),(911,2393596696664114799487050347364366),(912,3481903),(914,279807698175818426122716364814),(915,8412701696994047139994),(916,4058499894839557177358),(917,15168037033),(918,6973711533059362496566),(919,3383607),(921,127556637876399),(923,3547447),(924,133606434791593),(925,3383611),(926,2810171),(929,1932106369059225679),(930,80273610948675),(936,3547457),(937,101167351931015),(938,1324083581899038743),(939,1837534076560130102),(940,14647165200672710262850),(941,237502699847790),(942,14942313105852063088706),(943,15052993570294320398402),(944,1094495670428459155),(945,8929061901823307538601),(947,3219811),(948,3187019),(949,3219787),(952,3023183),(955,118761685704839),(956,3514703),(959,282280555275775397087943393298),(960,118761685377159),(962,3383639),(963,4353918048985189834794),(964,3449175),(965,123616834470152191827386402),(966,3514711),(968,129206173704365),(969,2842945),(970,2842911),(971,1917039),(973,3514715),(975,127558516924591),(976,80273610948709),(979,133606435135689),(981,1094498968963309715),(982,1089951383434608754),(984,80273610948720),(985,702641815480746012),(988,277331515939561726010775109666),(992,1585329197751664657),(993,100617126535321),(994,32342381650910976496230442),(997,36876591425276533602074650),(999,292766415130607658),(1001,227057339383918),(1003,916112505662629218849355423799),(1004,8929070911221921120426),(1005,4353927033092552671274),(1007,35667591841229998622474290),(1008,3416435),(1009,3449203),(1011,96218610016398),(1014,4501500998328492015671),(1015,3579060207452397428761),(1016,193520556793944),(1017,13577312603838975057999),(1018,127557778661511),(1019,1026919683100868776),(1020,1441187618846343197),(1021,128649974374415),(1023,15704367200),(1024,8633918497494601515146),(1025,1562811199614845007),(1028,36876591438807675664269391),(1029,3383667),(1031,230905630081134),(1033,963853889651286094),(1034,96218677100593),(1035,5608458770086332391440),(1038,133604757168309),(1043,126039482614136231619428378),(1050,68915671624569631903293579),(1051,157236001693710),(1057,96768768655375),(1060,1179729),(1065,34156213174242234870497328),(1066,133606435258439),(1080,427414925892076731037272061131940495179816),(1081,35365286459720864111280180),(1083,819735405792378934),(1085,837749804301860922),(1087,80273610948672),(1091,80273610948686),(1092,13355951674954057736271),(1093,14315123807345938333762),(1095,981864992377716826),(1097,80273610948704),(1099,36875595197525857491410973),(1101,133605831188693),(1105,508950193568432145),(1107,1026942225639629000),(1110,157234122432534),(1111,1292595221972615247),(1112,36876591425274334310449174),(1113,228706606825582),(1114,2028481148842970340620963707944994),(1115,1094493471136735379),(1116,133605831139541),(1117,1094495119531794579),(1123,4353913519544891490351),(1134,7896044216647773003834),(1168,4280081524296612544560),(1169,117657945636953),(1195,9664077871),(1196,12322934001327489499206),(1197,1360149213027319825),(1198,3383583),(1199,2629919),(1200,292766964819116057),(1201,1058448728716075162),(1202,157784281120816),(1203,235303676592238),(1204,102261024579611),(1205,133606435258566),(1206,3383599),(1207,193520556769360),(1209,91302018075489945125098837679623339187870295115513862),(1210,6775141881294957427093696311558214),(1211,36875816580977688884953162),(1212,1558296054712647739),(1213,4501537039220810121296),(1214,100617260703894),(1216,12359827496623411953712),(1217,531486885618188368),(1218,3547423),(1219,67963555881682433734205539306254295058),(1220,13614057440757258764296),(1221,1058448728514674830),(1222,96218878451851),(1223,34156102367665457033764878),(1224,1441214007528063023),(1225,36876480744811541320515610),(1226,133051376951324),(1227,85769423659067),(1228,455617247314682727736996749360),(1229,549504033107427350),(1230,157236270161934),(1231,11142315338119512449038),(1232,127556637810823),(1233,1094477525801844870),(1234,1288082823433101326),(1235,837771247731761298),(1236,2629947),(1237,11843359167465380003882),(1238,4058639521273291685902),(1240,3121505),(1243,102816753819802),(1244,3514721),(1245,2892097),(1246,3579078221850571399216),(1247,3481935),(1248,24181431311148993462222862),(1249,3121439),(1250,436899746691629073),(1251,3121473),(1252,130869503854043088608698382),(1253,3383643),(1254,2892123),(1255,14631256187),(1256,27808651491859996669722650),(1257,3416379),(1258,2580767),(1259,707150362641645626),(1260,193520556802136),(1261,29319845686888028321480733),(1262,70726329902555008782991400),(1263,34156212980574255545892878),(1264,2629943),(1265,4353724365611024564249),(1266,819738702581866553),(1267,2810167),(1268,4353823459647710224398),(1269,486442091439153181),(1270,1855550123934449724),(1271,10588962553305237864470),(1272,117659958960192),(1273,3547439),(1274,436899197003194390),(1275,100617260753046),(1276,2892119),(1277,3416445),(1278,1711431637793472572),(1279,909376),(1281,16309330098),(1282,103366643826827),(1283,194068164870192),(1284,986407080079573139),(1285,824241204979908742),(1286,8670811988390934077609),(1287,1062978718233223343),(1288,133055269232704),(1289,1094493471136465043),(1290,133606502391978),(1291,33247858386374253621854222),(1292,3383631),(1293,13023896755983721480206),(1294,133606435012778),(1295,3416411),(1296,133606435078322),(1297,4058639521273291857942),(1298,100617059385486),(1299,4501537039218662408240),(1300,35967941462492770755461134),(1301,851282596369686674),(1302,1053928081825734717),(1303,783693413291130902),(1304,531485233531805744),(1305,1094477525197996179),(1306,66196252509633430609363084),(1307,119857237196827),(1308,15369650290),(1309,153824247165813226898073070772647151149090),(1310,3948040131521341415441),(1311,4501537039220810154064),(1312,842274297670213779),(1313,3481969),(1314,133605897912431),(1315,157233853972505),(1316,14631010397),(1317,129206173802669),(1318,3383659),(1320,827030392408698243859526311950),(1321,20273120544809028702647381591798988826),(1322,3023211),(1324,130306826453197),(1325,1288149350664855566),(1326,36876591425276533602140186),(1327,827009236169488605247933964302),(1328,209465153339502),(1329,833266547921461360),(1330,2170465435547780508135207559380998),(1331,517946396431851545),(1332,33247858386374253621886990),(1333,8633913992245169733770),(1334,12765628834750780792858),(1335,986400482137440410),(1336,36874635845224188527067162),(1337,3121467),(1338,129207784136843),(1339,10884029392041627942946),(1340,129207784038539),(1341,1927607718643638379),(1342,96218408665131),(1343,37176867300126197023129622),(1344,990912328639144083),(1345,3481963),(1346,103915594293390),(1347,11585073225236054728730),(1348,3416427),(1349,14942159963120948363279),(1350,7416487435123968778406),(1351,95667175825457),(1352,15704383535),(1353,1711429987989159996),(1354,1094495120404332698),(1355,1657386792460615728),(1356,85766202433595),(1357,118211594215559),(1358,12322920480632667160623),(1359,99517681959056),(1360,586835264369518376300459712526),(1361,34156139337732942140547119),(1363,1094477526070542490),(1364,127558517203158),(1365,119311374540934),(1366,233104384835643),(1367,1094495120471548054),(1368,123623216985055448723996682),(1369,1094498968963555482),(1370,12987061823978179584025),(1371,531486882799247407),(1373,120410617782426),(1374,157236001456153),(1375,1094498968359362743),(1376,4169446099700664623133),(1377,36876591425269935727001638),(1378,4353913537139225280591),(1379,4353927050686886461514),(1380,10588980570453130428442),(1381,1053963273782313164),(1382,175926222979101),(1383,1630365194696540234),(1385,35666890743346461640540182),(1386,157236270161942),(1388,124259243778183),(1389,134702725243050),(1390,436897547735482390),(1391,118211594346631),(1392,3288653839),(1393,68916704768357243251392650),(1395,1558298803491651610),(1396,1396163716999209010),(1397,36875816580977688884953114),(1398,262466865186225991416331452422),(1399,1099011914909311159),(1400,8412701700842472407194),(1401,33249039104113354933354566),(1402,102815746965565),(1403,13577312604388730871887),(1404,61057026490673648194666635),(1405,492783700431071373973815463213487700410378),(1406,1094478076094898330),(1407,1094503917638303944),(1408,4501537037570334179345),(1409,4501537039220810121245),(1410,133605831123154),(1411,549504031027224598),(1412,531485235679551576),(1413,4353954081082018979900),(1414,133606435102930),(1416,36876222409333014964690992),(1417,15089887047995372142626),(1418,531474788171341871),(1419,1094495670428213395),(1420,86744818175206151246241818),(1421,4353724365611158675470),(1423,1062978719844090060),(1424,175932330344496),(1425,118761685926023),(1426,184174707966032),(1427,127558517178568),(1428,175926223003704),(1429,4243246565901516333082),(1430,111225344855148633803726895),(1431,1089990971155439762),(1432,4169432588352093806640),(1433,824256049930616982),(1434,124257230577833),(1435,116010826260627),(1436,15168102569),(1437,133605830877365),(1438,968374537145409671),(1439,531485235679551568),(1440,133604757135541),(1441,1414162722278776874),(1442,8965964399368870273158),(1443,133604757119154),(1444,11843327642267988451354),(1445,4058720595962793377809),(1446,986403780672577675),(1447,36876591425302374742835242),(1448,1288149352678916118),(1449,157235464585233),(1450,11806425149669825175577),(1451,13577312605488242499661),(1452,1288082825849298958),(1453,16617114724944771795730637837180223498),(1454,950361788171845811),(1455,193520556769309),(1456,968375087236817043),(1457,1540279456911474743),(1458,166077403401668465967513162643090413322274),(1459,522470889196552252),(1460,116009685147786),(1461,8966104026352293486731),(1462,96768768458887),(1463,4058499894839557144590),(1464,14352044302795322777610),(1465,128655075172406),(1466,119859250593819),(1467,118211594076295),(1468,4501528024874394255420),(1469,102266796204086),(1470,4169446089803314978833),(1471,15089733922307694616582),(1472,66496823744058005826723980),(1473,8194341087530390353080058890076174),(1474,35893516975676401759354345361062313998),(1475,14020966714976401629237),(1476,114852454386908296980693043),(1477,129207784677578),(1478,133606435029194),(1479,6457135138404014801035),(1480,117269494144196338226946082),(1481,792729753094414482),(1482,82211125134830995513655304),(1483,277331515939597768003812868140),(1484,96768768565387),(1485,4501537040870077562959),(1486,8670884054231241834631),(1487,14942272563556993163270),(1488,4353868498393434210329),(1489,13577312605488443883600),(1490,193140409413007300944476585990),(1491,1441187618846318617),(1492,391843957598208014),(1493,122105197422654854925770786),(1494,118761684885527),(1495,34156213156227836360982576),(1496,1099011912359174291),(1497,102816485294234),(1498,14020074998953057017948),(1500,12214722614),(1501,125358889861273),(1502,133606502392010),(1503,972895730301067417),(1504,531485235276636182),(1505,824254950485975175),(1506,133606435135701),(1507,96768768483463),(1508,1058449279075868826),(1510,175926223003696),(1511,190773455667310),(1512,3874140543242431954978),(1513,157786428866640),(1515,96768432914478),(1516,120960977551507),(1517,1058466873409495179),(1518,1819479540909793286),(1520,124258304319623),(1521,127558516859049),(1522,15168250022),(1523,163421989308510949497330810886),(1525,96768164479022),(1526,118761685434503),(1527,8929066404872709161106),(1528,7896026161564581511182),(1529,4501537039218662375472),(1530,10588980588047464284186),(1531,1058449279075721355),(1532,990912328638898323),(1533,101167351947411),(1534,15571107911),(1535,73450656103665879947215002),(1536,6369280803736156874078517545369659),(1537,8043600157041654235196),(1538,4169401058206027431983),(1539,129207784399023),(1540,1657386792259280973),(1541,1094478076094660755),(1542,120960977158219),(1544,1094477526137757862),(1545,70427603630808318149271692),(1546,100062068351030),(1547,8966176091094164095180),(1548,1026942225773822109),(1549,2150183021712667094620374800023562),(1550,14564245670),(1551,601707171482019217629267410998),(1552,31737992550599054865219624),(1553,66497856869826268782346380),(1554,133605830910133),(1555,157235464552465),(1556,8929061901822569136274),(1557,61146779990762332608114878655561531426),(1558,14430052502),(1559,96768768688297),(1560,125358889951436),(1561,71032730754029767500349595),(1562,103366643761299),(1564,238049569194001),(1565,1053959972763656298),(1566,968382783818088598),(1567,14020061488152765276189),(1568,127557845844085),(1569,972895730300936330),(1570,8412701704141543784598),(1572,103915862761628),(1573,98416425255046),(1574,8966135548799832473746),(1575,1094498968963571890),(1576,73450582456316567458594962),(1577,29058318350),(1578,8929066404873044705419),(1579,101167352111254),(1580,788210208669253766),(1581,124259243704455),(1582,15906611372),(1583,73450656243293413999018188),(1584,129204025663563),(1585,11031603344631304355874),(1586,1058442681200779430),(1587,11437499272096421175334),(1588,11843341150867578830886),(1589,1058470169796755610),(1590,15167774855),(1591,118761685852310),(1593,8670956114023967588506),(1594,1099011909875818634),(1595,1425454),(1596,9664061455),(1597,13577312602188029493265),(1598,1067482319471222954),(1599,1927607718643613793),(1601,102265051004955),(1602,102265051283483),(1603,157786428899408),(1604,981902378725728346),(1605,8412733228787166445736),(1606,13355951674954057474095),(1607,5234892847),(1608,124257096294505),(1609,4295352335),(1610,1089970077414260850),(1611,73146875099735434166681735),(1613,846779546095444138),(1614,98967590600768),(1616,986399381686542483),(1617,124259176595590),(1618,13490241673),(1619,133606434980006),(1620,133606435258534),(1621,102816753819818),(1622,101716571013289),(1623,15167963207),(1624,6862977020473640075402),(1625,842269349196808334),(1627,6510223377),(1628,15704383552),(1629,34458075653716626754568226),(1630,12322906976431257542726),(1631,68916852234211894783967389),(1632,1053962723422060682),(1633,102265051635847),(1634,119857237205085),(1635,73450324183863695800156299),(1636,101167352119471),(1638,120406858768467),(1639,7969961829223346929810),(1640,124256626532487),(1642,96768768532615),(1643,1711489367120158827),(1644,1058466873409249419),(1645,129758144512139),(1647,842273747645841542),(1648,990912328639144093),(1649,66497856761726133561598091),(1650,7527086821577518686344),(1652,10588940058398791647246),(1653,128105386918038),(1654,8929052890775627382838),(1655,8670996655769617359051),(1656,96768768655499),(1657,8929061902373466046630),(1658,6936818041062713122950),(1659,115459191160925),(1660,819708463931637777),(1661,100059182391311),(1663,14564270246),(1664,157234122432526),(1665,702640713217220636),(1666,119311374590104),(1667,1445705513467076655),(1668,103916131229846),(1669,4169446099150975918140),(1670,109412288189645163655348266),(1672,79172421288017),(1673,101167352135855),(1674,129207784276138),(1675,8412526041763293757582),(1676,8634098664021563957402),(1677,896305464738879200475201789994),(1679,792729752825946256),(1680,819740354534367366),(1681,85221816000646),(1682,103366643605651),(1683,7969961829223347151000),(1684,846779546095444141),(1685,124806650757288),(1686,8412557571359201657000),(1687,1026919682631073959),(1690,8929061902373466005673),(1691,4766930814040091064588401508540555),(1693,61057653792573687728021558),(1694,1058449279075877039),(1695,56826413423923039533088822),(1696,972895728824606855),(1697,1099011914909573335),(1698,1094495120471548039),(1699,123615100178949695544115210),(1700,990912328102273181),(1701,1058466323049701515),(1702,68915671624569631903293594),(1703,8670811983992216232071),(1705,1094478076094898346),(1706,1094477526137757831),(1707,68915671629080378624761991),(1708,133056611369071),(1709,8412710711340798935190),(1710,127557778587783),(1711,101167351849095),(1714,123615100178949695544049670),(1715,15705260155),(1716,6863017558368784269427),(1717,120410617364555),(1718,968375087236792467),(1719,8412557571909225906326),(1720,16242131067),(1721,128657491091546),(1722,8080516174183870578843),(1723,11437499272096421175318),(1724,8375664084311025746090),(1725,124806986391724),(1726,1094495120404078731),(1727,1288094920208867342),(1729,846779546028318867),(1730,1026919682631098536),(1732,828762948898177171),(1733,119857236893723),(1734,117657945956491),(1735,118761685459079),(1736,11585037196439035658266),(1737,96218407903275),(1738,117659959230487),(1739,12987597761681094877276),(1740,963872585039691799),(1741,2373324208112046637570628149190690),(1742,8966144560948835467414),(1743,27587070081730625902063692719007721929571882385414),(1744,4169401058206027210774),(1745,1094498966815842487),(1748,1441214007528095791),(1749,1441187618913443865),(1750,93696104717477773628850195),(1753,1941645),(1754,197919140020263),(1755,968367938397724810),(1756,6442835983),(1757,355810761995763734),(1758,33249039104113354933321742),(1759,157235464757270),(1760,409872649758679065),(1761,842272098311438490),(1762,15704383584),(1763,34156213124707037955538958),(1764,1441214007527989277),(1766,1058470172078858451),(1767,118761685672083),(1768,14942313113000029519938),(1769,1062978718434410635),(1770,128649974128655),(1771,1094498968963342483),(1772,16242262139),(1773,6126025545815589565057008316809254),(1774,85767141990461),(1775,10469892124),(1776,15052993577442286829634),(1777,1089933788496666703),(1778,117570950840354147607437327),(1779,129207784276011),(1780,1825612478804273427330400673480719),(1781,1589819052812550199),(1782,1058470171944280203),(1783,909359),(1784,4353868498393367126038),(1785,1058458625931436205),(1786,4501537040867929849903),(1787,909419),(1789,1876182),(1790,111234162448364260909916233),(1791,15704481888),(1792,1022419930287661190),(1793,122407096840666035289022479),(1794,12765696391493970444362),(1795,102816485187731),(1797,842269349196734606),(1798,83570333442072),(1799,2914878330610391531537),(1801,68916815309192502525001883),(1802,124258304204935),(1803,188572083085326),(1805,819708463931842614),(1806,1062978719373934731),(1807,828762946549137542),(1808,8634062617628936134794),(1809,4169450606599229636687),(1810,13614192566342427131918),(1811,12765628837499559862298),(1812,981863890114289680),(1814,85769423691837),(1815,1441237647028060207),(1816,119857237327899),(1817,34155733486838174628380719),(1818,827014672461802074852372824078),(1819,481935193209544718),(1821,1094492919501873287),(1822,7516577807),(1823,1089988768037789724),(1824,1089973376754573481),(1825,7932924193449842917440),(1826,8965959892469365686406),(1827,2028481148842970340628111674376226),(1828,12483256432),(1829,986374640459890766),(1830,11585325460900115079194),(1831,837722862441324602),(1832,289712427452832603640900894772),(1833,133604757151922),(1834,15385134047211947704394),(1835,15704481904),(1836,14630740080),(1837,16616688715104353277841031299877453839),(1838,15704367182),(1839,1445717609303212111),(1841,810742502202245148),(1842,98967590600816),(1843,1053962166686457949),(1844,544750745893543643508466991252),(1845,1094495670428688586),(1846,8965964399369407144070),(1847,1026919682966642856),(1848,73148424621736776397291639),(1849,70728875764939349811650614),(1850,279807698323392395756635029518),(1852,124258102993071),(1853,15704998011),(1854,1053944579600900150),(1855,1053944574902657067),(1856,102258474082319),(1857,837768498281513083),(1858,16241868923),(1860,133606435012781),(1861,85768417288270),(1862,85769423954013),(1863,14020579405408447873084),(1864,8965896792591458459712),(1867,986403780672282771),(1868,35667554925215056503955482),(1870,16241320023),(1871,1058470170803527819),(1872,981886983817609243),(1873,13577312603838505033745),(1875,124257096310953),(1876,8929282601847367581901),(1877,963853890657984601),(1878,14020579458185006104636),(1879,7895909108658951888924),(1880,1288082823701569558),(1881,11585104750433446281245),(1882,1414197357163462685),(1883,102262836715632),(1884,968376736571383955),(1885,68915671633582329186009230),(1886,1094492919300546707),(1887,129202415288454),(1888,986407080079843475),(1889,4058644027621966561294),(1890,8929174493463661822102),(1891,100949475383920686996774982),(1892,1026922431410167961),(1893,6936818045460759527558),(1894,55616380669045303061651592),(1895,13651140118578511626275),(1896,7416487435122425118868),(1897,85768417288256),(1899,120410617757789),(1900,133605830647955),(1901,837732760126152755),(1902,842270997188419627),(1903,1053963273782313099),(1904,8117553800062038524103),(1905,990912328974688403),(1906,111225344864161882050142255),(1907,11585393033590384214066),(1909,38884381549102805915778324874065657998),(1910,118211593953303),(1911,896305464738879200474060775471),(1912,1094503367077224661),(1913,14020034461607198728221),(1914,698140964632444992),(1915,11585253403306077151282),(1916,1058448728246075526),(1917,460568704797706042452098859056),(1918,15704383567),(1919,1032512722967784510947531915290),(1920,93696104969681552925835286),(1921,127558516924462),(1922,1058448727910498350),(1923,4058644027621966561297),(1924,104576584920183949532782618),(1925,1441254145809711160),(1926,193528878342224),(1927,4169432579004432842799),(1928,111225344864161880439529489),(1929,16309313647),(1930,15827837887833084313622),(1932,4390680909651254837295),(1933,19194404886),(1934,71949394461949440630149061548700000304),(1935,199569548689518),(1936,15167987758),(1937,227054452949009),(1938,100951763063952187199193167),(1939,1585329197751689295),(1940,1089987120515678387),(1941,1585329197751697425),(1942,1585329197751664719),(1944,68915745429563624255717533),(1945,1017914132845117575),(1946,123314123386405015691821122),(1947,123314603015258981840576578),(1948,4501537039220810055709),(1949,1860051525008474171),(1951,13355978699850960879658),(1952,292766964886224918),(1953,968374535333167216),(1955,4243043903368327520278),(1956,846786654278452288556441452559),(1957,7545358465595525062231156297523252),(1958,34156139337725794375401519),(1959,133048558297199),(1961,19194372122),(1962,1053962721878720659),(1963,133048558166097),(1965,13288939566),(1966,51684530623402246461054990),(1967,20439172595095621887412379549883031586),(1968,1058448728514699406),(1969,111230104142148397404127280),(1970,235851754471504),(1971,1058448728514699409),(1972,747675611052908593),(1973,4353940566983729340464),(1974,4442229025608407145265993475612694),(1975,13577312603837364183087)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2559923 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x992138c67304e1 0x12ac09142658b5e 0x1a0447d41238962 0x9c473d428f91ae) (w 0xc16339801284e3 0x6a09bc659026d 0x3463a401b8cb2 0x13f633b8eb48953)) (q (w 0x2a72214c6050851 0x17f4207456d8c0a 0x97e32d825e881f 0x3882406c67f1a35) (w 0x196c4f44811801a 0x1e60e480789107 0x38d224ac6770929 0x195c74c489f9dfa))) (q (q (w 0x25c62fe8dc69253 0x4fa4bfc1b11835 0x17f473a413f834e 0xd7633f835c935f) (w 0x12fa392c5ff0e49 0x19f41f444bf8756 0x171e2e38ab687d3 0x3bfa0c3c5ff030d)) (q (w 0x181401149b39ace 0xf1630083c48047 0xf7a4ccc6831331 0xe7434e43df8cfe) (w 0x1a7612182928cff 0xa02406c6011019 0x17ec58542818bfe 0x277e2ff89de936b)))) (q (q (q (w 0x189a4f4c00d198d 0x195c1e24627822e 0xf7e2ab83de878b 0x17407b84ab16ed) (w 0x28066ec859f033e 0x20b2527c5211a89 0xa941588c77178e 0x1d1c1d182991cae)) (q (w 0x23441c78a0112ba 0x52413888fb10d6 0x5b40b5830502d2 0x28063398d671cf6) (w 0x234252bc50b1e59 0x2f1c1824a9d8ce6 0x31da552ce7b1002 0x3b745b74ab98136))) (q (q (w 0x39ec35087fb0a7a 0x9c454e810d1402 0xa9472b47fb8ce6 0x1fee33988fb0ff6) (w 0x2b4629e82b11cad 0x2b4256bc95d0b3d 0xdcc1bd810d1baa 0x39ec1388a9d1402)) (q (w 0x772568c67311f6 0x29fc193870d067e 0x14c0a582cd0d6e 0x1d1c4ae872f0b3e) (w 0x5414c853d0746 0x21ac2588305154a 0xbb418483910c86 0xd646b3861b0d3e))))) (q (q (q (q (w 0xdec4858899021a 0x28041bc824106e6 0x31dc73d8271153a 0x2b4441688fb0ff6) (w 0x37820eecdd90ce6 0x37c4224833d0f16 0x1e8c49f83a11cae 0x14f448d895d0e8e)) (q (w 0xadc14a80870346 0x1a7c0ee8d8503ca 0x251444c8947021a 0xdcc131837b1216) (w 0x9c454e8a0106f2 0x23ec3fd8c771cf6 0x7763398ad1105a 0x1364131cc3118bd))) (q (q (w 0x280c5008abb0a96 0x1746b384ab0c86 0x23620eecdd903ba 0x3d2138c90b0d02) (w 0x33a40d141818302 0x1a065708324860b 0x682386c2991085 0x17a44f547fb8d82)) (q (w 0x2382421c471105b 0x275c42c4a018cee 0x14a42a885650a9a 0xb2e165864294ff) (w 0x712552c51115e5 0xefa568c11f023a 0x682572c6a102a2 0x1d223cac4f10f2a)))) (q (q (q (w 0x2c2e1c18bcd0aea 0x2d62587c48909e1 0x2c7a2c9c3830b26 0x37bc63b4b1d8bf2) (w 0x211407e88c8963f 0x2f2e7348194976f 0x2f565f18217185d 0x31da5efc0fd1b7d)) (q (w 0x200c2784be39c16 0x362c5648a5a9007 0x12bc170864494b7 0x2cce1058b3285c3) (w 0x2fa6004800d0145 0x31e463b8235052d 0x26c5f14c0f810e 0x303e0438c0f1837))) (q (q (w 0x245449f87ff0f0d 0xbbc1664c37925e 0x311e25e877e859b 0x3c1a1fac68307e9) (w 0x24544a0882b1a22 0x24bc48a893f080a 0x31e44ab872898e3 0x31d619e878a8e53)) (q (w 0x14e43d289fb0981 0x320618c8b288983 0x164264cc38312c1 0x2f4c0d04591856a) (w 0x32d6238885e993f 0x1d3c34389b91e55 0xac451383a310a6 0x326664c88f4998f)))))) (q (q (q (q (q (w 0x332e1c1838f10b1 0x3972669c5571225 0x337630c861508e2 0x1792588c3831621) (w 0x13e2132c5df04ca 0x23524f3c32713ce 0x23fa673c8bf0cfa 0x2392674c8d70cfa)) (q (w 0x356a67ec9330d06 0x373431f4d0f8956 0x346e33b883a9a23 0x23ba68ec67711c5) (w 0x3a12698c8fd08e2 0x2daa42ace7b10aa 0x19dc46d4b6b8832 0x97c4fc8ab49a67))) (q (q (w 0x312c0698ed11a36 0x106429f8ebf0c8a 0x16745c683d100ba 0x3a14500896b18be) (w 0xedc73d89cf0aa2 0x172c42a83bb0772 0x97e73d8e850f4e 0x2f843d584191c3d)) (q (w 0x273c742859d171a 0x97c5bd83b71cf6 0x14fe290850484bf 0x1adc5f0c0990345) (w 0x52e0a6814b03b6 0x52c2bd8de50341 0x52e19e81c30d66 0x31dc0a58cc916f5)))) (q (q (q (w 0xe8414c82af0556 0x235c66583a31ebe 0x11243d78751130a 0x280472484711a3a) (w 0x216446c88791a66 0x154433b88e51832 0x235a0a5c25f139e 0x5363d78751159a)) (q (w 0x1746cc826d1569 0x275c6b5830484bf 0x12ac2948b231a66 0x3dc28e8e85139e) (w 0x3a1412f84ab1ab6 0x15ac5008e490aa2 0x273c33b88e51832 0x1ac42bd425f9a36))) (q (q (w 0x11c404a8099017e 0x2c8c699887b01ee 0x14742558b6b1ab6 0x14a473d85511d0a) (w 0x280446c88791c92 0x239460c856b02ee 0x5a136c9cf0cee 0x26143708abd00a6)) (q (w 0x237455a87af0ea2 0x97c136805d1b32 0x236443c8d1d1a36 0x52c46b8a010676) (w 0x1ad200bc6770aa2 0xc8c1c582af0192 0x1d4439b83a1074a 0x112446d425f8d3e))))) (q (q (q (q (w 0x261412f819e8d6b 0x17408686b50f5e 0x3474742861b04da 0x235c500833b10f2) (w 0x2dec33b85511c92 0xd54741824f06a2 0x97e0a5801706a6 0x68c02e80f71a1d)) (q (w 0x1e8c35a426d906e 0x2dec12f826d12ba 0x3a142b5801706a2 0x239472489cf0aa2) (w 0x5e33b8a010296 0x5c42c814d0d69 0x1544500814b0676 0x3a0a00bc6771c92))) (q (q (w 0x52e0e981cd03a2 0x2bfa0a6c4711c91 0x148474285250cce 0x1374682425f9cf6) (w 0x39ec7428c1704be 0x39aa12fc4dd0296 0x3a1412f805d19de 0x52c73d89cf002e)) (q (w 0x35c0de864484bf 0x1064282854b1896 0x9b673584ab1646 0x11602281810289) (w 0x28020c0caa51a35 0x34cc1ff8e4912b2 0x39ec2ce8e848d6b 0xffc35081808dc3)))) (q (q (q (w 0x1120c0ca011a66 0x116313811706a2 0x174500814d0301 0x3a1400b825f04da) (w 0x6064e78e7b1a66 0x604313c5cb10a9 0xf0432881bb008a 0x2c1431f8645189a)) (q (w 0x3a1412f814b0dc2 0x152c73d84190826 0x3b62022c9cf002e 0x152c02281818b3a) (w 0x273c73d8e85002e 0x1e2407f84f8808b 0x17434f86b50eea 0x122400b825f04da))) (q (q (w 0x11425283c10c4e 0x39ec0a584131d0a 0x1d4a370cd1b139e 0x4345bd875386a2) (w 0x3afc3ba878909f2 0x9b402e869f0d6a 0x122420c801704be 0x12941e086270962)) (q (w 0x52c2098e85008a 0x11637089cf1cf6 0x1a7c699814d1741 0x39ec12f826d00ba) (w 0x28047428017139e 0x19dc42c414d9a36 0x170c0f881b884db 0x28745c68a751866))))))) (q (q (q (q (q (q (w 0x15345ec86278b3a 0x39ec0a683c3008a 0x5367428017139e 0x3a0c32883010c81) (w 0x1cac01780390286 0x29d424681b91d92 0x16747448a1d0c4e 0x97c0a58e7b1d0a)) (q (w 0x273c5ec854d029a 0x2e3a00bc017008a 0x2a3c5134045848a 0x25bc2368de08297) (w 0x96c359414d93b2 0xe84100869b170e 0x188c34b425f8746 0x12364fd8a890d4a))) (q (q (w 0x128c311c3e51bc1 0x11c401184491e5a 0x1d3c4dc8747054a 0x25fa313c3831b52) (w 0xd841af805904a2 0x9661f082588d6b 0x239a370c0d905d5 0x29b23bac8e90bf6)) (q (w 0x10142304855979e 0x1b44360817892ff 0x5e63548967144e 0x67a368cd8b1d41) (w 0x21c60d4a0197ea 0x217c1c088ee954b 0x24344ab8138956b 0x2dae47e889d1292)))) (q (q (q (w 0x185a5c6c4751e21 0x1a1c29c4b8f854a 0x1d3c52189b90c2e 0x2e861d28bf30e9a) (w 0x1a9427b844f12dd 0x25743d186f50f12 0x14e412c89d8979f 0x1d1c3d183a30742)) (q (w 0xe04379895d0dd6 0x305e54a802a97eb 0x14da083c1071b59 0xb5c0ee4c1b8912) (w 0x1a2c5c14cef9bb2 0x4ac5ca4b839ba2 0x13a41f286d30a2e 0xa142c787250e46))) (q (q (w 0x62095c08d054e 0x18643ee86d51392 0x374436587bd1b6a 0x262430c40199bc2) (w 0x216a365c3e507ce 0x6479587af0272 0x1b2c428886710ba 0x4aa00cc2a7011a)) (q (w 0x26e40c88f2b0ac2 0x64142872312da 0x234153886710ba 0xa0c5b886cc8033) (w 0x17bc02889f300ea 0x327c3d785f10bd2 0x643e086650406 0x21b468182a7011a))))) (q (q (q (q (w 0x1b2c61540198156 0x1d64dd831e80a3 0x154479540ab93b2 0x125c1e6412b9372) (w 0x14dc01080530922 0x272c4bf845d14da 0x142101c4051432 0x25ec3e882f3067e)) (q (w 0x1463e9814b17e6 0x52e2ef8aa10bc9 0xf022f2c6670b75 0x2fe2332cbc50f4e) (w 0x14ea365c4a71832 0x23409c453b82ba 0x19a4271408d8546 0x253431789248547))) (q (q (w 0x35c42d485a31262 0xce410c8d2c8c5f 0x331a366c5ad066e 0x2343ad46d388fe) (w 0x238455b89408f4f 0x2ca44af8ad4924b 0x26ee0048c969313 0x33f2076c2a501d9)) (q (w 0x217a4e4cd7115de 0x19ac45b4aa18bfa 0xa6469448b79d7a 0xe941bd8ccb18ee) (w 0x6825b8c3a11c5e 0x1ebc4c28c571572 0x7cc3d980b30892 0x138c436886510be)))) (q (q (q (w 0x31da5cac14900c2 0x2fe62ff8bc583de 0xdec50b809b10bd 0x31dc11d82a506ea) (w 0x7cc62b8d6f0f66 0x1840eb885b10d2 0x21b42718bf9172a 0x13b463b423b85b6)) (q (w 0x370c1bc81cf0482 0x138c5fc885b10d2 0x13b611d8a0510da 0x5240598cb50af5) (w 0x3dc436886509da 0x1f4a276c23b0666 0x1e8c4378e9d0ce2 0x21841cd89d91682))) (q (q (w 0x349406b8cf71d5e 0x2da45208eb90d8e 0xccc01b84ed0f66 0x21942718bf90476) (w 0x3abc055423b90da 0x21941998d6d0226 0x8ec42d8ccb10da 0x28fc307813489db)) (q (w 0x142c055460f9462 0x2fe43078e3f1b9e 0x13b462582df066e 0x216c665886d10ca) (w 0x2411d826d10b2 0x2fec59b8cf7001a 0x7b45cc8e1e8157 0xe8c6d4829918ee)))))) (q (q (q (q (q (w 0xaf41b0873b0e8e 0x332c4368333066e 0x8ec136885910b6 0x31da276c1490156) (w 0x36a414c86c79732 0x1ecc0c28a418746 0x8ec42d8ccb10da 0x13b407b81490156)) (q (w 0x218a0c2c23b1986 0x2df44de886b18e6 0x219440c8d030562 0x189a276c85b10da) (w 0x2d0642f8c770bfa 0x1a403384ed013e 0x219442e885110ce 0x31da033c85b10da))) (q (q (w 0x29242e98999102a 0x178c537886b10c6 0x21b40388db300f6 0x61442d80671996) (w 0x26aa038c23b10b2 0x21b4689831f057a 0x216442d826d1996 0x217a03dc21f0476)) (q (w 0x2d02276c5ff0c4e 0x2144433807100f6 0x219442d886d10ba 0x13b2038c23b10b2) (w 0x21b442e885110ce 0x219442d823b10b2 0x13b65128c7680f7 0x19c038806f00f6)))) (q (q (q (w 0x19e11d8859030a 0x1d3c20c812b0a99 0x26645e6886b10c6 0x206468182b116fa) (w 0x2164665886d00ce 0x219442d81850476 0x38fc2e28ca880cf 0xa6408f84a31462)) (q (w 0x7b42cc8a6b066e 0x17f4238862718ee 0x19c3d98d5f10be 0x219c11d88590156) (w 0x21b4432885d10a2 0x2e7463b406790b6 0x189c04383c300e3 0x217c2bb89590bfa))) (q (q (w 0x218c2a8854d07fe 0x214443389bd0a72 0x2864436886510ba 0x2f343a789b90e8e) (w 0x32d41ac8cc310b6 0x17203dc86d10ca 0x33dc32d81370956 0x17ec5498a31198a)) (q (w 0x2194661807b10d6 0xd64033885710da 0x2f343a489fb0706 0xf6c1d8407b90b6) (w 0x256404c8f2d012a 0x2f641ff885f0aee 0x217442888670aa2 0x2ae05f886d10ca))))) (q (q (q (q (w 0x2ac095c44910bd 0x1d3c4dc87471432 0x2194436885b179a 0x2c2c543886e830b) (w 0x1ecc0c288630da2 0x2f343a3873b00f6 0xd64033885710ca 0x27b203dc85b0706)) (q (w 0x2a1c595873b0c12 0x182c45941858cee 0x2ca45a885390632 0x15d43a486f30f4a) (w 0x2924368818510de 0x215c436886510c6 0xe0c33b835900ce 0x1484557418590b6))) (q (q (w 0x182c2bd423b822a 0x2aa1d8c6770c1e 0x25741d889bf0f46 0x196c2cf810d0dee) (w 0x2584419823b10c2 0x19c42b886d10ca 0x2ae0c2885b0706 0x218432d8aa10c1d)) (q (w 0x135426c866f07da 0x33dc2a58abb0ae6 0x219425880ab0292 0x19c42b885b10da) (w 0x217a055c1850cee 0x3d1c19e86b302ea 0x21b442e885110ce 0x21bc09b885b0cee)))) (q (q (q (w 0x28220bac06710ae 0x434419805d0a42 0x2ac0ba80f701fa 0xaac157806710ae) (w 0x2ae0c2885b10da 0x20640558bc70f65 0xa6415282b118ee 0x1ee42d886d00f6)) (q (w 0x21bc25782d9168d 0x215c32d865900ba 0xabc1558bd08157 0x260c1a38f6d07ca) (w 0x31dc4b1886b0bf6 0x4341bd82ed1bea 0x21841b98dc30ce2 0x3b8c070886f026e))) (q (q (w 0x15446628cf70ec2 0x216c436886510a2 0x21aa0bac06710ae 0x36a45498c7712c6) (w 0x216c436837306f6 0x19c45508a3e8477 0x8ec4d1886f026e 0x1ebc3d2875113f6)) (q (w 0x21b443281750a72 0x2164004806710ae 0x268c6e1417580f6 0x2442b81370156) (w 0xec665a886c8477 0x5d60ba859990ca 0x219465a8aa1167d 0x1984282462790da)))))))) (q (q (q (q (q (q (q (w 0x196c09b805d0c86 0x35c06f88630c4e 0x215c0ba80dd02d6 0x4de03d885900ce) (w 0x12ac28f8a9b1839 0x3074591417587a6 0x2002313c3d31536 0x17944d0896b0c7a)) (q (w 0x388c42f48158cce 0x329c2e2886b0bd2 0x5c440a8c430b82 0x29241e9886d10ca) (w 0x5d63d9862702ea 0x196c32c805d10de 0x32d45d0462790ae 0x31dc15285ff102b))) (q (q (w 0x216c43688651342 0x199c27d88330682 0x1ecc42b885b0a42 0x1ec42c81370c4e) (w 0x335463b44fb80ce 0xd045d08299054a 0x21b428381191066 0x2164313885710b6)) (q (w 0x1ecc1d8806700f6 0x166a4ccc865026e 0x5d42e185ff1e0a 0x1e041e98c431332) (w 0x1ec42c886d09f6 0x5e20bac1370f66 0x19c4294885f0562 0x21bc25c88191a06)))) (q (q (q (w 0x21744288ca71a9e 0x216442d886d10ca 0x2a8a0bcc1f110c2 0x244028868b0d12) (w 0xd1c435817918ee 0x214440c82b10da6 0x14642d886d10ca 0x16342bc8df11705)) (q (w 0x2144433809b021a 0x189c42b886510ba 0x19c03d8859026e 0x21aa048c85b10da) (w 0x5e40508f69068e 0x1440488c7703e2 0x219455083b110be 0x1ecc42b885b10da))) (q (q (w 0x1ec42c81370c4e 0x1460ba886100ce 0xcfc2478b131e69 0x2fcc51384770f1a) (w 0x19cc2fd834712ce 0x17fc048885e82f3 0x5e44358d4f18ee 0x219442e885110ce)) (q (w 0x1ec42c862710ae 0x5d4430848900ce 0xd401d8f690786 0x216c09b87b300a2) (w 0x6ac0a2409190da 0x24468187ef1066 0x1441e18039005e 0x1ecc033885710ca))))) (q (q (q (q (w 0x1460ba8861026e 0x142c2cc8deb12dd 0x12240ba886100a2 0x146432806710ae) (w 0x19cc43786fb10d5 0x198442f8b9b0ce2 0x2164313886d0a16 0x219409b806700f6)) (q (w 0x197c37d409180a2 0x19cc437886b12d6 0x5242cf41758ce2 0x259c51f86c119ee) (w 0x1ec42c862710ae 0x144432813700ce 0x19c4586886e82f3 0x17f40bc867310d6))) (q (q (w 0x1ecc591886110da 0x5e225cc051026e 0x218443685fd02ea 0x4dc3d980911646) (w 0x19cc53d409180a2 0x246048885e82eb 0x3d40bc881d1329 0x2c8c0a184b910c2)) (q (w 0x20cc017803900a2 0x31dc2ff8ba10682 0x3da41a3886b1316 0x1ecc04880350076) (w 0x216409b862710da 0x19c42b886500f6 0x32a4437405190b6 0x142c3338b9b0ce2)))) (q (q (q (w 0x3da41a3886b00a2 0x1ecc04880350076 0x216409b862710da 0x216c033886500f6) (w 0x14643283b110be 0x1ff442c8af51525 0x19cc42d87d3026a 0x1ee43685e90bf6)) (q (w 0x9b443782471439 0x66c22a40918ce2 0x32c35c87650f06 0x147a07acae70a6e) (w 0x3d209bc4151862 0x8409b88631492 0x272c22e85770786 0x217442888691432))) (q (q (w 0x219423885fd009e 0x33da07ac3ff10de 0x112409bccc50956 0x219403680f50f46) (w 0x1a7c42f805110da 0x1964437865b00ba 0x3c7207ac06710ae 0x5e63148299056e)) (q (w 0xe8c0c28a411529 0x31dc0bc8ccb10b2 0x196443788690e36 0x11243d7875101ea) (w 0x19c42b865b00ba 0x217c436885b00a2 0x2ef4435417990ca 0x20645c68ea30bce)))))) (q (q (q (q (q (w 0x11243d48a4302f2 0x21bc436885f0bfa 0x19c42b80f50cb2 0x33120bcc86510b6) (w 0x3d40bc85511cd6 0x196c32c805d10de 0x19e033885710ca 0x246339809110d5)) (q (w 0x21ac33a841910c5 0x11c42fe807b147e 0x19c432886d10be 0x1ee028806f00da) (w 0x3d614c82a517ad 0x331420c886b068e 0x216c037806900f6 0x21b442f847100a2))) (q (q (w 0x290203dc06710ca 0x33142a6816d1996 0x1d4442d88650aa2 0x14403d80910eb6) (w 0x19c436885f0bfa 0x19c03d8091147e 0x14442f85fd08e2 0x2062028c86d10ca)) (q (w 0xac463b88590c52 0xe947178b290532 0x14419d885b10da 0x1d3c4dc812a80cf) (w 0x21b4432806700f7 0x266c05586268257 0x20cc43580fd0bf6 0x52412181dd10ae)))) (q (q (q (w 0x32ac17e834b06a6 0x2ae028886d136e 0x78c42f818d1031 0x215c1ab80fd0426) (w 0x14419d885b10da 0x397c5b841799066 0xd3c0c2ce6310be 0xcec42d886d10ca)) (q (w 0xd540c2418d80a2 0x21b4432818d02f2 0x2ac028833b10b6 0x2a4c43541798256) (w 0x1d241bd8a4b13f6 0x216c4368b711b06 0x5e43d980510676 0x17ec2c641858256))) (q (q (w 0x196443580fd010e 0x90c42b88331d76 0xd54106886f1ae2 0x2ec46508c35069e) (w 0x1ecc0c2839b1cc6 0x21b443480ab02f2 0x4ae09580510cc6 0xcec4328e3310bd)) (q (w 0x4ac63b885b00a2 0x1ec1d0412b90da 0x14419d886d10ca 0x1ee095885b1996) (w 0x1d1c4ae8aa50341 0xd3c005885f16e2 0xcec42d88690696 0x5bc3d9814900a2))))) (q (q (q (q (w 0x2194662854d17b2 0x398a095c07b0aa2 0x20cc5b8835306aa 0x266c3e980fd0e8e) (w 0x524028833b10b6 0x15444328cc50a9a 0x2b5c430417980f6 0x21bc1d08e6b0e8e)) (q (w 0x2a840bc86710d16 0x5bc09588570c4e 0x14419d885b10da 0x33142a6814917b2) (w 0x4ae03d855110ca 0x1745438e6b10dd 0x1b7403e8f350222 0x7406280050d72))) (q (q (w 0x6840cf836112de 0x1d3c4ae873b1372 0x332c42c80670e8e 0x13c048816d0b32) (w 0x216c42e885110ce 0x33142a681490ac6 0x24603d855110ca 0x1d1c4ae8b5310bd)) (q (w 0x4ac40c82b1074a 0x33142a681490122 0x21b4432807b0aa2 0x1ee028833b10b6) (w 0x382c75d820d1cc5 0x26c63b80ab0123 0x228c7618819010e 0x21b44348aa110be)))) (q (q (q (w 0x1ec03683ff00a2 0x2ae4368865196a 0x21c04d809118ed 0x217c4518ec31032) (w 0x1ec1ff88690b32 0x2a8402880ab136e 0x17fc5f9409190da 0x3c6442f40ab854a)) (q (w 0xa942ff881510ae 0xdd41cd8cb318ee 0x52403489b700de 0x14419d807b0122) (w 0x316432886d10b6 0x3141a881a900f1 0x17fc40a80191032 0x99c6598c77054a))) (q (q (w 0x1bc03483750736 0xcec42d886d10ca 0x5244db835900f6 0x15da00cc0510122) (w 0x1d1c42f8a19181e 0xd3c1948e6316e2 0xcec42d886d10ca 0x26dc6e1807b07fe)) (q (w 0x1e602880910292 0x3161d881370a71 0x2ba402e8dcf05ce 0x1d1c3a7872f1372) (w 0xaf4335833b10ca 0x2440a489b71b86 0x44603c885700a2 0x17a42eb823b1e3d))))))) (q (q (q (q (q (q (w 0x87c3d986730bf6 0x326c40c81e310d6 0x31dc1bd8e631a7a 0xe845b882990562) (w 0x1e408883a51c5e 0x2440a489b70032 0x14419d885b10da 0x21ba00cc07b07fe)) (q (w 0x2a1c2a185451802 0x144331814902e6 0x216442d8ccb00f6 0x17203cc01904da) (w 0x190c2448499018a 0x1d1c3c2866310ca 0x332c1d0874f1372 0x14419d885b0032))) (q (q (w 0x316550875a8123 0x1eca088c4a91425 0x6c02e81111b1e 0x19ac33180c50cb6) (w 0x332c13683a10ea2 0x216c028833b0032 0x1e4048401b90da 0x1744378111134e)) (q (w 0x19ac331865b0cb2 0x332c1d087470e76 0x14419d885b0032 0x31442b801b1066) (w 0xcec43683a10ea2 0x9b442d8ccb00a2 0x2b4461e401b8032 0x3cb41e18eaf1886)))) (q (q (q (w 0xffc335886d12b2 0xd2c1a78e6300f6 0x1d3c4dc87471432 0x219400d83510742) (w 0x6466580510676 0x86a00dc85f10b6 0x158c2b083db09ca 0x11244ac8f2d0b02)) (q (w 0x26e442f85fd08e2 0x19c3a3874f1432 0x64665826d0036 0x14419d807b07fe) (w 0x219c432886d10b6 0x72c54f401990ba 0x12c416c86448037 0xe94340883680a3))) (q (q (w 0x19e3a889850e6e 0x178203cc1171375 0x26c429c407b98fa 0x246304860b0d36) (w 0x3164cf8a8b0d09 0x31414e82a11975 0x198437d40c5991a 0x4ae1c18b188223)) (q (w 0x4de1718a2b1845 0x21fa0b9c6670fe9 0x1e843a280130b8e 0x273429b41798f62) (w 0x636165866e830b 0x3a20cdc4ab0081 0x31ea074c0870516 0x203444c420d8ee2))))) (q (q (q (q (w 0x215210dc1b1036a 0x8ee49f89151b8a 0x1e2c31287eb1e95 0x17a45a185d50fb6) (w 0x1d6c3618aad1506 0x9b61c189b50bf6 0x9b43128e510c29 0x290c5a185d50fb6)) (q (w 0x1d6c3618aad1506 0x10ac1c189b50992 0x9b62fd85e9026a 0x10ac13683e30449) (w 0xe7c1a38615067e 0x1d6c3a88aad1486 0x4d41c189b50992 0x1b62112c5fb0bd2))) (q (q (w 0x22e0d1819f0116 0x1d7a136cd9712a9 0x7f44bd855308da 0x259c4dc843100fa) (w 0x22842b28f5e8517 0x23fc4a1894d121e 0x15da165c91f117a 0x3d7c3bd8551181a)) (q (w 0x5a448f809b0e2a 0x35c4165886f1d0a 0x250c4a6890f1142 0xb2e45e88ff054a) (w 0xb2c3ad82090271 0x243c45085ff054a 0x23fc45e80af129a 0x154459284608413)))) (q (q (q (w 0xb2e2a7854b07fe 0xffc3d18f0d0a8d 0x5240d08ec312ba 0x8244aa42e38596) (w 0x160437682588413 0x15944b38b031e72 0x1f4434986168653 0xd4e7a78954868f)) (q (w 0x23fc04382990a79 0xdec69b8f61141a 0x253c5e4896317de 0x824120800d01ee) (w 0x1564572891e86af 0x35c449c886f1336 0xd5c0a486e902ca 0xd5e00380f7015e))) (q (q (w 0x11c430b86930745 0x255414c88ff0892 0x1d1c3d187d10c52 0x356458087d31062) (w 0x82407b80af123e 0xd5e1ab89531bb2 0xdbc1bd83a311fd 0xa5c14c80371896)) (q (w 0x1d1c0a480870526 0x2bc3e9899b0b1a 0x37646ac80f70412 0x2b142458c468527) (w 0xf8448f80990862 0x24e459f8b090aae 0x1e8c4a9894d1142 0x266c2c680530fa6)))))) (q (q (q (q (q (w 0x2fc40880af1bb2 0x3dc6ac83570f5a 0x1f4c3d1826c86df 0x7545a7426d815e) (w 0x24e45cf852f0f6a 0x2bc4a9890f1142 0x17a44aa43b19bb2 0xec42a683ff0bae)) (q (w 0x9b454181490aa2 0x546ac86a91336 0x376407b80af06de 0xd5c149821f12a6) (w 0xdc018898a802b 0x312c06b896284db 0xd5c00a826d0f5a 0x3ce200ac9430412))) (q (q (w 0x2b6a136c5fd08e2 0xd4419942938486 0xdbe32984da86af 0x69624981050349) (w 0x14e21d8c4e708c5 0x1d1c3d183a3068e 0x2e6c23883b0868f 0xad415b8c948763)) (q (w 0xbf44fb43e38412 0x2bc2ab8a3e88ab 0x124e6b2807c8917 0x2c4c4da82f70b01) (w 0x30844bd44998f16 0x260c102890f147e 0x254c3e987d1152e 0x23aa254c94d015e)))) (q (q (q (w 0x95c69e81c3070a 0x814306869706f6 0x816104894d1142 0x185c3498a2711fd) (w 0x95e05787d30fa2 0x21cc17b83a111fd 0x1d1c12b82050d22 0x25ec26187d30ffa)) (q (w 0x243c6e885630952 0x8164a680af147e 0x160419d833d19d9 0x95e10480af11fe) (w 0x1a4c12b878b11fd 0x378410286130c32 0x1f444a6890f1142 0x8160578a3f0fa6))) (q (q (w 0xbde3b78975123d 0x23fc17b82570f15 0xf9430986190d26 0x22842b1820507b6) (w 0x26fc3e987d1129a 0x2bc51f897b0d52 0x255424584a90b9e 0x289c3498f62840b)) (q (w 0x28fc102829911fe 0x3d5c05787d30fa2 0x3ca212bc017040b 0x247c23882cb03de) (w 0x21c148896305fe 0x34f434e82431aea 0x8146ec8d7104ae 0x3d9212bc9550412))))) (q (q (q (q (w 0xe8c429874f0d0e 0xa6410288ff12aa 0x247c6f1837b04ae 0x247c79183468597) (w 0x20c44aa88ff196e 0x52412b829907c6 0x8246ec82cb1792 0x15944e242f7840a)) (q (w 0x353c418891f068f 0x1bd435e832703ae 0xb3c46a810d0b3e 0x1ba40a480af05ee) (w 0x21bc1218371057a 0x37641658bc902d2 0xbde1028d710412 0x5a44378149068d))) (q (q (w 0x8246ec82cb1792 0x50a1a3c2051ae2 0xb44f1884f0a42 0x20c447f8d4f03ae) (w 0xa646ec8209015e 0x32ac18088d5002a 0xd1c41883e3059e 0x1ba417b892d123e)) (q (w 0x90c1658bc906e2 0x8146b88dd90412 0xd4c102801704ae 0xb6043853c802b) (w 0x35e2057c1f11a9d 0xd6c458414384ce 0x250a102c99b0b02 0x50c1b84015802a)))) (q (q (q (w 0x50e0f782911a26 0x170423085c51301 0xffc411803508ea 0x99c3c882b50e0e) (w 0x21c47c82131a5a 0x17f414882991316 0x90c47e81ef11de 0x21fa104c1ef09c6)) (q (w 0x50c06b8bc314ea 0x90c10489f712c6 0x8260328ef48287 0x7bc14887910575) (w 0x1a404f8d13195a 0x17140744257944a 0x95e12b887e81d3 0xb2e00682b50145))) (q (q (w 0x95c165834b1939 0x7bc5128291195a 0x35ec65142579a26 0x7bc20d82391a26) (w 0x170a12bc257048a 0xe40188cb11af6 0x27dc6898257000e 0x186212bc14303de)) (q (w 0x1aa43e889bf01d2 0x542fe84751e76 0x23f441188ef0532 0x8e46588291056a) (w 0xb44679834f193a 0x95c46b81ef001a 0x3a6508814319d2 0x18541af868f0c61))))))))) (q (q (q (q (q (q (q (q (w 0x22cc3e886c30fc2 0x17142ca8f3b0eb6 0x17042e1821f0bfa 0x21fc01c8bc311de) (w 0x332447e80450532 0x30a40e581cf0696 0x235c0f780e905d2 0x33a400a8257057a)) (q (w 0x3a64548a110286 0xa446688219046d 0x285210cc1ef1992 0x85c7378c9d04d6) (w 0x32a42ce82d30432 0x86612b81ef11f2 0x30a46af80451895 0x23e43fb82d105fa))) (q (q (w 0x50c10c825703de 0xad45f482e8846f 0x95c5128237039e 0x8de0a182190ec6) (w 0x39bc1688e431851 0x23e43b18237048a 0x86412b814303de 0x8e41a787f68287)) (q (w 0x50c664829105fa 0x23e412b821901d2 0x3322074c8a903de 0x166c3cf82890cd2) (w 0x23ca0a1c8a901d2 0x23d42a7847113ea 0x7bc4778ca30a02 0x166c47e80f71cf2)))) (q (q (q (w 0x30a400388a901d2 0x29ac006806b00de 0x3a40f788d70286 0x3a9c66a41439152) (w 0xdb469686cd19ea 0x23e40a1823506ce 0x3a42cd879f03de 0x106c65141439152)) (q (w 0x23e41a58e6f19e2 0x39e44fb803903de 0x166c0a18d13166a 0x328a0a1c8a901d2) (w 0x103a10cc1ef023a 0x23bc411820d841a 0x86443f809f046f 0xf0c3cf85c511fa))) (q (q (w 0x3a42cd8f331cf2 0xa4414c8a25010e 0x86645481ef0286 0x327415a823711f9) (w 0x86462b89f705fa 0xa445ea80870532 0x17141e18143144a 0x7bc2cd879f1cf2)) (q (w 0x2e8a0a1c0e91152 0x17140728f3f14aa 0xcc2ca873311ae 0x87c43f8cd1006a) (w 0x22a40f7829119e2 0x23f40a180e911f6 0x147c6bf88f08067 0x28643e9897f11e6))))) (q (q (q (q (w 0x1f743e883c3130a 0x17143368c7b041a 0x83641188fd08ea 0x103c50c87d1152d) (w 0xa3c10687330786 0x84c15d82671aa6 0x32e447d82990512 0x11d4454814301d2)) (q (w 0xcc41188ef11fa 0x11d45f480e91972 0xce41188ef11fa 0x32e47928c390ef5) (w 0x23f4477847501d2 0x33241448c5701ee 0x83645488230066 0x103c3e084e511e1))) (q (q (w 0x23cc4df87a3152a 0x309c74886f712ba 0x327447a83051602 0x8241478069041a) (w 0x357c70f82d301ee 0xcc6898c571822 0x7bc4778be911fa 0x50c07488fb1152)) (q (w 0x13fc33740339046 0x84c3998d130c72 0xaec7538b33042e 0xa5451282610286) (w 0xce45481ef0066 0xcc411808f11dd 0xb4c1a58d128067 0x22a415a82b7193a)))) (q (q (q (w 0x1f22104c0330286 0x23f42f485d518a6 0x32e4043821f11f6 0x27dc07b80e903ba) (w 0xb7c20d8ca30b2a 0xa44678814310fe 0x8245e381ef052a 0xdd2019c8a90066)) (q (w 0xffc10f854d19ae 0x50e2f48acf0baa 0x344a104ce0d1081 0x297c613420d857a) (w 0x329c00a4217811e 0x8de2ab89d08433 0x95e2a985551115 0xb1c633827506bd))) (q (q (w 0x180c11481d884d7 0xafc16280c483b3 0x7644f98a83058e 0x316301875b0d52) (w 0x98e2b5856904c5 0x52144cc4f0029 0x404469428f8aea 0x191400a4101909a)) (q (w 0x17841ff8f5c857f 0x261445642c58bbe 0xb3e24888968597 0x259a174c9ef184d) (w 0x268c6ec42f78ff6 0xc06006800903ba 0x289a1a3ca330029 0xd4e47488fd132e)))))) (q (q (q (q (q (w 0x29740c787fd1711 0x20da1adc6770fa6 0x1e8c4c287851e92 0x31da1b3c10d0f5e) (w 0x26c17b43e392c6 0x19cc42542f78c0a 0x106e339891a881f 0x217a23ac40512a1)) (q (w 0x210446288db14ce 0x25441e289368917 0x6cc0d7871e8953 0xe0c1b044b98362) (w 0x55c0d244e582ba 0x13ee1c88d2a834b 0x804163833d0d69 0x116c2298ad289ff))) (q (q (w 0x3fc2888bcf0346 0x321c613445b8d4a 0x27c57c454388e6 0x15a650a80148aab) (w 0x215c46585651011 0x522bac8c511a6 0xb4c00a44ab8956 0xb5e16b801485a7)) (q (w 0x5216cc2d90029 0x190400a45998ca2 0x178631f80148bab 0x52304c6430029) (w 0x186c32a459d8b3a 0x18364d180148c17 0x522cdc61b0b35 0x18f400a46258c72)))) (q (q (q (w 0x18de31b80148c4f 0x12da173c61b05cd 0x128400a44b78c36 0x129625280148943) (w 0x5225ac61b0969 0x12bc00a44b18962 0xbae30d82ea895f 0xb9216ec2dd0029)) (q (w 0x193c00a42e58c36 0xb7e16f80148c73 0x5231ec61b1421 0x2afc00a463f952a) (w 0x190e55980148c83 0x52322c96b0029 0x22e400a464f9136 0x100e20180148ca3))) (q (q (w 0x5232acbbd0029 0x300400a451f8a3e 0x176e30d85da8cc7 0x52340c8bb0029) (w 0x314400a4685962e 0x1a2630d8c288d0f 0x3152345cc250029 0x307c00a46918c36)) (q (w 0x100630d84008d3b 0x52366cc0b0029 0x2bfc00a46dd9762 0x1bb66a280148dd3) (w 0x5237dcd430029 0x2bbc00a47079aaa 0x1c7e6a980148e2b 0x523b8cc110029))))) (q (q (q (q (w 0x313400a4783903a 0x1eb66be80148f43 0x521f6c3ed0029 0x368c00a47b39b3a) (w 0x1f866eb80148f83 0x523f5cb3b0029 0x287400a47ef904e 0x1d863b080148ff7)) (q (w 0x5239cc7390029 0x186c7384809948a 0x205630d8e84901b 0x3aa240cc61b1c81) (w 0x186c69a481d8c36 0x1eae3d58014904f 0x52418c61b1d89 0x3b6400a483393d2))) (q (q (w 0xae01580149097 0x52427ce3b0029 0x3bc400a4851968a 0x219e735801490c3) (w 0x52435ce6d0029 0x317c00a486f97fe 0x226e5538014912f 0x15fa3b1c61b0ec5)) (q (w 0x186c181457f8c36 0x1f6630d87d88607 0x1be2450ce530029 0x391400a46f98c36) (w 0x22a665480149147 0xeca45ccafd0029 0x102c00a43b38c36 0x133e26780148817)))) (q (q (q (w 0x2fba125c24b0029 0x186c59748bb8c36 0x235630d8d70917b 0x52475c61b1bb1) (w 0x48c00a48f9949e 0x23fe50180148247 0x1b82487cb050029 0x305c00a46e18c36)) (q (w 0x24b630d8ce6923f 0x52170c2e10029 0x164c00a49399a22 0x66e0cd80148b27) (w 0x52028c0510029 0x199400a41818302 0x18be30d862e8ccb 0x524a1c61b1375))) (q (q (w 0x186c03c418d831a 0x2536557801480f3 0x5230dc61b1e51 0x44400a48b7916e) (w 0x253e51080148223 0x52131c2630029 0x265c47440159e26 0x249649288f492a7)) (q (w 0xdd24aac1a71469 0x32f2366c6cd007e 0x388c50c820307ba 0x234429c85e90f46) (w 0x232c46288c911a6 0x1e5c32c88c310ea 0x157c42a420391d6 0x12ac66048558c02))))))) (q (q (q (q (q (q (w 0x26061a0858092d7 0x3a4cac50b0cdd 0x39324cbc2b7056a 0x29cc34b49998d86) (w 0x269e3018c769347 0x26ae07b89f70d91 0x2eba232c4650c2d 0x11ec51d49b19092)) (q (w 0x236c32c8b9a9377 0x271647488e1117e 0x23444698ec71189 0x31dc6e488c093a3) (w 0x23020c1c18313c7 0x234c0c188d11de6 0x1ebc3a888cf1862 0x215c4ec87a513f6))) (q (q (w 0x60e465850b0aa2 0x23124f4c5e70d2d 0x280e28589ed9736 0x29c43b8ee31191) (w 0x187c4e58629178e 0xac45bc87a3103e 0x10bc2b28b5f0532 0x215c2858a03071e)) (q (w 0x230446988cb0306 0x278c46940a78ce2 0x232c5af87af0ea2 0x29e05388570a16) (w 0x234a0c1cf2d1189 0x27b446949e39736 0x232c053892d0a16 0x1b0c31084fc93db)))) (q (q (q (w 0x2d7c2b287af16f2 0x215c28589ed0712 0x232c053892d117e 0x60e0c188d2814f) (w 0x215c2858b031195 0x29c02e86570ce2 0x1e2440740a79772 0x12d22bec6570afa)) (q (w 0x65421d80d51862 0x29c0b488cf032e 0x195c7b640d5899a 0x30c2496c05d1b2a) (w 0xe4407981930876 0x352467084cd01aa 0x3560538169119e 0x24b406a851d1831))) (q (q (w 0x232c5dc850b119e 0x35605381690ce2 0x10ec5c044cd8a42 0x2aec2b58727096a) (w 0x13345dd85250a46 0x29c467816901aa 0x232c2858b0881ab 0x232402e86571772)) (q (w 0x195c29544b58a42 0x6c7518d3e899b 0x207c0468c7711a6 0x23044618875119a) (w 0x67c7768876811b 0x2040cb814902ca 0x29c07588bd011a 0x1ea452187af130a))))) (q (q (q (q (w 0x3544648c310fe2 0x233c4658bb90a16 0x283c54788c0811b 0x212410184cb015a) (w 0x10ec2228081103e 0x29c04680d100e6 0x1fc43d786d50aae 0x2c2428c88cf1862)) (q (w 0x20e4266805d0a16 0x2ee446580d51192 0x23669d8c7680e7 0x25dc46983ff1b52) (w 0x2d9c34d88c10c3e 0x1ebc3a8855706f6 0x2b63f887a513f6 0x207c0eb8c130b81))) (q (q (w 0x256c14383c30532 0x87c04d84290506 0x80c50785e318ee 0x110c46988c508e2) (w 0x1cc1f88441086e 0x27cc50c8c31015a 0x1fc458487af0f46 0x20e4266805d0aae)) (q (w 0x233c06a88c9096a 0x19c44658bb90a16 0x160c2888bd280e7 0x3461338394815b) (w 0x3562f48405135d 0x2f22075c2bd0c11 0x286410b42038e5a 0x27ec34b428392ba)))) (q (q (q (w 0x16fa1f8c749072b 0x167460344378676 0x81e1038e468877 0x1d3a222c1491655) (w 0x1d5419044b59eca 0x290c30a44cd8646 0x17fc6d482a50e9a 0x212c06c87b28a33)) (q (w 0x2d7a291c6870512 0x152c42b814907f2 0x12ac28480f719c2 0x148c28f88cb0a16) (w 0x30c444b43f9919e 0x149646784ab1576 0xbc26581a90169 0x68407b80870a12))) (q (q (w 0x27643d1895d033e 0x110c37688f90a16 0x5b42b9869d087a 0x12ac292814902d2) (w 0x193c2a888cf0a46 0x386c579402f9196 0x142c5dc88c51196 0x5b41e1869d0dda)) (q (w 0x219c2a583f907fe 0x12ac4678523005e 0xfe62558b76805f 0x257446587a30305) (w 0x142c1fc80f7033e 0x12ac2a581490dda 0x137438185748307 0x26b404a8099000a)))))) (q (q (q (q (q (w 0xf0420988c51cfa 0xfac2858bb909ae 0x14244a686090786 0x1d8406b868501ba) (w 0x1b40c18877017e 0x219c2a583ff0292 0x12ac46788c310ea 0xd8432380ea800b)) (q (w 0x22fc5bd838916f2 0x6f4776857a81d7 0x524075868102da 0x30644538857123e) (w 0x11c42a8802f0956 0x232c79687af0d86 0x142c46288cf000a 0x10b2075c8d30a3a))) (q (q (w 0x14e44ec84490a26 0x1a620c1c7a30ffa 0x167401743eb93f6 0x1a64165880687f3) (w 0x2a744a680f70aa2 0xf3c60c88570712 0x1446780eb0a3e 0x14323818c800b)) (q (w 0x16cc4a684ab117e 0xfe4075851f005e 0x288c14b88a4800b 0x2d343d683ff00d2) (w 0x16e4002881110ee 0x12ac1fc88d10c02 0x147c1e186ed005e 0x2314075894d01ee)))) (q (q (q (w 0xbe19d8b28800b 0x233c32b8c3100b9 0xb2e60a897a81d7 0xe265dc88cb0a16) (w 0x278c46540eb81d6 0x3ae33880ea87f3 0x19c402e86570711 0x33ec15281388713)) (q (w 0x230c43a88cd1182 0x142c79687af1772 0x231446988a51196 0xffc3968ca0887b) (w 0x274457988771192 0x16ec14c83c30c52 0x17a409885c5152e 0x23442cd8ad90e56))) (q (q (w 0x290c3d18a1908e2 0x23144698f2d0f52 0x3c9470082028887 0x110c1218c07015e) (w 0x11c479687a31432 0x149c0d688c511a6 0x232c0538bb90a16 0x10f407583bd076e)) (q (w 0x195c67c897a815f 0x69c40f852100ba 0x29c5dc850b015e 0x1ce03986711196) (w 0x2be0b1816710ed 0x6b61fa80951189 0x1aac14582f90139 0x3ec07c81ad0d72))))) (q (q (q (q (w 0x25ec1fa8bc10aa6 0x230c43a88cd03fa 0xd941298230835b 0x25e4536862b06c2) (w 0x272c35b87170aae 0x1ebc3d180f90d86 0x234c2388f2d15ba 0x21d44628099012a)) (q (w 0x20e40d6815d1186 0x1cc45f83890a42 0x2ee4465867104e6 0x327a0d6c43d0a16) (w 0x142c0ae81ad182a 0x6b603988bf1196 0x111a101cbcd1181 0x1ad4209862113d2))) (q (q (w 0x3b82118c8cd11a2 0x166c24685e507fe 0x20411885cf0bd2 0xe0c15782b1103e) (w 0x19c410188c1174e 0x15ac290883904e6 0x1e944fd86c3014e 0x25bc3d7875111a6)) (q (w 0x3ac21e8389182a 0x6b446488cb0a16 0x2ba039c073117e 0x1cc21a8af102e6) (w 0x29c21e83b7119e 0xe240d688c901d6 0x232c5dc850b0596 0x84468b40738ce2)))) (q (q (q (w 0x3ae17f82e4814f 0x30da0b9c5fd11d1 0x23120d6c8cb0cb6 0x1f8c407420387f2) (w 0xa2e4e685388463 0x20aa165c8131229 0x3dc1da42ff902e 0xd2c6bd8c8a86cb)) (q (w 0x11821c4cdfb069e 0x276448a89410bfa 0x1d1c3a78a191372 0x10f66658a9887f3) (w 0x2a4a221c55f1e11 0x15f2246c5fb14c2 0x16ac4e444d791aa 0x26fc35445258b62))) (q (q (w 0x15d62fe89188a4f 0x16ac33886fb0dd1 0xeee2d685b10776 0x16b40e685ab03e9) (w 0x31dc04d82c48afb 0xb162d785ab025a 0x33f4292812d0af9 0xeee2d785ab0776)) (q (w 0xeee1dd8673128d 0x74c47f8b5d1471 0x7345138c9c8a4b 0x15f61dd81d103a6) (w 0x16b42d585ff1e05 0x47c4a1462b9296 0x1a063cf88ce8c9f 0x1a1649e84491231)))))))) (q (q (q (q (q (q (w 0x31da340c6590d01 0x73464e894b156e 0x1a1e47281d103a6 0x239464e8de70fb5) (w 0x16ac0e981d1039a 0x1e7c46782c70aea 0x252c2d685ab0d0e 0x26544b7457591ca)) (q (w 0x89419089bb0676 0x16f446781d7058e 0x16842d885ab0f3e 0x26e448488950b5a) (w 0x26d4325856102ea 0x12342fd875b0e6e 0x32741c18575128e 0x24f44a583bb11ca))) (q (q (w 0x5d60e981d1039a 0x5d463b82a50af9 0x252c2ba89470bf6 0x74c0e68c9d0706) (w 0x3c0a0bac8e503a2 0x149447f82bd118e 0x32741c185ad0b56 0x23940e881d3039a)) (q (w 0x87c2b4432182ea 0x23fc31582bd0fb6 0x5d419089470a4a 0x74c0e68c9d0b5e) (w 0x9220bac8e503a2 0xc860e885af0b56 0x15d62d685ab0d01 0x14962ba879f0a49)))) (q (q (q (w 0x5d42d685ab0642 0x16b42d585248643 0x171c63b417582ea 0x2394190894702ea) (w 0x73464e89090b42 0x252c49e81d103a6 0xd44290830282eb 0x1afc7b743218236)) (q (w 0x16c4337833b1322 0x74c0e68c9d0b5a 0x3dba292c94b03a2 0x142c79687a91486) (w 0x11c416289470a4a 0xa940ba893d1232 0x7440e981cd193a 0x21a2162cc771296))) (q (q (w 0xf7c1bd838f10a2 0x1bec56c89331232 0x1c54467865b124e 0xb140968575128e) (w 0x16bc2d885ab0d4a 0x7440e981cd193a 0xb160ba894b127a 0x1fcc15784990c45)) (q (w 0x16847b58b9b0892 0x73464e8909112a 0x1f4449e81d103a6 0xb144a585fb0fa6) (w 0x31fc4dc89190776 0x4b44a385fb127a 0x252c0ba85af0b56 0x1a12096c3bb058a))))) (q (q (q (q (w 0x31dc2ff87d30f46 0xeec162894b025a 0x185423d820682eb 0x22542d08693171e) (w 0x37d4152893d1212 0x74c0e68c9d0156 0x17fc3e987d103a2 0xb144a5812d18ee)) (q (w 0x14e2096c1750776 0x3c544b34175830a 0x7360d38306830b 0x74621e8ccb11ad) (w 0x74e4158e290a71 0x23ec47e882d11ad 0x13ca103c85b11ea 0xcc2162c96f13f2))) (q (q (w 0x15c409743078676 0x22fa097c47f152e 0xcc646588c913ea 0x333a1ddc4b70055) (w 0xeea1efc12d1862 0x176a1ddc3bd0ad6 0xf021dec3bd0826 0x4b428d43c1825a)) (q (w 0x11fe0968ae2887b 0x3a008c12d0021 0x4b4005400f825a 0x12660968c308017) (w 0x2eea25bc12d1831 0x4b43fb44f3825a 0x14960968c448a37 0x35322bac12d1a59)))) (q (q (q (w 0x4b46ab457d825a 0x16ae0968d5a8b43 0x384a2d6c12d0f65 0x4b46c245af825a) (w 0x176e096880c8b63 0x21ba311c12d0e4d 0x4b444b462b825a 0x1a160968ec88d03)) (q (w 0x32fa343c12d1a2d 0x4b47984693825a 0x1afe0968e6e8d3b 0x20d20a0c12d0281) (w 0x4b412646d5825a 0x1bee0968d2e849b 0x1b2a332c12d0cc9 0x4b413146cb825a))) (q (q (w 0x1c5e096899684c7 0x29a291c12d0a45 0x13246cd40a7825a 0x26d42468581144e) (w 0x12ac02e412d8bf6 0x1c9e58983a0891b 0x1ff43a3867f0ebe 0xc545f9467f853e)) (q (w 0x15b44804315863a 0x269c1148b4e863b 0x9c41d683a918ee 0x652138c8d90b9e) (w 0x2f320cac4b702c6 0x1d561c18b2909fe 0xeac1d6867d0fad 0x1814293856c8ec3)))))) (q (q (q (q (w 0xeac1d4853a8f67 0xea41d387b28a77 0xeac1d48e048f67 0x14ee341853a8faf) (w 0x2b3a3fbc9591201 0xeb41d486a91506 0x203648685ff0ce6 0x23b4486871b1201)) (q (w 0x26fc18e480d901a 0xc763a683a9074e 0x22ac33887b31201 0x11c44e048178cb2) (w 0x31ac10f89010136 0x372241ac90d0752 0x20d40b4885d063a 0x167448682a5120e))) (q (q (w 0x22ac406890b11da 0xc7633a8905102e 0x179c2b4823d0b61 0x1a2c2e285cd0c2a) (w 0x379c56148358b3a 0x22a40fa81d70392 0xc343e987d1106a 0x243445585ff054a)) (q (w 0x86241ac90b0b3a 0x6e42d883d303d6 0xf0421c8247047a 0x1a2c201865105c2) (w 0x167441a865b1206 0x203440b831d1216 0x242a0f5c8ed1156 0x2414291859d1dde)))) (q (w 0x1dcc50f8a890a76 0xeb41d483a70ada 0x7ac34f865911b2 0xc34455890d0bfe) (w 0x241434187b2863b 0x1a0c2ce85228d07 0x242c46c88ab061a 0x9c60f5831d04e2))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,3874194599633979097127),(2,986406528108871734),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,1053922586415644778),(10,15234646127),(11,1523835),(12,1277980),(13,12148154512),(17,124836680667683414369230882),(19,127242025229758921382625287),(21,121510666362994),(22,644050484868808726),(23,175934276116539),(25,12281446446),(31,842269349062525062),(32,8117553796211801292946),(34,8670757939147554734219),(40,1017933924456882290),(46,1753174),(48,102816619585687),(51,1950106471769767991),(56,8670884054229027184686),(57,119309226369078),(58,1589871281359560764),(60,6863013050369298194547),(61,129207784415402),(62,123314123386405014953541657),(66,515044717463179285298995609736),(69,117578587792402862385053713),(70,61057653792539602598674478),(72,36876406962359739313782833),(78,1582191371073917348503010435743750),(82,102815746203675),(83,1049437680969285774),(85,4501537040867929817135),(86,3579060207453001343001),(87,8080493645739030790198),(89,102814740209757),(96,10552798666439797186579),(98,20273120539859989292709801659153637410),(99,102816619552880),(102,119853277724753),(104,103916332548273),(106,34156102417216599887314958),(114,4353940566983796285482),(116,129204897710126),(117,851282596369686643),(118,34155991763778153507987503),(121,954879131560116373),(122,765690009562390577),(128,819738702582046743),(131,93696104843580763359461395),(136,129207180607602),(145,8080624247379177029746),(148,842273746773524627),(149,10588967062403027492890),(150,2474746159953330446584170760601634),(151,4169446099150908555281),(152,4169450606599229603919),(154,4353927056734267383867),(155,544749839051600474697813344396),(156,8782555735415396830573463855185934),(157,111232982023375080175304752),(159,534852967607865303783185719431),(160,66800678634040638034854036),(161,63145672574334286038834524574886748258),(165,4766925866810822891651232835166222),(166,123323420558933362301591618),(169,65427049472058),(185,102262031114298),(186,36875816580977688482283594),(188,70727547518295752275615791),(190,495449291432321083),(192,129203019341938),(193,560805613765664295293349978992013331677209),(194,36876591425291378552782870),(195,91280762078642418556985386),(196,71032767692543465094471831),(198,73753035258635561605455986),(199,36876591425294127935930394),(200,15200626083974213115952),(202,66196068168295132548989075),(205,66499000721085074328666226),(207,19193348118),(208,19193348110),(209,19193315342),(210,7018560560293046806268540715917331),(214,8634058111276838215722),(219,91819019944070),(220,94018043199622),(221,98416089710726),(222,124804368777350),(223,13578424996245872812077),(225,14905419600110310195234),(226,95117554827398),(227,99515601338502),(230,66496713050082214595928203),(232,12483526717),(233,1585386925266173968),(234,23757471843),(236,2393589282624884907730681033252898),(237,14351864157160289263626),(238,15704932475),(239,1324087979945549830),(241,792729753027223687),(243,102816619503751),(245,102816014688311),(250,1044959370579132584),(251,8634058096986408353871),(254,4501537039220810154072),(257,819722210310291510),(258,302093036955887881267272146966),(259,1053944577855717440),(260,10201456664),(262,101167352111155),(264,128104850071694),(266,4169319980767075549201),(267,827030392408698243859526311953),(268,129205905178738),(269,1630431714076123171),(274,1360506089165070600485918492390063490331967522),(278,896305464738879200474060775435),(279,10994520702001000833034),(280,203967595200622),(281,10994736881380184383498),(283,29319808766378283138105370),(285,70726661984487330613518362),(292,8707921672960638042284),(293,6936818045460558168178),(294,70729023460508926341406892),(299,117269494288334069109948482),(300,3166841946426044148030950735741819418986127386),(303,7870515857365272038635320574967842),(305,995415928601813106),(306,1058470170803470504),(309,52178486683627208446127590441239322671),(310,4501537040870077489181),(312,7932883640707734593591),(316,86744523027300971893350426),(320,11142342363015744405542),(321,124829560836984703208251409),(324,1017933926738837618),(325,190771777732688),(327,15385098021163707629627),(329,1103511113872875695),(337,128105655492774),(345,2271877479334687806636249575604240),(348,10552357348864445505583),(351,124258908258418),(352,111830139851395168316350517),(354,29319698144469983294963734),(357,117657945448526),(358,282270278373169389826809610246),(359,36876480659258542838439965),(361,100617462112370),(363,102816485367922),(364,99517816004722),(366,102816619585650),(367,100617327632498),(368,1017931725836279922),(369,66196436751861196020899854),(370,837769598330101875),(371,819754100241612915),(372,35666226511920676609376273),(373,837769598262722675),(378,436897546729095197),(379,549504031027224602),(380,117269494288329120636485649),(381,63140804536038123110682049433687359554),(383,684626314170916880),(384,128655411011707),(385,70125667499463421895819379),(386,4169401053257889136654),(387,100617260679225),(394,36876296074706621500284951),(398,7932883643456513663031),(399,1441252493656334396),(400,1044953323332116595),(402,1396163716999208998),(404,1360506088666468117771709242650386862457462810),(405,826979915844452123267624984590),(408,8043618185728982695958),(410,828762947891413043),(419,842266599142613106),(422,806238351946498182),(425,56220806545735287246274608),(427,100617260572822),(429,292188609947361742878591639578),(430,35063018214920648196218906),(434,1072111386435963143930698194958),(435,106692057512540363110866999),(439,8117540287063797440660),(451,118209782366361),(452,117660160811180),(458,1878068122608304188),(459,12685099164),(460,36876591425279282112757785),(463,1441187618846343216),(472,55497743570179888682000117695753936910),(473,36876480744827486386831382),(474,1072111387911905341156610138126),(477,8154429270511741804690),(478,8670960626972396986483),(479,36876333112330300846366746),(480,14228750536),(482,517972787127312463),(484,1288079524898250777),(485,1468216364308684806),(486,212947450041573385342862573574),(495,7933045819779256090770),(497,1058448728715903022),(500,4243188036148857888782),(501,1878068122608173116),(502,1049459124130234482),(504,1445722558380736572),(505,33249408052505628006105102),(506,531485235276636174),(507,842259452384034894),(508,11843224074871131160590),(509,481938492550144017),(512,134705007009907),(513,129207046316146),(515,819738705199775883),(517,102816619053134),(518,12175256457150223441930),(519,128653062004760),(520,12175328519691929477130),(525,15704481870),(526,8670987648019666911370),(532,1504246261309030447),(534,517249470799799029064008863693181192568898),(535,436897546729029661),(536,1585320401255915597),(539,833201668412850190),(540,129207784546474),(541,129205167054962),(542,119311441690777),(545,104576584920183399508058138),(546,5719008637284275150903),(548,1585329197751697487),(549,453138950417630017645032464410),(554,833266548525621398),(557,499952890791190553),(558,12322920481182758551622),(559,12322785372643846045710),(560,12322920481182758551566),(561,12322920481182758518798),(562,7464206541842138004810708526923810),(570,1053903891563405387),(572,827009236169488604697842606094),(574,842259452384034928),(575,7933050323380293140618),(578,1712272),(579,1860049875405463639),(581,6863008536324243087438),(582,120410684145750),(583,12618104419557713788998),(585,16617317561419301641822431885672923142),(586,32438948700182),(588,14564384972),(589,12765696388745191309338),(590,282277532887434866873424109578),(592,118211795902578),(593,34156213156227836361007152),(594,120410819158130),(596,8634058074444272427087),(597,120410953375858),(599,118211661160562),(600,120410684416114),(602,176478126571600),(603,121510733349021),(604,35667370210051597132808206),(605,57491443542417847953778846112267059206),(607,2028471242300489109506482273075206),(608,70730203664771691515084859),(611,532377691032761957641855033358),(613,100065222246415),(614,767611684758361278896310435880),(615,842273745968218226),(616,7859263338288086687922),(617,8338892193903838355629),(619,65890700415580235914469398),(623,134155989614649),(624,114852196051425921998487603),(625,102816686727334),(626,11585104767476279238706),(629,127557845295161),(630,100616723611694),(632,12765696388745191374874),(633,14564294809),(634,12618104419557713788950),(635,12618104419557713690646),(636,12618104419007622332438),(637,8375673092609590755485),(638,172627285393437),(639,3501383073074167873625085761191209626340040750),(651,247614909629780805311978291224),(652,4169450606597081890863),(653,98968060395688),(655,986407080079966322),(657,8338914727845095194738),(658,986406529988247702),(659,184176385900654),(661,4353927050686886502425),(664,36876591425296876714958874),(665,4501528022123803017272),(666,986391133134307406),(667,12765696388745191374922),(668,193520556802128),(669,190221619060795),(670,292766964349321230),(671,118211594100886),(673,436899746691596305),(682,61057211016662830317445259),(685,15570616391),(686,176477723402254),(691,2028478672963555933725056765018140),(692,129758144053362),(694,1504245711217672239),(695,10469769277),(696,3023201),(698,842273747646120104),(699,12322934001327489499150),(700,4169401060405050466326),(701,436899746758737942),(702,6899906535768945041562),(703,70730241085215083955568755),(704,4501537039218662408248),(705,1288077327485755417),(706,123623216985055448724119566),(707,4501537040868869095441),(709,34156102421726246828736538),(710,549504033107394574),(711,4058499894839288709134),(712,1058442131310518411),(713,4206294548001774329870),(715,23757406307),(716,16443154546),(717,15705333875),(718,15772442738),(719,157236001693722),(720,6899911046515666509959),(725,995413729243398294),(726,986406526230118514),(727,8043591158639566749851),(728,98967590625448),(735,292764765326065678),(739,279806791333956333651637002287),(740,197919140020264),(745,4169446096400384753711),(746,134155586650226),(749,6715425585332478730355),(752,134155586912370),(754,15168381126),(757,4353683833214512316430),(761,13429734148749316948012),(762,1058458625931321514),(763,15906717868),(764,15906472108),(772,134154512908402),(773,134704402956403),(774,842271545871089778),(775,302093037066771028585898057787),(776,8377179926118172841947374037721130),(781,950359589014364275),(785,986399382491603098),(786,134705409581170),(787,124808731189362),(788,842269899086766219),(789,6936818041063652671602),(791,13651572516919498924133),(793,36876591452328371358941234),(795,134705409843314),(796,16443416690),(797,3948035627919969058863),(798,117655731068992),(799,986406529451376754),(800,1017928977057505394),(801,1017933926604423282),(802,129208187142258),(806,1675403390463148084),(807,7932937721842857205875),(808,124259244089458),(810,129758144315506),(814,1751965683640090678),(817,6369280796784796477225476676878395),(818,129207180558450),(828,128655343706227),(831,37634782323768546238826423944401963870021671575586),(832,8080646800016024371314),(834,101716369694873),(835,810744151738220686),(836,6863013045421294633075),(837,124257364779122),(838,15168364745),(840,6899902034917157068915),(841,8080516178031825715357),(846,6973711529761297465501),(849,1711431636585504828),(851,4390680905253208326191),(852,233104653336686),(853,14351864145614343323654),(854,13288988841),(855,14499438098204019736582),(856,1825580289944514897476308764278790),(857,14315123789751604543522),(858,427414925729817454208058675220165660360744),(859,14942159955973048975366),(860,15089733908562725388294),(861,15089887040847405711394),(862,3449143),(863,98967926169768),(864,3514655),(865,3547451),(866,3579082729848245289008),(867,96767426256942),(868,981902378725490711),(869,986405429805555859),(870,6936818041062712983666),(871,837768498281513018),(872,119859250954267),(873,35667481138241508699766801),(874,6899906535768945041547),(875,53199119357155448965939336),(876,14351864159359312551942),(877,118477903405421912725274630),(878,1098981675721973874),(879,3449113),(880,837769598262763635),(881,4058495388490882269198),(882,3318043),(883,1540348728224276502),(884,1058473470143823986),(885,3416349),(886,986407080079450226),(887,3547421),(888,3023135),(892,7895994688601374990451),(893,98967590600871),(894,124258304254087),(895,14794739135668052885538),(896,14499591248083033849922),(897,1801505279541166134),(898,1765476482522202166),(899,842274297670066290),(900,3186983),(902,96218407903247),(903,3350823),(904,3874140545991747928098),(905,3219755),(906,1099002566443196530),(907,810745251450986635),(908,3350827),(909,4390834039735837974575),(910,411079378153817808309071771250501725012002),(911,846779546565165170),(912,3481903),(914,34155991687194967395319822),(915,123624471422198707850117154),(916,648578822635339802),(917,15168037033),(918,6973711533059362496566),(919,3383607),(921,127556637876399),(923,3547447),(924,129204361699442),(925,3383611),(926,2810171),(929,1932106369059225679),(930,80273610948675),(936,3547457),(937,12282175623),(938,53175488810104311654772248839526473774),(939,1837534076560130102),(940,14647165200672710262850),(941,237502699847790),(942,14942313105852063088706),(943,15052993570294320398402),(944,13651122102527513288759),(945,6863013051470286495859),(947,3219811),(948,3187019),(949,3219787),(952,842274297670320242),(954,128655343607866),(955,118761685704839),(956,3514703),(959,282280555275775397087943393298),(960,118761685377159),(961,115461271756914),(962,3383639),(963,4353918048985189834794),(964,3449175),(965,123616834470152191827386402),(966,3514711),(968,129206173704365),(969,2842945),(970,4501419935184130883598),(971,1917039),(973,3514715),(975,127558516924591),(976,8338874179505261527154),(979,2474746158743924826956797753704465),(981,1017933924591100018),(982,986406527370879090),(984,80273610948720),(985,549504031027388463),(988,277331515939561726010775109666),(992,1017916332539568242),(993,100617126535321),(994,32342381650910976496230442),(997,36876591425276533602074650),(999,292766415130607658),(1001,227057339383918),(1003,1558312547789791299),(1004,6936818044912748806259),(1005,4353927033092552671274),(1007,35667591841229998622474290),(1008,1017933924859535474),(1009,3449203),(1011,96218610016398),(1013,124257096343666),(1014,4501500998328492015671),(1015,126037084249176273226006554),(1016,193520556793944),(1017,13577312603838975057999),(1018,127557778661511),(1019,12322934001327153922115),(1020,1441187618846343197),(1021,129206173646962),(1023,15704367200),(1024,8633918497494601515146),(1025,302091525319119631848225497114),(1028,124806247628911),(1029,3383667),(1031,230905630081134),(1032,1053962721878532243),(1033,963853889651286094),(1034,12483256435),(1036,837770698042974323),(1038,8670987648570161209459),(1043,6863017558368448749683),(1046,4169446099150170447901),(1048,7785363769252576936051),(1049,8080642274973436698738),(1051,157236001693710),(1057,4169446099150103339037),(1060,1179729),(1061,124255217016946),(1063,968376736503881842),(1064,6936818041062914310258),(1065,34156213174242234870497328),(1066,36876591411782778492264474),(1072,1053963273782337650),(1075,990912328974811250),(1077,6936818045460960821362),(1080,427414925892076731037272061131940495179816),(1081,35365286459720864111280180),(1083,819735405792378934),(1085,837749804301860922),(1087,80273610948672),(1089,391858252256043022),(1091,80273610948686),(1092,13355951674954057736271),(1093,14315123807345938333762),(1095,981864992377716826),(1097,80273610948704),(1101,842273747041992818),(1103,100953939450947229094297614),(1104,115461137514610),(1105,6899897520321339637874),(1108,129208186880114),(1110,157234122432534),(1111,1292595221972615247),(1112,36876591425274334310449174),(1113,228706606825582),(1114,2028481148842970340620963707944994),(1115,118209782112370),(1116,846779546565034098),(1117,6899902032168378056819),(1118,981904029939548275),(1130,14630740083),(1134,7896044216647773003834),(1141,15704481907),(1148,986406526162886770),(1159,124259109847154),(1167,995413728706117746),(1168,4280081524296612544560),(1169,117657945636953),(1170,102262501015599),(1172,4243246583495850123290),(1180,9003069578142340046962),(1190,986407080079573106),(1191,129206710583410),(1193,102265051283517),(1194,542279700448223087761007190156),(1195,9664077871),(1196,12322934001327489499206),(1198,3383583),(1199,2629919),(1200,292766964819116057),(1201,1058448728716075162),(1202,157784281120816),(1203,235303676592238),(1204,102261024579611),(1205,8634062633022300176498),(1206,3383599),(1207,193520556769360),(1208,4169401058206027399182),(1209,91302018075489945125098837679623339187870295115513862),(1210,6775141881294957427093696311558214),(1211,36875816580977688884953162),(1212,1558296054712647739),(1213,4501537039220810121296),(1214,100617260703894),(1215,100949364703452945466384398),(1216,36876591425279282448359449),(1217,531486885618188368),(1218,3547423),(1219,67963555881682433734205539306254295058),(1220,409863304178499606),(1221,1058448728514674830),(1222,96218878451851),(1223,34156102367665457033764878),(1224,1441214007528063023),(1225,36876480744811541320515610),(1228,15975650550442988363802),(1229,549504033107427350),(1230,157236270161934),(1231,11142315338119512449038),(1232,127556637810823),(1233,1418700960616513596),(1234,1288082823433101326),(1236,2629947),(1237,8043744284325901451287),(1238,4058639521273291685902),(1240,43525498965740446626021424),(1241,126039150752886889338339354),(1242,531488535288307772),(1243,102816753819802),(1244,3514721),(1245,18777373921608059924054163248659177506),(1246,3579078221850571399216),(1247,3481935),(1249,3121439),(1250,6863008517630062166074),(1251,3121473),(1253,3383643),(1255,14631256187),(1257,3416379),(1258,2580767),(1259,707150362641645626),(1260,193520556802136),(1261,29319845686888028321480733),(1262,70726329902555008782991400),(1263,4169256925423617753102),(1264,2629943),(1266,819738702581866553),(1267,292180146433507673362951094294),(1269,486442091439153181),(1271,10588962553305237864470),(1272,117659958960192),(1273,3547439),(1274,436899197003194390),(1275,100617260753046),(1277,3416445),(1278,1711431637793472572),(1279,909376),(1280,4501419935184130883606),(1282,103366643826827),(1283,194068164870192),(1285,824241204979908742),(1291,33247858386374253621854222),(1292,3383631),(1293,13023896755983721480206),(1295,3416411),(1297,4058639521273291857942),(1298,100617059385486),(1299,4501537039218662408240),(1300,35967941462492770755461134),(1302,1053928081825734717),(1303,783693413291130902),(1304,531485233531805744),(1307,119857237196827),(1310,3948040131521341415441),(1311,4501537039220810154064),(1313,3481969),(1315,157233853972505),(1316,14631010397),(1317,129206173802669),(1318,3383659),(1320,827030392408698243859526311950),(1321,20273120544809028702647381591798988826),(1323,1585386373430124623),(1324,130306826453197),(1325,65892213102620431249391630),(1326,36876591425276533602140186),(1329,833266547921461360),(1330,2170465435547780508135207559380998),(1332,33247858386374253621886990),(1333,8633913992245169733770),(1334,12765628834750780792858),(1335,986400482137440410),(1336,36874635845224188527067162),(1338,129207784136843),(1339,10884029392041627942946),(1340,129207784038539),(1342,96218408665131),(1343,66196141946249930454310970),(1344,990912328639144083),(1345,3481963),(1346,103915594293390),(1347,11585073225236054728730),(1348,3416427),(1349,14942159963120948363279),(1350,7416487435123968778406),(1352,15704383535),(1353,1711429987989159996),(1355,1657386792460615728),(1357,118211594215559),(1358,128655075270710),(1360,85769491177500),(1361,34156139337732942140547119),(1364,127558517203158),(1365,119311374540934),(1368,123623216985055448723996682),(1370,85767141957691),(1371,531486882799247407),(1372,11677589519),(1373,120410617782426),(1374,157236001456153),(1376,4169446099700664623133),(1378,4353913537139225280591),(1379,4353927050686886461514),(1380,10588980570453130428442),(1381,1053963273782313164),(1382,175926222979101),(1383,1630365194696540234),(1386,157236270161942),(1388,124259243778183),(1390,436897547735482390),(1391,118211594346631),(1392,3288653839),(1394,4095614084111017828381),(1395,1558298803491651610),(1396,1396163716999209010),(1397,36875816580977688884953114),(1398,262466865186225991416331452422),(1403,13577312604388730871887),(1405,492783700431071373973815463213487700410378),(1411,549504031027224598),(1412,531485235679551576),(1415,12766097225604768948250),(1416,4501491993326784045104),(1417,15089887047995372142626),(1418,531474788171341871),(1421,4353724365611158675470),(1422,1058470171877408940),(1423,1425519),(1424,175932330344496),(1425,118761685926023),(1427,127558517178568),(1428,175926223003704),(1429,4243246565901516333082),(1430,111225344855148633803726895),(1432,4169432588352093806640),(1435,116010826260627),(1436,15168102569),(1438,968374537145409671),(1439,531485235679551568),(1444,11843327642267988451354),(1445,4058720595962793377809),(1446,986403780672577675),(1447,36876591425302374742835242),(1450,11806425149669825175577),(1451,13577312605488242499661),(1452,1288082825849298958),(1453,16617114724944771795730637837180223498),(1455,193520556769309),(1456,968375087236817043),(1457,1540279456911474743),(1458,166077403401668465967513162643090413322274),(1461,15975528947758846566414),(1462,96768768458887),(1463,4058499894839557144590),(1465,128655075172406),(1466,119859250593819),(1470,4169446089803314978833),(1471,15089733922307694616582),(1474,35893516975676401759354345361062313998),(1475,14020966714976401629237),(1477,129207784677578),(1478,111225344864161880372420625),(1479,111225344864161880439529519),(1480,117269494144196338226946082),(1481,792729753094414482),(1483,277331515939597768003812868140),(1485,4501537040870077562959),(1487,14942272563556993163270),(1489,13577312605488443883600),(1490,193140409413007300944476585990),(1491,1441187618846318617),(1492,391843957598208014),(1493,122105197422654854925770786),(1494,118761684885527),(1497,102816485294234),(1498,14020074998953057017948),(1499,981884784526180375),(1500,12214722614),(1503,972895730301067417),(1504,531485235276636182),(1506,12282290222),(1507,96768768483463),(1508,1058449279075868826),(1509,66497783078335928956305556),(1510,175926223003696),(1512,3874140543242431954978),(1514,124256559382697),(1515,96768432914478),(1516,120960977551507),(1517,1058466873409495179),(1518,1819479540909793286),(1519,1288072927828631577),(1520,157235464552455),(1521,842268247806033966),(1522,15168250022),(1523,163421989308510949497330810886),(1524,9866182799),(1525,96768164479022),(1526,118761685434503),(1528,7896026161564581511182),(1529,4501537039218662375472),(1530,47688082829932397457944366957449158682),(1531,1058449279075721355),(1534,15571107911),(1537,8043600157041654235196),(1538,4169401058206027431983),(1539,129207784399023),(1540,1657386792259280973),(1546,100062068351030),(1549,12766097225604768948298),(1555,157235464552465),(1558,14430052502),(1559,96768768688297),(1561,71032730754029767500349595),(1563,1053962167491756074),(1565,1053959972763656298),(1567,14020061488152765276189),(1568,127557845844085),(1572,103915862761628),(1573,98416425255046),(1579,101167352111254),(1580,788210208669253766),(1581,124259243704455),(1582,15906611372),(1584,129204025663563),(1585,11031603344631304355874),(1586,1058442681200779430),(1587,11437499272096421175334),(1588,11843341150867578830886),(1589,1058470169796755610),(1590,15167774855),(1591,118761685852310),(1592,8634058090387056885786),(1594,1012669107979486758199131250722),(1595,1425454),(1596,9664061455),(1599,1927607718643613793),(1600,11806452171267857899543),(1601,102265051004955),(1602,102265051283483),(1603,157786428899408),(1604,981902378725728346),(1607,5234892847),(1608,124257096294505),(1609,4295352335),(1612,432378003511787545),(1613,846779546095444138),(1614,98967590600768),(1615,436897547735482382),(1617,124259176595590),(1618,13490241673),(1621,102816753819818),(1622,101716571013289),(1623,15167963207),(1624,6862977020473640075402),(1625,842269349196808334),(1628,15704383552),(1630,12322906976431257542726),(1632,1053962723422060682),(1636,101167352119471),(1638,120406858768467),(1640,124256626532487),(1641,119853277749326),(1644,1058466873409249419),(1645,129758144512139),(1646,111229808989739618155634736),(1647,842273747645841542),(1648,990912328639144093),(1649,66497856761726133561598091),(1650,7527086821577518686344),(1653,128105386918038),(1655,128655411290235),(1656,96768768655499),(1661,100059182391311),(1663,14564270246),(1664,157234122432526),(1667,1445705513467076655),(1668,103916131229846),(1669,4169446099150975918140),(1670,109412288189645163655348266),(1673,101167352135855),(1674,129207784276138),(1676,8634098664021563957402),(1679,792729752825946256),(1680,819740354534367366),(1681,85221816000646),(1683,7969961829223347151000),(1685,124806650757288),(1688,6510223424),(1696,972895728824606855),(1699,123615100178949695544115210),(1700,990912328102273181),(1701,1058466323049701515),(1710,127557778587783),(1715,15705260155),(1716,6863017558368784269427),(1721,128657491091546),(1722,8080516174183870578843),(1723,11437499272096421175318),(1724,8375664084311025746090),(1729,846779546028318867),(1732,828762948898177171),(1734,117657945956491),(1735,118761685459079),(1736,11585037196439035658266),(1737,96218407903275),(1738,117659959230487),(1743,27587070081730625902063692719007721929571882385414),(1744,4169401058206027210774),(1748,1441214007528095791),(1749,1441187618913443865),(1754,197919140020263),(1755,968367938397724810),(1756,6442835983),(1757,355810761995763734),(1758,33249039104113354933321742),(1759,157235464757270),(1760,409872649758679065),(1761,842272098311438490),(1764,1441214007527989277),(1767,118761685672083),(1768,14942313113000029519938),(1769,1062978718434410635),(1773,6126025545815589565057008316809254),(1774,85767141990461),(1775,10469892124),(1776,15052993577442286829634),(1780,1825612478804273427330400673480719),(1782,1058470171944280203),(1783,909359),(1784,4353868498393367126038),(1785,1058458625931436205),(1786,4501537040867929849903),(1787,909419),(1790,111234162448364260909916233),(1791,15704481888),(1792,1022419930287661190),(1793,122407096840666035289022479),(1795,102816485187731),(1797,842269349196734606),(1799,2914878330610391531537),(1802,124258304204935),(1803,188572083085326),(1806,1062978719373934731),(1807,828762946549137542),(1809,4169450606599229636687),(1810,13614192566342427131918),(1811,12765628837499559862298),(1812,981863890114289680),(1814,85769423691837),(1815,1441237647028060207),(1816,119857237327899),(1819,481935193209544718),(1822,7516577807),(1828,12483256432),(1829,986374640459890766),(1831,837722862441324602),(1834,15385134047211947704394),(1835,15704481904),(1836,14630740080),(1837,16616688715104353277841031299877453839),(1838,15704367182),(1842,98967590600816),(1843,1053962166686457949),(1849,70728875764939349811650614),(1852,124258102993071),(1853,15704998011),(1855,1053944574902657067),(1856,102258474082319),(1861,85768417288270),(1862,85769423954013),(1863,14020579405408447873084),(1867,986403780672282771),(1871,1058470170803527819),(1877,963853890657984601),(1878,14020579458185006104636),(1880,1288082823701569558),(1881,11585104750433446281245),(1883,102262836715632),(1884,968376736571383955),(1887,129202415288454),(1888,986407080079843475),(1893,6936818045460759527558),(1894,55616380669045303061651592),(1895,13651140118578511626275),(1897,85768417288256),(1899,120410617757789),(1901,837732760126152755),(1903,1053963273782313099),(1905,990912328974688403),(1906,111225344864161882050142255),(1907,11585393033590384214066),(1909,38884381549102805915778324874065657998),(1915,11585253403306077151282),(1916,1058448728246075526),(1917,460568704797706042452098859056),(1918,15704383567),(1920,93696104969681552925835286),(1921,127558516924462),(1922,1058448727910498350),(1924,104576584920183949532782618),(1925,1441254145809711160),(1927,4169432579004432842799),(1933,19194404886),(1936,15167987758),(1939,1585329197751689295),(1942,1585329197751664719),(1946,123314123386405015691821122),(1947,123314603015258981840576578),(1949,1860051525008474171),(1952,292766964886224918),(1953,968374535333167216),(1955,4243043903368327520278),(1958,34156139337725794375401519),(1961,19194372122),(1962,1053962721878720659),(1965,13288939566),(1968,1058448728514699406),(1971,1058448728514699409),(1972,747675611052908593),(1974,4442229025608407145265993475612694),(1975,13577312603837364183087)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2559923 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c43b0867d0461 0x243445585ff063a 0x22aa118c1eb11b2 0x8c4481865b0f66) (w 0x7ae48081eb002e 0x26fc118c959120d 0x7ac21d801684e3 0xc74339890a863b)) (q (w 0x17f4480431d8ce2 0xc7618e890d12ce 0xea41d382311201 0xc743bc8231921a) (w 0x1e644df87f6863b 0x24341d483a70fae 0x148a341c31d0d3e 0x1fda3b0c59d0876))) (q (q (w 0x242c56787c70ef2 0xe9c34189050ec2 0x243418683ad0752 0xc7432d89030cb2) (w 0x2b3a0f5c90703d6 0x25643b98a89075a 0xc761d383a9120e 0x2f941e084a5121d)) (q (w 0x104c20c874503e6 0x1eac59c87eb04ca 0x240418e890b0b3a 0xc7648681eb1186) (w 0x5d61d583a902e9 0x1a0e1bd81491171 0x11c42ab867502e9 0xc74482840b120e)))) (q (q (q (w 0x5d60f588c3121a 0xe9c29d82710f31 0x236418e89050752 0x5d6486890102ea) (w 0x315c45585ff1219 0x3dc288883f06a2 0xe9c48186e7091e 0x1a940f588c30756)) (q (w 0xc761c08eb284e3 0xed61da82a51219 0x11fe209847f0a95 0x123e31184b70832) (w 0xed43bd4511985a 0xe9c302856d0136 0x7ac46188ed0752 0x2fdc765453b9202))) (q (q (w 0xe9c3028a228dcf 0x14ec07b89010752 0x17646c986188a77 0x1dcc50c8a890fa2) (w 0x2434480895908e2 0x241c1d683a9074e 0x166c3cf85c503de 0x7ac46181750b9e)) (q (w 0x24322ecc53b1156 0x24322ecc5d90bf6 0xea41d3877392b2 0x1f944df82308f67) (w 0xeac1d682bd0c6a 0x68a118c6a502ea 0x1d444c283a50e1a 0xa6404385be8757))))) (q (q (q (q (w 0x1d141228cf1144a 0x1e3c1388b3d023a 0x344c07b833b0756 0x241c476823113ee) (w 0x22ac0f588c303de 0x8c62ec890b0a76 0xe9c3bd87731201 0x1862138c9070752)) (q (w 0xbb4486871108e2 0x1afc1d1837f074a 0xa5446c87630532 0x22040438a251316) (w 0x176448588ed075e 0x28643e882710ea2 0x14ec45581ef0f66 0x7ac4618231120e))) (q (q (w 0xa64632423182ea 0xbf41a783a50a36 0x3dc4fb8c570676 0x7bc47682310346) (w 0x14ec45581eb1186 0x26143a885d91216 0xe8a118c90104e2 0xa643a889ad014a)) (q (w 0x262c148877b010e 0xe9c0f782430f66 0x1a8448388ed0752 0x19f446c88eb1202) (w 0x7ac46181750462 0x1dec07b83b4814b 0x22ac2b68a230136 0x8c43508901014a)))) (q (q (q (w 0x230c47683a9074e 0x56c0d040a583d6 0x3e46a34175812a 0xe4431541eb814a) (w 0x18aa053c211014e 0x16c1e6421189f6 0x327c061802507ba 0x26c6028da112e2)) (q (w 0x2a118c0a508e2 0x257c1d0400b83ce 0xc1c07b8f4083cf 0x52443f81b71416) (w 0x2c16e816502c2 0x1c7c1bd83910726 0x210455e89108017 0xc1e1588bf284e3))) (q (q (w 0x6e21d3c9650341 0xea6123823d0b42 0xeae256811d0a49 0x127c31184130781) (w 0x1ddc56f81f319fe 0x3642568524875b 0x286423c8dbe875f 0xf021dac09b12ba)) (q (w 0x2f640b743cd893e 0x104c24c416f8a9a 0x221c62c8ab888f3 0x6a404244fb810e) (w 0x32cc5d98686810b 0xcda0d4c2431ec2 0x3ae412383a91e86 0x14ee25781b8866f)))))) (q (q (q (q (q (w 0x16864a085fd1229 0xb322eccac9033d 0x20dc193832500a6 0x2944c287370b3e) (w 0xc962e688a8859b 0xf4c0dd816d1cf5 0x12ac2d6850901ba 0x31ba0ddcd6703ba)) (q (w 0x14ea350c3c10cca 0x191229dc50517da 0x19165f683d30cce 0x7f44bd85590199) (w 0x1a8425085048e1b 0x52c5ba46658cca 0x21244ab872918f2 0x2ce43f5800e8d43))) (q (q (w 0x2dc35047298b3a 0x3c192820b041e 0x2de6f7859d14f2 0x83e52d879511bd) (w 0x83c64985191c79 0x4dc52481d10da2 0x16640fa85d50b8a 0x1e8424480b70396)) (q (w 0x31dc2f3843f0e52 0x8fc123891f0bbe 0x29d40318417048a 0x199421c821f001a) (w 0x12bc08840638b3a 0x191403181b90a76 0x18e2ce86650872 0x1eb42d6834d0511)))) (q (q (q (w 0x273c1708ef8816f 0x199421c80b700c6 0x4e2031c59d0c8a 0xa140d78315119a) (w 0x1c843ad8b070136 0x24aa05bc0a50d52 0x9ec166411182a6 0x16343ad8bf3012e)) (q (w 0x19342164137821a 0x14e43f883e10a1a 0x1bcc4ae89fb0f46 0x67a0fac0a50aae) (w 0x83e05281a31c06 0x14c0ab80211749 0x16344cd81850a1e 0x195c33d852909ae))) (q (q (w 0x213211fc0a50922 0xcac4b743258a42 0x25ea195c77b0eb6 0xd364b7865b06ce) (w 0x35a220bc0a516b5 0x5240d4442d9b12 0x10fe41b859f010e 0x191401b83d30431)) (q (w 0x146615c891c89af 0x31dc7058f1b014d 0x20bc43685c10a32 0x234c1e98c270792) (w 0x29e48e884d109e 0x199c2ab8c1b1645 0x287c1e985c11282 0x247420280a70de6))))) (q (q (q (q (w 0x3dc0188119006e 0x135c4a88e59126e 0x142c2ab89768063 0x39644a08937080a) (w 0x12245f684d712a2 0x24741e980310a12 0x25743d187f08063 0x142c29082b9014f)) (q (w 0xae663b8941126e 0xf2630285270851 0x14661c9823d0fb1 0x1ec41a7834b0021) (w 0xcde11e8247066e 0x149e7b08f6717d1 0x1fec2ce806d18d5 0x270c34d406d848e))) (q (q (w 0x1ee229dce2d0342 0x14ec0bf8b870866 0x27ec3758e2d113a 0x21b456682010de6) (w 0x6844ae87471642 0x5ac0b687b082ff 0x14ec12d817e8867 0x6844ae87471642)) (q (w 0x14ee4fb8c7682ff 0x27622eac8d31c7a 0x19164ae87a31d1a 0x21b46808a470ba9) (w 0x5ac06e864511d2 0x141428581630292 0x254c2c045d581be 0x17544a0464591fa)))) (q (q (q (w 0x23f44a989608bab 0x167c29f892a8c9b 0x23f418e87410d82 0x35c0a4864d109a) (w 0x3adc0b1886d01be 0x234c0b588e9058e 0x1b0471e8d008a7f 0x254473f8d910e82)) (q (w 0x21b447481490302 0x31dc0b1816b12a6 0x1b0413b8d008ccb 0x23a44b383530f96) (w 0x141213bc95310da 0x195c49585d5064a 0x29c2192c0df01ae 0x9e4680827d04fe))) (q (q (w 0x52400b832504ee 0x5ac4a9886d11d2 0x31dc332816311fa 0x80472d8d0084ef) (w 0xd4c36082c304a2 0x266c52e87cb0c8a 0x23a44a4889d12ce 0x29475b895310da)) (q (w 0x9fe0c0879684f3 0x37406b89f70a7d 0x297213fc27f163e 0x23a44cd86450622) (w 0x14844a642c392a6 0x2134161865b1256 0x234c0c0864d03ba 0x52413b89f70a7e))))))) (q (q (q (q (q (q (w 0x9fc0b580dd01ae 0x167420f40dd82c6 0x1eac55d854f04ef 0x9fe06e800d0962) (w 0x24ac2568f430a49 0x234c13f86570587 0x9da13fc0dd001a 0x12c4291863f1576)) (q (w 0xc3432d86591256 0x9de06e800d04fe 0xe8c1d0820110e1 0x234a13fc7510d86) (w 0x3432c86570586 0x31c40042c381ba 0x196c4b5892a864b 0xafc2ce832511a6))) (q (q (w 0x24161860d0962 0x9de13b80dd001a 0xf04161c51d0d01 0x16b406c860909b2) (w 0x12c406e854b1576 0x27641b3891c86a7 0x9dc0808eab1eda 0x12c406e854b0aa2)) (q (w 0x5c46983531256 0x29404582f886cf 0x84c1348e648117 0x2ec05a8ce5028e) (w 0x22c41781a70092 0x21c64284b701ce 0x266c36084670a1a 0x259c51f81fd0b1a)))) (q (q (q (w 0x154413b8949113a 0x22e279801711d2 0x2d641b84531239 0x21b46428bf511f9) (w 0x23a42a88949113a 0x23f205dc0a51282 0x51c134c33b1652 0x12dc07381a70092)) (q (w 0x152c4ae87470176 0x37455d84f311d2 0x1d4413440bb8962 0x69c3d78049028e) (w 0x321429c84b701ce 0x154405d859f016a 0x43404584f311d2 0x152c1a9892b1282))) (q (q (w 0x22e25880dd1576 0x22c41785431239 0x15444a08367021a 0x24ac25880dd0a96) (w 0x1a62045c8d306a6 0x1f4a05ac6090c8e 0x191c34c87fd002a 0x1eac47e86090706)) (q (w 0x3924258827705be 0x3742a5855111d2 0x253a00ac4b10116 0x12c400a80090c1a) (w 0x3740068cc1001a 0x11444bd40158962 0x116c2c689230766 0x2504495884d01fe))))) (q (q (q (q (w 0x254c642844a8117 0x50205dc8fd11d2 0x69c5e5856b06a2 0x3462580d3028f) (w 0x9a606e82d10012 0xbe600681ef1961 0xbe47328a631031 0x312c05d826917d2)) (q (w 0x5475b8009001a 0x51c43640bb85a2 0x1d6c4e98b6b063a 0x31dc6f78e3d1166) (w 0xaf413b80dd0176 0x240068c4b01a6 0xb4400a8eb711d2 0xab445a40bb91fa))) (q (q (w 0x14f46f885430552 0x2504086808f0706 0x252444e882f11fa 0x234c48e88e904ee) (w 0x12544364147814a 0x9a2154c1a704d3 0xaa409e8049032a 0x3462580d3057a)) (q (w 0x23a40a3810d0012 0xbf417680eb11a6 0x36fa075c01505ca 0x259c360891d021a) (w 0x51e63b813d9bde 0x2ee49580bb01d5 0x3ae4a0892313b1 0x152c4dc81958aa2)))) (q (q (q (w 0x23f41a083230e6a 0x9dc06e88d30202 0x213449580e1057a 0xfe459441018176) (w 0x399415a88491246 0xa5c6568291010e 0xcec1ff85510bba 0x7bc2a7854b1946)) (q (w 0x23f448e8efd18ae 0x1e8c0ca854a8553 0x9dc06e82a90fa6 0x384004800d1896) (w 0x2ec00a8eb711d2 0x160a080c10105a2 0x31dc6f789670d82 0x24ac05d884d0202))) (q (q (w 0x247400a8eb704ee 0x40606e83ae8177 0x2ea0cac0dd0a49 0x3462580dd0a4a) (w 0x51a05dc0e10012 0x31a41d042a98486 0x15cc26a866f0676 0x312414881d70b6a)) (q (w 0xdec47e88d3057a 0x35e40a0808a855b 0x301c15685190316 0x9dc0a38abb1792) (w 0xb5454080d3002a 0x330448e82db11a6 0x38405d81011256 0x374004800d1896)))))) (q (q (q (q (q (w 0xb6c46982770552 0x374070800d1982 0x19c4080892b0176 0x37bc1f140d3802a) (w 0xb6c19241019dfa 0x321413c4141801a 0x62e642817e828f 0x9e61a080fd1e8d)) (q (w 0x182a154c1150b55 0x38400a8a8109b2 0x3741b982d501a6 0x234c1ab884c855b) (w 0x654495810d0b06 0x259c3608b0701ee 0x9dc06e891d0202 0x31dc4b18cc0832b))) (q (q (w 0x19c406e800d032a 0x19c400a4195802a 0xb6e41b88d285a3 0x72c1cd83551d99) (w 0x2dac06d80470392 0x38f42c1884d0eb6 0x24ac4b18c77055a 0x259c3608195095a)) (q (w 0x37448e810105a2 0x342416d404784ee 0x12b449580db055a 0xb444b386c1032a) (w 0x9dc06e891d0202 0xde206dcc771c7a 0x11c06d8e65047a 0x370a023c0dd12c6)))) (q (q (q (w 0x175a16dc1cf0726 0xacc22b85ed04a2 0x2b342c68c270402 0x23f44368b2104e6) (w 0x3994176839101b6 0xab44a4889d05b6 0x2a0c36087d30e8e 0x43427c89510d52)) (q (w 0x1224023814111a6 0x1e340ca84ad1256 0x247408082d112ce 0x20ba06dc27701ba) (w 0x309c63b80870fce 0x1b0448e813d0b1a 0x234c06d810d12ce 0x12b449580470282))) (q (q (w 0x247408082d1032a 0x152a023c27701ba 0x11c07080d30802 0x11e00a80dd055a) (w 0x37bc29d40bb8176 0x22e045891c81a7 0x16340ac809917cd 0x7ec0528b071336)) (q (w 0x22c435e832701b7 0x247444e80bf101e 0x23a416382771d6e 0x24ac0868015008e) (w 0x1ad44ea883681c3 0x2f340fd833d15c2 0x4064a48b290706 0x152c1de84a70781))))) (q (q (q (q (w 0x275418e413d896e 0x310431841419d62 0x1d1c7a3880b0676 0x21b409e85cb0202) (w 0x328c2ca88fd0282 0x9dc06e80090a16 0x23a416389411d6e 0x24ac0868015008e)) (q (w 0x75c6f787971bee 0x114c70b84f68203 0x404086834d089e 0x3adc4a0892b123a) (w 0x38413b8015008e 0x1d1c3aa88fc8203 0xc9c398872f13a6 0x3846fb8def0202))) (q (q (w 0x23a44a482c7021a 0x540238eb71256 0x1b5c53140e184ee 0x69c0248ecd0532) (w 0x2a471e8b6b0272 0x2274006800918ee 0x29447e81131292 0x2dac04089548093)) (q (w 0x31dc02483c11c7a 0x39c07189f7094e 0x44c069875b028e 0x2fc04580e111a6) (w 0x11c75b827701ba 0x1932024c0bb002a 0x147428140bb990a 0x234c05d84b7079e)))) (q (q (q (w 0x14941548f43109a 0x124256854b1576 0x3602380dd001a 0x11e2ab84b51651) (w 0x12608982df06ad 0x24ac49180a71579 0x24dc024884d116e 0x24da024c941001a)) (q (w 0x7040fa40bb8aae 0x17443e687e90be6 0x266c21282fb0eba 0x143c2868e5915ce) (w 0x1e8c05d89d90af6 0x1bcc4ae8a1f13f6 0x250449b89490b3e 0x294495810d0cb6))) (q (q (w 0x124469800d0177 0x5d4044848081a7 0x95c3ac81db0efa 0x141206ec0a50aa6) (w 0x109424d40e1822a 0x15ec379877f143e 0x14542ab819f1402 0x3dc08a884d0a26)) (q (w 0x252405f850b0a0a 0x12bc26e8941126e 0x38e00680d31cb2 0x29e07e80a7033d) (w 0x29c426852101c1 0x234c06984af01c6 0x250400689370092 0x29e0528a648093)))))))) (q (q (q (q (q (q (q (w 0x1ae2069c0a50d6d 0x29455840e3814a 0x406052875881cf 0x222a089c0a50eb9) (w 0x2943af413d814a 0x51e05287008283 0x1aba0cac0a50d55 0x2944c341c1814a)) (q (w 0x7ee05282fa83eb 0x159a13bc0a510e5 0x2945cf42a9814a 0xb460528b7e855b) (w 0x374216dc0a5172d 0x2946cf42df814a 0xbe60528de085cb 0x2a2a17dc0a50b8d))) (q (q (w 0x2940ed42fd814a 0xc7605286d883b7 0x1612192c0a50d61 0x2946f4434d814a) (w 0x4e6052813886a7 0x8a03ec0a500f9 0x2944b94023814a 0xd9e0528b6486ab)) (q (w 0x3cd21d7c0a50a2d 0x29479b43f9814a 0x276052809c883f 0x962212c0a51375) (w 0x2940a64259814a 0x113e0528bf4829b 0x892229c0a50f4d 0x2941944225814a)))) (q (q (q (w 0x31605280c48653 0x124a12bc0a504ad 0x2940ec4457814a 0x60e052818283b3) (w 0x2c22052c0a50cfd 0x4461ac8b1f0222 0x2eac32e8319041d 0xe8c12f8b870742)) (q (w 0x31dc33a889d1292 0xdec47e845b89ba 0xae420283b48903 0x21ac48e8c770a52) (w 0x120447e845b1c5a 0x14a4018859d12a2 0x1a0c351445b8aae 0x1c54244864709e2))) (q (q (w 0x12062ab86750c82 0xffc202865512a1 0x31dc15c83b48927 0xed629485e70926) (w 0xffc2028e9f12a1 0x191c1da8694896b 0x12d44bb84890bc2 0x120401887b1123a)) (q (w 0x14a4584845b05c2 0x26143a885570cea 0x27ec3d189cb0f5e 0x37bc08887f10f4a) (w 0x804159411198ee 0x1a6c1d183a10bda 0x1b3451e8b8706f6 0x196c495803111fa))))) (q (q (q (q (w 0x1e5c5368b090292 0x234c48e843b12a2 0x27ec0888273018e 0x1e8c3d287511396) (w 0x19d42ab87f10f5e 0x446294889d1292 0xdec1b943b58a16 0x182432385570a66)) (q (w 0x23f44698d270682 0x116e2948e59109a 0x11d2240cb2308fa 0x31dc4048a23066e) (w 0x31c320840b1136 0xf0c07b847d0902 0x11d628185051646 0x36fc2028e550de5))) (q (q (w 0x3dc08f833712a2 0x282a19bc0c718ee 0xce4283806b0076 0x14a472c8337099e) (w 0x102c16e84af0912 0x14e437782588077 0x1e943ce8acd0746 0x1fbc278886d0e92)) (q (w 0x226c1bd81490016 0xb742ab803b0e3e 0x142c47e889d1292 0x12242948eab1cb2) (w 0x94c052822e8017 0x1f141d083a5197a 0x272c0ea8751137e 0x1c643da879d0f32)))) (q (q (q (w 0x101403e81130a6e 0x18c1e089510846 0x252428383c3079e 0x1454289850b113a) (w 0x13c09085570682 0x128425784890f62 0x3aac72c800b11a6 0xd6447e884d0a52)) (q (w 0x24742948eab0062 0x36fc1bd81e68017 0xee07b811f0496 0x1d1c0a4895d0341) (w 0xee01d83a1099e 0xf7a052c4330b59 0x16b455d811f0232 0x27620f3c00d0956))) (q (q (w 0x1b7c3d1813302f6 0x258452386f512ba 0xce2099c34101fa 0x21320bdc2dd023e) (w 0x5a4436813311f2 0x250447e81e70292 0x5ec46986ed0a16 0x20ca099c4ab1536)) (q (w 0x288c63b8bb30e2e 0x10f441785030786 0x1e5c48e81211696 0x352c1ff85511136) (w 0x152c55d80f70f5a 0x10cc05287b10a9e 0x3425589410266 0x21b41bd8850814b)))))) (q (q (q (q (q (w 0x131463b8c3f0d32 0x32f423683af1c7a 0x1e644e589bf0ffa 0x155c5638537170a) (w 0x2524088800b024e 0x250472c88fd09ba 0x1e5c1e084230786 0x24740318951080a)) (q (w 0x141c28284890942 0x141c1e780a5126e 0x25041da80a50062 0x1e5a099c0a5126e) (w 0x348422d417b8876 0x44401881330016 0x79e05289371282 0x32ac2cc85b50cdd))) (q (q (w 0x18a414b87170d16 0x4543d8803f013e 0x25041fd882f03ce 0x24dc018843b12a2) (w 0x79e052891d0266 0x79c28581111281 0xae20f3c0a5126e 0x8be0f3891d014a)) (q (w 0x12f42f384930a6d 0x14e423683af03f6 0x287c4fd87a30862 0x49c6df86f312ba) (w 0x155c07b84dd1292 0x11d47188048824f 0x2474093800b0242 0xc44a081111cb2)))) (q (q (q (w 0x4cc0f38c77045e 0x1c0a005c0a5126e 0x80414d83430dfe 0x18142c6853d0076) (w 0x31dc4268e3d06f6 0x31c08f811b0496 0x3dc48e800b061a 0x23f40528e590266)) (q (w 0x2e26e889d1292 0x2e32018c60112fd 0x17ec5d1403b8bfa 0x29632d81068093) (w 0x1462083c65b13cd 0x17f41d84111839e 0x49e2fd8142823f 0x232a099c09701c5))) (q (q (w 0x234445f8857105a 0x79e0868b728287 0x68a100c45109ed 0x12ac2a5422f81ee) (w 0xcde0b386228573 0xb74383824b0665 0xf6421584be8497 0x8b6204822c8667)) (q (w 0x1661af805906c1 0xc4652e83111335 0xaea1d8cb490745 0xed612287910aaa) (w 0x68422c82370b41 0x1b0449b8251123a 0x2cac1d88a870e82 0x76a11bcb7511d2))))) (q (q (q (q (w 0x8dc35982b30112 0xe8413e833f067a 0x1b043a381a1033e 0x2a1c1d887410e76) (w 0x23a444e89491656 0x33344ec408996ea 0x1d3c3c289b909ea 0x65435942378e8e)) (q (w 0xf7e2ce87a084fb 0xd2607783490615 0x388a215c47105c5 0x321c4ce44338bd2) (w 0xca451344598aae 0x91470e4329871e 0x4642908bec88b7 0x11d676d88d28233))) (q (q (w 0x3cb417983e50e21 0x1d1c3d183a3074a 0x5741df88ee88fb 0x5cc46d43bf8706) (w 0x244c2fe893682e7 0x315a249c5570903 0x21c1d3445588aa 0x15c24b8aec874f)) (q (w 0x22146698ae7031e 0x28fa02bc9670f36 0x1de42348461084e 0x26425d449792ce) (w 0x97423e44b58342 0x67a12ec6190c2e 0x1a6a25dc6190de2 0x2c4c0e1853d04b6)))) (q (q (q (w 0x27ec4ae8747170e 0x34a12dc1a30de6 0x1ccc63b44bf81f2 0x227c066846289b3) (w 0x23cc0ae88d689e7 0x68406e84b48a27 0x65412b40dd9336 0x1174230802107b6)) (q (w 0x95e0ba81570a5e 0x37222ec1c10db5 0x1b04234846d08e2 0x37632c89670f36) (w 0x182225ac1f318b5 0x136a16cc2d90b32 0x136e2a88a49093e 0x188a28ac3cf0781))) (q (q (w 0x18c0dd4415882a 0xa5c10986be8377 0x3bc0684213852a 0x1de03b81cd032e) (w 0x1a22068c4a10a05 0x2efc1a883030b6e 0xb9c1bb40ef8236 0x11b42628276832f)) (q (w 0x2c24351835b170e 0x14c41c18557167e 0x1f4c3a388b313f6 0xb9e09c875a839b) (w 0x63a1adc5ff054a 0x25ba0c7c99b175a 0xbe41fc84f707b2 0x7c19343778ac6))))))) (q (q (q (q (q (q (w 0x4344ae872f106e 0x13de07183f887b3 0x3b7a28bc09905a1 0x55c4cd45198aa2) (w 0x23cc217892e8a5f 0x139c0fa453190c6 0x55406d41f5820a 0x36e2cf8d77064e)) (q (w 0x31da11ac23518ed 0x3d8463b44e79966 0x154e1c189808a7f 0x5322aac37f0745) (w 0x1d1c3d18ba70d76 0x14f44ae829b053e 0xe0c07f809b0b06 0x10fe21f8c768acf))) (q (q (w 0x259c2c6878d0401 0x6a463b420192f6 0x8441c9862a8353 0x10ee21d8c768423) (w 0x25ec48b88850665 0x14c010820103fa 0x1e3427a899b0b1a 0x159a199c3b312ce)) (q (w 0x3684474889d1292 0x25a449740ff81fe 0xe761ce84fe8767 0x73c02244ff9aee) (w 0x1d1c1ec82d08acf 0xb1c3c58bcd0762 0x13fc5e645838706 0x13fe3a887370d86)))) (q (q (q (w 0x1ec22c2c10d1e01 0xe7459445ab801a 0x274c3e987471462 0xf1446445c79166) (w 0x2adc2e343c591a2 0x6c40d782868ba3 0x175e1098c568bab 0x17ce1c1828f0de5)) (q (w 0x24fc1c1865b0259 0x224449d88cb1282 0xe0c096460191ea 0x234442188d2825b) (w 0x182e46288bf10ae 0x25744c287a30655 0x11cc613808f0c2f 0x133653b84cc8c7f))) (q (q (w 0x196c31fc63f103d 0x13bc6de46418d4a 0x7d41fc44ef89d2 0x125c4bd877903eb) (w 0x132c23984ef18fe 0x43443a88cd103e 0x132c27786408c8b 0x9fa320c65b118a)) (q (w 0x11542eb464d8536 0x3dc04385d783de 0x259c360899b0342 0x238471388e68cab) (w 0x199607b844a8cbb 0x83233dcbe90d11 0x274c4c484e50676 0xe0c3328ad50de6))))) (q (q (q (q (w 0x18c02e420d82ba 0x31da332c0f7021a 0x289233fcb15041a 0x31da0c4c5d70312) (w 0x1aca32ac2f70caa 0x6c6b4468383b6 0x31dc19d81ef1992 0x238c4108453060e)) (q (w 0x1862183c8e910f2 0x175a229c47108fa 0x14e223ec1ef0cf6 0x532234c4690ac6) (w 0xd0c35d867b80fa 0x2eac50b46a188d2 0x1aae1a2834303be 0x26e423484570299))) (q (q (w 0x1c2c3558b290e9e 0x3ec0f581c101a6 0x142c10b41c18706 0x259c4bd89850ef2) (w 0x336443b42178eb6 0x14141e784ad096e 0x117a355c50717da 0xb7c04c846d078e)) (q (w 0x18d42cb87b501a6 0x152c2a6848907fe 0xb6a1e3c5cf0aa2 0x14e4262825508da) (w 0xf1c36289fd1622 0x27ec4dc835f08d2 0x55439d8a191016 0x1d243a7814902b2)))) (q (q (q (w 0x173c5e683b10e8e 0x9561c182c70cfa 0xb6e66c847f0c45 0x114a1e3c3cf091d) (w 0x15da229c5fd0fa2 0x52c09c83ff0ef6 0x21e44718e81054a 0xfe20a5c5fd08e2)) (q (w 0x2643d182d108d2 0x163410087d31336 0x2641aa42018cee 0x163415582af012a) (w 0x114a22fc5fd06ce 0xfb2229c7470aaa 0xcbc62588a914ea 0x167403184d70512))) (q (q (w 0xfb64e38698865f 0x190c252818107bd 0x43410043df8b3a 0x152c20a83cc88ff) (w 0x140441843cd82ce 0x1e8c3508b28891f 0x1bc53544c58e8e 0xfe40a64501944a)) (q (w 0x85a311c0e70aab 0x36e41ad421788e6 0x16942d38af688e7 0x113c07b88ac8cef) (w 0xe0c0a785650896 0x6ce0d987da8d5f 0x10b60f7842d1c3d 0xf640698bdd0b09)))))) (q (q (q (q (q (w 0xec43a381590e5e 0x96a069c2c70746 0x14342c483f90226 0xc443fc411389d2) (w 0x1f4c3a3814f0702 0x87c0a485d884b7 0xe06095819e8623 0x7bc51287ad14d5)) (q (w 0xb8c0438e8118ee 0xf663ba88db0956 0x31dc04d82a50271 0x34042a8844e8b13) (w 0x344368c850082 0xb8c238889d1292 0xa9453840418136 0x320c55a891d0452))) (q (q (w 0x1063cb80411236 0x3db2114c1090345 0x2272358c99b0292 0x266a35ac1af0502) (w 0x38a28bc58d0a2e 0x145e28b81090206 0xd6a35bc09b06b5 0x238c43c88e91d02)) (q (w 0x1b4655b8e3c8d73 0x39fc51883830c99 0x19363ad88e91292 0x289a11dc23b125d) (w 0x24c435946d78532 0x11ca359c15d063a 0x25e2239c93b1122 0x272c4fd84e509c2)))) (q (q (q (w 0xe0c3a387490e76 0xfc61f883a089c3 0xd5225fc0fb097d 0xd9c04a82af0556) (w 0x1b666f681b886ab 0x1bca36dc0a118ed 0x142c0c74395872a 0x1a5a377c5571612)) (q (w 0xd4a378c5a90b4e 0x326458858d0192 0x1a6a1a9c44f0341 0x126e24d844f98c2) (w 0x1bd64f985d50271 0x6c04384371ad1 0x3dc68f81890532 0x10de0f7847d0f3e))) (q (q (w 0x10de21b859b0f3d 0x247444e894901b9 0xd5237fc0cd16ea 0x196422f83f5003a) (w 0x2641aa43f59196 0x24bc1fa89408e03 0x2384448893b122a 0xcd619a836087eb)) (q (w 0x3cea381c2390b61 0x19dc46687d10cb2 0x83455c83e88e0f 0xfa623888e90706) (w 0x334c1c184e1063d 0xfa4270c91d11b6 0x341c63b43e9819a 0x25041c1820d063e))))) (q (q (q (q (w 0x1c2e4708915125e 0x1e2c3e1807d1075 0x238c30c8c090532 0xabc1d2471590f2) (w 0xf943888bd10e33 0xc7c1c688790e2a 0xa441a587028e2b 0x12414c88e71992)) (q (w 0x7bc2e285cd0c32 0x62404389708c33 0x1e7c399859b0786 0x2e1c2c487150c32) (w 0x1e943a88a4313f6 0x155c29c87af0f52 0x238c43c88df11d2 0x83455c4589802e))) (q (q (w 0x3ba381c93708b2 0x832077c3871b9e 0xa944de4715802e 0x1c5638a871f98ee) (w 0x56416881eb17c1 0x5647a9844a82b3 0x5c077884500fa 0x5662858931111a)) (q (w 0x10a425183dd05f1 0x56463b82a50046 0x26e44b7853908d2 0x1d1c3a7895d1432) (w 0x22344988383063e 0x5c2c487030e2a 0xf76270891282b3 0xc7c59f838311bd)))) (q (q (q (w 0x1f4c32a874716ea 0xf740ac805d0cae 0x56600b870b07d2 0x1b0c46d82c709c9) (w 0x196437f875b08e2 0x2caa1eecc15019a 0x2dd447488d30706 0x22fc32c8b3e87d3)) (q (w 0x272c587444b91be 0x3dc03987a30a0a 0x27d4595805d0a72 0x13860ae817d0aae) (w 0x4242c4c33d0d65 0x117c2c082af0556 0x232432c8b2b06ce 0x1c1c1c184e1111a))) (q (q (w 0xe0c27046ff8896 0xfa422586ff1226 0x5c0ac83f507ba 0xf7672788da82b3) (w 0xfa664486c908bd 0x83463b8e3d0b25 0xc7c147874887eb 0x3341ee83f50706)) (q (w 0x2cc46488c76851f 0x239c3c581870b3a 0x22245c3838d0466 0x29344fd831f02ea) (w 0x7543a889f3130a 0x1c4c3d787a30f4a 0x1c143ab85390ece 0x23a459f855702a6))))))))) (q (q (q (q (q (q (q (q (w 0x5c471887911b6 0x83438f4187861a 0x61e00b818707ea 0xf6c1f2804912e9) (w 0x67a0a3c76b028e 0x13a404c813d063a 0x51c382832b0a1e 0x25bc29c84690ac2)) (q (w 0x28643e98a431372 0x1d343a7875112ba 0x24dc1c1831f0e8e 0x237c44689311226) (w 0xc34385828f030e 0x2ca20c3c159002e 0x113418c8ae70f26 0x7340958b5915aa))) (q (q (w 0x271c59441cd82ba 0x2b5433283191d1e 0x183c1c1815d0256 0xf740e6891d19a6) (w 0x1c620e6cc15019a 0x6fc12f420d867e 0xab40ca87bd0386 0x8a20cac157170e)) (q (w 0x19942bd41bf8132 0x8340df81950cba 0x272c52189fb02ea 0x1ea43d28751130a) (w 0x155c29c87af0f46 0x21e446d88e9117e 0x18c468419591c6 0x5f42ab858b00ba)))) (q (q (q (w 0x231446980f70706 0x27d20bec15d0662 0x5f459f80470632 0x11e00b81cd032a) (w 0x223c62584af057d 0x19441e08439048a 0x1674201806309ae 0x26401387d482fb)) (q (w 0x1acc1ed83e71bfa 0x36ac19e8317075e 0x502013c3831652 0x290c0df8dfd05a2) (w 0x9c3a3874d12ba 0x6fc2c4402792de 0x1ebc3a889851652 0x158c2b08381004e))) (q (q (w 0x214c15782ab0982 0x31dc0be89350bd2 0x223400b845f0e36 0x237c1c189371262) (w 0x27c07a402789ba 0x12bc3e7888f043e 0x31dc41483190636 0x4b45f6850510a6)) (q (w 0x14842f482fb16fa 0x3dc3328bb7126a 0x24c44468017004e 0x237c1c189371192) (w 0x244c464893707d2 0x11c46f888d1262 0x61c0ac8017039a 0x2b540958bc0804f))))) (q (q (q (q (w 0x2ca44d484e4808f 0x24fc09683190636 0x250446580470cca 0x224449d892f0766) (w 0x5640c3802711c2 0xd2c5b04027802e 0x2ca42e284ea808f 0x4ae1c18983136a)) (q (w 0x28643d7898514a1 0x263412641598f46 0x7cc6ae417d8e2e 0x33c43c88044830f) (w 0x123c43d86ad0832 0x11625681ef0c9e 0xffc285877714fd 0x1ebc230896f0a72))) (q (q (w 0x31dc15281390ef6 0x21e4471842b008a 0x47436c404591d2 0x193c2eb8189144a) (w 0x1140438e8118ee 0x11601383dd11b6 0x39e430c83c31c49 0x4e43ee41958f3e)) (q (w 0x31dc09cc2a51ede 0x73643c88e3032a 0x1ac21985510a91 0x140453585c5091e) (w 0x7bc3cf8e79144a 0x7340438e8118ee 0x236c02288e70b36 0x11601383dd11d2)))) (q (q (q (w 0x74421681a700ed 0xc7c1a880790f86 0x5242a888dd18ee 0x28fc4bd86b90e8e) (w 0x195c3e98655060e 0x236c00b804500ba 0xf62022c3dd11d2 0x134c3674077865e)) (q (w 0x2ce40a587eb18ee 0x1cca0a5c8db0b3a 0x19a41a881230072 0x10ac3138d1313ee) (w 0x16641a44123832a 0xdec0e88ca31a32 0x1c6c6806b02fa 0x3da4535882110a6))) (q (q (w 0x23c2eb8a250a02 0x236c0f78123010e 0x1dc0a588e70bd2 0x4e2035c8e907ba) (w 0x239c0358c771d02 0xf7402280770296 0x9c471887911d2 0x1ae1a9886c808b)) (q (w 0x12dc0c54077990a 0x3a340bf408f8aa2 0x19b419a4123990a 0x1ddc0d086f313a6) (w 0xb6c2d58f430292 0x5c0478123079a 0x23e1c185cb0b9e 0x21c04d818918ed)))))) (q (q (q (q (q (w 0x1532047c5b5011e 0x106453a81399716 0x3404784b51d7e 0x11240e88074811f) (w 0x35a203ac551096e 0x193c334842d0ace 0xa94251414b8b9a 0x31dc0f7814a82fb)) (q (w 0x1714047847102fa 0x1ec404f81888317 0x60a0cac64f0f3e 0x36fc337895d0c8e) (w 0x30b42e080f7065a 0x154425b851d079e 0x48c66c81838b9e 0x31dc190809b109a))) (q (q (w 0x344a487b1032a 0x5c424847108da 0x10da0e6c1870b9e 0xf5c0c14195832a) (w 0x21340918cd9066e 0x65463b83210136 0x344a487b10832 0x48e0c385cf002e)) (q (w 0x123c0c1c08705c5 0x7bc3cf87330312 0x130c3b4813c832b 0x14e41ed84270822) (w 0x13c214846112de 0x1bd475f877b0f5e 0x5f421585a5095a 0x65463b809b054a)))) (q (q (q (w 0x62c0c381cd0246 0x9c2e780450a52 0x15240438500827b 0xa640b384b70a7a) (w 0x1abc67880f710da 0x25243d886890706 0x172c00b800d113a 0x2614117418b83de)) (q (w 0x118c285877b0a0a 0x3baa0cac47112e2 0x6540438a250a02 0xf0c247818b00ea) (w 0x166c0f7864f1cf2 0x12dc03b418b8b96 0x1de4a4889d0aa2 0x22746428e8d00d5))) (q (q (w 0x12d42d5406b9292 0x3e607c81c0832b 0x1dc03583cd0329 0x31dc04d85cb0b36) (w 0x9c022813d0316 0x704238817c8383 0x9c2e2818b18ee 0x13120c5c13d008a)) (q (w 0xa7c14d8dbf12ba 0xe0c0278a6901f2 0x252473f8195109a 0x26c2cd830d113a) (w 0x1dec5fe842881f3 0xa940be85a50dea 0xc8404d80f908e2 0x62c2cd879f18ee))))) (q (q (q (q (w 0x3e60228027027a 0x155209ec383063d 0x804234810b05a2 0x4f40c5c89d1292) (w 0x19543e987a30e8e 0x3e400b805d0cae 0x11e45ec40f9808a 0x188477341959d82)) (q (w 0x154425b81c18d32 0x52416d8c82839b 0xbe423d80ec83a3 0x117422b89fd18ee) (w 0x188416485d701c6 0x21c02a80f7003a 0x6841b1819f06c2 0x172c5ab81cd03a2))) (q (q (w 0x245c18680170b8a 0x1cec4ae84dd110a 0x1d244fd87471e76 0xe0c18f874d1486) (w 0x1704196866e803b 0x14741e78c2d0c8e 0x5c2a881cd0d32 0x336474581c080ab)) (q (w 0x61c02a81951d7e 0x1cec79d89fb003a 0xe0c18f87470e92 0x109200ec91d002e) (w 0x12466e85610c96 0x290c2e28e8f0d2e 0x1d243a6879f13f6 0xbec2f4831f18ee)))) (q (q (q (w 0x742cd891b0706 0x221448e8917002e 0x1f4c3a3813c803b 0x247400e805d0cae) (w 0x114013801701f2 0x1563578c76803b 0x21b4020889d1292 0x12ac00b826300ea)) (q (w 0xee41614041865e 0x7bc28040ed876e 0x10ac043809b18ee 0x1044338edf0b56) (w 0x3b419784ab15be 0x86401c8cea8083 0x106475f81f31152 0x2ce43d587eb04ca))) (q (q (w 0x21240c140398b3a 0x134c15a8a250c4e 0x344c169851b0d7e 0x3e62e686691992) (w 0xf54003803514d5 0xe40f780f90e66 0x1d603a807681f3 0x10c05481670829)) (q (w 0x21340d380bd0172 0x119c236811301fe 0x20413f87af0656 0x20bc14c829f0536) (w 0x19341c18e0f14d2 0x22744a48e7f00d6 0x10e2118c770136 0x169437a87af0655))))))) (q (q (q (q (q (q (w 0x1ae23882a502fa 0x1d443083c10086 0x5c07c8c770136 0x10401c805d061a) (w 0x10e0138045003a 0x1b1451884e90a79 0x16ac1c18cf10532 0x11c450d844880eb)) (q (w 0x3464689407580ea 0x29ac13081670712 0x21c2808a25052a 0x1742a8857300ea) (w 0xd446c6407583de 0x189c0de8d1313ee 0xf4403a8acb0962 0xedc3cf87330786))) (q (q (w 0x276203ac5cb0772 0x1ebc19584690226 0x29a414f829b04fe 0x252473f864d0706) (w 0x28fa03bc09b113a 0x1dc238857909de 0x275443840778136 0x1d1c11683a101ce)) (q (w 0x75413f86110f92 0x29a43da829f0536 0x39fc17c838305be 0x26c44e894912a2) (w 0x26c03580770aa2 0x10c1eb807518ee 0x17418680170072 0x9c022801d0082)))) (q (q (q (w 0x75402c8afa8083 0x9dc3da876d05e2 0x158c2b082df0202 0x26e474786971bfa) (w 0x1cec52689fb1486 0x1d1c3a4874d0e9e 0xe0c72e812d063e 0x246c48b8885123a)) (q (w 0x11400e80390082 0x760138529002e 0x12dc224851d02b1 0x209a020c4710aa2) (w 0x47c2c64043869e 0x68a022c9670ef2 0xd82035c4ef0c2e 0xaf432381491346))) (q (q (w 0x1d615f85e10a96 0xb4420b83f90589 0x25404c8155033a 0x274c177836080ef) (w 0x3d041fc86f30f16 0x3b02054cadd033e 0x27c449842d0cd6 0x52c2de84370312)) (q (w 0x107a05cc64f03de 0x192c02486150f16 0x1e7c34b85c50c92 0x2e449f859b0ffe) (w 0x245449d8891002e 0x1d34521874913f6 0x23840138383063e 0x24fa024c01d1282))))) (q (q (q (q (w 0x3dc0a488650a22 0x36fc0d08d01133e 0x12463b8db9054a 0xc7c3a3895d12da) (w 0x238401389410706 0x2502024c01d122a 0x195c3e98747027a 0x238400b804900ba)) (q (w 0xbc427e4049803a 0x11bc23582770552 0x33c444940b98992 0x31da05ec1ef178e) (w 0x2a5c14c80bd1ede 0x20ac33184b10172 0x1a5c01d85510c8e 0x1cec4fd8a431526))) (q (q (w 0xc7c3a387490e9a 0x24fc4a087ff0706 0x238429480170072 0x7402489151276) (w 0x3244cd401d804e 0xb1c08680da8077 0x203c35e89670d82 0x2e64a285c68093)) (q (w 0x1f4c3e8825d144d 0xac41418452817b 0xd9c22989488193 0x3a5c0dc40db8fa6) (w 0x16e414b82450bba 0x14145918503010e 0x17e2073c59b0856 0x1fd40de845b0b22)))) (q (q (q (w 0x266207cc3c10b96 0x215c2f187af029e 0x15441dd84410892 0x29f42ec40ff918a) (w 0x2bc07b80370142 0x116a01bc1490d56 0x215c0b789eb0bce 0x104c07f854d006e)) (q (w 0x39c256849f01f2 0x32440f8383002e 0x21d403988d3182a 0xde2cd88bf118a) (w 0x11241f285610005 0x5641188a170bde 0x26c0be82a51e9a 0x212050c38309ba))) (q (q (w 0x2aec02684b70906 0x21c06b81150a96 0x3afc256842b0a0a 0x12b443b404d9bda) (w 0x12dc05783cd0a96 0x1cac56c804d0286 0x28463b80370d1a 0x234c60a80c9103e)) (q (w 0x231445f887500e6 0x6f201bc01d004e 0x33640738bc7095a 0x31dc42c85510532) (w 0x9b42858449017a 0x23a41ee86b91042 0x1f4c3d18879138a 0x196400b82170b36)))))) (q (q (q (q (q (w 0x16cc26f8204810b 0x286282850301ee 0x12644ec84131dad 0x191c24480a10a16) (w 0x1e8c16386310c6a 0x196440787e30fa6 0x236a050c59b0b2a 0x21600b80a1010a)) (q (w 0x239c4c183e50b91 0x51c34687bb009a 0x31dc2b0872b15b2 0x11a4285820d0892) (w 0x23a41ee86b91042 0x1d1c29488e3138a 0x1de43e987d10f46 0x9c00e808512ce))) (q (q (w 0xdc32c8017042e 0xb6c1c18444809b 0x1742050c86d096e 0x173c34680a10e0e) (w 0x9f2050c65904b6 0xcfc19e825102aa 0x2ca43ed8b2b00b2 0x22744a480db0706)) (q (w 0x1d6c36187d30e8e 0x19644b386c1037e 0x4ac05c40c9858e 0x19643e987470d6e) (w 0x226206dc70708e2 0x3960d881b501ca 0x2e6c072850b01b5 0x5c02680a10192)))) (q (q (q (w 0x7401b80850cb2 0x1094095404d804e 0x1584420833d0a42 0x17443078a311652) (w 0x236c442891d04f2 0x1f4c3a3804d122e 0xde00b80370cb2 0x3054100846903e9)) (q (w 0x233445f88750406 0x1de43e987a3118a 0x31d41fc404d92ce 0x9b423480bd0076) (w 0x238c43c88e907ba 0xee08687d30f46 0xec2c281af0091 0x434199880f0d7a))) (q (q (w 0x7c04e40498cae 0x1b440aa83830da6 0x236c442891d0b0a 0x20dc2cf80530092) (w 0x203c36086bd009a 0xdc02e865712ce 0x740138529002e 0x15ec2a8819a803f)) (q (w 0x2aec0a489d701ae 0x16cc0c686390d02 0x2534376851f01ee 0xde29184ab0a52) (w 0x2aec07e814915b9 0x142c29084991076 0x1425583dd006e 0x14cc1898268806f))))) (q (q (q (q (w 0x6342a882630c8e 0x3dc0de85b31dbe 0x5c4a686ed0a3e 0xe0c006859d0956) (w 0x2aec0a48960810b 0x148424c884d0143 0x2162558383010a 0x35c2bd85190379)) (q (w 0x18e43408abb0292 0x147c07b85b3031a 0x1bb42ce84ab129a 0x1d446408adc8193) (w 0x3cb455d87af0292 0x11c4064850b0932 0x6f2042c4ab010a 0x98c1e6884d11f2))) (q (q (w 0x3b4006886d0aa6 0x39433b835481b7 0x1b040df80db0856 0x1f4c4b3825b0fa2) (w 0x16742558017010a 0x2aec3618ef6810b 0xfc434088070626 0x63432386390d2e)) (q (w 0x5c4a6851f0b66 0x210206dc3830956 0x36c29084990142 0x246c1c18e5d025a) (w 0x21448b8885123a 0x14291859d006e 0x7401380170956 0x191431f4037803e)))) (q (q (q (w 0x4fc6ca4085918a 0x52405784350152 0x23342a585471596 0x19ba050c29910ea) (w 0x1ebc2e28751005e 0x2a42748f2d0262 0x284244863700ee 0x214c2a885610ac6)) (q (w 0x30ec30585e91a16 0x21443a88cd0b3a 0x1ac45f88d30706 0x5c4628c1500ba) (w 0x191c1f587a4805f 0x2162a889390892 0x2863d081810a95 0x22a42e28f691df5))) (q (q (w 0x2842588ebf03e2 0x234c00b8ded010a 0x2c9a042c8bf0706 0x4c417c85c507ae) (w 0x2a408284e901c6 0x158c03a848900ee 0x342c42985510ac2 0x23340428c3b0bd2)) (q (w 0x22fc469838310ea 0x31dc04a8099010e 0x305402e806b19f6 0x3d203ac017118a) (w 0x1ebc155827f043e 0x142c2f48f2d10a6 0x1d42ce802f1876 0x17400b806b010e)))))))) (q (q (q (q (q (q (w 0x234c1c18c15119a 0x5c02688bf118a 0x6c40d9402f80ba 0xec0c5867706aa) (w 0x4344cd858d0132 0x196c3e987d10f46 0x183c63a83768077 0x221448e82051462)) (q (w 0x1e3401d891711b6 0x1ac43e989670f46 0x174017810d0cb6 0x9c2948017006e) (w 0x332017c01f003a 0x234a01bc96f0fe2 0xee24485571006 0x1414283849f0a29))) (q (q (w 0x15da03ac43d009b 0x16e04a81a100b6 0x112a03bc2a7025d 0x12b4070408587ba) (w 0x2660f08c76812b 0x31da054c24518ed 0x90c63b40af8472 0x39e0f68c7681cb)) (q (w 0x31da076c1f118ed 0xa4463b40f59342 0x3fe14b8c7681f3 0x31da080c24118ed) (w 0x27c63b4105851a 0x44e0f28c76813f 0x31da08ac2b718ed 0x2a1463b411f856a)))) (q (q (q (w 0x4be1398c328257 0x31da09ecb6d18ed 0x1a4463b413f98b2 0x51e6178c768287) (w 0x31da0b7cc9b18ed 0x32b463b417d9726 0x60e6c18c768303 0x9220c4cd7518ed)) (q (w 0x1ce463b418b84e6 0x6564c68c76831b 0x31da0cdc273145d 0x18ac63b41a79bda) (w 0x6d656c8c768367 0x31da0e0cbc718ed 0x1fd463b41cd9a82 0x7863438c7683a3))) (q (q (w 0x31da0f2cbc918ed 0x1a7463b41ed8df2 0x31e0638c7683df 0x31da0f8c2731ea9) (w 0x18a463b41f58dfa 0x78e0f18c76840b 0x31da10bcbd518ed 0x334463b42198526)) (q (w 0x1e603c8c768453 0x31da116cc0718ed 0x26ac63b403f807e 0x8ce3668c76845f) (w 0x31da11cc76118ed 0x149c63b42118422 0x5ee0bd8c768483 0x31da109c21318ed))))) (q (q (q (q (w 0x115463b424388b6 0x9261da8c76848b 0x31da126c7c318ed 0x11f463b414b8296) (w 0x10e0218c7684a3 0x31da12dcd1f18ed 0x193c63b425d885a 0x986784805c84bf)) (q (w 0x14e2132c28b14d9 0x168c318425984b2 0x2441d8426d8b52 0x1f8c13685c684e7) (w 0x9f61638277901e 0x9fe6988b3f11e5 0x23ba09ac7b90269 0xa0e43e88f508fe))) (q (q (w 0x20dc2c28ae11799 0x1cec36086bd0e8e 0x2ba2145c7410e7e 0x1552146c3a113c2) (w 0x11a4052810f01c6 0x43e0868494814b 0xdf40fc81af0999 0x16045f98c6706fe)) (q (w 0x1f8c136875b0e6e 0x7e633e82c7101e 0x1cdc361826b073d 0x1fea135c3830ea2) (w 0x1124785428f883a 0x1f4c19d87470f46 0x136c1cb85fd0616 0x33c00686cb0916)))) (q (q (q (w 0x3afc32986e11b6e 0x12640da83c1009a 0x236a148c0170d1a 0x5c46b88e10092) (w 0x9b42e382828093 0x1f8c2e78049058e 0xa4e32c8017101e 0xa4402e82958a52)) (q (w 0x62c66d8f210b62 0xc3432c8d150bf2 0xd7c39e84f8852f 0x1c4244837b0786) (w 0x3afc1b7830b18da 0xf0436580f105d6 0x5c2e5865f0cd2 0x58c244854a80e3))) (q (q (w 0x3b41e1813f020e 0x16f42dd81d7020a 0x3c4333807081e3 0xb1c10f8659061a) (w 0x23bc1c1835e80e3 0x3439885fd13a6 0x7d40eb8ebf0b0a 0x6403884b717ca)) (q (w 0x196400b810d092a 0x1740b982c7043e 0xa5c18686590522 0x177c66d8f210b62) (w 0x1c668a85f90316 0x29d409781b50371 0x207409c8b8b17b2 0x1c603884130872)))))) (q (q (w 0x3c646b801f11c1 0x18d40a484890a9d 0x203c3f182c71326 0x87c2ee80f10cb2) (w 0x140a083c595002e 0x1224337812f8b66 0x18c431a833b0c8e 0x1cdc2ca82c71aee)) (w 0x196440787e30eb6 0x1c400b80f102c7 0x62e24c804d01ee 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,3874194599633979097127),(2,986406528108871734),(5,118210050277488),(6,14698045552),(7,98967590600843),(8,98967590600851),(9,1053922586415644778),(10,120406389178480),(11,1523835),(12,1277980),(13,12148154512),(14,102266863206465),(15,837732759992279105),(17,15238852620565615075362),(19,119859250577473),(21,121510666362994),(22,644050484868808726),(23,102261964152897),(24,12322906976431257542670),(25,12281446446),(27,193528677015640),(28,129207314604146),(29,522465707204665394816946192410),(31,842267148361449518),(32,4482954805129781751145448832884750),(33,837770147347193902),(34,302093037066771028585562628110),(35,118209782390931),(36,56219293858662652693659703),(38,986407080080015510),(40,1017933924456882290),(42,3711983045064565771851865851707421),(43,19914320314723049698986731454780826278353073987590),(44,11585104750433446281227),(45,12323713132860325617675),(46,1753174),(48,102816619585687),(49,129207045898354),(51,1950106471769767991),(53,302093339187486915507415277582),(54,129205166760050),(56,71032730817071365250506807),(57,119309226369078),(58,986406529585586326),(59,4169446099150908547089),(60,6863013038273462165550),(61,129207784415402),(62,15052993577442018426905),(66,65893320177511071457484858),(68,65893319875768244136017975),(69,7895891077769177489520),(70,61057653792539602598674478),(71,319904143113439464968781615596871640162363),(72,36876406962359739313782833),(74,986407080079597715),(76,100616656707630),(78,193132550029904561722414415878),(79,79724190720046),(80,581900130890490751962760790130),(82,3925353121693689193073428921385114483397156874),(83,264949393471234821048244518918),(84,129204093018158),(85,4501537040867929817135),(86,3579060207453001343001),(87,129204227498030),(89,102814740209757),(90,114855701297608541141172284),(91,450647050891303707042646458415),(92,38882393622869044733652857057513496622),(93,8043744249137301217306),(94,20273120539860895876457109579347918882),(96,10552798666439797186579),(98,2474746159650877599203890901147682),(99,102816619036718),(100,562090974494148361776161103952),(102,119853277724753),(104,972895731307823218),(105,1315900511058763356399636406255125243950809106),(106,34156102417216599887314958),(109,309012781162129581721859860996668619448375),(110,166076904941170052065149421253548726042650),(112,972895731106128019),(113,1841990940500246534),(114,129205167022126),(115,100616522227758),(116,129204897710126),(117,1585384726780051548),(118,11208286254),(119,7969961816029274513523),(120,102262299803706),(121,954879131560116373),(122,127556637483054),(124,96768433111086),(127,93469629595694),(128,102815813951534),(130,94019452526638),(131,581900433084903527239690076215),(135,391845606865649693),(136,8670811987840976789619),(137,11342766126),(138,97318121644078),(140,14429659271),(143,97318390079534),(145,319903976959939991854297516140035532513345),(147,7708211984171665776224917550620770),(148,842273746773524627),(149,103915459821614),(150,2474746159953330446584170760593442),(151,1049463522244354258),(152,4169450606599229603919),(153,15089648340169805389834),(154,1315896431492722451046758516827787334772916258),(155,20273120542336775586025423115068563503),(156,1058470171944501402),(157,111232982023375080175304752),(158,96766553808942),(159,657603620183785518),(160,1837523629186318408),(161,6899902023371278147630),(163,96768433135662),(165,581902246326059003194268082222),(166,15054128486197920202831),(169,65427049472058),(172,106695673542765265587658766),(177,4604641835110164798329519981649942),(183,846779546095403054),(185,12483158074),(186,157236270325771),(188,70727547518295752275615791),(189,102811988516910),(190,792727003308638254),(191,386274168627084996611693297678),(192,101716235460654),(193,846779545893888046),(194,36876591425291378552782870),(195,127557778727047),(196,8080516174183534911534),(197,4766908539582639459820497915461687),(198,129203958595630),(199,534855081235625604295036723226),(200,15200626083974213115952),(202,95117487726638),(203,465521978768795551508016021619),(205,549504030020591638),(207,19193348118),(208,19193348110),(209,19193315342),(210,7018560560293046806268540715917331),(211,1058470171943985198),(212,1058448727105191982),(214,8634058111276838215722),(217,6936818037214422122542),(218,124259243450414),(219,91819019944070),(220,94018043199622),(221,118207567323250),(222,124804368777350),(223,157235464822791),(224,96766755135534),(225,14905419600110310195234),(226,95117554827398),(227,99515601338502),(230,972895728824279086),(232,127557778333742),(233,1585386925266173968),(234,23757471843),(236,292186191726638993566467481634),(237,1751930493898776586),(238,15704932475),(239,1324087979945549830),(240,810742502202130478),(241,792726452881645614),(242,1058449279075696686),(243,1053942375812620311),(245,1841990940970115082),(246,7895985677552420020270),(247,6973711529760827613230),(248,1053962721878499375),(250,124258303926318),(251,8634058096986408353871),(252,292188609947240128096198123566),(253,7707617741215591200034429862510664),(254,4501537039220810154072),(256,2393596710266264444258884729978902),(257,819722210310291510),(258,842269897073451054),(259,1053944577855717440),(260,10201456664),(262,1441214007528054825),(263,14943150779229098229782),(264,68613440102104832433602606),(265,833264898251276334),(266,4169319980767075549201),(267,124256223830062),(268,1103511113872875566),(269,1630431714076123171),(274,166077403462533032285841801703639514218530),(276,124256626204718),(278,129207784398894),(279,8043744284320196837399),(280,279806186760325540494201708578),(281,6936818029516498550830),(282,102815948431406),(283,794823699591966690223344771094),(284,8670956121171598131246),(285,70730203777375976253259802),(287,284759458074755091228837298198),(288,1058448728111865902),(289,1062978719373680686),(290,100617461874734),(292,581892875748923361128489246766),(293,846779546632380530),(294,100617126354990),(296,6863013036624798703662),(298,21468247390529262825350474998267236302958167982114),(299,3724613749461285041430103975931019344799350811),(300,3925317732327529427855651474731282295419019290),(301,792724804016930862),(302,56221839838133988843479086),(303,7932937721840172687406),(304,104579979152631353932734490),(305,995415928601813106),(306,32342344757422828942909466),(308,702623118480785430),(309,1072092950501681467620797636655),(310,13651140118578511781938),(312,1288147151373320218),(313,166076905002044515557005532311546549952538),(315,20273120544812656365572459015518437422),(316,517949695235383321),(318,2474746160255451216500544313417774),(319,981849597335576640),(320,11142342363015744405542),(321,35667370412735572543496247),(324,1017933926738837618),(325,95207262244215233228267575),(326,3210026235790348443698),(327,8670987648017452056690),(329,581888037757987391855282020398),(330,581898014015459400005982806062),(337,128105655492774),(342,1824007879146037254),(345,2271877479334687806636249575604240),(348,990912328974418034),(352,111830139851395168316350517),(357,117657945448526),(358,8782575546688040497038810448838662),(359,36876480659258542838439965),(363,102816485367922),(364,115460868825202),(366,102816619585650),(367,1824012831176761416),(368,1017931725836279922),(369,66196436751861196020899854),(370,3367562265836156610353361436879653547649679366),(371,2474746158743924822443852277497870),(372,35666226511920676609376273),(378,436897546729095197),(379,549504031027224602),(380,1837523630058872904),(382,1823983689890152463),(383,684626314170916880),(384,128655411011707),(385,70125667499463421895819379),(386,4169401053257889136654),(392,6309484598225145389078),(394,36876296074706621500284951),(399,1441252493656334396),(400,1044953323332116595),(402,222846737750257574251306500102),(404,2474746158743924966568385329733658),(419,842266599142613106),(422,15090724729618878930958),(427,100617260572822),(429,302093037066725974994418155534),(430,35063018214920648196218906),(434,1072111386435963143930698194958),(443,8276094731445049899749492692541462),(451,118209782366361),(458,1292600171050139708),(460,36876591425279282112757785),(462,427414925912374008010874722203212058075182),(467,644050484600373274),(468,71031291813405979613388946),(469,986406528176308371),(470,71032472544638284533547143),(478,8670960626972396986483),(479,36876333112330300846219323),(480,14228750536),(482,70730204047590304023961654),(483,8670956121172739334298),(484,4501537022726927597615),(485,1468216364308684806),(486,8117553798961519894667),(494,102261091606586),(495,8670956120072355496050),(497,1058448728715903022),(502,1445722558380605500),(504,4501528030919896039480),(505,33249408052505628006105102),(507,842259452384034894),(508,15052993577442018517068),(509,481938492550144017),(512,134705007009907),(515,819738705199775883),(517,102816619053134),(518,12175256457150223441930),(519,128653062004760),(525,15704481870),(532,1504246261309030447),(533,66196436765379142869442574),(535,436897546729029661),(536,1585320401255915597),(540,129207784546474),(541,129205166555182),(543,10552596058884471709742),(545,104576584920183399508058138),(548,1585329197751697487),(551,114856623598783428123254844),(556,436899197003194382),(559,20273120539857872897757721362669256726),(561,12322920481182758518798),(562,7464206541842138004810708526923810),(564,193520556695629),(569,4501537040870010265647),(570,837769593967476787),(576,14630641754),(578,1712272),(579,1860049875405463639),(582,120410684145750),(585,119854217306205),(587,36876591425296875909652494),(588,14564384972),(589,7708172374925484589084449125662746),(590,282277532887434866873424109578),(592,118211795902578),(594,120410819158130),(596,8634058074444272427087),(597,120410953375858),(599,118211661160562),(600,120410684416114),(604,35667370210051597132808206),(605,34156213156227835219886102),(607,1823976542460633098),(611,532377691032761957641855033358),(613,100065222246415),(615,842273745968218226),(616,7859263338288086687922),(619,129207045775474),(620,127556637876270),(623,134155989614649),(625,102816686727334),(627,842268248410013742),(630,100616723611694),(632,12765696388745191374874),(633,827014676446357344867326672910),(634,12618104419557713788950),(635,2028481147634597968354644743766022),(636,12618104419007622332438),(637,80273610948623),(639,71946940010588466384209110759232618518),(649,119859250200603),(651,8295807620930489154326087764033546),(653,98968060395688),(655,986407080079966322),(657,8338914727845095194738),(658,986406529988247702),(661,4353927050686886502425),(663,4501537039220406927379),(664,981870486714253360),(666,986391133134307406),(667,12765696388745191374922),(668,193520556802128),(669,100617260548142),(670,292766964349321230),(671,1058448728111824942),(673,436899746691596305),(685,15570616391),(686,176477723402254),(692,129758144053362),(694,1504245711217672239),(695,10469769277),(696,3023201),(698,842273747646120104),(699,12322934001327489499150),(700,4169401060405050466326),(702,6899906535768945041562),(703,70730241085215083955568755),(704,4501537039218662408248),(705,556721560728350062830382300209542922141730),(707,4501537040868869095441),(710,549504033107394574),(711,4058499894839288709134),(715,23757406307),(716,16443154546),(717,15705333875),(718,15772442738),(719,157236001693722),(720,909408),(725,120405785362544),(726,986406526230118514),(727,8043591158639566749851),(728,98967590625448),(735,292764765326065678),(744,20273120544813563207695792702457602103),(745,4169446096400384753711),(746,1360147563759820814),(749,6715425585332478730355),(754,15168381126),(757,4353683833214512316430),(761,10588944561999224250427),(762,1058458625931321514),(763,15906717868),(764,15906472108),(768,70728875611800470142246971),(772,134154512908402),(774,842271545871089778),(781,950359589014364275),(785,58491832831300270303799764283262353418),(786,134705409581170),(787,124808731189362),(791,13651572516919498924133),(793,36876591452328371358941234),(795,134705409843314),(796,16443416690),(797,3948035627919969058863),(798,117655731068992),(800,450653700130926089534008123472),(801,1017933926604423282),(808,124259244089458),(818,129200267124759),(828,128655343706227),(829,123323420558933361697587225),(831,6752057835009528569915),(833,247604632505755320172889169930),(834,101716369694873),(837,124257364779122),(838,15168364745),(841,8080516178031825715357),(848,58488060295680909879444526587036581913),(849,1711431636585504828),(851,4390680905253208326191),(852,233104653336686),(858,1360122824748253219),(861,15089887040847405711394),(863,98967926169768),(864,3514655),(865,3547451),(867,96767426256942),(868,981902378725490711),(874,6899906535768945041547),(875,6530696906126289018940),(877,79724190687278),(878,1098981675721973874),(879,3449113),(881,4058495388490882269198),(882,3318043),(883,71031328720404924974973062),(884,1058473470143823986),(885,3416349),(887,64984264341325538950602778),(888,208915397386300),(890,130870278707375524349861902),(893,98967590600871),(896,166077403462540459926594049843149765099535),(900,3186983),(902,65890958706036510831607837),(903,3350823),(904,3874140545991747928098),(909,4390834039735837974575),(910,411079378153817808309071771250501725012002),(912,3481903),(914,34155991687194967395319822),(915,123624471422198707850117154),(918,6973711533059362496566),(923,3547447),(929,1932106369059225679),(936,3547457),(937,12282175623),(941,237502699847790),(952,842274297670320242),(955,118761685704839),(956,3514703),(960,118761685377159),(961,115461271756914),(963,4353918048985189834794),(964,3449175),(966,3514711),(968,129206173704365),(970,4501419935184130883598),(971,1917039),(973,3514715),(984,80273610948720),(992,1017916332539568242),(1001,227057339383918),(1004,6936818044912748806259),(1005,4353927033092552671274),(1007,35667591841229998622474290),(1008,1017933924859535474),(1009,3449203),(1014,4501500998328492015671),(1015,126037084249176273226006554),(1017,13577312603838975057999),(1023,15704367200),(1031,230905630081134),(1032,1053962721878532243),(1033,963853889651286094),(1034,12483256435),(1051,157236001693710),(1060,1179729),(1061,124255217016946),(1065,34156213174242234870497328),(1066,36876591411782778492264474),(1087,80273610948672),(1089,391858252256043022),(1091,80273610948686),(1097,80273610948704),(1101,842273747041992818),(1103,100953939450947229094297614),(1104,115461137514610),(1105,6899897520321339637874),(1111,1292595221972615247),(1113,228706606825582),(1117,6899902032168378056819),(1118,981904029939548275),(1130,14630740083),(1141,15704481907),(1167,995413728706117746),(1168,4280081524296612544560),(1169,117657945636953),(1170,102262501015599),(1172,4243246583495850123290),(1191,129206710583410),(1195,9664077871),(1198,3383583),(1203,235303676592238),(1205,8634062633022300176498),(1206,3383599),(1207,193520556769360),(1210,6775141881294957427093696311558214),(1214,100617260703894),(1218,3547423),(1223,34156102367665457033764878),(1224,1441214007528063023),(1229,549504033107427350),(1234,1288082823433101326),(1238,4058639521273291685902),(1240,43525498965740446626021424),(1241,126039150752886889338339354),(1243,102816753819802),(1244,3514721),(1247,3481935),(1253,3383643),(1259,707150362641645626),(1260,193520556802136),(1261,29319845686888028321480733),(1262,70726329902555008782991400),(1263,4169256925423617753102),(1266,819738702581866553),(1271,10588962553305237864470),(1272,117659958960192),(1273,3547439),(1274,436899197003194390),(1277,3416445),(1279,909376),(1282,103366643826827),(1283,194068164870192),(1291,33247858386374253621854222),(1292,3383631),(1295,3416411),(1299,4501537039218662408240),(1300,35967941462492770755461134),(1302,1053928081825734717),(1304,531485233531805744),(1307,119857237196827),(1311,4501537039220810154064),(1313,3481969),(1316,14631010397),(1317,129206173802669),(1321,20273120544809028702647381591798988826),(1323,1585386373430124623),(1324,130306826453197),(1335,986400482137440410),(1345,3481963),(1347,11585073225236054728730),(1348,3416427),(1350,7416487435123968778406),(1352,15704383535),(1355,1657386792460615728),(1358,128655075270710),(1360,85769491177500),(1361,34156139337732942140547119),(1364,127558517203158),(1365,119311374540934),(1371,531486882799247407),(1373,120410617782426),(1376,4169446099700664623133),(1378,4353913537139225280591),(1382,175926222979101),(1383,1630365194696540234),(1386,157236270161942),(1390,436897547735482390),(1394,4095614084111017828381),(1397,36875816580977688884953114),(1403,13577312604388730871887),(1411,549504031027224598),(1412,531485235679551576),(1416,4501491993326784045104),(1417,15089887047995372142626),(1421,4353724365611158675470),(1422,1058470171877408940),(1424,175932330344496),(1427,127558517178568),(1430,111225344855148633803726895),(1432,4169432588352093806640),(1435,116010826260627),(1439,531485235679551568),(1446,986403780672577675),(1447,36876591425302374742835242),(1450,11806425149669825175577),(1455,193520556769309),(1457,1540279456911474743),(1463,4058499894839557144590),(1465,128655075172406),(1479,111225344864161880439529519),(1480,117269494144196338226946082),(1485,4501537040870077562959),(1492,391843957598208014),(1493,122105197422654854925770786),(1497,102816485294234),(1498,14020074998953057017948),(1499,981884784526180375),(1500,12214722614),(1506,12282290222),(1515,96768432914478),(1517,1058466873409495179),(1519,1288072927828631577),(1521,842268247806033966),(1524,9866182799),(1525,96768164479022),(1526,118761685434503),(1528,7896026161564581511182),(1529,4501537039218662375472),(1531,1058449279075721355),(1537,8043600157041654235196),(1546,100062068351030),(1555,157235464552465),(1558,14430052502),(1563,1053962167491756074),(1565,1053959972763656298),(1572,103915862761628),(1573,98416425255046),(1582,15906611372),(1585,11031603344631304355874),(1589,1058470169796755610),(1590,15167774855),(1592,8634058090387056885786),(1604,981902378725728346),(1607,5234892847),(1609,4295352335),(1612,432378003511787545),(1614,98967590600768),(1615,436897547735482382),(1618,13490241673),(1621,102816753819818),(1623,15167963207),(1628,15704383552),(1630,12322906976431257542726),(1632,1053962723422060682),(1641,119853277749326),(1644,1058466873409249419),(1646,111229808989739618155634736),(1647,842273747645841542),(1648,990912328639144093),(1649,66497856761726133561598091),(1655,128655411290235),(1661,100059182391311),(1663,14564270246),(1664,157234122432526),(1669,4169446099150975918140),(1670,109412288189645163655348266),(1676,8634098664021563957402),(1681,85221816000646),(1685,124806650757288),(1688,6510223424),(1700,990912328102273181),(1701,1058466323049701515),(1715,15705260155),(1721,128657491091546),(1735,118761685459079),(1738,117659959230487),(1744,4169401058206027210774),(1748,1441214007528095791),(1754,197919140020263),(1756,6442835983),(1757,355810761995763734),(1759,157235464757270),(1760,409872649758679065),(1761,842272098311438490),(1764,1441214007527989277),(1769,1062978718434410635),(1773,6126025545815589565057008316809254),(1774,85767141990461),(1775,10469892124),(1783,909359),(1784,4353868498393367126038),(1785,1058458625931436205),(1786,4501537040867929849903),(1790,111234162448364260909916233),(1791,15704481888),(1792,1022419930287661190),(1795,102816485187731),(1802,124258304204935),(1807,828762946549137542),(1812,981863890114289680),(1814,85769423691837),(1815,1441237647028060207),(1816,119857237327899),(1819,481935193209544718),(1822,7516577807),(1829,986374640459890766),(1835,15704481904),(1838,15704367182),(1842,98967590600816),(1843,1053962166686457949),(1849,70728875764939349811650614),(1853,15704998011),(1861,85768417288270),(1862,85769423954013),(1863,14020579405408447873084),(1878,14020579458185006104636),(1884,968376736571383955),(1887,129202415288454),(1888,986407080079843475),(1893,6936818045460759527558),(1895,13651140118578511626275),(1897,85768417288256),(1905,990912328974688403),(1906,111225344864161882050142255),(1921,127558516924462),(1922,1058448727910498350),(1927,4169432579004432842799),(1936,15167987758),(1939,1585329197751689295),(1942,1585329197751664719),(1955,4243043903368327520278),(1965,13288939566),(1972,747675611052908593),(1974,4442229025608407145265993475612694),(1975,13577312603837364183087)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2559923 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa4604a8d8f0379 0x5cc4ff82790412 0x17e403882430316 0xa9405e418b8932) (w 0x235c47488db07ba 0x37bc492816310f2 0x126402680f70316 0x58e0388659002e)) (q (w 0x9b4492802f0505 0x1f8c2948049058e 0x12632c8017101e 0xa520c5cab71239) (w 0xc12024c05d0092 0x2f5c4a48917010e 0x178c14c839d07fe 0x6c410f815501a6))) (q (q (w 0xa341af8a87067e 0x19642e7810d0516 0x5cc4ff8383058e 0x37bc02e80170b42) (w 0x1262fc81630092 0x9e410485210521 0x34e083817313fe 0x4340878aa104d1)) (q (w 0x15ac1498173058e 0x178c069805d077a 0x104c03885290486 0xb1c07840d38092) (w 0x5c40787e30c6a 0xe0c529410f8cb2 0x43c0b989ff058e 0x1104244854d0292)))) (q (q (q (w 0x196400b80d314b2 0x12420980710b2a 0x178c6f7810681a7 0x34c024841300e2) (w 0x235c59688da820f 0x1f8c31a8475058e 0x37bc3e9880f0fa2 0x179c52c8489124a)) (q (w 0x5c18680d3020e 0x12403885950cb2 0x23840b980848093 0x9f413f88f480e3) (w 0x1c432c80170b9e 0x5741394085861a 0x27fc24983bf0112 0x5c04284810b42))) (q (q (w 0x124042c30d00e2 0xb1c32c82768113 0x23d44ff827e81a7 0x9b42e88936820f) (w 0x1964163880f0fc6 0xa7c19e8134821f 0x9ac2ab889d0442 0x2adc21887db1462)) (q (w 0x41c163818b021e 0x173c186892500e2 0x37bc3e987a30eb6 0x224038c659002e) (w 0x181407840498092 0x5cc078408991b6 0x5041ed8974821f 0x16c28b41358ede))))) (q (q (q (q (w 0x259c3bc875b130a 0x1de42b1813502ab 0x2e6c4b38a3f0986 0x23f44778d3113fe) (w 0x173c43e88f711ea 0x137a09ac5290cb2 0x96c3238f470b6a 0x1343ef819501ee)) (q (w 0x16543c885f50bce 0x7140d384190486 0x82429080951b1e 0x173c05780d304f2) (w 0x4d41c182c70cb2 0x1346f7802e809b 0x5c024810f026a 0x25042d085d0809b))) (q (q (w 0x1a6a0aec6591276 0x201c1bb85390c0e 0x13fc2c1878f0f5e 0x19642fe8917110a) (w 0xe0c146833d021a 0xb7c2a14163858e 0x9540e18df10566 0x58c44e8949123a)) (q (w 0x434146833d067e 0xe0c16386590b9e 0x13402e824f01a6 0x43c09a85cf02ba) (w 0xc9a024c0170092 0x1cdc13a8227014a 0x1f6c44e89490f46 0x62c3e9875b1462)))) (q (q (q (w 0x1740248def156e 0xb1c09a815d009a 0x196400b85cf021e 0x12403880848093) (w 0x1362f384648093 0xba038c1d70ab5 0x21646b88e102e6 0x8e402e89f10401)) (q (w 0x34c44ff89f511e6 0x21f447b88f511de 0x25043808914814b 0xbc2c688911276) (w 0x1240428665002e 0x10e4188813881a7 0x24400a410f8826 0x15442b485e71622))) (q (q (w 0x14400880a1015e 0xf040fa8ebf0962 0x34c2d08383021e 0x8e40d3805d0cb6) (w 0x6342ce801707be 0x1243328085014a 0x17cc56a4015861a 0x5401385a10902)) (q (w 0x214332830d014a 0x148c47940158092 0x34c40cd89f513e2 0x1c6c48a405191ea) (w 0x14401780d31282 0x199404280151bde 0x1242ce830d002e 0x1262908094802b)))))) (q (q (q (q (q (w 0x141a028c2b1144d 0xbe204ac50b0786 0x112402d851707ca 0x23d44778af71e5a) (w 0x26143e987d10f46 0x21f44b387790eb6 0x23f447d85e911fa 0x1f8c07882c704da)) (q (w 0x196400a8679101e 0xaac02c868280b7 0x2454112838308be 0x1b0c01788911282) (w 0x1f8c163826d0eb6 0x196400a8679101e 0x19e405c833f067a 0x16c32c81f9002a))) (q (q (w 0x16600a879701e2 0x23dc47e80c511f5 0x196402c88d710fa 0x16202dc0150cf2) (w 0x196455b40a18112 0x22740ec8950814b 0x284163826d014a 0x164548880f0fc6)) (q (w 0x16c32c80150cf2 0x16e0d886b480b3 0x2862f4838d08c9 0xcf41c687d108c9) (w 0xa940558df50fa6 0x543cb802e814b 0x15841f28140815f 0x11243f9846902aa)))) (q (q (q (w 0x21f404288ef1736 0x23d447d88fd11ee 0x39ec3e987d10f46 0x2b7205cc0151972) (w 0x14840a4883d01fa 0x98c06482b90a16 0x992062c30d0a46 0x31447985130aae)) (q (w 0x27c44778d31040e 0x23ec02c830d0172 0x2bc05cc8f5002a 0x2c4430389da815f) (w 0x3161c185650122 0x211c55d81491931 0x12ac06d85210932 0x17ec02e80270a46))) (q (q (w 0x24fc3ff8601025a 0x2bc448893b1282 0x39ec0428059061a 0x97200ac0b9002a) (w 0x2fac05486bf0696 0x9e5e2804309da 0x1ff40c881fb13b1 0xbcc05040598f46)) (q (w 0x2860ce823e810b 0xb62054c1791125 0x2ee400f40af895e 0x7e00a88c11196) (w 0x7400f40b981d2 0xf1c26c40c98172 0x2f1412f814b1c96 0x9140f6851a81a7))))) (q (q (q (q (w 0x36e5e282510a76 0x9c11b80791025 0x68c0cf80870292 0x34c02e80db01ee) (w 0xc7c6ef874712ba 0xe0c02185fd018a 0x5cc352867f0902 0x24740478122804f)) (q (w 0x59c20c824880f3 0x9341a8875304ba 0x1546ef80790116 0x1204013889d1292) (w 0x1a940b985a10cfe 0x7c02180b90192 0x2ee40174027902a 0x5600a88c11196))) (q (q (w 0x7400a402f81d2 0xe42404043805e 0x10c35281730cfe 0x9c00a8017005e) (w 0xf0c283805c804f 0xf2402280f70a16 0x324c477819b1736 0x1060208cd8805f)) (q (w 0x6476988af1a01 0x23d447e8ebf0082 0x53c1d6885a8083 0x1ddc2858c9f0292) (w 0xbc31e84ad0082 0x324c22c88f305c6 0x23f447788f51a62 0x22433e801f1bde)))) (q (q (q (w 0x1c42314041804e 0x740204043850a 0x1060138def003e 0x23cc02ac4ab0855) (w 0xbc035805d08b2 0x23d46988c93002e 0x37bc46b88fd11de 0x5400e8041004e)) (q (w 0x23ca013c0271bde 0x106477851307e6 0x68c32583850729 0x11a2038c1eb0d76) (w 0x1e6285807d02b2 0x1e2044c2310261 0x2a441e804f00e2 0x142c76080ef0eee))) (q (q (w 0x263c150829d0112 0x1ac31e80410bd2 0x34c40198c93005e 0x23f447788f511f6) (w 0x7c33c887d11ee 0x74013879701e2 0x7e0138797003e 0x9c3cb801d0065)) (q (w 0x15402e4071802a 0x324c017806b0082 0x23bc47a88fb1a62 0x1e5c00e801711fa) (w 0x1c400f8015004e 0xa9423880bc802b 0x76234867a802f 0x5200fc3590029))))))) (q (q (q (q (q (q (w 0xb5c00a402785aa 0x1061c88014805f 0x5202ac23d0029 0x39400a406b848e) (w 0x1e6306801480e3 0x52047c16d0029 0x5a400a40a982d6 0x2f61b680148173)) (q (w 0x52062c3690029 0x58400a40c982ca 0x36e1b8801481a7 0x52072c3750029) (w 0xde400a40e986e6 0x3c600f815e81df 0x52087c2dd0029 0x40400a4123846a))) (q (q (w 0x4b61c980148203 0x275a098c36b0029 0x281400a4135803e 0x52e5ed80148283) (w 0x520a7cbf70029 0x31ac00a4155868e 0x57e5a6801482bb 0x520b0c68b0029)) (q (w 0x5bc00a41438286 0x59636e801482c7 0x520b3cf050029 0x338400a416989ce) (w 0x4a6094801482d7 0x520b6c9b70029 0x15d400a416f9956 0x5e62be801482e7)))) (q (q (q (w 0x520c5cd4b0029 0x1dc400a408d811a 0x65600f8dda831b 0x520cdc7830029) (w 0x1f0400a41838306 0x7667038014834f 0x520fac7e10029 0x37cc00a41898312)) (q (w 0x80600f832483f3 0x1272103c5350029 0x2f8c00a4209803e 0x89675c80148443) (w 0x52113cecb0029 0x380400a423187ee 0x6ce0d98014846b 0x5211bcdc30029))) (q (q (w 0x226c00a42399a92 0x8fe3ec8014847b 0x520f2c1e50029 0x204400a424387c6) (w 0x91e3498014848b 0x52124c8a30029 0x1cb400a41ef83de 0x31e0638014849b)) (q (w 0x52128c53f0029 0x7c0a941f183e2 0x95636a801482a7 0x5212dcee30029) (w 0x138c00a425d8816 0x186030801484bf 0x52132c4cf0029 0x2cc00a42699176))))) (q (q (q (q (w 0x81610280148167 0x52135ccef0029 0x86400a426d85c2 0x8b611680148433) (w 0x52139c2a30029 0x49c00a42758602 0x9de5d98014824f 0x5201fc03f0029)) (q (w 0x10ec00a42338466 0x9f666f801484f3 0x52108c2110029 0x6a400a42838752) (w 0xa2e00f82cc8353 0x5200fc01f026d 0x10fc00a41378dce 0x4460888014851b))) (q (q (w 0x52120c2410029 0x2c00a406d80da 0x5ee0bd80148017 0x52125c24b0029) (w 0x154411c4015832e 0x14440f419787fe 0x272148c8c111a6 0x146477888500a2)) (q (w 0x215a04ec11503c5 0x21d446688c10652 0x23ac08781dc83c7 0xd3c04c825e8527) (w 0x259c41b8a9c8133 0xa563c7878d130a 0x26141d1859f1181 0x167c0f142978ea2)))) (q (q (q (w 0x15bc14ec75b130a 0x232214bc75b052e 0x30da150cc15167e 0xa42151c21f00e2) (w 0x95a153c58d021a 0x11c45cd84490436 0x1f4c3d1875b130a 0x1aa454189670ef2)) (q (w 0x141c45e85088437 0x32406981c684af 0x16c41a5825e8553 0x41604c8123020a) (w 0x16c2155c5591251 0xabe1238041025a 0x1c401f84ad1981 0x3fc10581e08563))) (q (q (w 0x5a613b816917ae 0x132a0f0c10d13dd 0x216a105c1a10b3e 0x23ec47788f310aa) (w 0x7bc09682ba8567 0x45408f8172856b 0x3e4073827c82e7 0x23ea073c173040a)) (q (w 0x12c466041739a1a 0x4b402086fa840b 0xafe0a888f2856f 0x15fa161c115028d) (w 0x166c080803f036a 0xf1446242c580e2 0x216c15f82b2858f 0x215c0a888548567)))))) (q (q (q (q (q (w 0xafe46888c51192 0xa6407f802d1939 0x7bc15b8041021a 0xb61bd824d025a) (w 0x23cc47783fb11e9 0x17aa126c8fb1046 0x287c22142c981ee 0x167c4cd86f31ae6)) (q (w 0xaac46542cd821a 0x266c086822f10ae 0x21c01e422f80ba 0x266c36080f70342) (w 0x32475f403d92ce 0x348c12842ab81a6 0x14220a3c147022a 0x2102128c0d701be))) (q (q (w 0xa844d28bb7113e 0xa8c2c686c10ef2 0xb46038879712ce 0x233410183f91195) (w 0x232a101c34d106e 0x78e0ce810d03c6 0xb4e2d383f90ffd 0xb4c02884510c25)) (q (w 0x266c010805301c6 0x80c0f1818509ea 0x1f444b3878d0d82 0xf0421187970fa6) (w 0x19ba010c5c50b96 0x1f8c76780211552 0x129c02e8657101e 0x330400682b10912)))) (q (q (q (w 0x5b405f88eb0202 0xc241bd81d90032 0x16c401f802701d2 0x1e5c091859b1e42) (w 0x5440c7402180e2 0x28fc38680cd0a16 0x14603887970546 0x23444628d0b1195)) (q (w 0x54406640bf91a6 0x144117816d947e 0x292405f86590546 0x641bd87970042) (w 0x9c47581d901d2 0x166c79085b1007e 0x23f2010c12300e2 0x70c0ce8323067e))) (q (q (w 0x155c1568ac50c5a 0x17b40df84f301ba 0x10145a78787197a 0x25244a8891d126e) (w 0x1f441508cdd113a 0xa8c36087790e6e 0x87c4b3875b0fa6 0x1c43cb829911d6)) (q (w 0x232c2ab8b30804f 0x196446988c9118a 0xd72013c299004e 0x17a430a40dd8c3a) (w 0x6142488935126e 0x1f4c3e882c7021a 0xa642e283c30cae 0x170c3cb82c500ba))))) (q (q (q (q (w 0x3b40da82290b7a 0x1c4475859b0012 0x195c14b40218042 0x8a43cb805d0532) (w 0x2e4054803f036a 0x52403888eb0b36 0xf0c013418f8042 0x8a42de85c30b8a)) (q (w 0x3c842d882ed01da 0x9e09180710b36 0x195c1668b73045d 0x1ca0cec8eb00ba) (w 0x67428280510cb2 0x35c06f80191492 0x63c013803f0552 0x166c79085b111d6))) (q (q (w 0x2f40a4812300e2 0xa3446040218042 0x19c44b385810d82 0x19bc19d8bf10bfa) (w 0x7b42b985b509aa 0x8b4161851b005a 0x17432b8cc10146 0x152c55d85250802)) (q (w 0xaf430d837b010e 0x3940b480d9001a 0x9dc13480ef0286 0x78414640278042) (w 0x12440a88794805b 0x195c46a802d1192 0x9a4120851a805b 0x21fa028c2430222)))) (q (q (q (w 0x7bc00785db0dae 0x3e00a837b025a 0x3c008812d01c9 0x1442cd8797042e) (w 0x3e01388d50042 0x16e4284802d00b9 0x312452480f903ae 0x186c6258019010e)) (q (w 0x6a40f28143057a 0x9c010822d0486 0x28fc0fb4015801e 0x714095809f1092) (w 0x1ff41bd8e8f0736 0xb652487970fa6 0x1bc451b821b1c61 0x4ac04381a11d5a))) (q (q (w 0xdec747802d0022 0x1f4c3fe89670d82 0x394016ca490f2e 0x842cd8217001e) (w 0x14601388d5002a 0x39cc71b80870441 0x23444648857118a 0x144038c6590bb6)) (q (w 0x3c00a859b042e 0x8413b80270042 0x8fc0e2839a801f 0x5605c80a9011e) (w 0x9e054808f038d 0xb3c2404015802a 0x17432b822f1772 0x5f41ff85b904a2)))))))) (q (q (q (q (q (q (q (w 0x3141338a4b01f2 0x8fc0a38d2b0032 0x23540a4822d0556 0x146010800f002a) (w 0x13ec2028caf1359 0x4d411881b70026 0x4e0a480d30192 0x161c2f4881b08c9)) (q (w 0x2fcc6ee8a2d067a 0xa6459082b3144e 0x6840438bd70442 0x1d444b386c1049e) (w 0x1e5c3e987d10eb6 0x4c03885af057e 0x1442cd8797042e 0x3c00a88d50292))) (q (q (w 0x94412b40518042 0x68404381670b72 0x259c4cd86c101ee 0x126a038c8d50292) (w 0x1d1c3a489cb13f6 0xe3c48e80910746 0x24624085a115ca 0x1c450f82610d91)) (q (w 0x41c04888b31336 0x1c611688d50292 0x174337803b025d 0x1cc46488c51196) (w 0x292403886590cae 0x8b410c816f0032 0x33201dc8d50292 0x292411d8a3f0dde)))) (q (q (q (w 0x17446a81490f2e 0xafc4b386c10b3e 0x1c63cb88d50292 0x23142af80dd1581) (w 0x234c46888c910ae 0xaa401d80710cb2 0x3c0a4801500a2 0x99c11f400f8042)) (q (w 0xd47ad82bb0036 0x3b407f80f90db6 0x23d2007c021001e 0x191c1048a270d46) (w 0x84c33784bd0532 0x14c285818517d6 0x1fb4086859f010e 0xa4415386c10ffa))) (q (q (w 0x561bd89670fa6 0xa6432383ed0745 0x12242968beb0c12 0x1e3441b84f9010e) (w 0x14b405a40218d82 0x2fac04388830912 0x1d3c40283a30532 0x399c3f740218042)) (q (w 0x167c2fd86f3127e 0x79c65c80210176 0xdec00a8b731ae6 0x54c644402180ba) (w 0x2fac05881928077 0x14608a8081043a 0x1d3c10a89b903a5 0x3da442983a31cba))))) (q (q (q (q (w 0x1445f48849049a 0x14141e080f7019e 0x182445086610c72 0x2c48f84af079e) (w 0x1462e681131eb6 0x220c6448557017d 0x2284043848905a2 0x48c10e8beb0d0a)) (q (w 0x87c02e81ad06f6 0x2124320802080e3 0x5dc2d88071022a 0x6b40bd81230736) (w 0xf541f7821f00ba 0x5ec102842100a2 0x1e413a837b0736 0x3c13c803f0466))) (q (q (w 0xf0c2e681130202 0x8609185b11eb6 0x1fb4028c6411195 0x142c424817b002a) (w 0x18dc07481dd0cde 0x38a200ac05d0c4e 0x1b040868cd3184e 0x19044b382a1147e)) (q (w 0x1c64248d67035a 0x189c00a8177046d 0x17410980711982 0x2741e9803502f6) (w 0x44c2e683c30042 0x4042d88f211eb6 0x3c13c821f0246 0x126448f8446802b)))) (q (q (q (w 0x604312866f1556 0x17dc7908f5b0b9a 0x1a4072812d056a 0x1e404f848500be) (w 0x1a32010c16901de 0x34428183c10c4e 0x19441e040738932 0x111c03985b9079e)) (q (w 0xba417f4073923e 0x5145b18d950596 0x196c2f28669052a 0x2fc1ea8b270096) (w 0x29bc2448551076e 0xaf468c815f0a9a 0x196c05f404b80ba 0x359c524802d805a))) (q (q (w 0x1cc02e81250096 0x72413780f903ae 0x840d5839b1892 0x1a402f817b090a) (w 0x55413c8079013e 0x21c072837b01de 0x86007801502d2 0x3e47ad82671a55)) (q (w 0x84076803518da 0x5600a80e502d2 0xf5403881151519 0x2284330850500ba) (w 0x35c06f81650152 0x4c410f8279007e 0x5ec0898f5b017a 0x196c0284021801e)))))) (q (q (q (q (q (w 0x1c405c82970097 0x4f4424805d0532 0x8401a809d07a6 0x2f47ad81dd02f6) (w 0x9e410f81230b62 0x8600a8149001e 0x3fa009c2350025 0x1e428d80650226)) (q (w 0x942028c39b01b6 0x3e40be884b0b72 0x14e41c78a0680bf 0x23c0598c71049a) (w 0x348c4248183027e 0x52414c811f04ce 0xdec016805c80d3 0x58c02f8d671492))) (q (q (w 0x1440e480690312 0x5413c80130032 0x4e007817b0042 0x359c63886410079) (w 0x1d1c09d402d9092 0xf637b895d1486 0x17401680b90416 0x21242e286670f02)) (q (w 0xd436d802901ea 0x3b40be80ff0532 0x840bd80130012 0x3c13c80150292) (w 0x4e01d805c8013 0x5ec151816d0539 0x12c402e8a490026 0x9e413581bd015e)))) (q (q (q (w 0x6413b81010336 0x240b081cb0422 0x37044204015801e 0x29246018b311226) (w 0x25ac2e28a49017e 0x9e400581d10232 0x8600c81b306f6 0x289c541817311f9)) (q (w 0x17a442940298d52 0x27c446988cb182a 0x174014865b1876 0x6cc1bd82790042) (w 0x12c153402182f6 0x3d4333878100ba 0x7044248087006a 0x5ec0108299027a))) (q (q (w 0x87c080837b002a 0x72c13b81b30422 0x5842ca827904d6 0x3c004819b0912) (w 0x2bac1d188f4802b 0x26cc28587490a62 0xa641bd85b50cde 0x504059816f01fe)) (q (w 0xfc01380650d8e 0xbc0b08249046a 0x524244826b0b32 0x12ea010c19b01be) (w 0x20422380f708ce 0x172c33383c117da 0x744250802b0b8a 0xa6400384210016))))) (q (q (q (q (w 0xcec03340278382 0x1344083875b0542 0x1742598013035a 0x6c0e6402984d6) (w 0xa40e880270cce 0x10405c80db043e 0x5240e785f7005e 0x54010817b01be)) (q (w 0x3c004819b04f2 0x305404688528037 0x196c1c788d31196 0x9e02e829713e2) (w 0xf446528cff07f9 0x20c22383c10b96 0x9c14c81c1090a 0x12ac25285450a82))) (q (q (w 0x5ec00d801902e2 0x37c010800701da 0x9ac0cd80150292 0x9e400481cf0bee) (w 0x5e46244007801e 0x26c2004c24303ca 0x3dc19c80e70f2e 0x166c78185c50b7e)) (q (w 0x264019823d0012 0x3e414c80870676 0x97c1a58213020a 0x2600380c7178a) (w 0xa6419d83a70065 0x240a4810501f2 0x2f1412f834b0426 0x318c0ca4007800e)))) (q (q (q (w 0x8341408da904a6 0x1ad443e4009854a 0xcf4172400f8362 0x26446fa820d062a) (w 0x245c477891d191e 0x26c04b899b0206 0x27cc00787d30e8e 0xc5414240158eb6)) (q (w 0x25b450c80428037 0x264478787470b8a 0x178a010c2a50bfe 0x374a013c41900d6) (w 0x1534014cc5d00d6 0x12420981f910fe 0x5242908d8f00ea 0x3dc07e82f7107a))) (q (q (w 0x1964338858d11de 0x1632016c0071bde 0x174017c10d0ce2 0x1c6f78659005a) (w 0x52a016c659020e 0x1ec420981f90052 0x21342908d8f00ea 0x3f400d82a5001a)) (q (w 0x1d6c2c689f301ee 0x3632c80070ce2 0xa66f78659005d 0x1ed45d585970581) (w 0xa944a48937055a 0x42402d801b0342 0x16344f989850fc6 0x19c4006875b101e))))))) (q (q (q (q (q (q (w 0x1964016802900ba 0x360038def0b9e 0xbf418780cb0c65 0xcf434781c30012) (w 0x1d444f985f1067e 0x5405280ab1bea 0x19646f78e3d0eb6 0x23bc3388885122e)) (q (w 0x3400385cf0136 0xf2423888f48013 0x20f429085070786 0x2b32006c00711fa) (w 0x76c1008b91067a 0xf0c2b68409080a 0x254442685210a0e 0x175400d82a51292))) (q (q (w 0x42407e810301ee 0x6843a88779001a 0x259c360883700ba 0x27cc2c680f701fa) (w 0x244758a910eb6 0x23ba006c0070cb2 0x3448b891d06b6 0x2a443ad89f30baa)) (q (w 0x244758659000e 0x39740528c92801b 0x3404d8e3d110a 0x23ac32c80071522) (w 0x29c14340098012 0x154411c8856801b 0x15dc224856507fe 0x232c00ac7af0ef6)))) (q (q (q (w 0x230446682a50dea 0x3c9c465401b8c0a 0x1bd43d7801b1192 0x181446688c1054a) (w 0x33ec00388c511a6 0x4da004c009000e 0x3dc04a401b8462 0x11c45838b9b0792)) (q (w 0x3941378c5c8053 0x52c047806b004e 0x7cc1398186804f 0x3afc05483aa805b) (w 0x26c022402f805a 0x97c0f982268067 0x217c19d837b0172 0x23bc6e480ab1bea))) (q (q (w 0x19c43ad87510066 0xd6a019c657000e 0x36e449d88f50ce2 0x2400380331122) (w 0x1d4c04540338cae 0x195c01986710b56 0x37bc013802f00ba 0x3772013c009000e)) (q (w 0xa46fa837b0036 0x6e0038def04fe 0x3dc11288bd098d 0x155c0ac85790cd6) (w 0x11c404d88f31e4e 0x1c8c5248742805f 0x7a4141828504aa 0x89412f8ebf03ae))))) (q (q (q (q (w 0xbc15280210676 0x1c6f7809b08e2 0x37c0ae402f805a 0x141c28280550b72) (w 0x11c4be866b0022 0x9f408e8129044a 0x3772008c02d1d7e 0x14da019c37b029e)) (q (w 0x187c4e589fb089e 0x36a449087470e92 0x323c4898cd30066 0x1c00d802f11de) (w 0x44035802d11aa 0xd3c0f4825e8037 0x23d42ae8dc8805b 0x1c00d8db9125e))) (q (q (w 0xb412a8019004e 0x6e004801100d6 0x38f447e8e3102fd 0x1ac12a8a490036) (w 0x23542e780070022 0x46004802d004e 0x244c04b80a100ad 0x11cc00b835b0322)) (q (w 0x235432b87d3054a 0x5d408584f6802f 0x163424b81a5006e 0x38f448e8941126e) (w 0x1f8c007862f002e 0x1e343cd89b913e6 0x259c3ad880f0d82 0x4402e8657020e)))) (q (q (q (w 0x1c6f7802711aa 0xd9458340118b9e 0x23c200bc09b0eb6 0x23bc64988f5008a) (w 0x18f400dcdef11fa 0x91c037887e804f 0x3b4c479825b0472 0x5642248f270aa2)) (q (w 0x17a4044850b0eee 0x21f447d88f51a62 0xbe26e809b1bde 0x17144dc8a570605) (w 0x163c392872301ee 0xcec12f81d7050a 0xa9404d84710042 0x285c04289de8043))) (q (q (w 0x2c4c1f84033854a 0x97c32487bf0676 0x75c0018db503fe 0x3b94237846b0066) (w 0x24fc37a87dd171e 0x84448893b0ffe 0x37bc186802f054a 0x8604d802d11d6)) (q (w 0xa9400b865700b9 0x23ac6f78021004e 0x19242b08694802f 0x37f401984770006) (w 0x1f744038cdd171e 0x37bc17386f50f5e 0x1f44042400391d6 0x863e980ab1bea)))))) (q (q (q (q (q (w 0x3a2c2a6806f04a9 0x49c30e86950aa2 0x23ac0f88887040e 0x55c27840279236) (w 0x1f45da80e30c3e 0x9c489803719a6 0x11dc1908841030e 0x201c66e8b8f0b8a)) (q (w 0x1e743d787c90fba 0xc04b8093005a 0xc3448b89151cba 0x23bc647891b0042) (w 0xe6f788eb110a 0x87c0f98255110d 0xcec38e825f044a 0x26441c58ddd071a))) (q (q (w 0xc3a889f3063e 0x245c0168def061a 0x1c64788ef110a 0xc32b89108007) (w 0x23bc647891b0042 0x37bc0048017110a 0xe00888eb000e 0xd4419085b704bd)) (q (w 0x1f4285884d0a0e 0x5e4a08949029a 0x16ac0cc875301e5 0xf34157807f093e) (w 0x1a642a88e8d02d6 0x1aec176864b1cca 0x3dc0a48c2d002e 0x1d1c4ae81a30342)))) (q (q (q (w 0xb444e89490742 0x23f414f829b12ae 0x1ebc2348807000e 0x46c42640279282) (w 0x25240a6807d002e 0x24da00bc94108d2 0x1aec013864b0d46 0x1ebc40380171626)) (q (w 0xa6c4a0889d1292 0x9e00388fd053e 0x87c00081df050d 0xc34294824701e2) (w 0x13cc01282ac8003 0x1e8c50c8001126e 0x2e4400b86e50e12 0xe2c58980c31756))) (q (q (w 0xe8471781a30342 0x1d444f98985159a 0x25244758def004e 0xb44a0891d113a) (w 0x600388fd053e 0xc8408d85b70a0d 0x12fc0d140258a42 0x1a845d587af130a)) (q (w 0x13c012884d0686 0x97c11281f30f62 0xa6c14f80010676 0x247444e8949000e) (w 0x2132000c94111fa 0xcec1a2825f004a 0x1d1c1d183a51626 0x1bd43d780170046))))) (q (q (q (q (w 0x25240038def0002 0x647e891d113a 0x5242bf804f0c45 0xbdc3d181f10d82) (w 0x121c2548967092e 0x23ac6f7892b0cae 0x247471e889d1292 0x38f44a0800112a2)) (q (w 0x4400380090006 0xdec10f80da8003 0x3dc030853d16de 0xa7c35087268007) (w 0x1d1c3d1801d0536 0x77c11582868013 0x4607d870f03d6 0x2e4438481df0019))) (q (q (w 0xe2c1d0400d853e 0x1ebc3a8800d0686 0x3ec14f8011003a 0x25740d08dbf0186) (w 0x244b6809b0012 0x169c7728948801b 0xd4412f40118b4a 0x15941c785d2802f)) (q (w 0x18c1368120803b 0x992011c4d70b3a 0x36fc0d080f70292 0x26c000825d000e) (w 0x96000825d000e 0x23bc41e8d310159 0xbd4100402791ea 0xb2c29582710182)))) (q (q (q (w 0x1b7c32d88851082 0x25c04d8db912ba 0x1d1c3a58cfb0126 0x17415289910b7e) (w 0x2574004402d9b2a 0x227446988370b7e 0x250448e884d1292 0x365402e802d1c7a)) (q (w 0x1342b4402d9bde 0x87c12982f31486 0x2dbc29e86f7035e 0x404d8dbf1b76) (w 0x2312017c007054a 0x2792019c8410682 0x9c0168033005e 0x365402e80071bde))) (q (q (w 0x1ea011c0010046 0x2cdc0c6824b0506 0x43c2ce894f034e 0x23ca011c0230002) (w 0xc41e1850b0a3e 0x34c4016c42912de 0x324c01188fb0002 0x25743d186f7137e)) (q (w 0x20f447788c117be 0x9c02e402f800e 0x1c47a802f004f 0x40168006805f) (w 0xb24002402d9a62 0x7746b381bb057a 0x2dc54e840f0682 0xc600080070136))))))))) (q (q (q (q (q (q (w 0x2104462841b0731 0xc60038a910062 0x401882a50015 0x3544644031800e) (w 0x23444658005182a 0x400582a50e36 0x16fa01ac0070136 0x1a7c3538a29062a)) (q (w 0xd4018403b8136 0x25ac1228406806b 0x7ec01b403f8b5a 0x52423b803f19a6) (w 0x26e40cf8a971bfa 0x1d3c4ae89fb1486 0x2d543a387490e9a 0x1c0058c8f1cba))) (q (q (w 0x245c34f802f0002 0x3f4011891b122a 0xc401a88c51082 0x2c6a018c02f0046) (w 0x2a740ee840f057a 0x7a01ac09b160e 0xd446280330836 0xce0038a910002)) (q (w 0x1e8c1a282230d41 0x344ae85bf16de 0x231441c88cb0346 0x196c43a88cd19f6) (w 0x1746ca80331876 0x1c0118a910062 0x26c016400d805e 0x26fc000825d000e)))) (q (q (q (w 0x944ae87a30dee 0x1c47a88fb004e 0x632013c00d0046 0x2644142833b03ae) (w 0xbe0008007054a 0x8c47a802d11f5 0x412e80070136 0x25743d186f7137e)) (q (w 0x2a016c00d004a 0x8c548802d005e 0x412e80070136 0x25743a386f70e42) (w 0x992016c00d004a 0x2474680030172 0x25044a480eb006e 0x17543d1884d1246))) (q (q (w 0x1d1c013802f005a 0x9437b872112ba 0x34000825d0136 0xe00380231522) (w 0x6e41e08e150b61 0x7d4321841300aa 0x1b409c815d02c2 0x1ba2004c0010b3a)) (q (w 0x2c742d883b70b9a 0xa3c2ce816100aa 0x82006c59d00da 0x232c49f8dff0cb6) (w 0x25ba011c2a51122 0x10aa013cf6f0ae2 0x62c03c402d8136 0x1674255828909ae))))) (q (q (q (q (w 0x3b4c2bc402f8002 0x10bc42f403191de 0xce0188da1054a 0x2d7a01ac03111f9) (w 0x2c847468e2d04b2 0xd471780111b92 0x250201ac0071bde 0x3c01a88f51b92)) (q (w 0x290c39087470f46 0x1bcc37b895d0dd6 0x64003810d0b3e 0xa9437a80148033) (w 0x232c46988c519f6 0x2e400c88cd1182 0x1c6f780090292 0x1c42004c02f00ba))) (q (q (w 0xe4004401584a6 0x9b475f40098002 0x66000859d09ae 0x11dc1fc815b0265) (w 0x2c244cd852f0b1a 0x4342ff8675167e 0x230447a88fd11e6 0x32017c87d11ee)) (q (w 0x24000806d0032 0xc25780e08013 0x1234171400d8002 0x34c464988ef021a) (w 0x23ec30180010062 0x6647e80070012 0x2e400082630571 0x23ec339801a8063)))) (q (q (q (w 0x27c401880070012 0x6647a80190062 0x3dc08685ad00b9 0xb601680068037) (w 0x246c6ee8e8b0ba5 0x12ac005802d006b 0xb60038a910002 0x2dbc01e833d0029)) (q (w 0x36fc25c8ba90a7a 0x106c287809b08e2 0x43432d8a910066 0x395c15281dd057a) (w 0x37745134015800e 0x163404b828b04f6 0x43400a8b070eb6 0x4016805d0cb6))) (q (q (w 0x245200ac0071522 0x250405282a50076 0x22446ff802d8ffe 0x560038a91002a) (w 0x26c2bc81970609 0x1c72b841b0067 0x1d945898a26806f 0x3c14583cb04f6)) (q (w 0x1c8404b81850022 0xcfc02982090fa2 0x1d6c2c6850f0a1a 0x7c4cd87d30d52) (w 0x401b8b071eda 0x196c05c81770a52 0x250201bc0071522 0x1c54880370046)))))) (q (q (q (q (q (w 0x17400080b90036 0x2400c80150062 0x215c01988c4802b 0x9a00cc007003a) (w 0x8400c84e9182a 0x21d446982a5153a 0x17400388d10c06 0x232c4608001000a)) (q (w 0x14e2002c009002a 0x34c464988ef02b2 0x1c54880030a42 0x4c01740158012) (w 0x23cc2ab801500ba 0x56002800711ea 0x666fa80291bb9 0xa9400c803b0069))) (q (q (w 0x1c54880010016 0xa9402c40199ace 0x1434718801113ba 0xcfc19e87d107c2) (w 0x1f4c51f81fd053a 0x6402e8013003e 0x359c0038a910002 0x18ec49f40198012)) (q (w 0x1c52480190ade 0x660048005002a 0x1f4448d88850109 0x1f4c05580291bea) (w 0xdec671401b854a 0x221c03b85d3104a 0x334c11889131236 0xac152801b0076)))) (q (q (q (w 0x1484006800b1b1e 0x1c54880010006 0x1034567400b9ace 0x75451f8935126e) (w 0x1edc3b78377041e 0x289c1c68b130386 0x44007828b04f6 0x1c8436080970126)) (q (w 0x2a243d187d10f12 0x2c1c2c6833f067a 0x203c35489670eb6 0x43400f88b30fa6) (w 0x4005805d0026 0x246b380071522 0x2c448802c8017 0x2a446b380150032))) (q (q (w 0x2e0028009000e 0x155c2f48aa31189 0x234446488c111a6 0x2c46580070012) (w 0x23c11e4005800a 0x75c3718e1f043e 0xd4400b80f7022e 0x1814087800306ae)) (q (w 0x412e80070136 0x172005c00703e2 0xadc5248ead02a6 0xe1c12581e906f6) (w 0x43c0018351002e 0x1b044b386f313f6 0x1c12e8605004a 0x14000800b0526))))) (w 0x12 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h15 h16 h31 h62 h79 h97 h103 h112 h115 h120 h124 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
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
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2559923 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3875,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z981 18),Z1854,(R u63 Z2820 63)⟩,⟨⟨Z288,Z3989,Z288,Z288⟩,(R Z1151 u31 31),Z2034,(R u63 Z3139 63)⟩,⟨⟨Z522,(R Z4079 u103 103),Z522,Z522⟩,(R u82 Z1322 82),Z2211,Z3491⟩,⟨Z698,Z1503,(R u63 (R u15 Z2398 15) 63),Z3703⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3902,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1025,(R (R Z1904 u97 97) u103 103),Z2916⟩,⟨⟨Z332,Z4011,Z332,Z332⟩,Z1189,Z2093,(R u63 Z3238 63)⟩,⟨⟨(R Z559 u79 79),Z4114,(R Z559 u79 79),(R Z559 u79 79)⟩,(R Z1363 u31 31),(R u124 Z2259 124),Z3540⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2541,Z3756⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z3928 u103 103),(R Z165 u2 2),(R Z165 u2 2)⟩,Z1063,(R u98 Z1948 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z411 1),(R Z4035 u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1239,(R u34 Z2125 34),Z3337⟩,⟨⟨Z614,(R (R Z4137 u112 112) u120 120),Z614,Z614⟩,Z1400,Z2309,Z3595⟩,⟨(R u18 Z894 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R (R u115 Z2645 115) u119 119) u123 123),Z3801⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3950,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1103 82),Z1982,(R u128 (R u124 Z3109 124) 128)⟩,⟨⟨(R u65 Z452 65),(R Z4056 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1280,Z2173,Z3439⟩,⟨Z650,(R Z1470 u31 31),(R u62 Z2341 62),Z3642⟩,⟨Z948,(R u34 Z1810 34),(R (R Z2748 u119 119) u125 125),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z986 18),Z1868,Z2863⟩,⟨⟨(R u15 Z302 15),Z3995,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1158,Z2064,(R u62 Z3186 62)⟩,⟨⟨(R u15 Z529 15),Z4088,(R u15 Z529 15),(R u15 Z529 15)⟩,(R u82 Z1332 82),(R (R Z2222 u111 111) u123 123),Z3498⟩,⟨Z707,(R u62 Z1510 62),Z2446,Z3719⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3908,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1038,(R u34 Z1911 34),Z2927⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4019 u96 96),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1196,Z2100,(R (R u63 (R Z3247 u31 31) 63) u64 64)⟩,⟨⟨Z573,Z4119,Z573,Z573⟩,Z1369,Z2276,Z3553⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2561 18) 34),Z3761⟩⟩,⟨⟨⟨Z185,Z3932,Z185,Z185⟩,Z1070,Z1959,(R u62 Z2971 62)⟩,⟨⟨(R u1 Z423 1),Z4040,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1254,(R u34 Z2134 34),Z3352⟩,⟨⟨Z618,(R Z4145 u120 120),Z618,Z618⟩,Z1423,(R Z2324 u111 111),Z3615⟩,⟨(R u82 Z906 82),Z1764,(R (R Z2671 u51 51) u60 60),Z3809⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3954,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1114 82),Z2013,(R u128 (R u124 Z3115 124) 128)⟩,⟨⟨Z488,(R Z4061 u120 120),Z488,Z488⟩,Z1286,Z2180,Z3451⟩,⟨Z654,Z1479,Z2362,Z3661⟩,⟨(R u115 Z952 115),Z1824,(R u62 Z2755 62),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1000 82),Z1877,Z2878⟩,⟨⟨Z310,(R Z3999 u112 112),Z310,Z310⟩,(R (R Z1177 u95 95) u119 119),Z2076,(R u62 Z3196 62)⟩,⟨⟨Z536,(R Z4103 u103 103),Z536,Z536⟩,Z1344,Z2230,Z3517⟩,⟨Z718,Z1532,(R (R Z2460 u16 16) u64 64),Z3726⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3915,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1046,(R u34 Z1922 34),Z2934⟩,⟨⟨Z384,Z4024,Z384,Z384⟩,Z1202,Z2109,Z3321⟩,⟨⟨(R Z587 u16 16),Z4125,(R Z587 u16 16),(R Z587 u16 16)⟩,(R (R Z1389 u95 95) u123 123),Z2286,Z3574⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1720 34),(R u98 (R u82 Z2587 82) 98),Z3765⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3941,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z1077 18),Z1965,(R u124 Z2995 124)⟩,⟨⟨(R u65 Z437 65),Z4045,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1264,(R u98 Z2151 98),Z3395⟩,⟨⟨(R u15 Z622 15),(R Z4158 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,(R u124 Z1430 124),Z2329,Z3619⟩,⟨(R u82 Z912 82),(R u115 Z1782 115),Z2703,Z3826⟩⟩,⟨⟨⟨Z244,Z3981,Z244,Z244⟩,(R u82 Z1121 82),Z2019,(R u63 (R u62 Z3125 62) 63)⟩,⟨⟨Z504,(R Z4068 u96 96),Z504,Z504⟩,(R u18 Z1297 18),Z2191,Z3460⟩,⟨(R Z666 u79 79),(R (R Z1495 u95 95) u125 125),(R (R Z2379 u112 112) u126 126),Z3680⟩,⟨(R u115 Z962 115),(R u98 Z1836 98),(R u62 Z2768 62),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3896,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1011 82),Z1898,(R Z2884 u64 64)⟩,⟨⟨(R u15 Z318 15),Z4007,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1182,Z2086,(R (R u62 Z3200 62) u64 64)⟩,⟨⟨Z547,(R Z4107 u103 103),Z547,Z547⟩,Z1351,(R u124 Z2252 124),Z3525⟩,⟨Z722,(R (R Z1550 u96 96) u126 126),(R Z2512 u51 51),Z3738⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3923,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1053,(R u98 Z1937 98),Z2947⟩,⟨⟨Z403,Z4029,Z403,Z403⟩,(R (R Z1230 u96 96) u120 120),(R Z2116 u97 97),Z3327⟩,⟨⟨Z594,Z4130,Z594,Z594⟩,(R (R Z1393 u95 95) u123 123),Z2299,Z3582⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1736 98),(R u115 Z2636 115),Z3793⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3945,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1088 18),Z1974,(R u63 Z3031 63)⟩,⟨⟨(R u65 Z446 65),Z4051,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1271,(R u98 Z2160 98),Z3420⟩,⟨(R u15 Z632 15),Z1447,Z2333,Z3635⟩,⟨Z922,(R u34 Z1800 34),Z2726,Z3830⟩⟩,⟨⟨⟨Z276,Z3985,Z276,Z276⟩,Z1133,Z2026,(R u63 Z3135 63)⟩,⟨⟨(R u15 Z513 15),(R Z4072 u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,(R u18 Z1305 18),Z2196,Z3465⟩,⟨Z679,(R (R Z1499 u95 95) u125 125),(R u63 Z2390 63),Z3686⟩,⟨(R u18 Z971 18),(R u98 Z1840 98),(R (R Z2805 u120 120) u126 126),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3877,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z982 18),Z1855,(R u63 Z2821 63)⟩,⟨⟨(R Z294 u66 66),Z3991,(R Z294 u66 66),(R Z294 u66 66)⟩,(R Z1153 u31 31),(R (R (R Z2058 u103 103) u112 112) u120 120),(R u63 Z3140 63)⟩,⟨⟨(R u15 Z524 15),Z4081,(R u15 Z524 15),(R u15 Z524 15)⟩,(R u82 Z1323 82),(R (R Z2217 u111 111) u123 123),Z3493⟩,⟨Z701,(R u62 Z1504 62),(R u63 Z2399 63),Z3706⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3903 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1027,Z1905,Z2920⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4012,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1190,Z2094,(R u63 Z3239 63)⟩,⟨⟨(R Z560 u79 79),(R Z4115 u112 112),(R Z560 u79 79),(R Z560 u79 79)⟩,(R Z1364 u31 31),(R u124 Z2265 124),Z3542⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),(R (R (R Z1630 u16 16) u31 31) u64 64),(R u34 (R u18 Z2551 18) 34),Z3758⟩⟩,⟨⟨⟨Z172,Z3929,Z172,Z172⟩,Z1064,(R u98 Z1949 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z417 1),Z4036,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1242,(R u34 Z2128 34),Z3339⟩,⟨⟨Z615,(R Z4138 u112 112),Z615,Z615⟩,Z1406,Z2311,Z3596⟩,⟨(R u18 (R Z900 u2 2) 18),Z1746,(R (R (R u115 Z2646 115) u119 119) u123 123),Z3803⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3951,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1107 82),Z1983,(R u128 (R u124 Z3110 124) 128)⟩,⟨⟨Z455,Z4057,Z455,Z455⟩,Z1282,Z2174,Z3445⟩,⟨Z651,(R Z1471 u31 31),(R u62 Z2343 62),Z3644⟩,⟨Z949,(R u34 Z1811 34),(R (R Z2750 u119 119) u125 125),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z997 82),Z1872,Z2869⟩,⟨⟨(R u15 Z305 15),Z3996,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1161,Z2065,(R u62 Z3187 62)⟩,⟨⟨(R u15 Z530 15),Z4093,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1337,Z2223,Z3500⟩,⟨Z713,(R u62 Z1513 62),(R Z2456 u64 64),Z3721⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3909 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1039,(R u34 Z1916 34),Z2928⟩,⟨⟨Z353,Z4020,Z353,Z353⟩,Z1197,Z2102,Z3317⟩,⟨⟨Z574,(R Z4120 u120 120),Z574,Z574⟩,Z1370,Z2282,Z3559⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2577 82) 98),Z3762⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3935,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1072,Z1961,(R u62 Z2972 62)⟩,⟨⟨(R u1 Z424 1),(R Z4041 u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1259,(R u34 Z2137 34),Z3359⟩,⟨⟨(R u15 Z619 15),(R Z4146 u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,(R u124 Z1424 124),(R (R Z2325 u111 111) u125 125),Z3616⟩,⟨(R u82 Z907 82),(R Z1769 u51 51),(R u124 (R u115 Z2681 115) 124),Z3813⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3956,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1115 82),Z2014,(R u128 (R u124 Z3116 124) 128)⟩,⟨⟨Z491,Z4062,Z491,Z491⟩,Z1287,Z2184,Z3452⟩,⟨Z663,Z1481,Z2364,Z3663⟩,⟨(R u115 Z953 115),(R u98 Z1827 98),(R u62 Z2761 62),Z3849⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3885,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1007 82),Z1886,(R Z2880 u64 64)⟩,⟨⟨(R u15 Z314 15),(R Z4000 u112 112),(R u15 Z314 15),(R u15 Z314 15)⟩,(R (R Z1179 u95 95) u119 119),Z2077,(R u62 Z3197 62)⟩,⟨⟨Z541,(R Z4104 u103 103),Z541,Z541⟩,Z1345,Z2236,Z3519⟩,⟨Z719,Z1534,(R (R Z2461 u16 16) u64 64),Z3733⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3918,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1048,(R u34 Z1924 34),Z2935⟩,⟨⟨Z400,(R Z4025 u112 112),Z400,Z400⟩,Z1205,(R Z2112 u97 97),Z3323⟩,⟨⟨(R Z588 u16 16),Z4126,(R Z588 u16 16),(R Z588 u16 16)⟩,(R (R Z1390 u95 95) u123 123),Z2294,Z3575⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1723 34),(R u115 Z2623 115),Z3767⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3942,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1081 18),Z1968,(R u124 Z3007 124)⟩,⟨⟨(R u65 Z440 65),(R Z4046 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1265,(R u98 Z2152 98),Z3397⟩,⟨⟨Z628,Z4159,Z628,Z628⟩,(R u124 Z1436 124),Z2330,Z3620⟩,⟨(R u82 Z914 82),(R u115 Z1792 115),Z2721,Z3827⟩⟩,⟨⟨⟨Z247,Z3982,Z247,Z247⟩,Z1129,Z2020,(R u63 (R u62 Z3126 62) 63)⟩,⟨⟨(R Z509 u66 66),(R Z4069 u96 96),(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1299 18),Z2192,Z3462⟩,⟨Z669,(R (R Z1496 u95 95) u125 125),(R (R Z2381 u112 112) u126 126),Z3682⟩,⟨(R u115 Z963 115),(R u98 Z1837 98),Z2776,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3898,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1012 82),(R (R Z1899 u97 97) u103 103),Z2912⟩,⟨⟨(R u15 Z320 15),Z4008,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1184,Z2088,(R (R u62 Z3201 62) u64 64)⟩,⟨⟨Z548,(R Z4109 u103 103),Z548,Z548⟩,Z1357,Z2253,Z3536⟩,⟨Z723,(R (R Z1552 u96 96) u126 126),Z2513,Z3739⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3924,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1057,(R u98 Z1938 98),Z2948⟩,⟨⟨Z404,(R Z4030 u120 120),Z404,Z404⟩,(R (R Z1234 u96 96) u120 120),Z2117,Z3328⟩,⟨⟨Z596,(R Z4133 u112 112),Z596,Z596⟩,Z1394,Z2300,Z3589⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1737 98),(R (R (R u115 Z2641 115) u119 119) u123 123),Z3794⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3946 u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1089 18),Z1977,(R u63 Z3037 63)⟩,⟨⟨(R u65 Z447 65),(R Z4053 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1273,Z2166,Z3424⟩,⟨(R u15 Z633 15),Z1453,(R u62 Z2335 62),Z3637⟩,⟨Z934,(R u34 Z1801 34),Z2733,Z3831⟩⟩,⟨⟨⟨Z277,Z3986,Z277,Z277⟩,Z1135,Z2028,(R u63 Z3136 63)⟩,⟨⟨(R u15 Z517 15),(R Z4074 u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,(R u18 Z1306 18),Z2198,Z3467⟩,⟨Z690,Z1500,(R u63 (R u15 Z2392 15) 63),Z3688⟩,⟨(R u18 Z972 18),(R u98 Z1841 98),(R u63 Z2808 63),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3878,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z983 18),Z1866,(R u63 Z2826 63)⟩,⟨⟨(R Z298 u66 66),(R Z3993 u103 103),(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1154 u31 31),(R (R (R Z2061 u103 103) u112 112) u120 120),(R u62 Z3182 62)⟩,⟨⟨(R u15 Z525 15),Z4083,(R u15 Z525 15),(R u15 Z525 15)⟩,(R u82 Z1325 82),(R (R Z2219 u111 111) u123 123),Z3495⟩,⟨Z702,(R u62 Z1507 62),(R u63 (R u15 Z2401 15) 63),Z3716⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3906 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1032,(R u34 Z1906 34),Z2921⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4017,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1191,Z2096,(R u63 Z3241 63)⟩,⟨⟨(R Z564 u79 79),Z4116,(R Z564 u79 79),(R Z564 u79 79)⟩,(R Z1366 u31 31),(R u124 Z2269 124),Z3543⟩,⟨(R (R u15 Z750 15) u31 31),(R (R (R Z1631 u16 16) u31 31) u64 64),(R u34 (R u18 Z2557 18) 34),Z3759⟩⟩,⟨⟨⟨Z176,Z3930,Z176,Z176⟩,Z1065,(R u98 Z1950 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u1 Z420 1),(R Z4038 u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1247,(R u34 Z2131 34),Z3341⟩,⟨⟨Z616,Z4143,Z616,Z616⟩,Z1411,Z2320,Z3613⟩,⟨(R u82 Z902 82),Z1751,Z2647,Z3806⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3952 u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1109 82),Z1984,(R u124 Z3113 124)⟩,⟨⟨(R Z484 u2 2),Z4058,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1283,Z2178,Z3447⟩,⟨Z652,(R Z1473 u31 31),(R u62 Z2345 62),Z3651⟩,⟨(R u115 Z950 115),(R u34 Z1813 34),(R (R Z2752 u119 119) u125 125),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3882,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z998 82),Z1874,Z2872⟩,⟨⟨(R u15 Z308 15),Z3997,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1167,Z2068,(R u62 Z3194 62)⟩,⟨⟨(R u15 Z531 15),(R Z4095 u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,Z1341,Z2224,Z3505⟩,⟨Z716,(R u62 Z1515 62),(R (R Z2458 u16 16) u64 64),Z3722⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3913,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1043,(R u34 Z1917 34),Z2932⟩,⟨⟨(R Z377 u16 16),(R Z4022 u103 103),(R Z377 u16 16),(R Z377 u16 16)⟩,Z1199,Z2103,Z3318⟩,⟨⟨Z585,Z4121,Z585,Z585⟩,Z1375,Z2283,Z3560⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2583 82) 98),Z3763⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z3936 u120 120),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1074,Z1962,(R Z2989 u60 60)⟩,⟨⟨(R u1 Z426 1),Z4042,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1260,(R u98 Z2145 98),Z3372⟩,⟨⟨(R u15 Z620 15),Z4147,(R u15 Z620 15),(R u15 Z620 15)⟩,Z1428,(R (R Z2326 u111 111) u125 125),Z3617⟩,⟨(R u82 Z909 82),(R Z1770 u51 51),(R u124 (R u115 Z2682 115) 124),Z3816⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3957 u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1119 82),Z2016,(R u124 Z3117 124)⟩,⟨⟨Z492,(R Z4065 u96 96),Z492,Z492⟩,Z1288,Z2186,Z3456⟩,⟨Z664,Z1490,(R (R Z2376 u112 112) u126 126),Z3665⟩,⟨Z960,(R u98 Z1828 98),(R u62 Z2762 62),Z3850⟩⟩⟩,⟨⟨⟨⟨Z88,Z3886,Z88,Z88⟩,(R u82 Z1008 82),Z1887,(R Z2881 u64 64)⟩,⟨⟨(R u15 Z315 15),Z4002,(R u15 Z315 15),(R u15 Z315 15)⟩,(R (R Z1180 u95 95) u119 119),Z2080,(R (R u62 Z3198 62) u64 64)⟩,⟨⟨Z542,(R (R Z4105 u103 103) u112 112),Z542,Z542⟩,Z1349,Z2241,Z3521⟩,⟨Z720,(R (R Z1548 u96 96) u126 126),Z2488,Z3735⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3920,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1051,(R u98 Z1932 98),Z2938⟩,⟨⟨Z401,Z4026,Z401,Z401⟩,Z1211,(R Z2114 u97 97),Z3324⟩,⟨⟨(R Z590 u16 16),Z4128,(R Z590 u16 16),(R Z590 u16 16)⟩,(R Z1391 u123 123),Z2295,Z3578⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R Z1729 u2 2) 34),(R u115 Z2624 115),Z3773⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3943,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1083 18),Z1970,(R Z3016 u126 126)⟩,⟨⟨(R u65 Z441 65),Z4047,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1267,(R u98 Z2154 98),Z3399⟩,⟨⟨(R u15 Z630 15),(R Z4162 u120 120),(R u15 Z630 15),(R u15 Z630 15)⟩,(R u124 Z1440 124),Z2331,Z3632⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1794 u97 97) u103 103),Z2722,Z3828⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3983,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1130,Z2021,(R u63 (R u62 Z3127 62) 63)⟩,⟨⟨(R Z510 u66 66),(R (R Z4070 u96 96) u112 112),(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1302 18),Z2193,Z3463⟩,⟨(R Z670 u79 79),(R (R Z1497 u95 95) u125 125),(R u63 Z2385 63),Z3683⟩,⟨Z964,(R u98 Z1838 98),Z2789,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3900,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1021,(R (R Z1900 u97 97) u103 103),Z2914⟩,⟨⟨Z323,(R Z4009 u120 120),Z323,Z323⟩,Z1186,Z2089,(R (R u62 Z3203 62) u64 64)⟩,⟨⟨Z554,(R (R Z4110 u103 103) u120 120),Z554,Z554⟩,Z1361,(R u124 Z2257 124),Z3538⟩,⟨(R u15 Z735 15),Z1617,(R u115 Z2525 115),Z3741⟩⟩,⟨⟨⟨Z139,(R Z3925 u96 96),Z139,Z139⟩,Z1058,(R u98 Z1942 98),Z2958⟩,⟨⟨Z405,Z4031,Z405,Z405⟩,Z1235,(R u34 Z2119 34),Z3333⟩,⟨⟨Z612,(R Z4134 u112 112),Z612,Z612⟩,Z1395,Z2302,Z3591⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1739 98),(R (R (R u115 Z2642 115) u119 119) u123 123),Z3799⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3947,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1094 18),Z1979,(R (R Z3042 u51 51) u60 60)⟩,⟨⟨(R u65 Z449 65),Z4054,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1274,Z2170,Z3427⟩,⟨(R u15 Z634 15),Z1455,(R u62 Z2337 62),Z3639⟩,⟨(R Z940 u51 51),(R u34 Z1802 34),Z2745,Z3832⟩⟩,⟨⟨⟨Z281,(R Z3987 u96 96),Z281,Z281⟩,Z1139,Z2029,(R u63 Z3137 63)⟩,⟨⟨(R u15 Z518 15),(R (R Z4075 u96 96) u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,(R u82 Z1316 82),Z2200,Z3488⟩,⟨(R Z694 u16 16),Z1501,(R u63 Z2394 63),Z3691⟩,⟨(R u18 Z973 18),Z1850,(R u63 Z2814 63),Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z985 18),Z1867,Z2862⟩,⟨⟨Z300,(R Z3994 u103 103),Z300,Z300⟩,(R Z1155 u31 31),(R (R (R Z2062 u103 103) u112 112) u120 120),(R u62 Z3185 62)⟩,⟨⟨Z528,(R Z4085 u112 112),Z528,Z528⟩,(R u82 Z1331 82),(R (R Z2221 u111 111) u123 123),Z3496⟩,⟨Z704,(R u62 Z1509 62),(R u63 (R u15 Z2402 15) 63),Z3718⟩⟩,⟨⟨⟨Z113,Z3907,Z113,Z113⟩,Z1037,(R u34 Z1910 34),Z2922⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4018,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1192,Z2097,(R u63 Z3242 63)⟩,⟨⟨Z565,Z4117,Z565,Z565⟩,(R Z1367 u31 31),(R Z2271 u112 112),Z3546⟩,⟨Z814,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2560 18) 34),Z3760⟩⟩,⟨⟨⟨Z184,(R Z3931 u112 112),Z184,Z184⟩,Z1069,Z1955,Z2965⟩,⟨⟨(R u1 Z421 1),Z4039,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1248,(R u34 Z2132 34),Z3343⟩,⟨⟨Z617,Z4144,Z617,Z617⟩,(R Z1418 u60 60),(R (R Z2323 u111 111) u125 125),Z3614⟩,⟨(R u82 Z903 82),Z1753,Z2666,Z3808⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3953,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1113 82),Z2011,(R u128 (R u124 Z3114 124) 128)⟩,⟨⟨Z486,Z4060,Z486,Z486⟩,Z1285,Z2179,Z3449⟩,⟨Z653,Z1478,Z2351,Z3654⟩,⟨Z951,(R u34 Z1814 34),Z2753,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3883,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z999 82),Z1875,Z2875⟩,⟨⟨(R u15 Z309 15),Z3998,(R u15 Z309 15),(R u15 Z309 15)⟩,(R Z1176 u95 95),Z2070,(R u62 Z3195 62)⟩,⟨⟨Z532,Z4097,Z532,Z532⟩,Z1343,Z2228,Z3506⟩,⟨Z717,(R u62 Z1516 62),(R (R Z2459 u16 16) u64 64),Z3724⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3914 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1044,(R u34 Z1918 34),Z2933⟩,⟨⟨(R Z378 u16 16),Z4023,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1200,Z2106,Z3319⟩,⟨⟨(R Z586 u16 16),(R Z4124 u112 112),(R Z586 u16 16),(R Z586 u16 16)⟩,Z1381,Z2285,Z3572⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1714 34),(R u98 (R u82 Z2586 82) 98),Z3764⟩⟩,⟨⟨⟨Z194,Z3937,Z194,Z194⟩,Z1076,Z1964,(R u124 Z2994 124)⟩,⟨⟨(R u65 Z434 65),Z4043,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1262,(R u98 Z2148 98),Z3385⟩,⟨⟨(R u15 Z621 15),Z4148,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u124 Z1429 124),(R (R Z2328 u111 111) u125 125),Z3618⟩,⟨(R u82 Z910 82),(R u115 Z1780 115),Z2700,Z3823⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3958,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1120 82),Z2017,(R u124 (R Z3121 u123 123) 124)⟩,⟨⟨Z497,(R (R Z4067 u96 96) u103 103),Z497,Z497⟩,(R u18 Z1290 18),Z2190,Z3458⟩,⟨(R Z665 u79 79),(R Z1494 u95 95),(R (R Z2378 u112 112) u126 126),Z3670⟩,⟨(R u115 Z961 115),(R u98 Z1829 98),(R u62 Z2767 62),Z3852⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3895,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1009 82),Z1888,(R Z2883 u64 64)⟩,⟨⟨(R u15 Z317 15),Z4003,(R u15 Z317 15),(R u15 Z317 15)⟩,(R (R Z1181 u95 95) u119 119),Z2083,(R (R u62 Z3199 62) u64 64)⟩,⟨⟨Z546,(R Z4106 u103 103),Z546,Z546⟩,Z1350,(R Z2247 u60 60),Z3524⟩,⟨Z721,(R (R Z1549 u96 96) u126 126),(R Z2511 u51 51),Z3737⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3922,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1052,(R u98 Z1936 98),Z2946⟩,⟨⟨Z402,Z4027,Z402,Z402⟩,Z1214,(R Z2115 u97 97),Z3325⟩,⟨⟨Z593,(R Z4129 u120 120),Z593,Z593⟩,(R (R Z1392 u95 95) u123 123),Z2297,Z3579⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1735 98),(R u115 Z2630 115),Z3774⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3944,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1087 18),Z1971,(R u63 Z3030 63)⟩,⟨⟨(R u65 Z443 65),(R Z4050 u96 96),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1268,(R u98 Z2157 98),Z3417⟩,⟨(R u15 Z631 15),(R Z1441 u96 96),(R u62 Z2332 62),Z3633⟩,⟨Z917,Z1799,Z2724,Z3829⟩⟩,⟨⟨⟨Z275,Z3984,Z275,Z275⟩,Z1132,Z2025,(R u63 (R u62 Z3128 62) 63)⟩,⟨⟨Z512,(R Z4071 u96 96),Z512,Z512⟩,(R u18 Z1303 18),Z2195,Z3464⟩,⟨Z671,(R Z1498 u125 125),(R u63 Z2388 63),Z3684⟩,⟨Z970,(R u98 Z1839 98),(R (R Z2801 u120 120) u126 126),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3901,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1023,(R (R Z1901 u97 97) u103 103),Z2915⟩,⟨⟨Z329,(R Z4010 u120 120),Z329,Z329⟩,Z1187,Z2091,(R u63 Z3237 63)⟩,⟨⟨Z558,(R Z4111 u103 103),Z558,Z558⟩,(R Z1362 u31 31),Z2258,Z3539⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),(R (R Z1628 u31 31) u64 64),(R Z2539 u97 97),Z3745⟩⟩,⟨⟨⟨Z150,Z3926,Z150,Z150⟩,Z1059,(R u98 Z1943 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z406,Z4034,Z406,Z406⟩,Z1236,(R u34 Z2122 34),Z3335⟩,⟨⟨Z613,(R Z4136 u112 112),Z613,Z613⟩,Z1399,Z2307,Z3593⟩,⟨(R u18 Z890 18),(R u98 Z1740 98),(R (R u115 Z2644 115) u123 123),Z3800⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3949 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1095 18),Z1980,(R u128 (R u124 Z3108 124) 128)⟩,⟨⟨(R u65 Z450 65),Z4055,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1277,Z2172,Z3434⟩,⟨Z643,(R Z1469 u31 31),(R u62 Z2339 62),Z3641⟩,⟨(R Z941 u51 51),(R u34 Z1803 34),(R (R Z2747 u119 119) u125 125),Z3833⟩⟩,⟨⟨⟨Z287,(R Z3988 u96 96),Z287,Z287⟩,Z1145,Z2031,(R u63 Z3138 63)⟩,⟨⟨(R u15 Z519 15),(R Z4076 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,(R u82 Z1319 82),Z2205,Z3489⟩,⟨(R Z695 u16 16),Z1502,(R u63 Z2396 63),Z3697⟩,⟨(R u18 Z974 18),Z1852,(R u63 Z2815 63),Z3874⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
