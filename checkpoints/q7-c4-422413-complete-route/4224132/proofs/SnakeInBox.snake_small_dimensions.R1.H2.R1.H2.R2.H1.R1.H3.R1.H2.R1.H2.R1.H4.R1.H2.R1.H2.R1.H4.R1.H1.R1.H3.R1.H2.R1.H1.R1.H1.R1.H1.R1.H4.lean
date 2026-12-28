import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2568132 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3506557) (lf 548875) (lf 548875)) (lf 434221) (lf 630857) (lf 9150634525732254580904)) (node (node (lf 95118293082253) (lf 786462) (lf 95118293082253) (lf 95118293082253)) (lf 12685025453) (lf 14832771277) (lf 66528306159669)) (node (node (lf 10182981059645553156114) (lf 105565599039546) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 8929061901273753084066) (lf 14564368533) (lf 3244303)) (node (node (lf 981886983818403986) (lf 16107044960) (lf 981886983818403986) (lf 981886983818403986)) (lf 9150449853405433594024) (lf 68725718605853) (lf 3359055))) (node (node (node (lf 4764917767) (lf 9664503824) (lf 4764917767) (lf 4764917767)) (lf 88859811084653856798556166) (lf 127008023060679) (lf 16175177933)) (node (node (lf 43432789794823) (lf 639011) (lf 43432789794823) (lf 43432789794823)) (lf 11879702699) (lf 53331750412361) (lf 139104664330421)) (node (node (lf 47832447049751) (lf 119859653066816) (lf 47832447049751) (lf 47832447049751)) (lf 12685090997) (lf 972895731106496662) (lf 3522847)) (node (node (lf 8117414157133615939732) (lf 138553901154406) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738222026797) (lf 995415378645057692) (lf 3391835))) (node (node (node (lf 84122371432583) (lf 10201333784) (lf 84122371432583) (lf 84122371432583)) (lf 7046897705) (lf 14027399367) (lf 1974385)) (node (node (lf 114910844559497) (lf 16644333688) (lf 114910844559497) (lf 114910844559497)) (lf 91882494582086001678942224) (lf 63227757748243) (lf 136905574121656)) (node (node (lf 119307280507017) (lf 16643981379) (lf 119307280507017) (lf 119307280507017)) (lf 101717107957927) (lf 103972048106303450790821912) (lf 3309875)) (node (lf 53328528793629) (lf 139101174472885) (lf 958565) (lf 3228009))) (node (node (node (lf 10403029131) (lf 10469769244) (lf 10403029131) (lf 10403029131)) (lf 12550791339) (lf 13758980235) (lf 64329148424243)) (node (node (lf 5570453523) (lf 136351119769646) (lf 5570453523) (lf 5570453523)) (lf 1466419) (lf 1089990970819895442) (lf 139104597278908)) (node (node (lf 50029725442067) (lf 126458199326806) (lf 50029725442067) (lf 50029725442067)) (lf 66524816023593) (lf 121510733439179) (lf 3473729)) (node (lf 88521223381137) (lf 35738222010417) (lf 127558852821158) (lf 3309941)))) (node (node (node (node (lf 1335431) (lf 85771570872336) (lf 1335431) (lf 1335431)) (lf 1482915) (lf 1745097) (lf 15906463915)) (node (node (lf 918828892453707914) (lf 16107044894) (lf 918828892453707914) (lf 918828892453707914)) (lf 15906349229) (lf 14832738445) (lf 112434528969722038816768052)) (node (node (lf 117108525703317) (lf 119859250413626) (lf 117108525703317) (lf 117108525703317)) (lf 3825639475) (lf 9003002018649834406036) (lf 3277077)) (node (node (lf 85837127663781805736280084) (lf 15435874405) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1414163272303001626) (lf 53332555702301) (lf 3244369))) (node (node (node (lf 11208302727) (lf 136349106503696) (lf 11208302727) (lf 11208302727)) (lf 127005875364007) (lf 117661167575174) (lf 15906480301)) (node (node (lf 96216999387271) (lf 14630469667) (lf 96216999387271) (lf 96216999387271)) (lf 11745452199) (lf 62127843434513) (lf 9298262528114529304756)) (node (node (lf 118209782145171) (lf 126456722931776) (lf 118209782145171) (lf 118209782145171)) (lf 16443220149) (lf 53332287348821) (lf 3260709)) (node (node (lf 18144022454295) (lf 136355683172466) (lf 18144022454295) (lf 18144022454295)) (lf 68723570860077) (lf 53332287299617) (lf 3244381))) (node (node (node (lf 110512261243017) (lf 136349643374616) (lf 110512261243017) (lf 110512261243017)) (lf 12416589993) (lf 14564335817) (lf 7584161873)) (node (node (lf 7674638247921714299016) (lf 102266258800686) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849705) (lf 102158438020455122562727954) (lf 2072701)) (node (node (lf 119309428007061) (lf 786510) (lf 119309428007061) (lf 119309428007061)) (lf 12282290327) (lf 119311441666201) (lf 3506487)) (node (lf 35736342749201) (lf 139100905971869) (lf 2007269) (lf 3244397))) (node (node (node (lf 11476787339) (lf 133051376877596) (lf 11476787339) (lf 11476787339)) (lf 1417261) (lf 5436448843) (lf 1666395090623021106)) (node (node (lf 14161191059) (lf 12214362166) (lf 14161191059) (lf 14161191059)) (lf 63225878470707) (lf 7852433491) (lf 3162371)) (node (node (lf 32437673615371) (lf 138552827412566) (lf 32437673615371) (lf 32437673615371)) (lf 136902151184567) (lf 990912328639266970) (lf 3178821)) (node (lf 105563922071704) (lf 1441187618913452064) (lf 66528037642343) (lf 3408249)))) (node (node (node (node (lf 89070240874630) (lf 95667175669776) (lf 89070240874630) (lf 89070240874630)) (lf 1482925) (lf 1876181) (lf 129757540335786)) (node (node (lf 17043571204103) (lf 11677319203) (lf 17043571204103) (lf 17043571204103)) (lf 3288719403) (lf 5436465223) (lf 136905641320661)) (node (node (lf 17044108140563) (lf 126456320278586) (lf 17044108140563) (lf 17044108140563)) (lf 3825639445) (lf 1540279456911376406) (lf 3244315)) (node (node (lf 103914386186389) (lf 16242221170) (lf 103914386186389) (lf 103914386186389)) (lf 12685107371) (lf 139103053766869) (lf 3342675))) (node (node (node (lf 13355835527) (lf 95667712540696) (lf 13355835527) (lf 13355835527)) (lf 8486322024707295297670) (lf 7047028807) (lf 9298240007367613317292)) (node (node (lf 82209907429036952849072140) (lf 1876131) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 35737416622125) (lf 132505178579089) (lf 1693419988130267224)) (node (node (lf 1253401) (lf 138551351017536) (lf 1253401) (lf 1253401)) (lf 31339772796951) (lf 53332287348761) (lf 3309863)) (node (lf 1288047087694594070) (lf 68723839311917) (lf 1585320401054597152) (lf 3440993))) (node (node (node (lf 1812045835) (lf 95667980976156) (lf 1812045835) (lf 1812045835)) (lf 15637881001) (lf 14564270217) (lf 132507057856689)) (node (node (lf 1204243) (lf 117659421818926) (lf 1204243) (lf 1204243)) (lf 106114751766673) (lf 133605361361107) (lf 1711436585662906428)) (node (node (lf 7969714099905612644488) (lf 16107044942) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279136309) (lf 1117012018962530504) (lf 3440955)) (node (lf 53328528777241) (lf 1581243) (lf 6913024071) (lf 3309935))) (node (node (node (lf 13624500363) (lf 11677319198) (lf 13624500363) (lf 13624500363)) (lf 7315234859) (lf 7315529805) (lf 134156727894226)) (node (node (lf 12013756563) (lf 12214599734) (lf 12013756563) (lf 12013756563)) (lf 92487031319405306755432466) (lf 6241820693) (lf 3293443)) (node (node (lf 102814874558611) (lf 126458467762266) (lf 102814874558611) (lf 102814874558611)) (lf 106115288703129) (lf 120410617757850) (lf 3293509)) (node (lf 352291) (lf 12953526449) (lf 132506789404873) (lf 3506553)))) (node (node (node (node (lf 1543626759) (lf 9664225296) (lf 1543626759) (lf 1543626759)) (lf 1368103) (lf 56630151028807) (lf 1941613)) (node (node (lf 43433863553039) (lf 12482723875) (lf 43433863553039) (lf 43433863553039)) (lf 3154468879) (lf 5302181903) (lf 134706483601589)) (node (node (lf 30238650327059) (lf 138550948364346) (lf 30238650327059) (lf 30238650327059)) (lf 12416622771) (lf 118211661586583) (lf 3359007)) (node (node (lf 121506572181645) (lf 16913309820) (lf 121506572181645) (lf 121506572181645)) (lf 12550824091) (lf 139103053766813) (lf 3490135))) (node (node (node (lf 7305658333200028598407) (lf 10201096216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7046766631) (lf 5436416009) (lf 843855)) (node (node (lf 97316510998665) (lf 16107462768) (lf 97316510998665) (lf 97316510998665)) (lf 62126769446957) (lf 1728595) (lf 13872496542763149099064)) (node (node (lf 84628054252200188107210760) (lf 786499) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1396146674501828630) (lf 53332287332377) (lf 3359023)) (node (lf 1318945) (lf 139100906021045) (lf 1089997568963535010) (lf 3162467))) (node (node (node (lf 2885902347) (lf 10469531676) (lf 2885902347) (lf 2885902347)) (lf 10994466657705893576714) (lf 50033081294923) (lf 1085497268139327664)) (node (node (lf 1812127763) (lf 15369355310) (lf 1812127763) (lf 1812127763)) (lf 132504104607913) (lf 133605092909203) (lf 139104664395965)) (node (node (lf 7969822190145161560200) (lf 119861129461846) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279136297) (lf 1558296054712647754) (lf 3350935)) (node (lf 35736342700049) (lf 1532079) (lf 128108608643239) (lf 3424627))) (node (node (node (lf 9887797121271134789642) (lf 548894) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 7315365933) (lf 14027432139) (lf 133605831098546)) (node (node (lf 15944596496403) (lf 131953610063926) (lf 15944596496403) (lf 15944596496403)) (lf 133603213631667) (lf 16443416787) (lf 3514795)) (node (node (lf 120409073885339) (lf 138553095848026) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184553) (lf 68725987057755) (lf 3342663)) (node (lf 1400995) (lf 581699) (lf 136905372803273) (lf 3375485))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3539325) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 10773348927599370633250) (lf 696397) (lf 9150666052578913616040)) (node (node (lf 112710479126669) (lf 827422) (lf 112710479126669) (lf 112710479126669)) (lf 11879686285) (lf 15906513101) (lf 68727329415253)) (node (node (lf 86321931657363) (lf 12482797626) (lf 86321931657363) (lf 86321931657363)) (lf 8929061900174174208146) (lf 16443482325) (lf 3457297)) (node (node (lf 981886983818403978) (lf 16241279072) (lf 981886983818403978) (lf 981886983818403978)) (lf 1531963) (lf 68725987057749) (lf 3440975))) (node (node (node (lf 4765048839) (lf 15369109520) (lf 4765048839) (lf 4765048839)) (lf 127005338443943) (lf 118210990497927) (lf 16175177901)) (node (node (lf 43433863667727) (lf 1335374) (lf 43433863667727) (lf 43433863667727)) (lf 11879702695) (lf 62127843434569) (lf 9298276040563618513108)) (node (node (lf 118207768879251) (lf 12885688384) (lf 118207768879251) (lf 118207768879251)) (lf 12416622741) (lf 118761685827734) (lf 3178789)) (node (node (lf 8117414157133615939724) (lf 133057014022256) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738222026781) (lf 1135028616360984732) (lf 3440987))) (node (node (node (lf 110511187370119) (lf 126454038577176) (lf 110511187370119) (lf 110511187370119)) (lf 11879653543) (lf 14564270279) (lf 7584194665)) (node (node (lf 114910844690577) (lf 16912449571) (lf 114910844690577) (lf 114910844690577)) (lf 97318524526737) (lf 63228026183699) (lf 136905573990584)) (node (node (lf 119309428007063) (lf 16912449603) (lf 119309428007063) (lf 119309428007063)) (lf 101717107957911) (lf 136903762043093) (lf 3359031)) (node (lf 18144022437905) (lf 106115557073053) (lf 1876195) (lf 3309929))) (node (node (node (lf 11476770955) (lf 15369207836) (lf 11476770955) (lf 11476770955)) (lf 11745452171) (lf 14698504331) (lf 1666395641519816786)) (node (node (lf 10134659219) (lf 138550143057966) (lf 10134659219) (lf 10134659219)) (lf 32439284441139) (lf 1744981) (lf 139104060407996)) (node (node (lf 50031738724379) (lf 131955757547606) (lf 50031738724379) (lf 50031738724379)) (lf 66524816023577) (lf 121510733373595) (lf 3506497)) (node (lf 106113677893785) (lf 35738222010401) (lf 127558852591782) (lf 3342709)))) (node (node (node (node (lf 1204363) (lf 9663922192) (lf 1204363) (lf 1204363)) (lf 1417385) (lf 1876169) (lf 15235375275)) (node (node (lf 1171471) (lf 16241279006) (lf 1171471) (lf 1171471)) (lf 15906218125) (lf 15906480269) (lf 112434676543674628493180980)) (node (node (lf 954862087250813074) (lf 12483035194) (lf 954862087250813074) (lf 954862087250813074)) (lf 4094074931) (lf 1761367) (lf 3375385)) (node (node (lf 85837127663781805736280076) (lf 15436914790) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1414163272302936090) (lf 68725987057693) (lf 3162451))) (node (node (node (lf 13355786375) (lf 138548129792016) (lf 13355786375) (lf 13355786375)) (lf 127005338427527) (lf 126457260597382) (lf 139104396091597)) (node (node (lf 95667109314694) (lf 14631067738) (lf 95667109314694) (lf 95667109314694)) (lf 11745452175) (lf 53331750363153) (lf 9298276040562678857908)) (node (node (lf 118209782145159) (lf 131954281152576) (lf 118209782145159) (lf 118209782145159)) (lf 16443154581) (lf 66526426882133) (lf 3309861)) (node (node (lf 18144022454287) (lf 138554706460786) (lf 18144022454287) (lf 18144022454287)) (lf 68723570860061) (lf 1585320401323098192) (lf 3318163))) (node (node (node (lf 900812294115631238) (lf 138548666662936) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879653513) (lf 15638077641) (lf 7584161841)) (node (node (lf 7674638256168252850316) (lf 105564793733166) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751783057) (lf 120410953392339) (lf 68727329235005)) (node (node (lf 119309428072601) (lf 827470) (lf 119309428072601) (lf 119309428072601)) (lf 828762948696850582) (lf 136903762043033) (lf 3522871)) (node (lf 53328528793617) (lf 139100905906333) (lf 1892455) (lf 3309933))) (node (node (node (lf 13624270987) (lf 136349911810076) (lf 13624270987) (lf 13624270987)) (lf 3288703019) (lf 6241755211) (lf 134706483716307)) (node (node (lf 10403111059) (lf 12214452278) (lf 10403111059) (lf 10403111059)) (lf 63225610002451) (lf 6241853525) (lf 3187075)) (node (node (lf 50029859659787) (lf 14630518874) (lf 50029859659787) (lf 50029859659787)) (lf 101717107875993) (lf 120960977617050) (lf 3195205)) (node (lf 105563922071696) (lf 1441187618913386528) (lf 62129454243913) (lf 3424633)))) (node (node (node (node (lf 1105927) (lf 100065222246416) (lf 1105927) (lf 1105927)) (lf 1876141) (lf 125358554317000) (lf 15839346858)) (node (node (lf 43431850270727) (lf 11678277678) (lf 43431850270727) (lf 43431850270727)) (lf 3288719399) (lf 5436465167) (lf 136905641320629)) (node (node (lf 30238650343447) (lf 131953878499386) (lf 30238650343447) (lf 30238650343447)) (lf 7852204085) (lf 1540278906820018198) (lf 3375389)) (node (node (lf 121506572230797) (lf 16643981413) (lf 121506572230797) (lf 121506572230797)) (lf 103916399648939) (lf 121510733455517) (lf 3359063))) (node (node (node (lf 11208417415) (lf 100065759117336) (lf 11208417415) (lf 11208417415)) (lf 1384489) (lf 4899528713) (lf 925799)) (node (node (lf 82209907429036952849072136) (lf 15435874339) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 35737416622121) (lf 132505178546321) (lf 1693419988130267192)) (node (node (lf 31338296188951) (lf 639043) (lf 31338296188951) (lf 31338296188951)) (lf 30239992635415) (lf 66526426882121) (lf 3244331)) (node (lf 1288047087694594062) (lf 68723839311901) (lf 1859683) (lf 3490145))) (node (node (node (lf 1812062219) (lf 100066027552796) (lf 1812062219) (lf 1812062219)) (lf 15637749897) (lf 15638012041) (lf 132507057660081)) (node (node (lf 1543675923) (lf 119858445107246) (lf 1543675923) (lf 1543675923)) (lf 132504104607917) (lf 120410819158163) (lf 1711436585126035516)) (node (node (lf 7969822190145161576596) (lf 16241279054) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953558569) (lf 977398781112287384) (lf 3473723)) (node (lf 35736342732817) (lf 1581239) (lf 6913024039) (lf 3482023))) (node (node (node (lf 7453250302387237781643) (lf 12214255646) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4094042157) (lf 5436448781) (lf 134156727894194)) (node (node (lf 14161240211) (lf 12214640694) (lf 14161240211) (lf 14161240211)) (lf 133602945179827) (lf 7852433429) (lf 3326211)) (node (node (lf 120407060603027) (lf 131956025983066) (lf 120407060603027) (lf 120407060603027)) (lf 136902151184565) (lf 1810525) (lf 3342661)) (node (lf 417827) (lf 12953460897) (lf 132506789404841) (lf 3539321)))) (node (node (node (node (lf 2617368583) (lf 9664315408) (lf 2617368583) (lf 2617368583)) (lf 30239724216359) (lf 43435608825863) (lf 68726792233005)) (node (node (lf 25840603750411) (lf 12483584058) (lf 25840603750411) (lf 25840603750411)) (lf 3154436111) (lf 12322785372643846045710) (lf 139104933028053)) (node (node (lf 47830836371475) (lf 12885450816) (lf 47830836371475) (lf 47830836371475)) (lf 12685058227) (lf 118761685926086) (lf 3408159)) (node (node (lf 121508719730837) (lf 131956831289446) (lf 121508719730837) (lf 121508719730837)) (lf 102816351084699) (lf 139103053717661) (lf 3539287))) (node (node (node (lf 1122313) (lf 10201186328) (lf 1122313) (lf 1122313)) (lf 3825606697) (lf 7047159881) (lf 843823)) (node (node (lf 97317584773261) (lf 16241279011) (lf 97317584773261) (lf 97317584773261)) (lf 35737416572945) (lf 63227757764691) (lf 136905641238745)) (node (node (lf 84122774184073) (lf 827459) (lf 84122774184073) (lf 84122774184073)) (lf 1396146674501730326) (lf 66526963769417) (lf 3211569)) (node (lf 18144022470681) (lf 139100906021037) (lf 827491) (lf 3309923))) (node (node (node (lf 5033385995) (lf 10469621788) (lf 5033385995) (lf 5033385995)) (lf 11745468587) (lf 50033081278475) (lf 132506990543024)) (node (node (lf 5570224147) (lf 126455514972206) (lf 5570224147) (lf 5570224147)) (lf 132503030800529) (lf 133605361344659) (lf 139104127525053)) (node (node (lf 1269787) (lf 14362083414) (lf 1269787) (lf 1269787)) (lf 66524279136281) (lf 1558296054712647706) (lf 3375425)) (node (lf 53328528744465) (lf 1499311) (lf 128108608413863) (lf 3506547))) (node (node (node (lf 86321394720907) (lf 639006) (lf 86321394720907) (lf 86321394720907)) (lf 11879686315) (lf 14832738507) (lf 2007157)) (node (node (lf 29139004497941) (lf 133053121708086) (lf 29139004497941) (lf 29139004497941)) (lf 133602945163411) (lf 14295916693) (lf 3547567)) (node (node (lf 120409073868947) (lf 827488) (lf 120409073868947) (lf 120409073868947)) (lf 136902151184537) (lf 53332555816989) (lf 3375433)) (node (lf 1466531) (lf 614467) (lf 136905372803241) (lf 3391869))))) (node (node (node (node (node (lf 1138823) (lf 3383707) (lf 1138823) (lf 1138823)) (lf 1384611) (lf 11953940565911115726914) (lf 15906660555)) (node (node (lf 112711552966797) (lf 1875998) (lf 112711552966797) (lf 112711552966797)) (lf 15906250925) (lf 14027432077) (lf 68727597867093)) (node (node (lf 117108257235091) (lf 12482887738) (lf 117108257235091) (lf 117108257235091)) (lf 8929061901273685835922) (lf 14832803989) (lf 3522833)) (node (node (lf 981886983751221386) (lf 16643981408) (lf 981886983751221386) (lf 981886983751221386)) (lf 32439015923739) (lf 53332555767837) (lf 3457359))) (node (node (node (lf 9597689991) (lf 131951059927056) (lf 9597689991) (lf 9597689991)) (lf 127005875314855) (lf 127007083520135) (lf 16980484301)) (node (node (lf 81605370723237347941498886) (lf 14362001443) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 97318524477583) (lf 62128917192783) (lf 9298276040563618513076)) (node (node (lf 118207768879239) (lf 12885729344) (lf 118207768879239) (lf 118207768879239)) (lf 16443187381) (lf 118211594469526) (lf 3195173)) (node (node (lf 8117414155484147122316) (lf 136355548954736) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723839311931) (lf 53332555800609) (lf 3490139))) (node (node (node (lf 92919001391241) (lf 131951596797976) (lf 92919001391241) (lf 92919001391241)) (lf 12416524455) (lf 15638012103) (lf 7584194641)) (node (node (lf 6493974569610265067656) (lf 16912769148) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849709) (lf 102157552558725185994768402) (lf 136904768684216)) (node (node (lf 101715094446217) (lf 14362001486) (lf 101715094446217) (lf 101715094446217)) (lf 12416639143) (lf 119311441764505) (lf 3408183)) (node (lf 35736342749209) (lf 139101174472877) (lf 1908965) (lf 3342697))) (node (node (node (lf 13624254603) (lf 126454307012636) (lf 13624254603) (lf 13624254603)) (lf 12550758539) (lf 119860459298954) (lf 1666395641519816754)) (node (node (lf 10403094675) (lf 102266795671606) (lf 10403094675) (lf 10403094675)) (lf 63225878454323) (lf 5973385299) (lf 1139544861982818492)) (node (node (lf 32437673615379) (lf 133055269191766) (lf 32437673615379) (lf 32437673615379)) (lf 101717107974297) (lf 120410684874907) (lf 3522881)) (node (lf 106113677893777) (lf 11806208974138999439392) (lf 127008761233574) (lf 3252619)))) (node (node (node (node (lf 1335435) (lf 9663963152) (lf 1335435) (lf 1335435)) (lf 1482921) (lf 1745101) (lf 15839543498)) (node (node (lf 17043571204107) (lf 16643981342) (lf 17043571204107) (lf 17043571204107)) (lf 8707709976289488486540) (lf 8707854109071898132620) (lf 112434676557187076642734132)) (node (node (lf 954862087519248530) (lf 12483076154) (lf 954862087519248530) (lf 954862087519248530)) (lf 7852171315) (lf 1540279456911474758) (lf 3490073)) (node (node (lf 121506840682651) (lf 16107044965) (lf 121506840682651) (lf 121506840682651)) (lf 1414162721943142426) (lf 105180088500219139439820828) (lf 3277139))) (node (node (node (lf 10134610055) (lf 85772107743256) (lf 10134610055) (lf 10134610055)) (lf 127005875298439) (lf 1646665) (lf 139104396091565)) (node (node (lf 1187857) (lf 786467) (lf 1187857) (lf 1187857)) (lf 792729753094504590) (lf 62128917192721) (lf 2039929)) (node (node (lf 819738705199775878) (lf 133053792796736) (lf 819738705199775878) (lf 819738705199775878)) (lf 9002857885867424759956) (lf 53332287348809) (lf 3326245)) (node (node (lf 18144022421519) (lf 138555109113976) (lf 18144022421519) (lf 18144022421519)) (lf 68723839311925) (lf 1585320401323098144) (lf 3375457))) (node (node (node (lf 1138699) (lf 10469228572) (lf 1138699) (lf 1138699)) (lf 15637815465) (lf 14027399305) (lf 7583965233)) (node (node (lf 7674638256168252850312) (lf 11677491246) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607919) (lf 133605092925651) (lf 1711436585663037532)) (node (node (lf 119309428007049) (lf 1876046) (lf 119309428007049) (lf 119309428007049)) (lf 1515577) (lf 136903762026649) (lf 3359035)) (node (lf 53330676293663) (lf 7084401006900703232156) (lf 7047274595) (lf 3342701))) (node (node (node (lf 11476885643) (lf 138548935098396) (lf 11476885643) (lf 11476885643)) (lf 4094009387) (lf 7315497035) (lf 134706483716275)) (node (node (lf 12013723795) (lf 117659958689846) (lf 12013723795) (lf 12013723795)) (lf 63225878437907) (lf 7852466261) (lf 3227907)) (node (node (lf 50031738740763) (lf 14630559834) (lf 50031738740763) (lf 50031738740763)) (lf 136901614297257) (lf 120960977551514) (lf 3227973)) (node (lf 1335331) (lf 1441187618644951072) (lf 108807456308923179341512744) (lf 3449251)))) (node (node (node (node (lf 1006706695) (lf 102264245534736) (lf 1006706695) (lf 1006706695)) (lf 1876149) (lf 1630279) (lf 129757540335786)) (node (node (lf 25840603766799) (lf 12214255651) (lf 25840603766799) (lf 25840603766799)) (lf 3288719375) (lf 5302214727) (lf 139104664576213)) (node (node (lf 47830836387863) (lf 133053390143546) (lf 47830836387863) (lf 47830836387863)) (lf 4094074901) (lf 119311441748167) (lf 3391773)) (node (node (lf 121508719763613) (lf 16644874360) (lf 121508719763613) (lf 121508719763613)) (lf 103916399583387) (lf 139103053766861) (lf 3408215))) (node (node (node (lf 13355901063) (lf 102264782405656) (lf 13355901063) (lf 13355901063)) (lf 3288670247) (lf 5973352521) (lf 925775)) (node (node (lf 79724190736521) (lf 15436374118) (lf 79724190736521) (lf 79724190736521)) (lf 35737416622097) (lf 131955422757064) (lf 1693419988130136120)) (node (node (lf 31337759285257) (lf 14362001475) (lf 31337759285257) (lf 31337759285257)) (lf 11437233557518980268054) (lf 66526426882073) (lf 3309867)) (node (lf 1288047087694561294) (lf 106115557187741) (lf 13060754226330580041762) (lf 3514795))) (node (node (node (lf 2885804043) (lf 102265050841116) (lf 2885804043) (lf 2885804043)) (lf 8560118009301034123400) (lf 8560262142083443769480) (lf 132506990739664)) (node (node (lf 1812111379) (lf 11677728814) (lf 1812111379) (lf 1812111379)) (lf 132503030833297) (lf 133605361377491) (lf 139104664527069)) (node (node (lf 7969822186296669536392) (lf 16643981390) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953558553) (lf 1117012018828214424) (lf 3506491)) (node (lf 53328528777233) (lf 1581231) (lf 6912794663) (lf 3359091))) (node (node (node (lf 1155085) (lf 12482723870) (lf 1155085) (lf 1155085)) (lf 3288702989) (lf 7315628109) (lf 134156727763122)) (node (node (lf 14161436819) (lf 15369420854) (lf 14161436819) (lf 14161436819)) (lf 133603213615283) (lf 14564368595) (lf 3350935)) (node (node (lf 102814874558603) (lf 133055537627226) (lf 102814874558603) (lf 102814874558603)) (lf 136901614280857) (lf 53332555817045) (lf 3162439)) (node (lf 811043) (lf 106115557171377) (lf 136904835915977) (lf 3187075)))) (node (node (node (node (lf 4764852231) (lf 117657408552976) (lf 4764852231) (lf 4764852231)) (lf 30239724199943) (lf 56630687948871) (lf 13429734148748914294828)) (node (node (lf 43432789794827) (lf 12885426211) (lf 43432789794827) (lf 43432789794827)) (lf 11142049619144025096206) (lf 1712209) (lf 139104933028021)) (node (node (lf 30238650327047) (lf 12885540928) (lf 30238650327047) (lf 30238650327047)) (lf 12148170901) (lf 972895731106496662) (lf 3440927)) (node (node (lf 6936696433977169445004) (lf 133056342933606) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1548349) (lf 139103053652125) (lf 3293529))) (node (node (node (lf 13745036271623) (lf 117657945423896) (lf 13745036271623) (lf 13745036271623)) (lf 3288670217) (lf 7047028745) (lf 647215)) (node (node (lf 114909770817677) (lf 16241680498) (lf 114909770817677) (lf 114909770817677)) (lf 62126769446953) (lf 63228026200147) (lf 136905641238713)) (node (node (lf 101715094462613) (lf 15435874371) (lf 101715094462613) (lf 101715094462613)) (lf 1396146124410372118) (lf 53332287234073) (lf 3162419)) (node (lf 18144022470673) (lf 139100906021021) (lf 860261) (lf 3342691))) (node (node (node (lf 5033517067) (lf 117658213859356) (lf 5033517067) (lf 5033517067)) (lf 12550774955) (lf 12175202411205714526218) (lf 132506722107568)) (node (node (lf 3422773267) (lf 131953073193006) (lf 3422773267) (lf 3422773267)) (lf 132504104607889) (lf 981902380739747986) (lf 139104597410012)) (node (node (lf 32437673631771) (lf 14362124374) (lf 32437673631771) (lf 32437673631771)) (lf 35737953542169) (lf 1558296054712582170) (lf 3408193)) (node (lf 53330676293657) (lf 105565600006318) (lf 127008828350631) (lf 3539315))) (node (node (node (lf 95118293049483) (lf 14362001438) (lf 95118293049483) (lf 95118293049483)) (lf 12684992683) (lf 15906480331) (lf 68727597867123)) (node (node (lf 46731190542357) (lf 136351656640566) (lf 46731190542357) (lf 46731190542357)) (lf 133603213598867) (lf 14832836821) (lf 3383707)) (node (node (lf 120409073868939) (lf 1876064) (lf 120409073868939) (lf 120409073868939)) (lf 136901614182553) (lf 68725718605909) (lf 3457353)) (node (lf 1859747) (lf 680003) (lf 132506789159081) (lf 3416479))))) (node (node (node (node (node (lf 1204359) (lf 83572547584016) (lf 1204359) (lf 1204359)) (lf 1417379) (lf 1679561) (lf 15906660523)) (node (node (lf 918828891648401546) (lf 15435874334) (lf 918828891648401546) (lf 918828891648401546)) (lf 12684992653) (lf 15906611405) (lf 68727597867061)) (node (node (lf 99516339658901) (lf 117660227125306) (lf 99516339658901) (lf 99516339658901)) (lf 1482805) (lf 16443416725) (lf 3178773)) (node (node (lf 1286173) (lf 16912449632) (lf 1286173) (lf 1286173)) (lf 1414163272303001642) (lf 68725987057741) (lf 3490127))) (node (node (node (lf 10134560903) (lf 133050571571216) (lf 10134560903) (lf 10134560903)) (lf 127004935774343) (lf 127008023044231) (lf 16980484269)) (node (node (lf 96216999387275) (lf 14362632278) (lf 96216999387275) (lf 96216999387275)) (lf 11879702671) (lf 53331750412305) (lf 9150688575524852891828)) (node (node (lf 118209782161559) (lf 15369502784) (lf 118209782161559) (lf 118209782161559)) (lf 12685058197) (lf 1777753) (lf 3227941)) (node (node (lf 8117414157133615890572) (lf 138554572243056) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 33539064438813) (lf 53332555735073) (lf 3539291))) (node (node (node (lf 110511187435657) (lf 133051108442136) (lf 110511187435657) (lf 110511187435657)) (lf 15637749927) (lf 13490512009) (lf 7584194609)) (node (node (lf 7674566190327676371080) (lf 100067235512366) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318524493969) (lf 102158438002440724053245970) (lf 1121530463204868280)) (node (node (lf 119307280490633) (lf 14630469710) (lf 119307280490633) (lf 119307280490633)) (lf 12282388631) (lf 136903762043081) (lf 3424567)) (node (lf 53328528793625) (lf 139101174472861) (lf 1941733) (lf 3178861))) (node (node (node (lf 10403045515) (lf 131951865233436) (lf 10403045515) (lf 10403045515)) (lf 6862972516324592599178) (lf 1679437) (lf 1666395641519685682)) (node (node (lf 12013707411) (lf 105565330604086) (lf 12013707411) (lf 12013707411)) (lf 32439284424723) (lf 6241820755) (lf 1139544861982818492)) (node (node (lf 50029859659795) (lf 136353804124246) (lf 50029859659795) (lf 50029859659795)) (lf 136901614297269) (lf 120960977617098) (lf 3547567)) (node (lf 106113677861009) (lf 1441187618913452080) (lf 1908841) (lf 3375481)))) (node (node (node (node (lf 1335443) (lf 10939924496) (lf 1335443) (lf 1335443)) (lf 1876137) (lf 1876173) (lf 15839543466)) (node (node (lf 43431850270731) (lf 16912449566) (lf 43431850270731) (lf 43431850270731)) (lf 1433647) (lf 5436465227) (lf 139104933028083)) (node (node (lf 1237015) (lf 15369453626) (lf 1237015) (lf 1237015)) (lf 4094107701) (lf 1540279456911474710) (lf 3522841)) (node (node (lf 86322065875085) (lf 16108003440) (lf 86322065875085) (lf 86322065875085)) (lf 12685107379) (lf 105181121517887267174711324) (lf 3293523))) (node (node (node (lf 11208351879) (lf 10200793112) (lf 11208351879) (lf 11208351879)) (lf 6715398561535624495238) (lf 5436416071) (lf 132507057627309)) (node (node (lf 44533509398543) (lf 1335392) (lf 44533509398543) (lf 44533509398543)) (lf 1450033) (lf 101553901283135817486237712) (lf 66528305946681)) (node (node (lf 963870385950048390) (lf 136352327729216) (lf 963870385950048390) (lf 963870385950048390)) (lf 1499191) (lf 66526963769431) (lf 3162407)) (node (lf 17044242358287) (lf 35738221912093) (lf 1585320401323032608) (lf 3408225))) (node (node (node (lf 1006739467) (lf 10940022812) (lf 1006739467) (lf 1006739467)) (lf 12416524425) (lf 15638143177) (lf 132507057856721)) (node (node (lf 7674638256168252833928) (lf 11677581358) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849681) (lf 118211795902611) (lf 1711436585663037500)) (node (node (lf 6789122479188201341064) (lf 15435874382) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953558581) (lf 136903761928345) (lf 3391803)) (node (lf 35736342732825) (lf 9298023808194401697964) (lf 7047274535) (lf 3285391))) (node (node (node (lf 13624369291) (lf 1335326) (lf 13624369291) (lf 13624369291)) (lf 3020251149) (lf 6241787981) (lf 134706483585203)) (node (node (lf 14161207443) (lf 119858981978166) (lf 14161207443) (lf 14161207443)) (lf 92484965266054652776169490) (lf 5973385237) (lf 3285391)) (node (node (lf 85232590957988797898440714) (lf 15369715802) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 136901614297241) (lf 990912328639266970) (lf 3260741)) (node (lf 319523) (lf 12953559225) (lf 136905372803303) (lf 3473785)))) (node (node (node (node (lf 2617319431) (lf 105562780467216) (lf 2617319431) (lf 2617319431)) (lf 1026919682631073954) (lf 47834058006599) (lf 15168258218)) (node (node (lf 43432789811215) (lf 12215148598) (lf 43432789811215) (lf 43432789811215)) (lf 3154468903) (lf 5302214671) (lf 139104664576181)) (node (node (lf 47832447000599) (lf 136351925076026) (lf 47832447000599) (lf 47832447000599)) (lf 7852236853) (lf 119311441649815) (lf 3490077)) (node (node (lf 103914386137229) (lf 16912449637) (lf 103914386137229) (lf 103914386137229)) (lf 12550824107) (lf 121510733389981) (lf 3424599))) (node (node (node (lf 13356032135) (lf 105563317338136) (lf 13356032135) (lf 13356032135)) (lf 3825541159) (lf 7047094345) (lf 925743)) (node (node (lf 114908697059465) (lf 16107044899) (lf 114908697059465) (lf 114908697059465)) (lf 35737416605713) (lf 114912656949392) (lf 1693419987324829752)) (node (node (lf 84628054252200188107210772) (lf 14630469699) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1396146674501828646) (lf 66526963769429) (lf 3326251)) (node (lf 1288046537603203086) (lf 139101174472891) (lf 16309346531) (lf 3539297))) (node (node (node (lf 5033287691) (lf 105563585773596) (lf 5033287691) (lf 5033287691)) (lf 1400875) (lf 1663051) (lf 132506990739632)) (node (node (lf 3422724115) (lf 11677769774) (lf 3422724115) (lf 3422724115)) (lf 106114751733905) (lf 120410953375891) (lf 139104664527037)) (node (node (lf 7969822190145161576584) (lf 16912449614) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524816023607) (lf 1794139) (lf 3522875)) (node (lf 53330676293661) (lf 1532087) (lf 128108608643271) (lf 3391859))) (node (node (node (lf 24740957921293) (lf 12885426206) (lf 24740957921293) (lf 24740957921293)) (lf 7315267629) (lf 6241755149) (lf 1099011914909499570)) (node (node (lf 7748434236364146507923) (lf 126456051843126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 133602810945683) (lf 14832804051) (lf 3449251)) (node (node (lf 120407060603019) (lf 136354072559706) (lf 120407060603019) (lf 120407060603019)) (lf 106115288604825) (lf 53332555817037) (lf 3211591)) (node (lf 1368227) (lf 869298094524989600) (lf 136904835915945) (lf 3219847)))) (node (node (node (node (lf 2617434119) (lf 9664462864) (lf 2617434119) (lf 2617434119)) (lf 56628540137479) (lf 98531217785703672605851654) (lf 16980517101)) (node (node (lf 25840603750407) (lf 12886237248) (lf 25840603750407) (lf 25840603750407)) (lf 97318524510375) (lf 53331750412365) (lf 136905641074869)) (node (node (lf 47830836371463) (lf 117660629778496) (lf 47830836371463) (lf 47830836371463)) (lf 16443154611) (lf 118761685926038) (lf 3490079)) (node (node (lf 8117288054694580748428) (lf 136354877866086) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738222026805) (lf 1135028616763703500) (lf 3359067))) (node (node (node (lf 40133852274697) (lf 119856968712216) (lf 40133852274697) (lf 40133852274697)) (lf 7046832169) (lf 99135754527527676485877768) (lf 1648379043114500142)) (node (node (lf 114910844559501) (lf 16643981347) (lf 114910844559501) (lf 114910844559501)) (lf 62126769446929) (lf 63228026216531) (lf 136905574121688)) (node (node (lf 101715094462601) (lf 16107044931) (lf 101715094462601) (lf 101715094462601)) (lf 12416639155) (lf 66526963769369) (lf 3277107)) (node (lf 35736342749213) (lf 106115557138589) (lf 893029) (lf 3211625))) (node (node (node (lf 9597722763) (lf 119857237147676) (lf 9597722763) (lf 9597722763)) (lf 11611234443) (lf 14698520779) (lf 1990771)) (node (node (lf 5570256915) (lf 133052584837166) (lf 5570256915) (lf 5570256915)) (lf 7084346957107568115856) (lf 1089988771796639890) (lf 139104597409980)) (node (node (lf 50029859676187) (lf 15369683030) (lf 50029859676187) (lf 50029859676187)) (lf 66524816023605) (lf 1558295504352788506) (lf 3440961)) (node (lf 53330676293649) (lf 1581121) (lf 127558852821190) (lf 3277173))) (node (node (node (lf 112710479093899) (lf 14630469662) (lf 112710479093899) (lf 112710479093899)) (lf 15906218155) (lf 13758980237) (lf 66528306159701)) (node (node (lf 10182981059645284720658) (lf 138550679928886) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 6863008549520194945170) (lf 16443449557) (lf 3178765)) (node (node (lf 837755303000948874) (lf 15435874400) (lf 837755303000948874) (lf 837755303000948874)) (lf 7084382990303170461848) (lf 68725718605901) (lf 3342667)) (node (lf 368675) (lf 811075) (lf 8855486620552901755048) (lf 3441021))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26be4d2863512a9 0x26c63198635129d 0x236a4d9c4490825 0x23724dac99b0c6e) (w 0x26d64da86330c76 0x1d6c38cc8050e31 0x21124dcc1b1136f 0x26ee4d289810a7e)) (q (w 0x1d924dec16d0361 0x26fe1f687658df6 0x1c7c1f686f90ec5 0x270e3f687ea9383) (w 0x271e35989c58ebe 0x5b448549c987da 0x273622485549397 0x104a4e7c5b70bbd))) (q (q (w 0x201439c49d18a92 0x1fac3f687b08e73 0x275635a85b113a7 0x1eb24ebc1cd0b61) (w 0x20143f349d98e32 0x1d36402874c93b7 0x180a4edc9db0e85 0x11e44d949dd848e)) (q (w 0x1c8637d872093bf 0x27864b9857b10cd 0x7344f1c1211379 0x279e1d1886693cb) (w 0x6ca4f4c1250a45 0x27b60e689eb82da 0x27be0e681c9103d 0x27c60fd82fd0021)))) (q (q (q (w 0xcda39ec7f50e79 0xe941f349f386ae 0x27d619286aa87cf 0x27de22084490a45) (w 0x27e60e381130369 0x1b7a4fdc31905fd 0x1d6a4fec27d04fe 0xfa41c389ff8e9a)) (q (w 0x1952500c1cd074a 0x1f943b64a038c3e 0x16362c684050f52 0x19d2502c54b0d89) (w 0x26dc0da4a078d1e 0x1ff43d74a0987d6 0x17e435f4a0b8ff6 0x283e1ea8870941b))) (q (q (w 0x1eca508c6fd0ff1 0x284e3b187b38f6a 0x285e1f58a158b5e 0x1e1a3c2c7d30f09) (w 0x1bdc3a347878f6a 0x1d1e4ec85ae8def 0x28663fd87fd0eb9 0x286e0b981770021)) (q (w 0x1eb43cfc8050f3d 0x287e37c8754943b 0x1c6c3a7c7fd0e9d 0x287e50f87a49443) (w 0x286e44d8a1b1211 0x5d4455c8ab0021 0x286e50d817902e2 0x42511c79f0ff1))))) (q (q (q (q (w 0x227c0084a25918a 0x22be4578010913f 0x1dca44dc89b0021 0x289e39684050dea) (w 0x146a4e8c54513a1 0x284c1f54a2989aa 0x17241e686de9457 0x28b610982150b8e)) (q (w 0x6060c1800b0301 0x60e20988b10021 0xcea3a1c8050e85 0x271435a48b193b6) (w 0x28be3a1875a93b7 0xb841c44a318676 0x28d637c87489467 0x1e5a51bc71f0676))) (q (q (w 0x28e638e87978fda 0x20143c94a3b8a22 0x1c7251ec7e70f27 0x3ac0974a3f8dee) (w 0x225e44b80109483 0x247c476835712cd 0x29162ca84129487 0x23c4476852f11f9)) (q (w 0x29263c987ac948f 0x562525c7fd0ff5 0x1be438f4a4d86f6 0x1c7e2a586c28df3) (w 0x23c449183571309 0xbc4377873e949f 0x229c10b46ef8e52 0x1da4202473f92be)))) (q (q (q (w 0x171c2e486de914f 0x2664462821694a3 0x222431a887a918b 0x295631a891c94a7) (w 0x1bd43964a579256 0xc443b986f58406 0x3bc2b54311880a 0x296634786c28e5b)) (q (w 0x184a52dc4d70a3d 0x3c4008426184c2 0x297e3a7874494bb 0x19ca530c33d0712) (w 0x16dc3074a638d1e 0x1e06402878094cb 0x1e54533c7fd0f41 0x29ae34786be94d3))) (q (q (w 0x2372536c62b0cb5 0x432537c8db0bde 0x29c619385050336 0x21c44688a3b0369) (w 0x221c31c887a94e7 0xe941d1886c94eb 0x21441d988e294ef 0x29ee31e891c94f3)) (q (w 0x27040da4a7d9196 0x2a06449801094ff 0x2a0e4a2863912c1 0x19c2451c8a30021) (w 0x147a542c5c30b92 0x1972267c545099e 0x1802543c243048e 0x2a2632d86570896)))))) (q (q (q (q (q (w 0x2444443815d10c9 0x17142e486c09517 0x1124227865c951b 0x2a460378612951f) (w 0x2a4e468852f11c1 0x21844c3858112d5 0x2a5e2f88454952b 0x2a6613e82890c25)) (q (w 0x1f6254dc2b507d9 0x2a763a887d98fda 0x2a7e03180690189 0x1d6c402c8050fa9) (w 0xb7a551c6651543 0x28641f44aa58492 0x2aa62658412954f 0x2aae3eb87fd0e89))) (q (q (w 0x1152508ca110fa9 0x1d0c3fc4aad84a2 0x2ac63fa86e8955f 0x2ace10180030e46) (w 0x1ad255ac5e70d65 0x14fc35a467f8cfe 0x2ae633e888c956f 0x19923ebc7fd0fad)) (q (w 0x12a37ec6fd0faa 0x2ae444747d588a2 0x1bac37480029573 0x1bae33e86668dd3) (w 0x212255dc39d07d1 0xe2a55ec35506ae 0xd5c4654abf93fe 0xd544724ac1918e)))) (q (q (q (w 0x1bee37d87569587 0x2ada3abc6190da5 0x170c2dc4ab786b6 0x1d343fc45b983fa) (w 0x185a563c389158b 0x1b42564c06d00de 0x112c25b4ac7958e 0xfb2565c6570cb6)) (q (w 0x187c3074acd86ae 0x1b7c33d8664959f 0x297e52f833695a3 0x21da569c61f0db9) (w 0xba43344ad586ae 0x29162c88a4495af 0x147256cca2f0671 0x1b8256dc9d10246))) (q (q (w 0xca436e4add8cf6 0xba41c44adf8dc6 0x2b8e2f8865495c3 0x1b8a572c6190ca9) (w 0x1fd43c54ae78a06 0x255a574c7690f17 0xd6c4974aeb8cfa 0x2bbe26a857095db)) (q (w 0x1aca578c3ab10ad 0xdc29248b19162 0x13f42094af38066 0x19f435f892e95eb) (w 0x9343004af78cf6 0x104a300c6550cb6 0x11442094af989fe 0x159428f4afb89fe))))) (q (q (q (q (w 0x2bf622184128acb 0x1aa257fc4f70825 0x2c0635f86c5064a 0x17fa581c5350d69) (w 0x2c1635f86c304a2 0x10140018ab10ed1 0x1b6419486aa8ed3 0x81610280108db3)) (q (w 0x2ac635f85c91601 0x1b72513ca270405 0x110c2144b0789fe 0x2c2e51585ac9613) (w 0x147a586c4ad0b61 0x27444f44b0f89aa 0x2c4e28186709623 0x1b0a58ac4d10ad6))) (q (q (w 0x147a58bc6bf04a2 0x80a58cc5250886 0x27642d646ef8dde 0x15aa58ec1b11637) (w 0x6c258fc57108f6 0x1ff438d4b21822a 0xe2451081b29647 0x1da2592c3a50392)) (q (w 0x178a22dc45908b6 0x19c2593c44b0882 0xa2436e4b298b6e 0xce451f81b49657) (w 0x2cbe1d983e8965b 0x14224edc9db07d1 0x195a28bc5190a2e 0x17bc32e4b3185b2)))) (q (q (q (w 0x144452485b09667 0x1e8659187a0966b 0x2c8e0b6855d137a 0x6cc59bc9d90b61) (w 0x2cee04b84a71673 0x119259ec15d0361 0x157259fc4130996 0x28742d64b418af2)) (q (w 0x1ed43ed4b438ab6 0x12a5a2c7a50cc6 0x1d643bf4b47849e 0x2d26001845d0de6) (w 0x180a5a5c6250c19 0x1a6434882170c46 0x28d651a8798969b 0x6c45a7ca3f0671))) (q (q (w 0x2d4e30f88e296a3 0x6c2060c0c1029d 0x28ec0d84b37966e 0x71c4384a3b8242) (w 0x2d5e2f985e096ab 0x21425acc4a10b61 0x15ec4718b5b877a 0x1dcc2024b5d8af2)) (q (w 0x2d7e0a988308ee7 0x2d5a5b0c041029d 0x89e10b8631044e 0x2d342ef80370bc1) (w 0x1a6434a82270416 0x2d5e20685b70ce2 0x1b4a5b1c1271061 0x7741f48a199432))))))) (q (q (q (q (q (q (w 0x12742d74b65874a 0x2da631c88da96cf 0x27c23ccc7b50f31 0x2c1334b6b84ca) (w 0x18e44674b6d85fe 0x10ac28d4b6f91b6 0xe2456286d296e3 0x2dd60b68b4096e7)) (q (w 0x1d945974b7790e2 0x7044384b798f6e 0x1d2a5bec85116f7 0xd428f474b8ece) (w 0xd343594b7f8a36 0x2e0e1d288ca9703 0x864112833d118d 0x188c10b85f30bc2))) (q (q (w 0x1ff43a2863511ba 0x224c2bc86cd0ff6 0x2354087861911b2 0x1a6433d851f119e) (w 0x238c33c82e109fe 0x2dbc2db86710d2a 0x2e1621485de8ff7 0x2d362db820b169a)) (q (w 0x2e125c3c74b0679 0x2d3431882170be6 0x2d5c20688d30ff6 0x1a5434c889311b2) (w 0x1fee5b785b70ce2 0x2c542b3806f14b9 0x19c433c85030ff6 0x224c5b785b716ae)))) (q (q (q (w 0x2dfc5b847fb91b2 0x2d3650788ca94bb 0x2d5e2d789d90365 0x26d25b8c36d0d89) (w 0x23643fd84130c42 0x8945b58b6c970b 0x17dc2ef85e1006e 0x185c18f82170d56)) (q (w 0x2e142db86710cf2 0x104c23e86250c52 0x1fee46c88930ff6 0x1f825b6c1210361) (w 0x101434587710f56 0x1ec43cb850e8d17 0x178412286c4970b 0x99c30b4b898bee))) (q (q (w 0x2e3619f86729717 0x2e3e2fb82250bc1 0x2e4634982f30ce5 0x2e4e46e8635119d) (w 0x10a23b6c76d0809 0x177c5cac5e1006e 0x177c4ee85e4972f 0x2e662f786be93bb)) (q (w 0x17925c5c4651715 0x2e2c0028429045e 0x17cc10b82f305ea 0x13e433985b7172e) (w 0x188420984d1099a 0x23644498b930c46 0x1fee5b785b70ff6 0xe341d2816d1699))))) (q (q (q (q (w 0x1a3c36e4b4d870e 0x2e6e33d86d09717 0x10125cec16d0ab9 0x117c2b347718ee2) (w 0x19e418f86aa973f 0x274c3584ba18ce2 0x15cc33d85ab1747 0x20c25d2c6e30dbe)) (q (w 0x149c29f851f0246 0x57c5ad88c8974f 0x2ba42024b5b82da 0x2ea62a18a5c95d3) (w 0x72c46582dd1021 0x2d344644bab839a 0x2d361708257072e 0x1e925d6c54d0d85))) (q (q (w 0x5f42b84baf8f6a 0x2ece09083389763 0x1b725dac15f10e1 0x2de42d64bb78b22) (w 0x1834038846496f3 0xd8c5b14bb98c1e 0x29725b1c8cb1582 0x27141f44bbb89fe)) (q (w 0x238a5dfc6b7177b 0x15cc2bc8bc18dba 0x2f1609088c69787 0x232c56081d7177d) (w 0x2f1e2f38656977f 0x9f41334bc9855e 0xe344644bcb8726 0x95c58a815b0736)))) (q (q (q (w 0x179c358439b85c2 0x23845cb8a93179b 0x1fb43a8839a979f 0x445bf8bcf0fd6) (w 0x19ec4498b1501e2 0x19c434884ff0cf2 0x2354206807108ca 0x1ed43d28b768737)) (q (w 0xe5c5a688c90eaa 0x18341cd8a648f4b 0xe6e5b787fb0b6e 0x234c37187a511c5) (w 0xe6c209845f08f6 0x2f2c22b88d911aa 0x16dc33c860d00e2 0x224c3fd8b6f14ca))) (q (q (w 0x1e962f786548737 0x20423f5c0970365 0xda436147ed812e 0xc0e0fd830286d3) (w 0x8c2117c1f7045d 0x1724351423183ee 0x1a9e2e486a68d47 0x99a354c5c90d51)) (q (w 0x7ec182426783f2 0x1a962e486a4860b 0xbfa180c1fb0601 0x17244fa42ff83f6) (w 0x1aae2e486aa9127 0x180a2ffc5c50bfd 0x171c31846038b8a 0x27d60fd89fa8c63)))))) (q (q (q (q (q (w 0x1b624fdc5c915f5 0x7c412c46d98a06 0x17b62de85ec84b3 0x1a3222ec3fb08b9) (w 0x1704344468d8b82 0xbc60f982f08d13 0x1872177c1f305dd 0xff4264461d8b7e)) (q (w 0x13161fe84c48993 0x882263c3fd098d 0xfe420f422183de 0x16d60fa85b4883f) (w 0x2d22267c123099d 0xfec22d4afb87f6 0x89e004822687f7 0xa22dc6f10005))) (q (q (w 0x1bb400146f18de6 0x1bb639182028007 0x80a379c7250405 0x1ca410147238e4e) (w 0x80e39582028e4b 0x1012393c76b0809 0x1df421f44058ede 0x10fe3bd843e8e53)) (q (w 0x1c5231fc7d10c7d 0x1f4c38147158ffa 0x1ca63e987288e07 0x1c5a386c7b50e19) (w 0x1d9c38247178f6a 0x1c3e3b3870e8e0b 0x1dd2395c7f50f71 0x1fd439747678fea)))) (q (q (q (w 0x1bce3fb86f28e5f 0x1f02393c7f70e4d 0x1f94001476b8fca 0x1c8e3f287228007) (w 0x1c923b6c7e50ed9 0x1f3c20247258f9e 0x1dbe3d5878e880b 0x116a3bac7ab0f39)) (q (w 0x1eac3b8445b8f56 0x1cde3ac87368ee3 0x42378c7590de1 0x82400841f783ee) (w 0x7f60fe80108413 0x420f6c1ed0021 0x7ec00841f983f2 0x81e103801083f7))) (q (q (w 0x423acc86f0021 0x22f4008477b916a 0x1e3e45c80108efb 0x423cec84f0021) (w 0x203c00847ab9182 0x2600482168023 0x85a006c00d042d 0xffc2da400f801e)) (q (w 0x172436c42178b76 0x1b660368a908b6b 0x89a3dac1cb1675 0x14ac3b842278b8e) (w 0xb4c133452b8a66 0x1ee611682fe8a67 0x3d40fd842709b9 0x1f3e3a783888f83))))) (q (q (q (q (w 0x7ea1a1c34313e9 0xfa23e8c00d0012 0x121c32d47d38746 0x1fd63b283ea8fcb) (w 0x1d023fbc7a10365 0x28f428747fd88b6 0x1f3c38d480f8d6a 0x213e0af8b6c8f9f)) (q (w 0x19e2437c4f71625 0x21c245ac67309f2 0x46c37848b98366 0x1bd245ec1b5023e) (w 0x288c2ae48c18762 0xeac2c081630da6 0x288e3488b988b03 0x1372548ca1907d5))) (q (q (w 0x271435b4b1381ea 0xabc2f389c587da 0x2a0259dc65b0caa 0x2d26006800f0012) (w 0xb845a6c4b90ce9 0x18641578a9096df 0x2a462f786550cba 0x2dde50783d31789)) (q (w 0x2f161d281791191 0x2f2e59783e910a2 0xfea5e8c67b0ce1 0x156c2ae8bd38986) (w 0x203e08b880e97ab 0x23641b983791691 0x2f664db83e897af 0x1b825edc2e916a1)))) (q (q (q (w 0x9fc3184bdd877a 0x2d7a5f0c61717bf 0x232c1a68b6306c6 0x203e1ad880e96bf) (w 0x1f2a5b1c61f1771 0x9e45f1c61d0ee2 0x2f9e3df85ec97cb 0x17443314be98de6)) (q (w 0x3ac54045d18a1a 0x2a025f5c51f16fe 0x159c2b580eb00de 0x132c5f6c51f16fe) (w 0x2b6c0928a8097df 0x11b62368afa95b7 0x23225f8c15b0ad5 0x1a6c36e4bf387a2))) (q (q (w 0x2fde25c851e97eb 0x2f0633d867d1781 0x1a9a5fcc3290dc5 0x2d142ac4bfb8652) (w 0x68c072810a968b 0xc4292410b834e 0x1ac42f3865497fb 0x15645ffc7a31386)) (q (w 0x1b745fd86e29803 0x300e31a88dc97f7 0x1832602cb5b10e1 0x99c3074c0788f6) (w 0x21443358b5d0796 0x15cc2bd8bc30dc6 0x115c23c8c0096bb 0x30262db8b689803)))))))) (q (q (q (q (q (q (q (w 0x18342308b5d1801 0xe6c25c8c091772 0x234c46788e10ff6 0x301c5dc4c0191be) (w 0x19ec3fd8c0915a6 0x237c47188cf1802 0x2d2646c8b489803 0x131a605c1d71615)) (q (w 0x118430644c795d2 0x2d765e18b5d0cd6 0x2d22600cc011725 0x195456985f30d2e) (w 0x11e423d825d0c02 0x23645dc860d0c1e 0xb6c25b4c0d8ff6 0x303e2f986570caa))) (q (q (w 0xf2c5a4863911b6 0x1b8c42886a1081a 0x15cc2bd8bc317f6 0x2354467861f0cbe) (w 0x143424885aa9823 0x1e8c53387970f5e 0x16ac524850c9827 0x304c2ac848f092a)) (q (w 0x12fc5c98c111493 0x304646788d511a2 0x10341e58c0f1691 0x2fec3718c0f8d42) (w 0x18e446d861f15a6 0x15ec428863511ba 0x197c46788d50ae6 0x305612085ec9827)))) (q (q (q (w 0x196c60bcbab10e1 0x1adc1938b5e9833 0xb542f386df1692 0x204433d82db05ba) (w 0x129c5ff865b0caa 0x270c3d785ab093a 0x18d446e87a314ce 0x19ec60286de9837)) (q (w 0x1eb44028663180b 0x123c30685ab0b66 0x30762ac855b08ae 0x2d7c60fcb311691) (w 0x1b8c28386a10502 0x195c4708ad317f6 0xb745af4c218c3e 0x120420984b70a0a))) (q (q (w 0x179c32b86551842 0x238446c86b10d6a 0x270c6028c218c3e 0x301630f865f0f62) (w 0x16ac2d6849d1831 0x232c0eb88b89833 0x23241de83b710a2 0x184c36f8257071a)) (q (w 0x115c24b867b0cc2 0x1bec4e1855d1842 0x1edc3d88c050e42 0x187c60d8c1d1832) (w 0x3044609863511ba 0x197c47188cf11aa 0x12fc52448b991c2 0x235445c8c00980b))))) (q (q (q (q (w 0xfa446548b991a6 0x141c1ce83c716be 0x23845e18bfb0dc6 0x2f0e2bd88510ae6) (w 0x1aca600c61f11b9 0x2d7c4e182330bda 0xf1c1e5875f1692 0x1b8c5e185070d42)) (q (w 0x187c5698bfb1782 0x1efc31c863511ba 0x16942bd872710a2 0x233446b85730aee) (w 0x197c29b853b1526 0x16742094bc191c2 0x30463718bc38b36 0x73442888cb078e))) (q (q (w 0x21c4609c8d90382 0x2d7c19586de9833 0x232c1f583ed073a 0xb6c16e82d51692) (w 0x129c32d8811055e 0x30625afc5af093a 0x30444284c1b8c3e 0x2d6e46c815f16b6)) (q (w 0x1574610c4970365 0x18d446e861f16b6 0x1eb43cf87b70e42 0x30962d986689847) (w 0x21c2611cc2310e1 0x123c3cf855d16b6 0x308c5af85af0eb6 0x18d446e861f1836)))) (q (q (q (w 0x2a4c46988cf1782 0x115c2ac4b5b91c2 0xe6c2db84b90c1a 0x196c14086e296bf) (w 0x118423c847b04ce 0x2ee4606860f0c1a 0x236c46e85b70ff6 0x2f0646786390c6a)) (q (w 0x104c3158b5d0735 0x30365e088de96bb 0x238c46a88b916b6 0x2d6e3fd88de9173) (w 0xd2a583c4fd160d 0xc6c1e08bbf024e 0x15721a5c39d0642 0x19ec2478bff176a))) (q (q (w 0x19542f386df174a 0x2ed41a58550976b 0x9ec2f385f31692 0x184c32d86550bb2) (w 0x11ec24088510c1a 0x104c5fd85550b3a 0x2d4c31c88db160e 0x238446a88d90cbe)) (q (w 0x2d221a5c52711c6 0x2ed616d8b5385aa 0x238c467834b1819 0xd2e46988b91726) (w 0x197c30f8b0717f5 0x2d6c5838b5c977f 0xd2c2b98bbf11be 0x235446c88b91726)))))) (q (q (q (q (q (w 0xfa21a5c8e311a6 0x2ddc46548b983ba 0x146c07784e096b7 0x2e4e2108b5d8a46) (w 0x195c1fb85e71701 0x2e060e68bab1196 0x1b3436882790c39 0x6cc00c8bd4977f)) (q (w 0x30363e4861c97ab 0x108460dc5f10bbd 0x1b342f38ae4984f 0x10245c94c298d62) (w 0x149c2ab834b1727 0x8443534c2b9526 0x6540f186df05be 0x178c2d080c30486))) (q (q (w 0x17c45fd86570caa 0x308c20384090842 0x155c61581b90b5e 0x18e446d8a930cbe) (w 0x187c470853f1062 0x1fdc2ae419591c6 0x784428887102be 0x195440885f10696)) (q (w 0x16a42478493094e 0x238c30f8195093a 0x236c31a88dd0aae 0x238429f88310c72) (w 0x232c1748bf2832b 0x21c409381cd118e 0x198c33284b90a3e 0x10540d5849a97e7)))) (q (q (q (w 0x156425c851b10e2 0x1eec3b884591682 0x233446b8bf3042e 0x1fe44028baf0f0e) (w 0x116630c86cd0357 0x19920d5c67d0355 0x231c5dc82e90b66 0xf4c25888051192)) (q (w 0x204432d87e707a2 0x72c5d58b811196 0xe7433e8871039a 0x11640d586d10f0f) (w 0x1e1a0d5c67d0aae 0x200436686d10c32 0x6ae33e85570356 0x2b043598bc907d9))) (q (q (w 0x232c1d288c907ae 0x5b45ea89bc88b3 0x23241e884588f0f 0x224446b88710f0e) (w 0x30845a047878cfa 0x1b4430c87869583 0x1e7c52589c30d9a 0x1ebc3d887650e42)) (q (w 0x6ac2d787b70f5a 0x147a0d5c67d0c72 0x200c39081b5021e 0x2d1425c8871177e) (w 0x1dc43e487bb042e 0x123c249849f0eda 0x149c46688d70b52 0x78c22c45a98c72))))) (q (q (q (q (w 0x21c4560815f10a2 0x270c36686d10c32 0x1d94390879f1496 0x1edc3d687af0f62) (w 0x16a40d581b90b5e 0x18d446e81950cfa 0x2a4c29b853b0a4e 0x656470853f1062)) (q (w 0xcc0d5c127045d 0x108459385210486 0x195c32a8bab1846 0x18e446d88710c3e) (w 0x17c46098c228b53 0x236c30f88710b52 0x6e461145a98c72 0x155c2d485490696))) (q (q (w 0x1eb43cf8c1d0972 0x65431a88dd0c3e 0x1fb40da45a991c6 0x195408784b310e2) (w 0x236c21085f10a42 0x238c30f8c230c72 0x2b8a290c7b70e42 0x14845838555139a)) (q (w 0x12e42d4883116aa 0x6543d6879f183a 0x18d446e88e30c3e 0xd2a290c63911b6) (w 0x12740dc86550be2 0x148430f85ab0b5a 0x18d446e855711c6 0x3014468863911b6)))) (q (q (q (w 0x1c9c5f3434b832a 0x1ac435a84bd0482 0x1ffc3cf89c30ab2 0x12f42ac45218ff2) (w 0x18643e48bff0eda 0x127c29086cd177e 0x18e424e848f0942 0x10045df45218cfa)) (q (w 0x1bd43e287cd0bda 0x1ad413c8241061e 0x270c36686d10d62 0x16ac3d787b11496) (w 0xd2c33e85210b53 0x238444888cd11ae 0x65431c863511ba 0xd2e10b8664832b))) (q (q (w 0x1b743718409181d 0x18e446d861f17f6 0x15e42bd88e310a2 0x18d446e81950ae6) (w 0x10842ef41958cbe 0x1e1e2db8c268a43 0x237c3fd87cd96d2 0x111422086548fdb)) (q (w 0x2f043c388da939b 0x300c2ab88e30c72 0x2b060ca88df1526 0x2d1632d844b0cad) (w 0x19cc449832b02a9 0x99c5a4802905ea 0x49413d85f30bca 0x2a0432d8655084e))))))) (q (q (q (q (q (q (w 0x1184206847909b2 0x1e1c3068bb90736 0x18e446d8a650b6e 0x155c3f68ac10d92) (w 0x65446f8a930a4e 0x300c470853f1062 0x2e061f688ca9583 0x19724f4c42713d1)) (q (w 0xa40634bc985ba 0x6e42f28811005e 0x16ac2d68427094e 0x11fc23c87af1502) (w 0x2d7c3068a6708c2 0x104c31c88db0b6e 0x23641cd84cd09b2 0x65446f8ac10fda))) (q (q (w 0x237c3e6863511ba 0x1f360ca863511ba 0x2da43f6c5b71741 0x236430f87fb0812) (w 0x18d446e819511be 0x1f344688a490972 0x30245dc4b5f9582 0x237c2ab839b080e)) (q (w 0x23445af8a490972 0x1f3656081950f9a 0x15e447186351801 0x2b062db860c9493) (w 0x195c1218b271781 0x2d245b485f30caa 0x237437183cb0792 0x15cc2ab8a490c6a)))) (q (q (q (w 0x15e4471857b10a2 0x6563e6819511be 0x178a3e6c4cd0ce1 0x1a543e64a49844a) (w 0x2d7e09385228f9b 0x12da5e0c4210bc5 0x103432a8657176a 0x1ac42f38bfb0812)) (q (w 0x1b8c36e867b0652 0xd841014bb591c2 0xfac1f68307075e 0xb7416d88cb1692) (w 0xebe44888d7055e 0x143428880db0991 0x2f560d6887081b7 0x2f9e3fd85f1139d))) (q (q (w 0xf8c4658c1707ed 0x17cc4e689ce87c7 0x1a5422f8b490826 0x2994560827d0652) (w 0x236430f86e30dba 0x5dc231856c97e7 0x2e8426d8a8117ff 0x1fec5f38409084a)) (q (w 0x30065f985b711b2 0x12442508ae901b5 0x104c268839a95d3 0x10945404c0991b2) (w 0x17c45d089cf09b6 0x1c422f8c090812 0x21446008a651582 0x16dc5f988e30b16))))) (q (q (q (q (w 0xeba607c57311b2 0x169c32d881105aa 0x16c21d7c49d094e 0x1ea42c783af16f6) (w 0x233446b876d0ee2 0x179c1408656875f 0xec12787291692 0x1444087815102a6)) (q (w 0x6e45aa8831082e 0x16c201dc4a10b62 0xec1d7846f1832 0x1fc43b287930f66) (w 0x10243f987e70fde 0x2ed419484ff0a0e 0x187c37186dd17f6 0x23442b988e111c6))) (q (q (w 0x305435a403b9526 0xcc4177424f8d62 0xb7446583a507da 0xbba1d7c30b055e) (w 0xc2c1988b771706 0x2d6c5e5856a8b1f 0x144425c84c10b1e 0x15cc24885a70a1a)) (q (w 0x232c1e988c68b1f 0x21c446481cd05d2 0x16c425c856b02f2 0x1b3c2c787298cc6) (w 0x201452587b30cca 0x1fa43f887650f26 0x85c12787f30fce 0x1dc43df87bb0e82)))) (q (q (q (w 0x15cc46688d70e4e 0x214433e85870c82 0x15ba2c7c6190b16 0x23245e781790c0a) (w 0x1b3c5bb88cb074a 0x1ebc3d88a4b1386 0x2d6a3d4c61911a2 0x1ea42d88871039a)) (q (w 0x144425c8a9311a2 0x1ea654988d10a1a 0xe740dc834d07c5 0x1f9c36785b10d6a) (w 0x1e5c3c98a4b0f62 0x128420b87a90f2a 0x15cc30c858f085a 0x237c33e8a9311a2))) (q (q (w 0xec2c5885111c2 0x18e446d88d3181e 0xebc33243e3832a 0x1f9c3b2880507d6) (w 0x1ac410b88cb0fe6 0x13043dd874105ba 0x1dc440885e7055e 0x195432d850d0a22)) (q (w 0x124425084a70b4e 0x161c46688d7093a 0x2f5424d43af8cfa 0x1ca4332458f8a22) (w 0x1f9c3f888050f66 0x1efc3dd824f042e 0x233446b87270ee2 0x169e428867d0c82)))))) (q (q (q (q (q (w 0x19f44688b7708b1 0xfac5ad445991c2 0x179c32b82af08b2 0x1ec43b289c30d62) (w 0x2a4c46885b10f6e 0x30222cc8e10cfa 0x195c41884b70212 0x179c1a681330caa)) (q (w 0x1e0c4e186b10d6a 0x115c22f858f0826 0x43c22c81b90ace 0x105c28685110972) (w 0x23641d785a7085a 0x161c54988d10ae6 0x214447088df0cfa 0x234c607803b0b16))) (q (q (w 0xf8c0ca863911b6 0x1c9c3df824e8183 0x127460b85b08267 0x1ac42f386550cae) (w 0x1e5c3c987b10fce 0xec33e83e30182 0x2a4c4708c0f11be 0x654469863911b6)) (q (w 0x187c5f98bfa8077 0xec271858311c6 0x654469863911b6 0x16cc2ef403b8ae6) (w 0xec60140c18cc6 0x198c07084c48077 0x1f9c40280e18cca 0x229c3c5867d0266)))) (q (q (q (w 0x13543c3839a875f 0xebc3dd821687c7 0x27445f543af8ee2 0x159c2b5846308be) (w 0x117c306445991b2 0x104c2d9858f8c42 0x116425c84cb0cc6 0x1ecc2d88b551062)) (q (w 0x23643f387f1100a 0x109c57985e28b4f 0x15ac23181731502 0x12c432c47298ace) (w 0x99c3da827b1022 0x1b40ad817910e2 0x188422f86130ada 0x179c39484cb0826))) (q (q (w 0x10b425085a70d62 0x161c33e8851075e 0x233446b88d90b16 0xf8c46f850b0ae6) (w 0x18e446d863511ba 0x13fc5f743af91a6 0x169e30f8ad317f6 0x169c4718583075d)) (q (w 0x18d446d88dd07c6 0x65446988e10c72 0x2a021d7c03b0ae6 0x159c2b684d702ee) (w 0x1d061df800c8e53 0x280a3c1c47f018d 0x108458847a98bce 0x117c23184131502))))) (q (q (q (q (w 0x27a439447bf91b2 0x11645f784d70f7e 0x162c428863911b6 0x20c4293857311a6) (w 0x169c46e44598a7e 0x116447187298c6a 0x234c01d85730cbe 0x116647083af032a)) (q (w 0x237a3dfc4d517d9 0xebc29387bf08b2 0x65446985730076 0x1fa45258bbe8077) (w 0x19f43b681330f92 0x93c3b587c8875f 0x292c3f38459977e 0x12ec28687950f26))) (q (q (w 0x1244250849f075e 0x19f42d4867d0c72 0x17cc5a943af8c72 0x129c501865b1022) (w 0x1fc43d985ab093a 0x2b4c5da8bfb0d42 0x236c1d788e30c3e 0x224446688d70c72)) (q (w 0x234432f88dd11c2 0x307a2d4c03b0c6a 0xa0458588cb0782 0x1bc23b5c2af073a) (w 0x13040588093011e 0x1f1437a80c100ee 0x1ad412783070482 0x2e9436f867b0d4e)))) (q (q (q (w 0x1c1440289c30ed6 0x1edc3d687b103aa 0x127425985ab1022 0x2d144288a03055e) (w 0x166421685f1139a 0x238c30f8591148a 0x236431c83af11b6 0x238444888cd11ae)) (q (w 0x2374468819511a6 0x16a432f803b0c6a 0x4cc51e8ae880ef 0x23e24f84a10c72) (w 0xc3c12086f50f89 0x1ac435a824f04f2 0x292c3f386cd0da2 0x12e428687950f26))) (q (q (w 0x18e404784e30fda 0x99a047c4a10922 0x196c038839705aa 0x2df2049ca651582) (w 0x18e446d80931802 0x1ec42d6819511a6 0x1a143398ae90f2e 0x129c408808f0cf6)) (q (w 0x235c46c849d093e 0x23444708891119a 0x23745f988e30b6e 0x1dc46f803b0c6a) (w 0x654469863911b6 0x9042168be8811f 0x1ad45e78279061e 0x235c36686d10d62))))))))) (q (q (q (q (q (q (q (q (w 0x24e46d88e11122 0x17c4560845f1811 0x2f42060c9cf17ce 0x270c28680930972) (w 0x1ebc3d887931496 0x23c47185ab0f5a 0x10542db88d117e6 0x237c31c88db0182)) (q (w 0xec31a88dd00ee 0x2042047c19511a6 0x6e40318069018e 0x16ac2d68a81094e) (w 0x1ec42238441084a 0x2b0430b87970ff6 0x12e426d85610a1a 0x2732049c4150b6e))) (q (q (w 0x1fb41cd81338c3e 0x304047886f0126 0x236431c88db0b6e 0xec31a88dd11a2) (w 0x654469807711be 0x179c60b865c80ef 0x19ec569408f8d62 0x292c4e184588127)) (q (w 0x30633e87af0f62 0x21c430c8bab0cb5 0x23c3f48a4b0d9a 0x128424f80c10b5a) (w 0x23e33e88dd093a 0x85c5df840301c1 0x1c8c3b7872b0f92 0x90418782030dda)))) (q (q (q (w 0x1b3435886b504f2 0x201452589c30da2 0x16ac3d687af0f62 0x224446b867d011e) (w 0x236c1f188df0a16 0x23e46988dd0c72 0x27dc1a48033045d 0x17c42f18a030486)) (q (w 0x187c5228b450842 0xf8c04788e30e52 0x238446c863911b6 0x168a047c8dd11a6) (w 0x146a060caef02ee 0x18d404742418842 0x1de0ca80770076 0x23e3688a0b0b59))) (q (q (w 0x23241d582e9158d 0x56c0bb817d10a2 0x49c23188c70ae2 0x2e9c28f8b7f1502) (w 0x19f429f88310a4e 0x2efc50880e084f3 0x1eec3e5878b042e 0x2042187c771114e)) (q (w 0x16bc43884b30396 0x1f6c02487b308aa 0x178c3318127045e 0x17c42d98b110a46) (w 0x127c2098c270842 0x12e4265830f08ce 0x233446b88d904f2 0x14dc297853b0a4e))))) (q (q (q (q (w 0x190429f883111a6 0x49e46f85cb0cfa 0x9e63b887cb177d 0x302093c12716d1) (w 0xe6c23184070812 0x2e9c5bf8a8109aa 0x1b2409384d50f7e 0x234c54985270076)) (q (w 0xee4708077032a 0x148c2f182430355 0x10842f88b451622 0x23642d38a450b2a) (w 0x9f413340c18c3e 0x49e2b586e3072a 0x29144e68adb0a39 0x2fea093c8d9024e))) (q (q (w 0x118c09384cb0ac2 0x16e4306860f08be 0x2a4c293861f0182 0x238403b853f1062) (w 0xec471819511a6 0x146c0998a448183 0x238c06084d50f7e 0x2a4c29388d90076)) (q (w 0x300c03b819511a6 0x1de02282548077 0x3062f284450bc1 0x1b8a093cb850b59) (w 0xe8c60541338c3e 0x2b0423d8bb8832b 0x109c29141ab8b6e 0xe564e6851a861f)))) (q (q (q (w 0x280a1d7c7470361 0xe541f1c449089e 0x118c57743958c3e 0x2ee433586de8807) (w 0x15b407984de88b3 0x19d40ad8a328983 0x2c26e451d8ad6 0x43c5fb45a788ca)) (q (w 0x292c4e18c288b53 0x2ee42f885b88e53 0x280a3b5c61f1406 0x18e446d876f8be2) (w 0x564071810c8f7f 0x1efc46e410d82ae 0xec46a47bf8c6a 0x165c2c984128077))) (q (q (w 0x185c2438bde8f93 0x151c20947ef8c1a 0xd3433d86c08ff7 0x1d9452583e90da2) (w 0x12742d787b70f5e 0x1ccc12c48c99522 0x17bc46447338e46 0x23742fc8a029193)) (q (w 0x8ba470c49d094a 0x18ac36e4a91806e 0x178454885de9527 0x10842a385229523) (w 0x1b1428a8b08958f 0x2a442f08345045a 0x15ac2b686050bbe 0xfac5e28a7895b7)))))) (q (q (q (q (q (w 0x56c0d987190eb6 0xb7416d88cb15b6 0x197440882af1756 0x127424984a70caa) (w 0x18d446e85ef11c6 0x2b6e31c88db0076 0x135c2698b091601 0x177c2f080371502)) (q (w 0x13e45804a8191b2 0x277a574c5ef1732 0x181432a8ae909ea 0x15ac2b684631502) (w 0x2a42540c5ef11b2 0x17845c486c5068a 0x159c22f8412868b 0x2c2422185150a86))) (q (q (w 0x177c2f08037068a 0x9245a984b695e7 0x1814584c6570caa 0x1024206869f0ace) (w 0x2e6458086c515d2 0x2ba646c85ef15e6 0x13fc1f6834d0d81 0xabc16e89df1196)) (q (w 0x236430286570caa 0x1884258865496a7 0x16c45098b5296b7 0x149c30286571756) (w 0x13d43fd84de96a7 0x2d6c5a9856701e6 0x2ba429387b51022 0x2b6c540815b15e6)))) (q (q (q (w 0x18d446d88dd0bde 0x235401d88d90c72 0x2a062fc84128ff7 0x2b6e2a385430825) (w 0x1fee46987fb10e1 0x18a4574c06d04cd 0x1482579c60d0c2e 0x4ac18745218bea)) (q (w 0x177c2218b9696a7 0x153c2a6841296ef 0x12e45f88b6c8a9b 0x12442498a7296f7) (w 0x2b6c41888d1022a 0x1f24580854f0a4e 0x232c4648a790b26 0x20442438bab05ba))) (q (q (w 0x127425386550cba 0x17bc2b988e311b2 0x140c5804a738076 0x2e0253cc5ef1732) (w 0x1b04157834d17ae 0x1b34209867b151e 0x236430c84870c46 0x26ca5bec4fd0ae6)) (q (w 0x2df24d9c4fd0902 0x26cc32a865d1756 0x1edc3d787651496 0x29cc53c85270b56) (w 0x15cc47188d90bde 0x17e45804a738076 0x29cc5b44b7d8812 0x21c43fd88d51806))))) (q (q (q (q (w 0x9245a447fb91a6 0x195c34e86c50502 0x187c56985ef0dc6 0x1306260856694e7) (w 0x2e063138a990dc5 0x2e0e01d8a731805 0x1b8c5c2c6250825 0x1edc3fa88ca974b)) (q (w 0x12745a485b11662 0x304c1ce82af0502 0x1b8c32b86550d3a 0x187c56985ef07c6) (w 0x1b6413347f58a4e 0x1fd46014ba78c26 0x1b125c1c03b1706 0x2e0c5b44bab86f6))) (q (q (w 0x2e0e3fd887111aa 0xfb45a482d31195 0xd345a282af0492 0x1a7436a8c03176b) (w 0x29142fa86bf0d8a 0x1efa5e2c03b11b2 0x2da23dfc8d91366 0x1edc3b287bf178a)) (q (w 0x238442881c10b5e 0x2e0c2b98a450b32 0x234c01d88d90ff6 0xfa23dfc87111aa) (w 0x5cc2b547fb874a 0x234e1d283ea90a3 0xc2405082ed1565 0x1bec1f481b30712)))) (q (q (q (w 0x1b02176c7650e42 0x2d2a470c69d06ce 0x45459a4b4b88be 0x112c5804b83838e) (w 0x188c5a44bc58812 0x1b1434f8b0906fa 0x17bc5cc8b7d1602 0x18e431a88db11ba)) (q (w 0x17bc5804bcb91b2 0x2f2c46d88dd081a 0x2f2e46c86390c6a 0x301429888310076) (w 0x237c3df88e30af2 0x2d9c32e4bcf91aa 0x2d2440082490f66 0x2c2430c86230d9a))) (q (q (w 0x1b1433d869f081a 0x17bc5cc8b551602 0x236c46e88311726 0x236431c86351796) (w 0x2f3c46888e311aa 0x155c46a88e30af2 0x1aa2580c03b0f7e 0xf2c3714b558652)) (q (w 0x2ed25e7c6271797 0x232c0ef85af1426 0x2d2425982d31022 0x92424e84811612) (w 0x19542b986c50d3a 0x29cc2f78b990cae 0x300c01d88d50c3e 0x9243624a739602))))))) (q (q (q (q (q (q (w 0x2c0630f85fb0cae 0xb7a539ca7316d1 0x18d45374b0984f6 0x25c4384a6f8c72) (w 0x10cc0288768976b 0x2cc24d80b1007a 0x156425e84c3176a 0x224446688d71682)) (q (w 0x76c46c8adb08ce 0x3014468854b1062 0x1edc382803b11be 0x16ac3d6879f0f02) (w 0x29cc29387bf0af2 0x10ce25e8bd280a3 0x2ed646c89df0c19 0x19a434180dd07f5))) (q (q (w 0x2ed21fdc4330cc6 0x10cc2ad83fb0b66 0x125c059803d007e 0x1c143cf880500a2) (w 0x20443db87ad03b6 0x127425882af0b56 0x235c31086550cae 0x18d446e85ef1122)) (q (w 0x20c42a188d915b6 0x149c60288d10a96 0xec46f87bf0af2 0xe94585403d94e6) (w 0x146537803a807f 0x237450189b30fe9 0x29cc01d88d90c6a 0x21c401e88e300a2)))) (q (q (q (w 0xe6a01ecb6911aa 0x16dc2218b770a2a 0x2a9c3684051939e 0xe6e5c48a908167) (w 0x2e2a1fdc4db0cf1 0xe944644433948a 0x1c1608981b08d07 0x1efe243847d0acd)) (q (w 0x2da23fac4810825 0xf401d8a6f00a2 0x20462d9860c80a3 0x16ac366849d15c9) (w 0x22462bc87ad0ff2 0xd1246bc4810cb5 0x29bc46d83458b6e 0x20406248d98c72))) (q (q (w 0xec46c803c91b7 0x18b436f403b80a2 0x19c45898672807b 0x23662db852080a3) (w 0x107a46ec6210825 0x1bc457d87790802 0x156c010805b01b2 0x16e287850d0ab2)) (q (w 0x289a200c27f04cd 0x1bcc39d4779846a 0x13e420942c18582 0x19a4186868c8e77) (w 0x189c36f48e38cc6 0x29145fa841294e7 0x2c4e3e4856c95cb 0x143c2868021083d))))) (q (q (q (q (w 0x16e25f805a8043 0x1ec2448cbcd1121 0x16b4394c7af0e52 0x22463f3889096d3) (w 0x22443c988050ba1 0xfb22e8c4bf0cfa 0x1b425dac6b70c96 0x274c2d64bcd8cfa)) (q (w 0x2f4e393877697a3 0x1bd25eac4090b41 0x6d25ebc2b9057a 0x12745014bdf8242) (w 0x1dc43f0868897cf 0x2fb623d8af497d7 0x2fbe18b84ed17d5 0x2fce26686910ce1))) (q (q (w 0x2fbe3698bef0d99 0x104a1a2c5ef0689 0x2fd630f83e3160e 0x19724dfc9bf0f6d) (w 0x10342a84bf78492 0xc6c17f4c01880e 0x30262f98b309807 0x2bea57fc47b15fd)) (q (w 0x8b42f14afb88d2 0x214626d88509817 0x16c2607c4f509c1 0x1e643ed4ba39746) (w 0x10343158bfa9827 0x17dc1be86c4982b 0x3066121822e982f 0x143260ec4bf0a1d)))) (q (q (q (w 0x19f44ed4c1f897e 0x308e50f838a9843 0x1b0a01dc03b119d 0x26cc35f4c298d3a) (w 0x44c5964c2b8dba 0x30be34b86de985b 0x30c620984870ca9 0x1b12619c17f0ad5)) (q (w 0x13fc3544c3586f2 0x21a61cc6c1186f 0x58c2ad4c3b88fe 0x27762db89dc987b) (w 0x30fe01980ef03ed 0xfa620c3a511c9 0x26fc2d8403f8af2 0x11cc27783109887))) (q (q (w 0x62c0c4823b04ea 0x31160e688728623 0x2c2a5bcc58b16f1 0x23f2623c3b30b16) (w 0x28544694c4986c6 0x28644694c4b8af2 0x5940b486f09433 0xd7c1d683e8989b)) (q (w 0xfa418986d0989f 0xacc3764313875a 0x2afc4694c518562 0x5ac22d4c53874a) (w 0x15ec0ca416782ce 0xe7c1ae83e898ab 0x29b62588a6c86bb 0x315e15882b30405)))))) (q (q (q (q (q (w 0x316647b863911d5 0x23d4007800d112d 0x15fc2be8bd298b7 0x1e7c3c9805b0042) (w 0x15e4478405b897e 0x178c1518a8e8afb 0x231c31c88f70886 0x113c31a88f90c7a)) (q (w 0xbc1528c188aff 0x15fe2bf88ea854b 0x2da633e857916d1 0x2b4a5e9c00918b5) (w 0x17bc35d85b9180e 0x3066501861f17ea 0x183c62dc2a1118d 0x17bc47b85b90c76))) (q (q (w 0x23aa62ec6550cb6 0x23b462fc579180a 0x31743108adb11e2 0x149c47a8c1911fe) (w 0x301402d4c1991f6 0x19f444885790ba2 0x204c5e488e680b7 0x274441981db03ba)) (q (w 0x179c21b805b11da 0x16ac3ff89c30d62 0x15e45b487290d9a 0x23cc44a88e911ea) (w 0x23fc478867d0a4e 0x23ec30c86210c3e 0x204c16e88e680b7 0x9e417784ab074a)))) (q (q (q (w 0x199426184bd0616 0x1cac39e82170cc6 0x16ac2388bbf0f8e 0x15f436686d111e2) (w 0x1fc44028a4b0f66 0x19f435887e70fd2 0x190429388f311d2 0x196c32a85e711f6)) (q (w 0x23f402d86010b96 0x9e62bf88f51832 0x184c475863d18b5 0x23fc5fa8c1508f6) (w 0x23f402d865b04f2 0x234a02dc8f51832 0xf6443988e50392 0xb3c473881304f3))) (q (q (w 0x231c32d82af059a 0x310447342ef8c7a 0x186436783d507b2 0x1fa43b28a4b05de) (w 0x149c33e86b10fe6 0xbbe2f3863d118e 0x12ae5fa8a451829 0x1974261c2a30bc5)) (q (w 0x15f22e8c5ef0afb 0x23f425588ff05de 0x18f447b88c70ba2 0x16c47788eb0c72) (w 0x16e2bf88f511f6 0x12ae27f84f50ce1 0x15f62db858f0826 0x23ac14f863d118d))))) (q (q (q (q (w 0x104c310865b14ca 0x31642db85e50956 0x16e2bf88f500b6 0xa7e47c863511d5) (w 0x1ed4439405b80b6 0x1746293856d02b6 0x23bc439816d0f69 0x26cc29385d10e53)) (q (w 0x23c4258881311ea 0x984472863511f2 0x231c02d848308f2 0x301447d45d18c7a) (w 0x150c2f788ed139e 0x23e431c88f70a4e 0x15fc2e884130c6a 0xe945e647c791ea))) (q (q (w 0x239c47288fb0fd3 0x23f41ea83d91652 0x16ac3d78a4b0f8e 0x23dc24e85270af2) (w 0x13d431e88c70c72 0x18d447c8ad311fe 0x15fc2e8841309fe 0x23c447a805b1366)) (q (w 0x15e460247c791de 0x274447888ed1123 0x12da5b4c52711ea 0x9ac1764bbf859e) (w 0x6cc1c5823b013a 0x1c8437d88d307d2 0x275c1d287b70eca 0x239c43988e5039a)))) (q (q (q (w 0x15ac0ad83d507b2 0x231c479889511d2 0x127429388f10c7a 0x23dc2be88fb09ea) (w 0x23e456988ff0c72 0x174420984ff0c6a 0x23d402d89b30afe 0x16dc255405b8f8e)) (q (w 0x16e02d88ea85db 0x159a2bec321029d 0x23fa2e8c56d01e6 0xfac469839d0dc6) (w 0x77c2d887b70eca 0x98440988e711ca 0x11e425882af059a 0x1e9432b849d1366))) (q (q (w 0x18f446385270c42 0x18e447b85ef11e2 0x23d4475863511f2 0x12745c188728f8f) (w 0x129c5c14bc991e2 0x1974167881310e6 0x2b6c41988ed1792 0x17bc47887c70a9a)) (q (w 0x16c20a852711ea 0x18d447c863911ee 0x1f1e475863d118e 0x16c43db876504f1) (w 0x239c40984a703be 0x9e615782cd059e 0x149c50188ff0cba 0x18f4463863511f2)))))))) (q (q (q (q (q (q (q (w 0xf646194b8391d6 0xd4015814f03c2 0x10a44778005000e 0xd8c41989d116d2) (w 0x23ec33e86b5069a 0x23dc02d852705da 0x13f43e388fd0c72 0x15fc20984f50a02)) (q (w 0x23ac31e88c711ea 0x23fc29389d713a6 0x104c27e84ff15a6 0x23ac31a88f911ea) (w 0x2da62bf84b7093a 0x2e0c5b483d511cd 0x2e0e475863d118e 0x21ca5e4c2230bc1))) (q (q (w 0x2da44734b839706 0x18f446383d510e6 0xbbc47d4b6991d6 0x23f431c88f71652) (w 0x23fc5c184f50f8e 0x104c27e84ff15a6 0x18d447c88f50afe 0x196a177cb6911d6)) (q (w 0x18d447c857f8c42 0x175c150860e96d3 0x2da413c88ff1406 0x18f4463863911ee) (w 0x9e631a88f90c42 0x204c47285670e51 0x26cc23c84b104c2 0x1884600851504f2)))) (q (q (q (w 0x16c29388f505de 0x18f4463863511f2 0x16e47887c711d6 0x9e62d68a1d0ab1) (w 0x69a177c8f517a5 0x2f82072c1a301ca 0x104a394cac10b6e 0xbb45bb87c7889e)) (q (w 0x27c41fd4a1d8b6e 0x1a4c3394b69912e 0xa0432d4b8385ea 0x2f860af81b297a7) (w 0x15aa0eac1d51099 0xba43324c05948a 0x198c555833a9833 0x1afc362867b069a))) (q (q (w 0x146c61f85229867 0x82c1628a889883 0x317623c84b698b7 0x318620984fd0ad5) (w 0xfb255fcabf07d5 0x303c2914a319462 0x318e07681fa981f 0x15c42b684f70fe9)) (q (w 0x319618f82fe8feb 0x10aa633c6790ce2 0x31a6292851f0886 0x19e2635c4d50cf1) (w 0x31b626a8671063e 0x135463682ff0cf1 0x318658f8c6098df 0x8ba518c3551461))))) (q (q (q (q (w 0x31c62ef85e5048e 0x31ce1d181d307d5 0x183252fca5f0711 0x178a200c6170802) (w 0x2c646304c75889e 0x10842094c778a3e 0x1b7c24385a098f3 0x2a743334c7b8dc2)) (q (w 0x31fe174866698fb 0xcda546ca8d1329 0x16ec5594c8185d2 0x111429145bb87fe) (w 0xc42f24c83889e 0x1084630402f805e 0x148a630c5250a3e 0xad44694c858842))) (q (q (w 0x137e27b84de990f 0x622644c5ef0bc1 0x1f4207cc16101f2 0x17141cb860f0c4e) (w 0x2c5c35f89f50632 0x2b6c02841618d86 0x185c37085c70ac2 0x19cc1cb838f0c1e)) (q (w 0x1b021c7c68f0ce2 0xbfc4fa82150f8e 0x3d40b0838f0f8f 0x58634786730ce2) (w 0xc6c30a839305fd 0x189436e86df08f6 0x189c1dd86de871f 0x27d418c85c50fa2)))) (q (q (q (w 0xe4e3618b170d7e 0xe3c1c984ab02c1 0x1a3c339867101ea 0x92432e863082c3) (w 0x113c360837f0416 0x171c2a6841313be 0x2e0c1e8860f0c2e 0x3d40b087c7072e)) (q (w 0xe3e25586730ce2 0xe4e307847d0c2d 0x24ac4d380971649 0x254441289131112) (w 0x255c15f8c528c2b 0x18d448247c79036 0x1794213855293bf 0x8440fc82670456))) (q (q (w 0x322e07a839705fe 0x98c63885150851 0x18d43e34c8d800a 0x6e430a89df14aa) (w 0x95c1708c8b029e 0x32401a831d13ea 0x56c01782a10056 0x8ac2f287c10ada)) (q (w 0xbfc108826703f2 0x99c1ea80f5072e 0x122c31085ff191a 0x101c243848308fa) (w 0xe5c17f8211041a 0x17fa30ac0f50726 0xa84154865b0bca 0x11e402882670a2a)))))) (q (q (q (q (q (w 0x1854306845f08c2 0x27d410682110d82 0x101c1c9839705fe 0x19c407a8161071e) (w 0x202a1c7c4ab0ce6 0x206a04cc0990146 0x26604c887b012a 0x33a2ffc1210a1d)) (q (w 0x72c40b46158106 0x216a3e3c92310ee 0x322e482887b02ba 0x244c444815d10cd) (w 0x323e2c585ac991b 0x31c2648c6230c1d 0x324e23280050852 0x104c5f984d107b2))) (q (q (w 0x185c1c98c91160a 0xc643e889f504ba 0x1afc2e28b170d86 0x19cc33880f5071e) (w 0x33c4f787c6960b 0x4845964bf38372 0x27d41ec89b4992b 0x17d4339867101ea)) (q (w 0x27d412e8c91160a 0x2c5c36183190fa2 0x3d41c786bf0b8a 0x21da1c7c6730ce2) (w 0x1df2582c91d0146 0x1df64c8800d0012 0x243c00680091135 0x3266442800c992f)))) (q (q (q (w 0x1d6264dc8850011 0x325a64ccc9b1932 0x3c64c4c97801e 0x140c3534c99910a) (w 0x227a64dc6e30dbe 0x249c004800d001e 0x19cc45a8892993b 0x2f465e886b4993f)) (q (w 0x91418c83410701 0x328606084288683 0x1782651c5b70bc9 0x13dc26e4ca58b6e) (w 0x2b9e57386a6994f 0x183a654c62d18b5 0x1a92655c25b0c4e 0x12b44a846a595ce))) (q (q (w 0x15ec4364ae7894e 0x15ec42a4cad8af2 0x187c32b4caf9216 0x32ce26c8c689963) (w 0x32b442f858b12f1 0x2bae5758952995b 0x22265ac68f0dbd 0x32de06280cd090a)) (q (w 0x179265cca4b0ead 0x19ec5a64cbb8b66 0x2a566568a94969b 0x32b605480a70eb1) (w 0x12d265ec1df1101 0x32fe241844b0c9e 0x1682660c27f1931 0x140c5e18481148a))))) (q (q (q (q (w 0x331631186129987 0x2202663c25b1921 0x103425b4cc98af2 0x333612486569997) (w 0x19ca667c4a50b5d 0x2a1a668c3250632 0x17f42f085df0882 0xb5416d8c9899a7)) (q (w 0x335e023815099ab 0x90c1fb4cd983ce 0x22d42094cdb848a 0x187c5fc8ad299bb) (w 0x1b7c66186e297f3 0x337e2f786569987 0x21c25e9c62d17a5 0x21ec1628ce18c7a))) (q (q (w 0x2e02671c62d168a 0x338c25b8c5d0902 0x157422b8a9899cb 0x58c2d787ad0f3e) (w 0x5fa673c1d70af6 0x159c6028ce980de 0x14fc43e882f099e 0x195c2f38ba30a5e)) (q (w 0x13e433d888d110a 0x21fc57285910dba 0x220420981d719ce 0x213443b8ce50962) (w 0xf2c14083c510ea 0x12746718cc30776 0x1b7a671c62d110a 0x339630f869d0772)))) (q (q (q (w 0x2c04673c9b31405 0x339a675c5fb110a 0x2f9c2d84ce7910a 0x195a5f3c7630f66) (w 0x75c5f383eb055e 0x1b8c1ce83bd109a 0x33ac2fd85270c3e 0x2f9c1e8887697cf)) (q (w 0x339464c8b011102 0x339630f86de97cf 0x33ae34e86c70642 0x3f421a8531098d) (w 0x16bc2d682e908e6 0x30f407c818b0312 0x1e7c38a87b30712 0x1d6c3ae87630e9a))) (q (q (w 0x21341d1816307d2 0x15cc5228bc310fe 0x21cc44081dd15a6 0xdd41b38877105e) (w 0x21e4442834d06e6 0x1b0c2fc869d1106 0x2c0464c869d19d6 0x2b4a07ccbe710ea)) (q (w 0xabc32d48838d76 0x1b7c1e0887718aa 0x21fc42684130c56 0x29145e189b309fa) (w 0x1aec64c88811106 0x21d444285fb0bf2 0x220e07c852717ce 0x2f9e4418ce701f1))))))) (q (q (q (q (q (w 0x22040ef8a2b0b61 0x149c4428cc3073a 0x202c43b8449093a 0xabc66a82d90ca6) (w 0x3e464c8cb11406 0x1a7456940f99106 0x104a07ccbe701f2 0x5e42b546538966)) (q (w 0x28ae1e486e09107 0x2e362db8b8d071d 0x202a5f3c5950db9 0x18dc4384cbd997a) (w 0x33ae44483db19cf 0x21ea676c57910fd 0x110c4e74cef8c7a 0x2c2004cf1889e))) (q (q (w 0x33ce112822305fe 0x19e43498b6b1932 0x178267ac5b70ce2 0x33cc2f04cf78bee) (w 0x9fc5b58c990be6 0x16dc56086170e52 0xa240d2884c99e7 0x186431885810516)) (q (w 0x180c5484cf9911e 0x294a67dc20b04b6 0x99c11185e10be6 0x33f603885b71932) (w 0x1194371840d1741 0x11142148c610356 0x82c13e825b1522 0xbec07880ed19fa)))) (q (q (q (w 0x221400380f505ee 0x33f603886090b6e 0x1b8c32d82811931 0xf6c1334cff8be6) (w 0x33fc3018d018416 0x2e84028869705fe 0x119420684790f82 0x2e5c30488850356)) (q (w 0x33f43ac8425084e 0x33823e0c5b700e2 0xbfc6808c9904b6 0x104c26886710d32) (w 0x1d6421287c108be 0x21ec2db888519fa 0x13721cbc39700e2 0x1d623e0c429000e))) (q (q (w 0x1f0267ec42709b2 0x1d6267fc41308be 0x101c2128bb909b6 0x19e445a8cfd19fe) (w 0x22143048071072e 0x118c3ac43978b6e 0x169e2d38d0189b6 0x2e84681c61f14a5)) (q (w 0x102421084250b4e 0xe5c1c9860f110a 0x31842144d058b6e 0x341e00380f101da) (w 0x2e5c1058c910c05 0x341c3ac8427044e 0x134433886990d2a 0x104c45a860f08c6))))) (q (q (w 0x22141cb83931a0a 0xbe45484d078b6e 0x180c67c887507b2 0x21bc3078c991922) (w 0x22141c98413116a 0x88c6704cf98b6e 0x82c31885f30bc2 0x19c434c850719f2)) (q (w 0x1bc21484cd0f9a 0x341c43f8465000a 0x183c1c98d050826 0x16dc4428457072e) (w 0x1a64679439790f6 0x22d426687cd0ce2 0x679c5b7081a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(16,846849518089030855946956030024),(23,127008760782983),(29,1425454),(30,1139544862318100653),(31,309514329630174497402702397472),(40,9003105606939157643476),(45,14564114486),(59,70124486732194071539032209),(71,37783211944482009621430304),(73,139104395952245),(76,9664061455),(89,37783211921949166198521888),(96,127008761258150),(109,846853145309220565352855535686),(112,916177787583101432530488442964),(114,8117414157133615882380),(124,1139547611097038878),(133,544757697290793403921059741836),(134,534854176828936409132123234440),(147,29319845722928921511723030),(153,139104395952316),(176,1139547611231699126),(179,122407096840658888262115334),(192,119859250954395),(193,7822338331537795268742),(202,29319845722916825340444701),(213,1094504467327066330),(234,702614870398582801),(246,80273610948643),(251,91819019944070),(252,94018043199622),(253,98416089710726),(254,124804368777350),(257,14905419600110310195234),(258,92918531571846),(259,95117554827398),(260,99515601338502),(267,23757373539),(272,10847144907794660253702),(275,623993417178057513059625566343),(279,819750800968704134),(280,1035927981531652230),(288,1040450275608510665),(295,931039717331005828323848421448),(300,1342097980676988938),(304,129755929600175),(307,837765199746654346),(316,29319845736440270149992480),(335,16107618358),(338,100067437764751),(352,2271877479334687806636249575604240),(374,133606166700245),(375,819754099772031030),(376,11289920815357093109778),(383,837769598330101906),(384,1089973376620331187),(385,1089973376486105234),(386,1089973376620322962),(391,1040450275608019079),(392,212523165492200682788326650029407069528578917757329434),(393,114859759342597481028821024),(416,1116998273120755879),(417,837771247530205330),(418,9187573055923462799534),(421,13652184952592550117426),(430,11806208973589042167833),(436,1121530462130938039),(455,1121530463943147702),(457,15168282794),(458,1139543211306008777),(459,9150679562276606369822),(461,75264192600716640590938286),(471,29319845686869884500394006),(497,139104395927753),(499,11806479192865622130736),(509,1094498968963268755),(512,1017924578943811722),(513,1094495120403939467),(514,14794739153262386675778),(527,12027736546106405347334),(537,76473745663678469782593736),(543,124523196739434889154707464),(556,76473524271214491130757308),(557,14942159955973048975366),(558,1486230763086635018),(566,32946106614362808659296262),(597,133605831155925),(608,8929215044004330766538),(609,1044962120431968431),(610,12470404365078758055954),(611,2312442308819152052944432278290450),(612,12470512453668838203410),(615,118211795427475),(623,1089992620221554834),(651,73752592532275843088703636),(654,777500098112323837167787278395),(656,1121523315976626377),(661,122408203798455938494070850),(665,72844901912760708811284618),(678,1121521666105114777),(690,8080646800015419990166),(702,57128423418805974448898184),(703,132505111470256),(704,4612172457219889520669),(710,2028478672963555933725056765018140),(711,132506319544525),(723,601703544446414055199856443422),(724,118761684885527),(730,136355885326525),(732,16242229475),(733,245127845437653925773738852358),(744,120960977551507),(758,13282160193960348811304),(767,12617969311018801094687),(768,74962293209726508034818248),(769,1117024664621220008),(778,62871706577752443885592712),(782,1639371844329504812),(792,1135039063399170220),(799,1819515828954578990),(809,8892357580805304320145),(831,13872496542212319518776),(833,5050916748228279694518374927654944),(836,13724918087124272185396),(837,2515308503280075497729613917339700),(838,13724936103172250435636),(849,1135043461982863572),(850,9150688575525389566132),(851,1117027414004367540),(852,1135041812513849524),(853,1135043461982617780),(876,15838961803),(884,14351864145614343323654),(885,13651153631026661179442),(886,14315123789751604543522),(887,2312442300355490579888528234397714),(888,15089733908562725388294),(889,14499591230488700059682),(890,15089887040847405711394),(891,3449143),(892,3514655),(893,3547451),(894,1860050425496748082),(897,3481873),(898,10551785325735635533849),(902,3514649),(903,3547417),(906,3416349),(907,3514653),(908,3383583),(911,1121530462063755417),(912,3547423),(913,14647165183078376472610),(914,14794739135668052885538),(915,14499591248083033849922),(916,9298253519815964197066),(917,3187043),(918,990912324880752787),(919,3186983),(921,247603725590029681966163705866),(923,3350827),(924,3383599),(925,1103507267192979656),(926,3186995),(927,963869287847886934),(928,68915893012521213693763723),(929,3383607),(931,1292586425543950368),(933,3547447),(934,3383611),(935,3416379),(939,1711498158918041660),(940,80273610948638),(946,3547457),(947,3187015),(948,2028448957264014187361744988487686),(949,76473487400244341647179977),(950,14647165200672710262850),(951,1139543212379734217),(952,14942313105852063088706),(953,15052993570294320398402),(954,3318105),(956,16617053857906804222948496783695994914),(957,1035908187906162790),(958,8929034874177625145458),(960,3383631),(961,62871706699349633019265160),(962,3481935),(963,1094507216106086601),(965,3187027),(967,1080944184179867760),(969,3383639),(971,3449175),(972,3514711),(974,702641815480746012),(975,3383643),(976,2842911),(978,1121528814205984976),(980,139104395853929),(981,1116972981198831736),(985,3514721),(986,3579064710499651502097),(988,69822329082286605218234503),(991,130306826453197),(992,8043744303020015943879),(995,105562780467233),(996,1026942225773822109),(998,1139544311555875029),(999,1292566082363998234),(1000,8412526043962317013138),(1001,11806208973589243494429),(1002,977373487780929670),(1003,3416435),(1004,3449203),(1010,1085489020191482032),(1012,114852565094406981989965883),(1013,10551893412126692425745),(1014,76171477315283916290687186),(1015,1135039062661112010),(1018,8412701700842472407194),(1019,1562766664964194318),(1021,11806479192865622130720),(1022,11326598117525976858630),(1026,3383667),(1031,36574286084332234618626073),(1032,15839346787),(1063,86441553801710807428620317),(1064,1094495670428213395),(1079,133605831188693),(1089,990912328639144093),(1096,37783175050993312446734415),(1097,1135043461982617785),(1099,819735405792378934),(1101,837749804301860922),(1103,864771402066083904),(1105,80273610948686),(1107,14315123807345938333762),(1109,981864992377716826),(1111,80273610948704),(1112,36574286156372784414244886),(1114,133605831123122),(1116,11806353092076122865689),(1118,8296213655892576140887563882840074),(1120,1012672734756945604285477224482),(1122,1135006073687965820),(1124,5050916748228279694518374927663136),(1129,11806479192865622065184),(1131,1085497267401105584),(1132,1121529913381937353),(1133,53199119357155448965939336),(1134,1085497817626738888),(1136,1139547610493149365),(1137,921139219441970303187357958226),(1239,16644964472),(1240,1884273),(1241,125359158403281),(1242,16108011694),(1243,2629919),(1244,1445673074652561430),(1245,1117024659184681049),(1246,10551947470165694996502),(1247,1589806406348177440),(1248,1292568830941724704),(1249,3449209),(1250,36573843362462369216593952),(1251,1445722008624889912),(1252,36574286156377732283760672),(1253,837722313356206107),(1254,132506990485703),(1255,133606233923782),(1256,1026940026482163865),(1257,3088737),(1258,36574286124865180886564896),(1259,12986944725439260139551),(1260,2892063),(1261,36574286084320138514333728),(1262,74962367014717751138255046),(1263,12483174458),(1264,8855419025868775497821),(1265,86441553801713007995387935),(1266,708131022280062442320593084447),(1267,8855139778499468304443),(1268,1040450275608043655),(1269,10551947470165694996494),(1270,86441775180659589822799886),(1271,79169199546399),(1272,1094477525801844870),(1273,11437526296992653131814),(1274,837771247731761298),(1275,118211527385238),(1276,10551974489564368805902),(1277,134704738697353),(1278,139104596893867),(1279,2629947),(1280,309514328670813196232205615135),(1281,139104396050640),(1282,1121523864993988761),(1283,1139547611231568050),(1284,19647258394216945615552526),(1285,3121505),(1286,1121530463808848073),(1287,12952387614),(1288,3121523),(1289,2892097),(1290,1445708812874547232),(1291,29319845686888028388589600),(1292,309517654212968340240143351840),(1293,707150362641645626),(1294,8966158076695654613196),(1295,2842939),(1296,2580767),(1297,9187573055923462799573),(1298,1134987379708313724),(1299,2028448957264014187371642338213922),(1300,1094495120471548102),(1301,1139544860908757149),(1302,1139536612692541596),(1303,2629943),(1304,19647073926779507122053142),(1305,1414228693312036890),(1306,2810167),(1307,1292563883072208918),(1308,2810143),(1309,26599578080272879938953242),(1310,3088727),(1311,2547999),(1312,963870386218524806),(1313,9150548936445525671993),(1314,1139536064883155144),(1315,1117010367546597430),(1316,1044962120432017577),(1317,3416445),(1318,75263602133733207933354120),(1319,1116998272918749241),(1320,16980418748),(1321,1966110),(1322,12885827648),(1323,16107700288),(1324,1139547611231617208),(1325,986407080079573139),(1326,1035946675981140168),(1327,18136064262251954405949466),(1328,18136064257745605194104854),(1329,1139547611231699122),(1330,133606502359210),(1331,3416411),(1332,2842967),(1333,1139547611231748312),(1334,1139543210634641553),(1335,1121524411997478958),(1336,121508719665298),(1337,139104597016749),(1338,1884190),(1339,1134992872366907451),(1340,623997044361412295409798979800),(1341,12885426223),(1342,12886327360),(1343,19647110820264355939139598),(1344,9187564044325960188108),(1345,15436791894),(1346,16309330130),(1347,132505111175335),(1348,74962293209726508034556072),(1349,1035930179346415643),(1350,15369437304),(1351,132505715417264),(1352,8560329705972183711912),(1353,1139544862318362829),(1354,138553096110173),(1355,72846304000435343800713352),(1356,13557538989),(1357,11806208971939372072977),(1358,3039547),(1359,6494024117452704669832),(1360,3039553),(1361,1445719259778662450),(1362,7084382987553988771984),(1363,1715907196183052320),(1364,8412701704141611303112),(1365,3039543),(1366,65289669010057027776749704),(1367,3121463),(1368,9298280542513307254996),(1369,2028404384168011861222355525255174),(1370,1693481561117065272),(1371,13872496542762679066649),(1372,1135043453391888414),(1373,1441255788969918496),(1374,1116976274834137143),(1375,19647258443765338347929626),(1376,133606502359242),(1377,6863008486290155315225),(1378,3121467),(1379,1121523315238314134),(1380,15167873163),(1381,1085497266260017296),(1382,11806461178466844147744),(1383,139104396001450),(1384,111834973429807369564209202),(1385,139104597450972),(1386,864757652734271518),(1387,13651108582383788974135),(1388,1445686270402904086),(1389,1121521666105204940),(1390,139102986403957),(1391,139104060407989),(1392,11585073225236054728730),(1393,1085497268072218825),(1394,76473745632148873740386504),(1395,131947905556497),(1396,837765199746654363),(1397,1135040155125456974),(1398,9150449786876590481433),(1399,1094495120404332698),(1400,7084252354570109820987),(1401,8338851670303486361755),(1402,1026942225639637192),(1403,70125667395848190443806784),(1404,1103507267595632840),(1405,24483625877060404436353030),(1406,1026940026280837319),(1407,1026942225236975816),(1408,1139547611097399465),(1409,13872496542762007986201),(1410,105557411618831),(1411,139104060383445),(1412,7084346957107501006992),(1413,29319845722916825407553568),(1414,12987016787981636993041),(1415,1094495120471548054),(1416,8412683683694915035271),(1417,8412701696994047139994),(1418,1094498968963555482),(1419,136905573990569),(1420,118211594494102),(1421,1292586425544015904),(1422,29319845722898681519357974),(1423,120410617782426),(1424,10551929440923711389721),(1425,27808651491856696322809878),(1426,309504657042854804172140847118),(1427,127007620407462),(1428,134156727935186),(1429,1139544860908822701),(1430,16926990841650492131688462),(1431,11806479192865420607517),(1432,1085497268139204777),(1433,1121528813870252208),(1434,29319698144468883111936022),(1435,29319698112917294823981078),(1436,29319698112917294823981070),(1437,596758433233301074223644999712),(1438,10551803340134145040406),(1439,68916704768357243251392650),(1440,12765709902292852490266),(1441,29319845736440270149648410),(1442,132506990485680),(1443,900821639964467334),(1444,810743601982406702),(1445,139103389311181),(1446,133602609111123),(1447,1292563883072307222),(1448,16926990841650492131721238),(1449,1040450275608289415),(1450,1135041812513849533),(1451,29319845686869884500393998),(1452,12986944725439193096224),(1453,132506722082961),(1454,8929206035155875692742),(1455,972895730301067417),(1456,55616491349509745386070151),(1457,1139543212044271820),(1458,309517654397557380915957006361),(1459,1585381974309830688),(1460,601707171482019217629267410998),(1461,1094477525802115206),(1462,10551929453568162258970),(1463,134156726722611),(1464,1121523865061089449),(1465,37782916774041237999468570),(1466,104576695519583047600529439),(1467,1044962122311344342),(1468,37782510927659966457446429),(1469,708168201471382084932696539167),(1470,76171514204273961640591561),(1471,118761685926023),(1472,139102986518701),(1473,1121529913046163637),(1474,1139541013155184840),(1475,1950088878576943126),(1476,1121523315976634537),(1477,1139547611231781084),(1478,1121530463943188665),(1479,1121523315976364201),(1480,1121529913046130869),(1481,8929264583050610270409),(1482,8560329705974331408583),(1483,1044962122311319752),(1484,1121530463808970968),(1485,1711502556964552764),(1486,12765561280205473407007),(1487,120960977617101),(1488,76171477315282266889027794),(1489,36574286156395326617550880),(1490,9335079442972581363900),(1491,8707773032181896937627),(1492,9187514494833447813320),(1493,1121523865061171353),(1494,1121530461929537689),(1495,3514715),(1496,986403780672577675),(1497,11437373169657520209951),(1498,931027628072796158036596424736),(1499,1139544861982810325),(1500,129757540466892),(1501,9039940542243771400392),(1502,1697892797673570336),(1503,8892272008013733568687),(1504,1044962121573015718),(1505,1139536064882999453),(1506,76171514204266814009647305),(1507,132506990280809),(1508,1044962122311000233),(1509,1139540462862180509),(1510,14020088512500852293692),(1511,139102986281117),(1512,36574286124867380446691360),(1513,1139543210836074669),(1514,995415378108162204),(1515,123616834470152191827386402),(1516,1292568831210225696),(1517,284744042757759830836367278102),(1518,1139544860908806301),(1519,10551929453568162258958),(1520,10551947455322220896270),(1521,277331515718236839119298248748),(1522,277331515718236839119298248765),(1523,1139544861982810317),(1524,2271889873848535090615370251567138),(1525,2434178864865468816033824912195636),(1526,1026942225639629000),(1527,517249969341432039186687935647780430217282),(1528,120960977616923),(1529,62871226962395530910769183),(1530,1139543212178481356),(1531,1085495067505270953),(1532,139104395952309),(1533,9335169527061367455956),(1534,968389378673074311),(1535,120960977182859),(1536,136354006221005),(1537,851282596369686674),(1538,9335079442422691332250),(1539,129757540491469),(1540,1085497268072095913),(1541,1044962120432017543),(1542,1783487032405360684),(1543,73148055835491134084399250),(1544,9335115476166841434269),(1545,3039575),(1546,9335169527061703000269),(1547,1121523315305160857),(1548,13651113095330338922551),(1549,1085494518957547718),(1550,12618090910408166268950),(1551,12618090910408166268998),(1552,309521584070535900715876286496),(1553,1562782060006162458),(1554,1666456664415027250),(1555,1085494518957662409),(1556,1139547609419415733),(1557,76473745668182069678473425),(1558,16926990841650492131713038),(1559,1139544312226742453),(1560,72846340947973834312122568),(1561,5050894460773731803735194545209366),(1562,1121523865061171369),(1563,1135041812513890484),(1564,76171514204269013099806900),(1565,914325292021031050),(1566,12765561280206010277917),(1567,116009685147786),(1568,972895730300936330),(1569,29319698112935438443741216),(1570,819708462857895969),(1571,37782510927659965920575517),(1572,9150404751430072582169),(1573,309514329630138468605683433504),(1574,123615100291544634567647238),(1575,11806479223652350337056),(1576,117269494144196338226946082),(1577,37781330205425513064038426),(1578,29319808829428677921341469),(1579,122105197422654854925770786),(1580,15436529718),(1581,74962293209726508034547885),(1582,114912589840528),(1583,450647957474929413375727951926),(1584,69823878784448976383066262),(1585,98416425255046),(1586,1103484175502434450),(1587,8966135548799832473746),(1588,1035946125889290374),(1589,1094498968963571890),(1590,1094498968963571893),(1591,73450582456316567458594962),(1592,8523413684433464967302),(1593,11806208973588706598929),(1594,1040450824424702118),(1595,8412701704141543784598),(1596,8523422700980582056135),(1597,9335151499467107565724),(1598,1418697662014308402),(1599,13651113095329265180727),(1600,11437499272096421175334),(1601,128107534688406),(1602,1040450275608436886),(1603,96718677547955175890878481),(1604,1121528813870399654),(1605,102265051004955),(1606,1080966175620202523),(1607,12987070831177165439005),(1608,132506319167658),(1609,4685796233235646154122844997861550),(1610,26296202859679909463449614),(1611,8412553066109837049914),(1612,98967590600734),(1613,9335169527061367193780),(1614,864790096045736000),(1615,9298276039463032791218),(1616,8523413693230698774662),(1617,133606166544550),(1618,133606233923750),(1619,995415378779332754),(1620,76473708761179824573505709),(1621,139103388950701),(1622,788210208870621214),(1623,837755298839748666),(1624,139104396050608),(1625,8966153565944704819334),(1626,1139547611231781052),(1627,435806883542358030672054009992),(1628,1878131345130750012),(1629,127006881923171),(1630,79169199546398),(1631,15906709713),(1632,1067452079210299422),(1633,9335115476167445512380),(1634,132504708554922),(1635,132506319184045),(1636,68725718605854),(1637,117112015749264),(1638,1085497268139139241),(1639,12987016787981905813536),(1640,133605830893749),(1641,1085494518957547689),(1642,1085466478122246174),(1643,65289410570967669760229521),(1644,65289410719586457463455889),(1645,869298093518282912),(1646,8966144564796388343986),(1647,1121528814205984944),(1648,11677589534),(1649,1139543210903052318),(1650,139104597450940),(1651,11677868062),(1652,914332989407846546),(1653,16107626526),(1654,981853444753825822),(1655,385054),(1656,133606166700233),(1657,73450766905741807606349854),(1658,41377150566330968108678787902374723614),(1659,1121523315976249510),(1661,614090803558139179633424572587),(1662,73450766905740707893428254),(1663,68916667879376543750357191),(1664,8966104024153337151518),(1665,16980484126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568132,get4 s2568132 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568132 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x185c43d826319c1 0x2e82670c5b7072e 0x109c67e8cf3170a 0xe5c56085b7110a) (w 0x1f043128ba0970b 0x2d923e0c5b70826 0xd6c44088770af2 0x21cc0aa882f07aa)) (q (w 0xc6418e887504ce 0x223c11382f505e6 0x185c560827f0c32 0x16dc45a82ed081a) (w 0xac01a87c11a06 0x21fc6708b850852 0xe5c560888d110a 0x1a6434a82268f83))) (q (q (w 0x89e20684d10ce2 0x89c209858f14a5 0x2b0413f88850852 0x1f042db83970c2e) (w 0x2bbc0368b84844f 0xe5c30b87c1044e 0x1b542b742278b6e 0x19c433c8ba101e2)) (q (w 0x14d440747c189b6 0x3a40aa882f16cb 0xbf433c84b9187e 0x89411188730802) (w 0x9fc34b8c99048a 0x19ec2db86171582 0x8a41eb8400970b 0x20bc29a880f10e6)))) (q (q (q (w 0x12e461f80e902aa 0x19ec5c28ba11126 0x33843ac87c100a2 0x109422380c110fa) (w 0x89c20484430842 0x221444683971582 0x2e2464c40518b6e 0x2b0430b827f01d3)) (q (w 0x101c22184250b4e 0x14434986910b6e 0x2b042fb8cc0844f 0x104c67f8b970726) (w 0x16dc4428cfd044e 0x89e02886930d22 0x17dc2f0803719e9 0x16dc560827f1932))) (q (q (w 0xbec3ac439780a2 0x1f062f08a91006e 0x11e423e87a514a5 0x22142098393072e) (w 0x16dc02886930d22 0x1f046638a52872f 0x17d407485b70416 0x89c33c83970886)) (q (w 0x3a602885b70d26 0x89e33982f3071d 0xbb467f43978b6e 0xcfc1ed86c30802) (w 0x19c433980f505fe 0xbe41c7433f8b6e 0x1d642128397067e 0x19c43398cfd01ea))))) (q (q (q (q (w 0x1442db888501d2 0x97c6488a5281d3 0x3a41798b8f1932 0xe6a17cc5b700a2) (w 0x104c22185f507b2 0x1a4c17f8b6b0726 0x142db88850d22 0xbe402880e90016)) (q (w 0x1442db82f9071e 0x104c21085a685f3 0x1444286170726 0xbe445a867901d2) (w 0x2a3c5c4433f8b6e 0x90c52986210826 0x2b0464c85f70bc2 0x1a4c19f807104be))) (q (q (w 0x3a417c8673116a 0x1462db888500a2 0x3a631085f10825 0x3a430184070e51) (w 0x22d434982f98d2e 0x31c464c82f30ce6 0x1c4131825f1582 0x17941238885000a)) (q (w 0xcfe02889cf0b6e 0x99c07a822b0eb1 0x1a4c5c186710ce6 0x1d641158266872f) (w 0x19c433980f505ea 0xe6c34c82f88737 0x9fc3048c99072e 0x16dc2f28247110a)))) (q (q (q (w 0xbe619f8051139e 0x156223eccef10e1 0x14bc44045a79992 0x169c3d189c30d62) (w 0x340426c887f10fa 0x12e423e822b0eb2 0x1a6434b8ba1111e 0xe5c1cd888d0cf6)) (q (w 0x16dc2f288850422 0xcfc02889cf0bce 0xe5e17c8ac108ae 0x1c2f78ceb18e1) (w 0x96c27c84dd0d56 0x273c12383971932 0xe6e2db80510bca 0x3d42d3c7b90eb1))) (q (q (w 0x117c620839a8c13 0x1aac2fa86bb0826 0x22143048673116a 0x97417c8ac1067e) (w 0x91c1cb8c990d92 0x1444e785b70bca 0x1c17d8c708737 0x1b8a2d3c5e50b4e)) (q (w 0x338c32d46098ae6 0x1ee631b88888e53 0x19e41cd888f0e52 0x96c12e88710b4e) (w 0xbe41cb8c9904f6 0x16dc2f28247067e 0x183a17cc051139e 0xcfe2db82f91a06)))))) (q (q (q (q (q (w 0x84411483d905fd 0x1aac339822999ce 0x179412386030812 0x8444448051139e) (w 0x183c19f83930c62 0x22d21cbc5b705f2 0xe5c2fa84130452 0x273c44288890c62)) (q (w 0xe4c30780510bca 0x8a619f85b705f2 0x1d64032806f0349 0x16044268c930456) (w 0x21d426684d110fe 0xbd418d831d0ce2 0x21bc45a869905e6 0x17c464880e91932))) (q (q (w 0x221419f888f0452 0x1444e785e5048e 0x186430b84570726 0x8a62db82f90c1e) (w 0x3a464c82f71169 0x179412388851922 0xbe43078051139e 0x2772179c2290b6e)) (q (w 0x104a17ac4090d22 0x189c17a8ba10bea 0x3d417b86711932 0x273c2f28247110a) (w 0xbe41c9860f00a2 0x8a617982290b6e 0xbd664c86270d55 0xbd410886970c61)))) (q (q (q (w 0x19cc45a84130bea 0x183c1c982f30452 0x273c2f2824705f2 0x14644285b700a2) (w 0x1b9a114c3490a45 0x2102179cbc30796 0x261217ac52f0a6a 0xbd617a88490a62)) (q (w 0xbe64ad853f1079 0xc0a19fc53f105d 0xc0e18f866f01ea 0xbd617a82f912cd) (w 0xbe641d85311289 0x29721a4ca110d9d 0x30f21cbc51b088a 0x32621cdc4b9175e))) (q (q (w 0x21a29ac3c3077e 0x1b8c03085818916 0x32622d3c1a1034e 0x31923e0c2d905a6) (w 0x147c33880ed068e 0xd1e45a84ab099a 0x221c407c0511115 0x307460986689093)) (q (w 0x6ec3824871897e 0x1dfe39b877e8e0b 0x23aa4f7c9ef1979 0x18943714b6b8146) (w 0xb4416b82ee9707 0x31960838158970b 0x23aa5b5cb6b0369 0xf544638c938c7a))))) (q (q (q (q (w 0x1a863508412918f 0x330c370848315f1 0x285a57cc4491366 0x30ea50bc3a303ae) (w 0xf4c4634c3b80ca 0x29be31e8a6e918f 0x2eda3e3c9ef0f8d 0x3c3e849ef8d2a)) (q (w 0x2ede1098ca88fa3 0x16ea5bec40b16f9 0x171c07441f583ea 0x16ee5428ba081d3) (w 0x2faa263c3fd098d 0x75c6234ba18b82 0xbce10982f297d7 0x1daa623c21318b5))) (q (q (w 0x1c04052476b880e 0x70443640a58006 0x243c64b4701930e 0x22d4355867298b7) (w 0x2ff60168bfc992f 0x32a6002800702fd 0x2e5265ec5730ad5 0x20aa5cac9cf0b6e)) (q (w 0x216a660c957094e 0x1192664c809094e 0x171c5dc4ce188f2 0x17142e3865699c7) (w 0x1784060860299cf 0x183403882668c07 0xfd436f4ceb8c1e 0x33d619486c099e7)))) (q (q (q (w 0x12a640f84a91291 0x33e630783930c61 0x24006800f0f55 0x32842f24cfd932a) (w 0x259433e89689943 0x1ca6316872899ff 0x311a2b7c4d30add 0x181c32b4d018c46)) (q (w 0x18b4352803c9a07 0x264433e89989a0b 0x19f43be4995932a 0x3400787ab144a) (w 0x7f23d5c9950012 0x170c004800d001e 0x266600781f6932b 0x268a683c4f90d51))) (q (q (w 0x23aa684c9a70cfa 0x13e41964d0b812e 0x19f447e4d0d89f6 0x344626a86709a1f) (w 0x2ec2689c4d516fd 0x2e6c3614bb188c6 0x345e03387589a2b 0x147c292844315e9)) (q (w 0x112c22486c49a33 0x345e0168d169a37 0x32f268ec7d70cc9 0x28445e64cbd8972) (w 0x156c5a686d09423 0x1b0461b86c4969b 0x347e1748338986f 0x26521a4c3490cc9))))))) (q (q (q (q (q (q (w 0x2bba1b6c36706da 0x1b82690c06d00e2 0x31f41c64b2b9656 0x15b42b3815b0972) (w 0x3c00481f898fb 0x3400488a29a47 0x32c2692c94d001e 0x1972693c2d90bf6)) (q (w 0x1ab454686c515f2 0x34a6661865a95f3 0x339434d84130c56 0x1ab45468af90bf2) (w 0x34ae0ae885e95f3 0x2a42696c1b313d6 0x7e45674d2f8bde 0x3c00680091a63))) (q (q (w 0x172434e8d33932a 0x2be41698d2719ca 0x34c64ca8d3095f3 0xf143568a8d1a65) (w 0x1c72546caf90782 0x349c5464af98fb2 0x349e34786c0951b 0x34c2695c16d1a55)) (q (w 0x34c6546837306f2 0x26541c18267159d 0xa3c546837306f2 0x243c1db86de9a67) (w 0x34c400485c91a66 0x187c546837906e6 0x17146798cb0876f 0x187c1db800d0b92)))) (q (q (q (w 0xede546837306f2 0x3c2e283f51961 0x2a341b98379076e 0xedc00785c90dbe) (w 0x2a341bc83730c3e 0xedc1ea8b48876f 0xede546837906e6 0x20f21fac6bd1961)) (q (w 0x1b7a35ec1210226 0xf141698a8d07ea 0x22ba1dbc61f076e 0xfd6006800f0012) (w 0x69c0d08061010d 0x58c0b6884c951b 0x20cc08a88ec9693 0x71c40f46bd8d7a))) (q (q (w 0x3400841c38386 0xfd64be83f499e7 0x3400780090ef5 0x3c3be4d319316) (w 0x34ce26a8c768efb 0x1116222844f1451 0x34d622084491451 0x1c1269bc1210675)) (q (w 0x318c28f4d3982ba 0x34f60df88809a77 0xfa269fc45f0c25 0x25226a0c355038a) (w 0x235646a8d438c7a 0x167a6a2c4ff0d45 0x351e0d0819d0106 0x12a63fc4bf18fd))))) (q (q (q (q (w 0x1afa05bc44d016e 0xbfa6a4c5c90b8a 0x308c2ae4d4b8016 0x23b435e8bda9a9b) (w 0x256c0e6887c9a9f 0x354e2c187709aa3 0x22e26aac5cb1505 0xeb44604d5786c6)) (q (w 0x161c2c187729183 0x356e23186169ab3 0x258c6aec6351289 0x2d6629d8b589abf) (w 0x25126a9c5871aa5 0x8d41104d618c7a 0x359600f82209ac7 0x359e1ac83510de9))) (q (q (w 0x198a4e3c67b138d 0x33fc60c4d698972 0x1cbc1104d6b92ca 0x29926b6c01f0dda) (w 0x84464b4d6f84b6 0x23466b088d09ae3 0x358633985b71505 0x25826b9c1690dd1)) (q (w 0x35de2db8d758c66 0x258a6bcc5ef0d81 0x275c24e864d0afe 0xabc36185270a9a) (w 0x73450083eb1486 0x20f43aa87b312be 0xe1c3a6875b1a82 0x35ee476891f074a)))) (q (q (q (w 0x6c0da4d7d92b6 0xe2c626811d0676 0x356438c87430e9a 0xfa4059853b0eb6) (w 0x24d44b38a4313b6 0xe9447688a512ba 0x33da6bfc91f039a 0x36062db8cf78446)) (q (w 0x35fc349873f1506 0x96c12b8d610cf6 0x1c8e3918c0c9ac3 0x1b4413b86470b0e) (w 0x35ec1f5867b0d9e 0xd4c1a7875b0ff2 0xe1c500874d069a 0x7346b0896505d2))) (q (q (w 0xe9447688a512ba 0x21f44ad8257123e 0xabc1f34c0d920e 0x200c22087650cba) (w 0x104c07486cf139e 0x188433988b50cf6 0xe9453285b70c32 0x33e26b0c95f1506)) (q (w 0x35844b18d771ae2 0x358648f86c91486 0x1a4c39f86231abd 0x29942db8d81071e) (w 0x1ef26b0cd611506 0x35ac00f8217189a 0x20144f98d1f0712 0x229449a87430e9a)))))) (q (q (q (q (q (w 0x259417483a50d92 0x11d43238be29ad7 0x1b3c13b84eb0876 0xf9c35a86b3179a) (w 0x35ac3ad87e70ff2 0x24d44b38a4319fe 0x247c1d286c912ba 0x19a267fc8ed12ca)) (q (w 0x16cc3c884c5898a 0x7c08c85e1189a 0xcdc68f83890432 0x1d6c3a1874d100a) (w 0x23241f485830af2 0x17bc17483a5039a 0x2594452893512b6 0x34fa6b5ca831abe))) (q (q (w 0x15344ac8d3f8c42 0x17bc46486c50af2 0xe940e68d5f12be 0xd341aa883d12b6) (w 0x2a0c2e58cff1ad6 0x21f467fc8ed123e 0x30364838c0d1ac2 0x13726b0c1cd12b5)) (q (w 0x30326b5c679116a 0x299c5a64c0d87aa 0x13cc5d04b4d9496 0x6243688471086a) (w 0x162c2d686d30b5e 0x125c02b8afa9ae3 0x2d042d78119023a 0x2ebc3d989bd13d6)))) (q (q (q (w 0x5b41c487550df2 0x1cdc12c4afb8af2 0x28840db47378ee6 0xdcc3614d7b8716) (w 0x29945414d7f8d26 0x360e1d286d30c32 0x6840d280bb1875 0xbfc108831b063a)) (q (w 0x360c2b988510ada 0x56c3ae8a4b0542 0x57442e816d12b2 0xfac3ad874d0712) (w 0x247c1d282af1ac2 0x2ee4838c0d05c2 0xe1c05d825719fd 0x35841f5875b0e9a))) (q (q (w 0xe9460682e1055e 0x2ee43e8907123e 0x17c44e784410cb9 0x56c2c78b150826) (w 0x25c4b18b250b6e 0x25644a28a830c6a 0x7844ad881d15f6 0xb8447688a512be)) (q (w 0x30ee483891f074a 0xd5c1a78d7112b5 0x1ecc3ad87f907d2 0xe243aa874d0e2e) (w 0x24d461d885d02ba 0x247c1d282e111da 0x350261dc65f120e 0x20f435e835515b2))))) (q (q (q (q (w 0x358448f4ad991da 0x3194013812e9b07 0xbdc18e831902a6 0x1c1118ca0804f) (w 0x287401382ff0e7e 0x258c2db858f198e 0x257c4a28a830c6a 0x2bec4ac8ad91876)) (q (w 0x2ec6c1891f074a 0x23b460682e110fa 0x35c2013c8a5120e 0x1fe41f4831306ae) (w 0x1d3438b87b30eb6 0x5742c583890eaa 0x23b449a802710ba 0x360c32f891f074a))) (q (q (w 0x241c60682e110fa 0x95c6be402792b6 0xc0418f831919fe 0x241c60682e1004e) (w 0x474374402790fa 0xc4e12b82ac8177 0x34c00c84350ed1 0x1b44239804f09e6)) (q (w 0x6cc0d885ad0b5e 0x1ecc3fc818b0312 0x1d543a687170df2 0xeac0ae858b0712) (w 0x9e1ea802681a7 0x258c3198ca512c1 0x11ce164824d0486 0x2bee1e483cb0e7d)))) (q (q (q (w 0x32c2606c5fb12c5 0x2d145e14c3b8be6 0x35c63168cff8dc6 0x18cc4b086271add) (w 0x35be4af8d7112c6 0x33fe4af861f19fd 0x35c639f869719c9 0x259c521867b1569)) (q (w 0x2ad65c586dd0cae 0x11cc57d82c51ae1 0x35f6141819c9ae3 0x360e2728469098d) (w 0x3026c2c103025d 0x361e4b082230b6e 0x29126c4c4ef0ed1 0x235c5694d8b968a))) (q (q (w 0x1a3c361854d0c3e 0x235e4af834d1486 0x36364b4847315f5 0x19ec3478ab712cd) (w 0x25642cc8d8d0dc2 0x1d7c38c89c3137a 0x25a44ad83ed0eb6 0x23b46c6c2af06aa)) (q (w 0x1d6c38c87049b1f 0x21741d1815d07ca 0xd5443e82af1b1e 0x26dc45c43e591da) (w 0xe8c1aa895b1a72 0x16dc53186028e0b 0x35c44b1863312c2 0x9c4b482a308e6)))))))) (q (q (q (q (q (q (q (w 0x1b74302867288e7 0x17a45e489609173 0x2ad435989630bce 0x1a3c36b866b12ce) (w 0x15b42b588b90cf6 0x17a60ad816d12b2 0x25843198cb112c5 0xc4a45cc223048e)) (q (w 0x6cc1c583138116 0x256255ac74d0e32 0x2ad40b685e90b32 0xfa43ad875f1386) (w 0x17a657d88b9123e 0x349c4b185f71ae9 0x17a41a68a4311ae 0x178454145e995f6))) (q (q (w 0x5b44ac856b0cd6 0x22e42f38ab502b6 0x1a5c4b3873f0d66 0x2a0e370867b0d1e) (w 0x156c5ce81191b05 0x2564216816d137a 0x16645e185ad0b5e 0x270c3d98a830ae6)) (q (w 0x1d7c3b187190f3e 0x257c4ae83e90eb6 0x2f0a541cd6f0cbe 0x1a3c36186e10a9e) (w 0x17a4541834d1486 0x17a648f88ed12be 0x258c3198d871749 0x1a5434b873f0c3e)))) (q (q (q (w 0x2a0e4af86e10dc6 0x7845d2c0470199 0x2bc045849d103a 0x1eb41f681b30b5e) (w 0x1e9c3cf87650e42 0x258c3198d86815f 0x1a5c36a873f168a 0xd343618a429a4f)) (q (w 0x2d0c2ad8527015e 0x5b469386750972 0x15cc2cc8bc312b2 0x17a41ce8d6f1506) (w 0x11cc4ad891f12be 0x9c4b4887d120e 0x23b46c6887c815f 0x1cc46aa822088e7))) (q (q (w 0xcec0b4801b08b6 0x1c643a18ab513f2 0x8cc45c875b05ce 0xe7457d8d4115b2) (w 0xa3c48388a5126a 0xd5435e802712d2 0x2a0a173c8ed107a 0xb9c4ad45e99ade)) (q (w 0x11cc01389690bd2 0x9c41e887d0d7a 0x281c17a42e7920e 0x1eb42ad85ad0972) (w 0x26f438d871914ce 0x16644ac895b02da 0x2bc35e82e70ae6 0x25a443e891f120e))))) (q (q (q (q (w 0x15ec61e40af804e 0x35dc569896285cf 0x16240c444738ce6 0x1ba438388a701fe) (w 0x46408e82e300aa 0x2cf40d983890716 0x1d7438c874d0e2a 0xfa429d85370eb6)) (q (w 0x1a3c4b38a4313b6 0x257449a84730cf6 0x247c1d188ed114a 0x21744ad813102ba) (w 0x2bc483802712d2 0x4646c4447390fa 0x62424f809d0142 0x1c544a28b3d0366))) (q (q (w 0x10d43ad875d0e32 0x256c50b819507d6 0x23b4452895d126a 0x21f40ae891f0746) (w 0x16b20cac2af0ae6 0x1c1c4ad80ff09de 0x47402782e30dd2 0xe240c581890232)) (q (w 0x1c543d98b3d0366 0x1d743b187190e9a 0x258c46b83e90eb6 0x229449a86731aee) (w 0x57448f83a311da 0xa3207fc5730262 0x22e40c5873f00ea 0x1d7455a87150552)))) (q (q (q (w 0x1b5452183e90eb6 0x3fc34786970b6a 0x15cc0ae891f0746 0x9c4b48473032a) (w 0x241c057885d10fa 0x1d4382883c80eb 0x23b448380af10ba 0x1cfa03ac87d123e)) (q (w 0x258c16282c917f2 0x13a434640af9aba 0xe74370896881ff 0xb8e39786ec832b) (w 0x347c2e782391ad9 0x259c52186b313e6 0x259417488a512ba 0x247c1cf83a111da))) (q (q (w 0x9345e7873e88e7 0x8642e989610bc2 0x1540d944e98b66 0x4740fa8169071a) (w 0xcf41a981f58232 0x11cc34e84e91902 0x270c0ca867b0cca 0x1c643a1874d100a)) (q (w 0xba44b4875b0ebe 0xe7c1d088ed12ca 0x7d419e4195923e 0x1d34402866509d2) (w 0x259417487190e86 0x20742938b0c83eb 0x93416389630d8a 0x2f3c39f895b0592)))))) (q (q (q (q (q (w 0x19ec34e81f50f5a 0xd3452183530dc2 0xa3c476819507da 0xe841ce82af12d2) (w 0x25a20cac91f073e 0x17ec32b40af815e 0x33fc0facafb0dae 0x13be60b873e89d3)) (q (w 0x25844eb8bcf0a4e 0x85a2dac6330c9a 0x47422d87bb1aaa 0x22c25c81b50cd2) (w 0x95c4ac82ad0ad6 0x56c0b2816d02d2 0x1d344028ab5070e 0xba445289350e32))) (q (q (w 0x16d460645d392ca 0xfac1a68a430d82 0x174c3ad87ad07d2 0x28ac3708afb1172) (w 0x25622e9c91f11da 0x56c0b684b90ad6 0x1d3440283890cce 0x258c0fa81328d1b)) (q (w 0xfac521869d0b6a 0x1a343ad87ad07d2 0x9c4b485d30cf6 0x23b44b282e9123e) (w 0x357a099c95b120e 0x1b8433d847309d2 0x1d6c3af87431386 0x241c0138969051e)))) (q (q (q (w 0x85c37e41f5873a 0x2f5c35987bd0fce 0x259c52183ed0c96 0x18cc48f88a512ba) (w 0x153434e84ee88e7 0x18cc4b0862508e6 0x257c5e7861f12c6 0x2594174802712d2)) (q (w 0x1b8c33d890711da 0x9c4b481f50dc2 0x247c099839f073a 0x153436241f5920e) (w 0x11ce1be862b0bf6 0x21f401380af03e9 0x19344b141f580ea 0x149c2a689d70c56))) (q (q (w 0x257c36e86c312b6 0x13be13e860e89d3 0x16d62d986e3079a 0x257c239862d0e7d) (w 0x2f5c3de821688e7 0x16d423989630c66 0x13a433d869d0cca 0xfac1a68a43069e)) (q (w 0x25a4452895d07d2 0x1d443ec87b3004e 0xe243aa874d0eb6 0x574476896505d2) (w 0x241c48f885d0746 0x1d443e81f50b6b 0x21441e482fe83eb 0xe240b689590bd2))))) (q (q (q (q (w 0x290c1f4875b0e9a 0x247c0138969120e 0x35dc33845d385c2 0xbfc23980f512c6) (w 0x1a3c5c586e10792 0x9c4b481330ba6 0x290c34784e881eb 0x1d6c1f483eb069a)) (q (w 0xe243aa874d0f66 0x3d442e85b502ba 0x9c4b48907015e 0x7d4170887d123e) (w 0x1b9c0f08580815f 0x84418f81a1034a 0xc0400580f101ce 0xa2c2c040f5860a))) (q (q (w 0x39c0d081a503c2 0xc0c633800b01e2 0x3d437086e30cda 0x2bc1ce83a310ba) (w 0x9c4b4890703ea 0x1d44b240af923e 0x23b448382e105d2 0x3d656c887c80eb)) (q (w 0x21f435e83e50329 0x3d41d1885d107a 0x17a44b44133923e 0x3d41d1885d073a) (w 0x1d40578133123e 0x353a099c907004e 0x1be44de895917e2 0x19ec33384b90e92)))) (q (q (q (w 0x1af468f87450fae 0x2594370890711da 0xd5407a839d0266 0x25a447680af107a) (w 0x1d443e891f004e 0x13942348768815f 0x46408e805701eb 0x2e742ad85ad0b5e)) (q (w 0x2ebc3d989bd13d6 0x5b41c487550df2 0x2f0c4ac842d12b6 0x257c4ae89350b32) (w 0x4ce2b9887d114a 0x5743ad874d0711 0x47402786e8832b 0x57459e81b30232))) (q (q (w 0x1be40c582750dda 0xd3c1c487550e2e 0x24d41f583e906a6 0x247c47688a512ba) (w 0x21740ca815d0ae6 0x13e43e88ed0266 0x46408e805501e9 0x2e742ad85ad0b5e)) (q (w 0x1ecc0d881b3071a 0x1d8c38c874d0f3e 0x2e7207ac16d0eb6 0x15402b838d143e) (w 0x6cc08c811d0dd2 0x1502099c16d0362 0x1eb42ad85ad097a 0x4cc38d871914ce))))))) (q (q (q (q (q (q (w 0x80c3ba8a5912ca 0xd5c1a9854f0dda 0x257449a834d1486 0x10b409888ed114a) (w 0x2e920c5c91f02da 0x20744b181e10966 0x22c37682bb057a 0x257449a81b30266)) (q (w 0x4ce157816d114a 0x17427284690e6d 0x2e742ad85ad0b5e 0x1d3c53387ad071a) (w 0xfb4099871b0e32 0x256c0b680f50316 0x16645e18959085a 0xe841d1839f10ba))) (q (q (w 0x257c4ae8935009e 0x247c14788ed114a 0x1de2027c57310fa 0xcd42d683a109ca) (w 0xd741f684690ab6 0x299c37b87ad1a82 0x1c7438c80f5075e 0x5b44de8b230e36)) (q (w 0x2f0c4ac842d12b6 0x257c4ae89350b32 0x3d61aa8573114a 0xe8c0ae87cf1a71) (w 0x20f435e80f510ba 0x241c03a80af009e 0x247c013896911da 0x247c43e8d6110fa)))) (q (q (q (w 0x13e28081a6804f 0x2b8203ac68f0dc1 0x9a057c75b0e9a 0x2d9c32d402787aa) (w 0x1edc37d8ae081eb 0x62e5a28d288267 0x65633d85271731 0x104a013c02711a1)) (q (w 0x7d632d8a8f090e 0xcda13ac67b1831 0x35ca10dc3590436 0x46405d430182ca) (w 0xc0e29d85aa8177 0xcd6376872b042d 0x19a20b0c5b702c1 0x1f8c10b866501fe))) (q (q (w 0x1bb437a872b01ff 0xf965938ae286bb 0x80c10b86810cc9 0x26c22d442d8f76) (w 0x1ef407f4473813e 0x13a630f865a81ff 0x7d22a0c6bd10f9 0x5b45a641f589fa)) (q (w 0xf6c01345818af2 0x16dc65045b591a2 0x5b451985808ba7 0x9ec14286128b03) (w 0x19743178a808bd3 0x12c4329464b8cb6 0x32a325c64b0ca7 0xc8436f466d8102))))) (q (q (q (q (w 0x163c572468d864a 0x1b9e2598ae28daf 0x1bf62f884b30cb9 0x178a382c1070341) (w 0x1b9c60847178886 0x17d42a786c48e6f 0x237432d473f86de 0x1de605189ea8eeb)) (q (w 0x214a3e7c36518c9 0x1ff417847e386ae 0x26b42bc89768ffb 0xfa436586b4903b) (w 0x25c4aa483d8fce 0xc388816e90fb 0xfe41fe85128007 0x7cc06e87fc82df))) (q (q (w 0x1c4615d83ec81bb 0x2d3c5b647fd86a6 0x15e436848a58242 0x235e04a8a089173) (w 0x216a314c6290c25 0xa0466f48dd8766 0x128459a48ed8512 0x235a20bc4170a5a)) (q (w 0x114c02548d7856a 0x206c252882488a7 0x18ec4a7494595ce 0x57c58e495b8c7a) (w 0x257e2fb85e292bb 0x1b0427e844f0aa5 0x18dc4a8444f8d86 0x312441949678c7a)))) (q (q (q (w 0x2bb441b4833957a 0x45c4174a17957a 0x324250fc50b0d7a 0x346914a4384ba) (w 0x1a741ba86c29503 0x213c2bd8b1a9507 0x2ad61218a90909f 0x2af616a82db0fa1)) (q (w 0x257256cc415183d 0x28e45ef495d8af6 0x1df64c8877c95cf 0x2bb641483571025) (w 0x30ea57dc4630c25 0x34944a78b1b85b6 0x2c7631e863b12ce 0x1dca591cced111d))) (q (q (w 0xfaa2c2c5890b0a 0x1d3c3ad838b0522 0x216a2c4c71b0e32 0x314a593c94702c6) (w 0x16244f582950532 0x1ac25a7c3a502da 0x24aa5b3c5c10b7a 0x17bc36247a98f52)) (q (w 0x256409088ee974b 0x1b442388be492b3 0x28bc69b44718d9a 0x19b616a866c97cb) (w 0x33a606c0810345 0x23046ac4c11893a 0x240078cf29833 0xc7e18f87d09893)))))) (q (q (q (q (q (w 0xa324dac5b71369 0x20c0cf4c53873a 0x164c084819e9923 0x33ce083814e99db) (w 0x33fe0bb81731145 0x339c0c5c61f0315 0x5d40b888ae9a47 0x1b7c24386e082e3)) (q (w 0xc0e250830282eb 0x349e27e850502a1 0x25523f1c7e310d5 0x1e72694c8eb06ae) (w 0x34e60068009001e 0x353e1e583c918b5 0x34004800f0f1d 0x35760eb885a9aab))) (q (q (w 0x357e17484bf0cd1 0x22dc4c6893f144d 0x3586040828c944f 0xa1e1e78287033d) (w 0x215a6b6c37d1329 0x149c56c4d6f8382 0x35c613d8a8095b3 0xf146824d73849a)) (q (w 0xf141e089949aeb 0x7040e588089aef 0x35ae3e88d6a9b07 0x223a2a8c4f50aa1) (w 0x75440547018e02 0x28c43a41d59b06 0x70459e4d83920a 0x32e665c865a9b0f)))) (q (q (q (w 0x21826c4c1cb1035 0x7044274d8d837a 0x21140ee892a909f 0x7340e388369b1f) (w 0x7340ee882e9b23 0x3c4ca8d6a9b27 0x3400488aa9ad7 0x70441648ab801e)) (q (w 0x7444264d95838e 0x30220e8cd95105e 0x263c6aa4d958c3e 0x20ec29f89549aab) (w 0x22ae4b788aa9b2f 0x31224b7c3671851 0x15e44ab48239046 0x212c29f89ac9893))) (q (q (w 0x216c2c589569b33 0x367631e89049b37 0x35526cfc63d1075 0x20ba6d0c2d105ba) (w 0x201a6d1c1cb03b6 0x368e6d1880b038e 0xfda421c5311085 0x22aa6d2c1e505a2)) (q (w 0x298a6d3c3c3077e 0x8446ba4a638fa2 0x36a630f8cea9aeb 0x36ae60e8a391379) (w 0x25e26d2c3c31b49 0x167a6d6c91902da 0x10342aa4daf8902 0x1d061e187409b63))))) (q (q (q (q (w 0x266600680091331 0x28c6c1816d128d 0x29ca6c1c1b50362 0x32bc4844a73878a) (w 0x36d60f281a09b67 0x36de0f1874107ed 0x21546dcc15f1211 0x34e64318d389b77)) (q (w 0x103422f87ef0981 0xed40f183f69b7b 0x21142988962876b 0x20d429889069b7f) (w 0x9601280b69b83 0x368205bc32f143d 0xef46a74a1f85ae 0x35d61db8d749a9f))) (q (q (w 0x2f12544cce71511 0x8446824bc58816 0x2f8e2df8be29a0b 0x235a391c5bf0e45) (w 0x70406948d78392 0x192e109864a81a7 0x2f1268bc0eb1a2d 0x339c0fa44498892)) (q (w 0x192e16a864a83eb 0x2de24aec1c112b9 0x163c6de4b7983ae 0x332e2048cca978b) (w 0x2ff65fe8031181d 0x1a8213fc27f1501 0x85452286e1182a 0x36861388386981f)))) (q (q (q (w 0x242a6dec3bf07e9 0x2542483c9070a5e 0x266e4d8899b0c72 0x26c64bf86391291) (w 0x22026e1c63912ad 0x7560ea881f1b1a 0x25a64c3852f12d1 0x25c26c6c1bb10c1)) (q (w 0x2dbc61e4dc58af2 0x371e3a6879f0712 0xe226e4c4d50acd 0x37361d58dcb82ba) (w 0x104a6e7cc850825 0x370c4d042418482 0x171c3e886729b87 0x374653986df132a))) (q (q (w 0x26944b1852f1301 0x375648389169ba7 0x375e5a48d2b10fd 0x100a586c1cb1619) (w 0x18d44a4440382ee 0x376e0fc8cf89bb3 0x21da52dc12914b5 0x205a6c8cd911b26)) (q (w 0x18cc3bd41db83b6 0x73444446338f1e 0x3776252891c8ef7 0x15b425c8573024d) (w 0x76c41b41278ae2 0x40c0f0814e83b7 0x14bc28f85b49bbf 0x35bc43b4de18a4e))))))))) (q (q (q (q (q (q (q (q (w 0x378e05189509adf 0x356a6f2c0450019 0x7840ce4d5b84c6 0x1d944e18bb49bcf) (w 0x27125dac7b70f62 0x2ed42d8864d0c92 0x75c0e6884c938b 0x7343ac4bb59ade)) (q (w 0x24740e6887a9adf 0x37ae2cc856a9bd3 0x221e49481cd110d 0x53a6b7cd6f113d) (w 0x31a3eac1530faa 0xc740d24ded808e 0x37be2cc886a863b 0x22321fdc2fb07f5))) (q (q (w 0x18e44a34df1839a 0xd861b087109be7 0xf6c388c95b0075 0x2b3c13e8d049beb) (w 0x2b3c64b4df79b52 0x7f40fc820903f6 0x244431c890483f7 0x37ee23d84649bf3)) (q (w 0x24a649486391239 0x25c26fec3db0075 0x9f46d44df39be6 0x19f40474da9959e) (w 0x362e36d8d8a811f 0xf321d5c3ab011d 0x3cc33c4dff8642 0x13f452e4e0181e2)))) (q (q (q (w 0x77c0ee88069c07 0x29d40e6892883bb 0x38160e68c9c900f 0x249a703c86f0b3d) (w 0x1602493c885039a 0x2ff2704c74f074a 0x136433c4bfd800e 0x171c32a42fb85f6)) (q (w 0x118c2b34e0b8b8a 0x2a9e55386ce9c1b 0x19a2550caa10cc5 0x150254ecae1153a) (w 0xa411740b7816e 0x178c22a8a870546 0x376a2a0c5f10cba 0x28a26edc1fd040e))) (q (q (w 0x17bc5bb4c7998f2 0x3846220851a9c1f 0x148a709ca1711cd 0x2022018c031005a) (w 0x156a0e4c1c9037e 0x25c415480982da 0x26f43d088089c2b 0x36be6658dae9c2f)) (q (w 0x368c42081c31101 0x368e6f489488387 0x206a6f4c1cd1241 0x38664a4891d03be) (w 0x234a6f4cde910fd 0x6ec43b4e1b8eca 0x20b270ec857106e 0x44c4dc482d838a))))) (q (q (q (q (w 0x170c67149b99a82 0x387e5198b4c99c7 0x388620384090b3d 0x207a711c6931731) (w 0x7660ee884103b2 0x381a0eecde912d5 0x381e0d585b7090e 0x16bc1578cb90f5d)) (q (w 0x21ec40584a71896 0x19d2625c3a51102 0x13dc28186fb1466 0x121c369859f1006) (w 0x387a519c5730c32 0x234c3ad875d0e9a 0x5b4519865b055e 0xe942b98daf1896))) (q (q (w 0x32e61a68d149897 0x3d23f2c4810fc9 0xe947048a330f5e 0x312c167816d0ae6) (w 0xec4948df3039a 0x381c53a895b1362 0x5b4611880881eb 0x120424386009467)) (q (w 0x312e1ea803a9847 0x345623d85e90fc9 0x381c6d7c95b1895 0x17ec5b840f581ea) (w 0x381c31c89a096e3 0x90207ac0f512ae 0x136417f4241950a 0x3d4703899a9343)))) (q (q (q (w 0x25cc31a894681eb 0xd0e0768342950b 0x26822c0c74f0b01 0x1b0c338867306e6) (w 0x18d44d3436986d2 0x20b60df882c9343 0xea704c6011335 0x1de44404e1f8542)) (q (w 0x108c588477992d6 0x248c69e88609c4b 0x3b433c4d3d976a 0x6c2713c51f18ce) (w 0xb3c37e4a37946e 0x40c09181509c53 0x148c0878e169c57 0x14412084210972))) (q (q (w 0x171c24387cd0826 0x3d42b981ab0b6e 0x90630f8b4480a3 0x16dc24387cd0b41) (w 0x3d44d88e2d8356 0x38c631a89809c5f 0x2f0c4d889490f0e 0x3d44be8e2f1c67)) (q (w 0x2f562038bd49c5f 0x103c24084871c11 0x297427b8e098b42 0x38d607a8e2d17aa) (w 0x1edc0878b8711dd 0xb8429182190452 0x19cc21080c1199e 0x1b544a38bc312e6)))))) (q (q (q (q (q (w 0x16dc02885c70c3e 0x14607a85730356 0x262e4a686391315 0x11645dc83c91329) (w 0xe541208d010592 0x256c4cd803b0c3e 0x333e1af86ec970f 0x16744c58b871785)) (q (w 0x38bc71a805101ea 0x308c27b85a080a3 0x28b40d58bd514ba 0x38b44cd498b8c3e) (w 0x3d41c1898b170f 0x262c4be8e329317 0x7640ed4d0181ea 0x92412582db02b2))) (q (q (w 0xf240cd83cb132a 0x104c1ca824108b2 0x6e430f8bb919c6 0x2f0a0ecc59b0b3a) (w 0x11c63241db924e 0x273c12383410fa2 0x1b5433987c71b22 0x16dc21085e50c4e)) (q (w 0x6ae20581b90356 0x266a125c0a71add 0x262c0ec81db0356 0x14607a80511a02) (w 0xf320d5c68f1719 0x31ec57f83211532 0x3524347838317aa 0x266a0ecc4f714b2)))) (q (q (q (w 0xe5c0ec8bc30bf2 0x1afc6a48a590356 0x14607a80510d1e 0x304291803318e1) (w 0x104a0d5c5b70842 0x187c6718459072a 0x83c2e48dd083b3 0x7644b341db842a)) (q (w 0x38d42ce859b078e 0x3d402883d50076 0xd065a48388841f 0xda41b98a731329) (w 0x83c3478a59162e 0x14607a838300a2 0x308a107cd5d1239 0x16841b4cbd51c5a))) (q (q (w 0x14427e8383145a 0x338c5fa437381ea 0x3d41b9859d08b3 0x279c495437380a2) (w 0x3d41b98b868dab 0x262e678899a8fa3 0x18d44c745558aaa 0x15544e8898f929a)) (q (w 0x16741b9805109fa 0x219a1b9c0f50fa2 0x2f5470445558c6a 0x14427e80f51c5a) (w 0x76c4c58bc28fa3 0x1f442ce83c708b2 0x76e1b9805101ea 0x16ac10784a51b1d))))) (q (q (q (q (w 0x2dbc2ad43738b5a 0x1edc37d8b490682 0x371a22cc7ad0f3e 0xe6c3aa47d182c6) (w 0x95c18d838b0cea 0x17ec3098a9907ea 0x58c1ce868f1406 0x10642f5843e8737)) (q (w 0x2f5c09a87730946 0xe6c4c083eb07d2 0x1c4c0c480fb01fa 0x58c0e78dc70eb6) (w 0x2104430897f1246 0x25ec49c88ad1292 0xe742a5868f0a4e 0x12e451980f881f7))) (q (q (w 0x265412b831b0cea 0x17ec30686131532 0x3f61ce868f1406 0x4d65938dc710b5) (w 0x3ec07e845906e5 0xe742a5868f0a4e 0xd045b7880881f7 0x1de438d874f14ce)) (q (w 0x252401d88810376 0x1a3c42083d510c2 0x4d43e8855481fb 0x1eb40e885ac826b) (w 0x3ec1db80fd026a 0xe742a5868f0a4e 0x1204243847b1be6 0x38b42d08c7b08ce)))) (q (q (q (w 0x3d434784fd0ae6 0x2f0a07dc05103b6 0x151c07d859d19c6 0x14607a805103b6) (w 0x20b441781cf1099 0x23744ab40f59c3a 0xb5416d8c5a81f7 0x242c0e6887481fb)) (q (w 0x88c4af41359202 0x109c11585e48313 0x73e1bb83b48377 0x76e0288e071bf1) (w 0x380a1a0c6351225 0x18f401d437389ee 0x121c23d82608737 0xdcc2cf81db0e22))) (q (q (w 0xd020edce211c0e 0x76c482890f06d2 0xdcc2d0426180a2 0x76c5ea8e2d04c2) (w 0xf741648d4e84c3 0x24141a081d90482 0x16744878bc30b36 0x766028826103b6)) (q (w 0xe6a0d5ccf10355 0xda6482826187aa 0x37e20ecc1d900a2 0x76c02881d902c2) (w 0xed671681da83b3 0x74e42681d31015 0x1c4220cc63511f1 0xed61da81d907b2))))))) (q (q (q (q (q (q (w 0x2602107c20f1291 0x256a0ebc86703ae 0x2f0c1ec803b0356 0xed40ec83bd14a2) (w 0x37c44c241ab83b6 0x76e62288f083b3 0x21ea1dac99514c5 0x367221fc91d14fe)) (q (w 0x6ac1ed803b00a2 0x74a028c1ab07ae 0x2bac4aa41ab8392 0xe245628bcc8393) (w 0x125c2478b5683a7 0x6cc24985ae891f 0x1e9c3cf87210f5a 0xab2247c48f0aba))) (q (q (w 0xcec157808b0432 0x1c843a583ed036a 0x17ec61a44a38eca 0x8342fd83791872) (w 0x2dc4394379876e 0x28e428940b78d7a 0x1c6c533855a8aab 0x1af604b81b48bd7)) (q (w 0x341a389c02d17f9 0x1de65cc8ba5064a 0x157a405c07b033d 0xc941bf45a98b52) (w 0x27ac4db87fa905b 0x243e4db81b291bb 0x1cea4afc15d18e6 0x1cee36286c30bf2)))) (q (q (q (w 0x1df6209869f0ef9 0x262e24f85770b5d 0x6ca4f3c4790969 0x7344454a2d82ba) (w 0x29ce167882694c7 0x37e27380df0ed1 0x139e27880d50ed1 0x1da278c2890345)) (q (w 0x1de11285f306d6 0x2cca112c69b1731 0x337a142c7a5050a 0x1da616a836b8c46) (w 0x44409b80d50361 0x44631e895281ab 0x4ec0848653018d 0x2f0c3298dec958b))) (q (q (w 0x18d44a94aeb8b36 0x5444d980ce95ff 0x44608888de964f 0x298c5a4c92d07aa) (w 0x64e0c980c694c7 0x6da05fc0bf034d 0x120c3094b5782b6 0x67c0a380ce96df)) (q (w 0x298e5318982970f 0x6da5bdcb7b0bfd 0x5744524b8d8aaa 0xc843704bfd85d2) (w 0x144a611c69d0d86 0x3e44464c139826 0x1e863d0855e81f3 0x244a51fca3f1a3d))))) (q (q (q (q (w 0x5b44524c3585d2 0x28e42874c3985d2 0x20ce4198e12988b 0x1e522acc5730ab1) (w 0x1c42464c7b9a3a 0xba452f4ce380c6 0x3406174833c94bf 0x119268ec3d90075)) (q (w 0x17bc5cb4d4f8016 0x1b5e30f86d69abb 0x248a5e5c62d1795 0x36126c7cd91038a) (w 0x9540ac81570066 0xb6c1be8045140a 0x16ba5b8c5fb16e2 0x2a6c3b187b30c12))) (q (q (w 0x252470c82c5119e 0x23b466f849d1036 0x349431682850c96 0x1a745808225123a) (w 0x18265d2834d1732 0xe2a54dca450dc1 0x134c2844d859442 0x2182193c3270412)) (q (w 0x371e491890b0fa6 0x33362fd8ccd0d8d 0x2ee26e8c61f1985 0x29126f6c60d08f2) (w 0x37c635f86dd0bf2 0x380e4ad8cc7119d 0x2b3c68a827d0dc5 0x11642d74e078c5a)))) (q (q (q (w 0x2f4c1078905093a 0xbcc4a389490776 0x37c41ce8573132a 0x32d45c5868d0bf2) (w 0x2c0452c8a6b0d1e 0x182430f894d0b72 0x1a342fc86c6841f 0x33346fd8d250dae)) (q (w 0x187c306894d15a6 0x17ec1648cb085e7 0x98c179869d1a4a 0x233c1078e03159e) (w 0x28c2107c60912b6 0x26e2179c113038a 0x11042ef4459838a 0x34a448e4609972e))) (q (q (w 0x11743bf82588d8f 0x157c136805d08d6 0x2ebc1c683891012 0x19a43ee87db0df6) (w 0x16dc4cd405d82da 0x2a402080cc84db 0xf441e9802688bb 0x16b2235cd51123e)) (q (w 0xf64468477f8af2 0x234622e803a919f 0x197248fc02d02a1 0x12c406749b98be6) (w 0x40c0cf4a318106 0x2e5e01a845494d7 0x9a666c29b0675 0xc8467a4027919e)))))) (q (q (q (q (q (w 0x33d62eb86be919f 0x1b125bbcb771711 0x2962416c6bf105a 0x12b42d74d518a9a) (w 0x2fa611f8be8895b 0x195415785e71391 0x26cc58049c98cb6 0x83430f86e31936)) (q (w 0x37c62dc85f31406 0x19be33783990ad5 0x273c2db844119b9 0x347c3578c7e99bb) (w 0x1e9c3a581210bfe 0x12fc3d187d90f2e 0x14a429687728d5f 0x9cc18a8ab29c07))) (q (q (w 0x35409b823d002a 0x8f60da813907da 0xfa415b82bb199d 0xe746bd427387d6) (w 0x159c674856a862b 0x333e0df87d29567 0x1e3a11ec23d07d1 0x3532094c1290256)) (q (w 0x256443f412b874a 0x240260fcc1f0a22 0x2f7a674c91706ae 0x353647d888b14c6) (w 0x35ee4b9816d1225 0x2a22704c4750e45 0x3732544c20b0c5a 0x28d468f4e139442)))) (q (q (q (w 0x2fd41074e198a22 0x347c51787fa9c3b 0x26f40b685a89c43 0x144c27284c88b53) (w 0x194c3ba44c98a22 0x25d422f8b1289cb 0x2de40ad816d10d2 0x260c423835508b2)) (q (w 0x26442a5854715b6 0xf6c47d888b0a4e 0x237c1ea892d074a 0x126428847758c7a) (w 0x1c643c98d4d16f3 0x38b644588fb0242 0x12742528b331345 0x234c15789830b62))) (q (q (w 0x2674716875b0f5a 0x24b43ba89650c72 0x18f446f83d507b6 0x1b8a252c52714c6) (w 0xe7c10144ef89de 0x26a42a68ba48eeb 0xd341aa8357108e 0xe4c3be48df9322)) (q (w 0x1b0c2dc85fb198e 0x12945be8ba50d8a 0x26441a683571352 0x1df64d583db11f6) (w 0x211c4e884cb1b9d 0x44c4b2899d18ee 0x353431c815b021e 0x1c6469f81b3036a))))) (q (q (q (q (w 0x1fec46e875b12ea 0x298c4c889ab0efa 0x22c1ed88fb1116 0x271c56948dd8556) (w 0x11942c883e91352 0x104c1ce88df19be 0x11e46e885b900d6 0x13a456786130bce)) (q (w 0x237430f82411962 0x298c4c882a70556 0x1ae1ed88fb12a6 0x56c65887eb14e5) (w 0x13e43598c050bce 0x26445228ad30cf6 0x1d6c38c888b14c6 0x2592153c75f1386))) (q (q (w 0xa9c4ba89e30b52 0x2c1c46f82251352 0x23ec4458a63081a 0x115c56785b907b6) (w 0x1e7c38c861f0c26 0x1e945fd42258eb6 0x894209847908f6 0x16e430f86131322)) (q (w 0x17c42614225959e 0xa9e30f89cd0482 0xabc23c88df07d9 0x130e5318cb11406) (w 0xab44d482af1599 0x89426185d90bde 0x2b3c30985b9054e 0x187c1ed88fb14c6)))) (q (q (q (w 0x16e436b8dec844b 0x90430f899119be 0x291456942a789d2 0x1acc0b6867b12ea) (w 0x1d7c3a689c30716 0x26a41ab83e90eb6 0x179c6e8839d054e 0xa841208cb109d2)) (q (w 0x298c4c8822504ae 0xf6c47d89531116 0x484289422580d6 0x2cfc2f28965082a) (w 0x15ac305845f0972 0x25d443487c91626 0x56c0b6815d133a 0x1d343c9838b0c72))) (q (q (w 0x95c4a9888b1322 0x1b4413b8e08854f 0x1294361867b0d9e 0x8ec1a783571352) (w 0x1fe446987fb069a 0xe9453188bb0eb6 0x98c15482a6894b 0x2aa2153c3db11f6)) (q (w 0x25d44b28c771a7e 0x27ac6a6810f02b6 0x264404b86bd0fd6 0x260a261c88b14c6) (w 0x185c4ba845716ea 0x148c28f85dd0996 0x43c089884713a2 0x86469b833b12ca)))))))) (q (q (q (q (q (q (q (w 0xb3c27282ad081a 0xa9c3be84c3104e 0xf6c47d888b1322 0x8944d583a500d6) (w 0x26743cf87430e32 0x1502035c9530c72 0x27dc423842113a2 0x3534087811312ca)) (q (w 0x38a441380970d7a 0x18e44ce806b080e 0x8944d584a50e32 0x298c4c883db11f6) (w 0xe6c4a989a31116 0x2d2448a8aff12a6 0x89648783ea80d7 0x6c2153c05f0111))) (q (q (w 0x1e0a252c721021e 0x3ac39644c388f2 0x15060f08cd689cb 0x280a2d4cad30969) (w 0x389236bc4e9049a 0x44c53f472d880e 0x714616477d86aa 0x114457a478386aa)) (q (w 0x64a3f5c14f02a6 0x30c05f418d831a 0x1a6c57e86c4817f 0x4240aa40c38d82) (w 0x209e0f380ce8327 0x1556090855517bd 0x19920fac9b303e9 0x363c44048478fb2)))) (q (q (q (w 0x2dba434cd911082 0x36fc4c0488b88f2 0x237627c84e09177 0x220246fc4610c25) (w 0x249c4be48fb9646 0x25142548980921f 0x112e22589e68953 0x24560dc80c50f8d)) (q (w 0x35e2496c5b71c01 0x154a1b3c3670d26 0x35e45d284ff151e 0x14c408b85108aa7) (w 0x254e28185a2928b 0x2cf24b2c0f103f1 0x2c0c41b49759c26 0x270c3ad83e9125e))) (q (q (w 0x2a6a4c1c71d0e32 0x16b24c8c4090d36 0x14bc2d8499d8a5e 0x10242658c049347) (w 0x271e2fd865c9353 0x34f213fc5c704fd 0xddc1fb49e79bd6 0x6f440b4a6385ae)) (q (w 0x6ae0d5885710ee 0x363a107c3b7041d 0x79c5314a738262 0x298e2ca8c1483cf) (w 0x264203bc2db00ed 0x7143be49918822 0x7d667381f48efb 0x18024d4c4111351))))) (q (q (q (q (w 0x294466146019c16 0x2a6e5a58bc4951f 0x1cca1b9c40906e5 0x6fc4af473383e2) (w 0x257e2de8be8837f 0x2dc2554c3b71c39 0xca41934acd83c2 0x37e1fe80de864f)) (q (w 0x12d2194c50b183d 0x170c6f84af58812 0x2b160f08ac48b87 0x1cb2575c1e115d5) (w 0x103457a472d8816 0x25415a822495eb 0x2bf62a58d12844b 0x2bfe1bb83710011))) (q (q (w 0x21ca581c52f17a1 0x58c4304ad595aa 0x18be317865a960f 0x223a5a4cd2b1b71) (w 0x286c42a4b6f9c2a 0x155c2b9858b0ada 0xd0e1a186749437 0x2dc60e88d8d1081)) (q (w 0x156a0afc15f091d 0x35cc32a455b8fee 0xe4c3108ded0cb6 0x60403081a68fef) (w 0xa1c0d04061830a 0x251c0b689048303 0x3614696428790f6 0x352c1334b759a56)))) (q (q (q (w 0x136417e8678978b 0x307e033818497d3 0x34f2184c30901b9 0x24ba63bc1b90346) (w 0x33a447241d983b2 0x24ac1ab89a49987 0x1fdc5b14cd791f2 0x13fe27f86aa99d3)) (q (w 0xa2603a82891715 0x377a696c3570ff5 0x27447154d4b8246 0x35ce6f188889a9b) (w 0x246207bc12301ed 0x29de53b88550766 0x251a030c0610341 0x18e44cf4c499892))) (q (q (w 0x137c2b84d8d92aa 0xe9450c44df8ada 0x183413f86168ae3 0xcf451a851284ff) (w 0xe9417489aa8a27 0x30c230bc38b071a 0x24aa4d5c4fd1366 0x152c28f4a199bba)) (q (w 0x189c54c8cb4946b 0x16dc5c4827e9533 0x271e16489c69863 0x19e2113c693044d) (w 0x15ac63180eb03fa 0x13545bf84630a3e 0x89c13f4d8f9b92 0x16413587329b73)))))) (q (q (q (q (q (w 0xc426e4c389070e 0xb1c64c4311886a 0x11d42c64dcf8586 0x377602088da8b1b) (w 0x26ac53c4de38152 0x12fc5b24df18bde 0x55c191815096cb 0x34ae6958dba9c17)) (q (w 0x6c2153c2a70199 0x1a3c58b45eb8bd6 0x216c1d1891c962f 0x20fc1aa89209b77) (w 0x38561648c3a9c27 0x275a70ec5270efd 0x1c743cb85110922 0x16b24ebc7190f5a))) (q (q (w 0xfac1f485af0622 0x1c6438a875b0f5a 0x30f2188c3a30e36 0x1c5625f8c1d14d2) (w 0x32ca534caef00a1 0x197c5be4aef800e 0x13be31384ee96fb 0x30f666f84831665)) (q (w 0x220449181bf1215 0xc841da4cb390c2 0x1d452c8b171a92 0x33c462080c0876b) (w 0x34ea620c5b70842 0x12ae26688b50956 0x2fd23fbc58f0fed 0xf644804d3b94c6)))) (q (q (q (w 0x389639089bd1a93 0x1fcc2d886490d6d 0x24bc4198e250f6e 0x24c2324c6370076) (w 0x1adc324849d0f52 0x1edc3f985b10efe 0x20cc497853f1c4a 0x20dc473811314e6)) (q (w 0x6c02980028c93 0x6c406a833b1a3e 0x1c84387874b13f2 0x19f464786b50fe6) (w 0x16c424e8a031262 0x29cc29f889d1236 0x347c6a440d58226 0x28623d4c1130e96))) (q (q (w 0x16c435b85e701aa 0x19243d487b70fe6 0x20cc473892f0a7e 0x286206ac83714e6) (w 0x19f42f389311406 0x14fc3f98ab70d6e 0x10e42734649893a 0xcec00d809b0f53)) (q (w 0x27e40d88139026e 0x1924390870f0e96 0x24942d885ad08de 0x29cc29f889d1236) (w 0x33344fc409b8226 0x26c3db87210e96 0x20dc08980d50076 0x26e41988e7125e))))) (q (q (q (q (w 0x3560918125113d 0x192627486d705bd 0x2d8a1dac2890769 0x34ba50cc61f180e) (w 0x29ce6448cdf0486 0x301e3478d51089d 0x2022229c25308a5 0x31fa647c4bf0d5e)) (q (w 0x33c42094c7f8cfa 0x37445014ccd85da 0x317424085669a93 0x354669a84d5096e) (w 0x25fa712c4f502a1 0x267e4b0899f1346 0x38b644481cd1301 0x38be3fd89b71379))) (q (q (w 0xfb41f482af18a5 0xd961b28cf298a7 0x216a679c4fb1c49 0x18f442d4e258c6a) (w 0x178412886029c67 0x1e4c3b2883c8c07 0x85c070483d8f36 0x1b4c50585ae9c6b)) (q (w 0x104a323c6470c9a 0x30f456d8a2311b2 0xa8c652464d99ce 0x322246cc5ef068a) (w 0x1b0a505c999132a 0x1334348851f0686 0x17ec5fb86c48687 0x150c2668a5c97ef)))) (q (q (q (w 0x384452e45438812 0xbfc601831c94bb 0x33d667a851a863b 0x38461df83c3001d) (w 0x38de28d85d71c4d 0x19d42eb80ed0a49 0x175c5f44e398ce2 0x38e435d851b1c6e)) (q (w 0x210e421897e9c6f 0x6d40d880910601 0x15cc5fc881c8123 0x1ae1ec806a9c73) (w 0x38ee1dd862d0dc5 0x34125c3c1e1170d 0x442324c64917a6 0xd6c19d406b80d6))) (q (q (w 0x37345108a2c8223 0x362e6c58ad29b9b 0x38f614285ef0c11 0x178a71fc4911475) (w 0x232a121c24d0486 0x215a465c3d307b6 0x18d44224e4182c6 0x135428e4e439076)) (q (w 0x19d228ec06b0cf6 0x1fea722c50309ee 0xe2a65cc3a51972 0x163c50e47338e66) (w 0x328c0354e478b6e 0x4ae2bc812a9947 0x39262ba8577114d 0xd0e56d83430825))))))) (q (q (q (q (q (q (w 0x20c26c9cd931081 0x1aa418c3d51b3e 0x33346c74c6b98d6 0x16062c0806a9b1f) (w 0x20a2685cd0b1025 0x2ce44a4487d90fa 0x172418f4e4b90f6 0x1726547865a863f)) (q (w 0x2a3a33cc67900d5 0x1782547c65b168a 0x16dc6754ab5956a 0xf446754e4d87a2) (w 0x394609080269c9f 0x5b46af8af9036d 0x281c0354af98242 0x394e0288b8a940f))) (q (q (w 0x1aa38bc5f50e2d 0x388c5054aef95de 0x9440ac4e55850a 0x1e4c5bc8bde9caf) (w 0x4843db87ad0e42 0x251c5a7890496f3 0x271c01d4e5992ae 0x20de6c98836938f)) (q (w 0xb0c1638e051b9d 0x68c12f81848587 0x2a32163c0e5051a 0xc8c19081a7090a) (w 0x5b41d283889b27 0x1fb434c8b289b9f 0xba41a78dc89c0b 0x124c59a4dc98476)))) (q (q (q (w 0x2cd64eb81b50932 0x1af272dc1150a62 0x1aa3a3c4a70e8e 0x16dc1134a6594ca) (w 0x7246248bd0844f 0xcfe19f888c9cbb 0x1aa26ac4d500d5 0x1a4c03542f785ee)) (q (w 0x1a6634c806a8d27 0x1aa34bc69700d5 0x19c403546738ce6 0x19d633a806a8ce3) (w 0x1aa33bc67700d5 0x197c35145b78b6e 0x1a9e32f86a68d47 0x1aa354c65f0d51))) (q (q (w 0x19ac03549f193e2 0x138632f84e08cd7 0x1aa347c68f00d5 0x133403546958d2a) (w 0x1346268806a899b 0x1aa26dc4db00d5 0x197c18244d989b2 0x1a46348806a860b)) (q (w 0x16e217ec2fd00d5 0x197c55845b98cbe 0x2c5658a806a9563 0x1aa2ddc5bb00d5) (w 0x1fb40354b8b9716 0x2fee32f8bfa8fdb 0x1aa5aec65f16b9 0x1f340354a239446))))) (q (q (q (q (w 0x1e1e3c3806a8f9b 0x1aa4e7c9cf00d5 0x22d4035486f90de 0x27be4f7806a916b) (w 0x1aa53cc65f14f1 0x2b040354345868a 0x2e4e32f8b929583 0x1302514ca2900d5)) (q (w 0x197c22444c18cbe 0x1dae32f876a8893 0x1aa60ac65f1829 0xbb403549dd93ba) (w 0x2146428806a85db 0x1aa637cc6f00d5 0xe3c0354c6d98da 0x2d5632f8b54871f))) (q (q (w 0x1aa5b4cb6900d5 0x197c3524a1d943a 0x3346668806a8d4b 0x1aa678ccf100d5) (w 0x325c0354c9f993e 0x2e565ca806a992f 0x1aa689cd1300d5 0x197c6824d119a22)) (q (w 0x342632f8d089a0b 0x1aa3d5c65f0f55 0xd1c0354cb5996a 0x326e32f8c9a868f) (w 0x1aa633cc6700d5 0x10cc0354d219a42 0x34d669a806a8867 0x1aa699cd3300d5)))) (q (q (q (w 0x1d40354445888a 0x296652c806a80eb 0x1aa5c8cb9100d5 0x5840354b4d969a) (w 0x36066c0806a82c3 0x1aa4dac9b500d5 0x197c6074b299652 0x35d632f8d74981f)) (q (w 0x1aa54dc65f1535 0xfec03542fb85f6 0x37de32f8df687f7 0x1c4a531c65f14c5) (w 0x7ec03547138cbe 0x3806700806a83f7 0x1aa028c05100d5 0x1f440354e279c4e))) (q (q (w 0x388e711806a8fa3 0x72263ccc7900d5 0x197c1bc41c98cbe 0x1de632f877886f3) (w 0x1aa6b5cd6b00d5 0x197c6834d7f9afe 0x337666e806a9a0f 0x1aa652cca500d5)) (q (w 0x197c2e1466f8cde 0xd9e1b3806a8b87 0x30da6a2c65f1a89 0x2bf40354c378cbe) (w 0x237632f88dc95fb 0x1aa26fc65f09bd 0x2a6403542898512 0x29a6534806a9533)))))) (q (q (q (q (q (w 0x185a618cc3100d5 0x2c5c03546178cbe 0x100e201806a962f 0x1aa5f4cbe900d5) (w 0x31040354db99b72 0x301e603806a9883 0x1aa6f8c65f1be1 0x3334035492d925a)) (q (w 0x236646c806a999b 0x1aa324c65f0c91 0x12ac03543b5876a 0x2c3e587806a8957) (w 0x1aa6a8cd5100d5 0x150c035464d8c9a 0x34ee32f8d3a8a87 0x1aa71bce3700d5))) (q (q (w 0x391403545d38ba6 0x391e723806a9c8b 0x1aa1a1c34300d5 0x30bc0354d8f9b1e) (w 0x3936726806a985f 0x1aa729ce5300d5 0x9b40354e559caa 0x3816702806a84db)) (q (w 0x3972035c22700d5 0x2bb440b42278cbe 0x205e36a89128cbf 0x13842088d0d1331) (w 0x1d6c3a18d1e8823 0x1b8431586a095db 0x68a10ac2150dc6 0x244a350c0e5030a)))) (q (q (q (w 0x101c6d846e193be 0x103422f84c093bf 0x117c2ca84c09a1b 0x13d42604db1881a) (w 0x16343674e5d8ace 0x31a2c6c67d179a 0x231c4734e5f828e 0x1b3c13b86f4918f)) (q (w 0x39865ae80508deb 0xf3a0edc1db118d 0x292c36748c78502 0x111469a86549cc7) (w 0x1b1c253865e888b 0x197e2978b031746 0x197c4918a4f1391 0x2b8c6c686550bce))) (q (q (w 0x34d62db8d8c8cbf 0x2c0c50b81eb0219 0x16dc4cf410d8356 0x314c3b186390f66) (w 0x4344918a4f1292 0x12744d9844d1a6a 0x19ec22280270cbe 0xa0c1c081ab0dbe)) (q (w 0xb541698d710502 0x82c108832f168a 0x16642b9862d13de 0x2b3a086c213148a) (w 0x84c10582111ae2 0x4341098a450482 0x6ae1408a88821b 0x2994316810d0dc6))))) (q (w 0x18b408686e304fa 0x17e46158658821b 0x32d42ca828115ca 0x84c08682890d1e) (w 0x10d8c5a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1825580289944514897476308764278790),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(16,846849518089030855946956030024),(18,114910240563337),(19,14362787926),(23,127008760782983),(24,118761685377159),(29,1425454),(30,1139544862318100653),(31,309514329630174497402702397472),(39,66498926925102680015872140),(40,121510666362994),(45,14564114486),(46,2332719768173730046861926101008415),(48,544759510679549847462585991314),(53,136904701288562),(58,1139547609687883890),(59,8892371075658583056529),(71,309521584070576447957808676896),(72,7890565457472423925014783756255249),(73,139104395952245),(76,9664061455),(77,614076294640189571752417296415),(82,1582191371073917348503010435743750),(87,11843327642267988451354),(89,37783211921949166198521888),(91,117659959230487),(93,117570471175457090184601610),(95,66498631664601462463430801),(96,127008761258150),(97,76473745614134474224230584),(105,2535548817783202240660741470543901),(106,7932964726946336424000),(109,846853145309220565352855535686),(110,282270278373146871828672757766),(111,2028471242300489109506482273075206),(112,916177787583101432530488442964),(114,8117414157133615882380),(116,1085497817962438868),(122,105563586494497),(123,64987511238522682488291475),(124,1139543208419590174),(125,1134992873239355453),(126,8892168412026620747834),(127,1010270902270517682980363075634),(133,544757697290793403921059741836),(134,9335137989215363416119),(136,11437526291493953937430),(147,542278793642921171429886263318),(148,8855405529915917942896),(149,309514329630111447007919161370),(153,13023919262985399754778),(154,105565598990369),(175,29319845736435318991872029),(176,1139547610426032242),(179,122407096840658888262115334),(183,188022327369750),(184,842259452384034912),(186,139104597156028),(192,5111711971772808855189187672096916),(193,7822338331537795268742),(196,1121523314097250473),(197,1139543212178243760),(198,66800826086393288456257672),(201,65289853400914029070958728),(202,1121528813869506649),(213,9335169526511208734893),(221,1040455773166362759),(223,19647221500728248306376718),(225,10201727009),(228,1135043453391888462),(231,7121285482350571135129),(232,85772108308513),(233,309521584070553912365539541018),(234,10470162465),(235,1080949679992610849),(236,136352327729185),(237,12214255649),(238,119859653066785),(243,869298093518168209),(246,80273610948643),(250,132505983983792),(251,91819019944070),(252,94018043199622),(253,9150670508343744839794),(254,124804368777350),(257,14905419600110310195234),(258,92918531571846),(259,95117554827398),(260,99515601338502),(263,1139547611097399374),(266,9335137989766931775669),(267,23757373539),(269,11437526291494759424041),(272,10847144907794660253702),(274,19647258389713345988214801),(275,41875712444584986988392238206501191712),(276,972895730301067431),(279,819750800968704134),(280,1035927981531652230),(286,239478555724302879372056982676053456799775627191435274),(288,139104395796656),(289,127006882013353),(293,475421870977296535680889659425),(295,931039717331005828323848421448),(300,1342097980676988938),(304,1581135),(307,837765199746654346),(310,16107987058),(313,7870367244415686452791706793541649),(314,13651694059682269716535),(316,29319845736440270149992480),(319,124258371403944),(322,1121528813870252205),(323,119859250315291),(324,1139547609687761010),(335,16107618358),(338,100067437764751),(339,4219246330294658346999938901188744),(352,2271877479334687806636249575604240),(353,58035080966602086868066337),(355,39216688545566505123084788173647356044),(369,10884029392041627942946),(371,12765583798204147130397),(374,127008157376626),(375,819754099772031030),(376,11289920815357093109778),(377,2398324453952576544793),(378,136353804386393),(379,99517816004722),(380,963853889651286094),(381,1017931725567844466),(382,102816350888050),(383,837769598330101906),(384,117570471193471488694116358),(385,12987052816778924777545),(386,837769598262722675),(388,282270278373169389826809610246),(391,1040450275608019079),(392,390660774542806199975480254115423709274138),(393,792729752825061391),(394,57123921881760154756759566),(398,544749839051600474697813344396),(399,134702188298408),(403,544759813944144032382082695302),(404,103371201177185291808202822),(410,30831298194872739230449698),(415,1116976276981882910),(416,131953878229050),(417,75264044954694361174982770),(418,9187564043225642942578),(419,1017931727581429874),(420,37783212025555599678210098),(421,13652184952592550117426),(430,503638508511097501600358499547805483597858),(432,11806461178465904492561),(434,55315034689386229911437448),(435,9187564043223428407410),(436,12953534522),(437,1121528813869990061),(438,1121521114201645228),(441,126458670014677),(444,1121528811319795827),(455,1121530462801936498),(457,15168282794),(458,1139543211306008777),(459,1049465171511795922),(461,1425487),(469,2535600816706162261670368614023197),(471,29319845686869884500394006),(474,1139547609688113266),(475,139104932995265),(497,139104395927753),(498,1085497268072161446),(499,11806479192865622130736),(506,98967590600800),(509,1017933924591100018),(512,1017924578943811722),(513,986406526431354994),(514,14794739153262386675778),(520,36225742939086399965909053313461141619),(523,3579060206902842753046),(524,131953609793590),(527,12027736546106405347334),(534,67133518578307852587661242631723483170),(537,76473745632148873740353650),(543,58031317285805668635426830),(548,1135044009322422387),(549,131957033410763),(551,9187577548526832779416),(553,128102769434758),(556,2398346975798534291481),(557,14942159955973048975366),(558,62870636662092568835793031),(565,14362001441),(566,32946106614362808659296262),(568,63140865388219903148654454255768895554),(569,122406174417886809864421391),(574,1425438),(583,29319845736435318991872026),(593,8782716688776668839248514517295126),(594,1950141653927059482),(596,16107307089),(597,8338896712343852466290),(598,12987016787981905428497),(608,8117553798412569755763),(609,7564079388915934544008),(610,7505328435577908255056601729613842),(611,282280555275775397087943393298),(612,846853145309220564801958363154),(614,118211795902578),(615,118211795427475),(616,120410819158130),(618,120410953375858),(620,118211661160562),(621,120410684416114),(623,8080637785666051260531),(624,981901281160478835),(626,120960977133715),(627,16617236399593237087901235419493253126),(628,139104395854000),(631,139103389319341),(632,71636972158769917806723212),(639,1135043461982658740),(649,26297162157928486757777430),(651,73752592532275843088703636),(654,777492843671939859775008243771),(656,1121523315976626377),(661,122408203798455938494070850),(665,72844901912760708811284618),(666,869298643206905886),(672,65289410557456870878118033),(673,1121522765482598514),(678,1121521666105114777),(680,1117012018962522312),(681,75264524642103368145567896),(682,26297162157928485549760526),(684,1558366973212639306),(685,27808651527870649867649038),(690,8080646800015419990166),(695,8117553797862142460051),(696,37782916774043986778521632),(702,57128423418805974448898184),(703,132505111470256),(704,1032479775902164654429017956383),(706,123314123386407213708361757),(708,86742825904327641916506138),(710,4237311749011185027091816076414821594164592668),(711,132506319544525),(723,626464157735231702525732356240),(724,9335151500566417998024),(730,14362820694),(731,15504007282),(732,15436898419),(733,9298276030116244635762),(737,9335137993614417010803),(740,9335137998563024797872),(744,120960977551507),(745,1040449172807925874),(756,13557440685),(757,27808651527870649867649046),(758,13282160193960348811304),(767,12617969311018801094687),(768,9150670557827942711496),(769,9150666051479267647654),(772,1044962122311319761),(778,62871706577752443885592712),(779,777502511240898437642916806682),(782,1639371844329504812),(788,112713499254954),(791,1085481873164337325),(792,1135039063399170220),(793,1080990364205138054),(799,1819515828954578990),(803,37783101264017565484982304),(804,626472622171486023923079970931),(805,1121528812594897041),(806,9187564043225575850098),(809,1085492868750647441),(821,134705409843314),(822,72845455256526777952116878),(823,9039895508444775866482),(824,134155586912370),(825,134155586650226),(826,134154512908402),(827,1099002567986659442),(828,124258908258418),(831,13872496542212319518776),(833,5050916748228279694518374927654944),(836,13724918087124272185396),(837,2515308503280075497729613917339700),(838,139104060121269),(839,139104933027954),(840,136905641074802),(841,136905640812658),(842,139104664330354),(843,139104664068210),(844,134704470073458),(848,544759510679549847462585925770),(849,1135043461982617715),(850,9150688572223633391731),(851,1117027411990839411),(852,1135041810500321395),(853,1135043461982617780),(855,859166961513258265664530341919),(862,10551893412126692392977),(867,1116998272918601785),(874,8855301932278463569979),(875,139104395853993),(876,15838961803),(880,16107651130),(883,1085497268072161425),(884,14351864145614343323654),(885,13651153631026661179442),(886,14315123789751604543522),(887,2312442300355490579888528234397714),(888,15089733908562725388294),(889,14499591230488700059682),(890,67964488909673283996701188193312374818),(891,3449143),(892,3514655),(893,3547451),(894,1085494517279621265),(896,138548935098401),(897,3481873),(898,66497856869815823421882521),(902,3514649),(903,3547417),(904,1884334),(905,981902925864427635),(906,284754017687192385712879280150),(907,1121523315372531878),(908,3383583),(911,1121530462063755417),(912,3547423),(913,33853944681719847509622818),(914,14794739135668052885538),(915,14499591248083033849922),(916,1139543208688459806),(917,3187043),(918,118210990121095),(919,3186983),(921,52174227224088951467270344049946738698),(923,626470506366937860168507170961),(924,3383599),(925,75264524628593670587252920),(926,3186995),(927,1121523314298642585),(928,8412584596254762442891),(929,3383607),(931,29319845682366284872990737),(933,3547447),(934,3383611),(935,3416379),(939,1711498158918041660),(940,80273610948638),(946,3547457),(947,3187015),(948,1121528813869965457),(949,9335137988667957125235),(950,14647165200672710262850),(951,1139543212379734217),(952,14942313105852063088706),(953,15052993570294320398402),(954,1000285777286429109445917474850),(956,76171514199764863649734771),(957,1080925489730166817),(958,2398324453952106733582),(959,12987070831177367224352),(960,3383631),(961,2398324455051618361358),(962,3481935),(963,1085494518219350130),(965,3187027),(967,1080944184179867760),(969,3383639),(971,3449175),(972,3514711),(974,702641815480746012),(975,3383643),(976,1292583126337929242),(978,1121528814205984976),(980,136128400686889749762659555718424179056646),(981,76171477031524700146016371),(985,3514721),(986,3579064710499651502097),(988,16106512414),(991,130306826453197),(992,1085473625149415454),(995,12886081569),(996,1026942225773822109),(998,1139534964968824946),(999,65288746582760457151651976),(1000,1022612221130992629449635618845),(1001,11806208973589243494429),(1002,455612715245090992391564951686),(1003,3416435),(1004,3449203),(1009,9150404801458388541468),(1010,132505983885488),(1012,114852565094406981989965883),(1013,564567458592767445992035500180),(1014,76171477261239070421041266),(1015,1135039062661112010),(1018,8412701700842472407194),(1019,1085492869690138804),(1021,11806479192865622130720),(1022,11806208971389213605905),(1026,3383667),(1027,126456722890785),(1028,12765561280206010277919),(1029,66496823744058005491163275),(1031,15503081502),(1032,15839346787),(1035,8855301948774091194429),(1038,9298276025712023183453),(1041,810742502202146832),(1043,62871263855890825760309384),(1046,75264192533143952200892568),(1048,12953255960),(1049,1116998272919207993),(1051,105563317084184),(1054,849264650346164774728439889952),(1057,1035911484024758359),(1059,1896079222515712050),(1060,7651246110),(1063,29319808829440772280672285),(1064,990912325082046578),(1076,12886147105),(1079,124259646742642),(1080,34760233285634986286137366),(1086,1116971880478400527),(1089,990912328639144093),(1091,1035933474257379361),(1093,14027432106),(1096,37783175050993312446734415),(1097,1135043461982617785),(1099,819735405792378934),(1101,837749804301860922),(1103,864771402066083904),(1105,80273610948686),(1106,26296202859679909463449626),(1107,14315123807345938333762),(1109,981883686357368922),(1111,80273610948704),(1112,36574286156372784414244886),(1114,124259109585010),(1116,14020088509750865256508),(1117,1080981568514555993),(1118,8296213655892576140887563882840074),(1120,123617277192009961460531234),(1122,1135006073687965820),(1123,9298023808194401697969),(1124,5050916748228279694518374927663136),(1125,12281446446),(1127,136904768463029),(1128,62870636594534725597585454),(1129,11806479192865622065184),(1130,1425504),(1131,2398346971400487747601),(1132,9187564043225642967154),(1133,53199119357155448965939336),(1134,1103501769634365555),(1135,129756130787467),(1136,1139547610493149365),(1137,921139219441970303187357958226),(1142,1121528813870096557),(1149,138553095594014),(1155,963872582959571002),(1159,15369502753),(1162,7084342435913606955041),(1167,65287897906425678936473735),(1171,125906967076897),(1172,15436611648),(1174,127003996086386),(1186,12618009843414642122777),(1193,1135041811104497820),(1196,8043744286519219970071),(1197,1884207),(1198,3579078226246335963158),(1199,277330306866150144393750085666),(1202,806238351946498182),(1203,1966127),(1204,1135024762164027481),(1207,1139547609419407541),(1210,37781108803955435071840278),(1217,5821665632541562634455208732065824),(1221,12986944727088460570656),(1223,1966309),(1224,1139547609620979900),(1226,124806650757288),(1228,1026919682631073959),(1229,1966310),(1230,12987052816778924843040),(1232,138554572243023),(1233,12987052816778589241376),(1236,1139531116678127770),(1237,8892375604000712237256),(1239,16644964472),(1240,1884256),(1241,125359158403281),(1242,131956630470770),(1243,2629919),(1244,1085494517749383337),(1245,1117024659184681049),(1246,10551947470165694996502),(1247,1589806406348177440),(1248,1292568830941724704),(1249,3449209),(1250,36574175444400737622622240),(1251,1121528812326428718),(1252,596758433233301089616807788576),(1253,837722313356206107),(1254,132506990485703),(1255,127558852591730),(1256,1026940026482163865),(1257,3088737),(1258,36574286124865180886564896),(1259,710606902247952746125117874198),(1260,2892063),(1261,36574286084320138514333728),(1262,74962256293719261088104562),(1263,136354006147224),(1264,8855419025868775497821),(1265,86441553801713007995387935),(1266,708131022280062442320593084447),(1267,9335038905077034336289),(1268,1040450275608043655),(1269,10551947470165694996494),(1270,86441775180659589822799886),(1271,1139540462795399282),(1272,842271545871089778),(1273,11437526296992653131814),(1274,837771247731761298),(1275,118211527385238),(1276,10551974489564368805902),(1277,134704738697353),(1278,139104596893867),(1279,2629947),(1280,309514328670813196232205615135),(1281,139104396050640),(1282,1121523864993988761),(1283,1139547609016713330),(1284,19647258394216945615552526),(1285,75264524642111064458494120),(1286,1121530463808848073),(1287,12952387614),(1288,13688047119174080364604),(1289,2892097),(1290,1445708812874547232),(1292,1139543212044296410),(1293,542278794823679445675146977338),(1294,8523422702080227901554),(1295,869293696008462448),(1296,2580767),(1297,9187564043225643262066),(1298,1134987379708313724),(1299,594245071879327059109264850984),(1300,986407080079966322),(1301,1139544860908757149),(1302,10551803340134145040398),(1303,2629943),(1304,72845344589573134576918664),(1305,27808651527886044909617183),(1306,1121514518809354390),(1307,16926990787607296603275286),(1308,2810143),(1309,26599578080272879938953242),(1310,3088727),(1311,10588949044705781800982),(1312,963870386218524806),(1313,132506319282349),(1314,1139536064883155144),(1315,1117010367546597430),(1316,1044962120432017577),(1317,3416445),(1318,75263602133733207933354120),(1319,1116998272918749241),(1320,16980418748),(1321,1966110),(1322,12885827648),(1323,16107700288),(1324,1139547609419415666),(1325,986407080079843475),(1326,1035946675981140177),(1327,34758831188952601950732314),(1328,18136064257745605194104854),(1329,9335169526510470668403),(1330,129757875617906),(1331,3416411),(1332,995413728706117746),(1333,66496823744058005826723980),(1334,1139543210634641553),(1335,136904835448911),(1336,121508719665298),(1337,75264524664630714949877934),(1338,1884190),(1339,1135009371148263485),(1340,623997044324473769616368926835),(1341,12885426223),(1342,12886327360),(1343,19647110820264355939139598),(1344,1026919682631098536),(1345,1139547609419391129),(1346,16107913306),(1347,132505111175335),(1348,9335169526511208628397),(1349,1035930179346415643),(1350,544755279439118145865691332752),(1351,1139543212715114672),(1352,8560329705972183711912),(1353,1139544862318362829),(1354,138553096110173),(1355,72846304000435343800713352),(1356,1139547608479801458),(1357,1017933926671949939),(1358,284755830743754298146871984154),(1359,6494024117452704669832),(1360,1445719259778662482),(1361,1445719259778662450),(1362,7084382987553988771984),(1363,37783211994006760236449824),(1364,9335174030110702010446),(1365,3039543),(1366,65289669010057027776749704),(1367,3121463),(1368,9298280537014675341427),(1369,8117553796211801292946),(1370,8560329705972183736494),(1371,13872496542762679066649),(1372,1135043453391888414),(1373,1441255788969918496),(1374,8892357563211104788625),(1375,19647258443765338347929626),(1376,129757875880050),(1377,6863008486290155315225),(1378,4888625262593950509262858871750796),(1379,1121523315238314134),(1380,15167873163),(1381,1085497266260017296),(1382,75264524574524632911257745),(1383,139104396001450),(1384,111834973429807369564209202),(1385,139104597450972),(1386,864791192133902366),(1387,13651108582383788974135),(1388,12618550336945597931607),(1389,1121521666105204940),(1390,139102986403957),(1391,139104060407989),(1392,11585073225236054728730),(1393,1085497268072218825),(1394,76473745632148873740386504),(1395,12654858277971051143182),(1396,837765199746654363),(1397,5132046385739734056614862401945740),(1398,11843327641718031310870),(1399,1035946121862733938),(1400,7084252354570109820987),(1401,8338851670303486361755),(1402,16107872465),(1403,70125667395848190443806784),(1404,284755831075917288663582760974),(1405,129757070311563),(1406,9187464955233519591538),(1407,8412584594056007590023),(1408,1139547611097399465),(1409,36574286124867380379582496),(1410,105557411618831),(1411,702614324535320603),(1412,7084346957107501006992),(1413,29319845722916825407553568),(1414,12987016787981636984849),(1415,986407080079573106),(1416,8412683683694915035271),(1417,8412701696994047139994),(1418,1017933926604423282),(1419,1139547609419292786),(1420,118211594494102),(1421,1139543212379414673),(1422,1139509673315147823),(1423,120410617782426),(1424,10551929440923711389721),(1425,1135026959375114270),(1426,309504657042854804172140847118),(1427,37887480728195765903539943364824760456),(1428,134155922456690),(1429,139104597278893),(1430,16926990841650492131688462),(1431,11806479192865420607517),(1432,1085497268139204777),(1433,1121528813870252208),(1434,240186967199484584104573526038),(1435,29319698112917294823981078),(1436,29319698112917294823981070),(1437,596758433233301074223644999712),(1438,10551803340134145040406),(1439,68916704768357243251392650),(1440,12765709902292852490266),(1441,29319845736440270149648410),(1442,132506990485680),(1443,900821639964467334),(1444,8043618171432042995739),(1445,139103389311181),(1446,1032495794575179479632694444058),(1447,37782289463144991374442527),(1448,16926990841650492131721238),(1449,1040450275608289415),(1450,1135041810500395123),(1451,1288114707659669518),(1452,12987052816778052313120),(1453,132506722082961),(1454,8043753311868605218931),(1455,972895730301067417),(1456,55616491349509745386070151),(1457,1139543212044271820),(1458,36574286205931623916429337),(1459,206716307021912),(1460,559615093345517799776568885302),(1461,86444910960509036817276950),(1462,10551929453568162258970),(1463,1134986279256711183),(1464,85772107784223),(1465,37782916774041237999468570),(1466,539789007449265794708884676622),(1467,9187523510829668024489),(1468,106690950599804599530684447),(1469,6937292252650342671580691286982687),(1470,9298280541962477576307),(1471,118761685926023),(1472,139102986518701),(1473,139102986543292),(1474,7121262966551994310710),(1475,4462667441651053929332178511077516),(1476,1121523315976634537),(1477,1139547610761887858),(1478,26297162157915291007500302),(1479,1121523315976364201),(1480,1121520564311597170),(1481,8523377665534265466995),(1482,1044962121505898610),(1483,70125667467947568205463687),(1484,1121530463808970968),(1485,1711502556964552764),(1486,12765561280205473407007),(1487,120960977617101),(1488,297140974714950986839901093940),(1489,36574286156395326617550880),(1490,1121528813870317752),(1491,8707773032181896937627),(1492,9187514494833447813320),(1493,1121523865061171353),(1494,1121530461929537689),(1495,3514715),(1496,120410617634955),(1497,11437373169657520209951),(1498,105563586043937),(1499,9335169526511208620205),(1500,129757540466892),(1501,9039940542243771400392),(1502,1697892797673570336),(1503,8892272008013733568687),(1504,1044962121573015718),(1505,1139536064882999453),(1506,56221766037669437796352171),(1507,132506990280809),(1508,1044962122311000233),(1509,1139543211641249949),(1510,14020088512500852293692),(1511,139102986281117),(1512,36574286124867380446691360),(1513,1139543210836074669),(1514,121510666248348),(1515,123616834470152191827386402),(1516,1292568831210225696),(1517,284744042757759830836367278102),(1518,1139544860908806301),(1519,10551929453568162258958),(1520,10551947455322220896270),(1521,33853944717761840547381292),(1522,11843201539279130247199),(1523,1139544861982810317),(1524,1017931725836279922),(1525,4612122915974116933661),(1526,1026942225639629000),(1527,517249969341432039186687935647780430217282),(1528,120960977616923),(1529,62871226962395530910769183),(1530,1139543212178481356),(1531,1121528812863619241),(1532,139104395952309),(1533,9335169523761758765171),(1534,284752505349182113926925770781),(1535,120960977182859),(1536,136354006221005),(1537,851282596369686674),(1538,9335079442422691332250),(1539,626472923923384140555722621042),(1540,1085497268072095913),(1541,1044962120432017543),(1542,66497856833787026402918545),(1543,626472622171535567917967384691),(1544,6493974569610130817105),(1545,1670883296013762582),(1546,9335169526510537777267),(1547,1121523315305160857),(1548,20771215915288153484462613428554760226),(1549,1085494518957547718),(1550,12618090910408166268950),(1551,981886983751221391),(1552,309521584070535900715876286496),(1553,1139547609688113333),(1554,1666456664415027250),(1555,1085494518957662409),(1556,1139547609419415733),(1557,76473745668182069678473425),(1558,16926990841650492131713038),(1559,1139540460714762354),(1560,9187518998982092554354),(1561,5050894460773731803735194545209366),(1562,8855274888140710928435),(1563,9298280537012527595635),(1564,284753715308032908034016804895),(1565,1139543212379472041),(1566,1121528813870227632),(1567,116009685147786),(1568,1040449724912582770),(1569,29319698112935438443741216),(1570,1292581477406097430),(1571,9150670557827942441133),(1572,1135026959375114318),(1573,1581102),(1574,123615100291544634567647238),(1575,11806479223652350337056),(1576,117269494144196338226946082),(1577,792352958149339777467081490464),(1578,29319808829428677921341469),(1579,122105197422654854925770786),(1580,15436529718),(1581,837768498281513018),(1582,114912589840528),(1583,450647957474929413375727951926),(1584,69823878784448976383066262),(1585,98416425255046),(1586,65288783476248604570755208),(1587,8338874179505261527154),(1588,1035946125889290374),(1589,1017933926738837618),(1590,1017933926738862194),(1591,68312389450507019835555954),(1592,8523413684433464967302),(1593,11806208973588706598929),(1594,1040450824424702118),(1595,8117432186925086769185),(1596,571997215002210520882378014834),(1597,1544798451580813362),(1598,544759813427198308464242081834),(1599,916113412467674390415538610231),(1600,11437499272096421175334),(1601,128107534688406),(1602,1040450275608436886),(1603,96718677547955175890878481),(1604,1121528813870399654),(1605,102265051004955),(1606,1080966175620202523),(1607,299616249518986732075724759071),(1608,66498483964537087903039633),(1609,12214255663),(1610,26296202859679909463449614),(1611,9298276030114096889970),(1612,98967590600734),(1613,9335169523759611019379),(1614,864790096045736000),(1615,9298276030114432434290),(1616,1040455773099180166),(1617,127006881923186),(1618,127558852329586),(1619,995415378779332754),(1620,102265051635847),(1621,139103388950701),(1622,788210208870621214),(1623,837755298839748666),(1624,139104396050608),(1625,58035302232911941988392974),(1626,1139547610761625714),(1627,435806883542358030672054009992),(1628,7708108006276379231926934898696224),(1629,127006881923171),(1630,120406858768467),(1631,15906709713),(1632,1134986279256858705),(1633,9150449853955188408377),(1634,132504708554922),(1635,132506319184045),(1636,702640713217220636),(1637,14295900304),(1638,1040456872812445810),(1639,11806208973589243486237),(1640,124257230561394),(1641,1085494518957547689),(1642,1085466478122246174),(1643,9150666030035837517881),(1644,65289410719586457463455889),(1645,869298093518282912),(1646,70126220960346173643047026),(1647,1121528814205984944),(1648,119860794843274),(1649,8707854109071897878667),(1650,139104597450940),(1651,16175112368),(1652,9335137994166723362996),(1653,1062973769357050028),(1654,66196547657538609962229900),(1655,385054),(1656,127008157278322),(1657,7859263322892843270280),(1658,75264635322574959376261330),(1659,1121523315976298665),(1660,1135039062660710570),(1661,614090803558139179633424572587),(1662,1116991675178483832),(1663,986374640459890766),(1664,11437499272096353927190),(1665,1085495068780265643),(1666,9335169526508390031475),(1667,1135041810433212531),(1668,9298239943588489093232),(1669,819734300642762767),(1670,990912328907726963),(1671,9150404784419448447030),(1672,1099002568590942322),(1673,986407080079450226),(1674,132505983885485),(1675,85222285762590),(1676,8412710711340798935190),(1677,136903225057464),(1678,1531950),(1679,11437499272096421175318),(1680,986406527370879090),(1681,139104395690160),(1682,98967590600782),(1683,8154420235271450837128),(1684,1116992768381034553),(1685,981886983817388059),(1686,96718677800160054364004384),(1687,75264524642109965081100456),(1688,1035926881885814886),(1689,8412701704137785655410),(1691,11437373169657520111647),(1692,810742502202245148),(1693,76473708761178724458242163),(1694,12886179873),(1695,132505849667754),(1696,11806208974138932191257),(1697,786479),(1698,1135043461982658675),(1699,5111707026057354508643886771110033),(1700,9335137996365880688828),(1701,64986551913254707258335368),(1702,564565645203929936007949082760),(1703,119860459298963),(1704,986406529921056882),(1705,122408351372412926619615298),(1706,1080962878159519856),(1707,11806461196059701379097),(1708,123315045737123898500644930),(1709,124259512213643),(1710,9187564043226314358984),(1711,111829881506892948957519927),(1712,71333560125763489681875089),(1713,10847144909444330348550),(1714,10847144907794660253719),(1715,123617129618052973334986786),(1716,1666447868389384290),(1717,68916815462319288170643570),(1718,9187500967539676381337),(1719,7084207325725359611937),(1720,1026919682966642856),(1721,131948911910927),(1722,1139543209829310579),(1723,1139535513248047272),(1724,1121530463808970936),(1725,8855419042361449373723),(1726,56826044448500371395133588),(1727,1121515067424546930),(1728,1121523312553697394),(1729,86446239720557494717898774),(1730,1292566082363932698),(1731,10551974491763392094230),(1732,648571677890060319),(1733,76473561187226134781599920),(1734,16644882552),(1735,69823878788954775369646194),(1736,105563317608481),(1737,544756790485752738703819907216),(1738,1139543212379611305),(1739,1116976276981882958),(1740,9298275989428407902297),(1741,1134992874514653262),(1742,12482723887),(1743,10200932376),(1744,11585046203638290464813),(1745,12885540897),(1746,869295894763380881),(1747,8043649714780571410522),(1748,9335137993064728445102),(1749,284753715345052498618726211606),(1750,9298140900131283918875),(1751,1884353),(1752,1139531116610953331),(1753,981886983817895994),(1754,66498041368780108440174737),(1755,564558995374124356240726499467),(1756,1121520565586559090),(1757,864776895597092923),(1758,7121294487350735511648),(1759,8855401009271242760281),(1760,7896044216647773003834),(1761,16913318012),(1762,8486484127351483146333),(1763,96721149956649937485103136),(1764,52174531559270023069093006316749070382),(1765,11584825526706189361181),(1766,37781108803955435071840270),(1767,94905288935630121780789279),(1768,9335137994165582364860),(1769,1117024663345430617),(1770,1117010367815032890),(1771,119857236893723),(1772,925792),(1773,1135039057291722886),(1774,435807185773817442327222927495),(1775,55616380669045303061651592),(1776,7748470262960195641433),(1777,435807790716356108556700885127),(1778,68915413320603656676008073),(1779,56825306493165181198278796),(1780,981890278393331745),(1781,1139531116342124698),(1782,129757540466897),(1783,9335169515515353694236),(1784,623997044324473769616368795763),(1785,15436824666),(1786,1884343),(1787,76473708761177622731669619),(1788,15436562490),(1789,121510666264714),(1790,1499182),(1791,7084401006901038776476),(1792,124255217016946),(1793,123314123386405015691821122),(1794,76171477261239070286585970),(1795,1139543212044165293),(1796,33853944758281041174921250),(1797,7969808679346279465096),(1798,120960977617035),(1799,9187564043226314383574),(1800,8412584596254762442899),(1801,8043645190834743615543),(1802,1139543212379463849),(1803,27808651527885493341773846),(1804,284752808613717738307371589654),(1805,15975443353523980730400),(1806,12987485177736650776608),(1807,11879669806),(1808,309519768837001462063827255318),(1809,9187564043225642999922),(1810,10469908508),(1811,68312278770055771986509938),(1812,1085494517279613073),(1813,65289927079803932852248712),(1814,131948912058401),(1815,309512515282083774287235506198),(1816,16106913871),(1817,10469367836),(1818,7505368117057444026126415715549268),(1819,616564568016476080483823935602),(1820,74962293128634769458602077),(1821,1139543211641364653),(1822,9187564043226314358957),(1823,217903744039531901117022855194),(1824,7084252335878412132379),(1825,16107372568),(1826,121510330515570),(1827,72846304054484587716984946),(1828,117269494288334069109948482),(1829,3246987287826171904014),(1830,8707903640419381379186),(1831,1062973769826812076),(1832,963870379506655255),(1833,9335174027361251942514),(1834,616566985868173859837609050226),(1835,70427898747188300177637512),(1836,623987673119540767767350476831),(1837,29319661214943689786515481),(1838,8117553800061971415155),(1839,537328847096122236276697055372),(1840,8154442784060074524870),(1841,1878069771875745852)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568132 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x83a0f5c5b9159d 0xb144d9803b0c7a 0x29142fc8b450caa 0x7aa222c62d0426) (w 0x111437188ed04fa 0x37da0f5c10d0c5a 0x34141dd85b9176e 0x260a222c10d03d6)) (q (w 0x9c5ef81551066 0x22c0128ca91482 0xab4602851b0e52 0xcbc10883811a7a) (w 0xeec1ce8d750416 0x175c69d8bd30796 0x195c13e860f0bb2 0x104c27c85070cf6))) (q (q (w 0x18b46c58b4514c6 0x34141408213088a 0xf72012c10d03d6 0x940f58d050776) (w 0x960868d75065e 0x43610883bb1935 0x1f1c31682d3151d 0xb54109818a82ab)) (q (w 0xf1469e415582aa 0x34ba0aac1550796 0x7ae1058cdf058a 0xa141c0c5b91431) (w 0x941e5862d196a 0xe0465a44459796 0x33821c0c3cb0c5a 0xf942f4822f000a)))) (q (q (q (w 0xe0466f8bc3058a 0x84c105832f088a 0xe065e5862d004a 0x3412222c9cd1835) (w 0x256a1c0c3810796 0xb146b8803b14ca 0x84c10582110316 0xe0631683cb0702)) (q (w 0x18b43718bd50b91 0x21d21e2c3c505a6 0x24244858907109e 0x1136197802710aa) (w 0xf161c080250789 0x172669b8c8110e9 0x2d8a307c5e70d6d 0x197e2dc80251c0e))) (q (q (w 0x1b8a394ce411241 0x17bc4768d4917aa 0x242a419c62d0426 0x19ec36e85730b5e) (w 0x1d8c4e187b30d66 0x330c48083e90ebe 0x241e32b85e7122e 0x2b842d78b0712d5)) (q (w 0x1d6c3b1874d0f66 0x16bc0b181329307 0xfa46e3892110ae 0x58c4bb41339306) (w 0x2b8439487e306ae 0x293c2d787b70df6 0x241c2b9832f0266 0xe741408bd3093a))))) (q (q (q (q (w 0xe04419810d1a0a 0x5541e2865f004a 0x1aca099c32f0c5a 0x255448e8163977a) (w 0x16cc42347298d8e 0x375c5708b630ea2 0x2f4c24e890705d2 0x434682839d0502)) (q (w 0x30543168155078a 0x941c0865f1066 0x4cc595867b065e 0x4ce1ab8162821b) (w 0xa240fa8639041d 0x2a3c13e8a6482c7 0x197e086862d1512 0x391454c8d4f05fd))) (q (q (w 0xa2427484810b42 0x94108832f0cbe 0xa261c1810d0702 0x1b7c2818d150b41) (w 0xa24140865f8dc6 0xa261c080250c5a 0x245c1408bc70265 0x5543168e3b0dc6)) (q (w 0x339459481aa8fc7 0x34542d0869509ee 0x4341c080250fc6 0xeec32f41ab8512) (w 0x9431681ab1202 0x6ae14483c50702 0xeec14081631221 0x6ac65a85a191da)))) (q (q (q (w 0x6ae086862d0512 0x2852144c7b30b5d 0x330c32d83e9093a 0x18b4480890b0b42) (w 0x2a222d0c2810776 0x18b414089fd14ca 0x4340d5867b007a 0x371c1a68a588d2b)) (q (w 0x1f44274875b1366 0xa04109896b10c2 0x18b436e85730b42 0x16ba109c03d0776) (w 0x2f4c3e8849d0f5a 0x84c0b1886512e2 0xa042d0869511da 0x19ec36e803d0ae6))) (q (q (w 0x94316832f0356 0x4341e2838102aa 0xf41ce865e807b 0xf631680250702) (w 0x1bcc1d4861b0da5 0x8c20f87770e4e 0xcda086c2390862 0x30ba0b1c3391aca)) (q (w 0x166430f83c90ed6 0x243c5e1859b0ca6 0x20406741ab8f8e 0x17f432e421385aa) (w 0x84c00782db0473 0x2f0c32980470356 0x6e43e3890f10d2 0xb7469141ab8b36)))))) (q (q (q (q (q (w 0xddc0074381878e 0x29441ddc7eb06e2 0x21c081819d01d6 0xf1c0aa83810386) (w 0x2c0dc859d0356 0x22140e088628357 0x11c413438192fa 0xf1616e86530826)) (q (w 0x215420fcc8f0ce9 0x48c077885d07a2 0x21ac005800718c6 0x4141dd4431876e) (w 0x140c2c8885f0862 0x2c2b98089078a 0x168616e8a6c8863 0x11ac1e8841f0899))) (q (q (w 0x26141dd8c630246 0x13dc281859112d6 0x10c41e281c1020a 0xe04003857316e2) (w 0x6e40ea85a10112 0x76c1db81550016 0x107e0d58d3d07a6 0x113429787150ce9)) (q (w 0x318c091846b07a2 0x16441dd887f021e 0xf1408284f70a06 0x3e4440884d03a2) (w 0xe042d08089083e 0x7541e981db02aa 0x1c00581ab1a7a 0x56207cc5730372)))) (q (q (q (w 0x32082caff0082 0x37920d5c37106ee 0x6ac1fb81590782 0x13f428281050eb2) (w 0xf1402382a68777 0x7441dd86530826 0xb741c080f91102 0x5540dc81d50b42)) (q (w 0x94c0ac41d19a7a 0xf040fa8657001a 0x6ac1fb86db14e2 0x22bc0e0879c854f) (w 0x349c0168cb68777 0x2241dd8041078a 0x5540e88b71054e 0x7541c082dd0b42))) (q (q (w 0x22607c81b91a7a 0x420c5c2dd0315 0xfda008c8af0396 0x4457f800905b2) (w 0x62c043819d020e 0x166407c81b9030a 0x2241e883c70b3a 0x111c5ae401182aa)) (q (w 0x4bc4e8815900a2 0xb6400681070fd6 0x140d582a70826 0x166c07c81b90022) (w 0x554044859d0b32 0x62c0e1401187a6 0x44043c089078e 0x6161928ce48023))))) (q (q (q (q (w 0xf2408383e302b2 0x73412082db193a 0x1f1c43480470426 0x22ba0c5c1b90112) (w 0x66403d8151024a 0x4940b88c1e8387 0xf240838e0b033a 0x2fcc57582db07ea)) (q (w 0x11c10985990386 0x194c0c581b910d2 0x167407c84130f8e 0x5c600880890b36) (w 0x1a340978651172d 0xfd43e78e0b18ca 0x11c10980f905b6 0x22ba0e1c1b90112))) (q (q (w 0x66403d8151005a 0x5c40e18bf3019a 0x62c43480470372 0x3e420987c70ca6) (w 0x44044859b0b3a 0x16742cd841307c6 0xf8c20940118112 0x5c6044859b0b3a)) (q (w 0x1ec656891f0155 0x62e06780cd0332 0x33541e4818518c9 0x194c02381710316) (w 0x3e40dc87c710d2 0x166c2ce80110826 0x398409741718112 0x31943f58043088e)))) (q (q (q (w 0x104c3e0810706e2 0x2bfc3ac404387a6 0x10a0c2c2a707ee 0x21c0aa818507c6) (w 0x442098171078e 0x16642cd80f90372 0x2942008c0890b3a 0x444be8927078e)) (q (w 0x336c11740118112 0x21e3dc8a0e8087 0xf4c02140898022 0x3e62218c748087) (w 0x5561ea86370075 0x4443481719302 0x18dc4224185838e 0xf5401d8011030a))) (q (q (w 0x226434808910d2 0x219a0b8c1c102e1 0x34f4043817102aa 0x31140da40878022) (w 0x13541ca829e82e3 0x34ca0c2c8f5148a 0x31bc6358e0101da 0x31ac3378d108317)) (q (w 0x225a0ccc8f50316 0x2c7c56d8d131762 0x62c63582fd09aa 0x2e140f441c391ea) (w 0xac68580c70192 0x6cc087808b0a4a 0x1c6443981db0362 0x2bf429385ad0f5a))))))) (q (q (q (q (q (q (w 0x2da424084891a26 0x56c0bc817d0b46 0x13540ed85bb0386 0x15cc47a818b18da) (w 0x129468c417990de 0x5e42d685950f6e 0x21cc689852711e2 0x13540ed817d16d2)) (q (w 0x5e62b988f50316 0x21bc0e181850b75 0x56c0bc417d89aa 0x23da0bcc19902fa) (w 0x16dc62c417d8c72 0x914177417982f2 0x388c6448e3d174a 0x36c51c81b2830b))) (q (q (w 0x3134378878b013a 0x46c08f8773114e 0x104c3b788fe81b7 0x127406d84e30b06) (w 0x26745ac85b108de 0x76c474889511e6 0x5e4013855711ea 0x104a06dc5b70b1e)) (q (w 0x163c30f89ef088a 0x10245ca41998b6e 0x66435885bb0bce 0x143425c8b290cf6) (w 0x1eb43d887931386 0x61447e8a4701b6 0x9c47a85b71c8e 0xd343fd40db82f2)))) (q (q (q (w 0x23e406d817c830b 0x283206dc8e50c6a 0x187c219868f07c6 0x36e06d88f08387) (w 0xc7c0038cc718e1 0x134445a8b2918ce 0x10642c785f10826 0x16dc65189cf048e)) (q (w 0x36c20a841d11ee 0x36e0bc802711ea 0xd343db876507d1 0x7d424e86c30b5e) (w 0x93a0e8c5730cb6 0x23cc6a98d0f0f86 0x30f20eac8fd11d2 0x2e941a041e9859e))) (q (q (w 0xd346618df9120a 0x84e19e833b05d2 0x2d92123c63505f1 0x18f44a389550392) (w 0xa9e5088c7e849f 0x2522144c2890fb5 0xc9450542fd85f2 0xb241628ba51732)) (q (w 0xe0640e8984863f 0x2df21ddc35707d1 0x24c21e0cd5d1c1e 0x26721e2ca7715e2) (w 0x25321f1c3bb1426 0x339a20cc03b0c7a 0x103c2058655177e 0x102e20c85c70b8a))))) (q (q (q (q (w 0x103e1ab852f1389 0x345a205c40b131d 0x1066045810f16ae 0x1ada20ecd6f115d) (w 0x1e8220fc50f147a 0x67a218c9bd02da 0x202a032c06500de 0x115c218443383c2)) (q (w 0x11164b489ac8887 0xf161e28a771201 0x1960dc80651a79 0xea226c9671895) (w 0x102c3a044a592ce 0x1664351832c89c7 0x142282ca29060a 0x16dc64b450d89c2))) (q (q (w 0x133402484128b23 0x33741188a5d04aa 0x12da2cdc40b13a2 0x2e4a024c049008a) (w 0x66c118841317fe 0x1240ac82550212 0x197431089d10b36 0xf5400283d31662)) (q (w 0x78c1bb82d907ee 0x17cc4ad40498816 0x8341e882ff0092 0x1261ea803b07a6) (w 0x274403f86d90339 0x14229865118ca 0x69a0cdc40b020e 0x31944e889ab00fe)))) (q (q (q (w 0x102c08380050096 0x146c282850c8097 0x15245468159088e 0x281402584070812) (w 0xb4c00681070336 0xf4c6db83d105ba 0x12e20584e303c6 0x674037806d1989)) (q (w 0x12c09e81ab00fa 0x78c226804909c6 0xf4c002812f025a 0xe6c45140498816) (w 0x12e1ea8049024a 0x1b6042828b1595 0x69c3f286231595 0x2bfc1e188db00da))) (q (q (w 0xf4c025812f005a 0x102c09f813d03c6 0x19f4222402d87e2 0x1fda025c6b30d6e) (w 0xb4c317406d8816 0x23fc62f88ee80df 0xec6cf824f11e2 0xb341cd407d85ea)) (q (w 0x184423c8d250cb6 0x18846048a81132a 0xc3c686407f8816 0x97c103802d1582) (w 0x3940858479058e 0x1bc3f283f7051a 0x1fc16983c3010a 0x18846d783d1081a)))))) (q (q (q (q (q (w 0xfdc2588d9280ff 0xefc10887e50cb6 0x12045d381a2810b 0x8443108479090a) (w 0x1a82085c2cd077e 0x99c69f861308fe 0x338c46f412d8c42 0xefc1088621025a)) (q (w 0x2d7403e8026825b 0xb34085812c80fb 0x18841e8807f010a 0x1f6206807c825b) (w 0x1f42eb8ae90c21 0xf4c1b88323033a 0x1f520cdc3bf0422 0x140058049020e))) (q (q (w 0x184c2eb826700fa 0x122423d819b1c9e 0x1954096859d0b2e 0xb3416e8e4d0216) (w 0xf4c03f8211010a 0x18846d78c0907a2 0x17bc55888d880fb 0x36bc03e83b7187a)) (q (w 0x102c209407d881a 0x21620589d080ff 0x2c42085c40b1489 0x102c59f412d8816) (w 0x8c620587ec8337 0x32007c40b001d 0x102c004400d8816 0x93e2058a788013)))) (q (q (q (w 0x2b6a12ac40b15c9 0x102c5fa42678816 0xa3620589b28517 0x30aa163c40b0f91) (w 0x102c2a642cd8816 0xb6620589dc85a7 0x1fd217ac40b1785 0x102c60243238816)) (q (w 0x104e2058c6087e3 0x2fb2222c40b1439 0x102c68c44478816 0x12262058d3288a7) (w 0x2a02282c40b0e6d 0x102c589454d8816 0x16862058abc8b37 0x194a2e2c40b18f1))) (q (q (w 0x102c59345c78816 0x18462058d6a8bfb 0x2b1230dc40b1ba1 0x102c39d462f8816) (w 0x194e2058d708ca3 0x2aa232ac40b0fd5 0x102c4cc465f8816 0x30e20580c28cdf)) (q (w 0x26aa34ac40b15fd 0x102c67446a38816 0x1b762058c068db7 0x3332379c40b1be1) (w 0x102c6a447158816 0x1cde2058a0a8e4f 0x362a39dc40b1c21 0x102c69d47418816))))) (q (q (q (q (w 0x1dbe2058d8e8ed7 0x38121a1c40b0685 0x102c72a47778816 0x1e862058e468f3b) (w 0x4123dcc40b1a99 0x102c0d541058816 0x62e205818a8357 0x70a0ccc40b0331)) (q (w 0x102c18f41c38816 0x102e18c8c9e863f 0x4e2088c1170221 0x45e23781370f52) (w 0x68231dc63b1091 0x240a3d4c2c702e6 0x1e6c3908b3d07b2 0x1cca3e0c12102de))) (q (q (w 0x333c1d182b7069e 0x1d6c48d8c730ffa 0x1c6c38c83d50e9e 0xf64481815d145a) (w 0x449d8097037a 0x19f45944001851e 0x250c09984cb0cf6 0x13a44a085e701d2)) (q (w 0x6f6599865d0cb6 0x2acc0878573075d 0x151426584cf0a3e 0x20e40de849d0b8e) (w 0xf5448d83a308b2 0x240c0ae82cf0382 0x57a0dec85907b2 0x7040de89370af6)))) (q (q (q (w 0x216400088191272 0x21640e087c1126a 0x95c51940019272 0x24dc1d283930af2) (w 0xd1c0c5891b00fe 0xff42db878707aa 0x246a0dec3d91206 0x3724469473387aa)) (q (w 0xf5448d83a50ff6 0x19a43ee87650df6 0x24ec1ff81bd05d2 0x240c147832f07fa) (w 0x12da0dec93907b2 0xa8c18f888b01f2 0x337c3d282cf0542 0xe7469140f98c3e))) (q (q (w 0xd5c1f683bb055e 0xbd404981328f83 0x348c12085e7073a 0x2992049c61f0cae) (w 0x201404982a115ae 0x3e44a087c10eb6 0x250c30f83d51236 0xffc1ec8903037a)) (q (w 0x1cca000c00107fa 0xffc56b40f9839a 0x25020dec90307fa 0x246c2e38d2d1666) (w 0x6641ea8b151286 0x278c49b81bd0b6e 0xb3c0ad83d91206 0x1c843eb881916da)))))))) (q (q (q (q (q (q (q (w 0x1e6c3ca80970eca 0x24d4090816f0aaa 0xfe449c80f90002 0x24ca000c93307fa) (w 0x407cc8cd0c7a 0x1fc281876e8003 0x16dc3c3858f1a22 0x6000887882df)) (q (w 0x24cc00086391279 0x21e2cc80868003 0x24cc0008635127d 0x16dc1ec818a8003) (w 0xd163d08344837b 0x99a1fcc5730b55 0x14434783b51526 0xffe70e8cb887fb))) (q (q (w 0x3e22aac3a31b95 0x600088e907b6 0x3e622f819b0ad5 0x16ae04e816b0365) (w 0x6c2399c5c70cb5 0x27040d9476f97b2 0x1ad4340895e8f0f 0x1a7c03f46818d6e)) (q (w 0x66c2f885e28f2b 0x2dfc213830f187e 0x1f26265807e8337 0x5fe2b685d102fd) (w 0x1fa3e8c0a31145 0x13640fc47e38e5a 0x1fae6ec89808fcb 0x167e2cf84f708a5)))) (q (q (q (w 0x6c23e4c7c908a5 0x14c18447ed9b0a 0x2db45ef833d1a6e 0xc2600087210e96) (w 0x1fd64ad89c71335 0xfc1f68ac31069 0xfe3bf87b70eca 0x12b60ef89bf0959)) (q (w 0x42bb85750d15 0x2c3c5a587148d17 0x1c5464247f78b6e 0xc3c3f247fd80fe) (w 0x9e44a347e58a3e 0x9e66a1863d1892 0x1be310806f1c99 0x9e40dc84c30f8d))) (q (q (w 0x2b046f6845700de 0xec2db82d90c42 0x9e635d838e80df 0x187c37183911b51) (w 0x143413c82d900de 0x8b401484b909aa 0x273c65185250726 0x310429382ed0e2a)) (q (w 0xc3c213802f0376 0x162db8005000e 0x33ec67582230a99 0x1ae2014c5db1406) (w 0x270c1c389af1986 0x1be3db87b10df6 0xe7403785b10fd5 0x95c0648b830952))))) (q (q (q (q (w 0x381c67d406f8726 0xaac03740c9880e 0x934128814f0372 0x15341ea85f304a6) (w 0x32942f380c919d6 0xbdc073867b0052 0x19e42928b2905c2 0x149c26c8be905f6)) (q (w 0x394c3f281f913be 0x11e423f846108f6 0x101c1c986251582 0x16dc3e687f70ffa) (w 0x12ac1184029800a 0x1be2db800b09b2 0x1c543fe84cd0a3d 0xec31089668193))) (q (q (w 0x7e403882631582 0x3241c9800500de 0x2e4400640e78b6e 0x2422126c5b7171e) (w 0x35ca128cb750ab6 0xf1469582510c6e 0xc744078a951a7a 0x30c46bf86930ce6)) (q (w 0x31c463385150972 0x183401d8621049a 0x98c12f826514d2 0x2c564806308c2) (w 0x3241c98257000a 0x18e01480e70b6e 0xaa4117820b1789 0x38dc33c8ca505ee)))) (q (q (q (w 0x7e426c8be905f6 0xe4c00280e700c6 0xa601485b70192 0x3484244896518d5) (w 0x1406483930052 0x1a2423840298b6e 0x16bc3bf84350a52 0x1c6c38c8a4b0f5a)) (q (w 0x2eea031c0010af2 0x3265aa84090996 0x2ca2073ca1917f1 0x19ca126c7770d2e) (w 0x94e17082518cf6 0x258212fc3cb1ac1 0x332c55842799086 0x162c1d542ab9666))) (q (q (w 0x1e5c248894485b3 0x2de452942ed8e3a 0x39c36d42fb8b62 0xc766418bc081cf) (w 0x1401984271945 0xeae716892a800b 0x219c44481c11301 0x24ac40b8458886b)) (q (w 0x335a230c88907aa 0x2db46678963146a 0x1d543a686f90eb6 0xf5449581d70aaa) (w 0x3ac0ad8461108a 0x5cc433888901e6 0x23e40bd891305d2 0x24b44cd417b87b6)))))) (q (q (q (q (q (w 0xec31e895088e3 0x5ee238817b0953 0x26041ad81c717a1 0x15cc2938547134a) (w 0x22240e3898088e3 0x11c42e2899a8957 0x19d433d850300fe 0x48c0768889108a)) (q (w 0x5ec2b58b1f0912 0x2de44a8452589b6 0x15cc6df85ad1112 0x258c26d817b0ad6) (w 0x25422c5c8f90a4a 0x17164448bdf0926 0xdec36e89530d85 0x219c64683111256))) (q (q (w 0x244c2b9898d116e 0xc4600082d31302 0xd341bd87fb1255 0x269c02381590bb7) (w 0x37ac163810303c2 0x15ac38c875b0622 0x5ec58f82d31226 0x1d942ed431189b6)) (q (w 0x1edc4d3804702b2 0x37ac163810303c2 0x2db42e28c8d0b5e 0xb4c48985730622) (w 0x14944b189811112 0x136c0bd8b1f0ad6 0x17163a389508623 0x22240908311104a)))) (q (q (q (w 0x15ac2b989810b16 0x14944b184db02f6 0x11c526431191f2 0x72c0e688251256) (w 0x21144c082d30206 0x222421a84ab058e 0x15ac58f83110372 0x19d2188c4db02f6)) (q (w 0x15040ac80ed1126 0x162e023810303ca 0x287c6aa80810bf9 0x7941b883770286) (w 0x176e27f86748287 0xfdc2dd82cb1369 0x195407685db077e 0x40c023858b0286))) (q (q (w 0x1754086414383ca 0x270c08885110d6e 0x1a1c3a587931496 0x1ebc3d88b790d0a) (w 0x267458187b70f5a 0x263445b84ab06b6 0x444481210ae6 0x20940e585c4821b)) (q (w 0x269c08688450286 0x2c7c6f58593058e 0x136c0bd856b0ae6 0x222409089a51226) (w 0x14946e9898112c6 0x2cf44ec899c821b 0x26040868867086a 0x136c0bd856b0ae6))))) (q (q (q (q (w 0x222409089a51226 0x269a086c52512c6 0xf8c40b83a51bd6 0x2604086892b039a) (w 0x5ec2b585731112 0x14944b1891309b6 0x9b41fd410d934a 0x23e4188810c8223)) (q (w 0xf644da410d8222 0x43400389f10cf2 0x17b2086c00b09b6 0x396c42241118f8a) (w 0x50e4c081cd12c6 0x25d20f2c3db0949 0xc464448867086a 0x269221ac63d1a39))) (q (q (w 0x71471044a59a12 0x114a0e2c3550226 0x10d44a844538246 0xbb424989f88957) (w 0x24ac1e988f905f6 0x21140a188bb038e 0x26044b1888912a2 0x3434269807e8287)) (q (w 0x3552176c2c70ad6 0x1afc1928599179e 0x10242fa86c51562 0x266c086817b05da) (w 0x361c510855489a7 0x266c60b84d28a4b 0xf54495852510ce 0xba44c085271ba6)))) (q (q (q (w 0x48408684ab1226 0x134e4b3803b12c6 0x7340da849305f5 0x144217dc12113ae) (w 0x162e248849315ce 0x17161bb83711aa9 0x134c17d83d51255 0x26044b1888912a2)) (q (w 0xbee4b3803b0286 0x12e424883f90ad5 0x23e21fcc50f0a22 0x118217dc2fb03ca) (w 0x12942384461991a 0xb1c210851b0a8e 0x211447c84611bd6 0x2c7c20984530252))) (q (q (w 0x266c4b3803b0ad6 0x5ec00582fb09ae 0x43644484ab021a 0x2f7a094caed0fa5) (w 0x2f6a0bdc3bb136e 0x12a217dc9131af6 0x12e4503445387b6 0x244c1c485ff05c2)) (q (w 0xed45ee839d0a4e 0x15e44d3868f00ea 0x1d3c4b9857313c2 0xed638e87970e36) (w 0x8d425c8e170ddd 0xfa41f68a070616 0x2294495826905c2 0xd341bd8d551a6e))))))) (q (q (q (q (q (q (w 0x22dc58b8a591506 0x1c7437b8121131a 0xc2e5b687190eb6 0x1f8430e820100c5) (w 0x11a45f787710f96 0x14a418589a71682 0xebc29388bb0a5a 0x292c3d683b50b5a)) (q (w 0x2db438d871914ce 0x4844c08973131a 0x18e00086ad12c6 0x18c0e6844d1255) (w 0x23e44c0810d01a2 0x176a031c88908a6 0x377c0ac80ef01da 0x40c0f38045078e))) (q (q (w 0x169a100c20d03c6 0x1dfc2b989a7078e 0x2db438c87ad0b5a 0x213c43388250396) (w 0x54c60089fa8617 0x1a646a380eb1bbe 0x355417b832d0d2e 0x40c18582010e76)) (q (w 0x374c427886703c6 0x4344b9898100c6 0x22244b1845311f2 0xfdc0758d7c85ef) (w 0x82c6d283c30faa 0x78c081800705ee 0x18c6e9884f10ce 0x23e408689731302)))) (q (q (q (w 0xbde444896308a6 0x16b43bf830d0d15 0x10bc4e187ad0d6a 0x2cdc452871d0e32) (w 0xc2e0908b6d1476 0x11c28182f50d55 0x3c407985fd0cea 0x2040d3819d01d6)) (q (w 0xc2c0e5882505a2 0xddc1b885c50e76 0x26340f182f7069a 0x213c4338103134a) (w 0x25cc4c080631ba6 0x258c22988f9021a 0x73418540eb9112 0x23e44c6892b19ae))) (q (q (w 0xd6c18542d1934a 0xb440758845038e 0x258c03189a51ba6 0x22240868973131a) (w 0x18e22988f91302 0x1dfc18684370d15 0x1eb435a86b70b5a 0x2d4438e87191386)) (q (w 0x244a075c1b1166e 0xb844f883170712 0x19ec21b86750d16 0x1eb435a86b70b62) (w 0x1c7438c874f1386 0x263400580070e36 0x15e44d2806309b2 0xb4608689731302))))) (q (q (q (q (w 0x1e242d5808d095d 0x15d4724876d0176 0x2d644a842f78002 0x263445b85b105ee) (w 0x19c217bc46712e6 0x270c35a867b04da 0xb440d982f70f62 0x1364087851f010a)) (q (w 0x26940758113108a 0x263408689731302 0x18c22988f91112 0x25cc247895085a3) (w 0xbde08689811112 0x147c350848b0109 0x21141e8812303c6 0x335c1ad83c70dc6))) (q (q (w 0x27842bc82d1134e 0x25cc00582f70ae6 0x136447c8981021a 0xb4622989a500c6) (w 0x20c086805101c9 0x147c04281cb104a 0x211403184d90246 0x22240e08867038e)) (q (w 0xbde16881b91302 0xf0c39d85c50401 0x2114412886705ee 0x71c0e581c11256) (w 0x260444482d1039a 0xb46091851e8403 0x136410085271376 0x11a42ae420180c6)))) (q (q (q (w 0xebc38d84c714ce 0x14f42bc81b10bd6 0x21144d381c70a72 0x43c0768123140e) (w 0x263406885270a3e 0x142c4c0888912e6 0x804086806309b2 0xf1c22c892a81a3)) (q (w 0x15cc4d38075073a 0x219c3d685ad0efe 0x44c0d8895d0e32 0x152c1684075838e) (w 0x8040688075108a 0x114c47c806309b2 0x2604444810d12e6 0x1d6000852a80c7))) (q (q (w 0x1bc2068c00108b5 0x445e40ed8002 0xbde00084048403 0x229a185c0010ee1) (w 0x43b943178002 0xed600086e8875f 0x59a202c0011741 0x462641678002)) (q (w 0x116e0008be288a7 0x3562230c0011aa5 0x406944718002 0x11ce000847281a7) (w 0xc0205dc0010175 0x42c243018002 0xe00080028917 0x139a06ec00101b9)))))) (q (q (q (q (q (w 0x411e44a58002 0x12a60008e02847b 0x242052c0010149 0x460c40918002) (w 0x12be0008e488957 0x45a263c0010b19 0x1dec49540018002 0xdce1b985a2822f)) (q (w 0x1220c3c1871691 0x72c3a340498016 0x134e2868ca68397 0x396a0afc1c102bd) (w 0xdbc5d244d9838e 0x33cc5a3815289cf 0xcf2286c4f509f6 0x13542b5452b85d6))) (q (q (w 0x14f61da83168a73 0xbae19c867f05d6 0x73438080491261 0xb742bf4585911e) (w 0x984498457f8962 0x255c4478987039a 0x169e2138c0a8b1b 0x310a2e2c1770b35)) (q (w 0x77e0568cc103be 0xaae2f7831f0555 0x2afc54586391915 0xe222edc9291bf2) (w 0x1e3a02cc38700b2 0x54c0ab81030082 0x2bc1f5461d83c2 0x205c64681d7015f)))) (q (q (q (w 0xbea0ebc9131256 0x1faa338c3550226 0x125c07680ff0256 0x6417486390b56) (w 0x25440d881190366 0x1f644b988b704d6 0xfa41a783bb0ea2 0x1d5437c874d0eb6)) (q (w 0x35ec48980af15c2 0xb0404680ba8033 0xd4c1a780190dda 0x6cc0d883e9052a) (w 0x1d543a686f90eb6 0x22dc4c68ae1015e 0x209200ccd7b1226 0x152c026808d0c3a))) (q (q (w 0x6c42da810f0176 0x3fe45b81b316da 0x1f5c1ae85cb1335 0xd5c37680ff0e36) (w 0x26341a6835319ae 0x35ec174832f116e 0xe841cf8671108a 0x641d283df102e)) (q (w 0x32f42d640ff9226 0x1d8c3c987b30a1e 0x15dc252412b8eb6 0x16b42d88439002a) (w 0x1c343d98139026e 0xce45a880530e92 0x14e08981c7185a 0x16c400a816b0001))))) (q (q (q (q (w 0x4e40d889f90b5a 0x71c38686f90f66 0x19845a140018226 0xbdc178816b0aee) (w 0x1c1c384873d076a 0x5c06b84f30202 0x71c09c8137087a 0xbac06e4015861a)) (q (w 0x5ac00d8577086e 0x6c44fc85ad0b62 0x1c2c38787190f6e 0x1adc19d830d002a) (w 0x43f88749156e 0x14fc0e3811300a6 0x4c41ea88688003 0x11f200ac1c708fa))) (q (q (w 0x18f46c4801787aa 0xea029c3d50076 0x304a06bc387052e 0x16cc2db8d5f097e) (w 0x40602987c681bb 0x92a098c5b718cd 0x126457c41378152 0x16dc2d9812101ba)) (q (w 0x10441ce83488273 0x148c28d8af7027e 0xba409c80270a8a 0x20dc0e689011262) (w 0x88c0ed80c5002a 0x16dc18285b30b8e 0x186465883db07b2 0x18142e28de90c46)))) (q (q (q (w 0x98c15685d90cae 0x6e403d80cb0966 0x45c1678bb5026e 0x368c31e803b0c6a) (w 0xe945b9413f8202 0x21d44478b2305d2 0x1cc0ad813f10ee 0x32c430c86050b8a)) (q (w 0xf642db85d90cae 0x98c1ed81db055a 0x2ed403d80cb0966 0xec16781370372) (w 0x18d408b81010c7a 0x32fc2ef40739b46 0x32c0398d5b1bda 0x4dc0dc8bb500f6))) (q (q (w 0xec31a8117059e 0x1ce0808da30c7a 0x16143698aaf0425 0x15cc2cf839d021e) (w 0x2d8c219819d0c32 0xd1c6ad8ac91bda 0x1cc21485dd0a8a 0x12c425985c70212)) (q (w 0xab406581db0432 0x35bc131807b07b6 0x2ed400a88370372 0x45c167813707b2) (w 0x18f401d81010c6a 0xe3443a40739b46 0x126c2888333035a 0x1bec3c087930b92))))))))) (q (q (q (q (q (q (q (q (w 0x56c3f987e70e96 0x33442b586b708ae 0x246f6860d069a 0x53c6938cf30a5e) (w 0x7642f385f30c9e 0x17842358415006a 0xf640dd85e51912 0x42424e8de30082)) (q (w 0x20dc0dc845d0b8e 0xab412b8bb5002a 0xf6c0ed81370456 0x18d408b82cf00e6) (w 0x368c31e803b0202 0x12e41a6841e806b 0xb1c72e856718ca 0x107c1748cc2827f))) (q (q (w 0x4fc6f484bf10e2 0xe4235810f0a5e 0x175c0ec8009025a 0x195c66f85e70be6) (w 0x16cc2db860b0c0e 0xab41ed81db006a 0x8ac6f18a310966 0xf64039804108ba)) (q (w 0xec08b82cf026e 0x6e46d1863d0c6a 0x2ed400a88370202 0x223c0e68930806b) (w 0x1ce1678cb08073 0x4fe04083cb034d 0x6b61be82d302b1 0x11740e3c07b1add)))) (q (q (q (w 0x2ed46c881b90196 0x1cda125c7c7026e 0xbae5cc8acd0d3e 0xd2178c99504fd) (w 0x1822186cd91099e 0xb2406682ad1a06 0x15ba199c5f30446 0x22446f48173058e)) (q (w 0x329429780351b46 0x30ec2f9846b0072 0x764204830d0446 0x1145188109035a) (w 0x36443e382c9176a 0x32c20d6c8070372 0xf3a111c28b1cae 0x82c10687a907b2))) (q (q (w 0x11940d6430d8812 0x88c0538137061a 0x2ed40228a310212 0x6e46c887c70592) (w 0x6b41998806835b 0x36443e380450372 0x4940e380c4835b 0x15143dc8151026e)) (q (w 0x1145188109035a 0x1f1c1648bb51b22 0x171c12541378372 0x8e403f41ad8f8e) (w 0x11451881370b8e 0xb243e38d91176a 0x98c57d41378372 0x88e61a88f8838f))))) (q (q (q (q (w 0xe940b6848f1239 0x92e0898b508473 0xc364d3863512ad 0x31246e186391b89) (w 0x15e44d08c488667 0xd6c1254347950a 0xd6e70d87b68693 0xeea1a4c2e90691)) (q (w 0x12ba1e7cae113fe 0x16ac5ac83d98176 0x230c4cb86f90f66 0x14ec29e44118af2) (w 0x16bc2348057097a 0x6cc5ce82e70b5a 0x15ec37c8baf0f66 0x124c05d81b480af))) (q (q (w 0x1ecc4c585af062e 0x257c35942e78df2 0xb9c3b187f107da 0x15e45fc8918883f) (w 0xbd410a44298ae6 0xb6c4dc42158792 0x10f63b383168873 0x1196490816d1201)) (q (w 0x11a609280411c15 0x20c20d6c2cf0359 0xc6433a447d802a 0x36946de4319864a) (w 0xf5446a44a587ee 0x318a23ec47d095f 0x146465144b18092 0x2a42279c029097b)))) (q (q (q (w 0x124102450f8b6e 0x2a7c46f453d824a 0x11e41918713040a 0x20c06280cf0906) (w 0x8160228549010a 0x81427f826d0ce5 0x65c5c3854b0b8e 0x6440ab810914e2)) (q (w 0x352c17f853d029e 0x1141bb81cf078e 0x11f410682d703ce 0x60a0a7c1b907a6) (w 0x6ac34a808313ee 0x4f446d80c5019a 0xfdc0308109028a 0x40c09f800e8307))) (q (q (w 0x68c03d80aa827f 0x60c0a48031183e 0xfdc1b8813f00c2 0x231209fc3c707aa) (w 0x16320cbc3bf0786 0x6e423e814f027e 0x39403381828357 0x19e04081a30d42)) (q (w 0x369c1fb83711156 0xfd41e18066839f 0x73c2bc84a506e2 0x53c0dc847d0356) (w 0x52401840678ae6 0x6ae0408207034e 0x33c2e386030c65 0x73e0d38109028a)))))) (q (q (q (q (q (w 0x5440878a3f0831 0x20c05a818f010a 0x316c337818b039e 0xf4c0d589950d2a) (w 0xfdc1b8837b069a 0x159205ac17702e6 0xb469f8401010a 0xf5401d86370f1e)) (q (w 0xdc44ca86950a9a 0x63e0bb817308fa 0x2d40c78ddd040d 0xf4c0ed817302ee) (w 0xfdc0338573029e 0x2aa05ac47d0372 0x148c22080cd07aa 0x51409e869500fe))) (q (q (w 0x20403d81090292 0x2d40d18db50106 0x15cc0dc847d07ee 0x190c1388722816b) (w 0x1ac4367835106b2 0x1f9c3fc83870d6a 0x1bac3ee88050df6 0x1c7c1748cfd0f56)) (q (w 0x33fa09ec4b91a0e 0xf542a58bab14de 0x17342f08d30831f 0x1eac35886650bce) (w 0x270c3ec818f19fa 0x15ac0ad8ae10ea2 0x7b42d283ef027a 0xfd42c3818b05d2)))) (q (q (q (w 0x265462d80090cde 0xf0c271873b032e 0x2d41ce83c7077e 0xf4c0ed857300ce) (w 0x35a033c14f08fa 0x1d2c37d833d07aa 0x2f340e988030352 0xf4c0ed82e9016b)) (q (w 0x376c39b80c881af 0x326004837b0e3e 0xba406480b519f9 0x65c4ca8c5b0316) (w 0xf0c29a84e30e76 0x11f41ce83c7077e 0x19c0a783d303b6 0xec31e8d24816b))) (q (q (w 0xfdc1b8814f07aa 0x32623e81b9016a 0x1cb446d82c70355 0x33a09ec2070082) (w 0x674163814513ee 0x4f402481770346 0xfdc23e80c90102 0x3362064c1b9016a)) (q (w 0x48c08187a90a92 0x6e423e80b50192 0x3cc0a6851e816b 0x2043508de70bfa) (w 0x2c0918103001e 0x147c27b84d28193 0xa3430a40cf80c2 0x1840678085029a))))) (q (q (q (q (w 0x307c6068994819f 0x134c09f8183192e 0x4240a4851f09c2 0x3244fa837b019e) (w 0x33e1e983f706e2 0xb410381551aa9 0x32406781250092 0x6e423e83f706e2)) (q (w 0xea016c0b5029e 0x1be40db83d50536 0x2b84174875514c2 0x1f440db40c982da) (w 0x2d341ea871b0076 0x5b4004810f0192 0x94445c40c998b6 0x1e7c37d87f915c2))) (q (q (w 0x5b44ca88090f4e 0x35c33b40cf98b6 0x147c2a584ff19fa 0xfd406480cf0972) (w 0x300c0cb899518b6 0x14d4271873b1b4e 0xe741e383bf0786 0x76c03380b5005a)) (q (w 0xf440a7847d07a6 0x19e0928b60805b 0x3c41968d4500a1 0x1ea4072819d0b3a) (w 0x11c05c854b010a 0x41c0918d4b02a6 0xc146a2832c816b 0x15240bb82f500a2)))) (q (q (q (w 0x54c0ce81a70a96 0x2d4104804900f6 0xf4c1b8810700ce 0x2d631b8a1e80cf) (w 0x6e423e83d100ce 0x19e01682cb0076 0x2d205cc4b90cf1 0xb2c01d8067077e)) (q (w 0x704257402d805a 0xf54719803a80cf 0xb600b802d00ce 0x1992033c54b1505) (w 0x235205ac21b066a 0xb61ea802d00a6 0x312064c42100fd 0x2ab2062c0cd090a))) (q (q (w 0x20403f80090846 0xc406340cd8106 0xb43e381b90082 0x21a2067c02d10d2) (w 0x42406640d7805a 0x104234815702a2 0x33c06b81250f8e 0xb469e802d0372)) (q (w 0x33e443897e819b 0x31c6d180a90735 0x21404181b90082 0x33401687c71a7a) (w 0x1f1a054c02d10d2 0x10443440cd805a 0x184a066c02d019a 0x92432984830986))))))) (q (q (q (q (q (q (w 0x1fc062846902ae 0x54408480310e5a 0x34f443480cd024a 0x6e401687c70152) (w 0x31631a83aa8063 0x15142e380cd9b46 0x2a443487c70062 0x5cc2b44031805a)) (q (w 0x2ffc20e40a989ae 0xb469e80310152 0x10842e3845481af 0x18d44d889810be2) (w 0x368c3e38869008e 0x6b401d40e5805a 0x39431a863d022e 0x164c0168da30f8e))) (q (q (w 0x21a41638597010a 0x3960168d3d01ae 0x40c16380850a81 0x35c2cb80e50246) (w 0xb43e38d3d10d2 0x5cc4f3858c81af 0x3960168d3d09ae 0x107201cc039130d)) (q (w 0xb401880e508c6 0x41c46340e581ae 0x3c603d84330346 0x165c16380470f71) (w 0x68418d8180827b 0x40c26b80f7027a 0xc40dc8463083a 0xb43e38d3d10d2)))) (q (q (q (w 0x5cc20e40f78d92 0x35c07280f702ee 0x35e018802d1a7a 0x1fa00ac0151a85) (w 0x29ac27040e589ee 0x3de2068481090a 0x368c09ec3db0735 0x16a20a2c02d027f)) (q (w 0x53627088dd081a 0x53e1e583c90019 0x21a42a285c70189 0x5460168da30f8e) (w 0x1fe46e788fb1799 0x199c3ee88050df6 0xa425c82e90cfa 0x373a0aac3a50a3e))) (q (q (w 0xd43a288810e9e 0x4c41ab82e91a3e 0x55408781230a32 0x35c0ee813510d2) (w 0x556016803903b6 0x1fc25a862305d5 0x42421941578906 0x24520bbc5c70de6)) (q (w 0x10cc07880690276 0x5dc25a84811116 0x1ec43481b90db2 0x107409887c71a7a) (w 0x7640ab81230a32 0x10ac0a2815102aa 0x34f43e384410062 0x1382078c02d10d2))))) (q (q (q (q (w 0x12d420680f701e6 0x3c428f80290ef2 0x21a40dc815503b2 0x1104018842b1a7a) (w 0xb406b814502a2 0x305c4ca8dec81e3 0xbd45418157179e 0xf740398af481ef)) (q (w 0x37b42db85d717f6 0xc421582f501ee 0x21a469e87c70882 0x12d2039c0d7005a) (w 0x51403984830c3e 0x312039c44101e2 0x15142e380c5805a 0x368c3e3886900e6))) (q (q (w 0xe7452f4073805a 0x1de40308219149e 0x133427b82ad029a 0x171c25982cf03b6) (w 0x26041ed862f02da 0x29c291851b1102 0x33c01d803504c6 0x6e431a86390c7a)) (q (w 0x35c0ee813510d2 0x1ec0a880731b46 0x1f1c69e8031083a 0x48c29140f1805a) (w 0x21a4039815101e2 0x18d44954073805a 0x1cc3e385c701e3 0x24a207bc02d1b46)))) (q (q (q (w 0xd4491413b805a 0x4ec267802d028b 0x1cc07b802d10d2 0x368c31c80ce80e7) (w 0x2bba07bc02d019f 0x3cc648413b8246 0x40c267851f00fe 0x9f4309414d8246)) (q (w 0x3cc0ce8321001e 0x38ac28f8153008a 0x3e08181230372 0x1f9c40288110cc9) (w 0x149c32c85e70d62 0xba431a83ab059e 0x19f46d183db03b6 0xe6c01681d90072))) (q (q (w 0x144007854b01e7 0x20c243847b1b46 0xb417a807f026a 0x3e267807301ae) (w 0x3120a8c5490a81 0xb46d181558c42 0x179c33e86b082af 0xb3c27486590072)) (q (w 0x2b843a880c51386 0x18f401d83db03b6 0x7646d1892d02ae 0x152c0ad839d026a) (w 0x5340cf81a70a4e 0x54403f800f0106 0x48c039802d0372 0x1f1c08180f7099e)))))) (q (q (q (q (q (w 0x3e0168d3d005a 0x76a062c6f31c61 0x18f4174803b07b6 0x5b406281d903a6) (w 0x15cc6d181dd039a 0xbd401c8135074a 0x3dc06b80511726 0x2202062c02d1a7a)) (q (w 0x3dc00780c5006a 0xb40078145005a 0xb0c01d40c581ee 0x54601680cc828b) (w 0x13c20abc6351b45 0xb54336865b183e 0x32c167839a82ef 0x32065c19f183e))) (q (q (w 0x5dc06581070872 0x368c03981b902a2 0xc4007841d00f6 0x31401687c71a7a) (w 0xea062c0f701ae 0x307c72f40cb859e 0x34f40dc8c77034e 0x3cc3e341518f8e)) (q (w 0x368c2a2807f090e 0x34f42a482f5088e 0x544028802d0a96 0x1ec06b813500e6) (w 0x34f4018800f083a 0x35e01680c50f8e 0x1074053839b1b45 0xb43e38031001e)))) (q (q (q (w 0x1ec032848c82a3 0x3ca032c7c71a7a 0xa40aa8065088e 0x1140a08147029e) (w 0x35c0a880c71b46 0x4d420e807f00f6 0x15242a58d3d0f8e 0x6e400780c50a8a)) (q (w 0x3dc0398031005a 0x368a007c02d10d2 0x3e016800f086a 0x20ea016c63d1b45) (w 0x10bc2d840318c6a 0x161c23884a90a22 0x2f7c00d833c80cb 0x6e09087190e86))) (q (q (w 0xea039c63904f1 0x17d408540c5858a 0x35e0c4803a818f 0x26e491809b10ed) (w 0x3082079c49d1675 0x16dc07340f7874a 0x3ac4e18b668283 0x51e4de816d0e3a)) (q (w 0x2de40da84930b61 0x360401d414f93ae 0x29f431e8e5882a3 0x5ac11e41558076) (w 0x1c8438783551642 0x240444c890d0eca 0x30746d5879b11ca 0x1d6c11e4177822a))))) (q (q (q (q (w 0x1d0c0b4870d0df2 0xba468f8b510e92 0x2484477890906aa 0x4540bb88a912da) (w 0x5de25c8170822b 0x23b451184fd009d 0x3552027c0810c96 0x60e69287370c6a)) (q (w 0x62611080d10e61 0x37220c7c9cb12d5 0x67668f819787c2 0xed410183a104e5) (w 0xd840da811f01a2 0x5a43db87650e42 0x129c3da85b102ca 0x22544798d0b1026))) (q (q (w 0x53c480419f91d6 0x68e0908dd5120a 0x6a65bc858b1345 0x2bc3ad801b08a5) (w 0xe941748bd711a6 0x1bec0ce88d28037 0x32620cec7650e96 0x48468041ab97f2)) (q (w 0x73e0908daa835b 0x74e6958caf0bd5 0x79e3ad82af07d5 0x7b61d285810e35) (w 0x16c4217802301bd 0x1ecc28885ff0676 0x20f42c381690e86 0xf8c3b7875b0ec6)))) (q (q (q (w 0x8e1ab83a51a5a 0x23f2102c2cf0e65 0x239c4728a47033e 0x2c94414419f8b6a) (w 0x3042104c917111a 0x15cc16385af008e 0x36c475421b83c2 0x14bc01140db8242)) (q (w 0x88617181628047 0x1414352820d05bd 0x187c6828d2319ca 0x2f2c56f8994841b) (w 0x26b41d28ae0847b 0x123a124c92f11fa 0xb9a128c9850702 0x16b418185ab0a6e))) (q (q (w 0x1d8c21487190f66 0x38543e08c5b0eb6 0x243431e803b007a 0x14dc20f42639132) (w 0xeb41d8816b0a76 0x15e4059848f17a2 0x330c13189190cfa 0x2264480891711ca)) (q (w 0x19042e5890b121a 0xf471c8cfc82d7 0x261447e848f1c2a 0x214a131c63d0076) (w 0x2fe411e8d39007a 0x187c24785730af6 0x8542a48b9284f3 0x21044ca85b510c2)))))))) (q (q (q (q (q (w 0xd2401e81390746 0x385413c88f1079e 0x5b431e803b01ce 0x32742b98ade8273) (w 0xf4247861f1c2a 0x98c09c88e71246 0x5ac0b6863d0076 0x8d41104139827a)) (q (w 0x1d8c3a483ed1902 0x2d441d0839f0822 0x23fc1748357079e 0x123c2bc88c3132e) (w 0xf3a110c16d0c7a 0x261c4788263874a 0x123a110c16d0442 0x248c49882798af2))) (q (q (w 0x4e4128822104fb 0x172c09e816b02da 0x125c24a8b8c8273 0x76c09086af0abe) (w 0x76425f816d07b6 0x4e4007846b026a 0x16d209cc63d0076 0x18ba0b5c90b0346)) (q (w 0x2054053843300f6 0x43c09181cb03f6 0x5ac0288029000a 0x56c6958001106a) (w 0x24642bc848f02be 0x245c4728cc30282 0xec485890d1132 0x631e81391bfa)))) (q (q (q (w 0x23fa03dc1390281 0x389a053c8f104f2 0x25a410c8029097a 0x16dc0758a370a4e) (w 0x16d2075c997130e 0x48e08781210052 0x5b40918e2f01d5 0x944053827d06ae)) (q (w 0x37f4000816d00f6 0x382a000c63d0272 0x13745e4866f01de 0x17c406080470462) (w 0x16dc663840919e2 0x104077812e80f7 0x102c2a8815902a6 0x17cc308824d020e))) (q (q (w 0x16dc663807b172a 0x34f400781b910d2 0x43e383db0282 0x631e803b0272) (w 0x86442f831d0429 0x32042aa810f12b2 0x1d6c3a1874d1a3e 0xf470a87c1132a)) (q (w 0x23bc1ab82e901ce 0x114c23884c680f7 0x10ec2758a4b030e 0x2cc3ae811d079e) (w 0x38841d2813313b6 0x1ec4bc867d1a5a 0x22a41ed88ef06ae 0x1ee4bb890912da))))) (q (q (q (q (w 0x1bc10c84bd0261 0x16d419d8029000a 0x48c3ad80230e86 0xe9447783bb06ae) (w 0x5044b5897907b6 0x24844bb81dd00f6 0x4454896d1212 0x23aa000c63d0076)) (q (w 0x8e48e89550f82 0x25544758d2d12ad 0x27b2037c91d120a 0xe7455f85890532) (w 0x175c6588727055e 0x149c6cb8b5f1726 0x1ee1ed803b01ce 0x19241ce85051b75))) (q (q (w 0x392c4f5849d0b12 0x29e01d861f123a 0x2afc42d839d0419 0x29c14a829918aa) (w 0x29e01d8949123a 0x29c297807b0b69 0xa1c482891d07b6 0x1ee000894912aa)) (q (w 0x1b8c15183e505e9 0x29e30f8093041a 0x23ac1e7839d1b76 0x2474482828712aa) (w 0xe843ba40eb8002 0xed4068827306c2 0x4e629781ce825f 0x23aa03dc07b01d5)))) (q (q (q (w 0x5541d283db079e 0x2414143895512ae 0x2d3c6fe40eb923a 0x403d80ea82b3) (w 0x255a075c14100f7 0x38ba0acc91d02b2 0x56447586c70246 0x448e890512ae)) (q (w 0x44a380eb00f6 0x187c11e8df680f7 0x46d1807a81d7 0x269203dc1e50003) (w 0xaec51341598c6a 0x25c3da87870a76 0x138427d806082bf 0x78428f8b93029a))) (q (q (w 0x69c19586a6830f 0x151431280830dca 0x20940f08187010a 0x15cc2ba857702be) (w 0xe7c08785b5091e 0x21141ce86d50742 0x19c41e782fb114a 0x5b447c8cd70446)) (w 0x88431a800102b2 0x57e00085cb02b2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,74962293187201910412099615),(1,222846737750257574251306500102),(2,127008022519922),(4,98967590600839),(6,98967590600843),(7,1761313),(8,139104395960353),(10,3154386969),(11,1581086),(12,39881261899389527615105454636196429855),(13,37361029557394780168056576227783341733437218488351),(16,846849518089030855946956030024),(17,792358098851404534866204278816),(18,1139543211574140983),(19,14362787926),(20,127008022642802),(22,12885286945),(23,127008760782983),(24,10201473048),(26,1040437076837539873),(28,138551351017505),(29,1425454),(30,139104395567159),(31,30908242676918713102727459530913218592),(33,7121289984850552684678),(36,106113409409163),(37,931007081019790585770514645048),(39,616566985867926131068355354738),(40,121510666362994),(41,106112536551457),(43,321026965525019457111936381779941646952060755439140870),(44,1414163272303001611),(45,14564114486),(46,2332719768173730046861926101008415),(48,544759510679549847462585991314),(49,1080944732324888602),(50,67797768039999964398932169738355474454),(51,1139547609352282265),(53,136904701288562),(54,132506319429812),(55,792357796619728951528634564640),(57,1035945572240662607),(58,14942407690241203429452),(59,8892371075658583056529),(61,74961924193759347011411999),(62,8892303533760411074717),(63,14228750536),(66,119311441690777),(67,139103053766689),(68,139103053217825),(71,309521584070576447957808676896),(72,963203790936997240536834424849),(73,626470504152995246118808248352),(76,9664061455),(77,9150449851754152353856),(82,193132550029904561722414415878),(83,2821381867769788483424858628126260609031790624),(84,8117553798961654112403),(87,284745856294081232413839851546),(89,37783211921949166198521888),(90,33800682143498843958449921802457903283449052364834),(91,117659959230487),(92,124256760250451),(93,14351814606019314769930),(95,66498631664601462463430801),(96,127008761258150),(97,9335174025161289031864),(98,132503030833198),(99,9335174025712856965339),(100,1040449725651321031),(101,132503030603822),(102,16107700257),(103,15436611617),(104,1823976541990764550),(105,309515236545769524621889232925),(106,7932964726946336424000),(107,1121523314097201198),(109,66195551632414177451302935),(110,571996908047808090278646439958),(111,2028471242300489109506482273075206),(112,916177787583101432530488442964),(114,121510196510920),(115,139104396001498),(116,1085497817962438868),(117,5132063720829256202814043997839475),(118,1841990940500246534),(120,131954280882240),(121,596758430023418982762189094944),(122,105563586494497),(123,309521584070535900715809177632),(124,66499000721094423130357898),(125,1134992873239355453),(126,8892168412026620747834),(127,39881261899389527615105452986928988191),(128,9664471073),(130,534848433988481306033139097735),(133,139103053766856),(134,131956093378672),(136,15053047625036465766440),(138,36225357568351563639451569706118668313),(139,1080969471202172961),(145,8523233494260357783575),(147,542278793642921171429886263318),(148,284745856257174233466464870422),(149,794823699591872109683300106262),(150,968386083359498375),(151,435581536260639390488881671462789463490566),(152,8523341620242357043314),(153,36574286156377732552253472),(154,105565598990369),(155,8892195430875068637217),(156,2454456317570696583682623694700575),(157,1035946122064060530),(158,1499215),(159,12886401057),(160,1139543212379816050),(161,131955757875312),(162,58035080966585590972006433),(163,164715609056293214607369159134857245483030),(166,4462664967887481000125215976611985),(167,1967611635298177712997310776205334),(168,1121523312150593582),(170,76170370280931170084716575),(171,12885827617),(172,136355548954703),(175,185596734762660288258588439488775750914139034566787103),(176,1139547610426032242),(177,767611684168065468537604784168),(179,14942272545964605792262),(181,614082944101285424735499583519),(183,1085494518487900274),(184,26599578134303431016497166),(186,139104597156028),(187,63774084003459423694667790),(188,986406528108871734),(189,299607786041985620508739362830),(190,126456051654710),(191,8117553791813754781834),(192,5111711971772808855189187672096916),(193,1121523312889266344),(194,11806749441829015871520),(195,2576035555139021816679612796717091170876006515),(196,252553672137058329290067755014),(197,8338914727845095194738),(198,66800826086393288456257672),(199,981886979790856219),(201,65289853400914029070958728),(202,1121528813869506649),(203,6368961371981203983421693099384878),(204,1139543212379824242),(205,596756922371597863262438375559),(206,71947000857815462659191851700164231190),(207,337595668729141414862440561909021244915743),(212,2454411749009051605876224420995094),(213,9335137989765052563486),(214,93695994163116321102151711),(221,1040455773166362759),(222,8523382168581922218098),(223,19647221500728248306376718),(225,1139547611097423986),(226,37783174906860529969782809),(227,129757070352523),(228,1135043453391888462),(229,3579082724898160951313),(231,284753715345052498620269723679),(232,41377170873507231264878560947940589600),(233,4422025854442142955601773635821590),(234,4192877687674215211631825992392432482469347382),(235,594269254159215454343223762992),(236,136352327729185),(237,12214255649),(238,119859653066785),(239,623959260079304414858322509841),(242,1966263),(243,1855580357618270240),(244,9187564043224904753297),(245,75264524664630714949877933),(246,710615365687965782955581202463),(250,132505983983792),(251,91819019944070),(252,94018043199622),(253,9150670508343744839794),(254,124804368777350),(256,1012721393541430119660534218762),(257,14905419600110310195234),(258,1085497266796880017),(259,95117554827398),(260,5030498138926170159213951238488078),(263,1139547611097399374),(265,6288081825264291465718382450753558),(266,1139543210299138205),(267,23757373539),(269,58490514769329641162957576696148795424),(273,8855274924974552252467),(274,19647258389713345988214801),(275,41875712444584986988392238206501191712),(276,972895730301067431),(279,819750800968704134),(280,9298276032865023705202),(284,3894532158230787802892022227140639),(288,139104395796656),(289,127006882013353),(291,963853890725093465),(292,6369300612286909530330409959120922),(293,16926990841650492131721241),(294,1117019715275235442),(295,76171514199764863985320051),(297,124252666609715),(298,9335174027361318961352),(300,1342097980676988938),(303,76473265746556739791331473),(304,1581135),(305,309521584070432314625576140826),(307,136903762043084),(310,16107987058),(314,13651694059682269716535),(316,37782510941178460310331418),(319,124258371403944),(322,1121528813870252205),(323,119859250315291),(324,1670888794243072032),(325,139104395927756),(326,14832836817),(335,16107618358),(338,100067437764751),(339,2535600816705977789725482202652727),(341,623997044324473763016211562611),(352,2271877479334687806636249575604240),(355,121510733349021),(358,9335174031760506552529),(360,972895731106128019),(361,136903761952921),(364,309521584070576445756839034909),(373,5050916748231637524401333480923281),(374,66196584731170742476103795),(375,819754099772031030),(376,111062755410088),(377,2398324453952576544793),(378,139103053611165),(379,1805998431794724936),(380,963853889651286094),(381,39881261899389527615064919489227513878),(382,117657945448526),(384,14351832620417824284678),(388,71946777681972486200700469567958466566),(389,1824012830304206920),(390,16913399932),(391,1040450275608019079),(392,72541305124040277894774806),(393,792729752825061391),(394,57123921881760154756759566),(395,1747451636638908488),(396,115461137539186),(398,1040449724912812182),(399,9187564043225642967215),(401,986403230916870298),(403,544759813944144032382082695302),(404,103371201177185291808202822),(409,1135033564565086301),(415,1116976276981882910),(416,131953878229050),(417,9187446934790850691186),(418,75264524642106118937886834),(419,1135039062123225181),(420,299616248301339463385859964953),(421,13652184952592550117426),(429,13023964301730452471840),(430,503638508511097501600358499547805483597858),(434,55315034689386229911437448),(435,9187564043223428407410),(436,12953534522),(437,1121528813869990061),(438,1121521114201645228),(441,9298194962574374174876),(444,1121528811319795827),(455,1121530462801936498),(457,15168282794),(458,1139543211306008777),(459,1049465171511795922),(461,1425487),(469,131954281152545),(471,1837523629186318408),(475,139104932995265),(477,11806461178467179749408),(480,76171514199764864320847987),(482,1135012671697158205),(487,299616248522722925113529073690),(492,16617317571327355649384538369299767306),(498,1085497268072161446),(499,11806479192865622130736),(504,1139531116342476954),(506,98967590600800),(508,7140254997666629847310661516386326),(509,1017933924591100018),(510,9335174030110031011954),(511,517287690242628605853346771535619414253600),(513,986406526431354994),(514,36272091640008665385730100),(519,36574175444400187866800160),(521,8523382168583801094294),(523,3579060206902842753046),(526,864771402066083873),(534,67133518578307852587661242631723483170),(536,27506087995559712257204246),(542,1472732059369308232),(543,58031317285805668635426830),(545,61356343022191452939870230),(546,1040450825297166450),(548,1135044009322422387),(549,131957033410763),(550,1966273),(551,9187577548526832779416),(553,15089702383366206349318),(556,2398346975798534291481),(557,4132561611054912176172),(558,62870636662092568835793031),(560,14942425704640249831496),(562,8043645209524696244251),(565,14362001441),(566,32946106614362808659296262),(568,15053106169082507141192),(569,14942074387581001416719),(580,986406526230118514),(581,15052993577442286829597),(583,29319845736435318991872026),(593,8782716688776668839248514517295126),(596,15052993577442018517068),(597,2535548817784198423395765091368994),(598,34155733486830477442940945),(599,1581152),(600,869293144910520454),(608,8117553798412569755763),(610,7505328435577908255056601729613842),(611,517249969361716922252418954640481151582236),(612,846853145309220564801958363154),(615,118211795427475),(616,120410819158130),(618,120410953375858),(620,3579060206902305873945),(621,120410684416114),(623,8080637785666051260531),(625,869298643206905995),(626,120960977133715),(627,9187564043225643016345),(628,139104395854000),(631,139103389319341),(633,1040449725583900786),(646,527426234951974958342899630214),(647,8560329681782390980722),(649,26297162157928486757777430),(651,73752592532275843088703636),(654,777492843671939859775008243771),(656,1121523315976626377),(658,29318849468124207614500886),(661,11437499269896189689875),(665,72844901912760708811284618),(668,990912328974418034),(673,1121522765482598514),(678,98967590625448),(681,75264524642103368145567896),(682,11584848044704326213661),(684,1558366973212639306),(685,27808651527870649867649038),(696,37782916774043986778521632),(702,57128423418805974448898184),(703,132504910045329),(704,1032479775902164654429017956383),(708,86742825904327641916506138),(709,217903744039531901117022855190),(711,132506319544525),(712,9298276032862875959410),(717,986399382491603098),(720,1085466478256726161),(723,1044962121572868231),(730,14362820694),(731,15504007282),(732,15436898419),(733,9298276030116244635762),(737,9335137993614417010803),(739,132505379938449),(744,120960977551507),(745,1040449172807925874),(749,569510453373507818604376440864),(756,13557440685),(757,27808651527870649867649046),(758,13282160193960348811304),(768,9150670557827942711496),(772,1044962122311319761),(775,1693481561116835896),(779,777502511240898437642916806682),(781,1139543210903273660),(788,112713499254954),(792,1135039063399170220),(797,7650795550),(799,1819515828954578990),(803,37783101264017565484982304),(804,626472622171486023923079970931),(806,9187564043225575850098),(808,9187564034978970435768),(810,66800678634040638034854036),(815,1139547611097301070),(821,134705409843314),(822,72845455256526777952116878),(823,98967590600871),(826,134154512908402),(828,124258908258418),(832,511804786755282129721090455014657052999714),(833,5050916748228279694518374927654944),(838,139104060121269),(839,139104933027954),(840,136905641074802),(849,1085495068377948360),(852,1135041810500321395),(862,10551893412126692392977),(867,1116998272918601785),(874,8855301932278463569979),(875,139104395853993),(876,15838961803),(880,16107651130),(883,1085497268072161425),(885,13651153631026661179442),(886,14315123789751604543522),(889,76171514199764863985188979),(890,67964488909673283996701188193312374818),(891,3449143),(892,3514655),(893,3547451),(894,1085494517279621265),(897,3481873),(898,66497856869815823421882521),(904,1884334),(906,127008157302898),(907,1121523315372531878),(908,3383583),(911,1121530462063755417),(912,3547423),(914,14794739135668052885538),(916,614076294640027436117242904608),(917,3187043),(919,3186983),(923,9187564043223227007144),(924,3383599),(927,1121523314298642585),(928,9335151512111961055408),(929,3383607),(933,3547447),(934,3383611),(935,3416379),(939,1711498158918041660),(940,80273610948638),(946,3547457),(948,1121528813869965457),(949,9335169526510470766707),(951,19647258430245742634549270),(956,76171514199764863649734771),(958,2398324453952106733582),(960,3383631),(961,2398324455051618361358),(962,3481935),(963,19647110820264355939172366),(965,3187027),(967,1080944184179867760),(969,3383639),(970,1121531011081502901),(971,3449175),(972,3514711),(974,75264524642104469267742834),(976,8892371095453014081650),(978,1121528814205984976),(985,3514721),(986,3579064710499651502097),(991,130306826453197),(992,96723400707105666021908512),(995,12886081569),(996,8154447287109207785622),(999,65288746582760457151651976),(1001,11806208973589243494429),(1003,3416435),(1004,3449203),(1009,968390481808662663),(1012,114852565094406981989965883),(1013,1966176),(1014,18136064199188913963876374),(1015,1135039062661112010),(1018,136904634400937),(1021,11806479192865622130720),(1026,3383667),(1031,15503081502),(1041,810742502202146832),(1046,75264192533143952200892568),(1064,990912325082046578),(1076,12886147105),(1079,124259646742642),(1086,1116971880478400527),(1089,990912328639144093),(1093,14027432106),(1099,819735405792378934),(1101,837749804301860922),(1103,864771402066083904),(1105,80273610948686),(1106,26296202859679909463449626),(1109,981883686357368922),(1111,80273610948704),(1112,36574286156372784414244886),(1114,124259109585010),(1120,123617277192009961460531234),(1122,1135006073687965820),(1124,5050916748228279694518374927663136),(1125,12281446446),(1127,136904768463029),(1128,62870636594534725597585454),(1129,11806479192865622065184),(1131,2398346971400487747601),(1133,53199119357155448965939336),(1136,1139547610493149365),(1137,921139219441970303187357958226),(1142,1121528813870096557),(1149,138553095594014),(1172,15436611648),(1174,127003996086386),(1196,8043744286519219970071),(1197,1884207),(1199,277330306866150144393750085666),(1203,1966127),(1207,1139547609419407541),(1210,37781108803955435071840278),(1224,1139547609620979900),(1226,124806650757288),(1229,1966310),(1230,12987052816778924843040),(1233,12987052816778589241376),(1236,1139531116678127770),(1240,1884256),(1246,10551947470165694996502),(1249,3449209),(1250,36574175444400737622622240),(1252,596758433233301089616807788576),(1255,127558852591730),(1257,3088737),(1258,36574286124865180886564896),(1261,36574286084320138514333728),(1265,86441553801713007995387935),(1266,708131022280062442320593084447),(1268,1040450275608043655),(1271,1139540462795399282),(1273,11437526296992653131814),(1274,837771247731761298),(1280,309514328670813196232205615135),(1281,139104396050640),(1282,1121523864993988761),(1284,19647258394216945615552526),(1289,2892097),(1290,1445708812874547232),(1293,542278794823679445675146977338),(1296,2580767),(1298,1134987379708313724),(1301,1139544860908757149),(1302,10551803340134145040398),(1303,2629943),(1307,16926990787607296603275286),(1309,26599578080272879938953242),(1313,132506319282349),(1315,1117010367546597430),(1316,1044962120432017577),(1317,3416445),(1319,1116998272918749241),(1321,1966110),(1322,12885827648),(1323,16107700288),(1325,986407080079843475),(1326,1035946675981140177),(1329,9335169526510470668403),(1330,129757875617906),(1337,75264524664630714949877934),(1338,1884190),(1341,12885426223),(1342,12886327360),(1343,19647110820264355939139598),(1345,1139547609419391129),(1346,16107913306),(1347,132505111175335),(1352,8560329705972183711912),(1354,138553096110173),(1355,72846304000435343800713352),(1357,1017933926671949939),(1358,284755830743754298146871984154),(1360,1445719259778662482),(1361,1445719259778662450),(1362,7084382987553988771984),(1363,37783211994006760236449824),(1365,3039543),(1368,9298280537014675341427),(1369,8117553796211801292946),(1370,8560329705972183736494),(1372,1135043453391888414),(1373,1441255788969918496),(1375,19647258443765338347929626),(1376,129757875880050),(1379,1121523315238314134),(1380,15167873163),(1381,1085497266260017296),(1383,139104396001450),(1384,111834973429807369564209202),(1385,139104597450972),(1386,864791192133902366),(1388,12618550336945597931607),(1390,139102986403957),(1391,139104060407989),(1392,11585073225236054728730),(1393,1085497268072218825),(1401,8338851670303486361755),(1404,284755831075917288663582760974),(1406,9187464955233519591538),(1408,1139547611097399465),(1410,105557411618831),(1412,7084346957107501006992),(1413,29319845722916825407553568),(1414,12987016787981636984849),(1415,986407080079573106),(1418,1017933926604423282),(1420,118211594494102),(1421,1139543212379414673),(1422,1139509673315147823),(1428,134155922456690),(1429,139104597278893),(1430,16926990841650492131688462),(1431,11806479192865420607517),(1433,1121528813870252208),(1434,240186967199484584104573526038),(1435,29319698112917294823981078),(1436,29319698112917294823981070),(1437,596758433233301074223644999712),(1440,12765709902292852490266),(1442,132506990485680),(1445,139103389311181),(1448,16926990841650492131721238),(1449,1040450275608289415),(1452,12987052816778052313120),(1453,132506722082961),(1454,8043753311868605218931),(1461,86444910960509036817276950),(1462,10551929453568162258970),(1463,1134986279256711183),(1467,9187523510829668024489),(1468,106690950599804599530684447),(1469,6937292252650342671580691286982687),(1470,9298280541962477576307),(1471,118761685926023),(1472,139102986518701),(1473,139102986543292),(1476,1121523315976634537),(1477,1139547610761887858),(1478,26297162157915291007500302),(1479,1121523315976364201),(1481,8523377665534265466995),(1482,1044962121505898610),(1484,1121530463808970968),(1485,1711502556964552764),(1487,120960977617101),(1489,36574286156395326617550880),(1490,1121528813870317752),(1492,9187514494833447813320),(1493,1121523865061171353),(1494,1121530461929537689),(1495,3514715),(1497,11437373169657520209951),(1500,129757540466892),(1509,1139543211641249949),(1510,14020088512500852293692),(1511,139102986281117),(1513,1139543210836074669),(1519,10551929453568162258958),(1520,10551947455322220896270),(1522,11843201539279130247199),(1523,1139544861982810317),(1524,1017931725836279922),(1525,4612122915974116933661),(1528,120960977616923),(1531,1121528812863619241),(1532,139104395952309),(1533,9335169523761758765171),(1534,284752505349182113926925770781),(1535,120960977182859),(1536,136354006221005),(1543,626472622171535567917967384691),(1547,1121523315305160857),(1550,12618090910408166268950),(1552,309521584070535900715876286496),(1553,1139547609688113333),(1554,1666456664415027250),(1555,1085494518957662409),(1556,1139547609419415733),(1561,5050894460773731803735194545209366),(1563,9298280537012527595635),(1564,284753715308032908034016804895),(1565,1139543212379472041),(1566,1121528813870227632),(1571,9150670557827942441133),(1572,1135026959375114318),(1573,1581102),(1575,11806479223652350337056),(1576,117269494144196338226946082),(1577,792352958149339777467081490464),(1579,122105197422654854925770786),(1580,15436529718),(1581,837768498281513018),(1582,114912589840528),(1588,1035946125889290374),(1592,8523413684433464967302),(1597,1544798451580813362),(1598,544759813427198308464242081834),(1600,11437499272096421175334),(1603,96718677547955175890878481),(1604,1121528813870399654),(1605,102265051004955),(1606,1080966175620202523),(1609,12214255663),(1610,26296202859679909463449614),(1612,98967590600734),(1614,864790096045736000),(1616,1040455773099180166),(1617,127006881923186),(1618,127558852329586),(1620,102265051635847),(1621,139103388950701),(1624,139104396050608),(1625,58035302232911941988392974),(1626,1139547610761625714),(1629,127006881923171),(1632,1134986279256858705),(1633,9150449853955188408377),(1635,132506319184045),(1636,702640713217220636),(1637,14295900304),(1641,1085494518957547689),(1643,9150666030035837517881),(1647,1121528814205984944),(1650,139104597450940),(1653,1062973769357050028),(1654,66196547657538609962229900),(1655,385054),(1657,7859263322892843270280),(1658,75264635322574959376261330),(1659,1121523315976298665),(1660,1135039062660710570),(1662,1116991675178483832),(1663,986374640459890766),(1669,819734300642762767),(1670,990912328907726963),(1677,136903225057464),(1678,1531950),(1679,11437499272096421175318),(1680,986406527370879090),(1681,139104395690160),(1682,98967590600782),(1684,1116992768381034553),(1685,981886983817388059),(1686,96718677800160054364004384),(1687,75264524642109965081100456),(1688,1035926881885814886),(1691,11437373169657520111647),(1694,12886179873),(1695,132505849667754),(1696,11806208974138932191257),(1697,786479),(1704,986406529921056882),(1707,11806461196059701379097),(1709,124259512213643),(1711,111829881506892948957519927),(1713,10847144909444330348550),(1715,123617129618052973334986786),(1716,1666447868389384290),(1718,9187500967539676381337),(1723,1139535513248047272),(1724,1121530463808970936),(1725,8855419042361449373723),(1729,86446239720557494717898774),(1731,10551974491763392094230),(1734,16644882552),(1738,1139543212379611305),(1739,1116976276981882958),(1740,9298275989428407902297),(1741,1134992874514653262),(1742,12482723887),(1744,11585046203638290464813),(1745,12885540897),(1750,9298140900131283918875),(1752,1139531116610953331),(1753,981886983817895994),(1756,1121520565586559090),(1757,864776895597092923),(1760,7896044216647773003834),(1761,16913318012),(1766,37781108803955435071840270),(1767,94905288935630121780789279),(1769,1117024663345430617),(1770,1117010367815032890),(1771,119857236893723),(1773,1135039057291722886),(1776,7748470262960195641433),(1781,1139531116342124698),(1783,9335169515515353694236),(1785,15436824666),(1786,1884343),(1787,76473708761177622731669619),(1788,15436562490),(1789,121510666264714),(1790,1499182),(1791,7084401006901038776476),(1796,33853944758281041174921250),(1798,120960977617035),(1801,8043645190834743615543),(1802,1139543212379463849),(1804,284752808613717738307371589654),(1807,11879669806),(1808,309519768837001462063827255318),(1810,10469908508),(1811,68312278770055771986509938),(1812,1085494517279613073),(1816,16106913871),(1818,7505368117057444026126415715549268),(1823,217903744039531901117022855194),(1825,16107372568),(1829,3246987287826171904014),(1832,963870379506655255),(1838,8117553800061971415155),(1841,1878069771875745852)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568132 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e1c256808d07b1 0xbd40c3881b057e 0x149c29d810f1726 0xe746dd85b512ae) (w 0x98c4e28b511076 0xba41a483cf081e 0x22844aa88eb0d8e 0x5b40af89511296)) (q (w 0x1fac000807b0dc2 0x1ee0008a850002 0x57e03d80010755 0x295c0af815700f5) (w 0x864279407b8002 0x4c40a38a371ba6 0x4f447c8cd70246 0x25cc48989511302))) (q (q (w 0x46bd8063134a 0x18dc6fe406380f6 0x55e31a8062828f 0x28dc28c82191945) (w 0x9b409180291c4e 0x103c4e285b50a4e 0x25544a488eb0d8e 0x18c0f28157050e)) (q (w 0x452b800100f6 0x7347188da280c7 0x295a031c0630002 0x184a000c0630002) (w 0x2ffc23185730eae 0x16ba031c0ab00d2 0x171a034c49f0b0e 0x784040866d19da)))) (q (q (q (w 0x2064d48bfa80f7 0x2ffc40087b30435 0x17e055805f00c6 0x54c2cd845f0109) (w 0xfc2031c107008e 0x90403f874109f2 0x2412055ca631a46 0x114c2384157827a)) (q (w 0x203441081b116b2 0x25c38c87b30b5e 0x1d6c3b184930142 0x57e1d288d31412) (w 0x19242cc8ccb17f5 0x7c06841878c3e 0xe1410b829d0f76 0x15ac25c86670cc6))) (q (q (w 0x292c5e685730347 0x5a40b28739100a 0x235c3ad875d02b6 0x255c1d28c87044a) (w 0x6fc42d81870392 0x22844aa881b056a 0xf6c01d863d0132 0x61e0ab80010b96)) (q (w 0x179c2728de11745 0x2f4c6588ab3093a 0x13e458e82811796 0x2b4c5fc86e30cf6) (w 0x187c373810b00fe 0x83631e895514c6 0x56c0b481650345 0x1ce438c81b31412))))) (q (q (q (q (w 0x68e1f5875b100a 0x1ef43c880651c69 0xa641c581af08a6 0x15cc2c181a3013e) (w 0x201452587b30da2 0x1d743b1874d0f26 0xe942ab83eb0eb6 0x1b446278e08813f)) (q (w 0x1c64525875b0d9e 0x18c1b241a38e36 0x17c2da807b1a4a 0x1dc0f08013023e) (w 0x315c1a6883b01a2 0xec62787fb1aae 0xabc1d288a11296 0xb94704405f821e))) (q (q (w 0x292c1c386cf0da2 0x17c3ad875d0e9a 0x56c0b481651916 0xa440d181b3036a) (w 0x27c15982b1052a 0x8340e48957074a 0x252c45089551292 0x61c1ed803b0c7a)) (q (w 0x190400085cb02ae 0x2fe42b985ae80bf 0x943b18c5b0f66 0x286a031c7c11c2a) (w 0x10542d7849b08ae 0xc3c29187810f66 0xfb4087875b0ec6 0x274c359415794fe)))) (q (q (q (w 0xeb4255895f0b5e 0x1f0a0c3c9d50a76 0x2cc106c5ed08c2 0xadc15d81870266) (w 0x5ac293853b02ae 0x172c48c867d13aa 0x245c44c890d0002 0x129c04b8cc311ca)) (q (w 0xe6a0abc90b120a 0x2054253815700c6 0x241448b88e51216 0x18e02f86410002) (w 0x33f40df8def17f1 0x1f020abc82910fa 0x16644298cc9142a 0xe741d186e30ae6))) (q (q (w 0x85441141878c3e 0x12742538cc915c6 0x15cc04085b4842b 0x56c10a85af1346) (w 0xce2040c1b3145a 0xba41ab83cf035e 0x47406842159a16 0x228431f88eb0437)) (q (w 0x6cc04080d902d2 0x1d0c3d982151412 0xfac3ad87630e32 0x187c32085cb030e) (w 0x16645fc408182ae 0x207c1fa80971966 0x385416280811292 0xabc031805f051e)))))) (q (q (q (q (q (w 0x4531861f1596 0x1e2040c05f07ba 0x2c403486ff04de 0x1c0c3d980bb070e) (w 0x1d843b181690e9a 0x234c1048a090eb6 0xba425381bf074a 0x23f4414887d135a)) (q (w 0x11dc2d74079917e 0x1c0c3d983af0162 0x1d8c29d853708a6 0xfb40ef811d0ec2) (w 0x33041ab878714fe 0x23fc46189971056 0x8043dd8e348163 0xebc18581ff0f1a))) (q (q (w 0x160c2df845b05ee 0x1b3c0348b5902d2 0x292c3d981b3179a 0x1d743b18719100a) (w 0xe9433e88d30eb6 0x6bc0af40b18162 0x2c46858b6f04c6 0x59410d407980f2)) (q (w 0x18fc3a680590163 0xba41318e21074a 0x23ac36389570eb6 0x1e4450895500de) (w 0x16600085570b96 0x1bb437c80bb0121 0xadc0cb834f0eaa 0x34439a40798576)))) (q (q (q (w 0x2ee08e809184b2 0x59403c8e211402 0xba415b820902d2 0x23f4414887d135a) (w 0x58a03cc993117e 0x366398842d1556 0xc3c28f84d71449 0x1340b487b50a4e)) (q (w 0x46408e80d901a2 0x325459685b5021e 0xba41ab82b70576 0x23fc46189971056) (w 0x2ffc44b415f8b96 0x147c21084d7058e 0x30820dfc523061e 0x6fc0cf8a4706be))) (q (q (w 0x1af4516810f10a6 0x204c15b82bb0346 0x1904000889500b6 0x19f403183a500be) (w 0x9ac23080d8833f 0x16f411f843b03e2 0x4cc5008c210166 0x19f40cf82e906ae)) (q (w 0x42e5815f074a 0x204320805900f2 0x38820afc05f00c6 0x2dbc1ab8263035e) (w 0x16403c815f1a16 0x17c03180810c82 0x18fc0b480b082bf 0x1b1c4ab82631c42))))) (q (q (q (q (w 0x1e40af88a111d6 0x17c32085cb00b2 0x131a02cc08100c6 0x1d74275843b1496) (w 0x3084059813300f3 0x19f41748d2d1b9a 0x23c45278097074a 0x26144a4881f130e)) (q (w 0xad404f409792f6 0x228440d81c912ae 0x25c02c863d1296 0x155c2e580630102) (w 0x316a02cc05f0002 0x42c5fc80fd1876 0x18e30f80250dce 0xc5c3dd878b1c69))) (q (q (w 0x1a45ac85370616 0x20144e187b30d6a 0x1d6c3af87630a16 0x155c2e583ed02d6) (w 0x242c482890d0002 0x1172040c9170cfa 0x135c265889b0b8e 0x784001804d0826)) (q (w 0x22642ab83c50766 0x832001c15b1232 0x2cc099853b047e 0x16ba04bc67d1842) (w 0x124c076809f88e2 0x20d400181b3013a 0x46408e811316b2 0x22c438e87b1021e)))) (q (q (q (w 0x8fc11a86b31386 0x2b4320803b0582 0xeb41578899121a 0x25c31e89190762) (w 0x246433e808102d6 0x2394661890b00c6 0x172c4868905122e 0x16402f86410002)) (q (w 0xec70a8cfc8007 0x255447e863d004a 0x23c45238ba2804b 0x179c65585d70a36) (w 0x13a465882ef093a 0x18f401d82cf1c2a 0x56c01283cf11d6 0x19ec27c839d0ad6))) (q (q (w 0x1fc5698bf90dc6 0x187c3b586e70216 0x106c24d402594c6 0x34423080a10942) (w 0x115c33482170f76 0x15cc2b5856d0972 0x9c4250845a80c7 0x1b442b885af09da)) (q (w 0xe1c03480631616 0x1e044028a4b0f66 0x56c0b481650e9a 0x2bc3ad875d0ec6) (w 0x2061d282e911a6 0x1fe413b80630da5 0x1d3416087850fb2 0x65c1a787530ea2))))))) (q (q (q (q (q (q (w 0x56c1d282e90476 0x2ea031c16502d2 0x18c5008e2104d6 0x204174816902ca) (w 0x160c10b84c480c7 0x3b42d787bd0f22 0x27405084930232 0x1f640d981b116da)) (q (w 0x1d543a886f90f66 0x264c2ab80630492 0x23f417489ad117e 0x38d2031c9550c7a) (w 0xbdc29787bb0f1a 0x2d642c181d508c2 0x270c3d98bcd00d2 0x1d7c3b188051496))) (q (q (w 0x19f4479875b0eba 0x124c229809e8163 0x7544ce409f8142 0x43c0df85b5148e) (w 0x574429809f036a 0x1ecc4e1838b16b2 0x20043ff87210df6 0x9dc13586cf1006)) (q (w 0x234c3fd823b0582 0xe9433e80b1189e 0x23cc44a805b11fe 0x166a058c5570b96) (w 0x185a05dcbff01f2 0x2ec0ad87870626 0x16d4436831d058e 0x2ecc2aa8219021e)))) (q (q (q (w 0x1d0c3a689f31a3e 0xd5c17483ed0eb6 0x23142b9870481f3 0x22c249807b0b5e) (w 0xb1c05d407b83c2 0x2cb408785230842 0x12c2938d9900f6 0x1ecc3f38b590d02)) (q (w 0x8d464087490e86 0xe7c1608233047e 0x19042e5839d0742 0x230c1ab82e9015a) (w 0x574436815b132e 0x9ac06880d880f7 0x347c1c3801f046a 0x1d6c3a1874d13e6))) (q (q (w 0x5a40b2807b0776 0x230c1ab82e90b96 0x274048401f932e 0x1be43a781b30c2e) (w 0x8d464087490e8a 0xe7c08c811d0582 0x7c1e78b510742 0x1904461899701f2)) (q (w 0xba401d82cf015a 0x3b4238401f86ae 0x7c408e853b0b7a 0x4cc059816902ca) (w 0x98c5008e211842 0xd5c00f83a50cfa 0x18c31e80b105d2 0x1640568003004a))))) (q (q (q (q (w 0x172c000864100be 0x14ec2c380de803f 0x2cc0b4811d0dd6 0x98c71088051842) (w 0x255c3ad82e9074a 0x1bc47586c70392 0x18c00f894b1142 0x9405686410b96)) (q (w 0x402f80590006 0x2cc0ae8078803f 0x98c6968c210266 0x23c452783a50cfa) (w 0x7c4bd8985130e 0x17c02c8003004a 0x1b84001c0010aae 0x9600181e4803f))) (q (q (w 0x109c293860f0bc5 0x2ecc08785b5061e 0x1d0c4e1822b1a3e 0x1d6c3af878f0076) (w 0xfb42cc8bff12ce 0x358a02cc10d03ae 0x1f743a589f312ce 0x1ef439882170cd2)) (q (w 0x1e3c009845301a2 0x37ac2cc8bff0972 0x56c0b48165191a 0x4b2009c10d116e) (w 0x2ffc3c784271706 0x1b5442285b50b32 0xf3c1a488a5073a 0x23e466b80590026)))) (q (q (q (w 0x564000810d0446 0xc01286350b96 0x33fc05d4013803e 0x216c187831d0b32) (w 0x347c2aa8219021e 0xba43a1874d1902 0x1f5c56e80e0804b 0x1e2c10b81630e8a)) (q (w 0x1bb42cc872b0e5e 0xaf41ce839f1b76 0x1d6c1f683bb0572 0x16d42938537004a) (w 0x1b1c174840f138a 0x259c01d83db11d6 0x25444a588a112aa 0x42ab85cb0026))) (q (q (w 0x25a009c01f0006 0x335c4d38081074a 0x56445b898d11f2 0x42e581e50c6a) (w 0x96009801f0006 0x1ca43ae86431cc5 0xe9401d83db00de 0x25440e4895712ce)) (q (w 0x7c0018013004a 0x2392001c0030fd6 0x40b7813d02d6 0x8c2009c3410006) (w 0xc0458a811f02ee 0x2db200fc5b702b6 0x1d8c38c87b3013e 0x105c4698a090eb6)))))) (q (q (q (q (q (w 0x101437a4025874a 0x1a411d834f0952 0x292c3ad87ad07d2 0x166294871b0e32) (w 0x17e3c887930991 0x59404f84530f5a 0x6d45b680a10932 0xe940128b3500b2)) (q (w 0x264c45f88fd135a 0x14bc59a4025882e 0x4f406d802500b3 0x155c0cc816f0b6a) (w 0x9600980030002 0x1640ac406383ca 0x18c0c585b501b6 0xc2db8001004a))) (q (q (w 0x594229805e804b 0x1dbc3ad80a10932 0x293c06d8d2d02f6 0x18f401d83db11e2) (w 0x5bc4c385b5074a 0xc00085570332 0x944c288ad0026 0x2afa009c0251c62)) (q (w 0xfac14c812b02b6 0x7c3f640259412 0x9414a829118a2 0xac0c9807e804b) (w 0x228c1168ca30182 0x2c2c42d857317fe 0x16dc1fd871517d6 0x7c2c481b28057)))) (q (q (q (w 0x43c015829518a2 0xd8c1af883b004a 0x255c29783a5069a 0x964a588a112aa) (w 0x10dc237843d0041 0x1adc4d1899d0972 0x1e4c4e187b31652 0x1d7c3b1867b0d0a)) (q (w 0x172c3fd89db0eb6 0x37f2010c52f074a 0x16d401086c7004a 0x163c0cc816f12ae) (w 0x24144a585b70002 0x51c4a8402192aa 0xc00989490042 0x62c20785b4804b))) (q (q (w 0x844a8802511d6 0x16dc00989551292 0x2d12001c0010006 0x187c08586130542) (w 0x1f743a582128027 0x178c332810f0432 0x309c21085b30a46 0x215c16385f10a92)) (q (w 0x4c498867d01a6 0x239c1748925113a 0x187c5fd40139202 0x34fc3f1889e8043) (w 0x31f442b825717fe 0x84498867d01a6 0x4c2e885670996 0x24bc492889d0002))))) (q (q (q (q (w 0x4e48088e705d2 0x49c0ad8e3f166d 0x4c2da852f0242 0xec46588e70136) (w 0x248c497800114f6 0x227a009c003123a 0x3540cd851f09ae 0x4840d44021810a)) (q (w 0x26c01085b50a5e 0x118c53d88cb11ce 0x24bc000801308be 0x4e001891d1246) (w 0x124c18b801f1475 0x268c03485830922 0x36c20b8b79133a 0x14bc53d88cb11ce))) (q (q (w 0x6640b789310b6a 0x249444e80010026 0x2474491892f1202 0xc48e80f10006) (w 0x134449681308007 0xe2009c5b7162a 0x7e2b980110fd2 0xfd2010c13f0005)) (q (w 0x965fc8bcb1c2a 0x9ac06c847500e9 0x2f341c386cf0d6a 0xe9433e83e7047e) (w 0x7c01280390096 0x1d3c525875b0fce 0x1d143a189810076 0xba45d986350c7a)))) (q (q (q (w 0x368c01081db149e 0x76409a846b0b96 0x25ec456800f1a7a 0x107200fc003039a) (w 0x18f4212803b1ab6 0x2b043f780e9139e 0x166411884db0ac2 0x16dc69e82c70b26)) (q (w 0xfd42d088da8043 0x10403b87cf0b22 0x2a5a012c5b7005e 0x4c03f85c7084a) (w 0x6643d0858f004a 0x22bc71880410b6e 0x368c0108bff10a2 0x34f443481b90002))) (q (q (w 0xc00781cd0f8e 0x18f4465401f803e 0x1e4c3d983f88043 0x186436687f91002) (w 0x29f40b982cf0cb2 0x840ed8121006a 0x45c33e85f10966 0xb1c2cc86351262)) (q (w 0x248c29787c70ae6 0x8648e800f08d6 0x2fe45e58b1b1939 0x3bc023857c804b) (w 0x15ac17681810342 0x9401a81730206 0x1f1c434800f0372 0x24bc69e80211246)))))))) (q (q (q (q (q (q (q (w 0x3c40008003003e 0xd2010c01f123a 0x164c2cc823109b6 0x944288034804b) (w 0xc4918d3d0002 0x122a000c021003e 0x2b844ce83a71ace 0x1c64217874f0f5a)) (q (w 0x361c51d8b370e36 0x484297815d17fa 0x7e08e81b48007 0x42dc83db1bed) (w 0xf32010c00118b2 0x171c2b18ca9064e 0x13a40558d231596 0x37e2012c76b0c3e))) (q (q (w 0x61c2ed402b8002 0xb2416781571362 0x2d2c1978025055e 0x37dc0e38021007a) (w 0x95c30f860d01ce 0xac00085b9159e 0xb240498d8c804b 0x942cc8bf90a9a)) (q (w 0x16e46fb8acf01ce 0x86010803d0002 0x24246958db30ab9 0xbe000899a804b) (w 0x5f403740218042 0x200c1ab876507b6 0x256c01d8bcd0166 0x370c1d28d8d0cfa)))) (q (q (q (w 0xd5c04b40399bf2 0x262445988f70102 0x27ca020c3a50c72 0x1d6c17485cf0e86) (w 0x1bc4a788eb0e52 0xe41998df50082 0x36344d8867d074a 0x840008df91b86)) (q (w 0x2a9a010c02f0c82 0x154236402f8c32 0xe345a086cd023a 0x2ebc3fc81b10366) (w 0x1f6c40287210df6 0x24a201cc5790fba 0x4ba010c0010042 0xe543004041811a))) (q (q (w 0x11e26a8d510c3e 0x12e2e085bf0d9d 0x1b5c049805b14b9 0x265433583cd0592) (w 0x1445fc8ad30dc6 0x39c4ad803b0c3e 0xd5c0be86c680a3 0x1d9455d8ce480ab)) (q (w 0x268c4ea87b70cf6 0x14bc02a8b3b093a 0xec62380510b6a 0x37d44ad89b10c3e) (w 0x204a028c0010042 0x47c3b288950082 0x1edc2e081210236 0x268c4ea8b371672))))) (q (q (q (q (w 0x1062978b3b093a 0x46c680511335 0x4aa028c0011b86 0x14bc020805982b6) (w 0xfa402385b501b6 0x27bc4d88205030e 0x37d402a861f0076 0x40158d8d12b6)) (q (w 0x44cd802100a2 0x1ba020c0011b86 0xe941ed85810eba 0x5b4247802102aa) (w 0x4199802b1be6 0x44d880410d92 0x2acc69f8372808f 0x13540058d210806))) (q (q (w 0x19d42b98b9a8017 0xce40ad82e10a72 0x276a028c4d50ede 0x32a429382c70a3a) (w 0x12245878b1918d2 0x13540bc8051021e 0x1d6c3a68743074a 0x1463fd875d1496)) (q (w 0x36c29780590edd 0x1543fd80510b6a 0x36341d289b107b6 0x840158041008e) (w 0x56c09340218002 0x84388402b8362 0xf6c47340218002 0x8449440418076)))) (q (q (q (w 0x7344d840218002 0x449480210002 0x20ac6d687b48043 0x171a023c98712ae) (w 0x187c50182cd0d36 0x2a1c15182de80a3 0x19ba02ac2851666 0x1c545dc8b890c46)) (q (w 0x1ac2db8ca500da 0x2fdc3ce405f8bde 0x1a634d807e80c7 0x1be1a982bd07d9) (w 0xeba00fc0a1003d 0x17e41a1407588a6 0x1e632d865d0c42 0x93a03dc2cf0b8e))) (q (q (w 0x99a045c6f30a8e 0x15b43bc808d88be 0x178a048c08b0ad6 0x169c67f40938452) (w 0x2e0204bc5ef0122 0x18945f3409b88c6 0x265204ec2670d76 0x296c4b781fd0136)) (q (w 0x17dc085809d16a6 0x1fbc2b6409b8bea 0x13bc4b78d248143 0x17dc04d809d0216) (w 0x30c524409b8bea 0x1b64692836d0c4a 0x2384231856d1702 0x296c04685d0813b)))))) (q (q (q (q (q (w 0x2745c7827e811b 0x238404688a308c6 0x24a046c09b0b4e 0x23408585470842) (w 0x2ec645408d8136 0x132c5d4409382b6 0x2762a38b7c8137 0x142055c58f00fd)) (q (w 0x18b417740ad8bde 0xc7c416837519be 0x17bc02d8b01174a 0x19ec0178cde8163) (w 0x2e6418f83a5069a 0xbe02d88ff174a 0x2ee3628651072d 0x43c10c84b91865))) (q (q (w 0x108456385e30a36 0x6446ff40d18bea 0x132c28486270d86 0x95434d89911352) (w 0x148406ac10b00fe 0x3665a582671696 0x140c2728e0d03f9 0x132c67a851f16fe)) (q (w 0x2ac42fa807e81b7 0x2bf40fe40db81b6 0x8dc0f7818881bf 0x148c26580c881c3) (w 0x3a604280c98a3e 0x347c0b280e10679 0x1a445d640e185d2 0x11bc03a838c81df)))) (q (q (q (w 0x267414b821d085e 0x1eb40d685110b62 0x12ec3a786f70f2e 0x5c438d871d0e32) (w 0x14bc174812117be 0x1be43cc8b7a80eb 0x1bf419e82c70e92 0x1d404c829b05ba)) (q (w 0x484174852f10b6 0x228447589550006 0xf4c31e89671296 0x1d243d98b0c8007) (w 0x5940b480e1014a 0x16d40018c4a80eb 0x4842c585b08007 0x24144728dd516f2))) (q (q (w 0x12bc2da83d30006 0x17c4669850e8007 0x4c2c7807f014b 0xf4c22683d50b6e) (w 0xea46d086ce81c3 0x1c6c6b3874f1496 0x228a078c1b5165a 0x31f2024c049024a)) (q (w 0x165c69f845f04ae 0x7244ab82d910b6 0x44c41d80e914c6 0x23ac1748955021e) (w 0x1f5c1a540f987a6 0x6d4078871b0f7a 0x53402440f185d2 0x78c2bf808501d2))))) (q (q (q (q (w 0x12616e86fd058e 0xb1c37c80930361 0xb7419e86fd0e92 0x216c07880990536) (w 0x172c0e4895705b2 0xba44aa88a11296 0x113407c83d311d6 0x21601d80e10006)) (q (w 0xfcc1f280330085 0x35dc0648d23181e 0x37dc6ca828b1a4a 0x214531803d0c3e) (w 0x23ac22680e10006 0x3b2019c3d507a6 0x135c1d788a3009a 0x3a4187851f08ce))) (q (q (w 0x252c0878119023a 0x12404c40439142 0x255c06980f110b6 0x22844a585cb0392) (w 0xf4c47582e912aa 0x303c11783e48093 0x3a46928d77024a 0xf430f8df71b2a)) (q (w 0x113401d804914c6 0x255429d85370086 0x23ac01985271b2e 0xf54070800307a6) (w 0x9844a48261120a 0xce60087148007 0xfbc4fa892d0341 0x78c084815307a6)))) (q (q (q (w 0x10e2db886f116a 0x1edc1d4874b0169 0x16b4047803906a2 0x31240e48957044e) (w 0x251c4aa88a11296 0x167432a403985d2 0x3494075868d020e 0xe401e861f1b2a)) (q (w 0x78c2e5810f0232 0xc14383491076 0x24144aa83d311d6 0x12601d863d12ce) (w 0x1bdc1c682970679 0x360c38d871d0e9e 0x13631e8287120a 0x16cc6bb87db15a1))) (q (q (w 0x187c6ca80e700ae 0x172c024803910b6 0x251c4aa88a11296 0x47408c8967050e) (w 0xc48282e9009a 0xf4c01d863d11d6 0x18402284e28073 0x143467984f71146)) (q (w 0x1f403f84cf0212 0xe32022c51f03c6 0x156c3aa80498532 0x11442d857b00ae) (w 0x2e4c187851f0972 0x46408e80390a4e 0x16d441d804d021e 0xa1c17481390692))))))) (q (q (q (q (q (q (w 0x22844758955128e 0x18f44b3894b120a 0xf5400183d30076 0xb8405c85ea8073) (w 0x48c0a0804d1892 0x23ac4a382870b6e 0xe4625863d12ce 0xe257800307a6)) (q (w 0xb4c2a786a31a19 0x3172022cbab0073 0x1e9466f844905ba 0x16b202bc3b70c0a) (w 0x1eb457086650d96 0x1c6c38c874f0fae 0x15c093802b02b6 0x255c2d9894905fa))) (q (q (w 0x23ac09082e9076e 0x2a442da804507a6 0xc22683790bde 0xec31e890507a6) (w 0x30f42998d3e8057 0x216c2658bff00fe 0x252402b80d30ace 0xba44ab88a11296)) (q (w 0x22c48283d311d6 0x18f401583b7013a 0x17bc1e9803b1522 0xf54001844d06f2) (w 0x20ec2a58baa8057 0x13409081130b6a 0x18f448288eb05d2 0x17bc0158c4b07a6)))) (q (q (q (w 0xd12015c003089a 0xf54022c05f02de 0xe001802b089a 0x4845c6829b0a25) (w 0x13d41e181048057 0xbb42b581a11146 0x4245ff800f0372 0x1d3c02481b6809b)) (q (w 0x1263a487450df2 0xa5c14d831507ed 0x12468f81ad069a 0x1fc026815b00af) (w 0x216c37e82c71a1a 0x20ec02981c105ba 0x4840dc80151292 0x76c174800f08d6))) (q (q (w 0x113401d863d07a6 0x6e402b404d8006 0xba4007846b0242 0x32ea02bc3d303b6) (w 0x6b457c84150432 0x12fc02480950056 0x4044b5818f103e 0xba4007846b0242)) (q (w 0xec00183d303b6 0xa1c02b402b809a 0x18f4026802b05ba 0xf54001844d0076) (w 0x16dc052402b86d2 0x16dc00980aa8093 0x188c08284b0809b 0x2ee445a81090086))))) (q (q (q (q (w 0x20ec42d857f00fe 0x5401981c100a6 0x124026805f095e 0xf4c01d863d0b6e) (w 0xac001800f0372 0xf5438883d5089a 0x5613380ba8007 0x2b22015c4d705a1)) (q (w 0x159c2b684b9184a 0xce015875908c6 0x10e26b84e50a3d 0x1364aa8c491339) (w 0xbf2019c9e90065 0xa3c117405380e6 0x18612d803a80af 0xf72039c28f05bd))) (q (q (w 0xaa401d407d851e 0x23e1478aa4810b 0x2bca049c28f1521 0xa3c6384095851e) (w 0x2ae663803a814b 0x33aa05ac28f1a5d 0x356c01d40b9851e 0x386251803a8177)) (q (w 0xea075ccf70075 0x38a401d40ed8376 0x3e61478b0881e3 0x29ca07eccab0075) (w 0xa3c55a4101851e 0x41618f803a8207 0xea084c1e90075 0xaac01d410b837a)))) (q (q (q (w 0x45e1478154821b 0xea08dc1c70075 0x385401d411f826e 0x1161478044824b) (w 0xea024c28f0091 0xbc01d40b18162 0xee03d803a805f 0x1fa03dc00f08d5)) (q (w 0x1a436141278bf2 0xc00b40698bea 0x16cc6af85b68007 0xc0108a74802f) (w 0x2cc153807a825b 0x223c1d2887f11f6 0x14bc07989a2825f 0x4c632380ae81e7))) (q (q (w 0x373a099c3550495 0xffa09bc9e31442 0x1d343d9875b0ff2 0x49c36241398eaa) (w 0x1fa077c2d301de 0x26e1338b7d0136 0x2b3c12a8e1f0481 0x3492093c58f0c3e)) (q (w 0x1b1403f85fb0d3e 0x20ec16986c316fa 0x17ec34f8d30827b 0x1b0c5be86c500fe) (w 0x4f431c814f0a4e 0x7140908e21069a 0x49c04d8dc3004e 0x37e44d8892914ea)))))) (q (q (q (q (q (w 0xcbc055812d0006 0x33c4cd85b90b1e 0xc494409b8006 0x370c09c8dce8157) (w 0x26c453a8df30666 0x4b46fc82e90156 0x266c2dc809b01ce 0x37a04dc003019e)) (q (w 0x70c0c5800b0276 0xfa45178bb28017 0x132422987908157 0x1e4c69b85d5043e) (w 0xfa43b7875b0e86 0x56c19140df8242 0x95c70f87ed0cb6 0x101c69f862108be))) (q (q (w 0x14b404f894e81cf 0x4ac06f8bdf0096 0x7cc38c8a4b0f66 0x1d743b1815b02ca) (w 0xfa43b780ab0eb6 0x48407380ef069a 0x29d44d8800b004e 0x70c6e183a50aae)) (q (w 0x4b404d832f1336 0x2e6fc80031252 0x265469f83190029 0x1fd403c80c51c3e) (w 0x62c26a803b1aa2 0x16422c40158a86 0x2dc59a883b1a82 0x2c00a802700a6)))) (q (q (q (w 0xcbc0e18dc3074a 0x37e400189291362 0x4b44cd809b14ea 0x1c640f381d08017) (w 0x2e2c65a89e5073a 0xff430f868f004e 0xcc40d84015865e 0xe243ae871b0ff6)) (q (w 0xccc1d281390b02 0x37cc0b680151b86 0x24a46fc8a750016 0x266c04d80031362) (w 0x2e00180cf025a 0x56197800300f9 0x4844ba400b8016 0x2c0008a528077))) (q (q (w 0x2ae4097404b8006 0x284c0794053911a 0x29c1e48c9880b3 0x21dc446803d024a) (w 0x20142b9803280f3 0x1d6c0598527067e 0x14c69683a501ee 0x2b5403c888f1572)) (q (w 0xba443b832f111a 0x1643e040339102 0x14bc07b888f0c3e 0x1fc265856a80b3) (w 0x95c18e8d3f0f92 0x1d344f983870432 0x43c0ad8dd70e86 0x1f4c09483cf0eb6))))) (q (q (q (q (w 0x9c019884d0746 0xcbc4468ad500b2 0xce44082e910ee 0x4601e80110355) (w 0x14c0b986fd05d9 0x47c06580350022 0xcc00787c71a7a 0xcbc4468ad51102)) (q (w 0x2c000887510ee 0x21ea008c04b0006 0x18f4001800b0002 0x15cc05940118022) (w 0xcdc12986b48067 0x1edc3d8874b1386 0x4008880e806b 0x2952000c00b0006))) (q (q (w 0x175c5ae40118006 0x152c38f8a050d36 0xc008892a8097 0x14e1698a828023) (w 0x16661180c71059 0x4cc3c1801d00e9 0x228441d82e91c32 0x149c59a86e10286)) (q (w 0x60c0298059003b 0x3ac00885cb0242 0x9c5a5807d01fa 0xc000800b01b2) (w 0x390a03aca53065e 0x19c0b682e90266 0x40c18a850dc2 0x30e445540798016)))) (q (q (q (w 0x73c370409b98b6 0x45418527150a 0x370408a8834813f 0xd7205bc0270006) (w 0x1d6c4b688a900de 0x1d0c1d0816d0fae 0x347c05588a50e8a 0xc1c04f80b705d2)) (q (w 0x9c09082fb0136 0x1ab42e5832f00f2 0x2c00080eb0d92 0x4403a8a5301fa) (w 0x1be197800300fa 0x14c2938b351075 0x409081831852 0x14c41740758016))) (q (q (w 0x2d2c01380751932 0x1f407e80eb01b2 0xcbc00180010016 0xbc425f84428137) (w 0x2da063cc5b1156 0x27c2938e13039e 0x9c09080c71852 0x3ac197800300f2)) (q (w 0xd3407e800b0002 0xd341aa809b14a6 0xcbc001807d00de 0x34406a406f8022) (w 0x2c000800304ce 0x265421380d680f3 0x5fc0548b8103fa 0x165422f811b15be))))))))) (q (q (q (q (q (q (q (w 0x2c03e80790c4a 0x16cc19780030002 0x1afc13a86e080f3 0x95407085f50fba) (w 0xb4c0c1862700c2 0x26e005800100a6 0x48400585cb0039 0x95200ec32f004e)) (q (w 0x20b40c185f50c4e 0x16cc04d801d00b2 0x1e401381211b62 0x2c03e801100de) (w 0x7619780030002 0x1b840a182471c31 0x35c20a80c306fa 0x4846d8801d0bee))) (q (q (w 0x1f40378079004e 0xcbc00180010016 0xb4c0a7883a803b 0x9542fa86c50a4e) (w 0x35a02cc1210c4e 0x16403a85f70186 0x1f400e834d06aa 0x4400180010016)) (q (w 0x1e46d8832f004e 0x33d200eca5300de 0x99c5c98c2301ca 0x116401840598d3a) (w 0xbd41ce8d2b0032 0x101c3128adf0dbe 0x434e806700b2 0x13dc67a40318016)))) (q (q (q (w 0x2e4c03f869b1656 0x19ec551405984ce 0x1b845958c5305d2 0x184c02c847b08fe) (w 0x2c000862700c2 0x152c60b40598b66 0x5b417481331c86 0x40058a850dc2)) (q (w 0xd540258e4280cf 0x19c4ca8059069a 0xc600580010062 0x28aa025c2871149) (w 0x12fc02981d30b3a 0x1a740138909016e 0xbec31a804a80b3 0xbd4515404b8242))) (q (q (w 0x149c2fa81cf10be 0x12c1a68c290d82 0x1a7402c82e90a4a 0x7401880270242) (w 0x2c03e801100de 0x16619780030002 0x9425f8559179d 0xba402540259212)) (q (w 0x48407087a7004a 0x189c3098457004e 0x74037803100c2 0xcbc001807d0022) (w 0x307427686628097 0x1f7c3cb87d911c6 0x9439284bf0f46 0x1b2444c890d1212))))) (q (q (q (q (w 0x1a4362402584d2 0x2f3c42d406785a6 0x12fc218406988f6 0x149403480671c26) (w 0x3fc31a802505d2 0x12c1a68353069e 0x189c030861308ae 0x9c09085b30d5a)) (q (w 0x44037801d0062 0xc000800b00fa 0x1f5c1ae4025865e 0x25b445483a1073e) (w 0x347c06e80ab0e8a 0x1ab42e586e105d2 0xc401381210d92 0x35c20a8233065e))) (q (q (w 0x31ea025c00b0002 0x149c370832905d2 0xd3436086c50cf6 0x17dc06b84150096) (w 0x9c02c8025132a 0x4005807d0062 0x16cc008832f0006 0x14a00ec01d00de)) (q (w 0x9634e83c902ea 0xc606b8ad9182d 0x763f5801d14a5 0x280c39b869d0599) (w 0x17bc01e861f024a 0xcbc001807d003a 0x2dda00ec00b0002 0x914061404b8bee)))) (q (q (q (w 0x1662fb85e10bbe 0x9464e81cd1931 0x3ac07e88691a7a 0x2c0008003002a) (w 0x2f3c6b64015803a 0x3c6d8808700ce 0x18412f4069804a 0x1e6401889950c4e)) (q (w 0x1a40ee80170fb6 0x21a469e8025028a 0x400181350f8e 0x9600e807b0016) (w 0x14c07a80891455 0x5c49040318d3a 0x5e00580031202 0xc00a807d0049))) (q (q (w 0x17d412a4015865e 0xfd407e86270126 0x3c54d80590062 0x2b7c0388dfa804b) (w 0xc431283930c1a 0xfd403e80fc8063 0xcbc01280310096 0x74007800b0002)) (q (w 0x34f2012c0150006 0x2c000886900d2 0xc60128003003a 0x18dc31a805d1101) (w 0x16cc018896b097e 0x242c4c082e9004a 0x5600e807b002a 0x542f780510f8d)))))) (q (q (q (q (q (w 0x2c0008003003a 0x21a44688ca0802b 0x3e0dc800f0f8e 0x25d41638a0110ad) (w 0x43c0718517069a 0x3b406486c31bb6 0x7603f80bb04ce 0xdd470c85311c85)) (q (w 0x113c5f84025869a 0x149c16984f51476 0x9c09080250d86 0x1b8452982e9003a) (w 0x1a7c00787eb061a 0x304225841500fe 0x387c2a685e10bca 0x2e430680eb010a))) (q (q (w 0xc67c863104ae 0x2c00a8001065e 0x10c56481f6801f 0xdc04582670122) (w 0x17bc64485df0782 0x2c00a8001001e 0x25407681f8801f 0x2843f785d11592)) (q (w 0x163c22f83931536 0x3e00a800b001e 0x7601589e903f9 0x1e52012c26701b5) (w 0x1b1436189950bea 0x390c1a682d3182e 0xe940e681c50156 0x1b8452b8a5305d2)))) (q (q (q (w 0x9c00187eb061a 0x400a800f004a 0x12da018c32f0016 0x1e9466f84490196) (w 0x2e641928994806f 0x20d42938c17174a 0x4d426c8121029e 0x2404485890510ea)) (q (w 0x10e000800b0006 0x12e3bc824f0acd 0xa3407880550e2d 0x18140258e5d0d46) (w 0xde01285ef006e 0x29ec31e80af1209 0x2fc0ad83c501ea 0xb4c27a85010ad6))) (q (q (w 0x2654467869f1732 0xabc16d86f300fe 0x1e9466f8449096e 0x3c01880370bde) (w 0xc0058001002a 0x63400384de80a3 0x1cc15285a300ae 0x13f438b8451150e)) (q (w 0x3974351828d03ea 0xdc02886050096 0xc01885ef004a 0x2c00a8001065e) (w 0x152c00e4007801e 0x295c52981c51c86 0x4001830d0dc2 0xc4200ec0150016))))) (q (q (q (q (w 0xba4090803b1c4a 0x34f418686e114a6 0x740138d0d0b2e 0x5419780030236) (w 0x2a7200ec007001e 0x1b8452b82e9074a 0x12e42b6815b061a 0xc00e87bf090e)) (q (w 0x117c00785b3002a 0x90a007c967000e 0x3e45cf84c10a2a 0x2d6c379804b1c3e) (w 0x3c2f78d3f187a 0x1c203840d08be 0x5400580010006 0x640b68130800f))) (q (q (w 0x295c52983470472 0xc54287eb061a 0x1c007c0150dc2 0x760e68a528033) (w 0x6600180cd0031 0x76008801d0fd5 0x141c0d280bd0341 0x4145cc810d1666)) (q (w 0x274045826700fe 0x149c2a5803e8063 0x103461e8ab1055e 0xf141ce85ef0062) (w 0xc600185791192 0xc401380430781 0xcbc43a848f02b6 0x240400c80010016)))) (q (q (q (w 0x242c2bc89050006 0x1c48480151232 0x247423282788063 0x21dc49189311242) (w 0xbac55840378006 0x11a01dc5ef021a 0xec29382d30212 0x123c0998a951096)) (q (w 0x261c4ab89791b5a 0xba40058019111e 0x5400380370062 0x25640a7403f8002) (w 0xec293854b004e 0x34c0e2885f107e 0x21fc4b588a9128e 0x10e174832f12da))) (q (q (w 0x2812023c5790d05 0x2104013875b030a 0x373c0e281370e9a 0xfc02180471102) (w 0x1c00a832f006e 0x400580190bde 0xea018c03105d2 0x21a469e810905a6)) (q (w 0x5400180310f8e 0xc6000800b0032 0x2e9460b83750e6d 0x1de428f403785a6) (w 0x5431e89568077 0x1034558403f8062 0x10e2f780370a96 0x18f44a48c490d05))))))) (q (q (q (q (q (q (w 0xc01f8a7b1b3a 0x1c00a80010016 0x29ea003c0310032 0xb400340198006) (w 0xa22003c0030062 0x24c449080170af2 0x9200bc0031246 0x81c05d84630c52)) (q (w 0x390c2a5802b13d2 0x295c0308a53038a 0x1c370830d12ce 0xc0058001002a) (w 0x16bc32286d2804b 0x1e6c3db880300ca 0x252c450819d0036 0x2ac1a781210c6a))) (q (q (w 0x72a00dc2e9074a 0x80c20b82c108c2 0x22dc4c689510102 0x2ac1a783530036) (w 0x294c1d282e90242 0xcbc012802704d2 0x1b8452b87eb061a 0x2c00a80070b96)) (q (w 0x3e00789670006 0xf1454a8b0b1a85 0x52401381a7002e 0x35e41bf854b0296) (w 0x34fc55886a90a4e 0x9ec37984b71996 0xabc06282d50506 0x23b424e844903d6)))) (q (q (q (w 0x17bc142862306d6 0x41978003001e 0x82c10880150016 0x17a2007c01d000e) (w 0xdac22482d518ba 0x2c000800f050a 0x2a9a003c007002a 0x17d430c86c5069a)) (q (w 0x184222807f14ca 0x36e40c1867b08be 0x5442db806b071e 0x4c085830d074a) (w 0x40b086e114ae 0xc197800b000e 0xc340f689bc801f 0x295c00787eb150a))) (q (q (w 0xcbc00081610006 0x1c40786e10246 0x1faa007c9670016 0x1c4078011039a) (w 0x18a007c00f0016 0x1a4438a807f0882 0x1ac1c789cf00da 0x1c2db800f0bde)) (q (w 0x6197800b0002 0x91403382670aa5 0x2d4081862b1602 0x1e2f785e10202) (w 0x21ca005c8c10221 0x400180211bfa 0x37f4000829e801f 0xc3e3401192ce))))) (q (q (q (q (w 0x21ec31e800e8027 0x102007c0030042 0x316200ac0010006 0x5e4ad8dfd0002) (w 0x6e0008dfd11c9 0x40018dfd0161 0x37f4017401d8022 0x400d8015003a)) (q (w 0x5c00c80158022 0xa1c7254019801e 0x127404685270037 0x18f450188eb041e) (w 0x2b404c85ef0002 0x6a00ec0150022 0x197c24e85271b62 0x17bc31e8a03041e))) (q (q (w 0x5400880ad0132 0x5c00e800f002e 0x139c17c401b801e 0x447580110a4e) (w 0x8672e804a803b 0x1274157835b0b61 0x8430287a519be 0x15cc04b83c1003a)) (q (w 0x25244ab86831b36 0x6c08b863d11d6 0xc00a8d9d0032 0x4400b800f0002) (w 0x4146fe805a8033 0x182200dc0110002 0x6c599864d0b6e 0x6402280110bde)))) (q (q (q (w 0x6600b800f0022 0x3c00b863d0029 0x69a00ac01910f6 0xb4c46781070106) (w 0x1cfc5d28c370de6 0xc4348d3d06de 0x400a81db0372 0x4400b80ad0bde)) (q (w 0x1dc39b4017801e 0x21a40678367009e 0x5c69e800103b6 0x6e400780030026) (w 0xe0c000c0150022 0x3e1e880008007 0x2008cd1d0001 0x97400040138772))) (q (q (w 0x5e1328000802b 0x200cc3bd0001 0xe64000401b87ae 0x861c88000803b) (w 0x2012c8830001 0x2fa4000402b9486 0xe00183088003 0x34dc001801f0d8d)) (q (w 0x42001c1210e96 0x10ec005401f92b6 0x1f9c1dd86b30d6a 0x14aa005c3570eb6) (w 0xa4c19d402f8232 0xc608983550efa 0x2a01fc23f07d9 0x324c008400b8cfa)))))) (q (q (q (q (q (w 0x11667780108083 0x18f438c875b0045 0x1dac0644047836a 0x64053404b94c6) (w 0x1d6c38c8be110b6 0x3c4aa8023128e 0x484013804b0c7a 0x440078047021e)) (q (w 0x7c007801114f6 0x19ec4e44019808a 0x8e30f8ce50c36 0x8c0098b1b1a49) (w 0x2644aa86c70dce 0x4400c80a3160a 0xf4022801f001e 0x8444540138c3e))) (q (q (w 0x1a6c2e18d1b00fe 0x2b41668073011e 0x1c66f87a50bde 0x4401e861f0026) (w 0x444b3801f001e 0x4e4b38010800f 0xea003c0070081 0xa0c62940198a96)) (q (w 0xd3400a862306d6 0xc441d8a050086 0x1c7438c86f70eb6 0x20ea00ac63d0bde) (w 0x6d408781130032 0x56008863d002a 0x941a68b2f10b5 0x255c1278779174a)))) (q (q (q (w 0x198a00cc5ef0072 0x251c25f8c1d032a 0x18f4018883b0032 0x1f5c37b87970eb6) (w 0x16cc38d871d0e32 0x9c1e0812117be 0x440078a7b002a 0x440078a7a802b)) (q (w 0x1c64159800a8033 0x252c1ef81b5087e 0xfc35940219142 0x1c644e1875b0016) (w 0x3ec019400b8e3a 0x101c22f859b0ada 0xfb2011c95701d2 0x147c62b84b91542))) (q (q (w 0x89c0598527075a 0x1eec10b89490af2 0x44011894702ce 0x255c450894b0b96) (w 0x6cc0ad89550392 0x47441d800b1ca2 0x2554010810f0226 0x22844ab8d290392)) (q (w 0x5400c863d1296 0x1c00f85cb0022 0x4467780130c82 0x20ec3b480368017) (w 0x2d6c14d829505e6 0x3c48e89670bde 0x440518099003e 0x85c6b440158016))))) (q (q (q (q (w 0x43c29387bb0a3e 0xbc19d86b508e6 0x1d7c3a188051386 0x247436383ed0eb6) (w 0x255445085cb001e 0x2f941f640218146 0x9c007891d0d8e 0x72414d82950042)) (q (w 0x1c00f80a3002a 0x4467780110016 0x42003c01b0082 0xf7c016400b94f6) (w 0x1e00380110032 0x1e6c390800316d5 0x29410c84150a22 0x442db880f0ba6))) (q (q (w 0x502001c027000e 0x4c4ad80070332 0x17cc5ca40158022 0x16ec12684090012) (w 0x22d2004c5b70056 0x1fa00ccb15003a 0x64008858f0092 0x6c00980070b6e)) (q (w 0x12e40044019803e 0x1c407800302e2 0x1c02f4003804e 0x4400c801312b6) (w 0x255c62486cc8013 0x1d14525863d1292 0x17cc6528219067a 0x19ec00682e10c32)))) (q (q (w 0x2ca4126867914ca 0x2940fd8519002e 0xa40028001021e 0x1c2db802b0022) (w 0xc14d80348003 0x1b1c4aa852f009a 0x9c090863d1292 0x4c00c80110002)) (q (w 0x1c2db8009002a 0x11400f80111926 0x350c00840018036 0x18ec000800b039a) (w 0x780070022 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h79 h95 h97 h103 h112 h117 h125
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568132 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3878,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 Z894 18),(R u34 Z1719 34),Z2697⟩,⟨⟨Z287,(R (R Z3972 u79 79) u112 112),Z287,Z287⟩,(R u82 Z1113 82),(R u98 Z1942 98),Z2969⟩,⟨⟨(R Z484 u2 2),Z4050,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1283,(R u98 Z2158 98),Z3385⟩,⟨⟨(R Z667 u79 79),(R Z4137 u112 112),(R Z667 u79 79),(R Z667 u79 79)⟩,Z1442,Z2339,Z3680⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3910,(R u1 Z103 1),(R u1 Z103 1)⟩,Z940,Z1780,(R u117 Z2782 117)⟩,⟨⟨Z318,(R Z3993 u103 103),Z318,Z318⟩,(R u95 Z1157 95),Z2016,Z3010⟩,⟨⟨Z531,Z4069,Z531,Z531⟩,(R u82 Z1325 82),(R Z2220 u123 123),Z3467⟩,⟨⟨Z720,Z4157,Z720,Z720⟩,Z1502,(R Z2377 u112 112),Z3735⟩⟩,⟨⟨⟨Z172,(R Z3931 u112 112),Z172,Z172⟩,(R u18 Z985 18),(R u98 Z1826 98),Z2859⟩,⟨⟨Z398,Z4014,Z398,Z398⟩,Z1205,Z2080,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z600,Z4099,Z600,Z600⟩,Z1369,Z2247,Z3560⟩,⟨Z781,Z1539,(R u34 (R u18 Z2561 18) 34),Z3795⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3952 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u117 Z1064 117),(R u117 Z1888 117),Z2922⟩,⟨⟨(R u1 Z426 1),Z4032,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1235,(R Z2115 u97 97),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z625,Z4118,Z625,Z625⟩,Z1412,Z2307,Z3617⟩,⟨Z814,Z1617,(R (R Z2642 u119 119) u123 123),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3896,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z903 82),(R u98 Z1736 98),(R u117 Z2736 117)⟩,⟨⟨(R Z298 u66 66),(R Z3977 u79 79),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1120 82),(R u98 Z1949 98),Z2989⟩,⟨⟨Z498,Z4055,Z498,Z498⟩,(R u18 Z1290 18),Z2166,Z3417⟩,⟨⟨Z694,Z4141,Z694,Z694⟩,(R (R Z1470 u31 31) u61 61),Z2344,Z3691⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3916,(R u65 Z117 65),(R u65 Z117 65)⟩,Z961,(R (R Z1794 u97 97) u103 103),(R u117 Z2789 117)⟩,⟨⟨Z332,Z3997,Z332,Z332⟩,(R u95 Z1166 95),Z2021,Z3016⟩,⟨⟨Z554,Z4073,Z554,Z554⟩,(R u82 Z1332 82),Z2224,Z3493⟩,⟨⟨Z725,Z4165,Z725,Z725⟩,Z1509,Z2453,Z3745⟩⟩,⟨⟨⟨Z187,Z3938,Z187,Z187⟩,(R u82 Z1007 82),(R u98 Z1836 98),(R u55 Z2865 55)⟩,⟨⟨Z402,Z4018,Z402,Z402⟩,Z1215,Z2089,Z3177⟩,⟨⟨Z607,(R (R Z4105 u103 103) u112 112),Z607,Z607⟩,(R u95 Z1384 95),Z2258,Z3578⟩,⟨Z785,Z1545,(R u98 (R u82 Z2587 82) 98),Z3813⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3958,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1076,(R u34 Z1906 34),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z441 65),Z4036,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1248,(R u34 Z2125 34),Z3317⟩,⟨⟨Z632,Z4123,Z632,Z632⟩,Z1427,(R Z2324 u111 111),Z3632⟩,⟨(R (R Z826 u79 79) u112 112),(R (R Z1629 u31 31) u64 64),Z2652,Z3859⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3900,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z910 82),(R u98 Z1742 98),(R (R u117 Z2749 117) u119 119)⟩,⟨⟨Z305,Z3981,Z305,Z305⟩,(R u55 Z1133 55),(R u55 Z1964 55),Z2994⟩,⟨⟨Z513,Z4059,Z513,Z513⟩,(R u18 Z1302 18),(R (R Z2195 u47 47) u59 59),Z3445⟩,⟨⟨Z703,Z4148,Z703,Z703⟩,(R u95 Z1475 95),Z2361,Z3706⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3922,(R u65 Z127 65),(R u65 Z127 65)⟩,Z969,(R u34 Z1802 34),Z2805⟩,⟨⟨Z377,Z4004,Z377,Z377⟩,Z1184,Z2053,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z565,Z4078,Z565,Z565⟩,Z1344,Z2230,Z3505⟩,⟨(R (R Z747 u31 31) u47 47),Z1515,(R (R Z2460 u47 47) u64 64),Z3760⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3943,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1011 82),(R u98 Z1840 98),Z2898⟩,⟨⟨Z406,Z4023,Z406,Z406⟩,Z1222,Z2096,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z613,(R Z4110 u103 103),Z613,Z613⟩,Z1398,(R Z2270 u112 112),Z3593⟩,⟨Z790,(R u127 (R u95 Z1583 95) 127),(R u55 Z2606 55),Z3824⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3963 u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1083 18),(R u34 Z1917 34),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z449 65),(R Z4041 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1260,(R u34 Z2135 34),Z3325⟩,⟨⟨Z650,Z4127,Z650,Z650⟩,Z1432,(R (R Z2328 u111 111) u125 125),Z3639⟩,⟨(R u18 (R u1 Z836 1) 18),(R u95 Z1637 95),Z2679,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3904,(R u1 Z99 1),(R u1 Z99 1)⟩,Z917,Z1752,Z2753⟩,⟨⟨Z310,Z3985,Z310,Z310⟩,(R u55 Z1145 55),(R u55 Z1977 55),Z3001⟩,⟨⟨Z524,Z4064,Z524,Z524⟩,(R u82 Z1316 82),Z2211,Z3460⟩,⟨⟨Z715,Z4152,Z715,Z715⟩,(R u95 Z1485 95),Z2365,Z3722⟩⟩,⟨⟨⟨Z139,Z3926,Z139,Z139⟩,(R u18 Z974 18),(R u34 Z1812 34),(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨Z391,Z4010,Z391,Z391⟩,Z1197,Z2064,(R Z3097 u64 64)⟩,⟨⟨Z590,(R Z4085 u112 112),Z590,Z590⟩,(R (R Z1364 u31 31) u59 59),Z2236,Z3536⟩,⟨Z777,Z1533,(R Z2538 u97 97),Z3765⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3947,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1046 u53 53),Z1854,(R Z2908 u119 119)⟩,⟨⟨(R u1 Z417 1),Z4027,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1226,Z2106,Z3222⟩,⟨⟨Z617,Z4114,Z617,Z617⟩,Z1403,(R (R Z2297 u47 47) u61 61),Z3613⟩,⟨Z794,(R u127 (R u95 Z1594 95) 127),Z2624,Z3837⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z3967 u79 79),(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1094 18),(R u98 Z1932 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z460,Z4046,Z460,Z460⟩,Z1274,(R u98 Z2151 98),Z3337⟩,⟨⟨Z654,Z4132,Z654,Z654⟩,Z1438,Z2332,Z3651⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1663 1) 34),Z2690,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3879,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 (R Z900 u2 2) 18),(R u34 Z1723 34),Z2699⟩,⟨⟨Z288,(R Z3973 u79 79),Z288,Z288⟩,(R u82 Z1114 82),(R u98 Z1943 98),Z2971⟩,⟨⟨Z486,Z4051,Z486,Z486⟩,Z1286,(R u98 Z2160 98),Z3395⟩,⟨⟨(R Z668 u79 79),(R Z4138 u112 112),(R Z668 u79 79),(R Z668 u79 79)⟩,Z1447,Z2341,Z3683⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3911,(R u1 Z104 1),(R u1 Z104 1)⟩,Z950,Z1781,(R u117 Z2783 117)⟩,⟨⟨Z320,(R Z3994 u103 103),Z320,Z320⟩,(R u95 Z1160 95),Z2017,Z3012⟩,⟨⟨Z542,(R Z4070 u112 112),Z542,Z542⟩,(R u82 Z1328 82),(R (R Z2221 u111 111) u123 123),Z3488⟩,⟨⟨Z721,Z4162,Z721,Z721⟩,Z1503,(R Z2381 u112 112),Z3737⟩⟩,⟨⟨⟨Z176,Z3934,Z176,Z176⟩,(R u82 Z997 82),(R u98 Z1827 98),(R u55 Z2860 55)⟩,⟨⟨Z399,Z4015,Z399,Z399⟩,Z1211,Z2083,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z601,Z4101,Z601,Z601⟩,Z1370,Z2252,Z3572⟩,⟨Z782,Z1540,(R u98 (R u82 Z2577 82) 98),Z3799⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3954,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u117 Z1065 117),(R u117 Z1898 117),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z434 65),Z4033,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1236,Z2117,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z628,Z4120,Z628,Z628⟩,Z1413,Z2311,Z3618⟩,⟨Z815,Z1618,(R (R Z2645 u119 119) u123 123),Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3897 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z906 82),(R u98 Z1737 98),(R u117 Z2745 117)⟩,⟨⟨Z300,(R Z3978 u79 79),Z300,Z300⟩,(R u82 Z1121 82),(R u98 Z1950 98),Z2990⟩,⟨⟨(R Z509 u66 66),(R Z4056 u112 112),(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1293 18),Z2170,Z3432⟩,⟨⟨Z695,Z4142,Z695,Z695⟩,(R (R Z1471 u31 31) u61 61),Z2345,Z3697⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3917,(R u65 Z118 65),(R u65 Z118 65)⟩,Z962,(R (R Z1795 u97 97) u103 103),Z2793⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3998,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,(R u95 Z1169 95),Z2029,Z3017⟩,⟨⟨Z558,Z4075,Z558,Z558⟩,(R u82 Z1334 82),Z2226,Z3495⟩,⟨⟨Z726,Z4166,Z726,Z726⟩,Z1510,(R (R Z2456 u47 47) u64 64),Z3756⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3939,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1008 82),(R u98 Z1837 98),(R u55 Z2866 55)⟩,⟨⟨Z403,Z4019,Z403,Z403⟩,Z1216,Z2091,Z3196⟩,⟨⟨Z610,(R Z4106 u103 103),Z610,Z610⟩,(R Z1391 u123 123),Z2259,Z3579⟩,⟨Z786,Z1546,Z2594,Z3816⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3959,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1077 18),(R u34 Z1910 34),Z2946⟩,⟨⟨(R u65 Z443 65),(R Z4038 u103 103),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1251,(R u34 Z2128 34),Z3318⟩,⟨⟨Z633,(R Z4124 u112 112),Z633,Z633⟩,Z1428,(R (R Z2325 u111 111) u125 125),Z3633⟩,⟨(R (R Z827 u79 79) u112 112),(R (R Z1630 u31 31) u64 64),Z2653,Z3860⟩⟩⟩,⟨⟨⟨⟨Z88,Z3901,Z88,Z88⟩,(R u82 Z912 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R (R u117 Z2750 117) u119 119) u125 125)⟩,⟨⟨Z307,Z3982,Z307,Z307⟩,(R u55 Z1136 55),(R u55 Z1968 55),Z2995⟩,⟨⟨Z518,Z4061,Z518,Z518⟩,(R u18 Z1303 18),(R (R Z2196 u47 47) u59 59),Z3451⟩,⟨⟨Z706,Z4149,Z706,Z706⟩,Z1478,Z2362,Z3716⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3923,(R u65 Z128 65),(R u65 Z128 65)⟩,Z970,(R u34 Z1803 34),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z378,Z4005,Z378,Z378⟩,Z1187,Z2056,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z571,(R Z4079 u103 103),Z571,Z571⟩,Z1355,Z2231,Z3521⟩,⟨(R (R Z748 u31 31) u47 47),Z1516,Z2488,Z3762⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3944,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1012 82),(R u98 Z1841 98),Z2901⟩,⟨⟨(R u1 Z408 1),Z4024,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1223,Z2097,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z614,(R Z4111 u103 103),Z614,Z614⟩,Z1399,(R Z2271 u112 112),Z3594⟩,⟨Z791,(R u127 (R u95 Z1586 95) 127),(R u55 Z2607 55),Z3830⟩⟩,⟨⟨⟨Z244,(R Z3964 u79 79),Z244,Z244⟩,(R u18 Z1087 18),(R u34 Z1918 34),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z450 65),Z4042,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1265,(R u34 Z2137 34),Z3327⟩,⟨⟨Z651,Z4129,Z651,Z651⟩,Z1433,Z2329,Z3641⟩,⟨(R u18 (R u1 Z838 1) 18),(R u95 Z1640 95),Z2680,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3906 u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,Z922,Z1753,Z2773⟩,⟨⟨Z314,Z3986,Z314,Z314⟩,(R u55 Z1148 55),(R Z1980 u47 47),Z3003⟩,⟨⟨Z525,Z4065,Z525,Z525⟩,(R u82 Z1319 82),(R (R Z2217 u111 111) u123 123),Z3462⟩,⟨⟨Z716,Z4154,Z716,Z716⟩,Z1490,Z2374,Z3724⟩⟩,⟨⟨⟨Z141,(R Z3928 u103 103),Z141,Z141⟩,(R u18 Z981 18),(R u34 Z1813 34),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨Z393,Z4011,Z393,Z393⟩,Z1199,Z2067,Z3111⟩,⟨⟨Z593,Z4087,Z593,Z593⟩,(R (R Z1366 u31 31) u59 59),Z2240,Z3546⟩,⟨Z778,Z1535,(R u34 (R u18 Z2551 18) 34),Z3773⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3949 u103 103),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u117 Z1053 117),Z1867,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4028,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1227,Z2109,Z3223⟩,⟨⟨Z618,(R Z4115 u112 112),Z618,Z618⟩,Z1404,(R (R Z2299 u47 47) u61 61),Z3614⟩,⟨Z795,(R u127 (R u95 Z1597 95) 127),Z2630,Z3840⟩⟩,⟨⟨⟨Z275,(R (R Z3969 u79 79) u103 103),Z275,Z275⟩,(R u82 Z1103 82),(R u98 Z1936 98),Z2965⟩,⟨⟨Z471,Z4047,Z471,Z471⟩,Z1277,(R u98 Z2152 98),Z3339⟩,⟨⟨Z663,(R Z4133 u112 112),Z663,Z663⟩,Z1439,Z2333,Z3652⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1666 1) 34),Z2691,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z901 82),(R u34 (R Z1729 u2 2) 34),(R u117 Z2732 117)⟩,⟨⟨Z293,(R Z3974 u79 79),Z293,Z293⟩,(R u82 Z1115 82),(R u98 Z1944 98),Z2977⟩,⟨⟨Z489,(R Z4053 u103 103),Z489,Z489⟩,Z1287,(R u98 Z2161 98),Z3399⟩,⟨⟨(R Z670 u79 79),(R Z4139 u112 112),(R Z670 u79 79),(R Z670 u79 79)⟩,Z1464,Z2342,Z3684⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3914,(R u65 Z115 65),(R u65 Z115 65)⟩,Z952,Z1782,(R u117 Z2787 117)⟩,⟨⟨Z323,Z3995,Z323,Z323⟩,Z1161,Z2019,Z3013⟩,⟨⟨Z547,Z4071,Z547,Z547⟩,(R u82 Z1329 82),(R (R Z2222 u111 111) u123 123),Z3489⟩,⟨⟨Z722,Z4163,Z722,Z722⟩,Z1504,Z2448,Z3739⟩⟩,⟨⟨⟨Z184,Z3936,Z184,Z184⟩,(R u82 Z998 82),(R u98 Z1828 98),(R u55 Z2862 55)⟩,⟨⟨Z400,Z4016,Z400,Z400⟩,Z1212,Z2086,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z605,(R Z4103 u103 103),Z605,Z605⟩,(R u95 Z1372 95),Z2253,Z3574⟩,⟨Z783,Z1541,(R u98 (R u82 Z2583 82) 98),Z3800⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3955,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u117 Z1069 117),(R (R Z1900 u97 97) u103 103),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z437 65),Z4034,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1242,(R u34 Z2119 34),(R Z3228 u125 125)⟩,⟨⟨Z630,Z4121,Z630,Z630⟩,Z1423,Z2320,Z3619⟩,⟨Z817,(R Z1627 u31 31),(R (R Z2646 u119 119) u123 123),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3898,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z907 82),(R u98 Z1739 98),(R (R (R u117 Z2747 117) u119 119) u125 125)⟩,⟨⟨Z302,(R Z3979 u79 79),Z302,Z302⟩,Z1126,Z1955,Z2991⟩,⟨⟨(R Z510 u66 66),Z4057,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1297 18),(R (R Z2191 u47 47) u59 59),Z3437⟩,⟨⟨Z701,Z4145,Z701,Z701⟩,(R (R Z1473 u31 31) u61 61),Z2351,Z3703⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3918,(R u65 Z125 65),(R u65 Z125 65)⟩,Z963,Z1799,Z2794⟩,⟨⟨Z353,(R Z3999 u112 112),Z353,Z353⟩,(R Z1178 u119 119),Z2031,Z3071⟩,⟨⟨(R Z559 u79 79),Z4076,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1337,Z2228,Z3496⟩,⟨⟨Z729,Z4167,Z729,Z729⟩,Z1513,(R (R Z2458 u47 47) u64 64),Z3758⟩⟩,⟨⟨⟨Z194,(R Z3940 u79 79),Z194,Z194⟩,(R u82 Z1009 82),(R u98 Z1838 98),(R u55 Z2869 55)⟩,⟨⟨Z404,Z4020,Z404,Z404⟩,Z1217,Z2093,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z611,(R Z4107 u103 103),Z611,Z611⟩,Z1394,Z2265,Z3589⟩,⟨Z787,Z1547,(R u55 Z2595 55),Z3817⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3960,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1081 18),(R u34 Z1911 34),Z2947⟩,⟨⟨(R u65 Z446 65),Z4039,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1254,(R u34 Z2131 34),Z3321⟩,⟨⟨Z634,Z4125,Z634,Z634⟩,Z1429,(R (R Z2326 u111 111) u125 125),Z3635⟩,⟨Z830,(R (R Z1631 u31 31) u64 64),Z2670,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3902,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z914 82),Z1746,(R (R u117 Z2751 117) u125 125)⟩,⟨⟨Z308,Z3983,Z308,Z308⟩,(R u55 Z1139 55),(R u55 Z1970 55),Z2997⟩,⟨⟨Z519,Z4062,Z519,Z519⟩,(R u18 Z1305 18),Z2198,Z3452⟩,⟨⟨Z713,Z4150,Z713,Z713⟩,Z1481,Z2363,Z3718⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3924,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z971 18),(R u34 Z1810 34),(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨Z380,Z4006,Z380,Z380⟩,Z1190,(R (R Z2058 u103 103) u112 112),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z579,Z4081,Z579,Z579⟩,(R Z1362 u31 31),Z2233,Z3524⟩,⟨(R (R Z749 u31 31) u47 47),Z1529,(R Z2511 u53 53),Z3763⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3945,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1021,Z1850,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u1 Z411 1),(R Z4025 u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1224,Z2102,Z3220⟩,⟨⟨Z615,(R Z4112 u103 103),Z615,Z615⟩,Z1400,(R Z2275 u112 112),Z3595⟩,⟨Z792,(R u127 (R u95 Z1588 95) 127),(R u55 Z2613 55),Z3833⟩⟩,⟨⟨⟨Z247,(R Z3965 u79 79),Z247,Z247⟩,(R u18 Z1088 18),(R u34 Z1922 34),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z452 65),Z4043,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1268,(R u98 Z2145 98),Z3328⟩,⟨⟨Z652,Z4130,Z652,Z652⟩,Z1436,Z2330,Z3642⟩,⟨(R u18 (R u1 Z840 1) 18),Z1643,Z2681,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3907,(R u1 Z101 1),(R u1 Z101 1)⟩,Z934,Z1763,(R Z2776 u53 53)⟩,⟨⟨Z315,Z3987,Z315,Z315⟩,(R Z1150 u31 31),Z2011,Z3004⟩,⟨⟨Z529,(R Z4067 u103 103),Z529,Z529⟩,(R u82 Z1322 82),(R Z2218 u111 111),Z3463⟩,⟨⟨Z718,Z4155,Z718,Z718⟩,Z1500,Z2375,Z3730⟩⟩,⟨⟨⟨Z146,Z3929,Z146,Z146⟩,(R u18 Z982 18),(R u34 Z1815 34),(R u63 (R u55 Z2826 55) 63)⟩,⟨⟨Z394,Z4012,Z394,Z394⟩,Z1200,Z2070,Z3112⟩,⟨⟨Z594,Z4091,Z594,Z594⟩,(R (R Z1367 u31 31) u59 59),Z2241,Z3553⟩,⟨Z779,Z1536,(R u34 (R u18 Z2557 18) 34),Z3774⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3950,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u117 Z1058 117),(R Z1875 u53 53),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4030,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1228,(R Z2112 u97 97),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z621,Z4116,Z621,Z621⟩,Z1406,(R (R Z2300 u47 47) u61 61),Z3615⟩,⟨Z796,(R u95 (R Z1600 u79 79) 95),Z2636,Z3841⟩⟩,⟨⟨⟨Z281,(R Z3970 u79 79),Z281,Z281⟩,(R u82 Z1107 82),(R u98 Z1937 98),Z2966⟩,⟨⟨Z472,Z4048,Z472,Z472⟩,Z1280,(R u98 Z2154 98),Z3341⟩,⟨⟨Z664,(R Z4134 u112 112),Z664,Z664⟩,Z1440,Z2335,Z3656⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1668 1) 34),Z2692,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3895,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z902 82),(R u98 Z1735 98),(R u117 Z2733 117)⟩,⟨⟨(R Z296 u66 66),(R Z3975 u79 79),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1119 82),(R u98 Z1948 98),Z2978⟩,⟨⟨Z497,Z4054,Z497,Z497⟩,Z1288,(R u98 Z2163 98),Z3412⟩,⟨⟨Z671,(R Z4140 u112 112),Z671,Z671⟩,(R (R Z1469 u31 31) u61 61),Z2343,Z3686⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3915,(R u65 Z116 65),(R u65 Z116 65)⟩,Z953,Z1792,(R u117 Z2788 117)⟩,⟨⟨Z329,Z3996,Z329,Z329⟩,(R u95 Z1163 95),Z2020,Z3015⟩,⟨⟨Z548,Z4072,Z548,Z548⟩,(R u82 Z1331 82),Z2223,Z3491⟩,⟨⟨Z723,Z4164,Z723,Z723⟩,Z1508,Z2450,Z3741⟩⟩,⟨⟨⟨Z185,Z3937,Z185,Z185⟩,(R u82 Z1000 82),(R u98 Z1829 98),(R u55 Z2863 55)⟩,⟨⟨Z401,Z4017,Z401,Z401⟩,Z1214,Z2088,(R Z3123 u128 128)⟩,⟨⟨Z606,(R Z4104 u103 103),Z606,Z606⟩,(R u95 Z1379 95),Z2257,Z3575⟩,⟨Z784,Z1542,(R u98 (R u82 Z2586 82) 98),Z3810⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3957,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1070,Z1905,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z440 65),Z4035,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1247,(R u34 Z2122 34),(R Z3229 u128 128)⟩,⟨⟨Z631,Z4122,Z631,Z631⟩,Z1424,(R (R Z2323 u111 111) u125 125),Z3620⟩,⟨Z820,(R (R Z1628 u31 31) u64 64),Z2647,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3899,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z909 82),(R u98 Z1740 98),(R (R (R u117 Z2748 117) u119 119) u125 125)⟩,⟨⟨Z304,(R Z3980 u79 79),Z304,Z304⟩,Z1129,(R u55 Z1961 55),Z2992⟩,⟨⟨Z512,Z4058,Z512,Z512⟩,(R u18 Z1299 18),(R (R Z2193 u47 47) u59 59),Z3439⟩,⟨⟨Z702,Z4146,Z702,Z702⟩,(R u95 Z1474 95),Z2354,Z3704⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3919 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,Z964,(R u34 Z1800 34),Z2795⟩,⟨⟨Z363,(R Z4000 u112 112),Z363,Z363⟩,Z1182,Z2034,Z3087⟩,⟨⟨(R Z564 u79 79),Z4077,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1341,Z2229,Z3498⟩,⟨Z735,Z1514,(R (R Z2459 u47 47) u64 64),Z3759⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3942,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1010 82),(R u98 Z1839 98),Z2897⟩,⟨⟨Z405,(R Z4022 u103 103),Z405,Z405⟩,Z1218,Z2094,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z612,(R Z4108 u103 103),Z612,Z612⟩,Z1395,Z2269,Z3591⟩,⟨Z789,Z1548,(R u55 Z2601 55),Z3823⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3962 u79 79),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1082 18),(R u34 Z1916 34),Z2948⟩,⟨⟨(R u65 Z447 65),Z4040,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1256,(R u34 Z2132 34),Z3324⟩,⟨⟨Z643,Z4126,Z643,Z643⟩,Z1430,(R Z2327 u125 125),Z3637⟩,⟨(R u18 (R u1 Z833 1) 18),(R u95 Z1633 95),Z2678,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3903,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 (R Z916 u66 66) 82),Z1751,(R (R (R u117 Z2752 117) u119 119) u125 125)⟩,⟨⟨Z309,Z3984,Z309,Z309⟩,(R u55 Z1142 55),(R u55 Z1974 55),Z2998⟩,⟨⟨Z522,Z4063,Z522,Z522⟩,(R u18 Z1306 18),Z2205,Z3456⟩,⟨⟨Z714,Z4151,Z714,Z714⟩,(R u95 Z1484 95),Z2364,Z3719⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3925,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z972 18),(R u34 Z1811 34),(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨Z386,Z4009,Z386,Z386⟩,Z1196,(R (R Z2059 u103 103) u112 112),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z588,Z4083,Z588,Z588⟩,(R (R Z1363 u31 31) u59 59),Z2235,Z3525⟩,⟨(R (R Z750 u31 31) u47 47),Z1530,(R u117 Z2525 117),Z3764⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3946,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1023,Z1852,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z414 1),Z4026,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1225,Z2103,Z3221⟩,⟨⟨Z616,(R Z4113 u103 103),Z616,Z616⟩,Z1401,Z2276,Z3596⟩,⟨Z793,(R u127 (R u95 Z1592 95) 127),Z2623,Z3835⟩⟩,⟨⟨⟨Z261,(R Z3966 u79 79),Z261,Z261⟩,(R u18 Z1089 18),(R u34 Z1923 34),(R Z2963 u125 125)⟩,⟨⟨Z455,Z4044,Z455,Z455⟩,Z1271,(R u98 Z2148 98),Z3333⟩,⟨⟨Z653,Z4131,Z653,Z653⟩,Z1437,Z2331,Z3644⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1658 u128 128),Z2682,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z3909 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,Z937,Z1769,(R u117 Z2781 117)⟩,⟨⟨Z317,Z3988,Z317,Z317⟩,Z1156,Z2013,Z3007⟩,⟨⟨Z530,Z4068,Z530,Z530⟩,(R u82 Z1323 82),(R (R Z2219 u111 111) u123 123),Z3465⟩,⟨⟨Z719,Z4156,Z719,Z719⟩,Z1501,(R Z2376 u112 112),Z3733⟩⟩,⟨⟨⟨Z159,Z3930,Z159,Z159⟩,(R u18 Z983 18),Z1824,(R u55 (R Z2829 u53 53) 55)⟩,⟨⟨Z395,Z4013,Z395,Z395⟩,Z1202,Z2076,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z599,Z4095,Z599,Z599⟩,(R u95 Z1368 95),Z2242,Z3559⟩,⟨Z780,Z1538,(R u34 (R u18 Z2560 18) 34),Z3794⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3951,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u117 Z1059 117),(R u117 Z1886 117),Z2912⟩,⟨⟨(R u1 Z424 1),Z4031,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1229,(R Z2114 u97 97),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z622,Z4117,Z622,Z622⟩,Z1407,(R (R Z2302 u47 47) u61 61),Z3616⟩,⟨Z797,Z1606,(R (R Z2641 u119 119) u123 123),Z3847⟩⟩,⟨⟨⟨Z282,(R Z3971 u79 79),Z282,Z282⟩,(R u82 Z1109 82),(R u98 Z1938 98),Z2968⟩,⟨⟨(R Z483 u2 2),Z4049,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1282,(R u98 Z2157 98),Z3372⟩,⟨⟨(R Z665 u79 79),(R Z4135 u112 112),(R Z665 u79 79),(R Z665 u79 79)⟩,Z1441,Z2337,Z3670⟩,⟨(R u18 Z886 18),(R u34 (R u1 Z1669 1) 34),Z2696,Z3876⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
