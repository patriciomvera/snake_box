import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s2253289 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 581699) (lf 3522823) (lf 14362312790)) (node (lf 47832446984199) (lf 62127843385361) (lf 3309923) (lf 47832446984199)) (node (lf 8486285992611741450374) (lf 128108608413863) (lf 117657945423896) (lf 8486285992611741450374)) (node (lf 63225878454323) (lf 134156727894194) (lf 11677925422) (lf 63225878454323))) (node (node (lf 13355835527) (lf 56629748359175) (lf 3440943) (lf 128658296356966)) (node (lf 1279055281669775372) (lf 103367511432038939215151174) (lf 3457393) (lf 1279055281669775372)) (node (lf 8560118009301034123400) (lf 61030076801099) (lf 13825064988) (lf 8560118009301034123400)) (node (lf 1499191) (lf 7986896951) (lf 548922) (lf 1499191))) (node (node (lf 13691617421) (lf 99135754527527676485877768) (lf 3506491) (lf 13691617421)) (node (lf 352291) (lf 119311374647496) (lf 3416479) (lf 352291)) (node (lf 12684992683) (lf 130307900154029) (lf 1335354) (lf 12684992683)) (node (lf 66524279119897) (lf 8389615723) (lf 14362894422) (lf 66524279119897))) (node (node (lf 927837190414786694) (lf 1941709) (lf 3457359) (lf 927837190414786694)) (node (lf 1876149) (lf 133606435250403) (lf 117657408552976) (lf 1876149)) (node (lf 96218677297294) (lf 62129856913457) (lf 1335416) (lf 96218677297294)) (node (lf 68723570810909) (lf 974911) (lf 13825212494) (lf 68723570810909)))) (node (node (node (lf 1105927) (lf 1630403) (lf 3178789) (lf 15704342624)) (node (lf 118207768879239) (lf 63227623530515) (lf 3457383) (lf 118207768879239)) (node (lf 3825541159) (lf 127558852591782) (lf 128653061865496) (lf 3825541159)) (node (lf 92484965266054652776169490) (lf 68727597867123) (lf 13087719478) (lf 92484965266054652776169490))) (node (node (lf 7305658333200028598407) (lf 98531217821732469624815622) (lf 3211569) (lf 15436054630)) (node (lf 1237135) (lf 14497276054) (lf 3391859) (lf 1237135)) (node (lf 58827831894059) (lf 109412288176132714901618730) (lf 1875996) (lf 58827831894059)) (node (lf 93696104730989123407757334) (lf 66528440393833) (lf 786490) (lf 93696104730989123407757334))) (node (node (lf 43433863553039) (lf 14564335817) (lf 3547567) (lf 43433863553039)) (node (lf 1400995) (lf 6510338127) (lf 3441023) (lf 1400995)) (node (lf 15906349229) (lf 7584211023) (lf 13825761358) (lf 15906349229)) (node (lf 12416639145) (lf 8255266875) (lf 15435874371) (lf 12416639145))) (node (node (lf 82209907429036952849072140) (lf 100949364644900102929432590) (lf 3424599) (lf 82209907429036952849072140)) (node (lf 56628003282983) (lf 827491) (lf 128652524994576) (lf 56628003282983)) (node (lf 62125695688721) (lf 13577312605488510992464) (lf 11677417518) (lf 62125695688721)) (node (lf 4228341815) (lf 14093861976347205419070) (lf 13825343566) (lf 4228341815)))) (node (node (node (lf 4764917767) (lf 1679555) (lf 3309861) (lf 1015904)) (node (lf 14429905047) (lf 7852433429) (lf 3457387) (lf 14429905047)) (node (lf 11879653543) (lf 66527500754985) (lf 10201563160) (lf 11879653543)) (node (lf 1482805) (lf 68727597867061) (lf 12214640694) (lf 1482805))) (node (node (lf 900812294115631238) (lf 118211393151111) (lf 3424567) (lf 15704490090)) (node (lf 53328528777241) (lf 66526963769431) (lf 3408249) (lf 53328528777241)) (node (lf 128654404575394) (lf 15839617194) (lf 16241279004) (lf 128654404575394)) (node (lf 101167352135846) (lf 66528306077785) (lf 15704342586) (lf 101167352135846))) (node (node (lf 113809185431687) (lf 58829040082955) (lf 3293509) (lf 113809185431687)) (node (lf 1384611) (lf 1585320401457250336) (lf 83572547584016) (lf 1384611)) (node (lf 91277957943850287122169870) (lf 7449960495) (lf 1335392) (lf 91277957943850287122169870)) (node (lf 94905178124558541550665770) (lf 1711436586065756220) (lf 917571) (lf 94905178124558541550665770))) (node (node (lf 7674638256168252850312) (lf 13893157006) (lf 3375457) (lf 7674638256168252850312)) (node (lf 88858040197222780681601030) (lf 1908965) (lf 9664692240) (lf 88858040197222780681601030)) (node (lf 11879702701) (lf 13577312604388730732592) (lf 117659421818926) (lf 11879702701)) (node (lf 1548465) (lf 3326211) (lf 14362083414) (lf 1548465)))) (node (node (node (lf 11208302727) (lf 1745101) (lf 3244331) (lf 1876080)) (node (lf 84628054252200188107210760) (lf 1761367) (lf 3342701) (lf 84628054252200188107210760)) (node (lf 12416589993) (lf 1049465172316979368) (lf 12214255644) (lf 12416589993)) (node (lf 7852171285) (lf 8121147479) (lf 12214730806) (lf 7852171285))) (node (node (lf 5033517067) (lf 8486430125394151096454) (lf 3211577) (lf 16241328242)) (node (lf 1319065) (lf 66526963769429) (lf 3187075) (lf 1319065)) (node (lf 7315267629) (lf 62129722712109) (lf 11678277678) (lf 7315267629)) (node (lf 1515577) (lf 13872496543863466033208) (lf 1015866) (lf 1515577))) (node (node (lf 11745222791) (lf 12249124497688531386380) (lf 3424585) (lf 11745222791)) (node (lf 1482921) (lf 63229100089443) (lf 100065222246416) (lf 1482921)) (node (lf 97318524477583) (lf 62129856946281) (lf 15704809578) (lf 97318524477583)) (node (lf 1548349) (lf 1007711) (lf 1597560) (lf 1548349))) (node (node (lf 29139004497941) (lf 62127843434513) (lf 3490145) (lf 29139004497941)) (node (lf 100617059360903) (lf 108203214782563847118798918) (lf 100065759117336) (lf 100617059360903)) (node (lf 11879702673) (lf 111830139851395719213367346) (lf 126455514972206) (lf 11879702673)) (node (lf 1515681) (lf 3482023) (lf 128657222615126) (lf 1515681))))) (node (node (node (node (lf 1335431) (lf 614467) (lf 3490065) (lf 827488)) (node (lf 10268893319) (lf 62128917192721) (lf 3342691) (lf 10268893319)) (node (lf 8486322021408760414342) (lf 127008828350631) (lf 10201333784) (lf 8486322021408760414342)) (node (lf 63225475784723) (lf 16376553650) (lf 11677958190) (lf 63225475784723))) (node (node (lf 11208417415) (lf 56630687948871) (lf 3457327) (lf 15435956326)) (node (lf 1319063) (lf 103367511432038939215151126) (lf 3482023) (lf 1319063)) (node (lf 1400875) (lf 109412288176133265261609034) (lf 14362001436) (lf 1400875)) (node (lf 34638441930803) (lf 7986798679) (lf 1597498) (lf 34638441930803))) (node (node (lf 1171471) (lf 14027399367) (lf 3522875) (lf 1171471)) (node (lf 417827) (lf 119311240331416) (lf 3359103) (lf 417827)) (node (lf 11611234445) (lf 130307430383788) (lf 1335363) (lf 11611234445)) (node (lf 66524279021593) (lf 8389615675) (lf 786499) (lf 66524279021593))) (node (node (lf 1187857) (lf 1695823) (lf 3490127) (lf 1187857)) (node (lf 1026919682631073954) (lf 8634112179769926238370) (lf 9664462864) (lf 1026919682631073954)) (node (lf 1450033) (lf 62129722695761) (lf 1015843) (lf 1450033)) (node (lf 68723570745373) (lf 909407) (lf 13825253454) (lf 68723570745373)))) (node (node (node (lf 1543626759) (lf 1859779) (lf 3195173) (lf 917600)) (node (lf 118209782161559) (lf 12470512450370236071954) (lf 3506535) (lf 118209782161559)) (node (lf 3825606697) (lf 127008761233574) (lf 10201464856) (lf 3825606697)) (node (lf 133602945179827) (lf 66528306159701) (lf 113261912113206) (lf 133602945179827))) (node (node (lf 1122313) (lf 118211393167559) (lf 3162419) (lf 15704391786)) (node (lf 10738647182) (lf 118761685827734) (lf 3424627) (lf 10738647182)) (node (lf 90067113590792198824411146) (lf 15839617250) (lf 15435874332) (lf 90067113590792198824411146)) (node (lf 93696104730988573316399126) (lf 66528440393785) (lf 827450) (lf 93696104730988573316399126))) (node (node (lf 43433863536651) (lf 15638077641) (lf 3178821) (lf 43433863536651)) (node (lf 1466531) (lf 6376054863) (lf 3473791) (lf 1466531)) (node (lf 1433647) (lf 7584210991) (lf 14362001443) (lf 1433647)) (node (lf 12416639129) (lf 68727732084845) (lf 15436636262) (lf 12416639129))) (node (node (lf 82209907429036952849072136) (lf 13960339654) (lf 3473751) (lf 82209907429036952849072136)) (node (lf 56628540153895) (lf 860261) (lf 9664593936) (lf 56628540153895)) (node (lf 62125695672337) (lf 13577312605488510992432) (lf 11677491246) (lf 62125695672337)) (node (lf 4228341807) (lf 3162371) (lf 133054732320846) (lf 4228341807)))) (node (node (node (lf 4765048839) (lf 1745091) (lf 3326245) (lf 15436914790)) (node (lf 118209782145159) (lf 1777877) (lf 3506539) (lf 118209782145159)) (node (lf 12416524455) (lf 66528037642313) (lf 286748) (lf 12416524455)) (node (lf 3825639475) (lf 134705476960436) (lf 15369420854) (lf 3825639475))) (node (node (lf 900812294652502150) (lf 127007486173319) (lf 3473719) (lf 16241279088)) (node (lf 53328528777233) (lf 53332287348761) (lf 3424633) (lf 53328528777233)) (node (lf 1417261) (lf 15772434602) (lf 983068) (lf 1417261)) (node (lf 101167352135830) (lf 66528306077753) (lf 917562) (lf 101167352135830))) (node (node (lf 11745239183) (lf 12175202411205714526218) (lf 3342661) (lf 11745239183)) (node (lf 1417379) (lf 12986944728738332016672) (lf 9663905808) (lf 1417379)) (node (lf 91277957943850287122137102) (lf 7449927759) (lf 1876131) (lf 91277957943850287122137102)) (node (lf 11585104751533025091634) (lf 1711436586065690684) (lf 1597552) (lf 11585104751533025091634))) (node (node (lf 3422740499) (lf 1712209) (lf 3408225) (lf 3422740499)) (node (lf 88859811120682653817520134) (lf 1941733) (lf 10200776728) (lf 88859811120682653817520134)) (node (lf 97318524526737) (lf 1990771) (lf 11677728814) (lf 97318524526737)) (node (lf 1548449) (lf 3350935) (lf 14362124374) (lf 1548449)))) (node (node (node (lf 13355786375) (lf 1026937276964864194) (lf 3375405) (lf 16242221170)) (node (lf 119309428072601) (lf 52232775721043) (lf 3285391) (lf 119309428072601)) (node (lf 15637815465) (lf 128108407095464) (lf 475164) (lf 15637815465)) (node (lf 12416622771) (lf 8121147447) (lf 133053121708086) (lf 12416622771))) (node (node (lf 15944059559947) (lf 8486466154191170060422) (lf 3359035) (lf 16241361010)) (node (lf 1319057) (lf 66526963769417) (lf 3219847) (lf 1319057)) (node (lf 7315234829) (lf 68727060930637) (lf 12214255651) (lf 7315234829)) (node (lf 66524279136309) (lf 13872496543862660726840) (lf 13825065027) (lf 66524279136309))) (node (node (lf 13892706439) (lf 1712333) (lf 3162443) (lf 13892706439)) (node (lf 1876137) (lf 106993846205060452603936802) (lf 9664151568) (lf 1876137)) (node (lf 96768768688294) (lf 62129856946257) (lf 917539) (lf 96768768688294)) (node (lf 68723570860085) (lf 1007679) (lf 1015875) (lf 68723570860085))) (node (node (lf 1237015) (lf 62128917192781) (lf 3514795) (lf 1237015)) (node (lf 127005875364007) (lf 108203214782563847118798886) (lf 10201022488) (lf 127005875364007)) (node (lf 11879653521) (lf 111830139851395719213236274) (lf 128654538260526) (lf 11879653521)) (node (lf 1450145) (lf 3514795) (lf 14362214486) (lf 1450145))))) (node (node (node (node (lf 1597575) (lf 680003) (lf 3522841) (lf 1876064)) (node (lf 12282175639) (lf 114912858316945) (lf 3359079) (lf 12282175639)) (node (lf 1384489) (lf 127558852821190) (lf 15369175064) (lf 1384489)) (node (lf 32439284424723) (lf 16309305522) (lf 12214288438) (lf 32439284424723))) (node (node (lf 13355901063) (lf 56630687883271) (lf 3506479) (lf 133056342933606)) (node (lf 1319055) (lf 103367511432038939215052822) (lf 3506545) (lf 1319055)) (node (lf 32438747504683) (lf 109412288176133265261609002) (lf 786460) (lf 32438747504683)) (node (lf 93696104730989123407855654) (lf 7986798647) (lf 13825065018) (lf 93696104730989123407855654))) (node (node (lf 25839664226315) (lf 14564270279) (lf 3277117) (lf 25839664226315)) (node (lf 811043) (lf 1736908) (lf 3383707) (lf 811043)) (node (lf 15906218155) (lf 7584211051) (lf 1597603) (lf 15906218155)) (node (lf 11511025036863824265240) (lf 8255332459) (lf 1597536) (lf 11511025036863824265240))) (node (node (lf 44531361898509) (lf 61028331806791) (lf 3342675) (lf 44531361898509)) (node (lf 1368103) (lf 8929260084949279064226) (lf 15369109520) (lf 1368103)) (node (lf 62125695688749) (lf 62129722695729) (lf 1335420) (lf 62125695688749)) (node (lf 11658617006051033448476) (lf 909375) (lf 126457662455886) (lf 11658617006051033448476)))) (node (node (node (lf 2617368583) (lf 11953940565911115726914) (lf 3227941) (lf 16241279072)) (node (lf 12282159239) (lf 5973385299) (lf 3359083) (lf 12282159239)) (node (lf 7046832169) (lf 1908841) (lf 133051108442136) (lf 7046832169)) (node (lf 100067639189666) (lf 66528306159669) (lf 117659958689846) (lf 100067639189666))) (node (node (lf 40133852274697) (lf 118210990497927) (lf 3359031) (lf 133056611369066)) (node (lf 1318945) (lf 14430027926) (lf 3252619) (lf 1318945)) (node (lf 129204361732267) (lf 129758144512170) (lf 15704342556) (lf 129204361732267)) (node (lf 101717107957927) (lf 66528440295513) (lf 1876026) (lf 101717107957927))) (node (node (lf 9731956871) (lf 14027399305) (lf 3195205) (lf 9731956871)) (node (lf 1859747) (lf 1585320401457315920) (lf 3506559) (lf 1859747)) (node (lf 26941189349415) (lf 7449960551) (lf 14362632278) (lf 26941189349415)) (node (lf 833265998702641304) (lf 1711436586065756268) (lf 15704342595) (lf 833265998702641304))) (node (node (lf 6493974569610265067656) (lf 13960339598) (lf 3490135) (lf 6493974569610265067656)) (node (lf 56628540203047) (lf 893029) (lf 133050571571216) (lf 56628540203047)) (node (lf 62125695639569) (lf 13577312605488510795824) (lf 13087653934) (lf 62125695639569)) (node (lf 4228309039) (lf 3187075) (lf 13825409102) (lf 4228309039)))) (node (node (node (lf 79187223900077411688054791) (lf 1679561) (lf 3211559) (lf 15705350250)) (node (lf 1253401) (lf 16443449557) (lf 3178861) (lf 1253401)) (node (lf 11342766217) (lf 66528037642281) (lf 1335324) (lf 11342766217)) (node (lf 4094107701) (lf 8121147507) (lf 126456051843126) (lf 4094107701))) (node (node (lf 900812294652559497) (lf 127008023044231) (lf 3506487) (lf 983152)) (node (lf 53328528744465) (lf 66526426882121) (lf 3449251) (lf 53328528744465)) (node (lf 3288703019) (lf 1941613) (lf 1015836) (lf 3288703019)) (node (lf 101167352037526) (lf 13872496543863466164312) (lf 16241279034) (lf 101167352037526))) (node (node (lf 13892722831) (lf 1679437) (lf 3211591) (lf 13892722831)) (node (lf 1482915) (lf 1585320401054597152) (lf 10939924496) (lf 1482915)) (node (lf 91277957943849737030778894) (lf 7449927727) (lf 15435874339) (lf 91277957943849737030778894)) (node (lf 11585104751533025091626) (lf 1007735) (lf 16241942642) (lf 11585104751533025091626))) (node (node (lf 5570224147) (lf 62128917192783) (lf 3440993) (lf 5570224147)) (node (lf 100617059377319) (lf 2007269) (lf 10939990040) (lf 100617059377319)) (node (lf 11879702697) (lf 64329148424243) (lf 11677769774) (lf 11879702697)) (node (lf 12416589985) (lf 3416479) (lf 15369683030) (lf 12416589985)))) (node (node (node (lf 10134610055) (lf 1630279) (lf 3359023) (lf 1876088)) (node (lf 7969822190145161576584) (lf 52232775720983) (lf 3375473) (lf 7969822190145161576584)) (node (lf 15637881001) (lf 1925227) (lf 548892) (lf 15637881001)) (node (lf 12685058227) (lf 7986896999) (lf 12214796342) (lf 12685058227))) (node (node (lf 24740957921293) (lf 1646665) (lf 3391803) (lf 1015928)) (node (lf 10805780625) (lf 53332287234073) (lf 3375485) (lf 10805780625)) (node (lf 90673421238059478307651596) (lf 68727060930605) (lf 12215148598) (lf 90673421238059478307651596)) (node (lf 66524279136297) (lf 13872496542763149099064) (lf 13826023502) (lf 66524279136297))) (node (node (lf 113811198697607) (lf 15906513101) (lf 3457357) (lf 113811198697607)) (node (lf 1482925) (lf 106994141352965631956762658) (lf 13087408144) (lf 1482925)) (node (lf 96768768688270) (lf 62129856946225) (lf 1335408) (lf 96768768688270)) (node (lf 68723570860077) (lf 974959) (lf 1597564) (lf 68723570860077))) (node (node (lf 47832447000599) (lf 62128917192777) (lf 3539297) (lf 47832447000599)) (node (lf 127005338427527) (lf 108203214782563847118569510) (lf 13087473688) (lf 127005338427527)) (node (lf 1466419) (lf 111830139851395168316571698) (lf 11677859886) (lf 1466419)) (node (lf 103366442483872) (lf 3547567) (lf 133055269191766) (lf 103366442483872))))) (node (node (node (node (lf 13020446854) (lf 811075) (lf 3522845) (lf 15435874400)) (node (lf 14429659287) (lf 114912656949392) (lf 3424615) (lf 14429659287)) (node (lf 3288670247) (lf 127558852821158) (lf 126454038577176) (lf 3288670247)) (node (lf 63225878470707) (lf 2007157) (lf 12214362166) (lf 63225878470707))) (node (node (lf 13356032135) (lf 98530627489893313900199942) (lf 3522863) (lf 15436021862)) (node (lf 10805764239) (lf 14497276102) (lf 3359091) (lf 10805764239)) (node (lf 32438747488267) (lf 109412288176133265261412394) (lf 827420) (lf 32438747488267)) (node (lf 93696104730989123407855638) (lf 7986667575) (lf 14362001466) (lf 93696104730989123407855638))) (node (node (lf 25839664226311) (lf 15638012103) (lf 3350935) (lf 25839664226311)) (node (lf 1368227) (lf 6510338135) (lf 3408255) (lf 1368227)) (node (lf 15906250925) (lf 7584211047) (lf 13825064995) (lf 15906250925)) (node (lf 12416639157) (lf 8255332411) (lf 1876163) (lf 12416639157))) (node (node (lf 44533509398537) (lf 100949364644900102929465414) (lf 3359063) (lf 44533509398537)) (node (lf 30239724216359) (lf 8929278099347788546210) (lf 126453501706256) (lf 30239724216359)) (node (lf 62125695688745) (lf 62129454063665) (lf 100067235512366) (lf 62125695688745)) (node (lf 12685050028) (lf 778303) (lf 128656685744206) (lf 12685050028)))) (node (node (node (lf 4764852231) (lf 1646787) (lf 3260709) (lf 983136)) (node (lf 14429642887) (lf 7852433491) (lf 3391851) (lf 14429642887)) (node (lf 7046766601) (lf 66528037642343) (lf 10201530392) (lf 7046766601)) (node (lf 133052988022946) (lf 68727597867093) (lf 12214599734) (lf 133052988022946))) (node (node (lf 900803498022609030) (lf 127008023109831) (lf 3408183) (lf 15704457322)) (node (lf 18143888220177) (lf 1777753) (lf 3375481) (lf 18143888220177)) (node (lf 95669055742114) (lf 129758144512170) (lf 917532) (lf 95669055742114)) (node (lf 101717107859607) (lf 66528440295481) (lf 15435874362) (lf 101717107859607))) (node (node (lf 96216999387271) (lf 15638143177) (lf 3227973) (lf 96216999387271)) (node (lf 10773348927599370633250) (lf 1585320401457315872) (lf 3539327) (lf 10773348927599370633250)) (node (lf 91277957943850287122169894) (lf 7449960527) (lf 786467) (lf 91277957943850287122169894)) (node (lf 34638710399027) (lf 14020088513050675347516) (lf 15705071722) (lf 34638710399027))) (node (node (lf 7674638256168252850316) (lf 114363102445710) (lf 3318163) (lf 7674638256168252850316)) (node (lf 56628003266567) (lf 1876195) (lf 9664659472) (lf 56628003266567)) (node (lf 11215841098488869093392) (lf 13577312605488242360368) (lf 113261375242286) (lf 11215841098488869093392)) (node (lf 1548473) (lf 3293443) (lf 13825441870) (lf 1548473)))) (node (node (node (lf 9597689991) (lf 1745097) (lf 3326247) (lf 917605)) (node (lf 31338296188951) (lf 2007253) (lf 3244397) (lf 31338296188951)) (node (lf 15637749927) (lf 128108541542600) (lf 11677319196) (lf 15637749927)) (node (lf 7852204085) (lf 8121147495) (lf 128655075131446) (lf 7852204085))) (node (node (lf 5033287691) (lf 7896134315035445444742) (lf 3522871) (lf 1015920)) (node (lf 10805780625) (lf 66526426882073) (lf 3506553) (lf 10805780625)) (node (lf 4094042157) (lf 68727060930667) (lf 11677319203) (lf 4094042157)) (node (lf 100617260679318) (lf 13872496543863466164280) (lf 983098) (lf 100617260679318))) (node (node (lf 113811198713999) (lf 7315497035) (lf 3342663) (lf 113811198713999)) (node (lf 1417385) (lf 1859683) (lf 95667175669776) (lf 1417385)) (node (lf 97318524510375) (lf 7449731119) (lf 15436374118) (lf 97318524510375)) (node (lf 11585104751532957909034) (lf 1007727) (lf 983107) (lf 11585104751532957909034))) (node (node (lf 15944596496403) (lf 53331750412305) (lf 3473761) (lf 15944596496403)) (node (lf 127005338443943) (lf 1892455) (lf 95667712540696) (lf 127005338443943)) (node (lf 97318524493969) (lf 111830139851395719213367378) (lf 15369355310) (lf 97318524493969)) (node (lf 1515697) (lf 3449251) (lf 126458199326806) (lf 1515697)))) (node (node (node (lf 11208351879) (lf 56630151028807) (lf 3408175) (lf 1876092)) (node (lf 1279055281669775380) (lf 52232641470487) (lf 3441009) (lf 1279055281669775380)) (node (lf 15637749897) (lf 59930565173291) (lf 1597468) (lf 15637749897)) (node (lf 16443154611) (lf 7986896983) (lf 12214829110) (lf 16443154611))) (node (node (lf 42333143965709) (lf 7047028807) (lf 3473723) (lf 42333143965709)) (node (lf 319523) (lf 66526963769369) (lf 3391869) (lf 319523)) (node (lf 11879686315) (lf 110016824881924623227781164) (lf 475171) (lf 11879686315)) (node (lf 66524279136281) (lf 8389615731) (lf 14362001475) (lf 66524279136281))) (node (node (lf 13892968591) (lf 14027432077) (lf 3359055) (lf 13892968591)) (node (lf 1876141) (lf 106994141370980030466244642) (lf 113259361976336) (lf 1876141)) (node (lf 96768768655502) (lf 62129856913489) (lf 16241680498) (lf 96768768655502)) (node (lf 68723570860061) (lf 974943) (lf 117661569302606) (lf 68723570860061))) (node (node (lf 47832446984211) (lf 53331750363153) (lf 3162467) (lf 47832446984211)) (node (lf 127005875298439) (lf 108203214782563297027211302) (lf 113259898847256) (lf 127005875298439)) (node (lf 32439284441139) (lf 16376553698) (lf 133052584837166) (lf 32439284441139)) (node (lf 1597507) (lf 3383707) (lf 14362280022) (lf 1597507))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18fe27181690ae5 0x19061a383490bc9 0x190e05f80c505f5 0x9b2322c2490435) (w 0xbe2121c2710486 0xd2c2bc4647872e 0xd542be46498c46 0x1212324c649068e)) (q (w 0xc3c307464b898a 0xafc283464d8c0e 0x182c15f850a8c9f 0xa1413646518c6a) (w 0x193c303428580ae 0x12d4259464f8c4e 0x12cc25a849e8ca7 0x195e17083048cab))) (q (q (w 0x11d220ec4c50839 0xb4c259c4b3096a 0xed232dc3b90cb3 0xfa232ec30f072e) (w 0x12ba32fc3ff0986 0x13142384661898a 0x199626284c28cc7 0xb4c333c3e908e2)) (q (w 0x19ae32584ae8cd3 0x139a21dc4c50875 0x1222336c6230506 0x1994257466f87f2) (w 0x10b2338c3e90ccb 0x45c18d46618cc2 0x19d6262849c8ce7 0x11ec20146778986)))) (q (q (q (w 0x19e6076814e8807 0xfa233dc41d0939 0x20c05544cd899a 0xa0c05a82d28cfb) (w 0x1a0602f815e8cff 0x17da341c0870551 0x188a342c3970732 0x17fa343c345069a)) (q (w 0x1a2634286270746 0x1a2e2c083990ae1 0x1a361cc83a70b39 0x1a342ff839b0b19) (w 0xe5c1cd85948d1f 0x16741d286268d23 0x4a40a846918d22 0x1a5607e83088d27))) (q (q (w 0xdfa215c4b90855 0x1a5e1548295852a 0xc0612383010631 0xc661c881db079d) (w 0x1a660b3831506d5 0x121234dc0190065 0x1a761b486758cea 0x11ca34fc0fb060d)) (q (w 0x2aa350c4bf0982 0x153400346a3810e 0x14f400346a58b82 0x1774003453d8b12) (w 0x11ec23c46a78aca 0x118625184608d53 0x1094231c47b08c5 0x1ab61fb84308d57))))) (q (q (q (q (w 0x1a21ec4c10879 0x1a2a8c5510b8a 0x114a2a0c5a30a82 0x1abe209820d07e6) (w 0xfa2358c22f04d5 0xfe421144c98992 0x154416386a48d67 0xb2416585f08d6b)) (q (w 0x1ae620e84bc8d6f 0x1aee2b882c70ae5 0x10b22a9c553000d 0xfec21a46bd898a) (w 0x11a625a8468886b 0x18f2233c4c508cd 0x132a35fc6010732 0xfa421186c18946))) (q (q (w 0x109a361c1530847 0xac42ce442787fa 0x11c2362c58f0b1a 0x130425f46c788ce) (w 0x17c41cc860e8d93 0xfec23c82d08d97 0x160c0b880e287f7 0xf42366c61f0aca)) (q (w 0x5d42c146cf877e 0x153407146cd8d9a 0x112c106454d8bea 0x187c2b280e28da3) (w 0x33c1f984128acb 0x16a416385a687e7 0x31c06581b68827 0x1b5610482ac8da7)))) (q (q (q (w 0x1b5e2c7839b0c1d 0x6ac0e9843d085d 0x1b6e35082d48db3 0x117a36ec2e10659) (w 0x9a4238845f898a 0x172c1a385d28dbf 0x1b8e07d83088dc3 0x1b96104820b0615)) (q (w 0x1a373c30f05f9 0x1a374c5390ada 0x1a369c6d50da6 0x18222a4c5bd0a92) (w 0xbd41bf46eb85b2 0xd0419742f585de 0x31c080432f825a 0xd341a3862a8203))) (q (q (w 0x12861fc84a08ddb 0x1bbe31583510af9 0x1bbc1a583450af5 0x15c415885808ddf) (w 0x15cc1a886088de3 0x5040a483308de7 0xbcc12e83428deb 0x85c10c82868def)) (q (w 0x1236262848c8df3 0x9ba32ac6550775 0x4a40ea46fb8466 0x3740e646fd83be) (w 0x9413840dd81ae 0x12ae25a84aa839b 0xb5237fc4c5094d 0x12bc1dd47018966)))))) (q (q (q (q (q (w 0x1c16139826e8e07 0x1a8a258c6c90961 0x12e41f547078172 0x1c2606780010812) (w 0x12a2385c2bf0771 0x19840d2470d8982 0xee414e81a68e1f 0xffc1fa84af085e)) (q (w 0xa761f384a70952 0xa6c0d386610771 0xf6414e837b053e 0x2e427f429b87ce) (w 0xa7e139826a853b 0xfae1f683eb0001 0xdea1f6c2bf05a9 0x19841dd437b8712))) (q (q (w 0x4fc09843f58352 0x183416485ea885f 0x163c164858a894f 0x183c16485ec8953) (w 0xff61fe84428e23 0x1c04221c1bf0e15 0x3b417f4701857e 0x33417782e48e17)) (q (w 0x74c21d84bc85cb 0x1c5602d80aa8e27 0x1c5e09183350659 0x183c0df80b90a05) (w 0xa6e1c4829a8e33 0x1c6e2f082c70bbd 0xb5438ec4b30775 0x1c8618783ba8e3f)))) (q (q (q (w 0xdba391c28306dd 0x5a40a746558caa 0x1c9e0c3837c8e4b 0x124235bc6b70e35) (w 0x130424744918946 0x15441648548891f 0x1ca61fe81d08e37 0x179233dc67b02a1)) (q (w 0xa72395c6070592 0x1c4438c81bf0592 0xa0c187871e853b 0x116e25c845a8e3f) (w 0x1a396c3890bdd 0x17c374472f8bb2 0x1642a4473180b6 0x1cce05587310ade))) (q (q (w 0x1c8233ec05b0cf9 0xcdc1e9473587be 0x8c01382ac8e6f 0x1cee19b836c8e73) (w 0x9b2243c4b5090d 0xc7c1b5473d80be 0xf4218fc14f05f6 0x8c415647138e26)) (q (w 0x1cd433582fa8e7f 0x1084244831e8e83 0xffc1fb83f9093a 0x6a421684310866) (w 0xf8c1ef81bf061e 0xcca18fc0ed07ce 0xfe60a783f78246 0xcdc0a886b907a5))))) (q (q (q (q (w 0xf9c1f183d90252 0x10b602f827087ff 0x10c627e84f5000d 0x10ce0bf81850e11) (w 0xab2068c0d1000d 0x1abc06744f58042 0x15bc165857089fb 0xb8e17782e28d5f)) (q (w 0x1ae62f382c90c11 0x1d0e2b782c90ae5 0x12923a2c28305a5 0xa5c1bf474788f6) (w 0x110e1cd84428e93 0xee23a5c30305c9 0xe24332c3e90cca 0x199c167474d872a))) (q (q (w 0xd1419b83228ccf 0x1b1c16943238782 0x3f400346c7854a 0xafc32c83ba8e9f) (w 0xab23a8c30f0cb3 0x2dc0554753845e 0x11e23abc0550eab 0x15413647478e8e)) (q (w 0x9d4141856f09ae 0x10d4236475984e6 0x1d6e13a8368886b 0x131a3aec4c707d1) (w 0xfa425fc4bf0982 0x832263c3cd0983 0x9c183445388a6 0x1b04244475f860a)))) (q (q (q (w 0x1924187864707d2 0x19ac1dd46c18afa 0x15f4324830f0c8e 0x1a74323466b8af2) (w 0x130c33182cc8d3b 0xda433a82f88987 0x198e1a9830f04ea 0xf4a236c47b08d9)) (q (w 0x133a25fc3e9097e 0xfa40eb867587fa 0x10de22484368ec3 0x1d8e1f481a7099e) (w 0xaa23b2c1df0a2d 0x9aa3b3c2a7004a 0x9c23b4c26d0042 0x1dae39f8231003a))) (q (q (w 0x144138821d0d39 0xc3c3b48273050e 0x15bc11186628d3b 0xe8c2b9857d0d3a) (w 0x77c0e94663866a 0x160432486628d3b 0xdfc2b882d70af2 0x86414982970ece)) (q (w 0x1d1c16646638dd2 0x1d223b7c3690edb 0xa9a331c66305c2 0x135a3a4c7670472) (w 0x1da411d477180aa 0x19c432e423b84d6 0x6cc01181008ce3 0x98410d47738362))))))) (q (q (q (q (q (q (w 0x198e2bb856d0cc6 0x112a33bc67707d1 0x112e106847f0972 0x8323bac30f0c8d) (w 0x8cc185444f889e 0xc14339830a8eef 0x1de63b580068ce7 0x15a23bdc56d0a72)) (q (w 0x2e4055477d83d2 0xab404582c28eff 0x11441064781854e 0x191c237821f08a3) (w 0xdfc06782d70822 0xe1c1c783910216 0x129432e83bb06de 0x11e423d84b70916))) (q (q (w 0xe5c3b782cd067a 0xabc23cc275061e 0x1dec2b787430e92 0x15d429b856b0ae6) (w 0x15b410d82550af2 0x1604324857d0aee 0xe140cf839288f7 0x1bc423c439386fe)) (q (w 0x8ec2b9856f0d5e 0x14dc2b5847b04b6 0x86c12a85790aea 0x19242be85770ada) (w 0xed223dc5830b02 0x130c1f444a58966 0x130e33a83e8896f 0x19c62be86490ce1)))) (q (q (q (w 0x19d62bc83970d81 0x19c62bc83970ce1 0xa1a357c33b0edd 0x8ec13886c180aa) (w 0x135c3ab84f68f07 0xa94141809700f6 0x11c423582cd059e 0x121424484c50946)) (q (w 0x19241cb866b0c8e 0x25e2bc857d061e 0x1dd2235c4c303a5 0x12162bc857d0c92) (w 0xc3c23c82750d5d 0x25c10e878288f3 0x14dc2b584790ade 0x15e410c856d0aea))) (q (q (w 0x15cc378837f05ae 0x15f423d85810ae2 0x11ec14b85830c92 0x25c1498748812f) (w 0x14e43bc856d08f6 0x1aea04bc0970ada 0x25e04b87430ef6 0xcaa14bc22f054d)) (q (w 0x198c04b847985c2 0xb9610582e4812f 0x1d2a23dc1150d35 0x33417144898412) (w 0x63e065818e85c7 0x8da173c0cd05cd 0x32409742378412 0x4c60648130825f))))) (q (q (q (q (w 0xc02081c0c70205 0x82411c430185e2 0x636065818c8473 0xc6a18bc2f1062d) (w 0xbcc1a1431b85e2 0x10be064842e8687 0x8a218cc3c30631 0x80c12942298402)) (q (w 0x30e061818884a7 0xcfa078c0bf01e1 0x814145418985da 0x306060812a8517) (w 0x89a05fc0bf01e5 0x31416e40f38402 0x89e06282da8257 0x1cba16dc0c505bd))) (q (q (w 0xe6414d42dd8ac2 0xb7e1e186fc8537 0x1b6219fc0c90e9d 0xb1c36344c383d2) (w 0x14e61cb871e898b 0x21f7c3ef0001 0x100400a400187e2 0xfc620480ce802b)) (q (w 0x33a200c40b019d 0x103c0674409881a 0x33e20880ce8817 0x83209ec41b0279) (w 0x1164120420d889a 0x96622e82588483 0xfa2206c4cf07d1 0x12d412043e98996)))) (q (q (q (w 0x96625182588483 0x101a202c4490809 0x112400a44078892 0x103e25c847e802b) (w 0x832200c4bb0801 0x12b4204420d8976 0x1046256844e8813 0xfba205c49b0815)) (q (w 0x11bc22843ef88de 0x105e22384168837 0x1a000c4470001 0x35400340c7818e) (w 0x336066800681ab 0x1a064c0c9000d 0x34c00340cb8196 0x111e2a1800681a7))) (q (q (w 0x1a224c557000d 0x1574003444d8abe 0x114628a8006889f 0x1a22cc559000d) (w 0xc071400789aa 0x38e2a280e28007 0x89a095c2070255 0x81c16d4227840e)) (q (w 0x4ae174812a85b7 0xb6a113c2e9044d 0x171c2a942db85d2 0x11be10582e288bb) (w 0xc02173c2ef05cd 0x82c0664301822e 0x7fe0ff8446819b 0x1122071c5c701c5)))))) (q (q (q (q (q (w 0x175422644478b96 0x11362e9844e8893 0x1162227c51f08a1 0x137400344518b9e) (w 0x11661a58698800f 0x1c0216fc1eb05bd 0xe5c3a8447f8736 0x128e00180ca8937)) (q (w 0xdb2256c76507a1 0x12441f444b58cee 0x15ec2be86ef0646 0x12ee07283088973) (w 0x15f43778337097d 0xcdc25a44bf8af6 0xc9401c8252896b 0x132e11a82ac84a7))) (q (q (w 0xd0a267c3350655 0x137619984d5828a 0x13405545158656 0x150e03d80aa8a3f) (w 0x13f619e833b09f9 0xda22a2c67706d1 0x3941834553866e 0x9d425b4557861a)) (q (w 0xfcc24c44b78692 0xdbc08583b68933 0xcdc1e64559862a 0x157e10e82a68abb) (w 0xf322b0c2e10725 0x22c15545c7871e 0xdc00580008117 0xa2c232826904ce)))) (q (q (q (w 0x2e15082a500ea 0x15f203ac0930995 0x1a841674267896e 0x85c04b428b87a2) (w 0xf32232c5770ac2 0xcdc1b485618752 0x128436484650af6 0x9d4166847708e6)) (q (w 0xe5c2bc83dd0afa 0x160413383950afe 0xabc34142678b06 0x1bc415f84f70b97) (w 0x1572133c58104ce 0xe1c1c0455d8712 0xc2c12383068b9f 0x191e11a82aa848f))) (q (q (w 0x99c2b483c30b05 0x198e0dc866484cf 0x15ca335c33b06d1 0xb5c2e7426784ce) (w 0xccc13084d48b9f 0x23c32342618656 0x19de04782aa89ab 0xf4a1fdc3fb0999)) (q (w 0x77c16886998d42 0x6d40cd818e8d37 0x23407f819b836e 0x1abe04986468d43) (w 0x1916149825b0c89 0xb6a2a9c2750aa5 0x103c1f8444b8896 0x8bc18246c785b6))))) (q (q (q (q (w 0x1bf63b486e88db3 0xbe2380c145025d 0xb4238fc5710abe 0x1dc2397c2830166) (w 0x1bf42b747498506 0x1d1c1b6474b84ce 0xed41ac83cc8e9f 0x1b2432983950712)) (q (w 0x11c423984750cbe 0xa5a3a8c395059a 0x1ac42bb856d0c8a 0x1bf2322c2670ade) (w 0xcac19981450dee 0x99c2b7864505ca 0xefc3a48750828b 0x99c2b7826d0afe))) (q (q (w 0x1d42322c5830afa 0x15f41398583077e 0x514378857f0c8a 0x1b3a0a2c5810ae6) (w 0x92c33946458712 0x8bc125c6d90d62 0x12cc16746b18aee 0x11c4377865e8967)) (q (w 0x1bc43a58273059a 0x15cc133856f0d62 0x15b41738581072a 0x15fc0a2857b078a) (w 0x4c22a80f28d63 0x9ec1c582fb041a 0x19d4338830f04fa 0x99c2b585750afa)))) (q (q (q (w 0xe5426484870af2 0xdac09a83248ceb 0x106c08480cf0672 0xe2c1c683bb05f6) (w 0x19c4187827d04f6 0x14dc2b585750afa 0x197c257849d05b2 0x1d7424784c9090e)) (q (w 0xf141ca8579069a 0xa7e14f82cc826b 0x197c23886750599 0x83422a4339872a) (w 0x15f4187871e841b 0xe5426484870af2 0xce614c8339055e 0xce437881350599))) (q (q (w 0xd3416c865f08e2 0x15ec1e286b10af2 0x16041ca8573028a 0x3ac17d41358afe) (w 0x12c41da40eb8622 0x1d441ad835f079a 0x25a0a2c3950712 0x11c414f422b8456)) (q (w 0x2442b3839b0cbe 0x1d4c2bd86ef0782 0x4d42b9822f08ca 0x99c2b785830b02) (w 0x4ac12984b8853f 0xe3c368840f08b6 0xb341e6827b04fa 0x1d7423884bd091e)))))))) (q (q (q (q (q (q (q (w 0x1bbc1e083370cbe 0xa7c34584650af6 0x99c2b5857505ee 0x16042c1857d06e6) (w 0xb12129c573026a 0x25e04b8215042e 0xf041bf83870ce1 0x15b404b857b05c6)) (q (w 0x94c09a85810b06 0x8ae11582a6812f 0x15e42b3822f0115 0x1bc2045c3970736) (w 0x99c2b782af052e 0xabc11586f084a7 0x4d404b82670ade 0x157c17e41358ae6))) (q (q (w 0xe4420d80cf020e 0xdac1e6827b026e 0x127425e848706d2 0xcdc32f84c9097e) (w 0x160c09a857b0782 0xaec29b856b0aea 0xafc27b808b0572 0x99c2b782af0de2)) (q (w 0x94c2bc830f0c92 0x16042be8573012e 0x25e10a823a8117 0xb4a09ac24504d5) (w 0x9c2115c3690e8e 0x93c33942538466 0x12941694267860a 0xa9e12e821a853f)))) (q (q (q (w 0xa0c3a2874706dd 0xce60be81b085c7 0xb3a1c5c3fd03a9 0x1db41b7438d8d32) (w 0xa0c3a7874488ab 0x11960c781b088b7 0x30a252c0b30515 0xddc1bc82890346)) (q (w 0xfc4241842b044e 0xbea061c4fd07e6 0x15405541a385ae 0xc9412880c086ef) (w 0x93c08d831a8183 0xe441c784fc84a3 0xc5418980c28857 0x19740f181e103be))) (q (q (w 0x15741e683b9076a 0xf841ed83890d9e 0x11cc36484710dfe 0xf42061c4750ca6) (w 0x11cc36483db0712 0xc540e183ba83c3 0xc4c1b741e387c2 0x19ca258c3e504fa)) (q (w 0x94c2ca44b985c2 0x12fe1a483470b16 0xcd419b83310b2d 0x157e1a484a106da) (w 0x5422b6c3c30b09 0xfa4359855f0246 0x5a42cc455f8692 0x1a342af85988b2b))))) (q (q (q (q (w 0x16122afc2cb0ada 0x157c2cf467183d6 0x163c13b85950ce2 0x1342c5856709b2) (w 0x14f4021805b00b2 0x19d604384f88abf 0x14f4345c01d09e9 0x9a22afc55f0b1a)) (q (w 0x8c064468d88be 0x16542b3815d02be 0x19d22c4c58902c6 0x16562ce86c5057e) (w 0x57a33ac2e10665 0x2c428c469982f2 0x1a642b3834b0cce 0x1a3c2cc856d058e))) (q (q (w 0x157c2cf858f0b2a 0x13e4047858d0046 0x165626c853d0106 0x157c34c86710acd) (w 0x136429e80230b2a 0x19c60ef83d28b2b 0x165405580bb09b1 0xc5427e45958abe)) (q (w 0x1dc27c46b18626 0x2ac06780b907de 0x1ac41b7858902da 0xec1488199097e) (w 0x28404f83d10276 0x146400481df0d36 0x14ec2c3853d0b0a 0x15b42ce855f0b22)))) (q (q (q (w 0x11dc250847d080e 0x167c16884730d92 0x5b62ca85990506 0x14f20ccc3450e75) (w 0x12a4163858d0ed6 0x163a0b6c58f02da 0x16540b685190166 0xa461e0873682db)) (q (w 0x57a09ac2490269 0x10bc0b04249809e 0x194c1da43ef82be 0x12fe2338702885f) (w 0x2d4169824108e9 0x194c32e402d805a 0xb343b784750796 0x90618783d907ae))) (q (q (w 0x137623c82e109b9 0xaaa27cc3b10799 0xf0c2d4453b8042 0xa0c36d82908abf) (w 0x16260c383788adb 0x48c2c8c42702a1 0x664094867a8b2b 0x16402f871a8b3b)) (q (w 0x19ee0fd815e8b3f 0x1c6c04780ab0e72 0x15422cfc59f0d6e 0x9421646c5811e) (w 0x1b6e06b81308d9f 0xe141bf819f0319 0x19ec013842c833f 0x2ac047871a8def)))))) (q (q (q (q (q (w 0x91411c46fd8d6e 0x91615682a90473 0x6d229cc2bf0a71 0x31c0b0471f81f6) (w 0x82421647378192 0x1b3c37b80aa8e77 0x167c02f873b0e6e 0x1b3e117842c8b3f)) (q (w 0x154237bc08f0155 0x16c37d47478466 0x1d2e021826c8e93 0x1bf435b868b0e35) (w 0xccc380832a8e9f 0x1d3c02d85508e03 0x9c401285508ea3 0x1d3e3a787510156))) (q (q (w 0xb1c2ef84f50e35 0x13d6054874f0592 0x1d46066819f0891 0x1c4a3abc22f0615) (w 0xb741c4818703be 0x1a9c3a88541089e 0x16c1ec83e70a7a 0x16c35a86d309ea)) (q (w 0x2ac054c0a909ea 0x1adc054827089eb 0x1d3c16386a5004a 0x77c35346b589ea) (w 0x15040c384c30e27 0x11241ec83df089e 0x8bc223838501da 0x24429e807b04e2)))) (q (q (q (w 0x1ba404780cb019a 0x82413844c3811e 0x1ad437e84c30e9f 0x2a6054859f09ea) (w 0xbfc16c833308a1 0x1c4c0e9843f0cde 0xf641ef83e307ce 0x111c0768187019a)) (q (w 0x1124156821d045e 0x324369853d033e 0x1ba422780cd0a82 0x63c0d9443f8daa) (w 0x66c08080d90226 0x2a405d863e8203 0x167c21f41138b3e 0x28c39f80a90146))) (q (q (w 0xcd4198443f8152 0x13d60df85388987 0x3ce100820d01e5 0x183a106c25b050d) (w 0x53a12dc113063e 0x61c0d2431f884e 0xbc436c86128a73 0xba438446b585de)) (q (w 0x8bc18446d9840e 0x93c08f80348dfb 0x8d432380290612 0x54c07280ed0e56) (w 0x138c02483e307ce 0x167c21f87430bc2 0xa411a872a806b 0x10fc3a180e501da))))) (q (q (q (q (w 0xcc435c411f8b3e 0x167c3a181230252 0x9e41b683350b52 0x178405480bb09c6) (w 0x75a323c11307c6 0xec08786470866 0x1ac1b7836d0276 0x10f4201849d00d2)) (q (w 0xd420f8425083a 0x2ec271804904f2 0xf8c1f381130172 0x1d0c05480ad07b2) (w 0x170c38d80090b3e 0x17842d4854f0c06 0xd6305843f0a4a 0x26c034c2930585))) (q (q (w 0x6d415682a9045a 0x12a4035c7390152 0xd621f871b006a 0x1ae21f806b0e35) (w 0x1c4414e870f0e69 0x61c05483df07ce 0x1cac15785a5094e 0xa0c16a409b887e)) (q (w 0x1aa405d84df021f 0x67c16b82ff0916 0xabc395811f0136 0xaa410e82350036) (w 0x2b41ef83e3055a 0x1ac25485e90152 0x10fc01a82c90e36 0x1ae0ef852e806b)))) (q (q (q (w 0xd601a80a30151 0xab415480210471 0x40400f819a8137 0x7c010830a8203) (w 0x4ee1c483b6823f 0x18ca0cdc0a50151 0x29401a41d78506 0x167c35d40358152)) (q (w 0x130c1b64239806a 0xcc42ca847c853b 0xa1c2ff825d07da 0xffc2fc826d0486) (w 0x2e4291850103be 0x2a405683e307ce 0x18c16380350d6e 0x1804141823902d2))) (q (q (w 0x18e16380350826 0xc2a143c08d0d49 0x29403142d5804a 0x2ec27040638152) (w 0xb1c01a80a900c6 0x17dc27a858c80c7 0x8cc01381b50bfe 0x28c352827103f2)) (q (w 0x2e405d850109c2 0x18c02186b7015a 0x18e01a80a9058e 0x18c29281df0c21) (w 0x1adc3a3827085ff 0x18c05480a5006a 0x1f411c825b0c0e 0x96e01a80630be2))))))) (q (q (q (q (q (q (w 0x1d0214dc1870535 0xb84303864d01da 0x8e41ef83e305ae 0x18c05487190c1e) (w 0x182414d860d04c2 0x183c38c82b704b6 0x2a405c85030c22 0x163c01a80630be2)) (q (w 0x1be4153425b80c6 0xd435b826d0486 0x66c03185c50c0a 0x48c09486090662) (w 0x18c05480bb0472 0x107c21e81d48337 0xf641f183e702a2 0x18c17f81130472))) (q (q (w 0x9c0da41138336 0x9c40fc80a30aa2 0x18c01a86b70152 0x18e089804304b6) (w 0x53c0e880e50671 0x32a054c42707fa 0x44e0da81b1011a 0x18e01a80630825)) (q (w 0xd42fd82c70c15 0x3b4303403580c6 0xec01e870880c7 0xf616c83788077) (w 0x163a0cdc2750455 0xd240cd406380c6 0x8ae394840c8337 0x112211cc17909d9)))) (q (q (q (w 0xa12dc61b0006 0x128a14dc17502e2 0x1502153c17502e2 0x150217fc5ad0006) (w 0x164055433983d2 0x14f21efc08307b3 0x7b43be43398672 0x324063815a87db)) (q (w 0xce21ffc0e30006 0x7e40b683ed07be 0x16406444038396 0x10ce25983b88827) (w 0xcc211bc247046d 0x2dc28f4147828e 0x10fe32582fa816f 0x122e13b82830bd1))) (q (q (w 0x129e07c805902bd 0x116a254c0910da5 0x12ce1f383e502d2 0x130e27d80b10a35) (w 0x13d629982bf09e5 0x126a29ec0910551 0x8b403445958506 0x24420182a9055a)) (q (w 0x2d42ca40698952 0xce602c8338845b 0x1a42cfc1e902d9 0x11e406085b08c8f) (w 0xf4c0f2803f04b2 0x106c09582550686 0x33c2228419081e 0x5ac205840907e2))))) (q (q (q (q (w 0xc4c2da86b108b6 0x78c1c88389071e 0x1b2432984430776 0x11dc2398475091a) (w 0xa0c33f85af08e2 0xafc2d985b90b2a 0xf9c1f283e107b6 0x16ac2d080dd0372)) (q (w 0x16dc20184fb0a7e 0x1a4323858503da 0xfcc241812a807f 0x2ac04785408183) (w 0x191c01f85a881bb 0xfc057851a807f 0xfe323840309f6 0x136c05d805301b9))) (q (q (w 0x191c2c283ed007e 0x14c003403f80d2 0x134369406980b2 0x1cb42f540dd8122) (w 0x7961c4862c83c7 0x966278838909d9 0xd0e1f383e10865 0x1b4038825f0081)) (q (w 0xafc05a845a80e3 0x74011815e84bf 0x10261cb865e87db 0xb42205c34b06dd) (w 0xc3c1b5441984ea 0x110e19b85448867 0x93e08e824f0635 0x54a222c1290649)))) (q (q (q (w 0xf0c1f445458d56 0x191e02b826c8b2b 0x57c0d8804f0195 0x1aae37885728cff) (w 0x1ade2db82b709f5 0x140a35cc0c70225 0x183a35dc2b1056e 0x1bc635d850f0566)) (q (w 0x14062f882bf0a01 0x177a37cc6f10bfe 0x1be2384c4ff0566 0x167c29ec2af0a7a) (w 0x37400f80608e1f 0x2ac0da86ab0e62 0x100c2b380b9010a 0x31c107803080c3))) (q (q (w 0x100c04e80ab00a6 0x6d407a80f90172 0x100c157816d010a 0x7ac0f4870f00c2) (w 0x46c08b815e80c3 0x31c39d854881eb 0xd1c20484ae822f 0xd4434944098cba)) (q (w 0xb9e10582e68acf 0x1402143c091050d 0xd243ad45018d76 0x2de04180b68d27) (w 0x66a075c39b01d5 0x31436c419b8592 0x11161e484448d57 0x15721c9c2f50725)))))) (q (q (q (q (q (w 0xf0c34d455d878a 0x13f617684fc8d37 0x10aa175c2eb0d61 0x9fc016442b85da) (w 0x9fe1a28442805b 0x512221c3510b39 0x7ac054414587c6 0x128e07184a28153)) (q (w 0x111220cc2c90831 0xd3c2a9444586a2 0x16761df874c8aa7 0xb2164c2c9096d) (w 0xf0413f402d857a 0xaf618782f884ff 0xbea17cc0230155 0xf6c1c644b785b2))) (q (q (w 0x4c078438d87ce 0x1840ef838c8027 0x7240e383fe871b 0xbf611182fc8d63) (w 0x1aee1f383db0515 0xc6a36cc0910489 0x104a123c307048e 0xc6e0af815b0dca)) (q (w 0x104e186821d0dc5 0x7f409081410945 0x2140538317005e 0x32c22e820f00a6) (w 0x6d40d8801d0316 0x12ba017c15b02be 0xeec13c82230d1a 0x1a418785490d4a)))) (q (q (q (w 0x1134223873b007e 0xf8402c80c905ba 0x10c03083e707ca 0x56c0af802f0372) (w 0x63a017c59f0636 0x1522090c59f038e 0xa1c152818f8446 0x119c09081b700f6)) (q (w 0xf8418783bb095e 0x6e42cf806107ce 0x17c22682dd088e 0xbc0af831b00b2) (w 0x67405381fc8243 0x4840da81b108ca 0xbe0af859f005e 0x88c18784bf0549))) (q (q (w 0x1b1a090c3e707c2 0x194c32e81e1032e 0x190c16e819d88ea 0x1841f283e105f6) (w 0x167c01780f901ca 0x111c238864b03b2 0xbc07d80f9066e 0x42c35382ed0b3e)) (q (w 0xf941b783690272 0x7f42cf802f01f2 0x18f20dbc4770942 0xf420f0c629061e) (w 0x78416e83db0766 0xbc07d80f9036e 0x1b242cf81fd03b2 0x13f41e941b788e6))))) (q (q (q (q (w 0xe3c1c885c90aaa 0xc5418981e1061e 0x6dc16e83bb0772 0x11cc23a86c90ca6) (w 0x3e403083e107b6 0x7f40ec802f01f6 0x1841f382cd0b3e 0xbc07c844d0aa2)) (q (w 0x8b421841b78b3e 0x1a4226844705ba 0x6bc2a883e70156 0x3ec0db81b90806) (w 0x1a6017859f01f2 0x15442268275022d 0x167c017806901f2 0x9e439e85e080d3))) (q (q (w 0x9cc03480bb09c6 0x6de39e84de835f 0x2ec0d782750506 0x122a0d7c27300d2) (w 0x6bc30584eb0e7a 0x6be03480bb04e6 0x167c01780f90899 0x3e439d80c6862f)) (q (w 0x1b9a18dc59f005e 0x1b62201c3e507c2 0x3e435280fb01f2 0x119618d802f0b3e) (w 0x12fe2cf80f905b9 0x11c4325818f0805 0x1841f382d3088e 0x167c07d80f901ca)))) (q (q (q (w 0x2b423284bf0aa2 0x6bc2cf802f01f2 0xbe034831b062e 0xcf4238819d087d) (w 0x77c1c682cf066e 0x1841f383e507c2 0x1d641664069861e 0xbc2be806107ce)) (q (w 0x1d941e9418f83d6 0xee418a83130856 0x11d436486530776 0xf841ed818f08e6) (w 0x15ac29b857d00c2 0x7ac01785730b02 0x6be0f5802f0b06 0x3c6110841501e1))) (q (q (w 0x10ac0348401005a 0x70c0e086bb067a 0x13dc26b81df071a 0x2b405c80bb0a2e) (w 0x14dc0f4806107ce 0x15cc2c1856b0aea 0x15f42c0830f035e 0xbea034c1eb005e)) (q (w 0x674200848501e2 0x1841f283e10856 0x15ac2ba853703d2 0x192c19e8581061e) (w 0x1b241e8819708e2 0x15f419b818f08e6 0x15e403481fd03b2 0x160c0dc857307b6))))))))) (q (q (q (q (q (q (q (q (w 0x3c60d781eb005e 0x42c17d84b10895 0xf441c780f10212 0x192c25086c90c8a) (w 0x63c238847708e6 0xf841ed833b066e 0x15cc2b5857507ca 0x15f42c0830f0b06)) (q (w 0x15e403481fd03b2 0x6bc0dc802f03d6 0x1a43ac876e80d3 0xf9c1f28579061e) (w 0x15cc2c0857d00c2 0x1ba2034c1eb005e 0x9cc13a856f0e92 0x87401640f18ae6))) (q (q (w 0x10e425c816f038a 0x10042bf823d0852 0x42c0cb83890856 0xcf42bd836f076a) (w 0xf941f0876f066e 0x15d429b857703d2 0x11dc25085810ad6 0x3c416684750ca6)) (q (w 0xf9c2c1857d00d2 0xbc0f581af0ae6 0xecc256402d80c2 0xb3423986c9005a) (w 0x160c2b9806901e2 0xbc2be8581035e 0x1840f583e707b6 0xde423c857e805b)))) (q (q (q (w 0x6541f8840f044e 0xcf41e8857b039e 0x14dc1f083db0332 0xcd417b81eb0aea) (w 0xb40b183e506da 0x1bfc0f583b30b06 0x128423986c908e2 0x1841f382cd08ee)) (q (w 0x10ac2c1402f862a 0xc54189802f0772 0x7ac2b5853707c2 0x12841b684750ca6) (w 0x1841f382cd08ee 0x1604016816307ca 0x15cc0f580f103d6 0xbe0f5857d03d6))) (q (q (w 0x58c1f280f106dd 0x1db401781eb005a 0x1841f3857d01e2 0xbe0f5857303d6) (w 0x1841f383e508a9 0xc3c2b9802d02c6 0x15f401785790b02 0x15cc2be875903d6)) (q (w 0x5e40db402f83d6 0x44c07c80c680d3 0x426046873681e3 0xb4141827500d1) (w 0x1522034c273005e 0x3c20b7c05900be 0x1cec08480ab03ea 0x138c13c816f0bc2))))) (q (q (q (q (w 0x1a4017802d0b3e 0x1a6017802d02f2 0x42627182790bc1 0x6c20b7c0250195) (w 0x10bc24f418f8316 0x18941878638832f 0x38c14d8736833b 0xdba0d7c17102ea)) (q (w 0x1841f283e1032e 0x65e034802d02c6 0x19520dbc29b088d 0x58c03083e507c2) (w 0xb720e0c069005a 0x71c0e2c61d0006 0xc2a08cc11902e2 0x4642cf41cf846e))) (q (q (w 0x3c208cc02f005a 0xcdc22d41e9800a 0x3c400282dc83d7 0x46601781190b3e) (w 0x1435282870da9 0x6d40ac80aa83eb 0x167c0fb815983f6 0x45a110c02f005a)) (q (w 0x167c017808d0446 0xf8424e8467054a 0x1841f3822100f6 0xbc07d808d088e) (w 0x1882030c2210b3e 0xc3c19a81990662 0x1841b7836d03c2 0x464034816307ca)))) (q (q (q (w 0xbc016815701f6 0x24404686a50b3e 0x1802030c59f0442 0x1a9a034c5fd0712) (w 0x88404684490712 0x62c08c81970b3e 0x4640e081b90362 0x3c208bc0610b3e)) (q (w 0x5d40b8811701c6 0x7040dc802d005e 0x111a071c59f0232 0xc3c2cf8221011a) (w 0x91a071c11901c6 0x5d403080e3019a 0xb42cf8221011a 0x1642264061805e))) (q (q (w 0x7a4030844c81c7 0x167c07181af038e 0x184016802f0c32 0xf8413b8658805b) (w 0xafc1a1402f87ce 0x38e14084fc80c3 0x187a08bc2ef0d61 0x46630e861b0712)) (q (w 0xb74353838904b5 0x33208cc1190006 0x18ca0cbc2ef0006 0x9aa0d7c6370712) (w 0xc3c1db41c18412 0x17602e825283d3 0x27c03b80790075 0xf9c397403b8142)))))) (q (q (q (q (q (w 0x7c00e81b480ef 0xefc260864480f3 0x2a050c395013f 0xad41da400b8446) (w 0xfd2110c4fd05d6 0x8de0df82b700fa 0x6c20d3c187034d 0xc218416f82de)) (q (w 0x65c1c2423d8a0a 0x3b42c542538392 0xd44310425b8bca 0xb42b4428186aa) (w 0x7b42c242878116 0xf142d842b5805a 0xafc3334317878e 0xc6e01a860d0a1a))) (q (q (w 0x1a198c0030aa1 0x1342003c44f0166 0x14e21a1c0b30162 0x1814198438d805a) (w 0x184c00184468663 0xc7e18f840c878b 0x7f21edc02d0b29 0xb423543e18372)) (q (w 0x16a41e1861087e3 0x6ae0c281aa87eb 0xe1c1f9833d079d 0xb5c16d83810906) (w 0x74e01681d28803 0x100e1ab83510bcd 0xe4a20ac3370889 0x1692214c20b0426)))) (q (q (q (w 0xd4c134442f805a 0x9e425a44398446 0x11560728246887f 0x197a232c02d0b4d) (w 0xbdc342846b806a 0x8ec10b8392890b 0xda434982730bbe 0x17c417b85c1061e)) (q (w 0x8ee0be8384842f 0x121424e82170bf5 0xb5c30083c108ca 0x85e16c85fd0642) (w 0x17e2190c32b0bf1 0x25c28a44858666 0x170413982750bbe 0xf0c2d340978bf6))) (q (q (w 0x1b1a256c601093f 0x4e4258c3890722 0xdaa25cc3d107a6 0x25c1b744bf899e) (w 0x17fc18785f905ae 0x1a241f484a10be2 0x17ec1a3803505ee 0x130613d866a812f)) (q (w 0xae415d83890895 0x12e2225c3bb076e 0x42c3ae86c90a96 0xfa425084c10896) (w 0xd1c01a84c90ca6 0x17ec18785f10c02 0x17cc17b86890bfe 0x106a267c0970b7e))))) (q (q (q (q (w 0x12c420482b90576 0x133c0ca8137019e 0x25c260844b0216 0xfa426484a10ca6) (w 0x1a242a585f30b7e 0x17ec187834705ee 0x18042f880350bfe 0x169a04bc465095a)) (q (w 0xc9e19384b18252 0x72c08381a50b19 0x4dc0be81fd019e 0x106c148838103b2) (w 0xae41c38391017a 0x16fc1dd83b70df2 0x9f42ff854b0be6 0x9fc14184e104f6))) (q (q (w 0xa460b185f1006a 0x191c2b88217064d 0xa0c24885df09c2 0x9fc1f4827304ea) (w 0xf0419b80350be2 0xd3417b86890c02 0x17ec2ff830f012e 0x177c32384e0812f)) (q (w 0xc9e13982178506 0x74204bc465012d 0xe142fe43f787ee 0x4be0978332899f) (w 0x153226bc0e507f1 0x5bc18544f78316 0x1a920b7c0fb0e3e 0x3ec185815f0042)))) (q (q (q (w 0x141604b85f705ae 0x14de1c483910181 0xdfe1c3837f00d1 0x56a29cc0fd0eed) (w 0x2fa2aac2470db6 0x360a78151001a 0x2fe1398275042d 0xd6c16841518332)) (q (w 0xd6e2ab814e842f 0x3ec12381750a09 0x155e04b85f705ae 0xdc6225827b06e1) (w 0x15be18380f5048d 0x15ba2a1c5430351 0xb5c04b85f700be 0x69411d85fc8ae7))) (q (q (w 0x39407d858d071a 0xd242ef86bd0ae6 0xf0c32f834b0ae2 0x17dc2fd80350c02) (w 0x133a11dc2d7012e 0x7741fb817d030e 0x16340de81bb07e6 0x120c11d857301f6)) (q (w 0x17e411385710bbe 0x197c1a2834b0692 0xb5c2a585f30876 0x17ec01a80970bee) (w 0x8ee30083c30bfe 0xcee1b8833b0895 0xd641b8c4f90599 0xd7e1a2833b06be))))))) (q (q (q (q (q (q (w 0x17f420081dd07e5 0x6941c6817d02fe 0xc3418a830701ca 0x152c113833b0906) (w 0x103421b85f705ae 0x127425784bd06be 0x17ec2ff823b08e2 0x16fc2f980970be2)) (q (w 0x133e01a86010786 0x12742ab858d02a2 0x18042fd85f10476 0x14dc19a84c682a3) (w 0x340918125065a 0x133c2418315082e 0x152c2fc82270676 0xd7c1ed86b305ae))) (q (q (w 0x11c424e84af097a 0x17c42ff83c30476 0x17ec2df85f3012e 0x5442b88601006a) (w 0x4a41ad836a824b 0x5442b88125066e 0x16fc1af83db0d66 0x25c2fb82d70be6)) (q (w 0x17fc2fd85f1006a 0x127423886010786 0x49611d84bd095e 0x177c1a585730ae1) (w 0xf4a0a8c5fb0692 0x7761e181dd067a 0xcee0de81bb07e5 0xd2c0a880fb0ae1)))) (q (q (q (w 0x5462fd80970bee 0xd6e183830d097d 0xcd418c845907e5 0x3940a78123065a) (w 0x1acc0b7857106b6 0xcec2c6815107b6 0x17e4113848303ba 0xb5c2e0854b0be6)) (q (w 0x180401a80970bee 0x12f424e85ff0bf6 0x54609281b90476 0xdac0eec3b3098d) (w 0x4940a88345066e 0xd41e1823b093a 0x169c2ff85fb0c02 0x48c0068570824b))) (q (q (w 0x41408d83330a0a 0x17dc16b8307048e 0x105c1cd868f07ba 0x4941ca812b0906) (w 0x15c20a8c0970bfe 0x54407280fb07f2 0xf7404b85f705ae 0xef20a8c1250d1e)) (q (w 0x9f420d82b9071e 0xf321afc40b0982 0xeb41d482cd06c6 0xd6c07d857106be) (w 0x1b2432986a9093a 0x107c2108425083a 0xb5c2f985bf02a2 0x18042f880350bee))))) (q (q (q (q (w 0x1a3c1ea83dd0bf6 0x4941ca812b0902 0x321afc0970bfe 0x14142d385710252) (w 0xc1c12381050236 0x1a3c1ee85f705ae 0x4ac24184170736 0x25c2ff8125072a)) (q (w 0x12c40a7400d8bf2 0x3407280fb0ae2 0x1a3c1ee80970bee 0xdaa006c5f9024a) (w 0x1074364849d0ac2 0x17e419b800d083e 0xf541ee85fb0c02 0x12fa006c5ff024a))) (q (q (w 0xd7c20e83af093a 0x4941ee800d02a2 0x362ff85fb05ae 0x17fc16b837f076d) (w 0x13841428514820b 0x41408583f302d6 0x8ec25784bd0632 0x15c42ef84830b4e)) (q (w 0xd2c1a485f9044e 0xf741a2835d06c2 0x25c16b854b0be6 0x342ff85fb0c02) (w 0x49611d85a6820b 0x74409181290909 0xe140be85a703b6 0x15c40b3816507e6)))) (q (q (q (w 0x17f409585050906 0x17cc1ea868f072a 0x180404b82d70a96 0x340b185ff0bf6) (w 0x112a092c1250876 0x13742fe41518982 0x106c2638255077e 0xd9c16682b90762)) (q (w 0x12040a8831306ca 0x17cc2df85f9044e 0x17c401a80970bee 0x342ff85fb0c02) (w 0x12bc24e8471020a 0xe1c2634151824a 0x6942fe817d0702 0x169c2aa80e5071a))) (q (q (w 0x58c04b85f705ae 0x17ec19b831d001a 0x5441e0840d086e 0x163401a81050c02) (w 0x1a41db416b8aae 0x17fc2fd86010522 0x59429b84c68477 0xc540b582558ae2)) (q (w 0xcdc20684370476 0x152c2f981510782 0x180401a809705ae 0x41400685ff0bf6) (w 0x54609284bd095e 0xfcc2d381db07a1 0x15c40b381650a6e 0xe5409585050906)))))) (q (q (q (q (q (w 0x17cc0a883d50d1e 0x17ec30080970a96 0x12f400681630bfe 0x10040344151824a) (w 0xfdc1e7817d030e 0x6ec19d8137067a 0x169c206858d07fa 0x152c2f984ad02de)) (q (w 0xd42fb82d70b82 0x4142ff85fb0c02 0x42c0dc8125097a 0x120c2fc800d02a2) (w 0x12e20b5c097044e 0xfcc0ca85a70786 0x120c0b5857102ca 0x25c2a585f3044e))) (q (q (w 0x12f42ff85fb0c02 0x340a8810b024a 0x9fc2a9832682d7 0xd430085fb0be2) (w 0xcdc0ee825502df 0x152c2f9816b0782 0x17ec3008035012e 0x49424e81050bfe)) (q (w 0x41600681510216 0xf3c19a83370641 0x15c40b283f3032a 0xeac09585050906) (w 0x4141ea868f072a 0x49425e81510216 0x17ec2ff800d02c6 0xb5c2a585f30c02)))) (q (q (q (w 0x32a006c465012e 0x47407a81b10042 0x1a7c07d830b048e 0x3d626b835a812f) (w 0x1234082c4150b4d 0x4761f182168217 0x9bc092c05709c1 0x1622095c2730506)) (q (w 0x18041e185fd00d2 0x17f20b5c5a702a3 0x17fc344839505c2 0x85e02886fa83b7) (w 0x1a92113c30304e1 0x4c17d423b81fa 0x1a92009c30f057a 0x57a027c15f009e))) (q (q (w 0x8ec027425580a6 0xa1607d867e809f 0xc92148c1d903f9 0x4ac2ef43158922) (w 0xdbc15e8275043a 0xd1c00684a10cde 0xd1c1f4812b861e 0xc862ff85f1006a)) (q (w 0x17e2193c3450969 0x1384141832704c2 0x18042f88035009e 0x13e25683210bee) (w 0xa0c19983270bf1 0x5e412384e102ae 0xc842fb804f02ea 0x18042f88035095a))))) (q (q (q (q (w 0x15c1138698809f 0xc8615c866282af 0x16340c084fd050a 0x17042a585bf02a2) (w 0x1d7438683790be2 0xefc2ff8069006a 0xc4c00685fd0c02 0x194c1b7836d0ab2)) (q (w 0x9d41f484c90942 0xd40ab85df0692 0xefc2ff80690be2 0x180402782e10bfa) (w 0x3f406641578b4e 0xc840d842858d02 0x5f40c084fd01f6 0x5441bc83130b1a))) (q (q (w 0x194c1b7836d0ab2 0x1d7426484a10e1a 0xa142ef834907d2 0x169c0ab84e10506) (w 0xb842fe8069077e 0xd4006854b0b7e 0x13c2ff86010be2 0xf0405f832682af)) (q (w 0x17c401a81570bf2 0x17406640bf8c02 0xb320abc3490bbe 0xdbc1b682eb0572) (w 0xfa426684a10d52 0xb842fe83bf02ae 0x180401a854b0b7e 0x1384141804f0bfe)))) (q (q (q (w 0x15340c885f102f2 0x13e05f817502e2 0x17e40c0c3c1064d 0x5e42708283009e) (w 0x18042f88035017e 0x4ac1ed85a6809f 0xd402785f7068e 0x13e2ff86010be2)) (q (w 0x9d414181250bbd 0xc94246849d0332 0x340ad815f0246 0x13dc0d840bf866e) (w 0x2fc0fb817502e2 0x25c2fe81db0bf2 0x1a3c344839501f6 0x170402783dd07aa))) (q (q (w 0x13e2ff86010be2 0x73a05fc5390d49 0x2fc11d856f023e 0x56c09686b0817f) (w 0x16340be80fb0362 0x1d74386815106f2 0xb842fe806902ae 0x17d42d383c3017e)) (q (w 0x17fc3008035001a 0x8a205fc04f02c6 0x9a4008800108ae 0x6a4039805f0bbe) (w 0x3ec021858d034a 0x48c0ad815d01ca 0xd9c0ee83130072 0x12440b78323064a)))))))) (q (q (q (q (q (q (q (w 0xfa421b84a108c2 0xd141e08337081a 0x152c2df80bf0bf2 0x17fc3008035001a) (w 0x4617b804f02c6 0x9d42a9841304d1 0x118c24e805f0bbe 0xcdc1928493091a)) (q (w 0x76c09180430bf2 0x3ec04b815b02be 0x441ee83d50d1e 0x17c401a800d0b82) (w 0x4602781630c02 0x19bc17d80e50d01 0x17fc187803507d2 0x17dc1a38689001a))) (q (q (w 0xe602781630022 0x114c0dd84170025 0x10241db82b909fa 0x177c349821f0856) (w 0xaf417d81070072 0x128433786530982 0x17cc2df83e90992 0x17c401a800d0a96)) (q (w 0x1a24027814b0c02 0x442fb830f068e 0x46300849f0bfe 0x1284206842701e9) (w 0x442b8834b07d2 0x14041dc4013806a 0xe60d881b90396 0xd43ae870d02d5)))) (q (q (q (w 0x17fc00885710696 0x10c113404f801a 0x163401c80e502a6 0x17f41bc817d009e) (w 0x1a4006875d0e1a 0x17fc264865305c2 0xd2c01a840d084e 0xa72039c0110ae2)) (q (w 0x48c03985df04ea 0x163401c80e5029e 0x1a41bc817d009e 0x3400982e10bfa) (w 0x103421385ff0be2 0x1d7438683e90942 0x15c41a584c90ca6 0x13f2009c0350022))) (q (q (w 0xed40c982b90576 0x131c01cc365076e 0xb842fe806906f2 0x194c009816704c2) (w 0x16fc3ae84c90e1a 0x17c401a800d0a96 0x15c41a585ff0c02 0x85426e40138022)) (q (w 0x180424f8012809f 0x3cc15c84088027 0x102c1b5827d0856 0x1a61a5830f0982) (w 0x1ce15c82bb01e5 0xc3c205827500d1 0x3cc13e82cc80d3 0x1ce0398409071e))))) (q (q (q (q (w 0x13f42d3819503a1 0x10241db80390572 0x1cc349821f0856 0x3bc0748069029a) (w 0x1aa426082bd05f6 0xff4250866f0ca6 0x10341f484c9099a 0x342a585f30b7e)) (q (w 0xd2c30085f1006a 0x17fc18780110ae2 0x180400985f7093e 0xfa424881048027) (w 0x180401a800d0782 0xe600885710696 0x4e01c80130bf1 0xcac097834109b9))) (q (q (w 0x17f4344801103b6 0xe62ff8013072a 0x130413e85c70835 0x1a625e849d06d2) (w 0x12f4034836706e1 0x123425e83cc80d3 0xea42d38337082a 0x15c41a5800d06d6)) (q (w 0x17fc00983d50022 0x180401c85f9066e 0x34085849c80e7 0xc6406740bf8c02) (w 0x123435484bd00d2 0xcdc1a584150926 0x116403985a702ca 0xe42fc8337017e)))) (q (q (q (w 0x442b8801307aa 0xd42f886010bfe 0x342a585f30b7e 0x1e407c815e801b) (w 0x119400685fa8023 0xcdc18a83da801b 0x1032009c3c3068a 0x9cc39e40398716)) (q (w 0x1ce14183fa80d3 0x9b205fc0350be2 0xf3a074c243041a 0x3be1e184450b9e) (w 0x8aa079c1df0949 0x3d601683510252 0x51a082c1690331 0xb40ea4107827e))) (q (q (w 0x6c41f680ca8217 0x17f2092c0fb0e3e 0x12640c4412b872a 0x14c41c48534825f) (w 0x1a1c3768620827f 0xe641cf8638828f 0x54e10e830882a3 0xb4415882770bd9)) (q (w 0x88c3854157859e 0xb3c15884ee82cb 0xd142f4415782ae 0x9d42754167869e) (w 0x17920b5c48b09be 0xfea0b7c35706aa 0x18d20c8c2830696 0xb4416782830562)))))) (q (q (q (q (q (w 0x1de06180768327 0xe941aa80ed0d85 0x65617a861a8187 0x73e1ab834b0bd1) (w 0x75607685450871 0x76e28c839b0a65 0x77632482e10ddd 0x83631b83c30b65)) (q (w 0x17fa08ac1150369 0x332095c1510256 0x2a10fc46f01fe 0xbf2005c45f08ce) (w 0xf04315422781da 0xe9c0b242298c6e 0x179c19b85e882cb 0xe001844c8457))) (q (q (w 0x16c208ac1150139 0xf042dc423b8786 0x5a426f42438792 0xad4143426d8bd2) (w 0xa76179832a850b 0xad61e383c30c75 0xad42dc83bf0b69 0xaf61418668856b)) (q (w 0x188a001c6190005 0xafc2f642eb8446 0xafc2db42f389fe 0x13bc15f84d085eb) (w 0xb3c16882f304ee 0x13cc05a84d285fb 0xafc31e43138686 0xbd427d43158a22)))) (q (q (q (w 0xbcc13a865085eb 0x18ba168c2cf05a2 0xc8627786350ada 0xc9629983990a45) (w 0x14820d6c1ad048d 0x14ba193c4ff0162 0xd0e28583418162 0x199a11dc2430475)) (q (w 0x7aa1adc23b0dde 0x8ec31841eb82d2 0x9121aec2430477 0xd7e0da82ad004e) (w 0x19a214ac2950725 0x128c129436184ea 0xc0c1564253838e 0xaaa1b8c1b506cf))) (q (q (w 0x864161437984ce 0x24e04980cc8433 0xb0e1ca83970c49 0x13ba1bfc39d0c71) (w 0x18ca1c5c4ed072a 0xde21cec6370b3a 0x18c21bcc22f0d6a 0x92a1d4c5b90252)) (q (w 0x92e17b822f0d6a 0x189a17bc2f706f1 0xc12161c2c306fe 0xe7431a42f185e2) (w 0x13ac12c865c860b 0x18d212cc4ef0cda 0x1c0a1bcc633072a 0xe76187837f8cbe))))) (q (q (q (q (w 0x16bc2d9822d09b5 0xe5c16443ab8b6e 0x6b60d68384875b 0x11521d7c3970ccd) (w 0x4a4009831f05ae 0x123c0be80ee8767 0x197c3ae80f5097a 0xef621486b881df)) (q (w 0x64631a819109dd 0xc3c14181690815 0x65c14e84a2879f 0xf20cbc7730316) (w 0xf56319862b035e 0xb8a0f2c33703c9 0x9cc3a543e382d2 0xfde19b84c687e7))) (q (q (w 0x199a1fcc0c90665 0x2fc2fd44018586 0xb0c20082b109c2 0x18841d185f8817f) (w 0x9ac10486b88817 0x11c418982fc84d7 0xcdc12f42fd8cbe 0x2a40cc806a84bf)) (q (w 0xacc2fd406b8252 0xa0c29744138a16 0xe8c2fd441789a6 0xe8c291441d8c46) (w 0x15b4270441f8a56 0x199c205841d0746 0x1086336841703be 0x107420f83370d35)))) (q (q (q (w 0x102e21086690816 0x18a431b83a30579 0x16ca15ec4f10c02 0x102c26d85b103d6) (w 0xd740a58649057a 0x1aa0f5c3130df2 0x134c296852f02d2 0x16dc0b4825e80d7)) (q (w 0x13ec26d85b10b66 0x134215ec5b904bf 0x1da1e7c2bf079e 0x16ac29f85b705ea) (w 0x18da205c02d0b42 0x1aa20ec4f107c6 0x1ae0a586ef082e 0xf4419081e507a5))) (q (q (w 0x1284364806b03be 0xb3c23e847708e6 0xad412f835b06f2 0x7960a586ef0626) (w 0x18dc14183950cd1 0x794278863d0c76 0x52c3778313056a 0x18bc250810483cb)) (q (w 0xe6423b84ef0c6a 0x41633482d30d7e 0x9021adc2e104c1 0x16cc2db85af0506) (w 0xf4633383c309b6 0x192431b81e10839 0x1cfc35c441d8296 0x53a1afc09106be))))))) (q (q (q (q (q (w 0x53e0b4845b0e2e 0x10741e8835f0d11 0xd6c32483130852 0xd7c37c441f8296) (w 0xd6e214835b083e 0x9cc0b5874904d5 0xd74189800d020a 0x1aa135c14b0dde)) (q (w 0x52c377825f0d3a 0x1ae1fe81b302fa 0x13c41d487250c6d 0x11dc21384a100d6) (w 0x3940b582d308fa 0x9ac04881b50ea6 0xd6c377835d0626 0xe4a035c53d0296))) (q (q (w 0x7ac23780910d2e 0x16ba035c35b00d6 0xf8c19a830f08f2 0xbd412f80b50966) (w 0x16e426d85b30b6e 0x1ac01683e509f6 0x6bc07984ea80d7 0xd2c31b85b30a5e)) (q (w 0x3ce15a81910cce 0x109c1c58371029d 0xb3c0da847d01ca 0xf741bc812b0122) (w 0xcd434d414f81e6 0xc0c117832b02d6 0x1be404881b50556 0xabc18a84f505ea)))) (q (q (q (w 0x53e189806b029e 0xb441c580490dbd 0x8740b582fd05e6 0x1be404882ab05ee) (w 0xb9c37781e5055e 0xad40a58313029e 0xf3c328414f80d6 0xc4c20081910c9e)) (q (w 0x192416183e90942 0x1ac15a814b029e 0x16cc205851a829f 0xb42dc84db0b6a) (w 0x31a035c06b029e 0x53e170824701fe 0x3fe35c80ff0225 0xef4089c08d0a3d))) (q (q (w 0x10220c8c06b0176 0xd2c04f41e58712 0x113435382dd005a 0x113c0ef84490a82) (w 0x27e09585410d4e 0x37606e80910155 0x199c1a182c9064d 0x44c06e809e83d7)) (q (w 0x1ae03580bb0322 0xb0404e81150061 0x1ae4369820f0426 0x2e404280ab00f2) (w 0x84c10882c48063 0xc405b86b9013b 0xb840d6406b80d6 0x6461d584fa822b))))) (q (q (q (w 0x97e0a586ef0579 0x1072135c1f900d5 0xc4c37c868907a2 0xc8215ec14b0c92) (w 0x105c35f839903be 0x97c01681050cce 0x6b408a81dd06ba 0x7240a586f9001a)) (q (w 0x41603581cb0626 0x41404880750da5 0x2ac34586d2820b 0xb415e81ad8122) (w 0x6e413581050322 0x94a082c06b0396 0x11740e4842901a6 0x97e05d811303bb))) (q (q (w 0x1b4037824d0065 0x1ac12f81048067 0x1a9c016859c80db 0x1be22482dd0a82) (w 0x16d42db838900c1 0x18601684fb0b72 0x1be4095831301e6 0x72c0dc86a10952)) (w 0x79c06d00d6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(1,98967590600816),(3,79173830582305),(5,37726326912757683173108895787504238529432460476450),(6,1753174),(8,828762948562706567),(9,309520677302469799986300674090),(10,130868802688602808906743815),(22,516155),(23,2454429082889389475370765016834065),(24,101167351931024),(25,435805674616520401644369838214),(26,95),(28,302093036956018487306001801258),(29,386577385510921004679042064118685341196294),(30,916112505662633731796509712434),(31,14429921343),(39,133606435250377),(46,127007485976711),(48,8928908732149325561888),(49,1035927976296177703),(52,13892968529),(53,828762943260442671),(54,1094475321275301935),(55,8928827674504939110456),(56,6494028621052332064904),(57,2474746159650988266176776199471121),(58,127008022913159),(59,1393961290683698279873004532226591023360614417),(60,101167351849095),(69,95663820357678),(73,124808999657623),(75,1040455771757142191),(77,1035946125620854927),(78,195),(79,1089988766561189935),(80,37783396492997436016934972),(84,71948197688348574202777934867376496682),(91,10268844167),(95,329431550825139467753366370452136585052192),(96,282281160255261575416230772770),(97,302088502893755003050719043598),(99,13020487814),(100,13020520582),(101,13020586118),(102,1859718),(103,14905419600110310195234),(104,13020504198),(105,13020536966),(106,13020602502),(110,118209782218897),(113,20771479616320842147974504603294384145),(116,13892714638),(117,108203325463027739284398121),(119,2709710703078051713360973004263434945238097967),(120,106664977424559),(121,8523219999956969177135),(122,302093036845338021764165681199),(127,127006613635255),(128,8929260060206710309007),(129,1035927981128999046),(131,15772033197),(132,927820695659610193),(133,1414197357230645290),(135,12987016787981636993041),(137,100616052547719),(138,8966176092741283799208),(139,8375655076012326510764),(140,1089970077414260853),(142,12987016795679628206112),(143,127008760782983),(144,2454451367623817491130021256298518),(146,8523269561548874842287),(149,16242098295),(151,2515296122368525333366585419956258),(152,15704883371),(154,14564319433),(157,113643639274794003626524728),(158,124523344187269095199424524),(159,133049028091932),(162,2535603294400293739227754827284542),(163,15705358447),(167,8966176092741887778984),(168,16241320023),(169,127558852329543),(171,106393072833217414673653792),(172,828762948629815446),(178,886398317388842358911785164847),(179,13825335403),(181,113259362132049),(182,1490998),(183,126457662529583),(192,309520677302469797786337919024),(196,13429788193594314162220),(198,12215287987),(199,1094475876803190950),(200,69518843086611264213303352),(201,12986944728738264514577),(202,1876082),(203,601709891970928209919810568360),(204,13577366650333239574576),(205,34156139369260888915304480),(206,1089997561312190569),(207,16309305526),(209,108207236208804011422048294),(211,767558491911644794567556259862),(213,767558489956276409755230191635),(214,14429905056),(215,133049028092016),(219,8486529193589360418918),(224,13960339651),(226,98967590600824),(230,113809588076679),(231,13825335343),(233,1414197357230645298),(234,149741357162420583207272396914399482601486),(235,1089933788496666641),(237,12214788124),(238,133603079413894),(240,126452159619177),(241,1089984367642452046),(242,2535603294400293739223356579446846),(244,113643491687329515422146616),(245,4178552749000778288233580015059006),(250,13087727702),(255,1097795),(262,1007728),(267,1040445877024596103),(268,119310770569368),(271,128658095661223),(272,34346682438567400797444304795534294061758384767010),(275,7261394825205866787606221721886767),(276,15704481904),(277,1053955570891857998),(278,299615645461932319828600889361),(283,299617156656055272673961623577),(284,1089968428347703312),(285,15704481898),(286,810742502202212376),(288,309522188754919247798866739280),(289,1007723),(290,1035946125620854918),(291,127008760987814),(292,792729752825897095),(293,127008761372879),(295,15638143161),(296,15638143153),(297,8966144542254990459048),(298,96768768655505),(300,931004058040843497374166425616),(301,8486430115490425069607),(304,1925346),(307,1040456873416532166),(309,824247249005166639),(310,927820693310414895),(319,309520677302469803284835729470),(320,128658296397871),(322,100067235840063),(323,11677712430),(325,309521886338924840862033084448),(328,101166882226237),(330,16309305561),(331,127008090284239),(333,1026919682966675591),(334,15772459234),(335,2454463750953809599534918059819040),(339,8412589094907325849775),(346,1982587),(350,569517101211083079201111654447),(353,16242229367),(356,36876591438807675395760190),(362,1040455769877831815),(365,194621209395299),(366,1097848),(367,11585118287070851620893),(369,2292184663456931943283922103959569),(370,16242229475),(371,16242262243),(373,1035889492785487943),(376,127008962789574),(377,927825092632322126),(378,83569393999930),(380,91819959500935),(383,98967590600762),(384,15637995687),(386,73144144652805217972633656),(393,83572548182049),(394,83571206004825),(395,15704481907),(396,14020088512500382261301),(397,4908719494732349139998267259994144),(399,2474746158743703448004168880832550),(401,13356005721448725102666),(402,14362271772),(403,927825092632231969),(407,1058470171004756141),(408,98967590600800),(412,100067303350335),(413,123617129618052973334986786),(415,1040438178295931047),(416,61579160985625),(417,83570400698401),(430,1917051),(431,1035946124815827127),(432,20273120539860895876520164922873069600),(435,1040456322922111126),(443,113810192122001),(445,916113412504594915006008148018),(447,2474753588802381284501911199268920),(454,93696104969681552993083430),(462,20273181399470014398405832097732739128),(470,302093943761104214360119173182),(471,2474753586384271359330423524540448),(473,21102303321723044034918681400608997306635204821039),(482,1035926881885814886),(490,7505090787056794178923759617761330),(492,96218006077575),(493,15643401989337689866299),(495,96218006102151),(496,103365905481785),(500,15643388478538807754814),(501,14351864145614343323654),(502,96768768532615),(503,128654605861006),(504,36876591425295225366994994),(505,13892198415),(506,1007712),(507,2535603293493636268004381280682046),(508,129207784456326),(509,302093036956032015698412159008),(510,3547451),(511,8412526042313250930856),(512,4908912613378071736364941145784352),(513,128656685785135),(514,3547417),(515,3547421),(516,302093943871829718097587798078),(518,15938536383718160580670),(519,3187043),(520,14647165200672710262850),(521,963853890657984601),(522,109412398870107956040917039),(523,79171347423260),(524,1585329197751590944),(525,14942313105852063088706),(529,11179276412701096263742),(531,3547439),(532,1990851),(533,2535600817311215543840439949131810),(534,13893157039),(535,13825065023),(536,10201645080),(537,111225640025578960065454128),(538,2810167),(539,3547447),(540,100949106390486919353589774),(541,3383611),(542,3416379),(543,170161456581009092627932758757332226539537),(545,2535581007247054731934273276076046),(546,13355929156955920621615),(547,15436136550),(548,16241442930),(550,1097840),(551,1097756),(552,15704572010),(553,15052993570294320398402),(556,13577348635934796931113),(561,3514703),(563,3383639),(564,3449175),(565,1860053724233056318),(566,3514711),(567,15705358563),(573,109962371203209),(575,36574286124860781162135577),(579,3449191),(580,133056142303399),(583,3416427),(584,3481963),(589,2454451367624149564049094705676313),(592,3481969),(593,1026919683100868776),(595,100617126535303),(597,3449203),(603,886400735683257500131486654502),(605,127558852591655),(608,111225787599531549473382477),(609,83569393745953),(610,292183168969494213759305252886),(611,309521886412797394347226808382),(612,15495814525949131341886),(613,127008022642823),(614,15790962431128484167742),(618,127008090284167),(634,83569393999900),(640,117657945710681),(650,15772434636),(655,87970997739655),(668,1040455772629491847),(669,972895727079514247),(672,1097786),(673,767571186629127131382606651430),(676,13825523790),(678,963869287847886934),(680,1097824),(686,14020088512500852465771),(687,8389615712),(690,98967590600828),(691,91277847263391892245962766),(695,1040455770481934478),(712,130870278536229392593797134),(718,309521584070634995852476137528),(741,14429659225),(799,783705507583754289),(800,126457662546031),(806,126451421356128),(807,126454038577241),(808,10201464921),(809,3449209),(811,1094503917638443206),(813,2454463750953551331603788172034080),(815,15237560108917197619262),(816,3088695),(818,2474753588802602672452393478111288),(819,302093036956032015698949029920),(820,2474746158743814272605791661309984),(822,1035907085978312785),(823,3481959),(824,14020088513050138075165),(825,1040456873416392902),(826,133606435250346),(827,118761685827719),(828,747749032988717620942231429162),(829,96218408820878),(830,113810192146567),(832,113811266068646),(833,14497276057),(835,15435948139),(836,15436791927),(837,14429577351),(839,14362787959),(840,15436529783),(842,1044962120431952007),(844,96218408689806),(845,309517654397566396361548759069),(848,133056410607751),(849,118208238657678),(851,1097852),(852,3514721),(853,29922832695026112912244742),(854,3449143),(855,1040450275608289415),(859,83568857112634),(860,106664977424518),(864,941366135265755279),(866,14429642848),(868,3416445),(869,14362271840),(870,98967925784622),(871,127008023109807),(872,14315123807345938333762),(873,118209782136966),(874,14430003350),(875,12214788192),(878,1094504467595583658),(880,15436636271),(882,15503745190),(883,886401642488316187993707167782),(885,1053905541636317280),(887,15704899695),(888,10201276503),(889,128654538301536),(890,15772131501),(891,118208238567559),(892,14362542169),(894,1044962121573064870),(896,15772434606),(898,113812742193233),(899,14429659278),(900,7896134288640320413774),(901,886400735498758529246915125295),(902,3416435),(906,113810192121991),(908,88517128953911),(910,13023946316472021352504),(912,113643491687327865483493432),(913,111225344864159682556985361),(915,916112505662629218849355423799),(918,927808051544481870),(921,87970997190702),(923,106664373108870),(925,13893132463),(926,13960339631),(927,118211392749703),(930,106389641527148872540094481),(935,13893132430),(937,127008023109782),(938,84122707042446),(939,1040455773166624934),(942,15348240573359454928958),(943,127558852821127),(944,302093036956018487305934618666),(945,2474746158743703448008567464280086),(947,14497276039),(954,108203325476542386793103430),(959,10268885134),(960,968390481540595895)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2253289,get4 s2253289 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2253289 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x40604881010155 0x4040c8802d0579 0x6e40a5826b01e6 0x1ae036806b0396) (w 0x18601684c300c1 0x1ac05d8113013d 0x1ac05d80dd00da 0x1b601681d080d7)) (q (w 0x6da04fc02d0acd 0xe841c640dd8c26 0x406165843881e7 0x592082c3a1034d) (w 0xf0c338411386a6 0x646016844282cb 0x8da017c0b5005d 0xf2407a41a78736))) (q (q (w 0x30e0f680c281eb 0x4ba0dbc353044d 0xb43b0412f85da 0x5161f2814483a3) (w 0x64a01cc02d0071 0xb42a04193858e 0x8de1a7843e844f 0x55a0eac35303a9)) (q (w 0xe5c1ea4157858e 0xee057803a849b 0x2a110c3990441 0xf9c142400b8596) (w 0x9ae1a3877484bf 0x10ca082c02d0209 0xe8c0db4285868e 0x5161eb8144836f)))) (q (q (q (w 0x75211bc3c1046d 0x8a412641d583da 0x2e1d1800a8453 0x188a046c08d0191) (w 0x962126c6350452 0xc3c17142598506 0x136c05a84fa857b 0x2ac03c86d28583)) (q (w 0xcdc30440798122 0xb40ef80a0858b 0x18441a5860d0b52 0x182c03585250c1e) (w 0x70c07140a180d6 0xdac1b78391071e 0x3ba071c3b50776 0xf0c01681df066e))) (q (q (w 0x9c2a841c38696 0x18241708657060e 0x38c186864d0386 0xf0c26484a10ca6) (w 0x2842d4802d07b6 0x52c305834b0c7e 0x170c05d84e30a4a 0x1b2c2a785030c1e)) (q (w 0x18442f880b90de2 0xd2c30541c380d6 0xb2e35b85a6858f 0x153401682b70cc9) (w 0xbfc11e8119038a 0x78208cc2b50256 0x462095c37f0b3a 0x193208cc1b90392))))) (q (q (q (q (w 0x140c07182a502a6 0x153c30785c30df2 0x12bc23480310d96 0xf6c32f84c90942) (w 0x16a42af807b005a 0x182c16384e3036a 0x46c08886cb0c22 0x7f4006816302f6)) (q (w 0xc60e1806b0392 0x116418c82e90181 0x402060c337082a 0x9e40c840e384f2) (w 0xecc14286068223 0xf0c016860f066e 0x46e30583db0942 0x7dc214814f032d))) (q (q (w 0x58c08d8609020e 0xb1c30885a90296 0x41e03586cb0142 0xc3c08a80c10c11) (w 0x1be4099837f0c9a 0x7f40dc81cb04a6 0x128424884bd020e 0xb41e183db0cbe)) (q (w 0x184430582c70b52 0x183c302854f0d96 0x2841b981c300d6 0x19341bf40318062) (w 0x3ba060c6890a02 0xf0419b85a9005a 0x1ac30881d90c12 0x36406b81e681df)))) (q (q (q (w 0x1bd40cb41078062 0x52c05481230cea 0x18441e1840d03b2 0x2a636585a9005a) (w 0x42c196814d0345 0x181c32681410292 0x10f40ec814b032e 0x1b2c2d4802d0eba)) (q (w 0x19bc1e18429029e 0x1b2c30885a907b6 0x3bc08380a90c16 0x7bc365860b058e) (w 0xc601880a100d6 0xeec0f083890339 0xa0c23a865b0ca6 0x3ec12340a18e8a))) (q (q (w 0x136c15e85a88153 0xb41f285b30b5e 0x169c15885a881df 0x3be01680ef020f) (w 0x190431183530bd1 0xdfc095819c822b 0x136c03b851a8237 0x16ac2d0853f0b52)) (q (w 0xb42dc85b50b66 0x4ae1a3800280ef 0x4ce1a3861307fd 0x51a08dc11b0609) (w 0x4cc001414184c2 0x4660e481cb0232 0x181a099c3470739 0x182a0a4c0ad0cce)))))) (q (q (q (q (q (w 0xefc31b414d8c7e 0x26e04d80aa829f 0x54e10482130f01 0x4420bdc4f50a49) (w 0x7d407f411182d2 0x109c04f40ff8532 0x160c03586108323 0x676157853a832f)) (q (w 0x16da0d1c34f0bc9 0x16ba077c02d01de 0x1b20e1c5b3068e 0xf1c306406d8246) (w 0xac430541e18b52 0x16da0f3c6350bf6 0xf243044107820e 0xfc03c41ef8b52))) (q (q (w 0x7e42e2835e807f 0x7d6143806b0062 0x6e4099819d0da5 0xe5c04880790156) (w 0x183c018860703ea 0x16a41e1802d0c16 0x1ae0cb828700d6 0xa1c01881f901fd)) (q (w 0x93c184406b80d6 0xc403581ac81ff 0x83c0a94031850e 0xc4c077840080d7) (w 0x51c15a80850df2 0x216018817902c6 0xb94042808d0665 0x2360ac8030810b)))) (q (q (q (w 0x113401682b103c9 0x17642ee85d5088e 0x23404280050b46 0x7ec03c800d056a) (w 0x13942508722810b 0x128c187834707b6 0x1b3406e81c50006 0x58c0a5818b05fe)) (q (w 0x2360ba817902e2 0x6c407c8429018d 0xc40428689011a 0x1da042c1fb00f2) (w 0x1de01685b7020e 0x52412c82610451 0xb9405682b10cd2 0x1324329875d0e1a))) (q (q (w 0x64c277408d8586 0x2b426686a9011a 0xd1c313408d8586 0x50404640dd8c6a) (w 0xb9415a800d00ee 0x3be00886b8811b 0x7f40be808d00d6 0x7f405d8031010a)) (q (w 0x2b405f406b810a 0x1dc17282b50282 0x13bc1a38072811b 0x1dc04686350c4e) (w 0x24416182b5015a 0x1ac0d9808503fa 0x1ae04281fd0176 0x1ac21480ef0061))))) (q (q (q (q (w 0x168c078406b810a 0xad415881e5005a 0x1754223844d0bb2 0x7c400880f10bba) (w 0x1ce006803100d6 0xc4039842901e1 0x1ae03581f300f2 0xcd419b832b0c11)) (q (w 0xb943068389079a 0xf0c016865f097a 0x182c1a386110b52 0x1ce3078607072e) (w 0x4407c818f0535 0x181401880730aa2 0x1b9435c401180d6 0x1a84008803101f6))) (q (q (w 0x49417782a70316 0x3ec37280970362 0x34a008c0110062 0xc408c806f0dc2) (w 0x1be40fb81c70372 0x440ee80110396 0x1434187813a80d7 0x193c18a8651095e)) (q (w 0xb0c08d865f057e 0x139c05a80a080df 0x1ce16181330a0e 0x1cc001832f0a29) (w 0xd1c328400385ca 0x4ac1e240738c9e 0xc02b815d025a 0x1bc0a3811500e6)))) (q (q (q (w 0x6e401882b5007e 0x72c0fc81f7038e 0xe03580110392 0xe00181dd0021) (w 0x13bc14180b507f5 0x440e5850f0c6a 0x18f42db83c3005a 0x5740a18032807f)) (q (w 0xb0c01f805300d7 0x7140fc81f70062 0x440e581c9038e 0xc31a8627068e) (w 0xfe13a81008007 0x129c00881dd0005 0xe00881f70062 0xb9c0af805903b9))) (q (q (w 0x3ec0ad8117025a 0xc400180a903ee 0x57a001c0110392 0x154407c83ed0a76) (w 0xd1c09980c1055e 0x6e40188607072e 0x182c00881cb03ee 0xb430883c30c1e)) (q (w 0x772037c0030b52 0x182400986cb00ea 0xb5c091812d05ce 0x1bc07d80a902b6) (w 0x184430585a90662 0x71c0fb81c90006 0x1d52001c0310022 0x1cec39b401180a6))))))) (q (q (q (q (q (q (w 0xac4154800c8063 0x32c1c2406f855e 0xe241454073819a 0x1de0d1862080eb) (w 0x1dc1a683530bcd 0x1e61e185ee80ef 0x9c4380823305c9 0x236177829c810b)) (q (w 0x99a018c05f0061 0x1984082409185e2 0x2860248110812f 0x13fa054c08f0a3d) (w 0x34412340bf856e 0x3341fc40c1818e 0x3be33e82dc8197 0x67a078c2310ced))) (q (q (w 0xe6c2cb40f98416 0x1b60be806c81f7 0x4460b383490c55 0x76010801d0555) (w 0x55207dc0fb0c5d 0xd407683a50846 0x59c08885e6822f 0xfdc1d8827e8223)) (q (w 0x46601a82750592 0x136208dc2c50c15 0x922092c4e701da 0x46c308412b81fa) (w 0x26e043809a825b 0x18e209dc1e30bd9 0xa820a0c39b0742 0xd41694143806a)))) (q (q (q (w 0x54e01a82ce8293 0xa920acc0350599 0xd4151415b806a 0x5d601a826882e3) (w 0x16720c5c0350ccd 0xd424d418f806a 0x65e01a87628327 0x10320cec0350cc9)) (q (w 0xd426441a3806a 0x6c601a875c835b 0xfa20d9c0350999 0xd40e841c5806a) (w 0x72601a869a838f 0x19a2045c0350115 0xd413f41cb806a 0x77601a829e83a3))) (q (q (w 0x8b20f1c0350cb5 0xd41fd41e5806a 0x7ce01a840883e3 0xa1a0fac035098d) (w 0xd41f841f7806a 0x7f601a823683f3 0x4a109c03507b5 0xd407a4013806a)) (q (w 0x60601a818081eb 0x30a114c035063d 0xd40ea40c3806a 0xe601a803883ab) (w 0x4ca116c035075d 0xd41bf4133806a 0x7ae01a81ea8463 0x1d2001c0350005))))) (q (q (q (q (w 0xd41454075806a 0xd601a8360846f 0x166a11ec46d02b5 0x11220a0c1410006) (w 0x1aa40ac4249809a 0x1122127c2b10366 0x14c4058850d0106 0x2cc12484ec84a7)) (q (w 0x94c05680ab0a62 0x94e01685b48493 0x71a124c2490c19 0x12ac0d641c78252) (w 0x98625081c484b3 0x99e08882e10229 0x54a134c4910389 0xd5433c427f8e3a))) (q (q (w 0xa1e0168584850b 0x6ca145c2b30291 0xd4c111823d847a 0xb41e3846a8533) (w 0xd61a480348537 0x7d214ec0590ded 0xca20fac3bf0712 0x6fc277426984d2)) (q (w 0xd1c0d9429f89a2 0x56c21a81048543 0x64a082c2b700fa 0x1bac30342a384ea) (w 0x5ac084860a854b 0xd7403b81b28213 0x16bc1e1862882d7 0x5d613c8174854f)))) (q (q (q (w 0x9438a80bb01d1 0x17c216802d0a82 0xaf603e815a8557 0xaac21742b38566) (w 0xaae01681ed0ad2 0xa1e1558003050d 0xdda0a8c1510479 0xac40a9423d8176)) (q (w 0xb0e15881488557 0xb161c2836708dd 0xa12163c0b708a1 0xd240ba428583da) (w 0xace1d382b282eb 0x1b9a017c02f050d 0xe541bd42cd868e 0x4860908286859f))) (q (q (w 0x45a099c3970265 0xe64127411786aa 0x7d61ca81f4849f 0x41214cc3a30531) (w 0x50418d4105837e 0x1ae06b806a85a3 0xb32005c3530015 0xefc16742cd872e)) (q (w 0x45e0f68116859f 0x1d2082c3950209 0x5cc0354075877e 0x4661a4811880d7) (w 0x5ce2e683c90b41 0xab615682350199 0x24626a82350121 0x672169c04909d5)))))) (q (q (q (q (q (w 0x18d2171c39b037e 0x6fc15142e9806a 0xbb607e83ee8547 0x71a0a1c2230285) (w 0xbac2f441c786a2 0x14441e184fa85d7 0x1e603c85a485df 0x13c2178c0b70195)) (q (w 0x14d217bc4db0786 0x3217ec51b0786 0xbfe15782b10ece 0x756024816903a9) (w 0x1462181c1290071 0x146a182c1bf0006 0xba43074307805a 0xc1427942e98bda))) (q (q (w 0x49c0258116860b 0x1fe03f81aa8097 0xa120d5c2b10395 0x4d410d42858252) (w 0x11b40b841358526 0x86e137852082e3 0x9d420b82170a41 0xf4a10bc52f04e6)) (q (w 0xae4164411d823a 0x3414a87668527 0xb5601182d4852b 0xc5608f80fd0add) (w 0x91c06c818d0709 0x3662278003004e 0x14b406c804f0ce5 0x14bc294830d03a2)))) (q (q (q (w 0x149410b853503b6 0x113c18a851703da 0x113c3af80030a32 0x11b417e82a0809f) (w 0xacc3bf84f281b3 0xa5429280030a32 0x14ac00181db01b2 0x9410e852f009e)) (q (w 0x145a0c6c44f0042 0x6340f680ab0cf6 0x113c01380250042 0x86a010c0030a32) (w 0x56a0c6c27304ea 0x9c4290822301b2 0x3206cc5330562 0xa403d80d9011e))) (q (q (w 0xc1c34580d98a5e 0x1494027852b0042 0x56e227800303b6 0x14bc2958347049d) (w 0x14bc29582410a66 0x14820e8c5330562 0x74413a841700a2 0xc1c06c815b0a46)) (q (w 0xc0ed852f089e 0x13c29585250a6a 0xc1c0e840d98042 0x63414a85250a6a) (w 0x13c01080d9003e 0x7e292852f089e 0xc2c18381d10529 0x6c00b8019031a))))) (q (q (q (q (w 0x14bc29a8525003e 0x1442694017889e 0x66428b827102d2 0x113c10b805d0466) (w 0xd14237846b093a 0x1a0200cc31d0782 0x11ac24e836f02c6 0x105c02b818c8037)) (q (w 0x39407685170036 0x121c13582fb043a 0xc28c82d7035a 0xbf4299830f068e) (w 0x6429682e10a56 0x7a200cc0170a42 0x114c215833d0676 0xaec260836901d6))) (q (q (w 0xa4c24e84af090e 0xbf423581ad075a 0x149c170852b061e 0xb5c299851d0a26) (w 0xd240018519002e 0x46200dc01904ea 0x6400d852d0782 0x6629a85250a66)) (q (w 0x1abc11a80ff0369 0x24c170844f043e 0xe5c0ed83250a56 0x5c29983070032) (w 0x66044844e802f 0x1ba00bc0170a5d 0xac427a800d0032 0x14ba00cc5250a66)))) (q (q (q (w 0x642998525028a 0x6e00b85310a6a 0x11c40ac836303e9 0xed41ca83bf08d6) (w 0xefc00d846b095e 0x14d409f852f0a4a 0x14c41ca8019060e 0xb7200bc533002e)) (q (w 0xab40cf4019811e 0xe9c00680190037 0x68434883a10282 0x68434840198736) (w 0x140c0d3860e803f 0x6fc0c940218b1e 0x6a410e84ba809f 0x14603e81bf0566))) (q (q (w 0xd5c037c24903e1 0x22612981410afe 0x224049c2750c65 0x1122044c60d056a) (w 0xa0c0f840d98cfa 0x3ae1a582530282 0x3ac27680bd01b1 0x183404485eb0492)) (q (w 0xb4415a857f0c66 0x18cc31c82b50696 0x2262bf82530492 0x2f61a4827503e1) (w 0x18ca06cc2b70579 0x77c29840eb8692 0x1aa425e811c81ff 0x42c01c84410876)))))))) (q (q (q (q (q (q (q (w 0x18340a080ff0786 0x8e207fc63b0c66 0x1ba085c08903ae 0x17aa037c2530282) (w 0x42049c06f0126 0x1440a8850d00f6 0x189411785fd0562 0x8741808633059a)) (q (w 0x15c0af826f01ca 0x121c23486ad0112 0x9cc0a08253035a 0x18e4001859b0216) (w 0x13b2008c09300de 0xad4037801103ae 0x10b424483328023 0x146044805f02c2))) (q (q (w 0x4402880eb0bd5 0x18b41a2863280a3 0x3fc091801100a2 0x4630685b50492) (w 0xdf2028c3990355 0xfac20881830512 0x6240978495092e 0x3c09c810d06ca)) (q (w 0x554114823f006e 0x19bc0d18427096e 0x95c0d8870d038a 0x3e1a882d904d2) (w 0x10c201bc1df03f1 0x140c05683130152 0x182c187802080af 0x8630780630c0e)))) (q (q (q (w 0x752037c07d0019 0x9841b7408984f2 0x12412d40938692 0xb4c2f44049824a) (w 0x3fe36e801081d7 0x42085c3810021 0xb84008410d8706 0x4961b982e6823b)) (q (w 0x42097c37305c9 0xdcc0d74139833e 0x1861b98060827f 0x9320a0c3730569) (w 0xdcc0f0414586e6 0x1ce039801082a3 0x42042c3730109 0xdcc09d40f981f2))) (q (q (w 0x55616280108277 0x4200dc01b0021 0x9440af401184ce 0x3f411a84d50612) (w 0xabc099415980b2 0x57c01383f50cee 0xb4307871903f6 0x182c001858f0b52)) (q (w 0x23c05581590c0e 0xd44045402780b2 0xc3c25b408b87ca 0xe8401a415b872a) (w 0x16cc2d485850b4a 0x5a60c381c682c3 0x43434783870339 0x626058818a8307))))) (q (q (q (q (w 0x9520c6c2150431 0x43207bc0f702ee 0xb042d4410d82fa 0x64e054855082ef) (w 0x66628d80b309b5 0x9d4005828f0285 0xe1c086400b88ce 0x4360ef823703a6)) (q (w 0x16942d981990179 0x10410a847a8287 0x57c035803300e2 0x9dc0a440338256) (w 0x136c14385a902ee 0x3f40144041805a 0x87404c85410056 0x1f40df84c5080a))) (q (q (w 0x136c27d827708fa 0x28c2d486f90082 0x2b405d80b9014a 0x16dc143800d073e) (w 0x1a542a04029805a 0xbc262830d043a 0xe7c26d817704ee 0x6fc03e86b7050e)) (q (w 0x16a42c285b709f6 0x3dc019402b805a 0xac017c17900a6 0xb42c28029001a) (w 0xae1ef85408053 0xc2c983a10329 0x15942ae861c8067 0x12f406d80e101be)))) (q (q (q (w 0xcc2d683450536 0x1852019c1950c32 0x1642019c033011a 0x5bc11481a30092) (w 0x12601986728083 0x572019c0330269 0x171419f406b814a 0x184416b801280e3)) (q (w 0x10c0ba821d0616 0x138c2f0807102be 0x640d984630176 0x182c1a280030b1e) (w 0x1c609185a9005a 0x6a403e86cf0019 0x1c402f815f01ca 0x6b435680b90a06))) (q (q (w 0xd14001858f0032 0x1c62d4802d0c16 0x6a41f6873f00dd 0x17c0af80e50206) (w 0x5f40aa800c80df 0x3cc0d283ed00fa 0xb407281030352 0x914006408d8032)) (q (w 0x10c02c80a701c6 0x1bc2f0808d02be 0x140c03580710c0e 0x118c05d84e30172) (w 0x640d686ad0366 0xd140f780030b1e 0x16a401686090c16 0x4c4035406f81ae)))))) (q (q (q (q (q (w 0x1642a8406b80de 0xfbc072854280df 0x182c1a281ad0d5a 0x18240f785a9005a) (w 0x1be03780030b1e 0x1cda038c0030dad 0x9e02f85c5004e 0x57c0b180690301)) (q (w 0x3403e81a901ca 0x7bc0d686ad004e 0x140c001858f0c22 0x17c038806f0172) (w 0x182c1a28263050e 0x58c0fe40278c12 0x182c2d4806b005a 0x1bc05d84e30c12))) (q (q (w 0x184401385e100e2 0xc38c858e804f 0xf7c2a84069804e 0x6fc281806900d7) (w 0x9c001858f0c1e 0x22c0948268804f 0x5cc103820303ee 0x1a62d0802d063a)) (q (w 0x81410383c70e4d 0x1c608e813880df 0x6b2046c02d0b41 0x8043854099890e) (w 0x28e2e8834b040e 0x176a052c39b0bad 0x1724051866f0426 0xd2c0d08139023a)))) (q (q (q (w 0x17342d085d10ad6 0x962034c0a500d2 0x1a4037c06f078e 0x15ac1a581ed014a) (w 0x176a034c5a10ba2 0x9ac2eb40a38786 0x1ba053c1ad090e 0x804053406f805a)) (q (w 0x17241a3802d040e 0x28e2d080a30ba2 0x1c2053c3c70b41 0x28c05381730342) (w 0x1a402e81fe814f 0x1bc2d040698146 0x174403485bb0692 0x1a60d080a300e2))) (q (q (w 0x71424883230bb5 0x29c03485cd068a 0x2342e882070406 0xc2c34069814a) (w 0x23c353406980d2 0x16bc15185b280df 0x16a42c284fb0b6e 0x322046c02d050e)) (q (w 0x47426583330daa 0x296001825e8147 0x29e00183390e0d 0x16a42db81bf00c1) (w 0x2942c280a709f6 0x97a030c003005a 0xb2c09085af0052 0x1f42db81bf0b66))))) (q (q (q (q (w 0x1614030800d09f6 0xbb2014c02d0006 0x97c01685410672 0xa405c802a80c3) (w 0xa6001802d04be 0xb408e83150a81 0x184001802904be 0x11bc09c40298006)) (q (w 0x3416581208057 0x13ec03d808f037e 0x16142d983df0156 0xb42db80290b5e) (w 0xc12f822700b2 0x2b405c808c805b 0xa60018029005a 0xa41d1809905f5))) (q (q (w 0x1660ef8074805b 0x6a2030c13f0c69 0xa40c540758052 0x266014818e811b) (w 0x11aa052c029032d 0xa416440a78052 0x36e01481a281af 0x6c206fc0290359)) (q (w 0xa40d940e18052 0x6034800081c7 0x1b42079c0690835 0x1a421540f780d2) (w 0x40e01481ca81fb 0xea090c02903e1 0xa40f9403b80d2 0x4d601481a68263)))) (q (q (q (w 0x6020a4c0690441 0xa411441558052 0x5ce014822c82df 0xeb2099c0290265) (w 0xa411841758052 0x60601481ea82ef 0x46201ac0290069 0xa412741198052)) (q (w 0x63e01482988317 0xba20b5c02902d5 0xa417141958052 0x1fe014807e832f) (w 0x3a05ec0290179 0x24a007c0690052 0xa401040938052 0x14601480508043))) (q (q (w 0x50a020c0290081 0xa40c441438052 0x58601481608313 0x2a014c0290305) (w 0xe9c03f400b80d2 0x1fe1cc80d880d3 0x5a206cc34502b5 0x5942d4415b8742)) (q (w 0x60e09686110a4a 0x294071837502e1 0x2960df807d032e 0x5c605c867d0d4d) (w 0x65e2f681bf09fd 0xc4a0ccc2f90061 0x8c065419d812a 0xd4c017852a833f))))))) (q (q (q (q (q (q (w 0x6740588095015a 0x8f40118030805f 0x6740178095064e 0xbe02986988047) (w 0x8e04a80230626 0x8c0fb834b0681 0x15241a4844c8047 0x67633e80068063)) (q (w 0x2b4275834909be 0x67429041a18626 0x684059852f0692 0x2120cec0ad0626) (w 0x77c227408580b6 0x27406441a18072 0x142c175807e813b 0x29401181e28193))) (q (q (w 0x53c30581bf027e 0x8e2cc86350a16 0x8c2d982650209 0x8e1d080950bd2) (w 0x4ec2d280970771 0x6fc1d080230692 0x634019402380fa 0xce12582970416)) (q (w 0x18204ac1590061 0x5da030c13b0692 0x25e277829f057e 0x2b418980a9089d) (w 0x182a02bc0570162 0x2862d486090142 0x1494057819309c5 0x15e02b8503015a)))) (q (q (q (w 0x36a052c1bf0265 0x18240f785a90322 0x1a8c34580728153 0x1a8a039c0870daa) (w 0x2b403940af8d16 0x4c41e2407380ae 0xb7422682470712 0x33435380c701a6)) (q (w 0x2bc04386d50282 0x21c36a80d10b96 0x2b402b8073015e 0x21c36a80af01aa) (w 0xd7202bc057015a 0x4dc1e940738146 0x3f4079836b019e 0x62a051c38f0982))) (q (q (w 0x6ec1da80a304fa 0x1b2424e84af037a 0xac407080a702ee 0x2c416385088147) (w 0x2be29680b309d2 0x18c41ae80590219 0x43c23e83fd0c5e 0xb1c27480af0c56)) (q (w 0x19f422840cf8a5a 0x2bc028862e81a3 0xb1c274862b0506 0x1a0c2fc40d386ba) (w 0x33e06782af01a6 0x2e406780d10221 0xafc31740cf8b62 0x1142068c0cf0a12))))) (q (q (q (q (w 0x4cc2f3862100ba 0x344057862b006a 0x142431781bf01f6 0xd740018597019e) (w 0xa043a98402806b 0xd4057808d03ee 0x1ec31782bf01f6 0xc2cb807d0bf2)) (q (w 0xaa068c0cf0a12 0x17e4068831700e6 0xc2cb807b00fa 0x1fa015c0cf0a12) (w 0x1bf418485f9043a 0x1d41dd80e5061a 0x11d421b84670ca6 0xa04201847d08e2))) (q (q (w 0xd40fb808d02a6 0xac1ae82bf037e 0x33c284862f01f6 0xae05780030b2e) (w 0x28a01ac27d0205 0xaac2f64073861e 0x4241407d8832 0x31c3ab400185b6)) (q (w 0xaac03e86348147 0x16dc1e1863c80fb 0x31e01381f6815f 0x28a067c3150195) (w 0x9c37940a3819a 0xd1402e844c81a3 0xd24305405d8116 0x2fc2f6408b8bc2)))) (q (q (q (w 0x7dc18a8030817f 0x122008c1cf0022 0x126105820f0412 0xa42069c3c90475) (w 0xac30440d58372 0x58c1f080748057 0x482079c28501da 0xabc04640fb84f6)) (q (w 0x6062800081fb 0x1d201ac2bb0069 0x48c072803901aa 0x37c356815d02be) (w 0x15c039800c8073 0x1c0203ac5b900e7 0x2fc39040c5825e 0x17a42f285ed032e))) (q (q (w 0x13ec05285b6817f 0x32a052c5af0b66 0x8f402a8271004a 0xe60bc803881ab) (w 0x15042db82ff0119 0x6fc01440e58b52 0x144431e806f0df2 0x71c16f817d02e2)) (q (w 0x39401c81f702b6 0x8f402a807b002e 0xac06d83fd0006 0x6641f7402981aa) (w 0x1c14145405580be 0x9404784fb001a 0x150433e871500b6 0x1c2a012c0e30d52)))))) (q (q (q (q (q (w 0x16c0e6400f801e 0x9202dc0cb0e2a 0x4e4015802582b6 0x1540fb800308de) (w 0x940fb406f80b6 0x23c051402580aa 0xac4077401b8036 0x6c006808d0df2)) (q (w 0x16c015806f004a 0xfcc1b6401b8006 0x1540fb814d013e 0x182c02d811b0056) (w 0x109c00d85a90c22 0xa4053849d01b6 0x9602d835c8037 0x16c014c0550ddd))) (q (q (w 0x5b401280190036 0x20c2a4401b8006 0x32a012c7330e12 0xabc00e406f853a) (w 0x7604780ab011a 0x32047c06f0e01 0x4bc047809f80fa 0xe840a080e30d52)) (q (w 0x32047c01b022a 0xf3428181490d06 0xabc0dd81bd037e 0xb3c09883b7051a) (w 0x61c307864d0712 0x153c308860b0c0e 0x12f4255808f0b52 0x50405380df095e)))) (q (q (q (w 0x23e1d0801b022a 0xb72051c2f502c1 0x40c02886f907be 0x1502028c02f0212) (w 0xd240f340d587b2 0x16ca012c1cf004a 0x3960a085a5017a 0x55a077c01d0195)) (q (w 0x13605580cb009a 0x38c35480ef013d 0x3be00d83a10282 0x2560e7809503ed) (w 0xf7c00b80590a21 0x940ca80230062 0x73c0fb81410742 0x3940778095001a))) (q (q (w 0x23c1d0801b0006 0x9601b85248047 0x54404581870c22 0x6c01180318b52) (w 0xac416e40238742 0x61c1d08024806f 0x3b406a81f6804b 0x16dc05180d9010e)) (q (w 0x21e00185af0b66 0x17942f6872d0079 0x21c0c381450832 0x12ac24380e30d52) (w 0xc5c1d0811101be 0x38c354809f0056 0x6c18b83a10222 0x3c222403d8046))))) (q (q (q (q (w 0x7dc0318129082a 0x182c0138607054a 0xc30185a90a9e 0x123c06f84870056) (w 0xf41d0831701c2 0x3e011801b0222 0x3c09280910181 0x38c354809f0046)) (q (w 0xc5c1d0801b0222 0x56c0fb400f8046 0xac00785a9004e 0x132007c023062e) (w 0x1bc0068051033e 0x7c07186a90036 0xae407d80f68047 0xb6c207803502e6))) (q (q (w 0x8c0fb80ed05f6 0x178c2f485ed061e 0xc74007801b0bca 0x8e00f80df090e) (w 0x1064226868b0ded 0x1f201ac0e30d52 0xf600f80e30d52 0x6c01e80350019)) (q (w 0x140a011c023003e 0x6dc03f81f700d6 0x53201ac00d0446 0x64c084809300de) (w 0x7c01a85e10c16 0x183c32685e10c0e 0x11b424380230c16 0x7c00d80e301be)))) (q (q (q (w 0xf2c2b1800a8047 0xb0c0cd81dd08e2 0xbbc04d800d0562 0xa9c13a830f0546) (w 0x6c03c80af041a 0xfd4011801f001e 0x74066400b8046 0x47c055401d8272)) (q (w 0xd6060802385aa 0x3c005803d823a 0x6c00881148017 0x1132005c00f0016) (w 0x460848275016e 0x8ac2f781650a41 0x72026c5a50bde 0x38c354809f06ba))) (q (q (w 0x6c08880030032 0x3e007800b06ba 0x44405384bd0099 0xff416f401d86ba) (w 0x341d380db0a4a 0x28427185a90326 0x9c2f0861103ee 0x6c088835d001e)) (q (w 0xc0b6800b0056 0x704360874e8017 0xcca007c211041e 0x6e002809d0416) (w 0x6842ee404d8016 0x7dc0948345000a 0x162e980190e76 0x1aa400284190b79))))))))) (q (q (q (q (q (q (w 0xac069834501c6 0x642e285d3009a 0x232002c00b0b46 0x97439e400b8df2) (w 0x136380832b0a2a 0x13409780330015 0x1405c83a10282 0x14602f80e88017)) (q (w 0x7dc1a580850899 0x1405d800b00a2 0x7dc1a580988017 0x14430787190df2) (w 0x1844026812f0066 0x2c05c860b0176 0x14e4226400b800a 0x4943778687068a))) (q (q (w 0x14619b81648067 0x16cc26d82830241 0x1a9c028844e80bf 0x29c25e80fd01e2) (w 0x62415780f080c7 0x18c285852f089a 0xa0c02884f080c7 0x142c209818880d7)) (q (w 0x18c090841700d6 0xcc05384bd00be 0x2c18b802b0742 0xce00280bb0172) (w 0x16a4013816903ed 0x2c01583170066 0x504090400b8742 0x2f432840338742)))) (q (q (q (w 0x6fc288406385e6 0x18c0ca81e300b2 0xcc1d08061002e 0x2e41d081410286) (w 0x2c00280bb0212 0x2e00583a10062 0x14ac299830503c9 0xbba018c4d309e6)) (q (w 0x48415380af009e 0x134418780968067 0x19b414182f709de 0x19440c440338066) (w 0x142c297820d009f 0x1405c80bb0066 0x2c00180710032 0x6fc1ac827e80b3))) (q (q (w 0x18a432785070392 0xea018c3470062 0x9fc23e8311080e 0x6fc0ef81530012) (w 0x18dc3288623089a 0x185c28584eb0a5e 0xc2004c0dd0ab6 0x70c00483470cda)) (q (w 0x33c0fb400981ba 0x42a018c11d0696 0xe1c07f83fd00da 0x54c23f833508fa) (w 0x194431a81df0392 0xc42d9850b0c6e 0xc600b811d07ae 0x3e4018804d0211))))) (q (q (q (q (w 0x2e405d8009023a 0x14001801900b2 0x1b1415440098016 0xfd409982af0df2) (w 0x183c05c860b0c0e 0x2400180710e32 0x14ba004c00b000a 0xd74019850b009e)) (q (w 0x140a380b90176 0x482005c0190012 0xc605384bd00d6 0xce0bd84170205) (w 0xcc018804f0a15 0xd7405c80bb00be 0x64004802b000a 0xc402e81108063))) (q (q (w 0x2e004802b0016 0x5fc0c2813d0d55 0x194023804501ce 0x5540b7801301ea) (w 0x4a40f780a70152 0x4b40ef80190b52 0x53427185250c22 0x9c06880bb03ee)) (q (w 0xac00585a90c16 0x4d2002c0050012 0xb340644009861e 0x4e16580a48017) (w 0x16dc2d2830f036d 0x32a00cc5b30b5e 0x64013c1f707be 0x37c243800d0026)))) (q (q (q (w 0x102009c115003e 0x8941368001024e 0xc3c16681b7005a 0x3b403480df090e) (w 0x6608a80db086e 0x403380810029 0x12c08981010186 0x17a417580eb09d6)) (q (w 0x621b80ed00d2 0x642f6808909dd 0x38c23180db0002 0x608a80df090e) (w 0x30200ac17903ed 0x14c0fb4019819a 0xb639b81f6803f 0x7da018c3df03ed))) (q (q (w 0x52c06240338256 0xbe01781f68077 0x7da020c05503ed 0x15c00640398072) (w 0x16dc03a85b2801b 0x341d3853f0b52 0x3c02d40458b56 0x1bc2007c005015a)) (q (w 0x1ec016818f0106 0x2b408080430156 0xbe40654047801a 0xbe017801f0036) (w 0xb7401b83c302e9 0x15442a4844d0a82 0xde00680b70d4e 0x2bc106800905dd)))))) (q (q (q (q (q (w 0x118c02380be8013 0xe9c05380e3095e 0xbda023c115001a 0x11c1fa82ef016a) (w 0x424056801b004e 0x1e404482f6804f 0xac406b4047841a 0xa9c31386230bca)) (q (w 0x1cc2f7404b8c0e 0x178c2f485ed0a8e 0x1362f0800d074e 0x88c159800b0a1d) (w 0x37c0268469090e 0x2408a800d074e 0xdc017802101da 0x1400680ad0006))) (q (q (w 0xec0004009801e 0xe9c02b80ad0026 0x9c00d831d001a 0xc0048027008e) (w 0x12c0078005001a 0x3c002800d074e 0x13ec04185408003 0x88c02182b30156)) (q (w 0x16a42d985a5007e 0x1ec01c40098b5e 0x1a005c01f0156 0x2c05683130062) (w 0x5ac231846d0012 0xac00683a70486 0x40208077018e 0x13ea003c005015a)))) (q (q (q (w 0x150428d867d0162 0x16ba004c0ad0b52 0x764079400b808a 0x10c055807b0606) (w 0x36c21b8427022e 0x5a007c12906a2 0x3c314862300a2 0x90c05384bd0016)) (q (w 0x4015800706a2 0x1400683a7015a 0x1e0c584ee8003 0xf2005c67d0031) (w 0x169406b800f8282 0x4e2d9804900b6 0x1692004c0090009 0xac1ae80090232))) (q (q (w 0x341d380ad0026 0x1402b81070002 0x16e42d985b70b52 0x4e0b885108013) (w 0x4c028800b0685 0x60c02480ad0162 0xa405384bd002e 0x2b402d802b06ba)) (q (w 0x124002800d074e 0x62005c0090002 0x12428884f1016e 0x6637c81808027) (w 0x641788109000d 0xcc00f802c800f 0x1c0e7819d002a 0xe9c02b80170166))))) (q (q (q (w 0x1542003c049001a 0x1844012811d0046 0xac05680070116 0x14056802b001e) (w 0x2c00480010092 0x2c40598012800f 0x440c5400f802e 0x5c02886350686)) (q (w 0x24000801d001e 0x59c05384bd063a 0x1400683a70016 0xd2007c0070486) (w 0x4b4063844505ae 0x90c070848f001e 0x2c003831d02ce 0x1400683a7015a))) (w 0x600480010092 0x800302d9 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h79 h95 h96 h101 h105 h109 h128
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u110 := (R (R (R u109 (R (R Z2323 u101 101) u105 105) 109) u111 111) u125 125)
  have u77 := (R (R (R u109 (R (R Z2328 u101 101) u105 105) 109) u111 111) u125 125)
  have u46 := (R u110 Z2329 110)
  have u13 := (R u77 Z618 77)
  have u78 := (R u109 (R u79 (R u77 Z648 77) 79) 109)
  have u73 := (R u109 (R u79 (R u77 Z657 77) 79) 109)
  have u69 := (R u109 (R u79 (R u77 Z659 77) 79) 109)
  have u93 := (R u109 (R u79 (R u77 Z660 77) 79) 109)
  have good : Claims4 f s2253289 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u34 (R u1 Z1663 1) 34),Z3349,(R Z4123 u126 126)⟩,⟨Z532,Z2030,Z3773,Z532⟩,⟨Z966,Z2630,Z3929,Z966⟩,⟨Z1242,(R (R Z2960 u123 123) u125 125),(R Z4032 u124 124),Z1242⟩⟩,⟨⟨(R u65 Z127 65),Z1756,Z3539,Z4153⟩,⟨(R (R Z695 u13 13) u46 46),Z2191,Z3829,(R (R Z695 u13 13) u46 46)⟩,⟨Z1021,Z2712,(R Z3949 u78 78),Z1021⟩,⟨Z1341,(R u63 Z3031 63),(R Z4051 u93 93),Z1341⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),Z1824,Z3595,(R (R (R Z298 u66 66) u69 69) u78 78)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2270 u112 112) u124 124),Z3875,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1107 82),Z2789,(R Z3986 u93 93),(R u82 Z1107 82)⟩,⟨Z1410,(R u63 Z3126 63),Z4082,Z1410⟩⟩,⟨⟨(R Z349 u69 69),(R u110 (R u98 Z1948 98) 110),Z3684,(R Z349 u69 69)⟩,⟨(R u82 Z914 82),Z2525,Z3907,(R u82 Z914 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2866,(R Z4014 u124 124),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1519,(R u63 Z3243 63),(R Z4105 u112 112),Z1519⟩⟩⟩,⟨⟨⟨Z88,(R u98 (R u65 Z1689 65) 98),Z3488,(R Z4136 u112 112)⟩,⟨Z547,Z2074,Z3789,Z547⟩,⟨(R u18 Z972 18),(R (R Z2645 u119 119) u123 123),Z3935,(R u18 Z972 18)⟩,⟨Z1256,Z2966,Z4037,Z1256⟩⟩,⟨⟨Z139,Z1770,Z3546,(R Z4157 u126 126)⟩,⟨(R u79 (R u77 Z761 77) 79),(R (R (R Z2219 u105 105) u111 111) u123 123),Z3835,(R u79 (R u77 Z761 77) 79)⟩,⟨Z1038,Z2726,(R Z3954 u78 78),Z1038⟩,⟨Z1366,Z3073,(R (R Z4056 u93 93) u112 112),Z1366⟩⟩,⟨⟨Z310,(R u98 Z1836 98),Z3620,Z310⟩,⟨(R u82 (R u65 Z862 65) 82),(R u63 Z2390 63),Z3883,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1120 82),(R u63 Z2814 63),Z3994,(R u82 Z1120 82)⟩,⟨(R u96 Z1425 96),(R u63 Z3139 63),Z4091,(R u96 Z1425 96)⟩⟩,⟨⟨Z377,Z1983,Z3719,Z377⟩,⟨Z924,(R u34 (R u18 Z2551 18) 34),Z3913,Z924⟩,⟨Z1192,(R Z2880 u64 64),(R Z4018 u93 93),Z1192⟩,⟨(R u63 Z1566 63),(R (R u63 Z3247 63) u64 64),(R Z4110 u120 120),(R u63 Z1566 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u98 Z1731 98),Z3495,(R (R Z4140 u112 112) u126 126)⟩,⟨(R u79 Z557 79),(R u34 Z2137 34),Z3806,(R u79 Z557 79)⟩,⟨(R u82 Z997 82),Z2656,(R Z3939 u126 126),(R u82 Z997 82)⟩,⟨Z1288,Z2978,Z4042,Z1288⟩⟩,⟨⟨(R Z190 u66 66),Z1790,Z3575,(R Z4161 u126 126)⟩,⟨Z790,Z2229,Z3859,Z790⟩,⟨(R (R Z1074 u69 69) u93 93),(R (R (R Z2750 u101 101) u119 119) u125 125),(R Z3958 u78 78),(R (R Z1074 u69 69) u93 93)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3085,(R Z4060 u93 93),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z333,Z1862,Z3639,Z333⟩,⟨(R u82 Z901 82),(R (R Z2459 u46 46) u64 64),Z3895,(R u82 Z901 82)⟩,⟨Z1153,(R u63 Z2821 63),(R Z4000 u112 112),Z1153⟩,⟨Z1469,(R (R Z3200 u46 46) u64 64),(R Z4095 u120 120),Z1469⟩⟩,⟨⟨Z404,(R (R (R Z2010 u101 101) u111 111) u119 119),Z3758,Z404⟩,⟨Z938,(R u98 (R u82 Z2583 82) 98),(R Z3917 u126 126),Z938⟩,⟨(R u96 Z1210 96),(R Z2885 u64 64),Z4023,(R u96 Z1210 96)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z3327,(R Z4115 u112 112),(R u128 (R u96 Z1647 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 Z1739 98),Z3521,(R Z4146 u120 120)⟩,⟨Z590,Z2170,Z3817,Z590⟩,⟨(R u82 Z1007 82),(R Z2697 u124 124),(R Z3944 u78 78),(R u82 Z1007 82)⟩,⟨(R u18 Z1308 18),(R u63 Z3024 63),(R Z4046 u120 120),(R u18 Z1308 18)⟩⟩,⟨⟨(R u1 Z213 1),Z1795,Z3582,(R Z4165 u124 124)⟩,⟨(R u96 (R u79 Z809 79) 96),Z2235,Z3866,(R u96 (R u79 Z809 79) 96)⟩,⟨(R u18 Z1089 18),Z2757,Z3982,(R u18 Z1089 18)⟩,⟨Z1394,(R Z3094 u64 64),(R (R Z4064 u93 93) u126 126),Z1394⟩⟩,⟨⟨(R u79 Z343 79),(R Z1929 u46 46),Z3654,(R u79 Z343 79)⟩,⟨(R u82 Z907 82),Z2499,Z3901,(R u82 Z907 82)⟩,⟨Z1161,Z2860,Z4008,Z1161⟩,⟨Z1500,(R u63 Z3239 63),(R Z4100 u124 124),Z1500⟩⟩,⟨⟨Z471,Z2021,Z3762,Z471⟩,⟨Z960,Z2615,Z3923,Z960⟩,⟨(R u96 Z1216 96),Z2934,Z4028,(R u96 Z1216 96)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z3335,Z4119,(R u128 (R u96 Z1651 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u34 (R u1 Z1666 1) 34),Z3397,(R Z4133 u112 112)⟩,⟨(R u79 Z543 79),Z2031,Z3774,(R u79 Z543 79)⟩,⟨Z967,Z2636,(R Z3931 u112 112),Z967⟩,⟨Z1245,(R (R (R Z2961 u105 105) u123 123) u125 125),(R Z4033 u126 126),Z1245⟩⟩,⟨⟨(R u65 Z128 65),Z1763,Z3540,(R Z4154 u120 120)⟩,⟨(R u79 (R u77 Z751 77) 79),Z2193,Z3830,(R u79 (R u77 Z751 77) 79)⟩,⟨Z1023,Z2721,(R Z3950 u78 78),Z1023⟩,⟨Z1342,(R u63 Z3035 63),(R Z4052 u93 93),Z1342⟩⟩,⟨⟨Z300,(R u98 Z1826 98),Z3596,Z300⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2275 u112 112) u124 124),Z3880,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1108 82),(R (R Z2805 u120 120) u126 126),Z3991,(R u82 Z1108 82)⟩,⟨Z1414,(R u63 Z3128 63),(R Z4085 u112 112),Z1414⟩⟩,⟨⟨Z353,Z1958,Z3686,Z353⟩,⟨(R u82 (R Z916 u66 66) 82),Z2537,(R Z3909 u112 112),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1182,Z2871,(R Z4015 u126 126),Z1182⟩,⟨Z1520,(R u63 Z3244 63),Z4106,Z1520⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 (R u65 Z1695 65) 98),Z3489,(R (R Z4137 u112 112) u120 120)⟩,⟨Z548,(R Z2089 u45 45),Z3791,Z548⟩,⟨(R u18 Z981 18),(R (R Z2646 u119 119) u123 123),(R Z3936 u120 120),(R u18 Z981 18)⟩,⟨Z1265,Z2968,Z4038,Z1265⟩⟩,⟨⟨Z141,Z1777,Z3553,(R Z4158 u120 120)⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R (R Z2221 u111 111) u123 123),Z3837,(R (R (R u79 Z775 79) u95 95) u111 111)⟩,⟨Z1044,(R (R (R Z2747 u101 101) u119 119) u125 125),(R Z3955 u78 78),Z1044⟩,⟨Z1367,Z3075,(R Z4057 u93 93),Z1367⟩⟩,⟨⟨Z316,(R u98 Z1837 98),Z3632,Z316⟩,⟨(R u82 (R u65 Z864 65) 82),(R u63 Z2399 63),Z3884,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1129,(R u63 Z2815 63),Z3995,Z1129⟩,⟨(R u96 Z1426 96),Z3182,Z4092,(R u96 Z1426 96)⟩⟩,⟨⟨Z378,(R (R (R Z2005 u101 101) u111 111) u119 119),Z3721,Z378⟩,⟨Z926,(R u34 (R u18 Z2557 18) 34),(R Z3914 u120 120),Z926⟩,⟨Z1198,(R Z2881 u64 64),Z4020,Z1198⟩,⟨(R u63 Z1568 63),Z3317,Z4111,(R u63 Z1568 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u98 Z1732 98),Z3496,Z4142⟩,⟨Z558,(R u110 (R u98 Z2154 98) 110),Z3808,Z558⟩,⟨(R u82 Z998 82),Z2664,(R Z3941 u78 78),(R u82 Z998 82)⟩,⟨(R u18 Z1290 18),(R (R Z3017 u124 124) u126 126),Z4043,(R u18 Z1290 18)⟩⟩,⟨⟨(R Z191 u66 66),Z1791,Z3577,(R Z4162 u120 120)⟩,⟨Z792,Z2230,Z3860,Z792⟩,⟨Z1076,(R (R (R Z2752 u101 101) u119 119) u125 125),(R (R Z3959 u78 78) u124 124),Z1076⟩,⟨(R (R Z1390 u95 95) u123 123),Z3086,(R (R Z4061 u93 93) u120 120),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u79 Z334 79),(R Z1874 u45 45),Z3641,(R u79 Z334 79)⟩,⟨(R u82 Z902 82),(R Z2460 u64 64),(R Z3896 u78 78),(R u82 Z902 82)⟩,⟨Z1154,(R u63 Z2823 63),Z4004,Z1154⟩,⟨(R Z1470 u13 13),(R (R Z3201 u46 46) u64 64),(R Z4096 u120 120),(R Z1470 u13 13)⟩⟩,⟨⟨(R u1 Z420 1),Z2011,Z3759,(R u1 Z420 1)⟩,⟨Z941,(R u98 (R u82 Z2586 82) 98),(R Z3918 u78 78),Z941⟩,⟨Z1211,Z2912,(R Z4025 u112 112),Z1211⟩,⟨(R u128 (R u96 Z1648 96) 128),Z3328,Z4116,(R u128 (R u96 Z1648 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u98 (R Z1745 u66 66) 98),Z3527,Z4148⟩,⟨Z610,Z2171,Z3823,Z610⟩,⟨(R u82 Z1009 82),(R (R Z2699 u120 120) u124 124),(R (R Z3945 u78 78) u93 93),(R u82 Z1009 82)⟩,⟨(R u82 Z1316 82),(R u63 Z3025 63),Z4047,(R u82 Z1316 82)⟩⟩,⟨⟨Z249,Z1796,Z3589,(R Z4166 u126 126)⟩,⟨(R u96 (R u79 Z811 79) 96),Z2240,Z3868,(R u96 (R u79 Z811 79) 96)⟩,⟨(R u18 Z1095 18),Z2767,Z3983,(R u18 Z1095 18)⟩,⟨Z1398,(R Z3096 u64 64),Z4079,Z1398⟩⟩,⟨⟨(R u79 Z344 79),(R u110 (R u98 Z1942 98) 110),Z3661,(R u79 Z344 79)⟩,⟨(R u82 Z909 82),Z2511,(R Z3902 u93 93),(R u82 Z909 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2862,(R Z4009 u120 120),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1507,(R u63 Z3240 63),(R Z4101 u126 126),Z1507⟩⟩,⟨⟨Z512,Z2025,Z3763,Z512⟩,⟨Z961,Z2616,(R Z3924 u93 93),Z961⟩,⟨(R u96 Z1225 96),Z2935,Z4029,(R u96 Z1225 96)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z3337,(R Z4120 u120 120),(R u128 (R u96 Z1652 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u34 (R u1 Z1668 1) 34),Z3439,(R Z4134 u112 112)⟩,⟨(R u79 Z544 79),Z2041,Z3784,(R u79 Z544 79)⟩,⟨Z970,(R (R Z2641 u119 119) u123 123),Z3933,Z970⟩,⟨Z1247,(R (R (R Z2964 u105 105) u123 123) u125 125),(R Z4034 u93 93),Z1247⟩⟩,⟨⟨(R u65 Z129 65),Z1766,Z3542,Z4155⟩,⟨(R u79 (R u77 Z752 77) 79),Z2195,Z3831,(R u79 (R u77 Z752 77) 79)⟩,⟨Z1025,Z2722,(R (R Z3952 u78 78) u112 112),Z1025⟩,⟨Z1363,(R u63 Z3036 63),(R Z4053 u93 93),Z1363⟩⟩,⟨⟨Z303,(R u98 Z1827 98),Z3602,Z303⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R u110 (R Z2381 u78 78) 110) u112 112) u126 126),Z3881,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1109 82),(R u63 Z2808 63),Z3992,(R u82 Z1109 82)⟩,⟨(R Z1415 u32 32),(R u63 Z3135 63),(R Z4086 u112 112),(R Z1415 u32 32)⟩⟩,⟨⟨Z357,Z1964,Z3706,Z357⟩,⟨Z917,Z2538,Z3911,Z917⟩,⟨Z1186,Z2872,(R Z4016 u126 126),Z1186⟩,⟨(R Z1521 u32 32),(R u63 Z3245 63),Z4108,(R Z1521 u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u34 (R Z1729 u2 2) 34),Z3491,(R Z4138 u112 112)⟩,⟨(R u79 Z555 79),(R u34 Z2119 34),Z3801,(R u79 Z555 79)⟩,⟨(R u18 Z983 18),Z2647,Z3937,(R u18 Z983 18)⟩,⟨(R (R Z1282 u73 73) u93 93),Z2969,Z4039,(R (R Z1282 u73 73) u93 93)⟩⟩,⟨⟨Z159,Z1781,Z3572,Z4159⟩,⟨Z777,(R (R (R Z2222 u105 105) u111 111) u123 123),Z3854,Z777⟩,⟨Z1053,(R (R Z2748 u119 119) u125 125),(R Z3956 u78 78),Z1053⟩,⟨Z1369,Z3079,(R Z4058 u93 93),Z1369⟩⟩,⟨⟨(R u79 Z331 79),(R u98 Z1838 98),Z3633,(R u79 Z331 79)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2456 u46 46) u64 64),Z3885,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1130,(R u63 Z2817 63),Z3996,Z1130⟩,⟨(R Z1444 u124 124),(R (R Z3198 u46 46) u64 64),Z4093,(R Z1444 u124 124)⟩⟩,⟨⟨Z400,(R (R (R Z2008 u101 101) u111 111) u119 119),Z3722,Z400⟩,⟨Z935,(R u34 (R u18 Z2560 18) 34),Z3915,Z935⟩,⟨Z1201,(R Z2883 u64 64),Z4021,Z1201⟩,⟨(R u63 Z1571 63),Z3318,(R Z4112 u124 124),(R u63 Z1571 63)⟩⟩⟩,⟨⟨⟨Z113,(R u98 Z1735 98),Z3500,Z4144⟩,⟨Z565,(R u98 Z2157 98),Z3810,Z565⟩,⟨(R u82 Z999 82),Z2665,(R Z3942 u78 78),(R u82 Z999 82)⟩,⟨(R u18 Z1299 18),(R u63 Z3019 63),Z4044,(R u18 Z1299 18)⟩⟩,⟨⟨(R Z193 u66 66),Z1792,Z3578,(R (R Z4163 u120 120) u124 124)⟩,⟨Z795,Z2231,Z3861,Z795⟩,⟨(R u18 Z1077 18),Z2753,(R (R Z3960 u78 78) u126 126),(R u18 Z1077 18)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z3092 u64 64),(R Z4062 u93 93),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u79 Z335 79),Z1905,Z3644,(R u79 Z335 79)⟩,⟨(R u82 Z903 82),(R (R Z2461 u46 46) u64 64),Z3899,(R u82 Z903 82)⟩,⟨Z1155,(R u63 Z2824 63),Z4005,Z1155⟩,⟨(R Z1471 u13 13),(R u63 Z3237 63),Z4098,(R Z1471 u13 13)⟩⟩,⟨⟨(R u1 Z421 1),Z2019,Z3760,(R u1 Z421 1)⟩,⟨Z948,(R u98 (R u82 Z2587 82) 98),Z3921,Z948⟩,⟨(R u96 Z1213 96),Z2922,Z4026,(R u96 Z1213 96)⟩,⟨(R u96 Z1649 96),Z3331,Z4117,(R u96 Z1649 96)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1746,Z3536,(R Z4150 u124 124)⟩,⟨Z616,Z2177,Z3826,Z616⟩,⟨(R u82 Z1011 82),Z2700,(R Z3947 u78 78),(R u82 Z1011 82)⟩,⟨(R u82 Z1319 82),(R u63 Z3029 63),(R Z4048 u124 124),(R u82 Z1319 82)⟩⟩,⟨⟨Z261,Z1799,Z3591,(R (R Z4167 u124 124) u126 126)⟩,⟨(R u96 Z820 96),Z2241,Z3873,(R u96 Z820 96)⟩,⟨Z1100,Z2768,Z3984,Z1100⟩,⟨Z1403,(R Z3097 u64 64),Z4080,Z1403⟩⟩,⟨⟨Z345,(R u98 Z1943 98),Z3675,Z345⟩,⟨(R u82 Z910 82),Z2512,Z3905,(R u82 Z910 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2863,(R Z4010 u120 120),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1509,(R u63 Z3241 63),(R Z4102 u126 126),Z1509⟩⟩,⟨⟨Z522,Z2028,Z3764,Z522⟩,⟨Z962,Z2619,Z3927,Z962⟩,⟨Z1235,Z2938,(R Z4030 u120 120),Z1235⟩,⟨(R u96 (R Z1653 u95 95) 96),Z3339,Z4121,(R u96 (R Z1653 u95 95) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R u34 (R u1 Z1669 1) 34),Z3458,(R Z4135 u112 112)⟩,⟨(R u79 Z545 79),(R (R Z2063 u112 112) u120 120),Z3787,(R u79 Z545 79)⟩,⟨(R u18 Z971 18),(R (R Z2642 u119 119) u123 123),Z3934,(R u18 Z971 18)⟩,⟨Z1248,Z2965,Z4036,Z1248⟩⟩,⟨⟨(R u65 Z130 65),Z1768,Z3543,(R Z4156 u124 124)⟩,⟨(R u79 Z755 79),(R (R (R Z2217 u105 105) u111 111) u123 123),Z3833,(R u79 Z755 79)⟩,⟨Z1037,Z2724,(R Z3953 u78 78),Z1037⟩,⟨Z1364,(R u63 Z3037 63),(R Z4054 u93 93),Z1364⟩⟩,⟨⟨Z306,(R u98 Z1828 98),Z3613,Z306⟩,⟨(R u82 (R u65 Z859 65) 82),(R u63 Z2388 63),Z3882,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1115 82),(R u63 Z2811 63),Z3993,(R u82 Z1115 82)⟩,⟨(R u96 Z1421 96),(R u63 Z3137 63),Z4090,(R u96 Z1421 96)⟩⟩,⟨⟨Z372,Z1979,Z3716,Z372⟩,⟨Z922,Z2539,Z3912,Z922⟩,⟨Z1189,Z2878,Z4017,Z1189⟩,⟨(R (R (R Z1551 u78 78) u93 93) u126 126),(R u63 Z3246 63),Z4109,(R (R (R Z1551 u78 78) u93 93) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u98 Z1730 98),Z3493,(R (R Z4139 u112 112) u124 124)⟩,⟨(R u79 Z556 79),(R u34 Z2125 34),Z3803,(R u79 Z556 79)⟩,⟨(R u18 Z986 18),Z2652,(R Z3938 u124 124),(R u18 Z986 18)⟩,⟨(R (R Z1286 u73 73) u93 93),Z2977,(R Z4041 u112 112),(R (R Z1286 u73 73) u93 93)⟩⟩,⟨⟨(R Z189 u66 66),Z1789,Z3574,(R Z4160 u124 124)⟩,⟨Z788,Z2223,Z3858,Z788⟩,⟨(R (R Z1070 u69 69) u93 93),(R (R Z2749 u101 101) u119 119),(R (R Z3957 u78 78) u120 120),(R (R Z1070 u69 69) u93 93)⟩,⟨Z1375,Z3080,(R Z4059 u93 93),Z1375⟩⟩,⟨⟨Z332,(R u98 Z1839 98),Z3635,Z332⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2458 u46 46) u64 64),Z3886,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1151,(R u63 Z2820 63),(R Z3999 u112 112),Z1151⟩,⟨Z1448,(R Z3199 u64 64),Z4094,Z1448⟩⟩,⟨⟨Z403,(R (R Z2009 u111 111) u119 119),Z3756,Z403⟩,⟨Z936,(R u98 (R u82 Z2577 82) 98),(R Z3916 u124 124),Z936⟩,⟨(R Z1203 u32 32),(R Z2884 u64 64),Z4022,(R Z1203 u32 32)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z3325,(R Z4113 u126 126),(R u128 (R u96 Z1645 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u98 Z1736 98),Z3506,(R Z4145 u120 120)⟩,⟨Z571,(R u110 (R u98 Z2160 98) 110),Z3813,Z571⟩,⟨(R u82 Z1000 82),(R (R Z2694 u120 120) u124 124),(R Z3943 u78 78),(R u82 Z1000 82)⟩,⟨(R u18 Z1303 18),(R u63 Z3023 63),Z4045,(R u18 Z1303 18)⟩⟩,⟨⟨(R u1 Z207 1),Z1794,Z3579,(R (R Z4164 u120 120) u126 126)⟩,⟨(R u79 Z808 79),Z2233,Z3863,(R u79 Z808 79)⟩,⟨(R u18 Z1087 18),Z2755,Z3981,(R u18 Z1087 18)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z3093 u64 64),(R (R Z4063 u93 93) u124 124),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z336,(R u34 Z1911 34),Z3651,Z336⟩,⟨(R u82 Z906 82),Z2488,Z3900,(R u82 Z906 82)⟩,⟨Z1156,(R u63 Z2826 63),Z4006,Z1156⟩,⟨(R Z1473 u13 13),(R u63 Z3238 63),(R Z4099 u124 124),(R Z1473 u13 13)⟩⟩,⟨⟨Z460,Z2020,Z3761,Z460⟩,⟨Z950,Z2594,Z3922,Z950⟩,⟨Z1214,Z2933,Z4027,Z1214⟩,⟨(R u128 (R u96 Z1650 96) 128),Z3333,Z4118,(R u128 (R u96 Z1650 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1752,Z3538,(R Z4152 u126 126)⟩,⟨(R (R Z694 u13 13) u46 46),Z2183,Z3828,(R (R Z694 u13 13) u46 46)⟩,⟨(R u82 Z1012 82),Z2707,(R Z3948 u78 78),(R u82 Z1012 82)⟩,⟨(R u82 Z1323 82),(R u63 Z3030 63),(R Z4049 u126 126),(R u82 Z1323 82)⟩⟩,⟨⟨Z262,(R u34 Z1802 34),Z3594,Z262⟩,⟨(R u18 (R u1 Z833 1) 18),Z2242,Z3874,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1103 82),Z2779,(R Z3985 u93 93),(R u82 Z1103 82)⟩,⟨Z1404,(R u63 Z3125 63),Z4081,Z1404⟩⟩,⟨⟨(R u79 Z346 79),(R u98 Z1944 98),Z3680,(R u79 Z346 79)⟩,⟨(R u82 Z912 82),Z2513,Z3906,(R u82 Z912 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2865,Z4012,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1510,(R u63 Z3242 63),Z4103,Z1510⟩⟩,⟨⟨Z528,Z2029,Z3765,Z528⟩,⟨Z963,Z2620,Z3928,Z963⟩,⟨Z1236,(R (R (R Z2959 u105 105) u123 123) u125 125),Z4031,Z1236⟩,⟨Z1659,Z3341,(R Z4122 u124 124),Z1659⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
