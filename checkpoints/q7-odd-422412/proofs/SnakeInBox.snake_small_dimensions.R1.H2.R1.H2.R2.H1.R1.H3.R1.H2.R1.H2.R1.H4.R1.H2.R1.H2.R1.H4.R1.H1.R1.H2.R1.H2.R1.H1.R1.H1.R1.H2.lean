import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2570697 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 136351925076026) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1107986125593821334) (lf 106390194929471084095537232) (lf 8658034785)) (node (lf 86321931657363) (lf 1630279) (lf 9224444023324234498250) (lf 3293509)) (node (lf 990895282651824268) (lf 131955422757064) (lf 135806129692883) (lf 3408249)) (node (lf 1941675) (lf 136903762043093) (lf 1121531563521933528) (lf 126454307012636))) (node (node (node (lf 7305658333200028598407) (lf 15704342606) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 67623924883483) (lf 65427989127239) (lf 3244315)) (node (lf 118209782145171) (lf 14564270279) (lf 15906726093) (lf 3359063)) (node (lf 1297089471120080912) (lf 133605092925651) (lf 112434676557187076642734132) (lf 3506559)) (node (lf 1071953480082866318) (lf 122610379350219) (lf 16980599019) (lf 15435874334))) (node (node (node (lf 13624500363) (lf 126458467762266) (lf 13624500363) (lf 13624500363)) (lf 12685107357) (lf 9076870067985174806694) (lf 3211559)) (node (lf 50029859676187) (lf 99739700883462732043010058) (lf 16175194347) (lf 3514795)) (node (lf 127005875364007) (lf 16443449557) (lf 7986896951) (lf 15704342544)) (node (lf 32439284424723) (lf 68725718605909) (lf 114852675792889672658288700) (lf 102266258800686))) (node (node (node (lf 5436219409) (lf 16241279077) (lf 5436219409) (lf 5436219409)) (lf 12617973936) (lf 131957033582792) (lf 3522871)) (node (lf 120409073868947) (lf 14832738445) (lf 111225898279995991998988336) (lf 3539307)) (node (lf 58827026554891) (lf 122609976631447) (lf 66528440393833) (lf 126454038577176)) (node (lf 1499191) (lf 1135028616763637916) (lf 974943) (lf 126456051843126)))) (node (node (node (node (lf 9799024774) (lf 14630469699) (lf 9799024774) (lf 9799024774)) (lf 66524279136281) (lf 106994141352965631956762658) (lf 3195139)) (node (lf 1237015) (lf 56630151012359) (lf 9224435015574619766954) (lf 3162443)) (node (lf 17044242358287) (lf 1728595) (lf 134706483585203) (lf 3187075)) (node (lf 1941693) (lf 136903762043033) (lf 2056315) (lf 136349911810076))) (node (node (node (lf 1138699) (lf 16912449614) (lf 1138699) (lf 1138699)) (lf 94905178124557991190806554) (lf 108203214782563847118569510) (lf 3490079)) (node (lf 963870385950048390) (lf 15638077641) (lf 16980484301) (lf 3539287)) (node (lf 811043) (lf 133605361344659) (lf 139104933028053) (lf 245776)) (node (lf 62125695688745) (lf 122610245066955) (lf 16846315739) (lf 16643981342))) (node (node (node (lf 25839664226311) (lf 136354072559706) (lf 25839664226311) (lf 25839664226311)) (lf 1548445) (lf 62129454243881) (lf 3359023)) (node (lf 32437673615371) (lf 119860459298954) (lf 16040943791) (lf 3342691)) (node (lf 126456052433063) (lf 1761367) (lf 16712130803) (lf 16912449552)) (node (lf 102816619585683) (lf 68725987057741) (lf 1139548161054703836) (lf 119858445107246))) (node (node (node (lf 5570224147) (lf 136354877866086) (lf 5570224147) (lf 5570224147)) (lf 12617973936) (lf 59930565173291) (lf 3391803)) (node (lf 981886983818403986) (lf 100949364644900102929465358) (lf 1085498367919587504) (lf 3408241)) (node (lf 10994736881380117200906) (lf 9076770979996205891734) (lf 66528306077753) (lf 136349643374616)) (node (lf 65424633159703) (lf 6510338127) (lf 115457138689183988937637950) (lf 136351656640566)))) (node (node (node (node (lf 2617434119) (lf 16107044931) (lf 2617434119) (lf 2617434119)) (lf 136901614297241) (lf 16242229475) (lf 3326211)) (node (lf 30238650327059) (lf 127007083520135) (lf 62129722712141) (lf 3408207)) (node (lf 6509813789) (lf 63228026216531) (lf 9224480056519836713138) (lf 3416479)) (node (lf 26941189349415) (lf 1117012018828214424) (lf 8389615675) (lf 12214255646))) (node (node (node (lf 2885902347) (lf 126458199326806) (lf 2885902347) (lf 2885902347)) (lf 1126003273486385306) (lf 128108608643239) (lf 3277089)) (node (lf 101715094462601) (lf 8560262142083443769480) (lf 7584211023) (lf 3490139)) (node (lf 56628003282983) (lf 5973385299) (lf 138555110105300) (lf 12482723856)) (node (lf 1450159) (lf 9224371956933029675210) (lf 16846119099) (lf 639011))) (node (node (node (lf 25840603750411) (lf 15704342624) (lf 25840603750411) (lf 25840603750411)) (lf 4228341815) (lf 66528037642281) (lf 3506479)) (node (lf 50031738707979) (lf 6241755211) (lf 62129856946257) (lf 3506535)) (node (lf 3825541159) (lf 47834326425623) (lf 16577880295) (lf 100065759117336)) (node (lf 102266796662930) (lf 139103053766861) (lf 1139544861982818492) (lf 136351119769646))) (node (node (node (lf 10403094675) (lf 136355146301546) (lf 10403094675) (lf 10403094675)) (lf 811075) (lf 109412288176133265261412394) (lf 3522875)) (node (lf 4093878299) (lf 62127843434573) (lf 1990771) (lf 3506545)) (node (lf 15772115115) (lf 53332287348821) (lf 113643749955258445145505848) (lf 100066027552796)) (node (lf 93696104730988573316399126) (lf 6376087583) (lf 2023663) (lf 117660227125306)))) (node (node (node (node (lf 13355835527) (lf 14630469710) (lf 13355835527) (lf 13355835527)) (lf 33539064422427) (lf 893029) (lf 3514795)) (node (lf 47832447049751) (lf 1646665) (lf 139104396091627) (lf 3539279)) (node (lf 1946361873) (lf 102157552558725185994768402) (lf 66528306159669) (lf 3383707)) (node (lf 91277957943850287122137102) (lf 104576584825608357357961242) (lf 8255266907) (lf 14362001438))) (node (node (node (lf 10403045515) (lf 136353804124246) (lf 10403045515) (lf 10403045515)) (lf 68723570860061) (lf 127008828350631) (lf 3227941)) (node (lf 972861642219094152) (lf 58829979639883) (lf 7449960495) (lf 3408225)) (node (lf 56628003266567) (lf 14832804051) (lf 8121147479) (lf 14630469648)) (node (lf 1466419) (lf 9224371956382669815962) (lf 68727329235005) (lf 16107044899))) (node (node (node (lf 43433863667727) (lf 16912449632) (lf 43433863667727) (lf 43433863667727)) (lf 4228309023) (lf 132506789404873) (lf 3408183)) (node (lf 120407060603027) (lf 15906480331) (lf 62129722695729) (lf 3359083)) (node (lf 89464347826477860678582280) (lf 103367511432038389123694614) (lf 16577781943) (lf 117657945423896)) (node (lf 4094074931) (lf 139103053652125) (lf 1056831) (lf 117659958689846))) (node (node (node (lf 14161207443) (lf 138554572243056) (lf 14161207443) (lf 14161207443)) (lf 1679561) (lf 130307900137643) (lf 3178821)) (node (lf 846763051944411276) (lf 62127843434513) (lf 111830139851395719213367346) (lf 3506547)) (node (lf 129205167022219) (lf 53332287348761) (lf 136905641238745) (lf 117658213859356)) (node (lf 135801968320663) (lf 14967070935) (lf 8658067577) (lf 126456320278586))))) (node (node (node (node (node (lf 1138823) (lf 138550948364346) (lf 1138823) (lf 1138823)) (lf 1515577) (lf 1859683) (lf 8657969249)) (node (lf 117108525703317) (lf 47834058006599) (lf 9224444023324234498218) (lf 3342661)) (node (lf 2080595991) (lf 14027423944) (lf 135806129692851) (lf 3424633)) (node (lf 1548465) (lf 119311441764505) (lf 1121531563521933496) (lf 128653330300956))) (node (node (node (lf 9740205143287027277830) (lf 16107044942) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 94905178124558541550665770) (lf 57731273252903) (lf 3408159)) (node (lf 118209782145159) (lf 15638012103) (lf 139104396091597) (lf 3424599)) (node (lf 319523) (lf 133605361361107) (lf 139104933028083) (lf 3539327)) (node (lf 1071953480082833550) (lf 122610379350171) (lf 16980599003) (lf 15704342558))) (node (node (node (lf 10537246859) (lf 128657491050586) (lf 10537246859) (lf 10537246859)) (lf 16980091067) (lf 1908841) (lf 3424553)) (node (lf 50031738724379) (lf 99740291233316286277107722) (lf 16175194343) (lf 3539297)) (node (lf 127005338427527) (lf 16443482325) (lf 7986798679) (lf 16107044880)) (node (lf 63225878470707) (lf 68725718605901) (lf 114852675792889672121417788) (lf 11677491246))) (node (node (node (lf 1204243) (lf 128658296356966) (lf 1204243) (lf 1204243)) (lf 1540280) (lf 136355080093896) (lf 3211577)) (node (lf 120409073868939) (lf 44535523139599) (lf 111225898279995991730552880) (lf 3244397)) (node (lf 58827831861259) (lf 9076798002144061571270) (lf 66528440393817) (lf 128653061865496)) (node (lf 31339772796951) (lf 1826911) (lf 974911) (lf 128655075131446)))) (node (node (node (node (lf 1006706695) (lf 786499) (lf 1006706695) (lf 1006706695)) (lf 11511308765289616048152) (lf 106994141370980030466244642) (lf 3227907)) (node (lf 30238650343447) (lf 98531217785703672605851654) (lf 9224444022773874507946) (lf 3244363)) (node (lf 86441664369572064459407374) (lf 63227757764691) (lf 133605898215603) (lf 3219847)) (node (lf 1941645) (lf 136903762026649) (lf 8389615731) (lf 138548935098396))) (node (node (node (lf 1812062219) (lf 119861129461846) (lf 1812062219) (lf 1812062219)) (lf 846779546229620890) (lf 108203214782563297027211302) (lf 3522847)) (node (lf 1253401) (lf 15638143177) (lf 1957999) (lf 3359067)) (node (lf 1315106070263562274) (lf 981902380739747986) (lf 138555110105330) (lf 286736)) (node (lf 62125695688721) (lf 122610245066907) (lf 16846315707) (lf 16912449566))) (node (node (node (lf 25840603766799) (lf 138553095848026) (lf 25840603766799) (lf 25840603766799)) (lf 2072765) (lf 66527500755017) (lf 3408175)) (node (lf 50029859659787) (lf 128656552321162) (lf 16040911023) (lf 3408231)) (node (lf 126455515504774) (lf 48934106587207) (lf 16712130791) (lf 85772107743256)) (node (lf 133603213631667) (lf 68725987057693) (lf 1139548161054703804) (lf 11677728814))) (node (node (node (lf 3422773267) (lf 138553901154406) (lf 3422773267) (lf 3422773267)) (lf 581699) (lf 59930564976683) (lf 3440955)) (node (lf 981886983818403978) (lf 100949364644900102929432590) (lf 1085498367919390896) (lf 3441009)) (node (lf 12550791339) (lf 9076798002144061472918) (lf 113643749955258445950943320) (lf 138548666662936)) (node (lf 93696104730989123407855654) (lf 6510338079) (lf 2056439) (lf 138550679928886)))) (node (node (node (node (lf 4764917767) (lf 16643981379) (lf 4764917767) (lf 4764917767)) (lf 16711622809) (lf 16242262243) (lf 3350935)) (node (lf 47830836371475) (lf 127008023044231) (lf 68726792478797) (lf 3440975)) (node (lf 2080579601) (lf 50033618214931) (lf 9224480055968940048562) (lf 3506557)) (node (lf 25841409253391) (lf 1794139) (lf 8255332459) (lf 12482723870))) (node (node (node (lf 5033385995) (lf 128657222615126) (lf 5033385995) (lf 5033385995)) (lf 1126002723126591642) (lf 131407277777095) (lf 3293473)) (node (lf 101715094446217) (lf 1663051) (lf 7584210991) (lf 3539291)) (node (lf 56628540153895) (lf 6241820755) (lf 2023543) (lf 548880)) (node (lf 16174686383) (lf 9224371956933029675162) (lf 2072701) (lf 14630469667))) (node (node (node (lf 43433863536651) (lf 16107044960) (lf 43433863536651) (lf 43433863536651)) (lf 4228341807) (lf 108807751456828358694338600) (lf 3522863)) (node (lf 85232590831888008332066826) (lf 7315497035) (lf 62129856913489) (lf 3539303)) (node (lf 7046766631) (lf 103367511432038939215151174) (lf 16577880279) (lf 102264782405656)) (node (lf 133053390700723) (lf 121510733389981) (lf 1056891) (lf 102266795671606))) (node (node (node (lf 12013707411) (lf 138554169589866) (lf 12013707411) (lf 12013707411)) (lf 630857) (lf 109412288176132714901618730) (lf 3309885)) (node (lf 6241361947) (lf 53331750412361) (lf 64329148424243) (lf 3539313)) (node (lf 15771984011) (lf 66526426882133) (lf 136905775554793) (lf 102265050841116)) (node (lf 101717107957927) (lf 6376054863) (lf 2023647) (lf 119859250413626)))) (node (node (node (node (lf 11208417415) (lf 786510) (lf 11208417415) (lf 11208417415)) (lf 32439015923739) (lf 958565) (lf 3547567)) (node (lf 47832446984199) (lf 5973286983) (lf 16175177963) (lf 3162451)) (node (lf 6509797393) (lf 102158438002440724053245970) (lf 68727329415221) (lf 3408255)) (node (lf 91277957943849737030778894) (lf 104576584825608357357895706) (lf 8255266875) (lf 14630469662))) (node (node (node (lf 11476787339) (lf 138552827412566) (lf 11476787339) (lf 11476787339)) (lf 68723570810909) (lf 9076870068535266394310) (lf 3260709)) (node (lf 972878684850667656) (lf 50033081278475) (lf 7449927759) (lf 3440993)) (node (lf 56628540137479) (lf 16443416787) (lf 8121147447) (lf 786448)) (node (lf 32439284441139) (lf 1810525) (lf 68726792364093) (lf 16643981347))) (node (node (node (lf 11678113930) (lf 15435874405) (lf 11678113930) (lf 11678113930)) (lf 4228243487) (lf 136904835915977) (lf 3424567)) (node (lf 102814874558603) (lf 13758980237) (lf 70926084186193) (lf 3391851)) (node (lf 1400875) (lf 122610110882003) (lf 16577650871) (lf 119856968712216)) (node (lf 4094107701) (lf 1135028616763703500) (lf 1007735) (lf 119858981978166))) (node (node (node (lf 12013756563) (lf 136355683172466) (lf 12013756563) (lf 12013756563)) (lf 1745097) (lf 131407411962027) (lf 3195205)) (node (lf 990895282651873428) (lf 62128917192781) (lf 111830139851395719213236274) (lf 3309941)) (node (lf 1450155) (lf 66526426882121) (lf 136905641238713) (lf 119857237147676)) (node (lf 1107986675685277862) (lf 14967062742) (lf 8658067569) (lf 128655343566906))))) (node (node (node (node (node (lf 1204359) (lf 639043) (lf 1204359) (lf 1204359)) (lf 66524279136309) (lf 63229100089443) (lf 3162371)) (node (lf 116558434312338) (lf 56630687948871) (lf 8781713157805590528170) (lf 3162439)) (node (lf 2080595983) (lf 16107839692) (lf 134706483716307) (lf 3449251)) (node (lf 1450125) (lf 136903762043081) (lf 1121531563521802424) (lf 131951865233436))) (node (node (node (lf 110511187370119) (lf 16241279054) (lf 110511187370119) (lf 110511187370119)) (lf 94905178124558541550665754) (lf 108203214782563847118798918) (lf 3440927)) (node (lf 819738705199775878) (lf 13490512009) (lf 16980517101) (lf 3473751)) (node (lf 352291) (lf 133605361377491) (lf 136905641320661) (lf 10200743952)) (node (lf 1071952929991475342) (lf 121510733439179) (lf 16980598971) (lf 16107044894))) (node (node (node (lf 13758603405) (lf 131956025983066) (lf 13758603405) (lf 13758603405)) (lf 12685107357) (lf 66528037642343) (lf 3162411)) (node (lf 32437673615379) (lf 129207314784459) (lf 16175194287) (lf 3162467)) (node (lf 127005875298439) (lf 14832803989) (lf 7986798647) (lf 16241278992)) (node (lf 63225610002451) (lf 68725718605853) (lf 139104664527069) (lf 11677581358))) (node (node (node (lf 1812127763) (lf 131956831289446) (lf 1812127763) (lf 1812127763)) (lf 1540272) (lf 136355549880520) (lf 3309881)) (node (lf 837755303000948874) (lf 43435743043599) (lf 132506789224625) (lf 3285391)) (node (lf 10994520702000933650442) (lf 8191327264458147414166) (lf 66528440295513) (lf 131951596797976)) (node (lf 31339772698647) (lf 6510338139) (lf 909407) (lf 131953610063926)))) (node (node (node (node (lf 1543626759) (lf 15435874371) (lf 1543626759) (lf 1543626759)) (lf 12416639129) (lf 133606435250403) (lf 3260675)) (node (lf 47830836387863) (lf 127008023060679) (lf 1941613) (lf 3342667)) (node (lf 2080612377) (lf 47834460741651) (lf 9224480056519836844242) (lf 3375485)) (node (lf 1062952877965000844) (lf 136903761928345) (lf 8389615723) (lf 286750))) (node (node (node (lf 2885804043) (lf 14362083414) (lf 2885804043) (lf 2885804043)) (lf 1126003273486450858) (lf 131407277777123) (lf 3178785)) (node (lf 3825410071) (lf 14564270217) (lf 7584211051) (lf 3391835)) (node (lf 1368103) (lf 1089988771796639890) (lf 136355885498580) (lf 11677319184)) (node (lf 62125695639569) (lf 122610245001371) (lf 16846250203) (lf 12214255651))) (node (node (node (lf 43432789811215) (lf 827488) (lf 43432789811215) (lf 43432789811215)) (lf 16980091037) (lf 66527500754985) (lf 3440943)) (node (lf 50031738740763) (lf 1679437) (lf 1974385) (lf 3424615)) (node (lf 126456052375686) (lf 48934106587159) (lf 16712130775) (lf 10200793112)) (node (lf 133602945163411) (lf 139103053766869) (lf 1139548161054572732) (lf 126455514972206))) (node (node (node (lf 5570256915) (lf 131957099724906) (lf 5570256915) (lf 5570256915)) (lf 614467) (lf 109412288176133265261609034) (lf 3473723)) (node (lf 981886983751221386) (lf 100949364644899552838074382) (lf 1085498367650955440) (lf 3457393)) (node (lf 15772016811) (lf 9076798001593970114710) (lf 113643749955258445950943288) (lf 10469228572)) (node (lf 93696104730989123407855638) (lf 6376087639) (lf 2056431) (lf 12482797626)))) (node (node (node (node (lf 13355786375) (lf 16912449603) (lf 13355786375) (lf 13355786375)) (lf 136351858475160) (lf 827491) (lf 3449251)) (node (lf 47832446984211) (lf 117661167575174) (lf 68727060930637) (lf 3457359)) (node (lf 6509813785) (lf 63227757748243) (lf 2007157) (lf 3539325)) (node (lf 91277957943850287122169894) (lf 50033349713947) (lf 8255332443) (lf 548894))) (node (node (node (lf 10403029131) (lf 131955757547606) (lf 10403029131) (lf 10403029131)) (lf 1548349) (lf 135805324288167) (lf 3178789)) (node (lf 119309428007061) (lf 50033081294923) (lf 7449960551) (lf 3318163)) (node (lf 30239724199943) (lf 7852433491) (lf 8121147507) (lf 638992)) (node (lf 16174686383) (lf 9224371956933029609626) (lf 68727329366109) (lf 786467))) (node (node (node (lf 25840603750407) (lf 16241279072) (lf 25840603750407) (lf 25840603750407)) (lf 4228341791) (lf 108807751488355205353373736) (lf 3178801)) (node (lf 85232590957988797898440714) (lf 14027432139) (lf 70926084186217) (lf 3309929)) (node (lf 7046832169) (lf 103367511432038939215151126) (lf 16577880247) (lf 10201096216)) (node (lf 133053122240658) (lf 139103053766813) (lf 1056887) (lf 12214362166))) (node (node (node (lf 10403111059) (lf 133057014022256) (lf 10403111059) (lf 10403111059)) (lf 696397) (lf 131407546245323) (lf 3350935)) (node (lf 121506572230805) (lf 62128917192783) (lf 63228563054643) (lf 3391859)) (node (lf 102816082649227) (lf 53332287348809) (lf 136905775554745) (lf 10469531676)) (node (lf 101717107957911) (lf 6376054815) (lf 1958111) (lf 12483035194)))) (node (node (node (node (lf 13355901063) (lf 827470) (lf 13355901063) (lf 13355901063)) (lf 67623924949035) (lf 1892455) (lf 3383707)) (node (lf 118207768879251) (lf 7047028807) (lf 139104127639757) (lf 3277139)) (node (lf 6509764625) (lf 102158438020455122562727954) (lf 68727597867093) (lf 3441023)) (node (lf 792729753094504590) (lf 104576584825607806998102042) (lf 8255135803) (lf 786462))) (node (node (node (lf 11476885643) (lf 14630518874) (lf 11476885643) (lf 11476885643)) (lf 1423205656064065564) (lf 9076870068535266394278) (lf 3309861)) (node (lf 1269787) (lf 58829174300683) (lf 7449927727) (lf 3473761)) (node (lf 88859811084653856798556166) (lf 14295916693) (lf 7986896999) (lf 827408)) (node (lf 63225610018867) (lf 68725987057755) (lf 114852675792889672658419804) (lf 16912449571))) (node (node (node (lf 11678113926) (lf 15704342629) (lf 11678113926) (lf 11678113926)) (lf 12685090993) (lf 136905372803273) (lf 3473719)) (node (lf 120407060603019) (lf 14832771277) (lf 111225898279995991999184976) (lf 3457387)) (node (lf 32438747488267) (lf 119311441748119) (lf 9150697582724241866934) (lf 10201333784)) (node (lf 7852204085) (lf 995415378645057692) (lf 1007727) (lf 12214599734))) (node (node (node (lf 14161240211) (lf 138554706460786) (lf 14161240211) (lf 14161240211)) (lf 1745101) (lf 138004481728715) (lf 3227973)) (node (lf 990895282651873420) (lf 62128917192777) (lf 111830139851395168316571698) (lf 3252619)) (node (lf 1548459) (lf 66526963769429) (lf 136905641107641) (lf 10469769244)) (node (lf 1107986675685277846) (lf 6510321753) (lf 8658067553) (lf 131953878499386))))) (node (node (node (node (node (lf 1204363) (lf 14362001475) (lf 1204363) (lf 1204363)) (lf 66524279136297) (lf 106993846205060452603936802) (lf 3187075)) (node (lf 116558702747794) (lf 47834057990151) (lf 9224444023324234301610) (lf 3211591)) (node (lf 2080563215) (lf 16107839688) (lf 134706483716275) (lf 3539321)) (node (lf 1941681) (lf 119311441666201) (lf 1121531562716496056) (lf 133051376877596))) (node (node (node (lf 13422895238) (lf 16643981390) (lf 13422895238) (lf 13422895238)) (lf 94905178124558541550600218) (lf 108203214782563847118798886) (lf 3473695)) (node (lf 963870386017198226) (lf 14564335817) (lf 16175177933) (lf 3490135)) (node (lf 417827) (lf 133605092909203) (lf 139104664576213) (lf 10469212176)) (node (lf 1450033) (lf 121510733439131) (lf 16846315755) (lf 16241279006))) (node (node (node (lf 1171471) (lf 133055537627226) (lf 1171471) (lf 1171471)) (lf 16980091067) (lf 62129454243913) (lf 3326251)) (node (lf 50029859659795) (lf 129207314768011) (lf 16040943847) (lf 3309923)) (node (lf 100067236438150) (lf 16443416725) (lf 7986667575) (lf 16643981328)) (node (lf 63225878437907) (lf 68725987057749) (lf 139104127525053) (lf 117659421818926))) (node (node (node (lf 3422740499) (lf 133056342933606) (lf 3422740499) (lf 3422740499)) (lf 1507504) (lf 1925227) (lf 3359035)) (node (lf 981870491076804746) (lf 100949364644900102929465414) (lf 1085498367919587536) (lf 3375473)) (node (lf 10994736874783047434250) (lf 9076798002144061571222) (lf 66528306077785) (lf 133051108442136)) (node (lf 65424633258007) (lf 6510338135) (lf 909375) (lf 133053121708086)))) (node (node (node (node (lf 4764852231) (lf 15704342595) (lf 4764852231) (lf 4764852231)) (lf 16711622839) (lf 15705358563) (lf 3293443)) (node (lf 47832447000599) (lf 118210990497927) (lf 68727060930667) (lf 3359055)) (node (lf 2080612369) (lf 63228026200147) (lf 9224480056519836844210) (lf 3391869)) (node (lf 1433647) (lf 977398781112287384) (lf 8389615707) (lf 11677319198))) (node (node (node (lf 5033287691) (lf 14362124374) (lf 5033287691) (lf 5033287691)) (lf 1126003273486450842) (lf 128108608643271) (lf 3244321)) (node (lf 101715094462613) (lf 15638012041) (lf 7584211047) (lf 3473755)) (node (lf 30239724216359) (lf 1089990970819895442) (lf 138554908754132) (lf 12214255632)) (node (lf 1369155862660448272) (lf 120410684874907) (lf 16846250171) (lf 12482723875))) (node (node (node (lf 43433863553039) (lf 15435874400) (lf 43433863553039) (lf 43433863553039)) (lf 16980091037) (lf 66528037642313) (lf 3457327)) (node (lf 50031738707987) (lf 5436448843) (lf 62129856946281) (lf 3457383)) (node (lf 3288670247) (lf 48934106488855) (lf 16712130743) (lf 10200834072)) (node (lf 133603213598867) (lf 121510733455517) (lf 1139548160517701820) (lf 131953073193006))) (node (node (node (lf 5570453523) (lf 133056611369066) (lf 5570453523) (lf 5570453523)) (lf 680003) (lf 109412288176133265261609002) (lf 3506491)) (node (lf 1286173) (lf 1712209) (lf 1085497268139327664) (lf 3482023)) (node (lf 12550758539) (lf 1777753) (lf 113643749955258445950812216) (lf 10469269532)) (node (lf 93696104730989123407757334) (lf 6376087631) (lf 2056415) (lf 12482887738)))) (node (node (node (node (lf 11208351879) (lf 14362001486) (lf 11208351879) (lf 11208351879)) (lf 1531963) (lf 860261) (lf 3482023)) (node (lf 30238650327047) (lf 126457260597382) (lf 13429788191944845590604) (lf 3490127)) (node (lf 6509813777) (lf 63228026183699) (lf 68727597867123) (lf 3359103)) (node (lf 91277957943850287122169870) (lf 104576584825608357357961290) (lf 8255332411) (lf 639006))) (node (node (node (lf 13624254603) (lf 133055269191766) (lf 13624254603) (lf 13624254603)) (lf 68723570860085) (lf 128108608413863) (lf 3195173)) (node (lf 828746454143238280) (lf 58829174317131) (lf 7449960527) (lf 3375457)) (node (lf 56628540203047) (lf 14564368595) (lf 8121147495) (lf 14362001424)) (node (lf 1974449) (lf 9224362949183415074970) (lf 68727329366077) (lf 15704342563))) (node (node (node (lf 43433863536647) (lf 16643981408) (lf 43433863536647) (lf 43433863536647)) (lf 4228309039) (lf 136905372803303) (lf 3359031)) (node (lf 102814874558611) (lf 14832738507) (lf 62129722695761) (lf 3342697)) (node (lf 7046897705) (lf 103367511432038939215052822) (lf 16577781975) (lf 10201186328)) (node (lf 3825639475) (lf 139103053717661) (lf 1056879) (lf 12214452278))) (node (node (node (lf 12013723795) (lf 136355548954736) (lf 12013723795) (lf 12013723795)) (lf 11953940565911115726914) (lf 130307900334283) (lf 3547567)) (node (lf 121508719730843) (lf 53331750412305) (lf 111830139851395719213367378) (lf 3424627)) (node (lf 129205167055019) (lf 66526963769431) (lf 136905775456441) (lf 10469621788)) (node (lf 135801968418983) (lf 6375989279) (lf 137455464202462) (lf 12483076154)))) (node (node (node (node (lf 13356032135) (lf 15435874382) (lf 13356032135) (lf 13356032135)) (lf 67623924949019) (lf 57731273482279) (lf 3211529)) (node (lf 118207768879239) (lf 14027399367) (lf 16980484331) (lf 3342675)) (node (lf 1297053187236364304) (lf 120410953392339) (lf 68727597867061) (lf 3473791)) (node (lf 1071953480082866342) (lf 122610379350227) (lf 16980599027) (lf 827422))) (node (node (node (lf 13624369291) (lf 14630559834) (lf 13624369291) (lf 13624369291)) (lf 1548475) (lf 9076870068535266164902) (lf 3326245)) (node (lf 32437673631771) (lf 58829979607051) (lf 7449731119) (lf 3490145)) (node (lf 100617059360903) (lf 14832836821) (lf 7986896983) (lf 15435874320)) (node (lf 63225878454323) (lf 53332555816989) (lf 114852675792889672658419772) (lf 100067235512366))) (node (node (node (lf 5435957263) (lf 16107044965) (lf 5435957263) (lf 5435957263)) (lf 12617973936) (lf 136355549880550) (lf 3506487)) (node (lf 120409073885339) (lf 15906611405) (lf 111225898279995991999184944) (lf 3506539)) (node (lf 58827831894059) (lf 122609976631495) (lf 2039929) (lf 10201374744)) (node (lf 7852236853) (lf 1135028616763703452) (lf 1007679) (lf 12214640694))) (node (node (node (lf 14161436819) (lf 138555109113976) (lf 14161436819) (lf 14161436819)) (lf 14228750536) (lf 129207851638955) (lf 3260741)) (node (lf 8117414155484147122316) (lf 62128917192721) (lf 135806129692899) (lf 3375481)) (node (lf 1400973) (lf 66526963769417) (lf 136904835801273) (lf 10469810204)) (node (lf 1107986675685179542) (lf 6510288977) (lf 8658034801) (lf 133053390143546))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x220639d81ab0f95 0xbd425883e905cd 0x12bc258881e9107 0x9ac1388424910b) (w 0x48c0948426910f 0x222e153827e9113 0x1f32446c5370849 0x1f3a447c8650966)) (q (w 0x223e44784af097a 0x1932448c04b032d 0x225636688938e0a 0x225e427844510ad) (w 0x1fd244cc7050e05 0x103421d489b819a 0x227e1c3827e913b 0x1aea324c7190c91))) (q (q (w 0x15aa381c7030e0a 0x17a2450c4450a6e 0x1bfa451c61d0e2e 0x1c6435b48a58e32) (w 0x22a638c8716914f 0x1ca2333c7190ccd 0x1b3a455c7a505fe 0x22b621586cf8c2e)) (q (w 0x15b2454c8a90dfd 0x229432b48af8dfe 0x22c638c86e68caf 0x1c0c2b748b38e2e) (w 0x18ae30d862a8e07 0x125c33e86fd0dc5 0x5dc0d2449784ee 0x19f609b8194834b)))) (q (q (q (w 0x1e12371c6490dcd 0x17a245ac845077e 0x27c1b548b78e42 0x16642cd87f29173) (w 0x14dc29c88309177 0x12b425a8864917b 0xf941f3882a917f 0x21a42a188389183)) (q (w 0xfb441e48bd917a 0x1fa2460c8c1105a 0x1f62461c5390a8e 0x230e46188390a76) (w 0x231629b853b0fc1 0x23143f4854510d1 0x231e0af8196918b 0x22464c78f0f26))) (q (q (w 0x8dc2df41cf839e 0x137a465c5f90a3e 0x172a466c1a908a2 0x139a467c17d0302) (w 0xe242c348d18932 0x2356291851091a7 0x1eaa46bc5570bed 0x1b0435f48d9849a)) (q (w 0x1a56377869491b7 0x1b0434b48dd8e3e 0x196a328c6510d2f 0x9443c948df8c2a) (w 0x238e38c86aa91c3 0x163c40148e58d6e 0x186433748e78fe6 0x23ae388866891d3))))) (q (q (q (q (w 0x23a435848ed8c46 0x23be471870c91d3 0x98c478c18304cd 0x9dc309868291e7) (w 0x1c742f448f58c7e 0x23de0c382648e3b 0x227a47cc24b0b9e 0x154c1b143838706)) (q (w 0x185c327489f864a 0xfa41f9882c91f7 0x3ac00380e891fb 0x1e5c1fa881681d3) (w 0x156c0fe40eb91fa 0x23fe0dc822491fb 0x1a8a480c6190cbd 0x1c6435046a38e0a))) (q (q (w 0x189646f86248d43 0x240e314890103e1 0x2416413853b0fad 0x241e3c885470f31) (w 0x17a432786ef0e3d 0x194a484c1990c9f 0x1a8c34946538c36 0x24360d882649217)) (q (w 0xf4413f490f8496 0x1f641bb87e89223 0x1a8435b49138fba 0x245e388870e922b) (w 0x161230cc6190c51 0x1c2c31b46298712 0x1f4a31bc12b0cc6 0x162c2e04663847e)))) (q (q (q (w 0x246e33c82769233 0x1e3a48ec24b04c9 0x1e423dfc7bf04b2 0x1efe3df825b04ae) (w 0x247e3cc85390f51 0x1e44490c53b0f51 0x1e9425887969247 0x4ac309863e924b)) (q (w 0x18fe2aa85f68c27 0x8b2493c5230b09 0x24a611f826102f6 0x24ae117803d0459) (w 0x24b62d78177090d 0x24be3ee853b10ad 0x894498c8eb0cb1 0x148c287493383e2))) (q (q (w 0x24de2068482926b 0x1a3a49cc5a30bed 0x24f635b893b8e32 0x21e249fc7110d59) (w 0x10a24a0c86b08ae 0x148c2c049438d9a 0x18544a149458a92 0x180c22b87a48c2b)) (q (w 0x215a4a1c79d0f42 0x1ea24a3c5fd0bf2 0x215a4a4c79d0c02 0x1fa24a5c5ff0c06) (w 0x1f2a4a6c7dd0c02 0x196a4a7c859121e 0x6dc132465b9126 0x210a4a8c24b1127)))))) (q (q (q (q (q (w 0x22ee45d87fb0b3a 0x254e3c782550f81 0x254c12d82530f25 0x2556382869292a7) (w 0x255e3d284ad0f45 0x25663d084bb0f2d 0x256e3cb84b70f45 0x16443d381cb0f25)) (q (w 0x10a24aec7ab0b16 0x3d4043495f888a 0x1e8a038c071068a 0x3d63d38087880a) (w 0x2586427860110d1 0x13ac27482a908c5 0x12d4257886c92c7 0x150c29e883692cb))) (q (q (w 0x1c86360872092cf 0x252c429860110ed 0x185e30b86ec9297 0x1bb63e584b910a1) (w 0x1df442c83c51079 0x5f40c4848692d3 0x1c6638c86d892d7 0x25b611c815f044d)) (q (w 0x1bda4b7c6e309bd 0x19ae33586f78e0a 0x214a36cc8b10db1 0x1234274497189d2) (w 0xc7e18f836492e7 0x25d63ed81371081 0xfae1f583e90f2d 0x1c024bbc6ff0ae1)))) (q (q (q (w 0x196c0cd4701922e 0x25e638486048cb7 0x25ee09580010c6a 0x110c2b6497d82c2) (w 0x1e741fb881a92ff 0x145c3d443eb87d6 0x260e38886f49303 0x1eaa4c2c15f0335)) (q (w 0x181400049819302 0x245c37446058c0e 0x1ba628b84fa8c0f 0x19a44c3c7110c95) (w 0x20040af87d08cd3 0x186e30d86708fa3 0x16f2338c1370855 0xaa418149898796))) (q (q (w 0x17c44c5c4e909d6 0x263e24c8482931b 0xf72458c8b10d1d 0x8d42e649918686) (w 0x7aa4cac5151327 0x12642e449319262 0x1f742a78856932f 0x266e0e184fc9333)) (q (w 0x26762a585490821 0xd92488c3cd1221 0x1bd24cfc383013a 0x12c39d46f5930e) (w 0x268607083b2930f 0x1b724d1c44510d9 0x11cc33689a58dde 0x26a60e18224934f))))) (q (q (q (q (w 0x1b6a4d5c15f08e1 0x26b632c86db8e22 0x88a196c33b0659 0x116427349af8c36) (w 0x26ce37181969363 0x139a4dac13703d5 0xd0c2e749b7891a 0x19e4384869a9373)) (q (w 0x26ee28a856e8d37 0x20a2344c7090d11 0x123c2e149bd8a2e 0x270624784e0937f) (w 0x6624e1c7050d99 0xcfc13f496f92de 0x1a3e452868e938b 0x802452c46309cd))) (q (q (w 0xce413f49c78372 0x272e23085809393 0x99a4e6c9a508e1 0x1c342e149cf834e) (w 0x25e433c461d8c3a 0x103a33cc2770002 0x25ea4bcc4cb0992 0x3e24e8c1bb0382)) (q (w 0x98a021c0430492 0x72c1004215842a 0x17b40e582328403 0x275611f823093a7) (w 0x23d409549d78bda 0x27661a085c891eb 0xf7e1ef827d07c1 0xd9a1f0c6c10de1)))) (q (q (q (w 0x22e2378c3250aa6 0xd0c28648b98706 0x277619183b313b7 0xd9a493c549124d) (w 0x24da4efc36d0542 0xb5c1d94937898e 0x72c28949e18772 0x1c4431149e38b56)) (q (w 0x17a4454856e8c47 0x279629a85171153 0xe5c4f3c93f0e35 0x17f41de89e98bd2) (w 0x155c20849eb87ca 0xaec33c49ed8aa6 0x6242e449ef856a 0xec401f82ca93e3))) (q (q (w 0x187435549f38766 0x24f4200461d872e 0x1aae25882f505d2 0x1634256848f08d9) (w 0x188e31186ac927b 0x166415c80c10735 0x13b40c384e68d5b 0x1b7437786ae93eb)) (q (w 0x16b42d3832e8dbb 0x27de2d585f68ddf 0x27e6392810f0e95 0xe6a4fdc59f0b91) (w 0x12024fec58f077a 0xf8435f449d893a 0x1afe0e5850e87c3 0x1cb24ffc2410461))))))) (q (q (q (q (q (q (w 0x1cb63e5878f022e 0x7b4480c9010d4d 0x280e17a84dc9403 0x1a9a502c24d04c5) (w 0x1c861ab85e90e42 0xda2503c71b0bd1 0x9041314a09852e 0x1c3c388871a9417)) (q (w 0x1c462de870f8bd2 0x16fa341c68304ed 0x9f4164471b8e1a 0x1c5c4538400941b) (w 0x1a9e36086a68e2f 0x1c8604c82590e41 0x1c8a453c179039d 0x17a41148a0f8c36))) (q (q (w 0x284e14b83629423 0x198250ac2430461 0x7b439186618cee 0x23c10486778bd2) (w 0xd8c00e83668413 0x286611c8224942f 0xf8626e83e10801 0x284a50dc66103e1)) (q (w 0x22cc2f44a13942e 0x287612189529167 0x16f2446c4451119 0xa52303c4dd0c0e) (w 0x287e21d843d003e 0x10ea510c6b70801 0x148c4fd4a2388ca 0x56c1598486944b)))) (q (q (q (w 0x15f62be88fc944f 0xe6a514c0cd0451 0x24542004a2b819a 0x1a0413b491586ae) (w 0x28b6201850c8d03 0x17da517c5310a19 0x17a2518c4c10b4e 0x13042fb47178e2e)) (q (w 0x28d612685ce9467 0x1ac234dc69b04ed 0x38c1dc46b18d82 0x1b0650785e881c7) (w 0x2292507c09903d9 0x9443e04a378982 0x28e61e689fa8f83 0x120c24080410591))) (q (q (w 0x1b0636082249477 0xe62366c9550d99 0x8ba4aac5e913ce 0x110c27449e78482) (w 0x28fe1428882947b 0x17a2520c45709cd 0x6c0fd48dd91ba 0xfc16441fb83fa)) (q (w 0x291610785849487 0x24da4f1c55513c5 0x155410049378b4e 0x59e09281668403) (w 0x232a450c5ff1141 0x9b416148cb8b22 0xb0613682c08587 0x114a0b4c12502d1))))) (q (q (q (q (w 0x105c22a4453882e 0x148620d852088ab 0xc6218ec26f0639 0x9bc18d431984de) (w 0x59609281648637 0xa2a09ec1230279 0x4a4204428b84d6 0x101e09484068813)) (q (w 0x198a205c1290815 0x250c4a44663841a 0x27de2aa89f69287 0x23324fec3e513f9) (w 0x16a44ee48cd8bfe 0x25b62c8896c93bb 0x27aa355c6030d55 0x254c46449eb8b1e))) (q (q (w 0x24ce12889329193 0x27ba4bec12512f9 0x163c30e49ef84da 0x24561f389148c3b) (w 0x1c821f0c60307c1 0x151c10447218a8e 0x183e30780008413 0x2308c6110001)) (q (w 0x182c00046098c12 0x630680008c17 0x4aa306c6350255 0x18ec09546358c72) (w 0x4ae31e812a8c73 0x9da0acc64302b1 0x19fc13b463b8cf6 0x18f639185e884ef)))) (q (q (q (w 0x5622f4c71f0bd1 0x1c2436241598e0a 0x19ee38486848c87 0x1822322c7090c89) (w 0x1c2c31d46098e16 0x182e37e860a8c77 0x231ac6fd0c69 0x1b9431c40018dca)) (q (w 0x9de37282768c73 0x183a319c6b50c65 0x1ad4340460f8d6a 0x191e33a86468cff) (w 0x1022308c6750c21 0x9c4203440984e2 0x102e138840a880f 0x101a204c4150811))) (q (q (w 0x10542054407882a 0x19d625988cc8817 0x1aaa340c25312d9 0xfd4390468587d2) (w 0xdec1b9867e8d57 0xd6408482ec8d6b 0x24fc3518695073a 0x1b16503871d0bd2)) (q (w 0xcaa372c14503a1 0x1bf603f80090526 0x2862382c93f0d21 0x7d40e847098186) (w 0x1c2e16f84ea83eb 0x112e225844d11e9 0x1c7e119817d045d 0x22cc270472180fa)))))) (q (q (q (q (q (w 0x233610c84708e47 0x144a4b6c33913b5 0xe6a4edc50f0676 0xf1406185c311de) (w 0xa0c33c4a198472 0x9241324a47850e 0x292e49f8a069493 0x28b2526c3c50d59)) (q (w 0x1e41954a2d8612 0x294603f832a949f 0x144a529c5310a21 0x18443644a558806) (w 0x2966184851094af 0x29560dc830914a9 0x1c8a52dc45713e9 0xc241d94723891e))) (q (q (w 0x8d41324a5d817a 0x27ba530c1a714bf 0x245c3654317862e 0x298e38685c08d97) (w 0x1872532c20304c5 0xe6230ec48f0572 0x13ce2e0870909e6 0x982533c1810915)) (q (w 0x23c1aa4a698406 0x29b600b800894d7 0x29be143828313dd 0x1b5a36ac67f0da9) (w 0x295c2034a718c22 0x29ce24a88f494af 0x99253ac23504c5 0x29e60db8a77847e)))) (q (q (q (w 0x137253dc8b309b9 0x186c3844a7d891e 0x29fe24d84e88e13 0x13ce1e280c309e5) (w 0x2a0606083c50731 0x2a0e05e81b9045d 0x992542c20d04c5 0x14b42e44a87834e)) (q (w 0x1a6e34d831a9513 0x27a2545c2b9072d 0x1c5a4f4c4b70572 0xc0a38bc4b105ea) (w 0xf6413f4a8d85ba 0x165445b4a8f87ae 0xcfc4ec4a918a6a 0x2a4e24785bc93b3))) (q (q (w 0xe5c140830906c5 0xd8c03c832e952b 0x116421d4a9786d6 0x2a6614684c30aae) (w 0x139e151829f09cd 0x2a6e27582a909d1 0x28ba44ec4c71139 0x2a762d38551081a)) (q (w 0x131c54fc40d0901 0x149c190850c9543 0x1842551c5530b3e 0xbac173802f001a) (w 0xd5c034831d0d3e 0x80c53a4aa586a6 0xb9c01782c2954f 0x13044684aa985d6))))) (q (q (q (q (w 0x1b5e30986d691a3 0x17da555c28d06c5 0x2abe2638aad8aa2 0x2ac622082a30879) (w 0x28ea4e9c9d313ed 0x27de2068a9f05ae 0x2ace2ab829306d5 0xd8a55ac1d50465)) (q (w 0xaac46844e789ce 0x126427388d1854e 0x14142e544e78982 0x2ae606d8230956f) (w 0x2adc51d4abb82f2 0xb24003832a956f 0x1c8603f8720957b 0x122a44ec5511139))) (q (q (w 0x5c41184abf82e2 0x125426e4ac1847e 0x27d2562c2f11587 0x25ca4fac4c308b2) (w 0xf3c13f4973834e 0x299c24043cf87a6 0x2aa4344891a87a7 0x2aa645884e08d13)) (q (w 0x10f421d801f028d 0x296e2618a5a958f 0x2b26101836f0b09 0x2b2e2a584c70bed) (w 0x2b3618a809306b1 0x9fa567c45d04fd 0x10021c0c3850702 0x287a568c3c706e2)))) (q (q (q (w 0x9fa569c43b0542 0x99a56ac38d0716 0xb744454ad78426 0x16b4519488b867e) (w 0x2b6e2d68aca95b3 0x161a56ec21304c5 0xb1424e4adf8426 0x8c403d81d4893b)) (q (w 0x1042571c22d15c3 0x18443464ae5898e 0x1c7437b84f68d1b 0x168424f8a3495cf) (w 0x2bae2d08aca95d3 0xc5a576c8e90731 0x16bc2fb4317861e 0x2bc62d085f695df))) (q (q (w 0x23941cd4af3898e 0x15242be850e91cb 0x2bd64888a248afb 0xf8617a848f07c1) (w 0x2bde16f82d90761 0xe0257cc3d11449 0x16a419283f915ee 0x29f617a8a7c95ef)) (q (w 0x2bde1c08af715f1 0xb0a134c1a704d1 0x3413a830d0d1a 0xbac5528353005e) (w 0x1adc49d86a11106 0x3617a8401122a 0x143a13ac4a50b95 0x982161c50d14a2)))))))) (q (q (q (q (q (q (q (w 0x8e4279430d847e 0x9ce139828a89e7 0x29aa346c49f0b95 0x844563491586f2) (w 0x133c2de42118b0e 0x226429a85170ad6 0x1ae435d88a3122e 0x133e29a84010d6e)) (q (w 0xdb235dc5171231 0x9ec1ee49198612 0x1134099842694a3 0x16f4380856a94d7) (w 0x145c26784d109a6 0x69c26f44cf8a6a 0x13462c182610886 0x134e45b86b10735))) (q (q (w 0x2841b34701819a 0x14942864af9864e 0x276413f4afb8642 0x992468c49911a2) (w 0x188c08549d98312 0x2722311c0cd0736 0x115c10849c985ae 0x143a108c5f50be6)) (q (w 0x1bfc2b54afd8372 0x9f42518a8895ff 0x2a2618883548947 0xd8a580c31106a5) (w 0x73c1174b03864e 0x2c1e4748226960b 0x17262e4888b0b01 0x1bea584c61b044d)))) (q (q (q (w 0x61c2e546fb8c1e 0x160c1a0852e9617 0x2abe2d38aae961b 0x29ca587c2ab08c9) (w 0xe62588c51f0a3a 0x153c2c34b138186 0x288e2068a228b0f 0x1e600d80790011)) (q (w 0x2c56227845114e5 0x26fa4e0c4ad1381 0x32430849bf8b1a 0x16745154b17818a) (w 0x2c6606f82309457 0x1f743c881170e5d 0x10d621a819e9637 0xd061a083370a19))) (q (q (w 0x239606688e50801 0x268258ec3370655 0x16844cb49a18b62 0xcde19b8a4e932f) (w 0x122c24182d90591 0x2c7e08a87dc949f 0x299a590c8991141 0x16f2533ca9f081a)) (q (w 0x28b449e4b238ace 0x8c403d822c945b 0x2a2629f8a88964b 0x25f2593c0c30d01) (w 0x46c3b64b2980d6 0x2cb611c876c9657 0xdaa597c6350d15 0x38a598c36300f2))))) (q (q (q (q (w 0x194c0cb40e38b62 0x27040af89b29667 0xc0e16a83029367 0xb2c19f85ad0765) (w 0x1dc0044b3584fe 0x2ce60e88512966f 0xdb41b382a1052d 0x2cee1928512852f)) (q (w 0x2cd259ec3251671 0x13a259ac3b913c2 0x51c2204b3f8302 0x1fd40af88509683) (w 0x24c649882249687 0x9fa334c6690445 0x16a459e4b45851a 0x2d1e2cf85f6967b))) (q (q (w 0x2d2609c813112f5 0x13ea5a5c2df07b9 0x19143064b4d8386 0x2d3e4c184fa8c8b) (w 0x7aa5a8c6530329 0x10544bd4b538386 0x6dc1864b5584e2 0xaac151836a96af)) (q (w 0x2d6e09b840696b3 0x1102334c6690335 0x2cd200cc0170032 0x2cd61b68367051a) (w 0x88a5aec137109d 0x94612881bb046e 0x17da5afc40509f1 0x172a23ac4750752)))) (q (q (q (w 0x1fc0e8849f048e 0x1524291850f0a1a 0x120c16c848a96c3 0x13c02c872896c7) (w 0x1e5c025873496cb 0xbe42714b6596ca 0x2d765ae87dc96cf 0xd52155c2ab08c1)) (q (w 0xe3a5b4c0990a8e 0x29c010438f8426 0x1a9434a82ed008e 0xdbc142854306a6) (w 0xba402c8798814f 0xbd40f5865d0d2a 0x20b42a28257026e 0x29c3ec87c7106a))) (q (q (w 0x280448a40a78406 0x1d8412b8547011e 0x20c442787cd0fc2 0x7ac48089148f8f) (w 0x1d5c12b81370a8a 0x206c3e287d7102e 0x13240a487c7014e 0xb1c2fb80090956)) (q (w 0xc240dc82b30752 0x2802053c07f0406 0x1f1448a808f04ae 0x17dc264881b0eae) (w 0x1f363eb88170a8a 0x1cb2480c9b50e59 0x1a22480c90104ae 0xbd40068ad10792)))))) (q (q (q (q (q (w 0x1f943ee87eb0c06 0x24043d687d50fbe 0x1a8433086950d6e 0x150c1a986a90d4a) (w 0x1e62006c36f050a 0x343ac882d022a 0x12ac26487c70f9a 0xab40538abf0bea)) (q (w 0xe3c14c82a1071a 0x13c42338393064a 0xd0418481b916c2 0x160c0e883eb0406) (w 0x143c286807f0556 0x4543cd400d8a92 0x4543d540a78eb6 0x29c1de82ad8ed6))) (q (q (w 0x29e30182f50802 0x17f41c7c58f0e39 0x1f3c43c884504ae 0x17ec1c74689814e) (w 0x1f2c42c883d04ae 0x95c38e438f90a6 0x20a43e2858f0c06 0xe3c34488191046)) (q (w 0x240432f88df11b6 0x2b021c7c36f0a8a 0x1adc4718399017a 0x29e1de858f014e) (w 0x1f6c3f287dd0fd6 0x21aa344c1d10fae 0x21044278865014e 0x1324344838f103e)))) (q (q (q (w 0xe241ad85f70956 0x7441f5800d0586 0x2d8415585830406 0x143403f83090372) (w 0x15241a0836f0a1e 0x1e9405f8784801b 0xea453340a78ffa 0x2abc263835b0586)) (q (w 0x342a483410a1a 0xea455f81d0801b 0x28cc260835b0586 0x143403f8341001a) (w 0x120a006c5490a1e 0x8c21adc4c10936 0x624245838f9486 0x2d8c13f83230906))) (q (q (w 0x143c03f81d102e2 0xb0a344c5490a1a 0xe3a23ac50d08ea 0x1a2413d8475064a) (w 0x2d8c24584830312 0x143403f81d102e2 0x29223ac5490a1e 0x21408046898426)) (q (w 0x1a2400188b901ce 0x624118854907b6 0x8fc0c6468983a2 0x9ec13c8b610d12) (w 0x272c5ac83250546 0x7440b8835b098e 0x143c286807f0b0a 0x17d42a4800d0b02))))) (q (q (q (q (w 0xe3c244418d88ea 0xe3e0b881870306 0x62c24480370591 0x9e4192838f031a) (w 0xd6c23a84c71396 0x143403f81d102e2 0xde00685490a1e 0x2b020c6c2f505d1)) (q (w 0xe3e03f81d1075e 0x23da1d7c6031405 0xb0c1c784890312 0x131c4e5827b006e) (w 0x7440b8835b08ea 0x143c286807f001a 0x624118400d8a92 0x185434940378906))) (q (q (w 0xe3e4d7863c8587 0xacc2468aa91105 0xbd4301848b0906 0x1a260be819e8c2b) (w 0x1f023e2c8e10f21 0x132c0a647c184ae 0x29b23e3c1a1033a 0x1f360d0819f0072)) (q (w 0x1f1412c82550fa5 0x6c41068a770f9f 0x8ac2d581d491c3 0x23843df48f78462) (w 0x2c943e648e1841a 0x26be0b589018462 0xe9e1d38339065d 0x173c2e583430a59)))) (q (q (q (w 0x143c4ed8530936b 0x280e262819e9403 0x1102521cab10529 0x91c5714a678502) (w 0x26e64dc852c94db 0x120a554c0250171 0x26e42954abf893e 0xbdc17f88228a57)) (q (w 0xef41df878a9373 0x2d86364840895a3 0xae41734b6b8c26 0x2d1e2a98b4696db) (w 0x2dbe1dc89e10595 0x1f6a5b8c4c7087d 0x1f725b9c7c904ae 0x212a5bac7cb04ae))) (q (q (w 0x2dde568877b0796 0x103a4dec9bd1049 0x172a5bcc4c10986 0xa143eb4b7b8a46) (w 0x8ac03b88f696fb 0x1e4408887dc96ff 0x46c3ce4b818ee2 0x2e163b68b838e52)) (q (w 0x1ca25c0cb8104b2 0x9643a6411b8236 0x282c5c04b878ea2 0x6925c0cb8711c2) (w 0x145452c41a58992 0x25a65bb896894b3 0x2e1e3ce82590fb9 0x2e1a5c4c48f0f45))))))) (q (q (q (q (q (q (w 0x2e1e3948b81023a 0x2e045c38259163d 0x2e061218264963f 0x68a5c3c11d0f39) (w 0x1ca200cc0190286 0x4643944b8b823a 0x14dc45141198eda 0x1eac51a876c971b)) (q (w 0x2e3e2f783bd077e 0x2a3c16e891107b9 0x5c43c94b918686 0x2e4e2c685910f46) (w 0x121c24285a70821 0x13242d789ae890b 0xd6a5cac189030e 0xaac2c24b9782da))) (q (q (w 0x12cc27142ab8b06 0xc1413c83069733 0x1e9c5bd87a8860b 0x137a183c53d0a6e) (w 0x242c1734b9b888a 0x6dc54d490b86a6 0x130c4d84b9d894a 0x60c22e84ee9363)) (q (w 0x1e8429b83070f52 0x17224d8c4a51362 0x14f43d487a70a46 0x2e722e4c5330a6e) (w 0xaa42e487a10986 0x173a154c4a51362 0x13a22e4c5cb1722 0x1e844d8c4570986)))) (q (q (q (w 0x2e4629a853d0f52 0x12945cec24b0b91 0x88c0618aec973f 0x244418481b90f36) (w 0x2894286850f0776 0x1e8c231815f0a46 0x130426187a70f1e 0x13bc5c884c516f2)) (q (w 0x60c3c9876d09d6 0x129411a8247049e 0x17842ed85e30a66 0x6dc2754463973e) (w 0x118c18387a10986 0xaa615484a5173e 0xd8c3d383110f31 0xe5c4a4830916f6))) (q (q (w 0x1a4434a893f0bd2 0x2d942cc82b905d2 0x1314260878f0f46 0x263454d85f50956) (w 0x9e417782a9036e 0x1e5c1f5829f054e 0xaa625285cf0776 0xaa43cd83d51655)) (q (w 0x1ca43ce84a50b9e 0x287413242a98496 0xaa40db8a9b098a 0x1a5c17442a9894a) (w 0xc1e1f782b91522 0xaa625282a91739 0xe6a231c59d1625 0x115c3d044ef8572))))) (q (q (q (q (w 0x17ec2478a7a8bc3 0x28761c08b1c931b 0x11ba53dc57f161d 0xef43cd4a9182be) (w 0x62407f876c95db 0x163c2468a190316 0xfe459a4a198f56 0x173c13e8a2e961f)) (q (w 0xa5458789f70592 0x5f40b68ac70546 0x1fc0e6807b00ee 0x154426385a7000a) (w 0x2c4e0208479081a 0x11942e7818309d5 0x9f416a86fd145e 0x11e42d389f70592))) (q (q (w 0x241488293143e 0x10342a880411626 0x3fc59646fd898e 0x23ac05e8223163b) (w 0x254c25f8a071422 0x5fc0be816d0f1e 0x7443d5895d0bf2 0xc8c28683470a4e)) (q (w 0x1bf4162827f12da 0xa4c14880eb123e 0x169c3c98b130012 0x1ea43cb840d0aa2) (w 0x5c40dc804102b6 0xa54002832a82ff 0xa4c19380088dfb 0x9fc16286fc92bb)))) (q (q (q (w 0x28ec19480088dfb 0x257437e82790522 0x1040bf851313b6 0x154426385a708f2) (w 0xb1c0044041881a 0x6620bfcabd0652 0x127c51743298ca2 0x9ec146829102fe)) (q (w 0x1045b184830aa2 0x11e620685a7098e 0x1ec03b8b0f0529 0xd6c2324abd800a) (w 0x2af40048293143e 0x9fc4ed82c70646 0x131c0208b6308f2 0x287e2a8840d0b4e))) (q (q (w 0x1e4c5ca81cb158d 0x120c1ad84651432 0x2d8c13f89db12da 0x154420685a7098e) (w 0xd1c3d487ab0bf2 0xa541908aa30a1a 0xb241f78003007e 0x11e413f8a1f0f36)) (q (w 0x169c159804116c6 0x1e5c2068551098e 0xd1e0c08aa08083 0x169c02084798916) (w 0x66a020c40d098e 0x16442f44a1f96ca 0xa440bf84789543 0x103426385a704f2)))))) (q (q (q (q (q (w 0x2d8a23cc0410a4a 0x11e413f86fd068e 0x103426385a712ba 0xd1a23cc0410a4a) (w 0x73400443478b4e 0x154421e8ac7003e 0x1db43848698957b 0x1cc3ce80ff1106)) (q (w 0x1e5c140800900f6 0x74207fc58f0372 0x3fc002801d03fe 0x254c55e84370af6) (w 0x5f40b8816d0f26 0xb6c3cd8a410f4a 0xb1416a82d705b2 0x9fc5b183470566))) (q (q (w 0x144c0208525098e 0x3fe2a8840d0b4e 0x16f42df83bb1639 0x12340c581890e1a) (w 0x249424185fb1146 0x2af45cb816d0f4a 0x164420684c70b4e 0x1e4c3c887c50a8e)) (q (w 0x73c0e6807b00e6 0xa443cc80eb0012 0x144c07f845b051a 0x15442d3851508f2) (w 0x3ae3d58041081a 0xf4c37e83a91419 0x169c28684c71596 0x24148840d0aa2)))) (q (q (q (w 0x1434287895d00fe 0x10342a885a701d6 0x233c49b40eb8082 0x3fe2d38523093e) (w 0x16041af845b0529 0x15442868a1d1596 0xb1c5b180070006 0x3ac0b984c70916)) (q (w 0x10342d3804101fe 0x6ac30a879c8523 0x2ac40a087290f1e 0x2494148852504fe) (w 0x5cc5b1835b0f4a 0x3ac3cb82810aa2 0x131c2d3804101fe 0x2e545634291881a))) (q (q (w 0x120c5b1827f08b6 0x169c29281d1114e 0xc2068551098e 0x10407f80eb000e) (w 0x169c14884750522 0xa46020840d098e 0x2d8c13f828d02fd 0x3ac00184c70916)) (q (w 0x276c289804101fe 0x154420685a70522 0x10407f80eb02e6 0x15ec0fe8b408083) (w 0x14241958531000a 0x1e444e816d0676 0x131c2a880410882 0x2203cc173081a))))) (q (q (q (q (w 0x3fe03f80eb8dca 0xe5c50f86530d65 0xfbc598879d171e 0x12cc3cb879b00f2) (w 0x9fc4e487a5058a 0x14c422d84570af2 0xc2407f850f13b6 0xacc0b9815b025a)) (q (w 0x1e3c2d38181153e 0x16cc0b8816d12a6 0x131c2a884411726 0x1e6020889d081a) (w 0x3ac00281cd1681 0x13aa075c5510882 0x2d9c3cb40ff8552 0x6ac0ca86490dce))) (q (q (w 0x1e942ff84b30e52 0x1eac29187a901fe 0x3ac287851300f2 0x5b40b8878f12a6) (w 0x56c0b9818102f6 0x110409684430b4e 0x227420684c70aa2 0x103455f80798082)) (q (w 0x74207fc4c70b4e 0x25ba0b9c141172a 0x254c3948b650356 0x1104096889d0886) (w 0x120c24685510082 0x131c2d3840d00f2 0x19120bfc78f0966 0xb40b48205040e)))) (q (q (q (w 0x19840ca819903d6 0x6ac26f86f30ca6 0x1e4449187bf0e52 0x12cc0bf82170396) (w 0x143c0dc81730f1e 0x1ea4232827b0a62 0x110c233879f0f1a 0x22742a88441025a)) (q (w 0x1e942fd848d0082 0x1e424180ff0f56 0xb626385a7081a 0x1efc2a389eb0f39) (w 0x1e6424582b30f22 0xc8c3cd830915f6 0x9fc2a885250a1a 0x2d8c020889d08b6))) (q (q (w 0x10342d384c700f2 0x3ac01f8a1882d3 0x12cc0b481cb0f26 0xcf43c788c10f36) (w 0x2bec28681730646 0x9fc292896d13b6 0x1e942fd802d08b6 0x15440208441113a)) (q (w 0x122c1598b630906 0x103426385a700f2 0x1e41ad80ff0f56 0xd6a016c5a7081a) (w 0x3ae2d3840d00f2 0x131c13d85251445 0x116c13f40ff8aa2 0x143424f80ff145e))))))))) (q (q (q (q (q (q (q (q (w 0x10444e855100fe 0x131c03c8b630906 0x3ac016840d0b4e 0x116c24f8530805b) (w 0xb428789db04fe 0x227403c848316c6 0x131c2a8840d0082 0x16443d5402d8b4e)) (q (w 0x180443f40418f26 0x24d203cc94710b2 0x22b42f440eb8b3e 0x134a07fc593080a) (w 0x161a0b4c2530186 0x1b9c26e4173841e 0xd8c1518a1282ff 0xa46365842684a7))) (q (q (w 0xa8e0d8824b04c1 0x2bc201dc03b033d 0xa9401342a98992 0xee01d81a285b7) (w 0x65c1748a270f45 0x2d9425f82f71192 0xfac3c787290f2e 0x15142f0432b92a6)) (q (w 0x1e9a19ec7911246 0xd1e3d0802d805a 0x144a006c5a70019 0x154c59d435f8a92) (w 0x10de2cf8b7a8753 0x282a23ac4cb1559 0x2e3437f44798426 0x188a269c8a1095e)))) (q (q (q (w 0x12e446345798b3a 0xcde1ae83368b0f 0x227a1aec07d074d 0x16bc56043a787f2) (w 0x1856264892c8bc3 0xea2075c54901d5 0x16942fb43a98b52 0x19162938a388c47)) (q (w 0x2be2365c5af1575 0x16b424e455b8ab6 0x1b961f88a2a893b 0x10d237ec5fb1381) (w 0x12c41d744358be2 0x9462c88250875f 0x26fa35dc5f90d75 0xfd45b447098bf6))) (q (q (w 0x22761f68a888f8b 0x1ab244fc54f1489 0xfc454046ad87de 0x229e1f78a4c9143) (w 0x2452456c4b11589 0xfd456648c18a8e 0x231e29d8a6a87eb 0x2cf248ac53f1601)) (q (w 0x12c40c649258aa6 0x24b60948b54831b 0x2a4249ac4b116cd 0x9bc34d495d8b36) (w 0x23462d088d08d37 0x134a4b7c60314f9 0x9542bc44d38bfe 0x26fe2fc89e48af3))))) (q (q (q (q (w 0x1c5a303c5fb0c0d 0x16644f447178c06 0x27962d389f69383 0x29ca1f0c3e907c1) (w 0x105c58a49e98832 0x283620c8b1093ef 0x112a50cc1231691 0x12dc183444b882e)) (q (w 0x2636256898c860f 0x242a07fc4b501fd 0x16740b4490b87e6 0x26ce25c89b282d3) (w 0x133a279c59509e5 0xfdc36244cf8bca 0x17962d08ab687ef 0x16e02d800300b9))) (q (q (w 0x228202ec5a51429 0x17ec45646c58b1e 0x22b61f388c09143 0x24521fac53f07e9) (w 0xfa40c648c187da 0x245625c895c831b 0x15e24aec4b712dd 0x162c4df457987e2)) (q (w 0x1c5e1f4871692df 0x27924dfc3ef1381 0x12dc1f049c1898e 0x26362c6898c87c3) (w 0x26ca07fc53d01fd 0x175c26749b38bf6 0xbdc02782ea899f 0x1e2a1f3c3e7050a)))) (q (q (q (w 0x3924f2c8590222 0x109a072c003000a 0xa142144a15880a 0x20a4142886a943b) (w 0x288e0be8264943f 0x289e262814112c5 0x1192366c6cd05d5 0x1d32515c43d1562)) (q (w 0x238412a8729170e 0x28e65c5879c84ab 0x21fa12ac25504cd 0x24da520c86b088a) (w 0x1b5c2294a4582f6 0x1b5e10b895288a7 0x254e39d82f91035 0x1b5a526c24904c5))) (q (q (w 0x110212ac2550362 0x227441646d79486 0x145c41d4a43907a 0xae42394a6b906e) (w 0x29f62d5822c94e7 0x11ca540c1cb1401 0x12942e74a898dba 0x13de18884f69523)) (q (w 0x9d6252852b04e9 0x16fa54fc1810459 0x176424784050522 0xa462f385e30bbe) (w 0x17b40ce81f30459 0x6c4186419d8342 0x21e428b88748bc7 0x1e6c12c87da956f)))))) (q (q (q (q (q (w 0x8c401f80e69577 0x11142b640e7964a 0x154c192850c957b 0x2b0658f87ce957f) (w 0x38a562c5550a21 0x282c3c940e3858e 0x1db43a688e104aa 0x2b9424448e19706)) (q (w 0x28e44704acd890e 0x28e60e58a7c91c3 0x98a53ec5a50b95 0x16bc2414ae5841e) (w 0x2be62958a7c95e3 0xd9c1b682a11389 0x25e4149843e8543 0x46c3b649c5881e))) (q (q (w 0x17ac03a81fc8237 0x7260e4822d0456 0xa420fec2411709 0x2be2148c517088a) (w 0x61c2414afb830e 0x2c3e0d587289603 0x23f203ac0750011 0x1c3c35d40a18142)) (q (w 0x1702387c5f90b16 0x1c3447ec39914b2 0x163c45b88a30d62 0x1c3e29a870e94b3) (w 0x1e5a3e6c0e10f99 0xfe42fb4b11850a 0x2a961428aa49627 0x298e2c788a314c5)))) (q (q (q (w 0x27a44fb837b0ad5 0x70c0f64b158bf2 0xa561fc8294963b 0x173231fc5a70c7d) (w 0x168c4f88b2b8b46 0x2cb60b58b2493e3 0x1f5a598c3f91031 0x66259ac81f026e)) (q (w 0x2fc3bd4b3b912a 0x263e2d0898e967b 0x2b1a5a4c5a50459 0x1bd40ca4b5588ae) (w 0xd4427e46f589f2 0x160a5b1c42b03e2 0x24ca5b3c5490a46 0xae441e4933811e))) (q (q (w 0x166c1134b699036 0x95412b87d296f3 0x2cf60668b3c96f7 0x4dc48a89ad03d5) (w 0x70c12b8541080a 0x2d261218b48935b 0x115416983350da9 0x13f427c829d02aa)) (q (w 0x654213842b08e6 0x164c202815f135a 0x269436788fb097a 0x7ac32c89830cba) (w 0x95c2a281370386 0x263e260898e8dab 0x1fea4d6c24314f9 0x219a5c1c5970b26))))) (q (q (q (q (w 0x22c3ac4b858a8a 0x9545a947598132 0x30c066876c96a7 0x2db625b8b6c970f) (w 0x1d643a8808d0fb1 0x4dc0458760811b 0x44c08a873a8117 0x2e3609b8b528eb3)) (q (w 0x19460cb865105d1 0x2e3e24682b308e1 0x4dc5a8cb510c79 0x1fa409b88689723) (w 0x2e5e08b87a29727 0x2e7625f84b91041 0x2e7e3a381170f51 0x2e8639881170f25))) (q (q (w 0xc944f082a10765 0xa9c1d349e187f2 0x17ec550429f853e 0x16417642a784aa) (w 0x7ba550c4bd050a 0x9543604ba38132 0x2cde59b83668d83 0x4aa5d2c1c103e1)) (q (w 0x2e9e20d815103ba 0xfe43ce80991059 0x2d361888b4c9753 0x20da5d5c25b11c1) (w 0x218a5d6c5410a8e 0xbac17482850572 0x1f8c09b8862975f 0x24525d8c1990b0e)))) (q (q (q (w 0x72c5624bb3891e 0xa1425d82ea958b 0x17ec17c8722976b 0x1674583839a976f) (w 0x2ee61e3867e960f 0x1a0a17dc2fb1585 0x2bf2561c3c9078e 0xf245dc4afd8a2a)) (q (w 0x2ee636384088793 0x184a591cb230801 0x16f25ddc207040a 0x15a42df4bbd8792) (w 0x8d412f4bbf89be 0x2f0e4d2846e9783 0x1634391c4ad0e45 0x1cdc08b8798978b))) (q (q (w 0x2eec3414bc7905a 0x2f2e06486049793 0x12b42478bc3054d 0x2c2431e4bc38b22) (w 0x170c235839a9613 0x245c49f88fc979b 0x2f3e096819e91fb 0x89c476c8ed0215)) (q (w 0x25c3024bd184aa 0x2f560c280f897a7 0x5325ebca9b1221 0x4b45014017802e) (w 0xefc231414d82b6 0x9542cb89a897b3 0x167c29185cc9353 0x25c103897a97b7))))))) (q (q (q (q (q (q (w 0x4bc0f5497b8122 0x4240f84bdd840e 0x3145e54bdf8336 0x23b647682289797) (w 0x4d40978bcb0c19 0x194c508825117be 0x164431e861b0cc2 0x2445e94be184aa)) (q (w 0x7a447d819a97a7 0x9541138bd10cda 0x4d409789d097c7 0xdfc2004be582ba) (w 0x12e40af838e97cf 0x6a4506438f84aa 0x24c612a893097d3 0x4ac203851909f1))) (q (q (w 0x69c0cc45198d8e 0x154028860e97d7 0x2fbe03f81d097db 0x12645f8c4c109d5) (w 0xef406688fc97e7 0x95406688ff0b22 0xae437248fd8b22 0x5ec0c3848691ff)) (q (w 0x13b42538ace97eb 0x57c11144a789d6 0x2b3e20284fc89db 0x26aa5fbc535106d) (w 0x26ae25f859d0572 0x22fe45f896510c5 0x25962c6858f1085 0x21ea5fcc58b108d)))) (q (q (q (w 0x2ae25fdc5390a7e 0x188406a417582ea 0xbdc3eb40d58c16 0x9bc1ac4ab98e5e) (w 0x12842434bfd84d6 0x151c29f87e68943 0x2fe62c78bf897ff 0x30062c6858b10dd)) (q (w 0x26c2601c2850ce1 0x1282602c1890306 0x12fc40d44a182e2 0x30262568844980f) (w 0x302e25b84ad1045 0x30363f084570fc9 0x1d0a607c2af004d 0x26e64dc873505ea))) (q (q (w 0x2fe4425859510f9 0x304618886c497f3 0x304e25f84bd103d 0x24aa60ac58d10a1) (w 0x17ec429492b8bde 0x151c2a187e0982f 0x298e1de8a629833 0x306e25f84b31045)) (q (w 0xd24046808f0e99 0x7ee2f981fa811b 0x2d2e5ed8b4b086d 0x30762ca859910dd) (w 0x2422459c8b31731 0x24262a284bd026e 0x2a7e2f78247153d 0x6044f883a30461))))) (q (q (q (q (w 0x2b824f8c5ef048e 0x3fa570c5ef0302 0x2a4260fc137050a 0x27f2548c5ef048e) (w 0x2a342754c218572 0x2bb43d54a8d9536 0x237646e82e895db 0x9bc40489bf101d)) (q (w 0x2cee59d84289847 0xca609b83291769 0x1dda612c1b90d81 0x212a613c8190186) (w 0x14ec3c44c298b22 0x2643ed4c2b8ee2 0x31c33c4c2d9056 0x2a7e5708a9e985f))) (q (q (w 0xe2e493838b1695 0x30744218593108d 0x5be0b782309697 0x23562f985ef11a9) (w 0x307654d830309d5 0x3b2618c36f0175 0x173a619c003000a 0x93c2f783d90952)) (q (w 0x30a62ce8c288953 0x10da61ac7d110e1 0x22127c49f049e 0x220fdc92b03f6) (w 0x30de06d892b81ae 0x299a32dc65b03e1 0x2da423982ed0806 0x299e40d85f50be6)))) (q (q (q (w 0x1b062a081c30d81 0x1c8a61cc9c10b9d 0x2b4c108472385ea 0x17d42f78a4e95a7) (w 0x30ee2f78ae2949f 0x2fde5fd8bf71071 0x2fee24782f50c0d 0x110c19e895d0f49)) (q (w 0x15142a08346867b 0x2e460ad8b90868f 0xe625f3c2f317cd 0x2a9218bc39b062e) (w 0x2872552c93b0d42 0x2b841164a1d826e 0x17d42f784e90302 0x21e42c6886c95c3))) (q (q (w 0x212c2cc8872987b 0xddc2b8496592ca 0x300e2a38c02987f 0x310643c858f1089) (w 0x310e410848f1045 0x306441885450fb1 0x20c429f8866988b 0x57c539496792ce)) (q (w 0x70c18884fc94e7 0x31260c484e8988f 0x17d42f7817d0905 0x14345f7850e9897) (w 0x15aa626c5f30bde 0x10dc18d87a906fa 0x3d4202841f0d3e 0x2ac403687a10c22)))))) (q (q (q (q (q (w 0xeec54789bf0736 0x172c2e784030a2a 0x15c2468473025a 0x26ac15c8b5100a6) (w 0x17bc3d1815f1192 0x1e3410b85f50be6 0x194c45b86b10f2a 0x269445186ff0c7a)) (q (w 0xc6e25f859d0bd2 0x183a20fc5f30c51 0x17cc569462981a2 0x26d2569c4570bea) (w 0x141c53e4c4f8bde 0x30e46274c51845a 0x33c3144c398bde 0x11fc23b8c508c53))) (q (q (w 0x18dc10544778bde 0x6e45dd867688ff 0x2b4c1c482108c6f 0x54c538845495a7) (w 0x109415e82f30272 0x2a845da83f501fe 0x1b3c34a8405050a 0x12f438e86a30bd2)) (q (w 0x19e20a9c5930a7a 0xadc17981390616 0xfd407f8353057a 0xa141bb8aa1176a) (w 0x1c7435185e90d2a 0x4e629b8593097a 0x28a2179c3a10b9d 0xefc35643f582be)))) (q (q (q (w 0x57c54486e488ab 0xafc1ce46ad8972 0x16f2514c5990196 0x92c13148ef91de) (w 0x2a260bd8c3a94e3 0x2a863d385410f21 0x313e2a0853d0fc1 0x2e166278b850fcd)) (q (w 0x2612628c1c307e9 0x20944378059026e 0x1ffc3d387e710ce 0x61c4da4c53973a) (w 0x315602c8bb0936b 0x21ba62bc1371429 0x2e0e5c187ff0b36 0x196a62cc61b07e9))) (q (q (w 0x218a62dc09900b2 0x31763fd87e3171a 0x113415c897d08e5 0x1fbc3fb88010026) (w 0x109c13581c5037a 0x3fc0f58b5303de 0x1c744e188df026e 0x4e2028a070db6)) (q (w 0x4c3e98a730fad 0x4e50386db080a 0x1fe43d08c510fc1 0x237c6298c5d0026) (w 0x194c50388eb0e3a 0x2e145ce8b830c7a 0x6f61fc8bc68027 0x1fcc3c98a738132))))) (q (q (q (q (w 0x317e09b8b5303de 0x1641fc8139178d 0x1eb43ea87d70fd2 0x317c3c887db0fbe) (w 0x317e04c8bc68273 0x1f844208a731639 0x317409c87f90f42 0x237c329801318a6)) (q (w 0x2e745c1871d0c7a 0x2a7c57c4013970a 0x2e3209cc5ef0486 0x215442787f511be) (w 0x2e74009871d0fba 0x9d2009cb83170a 0x4e4009894b0496 0x17bc53882030426))) (q (q (w 0x16441041398e5a 0x109c484840501ea 0x234c1338443034e 0x270c2f9839307f6) (w 0x2e145ce8b830e3a 0x317c0f840f5826e 0x1e8c42181c307f2 0x70c3f74a738ff6)) (q (w 0x2f1c28a8c0309f2 0x109c22188d30b06 0x4dc07a8a73080a 0x1bdc4e188df0be6) (w 0x2e145ce8b830e3a 0xfe40a98bc681eb 0xae43c887db00b2 0x57c2028bb308e6)))) (q (q (q (w 0x1f543eb87e30fd6 0x1b6c07a87d30f5a 0x2e145ce8b83140e 0x18f43298c530abe) (w 0x3d65c28b9d1706 0x54e0e18a75071d 0x1fe43f0886310ce 0x298a3d6cb83170a)) (q (w 0x21cc28b8a7314ea 0x2e0c38e88df10e2 0x11cc1ca84fc94c7 0x1bdc0af81c31422) (w 0xe5650386db0e3a 0xc5c2398b2909f1 0xae41028569077a 0x1ebc40088030512))) (q (q (w 0x24fc37b83950fde 0xa741358a070db6 0x109c0ab841701fe 0x4dc38e89c3080a) (w 0x13e40848980862f 0x70c0cd8a1103e2 0x1c7437b88df02be 0x6f22b4c63d0ca6)) (q (w 0x15a43f787f3183e 0x4dc5318405062e 0x66a0decb83173a 0x71c3c88a1900b2) (w 0x11cc27c82bd03ae 0x1fac0af84050a2e 0x1f543eb87e30fd2 0x1bdc0de87d30fbe)))))))) (q (q (q (q (q (q (q (w 0x194c50386db0e3a 0x314c5ce8b830c7a 0x194c3d680f50026 0x2e145ce8b830c7a) (w 0x1e0c08887a281eb 0x17cc5868ade837b 0x4dc50a81bc838f 0xaf65ce871d1386)) (q (w 0xfe43c888a70fb5 0x101421282850fb2 0x1f5c3f187eb0ee2 0x24fc38e89c3057a) (w 0x1e8215ecb9d140e 0x2e1415e87810222 0xc5e2c98872857b 0xaf615e85698b16))) (q (q (w 0xfe43d388a7108d 0x270c49f8a1d106e 0x1e1c2c6871d140e 0x219c412886f10fa) (w 0x71c22182bd0fce 0x2e143968b9d08f2 0x124c22a878a8f5b 0x1844118868303fa)) (q (w 0x2f4092815b02c2 0x11cc236806d061e 0xa2415c89bf0736 0x101450386db127e) (w 0x1dda0b0cad104d6 0x124e3cb830f8222 0x282c0b0c5ef02c2 0x24223ecc13701fe)))) (q (q (q (w 0x1644c4883512e6 0x1de4535883b088a 0x110c2fa88390f32 0x66c0e2897c8ef3) (w 0x170402c84f90476 0x2ddc3cd844d0a2e 0xfe4424884b0ef6 0x105c60f82890ef2)) (q (w 0x1c7437b88a30e1a 0x9ac202863d0ca6 0x124c11dc13701fe 0x4dc07f829d0fb2) (w 0x24a23bcc4171416 0x1fac28b84f90372 0x17bc20287790fd2 0x1c7437b82bd0f5a))) (q (q (w 0x282c0de8b85173a 0xaf6396813901ea 0x145c1e58a750b81 0xaf4434886b0f02) (w 0x2e145ce88a30e1a 0x4e407a8a0b0f5a 0xaf609c85690e5a 0x282c3c388a70f4d)) (q (w 0x1de62c68a07127e 0x1e9c1bb82850d55 0x1de442383f9106e 0x2094437887d0b1a) (w 0xaf43f3887b10ce 0x1cb45ce80f50f5a 0x15b207ac139170a 0x21cc28b8a791346))))) (q (q (q (q (w 0x228c37f887110c6 0x99215ecb85173a 0x1eb612087799512 0x105c07f829d02c1) (w 0x1c744e18137084e 0x2643cb4161880a 0x58411d8b31102e 0x4dc0f784270f5a)) (q (w 0x2e7438e89c311be 0x4c15e8405170a 0x4e407a82030426 0x2b843f241618e5a) (w 0x15b40bd8443088a 0x1fac33185171876 0x85c09c81610fd2 0x3d410182130026))) (q (q (w 0x1cb45ce88a30dfe 0x26dc4324161970a 0xc1c0c6871105de 0x210402c82b9077a) (w 0x110c41883f90f42 0x145c4b7856d06ee 0x584434881f10d6 0x17a437f8695057a)) (q (w 0x2e145ce85f51146 0x80c10980130272 0x4e42b4872d01ea 0x8ee2f7871e82c3) (w 0xfe441b80990f4d 0x8ec05e84ef108e 0x6e43d687870796 0x237c49f81eb03de)))) (q (q (q (w 0x4dc2c6871d140e 0x219c412886f10fa 0x84c00981610fce 0x1cb45ce80f50406) (w 0x30ea009c139170a 0x1fd43be815b0482 0x2da41ca88a708e6 0x24fc36d879d107a)) (q (w 0x10144168a0707f2 0x213c42c8c1f0b26 0x206c42887dd10aa 0x2e143968b9d0026) (w 0x31643d540138272 0x101415c84730dc2 0x1fac40181c302be 0x2f1c62d87aa81eb))) (q (q (w 0x70c07a884b07f2 0x1fac09b880302be 0x5864f287aa81eb 0x20a443980f508f2) (w 0x2e742fe886b10fa 0x3d603c85d3170a 0x1e7402c8beb04cd 0x110c21386d30ca6)) (q (w 0x213c09b8405038e 0x206c42887dd10aa 0x4c03c821301ea 0x1cb45ce8b850272) (w 0x3d608b87408027 0x84c4da41398f46 0x17bc126826304ca 0x1e4c1df8168838f)))))) (q (q (q (q (q (w 0x31443b941698eda 0xae40e3816908aa 0x281c49f88eb0e5a 0xfd43cb423b9706) (w 0x4e411d87ef0386 0x1cb45ce8a0711d6 0x11543b8423b9706 0x8ec3eb8791038e)) (q (w 0x2e0c5ce8a07127e 0x9a211dc72d0272 0x16417a86510496 0x57c15c8aa10fca) (w 0x1f4c3eb821312a2 0x8ec29a85410fd2 0x8ee3968139173a 0x1fcc134c3d511f1))) (q (q (w 0x9940d38b650b0e 0x1e4a15ec5ef049a 0x28aa183c7730222 0x8d45a9812d04ea) (w 0x54c1c782030426 0x17bc15e83070386 0x4c20985f50be6 0x1c7446f823b0272)) (q (w 0x1cb45ce863d0ca6 0x4443b843959706 0x4e41ca8791057a 0x2e7431e86530476) (w 0x2c7215ecb830e5a 0x1f6a1cac1530406 0x2ffc2a08bc707f2 0x8ee11d82bd0ad3)))) (q (q (q (w 0x1ea44c0897f158d 0x54c1fa82030426 0x1cb42fa85f30386 0xba417b8730857b) (w 0x1fbc39682b900b2 0x228c37f82bd0f26 0x17a434a8a0711d6 0xef43728790857b)) (q (w 0x1f4c3eb87eb0572 0x281c49f8139057a 0x4c209872d173a 0x303215ec23b1706) (w 0xef428a844317f6 0x1fac109841f11a6 0x2f1c3f487d70fc6 0xaf45ff85350a82))) (q (q (w 0x10743968b9d0be6 0xaf611d8b830026 0x7400a8c3106ad 0x110436b82030502) (w 0x29cc04c812d163a 0x210c1fc8bc70f46 0x17d42f987fb0fc6 0x2e7438e86a311be)) (q (w 0x1ea44c0856c803b 0x1645438586883f 0x8d45638443083e 0x54c11182030426) (w 0x17d42f9815f0386 0x23ac45186ff0e5a 0x54e31e8653140e 0x2e8220fc1170e61))))) (q (q (q (q (w 0x70c5f0415382a6 0x20743cb882902be 0x54c3f788050f62 0x8ec15e801d173a) (w 0x1cb420980131706 0xa0455c82ea82a7 0x1640cd812d0882 0x1f4c3eb879102be)) (q (w 0x194c34a801d02a6 0x17d42f9863d0bd2 0x4c209872d173a 0xaf42b482bd1706) (w 0x98c1098afa803b 0x54e12185ef04ca 0x7411dc23f0ef1 0x69c5248786803b))) (q (q (w 0x1e9c02c85870222 0x20945ce863d0ca6 0x7443787ff1706 0x69c32842bd8e5a) (w 0x21d411a82f504c2 0x33415c821117c6 0x211c109838900b2 0x14ec1fc887b0f4e)) (q (w 0x1ffc0af82bd175a 0x104c3968b9d1706 0x21bc41287e70026 0x4443d34211803a) (w 0x7410887ad0f0e 0x164c1fa879c803b 0xe52108c8550386 0x1fd4108883d1752)))) (q (q (q (w 0x281c475871d11be 0x1cb45ce88510b26 0x7442a87dd0a82 0x2544436401d8476) (w 0x57c583421190e6 0x1e1445a87fd0186 0x8ee39689510726 0x8a215ec9511045)) (q (w 0x11540e186b30c36 0x20043c487d1019a 0x8d456e89490fd2 0x174c15c81c70476) (w 0x180c30085fd0422 0x71e00e8603057a 0x1e44a0821311a5 0x17cc1c983fb038e))) (q (q (w 0x180c2fe8013083a 0x29c47641c7803a 0x70c5e38099140a 0x1ff41fc805902be) (w 0x25443f288450f4a 0x93413a40a78426 0x264c5e8423b8bde 0x1e241db80bf065a)) (q (w 0x128c165823b01ca 0x1b5c4888003000a 0x26432d812d1562 0x1640e183f9178e) (w 0x2004424894b0fa2 0x17bc05389490fd2 0x1cb45ce85f50be6 0x17f410885d50ba6))))))) (q (q (q (q (q (q (w 0x740e386030c02 0x180c15e84130026 0x2b4c43c40a7803a 0x3962fe860300f2) (w 0x394053895110e9 0x7400984130c06 0x1644a188d2814f 0x136c18882e9105a)) (q (w 0x269435889ab073a 0x8a4336866f0d2a 0x174c2f982b90186 0x2fc47641c782be) (w 0x2ea43ce805904eb 0x214c3be81c7107a 0x174c1098951140a 0x299a0e3c1c302be))) (q (q (w 0x1a544d2819b025a 0x1641fa866d11f6 0x57c40d83930f3a 0x8ec13a877c857b) (w 0x20f45d4879d00b2 0x10740e3894b057a 0x70c0af881b0ba6 0x2b4c42941c790aa)) (q (w 0x8ee42c80790bf6 0x21443ee87f5038e 0x104c3968b9d014e 0x392053c01d0026) (w 0x4c053801d02a6 0x54c11d40e58826 0x4c00e80a701ca 0x148c62640138826)))) (q (q (q (w 0x29e1bb88a8803b 0x1dea072c24d1125 0x1ea20a9c79b0222 0x29c5c987e91746) (w 0x29e462871d11be 0x218c4368abd10e1 0x1cb462a831a838f 0x1ff455e88008477)) (q (w 0x8ec3cd42758ff2 0x2ec45a88b3500b2 0xfe40e3827502be 0x14540d380a7178e) (w 0x281462682650406 0x194c45186ff049a 0x23143968b9d0c7a 0x1e12053c40f003a))) (q (q (w 0x5a402c8455031a 0x281c49f84930572 0x28720b4c5e90d2a 0x1e843d287a9088a) (w 0x313211dc8c50f22 0x99c1bb82031376 0x2ec40cd81a71726 0xc1c0af823b00b2)) (q (w 0x228c37f840f0e5a 0x18f4329871d1386 0xfe45e38493118a 0x29c0de816902a6) (w 0x103c00e88c5173a 0x29e396801312a2 0x8ee45d85ef04d1 0x9a60de859b060d))))) (q (q (q (q (w 0x29e053823b8476 0x252407281110f11 0x7405386011296 0x1d0a00ec013081e) (w 0x2e6449180a7822e 0x192447d86e70bd2 0x4b45b289b90332 0x69c5638a2b0886)) (q (w 0x92c13182650426 0x1cb45ce85f50be6 0x1f6a072c951003a 0x29c215ec8490a76) (w 0x57c3a042cb8426 0xcac0cb81170e62 0x9940d3818716ca 0x17a432986950496))) (q (q (w 0x2e742fa85ef0c7a 0x44461543078e5a 0xcae491824d0637 0x45c30b8b990e85) (w 0x110c05e810b0c4e 0x2c405782b101f2 0xe0c14683690112 0xc6c2f984a9151e)) (q (w 0x26e418285cb0a0a 0x23e40c2818716ca 0xcac1318265034e 0xb2c18389231186) (w 0x1cb42f7895101ca 0x1e4a00ec01d0026 0x1c9a058c7a30b36 0x72072c111022e)))) (q (q (q (w 0xb2c4a5401d8476 0x210200ec01d12a2 0x7ac59a813709de 0x1f5c27787da8477) (w 0x237c49f81c70476 0x228c38e8a070dfe 0x1ce20e3c8c5173a 0xac63cd823b822e)) (q (w 0x71e0e381390b32 0x51c157801b0171 0x2b1c5158a7b08ca 0x6e428a8507038e) (w 0x26b405e83a300e2 0x61c4ea83bb1692 0x84c53c88f902f6 0x17bc13182650406))) (q (q (w 0x90c39685f50be6 0x12945468a90828f 0xe2a0e3c5f5036e 0xabe291843713e2) (w 0x4a165cb0f0f49 0xaba0a3c01d028e 0x71c4a5821308f2 0x4c00e8243028e)) (q (w 0x51e0db8ad6803b 0x21fc3c48b271091 0x6f20e3c80110e2 0x18f432980e51192) (w 0xabe3968b65173a 0x1bfc475856d038d 0x71e45d88a3140e 0x71c182c31b1245)))))) (q (q (q (q (q (w 0x14540028b41052a 0x17bc5008c4d03a2 0x1cb45ce85f50be6 0x2740e842958406) (w 0x17cc2f7851106d2 0xe6461387ee860f 0xdbc1838309137e 0x14542008153037a)) (q (w 0x281c0e386b7127e 0x22ec1018b9d1146 0x71e1fd8969060a 0x1e243d480bf0d01) (w 0x6f461f880110fe 0x228c50386ff11d6 0x16344f24307973a 0x230c18380b1037a))) (q (q (w 0x10bc0e383f9178e 0x2a6c1778443052a 0x6244b184eb09d2 0x80c0db82650492) (w 0x1cb42fa814711e6 0x1e20e3c01d0026 0x51e00e81c7028e 0x98c0e3c18315ad)) (q (w 0x17f443c42958426 0x161c41043078c06 0xe8c080431b8fde 0xe7c07e432b81f2) (w 0x2040e88a530756 0x9740c2832b0106 0x17cc2f78a49149a 0x394165432b87f6)))) (q (q (q (w 0xcac134872d055e 0xc1c14a80131186 0x21b2157c01d028e 0x218a195c7fd02be) (w 0x11ac2218423087e 0xa0419584e11732 0x65c09682e905d6 0x194c34a81990636)) (q (w 0x228c31e85e90dce 0xc6e5ce85f50be6 0x42c08b81e90e5d 0x7a6329862b0332) (w 0x208c4368c211089 0x1acc37984e310f2 0xf6c07e80bd03d2 0x110c232827904f6))) (q (q (w 0xcb64dc8307173a 0x1d043a489b30e85 0x248c08b838b8e62 0x69c4dc8b650636) (w 0xfe445d83071492 0x6f40b48152872b 0xe5418288bb173a 0x1cb414a82af07f2)) (q (w 0x51e00e8147060e 0x54e3f5853b10fd 0x3920b4ca79028d 0x84c13181fd08f2) (w 0x98c07281fc837b 0x1c8c3d242959416 0xc1c3cb87a30f56 0x1d243918742855f))))) (q (q (q (q (w 0x45c18387350e82 0xdbc1b442af855e 0x10ec36184010a16 0xa4c0f4832d077a) (w 0x23144918153057a 0x25940e7809f055e 0x17d406f80db07f6 0x26e42f98307173a)) (q (w 0x1eaa196c0bd16ca 0x3941cac7a30b1a 0xe7c18282ae873f 0x614118822d065a) (w 0x69c0de823f02f6 0x4c39685ef14ee 0x7600e8169028e 0x14ec58480bf0f39))) (q (q (w 0x1e442b82350efa 0x1f7456b82651492 0x25440db81478fea 0x5a63fa815f0b36) (w 0x215c4a5853b0635 0x1cec4a98437009e 0x24740d3824b030e 0x21443fa859b1036)) (q (w 0x13c4d941bd90a6 0xabe40d873b12a6 0x6f442c8147034e 0x166c0af816910a6) (w 0x4c3968b9d0fea 0x4e00e87dd10a2 0x20f45b4859911b9 0x254c02e804f0746)))) (w 0x23e40bd853b0e76 0x98c10988571296 0x24744a8824310a6 0xa3c81b0bde)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(6,9187577560622870315190),(9,579423342863010030449194680382),(11,126456052375695),(12,74357719596934550540116103),(14,579423342715400037513869115454),(22,129208119345182),(27,75566645434563578962460826),(29,1071953480082833547),(32,138550948356126),(33,86321998758027),(45,1425551),(46,139100771664026),(56,14832328853),(58,85222285721734),(60,16913465473),(67,1053905541636317214),(69,69518842685763405895426071),(70,819738700904062999),(80,968375087236792467),(83,131948912320543),(88,128655343706142),(106,1825580289944514897476308764278790),(113,8670969634171383144587),(114,10469777439),(115,75565907420664551783612572),(116,119859250954395),(117,1139547611231699122),(122,128649974784031),(127,316947410622438425180156444710),(140,10469228569),(141,10469777438),(149,1819509228529057826),(156,15704342625),(158,10847144907794660253702),(163,344402811347561668339184067016331450834991),(166,1085464278963937319),(169,1135043457754038391),(172,127243279689435022388150280),(176,16912711804),(178,1342104577880973322),(179,1342130966160039946),(183,1126003273486254219),(185,136904768684215),(186,9224218816400803995787),(191,124524082295756912920952912),(198,12322934001327489499150),(206,465521978879489530049099808910),(210,1058448728514674830),(227,16711655577),(228,6936818046012461760659),(231,1094477525801844870),(244,4828359080819496095889689301670525691352006670),(250,837771247530205330),(253,67404551261561588951695506),(254,12685107230),(256,1094477526070509718),(260,21270122686145037905733796470563684377),(264,128651182866538),(266,136352059801752),(285,119853277724703),(295,1139547611231772829),(296,11585118260682304167978),(297,74357535124988017478656210),(298,516155),(308,1053944577856069729),(313,12027736546106740891654),(314,62478746433753490595119764931848126520),(315,14794739153262386675778),(325,12027736546106405347334),(328,2535600816706752625042968336105510),(330,12550864993),(331,74357424408490929508499590),(335,1094495120404390089),(336,74357129256082150528745622),(337,16980050095),(339,128150749096656005726191675),(340,1139545961427353775),(341,9187586568372216447160),(342,138548666663009),(343,309519165923784793425858396207),(344,14630527066),(350,1117012566570098778),(352,12175256455500821782538),(353,101251891319779729364008998),(357,131944684052510),(365,13355786374),(377,76473782525634272380412092),(381,911162559152462536124746440781),(385,14027415752),(387,138554572284001),(390,12550865072),(391,85768417165343),(395,1135035757280321651),(396,12470404365078758055954),(398,12470512453668838203410),(399,67103463635411935287623830),(404,149741357162420583207272396914399482601486),(405,8855491099955487432747),(411,119861331779735),(414,7464503669212858717691932341559326),(416,9224480055968940105941),(419,129200602669086),(429,1126032413766205610),(430,133055739748507),(431,9224493566767822160050),(448,136903762043084),(449,119311441690777),(453,41875550224941882785300020010412015630),(455,2596450522304259152287012330291247),(458,138554169581598),(467,1094495120471548102),(468,1094498968963571890),(471,13577312604388730871887),(484,122408351372412926619615298),(487,121510733349021),(489,1126030764498763978),(495,138553297944732),(496,309519165923820841466545766479),(499,826977195503139602116999766033),(501,95),(506,6368978705258333407274873697722399),(507,1427413770109361527243751217473391537794039839),(515,194620672491619),(516,194621209362531),(517,194621209395299),(527,102261091418143),(538,9113741038131101425834),(539,1139547611231781052),(549,299613227610234533880162320418),(553,297137347494842340577020018722),(561,104575551798932480008347677),(570,1126033513009365167),(571,626471110792936162189393756347),(572,136901748301977),(575,36271464193987385898582040),(578,8781713157805858963626),(587,307042076882518956593744773186),(590,9335124487216131956941),(592,9224444022772465221819),(595,9187564047073665482928),(615,20771662187727206311753767545383616574),(616,61149538735237690159718779691048222828),(617,302093943871829718097587798078),(627,626472017708697830293858042057),(630,777463220856599546766528233519),(631,856691383371008017142481805338),(633,517286693199637728055689100903967705489437),(635,916112505662633731795905634391),(652,4505254168279410262986759599231154560161873954),(656,13724936103172250435636),(661,9224489064268780372156),(685,8966117537701804040339),(700,27808651491856696255627278),(702,5071218968503064172673080587862166),(707,91277847263391892245962766),(740,9335178530960275210428),(752,15772115098),(753,12550865071),(754,5132051340522759500811255714250940),(756,128150859795137595272052798),(770,14351864145614343323654),(771,2535603292889062664220725840937040),(772,14499438098204019736582),(773,14647012050793696149510),(774,1747451634491129890),(775,14942159955973048975366),(776,15089733908562725388294),(777,1842027226665910306),(778,1062978718233223343),(779,3481969),(780,3514655),(781,3547451),(782,21270183513565901537836806884918157372),(785,1139545961628680379),(786,2547999),(788,122407096840672632358789126),(789,3547423),(793,3318049),(794,1787984031137464354),(795,37361631695211319382272823383678251413035498618902),(796,1805998429646946338),(797,14499591248083033849922),(798,130568711434366853621465150),(799,1094505567107137719),(801,3187043),(802,1139544312226996437),(803,3350827),(807,91580853751795062737190974),(809,3547439),(811,3088695),(813,19608344156405100255370743221156233230),(816,3547447),(819,3383611),(820,20272958154299069681152071912466464782),(821,3039547),(824,886400735498758529246915125295),(826,13577348635934796931113),(827,21270122678717397669908921531949793302),(828,2028448957264014187361744988487686),(829,3187015),(830,747749032988717620942231429162),(831,14942313105852063088706),(833,15052993570294320398402),(834,34155733486843123370377230),(836,1071960626975596710),(838,1139548161054695612),(839,3088719),(842,3481935),(843,3514703),(845,282280555275775397087943393298),(848,3383639),(849,3449175),(851,3514711),(853,316949526353235657380768178207),(854,2474718920435988054436622388027423),(856,3514715),(858,122408203798455938494070850),(861,14020088512500852293692),(863,75566940623010503427842231),(864,2596450521397675468040482706612250),(866,12765709898993713274909),(869,1058449279075721355),(870,108505151017491535271346190),(871,3481959),(874,163354646046384696539016463816118745096239),(876,3023211),(877,3416427),(878,2974043),(881,3023151),(882,12765561280205473407007),(884,916113412504594915006008148018),(886,128654538301536),(887,1130532713315066002),(888,8966117539351138853014),(890,1360506089663693382950563239635904559797583910),(891,3449203),(893,13761568335255637671942),(894,13577366650333239574576),(896,174244844984052921713000847470588403867679),(897,106692426492474328196251704),(898,2842959),(900,14020088508102268911676),(901,8892402621749313249456),(903,309521584070634995852744572988),(904,21270183535852147602715405446500024382),(907,302093037066712479041694851134),(908,3383659),(909,124524082349806706056069180),(910,126941933975522966097346622),(911,137451504287898),(912,137453114974355),(918,1425454),(940,253977),(991,12215238719),(992,102266258841655),(994,12617969311018801094687),(995,6715407572583371096198),(998,71939166783244619765596315),(999,12483739711),(1088,95665095704625),(1089,12322934001327489499206),(1090,15435964527),(1091,13208400242012188368963),(1092,13208400242012188368931),(1093,14832836817),(1094,108203325476542386793103430),(1095,131956831797359),(1096,747749031476021552104815714321),(1097,1974460),(1098,2941231),(1099,1117019159009239136),(1100,3449209),(1101,837722313356206107),(1102,12618090910408166268950),(1103,136905573990583),(1104,13577366650333038239821),(1105,124826313791197365041610814),(1106,74962293218737005958660296),(1108,21270122686147456569133365357963624504),(1109,131947905556510),(1110,12618009843415447429145),(1111,124524082331790108523298872),(1112,3023183),(1113,174244844984060354189382573582620943581231),(1115,129359785614752224446758974),(1116,74357129229054504644845703),(1117,128657491705979),(1118,136354878636151),(1119,131957100691567),(1120,12618090910408166268998),(1121,136353804632183),(1122,136354878374007),(1123,108203325463027739284398121),(1124,747772005198944158732723142670),(1125,14020088512500382261301),(1126,7342534367140935344304050072412187),(1127,139105000128683),(1128,1139543212648243404),(1130,9335174031209878143154),(1131,1126030764230295767),(1132,103914385932318),(1133,3514721),(1135,3449143),(1136,516126),(1137,3383643),(1138,174244844558082705350558819595937806508063),(1139,1135026965348048954),(1140,2842939),(1141,3416379),(1143,104879037781068981967093852),(1144,1548472),(1145,184),(1146,247613398103517356856889901090),(1147,6936818044912077586578),(1148,16980590812),(1149,3481903),(1150,38093887980256072224268090806827256556825392668703),(1151,104576031414278396255363103),(1152,75566645222872955261149354),(1153,86744781268204455561838614),(1154,136351656632398),(1155,117659958960158),(1156,2596450517770307569268298883653646),(1157,2393596706639118028016075976294470),(1158,1540271),(1159,2072751),(1160,139103053766856),(1161,1117010367546597430),(1162,13355929156955920621615),(1163,3416445),(1164,9076798001593164415059),(1165,14315123807345938333762),(1166,2072752),(1167,136353804115998),(1168,136347428249630),(1169,136351656632350),(1170,73450582456316567458594962),(1171,1139547611231617208),(1173,842259452384067718),(1174,3652689535766555082758),(1175,136351656632416),(1176,2474746143630839403718395256160282),(1177,20273120475472900858806996882568724505),(1178,111225898279992691517685777),(1179,1094504467595583658),(1180,1139545961628680411),(1181,3383631),(1182,13356005721448725102666),(1183,3416411),(1186,1139547611231748312),(1187,16644055165),(1188,16644055070),(1189,16644964481),(1190,136351656714294),(1191,8322285614),(1192,2072817),(1193,7584088145),(1194,21270122678717397670044048764036431898),(1195,131957099716638),(1196,15435948062),(1197,15704383518),(1198,111225787599529900205940815),(1199,886401642488316187993707167782),(1200,136354877939814),(1201,9150670558927857172656),(1202,138554170359931),(1203,133056343752823),(1204,138553096110173),(1205,1126030764498567357),(1206,9224480055968940138709),(1207,309521584070634995852476137528),(1208,8781713156152966905952),(1210,8486484158686758821927),(1211,124524082331790107717861432),(1212,16040878255),(1213,20106601840632532152688235246744952842),(1216,1135043453391888414),(1217,3416435),(1218,747749033136291575730863915022),(1219,52779712503823),(1220,940873120095352198417775075357),(1221,1085498367919358128),(1222,309520677302469803284835729470),(1223,1139543212648317098),(1224,1103503419372044444),(1226,1139548159443116093),(1227,1139544862318485724),(1228,135797739880502),(1229,916112505662629218849355423799),(1230,16712130787),(1231,67103316034431699526033555),(1232,8191345281055680061587),(1234,3481963),(1235,95207409795660822098821162),(1236,11585073225236054728730),(1237,109411771653779054783848495),(1239,9224443996932733796527),(1240,1121528814205984944),(1241,2535581007247054731934273276076046),(1244,16106922065),(1246,1135040155125456974),(1247,316948317316753594907674402878),(1248,8966180598543021744346),(1249,3449191),(1250,609137230049166236582979879047),(1251,1107986124788383795),(1252,121510196502728),(1253,75264709168105197135397064),(1254,128452869835063674763034666),(1255,1507377),(1256,2028404386284037923460473700827142),(1257,8966117521756737847450),(1258,137451504222362),(1259,131404190269594),(1260,1941680),(1261,9224480055968940073138),(1262,74357904041855093361516698),(1263,9076798001593970139286),(1264,75566940618493708922470550),(1265,1094498968359362743),(1266,138548935098399),(1267,1126002723126485146),(1268,2535581007851665260734022372622370),(1269,309520677191744295698673778750),(1270,16577749207),(1271,2028466290842674116885172300431366),(1273,75566497802060897743159500),(1274,132506654998729),(1275,2535600816102142132265419658395682),(1276,85772107767832),(1277,1139544862452711644),(1278,12765709902292852490266),(1279,1126002722589614234),(1280,76171551124786456609702066),(1281,1085464278964977830),(1282,16980050077),(1283,125733008155908336922640446),(1284,609136020532996765652469596294),(1285,12550865053),(1286,2535600817311215543840439949131810),(1287,767558490878627124790486777887),(1288,21270122678717397669908923180881625114),(1289,74357424408491479600349384),(1290,886400735683257500131486654502),(1291,9076798002144061571207),(1292,255045873673483133110011969546),(1293,130870573684138420438614038),(1294,7261394825205866787606221721886767),(1295,1135033558256771143),(1296,124524082223690521716129872),(1297,1441963),(1298,1139547611231781084),(1299,74962293209700666021634215),(1300,104576031423285595711201291),(1301,74962477695186041887801510),(1302,60152638020808608935587475826384986186),(1303,623997346814250652546679603410),(1304,1108019115171078366),(1305,1126035162948002014),(1306,1139548160517701789),(1307,74962293209729256948105416),(1308,1094478076094898346),(1309,75566645439072129009795276),(1310,1085498367919128681),(1311,100949475365906288218857546),(1312,9298276032309361516649),(1313,103371201321300480420937750),(1314,1094504467595583665),(1315,16617114724944771795730637837180223498),(1316,1441949),(1317,104879037767555983658958910),(1318,1507485),(1319,8670987650769452613770),(1320,995415378108162204),(1321,623997346814250652545740062898),(1322,9224480055960416182323),(1323,262474119589653374185372729350),(1324,187094682875812380099340986070771557269974521855049754),(1325,136905372786896),(1326,9224371956933028634651),(1327,1441853),(1328,499761),(1330,1540153),(1332,12617908281),(1334,9335178534257333551274),(1335,2028466291749552967052931537059858),(1336,2072760),(1340,1974459),(1342,1139544861982556347),(1343,1085498367852478640),(1344,623997346814250652546679398583),(1345,1126003273485410331),(1346,12617965721),(1347,1540145),(1349,856691383371008017142481829967),(1351,139103053611165),(1353,940873120095352198418110701660),(1354,470991674082679006688308600376968918679623),(1355,609139647531830052522932469958),(1356,1085494518957662409),(1357,1085498367919333552),(1358,76171477315286115515269330),(1361,1139544311555875029),(1362,309054070069310940554108079243297221328014864508534818),(1363,499769),(1364,7969898747490334834823),(1365,74357461301979627019452617),(1366,1126033513479200990),(1367,133606435250398),(1368,9076870067985174831270),(1369,8523395679932774531207),(1370,75566792792319196128297106),(1371,9298249016208954138736),(1373,119858981978175),(1374,930969599633477189230731780152),(1375,9224471048769685381335),(1376,1491007),(1377,123315045737123898500644930),(1378,9224471048768611377335),(1379,74357719601440902302056622),(1380,1121531563520761913),(1381,1126036811812757726),(1382,9224462037722743783594),(1383,916112505662629223798567223346),(1386,136903761952921),(1387,16711549081),(1388,1108018015256690907),(1389,1121525515335483611),(1391,1121531562716496025),(1393,9224462011331243327658),(1394,16711647415),(1395,21270122678719211833617790445988495422),(1396,139103993299101),(1397,1139547610694869214),(1398,1135026959375114270),(1399,1108016365989249211),(1400,8781713157805590405290),(1401,1139545961427427550),(1402,9335174031210750632136),(1403,9335174031209609765079),(1404,76473782579687914410049723),(1405,76473782579687911188816049),(1406,9224480055968939286579),(1407,124524082331790108523298904),(1408,9224444022773874303146),(1409,74357904023837396048593043),(1410,75566829690313690879967366),(1412,21270122678717397669908923731241418778),(1413,1139548161054310577),(1416,56630687883294),(1417,1126035162746544343),(1418,34346682438567400797444304795534294061758384767010),(1419,123615100291544634567647238),(1420,9224358428539813707933),(1421,1490998),(1422,767558491911644794567556259862),(1423,12550848575),(1424,15532703509397612847192),(1425,4237620726563626614101396905160139809355432016),(1426,1126003273486385299),(1429,1139544860909068476),(1430,1126003273486426259),(1431,1490746455731011618),(1433,130870278536229392593797134),(1434,1035927975088218151),(1435,609133602681357536392710799494),(1436,619044377546731985943639015570),(1437,19608344260406571403115382104710758414),(1438,981870484633411611),(1439,1085498367650693291),(1440,609138438938087850119729102982),(1441,1053944573828915243),(1442,1040449725651321031),(1443,1139544312361238743),(1444,139100771729578),(1445,133056612221051),(1446,7504793646388295530868210397569079),(1447,126035018231867612016033842),(1448,21270122678717397669908917133366345766),(1449,93696104969681552993083430),(1450,616568497394428303842087452846),(1451,16174768312),(1452,9076847545038497456278),(1453,13060772240176380764199),(1454,1035927976296177703),(1455,916112505662633731796509712434),(1456,224308023312483),(1457,276899574731883110953050554375982307167438354040373286),(1458,385039),(1459,1139547611231748280),(1460,119853948862539),(1461,34458149445222360280268834),(1462,100949253964441708053258310),(1463,75566497802060347382907018),(1464,9076856557736384053414),(1465,981884786002575423),(1466,100067235856447),(1467,1135026963334570077),(1468,94904624722236330264051738),(1469,102266795712559),(1470,819711762869313590),(1471,6936818044912077586583),(1472,16980074672),(1473,133056611958907),(1475,85768014356507),(1476,1053911039865626654),(1477,6509805593),(1479,109416531346112680586731562),(1480,232774409096600626406950325916674789081135),(1481,9150620988537844391975),(1482,130307900006575),(1483,128649974784017),(1484,111225898279992691584794671),(1485,911162559004888583535338512432),(1486,15704383535),(1487,16643981409),(1488,12483043386),(1489,767558490878627124790486679583),(1490,767558489956276409755230191635),(1491,1819518574713430050),(1493,516143),(1495,55500015477353159184325238437018460174),(1497,109412398870107956040917039),(1498,100949106390486919353589774),(1499,170161456581009092627932758757332226539537),(1500,222109000056931),(1501,15089981642828732096546),(1502,551320575338178045468382583523833056657474),(1503,4237642504635109554163058745624980222785298480),(1504,12349472829),(1505,309520677302469799986300674090),(1506,2596457949944716284063034502529072),(1507,1753174),(1508,2454419175439955638654474631176226),(1509,117570471193471488694116358),(1510,4237612559786820511574042027233526084966637594),(1511,1071953480082866215),(1513,117570471175457090184601610),(1514,846774047262064788),(1515,76473450493255291823153328),(1516,104575662488404121520398365),(1517,1139547611231649980),(1518,767559398716689967782268624937),(1519,3457026586479831237007000344157016830582710299),(1520,95792390601553408898453790999291722044790856873164831),(1522,2028404386284037923464322595741730),(1523,871548477747684348347361648713),(1524,20771641895413477735140884063891873826),(1526,122406174417886809864421391),(1527,116010960470195),(1528,1085497268340654256),(1529,1139543212648169648),(1530,1126030764498567345),(1531,136355683942519),(1532,138554707230843),(1534,12618104422856248549398),(1536,133056611459195),(1537,886398317388842358911785164847),(1538,136905372786877),(1539,7449870383),(1540,1080983764786307162),(1541,16107036779),(1543,15637487750),(1544,104576695600647841765384221),(1545,15435948079),(1546,128651250065504),(1547,131950053400672),(1548,126456051982423),(1549,16107036719),(1550,1085498367919349936),(1551,21269980674613375623865864887892107311),(1553,579421829565624924151323582526),(1554,3630868268580297488532157522993178),(1556,138553095839803),(1558,8043744286519219970071),(1559,136128068440738034159215693611858126782470),(1561,119859250946183),(1562,9150639005139001606187),(1563,102814874558598),(1564,626472621987140201819689140412),(1565,8929228537758970462378),(1566,1135039063197180016),(1568,1135039062123438192),(1569,1080992561818869838),(1570,126458199982199),(1571,7504793646388258560818869313167415),(1572,1085498367650799792),(1573,1062978719844131005),(1575,126456051982451),(1579,7261394826717245441077138673819695)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570697,get4 s2570697 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570697 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x215c39d853b176d 0x98c1328213034e 0x163453c8853047e 0x1cb45ce814710b2) (w 0x743ee88511036 0x83453840138026 0x834133401d8026 0x46a0b4c013028f)) (q (w 0x6dc0b440e581ca 0x1fbc02c87928237 0x6f637e87aa82d3 0x1e4c3d589b30f49) (w 0xe2c5cb8117060b 0x1cb413381a716ca 0x19a218dc9b9041a 0x46c18d432d82be))) (q (q (w 0xa5200ec013003a 0x74009811b841a 0x208c0d58734803b 0xc6e10688f2852b) (w 0x2de21c5c1b7028d 0x98c47580bf046a 0x161c502864b0efa 0xabc027879d10b2)) (q (w 0x57c0a381a70e76 0x214c428820d0fea 0x1cb4009881b0716 0x43c39d4147803a) (w 0x282c157c77d0f3a 0x4c106801d028e 0x4c5d5872c8027 0x762cb86c08027)))) (q (q (q (w 0x239a0a3c5970f4d 0x45c3d5438b9852 0x2424432439f8e92 0x121c24684e10fca) (w 0xacc140815b16e2 0x185c17482eb032e 0x18f42f486970ca6 0x17d42f985ef116e)) (q (w 0x1e5c08b87348747 0x126c60e896a8757 0x1e421dbc5f50bde 0x16743cd4347868e) (w 0xedc13244238f26 0xaba1dbc1b70026 0x115612482af81ca 0xb5c4c8446b84ca))) (q (q (w 0x124e2f788f90b96 0x2d9460d83a30755 0x167411d44a39372 0x9d434782e88953) (w 0x128c21184a90fde 0x10340a4845f118a 0x172c1ea85150a56 0x252c60d820311f2)) (q (w 0x120c5b2825d034e 0x2fd4159818702f6 0x11ac4dc85ef0bea 0x1efc39688f30426) (w 0x13e213ac3b70026 0x29142278825141a 0x4bc5f284e109c6 0x208c4138829166a))))) (q (q (q (q (w 0x1fbc402881d0fae 0x65c0cc82e9024a 0x194c30b86950dee 0x306c31e85e90e3a) (w 0x1aca251c1a70e5a 0x7a637280cd03d2 0x7a43e9853b1001 0x54c1fc82bd077a)) (q (w 0x3f20f4c8c3068e 0xe8a254c3a1075a 0x254c0a4845f0b3a 0x214c61c883d0a76) (w 0x206c3ee87f510ae 0x69c4a58c1b04ea 0x2fd4254818716ca 0x84c0c285ef0bea))) (q (q (w 0xedc00987bf0e5a 0x9d6479846b04ba 0x306c4dc81e90945 0x7a63968b65034e) (w 0x214c29d89530945 0xe2c0f487dd10ae 0x9744a584a904ea 0x2fd4159818516ca)) (q (w 0x61c0bd84830806 0xedc3df872d0426 0x17d42f7846b11e6 0xe8424941e98026) (w 0x128a13ac5ef11f2 0x216429d89530b22 0x1f743fa885710a6 0x100c0f4827501ca)))) (q (q (q (w 0x61c5fa84830566 0x11ac12e8b6502f6 0x23cc10983b71296 0x1cb400985f50bde) (w 0x90413241e98f7e 0x9d62c7873884bb 0x98a1d0ca7903d1 0x21021dbc1e9047e)) (q (w 0x290422284838b1e 0x1b9c0cc84e31726 0x1a6449d8c410ca6 0xe8e46282e70746) (w 0x2d9460d89b90756 0x214c4a983a28927 0x8414084931036 0xb5c04f81010166))) (q (q (w 0xfec23b814908be 0x2d9415982c90012 0x30ec527893700b6 0x61c5fa80d701be) (w 0x69c2f08171030a 0x17d42f786cb04ba 0x84c11f894b1836 0x1cb40f483a1076e)) (q (w 0x992010c0130f7e 0x17d4073805b97ea 0x16a059c5ef02e2 0x842f080b3075a) (w 0x4c2fa85ef047e 0x9d43a4401383d2 0x4c10688f08043 0x4e009820d04c6)))))) (q (q (q (q (q (w 0x2ce2ca859d0ffd 0x2cc3f98597108d 0x1f9429d88768167 0x1d442a2876081af) (w 0x1f6c2ce87d281cf 0x45c08a87248293 0x454088874a83d3 0xe862cc84ee84eb)) (q (w 0xe8e0c7801303d1 0xe8c1d6cb8b0e99 0xeb21d1c18f0026 0x13c39c43ad83d2) (w 0x6ac0cc43b79032 0x306c4228739076e 0x20a462185c2876f 0x3f41a2808487f7))) (q (q (w 0x6dc4dc434581f2 0x1c4426b856a88bf 0x21f223bc71d1132 0x28ba18bcc01062e) (w 0x6ac4d944938682 0x2f52251c04b05fe 0x10e41b644a98492 0x200c066884a8873)) (q (w 0x1fe429b880089b7 0x200c0af887289df 0x21d429e88648a0f 0x15a645189768a17) (w 0x20622e1c24b0d19 0x15a2324c7ef0b3a 0x4743984651888a 0x127c29585c28cc7)))) (q (q (q (w 0x5fa334c5a10496 0x134c38b88a30b6a 0x5fe17a8537088a 0x1002337c1151715) (w 0x11de45b88db08ee 0x1c92340c1170e49 0x1dac3b287630946 0x6fc28c468d8ea6)) (q (w 0x1a6652680e48d1f 0x111417f81ab1731 0x14dc22288b28d83 0x21b455b8b5e8d87) (w 0x92444946cb90ea 0xe8c557868c8da7 0x834369874d1756 0x8a1d1c66f0d32))) (q (q (w 0x6a40ac81990016 0x147c30f812b0262 0xbec2b6863b0cfe 0x194c1be837f0d82) (w 0x1c742b486e70dfe 0x14dc22288a30c7a 0x1d9425983a30ec2 0x1d7c1018bab0da6)) (q (w 0x83c3b487550e9e 0x8343a9876b0b22 0x27a2005c66f0d32 0x1c3c2df83c90d1e) (w 0x260c451870d0a2e 0x8e2c88535140e 0x4c609589e91779 0x8dc465848f0045))))) (q (q (q (q (w 0x15b422284510262 0xdf41bf86ff0e1a 0x1d94259896f1146 0x1d9c29a85170da6) (w 0x1d7c1018bab0016 0x83c3b487550e9e 0x8343a9876b0b22 0x1d3413a866f0d32)) (q (w 0x2e3378699041a 0x8e3298a87032d 0x93454286810e99 0x2e072800b0cde) (w 0xf4a098c48f0e21 0x46c0f44159858a 0x46c3a6420d8016 0x2e106800b0cde))) (q (q (w 0x99208dc6630ea5 0x209a106c1b71892 0x4a13ac747009e 0x16a455f401387c6) (w 0xf8e2d58ac48747 0x23230fc123174d 0x16842e1408d83c2 0x89612a82248b87)) (q (w 0x8a2113c255044d 0x954111422984aa 0x161e12a85868447 0x2d4a31dc5ab0d7d) (w 0xfcc5da46638a82 0x1a061f78b6c8cdf 0x1282346c3e517b1 0xfc451444a18b5e)))) (q (q (q (w 0xf9e25f83e687e3 0x2712347c5471745 0x150458e469993da 0x1b5e2a989e08d7f) (w 0x262217dc5fb05f5 0x14ec5ee46e18bfa 0x1c8e2ff8b9a8de7 0x283a392c60117cd)) (q (w 0x12ec601474b8a8e 0x13b62cd84ec8e9f 0x2a02360c5ff0d81 0x105c22947518b56) (w 0x1d7e2d28af888a7 0x2d523b0c5951699 0x166c1c747678a96 0x1da612b8908871f))) (q (q (w 0x311a3bcc4bb1439 0x16641fa47878b2a 0x1ab62ce86ac87eb 0x133a3d6c2551421) (w 0x16bc01b44cf8bce 0xfb61f68bae806f 0x2c222f3c12713a1 0xfcc60f47d184aa)) (q (w 0x196e12b865a8fb3 0x13ca196c4b90659 0x169457d44f384aa 0xca625d83288fbf) (w 0x1b2a182c8e10609 0x16345e646cb8a6e 0x96e12d8bde8fff 0x2c52418c6011645))))))) (q (q (q (q (q (q (w 0x14d428c48378a72 0xf961f288fc8a33 0x18ea1f9c3f31549 0x12bc446463b8aaa) (w 0x1a3e12c868e9073 0x1b5a35fc2550d7d 0x95c37946d78b52 0x1c8e25787228de7)) (q (w 0x1d2a1f4c3e90e49 0xfbc1d0472584b2 0xfbe12a84ec8743 0x1d82276c5550ea1) (w 0x130c3b3474b8a8e 0x1d862a187788ea3 0xfd23b3c5470f0d 0x177426743f584aa))) (q (q (w 0x1de62fd8bc4899f 0xcb23c3c2570fb1 0x95c194432d8b36 0x1b2e61e86ca8653) (w 0xfca1f2c5fd07c9 0x1b2c43243f38a86 0x1b0442246cb90ee 0x1f6642087391092)) (q (w 0x1e82433c48f10a1 0x165c398486f9622 0x167439c487d8e8a 0x30c3c5488d8e62) (w 0x2c9406d8008914f 0x1d6a459c5ed13ae 0x22d63cd87390226 0x1c3a089c1130e4d)))) (q (q (q (w 0x215c42a885912d2 0x1d663ac875c8e4f 0x2c62469c9f90e99 0x1d643ce48dd8482) (w 0xc6e18d800b0eb3 0x44e469810d0225 0x239e572820f11e1 0x2daa476c2851081)) (q (w 0x2ecc33a88cb082a 0xbe433748f1891e 0x21a413a882711fb 0x2ff440342758e8e) (w 0x24a60bd82649213 0x1fd249bc2431472 0x208a3f8c7f106ee 0x221644288650976))) (q (q (w 0x250642784bb1035 0x29224a1c3771641 0x25de15789738362 0xc6e18d897d8e5a) (w 0x19424bfc4c90bed 0x132431f4651895e 0x21641bb883a8c7f 0x26260d882669077)) (q (w 0x1d0a4c8c2ad10b1 0x1a241324993823a 0x6c40a084cb0d13 0x6d44ec89629347) (w 0x214a4d6c72d098a 0x162c43c49b39102 0x1cb24dbc875136b 0x6c439649bb9312))))) (q (q (q (q (w 0x2e645f484dc938b 0x111444388890ada 0x9240d88260910f 0x27464b9872c9113) (w 0x275e19285a90761 0x1ca43cb82f90609 0xc165b287a30596 0x276611c80bf0449)) (q (w 0x161a344c1b10d11 0xc143d249e18ca6 0x27c6555827e860b 0xfd2464c8c90f45) (w 0x46446949f98372 0x12bc42741198226 0x51c3c948d390a6 0x1fd42cb8854828f))) (q (q (w 0x1fc63f88800941f 0x28463fa859b10a1 0x28765c38b3d0f35 0x90c13289370fbd) (w 0x2860e680a08fbf 0x19ba0e6c4b11035 0x52c100493785ea 0x28a61ea83b28297)) (q (w 0x2b3a382c7050d01 0x5f44c74a458622 0x171e2e38bd6931f 0x29263fc84bb0fdd) (w 0x29363d084b50f45 0x1ee03d807d0a25 0x5a402c85911051 0xe843cb4a4f8082)))) (q (q (q (w 0x168c5144a638f46 0x299e4b683da9453 0x10044fe82cf0895 0x1adc49f851f0a3a) (w 0x228c50388a90ad2 0x2862225c3bd0a6e 0x7c1b549fd837e 0x286630d8226803f)) (q (w 0x26a247ac80511e9 0x57c239466b8cd6 0x28bc4e483d294d7 0xe9a4e4c5a712da) (w 0x152457143a7968a 0x5e40044a718bd6 0x295e1388a5682f3 0xe82539c53b0fc5))) (q (q (w 0x17e443c47058e0a 0x229c4254a758bfe 0x302c258886c914f 0x17e42fd887694ef) (w 0x1e5c4df87a294f7 0x3341cc4a818f36 0x14dc40f4a8987d6 0x2a543404a8d904e)) (q (w 0x16242f7893b11c6 0x206a548c3eb0572 0xeb43ac4a958756 0x2a8636983de953f) (w 0x1643b44aa58b3e 0x1e8c3f188631557 0x3343824ab787d6 0x298653087088e0b)))))) (q (q (q (q (q (w 0x123c373870d09c2 0x47608e876289c3 0x1b94471895309c1 0x21445b4879d0bf6) (w 0x2ae653b8853107a 0x1382053c0a70f49 0x29c270c2f51522 0x2ae409c82b10bfa)) (q (w 0x154c1dd8a9514ee 0x45c3a44a918b4e 0xe7e1cf8858957f 0x2a462cf8aa51522) (w 0x12dc55284e10ff9 0x1fbc3fd88030bfa 0xeec54887f50fe6 0x16ac2d3859f0aa6))) (q (q (w 0x281c38480d689c3 0xfac471893f0e1a 0xe8410c87089523 0x2694358870d08e2) (w 0x95415388b71146 0x2b161f5848f0bf6 0x2a9442c8ab91035 0x2ae62d3859f0776)) (q (w 0xc6c539ca7310e1 0x23fc3d24acf87d6 0x23341d04ad1908a 0x233638c88e30572) (w 0x185c48b8a610df9 0xbd420086bd0d72 0x2b3a35cc3eb014e 0x45438b87630712)))) (q (q (q (w 0xeec35c87a310da 0x1ae612a836f0b12 0x1eac15c82f511c9 0x1ae4439884b10f2) (w 0x2ae455283070756 0x169c2cf85890776 0x1ae61f584e106de 0x1fd4342804d0e61)) (q (w 0xae43c98aa50ffa 0x1ae43f987ef0ff6 0x169c1dd84e106de 0x309452c44e18b56) (w 0x17da342c3eb04aa 0x9ec1ed46b9898a 0x29541cb46bd84f2 0xae40af83ef08e6))) (q (q (w 0xfac38c88e30cce 0x1e442a28a808ccf 0x193c0cd48e58f42 0x193e1f581370a8a) (w 0x270420682df14cd 0x1c2e16e870a94ab 0x33454488e9044d 0x296629b8a4a91d3)) (q (w 0x298616e82df146d 0x299e16b8bf50e15 0x2822552c213153d 0x20f2504c00500ee) (w 0x57c3274ab98476 0x1e6a569c7db00b2 0x28240e84ab99572 0x2afe55f88589413))))) (q (q (q (q (w 0xd0c288889f1411 0x2b12504c5530672 0x154c4f84ac58572 0x18761f5861c93e3) (w 0x2b761128afd0b81 0x29de6058a771041 0xd8c49d82810d01 0x187438483090e1a)) (q (w 0x2a4447f461d85ea 0x29ec12a892314e6 0x158c2b286068d03 0x1e943d4848f05ea) (w 0x30c34245658f46 0x2a2454048ff8472 0x2b465628ad09523 0x1eb4085805902cd))) (q (q (w 0x1a0c03780690c8e 0xdf415d82b50d36 0xfa406686e51512 0x21b443887a30e2e) (w 0x308c568885110ba 0x18ac49f88db152a 0xd2431e8a07116e 0x85c1c5825509e2)) (q (w 0x1be1f58a7714f6 0x2c0b3c9a30e59 0x206c5468905056b 0x1bf234dc3eb14f6) (w 0x8d446686e7150e 0x29cc34082f5091e 0x219242ec92f01ae 0xad61f58853056a)))) (q (q (q (w 0x1abc39689a51355 0x1e7442786e51346 0x15942004a8d8572 0x1c4c47188db0dca) (w 0x15961f58a7b0e1a 0x16f42b0856307c1 0x123c54682f50aca 0x217453d8537056a)) (q (w 0x1a6c15c838b14ee 0xa7422942b5842e 0x257437e842102aa 0x1abc3848617046e) (w 0xbd437287050aca 0x215c3d487bb10ee 0x29dc1c582b9056a 0x218a0aac2170d36))) (q (q (w 0x2c29b872d1346 0x21740aa885110e2 0xe2c1dd806f0d36 0x2a8453b8a7b042e) (w 0x159c4c6406f87d6 0xfac17a87170262 0x2c0b3884082ab 0x20f40aa82bd0a6e)) (q (w 0x206442288491086 0x9541dd8a7700de 0x2a8453d82170716 0x4ec4af406f87d6) (w 0x59e19381d08277 0xa76103813303dd 0xdf44f782890275 0x1e343c8817f07d2)))))))) (q (q (q (q (q (q (q (w 0x1e943cf87a10f2e 0xe641cb80cf0f3a 0xc6c50983091512 0x281c49f86bd0776) (w 0x1c744e188b711b6 0x13840378a55110a 0xe2c5508a7b0aa6 0x4ee1f58255042e)) (q (w 0x16a15ac0a710a5 0x1a141cd82350566 0x29ec503893f0776 0xfac12a82170716) (w 0x20e414486108737 0xdf417d84030d06 0x5fc1f484451392 0x1e843cb87950f1a))) (q (q (w 0x334067879d0f3e 0x22dc46d83bb01a2 0x1c744e188a30dce 0xfac12a8a7b110a) (w 0x1e5c08a875687c3 0xe6a229c81b0843 0x4ec2fa82b507c2 0x1bc52a88850d7a)) (q (w 0xe2c550855309c2 0xa244f7413b842e 0xe6e5cf88568513 0xc6c462413b8276) (w 0x13842a98a550276 0xfac0378aa114f6 0x13842a98a548277 0x17040ed856c87c3)))) (q (q (q (w 0x109c0a78a0d13d2 0xdf448d86430816 0x5fc1d783e909c6 0x270c450883d05ea) (w 0x245c46d86e70dfe 0x281c45b88a30e3a 0xe2c12a84f10776 0x20fc4048467042e)) (q (w 0x111440c84b10f66 0x29ec03783e11082 0x4ec4248aa1108a 0xf84420853707d6) (w 0x1be037813b1092 0x1f5a09dc0cd0d09 0x1f8a0bfc81f0a8a 0x7d21f0c8630a8a))) (q (q (w 0x23bc1d041f580ee 0x10b42874561891e 0x74644f858103a2 0x23cc109811d0e81) (w 0x1704386866710a2 0x286438a411d8956 0x20841fd80cd02be 0x10cc58143fb8f2e)) (q (w 0x154c2fb858103a2 0x74428a811c83a3 0x154c1dd83fb0bee 0x138423a872d0716) (w 0x1b6419e411d842e 0x1e8c562848f1356 0x143a0e8c7a50f3a 0x1acc201861b13f2))))) (q (q (q (q (w 0x33415c83a10d5a 0x214408a8762867b 0x84c22981d1067a 0x74653b85850b02) (w 0x1e5c41084a30e69 0xcf612a881b1046 0xfd2182c2170609 0x24fc30d8a0703ce)) (q (w 0xe842bc87e50d66 0x33412a82b90ac2 0x21420f3c3eb00b2 0xcf418281e701ea) (w 0x8d457281d10a2a 0xeec23a872d023a 0x85c1c584e10aa6 0x2e243d2411d94ee))) (q (q (w 0x25cc182872c83a3 0xcf60098a9e860b 0x295408e83fb92e6 0x2a84270855307be) (w 0x59c287411d80de 0x59e2a9889f0a1a 0x2a22219c0590e59 0x128e3cb8c4311de)) (q (w 0x239430e823515c9 0x143e3d2879d0f46 0x158e43285450fc9 0x8d457283e10ac2) (w 0x186c3868a0715ba 0x2a2435988e3127e 0x154c251850f019a 0xf861f5888504aa)))) (q (q (q (w 0x2c544817f1495 0xfac12a881b0f2e 0x10a426c819482ff 0x193c32989c305ca) (w 0x1c7438889eb026e 0x2c1a387910c7a 0xfac3d087a50f3a 0x1acc11a8022832b)) (q (w 0x65454488e900b2 0x56c264872d02fe 0x14141f084890902 0x221412a8a130612) (w 0x8e2a989cb0a2a 0x1cb40d381e7156d 0x5cc124897304ca 0xe2c54a8461060a))) (q (q (w 0x272c28a8885042e 0x5cc124805a82e7 0xb7c16b80230bea 0xf7c35e8a0904fe) (w 0xe2c27083bb023a 0x154c0378aa1042e 0x8c2fe8c168047 0x84c0f440239542)) (q (w 0x1bc12482630f36 0x8e011883d07be 0x21fa02dc1150eb5 0x8c1cf406f94ea) (w 0x12ac45288848047 0x5ce4338852823b 0x213c3ce85370275 0x65654587a28277)))))) (q (q (q (q (q (w 0x79e1f5831b125d 0x296c39681731355 0x1f720f4c85108ea 0x2b742a2823515ca) (w 0x79c0f4840f109e 0x186c4d2870d140e 0x1acc35788e3127e 0xeec3ce80cd0dca)) (q (w 0xae425b82550aa6 0x7a61f5881b10a2 0x251c182c389153d 0xe2c270883d03d2) (w 0xcfc1ed82dd042e 0xf8625585f683d3 0x1a0c2888bd30c6d 0xafc18482fd1236))) (q (q (w 0x2a2420085150a3a 0x24fc46d84770dca 0x2a8450388b71046 0x20843cb89050fae) (w 0x207440287b1104e 0xc6c1ed82cd0aa6 0xdbc0f485fd067e 0x95410b838b0046)) (q (w 0xafe1f583bb09c2 0x1c5c49f8ad110d9 0xfac2fe8255140e 0xbd44668a2088ef) (w 0x35c5398681091e 0xc6c15f8aa108ee 0x8c1b781e90bfa 0xfac1dd82170716)))) (q (q (q (w 0xf8401181e90562 0x1d920f4c55309c2 0xc140f442b19326 0x13409041e98046) (w 0x18343188bd30216 0x28bc20188c70c72 0x2a2411b82bb0612 0x1e7409d80cd0dca)) (q (w 0x1c7449f86191386 0x215c3ee8a07116e 0x1ed440d884f1282 0x154c41e884d1016) (w 0x2ac10b838b04aa 0xfac03c831b118a 0x112c4bd810a8157 0x1b9411b82bb05c6))) (q (q (w 0x21943f280cd07ca 0x21dc42f87b91022 0x23ac1d587170f4a 0x100430c8a07127e) (w 0x95446288b711b6 0x1c5c422412187d6 0x47451b81211032 0x1e418d88c50156)) (q (w 0xe2c12a85530722 0xfac077836f042e 0x2ac1c487588157 0xb7c0f4855314aa) (w 0xf7c35e83db05ba 0xeec2708023067e 0x2c31f872c823b 0x1c5c158412187d6))))) (q (q (q (q (w 0xd1c08a80e68277 0x108451980e78276 0xeec12a836f0712 0x4742fe838b0242) (w 0xb7c2a98a550156 0xf7c35e83db05ba 0xeec2708023067e 0x4a055c21703d2)) (q (w 0x1af41ef839112e6 0xc14011833f0156 0x1c043d540ab8046 0xe2c12a831b02a6) (w 0x21cc15c84b7042e 0x4761f588291096 0x295438b8a3710f1 0x1e418d811d02a6))) (q (q (w 0x95427085530776 0x20a41b782170716 0x2ac42c86bd1116 0x8c19f83db05be) (w 0xe24156411d87d6 0x8c0558859023a 0x2ae14788b88047 0x206c40c868d0eed)) (q (w 0x2ce403b8512823b 0x2a42090c55306ce 0x54e10b88bb04aa 0x6561f58a890329) (w 0x7a640d84b710a1 0xa3e040809d0171 0xab624c84c11535 0x103416f8aa307b9)))) (q (q (q (w 0x9e452842b19382 0xafe2ce8a8884f3 0x284c530833907b9 0x213c52c846285c7) (w 0x167412a88570efa 0x125c1d7430587d6 0xfa438b844506fa 0x1dfc3ba87850f02)) (q (w 0x1ac4231811d0f12 0x228c45b86b70dce 0x4761f582550b3a 0x23521f2c5450fb9) (w 0x103a1b0c36103ea 0x2b4c420442193e2 0x1ac40a988191086 0x22ec12a88e5116e))) (q (q (w 0x9920a9c3eb042e 0xabc126844b9616 0x209a231c4e10046 0x48223bc81b0c02) (w 0x180442844218842 0x85c396815f186a 0x2124300883c892f 0x66c325893f057e)) (q (w 0x253402c8137092e 0x54c4a4896108ee 0x1ae454c872d118a 0xafa0a9c3e104aa) (w 0x20643cb89051496 0x63223bc3eb04aa 0x35c15c84750866 0x79c56788c51246))))))) (q (q (q (q (q (q (w 0x1abc49f8695140e 0xfac4a58255032a 0x54c4a584771572 0xeec21083090a0a) (w 0x138410b83e11176 0x2a3c1ec85270aa6 0x35e2318023055e 0xc6c0a9c9511295)) (q (w 0x35e1f5802301ae 0x12644e0827905c5 0x6c5a041958aa6 0x10341468ab106d6) (w 0xc1200dc553098e 0xeda08ec94b023a 0x79e09b87d90dc6 0xb8e41e87db1082))) (q (q (w 0xce41ee82cd023a 0xac44628a130612 0xeec0ca8c1b04f2 0x1cb423385b304aa) (w 0x154c01180d70552 0x1794273827e823b 0x6562a984990982 0x1ea43d288390f41)) (q (w 0x208c41c881e84f3 0x3340858059104e 0x1c7430c89c304f2 0x306c12a859d116e) (w 0x1b3441c427987d6 0x1e6c420805905ea 0x2064424883d108a 0x224140840304f2)))) (q (q (q (w 0x306c1b383630242 0x6544a582170e5a 0x9fc00d88c509c2 0x4741ec83d7049a) (w 0x35c2a980230552 0xa24214412187d6 0x1c5c222813706fa 0x1e843c8879d019e)) (q (w 0x1ea43cf878d0f4a 0x270c54483970732 0x5fc45b871d0d62 0x252c60d82550b3a) (w 0xc2417183eb118a 0x9fc14c801b0242 0xf641eb824d032a 0x1cb412a83bb023a))) (q (q (w 0x154c01180d70552 0xc6c518894a8037 0xfac2a980d70036 0x35e00982148037) (w 0xabc00d824d121e 0x4c02d401b8046 0x6c5428a9e80b7 0x6e01182af049a)) (q (w 0xce41b1836106d1 0xb7c22d842f04fe 0x92c2e18437081e 0x148c493858102ce) (w 0x85c27085530036 0xe1c54f401b8046 0xabc0118a8f023b 0x14c431d401b8036))))) (q (q (q (q (w 0x1b6c28a8a2c8047 0xae45038131137e 0x80400f814a8243 0x4861f58120803f) (w 0x7a037ca7b00dd 0x1b143cb401f8aa6 0x80c5ab414b8eee 0x1cfc09b872e82cf)) (q (w 0x656027864e82ff 0x8c210bc1751609 0x73c38f427982d6 0x5140518200839f) (w 0x1f74555879c828b 0x15f2100c3eb109e 0xf944274289866e 0x206c2fe88288563))) (q (q (w 0xc1623c8a9e85c7 0x257219bc4791169 0x236c373870d1062 0xbd424786df0e32) (w 0x24bc090436187d6 0xd8e42c885110a6 0x20a44108c4308dd 0x50c22043b794ee)) (q (w 0x85a1f0c4cb0526 0x21620bac1751256 0xa244f1421782e6 0xaf40aa42898396) (w 0x2dec29d8120857b 0x1ff4400872d0fa6 0x29dc3f787fb1006 0x5bc0e743e580de)))) (q (q (q (w 0x5920b7c241186e 0xc9c32380090052 0x25b451783e10d92 0x24f423884030812) (w 0x1fd415c848f06c2 0x1fec40187fd1002 0x154c27883bb0fde 0xa60c7841d14ee)) (q (w 0xa4c0a18465087d 0x132c014824102ea 0x2c1f240298aa6 0xfac03787f50e5a) (w 0x1af4014816f02cb 0x138400d89651542 0x5be1ef83bb0aa6 0xdbc20082fd11e9))) (q (q (w 0x22e404f82cd1566 0x147c28e84530cea 0x228c38886b70dce 0x209c6218823120a) (w 0x206c40e87b11052 0xfac149806f14ee 0x2acc04f83ac839f 0x259453b806f06c6)) (q (w 0xd861dd855309c2 0xdb419f809f0721 0x117c2004391942e 0x238c1b786b704ca) (w 0x90405e839906c2 0x1bc0a281cf06c6 0xeec270896514ee 0x1af414983910612)))))) (q (q (q (q (q (w 0x8c20e7c3eb0aa6 0x9040e782939252 0x5940a287bf0e5a 0xeec270801b12ca) (w 0xf7c35e80290aa6 0x138400d89651542 0x5bc0a280d702de 0x1af401481650482)) (q (w 0x6c27085530776 0xa6550896507be 0x50c1f084650d31 0x50e120855302ea) (w 0x1f240058b730579 0x212435e883d0286 0x212c3f98843108a 0xeec03780291032))) (q (q (w 0x25941ef801b09c2 0xa61f58aa114ee 0xc140a1cba10fe9 0x59619b87f2828b) (w 0xf7c00d81450051 0x185c4ae87f48053 0xae422283970d5e 0x200c3fe88010ff2)) (q (w 0xfac1dd87ef0ff6 0xe6405e8278828b 0x23145608a07127e 0x1bc2078a7709da) (w 0x1f5a0b7c3eb0482 0x1f8a0bacb3504b6 0x26fc02c88630c9e 0x8bc0ad81b902ea)))) (q (q (q (w 0x23ec1cc80bd0462 0x1c742f4893f11be 0x2b04540872d140e 0x9040b78023118a) (w 0xf7c00d83bb028a 0x2a840378a7712ca 0x154c4b68a2f0612 0xfac014840f09c2)) (q (w 0x145431d8aba8047 0x20f40aa82f50c0e 0x210424784450a6e 0x1fcc42188451092) (w 0x1bc01188191096 0x29dc4b2801b0776 0x8e014840f1542 0x1f4c2a287cf0241))) (q (q (w 0x1cb2090c5fb0aa6 0x83c0a2c00b1112 0x1fe42fd87f50242 0x1fbc3fd88030ffa) (w 0x4861f58a770776 0x154c50985091395 0x6c182812082df 0xa4550896507be)) (q (w 0x8c0b2802309c2 0x1d4a011c3df0036 0x25cc1ef4029822a 0x1e4c00980288243) (w 0x154c19c833f1426 0xdf45e440298fea 0x1ff417a8717110e 0xb3416e82df146e))))) (q (q (q (q (w 0x270c1f4802907b6 0x1c7446d86e70dfe 0x1f4c5bd88b71146 0x1fd43fc84ef0016) (w 0x1cb425f86bd14aa 0xe2c40085f90242 0x1fbc3fb87ed1006 0x13842a983bb0f5e)) (q (w 0xa61f580230036 0x48616f82d70c29 0x13240d882411201 0x8c1ef84e102ee) (w 0xcfc50941658052 0x22c3d041758672 0x35c518408b826e 0x59401483df0482))) (q (q (w 0x264206bc5530046 0xc2452941cf8b1e 0xeec11780bd0732 0xfac2a981750482) (w 0x9e608b873e8463 0x4dc10082bd8f42 0x1c7446f81eb166a 0x1b043f042dd87d6)) (q (w 0x1cbc3f487e50fba 0x99410181a705ba 0x1b9c11881b91416 0x1e450388a3127e) (w 0x1cb41208885118a 0x82118c3eb0f7e 0x163c42c87ab022e 0x295406b86bd0462)))) (q (q (q (w 0xf7c01485530046 0x85206bc16509c2 0xf7c06b80130482 0xf8a014c1650052) (w 0xa206bc3390686 0xa61f580790636 0x59643281370fc9 0x154c50985051395)) (q (w 0x1f040d38b908463 0x1ae438584870e5a 0x151416b82df0982 0x84c1a242dd87d6) (w 0x170405e823504c6 0xc2419385150732 0x24fc48b8a131396 0x1f0438b8a0706de))) (q (q (w 0x15142fe82dd0ffa 0x29243fc87d30fea 0xeec3f788030716 0xf6c17083df0036) (w 0x25fc35e8a5502ea 0x154c27080230052 0x5c4116417587d6 0x9042a98a3302de)) (q (w 0x158c09d885282df 0x39c44082008277 0x39e3df84530276 0x4ee1838c1710b1) (w 0xdbc09d81cf01cd 0x11e4519872d02de 0xf7c1dd897f02ea 0x8c52a86bd0052))))))))) (q (q (q (q (q (q (q (q (w 0x272a073c55309c2 0x1af41ed83810686 0xf6c1c08a0882df 0x8c52a86bd0052) (w 0x1cb20bac55309c2 0x1c2c0da8731032a 0x1d4c2308ade832b 0x1ff438b836f022a)) (q (w 0xb5c242815b032a 0x15142fe817505be 0x1fe43e987f50f26 0x1fbc401838b1492) (w 0x1af4014801b0776 0x154c270802314aa 0x5d60738ac10bea 0x1b4c0b782d70941))) (q (q (w 0xf7c07385f502ea 0x13840118a550052 0x130453340e78aa6 0x28c0bc848882df) (w 0x7e00f82310ab6 0x11ec51c80f713a5 0xf7c577801f0512 0x48416b82df0d7a)) (q (w 0x39c06b83db02de 0x8c014855314aa 0x17f40a2401f89c2 0xfac10788030fea) (w 0x9040fd801e8147 0x83c05080a30396 0xf7c00d802901ce 0x28c40f387c8803f)))) (q (q (q (w 0x16a014c84112fe 0x295441e802912e6 0x13842a9879b1582 0x7c3ed802307be) (w 0x7c3f983df066e 0x17f400540298036 0x20f41ed81210f92 0x212c3f9802901ae)) (q (w 0xfac00d8023003e 0x6e00d81428017 0x255200fc2430429 0x7c005402387d6) (w 0x5ec459401f8036 0x7c12180ab04ca 0x2d1c15783d9151e 0xa6005801b0aa6))) (q (q (w 0x7c00981b1135d 0x1384005801b0486 0x112a00fc0290bea 0x148c00d84e10486) (w 0x2a00fc00b003e 0x6e00f801b0fbe 0xe0416f824b086d 0x7c00d8523113e)) (q (w 0x26f4413400b8016 0x14ec2a0887a8037 0x1f9c29a87e8803f 0xfac1a9401f803e) (w 0x16e1f5810a8053 0xe5a050c3eb0731 0xfac20040a387d6 0x35e1f583568157))))) (q (q (q (q (w 0xd52073c3eb06b1 0xfac1ce40f787d6 0x4861f582e88217 0xb9a0a1c3eb05d5) (w 0xfac176414587d6 0x5d61f5896e82df 0x8220bcc3eb0ced 0xfac451419587d6)) (q (w 0x73e1f588a88397 0x1c720f3c3eb0c79 0xfac50341fb87d6 0x8261f588b68403) (w 0x1eb2118c3eb0bd1 0xfac279428987d6 0xb7e1f5898c85bb 0x2b9a07fc3eb01fd))) (q (q (w 0xfac26942e787d6 0xbae1f5871085d3 0xa9a176c3eb0e1d 0xfac5e142a787d6) (w 0xc1e1f587fe860b 0x1de2193c3eb071d 0xfac5f0433787d6 0xcfe1f58b508673)) (q (w 0xca21a1c3eb0ed1 0xfac3e8432987d6 0x761f5801c868b 0x4c21a9c3eb0ca1) (w 0xfac393413187d6 0xd5e1f5856886ab 0xc6a1acc3eb1211 0xfac361431b87d6)))) (q (q (q (w 0xd8e358820886c3 0x129a1c7c1370cb5 0x5c0d04391836e 0x15342fb43979406) (w 0x2064188814a8733 0x20ca0a5c8171052 0x2b8a1cec2b907da 0x17ac2f88577167e)) (q (w 0xf6e2d28a6c875b 0x1e9c42a81170e89 0xf8602c814287bf 0x19e21f1cb5908c1) (w 0x2aa036c33300da 0x18041bb820911b6 0x16c31581e68667 0xfa60af828887cb))) (q (q (w 0x2eac25981ab1121 0x2fd40c182f287d7 0x28a179c5f5093e 0xc4401143ed877a) (w 0x19ac3a544018b2a 0xb2616b82c88843 0x1432217c40510a9 0x1bd2219c5490b3e)) (q (w 0x17542e981370386 0x27ca220c5d90bae 0x10b4207444b8b46 0x114e0618420885b) (w 0x1ae035803313f9 0x172222fc4b510a1 0xb5451d44618932 0x120c43544638902)))))) (q (q (q (q (q (w 0x11de1e288fe88cb 0x48223dc6a701cd 0x2d3c100439d873a 0x42c1f88c2e8903) (w 0xa0c49f83c30782 0xfdc10089bf050e 0x105417343c18572 0x4a423943f18836)) (q (w 0x9ac1e04483824a 0x120c18883f707e2 0x163c15c82010db6 0xfc602c805a8783) (w 0x42c02d82e501cd 0x1394218819e85cb 0x10c64e6823087ef 0x1c6a243c9a50461))) (q (q (w 0x163424785fb0396 0x68400b819e8913 0x1fe03f81d4802f 0x125e0c3843715c5) (w 0x22ba250c5a502f6 0x1a5c10444a38396 0x166415c8430894f 0x12e40e54431896e)) (q (w 0x12f433e44ab8b1a 0x162c28b82ea89a7 0x13862cf8aac89b3 0x169411681f30545) (w 0x2bc2272c24702d6 0x7dc11944ed8992 0x7cc2f141f78bd6 0x7ce11f816b0456)))) (q (q (q (w 0x8c14089191069 0x1ba07fc0ff0802 0xf1407f406f841e 0x1bc422886d117e) (w 0x3842f785eb0b5e 0x21940968b2d0392 0x30dc3c280bd10f2 0x142c43a813f03e6)) (q (w 0x5ac51c89b70282 0x672037c4e5047e 0xe42f1816b0362 0x4fc0f9806f0012) (w 0x176418d406f847e 0x822037c06f01ff 0x121c239413f895a 0x35c616879a8283))) (q (q (w 0x3343fe419d9182 0x286c0f341c9908a 0xdcc1bd8bc883e7 0x172c28a82e90ada) (w 0x269423882170922 0x225c0e582310dfe 0x6044b188531296 0x202c0ad817d02f6)) (q (w 0x14cc2f5884d0f6a 0x1f742a488570be2 0x12d42a9882d0aaa 0x166c12a8551109e) (w 0x6dc4b1437b90a2 0x17c403c894b094a 0x25c2243c5510a92 0x214437684ad086a))))) (q (q (q (q (w 0x269c1f744358be2 0x5c0e187cb02be 0x17c42af854f1332 0x213c20284b50b26) (w 0x109c5e7872c8923 0x7ec0a089c302be 0x258c429894b112e 0x213c25a84050922)) (q (w 0x9542c985f10a66 0x7c404c879c8923 0x1984396819f025a 0x17c429981e7064e) (w 0x13960e182550b26 0x1ba2277c15300f1 0x13ce0ba8179069a 0x1bb425681b310a5))) (q (q (w 0x145c27c41b390a2 0x1d7c10088591306 0x153c0dc899909de 0x17ac571822d03c2) (w 0x85a285c4f10a66 0x172c36d8915036e 0x17ac277852b0402 0x5ec28587f50a66)) (q (w 0x6cc2788183030e 0x270c5b1450d90a2 0x192c326898311be 0x20b40e184d3026e) (w 0x152c2a68999109e 0x1fd40af850d0abe 0x69c29988510a16 0x6cc0bd81870306)))) (q (q (q (w 0x1b3c3a7881a8a17 0x213c3ee882d0462 0x15442aa8553090e 0x6cc299850b10aa) (w 0x176418d8b748a17 0x1554217884e8a1b 0x13cc42c442f8ab2 0x14ac41685cb14ca)) (q (w 0x152c2ab81c310ae 0x1014571884f0fea 0x10bc3ee85eb09e2 0x13ce29982011306) (w 0x11a439181b710a5 0x154442b884f09a6 0x23ec27988550a92 0x69c29982310c2e))) (q (q (w 0x6cc0bd81870306 0x1434285842f0fba 0x213a0d9c8510f96 0x13bc42a854b080a) (w 0x214428581b3090e 0x172a0d9c50d0f96 0x215442c822d0a06 0x166c2c9858d0fea)) (q (w 0x6c40d9442f8bd6 0x60c0c3817b085e 0x10be13281b390a2 0x10d441684e50fb9) (w 0x10d642885570ab2 0x57c193806b044d 0x109c096819f0f96 0x8c444b88eb0d9e))))))) (q (q (q (q (q (q (w 0x12d420288530402 0x10d442789630922 0x2144426880b09de 0x9540d985f10a66) (w 0x10bc0be8189046a 0x4ec51e8c5680d7 0xfbc336824b0d9e 0x70c3e586ed064e)) (q (w 0x152c4cc8017109e 0x5f4035855f0a9e 0x214421782350312 0x1ae0d985f10a66) (w 0x15d40c08a7d0275 0x8fc1868a71075a 0x1e1c40d43ad8a9e 0x2b8a217c16b0f96))) (q (q (w 0xeb42178435847e 0x15344cc884f105a 0x17ac2af854f0a96 0x6244b843ad89e2) (w 0x315c5718443088a 0x10be25a84f103c2 0x1b3c217831b0fb9 0x14cc3e5850d0462)) (q (w 0xeb427788570be2 0x17ac0d9806b0fea 0x10be428884f096a 0x1bc3e6829106a9) (w 0x7e40fb8a2710b2 0x6241228247025a 0x24040cf8017046a 0x17ac42784b5085e)))) (q (q (q (w 0xeb442b84f10be2 0x21440d9806b0fea 0x1bc2ac843480df 0x1ac3fa84f10bd6) (w 0xcfa035c1b31446 0x1f2c28681371102 0x257a037c4b50a66 0x4ac099829d069e)) (q (w 0x23ac33086b504a2 0xb7c16786cf06a6 0xa9c532820103ce 0x5ac3fa825506f6) (w 0x202c0ad817d00de 0x121c299884d0f6a 0x20b42aa87dd10ae 0x214442784b50aa6))) (q (q (w 0x21542a88549112e 0x1d8440d406f80d6 0x143411886cf0267 0x1bc00b81f78f96) (w 0x121c0d985f10a66 0x154c41685550fba 0x225c428884f096a 0x1ac42a85510a92)) (q (w 0x12d429981f680df 0x95453284a283ef 0x233c0b585150fea 0x21640fb801702fa) (w 0x14cc2f5889700de 0x215c24381b30be2 0x20b42aa87dd0a92 0x154442784b50aa6))))) (q (q (q (q (w 0x1be428806b10aa 0x8b40dc816703d5 0x18120b3c5330bd6 0x1834033809b005e) (w 0x7bc0f5864f08e2 0x1fd4532815f1196 0x1984099844d02ce 0x79c38686db0d9e)) (q (w 0x4dc25582010462 0x216400b87cb0a1a 0x129424681890302 0x12d4037885312c6) (w 0x215c42787dd105a 0x15442aa8553090e 0x202c03588550a92 0x14cc428884d0f6a))) (q (q (w 0x2162033c1b30be2 0x166c2c687f51702 0x19e42881b300ce 0x1ae2a081c30511) (w 0x9b4138846d101d 0x4ce29e83de80df 0x35c07383310639 0x5ae12c88e082cf)) (q (w 0x2dba0c0c4cb1271 0x38600380e10e42 0x21f20d9c55715e5 0x7de5078147022e) (w 0x1624571820f0cd1 0x2fe405982431696 0x2d2c0b880b283f3 0x2cc121826303f2)))) (q (q (q (w 0x1640b740b397f2 0x1e94301879c83f3 0x207c5228816841f 0x2cc40c88251042) (w 0x16bc1ad424792ce 0x211c5af884284b3 0xa4619d832e8513 0x214a14ecaed0f39)) (q (w 0x13b2167c9b912a6 0x1644435417782ee 0x167441e42df8ff2 0xcbe4a882e2863b) (w 0x50a198c5fd0f55 0x5ac1f2435585f2 0xde404780d686f7 0x3fe07f8ac0811f))) (q (q (w 0x2c2a1bcc5a710a1 0x1c221d6c59f0a46 0x1e418d43e592d2 0x10d62e9831a885f) (w 0xc5e5c18243062d 0xc5c2c4892915c5 0x103a18bcb83086a 0x10d61d483250872)) (q (w 0x10e6398859b0e81 0x284421c81170161 0x11c61fc89d68873 0x962219c5230865) (w 0x16444ec425982e2 0xbce2f782f2890f 0x134a1f0c4bf07c1 0x12fc0fc449184ae)))))) (q (q (q (q (q (w 0xd56258835483f3 0xcb2047c547011d 0x12bc4af432d84aa 0x129629a86e88947) (w 0xd4a0bbcb9502ed 0x12f432743538a6e 0xe5e262839689a7 0xcca200c53f0801)) (q (w 0x12d462b43338a72 0xe3e2a2838e896b 0x38226cc53509b1 0x60c25040e18b62) (w 0xfde26183f68307 0x4c2250c5991489 0x17fc1b041318bf6 0x139625b8ac486c3))) (q (q (w 0x672036c26f00d9 0x2cc144419d8692 0xd262c784768513 0xfca1e0c4b70781) (w 0x18040aa43f38976 0x11de2fc888682ab 0x1292251c5370945 0x17fc1a944a58b16)) (q (w 0x134e12b84d286a7 0xe3a25ac5450969 0x17e426c438f897a 0x1226256848889b3) (w 0x4c2250c53d0941 0x12cc1b04131895a 0x13962c784e486c3 0x672230c5a108c1)))) (q (q (q (w 0x4cc144419d8a7e 0xa2629f83c08267 0x11da0aac4b102a9 0x305442c43c18966) (w 0x203c2cd87ec88ef 0x112e2fa844a89db 0x13ce3d185990f35 0x11c422582d90b9d)) (q (w 0x54c18d42d9864a 0x23b44154153885e 0x128a18dc39d0286 0x1ea43d287a110de) (w 0xc44252439d8f32 0x112e3cd87a9085f 0xde20a9c8e702a5 0x20f43be834909ca))) (q (q (w 0x25a442988590fea 0x21642c887f486f3 0x150c25388fc8947 0x140e2d6897e89cb) (w 0xa142a182c30cdd 0x7d60fa85108587 0x402285c58f0fd5 0x3a607680e9006a)) (q (w 0x3b654f89770025 0x1e5c40c80cd0fdd 0x5b60b680168a1b 0x2892198c3310f39) (w 0xd12287cbdb0312 0x2d22288cb870b3a 0x54c3e7451382f6 0xa3e1c1828e8a3f))))) (q (q (q (q (w 0x20a2293c9870f39 0x164411452b877a 0x142c4ba45318f4a 0x1eaa285c465026e) (w 0x3ea299c79b0b1e 0x14ac40c40e981d2 0x14e614280288a57 0x2c4b2858911f1)) (q (w 0x12e41f4453d8166 0x1f8404c87a087d3 0x155656a8ade8a9f 0x10dc24f82691421) (w 0x127c45d426983ee 0x7dc21b826907aa 0x16443a942698496 0x177c59d45598ed6))) (q (q (w 0x1022adc5db0bba 0x23cc1098559022a 0x1ff2134c2690946 0x1644398455985ea) (w 0x10425181170e92 0xd9c03a83b28ac3 0x11c41928a17058e 0x143c2b042c781da)) (q (w 0x2192134c1f704d2 0x153a1d9c8230652 0x3dc01487c516fa 0xd9a014c02910de) (w 0xc1a03aca1700ea 0x804288870d127e 0xca22a7cb870396 0x172a194c04f0356)))) (q (q (q (w 0x15862f585530a5a 0x4821b1c3630741 0x2e1c3b943a18572 0x158e59e87f30182) (w 0x1d2a2b2c15f0689 0x260c47589a9132a 0x9de16682768acf 0xb3645e84a70635)) (q (w 0x120218dc62500b5 0x129e18884011506 0x134a149c5ab0525 0x2e92029c15d00a6) (w 0x5442134095812a 0x169c03d456982ae 0xd0459b4579881a 0xd0619080ed13b6))) (q (q (w 0xcca2bec15f0921 0x42a2c9c58f077a 0x2cbc1604595819a 0x20ba169c41905a6) (w 0x105441f886109ee 0x1d2220ac0b30836 0x10be39c8747085e 0x1e843cd84a10f45)) (q (w 0xc7618e87f48943 0x4fa108c5fd0421 0x12c43bb413f8b1a 0x124e2498a1689ef) (w 0x1adc05584d709b1 0x166629a858b0396 0x16f62df81db0c25 0x123c4fb81d70a31)))))))) (q (q (q (q (q (q (q (w 0x113c56183c90b7a 0x1dfc174856b02ae 0xf1c28b87750ede 0x1bdc0e5870d0dfe) (w 0x162c29a85ff03f6 0x54c5dd877083af 0x75c1bf8ac305d3 0x75e3ba876f0efe)) (q (w 0xba63b7877f05d1 0x5d20ebc4f703ad 0x75c1fe878909ee 0x14620ebc77d0f12) (w 0x2af422889f703b2 0x162c29a85ff0ada 0x1a0c33f82e90a2e 0xbb426c86f7092a))) (q (q (w 0x1dd43b7877f03f6 0x145c29a81310bfe 0x13dc0e586ff0b16 0x14d42ff837d06fe) (w 0x75c3be858b0f12 0x72c2cc8afe8263 0x1df40eb8131099e 0x145c2c585350bfe)) (q (w 0x2fb45dc41318f12 0x75e0af85870922 0x190c5f684d30811 0x75c0d4860d0256) (w 0x16120ebc15f1766 0xc84292836703ea 0xaf442741d981da 0x1adc49d814483eb)))) (q (q (q (w 0x7d62a281f4857b 0x24d2174c4c711ad 0x7a41b143219162 0x279a0f4c8511036) (w 0x66a1b1c5b101be 0x35a024c1350092 0x2b8a06bc28506ee 0x171c4cb437d8b5e)) (q (w 0xf26156846086ff 0x24e189809305c9 0xd52172c3c917e5 0x33402d43138642) (w 0x3cc07886ba8643 0xc5c29a81e686ab 0x8e417643c987be 0x14d428b848888c3))) (q (q (w 0x198c0a682228913 0x5360e186610c36 0x2861fe834d0141 0x27bc02b82870285) (w 0xffc1b883fd0146 0xaf4055437586ea 0x39c03280a0857b 0xa142a1853906ea)) (q (w 0xe040ec827e80cb 0x12e40af83388143 0x6ec0e081d681cf 0x39c32989a50386) (w 0x39e25c81e70462 0x1d920ebc3a907bd 0x12020ecc60312a2 0xce60e1806b14ba))))) (q (q (q (q (w 0x7662fe81d90ed5 0x2d1a1bac1db0c19 0x6c45c043a981da 0x1f9430187dc87fb) (w 0x7660ec875c89ef 0x90c0a9892907b5 0x9940c182148a33 0x1c9210ac24302a6)) (q (w 0xddc397856f0cae 0x12c18d4543822e 0x1f7439d87250132 0x1c0c055431b8a86) (w 0xc6c3ce88ab06ee 0x29f40dc85150736 0xeec11688c31296 0x80c1098187017a))) (q (q (w 0x29e414988f91252 0x16945e3826304ca 0x1efc39685190486 0x2ae10a83fd02a6) (w 0x8b642286031079 0x206a149c54b0879 0x1f7439d88530652 0xc6e16787cb109e)) (q (w 0x254419586031685 0x180c10843298e5a 0x17f4283421190a2 0x57c0c783290fea) (w 0x13c1d943298422 0x992195c7e50e86 0x252c2d28243092e 0x54c1948a790276)))) (q (q (q (w 0x16ac1ef432982b6 0x213c2fe886a8767 0x124444a84b4887b 0x1f742fe87ea892f) (w 0xd445e3450782a6 0x13f4215854d0a33 0x101424b84430b06 0x192c4c185d70ba6)) (q (w 0x193446f81f11386 0x4dc2ec85d50922 0x15be0db813a8a87 0x54c2d2817b15c5) (w 0x252c1d681d3075a 0x9942b781b702a6 0xcc402c82e283a7 0x934157456f92a2))) (q (q (w 0x10f22d5c1d30b07 0x8d41968137180a 0x200a196c50700f2 0x74a2dec7f50bfa) (w 0xcb42de45bf847e 0x6e42b785ab0b7e 0x4ea196c21103a6 0x74c196856f8496)) (q (w 0x1e2c2fe877c83a7 0xcc43698112865b 0x71e03c8893038e 0x71a2d5c3d5055d) (w 0x155c31141c792a2 0x1e6c5c38a628b7f 0x138627083de8b8f 0x17263fe86030fe9)))))) (q (q (q (q (q (w 0x172e3c286030ef9 0xfd405f822d1452 0x13ec05e8309041e 0xf7c2e481c30452) (w 0x8444a584f7075a 0x17d40a985d50ba6 0x17b40e38b0b0a2a 0x65c325898311d6)) (q (w 0x175c19485d9034e 0x4ec0e982650a26 0x179c11143f5838e 0x13d41af83de89f7) (w 0x4ea1afc3090806 0x273c0cb44f5838e 0x17642eb866d11f6 0x10b45b345df8652))) (q (q (w 0x88c0e183df01d6 0x84c27b85c90bbe 0xca40a985d309de 0x90c11a81c703a6) (w 0x83a216c3f509ea 0x71c2e581d9021a 0x10b41fa84f5049a 0x1cec3018530821b)) (q (w 0x4341fac20f0096 0x247409d410d838e 0x80c28a8542885b 0x9b426a86d50882) (w 0x105c36d847308de 0x124420284970c96 0x70c2af85d70ba6 0x213c3018864882f)))) (q (q (q (w 0x11be2a58ac68883 0x83a248c57b04c5 0x2c2c2d1822d019a 0x74c28985c90922) (w 0x71c1fa4491838e 0x8a433688fb032e 0x105c220846f0922 0x175c2e985c90386)) (q (w 0x43419481530bb2 0xeb420983df034e 0x63c0e98513038e 0x54c27b821104ca) (w 0x71c4a5824b038e 0x159a086c1c70276 0x17f441e41d38776 0x312c50942119096))) (q (q (w 0x149419d82610822 0x26c4274827f0af6 0xe040db849b1536 0x8a608684c10a9a) (w 0xca642588a70841 0xca42fe84531079 0x8d41248ad9065a 0x104413085bd1896)) (q (w 0x6dc24d8b5707be 0x115c2bd827f0a4a 0x141c086857308ba 0x8a45e3851512a2) (w 0x13040db8a7e8453 0x8a608682290653 0x98219dc18f0679 0x15ec16a85a712d6))))) (q (q (q (q (w 0x6dc19483910a5e 0x8a413e89510982 0x1641904229821a 0x24cc0ec427d8662) (w 0xe0456a80c3178e 0x16b40e185850422 0x341ad83df0bd6 0x8a40a985d50ba6)) (q (w 0x16f4283843d026e 0x924196823516ae 0x5f424282d512a2 0x2fc426089b104c2) (w 0x7660db810d0936 0x1a5c17182850289 0x109c05086d1178e 0x100c4ce841108fa))) (q (q (w 0x121415982d503b2 0x17545ab826102fa 0x110c2608a9b0bae 0x4dc5f882ef0652) (w 0x126c0db89b1087a 0x2864a88507021a 0x76620880ed1461 0x19743678761065d)) (q (w 0x54c00683df0cc6 0x76412c85bd0452 0x110c21e81370aee 0x126c0db89b10652) (w 0x80c4a8810d0a0e 0x176413e42618142 0xfe456c427d85c6 0xc862f7846285c7)))) (q (q (q (w 0xc841b5808904f9 0x9845e382e30422 0x1b3c30c84290502 0xf7c331865d0cbe) (w 0x76412c800d0b7a 0x284101857f0aee 0x2fc4221843d026e 0x6dc24d83291362)) (q (w 0x13044a885070452 0x4340a985d70baa 0x2892050c42d001b 0x127c08641d98016) (w 0x12a2108c00d0276 0xa441298555010a 0x1c01f838107ba 0x14a456682c905ae))) (q (q (w 0x92c2e1817b0b9e 0x6cc050821103b2 0x1534086813b0b42 0x15ba01fc33b001a) (w 0x155454f4085801a 0x5ec56683a504a6 0x10dc48883d1070a 0x21413282110b9e)) (q (w 0x153401f83f915b6 0x434006813b0b42 0x180c1958822807f 0x63c0d382cf0636) (w 0x54c01f8bc7001a 0x3409d824b04ca 0x2bac1798264810b 0x4ec086824b010a))))))) (q (q (q (w 0xafc1074085801a 0xc443a586f90d62 0xf7c1dd8085045a 0x127c28a85230b9e) (w 0x168427b824b0b86 0x17240a98bc7021a 0x3409d803f0156 0x92c0db82e4801b)) (q (w 0x344a5810d00f2 0xda42f98364801b 0x99400689c4807f 0x1e627f83de801b) (w 0x32042c04d11f9 0x360e3813b0496 0x11b44df85b505cd 0xae407f8231134a))) (q (w 0x25cc08940a1801a 0x21e41448844821b 0x3407f87a510da 0x49c091865a8227) (w 0x13b824a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(5,133605495619799),(6,129),(9,14966702233),(11,8781686107067412504746),(12,74357719596934550540116103),(13,1135043461780512846),(14,38689869474234035106930714),(15,136355683680375),(16,138553095839760),(17,2596450522304369823761299306692634),(20,103371643899044710104883282),(22,129208119345182),(27,8781708649255543324826),(29,1071953480082833547),(31,972895731106496662),(32,138550948356126),(33,86321998758027),(36,747749031476053077302207193095),(41,316949526094940692558018633739),(45,10551816850382935736334),(46,139100771664026),(50,258939181378332586044141539704386398770339032844328994),(51,16577806432),(53,316949526537802161915496316954),(54,2028471242300489109506482273075206),(55,13356496618756112220227),(56,14832328853),(58,74357129233564152391491722),(60,135806129561714),(61,9224480055968939597971),(63,133055068422323),(66,100949475365900790123454481),(67,1053905541636317214),(69,8486186851289478258711),(70,83568722632727),(71,12618009843414642122777),(73,3858494473146121242767440661569222142010277907),(74,767558490878627126439754121235),(80,20771662180299565965343007604910735439),(81,12765696388745191374922),(83,16107044961),(85,16980295867),(88,128655343706142),(89,16242131067),(106,1825580289944514897476308764278790),(107,846787561231138976052762238998),(112,1053964373293752467),(113,8670969634171383144587),(114,1278049),(115,95792390646165790491515755970568301646861304848465951),(116,66498963705999737037684882),(117,1139547611231699122),(118,223),(122,128649974784031),(123,12618104419557713788950),(127,63),(133,12765696388194831515674),(134,11745296415),(137,623994323983066610743913406543),(140,1278104),(141,102264782725178),(142,14564384969),(144,12322920481182758551566),(149,1819509228529057826),(152,74959156763271189135605788),(153,916148777717326163483845935154),(156,15704342625),(157,35667370210051597132808206),(158,10847144907794660253702),(159,129359785628263023530303550),(160,2596450522304369891319141471076394),(161,12322920481182758518798),(162,12322920481182758551622),(163,133053390217246),(164,981886985562972214),(165,104581381537580950206963790),(166,71949353768380840508076226147705618487),(169,183),(170,20771662187728113006100464118755090494),(172,9224444022773874647245),(176,16912711804),(178,8855473083357954695207),(179,6937420967582946143707958096347154),(180,102258474082319),(181,516151),(182,8781708651454231085231),(183,12322920480632667160590),(185,1080992561818869856),(186,37783396492997435614281784),(187,129207784399023),(188,2596450522304369688634067220054038),(191,1035927973007777808),(192,9335160513813859229871),(193,1139547607473242289),(198,12322934001327489499150),(202,2596450523211064165938328320229401),(206,103371201177185291808202822),(210,1058448728514674830),(217,1139539913844965591),(222,111230473072524620821037086),(228,8855419042361449373723),(229,15237587132714522099774),(230,7584211040),(231,2596450523211359444474287360557112),(232,1080992561818869790),(233,69291141348923243439236532818806235162),(235,1017933926738837618),(236,9335174031210750623959),(243,15938563407515485061182),(244,4746400796781139298797764129308698),(249,2596450522304369688633517128597526),(250,15436013623),(251,16241868923),(252,12322780866295170981919),(253,15495841549746455822398),(254,12685107230),(256,15348267597156779409470),(260,15790989454925808648254),(262,16175186152),(266,16980074648),(267,1135039063197065312),(273,11585104750433446281258),(274,11585104750433446281242),(275,11585104750433446215706),(280,15643415502336132235326),(285,119853277724703),(291,916148777717380262761916383282),(295,1139547611231772829),(296,11585118260682304167978),(298,516155),(301,422000315732401271932901431418968512651291),(302,12550799517),(308,16711630971),(313,12027736546106740891654),(314,100954456558775988602462255),(315,14795212040019890470978),(316,126450683093023),(324,2596457949037800486361735711146015),(325,12027736546106405347334),(327,7933018772341022417032),(329,9187550532977523703974),(330,131946630225967),(331,74357424408490929508499590),(334,138553095594014),(335,1094495120404390089),(336,74357129256082150528745622),(337,16980050095),(339,15643401989337891323963),(340,1139545961427353775),(341,9187586568372216447160),(342,1139543212648112304),(343,156),(344,126456051982432),(346,1966192),(350,2596420805395902320850798991982662),(352,12175256455500821782538),(353,272378244514514777173865578510),(355,619044377546772523840058360023),(357,131944684052510),(358,2765610947132962241939185136449246165952086030),(359,1966161),(361,269898132273184103145169764362),(364,5132068673194577446615333448900796),(365,13355786374),(366,7708172398800220013494626989596701),(367,1135033562417815654),(369,1108018015256666327),(370,1139543212648005808),(371,2596450522304591288283421685203006),(372,1126029114962854103),(373,2596457951153826611659595391402046),(374,37783396492997435882717244),(381,111225787599531549473382477),(385,14027415752),(386,37783285803524145505853482),(387,63145347830456800377835441619514777626),(390,12550865072),(391,85768417165343),(393,316946806048740053836638593038),(395,16242262139),(396,12470404365078758055954),(397,8855473083362115846231),(398,119859250684000),(399,67103463635411935287623830),(403,38689980141187678482087983),(409,302093943650396725571251470398),(411,37783285803524144297918512),(412,187092490366953620269975701096872924708057738606207018),(415,2596450522304369688629668636606502),(416,619044377546731988694229663878),(417,38690127697123120131727374),(418,316949526648482626907777875994),(419,129204831051806),(420,41543364942718668670308247054806638621),(425,36876702119275416187813944),(426,14020088512500851777563),(427,2596450523211359417449391061450808),(428,1540348728224276502),(430,133055739748507),(431,9224493531025170391091),(432,302093943761104205012525252655),(433,120409074057373),(442,14315123794700279283746),(444,2810228773244077409351322438320849946892042319),(445,2596450522304369657095123986726926),(446,8929282580954498908330),(447,626471413245801540925246644400),(448,136903762043084),(449,119311441690777),(453,138553096355963),(455,31131869222130632009891854),(458,138554169581598),(459,8892366571509669814442),(460,1126036812014010583),(461,2031736),(462,108208011521560239841525790),(463,2064508),(464,100949364703452945466384398),(465,1099011914909573335),(467,73450766923757856256327884),(468,139104530317527),(469,794702),(471,13577312604388730871887),(473,16845856882),(475,896344759624742105435148501034),(480,4193041052453353184219531882097124371404881967),(484,130572917796424315961196606),(487,121510733349021),(489,1126030764498763978),(493,1139543759182545066),(495,1982578),(496,12322785372643577421855),(497,74357793392920246743654550),(498,940910600227007776967636115516),(499,100949106403997718168330257),(500,316949526648469115558536011802),(501,11142342353119804121105),(502,104576695632176337960714314),(503,11585037196439035723823),(504,86441110967258649601458198),(505,562165413741641321675455296180960576946210),(507,72846377854976078946623658),(509,1826973),(510,16980074671),(512,316947410733069348378386087962),(515,194620672491619),(516,194621209362531),(517,194621209395299),(522,13651680605516021547109),(527,102261091418143),(529,119859250683934),(535,916151800548384033569820262416),(536,316948317353714637049302597674),(537,1139547611231699154),(538,4990074472087755407335686392832150),(539,1139547611231781052),(540,15704998011),(549,916150590515340939752727003166),(554,189),(559,128650310377568),(560,309521584070634994751219654685),(562,1135033564565299302),(565,176),(568,1094495670428688586),(570,1126033513009365167),(571,138554169581664),(572,136901748301977),(573,15827837887833084313622),(575,36271464193987385898582040),(576,2596450522304591288283420611297330),(577,13355992209000575352867),(579,11585118260681968443421),(580,37783396492999086156791868),(585,41875753083718380303666380654711029895),(590,9335124487216131956941),(592,916146359718112981084990226462),(593,138550948356192),(594,13651153631026661179442),(595,22838059607896500555048569751147375274215382638654),(596,97317316411540),(597,124826313804708163722133551),(602,108203104088588605979025455),(615,309521584070648515997811310680),(616,61149538735237690159718779691048222828),(617,38690127697123120064577550),(620,37783396492997436956704830),(621,9298140900131283918875),(624,1139541563112407154),(626,21270122666337997609209114745267953678),(627,626472017708697830293858042057),(630,128655343706179),(633,128657491189790),(637,427414925608038816663477260324189243523078),(641,1108014715849367727),(645,76170813119880326979903527),(646,119859250315291),(647,139104933011676),(648,386275982237193361288388370474),(649,139100771729585),(652,117653314789399),(655,1523775),(656,13724936103172250435636),(659,6442835983),(661,1135026959375114318),(664,131948911910927),(665,138553095839774),(668,103367511472571335861485647),(670,128657491943547),(679,1739632370828914305831133970386044294328188987),(684,8855274878243026100282),(685,304564685535858085533243981838),(688,76473708788204720000499900),(689,981886983817388059),(690,2596450522304369891298249743392794),(692,108203214782563297027104809),(700,9076892588182670106771),(702,91277847448039477437923375),(705,2072765),(707,11142315338119512449038),(713,309521583886109006670890401854),(714,104576584812092059776671775),(716,174245343505410955010862840492010058219582),(725,16980353243),(735,9335124485016840233147),(737,16980541675),(739,104580717454762406530474014),(752,15772115098),(755,247607957310063223078670909446),(770,14351864145614343323654),(772,14499438098204019736582),(773,14647012050793696149510),(774,1747451634491129890),(775,14942159955973048975366),(776,15089733908562725388294),(779,3481969),(780,3514655),(781,3547451),(783,222109201014823),(788,122407096840672632358789126),(789,3547423),(793,3318049),(794,1787984031137464354),(801,3187043),(802,1139544312226996437),(804,119859250683982),(809,3547439),(813,2393596696664114799487050347364366),(816,3547447),(817,11437499272096421175334),(820,139104865894635),(824,886400735498758529246915125295),(829,3187015),(831,14942313105852063088706),(836,15973343398),(839,11437373169657520111647),(842,3481935),(843,3514703),(848,3383639),(849,3449175),(851,3514711),(853,316949526353235657380768178207),(856,3514715),(860,1126035162947895471),(862,138553297944777),(863,11437499272096421175318),(864,111225640025575111036100625),(869,7505115550093248009750285254524978),(871,3481959),(873,1974429),(875,1094495120403939478),(877,3416427),(878,2974043),(880,114852565098911132447154205),(886,128654538301536),(887,1130532713315066002),(888,8966117539351138853014),(889,11437526291494759424041),(891,3449203),(893,13761568335255637671942),(894,13577366650333239574576),(900,14020088508102268911676),(901,1085498366912733360),(907,302093037066712479041694851134),(914,11437373169657520209951),(918,1425454),(933,111829918476942290041921591),(935,108202661326189092844003375),(936,9187564043226314096814),(944,108202698242195238399959087),(947,111829881506892948957519927),(994,12617969311018801094687),(995,6715407572583371096198),(1016,1117010367815032890),(1051,4192710258614144095408718211193115768867061794),(1052,13208413754460270772294),(1053,1135024762164027481),(1079,126449676247070),(1088,95665095704625),(1089,12322934001327489499206),(1094,119859250683920),(1095,131956831797359),(1099,1117019159009239136),(1100,3449209),(1101,837722313356206107),(1102,12618090910408166268950),(1109,131947905556510),(1110,12618009843415447429145),(1119,131957100691567),(1121,136353804632183),(1122,136354878374007),(1124,747786512751789624077268008974),(1128,1139543212648243404),(1129,131956831281248),(1132,103914385932318),(1134,1126020315916615837),(1135,3449143),(1141,3416379),(1144,4237642543515028428393852329292736487647207458),(1145,184),(1147,6936818044912077586578),(1148,16980590812),(1149,3481903),(1153,86744781268204455561838614),(1155,117659958960158),(1157,2393596706639118028016075976294470),(1158,1540271),(1159,2072751),(1160,139103053766856),(1161,1117010367546597430),(1162,13355929156955920621615),(1163,3416445),(1165,14315123807345938333762),(1167,136353804115998),(1168,136347428249630),(1170,73450582456316567458594962),(1172,1540267),(1174,3652689535766555082758),(1175,136351656632416),(1176,2474746143630839403718395256160282),(1179,100949475365906288218857486),(1181,3383631),(1182,13356005721448725102666),(1183,3416411),(1185,127243907148985244444270679),(1186,1139547611231748312),(1191,8322285614),(1192,2072817),(1195,131957099716638),(1196,15435948062),(1197,15704383518),(1201,9150670558927857172656),(1202,138554170359931),(1204,138553096110173),(1209,1433757),(1210,8486484158686758821927),(1211,175),(1212,16040878255),(1214,46),(1215,1126035162545242287),(1216,1135043453391888414),(1217,3416435),(1218,747749033136291575730863915022),(1220,1507503),(1221,1085498367919358128),(1223,1139543212648317117),(1227,1139544862318485724),(1229,916112505662629218849355423799),(1231,67103316034431699526033555),(1232,8191345281055680061587),(1234,3481963),(1236,11585073225236054728730),(1238,136355616964654),(1240,1121528814205984944),(1241,131953073061937),(1242,1135039055748030576),(1245,1507374),(1249,3449191),(1251,1107986124788383795),(1255,1507377),(1256,1286190),(1258,137451504222362),(1262,74357904041855093361516698),(1263,9076798001593970139286),(1264,15975362285431414972430),(1266,138548935098399),(1267,1126002723126485146),(1268,2535581007851665260734022372622370),(1269,309520677191744295698673778750),(1270,16577749207),(1273,75566497802060897743159500),(1274,132506654998729),(1277,1139544862452711644),(1279,1126002722589614234),(1280,76171551124786456609702066),(1281,1085464278964977830),(1282,16980050077),(1288,128655343706208),(1290,886400735683257500131486654502),(1294,119857236893723),(1295,1135033558256771143),(1298,1139547611231781084),(1300,9335052420824926757018),(1301,74962477695186041887801510),(1303,623997346814250652546679603410),(1304,1108019115171078366),(1306,1139548160517701789),(1307,74962293209729256948105416),(1311,100949475365906288218857546),(1312,9298276032309361516649),(1313,103371201321300480420937750),(1315,16617114724944771795730637837180223498),(1318,128658296397854),(1319,1135009368933523471),(1323,32040297801453765893636102),(1327,1441853),(1330,1540153),(1332,12617908281),(1333,896305464738879200474060775471),(1335,2028466291749552967052931537059858),(1339,16108044399),(1340,1974459),(1347,1540145),(1351,139103053611165),(1353,940873120095352198418110701660),(1355,609139647531830052522932469958),(1358,76171477315286115515269330),(1359,152),(1362,2039993),(1363,499769),(1364,7969898747490334834823),(1367,133606435250398),(1368,9076870067985174831270),(1370,75566792792319196128297106),(1375,16912449567),(1377,123315045737123898500644930),(1380,1121531563520761913),(1381,1126036811812757726),(1387,16711549081),(1389,1121525515335483611),(1391,1121531562716496025),(1393,9224462011331243327658),(1396,139103993299101),(1397,1139547610694869214),(1402,9335174031210750632136),(1403,9335174031209609765079),(1408,9224444022773874303146),(1413,1139548161054310577),(1417,1126035162746544343),(1419,123615100291544634567647238),(1421,1490998),(1423,12550848575),(1429,1139544860909068476),(1433,130870278536229392593797134),(1434,1035927975088218151),(1436,619044377546731985943639015570),(1453,13060772240176380764199),(1454,1035927976296177703),(1456,224308023312483),(1458,385039),(1460,119853948862539),(1467,1135026963334570077),(1471,6936818044912077586583),(1479,109416531346112680586731562),(1486,15704383535),(1503,4237642504635109554163058745624980222785298480),(1504,12349472829),(1507,1753174),(1509,117570471193471488694116358),(1513,117570471175457090184601610),(1526,122406174417886809864421391),(1527,116010960470195),(1529,1139543212648169648),(1531,136355683942519),(1538,136905372786877),(1539,7449870383),(1540,1080983764786307162),(1543,15637487750),(1544,104576695600647841765384221),(1545,15435948079),(1548,126456051982423),(1549,16107036719),(1561,119859250946183),(1563,102814874558598),(1570,126458199982199),(1575,126456051982451)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570697 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x341e1849505d5 0x32c15d810a82f7 0x24e0638092838f 0x7ca090ca6f0241) (w 0x1ac2a081c30326 0x2cd20c9c00d04ae 0x20a2027c17f009e 0xc941ef41f38b1e)) (q (w 0x8462d483de841f 0xf7a114c55307bd 0x169c1ef422d8a92 0x94e20683de8497) (w 0x104a12cc4f10a59 0x14141ef426189e2 0x75627881d484fb 0xf7a148c59f07bd))) (q (q (w 0x342b842b98a46 0xafe006856a8577 0xf7a164c00d0ad9 0x14241ef42d78646) (w 0xbce00684dc85d7 0x1702190c00d09bd 0x15441ef4323801a 0xca6278855c864b)) (q (w 0x138a195c50107bd 0x13c4208432d801a 0xcc64ee83de865f 0x5e219dca2f07bd) (w 0x28941ef4179801a 0xd6e4fd83de867b 0x1aaa0cac00d0329 0x2a741ef4365801a)))) (q (q (q (w 0xe162788a9686d3 0x73a0e5c00d0395 0x340f341cf801a 0x7ee00681fa83cf) (w 0x822100c00d0401 0x341184209801a 0xe4632283de8463 0xf7a16ec00d05b9)) (q (w 0x2abc1ef43a595ee 0xf0e49283de875b 0xb9a1aec4f106b9 0x28041ef42e7801a) (w 0x3ae07583de87bb 0xf7a1d1c3a307bd 0x10dc1ef43f588ea 0x104659c83de881b))) (q (q (w 0xf7a209caf507bd 0x1b5c1ef429f853e 0xc1e0068306882f 0xcfa193c00d064d) (w 0x341a1433f801a 0xd1600683448687 0x72210c4f117ed 0x13c4334401d801a)) (q (w 0x10b651883de8853 0xd5a21bc4f10d95 0x13c40a34357801a 0x1ee03d83de828f) (w 0xf7a00fc4f1003d 0x34269400b8016 0x110623883de887b 0xf7a127c24f07bd))))) (q (q (q (q (w 0x3401143a7874e 0xf7c00683488047 0x6e278801a8693 0x2b8a200c00d0801) (w 0x10cc1ef445389e2 0x11764a283de8867 0xa22035c00d00d5 0x340a04289801a)) (q (w 0x10c600684308283 0x1342231c00d0955 0x341bd446f801a 0xb6616c83de86f7) (w 0x2ad2123c4f1048d 0x10d41ef447189e2 0x2ce27880b2886b 0xf7a18bc4f1062d))) (q (q (w 0x12021bcc00d06f2 0x342724475801a 0x4ce278813288fb 0xb321edc4f107b5) (w 0xb1c1ef42cd801a 0x1206006854e858f 0x2a4a1f4c00d07d1 0x13c40fb4485801a)) (q (w 0x124600684a683ef 0x14a24ac00d0a21 0x342b24053801a 0x126e2bc83de892f) (w 0x16620f4c00d03d1 0x13c41be449f801a 0x1056278841486fb 0xf7a253c50f07bd)))) (q (q (q (w 0x1bc41ef43418682 0x1fe278807e8957 0x4fa249c49307bd 0x34189413f801a) (w 0x13c400683c88627 0x13460068bbe8793 0x39a15ec00d0579 0x3419c40e7801a)) (q (w 0xce61d483de801b 0xde20ecc1d907bd 0x23ac3fa80ef05ba 0x12c41008917127e) (w 0x20f42c780ff10a6 0xc1c11342dd90b2 0x164406183c50472 0x20f41bb88488187))) (q (q (w 0xc1e25c872c844f 0x210a1bcc36b178d 0x240c02d43a99812 0x17ac515897487bf) (w 0xa442d082610bda 0x1cb225cc12d0b46 0x80c25c84d38546 0x1f6c0e1817903e2)) (q (w 0xf2433085350b12 0xa442d083a91092 0x168c2d287f304aa 0x135604481530973) (w 0xd3c27e89c70971 0xa041b58bc70696 0x10141a9883906de 0x17ac2f78a2b1082)))))) (q (q (q (q (q (w 0x211442182610bda 0x8044c182310d9e 0xea414888490a6a 0x16943f982550b42) (w 0x80c26a85890b46 0x13762228a14869f 0x198c26fc1530fb5 0x1984101834f025a)) (q (w 0xea414888490792 0x16943f982550b42 0x14d426e434f8b46 0xfa412d879a89bb) (w 0x70c269858902be 0x210c09681530fb6 0x14d41e486610ca6 0x16841d482911092))) (q (q (w 0x168c2d287f304aa 0x28ac420425b869e 0x9842f684dd0793 0x8c436788451086) (w 0x16841d488490a6a 0x17ac12d858904aa 0x168c2d287f30522 0xd34140837889a7)) (q (w 0xd4c41c84fd06de 0x17ac2c485ef080a 0x7941e482910a6a 0x1f6c25c81c309a6) (w 0x13541a7825b03fe 0x8c410086cf1306 0x17ac2c488490a6a 0x210c14882610bda)))) (q (q (q (w 0x9542d083a9108a 0x7fe2d185a50fe6 0x161a084c1090f35 0xfbc11a8109150e) (w 0x79c30d865307d2 0x1e6a12dc58904aa 0x18c03586090192 0x4f4004815b0c82)) (q (w 0x53c01d819f0032 0x9842f685eb034e 0xa443d988090b42 0x1cb4096841d0b12) (w 0x662d185a50fe6 0xee2d181030f35 0x77c03486fb0a41 0x58c27c84fd066a))) (q (q (w 0xec035801d08d2 0x110c12d80190642 0x7b409680110526 0x9842d985ed0cc6) (w 0x211442187b31012 0x19840e181ff0abe 0x260c118861703ce 0xea414885410402)) (q (w 0x16943f982550b42 0xa8a008c5890b46 0x4241f440198406 0x79400c872d130a) (w 0x194c0e185a11086 0x954148854103ce 0x16242d185a50fe6 0x18345e5879a8077))))) (q (q (q (q (w 0x76c41f87b31012 0x186c09a83e907de 0x79c33081f102a2 0x1cb2031c2550b12) (w 0x4401d80630032 0xa442a081c31086 0x16943f985a10752 0x17ac15540118b46)) (q (w 0x2104099851503fe 0x8044c181c30022 0x9542d083a90a82 0x16242d185a50fe6) (w 0x146421240198522 0x17ac2f7844307c6 0xdb45e3403b8112 0x17ac2f7828106a2))) (q (q (w 0x1a72031c0890612 0x2f1c18c838104ee 0x18c2128447033a 0x1a401d858106de) (w 0xcd400c820303da 0x101409984fd0a2a 0x1b3c4c180111082 0x8c410086610d4e)) (q (w 0x15040e181e70412 0xa442f5858903c2 0x2114421883f1012 0x1fcc12a85a10752) (w 0x137c0ff85a30b4a 0x70c1f440118b46 0xdac1ae82288033 0xf2c230403b807e)))) (q (q (q (w 0x18e35181fa807f 0xc02084c53f113a 0xb544f982c711a2 0x8a4220829f041e) (w 0x4f612c82908267 0x2a0a8c2c50881 0x5da0b1c8c3003e 0x12c1a1417784a6)) (q (w 0x7960da82e4833f 0x1cc439680cd0031 0x150408b890f0e82 0xa820f6c1531636) (w 0x10145e384fd0612 0x22455887a10942 0x1bdc0f58179025a 0x7ec13f81c30cc2))) (q (q (w 0x255c3c987a303ce 0x9842a0820303da 0xa442d0801104c6 0x16242f585ed0b4a) (w 0x2c6c0b589510bde 0xf641ea83d702a6 0x15d41504011849a 0x2245e3830907f6)) (q (w 0x5e43a5847504b2 0x98c58582030a2a 0x9341ec83d704ca 0x7ec37b81c30f36) (w 0x54c58d816b0a82 0xf54279895112ae 0xe0422d845c83db 0x7fe0fa8921120e))))))) (q (q (q (q (q (q (w 0x9940d38b651191 0x79c32989730e5a 0x5ac3c981ed03fe 0x4412681531636) (w 0x13cc1eb83d904fe 0x7b64a8895707aa 0x36c2b082eb00e9 0x60c28983db070e)) (q (w 0xfec494821513aa 0x2ac1328b0b0b8a 0x44126815303da 0x1d61eb83d904fe) (w 0x1ea20c1c37706a5 0x2ac2118183049e 0x98c101800b178e 0xf540a98b1b02d6))) (q (q (w 0x1e9401687a1049a 0x7fe4b9878e83db 0x198409b8a650cc5 0x2cc0b584af03ce) (w 0xa3408e8384842b 0x8543d083fb0aae 0x47a08ec7a504fe 0x18cc314815b0092)) (q (w 0x101c26386c70916 0x1e343ca816b0f42 0x1e5a024c40308ce 0x28c159804900ca) (w 0x10041888767115a 0xeec3c9811d178e 0x1e6c3c6879f01de 0x1a9c34b81e70ca6)))) (q (q (q (w 0x7ec37b82090d62 0xd1c0b587a50966 0x114a024c0b302a6 0x7b40ff80491252) (w 0x54c58d895100ea 0x9341ec83d507ae 0x64c1bd40118022 0x161a032c4b30093)) (q (w 0x44441e407580be 0x150403240a38ef6 0x4bc0d4819880cb 0x12cc0838bd30c1a) (w 0x4760ed823c820f 0x64e203861f09f1 0x1b1c339811d064e 0x31409b81350c1e))) (q (q (w 0x1940bc81f10192 0x1bdc0f386610386 0x165c2a084b303f6 0x198c5ad84f8823b) (w 0x41c36381db03be 0x74035815d0c1e 0x25c048810307d2 0x194c33086f7023a)) (q (w 0x150425981e703f6 0x14e2048c1c30b2e 0x1a8417a83f3066a 0x1ec03b8416812f) (w 0x8a410883c303ae 0x3ec03981d480f7 0xb743be4073845e 0x1bdc0fd41039036))))) (q (q (q (q (w 0x10042dc8474823b 0xc442c58541003a 0x2cc08441d78386 0x7b634a823083bf) (w 0xd0a0ffc2f50579 0x6ac0cf4215834e 0xddc03180f6833f 0x18e3cc87a9123e)) (q (w 0x82207bc45f109d 0x20ec43f422f88f6 0x1d040738748849f 0x1cc4399873d0e56) (w 0x90449488f684b3 0x9de20f87f484b7 0x662149c1430755 0x1a5c3298143166a))) (q (q (w 0x23ca0ccc20903ce 0xc0528043015e 0xb2c464404382a6 0x194c3968b6506f6) (w 0xa7e28f8a7703ce 0xdec0bc81c30f25 0x2bc074800b0166 0x98c28f80890406)) (q (w 0x37406d8249017a 0xc05480a50086 0x6c43e340a982a6 0x54c60d872d0543) (w 0xa8c0548b1a8547 0x54c0218039007a 0x54c15040a98006 0x2d9405442a18006)))) (q (q (q (w 0xe401e82a10e5a 0x58c07440398086 0x36c06e80af0426 0xc05280430492) (w 0x924131803902a6 0x27c00440038da6 0xaec28b824e8073 0x13c599403d8592)) (q (w 0x10e609833f03ce 0x98c0d3823509a1 0x432027c20304ce 0x1e74052c9890426) (w 0xecc4b981028153 0x243c0a9892f07ba 0x100c5b4893c815f 0x2240768435015e))) (q (q (w 0x7ac0f78bc70372 0x1e74344812d0d1e 0x237c42c80670406 0x11dc10086db03f6) (w 0x5ac054892f121e 0x214c25681530fba 0x121c3fa40af90a2 0xf7411f877d0372)) (q (w 0x17b44bc826512e6 0x19c0d8879d015e 0x11dc0f3861b10b2 0x5ac054892f121e) (w 0x214c25681530fba 0x297c24440af90a2 0x6c44878859015e 0x214442987dd02d6)))))) (q (q (q (q (q (w 0x23cc054885702a6 0x20f44b481e88153 0x6e40e183dd0422 0xfdc3be80bf1262) (w 0x5ac497896312e6 0x8d43ce81530fba 0x253c2d987f50406 0x62427484eb031e)) (q (w 0x280c0968a1100ce 0x13141338a7902fa 0x2be05481b504ca 0x5f405789b1072d) (w 0x2a40da82650312 0x4840a140a982a6 0x36e2a68b12815f 0xd62074c1b71361))) (q (q (w 0x2aa081c8070132 0x57c0a0410d8b7e 0x9c4136872d060e 0x1fb412a846709da) (w 0x202c08887748243 0x165c4cd41638da6 0x7e20c4c26f04e2 0x16520f4c4bf03da)) (q (w 0x7a20f6c26f04da 0x1e520f4c26d04d6 0x9b41f6416382c6 0x16740f6423f84de) (w 0x99e0fc879483db 0x1a5c13342a1900a 0x9ac33842a38da2 0x58c40884b304e2)))) (q (q (q (w 0x162c28b82e68557 0x99a15dc26f04e2 0xe9a15ec26d04d6 0x7641c883d1074a) (w 0x1b6c236848d06b6 0x9b415c82bd0d22 0x76640284b304e2 0x131c40685450555)) (q (w 0x1b6c4e1893d101e 0x9c413686910d26 0x9ac15081631022 0x7a43ca42a184da) (w 0xdbc0ff880a83d3 0xf341e883a70776 0x131c18b853d05b2 0x9ac0f482ab101a))) (q (q (w 0x17b4259825704da 0x204415e86931386 0x76440741ff82c6 0x14ec4068813098e) (w 0x7fc2ed85450a82 0x90c40281631022 0x76615088150156 0x202a0ffc22d0bed)) (q (w 0x9bc136824393d6 0x1d5408a880a8543 0x204a009c0130f2a 0xddc2c582c783fe) (w 0xbd434a890b0462 0x9bc136826b1106 0x4c0ec85b11016 0x201c2a380ab102a))))) (q (q (q (q (w 0x58c40884b3100a 0x2022009c7c304ae 0x151c40a80130486 0x9bc13688070156) (w 0x20443e184b304ae 0x2cc0f4401382c6 0x202415088150672 0x270c15542438966)) (q (w 0x43415e880d0d26 0x95c0ec824307f2 0xd02086c1631022 0x94c07183690926) (w 0x4fc155880f101a 0x220c34986971386 0xaec114820f1016 0xe64409810d102a))) (q (q (w 0x9ac12185b107f2 0x2044259825704da 0xb1a071c1d902c6 0x150429d80ed0766) (w 0x764402801301c6 0x29ac40740138f86 0x7b4404807b04a6 0x7e4348893f0db6)) (q (w 0x1fb4138826d04d6 0x176c0fa85410f2a 0x58c40884b30026 0x7a2071c1e10f86) (w 0xaaa086c8090b3a 0x1ec129880d0546 0x784136826b021a 0x203c3f687c304ae)))) (q (q (q (w 0x43600980e30242 0x4340c485970239 0x1f0c259825701c6 0x4c3f681631022) (w 0x38e08187948027 0x99a081c8070a8e 0x4c08186a50d2a 0x20143e1826d04d6)) (q (w 0x436441880a8027 0x9b413582310d2a 0x20342578255100a 0x43208ec1631022) (w 0x20e436881218d2e 0x1fb408e82691026 0x2034138826d04d6 0x47640281631022))) (q (q (w 0x11c26b81a500dd 0x10ac0b78145025a 0x270c34a89a5084a 0x9b413581fb0462) (w 0x2034257801304e2 0x47440281631022 0x2cc26480da80df 0x7fa06dc589062e)) (q (w 0x205209fc0130992 0x14f42c683a30572 0x36c09f880f081e 0x1a4c4e188391026) (w 0x1624076880b1106 0x9b4135816b00de 0x2044406801304e2 0x482037c80502c6)))))))) (q (q (q (q (q (q (q (w 0x58c408826d04d6 0x1a8c07140db900a 0x694023816f0d26 0x474402801304da) (w 0x1b44215812d00de 0x58c40884af01b6 0x1be406826b04e2 0x203a071c1e1163d)) (q (w 0x9c4136893d00de 0x36c36f81631022 0x1bc1fe881480df 0x4a037c013023a) (w 0x1fb42c5881507fa 0x9ac086411d8b2e 0x1a9434a880504da 0x1674404807b0206))) (q (q (w 0x78412981770fda 0x40e00981631022 0x163440a80ed09c1 0x132c08e8103101e) (w 0x1fb2037c01300de 0x2012071c25501c6 0x58c40882090962 0x1be06d806f01c6)) (q (w 0x204c076854103fd 0x151440684cb0a76 0x8fa009c01300de 0x2054404893d0dba) (w 0x92c1488211101e 0x2044138826d0026 0x1bc2a085db02c6 0x54c3ea40139016)))) (q (q (q (w 0x2ac42c40138026 0x42428a8ac880df 0x36e2a0847502f2 0x2afa071c459087d) (w 0x40e2c587ab0b16 0x291a084c3e70e51 0x43c3a1410d8026 0x4863c2811d8f4a)) (q (w 0x4fe122817106f9 0x88a0a2c3250935 0x29dc1d04163846a 0x2ba0b5c82310da) (w 0x2be07f82090d2e 0x1e9460d853106f5 0x5c607f819682df 0x16a0bbc0ff0335))) (q (q (w 0x3fc0f7405b81fe 0x65e07f81ea8313 0x5d20cdc0ff03e1 0x3fc0bc417581fe) (w 0x65607f819482f3 0x73a0d2c0ff0395 0x3fc38b41cb81fe 0x76607f81e6839f)) (q (w 0x8020f0c0ff03f5 0x3fc10441e781fe 0x7ae07f823083d3 0x20f6c0130c15) (w 0x4c30740018026 0x7c6009861083df 0x246a0fac0130cfd 0x4c30241f98026))))) (q (q (q (q (w 0x806009860883f7 0x2c5a104c01313d1 0x4c41b42318026 0x90e07f82ec847f) (w 0xcda122c0131585 0x4c5f6425581fe 0x99e00985e684af 0x352135c0131795)) (q (w 0x4c31440d58026 0x9be07f835684db 0x8a138c0ff06c1 0x3fc0aa402381fe) (w 0xa8607f840082ab 0x1362151c0ff0665 0x3fc14442ab81fe 0x50607f81408513))) (q (q (w 0x118a15dc0ff0861 0x3fc23a42bd81fe 0xb5607f847c858f 0x1202166c0ff0599) (w 0x3fc04a42d981fe 0xb7607f8490812b 0x164a172c0ff093d 0x3fc09842e781fe)) (q (w 0x4c07f80e68263 0x5ee07f817a81cf 0x32175c01309f5 0x3fc049400d81fe) (w 0xbb607f84888127 0x662021c0ff0085 0x3fc01f419981fe 0x60e07f8182807f)))) (q (q (q (w 0xf7a031c0ff00c5 0x3fc117430181fe 0xc6607f83f0845f 0x41a190c0ff1309) (w 0x242083c01301fe 0x25a048c01301fe 0x3fc0eb40138026 0x75e07f8258812f)) (q (w 0x77a06dc0ff01b5 0xfe425540ff81fe 0xe003800283bf 0xb8a003c5470129) (w 0xe4c07f40958a9a 0x96625d82c281ff 0x35a161c4bb05a9 0x150400c40d78a6e))) (q (q (w 0x5b6264816c8033 0x1582014cc190051 0x133c17242d58a9a 0x28625b80a085c7) (w 0xf0201ec4210079 0x14fc16e42e58a6e 0x86610c817085bb 0x75e3a181d70e51)) (q (w 0x1ca43d086c10f51 0x22ac0de43338f4a 0x45c3d287a30596 0x313c03d8c44837b) (w 0x88c0188224866b 0x1cb425f83aa8447 0x1042112c0e512e6 0x237c0f0433784a6)))))) (q (q (q (q (q (w 0x198c056819a8673 0x5e2056c1c30a82 0x15040e1801d154e 0xd06330819a867f) (w 0x194c11b815d020d 0x1940ec801d00d6 0x2c6c2a084b30122 0x106c306406b82a6)) (q (w 0x70c0ae84f903f6 0xf140984107824a 0x7620aec55f0486 0xac61588b5d0682) (w 0x4c63c581310f09 0x5bc032816906f5 0x22032c5411836 0xabc54f809d0006))) (q (q (w 0x30cc0c2825c813b 0xa3c16d899e84bb 0x974004807d008a 0x3b407d8101006a) (w 0x301a01ac2af153e 0x92401a407d844a 0x3640044035855e 0x9fa004c2af01ba)) (q (w 0x2e40128015063e 0x2404f80450706 0xd422a80fb0202 0x961578a9f01da) (w 0xd61c3809f1551 0x2422a84a904c9 0xabc54f83cf006a 0x62c16a4009804a)))) (q (q (q (w 0x93401d836b01f2 0x9ec1c386bd054a 0xabc54f802701da 0x9e04e8009004a) (w 0x1fd4396806b0015 0x30dc18e88530362 0x3bc3da884d0f3a 0xb8407c80bd0012)) (q (w 0xabc01280b90706 0x9c23581b708aa 0x20a201dca9f013a 0x2c0598175039e) (w 0x6dc01d8225014e 0xe6c547853b08d6 0x80c109836f070e 0x27401380b70172))) (q (q (w 0xabc54f81531636 0x9e00480250776 0x4fc12a80f503a1 0xabc00582cf0556) (w 0xee58d853b0776 0xec155813f042d 0xad41cd84b30016 0x3e43968c3308f2)) (q (w 0x69c0c281b1036e 0x92400483bb02a6 0x9401a8a8f073e 0x99454f8027055e) (w 0xaba004c2af0492 0x54607400b8da6 0x5607680bb06d6 0x2b7c00a80030071))))) (q (q (q (q (w 0x2042a683890426 0xe1578a9f0012 0x5654f809f0139 0xcca012c1bd03ad) (w 0x542013c73f022e 0xe542998035879e 0xd43a040398206 0x163401c81170042)) (q (w 0xa4a010c5b30206 0x7a434b82cf16ca 0x14ec157827f0042 0x9a010c2810736) (w 0x22644e186e705ca 0xeac0a186931276 0xa6414682cf16ca 0x3b41b582810042))) (q (q (w 0xe6c04181531636 0x2d410180150006 0x1cb400580a7044a 0x2a7c00488f312e6) (w 0x9544314021855e 0x69c58083ff04e2 0x994494810302ea 0x17c42ab822913da)) (q (w 0x25cc39680210bd6 0x14ec0058225014e 0x54c58d80030736 0x23cc22a82030b66) (w 0x24a45804021855e 0x17c44f6806704ca 0x156c0cc40278bd6 0xba4427889716ba)))) (q (q (q (w 0x95442886ef01da 0x25cc39688810096 0xc1cd853b0106 0x1cec3ce81531636) (w 0xdac140836710a6 0x11540408021004e 0x23cc05a82af0016 0x540768a9f0012)) (q (w 0xd600582ce804f 0x214c01a81cd004d 0x2142010c00b0042 0x12bc256884f0366) (w 0x6cc1cf402781da 0x76201ac0ed0042 0x214450887f513c2 0x169403888f88073))) (q (q (w 0xee040815304b6 0x1cb4440804b0071 0xdb2022c73b0152 0xc741148281041e) (w 0x67c09b80910ab6 0x3bc076804b0356 0x1cec42687b5002a 0xd444b884f0fea)) (q (w 0xec3ce8027008a 0xabc0048021073e 0x2c6c1cd853b153e 0xc005885302a6) (w 0x8a013c021129e 0x223439c83bb019a 0x24414881df11f2 0x45c39e872b0e62))))))) (q (q (q (q (q (q (w 0xc1cd853b01de 0x89401d81531636 0xd9c184872d014e 0x2434132818705aa) (w 0x3b4041800b004e 0x93413180b5002a 0x24010839f055e 0x4f42e84015953e)) (q (w 0x61c00a80110b9e 0xc004808304ca 0xe7c157824d004e 0x72001ca9f0042) (w 0x92c19b4009943a 0xbec0fa812a802b 0x16d417940218a3a 0xafc01082fd0546))) (q (q (w 0x1b9c37f8207040a 0x861bb81a504de 0x11fc0ed81dd0645 0x7e433d828a804f) (w 0xee10883f4806b 0xc601880330281 0x2442022c1c30335 0x12e253845d08b6)) (q (w 0x1d3c0cd81b906bd 0xf543be4067826e 0x21fc144882680d7 0x1c642488710f52) (w 0x2142040c5151655 0x6c40b640838272 0xae42e1409182a6 0x27e44d883c813b)))) (q (q (q (w 0x282022c0990089 0x1e6c3d587a30622 0x21e0598799010e 0x27d2050c4450041) (w 0x26458d40b585de 0x102c0f886c8816f 0x2ee0f988188173 0xb2206ec0e71085)) (q (w 0xdcc01a40f58406 0x3fc02d829b001e 0x7643158319045e 0x7a4358810b05a2) (w 0x52007c2a10622 0xc9419882d7028a 0x66a00ac0ed04a6 0x28a43be40358436))) (q (q (w 0x9f44c740f981da 0x3ee24c89970b9e 0x3b424c84e7146d 0xc0c07d83b08203) (w 0x8441568bf31222 0x244409940fb81da 0x8a410789df0202 0x2f1a080c0ed0422)) (q (w 0x2260448101016e 0x1b9c37580131285 0x15643f7401386ee 0x126424e898a816f) (w 0x1edc18287bc8203 0x1cb2085c1250252 0x4e450841258152 0x5dc10e819a8257))))) (q (q (q (q (w 0x56413f41338bb6 0x54099812d1562 0x166c09584c704a6 0x1cb4192821102a6) (w 0x4f61ea8ae88267 0x1fd442c81731229 0x5040f88b60827f 0x79c36d815f0906)) (q (w 0x206c25888528287 0x161c09c8038828b 0x161c20381068073 0x194c0f086f702e2) (w 0x97a083c59703b2 0x5460d3819102c6 0x41c20381dd09f1 0x8c436481510b0e))) (q (q (w 0x4ec0228135025e 0x1bdc329861b0406 0x5e408280c511be 0x70c03281e103b2) (w 0x2642a3841d0b2e 0xc5e381531636 0xb4403641079836 0x73c14182870f8a)) (q (w 0x151c0f486a706ca 0x1454163406d8066 0x84c06a8585038a 0x1fc41a582870a96) (w 0xcc03683e106de 0x1940f48697031a 0xbd4088811b03ee 0x1fbc3fe81690fea)))) (q (q (q (w 0x306c08387f70f5e 0x54c58d80990a8e 0x2622019c003178e 0x165c0e181790406) (w 0x54c58d80990a8e 0x1b613b8003178e 0x1b406ac2250289 0x46e1c980330e5a)) (q (w 0x3fc0638371015d 0x1fbc0b487f5016e 0xcc03287f70f5e 0x2642a38c1b020e) (w 0xc5e381531636 0x1cb2019c11b0166 0xce06a803300da 0x8c40f786c90325))) (q (q (w 0x741f78223018a 0x186c0f086f70386 0x4d4091859703b2 0x1240828218803b) (w 0x1cb400ec151003a 0x186c10180451312 0x7640bc88df0ca6 0x2f1c04c854703c2)) (q (w 0x2c6c0e185970006 0x4e4376404982a6 0x1f43964065860e 0x1e22024c41d0092) (w 0x30141248443007a 0x26a405f8951041a 0x53432c870711d6 0x99410182350d7e)))))) (q (q (q (q (q (w 0x165c02481b51312 0x2f1c0a98b1b0132 0x9dc01984c30006 0x186c329801c8067) (w 0x2640bc820303b2 0x78446f80450386 0xc5e385470b2e 0x4aa00ec1531636)) (q (w 0xdd4392403d8b36 0x4d413382eb04d6 0x5c4190877f029e 0x41405f80c90276) (w 0x194c0f088df0132 0x2f1c2a381d90c36 0x372024c15f0006 0x72426d813b107e))) (q (q (w 0x2642a38105019a 0x1c92036c003178e 0x4d412f82670406 0x20fc12681a70352) (w 0x72403680390642 0x237c08280cd0192 0x151c0ec865303c2 0x54c58d8003178e)) (q (w 0x8ec04f406d8106 0x8d416c407d819a 0x28c5bb8161121a 0xc5e3854712e6) (w 0x13841c581531636 0x3b405480830066 0x10641b881f8816f 0x245414187c5056e)))) (q (q (q (w 0x59c18483b7027e 0x1b2434f83b90812 0x50c13582310566 0x31409d8321026a) (w 0x26405e81050192 0x7a4353808302be 0x79c36d81d90ca6 0xe4c0018bc70a8e)) (q (w 0x20a2063c0ed0422 0xc64085881d01ce 0x20c04c80c702de 0x2f1c2a381e90c32) (w 0xf5402440c78006 0x4d40a182b3076a 0x41406480c50642 0x151c0ec8653017a))) (q (q (w 0x3b41088003178e 0x1074063829f0093 0x20c39680330132 0xc5e38547007a) (w 0x158a063c1531636 0xa7c036c03d00da 0x2642a3803d018e 0xc5e381531636)) (q (w 0x86c0bb40c78e5a 0x9fc558812d0336 0x26408283d3058a 0x194c0f088df098e) (w 0xc5e3854703b2 0x3765b2837a819b 0x1cb41928099019a 0x2f1c2a3824b04a6))))) (q (q (q (q (w 0x33600a8b1b0006 0x1aa432986610265 0x93c19d83090f8a 0x54c58d8099149e) (w 0xcc1928003178e 0x41e2c882690e5a 0x41410f82210cb5 0xc5e380990a8e)) (q (w 0x189c47d81768217 0x16e180805b043a 0x164293813d061d 0x2ac4096810b00b6) (w 0x334083849d04fe 0x2c6c04c8547002a 0x94c3968003178e 0xc9406384c70496))) (q (q (w 0xf4a00ac1530066 0x143404f818d0566 0x37426381050392 0x2642a381e90d2e) (w 0xc5e381531636 0x31c12582530e5a 0x2232063c0150066 0x54063831d022e)) (q (w 0x31e076803a802b 0x31a066c2031781 0x132c05b80150066 0x92c4bf4107802a) (w 0xcc1928015020e 0x9fa00ac0d501da 0xb5c385828101c6 0x1a7c1dc83b502ce)))) (q (q (q (w 0x4d40a182310566 0xe419081a7025a 0x41406480c50276 0xc9404c841d017a) (w 0x7a435380830986 0x2f1c2a381d90ca6 0x3b410883930006 0xcc396809901ba)) (q (w 0x2f1c2a3803d002a 0x3160a98b1b0006 0x4d41358655035d 0xc8408b80c9829e) (w 0x41404f813b0072 0x76432980830132 0x3740018bc70a8e 0x2642a3803d018a))) (q (q (w 0xc5e381531636 0x10b43968015099a 0x3b400a8033064a 0x10b401d80b68073) (w 0x130c01983250072 0x19201cc0ed002a 0x540198325085a 0x9dc4bb80ed0072)) (q (w 0x168c1ea8a34802b 0x7409b80448067 0x54c0018bc71636 0x313c00ec1e111be) (w 0xf400a88bf02a6 0x216c073886a8073 0xcc5c783b48077 0x2192022c0ed07aa))))))))) (q (q (q (q (q (q (q (q (w 0x10f409d803b8076 0x29a40c440b782be 0x3162be8137034e 0x125c09382350076) (w 0x237c05b810507d2 0x2c6c0ec865303c2 0x10f4024403b82a6 0xb02024c15f020a)) (q (w 0x1a1c0a1816704e6 0x804062869d0d16 0x70411a800103da 0x125c02a8051024e) (w 0x12418c837b07d2 0x194c58d80990076 0x76430c86a711be 0xcd45e381e903c2))) (q (q (w 0x103c0a9839300f6 0x20c01e8015117e 0x8f2000c72d0072 0x314339884f0222) (w 0x237c32985b304ae 0x49c0dd81c1046a 0x7840ec803b06f6 0x311404c83e9092e)) (q (w 0xc5e38b1b00da 0x22fc0a9872d0002 0x6041803d002a 0x1e2201cc099067d) (w 0x80c0c180a512e6 0x4440018bc71312 0xec4b981208077 0x405481170e7e)))) (q (q (q (w 0x1732000c015007a 0x1ac07c824d0656 0x27c251877d0a06 0xee07680bd0b12) (w 0x72024c1290171 0x3114048872d111e 0xeaa00ec1530006 0x1a9c13c839b01ae)) (q (w 0x31145e3809903d2 0x7fc0a98b1b0006 0x5400e806b8992 0x89407680010b5a) (w 0x4dc01a843c80db 0x264082873f006b 0x1cb408b8b1b178e 0x1b444781e111be))) (q (q (w 0x540a98003188a 0x15a4222820a80f7 0x95c0248665084e 0x66c0c480070376) (w 0x5bc40f87b1166a 0x7844e188df02a6 0x1540f486190632 0x29604c837b00a2)) (q (w 0x1b4396888f00f6 0x42338115003a 0xc5e38015188a 0x1cea00ec1531636) (w 0x206c0f48697010a 0xc622884f178e 0x41401a406d82a6 0xd60018bc70132))))) (q (q (q (q (w 0x74469806d10a5 0x1f401c401d802a 0xc00e8b1b178e 0x7403e403982a6) (w 0xd14066818880db 0x6840d1815b025a 0x2f1a03dc1e111be 0x1aa03ec0030142)) (q (w 0x1cb2035c0ed0496 0xe4036806b014a 0x54622800108ce 0x54c58d8003178e) (w 0xcb2035c225022a 0x69c44b873b00be 0x2c6c264807b03fe 0xc62281a50dce))) (q (q (w 0x3b4023824b02a6 0x1242b48266808f 0x15402881c10312 0x11c39682b116ba) (w 0xe41bd88df1386 0x234c429809f03c2 0x74035884d109e 0x54622800108ce)) (q (w 0x2c6c0018bc70132 0x5fc085401d82a6 0x45c4bb872d0073 0x17740a98b1b002a) (w 0xe3c3964047803a 0x884023884f0076 0x5408280bf043e 0xc5e380990002)))) (q (q (q (w 0x742cb81531636 0x5fc5b2805a8003 0x2f1c04c8015188a 0x17740a98b1b0006) (w 0x744bb872d0002 0x149c02d403b822e 0x25dc396803b16ba 0x26400e85dd0002)) (q (w 0xc5e38b1b188a 0x112000c01502a6 0x8dc193401d8b46 0x5f400b403b837e) (w 0x54c26281b504ca 0x3241904017802a 0x264082813b02e2 0x194c0af8b1b178e))) (q (q (w 0x54c0018c4503b2 0x31439f4045802a 0x194c0228497046a 0x1940f081d911be) (w 0x133404180170e5a 0x26400a8c450002 0x54c58d8003178e 0xd439f4017822e)) (q (w 0xc62281e111be 0x1cb408b81531636 0x89400b80150122 0x26462280dc808b) (w 0x54c58d8003178e 0x1cb40228225008f 0x5e00a80170122 0xd406282350689)))))) (q (q (q (q (q (w 0x1cb446f865302be 0x20c05481e103b2 0x2f1c04c8c4501ee 0x213c0a98b1b0006) (w 0x12f419c8034808b 0x2fc3be89730e5a 0x54c0018c451636 0xd600a8017109e)) (q (w 0x24439684bd008d 0x5c4278045006a 0x4dc02d4017802a 0x176c2ee82df149e) (w 0x25d402c805a806b 0x176c2ee81490c92 0x1e408040458b3a 0x6d435c81e506fe))) (q (q (w 0x16a023c0ed0982 0x1cb45ae85270112 0xcc3be80bf008e 0x1f7418e84a30932) (w 0x17742c4801502a6 0xf413485970bb6 0xe2023c001002e 0x45c00b85dd002a)) (q (w 0x1cb40a980471636 0x6dc07d403992ee 0x165c00a8045006a 0x2c6c0018bc70132) (w 0xf44bb872d02a6 0x9dc01c8001002e 0x26c52b87668003 0x123407481d0802b)))) (q (q (q (w 0x1b4c3b640178f56 0xd63d587a9007e 0x2b5c0da81090e59 0x2f1c437808f0e9a) (w 0x1a5c3538035012a 0x51c3cb87a103d2 0x44ac87930f3a 0x83201cc9510a82)) (q (w 0x19c117403f88ae 0x14c00380490136 0x119c09b82850e9e 0x270c0ec86610496) (w 0x8d4040404583c2 0x1cb40af8327001a 0x152c2a085a30302 0x10ca006c0ed0386))) (q (q (w 0xed2023c0eb17de 0x3b4565404981da 0x15607683ac80a3 0xa5a02dc0ed1341) (w 0x3b4575405f81da 0x19e07682a880cb 0x382035c0ed15b5 0x3b40ff406d81da)) (q (w 0x1ee076897e80f3 0xd0a03cc24b00f1 0xa82040c2cb16ca 0x8b41a4408583a6) (w 0x8e43cd80090496 0x63c44740098eda 0x256487872c8113 0x1cb204fc18f0ea1))))) (q (q (q (q (w 0x63c18d406780ce 0x1ee03d872c8143 0x26ca052c0c70e59 0x24439640a9831e) (w 0x2de0018bc68123 0x19c05cc1370739 0x78401089c30f56 0xc0a98329028e)) (q (w 0x1e7c3c680b70a8e 0x1ea43d28445095e 0x392033c0010f42 0x4c1d7848d0066) (w 0x2dc3c685470f2e 0x1e843d487a5088a 0x43ce80670726 0x1eac020807c8027))) (q (q (w 0x1e7c3c680b70a8e 0xccc4dd4041895e 0x6940c186e70406 0x12bc02080130846) (w 0x1ea43d085470f4a 0x4e05b80010f3a 0x1e7400986d301c9 0x26043a540138002)) (q (w 0x1e8413480808083 0x19e00980950002 0x111c0f88245004d 0x15c33180070892) (w 0x84c4dd81370ec2 0x28fc047802f0e9a 0x1e343cb886f126e 0x1c342af87a10f3e)))) (q (q (q (w 0x1a8c0ec8661034a 0x7a434b81e11386 0x2dc2a3879d12b2 0x1e5a013c7ab0f4a) (w 0x11603d802f808a 0x16b40338027045a 0x44ac87a10f26 0x4c13480b70a8e)) (q (w 0x236400885cc804f 0x1d2c0428515143a 0x16cc3cd879d016e 0x1bdc0f385a1013a) (w 0x15e05b854703c2 0x11240d682ff0659 0x1994317820b023e 0x66c04d826d03da))) (q (q (w 0x146c4e881370cc6 0x1d2c45680d1019e 0x151c0e18311012e 0x19e077878d016e) (w 0x19c116824b0089 0x1e6c02b87ab0012 0x1e843c987a5004e 0x19840d286e70abe)) (q (w 0x78437b86a303b2 0x151c000879d12b2 0x9e0098269016e 0x9c26080790072) (w 0xf9c1d540398026 0x26c0fd862d023e 0x25c056819b01a2 0x7a434b878d0386))))))) (q (q (q (q (q (q (w 0x1e840488137000e 0x1e6c13481d90cc2 0x1e4c01c800901de 0x25443d5879d12b2) (w 0x2dc2a38013004e 0x2564048802f0002 0x2dc2a3801304d2 0x1e00087a10f26)) (q (w 0x60c10180b91375 0x1e843ce80030f4a 0x151c52681e11386 0x1e4c003803d016e) (w 0x2544004c0010f52 0x944226892c8027 0x57c3b0874f00a6 0x35c034809b135a))) (q (q (w 0x4c3d587970052 0x186c3d187a102a6 0x7844e186a303b2 0x1c01e8547149a) (w 0x1e743d483770f26 0x2600480b70002 0x15f2009c153008d 0x1d3410989bb139e)) (q (w 0x1a8c004886f011e 0x29340ec81e10ca6 0x1e8400387a3007a 0x151c00087930f3a) (w 0x1f44144007816e 0x207441188270f62 0x2640d80b70a8e 0x1eaa013c31101b5)))) (q (q (q (w 0xddc1128175012a 0x2a943d44029816e 0x26ec1018029005f 0x1c02a80010f3a) (w 0xe6000895a8053 0x1e6c06189d10ed9 0x1c341bb8175014a 0x24fc0ec861b034a)) (q (w 0xe4017854703ce 0x26ec10180950f56 0x20c05b80010f26 0xa409280070872) (w 0x1c214802c8053 0xc2c104402f8002 0x113c3868205009e 0x5d4163861702ae))) (q (q (w 0x12cc1538021034a 0x2dc1bb81c30a8e 0x1e9411280348073 0xbc3d589810072) (w 0x1e343c980290f52 0xb40a3879d0f3e 0x52017c001000e 0x9c06880cf0dee)) (q (w 0xc44259802303c2 0x1943cd829d0f4a 0xbc2a5806b007e 0xa420e80b70a8e) (w 0x70c26384670f1a 0x1c01681470f26 0xac2c340158002 0x188412f80d3034e))))) (q (q (q (q (w 0x5d431a83150406 0x743d5803b094a 0x57c3cf878d0726 0x78437b81d90ca6) (w 0x2f43d481e70db6 0x8e3b68327046a 0x4407e818504c9 0x1db4011879b0082)) (q (w 0x1bcc05e823501e2 0x20c0e18019064e 0x78437b81d90cc2 0x1ea41bb8547173a) (w 0x18a011c0b70f3a 0x100c0f184110612 0xfa428a89150396 0x2f406c85cd091a))) (q (q (w 0x236400e80110066 0x20c0af800302a6 0x151c5ce81e70db6 0x2dc3ce87a906ee) (w 0x8c1088007064a 0xa43c980150162 0x1e7407285b30002 0xbdc151401d8002)) (q (w 0x11cc01885bb05a6 0x190c08f8409122a 0x1bcc31a860d0c5e 0x19841f48327032a) (w 0x186c12881e70db6 0x57c05b854703b2 0x50420183dc8057 0xb610880490566)))) (q (q (q (w 0x80c48a85b70395 0x6dc1ee825f0806 0x1eac3d481e70db6 0x57c01680bd092e) (w 0x2d4151402d8422 0x6e401683bb079e 0x1e7c07782490056 0x1e941c9879d06ee)) (q (w 0x1e343d5832511e2 0x1ea420e80230e1a 0x1b6c0d286e70106 0x2dc2a38b9d03ce) (w 0x2c43ce801d01ca 0x40148793002a 0xaec3cb401d800e 0x442e7848d0057))) (q (q (w 0x16cc3ce815f11b2 0xefc2e3402d8522 0x2e740f3893f0eda 0x1e6c05b879d0a8e) (w 0x1ca40308074805f 0xbc01687ab05ce 0x1ea4011801d0f36 0x194c041879d0f26)) (q (w 0x2c40148b9d03b2 0x2dc2a38001002a 0x362d5800c803b 0x104c019838d0231) (w 0x12c2018915091a 0x1e4c003800d0026 0x2e740f386db0106 0x2dc2a380010162)))))) (q (q (q (q (q (w 0x100c04f8024801b 0x54c0068017122a 0x1b9c3c980830f3a 0x2e740f386db034a) (w 0x400a80b10052 0x1c00e80b70a8e 0x2341098a04801b 0x70c00c8027143a)) (q (w 0x125200cc79b016e 0xcf42068011046a 0x4c2018915091a 0x20c0af879d0032) (w 0x2e740f386db0f26 0x151c00a80b10052 0x1c00e854b016e 0x46000800d0f36))) (q (q (w 0x1e6c00880170055 0x20c0af801d001a 0x151c0008793002a 0x2c6c0148007016e) (w 0xb0c3a4400182a6 0x5aa003c86b1052 0x2aa006c8450a62 0x2372008c0010006)) (q (w 0x2009c0010b62 0x37c00040158b5e 0x661208000802f 0x200ec2330001) (w 0x16c400040238456 0x9e1868000804b 0x2014c5e10001 0xdc000402b80b6)))) (q (q (q (w 0xbe02e8000805b 0x2018cb7f0001 0x7f4000403388f2 0xde2298000806b) (w 0x201cc9ff0001 0x1b4000403b93ce 0xfe2388000807b 0x2020c2dd0001)) (q (w 0xd8c000404586fa 0x1260558000808f 0x2025c0730001 0x23dc000404f80de) (w 0x21242c7887e8003 0x1fac17687e480a7 0x1e5a02bc7e90fc6 0x1cda02dc7a1010e))) (q (q (w 0xbe4166405d885e 0x264117404d809a 0x67411389130622 0x7c0f486a7178e) (w 0x18600c8928803f 0xb2c0b283eb02fd 0x23ec5b2804302ee 0x24a2021c08903d6)) (q (w 0x40c02140638b06 0x25f40ad8063189e 0xeec12180068087 0x22415a802b04ea) (w 0x43c225400796ca 0x1bdc003842f02c2 0x2240f481e10d2e 0x6ac18940078262))))) (q (q (q (q (w 0x1d244148a41143e 0x2d94003858b136a 0x1fc03b805f178e 0x17c411a80050372) (w 0x11401c803f003a 0xcbc4be8015005a 0x1e021802f189e 0x210a00ec3e50105)) (q (w 0x1d1a015c2ed02ba 0xb63d48869033e 0x21ac4398a410969 0x47418b802d0056) (w 0x8d400c80570262 0x22418b81eb0d9e 0xfc01e802b989e 0x91a016c02f006e))) (q (q (w 0x10dc02d805d009a 0x6e403f800500be 0xac01180010062 0x1bdc01685eb004a) (w 0x313c003831703c2 0x10c017897d0112 0x10c01c82ae8003 0x65c0458178800b)) (q (w 0x72003c1e111be 0x58411a81a50e1a 0x22462783170032 0x2c6a00ec0190242) (w 0xcc4798203000e 0x1e18b8089189e 0x123c242851508dd 0xae109808312d2)))) (q (q (q (w 0x14c43f2821510c9 0x464109802b004e 0x8c0dc800702c2 0x142f58025003a) (w 0xc5c0d286e70e1a 0x10c01780010052 0x2c4be8089189e 0x1600a80508003)) (q (w 0x2272003c0170095 0x1db200ec84b049e 0x1e7401a86e1000e 0x443a44007804a) (w 0x162c001804f022e 0x4e03080128047 0x215c40d83550631 0x4c4f281310222))) (q (q (w 0x1458d80990022 0x69438681e90c32 0x306c05b853f0046 0x3044098402392fa) (w 0x10ba012c0b70146 0xc6405e803b0372 0x1bdc0f486190132 0x2dc29f80b303c2)) (q (w 0x9e08b80030092 0x6c40c852b0081 0x12405980b7004e 0x43200dc0190006) (w 0x24c065837302f6 0x20f45218517001e 0x214c42b881b0f6a 0x12400e80250036)))))))) (q (q (q (q (q (w 0x186458d8099003e 0x10540f486b10d4e 0x306c05981e10dee 0x3e00180b70a7e) (w 0xdcc08682f1015d 0x24c02c822f038e 0x20a43de831101fe 0x1864425887910fe)) (q (w 0x2cc0f486b10d4e 0x3a00dcc1b0a7e 0x544be841d0046 0x11c1574005800a) (w 0x56002803d03aa 0x761578033153d 0x8e42580c10f15 0x963c182890ef5))) (q (q (w 0x3c407987091085 0xc6401180250182 0x1864001814b0226 0x69438681e90d62) (w 0x306c05b853f062e 0x98c22180f48047 0xa042f585ed0876 0x1bfc20e801f001e)) (q (w 0x12400d8517034a 0x14fc0f086f7082a 0x2c6c04c80031836 0x1c40118019016e) (w 0xc00a801d0092 0x25f405b8b1b0132 0x16002831704c2 0x12007c013055d)))) (q (q (q (w 0x5c15740058016 0x372009c0050002 0x26429f80130166 0x25f460980b71636) (w 0x54c0028001017a 0x20f403e88488003 0x163d98841108a 0xa741e3823f000d)) (q (w 0xb8c22882050776 0x1bfc386802102ea 0x1e3429f84b3034a 0x162c0a98b1b0f3e) (w 0xc02489810f56 0x2dc00e87a906ee 0x2c3d240078f3a 0x64be8001000e))) (q (q (w 0x214c02780a90df9 0x1ce40d58254800f 0x402a40139096 0x14c22282588003) (w 0x54c4be84650a16 0x207c05d8008802b 0x5441f80048013 0x28400482e7014e)) (q (w 0x2dc58d839f0736 0xb3c000801d118a 0x3c00881531836 0x6005897d16ca) (w 0x4c14a83bd02a9 0xb3c00686fd000e 0xe7c15e86e70736 0x230c0f486970106))))) (w 0x2e7400e81530006 0x3c000896512fa 0x15786d30022 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h16 h72 h79 h86 h95 h96 h97 h103 h112 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2570697 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4063,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1393 u95 95),Z2456,(R u63 Z3270 63)⟩,⟨Z486,Z1746,Z2747,Z3639⟩,⟨(R Z723 u80 80),(R (R Z2058 u103 103) u112 112),Z2941,Z3859⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2252,(R Z3118 u128 128),Z3955⟩⟩,⟨⟨⟨Z139,(R Z4109 u103 103),Z139,Z139⟩,Z1467,Z2602,Z3445⟩,⟨Z554,(R u98 Z1827 98),(R u86 Z2789 86),Z3716⟩,⟨(R (R u16 Z803 16) u32 32),Z2093,Z2991,Z3885⟩,⟨(R Z1179 u95 95),Z2304,(R u127 Z3152 127),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4127,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u96 Z1529 96),Z2646,Z3500⟩,⟨Z622,Z1874,(R u127 Z2834 127),Z3763⟩,⟨Z961,(R u98 Z2157 98),(R u63 Z3031 63),(R Z3913 u72 72)⟩,⟨Z1247,Z2335,Z3200,Z4018⟩⟩,⟨⟨⟨(R u16 Z373 16),Z4147,(R u16 Z373 16),(R u16 Z373 16)⟩,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z2696 u84 84) u114 114),Z3579⟩,⟨Z663,(R u98 Z1949 98),Z2883,Z3809⟩,⟨Z1039,Z2209,Z3073,Z3934⟩,⟨Z1341,(R Z2379 u112 112),(R u63 Z3242 63),Z4044⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4083,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1404,Z2512,Z3319⟩,⟨Z512,Z1765,Z2751,Z3661⟩,⟨Z735,Z2064,Z2948,Z3866⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2259,Z3124,Z3959⟩⟩,⟨⟨⟨Z194,(R Z4113 u103 103),Z194,Z194⟩,Z1473,Z2619,Z3465⟩,⟨(R Z564 u79 79),(R u98 Z1837 98),(R u86 Z2799 86),Z3724⟩,⟨(R u18 (R u1 Z840 1) 18),Z2109,Z3003,(R (R Z3897 u72 72) u79 79)⟩,⟨Z1189,Z2313,(R u127 Z3162 127),(R Z3979 u79 79)⟩⟩,⟨⟨⟨Z306,Z4131,Z306,Z306⟩,(R u96 (R u86 Z1540 86) 96),Z2654,Z3536⟩,⟨Z632,(R (R Z1900 u97 97) u103 103),(R u127 Z2847 127),Z3774⟩,⟨(R (R Z965 u81 81) u84 84),Z2170,(R u127 Z3045 127),(R Z3917 u72 72)⟩,⟨Z1273,Z2343,(R Z3224 u128 128),Z4024⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4156,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2707,Z3591⟩,⟨(R Z667 u79 79),Z1982,(R Z2907 u128 128),Z3827⟩,⟨(R Z1048 u22 22),Z2220,Z3086,Z3938⟩,⟨Z1361,(R u63 Z2390 63),(R u63 Z3247 63),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4095,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1430,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3327⟩,⟨Z524,Z1782,Z2756,Z3682⟩,⟨(R u16 Z781 16),Z2076,Z2961,Z3875⟩,⟨Z1130,(R Z2275 u112 112),(R u63 Z3128 63),(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4118,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1497 u95 95),Z2624,Z3472⟩,⟨Z599,Z1850,(R u63 Z2814 63),Z3739⟩,⟨Z924,(R u34 Z2119 34),(R (R Z3017 u90 90) u114 114),(R Z3902 u72 72)⟩,⟨(R u96 (R u86 Z1210 86) 96),Z2323,(R u127 Z3166 127),(R Z3993 u103 103)⟩⟩,⟨⟨⟨Z314,(R Z4136 u112 112),Z314,Z314⟩,(R u63 Z1566 63),Z2665,Z3542⟩,⟨Z638,(R u34 Z1910 34),Z2862,Z3791⟩,⟨(R u18 Z972 18),Z2185,(R u127 Z3055 127),Z3923⟩,⟨(R (R Z1282 u81 81) u90 90),Z2363,(R Z3229 u128 128),Z4032⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4160,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u34 (R u1 Z1669 1) 34),Z2724,Z3596⟩,⟨(R u16 Z674 16),Z2014,Z2912,Z3831⟩,⟨(R u86 Z1058 86),Z2224,Z3096,Z3944⟩,⟨Z1367,(R u63 Z2398 63),(R u127 Z3257 127),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),(R Z4104 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1455,(R u34 (R u18 Z2560 18) 34),Z3337⟩,⟨Z531,Z1799,Z2781,Z3688⟩,⟨(R u16 Z788 16),Z2086,Z2969,Z3881⟩,⟨Z1154,Z2299,(R u63 Z3138 63),(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4122,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1510,Z2636,Z3491⟩,⟨(R Z613 u80 80),Z1866,(R u63 Z2821 63),Z3759⟩,⟨Z936,(R u98 Z2148 98),(R u63 Z3024 63),(R Z3908 u72 72)⟩,⟨Z1235,Z2328,Z3196,Z4009⟩⟩,⟨⟨⟨Z320,(R Z4140 u112 112),Z320,Z320⟩,(R u63 Z1572 63),Z2679,Z3574⟩,⟨Z651,(R u98 Z1937 98),Z2872,Z3801⟩,⟨Z995,Z2196,(R u127 Z3062 127),Z3929⟩,⟨(R u18 Z1293 18),Z2375,(R u63 Z3236 63),Z4039⟩⟩,⟨⟨⟨(R u65 Z447 65),Z4164,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u98 Z1735 98),Z2736,Z3632⟩,⟨(R Z718 u80 80),Z2021,Z2934,Z3840⟩,⟨Z1069,Z2230,Z3111,Z3950⟩,⟨Z1387,(R u127 Z2420 127),(R u63 Z3265 63),Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4064,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1394,Z2488,(R u63 Z3272 63)⟩,⟨Z498,Z1751,Z2748,Z3641⟩,⟨(R u16 Z725 16),(R (R (R Z2059 u72 72) u103 103) u112 112),Z2942,Z3860⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2253,(R Z3119 u128 128),Z3956⟩⟩,⟨⟨⟨(R Z163 u2 2),(R Z4110 u103 103),(R Z163 u2 2),(R Z163 u2 2)⟩,Z1469,Z2604,Z3462⟩,⟨Z558,(R u98 Z1828 98),Z2793,Z3719⟩,⟨(R u18 (R u1 Z833 1) 18),Z2096,Z2992,Z3886⟩,⟨(R Z1180 u95 95),Z2306,(R u127 Z3153 127),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u86 Z281 86),Z4128,(R u86 Z281 86),(R u86 Z281 86)⟩,(R u96 Z1530 96),Z2647,Z3510⟩,⟨Z628,Z1877,(R u127 Z2837 127),Z3764⟩,⟨Z962,(R u98 Z2160 98),(R u63 Z3035 63),(R Z3914 u72 72)⟩,⟨Z1248,Z2337,Z3201,Z4020⟩⟩,⟨⟨⟨Z406,Z4153,Z406,Z406⟩,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R Z2697 u84 84) u114 114),Z3582⟩,⟨Z664,Z1962,Z2884,Z3813⟩,⟨Z1043,Z2217,Z3074,Z3935⟩,⟨Z1344,Z2382,(R u63 Z3243 63),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4085 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1420 u32 32),Z2513,Z3321⟩,⟨Z518,Z1769,Z2752,Z3665⟩,⟨Z750,Z2067,Z2958,Z3868⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2265,(R u63 Z3125 63),Z3960⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4114,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1494 u95 95),Z2620,Z3467⟩,⟨Z565,(R u98 Z1839 98),Z2806,Z3733⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R Z2112 u97 97),(R (R Z3013 u90 90) u114 114),(R Z3898 u72 72)⟩,⟨Z1192,Z2315,(R u127 Z3163 127),(R Z3980 u79 79)⟩⟩,⟨⟨⟨Z308,Z4132,Z308,Z308⟩,(R u96 (R u86 Z1541 86) 96),Z2655,Z3538⟩,⟨Z633,(R (R Z1901 u97 97) u103 103),(R u127 Z2850 127),Z3786⟩,⟨(R (R Z966 u81 81) u84 84),Z2172,(R u127 Z3049 127),Z3918⟩,⟨Z1274,Z2345,(R Z3225 u128 128),(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4157,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u34 (R u1 Z1663 1) 34),Z2710,Z3593⟩,⟨(R Z668 u79 79),Z1983,(R Z2909 u128 128),Z3828⟩,⟨(R u86 Z1051 86),Z2221,Z3092,Z3939⟩,⟨Z1363,(R u63 Z2392 63),(R u127 Z3253 127),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4099,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u96 Z1439 96),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3328⟩,⟨Z525,Z1792,Z2761,Z3683⟩,⟨(R u16 Z782 16),Z2077,Z2964,Z3878⟩,⟨Z1141,Z2276,(R u63 Z3135 63),(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4119,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1499 u95 95),Z2626,Z3473⟩,⟨Z605,Z1852,(R u63 Z2815 63),Z3741⟩,⟨Z926,(R u34 Z2122 34),Z3018,(R Z3904 u72 72)⟩,⟨(R u86 Z1212 86),Z2325,Z3177,Z3997⟩⟩,⟨⟨⟨Z316,(R Z4137 u112 112),Z316,Z316⟩,(R u63 Z1568 63),Z2671,Z3543⟩,⟨Z640,(R u34 Z1911 34),Z2865,Z3792⟩,⟨(R u18 Z974 18),Z2191,(R u127 Z3056 127),Z3924⟩,⟨(R (R Z1283 u81 81) u90 90),Z2364,(R u63 Z3232 63),Z4034⟩⟩,⟨⟨⟨(R u65 Z440 65),Z4161,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u34 Z1719 34),Z2726,Z3603⟩,⟨(R u16 Z675 16),Z2016,Z2922,Z3832⟩,⟨(R u86 Z1059 86),Z2226,Z3099,Z3945⟩,⟨Z1369,(R u63 Z2399 63),(R u127 Z3258 127),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),(R (R Z4105 u103 103) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1464,(R u34 (R u18 Z2561 18) 34),Z3339⟩,⟨Z532,(R u34 Z1801 34),(R u86 Z2783 86),Z3697⟩,⟨(R u16 Z792 16),Z2088,Z2972,Z3882⟩,⟨Z1155,Z2300,(R u63 Z3139 63),(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4123,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1519,Z2641,Z3493⟩,⟨(R Z616 u80 80),Z1867,(R u63 Z2823 63),Z3760⟩,⟨Z937,(R u98 Z2151 98),(R u63 Z3025 63),(R (R Z3909 u72 72) u112 112)⟩,⟨Z1236,Z2329,Z3197,Z4013⟩⟩,⟨⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4141,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,(R u63 Z1573 63),Z2681,Z3575⟩,⟨Z652,(R u98 Z1938 98),Z2873,Z3803⟩,⟨Z1023,Z2197,(R u127 Z3063 127),Z3930⟩,⟨(R u18 Z1299 18),(R Z2376 u112 112),(R u63 Z3237 63),Z4040⟩⟩,⟨⟨⟨(R u65 Z449 65),Z4165,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u98 Z1736 98),Z2739,Z3633⟩,⟨(R Z720 u80 80),Z2025,Z2935,Z3848⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2231,Z3112,Z3951⟩,⟨(R Z1389 u95 95),(R (R (R Z2430 u79 79) u103 103) u112 112),(R u63 Z3266 63),Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4079 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1398,Z2499,Z3317⟩,⟨(R (R Z509 u66 66) u90 90),Z1763,Z2749,Z3642⟩,⟨(R u16 Z726 16),(R (R (R Z2061 u72 72) u103 103) u112 112),Z2946,Z3861⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2257,(R Z3120 u128 128),Z3957⟩⟩,⟨⟨⟨Z176,(R Z4111 u103 103),Z176,Z176⟩,Z1470,Z2615,Z3463⟩,⟨(R Z559 u79 79),(R u98 Z1829 98),(R u86 Z2794 86),Z3721⟩,⟨(R u18 (R u1 Z836 1) 18),Z2102,Z2994,(R Z3895 u72 72)⟩,⟨(R Z1181 u95 95),Z2307,(R u127 Z3154 127),(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u86 Z293 86),Z4129,(R u86 Z293 86),(R u86 Z293 86)⟩,(R u86 Z1534 86),Z2652,Z3517⟩,⟨Z630,Z1886,(R u127 Z2841 127),Z3765⟩,⟨Z963,(R u98 Z2161 98),(R u63 Z3036 63),(R Z3915 u72 72)⟩,⟨Z1251,Z2339,Z3220,(R Z4022 u103 103)⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4154,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R Z2699 u84 84) u114 114),Z3586⟩,⟨(R Z665 u79 79),Z1971,Z2904,Z3823⟩,⟨(R Z1044 u22 22),Z2218,Z3079,Z3936⟩,⟨Z1349,(R u63 Z2385 63),(R u63 Z3244 63),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4091,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u96 Z1426 96),Z2525,Z3323⟩,⟨Z519,Z1780,Z2753,Z3670⟩,⟨(R u16 Z778 16),Z2068,Z2959,Z3873⟩,⟨(R u86 Z1126 86),Z2269,(R u63 Z3126 63),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4115 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1495 u95 95),Z2621,Z3469⟩,⟨(R u16 Z571 16),(R u98 Z1840 98),(R u63 Z2808 63),Z3735⟩,⟨Z917,(R Z2114 u97 97),(R (R Z3015 u90 90) u114 114),(R Z3900 u72 72)⟩,⟨Z1201,Z2317,(R u127 Z3164 127),Z3983⟩⟩,⟨⟨⟨Z309,(R Z4133 u112 112),Z309,Z309⟩,(R u96 Z1542 96),Z2656,Z3539⟩,⟨Z634,Z1905,Z2859,Z3787⟩,⟨(R (R Z967 u81 81) u84 84),Z2174,(R u127 Z3050 127),(R Z3919 u79 79)⟩,⟨Z1277,Z2361,(R Z3226 u128 128),Z4028⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4158,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u34 (R u1 Z1666 1) 34),Z2721,Z3594⟩,⟨(R Z670 u79 79),Z1984,(R Z2910 u128 128),Z3829⟩,⟨(R u86 Z1053 86),Z2222,Z3093,(R Z3940 u79 79)⟩,⟨Z1364,(R u63 Z2394 63),(R u127 Z3254 127),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4101,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1444 u84 84) u90 90),(R u34 (R u18 Z2551 18) 34),Z3333⟩,⟨Z528,(R (R Z1794 u97 97) u103 103),Z2767,Z3684⟩,⟨(R u16 Z784 16),Z2080,Z2965,Z3879⟩,⟨Z1151,Z2294,(R u63 Z3136 63),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4120,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1500,Z2629,Z3488⟩,⟨Z607,Z1854,(R u63 Z2817 63),Z3756⟩,⟨Z934,(R u34 Z2125 34),(R u63 Z3019 63),(R (R Z3906 u72 72) u103 103)⟩,⟨(R u96 Z1217 96),Z2326,Z3194,(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z317,(R Z4138 u112 112),Z317,Z317⟩,(R u63 Z1569 63),Z2673,Z3545⟩,⟨Z643,(R u98 Z1932 98),Z2870,Z3799⟩,⟨(R u18 Z983 18),Z2193,(R u127 Z3057 127),Z3926⟩,⟨(R (R Z1285 u81 81) u90 90),Z2365,(R u63 Z3233 63),Z4036⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4162,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u34 Z1723 34),Z2729,Z3613⟩,⟨Z704,Z2019,Z2932,Z3835⟩,⟨Z1063,Z2228,Z3101,Z3947⟩,⟨Z1370,(R u63 Z2401 63),(R u127 Z3260 127),(R Z4056 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),(R Z4106 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1465,Z2594,Z3341⟩,⟨Z542,(R u34 Z1802 34),Z2787,Z3703⟩,⟨(R u16 Z795 16),Z2089,Z2977,Z3883⟩,⟨(R Z1176 u95 95),Z2302,(R u63 Z3140 63),(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4124 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1526 u22 22) u32 32),Z2642,Z3495⟩,⟨Z618,Z1868,(R u63 Z2824 63),Z3761⟩,⟨Z940,(R u98 Z2152 98),(R u63 Z3029 63),(R Z3910 u72 72)⟩,⟨Z1239,Z2332,Z3198,Z4015⟩⟩,⟨⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4143,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,(R u96 Z1643 96),Z2690,Z3577⟩,⟨Z653,(R u98 Z1942 98),Z2880,Z3806⟩,⟨Z1037,Z2200,Z3068,(R Z3931 u112 112)⟩,⟨(R u18 Z1303 18),(R Z2377 u112 112),(R u63 Z3238 63),(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u65 Z450 65),Z4166,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u98 Z1739 98),Z2743,Z3635⟩,⟨(R Z721 u80 80),Z2028,Z2938,Z3854⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2235,Z3113,(R Z3952 u112 112)⟩,⟨(R Z1390 u95 95),(R u16 Z2448 16),(R u63 Z3267 63),Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4081,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1403,Z2511,Z3318⟩,⟨(R (R Z510 u66 66) u90 90),Z1764,Z2750,Z3644⟩,⟨(R u16 Z729 16),(R (R (R Z2062 u72 72) u103 103) u112 112),Z2947,Z3864⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2258,(R Z3122 u128 128),Z3958⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u72 72) u84 84),(R Z4112 u103 103),(R (R (R Z190 u66 66) u72 72) u84 84),(R (R (R Z190 u66 66) u72 72) u84 84)⟩,Z1471,Z2616,Z3464⟩,⟨(R Z561 u79 79),(R u98 Z1836 98),(R u86 Z2795 86),Z3722⟩,⟨(R u18 (R u1 Z838 1) 18),Z2106,Z2997,(R Z3896 u72 72)⟩,⟨Z1182,Z2309,(R u127 Z3161 127),(R Z3978 u79 79)⟩⟩,⟨⟨⟨Z300,Z4130,Z300,Z300⟩,(R u86 Z1535 86),Z2653,Z3525⟩,⟨Z631,Z1898,(R u127 Z2843 127),Z3773⟩,⟨(R (R Z964 u81 81) u84 84),(R u98 Z2163 98),(R u63 Z3037 63),(R Z3916 u72 72)⟩,⟨Z1254,Z2341,Z3223,Z4023⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4155,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2700,Z3589⟩,⟨(R Z666 u79 79),Z1979,(R Z2906 u128 128),Z3826⟩,⟨(R Z1046 u22 22),Z2219,Z3085,Z3937⟩,⟨Z1357,(R u63 Z2388 63),(R u63 Z3245 63),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4093,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u96 Z1427 96),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3325⟩,⟨Z522,Z1781,Z2755,Z3680⟩,⟨(R u16 Z779 16),Z2070,Z2960,Z3874⟩,⟨Z1129,(R Z2271 u112 112),(R u63 Z3127 63),(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4116,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1496 u95 95),Z2623,Z3471⟩,⟨Z594,(R u98 Z1841 98),(R u63 Z2811 63),Z3738⟩,⟨Z922,(R Z2115 u97 97),(R (R Z3016 u90 90) u114 114),(R Z3901 u72 72)⟩,⟨(R (R Z1208 u22 22) u32 32),Z2320,(R u127 Z3165 127),Z3985⟩⟩,⟨⟨⟨Z310,(R Z4135 u112 112),Z310,Z310⟩,(R u86 Z1546 86),Z2664,Z3540⟩,⟨Z637,(R u34 Z1906 34),Z2860,Z3789⟩,⟨(R u18 Z971 18),Z2179,(R u127 Z3051 127),Z3920⟩,⟨Z1280,Z2362,(R Z3227 u128 128),Z4030⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4159,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u34 (R u1 Z1668 1) 34),Z2722,Z3595⟩,⟨Z671,Z2011,(R Z2911 u128 128),Z3830⟩,⟨(R u86 Z1057 86),Z2223,Z3094,Z3941⟩,⟨Z1366,(R u63 Z2396 63),(R u127 Z3255 127),(R Z4053 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R Z4103 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1447,(R u34 (R u18 Z2557 18) 34),Z3335⟩,⟨Z529,(R (R Z1795 u97 97) u103 103),(R Z2778 u22 22),Z3686⟩,⟨(R u16 Z786 16),Z2083,Z2966,Z3880⟩,⟨Z1153,Z2297,(R u63 Z3137 63),(R (R Z3969 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4121,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1507,Z2630,Z3489⟩,⟨(R Z612 u80 80),Z1855,(R u63 Z2820 63),Z3758⟩,⟨Z935,(R u98 Z2145 98),(R u63 Z3023 63),(R Z3907 u72 72)⟩,⟨(R u96 (R u86 Z1223 86) 96),Z2327,Z3195,Z4007⟩⟩,⟨⟨⟨Z319,(R Z4139 u112 112),Z319,Z319⟩,(R u63 Z1571 63),Z2678,Z3572⟩,⟨Z650,(R u98 Z1936 98),Z2871,Z3800⟩,⟨(R u18 Z985 18),Z2195,(R u127 Z3061 127),(R Z3928 u103 103)⟩,⟨(R u18 Z1290 18),Z2374,(R u63 Z3234 63),(R Z4038 u103 103)⟩⟩,⟨⟨⟨(R u65 Z446 65),Z4163,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u34 (R Z1729 u2 2) 34),Z2732,Z3620⟩,⟨Z707,Z2020,Z2933,Z3837⟩,⟨Z1064,Z2229,Z3106,(R Z3949 u103 103)⟩,⟨Z1382,(R u63 Z2402 63),(R (R u127 (R Z3263 u95 95) 127) u128 128),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),(R Z4108 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1466,Z2598,Z3352⟩,⟨Z547,(R u98 Z1826 98),(R u86 Z2788 86),Z3706⟩,⟨(R (R u16 Z798 16) u32 32),Z2091,Z2978,Z3884⟩,⟨(R Z1177 u95 95),Z2303,(R u127 Z3151 127),(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4125,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u96 (R u86 Z1528 86) 96),Z2645,Z3496⟩,⟨Z621,Z1872,(R u63 Z2826 63),Z3762⟩,⟨Z960,(R u98 Z2154 98),(R u63 Z3030 63),(R Z3912 u72 72)⟩,⟨Z1242,Z2333,Z3199,Z4017⟩⟩,⟨⟨⟨(R u16 Z362 16),Z4145,(R u16 Z362 16),(R u16 Z362 16)⟩,(R u96 (R (R Z1653 u80 80) u95 95) 96),(R (R Z2695 u84 84) u114 114),Z3578⟩,⟨Z654,(R u98 Z1948 98),Z2881,Z3808⟩,⟨Z1038,Z2207,Z3071,Z3932⟩,⟨(R u18 Z1306 18),(R Z2378 u112 112),(R u63 Z3240 63),Z4042⟩⟩,⟨⟨⟨(R u65 Z452 65),Z4167,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2745,Z3637⟩,⟨Z722,Z2031,Z2940,Z3858⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2240,Z3117,Z3953⟩,⟨(R Z1392 u95 95),(R u16 Z2453 16),(R u63 Z3269 63),Z4062⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
