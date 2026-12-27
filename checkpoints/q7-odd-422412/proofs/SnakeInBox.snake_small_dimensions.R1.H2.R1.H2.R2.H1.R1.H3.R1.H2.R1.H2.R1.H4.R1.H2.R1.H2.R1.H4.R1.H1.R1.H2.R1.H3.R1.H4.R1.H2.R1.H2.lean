import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s2577041 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 131955757547606) (lf 90119) (lf 90119)) (lf 15906250925) (lf 14899929238) (lf 17248821441)) (node (lf 3422773267) (lf 7852204085) (lf 53332555800657) (lf 3277117)) (node (lf 119859250954395) (lf 1414162721943142426) (lf 132507057873069) (lf 3162487)) (node (lf 88521223381137) (lf 9445602263833815416992) (lf 13798705061769037660214) (lf 1294366))) (node (node (node (lf 10201727113) (lf 138553498501216) (lf 10201727113) (lf 10201727113)) (lf 1071961176664227982) (lf 136904298930329) (lf 3244301)) (node (lf 30238650327059) (lf 31339772698647) (lf 9445746397716005191840) (lf 3211591)) (node (lf 8117414157133615939724) (lf 68723839311925) (lf 1657386792527921200) (lf 86871082516496)) (node (lf 1417385) (lf 7181262859) (lf 1153058410180968664) (lf 136351119769646))) (node (node (lf 11544002701) (lf 106114751783081) (lf 137453719216282) (lf 3408159)) (node (lf 84626873552489231146975240) (lf 66524816023607) (lf 130857454854310) (lf 3318163)) (node (lf 8191210140627843104918) (lf 106115557073053) (lf 64329148424243) (lf 86871619387416)) (node (lf 1384489) (lf 7583965261) (lf 1711436585663037500) (lf 117660227125306))) (node (node (lf 82209907429036952849072136) (lf 32439284441139) (lf 139103322218715) (lf 3359023)) (node (lf 32437673631771) (lf 106115288703129) (lf 1630361895557480490) (lf 3539307)) (node (lf 35736342732825) (lf 12819325087) (lf 136905641320629) (lf 102265050841116)) (node (lf 15637749897) (lf 5704933397) (lf 2105535) (lf 133053792796736)))) (node (node (node (node (lf 4764803079) (lf 123159932829786) (lf 4764803079) (lf 4764803079)) (lf 1062952877965025420) (lf 66526963769431) (lf 3227907)) (node (lf 29138736029715) (lf 12416622771) (lf 1585320401323032608) (lf 3408193)) (node (lf 85837127663781805736280084) (lf 1126004373065261234) (lf 131957302050988) (lf 3449251)) (node (lf 123705863938193) (lf 6912925767) (lf 8121131065) (lf 126454441230366))) (node (node (node (lf 2885787659) (lf 136354877866086) (lf 2885787659) (lf 2885787659)) (lf 26941189333009) (lf 136354476007576) (lf 3490065)) (node (lf 100615985504407) (lf 101717107957927) (lf 63229100089443) (lf 3359055)) (node (lf 10551681742394114621454) (lf 95509714816837451367415836) (lf 132507057856689) (lf 105562780467216)) (node (lf 1368103) (lf 7315529805) (lf 16980599027) (lf 1490998))) (node (node (lf 2080514063) (lf 132503030849681) (lf 53332555817037) (lf 3522847)) (node (lf 119309428007063) (lf 66524816023593) (lf 66528037642281) (lf 3473761)) (node (lf 1318945) (lf 139100905906333) (lf 16779215091) (lf 1245208)) (node (lf 7046766631) (lf 6510223377) (lf 141304224719069) (lf 128655343566906))) (node (node (lf 114909770817679) (lf 102816619602099) (lf 138553499295962) (lf 3522863)) (node (lf 32437673615379) (lf 136902151184553) (lf 137454927315179) (lf 3309933)) (node (lf 53330676293661) (lf 1581121) (lf 138554908754100) (lf 119857237147676)) (node (lf 58827831894059) (lf 1761367) (lf 1958111) (lf 1785946)))) (node (node (node (node (lf 2617434119) (lf 133055537627226) (lf 2617434119) (lf 2617434119)) (lf 1360113478899384334) (lf 53332287332377) (lf 3416479)) (node (lf 12080840853) (lf 12685090997) (lf 123710025212113) (lf 3547567)) (node (lf 121506840682651) (lf 1548349) (lf 16175194343) (lf 3391869)) (node (lf 123708011454609) (lf 5973352521) (lf 66527500640313) (lf 136350046027806))) (node (node (node (lf 5033517067) (lf 136355146301546) (lf 5033517067) (lf 5033517067)) (lf 35737416605713) (lf 1558296054712647754) (lf 3211543)) (node (lf 100066162573463) (lf 100617327796375) (lf 7047274595) (lf 3293523)) (node (lf 1288046537603203086) (lf 139101174472891) (lf 9445818464107210014928) (lf 123154966773776)) (node (lf 100617059377319) (lf 7315496973) (lf 16846315755) (lf 126456051843126))) (node (node (lf 3154370575) (lf 106114751733905) (lf 51133398229021) (lf 3260709)) (node (lf 7969714099905612644488) (lf 101717107974297) (lf 136904835915945) (lf 3162467)) (node (lf 53328528793629) (lf 9298023808194401632412) (lf 16779206834) (lf 126454038577176)) (node (lf 11879653543) (lf 15034097808) (lf 9445872513900345131228) (lf 138550948364346))) (node (node (lf 7674566190327676371080) (lf 102266796671155) (lf 15101321435) (lf 3309875)) (node (lf 50031738740763) (lf 9150418326558640242840) (lf 68727060930667) (lf 3457393)) (node (lf 53330676293649) (lf 1441187618644951072) (lf 991319) (lf 131951865233436)) (node (lf 7315234859) (lf 5839151175) (lf 17249050873) (lf 1966192)))) (node (node (node (node (lf 22541666164743) (lf 128657893703776) (lf 22541666164743) (lf 22541666164743)) (lf 855780697969049742) (lf 103972048106303450790821912) (lf 3383707)) (node (lf 17044108140551) (lf 16443220149) (lf 123710025113761) (lf 3260741)) (node (lf 121508719763613) (lf 68723839311931) (lf 16040911023) (lf 3539325)) (node (lf 368681) (lf 6107537483) (lf 136905641238713) (lf 117659421818926))) (node (node (node (lf 9887797121271134789642) (lf 138554572243056) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 91882494582086001678942224) (lf 122610379350171) (lf 3391773)) (node (lf 31337759301641) (lf 855784546461073558) (lf 131407277777063) (lf 3391835)) (node (lf 122606352326807) (lf 139100906021037) (lf 9445818463007429755056) (lf 133050571571216)) (node (lf 100067236446375) (lf 183623811121166) (lf 16846250171) (lf 136351656640566))) (node (node (lf 11678236815) (lf 8855234388183685070992) (lf 68725987057741) (lf 3211559)) (node (lf 7969822190145161560200) (lf 136902151184567) (lf 136355549880488) (lf 3342697)) (node (lf 35736342749201) (lf 12953575599) (lf 68727597867061) (lf 136349643374616)) (node (lf 12416589993) (lf 50033618214931) (lf 9445872510601273245884) (lf 123158187999296))) (node (node (lf 7674638256168252833928) (lf 4094074931) (lf 14967070879) (lf 3391803)) (node (lf 120409073885339) (lf 11584825526706189451290) (lf 13429734148749316948012) (lf 3391859)) (node (lf 88521357598865) (lf 9445602264933595545776) (lf 942135) (lf 95668115193886)) (node (lf 7315365933) (lf 14899937495) (lf 17249018097) (lf 119861129461846))))) (node (node (node (node (node (lf 155655) (lf 133055269191766) (lf 155655) (lf 155655)) (lf 12684992653) (lf 1777753) (lf 3162371)) (node (lf 5570453523) (lf 4094074901) (lf 1585320401323098192) (lf 3326269)) (node (lf 119859250970779) (lf 103916399648923) (lf 139104127639725) (lf 3252619)) (node (lf 106113677893785) (lf 630857) (lf 2039929) (lf 117658348077086))) (node (node (node (lf 11275468937) (lf 128658296356966) (lf 11275468937) (lf 11275468937)) (lf 1450033) (lf 136354476007638) (lf 3293453)) (node (lf 30238650327047) (lf 3825655847) (lf 9445746397716005126304) (lf 3293511)) (node (lf 8117414155484147122316) (lf 35738221912093) (lf 1657386792527724592) (lf 95667175669776)) (node (lf 1482921) (lf 12175328519691929477130) (lf 1153058410180968632) (lf 138550143057966))) (node (node (lf 1171471) (lf 97318524493969) (lf 137453853434010) (lf 3440927)) (node (lf 88520954929289) (lf 35737953542169) (lf 15973802150) (lf 3375457)) (node (lf 8191210140627843104910) (lf 139101174472877) (lf 7718199347) (lf 100065759117336)) (node (lf 3288670247) (lf 6510223433) (lf 1711436585662906428) (lf 119859250413626))) (node (node (lf 97316511015053) (lf 63225878470707) (lf 123709890977949) (lf 3408175)) (node (lf 50029859676187) (lf 136902151184565) (lf 137454927315179) (lf 3178861)) (node (lf 53328528777241) (lf 12819292335) (lf 139104664576181) (lf 105563585773596)) (node (lf 8560118009301034123400) (lf 6241853525) (lf 2056431) (lf 136352327729216)))) (node (node (node (node (lf 1543626759) (lf 126458467762266) (lf 1543626759) (lf 1543626759)) (lf 1433647) (lf 53332287348761) (lf 3293443)) (node (lf 29139004497941) (lf 12685058227) (lf 1585320401054597152) (lf 3473729)) (node (lf 85837127663781805736280076) (lf 9224227824150620029082) (lf 138554371817644) (lf 3187075)) (node (lf 123708011454621) (lf 6912794631) (lf 8121032793) (lf 128653464518686))) (node (node (node (lf 1812062219) (lf 138553901154406) (lf 1812062219) (lf 1812062219)) (lf 35737416622097) (lf 1794139) (lf 3522833)) (node (lf 118208171548823) (lf 101717107957911) (lf 194620672491619) (lf 3457359)) (node (lf 1288047087694594070) (lf 106115557187765) (lf 141303419347121) (lf 1179664)) (node (lf 30239724216359) (lf 5436448781) (lf 16980599019) (lf 117659958689846))) (node (node (lf 3154255887) (lf 106114751766673) (lf 68725987057755) (lf 3178789)) (node (lf 119307817394313) (lf 66524816023577) (lf 13282196222757367775272) (lf 3490145)) (node (lf 18144022470681) (lf 7084401006900703232156) (lf 137455330025650) (lf 117657945423896)) (node (lf 3825606697) (lf 7583965201) (lf 139104664527069) (lf 131953878499386))) (node (node (lf 114909770817677) (lf 133602945179827) (lf 123160135155868) (lf 3326257)) (node (lf 50029859659795) (lf 136902151184537) (lf 16779149547) (lf 3285391)) (node (lf 35736342700049) (lf 1441187618913452080) (lf 138555110105268) (lf 123155772080156)) (node (lf 10994736881380184383498) (lf 5973401683) (lf 1958079) (lf 1835104)))) (node (node (node (node (lf 4764917767) (lf 136354072559706) (lf 4764917767) (lf 4764917767)) (lf 1360112928808026126) (lf 66526963769417) (lf 3482023)) (node (lf 12080873621) (lf 12416622741) (lf 123710025212065) (lf 3178821)) (node (lf 121508719730843) (lf 35738222026805) (lf 16175194287) (lf 3416479)) (node (lf 8264866511433774596240) (lf 7047094345) (lf 13872496542763149099064) (lf 138549069316126))) (node (node (node (lf 15944059559947) (lf 138554169589866) (lf 15944059559947) (lf 15944059559947)) (lf 62126769446957) (lf 1558296054712647706) (lf 3424537)) (node (lf 117658348617879) (lf 855785096552530086) (lf 7047274567) (lf 3211609)) (node (lf 88521357615255) (lf 103916399665309) (lf 9445818464107210014896) (lf 126453501706256)) (node (lf 127005338443943) (lf 5436432399) (lf 16846315739) (lf 128655075131446))) (node (node (lf 96217938927759) (lf 132504104607913) (lf 68725718605853) (lf 3309861)) (node (lf 7969822190145161576596) (lf 136901614297269) (lf 136905372803241) (lf 3309923)) (node (lf 18144022437905) (lf 9298010295745849426076) (lf 2007157) (lf 128653061865496)) (node (lf 12416524455) (lf 16107839632) (lf 9445872513900345131196) (lf 1572928))) (node (node (lf 7674638247921714299016) (lf 133053122248883) (lf 15101321431) (lf 3326259)) (node (lf 85232590957988797898440714) (lf 9150449853405299277976) (lf 62129722712109) (lf 3482023)) (node (lf 88521357631641) (lf 106115557171377) (lf 991287) (lf 133051376877596)) (node (lf 4094042157) (lf 5839151127) (lf 17249050865) (lf 1982578)))) (node (node (node (node (lf 40133852274697) (lf 131956428636256) (lf 40133852274697) (lf 40133852274697)) (lf 1071961176731410598) (lf 136904298930391) (lf 3227913)) (node (lf 30238650343447) (lf 16443154581) (lf 123709890961569) (lf 3293509)) (node (lf 6936696433977169445004) (lf 68723570860077) (lf 1080995317913796782) (lf 3383707)) (node (lf 434217) (lf 7181279307) (lf 136905641107641) (lf 123156980039726))) (node (node (node (lf 95118293082253) (lf 136355683172466) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783085) (lf 137453853442267) (lf 3490077)) (node (lf 48929945346057) (lf 1515577) (lf 15973810407) (lf 3490139)) (node (lf 122606352326799) (lf 139100906021021) (lf 1990771) (lf 136349106503696)) (node (lf 126455515512999) (lf 183623408467982) (lf 16846119099) (lf 138550679928886))) (node (node (lf 1187857) (lf 8855301943827497320592) (lf 53332555702301) (lf 3309863)) (node (lf 1269787) (lf 101717107875993) (lf 59930564976683) (lf 3359083)) (node (lf 53328528793617) (lf 12953575583) (lf 13724918087124272185396) (lf 138548666662936)) (node (lf 11879653513) (lf 63228026183699) (lf 2105595) (lf 126456722931776))) (node (node (lf 1543675923) (lf 3557187605) (lf 14967038111) (lf 3473723)) (node (lf 120409073901723) (lf 1414163272303001642) (lf 13429788191944845393964) (lf 3277173)) (node (lf 106113677910169) (lf 9445602264933595545760) (lf 843863) (lf 100066161770526)) (node (lf 7315234829) (lf 122060287959190) (lf 17249018081) (lf 123159664394326))))) (node (node (node (node (node (lf 141838208024582) (lf 136353804124246) (lf 141838208024582) (lf 141838208024582)) (lf 15906349229) (lf 53332287348821) (lf 3187075)) (node (lf 82814444134824463330082835) (lf 7852236853) (lf 12986944727638820388896) (lf 3350935)) (node (lf 1286173) (lf 138001394393267) (lf 139104396091565) (lf 3309943)) (node (lf 123705863938201) (lf 178126521466952) (lf 8121131113) (lf 119857371365406))) (node (node (node (lf 11275534473) (lf 131956831289446) (lf 11275534473) (lf 11275534473)) (lf 35737416622125) (lf 123159866687640) (lf 3326221)) (node (lf 47832447049751) (lf 3825655831) (lf 9445746397715736690848) (lf 3342663)) (node (lf 1302559) (lf 68723839311917) (lf 1657386792259289136) (lf 100065222246416)) (node (lf 1482925) (lf 5436448843) (lf 1153058410180837560) (lf 102266795671606))) (node (node (lf 1140973575) (lf 106114751783057) (lf 1810525) (lf 3473695)) (node (lf 101715631349911) (lf 66524816023605) (lf 1908841) (lf 3408225)) (node (lf 8191210140627843072142) (lf 139101174472861) (lf 13651113095330339110962) (lf 102264782405656)) (node (lf 3825541159) (lf 5436416017) (lf 1711436585126035516) (lf 123157785346106))) (node (node (lf 97316511015049) (lf 63225878437907) (lf 139103053766813) (lf 3457327)) (node (lf 50029725442067) (lf 136901614280857) (lf 137454927315179) (lf 3244397)) (node (lf 35736342732817) (lf 12819292319) (lf 139104933028021) (lf 1277980)) (node (lf 32438747504683) (lf 7852466261) (lf 2056415) (lf 138551351017536)))) (node (node (node (node (lf 2617368583) (lf 128657491050586) (lf 2617368583) (lf 2617368583)) (lf 1360113478899417126) (lf 66526426882073) (lf 3326211)) (node (lf 10182981059645553156114) (lf 12148170901) (lf 12986944727638820388896) (lf 3506497)) (node (lf 88521223397525) (lf 1126004373065261210) (lf 138554573168812) (lf 3219847)) (node (lf 106113677861009) (lf 12027736550504451858438) (lf 8121032761) (lf 131951999451166))) (node (node (node (lf 5033287691) (lf 131957099724906) (lf 5033287691) (lf 5033287691)) (lf 62126769446959) (lf 51133398278219) (lf 3424531)) (node (lf 118209782161559) (lf 101717107859607) (lf 194621209362531) (lf 3490127)) (node (lf 1288047087694594062) (lf 106115557187757) (lf 132507057660081) (lf 117657408552976)) (node (lf 56628540203047) (lf 7315628109) (lf 16980599003) (lf 119858981978166))) (node (node (lf 2080497675) (lf 132504104607917) (lf 53332555816989) (lf 3195173)) (node (lf 119309428072601) (lf 94300641405253634983526424) (lf 136905372803303) (lf 3514795)) (node (lf 18144022470673) (lf 9298023808194401697964) (lf 137455330025650) (lf 119856968712216)) (node (lf 3825541129) (lf 62128917192721) (lf 139104664527037) (lf 133053390143546))) (node (node (lf 114909770817673) (lf 133603213615283) (lf 138553297944732) (lf 3162419)) (node (lf 32437673615371) (lf 136901614182553) (lf 16779165931) (lf 3375473)) (node (lf 53328528744465) (lf 1441187618913452064) (lf 991347) (lf 126454307012636)) (node (lf 1417261) (lf 5973401671) (lf 1827007) (lf 1884262)))) (node (node (node (node (lf 4765048839) (lf 138553095848026) (lf 4765048839) (lf 4765048839)) (lf 97318524477583) (lf 53332287234073) (lf 3514795)) (node (lf 1237015) (lf 16443187381) (lf 123710025179345) (lf 3195205)) (node (lf 103914654638229) (lf 35738222026797) (lf 16040943847) (lf 3473789)) (node (lf 8265006124671624773776) (lf 7047159881) (lf 141303956283609) (lf 105564793733166))) (node (node (node (lf 24740957921293) (lf 133057014022256) (lf 24740957921293) (lf 24740957921293)) (lf 62126769446953) (lf 1558296054712582170) (lf 3244315)) (node (lf 117659959279767) (lf 855785096552530070) (lf 7047274535) (lf 3277145)) (node (lf 122606352326811) (lf 139100906021045) (lf 9445818464107209818288) (lf 128652524994576)) (node (lf 127005875314855) (lf 183623811153990) (lf 16846315707) (lf 131953610063926))) (node (node (lf 10604380303) (lf 132503030800529) (lf 68725987057749) (lf 3326245)) (node (lf 7969822186296669536392) (lf 106115288719529) (lf 131957033582760) (lf 3211625)) (node (lf 35736342749209) (lf 12953575611) (lf 68727597867123) (lf 131951596797976)) (node (lf 11342766217) (lf 63228026200147) (lf 9445872513900345000124) (lf 117660629778496))) (node (node (lf 7674638256168252850316) (lf 133053390684339) (lf 15101321375) (lf 3211577)) (node (lf 102815008792731) (lf 1531963) (lf 68726792478765) (lf 3506545)) (node (lf 88521357631633) (lf 106115557105825) (lf 942183) (lf 136349911810076)) (node (lf 7315267629) (lf 5839052823) (lf 17249050849) (lf 2031736)))) (node (node (node (node (lf 9740205152083657170950) (lf 133055940280416) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1071961176731410574) (lf 123709622509721) (lf 3260681)) (node (lf 47830836387863) (lf 1499191) (lf 123709622460577) (lf 3342661)) (node (lf 8117288054694580748428) (lf 68723570860061) (lf 1974385) (lf 83572547584016)) (node (lf 434221) (lf 7181393995) (lf 141303956185305) (lf 131953073193006))) (node (node (node (lf 10470162573) (lf 138554706460786) (lf 10470162573) (lf 10470162573)) (lf 97318524526737) (lf 122060556427418) (lf 3522845)) (node (lf 48932092846103) (lf 35737953558569) (lf 130857454854310) (lf 3539291)) (node (lf 87421577519247) (lf 106115557138589) (lf 7852679251) (lf 138548129792016)) (node (lf 126456052383911) (lf 1712209) (lf 2072701) (lf 105565599039546))) (node (node (lf 82209907356971112272592904) (lf 8855301943827497287824) (lf 68725987057693) (lf 3162411)) (node (lf 17044376608787) (lf 136901614297257) (lf 1630362445917470794) (lf 3391851)) (node (lf 53330676293663) (lf 12819325111) (lf 13724936103172250435636) (lf 86871887822876)) (node (lf 15637815465) (lf 12470512451469814947858) (lf 2105583) (lf 128655746220096))) (node (node (lf 3422724115) (lf 7852171315) (lf 1008928926708973726) (lf 3506491)) (node (lf 102265185861787) (lf 1414163272303001626) (lf 13429788193594314162220) (lf 3309941)) (node (lf 106113677910161) (lf 9445602264933595480224) (lf 843831) (lf 102265185058846)) (node (lf 12685025453) (lf 14497276054) (lf 17249018049) (lf 126458199326806))))) (node (node (node (node (node (lf 2617319431) (lf 138552827412566) (lf 2617319431) (lf 2617319431)) (lf 15906218125) (lf 53332287348809) (lf 3195139)) (node (lf 15944596496403) (lf 7852171285) (lf 1585320401323098144) (lf 3375425)) (node (lf 33537051025421) (lf 855787295844221082) (lf 138554573168874) (lf 3424633)) (node (lf 106113677893777) (lf 5839069255) (lf 8121131097) (lf 123155906297886))) (node (node (node (lf 1006739467) (lf 133056342933606) (lf 1006739467) (lf 1006739467)) (lf 35737416622121) (lf 136354006220952) (lf 3457297)) (node (lf 84023517546404981246148614) (lf 3691307031) (lf 9445746396616225063072) (lf 3162443)) (node (lf 18144022454287) (lf 68723839311901) (lf 132507192074449) (lf 102264245534736)) (node (lf 12081004712) (lf 6241755211) (lf 1153058409375531192) (lf 105565330604086))) (node (node (lf 25840603766799) (lf 132504104607919) (lf 53332555817045) (lf 3490079)) (node (lf 119307817394327) (lf 35737953443865) (lf 66528037642343) (lf 3440993)) (node (lf 8191210140077751713934) (lf 139100905971869) (lf 138005152948403) (lf 105563317338136)) (node (lf 2751782921) (lf 7584096337) (lf 139105067245757) (lf 126456320278586))) (node (node (lf 114908697059465) (lf 11289920813158069854226) (lf 139103322218653) (lf 3506479)) (node (lf 50031738724379) (lf 106115288604825) (lf 15973843179) (lf 3260781)) (node (lf 53328528777233) (lf 12819226783) (lf 136355885498548) (lf 117658213859356)) (node (lf 32438747488267) (lf 7852433429) (lf 2056383) (lf 1753174)))) (node (node (node (node (lf 4764852231) (lf 131956025983066) (lf 4764852231) (lf 4764852231)) (lf 1360113478899417102) (lf 66526963769429) (lf 3350935)) (node (lf 99516339658901) (lf 16443154611) (lf 123710025212121) (lf 3522881)) (node (lf 103914654638235) (lf 1126004372998078618) (lf 16175194347) (lf 3375485)) (node (lf 123708011454617) (lf 5973286983) (lf 8120901689) (lf 133051511095326))) (node (node (node (lf 2885902347) (lf 133056611369066) (lf 2885902347) (lf 2885902347)) (lf 62125695688721) (lf 51133398212635) (lf 3326229)) (node (lf 118209782210711) (lf 105015642841239) (lf 1892455) (lf 3539279)) (node (lf 1288047087694561294) (lf 106115557187741) (lf 141303419314353) (lf 119856431841296)) (node (lf 10847144912192706764806) (lf 6241755149) (lf 16980598971) (lf 123157516910646))) (node (node (lf 2080497671) (lf 132503030833297) (lf 51133398294557) (lf 3227941)) (node (lf 6789122479188201341064) (lf 106115288719541) (lf 132506789404841) (lf 3539297)) (node (lf 35736342749213) (lf 9298023808194401697948) (lf 16376553650) (lf 123155503644696)) (node (lf 7046897705) (lf 132506252353681) (lf 139104664395965) (lf 136351925076026))) (node (node (lf 6493974569610265067656) (lf 133603213631667) (lf 138553499295900) (lf 3277107)) (node (lf 50029859659787) (lf 7084382990303170461848) (lf 1941613) (lf 3408241)) (node (lf 53330676293657) (lf 1441187618913386528) (lf 991335) (lf 128653330300956)) (node (lf 4094009387) (lf 5973401623) (lf 1153058959534047422) (lf 1917034)))) (node (node (node (node (lf 13745036271623) (lf 126458870415456) (lf 13745036271623) (lf 13745036271623)) (lf 131403519221927) (lf 66526963769369) (lf 3547567)) (node (lf 17044108140563) (lf 12685058197) (lf 123710025179297) (lf 3227973)) (node (lf 121506840682637) (lf 35738222026781) (lf 16040943791) (lf 3506557)) (node (lf 8265006124671624741008) (lf 5973286921) (lf 136905641238745) (lf 1425454))) (node (node (node (lf 9887797121270329483274) (lf 136355548954736) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 62126769446929) (lf 1558295504352788506) (lf 3375389)) (node (lf 1253401) (lf 855785096552431766) (lf 6912794663) (lf 3359067)) (node (lf 88521357582479) (lf 103916399599773) (lf 9445818464106941382832) (lf 131951059927056)) (node (lf 127005875364007) (lf 183623811153934) (lf 16846250203) (lf 133053121708086))) (node (node (lf 11678122127) (lf 132504104607889) (lf 53332555767837) (lf 3162407)) (node (lf 7969822190145161576584) (lf 106115288719513) (lf 136355080093864) (lf 3309929)) (node (lf 53328528793625) (lf 12953575607) (lf 68727597867093) (lf 133051108442136)) (node (lf 15637749927) (lf 63228026216531) (lf 9445872513899808129212) (lf 119859653066816))) (node (node (lf 7674638256168252850312) (lf 3825639475) (lf 14967070935) (lf 3359035)) (node (lf 120407194837147) (lf 33539064422427) (lf 68727060930637) (lf 3539313)) (node (lf 106113677910173) (lf 7121298999747529801888) (lf 942167) (lf 138548935098396)) (node (lf 4094009357) (lf 122610110881943) (lf 17249050817) (lf 2064508)))) (node (node (node (node (lf 92919001391241) (lf 136354475212896) (lf 92919001391241) (lf 92919001391241)) (lf 8781505959783715618958) (lf 136903762043033) (lf 3178765)) (node (lf 47832447000599) (lf 3825655859) (lf 8302034753247350751392) (lf 3162439)) (node (lf 8117414157133615939732) (lf 35738221977629) (lf 1657386792527921232) (lf 85771570872336)) (node (lf 160532187676712) (lf 6107521035) (lf 136904835801273) (lf 133052584837166))) (node (node (node (lf 11543904397) (lf 138555109113976) (lf 11543904397) (lf 11543904397)) (lf 132503030849709) (lf 1126021967399051418) (lf 3359007)) (node (lf 48932092846101) (lf 35737953558553) (lf 15571148966) (lf 3244381)) (node (lf 7010483411371519295630) (lf 139101174472885) (lf 7852679219) (lf 85772107743256)) (node (lf 126456052433063) (lf 6510223437) (lf 1711436585663037532) (lf 1523770))) (node (node (lf 82209907429036952849072140) (lf 1466419) (lf 105181121517887267174711324) (lf 3326251)) (node (lf 17044376608779) (lf 136901614297241) (lf 1630362445917274154) (lf 3506539)) (node (lf 18143888220177) (lf 12819325103) (lf 139104933028083) (lf 100066027552796)) (node (lf 15637881001) (lf 5973385299) (lf 2105567) (lf 131954281152576))) (node (node (lf 1812127763) (lf 4094107701) (lf 1843297) (lf 3522875)) (node (lf 119857371906203) (lf 1414163272302936090) (lf 139104396091627) (lf 3342709)) (node (lf 123708011454623) (lf 9445602264933327044768) (lf 712759) (lf 105563719991326)) (node (lf 11879686285) (lf 122060287959190) (lf 17248952513) (lf 128657222615126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e6e398822f0f35 0x1e5611782370f29 0x1e54391822d0e51 0x1e5638d863e8e47) (w 0x105c3a848418d0e 0x211638d86869087 0x20dc40d84170ea9 0x1a3e30b868e908f)) (q (w 0x210c40b484986e2 0x185434648439052 0x1c1a425c64706e2 0x3c43e247078e12) (w 0x213e38d8660909b 0x1b0a428c15d0915 0x215609788538f2a 0x1b0c33bc71b0ced))) (q (q (w 0x20941e6873290af 0x1986422866090b3 0x136242dc2bb0569 0x1c6c376485d83ae) (w 0x218630b864890bf 0x13ec34b87030dc9 0x1b343144863870a 0x219606d830c8c53)) (q (w 0x186431f8867825a 0x21a642786ec8c33 0x1dc2435c22d06e1 0x1912436c80f089a) (w 0xad2437c6650de6 0x15c43fe4871812a 0x15ec40248738ade 0x4b243ac8731052)))) (q (q (q (w 0x21e60ae887781e2 0x21ee2b8857f0f71 0x21ec40285730f55 0x15bc2b987b090fb) (w 0x1ee42be882890ff 0x7a4107487f90fe 0x220e3bc877d1103 0x1d2c22681730ecd)) (q (w 0x122420484170ff2 0x1492442c1490916 0x1bb41b8848b0b22 0x19b22c8c6870d86) (w 0x67c133864b0e16 0x221e05781468cdb 0x4b2444c2950ad5 0xa24138488b90de))) (q (q (w 0x223e33b8686911b 0x224623a817f0289 0x1532449c41f0b4d 0x13fc27148958abe) (w 0xdbc420812e912f 0x1f9419787d09133 0x227617081a69137 0x226c1a2833b0f79)) (q (w 0x1c4438986c48f7b 0x227e36686ca9137 0x228e24488a18d1a 0xdfa355c6f30d55) (w 0x1b3435648a584a6 0x1222454c667114f 0x4a609488ab90a6 0x22b638887130d11))))) (q (q (q (q (w 0x1b0c457c71b0d6d 0x22ce07c87e89163 0x19e245ac6150cf9 0x22e632088b78e26) (w 0x1efa45ac8b50d75 0x22bc38748b39166 0x22f6451836e9177 0xdfc45fc1fd06a5)) (q (w 0x183c34e48c186f6 0xdf2461c655070a 0x23161a185d70402 0x86a44ec2e71139) (w 0x184c33248c7836e 0x232634582110ccb 0x20fa465c25f05f9 0x18fa466c8070ae2))) (q (q (w 0x185c37b463f90be 0x15fc3d3485f8a4a 0x15fc3c148cf8faa 0xd8c2f748d18ef6) (w 0xb5c05480ce91a7 0x235e30b866891ab 0x201246cc23b06f9 0x236e3ea87ab0582)) (q (w 0xae246ec57f0f75 0x1c4c38848df836e 0x238630a86468e23 0x69a471c41f0b49) (w 0x1c3432648e583ae 0x207a33ac19f0cea 0x2272473c7fb0ae2 0x8ec0d348e9865a)))) (q (q (q (w 0x84430a866691d7 0x1a4c1c246478c8e 0x23be1a1837c91db 0x23c63e085710f9d) (w 0x23ce3c185710f21 0x23d63bd85730f21 0x183e0cf860f0ca9 0x23aa32ac55f0b49)) (q (w 0xcb418448eb8482 0x169c2b088e491ef 0x5ec46a48f98b4a 0x23ee42786c291ab) (w 0x23fe24488fd8422 0x1f82480c8a106dd 0x1f8a481c7e30ada 0x207a482c7a70ae6))) (q (q (w 0xde2483c7af0ae6 0x226c2464909848e 0x243629287549217 0x243e2fb85ad0bdd) (w 0x1aa2488c8c906dd 0x244e36186a98e36 0x20e248ac7130d71 0x191248bc82b099a)) (q (w 0x246e1dc89198d56 0x247640084cd0ff9 0x6cc48fc4cf0981 0x69c47588ee9243) (w 0x248e0ee81a691df 0x7f42d285a70532 0x249e126837c924b 0x108449249298686)))))) (q (q (q (q (q (w 0xd5c0c7837b06fe 0x4ba492c2d70c02 0x1ab41dc492b9236 0xaca30ac6670c2a) (w 0xd5c0db88eb0516 0x6dc28c84c08d5b 0x24be0db8220925b 0x24c618c83170eed)) (q (w 0x24ce3e383170ed9 0x24d63b983170f99 0xb3249bc84b025d 0xa3404942cd8cea) (w 0x1dac07188088ceb 0x844437812e9273 0x24f626b85329277 0x24fe147854704e9))) (q (q (w 0xd5c0d88241043d 0x15ec2ba88029283 0x1e24070876c9287 0x9a418449458f8e) (w 0x1bc24a3c3570656 0x114c40449498c26 0x13a24a5c76b1042 0x1c6c36d494d840a)) (q (w 0xc740f482fe8db7 0x253e11583708e37 0xc224a8c0f90619 0x142c299495386e6) (w 0x2ac0b9814092ab 0x2566456836c92af 0xbf24adc29106a5 0x25761b6888f911e)))) (q (q (q (w 0x192c4afc70b0c05 0x1be24b0c19f000a 0x19841b746f98e26 0x8ac18c8963841e) (w 0x1814301800492cb 0x181638886ee8c07 0x198a377c6650419 0xde24b3c6790e26)) (q (w 0x25ae129896986a6 0x1e824b6c1a10346 0xc324b7c7cf03d2 0x185c33f49718622) (w 0x19fe18e85c28c2f 0x13924b9c6770e1d 0xf4429a497589de 0x25e6160837092ef))) (q (q (w 0x184e37886130d15 0x872378c1fd0439 0x7a426f497b83a2 0x1b7638986dc89bf) (w 0xbfa296c52d0a11 0x184630883110cf2 0xbea33cc4ef0bad 0x21a4107497d8c2e)) (q (w 0x1a9e38586a690d3 0x1cda4bfc3310ba9 0x8b43cec79d0456 0x1c8c3ce49818416) (w 0x260e27885c48f3b 0x148a4c2c5b30885 0xd9c110498789e2 0x169c14a85689313))))) (q (q (q (q (w 0x68412d498b8b42 0x77c26a425b84ba 0x169a12ec5a10b4a 0x217c334498d83ba) (w 0xdfc148837c8cd3 0x144af869290bf 0x7640d34693870a 0xcc4197846c92bf)) (q (w 0x264620d83fe931f 0xdf41bd81d905e1 0x264e20d83f885e3 0x168a4cac26f0571) (w 0x9bc1874997898a 0x266e0dd82b29333 0x26762f581a3059e 0x178c4cfc32d0619))) (q (q (w 0x230c0cf49a18bd6 0xdfc0fe837a9187 0x10ea4d1c5eb0bba 0x39c3b349a588c2) (w 0x240424349a78ff2 0x26a61e6848a9203 0xdba37ac6cd0de9 0x77c2d2488f911e)) (q (w 0x145427249ab8b42 0xec40fd88c2935b 0x171416282c907ce 0xdb4084810b0b86) (w 0x26be34386370e1e 0x4ac4d8c853090d 0x26d604e812a9367 0x16d44dbc26f0aa1)))) (q (q (q (w 0x26ee38986409373 0x1a4a4dec1b70985 0x26ba4dfc399073e 0x26be0a7832701c6) (w 0x3844da88b905fd 0x270e10285d09383 0x14ca4e2c32706d9 0x120a4e3c5ff04a6)) (q (w 0x27261e383b71226 0x14da4e5c4f109b9 0x17a42ef89cd899a 0x2746078812a939f) (w 0x1eea4e9c18306f5 0x26ec35c49d58632 0x3c421a89d10d73 0xe7407184349377))) (q (q (w 0x14c4100850a93af 0xa6418449d98a6e 0x214c24549db851e 0xf244efc12d13bb) (w 0x38409549e18092 0x27961ae85ee93c7 0x53439f49e78b6a 0x16a42e849e98e3a)) (q (w 0x27ae01280788ba3 0x121a4f6c44b0869 0x27c621989ef9162 0x1b2a4f9c1790289) (w 0x97c2a646cb8dea 0x122c48983b48deb 0x27de4ee812a93eb 0x247a4fcc3c70a3d))))))) (q (q (q (q (q (q (w 0xf0c245491f836a 0x27f620b848693f7 0x6ea4ffc25106fd 0xd141bd4a0183a2) (w 0x281619789d29407 0x274a34ec69d0709 0x22b42e24a07868a 0x28261aa85ee915b)) (q (w 0xc32505c3bd0911 0x214c0954a0d86aa 0x1b3c34789c4941f 0x284e18e82fc9423) (w 0xdea50ac1df06fd 0x100c1fc4a17831e 0x286e429812c9433 0x121a50ec3c70a45))) (q (q (w 0x68c0dd4a1f8806 0x22c42444a218566 0x2896052812a9447 0xaca513c1d9056d) (w 0x74c2d34a2985aa 0x12f2515c4d1097a 0x152a516c4d1036a 0xe12517c56104d6)) (q (w 0x18142df46978d2e 0x21742614a318a3e 0x17e42d0485d8976 0x157c2e845a1899a) (w 0xd744ca45d18be2 0x28ce0788300932b 0x135251ac2df056d 0x154c2e14a3783ae)))) (q (q (q (w 0x28ee07884349473 0xfe420080ad0851 0x1a6e34d8384947b 0x15242a8828f0ad5) (w 0x254324812e947f 0x1b3435d46498d22 0x1ade42286b68d77 0x175a422ca11090d)) (q (w 0x25cc2e14a118bea 0x290e2f985d69483 0xc3a522c4cd0a61 0x1240964a4781b6) (w 0x246e48d812c9493 0xb642d24a4b8092 0x22461ad8890949b 0x1e724c2c4771309))) (q (q (w 0x16c44d6479d86d2 0x23162fb88c4935b 0x1ab247bc35511ed 0x182c00246ad86e6) (w 0x183630680048c17 0x12303c6070009 0x18b404240058c12 0x1826325819e810b)) (q (w 0x67a316c64d033d 0x19440cf464b8c9e 0x67e329819e8c9b 0xe12327c6950709) (w 0x1c142c043858d32 0x160638085808ca3 0x18ca31cc7130c71 0x1c2404246338e12))))) (q (q (q (q (w 0x189e3798626810b 0x18aa31dc6cd0c75 0x1a4431e462b8d22 0x194e38586d08c7b) (w 0x195a348c70b0d3d 0x1c2c32e46578e16 0x160638585808cbb 0x18b2303c70d0c0d)) (q (w 0x1c34327462d8e1a 0x186e381861a8c9f 0x192a002c7030009 0x1c0c34b464b8e06) (w 0x1876375861c8d2b 0x193234bc6eb0dcd 0x1bac1c2464d8dd6 0x188e3608622870b))) (q (q (w 0x1ac234cc6c10d45 0x1b04305469f8d82 0x1a6e360869a8c17 0x18ba312c6850c49) (w 0x1a1432f462f8d0a 0x19ae342866a8cbf 0x1a0a339c6850ce5 0x1a1430646838d0a)) (q (w 0x1a160a589c08c1b 0x284a351c15b13c1 0xc5c1b646b181ce 0xf7434f86708d83) (w 0x3fc18543dd84ce 0x1b3635c812c8d3f 0xeec368c9190259 0x1bae28885ee8dcf)))) (q (q (q (w 0x10d2192c3250c1d 0x114c07385c51176 0xd041be46f3863a 0x1c0e22989d68e03) (w 0xdba382c9490a45 0x15ac2a64709915a 0x1c3630285c08e17 0xeda389c1a90981)) (q (w 0x1b4602483cb0da2 0x13344ec48ad82a6 0x216e12f885a9383 0x14dc27782230e11) (w 0x175a298c4cd0a62 0x2b41fd47098662 0x27860e882b293b3 0x284e111831106f9))) (q (q (w 0xee2527c7110b85 0x26fa022c0450716 0x22ec219438b87b6 0x294638785c2937f) (w 0x10ca527ca4f0c81 0x13bc29a4a538d72 0x26fc2e14a558b8a 0x10ca4dfc31d01ce)) (q (w 0x295e2e186b10a82 0x14d252cc84106d9 0x2541ff4a5b8a02 0x13e434d86e894bb) (w 0x29861ab86ea94bf 0x9624dfc453137d 0x298e1bf837b03fa 0x2996126832d06f9)))))) (q (q (q (q (q (w 0x1ac228fc4f10a3d 0x114c2a1853d1482 0x114c0738a5694cf 0xdc4309852494af) (w 0x38c229843294d3 0x29b616b89d294d7 0xe32537c39d0861 0x13c42df400f801e)) (q (w 0x29ce37284f894e3 0xdf253ac28f0615 0x3c1da4a7784ae 0x145425d400f876e) (w 0x17fc12b853694f3 0x29f62b1854a94f7 0x67a53fc1b5056d 0x1afc22f4a818592))) (q (q (w 0xb41d1445f8d2a 0x1b62016c3b9076a 0x226c24343a38c1e 0x228424346958b86) (w 0x155453846bf86da 0x28262fb8a088db3 0x13b2538c67501a9 0x154c2a54a838a2a)) (q (w 0xd54198830c950b 0x2a26455812a950f 0x2a0a545c4c50975 0x114c4d74a838b62) (w 0x267e1aa899e935f 0xd74546c26f0565 0x2a4604980d8951f 0x2a4e29284c514f1)))) (q (q (q (w 0x1bfa54aca530255 0x11742444a978c1e 0x2a6e15d836c9533 0x168a54ec25706fd) (w 0x170c15d8a9f8aa6 0x1b14347871106da 0x14c41de84890d9e 0x23b2298c5f9099a)) (q (w 0xde2016c02d0d4e 0x1712353c2d90bfa 0x117418e84891136 0x2a8612b85349137) (w 0xae415b828904e9 0x17e428889c09547 0x2a9620185a49383 0x12ea553c5150bdd))) (q (q (w 0x10142414aa98bd6 0x143c2f74aab88aa 0x2abe175837e955b 0x2ac6281894d0bad) (w 0x2ace2fe82eb0b4d 0x2ee03080bb025d 0xdba55ac31906d9 0xb4c2d14ab78632)) (q (w 0x175a55cc5f10aca 0x175255dc5030672 0x2af62f88565066a 0x273a55fc2730611) (w 0xb4c2d24ac1877a 0xccc134830a9587 0x2b1e14c8568958b 0x15a2564c2dd0b4d))))) (q (q (q (q (w 0xe2a565c4d50346 0x16e44f2438b87aa 0x2b3618c890087ab 0x2b0a567c0db027d) (w 0x25642e14ac38ac2 0x14c618c853092b3 0x1b7a568c09b0255 0xf1c28f46df913e)) (q (w 0x2b5628285d295a7 0x2b5e1aa832d06f1 0x2b661ae826f1335 0x295a554caa9154d) (w 0x77426a4a57863a 0x134c26681ba95b7 0xa3c14c830a95bb 0x2b86365852295bf))) (q (q (w 0x170a571c095025d 0x193c3504ae58aaa 0x8cc11a860e8d43 0x2ba613b866c95cf) (w 0xc2a575c18706f5 0xb641bd4aed84de 0x1a6c37e855a95df 0x2bc626284c08dfb)) (q (w 0x1bf254bca970ab5 0x16fc1428af387ca 0x133455442858b8a 0x1b3a554c5b10bf2) (w 0x5dc1be48499092 0x2bde26789c695eb 0x17a457cc4cd0975 0x2bf6365848a95f7)))) (q (q (q (w 0x169a57fc4090915 0x1492580c4d105da 0xf344d48b038d96 0x22d645a82fe960b) (w 0xaca583c09d025d 0x15942d24b0984be 0x2c3604d89ba9617 0x169a366c6cd0e05)) (q (w 0x88c1bc4b0f85d2 0x2c4e2b485a29623 0x2b861e68ae11351 0x1a5258ac2750565) (w 0x2ca34ac45d02ce 0x2a40a24b1787ee 0xa2c14c854a9633 0x2c76145854c9637))) (q (q (w 0x149258fc5b1154d 0x16d41844b21878e 0x2c960ee84d89647 0x5140ed806514c5) (w 0x39c219406581ae 0x2c9e1e3848883b7 0x15a566c44b1599 0x117442240578416)) (q (w 0xc9c22e8900908b 0x2cae36784889653 0x2ada596c5df0801 0x230a597c44b1146) (w 0x3b43064b31881e 0xa042e14b3381d2 0x1822140c32106da 0x182a59ac225044e)))))))) (q (q (q (q (q (q (q (w 0x14d259bc0eb01de 0xea427e4b398be6 0xc4c161836c89fb 0x894113819e9677) (w 0x2cfe07d8442967b 0x2d06186828b061d 0x183a5a1c3c90e49 0x8fc10e4b458592)) (q (w 0x29162fc8a44968f 0x2d2624388b10861 0xdfa489c913076d 0x2d361288b4b85ce) (w 0x1c025a7c2e106f5 0xcf41bd4b518496 0x1e40f089ea96a7 0x2d5e0be837e96ab))) (q (q (w 0xfa5acc6c3090d 0xfe08e811f0406 0x1c6a5adc22f041d 0xe7421a4b5d81ce) (w 0x2d86071812c96bf 0x1d725b1c35f0bdd 0x25cc4c14b6582ce 0x8425b3c31d0e36)) (q (w 0x242c4c14b698352 0x2b2c12e490b879a 0x235c5b4425d9316 0x2b2e27785229317) (w 0x21a2334c6690421 0x14da434c98703d2 0xa3c1384b6b87a2 0x15425b6c5510a92)))) (q (q (q (w 0x7bc4b04b6f851e 0x2dce138855096e3 0x6e25bac1b7056d 0x2dde25d84c303ae) (w 0xdba5bcc5ff0a6d 0xbea5bdc31702ca 0x13542d14b7d92ce 0x2e062d98b6c96ff)) (q (w 0x68c0e982750569 0x17ba0e9caa30376 0x16ac2f74aa38b52 0x12325c2c5f31707) (w 0x1752246c9870d96 0x11745b34b8788d6 0x2e2e11787269713 0x13142a9870d0a41))) (q (q (w 0x221a386c5a70b4a 0x1984106488786ca 0x2e361268ad68cc3 0x2e3e0028621006d) (w 0x1dc25c8c50f09d9 0x173c5634b93863a 0x2e5e102850c972b 0x2ada5cccb7d0425)) (q (w 0x6a45844b9b8456 0x185c10682fb173b 0x6a41064b9f91ae 0x7444b44ba18446) (w 0xacc0dd81a30342 0x2e960ee8a629747 0x25825d3c4e91019 0x422019c033006a))))) (q (q (q (q (w 0xc2201ac0e5010e 0xd942f740e58b5e 0x2ea62af854892c3 0x2eae02580510e41) (w 0x122a5d6c3cb0a49 0x2ec61e38baf9226 0x1f2c3c680e10ee1 0x2ed622e84869767)) (q (w 0x1406287850109c9 0x2ede3d6857f0ff1 0xc325dcc3c7076d 0x1dfa5cbc4e5172e) (w 0x17dc3844bbb80a2 0x16e427647098b5e 0xc1c2da8272977b 0x159c2e94bbf861a))) (q (q (w 0x2f0e444854a9783 0xc225e2c5130435 0x16ac5e04bc78522 0x2afa5e0c3390a06) (w 0x2a43d44abf8672 0x2f1e1448bc69793 0x2f2e225844d0eed 0x122a5e6c5171779)) (q (w 0x105c39f4bcf878e 0x105c3a64bd18eea 0x2bc2004bd39026 0x1d825ebc47b17ab) (w 0x1ea25ecc7c5089a 0x1aa41db4bdb97ae 0x2f7e27f853297bb 0xeda1dac39d0769)))) (q (q (q (w 0xf242454be1873a 0x2f9619681a697c7 0x20525f3c5bb0885 0x2fa65e5876908ba) (w 0xc1a5f5c555105d 0x157c2e943078512 0x2fbe195837a97db 0xc325f8c32b034d)) (q (w 0x2fa44a54bf38bca 0x17f4174837e9297 0x2fde278878a97eb 0x2b825fcc5090ba5) (w 0x1e2a5fdc41702da 0x28dc2d14bfd89d2 0x72600c56917ff 0x86a601c397000e))) (q (q (w 0x30162f685e90402 0xde2603c33b12a1 0x72604c3550662 0x122c1dc83970012) (w 0x14ca00ec3c900c2 0x135a605c4cd0a22 0x135e29a85390a22 0x16bc2b283350ba5)) (q (w 0x303e1fb82b6981b 0x15ec608c4cd0f11 0x10fa609c78311e6 0xd1c2ea4c158b76) (w 0x6bc0cd8266982f 0x204305865b0ce2 0x83c17d82ff001a 0x1a1c4278677041a)))))) (q (q (q (q (q (w 0xbfa338c1e906d6 0x213c33b820f0056 0x7a41b586710d0e 0x19c622587848057) (w 0xd4260cc4450bad 0x2b5a1a7c34f034a 0x16a444a435185b2 0x306e20687f4912b)) (q (w 0x169a60ec2051279 0x11d43c04c1f85b2 0x308e0fe81a69843 0x1036204840d0e9d) (w 0x10343ac840b103d 0x1fec20b874a881b 0x309e16a837e984b 0x30944024c298482))) (q (q (w 0xe744194c25881a 0x30b614782b29857 0x1e02617c4010fcd 0x2cc15b4c3182fe) (w 0x206420587529867 0x8ec1a18378986b 0x30e610281a6986f 0x24f25c1c5171705)) (q (w 0x684102821b036e 0x30f65ea8c249877 0x2ff261fc02301b1 0x1de63bc8bab1106) (w 0x1dec47a857d1821 0x25960b889649107 0xaca5fec5b10a91 0xc162f38b15060a)))) (q (q (q (w 0x2b42608c4d312a9 0x16a45f64ad18296 0x100c2d38c2497db 0x310e13481a69883) (w 0x252a622c5190bdd 0xdea21fc445087e 0xbac1aa832f0bfa 0x19e633c8522988f)) (q (w 0xdde1bb85e10701 0x277a1c0c3c70f69 0x312602885e1878e 0x312e18b81691179) (w 0xfe2296c2010a59 0x16e44cf4c4d88ee 0x2af62d78abc989f 0x1f9a522c5111489))) (q (q (w 0x11ec4434c51815e 0x307e2fe8c1e910f 0x300a604c5f71811 0x17c460641c7838e) (w 0x2bde2888af69807 0x311a5f6c5f117d9 0x16bc5044c0d8306 0x29962ff8a649413)) (q (w 0x2aba530c5ff14c1 0x16ac55d4aaf8bfa 0x248628889209577 0x2ea25c2c50f1709) (w 0x17fc4844c478b52 0x30de2fb8c369213 0x301a5efc50f17bd 0x16ac5584c078b5e))))) (q (q (q (q (w 0x314e2f484009563 0x2f0262ac5e50801 0x2bec5544bc1834a 0x315e2888af89553) (w 0x2ca262cc5b109d9 0x6846084b2982d2 0x2e8e1ad8ba29823 0x2a1a532c35514c9)) (q (w 0x17f45264a878b5e 0x24261ac8908949b 0x2f7a61bc359186d 0x17e46084bdf8be6) (w 0x299e18e8a669823 0xe241e4804b0771 0x20840a8877698b7 0x317e470812c98bb))) (q (q (w 0x24be28c8363125d 0x1f04630c57b0f8d 0x144c123821c98c7 0x319e27f87b498cb) (w 0x1cf2634c89f090d 0xf2438f4c6b8792 0x31be167837898db 0xb3c0d34c71834e)) (q (w 0x1bce1ce86f298e7 0x86c63ac1b1034d 0x1fec44d880698ef 0xa2c13a4c798ece) (w 0x31f614582b498f7 0x24f261dc5131875 0x86c28981b70362 0x1c444c14c7f8a26)))) (q (q (q (w 0x6dc5ff4c818d8a 0x32161a181a69907 0x10ea643c2b10aa1 0x2bc2124c8988de) (w 0x323664182b69917 0x12f2647c47b0801 0x14642614c9189b2 0x222644485489927)) (q (w 0x32563c381910e41 0x20fa64bc3c70796 0x69a64cc82b098e 0x327619e8c9b8682) (w 0x129264fc4750fd5 0x32861e98427884e 0x1cc2651c3c70fe1 0x11343974ca58796))) (q (q (w 0x32a62aa8694994f 0x1fb2655c5b30bdd 0x2a40a04cad836e 0x17dc0bb8a02995f) (w 0xe8e1d184ca9407 0x2c52658c1d10609 0x5dc5a94cb383a2 0x168c14782b4996b)) (q (w 0x32e628c89bc996f 0x139265dc4d5183d 0xb643fa4cbd8a1a 0x33062788ae0997f) (w 0x323e3f38c51191d 0x29f2661c39d09c1 0x2f1c0d34cc58b52 0x87a5e3c5af03be))))))) (q (q (q (q (q (q (w 0x142c49e4cc780aa 0x332e1968bf09993 0x33362ff824d06a1 0x15a2667c3f70849) (w 0x1c2a668c5a31372 0x2b415a4cd384de 0x335e1378bc299ab 0x175a24ec49d0a71)) (q (w 0x159c56a4cd98a0a 0x33761e5898699b7 0x2c4a66fc9470e15 0x68c0e881dd151a) (w 0x2b640e88a8c99c3 0x33962da8cd699c7 0x8ec56b4ce785b2 0x1dd4229881299d3))) (q (q (w 0x33b60d88cca99d7 0xde2326c64d0d01 0x145c27646818482 0x21c045803299df) (w 0x1002019c10b0212 0x32045934087812a 0x320604c860c8117 0x261a51cca390b49)) (q (w 0x872302c9830c0a 0x310a678c5130492 0x33ce187830d066e 0x33d612582511885) (w 0x174a591c26f1645 0x178c2614cf78b5e 0x33ee2b38cf699f3 0x2c8c67ec5f71781)))) (q (q (q (w 0xab42004cff865a 0x340e2848cfa9a03 0x142267bc50919ed 0x10840594d0589da) (w 0x9a42b44d078836 0x80467d4d0984de 0x8042724d0b9a06 0x1c82687ccbd1a1b)) (q (w 0x6dc1594d11845e 0xadc0da8c429a27 0x1bb44c34d15856a 0x34660da84c29a2f) (w 0x307c15b80c7162d 0xdec62181dd03a2 0x2c5e2fe830b0d4e 0x2c4a542ca850b85))) (q (q (w 0x11dc2f74d1b89a6 0x347e2ac819e9a3b 0x2c4a50fca1f0b4d 0x2be2690c2e909a2) (w 0x144425d4d238bc6 0x349e45383ba9a4b 0xdaa694c5b10bdd 0xfd4097436b9192)) (q (w 0x17c42d685d487eb 0x16b42f889c31193 0xe5c20288c29387 0x12241d781f7039a) (w 0x1841b7837110a2 0x189c34386c300be 0x2eb20e6c6450f2a 0x191452589490966))))) (q (q (q (q (w 0x1241e5887701e2 0xe5e16c870a83ef 0x14ca202c5f316d5 0x17cc2f585a30b9a) (w 0x32c03680209187 0x14dc5bb81bf03c6 0xddc2f583570b4e 0x17cc12984d306f2)) (q (w 0x14140d340cb9212 0x168c2998565037f 0xf22f5c5f30bd6 0x175c104811700d6) (w 0x17cc0d385050a6a 0x15f43d4403d8aca 0x17ac266806b8fda 0x32c2f9837906ae))) (q (q (w 0x82629485a2822f 0x17ae2f985e70ba6 0x1212104c5f30411 0x244e025839d1226) (w 0x100c24d87eb0792 0x11142d287ef0fd2 0x174c2ec85ab0b5a 0x17cc3cb872b0412)) (q (w 0x3843b442098292 0x2dae09688770bb3 0x17cc2f5820906f5 0x82608b82571212) (w 0x3922f5c5ab112d 0x15940d340e586aa 0x45c12680cb0412 0x45e2628a9e8197)))) (q (q (q (w 0x3212104c3570565 0x2a7e0658897867e 0xbf40f480e10edd 0x2dac32088b705f6) (w 0x34b62af85a29a57 0x244a697c5f30b45 0x1f143e18727089a 0x202a489c7c90ec2)) (q (w 0x138407388110952 0x1b0c30b86db05fe 0x113424244a98d9e 0xe7440444858952) (w 0x134c5ef87ee8953 0x1762270ca9f04a6 0x134c69745d981e2 0x7a424246db953e))) (q (q (w 0x169c3cb839d0806 0x1fa43df87650fd6 0x17a428983bd0876 0x171c4e38af70a72) (w 0x138436d85cf0b9a 0x5241a283310622 0x94c06588c317ea 0x17cc54f84d31a5a)) (q (w 0x169c2e6849c890b 0x2fd424285f30b46 0x2a7c12984d31186 0xb8c64240cb8196) (w 0x1ea2242c0cb05d2 0x2fb43f9849d8af2 0x6fc06582d9090a 0x121606582e905c6)))))) (q (q (q (q (q (w 0x392270c39d1375 0x143c2f546db8662 0x26ee2be88269187 0x2a7e052809b0e95) (w 0x1fd457bc56d0fe5 0x1fac22687e89a5f 0x59c3954d318eca 0x58c38e4d338eca)) (q (w 0x3c43ae4d3582ce 0x38c3b04d3781ce 0x1df404e87c09a73 0x2743d54d3b8e8a) (w 0x1eca54fca9f0e86 0x12146974d3d97c2 0x55c3984d3f8b52 0x15b44094d4182a6))) (q (q (w 0x21bc43b4d439022 0x23ec1074d45841e 0x351e2b6881c91f7 0xcfc1bd4d49903e) (w 0x83c45483b69a97 0x35360238d449153 0x1dca6a7c4bb1335 0x354e3ba8d518ada)) (q (w 0x59c23f83c91225 0x35320b3c7610e4e 0x1ce43c781e902b6 0x11dc2004913905e) (w 0x355e02888549aab 0xd5c5144d59964e 0x356e1ab86a69453 0xdf2637c35718dd)))) (q (q (q (w 0x1bd26aec35b02fa 0x8b41b746f58aa6 0x13942958d0e9abf 0x822295c5dd0bb6) (w 0x17e4605420985b2 0x17f42688b0e9817 0x35862f68d12961f 0x4b26b1c0511275)) (q (w 0x11c49b4d6580a2 0x19cc37f4d678456 0x156e13e82670ab6 0x170c24385531549) (w 0x19e03380228ce7 0x1bfe4c087230fbd 0x86a391c24506f9 0xdf2552c3090552))) (q (q (w 0xe241dc4d698496 0x13fc12b8b388713 0x22d421a4d6b8a1e 0x30160db8c04916b) (w 0x3c46b6c0470259 0x35c60f48d4c9adf 0xc92510ca210e15 0x115434e43258642)) (q (w 0x104c4fd4d7388b2 0x73e0e783a293f7 0x834107800d035d 0x35d61e38986801b) (w 0x69a6bbc68b1292 0x103c34d4d799a32 0x35de6bb836e9af7 0x3630486570019))))) (q (q (q (q (w 0x218a6becc430565 0x36c50d43ad875a 0x11743b348638912 0xc4419789831aff) (w 0x1c5c2c78c689b03 0x297a6c1c5c312b2 0x1c4444f85c113f6 0x1afa2e0c6890d1a)) (q (w 0x16266c185890b0e 0x169235fc4cd0b45 0x192c5394d838842 0x3616070876694e7) (w 0x1bf26c3c0db0885 0x9841d283df0722 0x10cc2e18489090e 0x1c4436182fd13da))) (q (q (w 0x19043ca88b7122a 0x1c4454243a58896 0x4b4021821c950b 0x362e021821e9b13) (w 0x363619e82e113a5 0x363e3ca86c3164d 0x256a6c8c29906a5 0x22e40984d938de2)) (q (w 0x28c3014d9585fe 0x2c1c886929b2f 0xeac01383e700f6 0x4ac24384890b86) (w 0x1c3c0858109025a 0x19dc31d88e1113e 0x38422e82fd0cfa 0x112c544400b863a)))) (q (q (q (w 0xa24484402781e2 0xd240d3407b8516 0x18ee45183708757 0x148c24484ef1831) (w 0x1a2c3468949113e 0xa5c01180ce9833 0x1ae44eb40cf8522 0x366e3ca812c9b33)) (q (w 0x11026cec44d03b5 0x11346254d9f81b6 0x16a42af85d49897 0xdb414f82fc9b43) (w 0x369617681a69b47 0x86a6d3c2e1142d 0x282c29a4da98a32 0x2d2e0bd8b4a9417))) (q (q (w 0x122436788611491 0x36b621286549b57 0x4ba5aacb550a71 0x14342754daf8542) (w 0x2860508d968a1b 0x18126cbc5150985 0x112c2e14605845e 0x36ce11789869b63)) (q (w 0x280a6dac2230421 0xe4c2654db786b6 0x7cc0fc85230a42 0x2bd61ad8af49b73) (w 0x36ee27f850f1671 0x36526deca9f0f05 0x11c1b54d9580a2 0x16b421d436b8456))))))))) (q (q (q (q (q (q (q (q (w 0x37062258a849b7f 0xad26e1c39d1169 0x232c6e04dc59786 0xe7451d4dc181e2) (w 0x193c35984189b8f 0xc641168d768d67 0x2da65b482b69aef 0x22643438095109e)) (q (w 0x13bc5054dc986de 0x37360f482fa9b97 0x1bf40ce827d14be 0x17142e183a907ca) (w 0x1a241c886770e22 0xdbc5978acd0d0e 0x17121d4c44b0632 0x1a34388889f1b96))) (q (q (w 0x9ac4cd43e58d12 0x95412781a694bf 0xbec0408ae8959b 0xefc5794ae985fe) (w 0x121c14085c30786 0xec03a4af38912 0x2ffc1478c0080eb 0xbf40218ace9b97)) (q (w 0x2b3e42786770422 0x373e14a82910ba5 0xdc253ec26b14f9 0x15b44014a819502) (w 0x2b6e56d8d2c9ba3 0x169a55cc4d51571 0x33126e9c403098a 0x25406a4cc584d6)))) (q (q (q (w 0xa2c14882b29bab 0x37662c285209baf 0x137a6edc05110ed 0x6c458a44df873a) (w 0x377e2b28b149bbb 0x6a46f0c095056d 0x84c6f2c12f1bc7 0x19ec33e866511c2)) (q (w 0x37a625a82109bcf 0x7a4440896705fd 0x33e0d180ce92cf 0x37ae22589b11add) (w 0xec401481fb171d 0xbfc2e280970132 0x185c38889e30216 0x1b3c36288610c7a))) (q (q (w 0x266a014c0e1063a 0xb641ab84cd048e 0x1dcc2aa8776971f 0x37b6025820e8aab) (w 0xdb25f9c5ed17e5 0x37be3f287bb0582 0x37c62b885771075 0xfa423e4df384de)) (q (w 0x37de22589b09beb 0xdba4bcc22b12f1 0x25c6367868f12e2 0x21926fcc8550915) (w 0x21841b7812d0622 0x37ee2f685e50d1e 0x37ea6fec21d0f2d 0x9bc3f94dff8456))))) (q (q (q (q (w 0x380e22587e89c03 0x38162f685e519e5 0x1cea703c4090fe9 0x36c7024e098ae2) (w 0x15c43fa4e05825a 0x38361e484889c17 0x383e06d812d0f01 0x38462f685e5061d)) (q (w 0x16002863501e5 0x3ce06d85ed1b11 0x18d6097886f0425 0xc32437c5e5147d) (w 0x21040964d89840a 0x1c442ef86729c27 0x19ce3ca86c30c82 0xc3270ac4d30a6d))) (q (q (w 0x100c5ac4e17866e 0x38662f2855096b3 0x386e2f685e50611 0x27c424383f3141d) (w 0xfac1f78a9493e3 0xfd41dc49f193e2 0x1b3c36188610d52 0xfbc1f6892a87eb)) (q (w 0x124495c3f50916 0x2d0e2bf87251686 0x6040a4857f0ef6 0x19341944e1d82e6) (w 0x387e1e688388c9b 0x6c46e5823f1885 0x1e5c15b80f316ea 0x4b40958047012a)))) (q (q (q (w 0x9bc06d85df0bda 0x8fe2bb87f281e7 0x26e411f4e2184de 0x226270ece1d1c47) (w 0xc9c3394e25808e 0x15fc2bb87b69c4f 0x100c48b85a69c53 0x38ae2ef8487164e)) (q (w 0x1e5a716c25f0aa1 0x17942204e2f80a2 0x38ce2bf87a89c63 0x38d63ae84790ed1) (w 0x38d271bc1790f01 0x302a71acbcb08ba 0xad271cc20503fa 0x19cc09580951c42))) (q (q (w 0x117406d82df0bda 0x4d43c08765064e 0x9bc7084e3b8292 0x38fe68485a49c7b) (w 0x1fdc71d8e3d047d 0x38767058e1d1c66 0x1f4a71dc5e509d9 0x8ac7124e1d9c3a)) (q (w 0x387670e87ea9c4b 0x390613785771039 0x1e040c681491685 0x102439d4e4382f6) (w 0x2bfa706ce0d090e 0x2bfa722c77518da 0x391422e883f18d6 0xf1c39b4e0d9c1a)))))) (q (q (q (q (q (w 0x134c0d34e458792 0x33342698c429c8f 0x121c72284031566 0x17944cf4e498912) (w 0x392e0eb82b6933f 0x154c52685a3018e 0x310c58b83110b86 0x5ec2f685e5133e)) (q (w 0x1caa58bc2d70bbe 0x21843888b1701e6 0x52472486cf0d8a 0x1dca079c2d7031a) (w 0x3cc22e8b178aee 0x2f12079c26f0306 0x15dc41e4e49836e 0x3ce13780f31c9b))) (q (q (w 0x75c727c947034d 0xacc47b80c71566 0x17b42f280f3056a 0x3ce70e8e4305ae) (w 0x4aa507c0db141d 0x38343678861148e 0x17b415a80950bca 0x26ce07189b2948f)) (q (w 0x5240798df3148d 0x390c16b818d0306 0x38740bd87811c3a 0x6c4120821a81e7) (w 0x3ce07987ea948f 0x38762bf857b0f61 0x2622721cc5b1015 0x10942d2497b92f6)))) (q (q (q (w 0x394611e821c9313 0x1d02442c8a11109 0x27e1f48a9f013e 0x4ba729cd090d7d) (w 0x395e04e8e5580a2 0x44455e8da104e5 0xb942d24e598676 0x9ca72dc5df0aca)) (q (w 0x396c2ef82ed0caa 0x368272ece5b034e 0xa8c1084e5f88d6 0x181c3184e61929e) (w 0x13fc41840a7814e 0x13fc39a4607906e 0xb440d346318e6e 0xce41844e6385b6))) (q (q (w 0xad2732c5ed0bca 0x26ca731c5ed1cc6 0x301c0ca49b3889a 0x10e41864e678bda) (w 0x179419c89c30873 0x6941394e698bda 0x39b62ba87ec9cd7 0x39c65bb8e6f8fe6)) (q (w 0x17a40798c471c51 0x39d62f28ba89ce7 0x177c26982550a65 0x179427242558bd2) (w 0xce41864e778bd2 0x336273cc5ed0bca 0x33662f285df0672 0x301a73dc46b0bad))))) (q (q (q (q (w 0x30644354c078bda 0x17942ef822d078e 0x39f62f285489833 0x17942ef84390bad) (w 0x39cc43d44398bda 0x28761168a1c90f7 0x4b432289490fe2 0x1794186805101b6)) (q (w 0x39ce3c084ef0bda 0x39ba73fc5750fe5 0x9bc13481a7123e 0x17a473985051c36) (w 0xada48fc7970292 0x16942d180c711ca 0x247c19c83350b9a 0x23962ef82df0bda))) (q (q (w 0x227c2928dd30915 0xdbc345868d1292 0x69a48fc22d078e 0xce448f87f104aa) (w 0x239460184390622 0x1e5c16f85df0292 0x301c0ca87eb0fa6 0x3cc1f4847d10f6)) (q (w 0x12c39442558bd2 0x1a3c46b836f0422 0x391437f848b0d9e 0x75c2d38403080a) (w 0xc4419c81a703a2 0xb7c3cb85e917e6 0x39040d482690bbe 0x4e40bc82b5056e)))) (q (q (q (w 0x17b416f8255026a 0x21ec2f480f30292 0x10e673c81a684ab 0x382a43dc2690acd) (w 0xce40d3425584aa 0x300e2f4840491cb 0x107c0d0802301a9 0xf240944dd388fa)) (q (w 0x1fac3c0872b0896 0x374c04a87f71166 0x6545d580f9021a 0x4d406d82f50292) (w 0x60409a80fe821b 0x28743658b268253 0x2c9c36589f89ba7 0xf1c5818b268d97))) (q (q (w 0x38ee2f48e3a9607 0x4a63cb81290219 0x144720c6730259 0x1e0c3b3832708ba) (w 0x11dc3fd87d5100e 0x4d408681810252 0x1e5c12a814901b6 0x1cf4225872e821b)) (q (w 0x17b42f28e168253 0x8ac45e4e17821a 0x1d9c4a583270792 0x1fec3ea88070e5a) (w 0x22f60ca847b08f2 0x1e5c12a81491c2e 0x39ce1168b029c2f 0x1445b08e271071))))))) (q (q (q (q (q (q (w 0x39cc407878d0ee2 0x192632486ce9d03 0xef4036848901aa 0x17946c4406d8292) (w 0x363c5b040d58bda 0x1f5c5dd87630fbe 0x1b26c4ce810efe 0x93c29a878100a2)) (q (w 0x1e5c0a485e91b12 0x19d444984c502f2 0x1b60c085df083e 0x1441938a4f16c1) (w 0x1e1c3ec88090ed6 0x16942a9806d1042 0x177c23e894b083e 0x5e40c087970292))) (q (q (w 0x293e566853480db 0x1b46c7c4770fcd 0x43470b8e1101aa 0x253c395406d84aa) (w 0x228c4a7410d8d0e 0x4b43908e178792 0x22aa086c10d0f2a 0x1dfc394812d0792)) (q (w 0x1e5c5d580db021a 0xcdc2f685e5061a 0x19c63388792821b 0xedc35a83a70709) (w 0xe3c1f186ab0832 0x4b452586a30c8a 0x4a433888650792 0x160c2f685e5021a)))) (q (q (q (w 0x25443cb8bab066e 0x43619b85ed0bca 0x1a1c42782a70421 0x8ac4a78d6710cb) (w 0x1e1c3ec87af0e62 0x2dc0b98bab021a 0xaec3cb82550292 0xf24451410d80da)) (q (w 0x1cb44a58e1692a3 0x11ec23c87fb0faa 0x9540a4810d032a 0x43603682bb0f2e) (w 0xef440080d5149d 0x4b42448b2701b6 0x1a1c3468795113e 0x1d9c22e8051138a))) (q (q (w 0x177c3ea88070f06 0x203a527c1a50bd2 0x21aa70bc77101c6 0x293a740cb271142) (w 0x293e0a4879707fa 0x24e40288e131389 0x1e1c3ec876b08ee 0x5e452787fb1042)) (q (w 0x334062810d0302 0x9540a4806d0576 0x15f4399406d8f2e 0x39141e484cd0e4a) (w 0x3163ca86c30912 0x29d2066c2a50f69 0x4362f685e50666 0x13147398e470199))))) (q (q (q (q (w 0x3363cb80c5025e 0x1e5c72286ff0c75 0x36c08680cd1c8e 0x1e32062c0c5025a) (w 0x2eac73980c51106 0x1ad2062c797098a 0x10640e0801d0c3a 0x69c31386ab0d86)) (q (w 0x19143ca83e3071e 0x36c09686a31496 0x389200ec3c90292 0xc4408a81e11baa) (w 0x276c00e830d034e 0x52405b85ed0bca 0x31409486710456 0x107c2d28bab0b06))) (q (q (w 0x5240b985df1126 0x369200ec7d30f2e 0x11f400e80c585ca 0x760b9806d04aa) (w 0x21844a78daf0421 0x336115868f11ae 0x1154086c38f0d65 0xee4244848b074e)) (q (w 0x33435786cf076e 0x201c3c1872d0792 0x7423b87d50f56 0x160c12a8149016e) (w 0x1fac3cb81731756 0x1e5c12a8149117a 0x3fc56f81a6803b 0x16942628d8909a6)))) (q (q (q (w 0x17b42f285df1126 0x11f44a580c5083e 0x6040bc87eb1b1e 0x9540a4806d003a) (w 0x15cc39d401d8f2e 0x1b2062c3c900db 0x31424486cf019a 0x1aa462c8d3c818b)) (q (w 0x12242b686c30f6e 0x1c943d687b90792 0x4565d588f5018a 0x204c199c5730f59) (w 0x1eea30ec44b0833 0x45430e883f0ae6 0x241c23d85e9120a 0x21f208ac14910fa))) (q (q (w 0x1a4a08ac11508ee 0x37406f80a3077e 0x227c096812f0912 0x1a3420784130f2a) (w 0x117442280dd8d0e 0x236c3b38051138a 0x1eac4038783100a 0x3744e240df8faa)) (q (w 0x204c3b482c1108a 0x1a1c3618af281bb 0x15e432087950e22 0x1443ba832716c2) (w 0x37602880dd0ae6 0x1ee430ec3270b11 0x2cc206ec0dd0ebe 0x894113831f077e)))))) (q (q (q (q (q (w 0x37bc4fd8489090e 0x1e5434386c306e2 0x1eec3bb82c116c2 0x14406e883f102a) (w 0x1e4430e875c81bb 0x241406e861d8f26 0x37606f84771296 0x4540c08179120e)) (q (w 0x1e5c12a8149003a 0x37e733847c803b 0x1fe422689710911 0x5cc23c81350ece) (w 0x1cb41e4822b01be 0x5242f685e50faa 0x37e00e879704aa 0x4561e480cd1655))) (q (q (w 0x9fc0f781c50c99 0x253c1b7820f0422 0x1224367868f11ae 0x18ee39283c90456) (w 0x432326c1ef0c99 0xee424583a707c6 0x33435786cf076e 0xcec5f9410d8792)) (q (w 0x1a4c72c83088d27 0x37c23d81950676 0x742f685e50bbe 0xbd4062863a81bf) (w 0x1e5c48281050b7a 0x1c844a88978818b 0x3143bf877b0f22 0x181a062c7971756)))) (q (q (q (w 0xe3c22f839d0ae6 0x122c50e83a707c6 0x1b3c37b83b70772 0x16f41e480cd0d5e) (w 0x11142eb806d09de 0x319a1f1c5df0bca 0x1abc37b8d3d143a 0xb14326463b89de)) (q (w 0x253c1b7820f0592 0x18ec164c68f11ae 0x1eb43dc83c90456 0x175c2de83e30e4a) (w 0x24142ef85e5088a 0xcec60380c511ea 0x5240ca8bab020a 0x25e2062c79705ea))) (q (q (w 0x1cb440283c9110a 0x11ec23c87d50f56 0x9540a480df018a 0x3163f5801d0f2e) (w 0x399206fc6190d0d 0x397418443e39cd6 0x186620f85ed0bca 0x306415d865507c5)) (q (w 0x36621f1c41f0bbe 0x20b4028812d089a 0x1dc43c68e17101e 0x1a4e2358cd88c9b) (w 0x113435acd9916c1 0x2eec3eb87dd0dff 0x19341f187630efe 0x11dc30c8e3b0d26))))) (q (q (q (q (w 0x179407f830e87c7 0xf8c19c8e5d0bda 0x5243f38477083e 0xf8e3f581790302) (w 0x17b42f280df06e1 0x116c22b869c81bf 0x116e20183fc88af 0x17942ef84ff1cf5)) (q (w 0x13bc26d8ba689ff 0x2ee450e8b27085e 0x1aa44a4889f025a 0x1a1c345868d0f2a) (w 0x1794116836f12c6 0x296226dc0510bd2 0x385c41b812d0582 0x15cc3d442c18f6a))) (q (q (w 0xf8c345c7f50c33 0x9543cb801d018a 0x3162228488803b 0xff21f1c1a911fd) (w 0x211620f87fb815a 0x2114442c2550fcd 0x262c15b48bd803a 0x112c59548db8d9e)) (q (w 0x1e4440983c91bfe 0x121a47fc83f0e76 0x25466fd86cf0b1e 0x227c244858918d5) (w 0x37c1b883110d1a 0x25c623d8bab12a2 0x1ce24bcc5ed1645 0xc444bc898b8ada)))) (q (q (q (w 0x25c4115873d0b12 0x10bc00249718f2e 0x1e54018812d00fe 0xc44343801312c6) (w 0x163c06f8371126e 0x1b3c1dc83b70916 0xf241158dff0d5e 0x11dc17a89710252)) (q (w 0x1e043cb847b1756 0x11ec5d5847711fe 0x1608287eb0f2e 0xe3c1d384470d65) (w 0xee41db84890916 0xf246ff86af0d9e 0x207c39d87911026 0xc64a880de8027))) (q (q (w 0x25e4018822b1315 0xc63cb847b1756 0xe3e2f6887b19a9 0x37c0d385050f39) (w 0xe3c15d82db05a2 0xc422285d70baa 0x11ec5d585e512f2 0xc63cb833b0bbe)) (q (w 0x1e0206fc22b0591 0x351a018c47b0062 0xcec009803112f2 0x740a480b7000a) (w 0x2eac0ca8477117a 0x9543cb888508f6 0x21840da8e04800b 0x240c36787db132a)))))))) (q (q (q (q (q (q (q (w 0x52422584890ade 0x11ec3bf87e3015a 0x2bb2009c4770fae 0x15b409687e101b6) (w 0x17b42f286cf10c2 0xc422d848a8063 0x1dfc1e480130f7a 0x143ec87e30e52)) (q (w 0xbd40a481951756 0x2b423d88bd0f2e 0x2d82002c01d110a 0x14f4579401390c2) (w 0x1a1c3618a6b0b86 0x19043ca89150e22 0x204c3ba832716c2 0xc64a5881f107e))) (q (q (w 0x384434380db1b35 0x335418882bb06da 0x9562f6826f12f2 0xb262c483271aa1) (w 0xb241c7c56d1079 0x14401882551a8e 0x1e1a018c4771296 0x11ec4a580310c3a)) (q (w 0xce4731403188ee 0x956056826f12f2 0x20ba164c56d1021 0x275c593883509fe) (w 0x1e5448a86c30ada 0x1446a88b610c82 0x20d45ef882e89ff 0x190448a856d13ae)))) (q (q (q (w 0x75c0e88d5116c2 0x398c62182db056e 0x13fc188833909b6 0x34c402885ed0592) (w 0xb2623b80ad04aa 0x1e5c3fa82551a8e 0x14f66218e6289ff 0x95430ec56d0f1d)) (q (w 0x52401884ff0f22 0x221423d88bd0f2e 0xc60028181003a 0xef43ef822314b5) (w 0x122459382110fba 0x1b0c73181a913ae 0x9bc4ca89150cca 0x1f8432086450f2a))) (q (q (w 0x1f5c2b68b61089a 0x1f8c3b1877f1776 0x140c080310fb2 0x221423d8477015a) (w 0x177c00e8797117a 0x27c2002c1490bd2 0x15fc3d2401d81e2 0x95623c87808063)) (q (w 0x1f1c22b84cd143d 0x6ac0d682bb0c1e 0x6ae2ef893b126e 0x21420d6ce330fcd) (w 0x17b420180c711b6 0x1ace00287be89ff 0xc7c19181c50599 0x1a341b783710422))))) (q (q (q (q (w 0xeac01e431f8cce 0x169c2d28e5b09a6 0x177c16f85e90bca 0xc8e2af86be807b) (w 0x15ec2bb87330e72 0x97c43889e28757 0x2c1448b47bd8ce6 0x4bc262857b07de)) (q (w 0x31ac27f81cd0b4e 0x372418c83130e7a 0xb7c0a485ed0bbe 0x273a27fc1251756) (w 0x8ac2bd873307a2 0xf4627f82230f3a 0x24c42f680511b91 0x2ecc22e8e4089ff))) (q (q (w 0x1f8609287711072 0x1e5436186731c55 0x7a453c87ee90e3 0x1db457484cd10f7) (w 0x245c43d4885853a 0x38422e82ff1056 0x1a1c1b68871110a 0xb7c3208795116e)) (q (w 0xfd4428487b9262 0xfbc4e783bd07eb 0x21ec096812f128a 0x4942bd85770fc2) (w 0x89c11282231262 0xb7c27f822d00a2 0x1f8652f81a689ff 0x5241e8818109fd)))) (q (q (q (w 0xfbc1fa43d18f2e 0x1ce41e481cd025e 0x15dc18883131b42 0x2eac2f685df1b92) (w 0xd1c0d341cd824a 0x134c2cb88c91386 0x88c3ce803d080a 0x17a40ca8465039a)) (q (w 0x49423e82df0292 0x6b435983d10f2e 0x24d201ec0050fce 0x1446e485771752) (w 0x73616f85ed0bca 0x15dc12f88951069 0x4b432088b705fa 0x4943b88bb3062e))) (q (q (w 0x24cc191893487eb 0xacc56e8bde880b 0xbf40f4825f0fde 0xdb444280e105fe) (w 0x19043ca88b70d0e 0x1dca27fc2df0bda 0x4b407089450646 0x15ec2bb840509fe)) (q (w 0x177c16f879707ea 0x8941138051024a 0x7360e68223045a 0x5241e8803d0302) (w 0x6b400287e70f2e 0x1314582403d8d66 0xc8e32a8d2d0806 0x154c24485c318d5)))))) (q (q (q (q (q (w 0x1a342d28711113e 0x24041b784030d12 0x11f40b9894b1262 0x1e0423c81490bbe) (w 0x14c42bd873287a3 0x1c840b984791296 0xf443ce822b0e7a 0x1e221e8c1490bd2)) (q (w 0x247c3c6857b0a62 0x24c43ae879308ba 0x177c1e8818102f2 0xf4616f81490bd2) (w 0xc5c38f8323162d 0xc8e2ef891f0bbe 0xc8c4078c4b0ee1 0x15dc20243239c8a))) (q (q (w 0x84433388a718b6 0xfd618b871f0096 0x12c38f80e70e5d 0x213c33b821105fa) (w 0xc8c1fa836f0d0e 0x8ac1d543238bbe 0x6a412f83230f3a 0x11e409c82b7056a)) (q (w 0x17b42ef878102e6 0xf416f83d10292 0x1e5c3f381ad0d66 0xf601e8e37000a) (w 0x1faa0b9c2770599 0x6d458a403d807a 0x4bc15d8de2859b 0x235c430894f0422)))) (q (q (q (w 0xf2442886cf0d1e 0x2ca43b081810e4e 0xc8e02881490bda 0x41442880df0d9d) (w 0x52439381950792 0x20c206fc051024a 0x382c3f343ab8ae2 0x169a01ec03d07a3)) (q (w 0xad415980c715ba 0xfd616f85ed0bbe 0x367201ec03d0fa5 0x43408a440587e2) (w 0x13fe2c180b7021b 0x107c27f87fb0f49 0x163c42444ff87d2 0x52422583230912))) (q (q (w 0xc8c22d80de8647 0x1f3c2b987a5015a 0x1c9c11583c909fe 0x2eac23b81490f86) (w 0xc6426d40df88f6 0xdaa191c815101e 0xc6471282a5054e 0x39821b5c7ad102a)) (q (w 0x1e543dd86650d0e 0xdac6ed8b2f0c8a 0x4321b5c3c90456 0x18ec274410d8b06) (w 0x376c6b888610f66 0xf241b5810d0f5a 0x2dc2f485e50456 0xe9618c83a4821b))))) (q (q (q (q (w 0x1ce41d28c470e79 0x1cbc0788ddb0af2 0x11dc1f4810d0e4a 0x1fec2c1847b1756) (w 0x117a086c797083e 0x21441d3845b881e 0x1abc36783b713f6 0x204c3d68115019a)) (q (w 0x186c31040cd8792 0x12241d78039038e 0x1b0c030805f0422 0x79c0f286270cca) (w 0x351435186450f2a 0x16f406680f11bb6 0x33611583c906d6 0x11dc066806d0e49))) (q (q (w 0xada036c47b1756 0x253c066c1a90576 0x1e5433286870422 0x161c42841158c8a) (w 0x115422c889f0b82 0x162434681e503d2 0xc645cd89650a3a 0x71e1e488150646)) (q (w 0x122442883af08b5 0x1b0c191c05f13f6 0xf2432287950c4e 0x18a444f832286d7) (w 0xbdc10743238792 0xc8c346866706de 0x71c2de836b025a 0x376a0e3c22b1026)))) (q (q (q (w 0x17b411581c7022a 0x8440668370822b 0x37020e3c5ed019b 0xbde45b85e50632) (w 0xc8e27784df0c61 0x26b41b5c39d0e69 0xc8c29a83bd076e 0x8b43ce82f70e7a)) (q (w 0x1ce439981c70446 0x1aac343856d0ade 0x19143ca86dd0cca 0x1cbc39d8ddb0c82) (w 0x43403680ad022a 0x2dc2f485df01be 0x1e5c5d584770292 0x11ec0ca8105000a))) (q (q (w 0x15e440e406d807a 0x37e41087af188e 0x17b406f80ad1469 0x2b40e340df8352) (w 0x37c40f85730f5e 0x199434382111736 0x376c11586450f2a 0x1b43e288090e62)) (q (w 0x143cb81491756 0x1b601e847708f6 0x7bc13f82a10355 0x83c108837106de) (w 0x4362be87c681bf 0x199406f8223139e 0x12241de86870c8a 0x37e5b087950d86))))))) (q (q (q (q (q (q (w 0x88c7138dbb0fa1 0x37c3d2831f05be 0xef447080b70b06 0x2d843ca86c30912) (w 0x7bc13f8b4481bf 0x88c107837106de 0x26bc34e87d11b76 0x1f2c06f87cf081e)) (q (w 0x1f241de83bf0786 0x275c2448487164e 0x245433286870d86 0x2d8432086450f2a) (w 0x1f0c3b0805117b2 0x2b456e82b681bf 0x1334405857d0f5a 0xdb440782bb1126))) (q (q (w 0x177c3b4831709b6 0x2dac3ca86870bda 0x1dda08ac47700a2 0x15e43b983a5188e) (w 0x19b20cac5830ebe 0x89c13d8543053e 0xbf40848083044a 0x11346ce836f06da)) (q (w 0x22dc31c8195062e 0x1e543438641122a 0x107c08a80f10ff6 0x11dc3cb805116d6) (w 0x79c1df80368107 0x115c17c84890216 0x2cf4307825f0c46 0x89c15d82c519aa)))) (q (q (q (w 0xdbc1b687ad044a 0x27ec18b80e10ae6 0x18e42f688130ed2 0x1b0c3438641116e) (w 0x11dc0288b6b0f2a 0x1d7c2b98774806f 0xef46dd87b2822b 0x275c1608223053e)) (q (w 0xdbc1b682fd0912 0x45418b844d09b6 0x190448a88b701ba 0x3c43ca86c30d0e) (w 0xe646bd40dd96d6 0x6564fd8a3b090e 0x65422484470d35 0xc4c1b6419593f6))) (q (q (w 0x1dd40ca8b3d058a 0xaec12f8cd48357 0xc5c0f3c36d05fa 0x37405681c70356) (w 0x1b0c041803701e2 0x22dc48a86650d0e 0x2dac32086450f2a 0x5242f680df00a2)) (q (w 0x11ec1f480050f2e 0x60402d803d08ee 0x1e02002c7eb00da 0x1a1c0e3403788f6) (w 0x1b632287950cca 0xf423d80050f01 0x13342d340058fa6 0x20e2f289b6807b))))) (q (q (q (q (w 0x3760ae85ed1b91 0x69a06fc1b51519 0x6ae6238e1b1cd6 0x12042d384c50a49) (w 0x1bdc0e3c5df0806 0x1d6127807484f7 0x177c5808e5b0355 0x93e1368e1a8357)) (q (w 0x2b12136cc431335 0x2a0214fc5ed0bca 0x35427242a1967a 0x1f9a160c5e90bca) (w 0x14406e42c58afe 0x3e414f81a681bb 0xbe619b81a685ef 0x1dca139c2731c35))) (q (q (w 0xcd4472432388ba 0xe9614781a6866b 0x6b21d3c46f0881 0x1fb21d7c7e71c46) (w 0x39c2207c5e915f2 0x11562f485e516da 0x75c58a4457875e 0x17b42ef85a70caa)) (q (w 0x23c1a3811e88b7 0x1fc411189ce868f 0x35dc06e87ed077a 0x1fbc18c857b1256) (w 0x179427687bf0fee 0x1e5c028815d0bd2 0x75415b40dd85be 0x8fc12f889488bf)))) (q (q (q (w 0x4b432088b70602 0x1fbc22081e901b6 0x37423284ed0f7e 0x179422b805108fa) (w 0x5743cb81250bd2 0x1efa22bc3af0fce 0x115c0d680dd039a 0xebc3f3815d0f2e)) (q (w 0x7361d285d481bb 0x20fc1d7c44b0039 0x25bc41844579026 0x1f9c06e8e0a89d3) (w 0xa8c1528d6281bb 0xdc443289368547 0xa8e028815d0546 0x202a27fc7970f52))) (q (q (w 0x14c6407857d15f6 0x150e06e84770f5a 0xa141ef8a6f14e5 0x12241df83c30d3a) (w 0x245438886c3090e 0xa1622586410f2a 0x4bc09680ef0141 0x5741928b35050a)) (q (w 0x89c112822d00a2 0x1ec2050c5790642 0x1b0c2ba84891582 0x1ed42258795050a) (w 0xc84050832510ce 0x5742f685e50622 0x89c112822d0446 0x1a1c54d40a180a2)))))) (q (q (q (q (q (w 0x385a142c79510e2 0x26ac172830d05f2 0x25642a985a507ca 0x4b415280db06da) (w 0x177c2be8285025e 0x5742f685e90bca 0x16f4116822300a2 0x11dc22580a10f52)) (q (w 0xbe43bb40a1883e 0x6ac4124285866a 0x107c2be840f1072 0x302c41341ab8f52) (w 0x245c32a85cd106a 0x16943d4857d0af2 0xbe620f85df1126 0x1a1c3ca8b610509))) (q (q (w 0xaec17282ed06da 0x2840d5831105f2 0x88c028815d0a86 0x1e5c06e84ff045a) (w 0x6ae23b87e88143 0x1fec050428581ba 0x2863fa80dd083e 0x35629a80d51885)) (q (w 0xb9629e82db1a29 0x282053c011014d 0x3ac05342ed8c32 0x213c096821101de) (w 0xdbc44c86870f2a 0xbe62258588814f 0xc44190c97915ed 0x1fdc19d82c887bf)))) (q (q (q (w 0xf7c190815d05f2 0x374050879705da 0x8b429840a1850a 0x1eb423b87970546) (w 0x204c20f87fb08ee 0xc5c38f428588ee 0x1f1c57d87ca8593 0x20e457d882a85db)) (q (w 0x15f411682ed0632 0x1e9217cc7970546 0x20d217cc2f913aa 0x15e41168c47081e) (w 0xbe43cb82a30afa 0xa8e3fa80a10f52 0x1e5445b86871b45 0x3c46ed82f98c82))) (q (q (w 0x5743cb857d05da 0xbf40b9836c85db 0x19043ca88b70d0e 0x3c46ed8225044e) (w 0x5ce02887a5014e 0x1e5c23b84db05d9 0xa8c0b987f502ba 0xa141f4815d016e)) (q (w 0x5ce3cb80dd0142 0x3352113c41f07f9 0x1fd2142c2d104d6 0x5ce06e8173108a) (w 0x1e92151c4770665 0x65415042ed8ae6 0x1e5448a86870d86 0x376c18a83130c82))))) (q (q (q (q (w 0xa86151815d05da 0xdb40ca82771679 0x245434386c305fa 0x376c3208795116e) (w 0x15cc3d280a701e2 0x57415182a100a2 0x29e3cb80b707d2 0x190448a81951679)) (q (w 0x5746ed87950d86 0xc4c0288ddb00da 0x6ac056815d0f7e 0x3740508173014e) (w 0x1a1c0f3406d8f2e 0x376c3208795116e 0x6ac03687bf01e2 0x29c0ae87970bda))) (q (q (w 0x1b606e80a102e6 0x84a050c2db14fd 0x29e2f682fb173a 0x335206ec5e91a31) (w 0x107c16f85a51a12 0x398a0b9c5ed0bbe 0x1b43f54195866e 0x1b412a87e880db)) (q (w 0x79e215847c8357 0x3d418642778356 0x10c2150c5ed0bca 0xc9c1f5836f0d6e) (w 0xa843af81691652 0xa8e3dd844b073a 0xbb607a8bc9027d 0x2aa444f8b270f69)))) (q (q (q (w 0xdbc7148e1d0d1a 0xbb43af8169064e 0x1eec22582a30f66 0x17b402182c50f56) (w 0x9dc0d580050f7e 0xfb4693427790fa 0x1d7c0b48b29063e 0xa862c180b70542)) (q (w 0xa841ce8c590f65 0xb143d585e91c52 0x6ac3cb81e710fa 0x130a13bc7f704ee) (w 0xc43f342a18bd2 0x11e43f4403184ee 0x3d42358abc84ef 0x17b42f2830d04e6))) (q (q (w 0x6ac0f3842b1cea 0xc6018845510fa 0x20c0d5c23f0fcd 0x37c46e8880483cf) (w 0x1f32151c08304e7 0x79c3df42ed8aee 0x28c2018c03103cf 0x154c3c684f1078e)) (q (w 0x224c2d284c51106 0xc7e20f847b0bbe 0x13144418ad30f19 0x10d41c584328643) (w 0x1b401b80308667 0x1ed42bf88008063 0x2be470e438b845a 0x17a41c582c50f56)))))))))) (q (q (q (q (w 0xc643e80310f2e 0xc21c5c22d0fe1 0xc6036803703ce 0x1eaa0f3c8dd100d) (w 0xf7e70e87fd0afa 0xf960d6806d006d 0x5a413781950eb9 0x1e442b685890f1e)) (q (w 0xc440b987930ce2 0x5ce23d8477015a 0x250c3fe8577104d 0x10c658b8766832b) (w 0x10c40b4838b1221 0x65468a8e53066e 0x9bc181813f0086 0xb7c15b82b50352))) (q (q (w 0x2a418885ed0bbe 0xb962f682e4827f 0x1e0409f8a3f04e5 0x4fe3cb85e502e6) (w 0x398c172826f0329 0x1e220b9c7810152 0xdc0b942e58ade 0x1b4002813f0672)) (q (w 0xc63df83e50062 0x115209fc4650bad 0xc643fb417385ea 0xf9673a87f28717) (w 0x203221ace3b1059 0x47226dc8330896 0x238a08ec34d0406 0x15dc1f244ff8bbe)))) (q (q (q (w 0x14f607387748a63 0x150e2b885310fe9 0xada2c4cafb0329 0x30442f682df0376) (w 0x2a42f48af90bd2 0x17062f284551722 0x150c11682230fe2 0x1e5c01882f50fce)) (q (w 0x1e043f385710fea 0x23c13a454380da 0x17045668732811f 0x20ac40583a902e2) (w 0x11e42b885770af6 0xbd42c4826b0a3a 0x17b405482df056a 0x29420b8c5e915f2))) (q (q (w 0xc642258553159e 0x177c4158bff1016 0xea60d484790bda 0x17b4376838b159d) (w 0x162459087f08b13 0x5c41d484bb098a 0xadc15a81a904be 0x14c40b980a905be)) (w 0x382c2bd85ed0bd2 0x1e5c01887e70a86 0xdc0368781000a 0x2c7eb00da)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8265145753303577206849),(5,37782510797047329315872797),(6,6125540256393235927987932551790632),(7,100957333674372041076719688),(9,15975290212992829071374),(14,29319845736439718850330655),(19,309514329630138465305336471574),(20,7160000102906331715791505682800656),(21,18943669410322057190275958781503733807),(22,826975986097646090927729082438),(25,47189459980612944594928172468646584326),(26,703177750965524787600633831443),(27,14967037982),(30,9445854494553160745144),(31,8117288054694580748432),(34,1504258905759424519),(43,9664847919),(50,23386702588924905262691016230517770023536526827670),(51,114910240563337),(53,1884342),(58,72845455256526777952116878),(61,1085473625216540847),(65,133605629583543),(66,127242468005662085500534803),(67,14899929111),(69,37783101309056312685330464),(71,8929061899622941925525),(79,6715326495140123959319),(80,8523251546599669833878),(83,52178324674435125676702914127023390734),(93,47525417885100442990887960881211252750),(98,1585388571379499040),(101,1139547611097211064),(102,53175245589569466539628170707590184974),(103,6973684499365963677840),(106,348489191548179676974828192201306778435738),(110,127008559784105),(111,73450766793137522063368361),(114,1139516821214814386),(121,623993719151244479538979348567),(134,126456319918135),(138,136351656935452),(139,1153058406153494633),(142,41875144472763757057525538908229812372),(148,9298140877039728304144),(159,77380587633867228127395997),(179,4746623645332425949806445384384559),(202,16242229462),(207,222104838832168),(213,1982678),(214,1753270),(223,1139543212782157992),(227,7464543295687782189684280290648112),(230,633901773896568258182555992232),(231,36271648864101102483046444),(233,73148498444745167527592086),(237,12765561280206010277917),(243,138552827887740),(251,279805582075924179012030816273),(260,1121502422369714342),(275,136903627317398),(287,1982551),(295,1094497317615526069),(298,14967070750),(301,1080969475564880016),(302,77380550735878781025435864),(310,569509848947617667855196455080),(313,16644980950),(315,14966579290),(317,8762617510321489096816904372953136),(320,114859759342597481028821024),(322,8966085998208613785753),(335,8228090130622240235674),(336,15503974566),(337,1117015317497209015),(352,1058468520529338522),(354,1753143),(356,5756032705081943482384),(358,599232801490807316593688084649),(370,126454441386014),(374,133053389922362),(376,5192910935131994583077511188709528),(379,67405694959693608449802397),(380,86742825904327642453377050),(386,75869024256231153060970662),(387,7010609527556329087130),(399,338958294044810895870814522874634733060126),(400,911194295558358914773241569310),(401,8928926761944420720733),(402,1842040971433844776),(409,104576326562183575138156550),(410,139100906021032),(419,76472675473257231524511897),(423,1135012671898730652),(424,77380439803182519239966893),(437,1053921483749416976),(443,869298094524989600),(448,1080963972637270070),(450,220457719136328),(452,1504258906229702670),(453,138542827675707),(455,138554706460793),(459,623997346629544489140610302130),(465,36271648864101102147436584),(466,134702188298408),(467,9298285036216457068698),(469,136355146186839),(470,37480722275694266527842348),(471,37782510941182860168790047),(474,1504261105521393734),(488,2031830),(490,9445804951658120569015),(494,282276323961615250046836957202),(495,15436791990),(497,413501292967003890497974697998),(498,139104932847730),(506,616566985572823271782021865625),(514,104575662474891122876833821),(518,1117015863091470423),(519,136905372721254),(524,136354073067610),(531,633900261816965557705461989528),(536,133055269535772),(538,131956361527402),(540,9335056906830354907290),(543,76171551016686865574215773),(554,122608030236846),(555,5111781304270591319923034173997087),(557,5132066191269021011361671398457513),(559,7010591510957722353801),(578,139104932995265),(582,2535581007247682056356713288040480),(590,1491059),(596,1008926170479853643),(619,77380403125894093647249576),(621,9298212975316300472413),(623,13355929156955450859567),(624,32342160285460896812359702),(628,9150639005139001606187),(638,13429788193594314203180),(639,9187577549626411516057),(640,137455128633517),(646,1135044561158889644),(655,13577366650333239771216),(661,141304157528241),(662,130307833077937),(670,9150287688078612455451),(682,9298248970029465772060),(685,36272091640008663909163026),(704,14352107383980324208694),(712,1020099166546597742856454406176),(720,1121530463808970968),(744,1139547611231781084),(748,981870484633411611),(752,34155733468797935313698830),(757,139104396099819),(769,213856219643910),(770,309519165923766788923020664849),(771,9335169524304802873450),(772,213308745809960),(773,222652312666118),(774,224851335921670),(775,224853617901608),(776,1878104952422088730),(777,3023169),(778,166581380890638),(779,3547451),(780,1491065),(782,133051511152670),(786,3350797),(787,3481873),(788,3514641),(789,3547409),(790,216057524879400),(791,3350805),(793,3449113),(794,14206428078128464511811598),(796,3416349),(798,3547421),(799,3023135),(803,1292559484488826894),(804,1589853683737419790),(805,218256548134952),(806,4868357726707073502463696369475616),(807,216059672625224),(808,14905509706191610757174),(809,3187043),(810,9445872513350522044600),(811,3186983),(814,3186987),(815,3350827),(816,1445681871819456550),(818,3481903),(820,34155991687194967395319822),(821,3350833),(822,34456378341592113233592338),(824,9298140884736309698590),(825,5821668117791996939387748397580320),(826,12013764757),(827,3383611),(828,7464560635917711284270766599307312),(831,14020088509750529450013),(832,77378373754336014710988969),(833,3350845),(834,26296350451642499535708185),(837,2031798),(839,3547457),(840,3187015),(841,626470505924179968104833851548),(842,37783211944479808718872593),(843,3285357),(844,3318087),(845,222656742391880),(846,224306009833544),(847,619035913110468662295442735260),(848,179775788908616),(849,436897544447148049),(851,9187347847901661814960),(852,3383631),(853,3481935),(854,8523265060698026549423),(856,11585118278274758623261),(858,32342160285446053338259470),(859,2842945),(860,2842911),(861,3514715),(863,9445854496203099398328),(864,11806208973589243494429),(869,4169450606599229636640),(870,309517351944471313702795296782),(872,4169297444625050714129),(876,114852565094406983399596124),(877,139101174456498),(878,3416427),(879,2974049),(883,2730433392477196206094),(885,9445858998152788164798),(887,1914056233065988134),(888,8781505966930541256846),(889,4612172466017123393565),(890,137455261884467),(892,3416435),(894,36272091640008665385730100),(895,32342344752886790433775630),(896,77378373754329416902901917),(897,12765709907790410276893),(898,1914091971287842864),(899,3449209),(900,1139540462862344379),(901,9298285049412207411378),(902,5192913417963174971928579718742064),(904,3416445),(905,130857454854183),(909,94905289007684416478355482),(913,77378373754336014106886289),(956,50183428032612279305895485937893638174),(970,3383583),(973,8264925050529462878257),(990,186344292537933722786462789934273932984665081697787933),(1008,601708379337914165736578056360),(1021,118761685704857),(1056,2629919),(1057,9150621011629736509529),(1058,136903627563161),(1059,9150666047626010296409),(1061,1292568830941724704),(1062,8264979067335235330075),(1063,3383599),(1064,12986944725439260139551),(1065,2892063),(1066,1589788262728384526),(1067,2892091),(1068,8855473062466563088465),(1069,855784544581132339),(1070,136355549921511),(1071,9445602264933125718176),(1072,3547423),(1073,46849454592792328503812110),(1076,309519165923712734181814820878),(1077,11806425149669892284448),(1078,8855419025868775497821),(1079,138555110088927),(1081,15436791929),(1082,16644882646),(1083,10551947470165694996494),(1084,86441775180659589822799886),(1086,16644751542),(1087,16644882614),(1088,11142315338119512449038),(1091,968374535870169230),(1092,1135044561695826105),(1093,1364608281359892494),(1094,102266998014131),(1095,19647258443766438262210586),(1096,1013416029701980302),(1097,9445854489604284416153),(1099,139101174472872),(1100,19647258394216945615552526),(1101,37782916796570231252451357),(1102,106115288629401),(1103,3514721),(1104,2892097),(1105,1445708812874547232),(1106,77380144655278989221634208),(1107,3514703),(1108,2951812344557387202574),(1109,1292586425543950368),(1110,4169297444074959347729),(1111,3383643),(1112,2892123),(1113,86322065391674),(1114,27808651491857247890653210),(1115,3416379),(1116,2580767),(1117,3121499),(1119,9298010295745849467036),(1120,5192920838652308857113610638590108),(1121,16980517099),(1122,76473782453560183721664672),(1123,8781690615065556156591),(1125,1414228693312036890),(1126,138555109851260),(1127,117660630564928),(1128,117659959279646),(1129,9445858996502916423855),(1130,7121267458605139001480),(1131,3547439),(1132,77378373754336014106992800),(1135,8523251546600273993878),(1136,3514655),(1139,136354475982944),(1140,869298644482203801),(1141,106114953126063),(1142,213310893555784),(1143,633901771793504321392531013792),(1144,136353804664890),(1145,136353804435486),(1146,136351656951838),(1147,1126006022265520301),(1148,77380440028378443594170535),(1149,1589797059895312398),(1150,1589797059895279630),(1154,136352328237120),(1155,136354475720800),(1156,1085473625686343855),(1157,2535581007247682056356711945732113),(1158,111230030526305587991805976),(1159,9335124480068836401342),(1161,40213893347573537596200208750065614895),(1162,3416411),(1164,2744607),(1165,2951794321361710825486),(1166,9187528005075795230806),(1168,132506654728361),(1169,128105185681580),(1170,1121520015226888345),(1171,77380144655278989490102432),(1172,77380587593311190034784416),(1173,3579060207449847095310),(1174,127558852468911),(1175,127005875363982),(1176,1134992872366907451),(1180,8265123215508995563547),(1181,14508844000472858901004302),(1182,633900262407333437754310000808),(1183,138005152481459),(1184,8781519474430888452238),(1186,8486340030308973068315),(1187,1126006022265561269),(1188,3481969),(1189,1135030266030686301),(1190,1126030764498460845),(1193,75564985024913521260249265),(1194,633901471333153051284107296940),(1195,67103315944334965215543449),(1197,9298010295746184970396),(1198,19647258443769736931311642),(1199,101716906614956),(1200,9445858996502916423839),(1203,32340979549718945017839630),(1204,42540407510239714157474698352404037788),(1205,348491019297446828202548246141532879790236),(1206,5192920853159529390969101281992860),(1209,3121467),(1210,137454927306861),(1211,77380144857966263905157264),(1213,8781505959233557094542),(1214,1950091627960090666),(1215,77380587633871626241056955),(1216,1080943079768596527),(1217,14020088508102268911676),(1218,133605361377434),(1219,13577366650333239574576),(1220,77380440032886443281416344),(1222,9445854480806110961833),(1223,995415377369866427),(1224,1121520017173307542),(1225,136904298971351),(1227,1153058410180575337),(1228,9224466516030382334106),(1229,69520245219352135872135336),(1230,72241804093543345127047342),(1231,1004408832326475930),(1232,1076466426364403866),(1233,1076466426163077280),(1234,1139548159779520731),(1235,8043744272225300602907),(1236,12987016787981636993041),(1237,1153058410180837545),(1238,133606502392039),(1240,1292586425544015904),(1241,29319808829410534100279318),(1242,10551929440923711389721),(1244,16308986039),(1245,133056342933559),(1246,130857387352239),(1247,4612208486017445355549),(1248,9298280541963685781712),(1250,11806479192865420607517),(1251,8892402629997260972201),(1252,4169401060405654667278),(1253,13356005721448725102666),(1254,77380440019383342121746608),(1256,10551947470165694996502),(1257,77378373754336014710841497),(1259,12765628834750780399645),(1260,999917878961954969),(1262,1292586425275514912),(1263,29319698112917294823981070),(1264,7010591510958326554793),(1265,10551803340134145040406),(1266,9445858996502916456631),(1267,9445827471305524863159),(1268,5756068777307792465944),(1269,62870636630567371377090700),(1270,12765709902292852490266),(1271,1562802403186245664),(1272,29319845736439717038383130),(1273,67102393467516392284758158),(1274,3579064711052293357600),(1275,29319698112917294823981078),(1276,1657386792527921249),(1278,12987052816778924392473),(1279,77378373754333814680977553),(1280,126455716888743),(1281,9334921800491069595805),(1282,77378373754335464955027609),(1283,77380587377136758250774681),(1284,1139541562508189883),(1285,7140042078632064448836949919891488),(1286,1126006022332702874),(1287,1589855882760675350),(1288,9335178530961349116092),(1289,9445602264931715489841),(1290,77379849507373809331937440),(1291,77379554359468630784540825),(1292,14899929177),(1293,1589788262728417294),(1294,13577312604388260847663),(1296,41875753083717473129524173286927646894),(1297,1562802403186180128),(1298,10551929453568162258970),(1299,7010587004059560231062),(1300,869295345343209638),(1301,9445854492903893303465),(1302,1121527164602605737),(1303,1126036812349235381),(1304,37783212016548400826384464),(1305,11584965138294637936671),(1307,131957033582759),(1308,940911810296795772580843454524),(1309,12765561280205473407007),(1310,1117015867790123191),(1311,138555244347635),(1312,1418702609883824188),(1313,9335178533710866383036),(1314,1121528814205984976),(1315,8781519478279716069545),(1316,1288047087694594065),(1317,2951794321361710825489),(1318,1121530462130938039),(1321,1292583676697788442),(1322,7707949547534311094606685268574268),(1323,940939013525403965817992208413),(1324,1292568831210225696),(1326,122060287959063),(1328,9224457531373464854711),(1329,5192891128091365998974315441422480),(1330,1085473625619144864),(1331,4612203982417885093917),(1332,34155991687204313848217632),(1333,12765709898993713274909),(1334,77378373754336014643732633),(1336,65288783467239206024298632),(1337,33853944816841031007174696),(1339,77380144655278989489995921),(1341,8892402627796627103889),(1342,1139548160987160757),(1343,8523251547150365302934),(1345,16309379303),(1346,126039741161334520614191164),(1347,139101174456474),(1348,29319845686869884500394006),(1349,15973802089),(1350,8965973406568729206950),(1351,1094477526137757862),(1352,65288783471745004876275848),(1353,13577862111163839021104),(1354,27808651527870649867649046),(1355,36272091640008663774887976),(1356,12987070831176628568093),(1358,77380144655278989221560465),(1359,963870386016215063),(1360,77380144857966262831554705),(1361,9445872510051651666110),(1362,5071191717802530696739112820801711),(1363,9445858994854253281470),(1365,12987070831177098764368),(1366,9445858998153056600254),(1367,9187347847900856320153),(1368,9445872507302671253677),(1369,1121523865061171353),(1370,11806479192865622130720),(1371,11806479192865622065184),(1372,76473745650164369345388712),(1373,9445872505652396908717),(1374,1139547609687875765),(1375,626473226671208251843551854765),(1377,9445854495651665469621),(1379,138554908754109),(1380,9445854489604351516841),(1381,1657454962584191024),(1384,10551785325185745502233),(1385,13577366650333239771233),(1386,77380587633871627650302125),(1387,9445602263284059603117),(1388,73450729886136926427529384),(1389,633901773859778381417291382961),(1390,1121528814004191399),(1392,34156139337730741036646417),(1393,1288112508703596558),(1394,14020088512500852293692),(1395,1842034374364004401),(1397,77378373754336014710841489),(1399,77380439803184168843010208),(1400,130857387212905),(1402,9445602263833278406813),(1403,1982585),(1406,1661881594719895584),(1407,12987052816778589241376),(1409,4169432588352093552672),(1410,34155991763778151360233489),(1411,10551929440923711381518),(1412,855785096552431667),(1413,9445872513348709843125),(1414,227808473021290068920909422617),(1415,1121523315305357481),(1416,9445602264933595545649),(1417,77380550735878780488188084),(1418,73147022687203772742402214),(1420,67102393575606632236392590),(1421,137455262474421),(1422,1126034063570215093),(1423,9445827469656861687998),(1424,1657386792259428400),(1425,1094479175673667767),(1426,136355549880497),(1427,1585329197751697440),(1430,17248739478),(1431,309514329630138468605683433504),(1433,1842004685268148230),(1435,1824007878944710662),(1436,9335137999664952508592),(1437,11806208973589042167833),(1438,1819489987075645487),(1439,1126021967331680415),(1440,1126004372998103194),(1441,6715263414508770820127),(1443,8892402604704668164238),(1444,29319845736440270149992480),(1445,77378373754329416634458265),(1446,77378373754325567739732113),(1447,77378373754336014509539481),(1448,77378373754327766763020433),(1449,77378373754333815486283933),(1450,5192893616968061177342287737397388),(1451,77378373754333815150731409),(1452,1855602349998571552),(1453,11142342353119804006414),(1454,94905289007702009469853725),(1455,1558304301117038618),(1456,10551947455322220896270),(1457,9445858996502916456623),(1458,5829873742162616893457),(1459,309519165923766777377276010522),(1460,747773214494027441248387063822),(1461,86446239585456102966550542),(1462,137455262449846),(1463,137455397134517),(1464,18438037404183536125165574),(1465,1126033509989138612),(1466,8523251547150365352086),(1467,130857387344046),(1468,8892402627796627103920),(1469,11806208973588706598929),(1470,1364623676401926186),(1471,77380440032895240448180392),(1472,133605361139894),(1473,9445872505652531151023),(1474,1139543212648284350),(1475,633901773896676364367439560860),(1476,309519165923789295375412863002),(1477,6862837375892594237487),(1478,9445818439364909662381),(1479,616566985941803192001534238888),(1480,16779190507),(1481,8855139785649448001595),(1482,134706416558269),(1483,623997346519066714169845178522),(1484,18136064235225958058344462),(1485,96718677547955175890878481),(1487,8782753831213441218925957663285290),(1488,1360184405452513322),(1489,348491019074340321353380260382490097868956),(1490,42540164220360580322198694889474228368),(1492,139105000169715),(1493,86871082655759),(1494,1657386792259026961),(1495,3579064711052293046286),(1496,4169401058205691543566),(1497,8855274911783164182555),(1498,12987070831177165439005),(1499,119861130215514),(1502,15973834939),(1503,7010609527556127752346),(1504,77380587624863328481271981),(1505,9298285049412207452338),(1506,1085471975613522086),(1507,9335101944476365955244),(1509,1134992874514653275),(1510,15772115119),(1511,1585329197751664672),(1512,9150287705671201398812),(1513,9150566928848098377817),(1514,122060220588191),(1515,14429905055),(1516,8264979100320718872634),(1517,14429708342),(1518,227054520451086),(1520,1504261105521393678),(1521,1585320401054203921),(1522,869298644482162856),(1523,122060489056410),(1524,1135026963334570077),(1525,8929278042715825545322),(1526,1139547611231781052),(1527,77378373754335464955224224),(1528,869298644482097320),(1529,122608164495514),(1530,9187347847900856393888),(1531,8633787863964255625246),(1532,633901773896676373164606324908),(1533,36574175493945280184918033),(1534,16376553707),(1535,77380440032895240448180391),(1536,5192920855579189036321753791889575),(1537,76473450466227097123029136),(1538,8744797145060078903469),(1540,1139516821147680944),(1542,1121502422637977753),(1543,67405621298821952274096294),(1544,76171514199768713148104873),(1545,1085495617663516702),(1546,999920078253678746),(1547,77380587633871626240958621),(1549,136345415245849),(1550,5192910949640875495039169774067880),(1551,1121523865061171383),(1552,15101321246),(1553,103915929870504),(1554,1117015867252736089),(1555,77378373754333265394999456),(1556,77378373754333265327890592),(1557,1135035757280059467),(1558,9039760381214232846502),(1559,14899396694),(1560,123708011454494),(1561,64684541940893618367873176),(1562,8634085116382599127127),(1563,1139516820946280621),(1564,130304812941480),(1565,5192910949639104422957210400055469),(1566,74961665957351763972653145),(1567,65288783417701809146462352),(1568,77379812753510445037584473),(1569,842273747646120104),(1570,9445858992654625783983),(1571,16980582643),(1572,34155733468806181718056986),(1574,14698610903),(1575,1058452027854921882),(1576,100615985487958),(1577,16040779926),(1578,16846086294),(1579,16712081639),(1580,16309403883),(1581,12322888965331752443921),(1582,9298167905236373741599),(1583,1932061834408574990),(1584,126456320155706),(1585,126458200014906),(1586,1085473625820487822),(1588,1932097572630626336),(1589,1134986279256858705),(1590,702640713217220636),(1591,9445602263833748349104),(1592,633883637795520631962732953768),(1593,869296445190406312),(1594,824257699600760999),(1595,71938096854076145192525996),(1596,5111721881941108017167564483813408),(1597,133053592060083),(1598,7010614029506554798230),(1599,633900262407324405263133704367),(1600,15089576277628300705802),(1601,633900564749477784462659281063),(1602,1139516821281865896),(1603,1126033509787689111),(1604,9298285036216658911388),(1605,8265118726757004017815),(1606,5192913426427722037340252887441558),(1607,12282224726),(1608,9150666055327893749926),(1609,15503581350),(1610,7121168378859754864656),(1611,7121168378860896133150),(1612,9298276032309361516649),(1613,869298644012302493),(1614,106115557032093),(1615,14966579296),(1616,5192910949338164388774541834518672),(1617,16106922065),(1618,1008885488952279121),(1619,8043428987816261165072),(1620,309521584070576445756906119185),(1621,9445827471305525125310),(1622,100617059360870),(1623,67102393575606632236400793),(1624,621519046707045605875471753385),(1625,599220409853573306305759027369),(1626,77378373754333815486275741),(1627,633900564306530746712261566614),(1628,15503646895),(1629,75264487744112721214759080),(1630,9298285045013825806508),(1631,106115288719480),(1632,309519165923789311318398599185),(1633,1630361895557619754),(1634,139104529866933),(1635,71938096822548198350635152),(1636,42540407646428534201753206248237793448),(1637,106115557187752),(1638,9187564022332975931565),(1639,1008928926641356951),(1640,633901471628273909023951478964),(1641,76171551124784803583811764),(1642,7932955736791659724953),(1643,76171551124784803583828151),(1644,9335137991417541386413),(1645,5192923331761720431928092235563181),(1646,13577366650333239312401),(1647,623997346814237114257389314226),(1648,5192920855577270336222018913312937),(1649,601708379337927677085820002478),(1650,9298276039460415545527),(1651,9298253493974487998647),(1652,9445602263284059594925),(1653,9150566931049000927325),(1654,7121294495598079500455),(1655,16779141295),(1656,1085471975546167438),(1657,75564874330936079956549786),(1658,7121285486199533084817),(1659,633901773675297426579960324268),(1660,16846217382),(1661,633901773822880387468403105972),(1662,76473708765686170631233709),(1663,626472621950057539945515901101),(1664,999917327192875175),(1665,42540427928838440158665487058615042220),(1666,1126031864211808428),(1667,1121520016837296279),(1668,1135041808822624435),(1669,42540427928838440158665487058615042225),(1670,1126030764498362541),(1671,9298285045013825806513),(1672,5829819707764255350814),(1673,8523251547150365376687),(1674,69822476687767142139265174),(1675,15200680128819680116784),(1677,633901471628318974707039109289),(1678,9445858996502715359422),(1679,14905532228039044595752),(1680,633901471628318969210084950185),(1681,138005421367527),(1682,16175136999),(1684,9445827471306397565118),(1685,38884340828257813667862648739894386702),(1686,9445872513350522175672),(1687,2031858),(1688,123159933321309),(1689,85771571437601),(1690,684626314707345437),(1691,711654509138894875),(1692,6862891406993494630427),(1693,7896044219949998620695),(1695,139105067212993),(1696,1008885483583037465),(1697,136355683975258),(1698,225322920576877649162462814222),(1699,133055940337760),(1700,136355684024416),(1701,77380587377136758250971296),(1702,225322920576877649162462814225),(1703,589329583407970170302442619048),(1704,133051376934940),(1705,136355683467292),(1706,14698602646),(1707,1589796509132775446),(1708,34155733486820580227538966),(1709,1121502422705299632),(1710,9445602263833278406801),(1711,11806425149670160719904),(1712,8523400165938068603055),(1713,1771099121151472033814),(1714,1288055334098952218),(1715,19647110815760756311769105),(1716,77378373754336013972668561),(1717,9335137998013805895825),(1718,10551749296938616569873),(1719,86441553675605619815735313),(1720,264946673646399610962649014289),(1721,1837537373954220104),(1722,13577366650333239713840),(1723,309519165923789298674753200160),(1724,1071983717189583020),(1726,57430876342741401465061542),(1727,7895909093815544946774),(1728,63142670713340669229180433065040420950),(1729,9445854496202025271449),(1730,7895909072372517560347),(1731,137453853433883),(1733,8781505959783715618831),(1734,9445602264933125562521),(1736,9298262498974652268700),(1737,5111756537009870926571554578071694),(1738,18136064221712409658867734),(1739,15772475558),(1742,12765583798204147130397),(1743,137453719216155),(1744,9445872513350522077372),(1747,77379554359468630784516249),(1748,1040435979339817126),(1749,29319845686869884500394001),(1750,633901773859778372620124618904),(1752,14020088509750865256508),(1753,111225787599529898594918417),(1754,1360184397399375886),(1755,1139516820946149533),(1756,911232676665532739478851264552),(1757,1139543212648169648),(1758,7896026205551489368087),(1759,139103120883931),(1760,69292378575947752997978706248991203359),(1761,32342160285461448380203034),(1762,623997346814237112607853396118),(1763,12765628834750780629023),(1765,5192920855579189036321753791881383),(1766,11585037196439035723823),(1767,9445872513899807842485),(1769,34156139337732941200875552),(1771,855787845331624102),(1772,13577348638134156230704),(1773,10551947470166701637663),(1774,599220409853573306305759010985),(1775,5132066197919072267949462844268710),(1776,855785096552431639),(1778,708159133236895211427645874190),(1779,6389429497982544050344039933009934),(1780,11142306355109513519118),(1781,2535541388330389455694742132350993),(1782,1360113478899417105),(1785,1116995524207468631),(1786,1008928926708514903),(1787,10588994101595125514272),(1788,29319698112917294823948302),(1790,1071961176731140142),(1792,102816619585650),(1793,119855156830301),(1795,136345952133207),(1796,136349106233360),(1797,2031703),(1798,871585959133831136440144814112),(1799,1288116365248692238),(1801,1445673074652561422),(1802,77380440019383340577980585),(1803,8855419025868774957083),(1804,16309280946),(1805,122608164495538),(1807,9298239945236414078993),(1808,102816619585623),(1809,12550856791),(1814,16779206707),(1815,11677196303),(1816,122610312241306),(1817,1491031),(1818,76170554586208780323364894),(1820,1121528813870096557),(1821,1925343),(1822,1094497317548384410),(1823,633901471628201851429913551027),(1825,827013467520479179595242135569),(1826,131951059804241),(1828,8892371079507813466287),(1829,8597038523445203509398),(1830,138554706460759),(1831,9224241334399477842088),(1832,8781505959233825415310),(1833,5192920855579152102277570226479283),(1834,1288055334098952214),(1835,10551929449170115747865),(1839,633901773859778372620393087132),(1842,1139533313822048429),(1844,76473745668174921980141741),(1846,1884275),(1847,1982694),(1851,15839617247),(1852,1139533313822007450),(1853,633901773896640335570420596892),(1854,16376553695),(1855,1982567),(1856,34155733486830477442932768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577041,get4 s2577041 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577041 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dda018c45f01ad 0x15842d1406d8bd2 0x1600287d282e3 0x28ca0b9c1510ec5) (w 0x11344eb43a983d2 0x14c6102853288bf 0x16fa050c5ed0141 0x15d43d845439176)) (q (w 0x26ec3db45898af2 0xe243c445c18b12 0x188612981a68c37 0x336a311c3311a06) (w 0x14410946318686 0x2b1c1478e1a8c77 0x1a262ef85a30ad2 0x1ace2f685df1409))) (q (q (w 0x1e02036c06d0b81 0x38409645c180a2 0x130a3d8c1510f3b 0x23a41bf47b783a2) (w 0x4e00986bc9093 0x20cc41684851061 0x17b42ef8a0690cb 0xe7407186d090cf)) (q (w 0x21c612681a68da3 0x1f243c58d6f0e69 0x1dbc02887b090f7 0x2daa3d8c7c90f16) (w 0x1e143b4805102a2 0x316c39348838f86 0x7a441848858f8e 0x15cc3fa48958f9e)))) (q (q (q (w 0x22f62828e7a9177 0x3242464c4d90975 0x23762f488db8372 0x238e22688ab16c1) (w 0x21f408a84770832 0x10665d5811591ea 0x1cd2468cb4311a1 0x1cda472c72703d2)) (q (w 0x56c38f48e98a4a 0x177c5a648ff82a2 0x12143fa49018bda 0x2994464887e9207) (w 0xdec17582e7113a 0xcc42f685e90bbe 0x244612988709193 0x14144bb424f849e))) (q (q (w 0x17a41278c09113a 0x21fa44ec5df0662 0x63444e85df15b6 0x14604806d1192) (w 0x39a467b491788aa 0x247e2ef855f1cbe 0x1ede2f487b704b1 0x247c3db81a111b5)) (q (w 0xcc42f48c09122e 0x23240c6889d0306 0x1ede002806d08aa 0x1aa4096861b0f05) (w 0x236e36786c310c2 0x4b448bcd110f19 0x247e46b88610422 0xbac17388dd10fd))))) (q (q (q (q (w 0x23240c6889d0f6e 0x1156002845500da 0x69c2f285611639 0x2abc1bd824d04a6) (w 0x1ede2f685df05d6 0x204a43fc5e51635 0x20c441f877516ba 0x21fc0d3489d8f9e)) (q (w 0xdfc0fe82531193 0x1b42f685df06f6 0x22345e148dd800a 0x38438d488d8bca) (w 0x20fc3ba87911267 0x223446e49358f9e 0x115403680050f6e 0x223643f83528f6f))) (q (q (w 0x103e3d4857d081d 0x1e9246ecb611105 0x121c2b985870cfe 0x22dc38886c3113a) (w 0x11dc46e86410f2a 0x31b447a887d08ba 0x2eac207841918d6 0x5240c1818d02f6)) (q (w 0x11543cb80050f6e 0x161e2668712881f 0x17b46c685e516e5 0x19fe002806d0bbe) (w 0x2232389c9231125 0x2abc0fe806d0cfe 0x142ef82eb06f6 0x1e4a33fc4550bda)))) (q (q (q (w 0x21bc03647b798ba 0x20b233fc4550cfe 0x1c9247ac7cb03d2 0x4b4098815b054e) (w 0x1c9646b88610422 0x1cd439e88690e6d 0x23443f349238e4e 0x1f4443b879291a3)) (q (w 0x238c5b58760926f 0x1ec44418937063e 0x252c24486cf10c2 0x391417588d108ee) (w 0x5ec72284191756 0x19fc0a48183031a 0x11543cb8005081e 0xde4195824e863f))) (q (q (w 0x17b42ef832b05c2 0x304456b81a6849f 0xb862ef85e905d6 0x93c48885e5147e) (w 0xc7c22a806d000a 0x177c1958b4e849f 0x2d2c5f2440f8bda 0x103c2f685df06fa)) (q (w 0x74426083de8833 0xdec19681a703ba 0x17b42f485df05d6 0x21f420c847b081e) (w 0x21241be441988f6 0x1eaa33fc5ed0bbe 0x84409782a71686 0x122c36788d710c2)))))) (q (q (q (q (q (w 0x2eac47f8ab30806 0x69c12881dd1c8a 0x303433f8223081e 0xbac1bd8781065a) (w 0x1c4c20c85ed0bbe 0x177c175837b065a 0x21bc33f840f0bda 0xc7c0368797000a)) (q (w 0x1cf2036c455049e 0x19342e18b03045e 0x154c26286c50e22 0x252c27f88930912) (w 0xbac2ef8e4508fa 0x1ffc22e8604854f 0x79c40087670e5a 0xde418882a708ee))) (q (q (w 0x39142f685df05d6 0xa9e7228bab022a 0x9640ee88930fcd 0x261a20cc2eb0bbe) (w 0x1e0c3ff87250dee 0x1e4a302c1e71002 0x1c944a4878b0642 0x252c24486cf0d92)) (q (w 0x36c30284771126 0xa9c1118419133e 0x39145d5811505d6 0x60c0c6817b01e6) (w 0xc7c127806d0292 0x142f485df08aa 0xcfc5a7406d8f2e 0x21a208ac5ed0bbe)))) (q (q (q (w 0x93e3988ca50096 0x1c0a036c06d0fd5 0x2a415b40138026 0xd0c08a81a6854f) (w 0xb5c2f685df06f6 0x102407086a285d7 0x1e2c39a87ff0ede 0x220218fc7c91062)) (q (w 0xc8647881e916fa 0x97c6968bab063e 0xacc58a80ad0152 0x24040ee81d1056e) (w 0x454188822305d6 0x17b42ef837b06fe 0x203208ac2d710ce 0xf24471831f08ee))) (q (q (w 0xbae3c587350ede 0xc7e0568a7119a9 0x28426780c303c5 0x75c60140c3836a) (w 0x21d42f680ad056e 0x69c061818d090a 0x17b41bc8343067e 0xb5c3cb81150bbe)) (q (w 0x9ca20cc06d000a 0x2e1a22ac5e514fa 0x177c23b8cd5051e 0x69a302c5ed0bca) (w 0x18140d3445588aa 0xdd4126825308aa 0xb5c43384850832 0x143cb806d022a))))) (q (q (q (q (w 0x1b0c0e38b268833 0x19143ca86a31292 0x1ec4175822f01c2 0x20b43c587350ede) (w 0x367a302cbab0f92 0x2ffc46d855f172a 0x122c23e80a1056e 0x116c201841f018e)) (q (w 0x17b42f285df034e 0x22e417d467f8292 0x25412f8713825e 0x69c0da80a10566) (w 0x23c443a81e911e6 0x1416b87970bda 0x19fc18881490c0a 0x10647228343067e))) (q (q (w 0x4540bd818d1756 0x1416b88670f2e 0x7a44be40a180da 0x19fe24581670d9e) (w 0x75433f8403063d 0x335415b825f034e 0x17b40508477015a 0x5ec20c86051c8a)) (q (w 0x219c08a8149031a 0xc443cb806d05ae 0x286002833f0686 0x7560d181a504b1) (w 0x2fe412c855f1965 0x7542f685e50bbe 0x11141f18b148cff 0x19fc10085d717da)))) (q (q (q (w 0x1e5c2f685e50bbe 0x1d9a1f1c1d50446 0x4bc24580e107de 0x199c470889f025a) (w 0x1e5c47888f31102 0x88c433860507df 0x17b42ef837907c6 0x2eac20c8e450142)) (q (w 0x4540a4818d02f6 0x1e5c036800505ae 0x181606285d687c7 0x9643338201113e) (w 0xadc0d481d10422 0x5242f283e3015a 0x1064722817b1756 0x88c3cb8115031a))) (q (q (w 0xb5c2ef80a106f2 0x2862f6800500da 0x177c08ac18d1539 0x117433943e38bda) (w 0x20cc3b787b105d6 0x379c60942eb9756 0x10662f681e905f6 0x10643e0892b0ef9)) (q (w 0x8144bb44198f2e 0xa2c392c1a70cff 0xde42f483f51822 0xf8c2f685df06fe) (w 0x284002806d05ae 0x21262f2870a8f57 0xef4424825f0831 0x69410285350a66))))))) (q (q (q (q (q (q (w 0x21d413980c31192 0xc440a485e90bbe 0xa2c33f83528187 0xbac3d580c319aa) (w 0x60c0a485e90142 0x5ec5d583790622 0xf8c2f685df06fe 0x1e5c002806d05ae)) (q (w 0x23fc5b287208187 0x106449d88f28833 0x2a44cd8bab0d7e 0xa2c0d48095015a) (w 0xdd46eb80cf0532 0x69c6c682230f2e 0x30c129824d07c6 0x142f6806d05ae))) (q (q (w 0xc74175467f8bbe 0xbae3e488330ede 0x13fc3d5c6bf0329 0x177c1fa828f04d6) (w 0xad44708ae287eb 0x23cc440826b0cce 0x13fe2f688f104e6 0x24d42b689130f99)) (q (w 0x6a41088663116e 0x2b414282b71a86 0xbac1fa84ff08ee 0x1e5c5d581490bda) (w 0x363433f837b02f6 0x88c1268253034e 0x17b42ef83e30186 0x284002806d05ae)))) (q (q (q (w 0xf8e6c681a68187 0xdfc1bd81fd1202 0xb5c2f685df031a 0x1dbc0a88d6287eb) (w 0x1443be44ff8f16 0xf1c4c387928cff 0x22dc17f8bb3024e 0x2e7c10686f70cc6)) (q (w 0x49e2f6867f03d2 0x1df2433cd751765 0x1edc43389670262 0x199c42788e10dda) (w 0x1e4a093c1270422 0x22dc17f886700a2 0x2e7c10686f70cc6 0x23462f6867f03d2))) (q (q (w 0x1e4c376886712cd 0x84449d884f0efa 0x2a427f812711a2 0x375c0d48c7d012a) (w 0x7f411183f506a6 0x6341bd837f0622 0xb5c3cb85ed0bbe 0x30c050800500da)) (q (w 0x1ffc0ad892a824f 0x21a43c643f58f16 0x37e227fc77d0f26 0x2acc20184ff02b6) (w 0x2eac49183f50642 0x25405680a904be 0x7740e882b70566 0xdfc53183110446))))) (q (q (q (q (w 0x17b42ef818313a6 0xc8672282d70f2e 0x298c1fac1d1056d 0x177c0bd80a906fe) (w 0x29a468c2d70bda 0x199432088b703d2 0x24ac3e040a78c8a 0x254056812f014e)) (q (w 0x244e0f48b9891ff 0x244c4a1cb8b0f95 0xad415b825f0352 0x39142f6891711fe) (w 0x345c3e5494f9756 0x844489884f0fa2 0xad415b825f0352 0x17b44a784ff11fe))) (q (q (w 0x1f2a47fcbab1c8a 0x19942628881175a 0xfbc3228ab31292 0x25405680c7025e) (w 0x88c27f892306f6 0x177c47f831106f2 0x10641758bab0bda 0x1b416b832111a2)) (q (w 0x30c0938e45000a 0x1dda1f7c7970142 0x17c0968867020e 0x213c31488e10dda) (w 0xadc0d482110cce 0x88c49184ff07de 0xbac47f831106f2 0xc844688bab0832)))) (q (q (q (w 0x28406181271c8a 0xb5c3cb85ed0bbe 0x386a02fc00500da 0xcc4604891104d2) (w 0xadc05682728143 0xb840d38cd303ae 0x2b5c1bc89550656 0x17b42f485e50bbe)) (q (w 0x94c72740c385ae 0x179405080c3049a 0x17c002806d05ae 0x1f9c49587808143) (w 0x2eac7228149015a 0xcc41bd818d02f6 0x30e2f685df05ae 0x4b42228b270f19))) (q (q (w 0x238444f80db0e12 0x310c333899f0402 0xadc0d481d10422 0x5ec5d580c3056a) (w 0xdec1118149031a 0x17b42ef83311812 0x1403682d70f2e 0xad2061c0a100be)) (q (w 0x2a4468837f19ea 0xb5c2f685df02f6 0x103c5f2837a820f 0x17b42ef818d1202) (w 0x11746ac412785ae 0x2b440088070ece 0x15d441142e1812a 0x1932175c82f1a2a)))))) (q (q (q (q (q (w 0x202a190c80108ee 0x15d468a86ff08ee 0x8bc39c871f0e5a 0x9bc17584190642) (w 0xc865d585ed056a 0x11dc4008d81100d 0x1c4444f84891296 0xc8410886630cce)) (q (w 0xadc13781a905d6 0x3cc3c082e1056a 0x177c1bf8ad706f2 0x2eac72285ed0bd2) (w 0xb5c35981270832 0x1a246f982e085d7 0x74454682b70566 0xcb43c0825903ba))) (q (q (w 0x1acc09384190bda 0x30c08382eb05ae 0x1e5c036805f0142 0xb843c14321800a) (w 0x38d43c943ef815a 0x227c06d8489025a 0x964333899f11c2 0xadc0d481d10422)) (q (w 0xc841bd80f307de 0x2eac20c82eb0446 0x30c08381271c8a 0x177c02f86b30142) (w 0xb5c3cb85ed0bd2 0x2202002c00500da 0x199402fc3111622 0x17b42ef8645014e)))) (q (q (q (w 0x1600287ea80db 0x12050c1d1034d 0xf1c47140059c76 0x30e2f28b90814f) (w 0x2eb2079ce7d0fe5 0x23743b04107845e 0x21b2175cb6b024f 0x1b0c24484450cf2)) (q (w 0x177c32287951292 0x15cc3e743218bca 0xcb41bd43ef8f4a 0x18a60c6890089ff) (w 0x1e0233cc45d164d 0x38438f46899ac6 0x1ace5d9822f0e4e 0x31b446e86b10ef9))) (q (q (w 0x227c44189370912 0x198c33388b711c2 0x219e5d582111756 0x1e5a468cd850f81) (w 0xacc04a81a90d12 0x2032344c5ed056a 0x94c604487b90f6 0x7469c89f091bb)) (q (w 0x15c4226877491ff 0xc743de48ff91fe 0x1dc43e587bd8016 0x2052480c5ed1072) (w 0x17b43e187690f7a 0x24460ad8dea8f7b 0x156a491c24d06f1 0x295c2e1807d07c2))))) (q (q (q (q (w 0x1c4408486b114d6 0x190431c88b7122a 0xc74023814d16c2 0xf862b2898880fb) (w 0x156e0ae81570e8d 0x177c2f28cd90399 0x5740b78740839b 0x1d146ed8740929f)) (q (w 0x177c6d649518e9a 0x258e2f484ba92b3 0x2c524b2c1570e91 0x177c0da84d11a5a) (w 0x109422d496f8bda 0x11fc44b8331067e 0xf840d3497185b2 0xdec0c982510496))) (q (q (w 0x11fc16c89710d4e 0x1dd21f0c5ed0bbe 0x225a4b8c8131366 0x225a4bcc5ed14fe) (w 0x25e643a897905aa 0x25f62b8809d0eb1 0xdec0c98cf50d3d 0x17b42f285df06f2)) (q (w 0x55c0a8873e9317 0x1d040b1875c932b 0x95c0c949af932a 0x27724dbc37b06f2) (w 0x1d624ddce57078e 0x15c441b49c38ae2 0x277a4eac9bb139f 0x1d1402883c701c2)))) (q (q (q (w 0x27544edc73f0eaa 0x11fc1058005184a 0x20044688c4893ab 0x82c0028c2513aa) (w 0x1b447849d588fe 0x144e180511cae 0x2c52036c47f0416 0x2de42e681d71cfa)) (q (w 0xcc42f685e91672 0x35924eec253067e 0x1ec403689f191a2 0x122c36788610186) (w 0x30944ea89dd077a 0xcc423f820b000a 0x2546b1406d912e 0x1a22061c2b50352))) (q (q (w 0x17b41bc822319ea 0x94422a46898bbe 0xdec1bc81930496 0x142f685df00da) (w 0x122a036c47f0416 0x275602883c711b6 0x82c00283e100d9 0xb64705406d88fe)) (q (w 0x9bc13943e180da 0x141440049dd9c36 0x122c22283c70bae 0x4b43ca86c3090e) (w 0x69c02889dd11a2 0xb54612889707c2 0x177c03682cf05b2 0x11fc10580050bca)))))))) (q (q (q (q (q (q (q (w 0x1442f0864c80db 0x238c5e943e188ee 0x2f444238051078e 0x36c34983e10bc3) (w 0x17b421c81a719fe 0x1b423b820b000a 0xf8616a82cf08fe 0x2184441839d0f61)) (q (w 0xf1c5d8848b0d9e 0xf1c436464d8c9a 0x1b0c243848b0d27 0x34c424349dd8f2a) (w 0x14417587950d86 0x1c724fdc47f08ee 0x1fd420b87531ad6 0x2c9c1de83c9108e))) (q (q (w 0x2f4c226845f11c6 0x19043ca89150d86 0x27ec5e8805105d6 0x11fc105800507c2) (w 0x121a1f0c06d08ee 0xc8436183c710da 0x11dc02882eb0f2a 0x29e02880a68643)) (q (w 0x262c11185e10641 0x17b42ef89b706f2 0x1b423b820b000a 0x2c52190c3e108fe) (w 0x2de42e681d70a92 0xf1c43682531672 0x1b0c243848b077a 0x179402882eb0f2a)))) (q (q (q (w 0xcfc19885ed0bd2 0x11dc1f08321112e 0x105c3a943e180da 0x94c59c8dbb0c0e) (w 0x238c1de83c7108e 0x2f445e980510dfe 0x17a4190889707c2 0x1b423b820b000a)) (q (w 0x15945c3432188fe 0x64c1258251034e 0x17942ef837b06f2 0xf8616c84770bda) (w 0x173473b80510c99 0x100c1fb82b717fe 0xcfc44b845b12de 0xb6406583e10662))) (q (q (w 0x177c03684770642 0x11fc10580050bda 0x82c00289af0f02 0x26ec41b406d88fe) (w 0x11fc6128759100a 0x1d244dd87f08643 0x82c0028c250fce 0x11942eb81bf08fe)) (q (w 0x17942ef847f08fa 0x61c72241bf868a 0x310c0e688c507c3 0x121c24584451c36) (w 0x14409687950d86 0x10e406d85ed0bca 0xaac1fe41cd868a 0xd140e684031c36))))) (q (q (q (q (w 0x35a20e6c2d5059e 0x17862f685df030e 0x1b3c4308ddb0fd1 0x1efc3f883c70916) (w 0x25da303c1bf08ee 0x177c2f08505049a 0x69c326c3450bd2 0x1f3a303c47f0c0e)) (q (w 0x25446ed8977882e 0x105c3fa49fb97a6 0x7343038a078e92 0xb3c16c82d5037e) (w 0x1b423f820b000a 0x21846f28210837f 0x181e2f681cd91ae 0x18161008e450c09))) (q (q (w 0x17942ef847f0c9a 0xa3c6a74a1f868a 0x177c2eb85d50a52 0x14a62f685e90bca) (w 0xf2439d84170e39 0x14a2519c4870912 0x12140d38a33088a 0x11fc105800504b2)) (q (w 0xdec0c386cf143e 0x177c2f6834506f2 0x175c56588468a53 0x122420184450b4e) (w 0x94c0ee8e450916 0x181c36786f70a52 0xde40c382231756 0x17942ef81bf06f6)))) (q (q (q (w 0x11fc10580050bda 0x144b2806d068a 0x1b63c0847f0416 0x1e2420b84c71609) (w 0xfdc2d384c10f22 0x17b415b85e90bbe 0x218431580ba837f 0x1b603687d28177)) (q (w 0x21d2294c2d31615 0x343447a852515e2 0x39142e985671646 0x11fc2f0864d0402) (w 0x17b42f485e50bbe 0x6a41a286c91292 0x235c111820f0422 0x1cb2326c1a70d9e))) (q (q (w 0x293e39d8a358ae2 0x12c0d383450bc2 0x280c1be82d90c9a 0x17b42ef834502ee) (w 0x15c43f3464d88f6 0x201252dc47b14a3 0x296c3ba87cf080a 0x1aa41dc88af08f6)) (q (w 0x20c685837c880b 0x101421c8cff026a 0x193436185ed0bbe 0x177c45e44058686) (w 0x204a21cc3430bca 0x296e3fc88bd8ae2 0xb6421c847b080a 0x101623f84790c9a)))))) (q (q (q (q (q (w 0x391252fc24b1ab9 0x11e423f84050872 0x177c1a18a5f0c9a 0x4e41118b68880b) (w 0x17b42ef837b06f2 0x235c1a184050c9b 0x15dc39c44058d9e 0x1cb470482d912b2)) (q (w 0xd0c2028a5f0096 0x82c00285df034e 0xdf2202c47b08fe 0x297c2f68177143e) (w 0x122a4acc5df0686 0x309421c8a1f9c8a 0x1814353443988fe 0x256421c82d90196))) (q (q (w 0x17942ef834314be 0x69c23d84790bda 0x11fc1058005080a 0x7542428454880b) (w 0xcfc637837b02fa 0x177c20281a5059e 0x101623d820b0bda 0x1b6a21cc2011cf5)) (q (w 0x4e41fa44559886 0x17b42ef837b06f2 0x390c39743f585aa 0x25664d382fc8c0b) (w 0x15c429e4a6f8f82 0x14f6367861705fa 0x22f2538c0dd1109 0x97c5378a710a7a)))) (q (q (q (w 0x4e41bf81d10566 0x280c23c85df12f2 0xcc418885ed05aa 0x185c23d840507ea) (w 0x22f636186a90d9e 0x17b42ef817d13fd 0x101416a88bd12f3 0xf246538c6c917b)) (q (w 0x11e445e8a330916 0xb544bc85ed1406 0x11fc1058005080a 0x11340228032917b) (w 0x1f044d3872d0ffa 0x41a019c74b0ece 0x34b44128733098a 0x177c01981950af6))) (q (q (w 0x1aa423f820b000a 0xcc30287f88067 0x1b2431e89490d52 0x391424586cf0d86) (w 0x11e445e80cb12de 0x17b450181c10346 0x25e41fa83310622 0xce23d840505aa)) (q (w 0xcc201845b1849 0x68c16a83f50662 0x82c002847b080a 0x5b4396403388fe) (w 0x11ec1e840458e96 0x5b438f440585b2 0x1d92302cd350e7e 0x18f63a4816382c6))))) (q (q (q (q (w 0xdea45ec34314bd 0x17b42ef8405112e 0x1812202c0330292 0x17b416a8a0312f2) (w 0x82c0028033080a 0xce03687d308fe 0x21843c08ddb0f7d 0x17840d3406d8d9e)) (q (w 0x121c1e48129080b 0x1b44ffc42b0916 0x15c422b88f080db 0x105c41f445787d2) (w 0xb645034a038eb6 0x82c002806d140f 0x1e02036c2cf08fe 0x29c636788611bb6))) (q (q (w 0x49e3be867f024d 0x1b3c430842b14e2 0x11fc4a584870cff 0x27ec3c04a718856) (w 0xc742e2871910c2 0x1d124fdcbd10856 0x2a84423497792ee 0x122459384ef077a)) (q (w 0x177c33f89fb1466 0x82c00289770bd2 0x82c0028a0308fe 0x27ee215847f1296) (w 0xb640368a7194e2 0x6c01c805c80db 0x1a9430f838d0706 0xf2459986030772)))) (q (q (q (w 0x1cb407480ed0132 0x17842b7812d025e 0x69c402805103da 0x1fa423b87830e96) (w 0x41423f820b000a 0x1aa4367862b10c2 0x1784396401b8d86 0x3a63f48477034e)) (q (w 0x6c47884770f85 0x6e07483c90916 0x15c44798e570eb1 0x1b3c43080ed87d2) (w 0x1b4705801a8707 0x2f4a00dc2cf05b2 0x187e23f8c2508ee 0x220c23b89f10f05))) (q (q (w 0x11dc6bf88068d4b 0x1a923a5c47f1296 0x1d2c24386cf10c2 0x1430f838313e3) (w 0x1dd253ac47f0416 0x15c44668a7988ba 0x29fe2438a7d87d2 0x187c00d89f114ea)) (q (w 0x11fc105800500da 0x25943c0401b85b2 0x82c002801b00db 0x181c3c0401b88fe) (w 0x2a0636789659756 0x122c243844b18d5 0x28ca550ca811537 0x2a845018a810896))))))) (q (q (q (q (q (q (w 0x2a0623f820b000a 0x2a86367822312c9 0x307c12683a5171d 0x181c13d43a5949a) (w 0x122422586711072 0x2a6c20183a51c8a 0x9ee21582231756 0x2a861118a811542)) (q (w 0x181c3c184770f09 0x1b3c5d583831553 0xe0e23f820b000a 0x186c12c85870421) (w 0x1c843bc83c90402 0x17945d58aa90c0e 0x235c111820b0bd2 0x1b3c36186a90706))) (q (q (w 0x11dc39643838446 0x382c2c3c3c90e5e 0x177c2f6837b030e 0x82c002861f0916) (w 0x17b41bd814908fe 0x11dc407461b8bbe 0x71c20183a51002 0x161c37b848b0912)) (q (w 0x71e5d582231552 0x15ec2b086bf0e65 0x177c1e485770e72 0x122c722824d034e) (w 0x1314722890c9553 0x100c2058c41074a 0x177c30386f71552 0x88c23f820b000a)))) (q (q (q (w 0x102c5f1490d87d2 0x71c48687410e42 0x82c0028bab0c36 0x61c550838308fe) (w 0x17b41bc837b0292 0x1dc21c1c01b0bbe 0x26ec30dc83908ba 0x2c9a486c48713b6)) (q (w 0x276e3c9878d1c6a 0x14486840b0e91 0x1fc2550c47f0416 0x276c550874b164e) (w 0x2aa602886069543 0x1ec43c789ad0f11 0x12342bb857b09de 0x38d420583c70a46))) (q (q (w 0x2aa43c987410f1a 0x88c23f820b000a 0x252c3de4aa990c2 0x252455486a48f7b) (w 0x2a8436786c910c2 0x2546b189da9543 0xa3c15982b50352 0x100c4fd8a4d034e)) (q (w 0x2aa65e585ed090e 0x2ace36788611bb5 0x92c550867f1551 0x88c1c189b70326) (w 0x6c1bd83790292 0x82c00285ed0bbe 0x2a0430f401b88fe 0x82c0028403183e))))) (q (q (q (q (w 0x13bc570438388fe 0x181c390878d0ef2 0x17a42f2820b1756 0xe0c50f86cf11ae) (w 0x88c128825303ba 0xb541bd83790292 0x6e2f685df0036 0x161c1f482f708f9)) (q (w 0xe9430f42f788fe 0x93417b848b0806 0x3e46fa81c685ef 0x96450f899f0c3e) (w 0x82c002819305ee 0x6c105868908fe 0x177c2f6837906f6 0x28cc2258a02838f))) (q (q (w 0x1454d827b05ef 0x262a13dc47f0416 0x71c215827b030e 0x6c23f820b000a) (w 0x177c2f6837906f6 0x1d6c2058806838f 0x17a42ef80d484f7 0x11f407c830b10e2)) (q (w 0x287c2c383e91c1a 0xb3c2f685e508fe 0x35624583bd05b2 0xdf44dd82570fe1) (w 0x61c3a4878101d2 0x82c00285ed0bbe 0x20fa074c05b08fe 0x29f43a5438394f2)))) (q (q (q (w 0x187c24380d501d2 0x6c23f820b000a 0x3560e382d9059e 0x2f2a074c2f71535) (w 0x354503848713fe 0xb3c23f820b000a 0x82c34440d5838e 0x17b41bc822312ca)) (q (w 0x11c38e41c78bbe 0x1e0a17bc12d136a 0x1e122c3c72d1ada 0x1a2606d80f9025a) (w 0x9bc13984771a85 0x383c5f947798616 0x6c06a86cf10c2 0xb3c20249659756))) (q (q (w 0x6c06a86cf038e 0x17943bc440592ca 0x2c8c3c747798bda 0x35944b2c7910ada) (w 0x21842f6877901b6 0x35436781c705b2 0x9bc6a847798036 0x2d8406d87750616)) (q (w 0x1442f685e5025a 0x17b4202877912ca 0x1b3c0e382d910c2 0xc3206ac01b01aa) (w 0x122c36788610d12 0x142f685e50c3e 0x1e320e3c47f0416 0x181c3a08721037e)))))) (q (q (q (q (q (w 0x10ac074847d0d9e 0x145d58e45038e 0x2a34589847f0416 0x94c0e881dd0326) (w 0xdec1bc822304a2 0x177c06a81a305aa 0x11fc10580050bda 0x82c002806d0036)) (q (w 0x333c526401b88fe 0x17b41458299056a 0x1cfc33c875481ab 0x20043a58b26837f) (w 0x6fe13d81bf0816 0x11fc2f280fd074d 0x71c23f87bc838f 0x276c71a8a0a838f))) (q (q (w 0x17a42ef81c70f26 0x1cfc0708744838f 0x1ec2202cd651cae 0x38e44d6878d1306) (w 0x15dc2bd878f0f12 0x1a9420287931c6a 0x1b3c36288610e22 0x11fc1058005038e)) (q (w 0x8140fe83410622 0x2c9c48041c78036 0x12241de853513b6 0x10165e585e90bbe) (w 0xbfc0f4894d0f61 0x218430b81271a6e 0x71c21584050d9e 0x69c1a081fd040a)))) (q (q (q (w 0x142f485e501aa 0x6c188847f0416 0x27c41f480b281ab 0x11fc10580050c3e) (w 0x2f2c4fd8486838f 0x19fc53a41c7838e 0xcf414582b5038e 0x27c20e3c01b0bda)) (q (w 0x1453a861f14fe 0xd04538847f0416 0x3540e38405834e 0x35600d8ccb0036) (w 0xb3c16c8be50809 0x14036801b01aa 0x3852036c47f0416 0x17a42ef80d584a6))) (q (q (w 0x9440c38bf4838f 0x287c1de80d4880b 0x3562f485df0916 0x2fd408c8e310fd1) (w 0x36c04a82b703a2 0x2eac16a8d65025e 0x21843c085ed080a 0x101400d80d50d9e)) (q (w 0x203a06ac5ed00da 0x2524718872f020e 0x102c23b8782820f 0x191409787410f0a) (w 0x4640878095020e 0x75c2698bf5056e 0x100c60f84c503ba 0x11fc105800501aa))))) (q (q (q (q (w 0x10145d5801b05aa 0x392a06ac5ed00da 0x177c52685a307ee 0x24da083c2d50bda) (w 0x1b1443087111b62 0x8bc0fb41198d9e 0x4a43e888391056 0x3914244844b0ce2)) (q (w 0x100c5878c1f09a6 0x41c2a981191536 0x2eac06a842b08fa 0xc442f6847f080a) (w 0x35600d832f00da 0x94c1bf810f0881 0xb542f685e50bbe 0x121c222801b00da))) (q (q (w 0x82c00280d50c3e 0x61c1bf41f788fe 0x17b42ef82510883 0x181c0fb8a1e8c0f) (w 0x35430f806d05aa 0x7de23f820b000a 0x25415b81b510e9 0x7dc3678861025e)) (q (w 0x181c5d580d50bda 0x23cc23b806d05aa 0x37820fbc0d508ee 0x2184405812f036a) (w 0x1cbc5f186cf0ade 0x187c0fb87851026 0x11fc10580050bda 0xb543038bab01aa)))) (q (q (q (w 0x2cdc68f41f780da 0x4b443b80990f9e 0xe645394679825e 0xf241db8559073a) (w 0x19e43908791045e 0x254422585c503ea 0x21843548711126e 0x1b3c36186c50232)) (q (w 0x7dc2158a8101d2 0x82c00280d51756 0xcbc0e0831108fe 0x1b416a86070036) (w 0x46616a8ce081ab 0xf1c1de81c70c35 0xada0e0c4870916 0x36c1d341f79b96))) (q (q (w 0x70436788611aca 0x179403680d50f02 0x192415b41c188fe 0x75c26981bf00a2) (w 0x177c23b81c11882 0xb5410580050bda 0x11fc03680d50f02 0x117c41941c18fd2)) (q (w 0x190433989150eee 0xc0c5cb8e551796 0x75c15b82b3012a 0x100c1de8c1f038e) (w 0x17b42f484870912 0xd4c3c082d50622 0x6c2f281a10346 0x1b40e080d51796))))))))) (q (q (q (q (q (q (q (q (w 0x177c2698cd0838f 0x2d821d3c2d50346 0x19263bb861b80a2 0x1b1443087110b86) (w 0x41c2a981c70d9e 0x7042158bcb08fa 0x1b406a87810622 0x21d2083c01b08fe)) (q (w 0x17b423b827301be 0x68c06a835305aa 0x41c00d806d0342 0x280c1de8a5481bf) (w 0x1c4436184870912 0x17a42ef86410f2a 0x36c71e88108383 0x204c40a8d6515ca))) (q (q (w 0x25c44d98554838f 0x75c15b8a8d012a 0x170c2e284ef138e 0x121c362871105aa) (w 0x71c324847f1296 0x17a424386c50e22 0x68c1a987810bda 0x1b412981c10342)) (q (w 0x41c06a80df1296 0x82c002801b0622 0x186c5e8442b88fe 0x94c0e0842b0c3e) (w 0x1e04188820b000a 0x252c083801b00da 0x70606a847f01be 0x121c24483c7108d)))) (q (q (q (w 0x9bc2aa442b88fe 0x2d8404a8775056a 0x19242e18051025e 0x1b144308711038e) (w 0x252c0e0842b0d9e 0x82c00285ed01be 0xd4c3c082d50622 0x1b40d081a301aa)) (q (w 0x6e083801b08fe 0x3560ad816d0e81 0x35439081570e39 0x6c4d7860701ab) (w 0x82c002806d05aa 0x32d464d401b88fe 0x177c16c806d86f6 0x1b206fc1770bda))) (q (q (w 0x41e0bb85ed0bbe 0x17b42ef887106f9 0x41c1678177193a 0xb5445241c18036) (w 0x17b42ef81c1038f 0x20c20e0c01b02ee 0x155639d88371216 0x181e41b848d1061)) (q (w 0x15c4400848d0ffd 0x88c10089ad0c0e 0xd042f0837d1c8a 0x112c1398875034e) (w 0x17b42ef8277119a 0x82c0028c2502ee 0x41c167847b08fe 0x41e00d81c101be))))) (q (q (q (q (w 0x9de3fc857b1015 0x1786403857b1055 0x154c26082771b62 0x37443a461b8b46) (w 0x287c36287110c36 0xc440e881dd1882 0xb541fa897906fe 0x177c0bb81c1020e)) (q (w 0x82c00285ed0bd2 0x6c23d847908fe 0x154c35f827681bb 0x1da440a831d0b86) (w 0x121c36287110f86 0x1eaa083c47f1296 0xad40d3828f04d6 0xdec3538139049a))) (q (q (w 0xb642ef847b0bda 0x187e2128a4c8383 0x19ce18885c30aa6 0xf5c4198c591079) (w 0x1ddc07381db16be 0x70433987d1100e 0x1b144578711020e 0x17a42ef84870d86)) (q (w 0x252c23d820b000a 0x11e416c847f01ba 0x102c3a841078036 0x1c6430b8a6f0af6) (w 0x2e8c188867304be 0x9ec1d284cd0d4e 0x177c08384031882 0x11ec10580050bda)))) (q (q (q (w 0x11e423f80dd1296 0xdea083c2d90036 0x69c15a832b0272 0xb640838ccd1886) (w 0x41e00d85ed0bbe 0xad40e0c26b034d 0xdec1bc8139049a 0x25620edc5ed0bbe)) (q (w 0x22740b3825f0ae2 0x24f44d6817d1092 0xd4c0fe820506fe 0x9cc0ed831110fe) (w 0x185c2f685e90bbe 0x41c61284870d9e 0x252c23d820b000a 0x6c23c847f01ba))) (q (q (w 0x11ec08382730106 0x15c43b341db8036 0x1ac4339c775074b 0x23346e2825f14b6) (w 0x177c1be813911e2 0x1b3c30b85ed0bca 0x146128273090e 0x11fc06e894b0416)) (q (w 0x6c23c824d08f6 0x1d9c5ae87fe8cf3 0x15c447888cd14b6 0x1a264d6867f913a) (w 0x177c33c8205127a 0x121c36786170bd2 0x76c16781a7049a 0x309406e894b04e6)))))) (q (q (q (q (q (w 0x41c23f820b000a 0x19e600d847908f6 0x299413781350615 0xb3c0d38679065a) (w 0x1794083827303b6 0x41e00d847b0bda 0x1dba0edc04b0e5d 0x59c0f488330d62)) (q (w 0x8340ed8d0f0cf3 0xadc15a81a904be 0x193409c817d0446 0x17942ef837b0d4e) (w 0xb6423c85ed0bd2 0x1c662f28a2e8d4b 0x76c3bcc22f0421 0xbea0edc80f0e5e))) (q (q (w 0x39dc0b3c1670cf2 0xad40d4825f03b6 0xdfc09c817d056e 0x1c640d381fd040a) (w 0xb642ef84790bda 0x2c0c47a46798622 0xdfc111820d1a1e 0x6a42d18139098a)) (q (w 0x177c6eb829918fa 0x252c2f685e90bca 0x6c23c847f01ba 0x97c0b347ab85b2) (w 0x4e40be82b503b6 0x8140d4837f1cee 0x1eac0d38b1503fa 0x185c35283110cf2)))) (q (q (q (w 0x17b424386cf11ae 0x41c23f80dd1296 0x6c23c82d90bbe 0x12c72288e882cf) (w 0x1a9c326817d0446 0x1c442e1831106f6 0x1b2436288d71292 0x13140df85530d9e)) (q (w 0x100c620827b149a 0x142f685df02ce 0x3744a5847b0416 0x6c083847908fe) (w 0x267c68a416785b2 0x6fe2f68139026a 0x4d40be899f04b1 0x59c665837b0d4e))) (q (q (w 0x17b42ef820b05b2 0x1ac20b3c1070036 0x12c15a871f04be 0xdec326813902fa) (w 0x29ba0edc5ed0bbe 0x38b436786170a7a 0x235c2f281db0622 0x233447886cf0c2e)) (q (w 0x76e23c847b14b6 0xb3c38582a91921 0x17a42f2887503b6 0x59c215847b04e6) (w 0x6c23c80dd1296 0x11fc1058005020e 0x11ec0b382730106 0x9bc60040838036))))) (q (q (q (q (w 0x4e40df82b7056a 0x177c1d3811917ea 0xa8c16a81a30bda 0x68c0d083f506a6) (w 0x6c23d80dd0106 0xd4c14c861e8107 0x37c1bd837f03fa 0x142f685df05b2)) (q (w 0x52423d847f0416 0x69a06ec01b0106 0x17b42ef80df996a 0xdfc0fe888c820f) (w 0x177c041814906f6 0x7f408382730bda 0x17b42ef837b06fe 0x11ec06e80830292))) (q (q (w 0x112c3ad41078036 0x59e094816d0e9a 0x15c43ac816d0e75 0x69c52f8045808a) (w 0x11fc10580050bbe 0x1a2413941bf88f6 0xef424186cf0c2e 0x8144a58535127a)) (q (w 0x17a42ef81a70682 0x82c0028c2508f2 0x76e0df847b08fe 0xf1c151c9cf1001) (w 0x19fc33e889f0906 0x11fc4a58875135a 0x69c1a0820504e6 0xb3c0df837303b6)))) (q (q (q (w 0x1406e8c25020e 0x11ec23c847f0416 0x283206ec0830036 0x69c52f860501ea) (w 0x41e0a4837b059e 0x374083832f0c79 0x142f685e50bbe 0x20c00d847f0416)) (q (w 0x1b14388861a81bb 0x39146208483008a 0x59c12981d103ba 0xfd44bc837f0622) (w 0x20c0a480dd05aa 0x177c00d847908f6 0x82c00285ed0bd2 0x375c58a401b88fe))) (q (q (w 0xcc00d87d28107 0xce21285a68037 0x6ba06ec9b11cad 0x24408d41078386) (w 0x1f8c51687da8237 0x59e2f485710af6 0xc820dfca2f034d 0x76e3c8887514c2)) (q (w 0x9343b683410d4d 0x2432190c3570a22 0x268c190878d07c2 0x76c2fe81bf0bde) (w 0xf1c2b883570b66 0xc8624583e90af6 0x20d4266851114f5 0xc841398739032a))))))) (q (q (q (q (q (q (w 0xfa42bb83c9078e 0xad2190c48b077a 0x2dc19043738166 0x16cc0ed432188ba) (w 0xe9e1f4857104e6 0xc8605b832105b2 0x1b3c4308e570f01 0xdda190c32107c3)) (q (w 0x186e0c3853d8496 0x187e2ff81871539 0x1e0231ec1870e01 0xc86190864d82ae) (w 0xc8619083e1090d 0xf861ab85fd15dd 0xc8233cc5ff14ed 0x26ec41c43218c9a))) (q (q (w 0x20f44158cab0a22 0x23342bb857b0bfa 0x19360ab83e906ae 0x372190c3210fed) (w 0x3763f481570896 0x2e8435346898642 0xbfc12f83110566 0x22dc33281e90752)) (q (w 0x2c7c320864509b6 0x20ac00e89d101e2 0x1a243e88815107a 0x15ec22b85fd05b2) (w 0x55c19083570aee 0x6c1d3401d813a 0xf24495432186d2 0x187c5308bab0e66)))) (q (q (q (w 0xde458983530b66 0x6c1ab825309a6 0x6840d1857b06d2 0x37e21d3c5fd05aa) (w 0x25a222bcbab1c8a 0xe9c22b8251080a 0x68c1ab83210bfa 0x3302190c2d50342)) (q (w 0x2dc19043a7845e 0x16f400e809d02ae 0xc861b4801b0816 0x4a426d83a7101d) (w 0x372344c5bd0896 0x2baa06ec40b0642 0x20d2190c5f7068a 0x1a9620581571376))) (q (q (w 0x15dc16c80cb188e 0xda400d840b003a 0x9cc2d481da8e03 0x55c05b87010f57) (w 0x102c00e857107d2 0xea200ec3690036 0x20cc320825f116e 0x6d458f89d10566)) (q (w 0x20f441588150bfa 0xd5c3e8864d119a 0xfa40ab83690036 0x15ec2bb809d0816) (w 0x26ec412464d85aa 0x32c3528d2d09a2 0x15ec2bb840b02ae 0xda400d87ab0bee))))) (q (q (q (q (w 0x15c41f48157016e 0x37400e864d05aa 0xd5c1378372803b 0x298435240cb85b2) (w 0xda400d80cb032a 0x742bb83e9016e 0xef453d873881bb 0x14449583c9099a)) (q (w 0x178c2da81950d4a 0x15dc1f4815701ba 0x16d40ed40dd803a 0xda400d80dd04e6) (w 0x15c41f48157016e 0x17f46d6401d803a 0x80409f819281bb 0x17dc1bd83790496))) (q (q (w 0x17dc0d28630827f 0x298466b8ad883b7 0x17fc55646318b6a 0xcc41ab8b228c9b) (w 0x76c62180e48d4b 0x1c0619885af090a 0x266a3d5c51507a9 0x94c22b47b199ea)) (q (w 0xd043b347bd84a2 0x1f04126800b06f2 0x1f6e2ff81a7100e 0x111409588530855) (w 0x28fa424c43b01b6 0x32741bc48538bfa 0xf1c4348c790446 0x1ffc400805109e2)))) (q (q (q (w 0x223623f88070f82 0x31342cb82b1097d 0x22962d985510a92 0x28fa424c8490885) (w 0x146c4468401114a 0x6c1ab820b1956 0x28fa452c5b306d2 0x16cc5e148e98b66)) (q (w 0x16cc16c8a3e9203 0x111446d8488921b 0x24f6221843b01b6 0x31324a8c01d0fcd) (w 0x1114095879516b2 0x2544c2843b01b6 0xda400d85b30802 0x21a24a8c15712a2))) (q (q (w 0x11c1e68959845e 0xde4128819292cb 0x6840d1835306f6 0x25c62d8864c92d3) (w 0x2d7c59387ff1002 0x19043ca89150d86 0x1f04078844b1bb6 0x2dfa4bcc7f9100e)) (q (w 0x2744441498585b2 0x121c3678861024e 0x100c22b81871296 0x100426a8095183e) (w 0x266c13581a71346 0x143c23f820b05b2 0xd5c1b4801b163e 0x262e2258d589107)))))) (q (q (q (q (q (w 0x25444bc8883147d 0x6c2f78157003a 0x1d92441c35706d2 0x16c3df87f70052) (w 0x252c0c98403090e 0x268c1bc834107f2 0x2dc23f81bf049a 0xb641ab85ef02ae)) (q (w 0xfe42cb84be8053 0x10042a882b10a92 0xd5c2f780290a36 0x2a6c5f1872e8053) (w 0x2f8a0dfc7950d86 0x28cc074812917a6 0x1b0c4fe889c81d3 0x252c3208795116e))) (q (q (w 0x24dc40a489d88fe 0x220c0148a3e926f 0x744a889790416 0xd5c1b4801b02ae) (w 0x2eac42a80e88053 0x220e19e81a690ab 0x358c1118c9d06ed 0x2540d48855030e)) (q (w 0x26c61ab82b50566 0xa230dc3410c35 0x165c25d402990a6 0x26ce2f1854f07f2) (w 0x10044dbc2b10985 0xbaa4d9c5e31366 0x2dc4d8889d00a2 0x227409749b182ae)))) (q (q (q (w 0x2154648861f00a2 0x2dc1ab80950562 0x14c41bc49bb82ae 0x14c62f185db049a) (w 0x26cc4d889bb0801 0x55c00e895112f2 0x178c1ab83690036 0x22724d8c0290b62)) (q (w 0x92c028812f0c7a 0x55c05b8855034e 0x7420089788c7b 0x2541b4801b02ae) (w 0x26c416782d90c7a 0x254401485db0b62 0x2acc3df489d86ae 0xd044a584870fd2))) (q (q (w 0x2614126840306f2 0x9ac2a381a7149a 0x11fc10582d91336 0x176c1ab815712a2) (w 0x18f24d8c89d0052 0x266c135863d810e 0x744a889790416 0xd5c1b4801b02ae)) (q (w 0x227401485b10bb6 0xb3c31e489d9362 0x176c2d889b1113a 0x744a889790052) (w 0xd5c1b4801b02ae 0x94c26981e28053 0x841fc840308ae 0x6c04a85510562))))) (q (q (q (q (w 0x3042010c2d506d2 0xfe4201845704a6 0x25401085e30b62 0x17f44b484050802) (w 0xda400d835708fe 0x11044b4402185aa 0x8451f41e384a2 0x78c04388548883)) (q (w 0xb5401084410bb6 0xd5c23f89790052 0x55c05b83690036 0x387a010c951003a) (w 0x122c24381290d12 0x1f4407888148053 0x1106441837a8253 0x123231ec61b030e))) (q (q (w 0x61c5a8448d845e 0x1f1c2b787ce8d13 0x1cbc078872690ab 0x220e097812b008e) (w 0xe5a44ec1a30e15 0xb6466b4397859e 0x9bc2da8357056a 0x864dc802092a3)) (q (w 0x25a635382231ac5 0x133435f8b130532 0x1fc24bcc2d906ae 0x262e3fb87e91316) (w 0x9640c9833d18dd 0x26c60d2835714c6 0x840ab89791315 0x6c55385b70352)))) (q (q (q (w 0xd5c4cd820906d2 0x18d24bcc2d90416 0x1efc3f781e900a2 0x18d604a82090352) (w 0x26ee22e80e116cd 0x1fdc3f887ef0eca 0x25e431a49c78f7e 0x261231ac09502ae)) (q (w 0x19361ab8aa70c9a 0x95c5d581bf025d 0x19342db8cf9130a 0x100c04a83690036) (w 0x61c4e341bf949a 0x11fc10586bf1362 0x2392326c3e105b2 0x1b0c107848b0792))) (q (q (w 0x4bc32287950cca 0x19344c282571756 0x29341118403037e 0x9d4145828f0d4e) (w 0x2dc1ab86350562 0x6fe04a802102ae 0x20ea31ac689034d 0x105c326c8430aea)) (q (w 0x209a421c0b708fe 0x34ba413c56d0ade 0x20c20dfc1bf0042 0xc8c41e48e5926a) (w 0x15b41e388348647 0x15b439d49798916 0x4bc02389858e72 0x2c4a4d8c6cf10c2)))))))) (q (q (q (q (q (w 0x271e16c8357196e 0x2b724e7c3c90e71 0x6c61749db8416 0x6fc00e89f186d2) (w 0x27ee2b68834837f 0xe0a4fec0510421 0x27fe2438bcf13f6 0x20da503c0511761)) (q (w 0x20fc39d883112ca 0x7a44194a0b8f9e 0x105c4bc4a1f8fa2 0x2540ab87f51aae) (w 0x20ec2ba882892f3 0x17fc0108978945b 0xffa0dfc1bf0bfa 0x6fc20049798806))) (q (q (w 0xda400d801d0fce 0xda400d8400837f 0x28b64138a2c9467 0x142a166c1a30599) (w 0xef45bc85390a1e 0x4bc3ca86c30916 0x74a285c5ff02ae 0x82c5d5850b012a)) (q (w 0x94c0f182cd0342 0x2c540eb847f016e 0x6fc0d182d506ae 0x28b2285c5ff0042) (w 0x2c54166850b1802 0xb5401083570346 0x17f4516450b837e 0x6fc16a82cd0a16)))) (q (q (q (w 0x1932285c3570042 0x68c58a81d7183e 0x100c1ab82d5059a 0x11fc0df850b082e) (w 0x4ba0dfc021016e 0x121c3678861010e 0x201441f844b00a2 0x348c57b850b9026)) (q (w 0x6fc53085bb0042 0xda400d8157003a 0x20444e78be08c9b 0x1b0c354856d105e) (w 0x9b24e7cbab01d2 0x9b61ab82d9199a 0x28b252ac5ff1719 0x82c0df864d04da))) (q (q (w 0xf1c6fc464d8042 0x29c64008a5f80a2 0x17f46218cf506a1 0x251c25c8b1294e7) (w 0x17f416c83570bde 0x252c6ab848694eb 0x82431e8a750b76 0x11fc04a845714e6)) (q (w 0x17f41b4801b06ae 0x2c144004a7785b2 0x29d462a82230e5a 0xadc2628a7306a2) (w 0xd5c4e382b51a2a 0x6c53b85fd05b2 0x33d456b4a7786d2 0x23dc0d34a799886))))) (q (q (q (w 0x29f64a38a7b94f2 0x252c2b68d591069 0x18f453e85bb0a16 0xda400d835708fe) (w 0xc2c50789fe8c7b 0x324419686890bc6 0xb3c15682ab034e 0xd5c04a84570c7a)) (q (w 0x19340ab801d14ee 0xde231ec021037e 0x1b3c19788d71b6a 0x3914531848b0326) (w 0x283e23f820b1756 0xad415b81a914f2 0x273c2854a7d86ae 0x4b406d830d0b76))) (w 0x391424586cf10c2 0xda400d83571756 0x9cf865a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,123160269013145),(5,37782510797047329315872797),(6,6125540256393235927987932551790632),(7,100957333674372041076719688),(9,37782879876034095910985742),(13,1004403328727646255),(14,477900169350012179683788185625),(16,5111768917316736658007214266769433),(19,309514329630138465305336471574),(20,58491143576038367689573320933884944416),(21,18943669410322057190275958781503733807),(22,826975986097646090927729082438),(24,534847527736942044418615222422),(25,77380439978843247752970392),(26,703177750965524787600633831443),(27,14967037982),(30,9445854494553160745144),(31,8117288054694580748432),(34,9150548914452743069729),(43,9664847919),(47,50183549615641394959219465843080814606),(50,23386702588924905262691016230517770023536526827670),(51,114910240563337),(53,1884342),(54,633883637795502609316812415133),(58,72845455256526777952116878),(61,1085473625216540847),(62,170161123746613011926532778396934891323409),(65,73147022700715671203274918),(66,127242468005662085500534803),(67,14899929111),(69,37783101309056312685330464),(71,8929061899622941925525),(79,6715326495140123959319),(80,98967926177959),(83,34155733482316980600168477),(93,8782503735888453515113983645982734),(97,3854113441943198440878195169558559),(98,1585388571379499040),(101,616567589703736726714517274776),(102,53175245589569466539628170707590184974),(103,6973684499365963677840),(106,711652313672720417),(110,626472924476799973565153083544),(111,633883637795502611516372541597),(114,1139516821214814386),(116,871585959134110364018242494496),(118,86447346399158855776198688),(121,16376389746),(131,10847144912193310744582),(134,126456319918135),(138,77380144655278989221503121),(139,1153058406153494633),(140,5192920855577381030198909320175785),(141,56826155070416369027842188),(142,41875144472763757057525538908229812372),(147,5801308944722386652871190804553760),(148,9298140900131283918875),(159,344407298242660030938825924147937230962840),(177,85768416796697),(179,8228112648619571208256),(184,9445854495652739219637),(185,7084252339176946802719),(202,16242229462),(207,222104838832168),(213,1982678),(214,1753270),(223,5111645121197187935654123298611225),(224,1094475326778867880),(227,77380144655278989154525344),(230,8782753831213441164876163991199758),(231,36271648864101102483046444),(233,73148498444745167527592086),(234,1080963428250927248),(237,76473782579687914745634989),(241,348491018952645864940469848928381354311825),(243,138552827887740),(251,348491019459827438268807662485199654379670),(260,1121502422369714342),(275,136903627317398),(287,1982551),(295,4543616315732389673539115950669871),(298,14967070750),(301,1080969475564880016),(302,77380550735878781025435864),(310,616566985831122729758635704488),(313,16644980950),(315,126458468679770),(317,9298122867041077305433),(320,114859759342597481028821024),(322,8966085998208613785753),(335,8228090130622240235674),(336,15503974566),(337,136355549724784),(339,7010591510957521100953),(352,1058468520529338522),(354,1753143),(356,5756032705081943482384),(358,73148535338233315013877929),(368,343044506408246759654765398597418505994271),(370,126454441386014),(373,47524322875165791460320789022583808014),(374,133053389922362),(376,5192910935131994583077511188709528),(379,708147646965437005387540979738),(380,86742825904327642453377050),(386,75869024256231153060970662),(387,7010609527556329087130),(399,534855083744680076031412084872),(400,9334921800491069579409),(401,9298248970028995846237),(402,1842040971433844776),(409,104576326562183575138156550),(410,139100906021032),(419,76472675473257231524511897),(423,1135012671898730652),(424,77380439803182519239966893),(437,1053921483749416976),(441,64684541940893619173179544),(443,869298094524989600),(448,1080963972637270070),(449,9298275991627162722397),(450,220457719136328),(452,1504258906229702670),(453,138542827675707),(455,138554706460793),(459,76171551102239317522047154),(465,36271648864101102147436584),(466,117658214146076),(467,309519165923789311318331490321),(468,94904624852840169098043423),(469,136355146186839),(470,37480722275694266527842348),(471,37782510941182860168790047),(474,1504261105521393734),(488,2031830),(490,9445804951658120569015),(494,282276323961615250046836957202),(495,15436791990),(496,1121502422705299616),(497,77378373754327217544077465),(498,139104932847730),(503,136351925583930),(506,8228117154968917844127),(514,9187347847900386533521),(518,1117015863091470423),(519,8228117154419027738777),(524,711654512695975969),(531,633900261816965557705461989528),(533,106394622792095407274688544),(536,133055269535772),(538,131956361527402),(540,5192923331760834880097025323802780),(543,76171551016686865574215773),(544,633883637795502611516372549789),(554,9334921798841735151784),(555,4868169537453723652733766253928470),(557,5132066191269021011361671398457513),(559,12765628837499559469085),(578,139104932995265),(582,20771479611373011405674195255560503313),(590,1491059),(596,1008926170479853643),(619,77380403125894093647249576),(621,9298212975316300472413),(623,13355929156955450859567),(624,32342160285460896812359702),(628,9150639005139001606187),(638,13429788193594314203180),(639,77378373754335464955158688),(640,137455128633517),(645,343045836427410013702294535379461108662303),(646,1135044561158889644),(655,13577366650333239771216),(660,9445872513348709834933),(661,141304157528241),(662,130307833077937),(664,75868987556402737890918573),(670,7121289990348513476753),(673,1562817797959811164),(682,337599989571884915001019311941549522649120),(685,864774697848676383),(704,14352107383980324208694),(707,708166385832406592823859871770),(708,15436529779),(712,1020099166546597742856454406176),(720,1121530463808970968),(736,10603585551),(744,1139547611231781084),(748,981870484633411611),(752,138553901891708),(757,139104396099819),(769,213856219643910),(770,702645114417979425),(771,337599989571837871767520620225228551094304),(772,213308745809960),(773,222652312666118),(774,224851335921670),(775,224853617901608),(776,1878104952422088730),(777,3023169),(778,166581380890638),(779,3547451),(780,1491065),(781,869295894763380881),(782,133051511152670),(783,8892199942722040340625),(784,1085473625149415596),(785,42540427928838439937119910039152631980),(786,3350797),(787,3481873),(788,1004408831118352529),(789,3547409),(790,216057524879400),(791,3350805),(792,41875712506518260675285322597643174056),(793,3449113),(794,77378373754331615590588561),(796,3416349),(797,1360112928808026143),(798,23386836405642439922217195239151627360699062411289),(799,3023135),(803,1292559484488826894),(804,708177870553815886262413033503),(805,218256548134952),(806,343044672764637182101617704320608957095961),(807,216059672625224),(808,14905509706191610757174),(809,3187043),(810,9445872513350522044600),(811,3186983),(814,3186987),(815,3350827),(816,1445681871819456550),(818,3481903),(820,34155991687194967395319822),(821,3350833),(822,34456378341592113233592338),(824,9298140884736309698590),(825,136353804419100),(826,12013764757),(827,3383611),(828,8892199942722308800657),(831,6369300612288459219013869958823983),(832,77378373754336014710988969),(833,3350845),(834,26296350451642499535708185),(836,9445602264932588691601),(837,2031798),(839,3547457),(840,3187015),(841,8855419025867768832081),(842,37783211944479808718872593),(843,3285357),(844,3318087),(845,222656742391880),(846,224306009833544),(847,619035913110468662295442735260),(848,179775788908616),(849,436897544447148049),(850,1139544309341053111),(851,9187347847901661814960),(852,3383631),(853,3481935),(854,8523265060698026549423),(856,11585118278274758623261),(857,4868238866329340970683740094455835),(858,32342160285446053338259470),(859,2842945),(860,2842911),(861,3514715),(863,9445854496203099398328),(864,11806208973589243494429),(869,4169450606599229636640),(870,309517351944471313702795296782),(872,34156102417190208386867217),(876,114852565094406983399596124),(877,139101174456498),(878,3416427),(879,2974049),(883,2730433392477196206094),(885,9445858998152788164798),(887,1914056233065988134),(888,8781505966930541256846),(889,4612172466017123393565),(890,137455261884467),(892,3416435),(894,36272091640008665385730100),(895,32342344752886790433775630),(896,76473487400230596342374568),(897,12765709907790410276893),(898,1914091971287842864),(899,3449209),(900,1139540462862344379),(901,9298285049412207411378),(902,5192913417963174971928579718742064),(904,3416445),(905,148570638214948524917793144846),(908,1121529912844804277),(909,94905289007684416478355482),(913,77378373754336014106886289),(914,5192893617573114441517752913297552),(933,9298163401634934923350),(956,11142342353119535570958),(970,3383583),(973,8264925050529462878257),(974,10551803340134145040398),(981,9445791438660215201975),(984,38219219854343575118113838353523998865),(987,9298167906338033598497),(990,32071215803282431206867387668578426902),(1005,188590803509837180646495199191667579321159172864868383),(1008,601708379337914165736578056360),(1021,118761685704857),(1043,16242229369),(1056,2629919),(1057,9150675058120108744729),(1058,136903627563161),(1059,9150666047626010296409),(1060,41543405500138648962838758179461128214),(1061,1292568830941724704),(1062,8264979067335235330075),(1063,3383599),(1064,12986944725439260139551),(1065,1157563659478524097),(1066,136354878406714),(1067,2892091),(1068,8855473062466563088465),(1069,855784544581132339),(1070,136355549921511),(1071,9445602264933125718176),(1072,3547423),(1073,46849454592792328503812110),(1074,8633945489401927565418),(1075,23021081822384697206137886634634061775296170082336),(1076,309519165923712734181814820878),(1077,11806425149669892284448),(1078,8855419025868775497821),(1079,138555110088927),(1080,1085473625149415592),(1081,15436791929),(1082,16644882646),(1083,10551947470165694996494),(1084,86441775180659589822799886),(1085,5801348568476083368658189708288032),(1086,16644751542),(1087,133605629599925),(1088,11142315338119512449038),(1089,708167595791243854139286085654),(1090,827013466340099231908608032815),(1091,968374535870169230),(1092,1135044561695826105),(1093,1364608281359892494),(1094,1569464024559059211842615087836634984808317598609147428895),(1095,19647258443766438262210586),(1096,1013416029701980302),(1097,9445854489604284416153),(1098,9150639005135377129515),(1099,139101174472872),(1100,19647258394216945615552526),(1101,37782916796570231252451357),(1102,9298285049412207394985),(1103,3514721),(1104,2892097),(1105,1445708812874547232),(1106,12857049291433227864511810620439407519851134427488549203083295),(1107,3514703),(1108,2951812344557387202574),(1109,1292586425543950368),(1110,4169297444074959347729),(1111,3383643),(1112,2892123),(1113,86322065391674),(1114,27808651491857247890653210),(1115,3416379),(1116,2580767),(1117,2031671),(1118,9445872482559498379409),(1119,9298010295745849467036),(1120,5192920838652308857113610638590108),(1121,16980517099),(1122,76473782453560183721664672),(1123,8781690615065556156591),(1124,1094497317682512040),(1125,1414228693312036890),(1126,138555109851260),(1127,117660630564928),(1128,7896044218846057586715),(1129,9445858996502916423855),(1130,7121267458605139001480),(1131,3547439),(1132,77378373754336014106992800),(1133,874055188866024391527752744974),(1134,9335137974922652352681),(1135,8523251546600273993878),(1136,3514655),(1137,29319808793381737081315342),(1138,6369300612288459074867893543829551),(1139,136354475982944),(1140,138555110088923),(1141,106114953126063),(1142,213310893555784),(1143,633901771793504321392531013792),(1144,136353804664890),(1145,136353804435486),(1146,8855491099955487432747),(1147,1126006022265520301),(1148,77380440028378443594170535),(1149,1589797059895312398),(1150,1589797059895279630),(1151,614074480291981746801442291743),(1152,9298276039462563029170),(1153,139104395731064),(1154,136352328237120),(1155,136354475720800),(1156,1085473625686343855),(1157,2535581007247682056356711945732113),(1158,9298253508268541812919),(1159,9335124480068836401342),(1160,309514329630174494103362068497),(1161,32340979549720044529565710),(1162,3416411),(1163,8855148803289835233310),(1164,2744607),(1165,2951794321361710825486),(1166,9187528005075795230806),(1167,8782877617357913024862267493269518),(1168,132506654728361),(1169,77380144655278989490192557),(1170,1121520015226888345),(1171,77380144655278989490102432),(1172,77380587593311190034784416),(1173,3579060207449847095310),(1174,127558852468911),(1175,127005875363982),(1176,1134992872366907451),(1177,94905289007684416478371869),(1178,6369300612286688061334925932847151),(1179,708177872841491411418101317646),(1180,8265123215508995563547),(1181,14508844000472858901004302),(1182,41543040372199034939692307124578418702),(1183,138005152481459),(1184,8781519474430888452238),(1185,8855274904080005603375),(1186,8486340030308973068315),(1187,1126006022265561269),(1188,3481969),(1189,1135030266030686301),(1190,1126030764498460845),(1191,711652310518341665),(1192,9298253493974487982230),(1193,75564985024913521260249265),(1194,633901471333153051284107296940),(1195,67103315944334965215543449),(1196,309519165923712734181747466254),(1197,9298010295746184970396),(1198,19647258443769736931311642),(1199,101716906614956),(1200,9445858996502916423839),(1201,15571149023),(1202,309519165923789295375412879377),(1203,32340979549718945017839630),(1204,41376136344333052510209229656653291542),(1205,348491019297446828202548246141532879790236),(1206,5192920853159529390969101281992860),(1207,5132066193687130905007961681592489),(1208,8966203116540554387646),(1209,3121467),(1210,137454927306861),(1211,9150422813660022513722),(1212,122060220317785),(1213,8781505959233557094542),(1214,1116976276310319127),(1215,77380587633871626241056955),(1216,1080943079768596527),(1217,14020088508102268911676),(1218,136355683368976),(1219,13577366650333239574576),(1220,77380440032886443281416344),(1221,623994323392225827441531412502),(1222,9445854480806110961833),(1223,995415377369866427),(1224,1121520017173307542),(1225,136904298971351),(1226,702645111263338527),(1227,1153058410180575337),(1228,9224466516030382334106),(1229,69520245219352135872135336),(1230,72241804093543345127047342),(1231,1004408832326475930),(1232,1076466426364403866),(1233,1076466426163077280),(1234,1139548159779520731),(1235,8043744272225300602907),(1236,12987016787981636993041),(1237,1153058410180837545),(1238,133606502392039),(1239,711654513232846881),(1240,874060630065167256950048808982),(1241,75869282753868406013485239),(1242,10551929440923711389721),(1243,1071983717189574807),(1244,16308986039),(1245,309519165923789295375412879389),(1246,130857387352239),(1247,4612208486017445355549),(1248,9298280541963685781712),(1249,136349643104280),(1250,11806479192865420607517),(1251,633901471628318969759840788630),(1252,4169401060405654667278),(1253,13356005721448725102666),(1254,77380440019383342121746608),(1255,849340353451739398851689409630461601984686476015623131526292251607071),(1256,10551947470165694996502),(1257,77378373754336014710841497),(1258,38219645705694720951104150744676425754),(1259,12765628834750780399645),(1260,999917878961954969),(1261,1121528814004133935),(1262,86749282976375511053959200),(1263,29319698112917294823981070),(1264,7010591510958326554793),(1265,10551803340134145040406),(1266,9445858996502916456631),(1267,9445827471305524863159),(1268,5756068777307792465944),(1269,62870636630567371377090700),(1270,12765709902292852490266),(1271,1562802403186245664),(1272,7121267453653578072111),(1273,67102393467516392284758158),(1274,3579064711052293357600),(1275,29319698112917294823981078),(1276,1657386792527921249),(1277,133057014079600),(1278,1360113478899384351),(1279,7140032177227517942076344852217888),(1280,126455716888743),(1281,9298275989428407902297),(1282,77378373754335464955027609),(1283,34155733468821026131673119),(1284,1139541562508189883),(1285,41875712499088503491002428818951888927),(1286,1126006022332702874),(1287,1569455040799347737969199193225627114829159559087564046368),(1288,9335178530961349116092),(1289,9445602264931715489841),(1290,77379849507373809331937440),(1291,77379554359468630784540825),(1292,14899929177),(1293,1589788262728417294),(1294,13577312604388260847663),(1295,9298212957725321977899),(1296,41875753083717473129524173286927646894),(1297,1562802403186180128),(1298,10551929453568162258970),(1299,7010587004059560231062),(1300,869295345343209638),(1301,9445854492903893303465),(1302,16644980966),(1303,1126036812349235381),(1304,37783212016548400826384464),(1305,7932969247038570766383),(1306,117657408839696),(1307,131957033582759),(1308,940911810296795772580843454524),(1309,12765561280205473407007),(1310,1117015867790123191),(1311,138555244347635),(1312,1418702609883824188),(1313,9335178533710866383036),(1314,1121528814205984976),(1315,8781519478279716069545),(1316,1288047087694594065),(1317,2951794321361710825489),(1318,1121530462130938039),(1319,136353804320784),(1320,1753209),(1321,1292583676697788442),(1322,1085473625619234989),(1323,940939013525403965817992208413),(1324,1292568831210225696),(1325,136354073329754),(1326,122060287959063),(1327,34155733468806181718056982),(1328,9224457531373464854711),(1329,5192891128091365998974315441422480),(1330,1085473625619144864),(1331,4612203982417885093917),(1332,34155991687204313848217632),(1333,12765709898993713274909),(1334,77378373754336014643732633),(1335,777492239024432028772729323570),(1336,4868308172532913184452136126373910),(1337,75262753556496865658470545),(1338,41875753086193051013677638462997979303),(1339,12656163645206074817602834603674553754833627682108720799809567),(1340,633883637684822153122167455889),(1341,5192915886892041026120319774294161),(1342,191583867285072544283184428801291520438049713179451424),(1345,16309379303),(1346,126039741161334520614191164),(1347,139101174456474),(1348,29319845686869884500394006),(1349,15973802089),(1350,8965973406568729206950),(1351,1094477526137757862),(1352,65288783471745004876275848),(1353,13577862111163839021104),(1354,27808651527870649867649046),(1355,36272091640008663774887976),(1356,12987070831176628568093),(1358,77380144655278989221560465),(1359,963870386016215063),(1361,9445872510051651666110),(1362,5071191717802530696739112820801711),(1363,9445858994854253281470),(1365,12987070831177098764368),(1367,9187347847900856320153),(1368,9445872507302671253677),(1370,11806479192865622130720),(1371,11806479192865622065184),(1372,76473745650164369345388712),(1373,9445872505652396908717),(1374,1139547609687875765),(1375,626473226671208251843551854765),(1377,9445854495651665469621),(1380,9445854489604351516841),(1384,10551785325185745502233),(1385,13577366650333239771233),(1386,77380587633871627650302125),(1387,9445602263284059603117),(1388,73450729886136926427529384),(1389,633901773859778381417291382961),(1390,1121528814004191399),(1392,34156139337730741036646417),(1394,14020088512500852293692),(1395,1842034374364004401),(1400,130857387212905),(1402,9445602263833278406813),(1403,1982585),(1406,1661881594719895584),(1407,12987052816778589241376),(1409,4169432588352093552672),(1410,34155991763778151360233489),(1411,10551929440923711381518),(1412,855785096552431667),(1414,227808473021290068920909422617),(1415,1121523315305357481),(1417,77380550735878780488188084),(1418,73147022687203772742402214),(1420,67102393575606632236392590),(1423,9445827469656861687998),(1424,1657386792259428400),(1425,1094479175673667767),(1426,136355549880497),(1427,1585329197751697440),(1430,17248739478),(1431,309514329630138468605683433504),(1435,1824007878944710662),(1436,9335137999664952508592),(1437,11806208973589042167833),(1438,1819489987075645487),(1439,1126021967331680415),(1440,1126004372998103194),(1443,8892402604704668164238),(1444,29319845736440270149992480),(1449,77378373754333815486283933),(1450,5192893616968061177342287737397388),(1451,77378373754333815150731409),(1453,11142342353119804006414),(1454,94905289007702009469853725),(1455,1558304301117038618),(1456,10551947455322220896270),(1457,9445858996502916456623),(1459,309519165923766777377276010522),(1461,86446239585456102966550542),(1462,137455262449846),(1463,137455397134517),(1464,18438037404183536125165574),(1466,8523251547150365352086),(1467,130857387344046),(1469,11806208973588706598929),(1471,77380440032895240448180392),(1472,133605361139894),(1473,9445872505652531151023),(1474,1139543212648284350),(1476,309519165923789295375412863002),(1479,616566985941803192001534238888),(1480,16779190507),(1481,8855139785649448001595),(1485,96718677547955175890878481),(1487,8782753831213441218925957663285290),(1489,348491019074340321353380260382490097868956),(1490,42540164220360580322198694889474228368),(1492,139105000169715),(1493,86871082655759),(1494,1657386792259026961),(1495,3579064711052293046286),(1496,4169401058205691543566),(1497,8855274911783164182555),(1498,12987070831177165439005),(1499,119861130215514),(1502,15973834939),(1503,7010609527556127752346),(1504,77380587624863328481271981),(1506,1085471975613522086),(1507,9335101944476365955244),(1510,15772115119),(1511,1585329197751664672),(1512,9150287705671201398812),(1513,9150566928848098377817),(1514,122060220588191),(1515,14429905055),(1516,8264979100320718872634),(1517,14429708342),(1518,227054520451086),(1520,1504261105521393678),(1523,122060489056410),(1524,1135026963334570077),(1525,8929278042715825545322),(1526,1139547611231781052),(1527,77378373754335464955224224),(1528,869298644482097320),(1530,9187347847900856393888),(1531,8633787863964255625246),(1533,36574175493945280184918033),(1534,16376553707),(1535,77380440032895240448180391),(1536,5192920855579189036321753791889575),(1538,8744797145060078903469),(1540,1139516821147680944),(1542,1121502422637977753),(1543,67405621298821952274096294),(1544,76171514199768713148104873),(1546,999920078253678746),(1547,77380587633871626240958621),(1549,136345415245849),(1550,5192910949640875495039169774067880),(1551,1121523865061171383),(1552,15101321246),(1553,103915929870504),(1554,1117015867252736089),(1555,77378373754333265394999456),(1556,77378373754333265327890592),(1557,1135035757280059467),(1558,9039760381214232846502),(1559,14899396694),(1560,123708011454494),(1561,64684541940893618367873176),(1562,8634085116382599127127),(1563,1139516820946280621),(1564,130304812941480),(1565,5192910949639104422957210400055469),(1566,74961665957351763972653145),(1567,65288783417701809146462352),(1568,77379812753510445037584473),(1569,842273747646120104),(1570,9445858992654625783983),(1571,16980582643),(1575,1058452027854921882),(1576,100615985487958),(1577,16040779926),(1579,16712081639),(1583,1932061834408574990),(1584,126456320155706),(1585,126458200014906),(1586,1085473625820487822),(1588,1932097572630626336),(1591,9445602263833748349104),(1592,633883637795520631962732953768),(1593,869296445190406312),(1594,824257699600760999),(1595,71938096854076145192525996),(1597,133053592060083),(1598,7010614029506554798230),(1599,633900262407324405263133704367),(1600,15089576277628300705802),(1601,633900564749477784462659281063),(1602,1139516821281865896),(1603,1126033509787689111),(1604,9298285036216658911388),(1605,8265118726757004017815),(1606,5192913426427722037340252887441558),(1607,12282224726),(1608,9150666055327893749926),(1609,15503581350),(1610,7121168378859754864656),(1611,7121168378860896133150),(1612,9298276032309361516649),(1613,869298644012302493),(1615,14966579296),(1616,5192910949338164388774541834518672),(1617,16106922065),(1618,1008885488952279121),(1620,309521584070576445756906119185),(1621,9445827471305525125310),(1622,100617059360870),(1623,67102393575606632236400793),(1624,621519046707045605875471753385),(1625,599220409853573306305759027369),(1626,77378373754333815486275741),(1628,15503646895),(1629,75264487744112721214759080),(1630,9298285045013825806508),(1631,106115288719480),(1633,1630361895557619754),(1634,139104529866933),(1635,71938096822548198350635152),(1636,42540407646428534201753206248237793448),(1637,106115557187752),(1638,9187564022332975931565),(1642,7932955736791659724953),(1644,9335137991417541386413),(1646,13577366650333239312401),(1647,623997346814237114257389314226),(1649,601708379337927677085820002478),(1650,9298276039460415545527),(1651,9298253493974487998647),(1652,9445602263284059594925),(1653,9150566931049000927325),(1654,7121294495598079500455),(1655,16779141295),(1656,1085471975546167438),(1657,75564874330936079956549786),(1658,7121285486199533084817),(1661,633901773822880387468403105972),(1662,76473708765686170631233709),(1663,626472621950057539945515901101),(1664,999917327192875175),(1665,42540427928838440158665487058615042220),(1666,1126031864211808428),(1667,1121520016837296279),(1668,1135041808822624435),(1669,42540427928838440158665487058615042225),(1673,8523251547150365376687),(1674,69822476687767142139265174),(1677,633901471628318974707039109289),(1678,9445858996502715359422),(1680,633901471628318969210084950185),(1681,138005421367527),(1682,16175136999),(1684,9445827471306397565118),(1685,38884340828257813667862648739894386702),(1686,9445872513350522175672),(1687,2031858),(1688,123159933321309),(1689,85771571437601),(1691,711654509138894875),(1692,6862891406993494630427),(1693,7896044219949998620695),(1695,139105067212993),(1696,1008885483583037465),(1697,136355683975258),(1698,225322920576877649162462814222),(1699,133055940337760),(1700,136355684024416),(1701,77380587377136758250971296),(1702,225322920576877649162462814225),(1705,136355683467292),(1706,14698602646),(1708,34155733486820580227538966),(1709,1121502422705299632),(1711,11806425149670160719904),(1712,8523400165938068603055),(1713,1771099121151472033814),(1715,19647110815760756311769105),(1716,77378373754336013972668561),(1718,10551749296938616569873),(1719,86441553675605619815735313),(1720,264946673646399610962649014289),(1721,1837537373954220104),(1723,309519165923789298674753200160),(1724,1071983717189583020),(1726,57430876342741401465061542),(1729,9445854496202025271449),(1731,137453853433883),(1733,8781505959783715618831),(1734,9445602264933125562521),(1736,9298262498974652268700),(1737,5111756537009870926571554578071694),(1738,18136064221712409658867734),(1739,15772475558),(1742,12765583798204147130397),(1744,9445872513350522077372),(1747,77379554359468630784516249),(1748,1040435979339817126),(1749,29319845686869884500394001),(1750,633901773859778372620124618904),(1752,14020088509750865256508),(1753,111225787599529898594918417),(1755,1139516820946149533),(1756,911232676665532739478851264552),(1758,7896026205551489368087),(1759,139103120883931),(1760,69292378575947752997978706248991203359),(1761,32342160285461448380203034),(1763,12765628834750780629023),(1765,5192920855579189036321753791881383),(1766,11585037196439035723823),(1767,9445872513899807842485),(1769,34156139337732941200875552),(1771,855787845331624102),(1772,13577348638134156230704),(1773,10551947470166701637663),(1774,599220409853573306305759010985),(1775,5132066197919072267949462844268710),(1780,11142306355109513519118),(1782,1360113478899417105),(1787,10588994101595125514272),(1790,1071961176731140142),(1792,102816619585650),(1793,119855156830301),(1795,136345952133207),(1797,2031703),(1801,1445673074652561422),(1803,8855419025868774957083),(1804,16309280946),(1808,102816619585623),(1809,12550856791),(1815,11677196303),(1817,1491031),(1820,1121528813870096557),(1821,1925343),(1823,633901471628201851429913551027),(1826,131951059804241),(1828,8892371079507813466287),(1830,138554706460759),(1832,8781505959233825415310),(1833,5192920855579152102277570226479283),(1834,1288055334098952214),(1842,1139533313822048429),(1846,1884275),(1847,1982694),(1852,1139533313822007450),(1854,16376553695),(1855,1982567),(1856,34155733486830477442932768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577041 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27246a1839d105d 0x142c70b894b0ada 0x4b406d830d0b76 0x27fc367886100a2) (w 0x69c19689cf0d12 0x1eac31e8a7d059e 0xda400d835708fe 0x7401081bf14ee)) (q (w 0x142e32680b702ae 0x3fa31ec5dd1779 0xcb430d830b1092 0x251c64882b1034e) (w 0x176c1b4801b06ae 0xc2e04a84570bba 0xc2c424c2ad1921 0x27ec41b430b8bba))) (q (q (w 0x1f9c1858a329393 0x6fc3268a770a16 0x2dc0ab801d0042 0x142e53982088617) (w 0x25422b81bb145a 0xc2c01081bf02ae 0x266a185c20b0c9a 0x7de1ab82d903ee)) (q (w 0xc2e00e830b13e1 0x9a4326c4d51625 0x273e1ab82d91336 0x27c639d856f10b1) (w 0x68c0da830514c1 0xd5c2ff825306f2 0x68c68d49fb85aa 0x28b44ffc5ff05aa)))) (q (q (q (w 0x28ce1b4801b13f6 0x254539ca5f1391 0xd5c6908d1514ef 0x29f616a81a10346) (w 0x146a53fc5751049 0x17bc10581a10a1a 0x46460086a7060a 0x68c1b4801b06ae)) (q (w 0xc165198a7d05aa 0x30bc1828a3314ed 0x6fc18583690036 0xc160108157003a) (w 0x6c5398095185d 0xc2c519801d06d2 0x8418285fd02ae 0x2544d880e8860b))) (q (q (w 0xd5c52a8d150c3e 0xda400d8a610b76 0x1b0c1e48bdc8617 0x69c34480e90e76) (w 0x1bfc5e8830b059e 0x55c1ab8051073a 0x2dc53085bb17a6 0x6c2ff87ab1062)) (q (w 0x2984691841706d2 0x6c0108305037e 0x9b442140e986d2 0x6fc010820b01d2) (w 0x251c2b440e9860a 0x100c2fe82d90b4a 0xc2c2dd898a8617 0x342415a430b812a))))) (q (q (q (q (w 0x17f416c85a50616 0x3052185c40306ae 0x112c1c18bd31166 0x280c17a8d59088a) (w 0xc2c612883714ba 0x2dc1b4801b08fe 0x100c0df802102ae 0x3a60748305082e)) (q (w 0x1fd20dfc5fd139d 0x1692185c403161e 0x68c20185fd0ad2 0x3a4185884305aa) (w 0x860108305082e 0x69c2fb83431245 0xaac2a840e986ae 0x3a62d48cc501d2))) (q (q (w 0x3a4200848510e9 0x6c1ab8aa30a22 0xbfa074c5f706d2 0x1f3c274877501c2) (w 0x25140f48d94860b 0xc142b787c71046 0x25472a8641116e 0x100443a43058416)) (q (w 0xd1418283690036 0xb5412983790622 0x14445c2848501d2 0xda400d83571546) (w 0x2982074c9b90bee 0x28b41b4801b1a7e 0x55c01080e9090a 0x1c0416a88dc81d3)))) (q (q (q (w 0x111421d8692860b 0x1e5436184870916 0x25422b83211caa 0x6c1ab85a90617) (w 0x4fc0d3450d86d2 0xad413585a9112e 0x1bfe1ab82b7036a 0x1ffc3fc839d140d)) (q (w 0x1bfc20087019002 0x17dc58f847f0a1a 0x1bfe1ab83690036 0x210e15585a90aa1) (w 0x41c10746ff8dfe 0x182c46b865b0426 0x281c24583a10d9e 0x2640f48051078e))) (q (q (w 0x29c43e087ff012e 0x1004083c1571002 0xa742578b1f0dfe 0x3a400e8157016e) (w 0x17dc1b4801b06ae 0x16a421d43a18042 0x4fe1a1813e8c17 0x3a40ab88430a19)) (q (w 0xd14468450d8042 0x744245837911b6 0x20040d38051078e 0x11fc09f84010bee) (w 0xadc2d483690036 0x196e1ab82b504d6 0x1f043fc80f113a9 0x29c3ba46ff9002)))))) (q (q (q (q (q (w 0x1bfa053c8371026 0x55c05b865b0802 0xda400d80e9003a 0x196e28683a10042) (w 0x201237fc55f17fd 0x7420087fd0ade 0x14341d083690036 0x3a1d0c65b05b2)) (q (w 0x23b434c86ab0736 0x4bc2c086510c8a 0x20c402883c714ba 0xa746238847184a) (w 0x12bc201853b08fe 0xda400d85f7163e 0x10440ab80b706ae 0x1492007c417082a))) (q (q (w 0xd1425983790446 0x252435580a70772 0x4bc22286450c16 0x20a402883c71ab2) (w 0xd5c23f8655108e 0x100c2fb83690036 0xde2053ccbf012a 0xe6e159899b03a2)) (q (w 0x11fc32a84011849 0xffc612450d8806 0x17dc23f850d05b2 0x105c00780a70806) (w 0x2dc1b4801b0742 0x3a4010801d02ae 0x29e2d58aa6801f 0x307c2d284b91bbd)))) (q (q (q (w 0x1a4a1d0c5f706ae 0x121c24584451b7e 0xc8472a87950d86 0x115c1b4801b06ae) (w 0xb64539450d812a 0x3a401081570a1a 0x2772286c095001e 0xc8622b8e550642)) (q (w 0x29c083850d0801 0xda400d80210bee 0x7407484af06ae 0x88c3774107853a) (w 0xea435381e90cf6 0x1f0444b87ff0ff2 0x243c2fb80a70802 0x6a415a825f059a))) (q (q (w 0x25a2286c357056e 0x2c542e380950352 0xe842b285ef0a1a 0x100c2fb83570b4a) (w 0x32fc20b81570fea 0xda400d8107082e 0x41e0078021003a 0xda400d83570615)) (q (w 0xda400d84010b56 0x243c04383208617 0xd5c105830b0a36 0x28b2185c3690036) (w 0xc2e0ca830b05b2 0x159458a81d70375 0x17dc1ab8c1f0b4a 0x100c51682d90643))))) (q (q (q (q (w 0x840ab820b0616 0x3e083800f01d2 0x1f0a083cc690cf9 0x1a94007430b97b2) (w 0x4fc68a43a18042 0x11fc5388701012a 0x17dc3d585af06ae 0x29ea09fc3690036)) (q (w 0x251c04a845704a2 0xb64353813f0802 0x17dc19885af06ae 0x9ca09fc3690036) (w 0x302407282ab0802 0x251c198813f1a16 0xda400d85f70f56 0x444384413f8b5e))) (q (q (w 0x310c0c9820119e6 0x307c25c82090a16 0xd5c35383e1161e 0xfea285c3310b5e) (w 0x309460480e50556 0x4fc201850b1a16 0x11fc3d58a09128e 0x16bc2fb83690036)) (q (w 0x74450740e58662 0xad415b8cf50352 0x267453d413f86ae 0x25422b825119ea) (w 0xb643538a09027e 0xda400d83570416 0x142e2fb83310b5e 0x25422b82510f61)))) (q (q (q (w 0xd5c1058c09027e 0xb5422a413f8bee 0x282428d8cfd027e 0x142c1b4801b0416) (w 0x444627413f81ca 0x33d462181931576 0xf8460f81dd1336 0xcc41ab82d90d4e)) (q (w 0x744621450b8bee 0xd5c60482b5056e 0x146c28587f48a1b 0x4fc20184171412) (w 0x6c23f820b01ca 0x740ab80b706d2 0xe84010800f01d2 0x764d98a60801f))) (q (q (w 0x2552010c5b7154d 0x17fc0d08253099e 0x4fe4ff826c81d3 0x69a007c00f0f01) (w 0x1afc07485310ac2 0x2c7c5308511099a 0x1d22136c3570bfa 0x11c4b343a1801e)) (q (w 0x2ecc3b88737063a 0x133e41c87cb105a 0x3840238a1b1351 0x142e3e4876f0e6a) (w 0x2b8439389bb0e3d 0x23ec4d4453189e2 0x1f4439e81e9008e 0x142e267850b0a62))))))) (q (q (q (q (q (q (w 0x1a9c1f08223031a 0x16062fe835713a6 0xd5c2d5cd8d1935 0x153a305c5fd0b8f) (w 0x1c7a328c26b0ac2 0x8bc35987271712 0x8bc4b345318a62 0x1ddc39e80e1008e)) (q (w 0x634298c5310fa2 0x19441a981fd155e 0xc443f887ef0c16 0x17f458f83a10b02) (w 0xda400d826d06ae 0x6d426884be84db 0x182c32883528cb7 0xf841bf81fd0e92))) (q (q (w 0x196c2fe83570292 0x3c32d826d0d27 0x1a66488874c84db 0x298412b85b30e3a) (w 0x1c740c3873e8ddf 0x1bbc3aa89651376 0x2c7c3a9837b06f2 0x215c17f46ef86ae)) (q (w 0x1c0622580f1090e 0x1ec602883c71255 0x16cc5308755114a 0x1bbc18887010e9a) (w 0x1d143ad875303d2 0xda400d8b1f001e 0x6a4433470186ae 0x25466a82b704be)))) (q (q (q (w 0x218430b88830cfe 0x16cc4a584870d9e 0x6c58f826d08fe 0xdec0c689d306d2) (w 0x20a61ab83790446 0x88c4148a610a15 0x274c1bd8379031a 0xd5c1b4801b163e)) (q (w 0x97c6e681268a17 0x218430b867f19aa 0x16ac4a584870d9e 0x1fbc188826d08fe) (w 0x6c58f87010a16 0x2232093c35706d2 0x24d42b880950802 0x1b3c43086171caa))) (q (q (w 0x29843f885c7179e 0x142c3f781270b66 0x6c58f826d0e02 0x1c4a093c35706d2) (w 0x1bbc38e8311008e 0x1d6c3a981e303d2 0x25458f847f0e8a 0x6d4159825f056e)) (q (w 0x1ef41bf41e386ae 0x78c28583530306 0x6840da82b7012a 0x6c00781270346) (w 0x1caa093c35706d2 0x7f41f141e382b6 0xd5c0a4837b06fe 0x1dd414283a48a17))))) (q (q (q (q (w 0x2b451a43a586a6 0x94c12882b71416 0x1d241d2850b036a 0x56c1bd837f03fa) (w 0x3c093814902a2 0xda400d8b1f04da 0x8bc47e412786ae 0x2a1d2c0471352)) (q (w 0x80412c450b84be 0x1f2c00587708b57 0x26ec3ba45c79072 0xdda377c8371062) (w 0x176c51f470186a6 0x49e13681270e27 0x1c743a286990eb5 0x1a9c1f08257018e))) (q (q (w 0x307c58989c70532 0x9b61ab84cd0d7e 0x1c7a2c3c8d10b0d 0xe9439e87270016) (w 0xadc12f81a90b8e 0x21844418095056a 0x60c4a584870d9e 0xd5c23f820b14c6)) (q (w 0x218404a8e548b8f 0xa2c36782b50d33 0x7f44a58353090e 0x6341f0837f0c16) (w 0x9b41d0847f0b8e 0x14542f785b7001e 0xd5c16683690036 0x182c3b2426d824e)))) (q (q (q (w 0x9b40a4815107c2 0xd5c09382cd0742 0x1ef664d89d284db 0x2eac17548299b1a) (w 0x252c24386cf10c2 0x1d24166847f1052 0x6c28a85ef0b6e 0xd5c007812706d2)) (q (w 0x210e1a0837a85d7 0x1d2408a81e305d5 0x1d5a175c357001e 0x9ca423c7590ada) (w 0xd4c145885799aa 0xdec1bf81fd1052 0x211c1ab85c7031a 0xf8c6a945c7801e))) (q (q (w 0x5441bd837f03fa 0xbac42385c70292 0x14542f785b704da 0xb3400783690036) (w 0xf82136c357024e 0x2c4c4e38299018e 0xbae26686bf183e 0x1dca1f1c56d0fe9)) (q (w 0x15b466a87cd0a16 0x142e3fa838f04e6 0x3c3a482eb1a5d 0x182c4e945c7824e) (w 0xa2c061486786ae 0x88c12583531bae 0x1fc4298818d06fe 0x219c2c083110fde)))))) (q (q (q (q (q (w 0x3c13685c70e92 0x30e1ab8127059a 0x88c386841f0861 0x1dc43b784f10622) (w 0x5443db837b06fe 0x11fc43380c30292 0xb3413685c70e92 0x34bc1ab800f024e)) (q (w 0xe9439d40c3824e 0x2b4200426d906e 0x14ae29583768a63 0x1fd22c0c3411979) (w 0x160429545c78bfa 0x16062ed85dd0a57 0x2cb2386c1510ec9 0x17f44238273015a))) (q (q (w 0x30e00781270186 0xde2093c4cd183d 0x35bc11186410c22 0x3c40f4815b1ae2) (w 0x20a61ab88288f6f 0x220e20488ff1025 0x1cb43fc87b70f81 0x10644ec88830ffe)) (q (w 0x3a43a481151052 0x3c1ab89710b66 0x6c53085110bfe 0x30c201812706d2) (w 0x204c070807c9107 0x20fc3e7873b0eea 0x20a420c850a911b 0x17fc0078749022a)))) (q (q (q (w 0xb340618403024e 0x214a285c3571106 0x220e1ab8b1f0b62 0x14aa44bc5fd10cd) (w 0x14ae0c188290bb6 0x2b466a808f01a5 0x34e70387e6811f 0xb34295408f811e)) (q (w 0xda400d83571106 0x6c441452b8a2a 0xa64353482986d2 0x15a4441c35703aa) (w 0x20a4459c20b114b 0x142c2fe84030b4a 0x7f46c848db8186 0x23760c68aaf07c2))) (q (q (w 0xd5c2fe85a511b6 0x142c1d0852b0806 0x2764139452b8186 0x6c1d088290a56) (w 0x14ae061840306d2 0x142c5d58e451255 0x1f02349c00f0d26 0x1cb4414c80712ca)) (q (w 0x12bc349891d0ffe 0x14ac3a489d9183e 0x6c0618403001e 0x92c1a9469386d2) (w 0x1a4c0c68aaf07c2 0x2c3c3a488971586 0x3c2fe80c30806 0x22cc2d2469386ae))))) (q (q (q (q (w 0x17f428580c30806 0x1d2444b88dd0d26 0xd5c2fe8b0f0b4a 0x1a4e0618403001e) (w 0x1d543a989650e39 0x2002459c7450eb6 0x20a63ff872d1052 0x282c20488b313b2)) (q (w 0x9440d348b38806 0xd5c6c6837f11b7 0x1c4c46ec61b031a 0x20fc37787ce91f7) (w 0x201c4dd87c08ddf 0x10243ff88010ece 0x23ec47ec9d90dde 0xda400d88b30742))) (q (q (w 0x142c0618403001e 0x23a47dc6930a56 0x23f40c683570806 0x1a4c47d88b30e92) (w 0x30c201850b0a56 0x23e00783690036 0x30e4b885750ead 0x56c1d284b51609)) (q (w 0x12dc1dc43a5845e 0x1bb446b86a90422 0x8bc5d6850b8dee 0x100c60f84c50a57) (w 0x30c3aa83cd074a 0xd5c38e8751008e 0x30e00783690036 0xa3c526841f0329)))) (q (q (q (w 0x31ec353824d034e 0xd5c4b889ff1336 0x1ccc2bd872c874b 0x224c04a845702b6) (w 0x2abc0e881dd056e 0x17f41ab818310ce 0x6a435989fc8d27 0x235c43082b7025a)) (q (w 0x122c22b86cf012a 0x23c1ab86930832 0x2aba22bce451756 0xd5c0c1886703ba) (w 0x100c65d46938bfa 0xda400d83a508ae 0x219e04780c30416 0x6840ee83530d4d))) (q (q (w 0x307c561869310ce 0x17f41ab84570806 0x6c04780c3074a 0x2c4a22bc20b06d2) (w 0x17f41ab8d8d0d26 0x219e6008b148d27 0x7dc53180c71499 0x115c43381a31106)) (q (w 0xd5c10580c3074a 0x17f404783690036 0xd4c145899a8187 0xf84128824b0c16) (w 0x30c3a4818d155e 0x23c00783570416 0x7de2d88a3e8187 0x23c0618a2d0186)))))))) (q (q (q (q (q (q (q (w 0xdfc1a086208187 0x115e2ee84e4874b 0x68c0d082510e01 0x188613a899a8c17) (w 0x20ac41189650e65 0x15bc380c8250f8e 0x1ef42ff88939416 0x82c44b899b04d6)) (q (w 0x15ec41447bd86ae 0x74438082b7015a 0xd5c1bf88b384a6 0x17f444948fb8306) (w 0x1ef63de88fb0bfe 0x1f861ab820b0fc1 0x2374429c5db10a5 0xe84061808f0f7a))) (q (q (w 0x20ac005876c8f7b 0x1f6c41448938f8e 0xda400d85310af6 0x224c13583a10186) (w 0x82c1ab899b04be 0x1f6e04787bd0832 0xd4c1ab88b306f1 0x1bba414c1a30342)) (q (w 0x17fc2fe87010ade 0x23c06187db1052 0x1f82380c7bd0742 0xd5c1bd837f03fa) (w 0x26ec3b647db831a 0x20943e3882b1046 0x17fc2fe86ef0ade 0x1c040c6860b0fb6)))) (q (q (q (w 0xe84061808f0f7a 0x1c062788bea8ddf 0xe8404786931459 0x276c15b46938dde) (w 0x31bc1bd80c704b2 0x6941458a4d0b46 0x20a44cd8621051e 0x23c1ab820b0bfa)) (q (w 0x1a4c37783a10186 0x30e377808f145a 0x188414583e11459 0x30c0c6860b1336) (w 0x82c1d086ef0d26 0x69a047c08f06ae 0x2b414282b7036a 0x23e04787808187))) (q (q (w 0x1d22305c41f13b1 0x3c047869385ae 0x1bbe1ab8a6c811f 0x23c2fb83450e92) (w 0x14c440247bd801e 0x6c02883c71256 0x240c623883706d2 0x1ef4623877502a2)) (q (w 0x21ca3edc08f0742 0x6c1ab80a70a62 0xbfa3f0c5f706d2 0x191445b866500be) (w 0x1440f4812d0c82 0x14c447887ff11a2 0x1f8416b85f706ae 0xda400d83a10f7a))))) (q (q (q (q (w 0x1f6c2b88583011e 0x1db4061876680bf 0x17c0a481511346 0xb5c3de856f0ae2) (w 0x6c1ab8aa30742 0x1f6c04785f706d2 0x30e1178b0480bf 0x204c2d68a611459)) (q (w 0x21943e7873b0f6e 0x147424281151186 0x16f41b4801b06ae 0x20d208ac2d70bee) (w 0x1f9a3d8c5770f62 0xda400d87b10a62 0x23c1d0805f022a 0x19ec332863a822b))) (q (q (w 0xadc12f81a90602 0x2b466a81e901c2 0x9cc3e6882f0ee6 0xd5c05385830ada) (w 0x23c2fb83690036 0x17c1d082d70f7a 0x17c08a8827022a 0x17e3c087bd0e1a)) (q (w 0xbac4fd8c4310ad 0xb5c4dc835714aa 0x13141118b02811f 0x117468a89c715ae) (w 0x1ec4403880105c2 0x182c02f8c0d0862 0xd5c1b4801b05ae 0x29e44bc826c822b)))) (q (q (q (w 0x345415b81a10352 0xd5c13980ad19aa 0xda400d805f05ae 0xe844dc808f022a) (w 0x171c1b4801b00be 0x31c60f889c811f 0x338c15a81d706fe 0x16d41378a8d15b2)) (q (w 0xe8416b808f0416 0x38fa08ac35700be 0xdfc10482b7018e 0x6fc0d181191802) (w 0x17c16b820b027e 0xe8408a8a2d06ae 0xf82047c5c7011e 0x5244ca8759065e))) (q (q (w 0x1fd46068764822b 0x3c0478151022a 0x100c52e408f80be 0x16d41378cde822b) (w 0x6d40ee84bc837f 0xb8651f8af684db 0x1d943f7845d0db1 0xbae3fb87f10fe6)) (q (w 0xdda1d0c88b041d 0x14f20c1c32f0306 0x16d451f4531865a 0x17c047858315ee) (w 0x14f65028764811f 0x1c242e3c111150d 0x302435283050b56 0xd5c2fb837b0326)))))) (q (q (q (q (q (w 0x15dc07243058662 0xd5c2fb837b0292 0x1d5c02f808f0662 0x15d43a840e5801e) (w 0x94c546875701ca 0x11fc105830503a2 0x23c1ab8c09001e 0x111443140e580be)) (q (w 0x39145d58709150e 0x6c1058a610b56 0x52460485af06d2 0xcc41ab85f706f6) (w 0x1152182c05f011e 0x13ac28d445594aa 0xc1422a85ab1412 0x16bc1b4801b0416))) (q (q (w 0xc1602f808f1812 0x345468580c7161d 0xcc42fb837b014e 0x2a3412981a10346) (w 0x11561ab8c0903a2 0x24f4322870510d9 0x2eac06d8a89025a 0x33ec2778a871c8a)) (q (w 0x25405680c7183e 0x52411185af0a1a 0x17dc502833106f6 0x2a340ee81a10346) (w 0x39422a835703a2 0xc1412983690036 0x396047805f1812 0xdec072818d0e91)))) (q (q (q (w 0x17c198800f06ae 0xe8202fc08f0bee 0x1a4c02f408f845e 0x1b2007c781001e) (w 0x1444074800f02ee 0xd5c1b4801b12e2 0x49c00e842480bf 0x19fc6128106803b)) (q (w 0x17c302847f1296 0x25c45ea8a610b66 0x6c00e800f06ae 0xdea00ec47f06d2) (w 0xd5c0bb8cb5074a 0x208c2bd87fe80bf 0x396099844280db 0x1ccc083c04b1225))) (q (q (w 0x41c39643058f8e 0x41e182857b0f82 0x1db4399840b0d29 0xc162bd87511056) (w 0x1f044d381e91b85 0x9dc2a48553060a 0x6a415b80e51296 0x25c423f806d020e)) (q (w 0xdfc1058ba304be 0xd5c12686a70622 0x2e8c13581a717aa 0x82c1b4801b00be) (w 0x3182072c00f003a 0x2f540368a6f1b9a 0xef424486cf0c2e 0x178c2d985351296))))) (q (q (q (q (w 0x1a9c188820501ca 0x181423f81a7049a 0x17c5d1826b04be 0xd5c1b4801b12e2) (w 0x396007801d0416 0x740728bd510e9 0x39600783690036 0x1f02182c1a112d5)) (q (w 0xc1407243a5910a 0x7402f8ba304d6 0x7600783570416 0x49c2668c8b138d) (w 0x201c52b87f880bf 0x3963e088030ece 0x11fc007805f04e5 0x741b4801b17aa))) (q (q (w 0x15b4191405f801e 0x2f540ca41278706 0x6c02f801d001e 0x15c43ff401d86d2) (w 0x9b62f1826c80bf 0x196c1bf8305947e 0x5dc105801d14c6 0x2fea191c357001e)) (q (w 0x45c34a438389e2 0x1dbc18e822f0a4a 0x1f24419882d0e6a 0x1dc40258958822f) (w 0x1156722845d0e3e 0x7a45cf89871725 0x13d4114866c8c77 0x171413e80810e6e)))) (q (q (q (w 0x170c6e682ff1306 0x18ec11183790622 0xd5c14e81e908aa 0x20630b8e450a76) (w 0x1d843e5845d0919 0x20672280810e4e 0x287c41c804b16b5 0x45c04082298e7a)) (q (w 0x1b1446b89490e22 0x391424586cf0d92 0x1d54205880084fb 0xde4111852508ab) (w 0x252438885c30622 0x10fc24486c90d8a 0x131425c82b70266 0xd5c23f827b1882))) (q (q (w 0x154c00783690036 0x9f420185a507f2 0x2c7c00789611c8a 0x196c53183230c0a) (w 0x82c00e83690036 0xf3408b443f86ae 0x1dc208bc82d0e6a 0x203a246c71f079a)) (q (w 0x13d65ae831d1306 0x13d439383cd0f95 0x8bc3b84693891a 0x185c31d84f50e3e) (w 0x1c9c6d987ca89eb 0x13d630b869309ea 0x13cc0e482790cd9 0xf6418082ff041a))))))) (q (q (q (q (q (q (w 0x8bc1e685230a4a 0x201c41c8d9d01ce 0x1cf450f88150eee 0x1c4408b84f50fa2) (w 0x235c30b88af1292 0x1b3c36186c90d8a 0x252c29d829d0052 0x30d43ff41c988fe)) (q (w 0x252438884f50603 0x122436786c90d8a 0x252c0e4827b1c8a 0x11fc21f85b31366) (w 0xd5c1b4801b163e 0x7261918605003a 0xc741ecc5850b85 0x1dbc41880c308ba))) (q (q (w 0x2043e4882d0e6a 0x1c4436489490d9e 0x8a4722848b0d8a 0x391424586cf11ae) (w 0x3c23f81c9187a 0xda400d8b1f003a 0x206191860506ae 0xadc0578425183d)) (q (w 0xadc057887506ae 0xdfc53181dd03a2 0x3c1ab847f02ee 0x726105801d0102) (w 0x8a6412857b1001 0xc8e3b6857b0ecd 0x1ac417e8d8704ed 0x185c2d8825f063a)))) (q (q (q (w 0xc8c2f0843f8d9e 0x82c5d183a50916 0x1b0c354800f0102 0xda400d8e450916) (w 0xe960e48605003a 0x10fe191843f1531 0x13ce3a2840b0f81 0x18141d2827b087e)) (q (w 0x2f5400e8e451746 0x6c00780810392 0x16921d2c20b06d2 0x9f42f784030a8e) (w 0xda400d83570a36 0x9f6007820b1746 0x8a42bd890b0e59 0x123422e831d00da))) (q (q (w 0x13c444d443f90b2 0x1b4114832309eb 0xe9c3e5443f887e 0x178421f87270f92) (w 0x1cfc2058766874f 0x181400e827c887f 0x9f61d280810392 0x181423f8c25074d)) (q (w 0xc742b78554874f 0x146e42c848d08ba 0x1dbc3b8822f0c75 0x15bc411463b8e3e) (w 0x117418e85551b9a 0x1b2430b89490c76 0x146e28d848b0d9e 0x1a4e41f856f1055))))) (q (q (q (q (w 0x1f2c3e7822f0705 0xe0e3a287270f92 0x1a4c1c189790a35 0xd5c13e83a7015e) (w 0x181400e83690036 0x82c0e48ba304be 0x2061d2800f0102 0x32d41bf8cb314c5)) (q (w 0x3c1ab820b02ee 0x30a0e4c081003a 0x20d439c8553132e 0x39418e85770b86) (w 0x22bc36786170862 0x121c36287110d86 0x394726847f1296 0x1b3c30b86c50e22))) (q (q (w 0x252c24386c3115e 0x1c4407282ed08fe 0x1b0c3628617115e 0x11fc4a584870d9e) (w 0x227c722848881cb 0x181418e85c30e2e 0x16942a9843f09e6 0x2f54072840304f6)) (q (w 0x181400783690036 0x11fc4a5801d0102 0x2f5400740e58392 0x9cc13dc3690036) (w 0x14542f785b701ca 0x2041b4801b06ae 0x754145837881cb 0x28b41ab88671746)))) (q (q (q (w 0x74007820b01ca 0x168a072c1c90102 0x1dc213ecb131106 0x20d2176c71f0186) (w 0x170c6e689830a7e 0x185c4a48711022e 0x121c36786c90d8a 0x20e208bc45d063a)) (q (w 0x1f2a1d2c73d0186 0xe9408b87270186 0x22942d2411785da 0x9f426281170806) (w 0x72407286050416 0x18ea08bc081003a 0x1c042e242ed891a 0xbb418e85c30aaa))) (q (q (w 0x1b2436289490e22 0x272409384870d9e 0x20fa093c6050706 0x49e61e8127071e) (w 0x6c1ab847f022e 0x724072800f06d2 0x160200ec01d0102 0x36ca040c1770bfe)) (q (w 0x1cec41b88311292 0x122c46685710d92 0x20e464c83a481cb 0x8bc4ba8ae0822f) (w 0x720e4c5dd0bb6 0x391407242ed90a6 0x5b42ff85fd0fce 0x2f543958c25108e)))))) (q (q (q (q (q (w 0xda400d847f0102 0xbb4007801d0bfa 0x27240e489848103 0x11fc61e85fd0bfe) (w 0x742fe83690036 0x204302800f05da 0xd5c23f8081024e 0x17fc00783690036)) (q (w 0x76176801d0bfa 0xd5c2fe840501bd 0x32d446d40818c36 0x20451f85db06fe) (w 0x2060be83570c36 0x152a06fc26b0a9d 0xa6406f41278b66 0xdec1bf824b06a6))) (q (q (w 0x74040817d06ae 0x1f9a00ec853001e 0x1fcc5ea80df8aee 0x741b4801b001e) (w 0x225c0e88aae803b 0xc401141c986ae 0x72445f403181ae 0xc421183e1155e)) (q (w 0xad415b826b0802 0x7261ab817b0152 0xa34166802311a9 0x2a415a81d304ea) (w 0x32220e4c1c906ae 0x20604081010b66 0x724040823f185d 0x740bd80a90282)))) (q (q (q (w 0x6c1ab847f0416 0x314200ec00f06d2 0x30ba040c7f50ae2 0xb643fa80810ae2) (w 0x3c1b4801b003a 0x391402280e4803b 0x1dba022c47f184a 0x20c2040c76909be)) (q (w 0x9403740e58ade 0x20ec52b881280df 0x4063e7883f0eea 0x5062ff8341124d) (w 0x3334104842511f1 0x1c2c05780a905b2 0x16d4137894712a2 0x348c53041c98bfe))) (q (q (w 0x15dc628413f827e 0x12c39d42758fe6 0xbb60258738851b 0x82c0e4813f04e5) (w 0x11fc00e83690036 0x4fe0078bd7001e 0x920e4c50f07a9 0x81c020402583c2)) (q (w 0xe9e1b18b748707 0x34b21eac35d1645 0x17c46d044058be2 0x10fe2f886548847) (w 0x27a246c5f90d7d 0x17f41a8409f853a 0x146e2f98ad486a3 0x347229fc35b1969))))) (q (q (q (q (w 0x17ec6c145558b66 0x18ee3008da68b03 0x258a32ac36712f5 0x12140ed469389a2) (w 0x1a562f880a683b7 0x33fa353c35d19c5 0x68c69046bf86aa 0x1c061ae8d148db3)) (q (w 0x2b6a382c0af0f01 0x134c5c747098be2 0xa461488c7c8e17 0x394a38bc3631919) (w 0xb7422d47558bf2 0x1ec60ac8d6688b7 0x1b423dbc2dd12dd 0x1acc48b46d1829a))) (q (q (w 0x2e0a8800a8d67 0x2c4a3dec1991b71 0x17f408c47db85b2 0x2ee0a980ba8233) (w 0x116a36cc5fd0db1 0x68c3db445b8346 0x1bfe2f886fe8f6f 0x1f6a29ec3550a79)) (q (w 0x54447147db8bfa 0x1f865f8837a82a3 0x1cac3fa8ca90fed 0xeda401c7f30eca) (w 0xc4440148298792 0xad4099830e9007 0xe5c13785b506ae 0x35f2187c5b504de)))) (q (q (q (w 0x6541ab86d914ea 0xc3c2fe89611342 0xda400d800f003a 0xc3c4018a0c872f) (w 0x5dc23f817b184a 0xe5c007817d003a 0x20dc2b78824872f 0x1cec1e686068db3)) (q (w 0x200e1e689f08c0f 0x261c29284c71045 0x252436c86071006 0x88c24381170d92) (w 0xc0c6e58379184a 0x5241ab82b5056e 0x4cc187817b02fa 0x5dc00e80fb1296))) (q (q (w 0xe5c09f847f001e 0x323c53a8044822f 0x5f41ab8117056e 0xc3c1cb813302f6) (w 0x6c007801d027e 0x17f4139404586d2 0x3c00e830f008a 0x7442d584ea808b)) (q (w 0xad415b830306f2 0x4cc022863d06ae 0x7409f817d072e 0x652022c20b001e) (w 0x45e00e800f061e 0x1cd2181c30f04e5 0x149429083cd09e2 0x741878274872f))))))))) (q (q (q (q (q (q (q (q (w 0xe5c3f84275801e 0x121c1d286c91292 0xe5c5818454872f 0x9d43808ad70446) (w 0x524181827d098a 0x16e42ed817b02fa 0x252c105813f061e 0x5dc00e80450b76)) (q (w 0x11608b847f001e 0x11408bc2d904e5 0x11600e800f061e 0x1b1438882eb0fe9) (w 0xa6069813f0052 0x3d4069c32f1419 0x2cfc699802884eb 0x3c1b4801b04ea))) (q (q (w 0xcac6584029803a 0x176c1bd837f14c6 0x2e941bf427586ae 0x9d401485fd04fa) (w 0x4fc00e83570416 0x4640d34029808a 0xf841bf82758656 0xa429882730bfa)) (q (w 0xa6022801d06ae 0x273a175c56f0fd9 0x17f4553837f0232 0x82c01485b904e6) (w 0x741b4801b06ae 0x744dc8045027e 0xa467381170053 0x188a00ec27b003a)))) (q (q (q (w 0x17dc4a38cfb0402 0x1432014c5af0662 0x2a1c09980fb0872 0xcc42fb847f1812) (w 0x3c0bb801d0b5e 0x1afc0d34045822e 0xf8401482d5059e 0xcc4022837b06fa)) (q (w 0xa600e85f706ae 0x100c61280a900c9 0x22f2022c35706fe 0x178c64840658bee) (w 0x45e2fb892881f7 0xd5c16684250641 0x4660bd82d908fe 0x1c9c06184c50065))) (q (q (w 0x1ffa019c47f0f96 0x8440f482ed0aee 0x122c36788d7041a 0x5ec0be80331c8a) (w 0x88c58a81a9090a 0x4640d3834306f2 0xb64007820b0052 0x742fb835704e6)) (q (w 0x1ce42bb872c8067 0x213c3768525079a 0x131418081e9041a 0xcc27984551882) (w 0x69c1a183790446 0x11fc1ab8b150352 0x5ec0be85f705b2 0xa41398119090a))))) (q (q (q (q (w 0xce105800f003a 0x17dc19f81d518dd 0xcc34a81948187 0xd5c105817d0186) (w 0x121400783690036 0x2c52019c01d04e6 0xdfc19f83430142 0x17dc16c835707c2)) (q (w 0x2840a480328143 0xa600e802904e6 0xce146804b1469 0xde4050c1dd097d) (w 0x17c41841198bee 0x4641888dcd0267 0x220208cc25f11e2 0x1ffc400813f845e))) (q (q (w 0x20dc09f883083ab 0xcc52781d50ae2 0x1b3c46b81d591e2 0xa36722848b04f7) (w 0xa4352817d0292 0x3c0bd8c25003a 0x1bac43a42ed88fe 0x6c2fb83570b52)) (q (w 0xbb400e802906d2 0xc0658f887485db 0x6c2fb835705da 0xbb600e802906d2) (w 0x5ec17682d901b9 0x74014800f08fe 0xa4352828c81bb 0xb5c022417b803a)))) (q (q (q (w 0x9446134045984a 0xb3c6a5428d86ae 0xa9a176c5f706ae 0xdfc531860503a2) (w 0xa9e2fb83571b6e 0x1114722827b0905 0xd141be8259118a 0xa9c16a82d70c0a)) (q (w 0x16a423f804502f6 0x37435285f706ae 0x6c007801d0052 0x71a022c20b06d2) (w 0x45c0d3817b86ae 0x17dc1ab8045038f 0x11600e80dd05da 0x114032828d034d))) (q (q (w 0x37417685f7001e 0xa41ab8301003a 0xda400d801d0bee 0x2f5c00e8029188e) (w 0x13c440c400f801e 0x11600787ea8053 0x93c40c406582fe 0x4062db810081bb)) (q (w 0x3372127c00f11cd 0x1bac41b827b845e 0x22dc4a488e50b6a 0x20c409786410c8a) (w 0x11c58f857112fa 0x1bac13d8800854f 0x19fa13dcb1f0ffe 0x252413d85b50b66)))))) (q (q (q (q (q (w 0x23343208645116e 0x2542181c875163e 0xc0c2c3812f012a 0x23345278047054e) (w 0x18040c7887511e6 0x9cc127818b0322 0x93e032814906ae 0x199c47080ed0b0d)) (q (w 0x16a435286eb03aa 0x29c0c58191031e 0x21d447388f304e6 0xd5c032824f0bee) (w 0x1baa032c149001e 0x2744f140ed9a46 0xa9e18e8684849f 0x30ca03ec45300f9))) (q (q (w 0x38403e43038352 0x1e0c2bb878e861f 0x4bc31f85208643 0x27402384f1045e) (w 0x20f439c882f106a 0x1bda1b4c5770eae 0x13c41178521039a 0x1cb43ff8801008e)) (q (w 0x9f42628369100e 0x17f416c83570416 0x7343aa8372839b 0xb640a483570f56) (w 0xc8449281910bfa 0x1940ca804502fe 0xd5c07681cc84fb 0x24940c885fd0292)))) (q (q (q (w 0x5fc190819500ca 0xc3c40840ed808a 0x73641e87390f9a 0x1f04468807d0ff1) (w 0x7342bb88070e5a 0x9f40768aa70b6e 0x17f42c18357053a 0x10c40ca819100ca)) (q (w 0x1140bf83210316 0x1994181821080fb 0x36c5d5812d0c8a 0xb646048a870446) (w 0x24ea076c357124a 0x20d404e8047045e 0x7362bb87570e72 0x11c11781e90741))) (q (q (w 0x1ffc40087c111a2 0x2c540d481cd0e5a 0x121405380c301da 0x82c0ca832100fa) (w 0x17f416c814906ae 0x19449281910316 0x259a03ec04502fe 0x2344023822f063a)) (q (w 0x252466e40ed8f82 0x11c0e6c12f0c8a 0x34ec3e487d10e4e 0x2c1c39f427d8196) (w 0xe8433380e111c2 0x1c72181c1e91102 0xc0c023871f054e 0x232c10442a783d2))))) (q (q (q (q (w 0xc3e32081a9116e 0xc7402389e31276 0x1dbc39a809d01c2 0xc0a153c2a70ea6) (w 0xa9c39e8833008e 0x9f606584cf04fa 0x7a447a822f0e69 0x190445b82ff054f)) (q (w 0x356c17b83038622 0x9f411186b31286 0x3b4400427d8196 0x201c3b3872d0ffe) (w 0x318a076c0cb04fa 0x4bc32088b71b9a 0x41c0d482b7012a 0x9346ad83111756))) (q (q (w 0x266c12f826b034e 0x5241ab820b00da 0x151c1b9406d85b2 0x25b403686eb091a) (w 0xb640a4835701da 0x358a036c0cb0bfa 0x8bc04e82f7061e 0x1f1c3a88945063a)) (q (w 0x3b62bd882b0e66 0xf2c3328de90a55 0x1ff42c3822f0c8a 0xc8c5d580ed0e5a) (w 0x1b44b88b1f0452 0x17f40a483570f02 0x1f406581910316 0x194022892502fe)))) (q (q (q (w 0xd5c37f8c3280db 0x32e16c8485124a 0xd0c065865b034d 0x157c061849b0baa) (w 0x1b424285a9087e 0x1140c8817f00fa 0x82c03282d90bfa 0x1b61678bee80cb)) (q (w 0x1f653181b50141 0x28627585e309cd 0x30e3e184530ec1 0x32e1ab8c730fc1) (w 0xdec1be82cf10e1 0x41e0a9871e81db 0x1dcc023814d16c1 0x8a63c787391022))) (q (q (w 0x1dda13ec9e90e81 0x11217bc7930296 0x52c4f1430f8c02 0x9f40a581068643) (w 0x17fc1e78426820f 0x7f41ab827486d3 0x68c0ee87da84eb 0xa6438585a2872f)) (q (w 0xe962fe82d90516 0x239a1e6c4670ec9 0xd5c16a837b0c02 0xe22218c065001e) (w 0x92c65043898796 0xdec16b87eb18e6 0x3c218806506fa 0xf2c434443986ae))))))) (q (q (q (q (q (q (w 0x10e438981aa898f 0x10e42ff80ec8873 0x3b603283570862 0xbec13d857109d1) (w 0x198c42788b70dda 0x28a412f826d03aa 0x82c14681d1149e 0x9b6478887506ae)) (q (w 0x83427481e900bd 0x9ee33f867b0cca 0xa646eb81a9024e 0x9b40d3826b067a) (w 0x1941ab88f1119a 0x6fc0fe82230622 0x7dc10581ab01da 0x114c5b3426d8356))) (q (q (w 0xbee3b38a5b134e 0xbea218c0e10741 0x233447887ff121a 0x10e60738b6685f7) (w 0x24343ba8a5b19d6 0x23c417d85711062 0x69c1a082a3119a 0xdfc67382d510be)) (q (w 0x3b4032835704da 0x1c4c0d581f70356 0x18c43df41f78356 0x7dc03285ff02f6) (w 0x9ea136c20b0356 0xcf46eb85b30352 0x7f443a81a70dd6 0x25c4076837f0446)))) (q (q (q (w 0x17fc0bd863106ae 0x82c0d581f700ca 0xe7409940ed84da 0xcc355826d876e) (w 0x296c33f83bd0cf6 0xda40a085b3084e 0x21d447381a70dd6 0x3c07682cf05ae)) (q (w 0x5ec318835712e2 0x6ac0fb80650bfe 0x22dc08c40ed8416 0x28a443a81d50cc6) (w 0xdec1bf833103a2 0xd5c03282d5051a 0x9b208cc0ed0bee 0xf2c3338a5b114e))) (q (q (w 0xcc0ea8a4f08c2 0x69c151824b118a 0x16a4007837d11ce 0x1a942fb835705da) (w 0x1940d580ed0232 0x1941768119190a 0x17dc1ab830101da 0xbb40e380ed0356)) (q (w 0x1941ab80ed0bee 0x1960c680548067 0x3242076c5190f2d 0x1f1208cc1b70a32) (w 0x1e5a0e3c7c10812 0x31cc1bd41d59972 0x462136c35703ef 0x6dc6d442418482))))) (q (q (q (q (w 0xbee17587f484f7 0x91c180c85f034d 0xda60bd83570f2e 0x1e22204c5171a51) (w 0x1f1c3a8876d049e 0x32e443a424f8ffa 0x2362213c0330f2e 0x90413d44618682)) (q (w 0x288213dc3570483 0x9bc2da8ce50a26 0x3322275c35713ce 0x91c484896d183a) (w 0x75c5e244f38a26 0xd0428989551992 0x1e5c123890909e6 0x13ce1ab897109d6))) (q (q (w 0x5f40bf879b1035 0x14c60a5876a8a57 0x31d22c3cbd5084d 0x310c18445b984d2) (w 0x1756680821a8613 0x22422dccce90b71 0x10c0238791015e 0x2ecc52487368c0f)) (q (w 0x188e0bf81910f1a 0x188a318c6990801 0x68c6ee46238292 0xd0411d83788c7b) (w 0x19ee0078d468683 0x20bc3c7822f0399 0x21c5d5856d130a 0x52433d817f0322)))) (q (q (q (w 0x1e5c21382fb0f56 0xbec65c89c9071e 0x170c2c28bac839b 0x191422987111292) (w 0x2044117831d0c82 0x26143e687730452 0x8bc26345858ada 0x15b44c2882f0f9a)) (q (w 0xe3a263c38f1756 0x14542f785b70b0a 0x351c0bf8191098e 0xbec1ab8797001e) (w 0xb5416641cd839a 0x32e40e642cd86ae 0x10ea0e6c9c905f6 0x2d9c222894b0b66))) (q (q (w 0x1f143c3881901c2 0x1a64629438f8ed6 0x1c9c1e589870dee 0x2a12263c7c91286) (w 0x1c6c12f880d08a6 0x22dc18e80e11a56 0x2022c2cb6b0c82 0x161433fc76f09e2)) (q (w 0x16165b586410dba 0x1a1618e80e105f9 0x1a143b7813f0e3d 0x190432288b70cca) (w 0x154404a825f1caa 0x2eac3c084c718a6 0x10e209fcb1f0bde 0x1e2c3ae878508a6)))))) (q (q (q (q (q (w 0x37642df44398efa 0x190432287111292 0x1f0c278804716c2 0x1f244a187270186) (w 0x1de439a40c38ec2 0x97c159871b0352 0x22dc18e80e11a56 0x2dac32286650c82)) (q (w 0x2dac32086dd0cfe 0x16cc21c80c31756 0x5241c78191027e 0x6fc3cb800f17ae) (w 0xbec0e68357163e 0x23846b6413f884e 0x1c6c0c8867d0e6e 0x20b45d9878d1036))) (q (q (w 0x4fc263c7cb0ee2 0x1e5c0078bd70292 0x7341ab8b1f037e 0xe8209fc42705f6) (w 0x64439e822f008e 0x20842dfc79301c2 0x20e43e88777143e 0x2c7c0a48bd7027e)) (q (w 0x6fc3cb800f06ae 0x4fe21382fb039a 0x14ac40d80dd0f89 0xd5c58f817f02fa) (w 0x24041558d548a57 0x1e040a48b1f0186 0x1acc38d467f8f2e 0x2eac27888810102)))) (q (q (q (w 0x2eb422983d88d2b 0x1cd4406831d045e 0x252433286950ede 0x191445b86dd0e22) (w 0x16cc5d58b6b0c82 0x6443c0867f1112 0xd5c58f8149071e 0x1e5c007852b027e)) (q (w 0x109c17d81cd037e 0x2c7c0a4852b098e 0x6fc3cb800f06ae 0x16fa09fc2fb039a) (w 0x1ddc50f882102fe 0x3c09f88390fa2 0xd5c58f81490f2e 0x32e417d81cd037e))) (q (q (w 0x1f41bf413f85f6 0xcac0d3825106ae 0xdec1bf81fd05f6 0x27f203ec13f06ae) (w 0x52c3b941cd91ae 0x18746b1856d0eae 0xa4466a80950f2e 0x20c1a981a90516)) (q (w 0xdfc11181fd00fa 0x109c1ab8bd506f6 0x1444b3407d827e 0x1efc18e80e10107) (w 0xa4611187650fde 0x136420082ad097d 0x109c03e82fb05aa 0xe3e21c878c80fb))))) (q (q (q (q (w 0xf663a2814b1ac5 0x358c0a580830ea5 0x1dc2041c3d901c2 0x734370808109e2) (w 0xe3c04187610ede 0x1e4c0708d948107 0x20c3e88777143e 0xad409381a9012a)) (q (w 0x9ac1428dd70532 0xc4411181fd06a6 0x2c7c5ea837b06fe 0x1612041c79706ae) (w 0x2eac26780c301f6 0xc0c5b540fb871e 0x88c4a186b306fa 0x6a43238b6a824f))) (q (q (w 0x49c26780fb0186 0x2eac1ab838f020e 0x1cf436888148187 0x20e441987770f26) (w 0x16cc44440c38186 0x80c02c806e81f7 0xe3c148837d12b6 0x1e5c16a82d706ae)) (q (w 0xdf4308864080df 0x38412582f70c92 0x69c3c9875b102a 0x1bc3e88777143e) (w 0xb545ea80fb0186 0x1e5c04182cf05ae 0xd5c03e8b1f037e 0x90409f82fb084e)))) (q (q (q (w 0x1e5a037c2fb06ae 0x6fc57b407d8cf6 0x207458f80dc8107 0x208440d879b0ada) (w 0xd5c0c581870f8a 0x1e5c007806f05f6 0x15b441740838106 0xdfc1828a628187)) (q (w 0x178c42440dd86ae 0x37416a8a3f0802 0x110206ec2fb084e 0xa343448c730d12) (w 0xd5c0418af701ba 0x1be17d8cb900de 0x1fd2041c41d13b1 0x3c410406f80de))) (q (q (w 0x299406540dd8f46 0x3ee1678b528197 0x1dcc3e68933105d 0x3c0bf8d46824f) (w 0x114c48a89d6827f 0x8a440881cd8c82 0x20f43b9882f0f1e 0x4fc6a381910ada)) (q (w 0x7241ab86eb0b76 0x4fe0378a2d001e 0x3c09f818b1a8d 0x15641ee413f8f2e) (w 0xd453585c30aae 0x1a142db881108a6 0x22dc48a8711024e 0x38409686410c72)))))))) (q (q (q (q (q (w 0x1dcc3e6878f063a 0x49e2b6883d0eae 0x1f40c781911756 0x109c1f4829d0b0e) (w 0xd5c0378a2d0dd6 0x4fe09f87970292 0x3c09f818b0fd5 0x4c409413f8f2e)) (q (w 0x1dd40e485bb1062 0x1c4408088e48027 0x4b432088b7122a 0x2eac00987cf01c2) (w 0x5fc0c887750f22 0x1e84007881f0316 0x1bac0a4813f107e 0x4e1ab806f145a))) (q (q (w 0x32a036c35700d9 0x41c09340cb93f6 0x1bac1f4829d1756 0x32c3c0808306ae) (w 0x14d4103895a8203 0x95c1e7837f13d6 0x404093c5110cf2 0xd5c065807d0106)) (q (w 0x28b40098bd513f6 0x3ea03ec06f084e 0x5040d380cb86ae 0x27ec1ab807d01f7) (w 0x1fd40378a2d0026 0x15bc40b40138f2e 0x4063cb800f00fb 0x1d84393804716c1)))) (q (q (q (w 0x22e46b7413f8f86 0x2514399880b0e36 0x20ac41187c70eda 0x52417281c98ade) (w 0x404474819102fe 0x13ac3cb835712e2 0x1f2114c01300de 0x1e5c00782290316)) (q (w 0x19f43038c5e80fb 0x23943c8873b01c2 0x62c0bf81910eea 0x52403e87cf103e) (w 0x3c1ab842712e2 0x4c03784eb0f2e 0xb9408381c880fb 0x135c102895a8393))) (q (q (w 0x19e412b83cf06fe 0x40404181c90453 0x5ec5eb88e90f2e 0x13ac1ab897100fa) (w 0x406213801300de 0x1e4467582291119 0x23a4080883f103e 0xd5c213829d17ae)) (q (w 0x4c2758797001e 0x3ec037807d02f6 0x1bc1ab807d02f6 0x40625488b480fb) (w 0x252c0f4831d01ce 0x3743b588191012 0x3c0bf81770f8a 0xc7408041c98f2e))))) (q (q (q (w 0x20244a5893903d2 0x3743c3876b1032 0x3763cb800f0f8a 0x114c6e141018392) (w 0x1e140f4831d1a6e 0x1df43ae87930f16 0x1f240e6813e8453 0x7363e887c30ec2)) (q (w 0x19b432c8003035d 0x7cc13c81c30c5a 0x22041d482ff0426 0x1a5c337400383d2) (w 0xec4143826709f2 0xd42e285c303ca 0x114c17f810b0212 0x1dbc3a9831d0d0a))) (q (q (w 0x1da201ac0031066 0xd440a880d0e36 0x22dc38886650bb2 0x2dac32086450c72) (w 0x2eac1148035839a 0xa74080818f0322 0x1e5c257853b0a3a 0xd5c4b881c90292)) (w 0x203 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,3501628076212217737214886696519013108675723278),(2,123160269013145),(5,4612122900030191558685),(6,6125540256393235927987932551790632),(7,106115153797167),(9,633901471591425476114863546542),(13,1004403328727646255),(14,1135013221251162159),(16,9445791438660215464126),(18,15637610633),(19,309514329630138465305336471574),(20,8634085101539662078048),(21,18943669410322057190275958781503733807),(22,826975986097646090927729082438),(24,534847527736942039470343110800),(25,9150584977337911533615),(26,1544930624696015300340508770452100108297283757083382243342),(27,14967037982),(30,9445854494553160745144),(31,8117288054694580748432),(34,123158255820847),(43,9664847919),(47,128657222738026),(50,869283249372995727),(51,114910240563337),(53,1884342),(54,9445602263283992535200),(55,77380550731374080678174903),(58,72845455256526777952116878),(61,1085473625216540847),(62,633901471591371432919335100590),(64,896339318646545811890508259356),(65,1013431976378949785),(66,127242468005662085500534803),(67,14899929111),(69,37783101309056312685330464),(71,279788655306547048443858264078),(79,711652309847171095),(80,1933547),(83,9445872505653135392958),(93,1072082975572320985181528924174),(97,133056611426410),(98,1585388571379499040),(101,9445602261084834889885),(102,53175245589569466539628170707590184974),(103,6973684499365963677840),(105,1126006022265348250),(106,711652313672720417),(110,41875428505735135665649469100030935196),(111,1753203),(114,136355146186855),(116,76171219038350535688724649),(118,16040910894),(121,16376389746),(125,633898145016045479153804509341),(128,2810224689523184827370292130726058679250198684),(131,5829873772406635765791),(134,126456319918135),(138,122060219818007),(139,9335137974922853589152),(140,9150666051476381884584),(141,56826155070416369027842188),(142,41875144472763757057525538908229812372),(147,23386836419260049283957822156115480358391976755345),(148,9298140900131283918875),(153,136355147071594),(159,5801308944722312811830259222839327),(160,8892199942721302167709),(168,3579078221848289452046),(177,85768416796697),(179,8228112648619571208256),(184,9445854495652739219637),(185,7084252339176946802719),(189,9445818439364641104032),(193,7121285486749087408281),(202,16242229462),(207,222104838832168),(213,1982678),(214,1753270),(223,9298276039460818215095),(224,1094475326778867880),(227,8265105217604838694970),(228,5111746641952184954783249705738399),(231,36271648864101102483046444),(233,73148498444745167527592086),(234,15503646766),(237,9335178534260957520045),(241,79171347030047),(243,138552827887740),(251,633883637795520631962464485536),(260,1121502422369714342),(275,136903627317398),(276,623992510003897286895822299166),(287,1982551),(295,5801338663746843266007961497813024),(298,14967070750),(301,1080969475564880016),(302,77380550735878781025435864),(310,77378373745326065871814816),(313,16644980950),(314,76171513983568989845381297),(315,126458468679770),(317,9150666051477053038767),(318,5829873772406635765784),(320,114859759342597481028821024),(326,9445602261084029583505),(335,8228090130622240235674),(336,15503974566),(337,136355549724784),(339,594281947880267333963476230187),(352,1058468520529338522),(354,1753143),(356,5756032705081943482384),(358,8929264569304701395113),(368,138555244347513),(373,1884281),(374,1139516820879220896),(376,5192910935131994583077511188709528),(380,86742825904327642453377050),(381,2031846),(384,77378373754329416835858592),(387,7010609527556329087130),(388,75564874335441879613931688),(389,8265123232005697019962),(391,141300197679151),(399,534855083744680076031412084872),(400,10551803339584254976022),(401,126458199769116),(402,1842040971433844776),(409,104576326562183575138156550),(410,139100906021032),(416,77378373754333815083737245),(419,76472675473257231524511897),(423,1135012671898730652),(424,9187347846252058771629),(436,77380144655275140125556782),(437,1053921483749416976),(441,64684541940893619173179544),(443,869298094524989600),(448,1080963972637270070),(449,15906078861),(450,220457719136328),(452,12322934004626560786446),(453,138542827675707),(459,76171514204247570341306537),(461,5192866369290580309388714533339310),(464,14508844018487257410519054),(465,36271648864101102147436584),(466,75264524470952838343073969),(467,1040432681274695830),(469,136355146186839),(470,37480722275694266527842348),(471,37782510941182860168790047),(474,1504261105521393734),(486,139103322218524),(488,2031830),(490,133603280773303),(495,15436791990),(496,1121502422705299616),(497,2031731),(498,139104932847730),(503,136351925583930),(506,8228117154968917844127),(514,1139547611231748280),(516,9445827469656257446063),(518,1117015863091470423),(519,8228117154419027738777),(524,711654512695975969),(529,1139547611231649980),(531,1117014767741444279),(533,106394622792095407274688544),(536,146091433479693359695507202062),(538,131956361527402),(543,1139547611231617208),(554,8855401009271242760281),(555,141304023318763),(557,76473745573595479300038825),(559,12765628837499559469085),(560,77378373754328867147088029),(578,139104932995265),(582,1121530463808970936),(590,1491059),(596,1008926170479853643),(619,77380403125894093647249576),(621,9298212975316300472413),(623,13355929156955450859567),(624,32342160285460896812359702),(628,9150639005139001606187),(633,348491019439547504847466161845595440341038),(634,309519165923789306921090285597),(638,13429788193594314203180),(639,77378373754335464955158688),(640,137455128633517),(645,13614161041142954975246),(646,76471679376112044857458838),(653,9335178535360469106861),(655,13577366650333239771216),(660,9445872513348709834933),(662,130307833077937),(664,8264843959342521901081),(670,9445602263284059414556),(671,9445602261634590695581),(673,1562817797959811164),(682,9445827471305323765950),(685,864774697848676383),(704,1121530462734844057),(708,15436529779),(712,1020099166546597742856454406176),(720,1121530463808970968),(725,8855504605810728960144),(732,633883637684822153122167513255),(736,10603585551),(739,9335047902930104754333),(744,1139547611231781084),(746,589326562015785360112594845871),(748,981870484633411611),(752,138553901891708),(757,139104396099819),(769,213856219643910),(770,702645114417979425),(771,5030594719710176757986098612936719),(772,213308745809960),(773,1121518367435841689),(774,224851335921670),(775,224853617901608),(777,3023169),(778,166581380890638),(779,3547451),(780,1491065),(781,869295894763380881),(782,133051511152670),(783,8892199942722040340625),(784,4908912633932614966774942991237288),(785,708174246322318525155549347952),(786,3350797),(787,3481873),(788,1004408831118352529),(789,3547409),(791,3350805),(792,15975880285150402314271),(793,3449113),(794,77378373754331615590588561),(797,8301904132363603320985),(798,73147022687203772742361257),(799,3023135),(805,218256548134952),(806,5192920855579189036321753791889576),(807,216059672625224),(808,136905506611381),(809,3187043),(810,1071952929924309134),(811,3186983),(813,136904701305001),(814,3186987),(815,3350827),(816,1445681871819456550),(818,3481903),(820,34155991687194967395319822),(821,3350833),(824,9298140884736309698590),(825,136353804419100),(826,12013764757),(827,3383611),(828,8892199942722308800657),(832,77378373754336014710988969),(833,3350845),(834,11585118260681968443421),(837,2031798),(839,3547457),(840,3187015),(841,136904701632681),(845,222656742391880),(846,224306009833544),(847,619035913110468662295442735260),(848,179775788908616),(849,436897544447148049),(850,1139544309341053111),(851,73450729886136926427553966),(852,3383631),(853,3481935),(854,8523265060698026549423),(856,11585118278274758623261),(858,32342160285446053338259470),(859,2842945),(860,2842911),(861,3514715),(864,11806208973589243494429),(869,4169450606599229636640),(870,309517351944471313702795296782),(872,4169446095848346984465),(877,139101174456498),(878,3416427),(879,2974049),(883,2730433392477196206094),(885,9445858998152788164798),(887,9445602263833748152473),(888,8781505966930541256846),(889,4612172466017123393565),(890,137455261884467),(892,3416435),(894,36272091640008665385730100),(895,76473745663680668939780263),(896,8523238036351483216022),(897,12765709907790410276893),(898,118209782145054),(899,3449209),(900,76473745663680668939780273),(901,75264524651099022461124785),(902,85768416796703),(904,3416445),(907,633900564749477784462659281046),(908,1121529912844804277),(913,77378373754336014106886289),(914,5192893617573114441517752913297552),(933,9298163401634934923350),(970,3383583),(974,10551803340134145040398),(984,2398328957001978265617),(987,76473745609628124609700009),(990,111234457600773039487164461),(1021,118761685704857),(1043,16242229369),(1044,1504255606821888014),(1056,2629919),(1057,77378373754333814949413021),(1058,136903627563161),(1061,1292568830941724704),(1062,8264979067335235330075),(1063,3383599),(1064,12986944725439260139551),(1066,136354878406714),(1068,8855473062466563088465),(1069,855784544581132339),(1070,136355549921511),(1071,9445602264933125718176),(1072,3547423),(1075,348491019459827438268807662486299233149108),(1077,11806425149669892284448),(1079,138555110088927),(1081,15436791929),(1082,16644882646),(1083,10551947470165694996494),(1084,86441775180659589822799886),(1085,5801348568476083368658189708288032),(1086,16644751542),(1087,133605629599925),(1088,11142315338119512449038),(1089,616568195125877223662843969680),(1091,968374535870169230),(1095,19647258443766438262210586),(1098,9150639005135377129515),(1100,19647258394216945615552526),(1101,37782916796570231252451357),(1103,3514721),(1104,2892097),(1105,1445708812874547232),(1108,2951812344557387202574),(1109,1292586425543950368),(1110,4169297444074959347729),(1111,3383643),(1112,2892123),(1114,27808651491857247890653210),(1115,3416379),(1116,2580767),(1117,2031671),(1120,5192920838652308857113610638590108),(1121,16980517099),(1122,76473782453560183721664672),(1123,8781690615065556156591),(1124,1094497317682512040),(1126,138555109851260),(1127,117660630564928),(1128,7896044218846057586715),(1129,9445858996502916423855),(1131,3547439),(1135,8523251546600273993878),(1136,3514655),(1141,106114953126063),(1142,213310893555784),(1143,633901771793504321392531013792),(1144,136353804664890),(1145,136353804435486),(1146,8855491099955487432747),(1147,1126006022265520301),(1154,136352328237120),(1155,136354475720800),(1156,1085473625686343855),(1161,32340979549720044529565710),(1162,3416411),(1163,8855148803289835233310),(1164,2744607),(1165,2951794321361710825486),(1167,8782877617357913024862267493269518),(1168,132506654728361),(1170,1121520015226888345),(1174,127558852468911),(1175,127005875363982),(1176,1134992872366907451),(1179,708177872841491411418101317646),(1181,14508844000472858901004302),(1183,138005152481459),(1184,8781519474430888452238),(1185,8855274904080005603375),(1186,8486340030308973068315),(1187,1126006022265561269),(1188,3481969),(1189,1135030266030686301),(1190,1126030764498460845),(1191,711652310518341665),(1193,75564985024913521260249265),(1195,67103315944334965215543449),(1197,9298010295746184970396),(1198,19647258443769736931311642),(1199,101716906614956),(1201,15571149023),(1206,5192920853159529390969101281992860),(1208,8966203116540554387646),(1209,3121467),(1211,9150422813660022513722),(1214,1116976276310319127),(1215,77380587633871626241056955),(1216,1080943079768596527),(1217,14020088508102268911676),(1218,136355683368976),(1219,13577366650333239574576),(1220,77380440032886443281416344),(1222,9445854480806110961833),(1223,995415377369866427),(1224,1121520017173307542),(1225,136904298971351),(1228,9224466516030382334106),(1229,69520245219352135872135336),(1231,1004408832326475930),(1234,1139548159779520731),(1237,1153058410180837545),(1238,133606502392039),(1239,711654513232846881),(1242,10551929440923711389721),(1243,1071983717189574807),(1244,16308986039),(1246,130857387352239),(1247,4612208486017445355549),(1248,9298280541963685781712),(1249,136349643104280),(1250,11806479192865420607517),(1251,633901471628318969759840788630),(1252,136355684155504),(1253,13356005721448725102666),(1254,77380440019383342121746608),(1256,10551947470165694996502),(1259,12765628834750780399645),(1263,29319698112917294823981070),(1264,7010591510958326554793),(1265,10551803340134145040406),(1266,9445858996502916456631),(1270,12765709902292852490266),(1271,1562802403186245664),(1273,67102393467516392284758158),(1274,3579064711052293357600),(1275,29319698112917294823981078),(1276,1657386792527921249),(1280,126455716888743),(1284,1139541562508189883),(1288,9335178530961349116092),(1289,9445602264931715489841),(1290,77379849507373809331937440),(1291,77379554359468630784540825),(1292,14899929177),(1294,13577312604388260847663),(1295,9298212957725321977899),(1297,1562802403186180128),(1298,10551929453568162258970),(1299,7010587004059560231062),(1301,9445854492903893303465),(1302,16644980966),(1303,1126036812349235381),(1304,37783212016548400826384464),(1307,131957033582759),(1308,940911810296795772580843454524),(1309,12765561280205473407007),(1310,1117015867790123191),(1311,138555244347635),(1312,1418702609883824188),(1313,9335178533710866383036),(1314,1121528814205984976),(1315,8781519478279716069545),(1316,1288047087694594065),(1317,2951794321361710825489),(1318,1121530462130938039),(1319,136353804320784),(1320,1753209),(1321,1292583676697788442),(1324,1292568831210225696),(1325,136354073329754),(1327,34155733468806181718056982),(1329,5192891128091365998974315441422480),(1330,1085473625619144864),(1331,4612203982417885093917),(1332,34155991687204313848217632),(1333,12765709898993713274909),(1343,131956831314032),(1345,16309379303),(1348,29319845686869884500394006),(1349,15973802089),(1351,1094477526137757862),(1352,65288783471745004876275848),(1353,13577862111163839021104),(1354,27808651527870649867649046),(1355,36272091640008663774887976),(1358,77380144655278989221560465),(1359,963870386016215063),(1361,9445872510051651666110),(1362,5071191717802530696739112820801711),(1365,12987070831177098764368),(1368,9445872507302671253677),(1370,11806479192865622130720),(1371,11806479192865622065184),(1372,76473745650164369345388712),(1373,9445872505652396908717),(1374,1139547609687875765),(1375,626473226671208251843551854765),(1380,9445854489604351516841),(1384,10551785325185745502233),(1385,13577366650333239771233),(1387,9445602263284059603117),(1388,73450729886136926427529384),(1390,1121528814004191399),(1392,34156139337730741036646417),(1394,14020088512500852293692),(1395,1842034374364004401),(1400,130857387212905),(1402,9445602263833278406813),(1406,1661881594719895584),(1407,12987052816778589241376),(1411,10551929440923711381518),(1412,855785096552431667),(1414,227808473021290068920909422617),(1417,77380550735878780488188084),(1418,73147022687203772742402214),(1420,67102393575606632236392590),(1423,9445827469656861687998),(1424,1657386792259428400),(1426,136355549880497),(1427,1585329197751697440),(1431,309514329630138468605683433504),(1435,1824007878944710662),(1436,9335137999664952508592),(1437,11806208973589042167833),(1438,1819489987075645487),(1439,1126021967331680415),(1440,1126004372998103194),(1443,8892402604704668164238),(1444,29319845736440270149992480),(1450,5192893616968061177342287737397388),(1451,77378373754333815150731409),(1455,1558304301117038618),(1456,10551947455322220896270),(1457,9445858996502916456623),(1459,309519165923766777377276010522),(1461,86446239585456102966550542),(1462,137455262449846),(1463,137455397134517),(1464,18438037404183536125165574),(1467,130857387344046),(1469,11806208973588706598929),(1471,77380440032895240448180392),(1472,133605361139894),(1473,9445872505652531151023),(1480,16779190507),(1485,96718677547955175890878481),(1487,8782753831213441218925957663285290),(1492,139105000169715),(1493,86871082655759),(1494,1657386792259026961),(1495,3579064711052293046286),(1496,4169401058205691543566),(1497,8855274911783164182555),(1498,12987070831177165439005),(1499,119861130215514),(1502,15973834939),(1503,7010609527556127752346),(1504,77380587624863328481271981),(1506,1085471975613522086),(1507,9335101944476365955244),(1510,15772115119),(1511,1585329197751664672),(1514,122060220588191),(1515,14429905055),(1517,14429708342),(1520,1504261105521393678),(1523,122060489056410),(1524,1135026963334570077),(1526,1139547611231781052),(1528,869298644482097320),(1530,9187347847900856393888),(1531,8633787863964255625246),(1534,16376553707),(1535,77380440032895240448180391),(1536,5192920855579189036321753791889575),(1538,8744797145060078903469),(1540,1139516821147680944),(1543,67405621298821952274096294),(1544,76171514199768713148104873),(1547,77380587633871626240958621),(1549,136345415245849),(1551,1121523865061171383),(1552,15101321246),(1553,103915929870504),(1554,1117015867252736089),(1556,77378373754333265327890592),(1557,1135035757280059467),(1558,9039760381214232846502),(1560,123708011454494),(1563,1139516820946280621),(1564,130304812941480),(1565,5192910949639104422957210400055469),(1567,65288783417701809146462352),(1570,9445858992654625783983),(1571,16980582643),(1576,100615985487958),(1579,16712081639),(1586,1085473625820487822),(1591,9445602263833748349104),(1592,633883637795520631962732953768),(1594,824257699600760999),(1595,71938096854076145192525996),(1599,633900262407324405263133704367),(1600,15089576277628300705802),(1601,633900564749477784462659281063),(1603,1126033509787689111),(1607,12282224726),(1608,9150666055327893749926),(1609,15503581350),(1610,7121168378859754864656),(1611,7121168378860896133150),(1615,14966579296),(1617,16106922065),(1618,1008885488952279121),(1621,9445827471305525125310),(1622,100617059360870),(1623,67102393575606632236400793),(1628,15503646895),(1633,1630361895557619754),(1635,71938096822548198350635152),(1637,106115557187752),(1638,9187564022332975931565),(1644,9335137991417541386413),(1650,9298276039460415545527),(1652,9445602263284059594925),(1654,7121294495598079500455),(1655,16779141295),(1656,1085471975546167438),(1658,7121285486199533084817),(1661,633901773822880387468403105972),(1665,42540427928838440158665487058615042220),(1666,1126031864211808428),(1667,1121520016837296279),(1668,1135041808822624435),(1669,42540427928838440158665487058615042225),(1673,8523251547150365376687),(1677,633901471628318974707039109289),(1682,16175136999),(1684,9445827471306397565118),(1687,2031858),(1688,123159933321309),(1691,711654509138894875),(1692,6862891406993494630427),(1693,7896044219949998620695),(1696,1008885483583037465),(1698,225322920576877649162462814222),(1700,136355684024416),(1702,225322920576877649162462814225),(1709,1121502422705299632),(1711,11806425149670160719904),(1712,8523400165938068603055),(1716,77378373754336013972668561),(1719,86441553675605619815735313),(1721,1837537373954220104),(1723,309519165923789298674753200160),(1724,1071983717189583020),(1733,8781505959783715618831),(1734,9445602264933125562521),(1737,5111756537009870926571554578071694),(1739,15772475558),(1749,29319845686869884500394001),(1750,633901773859778372620124618904),(1752,14020088509750865256508),(1758,7896026205551489368087),(1760,69292378575947752997978706248991203359),(1763,12765628834750780629023),(1765,5192920855579189036321753791881383),(1766,11585037196439035723823),(1767,9445872513899807842485),(1769,34156139337732941200875552),(1771,855787845331624102),(1773,10551947470166701637663),(1782,1360113478899417105),(1787,10588994101595125514272),(1790,1071961176731140142),(1792,102816619585650),(1793,119855156830301),(1797,2031703),(1801,1445673074652561422),(1803,8855419025868774957083),(1804,16309280946),(1808,102816619585623),(1809,12550856791),(1815,11677196303),(1817,1491031),(1820,1121528813870096557),(1821,1925343),(1826,131951059804241),(1828,8892371079507813466287),(1832,8781505959233825415310),(1834,1288055334098952214),(1842,1139533313822048429),(1846,1884275),(1847,1982694),(1852,1139533313822007450),(1854,16376553695),(1855,1982567),(1856,34155733486830477442932768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577041 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x191445b86650005 0x11c6b780038c82 0x2064404873101e2 0x62c0c387c50f0e) (w 0xa740a481c90202 0x12bc1ab89710a76 0xd2080c797001e 0x49c5d58229020e)) (q (w 0x147414e80dd0106 0x25c407484af0a76 0x144465581010f2e 0x3c4001403586ae) (w 0x2f5407d80348007 0x6fc0748cab0202 0x4c4b8807d0a22 0x4e037842706ae))) (q (q (w 0xd61ab82d50c79 0xd5c51685d509e5 0x144c123820b084e 0x91c724806f0026) (w 0x4e1ab806f0026 0x2b5c36d82ab0801 0x16bc4a38d031a16 0x27844cd406f8662)) (q (w 0x38430383a080fb 0x1e5c27487750e76 0x3a62d489a481bb 0x20dc39d822f01b9) (w 0x57c39040dd8f2e 0x3ee083827d0eba 0x2502080c33f18dd 0xd5c614410780aa)))) (q (q (q (w 0x57e17681a6824f 0x6fe40b856f103d 0x1e120e1cc37034d 0x188a0e4cd370bb2) (w 0x1143cb41cd8316 0x4fe09f877c8453 0x144120c0031bb5 0xdf43528d0a84cf)) (q (w 0x9e617683570662 0xcc3cc85770f3d 0xd5c05386a500de 0x1e42037c01305f6) (w 0x8bc218427d8c3a 0x27242b689850ee6 0x2eac0f4827d01ba 0x30c41840dd8f2e))) (q (q (w 0xbec05387bf01ba 0x6440c5814906ae 0xcc114817f0026 0x1f0a061c06f0f2e) (w 0x1d8439386d1134a 0x16a43e587c90efa 0xe744d2878481bb 0x1e3464b89171152)) (q (w 0x5fc0c88bab0b52 0x1764047872e84fb 0x7a413e8267101e 0x2eac29d818b0292) (w 0x1b8a047c17f0322 0x13ec26481af0cae 0x2eb42918211002a 0x199452581e50732))))) (q (q (q (q (w 0xf2c6a688ad1292 0x1cd40788645045e 0x20b4418878b0ea6 0x3a4047880d10f6) (w 0x1e5c0618bab01ba 0x62c0c7819100de 0x16f414e814902fe 0x4c17d80a7095e)) (q (w 0x35a2037c22906ae 0x14b4508408f8686 0x119c1a284a306fa 0x52c0018b6a8187) (w 0x1d243c087e900a2 0x20c07487ef0eca 0x16a45ea87bf0186 0x1e5c0198d2f0a76))) (q (q (w 0xa74114806f04f2 0xbec1ab80a7095e 0xd408c40038026 0xc28c8aa31412) (w 0xe00982fb06ae 0x14441ab8aa31a5d 0xe00982fb0006 0x4e001830f0f2d)) (q (w 0xc3008a3d10e9 0x4c00185dd137a 0x156c4a7877e8027 0x1be0b787488067) (w 0x5743c040838fa6 0xd9465740a78fa6 0x37602989f28187 0xed2074c3651631)))) (q (q (q (w 0x2b43f34119878e 0x9f6330836e835f 0x1492142c68f10d5 0x1634142428795fa) (w 0x8b424582870d9e 0x1494309886a850b 0xa46116858b0b1e 0x5120b9c1730efd)) (q (w 0x1634292414586ca 0x5743ae42e586e2 0x26620b4c17302d2 0xbfa0b9c35d0b6a) (w 0x216c17e42f7862e 0xc0e346867d06da 0x1c9a182c25f1b99 0xc7a164c36d0592))) (q (q (w 0x8b4290430f85be 0x27e04f8dbc863f 0x1021c7c41b0fe9 0xa4c04941ff83fe) (w 0xa4e06880d70127 0x20fc41b8b670ee9 0x2d7c40a43a99062 0x13c437943b19066)) (q (w 0x1d8c3eb87dd0fca 0x13843f443d98fbe 0xf7604a87810fde 0x109e0ac814f0e3d) (w 0x1ae4218c0f10865 0x2c343c3443393a2 0x1ebc40c874f0952 0x1d3c6a087868873)))))) (q (q (q (q (q (w 0x284c4c140d581aa 0xe7469b88b48883 0x1d1c0a5877e8953 0x55439f44c78ec6) (w 0x39c18e88b48993 0xb8c29f40e7873a 0x203c6e3878c899f 0x1106220898689d3)) (q (w 0x1e041ee81550fa5 0x1d2430c80af0006 0x11a41c7841b083a 0x16d41fc84010f7e) (w 0x17942ed85a90b62 0x7a40734003888a 0x12a60f484a881cf 0x1682275c51311a5))) (q (q (w 0x94c5fa44f38ac2 0x14ae35c8b5e89f3 0x28e2296c3c91b55 0x15f43f6453f8576) (w 0x15662be87ac8aaf 0x170a269c4d31591 0x2b4a2c2c2fd0dea 0x260c38a89491516)) (q (w 0x208c2be87b28b0f 0x13c42a18b5e8b17 0x163645b8dc08a87 0x2fdc3c645a18c82) (w 0xba44c68bf48b7f 0x288c51d42e98bfa 0x53c26445d582ba 0x10261b184088993)))) (q (q (q (w 0x1caa014c0291035 0x13c426f46078096 0x18461e3880e89bf 0x272a274c4e91059) (w 0x1564405461d873a 0x5744f78a3a8ab3 0x18b62be87ba8c47 0x208a31cc3631889)) (q (w 0x53c3c340e581ca 0x5a60b487d90ed6 0x1c8a323c14d0e55 0x52406a864986b2) (w 0x9445fa442b8856 0x22dc18b82fc8caf 0xc841bd86410fa6 0x25415782ab0e92))) (q (q (w 0xfe4200841d0936 0x1d942e785c908e6 0x3c412f846d08d6 0x1fa41f48c8f0f02) (w 0xc862398992855f 0x188a234ca3f08d2 0x29c1ee83fd0806 0xfa464787810fa6)) (q (w 0x1fa43f7839d0fd6 0x10ac1238c7e87bb 0x1b0c00786ef0f2e 0x1fbc5af88af07ba) (w 0x1fac2f485ed09c6 0x157c2e48467147a 0xabc23485cb0b9e 0x1524647878101e2))))) (q (q (q (q (w 0xbd43f48b6d0aa2 0xabe001844507d2 0xf763b281610e91 0x13243a081610eb9) (w 0x285429c4161898e 0x38c568442b89ae 0x1d643ba87910f72 0x11b62898b6288d7)) (q (w 0x20b43c68e170d99 0x135e1af830c898f 0x255a295c52b0259 0x17e4269453988f6) (w 0x3d41b0853889a7 0xe741e3882c8a73 0x374a2e4c3bb0772 0xa441045bf8b7e))) (q (q (w 0x60e17381828053 0x19660b782bf1d01 0x5963ae81650e41 0x19861b080ab13e5) (w 0xff2336c1d90e11 0x26e430c466f8852 0x11a42a4855f0fea 0xe00182af0f7e)) (q (w 0x2b920b2c42702c9 0x2572157c2fd12e6 0xe9c15c82bb04be 0x1dea15cc1b706c6) (w 0x9c204fca9f013e 0xde414581a7065a 0x1e2c254877c884f 0x1ad43b044698f0a)))) (q (q (q (w 0x110a33dc7c30f92 0x125c2d2467f81fa 0x1a5623983f88d13 0x1f0435888b916c1) (w 0x201c3fc87670f06 0x4ac4e88d388d2f 0x1a5634a87e68d33 0x4ba34fc5e50d3d)) (q (w 0x7e41d146a58092 0xf21d1c5250a46 0xc9c2e1403d8bf2 0x1ad62d78abe8d67) (w 0x1a7206ec36701b9 0x2ad235fc411082a 0x1a92366c8771082 0x30b42d246d9812a))) (q (q (w 0x1b6415b46db85a6 0x19a437b81a910c2 0x2dea334c051175a 0x122236cc0e11c26) (w 0x1832371c3bf0892 0x144c5a346ef812e 0xb4c616848c8de7 0x8360e2820c8deb)) (q (w 0xbc00881c516e1 0x4b4108820f00fe 0x9fc43088d7025e 0x17e428889cc8023) (w 0x1fe2dd89e4805f 0xbe5228201005d 0x7160f48ab709f5 0x32142c2910509))))))) (q (q (q (q (q (q (w 0x441b7400d841a 0x332008c68f06e2 0xffa066c68f11ae 0x227c241420d883e) (w 0x176c2f3837e8523 0x120e2fb897e87ff 0x17b42ef82d7142d 0x1c4e48a843689f7)) (q (w 0x187200dc01b0fb1 0xb4415a461d8dbe 0x11c43f442d18bda 0x1ae635c84368dbf) (w 0x22d238ac4730fcd 0x7c417f471b862e 0xd8c5c1471d83f2 0x1cc61fc87e68e47))) (q (q (w 0x1ce61db89191491 0x1e043a0c0490e55 0x3c435c88768e8f 0x1d5e02182208eab) (w 0x29a2294c5f10a51 0x62c4214773845a 0x26d23bbc5ed0bbe 0xfcc095477982aa)) (q (w 0x119c0c588c487e7 0x1d923c7c5ed0bca 0x6aa3c8c7ef13ae 0xb54340479988e6) (w 0xc24340c5ed0bbe 0x177c67485ed0bca 0x62c06543098656 0x1cfc04e86a48197)))) (q (q (q (w 0x5240c8818f0e3e 0xcae2258486831f 0x19ea3cdc5af0bad 0x15fc3d9430b8616) (w 0xb8c0b8479f8ffe 0x1e861aa837882e3 0x250a21bc39d086d 0xa9e1088213054e)) (q (w 0x1e8e2d8831d0b09 0x6f239cc0490e71 0x16dc27641bd8caa 0xd8c46f45b78a2a) (w 0x1f8c0a787748cab 0x177c2fe80128f57 0x156e2ad87d88f77 0xb641f0827506fd))) (q (q (w 0x1f3645c868484eb 0x177c1b18ccb18e1 0xc2616783088faf 0x33a411d832d1549) (w 0x17a42f285df06c6 0xc4e1898ae68fb7 0x184e6af86131439 0xc323eec977179d)) (q (w 0xcee07a833b06c2 0x17d423381850945 0x1f86023893a8947 0x19323fece7f102d) (w 0x3142326c26904de 0x9bc73748039c42 0x203615885e90986 0x1fac3cb815714bd))))) (q (q (q (q (w 0x100c1c787f10a32 0x1cc462b84c30e92 0x15dc3f687e7035e 0x160c3c0880d1cfe) (w 0x9bc3f982b1012a 0x4443cd41af9006 0x302453185ab0326 0xce42ef8485133e)) (q (w 0x131e263880e8223 0x1d3c3c381550ab5 0x206c014831e8ab7 0x115440d40298fb2) (w 0x20e411687e4863f 0x19c6338878688ab 0x1e6e7228ca51035 0x1dfc3c986710b7d))) (q (q (w 0x346a2dfc78d0f0e 0x1c046e5467185ba 0x1f54239801a8fb3 0x19c43ec82b68fab) (w 0xd7413781a705ba 0x267a338c1af04d2 0x743f547d9826a 0x28b23f2c7db0f2e)) (q (w 0x17a415482d91922 0x179413781db0342 0x33d40888cfa8553 0x177c1548ad70402) (w 0x684134826f0bda 0x4463ed8005065a 0x2f0473c813504f1 0x4d62f281db0bbe)))) (q (q (q (w 0x44409a87d907c1 0x446137832d0fca 0x64c2b385c70905 0x1e842868cf5035e) (w 0xfd416a800506f6 0x177c19881a70d02 0x9a413785ed0bca 0x291c0d341358222)) (q (w 0x9a40edc5ed0bd2 0x1e5c00e8d4884d3 0x4d4088826f04d2 0x177c08881350ce2) (w 0x8a41848c74803b 0x17b415985e511ee 0x254c3eb4111803a 0xb542f685e50fb6))) (q (q (w 0x7600e81110452 0x373c1478d61104d 0x177c2f285d30ac6 0x177c2aa80028223) (w 0x164a001c5ed0bd2 0x1b1c0db870715e2 0x154c2f4848710e6 0x23ba09ac1c30576)) (q (w 0xc61281350292 0x4442b381c305ae 0x1a042e985d7088a 0x4462f685e50bbe) (w 0x4441a1833f03b5 0xb542a4863c8223 0xd0c2e6833f034e 0x341209ac5ed0bca)))))) (q (q (q (q (q (w 0xb3c48485e90bca 0x44409a8681034e 0x30141754135803a 0x4463fa8111026a) (w 0xa2c16880a90831 0xdec1bf88c1048a 0x5242f685df05ae 0x19246c98b56826b)) (q (w 0x18144d7824500a6 0x17b42f485df026a 0x4ec37840538292 0x17a42ef837f06f2) (w 0x21d209ac23b0bda 0x1fca09dc21b036e 0x179417041c3947e 0x1e5c088c1110fea))) (q (q (w 0x524230805284d3 0x26f2029c5ed0bbe 0xf1c41c42798bd2 0x20aa154c5c30912) (w 0x11dc2bd832308ba 0x154c1548be90e96 0xaa60db85df1906 0x12243a583ed0771)) (q (w 0x177c29a83bd0916 0xb4602182050bd2 0xaa2170c3c7063d 0x1aac320871105a2) (w 0xd043ca86c30c8a 0x30dc02983110bbe 0x86c378801d05b2 0x8ec2f685e91ab6)))) (q (q (q (w 0x1e743c042a98222 0x17a43788043026a 0x19469d42d18bda 0x2d8409787c308ee) (w 0x8ec1bf82d10efa 0x4d42f486f10086 0xc8a032c5df0bda 0x1d843ae8b6b08ee)) (q (w 0x17a4378804300ca 0x177c2f68341026a 0x30dc029821b036e 0x17b42f482d91ab6) (w 0x444154823b003a 0x1c5c51640538fd6 0xe9c03d828f04d6 0xb3c2f685df056a))) (q (q (w 0x44608887ea80cb 0x4d608887191cfd 0x15941fb80c71311 0x65210dc5df0a52) (w 0x9c40584770e32 0x1f1c41588590f12 0x914088821b026a 0xb3c3f5801d048e)) (q (w 0x5240328139012a 0x29340638424826b 0xde414c806510ea 0x17b42ef82cf026a) (w 0xfdc52682688273 0x4d41bc82990272 0x1fac10585ed0bbe 0x17a44de8065059e))))) (q (q (q (q (w 0x1ab45ff811080cb 0xdfc1bd8dd70532 0x177c167806506d2 0x196029820b0bda) (w 0x14e032805303b5 0x1960e8866d1629 0x3e37f800f0ff9 0x1daa088c0530451)) (q (w 0x202440c882101ce 0x131a073c94b0f8a 0x20e43b8878d00a2 0x38c1f98a6a826b) (w 0x1e0409cc8af0f2a 0xf9c54b41db8d0e 0x1acc14085c503f6 0x18dc387810b0212))) (q (q (w 0x15dc3c080e30272 0xdbc0e584530ae2 0x76c3e989c5064e 0x42e1e583b88213) (w 0x1ea209cc393039d 0x153a0edc57f1c46 0x10842d341fb8b2e 0x1efa10dc2df0bf6)) (q (w 0x9141bf41db83b6 0x15ec3f642698322 0xb4665c87a88553 0x9d2184c5fd099d) (w 0x9d63dd83e10662 0x1eec15b85b90569 0xc9e3828782863f 0xd5c1468c2306fd)))) (q (q (q (w 0x1f344f143938f76 0xfce4c8801287cf 0x1c9c3be8d3b0fc1 0x1d9c0238b0687eb) (w 0x11e3ae871f0e7e 0x10660c5834507c1 0x644146808f02bd 0x298a230c7bb06ae)) (q (w 0xfd2241c37f03a2 0x1eec4e344c79286 0xbb41c983e0899f 0x92c6ad439385b2) (w 0x5fc683424b8686 0x97c04a83e68a1b 0xb641ab8209056e 0x5c451b82088a53))) (q (q (w 0xdea0b8c7bb04d6 0x1eec1ab82cf1bae 0x11e3ce804684d7 0xb3e108866711c2) (w 0x11e09780471a75 0xbf421885411b61 0x190445b89150e22 0x1506225887701e2)) (q (w 0xe6c35383970c99 0xb643dd83571ab6 0x1594286825c872f 0x320c0db81a702e2) (w 0xc7c0d782b30362 0xd5c16c827519d2 0x6bc15b431f8f76 0xb641ab8209035f)))))))) (q (q (q (q (q (q (q (w 0x372c25c84ce8737 0x1ad2267c2d90f76 0xaca284c509034a 0x344a0d7c35d035e) (w 0x8b447a435d86c6 0x94417383768a9f 0x1dfc0a6872885cf 0x5ea0a6c1650ec6)) (q (w 0x1eec14641658bfe 0x4062fb810082f7 0xcea093c7bb024d 0x1eec065428d8b5e) (w 0x9d61aa82748197 0xd020c6c18d05cd 0x17fc1b442e786b2 0x23e2fb808e8677))) (q (q (w 0x1a221a0c47b0cc1 0x11e459f43558bbe 0x9a61ac826886d3 0x135a1acc3630c79) (w 0xd043f344798b6a 0xc9e62883268683 0xc3a26bc5ff12d9 0x56c296430f883e)) (q (w 0x15560a786d88a5b 0x10aa283c5090a0d 0x7c40e2442b8bfe 0x10e621c8808838b) (w 0xda2167c0fb059d 0x180413443698b76 0x14262f88dac84d3 0x2f3a2b3c44b0b0d)))) (q (q (q (w 0x88c6c545878806 0x44608880128b27 0x16e608884710025 0x1d9a2e3cc310221) (w 0x2d84239818b031e 0x26e4478418f8292 0x1c0c09982730f46 0x2334339845301c6)) (q (w 0x190445b89150e22 0x296c5278049031e 0x171c0c8818b0b72 0x1736088801308e6) (w 0x174e02180511bf9 0x113e228844f0d35 0x7c626e81f109f9 0x14ac39c83c5089d))) (q (q (w 0x13921e2c0e3073a 0x38ec009444f8bd2 0x12b40f88cc288a3 0x1b4c37486dd0ade) (w 0xe741e286410e72 0x1d9c3ff818f01c6 0x16e42b887f90e5a 0x171c0c8818b0292)) (q (w 0x4c23985cd0b7a 0x147429d84510222 0x1b9c1f88712831f 0x2d841ce81f18c82) (w 0x204c402883101c6 0x1b443ff43c58eea 0xa8c52786730ae2 0x11cc1e2819114b6))))) (q (q (q (q (w 0xf140c781490316 0x171c009847308a2 0x16e40a481110316 0x444009847304e6) (w 0x4440c885c70e82 0x4c23a8746831f 0x1bc41be43c58222 0xd5c12283010476)) (q (w 0x4c2f480430f76 0x8ee0c783c502f6 0x11d411d85c10f2d 0x69a11dc1110026) (w 0xd5c12b885f02ca 0x2d52180c18f0f76 0xb5c1808203040a 0xf3c12b867906fe))) (q (q (w 0x63c08887bb06ae 0xdf4102842a8603 0x30ec1be43c5849a 0x1eec1ab818f049a) (w 0xe744a681328857 0x4fc5b588f28267 0x296a09fc6af10c2 0x3ec09f83b70266)) (q (w 0x17942f4847308ea 0xef421580130f2e 0x23041be82d7078a 0x50408b8a65049a) (w 0x4443dd8357034a 0xc040c7823b0b72 0xfd416788f2822f 0xdfc13582230352)))) (q (q (q (w 0x1eec1ab895b06a6 0x63c08b833b0476 0x4c23a80fb08e6 0xd5c0fb83010222) (w 0x63c08b81650f76 0x5943dd826c81f7 0x3ec5f88117031e 0x3ee08b818f02ca)) (q (w 0x4c2099c40f034d 0x238447988f10bb2 0x6a404a82110cce 0x4cc1a9826b019e) (w 0x13ec16b837f0446 0x4c239847501f6 0x16e408887bb06ae 0xcec18081650476))) (q (q (w 0x5940af818f022e 0x69a067c18f022e 0x59408880cf0196 0x1b2067c117031e) (w 0x11cc139406d8f76 0xcb41ea80fb8026 0x2a3c07d41178222 0xb540bd81270906)) (q (w 0xd5c0368117034e 0x33c0c781110f76 0x137c549883080db 0x1b744a483cb045e) (w 0xa8c52788f10ae2 0x296c320864510ea 0x54c52740fb9caa 0x3ee4e1809d01f6)))))) (q (q (q (q (q (w 0x77443a85e90981 0xb5c1bf8a630906 0x1eec1ab87e701f6 0x33c0888473031e) (w 0x1e0410585b900da 0x9ea07dc11108ea 0x1e5c2398875019e 0x4ea07dc11101f6)) (q (w 0x11cc2f48357048a 0x18d208bc0fb0222 0x4443dd83570196 0x3ee0c780fb02f6) (w 0x12a4541805f0751 0x19cc2ec831d08a6 0x23cc43a8a5b11e2 0x33c088847508e6))) (q (q (w 0x45c3cb85b90b7a 0x11cc13980fb00da 0xbb4466405f8222 0x17c0888473031e) (w 0x5ec04781a680db 0x20c207dc18f06ae 0x1f9c52785710da2 0x296c151867301f6)) (q (w 0x16e403688cd11e6 0x44423a8473019e 0xdea036ce3b00be 0xd143c7837d12be) (w 0x63c3dd8357119a 0x1b4065805f08e6 0x192009c0130222 0x68c00982d906ae)))) (q (q (q (w 0x134420282cc80bf 0x17c032c01305b2 0x1b6190801280bf 0xb641ab8c471629) (w 0x33e00981010197 0x5cc23884cf00fd 0x25406d8e17056a 0x734097812d035e)) (q (w 0x4c16c87bb06ae 0x64439b80490292 0x2fb203fc17f0f1a 0x92c58a83790b56) (w 0x6940d08343186e 0xe6c16c87bb06ae 0xe6c06540fb8026 0x324c55c40cb8026))) (q (q (w 0x6aa088c0130346 0xa6452686510836 0xd5c1bf81fd034e 0x4c1f087bb05b2) (w 0x49e15487e6822f 0x45c174841b0cb6 0x1e2208bc01306ae 0x4c63b6882b07ce)) (q (w 0x1d9c40383e70f05 0xad2099c1310af6 0x4cc12f813b8a1a 0x5fc0a482d906ae) (w 0x45c009841b0316 0x1e0c02486968267 0x15ec3a8413f8e5a 0x15ec3c44141813a))))) (q (q (q (q (w 0x151c21d813f0282 0xadc12f8dcb17fe 0x125c0998095056a 0xb641ab841b0936) (w 0x52400989250f76 0x45c0c5819102fe 0x7741a98d5a8267 0x97426a81710342)) (q (w 0x4c16c87bb0b4e 0x1d4404e8130827f 0x62c099813e8263 0xdca099c7bf022e) (w 0x4fe00982d906ae 0x1fcc2a98a67137d 0x8458f8a4d101e 0x23d409f84730836))) (q (q (w 0x1e5c34282ff04be 0x14a432081b7116e 0x20e43c68bb3063a 0xd5c3b887cb039a) (w 0x52400989250f76 0x4cc08b818b02fe 0x5066188116827f 0x13140a9c1a9097d)) (q (w 0x1e5c1178669059e 0x1b40a080491972 0x4c49282d906ae 0x62c0c8817f0292) (w 0x4fc1e58133022e 0x299c218413f8f7e 0x2c7c39787f308a6 0x19941538e3b0042)))) (q (q (q (w 0x247c3ce86bd0c8a 0x6a40db87971756 0x1cf464a80e10a52 0x4cc09f871f0e4e) (w 0x4c23f87bb06ae 0x62c0c8817f0292 0x6443954021822e 0x16d447b4133822e)) (q (w 0x220c2b48d09034e 0x6dc0da87bb0b46 0x4fe00982d9035e 0x23843768bad00fd) (w 0x62c1088667109e 0x4fc26281330352 0x6bc0db87971756 0x64400982d90042))) (q (q (w 0x356a03fc11702fe 0x4ce009835117e2 0x6d4099822300fd 0x4c16c8021035e) (w 0x4c18f839680ff 0x2b2203fc07f0042 0x4cc33881d70276 0x6bc03f8375065a)) (q (w 0xb641ab81170042 0x2b22010c7bb0026 0xd0c0d381d70a1a 0xdfc06781011ab6) (w 0x8460487bb06ae 0x6c40e9801305b2 0xd0c06781a70dfe 0xd5c6ad81011812))))))) (q (q (q (q (q (q (w 0x1fe009802105b2 0x2ae40d38c370c41 0xb64384835700be 0x30dc50040cf8026) (w 0x2ffc0e88565034e 0xb6403f80cf035e 0x1fe00980210f76 0x126c50484b90b4d)) (q (w 0x6442d58a110926 0xcc42d781d1036e 0xb643dd81af04ea 0x45e03f80210026) (w 0x16ac3c18bed047d 0xdd42638bab059e 0x24940a4817f0322 0x17c11180130832))) (q (q (w 0x45c3cb802100da 0x1b41c98a6280db 0xb643dd83570352 0x8408b805f0026) (w 0x3ec230825880db 0x8408b805f00da 0x6dc08881a680db 0x17c03680fb986e)) (q (w 0x8400982d9022e 0x1940d3406d80fe 0x356c0808c090686 0xb64010807f00da) (w 0x3c06540218026 0x69c03280210f2e 0x30240808d5b0686 0xd62007c01305b2)))) (q (q (q (w 0xd0c0d3800f188e 0xb646ad81011812 0xb6407d400f8026 0x3c067805f0026) (w 0x8a202fc0210452 0x8400e85ef042e 0x4c16c81af0f76 0x17c1ab85af001e)) (q (w 0x760108228801f 0x219c01a828f16fd 0x3c16c87bb06ae 0xe6c104801d1972) (w 0xd5c10c40358026 0x1540c3876480bf 0x17c0a481371136 0xf1c27888eb06fe))) (q (q (w 0x1fdc3df87f10fde 0xd40b884090fd6 0x1eec1ab839b056e 0x32e4007801305b2) (w 0xd600e802100a6 0x1efc3b283c709e9 0x1fac3fb87f10fde 0xb9c67488c10292)) (q (w 0x1eec1ab8171034e 0x6c4007801305b2 0x740108cb9006a 0x2b84201825c80bf) (w 0x1fc43f7872b09e2 0x88c12287eb0fee 0xa641f083790292 0x3c1ab805f1802))))) (q (q (q (q (w 0x32e416c87bb17fe 0x7401a80130042 0x145c6948e6e801f 0x840298cb9001e) (w 0x3e00e87bb06ae 0x6bc0078ced1211 0x76114801305b2 0xd5c03e870b1a49)) (q (w 0x86007801305b2 0x3c12682530381 0x14e22e852c806b 0x1e0c396876701c2) (w 0x14c3b6405f900e 0x20ac4a287890e66 0x15ec02f87c080a7 0x19c0c9830f00a6))) (q (q (w 0x1bc4102853500d2 0x144c24281a105ce 0x1eec1ab837f1212 0x1143cb82471972) (w 0x1fac00982d9003a 0x2ed43b24053801e 0x4bc3ca86c30fee 0xdfc0a48485064e)) (q (w 0x3c0228797048e 0x25402187eb0f76 0x4c16c8357056a 0x17c1f4842480bf) (w 0xad45268403018e 0x12141a9807b0532 0x1e5c123837f1212 0xb641ab801d008a)))) (q (q (q (w 0x14c00787bb0026 0xcf408381a680bf 0x144c1ab805f0c3e 0x3c02287971212) (w 0x874029801305b2 0x1143cb82470a26 0x1e5a029c357001e 0xd5c007804518ca)) (q (w 0xad403d872480bf 0x5dc26b805f026e 0x24241bf805302fa 0x1143cb8513048e) (w 0xb643dd8357003a 0x76009800f090a 0x9a41bf817f00a9 0x7400787bb048e))) (q (q (w 0x1161ab801305b2 0x69a029c1911539 0x13e41bf81fd074a 0xb643dd835707c2) (w 0x8202fc00f0026 0x652010c00f048e 0xac437a86db0836 0x69c00987bb06ae)) (q (w 0x3c00e8253049a 0x652032c021006a 0xd54032848d07e6 0x69c0108035051e) (w 0x4c16c824d04a6 0x86007801d00be 0x3c1ab80450de5 0x1962bd8782806b)))))) (q (q (q (q (q (w 0x1e22023c24f008e 0x234417e406580ca 0x4c43e340678f82 0x22dc03280670af6) (w 0x1e5c5d580470c82 0x24942428353006a 0xd5c3dd82d900a6 0x17c0bf818b0292)) (q (w 0x97c188800f003a 0x4c0108d5b0516 0x1eec6668670806b 0x11e009800f090a) (w 0x7402383210069 0x11c1a98e390026 0x62c00784850516 0x846ad801d00be))) (q (q (w 0x143460f40358026 0xd415a801d00be 0x7600982d906ae 0x2b7428980450439) (w 0xacc010800f003a 0x4c16c8357006a 0x4e20d8126801f 0x24fc2f78473024d)) (q (w 0x17e471c80130b4a 0x8672a8780803b 0x19f404a8c8f11c2 0x5bc6e682b70af6) (w 0x1efc3f787490376 0x266c12f87ed0fd6 0x143cb800f0036 0x1165cd8720806b)))) (q (q (q (w 0x24fc2f785010069 0x266c00e85f90622 0x19f201ace390342 0x1fa46e6844b0522) (w 0x152427385b30fde 0x100c3fb87eb0f7e 0x1e5c00e80350b4a 0x97c18881a50c42)) (q (w 0xef471c81a11336 0x17e410281fd0a6a 0xd60dd81ae803b 0x7671c81a1003a) (w 0x49a01ac0350c41 0x221a023ce390642 0x14e0578145021e 0x1cc03a81810049))) (q (q (w 0x7f402180531756 0x1143bf40538406 0x11606a812f0f26 0x94022805900e5) (w 0xadc04a80af015a 0x19dc0d488e10d0e 0x1efc6e689130cfa 0x11c093805303fa)) (q (w 0x2b643cb800f069e 0x97c00e85e90a4e 0x38e410181a11336 0x7428787ef0622) (w 0x38e40d081a5006a 0x23840538020803b 0xadc33e8c8f012a 0x1fbc0dd8dcd0af6))))) (q (q (q (q (w 0xc443f687eb0f7e 0x7f4299850f04be 0x2b644cd8797040a 0x6942fc801d1626) (w 0x4c00781a11c72 0x38e42fc801d0b4e 0xce462386208027 0x38e40d081a50026)) (q (w 0x14cc2cb85488027 0x8142fc81fd0a26 0x38e42008126803b 0x742f281fb0562) (w 0x144c2fc8bc50a66 0x760fe82050026 0xff4010c5e5190d 0x7415487e70e62))) (q (q (w 0x7f40098bc51c72 0x761eb8a528027 0x10ec221811301f9 0x161426d8818804b) (w 0x1c4417f8a1f03d2 0xd60968641116e 0x252c0738b270269 0x11e33d877c808b)) (q (w 0x24c423485d90069 0x5a42f2894b008e 0xfa43ea847708e6 0xd623d800f0f2e) (w 0x10fc41882cb0ea5 0xdb41fb81e90576 0x1f542f6830305fe 0x202029c00f07d2)))) (q (q (q (w 0xc5c521805f89de 0x1b7434380530622 0x19043ca88e1116e 0x179418585d916d6) (w 0x11ec0b4800308ee 0x3c1f487d508e6 0xe74226871a80cb 0x1d743be8d3703d2)) (q (w 0x19e3c287870f16 0x1f5403380650069 0x11cc007879707d2 0x175a01ac47708f6) (w 0x14c188831700be 0x1a1c3618035008a 0x1e5447088b70dba 0xc2c2ec8b6b0c82))) (q (q (w 0xfa43cb87d500ce 0xc23b85e50bbe 0x11cc007847b02d2 0x1c442c283b0806b) (w 0x2dac32088b7122a 0x132402389310bb2 0x98437e85c2808b 0x105c208800b063a)) (q (w 0x1d343b487ad077e 0x14ac3b7400b8722 0x121c005858d063a 0x1c4436183b10912) (w 0x19043ca8439122a 0x14ec3e98b6b001e 0x1d3a005c5d91296 0x11a029c9af0a62))))))))) (q (q (q (q (q (q (q (q (w 0x252c02280530016 0x168443c400b8f02 0x47c0b040458632 0x14401a40478292) (w 0x47a01ac0370f2e 0xb2c3e74053823a 0x6cc261405f8e8a 0x2c4239866e80cb)) (q (w 0xff2033c47b04de 0x1a625d85490b2e 0x2c403385e90bca 0x28c2033c26f08f6) (w 0x1fc427883c70896 0x13143f787e90fee 0x1524623855312c6 0x1462b8bcd08ee))) (q (q (w 0x1b62f2847300ce 0x69c51f8cd910b9 0x1b400185e90bca 0x17a4033800500ca) (w 0x154423987eb08e6 0x3c421b40658bca 0x17a4282885c80cf 0x11cc002803480db)) (q (w 0xd240fe89ad118e 0x177c2af806d0bae 0xc2f685e90bca 0xa84158806880db) (w 0x35e2034c5e50bd2 0x17a4034856b00da 0x17942a48e1900ca 0x1d84071854280d3)))) (q (q (q (w 0x1f0c3e887c90f96 0x1940348b6c80db 0x2fd401940658bca 0x2fd42ad40698292) (w 0x1f7a034c14900d2 0x20e440787cb008a 0x1fdc02287d280e7 0x1efc3f487810fd6)) (q (w 0x74460740758086 0x17a460882dd09a6 0x744513407b8bda 0x179403d8a3e80fb) (w 0x1cc1168b2080f7 0x19144a4802900a2 0x1a426285bf1caa 0x1e5c51f801b0b4e))) (q (q (w 0x31dc04a80ad07ee 0x17942ef8a8f056e 0x11cc23b85ed0bd2 0x1ec0d0847b001e) (w 0x213c44040299c76 0x21ac34380e510aa 0x16fc0288073045a 0x1e5c0df801b0066)) (q (w 0xb6c16e8ce518ee 0x17b42f485e50576 0x1efa019c1a1001e 0x23843438937156e) (w 0x1a61088667109e 0x11a039c0731035 0x8b403440478206 0x11c2df805100e6))))) (q (q (q (q (w 0xc23b85e5069a 0x11ec3cb801b000a 0x2444dc800f08e6 0x11cc0d481b1000a) (w 0x6e71d807b0342 0xaac2d381dd0051 0x177c1fb8551147e 0xada014c01b0bca)) (q (w 0x6c014807d0066 0x11ec23b85ed00f6 0x6e71d806508e6 0x152451f859b07f9) (w 0xa62f682b70bca 0xfa019c1030245 0xee01d81970206 0xec019801309a9))) (q (q (w 0x19400184730bda 0x26e423d800f08ee 0x169c00d81a70122 0x28fc1fb85510556) (w 0xa405685df0bca 0x11dc2f2800a8027 0x1d5c005c47308f6 0xa40568013006a)) (q (w 0x38ec2f685e91372 0x1764498888e8027 0x874036822307b2 0x154c01a800f0de6) (w 0x386412f8549034e 0x17a401b800b0086 0x6c2f28e3b0bda 0x11ec0b484771296)))) (q (q (q (w 0x15aa005c473001e 0x4c0108029844e 0x2e2f2800b0a92 0x1f44419839d0ea9) (w 0x39f2019c793102a 0x8600980210052 0x3942014c10300a5 0x3c014819700ea)) (q (w 0x17b42f481a70376 0x11cc032800308ee 0x2c009801b08f6 0x26e42f280210122) (w 0x17b42f482208007 0x4e61588148017 0xe001806500d5 0x20aa00dc4730fd5))) (q (q (w 0x19417d40218c5a 0x1742001c003188e 0x1a7a01ac4231872 0x4343d2403b8bda) (w 0x108c10285d0807f 0x14e0288786808f 0x39f2032c0510f19 0xe00185e516de)) (q (w 0x47a034c563182d 0x177c253406b8206 0x113c22b84a480db 0x1d61e387ca80e7) (w 0x152203dc56117f9 0x1fe0d3807d8ac6 0x121c24583c31ae5 0xa040fa86088103)))))) (q (q (q (q (q (w 0xdbc1b681cb0b8a 0x31e16f8580815f 0x1d92065c5fb0bdd 0x18ea067c7810c8e) (w 0x8fc34a40d5867e 0x3960fe820117da 0x1eb2073cbed0fe5 0x19d401d40fb8afe)) (q (w 0x7fc03b403b81b2 0x53c3e9407180e2 0x2541494077879a 0x1d94071814f0256) (w 0x1b7c247849308ce 0x11d43c087d30f2a 0x40619a830c81fb 0x36c0718d370ec2))) (q (q (w 0x41e0ec85ed0bca 0x1e2086c14f06e1 0xacc0208059042a 0x2a4433a81a5016a) (w 0x11d42f680d901ae 0x124c248846708e6 0x4343e94041891e 0x3f434384670eca)) (q (w 0x88c02082bb1842 0x53c29587ee8083 0x1d943e984e301c6 0x10c02080790706) (w 0x119c22285e90bca 0x308436f84930922 0x124c248846700e2 0x2f34461825a8083)))) (q (q (q (w 0x155429587bf0fde 0x88c3e9872b0092 0x1b7c222805981c6 0x1042338475029a) (w 0xea038c4670eca 0xee06c8a91052e 0x1c623a80710f01 0xa6c33a854d047d)) (q (w 0x124c2f280d91522 0x11cc3f38467091e 0x24e233809280f3 0x1d7c3d386c10f49) (w 0x2d615d82ad0afe 0x1e5c3e987b10591 0x1e5434380b5043e 0x24c06880950d32))) (q (q (w 0x17a43f380790576 0x123c24984730bda 0x11d4020814d0dbe 0x1e6610807108ce) (w 0x2ce429b8505178d 0x17b42f483711302 0x24e3cb82bb029a 0x36c11f81730ebd)) (q (w 0x4bc0968767014a 0x24c343879516c2 0x17d43cb8bab0fa6 0x11d40a6849108e6) (w 0x1e401d821d08ce 0x17b42f480711842 0x1b7c247849308e2 0x15423384750082))))) (q (q (q (q (w 0x1e4201dc4750082 0x1a1c457804189da 0x11142f485e50d82 0xf3423a878108ce) (w 0x1f4c1e687bf029e 0x1b7c15d84750f02 0x17d402c853680ab 0x1e0424884450bd2)) (q (w 0x1e5a02cc3cd08ea 0x12a4021807199e2 0x34dc46187ef0a56 0x136421f823e80f3) (w 0x17b40f0802300f2 0x1e04233848f088a 0x12ec43a407988ea 0x123c2d384730bd2))) (q (q (w 0xf3418b80790bea 0x11cc3f3803b0dbe 0x1563e987bf00aa 0x40203bc0770f01) (w 0x17b42f2801f01fe 0x1dc02a846708e2 0xe2200fc4750076 0x19143f687f10d56)) (q (w 0x292402484bb00b2 0x1f9c011872b03c2 0xf3407184730bd2 0x1b7c00f84750f02) (w 0x7e23a803b00ee 0x289432089150081 0x1fa43b287a901c6 0x111423885e90bca)))) (q (q (q (w 0x7c00787e708ce 0x18a40d3402388e6 0x8c2f680cf011e 0x354249846708ea) (w 0x11d43c0801f0bda 0xdf407282f0803f 0x3c2fa81a50686 0xee2398a508047)) (q (w 0xec41d801d08d5 0xb8c00787e7088a 0x1e0419f837b020e 0x17d442f8473003e) (w 0x11d423384930bda 0x1f3c0a58432803b 0x72020c7750eb2 0xa5414485e50a9a))) (q (q (w 0x17b42fa833f06f6 0x3c3f380fb0926 0x152200ec47308e2 0x69c17482f10b9e) (w 0x7c011801d001e 0x17942f68493091e 0xf5c02040558bea 0xbc44c7803b1076)) (q (w 0x27c3f3844505d2 0x1e0400e87e9001e 0x119c249848f003e 0x17b423a847308e2) (w 0x740d380550bea 0x123c24985ed0046 0x38c3b2401d803e 0x1f9c3f983d7152a))))))) (q (q (q (q (q (q (w 0x740b0844508e6 0x8e233801f08ea 0x8c38a809d0e91 0x1fa423a8781003e) (w 0x311c43e402388e2 0x11cc011803b9372 0x23c427088308083 0x1f9c2b88a5b12fa)) (q (w 0x5842228c4700ab 0x11cc011801f003a 0x11c42338c210082 0x140c039404188ea) (w 0x123c24984910082 0x152020c5e5034e 0x584222847108e6 0x119c610801f003a))) (q (q (w 0x157c4d5401d88ea 0x15673e8022803f 0x7c239803b0039 0x17d424780230082) (w 0x1542e58072803b 0x7424784930bca 0x1f43cc401d8922 0xc0a00ec01d0bca)) (q (w 0x11c464401f8166 0x233c3f181670846 0x53c3b240238ae2 0x2ac41a5403b8fa6) (w 0x742f485f510fe 0x32e45b640418f32 0x1eac120883080ab 0x296c47885710afe)))) (q (q (q (w 0x1f9c02a879700a2 0xd2c02384af0a76 0x11c42f2801d08e6 0x1e6443f80410f32) (w 0x17b42f485d28083 0x104623887480ab 0xf42020c79908e6 0x104211805988e6)) (q (w 0xf42020c799003a 0x1043c040738846 0x3c5b6404188ea 0x1f9c11f85e50082) (w 0x3c43f4404188e6 0x3c3d4407788e2 0x1de03b87790fa6 0x1e6007834505e1))) (q (q (w 0x308423980770fcd 0x62c211807880ef 0x17d403485ed068a 0xbf203cc01d0bca) (w 0x21d407881b51612 0xaec5d4887d14b6 0xc441a4836d034e 0x1e5445b868700e6)) (q (w 0x17b403b81550c82 0x1e40118c2100d2 0x17943f387990082 0x11cc238801d0bea) (w 0x1d643db80348047 0x15c401187430ea2 0x1a423987e70af6 0x1e6400e85e50bea))))) (q (q (q (q (w 0x11cc3f3857f0082 0x40c09040238f7e 0x40c1a34035840e 0x61400e847108ea) (w 0x39b2034c0410046 0x17a40d387f31456 0x7401184210846 0xd403480590bea)) (q (w 0x11c423a85e50bae 0x8c0c285f5003a 0x116c71940358082 0x108401a8349034e) (w 0x104011806900b2 0x652011c4730fce 0x311c0ca403589a2 0xd42f484bb08e6))) (q (q (w 0x2af40d38473188e 0xd602c8023003a 0x1e6201dc03b0f01 0x8c01a8e6504de) (w 0x10403985068083 0x2aec66c84730bda 0x7401183390bae 0x7601a85f50bca)) (q (w 0x8e3ba81750e75 0x1caa01aca4105fd 0x2172020c7d302b2 0x274202cc4bb0b3a) (w 0x3242034cab51082 0x2f3a039c4bd03be 0x2db203bc86b1142 0x2ff203cc7f30b62)))) (q (q (q (w 0x22ea03ecb1f0b2a 0xc6417c408f98ae 0x15f404787ec8127 0x1fcc17a8b6c811f) (w 0x12ea04fc29d0af2 0x1ac43b840b383f6 0x25245908839101e 0x122c36786c90c2e)) (q (w 0x88c12283090f36 0x167c12f842704e2 0x2ddc05984c509a2 0x178c2d485b30976) (w 0x100c04782f5013e 0x22ec2fe835b0836 0x1f9c2bc87f30aae 0x1f204fc29d0afe))) (q (q (w 0xc642b3407d8006 0x1fbc3f487d30fee 0x2e0403e8c470fe2 0x15e43f983670a32) (w 0x22ec2ab808f05ea 0x27c14e857f0fce 0x1fbc6bb87d280fb 0x2db204fc7f70fe2)) (q (w 0x15e43f98b770bc6 0x1f414e855705ea 0x15fc3f3841b0fd6 0x17c4551407d9176) (w 0x1f400187308167 0x15fc3f385790fe6 0x33e0de8220816b 0x1e5436180c50875)))))) (q (q (q (q (q (w 0x31622180db025a 0x1afa068c2890ca9 0x17cc23640d58dde 0x118c25040d78b5e) (w 0x39600787d281b3 0x128207dc25f06b9 0x14fc55a40fd88ce 0x112447640ff8632)) (q (w 0x311c3f94101888e 0x41e2c687f28207 0x1fca086c1df097d 0x15443f9410f8b6a) (w 0x44e25d87ec8223 0x45e01784f3034d 0xfa420e84730e61 0x47e07287a6823b))) (q (q (w 0x1f9a090c0e5119d 0x24bc3cb41098212 0x2d82091c04300a2 0x15ec415812303e2) (w 0x4240f38013100e 0x74238800301c6 0x42601d84710fd2 0x48c3aa83f10dcd)) (q (w 0x76c1ce875f0392 0x1d9c3b4876f0afe 0xc01d81090646 0x42671d878108e2) (w 0x69a098c1b71b2d 0x44a099c243047a 0x26dc2a841138af6 0x17b42f485e50062)))) (q (q (q (w 0x30fa018c499092a 0x1a5209ac1a30536 0x4d42b480310552 0x126400e80c705be) (w 0x13341544031892a 0x4de62b83d2826b 0xc409b847307bd 0x1aa409183b68063)) (q (w 0x15fc37687ed0f52 0x1fbc1ce851f0af6 0x1e043f487f71c76 0x169c26287f10d2a) (w 0xef423a801d08e2 0x12542ef8031079e 0xb7c23981ac8063 0x17a446340318062))) (q (q (w 0x166408941378bda 0x17a42f286950a92 0xcb40844113892a 0x1e6209dc475066e) (w 0x4d434a41138226 0x177c24a81130b4e 0xd34048806a826b 0x6841748a8f0212)) (q (w 0x28dc0ca83df0346 0x11c423a85ed09aa 0x12642488473003a 0x44c24a85a70062) (w 0x242035c1350bbe 0x44c2d285610062 0xa2018c5df092a 0x743bb81ad1372))))) (q (q (q (q (w 0x69c24c849108ea 0x13442b0847108e6 0x44c2d285a700d6 0xa601885df092a) (w 0xa408484ff1181 0x11d42f68561034e 0x13442d28499003a 0x125408985a700d6)) (q (w 0xa623981ab0bbe 0xa4139801d10de 0x2a0c3f9402988e6 0x3c418c82fc8063) (w 0xf2445586a480d7 0x44e4d687f28123 0x1fca09ac5b30fe5 0x152c3f9413f8ac2))) (q (q (w 0x52e2a487f28283 0x1fca0a6c5b10fe5 0x157c3f9414f8b52 0x57e4dc87f282b3) (w 0x1fca0b0c5d10fe5 0x2c7c3f94165945e 0x5a65c087f282cf 0x1fca0b8cb6d0fe5)) (q (w 0x14ec0ca41738846 0x5ee29d8a2c82ef 0x1fca0bfc5090fe5 0x7ec3f9418188f2) (w 0x11e02387f2830f 0x1fca03dc07b0fe5 0x1fc3f940038006 0x11602287f280ff)))) (q (q (q (w 0x1fca059c0b30fe5 0x4243f94117822e 0x4ee09d87f28213 0x21d2036c06d093d) (w 0x182a0bdc17b0006 0x3c345418b8bca 0x646007849c831f 0x4f623d813d0801)) (q (w 0x12ec1fc852f00b1 0x4f410e80cf188a 0x155a067c36708f6 0x2f5c3d480cf0a32) (w 0x33c2bc810e819f 0x1fa2067cbd70f52 0xc443f784430ace 0x6043f587f1179a))) (q (q (w 0x2cc06585f90fee 0x43c3f68519188a 0x11ec2be85791176 0x2ce5ed80cf06ce) (w 0x32e29181390a41 0x1faa067ce6d029d 0x27d209cc7d300de 0x130c067413d878e)) (q (w 0x4643da40cf8bc6 0x5743f541198f66 0x1f4a0aec7810fa6 0x10741fc418187ba) (w 0x1e0438687ea8327 0x65e0f187ea832b 0x37a0d0c22d0fa5 0xb4c0d341a388f6)))))))) (q (q (q (q (q (q (w 0xef4170802f007a 0x6d4086402f8806 0x4361ce87ee807b 0x3fe347870f01fd) (w 0x3620d5c445164d 0x3c435c40d98312 0x65c3c041b193a2 0x1eb40d887a4832f)) (q (w 0x6ce2a9814a8363 0x21841b88593025d 0x3c42a141b58d1e 0x1fa43c087ef0f7e) (w 0x2efa0ddc7f10fee 0x4ee0d3813b0bda 0x1fbc3f885430fed 0x5c409d80db0fd2))) (q (q (w 0x4441478553088a 0x177c2f48a2b01e6 0xa40e189c1091e 0x6ea09dc4710062) (w 0x70c4e0813b02be 0xa407980310aa6 0x3ce222847108ea 0x47c2bc80030241)) (q (w 0x134077812c823f 0x25e04b8c808243 0xd7c02a8b410265 0xc23e40558bca) (w 0x6ee52c812a8277 0x1e020dec84b0259 0x5563a487d302aa 0x6fe3498003024d)))) (q (q (q (w 0x15fc0f3832b0f5d 0xc20041c18fce 0x15dc08182a28393 0x72e40083191072) (w 0x15dc2bf815f0f69 0x72e0e587cb1002 0x5020e6c40b0fcd 0x6cc2e141418512)) (q (w 0x1c4422581b38bca 0xc640ed41d18d8a 0x39400187e703a2 0x30940df802e83a3) (w 0x7442448003090e 0x112c23f80e500de 0x14402a87968007 0x112c4518ab4805f))) (q (q (w 0x1be00e84a280ab 0x162084c4750211 0x56c04840598bba 0x1fe0a7807e8123) (w 0x214424484490d7d 0x4c09486e6829f 0x56e1158dec8253 0x12d425986150421)) (q (w 0x17120e8c50b0a4a 0x3120e9c31b0e3a 0x13c436540c5878e 0x76620e80b083af) (w 0x77622588ab10ed 0x1f9c0efc3210fe9 0x7863f6857b0ade 0x78e21d84650cfd))))) (q (q (q (q (w 0x2f3c13f8395039d 0x1a1c361836f06e2 0x34606883a683e3 0xcca0fbc0eb0c05) (w 0x1fd20fdc12d009e 0x11dc09d856d18ae 0x1fc40fec47308f6 0x11ec23b813b1cda)) (q (w 0x4cc10f41ff88e6 0x2543cb81b701a2 0x277c095804300a2 0x1b3c43085ed0bd2) (w 0x13b441841338916 0x315c3e7802f17c2 0x3c406d85e90bca 0x15d43f6872b006e))) (q (q (w 0x11ec23b813b0ada 0x4c43cb402f88e6 0x117c09980510e6a 0x21841e380e316c2) (w 0x2f3c36188af0d9e 0x69c01e87008263 0x1fbc3df829f0582 0xf1c0978be1012a)) (q (w 0x1b3c43086c30d52 0xdc07880db179e 0x14413c8796807b 0xf1c01b8133007a) (w 0xdc09887650e56 0x4ec2ba81ff0fda 0xf6239847b08ee 0x2e61b880b900c1)))) (q (q (q (w 0x34449684cd05e5 0x1e5c3f88921074e 0x25405c822b046e 0x10bc347862b0122) (w 0x122c5d787ed0d9e 0xf41e480490d46 0x4ec2ba80b7006e 0x3c08f847b08ee)) (q (w 0x6dc663403d88e6 0x88c11587ed0f2e 0x15d42f685e90176 0x47c23d84770276) (w 0x12402d8473001e 0x8c401c405b806e 0x5c313806100ba 0x1a44524838d0c8a))) (q (q (w 0xe7c476842f0c4a 0xee43718489029e 0x54435786cf1052 0xf2402d83c90092) (w 0x4ec2ba803707d2 0x3c08f847b08ee 0xf420a841108e6 0x26422480d4802f)) (q (w 0xe341cc86a08073 0x1b0c35483b9076e 0x4bc04c80390912 0x105420888610242) (w 0xeb44fc4039878e 0x16e11a82330996 0x149429181f903e1 0x1e54343805b06de)))))) (q (q (q (q (q (w 0x112c21786d5025a 0x2f8437184890c9e 0x1abc36786f7076e 0xf1c20a84110072) (w 0xed41d685228073 0xca202dc6af0dee 0xdc416180bd13a2 0x16c347886106de)) (q (w 0x149431f812a80b7 0x25c30684cb01d6 0x1b541c6805b0332 0x1afc32786910d06) (w 0x112c22684490202 0x1341e384150822 0xe8a02dc039009e 0xdbc1b882c3058e))) (q (q (w 0x1b3c364868f1292 0xf1c20a805b0912 0x1224458833280bb 0x224042864280c3) (w 0x88c656821e8113 0x10c028879700ba 0x15d42f685e90072 0x17ac411405d8ada)) (q (w 0x212048c8251056 0xaec05f835d04be 0x6dc10f822306e2 0x1aac34383b50122) (w 0xf6c32186450f2a 0x1e5c06a86030256 0x112c0218051009a 0x246c20a81010892)))) (q (q (q (w 0x21407781f6810b 0x10540808691071a 0x157412f8544810b 0x1e5c15d82c306ba) (w 0x7aa05bc211037a 0x8941098b3d1676 0x24405b8cb90f2e 0x54216842f0956)) (q (w 0x1a1c1dc83b717c2 0x1e5437c86650d56 0x26409786410c8a 0x17a40428001009e) (w 0x1742b685750bda 0x4ec01b800f023e 0xfa4239847b08ee 0x1974329869b0896))) (q (q (w 0x11241c286fb0202 0x601e8411082a 0x10540fd802f0fe1 0x47c01e805d002e) (w 0x11dc09d8037001e 0x21841f4847308f6 0x1b0c45786a90d9e 0x4aa000c0010912)) (q (w 0x10d200ac121012e 0x190448a8b5f03fa 0xefc35f8e6d002a 0x47c02e80010902) (w 0xdc01e83e9001e 0x11cc23d84770276 0xdc41098238805f 0x6740cd82c303d6))))) (q (w 0x22640fa85c4810b 0x1a1c1408325033e 0x4bc32087110f2a 0xb1c00c80c08123) (w 0x18bc140808d0122 0x190c31986410e22 0x6609787950d0e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,552186244036029119097848725529),(1,571995702516482149428069408859),(2,123160269013145),(5,122607291908238),(6,6125540257300004097690147737665578),(7,1581239),(8,130868618266211813188427790),(9,1135035763588563019),(10,123623217003051155334578201),(11,552186244036029119094627442705),(12,306087039180454136371285119795401141186565207262085127),(13,14967038048),(14,16980386015),(15,582598972871644854455271312235865693224986),(16,138553901629564),(17,9150310227519171952656),(18,9224371956381260398750),(19,309514329630138465305336471574),(20,15101321425),(21,18943669410322057190275958781503733807),(22,826975986097646090927729082438),(23,552186244036029119094627450905),(24,15772475506),(25,5111746641951926574232986437550094),(26,37783211921946417352228890),(27,14967037982),(28,1338198536491310217998849055794491530405945358),(29,105563720744993),(30,552186244036029119098385596441),(31,126456320933946),(32,105562780213279),(34,5070911920380703888286072912994318),(35,1139547609687761010),(41,1008893184392421391),(42,309514329630138468605683499040),(43,9664847919),(44,141303352189145),(45,10962522410936813346416343339998233576281307602969),(46,2486782195438695199117740057030861461857230873),(47,9150422813657874776121),(48,2332717292596214981412705240563718),(50,1080950779504091151),(51,12765628834200420835359),(52,309512515282083774287235506198),(53,94905288935630121780789279),(54,1013430876934635680),(55,1139534414742790297),(56,1085471973532876846),(57,9150666055327893889190),(58,1080966171660525626),(59,34155733468816078933450784),(60,129205100003442),(61,136904969724018),(62,977368534273679392),(63,139099765014642),(64,15054128499941815549984),(65,105563317608481),(66,1961821799704351387195584375856701487086583898665618882570),(67,14899929111),(68,710602367484690443780088840211),(69,37783101309056312685330464),(71,1974327),(73,86745039536134485736423450),(75,1841989291702673418),(79,623994323982949507254440026144),(80,1933547),(83,105563720261665),(87,960756330244797690802749276192),(89,118210050777247),(90,87415134281760),(97,8191178615430451511449),(98,619037123105861613739896463374),(99,1121530462734835865),(101,7464223873909382567510261274902572),(102,8782753830909992301425386294870030),(103,16980598950),(105,1126006022265348250),(106,240187269024894923367306575878),(107,1139543211775582383),(108,77379554490088964775714961),(110,8191142586083274047633),(111,1753203),(114,1499200),(115,1139547610761625714),(116,8191178615430451503246),(118,16040910894),(121,76171551048213716730093682),(125,1040432681274695731),(126,77380587521269540660183197),(127,71952822258515839825075375197525598240),(128,1747449987975569480),(129,16980582514),(131,8458383812525527414428616496734239),(132,1013432524591038578),(133,1504264402646474766),(134,15704219723),(135,16845856882),(136,16778674290),(137,129758144553074),(138,122060219818007),(139,75264524642104469267742834),(140,827016490425706836343770366006),(141,56826155070416369027842188),(142,15101255833),(143,14966849600),(144,1288079523354763275),(145,127005874184207),(147,1884374),(148,5111746641951926421080908937551886),(154,16846119026),(155,1040454121751445679),(156,123158188458017),(157,1008928926708514930),(158,4169401058205691854880),(159,136905640812658),(160,1126034059677835378),(162,8191178615430451478670),(165,16779214962),(166,16846250098),(169,15571148839),(170,105563720712225),(172,139104933027954),(173,1360122824748253201),(174,123158188507169),(175,12550856818),(176,1139547610761887858),(177,85768416796697),(178,1126036808322687090),(179,9445791438660215226482),(180,120409006981234),(184,137451437211762),(185,1139547609687883890),(187,15436791923),(189,16644882655),(191,76473745578097979281309810),(192,105563586494497),(193,7121285482350571135129),(195,1121524414883971186),(197,1130540410097557657),(198,869298093518168209),(199,2031809),(200,1581171),(201,123709958054041),(202,123155906789409),(203,123155906691105),(207,222104838832168),(208,105560699969583),(209,14966579315),(213,1585388572453380128),(214,1753270),(215,1121499123901980838),(216,4422025862299828705672540457263126),(217,14020529867463290748988),(218,71949292955814352276143898307363856406),(221,19647258430245742634549270),(222,19647110820264355939172366),(223,136904164319346),(224,871585958248648650570792108064),(225,138555244347506),(226,60486364449180741304786930597185806368),(227,8265105217604838694970),(228,14429634674),(229,1080981565829816381),(230,117654254460953),(231,36271648864101102483046444),(232,4169428075403664547854),(233,114859537981668596111482906),(234,15503646766),(235,37783101309060161311834144),(236,8302012232498152718487),(237,712762),(238,309514329630138465305336471566),(239,15101255800),(240,1884385),(241,9335178523264364789918),(243,138552827887740),(248,68457675951881792599830439355583135776),(262,1121518367435595926),(269,1121523865665069209),(298,14967070750),(307,2312459644815663473045342135779359),(315,126458468679770),(316,127008559784111),(318,19647258394225192691089440),(320,114859759342597481028821024),(322,36574175444396339576037408),(323,34155991763778153507848224),(326,139100771573917),(343,309521584070553912365539541018),(348,4685689757393953241241532473016346),(354,1753143),(360,15503581238),(370,911220587444230069240163860512),(373,1884281),(379,11584848044703789326362),(381,2031846),(385,8681341782891733949312247913512986),(386,11585361481450796834863),(387,7010609527556329087130),(388,1121502422235340957),(393,15089945594790528114737),(405,12987070831177367224352),(416,6899798440030495686742),(436,14698373279),(437,1053921483749416976),(443,869298094524989600),(448,1080963972637270070),(453,138542827675707),(455,123709622509688),(464,14508844018487257410519054),(467,1040432681274695830),(469,136355146186839),(471,37782510941182860168790047),(488,2031830),(495,15436791990),(497,2031731),(498,139104932847730),(503,136351925583930),(511,1130509621691547808),(518,1117015863091470423),(537,27808651527885493341773846),(544,517290347400407331414354716548223833178192),(554,9298239982621621100591),(582,1121530463808970936),(590,1491059),(623,109412398870107955571154991),(624,32342160285460896812359702),(628,856727051368718126064448798779),(629,9445858998152183865519),(653,9335178535360469106861),(661,32342160285446053338234894),(662,436899743470403601),(668,968376734893449369),(670,9445602263284059414556),(672,2535585955985303143781221217329166),(673,37783212016547850265255962),(679,72544183090809514660061227),(683,1884215),(684,126458468417626),(707,1585386373430124576),(708,15436529779),(709,128658296979562),(712,1020099166546597742856454406176),(731,15772475611),(736,10603585551),(740,100954161428872561898864654),(746,240188176272882659873069162527),(752,138553901891708),(769,213856219643910),(771,9664061455),(774,224851335921670),(775,224853617901608),(776,1080983763846643793),(777,34156139337718097458356256),(780,1491065),(781,869295894763380881),(782,13023964328121953173595),(785,240188176272918688670088126495),(792,15975880285150402314271),(793,3449113),(794,77378373754331615590588561),(796,9445858992654625726639),(805,218256548134952),(811,9187347847900386558097),(812,34155733486830477375823897),(815,3350827),(818,3481903),(821,3350833),(827,3383611),(833,3350845),(837,2031798),(839,3547457),(845,222656742391880),(846,224306009833544),(852,3383631),(853,3481935),(859,2842945),(861,3514715),(863,1837521980254421017),(870,309512515282083774287235506190),(885,9445858998152788164798),(904,3416445),(913,9445872505652531093679),(920,14899937366),(953,34155991687204313848209440),(970,3383583),(975,128657223237738),(990,111234457600773039487164461),(1006,871584747920597225230045757472),(1021,118761685704857),(1058,136903627563161),(1062,8264979067335235330075),(1063,3383599),(1064,12986944725439260139551),(1070,136355549921511),(1072,3547423),(1077,11806425149669892284448),(1083,10551947470165694996494),(1084,86441775180659589822799886),(1086,16644751542),(1088,11142315338119512449038),(1098,9150639005135377129515),(1103,3514721),(1111,3383643),(1115,3416379),(1117,2031671),(1131,3547439),(1136,3514655),(1144,136353804664890),(1154,136352328237120),(1155,136354475720800),(1162,3416411),(1175,127005875363982),(1181,14508844000472858901004302),(1188,3481969),(1220,77380440032886443281416344),(1256,10551947470165694996502),(1263,29319698112917294823981070),(1270,12765709902292852490266),(1275,29319698112917294823981078),(1292,14899929177),(1294,13577312604388260847663),(1295,9298212957725321977899),(1304,37783212016548400826384464),(1310,1117015867790123191),(1343,131956831314032),(1348,29319845686869884500394006),(1365,12987070831177098764368),(1370,11806479192865622130720),(1371,11806479192865622065184),(1395,1842034374364004401),(1402,9445602263833278406813),(1407,12987052816778589241376),(1426,136355549880497),(1427,1585329197751697440),(1431,309514329630138468605683433504),(1435,1824007878944710662),(1438,1819489987075645487),(1444,29319845736440270149992480),(1467,130857387344046),(1480,16779190507),(1487,8782753831213441218925957663285290),(1496,4169401058205691543566),(1499,119861130215514),(1502,15973834939),(1506,1085471975613522086),(1511,1585329197751664672),(1515,14429905055),(1517,14429708342),(1523,122060489056410),(1549,136345415245849),(1579,16712081639),(1607,12282224726),(1615,14966579296),(1617,16106922065),(1628,15503646895),(1655,16779141295),(1688,123159933321309),(1698,225322920576877649162462814222),(1711,11806425149670160719904),(1723,309519165923789298674753200160),(1734,9445602264933125562521),(1769,34156139337732941200875552),(1773,10551947470166701637663),(1787,10588994101595125514272),(1792,102816619585650),(1793,119855156830301),(1797,2031703),(1815,11677196303),(1817,1491031),(1821,1925343),(1846,1884275),(1856,34155733486830477442932768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577041 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1c1dd839d0109 0xca414180c10012 0x1e1b8836d03e6 0x752004cb3d03a9) (w 0x241b781ef041e 0x1c16182c7033e 0x199435586870032 0x190c32287950c66)) (q (w 0x25c306804f025e 0x3c407780eb01c6 0x17400b8e6d005e 0x4ec01b800f023e) (w 0xfa4239847b08ee 0x1054208869b0902 0x1afc341866b0cbe 0x1ea401e8001077e))) (q (q (w 0x11ec23b813b0af2 0x623b87e908e6 0x1e00088450e91 0x11cc0028cb902f5) (w 0x60008749000e 0x11cc23d849d0275 0x11cc3f5800108ee 0x1e11687968003)) (q (w 0x4ec00d8191014d 0x11ec000847308ee 0x2670187f68003 0x5e57a80630235) (w 0xc2432b85fd0c69 0x58c0c7814906b6 0x55c3c0816d0e56 0xa540a040198e92)))) (q (q (q (w 0x6600c87ea8037 0xfe2017c56d03bd 0x15cc0ef40378002 0x6600c800f0f52) (w 0x15d40b8403d823a 0x3c29e8d8d0bce 0xfa439880c9020a 0x70a02ec0010802)) (q (w 0x1742ed85f70aea 0x2c940dc84bf0fda 0xcf41bb8257048a 0x186c20f800f034e) (w 0x10041f487310192 0x3c4157405d8002 0x1fdc13187e90896 0xd143df802502e2))) (q (q (w 0x6340c183ff0622 0x3243fa805d04a2 0x1fac2008731083e 0x3c00083e90f02) (w 0x3c3d48019007a 0x65c01e81950292 0x2ac2004025807a 0x6600c8001004a)) (q (w 0x10f2012c0010801 0x2ac041403d88c6 0x1763f580250032 0xdc1c78bd70c31) (w 0x64c0aa405d80ba 0x18e02e80190002 0x572020c0410f01 0x6600c805d00c6))))) (q (q (q (q (w 0x176085836b0775 0x1baa031c5f501f9 0x15f42bc87ed021e 0x40048e810fe2) (w 0x2cc3cb83610032 0x2f9a041c2bf051a 0x17e445d40858002 0xafc0418e810fe2)) (q (w 0x1d2405987970032 0x245eb87a90a72 0x2614680f5010a 0x176c00b830706f5) (w 0x243e980d3065e 0x14e407a87eb0286 0x260ba800106c2 0x641f4807d0e61))) (q (q (w 0x45eb87a90f7e 0x423e40098012 0x1f604a8302802f 0x43f340838d76) (w 0x1d2400081cc810b 0x6dc005408d8fd6 0x460d87e68017 0x15dc04240918e92)) (q (w 0x11d40078154812f 0xfac21981da8133 0x20b2053c445010a 0x1aac0ed806700ba) (w 0xfac3208645122a 0x45c018812f07da 0x21401484030246 0x1b40c48127037e)))) (q (q (q (w 0xa42018001014e 0x25c046800f0212 0x1fa40488085013a 0x6c202ec08d08e2) (w 0x15fc1f5879f073a 0x11c404280010062 0x1745db8001024e 0x11c40428001013a)) (q (w 0x11d43c0808d012e 0x76c042405d811a 0x1d2402e806785ea 0x17404c808c80bb) (w 0x17600087e71c66 0x212046c31506dd 0x17940b240919c16 0xf9404840998122))) (q (q (w 0x5e0928016814f 0x49401983f10251 0x3c418c801e8067 0x49400085ed03b6) (w 0x1fa404e812f11c2 0xc4091803301ca 0x400b801d024e 0x25c0af8085012e)) (q (w 0x7e04f8796802f 0x1efc62b8cb909da 0xce04885e90bca 0x2e021800b0f2d) (w 0x1fb423880330fd5 0x25c042857b014e 0x38040884017802e 0x1ea404b85e5002e)))))) (q (q (q (q (q (w 0x21200bc0850afe 0x315c04840339c66 0x244000817e813b 0x5c0d187808157) (w 0x2e600b8780816f 0x46203fc1a500fd 0x1aa41f8801b091a 0x70422586c31692)) (q (w 0x1ebc1ce807f03ce 0x42f2857f0f3e 0x24403d813f00ba 0x2140488099037e) (w 0x2edc05c8475016e 0x6e05b80010132 0x4dc3cb886b0395 0xdc418882230a36))) (q (q (w 0xaec367868f06da 0x11c2228989090e 0x42f285df02b2 0x73a023c09100ba) (w 0x1dc14383870586 0x20e422a83c7027a 0x1fe05b803080f7 0x20e403d800b1761)) (q (w 0x1fc0018013013a 0x12bc2c1805d008e 0x6c0d381ed010a 0x47c04880b7037e) (w 0x11d43f580b908ea 0xfc45a440038172 0x38ec3cf8119073a 0x1aa405581e70896)))) (q (q (q (w 0x2743da8bcf0d86 0x15fc00182ef0f5e 0x11d4042805d0002 0x24405b81bf0036) (w 0x5c12a87e90172 0xc6438881b28007 0x112c19587c70d8a 0x57c00085e10af6)) (q (w 0x9dc000805d0fce 0xc053811f0002 0x95405c8c9f016e 0x400183df002e) (w 0x4e2005c1550007 0xe001800b08ea 0xc005c00f0065 0x10c49740038e92))) (q (q (w 0x5e42688088027 0x25c2f2827902e1 0x49a002c003000a 0x1603380050002) (w 0x24421080f300d9 0x61400e80290bca 0x1400180970212 0x60058001024e)) (q (w 0xe109854f0421 0xae2002c2670fdd 0x143cb400b812a 0x12bc04787bf05a2) (w 0xf42002c3e30062 0x1fa4002801b8032 0x1ac15d80fa800b 0x274432088b700d2))))) (q (q (q (q (w 0x2e07883190016 0x25405281c90fcd 0xa601887ee803b 0x1b3a019c0050fe1) (w 0x11e02f87dd036a 0x6dc28c8073074d 0x254056804680bb 0x14641b181b700ba)) (q (w 0x23c41e382850f2e 0x1492023c7cf0f8a 0x1cc202ec3c703e2 0x1b0c2b88bcf0806) (w 0x1fac00089d10f2a 0x1f9c04380470fea 0x11e00087f50ae2 0x241c033ca1913ed))) (q (q (w 0x41f780f110fa 0x241c1e387b9003a 0x6ec189869c80d3 0x11242c784130b22) (w 0x2a244fb8795088e 0x1a404380f113a2 0x241c43e83ef078e 0x143f48001008e)) (q (w 0x1dba002c03307c6 0x287c1de875300de 0x351417282cb062e 0x21ac6af8831156e) (w 0x1e5c133822d00a2 0x1e544a486871972 0xc401984af0c8a 0x1efc14e83e3000a)))) (q (q (q (w 0x21dc0098796800b 0x1fa43df80051bb6 0x39448240058d16 0x1222002c01b000a) (w 0x202019c3bf08b2 0xcc161860f0d7e 0x234376805c8067 0x16b40f140478d0e)) (q (w 0x8b4008405d824a 0x4ba008c79700a2 0x78c0e140698146 0x141f18001026a) (w 0x41fd4005824a 0x1fd400282ea80d7 0x1b600080c4800b 0x712037cc570009))) (q (q (w 0x37a039c64b0dca 0x6dc067407b806e 0x1fe00085f10c72 0xb1c16180730195) (w 0x6f44a4868703ca 0x8b432287950742 0x206c3a488770782 0x14c3e28809002e)) (q (w 0x49403f87971946 0x107c03784af0b06 0x37c24e807b000a 0x214431886ce80a7) (w 0x1e5c3f580010806 0x1ce06f803700fe 0x2b9c1ed82650111 0x1a7406a8603002a))))))) (q (q (q (q (q (q (w 0x18402d84490202 0xe4208804d009e 0x1cc24e4015882a 0x150201cc00500a6) (w 0x1f2c18c800b1c5e 0x13630883c71072 0x42029c23506e1 0x112c24486cf1972)) (q (w 0x463e187d10f96 0x20e40ee800b1c5d 0x4c4ef405b901e 0x543fd875a8027) (w 0x160c00580130806 0x4e07883e9095e 0x8b46ed8795008d 0x12bc2c180130f2e))) (q (q (w 0x37c008805b0fd2 0xe424e87eb009a 0x20b2008c06f000a 0x1941338045029a) (w 0x49441c800b0f2e 0xf1c009c29d095e 0x2cba00ac61100ea 0x4c3fb800b000e)) (q (w 0x1fac00a87e90f7e 0x1403780110206 0x27b435b8ab4800f 0x21e44e883b3054a) (w 0x3c41e388390126 0x2e1c0861100ea 0x2ba009c2bd00a5 0x180c36b819f0f7a)))) (q (q (q (w 0x560758281166e 0x2a2201cc04f00d1 0x4c01c8015003a 0x21844a487110242) (w 0x1b3c36486c50d1e 0x1f2c3d2844b0912 0x9a009c4af0fa2 0x19a00ac055054a)) (q (w 0x1d6a01cc00101e2 0xe404a809b041a 0x540f38001002a 0x2c2c180130f52) (w 0x1bc00887e90206 0x2742005c007000a 0x20843d7801d0126 0x2c3e28809002e))) (q (q (w 0x140088103000e 0x2e2ba87c6800f 0xcaa008c1030fed 0x190436289d1022a) (w 0x418c814d020e 0x100415881868027 0x92429b8bc50e62 0x17e428983630e56)) (q (w 0xca00ac0010fce 0x1c4436182c703a6 0x1e540c58753116e 0x1b34022852b0c82) (w 0x543cb80511bb6 0x4c22580f10a5a 0x179c18140138fce 0x254362889f020e))))) (q (q (q (q (w 0x4c1de80270912 0x4418c83af0896 0x1c73687bf01e2 0x1c8a008c7e9000a) (w 0x1f2009c0010be2 0xf1c5938027113e 0x1e5404389d0802b 0x28645e740178002)) (q (w 0x453f80170d86 0xe7422585d4803b 0x1c00e800a804f 0x2e00381770022) (w 0x1c00585751015 0x4e00987f68017 0x112c08386c50911 0x53465180130632))) (q (q (w 0x8b40e880468027 0x1443ca87f1078e 0x4c3cb85831bb6 0x761d785e08027) (w 0x4400280130f7d 0x12c430e40138016 0x1f4422581d70912 0x1f2c03a87c90206)) (q (w 0x100c01b40338f8e 0x20e400b86c3179e 0x13a404184e0802f 0x540788125105a) (w 0x40c00b83190896 0x5601980f106c6 0x172425b82671045 0x191433286ab0006)))) (q (q (q (w 0x543cb8ddb00a2 0x72001c033053a 0xcc00187e70206 0x4400280070026) (w 0xe3f587e90016 0x2e00180070b11 0x46005800300f1 0x1af4457840301fd)) (q (w 0xe7422589ed0c46 0x3c42fc858b0fee 0x4e3f481030f7e 0x162c0108381004d) (w 0x4c01f81030aae 0x14008800b0ab2 0xe3f58003000e 0xa003c00100ba))) (q (q (w 0x32e400f400b8b6e 0x1bc3df80070016 0x17e427540079cda 0x22c3f7400b8002) (w 0x1fdc67784450632 0x1efc21d81e30fe2 0x4d400281250016 0x2e0008003000e)) (q (w 0x11140f483190069 0x1fbc3fb855301b6 0x78c03687f11722 0x1efc0a584430876) (w 0x494005879700a2 0x40018007026a 0x2c2005c7eb000f 0x420083f9083e)))))) (q (q (q (q (q (w 0x494002800b0023 0x5a4001401381be 0x15fc00887e68007 0x63c092800f002b) (w 0xb1200bc00f0f52 0xf43b2401d8032 0x36c07880e10fd2 0x2d43df401f8002)) (q (w 0x10ea00bc0170f02 0x425240218002 0xce00084a0804f 0x10f201ac0010885) (w 0x40a340398002 0xfe0008a3c807b 0x512022c00102cd 0x4061404d8002))) (q (q (w 0x14e0008730809f 0x3a202ac00101b9 0x406b405b8002 0x18600080d880bb) (w 0x1e5a000c00100c5 0x82c5bb406386be 0x15602a879680cb 0x1e5a02ec05d0f2d)) (q (w 0x643f340678166 0x1ea400e80168033 0x77c1624017801e 0x5c3e940698b06) (w 0x524000803a80db 0x421081548003 0x1be27780a08003 0x582039c0770f95)))) (q (q (q (w 0x1a34277889f0356 0x374a03acd5f0c26 0x5cc073844509de 0x5203ac0750622) (w 0x22ec3df829d016a 0x1a445d4015803a 0x1efc04f87ea803b 0x4c3bd4069802e)) (q (w 0x4e00a80170f4e 0x2c3c0407981ca 0x1e400980170017 0x1e9c001877a8027) (w 0x842001c015002e 0x2c036407982a6 0xe00b80130006 0xa005c0150f51))) (q (q (w 0x37c009c00b17ae 0x156054805480f7 0x2c0ea8013024d 0x101c1f6802c8017) (w 0x13dc44f8bcf1556 0x2adc35486130d1a 0x35dc59780470632 0x1d42bd85e10f8e)) (q (w 0x160c036822d078e 0x1ec00987e705f6 0xa143dc402d8016 0x2c03680150702) (w 0x1340bc872680fb 0x1b3c06680430096 0x71c039805f15fe 0xd9411687e70f9e))))) (q (q (q (q (w 0x1b403e83c70006 0x2172025c00b0026 0x36c17b40738a2a 0x10c026803d0046) (w 0x213c33b888102b6 0x15c444a8831008e 0x12bc0398365045a 0x1b403e80030fce)) (q (w 0x12c005802d0026 0x7a408983aa8047 0x9fc18a84ef001a 0x235c4a48d5f143a) (w 0x17c36786c90d1e 0x2a42068077179e 0xc00a807d0046 0x1f9c01684af00f6))) (q (q (w 0x2c036822d0026 0xc403a80688007 0x2c016806d0006 0xaca001c7f100f6) (w 0xaec0d48677060a 0x357c015827d0d0e 0x1faa005c1e9045a 0x360f080038006)) (q (w 0x1fd43c08571191d 0x1ea400b8013800a 0x7a40144023802a 0x170400f83a10aee) (w 0x112014c22d0f02 0x40c1c5402d8aee 0x1fbc2bb800b007b 0x1f9c0148365005a)))) (q (q (q (w 0x8c2c185fb03be 0x1f4c3df87f103aa 0xc00684af0f52 0x1fba001c015002e) (w 0x11142a18a3100de 0x13143fb87e9077a 0x18401380330aa6 0x31c10d85fb0002)) (q (w 0x104002801f0842 0x5743c0803b02aa 0xc3d48149002e 0x63f887bf002a) (w 0x1fb2002c01b0005 0x16c02b857b03aa 0x524395816b0e92 0x15dc01e400b8032))) (q (q (w 0x84433188b705fa 0x36c02181a904be 0x16c0d082b7056a 0xb7c0548055009e) (w 0xe2006c3650fa6 0x1faa00dc0f708c6 0x1b8200fc16f03c2 0xac26f82bb173e)) (q (w 0x1fdc3f7831903d2 0x8b42bb81030062 0x1fa400f84af03aa 0x5bc3f583650036) (w 0x2c002800d0e92 0x1ea43df87f10002 0x1f4c0a48019002a 0x340c08003002e)))))))) (q (q (q (q (q (w 0x1fc4000800b000a 0x643d487d30f7e 0x5400b80030292 0x57400387808003) (w 0x5c3e980150f52 0x2f5c09340038fd6 0x1600180150f52 0x1f9c0028c571c15)) (q (w 0x1ea4000800317ae 0x4a001c1e1002a 0x43d4800318ae 0x3e4000c017002a) (w 0x162dd80008007 0x2003c0630001 0x57c000400b86c2 0x4e5de8000801b))) (q (q (w 0x200ac3410001 0x6bc000401786d2 0x7e02e80008037 0x1e2000c0670001) (w 0x1dcc34384c5109e 0x1aa011c22d10d6 0x199c04a889f0b0e 0x6c0d482111276)) (q (w 0x1441e380230576 0x1444032401b845a 0x9e6fb812e8047 0x2172009c5150025) (w 0xb140ea80ed0022 0x22ea014c1d50f52 0xa742bf87e70022 0x1fd400d87e68023)))) (q (q (q (w 0x5743e982850aee 0x443d4800f001a 0x1e043f887eb078e 0x940ec8036801f) (w 0x6e14e82c50023 0x342bb802f0fcd 0xa4007801b0f52 0x14540868bb0801f)) (q (w 0x1f9c01b80650806 0x6e14e857f0032 0x1fc400d801d0fd5 0x6e00780170fd2) (w 0x1ea43f385770019 0x3c00d802997b6 0x5f422087f68037 0x1f4c4a487110206))) (q (q (w 0x196436486c50af2 0x100c02c8d31179e 0xdc00487490852 0x2c00c87e7002a) (w 0xf1c00987ef002e 0x3c2bf87f10fd6 0x7400d86070086 0x6b2004c00f0052)) (q (w 0x3c00481d50002 0x2e00687a88013 0x1fb4007c5750afa 0x192004c0090027) (w 0x5662b8511007e 0x4a00bc0710e55 0x4e00487e7002a 0x2e2bf85770015))))) (q (q (q (w 0x7c23740138026 0x1401a80210006 0x9a001c0090026 0x943fb8403012a) (w 0x1e04004801f00a6 0x1f9c00c80130fd6 0x5a001c0030fd2 0x1c00480430092)) (q (w 0x140058002800b 0x8a001c7810026 0x77c0f0856d001a 0x2c00180090fce) (w 0x7840ea8010800b 0x2c00280030fce 0x323c01187ec8007 0xc004800f0016))) (w 0x400587e6800b 0x3000a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h67 h85 h97 h101 h103 h105
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u18 := Z883
  have u82 := Z884
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u39 := (R (R u97 Z4080 97) u103 103)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have good : Claims4 f s2577041 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4120,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1115 82),(R (R (R Z2222 u99 99) u105 105) u123 123),(R u127 Z3300 127)⟩,⟨(R u1 Z423 1),(R u18 Z1303 18),Z2446,Z3602⟩,⟨(R (R Z669 u69 69) u73 73),(R (R Z1473 u31 31) u61 61),Z2783,Z3850⟩,⟨Z814,Z1658,(R u59 Z3042 59),(R u97 Z3968 97)⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z4140,(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,(R Z1181 u85 85),Z2268,Z3375⟩,⟨Z524,Z1349,Z2484,Z3644⟩,⟨Z721,Z1513,(R (R Z2881 u55 55) u64 64),Z3897⟩,⟨(R u82 Z906 82),(R u39 Z1868 39),(R Z3118 u123 123),Z4032⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),Z1213,(R (R Z2327 u101 101) u105 105),Z3462⟩,⟨Z586,Z1401,(R (R Z2645 u99 99) u123 123),Z3756⟩,⟨Z773,Z1540,Z2922,Z3919⟩,⟨Z970,(R u39 Z2014 39),(R (R Z3199 u61 61) u64 64),Z4054⟩⟩,⟨⟨Z378,Z1236,Z2358,Z3536⟩,⟨Z621,Z1432,(R (R Z2726 u55 55) u61 61),Z3809⟩,⟨Z789,(R u127 Z1595 127),Z2995,Z3945⟩,⟨(R u82 Z1012 82),(R u34 Z2126 34),(R u127 Z3252 127),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4124,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1126 u85 85),Z2229,Z3321⟩,⟨Z462,(R u82 Z1316 82),(R (R Z2459 u47 47) u64 64),Z3615⟩,⟨Z694,(R Z1495 u85 85),(R (R Z2802 u102 102) u114 114),Z3861⟩,⟨Z818,(R u39 Z1763 39),(R u59 Z3075 59),Z3975⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4156,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1188,(R (R Z2275 u100 100) u106 106),Z3397⟩,⟨Z544,Z1369,Z2499,Z3680⟩,⟨(R Z746 u47 47),Z1525,Z2898,Z3903⟩,⟨Z917,(R u34 Z1917 34),(R u127 Z3151 127),(R u97 Z4037 97)⟩⟩,⟨⟨(R u39 Z309 39),Z1218,Z2331,Z3467⟩,⟨Z601,Z1412,Z2665,Z3761⟩,⟨Z777,Z1546,(R (R (R Z2959 u105 105) u113 113) u123 123),(R u97 Z3927 97)⟩,⟨(R u18 Z974 18),(R u39 Z2020 39),Z3215,Z4060⟩⟩,⟨⟨Z388,Z1262,(R (R Z2376 u102 102) u106 106),Z3543⟩,⟨Z630,Z1438,(R (R Z2750 u85 85) u101 101),Z3816⟩,⟨Z793,Z1606,(R (R Z3016 u106 106) u114 114),Z3951⟩,⟨Z1038,Z2170,(R u127 Z3260 127),(R u97 Z4084 97)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4130,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1154 u31 31) u55 55),Z2236,Z3331⟩,⟨(R (R (R Z509 u66 66) u73 73) u106 106),(R u82 Z1325 82),Z2463,Z3620⟩,⟨Z701,Z1500,(R u127 Z2837 127),Z3874⟩,⟨Z823,(R u34 Z1810 34),Z3091,Z3979⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4160,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1196,(R (R Z2297 u47 47) u61 61),Z3424⟩,⟨(R (R Z559 u67 67) u73 73),Z1381,(R u59 Z2596 59),Z3704⟩,⟨(R (R Z750 u31 31) u47 47),Z1530,Z2906,Z3909⟩,⟨Z948,(R u34 Z1924 34),(R u127 Z3161 127),Z4044⟩⟩,⟨⟨(R u39 Z320 39),Z1225,Z2338,Z3493⟩,⟨Z613,Z1423,Z2682,Z3765⟩,⟨Z781,Z1550,(R (R (R Z2964 u105 105) u113 113) u123 123),Z3934⟩,⟨(R u82 Z997 82),(R (R (R Z2059 u100 100) u102 102) u103 103),Z3224,Z4064⟩⟩,⟨⟨Z401,(R (R Z1282 u73 73) u81 81),(R u127 Z2411 127),Z3560⟩,⟨Z634,Z1444,Z2755,Z3829⟩,⟨Z797,(R (R Z1631 u31 31) u64 64),(R u63 (R u59 Z3024 59) 63),Z3957⟩,⟨(R u18 Z1083 18),(R u59 Z2184 59),(R u127 Z3291 127),(R u97 Z4096 97)⟩⟩⟩,⟨⟨⟨⟨Z149,Z4136,Z149,Z149⟩,(R Z1176 u85 85),Z2247,Z3341⟩,⟨Z517,(R u82 Z1332 82),Z2470,Z3637⟩,⟨Z713,Z1504,(R u127 Z2850 127),Z3879⟩,⟨(R u18 Z890 18),(R u39 Z1854 39),Z3112,Z4023⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4164,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1205,Z2306,Z3452⟩,⟨Z573,(R Z1393 u123 123),Z2627,Z3735⟩,⟨Z757,Z1535,Z2911,Z3915⟩,⟨(R (R Z964 u67 67) u81 81),(R (R (R u39 Z1983 39) u47 47) u55 55),(R u127 Z3165 127),Z4048⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u103 103),Z1231,Z2343,Z3500⟩,⟨Z617,Z1427,(R (R Z2699 u100 100) u114 114),Z3800⟩,⟨Z785,(R u127 Z1588 127),Z2978,Z3938⟩,⟨(R u82 Z1007 82),Z2077,Z3229,Z4070⟩⟩,⟨⟨Z405,(R u18 Z1293 18),(R u127 Z2424 127),Z3591⟩,⟨Z654,(R Z1468 u31 31),(R Z2776 u50 50),Z3835⟩,⟨Z808,Z1654,(R u63 (R u59 Z3031 59) 63),Z3963⟩,⟨(R u18 Z1094 18),(R (R (R Z2217 u99 99) u105 105) u123 123),(R u127 Z3295 127),Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4121,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1119 82),Z2223,Z3317⟩,⟨(R u1 Z426 1),(R u18 Z1305 18),(R (R Z2456 u47 47) u64 64),Z3604⟩,⟨(R (R Z670 u69 69) u73 73),Z1479,Z2788,Z3854⟩,⟨Z815,(R u34 Z1719 34),Z3071,Z3970⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z4153,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,Z1182,(R (R Z2270 u100 100) u106 106),Z3378⟩,⟨Z529,(R u59 Z1350 59),Z2485,Z3649⟩,⟨Z722,Z1514,(R (R Z2883 u55 55) u64 64),Z3900⟩,⟨(R u82 Z907 82),(R Z1877 u33 33),(R Z3119 u123 123),Z4033⟩⟩,⟨⟨Z300,Z1214,(R (R Z2328 u101 101) u105 105),Z3463⟩,⟨Z596,Z1406,(R (R (R Z2646 u99 99) u113 113) u123 123),Z3758⟩,⟨Z774,Z1541,(R u59 Z2928 59),Z3923⟩,⟨(R u18 Z971 18),(R u39 Z2016 39),(R (R Z3200 u61 61) u64 64),Z4055⟩⟩,⟨⟨Z382,Z1248,Z2359,Z3538⟩,⟨Z622,Z1433,(R (R Z2747 u101 101) u113 113),Z3810⟩,⟨Z790,(R u127 Z1597 127),Z2998,Z3946⟩,⟨Z1021,(R u34 Z2128 34),(R u127 Z3254 127),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4127,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1129,Z2230,Z3325⟩,⟨Z471,(R u82 Z1319 82),(R (R Z2460 u47 47) u64 64),Z3617⟩,⟨Z695,Z1496,(R (R Z2804 u102 102) u114 114),Z3866⟩,⟨Z819,(R u39 Z1765 39),(R u59 Z3079 59),Z3976⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4157,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1190,Z2276,Z3399⟩,⟨Z545,Z1370,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3684⟩,⟨(R (R Z747 u31 31) u47 47),Z1527,Z2900,(R u97 Z3905 97)⟩,⟨Z922,(R u34 Z1918 34),(R u127 Z3152 127),Z4039⟩⟩,⟨⟨(R u39 Z310 39),Z1222,Z2332,Z3488⟩,⟨Z609,Z1413,(R Z2671 u50 50),Z3762⟩,⟨Z778,Z1547,(R (R Z2960 u113 113) u123 123),Z3929⟩,⟨(R u18 Z981 18),(R u39 Z2021 39),Z3220,Z4061⟩⟩,⟨⟨Z394,Z1265,(R (R Z2377 u102 102) u106 106),Z3551⟩,⟨Z631,Z1439,(R (R (R Z2751 u85 85) u101 101) u113 113),Z3823⟩,⟨Z794,(R (R Z1628 u31 31) u64 64),(R (R Z3017 u106 106) u114 114),Z3952⟩,⟨(R Z1048 u17 17),(R u59 Z2173 59),(R u127 Z3261 127),(R u97 Z4086 97)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4131,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1155 u31 31) u55 55),Z2240,Z3335⟩,⟨(R (R (R Z510 u66 66) u73 73) u106 106),(R u82 Z1328 82),Z2465,Z3632⟩,⟨Z707,Z1501,(R u127 Z2841 127),Z3875⟩,⟨Z825,(R u34 Z1811 34),(R Z3097 u64 64),Z3980⟩⟩,⟨⟨⟨Z249,Z4161,Z249,Z249⟩,Z1197,(R (R Z2299 u47 47) u61 61),Z3434⟩,⟨(R (R Z560 u67 67) u73 73),(R Z1389 u123 123),(R u59 Z2602 59),Z3726⟩,⟨Z751,Z1532,Z2907,Z3912⟩,⟨Z950,(R u39 Z1962 39),(R u127 Z3162 127),Z4045⟩⟩,⟨⟨Z334,Z1226,Z2339,Z3495⟩,⟨Z614,Z1424,Z2691,Z3773⟩,⟨Z782,Z1551,Z2965,Z3935⟩,⟨(R u82 Z998 82),(R (R (R Z2060 u100 100) u102 102) u103 103),Z3225,(R u97 Z4066 97)⟩⟩,⟨⟨Z402,(R (R Z1285 u73 73) u81 81),(R u127 Z2414 127),Z3561⟩,⟨Z643,Z1446,Z2757,Z3830⟩,⟨Z804,Z1643,(R u63 (R u59 Z3025 59) 63),Z3958⟩,⟨(R u18 Z1087 18),(R u59 Z2186 59),(R u127 Z3292 127),(R u97 Z4098 97)⟩⟩⟩,⟨⟨⟨⟨Z159,Z4137,Z159,Z159⟩,(R Z1177 u85 85),Z2255,Z3353⟩,⟨Z518,(R u82 Z1334 82),Z2474,Z3639⟩,⟨Z718,Z1509,(R Z2855 u103 103),Z3881⟩,⟨(R u18 Z891 18),(R u39 Z1855 39),Z3113,Z4025⟩⟩,⟨⟨⟨Z287,Z4165,Z287,Z287⟩,Z1210,(R (R Z2323 u101 101) u105 105),Z3456⟩,⟨Z574,Z1394,(R (R (R Z2641 u99 99) u113 113) u123 123),Z3739⟩,⟨Z759,Z1536,Z2912,Z3916⟩,⟨(R (R Z966 u67 67) u81 81),(R (R (R u39 Z1984 39) u47 47) u55 55),(R u127 Z3166 127),Z4049⟩⟩,⟨⟨Z353,Z1232,Z2344,Z3505⟩,⟨Z618,Z1428,Z2710,Z3801⟩,⟨Z786,(R u127 Z1589 127),(R Z2989 u50 50),Z3939⟩,⟨(R u82 Z1008 82),Z2083,(R u127 Z3248 127),Z4073⟩⟩,⟨⟨(R u1 Z408 1),(R u18 Z1296 18),(R u127 Z2427 127),Z3594⟩,⟨Z660,(R (R Z1469 u31 31) u61 61),(R Z2778 u50 50),Z3847⟩,⟨Z809,Z1655,(R u63 (R u59 Z3035 59) 63),Z3964⟩,⟨(R u18 Z1095 18),(R (R Z2219 u105 105) u123 123),(R u127 Z3296 127),Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4122,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1120 82),Z2224,Z3318⟩,⟨Z429,(R u18 Z1306 18),(R Z2457 u47 47),Z3613⟩,⟨Z671,Z1480,Z2794,Z3856⟩,⟨Z816,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u59 Z3073 59),Z3971⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z4154,(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,Z1184,(R (R Z2271 u100 100) u106 106),Z3380⟩,⟨Z531,(R u59 Z1351 59),Z2486,Z3651⟩,⟨Z724,Z1515,(R (R Z2884 u55 55) u64 64),Z3901⟩,⟨(R u82 Z910 82),(R u34 Z1906 34),(R Z3120 u123 123),Z4034⟩⟩,⟨⟨(R u39 Z307 39),Z1216,Z2329,Z3464⟩,⟨Z597,Z1407,Z2647,Z3759⟩,⟨Z775,Z1542,(R Z2937 u61 61),Z3924⟩,⟨(R u18 Z972 18),(R u39 Z2018 39),(R (R Z3201 u61 61) u64 64),Z4056⟩⟩,⟨⟨Z385,Z1254,Z2365,Z3540⟩,⟨Z625,Z1436,(R (R Z2748 u85 85) u113 113),Z3813⟩,⟨Z791,(R u127 Z1598 127),Z3004,(R u97 Z3948 97)⟩,⟨Z1025,(R u34 Z2131 34),(R u127 Z3255 127),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4128,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1151 u31 31) u55 55),Z2233,Z3327⟩,⟨(R Z484 u2 2),(R u82 Z1322 82),(R Z2461 u64 64),Z3618⟩,⟨Z698,(R Z1497 u85 85),(R (R Z2805 u102 102) u114 114),Z3868⟩,⟨Z820,(R Z1770 u33 33),(R u59 Z3080 59),Z3977⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4158,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1191,Z2281,Z3405⟩,⟨Z548,Z1375,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3686⟩,⟨(R (R Z748 u31 31) u47 47),Z1528,Z2901,Z3907⟩,⟨Z935,(R u34 Z1922 34),(R u127 Z3153 127),Z4040⟩⟩,⟨⟨(R u39 Z315 39),Z1223,Z2333,Z3489⟩,⟨Z610,Z1418,Z2678,Z3763⟩,⟨Z779,Z1548,(R (R Z2961 u105 105) u123 123),Z3930⟩,⟨(R u18 Z984 18),Z2031,Z3221,Z4062⟩⟩,⟨⟨Z397,Z1268,(R (R Z2380 u102 102) u106 106),Z3553⟩,⟨Z632,Z1440,(R (R (R Z2752 u85 85) u101 101) u113 113),Z3826⟩,⟨Z795,(R (R Z1629 u31 31) u64 64),(R u63 (R u59 Z3019 59) 63),Z3955⟩,⟨Z1076,(R u59 Z2178 59),(R u127 Z3262 127),(R u97 Z4092 97)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4132,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1161,Z2241,Z3337⟩,⟨Z512,(R u82 Z1329 82),Z2466,Z3633⟩,⟨Z709,Z1502,(R u127 Z2843 127),Z3877⟩,⟨Z827,(R u34 Z1813 34),Z3109,Z4019⟩⟩,⟨⟨⟨Z261,Z4162,Z261,Z261⟩,Z1200,(R (R Z2300 u47 47) u61 61),Z3445⟩,⟨(R (R Z564 u67 67) u73 73),(R Z1390 u123 123),(R u59 Z2603 59),Z3729⟩,⟨Z754,Z1533,Z2909,Z3913⟩,⟨Z952,(R (R (R u39 Z1979 39) u47 47) u55 55),(R u127 Z3163 127),Z4046⟩⟩,⟨⟨(R (R (R Z348 u67 67) u69 69) u103 103),Z1227,Z2341,Z3496⟩,⟨Z615,Z1425,(R (R Z2696 u100 100) u114 114),Z3794⟩,⟨Z783,(R u127 Z1583 127),Z2966,Z3936⟩,⟨(R u82 Z999 82),Z2070,Z3226,Z4068⟩⟩,⟨⟨Z403,(R (R Z1286 u73 73) u81 81),(R u127 Z2418 127),Z3582⟩,⟨Z647,Z1447,Z2762,Z3831⟩,⟨Z805,Z1646,(R u63 (R u59 Z3029 59) 63),Z3959⟩,⟨(R u18 Z1089 18),(R u59 Z2190 59),(R u127 Z3293 127),(R u97 Z4100 97)⟩⟩⟩,⟨⟨⟨⟨(R Z165 u2 2),Z4138,(R Z165 u2 2),(R Z165 u2 2)⟩,(R Z1179 u85 85),Z2256,Z3355⟩,⟨Z519,Z1341,Z2479,Z3641⟩,⟨Z719,Z1510,Z2859,Z3895⟩,⟨(R u18 Z894 18),(R u39 Z1866 39),Z3114,Z4030⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u102 102),Z4166,(R (R (R Z295 u66 66) u69 69) u102 102),(R (R (R Z295 u66 66) u69 69) u102 102)⟩,Z1211,(R (R Z2324 u101 101) u105 105),Z3458⟩,⟨Z575,Z1399,(R (R Z2642 u113 113) u123 123),Z3741⟩,⟨Z761,Z1538,(R u59 Z2915 59),Z3917⟩,⟨(R (R Z967 u67 67) u81 81),Z2011,Z3177,Z4050⟩⟩,⟨⟨Z375,Z1233,Z2345,Z3517⟩,⟨Z619,Z1429,(R (R Z2721 u55 55) u61 61),Z3803⟩,⟨Z787,(R u127 Z1592 127),(R Z2991 u50 50),Z3940⟩,⟨(R u82 Z1009 82),(R Z2088 u33 33),(R u127 Z3250 127),Z4074⟩⟩,⟨⟨(R u1 Z414 1),(R u18 Z1297 18),(R Z2430 u103 103),Z3595⟩,⟨(R (R Z665 u69 69) u73 73),(R (R Z1470 u31 31) u61 61),(R Z2779 u50 50),Z3848⟩,⟨Z811,Z1656,(R u63 (R u59 Z3036 59) 63),Z3965⟩,⟨(R u82 Z1113 82),(R (R (R Z2220 u99 99) u105 105) u123 123),(R u127 Z3297 127),Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z4123,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1121 82),Z2228,Z3319⟩,⟨Z460,(R u18 Z1308 18),(R (R Z2458 u47 47) u64 64),Z3614⟩,⟨Z679,(R Z1494 u85 85),(R (R Z2800 u102 102) u114 114),Z3860⟩,⟨Z817,(R u39 Z1751 39),(R u59 Z3074 59),Z3972⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4155,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1187,(R (R Z2273 u100 100) u106 106),Z3395⟩,⟨Z536,(R u59 Z1361 59),Z2487,Z3661⟩,⟨Z726,Z1516,Z2891,Z3902⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1910 34),(R Z3122 u123 123),Z4035⟩⟩,⟨⟨Z308,Z1217,Z2330,Z3465⟩,⟨Z598,Z1411,Z2652,Z3760⟩,⟨Z776,Z1545,Z2945,Z3925⟩,⟨(R u18 Z973 18),(R u39 Z2019 39),Z3210,Z4059⟩⟩,⟨⟨Z386,(R Z1259 u17 17),Z2371,Z3542⟩,⟨Z628,Z1437,(R (R (R Z2749 u85 85) u101 101) u113 113),Z3814⟩,⟨Z792,(R u127 Z1599 127),(R (R Z3015 u106 106) u114 114),Z3950⟩,⟨Z1037,(R u34 Z2137 34),(R u127 Z3256 127),(R u97 Z4082 97)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4129,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1153 u31 31) u55 55),Z2235,Z3328⟩,⟨Z497,(R u82 Z1323 82),Z2462,Z3619⟩,⟨Z700,(R Z1499 u85 85),(R u127 Z2834 127),Z3873⟩,⟨Z822,(R u34 Z1801 34),(R u59 Z3081 59),Z3978⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4159,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1192,Z2285,Z3420⟩,⟨Z557,Z1379,Z2594,Z3688⟩,⟨(R (R Z749 u31 31) u47 47),Z1529,Z2903,Z3908⟩,⟨(R Z941 u17 17),(R u34 Z1923 34),(R u127 Z3154 127),Z4041⟩⟩,⟨⟨(R u39 Z318 39),Z1224,Z2336,Z3491⟩,⟨Z612,Z1421,Z2680,Z3764⟩,⟨Z780,Z1549,(R (R (R Z2962 u105 105) u113 113) u123 123),Z3931⟩,⟨(R u18 Z985 18),Z2057,Z3222,Z4063⟩⟩,⟨⟨Z400,Z1274,(R (R Z2381 u102 102) u106 106),Z3559⟩,⟨Z633,Z1441,Z2753,Z3827⟩,⟨Z796,(R (R Z1630 u31 31) u64 64),(R u63 (R u59 Z3023 59) 63),Z3956⟩,⟨(R u18 Z1081 18),(R u59 Z2180 59),(R u127 (R Z3263 u123 123) 127),(R u97 Z4094 97)⟩⟩⟩,⟨⟨⟨⟨Z146,Z4135,Z146,Z146⟩,Z1162,Z2242,Z3339⟩,⟨Z513,(R u82 Z1331 82),Z2468,Z3635⟩,⟨Z712,Z1503,(R u127 Z2847 127),Z3878⟩,⟨Z828,(R u34 Z1814 34),Z3111,(R u97 Z4021 97)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4163,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1202,(R (R Z2302 u47 47) u61 61),Z3451⟩,⟨Z565,(R Z1392 u123 123),(R u59 Z2614 59),Z3733⟩,⟨Z755,Z1534,Z2910,Z3914⟩,⟨Z961,(R (R (R u39 Z1982 39) u47 47) u55 55),(R u127 Z3164 127),Z4047⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u103 103),Z1228,Z2342,Z3498⟩,⟨Z616,Z1426,(R (R Z2697 u100 100) u114 114),Z3799⟩,⟨Z784,(R u127 Z1586 127),Z2977,Z3937⟩,⟨(R u82 Z1000 82),Z2076,Z3227,Z4069⟩⟩,⟨⟨Z404,(R u18 Z1290 18),(R u127 Z2420 127),Z3589⟩,⟨Z648,Z1455,Z2767,Z3832⟩,⟨Z806,Z1653,(R u63 (R u59 Z3030 59) 63),Z3960⟩,⟨(R u18 Z1093 18),Z2203,(R u127 Z3294 127),(R u97 Z4102 97)⟩⟩⟩,⟨⟨⟨⟨Z184,Z4139,Z184,Z184⟩,Z1180,Z2259,Z3372⟩,⟨Z522,(R u59 Z1345 59),Z2483,Z3642⟩,⟨Z720,Z1512,(R (R Z2880 u55 55) u64 64),Z3896⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u39 Z1867 39),Z3117,Z4031⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),Z4167,(R (R (R Z296 u66 66) u69 69) u102 102),(R (R (R Z296 u66 66) u69 69) u102 102)⟩,Z1212,(R Z2325 u105 105),Z3460⟩,⟨Z581,Z1400,(R (R (R Z2644 u99 99) u113 113) u123 123),Z3745⟩,⟨Z771,Z1539,(R u59 Z2916 59),Z3918⟩,⟨(R (R Z969 u67 67) u81 81),(R u39 Z2013 39),(R (R Z3198 u61 61) u64 64),(R u97 Z4052 97)⟩⟩,⟨⟨Z377,Z1235,Z2354,Z3525⟩,⟨Z620,Z1430,(R (R Z2724 u55 55) u61 61),Z3808⟩,⟨Z788,(R u127 Z1594 127),Z2992,Z3944⟩,⟨(R u82 Z1011 82),(R u34 Z2119 34),(R u127 Z3251 127),Z4075⟩⟩,⟨⟨(R u1 Z417 1),(R u18 Z1299 18),Z2435,Z3596⟩,⟨(R (R Z666 u69 69) u73 73),(R (R Z1471 u31 31) u61 61),Z2781,Z3849⟩,⟨Z813,Z1657,(R u63 (R u59 Z3037 59) 63),Z3966⟩,⟨(R u82 Z1114 82),(R (R Z2221 u99 99) u123 123),(R u127 Z3299 127),Z4119⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
