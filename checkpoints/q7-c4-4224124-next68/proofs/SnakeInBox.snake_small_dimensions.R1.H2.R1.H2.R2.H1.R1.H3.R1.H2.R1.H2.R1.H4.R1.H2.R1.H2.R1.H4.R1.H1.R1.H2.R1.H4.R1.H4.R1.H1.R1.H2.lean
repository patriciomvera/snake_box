import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s1640691 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 9150418326558640242840) (lf 134156727894194) (lf 1876160)) (node (lf 10134659219) (lf 56630687948871) (lf 3457327) (lf 10134659219)) (node (lf 10805829787) (lf 63228026200147) (lf 100065222246416) (lf 10805829787)) (node (lf 368683) (lf 1567303803253391388) (lf 128653464518686) (lf 368683))) (node (node (lf 11208351879) (lf 139101174472891) (lf 9298276040562678857908) (lf 2031683)) (node (lf 47830836387863) (lf 14564335817) (lf 3178821) (lf 47830836387863)) (node (lf 123708011454621) (lf 14832804051) (lf 10200834072) (lf 123708011454621)) (node (lf 797232803100295312) (lf 8265136760400524181660) (lf 100067235512366) (lf 797232803100295312))) (node (node (lf 11476787339) (lf 1499295) (lf 3187075) (lf 128657222615126)) (node (lf 1269787) (lf 129206509461643) (lf 3440987) (lf 1269787)) (node (lf 1482921) (lf 1777753) (lf 16912678936) (lf 1482921)) (node (lf 12416622771) (lf 1908965) (lf 12886392886) (lf 12416622771))) (node (node (lf 43432789794823) (lf 1663171) (lf 3244315) (lf 15436914790)) (node (lf 1286173) (lf 183623744045070) (lf 3391859) (lf 1286173)) (node (lf 12416524455) (lf 136903761928345) (lf 16644276252) (lf 12416524455)) (node (lf 101717107859607) (lf 1117020815994978472) (lf 113262180548666) (lf 101717107859607)))) (node (node (node (lf 1597575) (lf 1414163272303001642) (lf 204517015191604) (lf 2031808)) (node (lf 14161207443) (lf 127007486189767) (lf 3424567) (lf 14161207443)) (node (lf 18144022470681) (lf 63228026183699) (lf 113259361976336) (lf 18144022470681)) (node (lf 12685025453) (lf 123709890977949) (lf 12215148598) (lf 12685025453))) (node (node (lf 13356032135) (lf 106115557073053) (lf 136905574121688) (lf 117661569302606)) (node (lf 118209782161559) (lf 14564270217) (lf 3342661) (lf 118209782161559)) (node (lf 123708011454609) (lf 16443482325) (lf 12886147096) (lf 123708011454609)) (node (lf 63225878454323) (lf 123709823844560) (lf 13087653934) (lf 63225878454323))) (node (node (lf 13624500363) (lf 12953559217) (lf 3350935) (lf 15034171482)) (node (lf 50031738724379) (lf 8634004080183119200394) (lf 3244381) (lf 50031738724379)) (node (lf 1876149) (lf 136903762043093) (lf 95667980976156) (lf 1876149)) (node (lf 16443187381) (lf 196819494387750) (lf 117659958689846) (lf 16443187381))) (node (node (lf 1187857) (lf 1646787) (lf 3440927) (lf 2064613)) (node (lf 85837127663781805736280084) (lf 114363102445710) (lf 3539315) (lf 85837127663781805736280084)) (node (lf 15637881001) (lf 1558296054712647754) (lf 95668115193886) (lf 15637881001)) (node (lf 136901614297269) (lf 15772434602) (lf 15369453626) (lf 136901614297269)))) (node (node (node (lf 1335443) (lf 103916399648939) (lf 139104664576213) (lf 14362894422)) (node (lf 15944596496403) (lf 7896134315035445444742) (lf 3391803) (lf 15944596496403)) (node (lf 123705863954589) (lf 133605092909203) (lf 15369109520) (lf 123705863954589)) (node (lf 166029410254886) (lf 139103322218709) (lf 13825761358) (lf 166029410254886))) (node (node (lf 110512261177481) (lf 9298010295745849426076) (lf 1121530463204868280) (lf 128656685744206)) (node (lf 1253401) (lf 58829979639883) (lf 3490127) (lf 1253401)) (node (lf 417827) (lf 1540279456911474710) (lf 117657945423896) (lf 417827)) (node (lf 63225878437907) (lf 1859683) (lf 15033810990) (lf 63225878437907))) (node (node (lf 9887797121270329483274) (lf 12953460897) (lf 3547567) (lf 16644784218)) (node (lf 50031738740763) (lf 14832738507) (lf 3342691) (lf 50031738740763)) (node (lf 56628003282983) (lf 136903762043081) (lf 13087506460) (lf 56628003282983)) (node (lf 1396146674501828646) (lf 1044962122311188646) (lf 126456051843126) (lf 1396146674501828646))) (node (node (lf 7674566190327676371080) (lf 1745097) (lf 3178789) (lf 16913317990)) (node (lf 8117414157133615939732) (lf 123709085573321) (lf 3449251) (lf 8117414157133615939732)) (node (lf 58827026571307) (lf 121510733439179) (lf 10603749406) (lf 58827026571307)) (node (lf 106115288703129) (lf 1990771) (lf 16644522042) (lf 106115288703129)))) (node (node (node (lf 4764917767) (lf 33539064438813) (lf 136905641074869) (lf 15436636262)) (node (lf 1237015) (lf 14027399367) (lf 3522875) (lf 1237015)) (node (lf 106113677893785) (lf 1744981) (lf 16644177936) (lf 106113677893785)) (node (lf 11745452199) (lf 139103322218653) (lf 16241279011) (lf 11745452199))) (node (node (lf 900812294652559497) (lf 1581215) (lf 139104597278908) (lf 119861129461846)) (node (lf 101715631349897) (lf 129207314784459) (lf 3473751) (lf 101715631349897)) (node (lf 1466531) (lf 118761685926086) (lf 126454038577176) (lf 1466531)) (node (lf 8929061901273753084066) (lf 8634112179769926238370) (lf 133052584837166) (lf 8929061901273753084066))) (node (node (lf 25840603766799) (lf 614467) (lf 3391763) (lf 15705309290)) (node (lf 120407194820755) (lf 14832738445) (lf 3391851) (lf 120407194820755)) (node (lf 127004935774343) (lf 136903762026649) (lf 15369207836) (lf 127004935774343)) (node (lf 12416639155) (lf 136904835915945) (lf 16912924726) (lf 12416639155))) (node (node (lf 7674638256168252833928) (lf 1876181) (lf 3326245) (lf 16644980850)) (node (lf 1288047087694561294) (lf 941365585509941392) (lf 85771570872336) (lf 1288047087694561294)) (node (lf 90067113590792198824411146) (lf 120960977551514) (lf 119857371365406) (lf 90067113590792198824411146)) (node (lf 136902151184553) (lf 1666395090623021106) (lf 13825998926) (lf 136902151184553))))) (node (node (node (node (lf 1138823) (lf 1531963) (lf 134156727763122) (lf 15436611686)) (node (lf 12013707411) (lf 47834057990151) (lf 3506479) (lf 12013707411)) (node (lf 10805829783) (lf 63228026216531) (lf 102264245534736) (lf 10805829783)) (node (lf 11879686315) (lf 123709890978005) (lf 133051511095326) (lf 11879686315))) (node (node (lf 13355835527) (lf 139100906021037) (lf 136905641238745) (lf 2031811)) (node (lf 47832447000599) (lf 15638077641) (lf 3227973) (lf 47832447000599)) (node (lf 106113677861009) (lf 16443416787) (lf 95667712540696) (lf 106113677861009)) (node (lf 1466419) (lf 9298154428528259072156) (lf 102266258800686) (lf 1466419))) (node (node (lf 13624270987) (lf 1433759) (lf 3227907) (lf 133055269191766)) (node (lf 17044376608787) (lf 129207314768011) (lf 3473755) (lf 17044376608787)) (node (lf 1876137) (lf 48934106603545) (lf 86871887822876) (lf 1876137)) (node (lf 12685058227) (lf 2007269) (lf 12214362166) (lf 12685058227))) (node (node (lf 43433863667727) (lf 1728707) (lf 3391773) (lf 15705350250)) (node (lf 51129237069837) (lf 183623744012302) (lf 3424627) (lf 51129237069837)) (node (lf 15637749927) (lf 8265118743802991411352) (lf 16912711708) (lf 15637749927)) (node (lf 1515577) (lf 1925227) (lf 117660227125306) (lf 1515577)))) (node (node (node (lf 1204363) (lf 1414163272303001626) (lf 139104933028083) (lf 2064576)) (node (lf 12013756563) (lf 127008023060679) (lf 3473719) (lf 12013756563)) (node (lf 18144022470673) (lf 120410953392339) (lf 117657408552976) (lf 18144022470673)) (node (lf 12684992653) (lf 139103053766869) (lf 1572899) (lf 12684992653))) (node (node (lf 7305658333200028598407) (lf 139101174472877) (lf 136905574121656) (lf 119860592590926)) (node (lf 118209782210711) (lf 8560262142083443769480) (lf 3408207) (lf 118209782210711)) (node (lf 7084274890716363292816) (lf 1761367) (lf 10201096216) (lf 7084274890716363292816)) (node (lf 32439284424723) (lf 123709823844512) (lf 113261375242286) (lf 32439284424723))) (node (node (lf 15944059559947) (lf 12953559201) (lf 3449251) (lf 126458467762266)) (node (lf 32437673615379) (lf 8634058123378647646346) (lf 3318163) (lf 32437673615379)) (node (lf 1026919682631073954) (lf 123709622509769) (lf 100066027552796) (lf 1026919682631073954)) (node (lf 16443220149) (lf 196819494158374) (lf 119858981978166) (lf 16443220149))) (node (node (lf 1224996691971784716) (lf 1679555) (lf 3473695) (lf 128658296356966)) (node (lf 85837127663781805736280076) (lf 113813011087502) (lf 3277173) (lf 85837127663781805736280076)) (node (lf 15637749897) (lf 1558296054712647706) (lf 100066161770526) (lf 15637749897)) (node (lf 136902151184567) (lf 15772237994) (lf 126456320278586) (lf 136902151184567)))) (node (node (node (lf 1597587) (lf 12550824107) (lf 139104664576181) (lf 14631329882)) (node (lf 29139004497941) (lf 8486430125394151096454) (lf 3440955) (lf 29139004497941)) (node (lf 123705863954585) (lf 8043744303020015894674) (lf 126453501706256) (lf 123705863954585)) (node (lf 166029410254862) (lf 123709890928797) (lf 14362001443) (lf 166029410254862))) (node (node (lf 110512261243017) (lf 1581243) (lf 139104664395965) (lf 133054732320846)) (node (lf 84628054252200188107210772) (lf 50033081278475) (lf 3539279) (lf 84628054252200188107210772)) (node (lf 811043) (lf 1540279456911376406) (lf 119856968712216) (lf 811043)) (node (lf 133603213615283) (lf 63229100089443) (lf 15369355310) (lf 133603213615283))) (node (node (lf 774704907479523466) (lf 106115557171361) (lf 3244301) (lf 16913219674)) (node (lf 85231410240267290920763402) (lf 13758980237) (lf 3408231) (lf 85231410240267290920763402)) (node (lf 30239724199943) (lf 136903762043033) (lf 117658213859356) (lf 30239724199943)) (node (lf 1396146674501828630) (lf 127558852591782) (lf 128655075131446) (lf 1396146674501828630))) (node (node (lf 7674638247921714299016) (lf 1876169) (lf 3227941) (lf 133056611369066)) (node (lf 1302559) (lf 123709085573265) (lf 3187075) (lf 1302559)) (node (lf 32438747488267) (lf 120410684874907) (lf 13087522846) (lf 32438747488267)) (node (lf 136902151184565) (lf 1666395641519816786) (lf 16912957498) (lf 136902151184565)))) (node (node (node (lf 9597689991) (lf 1423171021246464044) (lf 9298276040563618513076) (lf 15704342595)) (node (lf 17044108140563) (lf 14564270279) (lf 3277117) (lf 17044108140563)) (node (lf 123705863938201) (lf 6241820755) (lf 16912613392) (lf 123705863938201)) (node (lf 11745452175) (lf 139103053717661) (lf 2031779) (lf 11745452175))) (node (node (lf 2885902347) (lf 1532087) (lf 16980345020) (lf 15034138710)) (node (lf 7969822186296669536392) (lf 120410282221707) (lf 3490135) (lf 7969822186296669536392)) (node (lf 1859747) (lf 118761685926038) (lf 128653061865496) (lf 1859747)) (node (lf 1482805) (lf 8929260084949279064226) (lf 16644423726) (lf 1482805))) (node (node (lf 43432789811215) (lf 680003) (lf 3424531) (lf 16242180210)) (node (lf 120409073901723) (lf 990906280989769868) (lf 3457387) (lf 120409073901723)) (node (lf 6715398561535624495238) (lf 136904298930377) (lf 126454307012636) (lf 6715398561535624495238)) (node (lf 101717107957911) (lf 128108608430249) (lf 12886425658) (lf 101717107957911))) (node (node (lf 1204243) (lf 1026937276964864194) (lf 3309867) (lf 16913416306)) (node (lf 1288046537603203086) (lf 1008921229187940496) (lf 86871082516496) (lf 1288046537603203086)) (node (lf 129204361732267) (lf 120410617757850) (lf 15033679902) (lf 129204361732267)) (node (lf 136902151184537) (lf 134706483716307) (lf 14362869846) (lf 136902151184537))))) (node (node (node (node (lf 1204359) (lf 33539064487979) (lf 133605831098546) (lf 15705047146)) (node (lf 10403111059) (lf 56630151012359) (lf 3522863) (lf 10403111059)) (node (lf 10805829775) (lf 50033618214931) (lf 12886081552) (lf 10805829775)) (node (lf 12684992683) (lf 123709890977997) (lf 16644292638) (lf 12684992683))) (node (node (lf 11208417415) (lf 139100906021021) (lf 136905641238713) (lf 2064451)) (node (lf 47832447049751) (lf 14027399305) (lf 3260741) (lf 47832447049751)) (node (lf 123705863905425) (lf 14832836821) (lf 100065759117336) (lf 123705863905425)) (node (lf 32439284441139) (lf 123709890961617) (lf 12886327342) (lf 32439284441139))) (node (node (lf 11476885643) (lf 864793395251757214) (lf 3293443) (lf 16644751446)) (node (lf 32437673631771) (lf 8634058124478226456770) (lf 3490139) (lf 32437673631771)) (node (lf 1482925) (lf 48934106505241) (lf 10469269532) (lf 1482925)) (node (lf 16443154611) (lf 1892455) (lf 13087719478) (lf 16443154611))) (node (node (lf 113811198828687) (lf 1859779) (lf 3490077) (lf 16242221170)) (node (lf 51131384569877) (lf 114363102478534) (lf 3473779) (lf 51131384569877)) (node (lf 15637815465) (lf 9150562459341049888920) (lf 10603487262) (lf 15637815465)) (node (lf 31339772813337) (lf 1630361895557480490) (lf 119859250413626) (lf 31339772813337)))) (node (node (node (lf 1335435) (lf 1414163272302936090) (lf 136905641320661) (lf 13826023502)) (node (lf 14161240211) (lf 127008023109831) (lf 3506487) (lf 14161240211)) (node (lf 18144022437905) (lf 133605092925651) (lf 119856431841296) (lf 18144022437905)) (node (lf 1433647) (lf 139103053766861) (lf 1573027) (lf 1433647))) (node (node (lf 13745036271623) (lf 139101174472861) (lf 136905573990584) (lf 15034073166)) (node (lf 118209782145159) (lf 1663051) (lf 3440975) (lf 118209782145159)) (node (lf 319523) (lf 48934106587207) (lf 13087473688) (lf 319523)) (node (lf 63225878470707) (lf 123709823778976) (lf 117659421818926) (lf 63225878470707))) (node (node (lf 24740957921293) (lf 12953526449) (lf 3482023) (lf 128657491050586)) (node (lf 50029859659795) (lf 1679437) (lf 3514795) (lf 50029859659795)) (node (lf 1368103) (lf 136904298930391) (lf 102265050841116) (lf 1368103)) (node (lf 1499191) (lf 127558852821190) (lf 15033876534) (lf 1499191))) (node (node (lf 1224996691971784712) (lf 1745091) (lf 3490079) (lf 133056342933606)) (node (lf 103914654638235) (lf 123709085573325) (lf 3342709) (lf 103914654638235)) (node (lf 1400875) (lf 1558296054712582170) (lf 102265185058846) (lf 1400875)) (node (lf 136901614297257) (lf 129207784521898) (lf 128655343566906) (lf 136901614297257)))) (node (node (node (lf 873787397950750854) (lf 1548349) (lf 139104933028053) (lf 1835203)) (node (lf 46731190542357) (lf 8486466154191170060422) (lf 3473723) (lf 46731190542357)) (node (lf 123705863954577) (lf 8929188018558074372242) (lf 128652524994576) (lf 123705863954577)) (node (lf 166029410222094) (lf 139103322218701) (lf 14362632278) (lf 166029410222094))) (node (node (lf 756688309946753158) (lf 1581239) (lf 16980541660) (lf 16644685902)) (node (lf 84628054252200188107210760) (lf 120410416455883) (lf 3408215) (lf 84628054252200188107210760)) (node (lf 1368227) (lf 1540278906820018198) (lf 15033630744) (lf 1368227)) (node (lf 133603213631667) (lf 13060772241828601151522) (lf 126455514972206) (lf 133603213631667))) (node (node (lf 918828892453707914) (lf 869298094524989600) (lf 3457297) (lf 1876192)) (node (lf 120407060603019) (lf 14832771277) (lf 3424615) (lf 120407060603019)) (node (lf 56628540203047) (lf 136904298930389) (lf 119857237147676) (lf 56628540203047)) (node (lf 1396146674501730326) (lf 127008761233574) (lf 133053121708086) (lf 1396146674501730326))) (node (node (lf 7674638256168252850316) (lf 1745101) (lf 3260709) (lf 16644915306)) (node (lf 1288047087694594070) (lf 123709085556881) (lf 3416479) (lf 1288047087694594070)) (node (lf 58827831894059) (lf 120960977617098) (lf 113260301500446) (lf 58827831894059)) (node (lf 136901614280857) (lf 1666395641519816754) (lf 1572931) (lf 136901614280857)))) (node (node (node (lf 13355786375) (lf 1423171020843745308) (lf 9150688575524852891828) (lf 15705071722)) (node (lf 47830433718291) (lf 15638012103) (lf 3350935) (lf 47830433718291)) (node (lf 106113677893777) (lf 7852433491) (lf 85772107743256) (lf 106113677893777)) (node (lf 106114751766673) (lf 139103053652125) (lf 2064419) (lf 106114751766673))) (node (node (lf 9597722763) (lf 1532063) (lf 139104597278908) (lf 15369683030)) (node (lf 7969822190145161576584) (lf 129206375243915) (lf 3539287) (lf 7969822190145161576584)) (node (lf 1315079681447624738) (lf 118761685827734) (lf 133051108442136) (lf 1315079681447624738)) (node (lf 7852171315) (lf 8929278099347788546210) (lf 16912859182) (lf 7852171315))) (node (node (lf 43433863553039) (lf 811075) (lf 3522835) (lf 2031840)) (node (lf 120409073868939) (lf 1695823) (lf 3285391) (lf 120409073868939)) (node (lf 1384489) (lf 123709622395033) (lf 128653330300956) (lf 1384489)) (node (lf 12416639143) (lf 136904835670185) (lf 12482797626) (lf 12416639143))) (node (node (lf 3422773267) (lf 1630279) (lf 3408175) (lf 2064632)) (node (lf 88521357615255) (lf 1728595) (lf 10939924496) (lf 88521357615255)) (node (lf 129205167038635) (lf 1810525) (lf 15369224222) (lf 129205167038635)) (node (lf 136901614182553) (lf 134706483716275) (lf 14631305306) (lf 136901614182553))))) (node (node (node (node (lf 1335431) (lf 32439015923739) (lf 2007157) (lf 16241918066)) (node (lf 12013723795) (lf 118211393167559) (lf 3408183) (lf 12013723795)) (node (lf 1318945) (lf 63227757748243) (lf 13087408144) (lf 1318945)) (node (lf 11611234445) (lf 139103322218715) (lf 16912728094) (lf 11611234445))) (node (node (lf 13355901063) (lf 139101174472885) (lf 136905641107641) (lf 2064579)) (node (lf 118207768879239) (lf 15638143177) (lf 3293509) (lf 118207768879239)) (node (lf 123708011454617) (lf 16443449557) (lf 102264782405656) (lf 123708011454617)) (node (lf 63225610018867) (lf 123709890961569) (lf 11677491246) (lf 63225610018867))) (node (node (lf 13624369291) (lf 12953559225) (lf 3326211) (lf 16913186902)) (node (lf 50029859676187) (lf 8043708269824413548682) (lf 3539291) (lf 50029859676187)) (node (lf 1876141) (lf 123709622509781) (lf 10940022812) (lf 1876141)) (node (lf 12685090997) (lf 196819494387782) (lf 113261912113206) (lf 12685090997))) (node (node (lf 6420178585566483398790) (lf 1459212463857270850) (lf 3408159) (lf 2031845)) (node (lf 85835946946058649289785356) (lf 114363102478478) (lf 3506547) (lf 85835946946058649289785356)) (node (lf 12416524425) (lf 1794139) (lf 10940039198) (lf 12416524425)) (node (lf 31339772715033) (lf 15772434634) (lf 15033909306) (lf 31339772715033)))) (node (node (node (lf 1597579) (lf 1414162721943142426) (lf 136905641320629) (lf 14362001475)) (node (lf 14161436819) (lf 118211393151111) (lf 3522871) (lf 14161436819)) (node (lf 18143888220177) (lf 133605361377491) (lf 15033565200) (lf 18143888220177)) (node (lf 25841409253391) (lf 139103053766813) (lf 1597603) (lf 25841409253391))) (node (node (lf 40133852274697) (lf 7084401006900703232156) (lf 136904768684216) (lf 15369617486)) (node (lf 6715326495144419672198) (lf 50033081294923) (lf 3457359) (lf 6715326495144419672198)) (node (lf 352291) (lf 1540279456911474758) (lf 113259898847256) (lf 352291)) (node (lf 63225610002451) (lf 123709555343520) (lf 119858445107246) (lf 63225610002451))) (node (node (lf 42333143965709) (lf 12953526433) (lf 3514795) (lf 133055537627226)) (node (lf 32437673615371) (lf 14027432139) (lf 3162467) (lf 32437673615371)) (node (lf 30239724216359) (lf 123709622509721) (lf 12886179868) (lf 30239724216359)) (node (lf 31339772796967) (lf 127558852821158) (lf 15369420854) (lf 31339772796967))) (node (node (lf 88520417992841) (lf 1679561) (lf 3522847) (lf 16644882534)) (node (lf 8117288054694580748428) (lf 114912858316945) (lf 3252619) (lf 8117288054694580748428)) (node (lf 32438747504683) (lf 1558295504352788506) (lf 12886196254) (lf 32438747504683)) (node (lf 136901614297241) (lf 129207784521898) (lf 133053390143546) (lf 136901614297241)))) (node (node (node (lf 2617319431) (lf 33539064504349) (lf 139104933028021) (lf 1876163)) (node (lf 954862087519248530) (lf 1646665) (lf 3506491) (lf 954862087519248530)) (node (lf 123708011454623) (lf 8929206032956583854226) (lf 133050571571216) (lf 123708011454623)) (node (lf 1360112928808026126) (lf 123709890863261) (lf 1835171) (lf 1360112928808026126))) (node (node (lf 900812294652502150) (lf 1581231) (lf 16980541628) (lf 16913121358)) (node (lf 101715631349911) (lf 129206509478091) (lf 3424599) (lf 101715631349911)) (node (lf 1400995) (lf 119311441748167) (lf 15369175064) (lf 1400995)) (node (lf 6863008549520194945170) (lf 133606435250403) (lf 128654538260526) (lf 6863008549520194945170))) (node (node (lf 1171471) (lf 581699) (lf 3522833) (lf 15436873830)) (node (lf 120409073885339) (lf 14027432077) (lf 3457383) (lf 120409073885339)) (node (lf 56628003266567) (lf 123709622493337) (lf 15033663516) (lf 56628003266567)) (node (lf 1396146124410372118) (lf 136904835915977) (lf 16644489270) (lf 1396146124410372118))) (node (node (lf 7674638256168252850312) (lf 1876173) (lf 3309861) (lf 16913350762)) (node (lf 1288047087694594062) (lf 123709085524113) (lf 83572547584016) (lf 1288047087694594062)) (node (lf 58827026554891) (lf 120960977617050) (lf 117658348077086) (lf 58827026554891)) (node (lf 106115288604825) (lf 1666395641519685682) (lf 1597632) (lf 106115288604825)))) (node (node (node (lf 10134610055) (lf 106115557187741) (lf 9298262528114529304756) (lf 16241942642)) (node (lf 30238650343447) (lf 13490512009) (lf 3547567) (lf 30238650343447)) (node (lf 123705863938193) (lf 14564368595) (lf 86871619387416) (lf 123705863938193)) (node (lf 106114751733905) (lf 9298167940976811344076) (lf 2064547) (lf 106114751733905))) (node (node (lf 11476770955) (lf 1499311) (lf 3162371) (lf 126458199326806)) (node (lf 7969822190145161560200) (lf 129207314800843) (lf 3391835) (lf 7969822190145161560200)) (node (lf 1417385) (lf 118211594469526) (lf 16644243480) (lf 1417385)) (node (lf 4094107701) (lf 1876195) (lf 102266795671606) (lf 4094107701))) (node (node (lf 25840603750407) (lf 1630403) (lf 3424537) (lf 2064608)) (node (lf 6862900449933387776138) (lf 183623744045126) (lf 3482023) (lf 6862900449933387776138)) (node (lf 11879653543) (lf 136904298930329) (lf 133051376877596) (lf 11879653543)) (node (lf 12416639127) (lf 1049465172316979368) (lf 13087752250) (lf 12416639127))) (node (node (lf 82814444134824463330082835) (lf 47834058006599) (lf 3440943) (lf 82814444134824463330082835)) (node (lf 88521357615247) (lf 50033618231379) (lf 95667175669776) (lf 88521357615247)) (node (lf 6862972516324592599178) (lf 51133398229021) (lf 126454441230366) (lf 6862972516324592599178)) (node (lf 7084382990303170461848) (lf 134156727894226) (lf 1835200) (lf 7084382990303170461848))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19fe12b825d078d 0x64a340c2a104f5 0x13c423f468380b2 0xb9a342c4d508ff) (w 0xedc1e642ef85de 0x135e22684d68d0f 0xba2344c2bf06e9 0xb3c340468b803e)) (q (w 0x11ba347c2e90d1b 0x5540c8446f88a2 0x120426f846a8d23 0x98413283e68d27) (w 0x1a5e06880f68d2b 0x64a347c68f05d5 0xa8419e469982ea 0x7040db469b8532))) (q (q (w 0x1a7e0c284368d3b 0x17f42ff83870c15 0xeb418f868c8d43 0x1a8e1bc83770756) (w 0x17ca352c387024e 0x176a10fc60b043e 0x87e10f822d044a 0x1a9e11c82370ad1)) (q (w 0x10c2257c4df095d 0xf0c33381fb06be 0x133425844318782 0x112c24444b18906) (w 0x1aa622784968897 0x119c355c4f50921 0x1aa635484c48d5b 0x16362fb858d0029)))) (q (q (q (w 0x165e2cb86150029 0xe541c882f104f5 0xeb2357c3ab075e 0xd5c13d839505da) (w 0x9ea358c6af06ba 0xde2359c3950722 0xce235ac38d056a 0xe1c35146b7861e)) (q (w 0x113622684808d73 0x17e4240c2ed04f5 0x98c1ba46bb8c02 0x113c24646bd84c2) (w 0x10d235fc46d03aa 0x13c425b46c18786 0xccc361c469096f 0x1b1e22584688d8b))) (q (q (w 0x16262e285890029 0x654242c4510909 0x1b2e25b84ac8d93 0x9ea366c2e30666) (w 0x113c23646cf871a 0x18f42ca814a889f 0x16561e1843688db 0x167e334859f0295)) (q (w 0x112609e844908f1 0x100223cc40b0859 0xcfa368c3bf0786 0x121a369c25f04c6) (w 0x1b560eb820b0d56 0xfa236bc40b0801 0x13d425f46d9876e 0x10a236ec4b50db7))))) (q (q (q (q (w 0x12bc23546df8816 0x1222371c2e30dc3 0x12260ca847f88fe 0xba4172804300cd) (w 0x1b9e12f82948dcb 0x12b2374c6c501f1 0x9941ea46eb89e2 0x1b342fc46ed84be)) (q (w 0x164400a46cd8bf6 0xf0c1ff45918c1a 0x1a4c07c460d877e 0xf0c21546ef832a) (w 0x6141f546f18782 0x138e27884e28de7 0x13d424346f58926 0x74237cc4e10def))) (q (q (w 0x65a37dc19708fe 0x13cc21f46fd88fe 0x4f400084710dff 0x1c0e0b881770e03) (w 0x74a382c4f509c1 0x1c1e1fa86f98df2 0x134e27084f509a5 0x10fe220843f0001)) (q (w 0x110624884f508f9 0x12462f881750b75 0x75206dc0db06ed 0x114424c44e182aa) (w 0x4ec1df83ba88a3 0x126620384348777 0x1c2620382150871 0x1072367c38b0d9d)))) (q (q (q (w 0x12641f9470b864e 0x1c3626f84da8933 0x1c3e21d81cb0869 0x1362388c1ad0415) (w 0xca421d44d989ea 0x1c5615480788e27 0x1aea38bc4f109a9 0x1aee2fc85f705e2)) (q (w 0x9ea38cc38504f5 0x194173471b864a 0xd1c1a5827a80cb 0x1c7e08883ac8e3b) (w 0xcf4167829904f5 0x11fc0c847218752 0x1c8e1ad827a88ff 0x107a37bc6f7097d))) (q (q (w 0x107e214842f0392 0xeaa1c1c3830e31 0x7040ff41038206 0x10b40b483de8e33) (w 0xbc424047258852 0x437f84a08903 0xbc01684a184ce 0x2cc05a80950122)) (q (w 0x6ac3804095821e 0xa8c13d40b3834a 0xebc16a83aa816b 0x1bfe19384348357) (w 0x1c9e1d682a10755 0xee223fc47f03ad 0xc413d43b9877e 0xa6c14840318286)))))) (q (q (q (q (q (w 0x1cae19483fe8e53 0x10a2396c3870871 0x10b2397c3dd06a2 0x1402398c42902d2) (w 0xdda399c5a100b2 0x3d239ac37b05a2 0x13d423347378142 0x4a417a83ac8e73)) (q (w 0xdac37b81d28e77 0x128237bc303035a 0xf4a39ec2af0566 0x83239fc2a30532) (w 0x31439b87418d5a 0x1d161a6833a8e87 0x1d1e0e986c701f1 0xea41d5811f05f1))) (q (q (w 0xfe23a4c27504e2 0xda103c3e5040e 0x3d200ec01d053e 0x1ce425f429f81a2) (w 0x3441b6829f097f 0xc1417f84a08e73 0xd741ab827a85ff 0x1c8e1aa87228943)) (q (w 0x1d2e15880c706d9 0x136e26d84df0985 0x14723a6c0c501e9 0xda3a7c4f70216) (w 0xde03c80750036 0x1d4617480210dc9 0x3e2363c6c703a5 0x3d23a9c3310d86)))) (q (q (q (w 0x12a413346c58d8a 0x1d5609386b08953 0x123a25dc4cd0975 0x9c19d448f893e) (w 0x8c17240278672 0xa4c19c475785ce 0x1d5c14a4759804e 0xd34392429585ca)) (q (w 0x1d761a683a88eb7 0x10ba3afc0a501e9 0x1d861ec83cf02c2 0x99a3b1c1d90801) (w 0xa414844a38946 0x10d2148c3cd079e 0x34410747658816 0x16c435987648ecf))) (q (q (w 0x1da62d485b30b7a 0x1dae15c838506e9 0x99a3b6c0d106d9 0x71421044a7894e) (w 0x6aa210c3ff080a 0x1da42dd476f822e 0x131626684c48ed3 0xb1a3b8c0a503a5)) (q (w 0x1dce1f483e70092 0x10d226ac6eb09a9 0x1dd620886eb8722 0x1dde1d68325075d) (w 0xb7a3bcc6b30869 0xa3419c477b8502 0x1dfe02d80f68efb 0x1e0602d86e301ed))))) (q (q (q (q (w 0xeea3c1c1eb0859 0x4ec1dc43bb84ca 0x4d609a815a8773 0x10720adc2630625) (w 0x4ec1de43138786 0xc5e1318316877b 0xb1a0bfc13702fd 0x98c18a42c784c2)) (q (w 0xa4e12f8292862b 0x6e220dc3c30835 0x4e40db41b98272 0xb2e13082ca836f) (w 0xb12164c2610591 0x98434642c584c2 0xf7e1e083de883b 0x1a721f0c3c107c1))) (q (q (w 0xf0c385468d8272 0x1c2e12f87288d3b 0xed20bcc12f02f1 0xe4c3a441338266) (w 0x1c0e0978702876b 0xbfa12cc2590e79 0x43414f42ff84b6 0x111622280008e53)) (q (w 0x2223c4470001 0x116403f40018886 0x116622d807e8887 0x4f203fc45d00fd) (w 0x11cc09e445b88e2 0x11c623a813c88bb 0x99a09ec4770279 0x13d42314267894a)))) (q (q (q (w 0x110e27a844288c7 0x116222fc4f108bd 0x137c22a445989e2 0x1196266846488ab) (w 0x1fa22bc49f08ad 0x13cc267407f893e 0x6277800088e7 0x128a22ec4ef08b9)) (q (w 0x1374238447589de 0x99e26e826688e3 0x129a222c4cb0889 0x127422344778996) (w 0x4ee09d8014888f 0x5209bc1370029 0x159c00a41398272 0x127e2a38014893b))) (q (q (w 0x52251c59b0029 0x1c0a5401589fa 0x36006814a800f 0x52a008c0110295) (w 0x974099414b8b1e 0x97613283b88267 0x4ea1dcc3bf0779 0x185c0a5413b84ca)) (q (w 0xef62b9849c8297 0x128a24ec551093d 0x141c00a449f8c46 0x128e0848742802b) (w 0x12aa252c2b10ef5 0x76c34644a78db6 0x3400381388997 0x133625f80f68273))))))) (q (q (q (q (q (q (w 0x1caa267c0c70ebd 0x1b8407b44dd8642 0xb9402182ca89bf 0x23c0ad44ef85d2) (w 0xbd408f83ac82b7 0xbf420144f1872e 0x137c17044f38346 0x31c39b44df80b6)) (q (w 0x484291854909eb 0x137a27ec107024e 0x88421d4547821a 0x163e08587808acf) (w 0xda22cdc30904b1 0x12fc1b544a7894e 0x148c06387370c2f 0x41c08b81270ad2))) (q (q (w 0xc37382e88e57 0x13f42b4473d8086 0x28419844fd822e 0x1d2608687368e87) (w 0xc4a3bdc4150869 0x138c26041cb8396 0x10d40e5843a8983 0x1e1615883688397)) (q (w 0xe6e1cd839d04f5 0xe760e583250dfd 0xcf419c8089062d 0x1e1e1db83e68dff) (w 0x5fa3c4c28b0671 0xa741e7478b830a 0xb443b9478d87aa 0xc523b9c3b70f0e)))) (q (q (q (w 0x1dac3c7c379011a 0xe1613a83850572 0x1bfa3b5c281065d 0x1bfa3c8c2710532) (w 0x25a3c9c2710516 0x20605e80bf0102 0x4d205ec6e105c1 0xa61e783cd0052)) (q (w 0xa205fc3410859 0xf3c3b0842f03ba 0xd441a4827a83bb 0xf3414d82908693) (w 0xd841ac827a8dc3 0xc9416a868086b3 0x1e3e3c783748d03 0x10ba379c6f30875))) (q (q (w 0x78409a479583f6 0xcf41e8802502c2 0x78615c83e6804b 0x107a039c05700e5) (w 0x1d721e8c2710546 0x16b220fc2cf05a2 0x1e5e13e82810dfe 0x1daa180c3010b35)) (q (w 0xa7419c459b8606 0x1b3c3b2476b8ed2 0x1e6e04f80f48f33 0x6ce20781b30805) (w 0x1d9421b82250741 0x56c200479d8816 0xad43c7415b87fe 0x1e8620c842c8f3f))))) (q (q (q (q (w 0xa3e147868b0679 0x1a2e13884150e49 0xa3437f83210ef5 0x6f420447a38efa) (w 0x1a223d2c3f307f2 0x9ea3d3c3290646 0x9d43cf47a98ef6 0x9c414386fe8f57)) (q (w 0x10602082e68f5b 0x3e23d7c2710741 0x9f41e347b1814a 0x7ac01081348f67) (w 0x7ae168871a8043 0xbba38dc29d05c9 0xadc14a42ef856e 0x70c0db429584de))) (q (q (w 0x1ede25f80fa8f6b 0x10a2266c4cd06d5 0xc7c18b47b987ae 0xcf4044877c8f77) (w 0x12ec27347bd851a 0x1f0620383f68f7f 0x1f0e1ec81fd085d 0xcc2122c1ef0489)) (q (w 0xc0c19747c58606 0x28418187528f8f 0xda436e83348ea7 0x1f2e35981ca8f93) (w 0x10da3e6c4170859 0xc0c39547cf882e 0x13fc06385468e57 0x4a429185690a92)))) (q (q (q (w 0x169409381170242 0x1f4e1ad86b28fa3 0x10d23eac3af075a 0x16b23ebc423074e) (w 0x16d414087970ed6 0x1acc1b583d705fa 0x1f5c1d4837d0722 0x16c43ea85ab0b5e)) (q (w 0x14a2dac5a90b66 0xb6c37983eb007e 0x10ba01fc723074e 0x16d401f8053849e) (w 0x1dfc3c084670db6 0xab415880c70b6e 0x1f442b4854909fe 0x41c08b81210252))) (q (q (w 0x16bc2d985a90faa 0x16ec2de85b10b56 0x108c21a403f8b4a 0x43c02d875285b7) (w 0x10ec11685490d4e 0x16b429185b909fe 0xd7c34087690e76 0xd041508723069a)) (q (w 0xe9e2d585b30b52 0x16d61d5824b0875 0xe9c2d985a90d66 0x1d1a2dbc5bb0b4a) (w 0x16e40d6876b813e 0x78c291840b0b42 0x8d402d810b0b46 0x8cc21787950852)))))) (q (q (q (q (q (w 0xeac1cc85490d4e 0xa8c17b84ff00a6 0x169401f83a70b6e 0x16c42d585af0b76) (w 0x104c21b403f8b7a 0x16de24781d4874f 0x1a9e090872b0a91 0x11a42b484b70e85)) (q (w 0x1694395c4fd022e 0x148c2dc83ad0606 0x1da435982ed0b5a 0xd6c391834d06be) (w 0xfc2d785b30b52 0x16ec1a085bd0b62 0x1eb435385ac8e87 0x1d0c35785af0b72))) (q (q (w 0x16f4359837d007e 0x1e5e2d885a90b66 0x1e5c205824f0859 0x16a42d9803f0d5e) (w 0x16f42d887430752 0x1a2a3cbc5bb0b4a 0xf523d1c5b30f46 0x1a2c21687310042)) (q (w 0xbac3d283b1082a 0x99c156827d09d6 0x12dc1a2836f066a 0xdfc39586db0e0a) (w 0x284181846708d2 0x1e8c2d684fd0d4e 0x1da42dc83190b4e 0x148c24085bb05e2)))) (q (q (q (w 0x45c2b480c7024e 0x169409085490b5e 0x16cc3a186af0f2e 0x16c401f85a90b7a) (w 0x168c06285468043 0x8842b4854909fe 0x148c08b81210252 0xab421d85a506be)) (q (w 0xd341aa87690f1e 0x16f41c383ad06b6 0x16ec2d880210b56 0xd54167878e807f) (w 0x1da42dd8723069a 0x16f41c3803f0542 0x842d985a90b62 0xe1c3b4879e807f))) (q (q (w 0xd6c391834d06aa 0x16cc2d485bd0b62 0x1c8a01fc03f0042 0xfc2dd426785da) (w 0xc660fc842e807f 0x16f42d283870b69 0x862d8803f0042 0xdaa01fc425086d)) (q (w 0xd3c19e437f8192 0xe5c1c9827a89d7 0x44006858889fb 0xffa27fc0070b9e) (w 0xedc18fc327063e 0xde404683748a47 0x15a605086e88a93 0xcba2c4c2cf0595))))) (q (q (q (q (w 0x13fa2d1c36f0dba 0xbcc1d644ff8b9e 0x6260c4843a8b4b 0x3da2d3c2a704f5) (w 0x6b41fa45a9818e 0x134e26983f28b57 0x10141ff81c5036d 0x16262c482e88b5f)) (q (w 0xcfc19d829b0525 0xf540b18134867f 0x5d432c4163879a 0x54438045b38bce) (w 0x6b41fb415182ae 0x16e6378866682af 0x16ee153829d0679 0x1cc40e3825303fd))) (q (q (w 0x55432b4253885a 0x1a9e14e82e88b7b 0x1b9a374c2890d65 0x13438046e7853a) (w 0x84c1f4404d8096 0x5242d3842a8e03 0x6da2d3c1b70d1a 0xb440e183ed0422)) (q (w 0xfb2395c435086e 0x10d421b83710422 0x56c215868d0423 0x98c13d8349054e) (w 0x10041ff808f0e56 0x7fa1b8c31f0816 0x8840ad879d069e 0x16e40db84370422)))) (q (q (q (w 0xc7c1b881490286 0x10041ff808f0e56 0x88c21b42118816 0x1a340e083c10272) (w 0x84421687310852 0x10041ff8263011e 0x1c042d342118816 0x10041ff808f04c6)) (q (w 0xf541ef4223863e 0x56c0bf83370332 0x10ac1f382b9057a 0x6dc3468141028a) (w 0x88c13783e90426 0xc7c20083ff011e 0x17403184fa8333 0x15d402c85088427))) (q (q (w 0xd342ff42138426 0xaf62de85cc8447 0x1d1a18fc0a50661 0x5f41f44337814a) (w 0x10b40e081390d1a 0x66421483c10e62 0x10041ff8263011e 0x5e4222847a8333)) (q (w 0x70621d85d882f3 0x15f4003800d0779 0x16321b8c57d0022 0x1804003800d0022) (w 0xf561db83d4877b 0xfb630182810bf5 0xc4a23dc3b7079d 0xb7a20dc41b0e26)))))))) (q (q (q (q (q (q (q (w 0x1cd416445a78562 0x1cc40ff42c986f6 0xeac0d583a286f7 0x16f620584368b73) (w 0xbfa380c2810b8d 0xe8a159c2b3055e 0x2ba17fc26f04e2 0x9ea1d1c33b004e)) (q (w 0xe82389c2f505ee 0xe6c16a86b30d9e 0x1b2c16f43a18652 0xf5c0ee472b865e) (w 0x10dc1d0843a8e87 0x896112812a8743 0xdb23b4c2b10af1 0x13541e347978562))) (q (q (w 0x134e26983c689ab 0x6661db87630331 0x1a1a3b1c2a707c1 0x652343c2a70536) (w 0xf5c13d479d8962 0x1e8e18187c88f3f 0xf823d2c30306fd 0xa8c1ef47c98546)) (q (w 0x9c413a82f88fa3 0xce414e87588faf 0xa9615283ae8fb3 0xc0c3e287bf07f1) (w 0x1e6e084879a8f7f 0x1f6e19c829d085d 0x1c42e382d305cd 0x168402b80630e66)))) (q (q (q (w 0xb4e1af85cc80e3 0x171c0cf801d05d1 0x15c031873300e2 0x15ac11b85a104a2) (w 0x7ac1f540718472 0x5d42e985cd075a 0x11ac226819302da 0x1714062810901ee)) (q (w 0x8dc2d082510b9e 0x8cc2df82390ad6 0xb4c038826f0a4a 0x17341cb83ac80e3) (w 0x1c612880710a96 0x171403887230b99 0x1a040e040718b9e 0x1c412485c50b9e))) (q (q (w 0x7060d585cc80e3 0xeac27f819d05f5 0x70413d83290832 0x9442e785c50546) (w 0x1c42178165085a 0xebc2e641c1849a 0x1c612880710382 0xeba0e0c3890d45)) (q (w 0x1c4c0d042d38e3a 0x1c603885d685f7 0xd5421683290755 0xe8615083a08833) (w 0x1c21dcc2650771 0x9840f54071846a 0x4e6008813883d7 0x13d227fc2a10f21))))) (q (q (q (q (w 0xd443ed44f58212 0x108630684208b43 0x5e2345c2790d15 0x4b40a84179825e) (w 0x1c86369872082a3 0xf9c1f48049058d 0x4e60a581388f23 0x37a3edc3510f59)) (q (w 0xf2206fc003000a 0xa041e547dd8766 0xf3c3c683e08fbf 0x15ec09484fa87c3) (w 0xf9c024817e8fc3 0x60c0bf47e387d2 0x1f9636c87870092 0x1e961be87a50d41))) (q (q (w 0x1c0068011093d 0xac41b7449f8cce 0x1fa615883e48fcf 0x4ea26dc4db07c9) (w 0xefc003800d0022 0xf7c151871a8277 0x244049804c87bf 0xde2026c0eb01d2)) (q (w 0xab41f5409381ae 0x1c6e166872281af 0x1fae15182a1085d 0x10aa3f6c2810ae9) (w 0x6b40e947ef83f2 0x1fce0f9813a8fe3 0x4da3f7c42b0fde 0x164209bc011000e)))) (q (q (q (w 0x18bc008800d000e 0x18be06285548b23 0x11a23fac0f70d2e 0x10aa3fbc3f509c6) (w 0x34431747f98816 0x1fee11084368c5f 0x1ff6052809f0a61 0x1ffe2df81750ba5)) (q (w 0x3400880070b2d 0x32406885428b2f 0x200e063854c9003 0x149c2b680a10bc5) (w 0x149405085c8900b 0x43428747fd8ffa 0x20260068014900f 0x1bba2cbc6550b2d))) (q (q (w 0x27c02c880b82aa 0x149c28185eb0ada 0x64c25882e0901b 0x175c0aa866e901f) (w 0xa6415086b69023 0x204e05281d48d6f 0xc6240ac0c50f35 0xc0c0ab431987b2)) (q (w 0x2fe20380be82af 0x205e1e183c10851 0xb8414082b10cd5 0x9b4210466b85c6) (w 0x100a210c26504c6 0xc9c1b241b5836a 0xd9614082e2864f 0x34440cc05901ed)))))) (q (q (q (q (q (w 0x33e067843e9037 0x1a8a21fc2f3075d 0x3142a983890242 0xe26308863d0182) (w 0x18e240ec6ad01f5 0x10b21c4c0d10712 0xeba207c40f03e6 0x12fc3a5481f8e26)) (q (w 0xeac1d083ac8e97 0xc7618e84089043 0xeac1d683570e25 0x208e20584388813) (w 0x17ea236c22b08d9 0xf5c2174825846e 0x20a60ba8640904f 0x2ca065c0cb019d))) (q (q (w 0x5bc0b98153029e 0xbbc391843e819f 0x164314850b0252 0x184431e805700c6) (w 0x120439183ae85df 0x1c8a21fc393072e 0x20ae1d683af072e 0x4cc1fa831d07f1)) (q (w 0x116c224847309da 0x11ce1db8210863b 0x15da236c22708d9 0x4a42d244ed8ffa) (w 0x20b61cc86a28b4b 0x16f2417c6b30755 0x1de2236c1f908da 0x102c236847906b6)))) (q (q (q (w 0x18ec32386110c7a 0x1aca236c5fb0c8a 0x1f54418c3ab0fd6 0xd7c09381fb1067) (w 0x20de308863d106b 0xe6428585a50c51 0x3ec2a9810d00c6 0x14c43fe879b01ea)) (q (w 0x1c4424b844f106e 0x18a62bb83890b92 0x3ec10782ef1051 0x1234243844f0d56) (w 0x113434c831c85df 0x11ac02c82190e0a 0x3d4285855308ce 0x164c08381290242))) (q (q (w 0x1f541d088308a17 0x6fc0f381550a16 0xbbc3f881d703c6 0x85441a85310ffa) (w 0x18f42bb83890c52 0x8e42e481ad0c22 0x19142fd846d0c86 0x191c41285ad0bc6)) (q (w 0x1a4c0c942ef8c76 0x11b60c183ea8713 0x142e0e481c7086d 0x7bc1eb8361085d) (w 0x15de03186968a63 0xea2017c02f00d9 0x1c8c1d545938fd6 0x17261d682f50b5b))))) (q (q (q (q (w 0x17242f1c2f70d65 0x49420445c98faa 0x1a64220820c8813 0x1a4c0cb444182ea) (w 0x96c19a462981f2 0x1b1c3af463b84ae 0x2fc1fb463d814a 0xc941538362817f)) (q (w 0x147a192c42d0856 0xd8e19587fd0146 0x4de0a5800d026d 0x52e20b81f50859) (w 0xa20adc40b02b5 0xf742c8464582be 0x174282459184f6 0x1a4e0ca86478bf2))) (q (q (w 0xd92363c74b0b51 0x172a3a5c1550f3a 0xf323afc639014a 0xfba3cec26504be) (w 0x4440443ef8276 0x10542164809800e 0x12462488674904b 0x58e004825f02c5)) (q (w 0x34a37ec6fd03ad 0xdaa000c00108c2 0x1f7a069c36d0602 0x4424e430182aa) (w 0x153a003c00d000e 0x5d43b3400d843e 0x5d426d876c8023 0x60e0c18136843f)))) (q (q (q (w 0x137a1b6c1550fb9 0x4ea230c2b1018e 0x127a26dc22b044e 0x10da3b3c22b044e) (w 0x11340c947dd844e 0x20a61c480f68fbf 0x20c60a081450341 0x20d62f080630ad9)) (q (w 0x952404c5111011 0x1b5a41bc11d033a 0x8a441b48398272 0x143406885028453) (w 0x20de07c80f500b2 0x20ee2f981750ced 0xa343be83230dfd 0x20fe146833c907b))) (q (q (w 0x106c420c22b086d 0x31c2f2441b8456 0x1552422c54d1087 0x1a423c74d053e) (w 0x17431a40078ab2 0x7341b148498a32 0xd8e0a2841a839b 0xf4214ac26b0529)) (q (w 0x4c406743d184e6 0x106e0858460819f 0x132059c1310165 0xa841e8404d821e) (w 0xa863f6857e8263 0xc4c1d487a70fad 0xc4e1c3872d0d3a 0x158a1e8c0a10e99))))))) (q (q (q (q (q (q (w 0x43429944618192 0x13e234ec5790a1a 0x42c2d447a7821a 0x146c329856300b2) (w 0xdf420447ed8b0e 0x1d3e3a7851e9097 0x21362c381090ac5 0x213e1d6841d0f1d)) (q (w 0x1e9a428c1090e99 0x183a3d3c74f0212 0x1c5401b460f8c76 0xf442bf4037875e) (w 0x18fc2f585390ab6 0x17ae42685408ab7 0x9ea187c30f06e9 0x1642d4463b8f12))) (q (q (w 0x18fe2f2854d0a06 0x3c130806705d5 0x4238ac00904be 0x43c27d47898346) (w 0x13ee3d3874f0a86 0x1d3e400862f0af1 0x10ea31fc63f0ad9 0x21361cc87a7845a)) (q (w 0x17e215fc2bf07cd 0x1f9e30285fd0fce 0x17e2020c0490081 0xb3404a404987da) (w 0xefc0a387e2812b 0xfb635983a8859b 0x214e12f826105c9 0x97e131825f0671)))) (q (q (q (w 0xde2098c13105f1 0xa4a06ec2bb01ba 0xd341ce4293853a 0x1bd637a8710873b) (w 0x12020e6c1cd09d9 0xd3412f44ed8eea 0x215e400857890ab 0xbfa143c2870d65)) (q (w 0x216608d80b708f2 0x10b439887190801 0x102c12988228e33 0xca43be875a90b7) (w 0x1d6e1a688170642 0x99413180130b5d 0x18dc3cb865290bb 0x1184329485f8cee))) (q (q (w 0x2186068836a88c3 0x15ea431c29f097e 0x15ba432c535100e 0x219e2a785290212) (w 0x1e5a434c34d0cf9 0x183431d486b897e 0x21b617b83ae8c77 0x10a2188c311036d)) (q (w 0xe4c1cb88170f3e 0x132e04384ca90df 0x41c04c869b075d 0x205c392487181f6) (w 0x1fac1fd80248e4b 0x18ec1d783d70516 0xe5c09084fd10de 0x1e2420040258726))))) (q (q (q (q (w 0x87c26383b108a2 0x87e06882b10f2e 0xffc20081f30621 0x82145c783085a) (w 0x484415431180c6 0x8dc40b8024872f 0x1dbc09487ec804b 0xec426e827b0b72)) (q (w 0x130c237870d07ca 0x217c41d82b1098e 0xbfc3b984610cee 0x194c31b866906fa) (w 0xfee10182370042 0x182c1fd80250cf9 0x1dfc28d40258cbe 0x41c094846f0b0e))) (q (q (w 0x9ec2dc84c70ede 0x1d6417e832106fe 0xdf417f856308c2 0xbfe32986370cd2) (w 0x34402d87b710c1 0x26417e82390b0e 0xa6434d851b0672 0x48427e83af0e26)) (q (w 0x19a41be82ff0726 0x9430586530c6e 0x1e142c040258cbe 0x19242bb857a85ff) (w 0x197c43480248643 0xbdc09283ae804b 0x50c1e080288727 0x21c20243c1877e)))) (q (q (q (w 0xbfa1fdc33b0b5e 0x1afc07a42ff90c2 0x11461cc85fe880b 0x1c62230c26f0f5d) (w 0x1f5442c840103b6 0xf5c15185bb04ba 0x10a440b84790d66 0x18242ff81db8816)) (q (w 0x102c0cc4401804a 0x2ac28581fe8333 0x17f4431856e8157 0x26442c81070156) (w 0x1acc15185bb0faa 0x1cc4214881706fa 0x1c92055c4790816 0x66420580ab08c2))) (q (q (w 0x1f6422882fd08f2 0x10a423c84010332 0x2ae01286090816 0x1aca200c6ad041d) (w 0x87c2c244518cce 0x8431a86750ca2 0x18ec12e421f846e 0xdf411c821e88c3)) (q (w 0x1acc32e421f8156 0xf0e012821f0786 0xfea26ec2390155 0x42c00a43fb88c2) (w 0xb8411b8310802b 0xac426184af0b0a 0x18d433a865105fe 0x9bc10183fb05fa)))))) (q (q (q (q (q (w 0xdf426e83c3046a 0x9410f84110156 0xbfe1cc865c843f 0x21241bf86c9098d) (w 0xbf432885611022 0xebc38982990672 0x1dcc12181170042 0x1144139839106fa)) (q (w 0x87e01280ab043e 0x3ea188c12910d9 0xce404c827d0dc6 0x21c434b43c38676) (w 0xbf443084c708de 0x19442c288010786 0x87c18882130c6a 0x8dc010837d08a2))) (q (q (w 0xbfc32e80250156 0x87e0558235004a 0x16f217fc8010415 0x102c398828b09b6) (w 0x9410180ab043e 0x87e1a586b28157 0x2ac32e834b08a1 0xf643f7428b804a)) (q (w 0xe6a1e1c25d0697 0x13cc43044118caa 0x119c35586db05fe 0x8e42bd81090642) (w 0x8dc2ab862d0042 0xd34111840b0a6a 0x10dc324821506a6 0x94205834d06fa)))) (q (q (q (w 0xd4420880ab0516 0x94055828b069a 0x108442a839e804b 0x188a055c26b04da) (w 0x98c1ff80ab0816 0x9601280ab84ca 0x182a131c86b01ed 0x99601285f30466)) (q (w 0x140c010805d05c1 0x12bc2ed8311046e 0xbf415883690986 0x17941be83fb0bda) (w 0x87c3598391072a 0x942ed428b8bd2 0xd4601285f08643 0x11e439788410fe5))) (q (q (w 0xc841a8840b0422 0x994359821f0516 0x179c01285e10bd2 0x4541d7428b804a) (w 0x8cc304439f85ee 0x1da42c043fb8516 0x17fc1a681da8823 0x20e20edc26507f6)) (q (w 0x94c2de44218276 0xa8c2dd87d510b2 0x102c1a686b30852 0xfec0ed8211077e) (w 0xa2c3fd85ff04ca 0x76e13283fb0816 0xa2e304823306a1 0xc843c1821f0bcd))))) (q (q (q (q (w 0xa2c205823b0bd2 0x2ac012826503b6 0x2ae05086c4804b 0x15aa0edc1f30f41) (w 0x1a320e6c7fd039a 0x20342df41d983b2 0x9960aa86fc8477 0xaaa145c6c30669)) (q (w 0x1532011c0230036 0x17942f085ed0d8e 0xac433586408643 0x3d414f880286a3) (w 0x7e40f9859e853f 0x114602d80f887f7 0x203a230c38709fd 0x1202261c2b102ea))) (q (q (w 0x3da26dc2f10eb6 0xe2407c44dd818a 0x13f2279c0590713 0x19e2285c3ab0622) (w 0x1994278850b0e46 0x142e32d81070c3e 0x145c08682390b05 0x19ea285c53d0a16)) (q (w 0x187c33286790b92 0x43c28b865b020e 0x142e29e850b0abe 0x20822bbc0cf0329) (w 0xd7418845af8732 0x1f5c1af81ca8b73 0x1ac420483ad0756 0x199432d81070cf6)))) (q (q (q (w 0x145a0e5c61f0a16 0x1acc2af85b90216 0x160c33d81cb0732 0x187c332850b0472) (w 0xfaa0e5c6070cb6 0x1624175450b856e 0xd94365859a85d7 0x6b4062863c8b13)) (q (w 0x344063800c8b37 0x14a40f785c0801b 0x10e40e383bc8b73 0x16ee37a8156838f) (w 0x141225fc4bf06dd 0xb4416345c989e2 0xa140a881788c77 0xec0c0807d037a))) (q (q (w 0xf1c33f83c9040e 0xdbc3f483f307f2 0x1b6c26c87050e2e 0xac41d984ab095a) (w 0x16c37184508077 0xb94021858c80fb 0xcf4044828f05d2 0x182440b84810672)) (q (w 0xea414385ff04be 0x182440b85ff0902 0x10e2021c25f0c16 0x10b405b81df04a6) (w 0x10543ad86af107e 0x182c30485ff0d16 0x10c13c827104be 0x17fa021c6090446))))))))) (q (q (q (q (q (q (q (q (w 0xe443d441798d76 0x5e40c0c27904da 0x182c2ff82f105da 0x4aa0dec60905ba) (w 0x10a430441df83fa 0x17ec18186a0840f 0x180c1d984d28447 0x81c20382230c0a)) (q (w 0x1d5c37386df0c0e 0x10427782cb04fa 0x6f42ff83a9072a 0x81e30580430c12) (w 0x205c42986e909dd 0x17fc1d48395040e 0x81e304860b037a 0x4dc05d84250d3d))) (q (q (w 0x6c0a5809707ba 0x4ac0028023003e 0xba40cd81050dca 0x7e30488170c16) (w 0x7fa011c2450255 0x5f401181130482 0x8f40954023827e 0x8c09b817f03fa)) (q (w 0x90c0ef81368047 0x10bc20b802302f6 0x1acc00f829d0852 0x1044298609102e) (w 0xea41c88399075e 0x7e2ff82070c16 0x7c0bc84150dd5 0x182c30482dd0bfe)))) (q (q (q (w 0x13bc14e86b2803f 0xe54304842f10a6 0x51c30585ff0752 0x1acc41383ba8047) (w 0x51c011885307d2 0x11e42ff83a9003e 0x10ba00fc60b0c12 0x50c2fb86b307ba)) (q (w 0x182c304801f077a 0x18243e685ff0752 0x123c270401f8c16 0xcd403284bd0042) (w 0x1e8c3018223055a 0x28c13e82890c0e 0x4ac29482ab0dbe 0x18240fe816702d2))) (q (q (w 0x78c1cc837d075e 0x17f402185fb003e 0x180430585f70d66 0x1a9a011c5ff0752) (w 0x11340ca842900ae 0x840aa81d50916 0x78c30486030486 0x182c2fb86b3003e)) (q (w 0x17042ff83a90c02 0x4ac29480a30f72 0x8c1de841703ea 0xe641d786090b82) (w 0x1acc02185fb003e 0xea4300860b0bee 0x7b41de40238bfe 0x7c304802303d2))))) (q (q (q (q (w 0x7bc120812a8047 0xe6400f83af0c12 0x1962ff83a90c16 0x88c303840b0805) (w 0x1b6c0d1836b05fa 0x133c06384670c7a 0x17040ff81130ade 0x17ec2fe854f00ca)) (q (w 0xe641be86090086 0xebc083860b0752 0x51400f81e30bfe 0x133a00fc023027e) (w 0x181a011c0c7097e 0x17fc30583030eea 0x182c37981c680cb 0x18240c0860a812f))) (q (q (w 0xbb416e82f102f2 0x10d200fc5ff003e 0x2ee30584150716 0xe1c1d486bd0901) (w 0x182c40b80bb0bfe 0x17fa00fc609003e 0x7c05dc60906b6 0xe1c3608722826f)) (q (w 0x98415a86090bfe 0x1e3a0bdc60b003e 0xd5435e86c10f32 0x10c30485ff070e) (w 0x5ec3058137003e 0x5e616e817882f7 0x5f630085f704f5 0x15ba0c0c3950869)))) (q (q (q (w 0x9f402b8569020a 0x17ec29482e505ce 0x41c1af83410086 0x182c0bc82770faa) (w 0x7c1aa817d04d6 0x4162ff81370c12 0x38c1e4818f00d5 0x28404e80190002)) (q (w 0xdbc1b4817502ee 0x13141f287c50f8e 0x115c26b870d0976 0xc0c27484e509ce) (w 0xc0c1d984990766 0x14a408387650c0e 0x17fc1af8267075a 0x98415683410c16))) (q (q (w 0x10c2fd85f50b16 0x7ac0bd85fd0a0a 0x4dc00f81050c02 0x17fa000c6090c06) (w 0xadc0be860906aa 0x660828137003e 0x12e417584d70f65 0x2843a9833100ae)) (q (w 0xc0c1d982430ade 0x1cf408387650c0e 0xd7c13383ad0a52 0x9841a0860b0bfe) (w 0x5ec2fe80430bf6 0x7c08281eb0c06 0x18140008021026e 0x630486010032)))))) (q (q (q (q (q (w 0x17fc00f83550c11 0xc0c06485a2813b 0x34438f856e81c7 0xc0c07185a30a9e) (w 0x5e604e817881c7 0x66e305839502f9 0x176a0e3c23d0449 0x9f40e385fb01c6)) (q (w 0xee43038423079a 0x17f43b284350876 0x5e40cd83ad0032 0x17fc04e860906be) (w 0x5ec08282ad0002 0x10c00f8341026e 0x1ad42fe40018c16 0x6630580c1018e))) (q (q (w 0x17f43b287530c0d 0xb9434782b500ae 0x642fd80ab04fa 0x1c8c2a7856f0a52) (w 0xd04305834d06aa 0x47c08a81070752 0x214c00083ad024a 0x17fc30586c10c12)) (q (w 0x6cc0da837a8033 0x88c303840b08f2 0x119c36d836b05fa 0xdf430585fb0e6e) (w 0x7e29485fd0c12 0x1b7c39883d707bd 0x88c15686070816 0x2842ed88630e72)))) (q (q (q (w 0x31c02185fb003e 0xe7c08385290ade 0x9cc05d87d50726 0x5f42a785fd04d2) (w 0xe441ca83990c12 0x641be85ff070e 0x60de80010c16 0x28c2e040198bf2)) (q (w 0xe543b240438a52 0x18241aa817d013b 0x38e30585ff0176 0x1b82082c2430add) (w 0x9ac1a6800105b6 0x18241aa817d072a 0x4de30585ff0176 0xd0400080490e55))) (q (q (w 0x17fc304834d0bf6 0xf8c1dc81370562 0x17ec07186070606 0x38e2ff8609069a) (w 0x4de08a87130759 0x9f40bcc3cd0091 0x14a41a080010156 0x41c1f183b906be)) (q (w 0x10d42118277109e 0x5f41ca80e30bfa 0x17ec30580bb06aa 0x5ee2ff8609069a) (w 0x12bc015827d05bd 0xe436a8495029a 0x170409f81ad0e22 0x176c117858d0086))))) (q (q (q (q (w 0x3fc06d80d90482 0x17ec1af813701fa 0xaec156860704d6 0x30410a870f0f1e) (w 0x9dc427873501da 0x5f41ca834d0876 0x17fc05d860906aa 0x5ec2b7402b8c16)) (q (w 0x5f439a80c10056 0x38c2fe83550176 0x1caa015c5ff0c12 0xc54002870b02f2) (w 0x10d4211802b05fa 0x41dc878f055a 0xe541a685fb0682 0x2ec304835502fa))) (q (q (w 0x38c2fe83e30bfe 0x5f41ca87650c16 0x17fc05d860906aa 0x6b43df402b8c16) (w 0x176c02185c10762 0x180c11e82410dc2 0x4dc01086470b12 0xd7c1a080010486)) (q (w 0x181c13582770bf6 0xe142fe84350846 0xd3430583950eca 0x2ec304835502fa) (w 0x17fc00c802b0c0a 0x1d242e4854e8073 0x1f1425e846f09ea 0xe42b780a1001a)))) (q (q (q (w 0x10ec30383850bfa 0x6401586050eca 0x17ec294817d072a 0x2ec1a6835f06aa) (w 0x182c1a085ff0c12 0xe6408f83aa8033 0x14a4425836a8057 0x12d423786db09ea)) (q (w 0x180418187c5097a 0x2aa01cc0c70bee 0xf5c29488670092 0x3cc30480010726) (w 0x642ff802b0656 0x1b7c20587790c16 0x153c06380390c0e 0x182400c860b0056))) (q (q (w 0xe62fb86010bfe 0x12bc19882b305c1 0x11ac141827f096e 0x16c07c807d08d2) (w 0xeac1cc854e8157 0x141405581070216 0x17fc00c860b0072 0x1bcc30240398b16)) (q (w 0xb3c08d854f0836 0x5f41de83a90756 0x180c29887c30d66 0x18042ff805b0b12) (w 0x11e4303814b0bee 0x14a40f7842d082a 0x2942e080190142 0x2ee304860b0072))))))) (q (q (q (q (q (q (w 0x141420483930d65 0xe405085290176 0x18042ff80190c16 0x18417140398bee) (w 0x2184159832d00c3 0x176c36d84af0eda 0x13d400f846708d6 0xa5c1c9852910ce)) (q (w 0x17dc300837d0d66 0xcac1b380f30b16 0xac2a780c70072 0x7e30580190bfe) (w 0x2ee2168731012d 0x25a06cc605055a 0x1cc43f3836f055a 0x640008065085a))) (q (q (w 0x1824305841506ce 0x14a427a84670db6 0x7c1d484090e26 0x182c015854f018e) (w 0x17dc30085ff0032 0x1bcc0a583bc803f 0x181402482ad0f86 0x106c2c7812b09be)) (q (w 0x430580e1018e 0x141419580f30c12 0x641d58107003e 0xe041b5402b8bfe) (w 0x96423a80cd0992 0x1b6c25782e1055e 0x119c235832d0506 0xd141a180f900fa)))) (q (q (q (w 0x153c08d85290142 0x641d581070056 0xe42fa858b0bfe 0xae00f850500b6) (w 0x163c2d4832d0c2d 0xe642a7810b018e 0x141402d802b06fa 0x17fc3058039003e)) (q (w 0xae11f8020803f 0x3dc3cd80630b82 0xdac01cc4c708de 0x1840694065818e) (w 0x119c23586db095e 0xbf419d809901ea 0x14141c9852900ca 0x9f406381070b1e))) (q (q (w 0x1bfc2a786070faa 0xe64012829709fe 0x182c1be86b30722 0x18042ff80190002) (w 0x17ec1b3858b0bee 0x362030c609003e 0x1c4c2d382df082a 0x163c2358505095e)) (q (w 0xce404c827d01ea 0x17dc300860b0676 0xea4304801f0bf6 0x6403083ab020e) (w 0x2ea032c0c70bfe 0x4aa04bc6090032 0x10541de87130f86 0x182c3798097082e))))) (q (q (q (q (w 0xea42fb86010c12 0x25e2ff80190756 0x1bfc27580b708f1 0x1414095858f04fa) (w 0x17dc300860b0e26 0x7c2fd836701e6 0x1841d583a90c12 0x31c07085ff0032)) (q (w 0xdbc15680968177 0xe41b380010fce 0x1f5c34581250a52 0x31c03282fd0176) (w 0x3cc000860b01c2 0xeac08383a90c12 0xe62ff801900c2 0x1b7c0cc81690fa1))) (q (q (w 0x9f430286ff08f2 0x182c26f87810562 0x182400f85fb06ce 0x41da81070752) (w 0xe42a7811f0a0a 0x17fc00c80610756 0x7c006843a803f 0x1142006c60b00c2)) (q (w 0x141404c805b017a 0x180418587130e42 0xeac08383a90bee 0xde415683770032) (w 0x1ec405085b8803f 0xb84259846f08a2 0x5f428287eb00b6 0x17dc30086090e26)))) (q (q (q (w 0xb3c15683ab020e 0x17fc00686a10752 0x17ec3bd80398032 0xde42ff8609003e) (w 0x182c00685fd0d42 0xbdc17a87a8803f 0x17dc30086090c16 0x18600c85ff0752)) (q (w 0x1843eb87650629 0x1824000808d00c3 0x642ff83a90c16 0x1cb4092825280cb) (w 0xdd401c84150fae 0x17f4304800100ca 0x1a841d585fb0752 0x17fc00c860b001a))) (q (q (w 0x18c0154065803e 0x182015c2ad05c2 0x19401583750a92 0x407a846b095e) (w 0x41c1d485fd0c12 0x182c00686a10756 0x7c06085ff0032 0x11e401c878e8057)) (q (w 0x170420481ef0fae 0xac05080a50a52 0x180430480010bf6 0x1a841d485fd0bee) (w 0x642ff860b001a 0x4ac06a858c8057 0x1f0201cc0a9015a 0x3b42ed8439035a)))))) (q (q (q (q (q (w 0x17fc00c83ab0126 0x186305837505fa 0x3741fb81ad0bb5 0x1fac2c6840702fa) (w 0x4ac05b80a7085a 0xcf401c85c100c2 0x1e04233827d0e0a 0x181c38985050efe)) (q (w 0x152418782fd0616 0x17dc300860906ea 0x41c1d485fd01e6 0x6400686a10756) (w 0xac00f80c10bfe 0x9c042858c8073 0xe402383730676 0x342fe801f0056))) (q (q (w 0x4349400d8032 0x15bc08083aa803f 0x642ff8387001a 0x3408240278c16) (w 0x10c02486cc8057 0x12a412083d30686 0x17ec18a807b088e 0x44c29485f50b16)) (q (w 0x1b7c14c82970fae 0xea416782f90546 0x401086470c12 0x182c1c383ab022a) (w 0xcf201cc5ff0032 0x13c02580390206 0x1b4035814d005a 0x12cc2428457003e)))) (q (q (q (w 0xac010864705c2 0xbe414c802706ee 0xea400082ad059e 0x14a4088854f020e) (w 0xeac08a85050226 0x17fc00c860b070e 0xde200fc00d0ade 0xe1c1d5801f0202)) (q (w 0x15bc2ff80190c16 0x169c302401f801a 0x61424a83eb095e 0x10ec10a822f0416) (w 0x3240d6860b0e1e 0x4442a785fd0bb6 0x7c37f827d0c0e 0x15bc1d581150fae))) (q (q (w 0x17fc1d48001001a 0x90c01040278032 0xae00082e30c8e 0x840b686470325) (w 0xb6000824307d6 0x44c42d823d004d 0x17fc00c860b0756 0x1704304800d0ade)) (q (w 0x18141d983c6804f 0x12b42428717005a 0x180c13e802b0966 0x1e4c1cf86070dfe) (w 0x182c3598391004a 0x18042ff80190002 0x7c006856f0bee 0xe412080268073))))) (q (q (q (q (w 0xaa013c00d0ade 0x1292016c02d0962 0x12401686050076 0x342b780010c06) (w 0x9c2fd86070606 0x15ba016c01f0bfa 0x55a01cc00d0482 0x8f42ed87a50982)) (q (w 0xf5c2a78429080e 0x6430586b30732 0x17dc30085ff0c12 0x7c2fe800d0ade) (w 0x85406485ba8077 0x10d421d85db080e 0x4442a7860b047a 0xec2ff80190756))) (q (q (w 0x342b786070b82 0xe401dc01f0bfa 0xb601385fb005a 0x56c01583b109a9) (w 0x434586030092 0x6400f800d0ade 0x1de2015c60b0c12 0x1b7c205802b07ae)) (q (w 0x182400c860b005a 0x9c2fb86010bfe 0x4541cf882e804f 0x342b78027005b) (w 0x642ff86010bee 0x129c16f40278c16 0x12ca01cc2810606 0x8416f81550b6e)))) (q (q (q (w 0x9f404c85c103c6 0xcfc12085a10486 0xc5c01c85fb0dfe 0x15bc2fe860907e2) (w 0xdf41568019001a 0xe4430085f70d66 0x2c001860b0bfe 0x9c000801f0c76)) (q (w 0x940154039878a 0x41e280390c0e 0x342b7802d003e 0x642ff86010bee) (w 0xec2fd402b8c16 0xf5c36f82410f26 0x1824359802b0c06 0x17dc006856f003e))) (q (q (w 0x182c00c85ff0c02 0x9040b081348057 0xa641e982430fd6 0xeec3c840398546) (w 0xb1416380030072 0x5f415186df003e 0x43eb8027059e 0x17dc006856f005a)) (q (w 0x17fc01583a90c02 0x3630586090032 0xa4200cc25f0c21 0x342fc401f8f3a) (w 0xa7c2f240018002 0x5340c8400d908e 0xae1a882e0804f 0x17ec119823505dd)))))))) (q (q (q (q (q (q (q (w 0x411982ee805b 0x1acc1ae83928073 0x1054240403b8812 0xfaa021c3a90872) (w 0x3ba023c2ad02da 0xa6c0f5404985ae 0xd2025c2e705d2 0x584037801b0172)) (q (w 0x10bc15583d305d2 0xd6c1eb8289075e 0xccc3af85788037 0x6141f440358f8e) (w 0x8e400040618876 0x1ae09085ae80cb 0x85421d406f845a 0x3dc23386ab041a))) (q (q (w 0x1994037855f018a 0x160c03181cb0c3e 0x8432d817500ca 0x98c327407b846e) (w 0x157c1be8387018a 0x196c33d806f00f6 0x18c0e5861f0cca 0x8dc01080650b06)) (q (w 0x1bfc159864280f7 0x1b413e8195002e 0xd6c18885170b1e 0x193c3b688610cf2) (w 0x1acc1c88387052e 0x119c36d859906fa 0x3dc235844d08aa 0x187c037855f018a)))) (q (q (q (w 0x8dc01080630cca 0x5e0e580650b06 0x1c9c1ad824f0b25 0x145c055864e80db) (w 0x190c0e6873b070a 0xd041af834d0e46 0x19942cc86790b6a 0x1942c181cb0c3e)) (q (w 0x1ec3398017046a 0xfb200bc67b0cb6 0x142c33687230036 0x1bbc0b6867302aa) (w 0x145c02c86830d32 0x840e587d50252 0x11ac226809f046e 0x160c3aa853d102a))) (q (q (w 0x157c11a85d500ca 0x1ee332861f00de 0x105435782530085 0xbc424082670d66) (w 0x19ec3aa867900f6 0x18cc11a861f0cca 0x196c2f78607002e 0x1e401e8054802f)) (q (w 0x1141f5403d80ee 0x11602c88288087 0x1561ab835d0f95 0x1e203dc0590ddd) (w 0xa2c3d840798246 0x1642874085814a 0x24e3df8648811b 0x13f4278811f0b59))))) (q (q (q (q (w 0x1abc13387d4812f 0x1204133868a814f 0x2b616783ea8153 0x20205bc323062d) (w 0x2dc21640b982d6 0xd5441240b78f76 0x28605080f88177 0x3cc287886500f5)) (q (w 0x33611387ce817b 0x128a069c817103d 0x16405040d582da 0x150c27c851d0aa6) (w 0x3e440284dd0143 0x116062804481b3 0x141206dc38d0f55 0x3762a7856f0216))) (q (q (w 0xffa00bc233002d 0xbc400d40e38816 0x3b608483d08037 0x152077c3fb0001) (w 0xcac01a405586be 0x28627d80a0806b 0xe72077c0ef0cf9 0x4841d540f5874a)) (q (w 0x158406285f081fb 0x18e41b2864a81ff 0x40e31788428203 0x1614400881d05fd) (w 0x4462658402820b 0x1fd2089c3210ad9 0xf8208ac62f0e82 0x211407b411b82d2)))) (q (q (q (w 0x1aa410740f78fea 0x47e18181ad06de 0x4962e880a50afd 0x10e161804306f1) (w 0xae421d878b07d5 0x202021c38d0086 0x7ac23640338066 0x4d6391842e8257)) (q (w 0xcbc18f87010249 0x49619782a10662 0x25e41582f7012d 0x1bda09bc34d0ef9) (w 0x1acc2c3414b9002 0x12720adc57d0ae6 0x3c0098573002a 0x42c2ac40098012))) (q (q (w 0x24358857d0a22 0x8dc000400f89f6 0xdc40858006802b 0x89c0f88254800f) (w 0x13ec0d0800702d3 0xcc359400781ba 0x5040a181f70942 0xce1ca83910732)) (q (w 0x68400381691011 0x202003c0dd09f6 0x13fc1694081854a 0x1acc1c38395004a) (w 0x1d2c2844169828e 0x16120bcc5010a26 0x8d40bc85610216 0x5a4016821301ba)))))) (q (q (q (q (q (w 0x1284359808103f6 0xcc0038145028e 0x2400780dd0042 0xe541c8839909f6) (w 0x1743a54007802a 0x6b437c81568013 0x14742aa854b0146 0x172c2cd8578801f)) (q (w 0x52c431856a802b 0x3e00780150606 0x5606388010a99 0xb62f485df0d65) (w 0x5631780150bc9 0xc60cf80310079 0x55a01ec40b0e61 0x1c1435587110e12))) (q (q (w 0xf601e84208103 0x31e3b187c9075d 0xc0c3e286dd06fd 0x13bc3a883d481bb) (w 0x9ea0a5c4810512 0xeb20abc5230d0e 0xadc1f341798096 0xb0402083ea82f7)) (q (w 0x46e08d83ce8083 0x150a04ec09d0e45 0x12f423787290472 0x157c3c785550f8a) (w 0x10742b387650a9a 0x28c1aa83410faa 0x8d42a5835f0a3a 0x1cec27c834d0aa6)))) (q (q (q (w 0x15642b08723072a 0xfa20bec0010aa2 0x444216418582da 0x446186840d0676) (w 0x20620ccc09f09e5 0x1cec391419b8216 0x15dc02241b38756 0x6d626e846b089a)) (q (w 0xeba00bc0170001 0x57c1e9404b8096 0xd3429f41bd82ca 0x72e35b8382838f) (w 0x20efc3170745 0x72c01241e98466 0xeac42d85408397 0x71c29685370396))) (q (q (w 0x2ba0e5c001046a 0x1bfc044837901be 0x9f4156833d0672 0x147c062878109be) (w 0x45c28e84f70fae 0xeac07e81070252 0x8d40e5852f038e 0x37e0f485270002)) (q (w 0xb54098846105f1 0xc44359854083db 0x14dc0e580df03da 0x37e00081c70a5a) (w 0x218429983870a81 0x9f436d833905fa 0x31426e878108ce 0x147427b851f00b6))))) (q (q (q (q (w 0xdf40838129022e 0x37c1d483af072e 0x71c29685370a5e 0x16e0f485270002) (w 0x150435983870f59 0x14b40e383a900b6 0x210401e40df8a6e 0x150401ec40f0816)) (q (w 0x40e3853701be 0x37c054854081bf 0x2a629b852d00b6 0x11a40f1844b0fe1) (w 0xc3400680b7002e 0x20fc3be80990616 0x45c28f80a90f7a 0x12041d580fd020e))) (q (q (w 0x14dc02d80df09b6 0x8d429281c70a5a 0x14fc0f485270002 0xd24088827a801b) (w 0xaf405e857a80b7 0x13cc28640a98042 0x2431640b78af2 0x16c432b85cd0a1e)) (q (w 0x16fc0ba80448013 0x842a585010ba6 0x37e2d98020817b 0x85400b88230ce9) (w 0xe4068820b0102 0x124207ec6ab046a 0x4cc1fa80171046 0x1cb4224840709a2)))) (q (q (q (w 0x119c3828215037e 0x4842ae4111825e 0x82c06080c50d46 0x1aac07e864d0222) (w 0x2cc331861d08ce 0x8d43ff817502de 0x8cc06f802102e6 0x1574416864c81fb)) (q (w 0x30406280d1020e 0x198c30e80fb01f2 0x11340a781948223 0xe1c07e413388d6) (w 0x5d410180df0c36 0x3941bf40fd8042 0x126c1828443043a 0x6fc09e8471088a))) (q (q (w 0x3f432680d10416 0x2cc0eb877102aa 0x186c0b9816f025e 0x1aac195802102ea) (w 0x11a422584670db6 0x18c43aa853a81cb 0x4cc409806303ce 0x11a422580e5029e)) (q (w 0x840ba86630c3a 0x19d2072c20301be 0x145417981290faa 0x187403180590c62) (w 0x87c41140fd8cc6 0x39400b803908f2 0x187441d831d01be 0x85438281550cc6))))))) (q (q (q (q (q (w 0x3ec23386ab0416 0x53c22d80cb031e 0x33c0a9812f02de 0x80c3ff81750c36) (w 0x79400082350042 0x1bbc3b580cb83c6 0x160407e809f036a 0x45c29d855d0a2a)) (q (w 0x41c09381210252 0x186c11a85d3031a 0x19d433b82330bda 0x174a06fc0010cb2) (w 0x17b430d82350aee 0x74a072c0010466 0x113407281d70196 0x444234846b0896))) (q (q (w 0x174c0c680fd013e 0x19dc11985ed046a 0x32e00086590cea 0x14ec06582390b01) (w 0x1fac13d40cb8002 0xd7c01d81ab0fae 0x29c3ea80cb03f6 0x196433a867701be)) (q (w 0x32e000861d0cc6 0x40fd835f1065 0x8cc2f485df0be2 0x4119883b0002) (w 0x20ea06fc0cb02ea 0x1532072c0010466 0xe1c1cc81130212 0x179207ec56d06fa)))) (q (q (q (w 0xe405587650f1e 0xd041a6841d021a 0x6cc1d585030fae 0x1f5441a85e101fa) (w 0x17a42ef812f014e 0x16cc06f8527013e 0x32c0ba82390ada 0x411a82330ffe)) (q (w 0x411985f101ca 0x1c0a055c0cb02ea 0x53c0a981af034e 0x176206fc1d503a6) (w 0x19c2072c001046a 0x175a07ec0591016 0x11da088c001046a 0x3a4027831b005e))) (q (q (w 0x30c22c821b01ce 0x11c4381849b0122 0x4bc3b581e5027a 0x53c234817102ea) (w 0x119c23186ef02a6 0x27c07c846b08aa 0x254391402f80b2 0x37c00b803d0682)) (q (w 0x117c225802f039e 0x16407c86ef08d2 0x140c2b6883b013e 0x4a408b85270a9a) (w 0x16cc2f881270242 0x1ffc2ef85e90bba 0x4bc000823503d2 0x41c065817702ea))))) (q (q (w 0x1a141b6402f8156 0x1fac27e404f8d22 0x42c2b1882b01e2 0x1d1422780390f62) (w 0x22c04780830906 0x1640db8193010e 0x63411a851b1062 0x8cc31380e50cbe)) (w 0x19f412686f104a2 0x25600082390b0e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,192),(3,626467181415060476934984171553),(4,69521499697027789899300951),(6,123709487775768),(7,19914989391530997470395496968676562617779156680726),(8,94904624852840169098043423),(10,8043618172539943247899),(11,1982578),(12,14497112150),(13,1121523315909451977),(14,109412682498185),(15,8560329705974331457736),(16,1425454),(17,225331384312115152915699851293),(18,1094496220117393614),(19,166037463359530),(20,8560329705972183711912),(21,100953940049993600305061902),(22,9335065932722649645114),(23,15703859243),(24,35228761134636006231303454306778448017),(25,626465670110090427011580559513),(26,846816880043695580120248672326),(27,557135888315051691075982991500),(28,14362787926),(29,9335079445720152088721),(30,9335174031210213736641),(31,1139547610560299193),(32,129206576603275),(33,9335110967619747266734),(34,17833390022427487640985617),(35,15771197483),(36,66498631741153310279942292),(37,68917073748276913007493262),(38,386576056282925219763169146799176911298566),(39,4243233078741865717802),(41,1121523865061171361),(42,76473487341701395385958553),(45,616567590220344649317176852666),(48,1139539913509404845),(50,159),(53,76472970819339488595509405),(54,1121520017038975169),(55,9335079445720152416413),(56,12953460790),(57,7674638247921580048399),(60,62871263855890825760309384),(61,1734165097308804530193),(62,2914900833214291689489),(63,130869245464505973024653331),(64,8458391268877788209022059355234330),(66,26297162157928485549760526),(70,1008885484522561551),(73,554663028300211898545858822166),(74,76169263417735002540335146),(75,75264044999724857205956753),(78,76473745663674071534739650),(80,708166385832460672309781717020),(83,76473745596118426648592544),(84,569520124632571901724440264726),(86,129206643695786),(89,163425918870881067947998134278),(90,8597209675625951494338),(91,539789615011368220744575352854),(92,4726336291827668145193789743661209),(93,1139547610023633080),(94,4746544415961650002709907979370527),(95,111834825621627465345155122),(99,1117020815793389728),(102,139104932602037),(103,19949452987168099316097063),(105,75263934278737916188688529),(106,51684788792242637996531737),(107,15771975755),(108,389318588379360271187041030474994725150734),(109,9335142492817743012045),(110,284754017687192385712879280150),(113,1139547611231699154),(114,2064438),(118,10551929455767118389273),(119,16912949420),(122,9335142496116479287505),(123,86446239720617418101612558),(126,623991295063813034611507904529),(127,1116994972638502939),(128,100953792421997815033094158),(129,8043618171432042995739),(130,5030428817909492987946155984994318),(136,2031670),(138,539789007449265794708884676622),(141,1117019716349010086),(143,284753715308100463677694885914),(146,846820507706706249576388157522),(149,71032804613071903653241005),(152,76171514204256367978053776),(153,1292563332779548686),(154,75264192587205291147804856),(155,9187519003930767540431),(156,1026919683100868776),(157,124806650757288),(158,1819482839713120290),(165,22199132163408425948558882952021596424502114500752),(168,255035597287485055050755227658),(171,73450914551760238665105602),(173,1013431425616298014),(177,1040455771824242862),(180,626465670110185009752258748576),(188,68917073730262514498011278),(189,129207784562893),(190,9335065930520941789212),(191,837765199746654346),(192,139104597319885),(193,1026919682966642856),(194,15772434475),(196,139102986313901),(204,16624464202812858466246673),(205,10551749296388726538257),(213,123709555318944),(217,616563056637863142515623067793),(218,10967327763580991259741413057170120718),(220,1089973376620331187),(222,127006882013353),(224,68917073739262014017216666),(230,963870386419859479),(236,102266997989522),(237,1121515068766822581),(238,9187523510829668040878),(239,4908882931230759982399948535824530),(240,129207784661197),(244,187),(245,1026942225639629000),(264,9335174031210683580598),(265,927828394320977935),(276,869295894763380881),(285,4665414777546453007189362027651104),(302,15705358563),(306,31131869222130632009891854),(329,1049465170840576134),(330,8671005660219488985293),(351,129207784661199),(356,8634062630277010899082),(358,129207985717422),(361,68917073721255315042222240),(381,4624946526731039330177480918401192),(384,13208332675371715977263),(392,1013428676904624273),(393,5132063721132041235705038399504528),(396,1121523315305357481),(398,7504776311600451284117091019718690),(402,75264635291046463315312792),(403,9150688561780017922200),(411,26296202859679909463449614),(421,75264635322574957832405161),(428,9187505488733100589209),(433,1139547061408506029),(438,13208386729563971313711),(450,8929282601297611768013),(452,1734183111707314012174),(461,9335079443521531822237),(464,9335079441323112546492),(467,139104529907893),(476,16242262243),(477,16242229475),(480,127008962429102),(481,75264635336085756714516649),(490,1094503917571063974),(496,1117019716348870822),(503,8670879540735808716968),(512,1292565532004139034),(514,16926990787607296603275286),(520,8634058098081557733406),(524,1121520016569073824),(526,1026940026280878283),(527,1121520016703463627),(528,76473745663674068514472104),(536,125909182455961),(543,616563056637867653262143127709),(544,3947873480190233624590),(546,14942159955973048975366),(549,3449143),(550,3481903),(551,3514655),(556,127242468005662085500534803),(558,1787957642321526818),(561,3416349),(562,3514653),(567,3547423),(569,9335174031210683621558),(572,1139547611231617208),(573,1094503917638443174),(575,2029367053930761338902),(580,170977212547086),(583,3547447),(591,136351522848936),(599,3481935),(605,3514711),(609,3948013102774603866126),(610,3514715),(613,102266997989527),(614,27808651527870649867649038),(619,3481959),(622,10551803340134145040398),(625,3449203),(630,76473524235189542268297410),(631,8634058125577939419334),(633,1734183111707314012177),(637,711654513233231905),(638,8412728729037172129949),(645,129206509478058),(657,1094503917571219669),(675,2914918847062709837841),(685,5801338663746843266007961497813024),(712,41376947734807895966890154518063185998),(714,16980418748),(715,123157383315624),(717,284752505349182113926925770781),(719,138550546104488),(722,1013430876330533009),(725,13651113095330338922551),(727,76472970819339488259735709),(734,139104933011644),(753,76472970819354333076275345),(757,1134993977986187297),(774,16309330130),(775,188030850195478),(788,14206428078128464511811598),(799,5801308944722386652897029327806496),(802,70126220951324129169359015),(832,1026942225639678146),(836,1058466873409683663),(837,1139547610359202005),(840,1360143716006092842),(842,1925315),(846,8043492068451037167649),(849,68917073743779359821660314),(850,626466576952141681115188641945),(853,3416379),(855,76472970819351584162988192),(857,9335079445721964413122),(860,76472970819353232557736090),(862,14765744323),(868,238047421841422),(871,9335079443522806939842),(872,16309330098),(873,14430003350),(874,18136064257745605194104854),(875,1139547611231699122),(876,133606435250346),(877,3416411),(886,15503745190),(887,1734165097308804530190),(888,16711983288),(889,1139539913106604205),(893,16926990841658739207225358),(895,8929206035155875692742),(898,3416435),(899,35063091961344752762634262),(904,11585073225236054728730),(905,8412728724089973784721),(906,932352336927637648),(909,9187505493132019515469),(910,8412728726839155589314),(913,9187505493132019597506),(915,123709823721632),(918,1139544861244612796),(920,136905573990569),(921,6715398548333900587023),(925,1013430876196315281),(927,127007620407462),(928,1292566082363932698),(929,9187519004480590389422),(930,1121520016703504534),(931,16926990841650492131688462),(933,3800421135786149535758),(934,10551803340134145040406),(935,981871590654828571),(937,284753715345052483775252078606),(938,76472970819346635488239769),(942,1121520017039089872),(944,1121523315976634537),(946,139104933011676),(947,1139547058120138920),(950,12765561280205473407007),(952,11437373169657520209951),(953,73450914551756390441533634),(954,139104530211029),(955,123709354016928),(963,133606435250378),(966,127008761258150),(967,8929215044004330766538),(970,1121523865061171353),(975,75264229494205887253414082),(979,139102986444957),(984,10551929453568162258958),(986,851282596369686674),(997,626472622208469602207538938050),(998,1139547609419415733),(999,139104932561077),(1001,76473745596118427588305090),(1002,76473745596118426715701408),(1003,117112015798416),(1005,9187568539678377894089),(1006,139104597057717),(1007,233649375363086),(1008,869283249371987984),(1009,1058470169729679532),(1010,8966176092741350858926),(1013,136903225057464),(1016,11437499272096421175318),(1019,1292596872448065586),(1020,1139547611231748280),(1022,963870386016215063),(1024,711654509138894875),(1027,1008885483583037465),(1030,4665414770292676692496626244509728),(1031,355825055646957582),(1034,10551803352778528759833),(1037,86441553675605619815735313),(1041,1139547611231649980),(1044,1734183111707314044942),(1045,75264044999732556069077149),(1048,99517682008208),(1051,708167595791243854139286085654),(1054,74055635715979087561023695),(1056,139104597057709),(1059,86446239585456102966550550),(1062,139103321989277),(1064,10551803339584254976022),(1067,8043492070644355678235),(1070,133603750527158),(1072,12765561280206010277919),(1073,27808651527885493341773846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1640691,get4 s1640691 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1640691 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x15c031804b0c6d 0xd7c0e685eb0712 0x34c0d980ab869a 0x106404a80970e26) (w 0x94412686f10b0e 0x197c00082350472 0x25601786270cfa 0x4a42b080450a31)) (q (w 0x30e00081070242 0xf82022c10b0089 0x5343378519033e 0x113c0c886910336) (w 0x83c24a8497089a 0x16142d7856101fe 0xff442e865d0be2 0x10dc0e281b90b7a))) (q (q (w 0x8e412880710b2a 0x411a80950466 0x19ba038c1a3005e 0x7440a681550236) (w 0x3fc10784930896 0x165412a85af03c6 0x8e42c282330be2 0x161406181110002)) (q (w 0x411c82330be2 0x8d442e81a307fa 0x6e421b80010466 0x8cc038802f046a) (w 0x71421b40958002 0x16f40dc4095812a 0x8d404a80cb8f9e 0x197204ac0010466)))) (q (q (q (w 0x411982350196 0x32e32f8095812a 0xba40b381fb0039 0x4a4179807704aa) (w 0x18c02c86370a36 0x15c000867d0b0e 0x27c00681cc803b 0x8d408381270712)) (q (w 0x1de2c380e50002 0x1a7439f802b0c6d 0x70425784fd087e 0x122c04b882b01e2) (w 0xe419b87710bd6 0x20c0a3814d0e8a 0x3bc37d808b011e 0x78c0ec84cb03f6))) (q (q (w 0x189c2c3807704aa 0x32c00e867d01ca 0x1c404a82330472 0x68c0178001046a) (w 0x13f4024827a8057 0xe22024c82b0fd6 0xda038c51b0216 0xde069871306be)) (q (w 0xdc28d805900e1 0x158c118813f0316 0x1d1401c80a50092 0x19f407285870832) (w 0x92c11c8233046a 0x5e201bc001048e 0xc2024c6af09da 0x1c4c03a83ad05b2))))) (q (q (q (q (w 0x402b80490426 0xeb41ca803080eb 0x452018c0010e26 0x14642b085f10216) (w 0x27423c40958b0a 0x19c02482c9012a 0x1dd409c80750062 0x183401b822d0456)) (q (w 0x21c045808f0106 0x6e400280130016 0x8e412582470f6a 0x63400082350466) (w 0xac0e18215005e 0x42c3fe83888017 0x4e000823500b2 0xac00082490015))) (q (q (w 0x41c09380d88017 0x42c41440378002 0xd2c09d404980b2 0x23c20580e304ba) (w 0x88411587b50372 0x411a865d0cbe 0x2e015800b0386 0x314085874109b9)) (q (w 0x1314430402b80b2 0x19e00884970606 0x18fc07b88570419 0x11f424186ab089e) (w 0x20e1c386bc80eb 0x5601780151051 0x21e01787df0929 0x19441c380830d45)))) (q (q (q (w 0x22e32e80c10192 0x23e2c38573014d 0x16428d8507014d 0x161a047c213011e) (w 0x15ea04ac51b00b2 0x67c2cb408d811a 0xf3a04ec001033a 0x13c2bf40cb8c8a)) (q (w 0xe6c21d40d9805e 0x18a40a686ed0f1a 0x8d408e808d0152 0x15ec2ca802f031a) (w 0x37e08380010472 0x155c40a80c50801 0xbc058809f01be 0x6b41dc82390af6))) (q (q (w 0x411985e7002e 0x31420084dc8163 0x4640918557011a 0xbc08380b10a6a) (w 0x5c0d682390af6 0x2c600082330bce 0x314324838f0aad 0x165c10780110312)) (q (w 0x32c23e83d90d56 0x13c04686570326 0xbc0c68235013a 0xee411c857b019a) (w 0x8cc2f38017035a 0xe3c21d409d8002 0x205400885570c92 0x1234243844f0d56)))))) (q (q (q (q (q (w 0x7ec29a809f0fe2 0x2c404e825503c6 0x8cc2f38017035a 0x16f400082390af6) (w 0x208c3e9803c8023 0x1f5204ec23510ba 0x10b4214824f0546 0x2c61ad82690002)) (q (w 0x13bc08382130029 0xe54151829d0faa 0xc441348399070e 0x52065c00106b6) (w 0x14c0ee808f000e 0x8e4119818d0196 0xd6c1888399070e 0x1d0c06c40078002))) (q (q (w 0x8e40c6835b000e 0xd3400c40cb8002 0x6b430980670072 0x32c016815b0d66) (w 0x8cc11a837d070e 0xee421d80010472 0x1654008809d002e 0x1aca008c0010466)) (q (w 0x16041dc843b000e 0x41198239013a 0x4432c86630c3a 0x4608684f2800f) (w 0x4a43ea85e30365 0x42c11980bc805b 0x411a850101c2 0x1ac2a54067831a)))) (q (q (q (w 0x17142e6802d00ce 0x1c00082350b9e 0x2f411c856a817b 0x1e0008235000e) (w 0x11042e580c10d71 0x29c2e3805d0986 0x19c280856b022e 0x174c2df854b005a)) (q (w 0x8d42e785c50b9a 0x1c1168221042a 0x1ae420840678002 0x15d4220880f0182) (w 0x1942c0856d011e 0x88410a802f014e 0x1a05ec001000e 0x1982065c0010496))) (q (q (w 0x1b5c00b804f0782 0x63411a83bf0cc6 0x19c000800b005e 0x6b4043820881b3) (w 0x1082043c02f002e 0x37e36b840b0786 0x21e0798213010d 0x21c38a824b014d)) (q (w 0x37c0338215031a 0x1c115822701b2 0x21e07980010016 0x5406086a50a4d) (w 0x164024810b0332 0xbc2ef854d0a06 0x364033822d0442 0x21c0798001000e))))) (q (q (q (q (w 0x2f411c8572802b 0x406c80150196 0xf6401383ce802b 0xbc0278657005e) (w 0x36c01a40278cb2 0x1134013403584fa 0x165c0d68209092a 0x5c1dc80150bce)) (q (w 0x2c01780d901be 0x884113822b042a 0x560338001000e 0xf3400f80350071) (w 0xd041b0835306b2 0x411a876107b2 0x195a00fc0170286 0x205429a801f06da))) (q (q (w 0x125c26b844f0976 0x15ec0d68209092a 0x37c11c80170772 0x165c2ab86150286) (w 0x2c01786590bce 0x884113822b042a 0x19c0008007045a 0x18740278618803f)) (q (w 0x13c3304027805e 0xbc013802d0cc6 0x7c00a80670002 0xf040b1802c804f) (w 0x8d41f883b9004e 0x7c00a818d0002 0x5c36880de802b 0x1c1158227002a)))) (q (q (q (w 0x127a003c00b0002 0x2e0a48143028e 0x158407f80490a31 0xbc06185af0062) (w 0x21742f887750016 0x8e42c281e9046a 0x5600380010cba 0xc42b0802b0a31)) (q (w 0x5600a8016803f 0x854116824b003d 0x217411c8585002a 0x2c0178001046a) (w 0x7a42f8865d0eea 0x1f7200ac007002e 0xec100401f8826 0x8d40ce825510ba))) (q (q (w 0xbc02440278456 0x7c24f80270a32 0x17c404580010cba 0x7e003800b03d2) (w 0x1c00f82390b09 0x21342b0401f8002 0x4003865d003e 0x161407f8048803f)) (q (w 0x48408b85190ac2 0x1974017801f0252 0x400b800703d2 0x7c09f8014803f) (w 0x34369803a802b 0x3ec04c80a50072 0x19740888001046a 0x169200fc0070016))))))) (q (q (q (q (q (q (w 0x18c31a82f30096 0x1464094801f00ae 0x125c22788150336 0xbc00080ff041e) (w 0x17c40d6800b0cba 0x1c2b08111002a 0x7e0328584802b 0x1c0008233002a)) (q (w 0xe643d38000802b 0x1d9c00040358cba 0x1c01a80148093 0x2540178076800f) (w 0x432f8129022e 0x4340cc4015800e 0x50c0a3859e806b 0x1c4c055404f8292))) (q (q (w 0x8d4126841901a6 0x25c11c8587005e 0x19f4000804f0366 0x5400386270cbe) (w 0x85400e819280cf 0x11ac355844d041a 0x17cc062881508ce 0x8cc072802f0a82)) (q (w 0x158c00082390b0e 0x54313804f012e 0x19c003865f0cfa 0x7ec20c80d2803b) (w 0x19f4000801d06be 0x54003865f0c4e 0xebc20c80b4803b 0xd7c0fd87950356)))) (q (q (q (w 0xd42a040678002 0x161c00e851b00ce 0x197c00a804f0472 0x1c33e80e50c4e) (w 0x5a003c001005e 0x79418e80158db2 0x1894067801d8e8e 0x1c1400383e302de)) (q (w 0xd40b6812f08ce 0x6540aa8671029e 0x25407c846b089a 0x161c28d810d013e) (w 0xbe07280010472 0x114c069871b00a1 0x78c075845d0832 0x75c0ea8205034a))) (q (q (w 0x40d9837d00d2 0x33c00e8670809f 0x27c1f1804f02aa 0x119c3828463018a) (w 0x167440a84690896 0xb3404b85630c4a 0x161c0178007031a 0x5bc0b680e50472)) (q (w 0x411985f302e6 0x53c0f381d4803b 0x13c00e8388809f 0x158c40a84690896) (w 0x634166802f012e 0x27c11985f3000e 0x39400082390b0e 0x18dc179804a803b))))) (q (q (q (q (w 0x17ac00e805700c6 0x17cc01780970366 0xb3411c85410b0e 0x41198007031a) (w 0xe40e6800e803b 0x101c0f186ff002e 0x2c43f58299007a 0xdf41c386b3074a)) (q (w 0x3e0008239046a 0xe410a80d507d5 0xd341d0841d02fa 0x411a800f0756) (w 0x8b42d7402f8faa 0x2b439f82f88097 0x1bbc0b6814d00a3 0x2034281809f006a))) (q (q (w 0x23c11a802f0b7e 0xb405387d70472 0xb3400e804b0faa 0x41198007031a) (w 0x5b403a8192805f 0x8543b283eb0f1e 0xeac1a683a1083a 0x1f5c047856d001e)) (q (w 0x12c27d87d5014e 0xb3400e802d0472 0x41198007031a 0x5b4056827a806b) (w 0x147400780130e4e 0xbc293800d09ee 0x1f5c02584fb006a 0x743ea802d014e)))) (q (q (q (w 0x1c0c682cd0472 0x1c34a80010466 0x5c0df831c801f 0x5bc23981d30416) (w 0x1c1422580c5036a 0x11a429385390d56 0x8cc0a7815508ce 0x1641c486ef0f62)) (q (w 0x147c2a08039039a 0x3429084f70a3a 0xf8c11a85250a56 0x4840948107000e) (w 0x360078001022e 0x1114048830700fd 0x4f427486c902a6 0x4e00383e3063a))) (q (q (w 0x760a78489009d 0x95c12d80850ae1 0x9ea009c01d0026 0x84c2b9801b0a16) (w 0x5b40b9801300b2 0x6341e083c5025e 0x1c2398017035a 0xc7200dc001046a)) (q (w 0x15940a7849309c6 0x6c008847f041e 0xf141f18219042e 0x1c2398017035a) (w 0xc7200dc001046a 0x4cc382816f03ca 0x119c00880590e8e 0xf8c2a280a10a86)))))) (q (q (q (q (q (w 0x411a81cd000e 0xdf421d401d835a 0x119425d860f009a 0x125c096814f02a6) (w 0xe400d87110daa 0x1c2398017035a 0x9ea00dc001046a 0xe1c1c2802d80da)) (q (w 0x3142bc8573005f 0x41c00e801b0192 0xf1400681210252 0x5c125818d0782) (w 0x93c05d800708e6 0x8d40078117039a 0x1bcc1f7401b8002 0xab41be83190f9a))) (q (q (w 0x1d4c011836b0682 0xbc08185e50606 0x5b401b84670db6 0x15342b6801100b2) (w 0x4a4083801b0bbe 0x6341e0800d0242 0x2ec0038473002e 0x45c0e68039049e)) (q (w 0x460008235001e 0xc0c040837d10c5 0x2054062850d08ce 0x140c27c87e1005e) (w 0xe40e680110a0e 0x45c0908129020e 0x5c0c683c1001a 0x2ec11a800708e6)))) (q (q (q (w 0x460078001049e 0x641eb86b30875 0x44195834d00a6 0xf0400782330496) (w 0x460008235031a 0x1e1c1d885ab002d 0x4c200cc41f07ce 0xca4191875d026e)) (q (w 0x101c00c805b04f6 0x14c2f9842d07ae 0x40948233049e 0xc7200cc34d0c4e) (w 0x1c442ce81e50432 0x6e06281ad0b36 0xedc003818500e1 0x17cc01c801b002e))) (q (q (w 0x112c02782330032 0x119c23486ab0e0a 0x158c2c3809f01f2 0xf141e08011012a) (w 0x1c1f1818d046a 0x45c0908129020e 0x46006800f0002 0x146c2c3809f01f9)) (q (w 0x411a823a8033 0x5b408f80b68037 0x1f6c01c81cd07d2 0xf9c0bd82ad04f6) (w 0x8d438a82bf0e9e 0x93c05d801b0242 0xb3404e83bb002e 0x1c12581e9031a))))) (q (q (q (q (w 0x4a408b800d0032 0x44000800f020e 0x1b240aa855a803b 0x2fc092402388de) (w 0xc0c01184bd09d2 0x6b400082350072 0xa4a00dc2130036 0x1bfc0ef8053000a)) (q (w 0x1608b8235069a 0x6c25981010c55 0x2ec09080050046 0xb3404e8017049e) (w 0x1c12581e9031a 0x41c00680110032 0x45c094801d0426 0xb2002c001001e))) (q (q (w 0x14041838703c2 0xb3405d809d0776 0x640f4824f0496 0x41c003818d0022) (w 0x3c00081170252 0x35c2a34005801a 0x1c1dd82bf0b8e 0x1404022816d018a)) (q (w 0x411a85bf0ad6 0x604391803c8023 0xc2422c40198816 0x31404d81b10122) (w 0x85c0d4820a8037 0x4400d85ca803b 0x5bc2e183c502a2 0x6542df804502e6)))) (q (q (q (w 0x15ac0c687330a02 0x4600b8001046a 0xe5435983d70269 0x1744127824b0876) (w 0x6400b801d0022 0x11a423586ab089a 0x16fc26e80c508ce 0x152c2b5873303d2)) (q (w 0x142e785c501ca 0x4a4083818d046a 0x3c00081170242 0x43403d4005801a) (w 0x1433e400d813e 0x4440068518801f 0x4600082550252 0x3442b081090809))) (q (q (w 0x4443288399013e 0x78c0e4872d0872 0x6600082270022 0x400c82330be1) (w 0x66002801f0a7e 0x5a00dc0050a7d 0x28c2f880dd074e 0xb4c1a080390466)) (q (w 0x194417d85610622 0xe1c1c883990d66 0x51411a837d072a 0x44400d82270292) (w 0x6344188129000a 0x76000800f0032 0x1c9c21e871d064d 0x1400e83ab0e76)))))))) (q (q (q (q (q (q (q (w 0x20c409482270292 0x40078019031a 0x1f8a00cc0050c46 0x5bc18e401d8466) (w 0x119c3558705041e 0x158407f81090e9a 0x27c00b81ad00d6 0x8e41f08585076e)) (q (w 0x55433781e90be2 0x444024801b029e 0x640a6812d0cfa 0xf8c00081490376) (w 0x6600380050c46 0x55c3b983110295 0x1db402381968037 0x1b2423584c7089a))) (q (q (w 0x146427d80591036 0x19bc0aa8585000e 0x4a401340238222 0x8e42f8801b0046) (w 0xd8c3ba818d0466 0x1acc1cc839506fa 0xe1c328800b0c46 0x1c00c849f0876)) (q (w 0x19f400280010092 0x5fc0284019800a 0x224057800302b2 0x4fc1d0833d0672) (w 0xd1c1d440038286 0xf541ed86b30f96 0x4200dc14307a6 0x6400f814d02c2)))) (q (q (q (w 0x1f431a4011800a 0x10e2011c27d051a 0x3d400186b3107a 0xf5400d83db0626) (w 0x63411a802307a6 0x40f481410c46 0x640a1800f003e 0x1a40328007000a)) (q (w 0x13341be80808007 0xc4c32880d10606 0xedc00e401b802e 0x4400180390036) (w 0x27c08680f908ce 0x4fc0a0818d046a 0x1a40f480010be2 0x64007801f00b2))) (q (q (w 0xeaa001c007000a 0xc41c887770742 0xc28c81290096 0x14fc0a1813f0c46) (w 0x400c800f0222 0x4c01c4003800a 0x4b40b9816f042e 0x13cc02c81050046)) (q (w 0x158427d809f001a 0x1ac0de85851002 0x50c31182350472 0x6b428c853f078a) (w 0x4440f485f1002e 0x59423d83130ca2 0xc0cf814102be 0x1c00c800f000a))))) (q (q (q (q (w 0x1c4400a40038002 0xac233816d0d56 0x22c04f805901f2 0x43c11c824b0b0a) (w 0x7a42f881430a32 0x158410a81110a7e 0x3c0028003045a 0x3600080070032)) (q (w 0x8e422780ed0b09 0xe400b8711092e 0xe441d5871d0a46 0x4a4018808b04ea) (w 0x8541168561001a 0x17c429f81110006 0x188c000823503d2 0x50c09f8007000a))) (q (q (w 0x1bba001c00f0032 0x5cc0b780b300be 0x75c310869102aa 0x11a4235844b089a) (w 0x17c40aa88150212 0x8e42c2809f0466 0x1582006c1110002 0x188c000800d00de)) (q (w 0x3c00c815d0286 0x14fc00180050cde 0x1d2c01c4003800a 0x8d401983ab069e) (w 0x146402e8111024e 0xec00087550c6a 0x188c001800b0cfa 0x29401c40058cde)))) (q (q (q (w 0x42c21d840502d2 0x12c07f849f0ac2 0x95400f81e303e2 0x1d540888127046a) (w 0x2c01d85190002 0x3633e80490c46 0x1d2c21d81690071 0x3e0c682350342)) (q (w 0x12400782330019 0x49c3378155000a 0x18d428c805d0222 0x19f401d80010eaa) (w 0x1631180030016 0x53424f847b06c5 0x7a412a800d03e2 0x1240008127018e))) (q (q (w 0x1f941b1400d8cfa 0x634000800d0342 0x188c001800b0076 0x1c33e800503d2) (w 0x15420e8786801b 0xcc1d683ab0fae 0xec3aa8005001a 0xc093867d0016)) (q (w 0x1600386230002 0x14218869500cd 0x1c0008003024e 0xb443cf83ba8007) (w 0x5940c183eb07d2 0x105c23c843304aa 0xb34001865f0c2a 0x1c0c680010466)))))) (q (q (q (q (q (w 0x165a002c42d0652 0x10ec115822d0172 0x1432f8417082a 0x7ec0018795085a) (w 0x1e4004400b8002 0x10d434082d9052a 0x108c0b283d902d6 0xd6411a83530072)) (q (w 0x411982cd0c2a 0xc32f8007031a 0x10c0d680928013 0xec400487f9002e) (w 0xd040fd8597003a 0x8e42bd80a50bce 0x8d41a980390b9a 0x8cc166861506b2))) (q (q (w 0x197c003818d0002 0x4ac12a40098006 0x22006c22b0876 0xc32f800d019a) (w 0x1c0c68233059a 0x2c1b0800103f6 0x5c06e86488013 0x10ec2de837d0d9e)) (q (w 0x179c2bd8557014a 0xe42e6865f0c2a 0x8d41a0836106a6 0x8cc16682390006) (w 0x4641258007031a 0xfa2005c0010012 0x83c1fa816d0762 0x119c0d686ab0e0a)))) (q (q (q (w 0x11e406284dd002e 0x179c2bd808d0aae 0xc11a85cd0cbe 0x41c00382330472) (w 0x101c00481190246 0x40fd800b085a 0x78c1d887068013 0x10a42178029080e)) (q (w 0x2e0008319046a 0x360008247007d 0xf9c42383b10fed 0xe6c36782d1020e) (w 0x165c115843b000a 0x3421687cd080e 0xc6430a82cd04de 0x8cc2f381ad0016))) (q (q (w 0x197c0038473002e 0x14d411c857b013e 0x8d400185cd0012 0x165a002c18d0002) (w 0x9ec20a81db1082 0x6b4005800507ae 0xb342398319002e 0x185432f8007031a)) (q (w 0x15ec04f82330bce 0x411a85cd0472 0x1600180090a6a 0x10b439881f30b2d) (w 0xc32f80011082 0x1a2403085908017 0xc04324838f03c2 0xbf419c80390606))))) (q (q (q (q (w 0x155c108801707ee 0xf2c40a83b104fa 0x135c22787050792 0x75c245848d090e) (w 0x1854003818d059a 0x15ec04f82330bce 0x1a2c00485350472 0x1734002865702aa)) (q (w 0x105c2038001046a 0x36001865f0016 0xdf41c7876d0c91 0x165c2ab82ad00c2) (w 0x13140fc881507ce 0x34246842f089e 0x5c1dd81ad03ae 0x55400584170816))) (q (q (w 0x15ec04f80050cae 0x8d42e6865f0bce 0x411c8233000e 0x1600180090a6a) (w 0xaa413280730151 0x7ac0b68183030e 0xf141dd83e707d2 0x17342bd809f031a)) (q (w 0x1c21d8535046a 0x197c00085970456 0x201c41b400b8006 0x20542ab8229071e) (w 0xec41fa84e908de 0x6b400586570052 0x108c205843b002e 0x21041d08407084e)))) (q (q (q (w 0x63416685970456 0x185432f8005000e 0x15ec04f82330bce 0x411a85cd0472) (w 0x2e00180090a6a 0x92006c0cd0001 0xfac1dd817f0082 0xf640f586cf07ce)) (q (w 0x4fc2158325054e 0xf4a007c2cd0d02 0x155c0a6839b0536 0x11bc247881503ae) (w 0xec41dd83f509d2 0x102c00b801d035a 0x179c00784070846 0x173411c857b013e))) (q (q (w 0x4fc0048535046a 0x1854006800b03f2 0xb3400280030cbe 0x4003818d0466) (w 0x13a42378850800b 0xec411683f50aae 0x1c0c6801d0876 0x8e42bd809f0cbe)) (q (w 0x173411985e7035a 0x5c00082350006 0x2429a84070816 0x197c006800b027e) (w 0x1421a80050006 0xc32e80030cbe 0xc11b80208007 0x2))))))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h40 h52 h55 h56 h95 h184
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u184 := negOk (f:=f) (i:=184) (fun eq => h184 ((endpointIff z 55 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u54 := (R (R u56 (R (R (R (R Z2882 u24 24) u40 40) u52 52) u55 55) 56) u184 184)
  have u64 := (R (R u56 (R (R (R (R Z2884 u24 24) u40 40) u52 52) u55 55) 56) u184 184)
  have u63 := Z3230
  have u127 := Z3231
  have u61 := (R u64 (R u63 Z3232 63) 64)
  have u59 := (R u64 (R u63 Z3233 63) 64)
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u62 := (R u64 (R u63 (R u56 Z3266 56) 63) 64)
  have u60 := (R u64 (R u63 (R u56 Z3269 56) 63) 64)
  have u48 := (R u64 (R u63 (R u56 Z3272 56) 63) 64)
  have u32 := (R u64 (R u63 (R u56 Z3273 56) 63) 64)
  have u2 := Z3893
  have u66 := Z3894
  have u50 := (R u54 (R u34 (R u18 Z2560 18) 34) 54)
  have u118 := (R u54 Z2753 54)
  have good : Claims4 f s1640691 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1444,(R (R Z2960 u123 123) u125 125),(R Z4072 u32 32)⟩,⟨(R u65 Z434 65),Z1763,Z3540,(R u65 Z434 65)⟩,⟨(R u95 Z753 95),Z2070,Z3901,(R u95 Z753 95)⟩,⟨(R u54 (R u18 Z1083 18) 54),(R (R Z2355 u48 48) u62 62),Z3976,(R u54 (R u18 Z1083 18) 54)⟩⟩,⟨⟨(R u65 Z126 65),Z1530,Z3017,(R Z4099 u60 60)⟩,⟨Z519,(R u98 Z1836 98),Z3632,Z519⟩,⟨Z819,(R u98 Z2148 98),Z3920,Z819⟩,⟨(R Z1231 u120 120),Z2377,Z4017,(R Z1231 u120 120)⟩⟩,⟨⟨(R u65 Z232 65),(R u127 (R u95 Z1598 95) 127),Z3318,Z4119⟩,⟨Z618,Z1894,Z3737,Z618⟩,⟨(R u82 Z907 82),Z2223,(R Z3939 u62 62),(R u82 Z907 82)⟩,⟨(R u82 Z1316 82),(R u98 (R u82 Z2583 82) 98),(R Z4035 u32 32),(R u82 Z1316 82)⟩⟩,⟨⟨Z318,(R u98 (R u65 Z1692 65) 98),Z3445,Z4142⟩,⟨Z671,(R (R (R Z1982 u40 40) u47 47) u55 55),Z3835,Z671⟩,⟨(R u82 Z998 82),Z2269,(R Z3959 u60 60),(R u82 Z998 82)⟩,⟨Z1375,(R Z2699 u120 120),Z4053,Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1469 u31 31) u61 61),(R (R (R Z2991 u50 50) u60 60) u62 62),(R (R Z4077 u32 32) u60 60)⟩,⟨(R u65 Z447 65),Z1778,Z3575,(R u65 Z447 65)⟩,⟨Z778,Z2083,Z3906,Z778⟩,⟨(R u82 Z1113 82),Z2359,Z3984,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1540,(R (R Z3118 u123 123) u128 128),Z4103⟩,⟨Z548,(R u98 Z1840 98),Z3641,Z548⟩,⟨Z823,(R u98 Z2160 98),(R Z3925 u32 32),Z823⟩,⟨Z1242,(R (R Z2482 u111 111) u128 128),Z4021,Z1242⟩⟩,⟨⟨(R u65 Z239 65),(R u95 Z1634 95),Z3328,(R Z4124 u48 48)⟩,⟨Z628,Z1901,Z3745,Z628⟩,⟨(R u82 Z914 82),Z2252,Z3943,(R u82 Z914 82)⟩,⟨(R u82 Z1329 82),(R (R (R Z2616 u52 52) u55 55) u59 59),Z4039,(R u82 Z1329 82)⟩⟩,⟨⟨Z353,(R u98 Z1730 98),Z3463,(R Z4152 u62 62)⟩,⟨Z694,(R (R Z2009 u111 111) u119 119),Z3841,Z694⟩,⟨(R u82 Z1011 82),(R (R Z2297 u47 47) u61 61),Z3963,(R u82 Z1011 82)⟩,⟨Z1424,(R (R (R Z2748 u118 118) u119 119) u125 125),Z4058,Z1424⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1478,Z2997,Z4082⟩,⟨Z460,Z1794,Z3591,Z460⟩,⟨Z807,Z2106,Z3911,Z807⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2367,Z3994,(R (R (R Z1151 u24 24) u31 31) u55 55)⟩⟩,⟨⟨Z186,Z1551,(R Z3123 u128 128),Z4109⟩,⟨Z565,Z1866,Z3686,Z565⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2193 u47 47) u59 59),Z3929,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1254,Z2488,(R Z4025 u48 48),Z1254⟩⟩,⟨⟨(R Z270 u2 2),(R u95 Z1640 95),Z3339,(R Z4131 u60 60)⟩,⟨Z634,(R u98 Z1936 98),Z3774,Z634⟩,⟨Z924,Z2257,Z3948,Z924⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z2644 u123 123),Z4044,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z401,(R u98 Z1736 98),Z3488,(R Z4157 u62 62)⟩,⟨Z720,Z2042,Z3861,Z720⟩,⟨Z1027,Z2307,Z3967,Z1027⟩,⟨Z1432,Z2912,(R Z4063 u60 60),Z1432⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1508,Z3007,Z4092⟩,⟨Z512,(R u98 Z1826 98),Z3596,Z512⟩,⟨Z815,Z2117,(R Z3916 u60 60),Z815⟩,⟨(R u95 Z1166 95),Z2371,Z4011,(R u95 Z1166 95)⟩⟩,⟨⟨(R Z193 u66 66),(R u127 (R u95 Z1589 95) 127),(R (R Z3226 u125 125) u128 128),Z4114⟩,⟨Z608,Z1886,Z3721,Z608⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2217 u111 111) u123 123),Z3934,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1283,Z2537,Z4031,Z1283⟩⟩,⟨⟨Z308,(R u34 (R u1 Z1666 1) 34),Z3403,(R Z4136 u48 48)⟩,⟨Z657,(R u98 Z1949 98),Z3803,Z657⟩,⟨Z953,Z2265,Z3954,Z953⟩,⟨(R u95 Z1368 95),Z2682,(R Z4049 u62 62),(R u95 Z1368 95)⟩⟩,⟨⟨Z405,(R u98 Z1742 98),Z3496,(R Z4165 u60 60)⟩,⟨(R (R Z749 u31 31) u47 47),(R Z2060 u120 120),Z3896,(R (R Z749 u31 31) u47 47)⟩,⟨Z1044,(R (R Z2326 u111 111) u125 125),Z3971,Z1044⟩,⟨Z1438,(R (R Z2938 u59 59) u61 61),(R Z4067 u32 32),Z1438⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1447,(R (R Z2961 u123 123) u125 125),(R Z4073 u32 32)⟩,⟨(R u65 Z440 65),Z1764,Z3542,(R u65 Z440 65)⟩,⟨(R u95 Z756 95),Z2076,Z3902,(R u95 Z756 95)⟩,⟨(R u82 Z1103 82),Z2356,Z3978,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1535,Z3111,(R Z4100 u60 60)⟩,⟨Z522,(R u98 Z1837 98),Z3635,Z522⟩,⟨Z820,(R u98 Z2151 98),Z3922,Z820⟩,⟨Z1235,Z2380,Z4018,Z1235⟩⟩,⟨⟨(R u65 Z233 65),(R u127 (R u95 Z1599 95) 127),Z3321,Z4121⟩,⟨Z619,Z1898,Z3738,Z619⟩,⟨(R u82 Z909 82),Z2227,Z3940,(R u82 Z909 82)⟩,⟨(R u82 Z1319 82),(R u98 (R u82 Z2587 82) 98),Z4036,(R u82 Z1319 82)⟩⟩,⟨⟨Z320,(R u98 (R u65 Z1694 65) 98),Z3452,Z4144⟩,⟨Z680,(R (R (R Z1983 u40 40) u47 47) u55 55),Z3837,Z680⟩,⟨(R u82 Z1000 82),Z2271,(R Z3960 u62 62),(R u82 Z1000 82)⟩,⟨Z1394,Z2700,Z4054,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1470 u31 31) u61 61),Z2992,(R (R Z4078 u32 32) u62 62)⟩,⟨(R u65 Z449 65),Z1780,Z3577,(R u65 Z449 65)⟩,⟨Z779,Z2091,Z3907,Z779⟩,⟨(R u82 Z1119 82),Z2361,(R Z3987 u32 32),(R u82 Z1119 82)⟩⟩,⟨⟨Z139,Z1541,(R (R Z3119 u123 123) u128 128),Z4104⟩,⟨Z557,Z1850,Z3682,Z557⟩,⟨Z824,Z2170,Z3926,Z824⟩,⟨Z1247,(R (R Z2484 u111 111) u128 128),Z4022,Z1247⟩⟩,⟨⟨Z249,(R u95 Z1635 95),Z3333,Z4127⟩,⟨Z630,Z1903,Z3756,Z630⟩,⟨(R u82 (R Z916 u66 66) 82),Z2254,Z3944,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1332 82),(R (R (R Z2619 u52 52) u55 55) u59 59),Z4040,(R u82 Z1332 82)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R u98 Z1731 98),Z3464,Z4153⟩,⟨Z695,(R (R Z2010 u111 111) u119 119),Z3847,Z695⟩,⟨(R u82 Z1012 82),(R (R Z2299 u47 47) u61 61),Z3964,(R u82 Z1012 82)⟩,⟨Z1427,(R (R (R Z2750 u118 118) u119 119) u125 125),Z4059,Z1427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u95 Z1484 95),Z2998,Z4084⟩,⟨Z471,Z1795,Z3593,Z471⟩,⟨Z810,Z2112,Z3912,Z810⟩,⟨(R (R (R Z1153 u24 24) u31 31) u55 55),Z2368,Z3995,(R (R (R Z1153 u24 24) u31 31) u55 55)⟩⟩,⟨⟨Z187,(R u127 (R u95 Z1583 95) 127),Z3222,Z4111⟩,⟨Z588,Z1867,Z3688,Z588⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2195 u47 47) u59 59),Z3930,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1268,Z2499,Z4027,Z1268⟩⟩,⟨⟨(R Z294 u66 66),Z1644,Z3375,(R Z4132 u62 62)⟩,⟨Z639,(R u98 Z1938 98),Z3786,Z639⟩,⟨Z934,Z2259,Z3950,Z934⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2645 u119 119) u123 123),Z4045,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z402,(R u98 Z1737 98),Z3491,Z4159⟩,⟨Z724,Z2046,Z3866,Z724⟩,⟨Z1037,Z2320,Z3968,Z1037⟩,⟨Z1433,(R (R Z2933 u59 59) u61 61),(R Z4064 u62 62),Z1433⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1522 u32 32) u62 62),Z3013,Z4093⟩,⟨Z513,(R u98 Z1827 98),Z3602,Z513⟩,⟨Z816,(R u34 Z2122 34),(R Z3917 u62 62),Z816⟩,⟨(R u95 Z1169 95),Z2374,(R Z4014 u60 60),(R u95 Z1169 95)⟩⟩,⟨⟨(R u1 Z211 1),(R u127 (R u95 Z1592 95) 127),(R (R (R Z3227 u118 118) u125 125) u128 128),(R Z4115 u48 48)⟩,⟨Z615,Z1887,Z3722,Z615⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2219 u111 111) u123 123),Z3935,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1288,Z2538,(R Z4032 u60 60),Z1288⟩⟩,⟨⟨Z309,(R u34 (R u1 Z1668 1) 34),Z3405,(R Z4138 u48 48)⟩,⟨Z660,(R Z1955 u118 118),Z3806,Z660⟩,⟨Z964,Z2266,Z3955,Z964⟩,⟨Z1370,Z2683,(R Z4050 u32 32),Z1370⟩⟩,⟨⟨Z406,(R u98 (R Z1745 u66 66) 98),Z3524,(R Z4166 u62 62)⟩,⟨(R (R Z750 u31 31) u47 47),(R Z2063 u120 120),Z3897,(R (R Z750 u31 31) u47 47)⟩,⟨Z1053,(R (R Z2328 u111 111) u125 125),(R Z3972 u48 48),Z1053⟩,⟨Z1439,Z2946,(R Z4068 u32 32),Z1439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1452,(R (R Z2964 u123 123) u125 125),(R Z4074 u32 32)⟩,⟨(R u65 Z443 65),Z1765,Z3543,(R u65 Z443 65)⟩,⟨(R u95 Z758 95),Z2077,(R Z3903 u32 32),(R u95 Z758 95)⟩,⟨(R u82 Z1107 82),Z2357,(R Z3979 u60 60),(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1536,Z3112,(R Z4101 u62 62)⟩,⟨Z531,(R u98 Z1838 98),Z3637,Z531⟩,⟨Z821,(R u98 Z2154 98),Z3923,Z821⟩,⟨Z1236,Z2472,(R Z4019 u32 32),Z1236⟩⟩,⟨⟨(R u65 Z237 65),(R u95 Z1600 95),Z3325,(R Z4122 u60 60)⟩,⟨Z621,Z1899,Z3739,Z621⟩,⟨(R u82 Z910 82),Z2232,Z3941,(R u82 Z910 82)⟩,⟨(R u82 Z1323 82),Z2594,Z4037,(R u82 Z1323 82)⟩⟩,⟨⟨Z346,(R u98 (R u65 Z1695 65) 98),Z3456,Z4148⟩,⟨Z690,(R (R Z2005 u111 111) u119 119),Z3839,Z690⟩,⟨(R u82 Z1009 82),Z2273,Z3961,(R u82 Z1009 82)⟩,⟨Z1397,(R (R Z2726 u55 55) u61 61),Z4055,Z1397⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1471 u31 31) u61 61),Z2994,Z4080⟩,⟨(R u65 Z450 65),Z1789,Z3578,(R u65 Z450 65)⟩,⟨Z782,Z2093,Z3908,Z782⟩,⟨Z1129,Z2363,(R Z3988 u32 32),Z1129⟩⟩,⟨⟨Z146,Z1542,(R (R Z3120 u123 123) u128 128),(R Z4105 u48 48)⟩,⟨Z558,Z1852,Z3683,Z558⟩,⟨(R u18 (R u1 Z833 1) 18),Z2172,Z3927,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1248,(R (R Z2485 u111 111) u128 128),Z4023,Z1248⟩⟩,⟨⟨Z261,(R u95 Z1637 95),Z3335,Z4128⟩,⟨Z631,Z1905,Z3763,Z631⟩,⟨Z917,Z2255,Z3945,Z917⟩,⟨Z1341,(R (R Z2641 u119 119) u123 123),(R Z4041 u48 48),Z1341⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R u98 Z1732 98),Z3465,Z4155⟩,⟨Z700,Z2039,Z3849,Z700⟩,⟨Z1023,(R (R Z2300 u47 47) u61 61),Z3965,Z1023⟩,⟨Z1429,(R (R Z2751 u118 118) u125 125),Z4060,Z1429⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1500,Z3003,(R Z4086 u48 48)⟩,⟨Z472,Z1796,Z3594,Z472⟩,⟨Z812,Z2114,Z3913,Z812⟩,⟨(R (R (R Z1154 u24 24) u31 31) u55 55),Z2369,Z3996,(R (R (R Z1154 u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R Z188 u66 66),(R u127 (R u95 Z1586 95) 127),(R (R (R Z3224 u118 118) u125 125) u128 128),(R Z4112 u60 60)⟩,⟨Z590,Z1880,Z3718,Z590⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2196 u47 47) u59 59),(R Z3931 u48 48),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1274,(R Z2511 u50 50),Z4028,Z1274⟩⟩,⟨⟨(R Z298 u66 66),(R Z1658 u128 128),Z3395,(R Z4134 u48 48)⟩,⟨Z653,(R u98 Z1942 98),Z3787,Z653⟩,⟨Z935,Z2261,Z3951,Z935⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2646 u119 119) u123 123),Z4047,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z403,(R u98 Z1739 98),Z3493,(R Z4160 u60 60)⟩,⟨(R (R Z747 u31 31) u47 47),Z2052,Z3875,(R (R Z747 u31 31) u47 47)⟩,⟨Z1038,(R (R Z2323 u111 111) u125 125),Z3969,Z1038⟩,⟨Z1436,(R (R Z2934 u59 59) u61 61),(R Z4065 u32 32),Z1436⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1526 u32 32) u62 62),Z3015,Z4094⟩,⟨Z516,(R u98 Z1828 98),Z3613,Z516⟩,⟨Z817,(R u34 Z2125 34),Z3918,Z817⟩,⟨Z1222,Z2375,(R Z4015 u62 62),Z1222⟩⟩,⟨⟨(R u65 Z221 65),(R u127 (R u95 Z1595 95) 127),(R (R Z3229 u118 118) u128 128),Z4117⟩,⟨Z616,Z1888,Z3724,Z616⟩,⟨(R (R u18 (R Z900 u2 2) 18) u50 50),(R (R Z2221 u111 111) u123 123),Z3937,(R (R u18 (R Z900 u2 2) 18) u50 50)⟩,⟨(R u18 Z1297 18),Z2539,(R Z4033 u62 62),(R u18 Z1297 18)⟩⟩,⟨⟨Z310,(R u34 (R u1 Z1669 1) 34),Z3410,(R (R Z4139 u48 48) u60 60)⟩,⟨Z664,Z1958,Z3823,Z664⟩,⟨Z970,Z2267,Z3956,Z970⟩,⟨(R u95 Z1372 95),Z2693,Z4051,(R u95 Z1372 95)⟩⟩,⟨⟨(R u1 Z423 1),Z1746,Z3538,(R (R Z4167 u60 60) u62 62)⟩,⟨Z751,Z2064,Z3899,Z751⟩,⟨Z1058,Z2329,Z3974,Z1058⟩,⟨Z1440,Z2947,(R Z4069 u32 32),Z1440⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1464,Z2965,(R Z4076 u32 32)⟩,⟨(R u65 Z446 65),Z1777,Z3574,(R u65 Z446 65)⟩,⟨Z777,Z2080,Z3905,Z777⟩,⟨(R u82 Z1108 82),Z2358,(R Z3980 u62 62),(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1539,Z3113,(R Z4102 u62 62)⟩,⟨Z547,(R u98 Z1839 98),Z3639,Z547⟩,⟨Z822,(R u98 Z2157 98),Z3924,Z822⟩,⟨Z1239,Z2474,Z4020,Z1239⟩⟩,⟨⟨(R u65 Z238 65),(R u95 Z1633 95),Z3327,(R Z4123 u62 62)⟩,⟨Z622,Z1900,Z3741,Z622⟩,⟨(R u82 Z912 82),Z2250,Z3942,(R u82 Z912 82)⟩,⟨(R u82 Z1325 82),(R (R (R Z2615 u52 52) u55 55) u59 59),Z4038,(R u82 Z1325 82)⟩⟩,⟨⟨Z347,(R (R u34 (R Z1729 u2 2) 34) u50 50),Z3462,(R Z4150 u60 60)⟩,⟨Z692,(R (R Z2008 u111 111) u119 119),Z3840,Z692⟩,⟨(R u82 Z1010 82),Z2276,Z3962,(R u82 Z1010 82)⟩,⟨Z1402,(R (R (R Z2747 u118 118) u119 119) u125 125),(R Z4056 u48 48),Z1402⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1473 u31 31) u61 61),Z2995,Z4081⟩,⟨(R u65 Z452 65),Z1790,Z3579,(R u65 Z452 65)⟩,⟨Z788,Z2102,(R Z3909 u48 48),Z788⟩,⟨Z1141,Z2365,Z3992,Z1141⟩⟩,⟨⟨Z159,Z1547,(R (R Z3122 u123 123) u128 128),Z4107⟩,⟨Z559,Z1854,Z3684,Z559⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2191 u47 47) u59 59),Z3928,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1251,(R (R Z2486 u111 111) u128 128),Z4024,Z1251⟩⟩,⟨⟨Z262,(R u95 Z1638 95),Z3337,Z4130⟩,⟨Z632,(R u98 Z1932 98),Z3765,Z632⟩,⟨Z922,Z2256,(R Z3946 u32 32),Z922⟩,⟨Z1343,(R (R Z2642 u119 119) u123 123),Z4043,Z1343⟩⟩,⟨⟨Z384,(R u98 Z1735 98),Z3467,(R Z4156 u60 60)⟩,⟨Z719,Z2041,Z3854,Z719⟩,⟨Z1025,(R (R Z2302 u47 47) u61 61),(R Z3966 u32 32),Z1025⟩,⟨Z1430,(R (R Z2752 u119 119) u125 125),Z4062,Z1430⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1506,Z3004,Z4090⟩,⟨(R Z510 u66 66),Z1799,Z3595,(R Z510 u66 66)⟩,⟨Z813,Z2115,Z3915,Z813⟩,⟨(R (R Z1155 u31 31) u55 55),Z2370,(R Z4000 u48 48),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R Z191 u66 66),(R u127 (R u95 Z1588 95) 127),(R (R (R Z3225 u118 118) u125 125) u128 128),(R Z4113 u62 62)⟩,⟨Z597,Z1881,Z3719,Z597⟩,⟨(R u82 (R u65 Z862 65) 82),Z2198,Z3933,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1282,Z2525,Z4029,Z1282⟩⟩,⟨⟨Z300,(R u34 (R u1 Z1663 1) 34),Z3399,(R Z4135 u48 48)⟩,⟨Z654,(R u98 Z1944 98),Z3789,Z654⟩,⟨Z936,Z2262,(R Z3952 u48 48),Z936⟩,⟨(R (R Z1367 u31 31) u59 59),Z2681,(R Z4048 u60 60),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z404,(R u98 Z1740 98),Z3495,(R Z4161 u62 62)⟩,⟨(R (R Z748 u31 31) u47 47),Z2055,Z3895,(R (R Z748 u31 31) u47 47)⟩,⟨Z1039,(R (R Z2325 u111 111) u125 125),Z3970,Z1039⟩,⟨Z1437,(R (R Z2935 u59 59) u61 61),(R Z4066 u32 32),Z1437⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1529,Z3016,Z4098⟩,⟨Z518,(R u98 Z1829 98),Z3620,Z518⟩,⟨Z818,(R u98 Z2145 98),Z3919,Z818⟩,⟨Z1225,Z2376,(R Z4016 u62 62),Z1225⟩⟩,⟨⟨(R u65 Z226 65),(R u127 (R u95 Z1597 95) 127),Z3317,Z4118⟩,⟨Z617,Z1892,Z3735,Z617⟩,⟨(R u82 Z906 82),(R (R Z2222 u111 111) u123 123),(R Z3938 u60 60),(R u82 Z906 82)⟩,⟨(R u18 Z1299 18),(R u98 (R u82 Z2577 82) 98),Z4034,(R u18 Z1299 18)⟩⟩,⟨⟨Z317,(R u98 (R u65 Z1689 65) 98),Z3434,(R (R Z4140 u48 48) u62 62)⟩,⟨Z665,(R (R (R Z1979 u40 40) u47 47) u55 55),Z3830,Z665⟩,⟨(R u82 Z997 82),Z2268,Z3958,(R u82 Z997 82)⟩,⟨(R u95 Z1373 95),(R Z2696 u120 120),Z4052,(R u95 Z1373 95)⟩⟩,⟨⟨Z429,Z1751,Z3539,Z429⟩,⟨Z752,Z2065,Z3900,Z752⟩,⟨Z1070,Z2338,Z3975,Z1070⟩,⟨Z1441,(R (R Z2959 u123 123) u125 125),(R (R Z4070 u32 32) u48 48),Z1441⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
