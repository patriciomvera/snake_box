import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
private def s1240926 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 14564335817) (lf 62129856946281) (lf 105563317338136)) (node (lf 53328528777241) (lf 14832804051) (lf 113643749955258445950943320) (lf 53328528777241)) (node (lf 1378133375436881971) (lf 14832853203) (lf 3375389) (lf 1378133375436881971)) (node (lf 68723570860085) (lf 108203214782563297027211302) (lf 3490145) (lf 68723570860085))) (node (node (lf 1466523) (lf 7315529805) (lf 132506990543024) (lf 1835104)) (node (lf 1482925) (lf 103367511432038389123694614) (lf 1990891) (lf 1482925)) (node (lf 16443187381) (lf 68725718556701) (lf 3359031) (lf 16443187381)) (node (lf 139100905906333) (lf 13282196222757367775272) (lf 3359083) (lf 139100905906333))) (node (node (lf 118209782161559) (lf 15101206733) (lf 68727597867123) (lf 136351925076026)) (node (lf 15637881001) (lf 66526963769417) (lf 16980484285) (lf 15637881001)) (node (lf 35737953558553) (lf 778331) (lf 3195205) (lf 35737953558553)) (node (lf 106115288670369) (lf 59930565173323) (lf 3359091) (lf 106115288670369))) (node (node (lf 8117288054694580748428) (lf 1522266157846528083) (lf 1135041812513849524) (lf 136355146301546)) (node (lf 15906250925) (lf 136904298930329) (lf 8658034801) (lf 15906250925)) (node (lf 106115288703129) (lf 123709555343520) (lf 3408215) (lf 106115288703129)) (node (lf 1468229558448218118) (lf 68727060930605) (lf 3375485) (lf 1468229558448218118)))) (node (node (node (lf 5033385995) (lf 58829979623499) (lf 62129856716849) (lf 133051108442136)) (node (lf 106113677893785) (lf 14564368533) (lf 136905641238745) (lf 106113677893785)) (node (lf 133602945179827) (lf 990912328639266970) (lf 3440927) (lf 133602945179827)) (node (lf 68723570810909) (lf 127558852821190) (lf 3195235) (lf 68723570810909))) (node (node (lf 10537345173) (lf 13758980237) (lf 64329148424243) (lf 1982578)) (node (lf 12215189671) (lf 972895731106496662) (lf 1925307) (lf 12215189671)) (node (lf 1499191) (lf 123709890977949) (lf 3359035) (lf 1499191)) (node (lf 532543) (lf 132506789404841) (lf 3309933) (lf 532543))) (node (node (lf 7969822190145161560200) (lf 16174948553) (lf 68727329415221) (lf 126458467762266)) (node (lf 1342104577746755594) (lf 119311441764505) (lf 1056831) (lf 1342104577746755594)) (node (lf 66524816023605) (lf 53332555735073) (lf 3342661) (lf 66524816023605)) (node (lf 106115489988768) (lf 13355938164705535475786) (lf 3277173) (lf 106115489988768))) (node (node (lf 1288063580436119574) (lf 14430150867) (lf 8121147479) (lf 136355683172466)) (node (lf 62126769446953) (lf 9150562459341049888920) (lf 8657969217) (lf 62126769446953)) (node (lf 136902151184553) (lf 194621209362531) (lf 3539287) (lf 136902151184553)) (node (lf 15503909063) (lf 132507057873101) (lf 3473789) (lf 15503909063)))) (node (node (node (lf 1450121) (lf 1486246156249423882) (lf 111225898279995991999184944) (lf 126454307012636)) (node (lf 123708011454621) (lf 1761367) (lf 136905574121656) (lf 123708011454621)) (node (lf 4094074931) (lf 68725987057755) (lf 3195173) (lf 4094074931)) (node (lf 106115557187741) (lf 1908841) (lf 3359079) (lf 106115557187741))) (node (node (lf 1677910023) (lf 8707854109071898132620) (lf 13651122102529593851954) (lf 126456051843126)) (node (lf 3825606697) (lf 1777753) (lf 68727329366109) (lf 3825606697)) (node (lf 93696104730989123407855654) (lf 123709890928797) (lf 3522875) (lf 93696104730989123407855654)) (node (lf 1581121) (lf 136905372803241) (lf 3285391) (lf 1581121))) (node (node (lf 50031738724379) (lf 132506252353741) (lf 13724936103172250435636) (lf 138553095848026)) (node (lf 3288703019) (lf 136903762043081) (lf 909407) (lf 3288703019)) (node (lf 106115288719541) (lf 106390194929471084095471648) (lf 3162443) (lf 106115288719541)) (node (lf 1679561) (lf 15906726091) (lf 3408249) (lf 1679561))) (node (node (lf 1288081174635429910) (lf 16309215443) (lf 7986896951) (lf 1288081174635429910)) (node (lf 16174686381) (lf 51133398278171) (lf 3293443) (lf 16174686381)) (node (lf 33539064422427) (lf 16242262243) (lf 3473755) (lf 33539064422427)) (node (lf 5973286983) (lf 132507057627309) (lf 3408255) (lf 5973286983)))) (node (node (node (lf 1728661) (lf 128657491853515) (lf 132507057856721) (lf 1523770)) (node (lf 15101075617) (lf 103367511432038939215151174) (lf 2072819) (lf 15101075617)) (node (lf 12416622771) (lf 68725718605853) (lf 3211569) (lf 12416622771)) (node (lf 106115557073053) (lf 66527500754985) (lf 3539303) (lf 106115557073053))) (node (node (lf 5838659591) (lf 1712209) (lf 134706483716307) (lf 126456320278586)) (node (lf 12416524455) (lf 53332287348761) (lf 14020102025498824769596) (lf 12416524455)) (node (lf 101167352135830) (lf 9298154428528259072156) (lf 3440961) (lf 101167352135830)) (node (lf 96718788228421268288241696) (lf 1925227) (lf 3457393) (lf 96718788228421268288241696))) (node (node (lf 33537319477275) (lf 50033618231379) (lf 139104933028053) (lf 136354877866086)) (node (lf 7315365933) (lf 123709622493337) (lf 8658067577) (lf 7315365933)) (node (lf 106115288719513) (lf 123709890896033) (lf 3211601) (lf 106115288719513)) (node (lf 1630279) (lf 68727060930667) (lf 3506553) (lf 1630279))) (node (node (lf 6509830173) (lf 7852466261) (lf 2039929) (lf 6509830173)) (node (lf 1466419) (lf 12765570287955624935450) (lf 3482023) (lf 1466419)) (node (lf 11584834533905444192282) (lf 61029808365607) (lf 3375457) (lf 11584834533905444192282)) (node (lf 7047159881) (lf 7584211047) (lf 3539327) (lf 7047159881))))) (node (node (node (node (lf 2617434119) (lf 15638077641) (lf 62129856946257) (lf 119856968712216)) (node (lf 53330676293661) (lf 16443416787) (lf 113643749955258445950943288) (lf 53330676293661)) (node (lf 1378164161762459699) (lf 14832853195) (lf 3522845) (lf 1378164161762459699)) (node (lf 68723570860077) (lf 128108608643271) (lf 3514795) (lf 68723570860077))) (node (node (lf 1728667) (lf 7315496973) (lf 132506722107568) (lf 1884262)) (node (lf 12081004712) (lf 119311441748167) (lf 1990875) (lf 12081004712)) (node (lf 16443220149) (lf 123709890978005) (lf 3408183) (lf 16443220149)) (node (lf 9298023808194401697964) (lf 13282196226605859799080) (lf 3391851) (lf 9298023808194401697964))) (node (node (lf 14429905047) (lf 16174948557) (lf 66528306159701) (lf 138550948364346)) (node (lf 1400875) (lf 66526963769369) (lf 1139544861982818492) (lf 1400875)) (node (lf 66524816023607) (lf 778327) (lf 3227973) (lf 66524816023607)) (node (lf 869298094524989600) (lf 59930564976683) (lf 3391859) (lf 869298094524989600))) (node (node (lf 8117414157133615939732) (lf 1522279351986061395) (lf 1135043461982617780) (lf 133057014022256)) (node (lf 12684992653) (lf 136903761928345) (lf 8658034785) (lf 12684992653)) (node (lf 136902151184565) (lf 1859683) (lf 3424599) (lf 136902151184565)) (node (lf 14430052551) (lf 13429734148749316948012) (lf 3391869) (lf 14430052551)))) (node (node (node (lf 5033517067) (lf 58829040082955) (lf 62129722695761) (lf 136349643374616)) (node (lf 123705863938201) (lf 16443482325) (lf 136905641107641) (lf 123705863938201)) (node (lf 133603213631667) (lf 1810525) (lf 3490079) (lf 133603213631667)) (node (lf 68723570745373) (lf 127558852821158) (lf 3228003) (lf 68723570745373))) (node (node (lf 99516339658901) (lf 14832771277) (lf 65428660183123) (lf 2031736)) (node (lf 15436415143) (lf 118761685926038) (lf 1794235) (lf 15436415143)) (node (lf 34638441930803) (lf 139103053766869) (lf 3391803) (lf 34638441930803)) (node (lf 4228341815) (lf 136904835915977) (lf 3342701) (lf 4228341815))) (node (node (lf 1269787) (lf 16175079633) (lf 68727597867093) (lf 128657491050586)) (node (lf 12483657899) (lf 123709622509769) (lf 974959) (lf 12483657899)) (node (lf 35737953443865) (lf 53332287299617) (lf 3162439) (lf 35737953443865)) (node (lf 106115221553312) (lf 13355938164705535475754) (lf 3309941) (lf 106115221553312))) (node (node (lf 10551960982613844508694) (lf 133605361361107) (lf 8121147447) (lf 138554706460786)) (node (lf 1369129474381414440) (lf 9150593986187708924056) (lf 8657838145) (lf 1369129474381414440)) (node (lf 136902151184537) (lf 133606435250403) (lf 3359067) (lf 136902151184537)) (node (lf 126458200129735) (lf 132507057873069) (lf 3539325) (lf 126458200129735)))) (node (node (node (lf 1712265) (lf 14698520779) (lf 111225898279995991998988336) (lf 133051376877596)) (node (lf 12953329817) (lf 48934106587207) (lf 136905573990584) (lf 12953329817)) (node (lf 3557187605) (lf 53332555816989) (lf 3309861) (lf 3557187605)) (node (lf 139101174472891) (lf 66528037642343) (lf 3408231) (lf 139101174472891))) (node (node (lf 3691192343) (lf 14027415751) (lf 16443662563) (lf 133053121708086)) (node (lf 7046832169) (lf 53332287348821) (lf 68727329366077) (lf 7046832169)) (node (lf 93696104730989123407855638) (lf 139103322218701) (lf 3350935) (lf 93696104730989123407855638)) (node (lf 35738222010401) (lf 1080992019110232232) (lf 3375473) (lf 35738222010401))) (node (node (lf 3959644171) (lf 15101206733) (lf 139104933028083) (lf 128658296356966)) (node (lf 3020251149) (lf 119311441666201) (lf 909375) (lf 3020251149)) (node (lf 101717107974297) (lf 106390194929471083827036192) (lf 3195211) (lf 101717107974297)) (node (lf 1745097) (lf 15772442827) (lf 3424633) (lf 1745097))) (node (node (lf 1318945) (lf 1744981) (lf 7986798679) (lf 1318945)) (node (lf 12953460905) (lf 50033349713947) (lf 3326211) (lf 12953460905)) (node (lf 32439015923739) (lf 1892455) (lf 3490139) (lf 32439015923739)) (node (lf 7047028807) (lf 1135039063399415980) (lf 3441023) (lf 7047028807)))) (node (node (node (lf 1269911) (lf 1679437) (lf 132507057856689) (lf 1572928)) (node (lf 160532187676712) (lf 103366625961301253300994070) (lf 2072811) (lf 160532187676712)) (node (lf 12685058227) (lf 68725987057749) (lf 3162419) (lf 12685058227)) (node (lf 139101174472877) (lf 66528037642313) (lf 3178857) (lf 139101174472877))) (node (node (lf 5838921751) (lf 62128917192781) (lf 16309313715) (lf 128655343566906)) (node (lf 15637749927) (lf 66526426882121) (lf 14020102025498287898684) (lf 15637749927)) (node (lf 101167352037526) (lf 6510338139) (lf 3522881) (lf 101167352037526)) (node (lf 96718788228421268288176160) (lf 61030211084387) (lf 3482023) (lf 96718788228421268288176160))) (node (node (lf 85837127663781805736280084) (lf 63227757764691) (lf 139104933028021) (lf 138553901154406)) (node (lf 7315234829) (lf 136903762026649) (lf 8658067569) (lf 7315234829)) (node (lf 136902151184567) (lf 123709823844560) (lf 3162451) (lf 136902151184567)) (node (lf 56630687899719) (lf 62129722712109) (lf 3539321) (lf 56630687899719))) (node (node (lf 4362346521) (lf 5973385237) (lf 66528440393833) (lf 4362346521)) (node (lf 32439284441139) (lf 12765561280206010400794) (lf 3514795) (lf 32439284441139)) (node (lf 846779546229620890) (lf 108203214782563847118798918) (lf 3408225) (lf 846779546229620890)) (node (lf 14027399367) (lf 7449960551) (lf 1245208) (lf 14027399367))))) (node (node (node (node (lf 4764917767) (lf 15638143177) (lf 62129856946225) (lf 126454038577176)) (node (lf 53330676293657) (lf 14832836821) (lf 113643749955258445950812216) (lf 53330676293657)) (node (lf 102816619602099) (lf 14698569931) (lf 3359007) (lf 102816619602099)) (node (lf 68723570860061) (lf 128108608643239) (lf 3539297) (lf 68723570860061))) (node (node (lf 1728691) (lf 14832738507) (lf 1990771) (lf 1917034)) (node (lf 1368103) (lf 119311441649815) (lf 1990843) (lf 1368103)) (node (lf 16443154581) (lf 123709890977997) (lf 3424567) (lf 16443154581)) (node (lf 9298010295745849426076) (lf 136905372803303) (lf 3457387) (lf 9298010295745849426076))) (node (node (lf 119307817394327) (lf 1712333) (lf 66528306159669) (lf 136352327729216)) (node (lf 58827831877675) (lf 123709622509781) (lf 1056887) (lf 58827831877675)) (node (lf 66524279136281) (lf 53332555800657) (lf 3260741) (lf 66524279136281)) (node (lf 106115490054320) (lf 61030076801099) (lf 3424627) (lf 106115490054320))) (node (node (lf 8117414155484147122316) (lf 120410953392339) (lf 8121147507) (lf 136355548954736)) (node (lf 15906349229) (lf 9150593986187843240136) (lf 8658034753) (lf 15906349229)) (node (lf 136901614280857) (lf 63229100089443) (lf 3473751) (lf 136901614280857)) (node (lf 15503794375) (lf 13429788193594314162220) (lf 3416479) (lf 15503794375)))) (node (node (node (lf 11611119757) (lf 58829979607051) (lf 62129722695729) (lf 138548666662936)) (node (lf 12953329821) (lf 16443416725) (lf 136904835801273) (lf 12953329821)) (node (lf 16308953267) (lf 53332555817045) (lf 3522847) (lf 16308953267)) (node (lf 106115557187765) (lf 127558852591782) (lf 3309923) (lf 106115557187765))) (node (node (lf 117108525703317) (lf 15906513101) (lf 13651122103080490647634) (lf 2064508)) (node (lf 3825541159) (lf 118761685827734) (lf 1135040162709586106) (lf 3825541159)) (node (lf 31339772796951) (lf 139103053766861) (lf 3473723) (lf 31339772796951)) (node (lf 516155) (lf 136904835915945) (lf 3162479) (lf 516155))) (node (node (lf 3959660571) (lf 1843409) (lf 68727597867061) (lf 133055537627226)) (node (lf 15704883371) (lf 136904298930391) (lf 974943) (lf 15704883371)) (node (lf 66524816023593) (lf 106390194929471084095537232) (lf 3211591) (lf 66524816023593)) (node (lf 630857) (lf 13355938164705535279146) (lf 3252619) (lf 630857))) (node (node (lf 1288081174635479066) (lf 133605361377491) (lf 7986896999) (lf 138555109113976)) (node (lf 12953460909) (lf 1794139) (lf 3162371) (lf 12953460909)) (node (lf 9150418326558640242840) (lf 15705358563) (lf 3391835) (lf 9150418326558640242840)) (node (lf 1646665) (lf 139104396091597) (lf 3359103) (lf 1646665)))) (node (node (node (lf 1450145) (lf 15772262603) (lf 111225898279995991730552880) (lf 136349911810076)) (node (lf 15100813465) (lf 48934106488855) (lf 136904768684216) (lf 15100813465)) (node (lf 7852171315) (lf 68725718605909) (lf 3326245) (lf 7852171315)) (node (lf 106115557138589) (lf 62129454243913) (lf 3424615) (lf 106115557138589))) (node (node (lf 5838675991) (lf 1663175) (lf 16443662547) (lf 136351656640566)) (node (lf 7046897705) (lf 53332287348809) (lf 14020102025498824900700) (lf 7046897705)) (node (lf 93696104730989123407757334) (lf 123709890863261) (lf 3375425) (lf 93696104730989123407757334)) (node (lf 35738221944865) (lf 1117020816129196200) (lf 3408241) (lf 35738221944865))) (node (node (lf 6107389979) (lf 132506252353737) (lf 136905641320661) (lf 131956831289446)) (node (lf 7315234859) (lf 136903762043033) (lf 778303) (lf 7315234859)) (node (lf 136901614297269) (lf 106390194929469984315408416) (lf 3244363) (lf 136901614297269)) (node (lf 1745101) (lf 1062978719843958954) (lf 3449251) (lf 1745101))) (node (node (lf 2214830105) (lf 5973385299) (lf 7986798647) (lf 2214830105)) (node (lf 132504104607913) (lf 12765570287955625001034) (lf 3350935) (lf 132504104607913)) (node (lf 11584834534455804051482) (lf 61029942616163) (lf 3539291) (lf 11584834534455804051482)) (node (lf 5973352521) (lf 1135037413930401964) (lf 3473791) (lf 5973352521)))) (node (node (node (lf 1466519) (lf 5436448843) (lf 132506990739664) (lf 1753174)) (node (lf 1417385) (lf 103367511432038939215151126) (lf 2072795) (lf 1417385)) (node (lf 16443154611) (lf 68725987057741) (lf 3309875) (lf 16443154611)) (node (lf 139101174472861) (lf 66528037642281) (lf 3211625) (lf 139101174472861))) (node (node (lf 47832446984199) (lf 62128917192777) (lf 1099011914909499570) (lf 131953878499386)) (node (lf 12416589993) (lf 48934106505241) (lf 14020088509751603462204) (lf 12416589993)) (node (lf 100617260679318) (lf 6510338135) (lf 3547567) (lf 100617260679318)) (node (lf 96718788228421268019740704) (lf 61030211084363) (lf 3506545) (lf 96718788228421268019740704))) (node (node (lf 85837127663781805736280076) (lf 63228026200147) (lf 136905641074869) (lf 131957099724906)) (node (lf 11879686315) (lf 136904298930377) (lf 8658067553) (lf 11879686315)) (node (lf 136901614297257) (lf 123709823844512) (lf 3293523) (lf 136901614297257)) (node (lf 56630687883271) (lf 68726792478765) (lf 3187075) (lf 56630687883271))) (node (node (lf 6509830169) (lf 7852433429) (lf 66528440393785) (lf 6509830169)) (node (lf 63225878454323) (lf 12765570287405265141786) (lf 3547567) (lf 63225878454323)) (node (lf 1548349) (lf 108203214782563847118798886) (lf 3440993) (lf 1548349)) (node (lf 14564270279) (lf 1648379043718709350) (lf 100065759117336) (lf 14564270279))))) (node (node (node (node (lf 4765048839) (lf 1663051) (lf 62129856913489) (lf 128653061865496)) (node (lf 10805813401) (lf 16443449557) (lf 113643749955258445145505848) (lf 10805813401)) (node (lf 12282405043) (lf 14698504347) (lf 3408159) (lf 12282405043)) (node (lf 68723839311901) (lf 128108608413863) (lf 3162467) (lf 68723839311901))) (node (node (lf 945853788618670228) (lf 15906480331) (lf 64329148555315) (lf 1966192)) (node (lf 127005875314855) (lf 118761685926086) (lf 1925339) (lf 127005875314855)) (node (lf 9002857885867424759956) (lf 139103322218715) (lf 3522871) (lf 9002857885867424759956)) (node (lf 4362592315) (lf 132506789404873) (lf 3178861) (lf 4362592315))) (node (node (lf 7969822186296669536392) (lf 15101206729) (lf 68727329415253) (lf 119861129461846)) (node (lf 58827831861259) (lf 136903762043093) (lf 1056863) (lf 58827831861259)) (node (lf 35737953542169) (lf 53332555800609) (lf 3293509) (lf 35737953542169)) (node (lf 106115490054304) (lf 61030076604459) (lf 3506547) (lf 106115490054304))) (node (node (lf 2214813719) (lf 133605092925651) (lf 8121147495) (lf 138554572243056)) (node (lf 1450033) (lf 8265118743802991411352) (lf 8657969249) (lf 1450033)) (node (lf 106115288604825) (lf 194620672491619) (lf 3490135) (lf 106115288604825)) (node (lf 127008023060679) (lf 139104396091627) (lf 3441021) (lf 127008023060679)))) (node (node (node (lf 1319053) (lf 1486237360156401674) (lf 111225898279995991999184976) (lf 1277980)) (node (lf 15100813469) (lf 9003002018649834406036) (lf 136905574121688) (lf 15100813469)) (node (lf 1482805) (lf 53332555817037) (lf 3178789) (lf 1482805)) (node (lf 106115557187757) (lf 127008761233574) (lf 3342691) (lf 106115557187757))) (node (node (lf 1237015) (lf 15906611405) (lf 13651122103080490647602) (lf 102266795671606)) (node (lf 7046766631) (lf 118211594469526) (lf 2072701) (lf 7046766631)) (node (lf 30239992635415) (lf 139103322218709) (lf 3506491) (lf 30239992635415)) (node (lf 516151) (lf 136905372803273) (lf 3211631) (lf 516151))) (node (node (lf 6107144219) (lf 1974481) (lf 13724918087124272185396) (lf 136354072559706)) (node (lf 1417261) (lf 123709622509721) (lf 974911) (lf 1417261)) (node (lf 66524816023577) (lf 106390194929471084095537184) (lf 3342663) (lf 66524816023577)) (node (lf 178126521466952) (lf 13355938164155175485482) (lf 3375481) (lf 178126521466952))) (node (node (lf 1288081174635479062) (lf 14698602707) (lf 7986896983) (lf 1288081174635479062)) (node (lf 132504104607917) (lf 51133398278219) (lf 3187075) (lf 132504104607917)) (node (lf 33539064487963) (lf 16242229475) (lf 3440987) (lf 33539064487963)) (node (lf 5436416071) (lf 139104396091565) (lf 3383707) (lf 5436416071)))) (node (node (node (lf 1466517) (lf 15772377291) (lf 111225898279994892218925104) (lf 1490998)) (node (lf 123708011454617) (lf 65426781003799) (lf 1121530463204868280) (lf 123708011454617)) (node (lf 7852236853) (lf 51133398229021) (lf 3162411) (lf 7852236853)) (node (lf 139101174472885) (lf 66527500755017) (lf 3457383) (lf 139101174472885))) (node (node (lf 47832447000599) (lf 13960298694) (lf 16443662515) (lf 138550679928886)) (node (lf 11879653543) (lf 66526963769431) (lf 14020102025498824900668) (lf 11879653543)) (node (lf 101167352135846) (lf 139103322218653) (lf 3408193) (lf 101167352135846)) (node (lf 96718788228421268288241712) (lf 1117024664621220008) (lf 3441009) (lf 96718788228421268288241712))) (node (node (lf 14698127515) (lf 1728595) (lf 136905641320629) (lf 133056342933606)) (node (lf 4094042157) (lf 136904298930389) (lf 14093888997944969642046) (lf 4094042157)) (node (lf 106115288719529) (lf 123709890961569) (lf 3342667) (lf 106115288719529)) (node (lf 14228750536) (lf 1941613) (lf 3473785) (lf 14228750536))) (node (node (lf 4362346525) (lf 5704933397) (lf 7986667575) (lf 4362346525)) (node (lf 16174817457) (lf 12765570287955625000986) (lf 3449251) (lf 16174817457)) (node (lf 11584834534455803985946) (lf 61029808365639) (lf 3318163) (lf 11584834534455803985946)) (node (lf 7047094345) (lf 7584211051) (lf 3506559) (lf 7047094345)))) (node (node (node (lf 1728663) (lf 7315497035) (lf 132506990739632) (lf 1785946)) (node (lf 1482921) (lf 103367511432038939215052822) (lf 2072763) (lf 1482921)) (node (lf 12685090997) (lf 68725987057693) (lf 3326259) (lf 12685090997)) (node (lf 139100905971869) (lf 13282160193960348811304) (lf 3309929) (lf 139100905971869))) (node (node (lf 14429659287) (lf 1513271052884082760) (lf 2007157) (lf 133053390143546)) (node (lf 15637815465) (lf 66526426882073) (lf 16980549869) (lf 15637815465)) (node (lf 1515577) (lf 794719) (lf 3178821) (lf 1515577)) (node (lf 106115557105825) (lf 61030211084331) (lf 3539313) (lf 106115557105825))) (node (node (lf 6936696433977169445004) (lf 63228026216531) (lf 1117027414004367540) (lf 133056611369066)) (node (lf 12685025453) (lf 123709622395033) (lf 8658067521) (lf 12685025453)) (node (lf 136901614297241) (lf 123709823778976) (lf 3359063) (lf 136901614297241)) (node (lf 1468220762355195910) (lf 68727060930637) (lf 3219847) (lf 1468220762355195910))) (node (node (lf 6510092321) (lf 14564368595) (lf 66528306077785) (lf 6510092321)) (node (lf 63225878470707) (lf 121510733439179) (lf 3383707) (lf 63225878470707)) (node (lf 68723839311931) (lf 108203214782563847118569510) (lf 3473761) (lf 68723839311931)) (node (lf 15638012103) (lf 1974385) (lf 102264782405656) (lf 15638012103))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdea337c20103ad 0xfe4313467188ce 0x17bc2c846738c46 0x19de2f785048ceb) (w 0x14ea33cc03f0555 0x17542e9453b89fa 0x16da29cc5390cf7 0x176a2dbc5d30baa)) (q (w 0x19f6286848509fa 0xaba1b5c36b0711 0xb4c0eb467f84e2 0x1bc33b85ce8d03) (w 0x1a162ea857c8d07 0x1202343c3530ba6 0x135a344c39308ce 0x173a345c4ff0bda))) (q (q (w 0x174c242468d8bde 0x17bc2f645d389ee 0x1a4626b85790d1f 0xdec33ac6750b9d) (w 0x119c1fc83930d12 0x14a62f785288d27 0x175c1c084f90b2d 0x4e405c80aa8baf)) (q (w 0x1a3c2e74695827a 0x148234bc4d70d1f 0x4fc09c45218d1a 0x1a6605d83b68d1b) (w 0x143234dc5ef0b65 0x17dc26b469d89fa 0x135c27e85f88d3f 0x154036450d8a1a)))) (q (q (q (w 0x18ac234861c8d43 0x119c235863088d3 0x18d423a86588c63 0x69c30c46318c62) (w 0x146e2ee851a8d47 0x1a9604d81030a1e 0xe1e0ff83870769 0x118a353c17f036d)) (q (w 0x8b420f46a98242 0x1a6c2c846ab8846 0x121c2db84108b23 0xfec26c83d90726) (w 0x90c0eb45b788ce 0x14a429a41fb83f6 0x1ab61f3841c8d37 0x712357c1610145))) (q (q (w 0x13fc2f046b182d6 0x1ace0d381ba89ff 0x72a35ac5830b01 0x13dc29246b781ea) (w 0x141627f850489ef 0x14962f185e50a6d 0x17bc2b546b98376 0x14be27d852e8ad7)) (q (w 0x141c295c5e50a55 0x14be29785728d77 0x152235ec56b0bc1 0x1afe28a81cf09ea) (w 0xccc197824703ad 0x8da360c35d06c2 0x17cc26b46c383d2 0xccc19781d68be7))))) (q (q (q (q (w 0x1b1e0b386ae8d8b 0x75a164c2c90d01 0x14e424246818482 0x19f633e80688d93) (w 0x1424365c5d50ac5 0x157a367c29f0d9b 0x13dc284455f8bde 0x1b462dd85f489ef)) (q (w 0x15e2196c32d03ad 0x17942f146d38abe 0x13ee27d850a8dab 0x73a285c0bb0145) (w 0x13d428a46d78a7e 0x115c28544f58136 0xaaa285c493092a 0xfb420e451584de))) (q (q (w 0x5d429585228db3 0x1b6e2f2856c8a47 0x13dc03446dd8ac2 0x1b7e34e806889ef) (w 0x125409180bf0145 0x1872370c0df0926 0x8940eb46e38686 0x1ba372c35f046e)) (q (w 0x1b92367c61d0d9e 0x6b430c46e58482 0xd0c1a086468dcf 0x183c0c3862c8c8f) (w 0x1bae0d4861a8dd3 0x1072327c3410c9d 0x9a415546ed87e2 0x107c10183b484d3)))) (q (q (q (w 0x160c2fb46ef8842 0x1436286806e8bef 0x1bc610082050845 0x189227cc4f90b71) (w 0x18aa2dcc62707ee 0x1682379c61d056e 0x2840b645a18bde 0x17542e2416d813a)) (q (w 0x1bd62f785c08b8b 0x188237bc5250371 0x13fc2e0433f867e 0x17062ee84ec89ff) (w 0x1be604d80010a1e 0x173a2e1c5e50b85 0x13b400046fb8dea 0x174c2f344ed89de))) (q (q (w 0x16d636a85b489df 0x182a2e9c69b0375 0x71234dc1410286 0x186a37ec0f5034a) (w 0x14c237fc6170286 0x61425c44fd89fa 0x1c0629485e08a63 0xcb2381c393090d)) (q (w 0x13dc099432b8656 0x1692196c1450066 0x14b629685a58b76 0xf2a2d1c5e50b45) (w 0x1072296c1770a5a 0x17742ad45bb87ae 0x1542382c53f0ab7 0x83c29f85518bba)))))) (q (q (q (q (q (w 0x92c1ad4707839e 0x133426387028e13 0x4d605281348e07 0x1912385c0f90271) (w 0xb140eb4645828a 0x1c3615782ab03c6 0x1a022cac5d50b29 0xc940eb45d5848e)) (q (w 0x1c3e14281d68d03 0xed2388c1e3046d 0x1c4e20e8421017e 0x1c5616282cb03ad) (w 0x121238bc2dd03ad 0x1c5415446fb8df6 0x1182154c22505fe 0x48624784950242))) (q (q (w 0x14b626a84d10a59 0xeca38cc01f054d 0x1c6e24784930182 0x8da38ec0a90715) (w 0x170429f471f8496 0x75a29fc1cf0002 0x8ac1ae425584aa 0x1afc04d45c186c2)) (q (w 0x16f62c185bc8d7f 0x124a390c217046d 0xa72391c48f0182 0x36c35f47258d9a) (w 0x5240a6827d0446 0x16c02e84b90976 0x14d428085e10372 0xd0c01a806a81b7)))) (q (q (q (w 0x5362f285068293 0xd7a111c6bb00d9 0x140604c827d84a6 0x110426b868f0909) (w 0x1a441a7468f88ca 0x1c9e36d85f08d23 0x137418884d705ea 0x13c06d47298676)) (q (w 0x1de2728077030e 0x1340a486bb02ed 0x137c0c381b881b7 0x139436481b88e57) (w 0x1cb611783f48d93 0xf22397c0f5083d 0x1aa1fbc3f707b2 0x71a398c055035a))) (q (q (w 0x5342b640898112 0x15417c8731029b 0xb7c16c81d68adb 0x39c1c884228e67) (w 0x1cd60a781bd090e 0x95238bc2d70e2d 0x384396425584a2 0x1aa39bc423083a)) (q (w 0x10f239cc1ad009a 0xaba39dc48f0706 0xc4417c473d83d2 0x10b42c185c68e7f) (w 0x14cc2ab45c78ae6 0x1d06000821109e6 0x12ea2c0c5bd0b01 0x103a2dec351036a))))) (q (q (q (q (w 0xd3a3a1c395047a 0x1ba2b1c5630d0a 0x17ea342c29d0d9a 0x17dc2b346cd80fa) (w 0xd3a2fbc29f09ae 0x178c03c85e50af6 0x1d1e2f884d68e8b 0x17c23a4c3110d21)) (q (w 0x73a2f1c5e30bca 0x6bc30b45498a92 0x17c602182aa8bcb 0x165e26b86d10b2d) (w 0x189c33983930ce2 0x149629284ba8da3 0xdea3a5c01d0e19 0x159a2c8c40f0b22))) (q (q (w 0x178c25d45678b06 0x6bc2fb45e389ae 0x13f42fc45f78076 0x1b1e36381ca8e9b) (w 0x183a293c53d0a4d 0x1fc30d474f830a 0x1d4e0bf861a8ea3 0xd323aac18502e9)) (q (w 0x72a3abc40f0b02 0x7a41534759827e 0x7ae0f582368eb7 0x18723aec2cd06b5) (w 0x1a5c344475f8556 0x6bc08586168d2f 0x18c30747618dce 0x1cc0be804b00b2)))) (q (q (q (w 0x1d9608586a28ec7 0xd6a3b3c03b00d5 0x1c6a3b4c22f045a 0x1dae0eb87170506) (w 0x121c0a780950bf5 0x19c23b6c61b0b9e 0x3dc363476f8726 0x1fc03e861b0bf6)) (q (w 0x1b2c14e46c780e6 0xe2c05c84948ee3 0x29c1c54773875a 0x150c0e74775875a) (w 0x103c2da84b48a87 0xe2434c838e8b6b 0x1dde1d2848e8d33 0x1bfc0a280970bf5))) (q (q (w 0xfc36647798c2e 0x122e24581388ef7 0x5ac04486e10395 0x1fc2fd860f0c36) (w 0xac4039807d00f2 0x17bc2bc834d06a2 0x17b618884d70bda 0x136c2f7c4990c59)) (q (w 0x1df621f84b48dc3 0xbe23bfc0350bf5 0x1b4c1a6478180aa 0x91411b46d3853e) (w 0xabc02082ea8f07 0x151c0e74785854e 0x1e1e0a785fa8a8f 0xe8a3c4c07d0d21))))))) (q (q (q (q (q (q (w 0xe8e1bd8381015e 0xaac3c5c03f0bf5 0x73a3c6c2b10586 0x3dc30d47058e0a) (w 0x160c2b9478f80fe 0x160e3b285e48ae7 0x1a5a3a6c74d09ad 0x1b4234bc6270ce6)) (q (w 0x1a5a368c62308ce 0xd6a34bc62308ce 0xd0430f4765849a 0x1e4e04b86ea8f23) (w 0xd3c39f87630971 0xc442be856f0bce 0x1d363a681748ec7 0x188c31386730edd))) (q (q (w 0x121c29c81b88edf 0x1d2e0ea874a8f2b 0x28a3cbc03b0c2d 0x274377479981de) (w 0xbda377c6c70f1e 0x1d92393c4d70e4e 0x12023cdc2870516 0xe9420e479d8722)) (q (w 0x185c0ad86ea8f3f 0x1d40a447a1835e 0x1a2627086888f47 0x1cfa398c3410e61) (w 0x69c353473f8676 0x1a4e2708692834f 0xcb2353c1af0ecd 0x6b406d432d835e)))) (q (q (q (w 0x1d2619d874881b7 0x1d5a19ec33d0da5 0xfe42c846d389ce 0x17de23b85f68b23) (w 0x1b3a372c1d10dc9 0xcec3b146cf8dc6 0x1de0d480768677 0x20d4c4f10001)) (q (w 0x143c04d400189e6 0x13ce288809a89e3 0x73a04dc5130135 0x15140e7450f8a82) (w 0x14462d783fc839f 0x135a1fec5ad07f9 0x17d426b45138bf2 0x140e29e850289af))) (q (q (w 0x152a29ec5dd0b0d 0x177428b45418bba 0xff62ee83fc8a2f 0x154a2a2c5df0b11) (w 0x177c279454b8bbe 0x143e2ef850e89e7 0x150a2a9c5cd0b15 0x16c40e745438b9a)) (q (w 0x15762bb855c839f 0x151a0d4c5770351 0x14cc28f45478aee 0x629980008a3f) (w 0x69a1c3c0bb070d 0xd0c35341a789be 0x15b61a0856c8a67 0x36a196c46b0659))))) (q (q (q (q (w 0x13743a440db80ea 0xd0e1a185f688d7 0x8da19dc4dd0675 0x115c051457783b2) (w 0xafc3c985fa8b0f 0x103c1ec85ee8b13 0x128431283fb0726 0x189c3b5862b0b17)) (q (w 0x6143b0874c8b5b 0xfec198860f00a2 0x11cc07c84a10c4a 0x183c02881488b5f) (w 0x1cc3b685fb0122 0xd6c1af82b105b2 0x11cc2c583930472 0x2741da84228b63))) (q (q (w 0x1c4c2e6c3f501c2 0x16c4313824b0bbb 0x1a7c34584f909f6 0x18ac2d7876109ae) (w 0x189430f81d707f6 0x191c30c862d0942 0x16be311861d08e6 0x186c2d8c15b0c2d)) (q (w 0x160c2fac1ab0bbf 0x17de02887548b07 0x92c1ad83310c1e 0x124c2c187470a56) (w 0x11cc2d782d70e36 0x188c1fd861d0c8e 0x1284312861f03ae 0x1d2c30c862d01f2)))) (q (q (q (w 0x129424c843d03ae 0x4ca2c1c4a106da 0xdc02881850a46 0xaac198861d0c1e) (w 0x17ec00b801d051e 0x56c0b5813f0c2e 0x18ac30d82d70926 0x131426484d909be)) (q (w 0x3e431686190b06 0xdb421e8499094a 0x5e250861f03ae 0x5a147c4a50dcd) (w 0x16b200bc1d70f36 0xfec26b84f90496 0x187423984a10c4a 0x8e431181d704ce))) (q (q (w 0x160e26c85ee8a47 0x160c31587090ed5 0xa041ad828f0a46 0x5c133864704fe) (w 0x52200bc4a303ae 0x1cc04585fb00aa 0x9442c586268a47 0xcd41af858b8472)) (q (w 0x13e429585f70c1e 0x18941fd84d70e8e 0x3e41a084670942 0x17dc047860e8b5b) (w 0xd042d7c7470a56 0x3e431686190b5a 0xdb421e8499094a 0x189430f801707f6)))))) (q (q (q (q (q (w 0x188c233828f0942 0xbdc028860e8b5b 0x1a822fcc30b066a 0x53c39546a780e6) (w 0x17e4353835e8e93 0x13e427d85730b16 0x18941fd84d70d3e 0x95c31584670942)) (q (w 0x16b425286190682 0x187c00b86230c56 0x174c30d458b851e 0x39c0e085f7030a) (w 0x8bc19a84210c1e 0x124c039825106b6 0x9f22d6c5c10e36 0x17dc30783350a46))) (q (q (w 0x1a7c3a384fb0a56 0x1874323847307f6 0x18b430c85ad059a 0x10f424c84a501f2) (w 0x187c00b836d0c46 0x162c14784a10c4a 0xbec1e184ba84fb 0x14a42b586d502ee)) (q (w 0x186c0dd85350a6e 0x39c0e0818500a2 0x18b425284210c32 0x8bc19a86c50c1e) (w 0x1cc128835b0616 0x5c2e0871b0926 0xbee12b84a10c4a 0xa7401b86950c2d)))) (q (q (q (w 0x7c012869f0ace 0x187432385fb08e6 0xbec15882cd05c2 0xfec2c5827d04ae) (w 0x1284312861f0c46 0x8bc210427d851e 0x1704249835b0382 0x46c0d242fb84a2)) (q (w 0x108424680ef038e 0xd5c11783350e6e 0x1aec0a441a584a2 0x24430780510bee) (w 0x17ec0d2835f00e6 0xbec16682e10c3a 0x189c315861b04a2 0x186426d84d909be))) (q (q (w 0x126425280f90c5a 0xbec30d41a5887a 0xd6c362862d09be 0x160c315871b04a2) (w 0x1e8a17dc01704fa 0x183c2ba80510d3a 0x186c28083350bf2 0x1294316861909be)) (q (w 0xb8430e85fb0932 0x160c31582fb059a 0x9f426381a504ae 0x187c00b836d051e) (w 0x9041ad41a58942 0x2c40fa86be84fb 0x120c240827b01a6 0x1740bb840f0822))))) (q (q (q (q (w 0x13f427c867b00b6 0x17ac2f485e70a06 0x1441c983d90972 0x1cdc3078627030a) (w 0xfec18583350456 0x18b423386250436 0x27c08783b504fa 0x129414784630c32)) (q (w 0x188c2e080730932 0x10fc250801703aa 0xd0434b405d8c56 0x186a058c2b10c3e) (w 0xe6435f40d3838e 0x60c18a827b872e 0x173c25b84b50902 0x119c3a3868b0daa))) (q (q (w 0x2c438983d70682 0x186408786e70482 0x1264252862d08c6 0xfec315805d0562) (w 0x5c10d81d50c46 0x10fc25086250c3e 0x157428e405d834a 0x11cc13b810304c6)) (q (w 0x15ac34585f908ea 0x16c2fb83410226 0x17ac2f0850309fa 0x183c02881850972) (w 0x1cc30f830b066a 0x10942e0828f04fa 0x189400b862307f6 0x114c316843f0942)))) (q (q (q (w 0x129430c81a500ba 0xcd43a784b880b7 0xc6429840b18616 0x9041af85230c1e) (w 0x1a7c2f084fb0162 0x191c23986e70d16 0x186402d82cd0c3a 0x174229862d094a)) (q (w 0x187c00b862307f6 0x69421f84a10c4a 0x7e00f869480b7 0xf3202ec53b0375) (w 0xd414e411382e2 0x186c199850082e3 0x18ac26c84e50c5a 0xbc3af4277802e))) (q (q (w 0x132426387390292 0xbe41e184bc84fb 0x14ac36d86d502ee 0x25c13e85fa85f7) (w 0x1cda13ec5c100e6 0xbec283827d0912 0xcd43078051030a 0x131c21f86250616)) (q (w 0x94426f861b0992 0x186431684db0c4e 0x61417d850684fb 0x183c02a81490632) (w 0x1cc04b80910bf6 0x9f43ae835f0c3a 0x186c12884a50c32 0x18b426d84df0c4e)))))))) (q (q (q (q (q (q (q (w 0x1284312827708a6 0x1324263843f002e 0x9de07a80a2802f 0x69402d8435002d) (w 0x189a00bc4a30c3e 0x7aa02dc2510dc2 0x13c29941a58426 0xfb438942518c1e)) (q (w 0xc5610c823684fb 0xfd21abc75b0c39 0xe6620e842301c2 0x16e41fb85a509ad) (w 0x191a1e6c6250c4e 0x1b8a135c26b04ce 0xe40004435858a 0x1d6a231c06f08a7))) (q (q (w 0x1af417c44bd858a 0x61418c80510976 0xc6401a856c8a03 0x24404b860f0bf6) (w 0x11543bb450380e6 0x1cec12682368a63 0x1d1c2fb846901f2 0x17ac36a84fd051e)) (q (w 0x189c2dc83d90976 0x1894103875b030a 0x17841de84ba8a67 0x5d429585290e8e) (w 0xa3c1c1843d01f2 0x1c7c298839908d2 0x189410385330496 0xa043ad828b0616)))) (q (q (q (w 0x183c028862d030a 0x1acc30d45338662 0x1084039850301ce 0x189c29d824b06c2) (w 0xbe41eb83d90aea 0x14430e85330a02 0xa04307875b030a 0x18b4312830b0662)) (q (w 0x157628284ba8a67 0x61418c80510292 0x24404b860f0bf6 0x14cc3b2458380e6) (w 0x162e126835e8a67 0x186c0bf814f0371 0x14d42c580730b06 0x16e41ec828f0d16))) (q (q (w 0x18b425086250c4e 0x187c25286190932 0x1de22d6c62b0946 0x121c1c2813f026e) (w 0x1a2c07c85cf087a 0x186424c862d0b5e 0xe44251861f094a 0x140c1de8582870b)) (q (w 0x5fc0a787948b07 0xe441c285830c36 0xd7c1cc8073051e 0x18ac23485ad0496) (w 0x1c5c143861d0bf6 0xb14142827f05b2 0x128431285330562 0x126431681d7002e))))) (q (q (q (q (w 0x128c30f84a50c32 0x9ac25e8646870b 0x75c00b84a3070a 0x1ba423485e284d7) (w 0xc2c11283350d86 0x6ea1c2c241095e 0xd8c1fb44bd8a4a 0x94c047835e8a4b)) (q (w 0x5f425d4533866a 0x14962d285248b07 0x141625d850500d9 0x1b0a2d2c5330c1d) (w 0x3dc21045ad840e 0xbec08a81028b5f 0x6a40bf81750a3a 0xe417982ef0c32))) (q (q (w 0x159c14f8299094a 0x1d1c34f83430a56 0x5da081c20d084a 0x186402a817f0446) (w 0x76408183c7094a 0x40e30e8207046e 0xe440de8539090d 0x88e210841d01ce)) (q (w 0x1b0a1a1c0f70845 0x5843cc4539844e 0x5860e381c902ce 0xbf20b3c25304d5) (w 0x13c0a442538096 0x25c04885fb0c1e 0xf642f145d380e6 0x178e31286270b72)))) (q (q (q (w 0x5c2d684690b5e 0x8bc185828f0942 0xcd430781850456 0x18b4252861904d6) (w 0x16bc31346a78932 0x1894353850107b2 0x183c115822f0942 0x18b42528619066a)) (q (w 0x5da353c26b0932 0x1d1c1c2852b0786 0xe1619a860f030a 0xf1c25d870102ed) (w 0x16b42348385077a 0x614028822b0616 0x1d1a1c2c3350c1e 0x39c1df81a708fa))) (q (q (w 0x178421081770162 0x15ac313853b09fa 0xbe41ec85750db6 0xc2c31583850a02) (w 0x614028822b045e 0x186a058c3350c1e 0x9ac00b80b10d4e 0x126431684a10c4a)) (q (w 0x2c614784a50c32 0xba404b81030c35 0x128431285ad08d2 0x18b413581d5002e) (w 0xd6c158828f0932 0x2c40b3835f00e6 0x15d4073805c8207 0x178c17c83d70842)))))) (q (q (q (q (q (w 0x1ba402a83190a02 0x140c045861b0c1e 0x18b430e846905d2 0x704385405d80e6) (w 0x13f430b842102ea 0x15d401780330c4e 0xbe42b683d707b2 0x15418c81850a02)) (q (w 0x22e03980910c1e 0x15417c83190b49 0x53c0dc85350ad6 0x17ec045861b02fe) (w 0x1cc081805d059e 0x2c40b3835b06be 0x1284312862b051e 0x1264316826b03aa))) (q (q (w 0x157202ec4a50c32 0x1d406d806d0786 0xe9439b408b830a 0x1404028808a8163) (w 0x183c058862707b2 0xc2c19a85fb0c3a 0x17041af82e1059a 0x1412081c62d0c4a)) (q (w 0x189c028818507b2 0xc2c19a80b10c1e 0x189408180730c5a 0xbbc04585a4834f) (w 0x1b428486cb0536 0x18740398055006a 0x39c25e408b8bf6 0xe9420e842307ae)))) (q (q (q (w 0xac4170808a851f 0x8dc0ec81a706b6 0x18b431282070b5a 0xf64280408b8206) (w 0xcd4058860f0c4e 0x189a0d3c62d0c4a 0x1404147829b87b2 0x1a9219ac17f0632)) (q (w 0x3140a081470296 0x14d40bb81750372 0x141c33b80550a56 0x5fc19a860f0a46) (w 0x18742fd85030c36 0x69c1ad875d05c2 0x59c08180730116 0x18b430c805d0dce))) (q (q (w 0x18942128499094a 0x17613580170942 0x22e28482bf0ee1 0xaba081c09505d1) (w 0x5242fd41418086 0x174251861e828f 0x174251879080bb 0x18ac16b853080bb)) (q (w 0x17bc26d84d90c4e 0x52e00b805d03ae 0x189c26c80b10c55 0x128436286e10c5a) (w 0x1740a5805b002e 0x141c21f82fa8163 0x15418c81850922 0x187430781c10ba6))))) (q (q (q (q (w 0xe9416680910d56 0x137c313862b0c36 0x186430f84db09b2 0x128c1af835b0c5a) (w 0x16c0588499094a 0x17426384c90296 0x5e2508625002e 0x16e21684ff0969)) (q (w 0x1104232836507b2 0x2c6027872680bb 0x59e34f84fb00d5 0x164a0bac1590bf5) (w 0xf643b784b50daa 0x1af417b41a786ca 0x97c02784b504d7 0xbdc36e829c85d3))) (q (q (w 0x119412f82bf006a 0x15ac02782f685f7 0xe160d785b0866b 0x58e0b181690145) (w 0x13c0a4814d05ed 0x53603980970bf6 0x120c30d80e70eb1 0x13e433d86a3082a)) (q (w 0x17842f485e70d16 0x12a430c81850972 0xe4c2da83d90c4a 0x110423286230ce6) (w 0x9ac25c43c38c4e 0xba2135c18500a2 0x1864254862507b2 0x18ac220825f04d6)))) (q (q (q (w 0xd641e183570c4e 0x18a4315830b0472 0x12a430c42e9802e 0x9ac1e1c62506b3) (w 0x69a02ec44100ba 0x69e31186270882 0x6143a386d50971 0x189425486190dce)) (q (w 0x187415381d9034e 0x188c339805d04be 0x176313844108ca 0x157c34585890531) (w 0x1a6425a81d90bc2 0x18941b885b907b2 0x97c13586190952 0x18a4315844108ca))) (q (q (w 0xf0a0d3c627002e 0x12e425a818507b2 0x1740d383568787 0x18a431582e906c2) (w 0xa141a0830b002e 0x187c198860f0502 0x75c197862d0646 0xf5c2f384b480bb)) (q (w 0x92c21687130b8a 0x1864254862506ca 0x1104232825f04d6 0x188c00b86290c56) (w 0x1cb404e83b4834f 0x1862174c7130732 0x1a7417484a90e62 0xf5c03984b50bd6))))))) (q (q (q (q (q (q (w 0x92c017871306c2 0xc2c0d3861d0e1a 0xcc43078281050a 0x18ac22083230c3e) (w 0xcbc31680170c52 0x12d20d3c05d03ae 0x1b5417a842d0782 0x173c2e8856b0dea)) (q (w 0x1da174c44108ca 0x17ec04b861b066a 0xba424082bf0576 0x92c1b083990722) (w 0x9ac30c84a90c4a 0xa14185861d04be 0xc8c30f83310c1e 0x18a4315844108ca))) (q (q (w 0x75c197862d002e 0xa140d3875b00ba 0x187c1a081d70502 0x17d202ec1d70646) (w 0x177a03bc6190d46 0x17dc20280ff036e 0x178425d80770e8e 0x1b6c2b5853b09fa)) (q (w 0x61402882f70aea 0x11bc12f813f0c32 0x103c19a85b2834f 0x6de1ec830b0472) (w 0x178c0a681870c35 0x16e40db83610f42 0x189c0d384a90c4a 0x97c307862d0616)))) (q (q (q (w 0x1cc39541a788de 0x92c0ad83610c36 0x13f42fb80ff0c2e 0x14417b85750a76) (w 0x6de09f861900ee 0x12a4125821903d5 0x97c0d38777036e 0xcbc316830b0c3a)) (q (w 0xc8c30f83310c1e 0xe4424980170c52 0xa14145805d091e 0x10a417b41a783ae) (w 0x14ac36d84b90bee 0x61434587470bc2 0x1d6c38d426b80a2 0xafe1f584208577))) (q (q (w 0x12e20e0c1630382 0x14a436a85f70852 0x186c0dc85350a6e 0x1dc0db81850382) (w 0x1cc09f84a90c32 0x1e842f941b786c2 0xd941fd837b0b2a 0x11b412581b70c4a)) (q (w 0x76415d87770c46 0xa0418581a7054e 0xcc4307832f0c5a 0x5c31483230c3e) (w 0x17424783910926 0xd040eb82850516 0x1760eb83230c3e 0x13c17d41a78eca))))) (q (q (q (q (w 0x70605e80a2836f 0xc640c386b90971 0x1d242fd42818882 0x12e42f580950a76) (w 0x110430d8319030e 0xd4045409580e6 0x17ec232825f0ba6 0x10fc216408b812e)) (q (w 0xaee2a3859e830f 0x2443078319036d 0x6de3c985fb0dd6 0xba614c83770859) (w 0x1d601a807502cd 0x19dc33d85350e69 0x1c940a442fb8a12 0x18b20a4c6eb006a))) (q (q (w 0x6de37381b7093e 0x37c0cac1950145 0xcbe0e581c701e6 0x71c07780f50329) (w 0x67403143318396 0xf841ef86be866b 0xed60be81c686af 0x187a1e3c05d0b15)) (q (w 0x6de37381b70956 0x23c307804f0291 0x22c12f807308ca 0x1b5425b408b836e) (w 0x36c03583bf0a0e 0x61401a804d00ea 0x13603980910c1e 0x1d60a7817f0d91)))) (q (q (q (w 0x18b4220804d0c36 0x12ac24e86250c32 0x6dc045861f094e 0x18742fd83c700e6) (w 0x69c15882c505b2 0x18a4315846503ae 0x22e3c8804d802e 0xf641c983650b21)) (q (w 0x1c243ad86270c46 0x1b8c13282a703b2 0x10d4232835b0472 0x129c24e86250c5a) (w 0x18a4315804d0116 0x13602e81d7002e 0x176077818f0391 0x532045c3d9081d))) (q (q (w 0x36e048860f0632 0x75c02682d7034d 0x69e12b82aa809b 0x6de027831905ed) (w 0xbd200fc025003d 0x39c0e442d78b8e 0xf2406a83e485b3 0x37c05143bf879e)) (q (w 0x98e3828262878f 0x1a7a1cfc0b5073d 0x2142fd440588ca 0x10d61ec84b4882b) (w 0xab223ec257054d 0x58430d44ff8e32 0xf8a281c07f0a03 0x36625a84b901b2)))))) (q (q (q (q (q (w 0xf8e0f383a70711 0x120425a83910b75 0x148e02080a88a0b 0x1dfa0dec1bd0c35) (w 0x42405145298112 0x12041cf84848a6f 0x14a43a98100873f 0x4440be813f025a)) (q (w 0x143c2ce839e8223 0x157607980a2825b 0x10b22c4c19d0a51 0xbc035426184c2) (w 0x3640e6839e8b17 0xe443c78422873f 0x151c2d480d88b23 0x1676039850281b3))) (q (q (w 0x1ab221ac4410869 0xd7a2d2c201040a 0xe2431145b184aa 0x44e08982f88b6b) (w 0xd722e0c7870d1d 0x17021aec5b1058a 0x13fa2d8c2b1059e 0xe9c1cc41e783ce)) (q (w 0xbc0d343a783a2 0x1b5433d85048b83 0x171e1b3842c8a0b 0x72a2e0c5c105ed) (w 0x17ec0b580f781ee 0x1cc04180810c36 0x20e21f84908103 0x1b540dc84b9027e)))) (q (q (q (w 0xd442c2857b0a76 0xa3e1d2828f0472 0xc7415dc2bb0741 0xd4c05981f90636) (w 0x1ad4207841306a2 0xe8626b869f09f2 0x186a2efc15b0389 0xb1c0eb45e982d6)) (q (w 0xa4c21642c785a2 0xc6c159834c85a3 0xb8c16d81d68bdf 0x4e408e846085c7) (w 0x17ec30b815f0922 0x47601780350076 0x4822fac16b0395 0x1a8e1d287770516))) (q (q (w 0x8ae142822b0cdd 0x74c337c3af0241 0xeae1d581208d4b 0xa9a353c16b0929) (w 0x5fc0dc46ad84de 0x2cc15d41b98c36 0xaee207841303f2 0x1242359c17f0d65)) (q (w 0x48235cc45b02aa 0x155a35dc1d30406 0x170403545578002 0x17060aa849280d7) (w 0x61a35ec12308c1 0x57424a418786ce 0x105430d46c9875a 0x74c0ea804c882b))))) (q (q (q (q (w 0xecc04f84608dbb 0x67c0d080a28767 0x18640638000833f 0xc3c186849f0a92) (w 0x55405141a1879e 0x1b860cf84c282ab 0x1082380c5c50be5 0xd343c787058472)) (q (w 0x115c2e0470b869e 0x1c363b9871c8b83 0xa3a38cc3d90da5 0x8041d3428f82fe) (w 0x1c961f880a28e3b 0xd4a0cac1990329 0x17ec30d82b9010a 0x16ea393c15f02b6))) (q (q (w 0x17841a684b50472 0x10522ddc3110af2 0x1056051816302ca 0x107421183eb0381) (w 0x1cae0c781c48383 0x1e0a396c1c10731 0x188c16381e9042a 0x18a4237846d0c3a)) (q (w 0x1ce616a86cc8e6b 0xa642bbc2070aed 0x187239dc25f0e52 0xd3411c873b0e72) (w 0x1a2c34f85790ace 0x18a4158873508d6 0xf5406e80ca8e6b 0x19cc1f484210952)))) (q (q (q (w 0x32e10a86c306de 0x32a06ec6a10c31 0xdbe39a82c7048a 0x12d42a684470a1d) (w 0xfe4201823b03c2 0x1c2c313473b83de 0x1411b83d10e76 0xa6414e834d03b2)) (q (w 0x15ac365857b0bc2 0x15417b856f0db6 0x12a430c825f0996 0x1d2e10382368e93) (w 0x15ac14c857705e9 0x1d2430e45778abe 0x5bc080474d8562 0xddc2fd8431006e))) (q (q (w 0x12ec0f082db0892 0x153c28e81d7096a 0x6a410d81cd043e 0x1400487410002) (w 0xa6414e82f505ee 0x157c2b586f50daa 0x5be1a685790af6 0x187412f874d0472)) (q (w 0xac439a84cb06de 0x1cd61dc82050c52 0x1cd43a6c4a70c3d 0x9409c47358c5a) (w 0x188c30b80430e7a 0xfda3a7c46d08e2 0x16b431382f50856 0x188c2b585a1074a))))))))) (q (q (q (q (q (q (q (q (w 0x11ac1a7846d0af2 0x1894316862900fa 0x1c64313442b8c3e 0x17ec21582390486) (w 0x18b415882c705aa 0x10ae39a86250722 0x15cc14e806705ed 0x11ac34f87538ace)) (q (w 0x1d5630e846f04be 0x18a431682b10856 0xe94311442b8c3e 0x1d5e31283fb0b72) (w 0x1b0c31382390e31 0x1a442368623074a 0xb5410985fb00fa 0x1c661c882b1058e))) (q (q (w 0x186a366c6cd0c41 0xe9403f85e3076a 0x1b3416d81d7034a 0x1a440398205091a) (w 0x1a2c2bc834d0472 0x11bc15886210eae 0x1d5c21587190c3a 0x18b431087350c4a)) (q (w 0x1ce423543b58c52 0xac4361862308da 0xb1c12282c7042a 0x1d22122c2b10eaa) (w 0x8040b7442b8562 0x187412f842b0472 0xac412284cb06de 0x1b20b7c3b90c52)))) (q (q (q (w 0x5bc3a642458096 0xdbe0f4838882df 0x188c03e846d0d21 0xac416a836f0bf6) (w 0x124435e81c68857 0xb6c03f861b02d6 0x1c66039807d0bf6 0x10ac30e846f0d22)) (q (w 0x18a4316816f06e2 0x2c383442b8562 0x2e41f884148e0f 0x8e4248841d0732) (w 0x16ec1a7834d087e 0xa64365855f0afa 0x47205cc62d04be 0x51a39ac39903aa))) (q (q (w 0xc240eb804b05b6 0x1cd411582430466 0x157c14c829f04ae 0xd3c2c285790d3a) (w 0x1c640ec871d0562 0xe2c0ec80b90c3e 0xdbc30e86290562 0xfec31183710712)) (q (w 0x10ac26585b90c4a 0x18841da862d02de 0x8dc0fe81ea8173 0x12343a78628828f) (w 0x8ae24d875682df 0x18840b7807d0d22 0xb542fd80b90562 0xdbc24d837082df))))) (q (q (q (q (w 0x8ce314846d0c46 0x16e21dac0cb0f11 0x1f434883b50db2 0x90c24d85b8876b) (w 0x8cc03e8691076a 0xb1c16a85fb02de 0x5be05c82b10c42 0xed634f87530d21)) (q (w 0x10742fd83ed05c5 0xd3c24d85b900fa 0x8ac15885770af2 0xdc41fd85b485c7) (w 0xa640ec849b0c4a 0x8e41a685790abe 0x97c1da822b05c6 0x18840b7861d08de))) (q (q (w 0x5be05c82b10c52 0x187a115c3fb0c45 0x2e605c816f093a 0x7820b7c25f0769) (w 0x43a0854f039a 0xbdc0028009039b 0x15ac14e829905ea 0xb8e1a685790abe)) (q (w 0x188c215c1e909fd 0x18a4237846d0c3a 0x5f421f84b88997 0x5ac0e384930a9f) (w 0x1fc2f085fb0c36 0x11ac345807300fa 0x1b6602a873e8b6b 0x161439ac69d0d41)))) (q (q (q (w 0x48c0514739869e 0x72c24980bf01be 0x17ec30d816b038e 0x1ce4039807d00fe) (w 0x16d43ab84a90c32 0x69e3bd81a68e73 0x764311836506f5 0x1d0611b86c30e7f)) (q (w 0x95c3ad873f054d 0x1d0410387290e7f 0x1a841a585ec8e93 0x1a7c27d84a90c32) (w 0xe443a486250ea7 0x18a42f985950e72 0x84400581788e93 0x1b5c06c85510852))) (q (q (w 0x1542b682f7043a 0xd440fa8269005e 0x14ac36d86d50af2 0x9cc35085070cee) (w 0x36611b81e303ae 0x186c30781950a05 0x1f403f80810bf6 0xfe41d880d900e6)) (q (w 0xee436186230ce6 0x2063ab84a90c32 0xab41c780430151 0x124a06cc1e9075a) (w 0x3bc0b180a308ba 0x186c03f86b282f3 0x1b642ba853b02f2 0xec421081d701ce)))))) (q (q (q (q (q (w 0xf4406c86730d4a 0x1864040820707a6 0x32c31686290952 0x18b439c87490eae) (w 0x18943a985b48103 0xf5c20e862707b2 0x10fc34585e1096a 0x3663168081091e)) (q (w 0x1d6c06c872d0ce5 0x48422e828303aa 0x206040848f092a 0xbd206cc4590e35) (w 0x6563a082070e7e 0x152405180cf09e9 0x189c30b839502ba 0x186420e80fd01fe))) (q (q (w 0x116c1c8849f097e 0x75c057825d0436 0x78c1c0842d085e 0x188c27f836503b2) (w 0x12541b7843f08b2 0xdc40ca8391091e 0x15cc040849b0c4a 0x17cc2e285950d3e)) (q (w 0x74c06c40af8c52 0x3f6353861a81b3 0x1d5c1fd836f0c45 0x126c0aec62506e2) (w 0x3f2040c081015e 0x8e42f640af80fe 0x188405c84cb0102 0x76427f40fd8c5a)))) (q (q (q (w 0xe3a134c37b04bb 0xdbc1d682ad0a46 0xe44057439583d2 0x188c1b28269015f) (w 0x126c3128371072a 0x3f403e85fb0c52 0x17cc2bc859506a2 0x132c04082390d16)) (q (w 0x19ca07ec6210172 0x132c040842b049e 0x20607e80b90c42 0x3f636b85510421) (w 0x8dc0ec80670541 0x17e006805e80cf 0x1c8c3078415005a 0x10fc0be80590926))) (q (q (w 0x1aec25a84bb03ae 0x126c039804b0c5a 0x87c10e835100ce 0x97c1dc80fd0436) (w 0x16600482070c52 0x9a61d883a50155 0x189a1d6c06708c5 0x22e1c883a50116)) (q (w 0x22c24a87270e19 0xe440ee837a87a3 0x10b421f848f09da 0x45422841dd86ca) (w 0x75a214c42d0862 0x90c3bb824908b2 0x10a41e082bb0c4e 0x77431183d10c5a))))) (q (q (q (q (w 0x73c2e483ad0472 0xdc410486d70a92 0xad423c80590c4a 0x17842d985790566) (w 0x16542b384fb0d16 0xae42fd85f30b8a 0xbdc004820702de 0x97c34f857305ea)) (q (w 0xf437c40598c52 0x185c20b80cf01d2 0x57c31380a30c36 0x1ddc1c8816502d6) (w 0x112424784930e46 0x87415084b5087e 0x8dc07e81d9043e 0xae410380090bf6))) (q (q (w 0xbd417b82b50566 0x15ac2bb84f90daa 0x15e42bf857b0abe 0x5ac3a8403d84be) (w 0x10b421f8493019f 0xeb62f484928577 0x12d420b843f0b7a 0xe441d2862707be)) (q (w 0xf7c3be848e882f 0x15142a384170a22 0x178415d83670b1a 0x15bc2b584f90b8a) (w 0xd442f783730ae2 0xd3415c85fb056a 0x1b5420b86a687bf 0x15942b0861b09f2)))) (q (q (q (w 0x2403380fd00fe 0xf7c17a82f7040e 0xd3415a82b90bf6 0xf412f85ef06a2) (w 0xae403e834e80cf 0x150c223805a882f 0x14441b38403047a 0x8442aa854b0aa6)) (q (w 0xbd417b821d0012 0x4fc0b581bc80b7 0x102425a843f0926 0x15140c341bd8806) (w 0xdcc31385110eee 0xa74002873a830f 0x61c0de834b0532 0x14ec36585c50bc2))) (q (q (w 0x16c2ba856f0ad6 0xf403384170bf6 0xf61b983b904be 0xf402dc49b0c59) (w 0xa7400281cc807b 0x17a033c0090532 0x186c374802d010e 0x1c8c0b2816b0146)) (q (w 0x12ec21f817d0926 0x86c10f81d7096a 0xacc15c80fd0bf6 0x12c0048067056a) (w 0x15ac36a82f505ee 0x18842bc857b0abe 0x17e316837304be 0x124c14680130091))))))) (q (q (q (q (q (q (w 0x3f410d81d7019e 0xbd417b85fb0012 0xf7c03982b50572 0x17c2f78351069a) (w 0x132c310862d0d76 0x126c11c862904be 0x187402c8629007a 0x188405c84cb0102)) (q (w 0xafc20a40098772 0x186c249872302f2 0xddc16b807f087e 0x15bc365834f0532) (w 0x97c17a86db0af6 0x143c2ac823e8027 0xfac0788420807b 0x124c39181650146))) (q (q (w 0xf411084b5087e 0x4c430b404986a2 0x109c249813f0e4e 0x1e3c210405f887e) (w 0xde402f84b507ae 0x17ec024834b0576 0x178400982b50572 0x9cc29385c50af6)) (q (w 0x15d42b786db0ad6 0x81c10a82f503ae 0x97c31686a503d6 0x188c1fc86730c52) (w 0x93c24d861d00b2 0x187402c80090ce6 0x188405c84cb0102 0x2142b182988013)))) (q (q (q (w 0x56c2fd861b0572 0xe2438681d902be 0x1d5c1fd84950c46 0x164004862506e2) (w 0x132c040861d04be 0x2605c86290c42 0x188c009c26f0eb5 0x126237846d0c3a)) (q (w 0x1d32009c0130c39 0x3840aa40598012 0x107421184950e1a 0x17e3b985b90eae) (w 0x5fc07386b10c35 0x178c1ec841102fa 0x18941c883a50c4e 0x1c32033c68b0b66))) (q (q (w 0x17a2040c49502be 0x112427a849301d2 0x12d42a480d7087e 0x178c1ec823b0822) (w 0x2041c883a50c4e 0xad415982b90bf6 0x15e42d983d10bc2 0xeb2042c6250d16)) (q (w 0x104425a81b5087e 0xe9431385e307b2 0x1f42fd80810722 0x17842d980850d22) (w 0x21631280490d16 0x2142dc824f00bd 0x1641b8849d0c5a 0x2e431486210026))))) (q (q (q (q (w 0xa6a009c0090c3e 0x10fc0ea84b50732 0x18b4312848f0242 0xdec0ec86ac80b3) (w 0x127402c405f86ca 0x18940ae805f0722 0x1dec15640858c52 0x18741bd81d9019f)) (q (w 0x10fc0d3842c81d3 0xd440748391091e 0x8e404240f18c3a 0x17842ca85c501e2) (w 0xd9434585f30af2 0x1874253862502ba 0x216314861f0092 0x6ec34884b305a1))) (q (q (w 0x39c0bc861b00fe 0xec41eb81d70842 0x84c1e683c90d4a 0xdec0ec8237040e) (w 0xd9431680590722 0x165434585e10a6a 0x1d1c2d185f30b8a 0x18a4312804907f6)) (q (w 0x188c04284a7093a 0x2bc1bd40598c3e 0x1f42fd82bb0526 0x16411c8351069a) (w 0x17cc2bc85950b8a 0x18941fd83650d16 0x4c3118085094e 0x1884004861f0092)))) (q (q (q (w 0x12f2004c0b90c52 0x22412840138dd2 0x7ac1d783428093 0x216017806e80b3) (w 0x15ac17a8257055e 0xd3c2c285790d3a 0x85416485fb00fa 0xac40f486c3040e)) (q (w 0xa6400281e08113 0x110402d40af853a 0x173c1a684070902 0x97c0b785770af2) (w 0xac4044861d0173 0x2431584650c42 0x1bcc05c40f18c52 0x1884078842b0c3a))) (q (q (w 0x18a4004862b08ca 0x120420084b48173 0x19ec02d84650882 0x15ec2be868b0daa) (w 0x1194158834d0af2 0x8e431386290c56 0x1bcc12f82e281e3 0x8e4078842b0c3a)) (q (w 0x119431083730172 0x187c1dc80090c56 0x34a05cc6270c52 0x5f40bf813f00e6) (w 0x110425c84830d42 0x12a424d86190c5a 0x17cc33d840509f6 0x18a423287470daa)))))) (q (q (q (q (q (w 0x2e431186730726 0x187c004862b0c4e 0x1194220839e8173 0xff42cd85a700b6) (w 0x15f434586d50cf6 0x8e41a685790af6 0xee423282b10112 0x187c215837307fe)) (q (w 0x1e742dd405b8c52 0x17cc345867b0113 0x15ec282857c81a7 0x17ec03e834f01e3) (w 0xac423280cb0592 0x28a07ec6290882 0x1cbc07780f9024e 0x4fc30d841f085e))) (q (q (w 0x5f40bf839106ea 0x12e4240848507ae 0x1bd436a867b096a 0x15ec2be82870512) (w 0x90c1a681d70af2 0x34c07e82390402 0x126c30c862d0882 0xac431484650952)) (q (w 0x13fa07ec6230c56 0x1b1c350412783c6 0xfac25a85eb0d3a 0x12a430c871307ae) (w 0x18ac24d862d0882 0x3f4093824f0c52 0x16e30f862b00b6 0xba2044c5cf0111)))) (q (q (q (w 0x1104044855f0dea 0x171a07ec25f08ca 0x22428886f50a8a 0xffc232844101fa) (w 0x15e4385408984be 0x18b412783e70aee 0x1bcc12f816f0112 0x187c05c805b0c3a)) (q (w 0x2431584650c42 0x16e25383b90c52 0xac4161878b0559 0x19ec34684868113) (w 0x95c01282f50ade 0x2a40ea80430f0a 0x16b415882050432 0x18ac232842b0d86))) (q (q (w 0x2ec1c886290012 0xdc41b781e9071e 0x1a62012c61f00b6 0x80c00481e9049e) (w 0x16c1b8836f004a 0x994021873c804b 0x81410981d70152 0x2e605d842b0d86)) (q (w 0x110407ec49d0c59 0xd342be867b0902 0x22401280b90472 0x7a41b7838f0722) (w 0x2431584650c42 0x9602d83710c52 0x584028819d0c1d 0x1f424f85fb0c32))))) (q (q (q (q (w 0xf1421684410c5a 0x1b6c2e182f505ee 0x1fc14c861b0ac2 0x97c232823703b2) (w 0x86c287413180e6 0x153424082190886 0x141c481e10722 0xa6414e81d903de)) (q (w 0x81c17a856f0d96 0x97c2bb85cf06e6 0xd3c1a6813108ca 0x97c31285770af2) (w 0x119430f816f0b72 0x4a402a81008263 0x2ec222851d0152 0xe2421684310352))) (q (q (w 0x141e2820d071e 0xa7417a82f703b2 0x157c2b586f50532 0x4c411c834d0af2) (w 0x119430f825f02de 0x10d407e41298c4a 0x189c2dc868b0bc2 0x4b2098c62508ca)) (q (w 0xe440fb83990436 0x19ec14c848104b6 0x12e42f085e70abe 0x17ec30d816102fa) (w 0xd34039807d00fe 0x18b422080f1069e 0xffc1b98465093a 0x4a411b81d90262)))) (q (q (q (w 0x55631483710c3a 0x1402098c1310251 0x17ec25c817d02fe 0x1744039807d0daa) (w 0xe440788481069e 0x186431683990882 0x59623284ab093a 0x4c20b7c3d70e15)) (q (w 0x4a40aa821302ca 0x4c631483710c3a 0x76428d81110679 0xe24278842f0c1e) (w 0xf741dd81850302 0x12e42428391016a 0x18b42208481096a 0x1194255849d0c32))) (q (q (w 0x1bd434586d50cf6 0xd342bc857b0afa 0x1bcc09481310472 0x119431080250c3a) (w 0x18941b880090c56 0x77a012c62900b6 0xdf428780070a9a 0xe4c11e823b0886)) (q (w 0x188c31386d10d2e 0x2d623285f30b2a 0xbd43bd8257055d 0x19c2088c237040e) (w 0x444094c1d90b22 0x4c631183fb0c56 0xd94348834d016a 0x1a7c2b9868b0af2)))))))) (q (q (q (q (q (q (w 0x188c1fd85f30b2a 0x556148862b08ca 0x188c1b2825d0da1 0xaaa0b2c2b10c52) (w 0x95c17981798b16 0x11fc1eb842d0792 0x59409881950e26 0x187c0aa82b1024e)) (q (w 0x1a7c2b984fb06ca 0x168c2f985c50b2a 0x119431183fb0e8e 0x33a098c6290c56) (w 0x17ec11b82130592 0x2d409480cf80fa 0x15e41b28691069a 0xfec2f985950d16))) (q (q (w 0xa4431584650c46 0x10b423f805e816b 0x2d4158878d04ae 0x17142ca83650262) (w 0x119431183fb0be6 0x189a02fc6290c56 0xac40748393049e 0x17c11c834d06a2)) (q (w 0x1a2c2bc83650522 0x188c1fd85f30b2a 0x17e314862b08ca 0xf6c20880d10795) (w 0xdf42a380ad0136 0x8ec2218445090e 0x189c34b8393047a 0x1a2c2e785b306ca)))) (q (q (q (w 0x1d1c2d185f30b2a 0x26e232862307f6 0x8dc103816f0791 0x2b61a682390c4a) (w 0xf2c10e800b0a7d 0xe5c20e83d70792 0x19c412d80030722 0x7641c08299053e)) (q (w 0xd3411c809b015a 0xd9402f861d0de6 0x1a7c2b3868b0af2 0x1d1c2d185f30b2a) (w 0x18ac232862307f6 0x16c01286290c4a 0x28a001c0090c42 0x1b2004c19b032e))) (q (q (w 0xa005c60f009e 0x56c05440258942 0x12441c6816900b7 0x7a42d682390116) (w 0xe44073841080bf 0x185c0ad8491038a 0x44c02f862308ea 0x186430f817f0c36)) (q (w 0x5f41ec84a50946 0x15e42d0856b0c56 0x10fc25d857f09f2 0xf642bd86d5096a) (w 0x2340e3405f8c4a 0x186c307815b0117 0x129430c817f030a 0x11dc30b80ad82fa))))) (q (q (q (q (w 0x1a2c315805f0c3a 0x15ec36a84bb0af2 0x17e316862507b2 0x17ea05ac05505ed) (w 0x34603e842b05aa 0x15ac17b829700e1 0x12ec2f585e10d3a 0x15423b8617015a)) (q (w 0x128c30f84a50c32 0x151c2e5844e80e3 0x178412c84b501d3 0x178c34583b50302) (w 0x16e4315842500e2 0x1864313862507b2 0x4a6251861f094a 0x71c06f80bf0b0d))) (q (q (w 0x5ac0e586a70926 0x1fc2fd861b05aa 0x18ac094861d00fa 0xd3411d823d00e6) (w 0x942dc805f069e 0x189c00186210c5a 0x17e112870e804b 0x9600184990049)) (q (w 0x44c36982390b59 0x1b5425a84bb08f6 0x15ec2b585a10d16 0x1a62094c3d90af2) (w 0x44416985710a4a 0x8e42fd842b0b5a 0x4a41a7834d00fa 0x44623c862703d2)))) (q (q (q (w 0x1524243839d09e9 0x71c11d823d027e 0x15e42e7861b069a 0x5fc0c0818300e6) (w 0x11ac345825902fa 0x187423483b50bc6 0x4a62dc84790c4e 0x16cc30d82d90821)) (q (w 0x1a2c0be817f00e6 0x119c1c985e308d6 0xf6409481110c46 0x186430f86250b72) (w 0x189c25284a30942 0x9400186210c5a 0x1c2012c0030932 0x1c6250862507b2))) (q (q (w 0x19c24784330101 0x187415c85fb00e2 0x128430c85b90856 0x19e1588627094a) (w 0x18aa038c69d00dd 0x142a033c62d00ce 0x17d40e3813b01be 0x17ec30d804102be)) (q (w 0x106039807d00fe 0x178434e856b00d5 0x2b402a84bb0bd6 0x11cc30b861d0082) (w 0x187c252861908ea 0x128431283d90946 0x9e410480e88083 0x168c3a184b50226)))))) (q (q (q (q (w 0x6042d985e10ae6 0x178c345869f0e8e 0x187c31283d90082 0x129425184a10c32) (w 0x18ac1588627084a 0x19c33986230c5a 0x45c13c80e88083 0x7ac0ff823680cf)) (q (w 0x2b613885f080d7 0x19e25d80670969 0x92074c7290c3d 0x126431080030082) (w 0x9c433c40418006 0x11e437982c30bf6 0x188401280410562 0x89c20e40258006))) (q (q (w 0x10612183a50d86 0xa94086848b0879 0x1d2c17a41118282 0xdb408882570546) (w 0x185c25184a10c3e 0x15ac020862308ea 0x90c03e834f0af2 0x44616a82c70bf6)) (q (w 0x4e40be804502c1 0x115421b84b905ce 0x186c0ad8491087e 0xd3c2bd86d5051e) (w 0x28a022c3a50c42 0x10cc20e877501c2 0x124412186ab08ae 0x1b3416d815f03ae)))) (q (q (q (w 0xe94250871d008a 0x129430c84730c46 0x44430e84770c2e 0x9400186210c5a) (w 0x1a2c1fd86248223 0xa8c11b41138942 0x4a61fd868a822f 0x188c1a781130af1)) (q (w 0xb1c2fd804100fa 0x4d41c6404185aa 0xa7c24881d9027e 0x17ec173803708aa) (w 0x153c02440378c3a 0x1b5401b816b0922 0x185c34e85270abe 0x16142bc857b0c36))) (q (q (w 0x18841a7828f008a 0x129430c83a50c3a 0xe6201bc4a30c3e 0x11617381d5049e) (w 0x75c024c78f0d55 0x1c7401b804505b6 0x18b408880410942 0x941d286210006)) (w 0x6f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,27447607302),(1,8929233008367007137854),(4,139101174472872),(5,10552240223386887241760),(9,41873846240073452630887452531187122208),(11,16309297352),(15,15436767415),(18,8855446032072168931390),(27,41875732759212165264613031927050076222),(30,504449343190302792),(32,2776773571725104921565173281582017513414918206),(36,1085495067303223329),(38,123708749971584),(44,75264524637599770129023169),(45,1121502422503850151),(46,1085473625619144864),(47,121510599155912),(51,63140926257734053179022696360545189960),(53,1049465171377520842),(56,1950110319858941974),(58,20771641897890263733281577094026100761),(59,136901681422399),(64,9187523510829668040857),(65,136904768422005),(66,1288112512864600096),(68,968382779656773721),(69,106115490054301),(74,37388432002750042934492105304065949725),(77,326709290145427786773671837932463720112190),(86,133605160050871),(87,6937391257021560590738540894765128),(88,2596440616365613605679483058634781),(90,12765570287955625001019),(92,8597223190273526988967),(101,8929282595799315357807),(103,8080642292567165902881),(104,1121523315237462049),(105,2687414041766445506938611844735581746451120190),(108,9335174029561080512725),(109,4564020054340666351069892862165054),(110,10552375331375708356640),(116,539779640414215807704010145854),(120,58657073889745639525629539175327563864),(123,132504104665248),(126,1794172),(129,74961702828338959242297505),(136,41875732741878885810872404960460079166),(137,124830556569355915532943422),(139,977399330801057994),(142,76171514204269012763467799),(144,9298280542513307254996),(147,14497276105),(148,124826313773176918748414014),(150,511805949951487758656986640445140621688904),(163,1035947225669828810),(164,3894514826163395850901756632580121),(165,133605763940552),(166,37388452285149369499075572655913943069),(174,1121529363827449967),(176,1085473625686147225),(177,136902151184556),(179,316948317427443050602911973398),(182,1116994424628682904),(184,103367511432038939215151129),(186,106115288719384),(188,708166992398542466515795705882),(207,139100905865373),(208,492770906368215598251799500266020314611718),(210,8486488679886492377288),(219,12765709900643585114141),(220,792339658304914345047712268320),(224,8892389116997744926900),(231,220457719136328),(238,35536884682795031397553619788099880575384932728842),(243,127008090284233),(245,1035945575999684808),(253,132505379938503),(273,328071418156718480580908160700338756059168),(277,15435948139),(281,1139543762202714231),(290,1288114711887855648),(297,12765845008632406229066),(298,132506252378321),(304,7505328436485266815150815311478868),(305,4206245004558790656072),(308,136905372803239),(309,174245343444563725292623110148742013476893),(315,1085473625149415596),(317,36573880323514957748928556),(318,76473708761179823231574216),(320,21270183533375359907240042964256555037),(340,68010231800610000217882774),(356,119311441690777),(381,390684204437668523430589653347196781985817),(394,1053962173532438726),(405,139103053766856),(406,4464359791307155259417),(407,106115221422237),(408,1085473625417711773),(410,76472675527300427052957844),(413,8519156771885854679609397203370058),(415,1835103),(417,132506722107585),(427,37783101318056363772248104),(428,1925178),(430,1085491220020125856),(437,1094503917638443206),(439,127558852821207),(450,136902151184447),(451,136355079839911),(458,9187519004480590504089),(460,9298244509318241714380),(464,11693407058577276036748779281709691254617399607328),(465,59822521210100598451419113466395951174),(467,9298244509318174605513),(469,76171514204268463277113545),(473,623995835435588178280642674888),(479,7383693401798483623816631249633354),(481,114852675792886373922078749),(483,103915929870504),(486,4868357699505024904881192485601342),(488,275402448312117919779635689117523240769976881791033424),(497,1085494518957662409),(507,13356005721448725102666),(532,7545972485668620737230982064275538),(533,15503917271),(538,940873120095347694268727517276),(553,224855966539786),(564,16644751479),(574,118761685827667),(613,16242114679),(619,15643415500136571977790),(631,115154907229776732419194936),(632,213308745809960),(633,216057524879400),(634,224853617901608),(635,1400653571120381974),(636,3481969),(637,3514655),(638,3547451),(646,38689980154717169263050774),(649,15938563405315924803646),(650,120411020517526),(651,3186987),(653,3186995),(655,3350835),(656,3088695),(659,3547447),(660,7121289990347439136791),(661,3416379),(662,267427390867306544109615136794),(663,2842939),(664,9187573055923462799573),(665,15101173917),(667,1094475326778867880),(668,1067480119709925581),(669,3547457),(670,3187043),(672,3187015),(675,222656742391880),(676,224306009833544),(680,3187019),(683,22213115910),(685,3187027),(686,106114953126060),(687,3383639),(691,3514711),(693,3383643),(694,3394610777814538125334),(697,3514715),(699,8377150185031262684183190269780050),(704,3023201),(705,14020376746725965922396),(708,9334921797190722183191),(714,3449191),(715,13245338770554330267710),(718,1085470874557751329),(720,3383659),(721,3416427),(722,1139543212648243401),(727,132506990543041),(728,306290189899265298178652353951570713911358),(731,309521583996834513706558095408),(732,16108044399),(736,1121529912375042229),(737,3416435),(738,3449203),(742,5111781311226231937892173995409608),(745,86446498006562400165879870),(746,15101231313),(747,113945612425732785607065638),(750,623996742093032377856596476104),(751,1121502422705299632),(753,4868357699505024904878993328029756),(754,1491007),(760,118761685926071),(761,15495841547546895564862),(763,94905288935628472513347613),(764,856722517417220643307658035259),(792,136354878374007),(802,9150449786876590481433),(803,14631485535),(807,136354072559711),(823,76171514204273960835252425),(824,108203325463028289376108614),(825,16108011631),(826,3088743),(829,3449209),(830,21270102396309607185606990642402246678),(831,133605092802710),(832,1013431426891808968),(833,1697908740726194198),(834,292182262275129503886398980118),(835,113945981302062516168949792),(836,13872496542763753201752),(837,15237587130514961842238),(839,2596457950851484449261100640747576),(840,2596440616365724295151674729152544),(841,36574286196931022469922886),(842,126456119574678),(843,594280736814521855331665641534),(844,9150666051479267770566),(845,1116976274834137143),(846,3547423),(847,15790989452726248390718),(849,76171514204273961841959128),(852,1135043461982617785),(853,132506722082992),(854,120411020517574),(855,869296444452176025),(858,3514721),(859,1085473625417785504),(860,1139547610493149365),(862,1135041812513849533),(863,3099395317540793450536),(864,139103322177696),(865,127008023118026),(866,139103322218696),(867,132502694666273),(868,1121523315305275561),(869,3449175),(871,64681885177339310577549334),(872,594280736814521845436060844094),(874,3416445),(875,213310893555784),(877,3416411),(878,15101239424),(879,1950092725659582486),(880,9335151509363248922781),(881,1753183),(882,1013426478149845152),(883,1523775),(884,138548934615101),(885,1572927),(886,1085495067505434797),(887,9150670557827941802017),(888,132505715417264),(889,136353803935833),(890,3383667),(891,115154906977544363202510880),(893,112132592680740159482429496),(894,5111763965556690314089785361506460),(895,105565331071033),(896,13688060628323359506494),(897,113643491664804369251631160),(898,132506990280785),(899,3320792277422894022699),(900,132506252443864),(901,871582634144979211812594221144),(904,118211460284617),(905,9150670557827942711496),(906,123709622509772),(907,136904298930380),(908,76171514204269013099094049),(909,9187577558973267247304),(910,9298244509318174679241),(911,132506252296390),(912,129207314809030),(913,136905573990569),(914,1085497816082972840),(917,869297544769175725),(920,1288079525166710806),(921,123709622419609),(922,15975303756229384822816),(923,9298244509318241820880),(926,127008023134358),(928,7261635015195786361345803658551400),(929,911162558709727166457256353865),(930,115154907121677145612156957),(931,15348267594957219151934),(935,118209848991859),(936,12885696545),(939,136904903041135),(941,127008090284242),(946,15101296856),(948,130307229155533),(955,1121530463808970968),(957,118207634219041),(960,12765570287955624935483),(962,614085967264501865862003212471),(968,1785951),(971,12214525975),(975,1121528814205984976)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1240926,get4 s1240926 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1240926 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x51c022c2070f01 0xd3434f82390ae6 0x187c312857907f6 0x128c25081130c32) (w 0x8da098c623094a 0x1040984135842a 0xc3108111006e 0x10e41b74037804a)) (q (w 0x1061d287770eb6 0x75c12483af0731 0x11d405686168223 0x9401b80410c46) (w 0x92438841418006 0x1dec13882aa82ab 0x18941fd869102bf 0x10431181410942))) (q (q (w 0xdc01280030c42 0x28c12186ec8283 0x1b242e084a10222 0x188c30b83a50a62) (w 0x7020b2c47308ee 0x5ae247849508ae 0xe6422b80bd0e49 0x1ddc24a841d0846)) (q (w 0x89c385416f874a 0x8620c0c1d103d6 0x4440e981eb0946 0x1a2c2bc81810307) (w 0x18940b7862307f6 0x60630e81650942 0x15e4298822b0d15 0x8e4121834d0222)))) (q (q (q (w 0x59425086250302 0x188401b81410c3a 0x2b201bc0250006 0x9b407441418562) (w 0xdec15583c104ae 0xfec11b81d9010a 0xbd413a8262810b 0x21410382130c3e)) (q (w 0x19c1eb841d0722 0xa44212835103ea 0x13ec34585e10af2 0x17cc2ca869f0ae6) (w 0x1894020862307f6 0x86c31582b10942 0x10f2033c2b102be 0x99c22a82ab003a))) (q (q (w 0x11d403380858222 0x188c31681410c2e 0xac402084a106da 0x90c04240678c56) (w 0x104250836d00ce 0x1862020c2b10c56 0xbe4252806780aa 0x6940f5861f040e)) (q (w 0x1a7c2b9818303a2 0x18940b7862307f6 0x10430e81650942 0xdc127862b0562) (w 0x9431580030c42 0x1cf201bc0030932 0x160a01fc03f04e2 0x1a44089859d0bc2))))) (q (q (q (q (w 0x1c4c23383fb07ae 0x754175803f0c46 0x11e4012862103a2 0x128431282b1006e) (w 0x864361403f8006 0x188c23381128083 0xd3c2bc8041010b 0xfc16485fb00fa)) (q (w 0xc31084a30942 0xfe31682b1006e 0x1cf4074c02f0e61 0x128c30c861f010a) (w 0x99c34e807d094a 0x75c2c285790bf6 0x90c124834d0592 0xc310803f0472))) (q (q (w 0xfe1588037004a 0x2160e881d505c9 0x3a414f813b0f2d 0x157c33d8487027e) (w 0x16142bc857d0d3a 0x4343cb40e9869e 0x1bfa0a0c55f053e 0x4fc00e813b01ee)) (q (w 0x1cc0a085cf090e 0xe0c1c3843d01d2 0xe641c8831503b2 0x129430c84a108f2) (w 0x6e2074c4a30c3e 0x3a207bc13f02b2 0xb94143827f049e 0x188425081310e3a)))) (q (q (q (w 0x187415880250006 0x11e401f808508d2 0x1cd4289403f806e 0x188c23383fb01d3) (w 0x12ec1eb86ee8263 0x1f42fd859d02fa 0x189408985e10262 0x128c25086190c3e)) (q (w 0x188c2338479094a 0x89c2e641138856 0x44e089862c8263 0x50621e83830685) (w 0x128c30f84a501b9 0x3761a785850d3a 0xcc2022c045046d 0x57e1c88487027e))) (q (q (w 0x3d407085370151 0x57c355841d0716 0x3e421d85f70c1e 0x187c25286190282) (w 0x161427e80730946 0x3c421f857d0cf6 0x129430c80450ea2 0x15e42b584a30c3e)) (q (w 0x1bfc0af860e808b 0x3e4017813b0bee 0x121c21e829f027e 0xe441c1838703b2) (w 0x10fc0228399062a 0x3c427e855f0cf6 0x11e42c285790afa 0x187c25286190c5a)))))) (q (q (q (q (q (w 0x11606e80730946 0x1fc11385af0c35 0xfc438540f1846e 0x46c1e341418d8e) (w 0x50208dc1c70396 0x12d20a0c4790de6 0x19ec36a833b077a 0xa3406984810ba2)) (q (w 0x722069c43f0516 0x28c077842101ca 0x1d4408cc11b0232 0xea41c180d3087a) (w 0x75c1cc83150722 0x37403980450282 0x11e437984690c3a 0x187c31684a10c4a))) (q (q (w 0x3c418a40458946 0x158436d80b481a7 0xd3c06981d90532 0x11412b85770af2) (w 0x129425186190c3e 0x11e437984690c3a 0x4c438940458942 0x11e402281eb016b)) (q (w 0xd62022c24f0942 0x85c036861f00aa 0x7fc1cc4055846e 0x74425184a1062a) (w 0xfc08980450492 0xdc01280030c42 0x1aba001c0030932 0x16041a9402581da)))) (q (q (q (w 0xe4405c8239081e 0xde0f4836f071e 0x13e41e587430e0d 0x1d1c26b83cd0b46) (w 0xf642dc846d06ca 0x16fa01fc6250c4e 0xab4207802f00e2 0xdc1c882b1068a)) (q (w 0xc31081e906de 0x116029806c806f 0x8f42a484530a19 0xd4a038c31d0636) (w 0x11403883a1056e 0x144c345869d0af2 0x188c01b861d08de 0x189c2dc83d9007e))) (q (q (w 0x12ac30c831d0636 0xc4430f84a70c4a 0xdba01bc6210006 0x18ac3118071874a) (w 0xc22069c46508da 0xf2a06ec2af046a 0x10b421884b102e6 0xbc02580dd04ae)) (q (w 0x188c1b2850d00da 0x168c2e1869d00e2 0xc2c0ae87470a26 0x34c31284ab0c32) (w 0x187c2538371006e 0x1884001862d0622 0x83c1e440f18c52 0xf5c2a88365008a))))) (q (q (q (q (w 0x8e420e86d7025a 0x12041a9839103ee 0x168c33d869d0af2 0x1d1c2f985130d16) (w 0x8e4343404587fe 0xe3c1c880b90902 0xfec31181e906de 0x3c43158441008a)) (q (w 0x12ac30c831d0636 0xdc401b80d30c4a 0x18b4188861f094e 0x2e631486210006) (w 0x4840fd83910e81 0xaac1568265060a 0x17cc2ca850d005e 0xdc4069862502ba))) (q (q (w 0x222078c629094e 0x1c04130408983d2 0x224311836507f6 0x110416086d70ab6) (w 0x2e415880f10c56 0xc7418d861d01a6 0x129c1b880370c4a 0x188400183110c3e)) (q (w 0xa7a044c62d0c52 0xe240ea81d9023a 0x11bc1b883a50732 0x7dc1bd40b98c52) (w 0x14c000854903de 0xd94286806d0072 0xd4c11c80b90c46 0x1b2c2ca869d0af2)))) (q (q (q (w 0x18942f985130d16 0x1b3a01cc62908de 0xb6c040406d8522 0x1b401a811d0bf6) (w 0x1d5c311838903b2 0xdc4312803907f6 0x1b201cc62908de 0x1a0c096848103e6)) (q (w 0x340d1406d87fe 0x1840318119020e 0xc1c0438029004e 0x362558237060a) (w 0x341c380f70275 0x14ec35a83530472 0xea424085db0bb2 0xc7c307830b0722))) (q (q (w 0xc4430f84ab0c32 0x18ac31080030c5a 0x5fc294861a801b 0x10bc1dd84b702fa) (w 0x121409f813901f2 0x15f437a86d50cf6 0x110423785790af6 0x440234027805e)) (q (w 0xfc405181530056 0xe6420e8423010a 0x29c01383530472 0x185c2fd800d0716) (w 0x1b4017803b006a 0x110402283fb0c46 0xc7418d80390c56 0x12ac30c831f0c1e))))))) (q (q (q (q (q (q (w 0x129c1b880370c4a 0x188400183110c3e 0x22423782910c5a 0x14c0ee400d8c52) (w 0xe8c149829502ce 0x15e41e8862306ca 0x1a2c2e1859509f2 0x11bc3a385f309ae)) (q (w 0xa4437982b70562 0x2043114011856a 0x167c00883fb0eae 0xae436b85470bf6) (w 0xac41a286f3056a 0xffc0448291001a 0x18643128371006e 0xc7418d84ab094e))) (q (q (w 0xc31683110c3e 0x4b2006c6290c42 0x173c1a9848103ee 0x128c00640118af2) (w 0x188431683110c3e 0x12343a7400d8006 0x119431584cb0466 0x3a430c40278c52)) (q (w 0x9c24d849f0b72 0xae30e800d0c3e 0x19405480190f09 0x1b0c020822903aa) (w 0xdc41c4838f0176 0xa1c3ad401983d2 0x10640eb84c30506 0x2ec0cf80190486)))) (q (q (q (w 0xe3c1c4807107c6 0xc2c015849b06e2 0x187c189860f001a 0x18740f486210006) (w 0x8c00d873c8033 0x3200cc61d0032 0x1c1bd40238936 0xf240d0840b06fa)) (q (w 0xd9404d842905de 0x170c2d18623095e 0x19cc2f985950e8e 0x189c11e85470b96) (w 0xc310830f061a 0xac01186248057 0x19cc345857906a6 0x2015c621001a))) (q (q (w 0xdf41bd85ab000e 0x18641c883e5018e 0xf3c24f841d01aa 0xc5410383ed0792) (w 0x187c18784af046e 0x18941b283fb07fe 0xdec0fb803c806f 0xd4c11c803703b2)) (q (w 0x17cc2bc85a30b2a 0xfec1b2868b0e8e 0xac1ff849b0c4a 0xc3418780190c46) (w 0x187c30e80270c52 0x66001800d0c42 0x5e2015c2b10855 0x10fc216825705e2))))) (q (q (q (q (w 0xdec3158391091e 0xd9415880030da2 0x1d1c2e1869f09f6 0x188c1fd85f30b2a) (w 0xe4c23e84288073 0x172c0ef800706fa 0x7c436b85470a82 0x12bc313803903b2)) (q (w 0xc186830f001a 0xd94158861d0c42 0x17cc2ca87470b86 0xda003c62307f6) (w 0xbbc1df4037849e 0x16a41d1847f085a 0xdec0fc85470b3e 0x1c1ff803703b2))) (q (q (w 0x17cc2d185c30b2a 0x188c1fd83650e8e 0x6424d86250056 0x34257861d004e) (w 0x187c314830d061e 0x1a62003c6210006 0x2ba00cc389040a 0x8f4013c6d70a82)) (q (w 0x1a7c2bc856706a6 0xae31385b90d16 0x38405186b90151 0x8e4211841d016e) (w 0xa64365857d06a6 0xe941c4838b03b2 0x15ac1298064806f 0x10fc22f8011024a)))) (q (q (q (w 0x81c114819f0986 0x8dc1d481d507da 0xdc430f8389062a 0x4631583ff06e6) (w 0x76414c87350ad1 0xc2c24f86190022 0xac01b83130c1e 0xc187830d06e6)) (q (w 0x187c12f802306e2 0x34003862908de 0x106437040118c42 0x1bfc1c78389014e) (w 0x120409f843f0b12 0x9c0ec81f3090e 0x157c33d829d0532 0x8e41a985790afa))) (q (q (w 0x4401b862b06e6 0x3418583730056 0xc4c307830d061e 0x97c23786210006) (w 0xdc430f8629000e 0x83400040118046 0x140ed85490342 0x159c2d1829d0532)) (q (w 0xfec1b2869f0e8e 0x8c31280110c46 0xc186830f001a 0x1c12f846f0c42) (w 0xbf2000c61f0c52 0x10a41e0849f00ce 0x16cc2b985c3081e 0x16e4345869f0e8e)))))) (q (q (q (q (q (w 0xc18684af0c4e 0xe941c886250c42 0x18a424d83710102 0x1d1c2e18428800b) (w 0x8c31283fb06ca 0x17ec2e580050c46 0x1bcc15a82b90a8e 0x41588345056e)) (q (w 0x1c148846f04be 0x188430f830f061a 0x18a400684af0006 0x912000c00d093a) (w 0x161fd869f09f6 0x600684990001 0x11bc31580d10c39 0x1c64040400788ca))) (q (q (w 0x129c1b8807d0bf6 0x5f40e1861a801b 0x1a3c25b813f0366 0x39c006862b0882) (w 0x178420784130722 0x1cc003868b0b66 0x18a40008349068e 0x189431383d90b72)) (q (w 0xc188861f094e 0xe52003c62d0c42 0x11bc315861d05aa 0xe94006401188ca) (w 0x8e0f480ce801b 0x12041c880490731 0x41a385f30cf6 0x18b4188861f094e)))) (q (q (q (w 0x1b1a013c6210006 0xb4030806301c6 0x1cc184821303ae 0x12da015c07d0bf6) (w 0x1b540be842d0776 0x186c2b081610b86 0x8dc0ec807f0532 0x15c0158257060a)) (q (w 0x1104011861d004e 0xc2c1d3800d0c56 0xc7c307834700e6 0x129c1b880110c4a) (w 0x403e85fb0c52 0xc31683110c3e 0x1c12780070c42 0x5840cc86c6800f))) (q (q (w 0xfc039807f0c36 0xc6c25380070c46 0x17ec18f860f063a 0xc4430f800100fa) (w 0x18b431486210006 0x18b4188861f0946 0x17ea003c6210006 0x1f40e480bd004a)) (q (w 0x1fc30d819d065e 0xc4c307800700e6 0x1884000861f0006 0x4612f8298801b) (w 0x186c02b80290669 0x1cc001830b00fe 0x403e85fb000e 0x1e43078621001a))))) (q (q (q (q (w 0x18a2000c6210002 0xbd412f8003894a 0x1bc30c85070db6 0x1e30e80350ada) (w 0x18a4006c4410d2d 0xac425083d30032 0x1b742ea82370c56 0x1ec30d83430002)) (q (w 0xc5411b8207000e 0x8140fe85fb0c3e 0x1ccc38a830b0652 0x14cc1af804d0e2e) (w 0x18b436e85d506c2 0x1a12011c001011e 0x96237803504be 0xfec11185390c45))) (q (q (w 0x16c406586250b72 0x1c54315814f08ca 0x1094012861d059a 0xac400086dd0baa) (w 0x1bc17d8672804f 0xc5401a836b0a1a 0x7f4315861d08d2 0x74416e82cb040a)) (q (w 0x187c0138629002e 0xac400086dd0baa 0x76436740278bf6 0x187411b846f006a) (w 0xac438b82cd0426 0x11bc093861c8053 0x8dc10a83708057 0x32016c1d10d32)))) (q (q (q (w 0xb340f4862b0e26 0xac400086dd0baa 0x158436d81b6801b 0x187412f846f0022) (w 0x1b9411781d9001a 0xd7c158833903a2 0x436e85d506c2 0x8c307862d0c3e)) (q (w 0x1a5c0f4802c806f 0x18ac00086dd0baa 0xe600a8420805b 0x178201dc237044e) (w 0xfa425a86250252 0x7a4006862307ae 0x1194220802d0076 0xb3416587150c56))) (q (q (w 0x109400086dd0baa 0x183c316861f0632 0x3615880370046 0x110431582e1004d) (w 0x186c2f086e90972 0x97c237814d0aee 0x1754158800d0c3a 0x187c18c80010dba)) (q (w 0x1cc011860f0c5a 0xe44090400d806e 0x189421a87410c56 0x18642ca86d50952) (w 0x19cc13585f30e8e 0x18b430f83190c4e 0x188c23684250c1e 0x8c19c82250d86)))))))) (q (q (q (q (q (q (q (w 0x1b742ea800d06b6 0x9ac30c40278002 0x109418c80cb0952 0x1754361862308da) (w 0x1d02016c0010dba 0xb431287570b2e 0x9c20e87130722 0x183c361862308da)) (q (w 0x1da40e8861f0c5a 0xd6c0118339044a 0x436e85d5001a 0x1442978176804f) (w 0xf5430c80c30bf2 0x18ac09083830952 0x1da421285e3012a 0x8940e881eb046e))) (q (q (w 0x1754006835b0672 0x186c374846f0dba 0xc6401b825f029a 0x1874307862d0c3e) (w 0xb60118001004e 0x108431580e70501 0x53430d802d0d46 0x9c30e81eb04be)) (q (w 0xce40e88769044a 0xdc039800d06b6 0x1b742ea861f0632 0x1094011860f0002) (w 0x14312400d8c5a 0xa8c31184a70612 0xd7c11b86c300e6 0x18ac192821308ca)))) (q (q (q (w 0x1b742ea82cd0e2a 0xc0c11b40058002 0x1754192804d03fa 0x9e00680010dba) (w 0xa617080290bf5 0x1cc00086dd0baa 0x1b740e88102805b 0xdc41c440378002)) (q (w 0x8140fe8237042e 0x110434b8037009a 0x9c1af802d0c56 0x109400086dd0baa) (w 0x18b400680050562 0x7f43908398804f 0x1b742ea804d040a 0xd7c0398028805b))) (q (q (w 0xd7c0818029864a 0x9c01681d1064a 0x436e85d5000a 0xbfc1534005801a) (w 0x1b742ea81e3046e 0x9e0008325009a 0x178c0c284ab0c31 0xc2c011860f094e)) (q (w 0xd6c013861d08de 0x1400086dd0baa 0x1432013c62d001a 0xe9c311863107f6) (w 0xbc02186250222 0x78c11b82a9042e 0x13403986dd0baa 0x186a016c001064a))))) (q (q (q (q (w 0x1641eb80e70026 0x44420e8423042e 0x18b421283ab075e 0xbe00a84228027) (w 0x175410b823703fe 0xa4c24040378dba 0x171433d8671085a 0xfec1b285f30b2a)) (q (w 0xe9c39b86230722 0x18ac22080370c4a 0xb430e846f0026 0xc2c192804d004e) (w 0x141b0835b00e6 0x436e85d5001a 0x1a002c62d0046 0x1cc2fd8237040e))) (q (q (w 0xd7c16582df03fa 0x187c19c831906b6 0x183c31686dd0baa 0x18a400b81d10046) (w 0x442003c001000a 0x360e883af02d6 0x1431484a3000d 0x1e04c861a800b)) (q (w 0x1cc30e80250bf5 0x175400286c506be 0xb3417080010dba 0x4e158800105ba) (w 0x2a011c49b0009 0x1b141af8073011e 0x400286dd0baa 0x18ac23285130d3a)))) (q (q (q (w 0x7f418a400b8026 0x8c2dc800b03a2 0x187c00086dd0baa 0x175401c400b8c52) (w 0x1b141f6835f0dba 0x1436e85d5009a 0x169418a40138002 0x4c011c1d103fa)) (q (w 0x436e85d50016 0x79402a400b800a 0x1b6c34e87470ce6 0x175402782f70aea) (w 0x412f80730dba 0x40428f85488027 0xe0413c812f022a 0x144104842d0862))) (q (q (w 0x188c17b82f506ca 0x16542e280110542 0x7640f285670ae6 0x16e418a869f0be6) (w 0x187412f80130c4a 0xc2c1b0861f024e 0x1b1401581ed0666 0xd6c19b860f0c52)) (q (w 0x436e85d50016 0xf9c01c4011800a 0x1b742ea800b06c2 0x460088001000a) (w 0x188c12f83fb0161 0xc540f181e50c3a 0xac30780110c4a 0xc2c3628333066e)))))) (q (q (q (q (q (w 0x1754314800b06b6 0x187c00080050dba 0x1424e80050932 0x124420d81c48003) (w 0x12fc1f784c102c6 0x2e22d8492800b 0x58c051845b092d 0x107421183ef01ea)) (q (w 0x4e12f814c8023 0x16ba012c0ef04ed 0x18ac275861b000a 0x189c26e862d09c6) (w 0x139c313824f09ce 0x58c00580a2804f 0x141d8842101de 0x24261400b8022))) (q (q (w 0x2002c0050e46 0x36c30d4009804e 0xb3430e825f09be 0x18ac16e80170c52) (w 0x51a008c00109b2 0xd7c112822f0f3e 0x187c38b82cd0022 0x189c12584d90c56)) (q (w 0x24310800109b6 0x4404c83608023 0x186c26d86270496 0x1884000862d09be) (w 0x4c30740118012 0x1b2c0b840138122 0x426285d30a12 0x183c0288148804f)))) (q (q (q (w 0x130c24f819f0c32 0x108420e80bf0912 0x186c274862707da 0xd7c12f8073004e) (w 0x90430e85fb0c52 0xb3417080170d8a 0x426282dd0e2e 0x4400486210c3e)) (q (w 0x2641af402b8562 0x1384313802d8496 0xac31584e50c36 0x1b1400486210002) (w 0x1384313824b0046 0x1884000802b0c56 0x1872011c0110012 0x126431481270026))) (q (q (w 0xc2c01186c10c3e 0x2431080110d8a 0x24310802306b6 0x189c1d7802e8057) (w 0x1b04015861b09d2 0x4011835b0d8a 0xae00486210022 0xac31584e5000d)) (q (w 0x4401186c10002 0x362003c0090c42 0x16c1c7402b8856 0x116406c84930e46) (w 0x7642e4842906c6 0x1b2c15e82a1039e 0x142418b80270b86 0x4c01a825f0a0e))))) (q (q (q (q (w 0x1314015861d0ba6 0x52c3148273095e 0x138431582470482 0x187c04b85fb0baa) (w 0x13a430d80910c1e 0x4003824b0c4e 0x188400880230d82 0xa431440078012)) (q (w 0x188416e8717002e 0x1c00080fd09ba 0x4612087168013 0x4431084dd01f9) (w 0x2600380010012 0x186c31383270059 0x139427086210c5a 0x2431584e309b2))) (q (q (w 0x18b2004c0070002 0x186c31586270016 0x13ac27184e709ba 0x75c22c80048017) (w 0x18b412182490656 0x1374005861b0c4e 0x19ba002c4eb09ce 0x75c26d8627001a)) (q (w 0xc9c19183250c5a 0x2e002862106b6 0x92c31384db01f9 0x1600286210016) (w 0x18b431383270e11 0x138c26c84e10c42 0x1c00480050c56 0x63437340018002)))) (q (q (q (w 0x2fc06f80058146 0x1e24681cb038e 0x1894004c4a90dcd 0x15ec36a84bb07b2) (w 0x42648311069e 0x1b9a005c2b10c4e 0x183a006c0010956 0x12cc1e18011811a)) (q (w 0x5f40e280e70822 0x2c009c4d30992 0x15fc2bd84f90daa 0x3430f8311069e) (w 0xac431380010992 0x2e039848d0722 0x1a006c1910dcd 0x188431680010016))) (q (q (w 0x2e0c680a2800f 0x128431440178e56 0xf6422086250047 0x15ec36a84bb0972) (w 0x34307831f069e 0x72c0e2807302fa 0x18ac1db80bf0182 0x18b431380010992)) (q (w 0x1c10282b10c42 0x132404183c2800f 0xa60048000804f 0x18941ec80830969) (w 0xd3c2bd86d50052 0x1324045860f063e 0x1cc158862d0c4e 0x28a014c001038e))))))) (q (q (q (q (q (q (w 0xa4310402b81da 0x48c2484029800e 0x15ec36a8026805b 0x34307831f069e) (w 0x189c00084c900e6 0x37c2ae40278c5a 0xb415880270396 0x1e00386210052)) (q (w 0x722013c3850001 0x9c003402981da 0x15ec36a83c2800f 0x234307831f069e) (w 0xb603980010992 0xac401684410045 0x112c0c586be8047 0x12ec11d823d073a))) (q (q (w 0x1b542098411096a 0xd3c2bf857b09f2 0x183c051831f021e 0x1324079808d01da) (w 0x1cc073800109a6 0xf640118624805b 0x7140e3802d0047 0xb631582b10c42)) (q (w 0x4002c0f30009 0x12ea017c1cb01be 0x8c25d40358e8a 0xc7c1a7857b0daa) (w 0xbc039800d0c1e 0x4264802d02fa 0x8e31582b10c42 0xd9c217812b0201)))) (q (q (q (w 0x13d4278858f0a36 0x12140c48185073a 0x19ec25c84810d12 0x15ec2be86f50daa) (w 0x183c18f834f0af2 0x133c2648441011a 0xf841ec80730002 0xbe04985fa805b)) (q (w 0xd631283d90069 0xaa011c0230c4d 0x40d7861702a2 0x1862015c1c9017a) (w 0xda425283cb018a 0x1b5c2a4853d09ea 0xe6c11d844d0896 0x10442098485073a))) (q (q (w 0x15f42d084f90cf6 0x133c26485790afe 0x18a42db83d909a6 0x6ac0ab8616806f) (w 0x6440cc86190146 0x13bc25c4039823e 0xee26784c90882 0xec31484a10069)) (q (w 0x5f401c860f063e 0xac400084c90056 0xe60468035827e 0xfdc1e5820b0191) (w 0x14f428b854906d2 0x62c0c284f109ea 0xd5c25084bb0c4a 0x1104226844b0c52))))) (q (q (q (q (w 0x12141c9839d0736 0x168436a867b090e 0xd3c2bc857b0afa 0x1cc01c860f063e) (w 0x134c26784c9006a 0xd609f82b10002 0xe625d840d090d 0xee279851901d5)) (q (w 0x1c31580350045 0x1e310862d0c4e 0x3618f800d0c1d 0x1324220802d0969) (w 0xc7c00840238002 0x1f40ba86168023 0x12016c34f035e 0x160e381cb01be))) (q (q (w 0x4c25c40358002 0x12542498391087e 0x15ec36a857f09f2 0x1cc00084c9069e) (w 0x18ac01180028027 0x15ec36a86e70026 0x403984c9069e 0x188400380350c4e)) (q (w 0x10ac05540038c5a 0xae4082861d026e 0x24c07685fb0146 0x6bc30b8495017e) (w 0xba009c0010dce 0x4c011c62b0586 0x10c09d4013838a 0x187430b84950176)))) (q (q (q (w 0x1b9c15c81af002e 0x6fc00080930bf6 0xd400180230026 0xd40088621000e) (w 0x58a001c6210c5a 0xdc312400781da 0x121422086290942 0x133c264857d0cf6)) (q (w 0x63c0b140138002 0x19ec01c401780ee 0x15ec2be80130daa 0x8e00084cf0992) (w 0x5f400b862b005a 0x4fc00084c90056 0xb4006802a805b 0x1792006c6270002))) (q (q (w 0xb0c2fd802b82b2 0x1c0e4402d8c56 0x4006802d002e 0x121c059803a800f) (w 0x183c33d80d70312 0x8c046857d0026 0x426784c9069e 0x4fc0d8862d0c4e)) (q (w 0x1c013862b00e6 0x4431686210006 0x18b43108003000e 0xb0c013862a800f) (w 0xc01585fb000e 0x1a02001c6210002 0xf5c3824007850a 0x1b5435a84b506aa)))))) (q (q (q (q (q (w 0xdfa006c5d10bb2 0x2a008c4870cea 0x4fc277400b831e 0x4841d9871a8027) (w 0x155c107401783c6 0xb0c00684848047 0xf6425b400d8882 0x13341b2842e804f)) (q (w 0xae01586ea805b 0x107c211822d07e9 0xc0068628805f 0x13242fd862d0c56) (w 0xac09f84d5099e 0xd625480cc801b 0x5a401bc1930389 0xee08285e48073))) (q (q (w 0x125201ec15b0e55 0x7409b403f82b6 0x1062f2801d8276 0x692001c33f0005) (w 0x1ad41a7404583a2 0x55c0a880a2808f 0x19a2027c1c70093 0xf2028c6570726)) (q (w 0xa1c35e403d81de 0xec42ef803f0922 0x42c05180f50072 0x179401e815b0076) (w 0x129423040398dce 0xdc01f8491050e 0xfe2ef818d02b6 0xfc07a803d0145)))) (q (q (q (w 0x56c01c813704d2 0x5ea01fc6e70bca 0x63400dc01b006a 0xf401c8139007e) (w 0xd62f286e702b6 0xec050801b0271 0x17940a886e7031a 0x122012c0250037)) (q (w 0x179437381cb00ba 0x1242f24039804a 0x134378835a8077 0x10841f783f10672) (w 0x132404886dd04aa 0x17641888046807b 0xe441f784870c5a 0x133c26484230842))) (q (q (w 0x1294006403f89aa 0x107c1f7862d0622 0x15f433d84870722 0xb0c01f823906a6) (w 0x133c264803d0c42 0x18ac09f807309aa 0x1b9c01585fb0c3e 0xec01c8025006a)) (q (w 0x3439580a2801b 0x36012801b0dce 0x27401780bb0081 0x240068157006e) (w 0x12ac01285e50dce 0x63c01440098dce 0x2642f280490dce 0x3404c8004801b))))) (q (q (q (q (w 0x3608280a2800b 0x6e33384410cc5 0x4ca012c0430271 0xd04301402981fe) (w 0xbe37380008057 0x180201ac2410089 0xa01bc69b0c8a 0x1ada004c0010012)) (q (w 0x79c34c403982ae 0x7200cc1e90032 0x89c18a401d8176 0xee0f486c30842) (w 0x195c3298441004d 0x1bf2013c6550cb6 0x6b40bb403d813a 0xa62388028807f))) (q (q (w 0xa2008c4670021 0x6140134029835a 0x2c01740278cb6 0x2604c80088017) (w 0xe00180050001 0x1601c800b009d 0xc002805d005d 0x9c30840038012)) (q (w 0xc8425a40058c72 0x7421140098896 0x55c01e400b81ea 0x127c001401d813e) (w 0x4340124003805e 0x9e0218514804b 0xcfa017c27d03ad 0xd0432440398e2a)))) (q (q (q (w 0x1061a08650807b 0xb1415285d5046d 0x1b141ad4045867e 0xb143544047867e) (w 0x2b4012843d059a 0xdb419f810d04e2 0x128c32384990942 0x1261a0864c804b)) (q (w 0x42026c3410c95 0x4e409e813f014a 0x76415183090042 0x1c541098045046e) (w 0xac419f84d1098e 0x4619f824d0726 0x1a41fb80310045 0x16642c9869d0b46))) (q (q (w 0x2942968381018e 0x8430a813d030a 0xa8c184804b00ae 0x1cc022823703b2) (w 0xd941af821b0426 0x19041ec85d50e2a 0x19b433086690c16 0x133426884d50022)) (q (w 0x127425384ab05da 0x1c19f82c5059e 0x1212008c33f0596 0x4f409f80a50bae) (w 0xa8c06e80210272 0x84c11b804503b2 0x133426884c70e2a 0x1c2ea82b1067e))))))))) (q (q (q (q (q (w 0x197400d866306ca 0x127425380110cca 0x4619f82cb058a 0x8400280130271) (w 0x11415180dd00ae 0x131c38a8213046e 0x129c255833f099a 0x9432b84410562)) (q (w 0x1c2ea849d0cb6 0xb1416580110cb2 0x9c3718025067e 0x1c5c3b240058dc6) (w 0x1e002833f006a 0xcfc00382cd004d 0x1ac0904007800a 0x4619f85d50e2e))) (q (q (w 0x441668017054d 0xc9419183010606 0x1274012833f000e 0x17c2002c791000a) (w 0xb2c0174007803e 0x4612582cd058a 0x92c0088127008d 0x463718005067e)) (q (w 0xa8c06e80210d29 0x2d4192871f008a 0x92c16682cb0bba 0x129c3718005067e) (w 0x5540eb4013893a 0x1c2419283230606 0x1b8c002833f0026 0x42400e80a28027)))) (q (q (q (w 0x55c0054017894a 0x1a5400b84ad001a 0xfa41f880110122 0x89c022822f06be) (w 0xb3412582cb0e26 0x4c002833f0e2a 0x1bec016400b8dc6 0x3e408680490882)) (q (w 0x53c02084cd098e 0x2c34a802b0c36 0xfa4113804d008a 0xb2c38a864f0e26) (w 0x92c15882cd059e 0xf43718005067e 0x1b8c00380130022 0xdc4021867e800b))) (q (q (w 0xd7400a803a800f 0x84c09a80070d32 0xb34165871500be 0xcfc36181e90856) (w 0x1d2002c6e3000a 0xcfa003c4cd09aa 0x12da002c005049a 0x2e26a84c70dee)) (q (w 0x185a006c2130e29 0xcb43024011800a 0x5604c80368027 0xa401680330c0d) (w 0x176c2e785270dea 0x3fc0098015090a 0x133426384410022 0x12c03984a7067e))))) (q (q (q (q (w 0xcc27b80288023 0x4431a860b002a 0x1cc002833f09aa 0x31413d40118096) (w 0x19ec01f8009090e 0x14240c2852b0daa 0x1a407d86130a0e 0x514019832d00ae)) (q (w 0x182432f86330cd2 0x135426380110cae 0x1cc2538005099a 0xcc33e40098096) (w 0x19042ff80150882 0x131c004862f0c7e 0x1419f84cd09aa 0x2602580730956))) (q (q (w 0x19b430680ff0659 0x2433586430c6e 0x127400283090096 0xcfc1af80730956) (w 0x17741eb821b0546 0x3436182370e26 0xb3415884a7093a 0x2619f82cb059e)) (q (w 0x1c00581430bf9 0x3840e2861b02fe 0xf5c1f980e502da 0x3c1184007800a) (w 0xcfc1af800d0e2a 0xac424e8441000e 0x24167835f00e6 0x18ac19f82cd094e)))) (q (q (q (w 0x1b7a003c33f059a 0x121c18485db0096 0x19a400681450066 0x198c30480510c66) (w 0x1426684d5098e 0xcfc16782cd0562 0x8dc0ec86928017 0x18f400683650882)) (q (w 0x1c31c863b0c82 0x6400582b10956 0x2416684a706e2 0x1e19f835f00e6) (w 0xcc09985210e05 0x183433380ff028a 0x190c31b865b0cda 0x133426a800b000e))) (q (q (w 0xac4255849d000a 0x64167835f00e6 0xb3425383710012 0xc1408b4005867e) (w 0xcfa002c6e3000a 0x1b8c19f82c50baa 0x1e4419f8765000a 0x1ab2002c7910946)) (q (w 0xc9401c81d703c6 0x1b8c19f80050646 0x600080058f22 0x185c37580050005) (w 0x1035e 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h71 h72 h103 h125
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u69 := (R u103 (R u72 (R u71 Z330 71) 72) 103)
  have u67 := (R u103 (R u72 (R u71 Z333 71) 72) 103)
  have u79 := (R u103 (R u72 (R u71 Z335 71) 72) 103)
  have u87 := (R u103 (R u72 (R u71 Z336 71) 72) 103)
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3963 u23 23) u79 79) u87 87)
  have u17 := (R (R Z3981 u23 23) u87 87)
  have u81 := (R (R Z3982 u23 23) u87 87)
  have u33 := (R (R Z4020 u23 23) u87 87)
  have u97 := (R (R Z4021 u23 23) u87 87)
  have u50 := (R (R Z4026 u23 23) u87 87)
  have u114 := (R (R Z4027 u23 23) u87 87)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have u9 := (R u73 Z406 73)
  have good : Claims4 f s1240926 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R u98 Z1836 98),Z2860,Z3925⟩,⟨Z790,(R u98 Z2148 98),Z3092,Z790⟩,⟨(R (R Z1256 u9 9) u17 17),(R u125 Z2308 125),Z3451,(R (R Z1256 u9 9) u17 17)⟩,⟨Z1507,Z2620,Z3762,Z1507⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u34 Z1917 34),(R (R Z2909 u119 119) u128 128),(R (R Z4025 u23 23) u87 87)⟩,⟨(R u82 Z910 82),Z2196,(R u127 (R u125 Z3161 125) 127),(R u82 Z910 82)⟩,⟨(R u82 Z1329 82),Z2348,Z3572,(R u82 Z1329 82)⟩,⟨Z1546,(R Z2671 u50 50),Z3801,Z1546⟩⟩,⟨⟨Z548,(R u103 Z2039 103),Z2966,Z4063⟩,⟨(R u82 Z1011 82),Z2240,(R u125 Z3212 125),(R u82 Z1011 82)⟩,⟨Z1400,(R u63 (R u15 Z2398 15) 63),Z3633,Z1400⟩,⟨Z1649,Z2706,Z3833,Z1649⟩⟩,⟨⟨Z719,(R (R Z2086 u9 9) u33 33),(R Z3016 u114 114),Z4160⟩,⟨(R u82 Z1115 82),Z2268,(R u63 Z3269 63),(R u82 Z1115 82)⟩,⟨Z1432,(R (R Z2486 u111 111) u128 128),Z3718,Z1432⟩,⟨(R (R Z1769 u33 33) u39 39),Z2768,Z3873,(R (R Z1769 u33 33) u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1860,Z2869,Z3937⟩,⟨Z815,(R u98 Z2158 98),Z3111,Z815⟩,⟨Z1265,(R Z2324 u111 111),Z3463,Z1265⟩,⟨Z1519,(R (R Z2641 u119 119) u123 123),Z3767,Z1519⟩⟩,⟨⟨(R u73 Z486 73),(R u98 Z1938 98),Z2922,(R (R Z4031 u23 23) u87 87)⟩,⟨(R (R (R Z964 u67 67) u81 81) u87 87),(R Z2218 u111 111),(R u127 (R u125 Z3165 125) 127),(R (R (R Z964 u67 67) u81 81) u87 87)⟩,⟨Z1341,Z2359,Z3589,Z1341⟩,⟨(R u63 (R u15 Z1563 15) 63),Z2680,Z3816,(R u63 (R u15 Z1563 15) 63)⟩⟩,⟨⟨Z617,(R u103 Z2043 103),Z2972,Z4127⟩,⟨(R (R Z1044 u17 17) u23 23),Z2253,(R u63 Z3236 63),(R (R Z1044 u17 17) u23 23)⟩,⟨Z1407,Z2450,Z3641,Z1407⟩,⟨(R (R Z1656 u95 95) u128 128),(R Z2721 u61 61),Z3847,(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨(R u15 (R Z745 u7 7) 15),(R u73 Z2094 73),(R u63 Z3024 63),Z4165⟩,⟨Z1200,Z2273,(R u63 Z3273 63),Z1200⟩,⟨Z1438,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3724,Z1438⟩,⟨(R u103 Z1789 103),Z2782,Z3877,(R u103 Z1789 103)⟩⟩⟩,⟨⟨⟨(R u72 (R u71 Z385 71) 72),(R (R Z1875 u33 33) u39 39),Z2881,Z3955⟩,⟨Z819,Z2170,(R (R Z3119 u123 123) u128 128),Z819⟩,⟨(R u18 Z1293 18),Z2332,Z3489,(R u18 Z1293 18)⟩,⟨Z1529,Z2647,Z3784,Z1529⟩⟩,⟨⟨(R u15 Z517 15),Z1955,(R Z2938 u61 61),Z4044⟩,⟨(R u18 Z981 18),Z2223,Z3194,(R u18 Z981 18)⟩,⟨Z1363,Z2368,Z3596,Z1363⟩,⟨Z1606,Z2691,Z3823,Z1606⟩⟩,⟨⟨Z628,Z2051,(R Z2991 u50 50),Z4132⟩,⟨(R u18 Z1077 18),Z2257,(R u63 Z3244 63),(R u18 Z1077 18)⟩,⟨Z1421,Z2459,Z3661,Z1421⟩,⟨(R u98 Z1735 98),(R u125 Z2734 125),Z3859,(R u98 Z1735 98)⟩⟩,⟨⟨(R u15 (R Z750 u7 7) 15),(R u73 Z2106 73),(R u63 Z3031 63),(R u15 (R Z750 u7 7) 15)⟩,⟨(R u72 Z1224 72),Z2283,Z3325,(R u72 Z1224 72)⟩,⟨Z1455,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3738,Z1455⟩,⟨(R u34 Z1801 34),Z2795,Z3882,(R u34 Z1801 34)⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z441 65) 73),(R (R Z1903 u69 69) u97 97),Z2897,(R (R Z4018 u23 23) u87 87)⟩,⟨(R u72 Z823 72),Z2191,(R u127 (R u125 Z3151 125) 127),(R u72 Z823 72)⟩,⟨(R u82 Z1316 82),Z2339,Z3546,(R u82 Z1316 82)⟩,⟨Z1540,Z2656,Z3792,Z1540⟩⟩,⟨⟨(R u15 Z530 15),Z2011,Z2946,Z4059⟩,⟨(R u82 Z998 82),Z2230,(R Z3200 u61 61),(R u82 Z998 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2380,Z3616,(R (R Z1390 u95 95) u123 123)⟩,⟨Z1629,Z2700,Z3829,Z1629⟩⟩,⟨⟨Z674,Z2065,Z3003,Z4156⟩,⟨(R u18 Z1094 18),Z2262,(R u63 Z3265 63),(R u18 Z1094 18)⟩,⟨Z1426,Z2476,Z3690,Z1426⟩,⟨Z1746,Z2755,Z3863,Z1746⟩⟩,⟨⟨(R u15 Z781 15),(R u34 Z2131 34),Z3071,(R u15 Z781 15)⟩,⟨Z1235,(R Z2300 u61 61),Z3335,Z1235⟩,⟨(R Z1473 u61 61),Z2607,Z3758,(R Z1473 u61 61)⟩,⟨(R u34 Z1813 34),(R u63 Z2811 63),Z3886,(R u34 Z1813 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R u98 Z1837 98),Z2862,Z3930⟩,⟨Z793,(R u98 Z2151 98),Z3093,Z793⟩,⟨(R (R Z1259 u9 9) u17 17),(R u125 Z2310 125),Z3458,(R (R Z1259 u9 9) u17 17)⟩,⟨Z1509,Z2623,Z3763,Z1509⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u34 Z1924 34),(R (R Z2910 u119 119) u128 128),(R (R Z4028 u23 23) u87 87)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2198,(R u127 (R u125 Z3162 125) 127),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1332 82),Z2356,Z3574,(R u82 Z1332 82)⟩,⟨Z1548,(R Z2673 u50 50),Z3803,Z1548⟩⟩,⟨⟨(R u73 Z554 73),(R u103 Z2040 103),Z2968,Z4064⟩,⟨Z1023,Z2242,(R Z3229 u128 128),Z1023⟩,⟨Z1401,(R u63 (R u15 Z2401 15) 63),Z3635,Z1401⟩,⟨(R Z1653 u95 95),Z2710,Z3835,(R Z1653 u95 95)⟩⟩,⟨⟨Z720,(R (R Z2088 u9 9) u33 33),(R Z3017 u114 114),Z4162⟩,⟨(R u82 Z1119 82),Z2269,(R u63 Z3270 63),(R u82 Z1119 82)⟩,⟨Z1433,Z2488,Z3719,Z1433⟩,⟨(R u103 Z1777 103),(R Z2776 u50 50),Z3874,(R u103 Z1777 103)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z1862,Z2871,Z3938⟩,⟨Z816,(R u98 Z2160 98),Z3113,Z816⟩,⟨Z1274,Z2329,Z3465,Z1274⟩,⟨Z1520,(R (R Z2642 u119 119) u123 123),Z3769,Z1520⟩⟩,⟨⟨Z497,(R u98 Z1942 98),Z2926,(R (R Z4032 u23 23) u87 87)⟩,⟨(R (R (R Z966 u67 67) u81 81) u87 87),(R (R Z2219 u111 111) u123 123),(R u127 (R u125 Z3166 125) 127),(R (R (R Z966 u67 67) u81 81) u87 87)⟩,⟨Z1342,Z2361,Z3591,Z1342⟩,⟨(R u63 Z1566 63),Z2681,Z3817,(R u63 Z1566 63)⟩⟩,⟨⟨Z618,(R u103 Z2045 103),Z2977,Z4128⟩,⟨(R (R (R Z1070 u69 69) u81 81) u87 87),Z2254,(R u63 Z3241 63),(R (R (R Z1070 u69 69) u81 81) u87 87)⟩,⟨Z1411,Z2453,Z3642,Z1411⟩,⟨(R (R Z1657 u95 95) u128 128),(R Z2722 u61 61),Z3848,(R (R Z1657 u95 95) u128 128)⟩⟩,⟨⟨(R u15 Z747 15),Z2096,(R u63 Z3025 63),Z4166⟩,⟨(R (R Z1203 u8 8) u23 23),Z2275,(R u63 Z3274 63),(R (R Z1203 u8 8) u23 23)⟩,⟨Z1439,Z2525,Z3733,Z1439⟩,⟨(R (R Z1796 u67 67) u97 97),Z2783,Z3879,(R (R Z1796 u67 67) u97 97)⟩⟩⟩,⟨⟨⟨(R u72 (R u71 Z386 71) 72),(R u103 Z1880 103),Z2883,Z3958⟩,⟨(R u72 Z820 72),Z2172,(R (R Z3120 u123 123) u128 128),(R u72 Z820 72)⟩,⟨(R u18 Z1296 18),Z2333,Z3495,(R u18 Z1296 18)⟩,⟨Z1530,Z2652,Z3786,Z1530⟩⟩,⟨⟨(R u15 Z518 15),(R u103 Z1985 103),(R u125 Z2943 125),Z4047⟩,⟨(R u18 Z983 18),Z2224,Z3195,(R u18 Z983 18)⟩,⟨Z1364,Z2369,Z3613,Z1364⟩,⟨Z1618,(R Z2696 u114 114),Z3826,Z1618⟩⟩,⟨⟨(R u15 Z632 15),(R u72 Z2052 72),Z2992,Z4153⟩,⟨(R u18 Z1082 18),Z2258,(R u63 Z3245 63),(R u18 Z1082 18)⟩,⟨Z1423,Z2460,Z3663,Z1423⟩,⟨(R u98 Z1736 98),(R u125 Z2743 125),Z3860,(R u98 Z1736 98)⟩⟩,⟨⟨Z777,Z2117,(R u63 Z3035 63),Z777⟩,⟨(R u72 Z1225 72),Z2294,Z3327,(R u72 Z1225 72)⟩,⟨Z1464,Z2594,Z3739,Z1464⟩,⟨(R u34 Z1802 34),(R Z2801 u114 114),Z3883,(R u34 Z1802 34)⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z443 65) 73),Z1905,Z2898,(R (R Z4019 u23 23) u87 87)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2192,(R u127 (R u125 Z3152 125) 127),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1319 82),Z2341,Z3553,(R u82 Z1319 82)⟩,⟨Z1541,Z2664,Z3793,Z1541⟩⟩,⟨⟨(R u15 Z531 15),Z2025,(R u125 Z2956 125),Z4060⟩,⟨(R u82 Z1000 82),Z2231,(R Z3201 u61 61),(R u82 Z1000 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 Z2385 63),Z3619,(R (R Z1392 u95 95) u123 123)⟩,⟨Z1630,Z2701,Z3830,Z1630⟩⟩,⟨⟨Z694,Z2067,Z3004,Z4157⟩,⟨(R u18 Z1095 18),Z2265,(R u63 Z3266 63),(R u18 Z1095 18)⟩,⟨Z1427,(R (R Z2482 u111 111) u128 128),Z3697,Z1427⟩,⟨Z1754,Z2757,Z3864,Z1754⟩⟩,⟨⟨(R u15 Z783 15),(R u34 Z2132 34),Z3073,(R u15 Z783 15)⟩,⟨Z1236,(R Z2301 u61 61),Z3337,Z1236⟩,⟨(R Z1494 u95 95),Z2615,Z3759,(R Z1494 u95 95)⟩,⟨(R u98 Z1826 98),(R u63 Z2817 63),(R (R Z3922 u23 23) u87 87),(R u98 Z1826 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R u98 Z1839 98),Z2863,Z3934⟩,⟨Z796,(R u98 Z2154 98),Z3094,Z796⟩,⟨Z1262,(R u125 Z2319 125),Z3460,Z1262⟩,⟨Z1510,Z2624,Z3764,Z1510⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u98 Z1936 98),Z2912,(R (R Z4029 u23 23) u87 87)⟩,⟨Z917,Z2205,(R u127 (R u125 Z3163 125) 127),Z917⟩,⟨(R u82 Z1334 82),Z2357,Z3575,(R u82 Z1334 82)⟩,⟨Z1551,Z2678,Z3806,Z1551⟩⟩,⟨⟨Z598,(R u103 (R u72 Z2041 72) 103),Z2969,Z4077⟩,⟨Z1032,Z2250,(R u63 Z3233 63),Z1032⟩,⟨Z1404,Z2446,Z3637,Z1404⟩,⟨(R (R Z1654 u95 95) u128 128),Z2712,Z3837,(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨Z722,Z2091,(R u63 Z3019 63),Z4163⟩,⟨(R u82 Z1120 82),Z2270,(R u63 Z3271 63),(R u82 Z1120 82)⟩,⟨Z1436,Z2499,Z3721,Z1436⟩,⟨(R u103 Z1778 103),(R Z2779 u50 50),Z3875,(R u103 Z1778 103)⟩⟩⟩,⟨⟨⟨(R u72 Z287 72),Z1872,Z2872,Z3939⟩,⟨(R u72 Z817 72),(R u98 Z2163 98),Z3117,(R u72 Z817 72)⟩,⟨(R u73 Z1277 73),Z2330,Z3467,(R u73 Z1277 73)⟩,⟨Z1527,(R (R Z2645 u119 119) u123 123),Z3773,Z1527⟩⟩,⟨⟨Z498,(R u98 Z1943 98),(R Z2933 u61 61),(R (R Z4033 u23 23) u87 87)⟩,⟨(R u18 Z972 18),(R (R Z2221 u111 111) u123 123),(R u125 Z3175 125),(R u18 Z972 18)⟩,⟨Z1344,Z2363,Z3594,Z1344⟩,⟨(R u63 (R u15 Z1569 15) 63),Z2682,Z3818,(R u63 (R u15 Z1569 15) 63)⟩⟩,⟨⟨(R u15 Z621 15),(R u103 (R u72 Z2046 72) 103),Z2978,Z4130⟩,⟨(R (R (R Z1072 u69 69) u81 81) u87 87),Z2255,(R u63 Z3242 63),(R (R (R Z1072 u69 69) u81 81) u87 87)⟩,⟨Z1412,Z2456,Z3644,Z1412⟩,⟨(R u34 Z1719 34),(R Z2724 u61 61),Z3854,(R u34 Z1719 34)⟩⟩,⟨⟨(R u15 (R Z748 u7 7) 15),Z2102,(R u63 Z3029 63),Z4167⟩,⟨(R u72 Z1222 72),Z2276,Z3317,(R u72 Z1222 72)⟩,⟨Z1444,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3735,Z1444⟩,⟨Z1799,Z2793,Z3880,Z1799⟩⟩⟩,⟨⟨⟨(R u72 (R u71 Z387 71) 72),(R u103 Z1881 103),Z2884,Z3959⟩,⟨(R u72 Z821 72),Z2179,(R (R Z3122 u123 123) u128 128),(R u72 Z821 72)⟩,⟨(R u18 Z1297 18),Z2335,Z3496,(R u18 Z1297 18)⟩,⟨Z1538,Z2653,Z3787,Z1538⟩⟩,⟨⟨(R u15 Z519 15),(R u103 (R u71 Z1997 71) 103),(R u125 Z2944 125),Z4048⟩,⟨(R u18 Z985 18),Z2228,(R Z3198 u61 61),(R u18 Z985 18)⟩,⟨Z1366,Z2370,Z3614,Z1366⟩,⟨Z1620,(R Z2697 u114 114),Z3827,Z1620⟩⟩,⟨⟨(R u15 Z634 15),Z2054,Z2994,Z4154⟩,⟨(R u18 Z1083 18),Z2259,(R u63 Z3246 63),(R u18 Z1083 18)⟩,⟨Z1424,Z2461,Z3665,Z1424⟩,⟨(R u98 Z1739 98),(R Z2749 u119 119),Z3861,(R u98 Z1739 98)⟩⟩,⟨⟨(R u15 Z778 15),(R u34 Z2119 34),(R u63 Z3036 63),(R u15 Z778 15)⟩,⟨Z1226,(R Z2297 u61 61),Z3328,Z1226⟩,⟨(R Z1470 u61 61),Z2595,Z3741,(R Z1470 u61 61)⟩,⟨(R u34 Z1810 34),(R Z2804 u114 114),Z3884,(R u34 Z1810 34)⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z446 65) 73),(R u34 Z1906 34),(R (R Z2906 u119 119) u128 128),(R (R Z4023 u23 23) u87 87)⟩,⟨(R u82 Z906 82),Z2193,(R u127 (R u125 Z3153 125) 127),(R u82 Z906 82)⟩,⟨(R u82 Z1323 82),Z2343,Z3560,(R u82 Z1323 82)⟩,⟨Z1542,Z2665,Z3794,Z1542⟩⟩,⟨⟨Z532,Z2028,(R Z2962 u123 123),Z4061⟩,⟨(R u82 Z1007 82),Z2232,(R Z3202 u61 61),(R u82 Z1007 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z2388 63),Z3620,(R (R Z1393 u95 95) u123 123)⟩,⟨Z1631,Z2703,Z3831,Z1631⟩⟩,⟨⟨Z695,Z2070,Z3007,Z4158⟩,⟨(R u82 Z1103 82),Z2266,(R u63 Z3267 63),(R u82 Z1103 82)⟩,⟨Z1429,(R (R Z2484 u111 111) u128 128),Z3704,Z1429⟩,⟨Z1766,Z2762,Z3866,Z1766⟩⟩,⟨⟨(R u15 Z784 15),(R u34 Z2137 34),Z3075,(R u15 Z784 15)⟩,⟨Z1242,(R Z2302 u61 61),Z3339,Z1242⟩,⟨Z1500,Z2616,Z3760,Z1500⟩,⟨(R u98 Z1827 98),(R (R Z2829 u23 23) u39 39),Z3923,(R u98 Z1827 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z1852,Z2865,Z3935⟩,⟨(R u72 Z814 72),(R u98 Z2157 98),Z3096,(R u72 Z814 72)⟩,⟨(R u73 Z1264 73),(R u125 Z2322 125),Z3462,(R u73 Z1264 73)⟩,⟨Z1516,Z2630,Z3765,Z1516⟩⟩,⟨⟨(R u73 Z455 73),(R u98 Z1937 98),Z2921,(R (R Z4030 u23 23) u87 87)⟩,⟨Z952,(R (R Z2217 u111 111) u123 123),(R u127 (R u125 Z3164 125) 127),Z952⟩,⟨Z1337,Z2358,Z3579,Z1337⟩,⟨(R u63 Z1557 63),Z2679,Z3810,(R u63 Z1557 63)⟩⟩,⟨⟨Z615,(R u103 Z2042 103),Z2971,Z4114⟩,⟨Z1043,Z2252,(R u63 Z3235 63),Z1043⟩,⟨Z1406,Z2448,Z3639,Z1406⟩,⟨(R (R Z1655 u95 95) u128 128),Z2716,Z3840,(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨(R u15 Z725 15),Z2093,(R u63 Z3023 63),Z4164⟩,⟨Z1182,Z2271,(R u63 Z3272 63),Z1182⟩,⟨Z1437,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3722,Z1437⟩,⟨Z1780,Z2781,Z3876,Z1780⟩⟩⟩,⟨⟨⟨(R u72 (R u71 Z381 71) 72),(R (R Z1874 u33 33) u39 39),Z2880,(R (R Z3943 u23 23) u87 87)⟩,⟨(R u72 Z818 72),Z2166,(R (R Z3118 u123 123) u128 128),(R u72 Z818 72)⟩,⟨Z1288,Z2331,Z3488,Z1288⟩,⟨Z1528,(R (R Z2646 u119 119) u123 123),Z3774,Z1528⟩⟩,⟨⟨Z512,(R u98 Z1948 98),(R Z2934 u61 61),Z4034⟩,⟨(R u18 Z974 18),(R (R Z2222 u111 111) u123 123),Z3177,(R u18 Z974 18)⟩,⟨Z1355,Z2367,Z3595,Z1355⟩,⟨(R u63 (R u15 Z1572 15) 63),Z2690,Z3820,(R u63 (R u15 Z1572 15) 63)⟩⟩,⟨⟨(R u15 Z622 15),(R u103 (R u72 Z2047 72) 103),(R Z2989 u50 50),Z4131⟩,⟨Z1076,Z2256,(R u63 Z3243 63),Z1076⟩,⟨Z1413,Z2458,Z3651,Z1413⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2726 u61 61),Z3858,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R u15 (R Z749 u7 7) 15),(R u73 Z2103 73),(R u63 Z3030 63),(R u15 (R Z749 u7 7) 15)⟩,⟨Z1223,Z2281,Z3318,Z1223⟩,⟨Z1453,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3737,Z1453⟩,⟨(R u34 Z1800 34),Z2794,Z3881,(R u34 Z1800 34)⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z440 65) 73),(R u103 Z1892 103),Z2885,(R (R Z4017 u23 23) u87 87)⟩,⟨Z822,Z2186,(R Z3123 u128 128),Z822⟩,⟨(R u18 Z1306 18),Z2338,Z3517,(R u18 Z1306 18)⟩,⟨Z1539,Z2655,Z3789,Z1539⟩⟩,⟨⟨Z522,(R (R (R u103 Z2005 103) u111 111) u119 119),(R u125 Z2945 125),Z4049⟩,⟨(R u82 Z997 82),Z2229,(R Z3199 u61 61),(R u82 Z997 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2371,Z3615,(R (R Z1389 u95 95) u123 123)⟩,⟨Z1628,(R Z2699 u114 114),Z3828,Z1628⟩⟩,⟨⟨(R u73 Z651 73),Z2064,Z2995,Z4155⟩,⟨(R u18 Z1087 18),Z2261,(R u63 (R Z3247 u61 61) 63),(R u18 Z1087 18)⟩,⟨Z1425,Z2474,Z3670,Z1425⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2753,Z3862,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R u15 Z780 15),(R u34 Z2126 34),(R u63 Z3037 63),(R u15 Z780 15)⟩,⟨(R u72 Z1228 72),(R Z2299 u61 61),Z3333,(R u72 Z1228 72)⟩,⟨(R Z1471 u61 61),Z2606,Z3756,(R Z1471 u61 61)⟩,⟨(R u34 Z1811 34),(R u63 Z2808 63),Z3885,(R u34 Z1811 34)⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z447 65) 73),(R u34 Z1911 34),(R (R Z2907 u119 119) u128 128),(R (R Z4024 u23 23) u87 87)⟩,⟨(R u82 Z907 82),Z2195,(R u127 (R u125 Z3154 125) 127),(R u82 Z907 82)⟩,⟨(R u82 Z1325 82),Z2345,Z3561,(R u82 Z1325 82)⟩,⟨Z1545,(R Z2670 u50 50),Z3799,Z1545⟩⟩,⟨⟨(R u73 Z542 73),(R (R Z2034 u8 8) u39 39),Z2965,Z4062⟩,⟨(R u82 Z1009 82),Z2233,(R u125 Z3208 125),(R u82 Z1009 82)⟩,⟨Z1394,(R u63 (R u15 Z2392 15) 63),Z3632,Z1394⟩,⟨Z1646,Z2704,Z3832,Z1646⟩⟩,⟨⟨Z718,Z2076,(R Z3015 u114 114),Z4159⟩,⟨(R u82 Z1113 82),Z2267,(R u63 Z3268 63),(R u82 Z1113 82)⟩,⟨Z1430,(R (R Z2485 u111 111) u128 128),Z3716,Z1430⟩,⟨(R (R Z1768 u33 33) u39 39),Z2767,Z3868,(R (R Z1768 u33 33) u39 39)⟩⟩,⟨⟨(R u15 Z787 15),(R u98 Z2145 98),Z3085,(R u15 Z787 15)⟩,⟨Z1248,Z2307,Z3341,Z1248⟩,⟨Z1504,Z2619,Z3761,Z1504⟩,⟨(R u98 Z1828 98),Z2859,Z3924,(R u98 Z1828 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
