import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
import Mathlib
namespace Q7.Orbit003456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 20, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 20, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit003456
namespace Q7.Orbit003456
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
    (ports : Ports p a b c d e len = [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit003456
namespace Cert003456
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
end Cert003456
namespace Cert003456
open Q7.Orbit003456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 20, 36, 56]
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
end Cert003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 36 56 = [0, 0, 3, 4, 5, 6] := by decide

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
end Q7.Orbit003456

namespace Q7.Orbit003456
open Cert003456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit003456


open Q7.Orbit003456 Cert003456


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
private def s1011682 : Store4 := (node (node (node (node (node (node (lf 141838207991812) (lf 3277077) (lf 141838207991812) (lf 141838207991812)) (node (lf 127004935774343) (lf 139653412798566) (lf 127004935774343) (lf 127004935774343)) (lf 40136939708425) (lf 1908841)) (node (node (lf 95118293082253) (lf 3260753) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849681) (lf 132506252353681) (lf 1144046262788341934)) (node (node (lf 1237015) (lf 3506557) (lf 1237015) (lf 1237015)) (lf 66524816023593) (lf 16711884953) (lf 113643749955258445950943288)) (node (node (lf 8191210140627843072142) (lf 139648580960286) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 17114341567) (lf 53332689952801) (lf 70927023841401))) (node (node (node (lf 11074183301) (lf 3211559) (lf 11074183301) (lf 11074183301)) (lf 57727649128457) (lf 8560262142083443769540) (lf 57731139051561)) (node (node (lf 7674566190327676371080) (lf 3342687) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1466515) (lf 102762089264516544363790356) (lf 9445818464107209818288)) (node (node (lf 84628054144109948558278664) (lf 116557896908816) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 136901614280873) (lf 1810525) (lf 1153058409375531192)) (node (node (lf 53330676293657) (lf 126455917625396) (lf 53330676293657) (lf 53330676293657)) (lf 96718788228421268019740704) (lf 141302345490641) (lf 70926621089889))) (node (node (node (lf 11208417415) (lf 3391797) (lf 11208417415) (lf 11208417415)) (lf 1433773) (lf 13758931085) (lf 132506789388489)) (node (node (lf 7748434236364146507923) (lf 3424615) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103916265447573) (lf 14967054535) (lf 2056371)) (node (node (lf 102815008792731) (lf 126454038577176) (lf 102815008792731) (lf 102815008792731)) (lf 68723839311901) (lf 123709890863261) (lf 141304224768221)) (node (node (lf 123708011454621) (lf 116561655005256) (lf 123708011454621) (lf 123708011454621)) (lf 9445602263833815416992) (lf 13134604255219358924836) (lf 141304224751809))) (node (node (node (lf 84122371432581) (lf 3440961) (lf 84122371432581) (lf 84122371432581)) (lf 16040468655) (lf 62127843385361) (lf 139104396091565)) (node (node (lf 99516339626131) (lf 3277175) (lf 99516339626131) (lf 99516339626131)) (lf 12819259559) (lf 66526426865737) (lf 16980582645)) (node (node (lf 8117414157133615890572) (lf 131951865233436) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 103915996946589) (lf 15101321423) (lf 14093889002893308837950)) (node (node (lf 125906229469349) (lf 125359358771296) (lf 125906229469349) (lf 125906229469349)) (lf 954875284611965060) (lf 1612353544764842022) (lf 3293443)))) (node (node (node (node (lf 9798992004) (lf 3424537) (lf 9798992004) (lf 9798992004)) (node (lf 1035923583082487942) (lf 2080894) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 99135754527527676485877828) (lf 57731273498665)) (node (node (lf 112710479093893) (lf 3277139) (lf 112710479093893) (lf 112710479093893)) (lf 132504104607917) (lf 1728595) (lf 1657395039200673872)) (node (node (lf 10268893331) (lf 3408255) (lf 10268893331) (lf 10268893331)) (lf 12416622761) (lf 136903762026649) (lf 113643749955257345633878072)) (node (node (lf 35736342749213) (lf 116559507521576) (lf 35736342749213) (lf 35736342749213)) (lf 12819325087) (lf 70925010313249) (lf 70927023808625))) (node (node (node (lf 1543577607) (lf 3408169) (lf 1543577607) (lf 1543577607)) (lf 89464347826474012186542088) (lf 8560262142083443769480) (lf 66527500509225)) (node (node (lf 7674638256168252833928) (lf 3473761) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 33538661834773) (lf 102762974726248130400518164) (lf 958547)) (node (node (lf 84628054252200188107194376) (lf 136349106503696) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 9150449853405299277976) (lf 68725718556701) (lf 17114816731)) (node (node (lf 106113677910173) (lf 138550545711156) (lf 106113677910173) (lf 106113677910173)) (lf 141300197744829) (lf 123709890896033) (lf 141304359002361))) (node (node (node (lf 1122313) (lf 3522869) (lf 1122313) (lf 1122313)) (lf 11879686309) (lf 14027448519) (lf 128108474212521)) (node (node (lf 46730922074131) (lf 3285391) (lf 46730922074131) (lf 46730922074131)) (lf 6936804533563976614036) (lf 14967005335) (lf 1126034062429536434)) (node (node (lf 981886983952621714) (lf 138548666662936) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115557187765) (lf 139103053717661) (lf 141304224653501)) (node (node (lf 8264866511433774596240) (lf 131954818023496) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 55530236715013) (lf 125909316706469) (lf 141303956250849))) (node (node (node (lf 92919001391241) (lf 3195205) (lf 92919001391241) (lf 92919001391241)) (lf 16040583343) (lf 132505178595529) (lf 130307497500845)) (node (node (lf 99516339658901) (lf 3424633) (lf 99516339658901) (lf 99516339658901)) (lf 104465954128022) (lf 53332287234073) (lf 16980549861)) (node (node (lf 52231030431767) (lf 92369580261406) (lf 52231030431767) (lf 52231030431767)) (lf 9298023808194401632412) (lf 123710025097375) (lf 141304358985919)) (node (node (lf 125905692565637) (lf 138553498501216) (lf 125905692565637) (lf 125905692565637)) (lf 1630279) (lf 1612353544697462822) (lf 3449251)))) (node (node (node (node (lf 4630814725) (lf 3277083) (lf 4630814725) (lf 4630814725)) (node (lf 31339370061863) (lf 138555109113976) (lf 31339370061863) (lf 31339370061863)) (lf 99135754527527676485861384) (lf 66527500755017)) (node (node (lf 96217938927759) (lf 3490133) (lf 96217938927759) (lf 96217938927759)) (lf 7084346957107568115856) (lf 14698586323) (lf 132507192107241)) (node (node (lf 10268893319) (lf 3539327) (lf 10268893319) (lf 10268893319)) (lf 12953526425) (lf 136903761928345) (lf 136905641238745)) (node (node (lf 53328528793617) (lf 131952670539816) (lf 53328528793617) (lf 53328528793617)) (lf 17114325151) (lf 106390194929471084095471648) (lf 70927023743041))) (node (node (node (lf 2617368583) (lf 3522857) (lf 2617368583) (lf 2617368583)) (lf 101716168335525) (lf 1794255) (lf 128108608659625)) (node (node (lf 1812127763) (lf 3375461) (lf 1812127763) (lf 1812127763)) (lf 93089501971846011145191444) (lf 8117540287063797563540) (lf 679987)) (node (node (lf 119309428007061) (lf 86871619387416) (lf 119309428007061) (lf 119309428007061)) (lf 12819325083) (lf 139103322218715) (lf 2072701)) (node (node (lf 106113677910161) (lf 123158187999296) (lf 106113677910161) (lf 106113677910161)) (lf 106115557105825) (lf 9445746397716005126304) (lf 141304358969585))) (node (node (node (lf 40133852209157) (lf 3277117) (lf 40133852209157) (lf 40133852209157)) (lf 12684992677) (lf 14966972615) (lf 136904835670185)) (node (node (lf 29138736029701) (lf 3457393) (lf 29138736029701) (lf 29138736029701)) (lf 9002857884217955877012) (lf 122060287918230) (lf 8121131093)) (node (node (lf 88521223397525) (lf 98966515908636) (lf 88521223397525) (lf 88521223397525)) (lf 139100906021045) (lf 9298167940976811278492) (lf 9445872513899808129212)) (node (node (lf 55528894308389) (lf 123159530176596) (lf 55528894308389) (lf 55528894308389)) (lf 125907840344261) (lf 9003074085041039229124) (lf 9482770506747171700960))) (node (node (node (lf 7379454313395251101828) (lf 3342663) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 62126769446953) (lf 123709085556937) (lf 1135037413527748780)) (node (node (lf 117110136316053) (lf 3539321) (lf 117110136316053) (lf 117110136316053)) (lf 1515577) (lf 14564368585) (lf 16443547829)) (node (node (lf 105014166282395) (lf 116558836432926) (lf 105014166282395) (lf 105014166282395)) (lf 174826644299806) (lf 140202699612319) (lf 140204578693311)) (node (node (lf 1026915284316102788) (lf 131956697071716) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 127007486189767) (lf 128108608413863) (lf 3383707)))) (node (node (node (node (lf 13221568645) (lf 3359007) (lf 13221568645) (lf 13221568645)) (lf 31339370061861) (lf 119311039013063) (lf 62129454227529)) (node (node (lf 1187857) (lf 3162463) (lf 1187857) (lf 1187857)) (lf 1482931) (lf 1744981) (lf 141303419314353)) (node (node (lf 10671546503) (lf 92368640737296) (lf 10671546503) (lf 10671546503)) (lf 16711622809) (lf 14832853147) (lf 1153058410180968664)) (node (node (lf 53328528777241) (lf 109963242962996) (lf 53328528777241) (lf 53328528777241)) (lf 35738356260897) (lf 123710025212065) (lf 70926889590849))) (node (node (node (lf 11208302727) (lf 3260721) (lf 11208302727) (lf 11208302727)) (lf 8560118009301034123428) (lf 15906513101) (lf 136904835915977)) (node (node (lf 10403094675) (lf 3506533) (lf 10403094675) (lf 10403094675)) (lf 93091568025196665124454420) (lf 9003002018649834291348) (lf 2007251)) (node (node (lf 7969822190145161560200) (lf 109961363914776) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9224227824150620029082) (lf 123709890928845) (lf 1711438235534327868)) (node (node (lf 106113677893785) (lf 131954281152576) (lf 106113677893785) (lf 106113677893785)) (lf 9445602264933595545776) (lf 15436906723) (lf 141304358904001))) (node (node (node (lf 40134926082057) (lf 3326271) (lf 40134926082057) (lf 40134926082057)) (lf 15906349229) (lf 8781650092566125265038) (lf 139104396091621)) (node (node (lf 83418980840616371454885892) (lf 3359091) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12416606359) (lf 1777753) (lf 8389566517)) (node (node (lf 121506840682645) (lf 123155772080156) (lf 121506840682645) (lf 121506840682645)) (lf 139101174472885) (lf 192422991364191) (lf 1720445434923499614)) (node (node (lf 99517413531813) (lf 131955623329876) (lf 99517413531813) (lf 99517413531813)) (lf 125908377247941) (lf 9003074083391570215076) (lf 3195139))) (node (node (node (lf 147335631970308) (lf 3490121) (lf 147335631970308) (lf 147335631970308)) (lf 106114751783081) (lf 123709085556881) (lf 140203907735759)) (node (node (lf 117110136283269) (lf 3391869) (lf 117110136283269) (lf 117110136283269)) (lf 31339638497305) (lf 16711950553) (lf 8523800679)) (node (node (lf 105014032031887) (lf 1294366) (lf 105014032031887) (lf 105014032031887)) (lf 106115691405471) (lf 9371954918371161129118) (lf 1153061709118423230)) (node (node (lf 11745435815) (lf 1884262) (lf 11745435815) (lf 11745435815)) (lf 15503777927) (lf 1071984270166999206) (lf 3326221))))) (node (node (node (node (node (lf 1106053) (lf 3277079) (lf 1106053) (lf 1106053)) (node (lf 11745419399) (lf 1966192) (lf 11745419399) (lf 11745419399)) (lf 57729259986953) (lf 62129454243941)) (node (node (lf 112710479126669) (lf 3342673) (lf 112710479126669) (lf 112710479126669)) (lf 106114751766697) (lf 8855446076609906966728) (lf 1080995317645164718)) (node (node (lf 17044108140563) (lf 3539325) (lf 17044108140563) (lf 17044108140563)) (lf 66524816023577) (lf 123709622493385) (lf 113643749955258445950812216)) (node (node (lf 8191210140077751713934) (lf 98967321215016) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 106115691307167) (lf 53332555800609) (lf 70927023841393))) (node (node (node (lf 13221666949) (lf 3260711) (lf 13221666949) (lf 13221666949)) (lf 89462576903014139050622984) (lf 7969930299079227113608) (lf 66528037642313)) (node (node (lf 7674638247921714299016) (lf 3375457) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12550824083) (lf 102762974726248130400632852) (lf 9445818464106941382832)) (node (node (lf 84628054252200188107210772) (lf 123154966773776) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136901614280857) (lf 68725987057749) (lf 17114833147)) (node (node (lf 53330676293649) (lf 1474612) (lf 53330676293649) (lf 53330676293649)) (lf 96718788228420168508112928) (lf 123710025113761) (lf 70926621089857))) (node (node (node (lf 13355901063) (lf 3424565) (lf 13355901063) (lf 13355901063)) (lf 1532077) (lf 15906611405) (lf 132506789388457)) (node (node (lf 1220629) (lf 3457383) (lf 1220629) (lf 1220629)) (lf 134702591025317) (lf 14967054487) (lf 1859795)) (node (node (lf 120407194837147) (lf 1245208) (lf 120407194837147) (lf 120407194837147)) (lf 68723570810909) (lf 139103322218653) (lf 141304224768189)) (node (node (lf 123705863905425) (lf 123158724870216) (lf 123705863905425) (lf 123705863905425)) (lf 1613893) (lf 1603345245796859940) (lf 141304224686305))) (node (node (node (lf 110510650499205) (lf 3506497) (lf 110510650499205) (lf 110510650499205)) (lf 12819226791) (lf 62128917192721) (lf 132507057627309)) (node (node (lf 117108525670547) (lf 3309943) (lf 117108525670547) (lf 117108525670547)) (lf 12819259543) (lf 48933972287513) (lf 16712114405)) (node (node (lf 1302559) (lf 136349911810076) (lf 1302559) (lf 1302559)) (lf 139100905971885) (lf 17114603743) (lf 1720444884563509310)) (node (node (lf 125905424130181) (lf 1835104) (lf 125905424130181) (lf 125905424130181)) (lf 1026932878649892996) (lf 1612345848116068390) (lf 3326211)))) (node (node (node (node (lf 1089541) (lf 3473689) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 136355548954736) (lf 1384489) (lf 1384489)) (lf 99135164195684672269221896) (lf 66528037642343)) (node (node (lf 112711552966797) (lf 3391829) (lf 112711552966797) (lf 112711552966797)) (lf 132503030833297) (lf 5704933395) (lf 1657395039200673840)) (node (node (lf 10268893331) (lf 3441023) (lf 10268893331) (lf 10268893331)) (lf 12416622745) (lf 136904298930377) (lf 141303956283625)) (node (node (lf 53328528793629) (lf 123156577386536) (lf 53328528793629) (lf 53328528793629)) (lf 17114325179) (lf 106390194929471084095537232) (lf 70927023808609))) (node (node (node (lf 2617319431) (lf 3424553) (lf 2617319431) (lf 2617319431)) (lf 89464347826477860678582280) (lf 8560262142083443753096) (lf 132506789404901)) (node (node (lf 1204243) (lf 3490145) (lf 1204243) (lf 1204243)) (lf 29140480991253) (lf 117112149942421) (lf 958515)) (node (node (lf 88520954929301) (lf 138548129792016) (lf 88520954929301) (lf 88520954929301)) (lf 12819341499) (lf 1567320846489067548) (lf 17114816699)) (node (node (lf 123705863954589) (lf 139650057355316) (lf 123705863954589) (lf 123705863954589)) (lf 141300197744817) (lf 9445746397716005191888) (lf 141304359002353))) (node (node (node (lf 22541666164743) (lf 3178813) (lf 22541666164743) (lf 22541666164743)) (lf 12685025453) (lf 14966989007) (lf 136905372803273)) (node (node (lf 15944596496389) (lf 3375473) (lf 15944596496389) (lf 15944596496389)) (lf 9002857885867424759972) (lf 14161600663) (lf 2007157)) (node (node (lf 51131384569877) (lf 139648178307096) (lf 51131384569877) (lf 51131384569877)) (lf 106115557187741) (lf 139103053652125) (lf 9445872513900345131228)) (node (node (lf 8265006124671624773784) (lf 136352864600136) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 55531042021381) (lf 130307766132933) (lf 141303956250817))) (node (node (node (lf 110511187435657) (lf 3342661) (lf 110511187435657) (lf 110511187435657)) (lf 8781505959783715618958) (lf 132506252353743) (lf 139104127393965)) (node (node (lf 117108525703317) (lf 3449251) (lf 117108525703317) (lf 117108525703317)) (lf 101167016493206) (lf 66526963769369) (lf 16980549845)) (node (node (lf 86441664234464075638292494) (lf 98966650126366) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 9298010295745849426076) (lf 140202833862815) (lf 141304358887647)) (node (node (lf 125906229436549) (lf 139653010145376) (lf 125906229436549) (lf 125906229436549)) (lf 56629748359175) (lf 128108608643271) (lf 3482023)))) (node (node (node (node (lf 9463472261) (lf 3293467) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663433) (lf 139654620758136) (lf 26940786663433) (lf 26940786663433)) (lf 119310502125765) (lf 66527500754985)) (node (node (lf 113810124972175) (lf 3539285) (lf 113810124972175) (lf 113810124972175)) (lf 8855301943827497320616) (lf 1794259) (lf 132507192107185)) (node (node (lf 1253527) (lf 83572547584016) (lf 1253527) (lf 1253527)) (lf 16711688377) (lf 9150593986187708924056) (lf 136905641107641)) (node (node (lf 53330676293663) (lf 138549740404776) (lf 53330676293663) (lf 53330676293663)) (lf 9371810785588751483038) (lf 106390194929471083827036192) (lf 70927023611969))) (node (node (node (lf 2617434119) (lf 3178801) (lf 2617434119) (lf 2617434119)) (lf 101716705222823) (lf 14631420108) (lf 136905372803303)) (node (node (lf 3422740499) (lf 3391845) (lf 3422740499) (lf 3422740499)) (lf 93091568025198314593337380) (lf 9003002018649834406036) (lf 1666396741098422322)) (node (node (lf 7969822190145161576596) (lf 92369177608216) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 16845889723) (lf 139103053766869) (lf 1711438235534524508)) (node (node (lf 123705863954577) (lf 125357211287616) (lf 123705863954577) (lf 123705863954577)) (lf 141300197728433) (lf 9445746397715736690848) (lf 141304358969569))) (node (node (node (lf 22541666230281) (lf 3309885) (lf 22541666230281) (lf 22541666230281)) (lf 11611185293) (lf 16040714439) (lf 9150666052579048063144)) (node (node (lf 46730922074117) (lf 3482023) (lf 46730922074117) (lf 46730922074117)) (lf 9002857885867424645268) (lf 118761350283414) (lf 8121131061)) (node (node (lf 88521223397517) (lf 105563585773596) (lf 88521223397517) (lf 88521223397517)) (lf 139100906021021) (lf 9298154428528259072156) (lf 9335178535360133824700)) (node (node (lf 55528088969221) (lf 125358553464916) (lf 55528088969221) (lf 55528088969221)) (lf 125908377215173) (lf 9003074085041039229092) (lf 9482770506746634698944))) (node (node (node (lf 7379454317793297612932) (lf 3408201) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 62125695639569) (lf 132505178579145) (lf 140203907735783)) (node (node (lf 99516339626117) (lf 3187075) (lf 99516339626117) (lf 99516339626117)) (lf 35737953542185) (lf 16711885013) (lf 16443416757)) (node (node (lf 105014166282383) (lf 123155906297886) (lf 105014166282383) (lf 105014166282383)) (lf 174830805057599) (lf 17114587343) (lf 140203773386943)) (node (node (lf 1368103) (lf 136354743648356) (lf 1368103) (lf 1368103)) (lf 15503794375) (lf 127008828350631) (lf 3195149)))) (node (node (node (node (lf 10000375941) (lf 3522847) (lf 10000375941) (lf 10000375941)) (lf 26940786647049) (lf 128107132035271) (lf 62129454227497)) (node (node (lf 82209907356971112272592904) (lf 3211615) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 12550840499) (lf 51132995625029) (lf 9445818464107210014928)) (node (node (lf 1302679) (lf 98965710602256) (lf 1302679) (lf 1302679)) (lf 106115288703145) (lf 16846151899) (lf 1153058410180968632)) (node (node (lf 53330676293661) (lf 116560312827956) (lf 53330676293661) (lf 53330676293661)) (lf 70922862583857) (lf 123710025179345) (lf 70926889525345))) (node (node (node (lf 13355786375) (lf 3162419) (lf 13355786375) (lf 13355786375)) (lf 8560118005452542083208) (lf 14027432077) (lf 136904835915945)) (node (node (lf 12013707411) (lf 3539301) (lf 12013707411) (lf 12013707411)) (lf 93091568025198314593222676) (lf 14967054547) (lf 2007219)) (node (node (lf 155033018785810) (lf 116558433779736) (lf 155033018785810) (lf 155033018785810)) (lf 1548349) (lf 139103322218709) (lf 1711436585662906428)) (node (node (lf 123705863938201) (lf 136352327729216) (lf 123705863938201) (lf 123705863938201)) (lf 9445602264933595545760) (lf 1876069) (lf 141304358772929))) (node (node (node (lf 84122371432583) (lf 3350935) (lf 84122371432583) (lf 84122371432583)) (lf 8707709976289488437388) (lf 1712209) (lf 132507057823949)) (node (node (lf 86321931657363) (lf 3391859) (lf 86321931657363) (lf 86321931657363)) (lf 12819308711) (lf 53332287332425) (lf 7852564565)) (node (node (lf 8117414157133615939732) (lf 125354795368476) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557073053) (lf 192420978090014) (lf 1720445434923499582)) (node (node (lf 95119098552453) (lf 136353669906516) (lf 95119098552453) (lf 95119098552453)) (lf 117111747289221) (lf 9003074085041038983332) (lf 3227907))) (node (node (node (lf 147336437276676) (lf 3539273) (lf 147336437276676) (lf 147336437276676)) (lf 132503030849705) (lf 132506252353737) (lf 140203907735727)) (node (node (lf 7822122132367603810436) (lf 3416479) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 66524279119913) (lf 15101272217) (lf 1684415537923154022)) (node (node (lf 122608365592731) (lf 131951999451166) (lf 122608365592731) (lf 122608365592731)) (lf 140200686117051) (lf 1843297) (lf 1153061708313116862)) (node (node (lf 127005338443943) (lf 131956831289446) (lf 127005338443943) (lf 127005338443943)) (lf 1035941177416278150) (lf 1044962122311188646) (lf 3162383))))) (node (node (node (node (node (lf 1204357) (lf 3375385) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 2031736) (lf 15503581351) (lf 15503581351)) (lf 57729796874309) (lf 66527500755045)) (node (node (lf 112711552868493) (lf 3162451) (lf 112711552868493) (lf 112711552868493)) (lf 132503030833321) (lf 8265082710607389065360) (lf 1144046262788145326)) (node (node (lf 17044108140551) (lf 3359103) (lf 17044108140551) (lf 17044108140551)) (lf 66524279021593) (lf 136904298930389) (lf 113643491687329514818043960)) (node (node (lf 1318945) (lf 105564391079976) (lf 1318945) (lf 1318945)) (lf 140200686117039) (lf 70925010313297) (lf 70927023841377))) (node (node (node (lf 13221798021) (lf 3309863) (lf 13221798021) (lf 13221798021)) (lf 89464347826477860678582308) (lf 8560226109437932765320) (lf 66528037642281)) (node (node (lf 7674638256168252850316) (lf 3408225) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1482805) (lf 102762974708232082422267924) (lf 9445818463007429755056)) (node (node (lf 84628054252196339615170568) (lf 1179664) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 136902151184553) (lf 53332555767837) (lf 16980599003)) (node (node (lf 88521357631641) (lf 131953475846196) (lf 88521357631641) (lf 88521357631641)) (lf 106115691421873) (lf 141302345490593) (lf 70926620958785))) (node (node (node (lf 13356032135) (lf 3473717) (lf 13356032135) (lf 13356032135)) (lf 1532079) (lf 15906480269) (lf 136904835899593)) (node (node (lf 15944596496403) (lf 3506535) (lf 15944596496403) (lf 15944596496403)) (lf 103915996881045) (lf 14564253847) (lf 1859763)) (node (node (lf 120407060603027) (lf 131951596797976) (lf 120407060603027) (lf 120407060603027)) (lf 1423172670715232284) (lf 139103053717709) (lf 139105067180221)) (node (node (lf 123708011454617) (lf 125357748158536) (lf 123708011454617) (lf 123708011454617)) (lf 55531042054213) (lf 13134604255219358924836) (lf 141304224686273))) (node (node (node (lf 110511187370117) (lf 3522881) (lf 110511187370117) (lf 110511187370117)) (lf 11745419407) (lf 1513271052884049936) (lf 139104127590605)) (node (node (lf 117110136283283) (lf 3375481) (lf 117110136283283) (lf 117110136283283)) (lf 12819161239) (lf 66526426865689) (lf 16712114389)) (node (node (lf 52229017165847) (lf 138548935098396) (lf 52229017165847) (lf 52229017165847)) (lf 139100905971869) (lf 15101321375) (lf 141304358985967)) (node (node (lf 99517413499013) (lf 131956428636256) (lf 99517413499013) (lf 99517413499013)) (lf 1026937276696404100) (lf 13208400238713586106406) (lf 3350935)))) (node (node (node (node (lf 2483101701) (lf 3490073) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663461) (lf 138554572243056) (lf 26940786663461) (lf 26940786663461)) (lf 99135754527523827993837576) (lf 62129454243913)) (node (node (lf 148435143614470) (lf 3424597) (lf 148435143614470) (lf 148435143614470)) (lf 132504104607913) (lf 185823102918674) (lf 13577380161131920359472)) (node (node (lf 10671562903) (lf 3473791) (lf 10671562903) (lf 10671562903)) (lf 16711622837) (lf 123709622395033) (lf 141303956283609)) (node (node (lf 35736342749209) (lf 125355600674856) (lf 35736342749209) (lf 35736342749209)) (lf 12819226783) (lf 106389051217826615441096736) (lf 70927023808577))) (node (node (node (lf 4764803079) (lf 3457321) (lf 4764803079) (lf 4764803079)) (lf 89464347826477860678565896) (lf 1695949) (lf 136904835916005)) (node (node (lf 1543675923) (lf 3514795) (lf 1543675923) (lf 1543675923)) (lf 33538930286629) (lf 121510599237829) (lf 974931)) (node (node (lf 88520954929289) (lf 139647641436176) (lf 88520954929289) (lf 88520954929289)) (lf 16845873339) (lf 1567320846287667228) (lf 16846119099)) (node (node (lf 106113677910169) (lf 109964048269376) (lf 106113677910169) (lf 106113677910169)) (lf 141300197744801) (lf 8302034753247350751392) (lf 141304359002337))) (node (node (node (lf 40133852209159) (lf 3195197) (lf 40133852209159) (lf 40133852209159)) (lf 11879686285) (lf 16040730831) (lf 136905372803241)) (node (node (lf 29139004497941) (lf 3408241) (lf 29139004497941) (lf 29139004497941)) (lf 9002857885867424759956) (lf 14966907031) (lf 8389599349)) (node (node (lf 85837127537679366701088780) (lf 86871887822876) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 139101174472891) (lf 8265136760400524181660) (lf 9445872513900345131196)) (node (node (lf 1351717) (lf 138551887888456) (lf 1351717) (lf 1351717)) (lf 1459212463588810756) (lf 130307766132901) (lf 141303956119745))) (node (node (node (lf 110512261177481) (lf 3211591) (lf 110512261177481) (lf 110512261177481)) (lf 1450033) (lf 123709085573265) (lf 1080994217999302828)) (node (node (lf 99516071190661) (lf 3473785) (lf 99516071190661) (lf 99516071190661)) (lf 104465954029718) (lf 66526426767385) (lf 16980549813)) (node (node (lf 86441664369572614550765582) (lf 105563719991326) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1564735) (lf 17114587355) (lf 141304358887615)) (node (node (lf 810742502202318980) (lf 126459138850916) (lf 810742502202318980) (lf 810742502202318980)) (lf 179225227747334) (lf 131407277777095) (lf 3514795)))) (node (node (node (node (lf 10000343173) (lf 3490077) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128487) (lf 139654889193596) (lf 57727649128487) (lf 57727649128487)) (lf 128106595147973) (lf 57731273269289)) (node (node (lf 927837190414786694) (lf 3195229) (lf 927837190414786694) (lf 927837190414786694)) (lf 1466419) (lf 1728659) (lf 141303419347177)) (node (node (lf 10671546515) (lf 85771570872336) (lf 10671546515) (lf 10671546515)) (lf 12416524441) (lf 14967087323) (lf 141303956185273)) (node (node (lf 18143888220177) (lf 139649252048936) (lf 18143888220177) (lf 18143888220177)) (lf 1581121) (lf 106390194929469984315408416) (lf 70926889590897))) (node (node (node (lf 4764917767) (lf 3211569) (lf 4764917767) (lf 4764917767)) (lf 101716168335497) (lf 14027432133) (lf 132506789404873)) (node (node (lf 5570224147) (lf 3424613) (lf 5570224147) (lf 5570224147)) (lf 93091568025198314593337364) (lf 9002984002601856041108) (lf 2056437)) (node (node (lf 7969822186296669536392) (lf 98966247473176) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12550824091) (lf 121510733455517) (lf 1711438235534524476)) (node (node (lf 123708011454623) (lf 126456722931776) (lf 123708011454623) (lf 123708011454623)) (lf 141300197695665) (lf 9445746396616225063072) (lf 141304358969537))) (node (node (node (lf 40133852274697) (lf 3162431) (lf 40133852274697) (lf 40133852274697)) (lf 15906218149) (lf 13893165199) (lf 8855486620552901755048)) (node (node (lf 46732801155093) (lf 3506545) (lf 46732801155093) (lf 46732801155093)) (lf 12819308723) (lf 122060287819926) (lf 8389566565)) (node (node (lf 121506572230805) (lf 109961632350236) (lf 121506572230805) (lf 121506572230805)) (lf 106115557138605) (lf 1826911) (lf 9445872510601273245884)) (node (node (lf 55528894275589) (lf 126458065109076) (lf 55528894275589) (lf 55528894275589)) (lf 117111478853765) (lf 8707908163813707907236) (lf 3162371))) (node (node (node (lf 7379454317793767399558) (lf 3424585) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 62126769446929) (lf 114912724066449) (lf 132507192058063)) (node (node (lf 117108525670533) (lf 3219847) (lf 117108525670533) (lf 117108525670533)) (lf 35737953542169) (lf 14564368537) (lf 8523817079)) (node (node (lf 122608365609119) (lf 125354929586206) (lf 122608365609119) (lf 122608365609119)) (lf 174830805049374) (lf 14966972575) (lf 1153061709118554334)) (node (node (lf 161630893957126) (lf 138553766936676) (lf 161630893957126) (lf 161630893957126)) (lf 13490512007) (lf 131407143297191) (lf 3260685)))) (node (node (node (node (lf 11074117765) (lf 3227941) (lf 11074117765) (lf 11074117765)) (lf 31339370061833) (lf 119310502125705) (lf 66527500738633)) (node (node (lf 114910844559503) (lf 3293535) (lf 114910844559503) (lf 114910844559503)) (lf 12148170899) (lf 51132995510293) (lf 9445818464107210014896)) (node (node (lf 1237127) (lf 105562780467216) (lf 1237127) (lf 1237127)) (lf 136902151184565) (lf 16846119067) (lf 1153058410180837560)) (node (node (lf 35736342700049) (lf 123157382692916) (lf 35736342700049) (lf 35736342700049)) (lf 96718788228421268288241696) (lf 141302345490649) (lf 70926889525313))) (node (node (node (lf 11208351879) (lf 3195187) (lf 11208351879) (lf 11208351879)) (lf 8560118009301034123400) (lf 14832738501) (lf 128108608430249)) (node (node (lf 14161191059) (lf 3359079) (lf 14161191059) (lf 14161191059)) (lf 103916265447603) (lf 14564352199) (lf 2056419)) (node (node (lf 155033153003538) (lf 123155503644696) (lf 155033153003538) (lf 155033153003538)) (lf 35738221977629) (lf 123709890928797) (lf 14020102025498824769596)) (node (node (lf 106113677893777) (lf 138551351017536) (lf 106113677893777) (lf 106113677893777)) (lf 9445602264933595480224) (lf 1603345245998456900) (lf 141304224751857))) (node (node (node (lf 110510650499207) (lf 3375425) (lf 110510650499207) (lf 110510650499207)) (lf 11879702695) (lf 62128917192777) (lf 132507057823917)) (node (node (lf 99516071190675) (lf 3228023) (lf 99516071190675) (lf 99516071190675)) (lf 12819308695) (lf 66526963769429) (lf 7852564533)) (node (node (lf 8117414157133615939724) (lf 126454307012636) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139101174472877) (lf 192422991355934) (lf 14093889002893308837950)) (node (node (lf 125905692598437) (lf 138552693194836) (lf 125905692598437) (lf 125905692598437)) (lf 125907840311429) (lf 1892455) (lf 3252619))) (node (node (node (lf 86321394720901) (lf 3211601) (lf 86321394720901) (lf 86321394720901)) (lf 106114751783057) (lf 123709085524113) (lf 132507191861423)) (node (node (lf 7822230220957683957892) (lf 3441021) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 66524279119897) (lf 16711885001) (lf 2039929)) (node (node (lf 8191075032088930599054) (lf 136350046027806) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 12953575599) (lf 53332690051153) (lf 1148555359906676926)) (node (node (lf 11342766215) (lf 136354877866086) (lf 11342766215) (lf 11342766215)) (lf 1646665) (lf 1071984270166769830) (lf 3522833))))) (node (node (node (node (node (lf 1204359) (lf 3408153) (lf 1204359) (lf 1204359)) (node (lf 15503515783) (lf 2064508) (lf 15503515783) (lf 15503515783)) (lf 44535120437257) (lf 57731273498697)) (node (node (lf 95118293049477) (lf 3195219) (lf 95118293049477) (lf 95118293049477)) (lf 106114751766673) (lf 8855446076609906933904) (lf 1974385)) (node (node (lf 1252017190627065862) (lf 3383707) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 12953526453) (lf 136903762026697) (lf 113643749955258445145505848)) (node (node (lf 18144022470681) (lf 109962437656616) (lf 18144022470681) (lf 18144022470681)) (lf 140200686117023) (lf 53332555735073) (lf 70927023841345))) (node (node (node (lf 7231862348606289805445) (lf 3326247) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 89464347790445215167578120) (lf 8560262138234951729288) (lf 62129453998121)) (node (node (lf 7674638256168252850312) (lf 3440993) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 33538661834789) (lf 102762974726246480931749908) (lf 974965)) (node (node (lf 84628054252200188107210760) (lf 131951059927056) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136902151184537) (lf 68725987057693) (lf 16980598971)) (node (node (lf 88521357631633) (lf 136351522422836) (lf 88521357631633) (lf 88521357631633)) (lf 106115691421857) (lf 123709890961569) (lf 70926084087873))) (node (node (node (lf 7305658333200028598407) (lf 3506485) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12483674284) (lf 8707854109071898083468) (lf 136904835899561)) (node (node (lf 29138736029715) (lf 3539303) (lf 29138736029715) (lf 29138736029715)) (lf 134702859460757) (lf 14967005383) (lf 1728691)) (node (node (lf 981886983818403986) (lf 136349643374616) (lf 981886983818403986) (lf 981886983818403986)) (lf 1423205656064065564) (lf 121510330736797) (lf 141304224653533)) (node (node (lf 123708011454609) (lf 1638472) (lf 123708011454609) (lf 123708011454609)) (lf 46734143692805) (lf 128108474425509) (lf 141304224555201))) (node (node (node (lf 110512261111941) (lf 3547567) (lf 110512261111941) (lf 110512261111941)) (lf 16040452263) (lf 123709085573321) (lf 139104127590573)) (node (node (lf 86321931657349) (lf 3408249) (lf 86321931657349) (lf 86321931657349)) (lf 104465954128038) (lf 66526963769417) (lf 16712114357)) (node (node (lf 52231030448159) (lf 139648446742556) (lf 52231030448159) (lf 52231030448159)) (lf 139100905906333) (lf 140202833862863) (lf 141304358985951)) (node (node (lf 125906229502117) (lf 136354475212896) (lf 125906229502117) (lf 125906229502117)) (lf 1026937276964839556) (lf 13208400238713586106406) (lf 3416479)))) (node (node (node (node (lf 4630683653) (lf 3522841) (lf 4630683653) (lf 4630683653)) (node (lf 31338833174565) (lf 139654083887216) (lf 31338833174565) (lf 31338833174565)) (lf 99135754527527676485877768) (lf 62129454243881)) (node (node (lf 87420906365063) (lf 3473749) (lf 87420906365063) (lf 87420906365063)) (lf 132504104607889) (lf 1745107) (lf 13577380161131920359472)) (node (node (lf 10671562903) (lf 3506559) (lf 10671562903) (lf 10671562903)) (lf 12953526441) (lf 136904298930329) (lf 141303956283577)) (node (node (lf 53328528793625) (lf 1376296) (lf 53328528793625) (lf 53328528793625)) (lf 17114325167) (lf 106390194929471084095537184) (lf 70927023743073))) (node (node (node (lf 1543626759) (lf 3506473) (lf 1543626759) (lf 1543626759)) (lf 97318121824421) (lf 1794253) (lf 128108608659657)) (node (node (lf 1812111379) (lf 3539297) (lf 1812111379) (lf 1812111379)) (lf 33538661720085) (lf 9003002018649834406084) (lf 974899)) (node (node (lf 88520954912905) (lf 85772107743256) (lf 88520954912905) (lf 88520954912905)) (lf 12819325107) (lf 123709890978005) (lf 1144052860663316666)) (node (node (lf 123705863954585) (lf 116561118134336) (lf 123705863954585) (lf 123705863954585)) (lf 106115557171361) (lf 9445746397716005191840) (lf 141304359002305))) (node (node (node (lf 22541666164741) (lf 3244349) (lf 22541666164741) (lf 22541666164741)) (lf 15906250925) (lf 14027448463) (lf 132506789159081)) (node (node (lf 46731190542357) (lf 3441009) (lf 46731190542357) (lf 46731190542357)) (lf 9002839869819446395028) (lf 122060287918278) (lf 8121131109)) (node (node (lf 85837127663781805736230924) (lf 92369446043676) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 103916399665309) (lf 9298167940976811344028) (lf 9445872513900345000124)) (node (node (lf 29139809902597) (lf 139651399532616) (lf 29139809902597) (lf 29139809902597)) (lf 117111747322053) (lf 130307497435301) (lf 141303419248833))) (node (node (node (lf 110512261243017) (lf 3227975) (lf 110512261243017) (lf 110512261243017)) (lf 35737416572945) (lf 132505178595473) (lf 1135039063399170220)) (node (node (lf 117108257235077) (lf 3506553) (lf 117108257235077) (lf 117108257235077)) (lf 104465551376534) (lf 15101272277) (lf 16443547861)) (node (node (lf 86441664369572064459407374) (lf 109961766567966) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 69823350956063) (lf 14967070879) (lf 141304358756543)) (node (node (lf 1026919682631073957) (lf 1867876) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 13893181639) (lf 131407277777063) (lf 3547567)))) (node (node (node (node (lf 11074084997) (lf 3522845) (lf 11074084997) (lf 11074084997)) (lf 57727112241161) (lf 110514274869385) (lf 66528037642341)) (node (node (lf 927837191354310790) (lf 3293533) (lf 927837191354310790) (lf 927837191354310790)) (lf 168228769128466) (lf 14698569875) (lf 141303419347121)) (node (node (lf 1237139) (lf 86871082516496) (lf 1237139) (lf 1237139)) (lf 16711622825) (lf 16846135515) (lf 141303956054201)) (node (node (lf 35736342732825) (lf 105565196386356) (lf 35736342732825) (lf 35736342732825)) (lf 35738356260913) (lf 123710025212121) (lf 70926889590881))) (node (node (node (lf 4765048839) (lf 3244337) (lf 4765048839) (lf 4765048839)) (lf 6789194545579406164104) (lf 14832771277) (lf 132506789404841)) (node (node (lf 10134659219) (lf 3457381) (lf 10134659219) (lf 10134659219)) (lf 93091568007182266614972436) (lf 9003002017000365523092) (lf 2007267)) (node (node (lf 7969822190145161576584) (lf 105563317338136) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16845856923) (lf 139103053766813) (lf 14020102025498824769596)) (node (node (lf 88521223381137) (lf 1572928) (lf 88521223381137) (lf 88521223381137)) (lf 7121298999747529801888) (lf 15504023779) (lf 141304358904033))) (node (node (node (lf 40134926016521) (lf 3244351) (lf 40134926016521) (lf 40134926016521)) (lf 12684992653) (lf 16040845519) (lf 9150666052578913616040)) (node (node (lf 46732801187861) (lf 3539313) (lf 46732801187861) (lf 46732801187861)) (lf 12416606375) (lf 122059885166742) (lf 8389566549)) (node (node (lf 121506572230797) (lf 116558702215196) (lf 121506572230797) (lf 121506572230797)) (lf 106115557138589) (lf 69825498701855) (lf 2089087)) (node (node (lf 1315079681179164676) (lf 1736788) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 125907571875973) (lf 9003056068993060733092) (lf 3187075))) (node (node (node (lf 1155085) (lf 3457353) (lf 1155085) (lf 1155085)) (lf 1369155863667154960) (lf 132506252353741) (lf 132507192058031)) (node (node (lf 117110136348821) (lf 3375485) (lf 117110136348821) (lf 117110136348821)) (lf 66524816023605) (lf 15101272265) (lf 8121147495)) (node (node (lf 122606218076311) (lf 126454441230366) (lf 122606218076311) (lf 122606218076311)) (lf 12953575611) (lf 17114587295) (lf 1153061709118554302)) (node (node (lf 161635054706694) (lf 139653278580836) (lf 161635054706694) (lf 161635054706694)) (lf 15503843527) (lf 1071984270166999238) (lf 3293453)))) (node (node (node (node (lf 13221601413) (lf 3309861) (lf 13221601413) (lf 13221601413)) (lf 57728186064937) (lf 128106595147913) (lf 66527500738601)) (node (node (lf 6493974569610265067656) (lf 3318163) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1532083) (lf 102762974726248130400632900) (lf 8892402629997261095088)) (node (node (lf 1253401) (lf 109960827043856) (lf 1253401) (lf 1253401)) (lf 101716973658265) (lf 9224371956933029675162) (lf 1121530463204868280)) (node (node (lf 53328528744465) (lf 125356405981236) (lf 53328528744465) (lf 53328528744465)) (lf 96718788228421268288176160) (lf 123710025179297) (lf 70926889394241))) (node (node (node (lf 13355835527) (lf 3309875) (lf 13355835527) (lf 13355835527)) (lf 8560118009301034107016) (lf 15906480325) (lf 136905372803301)) (node (node (lf 14161207443) (lf 3408231) (lf 14161207443) (lf 14161207443)) (lf 103916265447589) (lf 14564352151) (lf 2056403)) (node (node (lf 87421711769747) (lf 125354526933016) (lf 87421711769747) (lf 87421711769747)) (lf 68723839311925) (lf 139103322218701) (lf 141304224768237)) (node (node (lf 123705863938193) (lf 139650862661696) (lf 123705863938193) (lf 123705863938193)) (lf 9445602264933327044768) (lf 1603345245998456868) (lf 141304224751841))) (node (node (node (lf 110511187370119) (lf 3408193) (lf 110511187370119) (lf 110511187370119)) (lf 12819243183) (lf 53331750363153) (lf 139104396091597)) (node (node (lf 117108257235091) (lf 3252619) (lf 117108257235091) (lf 117108257235091)) (lf 12416508055) (lf 53332287332377) (lf 7852433461)) (node (node (lf 8117414155484147122316) (lf 1277980) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139101174472861) (lf 15101321435) (lf 1720445434923302974)) (node (node (lf 99517145063557) (lf 139652204838996) (lf 99517145063557) (lf 99517145063557)) (lf 125908377182341) (lf 1612353544764842054) (lf 3260675))) (node (node (node (lf 95117487743109) (lf 3244369) (lf 95117487743109) (lf 95117487743109)) (lf 132504104607919) (lf 132505178546321) (lf 140203773452463)) (node (node (lf 7822230220957885309060) (lf 3473789) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 35737953443865) (lf 14564270233) (lf 113643749955258445950943320)) (node (node (lf 8191210140627843104918) (lf 138549069316126) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12953575583) (lf 53332690051105) (lf 2105473)) (node (node (lf 15503532199) (lf 138553901154406) (lf 15503532199) (lf 15503532199)) (lf 44535120453701) (lf 1071983720075411622) (lf 3178773))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18602d80610011 0x229a50bc56d0865 0x286e4048a1991d6 0x148c0918a1d8b1e) (w 0xb4a50fc4df01aa 0xd84164c2c90d76 0xba2510c0f303ca 0x77c1644a238532)) (q (w 0x23f43994a2581e6 0x171445a8a278fd2 0x91a514c3c50c32 0x1d721bdc37b070a) (w 0x18f42124a2b8d5a 0x17c0328008945b 0x28be47d88b280bf 0x1a3c2e28a31919a))) (q (q (w 0x1d5435a87509467 0x1d562b984ce8ea3 0x229451ac8fb11f1 0x163c51cc733146f) (w 0x175435b85da9477 0x176e36285f88bab 0x1dd251ec7910eb5 0x8c1f14a3f8d7e)) (q (w 0x1d2c25784b30cb2 0x290624886eb0e4a 0x12cc01180e30011 0x1ae42584a43895e) (w 0x1c8c3a544b18972 0x3b400444b98dd6 0x241c4824a4581ba 0x1352524c8f7148f)))) (q (q (q (w 0x12d2525c56107de 0x2332526c0f907aa 0x293e3448733146a 0xbd419e80cd0569) (w 0x208a528c6b10d52 0x1ebc25c48239192 0x277432c89d294a7 0x1bb45084a5593b2)) (q (w 0x1efc4d84a578dce 0xe0c1234a598f82 0x143c4e1438386f2 0x14344e54a5b8a22) (w 0x24f24f3ca5b13ce 0x279c4a389390a16 0x26a452989aa93cf 0x2392529c99b132e))) (q (q (w 0x1c0c52dc905120e 0x1c8c3d7874e94bb 0x298647d885e94bf 0x298e3da87a91379) (w 0x298c50a87c1137d 0x2996391874e94c7 0x299e1ac86ed14bd 0x29a648289071145)) (q (w 0x23643594a6b8b26 0x1b8438c48d98fe2 0x29be3d4871894db 0x11a538c8eb1085) (w 0x19cc3bb404787ea 0x26044bd87230702 0xbb2539c97712fe 0x19443904a758722))))) (q (q (q (q (w 0x29e61c882e894ef 0x229453dc8fb1115 0x24fc322894694fb 0x7fc2fd4a7f9272) (w 0x22aa541c3f31503 0x2a1e4318a85915a 0x134a544ca611081 0x1b8438e4a8b87e6)) (q (w 0x2a3e475888c951b 0x12ba548c56509a1 0x1c8c3a643cf879e 0x2a561fa84d49527) (w 0x299254bc90710b9 0x241c47b4a998f5a 0x2a7632587209537 0xf0254fc283048d))) (q (q (w 0x11ec2da4aa1851a 0x2a96045815c9547 0xac615d86ab0561 0xaee4e687a9139d) (w 0x22f4355c9071195 0x1b9c37089a8954f 0x269c07889da9553 0x2ab632c87509557)) (q (w 0x2952557c255048d 0x29563a787510dd6 0x294e52983590ea1 0x2ac637686eb1335) (w 0xbaa559c8fb1199 0x1b9c4cc4ab583fa 0xa741664ab79396 0x2aee07280089573)))) (q (q (q (w 0x1d3a55ec6cf0e05 0x12a255fc6ed06b2 0x134a250c4a10d52 0x123c25946a98d72) (w 0xd94376874e9583 0x2b1633082469587 0x91a563c38b071e 0xdb41d04ac98e4e)) (q (w 0x2b3635d82ea9597 0x2b3e2a486eb0965 0x2b4629a85470865 0xe82569c2990599) (w 0x91a543c593150e 0x23ec4204ad58492 0x2b6618a898e95af 0x2b6e2a5865f0ea1))) (q (q (w 0x129445b88d3111d 0x29f42ca4add8b82 0x15243918ac295bf 0x1b4c17b870295c3) (w 0x2b961b282cc95c7 0x91a573c1f905d9 0x28ac2524ae98716 0x1fc43f389051116)) (q (w 0x2412575c8a3114a 0x2a241d14a97952e 0xae435884a69513 0x2b7e56f84a8894f) (w 0x1c6a576c8ad1121 0xc8438d4aef8f52 0x26740e2899695e3 0x6ec0dc89b095e7)))))) (q (q (q (q (q (w 0x2bde47588e895eb 0x29ec4734af990c2 0x2bf648388bc95f7 0x1b1c1754aff9162) (w 0x2bfe57f85e49603 0x1292581c5370865 0x14842da4b058d62 0x1aae3558904960f)) (q (w 0x10f42194b098eb6 0x1d2a586c5151617 0x51428f4b0f8d76 0xa143524145892e) (w 0x1bb457244978cc2 0x4240044ae58532 0x2bac2c94b118222 0xb7c2684aeb8aae))) (q (q (w 0x1b94589c71f091e 0x29c653888fc962b 0x149c1a18737056a 0x290a58bc6d9019a) (w 0x23ac47e4a4395a2 0x29c6538873695a3 0xc5c4c381d10562 0x1b543bf82f10686)) (q (w 0x2c6e07c8aba9633 0x27140618b191332 0x10f44e685d1096a 0x145421985450886) (w 0x255438c871f0a42 0x2c7624786e51486 0xac258cc5271631 0x2a260e882711512)))) (q (q (q (w 0x8cc118825b048d 0xcf4544898703f6 0x1c9c3a189ad1392 0x2c644e687c10f7a) (w 0xf6421f8441138a 0x2664364851b0866 0x8c00480e50176 0x2c7425984af0186)) (q (w 0x2c5452189550332 0x1c7c38c82f10efe 0x1144e0848f0dca 0xfcc05dc5f30be2) (w 0x136427484df07ee 0x61402481388467 0x2c66024842a962b 0x2c764e684db13b9))) (q (q (w 0x2c3625a8b0d0965 0x91428d87670e5d 0x266426d899a963f 0xe742c187369643) (w 0xc6418689348b07 0x1a7c32d893e9647 0xac4136845b03a2 0x229442183a30b22)) (q (w 0x23f43f387e910be 0x30c3e9843311f2 0x2c343b3851b0e6e 0x1b240cd85270aaa) (w 0xb7c16b892f09a2 0x252452186d9067e 0x1dfc2bd848f0632 0x2c8c38782f1072a))))) (q (q (q (q (w 0x2c9e18c893a964b 0x2c9c26d83191271 0x13640228b251653 0x2a241ec893e964b) (w 0x1d040618433095e 0x13443648b0d0a36 0x2c8c19e82df05ae 0x123c521892f0336)) (q (w 0x24e44a284db1276 0x1c3c59287bd0632 0x1dfc26c804505e2 0x24e426d893a9647) (w 0x1d7435782b2964b 0x1fc43f489051086 0x273c39b88f711fa 0x13441b6876f0aaa))) (q (q (w 0x7443bf811305d2 0x136426d8523138a 0x160a595c2f3067e 0x1f9c3f4885f11fa) (w 0xe722c1c8411086 0x24140c287f110ba 0x1abc061875d0266 0x277c2c182b30562)) (q (w 0x13441b6876f0aaa 0x274c0e8811305d2 0xcfc1798b251656 0x1b943718b1d1642) (w 0x1aec36586e10dce 0x1364591871f0d72 0x1dfc39a45838efe 0x1fa445a85be9647)))) (q (q (q (w 0x36c0044b2b91fa 0x2cbe0998b2d81ce 0x2cc64d787b513bd 0x136c4d687b5139d) (w 0xd0c0a74b339662 0x1dc4aa88150316 0x240405280db0fda 0x1ccc241800900e2)) (q (w 0x4dc21780c3002a 0x25c4b785790266 0x1f2c1bf83ad0756 0x15ec26d8523135a) (w 0x164203bc77f09b2 0x255c0c585271472 0x117400a800901b6 0x27644b88133026e))) (q (q (w 0x27043e5837f075a 0x13442aa8077135e 0x2c84089820505d2 0x1b84373870f163a) (w 0x136435c86bb0d96 0x2ccc3ab820b0efe 0x26b426d89ae80ef 0x2c9403b871f064e)) (q (w 0xc6449b407789b2 0x1dc372871f0626 0xfdc26c80450b06 0x17d42f9823307e6) (w 0x7fc49940778be2 0x1364372871f0632 0xeae03b85f10466 0x160e4c384db1311))))))) (q (q (q (q (q (q (w 0xe742c8ca6111f1 0xeac0ff8582902b 0x2ca203bc3f300ee 0x1dc39087190dca) (w 0x13642f8823307e6 0x8ce47d882880ef 0x39c09c43ab9082 0x160e0848b1100be)) (q (w 0x4dc09980db00bd 0x23ac43045838b06 0x10fc33749339056 0x1b243a084b2963b) (w 0x2c9639686c89643 0x22594c6b10569 0x12cc2688023016e 0x123c28b851b095e))) (q (q (w 0x2cd616b86c89667 0x290a59bc1cd0449 0x21d259cc045091e 0x2cf64538b3b91d6) (w 0x2d062c98b3f881e 0x1cca5a1c7230ee9 0x19ba5a2c7e711f2 0x2d1e2e885d704aa)) (q (w 0x20aa5a4c363048d 0x2d364678b4b91d6 0x2d225a7c521096d 0xccc3974b4986a2) (w 0x2d4615086c905d2 0xba251cca390b15 0x2d4e15086c90ed2 0x2d563f388f90e6d)))) (q (q (q (w 0x16545abca370e6d 0x2d6e14c82ce96b3 0x2d7644588fb10e5 0x14dc28f4b5f8812) (w 0x19942e84b618286 0x2d9633285d296c7 0xa8e15187270d91 0x91a5b3c205048d)) (q (w 0x2c0a1a9c35306ce 0x8c2234b038a96 0x10cc12380090cd6 0x5740a181410172) (w 0x2da6581835302c2 0x10cc00487250289 0x2c0c5b4808300fa 0x24010825a828b))) (q (q (w 0x57439380b9048e 0x10ec04e875302c2 0xd4c0a284830872 0x2c0c1328095012e) (w 0x164c534875c813b 0x1f8a05cc36f0aae 0x1a5c58e41458fca 0x174c11f85d7049e)) (q (w 0x16f221dc32103c2 0x91a3f1c7e71166 0xb3c166838904a2 0x223f2c2991446) (w 0x2dae0798b1d81c2 0x2ae25b6c29f0d91 0x3845724ab981c2 0x186c0e8822496df))))) (q (q (q (q (w 0x2dce14f824696e3 0x1cca5bac0f315c9 0x35c2514b7791ee 0x91a5bcc6df0a4a) (w 0x1c9439384330cd6 0x2c0c1a987510e9e 0x1ccc51b859496f7 0x74431085c096fb)) (q (w 0x2e061bb83ba96ff 0x1c82513ca271119 0x1dd43bb84c105b6 0xb6c3bd4b838d6a) (w 0x2e1638c871b0982 0x13043ba4b839706 0x1c8c5c4c719170f 0xf144d64b8b8dc2))) (q (q (w 0x205439b4b8d9366 0x2e3e22e8594902b 0x1a7422486630865 0x2d5c2c746638d46) (w 0x2e4e26087189723 0x2e56351824f0d35 0x1c6c39086b5170d 0x17d42f88b82970f)) (q (w 0x1b942798718972f 0x1a6c5ca86709733 0x106435189d88ce3 0x1cac1234b9b8a0e) (w 0x2e7e2c88734973b 0x2e8619f86d90746 0x20bc5d1c8ad10f1 0x8ac5d3c40f174b)))) (q (q (q (w 0x2ea6138862708ba 0x25c428e81a702fd 0x10e405c8433090a 0x15ec351869d08b6) (w 0x4a4061815e9757 0x91c403808104b2 0x1cb428e85170fce 0x10e439a843311f2)) (q (w 0x9bc351869d1242 0x2c5c4ab8ba104da 0x145e19f86d90342 0x4a4407c7ef101d) (w 0x1cd40668903162f 0x6843c28bab12ae 0x88a5d5c33f0db2 0x202441581290556))) (q (q (w 0x9b41d188610fd2 0xcfc28b86af1756 0xb5c18686c91336 0x2ea44ec820505b6) (w 0x17c40f983e90342 0xbc403b85f30bea 0x7fc4c480590f0a 0xc4c4d742ab9382)) (q (w 0x130426289df0556 0xfcc1fb8b99097a 0x1cd2155c5f10e32 0xacc42187e911fa) (w 0x1342159c33f03a2 0x2e421989710ade 0x1a7422d84490872 0x2e8205cc7850d46)))))) (q (q (q (q (q (w 0x9b45d0451784e2 0x1abc28b89d90172 0x26bc0d082df0566 0x1e140ff89890626) (w 0x1c4c4cd89df13a6 0x1b2c37386e50dc6 0x17c417882ab0d72 0x2e5c4a180770bea)) (q (w 0x164310840e8173 0x1f9c22d89c110e6 0x9b447c86a31736 0x145c4ec8ba10e6a) (w 0xaae19f82f507d2 0xaac159c1ff1311 0x1dc2fa85f10342 0xd6c1c142ab8f0a))) (q (q (w 0x2eae0d483c1077e 0x2764029828f1241 0x9b40e88b710446 0xba40808126975b) (w 0x24841bb819f00a6 0x2ebe144828f048e 0x2ebc4ec861b0b7d 0x1f9c3f588b31016)) (q (w 0x9745d68829105a 0x2eb64c481d103e6 0x155c5d7c4630b25 0x6140de89711242) (w 0xee41e0895706fe 0x23fc39a833b0686 0x16fa5d8c7851152 0x7445d887eb116e)))) (q (q (q (w 0x2ec60ff89890c36 0x1643108ba70451 0x2e6c35189c108b6 0x7445d68bb113b2) (w 0x7cc1f481ff1312 0x26bc35d80770bea 0x266c37189d30556 0x1b9439086cb0dce)) (q (w 0xaca155c5f10e36 0x266c4ef82ab05f2 0x2e438d86e70dca 0x2e65cb89430be2) (w 0xf14155c3f3156d 0xf1424f42b38942 0x2e9e06789509737 0x23f2578c6e715e1))) (q (q (w 0x1ccc2508bad951e 0x1b5c2eb83c31763 0x1f743ed80009767 0x1f7636b8a708fb7) (w 0x27dc538c6e31765 0x1f7415881cd03a2 0x2ed6291879f067e 0x1ac43f4888d0945)) (q (w 0x1f7439b82b511fa 0x289c2514bb78dae 0x2eee36b86b11773 0x102a5dec6e30ba1) (w 0x1c6a5dfc4a116ba 0x2f0e3718bc18626 0x2f161e283f3139d 0x211c3f688910952))))) (q (q (q (q (w 0x2f0c4fb81d1056e 0x265417c80d50be2 0x7445e285c2978f 0x1c6c45b86e313ee) (w 0x128c44783130fd6 0x2ed44df8bc70d62 0x17cc2f8899505f2 0x7fc29186d700ee)) (q (w 0x2e44a180d5172e 0x8a4119888a8b87 0x8ce1e286210942 0x1641198bc313e1) (w 0xcfc0f989b91392 0x3543c282f9176e 0x1cb41234bc38a46 0x1a7421c865d0866))) (q (q (w 0x110c2e84bc58d46 0x8400e815f0866 0x7b419b872d004a 0x1b245e28249048e) (w 0x1c6c18982d712a6 0x2ecc25e82050dc6 0x17d42f886e30e32 0xf0219bc3f70be6)) (q (w 0x255414781bd0626 0x14c02c891f135a 0x26cc11989ac8e5b 0x98c12e83b8978f) (w 0x256c1e289549793 0x12140c281bd15be 0x1a741e0845b0872 0x91a242c57b0d46)))) (q (q (q (w 0xddc2428bcb8512 0x1aec2628bc905d2 0x2f1c189871b0e42 0x17c40f983370e5a) (w 0xcec15286d70bea 0x1e145db8343067e 0xbe41f980770a46 0x250c0ff80d50b86)) (q (w 0x128a19bc3f70172 0x210444582b70d62 0x1b8c1e08bc6890b 0xc4c4d6472d8e36) (w 0x61413686270e5a 0x7cc09482230452 0x98c12e83bc8e5b 0x9b45b889c4979b))) (q (q (w 0xc4c38d83c10dc6 0x26b44aa891f037a 0x20a4396805300b2 0x2f0c24287e7100e) (w 0x1b5c2f881f3066e 0x2edc1a1833f0676 0xfcc03b85230f0a 0x250c06a85c305f2)) (q (w 0x287409443378172 0x1644ba818f0aae 0x131417489c506fe 0x1c6c39086bb0dc6) (w 0x74453889b30626 0xcfc1f98337039a 0x17cc2f882f9176e 0x250c06a852300ee)))))))) (q (q (q (q (q (q (q (w 0xcde2e187850172 0x2634396c3c51761 0x287636b81cd14e2 0x1cb25d8c19f0b29) (w 0x1cb606a85230dae 0x2edc19f83131309 0x2634371871b05e2 0xcdc1f989870e5a)) (q (w 0x17c406a85c30f0a 0x2e40ff852300ee 0xc344c143379286 0x9b441682228b87) (w 0x26944058bc50fd6 0x1b240d08ba90252 0xc4c16b830d132e 0xfdc2e18059040a))) (q (q (w 0x1c6438d84bd05e2 0x17c40f983e90dc6 0x7fc03b85f30bea 0x8ca396c3371286) (w 0xc344c1899f00b2 0x2d742064bc385e2 0x1641e286210566 0x1bf43738983133e)) (q (w 0x1645d442b387d2 0x2f164c689b313e2 0x1cb41598bc30e35 0x148c03b85f103e6) (w 0xcdc4a180b903fe 0x1b9c186871a8e5b 0x4a40d089be9787 0x26544d58059063a)))) (q (q (q (w 0x1e145384bcf85e2 0x222c3f38807179e 0x175c38d83c30942 0x26ca5e8c5230dc6) (w 0x10325e9c99f063a 0x2f4c1e28bd58c42 0x201c43981290342 0x267a5e9c05905e2)) (q (w 0x1e1450e4bd7861a 0x1f9c4038bd3179e 0x2f5c1e284a11116 0x7345e882b30e36) (w 0x17cc2f883e90e5a 0x2e40ff852300ee 0xace19b8943172e 0x188420687e310e5))) (q (q (w 0x2f5c1e285c300b2 0x1e14399472d8dae 0x2f3e18689aa943b 0x148c36b88f9143a) (w 0x2f460a0817e943b 0x246c4b58247034e 0x116c22f8557172a 0x2ea42ca858f134a)) (q (w 0xb6c4cb89510342 0x1e141028313061a 0x148c0f98059179e 0x229417882b3019e) (w 0x13042628a1d0fce 0x250c19b83e90e32 0x17d403b8b970172 0x7fc19b85c30be2))))) (q (q (q (q (w 0x1dc1f4872d0dc6 0xcdc4a180b903fe 0x170e5a288728567 0x1e141e2872d881a) (w 0x26ac4cf80590c42 0x1c6c37386e31306 0x1dc2f883e90566 0x2e40ff85230dae)) (q (w 0x2e619b8943172e 0x2662155c6fd0555 0xaac38d830d07e6 0x2e62f883370172) (w 0xf82155c053024d 0x1a7c159c025086a 0x124c59243378ba6 0x197432d82470866))) (q (q (w 0x287419b85d0943b 0x2c9624c820505ae 0x9245e7c02503d9 0x1a5c2e985d1061a) (w 0x1cc41ca87d3164a 0x1a5e387857b0eae 0x267c592c05917a9 0x1cdc19f89831332)) (q (w 0x1f9c3f4887311fa 0x1b5c24f888b111a 0x26641e2899e97a7 0x2f5e19f8bb697ab) (w 0x229c2c74bd981aa 0x21d426887e90aaa 0x18845e9840d0912 0x267c5ea82df00b2)))) (q (q (q (w 0x6841f489831332 0x2f4e29182f117b2 0x2f6e29186d7144d 0x2dda5eec1010245) (w 0x2f862918bdf8dae 0x17c434b830d17a5 0x1dfc03b85f30bea 0x1c5c4a183f707e6)) (q (w 0x217a34bc1ff0172 0x2f4e29186d7168a 0x2f8e4a7805912a9 0x84094800901c2) (w 0xa6416682cb0186 0x2f540ff8be58dce 0x2f960f08be497cf 0x101420382291305))) (q (q (w 0x7345f2899903fe 0x16545f386e30bae 0x1f9c4038829114a 0xcec1a0873311f2) (w 0x1b5c0f98bd3073a 0x148c5ec83c30342 0x2dcc17444058efe 0x1c7c2628bd3840a)) (q (w 0x17c43718bbd0cba 0x1c7a5f2c3c30be6 0x1b9c5f3ca23098a 0x10141b68be517aa) (w 0x17cc2f8804517b2 0x148c1f9877f00ee 0x1d5c39883950fa6 0xf144c644058af6)))))) (q (q (q (q (q (w 0x2f960ff8bd9930e 0x8145e982e11439 0x1c7c2628be98cba 0xbfc5f286e3177a) (w 0x17cc2f883c3080a 0xe543e983f707e6 0x10162bd87570e62 0xcde37183371779)) (q (w 0x241f0842f16a1 0x2fae5de85d3004a 0x131425e8bed97d2 0x17c402286e30e3e) (w 0x12641fb83f30be6 0x1d5c39883950fa6 0x941f24bef8af6 0x288c199824697e3))) (q (q (w 0x2fce0f782990d92 0x20aa5fac2990595 0x1b2250cc5951432 0x91c5e9829f0666) (w 0x1fbc4184bf7840a 0x35417a8bd69063 0x165459e840a97af 0x2fee14e800897f3)) (q (w 0xe4a5fec2cd144a 0x288c3f286c90666 0x1c7c26282050532 0x2ffe2f985f10dce) (w 0x30062de86211305 0x2ffc4cc899f03fe 0x1fa424480c3116a 0x2f6c47e849f0942)))) (q (q (q (w 0x10145f78bd70e66 0x250c03b83950d2e 0xfcc3ab80b90efe 0x267a202c5230dae) (w 0x128406a89991802 0x23f43f4888d116a 0x1dfc34bc6d70e66 0x2fae3718bea97df)) (q (w 0x269402c86270819 0x35443989991306 0x95447c8bb30fce 0x2fac5f48bf70e66) (w 0x2fbc371871f098a 0x17c402283e90912 0x1d5c3bf87310be6 0x1b5c24c83f707e6))) (q (q (w 0x12f45f54bb383fe 0x2fa6371871f098a 0x1dfc5d98a27093d 0xdb43ad4a278dae) (w 0x1174313840e9767 0x27c45ffc05917df 0x1ac415b81d1138a 0x21cc421888d0946)) (q (w 0x23e447e87e70fd2 0xbe45c687cb0e66 0x1dfc5ea8be501aa 0x2fda421c5230dae) (w 0x1c7c12a84c5097a 0x210c3718bbd0bae 0x17c41f48a270786 0x148c1f980770be6))))) (q (q (q (q (w 0x289e0a0815c9087 0x2122600c141048d 0x11745df47ef8fde 0x1f9c43984089093) (w 0x269447c861908ba 0x265c5ea87cb0e66 0x148c36b877f1332 0x1640e882329807)) (q (w 0x7fc1898985135a 0x7cc1f48c0301aa 0x148c05c894300ee 0xc4c4d94c0385e2) (w 0x101442183f31806 0xcda601c0b91286 0x16450e822304da 0x26b44c2820505ae))) (q (q (w 0x1f9c41483130fa6 0x29c40e68231090a 0x1dfc39881f301aa 0xbc436b84990eae) (w 0xc4c4cb43378e1e 0x15ec4218c03066e 0x1dc2f985f50be2 0xfdc1f980b91286)) (q (w 0x2fd219bc4050a46 0x2fdc1d4884383ce 0x10fc1f04a719446 0x10ec2e985d70032) (w 0x2fa221dc6e703c2 0x2d6a5f4c045061a 0x45c5fb4b5b861a 0x7ac0048495061a)))) (q (q (q (w 0x300e37185d703ce 0x173c25080c316b5 0x1fa44468c030786 0x17c4022873311fa) (w 0x148c36b80770be6 0xcdc37180b90efe 0x17c43ab833717d2 0x1cc41f984990be6)) (q (w 0x300e59e85948b9f 0x16422e819f17f1 0x26b44c289b9123a 0x286650c8222980b) (w 0x2ea4493826f08be 0x301e17f81a100b2 0x9c402984631431 0xbfc60389c9123e))) (q (q (w 0x1545fc4a198342 0x261c4c8891908ba 0x28c60281a11432 0x1ec4123826504ba) (w 0x1b245f4872b0f6a 0x125414e84350882 0x79c00483e100e6 0xf0c01281cd03c2)) (q (w 0x7cc1f48bbd0ba6 0x2fa6371877f008a 0x16544c3845d1321 0x2ec250cc1a11432) (w 0x26b44dc891d08ba 0x99412e80a31432 0x19bc12384450872 0x7cc3da87b10e56))))))) (q (q (q (q (q (q (w 0x404060466f8efe 0x147409481270186 0x26fc21981a105fe 0x2fbc50787cb0cb6) (w 0x19bc4e7899500b2 0x1f9c4038873114a 0xa74364873311f2 0x7ac0048073092a)) (q (w 0x1141f481cd03ce 0x1476371877f0e62 0x10fc1f0802316b5 0x2fa421d851d0bae) (w 0x121221dc6e30e62 0xf0c3f385d7039a 0x283c5f7884910e6 0xbe45da89bf0f96))) (q (q (w 0x26544d5805901aa 0x1b8c29186d7139e 0x35417c84848a3b 0x19be17f8ba88cb7) (w 0x2ea602c8997134a 0x7345d8c3c30bad 0x222c32d84a117d3 0x6844dc465b81aa)) (q (w 0x201c439812917de 0x35417c865b0fce 0x148c36b80591752 0x26145eb898297f3) (w 0x26645eb89ac980b 0x1ed43d88c0517f2 0x1b8c3bf85230a3a 0x2fe63d889be8a3b)))) (q (q (q (w 0x173c21d81ff0a39 0x17cc2f881f307d2 0xfcc24c894300ee 0x2e429186d707ee) (w 0xf145af84a88877 0x283c4fb861908ba 0x1174204451d939e 0x1fac43b89ad0c32)) (q (w 0x2e344dc84a9111e 0x173e28e87b51366 0x173e2e787cb17f1 0xa9406a8bd7066e) (w 0xfcc4a1807707d2 0x2e43bf85230dae 0x11745be4b5f8876 0x2df60d085230dae))) (q (q (w 0x2fe617f81ff1321 0x2ee25becb7d1405 0x271a602c6d70d5a 0x2df61f9807716fa) (w 0x12a2604c1ff1329 0x27dc1e28c0b97b6 0x173c5be87b1139e 0x1b5c1f9807707d2)) (q (w 0x302a5bec77f0a46 0xfcc03b87cb171a 0x302e3bf85230dae 0x1034606c62113e1) (w 0x2f6a607c05917de 0x170c5f74bdb8efe 0x1b5c02c83c513e2 0x12844e3877f0a46))))) (q (q (q (q (w 0x12845ec852317b6 0x91a5ecc52317b6 0x7fc5ec4bdb8692 0xfa45be84051816) (w 0x2e41f9894300ee 0x170c2044b7d8876 0x255430c845d078a 0x148c36b895b12c2)) (q (w 0x170c1ab8ad28b87 0x15ec1f487d3063a 0x1b9c3ab877f0e62 0x2f660e68b5a95a7) (w 0x21cc3f388b30b82 0x26143108059081a 0x1b9c06186d707d2 0x1f2c4d68b8d1366))) (q (q (w 0xd841a782469817 0x7ec1908bfd069f 0x2b4c3e589531816 0x11420283370dce) (w 0x10ec05c83f300ee 0x250c5be80cf0186 0xb340ef8bfa866f 0xd3c4a9440585a6)) (q (w 0x16462c8873c95a7 0x94426284bd17e5 0x1b9c1868b5b0e3e 0x26b4607898497e7) (w 0x302c2e18357171a 0x1f9c43980cf07d2 0x1dfc36b873711f2 0x24b25fdc33b0a46)))) (q (q (q (w 0x28643d889cf08be 0x6842ca845b0146 0x23e43f388a517f6 0x7c400b801d0e6e) (w 0x1b5c0f983e9039a 0x90419d877f0a46 0x30c5f9825d04ca 0x10345aa88729433)) (q (w 0x26541e2862100b2 0x2ff636b89cf13ee 0x131c38f82bd0d91 0xaf6373877d0982) (w 0x302e22e80591321 0x302c4e48271130d 0x4041d18595024e 0x1344403885f114a))) (q (q (w 0x68417887170fce 0x1cdc5fd82cf11f2 0x1afc3608b1f1432 0x98c5fe87b1057a) (w 0x1cc41f4833b17e6 0x30c3bf85230dae 0x234c46842bd8dce 0x1a3c50cc8a911a3)) (q (w 0x134438b82c897e7 0x12242aa8101039a 0x127c2c781270452 0x222c453880b105e) (w 0x1f9c3f487eb0fda 0x21cc43a887710f2 0x2fe41e28621181e 0x1dfc0f989f11372)))))) (q (q (q (q (q (w 0x2fee02c87b10f6a 0x2fec22e8c0317dd 0x28a25fdc0590efe 0x6844d989b917b2) (w 0x2f6637385230dae 0x16545fecb3d0811 0x11741e28c0b8c32 0x2644609c98d1823)) (q (w 0x1ec44e38bd917f6 0x1dfc29186d70f6a 0x188402c872c97b3 0x273c4fb8995078a) (w 0xfa40ff82bd17b2 0x1dc2f985f50be2 0x1dfc29186d707e6 0x117460542bd8186))) (q (q (w 0x1ec44cb89a50342 0x26ac4cf8bd50f6a 0x2df419b82bd1332 0x148c3bf843b16be) (w 0x250c03b83e90172 0x186420440b987e6 0x1ea44fb42bd878a 0x1ec4506433793ea)) (q (w 0x1ef4507443b8f52 0xaea21dc43b142a 0x68419b843b1822 0x2e2c4e6433794c6) (w 0x1c9c5b6472d939e 0x1a8c5ca825d048e 0x1024310899496bf 0x1fa44d5887515e2)))) (q (q (q (w 0x165456f88a701aa 0x2f325b6c3c50db6 0x26fc4b38b7b06be 0x2df60c281a10332) (w 0x2db4507845b16bd 0x1c6425e8b7d1822 0x2e0c50a89f70dc2 0xcde1f483370e5a)) (q (w 0xd9456186c105a1 0x30c06a81cd1356 0x202c41781290452 0x21dc43c87eb0fda) (w 0x265402c8621081a 0x1c6c5be81fb05e2 0x259c37083c516f6 0x7cc1f48a1513ee))) (q (q (w 0x149429080770be2 0x17d42f8872d1706 0x19ba5b6c3f707e6 0x7fc4c9466f80b2) (w 0x298c21d866f172b 0xfa40f98077179b 0x26ac190840497b3 0x3022190c0c301aa)) (q (w 0xfa43378bd90f52 0x10ec531807703e6 0x17c419b8b6d0576 0xfcc03b85f30bea) (w 0x16460442bb87ee 0x14745af845b177e 0x8145bd8967019e 0x27dc25e86db078a))))) (q (q (q (q (w 0xfa43708b8b0e32 0x1dc2f985f50be2 0xcde3bf83f707e6 0x2db419b8b831429) (w 0x17c415d877f0e5a 0x2e1215dc3f30bea 0x273450a8bcd0dc6 0x17d42f881f307d2)) (q (w 0xa8a19bc3f300ee 0x7740048247092a 0x149456f42a383c6 0x26ac0af86df12ce) (w 0x7c364829b066a 0x10cc1f084930046 0x19941e18321048e 0x1d243a3873f0cce))) (q (q (w 0x7ec15185d30bae 0x273c22e866f132a 0x298c21d87a90342 0x1140f983e90efe) (w 0xfcc03b85f30be2 0xaec19b86e307ee 0x117456f42a38932 0xf0c2928a0f0f4e)) (q (w 0x259c36f80d50cb2 0x26ac4df85d30bae 0x2bc4192823116f6 0x1b8c5be871b03f6) (w 0x19bc18989be83f7 0xfa42e98659141e 0x201a190c6e303e6 0x10ee420840591f6)))) (q (q (q (w 0x2d7c32c82b31779 0xc4c4df866f141e 0x12f40fd89950642 0x1cb438c871b1716) (w 0xaec37183370546 0x17d42f881f307d2 0xfcc24c80770be6 0x9440f641fb87ee)) (q (w 0xf8421e8751057e 0x301a151cbbd004a 0x1a7429084370146 0x28bc43942b38ea2) (w 0x303c190c5c50577 0x27c436d83c50c42 0x5c00e82b30cbe 0xace33781cd03e2))) (q (q (w 0x28ca19bc6650545 0x264413a84630c32 0xf1405182b31232 0x99412e80170db6) (w 0x10e412381f1178a 0x19ac32f8745088a 0x1c9c1ca81cd03e6 0x16406782328567)) (q (w 0x2f14608899112c2 0x148458184370d36 0x9440f7444587d2 0x11143a8851d857e) (w 0x1c9421983370566 0x6843c982d70d92 0x12640f983e9072a 0x1c6c11882f1039a))))))))) (q (q (q (q (q (q (q (q (w 0x1645e342b38dc2 0x2c0c4a98985019e 0x14743a885210626 0x73424c81f30546) (w 0x103219bc23105e2 0x16431083218642 0x26cc5c689850db6 0x111611881cd0626)) (q (w 0x199421987251669 0xfa41598337088a 0x2d9a159c6e10e36 0x95416b86c90e4e) (w 0x266219bc6e10e36 0x20a43f38485061a 0x272430d8271044a 0x10dc4aa869b019e))) (q (q (w 0x1c942908b030a9a 0x1d343a889ad0db6 0xa8c28e8313138a 0x8c41598987066e) (w 0x1c6438d84bd05e2 0x17d42f881f30af6 0xfcc24c80770be6 0x250c05c81fb07ee)) (q (w 0x2dc2151c1cd0dc2 0x26644e282b384e2 0x264219bc9871392 0x2f141e282bd181e) (w 0x1fa44158875066e 0x11160d08593114e 0x121643d88310451 0x164396cc0f0c42)))) (q (q (q (w 0x26b45c689851366 0x2fc4223845b088a 0x1d1e0e6849907d2 0x164313848517dd) (w 0x12164d689851372 0x21044458b05056d 0x201c519c7e70e93 0x2ea436f80d50252)) (q (w 0x28cc4524adf80b2 0x117436f80d50b26 0x28ce56f89911306 0x2a23a4c6df0e91) (w 0xcf448f8955034e 0x217c09483a300a6 0x3543a487e7100e 0x261c4e4899904e2))) (q (q (w 0x1cc1e184351466 0x15e43a381e9177a 0x134412482530aaa 0x81418682df048e) (w 0x17cc2f880450af6 0x68405c81fb0eae 0x7341788231090a 0xfa40f9807707e6)) (q (w 0x1d1e1fb84331286 0x10d422080730145 0x1c9c3a34a33804a 0x17cc36487410e4a) (w 0xb5c38b877f0dc2 0x1d1e15187c10f7a 0x2552578cc13130d 0x222c58184a3019e))))) (q (q (q (q (w 0x186c112882911f6 0x19bc13889c50db6 0x14840d083e915e2 0x8cc0678960960b) (w 0x26444f880591606 0x1d4c2908b051392 0x240128bbd0a3a 0x1d1c24486bf092a)) (q (w 0xfdc2f985f1008a 0x8c4242877f0dc2 0xa8c3e087bd05e2 0x1dc4a183f3039a) (w 0x7ba119c3e903e6 0x124c2198665061a 0x8cc39f82550d92 0xfdc2f9823105ae))) (q (q (w 0x2fda0f7c2a30dc2 0xeac19b423384aa 0x7a436f80d5056e 0xa8414c80091332) (w 0x7340f9829517ee 0xeae4d6898705fe 0x10d451981730151 0x186c48f89c5177a)) (q (w 0x88c112804900a6 0xe8443087e91056 0x924129836d0726 0x7cc1028bf705d2) (w 0x261c13882ff039a 0xf0c5de4173935a 0x1c9c0b984328a3b 0x8cc1d586c90e4a)))) (q (q (q (w 0x1b843ab89ad0342 0x5ce3de87c10efe 0x1ca119c0210599 0x5844a74073802e) (w 0x7a457885210a4a 0xeae12982510042 0x1d1e29280cf1091 0x2da4223894f0786)) (q (w 0x1d0439283930866 0x2415086c905d2 0x121c48c80550756 0x1dfc2bd83e9013e) (w 0x95412982490486 0x79c2928af08757 0x3fe24c80ff129e 0xf0c1d08a610e91))) (q (q (w 0x24644c1844704ea 0x3fc0d38b6f090e 0x5c421980c10186 0x1d04392836d0726) (w 0x2415086c905d2 0x1dfc0e6857b07d2 0x5c612a82530486 0x35443988fb0e91)) (q (w 0x2f145f28983057a 0x19bc22e81e903ca 0x121e0f981cd090a 0x25c0bc80ff0181) (w 0xa841d582e9013a 0x2fdc243800902e2 0x12140d0866f040a 0x1d5c0f9857b07d2)))))) (q (q (q (q (q (w 0x1ef43e0877f039a 0x12f40b980730982 0x7bc370871f098a 0xfdc05c81fb0546) (w 0x17cc03b894307e6 0xb32039c0450be2 0x2fdc07f817184a2 0xbd44c18b6f0532)) (q (w 0x1d1a07fc9850342 0x2dbc0f38953171a 0x16417c899717ee 0xfa400480ff05fe) (w 0x2fda07fc5f3008a 0xbe44cb817983ca 0x5e44c143ab85fe 0x3fc1d5898505ea))) (q (q (w 0x17cc022817300e6 0x7ec1fb83f300ee 0x1f043bf89430172 0x1c7c25e84c50546) (w 0x1ce37085f103de 0x1645e283c50e59 0x1b840f48bf681ff 0x2b7c12a851c82e7)) (q (w 0x5e60e680ff03da 0x5cc0bc81e717ed 0x26445fc81a101fe 0xfa403989c91372) (w 0x250c03b85f303e6 0x1ef43e081cd07e6 0x1c7c25e84c50546 0x7fc37085f103de)))) (q (q (q (w 0x1b7c06a82b680e7 0x5e638b84d082e7 0x7a616587430d91 0xaf42058bb11365) (w 0x21da0f6c9ad08ba 0xa8e40581ef91a6 0x2e9a0f6c12903da 0xcbc0c143ab81aa)) (q (w 0xcbe39386c9066a 0x164a19ac2a30251 0x222c250440b967a 0x22941e184878fce) (w 0x33c57885950bae 0x684337894f0a4a 0xc345fa451d88ba 0x147c0a189688e5b))) (q (q (w 0x19ac22284330aae 0x1a1c1f487530cce 0x260c17a8b030f1e 0x147e43083a08287) (w 0x96c43a826d0fd2 0xdb45e2808b057a 0x1c9417485d30866 0x2fdc0a186c10e7e)) (q (w 0x1c7c26084c5097a 0x2dec0d0845d0d0e 0x1cb44c182f507ee 0x1e3c28e820506a6) (w 0x1b842f885f307e6 0xfa40f980770cde 0xce40a089688287 0x19ac22282470aae))))) (q (q (q (q (w 0x124c3a9843316ca 0x1e3c34383e90d7e 0x11123a3c3531606 0x1b242aa873f0ba6) (w 0xb5c38b874709a2 0xbc418682db05be 0xfdc102814316f6 0x1e3c28e845d0d0e)) (q (w 0x17c42f983f30dc2 0xfa40f980770cde 0x7c24180a88287 0x175c5b283e10032) (w 0x744136891d178a 0x12141158185033e 0x15ec06a82f903da 0x20bc31386870932))) (q (q (w 0x1645f788790fda 0x7a20f6c3e9130a 0xa6438d871f097a 0x50c0f68997061a) (w 0x1dc2f985f103e6 0x2e40fd83f707e6 0x7fc03986e11286 0x16419a8bee8287)) (q (w 0x12163e08bc083db 0x50e37085f10286 0x288a242c6e10909 0x199c2e9451d861a) (w 0x1d401380088e8f 0x54c09f81510786 0x1f9c4aa8749034e 0x7445448829067a)))) (q (q (q (w 0x1d1c06a89c5066e 0x814123851d1332 0x1a1c37081f3065e 0x26b417f81a10f1e) (w 0x1d60c18181130e 0x1d4c4aa866b1801 0x2a24582833b067a 0x14744cc80d503a2)) (q (w 0xbfc0d086e103e6 0x2d9410289c5130e 0x122435f84930866 0x17cc022818300ea) (w 0x1e3c03986e107ee 0x7ec0ff8485135a 0x17c403b89430172 0x27203ac14307e6))) (q (q (w 0x2761328095034e 0x271442f88fb0cb5 0x149419e8a890746 0x1b7c06a809d12aa) (w 0x15ec03a851d1332 0x1b841fb85f3008a 0xbfc0d0878f0d0e 0x7ec24289ad04e2)) (q (w 0x17c403b89430172 0x7fc1f98143130e 0x1d1c0f4833680eb 0x1c7c123882b097a) (w 0xb841c487e90e36 0x98c1d0886105b6 0x27637081f306da 0x2144aa81a716d1))))))) (q (q (q (q (q (q (w 0x118c123833d123e 0x1c9c06a8a8908b6 0x1b244cc89c5088a 0xb5c102851d16ca) (w 0x131c2b7871f0866 0x27403a85550982 0x1140f983e90236 0x1cc37083f70be6)) (q (w 0xbfc0d0878f0d0e 0x7ec24289ad04e2 0x17c403b89430172 0x7fc1f98143130e) (w 0x2761e184a480eb 0xcdc36f80d50bae 0x5464c382ff1332 0x25540a883650e59))) (q (q (w 0x22ac515858f0a4a 0x1fb4482888b1056 0x218c3f887e70fd2 0xe8442e885f10c2) (w 0x1d44b7836f0aae 0x26b40d082ff04e2 0x1e3c0a18987090a 0x17cc2f881f30d0e)) (q (w 0x2e40fd83f300ee 0x7fc03986e11286 0x198c125875080eb 0x91c32f8143886e) (w 0x1b2439287270866 0x12f45af820505ae 0x27243de87190e36 0xfcc2f985f50be2)))) (q (q (q (w 0x2d7a0a8c6e107ee 0x3fa0a1c66b0286 0x26940a9cbc503a2 0x91c5b281431322) (w 0x1b2439287270866 0x1c5c189830d05ae 0x1b840f983e905e2 0x269414c81e8865f)) (q (w 0x1d1c5e280ff03a2 0x26e45fc899117ee 0xcbc38d87c10f7a 0x17c40f983e909a2) (w 0xfdc03b85f30bea 0x54a07fc2050dc2 0x26444d2843316ca 0x1f043de82f1061a))) (q (q (w 0x124c25e87190e3e 0x54a0f4c6e107d2 0x2694364873f0ba6 0xbc418682d71322) (w 0x1c6438f87c10f7a 0x3fa0a9c6e103e6 0x7a40a984c1098a 0x17cc2f881f307d2)) (q (w 0x254a07fc3f700ee 0x5420a9c1a10332 0x1cc0ff807501fe 0x29ec40340739286) (w 0x1f5c3ea800080eb 0x4a4202874881ff 0x27d406a83c503a2 0x54602c86e31552))))) (q (q (q (q (w 0x27d40e68a1d0ba5 0x3541f48b250e92 0x27d450e8bbc83d3 0x21dc0f483c3078a) (w 0x201c40587e70fd6 0xb5c4d480d50252 0x7a60a88059061a 0x3540e68b5b1351)) (q (w 0x20bc09482290186 0x21e43f587ed1016 0xf143108b2510ee 0x131425e8bed13ea) (w 0xbfc0a881e90e3e 0x7fc102899300b2 0x1140f983e90342 0x126403b85f30be2))) (q (q (w 0x27340fd875707ee 0x25fa0f4ca0d07e6 0x1314174818f06fe 0x1c6c39086bb02a2) (w 0x17c40ff83131326 0x1f2c1f989cd00ee 0x54650681e9137a 0x1c6c55482f91729)) (q (w 0x26f43e5815105e2 0x5462f88a0d03d2 0xf140c780c315d5 0x27d44bf82cd0db6) (w 0x29c41b6837f0752 0x1c7c26284bd05d2 0x26a455482990e36 0x264c33782f9137a)))) (q (q (q (w 0x17c40f983e903fe 0x7ec3c780770be6 0xfcc4e6815108ba 0x7444fa41e985e2) (w 0xeda197c6e31552 0x2fac4bf825906fe 0x4a44fa8185031e 0x16424c80d503a2)) (q (w 0x1cb219bc313139a 0x2fdc19b89a906aa 0xcbc38f84c5097a 0x8a411581cd04da) (w 0x1fac3f6880b105e 0x26f443b88790626 0x19bc313805917de 0x5440f481ff1326))) (q (q (w 0x7ec3ab8073139a 0x7cc1f483f30172 0x1dc2f985f1008a 0x8458e40739286) (w 0xc341a7872d059a 0x234c41640b98532 0x289a0f4c80b02a3 0x20c15882470676)) (q (w 0x2ef45a381cd04aa 0x175c4fa41fb8bae 0x1dda19bc1cd03a2 0x2dc5a944058702) (w 0xb340108009017a 0x111614c830d0e5a 0x121625180750245 0x2e232dc0750945)))))) (q (q (q (q (q (w 0xbe44cb80b9840a 0x19ae0ff898512a6 0xbfc4c180b9129d 0x19ae0ff866b05ea) (w 0x218438bc8eb1011 0x1dda3eac1230e7f 0x102c5f747d78e46 0x50c123440b88ba)) (q (w 0x276439287270866 0xfdc25e866f0d92 0xfa44d789891382 0x17cc2fa85f103e6) (w 0xfcc0ff84f305ae 0x1cc4a18077040a 0x1b842f8871b0e32 0x1b842f8871b0626))) (q (q (w 0x19be03989d68287 0x1fa606185210965 0x2c4a3f6c48f09a1 0x155427987f18be2) (w 0x13cc337482b8dc2 0x16419a8c0e9093 0x18645fe8592866b 0x54c19a899108ba)) (q (w 0x12bc1e183d9178a 0x1d040618b390866 0x2ec3648b210e4a 0xfa43f88451098e) (w 0x1cc03b85f303e6 0x20ac3de87c10efe 0x7fc4a181430cde 0x212438f82d705e2)))) (q (q (q (w 0x50e1f986e10be2 0x17c419ac4f30e3d 0x223a0c30d0dce 0x1cfc09347f1804a) (w 0x1cc3a089d69057 0x1aec38782e88e83 0x217606881289093 0x21de0e886210451)) (q (w 0x134248cca4312a5 0x13cc59c49918aaa 0xa1c0524a1d8dca 0xa8e1518126944f) (w 0x17c4519c3130669 0x201a521c66f0dca 0x149c1a1812916aa 0x246402c8153019a))) (q (q (w 0x13cc24789ad143a 0x290c4c283f307ee 0x250c03b80450db2 0x7fc3bf866f0dca) (w 0x246451989bc9233 0x19bc37281430be2 0x26161ef84b09233 0x21dc19b83d913e9)) (q (w 0x1fac420882d0562 0x201c40584330fce 0x33436481291666 0x1644b282d7067a) (w 0x123c4e68a1d0e3e 0x264c1f983f709e6 0x17cc2f8804503e6 0x19bc372814300ee))))) (q (q (q (q (w 0x250c48c81a103fe 0x4a40f48876866f 0x253c1ec805912b6 0x2e442908527095e) (w 0x287458684330186 0x134436485551666 0x2ec38f82df05ae 0xfcc1fb84f3091e)) (q (w 0x17cc2f8804503e6 0x19bc372807300ee 0x250c0d081ff0efe 0x246419b833f0db2) (w 0x90c3b4872e866f 0x1b0435f8bf705d2 0x25bc02c89688fcf 0x246600980088fd7))) (q (q (w 0x21da4a7c05910ed 0x28ce02c8b25174a 0x163c0618b17115d 0x1642aa8b0d1487) (w 0xc5c16f898309a2 0xbc4279848f0dca 0x28744a881990a4e 0x2ec17883371352)) (q (w 0x250c03b84f30e3e 0x1b9403987410286 0x19bc1fb8b990efe 0x1c7a039c3f30be2) (w 0xc6403940bb8632 0xcde280871e8287 0x50e03985f10286 0xbcc4c4466f9552)))) (q (q (q (w 0x14944b24741935e 0x1240618b2d177e 0x283409b813308ba 0xf144de87cb075a) (w 0x27344c989f505e6 0x212437086e313ba 0x1404089871f0e42 0x260e18c804507d2)) (q (w 0x164c43b80c31629 0x23ec453882f0e92 0x21e443988eb115a 0x18841e2840910ea) (w 0x4cc0db8964905f 0x17120dbc0c301ae 0x21de44888ad1172 0x23ec4848a2b15b9))) (q (q (w 0x117c49581b70e92 0xf143108a15105e 0x27d42aa876f065e 0x13444ee89cd1326) (w 0x1b2c37086e306da 0x44c38f88490d72 0x17c41f481f30a02 0xc640ff866f00ee)) (q (w 0x7fc4c1877f00e6 0x17c403b80730cde 0xcbe2808720836f 0x1cc18c85f1036e) (w 0x1424372871e836f 0x19bc1f981b68cdf 0x6de03985f10632 0x1d2659681a50265)))))))) (q (q (q (q (q (w 0x4ca417c98112ce 0x12a24c1c0c3030a 0xd0c06b8b23175a 0x1b8c36c8b8d12a6) (w 0x1a44ca49898a46 0x6440e88139125a 0x170c6088a290372 0x1f2c06180d7141e)) (q (w 0x26044e789bf0b9e 0x1b8c36c877f13ee 0x1a6291870d0e1e 0x1b6419f81931721) (w 0x4cc06184a28323 0xdb42aa81751456 0x23ac484888d09a2 0x1cdc47c88fd11f6))) (q (q (w 0x173e19f86d90a46 0x1d04293819b1029 0x223619f86d912ae 0x265406b82f31769) (w 0x58c44685cf105e 0x26222e7c36d0e92 0x1dfc2e789af07e6 0x1c343a486e50d72)) (q (w 0x434424837f0e1e 0xd0c3ee82b8821b 0x160c06189671776 0x1a44df83ad0266) (w 0x1c3c36c877f07d2 0x1b944ef85230e1a 0x1a44c8819080d3 0x1c3435c877f1092)))) (q (q (q (w 0x1b944ef85231302 0x44c37189f703a2 0x24640af4069932a 0xe4c198832b0182) (w 0x2cb409981350372 0x1484291852712ae 0xd0c0c58b908b07 0xeb4597418b8db2)) (q (w 0x127a2e7c9af12ae 0x222c02f8a2b171a 0x22b447d80c1121e 0xe4c45588a50662) (w 0x4d40c281b90b1e 0x1d261b68b2d0266 0x254c3e583f30b85 0x6440c585cf0e92))) (q (q (w 0x1dfc1f488490b06 0x1b8c35d86b90db2 0x155c386870f0dca 0xae20c8c0690226) (w 0xd0c06b87dd1776 0x1b643bf8749129a 0x260c5db42b98a46 0xae419f82f31722)) (q (w 0x74429186d90efe 0x44c424899112ea 0x1a40c8897112d2 0x1c340ff8205021a) (w 0x1aec37186e50e1e 0x17cc2f880450d72 0x50c0db807300ee 0x17c418c866e80d3))))) (q (q (q (q (w 0x1484399410d80e6 0x1cac1c5877c8287 0x25613280948323 0x20b439a88d311fd) (w 0xae619f86d90566 0x1dbc59388490e3d 0x1ae42684583899a 0x2c9c2e1c71f0226)) (q (w 0x160e280811f0b06 0x170e28083190b85 0x64c4b7845d12f5 0x15dc5ab858b0b1e) (w 0x1dfc29185c30aaa 0x173e19f87b10db2 0x26cc337c6e30175 0x229c4758875057a))) (q (q (w 0x26e44d6845d0b16 0x148c2e185cf0aaa 0xfcc280810d0b06 0xfa403487b10f6a) (w 0x6dc03980770be2 0x1b9c38f40698efe 0x14044d180778646 0x1a603480730be2)) (q (w 0xda2086c35517b5 0x11140c881b784a2 0x17cc02280b916b6 0x6463da86e70bea) (w 0x1cc2f88319065d 0xc64390406980d2 0x2e1a039c9eb0a1e 0x26aa039c0730632)))) (q (w 0xbc417c871b0dce 0x273c1e28a328647 0x136428589f713be 0x1c6c39086e30dca) (w 0x32f8646 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(35,7416338797642285908103),(47,110511187443849),(48,84122438606985),(52,1121523314164293729),(57,633900564528080835025449238624),(58,2793753),(59,1121523865061073049),(74,927833342124089478),(78,102765963206874462404886548),(92,75264635322549667320012934),(93,1121530463204868249),(127,213856219611140),(134,106115557138606),(161,1711489363026616436),(162,3350787),(168,3481897),(169,864776896871931929),(184,73751264213560905472188564),(185,93090424309049696622772249),(188,9482747972253809844374),(197,2596457943597154687254135614726173),(200,42706622003036397548491248160512204948),(219,9298023808194401575068),(244,2433305),(246,18777313052093003310028687415124893716),(247,3481929),(253,1038061625977893420224004555701032902126305145327130439740151034191892),(281,73751411801025943633698949),(337,99437395542479395497361416),(341,693273020434064477219409018897),(344,11363464596172608667668),(345,732894659137884303669458182182),(348,2596457948433116098514902122307622),(349,2924873),(350,812122821652252239999162458182),(356,846777897163456660),(400,2353017036080389029302679978147848),(401,633902076091183682794910195737),(407,2854841153673638880557637374187675797967650841),(410,1121530463204843704),(411,1121530463204606105),(423,103915996954781),(425,139100905914525),(445,140200686117036),(449,106115691282591),(469,810733700538114069),(487,73752592536779443454714057),(514,1153061709118554305),(517,21269940085032647230299294351254355976),(541,2531609),(578,19275672138467955724196192034754838548),(579,15384998937023700566036),(587,77380587593332631719485609),(592,12544200349672429617172),(595,56498437090246746857214506357116665876),(600,990910679573102740),(604,9445881522748330311893),(651,316950433158177232959905800224),(654,136901949825174),(655,126941933718786997387395104),(712,11843386224801097678908),(746,1062977070777794724),(749,1071984270166614182),(813,84931318886932350073716756),(817,633898146676441616215547707565),(821,5050924175870987585780964525309977),(823,1121523865933775001),(824,633901471333153050184327495884),(843,310370752983040216776159129303261867704345),(852,134704671539350),(853,3137905),(907,3449113),(918,1121530460251791524),(927,2629913),(928,7822284270745919365173),(931,76473561146694288360710308),(936,1153060608667254972),(938,1148536666329833670),(1002,97019543903250137147949076),(1003,1153061709319880894),(1005,218254266122244),(1009,1878064823268057156),(1010,73751264213558705509286036),(1011,42706561153330195357652722326562988182),(1012,9002984002601855197205),(1013,7379454321084650954761),(1014,122060287942806),(1015,3547445),(1016,108312969494662),(1031,3547417),(1034,2596457949339478421835846236176416),(1041,3285287),(1045,97019543903250137147949064),(1048,3547433),(1057,9003042535651371557037),(1060,1157562009875103894),(1070,693273020434118520414937350149),(1083,12581201933008072376356),(1128,3481969),(1132,1860051525075353650),(1177,2629929),(1191,732891031327367257607480066073),(1218,8449599696438547349637),(1267,977347096280104984),(1291,140202699505868),(1292,3023201),(1293,2892057),(1294,9187437928691040313501),(1295,21270183473947890939587346735894306838),(1296,828761848849604741),(1297,104465954152598),(1298,6936804533563372576901),(1299,62871263842383875168911500),(1300,2596457949340253347233022974959652),(1301,14093889002891698135102),(1302,69823140833611887920095368),(1303,3416421),(1304,3023205),(1306,3416445),(1307,3121505),(1308,316950433269001833483577524304),(1309,316950433269001833483577524256),(1310,14093884494345543360574),(1311,1153061708313116883),(1312,5192923329040604216530515210633416),(1313,24759467810112106319369645980161089544),(1314,99516071190662),(1315,3383679),(1316,3137917),(1317,1013428677307342998),(1318,73752444949314405024571525),(1319,38690238436166247140524112),(1320,11363568183911840456729),(1321,42540427899121228389328113120836059188),(1322,5192923331760687171001258091511892),(1323,134702322122872),(1324,1157564209166024768),(1325,3137913),(1326,115759370139584047006548024),(1327,9408979022452780179644),(1329,1157562001888608320),(1330,9445881522748867182780),(1331,1148557007965921461),(1332,3137889),(1333,115759370031484459931009056),(1334,1153060609539768536),(1335,9408979025203170181336),(1337,633883636614649755628536119326),(1338,1148519071190605974),(1339,9445854480807251869865),(1340,1148519071995912342),(1341,3416405),(1342,2892117),(1343,8596867351469420511256),(1344,1044962122311188649),(1345,1044962122311213225),(1346,3514721),(1347,21269615559049534883946869228665438240),(1349,1040450275272892566),(1350,1153060609539637432),(1351,3449173),(1352,1013428677508325526),(1353,9445881522748867313852),(1354,999917878022160519),(1355,3137857),(1356,9408979022453115945148),(1357,3367293),(1358,9445854494552153989304),(1359,869296994543583401),(1360,77380144655277889710006432),(1361,77380144799410672119652512),(1362,66498484090646673965162650),(1363,3023207),(1364,136905640345652),(1365,9150274193224595308596),(1366,9445872508951536042172),(1367,130304611565733),(1368,139104663273524),(1369,3400049),(1370,828760199313670279),(1371,1103491867922202676),(1372,9002857885867424587923),(1373,959366236432547972),(1374,113643749955258444944179256),(1375,9445872513898734166197),(1376,1098999269854716052),(1377,9445872513898734067869),(1378,1139543212782207150),(1379,1148557009375568063),(1380,139105066664108),(1381,96721112801902981215027232),(1382,134702523793558),(1383,9335025395928627650708),(1384,3432829),(1385,7084401004151520624668),(1386,102266461077669),(1387,3416373),(1388,12416393256),(1389,9445872508949925167261),(1390,2353017036080389083352472576360468),(1392,9445881522746786488477),(1393,113643749955258444071575605),(1394,1139511872942481556),(1395,855785096015585430),(1396,140200551760044),(1398,3514709),(1399,9408979025203170181304),(1401,6641553030194527731764),(1402,725165861937872960),(1403,3449209),(1404,3088705),(1405,3088725),(1406,3383655),(1407,13171506750566167003174),(1408,116010826121366),(1411,9445746394416664543325),(1412,1661898639767683134),(1413,121510666289349),(1415,9445872513899808129203),(1416,10268893316),(1420,8560262142083443752969),(1421,117110136283270),(1423,1157563659545469103),(1425,1711509154034516028),(1426,812119194395110487953636663321),(1428,93091568128783305247465492),(1429,1715935236682719268),(1431,65288783381671362860073094),(1432,9482747966750613733440),(1433,9261364523722293813382),(1434,9224471039422762524839),(1435,89466598545432033873960998),(1437,3449161),(1438,2892105),(1439,106691540900119108827791368),(1440,21269757543346214365297005674597974024),(1441,1153061709319880926),(1442,1878071421747232860),(1443,623995533130310267332200071364),(1444,139100905971886),(1445,3449129),(1446,3023145),(1447,9002970490152766570589),(1448,5152356034860138026055027196608659),(1450,15385161086953331589180),(1452,2596457949339663010888068264067104),(1453,1121530459781890196),(1454,2793801),(1456,76473782462581677969629341),(1457,76473561146694288360972484),(1461,99516339626118),(1463,1139511872942481555),(1464,732894659137843769623208861734),(1465,12013912236),(1466,1139511872942481541),(1467,1855553423610380380),(1468,102762273731957281459183645),(1471,107598678045230796267495465),(1472,9445602263834016809120),(1476,633902378359608700676622581959),(1478,8412616123095850721344),(1479,871548477452536442068228710432),(1480,2596457949339663019897467078934560),(1481,9445854496202495353031),(1483,9445881520548971339943),(1484,140754200363221),(1485,841834289289484093616735010889),(1486,140204578291884),(1487,1445725857519665212),(1488,38690238206451326640324640),(1489,3514697),(1493,9445602261634255151261),(1495,871548477452536443167740002321),(1497,1720480069606957174),(1499,2596457942085776020266374278848532),(1500,316950433268979312186435977236),(1502,9187541525778134745284),(1505,140754200363189),(1508,9445602263833815408807),(1509,1085473625552068782),(1511,887308094182588581),(1512,67102393593621030745907350),(1513,8523251547149627089046),(1514,8412616116498780954676),(1515,316950432383517580599258161177),(1518,84630378686081858195890196),(1519,1855553423610183765),(1520,1855553423610224725),(1521,7379454319985005109257),(1523,75264635327063164095758517),(1524,9003056068993059692581),(1529,13023977838920633810992),(1530,1098981675520925860),(1531,604184562976222497390690885782),(1535,812122821504678280811744927769),(1536,783720903834050715),(1537,99438871466685866560847904),(1538,38690238449665500076744724),(1542,8855464037675323433001),(1544,21269940094937074386588562354900353056)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1011682,get4 s1011682 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1011682 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9b421f8b190445 0x11ec351869b0ce2 0x88c4a789ce8447 0x23ec41482b3141e) (w 0x74406a82b11082 0x28544fb89df067e 0x1b8437186e50e26 0x88c27c87188447)) (q (w 0x26ac1978313137e 0x7fc4ca83231786 0x1cc5cb894b13d6 0x17d42f883e903e6) (w 0x143c03b407380d2 0xc8e28080768447 0xbfc179893d133a 0x26c42f881ff1316))) (q (q (w 0x28243d980690f6a 0x17c4191432f80e6 0x278437183368647 0xc64191899d0572) (w 0x27a43bf85f103e6 0x1ec44f2832f0f52 0x1ecc03487b51362 0x1f9a191c0731412)) (q (w 0x1df435f872902f2 0x28243d485f50be6 0x1c7a19bc6e300e6 0x1d9c26084c7166a) (w 0x4042f985f1066e 0x267415c89e10dc6 0x1ed44d887a913d2 0x1dfc19787b113ca)))) (q (q (q (w 0x1cc50487b303e6 0x12f4364444580d2 0xb6c170871f097b 0x278437184450ed2) (w 0x17c40f9899d0572 0x1ec44f2877f0be6 0x1ed44d887a913d2 0x1cc50487b3065e)) (q (w 0x1da425e444580d2 0xc3414c851d0e3e 0x17c408084450dce 0x11160398a090be6) (w 0x3544ac8a1d13a1 0x6444ce84bd819a 0x23ac40481230186 0x25cc0c683a110c2))) (q (q (w 0x1dfc1b6876f0722 0x2794138832f0f52 0x24f43da89b10f62 0x1cc50487b30646) (w 0x64622283f700d2 0xe8a25ec0690979 0x1ac404e44c18faa 0x211c44582b503f6)) (q (w 0x203440388ad11f6 0x15c419b41fb8dc6 0xf4438f843305be 0xfdc50485f10826) (w 0xa4c05444138dc6 0x2ef404184750cd2 0x1644e18413168e 0x14840fd81250092))))) (q (q (q (q (w 0x248c50e89d117ae 0x65c0ce897312b2 0x12f42608185031a 0xcfc15c89e10dc6) (w 0x17cc2f881f30db2 0xcbc3d489e90efe 0x1ec44f282710416 0xc8c49e87b51362)) (q (w 0x1a40398a090f66 0x644222820507ee 0x1b9c1868be683f7 0x17c40c881fb133a) (w 0x1a40398a090f66 0x1d9c26386c88323 0x267415c89e1066e 0xc3416b82db05be))) (q (q (w 0x17cc2f881f30e3e 0x27a43d889e50efe 0xcbc3da89b10f52 0x1a40398a090f66) (w 0x26720c8c19109b2 0x1b8c37389e10572 0x1ed44d8832f0322 0x1ec44f287a913d2)) (q (w 0x1cc3bf8a090f66 0x12d20c8c1f300d2 0x241c45841fb891e 0x6440ff898a8573) (w 0x1a40398a090f66 0x646372833480e7 0x23e42e282ad0e69 0x2cba156c6d91166)))) (q (q (q (w 0x25a16bc11315ea 0x84004432384ca 0xcbe5fa82cd016e 0x1141028299021a) (w 0x8ac0f48128866b 0x8aa19bc0590c4e 0x1116313841380b2 0xf04079824903e1)) (q (w 0x7041ab82cd0596 0x1a2c1b68b08897b 0x26d437c829905ce 0x1ecc4dc89bf132e) (w 0x1804325877f0f9a 0x15c6285871f0e3a 0x1e0c2c1cb090d15 0x1c8437c864b134a))) (q (q (w 0xe043e686091356 0x265c4d0899f06da 0x1b8c3738aa905ce 0xbc428585710d76) (w 0x1554267458b85f2 0x1be448485c38ec6 0x23ac48585c28b9f 0x170410785e11182)) (q (w 0x18542e788fb1166 0x1b2c35c87110df2 0x2adc372899b17aa 0x2684371899f060a) (w 0x1c822e1c2f90dce 0x26ac2e185cf89f2 0x265c1b683810f9a 0xbc435d86e705ce)))))) (q (q (q (q (q (w 0x17922e1c58b05f2 0x22e446285c1041e 0x103436d8879115a 0x266430a8bd5133e) (w 0x19c627c871c8cd3 0x1a8e4cb869b8f9a 0xda2386c2f905e2 0x1c3e5fa8b5b01e6)) (q (w 0x47408b800903d6 0x2fd23a4c241048a 0xe4c004832b03d6 0x1df608e811b022e) (w 0x26fc4dc86f90b05 0x19c43bf87b30f92 0x1a6c4da89ad0c2a 0x1c3414c82e706da))) (q (q (w 0x160e2c582f10b86 0xefc1dd827d0219 0x1b0412482ca8b17 0x24122e1c24f0e9a) (w 0x1aac34642b98572 0x109c23d86528d57 0x1aac3ac46538846 0x13dc32946ab8f06)) (q (w 0x12a403a81208e1b 0x272c02c84e3078a 0x27cc4ed85290e1a 0x1bcc06180150046) (w 0x61c3658a570de2 0x7944b18bf50592 0x2408682471442 0x45c1bb837d12fa)))) (q (q (q (w 0xb9c080811d0236 0x26ec4d3829905d6 0xbe4178820b0b06 0x1a4412d4583860a) (w 0x119c211425b8512 0x96c32b868509ee 0x5401185fb0bfe 0xb2435b86f10036)) (q (w 0x45c00481e517ea 0x4341c082eb023a 0xb9c1bb837d048e 0x23ac485425b8532) (w 0x26ec12d89a68caf 0x141438e425b8416 0x1f2438d470d8dca 0x90c14947d58c66))) (q (q (w 0xe4a149c25f0726 0x17ea3eec2410486 0x265a3f3c62d0b6e 0x1aec173482d96b6) (w 0x210656888b4905f 0xcec423c5c50e6a 0xbc441682cd039a 0xda2445c6d5132e)) (q (w 0x840798bf50656 0x2e340fd89ae911b 0x2234416888b004a 0x18e44de80090fba) (w 0x1ecc08e811b022e 0xb9c38f877f14b2 0x186c27c867105d6 0x265c4d989b90532))))) (q (q (q (q (w 0xbc42bd87d50d36 0x158426741fb85f2 0xdf431987110d0a 0x17ec2ff89970702) (w 0x1adc35c86e7105e 0x160c12d87e703f6 0x96e18282f905e2 0x91a2c1c5290d2d)) (q (w 0xefc1dd824b0696 0x138c2c189510382 0x269455b8bd50f06 0x82c10286330c72) (w 0x1b8c37386e51336 0xdaa2c1caa90f9a 0x9745e483bf0382 0x160c1048241048a))) (q (q (w 0x10417285631356 0x13e42698721099e 0x1b8437389970f9a 0x89a1b5c20b0d72) (w 0x1d8402c89111062 0x19144da89ad0df2 0x8400481f1040e 0xcac39682cd039a)) (q (w 0xdb413187dd0726 0x147424a85550aca 0x7cc10584d309aa 0x1c7c300877f0532) (w 0x19c43d989bf09f2 0xa64119872c8b07 0x108c22d868c8467 0x138c09046978c02)))) (q (q (q (w 0x233434b89ad00b2 0x1cdc47c88fb100e 0x254c36b81870a52 0x3cc00a8023135e) (w 0x26b23eac0c31636 0x2334113869700b2 0x1cd447c88fb1052 0x9400b89b30daa)) (q (w 0x1f5441681cd03d6 0x244b682330676 0x404020811b022e 0x18044de89b90b06) (w 0x1c7c3bf8a590f92 0x1a8c34d84f90ce2 0xbe4178857b06d6 0x89e12d81f3060a))) (q (q (w 0x10cc249855f099d 0x13dc211846708e2 0x45c24a84d284b7 0x7042a08aa486d7) (w 0x3ec0a48433048e 0x12ac249856506ee 0x13545118a4b021a 0x104101825b09a6)) (q (w 0x13dc1b580090072 0x7042a0815c8407 0x158407d81490866 0x134c26a848f0926) (w 0xf142e044ab86d6 0x1a5e08b80088b07 0x93422347d58082 0x80c1f283c1049e))))))) (q (q (q (q (q (q (w 0x167437986f1058e 0x134c2cd85970b3e 0x288c1318377048e 0x135c2b0855f0866) (w 0xb22126c6b90faa 0x93408683c10492 0xddc2ce859f048e 0x288c26b84d304c6)) (q (w 0x1702126c6b90faa 0x20a4163c8fb1166 0x1a842f786a487cb 0xe042b187788b2f) (w 0x22b445c85bc8b37 0x89c50247d59122 0xd6c1234227860a 0x196c090482d8696))) (q (q (w 0x20be36d84a48cb7 0x1cd4445ca9b1179 0x23d4434488d8bc2 0x1c7a448c87d10d3) (w 0x2232455c50b0c8a 0x7c4165488d8daa 0x1a6a121c2430536 0x1a6a462c6e705e2)) (q (w 0x158c3bd49058dce 0xe04173891984ce 0x231450982470f76 0xbc414c83550692) (w 0x1ad42cd48c5860a 0x26ac491c7cd0d46 0x23144a7c9a7127b 0x231618282f905e2)))) (q (q (q (w 0xc1417c82f1129d 0xcd435a8776929f 0x10412e82090bea 0xe0451183b905ce) (w 0xa644828a130f76 0xc14178820b129e 0x258a19ac8c5044e 0x30c250852916d6)) (q (w 0x253e0e685c0918b 0x2566021804505d5 0x28a24b4c94f0591 0xa6419749738a52) (w 0x260e2298684865f 0xbc448283051409 0x262e1f982089313 0x26463458aa70bbd))) (q (q (w 0x180432589a50f06 0x142c38e87211552 0x138c33449938df2 0x269c37186e51336) (w 0xbe44cc8059060a 0x268437c89930d46 0x89c19a83e905e2 0xbe44c489a70f9a)) (q (w 0x14842d54993860a 0x1e0c347873308b6 0x13343908633134a 0x1b2c3e68acd09f2) (w 0x17c42e749959552 0x269c3e6822705e2 0x264c18282f91312 0x23f44678994933b))))) (q (q (q (q (w 0x138c206887511d6 0x26645ea80590c42 0x1b944cf899b07e6 0x267435183e90dc6) (w 0xcd44c489a71326 0x89c18282f905e2 0x142c31c871e866b 0x264e27c871e9313)) (q (w 0x1b9c17881fb0c5a 0xbe44cb83051376 0x7ec2f8899283f7 0x26ec17c89970dce) (w 0xbc41138335060a 0x264e47588ce83f7 0x179c4cac8c10d16 0x265c373857103e6))) (q (q (w 0x1c3a2b8c601136a 0x45c36480090b8e 0x98c397851d0996 0x1b9c1048241048a) (w 0x1df22e3c29912b2 0x171c17382eb0e92 0x15c41fd86550862 0x1f244df89b90df2)) (q (w 0x1c7c3bf8a590f66 0x7ec4da84f90e3a 0x265c373829912b2 0x89c1f483351376) (w 0x82c2bd82f9060a 0x98c10441fb85e2 0x1b1c58082e9044f 0x15c60f985e0866b)))) (q (q (q (w 0x89a2e3c9950bc1 0x134c17582e912b2 0x6ec07e42278226 0xc01c8137026a) (w 0xba41318209000e 0x1e0c44640fd85d6 0x23ac47e873a8bcf 0x1ae435d82268e1f)) (q (w 0x171e3c185c68e93 0x3b409c8017059d 0x2236518868a8efb 0x14a425349958b7e) (w 0x20b2253c0d70686 0x26761df83c106fa 0x9fc123882d1701 0x16d24d8c99d0512))) (q (q (w 0x22d2238c53f08e2 0x22b445c49c391d6 0x1b54107899493a3 0x2302107c5c70f06) (w 0xa241c145c78cae 0x230a32bc3bb0782 0x15942d948c391a6 0x24f637c893c932b)) (q (w 0x278623585610b65 0x2796178820b044d 0x27924f4c45b160d 0x1f3438e86bb0d72) (w 0x26dc4a182f10a1e 0x192c4e349e583f6 0x83e37c820e93d7 0x1e0c39989e90d1d)))))) (q (q (q (q (q (w 0x1ddc2f782e693d3 0xf144234a1d8702 0x28c6559868e908f 0x233447588fd13d1) (w 0xab42e288fb116a 0xab63c181d1078a 0x129e4478845094d 0x211626985f105d5)) (q (w 0x404175488f8226 0x5403848b583e6 0x4dc09982eb0072 0x1ae435d888e93d3) (w 0x1f34519c7210e3a 0x28ca530c50f05e2 0x234c45b4a338a1e 0x254c2e284a714e3))) (q (q (w 0xfcc16bc2d7171a 0x26bc08984d312b2 0x143c35c86bb0dca 0x26f44d981d10db2) (w 0x15ec1788a3314b2 0x26ba544c9e514c2 0xbac247820705ae 0x44c4d986d9111e)) (q (w 0x4dc00a813285af 0xfe42d280091537 0x1b1c15084d309a2 0x26242bd811305ae) (w 0x26cc0e88a890e3e 0x28cc52c89bd0a1e 0x2794530857b05e2 0x18b4371871e85af)))) (q (q (q (w 0x1f2431987209513 0xb3419581b6954b 0x81c05c8a45059e 0x1b9c14c851d05d6) (w 0x23e42308a308173 0xcec0e18735123a 0x2e458882330efa 0x1b9c36a8639135a)) (q (w 0x265c4de82230532 0x28cc16b877f14b2 0x2a944dc861b0af6 0xbc42878a891366) (w 0x18205cc9e514c2 0x70c09b813301ba 0x88e4c98874836f 0xe0c16bc25d077d))) (q (q (w 0xe0a43ac355021a 0x28c61dd83c1050e 0x9f4135c09104d5 0xd5408688750706) (w 0x1b0416648759462 0x129429080c30e9e 0x1b9c3384a33893e 0x24bc46984a694b3)) (q (w 0xf142e281c1116e 0x251449c894b055a 0x18cc31c8711143a 0x1aec35a87cd0c02) (w 0x24ec37089490d96 0x1b8c49f81d10dca 0xab61788905126a 0xf041bb837d1795))))) (q (q (q (q (w 0xab42e747118776 0xab617887cd0d36 0x24da2e7c20505cd 0x7ec4f280b9055a) (w 0x1a6e56888e8855b 0x1e0437f88b78e6e 0x167c1df48d38d9a 0xb9c133825d0ef6)) (q (w 0x24ea4f2c37d0f76 0x184c469852909de 0xa6417382051282 0x1fc250ec6f509b2) (w 0x2fe25984b1017e 0x1b2425a85c90b71 0x2fc297872f091e 0x1d5c3798b1b059e))) (q (q (w 0x17261f485e4817f 0x7ac01280170ca6 0x172412d46539282 0x17261678023002a) (w 0x91a52dca5b0dfd 0xeec0f38a6186ee 0x7045fa8299097a 0x5060a08338897b)) (q (w 0xb9a19cc38105cd 0x296c3ae4ab38532 0x29a52dc6f50f02 0x15c48981c7050e) (w 0x1024206845b0092 0xfdc456832310f2 0x24e410488ef078a 0x25643c0861f0dfe)))) (q (q (q (w 0x24ec26c84f707d2 0x134426b8949127e 0x1b2c37686f10de6 0xb9414c820b0d72) (w 0x155437a8377048e 0x15e1bf83811296 0x22172c4ef0fd9 0x134426a80bd12b2)) (q (w 0x242f98b5090f3 0x25642af84c70412 0x262a55bc4ab10f2 0x24e4269898b92b2) (w 0x5c1644ad189c2 0x242c3ac4adf802a 0x166a575c8e911d6 0x7ec4a14af18f76))) (q (q (w 0x2c0e32c874c95eb 0x4345fa8ad50781 0x2c1e01c8a44960b 0xa6c56ac25f15a9) (w 0xb4e1e082cd05a6 0xdf41bb87c71609 0x17fc35e87769613 0x1adc36282ca961b)) (q (w 0x1adc36282ce9627 0x5160a28000962b 0x43258bc56309a9 0xb5c1734b1984fe) (w 0x17c4f442d786fa 0x101635a840480bf 0x4ca2e7c5cf0219 0xbaa4f4c2f10226)))))))) (q (q (q (q (q (q (q (w 0x2c44583c137160e 0xbc44f4829901da 0xeea4f4c4fb038a 0x295c3e383591612) (w 0x2c1c0994b099422 0x91a583c2990226 0xd241aa8b1d86fa 0x4e2590c3c1077e)) (q (w 0x4440848a4500c2 0x23c0534111836e 0x2cb61958392964f 0x44c1758a2304c6) (w 0x2c5a597c2990eae 0x4d459aca4512b2 0x2cbc50982990226 0x2ce64f482f1035e))) (q (q (w 0xb3c2d186b50ee9 0x19cc12882590d42 0xe3c01c820906d2 0x4bc51182eb0656) (w 0x2cbc5098b39025a 0x1cc414c82f10416 0x4b64f481bb035e 0x7c2097c38f15d1)) (q (w 0xb2409a86f1002e 0x14a439b45a3859a 0x2aae55586d715d3 0x23e451187dd0b46) (w 0xdbc1cf885f11f6 0xa6415287570f0e 0x2ce64dd834112fa 0x1c4104847b0b2d)))) (q (q (q (w 0x4d40f282550072 0xe2c1238b350592 0x284c51182eb071e 0x82c09681131672) (w 0x6144f4829905e2 0x70c0dd8963035e 0xa441228368825b 0x2cd416442458496)) (q (w 0x284c511838b15aa 0x4b412281131672 0x1cc414c82f10416 0x258c0e181af030a) (w 0x276a096c9e90376 0x7ac167424595d2 0x1bcc12242918de2 0x2cd416742458d96))) (q (q (w 0x94447d88f9048a 0xcac1cf836910be 0x2cbc5098a2306da 0x6bc0c287310532) (w 0x1e740dd89630682 0xb32597c9bb1416 0x23ec47c82451556 0x288c1b6839f10be)) (q (w 0x282c3ce8113165e 0x6ec4b18341025a 0xa6415282f1030a 0x17a096c9e91376) (w 0x4cc09b81b701ba 0xa64105811300bf 0xb9a096c2f1025a 0xe3c3bb81b784ce))))) (q (q (q (q (w 0x98c17542458e46 0x1d82555c2991446 0x1d863c8839f152e 0xd4412381131555) (w 0x4b450882f106c6 0x2cd63ee8a22965f 0x1d343938aab048d 0xb2c59a81f10cb2)) (q (w 0x11642194b358532 0x14fc29885a90b32 0xe4c34083330e9e 0x2aac4ac8207007a) (w 0x2cd414c8a2305d6 0x2aba199c20b0eae 0x914511874d0716 0x29141998a130e46))) (q (q (w 0xb3416580ed0256 0xa6417881af165e 0x4b452b8a1113d2 0x1df4588805e8257) (w 0x82c0968a570256 0x44202fc29905e2 0x17c13789290386 0x17e4f482f11376)) (q (w 0x4465118aab1659 0x23a2095c171059d 0x158c268412d9326 0x17c18089b682e3) (w 0x9c43b0405f93d2 0xbc452c805e8667 0xe2e1b682ec80bf 0x6bc08887dd0b45)))) (q (q (q (w 0x168e51182990266 0x21e401c85a5026d 0xa6417580ed148a 0x1ae409546818226) (w 0x1a042d18171025e 0xbc410581131446 0x17e14c805f13d2 0xe7c2d1c86710c9)) (q (w 0x118434746819222 0x1df60978a228ec3 0xb3455587e50221 0x13ec02f48658532) (w 0x14ec12a875080bf 0x8405b80fb048e 0xb2c0e0837706fa 0xd6459083b9059a))) (q (q (w 0x264e14c87c70dda 0x24e447d88bf0ca5 0x45c27088f90012 0x24ec29488d30e6e) (w 0xb9c0208205017e 0x1bd436682990dfa 0xdf44c989490f02 0xd5c1a4810d125e)) (q (w 0xa6416782cd0676 0x14a45958736817f 0x1b3419d8357125e 0x22c42df43498f02) (w 0x194c4f4c8bd120e 0x9456f825b07e6 0x1bfc16388e68ca7 0x194c49c84e1078a)))))) (q (q (q (q (q (w 0x45c00483490592 0x1bcc49f893b023a 0x1bd43c080bf0de2 0x264c4a486cd0dfa) (w 0xee448c810c817f 0xb1e3dd83810672 0x82c05f83499296 0x172205fc29904da)) (q (w 0x23e449c88fb117e 0x14a4469873709c2 0x2c6c00489411276 0xdf41738041040a) (w 0xd5c08682c5125e 0x2dc36682990676 0x264c4a487810dea 0x194e08e80088b93))) (q (q (w 0xa642e482cb0042 0x241c5bb45c9816e 0xfcc4a085e5117a 0x12a245ec25b07d2) (w 0x13841e286ff15f6 0x24bc29488bd1272 0x240798023002a 0x1bcc49f893b023a)) (q (w 0x1bd43c085c90de2 0x30c4c989490d9a 0x9b405f8349016e 0x1c10440bf8532) (w 0x16a417580fb0b2e 0x9544a287510a76 0xdf4489824704e6 0x7040e3802106ee)))) (q (q (q (w 0x2c8416682cb0772 0x82c3e386ed06b2 0x4321a4c29904da 0xa6416684a99556) (w 0x15c5688a5a8b2f 0xbac555893b06da 0x82c35c86f31446 0x2ada2d4c6cd0532)) (q (w 0x91c165825303ca 0x2aac1bf8377021a 0x1d5c14c8a2305d6 0x9cc4a245978b2e) (w 0x71c3e785c99226 0x22f613683b70772 0x252410585a90b2d 0x288a2cbc0bf0692))) (q (q (w 0x165c4a585a98702 0xdf450e40bf817e 0xcec1ab810d125e 0x246608e86968b2f) (w 0x242c2cb8bb31179 0x1e0437f88e911d6 0x264c4a486cd09b2 0x23a605f86f504da)) (q (w 0x27944c9c10d0771 0x279614c87bb0702 0xb2c0f38583127d 0xbac49c893b00ae) (w 0x296c12384f709de 0x22f41b6837706fa 0x239c47d88b30b2e 0x252436687810dfe))))) (q (q (q (q (w 0x252c37a88e90692 0xa6405f84d913ca 0x9b41788305126e 0x2bd4108821f0432) (w 0x2cac39a405780be 0xa444d986d5017f 0xa6408e81170012 0x1c743df89bd0efe)) (q (w 0xd2619d82f10dce 0x26cc2c1c6f90bcd 0x26b44c48645136a 0x23ec403812109c6) (w 0x14a40c3873711f2 0x26bc07986d712a6 0x46c58d800912da 0xd2406180b7023a))) (q (q (w 0x87c10c821d0676 0x1c7c49b81010422 0x26fc3df89bd0efe 0x1c743e489b90f66) (w 0x15c4dd82f10dce 0x194a1a4c05f15ea 0xd2411982cd016e 0x26ec373829905e2)) (q (w 0x9145a4434980ae 0x2e743bb45978532 0x26ec27c83488e6f 0x24144a3434980ae) (w 0x12d41e981f09167 0x1f3438e48bd859e 0xbc450288e98dce 0x20224dac0570692)))) (q (q (q (w 0x33c29481210e1e 0x25f44ed81870dae 0x28444b1811b09de 0xd5c1ac833b0202) (w 0x22cc4da890509b2 0x17c57a821d05e2 0x282a387c34900ae 0x20263e7892904e6)) (q (w 0x9b41db83b9038e 0x1be457f85be9167 0x96c1f483f313fa 0x24a64e8880c84b7) (w 0xf14090c1210b8a 0x8c12d89cb09c6 0x258c16480cf030e 0x27cc4ed8a2103ca))) (q (q (w 0x1b2c37886f315be 0x45c197897d0012 0x251c080811d0236 0x22cc1bb837d048e) (w 0x874178870f120a 0x2bd4108821f0432 0x96e1a4805700be 0x241414c82c71425)) (q (w 0x9b4178834904b6 0x96e02b805f15ea 0x27e01c803d013d 0x26cc4d686d712e5) (w 0x2c6c5448989135e 0x24740d9809f0412 0x1dfc3e489b904e6 0x1b9c136820b0e3a))))))) (q (q (q (q (q (q (w 0x26f412b84f9058f 0x2d24569834f06d2 0xbac28e81110656 0x1d5c4328aab0532) (w 0x94c05142578dce 0x8240f88039007a 0xcbe4c4864508fa 0xb1c04f866b0ca9)) (q (w 0x6cc123825303ce 0x1d5c432851d0712 0x247419787bf137a 0x1c743e489b904e6) (w 0x95c11982cb0e3e 0xbac5558219126e 0x26ec373825b0532 0x17c57a826d00ae))) (q (q (w 0x29a163c20b05e2 0xf426a85a50b42 0x2a24104803912b2 0x247416387dd03e2) (w 0x1c743e489b904e6 0xbac28e826d0416 0xb2c11987571556 0x2bd410c825b04ae)) (q (w 0x1b9c14c82f100be 0x26ec27c80571376 0x1ecc338425780ae 0x1b9c12b89bf058f) (w 0x95e02b82f11376 0xb3416580210405 0x13dc4c584d30d72 0x1d42101c29905d6)))) (q (q (q (w 0x17cc5a887c70a7e 0x131c21983fb0012 0x12ac2af856112b2 0x482197c2eb10f2) (w 0x1d42090c1870db6 0x2c2450883ad0b4e 0x138c43b88c48693 0x20221d6c3c50db6)) (q (w 0x3ec0e084bd013e 0xcbc1a483ad000e 0x94c12a81e713e6 0x9b416682cb0042) (w 0xddc123837f128e 0x80c4e5829905d6 0x126410588b306fa 0x9341f48320865f))) (q (q (w 0x1b2c4a384e303ca 0x93637889f3078a 0x25642068b5d1189 0x2c82190c29907d2) (w 0x134c26b859d0b3e 0xf1412682c90642 0x1ae452b86f113e6 0x251c13684e3065e)) (q (w 0xa641758377048e 0x22cc1be82031396 0x256458d42038416 0x13bc24782cd09a6) (w 0xa6410189db0de6 0x16a450984a90eae 0x2724139891e8407 0x95c4828202849b))))) (q (q (q (q (w 0x86410e82f104b6 0x15c02f8af5043e 0x25143e4867080af 0x251c37382f104e2) (w 0x15c17f805f0602 0x95e02082e68407 0x29fa12dc6d7108d 0x1c7c4a08601041e)) (q (w 0x15ec49c89e71312 0x25243d9894b05e2 0x251c3e489450f7e 0xc8647588c0841f) (w 0x24bc3ad81890d01 0xa444a080f30df2 0xe7a197c36f1512 0x3cc42f892f0312))) (q (q (w 0x73447c8b5b11f6 0x1b9c36b825b0e6a 0x12d40128b5a8693 0xd2449d848f1636) (w 0x45c004832f127e 0xe5419d8111023a 0x1b9c38f86010532 0xcbe4a5893106de)) (q (w 0x1aac05384611225 0x82437c8039007a 0x16841218a891282 0xe4c14985550b4a) (w 0x2aac28e82eb10f2 0xcbc11982cd1232 0x18043bf8299072a 0x1ecc4a584f90e3e)))) (q (q (q (w 0x1f244a287bf1292 0xcd2149c6e70ce2 0x135426889590be2 0xa4c08d856505d6) (w 0x13e4338871f041e 0x251c37382990406 0x17c02b830105fe 0x12ca02bc2f10416)) (q (w 0xe4004405f8a76 0xd741a682468407 0x134c01d8008841f 0x296a149c6c70542) (w 0x2a6c101432f8d9a 0x11e45134203826e 0xc8c1f98071010a 0x91c1b582090866))) (q (q (w 0x80c01c855f0ac2 0x21e41bf837706fa 0x2a6c14982e905d6 0x13ec0898133026e) (w 0xc044cb8af300e3 0xbc4105857b05f6 0x9843eb408580ae 0x1b043bb4261841e)) (q (w 0xbb415082028693 0x71403843ad85d2 0x82c4d382f31376 0x1c6042805705e2) (w 0x2163ce8591073d 0x256c1cfc78304b5 0x219c40d447992ce 0x2a400d8b108953)))))) (q (q (q (q (q (w 0x1ac23e81370272 0x4e644782268037 0x19c439086b90d76 0x17c407e447d8a1e) (w 0x1b1c580848f0e3e 0x143c26a84d10d72 0x14a404240fd8226 0x266c36581890682)) (q (w 0xdac2f98bf712a2 0x82406d80df017a 0xbac13182030072 0xeb41b782930fba) (w 0x25ac09981371536 0x3f413885650b4a 0x1f244d589a9134a 0x44c23e87b30f7e))) (q (q (w 0x15c178820b132e 0x26ca042c0710a1e 0x1d04544834304b6 0x36c06f820912a6) (w 0x18402d8263135a 0xa4c48e82eb0036 0x4dc54d83ad04e6 0x16944de89b90266)) (q (w 0x87c3bf87bf0f92 0x11f407e826d0432 0x21417980b90226 0x143c02b82f10416) (w 0x1f3423e401b80e2 0xbc410580710036 0x24d418289a68037 0xbec17c894680b7)))) (q (q (q (w 0x142c54e405b80b6 0x19a41f484d280c3 0x138c090893d0202 0x2a944cc8bd51342) (w 0xeac13989a500c2 0x7044b5891b12a2 0x86410e81b5038e 0x1c344cd81fb043e)) (q (w 0xbc417f89970f9a 0x1c602b899f09f2 0x26944d0893d0bcd 0x2164cb864b0c72) (w 0x2b3426980450411 0x4844d28101154a 0x26645ea839f09c6 0x25441d5896b010a))) (q (q (w 0x267416b837f0676 0x267c03883bf0782 0x1b8c55489ab0e42 0x248c27c86b90d76) (w 0x1f34386899b0d46 0x87410c821f0422 0xbfc0fd899704da 0x16c178820b126a)) (q (w 0x2dfa038c0570036 0x24e41e284a714e2 0x1724497808580c2 0x1b7c3e681c70382) (w 0x21636f80848173 0x24e431c85831281 0x24bc0428945073e 0x2e41e0899d0676))))) (q (q (q (q (w 0x166c4a4893f1296 0x1c8435a86e10dc6 0x1c3449d84f90ce2 0x9b410c821f0422) (w 0xbe449b82ad0f9a 0x6c02d807105e6 0xe8200dc05705e2 0xdbc02bc70315f2)) (q (w 0x19ec5ce405b8f1a 0x283a038c77b0ef2 0x1c42042c78d0f46 0xeea05ccb211632) (w 0x27d205ec35905a6 0x7c207ec9cd078a 0xc8a00ec01d04a6 0xf404a4121807a))) (q (q (w 0x6d627b8a4a812b 0x2d6a0fdc6e70e59 0xc1c2d442038dce 0x1863e480608423) (w 0x8ca10cc6e90e8d 0xc74474421d861a 0x8ce37c8a3c843f 0x2ffa129c2f30565)) (q (w 0xd8c2e1425b89d2 0xa4e37a88d284c7 0x28c2156c73114a9 0x180c2f342b38362) (w 0xb5e36a8a2885a7 0x3042191c73114a5 0x149c0c5439f89b6 0xeb636b8bb88317)))) (q (q (q (w 0xcca130c3b304c1 0x1bd402d43338df2 0x11f60d8887480b7 0x28ca253caab0fc9) (w 0x1f8400044ab8dda 0x160e3ec8000897b 0xa5a000c7df0001 0x20fc14b4591907a)) (q (w 0xa5e41d82968b37 0x12322d0c8890919 0x221424645a5910e 0x16a646d86b2891b) (w 0x1bea2e1c8dd0df5 0x238c37d45c991c2 0x17ce48388188bcf 0x20322d4c8fb0b51))) (q (q (w 0x219c40b4669915a 0x19c643387fc8cd7 0x1fea340c8f310a9 0x23cc44c46a391e6) (w 0xa5e47982968d57 0x1fca246c8f30919 0x23d442646b391ea 0x1c3e47a88948df7)) (q (w 0x16422c1c8f50b05 0x23d42d2459191ea 0x1cb646f881c8b4b 0x170a3a0c8df10dd) (w 0x23243fa45c391be 0x1f6646488388e8f 0x23efc8c91101 0x227c3fb40019192))))))))) (q (q (q (q (q (q (q (q (w 0x1f9644f88128fc3 0x22723f9c89f112d 0x227c25e47f5913e 0x1fde42d8858897b) (w 0x1fe23fdc85b104d 0x1b9c10e47f990b6 0x98e3768262843b 0xb4a3fecbd305d9)) (q (w 0x10bc52042d38df2 0xc8e1ca8322885f 0x16fa130c3a504c1 0x187c4e243a583a2) (w 0xf5c21548098c52 0x2fa406c64108f6 0x2fe36c81d10c36 0x1d3a409c6d50e69))) (q (q (w 0xba240bc66d04b2 0x2be41ce4819825e 0x207607780089037 0x10a23b0c2750ec1) (w 0x274a413c47b0c9e 0x273a41cc6d10d9e 0xb3a41dc9f7078a 0x1bb414c883d83be)) (q (w 0x181430b89fa907f 0x2c040fe8008908f 0x205e40b874a83fb 0x213636686cf13e9) (w 0x215633986370bb5 0x17e242ccaf90e05 0x16dc42dc67303fe 0x2d3434748678c86)))) (q (q (q (w 0x9cc0298463045a 0x9841c283be8d1f 0xa1c5304261841e 0xe161e083bb04fa) (w 0x9f4437c37d077d 0x12da1c2c385041e 0x9841dd48758786 0x27c17542618702)) (q (w 0x13a45c74877823a 0x22063d381a110f3 0xa6c442c0210595 0x97c12382438486) (w 0x2f41e083bb04c6 0x221e00e8160817b 0x28bc2df48898592 0x1a2a44ac6d5111f))) (q (q (w 0x33c250489791a2 0x227622e84109133 0x255c4aa8be3078a 0x1d603a84a0913f) (w 0x149406788ad8252 0x230660184109167 0x1b6c25080c312d1 0x232612a866c918b)) (q (w 0x231653d8a2f1189 0x2b22464c4431191 0x93e3a8874f049e 0x234e37284f30e39) (w 0x1a2a46dc7230ef1 0x1bb405e48dd84e2 0x9540f840bd86b2 0x1b0416582cd0042))))) (q (q (q (q (w 0x89246fc7510e9e 0x2fd417381cd03e6 0x90c16648e18532 0x9f412348e38536) (w 0x124054427d850e 0x82c0e6801d045a 0x19b43608752850f 0x74040808305a2)) (q (w 0x502474c6ed02c2 0x9f4475c7270536 0x124c5b048f3877a 0x30247ac7250ade) (w 0x4fc14e8495022a 0x238c13e40e181c2 0x235c34643b5876a 0x41c00088028d1b))) (q (q (w 0x324401c033020f 0x4a4093822b01a6 0x238247cc831101e 0xdfc17448e1860e) (w 0xa64183811b11f7 0x241e0a888ec920b 0x244e312861b13e5 0x22d611288b50245)) (q (w 0x246e1bf83811301 0x248e06481030245 0x128a498c30717e9 0x228c53d8a471456) (w 0x1484451c58f114a 0x30c0e682d0926f 0x24ee393874e9273 0x23a249ec08f0011)))) (q (q (q (w 0x253448b854901ee 0x225e44b88ec927f 0x2aea4a0c0011001 0x32c401494587ea) (w 0x4a4093822b018a 0xf32062c831101e 0x1b3c2de85bf03a6 0x73406188b49007)) (q (w 0x22d61838bf5059a 0x1c1e38386a70e11 0xf8a384c2991169 0x13c421f82d1004a) (w 0x1d4425984b70d82 0x1bb42a480f70e9e 0x3e400448b5891e 0x1e8444b8706928f))) (q (q (w 0x2526489889789d6 0x1d3a4a5c0f70965 0xfbc3aa49518886 0x25a62a283ce92c7) (w 0x12ca111c2230821 0x194c269496b81f2 0x25ce21983ef06d6 0x25f62ba856f0865)) (q (w 0x10424a4c9491409 0x2a24c4c059078a 0x2c9a4c5c07d00c6 0x1484251499780ba) (w 0x1ebc1c383bc9333 0x266e18383b6870f 0x54a4cfc30705d1 0x21dc00449a1920a)))))) (q (q (q (q (q (w 0x2fd45ba8b6f003a 0x25b448b8299060e 0x26ca43bc6ed129a 0xdfc4cd49a5920a) (w 0x12c0828126934f 0x26ae0e68bf49353 0x244c4f785bf060e 0x1c1c4738a2f0dda)) (q (w 0x26d648984eb0f42 0x2d3a4e5c271136d 0x4a42ca83c30186 0x274602c845d0822) (w 0x48c00481011529 0x12cc06180e501f2 0x26d64da89ca93b7 0x25244da86cf13dd))) (q (q (w 0x840728652936b 0x13c416582cd09a2 0x123c4e78299060e 0x27961c087788ca7) (w 0x272a4f3c7230f5e 0x25264a489b506b2 0x28124dac1191529 0x148c39949499292)) (q (w 0xc1c5d983b89397 0x291c37a826d0f42 0x13ac3d0870711ca 0x1a1c3ab87d11226) (w 0x26844a649f38af6 0x281a4d0c199031e 0x204c4e949fb8e6a 0xcec4fd49fd93ba)))) (q (q (q (w 0x239c51a89f31417 0x213427587a10e0e 0x272c4d749f39226 0x28d442689f3137a) (w 0x244c3d0870711ce 0x1f424f9c27109d6 0x1f461e083b70702 0x252442689cb140d)) (q (w 0x1e8438388e7146a 0x22524e5c4eb1226 0x4040c281270436 0x277c18382110fa2) (w 0x15ec4e589dd13a6 0x23c440788e70d0e 0x13ac48987a10e0e 0x1f464a489f304da))) (q (q (w 0x4340678bdd1555 0x272e183835712ca 0x239c51a8a0b0fa1 0x213427587a10e0e) (w 0x9c44db89131292 0x1c1c47688d10d16 0x1f4648984eb0f42 0x63c4f9c90512fd)) (q (w 0x177a508c271137a 0xfa41f989ff0dee 0x163c3f481229427 0x133c26985550202) (w 0x27444e684f11426 0x2bf4478880f1422 0x23bc5428ba311ca 0x13ac48987a10e0e))))) (q (q (q (q (w 0xf8a3f4c48f0de6 0x58425b8441003e 0x1a22220c6f301ee 0x234451a87330b0e) (w 0x239c42687e911da 0x244c27587a10e0e 0x11040de824c9423 0x1bcc07b84b309e2)) (q (w 0x27ec4af833b091e 0x284e42687a10d0e 0x3dc50ec4f10965 0x1bcc4a989ad144f) (w 0x149c5098a29891e 0x28d43f487330a42 0x28444e8884d11ce 0x203c5d1848f0de6))) (q (q (w 0x1c1c4778a8511e2 0x9c448984eb0f42 0x21364d289748fd3 0x1f463e889490fd1) (w 0x1fa62e2804f0799 0x1f4648987d1112d 0x281244bc6f31499 0x1b5439947d18fa2)) (q (w 0x25264d388769227 0x4640238081013d 0x241c1805d011e 0x1f1423f898b11e6) (w 0x3841b28a0f125a 0x269e3d78a92813f 0x262c07089970011 0x24744b6899788fe)))) (q (q (q (w 0x82c43b49d19372 0x6644828365030a 0x21de0cf818f0342 0x27e1b28387013d) (w 0x6840c2887713a1 0xe1e4d0819f031e 0x269c330837b11b5 0x30c09448778f8a)) (q (w 0x73410d82d113a3 0x23c440785bf0532 0xb42508c8e7145e 0xcc1144a138532) (w 0x20c4407804b024e 0x1bb41b28a109457 0x1f4413686cf070e 0x2842518c4eb0e0e))) (q (q (w 0x53a519c3590dda 0x1acc4af8079019e 0x254a359c46510fa 0x14c1378129019e) (w 0x284419d86b2947b 0x23c44078a3d0cd6 0x28461c888da8d67 0x28cc3594a3d8f56)) (q (w 0x1bb41c385951462 0xff44778a8504da 0x239c3e887e30796 0xf2e27586cf0e0e) (w 0x25944bf89971255 0x6140cc818f033e 0xf2e1e58a068d67 0x239c3f183c5138d))))))) (q (q (q (q (q (q (w 0xf2c27586cf0e0e 0x25261ac89488797 0x25c449f87c51169 0x6144a4493f86b2) (w 0x67c0c781a10332 0x19841c183bc9293 0x54c2a48a28932f 0x25240d08199135e)) (q (w 0x1acc506494987fa 0x241449f49499292 0x6640c2820b1342 0x110249fc19f031e) (w 0x54c247854906ca 0x6840c2893f135e 0x28c60e68228927f 0x281a2e2c00f0b89))) (q (q (w 0x1f441058949127e 0x133a49fc3cb04da 0x1fa4094494987e6 0xb345fa80c3039a) (w 0x21f414c830710d2 0x203c36784eb08ca 0x1bb44738a2f11e2 0x13ac383835907fa)) (q (w 0xf340a2886a8fd3 0xc1c166486b801e 0x4a40618a338532 0xd643f480531483) (w 0x2a142ca88f1101e 0x1bb4275870711de 0x21f443488028fd3 0x13c42684a4588ca)))) (q (q (q (w 0xe341354a4b891e 0x19dc102897104d7 0x24844ec89d5048e 0x28bc5224a4d9496) (w 0x294e1fe870711ce 0x49c4d781011495 0x277a52ac05304de 0x46c52589d9147a)) (q (w 0x294e2758a5294af 0x294a007c00f0251 0x203c3e887e914aa 0x15542ca83cb11e2) (w 0x23bc542893f0b1e 0x27423f4c4eb0e0e 0x155c4828a330fd6 0x1c1c478880f0416))) (q (q (w 0x1fae1ac86ed09d6 0x30c09480591489 0x23c440784eb1466 0xd6437688e7145e) (w 0x93443b89ce93a3 0x1fac4e8809908be 0x163c2aa859506b2 0x13ac38388ef150a)) (q (w 0x223c473424d8dda 0x21de1028b488fd7 0xdb417785e113f2 0xcec14c89b7073a) (w 0x1fac0e6820d1426 0x4a409380c30202 0x1b3c3e88a4500b2 0x28bc478880f0b46))))) (q (q (q (q (w 0x1c1c4728afd11ce 0x274637a86ed09d6 0x2916137845f1359 0xa6436486730b71) (w 0x123c39187ab1686 0x27244e089cf14a7 0x1eac46d4a558dda 0x25e451e8a0894b3)) (q (w 0x26fa52dc5551406 0x1bb44d789b914a6 0x284c0e685be94a7 0x296c0b4839d0676) (w 0x21dc5004a5b8dda 0x29861338b4890ef 0x49c0618a5b14a5 0x1f4452a80590252))) (q (q (w 0x23c440785a30d9e 0x13ac38388e7145e 0x93452289d10aaa 0x163c1e587d10fd2) (w 0x23bc542893f0b2a 0x1c2126c4eb0e0e 0xe041e5c3b906aa 0x24623f4c7b9060e)) (q (w 0x13c4525893f912e 0x93450349d1891e 0x246c1ab899a849b 0x11fc4c5893c9337) (w 0x46c1c880e10302 0x26b44b6891d137e 0x6144d0899b1372 0x29160cf818f0342)))) (q (q (q (w 0x29563838b4511cd 0x2a563678a7f89d6 0x362448c89108c9 0x15dc4df49419282) (w 0x29144cd8a9d92da 0x63c0d081851342 0x2a960e68a12948b 0x7cc048822915a6)) (q (w 0xa6408d82ef0302 0x1bcc07b83910aee 0x26bc4b6891d137e 0x2684522899b00b2) (w 0x63c0d08199030a 0x1ccc1264a45833e 0x13ac38388e7146a 0x2414539424d8d9e))) (q (q (w 0x179601a85e494e7 0x24b44b381b1013d 0x4a204fca15139e 0x1c12554c04f01a6) (w 0x2abe36786f70fd6 0x26dc50187e91411 0xc1c08682c8956f 0x15541368ab69577)) (q (w 0x3e027800e956f 0x9da529ca531379 0x2b263ed8837906e 0x2b461ac835712c9) (w 0x2bce37683591465 0x9343d2878b156d 0xcc2f24ab78fa2 0x2bd640788f08bcb)))))) (q (q (q (q (q (w 0x1c8c1c885770ef1 0x2bfe4de896d137e 0x266e0c2899b1341 0x4a42f280ad020d) (w 0x16fc007821b024e 0x203c5178afd0b7a 0x1c1447888e711ca 0x1b3c2758a730dee)) (q (w 0x3e1368aff1336 0x259a2e2c1d30b89 0x27c4c0499b916a 0x28542bb897e813f) (w 0x18d41f985fa9613 0x2c4650789cf1402 0x1e5c3d2877f001d 0x2d24168400f8f16))) (q (q (w 0xa6455d89bd0dda 0x2c6608185829577 0x2fd2590c9a9024e 0x2c9e18386ed06b2) (w 0x16fc0e68a07136e 0x2c9c1088a149657 0x2c8441a8276965b 0x9da41ac21b03a6)) (q (w 0x5ac04686a31066 0x13c41b87db015e 0x2364d481270246 0x254a057c1031591) (w 0x26f44df89af15c2 0x7cc06582eb060e 0x13c55482290252 0xa640468101015e)))) (q (q (q (w 0x20c425488351352 0x63c59588bb101e 0x1f5a046c6cf09d6 0x26e44df867b071e) (w 0x2be55d8b2d137a 0x2a4a065c4bd1049 0x26f44dc89bf158e 0xbac18382bf0586)) (q (w 0x20a20b5c29905de 0x5ac0f98229111e 0x40406180af039a 0x2be36781270252) (w 0x2bc4038a2f1655 0x14c0c786cf09d6 0xe041dc408d811a 0x2adc046800e815f))) (q (q (w 0x1dfc3d287970f16 0x2caa007c7d1049a 0x1c1c4738a2f0d9e 0x91a046c4eb0f16) (w 0xc1c4b6416b8102 0xa6417782e70236 0xb0e2478a1c849b 0x1b3c401849d0b79)) (q (w 0x200e33083828d47 0x1d3a419c9970ea1 0xd6441ac2d10d82 0x29344e348378dda) (w 0x17842de826d093a 0xd8c1a88035081e 0x30c0568a13020e 0x74c09381290202))))) (q (q (q (q (w 0x6840e6821b041a 0x15f42aa86ed04de 0x1b3c2df43518aae 0x265e38388e7145e) (w 0x3c36787d106a2 0x28bc478880f0dea 0x2e8c4728afd11ce 0x13ac3c5870711de)) (q (w 0x291c3ac408d811a 0x1bd4575870686a3 0x281c275808d0f16 0x26dc5338a08811b) (w 0x1ebc4dc49a9940e 0x1f145074a1d8f56 0x26a250eca1d137e 0x1ee450a4a4d8a42))) (q (q (w 0x287650e8a0d137a 0xb22514ca29135d 0x2bfa55bc30715a2 0x1c1a539ca1d14e6) (w 0x1bb441a4abb95ea 0x2b1e37989dc906b 0x27ce57f8af313e5 0x27344ee86f30585)) (q (w 0x2bfc48d899e9593 0x2345264ae18532 0x296c5034a4d801e 0x296e09381290186) (w 0x19cc31a847f0d3d 0x285449589ff139a 0xfcc2fb469f941a 0x2c86339863515d7)))) (q (q (q (w 0x23436787d114b5 0x86c4738a2f0b46 0x1e9438388f1101e 0x296e2758a4d0342) (w 0x119443e88690d45 0x21a624784b68d47 0x1eac5044b2b8de6 0x1f5a597ca071406)) (q (w 0xdb4177887714c2 0xa6441a833b073a 0x281c2de83ff0bc6 0x148436786a3165e) (w 0x239c51785a304de 0x8340e688e515fa 0x49c09480c30202 0x1c1c478880f0436))) (q (q (w 0x164c27581a10f4a 0x23400787d114b6 0x1e9438388ef150a 0x2362758a4d0342) (w 0x1092351c4eb132d 0x24b431a83f308fe 0x20d650789cf1402 0x1c1a43bc33b0739)) (q (w 0x1e9435147eb8fd6 0x1d62046ca4d011a 0x239452386f50afe 0x15fe3cb84eb0e0e) (w 0x9dc04d857d0eb1 0x20043a387d900f6 0x2b44a080d9005e 0x74c2bf81270252)))))))) (q (q (q (q (q (q (w 0x203c29385230436 0x291c37a88f10ce2 0x1e5c275870711ca 0x1a8e02c840e8aff) (w 0x28bc152857f0b7d 0x1e5c275870711ce 0xa5c2d4457f8d9e 0x2b406c87ff091a)) (q (w 0x86c0e981270252 0xa942bf81a10b7e 0x23c440785270a46 0x1c1c47386f5145e) (w 0xa5e367879709d6 0x1bcc246c48f144d 0x123c07b88748aff 0x9b452248758de6))) (q (q (w 0x1c1c14b88f11062 0x265e27585230f2e 0x117c51482111411 0xa644cf409b8136) (w 0x1ec04d8276933f 0x200401787470fb2 0x40405680d91282 0xa944cb81270252)) (q (w 0xa5c4788671101e 0x148c29387970e0e 0x74c10d84eb0a42 0x15742328592805f) (w 0x2cac4eb407b8d56 0x1f7c03d8b250786 0x1ffc4008105006a 0x30c05680d91282)))) (q (q (q (w 0x68413781270252 0xa9410d81d3005e 0xa5c54288f1101e 0x1e5c38388ef1746) (w 0x13ac29085230a4e 0x1ee0568940805f 0x253204dc48f1295 0x3664b789710afe)) (q (w 0x104210dc0590251 0xbc2df427788be 0x1e5c38388e7145e 0x1f44367800f011a) (w 0x814177400f89d6 0x9642dc8b49025e 0x1eac3a586c90e9e 0xbe14c86ed0e46))) (q (q (w 0x4a2046c0c305a1 0x203c0258a2b1272 0x32405a84a2852f 0x3e00789ee8abb) (w 0x275c4af88750b79 0x28bc29086cf0a4e 0x1e94275870711ce 0x74c027822c8ce3)) (q (w 0x30c10d89c6809f 0xf0c2578a1309e2 0x16f4376848f039a 0x1aae50389d70b7e) (w 0x1d1e4ee89d11399 0x13c454547d99612 0x1bdc2f047ff891e 0x27242bb8a569003))))) (q (q (q (q (w 0x1aaa49cc97b141e 0x203c29086cf0ce2 0xe8c19d88e7145e 0x13ac38388f10b46) (w 0x1bd446c46718f4a 0x48c08180b306ea 0x126c14b868101fe 0x1bb414c884b093a)) (q (w 0xa9450383470b7a 0x28bc40788e50d9e 0x20c4027833b11ce 0x148c275870711e2) (w 0x168c1d183a10a4a 0x13ac3d2870711e2 0x1ea059c00f0ce2 0x8ac09381290066))) (q (q (w 0xd5c37989568067 0x30c0e682c9059e 0x4040f98123044a 0xc1c14c899f05ce) (w 0x277c2bf89ce81ff 0x155c197429792ce 0xdb41c080d9052e 0x16451480ff120a)) (q (w 0x203c418804f0066 0x1e5c293870711e2 0x3fe29084eb054a 0x134a197c6ed158d) (w 0x13c444b84b3128a 0xdd64d789ad091e 0x21a224dc32f133e 0x244d789ad07aa)))) (q (q (q (w 0x2b2408e811715e6 0x251c4d74671865e 0x212e4a389dc8d03 0x212c0a8835911c1) (w 0x48c405811d0d02 0x40433880c3016e 0xcbc27580590936 0x45c3408670816f)) (q (w 0x126e1978375023a 0x1e2c0a888ed0e0d 0xbc0f989bf0456 0x294a017c29905de) (w 0x23bc26187070f16 0x49c34086690966 0xbc080811d022e 0x26f44dc89af091e))) (q (q (w 0x8aa017c32f09d6 0x49c0f9880b02a2 0xc1c08082e70ce3 0x13ac14c802f133e) (w 0x203c4188708805f 0x212e383868191e2 0x73438389070459 0x3dc45a8a130efe)) (q (w 0x26f44d7895306ca 0x7a411648b5865e 0x238606181cd0252 0xc1c483ca3317ea) (w 0x1bdc191869e928b 0x1c1c382877f0f16 0x7c412482550d02 0x4345198bf50042)))))) (q (q (q (q (w 0x16402980b706fa 0xcbc275820b054a 0x43448340b7860e 0xc1c05b802f06fa) (w 0x148436784eb136e 0x3c3e880ff065e 0x6f422040ff8166 0x123c25984f1123e)) (q (w 0x19cc2fe432386ae 0x1a7e070893c8d03 0x2a92191c0f70645 0x241e094822d0186) (w 0x2a41be837702d5 0x6f423f828f076e 0x28344b289cd1256 0x1d443bf870682d7))) (q (q (w 0x7c40a8825511da 0x2bcc59387090042 0x14c183816b0dda 0x2b44105804900b2) (w 0xf961f2822c9297 0x30c24e8ab7039a 0x1484367894b0252 0x12ac1e18834893b)) (q (w 0x14c0b586ed14be 0x5ae1838ad10092 0x7cc58983391621 0x5ac116822b039a) (w 0x1bdc4c48299060e 0x1dfc3c585850d5a 0x7bc47787070e0a 0x202c3348a7b02a2)))) (q (q (w 0x26dc568849d100e 0x1b3c00784eb0fa2 0x149429180b30a42 0x6a40a440b381fe) (w 0x7c40af8161000a 0x19843938725003a 0x1f143a88ac3106e 0x249c0de88e881ff)) (w 0xff81fe 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289377796),(7,41210692706892892705585328173057646617),(13,15099961385),(14,125355601207437),(23,93804808631195087626774893045524367697941475554538220485108506632),(25,221519073579184833535451881391080984513054594014707716),(35,7416338797642285908103),(39,732891939054749633958316810245),(43,21270102396309607185620504741430034464),(45,2576165636215364894413810775097375),(47,76473561115161943271424148),(48,1121528813467541688),(52,1121523314164293729),(56,9445881516150320775340),(57,1121523314164293758),(58,10367484548974702526484),(59,1121523865061073049),(61,25389360799404313821626372),(66,1144046255405473857),(70,9002857884217955876885),(74,113260906021007),(77,9003002018649834168477),(78,102765963206874462404886548),(79,345758956088623721214741820921064410284048),(87,9445881489759759958192),(89,2765602772212666999146928267411889375353765913),(91,768448992457400599487820306773375162479454032300076905833756652412937),(92,9445818439364708311200),(93,1121530463204868249),(94,633901773084789919550507647136),(95,38690238422648848235536425),(98,589386341256001331539282141983029978144776),(101,162179173105668),(108,66497598511774212911513628),(112,99516473909395),(126,9298185943824139460677),(127,344403642784477609612036511209986827616272),(131,135120634412843012),(134,106115557138606),(136,76773873946534753852440726),(144,113260906135695),(149,9002839869819446468756),(150,3088753),(151,17114325164),(156,70427898931849080717246617),(160,75564874335441879278280861),(161,1711489363026616436),(162,224851335888900),(168,3481897),(169,864776896871931929),(184,1148541614534836374),(185,93090424309049696622772249),(188,9482747972253809844374),(197,316950432568012044582579855389),(200,136904768659640),(218,123708951306390),(219,1076464776895676591),(244,2433305),(246,18777313052093003310028687415124893716),(247,3481929),(253,136901815607460),(254,7785354754355667026052),(257,136901345706132),(263,139101174472878),(264,140200686035094),(268,9335097462319832473764),(269,693273021061321334668216442900),(270,136901815607429),(271,1121520016770474165),(273,111527244178577625526599688),(275,69521204567138108836216985),(281,14093884491596093202494),(289,604183654879801654026058399893),(290,9445881522744840306863),(294,855783446143303710),(295,77380587606836832189685934),(297,89464680070542517336350758),(299,855785096216764551),(301,99136086609449551411879961),(304,9445881522745444335776),(305,9445872477612233072813),(309,8781442908838572581009),(315,812120101421584147895967424520),(318,106115355779217),(323,402932209651448013170482866024389156405289),(328,8449437547608159715461),(329,38388007003775639376035900),(331,76774906928142192220897308),(337,99437395542479395497361416),(341,693273020434064477219409018897),(342,633901773896568258178059108436),(344,11363464596172608667668),(345,9445602263833815277713),(348,3137893),(349,2924873),(350,812122821652252239999162458182),(353,1098999269653291156),(355,1148554810553540792),(356,846777897163456660),(361,38388006967746293205008422),(363,316950433158339382339848183844),(370,123709958037654),(400,3449191),(401,4949472510447700977922732613763088),(407,134702322122836),(409,2576145825245948775514051426197536),(410,8486452634594114191494),(411,18777130473263230519975806581998821396),(412,1148524020201046182),(420,1153061708312854707),(423,103915996954781),(424,1860057023371984990),(425,139100905914525),(437,14497136787),(442,604181237175709337061413158976),(445,140200686117036),(449,106115691282591),(450,9445872482560236585105),(451,42041460253794203241258361167355846681),(453,101166211055679),(463,2596428234245248338204961542815776),(466,13134604255219358801961),(469,810733700538114069),(470,38690238328066110913134612),(474,5213183451793543572551156825915537),(485,5192928280800835027920023736197296),(487,73752592536779443454714057),(498,2353017036079651082966441490939912),(514,1153061708783009985),(517,21269940085032647230299294351254355976),(521,732891938021731965830582026265),(535,633901773564526881900697657544),(541,2531609),(544,4624934147632914851794182187778205),(546,732894658104826098746225115161),(568,77380587521266241387438240),(572,345764770953918766316640000583100774252572),(574,77380033974811248228032657),(578,19275672138467955724196192034754838548),(579,15384998937023700566036),(582,9003002016999761420445),(587,77380587593332631719485609),(589,66498004443748616989376576),(592,12544200349672429617172),(595,9002839869818171211924),(596,3547423),(600,990910679573102740),(604,9445881522748330311893),(606,222652312633348),(608,21269432945554116374103402128552935444),(651,316950433158177232959905800224),(654,136901949825174),(655,126941933718786997387395104),(686,841834288957424684238159142931),(696,1612380483739254887),(703,990909029500231837),(705,216055242866692),(709,77378373754333815486283921),(712,216057524936722),(715,9445881522745175900341),(717,222104838889490),(720,219907963379730),(721,3547457),(722,216059672682514),(724,1878065923584835634),(737,1787998329352675430),(738,107598678058756986500194309),(739,3137895),(740,1801509128234786918),(743,69822587381745132124938418),(746,1062977070777794724),(749,1071984270166614182),(754,13208400238713585721351),(755,1819523526744268902),(761,3383583),(809,5152336221169937724142166387703880),(811,77380144655277889709932703),(813,19275672138467955724088101795205906440),(817,633898146676441616215547707565),(820,3514649),(821,3547421),(823,1121523865933775001),(824,27749744000503272267364692342880780296),(832,9408924972660920205478),(838,15938563402566742966320),(839,2596428235151942540762155099299857),(843,10134536324),(845,3121529),(847,6678437513345004331140),(849,812120101089506725772310945817),(852,134704671539350),(853,2182483191165497522278255888506779115075606475341461454873),(857,5111763967974357449818718236581913),(893,3219773),(899,13872528070709319761976),(900,27040902727097159827783407057550364359878938722329),(902,1153058408905744568),(903,3219805),(904,9445818439364976771232),(907,3449113),(918,3252517),(923,9445881514498905718956),(927,2629913),(928,3252551),(931,9298158911781014765640),(932,9039940542791580713113),(936,1153060608667254972),(938,1148536666329833670),(944,111225898279992691115171857),(958,1148519072197345430),(1000,614087174935496964983746797593),(1002,1535791251587899460),(1003,1153061709319880894),(1004,76169004924598049271513118),(1005,218254266122244),(1006,1144019871287582878),(1007,3285329),(1008,3318029),(1009,1878064823268057156),(1010,3318043),(1011,1121523316177813670),(1012,9408924967160811790512),(1013,316949224343213747899816411172),(1014,122060287942806),(1015,3547445),(1016,108312969494662),(1017,3318109),(1018,3318111),(1019,3350847),(1020,3350797),(1021,3350823),(1022,1040435979876663446),(1023,127007888842902),(1024,1612355194032283686),(1025,9335137999112310874271),(1028,1026930674324283433),(1030,72846230253995843654844549),(1031,3547417),(1033,1711438235534401596),(1034,2596457949339478421835846236176416),(1035,633901773896676373164203933900),(1036,1148519071996018838),(1037,113945981157929734027804704),(1038,959350843269857414),(1041,3285287),(1043,72846082639502610793832584),(1045,97019543903250137147949064),(1046,106115557081245),(1047,102762421305909871135719444),(1048,3547433),(1049,5192923329040604099421529252823199),(1052,125358553636981),(1053,9371972920119111884869),(1054,73751264213560905203613829),(1055,9334881263145614213253),(1056,3121509),(1057,9003042535651371557037),(1058,70428452361207183821914262),(1059,1080990362527146085),(1060,1157562009875103894),(1061,22290052247130344012137752334057845497142175858713),(1062,1026920227554197534),(1066,9408924972107674493094),(1068,97021019935557294798602296),(1069,9408924972660920434857),(1070,693273020434118520414937350149),(1074,76775792421429218527854740),(1075,1148550411634647209),(1076,1098999269653250196),(1077,3099377301490935939078),(1079,9445602261634255282336),(1082,990909028157857861),(1083,96721039014926686779539488),(1084,871548477452536442067221741593),(1088,106389641527147772022104089),(1090,73751411801025943633567877),(1091,564567155770944677131247132820),(1092,4624934140076169162931527503552660),(1093,3121511),(1094,1607855443299598384),(1095,1878064823268057124),(1096,1463731456982974480),(1098,1878069771070382116),(1099,7969952822025367494789),(1100,102762089264516543423946777),(1102,812122821762973238486863740936),(1103,3657610805240278876736633290428276340531888153),(1105,174245675710953281637096638110207630901268),(1109,9187577552925617627320),(1110,1866199586675050582155596822380552),(1113,1967611634693308934275333347287048),(1114,170627395173494494522141001385290016727230986626236424),(1115,13909421561056567459900),(1118,2720984953580710905597455010725046491488092292),(1120,21269757543345609902387198359876403208),(1121,3481959),(1122,69289822828910868576885829710780211268),(1124,1080994217999442085),(1128,3481969),(1129,140754200207544),(1132,1860051525075353650),(1133,1153061709319749822),(1134,13577380161131920236585),(1135,5192923329947593733634870962725032),(1136,27418349749612960583176339359304720392),(1137,73752887558569537844977832),(1141,76471568700152851360637085),(1145,42540427792649317882918576799354167441),(1146,139102919057565),(1148,589386341256073134479670628218760635555848),(1149,869295895098941590),(1154,12953493663),(1155,27040902727096328918118526656634251838621015547912),(1161,1711438235534401628),(1164,1237124),(1165,106115690905630),(1169,693273021504043187489376247827),(1172,2924825),(1176,1098984424568430756),(1177,2629929),(1179,300830882582195411428385475851840590708756),(1180,76473413095295807222513694),(1181,9445872510600199241915),(1182,716152614832693380),(1183,7969952822025367494807),(1184,25389360799403214108672004),(1186,2720953643448528262363061925688388398440718344),(1187,959366236432646278),(1188,1040453574210502857),(1191,13134824938198371442756),(1192,77380587633871627382005948),(1196,109413756452999),(1201,1148536666329833673),(1204,76473561074627897156280521),(1205,73752592536779443454517381),(1209,8043753309119289303172),(1214,14966947999),(1217,1144046262788087982),(1218,8449599696438547349637),(1220,6652887872054543213228190672953369),(1221,62871559003799854209179781),(1224,38689980168233468455075888),(1225,77378373754333815486415022),(1226,9445746394416664543391),(1228,102766848650590000463364116),(1229,5192925808547755367003138810691612),(1230,9445602261634255159453),(1231,106115624247446),(1232,815237300970856473),(1234,1026920231513915456),(1235,9408979022453853921468),(1236,990891432280555584),(1237,1098981675520925733),(1240,9445818439364708139165),(1242,999917878022234247),(1249,3449189),(1253,381158125548291353477066822267460930240537),(1261,25578999646412321781793092993664041692941470924825),(1264,9445818456959042052256),(1266,1153061709118423233),(1267,140204712902849),(1268,1616856044880568356),(1269,136905372803144),(1273,77377930843292972444287006),(1277,1711506405456773180),(1278,114857251049340193074741308),(1285,1711506409550512244),(1288,1153061709319749791),(1289,1098981675319459988),(1291,140202699505868),(1292,3023201),(1293,2892057),(1294,1157494381789184064),(1295,21270183473947890939587346735894306838),(1296,828761848849604741),(1297,104465954152598),(1298,6936804533563372576901),(1300,66498004443726625951449116),(1302,69823140833611887920095368),(1303,3416421),(1304,89466598545432033404174344),(1305,1098984424568430740),(1306,3416445),(1307,3121505),(1308,316950433269001833483577524304),(1309,316950433269001833483577524256),(1310,1148557009375445151),(1311,1153061708313116883),(1312,46527929238317027915013066159938543624),(1313,24759467810112106319369645980161089544),(1315,3383679),(1316,3137917),(1317,122060086517910),(1319,38690238436166247140524112),(1320,11363568183911840456729),(1321,4624939093045141195880642034434112),(1322,316950433453554848111151218744),(1324,1148557009375445182),(1326,115759370139584047006548024),(1327,9408979022452780179644),(1329,1157562001888608320),(1330,9445881522748867182780),(1331,1148557007965921461),(1332,3137889),(1333,115759370031484459931009056),(1334,1153060609539768536),(1335,9408979025203170181336),(1336,3481957),(1337,54708542475576478253187102),(1338,1148519071190605974),(1339,9445854480807251869865),(1340,1148519071995912342),(1341,3416405),(1342,2892117),(1343,2596457950851521315729299831455769),(1344,1044962122311188649),(1345,1044962122311213225),(1346,3514721),(1347,21269615559049534883946869228665438240),(1348,1121523316177961144),(1349,1040450275272892566),(1350,1153060609539637432),(1351,3449173),(1352,1013428677508325526),(1353,9445881522748867313852),(1354,2596457950851078580360731920105497),(1355,3137857),(1356,9408979022453115945148),(1357,7969822190145161576581),(1358,1004408278476128286),(1359,869296994543583401),(1360,77380144655277889710006432),(1361,77380144799410672119652512),(1363,3023207),(1364,693273021504043192437245681669),(1365,101167217893526),(1366,9445872508951536042172),(1367,36573843430036156984000548),(1368,139104663273524),(1369,104465954152614),(1370,828760199313670279),(1372,9002857885867424587923),(1373,10367646696704504954936),(1374,113643749955258444944179256),(1375,9445872513898734166197),(1376,1098999269854716052),(1378,1139543212782207150),(1380,76170444018346974945902664),(1381,96721112801902981215027232),(1382,134702523793558),(1383,9335025395928627650708),(1384,869298644079050780),(1385,7084401004151520624668),(1386,105015844151461),(1387,3416373),(1388,12416393256),(1389,9445872508949925167261),(1390,2353017036080389083352472576360468),(1391,846777897163235461),(1392,77377930852300171699027998),(1393,113643749955258444071575605),(1394,1139511872942481556),(1395,855785096015585430),(1396,114852675792886372042768413),(1397,1071984270166999241),(1398,3514709),(1399,9408979025203170181304),(1400,140204511600833),(1401,139101174407316),(1402,3088665),(1403,3449209),(1404,3088705),(1405,3088725),(1406,3383655),(1407,9445597726145300135966),(1408,116010826121366),(1409,77380587633871627650638012),(1410,633899051710392176277804400800),(1411,972878686729797785),(1413,121510666289349),(1414,77380661366797577248817318),(1415,9445872513899808129203),(1417,1022420481855627428),(1418,1022418282630906004),(1419,1148541614534738070),(1420,14499280467269594955780),(1421,117110136283270),(1422,106115691397292),(1423,1157563659545469103),(1424,1148550411634622665),(1425,1711509154034516028),(1426,812119194395110487953636663321),(1427,139101174407332),(1428,93091568128783305247465492),(1430,7121258454154461823100),(1432,9482747966750613733440),(1433,9261364523722293813382),(1435,89466598545432033873960998),(1437,3449161),(1438,2892105),(1439,106691540900119108827791368),(1440,21269757543346214365297005674597974024),(1441,1153061709319880926),(1444,139100905971886),(1445,3449129),(1450,15385161086953331589180),(1452,2596457949339663010888068264067104),(1457,76473561146694288360972484),(1464,732894659137843769623208861734),(1465,12013912236),(1466,1139511872942481541),(1468,102762273731957281459183645),(1476,633902378359608700676622581959),(1478,8412616123095850721344),(1480,2596457949339663019897467078934560),(1481,9445854496202495353031),(1484,140754200363221),(1485,841834289289484093616735010889),(1486,140204578291884),(1487,1445725857519665212),(1488,38690238206451326640324640),(1489,3514697),(1493,9445602261634255151261),(1495,871548477452536443167740002321),(1497,1720480069606957174),(1499,2596457942085776020266374278848532),(1502,9187541525778134745284),(1505,140754200363189),(1511,887308094182588581),(1512,67102393593621030745907350),(1515,316950432383517580599258161177),(1519,1855553423610183765),(1520,1855553423610224725),(1524,9003056068993059692581),(1529,13023977838920633810992),(1530,1098981675520925860),(1536,783720903834050715),(1538,38690238449665500076744724),(1542,8855464037675323433001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1011682 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10420a4c27f048d 0x28a44d7805910ea 0x57e0d0819902a6 0xa3c4c5869f014d) (w 0x24840b5c9c108fe 0x24f2191c32313b2 0x225c25980a701ca 0x13c423f828f091e)) (q (w 0x25844aa891512ae 0x5ac4ab43238646 0xc8c37989d91242 0x5ae024805901b2) (w 0x12da191c90501b1 0x24c224ec48f01ee 0x8b40e689a106ae 0x23bc5d1815f02d6))) (q (q (w 0x6640c7819f0b0e 0x20c43e88521030a 0x13ac2c4870711e2 0x30c0ad44ab801e) (w 0x133c0808177024a 0x25c4289835709a6 0x12ac35c86f312ae 0xc8c1fe840f07d2)) (q (w 0x15ec08f815f02d6 0x6640c285210fa2 0x203c2c3819f031e 0x1c1c47888ef1746) (w 0x57e27580b30b12 0x10920b5c8871425 0x20c12783e70d32 0x11c05080a704ba)))) (q (q (q (w 0x46402e83f508fe 0x5ac0798009011e 0x26b407086ed06ca 0x26e44b6891d137a) (w 0x63c0d0818502a6 0xa3c4194047833e 0x272448f896f0f8a 0xa3c359405d939a)) (q (w 0x5de0cf8a0d1256 0x1d4433081f1164d 0x2b4407f80f30f8a 0x5dc4d0820b1406) (w 0x67c0cc8ad100ba 0x11c07fc185031e 0x57c24c85231312 0x162438388ef1746))) (q (q (w 0x82c29080b30b0e 0x247a023c4eb0fa2 0x2772059c921091a 0x79403887ab152a) (w 0x1fc424e89d90012 0x8940f982ef023a 0x250450980ab039a 0xa5c09182990186)) (q (w 0x69c06c805b02d2 0xe8c19d86cf0166 0x15542d183a106da 0x14c0258a850b1e) (w 0x13c40788ef0066 0x1e9438388f11062 0x16e15284eb1452 0x12cc07289b50011))))) (q (q (q (q (w 0x72c278848f112e 0x47c02d895512ae 0x2a142c785550af6 0x28a43d2870711de) (w 0x1a7c0c0405b89d6 0x48c080816901b2 0x5ac05980c301e6 0x276a055c55506da)) (q (w 0x25544ab84f1091e 0x1554029805b0156 0x13c2c7833b0066 0x20c454283a30742) (w 0x23c447785a3101e 0xa9451487a50e0e 0x3c27587d10416 0x1b3c1f2405b808e))) (q (q (w 0xe8c57c87068157 0x20c401940b38f4a 0x1e5c38388f1101e 0x284c19d80b3116a) (w 0xf0c05581cd03a6 0x13ac15280f7093a 0x20c402780328157 0x1e9438388f1101e)) (q (w 0x57e27589af01b3 0x57c05580d912a5 0x13ac152805b00b2 0x28bc355405b801e) (w 0xd0447888e7101e 0x13ac3d280b30e0e 0x4041ba40ab8d9e 0x57e3cb849a81b3)))) (q (q (q (w 0x48c33488ef0e0e 0x13c425980c301b2 0x123c27580ab135a 0x3662aa84d48157) (w 0x2a14091858f0202 0x1c1c47888ef101e 0x241fa815f09d6 0x225c25980c301ca)) (q (w 0xcec05989ad09e2 0x275c275848f0156 0x163c0b480c48157 0x203c54283a1024e) (w 0x1c1c47888ef0b46 0x57e02c84eb0f4a 0x72e4078831120d 0x2ac0afc15f136d))) (q (q (w 0x16e023800f00b6 0x16c055c6f313ad 0x74e275884a80b7 0x1c1c4738a351415) (w 0x74c1ac86cf09d6 0x93e10889ce83a7 0x13c41ac8a5f139d 0xa5e24784b31592)) (q (w 0x2de3cb8395016d 0xc1c59383391429 0x8ac0e681f30532 0x4a44058151045a) (w 0x1e2c14b80c3016e 0x1b3c27581d30f2e 0x74e1ac8708816f 0x135a05bc0b713ad)))))) (q (q (q (q (q (w 0xf0c206829787d2 0x30c080855510d2 0x2a1409481270b1e 0x23c4477880f1746) (w 0x123c02c84eb0e0e 0xf96080821086eb 0xd5450a837b005d 0x1e5c3c5894506b2)) (q (w 0x1641ca84eb06ea 0x3c023805b016e 0x1de2017c9d70fa2 0x155c4ef83810f72) (w 0x163c2aa890512e2 0x1e5c38388ef150a 0x1ad4379832f13b2 0x13ac3e8805b005e))) (q (q (w 0x1b3c52a402f808e 0x2cc37d834680b7 0x14c23289b710fa 0xd944de40b789d6) (w 0x72c19d80b312a6 0x2de27582a5016e 0x14c3ed887f08c9 0x128c094848b0096)) (q (w 0x165402d80b7019e 0x203c53d8a851552 0x1c1c47888e711de 0x2de36784eb0fa2) (w 0x19ec1bac12f0fad 0x1c8c3a783631692 0x1e2c4dc89bd137e 0x10963bf87a50f2e)))) (q (q (q (w 0x163c08083e901b1 0x2a142898127081a 0x1641e2880f1746 0x2dc47888ef07fa) (w 0x15ec08f84250e0e 0x11c00784eb0fa2 0x281a017c02f0932 0x1c1c4738a350e66)) (q (w 0x26f206cc6cf09d6 0x364212c7a50f2e 0xbe023802f0dda 0x28d439981d3140d) (w 0x23c4407883111ce 0x123627586cf0e0e 0x1ccc24686ed140d 0x13ac38388e7146a))) (q (q (w 0xe544d4448d8d9e 0x3c24687970f16 0x239a017c02f008e 0x1b3c383848d8fc6) (w 0x28a224dc4eb078a 0xcec45b43238646 0x1bcc3cb816b0e0e 0x54c4d788b501ee)) (q (w 0x63c19180590416 0x13ac0c281990342 0x2594247844082d7 0x266c4ef444193ba) (w 0x2b4449844ab943a 0x20c411681cd0332 0xcbc275870711e2 0x63c1918059152a))))) (q (q (q (q (w 0xbc0b581990342 0x161600786cf008e 0x2b442208a5f0955 0x16143cb878b065e) (w 0x1f4419183fd02d6 0x61402386cf001e 0xbc0c781a10332 0xc8e0d089b682d7)) (q (w 0x1106496828f141d 0x3fe1918a9501fd 0x1bb452f8441013d 0x1e2c568805d02ee) (w 0x6640c280ff0f2e 0x176191819f031e 0x29ca04fc3c50919 0x1c143cb878b0dee))) (q (q (w 0x5ac02e809f0e0e 0x1f4401781a1031e 0xbe02386cf09d6 0x176367804714fd) (w 0x119207fc8910799 0x5ae1a388510fbe 0x1e423287f91105 0x4f40008810868f)) (q (w 0x48c1a3814d0162 0x16fc0e68a130186 0x72c025805302d6 0x1b3c15280b30676) (w 0x239c517866b101e 0x16544788831009e 0x13ac38388ef150a 0x464004404b865e)))) (q (q (q (w 0x225c1f784d5022a 0x151429984f10866 0x26b44b689bd091e 0x163c2aa804b135e) (w 0x13ac38388ef150a 0x3fc4a78a128097 0x72c09180530186 0x2cc1d0833b02d2)) (q (w 0x239c51785a30d9e 0x203c1978831009e 0x294c275870711e2 0x3c3e8804b0aae) (w 0x163c2aa8595005e 0x13ac38388ef150a 0xca025c05d008e 0xa94025805902be))) (q (q (w 0x20c4027880f008e 0x3c275870711e2 0x1c2437989708097 0x3fc2de40b1920a) (w 0x239c51786cf00a6 0x20c440780b081ff 0x1d1a058c70711e2 0x155427580b106b2)) (q (w 0x4040e68b2c8163 0x155c07f8127045a 0x13c4078a950162 0x16542c788f11062) (w 0x13ac38388ef150a 0x23c402c80c48163 0x2cb2062c4eb0e0e 0x73439980c50aae))))))) (q (q (q (q (q (q (w 0x49c11680330202 0x163c02580b100b2 0x20c451a8a85009e 0x23c447388ef101e) (w 0x13ac3e882a50e0e 0xce02386cf001e 0x14cc5a186790865 0x26e454e89bf0a8a)) (q (w 0x1e943bf8425135e 0xa3c1dc404b8f16 0x1f6449c891706b2 0x13e48d8307120a) (w 0xd6407b81c90e21 0x24e44f9809912e2 0x13c18389050fb2 0x1dfc2bd811f0096))) (q (q (w 0x12e3cb878b0f4a 0x14cc27889630865 0x26fc4d6848f0a8a 0x1e2c3d28425135e) (w 0x123c278893e809f 0x27744e68a150efa 0x266183835906aa 0x1a84058c4570865)) (q (w 0x11fc2a285330ca6 0x273c50a89df141e 0xee40ac83810392 0x9041248255160a) (w 0x28cc471802103e2 0xcbc18380991262 0x47c0258163009e 0x1e2c3bf820b0af6)))) (q (q (q (w 0x19e45a1404b8f2e 0x14cc2198573009f 0x26bc4dc89bf0a8a 0x1e2c3d2877f084a) (w 0x47412282088133 0x2b84126897f1302 0x177414c8307120a 0xce2062ca731236)) (q (w 0xc1c14c83e50ce2 0x2c9c4708af281ff 0x26407fc0ff142a 0x1e5c3c5804b00b2) (w 0x3c27587d10066 0x1bb406c4033805e 0x23b2025c49b016e 0x198454940999186))) (q (q (w 0x3663768363016f 0x10cc5a484431525 0x1f5c28a85730cf6 0x4bc06c86ed00e2) (w 0x10944dc89bf01b2 0x12c3bf87a50f16 0xbc023800f0fa2 0x1bb40e9404b8066)) (q (w 0x20c451a8733140e 0x1c1c47888e7101e 0x11c367800f09d6 0x14542a741158096) (w 0x2e414781bd0fd2 0xc1c5068a151256 0x28c2168096827b 0x3ec23f854d000e))))) (q (q (q (q (w 0x273c507892d0e4a 0x2c144d3874d02b2 0x7c4120826304aa 0x2bcc471801d0042) (w 0x4f43768359164e 0x3fc024805900a6 0x82c08f8307120a 0x4543bf87970f16)) (q (w 0x15ec01984990096 0xbc00784eb0fa2 0x73421e8026803b 0x89400484330092) (w 0x14640aa81570456 0x5fc0f9803d0126 0x46c1c8824d0302 0x2a744df896d01c2))) (q (q (w 0x24740a9818f030a 0x23c4418819f0342 0xa1a013c4eb0e0e 0x604509838915aa) (w 0x15d4049846f0676 0x151c4de84330526 0x1bcc2a480f70a6a 0xe240c040338236)) (q (w 0x10cc12385750126 0x152c29b828b0502 0x26b439989bd070e 0x46c01989af013e) (w 0x26e40a981850d9e 0x68448e818f12da 0x20c44738a35033e 0x9c275870711e2)))) (q (q (q (w 0x1f440178047001e 0x1e2c57f4027803a 0x684013877f0f2e 0x312013c01d031e) (w 0x1f44105805d143a 0x9c00e818f0342 0x1dfc3cb80c48067 0x6843e8820b0066)) (q (w 0xce013801d031e 0x11bc0be81570149 0x46404784330aea 0x24c23780a48097) (w 0x12c004807d0866 0xcec1498ad08097 0x13ac3c5805a80bb 0x245c147838680b7))) (q (q (w 0x63c4bf897b12de 0x3840254097833e 0x2734147854b0a6e 0x12e4e48955123e) (w 0x2454123838311d5 0x316144828f04fe 0xed413e837911e5 0xe1c062892712c2)) (q (w 0x25c02581770dda 0x67c0c2820b00b6 0x12e275819900ba 0x11bc33a83f708b1) (w 0x24c202dc5750126 0x8b454a81cd065e 0x1740258059013e 0x1e2c38388f11062)))))) (q (q (q (q (q (w 0x740cc80270066 0x1f443678047005e 0x2992007c00f09d6 0x27ba00ec6ed0f56) (w 0x286c093400f801e 0x200c35240278b1e 0x187c4f7402f877a 0x8142fc400f801e)) (q (w 0x1eac06c40338cee 0x1fa41448070808f 0x1042025c7b90702 0x8aa02ec593167a) (w 0x22f204bc3a11266 0x1bcc14e80e50256 0x47426940c5912e 0x4bc3bc40e187ea))) (q (q (w 0x36639187ab01b2 0x4a207fcb3f0b29 0x2a5c3af41158e7e 0x171c3af413d8742) (w 0x5565428594829b 0xa2413f837b0e6d 0x291c3ae41578f72 0x58e1e288b282bf)) (q (w 0xef20b5c8410b79 0xba0bbc28f0362 0x1f14147847f0362 0x5f646288a4805f) (w 0x726278848f1291 0x872007c00f1409 0x2ccc004872f065a 0x1344364811d022e)))) (q (q (q (w 0x123c27987bd0f62 0xc3414c86e711a6 0xd841c780708397 0x24dc3a84071869e) (w 0xb340f882550186 0xa643738bf5043a 0xcb447141d3861a 0x16e4364851b0e5e)) (q (w 0x6443de87b10c66 0x89637388d3091e 0x12cc25a843d07c5 0x72a002c00501ca) (w 0x64411286330b72 0x271a072c299061a 0x47410441cb80b2 0x288c173867b048b))) (q (q (w 0x4a2126c2990ef6 0x4ac43080c30e2e 0x98e1b6812f0742 0x15f410180c31159) (w 0x7bc1148989039a 0x7cc093880b02a2 0xa6451182e70202 0xa1e1e28621061a)) (q (w 0x30c166833b1029 0xa2e3cf8523115a 0x30c2e089290251 0x2fd41668293839a) (w 0x36414c896500e2 0xd940f88bf4865b 0x218443b432f96ea 0x49c0048717043a))))) (q (q (q (q (w 0xd1e080811d022e 0x219408882430725 0xdbc1a3851d1556 0x3944b889df0487) (w 0xc34373877f0f62 0x1c44d5822886f3 0xc40580fb02a2 0x7cc1048129000e)) (q (w 0xd1c09582eb0186 0xdb41c7812f0f3e 0x47c06c824d13ba 0x234c14c86e70416) (w 0x1c65e18633061a 0x1c44ef87930485 0x82c1bc88d312e2 0x201a038c30d0dce))) (q (q (w 0x90e08081270fc6 0x1b6c18683799446 0x7c21c1c621078a 0xc343738bf5043a) (w 0xe74080882a870f 0x1f741c3833b0222 0x1dfc3d8838306da 0xa2a1c1c30d0416)) (q (w 0xa64126832d06da 0xde2126c8b30db6 0xf1436d862106da 0x1d1450a432d861a) (w 0x116c1ce86a10f26 0x16e44c4833b0d92 0x9740f78861070e 0x202c38b824104ce)))) (q (q (q (w 0x47425f81270412 0x82c51182e70202 0x2f0c319871d0c42 0xc3436d83c50516) (w 0x4421bcc6e70532 0xde43ee83870486 0x2f0c319824d065a 0x1c436d83c50706)) (q (w 0xc34373820b0c42 0x49c0af880480e3 0x1c44f7415f8202 0x73419d81fa80e3) (w 0x5444308229073a 0x30c094880b0e2e 0x277c3108793094e 0xdb453c86e713a6))) (q (q (w 0xc3417581f30a3a 0x7a411442438532 0x93606181cd0252 0x25941a784a717ea) (w 0xa6417581f31556 0x2d24330874c879b 0x256426b86bf048e 0x1ef45e186330412)) (q (w 0xf14459828b079a 0x2aac37386210db6 0xdb414c830d05d6 0x394121851d0712) (w 0x135a1f2c11b0416 0x81c0348009092a 0x734114861513da 0xe7419d8bf5043a)))))))) (q (q (q (q (q (q (q (w 0x202c38b815110c2 0x129c3c980c30252 0xdb40f983e513ee 0x46c28e82eb14f2) (w 0x1b9c14c830d00e2 0xf961e1840c80e3 0x202c07c81ef096a 0x4641f481270012)) (q (w 0x1426884cf0202 0x1096373848f09e6 0x3c0e58071138d 0x544518820280e3) (w 0x49c004880b01e6 0x40408e811703e6 0xc3414c8a2305ce 0x155c3c28b908883))) (q (q (w 0xcec09789bf08b3 0x22b406182cd0256 0xcba237c2990a46 0x11bc4de80d90fba) (w 0x254c4d986db12da 0x7cc126448d9166 0xbac2538bf5049b 0x12341c6811b15a6)) (q (w 0x2e3445989530882 0x39414c830d135e 0x82c03889b30c42 0x3c0e589c70dce) (w 0xc3414c822480e3 0x130c3d8871c81cb 0xdb41b78a2313be 0x1b22112c30d0dce)))) (q (q (q (w 0x130c2dc851d0ee2 0x2f0c38e86330976 0xc3414c86e70f62 0x4443ee8386891b) (w 0xd1c24dc51d0223 0x26bc1868971044a 0x90a112c0e5091a 0x277c3c982250236)) (q (w 0x82c07289af091a 0xde4261811081cb 0x82c1c1871d065a 0x1234072830d0dce) (w 0xd3c56d411193de 0x74a112c9670866 0x1ef411287931692 0xf1414588b3079a))) (q (q (w 0x1b9c10586210db6 0xdb414c830d1556 0x15bc2ba89ef0a3a 0x3942aa81110236) (w 0xcbc4de4111891a 0x1b6c4b687dd08de 0x74e45989531366 0x22c456852102b9)) (q (w 0x10cc56982470186 0xe240ba817b094e 0x46c2b78575071a 0x22cc4a9844103a6) (w 0x4444d98b8d0c42 0x82c18680e5091a 0x12d2045c9c70dce 0x1c2072c4b31616))))) (q (q (q (q (w 0x1c60e5800f0116 0x1e7c29383411029 0x4465cf839c8117 0x57629280cf1145) (w 0x290a0bac6c309ad 0x13cc25784b50a42 0x13cc259417b891e 0x3e407241d3891e)) (q (w 0x90e27489c6844b 0x2ccc112407180e2 0x4741fb86c90012 0x134426786550bd6) (w 0x123c2798191000a 0x89618682990dce 0x2a4a145c11b14f1 0x8944e0432d8f52))) (q (q (w 0x96c212897a844b 0x404093880b03de 0x13cc26784d107d2 0x189c606432f891e) (w 0x1da412d8a0e86f3 0x202c36482e703de 0x49c32a85eb0be2 0xfa408088d30322)) (q (w 0x133c2688299061a 0x1b9c105848f09e6 0x8ac0f481268707 0xb9c51181f30202) (w 0x7cc17541e98532 0x7a41b68347012e 0x9c41a3c299061a 0xf921e6c9d90f4e)))) (q (q (q (w 0x155c405817b03de 0x4041c181270f26 0xcbc26784d107d2 0xde41e6848f09e6) (w 0x896373820b044a 0x1e9c138861b068d 0xa2a1a3c9c51392 0x25ec212c299061a)) (q (w 0x23e443d4441941e 0x10944ba446f9312 0x9c422e846f13ee 0x10961bc800f0882) (w 0x9c422e88f90d19 0xde421287931406 0xe840b48126884b 0x17443d85a3101e))) (q (q (w 0x9c43d383c51312 0x98c0f443a188ba 0xe844fb8299061a 0x1b9c50187a704e2) (w 0x2a1a131c379001e 0xdbc501827108ba 0x98c3c985570743 0x72c1128347084a)) (q (w 0x2d02112c00f00e2 0xe0c3bf83e90aae 0x13cc19788d3099e 0x2b4c166432f891e) (w 0x4a408080c31556 0x22cc43d880f024e 0xcbc4d78b8d1312 0x188422e8299061a)))))) (q (q (q (q (q (w 0x8944d989b9135a 0x1c400786e70396 0x80c3f884b4844b 0x211408e800901f2) (w 0x13cc0c880050caa 0xc3414c86e7091e 0xd1e1a389ac8707 0x11060bd83c300b9)) (q (w 0x243f880f90405 0x19540bd8845023a 0xc3446981910efe 0x123c27980050532) (w 0xde4373820b079a 0x234c3bf844082f7 0x26e44d7845d061a 0xd1c1bc86e702f6))) (q (q (w 0x1e4c1d0417b8396 0x2b92131c42504c6 0x203c4de81290186 0x1744a9887b0f36) (w 0x117418688b30822 0x5ec13189b9171a 0x15540e5834706f2 0x1c6038800f044a)) (q (w 0x163a0bdc7a911b5 0x112424142258a42 0x1c6121807084c7 0x11f42c582690219) (w 0x277a121c1b10566 0xa4c51943478096 0x259c1ab829397ea 0x27dc41d86db1166)))) (q (q (q (w 0x16430083470096 0x255c293858e868f 0xd641ab88a713ba 0x9b409383b90e2e) (w 0xe8651181e90202 0x2fd4519824d05d5 0xe841b683a702be 0x25c42ab829909b2)) (q (w 0x291c3b1415f920a 0x4a41dc880506da 0x2c9c1c380c30492 0x1e144ee835915e6) (w 0x1be44b8855702be 0x82c4ea89050172 0x180438e84d911a6 0xc743e5871b0c66))) (q (q (w 0x148c5c8415f8dce 0xee419d8ad10493 0x18040f4828704da 0xf1445986db0e36) (w 0x1b9c38e84d900b2 0x1b6c149424d863a 0xa1c1aa8246850f 0x1804126837d06ee)) (q (w 0x136402c83c50e36 0x93618e86e70e3a 0x9320a4c2890291 0x2b4414342898f96) (w 0xf1445982890f0a 0x1c6c300871d09b2 0x164373831d0f96 0x234c1a3815f13de))))) (q (q (q (q (w 0x1f2c38d871d09b2 0x271c02c86e7063a 0x277a0afc00f00e2 0xf141434289891a) (w 0x259a1a3c0590527 0xd1c1ab83550efa 0xe8602c83c51166 0xa241d0848d13ed)) (q (w 0x1c6c30084d911a6 0x1b9c3e5871d0986 0x3c03889c7063a 0x56407d428982be) (w 0x28cc33080070ea2 0x82428d872f043a 0x1b241bb810d048e 0x147455582eb0172))) (q (q (w 0x1c6c31985b90532 0x47c373831d0f96 0x130c25d88d30416 0xc7437387cb0e3a) (w 0x1c40af82890eae 0x20ec46040b9801e 0x1641978b310a46 0x273c313845d09d2)) (q (w 0x1dfc53187b5141e 0x1dea0acc31d072a 0xa641c083390bde 0x277a144c9cf02bf) (w 0x19fc3bd432f82be 0xa1c1aa810d06f6 0xa1e1ab82868743 0xf1445983a112ce)))) (q (q (q (w 0x57c4fb43a180b2 0x1804144832f0742 0xa5a0afc20b0caa 0x49c20686c70202) (w 0x30c4038873059a 0xa261e288ad118a 0x1c7438d84d902bd 0xc74373815911a6)) (q (w 0x56605c800f00e2 0xea40afc21d0011 0xfe4034829905ce 0x64400284cf0caa) (w 0x1b9c105848f09e6 0x286c2c94297863a 0x30c2ab832f8252 0x241451989710743))) (q (q (w 0x135c36185fa874f 0x24042938154879b 0x13a4149415592ae 0x11741d08a328527) (w 0xa4c4f889a512ea 0xde402c84e9072a 0xa642e74293938e 0x165451b8b228743)) (q (w 0x27d422e86d70a46 0xea41d0441193e2 0xc7437389d70526 0x5643bf800f052e) (w 0x1ea1d0c0b900e2 0x49c09485e50b8a 0x149c4078a2f15fa 0x293c46b88cd1196))))))) (q (q (q (q (q (q (w 0x117436a86f90d12 0x27644e989dd13aa 0x1ee1bc805909d2 0x11e40f4820d05a5) (w 0x22cc4ae8ad112c2 0x1d5c007831d078a 0xcec1bc805909d2 0xcec1d4841106ae)) (q (w 0x13a41d0807b0526 0x1dfc3e08297138e 0x1c418e86e7054a 0x1ee0ac80b9001e) (w 0x1b9c38e84d9074d 0x27643c7845d00b2 0x7a6007831d11a6 0xd5c4fe815513b9))) (q (q (w 0x1e3c0f4833b06b2 0x136446989d908ba 0x3c18e86e70e3a 0x1e3c3c28a0c82ab) (w 0x1b1c16641e98526 0x4a408080c309ae 0xfa4457880f024e 0x11743c780ff0b2a)) (q (w 0x237c290828913e2 0x3fe02c820b03d2 0x58e4f8816312c1 0x27d436b852316b1) (w 0x58c22e878f049a 0x3fc19d835906ae 0x18044e3805902aa 0x1ec38e871b09b2)))) (q (q (q (w 0x1c418e86e702b2 0x2cc203dc0b9001e 0x164220805d078a 0x27dc313845d09d2) (w 0x1dfc3da8a0f139e 0x8444ef40ff872a 0x58c1e2828682b3 0x20ea0f4c05913e2)) (q (w 0x9362aa805d0422 0x269c53384430865 0x27dc4fa856d0ae6 0x3f44594287868e) (w 0x1e6c1438ad106b2 0x5640f4845d049a 0x130c300824f00b2 0x234c38e871b09b2))) (q (q (w 0x155418e86e701fe 0x3fe105838281fb 0xd5c291817d0b1d 0x27640b18a0d078a) (w 0x52c4a0415989d2 0x2c8c51c80ad006a 0x28d436a81270252 0x22bc45289dd101e)) (q (w 0x164c5a083c50792 0xa940ac845d00ba 0x13a43e0877f063a 0x271c02c837913de) (w 0x17201ac55501fe 0x1760ac83c508ba 0x22bc19d880f1481 0x1b5c29185931722))))) (q (q (q (q (w 0x1744f889f508ba 0x1b04464874c80bb 0x4a406182cd0592 0x14842c788af101e) (w 0x17602e835911be 0x117c46288a50b19 0x6f446f89270a42 0x28341e280bd06ae)) (q (w 0x1e3c3c289f102c6 0x180402c815500ba 0x1c7438d89c709b2 0x155407e803511a6) (w 0x1c418e80b900f6 0xd600786e70416 0x6404984490141 0xf8c21984cf00fa))) (q (q (w 0x74c21e853512fa 0x123c27980f7096a 0xcec5aa405d8dce 0x1b6c3f14071918a) (w 0x64054891480f7 0x98c1ab83b3003e 0x1fc421e82c907c6 0xfe44a384b503a6)) (q (w 0x13cc00287cb063a 0x253203ec6e7091e 0x28607b89470232 0x154401283570591) (w 0x74c21e851507c6 0x133c26980a1096a 0x644002865500fa 0xc74373848f09e6)))) (q (q (q (w 0x281a002c7c10f96 0x67c00289d70a46 0x82c0c28199031e 0xd419187c10af6) (w 0x1b54527407d801e 0x27644e989dd08ba 0x2863e087cb0efe 0x21cc4c4845d1405)) (q (w 0x2e627483c5118a 0xd5c03e80a1109a 0x140d089c706f2 0x6140cc818f033e) (w 0x1f2c18e857b0416 0x1f600780350646 0x227c1e2807b10e5 0x13a44ab896112b6))) (q (q (w 0x144e3837900fa 0x82c2bd83230f96 0x63c0cc8185001e 0x2472002c035033e) (w 0xc740a9896d00ba 0x63c0d0818511a6 0x90c48f405d833e 0x90c490407b92de)) (q (w 0xa3c1e0407d92e2 0x2864a6891706ae 0x28432b83571341 0x67c0c78199030a) (w 0x25fc29180b88143 0x25d44a680bd06ae 0x6140cc818f0416 0x1ec03e80a1120a)))))) (q (q (q (q (q (w 0xc8c18e871b0c02 0x63c0cf800500ba 0x1600786e7006a 0x147a01ac48f112d) (w 0x64210405d8e2e 0xc34007407b8852 0x2861b5800880fb 0x28420a8b1b0969)) (q (w 0x1c7c01a848f01c2 0x3c27e86e700fa 0x31400440a1800a 0x82c01a848f01c2) (w 0x2f61388a028173 0xe8c42f8a3513f5 0x1b6c004821d0676 0x1472062c11d13ae))) (q (q (w 0x27ba07ec4d50ede 0x192c3bf80bd018a 0x1b9c38f836b0f52 0x3c00284fd01fa) (w 0x31603e80a1136e 0x21841018b4b166d 0xcec1b483a301e6 0x8240048241043a)) (q (w 0x1344173811703e6 0x1b243b3872b0ed2 0x1c7c300877f0416 0x3f63d482990dce) (w 0x3f207fc4cb0669 0x82c07f85b9017a 0x247434789b8817b 0x28c10181cd017a)))) (q (q (q (w 0x10cc1b4808901e6 0x24120825d043a 0xb9c08b82090242 0x1cac3b4872909a2) (w 0x106c07f86c90ece 0x3141f783f5083e 0x1dfc10587a90516 0x18e42dc864b0c02)) (q (w 0x13f4373807d0e3e 0x28e14c8005001e 0x2f6364874302bd 0xdac14c86e701c2) (w 0xdbc0ae40c589fa 0x258426f86db0aae 0x27c44ec897b141e 0x155c1b7833281fb))) (q (q (w 0x25c44ea89df01ff 0x253407f895c8233 0x137c26080cf12ce 0xcec07e82710232) (w 0xcd45ba821d0202 0x128a07ec20b0012 0x33c07fc58f14fa 0x155c26f86db0a4a)) (q (w 0x25b44df89af12a6 0x2407e8b751366 0x1dfc1b580c50912 0x15ec3e986390b72) (w 0x13f4373871f0c96 0x316105849b023a 0x31408b84cb0179 0x16e4105849b023a))))) (q (q (q (q (w 0x15ec3e982990c72 0x13f4373871f0c96 0x2fd41b280fa817b 0x1d4a062c6e70406) (w 0x95421980fb0a96 0x3140f882510256 0x135435f84930aea 0x114003800301c2)) (q (w 0x46c55582eb0412 0xa6405187d3017a 0x192c105857b023e 0x1b9c03e871f0c72) (w 0x284002800f09fa 0x1e44282cc8007 0x1a0a03eca470eb5 0x254419640a184d2))) (q (q (w 0x2f6186871c8147 0x1427e86e70006 0x8343454003801e 0x31646885bf0bc2) (w 0x242c4868a2f0642 0x155c3ac80fd9212 0xfd408e84d48233 0x48624a8008823f)) (q (w 0x25c437c86d50231 0x92208cc9d513ba 0x52e4bb89ff0aae 0x7cc0a582d3140d) (w 0x87419d83a905ce 0x1dfc26881170012 0x1c7c31c871d0f82 0x241414c86e7063a)))) (q (q (q (w 0x1b6c26f84fd023e 0x272c40788c682a7 0x52c37c82d30bc2 0xcec1d482e703e6) (w 0x54c24a8009043a 0x1dfc08c84df0db6 0x1c7c31c86010f82 0xc7438e89050532)) (q (w 0x46627e811f0dce 0x52e2c78a690eb1 0x137c2ab85230df2 0x274c4ba89f513da) (w 0x434471872e82a7 0x108a0aacb1f0a36 0x874004803907ce 0xbac216844b021a))) (q (q (w 0x132426385791556 0x55436484950926 0x280c50481530232 0x82c2bd8299120a) (w 0x1ed43e087cb0efe 0x1c7c31c85b90e3a 0x2e427e86e7063a 0x3c27e8003063a)) (q (w 0xa641454003800a 0xdb407e875a8173 0x1be436a83b5076e 0x25dc4bf891706ae) (w 0x26044ba894d12f6 0x18e4482877f0416 0x1f2c3e087b50c02 0xc8c18e871d0e3e))))))))) (q (q (q (q (q (q (q (q (w 0x6140cc818f033e 0x1b9c00284fd0006 0x151425c4003801e 0x165c1c340058cbe) (w 0x9540fd400f861a 0x1c8c2cb800f0e9a 0x3e18686e70f52 0x3f62ab836f0279)) (q (w 0xb5a08cc7b10e31 0x15413b41538a46 0x48c19d808c82ab 0x56621f83e2811b) (w 0x1c20aec29511b1 0x4c05240718daa 0x7e41734013814e 0xfcc0ff8680814b))) (q (q (w 0x15b426740a78c9e 0x58e31b885a82bf 0x1d5c2fb80730bf1 0x7a619f873482fb) (w 0x7c62f6845307f5 0x14e4106c52f0865 0x140438e4243895e 0x93654288ee8493)) (q (w 0x2a32127c7cb0e41 0x1ecc38e42638f7e 0xa1e37284b484ef 0x1d2a144c50f04c5) (w 0x524437428f8cb2 0xa4e388834d041e 0x1184111879d0ec1 0x29c447f873a8447)))) (q (q (q (w 0x138437f42978b7a 0x55e3398156854b 0xb4e26781f10ee9 0x134c2b0803b07f5) (w 0x43c54842d789a2 0x1ed438e432389f6 0x123c08984d08667 0xcfc0b5873c868f)) (q (w 0x9342c9416b8dba 0xee434989a686d3 0xde63eb867b041e 0x9821c1c2070011) (w 0x17d410442618f5e 0x1f5a1c3c04504ce 0x188c37f43a18f5e 0xa4e3e28292874f))) (q (q (w 0xea637087c10e39 0xece37087bd0e39 0x44c1dacb0109a5 0x3b456f81348793) (w 0x10461ad83b687cf 0x10562fb80690bf1 0x174a212c6db1735 0x18fc38d44418b6e)) (q (w 0x2ef2237c7b108bf 0x6da23cc62d0b6e 0x123c26941b784d2 0x120e27e871e88fb) (w 0x95c28e448d8c72 0x1ef422f42578532 0x1ea42cb874e88bf 0x1a0a24dc6e70e46))))) (q (q (q (q (w 0xf1444c44ab88ae 0x19fc1a483388973 0x9f45d54349840a 0x16dc20a44bb8696) (w 0x18b438d44158c5a 0x131e37c87588983 0x12ba22fc6e308bd 0x191424144c9891e)) (q (w 0xace25d82b28907 0x1dec3bc81b71739 0x9f41db44bb825e 0x13cc3f6450f8362) (w 0x140c1e984ae8a33 0x147e29d87508a37 0x1d6a297c4f904c5 0x1f5425245378b8e))) (q (q (w 0xe122a3c3c50a8b 0xd844214385838e 0x12e627184b886c3 0x11f22a6c0f30521) (w 0xf14250447d823a 0x16fa2a8c4db0a9f 0x29743ad456d8c06 0x16ca2b7c6cd0dea)) (q (w 0x2a822c2c4f708f6 0xcfc05f45898636 0x162e3e685ae817f 0x163625780230965) (w 0x1d409145c58dca 0x33c0cc852509be 0x194431d83fa80eb 0xb3414e87f08b9f)))) (q (q (q (w 0x33409145e58592 0xd5c2f284b68bd7 0x149425045e581ee 0x12042d845ed819e) (w 0xfc42fb46158f86 0x194e339877487e3 0x19562b084670b59 0x113e2d9844f0301)) (q (w 0x1d4232bc0d70569 0x1bc09a435f86be 0xc7618e80068ce3 0x1342340c7ef1175) (w 0x13e4548468d89e6 0x1a4e19382488d1f 0x17a2f6c4df0bd9 0x12d202fc6e10a0a))) (q (q (w 0x1d5225ac4b3087a 0x15cc346450587ee 0x11be371846e8ae7 0x1c62346c5c70bbd) (w 0x18b438c46998c66 0x1aae0e085b08d3f 0x10e267804309a1 0x134a359c48f09e6)) (q (w 0xafc2e946fb8082 0x1dd40508778857f 0x13c437589688143 0x18a43824709891e) (w 0x14840c2858e8e23 0xa3e374828e8e2f 0x1c04397c0990bbd 0x1cee0c6839c8e6f)))))) (q (q (q (q (q (w 0x37414e84950181 0x21641d140c18216 0x1cf604c8700853b 0x1d2a39fc6e91605) (w 0x10d421c84af0d7e 0x18ec38f44358dd6 0x1d1626f8bd68e87 0x1d1e37280eb03a5)) (q (w 0x2b023aac67d0d39 0x13223aec0f109ea 0x124c26843d387a6 0x1d9e3918af08993) (w 0xa923b4c47b0855 0x2b2c17742a58da2 0x19643d5874a8ee3 0x1c723e8c6e90e46))) (q (q (w 0x1c723e9c6e10f52 0x1c6a284c6e50a12 0xbb23ecc6e10f7a 0x1b1c17447db8702) (w 0x14ec37584ae8fbb 0x1f8e0ff82ea8fbf 0x6600c80230269 0xe601c803b0791)) (q (w 0xad201dc79d017d 0x3c457940bf852a 0x1fa637188aa81e3 0x144628886450cdd) (w 0xb3e14c86f1059d 0x1fb6286806f026d 0x177a027c567009d 0xe4417745678c22)))) (q (q (q (w 0xc240f082ce8fe3 0x13441fc8120859f 0xa6c165412189aa 0x9e454f429b83c2) (w 0x1e142918a3a8ff3 0x1e3c5d748038dae 0x2ef41288bce9023 0x2ab43a586bd0ba6)) (q (w 0x21e240ac7bd0cb2 0xc5c53b482b8f1e 0x20d62db8a809067 0x188c41bc2f70e0d) (w 0xbf436987049077 0x96419582469087 0x17aa12cc74f0e96 0x1bbc1e945eb830e))) (q (q (w 0x57e249815e87a7 0x1352076c0ed0255 0x20d2425c11309f6 0x2bd438248358c62) (w 0xdf4052484d8246 0x1bcc07c883c86fb 0x214608e8ab4907b 0x212a01ac4f10069)) (q (w 0x33c426484b8ac6 0x216e04c85e090b3 0x2bd4094485f8e02 0x77c00a823a90c3) (w 0x216e42d86fe90df 0x10aa0c4c1890739 0x16dc590442b88fe 0x14e029812888ff))))) (q (q (q (q (w 0x1f5a439c1e70431 0x16dc57547d78ce6 0x5360a685e090eb 0x54a43bc7b30e35) (w 0x239c15241538f36 0x1c61e2861d00e2 0x5f20edc1db047d 0xc5c38f487b8ce6)) (q (w 0x220e285871890fb 0xa22442c50d1545 0x19ec10742898632 0x50614f8140910f) (w 0x19cc38d86b702f9 0x21ea448c7b10c66 0x68410d487b8c66 0x225e16f87e68437))) (q (q (w 0xea244cc76b02f9 0x148c5db4327864e 0x228e2db8a82913f 0x2a2a012c02507c1) (w 0x12042d948a589fe 0x1b8419641c38386 0x74e37281d2865b 0x1f5a12bc30d04ad)) (q (w 0x13c41e944818f56 0x1d76379875c87a7 0x12723ebc309107d 0x1814400449d8de6) (w 0x15ce24785729003 0x146a1b0c6f106c1 0x10dc21a451b8dde 0x10de27b8654886b)))) (q (q (q (w 0x25aa18ec6e70639 0x1bc414d46558de6 0x20fe31888a28537 0x177a217c533085d) (w 0x181455748a38c06 0x55627481549157 0x15ba051c7230145 0x1e8c41d456f8f02)) (q (w 0x22e0cd808a9077 0x3f20cdc30d0935 0x1f1c1c240fd8326 0x126e37985e4870b) (w 0xe922f2c6e31029 0x1e740b548158dba 0x88e30c822282d7 0x1c21bcc7af06f1))) (q (q (w 0xc044c7407189c2 0x228e37c88a29167 0x3f2051c7a90145 0xe3c1a440fd8f26) (w 0x179631f85e48693 0x7f61b581fd09a5 0x53245ac1d9164d 0x1eb45a1414d8df2)) (q (w 0x230618b871a917b 0x1d42462c64d0fb1 0x1934460443f887e 0xadc34085c09193) (w 0x1c8c36445c18dba 0x19841b187508d03 0x11ec28185aa91b3 0xae01581f491bf))))))) (q (q (q (q (q (q (w 0x140c29e81c10b69 0x1652281c7cf08f6 0x51a470c6ff049a 0x51e0c08183034a) (w 0x1b220c1c52708b1 0xc543f144598eca 0x158c26b47658d76 0xdfc18782ec91c7)) (q (w 0x23ae27787de91d3 0x23ce18781ff0671 0x131a40aca2f1029 0x22dc38144c794d6) (w 0x10402284d4916f 0x23e63d68a108083 0x29b2483c6230e0d 0x116c35249158f7a))) (q (q (w 0xdbc39d46a584da 0x23263de88c88e77 0x15e2179c2f3131d 0x18bc43a45158a2a) (w 0x1d9431d887c8af3 0x7fc31885f88ecb 0xb7c2fe48758b6e 0x18e424687ff07e6)) (q (w 0x1b8446449178dca 0x194427e887c9193 0x1c4617d8710923b 0x13421d3c795074d) (w 0x10fa48fc495022e 0x74415b443d887a 0x20de3d28836887f 0x8e2443c8870741)))) (q (q (q (w 0x2c3a00bc23d002e 0xc2c555423d8d82 0x44c18882e89243 0xc245fa49278d8e) (w 0x8041fc85fa9253 0xba40fc8b728403 0x2ba2495c31705da 0x1abc15a492d946a)) (q (w 0x1b7c19e86569267 0x21604287008caf 0x20f249bc0150845 0x3e425b49398612) (w 0x18ac2fc44b78de6 0xd0c2948296927b 0x35409242978dbe 0x120e3718482927f))) (q (q (w 0x916173824505d1 0x1cca4a0c1c10aa5 0x2f3c2e849458f02 0x6c4c749478ba6) (w 0x42c06f81348037 0x25261e28b248217 0x1632475c48f11d5 0x252e29d86eb091e)) (q (w 0xfea4a6cb0109a1 0x1ac214494f89ee 0x10a62918bd680d7 0x25e0d08059012d) (w 0xbba035c4ff00d5 0x25561b689518202 0x255e08d8b0109ad 0x256e104804508f9))))) (q (q (q (q (w 0xfea37dc0450df5 0xabc1d1495d808a 0x1d16291874492c3 0x104a4adc4f312b5) (w 0x270c062441385fe 0x23dc47e88ff15fa 0x155c0c784c6818b 0x16f415d840892c7)) (q (w 0x3ae07581328577 0x48208ac1150745 0x43e0d7810f1536 0x288a161c6eb0585) (w 0x150c1af44098612 0x3d44c2435f8f8e 0x107c20b85d492cb 0x7e00f8160882f))) (q (q (w 0x4d220fc81b0e0d 0x13fc338413581de 0x108e22d84228ce3 0x2de2075c1b901d5) (w 0x23e240dc6570d62 0x1e043ac456b8ad6 0x259e0fb822891f3 0x2bcc593802101f5)) (q (w 0x3ee1b6856e8043 0xac24b4c6891405 0x1a224b5c1d1067a 0x12f42cd496d8f12) (w 0x25be185877c8b37 0x23724b8c30b05d5 0xe0417448dd8f46 0xddc58e49758622)))) (q (q (q (w 0x25c24bdc2e912ef 0x251450349718532 0x22160dd888492fb 0x280a099c3110265) (w 0x150c4af497f8fa2 0x150c442498193c6 0x16dc339893c910b 0x280c06c8a08927b)) (q (w 0x262635e85d0930b 0x28244fc893d1405 0x7cc49e499793de 0x281c3cb87329337) (w 0xa0433b826a9343 0xa64479426b840a 0x269631e84208503 0x1da6037864f0ed1))) (q (q (w 0xeec1e0828306f5 0x175632e85d4934f 0x19761bd87f9077d 0xf041dd83770ff1) (w 0xeee21c874a86ef 0x24d21e0c50d0ed1 0x35e1d5892f01ae 0x1972052c12f0149)) (q (w 0x1eec4d3834b06b6 0x9ec14282468697 0x56c0408c0084f7 0x254a040c35302c2) (w 0x24a20adc1c50376 0x91a1adc6f103c2 0x10421c4c38d0712 0x12421143ab8506)))))) (q (q (q (q (q (w 0x8da208c1290b26 0xa843f1442384da 0xe0414183be8a1b 0xa1434e465d8f76) (w 0x1f8a34ec6370ce6 0x1b1454047698532 0x3240698144925f 0xe361c68ae6828b)) (q (w 0x97e5a4825f046d 0x21d249ac1a10251 0x16c24a9c8351306 0x26c24c1c7c308d6) (w 0x2f4412349a78f9e 0x1ba44c449a98712 0x262614786430cb2 0x7fc4d5c5e113f1))) (q (q (w 0x261450349ad83e6 0x26c64d682ea935f 0x7340f085bf13dd 0x267413c882c9367) (w 0x92c097427986ee 0xaa1bbc2e7046e 0x25ec432499d8196 0x9e2432c2990256)) (q (w 0x43213cc1c10f9a 0xb1412f437d86fa 0xf1402a822284bf 0xb1614c837c8447) (w 0x17e20eec1dd0431 0xa341e5437d8cee 0x19f435043cb8f72 0x19f63e1828e8bf3)))) (q (q (q (w 0x26d632c86430ba5 0xa6c5898219048d 0x8ec11f825d1692 0x8660f0806f0c92) (w 0x8ee32687c90e41 0x3a6074834f0591 0x49a11fc6e115dd 0x17602a827500ba)) (q (w 0x17212ec7b30e31 0x16dc4da405d833a 0xd3e1c4892a8537 0x176a324c36d00f9) (w 0x7fc3f182ed0eda 0x26e621d81229257 0xd3a495c63b1255 0xc96192837f0756))) (q (q (w 0xc921a7c30f0fb5 0x1e7c3a241a98352 0x191c37188c0864b 0xd2e0e0834a8757) (w 0x279420281f90955 0x12ae35d86b50672 0x2a623a2c6bb04b1 0xbba4dec54306a6)) (q (w 0xdf41234095812a 0xe2417786c5053e 0x26fe18b871c86fb 0x1c8c3bb845711b5) (w 0xaae0cf82aa9383 0x286c029c19f00a5 0x263a408c19f1022 0x7cc3f342f985f2))))) (q (q (q (q (w 0x1fbc15847e787d2 0x220e3228882938b 0x175a4e4c2670d05 0xf824e5c3d703d6) (w 0xbec4c743e1887a 0x19fe33f83a085f7 0xa6e37881e10535 0x19640f183e10ba1)) (q (w 0x78e37485b7136a 0x83c1ae837b0cfd 0x19fe45a897687c3 0x27b245ac43b0561) (w 0x113a4e6c9f10c16 0x19dc107444f8ad2 0x1a76330869c8cef 0xfc24e7c3d116c5))) (q (q (w 0x50412343f18cea 0x198434883748283 0x150e2a18a988d23 0x1af43938033048d) (w 0x174c21e802493a3 0x1b8439f86bd177a 0x9631f86590f7a 0x1c72220c62b0881)) (q (w 0xcec4e245d38632 0x274e466868a938b 0x1ff22b6c88d0ad9 0xae42df47fd8712) (w 0xe240a0488d8eb2 0x1d2a0a0c7530cce 0x7b23a5c6650a96 0x65c08a49d58342)))) (q (q (q (w 0x111a08ac33d00b2 0xf442a584750106 0x1b8405140838cca 0xf4614c89388147) (w 0x252a1a3c4f5068d 0xc243b4444789de 0x1996371869e88eb 0x42a027c7ad009d)) (q (w 0x1bd447c410b89ea 0x1da636689448d3f 0x2372442c7c31109 0x1b8c44148dd8c4a) (w 0x23e637489b49107 0xfc249cc6f11395 0x1ba43a543f18c6a 0xe9e36683a68e97))) (q (q (w 0x9e2388c6d30e21 0xc6c16242798626 0x25160e089a6858b 0x7a232ec30f0cb9) (w 0xc5c49541e98db2 0x86618f82189257 0x24b218fc6950d21 0x159408746918db2)) (q (w 0xf2e18d83ca821f 0x12aa111c4e30445 0x1b3445b44ab861e 0x131e3c784c68d2b) (w 0x258a45bc6db15b9 0xb0412f492d8f1e 0x78e32181e284bf 0x312160c6030ad9)))))))) (q (q (q (q (q (q (q (w 0xbfc04b40c58c1e 0x5063748140812f 0x1a42130c31104c1 0x13ec087456d8686) (w 0x5061a98140821f 0x1f62301c3c5105d 0x142c13146918c96 0x1d443938ac484c7)) (q (w 0x774123450b8e9e 0x5060a086bd0e4e 0x6760ce80550251 0xbba131c31304c5) (w 0x7cc3b8482f8d82 0x252e0cb81228ee3 0x268a4b1c3110525 0x1ef434c49a781aa))) (q (q (w 0x272e3708a6e936b 0x261a4ecc3c50575 0x4bc24049879012 0x18744c64047808e) (w 0x127a404c809130e 0x1dfc290870315f6 0x1ba4368873f0ea6 0x1894501449f8cb2)) (q (w 0x274424f4625931e 0x17441e188731692 0x16dc01986590dd2 0x174636282e8893f) (w 0x1eac240869d025d 0x2d2449d82468d3b 0x211c4e6493b8dda 0x9a61348952908f)))) (q (q (q (w 0x274a283c5070e31 0xcda4c3c61b102a 0x9c40d089d50fce 0x26365f985928fcf) (w 0x48a4e6c3811381 0x117419749d39436 0x2aec09449db80b2 0x83a4eec0590c52)) (q (w 0x19843a949df8122 0x20523fec7fd06a6 0x24c0c049e58c3e 0x18ec46045698ad2) (w 0x125e23d849693db 0xe724f6c7c113d9 0x25560cb894b12aa 0x19843a98bb3105d))) (q (q (w 0x2fc4aa475386fa 0x9a443a40bf867a 0x10fe36e843e84d3 0x10fa4f8c6390a0d) (w 0x188c4b649f38fde 0x27d6369870292db 0x10ca30ac1bf0c29 0x68420f43d987b2)) (q (w 0x1d4c1b3837c93ef 0x104a1bec1ff0c6e 0x11741b4441383e6 0x25841164369920e) (w 0x74431089668ea7 0x259e1e185bc92c3 0x1d4e2d188310ea5 0x936483824d1101))))) (q (q (q (q (w 0x1432040c1a70101 0x1f7a084c3150212 0x124425741a787c6 0x22aa1f1c6eb0a66) (w 0x6b44b1449183a2 0xa3418d83b8835b 0xc6c0ec82ca8a1b 0xd741bd888683b3)) (q (w 0x198412586a086f7 0x2054403424b8896 0x17ac21d843e9103 0x192c283443b819a) (w 0x6644dc843e910f 0x22d409449b9819a 0x103a45ac33d019a 0x1c941ec42a38546))) (q (q (w 0xa3a207c28f1312 0x19d425683d90e4a 0x26d432c841508f2 0x5242fc44798dd6) (w 0x2d0a0a4c34d041e 0x92e33c83750496 0x91a1a6c20f0a15 0x1c9c0ee827b0eaa)) (q (w 0x9ee32186590d7a 0x14ec375858d034d 0x9ee13d840e834f 0x2afc0f086c10595) (w 0x147a0f0c3590636 0x1b041ac81d90cda 0x766375853b102e 0x65c17f81d11169)))) (q (q (q (w 0x179435e82be8597 0x1964147845f155a 0xc4c38e42bf8c7e 0x172c35f87de8637) (w 0x14ec375851f0e9e 0x2be18780ae86eb 0x2ba207c1c512c5 0x24ea256c28d06f6)) (q (w 0x11ac0a4450b91b2 0x147e18289dc8293 0x1af41ae8359128d 0xd7632c828f155a) (w 0x28222c6c20705cd 0x237450145cb8eb2 0x26dc3d78a088bf3 0x11060e684408e4b))) (q (q (w 0x1c9e504848113f1 0xbba3a7c33d083d 0x2d220aec1f302ba 0xa641848363014a) (w 0x1d564f389b6814b 0x1ebe4bc8a3d1405 0xd6433f87c50a19 0x165435283a28a1b)) (q (w 0x1f4439f85210676 0x168c3d587230cb2 0xe8e4778a8511e2 0x10ca05fc0cd017d) (w 0x2a4c00285330496 0x196437587ab0fa2 0xbf4066884c800b 0x62619e81888497)))))) (q (q (q (q (q (w 0x11cc219459585ee 0x65c3a7446988d2 0x9ec33e46a58606 0xd6a13dc7c30a76) (w 0xc2455940a5814a 0x1f144dd467d83fe 0x9ac040474f8f7a 0x218c3b884448103)) (q (w 0x9c4405866902a2 0x17d4229868282a3 0x1afc41784d704ce 0x271a133c7790ef6) (w 0x28244fc8a03014e 0x187c30b80a7931e 0x2292135c6f70dea 0x13dc26744458226))) (q (q (w 0xa044d145f58ac6 0xc1417e89b7131e 0x1d9c50342818606 0x1d9e3d0879513c6) (w 0xcc2fb8663048d 0x1ddc35e87290e56 0xe043dc867302ae 0x271c41f89ee8067)) (q (w 0x280c31286230c2e 0x198e30080330c4b 0x278a394c92f11e5 0x10844d184f70006) (w 0x16f42df83c303a2 0x1afc2fa44218b76 0xf4c4eb477195e2 0x281c4d085210a46)))) (q (q (q (w 0xef438b8a5e8eef 0x1d541f086e90aaa 0x1dc44f187770e4a 0x1ac4a1842113de) (w 0x1ca44c78273124a 0x28bc1c0839507e6 0x23bc54288e7146a 0x25a422d868b04da)) (q (w 0x198c38388ed11a2 0x1ae5048a030ece 0x71c4f38a0b0779 0x278c49285630f76) (w 0x9ce1c0845d08c2 0xc4cf81131285 0x27bc2df81d11346 0x18f431789e3131e))) (q (q (w 0x271c1f9806b0ee2 0x1a2c4b4826d04e6 0x23b45178a3511a2 0x280c3b3870711ce) (w 0x28244fc86630702 0x744293834480d7 0x28d42df89fb0e66 0x1e5c38388e7145e)) (q (w 0x158c4f7898f13c6 0x281c3bd862b0c6e 0x1ee439386730066 0xe541c0866300d6) (w 0x8a2139c9f91412 0x73402c80031336 0x263c50989c71286 0x15fc3ae86f301ee))))) (q (q (q (q (w 0x268c4af89d70cfa 0xcec1a085210a46 0x281c4fd89a103d2 0x1e944fc8a090e4e) (w 0x1bc45fa4345936e 0x281c0f489a303ce 0x18ac49e83a305b6 0x64c1ce833b025e)) (q (w 0x23c42d1839112f2 0x3a44af43e186da 0x281c4a1808b0616 0x268c0eb80470006) (w 0x1a744c740e9839a 0x3a40f481d1140e 0x27bc2de85bf0022 0xd141b6838f07c2))) (q (q (w 0x23c441889f91412 0x1e9438388e7145e 0x259c51640e9936e 0xfcc41f806d13de) (w 0x117423189c7124a 0x17e44b4898f08b6 0x28bc46880e91406 0x27e438388e711da)) (q (w 0x271a074c9b70f4a 0x219c2bc898f0c52 0x9aa210c6250ce6 0x9ae21089ef0c3a) (w 0x1e94383869b01d1 0x19cc45e40e9936e 0x1e8c3cc8a03140e 0xf1424e89d68aff)))) (q (q (q (w 0xd82331c5bd0786 0x198c4f7899705b6 0x271c4d1852112be 0x2c840f487330682) (w 0x1af450389fb025e 0x1edc32988bd0ef6 0x158c4fc86870ce6 0xc2411c42db9412)) (q (w 0x4bc46d42399366 0x7a450387ad03ba 0x16dc31882391346 0x16c211cc1ff0ac6) (w 0x257c4c08631837e 0x236c4bc836d0312 0x7a4503856b0f5a 0x16f42df801103ae))) (q (q (w 0x9d4492823913de 0x1a2c4c7845b04da 0xb6c50185f912d2 0x168c5178a3511a2) (w 0x1c1c47888e711da 0x3a44f185630afe 0x27e45048273136e 0x7fc3ed89b68023)) (q (w 0x75e17882fb05ee 0x84423a88b3136d 0x250c08981d71346 0x9ac00881d78502) (w 0x282440f88530bce 0x17e2008c6a713f2 0x28bc51a88d105b6 0x15fc38388e711da))))))) (q (q (q (q (w 0x3a44f182818ac6 0x28244fc81d7136e 0x55c1a489928ad7 0xe0403583070f72) (w 0xd2650489f903ae 0x257c40780cf1295 0x275c3838a2111e2 0xf44184857f025e)) (q (w 0x278c4c785630cfa 0xd244db80e90ad6 0x40450489f903ae 0x47400481131286) (w 0x111c4eb456b822e 0x7a406a8a070bcf 0x239c4078a350246 0x158c2bf870711e2))) (q (q (w 0x3a40c6865393c6 0x28244fc81d7136e 0x250c08d89790202 0x45c08e80090226) (w 0x257c41683b881d3 0x2c344dc820505be 0x13344f7898f13c6 0x1dec31586370ac6)) (q (w 0x1ee433981570066 0x268c074838100d6 0x9ac35386af0ad6 0x40450489f903ae) (w 0x271a074c1131286 0x12f42a4804d0586 0x31c4af8a0713ae 0x17ac0f480c301aa)))) (q (q (w 0x203c51a8123024e 0x1e9441b88f111ce 0x2c3298157831a 0xc2411b42c3831a) (w 0x263c13681ff03be 0x12450185f90d16 0x28d4468812705b6 0x239c476880f145e)) (w 0x158c2bf870711e2 0x8de50489f903ae 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289377796),(1,8412530502474181976089),(2,1148557009375502549),(3,9002857885867424759941),(7,9408979025202096021672),(8,1819523526677020760),(9,7674638256168252850309),(11,8560118009301034123397),(12,7969880750134456926341),(13,15100870713),(14,9408979020803512697013),(15,66498188942734347585355909),(16,76472380379406792505098386),(18,76473745654667421163258044),(19,21269615559050744104873840145791631368),(21,161630893957129),(23,626470506219228780348556173457),(25,1148550411701772481),(26,117111478722693),(28,972878684850561159),(29,4612194980714980483113),(32,122060287565959),(33,122060287918215),(35,1148557009375518901),(37,1148550411030372533),(39,1148557009375469775),(41,693275741697817789794676277265),(43,21270102396309607185620504741430034464),(45,1085494517682135185),(46,21269940062743378814009697915707244561),(47,9335174021313602404500),(48,1121528813467541688),(52,1121523314164293729),(53,594269554176903443717498273848),(56,30575915336141759482698150500069187657),(57,1121523314164293758),(58,29319587378422851043532822),(59,1121523865061073049),(61,8560262142083443769477),(62,1860057023371984958),(64,626470506182420841900278972561),(65,9335083938325132976273),(66,7626814957052998873015938116493368),(69,37783211944467164469592093),(70,381156796076879413497246574458370305237014),(74,7600914340164138041487),(75,21269757543339866656112722941657268249),(76,3088743),(77,9003002018649834168477),(78,102765963206874462404886548),(79,13909367506315160232009),(80,77380661420845722727334094),(81,1148557009912176828),(82,1148557008569802921),(83,567515132545531944),(85,16443154516),(87,9445881489759759892649),(88,131406606581964),(89,2454429082889721525773491677560864),(91,77380661434358721370620077),(92,140200082055327),(93,1121530463204868249),(94,1153058410180837557),(95,3568538506167293348246675682809612491703951385),(96,99516138332307),(98,943348999915641518688272425001),(101,162179173105668),(107,810733705034899477),(108,1148557009375445173),(112,118761350307975),(114,73752518749803148616515732),(116,88257156316098271527092312),(117,65289853441461269392728214),(118,73751264213560905472090245),(120,1139527816666587289),(125,7047228262037322399800),(126,4685909879623967440927),(127,21270000932261458332952081026183856148),(131,135120634412843012),(132,127004935659667),(133,959367885968531592),(134,106115557138606),(135,1040455221330043033),(136,316950433268857700701167878176),(138,174239194852250977566445826938560344956948),(140,9408961008055680303320),(143,122060287844487),(144,1040453574210011268),(149,9002839869819446468756),(150,3088753),(151,17114325164),(153,7969862722541807911060),(154,65289853400911829846261893),(156,70427898931849080717246617),(158,316951036920110768772266459168),(160,626467786025539740936940282013),(161,1711489363026616436),(162,1842018978516606982),(163,4503234731298638596562915014361230),(164,633901773564598942792666325181),(165,316951037805698617093003083808),(166,38690312169093848220811302),(168,382506958784719434663660710915661212418073),(169,37783101282034714451451940),(170,99135754568056224505602065),(171,4516065616649972477209853808371615033957990404),(172,1067478469435760772),(173,1013398437112578076),(174,124828601313563294994939943),(175,140202431152326),(177,1148550411634622633),(181,309519165813126863475016474677),(184,1148541614534836374),(185,93090424309049696622772249),(186,124809469542550),(187,77380144655278989489987729),(188,9482747972253809844374),(189,1148557009912316094),(190,9408961004756541432034),(193,2576175539736011322434326119047197),(196,792320313167227027618051383325),(197,316950432568012044582579855389),(200,136904768659640),(205,1148557009912299701),(206,693273021061361875310730182673),(211,626466576952128180762808254664),(212,9187347836354843353238),(214,1139543209829195929),(218,123708951306390),(219,131403989008559),(225,77380144799411771630887057),(228,127008492921033),(229,109953914445833),(233,136903963353236),(235,140203235680313),(236,42540427909027167736233862451151937705),(237,70124486732196270763475077),(238,9335097462319832473769),(240,633901773675247879287813349545),(241,5192923329041010089933933198672041),(244,1711438235534106677),(246,18777313052093003310028687415124893716),(247,3481929),(248,1076488417469587590),(253,136901815607460),(254,7969885253735158038660),(256,1044962122310951047),(257,136901345706132),(262,1013431426489106636),(263,139101174472878),(264,140200686035094),(268,9335083936124767641753),(269,5679314875989150631399929084583956),(270,136901815607429),(271,1121520016770474165),(273,309519165702374330993159118865),(274,106393626163482031922282528),(275,69521204567138108836216985),(281,14093884491596093202494),(283,20554385173457446305965297496891102400820724047894),(284,4237626192185141982570941865993534839746003009),(285,9187564039927108141225),(286,1153060608667254963),(287,1148557009912398008),(289,73752777004220180550238404),(290,8486358059002610696360),(292,1153058410180575385),(293,20106967047813607907163977044795269142),(294,21270102383924464542801073932882870297),(295,9187564043775398912184),(297,89464680070542517336350758),(299,136901949825159),(300,77380587633871626241040558),(301,99136086609449551411879961),(302,9408961008055076266200),(303,626455393059973521956687487112),(304,1148557006153711769),(305,1139547610023534785),(307,9445881515600564961430),(308,9372026980363983642793),(309,1148544906693632105),(313,782436440148281245502165155896),(315,9408961008054606430392),(316,1121520015226773661),(317,9335137994716412027049),(318,106115355779217),(320,2843659471106782662363415467005957617993842729),(323,9187451443338951557268),(324,139104932864153),(325,140200082030751),(327,9445872513900143747292),(328,8449437547608159715461),(329,1139543209829400736),(331,37782769240634789468741661),(333,9335137995816191828137),(334,21270102396309607185620503641918406688),(337,17281748995341499459411999600389832712),(338,113643749955258445145481289),(341,693275741697817789794676293649),(342,633901773896568258178059108436),(344,11363464596172608667668),(345,9445602261633114284177),(348,3137893),(349,287233524912156867777041842244),(350,812122821652252239999162458182),(351,633901773859782885566607753384),(352,38689906381256623726657572),(353,36997103854394300676287462767545680537402573266966),(354,106115557138601),(355,1148554810553540792),(356,846777897163456660),(357,250090486701993780275893706760),(359,125906229469332),(361,5192928283521324081041245579313286),(363,69521536635567328499777673),(365,63145550934357509693442376178577752129),(370,123709958037654),(377,92363339276341),(380,92362802372633),(381,92367097372725),(397,1153058410180837569),(398,9187347846801680384133),(399,1148557009375568105),(400,3449191),(401,123709152288921),(402,4612122914324849532953),(403,1139547609419489433),(406,1148557009912430780),(407,21269615559049534883906320337264082952),(409,9408961008054002262200),(410,8486452634594114191494),(411,18777130473263230519975806581998821396),(412,1148524020201046182),(418,4237544522090140854152319455683879319498399800),(419,14899912857),(420,58337349085280621824884824),(421,9408852893623251181725),(422,77380587606848379209392302),(423,1148524019194314902),(424,1860057023371984990),(425,139100905914525),(429,125906699329705),(430,5192923329948073403046525343899816),(431,1139540463197888669),(432,1031425481885720733),(436,2596448044912654372142095974989856),(437,14497136787),(442,633901773269419512416526049468),(443,631406548569724284205719126152),(444,77078356151944720103751864),(445,1148557009375207613),(446,34896172967698559089930703724191676887019006451830),(449,127004801384580),(450,1139534413736378513),(451,131404995559591),(452,12819202207),(453,101166211055679),(454,828758550046302358),(463,2596428234245248338204961542815776),(464,1148557009173881022),(465,4204037599979005821298054024041631606198698016),(466,13134604255219358801961),(467,113643639274794003492175945),(468,1139547609419489464),(469,140754200338601),(470,38690238328066110913134612),(473,1139547611097399480),(474,972886383512567958),(477,77380587633871626241188045),(480,8892344063958235553945),(484,972886383512567961),(485,77077913330981370791895209),(486,8560329703774234132630),(487,73752592536779443454714057),(488,117110136447109),(489,125908847075529),(492,1031444175731146949),(496,4237654775904166170450878942343591891814588472),(497,1139531116745236676),(498,99139185693987378546917384),(499,65288931063723537732911237),(504,1085494518957596873),(514,1153061708783009985),(516,104465752727702),(517,21269940085032647230299294351254355976),(519,1139543211976958105),(520,263423249773732039698089758487467610857269897663291412),(521,732910979747165599350059769881),(522,1121527164602982497),(523,8707894637619850805385),(527,2596448042192239105997169842651168),(528,1148544913941405801),(529,6789163018732612681777),(530,102762421323925919114084425),(532,316950432567985021336353677337),(533,72846340893919642593140872),(535,77380587593325485431103688),(538,9445872495206566863053),(539,1013430876330598560),(541,16783288437494988754339428119473233942),(542,1153060606586691772),(543,93091014604860055328464916),(544,9003096605238333579301),(546,127007687516313),(547,139103322153093),(551,633893310161393813069164175510),(556,77682892848727232232439986),(559,1139547611097505976),(564,132505782591689),(567,1148554810352246968),(568,77380587521266241387438240),(570,127005741097110),(572,633901773859769369270167445601),(574,118761551609991),(575,1148550411634647241),(576,1148557009375518910),(577,136904567234744),(578,19275672138467955724196192034754838548),(579,15384998937023700566036),(582,1121530463137636536),(584,36573806527533661337067561),(587,633901773564580928393754026153),(589,544758000333963606812479692934),(590,990909029164687517),(591,2821372338368133293495297255375185370151534648),(592,12544200349672429617172),(595,9002839869818171211924),(596,3547423),(597,77380661398327724590244009),(598,9445881522748665634985),(600,990910679573102740),(602,9002984002601856114836),(603,8117526774614708363397),(604,102762421323924269040902169),(605,9445881505702410076332),(608,9445854496202428293304),(611,314470925933356883129538314272),(612,122060489293974),(641,8892344070555641061533),(642,1148544913069719759),(643,9445854496202495271113),(644,1153058408100200601),(645,9445872508950931742894),(646,1139543209829376169),(647,58337681405932864185557137),(648,136904567234713),(650,9371954918371362455710),(651,316950433158177232959905800224),(652,136904097570966),(653,8449622216635707965641),(654,136901949825174),(655,316949223310056435194525851668),(663,139104932864184),(667,1616862643493978174),(673,9408979022453115682973),(674,287233524912156870526424875028),(675,287233524912156870526424915988),(678,8449437547608159789189),(679,102762421323925919114010644),(680,102762421346446116274118676),(686,841834288957424684238159142931),(691,13208413757209049636934),(692,68009715161141307633746065),(694,15385161086951250894877),(695,4686036011202006990904),(696,1612380483739254887),(697,1148554808473018518),(700,130857387729097),(703,77077544409626634307444801),(705,216055242866692),(706,9445818456959444656288),(708,77380144655277889508679840),(709,75263934305763913476087968),(710,1040435979876712583),(712,216057524936722),(714,792320315233275877970938159133),(715,9445881522745175900341),(717,234215219377782788),(720,219907963379730),(721,3547457),(722,216059672682514),(724,1878065923584835634),(736,257522056057313791309724811284),(737,1787998329352675430),(738,9187469459386929922181),(739,3137895),(740,1801509128234786918),(741,1720514704223158366),(743,9187528000683587739782),(744,124807321944214),(745,1153058410180837529),(746,8892375604548789969060),(749,1071984270166614182),(754,76473745654667421699965096),(755,139103321497684),(757,693273020434118519865450110998),(758,12544222866020157857817),(761,3383583),(762,1148541614132109510),(764,1657456612388380713),(769,102762421305909871135760404),(778,76473450434700800018325649),(786,131956898472041),(792,77379554490089513994657937),(804,1860091658055442550),(810,8117540287063797440645),(811,93090424349583742737989661),(813,19275672138467955724088101795205906440),(814,9408852893622512984224),(817,881479805569698043935794700361),(818,1153058409308528856),(820,3514649),(821,3547421),(823,1121523865933775001),(824,7416419872881677353108),(827,9335138000214372655293),(830,127006345175209),(831,1139516821416091817),(832,9408979022453182972082),(838,1724943535449104454),(839,1121520016367542422),(840,1139547611097276600),(841,1153058410180649113),(842,316950433453563848713067528248),(843,10134536324),(844,9445854496203099398360),(845,3121529),(846,1148557009375518889),(847,1720444885033492574),(849,812120101089506725772310945817),(850,2596448042192239105997169372667929),(852,134704671539350),(853,77379554490089513994952861),(857,136904097570951),(893,118761350029447),(899,13872528070709319761976),(900,139102516781257),(902,1153058408905744568),(903,3219805),(904,113643491687314119574593577),(914,141304223744064),(918,3252517),(919,1697921937684881478),(923,316949224417054769040457252920),(925,792320315454636805756142477337),(926,108505815221896271958442040),(927,9445872513900143747260),(928,3252551),(929,9187577554024525136041),(930,77380587633858430155251886),(931,1121517267789783193),(932,9039940542791580713113),(933,9445872513899338244253),(935,1157564208629350464),(936,1153060608667254972),(937,589390329264529525284329150182983955816456),(938,140204712902720),(942,120960574726297),(944,111225898279992691115171857),(946,9187518998979877740694),(948,1711437685778751580),(955,114857251053837744918659169),(958,1148519072197345430),(983,1148557008099475486),(1001,1148557009912266936),(1002,1535791251587899460),(1003,1139510222869659781),(1004,1139547611097530552),(1006,116011228922006),(1008,3318029),(1009,1040432680939102358),(1010,3318043),(1011,2776757236175541060076833266624065799966629908),(1012,1121522216397775032),(1013,316949224343213747899816411172),(1014,68009493773195773224362134),(1015,3547445),(1016,1148515772655722646),(1017,3318109),(1018,3318111),(1019,3350847),(1020,106115355779241),(1021,3350823),(1022,344407298648362703859489962322480543801494),(1023,127007888842902),(1024,1612355193965158438),(1025,38388006895683750492545056),(1028,1026930677478531177),(1030,72846230253995843654844549),(1031,3547417),(1032,21103786585559532746109741331061571601),(1033,1711438235534401596),(1034,1878058225996570665),(1036,1148519071996018838),(1037,6896781865625465873844839878402077),(1038,959350843269857414),(1041,3285287),(1043,72846082639502610793832584),(1045,871548175221081538409928065049),(1048,3547433),(1049,1153058408301666473),(1050,127008962560169),(1051,113643491624268673600462901),(1052,125358553636981),(1053,113643491664796121437839413),(1054,7859141737249454235781),(1055,127008962584745),(1056,3121509),(1057,113643491687322916674248729),(1058,70428452361207183821914262),(1059,1080990369707925609),(1060,1157562009875103894),(1061,140202833658009),(1062,20106967047813607907177487843408920596),(1064,101167016517767),(1066,9408924972107674493094),(1068,164716274055689075976667999659720848908310),(1069,316949224417054769040457400358),(1070,693273020434118520414937350149),(1071,316949224417054769040457138214),(1072,113944505377854945593819144),(1074,9372044968920748310676),(1076,1098999269653250196),(1077,3099377301490935939078),(1079,70124486754712069675851909),(1081,9335097462319832539309),(1082,130857387729065),(1083,9408961008055076266168),(1084,871548477452536442067221741593),(1085,1148554810352263394),(1086,1121530463204868265),(1088,1265568676674183209),(1089,1153058409174278345),(1090,9335137992515777699993),(1091,9445854496203099250889),(1092,4624934140076169162931527503552660),(1093,3121511),(1094,316951037805784190984085291044),(1095,1878064823268057124),(1096,1148554810352263352),(1098,1878069771070382116),(1099,9187519006128649740439),(1100,77682892871241382414270687),(1102,812122821762973238486863740936),(1103,2596457943596933294784660747231252),(1105,13208440776058035019846),(1106,1040446976133636246),(1109,4464575992130573893668),(1110,1866199586675050582155596822380552),(1113,92367097438265),(1115,257522056795314174591427182612),(1118,1148557009174143198),(1120,1153058410180968617),(1121,3481959),(1122,1139547611097137321),(1124,139104932995241),(1128,3481969),(1129,140754200207544),(1133,1153061709319749822),(1134,1657391190909657129),(1135,77380144799411771899814089),(1136,21270102396309607776060446783033704480),(1137,1148541614132084886),(1140,869287647956426902),(1141,139103322153156),(1146,139102919057565),(1148,9335137994716478775460),(1149,869295895098941590),(1154,12953493663),(1155,113643749955255695292571704),(1161,1711438235534401628),(1162,1139547611097530584),(1163,1121527164602851529),(1164,1237124),(1165,106115690905630),(1166,136905573867689),(1167,14899937427),(1168,99517547618454),(1169,693273021504043187489376247827),(1171,116011430297753),(1172,1098981675319500964),(1173,9482775008696390197398),(1174,314470925933356879830466158617),(1176,1098984424568430756),(1177,93091678957866535208001556),(1178,693275741697858330437659820040),(1179,65289669010057028514783365),(1180,8560320698774204096645),(1183,693273021504043199033845661704),(1184,623989790031627763300548747425),(1186,1085491218207932573),(1188,812119194395164532798566768665),(1190,999917876881440918),(1191,8486515703133389774982),(1192,104465551376407),(1193,9372026980363983503529),(1194,3568500377594541256872627076019992320480059412),(1195,999907981276790943),(1196,109413756452999),(1197,9187514493731318595751),(1198,1035941177416278183),(1200,49187399125035656973185212668870459398),(1202,8449599696438547423365),(1204,1657456612858462288),(1205,762601591975068479025706147860),(1206,13577375661930943479881),(1207,1148517422325768342),(1208,99516943638678),(1209,8043753309119289303172),(1210,1148524019798188182),(1211,12953575596),(1213,869295895099048086),(1214,14020660472952466079836),(1215,1148557008570122352),(1216,139103052759068),(1217,76473450434700800018735264),(1218,1139532763663155312),(1219,4722875445156432445481),(1221,62871559003799854209179781),(1222,2596428235151942711924782415609888),(1224,38689980168233468455075888),(1226,9445746394416664543391),(1227,747666814893080676),(1228,102766848650590000463364116),(1230,1475915176178440257540),(1231,106115624247446),(1232,14020660469653595496540),(1234,69823436013043914066395305),(1235,98961750958101),(1236,67101803230256677629698198),(1237,1612415118355529766),(1238,1612381586539331688),(1239,999898631535296624),(1240,108205650059062088722989160),(1241,13134897024933561270376),(1242,9335174031760842088664),(1246,9408979022453115568285),(1247,1153058410180837545),(1248,1153061709319626942),(1249,3449189),(1250,15975731578951927365652),(1252,1080995317645164711),(1253,1148557009912398040),(1254,1153061709319626945),(1255,76473561146694288360972489),(1256,9335183037310225408172),(1257,106690950460167170545598484),(1258,18777313052093003310069228058712416276),(1260,287233524912156870526290698310),(1261,174243349176587446110611756275080901107732),(1263,9334921799939635945615),(1264,9445818456959042052256),(1266,1878067571845406761),(1267,140204712902849),(1268,1616856044880568356),(1269,136905372803144),(1270,9335174031760170688681),(1272,9445854496202428162249),(1273,130869946467817217038032916),(1274,113643749955258444071501877),(1275,21270102361641543687986687555943202841),(1277,1711506405456773180),(1291,140202699505868),(1292,3023201),(1295,21270183473947890939587346735894306838),(1297,104465954152598),(1298,6936804533563372576901),(1302,69823140833611887920095368),(1303,3416421),(1304,89466598545432033404174344),(1306,3416445),(1308,316950433269001833483577524304),(1309,316950433269001833483577524256),(1311,1153061708313116883),(1315,3383679),(1316,3137917),(1317,122060086517910),(1319,38690238436166247140524112),(1320,11363568183911840456729),(1324,1148557009375445182),(1336,3481957),(1338,1148519071190605974),(1341,3416405),(1344,1044962122311188649),(1346,3514721),(1348,1121523316177961144),(1349,1040450275272892566),(1351,3449173),(1355,3137857),(1357,7969822190145161576581),(1363,3023207),(1364,693273021504043192437245681669),(1365,101167217893526),(1368,139104663273524),(1372,9002857885867424587923),(1374,113643749955258444944179256),(1382,134702523793558),(1383,9335025395928627650708),(1387,3416373),(1388,12416393256),(1393,113643749955258444071575605),(1395,855785096015585430),(1397,1071984270166999241),(1398,3514709),(1400,140204511600833),(1403,3449209),(1406,3383655),(1408,116010826121366),(1411,972878686729797785),(1417,1022420481855627428),(1418,1022418282630906004),(1419,1148541614534738070),(1420,14499280467269594955780),(1421,117110136283270),(1426,812119194395110487953636663321),(1427,139101174407332),(1428,93091568128783305247465492),(1437,3449161),(1444,139100905971886),(1464,732894659137843769623208861734),(1466,1139511872942481541),(1476,633902378359608700676622581959),(1481,9445854496202495353031),(1484,140754200363221),(1488,38690238206451326640324640),(1489,3514697),(1505,140754200363189),(1515,316950432383517580599258161177),(1519,1855553423610183765),(1520,1855553423610224725),(1524,9003056068993059692581),(1530,1098981675520925860),(1538,38690238449665500076744724)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1011682 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x77c18483770591 0x271a1bbc29903fe 0x16400186730af2 0x1241bb898f0bf2) (w 0x234409181270186 0x1c1c47888ed101e 0x268c11b89e30f4a 0x9cc4db818d0586)) (q (w 0x24074872d109e 0x45c08e89791286 0x1a9c080811b0226 0x27e40eb826b0022) (w 0x75c14040e99412 0x275a139ca0913f2 0x148429189430eba 0xf8450389a10006))) (q (q (w 0x23442fc8345008e 0x239c4768831146a 0x278c3d2870711e2 0x11d44db898f04e6) (w 0x28244fc81d70422 0xf841d289ee8503 0x28d446885f9068a 0x239c4768831145e)) (q (w 0x278c3d2883711e2 0x27e40eb89b704e6 0x1e5c3f542739412 0x158c4f789e303a2) (w 0x12043bd862b140e 0x1ac3dc86730066 0x27e40eb82730702 0x18f42fd42739412)))) (q (q (q (w 0x1eb431842c387e6 0x11744f189810ac6 0x9d449282c3138e 0x1a2c4af8a0708b6) (w 0x234405f81e912d2 0x168c40787ef146a 0x1c1c47888e711da 0x21544a18a030f46)) (q (w 0xbb41778ad90d8a 0x7fc1a789b703ae 0x26f44f14275931e 0x25a44af8a0708ba) (w 0x28d4468818903d2 0x23c447388ed0b46 0x215450187a31076 0x14ac25142c38d76))) (q (q (w 0x354473833f14f6 0x275c38386a5083e 0x278c2b182e50afe 0x280c22e8968868b) (w 0x2344503869d07c3 0x20dc4fb88ed067e 0x250c0c683450f4a 0x75c16187e315b2)) (q (w 0x263c0ff834f136e 0xe444bc838f06da 0x1dcc2fe42c384ea 0x271c1f9863d079a) (w 0x263c0ff82750586 0x3a414089a304e6 0x1a9c4fc8a0904d6 0x3a600887f30d5a))))) (q (q (q (q (w 0xc5c4958acd1181 0x1c6a135c1ff0c76 0x176c35d82ed0eda 0x5e63b5817884eb) (w 0xb540bc8b9304cd 0x176c43d85fb04ea 0x5e635d86c50d8e 0x41401885f302d9)) (q (w 0x4a40fb8559100a 0x271c02c833713aa 0xf3413883e907e6 0x1fd433987731406) (w 0x263c2e488230022 0x634178836d04d6 0xe044db87f112f2 0xbac18c894305de))) (q (q (w 0x281450489f902f2 0x1adc5c4416d81d2 0x5b40be85fd0d7a 0x250c5cc89d701aa) (w 0x27e40bc82eb0632 0x5b60748a051412 0x281c0fbc33f0221 0x6340b6877f0f52)) (q (w 0xc644bc89b71286 0x1fc41b6838105e2 0x28240bc82ef05d6 0x3a450286a713f2) (w 0x13cc29a80e482db 0x257c3728573091e 0x30c06689d703a6 0x74417c843f02e6)))) (q (q (q (w 0x174a072c98f13de 0xbac17686bb0ede 0x250c2808319129a 0x16fc45d87ef01ca) (w 0x5b431689ef03a2 0x9ac4c786a70d5e 0x28244fc80e9140a 0x1ed4202869282f3)) (q (w 0x94c07289b71286 0x16fc45d88310fde 0x17bc4f78a0303a2 0x7cc4c7862d0c66) (w 0x140435480ba84a7 0x1dcc38982e884cf 0x1aec0be84d709a6 0x2fa20bec6b70d72))) (q (q (w 0x3940b984a50b6e 0x35417c8ad714f6 0xefa072c4f313ae 0x26dc48d83130f6a) (w 0x6140d0818f04da 0x201c41481290456 0x278c02c80d501ca 0x13cc27c89c713ae)) (q (w 0x9ac17c898f09fa 0x1b0c44c41739412 0x5cc26a84d30e32 0x94c133894302fa) (w 0x9ac0bc81f300e6 0x1a9c35789f91412 0x5ce0748a050d5a 0x3540bcc5231809)))))) (q (q (q (q (q (w 0x281c4eb89e30efe 0x8fc0c888770e36 0x281c28b8a0284a7 0x9d63bf87a90f62) (w 0x130c2fd86bd0ef1 0x263a161c719098a 0xb0c178831704ea 0xb7416f89b7031a)) (q (w 0x46c4bc82530626 0x278a161c1131286 0x1ecc60282d58a46 0xb743bc43378efe) (w 0xd1627c85630e42 0xd144f1879b02f1 0x281c50180d5066e 0x1b94370887b13ae))) (q (q (w 0x250c16186b50d6e 0x15640b742c38226 0x63c018813b06e6 0x8a44b080c7031a) (w 0x20c42548125024e 0x7442df88bb101e 0x263c17c843b00b2 0x18e431d89ef138e)) (q (w 0x25e44a182c30c5a 0x5cc080811b0226 0x1a9c35789f91412 0x281400887f50fca) (w 0x170c42b85c91046 0xbfc001403181d2 0x43414889b70277 0x263c10289430012)))) (q (q (q (w 0x19f41738113022e 0xb34097877d04ae 0xb1c4f182990256 0x53a0b7c6e7061a) (w 0x224c02a866b00f2 0x275c29284a30cb6 0x3cc07c833b12be 0x240c7800b043a)) (q (w 0x44c08b811d1286 0x135203cc0c30202 0x26344a185550a02 0x64c13887a7012e) (w 0x263c4db81f300e6 0x9ac10882eb06da 0x11740b780790a3a 0x25e450189c713c6))) (q (q (w 0x2e4448848d058e 0x268c14c86e7061a 0x1a9c4fc8a090062 0x281400887e10d5a) (w 0xcdc4eb401181d2 0x8fc0c880c3140e 0xc6186816f1786 0x1e63d48337140d)) (q (w 0x271c4f188070435 0x263c27e84f901ca 0x68413a409785f2 0x2c5c38c80e593c6) (w 0x25c06a89d6829f 0xc4c4db814f09e6 0x99c4a1825305f2 0x5b44c7807302fa))))) (q (q (q (q (w 0xc44d182c304d6 0x3a450280110c02 0x282435786a70d5a 0x12d450b401193f2) (w 0x1b942b9848f09e6 0x30c06a89d70a32 0x14d428284328063 0x123c27984b3096a)) (q (w 0x3344eb895f0dca 0x30c089894301aa 0x25d435d833280e7 0x27bc01d89b7012f) (w 0x1f4c5448a03140e 0x3a628083191122 0x9ac018898f1286 0x30c0b789a300e6))) (q (q (w 0x54c4e340739412 0x275c5038a0313c6 0x1b8443d81711516 0x53e35b86b90dca) (w 0x278a0a9c3130665 0x1a2c4af85430f4e 0xec138896b140e 0x23343f782b10676)) (q (w 0x186c2df88151176 0x4620b6c1d10dba 0x26dc0b68a030c66 0x4660e8814f02a6) (w 0x54c12e80e5136d 0x27bc371862d0cca 0x39607489430232 0x26dc18987b50981)))) (q (q (q (w 0x16dc43d8a030fce 0x170435888b68233 0x53e0e88621078a 0x53c4f786e30231) (w 0x13e44e389d713c6 0xbe407284fd09e6 0x9ac4c780e91286 0x13e412e40e59412)) (q (w 0xfcc44b848282e7 0xc5c08c898e82fb 0x26da08cc6e305e2 0x1ed450389d70852) (w 0x130411f81910efe 0x278c0be89c70232 0x250c371862d02e6 0x148c52741198226))) (q (q (w 0x644503877f13ae 0x2244501823f0e36 0x48a0bec2c713c6 0x18ec4c782f91102) (w 0x278c0c7845d02fa 0x280c30c86dd058e 0xb4c390417d9122 0x278c27c87b30ac6)) (q (w 0x22e457684a10a46 0x275c50383c50b7a 0x1ad435c86e50dc2 0x2244501861902fa) (w 0x4920bec9c70dba 0x263c02c86211102 0x271c0be82f1062e 0x263c01d89b682fb))))))) (q (q (q (q (q (q (w 0x133a01dc3170626 0x1adc35c8aeb0ed6 0x280c01d848d0e42 0x57c4e58469140e) (w 0xfcc31c84fd00f6 0x2408c89ef02fa 0x45c08e89791286 0x394080811b0226)) (q (w 0x3dc4af403b9412 0x293c291852713ae 0x3a072c6d50f36 0x394503823f0c76) (w 0x280c22e85bb0c32 0x1472007c30d1122 0x10543b68459097e 0x27bc2db8a890982))) (q (q (w 0x12344f189c7001e 0x1b9c186816f058e 0x1cc01d89a30532 0x1b444eb400f9412) (w 0x63c07c884d0077 0x45c08e89430012 0x1ce06181010226 0x79c503836317e9)) (q (w 0x1cc14088190d9a 0x10840eb80b912f2 0x1bc414c8a0913f2 0x1e940d0851e81cb) (w 0xc244db8943131e 0x30c07283070616 0xa043668a0681cb 0x49c2fc8101008e)))) (q (q (q (w 0x23c4476880f11a2 0x1e940d080590e0e 0xc1c18589b71286 0x11e50489f903ae) (w 0x4bc3be858d0d2d 0x263c023812b0522 0x27e421080e5059e 0x11e37882991412)) (q (w 0x275c0c386d11099 0x3cc07c80c312be 0x4744a180090522 0xa640808113022e) (w 0xa04172803a81cb 0x1c1a01dca090ac6 0x265c2bf88dd025a 0xc2416f89b7131e))) (q (q (w 0x46c4bc80e5060e 0x10840eb85630076 0xee50489f913de 0x234410888dd136d) (w 0x1c1c00488ed022e 0x24e42fd87a1040e 0x20fc3178a03131e 0x11c4e383f308fe)) (q (w 0x16dc0eb803b13c6 0x28244fc89ef0842 0x9b411c89e28077 0x1e8c344868b08ba) (w 0x265c03589c7136e 0x20fc5178a3511a2 0x239c47681ff02c6 0x1b4c1398705131e))))) (q (q (q (q (w 0x16dc210803b1346 0x28140eb801113de 0xee50489f9001e 0x271c1f984f71349) (w 0x116c47589d7078a 0xb6c0f48969140e 0x11e2de83c313f2 0x75c03586370065)) (q (w 0x281401d86cf1412 0x11a019c9f9001e 0x27e450485630afe 0x1b451640478d9e) (w 0x118c4e3892507e6 0x280c4b4845b08ba 0x1e940f48a070d3a 0xcc4db804713c6))) (q (q (w 0x28d446885bd0786 0x239c476898f145e 0x75c008870504e6 0x281401d86cf1412) (w 0x29a019c9f9001e 0x281430b861f0c3a 0x11e01d89f9001e 0x1240018377131d)) (q (w 0x8dc09380c313c6 0x250c004818d109a 0x44c08b811d12f2 0xa044db81010236) (w 0x23c44d1880f0692 0x1b3c02387050066 0x28140eb803b0b76 0x27e45048011001e)))) (q (q (q (w 0x271c2b181c8801f 0x13ac27689d713c6 0x139c4f1401189ca 0x13642228171138e) (w 0xce00889430226 0x278c4e383f31095 0x123c4eb84dd09c2 0x4600889430066)) (q (w 0x25bc07680dd0705 0xa64373816f12e2 0x1d944c780e91346 0xce4fc81130632) (w 0x278c24784df13ad 0xee26c8b1709a6 0x278c4eb848f02e1 0xfcc4e384e909c6))) (q (q (w 0x9da023c4d90076 0x1afc35c877905ba 0xf0c0b5406b8f66 0x18044db89a31406) (w 0x1a641218521140e 0x111c5cc8153017a 0x138c4eb86e50b8a 0x133c1f983f7138e)) (q (w 0x158c33289ef00d6 0x4450284d90f66 0x11c08e81170012 0x245c3b589f0808f) (w 0x271c4eb86e50392 0x11c4f184e909be 0x4450280331286 0x28244fc800f09b2)))))) (q (q (q (q (q (w 0xc342418002801f 0x1b740e882c08023 0x280c4f782710f4e 0x9d428388870c8a) (w 0xbfc0d080111346 0x54c48e89b7131e 0x28144e389d70dca 0x136427584e909be)) (q (w 0x21243b784d08067 0x11e419891d0d72 0x16fc53888ff03d1 0x47a036c6d503a2) (w 0x248428e82090ede 0x26dc03689a312e2 0x1d2412481530efe 0x27bc023898f0c12))) (q (q (w 0x281c08985dd0a22 0xbb2023c3190fa6 0x15cc3b784d312ba 0x275c1a3848f0a12) (w 0xc6402389c709b6 0x29e08984d90bba 0xa8400480650269 0x1e9439b406585d2)) (q (w 0x268c4db86130da6 0xbc4185831115b2 0x1b4c38040dd8dee 0xa6457e89a311ca) (w 0x184c18082270bbe 0xfa437b85dd0416 0x2072074c11309a6 0x263c03786710216)))) (q (q (q (w 0xe044db87a501d2 0x134c1f480dd00ca 0x271c4eb848f01c2 0x29c50284e709ba) (w 0x282401989430226 0x622019c4d9001e 0xbdc4af8a030f46 0x268c0dd83c10b46)) (q (w 0x2a6c00c89c7118e 0x1bdc27085e901da 0x25e41b683350012 0x20644ac8a0503e6) (w 0xb1c4a6828b05d2 0x212c1f4891f0bba 0x1ae42b1834713ae 0x1afc57889b70d8e))) (q (q (w 0x6626c811302e2 0x1e642d5853f140d 0x17e438084770f6e 0x6d446588e50866) (w 0x13842ef89c715fa 0x281430986f70da2 0x64178831915b2 0x275c35f8af1136e)) (q (w 0xd1c0b884c907d2 0x13642b181131096 0x7a434d87008033 0x27bc4db877f0c0a) (w 0x1ad43778af10ef2 0x268c1218a070da6 0x2401a83d5088e 0x17d408f83ef05ba))))) (q (q (q (q (w 0x275c4e3848f05ca 0x247c37b84e509da 0x19617884d90ac6 0x9c4053c64b1405) (w 0x114c5d0817307f6 0x1dec0c68a070d6a 0xb744bc817b0ef2 0x5c426780430236)) (q (w 0x263c3d982f10ac6 0x26dc18689a3062e 0x27ac05040dd8626 0x275c01d845309c6) (w 0x123c0358a3f02e6 0x158c26c86bf0d72 0x29c1fd403b8f66 0x1ad4229879d02e6))) (q (q (w 0x5ec3bc877b140e 0x133c02180dd05ba 0xc4c4db803b02e2 0x17740328a050f66) (w 0x1a0a032c56309b2 0xe3c22981f10c96 0x133c02187790eea 0x9dc01d87210d6a)) (q (w 0xee2b184d90f66 0x18142ef87990e79 0x1bbc57889ef136e 0x90c36982fd0d6a) (w 0x111c1ea89a3140e 0xfbc1f48009006a 0x271c24785f5023e 0x1bdc27284ed13ae)))) (q (q (q (w 0x250c032803b140a 0x278c2b1891f0032 0x177450484d90066 0xa140974019801e) (w 0xb9c4c780171406 0x7cc10b86010c16 0x2bf409385e90bbe 0x1bdc47888e5101e)) (q (w 0xee24b8a068067 0x1e644c78a030976 0x1804309860b0efe 0x1b2c01987050e06) (w 0x19618186f70d76 0x16e412884171019 0xb8c33086810e9a 0x1de45018a07025e))) (q (q (w 0x2863bf87a30f32 0x268c0f583d70ba9 0x1c1c57185b90c02 0x4bc17180330d92) (w 0x1bdc2ee87b70ef2 0x29e08080650606 0x280c305872f0e0d 0x63403280a1014e)) (q (w 0x177457889b70606 0x133c1f481010dee 0x158c48f80430012 0x1960b8811b12f2) (w 0xc0c0c680330e05 0x281c36686c10dee 0x193c0ed40a18e46 0xe1c141868300ce)))))))) (q (q (q (q (q (q (q (w 0x1eec3bd84bb036e 0x282033c3810672 0x281c03389b70f32 0xfbc03286c10e46) (w 0x133c1f481010bba 0x158c48f80430012 0x1960b8811b12f2 0x280c3cc804b136d)) (q (w 0x210c1d386ff1346 0x2bf450388e50d9a 0x184422985df117a 0xfa403289c707f6) (w 0x1bdc2ee84cf0086 0xec4e3404b8ac6 0x18443bf87991406 0x1c1438186010c16))) (q (q (w 0x7cc2f48afd11ca 0x25644a68819066a 0x1bdc2ee83e90996 0x2bc44db86c70ac6) (w 0x123c4eb86d10d7e 0x19629f84328077 0x6dc33c806784b2 0x1dd43bc8a03140e)) (q (w 0x2863bf87a30f32 0x49c06a802d0b35 0x203c2d489230246 0x1c0c47888e70066) (w 0x474004800b0142 0x63401d8b170202 0x26dc4bc86d10606 0x123c578828b13ae)))) (q (q (q (w 0x1ae436384890926 0x1bdc48f804b0d7e 0x12fc58040338ac6 0x28602c899c8097) (w 0x404426812701a6 0x634491804b09ae 0xfac0f9895712f2 0x2bf42ef85e107d2)) (q (w 0x1c1447888e5101e 0x184436886f70606 0x92c08689a2814f 0x19744af80af030a) (w 0x404122834b0ff2 0x1cac25d82e90482 0xe0457887bb0d82 0x1b4430880a7136e))) (q (q (w 0x13bc27b89d7138e 0x1bdc2ee85630066 0x263c1e58a028067 0xbf4182860b1346) (w 0x29e37b87030dfe 0x49c1f580c70141 0xbf42ef85e1109a 0x126c4e389a30c22)) (q (w 0x149c4eb895f09e2 0x2bf44d085210a46 0x239c472880f146a 0x1b343cb80a711e2) (w 0x26dc3aa8381140e 0x130c25f81010dee 0x278c08d8979031e 0x474004800b0066))))) (q (q (q (q (w 0x13c40e540a1822e 0x35441289d70056 0x63c093812302ae 0x794211402b8606) (w 0xdb4097898f00ae 0xa6407282e70006 0x17840f9802b1346 0x45c08e80090016)) (q (w 0x49c02488e515fa 0x1bdc38188f1101e 0x25e40c781010f4a 0xc0c01989e30236) (w 0x282400780190142 0x271c1d187768017 0x18143088a0313de 0x28d400586010c16))) (q (q (w 0x63c37b870311ce 0x1e94181811b12f2 0x6401989e30142 0xa42005ca09001e) (w 0x268c4f7829901f2 0x1b4436986cf13ae 0x45c08e80090016 0x1b241b18b128017)) (q (w 0x123c14c877d03ce 0x275c4d189ef0e46 0x1b4436986cf140e 0x281a024c6cb0d9a) (w 0x257c5fa808b06c6 0xd840f3836d0606 0x1df451186f1136e 0x15c417640578422)))) (q (q (q (w 0x26dc4e383810c22 0x28d457e81e90eee 0x1e5c38188e711ca 0x22e02486f7140e) (w 0x273417683791391 0x26dc39283810742 0xe8c50140a19412 0x29e3d286010c16)) (q (w 0x1dbc33383530e99 0x135c097838f12be 0x7cc02582ed017e 0x29c2ef85e107d2) (w 0x168c40787ef15fa 0x1e9457188f111ca 0x1c8c37480a10342 0x15c4d182fd0116))) (q (q (w 0x282402486f70bba 0x208458c802a8097 0x29d40fa89b712f2 0x20044d68037069e) (w 0x203c57e898f0bbe 0x23c447281d503a2 0x1bdc17e88431156 0xae302803313c6)) (q (w 0x1e9440080991579 0xbac4db81f30606 0x268c04cc2990422 0x2c02589ef0056) (w 0x6401989e30dee 0x262005ca09001e 0xfa41da402b8dee 0x2bf44c785df135a)))))) (q (q (q (q (q (w 0x210c45588e503a2 0x181401589a305fa 0x7cc1da402b8dee 0x2bf42ef85e107d2) (w 0x1e9457188e5014e 0x22c37480a10342 0x27bc02b89a305fa 0x177450480490056)) (q (w 0x14844d0402b8dee 0x275c4b2848f159e 0x17ac06180d512be 0x239c4078a350246) (w 0xbf4369818f11e2 0x281c256898e8097 0x1e5c30989b71406 0x1c143bf87a50f42))) (q (q (w 0x1b4c17e804b0e06 0x2943bb404b8dee 0x201c4c789c7146a 0x39409186130c22) (w 0x25e40c781010dee 0x275c36880c30236 0x2414c829101f2 0x26da02bc117023a)) (q (w 0xc14181898f058a 0xa64378800700ae 0x25e4080804b1346 0x45c08e80090236) (w 0x148c57e8bde8097 0x275c50389ad0f2e 0x20f40ef8b270672 0xc14181898f136e)))) (q (q (q (w 0x148c34a40578532 0x281c19d89d70f2e 0x263c3eb82c9107a 0x22ac0018073039a) (w 0x25e437b829900ae 0x45c08e80090236 0x21aa02bc9ef0c0a 0x16f42ef802d0802)) (q (w 0x203c5178afd024e 0x239c47280d5018e 0xbf4421884d11e2 0x1b3c30280571346) (w 0x25e40c7804b13de 0x2c01581010236 0x282437b803313c6 0x271a005c019001e))) (q (q (w 0x234448e896908ba 0x7a413888ff131e 0x281c50181a11742 0x1f4c3bf87b1136e) (w 0x1b9427988d302a6 0x91432684aa8057 0x101439086bb036e 0x26dc1c087b50666)) (q (w 0xce3e98a07064a 0x27bc1e287d50aa1 0x148c4db87b50756 0x12e36f80d5064a) (w 0x7d4028848b0195 0x2bb42f0889d0c06 0x22c445c8afd1746 0xf1415d85bd07d6))))) (q (q (q (q (w 0x191c50189ef08ba 0x12c503823f1192 0x15e36f80d50416 0x4a408081a10141) (w 0x130c3aa4073824a 0x23444b487a70142 0x280c50480731016 0x148c3cd8a4e80e7)) (q (w 0x280c22e8073140e 0x1644f786e308de 0x271c02b898f029e 0x35436f803309fa) (w 0x1774504802b13ae 0x1c6c37189ee8117 0x26dc4e387b50c0e 0x281c019832509fa))) (q (q (w 0x18040c8823f13ae 0x11bc4f740998bba 0x263c3cd814f1406 0x354291804b180a) (w 0x16422e80728097 0xeac237898f1406 0x1b8427e89c71412 0x1cc2a389ee80e7)) (q (w 0x13f44e3804b140e 0x1ab406a803300f2 0xac04589d70d4e 0xae50480990bba) (w 0x15c1e286ad0a89 0x1b7c01984fd138e 0xeac4eb89ef01aa 0xbd44db87b511a6)))) (q (q (q (w 0x282404c802b05f2 0x184341402b8bba 0x10c1c7845303e2 0x1ae43bc8775099e) (w 0x1ecc13b87210d6a 0x263a019c4f90ac6 0x1b9c241891d0276 0x275c04d895e8097)) (q (w 0x21e429085230a4e 0x117434488d5150a 0x1ec4501804b138e 0x281c30089b70efe) (w 0x1f4c38f83330e3a 0x2e44bc818f0dce 0x183422e8a4e80af 0x281c50186d70a46))) (q (q (w 0x1ce3bf87a90f62 0x1484291819b140d 0x11bc2a889ee80f3 0x21e40958a030186) (w 0x15545478a850976 0x1ccc51d88fd1202 0x1b9c14c86d70f3e 0xc7c336407980f2)) (q (w 0xcb405185cd04aa 0x22e5e1859703f6 0x2425d83550439 0x267c12b81170986) (w 0x281c03c89b70702 0x271c4eb80730116 0x63c02b84fd09e6 0x268c14c80b912f2))))))) (q (q (q (q (q (q (w 0x281401989e30056 0x3c2ee8a090016 0xd9c196400b8032 0x270450b402b8cce) (w 0x1d2c015812f02f6 0x2b5c53d881b12be 0x1644f78129100e 0x3540d08275029e)) (q (w 0xae1928a070e46 0x192c4f7816d1405 0x271c27e89cb0c8a 0xc9450386e10056) (w 0xc44f9402b81aa 0x16fc14a82d91176 0x16e436e81d10d02 0xc5c4c782f113de))) (q (q (w 0x4a202bc30d1346 0x1a2446b880f0ea6 0x1643d3845d04e2 0x191431f89c71406) (w 0x1b203cc6010342 0x27bc02b8a070f3e 0x123c5cc860100f2 0x9d401589d70dca)) (q (w 0x263c4d189b70342 0xbc418b830d0626 0x26dc187898e8057 0x12744d181e903a2) (w 0x181445585bd0786 0x1c0c4738a35145e 0x15e17886f70d9a 0x49405a818f020d)))) (q (q (q (w 0xabc0e785a90a3e 0x23c440788e7054e 0x25a203cc0590e06 0x6142c383bd0f72) (w 0x42d085a88117 0x4a442e80c70552 0x1e4116826d0116 0xe04187898f00b2)) (q (w 0x20c440781e9136e 0xcec47688d111e2 0x18442ef83eb0e6a 0x1ddc4e388e515fa) (w 0x149c4af805713de 0x2684290852313ae 0x1e5c38188e7146a 0x281437b8a070d9a))) (q (q (w 0x6450485dd0056 0x6007800b05e2 0x6840978951024d 0x263c4db81e700b2) (w 0xc2418380f705a2 0x7cc00089a30532 0x1bbc4e386110bc2 0x257c02b89ef0eee)) (q (w 0x148c293833b13ae 0x2bf44d087350a42 0x239c472880f146a 0x1b343cb870311e2) (w 0x281437b82f1140e 0x177400c800b0056 0x263a000c00f1412 0x76184801d0bf2))))) (q (q (q (q (w 0x10042c1848b0949 0x14b406a812900a2 0x82c0fa88210e1e 0x744d18329067a) (w 0x281417889430a42 0x761ca833b0e62 0x1eac2de873f13dd 0x9344708a0307fe)) (q (w 0x203c3918943003a 0x239c5178a7b11e2 0xfac2f088ed11a2 0x239457e86110bbe) (w 0xbc450286f70e06 0x354156401d8676 0x1e428f85211156 0x268c4c783690b1e))) (q (q (w 0x1d54183830f0aaa 0xcec00e89b70e4a 0x23bc54280010e46 0x2bf430885df07d6) (w 0x281437b870311ca 0x6450485dd0056 0x3c4a1800b05e2 0x27bc1bd873e803b)) (q (w 0x263c1b483a51406 0xc1c18785551346 0xbc44db87250eaa 0x27ba02bca090e46) (w 0x14841ff828f0b7a 0x29642aa858f0b26 0x107c1b683e10f56 0x18442ef801d00ae)))) (q (q (q (w 0x239c51780010e46 0x23bc54288e515fa 0x1bdc38188ed11a2 0x28242ee802b140a) (w 0x2c1788019001e 0x16442d4401d9286 0x5142c185a501a2 0x15e1558053015a)) (q (w 0x15544f389850651 0x82c02b84650b26 0x1d043fd887f03ea 0xdc1f6886d10e2) (w 0x239c00085df0bc2 0x239457e88f1101e 0x1bdc38188ef150a 0x28242ee802b140a))) (q (q (w 0x2c1788019001e 0x26da02bc01d1286 0x263c4f7830f0746 0x15c30086130c0a) (w 0x1bdc38180010d0e 0x28242ee802b140a 0x2c1788019001e 0x16940ae40579286)) (q (w 0xe040a28101015a 0x84c4db8129024e 0x21c43fd81f50bf2 0x178401b83ed10da) (w 0x280c305868b0bbe 0x23c4407801d00ae 0x23b446888e515fa 0xac50286f70e06)))))) (q (q (q (q (q (w 0x640078a090bba 0x764a1800b05e2 0x6844bc85770ea9 0x142fc4037831e) (w 0x184c38388ed11a2 0xc24183898f136e 0x1b3c4eb89a313de 0xbc400e86d10da6)) (q (w 0x64005802b140a 0x401b800f0bba 0x27ba002ca091286 0x263c39f801d8922) (w 0xc1c187837b1346 0x1e943d089b71406 0x439180050efe 0x1774504802b140a))) (q (q (w 0x2c1788019001e 0x24fc4eb40019286 0x271c08084ef00b2 0xfa42fa88e3099e) (w 0x23944078afd0bbe 0x1bdc309884311e2 0x28144d1898f0d7e 0xc4c183830f15e2)) (q (w 0xca2002c56305e2 0x1bf43cc87a3135e 0x114c219402b936e 0x96458b84c90a7e) (w 0x22f446d838f05ba 0x158c27c86e10e46 0x15e0a789ee806f 0x5cc325863f138e)))) (q (q (q (w 0xc428c86b913ae 0xc627c856302e2 0x19e41fd864b02e5 0x1de43bd84cf0d6a) (w 0xc408e82dd00d6 0xdc503879d1406 0x281418684f91346 0xbc44a1820b0056)) (q (w 0x1dfc4db8a090ac6 0x132435c80668057 0x158c46d872302e2 0x1784028899c8063) (w 0x40c4078afd0252 0x213447888e5020a 0x13dc4e386111086 0xb944eb80d50062))) (q (q (w 0x13c0c6867b05ba 0x280c3d788bd11b6 0x1e643d186d3140e 0xc2450289a30dee) (w 0x1dfc015898f062e 0x26dc2b182f10bba 0xae5048943000a 0x166c1848aa9131d)) (q (w 0x96201bc2f11346 0x2fc50389810f5a 0x634491803703d2 0xbbc2d48979071e) (w 0x1ae436384890fe2 0xfac0f988e30d7e 0x2bf42ef85e107d2 0x168c40787ef146a))))) (q (q (q (q (w 0xa9447888e711ca 0x271c37b86d10c22 0xbc427c84f7140a 0xb944eb8005136e) (w 0xc2027c9e30ac6 0x1eb446d8453071e 0xc658b8563117a 0x1bdc309872f0e05)) (q (w 0xc341848a05131e 0x18040b9406785e2 0x1abc38185df140a 0x1fbc57e8af7056a) (w 0xcfc48188f711fa 0x19c4d181e901aa 0xfa40188a070dae 0x13c0b88b170d72))) (q (q (w 0x158c17882e513ae 0x13e4f18005136e 0x239c4d18a3503d1 0x1bdc366870300ce) (w 0x131426580dd140a 0x26dc17885dd07d2 0x13bc2674067800a 0xb401b4079891e)) (q (w 0x35406481270bbe 0x213440785a915fa 0x182c47888e711ca 0x1edc37b8a030e06) (w 0x12240358779140a 0x40417884cf0d7e 0x46c4bc818d05ba 0x275c36b8005136e)))) (q (q (q (w 0xb62b1806700f2 0x49c1848059131d 0x23c406a880f1346 0x1bdc3088703109a) (w 0x13e427b8a05138e 0x1e44eb86d7005a 0x4042b182f100ce 0x26dc08d8979031a)) (q (w 0x1eb446d4005800a 0x13c16e8005140e 0x44f185630056 0x3c50489430016) (w 0xcec05b40018032 0x4bc0c98005873a 0x29643d786b906da 0x72005c7ab09ae))) (q (q (w 0x64c2c78521051e 0x2c2aa857712f2 0x7a450387230f56 0xfa442589e30f4a) (w 0x23442ef85f911ba 0x168c51a8afd150a 0x239c47288ef11da 0x1bdc369870511e2)) (q (w 0x28144d189b70c26 0xc64185831115b2 0x1d12005c11305e2 0x1c8c17682eb071e) (w 0x182c4bf89ee803b 0x740f985e11002 0x9844db401d8dee 0x25d2015c1850326))))))))) (q (q (q (q (q (q (q (w 0x28244db80a10d76 0x268c37b8ae2805b 0xde37086ed140a 0x281437b80490e05) (w 0x13e08980370492 0x2002033c6e10491 0x27bc47281f315fa 0x1aec374803705d6)) (q (w 0x2a14112801c806f 0x7647288ef15fa 0x268c4f78219138d 0x2b8c45986050c22) (w 0x12400e804f0dfe 0x44c0338a050dee 0x15dc4bc802b0aaa 0x182c0f9885a803b))) (q (q (w 0x280c17686f70092 0x1ea43d5876f140a 0xf2200ec113003a 0x26b44e383e909fe) (w 0x182c4c783e10bbe 0x2bf437b8a030bf2 0x13e47688d111ca 0x4bc01582f70009)) (q (w 0x29643d789a306da 0x13c34380d90f56 0x268a002c8f10b46 0x1bfc571860b130a) (w 0x1bdc0248037000a 0x1774089802d003a 0x1f4a002ca090016 0x1e94002401d8a02)))) (q (q (q (w 0x28142ee8113005a 0x16504800b003a 0x144f184fb0061 0x268a002c1131412) (w 0x206407689b705ee 0x1b1c01d800915e2 0x253402286bf0d72 0x212c502891f02e2)) (q (w 0x17742b1803309f6 0x222c4d0401d8226 0xfa40f985230bd2 0xd1c26a894d13ae) (w 0xae37b8a070226 0x2b8c016c69b03d1 0x148c4eb875d1346 0x1e5c0c98a3b0a42))) (q (q (w 0x257c0dc8a9a8063 0x268c37d818b0012 0x267c17689270542 0xc44db838112ea) (w 0xac2aa857712f2 0x44c37b80490f2e 0xc600e89e3140e 0x149c4eb874712bd)) (q (w 0x288a019c5210a46 0x1b6412489a30ede 0x25e40c98a3b0d96 0x1e7c08985550aee) (w 0x1cc12440378066 0xd1c26889d70d72 0x271c04b89b7006e 0x44c0188a05008e))))) (q (q (q (q (w 0xc600e89e3140e 0x1e5c37f869b1341 0x184429186d70dee 0x14044e389d7140a) (w 0x278c01884ff09ea 0x2c0028a07003a 0x282400780190002 0xac27f89c68003)) (q (w 0x1d6437f85550c22 0x23dc47e8a4715ee 0x281c36687810dea 0x268c19f89b6800b) (w 0x257c27a875d01d6 0x1484291852713ae 0x14005c97d13f6 0x281c36687810226))) (q (q (w 0x268c01689b6800b 0xbc418583110e06 0x7fc17d400f8d9a 0xdb451182ed1346) (w 0x291c57b875b0e06 0x6637a88f711fa 0x764d181e9136d 0x144fc80190015)) (q (w 0x1e0400786cd0226 0x22002c6f5140e 0x4dc06d800b8072 0x257c0ad81331536) (w 0x44c0f48343136e 0x6c07d402b89f6 0xac4d184751446 0x1b34089801913f6)))) (q (q (q (w 0x1bd45038781001e 0x27ba00cc00513c6 0x6c190835b1002 0x7cc3ad856f1216) (w 0xa6451182eb06da 0x27ec19d802b1346 0x1e0400786cd0226 0x144f186f5140e)) (q (w 0x134200cc01913f2 0x15541b6802d8fba 0x23dc52387590eb6 0x144f184fb0032) (w 0x44c5038781001e 0x152c21940058dea 0x206c4af88f50ffa 0x23441f081ad136e))) (q (q (w 0x239c47687ef14f6 0xbec388862911e2 0x7fc10283f7131e 0x1aec3608a231346) (w 0x3e08982e905da 0x25742188455028d 0x271c2ab8979001e 0x275c27d84ff13c6)) (q (w 0x15541a384d109ae 0x1b1c17680050dea 0x44c174829f0542 0x660ee89ee801f) (w 0x2b9c4fc82471002 0x1bfc17d860103fe 0x242c57b832113ea 0x7cc369800f0b96)))))) (q (q (q (q (q (w 0xbb42e889a3053e 0x44c3ab8a2305d2 0x109a007c0050dea 0x19c403781fd0046) (w 0x18444c789c709fe 0x17841f486010c26 0x25da011c1130bd2 0xbec30086050032)) (q (w 0x2b8c4fa86ff136e 0x1b1414c89a30da6 0x44c01181f305d6 0x5e00b80088033) (w 0xbec30082010ff2 0x2b8c4fa86ff136e 0xa8414f89a30da6 0xc617586c50532))) (q (q (w 0x273c24983f10865 0x27bc45285b70dd2 0x18a430f8625138e 0x26da01bc1130c02) (w 0x22cc4eb89a301e2 0x1bfc38386d10da6 0xc40ff898f006e 0x2bdc190801913f2)) (q (w 0x3c1b6875b1216 0x3e00286f50226 0x26dc4f1840f1405 0x663c6878b0f12) (w 0x1b1c22780950301 0xc8c3e181c3035e 0x2ca018c11309f6 0x9bc2d484a30552)))) (q (q (q (w 0x135c49284890346 0x152c21983f700b6 0x21c07381610a42 0x26a410480370012) (w 0x44c132803d06a6 0xd1c4eb8a7b0da6 0x2ca01bc1a511ea 0x249419d81a304de)) (q (w 0x152c044808102c2 0x241fd84330c52 0x4c401f8455138e 0x1b1c26884d709fe) (w 0x60409f803705de 0x257c47a81a502fe 0x275c01889e31036 0xdb41b7834712f2))) (q (q (w 0x1d643ad85f90aaa 0x1fbc53d8a4711a2 0x23c447388e511da 0xc544d189b713ea) (w 0xbc4185831115b2 0x1bd40028019001e 0x19444c740058226 0x1a2c1f08271138e)) (q (w 0xe2a007c6011406 0x27e437c8233135a 0x1d7a018c6010c76 0xbb44a6836d0aaa) (w 0x27e42f884d4806f 0xe63af82330aaa 0x15d4034851112b9 0x2dc426884d313de))))) (q (q (q (q (w 0x25e44d186c705e6 0xdb41b7851d05d2 0x9c401b81f30072 0x2bf45238031131e) (w 0x3c46b88cb1062 0x2ec4db877f1406 0xc9c03383b313c6 0xc6408982890dc2)) (q (w 0x74444a40318a02 0x14442f189ef117e 0x173c1fd89f9131e 0x18041f484510be2) (w 0x2ec26884d30df6 0xba44d186bb0d8e 0x140418c81130a3a 0xf144eb403983e6))) (q (q (w 0x271c24786d50b7a 0x2a24246884513de 0x1804385814d13f2 0x1dfc3af8909145e) (w 0x244c01582d48077 0x27bc4d189d71026 0xec33780770322 0x44c3af8909146a)) (q (w 0xdb40f985010632 0xc4503803905c2 0x14dc2f1403b8efe 0x18042f889f90df2) (w 0x13441f486b90176 0x1dfc01d855509aa 0xdb40f985010226 0xee0188a070072)))) (q (q (q (w 0x134c37d84510b9d 0x1c8435c813909a2 0xe4170803b0492 0x281c28083190226) (w 0xcc4f140398062 0x28d44fd87330056 0x1dfc36c80371212 0x1aec14c82491346)) (q (w 0xc4503803905d6 0xae08983190a02 0x44c54d800b026d 0x27e454589c68017) (w 0x2bdc38086130c52 0x13442aa87591216 0x184c42f40318dea 0x257c4428a068067))) (q (q (w 0x23440c481e90bf2 0x24341b785a3146a 0x1d644bc89111212 0x1e3437a85550aca) (w 0xee30987368073 0x13541f483f313f2 0x13844f189c70072 0xc424789d709ba)) (q (w 0x268c4db86d30f1a 0xbc4185831115b2 0x1426c86f50226 0x257a01cc02b140a) (w 0x168c4db89790312 0x24440e281af0376 0xdb426e875b13c6 0x123c174800b13ae))))))) (q (q (q (q (q (q (w 0xbec01886c7092a 0x281437a81130da6 0xc610584d90056 0xcc406083e70011) (w 0x1ffc4eb403d8656 0xfe27384dd138e 0x278c08781c50725 0x81c01e8b07007e)) (q (w 0x242c190802313f2 0xbac1b681f30eb6 0x1d5c14c89211446 0xac50286f50226) (w 0x16544af402389b2 0x7140dd85a3136e 0x2c4bc836d1222 0x42408782ed006e))) (q (q (w 0xac502811303fe 0x62454b875a806f 0x6ec4bc895f06de 0x125416b403d835e) (w 0x44c09b87ed0016 0x26dc17b803c8017 0x1bd401b800b038a 0x22005c02b140a)) (q (w 0x123c06f80ef01c2 0x13744e389d70ce2 0x263c00589e309ce 0x44c01189a30062) (w 0x2e26c802b140a 0x2c3c08019140d 0xac50280050072 0x2e2af8432800b)))) (q (q (q (w 0x14ec38488df0ac2 0x278c50189d7138e 0x1e2427284ed140e 0x663bf87810f16) (w 0x271c3c180611405 0x137c2718a0713c6 0x234c38e89d70dc2 0x10f2011c4d90efe)) (q (w 0x69c45d80c3138a 0x16fc247805f11d6 0x138c36e81d113ae 0x18fc30089c713de) (w 0x278c50189150c96 0x1e1c3c98791140e 0xbc44c789a3136e 0x8c18b830d0626))) (q (q (w 0x1dfc26c8019140a 0x24942aa86148033 0x8b41cd826f0ec6 0x22ec4588831148e) (w 0xb2c2df895f1302 0x1be402c86dd03a2 0x18fc4fc89c713de 0x1e4450189b50c96)) (q (w 0x263c4d189b70c02 0xc5c18683130e32 0x15ec29784f905e2 0x8e37080190efe) (w 0x17b449281bd12bd 0x22e45d18aed02aa 0x275c36d83c50b7a 0x234c4f789c70c02))))) (q (q (q (q (w 0x117c34887d90526 0x1e3c4db8a030626 0x1dfc01189e30f26 0xae02b89a28047) (w 0x263c00d80d70c7e 0x1c8410f89d7138e 0x1c34030823b128a 0x278c501831309f2)) (q (w 0x1e1c3c28783136e 0x643bf8023140e 0x14344d140239286 0x4a442180318036) (w 0x22ec517880f11ce 0x61406783c50b7a 0x1544a2895f0526 0xde3678385124a))) (q (q (w 0x9fc01cc1b70d41 0x5641a68435047a 0x23ac29d81a70dd6 0x275c24784ef088e) (w 0xde4e385bb006e 0x10bc1ba814907b1 0xf632c84ef11d6 0x33c01fc8610e09)) (q (w 0x6c01e89d70da2 0x180401b89ef0c86 0x25144af8293030a 0x271c1c2892500aa) (w 0xc617e8030807b 0x27e443a867703c5 0xfc3148611131e 0x271c24c86d1019e)))) (q (q (q (w 0x14ec13d835c807f 0xc4374803f13ae 0x27bc30e8036807f 0x257c02a803d007e) (w 0xa4c4a28925030a 0x2b3a01bc9c7070a 0x275c4af848f09de 0xf606180d5019a)) (q (w 0xdfc0c089df02ed 0x6544bc89250aca 0x19641af895f030e 0x4940c289ef0202) (w 0x203c01e812913ca 0x1c4402c88f111ce 0xc1c18789a3131e 0xde01889c7006e))) (q (q (w 0x26544c0818712f1 0xfe4f181850b6a 0x11c42c289e10015 0xec401c400b89ee) (w 0x1d4411e83af041e 0x16642af84330cbe 0x21644c040398ac2 0xfbc080807b0c02)) (q (w 0x275c21986d1036a 0x14ec298853f0012 0xe408f85ab123e 0x11ec27b803f0016) (w 0x278c5018031006e 0x1e2c3c48a07136e 0x281437a87810f1a 0x250c3bf80190046)))))) (q (q (q (q (w 0x20e427284848017 0x193c3208a050036 0x122403d80cf0c96 0x24290898113ae) (w 0x16ac0808079099e 0x47c0da83ef123e 0x11ac3e1857b09ee 0x15741b781068033)) (q (w 0x4a4091875b009a 0x23944078a7b148e 0xc0c38188f111ce 0x1bd43688037136e) (w 0x138c29087c30016 0x14ec4eb80cf138e 0x144a1857b1302 0xac4c740238002))) (q (q (w 0x245405e863f05e2 0x1f0c29786e11192 0x26dc18188ac8057 0x8c01b83c700a2) (w 0x33c0158a050dea 0x14ec2d389d709c6 0x144a185211302 0x6143e1857b0002)) (q (w 0x33c0ce402b938e 0x6cc0d5892512be 0x291c3ad836f12f2 0x1c0c47888e5101e) (w 0x1b4401b89b70606 0x13bc50289d70dea 0xac2d584d909f2 0x250c0c28019138e)))) (w 0x1f0c00080050016 0x1988d6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,126),(1,8412530502474181976089),(2,1253503),(3,9002857885867424759941),(5,10201604223),(7,111230362964086603693957185),(8,75263048677333159991648281),(9,7674638256168252850309),(11,70124486732194071538974854),(12,9335137992517187395745),(13,15100870713),(14,1711473423597699197),(15,66498188942734347585355909),(16,76472380379406792505098386),(17,626470505961064439152963223556),(18,76473745654667421163258044),(19,21269615559050744104873840145791631368),(22,999917877284241558),(23,626470506219228780348556173457),(25,316949224417054768487547084838),(26,117111478722693),(27,42540427911502140198012590716277686297),(29,316949224417054768488486731817),(30,1139534404339834901),(32,122060287565959),(33,122060287918215),(37,75263048690890141113786393),(41,693275741697817789794676277265),(46,21269940062743378814009697915707244561),(50,1139534415615705294),(52,1121523314164293729),(54,38690238382116451924746281),(56,30575915336141759482698150500069187657),(58,29319587378422851043532822),(60,123709958037702),(61,8560262142083443769477),(62,1860057023371984958),(65,9335083938325132976273),(66,7626814957052998873015938116493368),(70,381156796076879413497246574458370305237014),(78,102765963206874462404886548),(79,13909367506315160232009),(85,16443154516),(88,131406606581964),(94,1153058410180837557),(98,943348999915641518688272425001),(107,810733705034899477),(112,118761350307975),(126,4685909879623967440927),(127,21270000932261458332952081026183856148),(131,135120634412843012),(136,316950433268857700701167878176),(138,174239194852250977566445826938560344956948),(143,122060287844487),(144,1040453574210011268),(158,316951036920110768772266459168),(160,626467786025539740936940282013),(161,1711489363026616436),(165,316951037805698617093003083808),(166,38690312169093848220811302),(167,250090487439953623464771133460),(168,382506958784719434663660710915661212418073),(186,124809469542550),(188,38690238449668248855814164),(193,2576175539736011322434326119047197),(200,136904768659640),(212,9187347836354843353238),(218,123708951306390),(228,127008492921033),(233,136903963353236),(236,42540427909027167736233862451151937705),(240,633901773675247879287813349545),(244,1711438235534106677),(246,18777313052093003310028687415124893716),(247,3481929),(251,316950433268857700700899418144),(253,136901815607460),(257,136901345706132),(262,1013431426489106636),(263,139101174472878),(270,136901815607429),(271,1121520016770474165),(273,309519165702374330993159118865),(285,9187564039927108141225),(286,1153060608667254963),(289,73752777004220180550238404),(293,20106967047813607907163977044795269142),(295,9187564043775398912184),(301,99136086609449551411879961),(303,626455393059973521956687487112),(305,1139547610023534785),(308,9372026980363983642793),(316,1121520015226773661),(318,106115355779217),(323,9187451443338951557268),(328,8449437547608159715461),(331,37782769240634789468741661),(333,9335137995816191828137),(334,21270102396309607185620503641918406688),(337,17281748995341499459411999600389832712),(338,113643749955258445145481289),(344,11363464596172608667668),(345,9445602261633114284177),(348,3137893),(350,812122821652252239999162458182),(351,633901773859782885566607753384),(354,106115557138601),(370,123709958037654),(380,92362802372633),(397,1153058410180837569),(398,9187347846801680384133),(400,3449191),(402,4612122914324849532953),(407,21269615559049534883906320337264082952),(424,1860057023371984990),(429,125906699329705),(437,14497136787),(446,34896172967698559089930703724191676887019006451830),(452,12819202207),(454,828758550046302358),(463,2596428234245248338204961542815776),(467,113643639274794003492175945),(468,1139547609419489464),(469,140754200338601),(470,38690238328066110913134612),(477,77380587633871626241188045),(487,73752592536779443454714057),(488,117110136447109),(489,125908847075529),(492,1031444175731146949),(496,13577884572536523202633),(497,1139531116745236676),(498,99139185693987378546917384),(516,104465752727702),(517,21269940085032647230299294351254355976),(520,263423249773732039698089758487467610857269897663291412),(521,732910979747165599350059769881),(530,102762421323925919114084425),(533,72846340893919642593140872),(539,1013430876330598560),(544,9003096605238333579301),(547,139103322153093),(559,1139547611097505976),(570,127005741097110),(572,633901773859769369270167445601),(574,118761551609991),(577,136904567234744),(579,15384998937023700566036),(582,1121530463137636536),(591,2821372338368133293495297255375185370151534648),(592,12544200349672429617172),(595,9002839869818171211924),(600,990910679573102740),(603,8117526774614708363397),(604,102762421323924269040902169),(611,314470925933356883129538314272),(612,122060489293974),(641,8892344070555641061533),(645,9445872508950931742894),(647,58337681405932864185557137),(650,9371954918371362455710),(652,136904097570966),(653,8449622216635707965641),(654,136901949825174),(655,316949223310056435194525851668),(663,139104932864184),(678,8449437547608159789189),(679,102762421323925919114010644),(680,102762421346446116274118676),(691,13208413757209049636934),(692,68009715161141307633746065),(694,15385161086951250894877),(695,4686036011202006990904),(700,130857387729097),(706,9445818456959444656288),(708,77380144655277889508679840),(709,75263934305763913476087968),(721,3547457),(724,1878065923584835634),(738,9187469459386929922181),(739,3137895),(741,1720514704223158366),(754,76473745654667421699965096),(755,139103321497684),(757,693273020434118519865450110998),(764,1657456612388380713),(786,131956898472041),(804,1860091658055442550),(810,8117540287063797440645),(811,93090424349583742737989661),(817,881479805569698043935794700361),(820,3514649),(830,127006345175209),(831,1139516821416091817),(838,1724943535449104454),(839,1121520016367542422),(840,1139547611097276600),(847,1720444885033492574),(849,812120101089506725772310945817),(853,77379554490089513994952861),(857,136904097570951),(893,118761350029447),(899,13872528070709319761976),(900,139102516781257),(903,3219805),(904,113643491687314119574593577),(925,792320315454636805756142477337),(929,9187577554024525136041),(935,1157564208629350464),(944,111225898279992691115171857),(948,1711437685778751580),(955,114857251053837744918659169),(1003,1139510222869659781),(1009,1040432680939102358),(1012,1121522216397775032),(1015,3547445),(1019,3350847),(1023,127007888842902),(1025,38388006895683750492545056),(1028,1026930677478531177),(1031,3547417),(1032,21103786585559532746109741331061571601),(1034,1878058225996570665),(1043,72846082639502610793832584),(1045,871548175221081538409928065049),(1048,3547433),(1049,1153058408301666473),(1050,127008962560169),(1054,7859141737249454235781),(1056,3121509),(1057,113643491687322916674248729),(1059,1080990369707925609),(1062,20106967047813607907177487843408920596),(1064,101167016517767),(1074,9372044968920748310676),(1076,1098999269653250196),(1079,70124486754712069675851909),(1081,9335097462319832539309),(1084,871548477452536442067221741593),(1086,1121530463204868265),(1089,1153058409174278345),(1092,4624934140076169162931527503552660),(1094,316951037805784190984085291044),(1095,1878064823268057124),(1103,2596457943596933294784660747231252),(1105,13208440776058035019846),(1109,4464575992130573893668),(1120,1153058410180968617),(1121,3481959),(1122,1139547611097137321),(1124,139104932995241),(1128,3481969),(1129,140754200207544),(1140,869287647956426902),(1141,139103322153156),(1146,139102919057565),(1148,9335137994716478775460),(1149,869295895098941590),(1154,12953493663),(1155,113643749955255695292571704),(1163,1121527164602851529),(1164,1237124),(1166,136905573867689),(1167,14899937427),(1172,1098981675319500964),(1174,314470925933356879830466158617),(1176,1098984424568430756),(1177,93091678957866535208001556),(1178,693275741697858330437659820040),(1179,65289669010057028514783365),(1184,623989790031627763300548747425),(1188,812119194395164532798566768665),(1190,999917876881440918),(1191,8486515703133389774982),(1193,9372026980363983503529),(1194,3568500377594541256872627076019992320480059412),(1195,999907981276790943),(1197,9187514493731318595751),(1198,1035941177416278183),(1202,8449599696438547423365),(1206,13577375661930943479881),(1209,8043753309119289303172),(1213,869295895099048086),(1214,14020660472952466079836),(1216,139103052759068),(1217,76473450434700800018735264),(1219,4722875445156432445481),(1221,62871559003799854209179781),(1224,38689980168233468455075888),(1228,102766848650590000463364116),(1231,106115624247446),(1235,98961750958101),(1237,1612415118355529766),(1238,1612381586539331688),(1240,108205650059062088722989160),(1241,13134897024933561270376),(1242,9335174031760842088664),(1247,1153058410180837545),(1249,3449189),(1256,9335183037310225408172),(1257,106690950460167170545598484),(1260,287233524912156870526290698310),(1261,174243349176587446110611756275080901107732),(1264,9445818456959042052256),(1266,1878067571845406761),(1268,1616856044880568356),(1270,9335174031760170688681),(1274,113643749955258444071501877),(1277,1711506405456773180),(1292,3023201),(1295,21270183473947890939587346735894306838),(1298,6936804533563372576901),(1303,3416421),(1304,89466598545432033404174344),(1306,3416445),(1308,316950433269001833483577524304),(1309,316950433269001833483577524256),(1315,3383679),(1316,3137917),(1317,122060086517910),(1320,11363568183911840456729),(1341,3416405),(1344,1044962122311188649),(1346,3514721),(1348,1121523316177961144),(1351,3449173),(1363,3023207),(1365,101167217893526),(1368,139104663273524),(1372,9002857885867424587923),(1387,3416373),(1403,3449209),(1406,3383655),(1418,1022418282630906004),(1421,117110136283270),(1426,812119194395110487953636663321),(1427,139101174407332),(1428,93091568128783305247465492),(1437,3449161),(1444,139100905971886),(1466,1139511872942481541),(1484,140754200363221),(1488,38690238206451326640324640),(1489,3514697),(1505,140754200363189),(1515,316950432383517580599258161177),(1519,1855553423610183765),(1520,1855553423610224725),(1538,38690238449665500076744724)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1011682 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x8c47383c7090d 0x26dc18181970e06 0x33c37a86d1006e 0x14844c08a0513ae) (w 0x271c26c84f909de 0x642c289e11306 0x1400589430f86 0x49200cc57b0002)) (q (w 0x135c41a81010036 0x101c2ef89f907ee 0x25b44f7848907fe 0x234425084b90946) (w 0x23b44078a7b15fa 0xa9447888e711ca 0x138c37a86d10c46 0x9c408a4023819e))) (q (q (w 0xbc44db898f1346 0x1b8418d89bf017a 0x8c502852f09f2 0x14ec4eb84e3019e) (w 0x8e2bd85211302 0x188c4678af70549 0x28144eb896d0dea 0x16c427c84ef08b6)) (q (w 0x15a2015c0230b5e 0xdbc49289790236 0x23443ad876106da 0x241c47288ed148e) (w 0x1bd427686230606 0x1efc3e38a05136e 0xc0c426402b8056 0x26dc37a84e50da2)))) (q (q (q (w 0x33c3008187140a 0x25e44eb87bf0f8e 0x1e42d9898100f6 0x247c00481010236) (w 0x6d41f78467086e 0xac4e384f7023e 0x92c4d1402b8af6 0x26dc0e0802112be)) (q (w 0x2394523875b06de 0x1bd427286d10dfe 0x864eb81851286 0x26dc4d18271130d) (w 0x98c05e898f13de 0x28143df891d1106 0x25e435c86010042 0x46c03c84cf00f6))) (q (q (w 0x119c48f80090202 0x13dc08f81b507de 0x864a1800b0056 0x40440784e3024d) (w 0x1e426a88d713ae 0x16413884490d16 0x26dc300898f0b56 0x1c644df82f10046)) (q (w 0x13e43df86e10636 0xc601581850a5e 0xdbc49281b312f1 0x291c468875b0ec2) (w 0xc0c48388e511da 0xde31184ed0dea 0x6c4eb81e103b1 0x241c15289a31562))))) (q (q (q (q (w 0x25b44678af71086 0x71c011892508c2 0x188c01b89b70f8e 0xc450286f509da) (w 0x280c0158021138e 0x1400589430032 0x25e200cc42d0002 0x4940b281010ad2)) (q (w 0x275c06a80590a3e 0xc3c27789a3131e 0xedc2d682f1060e 0x11841368925038e) (w 0xcec290836d08b6 0x1a7c3ad896d0d16 0x291c468873512fa 0x2394476880f146a))) (q (q (w 0x13b41d388f111ce 0x8650386cd0dea 0x14a421b81c112bd 0x239c51a897d0a42) (w 0x1e44eb84e50dfe 0x1bd401089c707de 0x1a2a010ca070d9a 0x234439a875b072e)) (q (w 0x23944768a35148e 0x26dc181808511ce 0x1b3437a87570042 0x27e2010c687140e) (w 0x1a1c010860b0c4a 0x8e03d80088043 0x13dc08f83ef123e 0xfdc33a85fe8057)))) (q (q (q (w 0x27e44f781ff0b6e 0x18a4308861d131e 0x11ac300802b138e 0xde1e285bc8063) (w 0xbba01cc7cf0d55 0xa6408d898f0826 0xdbc4d1897906b6 0xe44db81e9072e)) (q (w 0x14a44af803713de 0xdb429087350676 0xfdc2ef89f88073 0xe44eb807907d2) (w 0x2bf4523897d0eb6 0x23944188a2f146a 0x13b437f88f111ce 0x11ac50386cd0dea))) (q (q (w 0xc60108a030062 0xb9c4db83071345 0x7cc1b6836f03a2 0x1394019856f1156) (w 0x27e44c7801b13de 0x1904363897913ae 0x46c03c86350c9e 0x6d41f7802b099e)) (q (w 0x11ac01889c709ee 0x1bd436680211406 0x1b44db4021940e 0x8742d589a30f9a) (w 0x1cd4399833b0a42 0x263c37c86d5018a 0x19444fc89ef1406 0x191400486010c96)))))) (q (q (q (q (q (w 0x47c233802b0c72 0x268a015c4f9123e 0x7a40e6833b03f6 0x20c451a822d0e6a) (w 0x9c434588d7119a 0xc64c7801b00b2 0xcec01b884113f5 0xf4400389ef13ae)) (q (w 0x214443e80090c8e 0xe618b82990dce 0x26b44bc83e912ad 0x168c57e873b0bbe) (w 0x7a419f890311ee 0xc5c01c89a305ea 0x13e448f8a070062 0x234c4a040318c1a))) (q (q (w 0xc4c3e685b30b56 0x8744d1403f89f2 0x28d439a81e90676 0x241b7875b1212) (w 0x135408d811d12f2 0x247c01889f907ee 0x281401589c709f2 0x133a018ca070042)) (q (w 0xfc38e84490d72 0x10c421683130f9a 0xb942a9403f89f2 0xdbc4bc811b0356) (w 0x1ccc47b8a470eb6 0x1f242d985ab0a42 0x10b40188a0308d6 0x26dc27c8a070862)))) (q (q (q (w 0xc60108a05007e 0x2f42908bd71345 0x7ac4f740478b56 0x268c5478203084a) (w 0x30145eb88fd0186 0x12627186ad0e66 0x1744f782f11511 0x16b40df89250446)) (q (w 0x138c02387c91406 0x88c31689ee808f 0x11344928a030bee 0x257c023846d08d6) (w 0xdbc02485210a52 0x46c08e89790012 0x275c35c86c30202 0xfdc03c84cf09aa))) (q (q (w 0x247c01886f913f2 0x281c01589c709f2 0x84502803f136e 0x2c6c14880088057) (w 0x27bc3598299061a 0x1b6436a89d71346 0x13e448f802b0dae 0x645038021140a)) (q (w 0x4002800b1286 0x17141ed820c8033 0x1b9435982430012 0x263a010c4f9091e) (w 0xdc592860110fa 0x270c59d84e3078a 0x1be430485de8057 0x24741f9898f13f2))))) (q (q (q (q (w 0x23f41f4802b138e 0x263a015c8f715fa 0x280c30487c91066 0x27e437c88a30bbe) (w 0xc61f484f907e6 0xc44e384e30a9d 0xac37389a301aa 0x23dc47e8afd151e)) (q (w 0xfe36b84f90e66 0x186418b823b1405 0x270c5928037131e 0xde1e284e31676) (w 0x268a023c1c10b15 0x12619d821d067e 0x2bf401b8031138d 0x1244fd88f711fa))) (q (q (w 0x14a44af8047136e 0x13e41f4803f0a42 0x27e2018ca070dae 0x291c3a1875b0df2) (w 0x44447b82f10036 0x1241b7818d13f6 0x1f3418d4037940e 0x25e401bc037136e)) (q (w 0x133c26a86b90236 0x281c36b84f90062 0xc4c015801c8063 0x13544a686b9061a) (w 0x2408e80410086 0x1b5c27c891f0062 0x29240f4401d940e 0x268c4db836d0eb6)))) (q (q (q (w 0xc3418982ef0df2 0x4844a686c713f2 0x2408e80410086 0x1c542d5402b923e) (w 0x17642eb84430872 0x268c06a82b1039a 0xc637182f1061a 0x1fa44a68a8912b9)) (q (w 0xc201fc4f909aa 0x7a419f89030fde 0xc3418989a3136e 0x1b0c21983dd007e) (w 0x25e408d868f0992 0x27bc371802b006e 0x844eb86d7003a 0x7650384f9123e))) (q (q (w 0x175c02c86291461 0x7fc2f889c7131e 0x7cc2f489f907e6 0xfa435c86c705de) (w 0x582015c4d509a2 0x26dc09181c10186 0x241b781670112 0x40408d811d12f2)) (q (w 0x1041ee80088063 0x1b1c36182ef0056 0x247c37a803109a2 0xc1c4d3403786da) (w 0xdbc0b389b70246 0xbc4080811b12f2 0x271c4a4898e807f 0x17a44fc83f303fe))))))) (q (q (q (q (q (q (w 0xbbc01b81f313de 0x13241f486c70866 0x257c01f84d509a2 0x1a7c19d85210a52) (w 0x291c5d1873512fa 0x203c4188a3515fa 0x239c47288ef06da 0x1394381856f11e2)) (q (w 0x7450286cd0dea 0x271a01bc2f1140e 0x16429e84b107aa 0x48c093895f0186) (w 0x59c1a840418bd6 0x13b4388804111ca 0xec4fc83f3138e 0xc3c183898f1346))) (q (q (w 0xbc437a836f136e 0x1bbc4f7403b87d2 0x27e4020c2430c0a 0x2bdc0e483d50e02) (w 0x1d6c276890b138e 0x123c36686f50ade 0x257c4b289ee808f 0x1c041a185210c3e)) (q (w 0x263c4d1873512fa 0xc3c1838a3511de 0xec4db88070cd2 0x244bc804706de) (w 0x1e402181010236 0xdc4eb848f05ca 0x281436686f505e2 0xde48f8a07003a)))) (q (q (q (w 0x244fc83d50081 0x271c247811f0392 0x1c0427284ed13ae 0x12c201dc91f0e06) (w 0x257c07a81c1003e 0xcec32a89a30686 0x28942a68888803f 0x3540e089a30532)) (q (w 0x14a4091895f0186 0x26dc00f89d709ca 0x25e4004816706de 0x40408d811d0996) (w 0xdb401685210676 0x1cd44be869f0eb6 0x23944078a35148e 0x1bd401d88f111ce))) (q (q (w 0x281c00e8a050d9a 0x257a00fc037123e 0xcec29085290062 0x291c39a897d0d3e) (w 0x239c472880f146a 0x10cc381856f11e2 0x13544eb849309ca 0x1bd400f8079099e)) (q (w 0x281c00e8a050d9a 0x18144fc401f923e 0x271c57b83f30dfe 0x133c3b4807111fa) (w 0x275c35c852909ca 0x28941e8800712be 0xd6c42889ef0012 0x268c4db8299058a))))) (q (q (q (q (w 0x7c17e83030036 0x1b3437a891f006e 0x7e503801d140a 0xbf400d84091345) (w 0x2bdc3ad870306da 0x1bd447b88fd148e 0x18a41cb822a805b 0x263c4db81f300b2)) (q (w 0xa64204899f05de 0x1fdc450403186da 0x48a01bc55b06e2 0xdc01dc16702d2) (w 0x2c4a180d503d2 0x198a020c001000a 0x153451289ef1012 0x45c08e803f0012))) (q (q (w 0x1044d182990062 0xcec290852912be 0x291c39a897d0d3e 0x203c4188a2f146a) (w 0x15bc47888e711ca 0x1400589430e06 0x281c36680010dea 0x27c37f403f938e)) (q (w 0xb141ad89ef0c3a 0xc0c00d89a3136e 0x275c4e3803f05fa 0x7c26c84ef09ee) (w 0x7450286f50d9a 0x140058943140e 0x7600c857b0002 0x1f1c173822f0771)))) (q (q (q (w 0xa6433f8b2706b2 0xbf418189a3136e 0xbc400d852f140a 0x11d44a784d6803f) (w 0x214408b8495123e 0xb9a01fc3090532 0x2d2400a81f904be 0xfc00480070fae)) (q (w 0x1bb414c830910a2 0x81411089aa802b 0x2554094829d03e6 0x257c4db80cf032e) (w 0xcec1b28b4906b2 0x23c440785a30532 0x139438188e515fa 0x14c4032403f8da2))) (q (q (w 0x17e43e1850a8083 0x267c17789b7040a 0x291c468875b06da 0x139438188e511da) (w 0x7c17289d70da2 0x2392021c2990dea 0x26dc381836f00fa 0x275c18386d109ca)) (q (w 0x25e40048447000e 0x1bd400f811b022e 0xbba003c6ed0532 0x1c0c0f988e50c92) (w 0x27e436884e50066 0x7c172804313ae 0x179a021c2990dea 0x7c0038009007e)))))) (q (q (q (q (q (w 0x10c08e81170dea 0x1e0208015131e 0x48c3ad81670b95 0x23c4472880f148e) (w 0x111c4eb84e50e06 0x45c08e89790012 0x7c3ab81010236 0x8f417440158dea)) (q (w 0x17e419487c30cb2 0x1bf410589e513de 0x41a01fc3951346 0x4a44e383c70052) (w 0xe6427b84a10246 0xad4268848b0a56 0xa5436385a90cae 0x239c53d87ef0e62))) (q (q (w 0x156c44d870f006e 0x23c4407875b0076 0x1c0c4728a470b96 0x5417289d709ca) (w 0x268c369801f007a 0x250c00c801d000e 0x1400586f50eae 0x209a021c57b0002)) (q (w 0x271c50183e909ee 0x27e4308860b0bd2 0x8d40f981ff135a 0x263c02182e905de) (w 0xdb401d8037007e 0x291c468875b0b96 0x2394476880f15fa 0x139438188f111ce)))) (q (q (q (w 0xf400a82e513ae 0x1bd400389a30da6 0x7c2bd800b0eae 0x10400080051286) (w 0x10ca003c019003a 0x132435f80158776 0x124c00a403789a2 0x16415140158d7e)) (q (w 0xfa420d89c709c6 0xdc0808015099e 0x116c0c2860113ae 0x16bc38c898f0042) (w 0x1b8418b891f0b56 0x281429784f90f7e 0x7400f8041000e 0x400289430032))) (q (q (w 0x20542f289ee800f 0x1d7c13889091406 0x268c0c6836f027a 0xc344db8601131e) (w 0x1b8418d8719062e 0x23aa00ac01f0a5e 0x1b3c4eb89ef07b2 0x1c244e340198da2)) (q (w 0x1c0c27284ed13ae 0x1d644858af70032 0x5200cc4330dea 0x10400c8a050f7e) (w 0x1b44f74015803e 0x18044d1898f136e 0x2f44df831b07b2 0x123c37284af1732))))) (q (q (q (q (w 0x271c271814e8033 0x35431d8639131e 0x263c13c895e803b 0x223448481d10ada) (w 0x744fc86f90eb2 0xc4c10f87211346 0x1b9c05e401d8dae 0x6341b781f68043)) (q (w 0x27bc300801c806f 0xc4c18d87210dc6 0x844d18037136e 0x281c00c89d70dae) (w 0x21440044019802a 0x257c14c86e71572 0xcec1a080491346 0x28d418b873b03d2))) (q (q (w 0x2444484898f0b46 0xdbc09e875f04e2 0x1f3450189b7031a 0x24cc3ac401d8f92) (w 0xd0c48189090fde 0x257c06b87330ada 0x14e42a086d913ae 0x8400c89a30a42)) (q (w 0x545038433003a 0xa5a00cc9430016 0x18044e389ef078a 0x20cc1d5895f13ae) (w 0x1f3413c88d30e42 0xbc400d82f5136e 0xe436a89ee803b 0x180432389c706d6)))) (q (q (q (w 0x1c7c3a1891d07f6 0x268c14c86e710a2 0x64178801b003a 0x250c0058015140e) (w 0x24a427280aa8033 0x8a00ec9b30dfe 0x27e41f9847306d6 0x185c30289c71406)) (q (w 0x27bc00e86010c3a 0xbc400d835b10a2 0x1bcc1e7401d8532 0x13b44eb89c7091e) (w 0x7600e870309ca 0x146c2818625108d 0x13b44eb89c7091e 0x1c044db895f09ca))) (q (q (w 0xbf401b83430e06 0xcec290801d1346 0x28d457b873512fa 0x1a7c484890b145e) (w 0x6450286f50d9a 0x2c4a18015140e 0xcec2c440158866 0x27ec4d189b71406)) (q (w 0x7c17e83030c46 0x2bdc38186ff0036 0x1b443ac802d1216 0x28144eb89c70dea) (w 0x13dc2ce859f0986 0x5426c84f909de 0x15942b0855f12f2 0x2c4a180070aaa)))))))) (q (q (q (q (q (q (q (w 0x5a003c001000a 0xa343f181ff022e 0x185c3028a0313f2 0x242c57b86ff0c02) (w 0x155c4f787590d9e 0x2414162897906b6 0xc0c4c789b710a2 0xa6437a84eb060a)) (q (w 0xd6c4f7401585e2 0x148c17f8551131e 0x1ef43e58a07136e 0x1b9c17882cd0186) (w 0x9a433e40178532 0x18644fc898f13de 0x5c501860d0c4e 0x1c6c4eb84fd138e))) (q (q (w 0xbc430081910e3e 0x25ec4db40178dce 0x263c4f782ff03ce 0x28bc00b89b30b7e) (w 0xdb43ad890914f6 0x7ec0e689190a3a 0xbc414c8757043a 0x23da00cc015140a)) (q (w 0x25e44fd855706a2 0x6e19d890506b2 0x64400ec52513ad 0x280c007895f10f2) (w 0x2a144fd88c906ca 0x24344878a3511a2 0x7e0d0833b1212 0xdb44bc811b05d1)))) (q (q (q (w 0x862e5875b0aae 0xbfc4e3898f003e 0x6400d89b70096 0x281417882990eae) (w 0x21bc58a4019802a 0x246426285fb03be 0x1f8c3a1863b03fe 0x281a00dc6e70532)) (q (w 0xd5c1ac895f0306 0x1884447401f8676 0x79c3af89ef1212 0x73428e897b06da) (w 0x7c18e89311232 0x24144bc818f0aae 0x6c4c782ff136e 0x27e424689c709d2))) (q (q (w 0xbc414c80190df2 0x6600a8a050dce 0xf843e586331785 0x123417f89c7136e) (w 0x17844d689f9131e 0x29ec19088d1002e 0x1d6c484890b121a 0x1474175836d03e6)) (q (w 0xa643ab821d1232 0x5450286e705e2 0x1d645248738802f 0x257c50385570a4e) (w 0x24141ab835912f2 0x1b5c4eb401f8676 0x23143268a070322 0x2bf408d89b08047))))) (q (q (q (q (w 0xf8449688cb12f2 0x280c016c60d08ba 0x13a400d89f90046 0x12c17f89c7131e) (w 0x1a9c00b801f136e 0xbc400a8a050032 0x13a401640158532 0x8c4e389f91406)) (q (w 0x1b2c14c891d0036 0x8200bc30d0d4e 0x30c49a40198eae 0x46c48284a7136e) (w 0x30c08088648037 0x25e40c78129024e 0x64488880f0036 0x444e384e900b2))) (q (q (w 0x1d5c1868017131e 0x1a9c36580150532 0x27e414d8a02802f 0x18a43088623131e) (w 0x13c429989728037 0x123c1e980350e12 0x8a422089f8803f 0xbbc1f481f30bbe)) (q (w 0x263c08d805909ae 0xdb4184865912f2 0x641f085550aae 0x291c46885cb0eb6) (w 0x2394476883115fa 0x271c00d870711e2 0x275c4f7848f003e 0x1b3436886cf140e)))) (q (q (q (w 0x1a9c00b8a0509d6 0x5414c87570d96 0x21cc4e886c8802f 0xf844fc85b70c56) (w 0x23b457e88d10bbe 0x1bd4381801b11ca 0x256a010c6ed0532 0x2aac1758a890c8e)) (q (w 0xa6418684f30322 0x135c2aa85ca8047 0x8447283e9148e 0x8c50286f50e06) (w 0xaa010c757091e 0x1b0c1f4805907ca 0xc2426884d5131e 0x1d6c00c855506da))) (q (q (w 0x2bf45238ba30b96 0x23c447288ef1062 0x144c37a87030036 0xff414c8757140a) (w 0x278c4a184e90042 0x9c407e401b8016 0x25ec1c489b712f2 0x7ec1ad81e7131e)) (q (w 0x14745558a031692 0xa6400d830d08be 0x23439d401b93c6 0x1d7c48885a3101e) (w 0x155c59389b706de 0x24644bc81eb031e 0x2c00d81010236 0x278c4a184e90532)))))) (q (q (q (q (q (w 0xf1403a401b8dda 0x20f45ba89d712be 0xc2414c81011232 0xae2e380188043) (w 0x7cc37c86070bc2 0xb63f182eb13f2 0xc4c783090042 0x5414c801b13de)) (q (w 0x250c00589e3002e 0x155c40189d68037 0x24644bc883d031e 0x263c184802d0236) (w 0x5414c89ef0006 0xf7c25b402189d2 0x28ec4eb8521091e 0x25e40c785571006))) (q (q (w 0x5e201ac11b1232 0x8c43289d70186 0x1d5c37a8a05061a 0x291c5f040378de2) (w 0xc34011801913ae 0x27ea011c0370532 0x239c4188a350062 0x2814381856f11e2)) (q (w 0x8401a80370046 0x54274801b140e 0x250c00589e3002e 0x127c24484d68037) (w 0x7cc01989f907e6 0x7c32082ef13ae 0xc2fc811b0eee 0x155c4c789b712f2)))) (q (q (q (w 0xc24183836d0aaa 0x234400c875b0b96 0x23944768a35148e 0xa643ab870311ce) (w 0x263a001c017002a 0x463738011123a 0x281437a84eb0005 0x5400d89c70022)) (q (w 0xe4f1800b1286 0x135c01983f313f1 0x6417686c703e6 0x46c2aa875b06da) (w 0x1d5c2e5855712f2 0x1fc05440118dea 0x9f4123841d0832 0xa7c26b84d10012))) (q (q (w 0x1a1200ac6c70542 0x8243178579005e 0x244107801505de 0x6c40c08093011e) (w 0x27bc3bb80110652 0x263c02989e5124a 0x23c440786d30dfa 0x1d6c1b688e7146a)) (q (w 0x155452589d701aa 0x172c2ab89790236 0x13ac4fa88e5148e 0x2c37a875705fa) (w 0x23e2008c9431346 0x280c4f783e902ea 0x27e430586050bd2 0x7cc0ff89ad0462))))) (q (q (q (q (w 0x342458106802b 0xbbc14a82b70b52 0x4a45038029002a 0x26dc0d081e90246) (w 0x1fbc40786d3061e 0x2bf44738a3511e2 0x275c06a875b06da 0x25e408d85551496)) (q (w 0x239452385cb0aae 0x1d5c17e84eb13ea 0x250c4d1800b0dea 0x1c4f180030022) (w 0x17a2006c001000a 0x7fc26b89f907d2 0x6417686c703e6 0xdb457e8011001a))) (q (q (w 0x25e408d85550eb6 0x239452385cb0aae 0x250c17e84eb13ea 0x1bd43ab80031346) (w 0x278c00080050016 0x18444fc400d800e 0xf82008c1ff135a 0x159c4fc837d0c4a)) (q (w 0x144c503895f0a92 0x13440f48a5107d2 0x1b1c4db85a909ae 0xbbc47482950d76) (w 0x1fbc36986fd0022 0x2bf44738a3511e2 0x1d6c1b688ed11a2 0x155c4bc811b0aaa)))) (q (q (q (w 0x27d44728a470b96 0x1d5c4a182fd09d6 0x271c4f1800b0dea 0x1bac2a488688023) (w 0x35406689d712be 0xf0c28f897d0186 0x1a8c20685810afa 0x2e8c4738a350da6)) (q (w 0x239452385cb11de 0x1d5c17e84eb13ea 0x5602c86290dea 0x135426b848f0a25) (w 0x444c7801507d2 0x25e408d800d138e 0x291c2e585550aae 0x13ac17e89f511ca))) (q (q (w 0x250c3ab86fd0dea 0xc4d189e30016 0x360008005000e 0x25e4290818f004d) (w 0x40408d85550b8a 0x11f426984cf0012 0x4624784f306d6 0xdbc290874f057d)) (q (w 0x1d7c2c78a071406 0x291c457880313b6 0x25e4402880f031e 0x13a4080811b024a) (w 0x2814371898f00b2 0x179429084a0802b 0x201c50183ff14f6 0x4a44ed832f140e))))))) (q (q (q (q (q (q (w 0x53c4f780591006 0xbe4274898f01aa 0xcec44f40179346 0xa7c3e0850f140e) (w 0xc4c1bf82e90566 0x25e4492895f136e 0x63c0cf81990342 0x27bc5028015002e)) (q (w 0x13a44c780d5029e 0x23ea00ac9a305f2 0x26642f240178626 0x281c4038a0314f6) (w 0x684192812902a2 0x1b1c2448017136e 0x155c4bc811b09ae 0x53c4f780150aaa))) (q (q (w 0x444eb86df01aa 0x268c4c782f900b2 0x26b200ac4e9140a 0x203c19081290806) (w 0x275c488890b01aa 0x191c37c81910eb6 0x1f8c4f7836d13f2 0x13a401682e905d6)) (q (w 0x6e17a81a1062e 0x131c4fc863b1501 0x281c4648a0308ba 0x155427989d7064a) (w 0x1b1436384d709a6 0x6e27481a10036 0x1554279801d0295 0x27e426b84d30df2)))) (q (q (q (w 0x257c0ff86c70332 0x26dc0d488e9002e 0x76274811b0036 0x280c4fc845d098d) (w 0x281c46489ed003f 0x134c27989d71006 0x280a010c6bb0d8e 0xeac0a687cb0c1a)) (q (w 0x27bc1b681f313f2 0xb417482eb0fc6 0x13a400d89b70042 0x25e42ab818f062e) (w 0x193400f401b803a 0xbd44e9401f8c76 0x1f0422e89b70b26 0x1b8446488c11406))) (q (q (w 0x275c06a8803140e 0x6c080801f0322 0x744bc818f0aae 0x28144d18015062e) (w 0xaf44f7401589d2 0x27e445388351676 0x280c22e84c70b26 0x275c4018a071192)) (q (w 0x6e18b801f0322 0x27e437c802b0bd1 0x135c0f981ff0d8e 0x155c4bc811b12ae) (w 0x46c0d4401d8aaa 0x6844bc895f136e 0x7400d818f0332 0x28e200dc4e9062e))))) (q (q (q (q (w 0x280c2aa852308ba 0x1f043e584d7140e 0xc4c00b82b30d8e 0x24944af89b70236) (w 0x67c0cc81a112f2 0x179200ec4e9031e 0x200c2c78a070a42 0x148c2f28a06803f)) (q (w 0x135c24484a30a42 0x15542ab89790236 0x22bc12d8a03003e 0x202c4078a7b03de) (w 0x27bc00e8129100e 0x275c36f80d5029e 0x263c17c80590022 0x28144d180150036))) (q (q (w 0x17a44fc401189d2 0xdfc17681f300d2 0x2f7c4db8afd0626 0xfa41928523180a) (w 0x2ca4251401581aa 0x2b5c53d85210676 0x27bc40385e5004a 0xbe402c814f0252)) (q (w 0x1b7c4e388c9131e 0x6e4d189d701aa 0xc5c1c6895313f1 0x96c344898f0c1a) (w 0x22a44f78b3b11a2 0x1d5c415839f114e 0x50200eca0308ba 0x18644ec401f8c8e)))) (q (q (q (w 0xc5c1c6801e8043 0x263c17c81ec803f 0x257c01089ef003e 0x117400e85210a4a) (w 0x54503801b1406 0x14644eb86df01aa 0x15542ab89790236 0xfa44e384e91346)) (q (w 0x1642058a02802b 0x76274898f0bca 0x7fc13484c505d9 0x21f422e84c713f2) (w 0xc5c46286471406 0x11e200fc6e30eae 0x35450189d70f7a 0x203c59d812904b6))) (q (q (w 0x1be445788a713f2 0x164290814b0b1e 0x7c4c782f9003a 0x761f484e91346) (w 0x26dc30083130321 0x28d419081e90bbe 0x1be43ac89091216 0x38c00483f913f2)) (q (w 0x123c27981d30b8a 0x149c29089d712be 0x281c36c8a3b1006 0xfa427489a3003a) (w 0x1d6415c85bc803b 0xfe44fc86f90c0e 0x12bc07183c30012 0x1b9427981d30b8a)))))) (q (q (q (q (q (w 0x14844eb895f091e 0x7e51d88030a4e 0x1be4303868d0eb1 0x6c27989b48043) (w 0x28641f0401b8dc2 0x280c22e86190b26 0x281c01089f90036 0x744f786dd003e)) (q (w 0x271c27489a3002a 0x1124009401587d2 0x2574004827d08aa 0xa8414f8069008a) (w 0xc4c1bf801705da 0x25e449289b70236 0x6140c7819f0342 0x28144e38011002a))) (q (q (w 0x9f420d898a8023 0x1bec38f84d30012 0x1aec36382a1053e 0xc4c1bf801705da) (w 0x24944af89b70236 0x67c0cc81a112f2 0x4e27e8185031e 0x148c36385c513ad)) (q (w 0x243439980190a42 0x5645f88c3146a 0x228c300824f1405 0xea450380150bbe) (w 0x18040c840178df2 0x5419285df13ae 0x1b7400b89b70df2 0x228c553800e802b)))) (q (q (q (w 0x1a443708a030e3e 0x5c4db8015140e 0x13f424189ef0dba 0x3e1f989f907d2) (w 0x18240e889e90bbd 0x183c4c840158dba 0x18c215401784e2 0x281c5d0826f124a)) (q (w 0x1b8c38c8a030f7a 0x27bc32283d7002e 0xc4c4c789b7002a 0x13f400782f1062e) (w 0x27e437c83e90026 0x85409e400f87e6 0xc4c1b6898f136e 0xbac17782f1062e))) (q (q (w 0xc842f485df03e6 0x247c2aa87591216 0x3c48c80090542 0xfcc1fa89f90df2) (w 0x3e00984fd07d2 0x275c2aa84df1005 0x1b8437284cf140e 0x50c2e240158d72)) (q (w 0x287c48489d7146a 0x2408085550eb2 0xdac07084d3099e 0x3c00a891d05f2) (w 0x5e36c84fd0026 0x137c06a85230759 0x5c244848f13ae 0x135408d8978802f))))) (q (q (q (w 0x104200cc5550aae 0x137c36f80d5013a 0x203c244848f13ae 0x2a144848a7b1222) (w 0x354091401b921e 0x112c49b401d89be 0xf541f18433050e 0x40400e89d70e12)) (q (w 0x38426984cf0012 0x1d64488880f0036 0xbe41b58017140e 0x640098015123a) (w 0x1712004c4fd001e 0x46c48c84570a2a 0x123c0e487ff122e 0x2c426a401789fa))) (q (q (w 0x46c47a80830af2 0x261c492897913de 0x280c138881101fa 0x281c29289b512be) (w 0x137c06a832501fe 0xc4c4db801713ae 0x1ab437c89f9091a 0xbe400c80090d4e)) (q (w 0x3c00a891d131e 0x281400884fd0026 0x278c00189a3001a 0x144a1800b000e) (w 0x10eae 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h43 h53
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u22 := (R u53 (R u21 Z1048 21) 53)
  have u23 := (R u53 (R u21 Z1052 21) 53)
  have u29 := (R u53 (R u21 Z1057 21) 53)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u53 (R u37 Z1876 37) 53)
  have u39 := (R u53 (R u37 Z1880 37) 53)
  have u45 := (R u53 (R u37 Z1885 37) 53)
  have u117 := (R u53 Z2700 53)
  have u54 := (R u53 (R u37 (R u21 Z2710 21) 37) 53)
  have u55 := (R u53 (R u37 (R u21 Z2716 21) 37) 53)
  have u49 := (R u53 (R u37 (R u21 Z2719 21) 37) 53)
  have u61 := (R u53 (R u37 (R u21 Z2720 21) 37) 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R u53 Z4005 53)
  have u81 := (R u53 Z4007 53)
  have u91 := (R u53 (R Z4059 u27 27) 53)
  have u33 := (R u53 Z4091 53)
  have u97 := (R u53 Z4093 53)
  have u107 := (R u53 (R Z4127 u43 43) 53)
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have good : Claims4 f s1011682 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3417,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z972,Z4153,Z972,Z972⟩,Z1822,Z2647⟩,⟨⟨Z287,Z3692,Z287,Z287⟩,Z1218,Z2057,(R Z2854 u117 117)⟩,⟨⟨Z512,Z3878,Z512,Z512⟩,Z1412,(R u107 Z2259 107),Z3074⟩,⟨⟨Z775,Z3980,Z775,Z775⟩,(R u91 Z1586 91),Z2444,Z3265⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3500,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1008,Z1865,Z2663⟩,⟨⟨Z401,Z3757,Z401,Z401⟩,(R u121 (R u91 Z1277 91) 121),Z2139,Z2909⟩,⟨⟨Z587,Z3907,Z587,Z587⟩,Z1435,Z2329,(R Z3103 u123 123)⟩,⟨⟨Z796,Z4043,Z796,Z796⟩,Z1631,Z2469,Z3281⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3564,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1060 85),(R u101 Z1938 101),Z2685⟩,⟨⟨Z455,Z3787,Z455,Z455⟩,Z1326,(R u107 Z2201 107),(R u121 Z2941 121)⟩,⟨⟨Z647,Z3933,Z647,Z647⟩,Z1516,Z2370,Z3187⟩,⟨⟨Z819,Z4103,Z819,Z819⟩,Z1658,(R Z2565 u49 49),Z3303⟩⟩,⟨⟨⟨Z178,Z3616,Z178,Z178⟩,(R u85 Z1159 85),Z2030,Z2794⟩,⟨⟨Z491,Z3855,Z491,Z491⟩,(R u91 Z1378 91),Z2237,(R u121 Z2973 121)⟩,⟨⟨Z723,Z3957,Z723,Z723⟩,Z1543,(R u107 Z2413 107),(R Z3236 u55 55)⟩,⟨⟨Z924,Z4133,Z924,Z924⟩,(R Z1760 u97 97),(R (R Z2616 u49 49) u55 55),Z3325⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3434,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R Z985 u81 81),(R u53 Z4160 53),(R Z985 u81 81),(R Z985 u81 81)⟩,Z1839,Z2651⟩,⟨⟨Z291,Z3703,Z291,Z291⟩,Z1223,Z2064,(R (R Z2880 u54 54) u55 55)⟩,⟨⟨(R u91 Z541 91),Z3882,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u91 Z1422 91),Z2265,Z3078⟩,⟨⟨Z780,Z4023,Z780,Z780⟩,(R u91 Z1591 91),Z2451,Z3269⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3509,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1013,Z1869,Z2667⟩,⟨⟨Z405,Z3761,Z405,Z405⟩,Z1294,Z2143,(R u57 Z2917 57)⟩,⟨⟨Z591,Z3915,Z591,Z591⟩,Z1446,Z2348,(R u121 Z3143 121)⟩,⟨⟨Z806,Z4048,Z806,Z806⟩,Z1636,Z2476,Z3291⟩⟩,⟨⟨⟨Z141,Z3570,Z141,Z141⟩,(R u85 Z1103 85),(R u101 Z1985 101),Z2689⟩,⟨⟨Z463,Z3823,Z463,Z463⟩,Z1335,(R u107 Z2209 107),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R Z670 u69 69),Z3938,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1527,Z2374,Z3199⟩,⟨⟨Z825,Z4110,Z825,Z825⟩,Z1728,Z2577,Z3307⟩⟩,⟨⟨⟨Z184,Z3633,Z184,Z184⟩,(R u85 Z1170 85),Z2043,Z2798⟩,⟨⟨Z497,Z3860,Z497,Z497⟩,(R (R u91 Z1390 91) u123 123),Z2241,(R u121 Z2977 121)⟩,⟨⟨Z743,Z3963,Z743,Z743⟩,Z1550,Z2417,Z3241⟩,⟨⟨Z928,Z4139,Z928,Z928⟩,Z1765,(R (R Z2620 u49 49) u55 55),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3446,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z994,Z4165,Z994,Z994⟩,Z1844,Z2655⟩,⟨⟨Z334,Z3713,Z334,Z334⟩,Z1229,(R u121 Z2096 121),Z2886⟩,⟨⟨(R u91 Z546 91),Z3886,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u91 Z1426 91),Z2269,Z3092⟩,⟨⟨Z786,Z4030,Z786,Z786⟩,(R u91 Z1598 91),Z2459,Z3273⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3515,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1017,(R u101 Z1895 101),Z2677⟩,⟨⟨(R u1 Z417 1),Z3775,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1309,Z2165,(R u57 Z2928 57)⟩,⟨⟨Z607,Z3919,Z607,Z607⟩,(R u85 Z1487 85),Z2358,Z3158⟩,⟨⟨Z811,Z4070,Z811,Z811⟩,Z1646,Z2485,Z3295⟩⟩,⟨⟨⟨Z156,Z3602,Z156,Z156⟩,(R u85 Z1107 85),(R u101 Z1995 101),Z2693⟩,⟨⟨Z473,Z3829,Z473,Z473⟩,Z1339,(R (R u107 Z2219 107) u123 123),(R u57 Z2949 57)⟩,⟨⟨Z698,Z3944,Z698,Z698⟩,Z1533,Z2379,Z3208⟩,⟨⟨Z898,Z4115,Z898,Z898⟩,Z1750,Z2588,Z3311⟩⟩,⟨⟨⟨Z190,Z3651,Z190,Z190⟩,Z1200,Z2048,(R Z2804 u117 117)⟩,⟨⟨Z501,Z3864,Z501,Z501⟩,Z1394,(R u107 Z2251 107),(R u121 Z2981 121)⟩,⟨⟨Z753,Z3970,Z753,Z753⟩,(R (R (R Z1574 u23 23) u27 27) u29 29),Z2424,Z3253⟩,⟨⟨(R Z932 u81 81),Z4144,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1797,Z2630,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3460,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1000,Z1849,Z2659⟩,⟨⟨Z353,Z3750,Z353,Z353⟩,(R u121 (R u91 Z1265 91) 121),Z2117,Z2903⟩,⟨⟨(R u107 Z556 107),Z3900,(R u107 Z556 107),(R u107 Z556 107)⟩,(R u91 Z1430 91),(R u101 Z2311 101),(R Z3099 u123 123)⟩,⟨⟨Z790,Z4038,Z790,Z790⟩,Z1609,Z2465,Z3277⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3548,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1037,(R u101 Z1934 101),Z2681⟩,⟨⟨(R u65 Z437 65),Z3782,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1313,Z2169,(R u121 Z2933 121)⟩,⟨⟨Z617,Z3928,Z617,Z617⟩,Z1496,Z2366,(R (R Z3182 u54 54) u61 61)⟩,⟨⟨Z815,Z4075,Z815,Z815⟩,Z1654,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3299⟩⟩,⟨⟨⟨Z161,Z3612,Z161,Z161⟩,(R u85 Z1111 85),Z2009,Z2790⟩,⟨⟨Z484,Z3833,Z484,Z484⟩,(R u91 Z1370 91),Z2223,(R u57 Z2953 57)⟩,⟨⟨Z710,Z3952,Z710,Z710⟩,Z1539,(R (R (R Z2403 u39 39) u43 43) u45 45),(R (R Z3232 u55 55) u61 61)⟩,⟨⟨Z920,Z4120,Z920,Z920⟩,Z1755,Z2592,Z3319⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u22 22) u38 38),Z3658,(R (R (R Z270 u5 5) u22 22) u38 38),(R (R (R Z270 u5 5) u22 22) u38 38)⟩,Z1213,Z2052,Z2840⟩,⟨⟨Z505,Z3874,Z505,Z505⟩,Z1408,(R u107 Z2255 107),(R u57 Z3010 57)⟩,⟨⟨Z764,(R u53 Z3975 53),Z764,Z764⟩,Z1582,Z2432,(R Z3260 u123 123)⟩,⟨⟨(R u91 Z967 91),(R u53 Z4148 53),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u107 Z1811 107),(R Z2642 u123 123),Z3380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3427,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z979 91),(R u53 Z4154 53),(R u91 Z979 91),(R u91 Z979 91)⟩,Z1828,Z2648⟩,⟨⟨Z288,Z3696,Z288,Z288⟩,Z1219,Z2058,(R Z2855 u117 117)⟩,⟨⟨Z513,Z3879,Z513,Z513⟩,Z1413,Z2260,Z3075⟩,⟨⟨Z776,Z4017,Z776,Z776⟩,Z1587,Z2448,Z3266⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3503,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1010,Z1866,Z2664⟩,⟨⟨Z402,Z3758,Z402,Z402⟩,(R u121 Z1280 121),Z2140,Z2910⟩,⟨⟨Z588,Z3909,Z588,Z588⟩,Z1436,Z2341,(R u121 Z3132 121)⟩,⟨⟨Z797,(R u53 Z4044 53),Z797,Z797⟩,Z1632,Z2470,Z3282⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3566,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1062 85),(R u101 Z1939 101),Z2686⟩,⟨⟨Z459,Z3789,Z459,Z459⟩,Z1329,(R u107 Z2203 107),(R u121 Z2942 121)⟩,⟨⟨Z648,(R u53 Z3934 53),Z648,Z648⟩,Z1519,Z2371,Z3188⟩,⟨⟨Z821,Z4105,Z821,Z821⟩,Z1712,(R (R Z2566 u49 49) u54 54),Z3304⟩⟩,⟨⟨⟨Z180,Z3618,Z180,Z180⟩,(R u85 Z1166 85),Z2031,Z2795⟩,⟨⟨Z492,Z3856,Z492,Z492⟩,(R u91 Z1379 91),Z2238,(R u121 Z2974 121)⟩,⟨⟨Z724,Z3958,Z724,Z724⟩,Z1544,(R u107 Z2414 107),(R (R Z3237 u55 55) u61 61)⟩,⟨⟨Z925,(R u53 Z4135 53),Z925,Z925⟩,(R Z1761 u97 97),(R (R Z2617 u49 49) u55 55),Z3327⟩⟩⟩,⟨⟨⟨⟨Z35,Z3436,Z35,Z35⟩,⟨Z989,Z4162,Z989,Z989⟩,Z1840,Z2652⟩,⟨⟨Z293,Z3708,Z293,Z293⟩,Z1224,(R u57 Z2074 57),(R (R Z2881 u54 54) u55 55)⟩,⟨⟨(R u107 Z542 107),Z3883,(R u107 Z542 107),(R u107 Z542 107)⟩,(R u91 Z1423 91),Z2266,Z3089⟩,⟨⟨Z781,Z4025,Z781,Z781⟩,(R u91 Z1592 91),Z2456,Z3270⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3510,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1014,Z1870,Z2674⟩,⟨⟨Z406,Z3762,Z406,Z406⟩,Z1296,Z2152,(R u57 Z2918 57)⟩,⟨⟨Z592,Z3916,Z592,Z592⟩,(R u85 Z1475 85),(R (R Z2353 u38 38) u45 45),(R u121 Z3144 121)⟩,⟨⟨Z807,Z4049,Z807,Z807⟩,Z1641,Z2482,Z3292⟩⟩,⟨⟨⟨Z149,Z3598,Z149,Z149⟩,(R u85 Z1104 85),(R u101 Z1986 101),Z2690⟩,⟨⟨Z470,Z3826,Z470,Z470⟩,Z1336,(R u107 Z2211 107),Z2946⟩,⟨⟨Z690,Z3939,Z690,Z690⟩,Z1529,Z2375,Z3205⟩,⟨⟨Z826,Z4111,Z826,Z826⟩,Z1732,Z2579,Z3308⟩⟩,⟨⟨⟨Z185,Z3641,Z185,Z185⟩,Z1180,Z2045,Z2799⟩,⟨⟨Z498,Z3861,Z498,Z498⟩,(R (R u91 Z1391 91) u123 123),Z2242,(R u121 Z2978 121)⟩,⟨⟨Z746,Z3964,Z746,Z746⟩,Z1551,Z2418,Z3245⟩,⟨⟨Z929,Z4140,Z929,Z929⟩,Z1775,Z2623,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3447,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z995,Z4166,Z995,Z995⟩,Z1846,Z2656⟩,⟨⟨Z335,Z3715,Z335,Z335⟩,Z1230,(R u121 (R u107 Z2102 107) 121),Z2889⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z3895,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,(R u91 Z1427 91),Z2275,Z3094⟩,⟨⟨Z787,Z4032,Z787,Z787⟩,Z1603,Z2460,Z3274⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3545,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1020,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2678⟩,⟨⟨(R u1 Z420 1),Z3776,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1310,Z2166,(R (R u57 (R Z2929 u49 49) 57) u61 61)⟩,⟨⟨Z614,Z3922,Z614,Z614⟩,(R u85 Z1488 85),Z2361,(R (R Z3179 u54 54) u61 61)⟩,⟨⟨Z812,Z4071,Z812,Z812⟩,Z1647,Z2486,Z3296⟩⟩,⟨⟨⟨Z158,Z3603,Z158,Z158⟩,(R u85 Z1108 85),(R u101 Z1996 101),Z2695⟩,⟨⟨Z474,Z3830,Z474,Z474⟩,Z1340,(R (R u107 Z2220 107) u123 123),(R u57 Z2950 57)⟩,⟨⟨Z699,Z3946,Z699,Z699⟩,Z1536,Z2380,Z3209⟩,⟨⟨Z899,Z4116,Z899,Z899⟩,Z1752,Z2589,Z3314⟩⟩,⟨⟨⟨Z191,Z3653,Z191,Z191⟩,Z1201,Z2049,Z2837⟩,⟨⟨Z502,Z3866,Z502,Z502⟩,Z1405,(R u107 Z2252 107),(R u121 Z2982 121)⟩,⟨⟨Z758,Z3972,Z758,Z758⟩,(R (R (R Z1575 u23 23) u27 27) u29 29),(R u107 Z2425 107),Z3257⟩,⟨⟨Z936,Z4145,Z936,Z936⟩,(R u107 Z1799 107),Z2636,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3467,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1001,Z1850,Z2660⟩,⟨⟨Z375,Z3752,Z375,Z375⟩,(R u121 Z1268 121),Z2122,Z2906⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z3901,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,Z1431,(R u101 Z2316 101),(R Z3100 u123 123)⟩,⟨⟨Z793,Z4039,Z793,Z793⟩,Z1615,Z2466,Z3278⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3553,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1039,(R u101 Z1935 101),Z2682⟩,⟨⟨(R u65 Z440 65),Z3783,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1314,(R u107 Z2197 107),(R u121 Z2934 121)⟩,⟨⟨(R (R (R Z643 u5 5) u29 29) u45 45),Z3929,(R (R (R Z643 u5 5) u29 29) u45 45),(R (R (R Z643 u5 5) u29 29) u45 45)⟩,Z1500,Z2367,(R (R Z3183 u54 54) u61 61)⟩,⟨⟨Z816,Z4076,Z816,Z816⟩,Z1655,Z2541,Z3300⟩⟩,⟨⟨⟨Z172,Z3613,Z172,Z172⟩,Z1128,Z2011,Z2791⟩,⟨⟨Z486,Z3835,Z486,Z486⟩,(R u91 Z1372 91),Z2234,(R u57 Z2954 57)⟩,⟨⟨Z720,Z3953,Z720,Z720⟩,Z1540,(R (R (R Z2404 u39 39) u43 43) u45 45),(R (R Z3233 u55 55) u61 61)⟩,⟨⟨Z921,Z4121,Z921,Z921⟩,Z1756,Z2593,Z3321⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3660,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,Z1215,Z2054,Z2841⟩,⟨⟨Z507,Z3875,Z507,Z507⟩,Z1409,(R u107 Z2256 107),(R (R Z3024 u27 27) u43 43)⟩,⟨⟨Z766,Z3977,Z766,Z766⟩,Z1583,Z2435,(R Z3262 u123 123)⟩,⟨⟨Z969,Z4150,Z969,Z969⟩,(R Z1814 u97 97),(R Z2644 u123 123),Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3432,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z980 91),(R u53 Z4156 53),(R u91 Z980 91),(R u91 Z980 91)⟩,Z1830,Z2649⟩,⟨⟨Z289,Z3697,Z289,Z289⟩,Z1221,Z2059,(R Z2856 u117 117)⟩,⟨⟨Z517,Z3880,Z517,Z517⟩,Z1414,Z2261,Z3076⟩,⟨⟨Z777,Z4019,Z777,Z777⟩,Z1588,Z2449,Z3267⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3505,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1011,Z1867,Z2665⟩,⟨⟨Z403,Z3759,Z403,Z403⟩,Z1288,Z2141,Z2911⟩,⟨⟨Z589,(R u53 Z3912 53),Z589,Z589⟩,Z1438,Z2342,(R u121 Z3137 121)⟩,⟨⟨Z804,Z4046,Z804,Z804⟩,Z1634,Z2471,Z3283⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3568,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1066 85),(R u101 Z1941 101),Z2687⟩,⟨⟨Z460,Z3791,Z460,Z460⟩,Z1331,(R u107 Z2205 107),(R u121 Z2943 121)⟩,⟨⟨Z651,Z3936,Z651,Z651⟩,(R (R Z1521 u22 22) u29 29),Z2372,Z3193⟩,⟨⟨Z822,Z4106,Z822,Z822⟩,Z1726,(R Z2567 u54 54),Z3305⟩⟩,⟨⟨⟨Z182,Z3619,Z182,Z182⟩,(R u85 Z1167 85),(R (R Z2034 u38 38) u39 39),Z2796⟩,⟨⟨Z495,Z3858,Z495,Z495⟩,(R u91 Z1384 91),Z2239,(R u121 Z2975 121)⟩,⟨⟨Z731,Z3959,Z731,Z731⟩,Z1545,(R u107 Z2415 107),Z3239⟩,⟨⟨Z926,Z4137,Z926,Z926⟩,(R Z1762 u97 97),(R Z2618 u49 49),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3437,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z990,Z4163,Z990,Z990⟩,Z1842,Z2653⟩,⟨⟨(R (R (R Z323 u5 5) u23 23) u39 39),Z3710,(R (R (R Z323 u5 5) u23 23) u39 39),(R (R (R Z323 u5 5) u23 23) u39 39)⟩,Z1226,(R (R (R Z2086 u33 33) u43 43) u45 45),(R Z2884 u55 55)⟩,⟨⟨(R u91 Z544 91),Z3884,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u91 Z1424 91),Z2267,Z3090⟩,⟨⟨Z783,Z4026,Z783,Z783⟩,(R u91 Z1596 91),Z2457,Z3271⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3512,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1015,(R u101 Z1889 101),Z2675⟩,⟨⟨(R u1 Z408 1),Z3763,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1299,Z2154,(R u57 Z2921 57)⟩,⟨⟨Z596,Z3917,Z596,Z596⟩,(R u85 Z1482 85),(R (R Z2354 u38 38) u45 45),(R u121 Z3150 121)⟩,⟨⟨Z809,Z4067,Z809,Z809⟩,Z1642,Z2483,Z3293⟩⟩,⟨⟨⟨Z150,Z3599,Z150,Z150⟩,(R u85 Z1105 85),(R u101 Z1987 101),Z2691⟩,⟨⟨Z471,Z3827,Z471,Z471⟩,Z1337,(R u107 Z2214 107),(R u57 Z2947 57)⟩,⟨⟨Z693,Z3940,Z693,Z693⟩,Z1530,Z2377,Z3206⟩,⟨⟨Z883,Z4112,Z883,Z883⟩,(R (R Z1734 u33 33) u38 38),Z2580,Z3309⟩⟩,⟨⟨⟨Z186,Z3644,Z186,Z186⟩,Z1182,Z2046,(R Z2802 u117 117)⟩,⟨⟨Z499,Z3862,Z499,Z499⟩,(R (R u91 Z1392 91) u123 123),Z2243,(R u121 Z2979 121)⟩,⟨⟨Z749,Z3966,Z749,Z749⟩,Z1553,(R u107 Z2420 107),Z3246⟩,⟨⟨(R Z930 u81 81),Z4141,(R Z930 u81 81),(R Z930 u81 81)⟩,(R (R (R Z1787 u33 33) u39 39) u43 43),Z2626,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3456,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z996,Z4167,Z996,Z996⟩,Z1847,Z2657⟩,⟨⟨(R Z349 u69 69),Z3743,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1235,(R u121 (R u107 Z2106 107) 121),Z2896⟩,⟨⟨(R u107 Z551 107),Z3896,(R u107 Z551 107),(R u107 Z551 107)⟩,(R u91 Z1428 91),(R u101 Z2304 101),Z3096⟩,⟨⟨Z788,Z4033,Z788,Z788⟩,Z1606,Z2461,Z3275⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3546,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1023,(R u101 Z1932 101),Z2679⟩,⟨⟨(R u1 Z421 1),Z3778,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1311,Z2167,(R u121 Z2931 121)⟩,⟨⟨Z615,Z3923,Z615,Z615⟩,(R u85 Z1490 85),Z2362,(R (R Z3180 u54 54) u61 61)⟩,⟨⟨Z813,Z4072,Z813,Z813⟩,Z1650,Z2487,Z3297⟩⟩,⟨⟨⟨Z159,Z3606,Z159,Z159⟩,(R u85 Z1109 85),(R u101 Z1997 101),Z2696⟩,⟨⟨Z475,Z3831,Z475,Z475⟩,(R u91 Z1368 91),(R (R u107 Z2221 107) u123 123),(R u57 Z2951 57)⟩,⟨⟨Z704,Z3949,Z704,Z704⟩,Z1537,Z2382,Z3210⟩,⟨⟨Z903,Z4117,Z903,Z903⟩,Z1753,Z2590,Z3317⟩⟩,⟨⟨⟨Z192,Z3654,Z192,Z192⟩,Z1202,Z2050,Z2838⟩,⟨⟨Z503,Z3868,Z503,Z503⟩,Z1406,(R u107 Z2253 107),(R u57 Z3000 57)⟩,⟨⟨Z760,Z3973,Z760,Z760⟩,(R (R (R Z1579 u23 23) u27 27) u29 29),(R u107 Z2426 107),(R Z3258 u123 123)⟩,⟨⟨(R (R (R Z957 u17 17) u23 23) u27 27),Z4146,(R (R (R Z957 u17 17) u23 23) u27 27),(R (R (R Z957 u17 17) u23 23) u27 27)⟩,(R u107 Z1800 107),Z2639,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3491,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1006,Z1853,Z2661⟩,⟨⟨Z389,Z3755,Z389,Z389⟩,(R u121 Z1271 121),Z2135,Z2907⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z3903,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,Z1433,(R u101 Z2322 101),(R Z3101 u123 123)⟩,⟨⟨Z794,Z4041,Z794,Z794⟩,Z1629,Z2467,Z3279⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3555,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1040,(R u101 Z1936 101),Z2683⟩,⟨⟨(R u65 Z441 65),Z3784,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1315,(R u107 Z2198 107),(R u121 Z2939 121)⟩,⟨⟨(R (R (R Z644 u5 5) u29 29) u45 45),Z3931,(R (R (R Z644 u5 5) u29 29) u45 45),(R (R (R Z644 u5 5) u29 29) u45 45)⟩,Z1512,Z2368,(R Z3184 u54 54)⟩,⟨⟨Z817,Z4077,Z817,Z817⟩,Z1656,(R (R Z2562 u49 49) u54 54),Z3301⟩⟩,⟨⟨⟨Z174,Z3614,Z174,Z174⟩,(R u85 Z1156 85),Z2028,Z2792⟩,⟨⟨Z488,Z3853,Z488,Z488⟩,(R u91 Z1373 91),Z2235,(R u57 Z2955 57)⟩,⟨⟨Z721,Z3954,Z721,Z721⟩,Z1541,(R (R (R Z2408 u39 39) u43 43) u45 45),(R Z3234 u61 61)⟩,⟨⟨Z922,Z4122,Z922,Z922⟩,Z1757,Z2594,Z3322⟩⟩,⟨⟨⟨Z284,Z3690,Z284,Z284⟩,Z1216,Z2055,Z2842⟩,⟨⟨Z510,Z3876,Z510,Z510⟩,Z1410,(R u107 Z2257 107),Z3052⟩,⟨⟨Z772,Z3978,Z772,Z772⟩,(R u91 Z1584 91),Z2437,(R Z3263 u123 123)⟩,⟨⟨(R u91 Z970 91),Z4151,(R u91 Z970 91),(R u91 Z970 91)⟩,Z1818,(R Z2645 u123 123),Z3399⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3433,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z982 91),(R u53 Z4158 53),(R u91 Z982 91),(R u91 Z982 91)⟩,Z1831,Z2650⟩,⟨⟨Z290,Z3699,Z290,Z290⟩,Z1222,Z2062,Z2859⟩,⟨⟨(R (R Z538 u27 27) u43 43),Z3881,(R (R Z538 u27 27) u43 43),(R (R Z538 u27 27) u43 43)⟩,(R u91 Z1421 91),Z2263,Z3077⟩,⟨⟨Z778,Z4022,Z778,Z778⟩,Z1589,Z2450,Z3268⟩⟩,⟨⟨⟨Z87,Z3506,Z87,Z87⟩,Z1012,Z1868,Z2666⟩,⟨⟨Z404,Z3760,Z404,Z404⟩,Z1293,Z2142,(R u57 Z2914 57)⟩,⟨⟨Z590,Z3914,Z590,Z590⟩,Z1439,Z2345,(R u121 Z3138 121)⟩,⟨⟨Z805,Z4047,Z805,Z805⟩,Z1635,Z2474,Z3284⟩⟩,⟨⟨⟨Z139,Z3569,Z139,Z139⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1957,Z2688⟩,⟨⟨Z462,Z3792,Z462,Z462⟩,Z1333,(R u107 Z2207 107),(R u121 Z2944 121)⟩,⟨⟨(R Z669 u69 69),Z3937,(R Z669 u69 69),(R Z669 u69 69)⟩,(R (R Z1525 u22 22) u29 29),Z2373,Z3198⟩,⟨⟨Z823,(R u53 Z4108 53),Z823,Z823⟩,Z1727,Z2571,Z3306⟩⟩,⟨⟨⟨Z183,Z3620,Z183,Z183⟩,(R u85 Z1168 85),Z2042,Z2797⟩,⟨⟨Z496,Z3859,Z496,Z496⟩,(R (R u91 Z1389 91) u123 123),Z2240,(R u121 Z2976 121)⟩,⟨⟨Z734,Z3960,Z734,Z734⟩,Z1546,Z2416,Z3240⟩,⟨⟨Z927,Z4138,Z927,Z927⟩,(R Z1763 u97 97),(R Z2619 u55 55),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3439,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z991,Z4164,Z991,Z991⟩,Z1843,Z2654⟩,⟨⟨Z331,Z3712,Z331,Z331⟩,Z1228,(R u121 (R u107 Z2093 107) 121),(R Z2885 u54 54)⟩,⟨⟨(R u107 Z545 107),Z3885,(R u107 Z545 107),(R u107 Z545 107)⟩,(R u91 Z1425 91),Z2268,Z3091⟩,⟨⟨Z784,(R u53 Z4028 53),Z784,Z784⟩,(R u91 Z1597 91),Z2458,Z3272⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3514,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1016,(R u101 Z1891 101),Z2676⟩,⟨⟨(R u1 Z411 1),Z3764,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1305,Z2164,(R u57 Z2922 57)⟩,⟨⟨Z602,Z3918,Z602,Z602⟩,(R u85 Z1484 85),Z2356,(R Z3155 u117 117)⟩,⟨⟨Z810,Z4068,Z810,Z810⟩,Z1644,Z2484,Z3294⟩⟩,⟨⟨⟨Z155,Z3601,Z155,Z155⟩,(R u85 Z1106 85),(R u101 Z1988 101),Z2692⟩,⟨⟨Z472,Z3828,Z472,Z472⟩,Z1338,(R (R u107 Z2217 107) u123 123),(R u57 Z2948 57)⟩,⟨⟨Z697,Z3943,Z697,Z697⟩,Z1532,Z2378,Z3207⟩,⟨⟨Z897,Z4113,Z897,Z897⟩,Z1749,Z2586,Z3310⟩⟩,⟨⟨⟨Z187,Z3645,Z187,Z187⟩,Z1199,Z2047,(R Z2803 u117 117)⟩,⟨⟨Z500,Z3863,Z500,Z500⟩,(R (R u91 Z1393 91) u123 123),(R u107 Z2250 107),(R u121 Z2980 121)⟩,⟨⟨Z750,Z3969,Z750,Z750⟩,Z1563,(R u107 Z2421 107),Z3247⟩,⟨⟨(R Z931 u81 81),(R u53 Z4142 53),(R Z931 u81 81),(R Z931 u81 81)⟩,(R u107 Z1796 107),Z2627,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3458,(R u65 Z64 65),(R u65 Z64 65)⟩,Z999,Z1848,Z2658⟩,⟨⟨(R Z352 u69 69),Z3747,(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R (R Z1256 u17 17) u27 27) u29 29),(R u121 Z2109 121),Z2900⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z3897,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,(R u91 Z1429 91),(R u101 Z2310 101),Z3097⟩,⟨⟨Z789,Z4035,Z789,Z789⟩,Z1608,Z2462,Z3276⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3547,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1036,(R u101 Z1933 101),Z2680⟩,⟨⟨(R u65 Z434 65),Z3780,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1312,Z2168,(R u121 Z2932 121)⟩,⟨⟨Z616,Z3925,Z616,Z616⟩,(R u85 Z1493 85),Z2365,(R Z3181 u61 61)⟩,⟨⟨Z814,(R u53 Z4073 53),Z814,Z814⟩,Z1653,(R u121 Z2516 121),Z3298⟩⟩,⟨⟨⟨Z160,Z3609,Z160,Z160⟩,(R u85 Z1110 85),(R u101 Z1998 101),Z2699⟩,⟨⟨Z478,Z3832,Z478,Z478⟩,(R u91 Z1369 91),(R (R u107 Z2222 107) u123 123),(R u57 Z2952 57)⟩,⟨⟨Z706,Z3950,Z706,Z706⟩,Z1538,Z2392,Z3211⟩,⟨⟨(R (R Z904 u17 17) u22 22),(R u53 Z4118 53),(R (R Z904 u17 17) u22 22),(R (R Z904 u17 17) u22 22)⟩,Z1754,Z2591,Z3318⟩⟩,⟨⟨⟨Z247,Z3656,Z247,Z247⟩,(R (R Z1206 u22 22) u23 23),Z2051,Z2839⟩,⟨⟨Z504,Z3873,Z504,Z504⟩,Z1407,(R u107 Z2254 107),(R u57 Z3001 57)⟩,⟨⟨Z763,Z3974,Z763,Z763⟩,(R u91 Z1580 91),(R u107 Z2427 107),(R Z3259 u123 123)⟩,⟨⟨(R (R (R Z962 u17 17) u23 23) u27 27),Z4147,(R (R (R Z962 u17 17) u23 23) u27 27),(R (R (R Z962 u17 17) u23 23) u27 27)⟩,(R u107 Z1808 107),(R Z2641 u123 123),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3495,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1007,Z1854,Z2662⟩,⟨⟨Z400,Z3756,Z400,Z400⟩,(R u121 (R u91 Z1274 91) 121),Z2138,Z2908⟩,⟨⟨Z565,Z3906,Z565,Z565⟩,Z1434,Z2325,(R Z3102 u123 123)⟩,⟨⟨Z795,Z4042,Z795,Z795⟩,Z1630,Z2468,Z3280⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3560,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1041,(R u101 Z1937 101),Z2684⟩,⟨⟨(R u65 Z447 65),Z3786,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1325,(R u107 Z2200 107),(R u121 Z2940 121)⟩,⟨⟨Z645,Z3932,Z645,Z645⟩,Z1513,Z2369,Z3186⟩,⟨⟨Z818,Z4078,Z818,Z818⟩,Z1657,(R (R Z2563 u49 49) u54 54),Z3302⟩⟩,⟨⟨⟨Z176,Z3615,Z176,Z176⟩,(R u85 Z1157 85),Z2029,Z2793⟩,⟨⟨Z489,Z3854,Z489,Z489⟩,(R u91 Z1375 91),Z2236,(R u57 Z2956 57)⟩,⟨⟨Z722,(R u53 Z3955 53),Z722,Z722⟩,Z1542,(R u107 Z2409 107),(R (R Z3235 u55 55) u61 61)⟩,⟨⟨Z923,Z4123,Z923,Z923⟩,Z1758,(R (R Z2615 u49 49) u55 55),Z3323⟩⟩,⟨⟨⟨Z285,Z3691,Z285,Z285⟩,Z1217,Z2056,Z2850⟩,⟨⟨Z511,Z3877,Z511,Z511⟩,Z1411,(R u107 Z2258 107),Z3073⟩,⟨⟨Z773,Z3979,Z773,Z773⟩,(R u91 Z1585 91),Z2439,Z3264⟩,⟨⟨(R u91 Z971 91),Z4152,(R u91 Z971 91),(R u91 Z971 91)⟩,Z1819,(R Z2646 u123 123),Z3412⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
