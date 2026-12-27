import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2611505 : Store4 := (node (node (node (node (node (lf 57349) (lf 15906218125) (lf 9076798001593970114710) (lf 3342661)) (node (lf 17043571204103) (lf 1573044) (lf 123709890961569) (lf 9664004112)) (node (lf 118209782210711) (lf 811075) (lf 1859795) (lf 1335403)) (node (lf 123708011454623) (lf 7449747535) (lf 3326211) (lf 15033172035))) (node (node (lf 4630814725) (lf 16040452239) (lf 51133398294557) (lf 3391829)) (node (lf 82209907429036952849055752) (lf 103916399665309) (lf 13208400238163494748198) (lf 10469310492)) (node (lf 120407194837147) (lf 1630279) (lf 16443416757) (lf 15033172008)) (node (lf 29139809902597) (lf 53331750363153) (lf 3473689) (lf 1925192))) (node (node (lf 11208302727) (lf 1466419) (lf 123709890928797) (lf 3514795)) (node (lf 3557007381) (lf 69823350956063) (lf 15906480301) (lf 98966650126366)) (node (lf 8117414157133615939724) (lf 1477224663142137864) (lf 16980598971) (lf 138550545711156)) (node (lf 100617059360903) (lf 14295916691) (lf 3522857) (lf 14362280022))) (node (node (lf 1155085) (lf 11363716796102272647188) (lf 69825364418591) (lf 3375481)) (node (lf 3691175955) (lf 860289795624386718) (lf 811091) (lf 12080021539)) (node (lf 2214846481) (lf 1679437) (lf 8523849825) (lf 13087801408)) (node (lf 1925295) (lf 9002984002601856041108) (lf 3359031) (lf 16912449643)))) (node (node (node (lf 1106053) (lf 4228259887) (lf 15034163412) (lf 3408201)) (node (lf 9961593105864873598982) (lf 9224227824150620029082) (lf 1013431976714698912) (lf 13087408144)) (node (lf 2214780949) (lf 1859779) (lf 2007157) (lf 16912449571)) (node (lf 123708011454609) (lf 14966989007) (lf 3547567) (lf 1925187))) (node (node (lf 11074117765) (lf 26941189333009) (lf 68725718556749) (lf 3359063)) (node (lf 7674638256168252850312) (lf 106115557138589) (lf 876643) (lf 13087506460)) (node (lf 981886983952621714) (lf 47833655336967) (lf 8121147479) (lf 16912449576)) (node (lf 11611185285) (lf 14027448465) (lf 3359007) (lf 117661971955796))) (node (node (lf 13355901063) (lf 3959873587) (lf 139103053717709) (lf 3359079)) (node (lf 5704687637) (lf 69823216672799) (lf 69826438291535) (lf 10603790366)) (node (lf 52229017165847) (lf 876635) (lf 114852565098911132447113276) (lf 13087719478)) (node (lf 1333091880732508168) (lf 51132995510293) (lf 3260715) (lf 15033262176))) (node (node (lf 9887797121271134789636) (lf 9002857884217955877012) (lf 123710025195679) (lf 3506553)) (node (lf 5838725143) (lf 11806208975238779502624) (lf 2023669) (lf 12885426211)) (node (lf 4362346525) (lf 7315497029) (lf 8523620417) (lf 123158187999296)) (node (lf 3288703013) (lf 52232641372183) (lf 3522871) (lf 16912449656)))) (node (node (node (lf 1204359) (lf 7449600047) (lf 8255168603) (lf 3162443)) (node (lf 113810124972175) (lf 33538661785629) (lf 13060772241828601151522) (lf 123154966773776)) (node (lf 153933104447496) (lf 46734412128261) (lf 8389566549) (lf 12080021544)) (node (lf 417827) (lf 13893165199) (lf 3178765) (lf 16912449603))) (node (node (lf 13221798021) (lf 11215908654132681342992) (lf 123709890978005) (lf 3178845)) (node (lf 10403094675) (lf 139101174472861) (lf 1925347) (lf 123155772080156)) (node (lf 85837127663781805736230924) (lf 98531217785703672605851654) (lf 8523800631) (lf 13087703092)) (node (lf 30239724216359) (lf 1728595) (lf 3260709) (lf 15772319828))) (node (node (lf 40134925950983) (lf 12550840499) (lf 53332690034775) (lf 3539303)) (node (lf 99516339626117) (lf 96114251522628260181950494) (lf 131407344681134) (lf 10604036126)) (node (lf 105014032031887) (lf 1794253) (lf 1139548161054703804) (lf 123157516910646)) (node (lf 876589) (lf 12544308434414017740820) (lf 3178801) (lf 15033417824))) (node (node (lf 95118293082253) (lf 11437512784544503578646) (lf 122610245099679) (lf 3391869)) (node (lf 47832447049751) (lf 12953559217) (lf 2007219) (lf 589859)) (node (lf 6509830161) (lf 15906480325) (lf 1729450434685042752) (lf 12885884992)) (node (lf 7315234853) (lf 12618104419007622332438) (lf 3277119) (lf 7315234853)))) (node (node (node (lf 1597587) (lf 12819226791) (lf 9224371956933029675162) (lf 3342667)) (node (lf 1187857) (lf 95509714830349899919622172) (lf 15906414757) (lf 138548129792016)) (node (lf 32437673631771) (lf 117111747289221) (lf 16980549845) (lf 1597480)) (node (lf 1466531) (lf 53331750412361) (lf 3277079) (lf 14227767368))) (node (node (lf 4764917767) (lf 106114751766673) (lf 121510733455517) (lf 3244383)) (node (lf 1946329107) (lf 139100905906333) (lf 1941709) (lf 138548935098396)) (node (lf 121506572181645) (lf 40136939708425) (lf 16577650871) (lf 123157382692916)) (node (lf 56628540153895) (lf 6107619411) (lf 3375401) (lf 123159664394326))) (node (node (lf 4899086345) (lf 1482805) (lf 69825498701855) (lf 3342703)) (node (lf 954848892909928580) (lf 106115691372703) (lf 958515) (lf 138549069316126)) (node (lf 8191210140627843072142) (lf 1925327) (lf 8523604031) (lf 12214796342)) (node (lf 1433773) (lf 121510330671253) (lf 3375413) (lf 16912449638))) (node (node (lf 112711552966797) (lf 9076653868811560468630) (lf 6510338081) (lf 3408255)) (node (lf 118208171532435) (lf 1597507) (lf 2023603) (lf 14362632278)) (node (lf 106113677910173) (lf 8707854109071898083468) (lf 3227907) (lf 1597512)) (node (lf 12684992677) (lf 8191327264458147414166) (lf 3547567) (lf 12684992677))))) (node (node (node (node (lf 548869) (lf 8707709976289488437388) (lf 123709622509781) (lf 3211591)) (node (lf 25840603766799) (lf 1531963) (lf 1013431976714764496) (lf 98965710602256)) (node (lf 118209782145159) (lf 1614019) (lf 1859763) (lf 1925283)) (node (lf 106113677893777) (lf 6375989319) (lf 3350935) (lf 15033983072))) (node (node (lf 9463472261) (lf 8781505959783715618958) (lf 53332555767885) (lf 3473749)) (node (lf 6493974569610265067656) (lf 139100906021045) (lf 1925227) (lf 98966515908636)) (node (lf 120409073885339) (lf 47834058006599) (lf 2023543) (lf 876584)) (node (lf 10773096719422698307588) (lf 12396644407632502292496) (lf 3490073) (lf 983112))) (node (node (lf 10134610055) (lf 3691421747) (lf 139103322218701) (lf 3539297)) (node (lf 5704491029) (lf 69823216705591) (lf 16980484301) (lf 100066161770526)) (node (lf 8117414157133615890572) (lf 647245) (lf 16846119099) (lf 12080627764)) (node (lf 95668720124038) (lf 14698602707) (lf 3162411) (lf 138552827412566))) (node (node (lf 15944059559941) (lf 11363716799950764670996) (lf 69825364353055) (lf 3408249)) (node (lf 5838659603) (lf 1581121) (lf 811059) (lf 12080930868)) (node (lf 4362346527) (lf 5436448837) (lf 8523849793) (lf 12885491776)) (node (lf 1532067) (lf 9003002017000365523092) (lf 3408183) (lf 16913358972)))) (node (node (node (lf 1204357) (lf 7449485359) (lf 6376104027) (lf 3457353)) (node (lf 87420906365063) (lf 1548349) (lf 1013431976446263456) (lf 9664266256)) (node (lf 1543675913) (lf 1613893) (lf 8389599349) (lf 16912769148)) (node (lf 864779649745649808) (lf 14027448463) (lf 3358983) (lf 1597547))) (node (node (lf 13221601413) (lf 35737416605737) (lf 51132995575837) (lf 3473751)) (node (lf 7674638256168252833928) (lf 139101174472885) (lf 1007723) (lf 10469572636)) (node (lf 51129505521685) (lf 56629748359175) (lf 8121147447) (lf 1032232)) (node (lf 12148056197) (lf 15101206733) (lf 3211553) (lf 123159530176596))) (node (node (lf 1122313) (lf 3691405331) (lf 139103053717661) (lf 3408231)) (node (lf 46732801187861) (lf 69823216607263) (lf 69826438291503) (lf 116558836432926)) (node (lf 52231030448159) (lf 12175328519692063703106) (lf 139105067180253) (lf 12214403126)) (node (lf 1333091880732491784) (lf 12544308438262509879364) (lf 3309867) (lf 15772418144))) (node (node (lf 86321394720901) (lf 1499191) (lf 123710025162959) (lf 3539321)) (node (lf 3691175943) (lf 12953575613) (lf 2056437) (lf 12886237248)) (node (lf 6509830173) (lf 14832771277) (lf 8389599329) (lf 12885737536)) (node (lf 4094042157) (lf 12618104422856248672326) (lf 3178813) (lf 1032312)))) (node (node (node (lf 1335431) (lf 91277957943850287122137102) (lf 14967087323) (lf 3195211)) (node (lf 113811198713999) (lf 68723570810925) (lf 1941701) (lf 9664552976)) (node (lf 153933775552520) (lf 11953832472922519257092) (lf 8389566517) (lf 12214255656)) (node (lf 811043) (lf 16040845519) (lf 3211535) (lf 16913031292))) (node (node (lf 1105927) (lf 106114751783057) (lf 139103322218715) (lf 3293533)) (node (lf 10403111059) (lf 103915996946589) (lf 2056427) (lf 10469818396)) (node (lf 86322065875085) (lf 118211393151111) (lf 7986798679) (lf 12080185396)) (node (lf 25841275035655) (lf 5839167571) (lf 3309861) (lf 14228062292))) (node (node (lf 2751537157) (lf 12148170899) (lf 53332690001999) (lf 3178861)) (node (lf 117108525670533) (lf 106115691405495) (lf 130857723101360) (lf 10604077086)) (node (lf 8191075032088930599054) (lf 1925325) (lf 1139548161054572732) (lf 12214648886)) (node (lf 876591) (lf 12544308438262509764628) (lf 3244337) (lf 876646))) (node (node (lf 112710479126669) (lf 11437512780695877238806) (lf 122609976598687) (lf 3416479)) (node (lf 47832446984199) (lf 106115557105825) (lf 2056439) (lf 1335368)) (node (lf 6510092321) (lf 13758931085) (lf 3162371) (lf 138551351017536)) (node (lf 11879686309) (lf 12618104422856248573974) (lf 3350935) (lf 11879686309)))) (node (node (node (lf 873787397950718084) (lf 11745419407) (lf 1810525) (lf 3178833)) (node (lf 44533509529617) (lf 106115557187765) (lf 1099008066618687652) (lf 9664708624)) (node (lf 50029859676187) (lf 13758931077) (lf 16980549813) (lf 589864)) (node (lf 1859747) (lf 44535523123217) (lf 3375385) (lf 14362001480))) (node (node (lf 4765048839) (lf 12953460909) (lf 139103053766813) (lf 3318163)) (node (lf 3556941843) (lf 9298010295745849426076) (lf 1941677) (lf 10470015004)) (node (lf 6936696433977169445004) (lf 1477224663142154308) (lf 206716307161204) (lf 12080472116)) (node (lf 56627600613383) (lf 5839151123) (lf 3408169) (lf 14362132566))) (node (node (lf 40134926016521) (lf 11363464594523139899412) (lf 69825364451415) (lf 3482023)) (node (lf 954862087049461892) (lf 106115691307167) (lf 974931) (lf 10604232734)) (node (lf 1318945) (lf 1794243) (lf 69826438225983) (lf 138550679928886)) (node (lf 1532077) (lf 9003002018649834406084) (lf 3391797) (lf 1032294))) (node (node (lf 774704907479523460) (lf 12953510069) (lf 6510321697) (lf 3309953)) (node (lf 118209782145171) (lf 565315) (lf 2056419) (lf 15033172003)) (node (lf 123705863954589) (lf 1695823) (lf 3252619) (lf 14227767363)) (node (lf 11611185293) (lf 9076798002144061571222) (lf 3178821) (lf 11611185293))))) (node (node (node (node (lf 155655) (lf 1433647) (lf 14564376788) (lf 3342663)) (node (lf 43432789811215) (lf 4228358203) (lf 8302034753247350751392) (lf 100065222246416)) (node (lf 819742003734659206) (lf 1630403) (lf 1728691) (lf 983075)) (node (lf 123705863938193) (lf 7449862223) (lf 3482023) (lf 835651))) (node (node (lf 10000343173) (lf 1450033) (lf 68725987057749) (lf 3490133)) (node (lf 7674566190327676371080) (lf 139100906021021) (lf 893035) (lf 100066027552796)) (node (lf 981871590655615122) (lf 56630151028807) (lf 8523817079) (lf 1925160)) (node (lf 10773132750418740527108) (lf 15101206735) (lf 3522841) (lf 16912449608))) (node (node (lf 11208351879) (lf 3959857203) (lf 123709890863261) (lf 3309923)) (node (lf 3556941829) (lf 34638307647519) (lf 16980484269) (lf 105563719991326)) (node (lf 1302559) (lf 745549) (lf 2072701) (lf 105565330604086)) (node (lf 1333091880732508196) (lf 14430134419) (lf 3195179) (lf 14362329174))) (node (node (lf 42333143965709) (lf 12148056213) (lf 105785658228184424664121374) (lf 3449251)) (node (lf 2080563207) (lf 4362575921) (lf 679987) (lf 12214255651)) (node (lf 6509830175) (lf 6241787981) (lf 8523817057) (lf 116561118134336)) (node (lf 1053944579064430754) (lf 9003002018649834291348) (lf 3473719) (lf 1032299)))) (node (node (node (lf 1335429) (lf 4228243495) (lf 8255152219) (lf 3490121)) (node (lf 96216999387271) (lf 33539064504349) (lf 1013430876934635680) (lf 116557896908816)) (node (lf 1261025489326342152) (lf 46734412161093) (lf 8121131093) (lf 1032227)) (node (lf 303139) (lf 14966972615) (lf 3383707) (lf 983107))) (node (node (lf 11074183301) (lf 26941055115281) (lf 68725718556701) (lf 3490135)) (node (lf 5570224147) (lf 106115557073053) (lf 1941739) (lf 116558702215196)) (node (lf 51131384602653) (lf 56630687948871) (lf 8523800679) (lf 100067638165556)) (node (lf 810742502000967812) (lf 123709085556881) (lf 3178789) (lf 14227914836))) (node (node (lf 2751537159) (lf 92484965266054652776169490) (lf 139103053652125) (lf 3457383)) (node (lf 99516339626131) (lf 96111964126363120197550110) (lf 13503584176538449985582) (lf 117658348077086)) (node (lf 86441664369572614550798358) (lf 1695949) (lf 139104127525053) (lf 116560447045686)) (node (lf 385069) (lf 12544200348022960848916) (lf 3326251) (lf 15033368672))) (node (node (lf 95117487743109) (lf 11437260579116744491030) (lf 123710025162911) (lf 3187075)) (node (lf 5838659591) (lf 12953575601) (lf 2007267) (lf 1335363)) (node (lf 53328528777233) (lf 15906513101) (lf 8389599297) (lf 12885778496)) (node (lf 4094009381) (lf 12617996332616565440534) (lf 3309885) (lf 16912466044)))) (node (node (node (lf 1597575) (lf 11879702695) (lf 14832853147) (lf 3244363)) (node (lf 927837190414786694) (lf 68723570810909) (lf 1941669) (lf 15771762704)) (node (lf 153933775536136) (lf 11953868503918561476612) (lf 7852433461) (lf 12885426216)) (node (lf 1351843) (lf 16040714383) (lf 3457297) (lf 1032259))) (node (node (lf 4764803079) (lf 12953460911) (lf 123709890977949) (lf 3342685)) (node (lf 7748434236364146507923) (lf 139100905971885) (lf 1639370194860736556) (lf 10469859356)) (node (lf 103914386186381) (lf 113263053914246) (lf 7986798647) (lf 116560312827956)) (node (lf 56628003282983) (lf 6107603027) (lf 3326245) (lf 138552693194836))) (node (node (lf 4899020805) (lf 12550856883) (lf 69825498701911) (lf 3309933)) (node (lf 117110136348821) (lf 106115691405471) (lf 974965) (lf 15771877406)) (node (lf 8191210140627843104918) (lf 1695939) (lf 1139548160517701820) (lf 12214689846)) (node (lf 876603) (lf 121510599237781) (lf 3277107) (lf 1925222))) (node (node (lf 112711552868493) (lf 11437512784544503480342) (lf 1843297) (lf 3359103)) (node (lf 84023517546408279781031942) (lf 12953460897) (lf 2023651) (lf 14227767331)) (node (lf 87046201075363972919820304) (lf 14832738445) (lf 3187075) (lf 12885934144)) (node (lf 11879686285) (lf 122610110881943) (lf 3506497) (lf 11879686285)))) (node (node (node (lf 1089541) (lf 16040452263) (lf 53332555817045) (lf 3211601)) (node (lf 82209907356971112272592904) (lf 106115557187741) (lf 13208400242012121219142) (lf 10469269532)) (node (lf 87421711769747) (lf 14295801989) (lf 2007253) (lf 14227767336)) (node (lf 1351717) (lf 53331750395977) (lf 3408153) (lf 15033172040))) (node (node (lf 79187223900077411688054791) (lf 11879686289) (lf 123709890928845) (lf 3342687)) (node (lf 5704425491) (lf 1564735) (lf 16980484301) (lf 10940039198)) (node (lf 8117288054694580748428) (lf 1477220814650114056) (lf 8523849851) (lf 15772057652)) (node (lf 56628540203047) (lf 14430150867) (lf 3457321) (lf 14362173526))) (node (node (lf 4899282953) (lf 11363716799950764785700) (lf 52232909938719) (lf 3359091)) (node (lf 1237015) (lf 105015911309471) (lf 974899) (lf 327715)) (node (lf 2214846493) (lf 1925339) (lf 115457101795695841518534718) (lf 12214845494)) (node (lf 1925293) (lf 8117540287063797563540) (lf 3506485) (lf 983147))) (node (node (lf 918828891648401540) (lf 1491124) (lf 12986944728738600452128) (lf 85771570872336)) (node (lf 100615985488007) (lf 581699) (lf 2056403) (lf 15033720928)) (node (lf 106113677910161) (lf 5436465223) (lf 3260675) (lf 14228676692)) (node (lf 12684992653) (lf 9076770979996205891734) (lf 3227973) (lf 12684992653))))) (node (node (node (node (lf 9518817198302440767492) (lf 3288719399) (lf 15034163414) (lf 3375433)) (node (lf 43432789794823) (lf 12819325083) (lf 1013431976714764448) (lf 105562780467216)) (node (lf 963857191810515078) (lf 1728707) (lf 9224480056518695862450) (lf 1335416)) (node (lf 123708011454621) (lf 14027448519) (lf 3514795) (lf 1597542))) (node (node (lf 10000375941) (lf 35737416622121) (lf 53332555767837) (lf 3539285)) (node (lf 7674638256168252850316) (lf 106115557138605) (lf 909419) (lf 105563585773596)) (node (lf 981886983818403986) (lf 56630687899719) (lf 8121147495) (lf 983080)) (node (lf 12148121765) (lf 123709085573265) (lf 3391773) (lf 1032264))) (node (node (lf 13355835527) (lf 3557187603) (lf 139103322218653) (lf 3342691)) (node (lf 5704425477) (lf 69823216672815) (lf 1957999) (lf 13087522846)) (node (lf 34636831121431) (lf 745551) (lf 8389369917) (lf 12214362166)) (node (lf 1333088032240467976) (lf 1744981) (lf 3244331) (lf 15033221216))) (node (node (lf 9887797121270329483268) (lf 103915996881045) (lf 123710025195735) (lf 3473785)) (node (lf 3691241495) (lf 4362477601) (lf 111830139851395718072385586) (lf 12215148598)) (node (lf 2214830097) (lf 6241755205) (lf 8523817025) (lf 117660629778496)) (node (lf 1417261) (lf 1761367) (lf 3506487) (lf 1925246)))) (node (node (node (lf 1597573) (lf 3154436111) (lf 6376087635) (lf 3539273)) (node (lf 96217938927759) (lf 68723570860085) (lf 1859683) (lf 117657408552976)) (node (lf 153933775552532) (lf 46734143692805) (lf 8121131061) (lf 1335422)) (node (lf 319523) (lf 16040714439) (lf 3490055) (lf 1597560))) (node (node (lf 13221666949) (lf 35737416572945) (lf 105181121531399715726917660) (lf 3539287)) (node (lf 10134659219) (lf 139101174472877) (lf 1958123) (lf 117658213859356)) (node (lf 85837127663781805736280084) (lf 56630687883271) (lf 8523800663) (lf 105565196386356)) (node (lf 1368103) (lf 15101206673) (lf 3227941) (lf 14227955796))) (node (node (lf 4899020807) (lf 12282405043) (lf 1826911) (lf 3506535)) (node (lf 117108525670547) (lf 96114251527134608856825886) (lf 16040714415) (lf 123155906297886)) (node (lf 86441664369572614550765582) (lf 1679555) (lf 1139548161054703836) (lf 117659958689846)) (node (lf 483373) (lf 12544308438262509879316) (lf 3440943) (lf 138553498501216))) (node (node (lf 112709673787525) (lf 11437512784544503578662) (lf 123710025097375) (lf 3219847)) (node (lf 5838921751) (lf 12953575585) (lf 2007251) (lf 1597603)) (node (lf 4362346513) (lf 14832738501) (lf 8120967233) (lf 15772155968)) (node (lf 3020201997) (lf 12618104422856248672278) (lf 3211583) (lf 3020201997)))) (node (node (node (lf 1335443) (lf 12819243183) (lf 14967070875) (lf 3293515)) (node (lf 927837191354310790) (lf 95507501207548606221221916) (lf 1613989) (lf 9664659472)) (node (lf 17044376608787) (lf 14295867589) (lf 2072821) (lf 548904)) (node (lf 1368227) (lf 1712209) (lf 3522833) (lf 1597566))) (node (node (lf 2617434119) (lf 11879702673) (lf 139103053766869) (lf 3211615)) (node (lf 1220629) (lf 139100905971869) (lf 2072813) (lf 10469965852)) (node (lf 103914386137229) (lf 44535120453701) (lf 7986667575) (lf 117659824472116)) (node (lf 30239321546759) (lf 5704933395) (lf 3211559) (lf 14228111444))) (node (node (lf 2751602697) (lf 12282388627) (lf 53332690001951) (lf 3285391)) (node (lf 810733704834072708) (lf 106115691372719) (lf 958547) (lf 10604183582)) (node (lf 8191210140627843104910) (lf 1794255) (lf 1139544861982818492) (lf 15772074038)) (node (lf 10994736881380318609442) (lf 119311307415701) (lf 3309875) (lf 983142))) (node (node (lf 95118293049477) (lf 12819292311) (lf 53332690051105) (lf 3383707)) (node (lf 100615985488019) (lf 869299194305052832) (lf 2023635) (lf 14228414548)) (node (lf 88521357631633) (lf 15906480269) (lf 3195139) (lf 589891)) (node (lf 15906250925) (lf 9076798002144061571270) (lf 3522881) (lf 15906250925)))) (node (node (node (lf 4630585349) (lf 16040583343) (lf 68725718605909) (lf 3375445)) (node (lf 82209907429028706310520840) (lf 139101174472891) (lf 13208400242012121219110) (lf 10940022812)) (node (lf 102815008792731) (lf 954875284410613892) (lf 2007221) (lf 14362001448)) (node (lf 29140078370853) (lf 44535388905489) (lf 3424537) (lf 876616))) (node (node (lf 9597689991) (lf 12953460881) (lf 139103322218709) (lf 3490145)) (node (lf 1946329093) (lf 35738356211743) (lf 16980484269) (lf 10603528222)) (node (lf 8117414157133615939732) (lf 1477224663142154248) (lf 16980599003) (lf 12080578612)) (node (lf 88859811120685952352403462) (lf 14698586323) (lf 3506473) (lf 15772336214))) (node (node (lf 9195012228) (lf 11363716799950764785684) (lf 69825364418639) (lf 3252619)) (node (lf 2080563219) (lf 105015642808479) (lf 1007667) (lf 1335336)) (node (lf 18144022470673) (lf 1053962173398220994) (lf 8523849849) (lf 12885450816)) (node (lf 1532079) (lf 9003002018649834406036) (lf 3522869) (lf 1925240))) (node (node (lf 918828892453707908) (lf 1573046) (lf 123709890961617) (lf 10939924496)) (node (lf 118208171532423) (lf 680003) (lf 2056371) (lf 1335398)) (node (lf 123705863954577) (lf 6376005711) (lf 3293443) (lf 14362894422)) (node (lf 15906349229) (lf 9076798002144061472918) (lf 3293509) (lf 15906349229))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfaa3f7c32707d5 0xfba3f8c32d08a6 0x7ec09d47f38766 0x136c1f647f583f2) (w 0x163431483ed87e6 0x1f21f9c1130b36 0x13ac2aa47f786e6 0x32412f45558aae)) (q (w 0x1fe612185150aaf 0x181c3fdc6770c51 0x181e193833d07da 0x179c25084e304e5) (w 0x18b42c285870c9a 0xc9c0dc83ed0c56 0x19dc2f045858a6e 0x9c42f0c59b0b0f))) (q (q (w 0x3243fec243021e 0x19c633986708fff 0x75c16381b104dd 0x15ec2d685c70346) (w 0x1c2b985790aea 0x12dc2a748018a62 0x201628c853f1007 0xfba403c7fb0b35)) (q (w 0xf72404c4dd09ca 0xf3a1eec3e509de 0x19dc33a43e58766 0xfe427b83fe89df) (w 0xffe060825e87f3 0x95e12b8255024d 0x154233ac4b70e81 0x146c3f4480b8556)))) (q (q (q (w 0x203e279854e901b 0x1f3c3b981810db1 0xb5416d81e49023 0xb6e33985a685ab) (w 0x169e31486770c3d 0x1f3436b81810ee1 0x163432e84e68c53 0x193432d862a89cf)) (q (w 0x18ae33986208b1b 0x98231fc6410c7d 0x136412d464d8486 0x12dc2aa425b84c6) (w 0x13c427f855084c7 0x172c31d861689e3 0x154a32ec1d70696 0xf4a409c51b0556))) (q (q (w 0x17321e6c3cd09ae 0x198a1e9c1d70b06 0xf7a2e6c5db0ce6 0x146c2a94815877a) (w 0x14bc3f54817856e 0x206e2a081e49033 0x2076225851907bd 0x6a40fc6730bb5)) (q (w 0x15523c7c7070f1e 0x208e2268821897a 0x209631286410bb9 0x1922312c6410c49) (w 0x13941e846498cee 0x172e2e581d6904f 0x6a40bc447102d 0x97a363c6bd0d8e))))) (q (q (q (q (w 0x197c2bc482989ca 0x20b600385c71057 0x20be15182b503c9 0xd2c003882b0c29) (w 0x20c622a83ea9057 0x19cc30448338a5e 0x90c13746098c42 0xa9415c81e48c43)) (q (w 0xae62c18580854b 0xd2c2c8866d0c21 0x179c320862c8b03 0x15d42fd83128b07) (w 0x18b61a586110bf7 0x145421380cb079d 0x160e2c18272906b 0x1692306c6410c19))) (q (q (w 0x20de08a85a58b12 0x1a8a41cc0dd0225 0x15e4003483b8186 0x169c41845798af6) (w 0x15ee1d9852f079e 0x20c613084e5079d 0x86610c821505ed 0x44a41ec11f02a9)) (q (w 0x194c25a483f80ae 0x21061a586110aea 0x17a22e0c5890b81 0x32432645e98b12) (w 0x16262c485de9087 0x75a2efc82d03ad 0x138c13745c78b8e 0x211602e833c905b)))) (q (q (q (w 0x79230ac6150695 0xa840f2429b8536 0x48420c48478566 0x176c339859c9093) (w 0x19ce06186aa8bb7 0x212e28a80c904c1 0x14c407382c90ffd 0x182e32d860a8fff)) (q (w 0x32441d484d8b42 0x182630483d09077 0x1a02427c24104d1 0x9d2428c05d00b2) (w 0x1672429c53101ce 0x15cc00348558c56 0xb2442945758aea 0x16f632d85bc90a7))) (q (q (w 0x17ec2b948578b42 0x160c1f84573800e 0xf3c42a810e8b07 0x6340c8884a8bf7) (w 0x216e075811290b3 0xa222cfc6650b3d 0x1374136466584aa 0x1c4053426d84ea)) (q (w 0x1376426811284eb 0xf72426c23d014d 0x115439543dd863a 0x48409f485d8e3e) (w 0x160e29b858290bf 0x252430c3bd07f5 0xa9c14d48638436 0xa9e42b81148537)))))) (q (q (q (q (q (w 0xfb2432c05d0391 0x1272433c32708c2 0x1a92434c3f109c2 0x10b41f2486b8186) (w 0xf3a437c0c310db 0x46c32e4871885a 0x2408348738232 0x3ec3c741078016)) (q (w 0x1fcc2d383ce90eb 0x17402b868a8b4f 0x21be288886e8d17 0x21de15587e30535) (w 0x21e614e82ad03c9 0x197243dc1fb0285 0x122a264c4c90996 0x11ac245487d88da))) (q (q (w 0x20c2ef487f874a 0x53c08c81170102 0xf82041c15f029a 0x1fec3304117892e) (w 0x53608f82888233 0x1f9a0a7c40310c1 0x14343da415f8abe 0x12dc2a848618a16)) (q (w 0x220e2af87b49103 0x22163ad855f0eb9 0x56215cc2b9000d 0x158c3f54887811e) (w 0x222e2af87729113 0xcf2446c4b70935 0x17e42fb46098c12 0x21b6285886c8bef)))) (q (q (q (w 0x1d0a447c43f07bd 0xa7c0f248918abe 0x157c3a04893855e 0x225e28b8550912b) (w 0x226628a80cb10e1 0x77e0ec81df0575 0x153a15dc3b30b4d 0x14a440c45a78926)) (q (w 0x226e27d849a9033 0xac3fb489d8a9e 0x218e02288628fef 0xcd2268c4af09a1) (w 0xc0c18f4335860a 0x70e0cb81c2863f 0x12d20d6c1950359 0x63c0df44b5894a))) (q (q (w 0x9360c8824c837f 0xc4a18ac2fb0629 0xbf4198431385f6 0x133625384cc8663) (w 0x68a248c4a90921 0x6340d241a3831a 0x1936287864c834b 0x1fba421c5151085)) (q (w 0x14cc3f847ef8a66 0x219e07488668fe3 0x21c244ec5171139 0x129c26448718a22) (w 0x20060c688008993 0x1a2bfc57f000d 0x15f400345778aee 0x15f62c5803c800f))))) (q (q (q (q (w 0x75a01ec58f0079 0x17140eb458b8b86 0x75e2e481d68b1f 0x932109c5cf0425) (w 0x175c12645c38baa 0x1716308834a849b 0xd2a2e4c6130695 0x18641a545cf8c2e)) (q (w 0x175632384908697 0x16a2248c6450921 0x19dc2be45a98cee 0x165632d85948afb) (w 0xf22d1c6410b45 0x17e42cb403d8c82 0x162e336858a8b2f 0x15da2e2c66d0b89))) (q (q (w 0x19bc2c745778cde 0x172633785c88b1f 0x17f22d7c65f0b5d 0x195c2d845d78cbe) (w 0x1e32b80068b63 0x17fa0ebc65703ad 0x18ec31945f98c76 0x15fe31d857e8bfb)) (q (w 0x16d22e7c63b0b9d 0xd5400d45b58be6 0xc1e183801a86ab 0x6a181c3030035) (w 0xbe400d45f38f16 0xc16182801a85f3 0x6a184c3090035 0xd6c00d434f869e)))) (q (q (q (w 0x17fe38c801a86b7 0x6a308c7790035 0x1d8400d46138efa 0x18663c9801a8c2f) (w 0x6a319c7970035 0x1d2400d463b8efe 0x19163c3801a8c83 0x6a323c7830035)) (q (w 0x1a2400d46578e62 0x6e354801a8cb7 0xd7a00cc01906bd 0x3c1af465f8dde) (w 0x5600a835e801f 0x17ca1afc7030cbd 0x1bb417c45f38e02 0xc260cd830885f3))) (q (q (w 0x12422eac1930ba9 0x1b7c2ff41938326 0x17fe37986108923 0x185a308c6f70c25) (w 0x1c2c30c46138dd6 0x186638786328c2f 0x1902319c6f90c75 0x1bfc322463b8dce)) (q (w 0x191637e86468c83 0x196a323c6e30cad 0x1a7c00d46578cfe 0x91c12285de8037) (w 0x196e12d825f0342 0x3c00a80190f1d 0x173412f465f8fbe 0xeec19485788cdb))))))) (q (q (q (q (q (q (w 0x1fb21f6c3ef07da 0x1fca337c56d0ace 0xe9424146778a52 0xedc1da882a8cff) (w 0x45442a83cc8d13 0x1bb621380c30d53 0x207c315882704bd 0x154c0fb881a8ddf)) (q (w 0x6ec2ef41f78aaa 0x8cc0f245df836a 0x3842bc42398472 0x1c0e0dc849e8dff) (w 0x2d238cc4fd07f9 0x47412983c501f2 0x8e434b40b5819a 0x1662398c7070fbe))) (q (q (w 0x9c207ac0f5000e 0x1d62125c0e10496 0x16f4333459984f6 0x1d7416c86da8e93) (w 0x2f406f810e8ec3 0x139426d82708ef3 0x166c3158587079e 0x1df6073810f0b3a)) (q (w 0x12823bfc5410aa5 0x11c432f47838372 0x64309478788e6 0x18623c5c00f002a) (w 0x1e4e3f3800f002a 0x44a3cbc41b079d 0x1bfa40dc04d01ca 0x39c13846ff81d6)))) (q (q (q (w 0xb3c0eb85f0904f 0x2dc1ef41d7850a 0x6942bf85b2850b 0x3e407f878e8be3) (w 0x215608188749057 0x21d6134824f04fd 0x1746118858b0ba1 0x213a30dc5c50c35)) (q (w 0x814118484f833a 0x12bc10e882e8463 0xe4250489f832e 0x14c06381149143) (w 0xaac15486b89147 0x228601b88a0914b 0x19aa453c4db0a75 0x14ec08988a98b4a))) (q (q (w 0x22b602e81c69157 0x9a4457c4ff0aa5 0x22ce28d82ab1163 0xf8a458c51b1161) (w 0x17419f48b5877a 0x22e60188302916f 0x216a45dc05d0229 0x2b41e7485b809a)) (q (w 0x215c0e540ad817a 0x183433448bd822a 0xaac3858876917f 0x22e60ca88b890ef) (w 0x1e2a460c10104f1 0x8fc342478b8ede 0x230e11f869a8d0b 0x29a462c0e704e5))))) (q (q (q (q (w 0x18ca463c0910752 0x1efc00c800f002a 0x14e442a83fa9193 0x23361da83ca9197) (w 0x10ee226843b0cbd 0xbda467c1b9038d 0x214a468c23f02fa 0x178607381130bc2)) (q (w 0x1542469c8230cbd 0x12fc2a848d58a82 0x15e246bc1e5105e 0x206e40d87791146) (w 0x20820d9c1b30391 0x17a432848d98892 0x1f9c00c879291b7 0x72442b81128f27))) (q (q (w 0x8ec11a81e490af 0x237e29a878291bb 0x1942470c237014d 0x23c05346518b4a) (w 0x169441c48e3846e 0xf661ec82689073 0x1952438c0c310e1 0xdf424e45f98bf2)) (q (w 0x8c05343818702 0xafc13646558152 0x2cc09448e581ce 0x2a4011807e91cf) (w 0x10c04b4023814e 0xdd409c807e8087 0x29405481f5004e 0x200e28b880283eb)))) (q (q (q (w 0x13142aa48e98a7e 0x19e2c0806691d7 0x124224cc49907c5 0xe5c26945818356) (w 0x38c07682b891db 0xfb630a834b07da 0xaea2c6c58d0941 0x100c40a48ef8a5e)) (q (w 0x1fec3248868902b 0x23c621f855490d3 0x103e205840f079d 0x1982479c0ef07e1) (w 0xbc1ef48f58b0e 0x5ac37648f787b6 0x23e6060810e8ddb 0x1222412c82504bd))) (q (q (w 0x159c3ca48fb875e 0xe2c0ac475f8ebe 0x145c44048fd8916 0xbec17e833c9103) (w 0x2406158855491ff 0xbf43c14903896e 0x198c29d47838602 0x223e28c888e920b)) (q (w 0xff2483c3a70915 0x20821c6c3fb071a 0x90c41343fd8886 0x1e0e29a87829043) (w 0x2082484c60b0679 0x61c24448218592 0xfdc02483fa9217 0x243622589028093)))))) (q (q (q (q (q (w 0xbfc28a80c907a1 0x164089490f85f6 0xcce19984009223 0x122489c4471205) (w 0x97a48ac4f309fa 0xaa409f49178486 0xaac1314919830e 0x1ddc02e88fe9237)) (q (w 0x1c5c3c1864f0c1a 0x2352327c7470f0a 0x143429d4747896e 0x1e0e02483048eef) (w 0x98a3c2c4fd0a9d 0x4641f848ff856e 0x14a417f82fd0a76 0x247e29c8278923b))) (q (q (w 0x248621f851907b5 0x9a2491c1fb0359 0x9ec3274925856e 0x3c00c8610924f) (w 0x6b2494c7b1002a 0xadc35340318062 0x136426a82709257 0x49e143812689ab)) (q (w 0x23e2143c50f0a75 0xec1f848f982ba 0x19842f487fb04e6 0x14ea079c0f30cd6) (w 0x22b2496c10f1152 0x1c120c7c18d031e 0x159c38648ad8abe 0x24c64548114925f)))) (q (q (q (w 0x9ec374892f0e09 0x24d602b81149267 0x1b7249bc8f504e5 0x14ec33585c1031e) (w 0x63e49986e50a56 0x1bd436ec4b711e1 0xaac378818f0a1a 0x63e382892f0dd2)) (q (w 0x1c140c785650df5 0x1b961558880831f 0xf920c7c18f0e19 0x157c38643e5884a) (w 0x63e382818f0e12 0xbda374c1670229 0x111c2a946f1844a 0x24be27e83e28df7))) (q (q (w 0x1a74499c44b04c5 0x24e61c4848c8d3b 0x24ee04682df02b1 0x1c3249ec28b04c5) (w 0x122a49fc7050a4a 0x1a7437a4941875e 0x97442c80c10516 0x143c0c6819104c2)) (q (w 0x6360c786e10e0a 0x6340c8c81f1209 0x1b84382850f127e 0xac4411418d831e) (w 0x22b40c68708831f 0xc040c9418d8e1a 0xc0618085d48327 0x1d1a2eac5290eed))))) (q (q (q (q (w 0x10dc402469d8a2e 0x1bd629b88f28dc3 0x21a2377c5150ddd 0x14dc07947058a66) (w 0x1c2628d88d681e7 0x1c3620e84230695 0x12623a3c44711fd 0x154c2aa88b109fa)) (q (w 0x126606a82b70896 0x201614386ef0cc5 0x19b6287866d050d 0x1a9a2b9c18d0ae5) (w 0xdc42aa4823888e 0xeec07183f086e3 0x121a1ddc533064e 0x201c3f94859880a))) (q (q (w 0x20b424f4869821e 0x8261058209105b 0x1552105c0ef0221 0xfc2456c4bf056a) (w 0x692458c533064e 0x2f42f848d783d2 0x4440f480c70192 0x63402e81c9038e)) (q (w 0x19dc08c85d48be3 0x116422b87c48233 0x1b3422a86da8cef 0x6432b46778cee) (w 0x23ce34a8015001e 0x122247fc939090d 0x2482482c3ab088a 0x5fc0a949398806)))) (q (q (q (w 0x3a422e83ee927f 0x181630283309287 0x43c01a80c70572 0x1de60c687790226) (w 0x15dc063831107a1 0xec19886030b92 0x1de40a5826d0496 0x169431587fb0dea)) (q (w 0x198c330845d0bd2 0xecc2ea81190cd6 0x52e0c680e90a1a 0xf8a188c2450aad) (w 0x44a198c4ed0a02 0x20a22ec0e902c6 0x6344394083831a 0x13260c684c889db))) (q (q (w 0x177a2abc18d0cb5 0x6342ba45c9831a 0x1e0c680068aeb 0x1a222bbc18d0aed) (w 0x63415c45df831a 0x15e60c685788573 0x172a2bfc18d0afd 0x6341e945cb831a)) (q (w 0x171e0c685c687a7 0x163a2c5c18d0b15 0x63407a458f831a 0x180e0c6865c81eb) (w 0x206a2e8c18d0ba1 0x6340eb465b831a 0x19760c686fe83af 0x19120c6c18d07d9)))))))) (q (q (q (q (q (q (q (w 0x1f2c00c800f002a 0x1a2615c834a87db 0x127a37fc18305ed 0x3ec1fd477989c6) (w 0xdc21fdc3c50a72 0x14ac29d437186de 0x149429387da8f97 0x1ab2439c66d1037)) (q (w 0x7fc0a149458182 0xcd41fc41ff8402 0x114c2288614928f 0x252e18686889293) (w 0x253627d85030511 0x90c29b80ef04e1 0x16243158830929f 0x225a4a8c66b0cc6))) (q (q (w 0x154244bc4ad0966 0x254e25684b30a36 0x1d2629d87490391 0x4524aac1b90c41) (w 0x39c136495782c2 0x202c39e49598372 0x12cc285850f0fc6 0x58408944b3895a)) (q (w 0x1f8c0af87de9017 0x4420afc2f1112e 0x169408848978192 0x25760dc81c892b7) (w 0x254a4afc5a311f1 0x7860f087e310ee 0x1232259c5090965 0x30412d45098312)))) (q (q (q (w 0xd4c2b283ec8fc7 0x1f7c3f3835d06b2 0xd660c0815886a7 0xc7a1aec2b90c09) (w 0x1104244402f805e 0x21de1de89388c0b 0x10fc28c83bd11ed 0x254e2b387de9273)) (q (w 0x258612282470b91 0x1f9c0af89530edd 0x258e02e81ca82bf 0xf4e26683d30cb1) (w 0x96a4b2c7fb1161 0x11c19a4967833a 0x71c0ce849a808f 0x12c439281b90a3e))) (q (q (w 0xc2c33585c10faa 0x14ec334860d0682 0x1f7c25987e70a4a 0xebc34a8059072e) (w 0x12b425784d30f42 0x19742e3496982be 0x8b416181a10cbb 0x25540e382730412)) (q (w 0x90c39281b912ba 0x170432489690e7a 0x14ec33586610bd2 0x1f9c29287890946) (w 0x1643ef87d50966 0x134c3d083af0d2a 0x128e0af84ad095e 0x1f7c3f3855f03c1))))) (q (q (q (q (w 0x1c9601681ac83c3 0x100c1de849b07c2 0x12c425681dd0a3a 0xbdc145825e83bb) (w 0x1b5407a82d9048e 0x44408a815b02c2 0x7743d880c9061e 0xcac193830b0f7e)) (q (w 0x1624306833f0682 0xa1c33586690b4a 0x128c3ab81e10e7a 0xebc3d0869500b2) (w 0x12cc1cb87d506a6 0x1e2425684af09a6 0x1dbc3f3852502be 0x384087415f8fbe))) (q (q (w 0x78645f833e83bb 0x194a1a9c41f1199 0x172425043e18b16 0x12b630d83a28947) (w 0x57e0af89530fcd 0xd02257c0c91009 0x6dc2bc44b180ba 0x3b415c44b38b8e)) (q (w 0x67c2ab45c781c6 0x194e22389008c37 0x134a1eec0d307b9 0x3b40884695875e) (w 0xec0e446d5809a 0xae419783f08e7b 0x102c466432f8b8e 0x1d5e300834b0626)))) (q (q (q (w 0x139a37dc2b70df5 0x170e25581d50b86 0x1cf2266c4cd093d 0x171c15c83f1009a) (w 0x170e25485c28e7b 0x1dbe3ad827b0ee5 0x1a9a3c4c2ab1255 0x1d723d0c6a504f6)) (q (w 0x81c0df47b184f6 0x1dd23dfc1c70396 0x171c38647d58f62 0x14a423b8453125a) (w 0x18ac1d9850d079e 0x442229c5d50cc6 0x117c3ba47df809a 0x1f5622d87d48fcf))) (q (q (w 0x1341f8803b038d 0x1e2443a403b81da 0x11543ae48058a36 0x9a427f88170ea2) (w 0x146c13d87890d4a 0x6940e7824c90eb 0x16cc20687bf09ce 0x174191818d0b6e)) (q (w 0x15cc2bb857f0602 0x3b407180ef0b8e 0xd9c3fd83eb05fa 0x22fe1938762849b) (w 0x1fec29483eb0ed6 0x23362ea83b30cc2 0x72a495c7470fa1 0x7c01088a305ce)))))) (q (q (q (q (q (w 0xbf4193857312a7 0x1c2e1824c92ab 0xbf407680e301de 0x2552126c7fb07d6) (w 0x254c126495586ce 0xf3c1e888cd12aa 0x17042d282590a1a 0xfac331862b0cd6)) (q (w 0x19843fd83b30a52 0x46407680e30baa 0x254e20d8262919b 0x20140ce88bf0f7d) (w 0x15dc2db866b0b82 0x19843fd83eb05fa 0x22fe29483b30baa 0x6fa4aac55f0ee9))) (q (q (w 0x235c0d281c9039a 0x25543b941bf8f7e 0xba245fc8bf12ab 0x73c0e681ed05a2) (w 0x1aea0e6c8d7034a 0x15b43f641cf9256 0x15bc2b381cf839e 0x30c063810b117e)) (q (w 0x38c07788cd016e 0x254a0f6c11901da 0x14341e782d18556 0x1754331862b0766) (w 0x9341938572917f 0xfac17e80ed01c6 0xbda126c3670ff6 0x23363d087610552)))) (q (q (q (w 0x24ae171876f0abe 0x24aa4b4c27b0eb5 0x56c112896910da 0x7c01088a30396) (w 0xf3c1e888bf049a 0x17042d282590a1a 0x3bc331862b0cd6 0xecc294811901d2)) (q (w 0x1d42436c5d50cc2 0xd8c23e84b70ca6 0x1a9416883cb0ae6 0x18fc331862b04f6) (w 0x6fc193850d0cd2 0x15dc2db857f0b66 0x96433585c105fa 0x1fec1d9852907d6))) (q (q (w 0x1ec245fc5d50cc2 0x42c45f876f0abe 0x21b406180c70212 0x38c07681ed05c6) (w 0xd2a0f6c11901de 0x15cc2e188b706fe 0x3bc17d85c7000e 0x1712436c3e901c6)) (q (w 0x18c4173876d0fce 0x255423b8545085e 0x5a43b142e785ce 0x72c18782fb05ce) (w 0x228c00f85c10042 0x103c36a836710da 0x1984334860d07a2 0x19ac2d2852904b2))))) (q (q (q (q (w 0x18ac1d9850d079e 0xb9e0f685d50cc6 0x1d2a2e2c2e31199 0xc3c17387e784f6) (w 0x96429480ef10da 0x103c334860d0cc2 0x19ac2d286d503da 0x14341e783d106ce)) (q (w 0x1754331862b0766 0x14c3cf862c85cf 0xfc4088838300ba 0x103c17d836705ce) (w 0x14a428683cf07a2 0x18ac33585a50766 0x175433087fb0cc6 0x15b43ba42e783da))) (q (q (w 0x25243ab842f08be 0xae406186630c56 0x170c2ba86310af2 0x14a41d98661000e) (w 0x3b406380bd0a1a 0xcf4205825901de 0x1754334860d0792 0x1f22b6c3e90216)) (q (w 0x47c30981e51276 0x4fc01481fb023a 0x5ec15b8143100a 0x1b143b486a70ee6) (w 0x18c60af86eb0e8a 0x10a421184650ace 0x102c2b6834306c2 0x2dc0f6844f0836)))) (q (q (q (w 0x18dc07480dd0186 0xb9c06380bd0aee 0xe8a2b6c0ef01da 0x1dd40e681cb045e) (w 0x15cc1a3845b116e 0xfa4074886d1292 0x170c30e85ef0af2 0x15dc2bf85b3000e)) (q (w 0x73612c80ef01da 0x1a9c31884470ee5 0x157c2b383478ed2 0x37405b844f08ca) (w 0x3b42bb863701d2 0x15bc3ba43a381de 0xd841d184550c3b 0xf2c0e68343068a))) (q (q (w 0xecc294850d0ada 0x19ac2e085f70cc2 0x19a430686630c56 0x31c06181ed0baa) (w 0xb9c0858109017a 0x5e40c386ce839b 0x28413d86848747 0x17140a1822500c2)) (q (w 0x117c3d082a90746 0x106c205834b06fe 0x1f5443640a185c6 0xecc4a480a10796) (w 0x3a407680ef04b2 0xb5437840a185c6 0x6740d381790396 0x21d436186a5032a))))))) (q (q (q (q (q (q (w 0xb8c452876f04f6 0x1704232855f02be 0xd141a185d50cd6 0xe8c22a87b08747) (w 0x18dc2e181cd0142 0x15dc00382b90af2 0x9641d985290a1a 0x18ac33585970cc2)) (q (w 0x1754334860d0cc6 0x31c06180b703da 0x3a407680ef017a 0x286173810b0212) (w 0x28605089270ebd 0x1cf415c88d70075 0x6ac30941cd8b6a 0x1dcc07b80fd100a))) (q (q (w 0xd842148347868e 0x1db43a286c50696 0x1c0d2803a8747 0x1fec0e885c30b62) (w 0x11942b383a2800f 0x18f406180b7089e 0x2f4286891d039a 0x96433585c1018e)) (q (w 0x1fec05083f10706 0x102c1d985290cc2 0x1c342ea82e703da 0x7b41f88383000e) (w 0x1434050891d039a 0x1fec17380c7017a 0x175433585c10cc2 0xe8e29483b304b2)))) (q (q (q (w 0xe8c2b6c26b04fd 0x98c15b86ba8747 0x1a640c288588b63 0x15c2d886b90f9e) (w 0xd2c214877508ba 0x16941f383c7000e 0x143448e81cd0186 0x19843fd80c7017a)) (q (w 0x9642ea866b0b82 0x16d620d85290766 0x216c02e895906b9 0x1dd40b1845d057e) (w 0xe8c22b84610b6a 0x113c2d285e90816 0x24740f683f10706 0x31c05e850d0142))) (q (q (w 0x19ac33087fb05ce 0xafe29483b30baa 0xd2c1b0855f068d 0x1b143b6844f08b6) (w 0x16cc0df43478e8a 0xca42bb857f0b6e 0xd143ab805d064e 0x2dc1a383a388ca)) (q (w 0x7b41f883830186 0x28448e81cd0c7a 0x1fec17380c7017a 0x96433585c10cc2) (w 0x1754331862b0a52 0x15b43b6850d0766 0x1c2b383a2868f 0xfc41c186630c56))))) (q (q (q (q (w 0x143448e81cd0c7a 0x19843fd80c7017a 0xecc2ea866b0b82 0x7b41a3856d0a52) (w 0xd1e12c82e70142 0x71a1d1c4790225 0x11760dc895d11ae 0x1db41a5830d0ec5)) (q (w 0x24740e683f10706 0xb9c06380bd0142 0x19ac2e086610ff6 0xafc1e5852904b2) (w 0xecc2ea86630c56 0xd1c0f684510a1a 0x73a15fc3470ade 0x115c23087750186))) (q (q (w 0x73e0f682e7057e 0xafe31a855f085d 0x1704079884f0075 0xd1e33087fb0cd6) (w 0x9b4139855b0ef1 0x156e1a3835d0372 0xafc21488a50a3e 0x119432485e90fce)) (q (w 0x18f41f883830816 0x1fec286891d039a 0x175433585c10cc2 0x15b629483b304b2) (w 0x15b42588365057d 0x18341e4840b08ca 0xe0c06180b70cd2 0x24740e6863d07e2)))) (q (q (q (w 0x1fec06380bd0a1a 0x175433585c10cc2 0xafe29483b304b2 0x229428f855b0fcd) (w 0xc4c1a284650abe 0xfc41c186490bd2 0x24740e6863d0c02 0x19ac2e086610ff6)) (q (w 0x18ac1e5852904b2 0x14341d985d50cc6 0x157c3a387e08627 0x116c1a587c90d6a) (w 0x72c0f7809e8ab7 0x139c12485cb045a 0x156c23283490822 0x5d40df81b10112))) (q (q (w 0x164c2d585b70b66 0xc042bb857f0be2 0xc3419b83290226 0xf2c189805d064e) (w 0x18ac2cb85a5057e 0xe0c06180b70cc6 0x24740e6863d07e2 0x1fec06380bd0a1a)) (q (w 0x175433585c10cc2 0xb8c29483b304b2 0xd1c381835c8113 0x1ad4003851f0552) (w 0x170412c84a70952 0x1e33086490cd6 0x9cc16284e30999 0x1d740a581b912b2)))))) (q (q (q (q (q (w 0x19242f4800704f6 0x24740e6865907e2 0x96433585c10a1a 0x14a42ea86610ff6) (w 0x12143e440078766 0xd940ad861503df 0x10140898579072e 0x1c02e83290962)) (q (w 0xf9c1e3841b0792 0x19a4306866b0b4a 0x2f406380c3016e 0x250c1f8850d123a) (w 0x14a42ea86610ff6 0x235c0e4422d8766 0x111c3f042bf838e 0x17b414b8549090e))) (q (q (w 0x7540e887c90d6a 0x15fc0ad84a50956 0xca420281130696 0xf2c003805d061a) (w 0x2242308943045a 0x18ac2d283e7078e 0x2dc22786630ce2 0x7341f883830186)) (q (w 0x31c05e850d123a 0x19ac2e086610ff6 0x14a41d982590baa 0x844167400785c6) (w 0x9cc2718249093e 0xd742f781b904da 0x1ec428f83470aee 0x192433585e9114a)))) (q (q (q (w 0x14a433087fb07e2 0x247405b856b05c6 0x22402e83a28113 0x73c003845508ae) (w 0x2f405083f10706 0x7b417380c3018e 0x19ac33085a50ff6 0xecc294850d0baa)) (q (w 0x2262b3872a800f 0xce42b940a1800e 0xce431641cd803e 0xfc40888383003e) (w 0x11dc00f8114839f 0xf3c33585a508a6 0x198c31583b307a2 0x1c4a00fc50d0baa))) (q (q (w 0x73a0e8c0ef04f6 0xf441b387f3081e 0x7440eac3b3079e 0x14a428680a10e2a) (w 0x19ac2d287230e2e 0x19843fd86630c56 0x1c52050c0070baa 0x1c0e881ed8112)) (q (w 0x18b422d872a83a3 0x8461c187230e2e 0x1caa0f6c00703d9 0x84419482b90ab6) (w 0xe0c05e80c70e2e 0x7443f983b307e2 0x14a42ea86610ff6 0x84600380a10186))))) (q (q (q (q (w 0x1afc134811d0b01 0xca4079814b0482 0xd2c15c832f0066 0xf2c20d840b1232) (w 0x1c8c38b850d0422 0x2f406386630c56 0x1fcc1d983f10706 0x175433087fb03a2)) (q (w 0xaa413d87130a52 0x28405b80c30d42 0x1c39081ed0a3e 0x1c186871a8067) (w 0x106c42c40338066 0x61c01983cb01e7 0xf9c28683c70e42 0x113c331862b0766))) (q (q (w 0x19843fd81d10fe6 0x1a840f685290baa 0x217400380a10186 0x19843fd81d10fe6) (w 0x14a41f380070baa 0xce2b386ba800f 0xa02050c54704b5 0x83c04f414b800e)) (q (w 0x9142e582290392 0x5d41a4840d09ce 0x1f92034c42f00d2 0x74c25382cd0aba) (w 0x4b40c683110956 0x1efc0cf80690842 0xc9c19b83230326 0x9340e68573022a)))) (q (q (q (w 0x165c2c485c10b4a 0x3a407784ef0cd6 0x171c31a857f05c6 0x15dc2f785b70b56) (w 0xbf407185750b22 0x19843fd852907d6 0xf441b3811901da 0x18ac1d9850d079e)) (q (w 0x1f92034c5d50cc6 0x15cc191818d0abe 0xf441b38069083e 0x198c315850d079e) (w 0xbf408c80ed01c6 0x1fec1d9852907d6 0x194a034c5d50cc2 0x224439c87410cea))) (q (q (w 0x1a603480c91076 0x162c2fe8349085d 0x7ac14c85eb0bda 0x212c12d8245025a) (w 0x224204fc2e30e66 0x72c103809f0142 0xd9c1878021038e 0x14c45183cf07a2)) (q (w 0x14340a58069018e 0x16242e085a50766 0x1754331862b0cd6 0x21b40e74069800e) (w 0xbec36a87fb0e76 0x12a412384e6813f 0x4440ea81cd0956 0x7bc1a540a187e2))))))))) (q (q (q (q (q (q (q (q (w 0x4541cb837f02b6 0x15cc02e88b7080a 0xf9c07183e90b8e 0x28417d86d5089e) (w 0x1b543fd83c7013e 0xd9c17d841b081e 0x14341d983cf07a2 0x18ac33585a50a52)) (q (w 0x19a430686610cc6 0x27e03480070baa 0x324050c5670e85 0x27c00380c90e5e) (w 0x61c223885882eb 0x73e44887408327 0xf9c227883b0326 0x1ce40ba8069078e))) (q (q (w 0x27e003809f0192 0x31c1e8830f0e65 0x1434331862b0766 0x5d604f80070baa) (w 0xe142db849d0f7d 0x72c10386030b1e 0x12743e941d1838e 0x9140f581d1094e)) (q (w 0x5d4425825b09c6 0xd9c01083e90396 0xf44207820b0222 0x40638053079e) (w 0x1434034809f0006 0x17042d283b30a52 0x198c315866b0b12 0xe2ea86610c92)))) (q (q (q (w 0x14a433585c10499 0xf3c1e881190cc2 0x198c31583b30a1a 0x11ec45140698baa) (w 0x169428683cf00d2 0xecc331862b0cd6 0xd8c2b940698baa 0xcb438683cb08fa)) (q (w 0x16dc2d981bf064e 0x42c2e385770afe 0x1cec03480c70212 0x18ac33585c10a1a) (w 0x3bc334863f0cc6 0xbf408c80ed01c6 0x1fec1d9852907d6 0xd2a034c5d50cc2))) (q (q (w 0x38c2e385730646 0x45204fc2fd01da 0x108c084c1cd08f6 0x1a406483cf07a2) (w 0xfac07180ed05fa 0xecc294850d0232 0x198c315866b0b4a 0x1a62ea86610ff6)) (q (w 0x1c03484550e85 0x1f9400f41758006 0x11540ba890f0192 0x198c315800300d2) (w 0x1ca2001c0070baa 0x108420f86a11226 0x1c841b38723013e 0x7dc10c827880d3))))) (q (q (q (q (w 0x145c2a982f709e6 0x151c394409f82be 0x96c120828b013e 0xb6403480211096) (w 0x1c4c35f814b0302 0xfac06e80ef01d2 0x19ac2c485290232 0x106c36f86610ff6)) (q (w 0x1c4406483cf07a2 0x198c31583b30a1a 0xc39080070baa 0x1afc0c0885880d3) (w 0x113c0a581d501d2 0xf9c1e3872100d2 0x1fec33585a50a52 0x106c39187170cc2))) (q (q (w 0xc38880c9079e 0x198c31583b30a1a 0x422034c0070baa 0x4641f580e301da) (w 0xf441b38069003e 0x1c5c39180c9079e 0x18ac3fd80030e22 0x19ac33186610b4a)) (q (w 0x14a428680070baa 0xc8c34440038766 0x159430e4007861e 0x1a62b3888a803f) (w 0x134a084c93d04bd 0x145c4574119896e 0x67c400409f813e 0x131424d414b8486)))) (q (q (q (w 0xeac00a809482eb 0x12240ac83a5075e 0x98c3f6409582be 0x10a420f8614837f) (w 0x1e7422386aa839b 0x74e411876883a3 0x22720eac7b10e85 0x98c14581eb92ce)) (q (w 0xca400341ed896e 0xa44914007861a 0x67c148825a83df 0x7960af81e4840f) (w 0xa92105c15f05a9 0x57c423420f82be 0x8660af829a8423 0x224a116c15f10f1))) (q (q (w 0x57c417424d82be 0x3e0af800e852f 0x8e20fbc15f03ed 0x57c00a423982be) (w 0x660af8018802b 0x237214cc15f0e11 0x7a42e8415f82be 0xa9600786468537)) (q (w 0x1fb2162c1891281 0x5415242cd8ad6 0xd1423242a58032 0x6424842cf8686) (w 0x57449642d5801e 0x792173c52901d2 0x6a16ec2df05ba 0xbf60078019002a)))))) (q (q (q (q (q (w 0x79216ac01505a9 0x1ce2180c2d705a6 0xc3c4a543118aca 0x2f406382b88627) (w 0xca61d284888647 0xcb616e883d03c9 0x1e3a197c15f05ed 0x1ada19bc0fd01ee)) (q (w 0x30c35d43398186 0xd1606186b08687 0xe941a3c4350cbd 0xd262458487120a) (w 0xd761d383ad0cbd 0x234a1b2c58d0de9 0x197a1b3c53f08de 0xd9c42c438388de))) (q (q (w 0x1fa415b880d0df6 0x11bc194436782f6 0xdb61b68488870b 0x7921d1c4cf09a5) (w 0x256c31743c9898a 0x1a8c158872e87d3 0xd9e22383668817 0x1352206c1210cbd)) (q (w 0xd1a207c59b0b0e 0x15a43f54347888a 0x10cc22182a48823 0x10be02781108847) (w 0xc4a229c11d0f1d 0x107c301446588be 0x8340eb44778852 0x8361f084b483af)))) (q (q (q (w 0x24221f0c5630fd1 0x12ec2694485864e 0x127e1d5848c8923 0x11a4237865f068e) (w 0x15843f543498692 0x12a6090813c894f 0x1a255c02107a1 0x10340aa441d883a)) (q (w 0x10cc221865e881b 0x139e0ce884a899b 0x52a2adc41b03d9 0x10741e8414b8342) (w 0x1fec3128833079e 0x10761d985d90bba 0x21a22b6c171107d 0x24d22b9c0e902ca))) (q (q (w 0xfa43f9417182e2 0xfa61f488b08aef 0x117e22f845b0625 0x14bc07484610aed) (w 0xc4e17d83128b03 0x3a4230815d10d1 0x115c2b9458d8a5e 0x15ce103855688af)) (q (w 0x1afa2c7c5db0221 0x15643f945918302 0x1a740af427184e2 0x1f3422b86d68ab3) (w 0x5c222bc18702f2 0x20d434b86270b4a 0x163436b862902fa 0x3241d984570d6e))))) (q (q (q (q (w 0x113c07944578a5e 0xbdc383855881e7 0xbda2c6c6d705b2 0x13142a083010e62) (w 0x106c28b85550aa6 0x1c1c2bb82bb00ae 0xaee39f80c90a2a 0x14cc15d80e90b19)) (q (w 0xaee39f827d08ae 0x64e1e381930671 0xbda2bbc20b065d 0x542ff458d82b6) (w 0x1e8a2c9c019001e 0x176c12d45978006 0x10742ad857a8b57 0x8142b9441d8a2a))) (q (q (w 0x18bc145824d0b12 0x1c1c29783eb0576 0x1f341a486b701da 0x1454304830b083a) (w 0x1f5c19383e901c6 0x1b5c3ee878d0766 0x115c064805d0b02 0xf1c2cb84050e7e)) (q (w 0x3b4071845f07ce 0x1f5c19383e90c12 0x17428a878d0fba 0xecc2cb873f0192) (w 0xd2623788fc8577 0xaee00182bb0e4d 0xfa607785850fad 0x1fec1e784d904e1)))) (q (q (q (w 0x16742cd862b0b0e 0x64c24381110836 0x118422a87cd0c52 0x10141d983e9089e) (w 0x17429783e7078e 0xaec2cc80ef0b2e 0xc3f580030e4e 0x64c00187708327)) (q (w 0xa02138c4110327 0x128a15dc19305c6 0x11921f4c247048a 0xecc1f883eb01da) (w 0x1f32003c0070a5e 0x15041e4427184e2 0x130c226854e8793 0x13602681128823))) (q (q (w 0x83c2a983c90aa9 0xf260fc849a841f 0x4a2107c447041d 0x1440e44417882e) (w 0x1076201893880a3 0x1f2a226c51f0931 0x143c48b44578a1e 0x104628b841088bf)) (q (w 0x83a17fc2ff0bbd 0x14544a8420f8a2e 0x6f60de820888cb 0x6f2104c0c105cd) (w 0x149414341bd8a6a 0x5bc02c811485cf 0x13cc27f82788933 0xe0e23483828947))))))) (q (q (q (q (q (q (w 0xd9a26cc5690f99 0x5a436b86b70a8a 0x22ec393436782c6 0x1f5a1b3c3670af7) (w 0xcf22c0c3b30fde 0x17419383bb000e 0x182c2c0845b0fae 0xd9c2cd85a10ff6)) (q (w 0x1f741e383e70e4e 0x1fac15d81930f1a 0xcb2003c7a304e2 0x12820c9c2dd110e) (w 0x68413042bb91b6 0xd942718582865b 0x1a7a1b2c0ef0a6e 0x30c35043678186))) (q (q (w 0x16061d583828777 0x165e0bd83830911 0xce406487470e7d 0x1aca003c271000e) (w 0xc00342718186 0x3f607e8618800f 0x146c14b877f03c9 0x16d600c86c6852f)) (q (w 0x33e06783c11039 0x7da2dbc44b1201 0xb5c0fbc2f70466 0x1716047824c8b87) (w 0x175603580d30285 0x1766237809102b1 0x177621984431251 0x146426183170935)))) (q (q (q (w 0x10dc224865e8bbf 0x10fc22386ac8bd7 0x17be122825e8bdb 0x23ea2f8c3a71251) (w 0x61447d45f782fe 0x5400c8302830b 0x17f618e831706be 0x7fc3fb830103ed)) (q (w 0x1320fbc2b10286 0x7dc497404d81da 0xac40c386530aa6 0x6c431041f78896) (w 0x22c0524609858e 0x150425f8576814b 0xf6a25fc5530aaa 0x15de28c8437077e))) (q (q (w 0x253c139829103ad 0x166c40f858708be 0x3bc121810f0b3a 0x134a0ebc0c10a52) (w 0x24dc143461d8712 0x11f2312c2430372 0x18b620d854d11da 0x9ac318c25904f9)) (q (w 0x202426b825e8c6b 0x166c40f87fb07de 0x30447c86378b3a 0xa2c15886b701d2) (w 0x1e8a31ec6d708aa 0x23e42cd87fb10ce 0x18f449986b701d2 0x1f5c3f588190dae))))) (q (q (q (q (w 0x18de31b810e8c7b 0x1fec2b984d70fdd 0x4542ce859b103e 0x1e8c0b580c100ba) (w 0x3040b5863701da 0x1adc14587dd0f1a 0x1c1c12682050562 0xe843d144d78e4e)) (q (w 0x5c42d2864308fa 0x5ac060841b0e4e 0x1a5c131844b0d6e 0x18f416c84d711a2) (w 0x20643eb86350eb2 0x12fa26bc7eb08aa 0x12fe28c844b02f2 0x18de36d850f0411))) (q (q (w 0x112431684cf0f25 0xec4142462d886e 0xa1640483ef04be 0x143c15882090d75) (w 0x24cc35d43ef8db6 0xfbe2b283ef0c6e 0x18de06080ed0ae5 0x1f942878519050a)) (q (w 0x1aec145872b0f2a 0x1c3c12682050562 0x1fec33585890aca 0xea426942858cc2) (w 0x1e4c0b684cf0d36 0x10dc224854d0c5a 0xac435d824d050a 0x1594387829f02be)))) (q (q (q (w 0x24b20b6c6690c7e 0x19ac2c480c10c6e 0x5b423c850f0a76 0x1e543f2850f0a76) (w 0xac435d828b0e56 0x1594387824d040a 0x1d84468869a82db 0xb8c06081d702e2)) (q (w 0x16940b581450fca 0x1cac287853b0cd6 0xfbc0b684bf0d76 0xbda0b6c5650e1e) (w 0x5b426b41d78ab2 0x15a43b8416d9032 0x5b400fc01f0fd6 0xa164af85e682db))) (q (q (w 0x5b423a83e7080d 0x3c42c287a682db 0x1b6c3d887db0e56 0x5b41f387430cee) (w 0x15b2078c01f0aca 0xcfc077860f0b4a 0x234434d83a100b6 0xf661ec849a87df)) (q (w 0x1cac1f7820b034e 0x220419384fb09fe 0x14643d384b704c6 0x1f6c3a182ab0e1e) (w 0x15940b687430f62 0x1e8a078c01f01e2 0x1e8a1f7c69700b2 0x1d643eb80ef0b0a)))))) (q (q (q (q (q (w 0x1fac22a872704f6 0x5b4078873f003e 0xc1c06b83e281e3 0xd7c00c800f002a) (w 0x5b628c84c30bfa 0xcfa203c5ab0229 0x138415d447989ba 0xd94272858304e6)) (q (w 0x162436a85728577 0xa1c060866b0b4a 0x23c4145824d040a 0x1f943e886bb0a1e) (w 0x1d0c3ca872b0e1e 0x12dc2db88190fd6 0x23b419d436581e2 0x126c1f6830b099e))) (q (q (w 0x18343f1819d0bbe 0x14ec33586690b12 0x13ec29f879d064e 0x12dc2db86b11006) (w 0xbc414587390a1e 0x14643e386fd049a 0x16c0f0853a8677 0xea43ce8691064e)) (q (w 0xfb426784d3072e 0x1f1c19d84370892 0x1bf425b82f1049a 0x16e39c850f0e42) (w 0x1b3c08a82d90b19 0x9f4060820900ba 0x156429d866b0b4a 0x1bf4297805b0f3a)))) (q (q (q (w 0x12dc2db86b10e42 0x16e39c87cd0a1e 0xca40f0c39309a5 0x1c941f1427d874a) (w 0x82435e433b8936 0x133c12684d78d3e 0xe9413e84d30302 0xe1426b427d8a1e)) (q (w 0x143c13e82f302be 0x57c1d1427d853e 0x1b8a14fc29f049a 0xe9414f870704fa) (w 0x13f429f833b0bfa 0x23c42a782af09f6 0x12dc2db805b087e 0x16e078851906ca))) (q (q (w 0x1da413ec5670fa1 0xbce2bd87a2855f 0x234202dc05b0501 0x59c36786910416) (w 0x11e21b2c6fd02ba 0x3bc1cb87c7064e 0x9ec267875109a6 0x69c37e836503ca)) (q (w 0x11241f6805d07b2 0x98c27d84ff0a7e 0x1e7444085590d3a 0x1ac437e85190556) (w 0x1c8415784b7089a 0x3c602d80f10f9a 0xcf425188390c1d 0x1f6c1b2c32704fe))))) (q (q (q (q (w 0x133c2698215042e 0xf8c18585fd074a 0x12121d1c4fd0f4e 0x16843ed84798616) (w 0x2dc1338115113a 0xa5c0b4805d0746 0x1dd4395870f0f4e 0x12dc45685190b62)) (q (w 0x200c13182ab0a7e 0x59c1b243a3887e 0x8dc10b86870ed6 0xe9426784d3042a) (w 0x1741f1830b0bfa 0x121627e87150ec6 0x134c23782370315 0xe9426788ff0906))) (q (q (w 0x177c44e878b07ae 0x1a9c14b848504ce 0x14641d185670dd6 0x13ec25b88ad089a) (w 0x200c13182ab0a7e 0x62e078843f00b6 0x85410b83650fad 0x17f41d284cf09a6)) (q (w 0x1e8c02e83e30616 0x1f5a10ac4fd0e4e 0xbcc44e85a108f2 0x17410a80b704ce) (w 0x1adc3d1829702d2 0x62c38387270ee2 0x200c131853f0556 0x3c421f88ad096e)))) (q (q (q (w 0x16e28c805b089a 0x3c621b844907d9 0xaea0c5c1671221 0x8560dc832701de) (w 0x35a10bc4f707c5 0x169c2bb4267815e 0x248215dc5190a7e 0x14642fe816d0f0a)) (q (w 0xd7c183416d887e 0x13f4208801505e7 0x5b449080cf07ba 0x852067c43f0bfa) (w 0x22b414b416d8a6e 0x16c2b287b6852f 0x16c3d587b3000e 0x14a410a4365800e))) (q (q (w 0x16c003871d0f32 0xd242ee848c842b 0x44445b80dd072e 0x1694306818105b2) (w 0x30433586690d96 0xd9428782870412 0x1c743cc805d0a52 0x1cd2104c05b000e)) (q (w 0x1d34202820904f6 0x1ab43d68327042a 0x1e641f384b70ca6 0x1c02d87b306ca) (w 0x1d942b387b68413 0x1c02d87b30412 0xac44a2866c80b7 0xac425f42098516)))))))) (q (q (q (q (q (q (q (w 0x29c0fe8022842b 0x8de11b81e483fb 0x96a1b2c7890815 0x171a095c12d0256) (w 0x2ec15c412d80a6 0x3dc07e40bb818a 0x3f6193884481ef 0x1c5219dc3c90675)) (q (w 0xe4405443a38b22 0xf5e16986648793 0xf760d5831d0935 0x102e1de840307ed) (w 0x2072208c9310a75 0x1ebc35a83bd0806 0x11e605b80c90182 0xb640ac85c511a1))) (q (q (w 0x59c369869308da 0x12dc32986b502ba 0x454088815b01ba 0x17433585a508f2) (w 0x9ec39d8723050e 0x1db43e487010f3e 0x157c2b385650fc2 0x176223cc7dd0a4a)) (q (w 0x17f41ed44858202 0x1ef423c87e4897f 0x20a41e744798eaa 0x6c60d884b289af) (w 0xfaa1b4c3690969 0xdfe1c0837f09c2 0x53627984f90299 0x22621c0c5311041)))) (q (q (q (w 0x32e28880cb104a 0x24b21f5c43311d1 0x16c3d444b381ce 0x86c1ac8280896b) (w 0x10421acc2df04f2 0x66c28344dd82ce 0x17438844f78332 0x7540ae85250822)) (q (w 0x9ac39986c10d46 0x107406b888e89f3 0xd7a283c3bd0806 0xac40c3837111fe) (w 0x100c43b8507087e 0x141e00b86f90dee 0x2dc06081f70d5d 0x14943e241f78a32))) (q (q (w 0x14de23583288a5f 0x1a3436582d90bb1 0x56c0b3815d01ba 0x177406084110222) (w 0x14ec33585a50bda 0x2514208454d8a1e 0x15a6287815b030e 0x4442b988a10f59)) (q (w 0x824060820509c6 0x1554356828b049a 0x14dc49484c30ca6 0x1624324854d0ad2) (w 0x14ec33586610b4a 0x143c292879900ba 0x1cd438e877b07d6 0x11e43d487b30f6e))))) (q (q (q (q (w 0x16c13d850704d6 0x11ac067420987d6 0xef4201841d1196 0xfec3c145378f82) (w 0x1074067846b0816 0x33e29c83bd0806 0x174208815b0651 0x102e38f843f0f36)) (q (w 0x1a3c15885c3041d 0x10440ae81610d5e 0x104220ec5170a5e 0x10fc297841d02b6) (w 0x1cdc0fb85370a1e 0xfac067846f0d9a 0x11be02e879a883b 0x143c297841d0815))) (q (q (w 0x11bc29b873703ee 0x7de1f580cf0e3e 0x23c427d84fd0675 0x17f446484c30a9e) (w 0x82421f80cf03ee 0xfac13d85070a2e 0xe3c26940cf80b6 0x32413d873683ef)) (q (w 0x1c2974209800e 0x14542d186690a76 0x8e219dc0070e6e 0x452178c2f111aa) (w 0x1f0413d833b08de 0x33c003871f0412 0x162409584648677 0x1e5c44e412b8cd6)))) (q (q (q (w 0x1bbc336830b09ca 0x145c17882f70516 0x198c315812b033a 0x56c28a86f90a76) (w 0x149400381670d1e 0x1b3416c87c50f82 0x82432986af02ba 0x33c003827b0e6e)) (q (w 0x1b5a095c4b70676 0xc02104c2d902c2 0xcee16b824d11d6 0x1cfc0ce85151061) (w 0x154427d827b0936 0x106c354830b098a 0x167440f862b0676 0x8241078339022a))) (q (q (w 0xb5c1268301019e 0x6ca104c51700ae 0xc3418986030452 0xed412f828d0f46) (w 0x81c1e784e5076e 0x168440f862b0b7a 0x59c08a86a90b3a 0x111c26686b706f6)) (q (w 0x145402b878d0836 0x145408441b38192 0x7b2084c0c9103e 0x42427283d10616) (w 0x324315881f0a2a 0x11e413d873f0366 0x426067826b000e 0x154c1c588630945)))))) (q (q (q (q (q (w 0x11b4158848902b2 0x59c06e86d70d6e 0x454088815b02c2 0x3240d981090b3a) (w 0x1c23c827b0e7e 0x82402b826b019e 0x42628b812b0d2e 0xbac251821d09a5)) (q (w 0x1554178854f049a 0xfd432f85170986 0x624244848d08d6 0x1c1c08483eb06ba) (w 0x19ec2b841b38256 0x18ac1e783b50b9e 0x454354859d061a 0x82602e80c90a2a))) (q (q (w 0x57436b82d90909 0x1adc1bd87a30412 0x6cc20d8447099a 0x4240c4827b0e7e) (w 0x11e4171854508ea 0x1e3413580cf000e 0x426393812b0e0e 0x27c09f810111cd)) (q (w 0x64007830101b6 0x4ac1e383eb06be 0x130c0c380cf04f6 0x154c2a08653098a) (w 0x1f206dc5170562 0x239c0a0813f004e 0xe9c1c384010202 0x150406d846b0912)))) (q (q (q (w 0x154c26184c509fa 0xfac1588653030e 0x36e28b812b0a72 0x1044428868b0e35) (w 0xc2c2c481ea8367 0xa2c29d84af0cd6 0x7ae25b850d0aaa 0x4240f5881b0211)) (q (w 0x33c13d80db1076 0x95c1ac824c83d7 0xb640808155013e 0x1b8c27c846d0302) (w 0xfac06d883b03d6 0x424286812b0a72 0x1a0a04fc0cf04f6 0xb6408081670bb2))) (q (q (w 0x17427c84110302 0x108c39986a30a4a 0x143409587430e22 0x27c223883b0212) (w 0xf3a06dc0cf04f6 0x16f43158667114e 0x1a6a0f5c50d0b76 0x5740b386db0bb2)) (q (w 0x189c02e85a5022a 0xf3c35d87a70f26 0x82628684db0a4a 0x5740b082390cf9) (w 0x9e407a84f704aa 0x7240d780370946 0x169413584110222 0x83e112853b0cd6))))) (q (q (q (q (w 0xbdc107823f0d15 0xec41db866d0516 0x68448783cf09ca 0x14ec33184650c56) (w 0x7ae0f5850d0412 0x19b42d782910345 0xc3427283b50c2a 0x18ac1e683cf061e)) (q (w 0x149429d866308ca 0x1cac38d871706f6 0x68e28682d50d42 0x174355815d0d91) (w 0x24b433585a50222 0x57436d42098a76 0x136c29285fb0d76 0x143406e81010412))) (q (q (w 0x1740ae8836841f 0x1aec3d386db0c4e 0x143426d8525079e 0xe9c1e48400843b) (w 0x174176859308d6 0xec420881b30096 0x14ec331862b079e 0x83c0f582d9043a)) (q (w 0x110c06d81a30a72 0x4ac1f5826b08f2 0x111c41d841b0a1a 0x1c28b827b013e) (w 0x1b4212ac0cf0212 0xb6413580f51142 0xbf41bd831281eb 0x3d40ae80e503a2)))) (q (q (q (w 0x2b427083b504aa 0x68448783cd079e 0x1984232862b0c92 0x87429d82090cc6) (w 0x68c10781eb05b2 0x9ac23c83eb08ea 0x424286812b0a72 0x111c41d84430836)) (q (w 0x1c28b827b013e 0x6ca056c0db019e 0x56c0c08189043a 0x20ec06d80ad0346) (w 0x27c20d8443088e 0x1c23c83eb04f6 0x33c084850d04d6 0x15e02b880a813f))) (q (q (w 0x2b646480071251 0xcd2067c8f50c41 0xa9206dc387002a 0x11ac48340f58756) (w 0x4ae274880e8213 0x1cd20d1c46d0209 0x1c620d9c50d0a1e 0x2408241d189e6)) (q (w 0x16c2b087e883d7 0x40c07d83028413 0x40e21e83da81f7 0x35440a420f8bfa) (w 0xc1c1fb40d58a42 0x159c30c421d860a 0xee422d87ee84ab 0xa3602d873684af))))))) (q (q (q (q (q (w 0x4c00685670c25 0x4c0068619002e 0x130c24d4291802e 0x65428b888c85d7) (w 0xedc1e7419b8336 0xd9c49286e285e3 0x6540cc80b70192 0xcec28d86e28677)) (q (w 0x60443e433b8192 0xd9e1b5848686b3 0x119c1e4c431090d 0x35622080d487eb) (w 0x102e21e843106bd 0x155424d8443063d 0xb6413c441d8a2e 0x15fa22dc5390202))) (q (q (w 0x225a237c0bd018e 0x100c1ed448580ba 0x126c0fc887a87b7 0x11ac02441ff83fe) (w 0x12623380488947 0x1422261c05b0fd1 0xa5406544db875e 0x2ac1c580a28197)) (q (w 0x3fc30c438b8306 0x40c3c944e981f2 0xef423584670bfa 0x10fc3e841038a3a) (w 0x1dd400f866f04c6 0x1d74121887289ef 0x35c3f683fb052a 0x40c220843f0d76)))) (q (q (q (w 0xfee1ea8743016e 0x13cc3c982670719 0x220437084490896 0xfec3e8856b0fda) (w 0x6fa1c6c3bd07aa 0xe944a341bf8ad6 0x61c06b82670022 0x100c08184870906)) (q (w 0x13dc1c681bf0fa2 0x7e40d64103805a 0x1edc132802d0206 0x15ac3e841038fd6) (w 0xe3c1c983f8837f 0x14741de811684cb 0x233a08bc1030f6e 0x1124166438d80ba))) (q (q (w 0x1aec22582cc871f 0x100c3e887eb02d6 0x147424b88b5022e 0x1caa1eac1030f6e) (w 0xfee33585c1071a 0x15ac3a186e50fd9 0x1d741fd8287003e 0x13cc29185390fb6)) (q (w 0x1f443f587a7033a 0x13de3db81170806 0x134c1c483870801 0x1a743c981e5099e) (w 0x69c21b82ab0ab2 0x7c2b587430fda 0x1fac1de870f050e 0x125408b84030fa2))))) (q (q (q (w 0x1edc28e8497116a 0x104224ac4f70206 0x13de35d805d0182 0x754225850f0e56) (w 0xfec00f856b0fda 0x1e9c0ce8527092a 0x45c20187d10fd6 0x1edc28e8497116a)) (q (w 0x1f6c1c783d50206 0x40c28e8497116a 0x45c20187d10fd6 0x189439541038f6e) (w 0x4040d5875d0e86 0xe3e29380dd09d2 0x16f41c681d5003d 0x44c45585a10a1e))) (q (w 0x149c06e819d00ba 0x40c1c786db02ca 0x100c3e887eb0f4e 0x1f6c39587b7022e) (w 0x207 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8120885333),(3,16979255381),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,1572961),(17,515044718053547161499015979150),(23,116561924366485),(24,108313976340645),(25,85770027671580),(29,846840451735675050235693137927),(30,129659876868988179732037639),(33,927837191354376335),(35,13826056335),(36,74357239927539943622721671),(38,1261055727171272711),(40,10920801280799883444231),(43,1261030437732663313),(45,2072663),(51,2150158270771006118234128973406212),(52,138551351042169),(65,389300641935207681905832873525591345864708),(68,8120705064),(74,4564091872698032269230526174584982),(79,139103321989303),(80,98964167204916),(82,62870046294216368882516103),(86,9335034403677772824780),(90,968373436358566035),(93,1842008535035191302),(101,4612068869479248314397),(103,13909376490421583519782),(106,1013428127954018461),(109,119860794851527),(120,9335061429123894853728),(121,8301998720048526254173),(122,8302016732800855998516),(123,824246153117728894),(125,7932987261437885997188),(126,12101528030948740333609),(129,118208573980756),(131,117658348609669),(132,8302007728900203085969),(140,139104194527408),(147,981889732597473426),(149,139104798736604),(150,15089828501748629823497),(165,421971238626495623837783361260723659489286),(166,9113547359708362563741),(167,9076811516241478590614),(175,106115355779234),(182,463918595274367017),(184,1261061224729313297),(186,9335151503864080212132),(194,1013431976714281105),(197,1261048029784490001),(198,465525886210949823445525536671426889138180),(199,139101979811997),(200,169882667630708),(201,4503148070054836992469201363058833),(205,16980148387),(209,68010305569553751114662022),(210,1315079681447600132),(214,98967590576260),(216,2150098843603716459575852614696964),(217,116560313131125),(222,13209264929289064030255),(223,123153759051897),(225,11678310534),(230,119688268305299409180672066),(231,138550545686580),(232,1130522268155822230),(233,9335047902374241239068),(234,106111328239668),(235,9334921800491338055840),(238,1261038134381150227),(239,1135011022027219100),(240,1062972121566273712),(242,102266259734690),(245,819742003734659205),(246,11364333881070241357844),(247,12080947341),(250,66800826099900788803485832),(251,1062963875161890992),(254,515044718533180521813973803150),(255,604183051597523993776805355668),(259,11363433064927097757716),(260,69827042222167),(261,869299742987010207),(262,4021867631414518071340),(263,604182749292372207810809282765),(264,851279847053607069),(265,126941269622481847775969294),(266,9335011874131408052381),(267,9113790571682171748500),(268,869298644079460514),(270,609133602681357510002217107588),(278,869298643609600157),(280,11216408561937858002960),(283,837766849014022289),(284,869296994543485073),(293,1396180759832092691),(294,1139516821281816738),(298,657599221734514753),(299,12618144960200965808201),(301,1387141674136010772),(305,16980345020),(306,1076479072627450006),(307,810733704968315012),(310,1396149973036613654),(312,85768752766997),(314,62870636653085369849487502),(318,123153423269953),(322,1400648623250972694),(323,206716307161141),(326,139102583685172),(328,12886237305),(331,1139531664151920802),(332,9335178503470605254818),(333,32038895664264827462000656),(335,76473265890690621108625570),(338,981897982156111924),(339,163279624372232),(343,123158188204128),(348,1842008532686258180),(349,1139531666702401749),(351,89471283784231328468238340),(354,1013431976446140561),(358,138546921807969),(359,12913288357932668919838),(360,139101174407261),(362,119860593524776),(365,3416349),(366,860288145685758111),(371,206716709838901),(373,9335151503864684380324),(376,12544308438262509371411),(377,65894242622850078675615876),(380,80273342496835),(382,981897982155915292),(383,32039670540121858879045636),(384,869299743725289634),(385,887298196832829572),(386,896305396087570564),(387,950348591616016516),(388,124804368744580),(392,1008905281101307956),(393,262470492295739760873408970758),(394,1459212463857246212),(399,116561924366468),(401,1842018981268070406),(404,1013431976714690720),(406,93091567993669817861308421),(407,7121298999747663904928),(408,1022438075987951764),(409,74357129229057803783684231),(410,13826056326),(411,824246153117728888),(412,85769960726549),(413,139099160354837),(417,85770363379733),(418,1008892084881104917),(419,1013431426018943096),(420,68010047279112320812572822),(421,15053020595190753755202),(423,923326993851793540),(425,12544348983853698424900),(426,932334193106534532),(428,8302007728900270465183),(429,986377388634980484),(430,1013429776952729720),(431,119860593524899),(434,1139514613868953628),(435,8302034751047857709216),(436,200118431686700),(438,8744770122915042140320),(440,139101979844796),(447,886468435639804847613475938374),(448,1396185707164639263),(449,1013432525396369528),(450,1013430876330262687),(453,62569032400989367489888392),(454,10920936402533539455012),(465,1013398431139692574),(477,85767611547669),(484,8302034752697594978464),(486,1531274456545656852),(489,38085258972469627871150124),(491,9224241334949502181530),(492,4949492319302013511410096564224164),(493,73752777022235678772707524),(494,9003074081741430235269),(496,138546988908609),(498,102763306875732796166021140),(500,3991994021428528500286366058634601060960116740),(501,16980386011),(502,1008926177124515936),(503,9664659465),(505,3468379737510031573000),(506,8302021240249378316448),(508,999917878962077846),(510,139103322087612),(511,11363716799950764785693),(515,2213847999418753777672),(517,1013431426489106595),(518,4503205024969083694547007855313016),(519,1265575820882534422),(520,4464643554367563268104),(523,1004404982089474194),(526,626468994840701430013990568068),(529,9335065932723052249140),(535,1261048029314711559),(541,1139532215585316984),(550,139102516584605),(553,5866771765802279403640),(555,206716306645045),(557,7932969247040450379935),(558,732948758642053996423761952772),(559,11363739317949035880468),(562,13909259409475521249300),(567,1824004582758588422),(571,2535563671855448907461402672087084),(572,7181353014),(578,10330559527381406916630),(584,130855843791021),(588,1261048032200392721),(591,1013430876934611104),(593,74357239914028594649227399),(595,8389591137),(596,66499000473372251483439244),(597,102762974694719631252422661),(598,262472305868950137102397882384),(599,4464643537327549284405),(600,1477224663142137897),(601,36574359997391723481522196),(602,139102583947348),(607,73752592545788292178264270),(609,8322482263),(612,314470321470415540720478142508),(614,1139534415615606904),(616,16040706222),(618,1396180210076278806),(619,841892318282227916377462054932),(620,123153826119745),(621,1013430876934512785),(622,36574359997377429024940040),(627,1387199400644091954),(630,2150128559605231334346751075393563),(631,3383679),(632,139104060145843),(635,3164367895633920499366666275463200),(643,626465669999405451822467039316),(663,117655865319510),(682,139104060407996),(683,419247152002633912475140212974033521770502),(684,1139516821214732450),(685,11364333867869189611540),(697,419247152002633912475140212972383449022470),(698,1751936540138848260),(700,1787965337157812228),(702,124824173590529663033212935),(703,1823994134176776196),(704,1013432525731913848),(707,3383607),(708,3547445),(709,1751958533056086060),(711,169876023050248),(713,119860593524808),(714,3481873),(715,68010194857576206630625400),(716,106115019767862),(719,3449113),(721,3514649),(722,3547417),(724,3383583),(727,3252517),(730,65894058146376852752597022),(734,3481897),(736,3547433),(740,2150190453584585897409895756611588),(741,1819512527466643500),(742,3088693),(744,32038895664264827462058000),(746,66498779238544706290983045),(747,3252549),(748,68009715161141307633746065),(749,2531609),(752,4685720713594600153096),(756,3547447),(757,1139532216055480440),(758,1139534415614607388),(759,11363716799951167463444),(760,68010121088617062100770900),(761,80273342496875),(763,1013431976714297489),(764,2990405),(766,119861063303365),(767,80273342496840),(769,262470492037476332793191841836),(770,8302034749398522790045),(771,31133308234815862963617800),(772,93696437024583479422476329),(773,3481929),(774,3514697),(776,954843394345042004),(777,864771401797632064),(778,14610298737421724516418),(779,1134987379439861884),(780,80273342496894),(781,419247152002633912475140212972383985893382),(782,1071986468653228208),(784,11437512784544503603238),(786,36574359938844929735073814),(788,725145517147291678),(789,3416405),(792,1490997),(793,963850593599782998),(794,450613),(797,819735405523927094),(800,80273342496870),(802,1008886589873487968),(804,3383655),(806,11363739315200122454036),(807,1491011),(808,2941209),(809,1139540463197888669),(810,7674638256168252850309),(811,657604719426961424),(813,119996218156275477900427295),(814,262463237744594295481530769412),(815,119860593524856),(822,4464643523582647222292),(823,16912425025),(824,3416445),(825,85767611809813),(831,1013431976714764495),(837,9664012297),(842,1071986468787191953),(846,16980082875),(852,3394583752916426981384),(878,139103322153148),(884,1261023839924658184),(886,436895897662758920),(895,7121298999746992775313),(898,15237506057473788264470),(931,139103321890973),(932,36574359997387875794862088),(944,869299739899117598),(955,206716307161173),(958,287229897544285106193853308948),(963,1004420928095117432),(967,80273342496888),(969,119860593524862),(1007,1261030437128667143),(1015,12618036868861838114889),(1016,12618036870511105556559),(1017,12618104422856248696854),(1018,6383316631413488566420),(1020,1387155418501275701),(1021,3383639),(1022,35665599322623819349409812),(1023,4685855830930679398431),(1025,16980590812),(1027,2810137),(1028,1540282755446104086),(1032,9297884160865784561694),(1033,1139548159443738805),(1035,1139548159779184797),(1036,974935),(1037,991351),(1039,3416373),(1043,11437512784544503578655),(1045,968361341193584760),(1046,886458764233279464572287639590),(1053,98966516178965),(1054,67102393593621030745907350),(1056,32947139699609123953328172),(1057,1387155418165714980),(1060,75566055071195379098968221),(1061,1387155418031472676),(1062,7674624745369370738828),(1065,1396185707164516383),(1066,968374535333118072),(1067,1771072099553707737096),(1071,66499000599473590939918484),(1072,138552693170293),(1074,1333105625097642022),(1075,12618144960200697258015),(1077,819740899793092629),(1079,1531292598621872157),(1080,1531292598487629853),(1083,1139534415213011140),(1086,8302007728900270194847),(1087,1013428677844263072),(1088,16980590780),(1089,1135023662853726292),(1090,138550679904310),(1092,8389591105),(1098,1135006070667681844),(1101,1130537662727880868),(1103,1139542110049312935),(1104,13208400238163494363143),(1106,869298644079050780),(1108,3088665),(1109,4464643554367563284488),(1112,12618036865013211799574),(1113,9335043399330074755220),(1115,1477224663142154281),(1116,108312969494662),(1117,1261048030589878292),(1118,1771072098454196092936),(1120,74356870862035935812698271),(1121,106114751381520),(1122,11437512780695877238815),(1123,7637744768021773295756),(1128,869299194304913553),(1131,1315079681783144452),(1132,139102516781244),(1135,13208332681418425950249),(1136,7674633752568625479820),(1137,7674633752569565028492),(1138,1396151622304055327),(1140,16980345051),(1143,314471832295657678928018063380),(1144,1139540463198052540),(1145,981897982155816976),(1146,3088695),(1147,9003002018649834406021),(1149,1013431976714305681),(1153,139102986444957),(1154,1013431975707672733),(1157,8302034753246813757597),(1158,139102516682909),(1159,186922681524277),(1162,1130525566757953671),(1165,139102986444981),(1167,7932955736241568268438),(1172,981901280825409620),(1174,4464643554367563284500),(1175,9261364524271848161428),(1183,68010268423848631332905102),(1187,8191327264457878585478),(1190,1022421581635739802),(1193,16980082781),(1195,1261024939436285960),(1196,11437445230550092947487),(1198,10920936392637465042952),(1200,2150190453584401461496005454520324),(1201,1333105625097642020),(1202,15237474523479968129046)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2611505,get4 s2611505 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2611505 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x127a08bc05d0821 0x2cc09d438f887a 0xa5412d40af815e 0x6a40f240b38182) (w 0x4ec2e5811f040a 0xa401681070afe 0x1e543f2870f003a 0x24b40ad80b30d76)) (q (w 0x96c1498245048e 0x98427283f1006a 0x162402d87ed0a16 0x44433087fb033a) (w 0xa1c33585a501ba 0xd63e285290e86 0x7ec051838b0085 0x1a6c0d681d903e6))) (q (q (w 0xd407b86db02c2 0x24b4088815b0096 0x1aec2d280dd0a16 0xa1c33585890166) (w 0x16c3f687430a52 0x6fa01ac19d0f8a 0x10540944043830e 0x10c3fa80af0286)) (q (w 0x3dc0d681db03f6 0x19ac2c480b30d76 0x16c3f68529050e 0xd405b819d0f8a) (w 0x11040df40438e86 0xa408381790286 0x1aec01a80b70086 0xa1c33585890166)))) (q (q (q (w 0x16c3f68529033a 0x12c201ac7430f8a 0x181418a87a7072e 0x18042b587d1059e) (w 0xec2bc82b90c72 0x20240bc844f0e56 0x97435d84e5048e 0x16243fd860d0166)) (q (w 0x19ac33086690b82 0x14a40ce8795050e 0x1f1402d87ed0a16 0xd4145874301ba) (w 0x743db87eb04f6 0x6b40818107028a 0x40c13d803503f2 0x9e200ec7eb0f6e))) (q (q (w 0x6bc1208441042e 0x71c059825d0d76 0xa1c33585c10b12 0x147401687a700ba) (w 0xc0439581ad0062 0x674387828b03f2 0xa1a018c7430a16 0x674059881f0cc6)) (q (w 0xd602d87ed0a52 0xbdc08880e90ec1 0x6b433581f30b4a 0x2dc016805d050e) (w 0x11040c381430f4e 0x1cac0f780350d76 0xc43a1826b0a52 0x1fb4294856b0fa2))))) (q (q (q (q (w 0x7413d87c500b6 0x7608187eb0f6e 0x1cac3d3816d0fb5 0x40c00e875d0f8a) (w 0xb63378774803b 0x40c3e2805b003a 0xd8c18a401d8fd6 0xd623885fc8063)) (q (w 0x1bb201dc221012d 0xc8c24c404380ba 0x2600480d6812f 0x1782051c3a501e9) (w 0xa3444a40af82ba 0x115428888ee81af 0x3de11682f681eb 0x156201ac4730069))) (q (q (w 0xa92081c235049a 0x1002083c51d041e 0xea094c1010a72 0x15943a1403b872a) (w 0x5e40aa413b8e72 0x23c0fe41bf8202 0x1bfa0edc23302fa 0x28c24141ef847e)) (q (w 0x31c17f83ca83e7 0x7f611f869483f3 0x1cfa107c5650e7d 0xef408382178622) (w 0x2122083c351069a 0x4400442478872 0x119c23582a48013 0x1d0421f81f28023)))) (q (q (q (w 0xfac3a041f38abe 0x1ce4008855f03e6 0x41e39f8107041e 0x85a0f9c4390951) (w 0xc7a083c1070806 0xdfa107c02b06e6 0x2064297425d86fa 0xa3606086ae84c3)) (q (w 0xc2152c18b0d05 0x840f883690bf2 0xc6403783788043 0x37c072857880df) (w 0x7c62af87b681bf 0x1f32167c55f0c31 0xc6c17543118ac2 0xbae28f81ab001e))) (q (q (w 0x147c0d382b504d1 0x147c0d38174862b 0x1ecc00387c082eb 0x4260c481088633) (w 0xf3218dc0c10dd1 0x10f432f41f983f2 0x47c0ab43698862 0x3c621f80f0823f)) (q (w 0x6121b9c17f0bb1 0x147c1ee437f888e 0x1261e180488717 0x91a1e5c5391181) (w 0x10dc15d4247877e 0xf56293853a8577 0x64a0dfc2d9037d 0x14d4312419382ee)))))) (q (q (q (q (q (w 0x976299825c87bb 0x24b21ecc51f07b1 0x23c420e43f18a1a 0x1056064874087f7) (w 0xf5a016c0690059 0x48e2a1822d0246 0x45408980eb0645 0xae419181dc845b)) (q (w 0x13e1168055009e 0x77603c84c106f1 0x8b622382b70285 0xae6289829507fd) (w 0x12dc191c89b1101 0x31c08843d78a2e 0xd9c43e405380a6 0xebc470436788da))) (q (q (w 0x1076235867e87ff 0xd3448a833507ed 0xf2219ac4fd09e6 0x110424343c988d2) (w 0x22c440384848863 0x10d420c444b8766 0xb2436c44198242 0x115600187e8886b)) (q (w 0xc4a1bac375014d 0xf341e783b5076e 0x107c21484ac890f 0x43c0968114892b) (w 0x4b60b0865a821f 0x213211bc23d046d 0x159c39f449780e2 0x28439f44a98e5e)))) (q (q (q (w 0x130610782028143 0x1cbc39f809f039d 0x28639f813b0142 0x1d0a09dc2170e85) (w 0x1541a041cf8952 0xfc407386c080ab 0x122441d815b0302 0x4ec0e7852b1216)) (q (w 0x85e050872d0e7e 0x131c0fe82a50d45 0x1d042ae84bd031e 0x39c413855f09be) (w 0x11b400886c10592 0x16942778217089e 0x1ddc33586610bd2 0x4ec29581070e6a))) (q (q (w 0x1d0c050872d039e 0x1cfc3a180d70e7e 0x28c47488948023 0x1cfc09d87330022) (w 0x3ac21740118e86 0x18ac06bc4870147 0x14ec33586630b4a 0x108c223837b1076)) (q (w 0x1cb409d852b0e76 0x1ccc008841b0142 0x225439f81b30e6a 0x2252050c73f0e86) (w 0x1d0c00880a1087e 0x22aa008c13b0e7e 0x11a050c05902c2 0x157c3e240478722))))) (q (q (q (q (w 0x15943e241078f86 0x159c3e2413b8f72 0x86400841b38ece 0x256447a83d4839f) (w 0x33e0678456842f 0xac4146819108bd 0x27c3a7850f0516 0x1eec0dc80ce8323)) (q (w 0x1be408182f7057a 0x1c7c0c8809f0e9e 0x86615586dc8323 0xe9426983930915) (w 0x101429f8443015a 0x12dc081888104c6 0x64400882ab0432 0x157c3b387b90f86))) (q (q (w 0x1f1413085670aca 0xb4400841918df2 0x1f1416487ff0efa 0x1abc0ad850d0186) (w 0x6440c086cd030e 0xe0210cc09f0e9e 0x246c3e28011050a 0x1b3407381870d5e)) (q (w 0x27c3a781910302 0x64610c87a9087e 0x4ea10cc91b0021 0x6cc083c1070322) (w 0x64615580108277 0x161c33484d50a75 0x6ce295859b0b46 0x12602484a30029)))) (q (q (q (w 0x238a130c40307e9 0x23c0bb8157026a 0x55e21c885e826b 0x5de3e184550f69) (w 0xa1615c85db0635 0x52c326810b038d 0x3ac2f485c10b12 0xf7433582c301c2)) (q (w 0x6e42958287019e 0x42e2348418819f 0x420a5c1870861 0xc0f8427b84f6) (w 0x32423241f18276 0x5de0f88176851b 0x7c63d2855f0f4d 0xa6400842a5813e))) (q (q (w 0x1e9c2b2879c8533 0x704046822285a3 0x70615282d0811b 0xf92111c05b0f71) (w 0x1ae2152c5130192 0x88405342d18182 0x5400782f28443 0x3042c782b885e7)) (q (w 0x8de11b86548683 0x12ca154c2a90021 0x13ac49743918a56 0x14ac07380a087bb) (w 0x7cc156807c8143 0x55e1a8817902ae 0x17e054865500bd 0x127a054c0d50021))))))) (q (q (q (q (q (q (w 0x35643f82d50886 0x62a044c0890e4d 0x1a0407382c90366 0x61c0c483a30d42) (w 0xfac38980d50e36 0x1cac2af8729013e 0x22639380890e2a 0xaac00882430cd9)) (q (w 0x12f41dd85550516 0x27c389818f0886 0xd2c0ad804e81ab 0x106c21584210652) (w 0x1a841dd80a3090e 0x28e1bd87230e2e 0x18ac05184471215 0x14ec33586630b4a))) (q (q (w 0x143438d846b074a 0xb52051c09f0e26 0x1c5406a80a307d6 0x100c38e85250ace) (w 0x22639587270112 0x1c7a051c55f0e55 0x28c394805b0112 0x159439540898e4e)) (q (w 0x22639380890e42 0x226a051c2530021 0xeb42f840d589d6 0x94e159801082f3) (w 0x42134c2690021 0x34400842ab8a3e 0x336066801081a3 0x42156c51b0021)))) (q (q (q (w 0x944008424f849e 0xa86150801084a3 0x42151c2a30021 0x6ac00841a7834e) (w 0xa0612c82808357 0x420d6c2590359 0xad400842b3856e 0x8461088010856b)) (q (w 0x420efc25903bd 0x2d400842b78b32 0xb564528010816b 0x421a8c8b30021) (w 0x205c00843a3913e 0xf9640980108777 0x421f8c7470021 0xf6400843f5889a))) (q (q (w 0xe2e1c5801087b3 0x141a14bc2970021 0x964133441984b2 0x105612c841484cf) (w 0x42175c2eb0021 0x9640044315862a 0x5d60ba80108013 0x1f02008c22d0021)) (q (w 0x3ac3ef422d8276 0x7ec051826881d7 0xbb41058127014e 0x28e1b98091127e) (w 0x186a093c19f04b5 0xc6a12cc25b040a 0x182432e405980b2 0xf5a121c24304e6))))) (q (q (q (q (w 0x314196425b833a 0x18841618242818b 0x16d2121c1a1033e 0x9a2139c015001e) (w 0x12fa150c2510542 0xc6e20183bd0a3a 0x1e8a0edc1db039d 0x2dc088432d9176)) (q (w 0x108e23583688843 0xdae209836b0cbd 0x24121f0c3e10fd5 0x138c46f417b82f6) (w 0x19842f4864904de 0xbc13444138cd6 0x22041eb836f09fe 0xdbe155819104c6))) (q (q (w 0x104a215c00708a9 0x1faa209c1b90a6a 0x18ac26b442f8412 0x1f02218c515103e) (w 0x129c3f4443980b6 0xb362b282cc889b 0xb343e7855f0fa1 0xf041df82f2859b)) (q (w 0xefe21787c085e7 0xdd2217c27b0ee1 0x73c0ed8233011e 0x6d42b941cf82fa) (w 0x43c02680ba83b7 0x2141cd809c809b 0x24401281f4810b 0x2760d38268804b)))) (q (q (q (w 0x2ee03580d10285 0x36a068c1ab06a1 0x13f41fb8483066a 0x43e159855481b7) (w 0x1d2a0a1c50d0721 0x2240ae8143022e 0x1d2a0fac5250a1a 0x574208839100ba)) (q (w 0x7d604f81f48467 0xc8a159c09f0c61 0xc8e15684c5034e 0x1b442d680cf08b9) (w 0x1b4c07580e10aea 0x33e088809f0d86 0x6440cd83230415 0x64418588d101c3))) (q (q (w 0x40c07082f68647 0xc2c0c8819b066b 0x16942e080cf0566 0x104429d815b0cd6) (w 0xbec044805d061e 0x33e0fa85250a1a 0x18c4159c1910669 0x27c18581810de6)) (q (w 0x7d606781f50d92 0xbee22b85cd0c99 0x7aa003c007020d 0x119c32f41078016) (w 0xcd618583d683d7 0x15521a8c41b079a 0x1eda1b6c44306da 0x17b413143758592)))))) (q (q (q (q (q (w 0x44c0c886cb02ba 0xe463cc808900ba 0x6441b683851251 0x8fc02f439b87d6) (w 0x5e404880a301fe 0x111c2f6818b0d1a 0xfac1b689290736 0x56c05b839108da)) (q (w 0x22402e81130222 0x6443cc86f7055a 0x1b2c0c081d680bf 0x17c0d982bd06ea) (w 0x64425a87b30dee 0x6ac18f405f8c6a 0xdb437b836f0566 0x39c365818108da))) (q (q (w 0x18d40c884b500be 0x18d421f821880bf 0x11ac06d405f80be 0x68c0e840db89e6) (w 0x641af8305043a 0x36c25e8049001e 0xf942aa84f309fa 0xfac31a819104d6)) (q (w 0x30c0ae81428093 0x11ac26682fd04e6 0x110c22383eb00be 0x4144a340db8092) (w 0x9a20a1c0150032 0xd5406c8199032a 0x152c0fb83f682f3 0x64417a888109e6)))) (q (q (q (w 0x21fc1d28635078a 0x12422180db0286 0x22020c5c26b07d6 0x6440c58179122a) (w 0x17c1e38635055a 0x110c06d8143088e 0x62e13583eb0092 0x41c13281030231)) (q (w 0x50c1d2818b001a 0x110c1f5826b01b6 0x30c26e40db8092 0x23cc34581078a1a) (w 0x22426682fd0a62 0xd6443f8793075e 0xfac02f80db0302 0x1260248443088e))) (q (q (w 0x86206dc63507e1 0x96c1c641198c6a 0x106c1e6830b0fae 0x168431585bd0232) (w 0x1adc0b381150b3a 0x1e8c02e819101b6 0x18d402f86970112 0x804068807c81b7)) (q (w 0x44223865306ee 0x17c06d80b70672 0x120413140118c6a 0x18d402481910022) (w 0x8c04981e48023 0x13040ba4023869a 0x150411c8023034e 0xab40c8855109f6))))) (q (q (q (q (w 0x1df4207811080fb 0x82c36b80e702ba 0x492049c707057a 0xd5c05880d9004a) (w 0x1b5c41580a2804b 0x6740d588bd02ba 0x944144802504d2 0x24c17b82250472)) (q (w 0xce403e854b098a 0x122420d84470d6e 0x6441ab846b074e 0x174383805f078e) (w 0x440c480890f46 0x98a008c635055a 0x18d40c88011099a 0x3400981788023))) (q (q (w 0x111c0818025802e 0x644156805f078e 0x87c17040938c6a 0x82c25b869d09a6) (w 0x1204135809305ee 0x111c012804908fe 0x644156805f078e 0x142049c1e70c6a)) (q (w 0x143406b4051836e 0x18ac33585a50836 0x14ac02f87770cc6 0x2f424340a38022) (w 0x8e40114005800a 0x6c403e8283098a 0x193c0e581c50d16 0x644156802504d6)))) (q (q (q (w 0x16b402885748047 0x193c0498023034a 0x11fc24083c704d6 0x1433585c10092) (w 0x2243bb86630c56 0x106c223837b0a56 0x17c31a80110a1a 0x12c055868a800b)) (q (w 0x6740d581c700fe 0x9bc1208269062a 0x6e41384023855a 0xaf405180b70046) (w 0x110c002822505ee 0x644024847f0902 0x1ddc33585c10bd2 0x111c1bd852b0112))) (q (q (w 0x1602f86350022 0x1400080c7090d 0x18ac1bd841b0a1a 0x14ac02f87770cc6) (w 0x33c1e640018022 0x43f286b50186 0x14ac3bb86630c56 0x17c223841b0022)) (q (w 0x106c0fa83cc8003 0x111c3d386ab0ce6 0x18ac3318776800b 0x14ac02f8001000a) (w 0xc8c1e640018022 0x59c139862b11e6 0x30c20882330cc6 0x164c17e805d0eee)))))))) (q (q (q (q (q (q (q (w 0x111c22184330002 0x22431a826b0836 0x17c008850d0a56 0x631a819104c6) (w 0x17c1e380070631 0xea432a40018002 0xb243fe40058122 0x1e298816501ce)) (q (w 0x4602e82a70719 0x8e29584130eed 0xfb2012c5650c31 0x114a024c47308e2) (w 0x12e0ac81550116 0x1b6a028c23b0405 0x104052405f8ace 0x1f60b186d68083))) (q (q (w 0xca03fc1690d6d 0x4a2019c07f02d2 0x6400a830508da 0x12f41fa800f015a) (w 0x43c1c284fd0a7e 0xcc223815b0776 0x1be4236837e80ff 0x34009805b0cae)) (q (w 0x5bc019807f002e 0x1c3c2b3870680ff 0x64c12980ba8127 0x1043c740a38096) (w 0x1cc47182110176 0xdcc1a380a30706 0x1061d7824f04f2 0x231c0a883470281)))) (q (q (q (w 0x844038823d092e 0x28e1d782df05ba 0x53403988e303c9 0x22c0208383092e) (w 0x2ec3c783370096 0xe0a020c0a3075e 0x4d404783ff00e6 0x8da025c3af0422)) (q (w 0xdcc0488337023e 0xebc22283470706 0x474066813e8117 0x28c025808b0082) (w 0xcc0ad866f0d2e 0xce049807f02de 0x5cc019827d0f99 0x1f40b1805e8067))) (q (q (w 0x11ac1af40338066 0xd6413f404188ce 0xc5c02083f9020a 0x13a025c26b0806) (w 0xd841a584ad0136 0x12c308831f06a6 0xdf4190864112ba 0x1834258833d072e)) (q (w 0x19a42d285c10c56 0x142c29d866b0cc6 0x17fc02e878f0a56 0xc2c04482f90be6) (w 0x102a025c4750606 0x7f416284db0726 0x1b9c060827a809f 0x224285804b022e))))) (q (q (q (q (w 0x190429385ff0606 0x10640c8405f8f1e 0x17c38583fb0576 0x52c32b801b02ce) (w 0xf9c45c8309009e 0x10420183c70926 0xc0c1488303062e 0x25c1a5401b8f1e)) (q (w 0x1060fc8353092a 0x12641e883b50959 0x106020870b0676 0x13e04f80010c75) (w 0x1b9c096845b0d79 0x185c0258495039a 0x7e40208613009e 0x12c419e837d0656))) (q (q (w 0x19a42d2862b0c1a 0x1ddc1b0866b0cc6 0x6c308831f0a1a 0x224320805d0a4e) (w 0xc2c17c85f30f1e 0x11d418181970332 0x157c383401b8bfe 0x186402786170606)) (q (w 0x1c1c02d80688083 0xc0c020801b0c66 0x191200dc3030e1e 0x66c3c7801b004a) (w 0x954309401b8c2e 0x185c0128645009e 0xd541a7835b0cbe 0x5c00d40258036)))) (q (q (q (w 0x1062b282088037 0xdaa025c86f0855 0x11b4024404f8712 0x17e0f181228093) (w 0x43a034c2a50855 0x3d4215407d888e 0x22e252820c80ff 0x73a047c4a51081)) (q (w 0xb3c01240918552 0x9242e840938f1e 0x17a405088e5118a 0x9204bc53b0cd6) (w 0xb8c14040258abe 0xae01583dc8143 0x1fa423a866f1021 0x86c02281c28147))) (q (q (w 0xb6422d8159008b 0x40405187e9005a 0x1b643ad846d0a0a 0x11bc178857e8147) (w 0x2b623581ea814b 0x1faa058c3bd07b5 0xada05dc7fb10ce 0x2f63eb87a302da)) (q (w 0xa601481ad04f5 0x4dc099894d065d 0xcc4013807b030e 0x147418080290936) (w 0x164328849c804f 0x126c13d84c7091e 0x1e40fd84d30d6e 0xeac1bc80270476)))))) (q (q (q (q (q (w 0xc9c40c87070d2e 0x1e8c044816d0eb2 0x147405887c10fae 0x9e25c843d062e) (w 0x2413c81df0385 0x8fc13d826705ee 0x126c27a85030662 0xa60c4809f0a3a)) (q (w 0xc0401481ad0179 0x1bc1bc807300ea 0x1d6425c8027075a 0x1f04383808902da) (w 0x10f418b851d0162 0xf82013c7d70f46 0x147405887c100b6 0x9c3b8843d062e))) (q (q (w 0x2ac01f80a6804f 0xfe47b82668053 0x17ba037c3930c39 0x25640444075851e) (w 0x14ac29d866b0bd2 0x44c02e808880f3 0x1e741fa86b102ba 0x1f1a03dc50d0f56)) (q (w 0x39c0d9807b00f2 0xe1c0fb40798592 0x3fc07c802480f7 0x13cc27d84010716) (w 0x40c44080f100f6 0x64437e84b704c6 0x88c1de80790d9e 0x9446c8048804b)))) (q (q (q (w 0x1e436781910446 0x45c0ad832e804b 0xd142a0808901c2 0x12f40c783710aa2) (w 0x14340c882ad0dfa 0xfb40af807a8157 0x13f429f854107ee 0x12dc37e855109e6)) (q (w 0x1eac20480ab0092 0x1e4367879d004a 0x14ac11182ad0322 0x12dc1a88554804b) (w 0x1fe4421828b033a 0x198c31585890192 0x1e601282e70cd6 0x1a44322817d0009))) (q (q (w 0x100402c80ff01f2 0x1240af807b0f3a 0x112407884f30a82 0x14641de85550aa2) (w 0x12dc37e82150d62 0x1ac4060845f0516 0x1b3c03c87ab042a 0x17a42d285890702)) (q (w 0x1f4401282e70cd6 0x722002c2230dfa 0x17442b98111006e 0x81402e8207048a) (w 0xa2c126808904be 0x162402c869111a2 0x30433585a50b82 0x1f440e086b105ce))))) (q (q (q (q (w 0x1f243c082d9042a 0x9628782e30dfa 0x22201bc1e10801 0x143c0ae80c1022e) (w 0x9629280250d9e 0x1d44012890d0d61 0x963a887d10382 0xa341e6819d0669)) (q (w 0x254c331862b0192 0x943d587d105ce 0x156c2184049800a 0x19ac331830b0b12) (w 0x1f4429282e7095e 0x1eac06480490516 0x1d4413d8005004a 0x1615782cd000a))) (q (q (w 0x6e00680130035 0x1434061816b022d 0xf341458334804b 0x674331862b0862) (w 0x45a024c2fb08ae 0x1b6a03cc50f1036 0x5ac0b286bb042a 0x15bc48687748157)) (q (w 0x2c60028565059a 0x1aec06080790f4d 0xb343db80ab0162 0x15ac00d856f0eea) (w 0xf6203cc0050aca 0x12dc13184fb09fe 0x1dd403c81911102 0x1edc00e82cd0ade)))) (q (q (q (w 0x100200ec0050aca 0x1ec01b40798712 0x7600e8088806f 0x2ae15681910aa1) (w 0x1e9c0ce838d03a9 0x19ac2e083c706de 0x2c628687db07aa 0xac40f780490ec1)) (q (w 0x45c35d847b02ca 0x15bc3ba87a7004a 0x3240b8869b1036 0x1f6c1ea866b0b4a) (w 0x1dd405885650a1a 0xb3400285650ade 0x20b2002c089003a 0x192433585e90372))) (q (q (w 0x64049401d8cc2 0x10cc007c00f002a 0x32403e40158886 0x11b436d40198686) (w 0x45c0ad81630912 0x4ec3c983ab0032 0x1e9c002881b00b6 0x45a012c50d0ace)) (q (w 0x11ac194815b0032 0x14401853f004a 0x12dc286805b0276 0x9640d85670f4e) (w 0x1aec00c8169022d 0x143440d8025088e 0x159c3d38005096e 0x6604485670f6e))))))) (q (q (q (q (q (q (w 0x1d32012c4e11141 0x1263b28001013e 0x7b4145830b095d 0x19ac2c480c904c6) (w 0x11b4362407d850e 0x1a1c0ad815d11f6 0x17406181070822 0x4ec131808906ca)) (q (w 0x14024850d00b6 0x12403e80190ec6 0x2c640d80050032 0x124058807d0431) (w 0x1f640d80050032 0x4441e78025090d 0x19842d2862b0c92 0x1741ea866b0cc6))) (q (q (w 0x2c604480258a1a 0x1d8c3b581d30186 0x6402484750eda 0x541bd841b1036) (w 0x2c205ec00500fa 0x11e43a5875310d6 0xdec05e8001013e 0x1f420d8447002a)) (q (w 0x64024805b1036 0x10742fe4019800a 0x100c1f58877087e 0x16c09d80190093) (w 0xb60168019800a 0x1f643ad82170db1 0xf54454848480b7 0x1f628787d90f6a)))) (q (q (q (w 0x2c63ec816d0eb5 0x3da05ec1871209 0x4c04940c3830e 0x5da006c017001a) (w 0x220c3db40138032 0x640f840178032 0x3361c7800e818f 0xd9c1e4887f001d)) (q (w 0x2212067c4030302 0x2442fb40d18032 0xb540838699075e 0x89440886d905ee) (w 0x1f640dc895d10a6 0x1423a801b0fda 0x17042f4801705c6 0x64430853b0cd6))) (q (q (w 0x344044805d1036 0x6e0168631018e 0x1384048c32511bd 0x1aec2168871004a) (w 0x60417b82a90686 0x6f40f480970db6 0x6e41c6895d044a 0x6c2af87e50fb6)) (q (w 0x5c002808900ba 0x18ac33585c10bd2 0x14ec33086490cc6 0x206c063801910c2) (w 0x6e068802d0c62 0x172c2bf846f0955 0x132c0f484e50492 0x2574137826d0072))))) (q (q (q (q (w 0x6e41c68023003a 0x17043f687e10fb2 0x17a412586630c56 0x17440d853b0cd6) (w 0x7a412483d2804b 0x25741378325037a 0x6e41c68023003a 0x942af87e50fb6)) (q (w 0x6c15e808900ba 0x17042f480170c9e 0x14ec33086490cd6 0x206c063801910c2) (w 0x10d402d401b81a2 0x7a404b401d8fda 0x6e41c6895d037a 0x157c3f287db0db6))) (q (q (w 0x17042f4805d003a 0x14ec33086490cd6 0x206c063801910c2 0x4c00d846d01a2) (w 0x1b6200dc089000a 0x2a406786b9015e 0x1f6405881b90276 0x34400c80050fda)) (q (w 0x18c4063805d0036 0x25c36d401d805a 0xe3406781bd03d2 0x1704324813b0e92) (w 0x19840b681b90bd2 0x14ec3f287db0cd6 0x17400e850b0abe 0xb4063881b000a)))) (q (q (q (w 0x6e044801b01a2 0x7bc061828b04b1 0x1a6435c823f003b 0x34072816102ba) (w 0x11c05181288047 0x8c36c846d02b2 0x1f408b80dd02b6 0x143c0168019082a)) (q (w 0x9ac00983e708f2 0x19ac2c480050036 0xa1c331862b121e 0x22406380171036) (w 0x230c00e86ba8047 0x3940b0815d0d36 0x106c04a401d801a 0xf0c22d83cf0436))) (q (q (w 0x11c09485050762 0x7436d846d02b2 0x10442af80dd02b6 0x17401180c9090a) (w 0xf9c23c850f005a 0x1400d826b0026 0x243c33585890b4a 0x22414386630c56)) (q (w 0x4e06380171036 0x7f413a839509a1 0x1a6435c801d875e 0x45c177816102ba) (w 0x1436c84bb082a 0x5c044850f0032 0xc0416b881b018e 0x4c169815f05b2)))))) (q (q (q (q (q (w 0x8e006802d0036 0x57434d801d0d75 0x56c3b084bb02c2 0x8c06484110abe) (w 0xb4c180815f00ba 0x5c044801305ae 0x206c063802d000a 0x34287801b04d6)) (q (w 0x21fc13080cc8027 0xb4408b40178806 0x64002815b030e 0xc200ec50f005a) (w 0x175c04d89630342 0xd2c30a84ad009a 0x3f445b836304ba 0x5c09d832704ae))) (q (q (w 0x19243068089003a 0x19a42d285c10ff6 0x1f64143866b0cc2 0x11d43f687910fc2) (w 0x206c0638019000a 0x63200cc013078e 0x1fbc27283b9018a 0x137c0108548803b)) (q (w 0x1aec14a82b90166 0x113c24486050836 0xd8c1cb825d003a 0x4ec19380fd116e) (w 0xf1c2878005002e 0x1f6c3f287950026 0x19ac2c480190abe 0x19243fd86630ce2)))) (q (q (q (w 0xa1c334860d0cc2 0x4e044881b018e 0x4c0ad818709ed 0x143c00c855f0112) (w 0x206c063802d000a 0x16016801b04f6 0x4e15582530139 0x6625d807100a1)) (q (w 0x3a00dc0ff0665 0xb8c00f400f886e 0x8601f83de803b 0x1dc2011c293024d) (w 0x96050841b1206 0x3ec03d8079053d 0x7b429f831d0bfa 0x98c25b81031006))) (q (q (w 0x3429c83bd0836 0x17408a859d103e 0x30405087710f46 0x1f3401286b702d6) (w 0x20ac03d8400804b 0x14fc18e85fd006a 0x40c40181ed0256 0xb600683bd096e)) (q (w 0x9604480250c61 0x109c35b82b112a5 0x1dc43e680250f66 0xc443f440258142) (w 0x105c09e4025804a 0x60c2ea806b053a 0x1faa005c0d30016 0x27c3ac4025804a))))) (q (q (q (q (w 0x11ac18d40318002 0x11c200403588ce 0x42c09084f302a6 0xc3c02a40398786) (w 0x840048946807f 0x100c28e83bd07be 0x1ecc201841d006a 0x1fa420d86b7085a)) (q (w 0x9405087710062 0x4840df86308013 0x132416582128043 0x8a406f8856809b) (w 0xc940e68603036a 0x8c03a803f067e 0x16742d0881f0c16 0x8436b8161065a))) (q (q (w 0xe5c1d286970cbe 0x106c05e890b030a 0x174289878d0fba 0x1ecc214841f0192) (w 0x1fa40048187002e 0x1dc43d180890062 0x15f2010c0250142 0x6844b080e5010e)) (q (w 0x101c12f8557064a 0x1574165854708ee 0x13bc01180750992 0xcb42ce859b103e) (w 0x174289878d0fba 0x10a420f80c90f46 0x134201fc52d0a7a 0x7f411f80730442)))) (q (q (q (w 0x12e401f81610d2e 0x2b43f586d70756 0x84227846b08da 0x1ecc01887e90fae) (w 0x2240048187002e 0x2601280a10ee2 0x1d640dc82430021 0x1ec3eb81290a5a)) (q (w 0xb422485eb0f0e 0x1e343ee84b70206 0x166c2c3859d103e 0x1fac1de805d022a) (w 0x46c0334021801a 0x101c09781310342 0x167440f820705b6 0x142012c0c1022a))) (q (q (w 0x21540f281a900da 0x1a742f58037099e 0xef425b84d304c6 0xa2c006823f0a72) (w 0xe641d08697004a 0x11f43ac8397073a 0x8436b8459000e 0x1e343ee80090fd6)) (q (w 0x17408a85a50c86 0xf5a003c0c102d6 0xc2c14584e509ce 0x14540218431079e) (w 0x207c00480070f66 0x17408a859d0c56 0x1e8c22680c102d6 0x1f3404486b70ee2))))))))) (q (q (q (q (q (q (q (w 0x1dc448680078142 0xfda010c7cd089a 0x13cc27e807b00de 0x40c13188810876) (w 0x9600682b1096e 0x1dc40108409089a 0x1f3400e87cd000e 0xda41ae848c800f)) (q (w 0x624201810904c2 0x1a5c1f789568043 0x1414022891e805b 0x79201fc0470252) (w 0x341054043801a 0x11e0068306808b 0x57a02ac00d0531 0x34180405b801a))) (q (q (w 0x1ae00682dc80cf 0x40a036c00d052d 0x34061406f801a 0xd62118034801b) (w 0xa4053803b03f9 0xb2c23180828053 0x18c032808b011e 0x8c03a85490236)) (q (w 0x19c42d4812f0262 0x16742cd82db103e 0xa540608513021a 0xd40a7403b8a7a) (w 0x1f74004803b01ba 0x17401887e90f1a 0x1b5c31885390112 0x8434b815b019e)))) (q (q (q (w 0x1dc400b81870d6e 0xd63d187eb000e 0xb6401dc03f02b1 0x56c0ae86d708da) (w 0x1674242832d01ba 0x1fa400482950862 0x18c400387710062 0x1e8c01a87b30192)) (q (w 0x40401d403f8112 0x18c423682d90077 0x1dc401f86b7030e 0xe5c45b4063800e) (w 0xc8403d83471216 0x9dc03384010976 0x1960c3853905ee 0x1f5c04081bb0099))) (q (q (w 0x197c1bd82ff0c06 0x89402d823500be 0x1e343ee80bd00ca 0x13202fc3b50762) (w 0x180c11285c90102 0x21417b87d705fe 0xde40ee806100ce 0x2b41a383ab0972)) (q (w 0xedc1da805f08d6 0x8c03a83cf0516 0x18ac21885950c16 0xc2c187830d103e) (w 0x1aa42ce85a10b3e 0x2404c8161005a 0x1fa4289878d0fba 0x324318805d0062))))) (q (q (q (q (w 0x2243d180350f66 0x1dc401f86b7030e 0xb603186d7000e 0x212c033819d0031) (w 0xf3c14584e503de 0x32440f862b0862 0x8c26585568033 0x189c29685890aba)) (q (w 0x241bd84870fae 0x14f4289878d0fba 0x12e40398028809b 0xa611f83af030e) (w 0x157403384c70921 0x1f5c145852d03de 0x2b40c28347009a 0x3940a481470052))) (q (q (w 0x167433c8485065a 0x1a5c1d7823f0032 0x144c004853d005a 0x1c3b880310fd2) (w 0xd43d980c90c62 0xfc35b80890f46 0x2843f580630dae 0x2618786a8800f)) (q (w 0x1f0200cc007077d 0xd6003802d8986 0xfe2cd84e512c9 0x165a026c0070871) (w 0x91a02fc34d074a 0x197c0ab81f30056 0x442015c3ab0706 0x22402e8341007e)))) (q (q (q (w 0x1c3d187c10182 0xcfc1cf84c8807f 0x182c03a802304ae 0x168440f87fb0e0a) (w 0xc9c088859d0b36 0x165a011c05d0a26 0x18635b8441004e 0x1a5c01180b70056)) (q (w 0x1c3d187c10f1a 0x110402f87e90fae 0xebc03040238d6e 0x8e01f80890046) (w 0x1f043d1816d0111 0x1f3431480228057 0x5143b887eb0082 0x1f043eb804d0fd2))) (q (q (w 0x1fc3f54023800e 0x1f0421580c9084a 0x3cc3f94041800e 0x18ac3fd8819079e) (w 0x224242859d0b36 0xecc02087cd0c52 0x8c3d985150192 0x1c3d181450f82)) (q (w 0x67c32483e88047 0x101c2cd84e30342 0x1740b38059050a 0xe0a020c2950182) (w 0xda42fb8027804e 0x1adc020869706e6 0xc43f487dd0f1a 0x1f043eb83271032)))))) (q (q (q (q (q (w 0x1032020c7a3000e 0x17c013804d817a 0x18a404480410882 0x3740a280190f9a) (w 0x8c077875905b2 0x9e3b880070f82 0x114418980fd0111 0x1fec30587ef0fe2)) (q (w 0x1f74034861f0c46 0x1f041d980e301da 0x76c2504041800e 0x189c271864b0b12) (w 0x10b402580cb0862 0xecc0648515052a 0x1604246404b8856 0x12c35b8347009a))) (q (q (w 0x1f3431483490112 0x1f5c40c83270082 0x1e8c0a287dd0f1a 0x1d6416c80ed01ba) (w 0x1dc43e0802301de 0x1c01384050f66 0xe4c046800c8047 0xf041798067008e)) (q (w 0x147401483e303fe 0xcc40c2800b030e 0x1a5c08880b70882 0x18bc18581610b4a) (w 0x1184433860707e6 0x112c3d9832700ba 0x18c401f86b70f46 0x643e680310fd2)))) (q (q (q (w 0x8c36b80e90112 0x1fac3b880070f82 0x166c02b400b8fae 0x2c11f86970176) (w 0x1b5c07487710fae 0x1e8c00387c10046 0x222401a40078112 0xbb441e4007800e)) (q (w 0x14003400b80b6 0x36236803a800f 0xf2a007c449001d 0x143f4401980d6) (w 0x7c02487cc8047 0x1b5a00fc023000a 0x13c2f084011056 0x133c3ac84d30372))) (q (q (w 0xf640d3804304f6 0x13ec03d816b0716 0x1f5c00786b709e6 0xfd434e80ab09e2) (w 0x12dc03782630fd6 0x1e8c02e8191077a 0x1400380310f9a 0x3e00f80890046)) (q (w 0x3c00fc0050059 0x1c151869c801f 0x9e00287ea8047 0xa60028889001d) (w 0x1f34016c4a7001d 0x1c00286b70152 0xb6002802c8063 0x15d4040832b0079))))) (q (q (q (q (w 0x2e405f82bf0b5a 0x179c2de85a3021a 0x56c07388530bca 0x8400b86d70d2e) (w 0x174135864f019e 0x158c3b880070372 0x22400787eb0f46 0x1f0401687cd0062)) (q (w 0x3e00287d7000a 0x224007816d0fad 0x10ba007c0050f46 0x1400787590052) (w 0x1024012400f800e 0x1dc4226800f0632 0x5e0028475003a 0x67404480110fad))) (q (q (w 0x1134003800f06de 0x5ac00e87710f46 0x1ecc00b86b70672 0x460028759001e) (w 0x9ea00bc0050f65 0x1c134401d800e 0x9600382aa8043 0x942014c007049d)) (q (w 0x1c0d3402d800e 0xd600381aa8063 0x2d201dc0070569 0x1c02a403d800e) (w 0x10600383a2807f 0x235a021c00707e1 0x1c15f4047800e 0x12e003806c8093)))) (q (q (q (w 0xc52026c00705d5 0x1c154404f800e 0x15e00382a080ab 0x4a019c0070065) (w 0x143e64007800e 0xb8c13f40138022 0xb842e9823080b3 0x7a40f780570b5e)) (q (w 0x154210819d008e 0x1a5c1c681c900a6 0x5842de85a30d6e 0x17842f285e702ba) (w 0x940a280e710a6 0x6e402e800f0f66 0x1402c87710f46 0x4e400340478112))) (q (q (w 0x17c01884bb00a2 0xe417b865f008a 0x9bc06e82410016 0x11b40bd805504da) (w 0x42c00d865e800f 0x35404984f50a02 0x14410780770936 0x89417b80450976)) (q (w 0x941c681c9033a 0x1e8c0dc805d001e 0x11b40bd803d00aa 0x108401a80208037) (w 0x2c01680dd1056 0x1c15e82f700b6 0x16e42df85870b46 0x14c401280550036))))))) (q (q (q (q (q (w 0x11b40dc87a300ba 0x59c0de829a800f 0x1924196838d0392 0x189c30f85a50b82) (w 0x9bc272824910e2 0x1e8c0dc805d0fba 0x2942d980488017 0x168c1e680eb061e)) (q (w 0x17942f3862b0b7a 0x12200dc05d0bc6 0x17442d681670012 0xe340e481e90b16) (w 0x121a004c1b900ba 0x21c407584e10122 0x16fc31586490b46 0xb1c00485bb0b72))) (q (q (w 0x10b400d800b0586 0x18a400386b70672 0x193c0dc80470dae 0x1fa428887dd0022) (w 0x1dc43d185310002 0x143d9808900b2 0x143eb8013001e 0xaa000c0050fd6)) (q (w 0x143eb8001000a 0x400287588003 0x1e00780168003 0x26013800509b1) (w 0xda005c06b0019 0x220400a84fd074a 0x12dc000853904c6 0x13442a8278801b)))) (q (q (q (w 0x14fc020821f099e 0x200c131804b09f6 0x4600085390052 0x4bc1bd830d09d9) (w 0x4420d8015079a 0x1a5c1d784d305ca 0x894113822b045e 0x1e3413583e708f2)) (q (w 0xb6c3d186b7096e 0xce4196859d0c56 0x401980070086 0xbc06a40118112) (w 0xff444080210027 0xba44b1828b033a 0x3c01282c10022 0x16f43d184b70052))) (q (q (w 0xcb42d185f50b42 0xcc00380430672 0x2a008c0890002 0x3434b803b02fe) (w 0x4040448225045e 0xff4009400b8002 0x76401d804f007e 0x258c0d7819d0032)) (q (w 0x4436b800b10ca 0x1e8c19685a10b7a 0x10c25b83390046 0xa400780050fd2) (w 0x2400380010066 0x1fac2b180270112 0xc3f54007800a 0x7a001c00f002e))))) (w 0x8b2004c563000e 0xe00380090006 0x4002801d0ee1 0x6))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h44 h64 h92 h114 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
  have u115 := (R u120 (R u116 (R u114 Z2674 114) 116) 120)
  have u124 := (R u120 (R u116 (R u114 Z2684 114) 116) 120)
  have u100 := (R u120 (R u116 (R u114 Z2685 114) 116) 120)
  have u84 := (R u120 (R u116 (R u114 Z2686 114) 116) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2611505 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1112 85),Z2222,Z3641⟩,⟨Z305,(R (R u92 (R (R Z1446 u76 76) u84 84) 92) u124 124),Z2474,(R Z3900 u84 84)⟩,⟨Z557,(R u37 (R u1 Z1678 1) 37),(R u121 Z2942 121),Z4007⟩,⟨Z813,(R u37 Z1961 37),Z3327,Z4085⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1171 85),Z2336,Z3708⟩,⟨Z379,Z1532,(R Z2618 u52 52),(R Z3943 u84 84)⟩,⟨Z648,Z1765,(R u121 Z2982 121),(R Z4025 u84 84)⟩,⟨Z897,Z2029,Z3436,(R Z4109 u100 100)⟩⟩,⟨⟨(R u65 Z117 65),Z1235,Z2368,Z3763⟩,⟨(R u12 Z471 12),Z1563,(R u120 Z2795 120),Z3964⟩,⟨Z721,(R (R Z1844 u44 44) u52 52),(R u121 Z3138 121),Z4048⟩,⟨Z979,(R u121 Z2100 121),Z3515,(R Z4130 u124 124)⟩⟩,⟨⟨Z247,(R Z1312 u28 28),Z2401,Z3858⟩,⟨(R u12 Z515 12),(R Z1605 u127 127),(R u57 Z2926 57),Z3983⟩,⟨(R u12 Z782 12),Z1905,(R u64 Z3267 64),Z4066⟩,⟨(R u85 Z1068 85),Z2167,Z3572,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1131 21),(R (R (R Z2275 u76 76) u100 100) u124 124),Z3653⟩,⟨(R Z326 u5 5),Z1496,(R Z2485 u128 128),Z3905⟩,⟨(R u12 Z566 12),(R u101 (R u65 Z1704 65) 101),Z2946,Z4013⟩,⟨Z823,(R u101 Z1986 101),Z3339,Z4092⟩⟩,⟨⟨(R u65 Z67 65),Z1188,Z2346,Z3716⟩,⟨Z404,Z1538,(R u37 (R u21 Z2719 21) 37),Z3948⟩,⟨(R Z670 u69 69),Z1774,(R u57 Z3002 57),(R Z4032 u84 84)⟩,⟨(R u114 Z928 114),(R u120 Z2047 120),Z3460,Z4114⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1248 57),Z2372,Z3784⟩,⟨(R u12 Z475 12),Z1572,Z2823,(R Z3969 u100 100)⟩,⟨Z731,(R u37 Z1885 37),Z3183,Z4052⟩,⟨(R (R Z1014 u28 28) u52 52),Z2135,Z3522,Z4135⟩⟩,⟨⟨(R Z272 u5 5),Z1339,Z2412,Z3863⟩,⟨(R u12 Z519 12),(R Z1627 u28 28),(R u121 Z2930 121),Z3987⟩,⟨(R u12 Z789 12),(R u37 Z1911 37),(R u64 Z3274 64),Z4070⟩,⟨(R u21 Z1077 21),Z2188,Z3579,(R Z4165 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1144 21),(R u37 Z2290 37),Z3661⟩,⟨Z335,Z1517,(R Z2511 u50 50),Z3909⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z1730,(R u57 Z2952 57),(R Z4017 u84 84)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1997 101),Z3372,Z4099⟩⟩,⟨⟨(R u65 Z71 65),(R Z1206 u56 56),Z2356,Z3742⟩,⟨(R u65 Z437 65),Z1542,(R u101 (R u85 Z2745 85) 101),Z3952⟩,⟨Z697,Z1788,(R u57 Z3012 57),Z4037⟩,⟨Z941,Z2064,Z3493,Z4119⟩⟩,⟨⟨Z151,(R u121 Z1268 121),Z2383,Z3792⟩,⟨Z502,Z1579,(R (R Z2858 u115 115) u127 127),(R Z3974 u115 115)⟩,⟨Z764,(R u101 Z1891 101),(R Z3206 u128 128),Z4056⟩,⟨(R u21 Z1048 21),(R Z2141 u44 44),Z3545,(R Z4140 u127 127)⟩⟩,⟨⟨Z287,(R Z1364 u28 28),Z2421,Z3874⟩,⟨Z531,(R u92 Z1643 92),(R u121 Z2934 121),(R Z3993 u100 100)⟩,⟨(R u12 Z795 12),(R u101 Z1937 101),(R u64 (R Z3290 u56 56) 64),(R Z4076 u124 124)⟩,⟨(R u21 Z1083 21),(R Z2194 u44 44),Z3610,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1166 85),Z2325,Z3670⟩,⟨Z353,Z1524,(R u114 Z2586 114),Z3916⟩,⟨Z621,Z1756,(R u121 Z2978 121),(R Z4021 u84 84)⟩,⟨(R u85 (R u65 Z873 65) 85),Z2016,Z3427,(R Z4103 u100 100)⟩⟩,⟨⟨(R u1 Z103 1),Z1222,Z2362,Z3753⟩,⟨(R u12 Z460 12),Z1546,(R u120 (R u114 Z2791 114) 120),Z3959⟩,⟨Z715,Z1822,(R u121 Z3041 121),Z4041⟩,⟨Z945,(R u57 Z2076 57),Z3508,Z4124⟩⟩,⟨⟨(R u12 Z159 12),Z1288,Z2392,Z3825⟩,⟨(R Z507 u76 76),Z1585,(R u57 Z2918 57),Z3979⟩,⟨Z775,(R u101 Z1896 101),(R u64 Z3221 64),(R Z4062 u124 124)⟩,⟨(R u85 Z1060 85),Z2161,Z3563,(R Z4152 u115 115)⟩⟩,⟨⟨Z293,Z1393,(R u64 Z2445 64),Z3882⟩,⟨Z551,Z1659,(R u121 Z2938 121),Z3998⟩,⟨Z806,Z1957,Z3321,(R Z4080 u100 100)⟩,⟨(R u85 Z1107 85),Z2218,Z3620,(R u85 Z1107 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1128,Z2250,Z3644⟩,⟨Z308,Z1447,(R Z2482 u128 128),Z3901⟩,⟨Z558,(R u101 (R u65 Z1692 65) 101),(R u121 Z2943 121),Z4008⟩,⟨Z817,(R u37 Z1969 37),Z3328,Z4086⟩⟩,⟨⟨(R u65 Z62 65),Z1180,Z2340,Z3712⟩,⟨Z400,Z1533,Z2700,Z3944⟩,⟨Z654,Z1770,Z2999,(R Z4028 u84 84)⟩,⟨(R Z906 u50 50),(R Z2035 u56 56),Z3437,(R (R Z4111 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z125 65),(R u57 Z1239 57),Z2369,Z3764⟩,⟨(R u12 Z472 12),Z1566,(R u114 Z2796 114),Z3965⟩,⟨Z723,(R u37 Z1873 37),(R u121 Z3150 121),(R Z4049 u127 127)⟩,⟨(R (R Z985 u84 84) u115 115),(R u121 Z2102 121),Z3517,Z4131⟩⟩,⟨⟨Z258,(R Z1314 u28 28),Z2402,Z3859⟩,⟨(R u12 Z516 12),Z1606,(R u57 Z2927 57),Z3984⟩,⟨(R u12 Z783 12),(R u37 Z1906 37),(R u64 Z3268 64),(R Z4067 u100 100)⟩,⟨(R u85 Z1069 85),Z2168,Z3574,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1133 21),(R u37 Z2278 37),Z3656⟩,⟨Z331,Z1500,(R Z2486 u128 128),(R Z3906 u100 100)⟩,⟨(R u12 Z567 12),Z1712,(R u57 Z2947 57),Z4014⟩,⟨(R Z824 u76 76),(R u101 Z1988 101),Z3340,Z4093⟩⟩,⟨⟨(R u65 Z68 65),Z1193,Z2347,Z3721⟩,⟨Z405,Z1539,(R u37 (R u21 Z2720 21) 37),(R Z3949 u100 100)⟩,⟨Z684,Z1775,(R u57 Z3003 57),(R (R Z4033 u84 84) u127 127)⟩,⟨(R u114 Z929 114),(R u120 Z2051 120),Z3470,Z4115⟩⟩,⟨⟨Z141,(R u57 Z1251 57),Z2374,Z3786⟩,⟨Z478,Z1573,Z2824,Z3970⟩,⟨Z734,(R u37 (R Z1888 u5 5) 37),Z3192,(R Z4053 u100 100)⟩,⟨(R (R Z1015 u28 28) u52 52),(R Z2138 u44 44),Z3524,Z4136⟩⟩,⟨⟨Z284,Z1341,Z2413,Z3864⟩,⟨(R u12 Z520 12),(R u92 Z1633 92),(R u121 Z2931 121),Z3988⟩,⟨(R u12 Z790 12),(R u101 Z1933 101),(R u64 Z3276 64),(R Z4072 u115 115)⟩,⟨(R u21 Z1078 21),(R Z2191 u44 44),Z3598,(R (R Z4166 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1154,(R u101 Z2304 101),Z3663⟩,⟨Z336,Z1518,(R u116 (R u114 Z2579 114) 116),Z3912⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),(R Z1735 u50 50),(R u57 Z2953 57),(R Z4018 u84 84)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1998 101),Z3384,Z4100⟩⟩,⟨⟨Z88,Z1216,Z2358,Z3747⟩,⟨(R u65 Z443 65),Z1543,(R u101 (R u85 Z2746 85) 101),(R Z3954 u115 115)⟩,⟨Z702,Z1809,(R u57 Z3013 57),(R Z4038 u100 100)⟩,⟨Z942,(R u57 Z2067 57),Z3495,(R Z4121 u124 124)⟩⟩,⟨⟨(R u12 Z155 12),(R u121 Z1271 121),Z2387,Z3810⟩,⟨Z503,Z1580,(R (R u120 Z2909 120) u128 128),Z3975⟩,⟨Z772,(R u101 Z1892 101),(R Z3207 u128 128),(R Z4058 u115 115)⟩,⟨(R u21 Z1052 21),(R Z2143 u44 44),Z3547,(R Z4148 u115 115)⟩⟩,⟨⟨Z288,(R Z1365 u28 28),Z2426,Z3875⟩,⟨Z532,Z1646,(R u121 Z2935 121),(R Z3994 u100 100)⟩,⟨(R u12 Z796 12),(R u101 Z1938 101),Z3317,Z4077⟩,⟨(R u85 Z1103 85),(R Z2195 u44 44),Z3613,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1167 85),Z2329,Z3689⟩,⟨Z373,Z1527,(R u114 Z2592 114),(R Z3917 u127 127)⟩,⟨Z622,(R u114 Z1757 114),(R u121 Z2979 121),(R (R Z4022 u84 84) u100 100)⟩,⟨(R u85 (R u65 Z875 65) 85),Z2018,Z3432,(R Z4104 u100 100)⟩⟩,⟨⟨(R u1 Z104 1),(R u120 Z1223 120),Z2365,Z3756⟩,⟨(R u12 Z462 12),Z1551,(R u120 (R u114 Z2792 114) 120),(R Z3960 u127 127)⟩,⟨Z718,(R (R Z1839 u44 44) u52 52),(R (R (R Z3076 u28 28) u44 44) u52 52),Z4044⟩,⟨Z946,(R u57 Z2080 57),Z3509,(R Z4126 u115 115)⟩⟩,⟨⟨Z160,(R Z1309 u28 28),Z2394,Z3830⟩,⟨(R Z509 u76 76),Z1587,(R u57 Z2921 57),(R Z3980 u127 127)⟩,⟨Z777,(R u101 Z1898 101),Z3231,Z4063⟩,⟨(R u85 Z1062 85),Z2164,Z3564,(R (R Z4153 u115 115) u127 127)⟩⟩,⟨⟨(R Z294 u69 69),(R u92 Z1421 92),(R u64 Z2451 64),Z3891⟩,⟨Z554,(R u37 (R u1 Z1666 1) 37),(R u121 Z2939 121),Z3999⟩,⟨Z807,Z1958,Z3322,Z4081⟩,⟨(R u85 Z1108 85),Z2219,Z3632,(R u85 Z1108 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1129,(R (R (R Z2273 u76 76) u100 100) u124 124),Z3651⟩,⟨Z309,(R u21 Z1449 21),Z2483,Z3902⟩,⟨(R Z559 u76 76),(R u101 (R u65 Z1698 65) 101),(R u121 Z2944 121),(R Z4011 u124 124)⟩,⟨Z818,(R u37 Z1972 37),Z3335,(R Z4089 u115 115)⟩⟩,⟨⟨(R u65 Z63 65),Z1182,Z2341,Z3713⟩,⟨Z401,Z1536,(R u37 (R u21 Z2710 21) 37),Z3945⟩,⟨(R Z666 u69 69),Z1771,(R u57 Z3000 57),(R Z4029 u84 84)⟩,⟨(R Z908 u50 50),(R u120 Z2045 120),Z3439,(R Z4112 u100 100)⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1242 57),Z2370,Z3773⟩,⟨(R u12 Z473 12),Z1570,(R u114 Z2797 114),Z3966⟩,⟨Z724,(R u37 Z1875 37),Z3158,Z4050⟩,⟨(R (R Z1011 u28 28) u52 52),(R u121 Z2106 121),Z3519,(R Z4132 u127 127)⟩⟩,⟨⟨Z262,(R u92 Z1328 92),Z2406,Z3861⟩,⟨(R u12 Z517 12),(R u64 Z1621 64),(R u57 Z2928 57),Z3985⟩,⟨(R u12 Z784 12),(R u37 Z1907 37),(R u64 Z3270 64),Z4068⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2169,Z3577,(R Z4160 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1140 21),(R u37 Z2284 37),Z3658⟩,⟨Z332,Z1506,(R Z2487 u128 128),Z3907⟩,⟨(R (R u12 Z586 12) u28 28),Z1723,(R u57 Z2949 57),(R Z4015 u127 127)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1995 101),Z3341,(R Z4097 u124 124)⟩⟩,⟨⟨(R u65 Z69 65),Z1194,Z2348,Z3722⟩,⟨(R u1 Z421 1),Z1540,(R u101 (R u85 Z2736 85) 101),Z3950⟩,⟨Z687,Z1782,(R u57 Z3010 57),Z4034⟩,⟨(R Z930 u84 84),Z2052,Z3488,(R Z4117 u115 115)⟩⟩,⟨⟨(R u12 Z149 12),Z1256,Z2375,Z3789⟩,⟨Z491,Z1574,(R Z2830 u56 56),Z3971⟩,⟨Z747,(R u101 Z1889 101),Z3204,Z4054⟩,⟨(R u21 Z1044 21),(R Z2139 u44 44),Z3525,(R Z4138 u124 124)⟩⟩,⟨⟨Z285,(R Z1362 u28 28),Z2415,Z3866⟩,⟨(R u12 Z521 12),(R u92 Z1637 92),(R u121 Z2932 121),Z3991⟩,⟨Z792,(R u101 Z1934 101),(R u64 Z3277 64),Z4073⟩,⟨(R u21 Z1081 21),(R Z2192 u44 44),Z3603,(R Z4167 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1156 85),(R u101 Z2311 101),Z3665⟩,⟨(R Z349 u69 69),Z1519,(R u116 (R u114 Z2580 114) 116),Z3913⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),(R Z1737 u50 50),(R u57 Z2956 57),(R Z4019 u84 84)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z2000 101),Z3395,(R Z4101 u127 127)⟩⟩,⟨⟨(R u1 Z92 1),(R u120 Z1217 120),Z2359,Z3749⟩,⟨Z455,Z1544,(R (R Z2776 u50 50) u56 56),Z3955⟩,⟨Z705,(R (R Z1814 u100 100) u115 115),(R u57 Z3014 57),Z4039⟩,⟨Z943,(R u57 Z2070 57),Z3496,Z4122⟩⟩,⟨⟨(R u12 Z156 12),(R u121 Z1274 121),Z2388,Z3816⟩,⟨Z504,Z1582,(R u57 Z2914 57),Z3976⟩,⟨Z773,(R u101 Z1894 101),(R Z3208 u128 128),Z4059⟩,⟨(R u21 Z1057 21),Z2156,Z3559,(R Z4149 u115 115)⟩⟩,⟨⟨Z289,(R Z1366 u28 28),Z2435,Z3880⟩,⟨Z538,(R u92 Z1649 92),(R u121 Z2936 121),Z3995⟩,⟨Z801,(R u101 Z1940 101),Z3318,(R Z4078 u127 127)⟩,⟨(R u85 Z1105 85),Z2203,Z3618,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1168 85),Z2330,Z3690⟩,⟨Z375,Z1529,(R Z2615 u52 52),Z3941⟩,⟨Z645,(R u114 Z1758 114),(R u121 (R u114 Z2980 114) 121),(R Z4023 u84 84)⟩,⟨Z883,Z2022,Z3433,(R Z4105 u100 100)⟩⟩,⟨⟨Z113,(R u120 Z1224 120),Z2366,Z3757⟩,⟨(R u12 Z463 12),Z1553,(R u120 Z2793 120),Z3962⟩,⟨Z719,(R (R Z1842 u44 44) u52 52),(R u57 Z3106 57),Z4045⟩,⟨Z954,(R u121 Z2093 121),Z3512,Z4127⟩⟩,⟨⟨(R u12 Z161 12),(R Z1310 u28 28),Z2395,Z3833⟩,⟨Z512,Z1591,(R u57 Z2922 57),(R Z3981 u84 84)⟩,⟨(R u12 Z778 12),(R u101 Z1901 101),Z3237,(R Z4064 u127 127)⟩,⟨(R u85 Z1064 85),Z2165,Z3569,(R Z4156 u124 124)⟩⟩,⟨⟨(R Z296 u69 69),(R (R u92 (R (R Z1444 u76 76) u84 84) 92) u124 124),(R Z2457 u44 44),Z3896⟩,⟨Z555,(R u37 (R u1 Z1672 1) 37),(R u121 Z2940 121),Z4000⟩,⟨Z811,(R u37 Z1959 37),Z3323,Z4082⟩,⟨(R u85 Z1110 85),Z2220,Z3635,(R u85 Z1110 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1130 21),(R (R (R Z2274 u76 76) u100 100) u124 124),Z3652⟩,⟨Z318,(R u85 Z1487 85),(R Z2484 u128 128),Z3903⟩,⟨(R Z560 u76 76),(R u101 (R u65 Z1703 65) 101),(R u121 Z2945 121),(R Z4012 u124 124)⟩,⟨Z819,(R u101 Z1985 101),Z3337,(R Z4090 u115 115)⟩⟩,⟨⟨(R u65 Z66 65),Z1187,Z2342,Z3715⟩,⟨Z403,Z1537,(R u37 (R u21 Z2716 21) 37),Z3946⟩,⟨(R Z669 u69 69),Z1773,(R u57 Z3001 57),(R (R Z4031 u84 84) u124 124)⟩,⟨(R u114 Z927 114),Z2046,Z3452,(R (R Z4113 u100 100) u127 127)⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z1245 57),Z2371,Z3774⟩,⟨(R u12 Z474 12),Z1571,Z2806,Z3968⟩,⟨Z730,(R u37 Z1879 37),(R u64 Z3174 64),Z4051⟩,⟨(R (R Z1013 u28 28) u52 52),Z2117,Z3521,(R Z4134 u115 115)⟩⟩,⟨⟨(R Z270 u5 5),Z1331,Z2409,Z3862⟩,⟨(R u12 Z518 12),(R u64 Z1626 64),(R u57 Z2929 57),Z3986⟩,⟨(R u12 Z788 12),(R u37 Z1910 37),(R u64 Z3271 64),Z4069⟩,⟨Z1076,Z2170,Z3578,(R Z4161 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1141 21),(R u37 Z2287 37),Z3660⟩,⟨Z334,Z1507,Z2488,Z3908⟩,⟨(R (R (R u12 Z588 12) u28 28) u44 44),Z1727,(R u57 Z2950 57),(R Z4016 u127 127)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1996 101),Z3347,(R Z4098 u124 124)⟩⟩,⟨⟨(R u65 Z70 65),Z1199,Z2353,Z3724⟩,⟨(R u65 Z434 65),Z1541,(R u101 (R u85 Z2742 85) 101),Z3951⟩,⟨Z694,Z1785,(R u57 Z3011 57),Z4035⟩,⟨Z936,(R u120 Z2057 120),Z3491,Z4118⟩⟩,⟨⟨(R u12 Z150 12),(R u121 Z1265 121),Z2382,Z3791⟩,⟨Z492,Z1577,(R u120 Z2842 120),Z3972⟩,⟨Z749,(R u101 Z1890 101),(R Z3205 u128 128),Z4055⟩,⟨(R u21 Z1046 21),(R Z2140 u44 44),Z3539,Z4139⟩⟩,⟨⟨Z286,(R Z1363 u28 28),Z2417,Z3868⟩,⟨(R u12 Z522 12),(R u92 Z1638 92),(R u121 Z2933 121),Z3992⟩,⟨(R u12 Z794 12),(R u101 Z1936 101),(R u64 Z3283 64),Z4074⟩,⟨(R u21 Z1082 21),(R Z2193 u44 44),Z3608,(R u21 Z1082 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1157 85),(R u101 Z2317 101),Z3668⟩,⟨(R Z352 u69 69),Z1521,(R u116 (R u114 Z2583 114) 116),(R Z3915 u124 124)⟩,⟨Z619,(R u114 Z1755 114),(R u121 (R u114 Z2977 114) 121),(R Z4020 u84 84)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2011,Z3399,(R Z4102 u127 127)⟩⟩,⟨⟨(R u1 Z102 1),(R u120 Z1218 120),Z2361,Z3752⟩,⟨Z459,Z1545,(R u120 (R u114 Z2790 114) 120),(R Z3958 u124 124)⟩,⟨Z714,Z1819,(R u57 Z3015 57),Z4040⟩,⟨Z944,(R u57 Z2074 57),Z3500,(R Z4123 u127 127)⟩⟩,⟨⟨(R u12 Z158 12),(R u121 Z1277 121),Z2389,Z3823⟩,⟨(R Z506 u76 76),Z1584,(R u57 Z2917 57),(R Z3978 u124 124)⟩,⟨Z774,(R u101 Z1895 101),(R Z3210 u128 128),Z4060⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2158,Z3560,(R (R Z4151 u115 115) u124 124)⟩⟩,⟨⟨Z290,(R u92 Z1373 92),Z2439,Z3881⟩,⟨Z550,(R Z1656 u128 128),(R u121 Z2937 121),Z3996⟩,⟨Z805,(R u101 Z1941 101),Z3319,(R Z4079 u100 100)⟩,⟨(R u85 Z1106 85),Z2217,Z3619,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1170 85),Z2335,Z3707⟩,⟨Z376,Z1530,(R Z2616 u52 52),Z3942⟩,⟨Z647,(R Z1760 u100 100),(R u121 (R u114 Z2981 114) 121),(R Z4024 u84 84)⟩,⟨Z894,Z2024,Z3434,(R Z4108 u100 100)⟩⟩,⟨⟨(R u65 Z115 65),(R u120 Z1228 120),Z2367,Z3762⟩,⟨(R u12 Z470 12),Z1559,(R u120 Z2794 120),(R Z3963 u84 84)⟩,⟨Z720,(R (R Z1843 u44 44) u52 52),(R u121 Z3137 121),(R Z4047 u124 124)⟩,⟨Z962,(R u121 Z2096 121),Z3514,Z4128⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z1311 u28 28),Z2399,Z3854⟩,⟨(R u12 Z513 12),Z1596,(R u57 Z2925 57),(R Z3982 u84 84)⟩,⟨Z779,(R u101 (R Z1904 u69 69) 101),(R u64 Z3265 64),Z4065⟩,⟨(R u85 Z1066 85),Z2166,Z3570,(R Z4157 u124 124)⟩⟩,⟨⟨(R Z298 u69 69),(R (R u92 (R (R Z1445 u76 76) u84 84) 92) u124 124),Z2472,Z3899⟩,⟨Z556,(R u37 (R u1 Z1677 1) 37),(R u121 Z2941 121),(R Z4004 u115 115)⟩,⟨Z812,(R u37 Z1960 37),Z3325,Z4084⟩,⟨(R u85 Z1111 85),Z2221,Z3639,(R u85 Z1111 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
