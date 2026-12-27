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
private def s2612836 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 14295834821) (lf 8523800663) (lf 138555109113976)) (node (lf 3691241495) (lf 123709085556881) (lf 3375413) (lf 3691241495)) (node (lf 56628540153895) (lf 121510733455517) (lf 109961766567966) (lf 56628540153895)) (node (lf 12953510069) (lf 16712016041) (lf 117659958689846) (lf 12953510069))) (node (node (lf 11074183301) (lf 127008023109831) (lf 16980598971) (lf 11074183301)) (node (lf 981871590655615122) (lf 1098999269653364932) (lf 3391829) (lf 981871590655615122)) (node (lf 1053944579064430754) (lf 123710025195679) (lf 13422362659) (lf 1053944579064430754)) (node (lf 12550824091) (lf 1957999) (lf 13423370312) (lf 12550824091))) (node (node (lf 15944059559941) (lf 1695949) (lf 8523817057) (lf 15944059559941)) (node (lf 2214846493) (lf 8120885333) (lf 3449251) (lf 2214846493)) (node (lf 12953460909) (lf 15906709669) (lf 1032227) (lf 12953460909)) (node (lf 139100905971869) (lf 111830139851395718072385586) (lf 1597566) (lf 139100905971869))) (node (node (lf 3557007381) (lf 15906611405) (lf 3375385) (lf 3557007381)) (node (lf 811043) (lf 14832853203) (lf 10469269532) (lf 811043)) (node (lf 11363716799950764785684) (lf 57731273269289) (lf 12080144436) (lf 11363716799950764785684)) (node (lf 12953559217) (lf 8389566549) (lf 126458199326806) (lf 12953559217)))) (node (node (node (lf 1597573) (lf 13758931077) (lf 7986667575) (lf 1597573)) (node (lf 118208171532435) (lf 15101206673) (lf 3506485) (lf 118208171532435)) (node (lf 1384489) (lf 139103322218701) (lf 138549069316126) (lf 1384489)) (node (lf 16711606441) (lf 1941739) (lf 12214845494) (lf 16711606441))) (node (node (lf 79187223900077411688054791) (lf 8486430125394151096454) (lf 114852565098911132447113276) (lf 79187223900077411688054791)) (node (lf 85837127663781805736280084) (lf 9003002017000365523092) (lf 3490135) (lf 85837127663781805736280084)) (node (lf 15906250925) (lf 122609976598687) (lf 14362001443) (lf 15906250925)) (node (lf 68723570860085) (lf 131407143362735) (lf 14362894422) (lf 68723570860085))) (node (node (lf 25840603766799) (lf 1695939) (lf 8389599297) (lf 25840603766799)) (node (lf 2214830097) (lf 8120885321) (lf 3441021) (lf 2214830097)) (node (lf 7084346957107568115856) (lf 1062977070576468132) (lf 105564391079976) (lf 7084346957107568115856)) (node (lf 69823350956087) (lf 2007251) (lf 126457259802696) (lf 69823350956087))) (node (node (lf 46732801187861) (lf 14966989007) (lf 3440925) (lf 46732801187861)) (node (lf 1351717) (lf 16846151899) (lf 10469531676) (lf 1351717)) (node (lf 12685058197) (lf 15638257865) (lf 117659824472116) (lf 12685058197)) (node (lf 1597507) (lf 2040053) (lf 138552827412566) (lf 1597507)))) (node (node (node (lf 1335443) (lf 56630687899719) (lf 16577781975) (lf 1335443)) (node (lf 819742003734659206) (lf 14698586323) (lf 3473719) (lf 819742003734659206)) (node (lf 11342749833) (lf 121510330736797) (lf 12080021539) (lf 11342749833)) (node (lf 16711688361) (lf 1941613) (lf 116561118134336) (lf 16711688361))) (node (node (lf 1122313) (lf 114912455614601) (lf 1139548161054703804) (lf 1122313)) (node (lf 103914654638221) (lf 1108007568553951430) (lf 3359079) (lf 103914654638221)) (node (lf 15906218125) (lf 123709890896033) (lf 15435874339) (lf 15906218125)) (node (lf 68723570810909) (lf 130857723298000) (lf 15436636262) (lf 68723570810909))) (node (node (lf 10134659219) (lf 1925339) (lf 3187075) (lf 10134659219)) (node (lf 123705863954589) (lf 794709) (lf 10939924496) (lf 123705863954589)) (node (lf 12282405043) (lf 1892455) (lf 116559507521576) (lf 12282405043)) (node (lf 69823216607263) (lf 2023635) (lf 13422805064) (lf 69823216607263))) (node (node (lf 117110136348821) (lf 16040845519) (lf 3522847) (lf 117110136348821)) (node (lf 10773132750418740527108) (lf 9224371956933029675162) (lf 117658213859356) (lf 10773132750418740527108)) (node (lf 11437260579116744491030) (lf 136904835915977) (lf 136351522422836) (lf 11437260579116744491030)) (node (lf 811075) (lf 16980549845) (lf 138553498501216) (lf 811075)))) (node (node (node (lf 11074084997) (lf 113812943986823) (lf 136905708437736) (lf 11074084997)) (node (lf 32437673631771) (lf 14698569875) (lf 3547567) (lf 32437673631771)) (node (lf 1925293) (lf 1826911) (lf 12885426211) (lf 1925293)) (node (lf 136352328220840) (lf 1941677) (lf 136352327729216) (lf 136352328220840))) (node (node (lf 110512261111943) (lf 1044945627757707400) (lf 115457101795695841518534718) (lf 110512261111943)) (node (lf 88521357615255) (lf 1108007568553853078) (lf 3391859) (lf 88521357615255)) (node (lf 1450033) (lf 123709957996704) (lf 16643981347) (lf 1450033)) (node (lf 139101174472885) (lf 130857454665904) (lf 16644595832) (lf 139101174472885))) (node (node (lf 7748434236364146507923) (lf 14832771277) (lf 3416479) (lf 7748434236364146507923)) (node (lf 864779649745649808) (lf 794697) (lf 116557896908816) (lf 864779649745649808)) (node (lf 1482805) (lf 9076870068535266394310) (lf 138549740404776) (lf 1482805)) (node (lf 864796144030826654) (lf 2056371) (lf 136353669906516) (lf 864796144030826654))) (node (node (lf 954862087519248530) (lf 123709085573265) (lf 3457321) (lf 954862087519248530)) (node (lf 12148121765) (lf 123709890978005) (lf 92369580261406) (lf 12148121765)) (node (lf 11437512784544503480342) (lf 16712016073) (lf 12214362166) (lf 11437512784544503480342)) (node (lf 1859779) (lf 16443416757) (lf 16643981419) (lf 1859779))))) (node (node (node (node (lf 1106053) (lf 117111478853765) (lf 8523800631) (lf 16644030584)) (node (lf 3691175943) (lf 15101206729) (lf 3391797) (lf 3691175943)) (node (lf 56628540137479) (lf 123709890928845) (lf 116558836432926) (lf 56628540137479)) (node (lf 16711606453) (lf 15638012073) (lf 123157516910646) (lf 16711606453))) (node (node (lf 13221666949) (lf 118211393151111) (lf 16846119099) (lf 13221666949)) (node (lf 981886983952629915) (lf 990909030104334484) (lf 3490133) (lf 981886983952629915)) (node (lf 3288703013) (lf 123710025162959) (lf 13423108168) (lf 3288703013)) (node (lf 16845856923) (lf 16040911055) (lf 14227767363) (lf 16845856923))) (node (node (lf 42333143965709) (lf 1679555) (lf 8523817025) (lf 42333143965709)) (node (lf 18144022470673) (lf 712789) (lf 3187075) (lf 18144022470673)) (node (lf 12953460905) (lf 15637979301) (lf 1335422) (lf 12953460905)) (node (lf 139100905906333) (lf 2023669) (lf 116561655005256) (lf 139100905906333))) (node (node (lf 5704491029) (lf 15906480269) (lf 3408153) (lf 5704491029)) (node (lf 1351843) (lf 16846135515) (lf 10940022812) (lf 1351843)) (node (lf 11363716796102272647188) (lf 66527500509225) (lf 13087703092) (lf 11363716796102272647188)) (node (lf 12953559201) (lf 8389566517) (lf 14362173526) (lf 12953559201)))) (node (node (node (lf 1204359) (lf 14295801989) (lf 16712130791) (lf 1204359)) (node (lf 118209782145171) (lf 1728595) (lf 3522869) (lf 118209782145171)) (node (lf 10920940888539839889416) (lf 123709890863261) (lf 10604232734) (lf 10920940888539839889416)) (node (lf 12953493673) (lf 1958123) (lf 12885450816) (lf 12953493673))) (node (node (lf 10134560903) (lf 8486466157489704943750) (lf 139105067049149) (lf 10134560903)) (node (lf 85837127663781805736230924) (lf 1098999269653250196) (lf 3539287) (lf 85837127663781805736230924)) (node (lf 12684992677) (lf 1843297) (lf 14362632278) (lf 12684992677)) (node (lf 35738221977629) (lf 1076488969238724782) (lf 15033172035) (lf 35738221977629))) (node (node (lf 43432789811215) (lf 1794255) (lf 8389402689) (lf 43432789811215)) (node (lf 4362346525) (lf 712777) (lf 3539325) (lf 4362346525)) (node (lf 1466419) (lf 1099005867595432100) (lf 11274838056) (lf 1466419)) (node (lf 69823216705591) (lf 2007219) (lf 15772221512) (lf 69823216705591))) (node (node (lf 117108525670547) (lf 16040730831) (lf 3490077) (lf 117108525670547)) (node (lf 29140078370853) (lf 14967070875) (lf 13087506460) (lf 29140078370853)) (node (lf 12148056213) (lf 15638257833) (lf 123157382692916) (lf 12148056213)) (node (lf 565315) (lf 16712114389) (lf 14362329174) (lf 565315)))) (node (node (node (lf 1597587) (lf 56629748359175) (lf 16577781943) (lf 1597587)) (node (lf 1261025489326342152) (lf 14295916691) (lf 3506487) (lf 1261025489326342152)) (node (lf 15637749925) (lf 139103053717661) (lf 12080930868) (lf 15637749925)) (node (lf 105565331554472) (lf 1639370194860736556) (lf 117660629778496) (lf 105565331554472))) (node (node (lf 1140924421) (lf 1044949476249747652) (lf 1139548161054572732) (lf 1140924421)) (node (lf 8117414157133615890572) (lf 999917328870719638) (lf 3457383) (lf 8117414157133615890572)) (node (lf 16040468655) (lf 123709958095056) (lf 15436374118) (lf 16040468655)) (node (lf 139101174472891) (lf 130857723297968) (lf 1925187) (lf 139101174472891))) (node (node (lf 10403094675) (lf 1053962173398220994) (lf 3227907) (lf 10403094675)) (node (lf 123708011454623) (lf 696393) (lf 9664225296) (lf 123708011454623)) (node (lf 12550840499) (lf 108203214755541699262988326) (lf 117659019165736) (lf 12550840499)) (node (lf 106115691405471) (lf 2023603) (lf 117661971955796) (lf 106115691405471))) (node (node (lf 117110136283269) (lf 123709085573321) (lf 3178789) (lf 117110136283269)) (node (lf 11611218085) (lf 1810525) (lf 136349911810076) (lf 11611218085)) (node (lf 11437512784544503578662) (lf 2040041) (lf 138550545711156) (lf 11437512784544503578662)) (node (lf 1614019) (lf 16980549813) (lf 15033417824) (lf 1614019)))) (node (node (node (lf 13221568645) (lf 127008023060679) (lf 2056315) (lf 13221568645)) (node (lf 50029859676187) (lf 8043744303020015894674) (lf 3162443) (lf 50029859676187)) (node (lf 1532079) (lf 69825364418591) (lf 12886237248) (lf 1532079)) (node (lf 12685107355) (lf 16980484301) (lf 138551351017536) (lf 12685107355))) (node (node (lf 110512261111941) (lf 1044949476249747592) (lf 8523849849) (lf 110512261111941)) (node (lf 122606352326811) (lf 9076798001593970114710) (lf 3506547) (lf 122606352326811)) (node (lf 11879702697) (lf 123709823778976) (lf 16644333688) (lf 11879702697)) (node (lf 139101174472877) (lf 129757943038128) (lf 16912449603) (lf 139101174472877))) (node (node (lf 1220629) (lf 15906513101) (lf 3514795) (lf 1220629)) (node (lf 303139) (lf 991329) (lf 117657408552976) (lf 303139)) (node (lf 33538661720085) (lf 9076870068535266394278) (lf 11275321384) (lf 33538661720085)) (node (lf 1581121) (lf 1859795) (lf 138552693194836) (lf 1581121))) (node (node (lf 954862087519248516) (lf 123709085556937) (lf 3162411) (lf 954862087519248516)) (node (lf 12148056197) (lf 139103322218715) (lf 98966650126366) (lf 12148056197)) (node (lf 12819292327) (lf 16712016041) (lf 13087719478) (lf 12819292327)) (node (lf 1613893) (lf 2023543) (lf 16644923512) (lf 1613893))))) (node (node (node (node (lf 1204357) (lf 13490495621) (lf 7986798679) (lf 16912466044)) (node (lf 5838921751) (lf 123709085524113) (lf 3424565) (lf 5838921751)) (node (lf 127005875364007) (lf 139103322218709) (lf 117658348077086) (lf 127005875364007)) (node (lf 12953510057) (lf 136904835670185) (lf 136351656640566) (lf 12953510057))) (node (node (lf 13221798021) (lf 127008023044231) (lf 2072701) (lf 13221798021)) (node (lf 981886983818403986) (lf 1098999269653364884) (lf 3539285) (lf 981886983818403986)) (node (lf 4094009381) (lf 123710025162911) (lf 14227767331) (lf 4094009381)) (node (lf 9224227824150620029082) (lf 16040911023) (lf 14228676692) (lf 9224227824150620029082))) (node (node (lf 918828892453732493) (lf 1794253) (lf 8523620417) (lf 918828892453732493)) (node (lf 2214846481) (lf 6510272585) (lf 3391869) (lf 2214846481)) (node (lf 11879653521) (lf 1099008067021586628) (lf 98967321215016) (lf 11879653521)) (node (lf 7084401006900703232156) (lf 2056437) (lf 117661166649416) (lf 7084401006900703232156))) (node (node (lf 3556941829) (lf 8707854109071898083468) (lf 3490073) (lf 3556941829)) (node (lf 1368227) (lf 14832853147) (lf 92369446043676) (lf 1368227)) (node (lf 11363716799950764670996) (lf 1908967) (lf 109963242962996) (lf 11363716799950764670996)) (node (lf 12953460897) (lf 7852433461) (lf 15772336214) (lf 12953460897)))) (node (node (node (lf 1335431) (lf 7822338331541218279556) (lf 16712130775) (lf 1335431)) (node (lf 118208171532423) (lf 5839167571) (lf 3359031) (lf 118208171532423)) (node (lf 10920940892388331929608) (lf 139103322218653) (lf 11274616867) (lf 10920940892388331929608)) (node (lf 16711688373) (lf 1925347) (lf 13087801408) (lf 16711688373))) (node (node (lf 13355786375) (lf 1646665) (lf 139104127525053) (lf 13355786375)) (node (lf 121506840682651) (lf 1761367) (lf 3318163) (lf 121506840682651)) (node (lf 15906218149) (lf 794717) (lf 15033172003) (lf 15906218149)) (node (lf 68723839311925) (lf 16040960209) (lf 15033983072) (lf 68723839311925))) (node (node (lf 113811198828687) (lf 1925327) (lf 8120967233) (lf 113811198828687)) (node (lf 4362346513) (lf 991319) (lf 3383707) (lf 4362346513)) (node (lf 3691421747) (lf 1099008066618687652) (lf 13087604776) (lf 3691421747)) (node (lf 69823216672815) (lf 2056439) (lf 136352864600136) (lf 69823216672815))) (node (node (lf 117110136283283) (lf 14966972615) (lf 3359007) (lf 117110136283283)) (node (lf 29139809902597) (lf 14698569883) (lf 109961632350236) (lf 29139809902597)) (node (lf 9002857884217955877012) (lf 16712016103) (lf 126455917625396) (lf 9002857884217955877012)) (node (lf 581699) (lf 16712114357) (lf 15772418144) (lf 581699)))) (node (node (node (lf 873787397950718084) (lf 118211393167559) (lf 16577650871) (lf 873787397950718084)) (node (lf 1269787) (lf 14698602707) (lf 3522871) (lf 1269787)) (node (lf 10994736881380318609442) (lf 139103053652125) (lf 12214255651) (lf 10994736881380318609442)) (node (lf 136351657132200) (lf 2072813) (lf 123158187999296) (lf 136351657132200))) (node (node (lf 2751602697) (lf 936859236700815496) (lf 1139548160517701820) (lf 2751602697)) (node (lf 86441664369572614550798358) (lf 1108007568553951382) (lf 3178861) (lf 86441664369572614550798358)) (node (lf 16040583343) (lf 123709958095008) (lf 1335403) (lf 16040583343)) (node (lf 139100906021045) (lf 1071986469257216176) (lf 1597547) (lf 139100906021045))) (node (node (lf 10403111059) (lf 1679437) (lf 3252619) (lf 10403111059)) (node (lf 123708011454621) (lf 991317) (lf 13087408144) (lf 123708011454621)) (node (lf 12148170899) (lf 131407277777095) (lf 123156577386536) (lf 12148170899)) (node (lf 106115691307167) (lf 2056419) (lf 123159530176596) (lf 106115691307167))) (node (node (lf 810733704834072708) (lf 14027448521) (lf 3375401) (lf 810733704834072708)) (node (lf 12148088997) (lf 53332555767837) (lf 10470015004) (lf 12148088997)) (node (lf 11437512784544503578646) (lf 1908937) (lf 12080627764) (lf 11437512784544503578646)) (node (lf 1630403) (lf 2007253) (lf 136354877866086) (lf 1630403)))) (node (node (node (lf 11074117765) (lf 118210990497927) (lf 8523849851) (lf 11074117765)) (node (lf 87421711769747) (lf 1744981) (lf 3293515) (lf 87421711769747)) (node (lf 1925295) (lf 69825364353055) (lf 1335363) (lf 1925295)) (node (lf 16845873339) (lf 16980484301) (lf 12885934144) (lf 16845873339))) (node (node (lf 110512261177481) (lf 1044949476249731208) (lf 8523849825) (lf 110512261177481)) (node (lf 8191210140627843072142) (lf 6510272597) (lf 3539315) (lf 8191210140627843072142)) (node (lf 12953460911) (lf 1892579) (lf 16912449571) (lf 12953460911)) (node (lf 139101174472861) (lf 958515) (lf 16913031292) (lf 139101174472861))) (node (node (lf 1946329107) (lf 14832738501) (lf 3547567) (lf 1946329107)) (node (lf 319523) (lf 991305) (lf 136349106503696) (lf 319523)) (node (lf 11363464594523139899412) (lf 9076843046387410583718) (lf 100067638165556) (lf 11363464594523139899412)) (node (lf 11806208975238779502624) (lf 9224480056518695862450) (lf 14228111444) (lf 11806208975238779502624))) (node (node (lf 1237015) (lf 14027432137) (lf 3244331) (lf 1237015)) (node (lf 6641602578041397330052) (lf 123709890977949) (lf 10603749406) (lf 6641602578041397330052)) (node (lf 12282290327) (lf 15638012073) (lf 109963377180726) (lf 12282290327)) (node (lf 117111747322053) (lf 8121147447) (lf 16913358972) (lf 117111747322053))))) (node (node (node (node (lf 1335429) (lf 14295867589) (lf 7986798647) (lf 1335429)) (node (lf 47832447049751) (lf 14027399313) (lf 3473717) (lf 47832447049751)) (node (lf 127005875298439) (lf 123709890928797) (lf 136350046027806) (lf 127005875298439)) (node (lf 16711688375) (lf 893035) (lf 138550679928886) (lf 16711688375))) (node (node (lf 7231862348606289805445) (lf 7896134315035445444742) (lf 8389615677) (lf 7231862348606289805445)) (node (lf 981886983952621714) (lf 1098995421161226388) (lf 3473751) (lf 981886983952621714)) (node (lf 11879686309) (lf 123710025097375) (lf 14228414548) (lf 11879686309)) (node (lf 1548349) (lf 16040714415) (lf 14362001475) (lf 1548349))) (node (node (lf 17043571204103) (lf 1925325) (lf 8389599329) (lf 17043571204103)) (node (lf 4362346527) (lf 794711) (lf 3416479) (lf 4362346527)) (node (lf 12953460881) (lf 1099008067021586596) (lf 100066832859176) (lf 12953460881)) (node (lf 35738356211743) (lf 2007267) (lf 123158724870216) (lf 35738356211743))) (node (node (lf 5704687637) (lf 14027448519) (lf 3391773) (lf 5704687637)) (node (lf 1859747) (lf 14967070931) (lf 105563585773596) (lf 1859747)) (node (lf 12685058213) (lf 16712016103) (lf 116560312827956) (lf 12685058213)) (node (lf 869299194305052832) (lf 16980582645) (lf 136353804124246) (lf 869299194305052832)))) (node (node (node (lf 1597575) (lf 1630279) (lf 16712130743) (lf 1597575)) (node (lf 118209782145159) (lf 14430150867) (lf 3408183) (lf 118209782145159)) (node (lf 97318121808009) (lf 139103053717709) (lf 11275624488) (lf 97318121808009)) (node (lf 16711590057) (lf 2056427) (lf 109964048269376) (lf 16711590057))) (node (node (lf 13355901063) (lf 114912455614661) (lf 1139548161054703836) (lf 13355901063)) (node (lf 103914654638229) (lf 103367511432038389123694614) (lf 3514795) (lf 103914654638229)) (node (lf 15906349229) (lf 123710025212065) (lf 15033720928) (lf 15906349229)) (node (lf 68723570810925) (lf 15906709713) (lf 15435874371) (lf 68723570810925))) (node (node (lf 97317584773257) (lf 1794243) (lf 3162371) (lf 97317584773257)) (node (lf 106113677910173) (lf 6510256201) (lf 3539327) (lf 106113677910173)) (node (lf 3959857203) (lf 1099008067021340836) (lf 109962437656616) (lf 3959857203)) (node (lf 69823216672799) (lf 2023651) (lf 138551887888456) (lf 69823216672799))) (node (node (lf 117108525670533) (lf 16040714439) (lf 3490079) (lf 117108525670533)) (node (lf 10773096719422698307588) (lf 16846119067) (lf 116558702215196) (lf 10773096719422698307588)) (node (lf 1499191) (lf 15638257865) (lf 15772057652) (lf 1499191)) (node (lf 680003) (lf 2072821) (lf 136354475212896) (lf 680003)))) (node (node (node (lf 10000343173) (lf 127007486189767) (lf 2039929) (lf 10000343173)) (node (lf 17044376608787) (lf 14430134419) (lf 3408193) (lf 17044376608787)) (node (lf 1433773) (lf 9298167940976811278492) (lf 12215148598) (lf 1433773)) (node (lf 136352328237224) (lf 1941709) (lf 15772155968) (lf 136352328237224))) (node (node (lf 4899282953) (lf 8560226109437932765320) (lf 1139544861982818492) (lf 4899282953)) (node (lf 86441664369572614550765582) (lf 1108003719927611542) (lf 3482023) (lf 86441664369572614550765582)) (node (lf 16040452239) (lf 1013431976714698912) (lf 1925283) (lf 16040452239)) (node (lf 139100906021021) (lf 130857723101360) (lf 16643981379) (lf 139100906021021))) (node (node (lf 14161240211) (lf 14027432133) (lf 3293443) (lf 14161240211)) (node (lf 123708011454609) (lf 8120967241) (lf 109960827043856) (lf 123708011454609)) (node (lf 12550856883) (lf 131407143297191) (lf 136350717116456) (lf 12550856883)) (node (lf 864796144299327646) (lf 2056403) (lf 15772319828) (lf 864796144299327646))) (node (node (lf 954848892909928580) (lf 15101206735) (lf 3408169) (lf 954848892909928580)) (node (lf 11342749829) (lf 68725718556701) (lf 10940039198) (lf 11342749829)) (node (lf 11437512780695877238806) (lf 1908905) (lf 105565330604086) (lf 11437512780695877238806)) (node (lf 1728707) (lf 2007221) (lf 15436071014) (lf 1728707)))) (node (node (node (lf 13221601413) (lf 127007083520135) (lf 16980599003) (lf 13221601413)) (node (lf 837756402579759250) (lf 102762974726246480931749908) (lf 3375445) (lf 837756402579759250)) (node (lf 1925307) (lf 123710025195735) (lf 1597603) (lf 1925307)) (node (lf 16845889723) (lf 16980484269) (lf 13422362691) (lf 16845889723))) (node (node (lf 756683911430455428) (lf 12175328519692063703106) (lf 8523849793) (lf 756683911430455428)) (node (lf 1318945) (lf 5839167561) (lf 3252619) (lf 1318945)) (node (lf 11879686313) (lf 15906709701) (lf 16912769148) (lf 11879686313)) (node (lf 139100905971885) (lf 974899) (lf 1032259) (lf 139100905971885))) (node (node (lf 1946329093) (lf 15906480325) (lf 3490055) (lf 1946329093)) (node (lf 417827) (lf 14967087323) (lf 9664708624) (lf 417827)) (node (lf 11363716799950764785700) (lf 1908841) (lf 105565196386356) (lf 11363716799950764785700)) (node (lf 12953575601) (lf 8121131061) (lf 123159664394326) (lf 12953575601))) (node (node (lf 3691175955) (lf 15101206733) (lf 3309867) (lf 3691175955)) (node (lf 30239724216359) (lf 139103053766869) (lf 13087522846) (lf 30239724216359)) (node (lf 9076653868811560468630) (lf 16712016073) (lf 116560447045686) (lf 9076653868811560468630)) (node (lf 13758963909) (lf 8523800679) (lf 1925246) (lf 13758963909))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10d621b83c50869 0x5341f2806702c1 0x1236266848c886f 0x131c262460788c2) (w 0xd241e3834e898b 0x73407f81728693 0x11cc23e80ef022a 0x113c229845108aa)) (q (w 0x10ba077c4030002 0xc84129434f872a 0xf2415143c7864e 0x5340ba42a38556) (w 0xf4415c42ab810e 0xc8c10a82b38566 0x1cc10182a68573 0x182e03081608c13))) (q (q (w 0x10ba306c3e7085d 0x754090460f879a 0x131c23341d383a6 0x141c069859888cf) (w 0x130423446118bde 0x131c24b4469890a 0x184e1bf85d0892f 0x106230ac2830665)) (q (w 0xfac20c461787ce 0x121626084848c33 0x1282260c48d0901 0xe541a244a1898e) (w 0x77424b84828c37 0x1164241816283bb 0x187619282b4892f 0x8ea30fc1fd0541)))) (q (q (q (w 0x7f415146218506 0x18960a681628c47 0x5760b283bd02b9 0x15ca0b2c40d0bd5) (w 0x10d21dec3ed07ce 0x116c2354627872a 0xf9c1f885d888b7 0x11fc256849c88d7)) (q (w 0x10ca24ec115047e 0x18ae1f986298372 0xa92316c3c9056d 0xfcc219462f851e) (w 0xfc415246318382 0x131c24146338626 0x14ec2dc80148c6b 0x18de1cd84348b73))) (q (q (w 0x12bc2444639862a 0x133425844a38946 0x18ee1ca83b08963 0xcca31ec41f05e1) (w 0x11fc08a463f8612 0x1906172833488ff 0xeaa318c30d0c61 0x974129464384de)) (q (w 0xce419d826d05be 0x5d422c848e8c8b 0xf7c312814d0906 0x13fc00a445987fa) (w 0x1214264448389ee 0x13261888622890b 0xa8227bc201054d 0x7240b944ff840e))))) (q (q (q (q (w 0xabc22e84aa8c47 0x8041a54625892a 0x192621183dc8c8f 0x52325c3eb09ed) (w 0xa9415a802300a2 0xa3c17182e90542 0x11f425f845285c7 0x6fc09044bf8002)) (q (w 0xe741a241b5836a 0x5ce0a68172837f 0x70e0db81c30241 0xf7202cc15500b1) (w 0x12bc254464d82ae 0x193e1f484188953 0xec2328c3970689 0xaaa094c3b90252))) (q (q (w 0x112c2ce42ab8812 0x114c0004653887a 0xfa41a2445388aa 0x195621e855a88ab) (w 0xe4a324c2950c91 0x8fc24d8451096a 0x125622e8494847f 0x45222ec45d0915)) (q (w 0x11f408a448b897e 0x126e1ca834688fb 0x12fe1f2806702c5 0xd1a311c4030c45) (w 0x2040bc4657873e 0x113c00046598806 0x73c32c444f88a2 0x11e625b847888a3)))) (q (q (q (w 0x5c60bc83bf02e1 0x5e62c981870b01 0x19662c884450bb9 0xa9232dc14d02ed) (w 0xd2a32ec05b05e6 0x82c151465f8416 0x198e100823c8cc3 0xad2332c2010541)) (q (w 0x6841ee4667851e 0x13040b041a18346 0x19ae16185dc8cd3 0x19b61a5825f068d) (w 0x127604c809b0939 0xac2337c3230561 0x16e2338c295063e 0xd426b46738116))) (q (q (w 0xa0c11e4675806e 0x19e619e835a8cef 0x19ee184827b0675 0x158c2b783c709f5) (w 0x12ce25b84b2878f 0xce225bc3250671 0xcd22b7c2770646 0x127233ec31f05fa)) (q (w 0x124245449d8092 0x2dc04c8097008e 0xa9a024c0c3016a 0x128c14f40978686) (w 0x122e21d85fe8133 0x176a251c3950861 0x10fc2cc467f8876 0x1a0e21f86028d03)))))) (q (q (q (q (q (w 0xd32342c43b0b35 0x6741ee4687872a 0x1a2e34086028d13 0xa92346c2cb0b99) (w 0x7fc1a2468f860a 0x10ec2ba4691872e 0x6ec0d981208d27 0x1a5e21d85728d2b)) (q (w 0xd6234cc3ef0861 0x1264238469b867a 0x10bc1ea834c88e3 0xeae1c583aa8933) (w 0x8a2115c1f50455 0x7d4113422983ea 0xa6e0fb829a844f 0x3f2106c1f30419))) (q (q (w 0xe2c32140fd81c6 0x1a7620686188c87 0x3c21c9c3870725 0xfd432340f181b6) (w 0x195e1f786568c8f 0x126232fc3f50cbd 0x7cc322449987de 0xb8e12782e28c8b)) (q (w 0x2077c0db01dd 0x117c014400188ae 0x45623d81148053 0xf0222bc4b90781) (w 0x12ec1e0445f897a 0x11b6266846c8783 0x119222bc4c708ad 0x12bc2374465895e)))) (q (q (q (w 0xa6257802888df 0x208ac4c30229 0x92400a4001895a 0x7de0fb80148493) (w 0x520f9c1f30029 0x7a400a447b8b6a 0x7d60fa801483d3 0x520fcc1f90029)) (q (w 0x93c00a42438486 0x12b62a68014849f 0x52257c5a10029 0x163400a44b98b4a) (w 0x12f62de80148977 0x52261c5c10029 0x15ec00a44c78b52 0x15362d88014899b))) (q (q (w 0x522bdc5ad0029 0x135400a45638ac6 0x56275801489ab 0x94a009c01304a5) (w 0x2412944eb8a3e 0x3e00782528013 0x11ea129c53709d5 0x14740f4447b8a6a)) (q (w 0x7e607381f883d3 0x12ba256c50f0959 0x149c25c44af8a46 0x12ee28d84ba8973) (w 0x130a25ec53f0979 0x14ac26344c38a86 0x133628b84cc898f 0x15ea275c5330a99))))) (q (q (q (q (w 0x144c2b145178a5e 0x134626884d48a3f 0xb8a00ac4e30029 0xdd433142e3879a) (w 0x4c2dc44d58506 0x138e2fd8009001e 0x5d2299c41306b9 0x9fc1d84535892a)) (q (w 0x73c1554537872e 0xa0c1c1823a8a9b 0x112422186048ac7 0x163613b83328af7) (w 0x12c05a849d016d 0xb442ec404b816e 0x114e03f8452816f 0xd4a24ec3d7056d))) (q (q (w 0x1cc0f445a18202 0xc3c30f45a580da 0x3c00984ba8b53 0x3c26145ad8012) (w 0x114a2d8c5ff0012 0x2040ba44538106 0x11c623880b48b6b 0x19ca2dec3f90c11)) (q (w 0x88c00745c1811e 0x37406d810a8c13 0x19ce01b810a8cc7 0x6e40b683d90865) (w 0x940f9469f87e6 0x165c2d646a181c6 0x1a8e04081768b5b 0xd6a352c01303e9)))) (q (q (q (w 0x131a353c3a5020a 0x17940098009001e 0x10542e082b48bcb 0x1aae080810a8d53) (w 0x1a82356c4210861 0x4c2d846af801e 0x119404945b18bfe 0x482359c4930d63)) (q (w 0x1a920a0c141027a 0x7d2352c215043a 0xa3c2de46b580da 0x8ec00d82328d6f) (w 0x1ae603682a68037 0x23e10e808f0565 0x141235dc29703ed 0xb642e646bd8102))) (q (q (w 0x71c0ba46bf85b6 0x40c0bb46c18102 0x11fc23e800108a6 0x9bc1144001880e) (w 0x9cc19c410386aa 0x762229c32706ab 0x8aa0ebc1d70236 0xfac15341d984da)) (q (w 0x11fe21f855a88fb 0xd3a361c3050545 0x1b1e20f86c587de 0xd2a364c3970775) (w 0xd1a365c3c3079e 0xd1a366c39901f2 0x80415146cf867a 0x1b4e14782a08da3))))))) (q (q (q (q (q (q (w 0x10d236ac0950151 0xa0c1dd46d7860a 0x1b6e13983328db3 0xa0c19c46dd8646) (w 0xfa419e83dc8dbf 0x1b8e0e485be8dc3 0xbac17680550569 0xb442d546e5881a)) (q (w 0x8c15246e7866a 0x1bae1f586e98542 0x24405c86e70b46 0xbb437281e9056a) (w 0x1b9620682e505d6 0x1034373c3790831 0x1bbe21f85be8ddb 0x167a378c43d0b7d))) (q (q (w 0x168a379c5a70596 0xb9430a46f58586 0xb1c2d546f785d6 0x169c37986f70df3) (w 0x6342b046e58dca 0x1bde22085be8de7 0x16ec37dc43b0b7d 0x1bec31585ba8dfb)) (q (w 0x16da315c2e505de 0x1d237dc6e50df6 0xa9415080530046 0x10cc0de82e505da) (w 0x16ec16a85a307e2 0x18ac17282ef0df6 0x16aa315c6e50b6e 0xbbc1a746fb8dee)))) (q (q (q (w 0xfbc2dd834f85ca 0x18ac2c584490b76 0xd62315c6e50b6e 0x13405e46e5842e) (w 0x11c623884aa8dff 0xcd2380c4430b7d 0x11c41574703864a 0x162a238c1ef03da)) (q (w 0x240f447058e02 0x1c2613b87078026 0x168a385c5b304b2 0xfbc251470d860a) (w 0x1c4603481608e1f 0x3f2389c3050df9 0x6f421a4715825a 0x73c2df4717872a))) (q (q (w 0x7c40f685a08e33 0x1c6e0de84328b43 0x1bea384c27f0e11 0x54c0aa80a50c62) (w 0xfcc315816d07b2 0x13dc2cf41538372 0x55616a82dd0b46 0x34c0e983270dfd)) (q (w 0x108405180130242 0x10d4218830d0612 0x1bec02a85b30a3a 0x3ec07c81e9072a) (w 0x18ac1f981b902a6 0x1adc2d341538dfa 0xb7416685a30b3e 0xa3c2d343d985aa))))) (q (q (q (q (w 0xb5416681550b46 0x14c1ec81e882ab 0xb542d1415382a6 0x18c61ca86d707b3) (w 0x4dc1bb85370025 0x34c05e8195009a 0x28c02a81d3064a 0x6f40dd8695014a)) (q (w 0x10ec2dd86310336 0x105c2d9851d0b7e 0x18ac37b85ab02a6 0x13416685a6809b) (w 0x14c03781e8809b 0x4de29a84aa817b 0x1a3a026c04d0e09 0x11142df415387e2))) (q (q (w 0x2f410586c28a6b 0xf5c219819b014a 0x7a41f383050dd6 0x18c629a85aa8a6f) (w 0x14d42c545378a6e 0x1ade1b984188a6b 0xcec193825b0011 0xb0c38185a68d87)) (q (w 0x29c05280d1061a 0x1b0c19a46eb8336 0x108405380d10d87 0x16cc18684350866) (w 0xce2068c6eb07ce 0x167a37fc3270e16 0xb0c2d382b905a6 0xc2400486ff0172)))) (q (q (q (w 0x29405081a30866 0x14d42d586eb01a2 0x18ac2d985370b46 0x7a402685b707ce) (w 0x16cc36140b98b16 0x34621080a703d2 0x2f4059801f0551 0x2ce16885a2803f)) (q (w 0x33c06885ab003e 0x10cc1eb8421014e 0x6f40f483e7086a 0xc4c05985aa803f) (w 0x2e4315801f061a 0xce200fc04d0b6e 0xf9c25140b384f2 0x2940cd81a30173))) (q (q (w 0x1342db862b003e 0x2f620682b4803f 0x3460b084690151 0x68e161868f0b45) (w 0x7a6029805707ce 0x4c234c3090c6d 0x7a42d382b50646 0x7a602a80570b66)) (q (w 0x16fc0f484450b55 0xb1c0d185aa83d3 0xc3c31741a387ce 0x4c16885a30947) (w 0xf9c2d982b50652 0x169c1e6861d0b56 0x15402b80a30346 0x16d229ac0530842)))))) (q (q (q (q (q (w 0xc4c3174537829a 0x123c22b83e50b46 0xf9c0f881ef0a6e 0x125415545b5829a) (w 0x21c18d82af0956 0x13f40e785b50b4e 0x6342b08535013a 0x16fc20181e90b16)) (q (w 0x7b405c83cd0836 0x58205cc05303de 0x7bc1f280690132 0x1874318409983d6) (w 0x128a0f4c40d0146 0x11bc24442ab87ce 0x2040638437016a 0x70427e8561038e))) (q (q (w 0xaac2d181e9013a 0xadc18c826d0026 0x14c04a85b3056a 0x66c0d3805500ae) (w 0xf9c347409d881a 0x169c16185a30c62 0x27602b8053013a 0x4a0e0c2f50131)) (q (w 0x168c05e82ab0652 0x103430e85ab0382 0x15840a681a30b4e 0x6f40dc84e90146) (w 0x69c0cd809d0b16 0x14c02b80550172 0x18ac2bc85b3003e 0x34200fc04d0b6e)))) (q (q (q (w 0x5341f181b100c2 0x7c37885ba80a7 0xd842d040558b56 0x10fc2c5409d880e) (w 0x2e62d987088147 0x16ea068c43f0b75 0xdb420c41a38dde 0x28a0f4c40b0383)) (q (w 0x14c051c561031a 0x2fc05682f309d2 0x14e04a83390666 0x7bc0f68085055d) (w 0xca60e785368557 0xaac2d3832509fa 0xf0422f84a9092a 0x7c40f7814d07c6))) (q (q (w 0x106e18c841d0806 0xf8c1e0445f8146 0x100c0f881ef029a 0x28e25480a3083a) (w 0x15e422f80b900a5 0x16ec02685b70c56 0x16ba00fc055003e 0x7c2df404d86ce)) (q (w 0xac401782b4803f 0x1362d0804c80a7 0x3c04682230565 0x2c18683090142) (w 0x7c6237849280ab 0x1062111c40d0c9d 0x117e1f383c1881a 0xd2a251c3730445))))) (q (q (q (q (w 0x71c2c544a9841a 0x102405f80d508e2 0xfa40e041c7810e 0xdc432744718816) (w 0x5a434745358816 0x10641e683d10866 0xd1a2dac30507ce 0x18ae218861d82ce)) (q (w 0xbac134827f001d 0x282318c3350676 0x25418c82eb038e 0xb2c2d341c789fa) (w 0x18c40e386148c6f 0x167c2d5800b0b66 0x16fa0e3c5a70c6e 0xce418c82af0146))) (q (q (w 0x2b42dd800f04e6 0xb94050830d0616 0x7bc2d981ed038e 0x167c2d584090016) (w 0x169c27e80870c6e 0xa0c20d83388147 0x10fc2c580d30de6 0xb0c2da85a2815b)) (q (w 0xcca318c37f038f 0x191405d82c30e1a 0x64c01c8563047a 0x76c00f85b30506) (w 0x28c05685bb0c62 0x169c2d586370b3e 0x2ee2bc801f0946 0x19ec00782eb0c81)))) (q (q (q (w 0x2ea318c0d308a6 0x16ec318858b06fe 0x167c05185b3015a 0x7c25185ab0c6e) (w 0x169a051c5bf0af2 0x28e05184a3058e 0x2b60a683e302c1 0x16a205dc3f509ed)) (q (w 0x29227bc28f07e2 0x8f22d4c42105de 0x1bdc2db463184ea 0xd3c05246418146) (w 0xc142d484330336 0x16ac00f800b07e2 0xb042d140a58c82 0x29605185b7014a))) (q (q (w 0xd3e05187010b6d 0xc341a787170b15 0x29632085ab014a 0xcdc15d825b0c11) (w 0xbbc0538325011a 0x2c1e683d70842 0x10cc1f883d8814f 0x6f421a80a70577)) (q (w 0x29e2d9830d01aa 0x28617583250141 0xaea175c0d30669 0x16a4175809f0336) (w 0x15204fc00b0142 0x29c050809f05ca 0x169c382800b0b66 0x7c05185b7014a)))))))) (q (q (q (q (q (q (q (w 0x5d200fc6410b56 0x58202ac0b503e2 0x7c37e409f829a 0x8d200fc0a30b6e) (w 0x6e431340a183fe 0x29600780b88147 0x1c1a053c2930549 0xe5435640b9801e)) (q (w 0x9dc2d980a48337 0x2e62d980b8814b 0x8cc01685a502a9 0xa0c1fb84d50402) (w 0xb742cf83d906ea 0xc7c19180b882ab 0xaee02981f483e3 0x262172c2010465))) (q (q (w 0x16ec04cc4e90362 0xbae17983090616 0x167a177c71307b1 0xbbc199827305ba) (w 0x21c312854c866f 0x13f42df85a7069f 0xcdc18c83270646 0x15841fe81ef03da)) (q (w 0x16ec1f884fe866f 0xc7c2df80b90876 0xbbc16685a7051e 0xff62bc8155066e) (w 0xa842a6c3d7085d 0x95e1f8825704b6 0x95c05c82910c79 0xcdc1fe83330dfa)))) (q (q (q (w 0x15e40aa82ef003e 0xdec20c415587b2 0x21409b425b881a 0xbbe0a681378556) (w 0xbbc2d3825b0325 0x76c2df84030392 0x15e40aa85b702b2 0xd4359425b8632)) (q (w 0x644201854b0a6e 0x18438c80810b7e 0x35426984fd09d2 0x96c2c580d701a6) (w 0xc24199833b017e 0x15e40aa85b707ce 0x15e420d85be84b7 0xbac2d142ef8b76))) (q (q (w 0xbbc19942eb8606 0x15e40a6825b05d6 0x1244259804c84b7 0x63c1af86c10a96) (w 0x1034192841909fa 0x100c0e481370b4e 0x162c2df831907da 0xc0c37a404d831a)) (q (w 0xd7c2d085ae826f 0xa841e884190a6a 0x167c0c781fd0a96 0x4dc16185a30596) (w 0xfb415584a70966 0x97c21a80d0826f 0x18bc14781690542 0xb4c2d1830307da))))) (q (q (q (q (w 0x10642df837f0b3e 0x162c09b85a7081a 0xfb402683bf031a 0x2742d7404d8632) (w 0x152c1bf836d0b3e 0x169c2068419031e 0xa7c24f84b10586 0x16ec27483e100c6)) (q (w 0xc0c184830b0b46 0xfb4026833305e6 0x7ac0f7825b0ac2 0x1360aa85b70af2) (w 0x5d204ec0d50325 0xbf404c41378392 0xd3c27e409985e6 0x7b419081698b7e))) (q (q (w 0x5a20fec31903de 0x7b40fe80b9064e 0x7c42d3831903de 0x1254371817082d3) (w 0x40404282ab0956 0x63c0c6854b0b16 0x7c42d381690ac2 0x3420b4c4070632)) (q (w 0xf042df85a7038e 0xfb40c6858b06e6 0x1a8c04086b281a3 0x134c27e8061006a) (w 0x40406b80d309d2 0x101c2a58193013a 0x15e42b0814d017e 0x68e18281a2813b)))) (q (q (q (w 0x5841f381ad0b75 0x12942d3845d0782 0xf94033829f0586 0x6442c581a30b46) (w 0x16dc0f581ef013a 0x15840a682f302aa 0xce406883730af2 0x11c42d781690666)) (q (w 0x15e40aa85b7009a 0xbe416985a2809b 0xa5417182f0813b 0xb2c16985a70b46) (w 0x27604e801f0a3a 0x27431b829500a5 0x5542db86e70b3e 0x167a04ec04d014a))) (q (q (w 0xbe42d18283057e 0xf4420682f10b4e 0x5542db801f079a 0x53404c40d1809a) (w 0xfac17885610b46 0x2741e283c907da 0x7c2bc80a501a2 0x26602681550b6e)) (q (w 0x10ba04ec2fb0149 0x274052841f075e 0x16ec1f3804d0832 0x3460aa85b70132) (w 0x27400f82f10149 0x16ec06883cd07a2 0x1b8200fc04d0132 0x4040a585af0816)))))) (q (q (q (q (q (w 0x12ac24a817102ea 0x13f404381cf055e 0xb9c17483210b7e 0x9a42d380b90812) (w 0x7b400f831903e2 0x5542db857903de 0x7f42b04087809a 0x193a04cc409031e)) (q (w 0x152c0aa85b706f6 0x26405c409d810e 0x10342d3801f04d2 0x15e4043854b013a) (w 0x9fc02681550b6e 0x6b40af401f809a 0x21e1bf8222809b 0x21c2d3801f0df1))) (q (q (w 0x2761b9864e8133 0x16ac04c82d90b3d 0xdd41724099803e 0xeca052c21504ea) (w 0x7c37d40b9874e 0x1b4a00fc0990b6e 0xa5415a40998402 0x52e1ed834481a3)) (q (w 0xf6c1a587150689 0xfbc30d41558792 0xc141f882a082d3 0x68e042857682e3) (w 0x3c00480130971 0x89435d41c78bae 0x7ae20882b3056a 0x8f4137802d0455)))) (q (q (q (w 0x104c32641ed8466 0x9601280fc83df 0xf541a384550256 0x7c61ca8627085e) (w 0x7f6139827b001d 0x187a04cc3f50131 0x37c026425b8606 0xdec286404d81b6)) (q (w 0x1361f1804c8557 0xd4a157c3790a41 0x38406e84050422 0x36c06e86728423) (w 0xb8e21d8538857f 0x1502174c4410a71 0x41433c42eb8886 0x60c175853885df))) (q (q (w 0x1502178c1810a32 0xd3e24683378c46 0x19921b6c3050131 0xfcc182862907ae) (w 0x1492175c2eb0a32 0x1b5a175c2eb05aa 0xb7429043af872a 0xf3438742eb85d6)) (q (w 0x14e41f9835f0832 0xf3c24d43bf85d6 0xd7c1df81670832 0xefe1f982eb0a72) (w 0x149420682c30a51 0x14e41f985b50832 0xde429c43d985d6 0xcda1fec3d905d6))))) (q (q (q (q (w 0x42c23a848d01be 0xefc1fe8521006e 0xbc428a80db01ba 0xefe0428176866f) (w 0xcdc1fec18d0a31 0xf6415582eb0a72 0x14b2155c2eb0a72 0xcde15582eb858e)) (q (w 0xfcc19b83c10a51 0xf6607c8656866f 0x42c157c037055d 0xcde1b98336880b) (w 0x14e415584410a59 0xa3c05d42ab866e 0xaae1558540866f 0xfec20381c10a61))) (q (q (w 0x7061f682f10a2a 0xd3e06f80dd069d 0xd7c1a784750809 0x145406d80dd0832) (w 0x143420683ed05e2 0xd3e0c68519031e 0x115a1f6c25f0419 0x38406f83e1051a)) (q (w 0x191c0b580ba851b 0x14821f0c3610a42 0x84410780310c42 0x14c41f083530cc6) (w 0x18641e783d10816 0x38420e828d0a4a 0x63c28682ab0a7a 0x12442598479091e)))) (q (q (q (w 0xd3c294808502ee 0x37417885150382 0x198a107c54101be 0x83c108c35f055e) (w 0x2140bb849108f2 0x37c06e818f0a1a 0x14a40e082f10a2a 0x3741df41c1869e)) (q (w 0x112c29e420f81be 0xff40e0852d0556 0xa3621d85408383 0x70429c82ab0a7a) (w 0xa3614685388383 0xaae1ad826f044d 0x1360e0804d0a21 0xabe1b180bb0a41))) (q (q (w 0x61c178c2cd0a71 0xd3e31a804d0a32 0x148415f81910a19 0x11e416685390c96) (w 0x37404281770922 0x192c29c42bf81be 0x35419d42af855e 0x111c2968283060e)) (q (w 0xabc28681910a72 0x138415f82cb0a42 0x14540b1805b00c2 0xa2c0268519069e) (w 0x38406d80df08ae 0x14940e0851107c6 0x109c0af404d8c6a 0x36c06f8635009a))))))) (q (q (q (q (q (q (w 0x1360e0851107c6 0x1862070c1870519 0x624207850d0422 0x38428c84490a72) (w 0x38602684770a4a 0x37407083bf0a29 0x136026848f01be 0x13206ec4c1041d)) (q (w 0x3740ae404d8586 0xa9428a81a700b6 0xf341e8840f0866 0x144406d83050c32) (w 0xb0c29283f10382 0xdcc175804d0a7a 0x36e24b8476809b 0xcea06ec2690675))) (q (q (w 0x13417840df8506 0x38620982ee809b 0x13602684010a81 0x14a20e0c3730d39) (w 0x83e1b9804d0446 0xecc1dd826b0755 0xe6c13f83ba8423 0xabe10782e8851b)) (q (w 0xafe1f883050cc9 0xb74292836d0a41 0x14e4026852905aa 0x1504157852d041e) (w 0xabe1478152809b 0xb8a026c04d0a79 0x1362a0804d041e 0x199205ec28f0179)))) (q (q (q (w 0x96412b420f87ea 0x66e1f7819a84af 0x1ea0f8c3e903e1 0x7c203cc079000a) (w 0x4c357407b86e6 0x1c3c1ea834683e3 0xba612f843485c7 0x1ad2175c2c30b21)) (q (w 0x48c078407380e6 0x48e220860481e3 0xaca06ec0dd0669 0x19c2177c02b005a) (w 0x122178c4110436 0x1342274049809a 0x12e026804a869f 0x208ac04d0229))) (q (q (w 0xde422f4001809a 0x4b409383b4809b 0x24007851686a7 0xad21b1c5ed0026) (w 0xdb614b84150116 0xba21dac3950775 0xb4c2ec42e984ba 0x18427743bf85ba)) (q (w 0x8a415943e180ce 0x46c0e241eb83d6 0x4c4022411b822e 0xf940d58710808b) (w 0xa8c00b82348263 0x2140ba42038406 0x1a620bac14d0812 0x10c2114c389071e))))) (q (q (q (q (w 0x4040b942b387ce 0xe241c782b287f7 0xd1c0c680248567 0x4641f4837308aa) (w 0x17ea1c6c38d0712 0x78411485fd0916 0xcea114c143071a 0x11041b1438d81ae)) (q (w 0x17fc128824d048e 0xe3c30642478bf6 0x941a2424d8712 0xa3c0b84025868e) (w 0xfc414786e884a3 0x110c2fd438f860a 0x165c22185fe87fb 0x11142f644018452))) (q (q (w 0xacc18681c4880b 0x17b42fe818f049a 0x47c08c8445087e 0x10042fd85ff0b2e) (w 0xa24202411f8452 0x165c1c4838b0762 0x47411481190292 0xff41b985ff023e)) (q (w 0x4662ff82290b2e 0x4641c4838b0765 0x47e123811d86e6 0x172a0a4c02101f9) (w 0xedc08f828305ba 0x17ec08c83890716 0x45425a4119823a 0x1be0378660822b)))) (q (q (q (w 0xed208ec3ef068d 0xbcc313411f86ea 0x8a6226859c838b 0x3c608580f10219) (w 0x15ca123c4430ab5 0xa0c119424d8d26 0x110411442b386de 0xe26083835c8453)) (q (w 0x3ba1c5c4430d09 0xd22077c14d01d6 0xec21dac39506ea 0xf541a243fd84de) (w 0x48608c81208803 0x74a202c1190c89 0x4640e141d38232 0x102608c86948387))) (q (q (w 0x220dac1190369 0x46400740098232 0x4e08c8012801f 0x1a920a0c1190281) (w 0x4640fe441b8232 0x46608c81f083fb 0x13320f8c0090a3d 0x12f2213c0090026)) (q (w 0x9cc2d8444f8026 0x3c275445784f6 0x181223ac0090026 0x3c0f84477888e) (w 0xe641a341f18026 0x2400984ac8917 0x24007844e892f 0x4ec09f8120889f)))))) (q (q (q (q (q (w 0xa0c1c183b8893f 0x125e0078496894b 0x1292213c00f084d 0x129e0a1838303da) (w 0xddc1ca83ef0801 0xaac1ae44018d8a 0x18e03184f28557 0xd6a079c0f30cad)) (q (w 0xbf427143a5874a 0x9e414084e285fb 0xa06144833a84f3 0xd1a255c3a7076d) (w 0x482256c39506ee 0x974106439f873e 0xd1c01183ec8963 0x127c36c43ed8696))) (q (q (w 0xbf618582fc8967 0x7c205ac0950169 0x8aa25ac2fb0612 0x99e11c823d04ce) (w 0xdf407b82050691 0x138613d84e289a7 0x180208ac1150725 0x9fc19d4393887e)) (q (w 0x13ae21e860289d3 0x138a27ec43f0be5 0x4da286c2fb0612 0xe940904137829a) (w 0x158c08884ac874b 0x14560c485888a23 0x3ba256c0e30959 0xf5438740ed81da)))) (q (q (q (w 0xdc61b8841881df 0x14660c681870ab9 0xd2a28ec0d309f1 0xeea290c20501f6) (w 0x5040ff811904ea 0x4661a38345083e 0x126a292c19b0281 0xf5408c449b87de)) (q (w 0xe541f7870f0336 0xa0c08f411986ea 0x14a608c85c6823f 0x4c004800f095d) (w 0x12b2298c2770a5b 0x6fa256c0e707de 0xe8c2d841bf83fe 0x14e61d186e48a6f))) (q (q (w 0xd1a29ec3a70761 0xf3c38780250256 0xdcc1ca83ef079a 0x9409383468a83) (w 0x157635381208a97 0x1b3a2b0c3d50842 0x102c1b8457986ca 0xe7e210839e86e3)) (q (w 0xc561ce8315085d 0x102e21783d50049 0xe7e219839f0869 0x4ac1a641c38386) (w 0x4c60a681308b17 0x57a0e1c30d0385 0xbb414d415f81d6 0x55c0f781a500ae))))) (q (q (q (q (w 0x116131804480af 0x4da0abc3e90dcd 0xfdc29041378806 0x27e1ef809e83df) (w 0x14e2131c4130d4d 0xfbc18a42ed86de 0xdbe20383fa862b 0x12a0e1c3ef0385)) (q (w 0xf9c1b8404b8186 0xf7e1ca862a8187 0xfee13a83a70771 0x10621b7c4c106dd) (w 0x11142f745218a82 0x9ec13980088a73 0x167e1d381208b2f 0x7e22d0c44d0ad5))) (q (q (w 0x168e00780130012 0x10ba061c0c30bb1 0xc3c24b45a5883e 0xa4c31945a985fe) (w 0x8415145ab80d6 0x71a2d7c20b0cbe 0x191a2d9c2fb0612 0x5821b4c33d06d2)) (q (w 0x1c6c03a414f829e 0x83c15183d70526 0x1a322dac201060a 0x4c0f945bb859a) (w 0x82c1038253001e 0x73407f8172840f 0x7361f7857881ff 0x8041ba814b0175)))) (q (q (q (w 0xa820a5c3f1072a 0x82e1f882ff0522 0x16620cac1590329 0x8a61148603088a) (w 0x3c0fb80750551 0x81c12980130012 0x15222bcc3f1073a 0x1c6a2dfc55b088a)) (q (w 0x81a189c3f10626 0x10063628401083e 0x16c22e5c6130831 0xf5c15045d7861e) (w 0x17ee16485c68bdb 0x6ec1ca840b06ea 0x9d42fd440b87e2 0xc3c1b183a7076e))) (q (q (w 0x784204840b05fe 0x14a21d3c52f072a 0x14bc1d382c98592 0x52415443a78bde) (w 0x50425542a9869a 0x14ea0d9c1b30812 0x81c13b81b3059a 0xf541eb841f0552)) (q (w 0xc1436b842f0376 0xb1c1f88395074e 0x165422185f2869b 0xd361a68198874f) (w 0xe9c29781b90591 0xb261a682c70bde 0x1b141eb820f0b75 0xe7a164c2c9060a))))))))) (q (q (q (q (q (q (q (q (w 0xc3c1b1434d8812 0x4821b1c40105fe 0x1084079849f0172 0x3ce1bb839507aa) (w 0xe9c0a180b90811 0xddc1b180f30e1e 0xb1c29785ef072a 0x3cc20040b98592)) (q (w 0xd8e18284ad0d8a 0x1d205cc2c90172 0x9ec19942c980a2 0x5d63348174873f) (w 0x189c03d83d50c39 0x1ee1b983950d8a 0xe9e16382cb0b8d 0x10641e7839508a9))) (q (q (w 0xfc41d3820106f2 0xf3430c43a78172 0x100618283730d8a 0x81c2bc854d02e1) (w 0x7da205c30507e2 0xc54007841f84a6 0x5c42d5806f07ae 0xc5618282070816)) (q (w 0x2e605c8401074d 0xc9e13b83270671 0x170a1d3c4410bb9 0x100605c82c30596) (w 0x17541d381910bb1 0x1772205c2c30172 0x9dc0d944ab8886 0x16cc2d281c68a53)))) (q (q (q (w 0x50c14683bb04ee 0x14be1f7839506ee 0x14821d3c3a70ba9 0xfbc29381190372) (w 0xb0c05c85d906f2 0x2e416183a70802 0x2e416185d50cb2 0x2e42ea86590816)) (q (w 0x4f420443a78586 0x149c205c119023e 0xe9c20082c30172 0xf3c1ef85408a43) (w 0x17641bc8157079a 0x14842c883ef0956 0xf7e20080b90586 0x55c32183cf0a21))) (q (q (w 0x4ec25585d90186 0xe5408f85910762 0xdf41f782830a5e 0x2e420083a707be) (w 0x6e401240b98586 0x1b1431383d50376 0x17b42194025872a 0x8da061c20107e2)) (q (w 0x191a11bc37d0402 0x240fb43a786fa 0xaa62c582a887bf 0x3f2200c51d0a91) (w 0x21409b401d803a 0x8f40168232826f 0x9d413e80088957 0x14861f583708a3b))))) (q (q (q (q (w 0xac22a6c3eb0dcd 0xdcc22f4579851e 0x16ae0f184348b17 0xac22f6c3a30d35) (w 0x35419a43c98792 0x17f610382a08bf7 0x17c42ed84d50b9d 0x58424284288bff)) (q (w 0x6c41f1806905ee 0xca6201832880d3 0x11aa242c2fb0d8d 0x14a2235c5e70586) (w 0x80a294c70f072a 0x854158460984da 0xe3c03a81528c1b 0x374129461b851e))) (q (q (w 0xc140de80d505d2 0x14ac29382510c36 0x6ec00e42e98022 0xe7413284350932) (w 0x71a00ec27b03fe 0x14a20ddc01d0dba 0xc8c10a82b107ae 0x105424281bb0b66)) (q (w 0x6ec16e85c28377 0x6ec0c385d88377 0x2e40c082e90ba6 0xc8c18a41bb890a) (w 0x179c147838f0d52 0x15e41b682ba8933 0xa3c1c783150646 0xb742e242bb882a)))) (q (q (q (w 0x15e618286db0a53 0xb742e282030b69 0x61c24c830507de 0x121415d826d04d2) (w 0xaec0c384990af2 0xf5c1544203890a 0xe7421786d707aa 0xaec10182070bca)) (q (w 0xba41f781bb060a 0x6ee05c84850302 0x6ee0dd852f06c6 0xb54101c3bf0b99) (w 0x61c2f34269853a 0xaa60dd82c305aa 0x15c215dc3230c19 0x641da42e98302))) (q (q (w 0x128414f81fb046a 0xf9401a809308c6 0x2fc06b857109ba 0x1f414581f70302) (w 0xaec047836d0672 0xc8c13982b9042a 0xbcc186850d00c6 0x155c134853b082a)) (q (w 0x6ec1548187030a 0x138c0ac801c83f7 0x9a424281fb0dba 0xaa40c381850376) (w 0x7da00ec18705d2 0xaec047836d0036 0xc8c20a8273042a 0x6ec16a801c811f)))))) (q (q (q (q (q (w 0x6ee1918354803b 0x11d40f9841b0565 0x7ee00780130012 0xa2e2f282c3038d) (w 0x183a059c3230165 0xf0c1e4429f8786 0xc9406986de8553 0xd56192809085d3)) (q (w 0x12140b882d5038d 0xac41aa82b682e3 0x9240b884e3081a 0x121420d801d03e6) (w 0xbbc1ba823a82e3 0xade0fe800f0646 0x5c6242841b02e2 0x6ec15c80d30121))) (q (q (w 0x7da1aac00d04a6 0xd5420d8171056e 0x2820b8c485003a 0x28610e827b0056) (w 0x10ba15bc3cd0939 0xa7e15b829f0c5a 0xc2410e80a1073a 0x10dc092804a8143)) (q (w 0x124c31a846f097e 0x147c0a68329091e 0x38c04081cf0d3e 0x12e424184d1002a) (w 0x90c266847b0986 0x35418c80770142 0x9ec19980d301ae 0x95418484f70cf6)))) (q (q (q (w 0x5600e801f02e2 0x242025c0130012 0xb6c05b40778006 0x81c18182a08143) (w 0x5c61fa852d016f 0x18ba0afc1af02bd 0x130a10ec3f900e2 0xb0c2bf42558886)) (q (w 0x17721aac581056f 0x5340ba436d887e 0x394073835c82eb 0xf2605c85688787) (w 0xfa41a5871508a9 0xe540e6442f86e6 0x39400682aa839b 0xfbc34342ab81ce))) (q (q (w 0x191a23dc0e701c6 0x120e07380e306ea 0x126607380e30cd9 0xcd224ec0d3096d) (w 0xbe419a44a184b2 0x872268c31f097f 0xfe4150421d860e 0xfac18382a08a5f)) (q (w 0x14e18f80528af3 0xe322d9c0b90c01 0x8b4309438d8512 0x183603980ba8b6b) (w 0x10641e8840f0326 0x184c1f581db0a86 0xbe418185b10432 0x112c302460f845a))))) (q (q (q (q (w 0x2e4302461b8172 0x17b611085ec8c3b 0xa3c15383430831 0xd0e1f585eb02ca) (w 0x1b9c30fc2cb0ba1 0x18860b5834307d6 0x45c093812d0421 0xa9c100861e822f)) (q (w 0xd0c1f5862107a2 0x180c2ee857502d6 0xd0e1658164824f 0xa3c310c2cb0bd5) (w 0xd0c1f58619012e 0x42c1f180da812f 0x17dc36b81010c0a 0x3f41b383410256))) (q (q (w 0x25c1af805b0042 0x3a40a683430c32 0x25e2ad803702b2 0x162420783730c31) (w 0x5541074097812e 0x1b4401083790402 0x16d430782e481b7 0x174406d82f908ae)) (q (w 0x114a085c159012e 0x404351850b01a6 0x16242fb814d080e 0x12040c38371091a) (w 0x42c0d8859d02ba 0x16c427a860500c2 0xc0c17c8307060a 0x3a404b85d101b6)))) (q (q (q (w 0x25e2ad815907d6 0xb1c2f586130d39 0x36e11680970be6 0x196a085c3eb0b95) (w 0xb642e8412b8202 0x180c04b85f301b6 0x36e1008154812f 0xd0630e844b0be5)) (q (w 0x2ea1a1c3730ca1 0x18842e840db81b6 0x1744100867686bf 0x17ac30d82cb0be6) (w 0x167408981110d3a 0x23426141138322 0x44c301408d8112 0x25e2ee8127012e))) (q (q (w 0x14420a802b0121 0xae415d8235011a 0xbe420d85b108ae 0xae147854304b6) (w 0x1814052820b0bad 0x17cc04c8201088e 0x80404c80210056 0x17741fa8097066e)) (q (w 0x24601b86aa8057 0xac089c2dd0ba1 0x884337402b812e 0xfe435c41278822) (w 0xd9e18184e8866f 0xac04b82cd0bd5 0x25e14983368057 0x34219bc57b0b39))))))) (q (q (q (q (q (q (w 0x86c15940d1863e 0x17440b281568567 0xb5430182d30586 0xb6c20c860286e3) (w 0xac1ba8647079e 0xfe61b885dd07ea 0x17722bdc3010549 0xb5c2f586030382)) (q (w 0xdc41fc85d1058a 0x9041258316858b 0xb961bc82e485af 0xdc620d82150011) (w 0x1d21bcc43f0ae9 0x13a40f843f98006 0x106e242856f096a 0x1ada274c3c90ae5))) (q (q (w 0xef6274840d077a 0x522111c3810445 0xe8432380bb0252 0x133c16184390ace) (w 0x73c18d8451092a 0xf1c0ff83428253 0x4a427d80d30dbe 0x14641de841d0506)) (q (w 0xffc0ab83d1079e 0x146416585650202 0x15b42a283e906e6 0x4a60c884a30ad2) (w 0x5261d8813d0755 0xeea18dc43d0779 0xc6c2b841498292 0x11c4094431b8aea)))) (q (q (q (w 0x15c42ba831b0ad6 0xc6e13e86c88253 0xd0e09e84090a49 0x15d21d0c4110bd9) (w 0xcc420d43c78882 0x9341e483c70ad6 0x4a421f855e849b 0x15d41268571077a)) (q (w 0xf1e20481188663 0x15aa1ffc11f0b41 0x11342b84409890a 0x147a21cc425077a) (w 0xae406c82ef0112 0xdc40f8823b04e2 0x12d2044c2830a26 0xf2421c856b0576))) (q (q (w 0xfbc2a583db079e 0xd0c2af839506ea 0x152c1ea86c50a26 0xaee1ba839507de) (w 0xc3418480890761 0xf242b584090836 0x10941de8571049a 0x127c21086c5089a)) (q (w 0x157c15d84d3028a 0xdd41ca85130686 0x22621283bd0ae2 0x10941de857107fe) (w 0x7c419885a4849b 0xf1c18d83bb07f6 0xdd4044824d0abe 0x2261f78513072a))))) (q (q (q (q (w 0x8da0f8c3650741 0x1a5a11bc0390432 0x2c1fc40898112 0x15a403084f0849b) (w 0xf4410c860c8577 0xe22177c15705ca 0x16210fc413043e 0x4d40bf405982fa)) (q (w 0x4d6209810501c2 0x5f60098691044d 0xfdc19e853304de 0xc6e14c82970016) (w 0x834198c2ed0025 0x59c1a5834704be 0xfdc19e841300ae 0xa5c14983d7000a))) (q (q (w 0xc6c1ad40578532 0xcf4209805702f6 0x9bc045817c80af 0x2c299835b02fe) (w 0x15c1ee819f0846 0xfdc209833d02a2 0xd1c12f83308117 0x1b40b583ed0696)) (q (w 0x684211808b00b2 0xcf4209805707ba 0x48202bc3f702a2 0xfdc19e81050d9a) (w 0x122a02cc0570022 0x14409a812102d6 0x15c00883f702a2 0x4bc0b64051867a)))) (q (q (q (w 0x1b61fb80f9068e 0x15c02c8051074a 0x54419e84130022 0x18041c5860480a3) (w 0x48414d868880af 0xfb41cc824b02da 0x3ec0f78347044e 0xd1202cc3f70006)) (q (w 0xe542b084330962 0x14cc0178135036a 0x544209821f020e 0x22e19e83d907ee) (w 0x22c25c82c3098d 0x38c0e6408b80a2 0x59e21d84c2825f 0x10941c5417b8b72))) (q (q (w 0x68621e85ee82fb 0x180a0bec18102fa 0x17ac0e6c5dd0582 0x4bc29f417d82fa) (w 0xea41138532825f 0x5b40da810501c2 0xc07d81ef07da 0xfdc0a8833d0116)) (q (w 0x5f409780570117 0x1640fa40578302 0xd6407080e5020e 0x54419e841306b6) (w 0x87c0f9405980a2 0x1b41a5802307da 0xfdc0a8833d01f2 0xeb4199402380a2)))))) (q (q (q (q (q (w 0xb84122820d068a 0x67c1ee829b05ce 0xbc0c1817f00ae 0x104c10f81070a66) (w 0x1441fb8151067a 0x10ec2dc406d80b2 0x39625e818301c3 0x22c028806d0986)) (q (w 0xcca036c0230242 0xf7400482e705c2 0x15c0ce83a3075a 0xfb40c1820902da) (w 0x3ec0f7834b068e 0xcf4209812100da 0x8c02c83f702a2 0x7d40f7822680af))) (q (q (w 0xea409a8533005e 0x54419e8057020a 0x14ea02bc05900a2 0x150c09781830876) (w 0xaaa02bc05700b3 0xfdc366406d8906 0x81c328800e8117 0x5fc0cf83dd0522)) (q (w 0x5441ab8227005e 0x98c045812107ee 0x104c02b806d067a 0x38425e402f8746) (w 0x22e08380fb0056 0x3861a5865f03e5 0xa741ca81830115 0xbc1ae810701c2)))) (q (q (q (w 0x1b419e83f700a2 0x1a841a2841300ae 0xbc1ae810701c2 0x1b402883f7067a) (w 0x382017c41300ae 0xd6408381f501f6 0x1441fb833d06b6 0x22e209805700da)) (q (w 0x7d41a283ad0465 0xbc10f81ef0402 0x104c02b806d0116 0xbe02883f7067a) (w 0x15841ac80e50a6d 0x3e40fa8243049e 0xf7402880e101f6 0xcf40a8802f051e))) (q (q (w 0x15e02c83f70826 0x16620982250711 0x7cc10483a30011 0x14dc1ca80e480db) (w 0xd2c1a280fb0486 0x8c090864900da 0xd741ac83c3020a 0x1441fb81510826)) (q (w 0xcf4017805900ae 0x24324855c80db 0x7d407d834b0412 0xfdc0a884130046) (w 0xcf402c805700a2 0x8e017806d0442 0x1c07184990951 0x15c036821b0046))))) (q (q (q (q (w 0xfdc19e802f00b2 0xb34294402386ca 0x154a017c5bb0bce 0xd12028c5510586) (w 0x179a02bc3f5040e 0x93202cc5d90586 0xa4415382a10602 0xbe4181849680db)) (q (w 0x2ce06b80b28117 0x38c1ca83750239 0xc0c27140e181ce 0xf9c23540e385f2) (w 0x39e1f781be81cb 0x14a07cc303073d 0x12b40794053852a 0x1ee1f4807a81e7))) (q (q (w 0x7ea07dc3e302bd 0xd84048410584a6 0x41e1c583368123 0x7c417881ff0209) (w 0x182a082c3510566 0x29a08ec3e30362 0xdcc1e040a780d6 0x4d621f858e825f)) (q (w 0x54619284a1096d 0x15620afc3230b19 0xc8425f416d8172 0x17a4192850882fb) (w 0xb9209bc1370652 0xb2c2e7417f8506 0xc0c1f584fe8307 0x694259419d851e)))) (q (q (q (w 0x19dc1e283cb04be 0x173c1bf81930832 0x69c04982d30062 0x6742ed843700ce) (w 0x15431a8465012a 0x123c24980c70102 0x4dc28481d7089e 0xc64192831f0646)) (q (w 0x100c0b781db0a7e 0x5340ac840d0392 0x256358848880ab 0x1562063c1570b9d) (w 0x4441d341378446 0xb2c2e785ff033b 0x17a42ed8619079e 0x15641c0832b026e))) (q (q (w 0x4de09b85e90586 0x67e16581c10bd1 0xbbc10782f9089d 0x153414183d104b6) (w 0x173c0c983eb0a7e 0x4240b781db033e 0xb0c2f4419f826e 0x67c2ed83e90dda)) (q (w 0xb2c09785e8833f 0x4be1f4819f0b9e 0x67e16584a30bd1 0x6fe0cf80870b9d) (w 0x31a0ebc18d0779 0x5c21740c7833e 0x176c2ff80bb0402 0xf440c682c30b9e)))))))) (q (q (q (q (q (q (q (w 0x6fc2f480c7079e 0x166c09b81090656 0x272063c19f025e 0x31c2c3812f881e) (w 0x4de2028676818f 0x67e14882f9041d 0x6fe06382c10c01 0x6fe0df82bd0be1)) (q (w 0x4a42af83790779 0xec11e4129882e 0x6432341f1840a 0x15c20fdc3db02aa) (w 0x2242b2812905ba 0x2262ba81290ae2 0x4a62f4843b0bd5 0x6cc2184209860a))) (q (q (w 0x177c22085ea8367 0x164c22185ea8437 0xbc10480de843f 0x174c16d85df082e) (w 0x31428240df85aa 0x49401980488413 0x185404f80930632 0xbc31a846508de)) (q (w 0xca422c848f0926 0x73c040841700c2 0xce0518088805f 0x2fc2d385e3005e) (w 0x35c26d80d509e2 0x160406f80d30a0a 0xb542e98305003a 0x222017c21b0bd6)))) (q (q (q (w 0xa0c253409f8316 0x37e01781288147 0x5340d581dd02c1 0xbec18485e4824b) (w 0x37e06f821e8253 0x2220c5c1b90111 0x6fc2ed40238046 0x63404441b98bd2)) (q (w 0xa740158646837f 0x191c010842e83bb 0x86e1bf82010176 0x87e2a683cf07a2) (w 0x74c0ea83990421 0x9ac29641d583be 0xbfc18783b30776 0xdcc0128343072a))) (q (q (w 0x9629182c30b86 0x7062e181c10b89 0x64410f84a30ba5 0x56416882c70382) (w 0x9840a441c1837e 0x76401686768423 0x592016c283080a 0x174410fc1570cd6)) (q (w 0x15341e781dc8443 0x77611085d106fe 0x109a110c1870af9 0xdfc0dd85350422) (w 0x84636f82df0506 0x88e19d8303056d 0x9b416182e50afd 0x8440bc8223084e))))) (q (q (q (q (w 0xa0c36f833b05be 0x7040c381db0b06 0x148401682e48423 0x88e36f828306fe) (w 0x11bc06280b50349 0x124c26c83cd07a6 0x51c0f0814102ae 0xee40e7832903be)) (q (w 0x71c22982710a06 0xc641bf82c30a4e 0x1b7c141833b05be 0x47205ac223010a) (w 0x13bc03080c9012a 0xc40a382c309b2 0x98406386770776 0x19ec181830b04ba))) (q (q (w 0x5341bf8085016a 0x69205ac2830676 0xf2c22d80c90daa 0x7a424484db078a) (w 0x77c0a381e10282 0xeec0a481b1023a 0x98406384f10576 0x564120867b0616)) (q (w 0xa0c19d82f306fe 0x31404940c98a56 0x124c26d84650283 0x20419481470062) (w 0x14141dc823b00ce 0x114c138826d0ba6 0x2d406485e50446 0xcec16f814d06fe)))) (q (q (q (w 0x2d625186df0506 0xf4410d82c30ba9 0x177c0ac809d079e 0x64410880b50946) (w 0x2d60ee81bf0382 0x24c19080c50a01 0x135c33a817100b6 0x17ec1c680dd054a)) (q (w 0x119408e84ed060e 0x5dc24784930c6a 0xf442e485cf0202 0xfac30c81e9004a) (w 0x53404282c30b86 0x6442a783730806 0x70405a81dd0b8e 0x128c2e2405b837e))) (q (q (w 0x2d411080b500b6 0x474040809480b7 0x13b4280867500c2 0x2fc06a80d301ae) (w 0x10342e24095829a 0x171c16380b58832 0x15f41b983e9012a 0x16c0c8854f030e)) (q (w 0x9422f85c4812b 0x173c0c8837307ce 0x78c08c4025812a 0xe44034409581c2) (w 0x177c06a86d909e2 0x5940a6841d087a 0x10341bf85810ba6 0x6c40e78174818b)))))) (q (q (q (q (q (w 0x34c277850300c2 0x17542bf85dd01aa 0x31416383e30586 0xf44206821b0372) (w 0x5640f28157079e 0x16c0128095030e 0x8ca012c1bf0322 0x604044405b8432)) (q (w 0xce416f833a812b 0x149c160852a818b 0x113c21d85b08193 0x173c21d85d08233) (w 0xbe05c802e828f 0x17c20b8c0b90bbd 0x13f42ca4181818e 0x70621f85ea834b))) (q (q (w 0x22209bc283026d 0xb0c2f541c7831e 0x776148857a839f 0x1af200dc5970035) (w 0x7f41ef41df810a 0x107a0f0c27b04e6 0xb642e141e58012 0x3c0f241e985a2)) (q (w 0x7f6012858e83cb 0xb0c28583250bd5 0x10dc260814d0d82 0x84623885f7080e) (w 0x1444016832f0d89 0x117c20c83cd079e 0xb61c0847107ce 0x162210cc2c30b25)))) (q (q (q (w 0x2240d681890422 0x10fc01680c7031e 0xb601680c706da 0xb4108c2eb0b25) (w 0xfa41c083c1004a 0x76401c84d4805b 0x11c4016869d02fe 0xd8c0c0402d8702)) (q (w 0x163c2e8832b087e 0x1520bfc025005a 0xb0c2e2845f087e 0x6240c7857d0112) (w 0x942c785d10702 0xb6016817f0b86 0x2d202ac43f018d 0x170c1f4837b0586))) (q (q (w 0x17440c88134816b 0xccc12b8530826b 0x4d40c08305090a 0x2d605a802d0656) (w 0x4d605a83850ced 0x5fe22b822f0ce1 0x123404686c10a15 0x6b421b848103e2)) (q (w 0xe1424280d1018e 0x17dc20381910b3a 0x2240a6840d08e2 0x7fc2d840c7831e) (w 0x854206817f018e 0xe14206817f0476 0x2d42ee81cf0bba 0x2d409a8201026a))))) (q (q (q (q (w 0x24c30386c0818f 0x234033814d0a16 0xa5c15a808900fa 0x17dc203840d031e) (w 0xc401681cf08e2 0x33401d80390986 0x1674063803d09be 0x29a09ac0b50322)) (q (w 0x2f42f5417f860e 0x602042c07d010a 0x118c31a80ad057e 0x6ac03080850126) (w 0x63c044817f09ea 0x4d42ee83eb0526 0xe426f84c3019a 0x31c018803b007a))) (q (q (w 0x6442ce802d0656 0x15401ec515016a 0xee409c812480ab 0xa2c186826f09e2) (w 0x18fc28880bf0666 0xf3c24286df0506 0xe1420c840d06aa 0xd540e483e70312)) (q (w 0xb0c0c48419081a 0xe14016805507ce 0xf94033803d016a 0x154251821880ab) (w 0x60202ac1c70322 0x1644195843f0172 0x21c2e940858322 0xf405a8055010a)))) (q (q (q (w 0xe441fe856280ab 0x132c04984290062 0x474244845d08ca 0x16b40a681b100c2) (w 0x164c2bb84e70346 0xbe404483e3087e 0x3e405f82f3060e 0x1b7c1418615031e)) (q (w 0x62401e8191083a 0x2d41c280550d3a 0xc1430a403d805a 0xcac02a803d0302) (w 0x1552016c0b5005a 0xb3c2a8403d8caa 0xeec1d9826b0b52 0xdcc03d83950686))) (q (q (w 0x1554012850f0ab2 0xc1403d403d807a 0x154251805080ab 0xb4c0124051807a) (w 0xd9c193849680ab 0x76c27c840102fa 0x15bc1b38496810b 0x13942a980d50cfa)) (q (w 0x123c31a811d0596 0x1542a880850652 0x2240a680510ab2 0x940c3818d0a8e) (w 0x5b201ec03d0ab6 0x155c2ad85530876 0x22c1074051807a 0xb542a84055851e))))))) (q (q (q (q (q (q (w 0xf42ab805100aa 0xf416a855680ab 0x2140528550810b 0x222028c05100aa) (w 0x1c40444055843a 0x2e423f855880e3 0x128c01e85490aa6 0x22e13f863e810b)) (q (w 0x2b604282470aad 0x152402882dd0a9d 0x1460428557015a 0x1442aa84410ab5) (w 0x155c01e85be810b 0xf60288555010a 0x222028c15900e9 0x5ac044407587ee))) (q (q (w 0x2b61f98088810b 0x66205ac0f50111 0x5640c940bd82b2 0x3360ac80fc818f) (w 0x22207ac1b50111 0x5640aa40f98b7a 0x1ce039808881fb 0x46a03cc15900f1)) (q (w 0x5642a0411b82b2 0x5560f78088826b 0x10ba0b5c1590629 0x564164416d82b2) (w 0x61e297808882ff 0x1b2044c0970111 0x564126406d82b2 0x6360ac81fa812f)))) (q (q (q (w 0x179a06dc15901b5 0x534388415981be 0x3ae075815c831f 0x6fc1b981350831) (w 0x39620b80e50322 0x121c23c80910049 0x3b60e580ec826b 0x4d42a9415d8bd6)) (q (w 0x5e423885e10322 0x1fc041815d03b6 0x1204246817302ee 0x6fc0a685a70bc6) (w 0x76c0bc8101080e 0x11c42f081910aa6 0x58c0328000826b 0x5cc07f80ed0396))) (q (q (w 0x1fc0808407029a 0x19742e940018106 0x69c21b81610852 0x4e41a381e70722) (w 0x11e4048810d01d2 0x42478491098a 0xf440b281d5083a 0xfa41b9809d079e)) (q (w 0x4042d3852b0bc6 0x17841b080fb07c6 0x154c012803708e2 0x13c40ef80cf0322) (w 0x3942f48135023a 0x76c0bc81bf029a 0x58432e84288003 0x82426d406587c6))))) (q (q (q (q (w 0x79c183828103a6 0x24c16c80bf0bbe 0xe6403281a702b6 0x5941a3841d0722) (w 0x13c429583cf07a2 0x13141b983e9023a 0x4e404880e9091e 0xdc2488479021a)) (q (w 0x119416985d306c2 0x101c0a681770926 0x17a409a80010202 0x17840ed817901ca) (w 0x154c01281bf08e2 0x13ca000c09d0322 0x138419d406581aa 0x1fe0dd82fd0cfa))) (q (q (w 0x20e14783f50bf9 0x180a048c32301c5 0xfac376409d8726 0x29408c80e2819f) (w 0xc1417c8303019e 0xb5428140998132 0x15bc286833a819f 0xe5c1ba834481d3)) (q (w 0x4b406640ed83fe 0x1b2c22a847d0042 0x8f2010c3cf07a2 0x179a07dc3750a3a) (w 0x11142f540ff8002 0x42c9410d8bbe 0x164c06f80fe8003 0x4d627586008233)))) (q (q (q (w 0x110423b415b8bde 0x58621d85f282bb 0xc5c2d1839500ad 0x4d62a6813480af) (w 0x17bc2f880250349 0x4d6141822d026a 0x5740b1c1610be1 0x6741e7813502bb)) (q (w 0xbfc05d8017007e 0xa1c13a80570522 0x8e411982590506 0xaa09ac3750402) (w 0xb5c11583690882 0x4d414e82ad0172 0x82c02b41658656 0x2941ba820109ee))) (q (q (w 0xcac2238123014b 0x5c2091c16501be 0x48c0b18165860a 0x43c13783b882c7) (w 0x4b402880cd0026 0x1b2c1a280bb0032 0x8041fa83cf07a2 0xc0c0cf828306ea)) (q (w 0x5c01f417189aa 0xce40c680d70176 0xdd410081d90146 0x7d2051c4d50506) (w 0xda417680190026 0xee200cc483067a 0x41a0b9c339009e 0x5940b880190146)))))) (q (q (q (w 0x13540cf83030246 0x2ea00cc13502c6 0x80401d8017031a 0x17c404c8160802f) (w 0x48c00c8099014a 0xdd434e815a8033 0x10f401541078132 0x26405281068247)) (q (w 0x43c25240a58032 0xb5c1378353019a 0x99c1158231002e 0x29409a83750402) (w 0x38c09185ee820f 0xa743008107042e 0x179c05c8019026a 0x1a2a083c0a50032))) (q (q (w 0x8ac30082d70146 0x8040838369076a 0x660528019026a 0x8b401680210a99) (w 0xb5a010c3750402 0x8c413780210c76 0x6423882670456 0xdd41008135014a)) (q (w 0x3b426a83168033 0x52c06d83db0072 0xc04b806d0176 0xdd410083f50032) (w 0x7 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,136903559659584),(1,995412629127397429),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,76472860093842898354847876),(11,8560248627431975460917),(13,8560302679977648242821),(14,139103321989303),(15,1491011),(17,15503646772),(18,16711688264),(20,129659876868988179732037639),(21,11073994836),(22,136904298537032),(23,139102583791737),(25,139102986444852),(30,1376296),(34,130302598054029),(36,389300641935207681905832873525591345864708),(37,626465669999504545310672756929),(38,139104932782281),(40,702643465285042229),(41,1108009218089869447),(42,1013428127953821748),(43,574471886228757649197180223644),(44,136353804877944),(45,8560226112736668975239),(49,1116978477548609557),(50,9150598476589773553692),(52,37783433354946639397535773),(55,120960574529669),(56,117108525670452),(57,7859209280796557885492),(58,2007092),(59,819742003734659205),(60,116558702747701),(61,139104932823208),(63,74961702819324609671962744),(65,990911779219087566),(66,11074183220),(67,16711868617),(68,117111142899764),(69,139103322226893),(70,968361341193584766),(71,70125999540869394259697826),(72,74961702855364405498650744),(74,12953509940),(75,85771907293237),(76,123709488275657),(78,138555109081153),(79,12953395252),(80,16644735073),(83,1098999269652930707),(86,16980549684),(89,1013428127551463569),(90,11342749748),(91,73752777013227379804979405),(92,2072663),(93,117112082866324),(94,136352328122421),(97,1139531666299625660),(98,123709756670112),(99,105565331456053),(100,117661972586617),(102,774711505958502453),(103,116558836736030),(104,1108009218089869462),(110,123709823770784),(111,14362288214),(112,16980189347),(113,9150598491986426708088),(114,139104932774081),(115,1139538264241840329),(116,76473708689113982856069240),(117,11363464594522804396052),(118,134155586871497),(119,16980402364),(120,732948758678933967724783665156),(121,139105066934441),(122,1139514621251829812),(124,959382182840803380),(125,981895232839811205),(126,8560239617486022017077),(127,117660697165910),(129,1076488417469587590),(130,127008694264009),(133,1121531561440690248),(134,123159664312385),(137,13422805113),(138,4021867631414518071340),(139,127558785278117),(140,14362001472),(141,864795044049289269),(142,1387177408264028189),(143,139103322054832),(144,102266259734690),(146,2352920464969080453205648971374612),(147,1040455223410835663),(148,9335065932723589333078),(149,93696104915636158239940630),(151,2039991),(152,11363577191111229612061),(155,8560302670631664877704),(160,10330316304961767612424),(163,138551887863880),(164,8707908164362255843521),(167,11363716799951167463444),(168,1013428127416975519),(169,1139534415078768788),(170,1044959371853865012),(171,16712122569),(172,16644751446),(173,138555109933176),(174,16913268857),(175,123709823836367),(179,657599221734547577),(180,139103792021700),(181,9335065931074254782517),(182,9187496469986557329461),(185,71939646569752613035843721),(186,35062058781549237465686036),(189,1116972980930379901),(190,1013430326977101983),(191,702644564997996597),(192,138555176222816),(193,138551887888471),(195,990909030104334388),(197,139101174472756),(199,93091568137790504435097629),(202,136351657033781),(205,16980082875),(207,123709756711113),(208,1117015861414043768),(217,626473226745202405267799023778),(220,138552828133500),(221,1013428127551529120),(223,16711688244),(224,117656133484609),(225,1139534412461129885),(226,16980082781),(227,16711491636),(230,136353669955671),(231,14362329173),(235,136902150684724),(236,1035950524204638342),(238,1098998719897116820),(240,68010121084113462272213138),(242,981900731069595794),(244,14228717665),(245,549710364806472495737670254724),(246,72241878047169870420320452),(249,887298196832829572),(250,896305396087570564),(251,950348591616016516),(252,124804368744580),(254,136902620020800),(257,136353670561912),(259,119861063303365),(261,139102919499972),(262,954875284611965060),(263,120960574963913),(264,117661972824128),(271,136903426383998),(276,16644571233),(283,7859249837935705792647),(287,32947139699609123953328172),(289,923326993851793540),(292,932334193106534532),(295,986377388634980484),(296,1139534415213011140),(298,657599221734514753),(299,139102516814029),(308,16644636757),(316,9150598490336890331256),(326,1139538264174731440),(335,9335115471769801638038),(337,120960574849172),(340,134705074331846),(343,1139534415213011092),(348,1013428127551529110),(354,1032289),(369,9335151509364054392996),(372,1013428127148810399),(393,1139548158973976733),(404,1396185707164639263),(416,123153758740545),(420,129757942939812),(422,9335151500565344010402),(423,1751936540138848260),(426,117661972742198),(431,14362935422),(433,139103322153129),(435,123709353992352),(438,116556621840449),(439,11400551742402673942569),(453,138551351042169),(455,1139534415213011077),(457,1135043454063018049),(469,131407076245678),(471,139103322153148),(479,16644735049),(496,116558701961237),(517,1139534414273323170),(538,139104060407996),(552,1396185707164516383),(554,1121526065158439108),(562,3514649),(563,3416349),(564,139103322087612),(566,3383583),(568,2040039),(570,1035947774888738918),(572,3481897),(573,16980148387),(574,1121513419298078868),(577,14295834787),(578,16980386011),(582,3383607),(588,134155989524643),(589,139103792021668),(590,1013428127618572447),(593,2040023),(597,1044949476249731207),(599,900800198816596040),(604,954843394345042004),(605,864771401797632064),(606,1134987379439861884),(608,2548021),(609,80273342496894),(610,3416445),(611,963850593599782998),(612,959379434061930644),(614,819735405523927094),(616,1013430327111753888),(625,1117012568181407864),(646,9335169517714511872120),(651,1008886589873487968),(668,1117015861414002753),(670,1062977069368598703),(695,123709488226464),(700,9187491975735597891741),(709,16980582615),(719,1076474122878681250),(725,1139540462862344353),(727,1044959373129588869),(728,119860593524862),(729,136347764326487),(732,1116972980930379896),(733,16644636759),(736,9150553435095270719608),(772,67405731970289092424966277),(776,9150310206077084893214),(779,139104933036264),(780,136905708339413),(783,13422805079),(787,16980345020),(792,1044948926493917320),(794,3416373),(796,139101979771037),(797,139104194724048),(801,131407076188334),(803,1044959372659728548),(809,12885925985),(819,1108007568553975958),(824,1108009218089869510),(829,1139534414541824160),(831,1135023662853726292),(832,1116998269227999352),(833,136347831435329),(838,136352864600151),(846,136904768676053),(848,108312969494662),(852,74961592138865116760277112),(859,16712122612),(863,16644636769),(866,16980590812),(868,127557309145264),(872,120960574890132),(876,1062977070509400240),(877,1013431976714690761),(878,1013430876867518665),(884,1098999269653364869)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2612836,get4 s2612836 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2612836 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xf6c14985af00a1 0xfd400182a10546 0x3a001c3750402 0x7dc07680390c62) (w 0x29c1ed829101fa 0xfd424182a100de 0x6600183750402 0x3f40fb8275046d)) (q (w 0x804241829303ca 0x9d402d402186ea 0x44401f4039801e 0x8e41198647050e) (w 0x2ec03581f503f2 0xc0401c84830042 0xdd400180190622 0x5c07d40218402))) (q (q (w 0xc00c83010042 0x922001c3750402 0xf6c0f2803902aa 0x1c426480bb03ba) (w 0x2241ba83f50906 0x15a00bc2010006 0x7dc11981870506 0x120c0fa82430492)) (q (w 0x804001808906ea 0x9f42554017802e 0xf6c07c40198072 0x6400b402182aa) (w 0xdd400180210402 0x67c0ae815a802f 0x106400b82010416 0x661fa8375079e)))) (q (q (q (w 0x2ec00c80850c8d 0xdd400180170522 0x5e04a85988007 0x102a00cc53d01e9) (w 0x19ec2d840218a86 0xac201cc4850376 0x10d41e683d7065e 0x121402540578862)) (q (w 0x1600280768097 0x123419480cf0a0d 0x8ec018809308c2 0x16e04f837d07c2) (w 0xfc11a833f0475 0x54005804d00b6 0x1f405f80d5000a 0xae40dd80b3093a))) (q (q (w 0xe74025821504e6 0x2e04c802102de 0x5421580110365 0x1274154800500ae) (w 0xae419181bb0dba 0x2c0b7821504e6 0xc242d5867a800b 0x1600580050096)) (q (w 0x39402c400b805e 0x16002800b002b 0x14182818b0185 0x860cf816a8017) (w 0x1b6c189860900a1 0x841eb829303c2 0x120c107819f0da2 0x1600283050016))))) (q (q (q (q (w 0xc1406e81e30c4d 0x6ca00ac0150017 0x65413b839501e6 0x5bc251853b0043) (w 0x8200ac3ef002a 0x83423d402187de 0x5bc010402f800e 0x904005802f082e)) (q (w 0x5aa005c015000a 0x11c423a4015890a 0x2e407f402189c6 0x12e18f84e2805f) (w 0xa7a026c0050405 0xe6c14683b70206 0x138c04b817f04ae 0x12140a981bd027a))) (q (q (w 0xe3c14783af069a 0x14ec286804d07e2 0x128c017800b000a 0x105c1df402f805e) (w 0x13416a85c2809b 0x2c00a802f000a 0x5604f803c8017 0x2c0df83bf0b85)) (q (w 0xc14019402f800a 0x9a2017c02f0016 0x14017800b037e 0x2e0e785dc800b) (w 0xbe1ca837305c5 0x4240ed816f018d 0x4a413b80188067 0xe54017837300f6)))) (q (q (q (w 0x42401983e70a56 0x18ec0cd859e805f 0xbc13b8019022e 0xe5403d81290066) (w 0x142c983730a56 0x174a017c4710212 0xf4016836305a6 0x103c30b402d805e)) (q (w 0x4341b9802d0b02 0xbe05a803c805b 0x130a016c02d0001 0xc2ec40338882) (w 0x15e0e3803c809b 0xf2010c0b70041 0x32c279405b86f6 0xa0c1ba863a80d7))) (q (q (w 0x1be0c8803c80db 0x12ba038c37702d1 0x120c06440778596 0x1ee263807703e6) (w 0x9428d843f0985 0x1dc116807b0a76 0x12f203dc1f3098e 0x7cc07084a302f6)) (q (w 0x7400284cc810b 0x128c16e85b88113 0x12f2042c085095e 0x1ee042808900f6) (w 0xdcc24d843f0979 0x1ec28d86a103f2 0x2e41c5409f83e6 0x28c04f853a8147)))))) (q (q (q (q (q (w 0x7cc03d8085098e 0x146a03dc1f30a86 0x83411680250896 0x1a7416584c6810b) (w 0xdcc0f98483095e 0x126c24c84bd010a 0x1a840fc837307d2 0x21603d851703e6)) (q (w 0x1ec04fc0330a2d 0x11ec03dc0850b72 0x1c40b64085897a 0x28e1c1803c80e3) (w 0x145c04482550975 0x138a019c4bd0066 0x1ec0fc803300e2 0x92412184bd049e))) (q (q (w 0x2e40164071810a 0x21600880848113 0x452052c3e5031d 0xe1c11f40a7870e) (w 0x2de1448172816b 0x8200cc42d0031 0x4fc01e402187ea 0x30e0a1803c8177)) (q (w 0xf2064c3770079 0x62401e40cb86d6 0x36e0c2803c819f 0xf206ec1450079) (w 0x3dc01e40e18276 0xee01d803c81cb 0x65a01ec1090199 0x42401f40cd8212)))) (q (q (q (w 0x2f608480bc807f 0x31a076c1090329 0xcc2dc40c78212 0x1ec1ca834506e6) (w 0x1c425e80ad03f2 0x16e4038c1670067 0x3ce22584ba815b 0x3d603884a30b71)) (q (w 0xf207bc4490b71 0xfa422a834b025a 0x76c05e403d86e6 0x2b41658024817b) (w 0x1ada056c0f5098e 0xfac23e80f987a2 0xcc02884490b72 0x14605684bb00f6))) (q (q (w 0x1441f580f90af1 0x2b425d80f700f6 0x27e04f80518066 0x27c2dc803d00dd) (w 0x112c0fc807b0976 0x14602885170066 0xf8c0ba81c90985 0x6b407a84c700ce)) (q (w 0x27e01980510972 0x12ec04f80cf0999 0xb04263409f80de 0x14602884b901ea) (w 0x27a056c1d9016d 0x1ec02885b9007a 0x2b401f403d83f2 0x15c11e81ed0466))))) (q (q (q (q (w 0xf403d837f0506 0xf6156807708e2 0x145c165802501e5 0xce2dc8033007a) (w 0x1c401980f5098d 0x2ec07081208067 0xfe191804a807b 0x5fa025c0030ba9)) (q (w 0x55c2e340518dd2 0xb4c16185df081a 0x12e02582d50bde 0xb2c2f784a30bbd) (w 0x12e02585c705ba 0x21202bc1a9029d 0xb12038c007001a 0x126a03bc04b0882))) (q (q (w 0x32c1d5407b87aa 0x4c0194085876e 0xbec004c009001e 0x110c089400f8612) (w 0x23402780d88027 0x70c15c823b0036 0x18ec09983ab0c86 0xdd408f8039090a)) (q (w 0x1dc0098283020a 0x2e406f842500e2 0x15fa009c44303b6 0x6e2c88005003a) (w 0x6a01cc0ef0935 0x4e03b801305aa 0x944182815f040d 0x37c009801b890a)))) (q (q (q (w 0x1772009c0770172 0x51a027c0130cfe 0x6c405240138026 0x1de1b3800880e3) (w 0x5440be856f0011 0x134403b408d81a6 0xb7400940778ade 0xcec13080088027)) (q (w 0x13a04fc1bb018a 0x4e009800305aa 0x44003800d0065 0x3606486c8800f) (w 0xdba008c43f0301 0x1da019c1310392 0xe4c15783af015e 0x128c19685ef0bb2))) (q (q (w 0x1732027c4a30c06 0x2c413282d303fe 0x18e41cd827f01d2 0x296242815f09c6) (w 0x9fc0db803d0019 0x12140af84e30c72 0xbcc052400d800e 0x128c027832d0bde)) (q (w 0x128c30184a30726 0xcd413f803e807b 0x214146404f81d2 0x2f402780d901ba) (w 0x9fc1cd84690236 0xc8c192803f013a 0x57c004403f83b6 0xfc04e808b090a))))))) (q (q (q (q (q (q (w 0x128c19685ef007a 0x144152403d85e6 0x1460d780ea809f 0x17bc042c0030d7d) (w 0x712056c4a30117 0x176417a84f3037a 0x128c2cc85ef015a 0x68430040ad807a)) (q (w 0x128c30184a3015a 0x1400e8584815b 0xc7c1918082800b 0x13c04b81ea803b) (w 0x1c14786e9054a 0x20e03b83be809f 0xbdc032409781aa 0x26414185d90676))) (q (q (w 0x196002860105e6 0x57c00e83f5009d 0xbcc27982f70bb2 0x166403280050c02) (w 0x173404b80ad007a 0x2b401e859900ca 0xc050403d8946 0x36c2c2404f8d7e)) (q (w 0x28602785ee80cb 0xcea056c6bf0bdd 0x2cc26880e304f2 0x34400440af81ae) (w 0x1c03940098572 0x23e003808e80e7 0x502003c0070031 0x18440414019806a)))) (q (q (q (w 0x1204246832b0652 0x14300814d023a 0x20e30180a10b32 0x1734041809709e5) (w 0x72041c0a10b32 0x20c032401d8122 0x107403440658b32 0x18042c2814d0c06)) (q (w 0xe4404c85d9000a 0x1b6404f80d509e6 0x19414180c30146 0x166406d80a10b32) (w 0x122034c0ed00cb 0x29c05a81d1063a 0x10a404d80410086 0x2a4055805100ae))) (q (q (w 0x119c31a84c508da 0xf8c049846308c2 0x10620e81b100c2 0x10403e801d0ccd) (w 0x18042db85f9007a 0x10540328037000a 0x2fc046850700d2 0x35427980af09ba)) (q (w 0x180c050859900ee 0x762e683bf0b9a 0x1c420384c10255 0xd402040438102) (w 0x35c00484dd00fa 0xf40a4809f072e 0x30414185b70bf2 0x10c2c2808f082a))))) (q (q (q (q (w 0xba428381050bea 0x180403280990bb2 0xdd40508599000a 0xd62798603003a) (w 0xd401ec0d500fd 0x760508599003a 0x1734050801b077d 0x10621f801c806b)) (q (w 0xd404e40438c06 0x10c3004035803a 0xd2414280448087 0x8140728027047a) (w 0x1aa2013c0a30076 0x2401f80e707b6 0x105404785c10a1a 0x9c0508035003a))) (q (q (w 0xd404c80790146 0x72409240098142 0x47c00481390b0a 0x2642ec806707ca) (w 0x180c00e806b09e6 0x2602180a1006a 0x24050830d0019 0x2600e86030726)) (q (w 0xcc1d5808f0b09 0x41431d85f50266 0x176400e811f06ea 0xa0c27980090132) (w 0x2605080350c06 0x180c00480410c01 0x176418680a48013 0x28401a80090132)))) (q (q (q (w 0x128c00e86030726 0x362d985e68013 0x179c161804d0b75 0x24044401d8012) (w 0x2240c04027803a 0xce00e832b0012 0x2016c02d0bd1 0xb421f801d0012)) (q (w 0x17aa000c01d0012 0x72000c0010012 0xc2c8400980de 0xee001858e806b) (w 0xea01fc1370475 0x400485910596 0xee16180008013 0x111402540098012))) (q (q (w 0x1ec36240418012 0x241a080008087 0x1742019c0330082 0xf3c21f802b0c8e) (w 0x2400e805b0c32 0xae01980010596 0xac004836d0065 0xb2c00040098076)) (q (w 0x163c16180348057 0x400e802b004a 0xac01280c68067 0x42004c009003a) (w 0xcc222801d004e 0x4408585dc8023 0x416582c3081e 0x6009801d0012)))))) (q (q (q (q (q (w 0xeaa004c0c90071 0x52008c08f0266 0x11140c040158002 0x18142cd80130c02) (w 0x4c0eb8600803b 0x17ba00ec01d0002 0x7400982290036 0x2b200dc01d0b16)) (q (w 0x740098003000a 0x400d81bf0036 0xbc0648042800b 0x4c006401b8002) (w 0x60a00ec005001b 0x1400e802d0006 0x16002801d0112 0x4c301401d887e))) (q (q (w 0x1400a8680804f 0xae00986030026 0x1200ac0150b31 0x22a019c0130d06) (w 0x400984f300aa 0x11c1098028806b 0x17c0788473069e 0x11e4232809300ba)) (q (w 0x20422884910926 0x1dc28384dd017e 0x5bc00f808d015e 0x41b08101006e) (w 0x180c2e6843f0b32 0xd4001802b000a 0x4c2f380850bde 0x14c0398670803f)))) (q (q (q (w 0x49c0718021054a 0x17bc00f85f50822 0x1d42f3828f010a 0x173416580010026) (w 0x5a00fc0130006 0x4c00f85850066 0x7e25180178002 0x1600f81c10009)) (q (w 0x16002801f0231 0x1400e80030c3d 0xc16581fc803b 0xe00e8005002e) (w 0x164404384450015 0x1611680250006 0x1416180870059 0x1600181e9009e))) (q (q (w 0x12005c001037d 0x16027800b0ca6 0x8a00bc0010129 0x4003401d8002) (w 0x6000802e800f 0x1a002c0050095 0x6c004800f04ee 0x1802000c0c90002)) (q (w 0x1425180010026 0x3342518027087e 0x162000c1db0946 0x10fc00181b90112) (w 0x180a003c0010026 0x1c1af8003043e 0x52000c0010026 0x1e25180010026))))) (q (q (q (w 0x137401880d7007d 0x18c06080190126 0x124c232803d09e6 0x141c080808108a2) (w 0xdd414182e90bea 0x128c00185d9020a 0x42cc800704d2 0x128c00180130bb2)) (q (w 0x128c0098603000a 0x1e0018210800b 0x4c116802500b1 0x1a342f340098006) (w 0x4c00380090016 0x1612000c001000a 0xd5400084a30026 0x1762000c0010006))) (q (q (w 0x40018013025e 0x9c0098538800b 0x47c1ba8010800f 0x9a4000801d00da) (w 0x1c00280130c02 0x160098603087e 0x16002812f0001 0x32001c0030399)) (q (w 0x562003c43f000a 0x4bc00280070006 0x5c2cc40038002 0x4bc00180010026) (w 0x2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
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
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h44 h64 h92 h114 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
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
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2612836 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u114 Z1752 114),(R u57 Z3011 57),Z4165⟩,⟨(R u12 Z518 12),Z2052,Z3563,(R u12 Z518 12)⟩,⟨Z945,Z2362,Z3969,Z945⟩,⟨(R u92 Z1421 92),(R u120 Z2691 120),Z4055,(R u92 Z1421 92)⟩⟩,⟨⟨(R u65 Z69 65),Z1808,(R u121 Z3138 121),(R u65 Z69 65)⟩,⟨(R Z666 u69 69),(R Z2164 u108 108),Z3708,(R Z666 u69 69)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2412,Z3993,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u85 Z1490 85),Z2806,Z4080,(R u85 Z1490 85)⟩⟩,⟨⟨Z258,(R u101 Z1889 101),(R u64 Z3270 64),Z258⟩,⟨(R u12 Z778 12),(R u44 Z2226 44),Z3861,(R u12 Z778 12)⟩,⟨(R u120 Z1223 120),(R u114 Z2580 114),(R Z4015 u127 127),(R u120 Z1223 120)⟩,⟨Z1545,(R u57 Z2929 57),(R Z4102 u127 127),Z1545⟩⟩,⟨⟨(R u12 Z471 12),(R u101 Z1939 101),Z3432,(R u12 Z471 12)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z2307 101),Z3941,(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1311 u28 28),Z2657,Z4036,(R Z1311 u28 28)⟩,⟨(R u92 Z1643 92),(R u57 Z2952 57),Z4126,(R u92 Z1643 92)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u114 Z1757 114),(R u57 Z3015 57),(R u65 Z23 65)⟩,⟨Z551,(R u120 Z2057 120),Z3569,Z551⟩,⟨Z989,Z2369,Z3979,Z989⟩,⟨(R u92 Z1429 92),(R u101 (R u85 Z2736 85) 101),(R Z4064 u127 127),(R u92 Z1429 92)⟩⟩,⟨⟨Z113,Z1814,Z3183,Z113⟩,⟨Z694,Z2168,Z3722,Z694⟩,⟨(R u85 Z1106 85),Z2426,Z3997,(R u85 Z1106 85)⟩,⟨Z1507,Z2851,Z4084,Z1507⟩⟩,⟨⟨Z308,(R u101 Z1894 101),(R u64 Z3277 64),Z308⟩,⟨(R u12 Z788 12),(R u44 Z2231 44),Z3876,(R u12 Z788 12)⟩,⟨Z1229,(R u114 Z2590 114),Z4019,Z1229⟩,⟨Z1560,(R u121 Z2933 121),Z4107,Z1560⟩⟩,⟨⟨Z478,(R u101 Z1986 101),Z3454,Z478⟩,⟨Z883,(R u101 Z2316 101),Z3947,Z883⟩,⟨(R u92 Z1326 92),(R u114 Z2676 114),Z4040,(R u92 Z1326 92)⟩,⟨Z1659,(R u121 (R u114 Z2974 114) 121),Z4131,Z1659⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1773,(R u121 Z3039 121),(R u65 Z31 65)⟩,⟨(R Z559 u76 76),(R u121 Z2096 121),Z3577,(R Z559 u76 76)⟩,⟨(R u92 Z1029 92),Z2373,Z3983,(R u92 Z1029 92)⟩,⟨(R u92 Z1438 92),Z2753,Z4068,(R u92 Z1438 92)⟩⟩,⟨⟨Z141,Z1851,(R Z3206 u128 128),Z141⟩,⟨Z711,(R Z2217 u108 108),Z3784,Z711⟩,⟨(R u85 Z1112 85),Z2476,Z4003,(R u85 Z1112 85)⟩,⟨Z1519,(R (R u120 Z2906 120) u128 128),Z4090,Z1519⟩⟩,⟨⟨(R u65 Z434 65),(R u101 Z1901 101),Z3318,(R u65 Z434 65)⟩,⟨Z807,(R u44 (R u12 Z2236 12) 44),Z3899,Z807⟩,⟨(R u121 Z1265 121),Z2594,Z4023,(R u121 Z1265 121)⟩,⟨Z1573,(R u121 Z2937 121),(R Z4113 u127 127),Z1573⟩⟩,⟨⟨Z504,(R u101 Z1998 101),Z3467,Z504⟩,⟨(R Z908 u50 50),Z2325,Z3951,(R Z908 u50 50)⟩,⟨(R Z1362 u28 28),Z2681,Z4047,(R Z1362 u28 28)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R u121 Z2978 121),Z4139,(R u37 (R u1 Z1678 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1798,(R (R Z3099 u108 108) u128 128),(R u65 Z64 65)⟩,⟨Z621,(R u121 Z2109 121),Z3620,Z621⟩,⟨(R u85 Z1064 85),Z2382,Z3987,(R u85 Z1064 85)⟩,⟨(R u92 (R Z1446 u76 76) 92),(R u120 (R u114 Z2792 114) 120),Z4076,(R u92 (R Z1446 u76 76) 92)⟩⟩,⟨⟨Z177,(R Z1868 u108 108),Z3237,Z177⟩,⟨Z751,(R Z2221 u108 108),Z3835,Z751⟩,⟨Z1182,(R (R Z2486 u108 108) u128 128),Z4011,Z1182⟩,⟨Z1539,(R (R u120 Z2910 120) u128 128),Z4098,Z1539⟩⟩,⟨⟨Z455,(R u101 Z1933 101),Z3331,Z455⟩,⟨(R Z824 u76 76),(R u44 (R u12 Z2241 12) 44),Z3907,(R Z824 u76 76)⟩,⟨Z1288,Z2641,Z4032,Z1288⟩,⟨(R Z1604 u127 127),(R u121 Z2941 121),Z4121,(R Z1604 u127 127)⟩⟩,⟨⟨(R Z508 u76 76),Z2046,Z3512,(R Z508 u76 76)⟩,⟨(R u114 Z927 114),Z2356,Z3963,(R u114 Z927 114)⟩,⟨(R Z1366 u28 28),(R u114 Z2687 114),Z4051,(R Z1366 u28 28)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R u121 Z2982 121),Z4156,(R u101 (R u65 Z1704 65) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1753,(R u57 Z3012 57),(R Z4166 u127 127)⟩,⟨(R u12 Z520 12),(R u120 Z2054 120),Z3564,(R u12 Z520 12)⟩,⟨Z956,Z2366,Z3970,Z956⟩,⟨(R u92 Z1424 92),(R u120 Z2692 120),Z4056,(R u92 Z1424 92)⟩⟩,⟨⟨(R u65 Z70 65),Z1809,(R u121 Z3150 121),(R u65 Z70 65)⟩,⟨(R Z668 u69 69),(R Z2165 u108 108),Z3713,(R Z668 u69 69)⟩,⟨(R u21 Z1077 21),Z2413,Z3994,(R u21 Z1077 21)⟩,⟨(R u85 Z1493 85),(R u120 Z2838 120),Z4081,(R u85 Z1493 85)⟩⟩,⟨⟨Z262,(R u101 Z1890 101),(R u64 Z3271 64),Z262⟩,⟨Z779,(R u44 (R u12 Z2227 12) 44),Z3866,Z779⟩,⟨(R u120 Z1226 120),(R u114 Z2583 114),(R Z4016 u127 127),(R u120 Z1226 120)⟩,⟨Z1546,(R u121 Z2930 121),Z4103,Z1546⟩⟩,⟨⟨(R u12 Z472 12),(R u101 Z1941 101),Z3433,(R u12 Z472 12)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z2310 101),Z3942,(R u85 (R u65 Z862 65) 85)⟩,⟨(R Z1312 u28 28),Z2667,Z4037,(R Z1312 u28 28)⟩,⟨(R u92 Z1644 92),(R u57 Z2953 57),Z4127,(R u92 Z1644 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u114 Z1758 114),(R u121 Z3027 121),(R u65 Z25 65)⟩,⟨Z554,Z2064,Z3570,Z554⟩,⟨(R Z1013 u28 28),Z2370,(R Z3980 u127 127),(R Z1013 u28 28)⟩,⟨(R u92 Z1431 92),(R u101 (R u85 Z2742 85) 101),Z4065,(R u92 Z1431 92)⟩⟩,⟨⟨(R u65 Z116 65),Z1817,Z3194,(R u65 Z116 65)⟩,⟨Z697,(R Z2169 u108 108),Z3724,Z697⟩,⟨(R u85 Z1107 85),Z2435,Z3998,(R u85 Z1107 85)⟩,⟨Z1512,(R Z2858 u127 127),Z4085,Z1512⟩⟩,⟨⟨Z309,(R u101 Z1895 101),(R u64 Z3280 64),Z309⟩,⟨(R u12 Z789 12),(R u44 (R u12 Z2232 12) 44),Z3879,(R u12 Z789 12)⟩,⟨Z1235,(R u114 Z2591 114),Z4020,Z1235⟩,⟨Z1566,(R u121 Z2934 121),Z4109,Z1566⟩⟩,⟨⟨Z492,(R u101 Z1987 101),Z3456,Z492⟩,⟨Z894,(R u101 Z2317 101),Z3948,Z894⟩,⟨(R u92 Z1328 92),(R u114 Z2677 114),Z4041,(R u92 Z1328 92)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u121 Z2975 121),(R Z4132 u127 127),(R u37 (R u1 Z1666 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1775,(R u121 Z3040 121),(R u65 Z32 65)⟩,⟨(R (R u12 Z586 12) u28 28),(R u121 Z2100 121),Z3578,(R (R u12 Z586 12) u28 28)⟩,⟨(R u92 Z1030 92),Z2374,Z3984,(R u92 Z1030 92)⟩,⟨(R u92 (R Z1441 u76 76) 92),(R (R Z2776 u50 50) u56 56),Z4069,(R u92 (R Z1441 u76 76) 92)⟩⟩,⟨⟨(R u12 Z152 12),(R Z1865 u108 108),(R Z3207 u128 128),(R u12 Z152 12)⟩,⟨Z723,(R Z2218 u108 108),Z3789,Z723⟩,⟨(R u85 Z1159 85),(R (R Z2482 u108 108) u128 128),Z4004,(R u85 Z1159 85)⟩,⟨Z1530,(R (R u120 Z2907 120) u128 128),Z4092,Z1530⟩⟩,⟨⟨(R u65 Z437 65),(R u101 (R Z1904 u69 69) 101),Z3321,(R u65 Z437 65)⟩,⟨Z813,(R u44 (R u12 Z2238 12) 44),Z3904,Z813⟩,⟨(R u121 Z1268 121),Z2618,Z4024,(R u121 Z1268 121)⟩,⟨Z1582,(R u121 Z2938 121),Z4114,Z1582⟩⟩,⟨⟨Z505,Z2042,Z3488,Z505⟩,⟨(R u114 Z922 114),Z2329,Z3958,(R u114 Z922 114)⟩,⟨(R Z1363 u28 28),(R u120 (R u114 Z2684 114) 120),Z4048,(R Z1363 u28 28)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R u121 Z2979 121),(R Z4140 u127 127),(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1799,Z3105,(R u65 Z65 65)⟩,⟨Z622,Z2112,Z3661,Z622⟩,⟨(R u85 Z1066 85),Z2401,Z3988,(R u85 Z1066 85)⟩,⟨(R u85 Z1481 85),(R u120 Z2793 120),Z4077,(R u85 Z1481 85)⟩⟩,⟨⟨Z183,(R Z1869 u108 108),(R u64 Z3265 64),Z183⟩,⟨Z754,Z2222,Z3840,Z754⟩,⟨(R u120 Z1215 120),(R (R Z2487 u108 108) u128 128),Z4012,(R u120 Z1215 120)⟩,⟨Z1541,(R (R u120 Z2911 120) u128 128),Z4099,Z1541⟩⟩,⟨⟨Z459,(R u101 Z1934 101),Z3337,Z459⟩,⟨(R u21 (R u1 Z836 1) 21),(R u44 (R u12 Z2242 12) 44),Z3908,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1305,Z2642,(R Z4033 u127 127),Z1305⟩,⟨Z1606,(R u121 Z2942 121),Z4122,Z1606⟩⟩,⟨⟨(R Z511 u76 76),Z2048,Z3517,(R Z511 u76 76)⟩,⟨(R u114 Z929 114),Z2358,Z3964,(R u114 Z929 114)⟩,⟨(R u92 Z1372 92),(R u114 Z2688 114),Z4052,(R u92 Z1372 92)⟩,⟨Z1712,Z2999,Z4157,Z1712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u114 Z1754 114),(R u57 Z3013 57),(R Z4167 u127 127)⟩,⟨(R u12 Z522 12),Z2055,Z3566,(R u12 Z522 12)⟩,⟨Z980,Z2367,Z3971,Z980⟩,⟨(R u92 Z1425 92),Z2693,Z4062,(R u92 Z1425 92)⟩⟩,⟨⟨(R u65 Z71 65),Z1811,Z3158,(R u65 Z71 65)⟩,⟨(R Z669 u69 69),(R Z2166 u108 108),Z3715,(R Z669 u69 69)⟩,⟨(R u21 Z1081 21),Z2415,Z3995,(R u21 Z1081 21)⟩,⟨Z1496,(R u120 Z2839 120),Z4082,Z1496⟩⟩,⟨⟨(R Z297 u69 69),(R u101 Z1891 101),(R u64 Z3274 64),(R Z297 u69 69)⟩,⟨(R u12 Z782 12),(R u44 Z2228 44),Z3874,(R u12 Z782 12)⟩,⟨(R u120 Z1227 120),(R u114 Z2588 114),Z4017,(R u120 Z1227 120)⟩,⟨Z1547,(R u121 Z2931 121),Z4104,Z1547⟩⟩,⟨⟨(R u12 Z473 12),Z1957,Z3437,(R u12 Z473 12)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z2311 101),Z3943,(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1314 u28 28),(R u120 (R u114 Z2674 114) 120),Z4038,(R Z1314 u28 28)⟩,⟨(R u92 Z1649 92),(R u57 Z2956 57),Z4128,(R u92 Z1649 92)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1760,(R u121 Z3028 121),(R u65 Z26 65)⟩,⟨Z556,(R u57 Z2067 57),Z3572,Z556⟩,⟨(R Z1014 u28 28),Z2371,Z3981,(R Z1014 u28 28)⟩,⟨(R u92 Z1433 92),(R u101 (R u85 Z2745 85) 101),Z4066,(R u92 Z1433 92)⟩⟩,⟨⟨(R u65 Z118 65),Z1818,Z3204,(R u65 Z118 65)⟩,⟨Z701,Z2170,Z3756,Z701⟩,⟨(R u85 Z1109 85),(R u64 (R u44 Z2447 44) 64),Z3999,(R u85 Z1109 85)⟩,⟨Z1513,(R u120 Z2888 120),Z4086,Z1513⟩⟩,⟨⟨Z346,(R u101 Z1896 101),(R u64 Z3283 64),Z346⟩,⟨(R u12 Z794 12),(R u44 (R u12 Z2233 12) 44),Z3881,(R u12 Z794 12)⟩,⟨(R u57 Z1239 57),(R u114 Z2592 114),Z4021,(R u57 Z1239 57)⟩,⟨Z1571,(R u121 Z2935 121),Z4111,Z1571⟩⟩,⟨⟨Z495,(R u101 Z1995 101),Z3460,Z495⟩,⟨Z897,(R u101 Z2320 101),Z3949,Z897⟩,⟨Z1339,(R u120 Z2678 120),Z4043,Z1339⟩,⟨(R u37 (R u1 Z1672 1) 37),(R u121 Z2976 121),Z4136,(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1796,(R u121 Z3041 121),(R (R u65 Z34 65) u69 69)⟩,⟨Z618,(R u121 Z2102 121),Z3579,Z618⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2375,Z3985,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u92 (R Z1444 u76 76) 92),(R u120 (R u114 Z2790 114) 120),Z4070,(R u92 (R Z1444 u76 76) 92)⟩⟩,⟨⟨(R u12 Z158 12),(R Z1866 u108 108),(R Z3208 u128 128),(R u12 Z158 12)⟩,⟨Z747,(R Z2219 u108 108),Z3810,Z747⟩,⟨(R u85 Z1170 85),(R (R Z2484 u108 108) u128 128),Z4007,(R u85 Z1170 85)⟩,⟨Z1533,(R u120 Z2908 120),Z4093,Z1533⟩⟩,⟨⟨(R u65 Z443 65),Z1905,Z3322,(R u65 Z443 65)⟩,⟨Z819,(R u44 (R u12 Z2239 12) 44),Z3905,Z819⟩,⟨(R u121 Z1271 121),Z2626,Z4025,(R u121 Z1271 121)⟩,⟨Z1587,(R u121 Z2939 121),Z4115,Z1587⟩⟩,⟨⟨(R Z506 u76 76),(R u120 Z2043 120),Z3508,(R Z506 u76 76)⟩,⟨(R u114 Z924 114),Z2342,(R Z3960 u127 127),(R u114 Z924 114)⟩,⟨(R Z1364 u28 28),(R u120 (R u114 Z2685 114) 120),(R Z4049 u127 127),(R Z1364 u28 28)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R u121 (R u114 Z2980 114) 121),Z4151,(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1800,(R u57 Z3106 57),(R u65 Z67 65)⟩,⟨Z645,Z2117,Z3668,Z645⟩,⟨(R u85 Z1068 85),Z2402,Z3991,(R u85 Z1068 85)⟩,⟨(R u85 Z1482 85),(R u114 Z2796 114),(R Z4078 u127 127),(R u85 Z1482 85)⟩⟩,⟨⟨Z186,(R Z1870 u108 108),(R u64 Z3267 64),Z186⟩,⟨Z775,(R u44 Z2224 44),Z3841,Z775⟩,⟨(R u120 Z1217 120),(R u121 (R u114 Z2516 114) 121),Z4013,(R u120 Z1217 120)⟩,⟨Z1542,(R u57 Z2918 57),Z4100,Z1542⟩⟩,⟨⟨(R u12 Z460 12),(R u101 Z1936 101),Z3339,(R u12 Z460 12)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u44 (R u12 Z2243 12) 44),Z3915,(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1309 u28 28),Z2644,Z4034,(R Z1309 u28 28)⟩,⟨(R Z1627 u28 28),(R u121 Z2945 121),(R Z4123 u127 127),(R Z1627 u28 28)⟩⟩,⟨⟨Z512,(R u120 Z2049 120),Z3521,Z512⟩,⟨Z930,Z2359,Z3967,Z930⟩,⟨(R u92 Z1375 92),(R u114 Z2689 114),Z4053,(R u92 Z1375 92)⟩,⟨Z1749,(R u57 Z3003 57),Z4159,Z1749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u114 Z1755 114),(R u57 Z3014 57),(R u65 Z22 65)⟩,⟨Z531,(R u120 Z2056 120),Z3568,Z531⟩,⟨Z982,Z2368,Z3978,Z982⟩,⟨(R u92 Z1427 92),(R u37 (R u21 Z2710 21) 37),Z4063,(R u92 Z1427 92)⟩⟩,⟨⟨Z87,Z1813,(R u64 Z3162 64),Z87⟩,⟨(R Z670 u69 69),(R Z2167 u108 108),Z3721,(R Z670 u69 69)⟩,⟨(R u85 Z1103 85),Z2417,Z3996,(R u85 Z1103 85)⟩,⟨Z1500,(R u120 Z2842 120),Z4083,Z1500⟩⟩,⟨⟨Z305,(R u101 Z1892 101),(R u64 Z3276 64),Z305⟩,⟨(R u12 Z783 12),(R u44 (R u12 Z2230 12) 44),Z3875,(R u12 Z783 12)⟩,⟨(R u120 Z1228 120),(R u114 Z2589 114),Z4018,(R u120 Z1228 120)⟩,⟨Z1559,(R u121 Z2932 121),Z4105,Z1559⟩⟩,⟨⟨(R u12 Z475 12),(R u101 Z1985 101),Z3452,(R u12 Z475 12)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z2313 101),Z3946,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u92 Z1325 92),(R u114 Z2675 114),Z4039,(R u92 Z1325 92)⟩,⟨(R Z1656 u128 128),(R u121 Z2973 121),Z4130,(R Z1656 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1765,(R u121 Z3029 121),(R u65 Z27 65)⟩,⟨Z558,(R u121 Z2093 121),Z3574,Z558⟩,⟨Z1027,Z2372,Z3982,Z1027⟩,⟨(R u92 Z1435 92),(R u101 (R u85 Z2746 85) 101),Z4067,(R u92 Z1435 92)⟩⟩,⟨⟨(R u65 Z129 65),Z1845,(R Z3205 u128 128),(R u65 Z129 65)⟩,⟨Z709,Z2196,Z3763,Z709⟩,⟨(R u85 Z1111 85),Z2465,Z4000,(R u85 Z1111 85)⟩,⟨Z1518,(R u120 Z2897 120),Z4089,Z1518⟩⟩,⟨⟨Z396,(R u101 Z1898 101),Z3317,Z396⟩,⟨Z806,(R u44 Z2234 44),Z3886,Z806⟩,⟨(R u57 Z1242 57),(R u114 Z2593 114),Z4022,(R u57 Z1242 57)⟩,⟨Z1572,(R u121 Z2936 121),Z4112,Z1572⟩⟩,⟨⟨Z503,(R u101 Z1996 101),Z3465,Z503⟩,⟨(R Z906 u50 50),(R u101 Z2322 101),Z3950,(R Z906 u50 50)⟩,⟨Z1341,(R u120 Z2679 120),Z4045,Z1341⟩,⟨(R u37 (R u1 Z1677 1) 37),(R u121 (R u114 Z2977 114) 121),Z4138,(R u37 (R u1 Z1677 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1797,Z3052,(R u65 Z63 65)⟩,⟨Z619,(R u121 Z2106 121),Z3615,Z619⟩,⟨(R u85 Z1060 85),Z2379,Z3986,(R u85 Z1060 85)⟩,⟨(R u92 (R Z1445 u76 76) 92),(R u120 (R u114 Z2791 114) 120),Z4074,(R u92 (R Z1445 u76 76) 92)⟩⟩,⟨⟨(R u12 Z161 12),Z1867,(R Z3210 u128 128),(R u12 Z161 12)⟩,⟨Z749,(R Z2220 u108 108),Z3830,Z749⟩,⟨(R u85 Z1171 85),(R Z2485 u128 128),Z4008,(R u85 Z1171 85)⟩,⟨Z1536,(R (R u120 Z2909 120) u128 128),Z4097,Z1536⟩⟩,⟨⟨(R u65 Z450 65),(R u101 Z1932 101),Z3325,(R u65 Z450 65)⟩,⟨Z823,(R u44 Z2240 44),Z3906,Z823⟩,⟨(R u121 Z1274 121),Z2639,Z4031,(R u121 Z1274 121)⟩,⟨(R Z1602 u127 127),(R u121 Z2940 121),Z4119,(R Z1602 u127 127)⟩⟩,⟨⟨(R Z507 u76 76),(R u120 Z2045 120),Z3509,(R Z507 u76 76)⟩,⟨(R u114 Z925 114),Z2348,Z3962,(R u114 Z925 114)⟩,⟨(R Z1365 u28 28),(R u120 (R u114 Z2686 114) 120),Z4050,(R Z1365 u28 28)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R u121 (R u114 Z2981 114) 121),(R Z4153 u127 127),(R u101 (R u65 Z1703 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1801,(R u121 Z3137 121),(R u65 Z68 65)⟩,⟨(R Z665 u69 69),Z2142,Z3707,(R Z665 u69 69)⟩,⟨(R u85 Z1073 85),Z2409,Z3992,(R u85 Z1073 85)⟩,⟨(R u85 Z1488 85),(R u114 Z2797 114),Z4079,(R u85 Z1488 85)⟩⟩,⟨⟨(R Z188 u76 76),(R u37 (R Z1888 u5 5) 37),(R u64 Z3268 64),(R Z188 u76 76)⟩,⟨Z777,(R u44 Z2225 44),Z3854,Z777⟩,⟨(R u120 Z1221 120),(R u114 Z2579 114),Z4014,(R u120 Z1221 120)⟩,⟨Z1544,(R u57 Z2922 57),(R Z4101 u127 127),Z1544⟩⟩,⟨⟨(R u12 Z470 12),(R u101 Z1937 101),Z3347,(R u12 Z470 12)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z2304 101),(R Z3917 u127 127),(R u21 (R u1 Z847 1) 21)⟩,⟨(R Z1310 u28 28),Z2647,Z4035,(R Z1310 u28 28)⟩,⟨(R u92 Z1637 92),(R u57 Z2950 57),Z4124,(R u92 Z1637 92)⟩⟩,⟨⟨(R u12 Z515 12),(R u120 Z2051 120),Z3524,(R u12 Z515 12)⟩,⟨Z941,Z2361,Z3968,Z941⟩,⟨Z1393,(R u120 Z2690 120),Z4054,Z1393⟩,⟨(R u114 Z1750 114),(R u57 Z3010 57),(R Z4161 u127 127),(R u114 Z1750 114)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
