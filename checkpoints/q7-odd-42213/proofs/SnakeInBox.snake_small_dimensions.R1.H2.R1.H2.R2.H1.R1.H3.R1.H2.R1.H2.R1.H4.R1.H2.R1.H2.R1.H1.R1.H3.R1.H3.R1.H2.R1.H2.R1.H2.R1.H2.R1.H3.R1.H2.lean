import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s2608772 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12148170899) (lf 8265118743802991411352) (lf 116558433779736)) (node (lf 7674566190327676371080) (lf 103916399665309) (lf 66527500754985) (lf 98967321215016)) (node (lf 981886983818403986) (lf 1630279) (lf 2040055) (lf 14227955796)) (node (lf 12148121765) (lf 53331750363153) (lf 3506485) (lf 12148121765))) (node (node (lf 11074084997) (lf 1396149973036613654) (lf 123709890977949) (lf 116558702215196)) (node (lf 46731190542357) (lf 1564735) (lf 16712016041) (lf 109963242962996)) (node (lf 855771900802154638) (lf 1646665) (lf 2056411) (lf 138553901154406)) (node (lf 11879653543) (lf 8265082710607389065360) (lf 3162443) (lf 11879653543))) (node (node (lf 1122313) (lf 12953493657) (lf 53332690001951) (lf 117658348077086)) (node (lf 1237015) (lf 105015642808479) (lf 16040911055) (lf 12214689846)) (node (lf 53328528744465) (lf 8560262142083443753096) (lf 8389599329) (lf 53328528744465)) (node (lf 12685025453) (lf 990909030104334484) (lf 3506535) (lf 12685025453))) (node (node (lf 7379382255801213173892) (lf 12685107355) (lf 129757942939812) (lf 13423108168)) (node (lf 7895918115861830975622) (lf 1614019) (lf 2056439) (lf 14228676692)) (node (lf 8264866511433774596240) (lf 13758931085) (lf 3408153) (lf 8264866511433774596240)) (node (lf 1450033) (lf 123709622509769) (lf 116557896908816) (lf 1450033)))) (node (node (node (lf 1597573) (lf 1387141674136010772) (lf 16846135515) (lf 15771828248)) (node (lf 7674638256168252833928) (lf 106115557138589) (lf 16712016103) (lf 109962437656616)) (node (lf 85837127663781805736230924) (lf 118211393167559) (lf 2023655) (lf 123159664394326)) (node (lf 1368103) (lf 15101206735) (lf 3506487) (lf 1368103))) (node (node (lf 11074183301) (lf 12282290327) (lf 123709890928845) (lf 136349911810076)) (node (lf 46732801187861) (lf 11732417495893935505438) (lf 2056427) (lf 126455917625396)) (node (lf 35736342749213) (lf 12101532530700077023240) (lf 139105067180221) (lf 16913358972)) (node (lf 483373) (lf 14698602707) (lf 3490133) (lf 483373))) (node (node (lf 40133852274697) (lf 16711590041) (lf 123709823844512) (lf 138549069316126)) (node (lf 47830433718279) (lf 7084410014100092207262) (lf 16040714415) (lf 13087801408)) (node (lf 123705863954589) (lf 1794253) (lf 211114555015232) (lf 123705863954589)) (node (lf 15906218149) (lf 188022797295638) (lf 3252619) (lf 15906218149))) (node (node (lf 112709673787525) (lf 12550824091) (lf 1612349146718330918) (lf 14362632278)) (node (lf 1261021641035644936) (lf 1613893) (lf 2056419) (lf 16643981379)) (node (lf 319523) (lf 5436465223) (lf 3391773) (lf 319523)) (node (lf 11879702697) (lf 119311441666201) (lf 136349106503696) (lf 11879702697)))) (node (node (node (lf 1335443) (lf 103915996881045) (lf 1810525) (lf 10469269532)) (node (lf 10403111059) (lf 139101174472861) (lf 15638257865) (lf 126455112319016)) (node (lf 8117414157133615890572) (lf 118210990497927) (lf 16577781943) (lf 136353804124246)) (node (lf 127005875298439) (lf 14027432137) (lf 3440961) (lf 127005875298439))) (node (node (lf 4764852231) (lf 12282405033) (lf 123709890863261) (lf 92369580261406)) (node (lf 117110136283283) (lf 106115691372719) (lf 16980484301) (lf 138550545711156)) (node (lf 53328528793625) (lf 119310502125705) (lf 139104999932092) (lf 53328528793625)) (node (lf 1532077) (lf 1744981) (lf 3490135) (lf 1532077))) (node (node (lf 110511187370119) (lf 16711491737) (lf 1892579) (lf 12080930868)) (node (lf 118207768879239) (lf 12953575613) (lf 16040960209) (lf 123158187999296)) (node (lf 123708011454623) (lf 1053962173398220994) (lf 3482023) (lf 123708011454623)) (node (lf 1433647) (lf 972895731106496662) (lf 3416479) (lf 1433647))) (node (node (lf 112711552966797) (lf 35738221977629) (lf 131407143297191) (lf 15436374118)) (node (lf 10805780631) (lf 14295834821) (lf 1859763) (lf 117661166649416)) (node (lf 1859747) (lf 14027448519) (lf 3375401) (lf 1859747)) (node (lf 12953460909) (lf 123709622493337) (lf 10200834072) (lf 12953460909)))) (node (node (node (lf 4630585349) (lf 170428463505446) (lf 68725987057693) (lf 100066027552796)) (node (lf 1220629) (lf 139100905906333) (lf 16712016073) (lf 100067638165556)) (node (lf 86441664369572614550765582) (lf 7896134315035445444742) (lf 136905708339416) (lf 15772418144)) (node (lf 1384489) (lf 15101206729) (lf 3375433) (lf 1384489))) (node (node (lf 13355835527) (lf 16711688375) (lf 139103053717661) (lf 10603749406)) (node (lf 117108525670533) (lf 12953575583) (lf 16980484269) (lf 116560447045686)) (node (lf 35736342732825) (lf 7969930299079227113608) (lf 16779231422) (lf 35736342732825)) (node (lf 1532067) (lf 121510330671253) (lf 3514795) (lf 1532067))) (node (node (lf 110512261111941) (lf 1116998272785121432) (lf 129757943185604) (lf 12886237248)) (node (lf 118208171532423) (lf 12953559217) (lf 1071986469257216176) (lf 136352327729216)) (node (lf 123705863905425) (lf 14832771277) (lf 3293455) (lf 123705863905425)) (node (lf 16040468655) (lf 123709622509781) (lf 9663963152) (lf 16040468655))) (node (node (lf 113810124972175) (lf 68723570810909) (lf 9076870068535266164902) (lf 16643981347)) (node (lf 102815008792731) (lf 117111747289221) (lf 991285) (lf 138551887888456)) (node (lf 10773096719422698307588) (lf 16040714383) (lf 3522857) (lf 10773096719422698307588)) (node (lf 12953460881) (lf 136904298930377) (lf 100065759117336) (lf 12953460881))))) (node (node (node (node (lf 1106053) (lf 12550856883) (lf 9150562459341049888920) (lf 117657945423896)) (node (lf 7674638247921714299016) (lf 139100906021045) (lf 57731273269289) (lf 100066832859176)) (node (lf 1286173) (lf 56630151028807) (lf 16712130791) (lf 15772319828)) (node (lf 11611185285) (lf 12396644407632502292496) (lf 3359031) (lf 11611185285))) (node (node (lf 10000375941) (lf 12282388647) (lf 139103053766869) (lf 117658213859356)) (node (lf 29138736029701) (lf 35738356211743) (lf 15638012073) (lf 116560312827956)) (node (lf 855771350710796430) (lf 57729259986953) (lf 2056379) (lf 16643981419)) (node (lf 97318121808009) (lf 14430150867) (lf 3244363) (lf 97318121808009))) (node (node (lf 40133852209159) (lf 16711688373) (lf 1843297) (lf 123155906297886)) (node (lf 47830433718291) (lf 12819292335) (lf 16040911023) (lf 136351656640566)) (node (lf 53330676293657) (lf 12175328519692063703106) (lf 8389599297) (lf 53330676293657)) (node (lf 15906250925) (lf 990910679573102740) (lf 3539303) (lf 15906250925))) (node (node (lf 7379454317793297612932) (lf 16845873339) (lf 1892455) (lf 14227767331)) (node (lf 7896026202252887867526) (lf 1630403) (lf 2023651) (lf 14362894422)) (node (lf 8265006124671624773784) (lf 15906611405) (lf 3473689) (lf 8265006124671624773784)) (node (lf 35737416622121) (lf 136904298930391) (lf 117657408552976) (lf 35737416622121)))) (node (node (node (lf 1204359) (lf 12685058213) (lf 14832853147) (lf 136349643374616)) (node (lf 1812111379) (lf 139101174472885) (lf 15638257865) (lf 116559507521576)) (node (lf 86322065875085) (lf 127007486189767) (lf 2023639) (lf 126458199326806)) (node (lf 56628540153895) (lf 123709085573265) (lf 3522871) (lf 56628540153895))) (node (node (lf 13221666949) (lf 105015642742935) (lf 139103322218709) (lf 138548935098396)) (node (lf 83418980840616371454885892) (lf 106115691405495) (lf 2072813) (lf 12080472116)) (node (lf 53328528793629) (lf 12101532530700077006856) (lf 139104127525053) (lf 138555109113976)) (node (lf 10994736881380318609442) (lf 14430134419) (lf 3359063) (lf 10994736881380318609442))) (node (node (lf 40134926016521) (lf 12953395353) (lf 123709823778976) (lf 11274616867)) (node (lf 47832447000599) (lf 1581121) (lf 16040911055) (lf 109964048269376)) (node (lf 123705863954585) (lf 1695939) (lf 3260675) (lf 123705863954585)) (node (lf 15906349229) (lf 188022327394326) (lf 3449251) (lf 15906349229))) (node (node (lf 95118293082253) (lf 16845856923) (lf 1612345848116068390) (lf 15033172003)) (node (lf 1261025489527685128) (lf 11953868503918561476612) (lf 2056403) (lf 16644595832)) (node (lf 1351843) (lf 6376005711) (lf 3490079) (lf 1351843)) (node (lf 12953460911) (lf 136903762043033) (lf 138548129792016) (lf 12953460911)))) (node (node (node (lf 1597587) (lf 846776247694688404) (lf 68725718605853) (lf 10940022812)) (node (lf 12013723795) (lf 103915996946589) (lf 2040041) (lf 11275165736)) (node (lf 1302559) (lf 127007083520135) (lf 16577650871) (lf 138552827412566)) (node (lf 6715398561535624495238) (lf 15101206733) (lf 3506497) (lf 6715398561535624495238))) (node (node (lf 10134560903) (lf 12282405017) (lf 139103322218653) (lf 98966650126366)) (node (lf 117108525703317) (lf 12953575607) (lf 16980484269) (lf 105565330604086)) (node (lf 35736342749201) (lf 128106595147913) (lf 139104060407996) (lf 35736342749201)) (node (lf 1925293) (lf 1531274456545656852) (lf 3539287) (lf 1925293))) (node (node (lf 110512261111943) (lf 864791196094234776) (lf 15906709701) (lf 12214255651)) (node (lf 118209782161559) (lf 12953575601) (lf 16040960177) (lf 126456722931776)) (node (lf 123705863938201) (lf 1679437) (lf 3547567) (lf 123705863938201)) (node (lf 4228243495) (lf 1108004270019068054) (lf 3383707) (lf 4228243495))) (node (node (lf 774704907479523460) (lf 68723839311925) (lf 9076870068535266394310) (lf 1925155)) (node (lf 10805780629) (lf 117111478853765) (lf 1126035161941164210) (lf 123158724870216)) (node (lf 1351717) (lf 16040730831) (lf 3424553) (lf 1351717)) (node (lf 11879686289) (lf 136903762026697) (lf 10939990040) (lf 11879686289)))) (node (node (node (lf 2483134469) (lf 170428463505430) (lf 68725718556701) (lf 105563585773596)) (node (lf 15944596496403) (lf 7084401006900703232156) (lf 16712016041) (lf 105565196386356)) (node (lf 105014166282391) (lf 8486430125394151096454) (lf 2072827) (lf 136354475212896)) (node (lf 10920940892388331929636) (lf 123709085524113) (lf 3457353) (lf 10920940892388331929636))) (node (node (lf 11208417415) (lf 16711606441) (lf 139103053652125) (lf 13087522846)) (node (lf 117110136348821) (lf 105015911309471) (lf 15906480301) (lf 117659958689846)) (node (lf 53328528777241) (lf 8560226109437932765320) (lf 16779165886) (lf 53328528777241)) (node (lf 1053944579064430754) (lf 990910679573217476) (lf 3539297) (lf 1053944579064430754))) (node (node (lf 110511187435657) (lf 4228358203) (lf 129757943185572) (lf 1597475)) (node (lf 118209782210711) (lf 12953559201) (lf 130857723101360) (lf 138551351017536)) (node (lf 123708011454617) (lf 15906513101) (lf 3457297) (lf 123708011454617)) (node (lf 12819226791) (lf 119311441764553) (lf 92368640737296) (lf 12819226791))) (node (node (lf 1187857) (lf 106115557187765) (lf 9076870067985174806694) (lf 16644333688)) (node (lf 120407194837147) (lf 13758931077) (lf 1024085) (lf 117661971955796)) (node (lf 10773132750418740527108) (lf 1712209) (lf 3244331) (lf 10773132750418740527108)) (node (lf 7084346957107568115856) (lf 123709622395033) (lf 105563317338136) (lf 7084346957107568115856))))) (node (node (node (node (lf 1204357) (lf 6863008549520194945170) (lf 9150593986187843141784) (lf 123155503644696)) (node (lf 7674638256168252850316) (lf 139100906021021) (lf 66527500509225) (lf 105564391079976)) (node (lf 85835946946058649289785356) (lf 56630687899719) (lf 16712130775) (lf 136353669906516)) (node (lf 12148056197) (lf 123709085573321) (lf 3408183) (lf 12148056197))) (node (node (lf 11074117765) (lf 12819292327) (lf 121510733455517) (lf 123155772080156)) (node (lf 46730922074117) (lf 34638576148511) (lf 1941739) (lf 117659824472116)) (node (lf 1318945) (lf 12101532530700077023300) (lf 16846119099) (lf 16644923512)) (node (lf 11342749833) (lf 14698586323) (lf 3178833) (lf 11342749833))) (node (node (lf 22541666164741) (lf 12148088985) (lf 12986944728738600452128) (lf 126454441230366)) (node (lf 30238650343447) (lf 12819292319) (lf 1958095) (lf 138550679928886)) (node (lf 88521357631633) (lf 1695949) (lf 8389402689) (lf 88521357631633)) (node (lf 12684992677) (lf 1761367) (lf 3285391) (lf 12684992677))) (node (node (lf 1155085) (lf 12819325083) (lf 61029808136231) (lf 14228414548)) (node (lf 1253401) (lf 1728707) (lf 2023635) (lf 15033983072)) (node (lf 1335331) (lf 15906480269) (lf 3490073) (lf 1335331)) (node (lf 35737416605737) (lf 123709622509721) (lf 123154966773776) (lf 35737416605737)))) (node (node (node (lf 1335431) (lf 12685058197) (lf 14698569883) (lf 138548666662936)) (node (lf 10134659219) (lf 106115557073053) (lf 15638257833) (lf 117659019165736)) (node (lf 103914386137229) (lf 113812943986823) (lf 2023607) (lf 14362173526)) (node (lf 127005338443943) (lf 14027448465) (lf 3162431) (lf 127005338443943))) (node (node (lf 13221798021) (lf 9076653868811560468630) (lf 123709890928797) (lf 10603487262)) (node (lf 117108257235091) (lf 106115691405471) (lf 1941709) (lf 15772057652)) (node (lf 18144022437905) (lf 119311039013063) (lf 139105000063196) (lf 18144022437905)) (node (lf 1433773) (lf 14698569875) (lf 3408215) (lf 1433773))) (node (node (lf 40134926082057) (lf 16711688361) (lf 123709555343520) (lf 11275624488)) (node (lf 47832447049751) (lf 4362592305) (lf 16040911023) (lf 116561118134336)) (node (lf 106113677910161) (lf 1794255) (lf 3326211) (lf 106113677910161)) (node (lf 15906218125) (lf 1540282755446259734) (lf 3187075) (lf 15906218125))) (node (node (lf 112710479126669) (lf 9224227824150620029082) (lf 13208364209916567142438) (lf 15033720928)) (node (lf 1261025489527668744) (lf 117111747322053) (lf 2056371) (lf 16913031292)) (node (lf 1368227) (lf 7449747535) (lf 3195173) (lf 1368227)) (node (lf 11879702673) (lf 123709622493385) (lf 85772107743256) (lf 11879702673)))) (node (node (node (lf 873787397950718084) (lf 1499191) (lf 68725987057749) (lf 92369446043676)) (node (lf 14161240211) (lf 139100905971885) (lf 1908937) (lf 136350717116456)) (node (lf 52231030431759) (lf 127008023109831) (lf 2039929) (lf 126458870415456)) (node (lf 8486285992611741450374) (lf 123709085556881) (lf 3227973) (lf 8486285992611741450374))) (node (node (lf 11208302727) (lf 16711606453) (lf 139103053717709) (lf 100066161770526)) (node (lf 117108257235077) (lf 106115691307167) (lf 15906480301) (lf 13087719478)) (node (lf 53330676293663) (lf 119311039013061) (lf 16779231470) (lf 53330676293663)) (node (lf 1433763) (lf 121510599237829) (lf 3318163) (lf 1433763))) (node (node (lf 110510650499205) (lf 1116992775226982552) (lf 15637979301) (lf 12215148598)) (node (lf 118208171532435) (lf 12953575585) (lf 130857723298000) (lf 12885778496)) (node (lf 106113677893777) (lf 5436448837) (lf 3383707) (lf 106113677893777)) (node (lf 11879702695) (lf 1108004270018969750) (lf 3178881) (lf 11879702695))) (node (node (lf 918828892453707908) (lf 68723839311901) (lf 9076870068535266394278) (lf 1335403)) (node (lf 32437673631771) (lf 13490495621) (lf 1024121) (lf 126457259802696)) (node (lf 29140078370853) (lf 16040714439) (lf 3457321) (lf 29140078370853)) (node (lf 12953460905) (lf 119311307448473) (lf 92369177608216) (lf 12953460905)))) (node (node (node (lf 9463472261) (lf 170427993604118) (lf 123709890978005) (lf 13087506460)) (node (lf 15944596496389) (lf 9298023808194401632412) (lf 15638012073) (lf 12080144436)) (node (lf 720663361889681550) (lf 8486466154191170060422) (lf 16980599003) (lf 138553498501216)) (node (lf 10920940888539839889416) (lf 14027399313) (lf 3490121) (lf 10920940888539839889416))) (node (node (lf 13355901063) (lf 16711606425) (lf 8265136760400524181660) (lf 109961766567966)) (node (lf 117110136283269) (lf 12819325111) (lf 1957999) (lf 123157516910646)) (node (lf 53330676293661) (lf 8560262138234951729288) (lf 16510730430) (lf 53330676293661)) (node (lf 3288703013) (lf 990910679573217428) (lf 3359079) (lf 3288703013))) (node (node (lf 110512261243017) (lf 4228341787) (lf 127558517031076) (lf 1597603)) (node (lf 118209782145159) (lf 869299194305052832) (lf 130857454665904) (lf 13423370312)) (node (lf 123708011454609) (lf 14832738501) (lf 3277077) (lf 123708011454609)) (node (lf 16040452263) (lf 136903762043093) (lf 98965710602256) (lf 16040452263))) (node (node (lf 82209907429036952849072136) (lf 106115557187741) (lf 1908841) (lf 16912449571)) (node (lf 120407060603027) (lf 14295801989) (lf 1024053) (lf 123159530176596)) (node (lf 11611218085) (lf 53331750412361) (lf 3309867) (lf 11611218085)) (node (lf 12282405043) (lf 136904298930329) (lf 13087473688) (lf 12282405043))))) (node (node (node (node (lf 1335429) (lf 1482805) (lf 9150593986187708924056) (lf 126454038577176)) (node (lf 7674638256168252850312) (lf 106115557138605) (lf 1908967) (lf 13087604776)) (node (lf 85837127663781805736280084) (lf 56630687883271) (lf 16712130743) (lf 138552693194836)) (node (lf 6641602578041397330052) (lf 14027448521) (lf 3473719) (lf 6641602578041397330052))) (node (node (lf 13221601413) (lf 12819292311) (lf 139103053766813) (lf 126454307012636)) (node (lf 46732801155093) (lf 34638307647519) (lf 1958123) (lf 123157382692916)) (node (lf 18144022470681) (lf 12101532526851584983048) (lf 2072701) (lf 16912449643)) (node (lf 8560081976655523119240) (lf 14295916691) (lf 3391829) (lf 8560081976655523119240))) (node (node (lf 22541666230281) (lf 16711590057) (lf 123709823844560) (lf 136350046027806)) (node (lf 47830836387863) (lf 12819226783) (lf 1958063) (lf 12885450816)) (node (lf 106113677910173) (lf 1679555) (lf 8120967233) (lf 106113677910173)) (node (lf 11611185293) (lf 188022797295686) (lf 3482023) (lf 11611185293))) (node (node (lf 9887797121270329483268) (lf 16845889723) (lf 1612349146718330950) (lf 14362001443)) (node (lf 1261025489527685140) (lf 1859779) (lf 2023603) (lf 15436636262)) (node (lf 303139) (lf 8707854109071898083468) (lf 3522841) (lf 303139)) (node (lf 35737416572945) (lf 136903762043081) (lf 126453501706256) (lf 35737416572945)))) (node (node (node (lf 1597575) (lf 12148056213) (lf 1126020867820241050) (lf 86871887822876)) (node (lf 12013707411) (lf 139101174472877) (lf 16712016103) (lf 123156577386536)) (node (lf 8117414157133615939732) (lf 127008023060679) (lf 16577781975) (lf 15772336214)) (node (lf 127005875364007) (lf 123709085556937) (lf 3375425) (lf 127005875364007))) (node (node (lf 1105927) (lf 12953510069) (lf 139103322218701) (lf 10940039198)) (node (lf 117108525670547) (lf 12953575611) (lf 1941677) (lf 136351522422836)) (node (lf 35736342749209) (lf 114912455614601) (lf 139105000063164) (lf 35736342749209)) (node (lf 1417379) (lf 8043744303020015894674) (lf 3473751) (lf 1417379))) (node (node (lf 110510650499207) (lf 16711688345) (lf 1013430876934635680) (lf 12080021539)) (node (lf 118207768879251) (lf 11806208975238779502624) (lf 16040714415) (lf 117660629778496)) (node (lf 123705863954577) (lf 1794243) (lf 3350935) (lf 123705863954577)) (node (lf 8707709976289488437388) (lf 1108004270019068102) (lf 3219847) (lf 8707709976289488437388))) (node (node (lf 112711552868493) (lf 1548349) (lf 128108608413863) (lf 15435874339)) (node (lf 88520954929301) (lf 13758963909) (lf 1859795) (lf 116561655005256)) (node (lf 1466531) (lf 5302181903) (lf 3227941) (lf 1466531)) (node (lf 11879686313) (lf 136904298930389) (lf 86871619387416) (lf 11879686313)))) (node (node (node (lf 1409359877) (lf 34638307581975) (lf 53332555767837) (lf 98966515908636)) (node (lf 7748434236364146507923) (lf 139100905971869) (lf 1908905) (lf 138549740404776)) (node (lf 86441664369572614550798358) (lf 127008023044231) (lf 16712016089) (lf 15033262176)) (node (lf 8486322024707295297670) (lf 14027432081) (lf 3342661) (lf 8486322024707295297670))) (node (node (lf 13355786375) (lf 12953510041) (lf 121510330736797) (lf 105563719991326)) (node (lf 117110136316053) (lf 12953575599) (lf 16980484301) (lf 109963377180726)) (node (lf 18143888220177) (lf 8560262142083443769540) (lf 137455464202430) (lf 18143888220177)) (node (lf 1532079) (lf 121510599237781) (lf 3375457) (lf 1532079))) (node (node (lf 110511187370117) (lf 1116998272919339160) (lf 15906414757) (lf 12885426211)) (node (lf 118209782145171) (lf 106115691323553) (lf 130857723297968) (lf 15772155968)) (node (lf 123708011454621) (lf 14027432133) (lf 3178765) (lf 123708011454621)) (node (lf 12819243183) (lf 1108003719927611542) (lf 3211649) (lf 12819243183))) (node (node (lf 9961593105863934074886) (lf 33538661785629) (lf 9076843046387410583718) (lf 1925283)) (node (lf 50029859676187) (lf 14295867589) (lf 991317) (lf 136352864600136)) (node (lf 29139809902597) (lf 13893165199) (lf 3506473) (lf 29139809902597)) (node (lf 11879653521) (lf 136903762026649) (lf 98966247473176) (lf 11879653521)))) (node (node (node (lf 10000343173) (lf 1396149973036613654) (lf 139103322218715) (lf 109961632350236)) (node (lf 29139004497941) (lf 9298010295745849426076) (lf 16712016073) (lf 13087703092)) (node (lf 855771900802187406) (lf 8486466157489704943750) (lf 16980598971) (lf 136354877866086)) (node (lf 10920940892388331929608) (lf 15101206673) (lf 3539273) (lf 10920940892388331929608))) (node (node (lf 13356032135) (lf 12953493673) (lf 9298167940976811278492) (lf 116558836432926)) (node (lf 6641530511650192507012) (lf 12819325087) (lf 1958119) (lf 126456051843126)) (node (lf 35736342700049) (lf 8560262142083443769480) (lf 137455464202430) (lf 35736342700049)) (node (lf 11879686309) (lf 972894631594852500) (lf 3457383) (lf 11879686309))) (node (node (lf 6198790635083801870468) (lf 12819341499) (lf 129757540286628) (lf 13422362659)) (node (lf 6715326495144419672198) (lf 565315) (lf 129757943038128) (lf 14227767363)) (node (lf 7084274890716363292816) (lf 15906480325) (lf 3375385) (lf 7084274890716363292816)) (node (lf 16040583343) (lf 119311441764505) (lf 105562780467216) (lf 16040583343))) (node (node (lf 97317584773257) (lf 139101174472891) (lf 66527500755017) (lf 16912769148)) (node (lf 120409073901723) (lf 7822338331541218279556) (lf 696373) (lf 126458065109076)) (node (lf 12148088997) (lf 53331750395977) (lf 3391797) (lf 12148088997)) (node (lf 12550840499) (lf 136903761928345) (lf 109961363914776) (lf 12550840499))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18a21e3c305078d 0xadc0dd472d8872 0x16ac1e642af855e 0x3ac397c55f0aaa) (w 0xf32399c4410e63 0x142c1e747358882 0x16ae2e985aa8e6f 0x16bc2a885bf08d5)) (q (w 0x120c0c583cd0aa3 0x174c2c145af860a 0x86c39dc55f0e73 0x39a39fc0e70e7b) (w 0x143416447418196 0x14d23a1c5350a76 0x14b23a2c4e509d6 0x1d2628e87478956))) (q (q (w 0xf243a5c5ab0abd 0x1d3e066821a8e9b 0xf4a3a8c51b0a59 0x3341e547538a16) (w 0xf4427283d48eab 0xefa3abc30907a3 0x1cd23acc0bd05e6 0x8940cb4735818e)) (q (w 0x944342419783b6 0x1d44358475b8db2 0x1d7e25586b08ebb 0x14ba3b0c4ab0e0d) (w 0x138429647638516 0x1b6c0a886488ecb 0xad40dd47678e3a 0xfcc35142ad855a)))) (q (q (q (w 0x1b3215ac6af0d42 0x1da636c86cb07e6 0x1dae1fb83ff0ddd 0x1dac37b83f50e09) (w 0x17fc1f986008ed7 0x1bca3b6c76b0c16 0x1bda3b7c3ff07fa 0x1dbe3b7871b07f6)) (q (w 0x182c2ff83f90c09 0x17442b4476f8ede 0x1dc628d85308ad3 0x1d6a3b9c0b70779) (w 0x12ac3a84775849e 0x1a523bcc6db0eef 0x1d6e3ad87750496 0x1a523bac28b0ee1))) (q (q (w 0x1d4a3bdc2450492 0xae429c477d8746 0x1e0625f85368eff 0x11622d3c5d10b4d) (w 0x127422c47838956 0x17ec126860a8f0b 0xeea3adc75b0bea 0x944357478785da)) (q (w 0x14ba3bdc77b0d02 0xc441ea47898a36 0xffc35743d58a16 0x1c0c157478b8d42) (w 0xbb41e1478d8cca 0x1e3e26381ba85db 0x9fc1478791894e 0x523c9c52f09ae))))) (q (q (q (q (w 0xe8c1de47958622 0x1e6614b85308f2f 0x15fa3cdc4390779 0x1bac00a479d8ba2) (w 0x12c429946eb8cf6 0x6ea3d0c43b0f3f 0x140428c42bd857a 0x16a62dc85a88f47)) (q (w 0x1e523d2c4150c19 0x10ac224479585c6 0x16f23d4c14b0f4f 0x12ac26a45bd8ba6) (w 0x1eae21784468ba7 0x1dc22bec57d0355 0x52c22647ad8856 0x102e20584488f5f))) (q (q (w 0x103a3d8c4330f31 0x5207ec3ad01fa 0xbb231dc62f0c76 0xbc41df42ed886e) (w 0x1ed628185188f67 0x1ede1ab835b08b1 0x1ee630082490d45 0x1eee2fb82350bf1)) (q (w 0x1eec11e82490d31 0x1ef62a286cc8f77 0x15ce2b985cb0b21 0x13ca2c8c2f108b9) (w 0xfcc28c45cb8a4a 0x1f0609a85ee8f7f 0x6ea3e1c51b0a69 0x6ea3e2c283052a)))) (q (q (q (w 0x15323e3c2850532 0x80404b454d8a9e 0x155c2e685a0812f 0x7140dd454f8686) (w 0x1f2610184f28aaf 0x16242d8c5b90b61 0x1f3628e84f28f97 0x11623e7c5450d65)) (q (w 0x12d41a847d1895a 0xb8c26e84d706e2 0x64c0dd81a10fa7 0x12a4290852303b6) (w 0x5b428185350a7a 0x686238846f007e 0x1352237c2250a79 0x6823eac4dd0386))) (q (q (w 0x686238850308de 0xf32237c3dd0a31 0x148c0dd47d78f96 0x1f6e3e5821c8fb3) (w 0x1cca3eec37109b9 0x16e42ce4733818e 0x159e2a985668b3b 0x28430b47df81da)) (q (w 0x1f8e02380ea8fc3 0x15e22e5c3a90b95 0x154c2c545798aa6 0x162e05080ec8aa7) (w 0xc9a0d5c57b0355 0x168c1a1457b809a 0x9ee13d81ba8b47 0xa0614982810375)))))) (q (q (q (q (q (w 0x3ee29080fb081d 0x15823f2c4ab08b5 0xc922bfc57f0ba2 0x28430f459d8b3a) (w 0x166e2e3859a8ba3 0x29c3f047e78ac6 0x1fa603581ce8fc3 0x186a3f5c4b908b5)) (q (w 0x15823f6c1430276 0x8e436d47ef8b4e 0x15d62e385748fe3 0x1d2c1e547f38ac6) (w 0x1fde06587410feb 0x32c3fcc7db0795 0x1f6625487d88ff7 0x39a399c1310e65))) (q (q (w 0xa8c10f47fd8132 0x200628d85368fff 0x18d2401c2a1043d 0xbf422e4805818e) (w 0x72c131829c900f 0x2026162853e853b 0x15562aa85830439 0x1f9c0754583818a)) (q (w 0x202e063863c8fcf 0xd02406c2fd0785 0xbc41dd480f85e2 0x204e15f853e9023) (w 0x13ca40ac3a307a5 0x204a134c26b04d2 0x1f2c1e5426b8a46 0xa1c13d42218442)))) (q (q (q (w 0x205e1fb851884f7 0x206622e835f08b5 0x135a40dc3a3077d 0x3b240ec4dd06b6) (w 0x1340cf481f8fe6 0x208e05086189043 0x11da412c2f10ded 0x209e281848908a2)) (q (w 0xf3a414c4cd0375 0x35c375482b8752 0x20be1598538905b 0x1ca413d48318a26) (w 0xa340dd48338516 0x114423a427d84fa 0x10bc1c7844e906b 0x16fe2e385be906f))) (q (q (w 0x1bba41cc3890899 0x11541df483b893e 0xe6424a84dc88ab 0x20fe07c826c907b) (w 0x1bd240ac3d91029 0x1c1a420c4850902 0x211627a884389ee 0x76c115803b0325)) (q (w 0x211e255852e8457 0xe8c424c0b7077d 0xd961b280749097 0x1c7a2a6c54d0001) (w 0xc14110484d8316 0xaf616182bc909f 0x13ca428c4ab08bd 0x1f6429b426384c6))))) (q (q (q (q (w 0x215621583bc90a7 0x215e25682ef08b1 0x2166147827f0375 0xa7e0d681b7053d) (w 0x1f6242dc45108e5 0x217629e8539098e 0x14b442fc4e908bd 0x6ec15f853890c3)) (q (w 0x138429e48638fb2 0x5b4115453b8a76 0x8160b782048457 0xc6a18fc2e3063d) (w 0xb8c18c431b85c6 0xebe17283ae8633 0x1d5a17fc2e105fd 0x5b40c9453d87c2))) (q (q (w 0x6560b681948327 0x61a18ec2e30639 0x5b40cb418782d6 0x11be282846e832f) (w 0x212a14ec5290539 0xb7c175452987be 0x5e60b3817885d7 0xf520bdc16702f5)) (q (w 0x3343ff43d581b2 0x6ce0d987d28eaf 0xd0a000c54b0001 0x171c2ad43438b42) (w 0x156e2dc85648a97 0x16322b2c5b90ad5 0x17341a1456b8b9a 0x15b62e7856c8687)))) (q (q (q (w 0x16522b7c5c90add 0x1714000458d8b92 0x15662da85588003 0x521a5c34b0029) (w 0xb8400a42e585ca 0x165632d801485c3 0x52171c2e30029 0xd1c00a42e785ce)) (q (w 0xd3e1a78014868f 0x522d0c6870029 0x1b8400a45b58dba 0x171636480148b73) (w 0x522e3c6ed0029 0x1ad400a45c98dc6 0x173e37380148b9b 0x522fec5fd0029))) (q (q (w 0x1a7c00a465b8dca 0x5630e80148d0f 0xd42009c01306a1 0x241a8461d8cba) (w 0x3e00783508013 0x16521a8c6770c39 0x5c4173459582ca 0x168632685a085cf)) (q (w 0x16e22dac6610b69 0x19642e245b98cca 0x171e33f85c68b8b 0x17322e4c6690b91) (w 0x19c42e745cd8caa 0x17f62f985fc8b9f 0x1a1a30ec66d0cb5 0x184c00a465b8ca2))))))) (q (q (q (q (q (q (w 0x197624a880e802b 0x4c37546778732 0x1a1e3928009001e 0x11da34fc2a30e9d) (w 0x154c10d46b58a22 0x12b41c984d48d93 0x1b860e585308dbb 0x1b8e35083050d51)) (q (w 0x1f0c29c81df0591 0xe2422346e58a36 0x1bb621c85328dcf 0x3b43e9c7ef0765) (w 0x203e20b80a10fdf 0x20fa425c51b0a71 0x59c0cd486583fe 0x8bc361419b82d2))) (q (q (w 0x21a6285884a90cf 0x21ae15982b90c69 0xce2000c0010ab9 0xc2439b455d861a) (w 0xd8c211868690db 0xd8e28d87890a62 0x1712437c4350f0d 0x21c6004800f0026)) (q (w 0x3aa439c2b905b9 0x3643754875809a 0x374416487781aa 0x21e62598788905b) (w 0x169243dc14710e5 0xf6c1e943438686 0xb1442545a58746 0x5a40b3819c90fb)))) (q (q (q (w 0x22060a6887290ff 0x18aa000c0010155 0x1372055c28b0512 0x1340ce4883897e) (w 0x84c2768530910b 0x222625f853a910f 0x12fc248830f08e5 0x223616286489117)) (q (w 0xb82447c3a30781 0x2f42e34891805a 0x22562ba819e9127 0x20ce145867f1065) (w 0x21c2448c16b1121 0x150436d48718dae 0x1dfc32448978a8e 0x226e062821c9133))) (q (q (w 0x21e244ec4c50f85 0x4c1714295852a 0x21740f882dc913f 0xf5a450c2b9028e) (w 0x7942be422b8456 0x63c23a41e383c6 0x3c2e441e58986 0x15f638780130012)) (q (w 0x1c3e289882d07a5 0x1cda451c0b10f65 0x14e2452c3110746 0x229e28d8295057a) (w 0x2172454c3a307ad 0xabc42948ab855e 0x14ea429c1f103d6 0x62c0ce48ad8572))))) (q (q (q (q (w 0x7e40a682dc915f 0x11cc0ee81ba829b 0x12cc274851f08ee 0x1a1a458c5330a62) (w 0x14ba459c3870722 0x77c43148b58a3e 0x22de14a88690f86 0x6ec3e284b30a5d)) (q (w 0x22ee00788909173 0x22f624784bf1069 0x22f425f81a110b5 0x154c2e148bd891e) (w 0x2306163885c917f 0x87a461c2930502 0x1fba462c0eb0e76 0x15cc16748c78822))) (q (q (w 0x3144624573833e 0xe8c1ee83bc9193 0x232615188c89197 0x3aa466c2970f41) (w 0x6ea3f9c19f0fe6 0x14d2467c1f103d6 0x157a468c4a70952 0x105436245838b06)) (q (w 0xc24188889e91a7 0x227e05882e28623 0xd4246ac1ff0425 0xb9c171816f0f9a) (w 0x235e05883be8f9b 0x170a46cc3ab05c9 0x204c0dd48db8ace 0x204e0f981ed0fb2)))) (q (q (q (w 0x237625884350ea1 0x237e26382c70a6d 0x84a409c81309b9 0x31432043b98772) (w 0x314151821a8c83 0x65e0cb81a691c3 0xda61b6836908cd 0x76043801d0109)) (q (w 0x1ffa1b6c50b1115 0x68423a47ff818a 0x222e28081a188e6 0x1132471c3750635) (w 0x143440048e5870a 0x142425f885291cf 0x23a625684de90a7 0x652475c4b90a65))) (q (q (w 0x11c601f81dd08e2 0xb92033c54f00cd 0x12ac3c4454f80a2 0x1172477c28b11db) (w 0xe941e048f189c6 0x12bc0c0845a91e7 0x115e22b83c091eb 0x116247bc45108b5)) (q (w 0x1a5a47cc48908a2 0xbc41e148fb8a8a 0x23fe1bd84da91fb 0x1dc2480c3050799) (w 0x682481c2910872 0x686281848908a2 0x212a482c3a30775 0xfb440849078a02)))))) (q (q (q (q (q (w 0x24261f688fc9023 0x14ca3cbc3d90f2d 0xe6426f490b8856 0x243e1cc844c921b) (w 0x5a410c491187c2 0x245606583ca9227 0xef248bc45109e5 0x146248cc3bb0056)) (q (w 0x2476282891b8932 0x39a407c13b101d 0x4ec20b87d38fa6 0x27c073491f8142) (w 0x248e0a180e69243 0x249605084170765 0x14ea493c3ff1235 0xfc43b94929898e))) (q (q (w 0x2e417983c28ee7 0x24b61cf844a9257 0x11ca3c0c5090f01 0x1424497c4cb0616) (w 0x142425f85349263 0x24d6262853a9267 0x24de13082890201 0x14ca49cc1c9030d)) (q (w 0x14ba49dc4ab0522 0x24f625c851b051e 0x1d1a49fc51b0f61 0x124c28c49418856) (w 0x251628d88de9287 0xf741e949478a02 0x140429c49498a0a 0x253605087f69297)))) (q (q (q (w 0xefa3cfc42f0f3d 0x1cda4a7c3bd06ba 0x123c28c4951862a 0xf0a4aac50312a7) (w 0xf41e949578852 0xe8c1ee8959879e 0x141428c495b8a0a 0x45c2b2858892bb)) (q (w 0x257e06288e10546 0x11ca4b0c3e70a31 0xf8c28c4963897e 0xbfc22e49658a0a) (w 0x25a625f81a092cf 0x25ae29b84e91115 0x1394298820d10a9 0x836215851909c2))) (q (q (w 0x14bc4b6c20b08b5 0x25c602480ea92df 0x21be1d183db10dd 0xd023cdc0b30f35) (w 0x134c16e4973870e 0x142c45b44d38f12 0x1384275895892eb 0x25e604c87b292ef)) (q (w 0x25024bdc4290891 0x2dc47e49418a36 0x25f61d383bc91fb 0x136a45ac4ab1169) (w 0xe9c3d9497f83ae 0x260e290840e9303 0xb8a4c2c3730a75 0xc2c19b498792b2))))) (q (q (q (q (w 0x262e17883369313 0x11324c6c357089d 0x124c3d1498f82b6 0x264e1d489589323) (w 0x1eca48ec3e71239 0x10443bb499589ca 0xe5c0368088932f 0x266e14b87709333)) (q (w 0x267628d8297108d 0x135a4cfc38709b9 0x262a4d0c4df06e6 0x262e1848387092a) (w 0x13724d1c4c909ad 0xc6c1e749a5898a 0x23f61fa88fc934f 0xf4a482c2f11209))) (q (q (w 0x13bc22c49a98752 0x20c628d88309357 0x24e622e893908b1 0x2b44c049ad89de) (w 0x26be21583ba815b 0x20024d8c42b0ea1 0x143440449b3897a 0x1434162822c9013)) (q (w 0x2400985b8936b 0x21924dbc703001e 0x1f641408865857e 0x26e60f981ed0376) (w 0xf441e9831711b1 0xdc18f48d98a1e 0x26ee19b834106ea 0x1f224dec50908e5)))) (q (q (q (w 0x142423c47c98a22 0x26fe1f7851888f3 0x14b43b8851f0aad 0x77401682ff06ba) (w 0x12ac239845908b6 0xfe44df8451104e 0x77624785030a32 0x714247c02d030d)) (q (w 0x209e22d855788b2 0x12ac3b8852d09d2 0x1f060a187c09383 0x17f2439c15110e5) (w 0x1824004800f0026 0x99613281008c13 0x270e1c2838f001d 0x86a473c2bd11cd))) (q (q (w 0x271e39c89c58196 0x14b40e5825f0375 0x49c49049c98a62 0x272e285882a9243) (w 0x1e1a25dc4bb08bd 0x16c41e447878852 0x1d3c06689cd8b12 0x273e24d864a8e9f)) (q (w 0x197a4e8c5450cd5 0xc1439949d38932 0x5a444249d5809a 0x63c41a488582ce) (w 0x275e25f883c906b 0x276627a84ab0cf9 0x229a4edc0090b29 0x150c33e88a78a1a)))))))) (q (q (q (q (q (q (q (w 0x8d433c867302ca 0x2774117865693bb 0x277e258878893bb 0x264c1ba8283001e) (w 0x142c1e886e50f86 0x142c45b89dd0ce6 0x904339816501a2 0xdd41d589da916f)) (q (w 0x276e33983d10ea6 0x165422683730011 0x107c4ed80cf01e2 0x212c0ef89c9085e) (w 0x594285851b0f86 0x23da078c8b70ce6 0xa8443445958956 0x19ba4edc913116f))) (q (q (w 0x16fc23449e188d2 0x1ea433149e38b0e 0x1ce43ab84f70c5a 0x11323d4c1690ae2) (w 0x17640acc159073e 0x66e3d4819b03ce 0x60426188b50375 0x12ac22d84d50416)) (q (w 0x197c337839908a2 0x66c23e84850902 0x90433c864b0cae 0x3c43338249048a) (w 0x2774329867302ca 0xfc427b866281e3 0x3c607883fd0cf2 0x276c10e80cb0ccd)))) (q (q (q (w 0x25d4316419b82d2 0x39c3a080c50cce 0x1ec430881390142 0x156c33981650a36) (w 0x3c42f8819b0b12 0x1d420cdc9dd0ca6 0x66c331842b13b2 0x13dc3d686628337)) (q (w 0x66e0cd86570516 0x1ea60cd82430cf1 0x1164217818505fd 0x1dc425589bf08b6) (w 0x120c337850308a2 0x11f4123864b0cbe 0x211a3d6c19b0cf2 0x1eb41fc851909c2))) (q (q (w 0x1eb60cd867908fa 0xfe428c84e30fc9 0x19e423e87ad0416 0x165433749d98336) (w 0x82c4ec865f0906 0x11f4123864b0f5a 0x162a2cac19b0cf2 0x26fc30886630272)) (q (w 0x156c28d85010f62 0x59c0b4819d0aee 0x17c4123864b0b2a 0x19e43d4865701e2) (w 0x2534308458b8336 0x11343d88667024a 0x198c27085050602 0xe6c1068519067e))))) (q (q (q (q (w 0x11c32f85d907f2 0x192c2c58041009a 0x17c44ee8653048e 0x162e0cd867901e2) (w 0x162c0cd84990cf1 0x1ea643c88628bb3 0x1eb64a385010f8a 0x19cc0b287ff0c5a)) (q (w 0x15c439c819b0cf2 0x176432f804d033a 0x17c40b381690b2a 0x3c64ee865301e2) (w 0x195a2cac0cb0439 0x19e407885d98486 0x19e42c589cf0336 0x267430840f18336))) (q (q (w 0x265428c419b8142 0x2640cd866307e6 0x8742c4855b01ce 0x195c0a181690196) (w 0x19ac12485f10486 0x66e4ee865301e2 0x66c333850512c1 0x140415089b28337)) (q (w 0x1ce42de891308d2 0x120c026819d0ae2 0x5a4337819b0cbe 0x192c12485f102ce) (w 0x66e4ee8653048e 0x218c2c5c1810fd5 0x134464862d099a 0xf9c22881a10cbe)))) (q (q (q (w 0x19cc0b281690cce 0x17c412186570286 0x19ac123864b0492 0x14644ee865301e2) (w 0x1ea2489c19b0a06 0x18443168297099a 0x6841e480a10882 0x13432f83f30cc6)) (q (w 0x156c2d880eb01ce 0x244c065821d0b12 0x50c0cd85030a32 0x92412185f10cae) (w 0x194c339816502d2 0x192c078866b13ba 0x1344e9419b848e 0x66a3d4c19d0343))) (q (q (w 0xf6c3d9419b8926 0xa2c42349138746 0x3c433585470cae 0x3c628d819b0cf2) (w 0x66e25f85091001 0x5a425e84cd13c1 0xf8c2828952928f 0x30418083d0929b)) (q (w 0x1ce42de821d08d6 0x15c43d4495382d2 0x19bc28c847d12a6 0x59c0b483e3129a) (w 0x192c28289dd0ca6 0x59e12485f1048e 0x27421f1c4bd0a75 0x19f4121865702ce)))))) (q (q (q (q (q (w 0xd7c17f416781e2 0x14fc27583d68ae3 0x26fc27d86628f53 0x2536078867d0a02) (w 0x253423e81a110fd 0x32c10e85870aea 0x91c124864b0be2 0x199c4ee865302d2)) (q (w 0x5a42ca416782ce 0x3c42a2867c8343 0x59e2ec81670cd6 0x19e407884f50cf9) (w 0xe9c45140f182ce 0x165609b80ec82cf 0x176623a83750631 0x267a43fc2f10781))) (q (q (w 0x25a433748a3898a 0x13f4327466f8906 0x9bc476494d81e2 0x3c427f864e92a7) (w 0x14c44a287c692c3 0x267e28089be932b 0x18424d9c9610cc6 0x3a404f89c10872)) (q (w 0x14641f9865f009a 0x32c2c4855b0a02 0x194c2f8864b0342 0x193c11c824f049a) (w 0x19f44b0866301e2 0x251c29a49cf929a 0x14c43e387fb0646 0x27c30884390a36)))) (q (q (q (w 0x16fc2ad892301d6 0x68406585870b12 0x193c339816502d2 0x19f44b0866301e2) (w 0x26520b4c143129a 0x27c31686110872 0x156c07580ed018e 0x3c4327867302ca)) (q (w 0x146c02689610cc6 0x22120b2c94d0cfa 0x5960b285770cde 0x192a0d0c3b511f1) (w 0x5a4329823b02ca 0x17c41f981430cbe 0x198c28088170a32 0x195c4d9866b12c2))) (q (q (w 0x13ac1e04165939e 0x596249816482d3 0x20d2191c4c710b1 0x13e433c45778a22) (w 0x3c432781650b7f 0x17c6274853482cb 0x11ba308c3eb1285 0x2584331862d8926)) (q (w 0xbfa0b2c1650cce 0x116421d864b805a 0x16fa329c53308b6 0x3c6078864f02ca) (w 0xf520b2c3a31291 0xf6c48245bf87c2 0x2b61fa80ac8c9f 0x220232bc3ed0ced))))) (q (q (q (q (w 0xf6c4c5465f83f2 0x199e21187488cc7 0x257a335c3db1149 0xfbc106466f825e) (w 0x19ce24989c0841b 0x14cc44384eb08ad 0x2ec14b84390a62 0x19de00988ba88af)) (q (w 0x12cc33cc1f309bd 0x11043d686368cfb 0x8723d6c6d70cb2 0x1b4c0bf86850316) (w 0xba425588f908c2 0x169c2d985530766 0x17ec06583c90b5a 0x7b42ef45ad8d66))) (q (q (w 0x39c264814109ba 0x21c425983870376 0xa5c28e851f0a66 0x105c30d8799119a) (w 0x1b5c32c85ad0822 0x1eb41e485b30ace 0x17ec06583f90da2 0x127c11a86b307fe)) (q (w 0xc843b483e70d9e 0x130444545ad8a2a 0x109c36988710ff7 0x13c410e87990316) (w 0x1e6241ac8cd09da 0x116a3ccc51d084e 0x2206255884709d2 0x194a442c297041e)))) (q (q (q (w 0x211c28c84e907ce 0xa5c36785050956 0x1352443c99b0872 0x194c26488a5866a) (w 0x13a40dd851908b2 0x22d4423818109c2 0x20d410982970956 0x32c1e485b30aa6)) (q (w 0x196444288870f5a 0x91c34282970dae 0x9242fd82350d66 0x266c21986d10872) (w 0x124c3cc88cd10e2 0x1e661af85328ca7 0x22c421a842310e1 0x11e426184c10f8a))) (q (q (w 0x140c39c821d0312 0x3ac36983010abe 0x196402685af0e62 0x1eb432987ed0dae) (w 0x1b3c065820d0da2 0x124c11a86b308de 0x157c4bc80e6906b 0x140c369818b0aaa)) (q (w 0x1b2c3b4851909ca 0xec428a8685106a 0x83436886530fda 0x17ec23786cf0196) (w 0x91c24982350d66 0x3a43a58914841b 0x1d2e065804d060a 0x1f6a41ac39b089d))))))) (q (q (q (q (q (q (w 0x4943f748858196 0x1134208804105d2 0xe64223833f066e 0xf2418087ad0da2) (w 0x1b2c2d68885122a 0x186c050818b0e96 0x32c12386850ca6 0x1b3424982350d66)) (q (w 0x7723a5c5fb041a 0x157c2d589150602 0x1004365804d01d2 0x1b4c28185190b5a) (w 0x19641e280cb0e96 0x1b3405086b30dae 0x17ec329861b041a 0x124c11a82470d0a))) (q (q (w 0x13a4105884683bb 0x203c174845908c2 0x16b436584ab009a 0x14144b285190da2) (w 0x91c34281dd0d9e 0x17ec10686cd0142 0x77624986530c36 0x116c106c35d0c95)) (q (w 0x77612481dc8a07 0x16b618280c30795 0x39a329c50d10f9 0x32c074474b8e9a) (w 0x21f618283ca8f5b 0xf5a442c0bd113d 0x5ea443c50b0752 0x129c414417b837a)))) (q (q (q (w 0xf5a253c50908f6 0x10c422548298a16 0xf644d7489f8726 0xcc01b83d09163) (w 0x23360a7811c9177 0x3aa482c4ef0781 0x15324a3c0c7025e 0x3c40d5454d81e2)) (q (w 0x78e07881e28357 0x1c42000c0f10001 0x180a078c60b07be 0x3c607883dd07ee) (w 0x3c437d83eb0c01 0x6fc26c43f78a2a 0x14043e144d98392 0x2536065874a9293))) (q (q (w 0x4c004800f0c39 0x55416e495f8e32 0x25e624b84d692c3 0xeac28980d707a5) (w 0x1e661ae87989317 0x1882191c3231001 0xb724cac0a7013e 0x11820e1c1cb0386)) (q (w 0x31c3a541838306 0x6dc14d499b825e 0xfd41e141b7835a 0x9b24d7c2f3016a) (w 0x11d24d9c4e909e2 0x33411049c1890e 0x8660c58218939f 0x27460c580c5043d))))) (q (q (q (q (w 0x13e439487630d59 0x12a625284a909ea 0x1c92096c12d01d5 0xba41d944a98952) (w 0x1d8e2b380e88d5b 0x14144ad83a3134d 0x27662ad892093a7 0x15524edc5090a6d)) (q (w 0xac17f49dd8196 0x116c247845893c3 0x1c662a38718891f 0x2462458c3a31161) (w 0x2024f2c42b0746 0x1404468407580ea 0xfa402d833e8103 0x14341628538867f))) (q (q (w 0x279e150853a91a3 0xc6a381c4f70e05 0x16ac43e49e9807e 0x27b60b9820893d7) (w 0x12a24f7c0390635 0xe0a254c6d70102 0x150c39243438686 0x1c0a1c1c4a90102)) (q (w 0x1ca404087251362 0x12a438c84a50706 0xcaa040c0810e4a 0x3242a6432b809a) (w 0x2e440640c38186 0x153418383ca8193 0x24fc39040c38186 0x1f0a183c7150c4e)))) (q (q (q (w 0x1dc21c1c4bf0a12 0x8bc36244a58822 0x51c0ab86428953 0x6740bd819e8daf) (w 0x67e0fc82dc82f7 0x2172381c0130cb5 0x1c0a38cc8a1051a 0x1ac2381c009001e)) (q (w 0x1442e347258a82 0x20363bb86b08e53 0x22862fb88ef0c19 0xcda49fc19108ed) (w 0xfec1cc89f1892a 0x12fc22889bc87f7 0x143411649bd890e 0x113e0ad844e93e7))) (q (q (w 0x20415986590579 0x11824f9c9f313eb 0x21824fbc4ab092a 0x12ac3b8826f13da) (w 0x1f0c12f878e90c3 0x5ac0e284e310ba 0x12ac24a89f708b2 0x1e3e040851b108e)) (q (w 0x5d60ba82770411 0x142422884bf1381 0x20be286882e84ef 0x1c0a236c18b08d9) (w 0x203420f842f113a 0x1b02381c0810d4e 0x20360408675114e 0x11624e0c4e908b1)))))) (q (q (q (q (q (w 0x194c31949ed89c6 0x142426687c293f3 0x27f6243845893f7 0x6240c582770e41) (w 0x28060c4827693ff 0xaba4fec45113f9 0x2040dd42af8102 0xab604082ac8377)) (q (w 0xa023e3c0810f8d 0x20413d42818102 0x9f6040827c84f7 0x216215ec0810579) (w 0x2043e248598102 0x218e04088628f8b 0x3a004c0810011 0x204009400f8102))) (q (q (w 0x229e04088a68027 0x22e24bac08112e9 0x20445548b98102 0x230e04088c29157) (w 0x204a467c081119d 0x20442948138102 0xc46040831090a7 0x239a4e4c0811391)) (q (w 0x2044dc48e78102 0x270e04089c29373 0xc8a33bc0810ced 0x150439340818102) (w 0x5b413b86708647 0x281615c88889407 0x196a419c4cd1065 0x4c2e3465b8012)))) (q (q (q (w 0xe144e18009140f 0x3c2e74385871e 0x196a1c7c0090026 0x116a32dc013001e) (w 0x12bc23049c3895e 0x1682504c49702fa 0x218a2d0c0090026 0xb1c4944a0b91be)) (q (w 0x6ea507c7c5141b 0x1e4429f4a11858e 0x281a3c8c4ed03fe 0x1f12503c009001e) (w 0x12ac2304a13898e 0xb1c29d4a15892e 0x17b405485f6942f 0x283c3b840a98fc2))) (q (q (w 0x286e2a186d09433 0x28760f481ef0375 0x6ea490c0c71241 0x5215dc2c10576) (w 0x560048013001e 0x1372160c8230bf1 0x1682411c3990946 0xaac0dd45a1801e)) (q (w 0x1d7c4bc42ab8562 0x287e1c4844a8563 0x125c4e0c4ab1381 0x233c16e4a218e8e) (w 0x1c9e40687269447 0x182a23bc5d908ed 0x18122ecc6290142 0x17ba406c6250142))))) (q (q (q (q (w 0x1faa307c60f0142 0x130c23a4a2582fa 0x6ec3ec8864944f 0x28a63ea87d890cb) (w 0x112a2a8c5511229 0x132426d4a2b86b6 0x1f1429581e9145b 0x12ac24b845a945f)) (q (w 0x28ce25c81ba9463 0x15c23b1c7630b65 0x15c622e845b0056 0x18cc4a5c2b91295) (w 0x28de2cd8328946b 0x1b0a460c8c110c5 0x28e612384f70462 0x15c24f5c9eb0abd))) (q (q (w 0xc1438f8451091a 0x7a441e4a3b8dee 0xbbc23041e9898e 0x7fc0dd483d895a) (w 0x12343e287eb0426 0x1c7c51d89fb08a2 0x4e43fb830502fe 0x146c3d886290bb2)) (q (w 0x1c6c33d83b10dee 0x211a3f5c72b0c16 0x146c0f48a3b8f8a 0x13ec39587eb03d3) (w 0x1c6c3bd823f0db2 0x13dc33d8a390332 0x151411f86d88fd7 0xba448f4a3d89ee)))) (q (q (q (w 0x5fc4ce8a150c52 0x1cac122860b0196 0x13dc51c87eb147a 0x110451a47eb848e) (w 0x1fac27d86b0946b 0x110c28087029473 0x1fac51c86af0a4e 0x131c1584a3d89ee)) (q (w 0x194414287c7143a 0xba43c742b18a4e 0x211c1588617123e 0x1a9c28d87a30802) (w 0x1dec2fb80cb147a 0x12840cc83c50762 0x1abc51c823b0d32 0xc7a158c7eb09ee))) (q (q (w 0x1dee19e834106e2 0x1d3e22082a30e9d 0x1a1a158c4ff0561 0x12bc26d47eb8712) (w 0x137a51cc4c5123f 0xfe44874a3d8722 0x28fe09780e6921f 0x1d563aa87cb0d3d)) (q (w 0x1a1a3e5c4411335 0x1a1a520c41f085e 0x20dc22488e5083e 0x1dc241bc6f70ede) (w 0x52c41b48e58f8e 0x268a41bc71b0c16 0xa1614287c7143a 0xa1445a8a1d1341))))))))) (q (q (q (q (q (q (q (q (w 0x6ea142c4970956 0x13c410189a1944e 0x290e28882bb045a 0x291622086530c8d) (w 0x28fa523c2510801 0x1f1c2984a3f818e 0x292e0b58a309493 0x17e23edc7db0791)) (q (w 0xabc4254a4d8472 0x24f41574a4f927a 0x2272529c53914a3 0x77434d4a558a02) (w 0x1f8e0a087e294af 0x296606381310e95 0x246a52dc7e30bb9 0x1d8c43e491b87f2))) (q (q (w 0x297620f85a08ec7 0x1a0a52cc44114b1 0x19445274a5f8472 0x8e434c4a618486) (w 0x298627f8a6094c7 0x2982531c24314c5 0x13fc52b4a618a02 0x21e44314a6194c2)) (q (w 0x21e642582c70f8a 0x1ada532c4b3055d 0x1a02533c6bd07f2 0x29943c44a6989fe) (w 0xbd40c2845c94cb 0x29ae2848a4e85eb 0xbbc33b838709bd 0x116c22c851d119e)))) (q (q (q (w 0x29b645a88ce8cef 0x211c45a84e90ced 0x20dc32346778956 0x29be27f86ae906f) (w 0x13dc53088ed0516 0x19de24a867694e3 0x1bca539c9e30439 0x3c2da4a758cee)) (q (w 0x292a53bc0130012 0x15fc1044a4b82e2 0x135c26188588aff 0x298427b86d88987) (w 0xafc0dd4a6194e2 0x7b426e4a718966 0x12cc0e084d694f3 0xa6426388e694f7))) (q (q (w 0x132426a4a7d8f8e 0x12cc15e853894ff 0x143428d867b0f12 0xcd40df84de9503) (w 0x23e40dfc48f08b6 0x1ed4281849308a2 0x140e249845111f2 0x13842718827108d)) (q (w 0x11623dac4930956 0x18920dfc493037e 0x237c3e348278272 0x237e255851b0f12) (w 0x23e63538a5913f1 0x211c47c8a7d0fc1 0x17dc48d81bf09d2 0x1e2c32886a104a6))))) (q (q (q (q (w 0x124c3da851909fe 0x29bc2558a610596 0x127c1fc87a2837f 0x146411e84008f17) (w 0xafc50847e18a0e 0x27e60f281ba91f3 0x116422d87990c95 0x124c255884709d2)) (q (w 0x1f8422187028c97 0xc8429383c50762 0xba42ce85c08e07 0x137c230846d06f6) (w 0x29ec0e081c5097a 0x33431988df0536 0x212c150825f0442 0x120c38186990316))) (q (q (w 0x13fc32886a90dc6 0x19cc3da85030c96 0xb2c1d884ab0926 0x29a40df832114c2) (w 0x121c47b41bf94de 0x140e28f8a328443 0x167625b843b0a59 0x170629684e9091d)) (q (w 0x140e29885030a65 0x117a14dc25f0535 0x10cc41a46e3838a 0x4cc3b786290bd2) (w 0x1bdc092812f0252 0x10341d741338e36 0x80c3e4826d012a 0x10361ec89e4812b)))) (q (q (q (w 0x24b2381c4951079 0x14440f24799829e 0x1f26248892e83cb 0x219241ac3dd13a5) (w 0x139c3c842818502 0x1c6615c87188f23 0x6fa3c8c16f0f21 0x1343d6483d846a)) (q (w 0x140414a8a0a90cb 0x1f2c31a86550a36 0x246c35e48df94c2 0x81c3dd86b711be) (w 0xa8410d48df8a02 0x157c42588f78e72 0x298438a8923125f 0x200a4e9c0cb0a02))) (q (q (w 0x27962af884b0e72 0x28460658a611246 0x146c4a484c71475 0x14040c58a110cda) (w 0x28ce43c86e49423 0x1bd24e9ca1113a5 0x1d02508c5011236 0x246c30f813913ca)) (q (w 0x274c3d88a110316 0x146c2808a610196 0x1d3c2f749d391be 0x17cc2808a6110f2) (w 0x279448d860493cb 0x140446f89d30bfe 0x1f2c43c863091bf 0x1a3a3e5c64d14c2)))))) (q (q (q (q (q (w 0x1a242fa87cb1236 0x25a441e850111be 0x1a260df8249037e 0x1d8c06388790c69) (w 0x1eec32a8501009a 0x219232ac2070d7e 0x195428080cb125e 0x219612486068ec7)) (q (w 0x237e2f988790bdd 0x237a497c2a3139d 0x62c182892f0492 0x298432a876310ca) (w 0x1ec430a46558a02 0x1f2c3fb868f0272 0x1d8e28d850114c2 0xc143b182490be9))) (q (q (w 0x1a2432a86910d06 0x19560df8969107a 0x1a0e27184ab12dd 0x137232ac2b10ca9) (w 0x28c2344c3870992 0x3b23b1c4e302fe 0x21723e5c13f0092 0x29ba3fbc50d057a)) (q (w 0x13b4116483d8caa 0x2834472485d89c2 0x2a0450988e690cb 0x282a46fc2950cf6) (w 0x11f4341c2950d06 0x2982473c51b0cf6 0x20f446f86c30e9e 0x1044356496f8caa)))) (q (q (q (w 0x16143bb878f0b4e 0x24cc38f818b0eae 0x146c53088e70c8e 0x1bdc41e88df0d86) (w 0x125434146ad8caa 0x191c341c51b0cf6 0x1bdc41e896f11cf 0x32c41b496f8caa)) (q (w 0x1a7c4734837819a 0x20dc1e485b30aa6 0x237c3618a6112de 0x20de32a86f7107a) (w 0x237c36180cd11cd 0x239e32a86f7107a 0x191c25e88f90a75 0xa5433d844114e6))) (q (q (w 0x1c7c41e88df0d86 0x25be32a851b1266 0xfea341c6830ded 0x111c20883b305d2) (w 0x156c3a0860b0ede 0x16142c483010b4e 0x191c0998757125e 0x25bc38d83990d06)) (q (w 0x24cc38f818b11ce 0x298437b86ad106e 0x20f446f86c30a36 0x283c42341338caa) (w 0xc140c5892f0c8e 0x19ec09989330e3e 0x237c361851b14c2 0x20f2099c655107a))))) (q (q (q (q (w 0x1c6a1d9c6550d06 0xecc323844103d2 0x20f433d86f7106e 0x7a632a81330d2a) (w 0xa5428d87631415 0xc143aa43b38cf6 0xecc32389330e3e 0x1b0c099869503d2)) (q (w 0x20f4530865511be 0x4e407341338a36 0xece2aa855e83d3 0xfee09e81430bd9) (w 0x18ea01ac0350675 0x24009800f10c6 0x1f0c26284c706a2 0x28430945858a02))) (q (q (w 0x131c45245a78be6 0x169c45c84610802 0x2674141820b0a32 0xec425588470926) (w 0x4cc1e285010a36 0x140451945ed837e 0x6fc12485ec8cab 0x135c0eb853a8bdb)) (q (w 0x1f1426384ab092a 0x191a341c51b108e 0x1bdc182892f142e 0x27ec38f818b0d06) (w 0x211c36187c5098e 0x19ec530851b11be 0x17b40df86ad8d2a 0x114424487fa8bdb)))) (q (q (q (w 0x17462e885fe8e83 0x17d62fa80a10c29 0xeba3aac18b109d 0x7fc20f84f30026) (w 0x1f140dd877113be 0x1d04445858b099a 0x140428d84510912 0xc1c05086068913)) (q (w 0xa8c06687550912 0xb042e888790c1e 0x149c1e285a70bea 0x1ec453084430762) (w 0x924280891b0a36 0x17b409981bf046a 0xc1e12f82c88267 0x4ce0df81330d59))) (q (q (w 0x4ca0dfc4010f45 0x882099c4f70562 0xb9a244c4510aae 0x133600780130012) (w 0x1bca15dc2bb0459 0x1cbc0734557937e 0x108c21a85a08b17 0x201c01483c28ba3)) (q (w 0x1b843a845ed85fa 0x1e409045f58a36 0x107c21789b68c1f 0x114424585908d5b) (w 0x108c21a86868dc3 0x1d560eb81ba8e5f 0x523b1ca370ac5 0x10e400ac423086a))))))) (q (q (q (q (q (q (w 0x10ac21986208edf 0x1fee05786ea8f63 0x241a41bc38b136d 0x157c39c89c50542) (w 0x213e21c8a48907b 0xd44007801305c1 0x25c243cc2fd05ee 0x29f43d0413f827e)) (q (w 0x201606588048f43 0x1e9a445c427136d 0x1cb429847a787e2 0x1cba396c26f04e2) (w 0xa3c2e046898d12 0x216434484ab0cee 0x19ec33b827f119e 0x1442ae45c1892a))) (q (q (w 0x13943d980b50dd6 0x2b417889851096 0x12dc1d2800e8abb 0x26bc3a883bb0dd6) (w 0xbc4056855d0e5e 0x26ac3d9455d94a2 0x1a2625582f1092a 0x229612782490d35)) (q (w 0xeea2aec67b0ab9 0x1552473c423074a 0xecc073492f8316 0x2676065818b12df) (w 0x1a542d7855d0ded 0x110438f80cd0496 0x24d4397424b8c8e 0x92c2aec2b90eee)))) (q (q (q (w 0x2482125c2370d86 0x2023a6c0c70e9a 0x19ec2868a810566 0x1d36220874c9243) (w 0x824082801b02f1 0xaa40d4825b04ba 0x271410e81d30e9a 0x157c2b4879d0e72)) (q (w 0x32c4ce80e70ac2 0x27c09d89210d86 0x15b42b5824b0c16 0x152431485d70baa) (w 0x1c7c29382cb1206 0x11044e688e08037 0x209450a41058196 0x16ac104817310fa))) (q (q (w 0x15842af86950f3a 0x32c04f81e9133a 0x18a421c886482f3 0x19ec082864702f2) (w 0x4160a1851b0e5a 0x6a0bcc09f1335 0x18a200dc67b14d6 0x194c53e864702f2)) (q (w 0x4143618a81148a 0x41638f86d90cf6 0x28740dd84b312f1 0x131429d82c7057e) (w 0x191c33d86670d0e 0x1a1a0d4c8dd0e9e 0x1394262872f081e 0x237428d884b0a76))))) (q (q (q (q (w 0x6c0d486d883a7 0x136c1c685e88353 0x1e2416781c103ce 0x6ec39c84b30b1e) (w 0xa8416382bf0432 0x1ddc39784c50a76 0x19ec09e81a90d2a 0x1d3c323851b0e5a)) (q (w 0x6a600d86d90e3e 0x1e6c47284c70e89 0x19ec0d486290872 0x41600d81050c16) (w 0x1cba0d4c50d1095 0x19ec28d89c9113a 0x6dc0d4824b8a1a 0x1b0c54081a994fa))) (q (q (w 0x6c33d8207020a 0x1b0c161824a8037 0x6e1c1801a820b 0x92e423892910b1) (w 0x104429588ff0889 0x6e27c801a84b7 0x1a542d785c10ded 0x81c12a425d840e)) (q (w 0x12ac243848884ab 0xb1e04f874a8553 0x1d6a1c1c0cd125d 0x240c31482cb0e9a) (w 0x1104066825d0332 0x1b0c38f855d0c8e 0x97633d892114d6 0x3344e289d90b11)))) (q (q (q (w 0x21641578928881f 0x97627c825c8913 0x152606687d70d3d 0xc142a481a90d85) (w 0x1b6433d82070e3e 0x27ec16441a98c8e 0x97c082819b042a 0x10e43bb41058336)) (q (w 0x1db40bc86290337 0x1b6409981050352 0x191c22088470c8e 0x9840e941058a36) (w 0x146c2fa89c90376 0x1b8c0dd41a98cf6 0x24d43e182bf09c6 0x1cbc1da852b098a))) (q (q (w 0x6a633d8a0d0352 0xd8c3c48a711269 0x19ec0828a0d0352 0x6e00d825d09f2) (w 0x1222082c33509b9 0x6a6145828f0ca2 0x74e00d851b108e 0x12542d589010d95)) (q (w 0x75c12d84d70b6e 0x149c3bc84ab1252 0x115c30d812b0882 0x1f142638637019a) (w 0x1b4a12ec6590d36 0x19643e2825d13f6 0x97628d88470d36 0x1acc28689f51095)))))) (q (q (q (q (q (w 0x74c34d829504ba 0x6ea0e9c5470036 0xa3c13f8651141a 0x1f8a12ec8ed0516) (w 0xee422f43638196 0x74c00d825c8773 0x122615f893484bb 0x283421188b910e2)) (q (w 0x196428d88dd1432 0x151c0e9825d0d36 0x15640f141d38036 0x3d41b7803100ee) (w 0x79c08b8119079a 0x162416785650b62 0x62c1c187570b1e 0x1a7a018c2a3019a))) (q (q (w 0x27ec38f40778e72 0x1f140e8803101eb 0x110433d872304de 0x1a5422b86290256) (w 0x191c46f86c30db2 0xc6357851b108e 0xef420284a30209 0x91435741058782)) (q (w 0x16ac48086f6822f 0x96c51785b7070e 0x18a409584410e5e 0x19ec1418a1d08ae) (w 0x2643a281048233 0x182c4e3855f147e 0x3341e28119022e 0x287446f86c30546)))) (q (q (q (w 0x1b6401884c70506 0x1abc3e284430c8e 0x19ec3e280f50cf6 0x1abc47788ed0d5e) (w 0x6ea018c1d30036 0x2864506872f0912 0x74c357867b052a 0x20200dc0310036)) (q (w 0x13ca018c28f055e 0x5bc0b88351074a 0x184c3a685f281eb 0xc453241058c5e) (w 0x41432841178a02 0x240c127884b022e 0x205a082c01b0a02 0x1d2a08cc5010926))) (q (q (w 0x18ec04f80c70882 0x240078609027a 0x108c00a88710026 0x29f40db884b1392) (w 0x237407a811904a6 0x212a095c51b0a02 0x66c09ec1b7060e 0x4ae280812b0476)) (q (w 0xaf42c2840f0b99 0x2400786090542 0x108c00a884b0026 0x1e2429884b30872) (w 0x140428d80f50256 0x136a00ac11911ba 0x5207ac4b30382 0x56082801b14aa))))) (q (q (q (q (w 0x27242118a550cb5 0x194446e851b036e 0xb0c259884f0f12 0x4ae328851b057a) (w 0x2692045c08b0cdd 0x108c222865b06f6 0x40c09e85310822 0x17740fb808b0002)) (q (w 0xad400b80430092 0x16dc3d18a3f128e 0x94c03b84a10abe 0x4d4425812b0d32) (w 0x18cc2fb869b0882 0x41408c80150d3a 0x146c28a813311ba 0x17ba000c01b0a02))) (q (q (w 0x1a0200ac0cd0196 0x6c41644017849a 0xb141024043835a 0xb942798907057e) (w 0x3c173850106a2 0x2954009851b0012 0x6c46e87770846 0x127c3df40018002)) (q (w 0x22e3b180ec80ef 0x137c26b83730011 0x211c14782d9030e 0xed422c846109d2) (w 0x1ed421184350a32 0x41633984ab0926 0x27c095c57f01d9 0x1f9c194413584e2)))) (q (q (q (w 0xbc44f68076827b 0x288428e88788337 0xed423041ad8e8e 0x124c42387a30416) (w 0x6c628d87770956 0x23142b182cd1129 0x12ac0cd41b781d6 0x6c0d880008337)) (q (w 0x6e12181dc8003 0x108c168893512bd 0x23743bb87891362 0x28b20d8c0010956) (w 0x74613f8859119e 0x74e262850d0f85 0x435384f90e35 0x1e9c079885483bb))) (q (q (w 0x251a079c25907e2 0x96e37b81e3809a 0x10ac3a384eb01e5 0x532079c1b103ba) (w 0x4dc32185e5055a 0x4f20a6c66d024e 0x121c1bd8715060a 0x1af426b84db0196)) (q (w 0x5340dd822f0992 0x1341dc81810cda 0x10d44af82410c0a 0x121427484ed0a3a) (w 0x211c53688b50ee2 0x1894336828b14ea 0x179209ec4ab08ae 0x7840f384db071a)))))))) (q (q (q (q (q (q (q (w 0x1d5c39c858f059e 0x283432181290546 0x74c38a86bd0316 0x1f144af84c713f6) (w 0x1ddc3c4842304de 0x12ac09e86d111ba 0x19b438d868f0c4a 0x250407984570002)) (q (w 0x4a642c850281e7 0x257a09ec2b91269 0x6b40a6c423086a 0x28744d181ba8363) (w 0x12ac274851f144a 0x268c42c41dd892e 0x97c50e425d83ea 0x131426a84d7130a))) (q (q (w 0x125c0d881dd108e 0x3cc000866d0956 0xa5615b853a84ff 0x6b215fc13712e1) (w 0x6b6525874703ba 0x3ce079827f0856 0x154213fc3f1089d 0xa52161c18b060a)) (q (w 0x23405f4295899e 0x27c41e80e6859b 0x19ca168c0cb0272 0x41216cc243049a) (w 0x974423401b8036 0xb640a6801b03ba 0x124c255866d0da2 0x19cc274896c8037)))) (q (q (q (w 0x124c25587470ee2 0x11840b98134820b 0x18141da8139009a 0x1a9c3da88170a32) (w 0x1a3c00d84930956 0x4d608284390c4a 0x62c38a81a112a9 0x4e402680cb036e)) (q (w 0x92411a86050d7a 0x41421c8625026a 0x6c25586f30d1e 0x1a9a09ac00101e6) (w 0x53631282d1048e 0x94435e82850c0a 0x6c09a823b0362 0x4d6000866d01e6))) (q (q (w 0x12643df84e30f05 0x4d6079813505e2 0x255425581a10209 0x68634784830e2a) (w 0x68433682850361 0x944302801b029a 0x40d0823b0d7a 0x1bca00dc13501e6)) (q (w 0x4d423e801b0336 0x26fa000c0f30002 0x10ac249874709c2 0x4d61a882e48037) (w 0x6079801b0001 0x245200dca470f45 0x157c23c85ab0602 0x32c46280eb0312))))) (q (q (q (q (w 0x146c528824a81e7 0x433285470d9a 0x120c161414d8266 0x11b445f82188337) (w 0x252442584bd0542 0xaa437f83050906 0x14043d184010492 0x124c32587e10d72)) (q (w 0x53438286ef078a 0x4cc00086fd0d16 0x146c24b8792829b 0x151c366876103ea) (w 0x1c120d0c6650a4e 0x437e81a1049a 0x126c00d41b18266 0x1bf40a681a10e0a))) (q (q (w 0x6e0008133078a 0x1e24356829510b1 0x6c25586650eee 0xa6a0a6c0010266) (w 0x3d412f81d71172 0xe24262853b09b6 0x1ddc3c484330d5a 0x149c0a687610a36)) (q (w 0x6c09980010cca 0x123c27180808037 0x294424a86830cee 0x19942938761127a) (w 0x20600081330036 0x5e207ac4c714f1 0x1884329863f0882 0x211c351825314fa)))) (q (q (q (w 0x1e8c3b5876d0d06 0x151c382883b0a36 0xc8433280810d9a 0x409986fd0036) (w 0x241a0a6c1b10103 0x27c491855f11ee 0x167444541798196 0x1ddc0bc8621050a)) (q (w 0x91c30086b90d46 0x1c14128823b0a36 0x2040a686cd0a8e 0x4cc00086650dfa) (w 0x135426286ac8103 0x1d843bb8399092a 0x6c00081330a4e 0xa2c24740018102))) (q (q (w 0x1d1c3b884e9051e 0x7b40dd401b8956 0xfd402d83408103 0xbc41fa83ba80b7) (w 0x16e178805a829b 0xbaa0bcc1891005 0x6619483250032 0x68624e82f10675)) (q (w 0x15ea0d8c49d0b21 0x2d44d641b7860a 0x3ee1d280fa83db 0xde1a08037066d) (w 0x8661c383910011 0x31c12ec12701d5 0xa2e1f083ce850b 0x79423981b30375)))))) (q (q (q (q (q (w 0x276c27485210a46 0x6ce15984bf10a6 0x1aac27f862d0e01 0xc8c39141e5846a) (w 0xa56360870d03ca 0x146c2a38a530da9 0x19d40f28723052a 0x796360870d0a26)) (q (w 0xa5639184f90d55 0x962154c239045e 0x1b5428a85430e4e 0xb0e249896484b3) (w 0x9660cc82590e46 0x1a4c11d82310529 0x96636082a904b2 0xaa61d183d9079d))) (q (q (w 0x1c340f282590e2d 0x8f4119829483cb 0x25720f2c1e50d82 0x130442d423d8926) (w 0xf0c0f683ba84b3 0x1c1c32b86f883db 0x139c41f42958e3a 0x107c3a442d189c2)) (q (w 0xc1e00086fa85b3 0x13ca191c50b0efd 0x8b21b7c16f02e2 0xa3c2994383807e) (w 0x4cc352428f8966 0x433443b98d46 0x103405f8854879b 0x1122202c3a307b2)))) (q (q (q (w 0xf64202842b02ae 0x101600886690cca 0x103e00088310df5 0xe8c1ec840d0e1d) (w 0x262c4c3444f8e22 0xe8c1ec840d0552 0x13e4352440d8a26 0x103c2068239089e)) (q (w 0x1036000822f080a 0x1a92207c37509b5 0x1034117813309fe 0x11c096440d9062) (w 0x8de11b840c889f 0xc6a206c50b0f85 0x21a222bc371001e 0xb941e7446d94a2))) (q (q (w 0x112223cc00905c6 0x263a0adc15b07ca 0xdcc206448987ca 0x107c217846d06a2) (w 0xa2a0adc48902b6 0x13e4351428b8a16 0x109407d448989ee 0xbc424e846081f7)) (q (w 0x37406b82e0891f 0xe740f980888947 0x12ce45286ae8113 0xfe4de803f04ed) (w 0x130643c84290775 0x1124205842d04c9 0x135605d87968817 0x139e35d81330d71))))) (q (q (q (q (w 0x7a604f89eb03d1 0x24e2281c0010d49 0x10841a8451f8926 0x249c40b82fe8843) (w 0x117422d835f000e 0x14040b8816b0926 0x8822a8c5f30cf6 0xe8c1b742218956)) (q (w 0x1086218842086df 0x5c40b6800d08ed 0x11de2a1867e8863 0x171433485598002) (w 0x1576008800d000e 0x19b21b7c51b06dd 0x103423b45658a8e 0x3400385c50aba))) (q (q (w 0x157633884bf0022 0x442e285590aa1 0xc922acc00d000e 0xc243e643038606) (w 0xc9600680070022 0x19fc1b7c50b06dd 0xf942b2456b8a86 0xbbc25b845e8acb)) (q (w 0xd4225bc17102d6 0x12dc18483250752 0x17142a1867f07a2 0x172428980d307d2) (w 0xc960068011000e 0xc6c27583750e85 0x6d400683d10ea6 0x171423185650372)))) (q (q (q (w 0x4400680070aba 0x5c40b5885087d3 0x34c4da83e8896f 0x1724192816f02da) (w 0x34e008800d000e 0xc962a188690cfd 0xf940a5842f0891 0x150c2a3867f0cda)) (q (w 0x17240dc81b50592 0x3400380110b8a 0x17cc2a8855901a6 0x15642e285c9064a) (w 0x4400680070aa2 0xddc1bc87a881a7 0xd420dac1210a16 0x19b428582d9113a))) (q (q (w 0x34c2a185470cfe 0x17142a885590b92 0x34e00680070022 0x6e6069824f0be5) (w 0x5c40b584950b21 0x131418d83d68593 0x142c29c853b09d6 0x6e427c86ea864b)) (q (w 0x6e60068011000e 0x19421bcc3710635 0x17cc06981b90482 0x5c40b5881881a7) (w 0xde40a8844c8373 0xfa61e983cf01be 0x13522a8c41d0891 0x10741a844d5885a))))))) (q (q (q (q (q (q (w 0xacc29d45598852 0x142c18d83e906ea 0x117c21782fe87d3 0xf641df455d8a66) (w 0x15b61ec83ba8acb 0x1caa2bdc4fb0e55 0x13d4306457f8002 0x3143f145858002)) (q (w 0x2d605a83be8b1f 0x26fa12cc31504b1 0xbc44d645af8926 0x170624987d08b6f) (w 0x1fe22dbc5b70f65 0x115a2eac18b060a 0x1124226841d0852 0x175e02688ae88af))) (q (q (w 0x179621b84250011 0x23ca2f7c3a711ad 0x13c19d45f3883a 0xbaa027c39d0626) (w 0xbcc05a42eb86aa 0xbce21283bc816b 0x23e014808f05c5 0x10fa1aac4b51479)) (q (w 0x222fac345069a 0x244a188c3110612 0xbdc4ab4609811a 0x124c1fe87a28c27) (w 0x18be28a84b287fb 0x18ee358862d0a05 0xba4333c04d101d 0x1a8424984610f76)))) (q (q (q (w 0x1a6411d86810d46 0x94a337c3b9123a 0x124c338c51907d6 0x65a33ac5010332) (w 0x203c17f80410006 0x17dc22882e906ba 0x126c1288a2508c2 0xa6c0e086750d02)) (q (w 0x854081891d0d46 0xee43c4875d0cde 0x1ac448386b10c76 0x1e2428086510062) (w 0x133c4a441978d62 0x16743e384270cb6 0x1d743c481970c2e 0x65e358851b0ca2))) (q (q (w 0x97c14dc1df0375 0x65c0e289071292 0x1ac4328875f0f12 0x65c16186a6832f) (w 0x65e358863b0772 0x25921dcc003017d 0x274431944cf8942 0xa6a2cec2a10572)) (q (w 0x97c26f84dd0396 0x18ee280896a8537 0x1aa213ec27d05b9 0x243c350819b117a) (w 0x298c352850102ae 0x93c2fb824d0d02 0xecc3f1466f8d5e 0x19d6065839d0bba))))) (q (q (q (q (w 0x14dc0fc84c704f9 0x154c3f1859d0bba 0xf242aa85b30abe 0x14040658651146a) (w 0x25a4354818b0d4e 0x17dc53186a50cde 0x1abc1268681049e 0x131c1aa87d884fb)) (q (w 0x233c45184dd0cb6 0x167632885230a42 0x15540aa855f14b5 0x127c33a859d04fa) (w 0x1aa40cd818b0d42 0x32c33786a712d2 0x93c53186810bee 0x9f635786a5049a))) (q (q (w 0x1a842cec3b310e9 0x1aa4062818b123a 0x1c64319813112d2 0x9f416186a70ca2) (w 0x1abc53186af0a02 0x17da00bc6af002e 0x5e16580170966 0x1a8a13ec9910d5d)) (q (w 0x9f41ee84b389f6 0x65a2eec6af032e 0x18ce35784b38966 0x12fc07982a10c75) (w 0x1a04026819b0d52 0x1a941268a630a2e 0x4ec1d882b50bba 0x5c30b83ef0d4e)))) (q (q (q (w 0x1abc319862f0bee 0x6ca00bc27d0596 0x148429b41b38a22 0x12541c888e884fb) (w 0x7ac42c8a6c856b 0x145e04683d283d7 0x102446c809309e5 0x143c1d18517077a)) (q (w 0x143c12c409388a2 0x145e25689fc84b3 0xfc18c45dd90f2 0x1d1439b45f7937a) (w 0xf741d183ce8c2f 0x12bc4fe462f8a0a 0x18ee2858a528c67 0x25822a7c0570a9d))) (q (q (w 0x1314206465b83f2 0x19be2438258881b 0x140e1e285030e49 0x68233ac50b1155) (w 0x1a9a0d0c053061a 0x23417146818a8a 0x596317895b02ca 0x25c21dcc00b0771)) (q (w 0xbac193462f8282 0xbf444742eb8652 0x21e42568366864f 0x77c3e1469380da) (w 0x1a6628d85391392 0xf7448c81651195 0x3c41de41658746 0x103435687768d3b)))))) (q (q (q (q (q (w 0x1c1c37e80010df6 0xbfa350c5430a8e 0x2872013c02706c2 0xd8626e85350a46) (w 0x70612f81c10ea9 0x1a8e301809f0c45 0x1a617c806906cd 0xbe62888313127d)) (q (w 0x8b204bc229012d 0x14440c7857703be 0x4c42b83188453 0x114435a83750d53) (w 0x1aae1d683ab0016 0xbfc356c7c90025 0x82c22e845b06be 0x142288511012a))) (q (q (w 0xeb41d583a709d6 0x8943558474812b 0x2562288511012a 0x8b41ba80d70d51) (w 0x149400586b508ea 0x7f404a84f304ce 0x1ab2112c51108a2 0x15c422e845b06be)) (q (w 0x89404b80b1041e 0x25427982690a4a 0x2560fe84510a22 0x11440c788f50375) (w 0x270a04bc0950022 0x23411481bb041e 0x114404a801103fa 0x116c0e58212831f)))) (q (q (q (w 0x63c4d081cb8302 0x14440088095012e 0x98a04ac1fd08a2 0xd3410981bb075e) (w 0x116c18c8571095e 0xb8c001818505ea 0x11cc2bb816d0322 0x7f4228851108ea)) (q (w 0xb8204bc4bf012a 0x1174015857105f2 0x7f422881810396 0xb24218402b812a) (w 0x117440382e0831f 0x64417181850397 0x254228847508e6 0x12fc2888097031e))) (q (q (w 0x6141718962812f 0x144422880950396 0x24fa0c7c4631406 0x258a0c8c511062e) (w 0x27e20e5c4510a22 0x117417d80090b96 0x144401582e3030a 0x6440c7809503fa)) (q (w 0x25c0e5831508a2 0x5ac0dc89668057 0x72c187802b000e 0x114404b8191031e) (w 0x2560c0845e8057 0x129a015c4870055 0x60425d40978a46 0x18040998602831f))))) (q (q (q (q (w 0x72e43c84588323 0x89638281330e21 0xefc1dd84250771 0xbc43194229874a) (w 0x99e04f859484c7 0x12ac4fe820d0441 0x88627a867e841b 0x4110426986de)) (q (w 0xabc3c682690cd2 0xc2430b422189ee 0xf842238421098a 0x125422d42698732) (w 0x5c60b8816b0956 0xdbc17cc4f70cc9 0x1c00880010b92 0xc2632c8477001a))) (q (q (w 0x1a1a18bc50b1029 0x23a1a6c41d0852 0x53c307408f82d6 0xd7e1f68786829f) (w 0x13a1d6c521105d 0xe8c2b2404f8922 0x77652581dc875f 0xa6a0dbc483036d)) (q (w 0x13a404b429b8382 0x108624185d6812f 0xc72218c90b0ab9 0x11fc39043e987d2) (w 0x29c35844778df2 0x12bc48644a78c1a 0x13ce17785168977 0x11d228bc5211265)))) (q (q (q (w 0x142427487d903aa 0x14962a186ca83ab 0x142429d817908e9 0x1be4242869682f3) (w 0x1c425a836688eb 0x40449b88d48abb 0x13dc36645658be6 0x211a2bbc6d90ae3)) (q (w 0x175e255859590be 0x25f22f9c50b12b1 0x13ec37c460f815e 0x438546178266) (w 0x1aa600086968c67 0x1aae29084f3140d 0x281a356c3f11085 0x13fc35846b58712))) (q (q (w 0x133e26786968d83 0x1c1a0d8c1a50361 0xac434b84a1133e 0xac634b84cf0e26) (w 0x17da267c42d0891 0xac40cd87210e82 0x1832158c321078a 0x1c4a158c2b107fa)) (q (w 0x1e2c37c82b10586 0x1b1411a81968563 0x1b12380c2b10dc7 0x13fc380470b8fe2) (w 0x141c4a183ef0e0e 0xeba158c2b10d8a 0x260418e43af85fa 0x125417a431d8016)))))))))) (q (q (q (w 0xc3404f85c70d62 0x10b42778a070c56 0x184c18e87b3083a 0x1c1c1f680991212) (w 0xc76158872b09ee 0x1c061d2841d1021 0x1cac27b86570e0d 0x279c10d470d8562)) (q (w 0x1eb44dd855f0e72 0xe1438680410666 0x118c178831d0e02 0x13dc38383ed0196) (w 0xc7638982b10e56 0xbc4380838513e1 0x13dc38383ed063a 0x225a18ec2b10e56))) (w 0x12f42208649115a 0x199ca730fb6 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2072663),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,711652309847171095),(11,106114952658996),(12,812186592599899358982828531782),(13,1139538263839088808),(14,7674638256168252850309),(19,116561655931021),(21,15503646901),(24,1139545958608511138),(26,70125372288515545213755527),(27,8560262142083443753095),(31,1892487),(33,864796144030818462),(39,1040442027995701383),(45,8560248631284561289361),(51,2150158270771006118234128973406212),(52,71334740884036637108084869),(58,4219246329085289787507094672441476),(59,136905708183753),(64,837766849014022289),(68,7416370328337436999816),(69,257515709381291294091886362632),(71,896314743211597958),(73,571994494808431418821982707844),(74,1062973770028196013),(75,9261305965379312730274),(84,810733705034899477),(85,869298644079050780),(86,117111478493331),(90,7969952822025367265413),(97,1012738319093439244299231444996),(100,990910679572783237),(105,1335320),(120,977398225181523992),(121,4827787959666002072814074915397640),(122,127557308899473),(125,120410818732189),(126,1126020867819806867),(130,139104932823208),(139,1139547607875969186),(140,16711852185),(148,1139531664957227170),(149,18135842811238431282331656),(150,10330316306611169271816),(153,16979255381),(154,65894242622850078675615876),(158,13893116063),(159,10330505479785952755729),(166,990909030104375449),(167,8301967182756440096913),(172,123709554892945),(173,1139534415212847257),(178,1121517267924459682),(179,972894630990749843),(180,1130524467044843668),(184,16980189347),(186,11363433064927097757716),(188,93700532715274969096314902),(189,732948758678933967724783665156),(193,1062977068563013765),(195,810742502202318980),(199,1017926228882399405),(200,1139528367697231896),(201,819750800968704134),(202,1035923583082487942),(203,136901278269492),(205,3800421132487614603289),(207,869299194304921745),(208,7859249837935705792647),(212,139101174472756),(213,1783483730447679532),(214,139102986608809),(216,1017930627264356489),(217,1044962120096473250),(218,7933032301282316247190),(219,99135717629532080812924953),(220,15570935971),(221,102266259734690),(223,75264192569184845861290136),(224,105016045478050),(225,1067459227310989472),(229,8707908162163903733966),(232,76473265890690621108625570),(233,16980238519),(234,75868876875959185482023074),(238,139105066934441),(241,84628017435291377369079833),(242,7181353014),(244,255041944922882352690147565590),(245,139101174374562),(246,574470677118448066485179187353),(258,837769598330101906),(262,1139537714150539464),(268,119860794826885),(272,106115691282553),(274,1139547059529613432),(276,66196658576715274691739783),(277,74356870952116175569748135),(283,139103321989303),(286,16711876823),(293,1139548157631774882),(298,1116992774421545013),(300,127558852731087),(301,5679688767732671858479633814249497),(302,10330316308810393894920),(305,127007888842925),(306,981889732597473426),(307,10330415388002196004872),(308,1013428127148564637),(309,135255903658143),(315,1892518),(317,869298644079460514),(318,135255903920318),(319,8302025742199268319385),(320,6678505075586893078685),(322,10330568511489306730504),(325,1013428127752855750),(327,139102986444973),(330,9297771570875100463176),(333,1044949475578585250),(334,1130533811484336284),(335,1135011022027219100),(340,1108009217821417670),(341,869299743725289634),(342,869299742987010207),(343,106115691282594),(344,138555177050236),(346,13758963888),(349,609121814252470065181958070422),(350,105015642783906),(351,10330505459994743455761),(352,6715317487940734992405),(353,16711950551),(355,28412966733120985450618902),(356,14295834787),(358,6641530511650326749316),(360,9113547359708362563741),(364,16980386011),(368,887298196832829572),(369,896305396087570564),(370,950348591616016516),(371,124804368744580),(373,812186592599899355134134648836),(374,7969952819276588228756),(377,8080646798916378140820),(378,1044959371854258309),(380,14228414585),(383,954875284611965060),(385,99135754595081671299113028),(387,139102583947348),(388,12886237305),(392,8043748802220925706402),(395,123709488275606),(396,963883583378350214),(397,1035941177416278150),(398,623989789773296736689658978329),(399,1035945575865442438),(401,137453383458975),(402,8486470657790193090694),(403,990910129816895621),(405,99135754491495030840434713),(409,41873197185628628182440674922590421014),(415,70125630574459423940616337),(417,262472305868950137102397882384),(419,923326993851793540),(421,932334193106534532),(422,9150598491986426708088),(423,986377388634980484),(424,119860593524899),(426,1044947826982125741),(431,1013427028241260745),(432,9076870068533722423458),(433,84628386433217748785111057),(434,1067447680156934276),(436,1612345848116158543),(438,127008761372873),(439,139102651064483),(444,1035942826683719814),(449,74356280566225577106915463),(450,9298172442926567202940),(455,1035947774888738918),(470,14698422455),(471,1013428127953748101),(473,154485075001366),(476,810733705035423879),(483,1540287703718486089),(486,16980295843),(488,118761685827734),(490,972895730502197383),(497,1556591),(500,38219868955830725928237839825434198150),(507,1121515609998917656),(509,702645111263600673),(510,16711950489),(514,626465669077009691995246608468),(517,68010047306134468332576914),(518,16980304079),(519,1062963875161890992),(528,89464311009554755215458329),(536,626468994840701423416920801412),(551,10330361345906179227665),(554,8597155632980245651604),(555,69521536635568977767620768),(566,139102650900642),(567,136904768676053),(568,131404995559591),(570,9298059825442387337321),(571,9298194951023394496617),(572,4990012569645366637086234673037446),(580,14228553849),(583,1062966623538061476),(593,7932987261437885997188),(594,16980082781),(595,9297969744653746610197),(596,1135013221117165622),(601,136903426211892),(603,16980148387),(605,1044958822098403501),(608,68010121106633660036661453),(609,626468995062089370050976153762),(614,124809201172684),(615,1013428677709660317),(617,9335128967723598971040),(618,1013428127954018461),(620,1071984268623061157),(627,1139528367697477686),(633,15503827145),(641,810714459890442292),(651,1892571),(655,9187496469987362930820),(658,900825486979965000),(660,968391031027835033),(669,1949886),(670,1013428127551529110),(676,3468379737512246435871),(677,3481873),(678,1842008532686258180),(679,7785431311701242953865),(680,1013430327178862752),(681,3547447),(682,227052842434582),(683,75264709114047156185727048),(684,1013431426489106595),(685,3514649),(686,8117504253867792375965),(690,37388858020027169480345378747101380754),(691,3547417),(692,3416349),(693,968391028812750913),(694,8302025743299115630788),(695,3252517),(696,116561118437440),(697,2109531549725444853037173026586632),(698,3481897),(699,136353670496320),(700,3547433),(701,138555109081173),(702,981902380337037398),(703,136347764326487),(705,1265541734411264025),(706,83571004596248),(709,28412966809682178847457300),(710,3252549),(711,84628386289094863456772113),(712,1044959372659728548),(714,1139540461251690660),(717,3481929),(718,22064925534483568079872022),(720,981897982156013608),(721,14610298737421724516418),(722,1108003720128962710),(723,734172511369601045),(724,3514709),(725,3383639),(726,12618036865012607426579),(727,136905708282069),(728,3514711),(730,900800198816596040),(731,574469468081893935421320233092),(732,954843394345042004),(734,3383655),(735,1013428127148531847),(736,136904365940932),(738,864771401797632064),(739,1134987379439861884),(740,963850593599782998),(741,9076816018191838306482),(742,819735405523927094),(743,1035908187637710950),(744,9335047913926496157736),(745,139104194724048),(746,3800421132487614603286),(747,139101375791268),(748,9150287705672744869909),(750,1040451374985887949),(754,995412629462950021),(758,8560307184677793996933),(759,972894630655205523),(760,16510730467),(761,118761685926023),(762,1135030266232430748),(763,127007955992776),(766,684627416702812184),(772,968391031363133587),(775,990910679572783251),(776,136905708200089),(777,1013428677710028948),(779,109957001945160),(782,1008886589873487968),(790,16711868629),(791,10330613570575056158737),(793,139103657705574),(797,1139548159108194466),(800,7895918079571503816727),(805,1139547609151111356),(807,120960709206217),(809,16980041887),(810,76473745433967397908684962),(811,123709353959560),(813,869299194304897169),(814,972894631460675720),(815,106115489849489),(817,118211795869897),(819,29319587400947447055491097),(821,118211795820679),(823,15503909071),(824,616568497062283306280456454312),(825,1139547609687818408),(826,118210453405858),(827,1139521219596877986),(828,1062977069368320145),(830,1139538263033618577),(832,1008905280966631476),(833,139101711278242),(835,1117012568181407864),(836,1139529467276370068),(841,544759511601986155631854461073),(844,139104731496610),(846,66498779337617298539855896),(847,1396163717603188767),(848,116556353404993),(849,7895909108658213396501),(852,92367298945064),(853,9298289543663503089788),(854,9298172442373052661881),(858,9298172442926567227516),(864,138550545711189),(868,238048428613654),(875,869283249305419806),(878,130857454805197),(880,127007888842916),(881,1135044003616964660),(882,9335160492370966266014),(883,123709823844559),(885,1116972980930379896),(886,1139540462392541341),(896,123709756711113),(897,13758963876),(901,1135044003617046582),(908,1107991622078161053),(916,76169742915970285777748092),(919,9335169515514951745656),(920,28412966809682178847457288),(921,3579060201952221798408),(922,12618009843414641926169),(923,118761685926086),(924,3383607),(925,2547993),(926,154485544902678),(927,2287643980713353723924),(930,1949907),(931,16980590812),(936,16980476124),(937,118761685926038),(940,7969952822025367494789),(941,65974992961560),(943,130304208502836),(946,139104798736604),(947,9297884160865784561694),(948,8006751685094735937600),(950,977347095474798616),(951,1139532216055480348),(952,16980345020),(953,8302025742199402438809),(954,139102986444981),(955,2072796),(957,574473699433001609407595872390),(958,118761685950614),(960,16779108542),(962,1062973770363863209),(965,16711950537),(967,16980189380),(968,104465752809644),(970,7933005284632488460420),(972,123709823377553),(974,3416373),(975,139103322087612),(976,1139523417948831901),(977,16712007896),(978,9297843613625530097688),(981,1139534415280079053),(983,1013428677374107801),(984,1139534415614607388),(985,972894631594893460),(987,127558517137613),(988,1121512861085368344),(990,954868682508214356),(992,711652310518341665),(993,16980558062),(994,1139514621721690274),(995,1139514621251829917),(996,1108012517094449353),(997,10330505479785952739345),(999,864791192402665526),(1001,27808430103891370167156756),(1002,130857454665901),(1004,138000387637410),(1006,1071984268556165296),(1007,1950076232515354632),(1009,10330613552982870114321),(1010,139103792021668),(1012,71333560125763489279221905),(1013,9150598490336890814584),(1014,864776896871931929),(1015,27808430103891370167140360),(1017,257506036793998641153001570312),(1018,154487222747158),(1019,12282331298),(1021,74961259836229473207877752),(1022,1261089811427696662),(1023,11437274089914821238809),(1024,139104731644094),(1026,819741999438700567),(1028,137454926880927),(1029,7379409246058533036055),(1030,8264843990133075779605),(1033,74357719601428253623181457),(1034,1108009217821417622),(1035,1121531562716471449),(1037,972895731307806868),(1038,130857454641328),(1039,1337586683192967176),(1040,89464347903039054343880729),(1041,1071980419862626473),(1043,8264843959344669401113),(1044,118211594469526),(1045,1108005919353659590),(1046,9150553435095270719608),(1047,16778797239),(1049,8818584104862645395580),(1050,9187514494833447780552),(1051,68010121088617062100770900),(1052,123709555335328),(1056,1035937873579024425),(1057,138552693194873),(1058,16913170553),(1059,16980590780),(1060,7969952822025031950489),(1062,9150620954448621805607),(1065,127006546469026),(1070,1130507972356915350),(1071,138004548583588),(1072,11364333881070241357844),(1073,1107981177388810399),(1075,1116998822607650870),(1076,16980304062),(1077,106115690315806),(1078,972895731106570441),(1079,1139528917520589001),(1080,981897982156210240),(1081,1013416031648350367),(1082,10330505466592283009046),(1083,9150553421901131186296),(1084,119861063303365),(1085,869298093987979421),(1086,1540287703248609302),(1087,990909030104375444),(1088,139103791710372),(1089,127558852673712),(1090,7859209291242790887558),(1091,120410953269398),(1092,1892542),(1094,1135012121739755550),(1096,108312969494662),(1097,76170185763930494244798588),(1099,138551350992993),(1100,9298285048309339881502),(1101,1396146123605008409),(1103,123708816752797),(1104,869278299288141848),(1105,127557242003632),(1107,139100503318690),(1108,1108003720128938134),(1109,135252883636386),(1112,1139534415213011140),(1113,1117012568382709880),(1114,16980082875),(1115,16980303935),(1117,118761685328007),(1120,135251474268319),(1121,9076649364111347671197),(1122,18740379517029239962648584),(1123,66796287786463161051414536),(1124,19647073881740212246355976),(1126,8301750990182512992398),(1127,106115355779234),(1128,16778715295),(1129,9297978721614351212598),(1133,2941209),(1134,16980287693),(1137,1076486768202145926),(1138,1139531663682060445),(1139,1139531116745236676),(1141,139102986404013),(1142,2072764),(1144,135805256892580),(1145,990912328840544404),(1146,127558516908205),(1148,105014904504479),(1149,1134999471584190504),(1150,990909029500231833),(1154,1022438075987951764),(1155,16980582590),(1160,123709488177312),(1161,118211795820692),(1162,1540278906014588953),(1163,1126035162276708530),(1164,990910679573217413),(1165,136905708282057),(1166,16711868617),(1167,130855843791021),(1170,12544222866020157857817),(1173,8117540287063193264261),(1174,123709823385745),(1176,1044962122311262409),(1177,2048231),(1178,1695934),(1181,139102986444957),(1186,139104731127967),(1187,10330568530181138620424),(1188,16980582638),(1189,137455665160351),(1190,3468379729263694389268),(1191,972894631594926228),(1192,1040450275608510671),(1193,2072637),(1196,1108004270019068039),(1199,1008926177124515936),(1204,2040039),(1207,2029313002487754702868),(1209,8560262141533687939208),(1210,1139528915372753055),(1211,138003206561927),(1213,1013428677710028960),(1215,1071986467646464175),(1216,972894630990479507),(1217,120960977617050),(1220,70126220906302428560302276),(1222,8302025743848334467232),(1224,2040024),(1225,1108005919353659527),(1226,954848886466486293),(1227,2072669),(1228,7563957791726800871560),(1231,136904768757973),(1234,127557309161648),(1235,609136020532996765652872659078),(1236,1108005919353659542),(1238,8560239617486827618436),(1240,139104060448981),(1241,1022421581635739802),(1243,981901280825409620),(1244,6678518580888015708305),(1245,591805464962424588981524570308),(1246,1892550),(1247,1121531562716569813),(1248,139105067139268),(1250,1396163717401862169),(1253,120411020517574),(1254,170980367065110),(1256,93695551328666361425813529),(1258,31133418915280303409061913),(1259,127008694149296),(1262,1860034478551121945),(1263,16980222140),(1264,954875284611965077),(1265,1400679964231917606),(1267,1949759),(1268,1035941177416278183),(1269,1265568125979009046),(1271,1035941177416278159),(1273,6752310066280509128768),(1275,139101711401124),(1278,15839584452),(1279,1134975279509610535),(1280,1892391),(1281,1335398),(1282,15503728799),(1283,1135026966690889852),(1284,13154754729),(1286,1433759),(1293,1008911878036856928),(1295,123709823770784),(1297,7121298999747663904928),(1299,9076843046387410395302),(1300,9261337509270817980578),(1301,1067476821510561952),(1308,114363102265517),(1312,9335169517714511872120),(1313,574474000446782233771974582422),(1318,1121502420288323608),(1319,139104731275426),(1320,139101174489250),(1322,16980582607),(1323,1139547607807819828),(1326,76472860120867245636517928),(1327,1121502421362065448),(1331,9187455929888497270838),(1337,4058752127205888016406),(1339,981897982156275784),(1342,1139514621855809693),(1343,1062977069368598703)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2608772,get4 s2608772 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2608772 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x62c34b823f112d 0x1c7427c86b10666 0x22603580888667 0xac4386c4f70e55) (w 0x1c5e4b4870c8e1f 0xe7422088130c91 0x11c2d885eb0792 0x19fc10f88c50b12)) (q (w 0x90c36d81430a02 0x62c065870f0e3a 0x279c38682350d8a 0x1c343d183ff0c1a) (w 0x14e427488f48793 0x1c34280867f10c6 0x11044e687fe8b63 0x19e42f547258196))) (q (q (w 0x23142308047066a 0x218c15084af0302 0x131c39286490b62 0x50c065818b0792) (w 0x90c11a86db0d8a 0x1404387871d0cfe 0x1c343d183ff0c1a 0xf2638b8720866b)) (q (w 0x1b0438684990669 0xf2434b819b0df2 0x15e02b8728866b 0x1c3419a82490c19) (w 0xcd638686e30d82 0x6521e4c5210a71 0xcd201ac471006a 0x91c0cb433589fe)))) (q (q (q (w 0xcd619a84ff0e1a 0x2c44c083311379 0x1b8402a85c7030e 0x11d4178804f04c6) (w 0x15634b84810e42 0x804198c509122d 0x221447985c70812 0xbc4228867f05ea)) (q (w 0x23e43c043ff874a 0x11c633f84410c92 0x290c2888223122d 0x32c06386c50c92) (w 0x27c238858b0182 0x1094204862b0276 0x1ac40c3802910fe 0x1c4c50383a507fe))) (q (q (w 0xcec1ed83010616 0x13c02a8341052a 0x1b84178826309e6 0x121423e867f0762) (w 0x11d41ce84810e42 0xdb4389404f8d2e 0x13c386870680ab 0xcfa027c5150c1a)) (q (w 0x16c3834223861e 0x13c1118713066a 0x1c8423a847d073a 0x1eca027c6970902) (w 0x281c2e383a50052 0xd0419e83870626 0x1b841fa80ad00ae 0x26f202bc4f305e2))))) (q (q (q (q (w 0x1b8401483bf065a 0xe1c50383a505e2 0x16e19a870709e6 0xa8428486ab0a6d) (w 0x61c01586c501e6 0x134438e814100b6 0x98c3708399070e 0x17ac02382f113fa)) (q (w 0x1c1c02b860d009e 0x1a5c2408721066a 0x81202dc47d08ea 0x1924002826b1012) (w 0xe943998187122e 0x1aac503830107fe 0x142401f89bd097e 0x98c37084511262))) (q (q (w 0x13c2f5804709e6 0xcd438380570c1a 0x11d434b84810e42 0x2624503404f88fa) (w 0x13c38e870107da 0x1c1c17884f300b6 0x1c8423a847d066a 0x114402a86970902)) (q (w 0x1a5c23a84810e42 0xffc27c86b0809f 0xcd438384f3140e 0xc3c18583130e26) (w 0x33c2e34055937a 0x1ad43d7405781a2 0x1cac356897b0aa2 0x1dca02dc14b0492)))) (q (q (q (w 0x184a079c3a5083a 0x7ea102c3f1016e 0x114c26e41d783ae 0xefc0eb81fb89b6) (w 0x56429d87450086 0x16c1c483f1098a 0x2dc1198241048a 0x1c740798205140e)) (q (w 0x1b6c2a3872a8087 0x10e02182410492 0xf9406783ab0ea5 0x10e021884280b7) (w 0x10e02182490e55 0x281c20382f7031d 0x13a4275867507a6 0x192444c813d0792))) (q (q (w 0x21d20ebc50b0cfe 0x63a102c0c50b06 0x35450385c705f6 0xf24274867501b2) (w 0x192444c81d7027a 0x39433f86f9040a 0x27fc22185150a16 0x26448942238d2e)) (q (w 0x146c328863a84c7 0x1ce410d426b8d62 0x12cc250899e852b 0x2060f9808085f7) (w 0x7ce06387f5128d 0x124c28389bf0965 0xff428a801704a6 0x1a6c0cb868105f6)))))) (q (q (q (q (q (w 0x164200bc515002e 0x65e27789ad0042 0x6ca17dc85d0a7d 0x62417d41b3890e) (w 0x1434233846b097a 0x662c6801885f7 0x5c35785030d4d 0x1504135869a861f)) (q (w 0x1a9c00b86af0a8e 0xd92135c30f0d4a 0x1d7c4d841cd839a 0x1abc27a84890d62) (w 0x8aa00bc26b002e 0x11ec29d8745091a 0x142c265831502f2 0xddc4f7417988a2))) (q (q (w 0x7460e8852e8457 0x136a135c66914a1 0x13141c4853b0382 0x211c20f842f0afa) (w 0x146c33487470956 0x9061208016861f 0x1c4a13dc27b002d 0x92a189c30f09ea)) (q (w 0x92e135851b0cd2 0x151c2a086cf0e26 0x5a135c3130e12 0x8fc00b43138eea) (w 0x1c041c28338847f 0x2c4449432d87da 0x1c742df86488673 0x13409d81270df2)))) (q (q (q (w 0x15219fc0e901ce 0x27fc10e40558916 0xcfc1b2c55f0e72 0x142c2d281d6867f) (w 0x3141b6c5150086 0x2ec315833f0182 0xcfe021860d0132 0x157c39c8a010439)) (q (w 0x32c0cd88750e42 0xcce065833286ef 0x17ac0628365089d 0x51e0a381550c92) (w 0x1c4a0aac3650fc5 0x30406580c506da 0x18340aa80430c1a 0x67c2f5871d0086))) (q (q (w 0x12a431581470156 0x55634b80430c1a 0x67e228848711e9 0x10437c80890bd5) (w 0x1cf407588750b1e 0xae432480c50262 0x18ac0a3867f055e 0x55415080430c1a)) (q (w 0x22634b84a90e3a 0x1ac324844f0bd5 0x51e33f82af0572 0x51a0aac19f0559) (w 0x10b408882a10e7a 0x1c4c06581570176 0x446021860d09aa 0x17aa07cc0f9119d))))) (q (q (q (q (w 0x3e4324844f03f2 0x10b4087867f05ba 0x32c088836502ae 0x2ec04484d50e26) (w 0x183434b80ab0c56 0x29ca044c4a90086 0x142439080ab8316 0x12f40ec87d90a72)) (q (w 0x3140f8867f0a76 0x43e1ec855081f3 0x446214898d0775 0x43c0888839140d) (w 0x4a087c3a307b2 0x37c4a780050126 0x19fc4ac83d30672 0x1628783a30086))) (q (q (w 0x24e1bb80550df1 0x20cc29d41118d2e 0x183432480f905ba 0x1a5c254804f0086) (w 0x1be418e833281f3 0xce20a3c7130336 0x76637c8913067e 0x62c0a3810f040a)) (q (w 0x192409380f90e42 0x13c04480430c1a 0x1be207cc6970952 0x1cf443a80e704c6) (w 0x192406280430c1a 0x1132087c0430c1a 0x17ac37c839b07da 0x51c0888720840b)))) (q (q (q (w 0x3e4150810f0e26 0x183434b8649024e 0x224254804f0086 0x134023820481f3) (w 0x32c150873d01d6 0x21e40e18094821f 0x14e41e484cb012e 0x62418085090a76)) (q (w 0x16ac10e891508a2 0x134075855f0e72 0x19fc08780550df2 0x51c39087130196) (w 0x10c30684a9009e 0x177450340558d2e 0x10c30681470e42 0x6140198074812b))) (q (q (w 0x2442b280e30302 0xe2c1a2814f023e 0xedc1da815500f2 0x19fc1c5844b089a) (w 0x1c8407c8103042a 0x1a5c254804f028e 0x22402a81370bd6 0x24b2019c0430c1a)) (q (w 0x13c0198095083a 0x4dc2f586970952 0x10c306808900aa 0x1c7409d80928067) (w 0x1c4c0a387210066 0x13c021860d0d2e 0xce2019c0890952 0x15648983db07aa))))))) (q (q (q (q (q (q (w 0x8aa03ac36510e9 0x30409083d71112 0x1be415c850b00ea 0x183438e813b00aa) (w 0x244a048c3a30086 0x24e01c822b0672 0x474205816708ad 0xf4428780930242)) (q (w 0xeba049c3d9102a 0x35406c85c70672 0x3e401980910126 0xce04484a90d2e) (w 0xce418888bb0659 0x244c38082f106be 0x2461ec83a30cfe 0x62c39081790009))) (q (q (w 0xafc2af87391136 0x5443b380910df2 0x854165844307b2 0x88a002c0430c1a) (w 0x1438e816100aa 0x49408180430c1a 0x12a4044803305aa 0x762002c07b0d2e)) (q (w 0x142f5815d00ea 0xb5409280430c1a 0x1634b84a90066 0x19240a8805503ad) (w 0x183400280c1018a 0xcc16a85150086 0x222439040058952 0xcc16a8005028e)))) (q (q (q (w 0x183434b84a9009e 0x90c39540058086 0x105c3834005800a 0x13e00086f08067) (w 0x1c1a015c02b002d 0x5a02ac713066a 0x134c40040758486 0x22628081170062)) (q (w 0x224048c4fd00a9 0x147a044c4ff0cca 0xbc43d985910052 0x138c27283f3093e) (w 0x934103808900ee 0x1d2044c91d00ea 0xdcc53b409389fa 0x108c21a84d709be))) (q (q (w 0x124c00d81eb0956 0x6e33086170dde 0x1bc423784ff0ddd 0x1be412684930036) (w 0x1d4044801b8126 0x1a2c237868c8113 0x25611e86fa8127 0x19da04bc3ef1321)) (q (w 0x1a2a06ac17105b6 0x13ec37e40e389fe 0x14641f3809081f3 0x354280849f00ee) (w 0x6e03a80890036 0x22629080fd0f29 0xcda06ac50b1351 0x8bc00b40fd861a))))) (q (q (q (q (w 0x4460f88354821f 0x1be208bc9a906a1 0x544225411d89ea 0x4de021860c823f) (w 0x51e20a84190c41 0x1c220aac0010495 0xf409041618002 0x59e158871c8243)) (q (w 0x106c05081390fdd 0x192409888748143 0x10ec4db41798df2 0x13c37c41c3884e) (w 0x75e1238016809f 0x84a0ecc249002d 0x17ea058c2010162 0x132c29d42058a8a))) (q (q (w 0x8be1d282f28447 0x4d211ec0cb0c81 0x115410941358012 0x92629a874509da) (w 0x4d2125c0c502f1 0xf740274135801e 0xf74378404f87e6 0xf9c37d426387e6)) (q (w 0x3a2131c2630dde 0x1b2a158c5890ab6 0x246c37742f38036 0x5c27f8501137e) (w 0x59a123c49b048e 0xc36221813309f6 0x14c211ac235002d 0xa2400b43118ba2)))) (q (q (q (w 0x90c27f80168513 0x18c2049c3c50126 0xc7632687350e32 0xa8432d828d1155) (w 0x18bc2ed8501138a 0xc742d985530ace 0x1a4418285010c9a 0x1a34065801b12d2)) (q (w 0x13f434b431d8d1e 0x27c39f82a1120e 0x185409d8243002e 0x1a34065868f063a) (w 0x14042d780e28487 0x1d6c52f80750486 0x24a071c5150596 0x1f0a049c0e30926))) (q (q (w 0x38e285873706ea 0xe8c07185d10d31 0x1934000868d0a16 0x90e17e881a81c7) (w 0xc7604984f70d29 0x146c018840d0621 0x1a5432685410d2e 0x1aa2188c50b0126)) (q (w 0x1a54188868d0a82 0xc4618e868b0126 0xc9a18ec4af0ce9 0x233c43d43278172) (w 0x1a3427a86a8865b 0x1a3c049869507b2 0x13d434b43118622 0x24c34a831101c6)))))) (q (q (q (q (q (w 0x1a5427b868a81c7 0x18a071c0e30126 0xde400ec087003a 0xbc40f640638456) (w 0x135400b41ed87ea 0x2ee05d80168623 0x1a3404b830d0d15 0x10bc52e430d8586)) (q (w 0x1a12199c40d0eee 0xcfe2a180e381c6 0x1a5c00083330d19 0xc361868695067e) (w 0xc34347854701c5 0x131c4bf853681c7 0xd64249829a8667 0x12c43a889df0c9a))) (q (q (w 0x1a5448380e30d2a 0xc031433f81c6 0x89c17f816307ae 0x11841f583a10ca6) (w 0x124c4c884df0ce2 0x7043e281bb038a 0x20d41d4852b04be 0x241c0ef8969123a)) (q (w 0x193434c84270f86 0x1a3420685a10a0a 0x38c34a80930002 0x25a441a864b061a) (w 0x38c34a891d081a 0x23ec19f80010d1a 0x38c34a80930d0a 0x5a031c30d0d1e)))) (q (q (q (w 0xb141e440938402 0x33606685d481c7 0x5a0b1c395106d 0xa1c00b41c58526) (w 0x2de05b801683bf 0x2fa100c213002d 0x2f400b40bf840e 0x83e1078016817b)) (q (w 0x5a109c245002d 0x8cc00b42278462 0x7f60fe80168463 0x5a0ffc1ff002d) (w 0x5fc00b42338506 0x6060c0801682ff 0x94a0c2c185002d 0x81c0c34245840e))) (q (q (w 0x82e1058016830f 0x5a108c211002d 0x212400b4253852e 0xa1e29480168507) (w 0xa7a149c7c5002d 0x219c00b4297840e 0xc364538016853f 0x5a19fc975002d)) (q (w 0x230c00b43558eb2 0xd9647e801686bf 0x26b21b6c2070ce5 0x26e400b4377840e) (w 0xe2e4428016870b 0x2a21cdc791002d 0xa0400b40a9840e 0xea632a80168503))))) (q (q (q (q (w 0x5a17ac2f5002d 0x81c28f43ab8d06 0xf461038404875f 0x5a166c2070599) (w 0x81c25343d58bde 0x63e0c7801687cb 0x8a21f3c8f5002d 0x81c1dc4229840e)) (q (w 0x3ce07980168773 0x65a021c043002d 0x4dc00b4197840e 0x2c60588016826f) (w 0x16da19cc339002d 0x1400b43eb840e 0x67e0cf8016800b 0x7b200bc249002d))) (q (q (w 0x9ac38841ed840e 0x1c144b486fe840f 0x71c04982008493 0xb4c1568265010a) (w 0x2160a78079119a 0x211a049c04904cd 0xdb20a7c4931382 0x29c35186fb0872)) (q (w 0x19a42808a4e84cb 0x137c1ab846084cf 0x13f438942d3895a 0x872133c07504ce) (w 0x142c45442b18562 0xdb649587fa86af 0x41ffc5450e55 0x4c304853c880b)))) (q (q (q (w 0x102e3278429083a 0x156400482e30515 0x10a42058663001e 0xa2e1d1864f083a) (w 0x14d20a4c149113d 0x1672205c50b0a42 0xfdc37e80c50262 0x1a2c0c580950586)) (q (w 0x1bfc1e2801b049a 0x199438c409592d2 0x2784100443b8c7e 0x19dc2eb835d09da) (w 0xd760d48771108e 0x116219ac1330669 0x113e17784ad092a 0xefc01481c9030d))) (q (q (w 0x138c27288f108b2 0xd0222ac519077f 0x1c4210cc4950432 0x70426b447184ce) (w 0x13fc1fb41c19002 0x1c4407284930f46 0x1b3a1fbc71103b2 0x9ac1fb447584ce)) (q (w 0x1b3c13584708903 0x122e000826a8913 0x197224cc0010e21 0x2b4164854f07ea) (w 0x129e1ac843e8943 0x4d20f6c49503d9 0xe94254c359070e 0x7b60f684a1015a)))))))) (q (q (q (q (q (q (q (w 0xcf41ad83710269 0xfd4178849d0f0a 0xb242a783a509de 0xfda1adc4a1015a) (w 0x7b2245c48b0002 0x12a41b241ed86b6 0x2b41d284a103da 0xcdc02882e283db)) (q (w 0x1741d740518682 0xb8c37582e7067a 0xbc414180ad0592 0x12541fa81ed016a) (w 0xa0c128845480bb 0xbc424a83f503da 0xd9627e872a86b7 0xd921d7c5450db1))) (q (q (w 0x174007842306b6 0xe1c0a683590506 0x7b405a849500a2 0xb2417880ad07ea) (w 0xfd40f6828309f2 0x12ac0e5405185e2 0x14d202ec43f099a 0x69424740ad89a2)) (q (w 0x17c0d884e3015a 0xe9420487b3003e 0xe641ce838700ba 0xbc419e833706b2) (w 0xcc205ac49500a2 0xe9420487b3011e 0x1b84279843f011f 0x40a6c5f5063e)))) (q (q (q (w 0x6c622180b5078a 0xbc443788e700b9 0x61a0f6c663092a 0xad4088802903ea) (w 0x60a088c4950e06 0x35433a82cd095e 0x7b444b8111087e 0x14417882c91226)) (q (w 0x6c41358443092a 0x446215816081ab 0x354088814d0169 0x68c1ba84dc81ab) (w 0x72405f81870026 0x23c422c87b30042 0x14417884e309ca 0x10a43808399092a))) (q (q (w 0x4c17141118cae 0x114437087c90042 0xe641b040218592 0x113403f84dc829b) (w 0xb240a6805f00ff 0x12541cc89bb00a2 0x10a4088802105e2 0x2d406a86570e02)) (q (w 0x7c0cb87b28043 0x8402cc2f100b2 0x8624a80d50cae 0x125402c82cd0ef9) (w 0x35601080511226 0x236489808d0ef9 0x44623084d10815 0x129c046834f0052))))) (q (q (q (q (w 0xa2c0f680d50682 0xbc416480211226 0x4441a04021892a 0xbc400f80290432) (w 0x1d4a00fc913092a 0x244c028801f059a 0x13cc18f401f8746 0x68c4114029868a)) (q (w 0x17d41ba84d9030e 0x1dec18f832f00b2 0x7c05a849505e2 0xd34047805c811b) (w 0xa424a808d0616 0x400f8021016a 0x8600f80210e22 0xdd403f836100bd))) (q (q (w 0xc7c19780590bea 0x23c437089f70ef6 0x14417882c90042 0x8600f80b5092a) (w 0xc8412383bf00ed 0x17d2014c49505e2 0xcbc1ba80290ba6 0x844b4877b063e)) (q (w 0x125417880b5003e 0x113c32b843e803f 0x1a241f584ef00a6 0xc1dc82290f66) (w 0x125402882f1003e 0xe9c2f680be803f 0x7c1dd83c309de 0x7e24a805105e2)))) (q (q (q (w 0x113c0298973001d 0x13bc1d2837705ca 0xb241dd80c90c1e 0x8600f849505e2) (w 0xddc17283870341 0xbc416483a7026a 0xe1c07e4029892a 0x69402f4053801e)) (q (w 0xcf419b8591073a 0x1ecc05782e305ce 0x14c02882c90052 0x7c0108437084a) (w 0x862014c2f1092a 0x84212802900b2 0x7e24a82f1003e 0x4d402982f50695))) (q (q (w 0xbb43d9822f09de 0xf5424a82c90176 0x172010c2f1003e 0xb9419b83bb0732) (w 0xb2417183470696 0xbc400f83d5092a 0xe4401b40218042 0x13bc1aa402980a6)) (q (w 0xa4010405385ea 0x125400f805305e2 0x1ecc10784608043 0xe94178801f092a) (w 0xdc20480ad0042 0x1254029834f09c6 0x7c1dd83d50592 0xa601083a505e2)))))) (q (q (q (q (q (w 0xde402823d0d75 0x1ecc014820f0b21 0x125400f8021074a 0x15040028896803f) (w 0x108c02e400589f2 0xe9409a40218872 0x13d438e4029874e 0x1661ed816100a7)) (q (w 0xe0a02ec4fd047d 0x604230403d807a 0xfb402c408d895e 0x40024059803e) (w 0xbc43c7400580b2 0xf6c002826a811f 0xf6c1354005803e 0x88444b40ad803e))) (q (q (w 0x1450485390002 0xbc427184e900b2 0x13e40bf4059815a 0x16400284950b22) (w 0x9b407f843e800b 0x6ec13d8281089e 0xe6c50684e109c6 0x7c1f682c91156)) (q (w 0x1661788495011a 0x23c404682c91155 0x1da2056c49505e2 0xc8405680af8a8a) (w 0x141f6871b0762 0x1c6a056c01f07e6 0xfb41f980050a8a 0x43c36c40b5803e)))) (q (q (q (w 0xfcc00280b5017f 0xabc05740c9803e 0x1394107887e81ab 0x110432380591156) (w 0x23405680d50a4e 0xf6c38882f1092a 0xfcc00283ed0e36 0xc841d882c9003e)) (q (w 0xe40e6808280b3 0x220c26f88a3063e 0x17a402081f90676 0x1c44065836301d6) (w 0x62c13b871e8107 0x157c4ee80fd8312 0x1254081813b0106 0x26f442640838e22))) (q (q (w 0x1cc42af830113ba 0x17a40a080470fc6 0x18a414480cb0cb6 0x2d436c80590106) (w 0x1a5406a876d030a 0x32436180ad02fe 0x1c441788495011a 0x141f6871b07b6)) (q (w 0xec4164801f07e6 0x16405740838642 0x16ec0a0837b088a 0xe742f487e30ace) (w 0x2b40bf86950106 0x1c4406486c30196 0xfb41f9871b07b6 0xec419080050eda))))) (q (q (q (q (w 0x2ec3144059803e 0x164208841910fe 0x20c1c883870052 0xfb41f980050e36) (w 0x29fc1494059803e 0x1c4402c857e8107 0x7c1ed83f3000a 0x164047836480b3)) (q (w 0x1600f83f3000a 0x1a6200fc1810401 0x6042ca40598a02 0x6a425b82ad0972) (w 0x23e0d481eb05ba 0x4c1a8800f08f1 0xe64285840d0f56 0x9aa056c3e105b2))) (q (q (w 0x2b40aa40af8266 0x2d60008266815b 0x10ac22482db0ee1 0x2ec1ec81548177) (w 0x2ec20681908177 0x3240ad81548193 0x3560cd86ee8193 0x2d605d80b50449)) (q (w 0xe2425581dd03a1 0xb0c33d810384aa 0x2d406480e5042a 0x1c17f84b6816b) (w 0x39410a81028223 0x2ec08880c90a2a 0x2d605a80ad068a 0x2ee3438969071d)))) (q (q (q (w 0x21a2064c00108e1 0x2d4520828f055e 0x32416180c90cf6 0x26540548600816b) (w 0x2d627c80b48153 0x3262178a2b0a65 0x18a081c0b50481 0x1ec43b84111847e)) (q (w 0x3ac0d4863f024e 0x18043778063009a 0x32450f89b6824f 0x72099c2d90352) (w 0x1e404280d903f2 0x1ec415f85e102c6 0x3244db81330866 0x49404c812705b2))) (q (q (w 0x18c02680eb01d2 0x6a430086ef0cca 0x22dc39e401d847e 0x2d41838103003a) (w 0x61417f401d815a 0x324332835d011e 0x74062863f02a2 0x2d40d480ad0c02)) (q (w 0x10ac189401d8206 0x11b200ec01d016a 0x13dc05a80750cf6 0x1d41124085803a) (w 0x741d880b5015e 0x85c43e401d810a 0x168c1a18018810b 0x23e11380628033))))))) (q (q (q (q (q (q (w 0x18aa056c8d30d71 0x912019c1470066 0x2be0cc82cb042a 0x32628c85070489) (w 0x11605180450255 0xfdc0cc82650c05 0xba401a40a38a2a 0x188c1018925045a)) (q (w 0x200412287c70376 0xa6c33e850101ea 0x98c073839d0182 0x156c2d485e30de2) (w 0x4ac2c08047009a 0x50c4b486690412 0x324301830f0e12 0xfdc16581990926))) (q (q (w 0x28c47689530a2a 0xed427f86fa806b 0x5cc255810508c2 0x66416580c9006a) (w 0xd6249851507ee 0x14641da83ab0801 0x19a4230845b09c6 0x14541fb81050956)) (q (w 0x124c01a8199061e 0x13440f84208147 0xd433483aa8193 0x3a6105864a81cf) (w 0x3a421a8a550041 0xd408280a301ce 0xd618781990926 0x18a051c17f00c5)))) (q (q (q (w 0x15f2073c035035a 0x39c21a842314aa 0x1bec27f81d681cf 0x11d4073803500c6) (w 0x1baa073c207006b 0x18a067c0cf01a2 0x150430e40f583ae 0x41628286108207)) (q (w 0x18a05dc4c10175 0x214c3ee41278936 0x121c4de84bf0bee 0x4d60f881ce8267) (w 0x1f04321812f0c09 0xfec4138604825f 0x18a409c860a828f 0x53612680628273))) (q (q (w 0x280a0a8c4390385 0xb8403185b50336 0xb8416482f882ab 0x19ea0adc5c902aa) (w 0x17240aa815b0f16 0x14f408b415585c2 0x10443e9411787c2 0x111c09285a70182)) (q (w 0x142c4888269022e 0x3941cc83e105d2 0xa2c2dc82ef01a6 0x6e4170411785c2) (w 0xaa41f4830882b7 0x56c17f83a307b2 0x1bac08b82e10a16 0x5b413b80e50586))))) (q (q (q (q (w 0x56e17080d305c2 0x58e16184f50dd5 0x19fc21883d10351 0xf1444882e702c6) (w 0x34c0728453022e 0x45e17083b102b6 0xb8408b856b0cb1 0x173208bc2c30dd6)) (q (w 0x16e20adc237003a 0x1bac08b816389ee 0x1740aa41178586 0x47c07089f30b9a) (w 0x6bc0b7816d0596 0x56c2e3811705c2 0x7ea02ec27f0bfa 0x24d4262844d05ae))) (q (q (w 0xb8402e83b50ab2 0x7d424b81a680bb 0x1734072815500c2 0xe7c1a883ad01a6) (w 0x224402e83890732 0xbdc08b82e102da 0x42a185c680bb 0x17432c80970dd6)) (q (w 0x17608b85c905c2 0x91c28381550b99 0x6e417f83211236 0x13dc33d80d30926) (w 0xb8408b805d0b72 0x1962030c10300bb 0xbfc190801b0a8a 0x17340cd806281c3)))) (q (q (q (w 0x15142e28239049a 0xb242da846f0b92 0xb84069805d0c3a 0x1f942e389690b9e) (w 0x38417388910926 0x124c3f281b90b8e 0x1874170889105ce 0x58c375405d80ba)) (q (w 0x18437540d380ba 0xdbc1e6405d80ba 0xb84069805d0cfe 0x1862e384b700bb) (w 0x184000846d0b91 0x42e340d38b8e 0x18b42a386ea81c3 0x34c2e288b10c3a))) (q (q (w 0x3842e485c700ba 0x386000803481a7 0x2282030c01100c1 0x13ec19a41038482) (w 0x38e28680e2822f 0x177208fc1710ced 0x142c4604155868a 0x86215802082b7)) (q (w 0x1fa0b6c2350751 0x14ac041407f873e 0x5be12880628107 0x18a0b8c1ef00c5) (w 0x125c031417f83ea 0x61624680628307 0x18a0c8c23b00c5 0x634031419783ee)))))) (q (q (q (q (q (w 0x5f60be8062831b 0x64a031c21300c5 0x6640ca41938332 0x61e0cc8186832b) (w 0x17a0d0c19904ad 0x66412a405f8332 0x6660cc82448347 0x124c37580d302c5)) (q (w 0xb9c02e84ab08b2 0x58e27a80d38b8e 0x11720d2c4930dd6 0x15142e241a78146) (w 0x257c069814d035b 0xd1c1a5834f0586 0x6b20d7c1630dd6 0x7240d7818700ea))) (q (q (w 0xb0c22c845d12be 0x17417381630dd6 0xd2c1a7834701a6 0x7240c341a5834a) (w 0x34a0d7c45908ba 0x76c0c941b189fa 0x69e0c181a68373 0x70e0b1816f0dd5)) (q (w 0x17424981af03b1 0x70c0b186eb05ce 0x5ae0b5845c835f 0xd044dd807f00bd) (w 0x127c1cc83f901ea 0x25a40d881af00ba 0x66c11a85cc80bf 0x6bc2fe81b100ff)))) (q (q (q (w 0x173c1e2805f0b6a 0xb9c02e81a712d2 0x6c407a405f8362 0x6c40d785fd00fe) (w 0x6b203fc9690b9e 0x17c30e807f0036 0x5aa02fc6eb01a6 0xb9c02e81a50926)) (q (w 0x58c02f85c90dd6 0x17e00286f880bb 0x11cc23d81930309 0x1fe49984bf09d2) (w 0x25a4303824f0da5 0x12b417b846081a7 0x5ae1d1856c82c7 0x210426f817f0a49))) (q (q (w 0x1be41c98155095a 0x5ac1a486f10002 0x11f41f6842905ee 0x6960bf84de8327) (w 0x18cc23b85430da6 0xd241c98155095a 0xfb421482f702d6 0x64c242847f08fa)) (q (w 0x6b61a481548327 0x1f2c2f4819709bd 0x9cc10485810ab6 0x2641c9860b0db2) (w 0x14b439581a5035f 0x28c0e584e9120a 0xe4c0b184ad02e6 0x1bdc0d6871f0906))))) (q (q (q (q (w 0xd241a2847d0326 0xfb41f8842905ee 0x60c26f419387de 0x6961c984ad02fe) (w 0xfc4305819b053d 0xfbc38f83ed0dee 0x940c3810e8387 0x42c4d98a22804b)) (q (w 0x8c0398157021a 0xaac012845f120a 0x24c46d84668047 0x136c314810f097a) (w 0xd9c01181f100e2 0x19ec0c985e90726 0x6940cd86c3060a 0xfb437b83f10c16))) (q (q (w 0xbdc0b587110e3e 0x8e25683ef0852 0xee411682970329 0x7e408782cd05ba) (w 0x117c27184f1120a 0x960ae823707e2 0xaac01281870385 0x1a41b3806d00de)) (q (w 0x1b0c2568023072a 0x1c4433d81a50336 0x182c21482f702d6 0x1c7c1f686f707e2) (w 0xda400c402387de 0x9d408483290826 0x1cac2b485bd0b36 0x1e7c2b0855f0ac6)))) (q (q (q (w 0xd4c04c821101da 0xc1437487230886 0xdac00c4025809a 0x4241e383290826) (w 0x158c2b485ab0b36 0xc1407685610abe 0x3040c482ba8033 0x96c075819d0c8e)) (q (w 0xbac2cf85670af2 0x27404d854d0b2e 0x1cac01782750032 0x14b427283a705ca) (w 0x7f401281690782 0x110c1a98173030e 0x19ec39181930762 0x8c36c83050dd2))) (q (q (w 0x182c0cd86c3009a 0x1c7c1f686f707e2 0x10a417b816b0e22 0x9d400c402587de) (w 0x241429680990e56 0x18a4012845f10be 0x194036806f0272 0x110c1a9806906ce)) (q (w 0x1ba439181930762 0xbdc0b587110e3e 0x13401186d90852 0xfc430583ed0dee) (w 0x12b41ca807b07de 0x57c42f88d08033 0x112c3fb8071038e 0x641c984ad06ce))))))))) (q (q (q (q (q (q (q (q (w 0x182c33d819b0d86 0x5ac388871f07e2 0xfb437b842905ee 0x1caa00cc3ef0046) (w 0x5cc051852d035e 0x72c23084e9120a 0xd241a284ad0306 0x1bdc21482f707e2)) (q (w 0x6401183ef07da 0x202c2ff4019835a 0x96000860c8047 0x222017c5e51255) (w 0x198c01789cb084a 0x19623282fa805f 0x11b2034c9910e35 0x140440b406d8cda))) (q (q (w 0x1c6249871a80df 0x1ba039c2fd050d 0x1bf2037c51500e2 0x902037c06f022e) (w 0x286c037871b09f2 0x1bc38d81610e3a 0x1b40b0406f878a 0x1c61b8840e80db)) (q (w 0xf4a018c50b0061 0x142c38c407b87be 0x14e03680528113 0x14b414983590665) (w 0x1b628d84b113be 0xc34372825f1169 0x142c27c833f10d2 0x1b442a1871d02c2)))) (q (q (q (w 0x102a029c66d00a6 0x1b41498871098e 0x13e4018840d0a16 0x34030409391da) (w 0x24c1354061800e 0x150403085470002 0x13e4088409380a6 0x27627c81028137)) (q (w 0x48a081c09b112d 0x148c1ab81010072 0xae404483c901b2 0x2c03086491132) (w 0x13e4087400b8a16 0x1b140cd809c8073 0x122400286f90072 0x1c1c44b85470016))) (q (q (w 0x272005c1030a82 0x5e206cc48913aa 0x1b140c580c50766 0x40608984f9021e) (w 0x18341ef80d107a5 0x36428583a30202 0x1c8438380050df2 0xfc390800b007e)) (q (w 0x15042a384f70206 0x2e0298093112e 0x34619080610265 0x66c06cc0390d89) (w 0x122404e80d10e42 0x150404988970a8e 0x24c383805f00a6 0x1c1a068c0530a82))))) (q (q (q (q (w 0x44c125405f80be 0x13b40ef82008203 0x44c0ad88990302 0x402081c50b00c2) (w 0x42e324889b0e76 0x62c27c83390206 0x36404e87210642 0x36603081b2813b)) (q (w 0x157c39c89ff1135 0x281432441018202 0x40619081008207 0x15c4a881550011) (w 0xe8c080860d07be 0x1ec30640578206 0x40c02b81010746 0x12fc20580d90d8a))) (q (q (w 0x142c383805f013a 0x24c44b854101a2 0x137a005c00b00a6 0x13dc0054057863a) (w 0x14c04988970136 0x1dc408f820c8017 0x7ac24384ab0986 0x17e27487e480a7)) (q (w 0x1ee0c2818d144d 0x24007801300b9 0x276217841f0127 0x9ac005840d0eee) (w 0x23ac3fb40018002 0xb6016818681a3 0x60c257817109bd 0x15c427b86a081b3)))) (q (q (q (w 0x150c27c80428203 0x17cc4d341038002 0x90c02e410d8a16 0xe8c2f9805b01de) (w 0x16e1ec8839062e 0x1c41c5829d002d 0x57c04084f909ba 0x46c216852300b6)) (q (w 0x24d437385350612 0x43441c837106ea 0xa2c18b82a90be6 0x2c28583a307b2) (w 0x13d436d40178202 0x40c040c00100b7 0x19243cc85ea81df 0x154c2b3869f027e))) (q (q (w 0x2c06583cb0b66 0x1c8400b826b060a 0x21e2081c0010a86 0xb14468885f126a) (w 0xe7c2f5410f81c6 0x7cc026804901b2 0x604257810f0c92 0x184080800b0fee)) (q (w 0x1c8400b826b060a 0x43e27c80010a86 0x24d42d982a10d91 0x10742148a070796) (w 0x40400580cb0206 0x1c8400b826b060a 0x1b12081c0010a86 0x150c0008103021e)))))) (q (q (q (q (q (w 0x42a186f9004a 0x16c00b826b01de 0x5e08080050002 0x121c33786dd140d) (w 0xdc40ed8a28804b 0x26f413b80250632 0x18428b8487007e 0x2c25f853b1266)) (q (w 0x962a180170002 0x275c3ea81d50a69 0x18401283990922 0x142425f800b0a86) (w 0x121c36e4017802e 0x5e00b8080804b 0x12fc44187d503a9 0x1c840cd86c480b7))) (q (q (w 0x14ec1ba810c80c3 0x2061d183d90552 0x24009800f0361 0x3e0ab889e8013) (w 0x2112009c3891471 0xb5c48f40ef8002 0x115c1108379098a 0xaa404085f3021a)) (q (w 0x2c28583a307b2 0x4b2040c0ef002e 0x181c32285e70092 0x26c00b41018dea) (w 0x427a86c48137 0x32c1f180aa8207 0x2ac27a87208157 0x9042c288410002)))) (q (q (q (w 0x13e404d8103002e 0x472055c08104d6 0x1074225410f8336 0x189c007838e8227) (w 0x5741cf82850226 0x1bd43228101009a 0x161400a873d021e 0xae40f880130206)) (q (w 0x90405582a10442 0x204135809b09f2 0x5c000800b01de 0x20a2007c8890003) (w 0x142403f847b0076 0x24cc27484bf0e8a 0xe4c25a84da8027 0x4a040c09300ff))) (q (q (w 0xb542268403062a 0x20415b82410712 0x13e4007822103e2 0x2c28b80170a2a) (w 0x247a007c001097e 0x12fc28b80090712 0x4444822103e2 0x287a004c0170016)) (q (w 0x80416a844d076e 0x136c49981c909da 0x24c004838903be 0x222411081f100fe) (w 0x428b84bf001e 0x5c01c80170016 0x2624a84ba8003 0x6000800501dd))))) (q (q (q (q (w 0xf3a005c06f0e11 0x14ec275897711c6 0x24a007c50b0a72 0x24a009c9350792) (w 0xe244d2401780f2 0x60c05182d30126 0x1c006805c8073 0x109c06840078022)) (q (w 0x10343d08a7d0126 0x460058604801b 0x24a037c5450d79 0x1e625f840b04b2) (w 0x1034036840b0125 0x1e640e807880db 0x86c15282a70355 0x14844a8809280ff))) (q (q (w 0x71400f408189d6 0x26e0ff85ca803f 0x6e2055c88d0d89 0x4a01fc277007e) (w 0x131c14940d18a16 0x1b628588ed00da 0x12fc28b80250125 0x3be2118092804b)) (q (w 0xee4f4803b07ad 0x40611581210635 0x21a081c0c504b9 0x5e0a28999002e) (w 0x266400b838d0125 0x24a00bc145032e 0x13a426480878f6e 0x1a62087c4df09ae)))) (q (q (q (w 0x1a1a08dc0070a16 0x1c02c411d82aa 0xffa090c41100b3 0xbb43434123932e) (w 0x19ac436802f06da 0xbe00383a307b6 0x472059c0b30d39 0xec42e411d8cde)) (q (w 0x24d429c832509d6 0x14144b482c501b6 0x1f9401684588077 0x124c255874709d2) (w 0x18b402c8706805b 0x13fc20885450246 0x48e27e816681b7 0x24ca096c0db0242))) (q (q (w 0x111c08683930102 0xa2c1d184110dce 0x4b438d870507b2 0x1c12040c4ff01b6) (w 0x105436d40db89fe 0xa3c016412d8da2 0x4b609686cc8273 0x43e3a384ab021d)) (q (w 0x51639084150dfd 0x4b20aac7a50c01 0x55e003841102ca 0x25628280950875) (w 0x22404a84150215 0xc8411c80ad0316 0x25a40a280330036 0x55c0a6862d000e))))))) (q (q (q (q (q (q (w 0xcc0b281548067 0x1c04084110242 0x1a61ee80688067 0x6d4275810107ad) (w 0x190c36b894b0572 0x13415880c1018a 0x1af40c5891d0de6 0x25a438a85050472)) (q (w 0x18940a68605014e 0x59c03486fd0836 0x104401986d100b2 0x24ec36c40338102) (w 0xf5a034c0810822 0xbf443c84a300e2 0x7ac3a388610a3a 0x144c1d184110956))) (q (q (w 0x3b42b0879d000e 0x1b6400286f7009a 0x18a409d809f0102 0xcc305871b00d2) (w 0x43a034c0330346 0x5fc3a381830a3a 0x1b6420880070252 0x1a601980690102)) (q (w 0x105c31482910949 0x1b6438d80690e0a 0xe82034c0810066 0x73c0b1837300d6) (w 0x12bc0be80d909ae 0x19d40c1817f051a 0x10643148007005e 0x1a439584150e0a)))) (q (q (q (w 0x20436c84110e36 0xf4192406b8066 0x20bc0d9835709da 0xc9c0d182b3105a) (w 0x1b64003802f0a16 0x1064314806b0102 0x1a439584150e0a 0xbe01984110e36)) (q (w 0xd9400e82370d85 0xbc00ec0810db2 0xf4a017c02f0586 0x1c140788919019e) (w 0x1d942758629082e 0x1dc425587470522 0x1b640728411078a 0x1c6c040802f0e56))) (q (q (w 0x18a41d180b28067 0xcc20a84190e0a 0x39420883c50e36 0xbc082801d005e) (w 0xbe062873e803b 0xce21b84250125 0xf603e81150889 0x36c206872f0235)) (q (w 0x5dc07b806680d3 0x15a409581070212 0x3b42b0879d02ea 0x1a41b24067813e) (w 0x1c24a805680d3 0x1ae00382ae80af 0x1f1a038c0070375 0x1c15e407d800e))))) (q (q (q (q (w 0x25600388628103 0x214a053c00706bd 0x1c1c240ad800e 0x36e003838a8167) (w 0xa0207bc0070e31 0x1c0b64101800e 0x42600388e4820f 0xeaa085c00714f9)) (q (w 0x1c14d410f800e 0x46e0038674822b 0x1fda090c0070d31 0x1c0ad4129800e) (w 0x556003832c828b 0x7020abc00706b9 0x1c041415b800e 0x4ce00381328107))) (q (q (w 0x32044c0070111 0x1c02d400d800e 0xc6003803080b7 0x1b2029c00700a5) (w 0x2b403c4007800e 0xc0a036c487097e 0xf4167407986fa 0xf60f383810096)) (q (w 0x1b32056c0c50561 0x11bc0a6815d89fe 0x1a20afc069024e 0xc432541618c5a) (w 0x148404384de8063 0x252c0f884af09d2 0x21e2498145027a 0xf9432489ff0159)))) (q (q (q (w 0x21c27e87070e16 0xc600d804d0062 0xc4043c4ff0c01 0xc6034815f02c2) (w 0xc44c883dd02b9 0x13fc37e403180d2 0x151437c40ad8586 0x221c001831a82bb)) (q (w 0x1cfc21e82ff0182 0x5f415082d308c2 0x10340a2886902e2 0xa8c01740038956) (w 0x13fc35c80030c7e 0x56c263807d0152 0x25a402c864b0956 0x18b40a184430a0a))) (q (q (w 0x1c82001c191024e 0x1514383402f8a8a 0x18b4001805989fe 0x1e41bf80668007) (w 0x118401e82e90656 0x152c2cd85930b76 0x158c2ad856702e6 0x13424180ed0256)) (q (w 0x1bfc36f863f0c42 0x2a427f81430dde 0x192c255800d04de 0xec249862d12d2) (w 0xc0cc821503ca 0x18b402c83c50596 0xe00e80690062 0x1a4001862d0159)))))) (q (q (q (q (q (w 0x3631680868007 0x3200ec5450c19 0x1a448e80690006 0x1a1a001c069020a) (w 0x1c42006c0bb0032 0x6430940318afe 0xee0a182c68033 0xf61b280030931)) (q (w 0x1661c081410115 0x1dc2033c4fb0e09 0xb4407b40698216 0x110432382b902aa) (w 0x1a621c806880f3 0x1ebc4bd85510fd5 0x133a03ec14b07e2 0x45c382408782a6))) (q (q (w 0xf400180e08153 0x1160bb8044815b 0xf44b480030c65 0x2ee01e89690e42) (w 0x3de300824f0d99 0x110c00180e102cd 0xfdc3014105807a 0xd601a87128217)) (q (w 0x139a08bc0e10db5 0x18cc377819b0472 0xd419a870712d2 0x5412786368257) (w 0x170200ac5d5019a 0x24d40498879120a 0xd2066c0e3058a 0x52e01e800309fa)))) (q (q (q (w 0xf400180e10d89 0xf4001811682a7 0x45e27e803d029a 0x17aa02fc05f0e8d) (w 0x5e0208049002e 0x16ac14a80850439 0x5c075855f0e72 0x152200bc0cb01f6)) (q (w 0x50c00b86490882 0xc1405681670c56 0x32c01e80bb03d2 0xc840df81170296) (w 0xf409380e50006 0x49c02787a2802f 0x5440844041807a 0x1262808a55128a))) (q (q (w 0x5c02080e10e0d 0x5e27e803d0006 0x252409084c501dd 0x54a020c8dd0a02) (w 0x5c35e8545002e 0x5e27e8105022e 0x5a027c9910079 0x5e27f803d0322)) (q (w 0x1c5436980b50d7d 0x4e2042c03d12d2 0x1acc35e84e70856 0xf400180850336) (w 0x662042c0170296 0xb2c0cc40b58036 0x3be27e80608177 0x25a427f86ff0082))))) (q (q (q (q (w 0x3ee0a58017007a 0x25a403088dd0255 0x21e42e041058642 0x13f408241098126) (w 0x21ac28083c90126 0x66c4ea8635027a 0xc01e814b002e 0x45e2008990820b)) (q (w 0x3ec0cd81050d65 0x3ba07dc0170296 0xf44b480fb010a 0x5c05d80170296) (w 0x39401e80b501ca 0x8e43694085802e 0x2d601e8969010a 0x2ee01e82390109))) (q (q (w 0x10e437682990059 0x155a016c4ab007a 0x1b32077c0050926 0x30c2cb40fb8472) (w 0x16ac2cd85ad05d6 0x114076855f0ac6 0x120c026809f0276 0x12430d4045860a)) (q (w 0x12611c86370db6 0x2d44ea8085008a 0x30e01e814b002e 0xba411c814f0db5) (w 0x3b42b1859b036e 0x134042814b007a 0x4ec02440ed802e 0x3b404f8048820b)))) (q (q (q (w 0x214061826f020a 0x5c05a89d5007a 0xe5c34940498296 0xb1449a80930066) (w 0x18dc2ef861b01c6 0x13404280590176 0x1664ea83050906 0x33204fc14b002e)) (q (w 0x186c16289350066 0x2ee04c82390c6e 0x21407d8045013e 0x5c05a89d5007a) (w 0x16405a409f8296 0x9e405d814b002e 0x21407d8049013e 0x5c05a89d5007a))) (q (q (w 0x8e436340498296 0x1b4202cc03d010a 0x1640248239012e 0x12601e808501f6) (w 0x6c36580770d99 0xf404285070092 0x2374017404989fe 0xb1449a80e30126)) (q (w 0xf44b48049010a 0x189c016802e80b3 0x191406384410076 0x12400b814b00b2) (w 0x25a437f803d12d2 0x9c4022402f807a 0x52c00b802f0092 0x1ddc52a876e808b)))))))) (q (q (q (q (q (q (w 0xdec2ae40598c56 0x26405c808b030e 0xcc04980cd02c6 0x2ac071893510f2) (w 0x124c02c802d0c92 0x5c0268085042a 0x27540a18045007a 0xbc24183050a8a)) (q (w 0x45c0a580170092 0xc84072803d0006 0x304032402d8886 0x16f443a846708d6) (w 0xb142cf85990ace 0xb416f8639036e 0xbc241830513aa 0x21400b814b0286))) (q (q (w 0x25c38a402d8092 0xb401e89690dfe 0xb40208122805f 0x194c048402d807a) (w 0xce01680850006 0x11606387f503c5 0x12401680330c7e 0x52c0178305002e)) (q (w 0x13143ea8080802f 0x13fc00b402d926a 0x24c46e815c802f 0x12416280e3126a) (w 0xf4042850700ee 0x1a40ae402f802e 0x8c220803b0c3e 0x39403b802f0c7a)))) (q (q (q (w 0x52c0428507002e 0x152011c03d0092 0x8c056802f8a8a 0x3ba011c0490006) (w 0xf40428507002e 0x1e2c37e40338046 0xf401180330dde 0xf200bc4ff002e)) (q (w 0x1d6c0b7801d0082 0x1802011c017007a 0xf400b802302de 0x252c27481088047) (w 0xf428082b90792 0xf40698015027a 0x5c2fd80030216 0x5c01e85fb149a))) (q (q (w 0xf400b80f70232 0x74c01040158046 0x124c00e88dd0eee 0x5c05785f9007a) (w 0x8c00a803d0232 0x74070802e803b 0x56001803d002a 0x5c00a876d009d)) (q (w 0x5404b8010802b 0x7601e8003002e 0xf400b83fd0c01 0x5c00a8011003a) (w 0x42001c4ff0006 0x400140118a8a 0x5607387128007 0xfa00bc1831101))))) (q (q (q (q (w 0x121c1c48223005a 0x16c499401d8bee 0x24a010c0250712 0x8e41c897b0226) (w 0x10c012c003000d 0x122c021402d8006 0x26a016c003005a 0x69c43c80710006)) (q (w 0x11440cf866f00f6 0x442017c0030a1e 0x18b439540338006 0x2f4121403b8002) (w 0xee012803a807b 0xc051818300bd 0x10e0cd871e8083 0xc601d80010061))) (q (q (w 0xc4024c00301e9 0x1be411a8060809f 0xc401a8969000a 0x13c016860d0076) (w 0x8cc45a402d8006 0x384016404f8006 0x180a016c03b0062 0x430540318902)) (q (w 0x1661f880868077 0x1d4a02dc00300c5 0x3c41d18073019e 0x2a030c0030216) (w 0x15ca031c3c50a8a 0x12c0f3818b0906 0x17a4092871f04ea 0x56441c801d0c52)))) (q (q (q (w 0x3cc00c868700b2 0xb4151806307e2 0x1b6402886f7016e 0x6600183c50482) (w 0xb40018241075d 0x191c03e83c50016 0x16c00080610032 0xc01e400b8076)) (q (w 0xee2a2802c8033 0x1c6c01d81110db1 0x2c201ec0030002 0xaa43758379022a) (w 0xbc068850b0be6 0x14051818302c6 0xf41ec80190746 0xbe00180010e22))) (q (q (w 0x1b62025c03b0e35 0xf9c03840518066 0x1a1c271898301fe 0x4c506834d0052) (w 0xa841518647126a 0x1ff410040598006 0x260c0ff8261024a 0x1c41a68029125a)) (q (w 0x137426384c50072 0x17a40cb839f01b2 0x1bdc14a855f027e 0x2c002802f0196) (w 0x60c051816300b2 0xa60018001007a 0x142010c0210e3d 0x12a014c0010052)))))) (q (q (q (q (q (w 0xbe00180010622 0x4c4075818b0765 0x1340448647018a 0xc31483110e36) (w 0xe4036871e8073 0x1bdc014802f0db2 0x4002800b0c52 0x21e4274818e805f)) (q (w 0xc8c0a283c90126 0xc28582b9027a 0x3141d981028073 0x151436c80390c8e) (w 0x2c017804d005a 0x400286f70316 0xfc13e402f8052 0x1c7c287811d097e))) (q (q (w 0x1c440148215005e 0xb6c0d0402f8002 0x15d421081730162 0x24d4150821f0b0e) (w 0x62c07282150046 0x21dc06f83790006 0x17cc08682a90182 0x854231850b062e)) (q (w 0x1bdc014800b01ca 0xf6400c83a3000a 0x4388802f0e36 0x264c06d882a8047) (w 0x25441a6800d077a 0xf64011871f0a1e 0x1c441d1802f0e36 0x682006c0030002)))) (q (q (q (w 0xf1407282150266 0x2c006819b0e3e 0x400286f70052 0x35c06e805c8017) (w 0x144c1ec88150032 0x1b0c118860a801b 0x6600180010016 0x4005808f0d85)) (q (w 0x3402540238006 0x400586c30e22 0x2c00086c3017e 0xc14022400d8006) (w 0x217c17b80128053 0xa432388d1058a 0x14340948181095e 0x1bdc00680190046))) (q (q (w 0x1b0c015871f000a 0x2fc00180010016 0xc000800b0d86 0x2a006c62d0017) (w 0xec38440139322 0x34005801307de 0x6400684888033 0xc07a800a801b)) (q (w 0x4c1f780108033 0x2c00683c5005a 0x66c2a280ee8023 0x640088501005a) (w 0x1c52008c00b001a 0xb404b80110a8a 0x1ba008c00b12d2 0x2c008802d012e))))) (q (q (q (w 0x4e03a85fa8023 0x8e0cd80750da5 0xc00581d90025 0x1417980190046) (w 0x34001800b12d2 0x1d435940058022 0xc0058011000a 0x1411a800a800b)) (q (w 0x151409b40058006 0x2e0018031004a 0x1b62006c1a9023d 0x46000860b0482) (w 0x7a005c0030016 0x4e00183e709e2 0x4400580010809 0x1c388400b8006))) (q (q (w 0x1514008c3350e56 0x1c1401986d90033 0x1c1200fc003000a 0xc00080050032) (w 0x17a432f86468033 0x46a011c1410262 0xa84462402983e2 0x17a429080470a72)) (w 0xa402b839d1166 0x142c0448647018a 0xc144802301fa 0x53)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,121),(1,53),(2,213),(3,16980303924),(4,123708548448429),(5,16643792920),(6,139101711376436),(7,1035946675981058238),(8,1116960885362565172),(9,127554959941780),(10,14362312790),(11,139100838723624),(12,16643792961),(13,16711688264),(14,1040455223343644713),(15,136347495702568),(16,1117020266037182566),(17,74960522106062167871856665),(18,2072791),(19,116561655931021),(20,41210429085107409425496568324933623833),(25,1581096),(26,136903559970902),(27,963870386418819095),(32,16980344872),(33,614087777147786888521250578457),(36,2039848),(39,2072763),(41,139103724798145),(42,138552828133500),(47,139103791972516),(51,136353669947512),(53,12953575596),(58,16711688244),(60,614076597093027925041141768279),(63,119695093600585788241993750),(65,76473118375285377283366964),(68,118210453299357),(70,127556503576628),(74,135251608567967),(78,139103322218702),(80,37782068115730203068801032),(81,11073388584),(83,1107989422853562420),(84,136353669906519),(89,797224555756265524),(100,255037713018322819097787834388),(106,524947026748403106550892535833),(112,16980582614),(116,9335174014165904039988),(122,16710533160),(124,123159530414176),(126,1116958681976872999),(128,783720903834050612),(131,1139547607808819252),(133,117655797940248),(135,16980189236),(141,14429986988),(150,9298167936027263213632),(151,1008893188150665249),(153,127007955943617),(154,8707732500884695056524),(155,138546787024920),(162,14429814943),(163,1008892088639037473),(164,123708816744605),(171,1139527266910634036),(189,732948758678933967724783665156),(192,11611185204),(193,1908776),(205,3800421132487614603289),(207,15503564852),(208,1116998272919207977),(212,139101174472756),(226,103915459944500),(236,16711360564),(239,106115557072948),(241,84628017435291377369079833),(258,864774699728248856),(274,1139547059529613432),(282,16711606324),(292,116556286443604),(297,139100905775156),(324,106115556941876),(352,6715317487940734992405),(353,16711950551),(377,136902620020800),(410,8322211925),(499,127558516842548),(528,89464311009554755215458329),(580,14362001472),(682,227052842434582),(695,3252517),(698,3481897),(699,136353670496320),(700,3547433),(701,138555109081173),(748,9150287705672744869909),(760,16510730467),(805,1139547609151111356),(813,869299194304897169),(819,29319587400947447055491097),(924,3383607),(965,16711950537),(988,1121512861085368344),(990,954868682508214356),(999,864791192402665526),(1007,1950076232515354632),(1009,10330613552982870114321),(1012,71333560125763489279221905),(1014,864776896871931929),(1015,27808430103891370167140360),(1017,257506036793998641153001570312),(1030,8264843990133075779605),(1040,89464347903039054343880729),(1071,138004548583588),(1081,1013416031648350367),(1082,10330505466592283009046),(1092,1892542),(1122,18740379517029239962648584),(1123,66796287786463161051414536),(1124,19647073881740212246355976),(1165,136905708282057),(1166,16711868617),(1190,3468379729263694389268),(1204,2040039),(1207,2029313002487754702868),(1224,2040024),(1256,93695551328666361425813529),(1264,954875284611965077),(1265,1400679964231917606),(1269,1265568125979009046),(1279,1134975279509610535),(1286,1433759),(1323,1139547607807819828),(1331,9187455929888497270838)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2608772 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x1f8c035865b0bd1 0x155404c855f0026 0x1c440658079129a 0x8c07e84950052) (w 0x3a014c0030512 0x31446282a11112 0xa2401180890c8e 0x3e00186f7009a)) (q (w 0x3c38881330085 0x3f401486f7080e 0x110c00f80190db2 0x1b0c002800b01ca) (w 0x44382400f8002 0x462a28003000a 0x1c7a006c0030019 0x14c0b980a30192))) (q (q (w 0x66001800502ae 0x4436c800d0af5 0x3600080050e0a 0x3437b80190af5) (w 0x176409d80110db2 0x2c072800f0c52 0x436180050e0a 0xc00287b88017)) (q (w 0x42c0038136801b 0xc28a800d066a 0x764005400f8016 0x12bc3f440118006) (w 0x51405980a70302 0x4403a82048033 0x3e001800f0016 0xc002810f0e0d)))) (q (q (q (w 0xcd448e80348023 0x41a008c00b0022 0x1c1c325804f0352 0x1fba00fc003000a) (w 0x1c37c402385d2 0x1f7c2e140298006 0x12f400984690132 0x13a433385350c56)) (q (w 0x51404683e705d2 0x27fc24188c90c92 0xa402680070e42 0x124c4b481430092) (w 0x7c19a80350a0a 0x295c36d40078006 0x1e0018075000e 0xb043f6804d0045))) (q (q (w 0x6a407a84610822 0x12ac074805f04a6 0x1ae435b86c50c96 0x3940028011000e) (w 0xc0058493001e 0x13ec00287bc800f 0x1c00583210036 0x7e00180748023)) (q (w 0x8e00180f50015 0x1fb42ef80190c6d 0x6600181410262 0x5ec0de856f00fd) (w 0x29439c85750842 0x25bc3f9855f0ac6 0x62c02680c510ea 0x4a014c0030906))))) (q (q (q (q (w 0x199c3f7861b0132 0x18dc0a2808d05d2 0x1b3c28280190052 0x4b4011804d0336) (w 0xbcc36686d50da6 0x1c29389690a8a 0x3c2498011003e 0xc00284430016)) (q (w 0x2c003801f0f9e 0x2e19a8034800f 0x34007c0010e09 0xc0e2400d800a) (w 0x6600181de8023 0x94a011c0030301 0xc11a40298006 0xb600181008057))) (q (q (w 0x4da017c00307cd 0xc0cf40318006 0xe600181d8806b 0x23201dc0030105) (w 0xc074403d8006 0xe00180a2807f 0xc419a80250029 0x3600684fb001a)) (q (w 0x20340a382e9118d 0x134014846100be 0x124379864b007e 0x1bf407284ab123a) (w 0x124c00f86d1000a 0x5142f8802e802b 0x190c09788c88053 0x784410402f81ca)))) (q (q (q (w 0x170c0088579039e 0x9c05084690c4a 0x12bc01e84bd05d2 0xbc0a280290046) (w 0x2474379804d0906 0x5438e80490316 0x34282801f0da2 0x1c5424980050dfa)) (q (w 0x1c000871b12d2 0x1400380f88023 0x438d80110016 0x4600380050dfa) (w 0x5c04e83890075 0xe0c180030082 0xb0c00180010e55 0x403340038022))) (q (q (w 0xc00882c3000a 0x39416181a10007 0x5600682cb0022 0x1402a80e10449) (w 0xa606a86fa802f 0x19a016ca0d0059 0xbe00b80050092 0x1e2c00b800500cd)) (q (w 0x66c00e871e8063 0x4a00ec7110dee 0x524016803d13c2 0xba40504013800a) (w 0x13ec014402d807a 0x13ec1244029800a 0x5c01780310052 0x3400280150002)))))) (q (q (q (q (w 0x278c4e840158022 0x14e429a82a1097a 0x1bdc323885f0906 0x1c7c0048873004e) (w 0x7c42578019026a 0x3f408d8023006a 0xc00086d90a16 0x4400680050586)) (q (w 0x25a42bb4003802a 0x246c17940098da6 0x15dc02485010336 0x2a200bc489000a) (w 0x5c019819b0036 0x122400680110002 0x5e0028003002a 0xc8424a801b0041))) (q (q (w 0xcc00f801c8033 0x400b80090032 0x3400280150006 0x27ac0f140038022) (w 0x2635d8635006e 0x4c04a802d0c31 0x1acc0268009141a 0x7c2fc891b14ce)) (q (w 0x12428089910d7e 0x124c16180390016 0x1af400086c312d2 0x1c00280030d72) (w 0x15400582248007 0xac38240078002 0x2600180050002 0x13ec00080250e55)))) (q (w 0xac00140018012 0x13ec00340018002 0xac0008005001e 0x6) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h58 h64 h92 h111 h114 h120 h127
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2608772 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z1271 121),Z2271,Z3929⟩,⟨Z401,Z1532,Z2656,Z4017⟩,⟨(R Z669 u69 69),Z1765,(R u127 (R u121 Z3026 121) 127),Z4118⟩,⟨(R u114 Z927 114),Z2029,Z3569,(R u114 Z927 114)⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1367 u25 25) u59 59),Z2359,Z3950⟩,⟨Z472,Z1553,(R u120 Z2691 120),Z4038⟩,⟨(R Z775 u111 111),Z1818,(R u127 (R u121 Z3143 121) 127),Z4152⟩,⟨(R u92 Z1020 92),Z2059,Z3661,(R u92 Z1020 92)⟩⟩,⟨⟨Z141,(R u92 Z1432 92),Z2389,Z3971⟩,⟨Z512,Z1596,(R u120 Z2838 120),Z4059⟩,⟨Z795,Z1870,(R u64 Z3276 64),Z795⟩,⟨(R u85 Z1104 85),(R Z2168 u122 122),Z3791,(R u85 Z1104 85)⟩⟩,⟨⟨Z189,(R u85 Z1481 85),(R (R u114 Z2593 114) u122 122),Z3994⟩,⟨Z560,(R u101 (R u65 Z1692 65) 101),(R u121 Z2935 121),Z4082⟩,⟨Z825,(R u101 Z1938 101),Z3433,Z825⟩,⟨Z1182,Z2254,Z3907,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1309 u25 25) u28 28),(R u101 Z2310 101),Z3935⟩,⟨Z405,Z1538,(R u114 Z2675 114),Z4022⟩,⟨Z697,Z1796,(R u127 (R u121 Z3036 121) 127),Z4124⟩,⟨Z936,(R u120 Z2045 120),Z3578,Z936⟩⟩,⟨⟨(R u65 Z69 65),(R u92 Z1375 92),Z2366,Z3958⟩,⟨Z478,(R Z1577 u63 63),(R u101 (R u85 Z2746 85) 101),Z4043⟩,⟨Z780,(R Z1843 u44 44),Z3193,Z4159⟩,⟨(R u21 Z1046 21),(R u121 Z2102 121),Z3713,(R u21 Z1046 21)⟩⟩,⟨⟨Z159,(R u92 Z1436 92),(R (R Z2484 u111 111) u128 128),Z3979⟩,⟨Z521,Z1600,(R u120 Z2842 120),Z4066⟩,⟨Z807,(R u101 Z1891 101),(R u64 (R (R Z3286 u56 56) u63 63) 64),Z807⟩,⟨(R u85 Z1109 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3854,(R u85 Z1109 85)⟩⟩,⟨⟨Z286,(R u85 Z1490 85),(R (R Z2616 u49 49) u59 59),Z3998⟩,⟨(R (R Z589 u28 28) u44 44),Z1712,(R u121 Z2939 121),Z4097⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1959 37),Z3452,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u120 Z1215 120),Z2258,Z3915,(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1331,Z2329,Z3941⟩,⟨(R u65 Z443 65),Z1542,(R u120 Z2679 120),Z4027⟩,⟨Z723,Z1800,(R u121 Z3040 121),Z4130⟩,⟨Z982,(R u120 Z2049 120),Z3616,Z982⟩⟩,⟨⟨(R u1 Z101 1),(R u92 Z1422 92),Z2370,Z3963⟩,⟨Z495,Z1584,(R u120 Z2793 120),Z4048⟩,⟨Z784,Z1853,(R (R Z3207 u122 122) u128 128),Z784⟩,⟨(R u85 Z1062 85),Z2117,Z3722,(R u85 Z1062 85)⟩⟩,⟨⟨Z176,(R u92 Z1440 92),(R u121 (R u114 Z2516 114) 121),Z3984⟩,⟨Z547,(R u92 Z1633 92),(R u120 Z2888 120),Z4070⟩,⟨Z813,(R u101 (R Z1904 u69 69) 101),Z3335,Z813⟩,⟨Z1129,(R Z2218 u111 111),Z3875,Z1129⟩⟩,⟨⟨Z293,Z1512,Z2639,Z4004⟩,⟨(R u92 Z597 92),(R u114 Z1752 114),(R u121 Z2943 121),Z4104⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1985 101),Z3508,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u120 Z1223 120),Z2262,Z3920,(R u120 Z1223 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2345,Z3945⟩,⟨Z459,Z1546,(R u114 Z2687 114),Z4034⟩,⟨Z749,Z1813,(R (R Z3099 u122 122) u128 128),Z4136⟩,⟨Z989,(R u120 Z2054 120),Z3652,Z989⟩⟩,⟨⟨(R u65 Z127 65),(R u92 Z1427 92),Z2374,Z3967⟩,⟨Z503,(R u127 Z1589 127),(R u114 Z2797 114),Z4054⟩,⟨Z789,Z1866,(R (R u127 (R Z3260 u111 111) 127) u128 128),Z789⟩,⟨(R u85 Z1069 85),Z2161,Z3763,(R u85 Z1069 85)⟩⟩,⟨⟨Z183,(R u92 Z1446 92),(R (R u114 Z2588 114) u122 122),Z3988⟩,⟨Z556,(R u92 Z1643 92),(R u120 Z2908 120),Z4076⟩,⟨Z821,(R u101 Z1933 101),Z3388,Z821⟩,⟨(R u85 Z1159 85),Z2250,Z3898,(R u85 Z1159 85)⟩⟩,⟨⟨Z335,Z1519,Z2645,Z4011⟩,⟨Z647,Z1756,(R u58 (R u57 Z2950 57) 58),Z4112⟩,⟨(R Z906 u50 50),(R u101 Z2000 101),Z3515,(R Z906 u50 50)⟩,⟨(R u120 Z1228 120),Z2266,Z3924,(R u120 Z1228 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z1274 121),Z2273,Z3930⟩,⟨Z402,Z1533,Z2657,Z4018⟩,⟨Z671,Z1771,(R u121 Z3027 121),Z4119⟩,⟨(R u114 Z928 114),(R Z2035 u56 56),Z3572,(R u114 Z928 114)⟩⟩,⟨⟨(R u65 Z66 65),(R u92 Z1369 92),Z2361,Z3951⟩,⟨Z473,Z1559,(R u120 Z2692 120),Z4039⟩,⟨(R Z776 u111 111),Z1828,(R u127 (R u121 Z3144 121) 127),Z4156⟩,⟨Z1027,(R u121 Z2093 121),Z3665,Z1027⟩⟩,⟨⟨Z150,(R u92 Z1433 92),Z2435,Z3972⟩,⟨Z516,(R u127 Z1597 127),(R u120 Z2839 120),Z4062⟩,⟨Z796,(R u37 (R Z1888 u5 5) 37),(R u64 Z3277 64),Z796⟩,⟨(R u85 Z1106 85),(R Z2169 u122 122),Z3792,(R u85 Z1106 85)⟩⟩,⟨⟨Z191,(R u85 Z1482 85),Z2594,Z3995⟩,⟨Z562,(R u101 (R u65 Z1698 65) 101),(R u121 Z2936 121),Z4084⟩,⟨Z826,(R u101 Z1939 101),Z3436,Z826⟩,⟨Z1187,Z2255,Z3908,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u92 Z1325 92),(R u101 Z2311 101),Z3937⟩,⟨(R u1 Z411 1),Z1539,(R u114 Z2676 114),Z4023⟩,⟨Z702,Z1797,(R u127 (R u121 Z3037 121) 127),Z4126⟩,⟨Z945,Z2046,Z3579,Z945⟩⟩,⟨⟨(R u65 Z70 65),Z1384,Z2367,Z3959⟩,⟨Z484,Z1580,(R u120 (R u114 Z2790 114) 120),Z4044⟩,⟨Z781,(R Z1844 u44 44),Z3204,Z4165⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2106 121),Z3716,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z160,(R u92 Z1437 92),(R (R Z2485 u111 111) u128 128),Z3981⟩,⟨Z522,Z1606,(R u127 Z2849 127),Z4067⟩,⟨Z810,(R u101 Z1894 101),Z3323,Z810⟩,⟨(R u85 Z1111 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3861,(R u85 Z1111 85)⟩⟩,⟨⟨Z287,(R u85 Z1493 85),(R (R Z2618 u49 49) u59 59),Z3999⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1737 u50 50),(R u121 Z2940 121),Z4098⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1960 37),Z3465,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u120 Z1217 120),Z2259,Z3916,(R u120 Z1217 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1339 u122 122),Z2339,Z3942⟩,⟨(R u65 Z446 65),Z1543,(R u120 (R u114 Z2684 114) 120),Z4028⟩,⟨Z724,Z1801,(R u121 Z3041 121),Z4131⟩,⟨Z983,(R u120 Z2051 120),Z3618,Z983⟩⟩,⟨⟨(R u65 Z116 65),(R u92 Z1423 92),Z2371,Z3964⟩,⟨Z498,(R u127 Z1586 127),(R u120 Z2794 120),Z4050⟩,⟨Z785,Z1854,(R (R Z3210 u122 122) u128 128),Z785⟩,⟨(R u85 Z1064 85),(R (R Z2139 u41 41) u44 44),Z3724,(R u85 Z1064 85)⟩⟩,⟨⟨Z177,(R u92 Z1441 92),(R u114 Z2579 114),Z3985⟩,⟨Z548,(R u92 Z1637 92),(R u120 Z2889 120),Z4072⟩,⟨Z816,Z1905,Z3339,Z816⟩,⟨(R u21 Z1140 21),(R Z2219 u111 111),Z3881,(R u21 Z1140 21)⟩⟩,⟨⟨(R Z294 u69 69),Z1513,Z2641,Z4006⟩,⟨(R u92 Z603 92),Z1753,(R (R u121 Z2945 121) u122 122),Z4105⟩,⟨Z883,(R u101 Z1987 101),Z3510,Z883⟩,⟨(R u120 Z1224 120),Z2263,Z3921,(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2348,Z3946⟩,⟨Z460,Z1547,(R u114 Z2688 114),Z4035⟩,⟨Z756,Z1814,(R u127 (R u121 Z3132 121) 127),Z4138⟩,⟨(R Z1011 u28 28),Z2055,Z3656,(R Z1011 u28 28)⟩⟩,⟨⟨(R u65 Z128 65),(R u92 Z1429 92),Z2375,Z3968⟩,⟨Z504,Z1591,(R u114 Z2798 114),Z4055⟩,⟨Z790,Z1867,(R (R u127 (R Z3261 u111 111) 127) u128 128),Z790⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2164 u122 122),Z3764,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z185,(R u21 Z1449 21),(R (R u114 Z2589 114) u122 122),Z3990⟩,⟨Z557,(R u92 Z1644 92),(R (R u120 Z2909 120) u128 128),Z4077⟩,⟨Z822,(R u101 Z1934 101),Z3395,Z822⟩,⟨(R u85 Z1166 85),Z2251,Z3900,(R u85 Z1166 85)⟩⟩,⟨⟨Z353,Z1527,Z2646,Z4012⟩,⟨Z648,(R u114 Z1757 114),(R u58 (R u57 Z2952 57) 58),Z4114⟩,⟨(R Z908 u50 50),Z2011,Z3521,(R Z908 u50 50)⟩,⟨Z1229,Z2267,Z3925,Z1229⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1282,Z2274,Z3931⟩,⟨Z403,Z1536,Z2667,Z4019⟩,⟨Z692,Z1773,(R u121 Z3028 121),Z4121⟩,⟨(R u114 Z929 114),Z2042,Z3574,(R u114 Z929 114)⟩⟩,⟨⟨(R u65 Z67 65),(R u92 Z1372 92),Z2362,Z3952⟩,⟨Z474,Z1565,(R u101 (R u85 Z2736 85) 101),Z4040⟩,⟨Z777,(R Z1839 u44 44),(R u121 Z3150 121),Z4157⟩,⟨(R u92 Z1029 92),(R u121 Z2096 121),Z3689,(R u92 Z1029 92)⟩⟩,⟨⟨Z155,(R u92 Z1434 92),(R Z2457 u44 44),Z3974⟩,⟨Z518,(R u127 Z1598 127),(R u127 (R u120 Z2840 120) 127),Z4063⟩,⟨Z805,(R u101 Z1889 101),(R u64 Z3280 64),Z805⟩,⟨(R u85 Z1107 85),Z2170,Z3823,(R u85 Z1107 85)⟩⟩,⟨⟨Z247,(R u85 Z1487 85),Z2613,Z3996⟩,⟨Z565,(R u101 (R u65 Z1703 65) 101),(R u121 Z2937 121),Z4086⟩,⟨Z830,(R u101 Z1941 101),Z3437,Z830⟩,⟨Z1193,Z2256,Z3909,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u92 Z1326 92),(R u101 Z2320 101),Z3938⟩,⟨(R u65 Z434 65),Z1540,(R u114 Z2677 114),Z4024⟩,⟨Z714,Z1798,(R u127 (R u121 Z3038 121) 127),Z4127⟩,⟨Z969,(R u120 Z2047 120),Z3606,Z969⟩⟩,⟨⟨(R u65 Z71 65),Z1393,Z2368,Z3961⟩,⟨Z489,Z1582,(R u120 (R u114 Z2791 114) 120),Z4045⟩,⟨Z782,Z1849,(R (R Z3205 u122 122) u128 128),Z782⟩,⟨(R u85 Z1060 85),(R u121 Z2109 121),Z3718,(R u85 Z1060 85)⟩⟩,⟨⟨Z161,(R u92 Z1438 92),(R (R Z2486 u111 111) u128 128),Z3982⟩,⟨Z531,(R u64 Z1615 64),(R u127 Z2850 127),Z4068⟩,⟨Z811,(R u101 Z1895 101),Z3327,Z811⟩,⟨(R u85 Z1112 85),(R (R Z2195 u44 44) u59 59),Z3866,(R u85 Z1112 85)⟩⟩,⟨⟨Z288,Z1496,(R Z2619 u59 59),Z4000⟩,⟨(R (R Z591 u28 28) u44 44),Z1749,(R u121 Z2941 121),Z4100⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1961 37),Z3489,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u120 Z1218 120),Z2260,Z3918,(R u120 Z1218 120)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1341,Z2341,Z3943⟩,⟨(R u65 Z450 65),Z1544,(R u120 (R u114 Z2685 114) 120),Z4031⟩,⟨Z744,Z1808,Z3052,Z4134⟩,⟨Z985,Z2052,Z3635,Z985⟩⟩,⟨⟨(R u65 Z117 65),(R u92 Z1424 92),Z2372,Z3965⟩,⟨Z500,Z1587,(R u120 Z2795 120),Z4052⟩,⟨Z787,Z1855,(R (R u127 (R Z3258 u111 111) 127) u128 128),Z787⟩,⟨(R u85 Z1065 85),Z2154,Z3756,(R u85 Z1065 85)⟩⟩,⟨⟨Z180,(R u92 Z1444 92),(R u114 Z2583 114),Z3986⟩,⟨Z551,(R u92 Z1638 92),(R (R u120 Z2906 120) u128 128),Z4073⟩,⟨Z817,(R u37 Z1906 37),Z3341,Z817⟩,⟨(R u85 Z1156 85),(R Z2221 u111 111),Z3887,(R u85 Z1156 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1516,Z2642,Z4007⟩,⟨Z621,(R u114 Z1754 114),(R u58 (R u57 Z2947 57) 58),Z4107⟩,⟨Z894,(R u101 Z1996 101),Z3512,Z894⟩,⟨(R u120 Z1226 120),Z2264,Z3922,(R u120 Z1226 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z1365 u25 25) u28 28) u59 59),Z2356,Z3948⟩,⟨Z470,Z1550,(R u114 Z2689 114),Z4036⟩,⟨(R Z772 u111 111),Z1815,(R u121 Z3137 121),Z4139⟩,⟨(R Z1013 u28 28),(R u120 Z2056 120),Z3658,(R Z1013 u28 28)⟩⟩,⟨⟨(R u65 Z129 65),(R u92 Z1430 92),Z2377,Z3969⟩,⟨Z505,(R u127 Z1592 127),Z2806,Z4056⟩,⟨Z793,Z1868,(R (R u127 (R Z3262 u111 111) 127) u128 128),Z793⟩,⟨(R u21 Z1077 21),(R Z2166 u122 122),Z3784,(R u21 Z1077 21)⟩⟩,⟨⟨Z187,(R u21 Z1461 21),(R (R u114 Z2591 114) u122 122),Z3992⟩,⟨Z558,(R Z1656 u128 128),(R (R u120 Z2910 120) u128 128),Z4080⟩,⟨Z823,(R u101 Z1936 101),Z3417,Z823⟩,⟨(R u85 Z1168 85),Z2252,Z3901,(R u85 Z1168 85)⟩⟩,⟨⟨Z378,Z1529,Z2647,Z4013⟩,⟨Z651,(R u114 Z1758 114),(R u58 (R u57 Z2953 57) 58),Z4115⟩,⟨(R u114 Z922 114),Z2016,Z3524,(R u114 Z922 114)⟩,⟨(R u121 Z1265 121),Z2268,Z3927,(R u121 Z1265 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1288,Z2275,Z3933⟩,⟨Z404,Z1537,(R u120 (R u114 Z2674 114) 120),Z4021⟩,⟨Z694,Z1785,(R u121 Z3029 121),Z4122⟩,⟨Z930,(R u120 Z2043 120),Z3577,Z930⟩⟩,⟨⟨(R u65 Z68 65),(R u92 Z1373 92),Z2365,Z3954⟩,⟨Z475,Z1570,(R u101 (R u85 Z2742 85) 101),Z4041⟩,⟨Z778,(R Z1842 u44 44),Z3158,Z4158⟩,⟨Z1038,(R u121 Z2100 121),Z3708,Z1038⟩⟩,⟨⟨Z158,(R u92 Z1435 92),(R (R Z2482 u111 111) u128 128),Z3978⟩,⟨Z519,(R u127 Z1599 127),(R u127 (R u120 Z2841 120) 127),Z4065⟩,⟨Z806,(R u101 Z1890 101),(R u64 Z3283 64),Z806⟩,⟨(R u85 Z1108 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3830,(R u85 Z1108 85)⟩⟩,⟨⟨(R Z270 u5 5),(R u85 Z1488 85),(R (R Z2615 u49 49) u59 59),Z3997⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 (R u65 Z1704 65) 101),(R u121 Z2938 121),Z4090⟩,⟨(R u21 (R u1 Z836 1) 21),Z1957,Z3439,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1199,Z2257,Z3911,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u92 Z1328 92),(R Z2325 u111 111),Z3940⟩,⟨(R u65 Z440 65),Z1541,(R u120 Z2678 120),Z4025⟩,⟨Z720,Z1799,(R u121 Z3039 121),Z4128⟩,⟨Z980,Z2048,Z3614,Z980⟩⟩,⟨⟨Z88,(R u92 Z1421 92),Z2369,Z3962⟩,⟨Z492,(R u127 Z1583 127),(R u120 (R u114 Z2792 114) 120),Z4047⟩,⟨Z783,Z1851,(R (R Z3206 u122 122) u128 128),Z783⟩,⟨(R u85 Z1061 85),Z2112,Z3721,(R u85 Z1061 85)⟩⟩,⟨⟨Z174,(R u92 Z1439 92),(R Z2487 u128 128),Z3983⟩,⟨Z542,(R Z1627 u28 28),(R u127 Z2852 127),Z4069⟩,⟨Z812,(R u101 Z1898 101),Z3328,Z812⟩,⟨Z1128,(R Z2217 u111 111),Z3868,Z1128⟩⟩,⟨⟨Z289,Z1500,Z2630,Z4003⟩,⟨Z592,(R u114 Z1750 114),(R u121 Z2942 121),Z4103⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1971 37),Z3491,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u120 Z1221 120),Z2261,Z3919,(R u120 Z1221 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1358,Z2342,Z3944⟩,⟨Z455,Z1545,(R u120 (R u114 Z2686 114) 120),Z4032⟩,⟨Z747,Z1811,(R u92 Z3098 92),Z4135⟩,⟨Z988,(R u120 Z2053 120),Z3641,Z988⟩⟩,⟨⟨(R u65 Z118 65),(R u92 Z1426 92),Z2373,Z3966⟩,⟨Z501,(R u127 Z1588 127),(R u114 Z2796 114),Z4053⟩,⟨Z788,Z1865,(R (R u127 Z3259 127) u128 128),Z788⟩,⟨(R u85 Z1066 85),Z2156,Z3758,(R u85 Z1066 85)⟩⟩,⟨⟨Z182,(R u92 Z1445 92),(R u114 Z2586 114),Z3987⟩,⟨Z554,Z1640,(R (R u120 Z2907 120) u128 128),Z4074⟩,⟨Z819,(R u101 Z1932 101),Z3372,Z819⟩,⟨(R u85 Z1157 85),(R Z2222 u111 111),Z3888,(R u85 Z1157 85)⟩⟩,⟨⟨(R Z323 u5 5),Z1517,Z2644,Z4008⟩,⟨Z622,(R u114 Z1755 114),(R u58 (R u57 Z2949 57) 58),Z4111⟩,⟨Z897,(R u101 Z1997 101),Z3514,Z897⟩,⟨(R u120 Z1227 120),Z2265,Z3923,(R u120 Z1227 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1366 u28 28) u59 59),Z2358,Z3949⟩,⟨Z471,Z1551,(R u120 Z2690 120),Z4037⟩,⟨(R Z774 u111 111),Z1817,(R u121 Z3138 121),Z4151⟩,⟨(R Z1014 u28 28),(R u120 Z2057 120),Z3660,(R Z1014 u28 28)⟩⟩,⟨⟨(R u65 Z130 65),(R u92 Z1431 92),Z2379,Z3970⟩,⟨Z506,(R u127 Z1595 127),(R u127 (R u120 Z2837 120) 127),Z4058⟩,⟨Z794,Z1869,(R u127 (R Z3263 u111 111) 127),Z794⟩,⟨(R u85 Z1103 85),(R Z2167 u122 122),Z3789,(R u85 Z1103 85)⟩⟩,⟨⟨Z188,(R u85 Z1475 85),(R (R u114 Z2592 114) u122 122),Z3993⟩,⟨Z559,(R u37 (R u1 Z1666 1) 37),(R (R u120 Z2911 120) u128 128),Z4081⟩,⟨Z824,(R u101 Z1937 101),Z3432,Z824⟩,⟨(R u85 Z1170 85),Z2253,Z3903,(R u85 Z1170 85)⟩⟩,⟨⟨Z396,Z1530,Z2655,Z4014⟩,⟨Z660,Z1760,(R u58 (R u57 Z2956 57) 58),Z4117⟩,⟨(R u114 Z924 114),Z2022,Z3564,(R u114 Z924 114)⟩,⟨(R u121 Z1268 121),Z2269,Z3928,(R u121 Z1268 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
