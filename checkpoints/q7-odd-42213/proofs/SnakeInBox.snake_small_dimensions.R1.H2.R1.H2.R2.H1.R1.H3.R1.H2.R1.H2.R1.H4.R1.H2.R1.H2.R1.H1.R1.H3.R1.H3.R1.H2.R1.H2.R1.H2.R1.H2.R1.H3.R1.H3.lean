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
private def s2612836 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12953395353) (lf 1925347) (lf 14228676692)) (node (lf 117108257235077) (lf 14295834821) (lf 2007253) (lf 117108257235077)) (node (lf 106113677910169) (lf 15101206673) (lf 3522857) (lf 106113677910169)) (node (lf 15906250925) (lf 123709890863261) (lf 105563585773596) (lf 15906250925))) (node (node (lf 11074183301) (lf 106115557187765) (lf 1958095) (lf 126458065109076)) (node (lf 118209782145171) (lf 127008023109831) (lf 2023607) (lf 118209782145171)) (node (lf 1368227) (lf 9003002017000365523092) (lf 3375425) (lf 1368227)) (node (lf 11879686313) (lf 123709823778976) (lf 1597475) (lf 11879686313))) (node (node (lf 110511187370119) (lf 35738356211759) (lf 129757943038128) (lf 16644923512)) (node (lf 120407194837147) (lf 1695949) (lf 139104127525053) (lf 120407194837147)) (node (lf 56627600613383) (lf 8120885321) (lf 3539303) (lf 56627600613383)) (node (lf 11363716799950764785684) (lf 108203214782563297027211302) (lf 16912449571) (lf 11363716799950764785684))) (node (node (lf 12013707411) (lf 12953575585) (lf 1859795) (lf 12013707411)) (node (lf 7010483411371519295630) (lf 8707854109071898083468) (lf 3187075) (lf 7010483411371519295630)) (node (lf 11342749833) (lf 1126020867820241050) (lf 138548129792016) (lf 11342749833)) (node (lf 9076653868811560468630) (lf 16712016103) (lf 136351522422836) (lf 9076653868811560468630)))) (node (node (node (lf 1204359) (lf 1116998272919437480) (lf 1941709) (lf 16643981379)) (node (lf 117110136283269) (lf 13758931077) (lf 8121147495) (lf 117110136283269)) (node (lf 123705863938201) (lf 14430150867) (lf 3309867) (lf 123705863938201)) (node (lf 15906349229) (lf 139103053717661) (lf 123155772080156) (lf 15906349229))) (node (node (lf 13355786375) (lf 139100906021021) (lf 16040911023) (lf 123159664394326)) (node (lf 6715326495144419672198) (lf 8486466154191170060422) (lf 2039929) (lf 6715326495144419672198)) (node (lf 29139809902597) (lf 118211594469526) (lf 3547567) (lf 29139809902597)) (node (lf 11879653521) (lf 15906414757) (lf 14227767331) (lf 11879653521))) (node (node (lf 110512261111941) (lf 12953575599) (lf 111830139851395718072385586) (lf 110512261111941)) (node (lf 837756402579759250) (lf 1794255) (lf 1139548160517701820) (lf 837756402579759250)) (node (lf 127005875364007) (lf 8120967253) (lf 3252619) (lf 127005875364007)) (node (lf 12685058213) (lf 9076870068535266394278) (lf 109962437656616) (lf 12685058213))) (node (node (lf 1220629) (lf 12953460897) (lf 8121131093) (lf 1220629)) (node (lf 18144022470681) (lf 16040714439) (lf 3514795) (lf 18144022470681)) (node (lf 1417379) (lf 68725987057693) (lf 98966247473176) (lf 1417379)) (node (lf 12953510057) (lf 2040041) (lf 123157516910646) (lf 12953510057)))) (node (node (node (lf 1597587) (lf 94905178124558541550665754) (lf 15906480301) (lf 117661166649416)) (node (lf 30238650343447) (lf 56630687899719) (lf 7986798647) (lf 30238650343447)) (node (lf 123708011454609) (lf 14430134419) (lf 3424565) (lf 123708011454609)) (node (lf 12819226791) (lf 9298167940976811278492) (lf 136350046027806) (lf 12819226791))) (node (node (lf 13355901063) (lf 139101174472877) (lf 16040927441) (lf 138552827412566)) (node (lf 10805780631) (lf 114912455614661) (lf 16980599003) (lf 10805780631)) (node (lf 11342749829) (lf 1108003719927611542) (lf 3293515) (lf 11342749829)) (node (lf 3959857203) (lf 1099005867595432100) (lf 15033172003) (lf 3959857203))) (node (node (lf 15944059559941) (lf 12819292335) (lf 2007251) (lf 15944059559941)) (node (lf 85837127663781805736280084) (lf 1053962173398220994) (lf 16779231422) (lf 85837127663781805736280084)) (node (lf 8486322024707295297670) (lf 8120868889) (lf 3391869) (lf 8486322024707295297670)) (node (lf 11437260579116744491030) (lf 9076870067985174806694) (lf 136350717116456) (lf 11437260579116744491030))) (node (node (lf 46732801155093) (lf 1630403) (lf 7852433461) (lf 46732801155093)) (node (lf 35736342749201) (lf 14027448521) (lf 3490073) (lf 35736342749201)) (node (lf 1532079) (lf 123709890977949) (lf 116558433779736) (lf 1532079)) (node (lf 16711606441) (lf 16712016041) (lf 109964048269376) (lf 16711606441)))) (node (node (node (lf 11074084997) (lf 35738221977629) (lf 1957999) (lf 136352864600136)) (node (lf 118208171548823) (lf 113812943986823) (lf 16712130775) (lf 118208171548823)) (node (lf 319523) (lf 1098999269653364932) (lf 3408183) (lf 319523)) (node (lf 35737416572945) (lf 15101296848) (lf 12080930868) (lf 35737416572945))) (node (node (lf 22541666230281) (lf 139100905971869) (lf 130857723297968) (lf 138553498501216)) (node (lf 720660063086346376) (lf 1044945627757707400) (lf 16846119099) (lf 720660063086346376)) (node (lf 6641602578041397330052) (lf 5839167513) (lf 3514795) (lf 6641602578041397330052)) (node (lf 12550824083) (lf 61029808136231) (lf 1925155) (lf 12550824083))) (node (node (lf 17043571204103) (lf 1581121) (lf 2023603) (lf 17043571204103)) (node (lf 8117414157133615939732) (lf 15906513101) (lf 8389599329) (lf 8117414157133615939732)) (node (lf 10920940892388331929608) (lf 8120770585) (lf 9663963152) (lf 10920940892388331929608)) (node (lf 11437512784544503480342) (lf 66527500509225) (lf 109963242962996) (lf 11437512784544503480342))) (node (node (lf 117108525670547) (lf 11953832472922519257092) (lf 16712114357) (lf 117108525670547)) (node (lf 53330676293661) (lf 14027432137) (lf 3375401) (lf 53330676293661)) (node (lf 3288703013) (lf 123709890928845) (lf 15771828248) (lf 3288703013)) (node (lf 16711688373) (lf 136904835670185) (lf 15772155968) (lf 16711688373))))) (node (node (node (node (lf 1106053) (lf 16711688361) (lf 2056427) (lf 14362894422)) (node (lf 117110136316053) (lf 117111478853765) (lf 2007221) (lf 117110136316053)) (node (lf 123705863954585) (lf 8265082710607389065360) (lf 3162411) (lf 123705863954585)) (node (lf 12684992677) (lf 139103322218653) (lf 109961632350236) (lf 12684992677))) (node (node (lf 13221666949) (lf 139101174472891) (lf 1958063) (lf 15772319828)) (node (lf 118208171532423) (lf 127008023044231) (lf 16577781975) (lf 118208171532423)) (node (lf 1466531) (lf 1098999269653250196) (lf 3408193) (lf 1466531)) (node (lf 12953460909) (lf 1859683) (lf 1597603) (lf 12953460909))) (node (node (lf 110512261111943) (lf 35738356211743) (lf 958515) (lf 16913358972)) (node (lf 102814874558611) (lf 1679555) (lf 1139548161054703836) (lf 102814874558611)) (node (lf 56628540203047) (lf 5839069209) (lf 3178861) (lf 56628540203047)) (node (lf 11363716796102272647188) (lf 128108608413863) (lf 16912769148) (lf 11363716796102272647188))) (node (node (lf 14161191059) (lf 106115691323553) (lf 1859763) (lf 14161191059)) (node (lf 720663361889681550) (lf 1695823) (lf 3227907) (lf 720663361889681550)) (node (lf 8560081976655523119240) (lf 1810525) (lf 10200834072) (lf 8560081976655523119240)) (node (lf 12953510069) (lf 15638257865) (lf 138550545711156) (lf 12953510069)))) (node (node (node (lf 1335431) (lf 1116992775226982552) (lf 1941677) (lf 16644595832)) (node (lf 6641530511650192507012) (lf 14295801989) (lf 8121147479) (lf 6641530511650192507012)) (node (lf 123708011454621) (lf 14698586323) (lf 3211569) (lf 123708011454621)) (node (lf 8707709976289488437388) (lf 139103053652125) (lf 136349911810076) (lf 8707709976289488437388))) (node (node (lf 11208351879) (lf 106115557138605) (lf 16040714415) (lf 126458199326806)) (node (lf 1253401) (lf 8486466157489704943750) (lf 136905708437736) (lf 1253401)) (node (lf 10773096719422698307588) (lf 135254360342678) (lf 3178821) (lf 10773096719422698307588)) (node (lf 12953460881) (lf 1099008067021586628) (lf 14228414548) (lf 12953460881))) (node (node (lf 110511187435657) (lf 12953575583) (lf 2023669) (lf 110511187435657)) (node (lf 981886983818403986) (lf 1925327) (lf 1139544861982818492) (lf 981886983818403986)) (node (lf 6715398561535624495238) (lf 6510256153) (lf 3449251) (lf 6715398561535624495238)) (node (lf 12148056213) (lf 8781695141208057757862) (lf 116559507521576) (lf 12148056213))) (node (node (lf 29139004465171) (lf 869299194305052832) (lf 8121131061) (lf 29139004465171)) (node (lf 18144022470673) (lf 13893165199) (lf 3547567) (lf 18144022470673)) (node (lf 1532077) (lf 68725718556701) (lf 105563317338136) (lf 1532077)) (node (lf 12953510041) (lf 1908937) (lf 136351656640566) (lf 12953510041)))) (node (node (node (lf 873787397950718084) (lf 12819341499) (lf 16980484301) (lf 123158724870216)) (node (lf 47832447000599) (lf 47833655336967) (lf 7986667575) (lf 47832447000599)) (node (lf 7084274890716363292816) (lf 14698569875) (lf 3473717) (lf 7084274890716363292816)) (node (lf 11745419407) (lf 9298154428528259072156) (lf 11274616867) (lf 11745419407))) (node (node (lf 13356032135) (lf 139101174472861) (lf 16040730801) (lf 126458870415456)) (node (lf 10805780629) (lf 114912455614601) (lf 16980598971) (lf 10805780629)) (node (lf 12148121765) (lf 6510272597) (lf 3391829) (lf 12148121765)) (node (lf 3557187603) (lf 1099008066618687652) (lf 15033720928) (lf 3557187603))) (node (node (lf 95118293082253) (lf 12819292319) (lf 2056439) (lf 95118293082253)) (node (lf 85837127663781805736230924) (lf 5167947789) (lf 16779165886) (lf 85837127663781805736230924)) (node (lf 1384489) (lf 8120967241) (lf 3416479) (lf 1384489)) (node (lf 11437512784544503578662) (lf 1908841) (lf 138549740404776) (lf 11437512784544503578662))) (node (node (lf 46732801187861) (lf 1728707) (lf 16980582645) (lf 46732801187861)) (node (lf 53330676293663) (lf 15101206735) (lf 3391773) (lf 53330676293663)) (node (lf 1532067) (lf 139103053766869) (lf 117657945423896) (lf 1532067)) (node (lf 16711606425) (lf 15638012073) (lf 116561118134336) (lf 16711606425)))) (node (node (node (lf 13221568645) (lf 68723839311925) (lf 1958119) (lf 138551887888456)) (node (lf 118207768879239) (lf 127008023060679) (lf 16712130743) (lf 118207768879239)) (node (lf 417827) (lf 990909030104334484) (lf 3473719) (lf 417827)) (node (lf 11215841098488869093392) (lf 15101296800) (lf 12214255651) (lf 11215841098488869093392))) (node (node (lf 40134926016521) (lf 139100905906333) (lf 1071986469257216176) (lf 136354877866086)) (node (lf 17044376608787) (lf 1044949476249747592) (lf 2072701) (lf 17044376608787)) (node (lf 1368103) (lf 6510272585) (lf 3359079) (lf 1368103)) (node (lf 1482805) (lf 108203214782563847118798886) (lf 1925283) (lf 1482805))) (node (node (lf 97317584773257) (lf 11806208975238779502624) (lf 2056419) (lf 97317584773257)) (node (lf 8117414157133615890572) (lf 14832738501) (lf 8389599297) (lf 8117414157133615890572)) (node (lf 10920940892388331913224) (lf 14832853203) (lf 116557896908816) (lf 10920940892388331913224)) (node (lf 12819292327) (lf 1908967) (lf 116560312827956) (lf 12819292327))) (node (node (lf 117110136283283) (lf 117111747322053) (lf 2072821) (lf 117110136283283)) (node (lf 53330676293649) (lf 15101206733) (lf 3408169) (lf 53330676293649)) (node (lf 3288702989) (lf 139103322218709) (lf 136349643374616) (lf 3288702989)) (node (lf 12148088985) (lf 893035) (lf 136352327729216) (lf 12148088985))))) (node (node (node (node (lf 1335429) (lf 16711688345) (lf 1639370194860736556) (lf 15033983072)) (node (lf 117108525670533) (lf 13490495621) (lf 16443416757) (lf 117108525670533)) (node (lf 123708011454623) (lf 1728595) (lf 3195179) (lf 123708011454623)) (node (lf 11611185293) (lf 139103053717709) (lf 116558702215196) (lf 11611185293))) (node (node (lf 13221798021) (lf 103916399665309) (lf 16040714415) (lf 136353669906516)) (node (lf 118209782210711) (lf 7896134315035445444742) (lf 16577781943) (lf 118209782210711)) (node (lf 1859747) (lf 1761367) (lf 3440961) (lf 1859747)) (node (lf 11879686289) (lf 1892579) (lf 13422362659) (lf 11879686289))) (node (node (lf 92919001325701) (lf 12953575611) (lf 974899) (lf 138555109113976)) (node (lf 120407060603027) (lf 1925325) (lf 1139548161054703804) (lf 120407060603027)) (node (lf 56628540137479) (lf 8120885273) (lf 3482023) (lf 56628540137479)) (node (lf 93091568025196665124454420) (lf 131407143297191) (lf 105564391079976) (lf 93091568025196665124454420))) (node (node (lf 10403111059) (lf 12953559217) (lf 1728691) (lf 10403111059)) (node (lf 855771900802154638) (lf 14027448519) (lf 3252619) (lf 855771900802154638)) (node (lf 10994736881380318609442) (lf 68725987057749) (lf 10939990040) (lf 10994736881380318609442)) (node (lf 12282405017) (lf 15638257833) (lf 109963377180726) (lf 12282405017)))) (node (node (node (lf 1597575) (lf 1116998272919339160) (lf 16980484301) (lf 16913031292)) (node (lf 7822230218758660702340) (lf 7822338331541218279556) (lf 8121147447) (lf 7822230218758660702340)) (node (lf 123705863905425) (lf 14295916691) (lf 3375413) (lf 123705863905425)) (node (lf 11879702695) (lf 9298167940976811344076) (lf 10603487262) (lf 11879702695))) (node (node (lf 13355835527) (lf 139101174472885) (lf 16040960233) (lf 15772336214)) (node (lf 10330320810210796666888) (lf 1646665) (lf 2056315) (lf 10330320810210796666888)) (node (lf 11611218085) (lf 1108003719927611542) (lf 3424585) (lf 11611218085)) (node (lf 7084346957107568115856) (lf 1099008067021586596) (lf 14362001443) (lf 7084346957107568115856))) (node (node (lf 110512261243017) (lf 12819325111) (lf 2056437) (lf 110512261243017)) (node (lf 981886983952621714) (lf 1794243) (lf 16779231470) (lf 981886983952621714)) (node (lf 8486285992611741450374) (lf 8120868937) (lf 3187075) (lf 8486285992611741450374)) (node (lf 9002857884217955877012) (lf 9076843046387410583718) (lf 117659019165736) (lf 9002857884217955877012))) (node (node (lf 29139004497941) (lf 565315) (lf 8389566549) (lf 29139004497941)) (node (lf 35736342749213) (lf 44535388905489) (lf 3383707) (lf 35736342749213)) (node (lf 1925293) (lf 123709890978005) (lf 13087473688) (lf 1925293)) (node (lf 16711688375) (lf 1908905) (lf 138550679928886) (lf 16711688375)))) (node (node (node (lf 2483200005) (lf 12819325083) (lf 16980484269) (lf 126457259802696)) (node (lf 47832447049751) (lf 118211393167559) (lf 2040055) (lf 47832447049751)) (node (lf 1335331) (lf 1744981) (lf 3506485) (lf 1335331)) (node (lf 16040583343) (lf 1843297) (lf 11275624488) (lf 16040583343))) (node (node (lf 1122313) (lf 103915996946589) (lf 15638077617) (lf 15772418144)) (node (lf 10268876937) (lf 1044949476249747652) (lf 2056411) (lf 10268876937)) (node (lf 11611185285) (lf 5839167561) (lf 3539285) (lf 11611185285)) (node (lf 12550840499) (lf 1099008067021340836) (lf 15435874339) (lf 12550840499))) (node (node (lf 95118293049477) (lf 12819226783) (lf 2023651) (lf 95118293049477)) (node (lf 88521223397525) (lf 14027432133) (lf 16510730430) (lf 88521223397525)) (node (lf 10920940892388331929636) (lf 6510157849) (lf 3383707) (lf 10920940892388331929636)) (node (lf 11437512784544503578646) (lf 66527500754985) (lf 105565196386356) (lf 11437512784544503578646))) (node (node (lf 86321931657363) (lf 1859779) (lf 2040053) (lf 86321931657363)) (node (lf 35736342732825) (lf 14027448465) (lf 3490077) (lf 35736342732825)) (node (lf 1053944579064430754) (lf 121510733455517) (lf 123155503644696) (lf 1053944579064430754)) (node (lf 12953493673) (lf 16712016073) (lf 117660629778496) (lf 12953493673)))) (node (node (node (lf 11074117765) (lf 68723839311901) (lf 16040911055) (lf 117661971955796)) (node (lf 118209782161559) (lf 118210990497927) (lf 2023655) (lf 118209782161559)) (node (lf 811043) (lf 1098999269653364884) (lf 3522871) (lf 811043)) (node (lf 11879702697) (lf 123709823778976) (lf 12885426211) (lf 11879702697))) (node (node (lf 40134926082057) (lf 7084401006900703232156) (lf 130857723101360) (lf 138553901154406)) (node (lf 32437673631771) (lf 1044949476249731208) (lf 8389615677) (lf 32437673631771)) (node (lf 56628003282983) (lf 8120967255) (lf 3408231) (lf 56628003282983)) (node (lf 11363464594523139899412) (lf 108203214755541699262988326) (lf 16643981347) (lf 11363464594523139899412))) (node (node (lf 10134659219) (lf 12953575613) (lf 2056403) (lf 10134659219)) (node (lf 34636696870935) (lf 15906480325) (lf 8389402689) (lf 34636696870935)) (node (lf 11879653543) (lf 16846135515) (lf 123154966773776) (lf 11879653543)) (node (lf 12819292311) (lf 15638257865) (lf 117659824472116) (lf 12819292311))) (node (node (lf 86321931657349) (lf 13758963909) (lf 16980549845) (lf 86321931657349)) (node (lf 106113677910173) (lf 15101206729) (lf 3424553) (lf 106113677910173)) (node (lf 11879686309) (lf 123709890928797) (lf 138548666662936) (lf 11879686309)) (node (lf 16711590057) (lf 1941739) (lf 138551351017536) (lf 16711590057))))) (node (node (node (node (lf 1597573) (lf 16711491737) (lf 2072813) (lf 15436636262)) (node (lf 117110136348821) (lf 14295867589) (lf 2023543) (lf 117110136348821)) (node (lf 106113677893785) (lf 5839167571) (lf 3244331) (lf 106113677893785)) (node (lf 15906218149) (lf 121510330736797) (lf 117658213859356) (lf 15906218149))) (node (node (lf 79187223900077411688054791) (lf 139100906021045) (lf 16040911055) (lf 138552693194836)) (node (lf 118209782145159) (lf 8486430125394151096454) (lf 16577650871) (lf 118209782145159)) (node (lf 1351717) (lf 135254360342726) (lf 3522881) (lf 1351717)) (node (lf 12953460905) (lf 15906709701) (lf 13423108168) (lf 12953460905))) (node (node (lf 110511187370117) (lf 12953575607) (lf 811059) (lf 110511187370117)) (node (lf 120409073885339) (lf 1695939) (lf 1139548161054572732) (lf 120409073885339)) (node (lf 127005338443943) (lf 6510256201) (lf 3391859) (lf 127005338443943)) (node (lf 11363716799950764670996) (lf 9076870068535266394310) (lf 13087604776) (lf 11363716799950764670996))) (node (node (lf 7748434236364146507923) (lf 12953559201) (lf 9224480056518695862450) (lf 7748434236364146507923)) (node (lf 1318945) (lf 16040730831) (lf 3293443) (lf 1318945)) (node (lf 1433773) (lf 53332555767837) (lf 92369177608216) (lf 1433773)) (node (lf 16711606453) (lf 128108608430249) (lf 116560447045686) (lf 16711606453)))) (node (node (node (lf 1335443) (lf 1116998272785121432) (lf 16980484269) (lf 116561655005256)) (node (lf 1237015) (lf 1630279) (lf 7986798679) (lf 1237015)) (node (lf 123708011454617) (lf 14698602707) (lf 3391797) (lf 123708011454617)) (node (lf 12819243183) (lf 8265136760400524181660) (lf 123155906297886) (lf 12819243183))) (node (node (lf 11208417415) (lf 106115557073053) (lf 16040960209) (lf 136353804124246)) (node (lf 88520954929301) (lf 99135754491495030974873608) (lf 2072827) (lf 88520954929301)) (node (lf 12148088997) (lf 135254360244374) (lf 3162443) (lf 12148088997)) (node (lf 3691421747) (lf 1062977070576468132) (lf 14362632278) (lf 3691421747))) (node (node (lf 6198790635083801870468) (lf 12819325087) (lf 2007267) (lf 6198790635083801870468)) (node (lf 1286173) (lf 1925339) (lf 137455464202430) (lf 1286173)) (node (lf 8486322021408760414342) (lf 5704851481) (lf 3219847) (lf 8486322021408760414342)) (node (lf 1499191) (lf 9076870068535266164902) (lf 123156577386536) (lf 1499191))) (node (node (lf 46731190542357) (lf 1614019) (lf 8389566517) (lf 46731190542357)) (node (lf 53328528793629) (lf 123709085573321) (lf 3457287) (lf 53328528793629)) (node (lf 1433763) (lf 139103322218715) (lf 109961363914776) (lf 1433763)) (node (lf 12282306713) (lf 16712016073) (lf 13087801408) (lf 12282306713)))) (node (node (node (lf 10000343173) (lf 1548349) (lf 15906480301) (lf 15772221512)) (node (lf 118207768879251) (lf 127007486189767) (lf 16712130791) (lf 118207768879251)) (node (lf 303139) (lf 102762974726246480931749908) (lf 3359031) (lf 303139)) (node (lf 1450033) (lf 123709890896033) (lf 12080021539) (lf 1450033))) (node (node (lf 40133315338247) (lf 139100905971885) (lf 130857723298000) (lf 136354475212896)) (node (lf 10805780617) (lf 8560226109437932765320) (lf 2056379) (lf 10805780617)) (node (lf 12148056197) (lf 8120885333) (lf 3318163) (lf 12148056197)) (node (lf 12148170899) (lf 1892455) (lf 15436374118) (lf 12148170899))) (node (node (lf 918828891648401540) (lf 7084410014100092207262) (lf 2023635) (lf 918828891648401540)) (node (lf 6936696433977169445004) (lf 14832771277) (lf 137455464202430) (lf 6936696433977169445004)) (node (lf 10920940888539839889416) (lf 8120967193) (lf 86871082516496) (lf 10920940888539839889416)) (node (lf 11437512780695877238806) (lf 57731273269289) (lf 13087703092) (lf 11437512780695877238806))) (node (node (lf 117108257235091) (lf 1613893) (lf 16712114389) (lf 117108257235091)) (node (lf 35736342732817) (lf 123709085556937) (lf 3309861) (lf 35736342732817)) (node (lf 1417261) (lf 139103053766813) (lf 126454038577176) (lf 1417261)) (node (lf 12953493657) (lf 15638012073) (lf 123158187999296) (lf 12953493657)))) (node (node (node (lf 13221601413) (lf 68723570810909) (lf 16040911023) (lf 123159530176596)) (node (lf 118208171532435) (lf 127007083520135) (lf 2023639) (lf 118208171532435)) (node (lf 1351843) (lf 1098995421161226388) (lf 3391803) (lf 1351843)) (node (lf 12953460911) (lf 15101198496) (lf 12886237248) (lf 12953460911))) (node (node (lf 92919001325703) (lf 1564735) (lf 130857454665904) (lf 16643981419)) (node (lf 50029859676187) (lf 12175328519692063703106) (lf 114852565098911132447113276) (lf 50029859676187)) (node (lf 56628540153895) (lf 6510272537) (lf 3457383) (lf 56628540153895)) (node (lf 11363716799950764785700) (lf 108203214782563847118569510) (lf 16644333688) (lf 11363716799950764785700))) (node (node (lf 10403094675) (lf 12953575601) (lf 2056371) (lf 10403094675)) (node (lf 105014166282391) (lf 13758931085) (lf 8120967233) (lf 105014166282391)) (node (lf 97318121808009) (lf 14832853147) (lf 136349106503696) (lf 97318121808009)) (node (lf 105015642742935) (lf 15638257833) (lf 123157382692916) (lf 105015642742935))) (node (node (lf 117108525703317) (lf 112713432342661) (lf 16980549813) (lf 117108525703317)) (node (lf 123705863954589) (lf 14027399313) (lf 3457321) (lf 123705863954589)) (node (lf 12685025453) (lf 139103322218701) (lf 10469269532) (lf 12685025453)) (node (lf 16711590041) (lf 1958123) (lf 13423370312) (lf 16711590041))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x191e30e833d0c3d 0x191c1a483370c51 0x91412481748c8f 0x15e16f8056848b) (w 0x1326265844d0991 0x145a265c49f064d 0x154c2a846498aaa 0xebc22783b48aa3)) (q (w 0x134c2508256875f 0x117426643b5899a 0x101c261444f88ae 0x193623e84b10c97) (w 0x17e06a805f0191 0x32619184510635 0x25406ac1af03a9 0x11f425784c28637))) (q (q (w 0x193e24f832a8647 0x115c19746518132 0x194e14a83298652 0x19560448283063d) (w 0x195e2fd82070b89 0x130a32cc4070c4d 0x154c279465b88a6 0x197625784c689e7)) (q (w 0x148a32fc0830639 0x81432b46618aa6 0x198c10085d08cc7 0xbf41cc46578cae) (w 0x38612580e08cc7 0x1996116847f0cb9 0x12aa333c4730955 0x152c288466988ee)))) (q (q (q (w 0x19ae184864e8a23 0x74c336c6490a19 0x19c620d84ce8cdf 0x14ca339c3d30775) (w 0xfbc2bd45338aa6 0x101c1d546758ade 0x19e61f983aa8cef 0x143a33dc29b0799)) (q (w 0x6f4330c25b0cc2 0x19f614d832c837b 0x159c2b582030af5 0x404070467f8cae) (w 0x40613d831881c3 0xcba340c4af0989 0x197a197c49f053a 0x1924290465f890a))) (q (q (w 0x149428881c68d07 0x6f60de825b0886 0x71e2d586230489 0x70a13dc27b0191) (w 0x101c2644443835e 0x13a627484f48a23 0xafc28485370a61 0xa7400944f582ca)) (q (w 0x14c623e84c68a13 0xc72337c66f0885 0x123433746858612 0x11fc263466f835e) (w 0x11f418e46878472 0xb5415d46898712 0x154c287468b8572 0x16fc30580128d1b))))) (q (q (q (q (w 0xe2c20684c88c17 0x93612681748d1f 0x1752333c4950ccd 0x1422348c5df021e) (w 0x43c2fa450984e2 0x41c2fb46938c52 0xdec1cd46958212 0x14ea34cc1030d2f)) (q (w 0x101c21b453b8aaa 0x1a6e1bf83988aab 0x18da34ec103073d 0x1a1a34fc5cf040e) (w 0x3141b046878706 0x113426840c58626 0x9ee1c3827a8627 0xc7a350c281063d))) (q (q (w 0x7fc2ed46a38516 0x154c27d46a58ae2 0x152c292450f8a1e 0xa041d846a789fa) (w 0x12e625c84668d53 0x552355c4770d41 0x152c29646ad824e 0x1abe25784cc8a5b)) (q (w 0x4283854909c5 0x1ac611b81748a93 0x1ac227ec54b09f9 0x6bc0df454b844e) (w 0x3041bb83608d63 0x1ace0d781d28183 0x1ad6114823b02e9 0x14bc270852b04f1)))) (q (q (q (w 0x12c42334279857e 0x138623a84aa857f 0x10e4172841105a1 0x574295c271087e) (w 0x12dc0c8814b02ea 0x133426a8403096a 0xf0c0198121092e 0x76c26a415d878a)) (q (w 0x10fc0c0843683b7 0x125c0ed815c8787 0x124c18d415d878a 0xc6e25b817483b7) (w 0x21e2c2e5087d 0xeaa271c4e509c6 0xc3c25c44e588ea 0x140627585008973))) (q (q (w 0x592275c4eb0a39 0x141c0b2451d8a92 0x88611081748a0f 0x89611a822502e9) (w 0x70a11ac4070759 0xeb2297c47100e2 0x151427f4549882a 0xc6e201831a89ff)) (q (w 0x14be08b811b0a5d 0x1ade249824303b1 0x74235cc4af099d 0x75a0e8c1d9088a) (w 0xa2c1d841d9835e 0x13b428b81d6888b 0x145e14580c889db 0xc6235dc2810579)))))) (q (q (q (q (q (w 0x90c35946bd8502 0x1b06184832a8d7f 0x702110c22b0441 0x113426646c38cda) (w 0x10fc16c84388d8b 0x1b2617e843c8d8f 0x13d605e80bf09e9 0x182a365c30f064d)) (q (w 0x91c26846cd8142 0x1792368c4a70d9f 0xbf415e45e587de 0x1b561d283c88da7) (w 0x1b5e1bf82f70741 0xe7a29fc5450a7d 0xdc41cd46d985e6 0xbf41f5843e8db7))) (q (q (w 0x77c017814a8dbb 0x101c26241df8322 0x1b86041831e8dbf 0x1b82371c4a307a1) (w 0xf22372c4850612 0x128c1e646e7893a 0xeca374c3a507b6 0x94412646eb8302)) (q (w 0x1bb620383b2849b 0x133a293c5290a4d 0xd0c30c45298636 0x1bc61bd831c8ddf) (w 0x1bce118822302e9 0xf1a37ac47b0989 0x67c37946f7874a 0x1344211831a8df3)))) (q (q (q (w 0x116c1d946fb89aa 0x5d412784d08dfb 0x114c26a46ff8636 0x7c02b44d389a6) (w 0x77e09081de80af 0xaaa0a7c121029d 0x9c415342ab84e2 0xa9613882a4854f)) (q (w 0x52a146c26f0519 0x4840a8414b8242 0x536090814c82a3 0x4e2154c2710551) (w 0x12643344139823e 0x10161fd840489ab 0x110a095c1170255 0x28c197444388d6))) (q (q (w 0x1aa624086a88e03 0x11122a4c47b0a91 0x121437044458902 0x19be235866e8dc3) (w 0x14aa35bc0950d6d 0x139c000452b82da 0x9e27780268003 0x592273c50302c9)) (q (w 0x147c10841658a0a 0x11262a384488423 0x1122108c5530421 0x151401344498aa6) (w 0x13be29c84f0804f 0x592273c54d09cd 0x14dc00041658a9e 0xb1e16380128003))))) (q (q (q (q (w 0x4a139c2730025 0x1684009426f84de 0x9c6138801289e3 0x4a13ac2750025) (w 0xb3400942c38586 0x140e2e38012859b 0x4a282c5ff0025 0x17bc009451f8c02)) (q (w 0x14e630680128a6f 0x4a2a2c6030025 0x15b400945478c0e 0x153e30280128a9b) (w 0xb42009c5d70025 0x168c16840118022 0x1e00382d08aa7 0x154a006c00d05a1))) (q (q (w 0x45427842d18b76 0x9d6092827489e3 0x1412281c5950a05 0x16ac28f45058b4e) (w 0x14de2cf85368a3f 0x151229cc5c30a71 0x16dc2a345458b5e 0x15362b2854c8a8f)) (q (w 0x4a2a7c5b30a9d 0x1a0c12d40138b32 0x1aea2a9c24303b6 0x168617e856d87d6) (w 0x1c00680110c15 0xa1415e45a38c82 0x7522ddc3eb05fa 0x10da2e3c243012a)))) (q (q (q (w 0x183a2ebc40905f6 0x10e22f7c3370682 0x95a1f2c3e50836 0x12bc35784d1032a) (w 0x180617983988bff 0x76a2a9c2190aa5 0x90c0edc1af0d86 0x102c0a3831a8c07)) (q (w 0x106c1f284cf0792 0x18161f683a5093a 0x14721a5c34b0c49 0x13420a0c13d0282) (w 0x45c0aa451d895e 0xc3c06046078232 0x127c28e40c18962 0x1a0e09f83bc8c1b))) (q (q (w 0x40235dc2950995 0x4429b4101870a 0x9aa361c007001a 0x127c26b47038496) (w 0x195624286548e0b 0x28e04f80a30c15 0x1a02366c0a70d99 0x1c261228707881e)) (q (w 0x55a385c41b0d5d 0x1342386c119022e 0x8fc0e9470f893e 0x1c4e20d843e8e23) (w 0x131a38ac03d02ad 0x1c5e23f81cd08be 0xf1a38cc41b09a5 0x1c6e20d83e30536))))))) (q (q (q (q (q (q (w 0x9ba38ec3090641 0x1b0a38fc11f004a 0x13642fe46c38bf2 0xb6c1c8472189be) (w 0x10843574723863e 0x11fc11b87068e4b 0x1c9e0088270846f 0x3f437d81a304d5)) (q (w 0x5241e440fd8496 0x342a24149883e 0x9ae3168011000e 0x1ca625386cd0655) (w 0x1cae14e83090995 0x12bc11b824d09a1 0x1cbe18483308e5b 0x1cc61c583770b45))) (q (q (w 0x14a2399c2450df5 0x14a60d1819f048a 0xaea39ac13f02ad 0x168a39bc3e30536) (w 0x131239cc2f105f2 0x65437f473b8966 0x8de11b860d0d5e 0x5d42a5840f0989)) (q (w 0x1cfe006871e8e7b 0x1b561f0841b0da9 0x1b5420d815d0ded 0x13ac2a0415d87c2) (w 0x1b5612a86fa89d7 0x564353c6a704b5 0x2b627780ac8e83 0x67e0d1819f02e9)))) (q (q (q (w 0x13be1ff84030999 0x1c9e14a829d0e4d 0x9c2341c4910d05 0x9fc15e474380f6) (w 0x48c15f82d08e8b 0xad215fc27504e2 0xc7a00dc2bb0036 0x23c0e8474780f6)) (q (w 0x29c19447498652 0xe14191474b853a 0x954267474d881a 0x1254255474f8846) (w 0xd5c1aa86188ea3 0x24412181d486ab 0x9040a181d28ea7 0x127c38d41438922))) (q (q (w 0x24412181d08483 0x1d5617482a68e37 0xdb402e800704e1 0xc418c831f06f2) (w 0x19603280cc8eaf 0xc7a3acc2ef073d 0x128435c475b88ee 0x1d7e23d864a8ebb)) (q (w 0x106c29447618962 0x10242204529893a 0x1d96240831e8ec7 0x13223b3c09d0655) (w 0x1041394769882a 0x1db6188832a8ed7 0xec23b7c4d90ba1 0xeb23b8c44b08aa))))) (q (q (q (q (w 0xc823b9c40b0266 0xe941d643a98752 0x1dde14080c88eeb 0x11023bcc37b0991) (w 0xbbc1cc477b85fa 0x1dfe17e839e8efb 0x1e0608c811b03a5 0xc723c1c3a508cd)) (q (w 0x11dc011c3190046 0x1e1e1f784aa8f0b 0xe6a3c4c10f0735 0x108c269478b8212) (w 0x1e3e240831c8f1b 0x1e4604282830191 0xf1a338c49d0ce1 0x12743c9c427052e))) (q (q (w 0x127420d84cc8f2b 0x1e6618486508f2f 0x134a3cdc4af0ebd 0x11ec36f479d8842) (w 0x1e7e03981c08dbf 0x4e23d0c4a30659 0x128c33e47a3830e 0x12bc11884c48cfb)) (q (w 0x1a1a3d2c41508f6 0x11f43784687895e 0xdec23e864a8f4f 0x11cc1f484aa8c97) (w 0x12bc3a747a9892a 0xe0c1cd474f892a 0x1eb624c832a8f57 0x1ebe11f849509a1)))) (q (q (q (w 0x1ec618e82db063d 0x132a391c7230639 0xbe415e47b38542 0x1d423dbc27f0f6b) (w 0x12aa1fac3f508ea 0x42c1ce43e187c2 0x1eee1bc80c88f73 0xcaa3dec4790ea1)) (q (w 0x12aa3dfc3270062 0x1f0e23987c18932 0x1f1624c83090f7d 0xcb23e3c49909c1) (w 0x125c0ae402f805e 0x3fe07f839a892f 0x1f2626281c90759 0x702333c3ef0ccd))) (q (q (w 0x1a823e5c1af08de 0x11f408046a18902 0xbc415e41018612 0x1f3e14f82b88f9b) (w 0x1efa3e8c45d098d 0x7023e9c45308ba 0xde41cd47d5835e 0x1f66257864a8faf)) (q (w 0x1dda3edc3090d79 0xc3418e47778106 0x1cee203873a8fbb 0x16ea3efc18f0879) (w 0x26c19747e1808e 0x1f8e18686a0865f 0x366084838301b1 0x1eaa3f2c4af0dbd)))))) (q (q (q (q (q (w 0x12d41b047ab8212 0x1fa617d83988fcf 0x9c23f5c2e709a5 0xa0415a47ed8f7e) (w 0x1fc622e84c28fdf 0x11f416a82d90632 0x1fd617b83988fe7 0x1d423fbc10f073d)) (q (w 0x11dc3a847f987d2 0x1ff618787be8ff7 0x19f23ffc21b037d 0x1fc342467d8622) (w 0xfa4270480188ee 0x1e6a401c49509c3 0xb9c21c480586c6 0xfac3f748078882))) (q (q (w 0x10e23f7c29505e2 0xa9c1934809884a 0x2036187832a9017 0x1b42407c4610755) (w 0x1e8c1d54811895e 0x204e22884610762 0x7823f1c0770fc5 0x11f418c4815894e)) (q (w 0xdec191481786f6 0x206e25386c09033 0x2076250825303c1 0x101c36f86f90871) (w 0x1c008851e8df3 0xaaa40fc623001a 0xad415e82e90052 0x208e24e83c69043)))) (q (q (q (w 0xf241e584a30549 0x106c24e83ce8797 0x20960128138879f 0x3ce07d80f30aad) (w 0x153207dc1050e05 0x15e4003800d0022 0x32e10a80ca8aaf 0x85622e845709a1)) (q (w 0x5d2381c24d0eb9 0x131c26181890426 0x1f6e24087da8ebb 0x38a413c49f0d95) (w 0x27419440cb8196 0x45c08d87fe9053 0x20ae1f885928fff 0x16923ffc46f0ffd))) (q (q (w 0x46438a482d87de 0x136c2ce4715822e 0x20c626d85bc905f 0x1b72419c4d90b61) (w 0x1c27846dd8836 0x1704250872c906b 0x16f42dc811509b6 0x78c2ce41e783ce)) (q (w 0x103434041e783ce 0xba4113800d0e5b 0xca42ff86af0ffa 0x11fc0f385b9093e) (w 0x45404d849f046e 0x20d2113c1f70b72 0xca432782e90622 0xb9c00342378b72))))) (q (q (q (q (w 0x25c05884f1073e 0x1d741bf836f046e 0x12bc357851d032a 0x11fc2dc8115093e) (w 0x8fc3064227844e 0x20d624682378f02 0x14fe28d853f0775 0xcdc2c686990b51)) (q (w 0x46427c86490d6e 0x3400884f08d33 0xc041cf44f1800e 0x6642ac8301821a) (w 0x5d234cc6990c0e 0x724099841f0e76 0xe9420383ad086e 0xf542d285b505fa))) (q (q (w 0x167434c83d307b2 0x7ec0fb85bd0b26 0x45411385ad03fe 0x11fc0f3859b0b72) (w 0x89c1a88562844f 0x16b43ed85a48d33 0x16a41bd834506b2 0x1a6611385630d32)) (q (w 0xf4c25584530dbd 0x20de34c85bd08fe 0x72425584550469 0x1a642de83d3106e) (w 0x11fc3a841c988fe 0x16f241bc6990b7a 0x20e641b869907de 0x12542a587070dfd)))) (q (q (q (w 0x45438d858d0e9e 0x1a642de847f0b72 0xf40ab84f90c92 0x4640e488390b4a) (w 0x166c1138563022e 0x24c0eb41c983ce 0x7240fc859c844f 0x20dc41586990b7a)) (q (w 0x158a0e4c6990b7a 0x7242d881ff067e 0xcfc3e085ac867f 0xf4416433f88fe) (w 0xcfa38dc1570d33 0xc24350433f87d2 0x167411686de8e9f 0x16f40e485b109be))) (q (q (w 0x16d20e4c4af067e 0x166c243849107c2 0xf8219fc47903ce 0xca21f0c49908f2) (w 0x75c1de808f051e 0x46c08c86490a76 0x13e438d43bd823a 0x16d425583d3077a)) (q (w 0x166c08b811907c2 0x126419f847903ce 0x7fc2b181fd0b26 0x11b41838448877b) (w 0x1c321f0c11d0236 0x1ef423cc3d30d32 0x24c0eb851b09fe 0x7f40ff85930ac6)))))))) (q (q (q (q (q (q (q (w 0x79c2cd811b0232 0x79e1de85ad067e 0x106420d83c10b69 0x17040f38830867f) (w 0xd142de41c98392 0xc9a1e0c1e7077b 0x127c35d864f0eae 0x16c42d483090502)) (q (w 0x16e408a835706a2 0x158c1e085ad0906 0x16f40e4859d03ee 0x158c1ac85a503ce) (w 0x16740f385bd03ee 0x87c2bf41c98392 0x46c034807f038a 0x7242cb846f022e))) (q (q (w 0x79e35085a4838b 0x7162d4868d038a 0x167410283410b79 0xc1434681c50ffe) (w 0x7242cb846f0892 0x165a0e2c11b023a 0x79a1e0c1c90ffe 0x7b41de41e787b2)) (q (w 0x158c1e0859d077b 0x164a27cc68d038a 0x1aac2d287150406 0x146c27f83450b7a) (w 0x46c08c809303ae 0x79c35585bc8127 0xbf41be87b883cf 0x80c2de84d90b62)))) (q (q (q (w 0xd0c2d281e70b26 0x1a4036857f0126 0x167427c859b0386 0xc140e285630782) (w 0x47408b811b0892 0x16a40e4859708de 0x12f40df40938d1a 0x46c3468093038b)) (q (w 0x7242cb846f022e 0x164c23c86688127 0x136c2de81f10936 0x13ec2d483bd0b3a) (w 0x89c2cd41e78126 0x146408d811903ce 0x10c426941e78126 0x16f434e84770ea2))) (q (q (w 0x167426e84db0b62 0x8fc0f385630b52 0x75c04a858d0f02 0x46404985190b36) (w 0xbf434e41f18236 0xd042d885a50407 0x7c410285bd09b2 0x166c0eb80950b1a)) (q (w 0x24c28c811b0232 0x16f2049c1e70ac6 0x24c0f981eb105e 0x1d42049c1e70ac6) (w 0x1acc11f84950626 0xfa40e485970232 0x7c619b85bc83cf 0xf820f3c09303ce))))) (q (q (q (q (w 0x79c28c868d038a 0x165c23781170236 0x16720e2c0930392 0x166c26d81e783d6) (w 0x7cc2cd4227838a 0x71611385bd038a 0x24c0e283390ac5 0x7161c184c68127)) (q (w 0x6fc03982170afe 0x11c408b811b0386 0x1aca113c1c90b2e 0x89c28686490f5e) (w 0x158c0f9859b095e 0x46419983390b62 0x7c423981c90b2e 0x16a20f8c0930b82))) (q (q (w 0xc161f481f10ff6 0xc4e0df850f0c0d 0x16941bd82150d79 0x11f419e83410b62) (w 0x24c2e081f10b52 0x85611f83050b7a 0x1e021dec389098d 0x108c3794215842a)) (q (w 0x12bc37c86df0783 0x1bc21f0c5b9022a 0x10c623e837b0fa2 0x85c218833d0b61) (w 0x1a3422181bf00d2 0x45c08d82150a32 0x24c2e081f10b52 0x165c18285bd08d6)))) (q (q (q (w 0x137c0f342158392 0x8542cd856303cf 0x1672221c3050b7a 0x1fc2bf82190f12) (w 0x7242cb82170862 0x93428e443186f6 0x128432e83230312 0xdec23e85b9022a)) (q (w 0x170422185b10647 0x166c0f885a90126 0xc142de8345042a 0x16d4243815c8127) (w 0x24c24585bd091e 0x5761f484d48127 0xfa404987c70b59 0x8562dc84f083e3))) (q (q (w 0x75a182c0970cf9 0x23c04e859b091a 0x24c2d6811b0232 0x16a2221c1f10b7a) (w 0x117419544498646 0x10c42d4822708a6 0x45c0df80930b5a 0x165c0f885bd08d6)) (q (w 0x16b223cc11b0392 0x16c2243c0930c1a 0x1464346847909be 0x16f408c848d0d66) (w 0x12f60e4859703e2 0x16f4244870b0b69 0x24c2d684a703e2 0x133429d833e89e3)))))) (q (q (q (q (q (w 0x11e4194850d051e 0x13c40f385b1095e 0x46425e859b094e 0x16f404985ad023a) (w 0xf842ce847b03e2 0x79c11f848683cf 0x1674384848683cf 0x16f42dc811509be)) (q (w 0x19406c433f83e2 0x1cc25984b10afe 0x16c421885a9044e 0x6fc0348217067e) (w 0x110c28c868d0386 0x46c23d81e70132 0x11ac04985ad022e 0x7242cb81f10b7a))) (q (q (w 0x137c1f0859c80cb 0x70e012828c81b3 0x85c2d4847d0779 0x45c08d81bf0a5e) (w 0x165c0f885bd08d6 0x11242d841e78392 0x7c42de835706a2 0x93435a8768844f)) (q (w 0x4541c1860d04a2 0x94604985ad0b72 0x16f412880d90b61 0x19b40f340d983e2) (w 0x166c24684af046e 0x158c04985ad01b2 0x3660f885bd00ca 0x79e20682fb0881)))) (q (q (q (w 0x8fc33782270b35 0x15fc03681190a3a 0x16f4032856301b2 0x45c0e4859703e2) (w 0x19604985ad093e 0x3660f883570b79 0x89e0f884df0b79 0x11f43998231067d)) (q (w 0x16e408a83490b52 0x167424f81f10b7a 0x16c404985ad044e 0x8640cc8312844f) (w 0x4342ce857f0ab2 0x1dfc2c9810f0212 0x11ac08b811b07ee 0x7242cb81f10b7a))) (q (q (w 0x196113806507a6 0x1b641bf836f0429 0x16a211bc2270736 0x20d42cd8323069a) (w 0x24c2d6850d0c92 0x1942d281f10b7a 0x15fc10c81bf044e 0x8dc08781090b3a)) (q (w 0x11ac08b811b044e 0x7242cb81f10b7a 0xbcc326821480cb 0x16a41bd83990fe6) (w 0x158c06c85b106a2 0x17040f885bd00ca 0x1940f8883080cb 0x133420d82a681b3))))) (q (q (q (q (w 0x85425a88270ffa 0x89e1cf86d905f6 0x13642d8810f0efe 0x167403281f10b7a) (w 0x24c2d6849f01b2 0x1dfc24f8226846f 0x19441980930b5a 0x16b2113c1f10b7a)) (q (w 0x20ca128c0930e1e 0x19bc036857f0216 0x46411f82470b36 0x165c0f885bd022e) (w 0x14ec33943138392 0xbec208850d0882 0x16d410a81bf0912 0x106420d8421043e))) (q (q (w 0x42c39984d30afe 0x47408b811b0232 0x24c2d6849f08d6 0x7242cb81f10b7a) (w 0x94425b819f096a 0x8dc2b182270626 0x167408a85b900ca 0x7c42de883301b2)) (q (w 0x11dc342406580ca 0x36618487ac8127 0x1cea08ac4810d79 0xdcc326411788f6) (w 0x46e24985c68233 0x1cf208ec0ed0aa5 0x11741d441c988fe 0xe2426384c90e2e)))) (q (q (q (w 0x1cfa0f8c0870472 0x69422042158022 0x122c247863a844f 0x15f40f285ec846f) (w 0x94604487428473 0xc4e19e83530c21 0x1b2a191c49f0661 0x13d219fc4a30536)) (q (w 0x1940a043a980ca 0xef603284e28283 0x141a000c0650001 0x19427343e180ca) (w 0x19603281648863 0x59603a807d0c15 0x10ee0c3817d0875 0x6095800109ed))) (q (q (w 0x44003800d0a9d 0xbe421b412b8c6a 0x2841954443881a 0x1ae2224c311094e) (w 0xd3c31243c18782 0x27440d447986b2 0x70400a8000890f 0x4d41d74001837e)) (q (w 0x59c0b8823c802b 0x11c410c879e82e3 0x18441a6861c837f 0xbf421b448f8bde) (w 0x1bd2249c3fd07fe 0xeb225ec3fd0806 0xff416283ab0386 0x136432141c38802))))))) (q (q (q (q (q (q (w 0x138e1ed83c8898f 0x1902273c13f0d65 0x2440e844f187d2 0x7e441244f5827e) (w 0x11d41f484e5075a 0x13de20083fd02da 0x100c1c784c3098d 0xb14165812b07fa)) (q (w 0xd4c32042cb859e 0x131e1408617071f 0x124c165838d01b5 0xeb40e188250396) (w 0xff416782c502da 0x185a162c4bd0802 0xb14165c3eb069a 0x15e311816d00ae))) (q (q (w 0x188c02b82cb0755 0x18d202bc40107fa 0xfac30b838f073e 0x10041fe83ab086a) (w 0x7dc41283ac858b 0xd641cf8579086a 0x131c14086350c2e 0x9a41328057058a)) (q (w 0x6ac20083fd02da 0x133a02bc4f70c82 0x15c22583ff0806 0x133a02bc1a704be) (w 0x20941d5416d893a 0x11f426141ab875a 0x190212fc3fd0806 0xc2440b426589be)))) (q (q (q (w 0x11f4184802284d3 0x127c26642c586f6 0x70a165c3ff0806 0x70e1ff86af0896) (w 0x70a12fc49304be 0x18d4249825f06f6 0x17e426d84df0c86 0x125427741c380ae)) (q (w 0x70e0e1864104bf 0x5060d881b30281 0x70a0d8c4df0bf1 0x15c2fc826507d2) (w 0x136c32586428367 0x17e420183370c46 0x18d4165862d00ae 0x15e0e184f10366))) (q (q (w 0xba0d9c0990651 0xb4153402f8066 0x99609383b28387 0x702167c0210271) (w 0x10c42a1438d842e 0x10062408022871f 0x100e1ff84030e09 0x185a218c0850a2d)) (q (w 0xff41ff83410d92 0x18d412f864100ae 0x15c165862c80af 0x97c32081b100af) (w 0x190419e80568363 0x97425e42cb84be 0x15c26c84030c86 0x19040d882cb0c5a))))) (q (q (q (q (w 0xb4071405784be 0x6c623d83ac81c7 0x4a12fc3630a21 0x8bc37d42cb8022) (w 0x3416540fd81fa 0x13642f142cb800e 0xf8c17e82b487fb 0x100e020853887ff)) (q (w 0xf3a21ac79b0bc5 0xfac15a43cf87ba 0xe94411449385fa 0xe8225ec3db0836) (w 0xfac1d744c7821e 0x7ac2fb44ef880e 0xe9420d84e289e3 0x128436744e3893a))) (q (q (w 0x13e609f83be89ef 0xdbc1bf87250595 0xb2e02b85df086a 0x1aba21ac45b0755) (w 0xeaa214c49d0852 0x105409c44fb87b6 0x13ee1d284fa882b 0x5d2122c0570489)) (q (w 0x15c35a417580ae 0x89602b82248a0f 0x932110c0570441 0x15c379424d80ae) (w 0x145e02b854a8a1f 0x1a297c0570dfd 0x15c006400780ae 0x4602b8010801b)))) (q (q (q (w 0x1cca0e4c0570391 0x15c0cf454380ae 0x14a602b8528833f 0x1d722a5c0570e4d) (w 0x15c381455380ae 0x85602b82148ab3 0x162202bc0570781 0x4a1e0c107021e)) (q (w 0x106c4114563800e 0x4429c457987ba 0x4400685468aff 0x342b14547800e) (w 0x4428145638022 0x9543c64503800e 0x95612a81748b1b 0x15fe003800d0afd))) (q (q (w 0x14da2c9c4db0bed 0x1f42a7459789b6 0x6840ba459b80ea 0xba4266459d833a) (w 0xb2e16585e28b4b 0x16a617e83f7087d 0x16b62e782010bed 0x9e2281c00d0a05)) (q (w 0x11ec21a426d84da 0x9e63af83ed080e 0x1be2c5806f0af5 0xf2221ac12d0a91) (w 0xdc42d1441f883e 0x16c61e1831a8a93 0xeb22dac4250879 0x422dcc40707da)))))) (q (q (q (q (q (w 0x38a2dec3710702 0x1b5429740e38062 0x15261c085488a5f 0x1706204827d075d) (w 0x171e1b7837f0ac5 0xae415e82e50555 0xbde17b85a28bdb 0x168a1c7c38f0809)) (q (w 0x102c21e440585e6 0xe822fcc4210bdf 0xbe4220460785f6 0x188e11f825a8c2f) (w 0x168a08dc1af0235 0x168a316c36f06fe 0x1b5c1cd875906de 0x15ec08186358c32))) (q (q (w 0x167440446418c6e 0x201a321c2290a0e 0x101c32181170b3a 0xe2c1bb85a307da) (w 0x5c42a984d08c87 0x47c2dc41718cba 0x192e22d86de8b73 0x19363d282450a39)) (q (w 0x134432ec7a50489 0x19ce1b785028cdf 0xeb4118822d1049 0x11cc20386df09ca) (w 0xec233ec45508a6 0x105623d83ab082a 0x1a1614281370761 0x9f410a82f10881)))) (q (q (q (w 0xeb41d584b1033e 0x8d623d8234842b 0x1b7c08b845b0429 0x45e1f5840708f6) (w 0x3428242158c26 0x16e234cc011000e 0x11022dcc12508f6 0x10e2355c2f9081a)) (q (w 0xd8235ac40f02fe 0xd86228844d018e 0x141c11d84230ab1 0x109621284368477) (w 0x1b7c0d581830759 0x101c23d845308aa 0x180c2c841ab87d2 0x93e12782548ab3))) (q (q (w 0x130a12ac3db0ee9 0x17fa1c5c4130716 0xe0c24a81f301fe 0x11cc25781c50452) (w 0x716109823c81ff 0x6fa114c1830765 0x149c311423d835e 0x18dc3d5857a8a4f)) (q (w 0x11ec2df81708c07 0xfac2e04171895e 0x7c624181f08b83 0x1a12311c4750f0d) (w 0x11ac3ea46858906 0x526252814888d7 0xe2a35cc3e30f25 0x1244273438b88f6))))) (q (q (q (q (w 0x13e624884f889cf 0x1f2207ec24b01f9 0x188c2298455080e 0x199e33386128d7b) (w 0x12aa364c6750ea1 0x1b3e23981ab8356 0x1924268823f09cd 0x160c30a81bf0a1a)) (q (w 0x17640d780ff092e 0x125425783ef0b92 0x1b240f986cf0bca 0xce419a84730cce) (w 0x188a07fc2590666 0x15bc2b586750cfa 0x6fe19a833901fe 0x1b3a0f9c68d0719))) (q (q (w 0x8142f8438d87de 0xcd407f81bf071a 0x6fe290825a81ff 0xe360e884eb09f1) (w 0x15bc23986750d79 0x7fc07f8339066a 0xfe43a840ff81fe 0xce419a856f08e6)) (q (w 0xfe607f820701fe 0x13ae250824d0df5 0x160e2df86430f35 0x162a2f2c3eb0ced) (w 0x18da301c2190c06 0x2fc13646158c6a 0x34c068831705a6 0x4a429184f30a66)))) (q (q (q (w 0x147411f81bd04b6 0x5c41b1862d05c6 0x86408e85eb0942 0x18fc18385e108e2) (w 0x162c07386410b22 0x4342af81990212 0xcd430a810f0bf6 0xccc31b83390af6)) (q (w 0x107a05fc3f90ba2 0x18ec24e83a507ba 0x192435b813b027e 0x85c28b825b0a42) (w 0x7942f582430fca 0x157c2fd8199017e 0x1854073810d021e 0x16fc2e886410b22))) (q (q (w 0xccc31b83390af6 0x2fe1fc83350c32 0x11c432086030ab1 0xcd405f81ef0bd6) (w 0x178419c857b0666 0x2fc0a9867f07f2 0xce42bd81fb0672 0x184a05fc0bf07f2)) (q (w 0x134a0b8c333066a 0x1e1c0b841bd831e 0xccc31b8473092a 0x1c434385e082e3) (w 0x5c405f857b00de 0xbf430c426d81fe 0xe0c08483350742 0x2fc2f080730b16))))))))) (q (q (q (q (q (q (q (q (w 0x9b607f826d02e2 0xbcc21081bd0879 0x1e6c340862d0a2e 0x5c4203847b0b7e) (w 0x160c07fc26d01fe 0xfe405f80730b16 0x7ec2c1806e82e3 0x3fc05f81710bc2)) (q (w 0xb54146406f87f2 0xcdc03740bf8562 0x49420d86e680df 0x1c13a40ff8242) (w 0x130a0b8c00d0022 0xe1428141bd8962 0xc34344426d86e6 0x8406442b180f2))) (q (q (w 0x207a169c28b088a 0x1aa216ac36f06fe 0x168a1fcc3a507ba 0x5d2222c373070a) (w 0x1e43054473831e 0x14761a286ee89e7 0xb44006801104dd 0x1d4a299c28b050e)) (q (w 0x8ec3474559835e 0xdcc1c285628b07 0x1dc040854e8c07 0x18d623d82548c2b) (w 0x1ce41f584210aa9 0x18643cd8373088a 0x11f43fc833d0676 0xfac40786a08aab)))) (q (q (q (w 0x190623e84070502 0x11f41b9830b0631 0x1b7c3c6850e8c87 0x82e0dd820a8ccf) (w 0x15a33ac19104ad 0x10f202bc231048a 0x95a33bc40f02fe 0xc8233ec16702d6)) (q (w 0x1c00682730116 0x104c29982d10022 0xfa40d5467f88fa 0x12c429941ab88fa) (w 0x4aa13cc75f04f2 0x20641b9825d0f3a 0x11f43a6879b0d02 0x43c34b44b1880e))) (q (q (w 0x12c62aa84b08d0f 0xc82344c3410c25 0x16d2167c3b3059e 0x67e111850f033e) (w 0x88e21084a10d5d 0x71435a83eb0d11 0xdcc09584210f3a 0x1d343cd86df0712)) (q (w 0x12c42aa8637095e 0x1a5c05987a68643 0xdec3af845d041e 0x852190c4b10642) (w 0x8562d9822d0682 0x66421e82f50ab9 0x1924290825b032e 0x163c07682430d6e))))) (q (q (q (q (w 0x18cc2f4813f0b1a 0x4ac21184290446 0x1a041b982170a2e 0x8542fb874d0f36) (w 0x18dc2e78589080e 0x7c42aa847d0b66 0x4aa0f8c7d90642 0x9e410ac373070a)) (q (w 0x16744048174845b 0x101c22d84b3086a 0x84c2ce42f587da 0x108421b84390fd6) (w 0xfb411682f50dbe 0x7c42aa85b3080e 0xc8612484d2845b 0xe161a283410add))) (q (q (w 0x16e43af82f504f1 0x7c4116827986f6 0x8b6215832083e3 0x15d2190c05d0115) (w 0x6ac0ff83898686 0x6ae2aa81f10c26 0x7c40d582070711 0x6fa0d5c5550c26)) (q (w 0x13920dfc649042e 0xfbc2558455080e 0x7c423e81ab0502 0x1d7c22986688357) (w 0x205a10bc37b07d2 0x11f4299867f0fe2 0xb44139438986f6 0x11741c5800d0853)))) (q (q (q (w 0xe2440b82b10862 0x6aa158c37b0a66 0x207a0d5c1f1042e 0x197433341f185f6) (w 0x16ac26f85f3095e 0x189210bc06f0356 0x6ac30f82170f52 0x8b4287421780de)) (q (w 0x16ac3cd868105aa 0x1bc10b840708f6 0x7240e2422d8356 0x10f433b8213031e) (w 0xb54179842109a6 0x12bc3cd86810706 0x16ac25d822d0cb2 0x85c23d806f0356))) (q (q (w 0xb540de881e8357 0x69c0f3844105e6 0x6f623d840707da 0x1e720e2c10f0efd) (w 0xcf434441c9849e 0xfcc14082b683cf 0x8b61f986a8842f 0x204a114c229059d)) (q (w 0xa415a42cf8102 0xbe40034029857a 0xcec30c438385e2 0x14ac0ba433b8c6e) (w 0x12d425b8149078e 0x106c294816d08b6 0xc243514149848e 0xc9a1c4c47702db)))))) (q (q (q (q (q (w 0xfa43e1438b8612 0x107620e86f68857 0x9ba21ac451064d 0xb3c18c44378036) (w 0x168430d42cf8192 0x52a229c6390c4e 0xf1e1e483c70066 0xa9a23bc36f0ec1)) (q (w 0xd342b744b18f7e 0x49423344b386a2 0xcc0f044678246 0x103c11884c883c3) (w 0x103e14a83268463 0xc24162808b0f4d 0xdec085839a8993 0x3c2d785ab0992))) (q (q (w 0x6ac408861c8993 0xc2416287288a1f 0x11243f6452b8c5e 0x129c18482c50716) (w 0x15561ac8610858b 0x7b4295837b0efa 0x8a2295c2c50ae6 0x130c3bc845b08ba)) (q (w 0x14ac299826b0826 0x11ec287837b058a 0x6ac23b81e30992 0x8a40de82790453) (w 0x8a623c8618837b 0x18ba13cc31506a2 0x15cc037835103da 0x9ca0dec1bd00de)))) (q (q (q (w 0x103c3a584490036 0x6e25382ef052a 0xffa0dec8110379 0x1c2a3826f0a96) (w 0x207a0f6c00d0022 0x6f2162c26b00de 0x11841e841bd83d6 0xc9a1e8c4a3064e)) (q (w 0x127c35744c988c2 0xb9400682a68a1f 0x97422887068a57 0x127c3068327048a) (w 0xdfc087839f0a56 0x9cc193425d86de 0x1636003856f84e2 0xdbc1bf800d0022))) (q (q (w 0x43c36c825d0946 0x16d617d856284bb 0x976087825d0735 0x97416882e70a1d) (w 0x1fdc3c4836f06fe 0x1966225865a84bb 0x124a21ac44b0869 0x44006854b04de)) (q (w 0x1b5c3ac82d1000e 0x976087847704ba 0xaea249c1050efd 0xfcc1d7465b87d6) (w 0xa8441146778502 0x284137467f884e 0xd5c1a54689814e 0x12f401984e28697))))) (q (q (q (q (w 0x14cc1bc83188067 0xec353815a8d6b 0x4941e6415b8332 0x16bc251829b0242) (w 0xad40178436879b 0xc1614d84a3060a 0x139221bc1ab0bb9 0xfa423a83b10f46)) (q (w 0x49409086e28d4f 0x188c334828c8d7b 0xec41d682dd000a 0x49423a811f07d2) (w 0x18d2311c5bf092a 0x11f42334635880e 0x136c2e144678612 0x16bc367c1ab0d93))) (q (q (w 0x3c00580050a6e 0x119e25784668dab 0x3c00580050b2d 0x1b5428786c88daf) (w 0x3c00580050a6e 0x188a364c5b70836 0x3c367c5370d9e 0xafa36ac00b000a)) (q (w 0x2c002800f052a 0x119e24f8466857f 0x47c13e84130765 0xb42209c47b024a) (w 0x11ec14a82bf061e 0x136c2e183290826 0x1514253809d0a6e 0xafe005800f000a)))) (q (q (q (w 0xa9c22e82e90769 0x5bc00583290c9e 0xed636483b702e6 0x49408f847b0dd9) (w 0x27440e83b48827 0x151415f81230242 0x48e007800b000a 0xafe26d860d0b85)) (q (w 0x16cc081837f0735 0x95c26d84df0b86 0x3c29b817302de 0x1b54091800b000a) (w 0x151415f85650c46 0x1431186d50a6e 0xb42091c00f0016 0x16cc24f84770e4a))) (q (q (w 0x48c26d84df0b86 0x14dc31186d50a8a 0x48e0058005001e 0x1aa20b7c2050b7d) (w 0x5ce092811f07d6 0xcc215fc4d90b65 0x117421083b5854e 0x1b2624f84d109a6)) (q (w 0x16cc1a484670a3d 0x3c0d5854504ba 0x48c2b2800b000a 0x1b5617282a688cf) (w 0xab41a6851f0716 0x1b8e0058005001e 0xe7c371877f0b4d 0x127c0918565021e))))))) (q (q (q (q (q (q (w 0x119c2e183b7057e 0xde417782d0857f 0x43c1cd839f06da 0x147c2d985a705df) (w 0x16bc19b833d0682 0x2c002800f057e 0x15940b781230aca 0xcdc2d7416f8246)) (q (w 0x4141cf42bf8b56 0xcac19380a90daa 0x119e16b839a820b 0xb42371c36d0735) (w 0x134a373c37906da 0xa9c08282e9048e 0x121418c4105893e 0x5f60be86ea8ddb))) (q (q (w 0xc7a375c1ab0c89 0xa8420e46f18102 0x1bce09f81d8883b 0x1bd635082811025) (w 0xe7c1b683790a55 0xba4194452b8736 0x1be601e87348def 0x1bee1c38375000d)) (q (w 0x33237fc4850e8d 0xc3437f40cd86be 0xffe14d83fe8dff 0xc72141c2830de1) (w 0x18413846f186ea 0x104430b40618042 0x1c0e04b832c8c2f 0x1c1e16082c90721)))) (q (q (q (w 0x152e2a58295000d 0x1eea384c05d0e9d 0xdb42b1470b850e 0x1c3e03e80b88e1b) (w 0x4e04d80970025 0x22a38ac19502e9 0x181c2b147178006 0x181e23b86d90b8e)) (q (w 0x13822dac2f30b69 0x62438a471b8932 0x6261098441087e 0xe6c36c87d70e19) (w 0x1c5640185e08e1b 0x522392c4d90bbd 0xbe43b14149894a 0x49c2e044a587d6))) (q (q (w 0x556252819702aa 0x1c362ef86910e19 0x1072033c1b900cd 0x102427d41b98946) (w 0xa9e3fe82a6883b 0x129c19844fb904e 0x143c2f140a5814a 0xcc621b82e709b2)) (q (w 0xcc42ef83970c0d 0xe5e25387668663 0x171c2ed83490bbd 0xa92198c3310c06) (w 0x16d22e3c4bd0066 0xd743cb460386da 0xcc42f187250b6a 0x178c17e87248c0f))))) (q (q (q (q (w 0x1efc36a47278662 0x16d424f882706b6 0xcc42f184d90bbe 0x132a1adc7270c0e) (w 0x180c39245b5889e 0xcdc2ed83310bc6 0xcc638a835b0bba 0xd6e17382e50b69)) (q (w 0x1932301c4990715 0x127c3374607893e 0x1c962a583288cdf 0x143a393c0470ed5) (w 0xf6c0dc450f8842 0xff621b83fc8e53 0x1cce1cf83310735 0x150a1fec32507f9))) (q (q (w 0xa8c3d04735893e 0x10c14c82168547 0x2041c485e0842f 0x136438643898026) (w 0x1a8a1c4c38909b6 0xc241c485e308fa 0xc2432780130102 0x36402e82708027)) (q (w 0x158a06cc6030f8a 0x2438b438986f2 0x92c12380a88ac7 0x1204145871c8497) (w 0x154c0ca86ae8c07 0x11f40cac4af09a2 0x1e1406c80928aa7 0xdb41c440d98612)))) (q (q (q (w 0x15a41ab85df0fb6 0xe2618486bb0026 0xa0419080170579 0xfbe00983ef0e9e) (w 0xfbc1c383750a95 0xe242f080d90662 0x127c193832b0b32 0xd6438a40d98612)) (q (w 0x4c2b480d90bb2 0x143c16a879a8027 0x189c30f81ab0c3a 0xa3206cc4db09be) (w 0x167216ac01f05be 0xb7e21f84cd096e 0x5fe109817f08e5 0x18d2198c4790ae1))) (q (q (w 0x1dca1c4c5c3023e 0xa241d943ef8906 0x155209bc483026e 0x11ce28e862f070a) (w 0x15562b8806f0ae5 0x3c62ae80f10b1d 0x157624085330755 0x1676312806f0c5d)) (q (w 0xc7c18c83750ac5 0xde428145d98616 0x1b9c3c4463586da 0xa842d383530b66) (w 0x16dc20d86bd0482 0x14007854d02de 0x193a150c1250016 0xc2415080ab0496)))))) (q (q (q (q (q (w 0x16da125c00b001e 0xd340b785050482 0x3c12585ab06a2 0x92e092800b000a) (w 0x153207fc3e301fd 0x71c28285b305de 0xcdc1a0833d068a 0x14005824b0b5e)) (q (w 0x6c20e3c245001e 0x49408f840707d6 0x6c636b85c3024b 0x48c0d883590b4d) (w 0x92e24087828363 0xa861b683790b45 0xcea10ac37b0429 0x47c03042ef83ce))) (q (q (w 0xcee055847280c3 0x13da239c3790fe9 0xc4438145a7896a 0x1af618487648d47) (w 0x62217ac5b905e9 0xb440f6418982fe 0xc16090830483db 0xb3a2dcc3d70df1)) (q (w 0x41415442cf8902 0xaa6205877a820b 0x1e5a20ec27d0839 0x14a438946d7896a) (w 0xc6c0c683c88df3 0x174a0c6c49d08b6 0x7b218dc61b07b2 0xffc394833f04fa)))) (q (q (q (w 0x2841da41ed876e 0x17d2004c4a70012 0xcfe2fd85f3066e 0x153a1dac34d0c25) (w 0x19ea1ecc0970136 0xffe25183a507ba 0x1a6233dc49f0f7d 0x1f72381c36d06f2)) (q (w 0x1e7434c470d80f2 0x119e233839e8e2b 0x15fa38bc1ab0ba5 0x2b428a471d85e6) (w 0x12c62588434815b 0xe6a116c1610459 0x11c387473b86fa 0x126e24d84e08e1f))) (q (q (w 0x1386185836d0229 0x1cf640183370c89 0x71a39fc7210c71 0x69c1f286050816) (w 0x100e023840287cb 0x92a302c4b509a1 0x904318424b893a 0xc2c01086a08e87)) (q (w 0xbc414f857f0a72 0x1f8c20182bd0572 0x120420e828107f2 0xa7c1a2857c853f) (w 0xf5431e873d0c4e 0x1d0c1e9831b0ba6 0xc6c1ea863d074a 0x25c29c429f8ba6))))) (q (q (q (q (w 0x1c7434e431b8136 0xf4e08187d70dc6 0x100e185836d0cbd 0x6b232fc0830e15) (w 0xe9c21f418f831e 0xc7c0c783a7887a 0xc04269844f0cfa 0x7ec1e982f30842)) (q (w 0x121404181e503ee 0x18e4201865f0afe 0x17f426f8644831f 0x1c8218fc1f703fe) (w 0xc7c0c743d383ee 0xc7e1ed83c6831f 0x193a1e3c3d30c71 0xf1a1e9c0970622))) (q (q (w 0xd3430d43c78efe 0x63c31383c70cbf 0x19f60ff8644878f 0x140435643c7878e) (w 0x13e41098541039a 0x10642118257027e 0x1e5c22784d10c7a 0x1174232828f0332)) (q (w 0x43432783290ac2 0x174c1e3829f093e 0x189c39e863103f6 0x1cfc2fe867d031e) (w 0x79411c80b10166 0x120c33e83c70156 0x63c081873e831f 0x63e0fb867d078e)))) (q (q (q (w 0x178c25785990cdd 0x8e626d85e08427 0x1aa212bc4510961 0xa7e23088130032) (w 0x952113c40b044d 0xf6c0a442558902 0x4e00985dc8293 0x200c2f083fd0bbd)) (q (w 0x136410985d4878f 0x177c40185e109be 0x1ccc109c3c70bba 0x8e64018238878f) (w 0x178c21b849f0595 0x175410983950472 0xd1400985da8473 0x4e40185e106a2))) (q (q (w 0x4c2b48691078d 0x84c1ca823904b2 0x70e17581c28027 0x9aa109c2d10a95) (w 0x1b8c3c483790db2 0x8e6189848f0c52 0x101c0cfc19f0989 0x1d3408c826b05e2)) (q (w 0x136431884af08fa 0x8e42d781c50c52 0xb2c3bf86468597 0x1dfc24742398472) (w 0x137c31886290d2e 0x8e611c85f509b6 0x18a4254877f0675 0x8e611c857306ae)))))))) (q (q (q (q (q (q (q (w 0x9aa165c5af0cb9 0x5fc21e42eb8842 0x9ac21082f309a6 0x101c36f836f06fe) (w 0x5fe25785af0ebe 0x11aa0fbc1f70025 0xc7a135c073043e 0xc4e24e841b074a)) (q (w 0x4a18fc36d0f11 0x16bc33342218442 0x4a165c2cb095e 0xf8c37c43578cca) (w 0x98411c43c785fa 0x134c1b682ea87fb 0xcea175c66308e6 0x7d4009433b8952))) (q (q (w 0x55627f815483eb 0xcec1a882eb0c39 0x18a412c86930ae6 0x8e4165863109b2) (w 0x19840e0423987fa 0x1cc0e0c1af0432 0x18c40bf862885d7 0x8e42fa84db09be)) (q (w 0xe941ed83ee82ff 0xa8e04d82a28473 0xcee318873d0c4d 0x5420fcc1f90025) (w 0x31428443fd8322 0x1bdc2da40c5896a 0x11ce24f880c886f 0x4a14cc2990569)))) (q (q (q (w 0xe2c1c944b183c6 0xd4431344c58efa 0xe0400345618afa 0x42c36d86d90742) (w 0xb2414a84c48ad3 0x68c25244c58582 0x13142d384eb000e 0xbf40de84a70ad2)) (q (w 0x12243154569800a 0x68c30b448b8916 0xadc1e382aa8b33 0x1400c82c105fa) (w 0xfac2e0827f0006 0xcdc2b942b78ad2 0x1e7400343c78ae2 0xade15b82470b4e))) (q (q (w 0x15a62c383370b09 0x1e741a281eb0aad 0x155e0bf82470b4e 0x28434482710569) (w 0x9bc15a4585814e 0x20342a5800d0022 0x6e253801b0b0a 0x7ac2d583510a99)) (q (w 0xbf400d800f0016 0xbf41f5801a8b0b 0x103c37386628037 0xfac2c245878612) (w 0x155c253801b0b0e 0xf8c1e6401b856e 0x166409c85c0879b 0x6c0f481e307d6))))) (q (q (q (q (w 0x43c1c2401b856e 0xde417d8611073a 0x169c38a41e38036 0x78e00d81e3048e) (w 0x1b643eb86e30d31 0x1124200850483d3 0xc2425387bf0e06 0x1006082838a856f)) (q (w 0x1efc15b87b30892 0x7a40878309094e 0x183a0f1c01b03c6 0x6c0f181e98966) (w 0x63c2be401b83d6 0x78e0d582ca831f 0x35a15bc1ab0c51 0xdc400340cd819a))) (q (q (w 0x7f400942cb8702 0x7fe0ff801283fb 0x1ee0db807b0399 0x1bc22abc42709a5) (w 0x1c21445858616 0x169412b4429801a 0xe4a12bc44d086a 0xb041cc839f0212)) (q (w 0x27c19544358592 0x1264365409f8622 0x6060c080148b0f 0x140a136c26d0a61) (w 0x140e37187d70db2 0x1aba071c0e30555 0x14c624f84cb05d2 0x174a2d2c8030edd)))) (q (q (q (w 0x169624f85a50c9a 0x200c2e883370b99 0x16bc2ca85a48b5f 0x15c287826c8b4b) (w 0x165426c85d3095e 0x9b624f88030ba2 0x9b42e684d90e2d 0x16942e588030ba2)) (q (w 0x1656205873484db 0x180a2d2c3870fb5 0x1fc3504085810a 0x43c1ac85668b5f) (w 0x173c40185d10a06 0x1722281c5c904da 0x200c2e885cb069a 0x173c0e285038a06))) (q (q (w 0xd442b345c984da 0x159e40185d10b92 0x198a2e4c2610f39 0x159c2e585c90c6a) (w 0x9b42e785030efe 0xa5614a81b284db 0x4a167c281059d 0xbec34d4087810e)) (q (w 0x1e6c1bf86728a07 0x9b42e245678a1e 0x17322e2c4db04db 0x17142e981ab0ace) (w 0x9b22b3c8030ba2 0x9b62b385cf09be 0x159e21187df099d 0x9b613688030ba1)))))) (q (q (q (q (q (w 0x4a27dc2c909f5 0x16f404641b7836e 0x1bf2046c37d0596 0xd6c3fb42cb889a) (w 0x18c02e864e8b7b 0x8ae115801280c7 0x4a041c0830025 0x6ec04541cd839a)) (q (w 0x120e24180128117 0x4a044c0890025 0x11fc00941cb8396 0x1216242801288ff) (w 0x4a0fdc1fb0025 0x6d400941e583ca 0x4be0978012836b 0x83a099c1330025))) (q (q (w 0x6ec104420f8376 0x4e60dd81388413 0x4a112c2250025 0x1b9400945c58dc2) (w 0x145e28b80128b93 0x4a2e5c6550025 0x6ec40945cd8eee 0x94612880128ba7)) (q (w 0x4a20ac1bb0829 0x6ec15845d58d0a 0x176e0dd86a68563 0x4a190c1bb0641) (w 0x1bfc00945dd8dda 0x4de09b80128bbf 0x17621f7c3ef0025 0x6ec2b145d98376)))) (q (q (q (w 0x100e20180128ac7 0x4a14fc1bb053d 0x1ec009418f831e 0x17860dd86f480f7) (w 0xb3a009c2390025 0x6ec04642398376 0x6ee0bf862e811b 0x16f40e284fb03e1)) (q (w 0x6a0f8c49f0fee 0x7c42b8820b06b2 0x73200dc62502a6 0x15042808157024e) (w 0x2a41478063077e 0x117c3e98419064e 0x134c01c844d08ba 0x444130855b09a2))) (q (q (w 0x4fc1ac860f0efe 0x12c411085e701f6 0x68c0b380ab0036 0x122424f85ab0a86) (w 0x6e312862107aa 0x134413084db0be5 0x127c3bf864f08ba 0xe41ac860e8073)) (q (w 0x104409b40398c4a 0x134422d84b5103e 0x13ac0ee851f0f3a 0x83c10680a1014e) (w 0x16ac0a980390036 0x1e7a00dc0ab093e 0x87c0ed4039835e 0xe82088c46d00e6))))) (q (q (q (q (w 0x1d642a486db05ee 0x55e24f872e826f 0xf9c1e881df09ad 0x11741948795084e) (w 0xa6c251832708c2 0x76e3c884f282cf 0x6ac0eec4dd0c89 0x2034109832c83bf)) (q (w 0x7c620787bf0152 0xdb400887090ca5 0x132a107c7db06f2 0x34373800704e2) (w 0xdb41bc820f0fde 0x1a107c3090fb6 0x642e08771101a 0xcaa109c5bb050a))) (q (q (w 0x1332110c49f089e 0x7c2167c49f096a 0x7c622c8465036e 0x17dc30981170c71) (w 0x1bc39e42f78b66 0xa3c1dc874880df 0xee62b4858a8743 0x5ac11780cd01b5)) (q (w 0x75c06e86b2819b 0xb5c3c440db835e 0xfac1d540dd8fee 0x2e20ebc27d0812) (w 0xb0a1dfc0410136 0x4e203ac07d00ea 0x13943ad8021030e 0x12ac22a84570ee2)))) (q (q (q (w 0xfac1c182bc80fb 0xf9e401862e87a3 0x1f2c2f5440f82fe 0x1c9c2b6442783d6) (w 0xe42227c7e302e6 0xfac11c445985ae 0xb5c17884288473 0x113c3f1830b08db)) (q (w 0xb9421442398472 0xfcc33c82b905b2 0xc2c23082810902 0x113c3f181730e4e) (w 0xfce0d583e685b3 0x173211cc2d90471 0xc2c227823908da 0xf743e742398fc6))) (q (q (w 0xad4020827085b3 0x1342ed43dd857a 0x9c430582750572 0xa042e287e302e6) (w 0xfac24082390506 0x1714103807c889f 0xa041f582390902 0x4fc04a84ec80fb)) (q (w 0x109c2f5850d035e 0x164426e85fb03d6 0x18dc03480b301c6 0x87c1f382370c76) (w 0x17ea059c58b0c8a 0x2cc2e840e389ba 0x2cc10080e28167 0xa7403e86370c8a))))))) (q (q (q (q (q (q (w 0xb6415c835f06e6 0x17142278041001a 0x45416b86a10b5e 0xfac1ee82f105fa) (w 0x1f8c24082390506 0x114a03ec1730502 0xab410087210b26 0x341b982fd062a)) (q (w 0xa0c1ee82f105ae 0x4540b987e30902 0xa0402083eb0472 0xcf40bf40b380fa) (w 0x143432481d8846f 0x163c09f846b012a 0x17dc0f580e10bd2 0x18cc2c4821f09b6))) (q (q (w 0x8dc31485cf08a6 0xc4016848b0166 0xae41af8373053a 0xab4020800d05b2) (w 0x1a8403485af062a 0xbc417e811505ae 0x120414183eb07ba 0x171403e81730fc6)) (q (w 0x1052016c2810472 0x9d415c8391009a 0xbf40168271059a 0xa0c1f583dd05ae) (w 0x8e42e285af022a 0xa0424081730fc6 0x5c4203855c805b 0x10bc26640418722)))) (q (q (q (w 0x1f40b0867680fb 0x5c027822d08aa 0x104185835d0d42 0xb5c17e82ff05e2) (w 0xb414082b9056a 0x18412540b387d6 0x186185835d0d42 0xaac1fc841d0722)) (q (w 0xc940d580e18e0e 0x4561ca80b30902 0xa0408086430081 0x4e2080c7ef07d6) (w 0x12942cc8021034e 0x520b8c3eb0b82 0x11cc39a83210816 0x40439081710722))) (q (q (w 0xb414081730e9e 0x4540bf839507d6 0x4561bd82b6802b 0x454059848101c1) (w 0xba421f4015802a 0x22c09c801102be 0xeac3508019030e 0x120422a84570ee2)) (q (w 0xbf41f5802d0502 0x3862d0837909c2 0x1ae400c801104e1 0x4560b983a507f2) (w 0x10fa0b8c2fd05bd 0x13c02dc39f00b6 0x2084016817302e2 0x45414083eb05fa))))) (q (q (q (q (w 0x1684270837901c2 0x1a82070c0b3002a 0xa040248017053e 0x542d080e10093) (w 0xc84335401587d6 0xb43a783eb0092 0x17433540e1802a 0x10bc167405d8e9e)) (q (w 0xb340108115875e 0x38415e845900ba 0x543a7820f0202 0x561f5828102e6) (w 0x841e881150579 0x1d3c1f58281002e 0x5c190864e802f 0x5e184874f005a))) (q (q (w 0x86160841d0555 0x10ec09c815f0b51 0xacc024870705d2 0xfac14085ed0556) (w 0x10202ec0170166 0x17414b82a100c2 0x1204059802107d6 0x18bc0d58017002a)) (q (w 0x13a00ac017002a 0x1c1c174805b05be 0x17b415582b30092 0x543b883f909de) (w 0xfac016828102e6 0x5640180170166 0x10c0eb85a10721 0x1a8432085e108c2)))) (q (q (q (w 0x5400185630bb2 0xfac01682810902 0xc34169808a8007 0xc18c80c908c2) (w 0xfac01682810902 0x10c3e6800c8007 0xc2c2e9827303ae 0xc64218870d08c2)) (q (w 0xfac140848102e6 0xbc410b40158006 0xc3421485d304e6 0x5e1f5828102e6) (w 0x8600682f10531 0x1aa417f8161009d 0x9c413a82b9056a 0x5cc00b86a100f2))) (q (q (w 0xe1c1ba8021005a 0xa041f58003002a 0x5c02483d0802f 0xa04001801506ea) (w 0x1754163400387d6 0x161423084290042 0x5cc043827b0d42 0xc2ef83eb0902)) (q (w 0xbf402040158502 0xb1c13982b50bba 0xfac0b982710586 0x5414080030bbe) (w 0x8417c8028802b 0x175423085ca802f 0xa0400b80148043 0x561f580030042)))))) (q (q (q (q (q (w 0xfac35081cb075d 0x5418582810006 0x1154014835d00fa 0x5cc1f58021059a) (w 0xa0400185dd0bbe 0x18e200bc0150616 0x72c35440218b26 0x5418586a1002e)) (q (w 0x10a2001c3eb0006 0x4aa00ac30d0616 0x5e22d84b503ae 0x18da014c03103c1) (w 0x138c31d403189ba 0x145a020c13b027e 0x12043d84043884a 0x126415385868093))) (q (q (w 0x145a027c4970592 0x159c283405b8ace 0x17617c840d0d1e 0x1862a584210b69) (w 0x44168800d0b19 0xbf424f850f0d36 0x1f60f1807988ee 0xdec1cd82670a21)) (q (w 0x21c2878554810f 0x326100826c8167 0x2cc070c25d03c5 0x101c17a819e8167) (w 0x16fc080c20b05e6 0x2cc05581cf1006 0x11ec080411588f6 0x1414684128203)))) (q (q (q (w 0x2ac0e7810082bf 0x21c0af80b30952 0x21e08a807d0582 0x151a059c4770561) (w 0x1832080c5a3092e 0x21c3168231048a 0x45640183f30b7e 0x7a4254834d0661)) (q (w 0x38408a807d02bf 0x38434380b281c3 0x2ce0fb8087810e 0x183a070c1f504d9) (w 0x7e4059857108f2 0xd5a08ac07d010e 0x45608a808706f6 0x58625982790af5))) (q (q (w 0x1f4059808703f2 0x4bc136407d822a 0x2ce0b785b6810f 0x45604b809b0c15) (w 0x189207fc0ff0165 0x7f4136412f8006 0xfe01f826c82df 0x3420b8c4d90a9d)) (q (w 0x4020cfc4e901b6 0xfc413641018d6a 0x1454324819e8397 0x14a41e2419f8a1a) (w 0xf6c25e841b0b8e 0xf6c363812a83c3 0x14a420d82cf0e52 0xf9418941e38b66))))) (q (q (q (q (w 0x18dc2d98249048e 0x1e5400b41e9892e 0x78c2d983db03c2 0x7a4267845b089a) (w 0x132200bc41b093a 0x78624e82410536 0x111c34183a10775 0x123415b824303a6)) (q (w 0x74e29e8519027e 0x17dc24f805705ed 0xadc25d85b303a6 0x78e0d1818a83a7) (w 0x15ea078c0f301e1 0x1792079c58b01ea 0xd0c28240f588f6 0x9bc0b982be83d3))) (q (q (w 0x9bc311854503d2 0xf341a880b282e7 0x147c401860b064a 0x147a0f4c26f041e) (w 0x200c305828706a2 0xe2c08281b083eb 0x127c0fa828d0612 0x200c30581e904de)) (q (w 0x9bc09084e30156 0x2fc2178254820b 0x128c37483c9073e 0x159409180b3021e) (w 0x48438f8275020a 0xd6405940bf84de 0x200c30580bf07b6 0x2fe0f4850504de)))) (q (q (q (w 0x416263854d02e6 0x10841cf8263074d 0x9bc08286e70f3a 0x5ce0b980b2820b) (w 0x41417982d10dae 0x1b3c14380bf04de 0x41605f854504de 0xcdc2df849702e5)) (q (w 0x2fc2a281050a3e 0xd6428240bf84de 0x170c1c481250166 0x1364401860b04de) (w 0x200c30580bf0a9e 0x41629c8413017f 0x4140d586070a89 0x6ac29c41738a72))) (q (q (w 0x10ac26f860a8363 0x5cc29b82690a9e 0x6c42a28539017e 0x2fc07a853882e7) (w 0xfdc13641b184ea 0xd340d8869883d3 0x41416182cd058e 0x4120d8c1730a3e)) (q (w 0x121403d4105801e 0x45e092811680f7 0x13ea06ac48d01a9 0x12340ec4125893e) (w 0x26188800883b3 0x14ba01cc4710071 0xa141e841f5893e 0x7f61fd838e83f3)))))))))) (q (q (q (q (w 0x1ba100c44b04ad 0xfac10941118222 0x85e10284268427 0x402021c4c10085) (w 0x81c13641018902 0x6860d0826c840f 0x9b20d3c1a704d9 0xf7c136422d87da)) (q (w 0x6a60d4826c8463 0x9b20cec19d04d9 0x114136404d809a 0x7be0f7826c808b) (w 0x9b20a3c14704d9 0x4c4136412d825a 0x7ee0fd826c8263 0x53a0b1c16304d9))) (q (q (w 0x54c0a5414f82a6 0x5360a9814c8297 0x6b209cc1530271 0x54c10641ad82a6) (w 0x82e0a9820a841b 0x182a0a9c1530411 0xb1c16281b10856 0x5cc08282c3059a)) (q (w 0x6c626c81738a72 0xc62104c49f0add 0x120435e808b011a 0x120c04383b08117) (w 0x8de401860a811b 0x4e211cc4db0c15 0x13941d88187830e 0x61c1d5424188ea)))) (w 0x1878762 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51177630760659505729110241412768743430),(1,1745097),(3,119860593524869),(4,8486470661089399333011),(6,119860593524871),(8,119860593524883),(9,15503564852),(10,117112150016204),(11,127008626974816),(13,5030607102133695948171804217253913),(16,1135030264285569120),(17,1098999269653364869),(19,128450951049373550557331463),(20,9076694405056833142919),(22,14295834777),(23,1108003719927357575),(24,1117015861279785025),(25,1892487),(28,11363577188362450542621),(31,84121834545192),(32,1116958681976872999),(33,626467785730337810705343070260),(34,84121834528808),(36,117112082899092),(38,110511187370024),(39,136903896260808),(43,1139545958608511138),(45,626473226818989381561429016628),(46,76473782570660371841171613),(47,837758051981418645),(48,8043748803870394491042),(49,14429626515),(50,1769972931565568044),(51,7748474768760792842387),(55,8322211925),(58,7563894739682481840262),(60,139103322169545),(61,959370085729984564),(62,139103321989175),(65,117108257234996),(66,990910129816969349),(67,11073388584),(68,117107988668468),(69,37388898626941476976603834836092747829),(70,1044959371517657128),(73,1121517267924459668),(79,135254359924883),(81,9150553421901131186296),(82,968389381894627487),(86,11400231966485950660616),(89,15436374040),(95,108311694327940),(96,1139531116677685405),(98,544759813907196506535418372228),(100,12953264168),(101,539799589239986660098893299854),(102,477897147109524877472645136524),(106,11437526295343385714710),(108,116556353404993),(109,93696104699462275607814171),(110,123708817023129),(112,12952436776),(113,1116998269093740641),(120,1008893187613794337),(121,9150287705672744706081),(122,139103389163716),(125,1013416031648350367),(126,1107991622078161053),(127,13490216984),(128,68010121093121211617968230),(130,89619191332988),(136,26297272802364132197392413),(138,9150553418602596302968),(139,139101711376572),(140,16980336853),(141,11437373174605322559519),(142,26296534901074886576562205),(145,12886237208),(146,126458535796936),(149,1008926177124515936),(150,11611185192),(151,136352931709012),(152,11074052136),(153,11611185204),(155,9150598480987753259128),(156,774709854475821097),(160,2150190453584401461496005454520324),(161,11437445232199360462895),(163,127005338427432),(164,127006546518178),(165,819750800901324841),(166,1035923583015108649),(167,1035927981061619753),(168,1035927981531652230),(169,1116998272918396969),(170,15680655811084628074534),(171,118211795796118),(173,2109551357672841624852033526038545),(174,16711868629),(175,116561655562361),(176,136352864862293),(177,8560081975006121230376),(178,9150292209824074612856),(179,127008023109833),(182,1098996520873787525),(183,16710533160),(184,8264798944243613671545),(185,80273342496892),(186,102266259734690),(190,1099002567047127213),(191,14362288214),(192,1044942877569163397),(195,73753035303663857673084969),(196,1044949475578585250),(198,75868876875959185482023074),(199,138546787024920),(202,1139545962031317154),(206,11879702568),(207,420608613493348021315209816303284129079316),(208,11879686184),(211,12953460776),(212,11879456808),(213,2072663),(214,7084346957107567919145),(216,657599221734514785),(217,118210788843673),(218,12550823988),(219,12013690932),(220,127558852731087),(221,16644751446),(222,139103321989303),(223,11474726029915203174432),(224,2352920464969080453205648971374612),(225,126457260597391),(226,123708548587673),(227,106115691282553),(228,113810997526687),(229,16712015912),(230,9002857882567748780084),(232,1396149973036613654),(233,566271899935367665310888938300146593374239),(235,134155586871497),(236,11437526291494960676886),(237,614084758264845706201608011896),(238,1135043453593067585),(239,1116958684795822145),(240,15503909065),(241,8707732500884695056524),(242,12282175540),(243,123158725075031),(244,15638011944),(246,127008694264009),(247,12282175528),(248,532375879525924735474849742900),(249,15385435801578570661908),(250,118209044037791),(251,12953264180),(252,119860257423493),(253,10268082216),(254,490934144717930540),(255,16711360564),(256,134705611202760),(257,123708548309145),(259,16711360552),(260,968362990125498500),(261,1116992773346992169),(262,1116998272919207977),(263,123709488275657),(264,126035017979635242799349786),(265,8302003220352370655365),(266,1139532216055480416),(267,762629400515857357678808834068),(272,15973671062),(273,16980238519),(274,851275997957562420),(275,127557308883089),(276,1117009269243183129),(277,106115557072948),(278,1908776),(280,15638257704),(282,139103792021668),(283,80273342496888),(284,9150242659781672149057),(285,1139514621855809693),(286,11363577191111229612061),(288,75264192578182144141467689),(294,105015642783906),(295,105014904504479),(296,7859209280796557885492),(303,16980082781),(306,1099008066618687525),(308,1139534415213011140),(309,93091900341327161687711773),(314,124804368744580),(316,136352864313369),(317,959379434061930644),(330,968387732828315801),(336,9150598491986426708088),(337,1040449725516685447),(338,963883583378350214),(340,1044958822098403501),(357,138004548583588),(359,15973703895),(362,116561655931021),(373,2352969983477604496554597858672669),(375,136354475868247),(384,15100747921),(386,574474001627545014367587459225),(397,9298127371192272715900),(399,1013430326977372313),(401,118211594469526),(404,14430027926),(407,118210990121095),(413,138552828133500),(415,1117010369560707136),(421,136353669718041),(426,136352864411673),(429,14430118095),(432,1103502869683200157),(449,119860794826885),(450,109961364316247),(453,135254360367302),(454,2231322579062277784231813463719958),(459,118211594346649),(468,2150128559605231334346751075393563),(471,129757942939812),(474,1008916275814727765),(476,1117010369560412188),(478,1787965337157812228),(479,7933005263191407755399),(480,869283249036984348),(481,130857454665901),(483,963886878691368984),(485,589329584920792348176835461254),(487,127007083511974),(489,14429659283),(492,8265109703064537825376),(496,1783483730447679532),(499,14362280022),(503,127558516842548),(506,2040009),(510,1035932929870848134),(511,127008023060646),(512,334876068919156803800873584888181255454854),(513,1013430326977044532),(514,9150598490336890814584),(519,1753174),(527,9076843046387410395302),(533,16980582615),(538,9298172439627965259929),(539,118211393142934),(545,1139541563179376841),(546,9335169515514951745656),(548,14429905043),(563,15101173920),(569,14698602646),(571,16980386011),(572,136353669521433),(575,16980549684),(577,2007092),(579,118211795673241),(583,117661972889721),(585,123708548587679),(587,2040039),(589,2039991),(594,13758963888),(600,12953509940),(604,74357940935341591244529842),(606,1892550),(610,76171403447234030657413276),(617,1949886),(618,136904768676053),(625,1892518),(627,11437445230550093045801),(628,3514653),(629,12282331298),(632,1008906932113375296),(634,93695551328666361425813529),(635,16778797239),(636,108202919607636518030991401),(638,3449129),(639,3481897),(641,16980385997),(642,900800198816596040),(644,7933005284632488460420),(647,16980304079),(648,16980345020),(651,1139514621251829812),(654,136352864329753),(655,954843394345042004),(659,15975740591099454292000),(660,127006546469026),(661,8486515700933963866272),(662,3449161),(664,139102651039951),(665,119861063303365),(667,864771401797632064),(669,3383655),(671,93998336402091954316001318),(673,135252883636386),(674,963850593599782998),(676,9150598491985956544632),(677,8043748802220925706402),(678,684627416702812184),(679,1008886589873487968),(680,3416445),(681,1139545960420647074),(683,15503843518),(684,93696104744499372399779865),(688,1135023664531472505),(691,1126035162612236463),(700,127008761258182),(703,1135026966690889852),(705,1139523417948831901),(706,1098998719897116820),(714,130306557878434),(715,7084207323526202368121),(716,1044947826982265005),(717,8264848494286016135264),(718,1139547059529613432),(721,1117012568181407864),(722,968391031631978653),(723,14698422455),(726,1008890435613491240),(728,9261337509270817980578),(732,89464311009554755215458329),(734,1013428127551463577),(736,13758963876),(739,127007955992776),(740,968391031027605556),(746,1044959371853865012),(747,130857454805197),(759,130855843791021),(764,114363102265517),(767,9335160492370966266014),(768,15101296847),(770,16510574782),(771,139102650900642),(773,1116972980930379896),(778,8265100695865148883040),(803,123159665344633),(804,3383607),(805,16980402364),(807,14430126230),(808,118211594150041),(809,118211393167510),(811,84120693112872),(812,139104798736604),(813,114362699792520),(815,1135017065582633045),(817,15101296841),(820,136905708339413),(821,14430150806),(822,2548021),(824,16779108542),(826,7084410014100092149918),(829,14430126215),(831,1044962122311327951),(832,139104597409980),(833,108202698242201285109932073),(837,1044947826982305928),(838,3416373),(842,725165861937872960),(846,123709018071193),(847,1008890437224366120),(849,1108003719121936531),(850,1121512861085368344),(853,1139538262832521392),(856,11363716799950899028004),(859,11437373174605322436639),(861,118211594543305),(863,93696104744499372399837215),(864,135254360367254),(865,981897982156210240),(866,16510787822),(867,130857454641328),(868,8486470657790193090694),(869,135254628819142),(870,9150553435095270719608),(872,137453383458999),(873,1044958822098567304),(874,1035942826683719814),(875,1892571),(876,15101190304),(878,127008694149296),(881,123709756711072),(885,136347764326487),(887,1117002666804437017),(889,93696104915636158239940630),(893,995412629462950021),(896,118210990170247),(898,137454927143102),(901,123709353992340),(903,7416311779893550694533),(904,11437841578103627202598),(905,127558852673712),(908,1892542),(909,2040023),(913,623995532539951397781544075412),(914,8043748802220925403286),(915,7785431311701242953865),(916,15503909071),(917,118211795820679),(918,139104597156028),(920,9335169515514481582200),(922,118210453405858),(923,1040449725382860936),(924,1117012568382709880),(925,123709353623709),(928,2109531549725444853037173026586632),(930,8560226111637156855941),(933,118210990366855),(934,16980287693),(938,1076486768202145926),(943,16980590812),(945,127557309145264),(948,139102986404013),(950,135254359851155),(952,135805256892580),(959,15101141152),(962,1121517267790217349),(965,123709823361177),(967,120960574963860),(968,990909029500035205),(971,2048231),(972,118211795476633),(973,2072796),(974,1695934),(985,127008023134415),(986,1044947826982289544),(987,1044947826981798021),(992,136905574121687),(997,11363757332347545362452),(1001,16846086279),(1003,123709353992352),(1008,123708548259973),(1010,2072764),(1011,120960977617050),(1012,15101296845),(1015,118211795869897),(1019,123709018349721),(1021,16712007893),(1022,135254628819079),(1024,9187469458837173674137),(1025,249),(1026,2072669),(1029,74357424376962983069810822),(1030,135254628819094),(1034,7932955736241568268438),(1043,14698602694),(1044,118210789040281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612836,get4 s2612836 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612836 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x14da122c1f70b2d 0x9260b984db0192 0x8240c383db0165 0x2ac13a80bf0902) (w 0x1412124c5450492 0x92612480030682 0x9120a5c1910295 0x232122c1730492)) (q (w 0x10bc1cf408d845a 0x1ca408783af0796 0x2cc09183ff07b6 0x1514104811f0242) (w 0x2fc0d8854f066e 0x91428f80ab04ea 0x2cc103860a8167 0xfa40c381fe8243))) (q (q (w 0x182c13a80bf08ea 0x902059c1210166 0xd44305412187d2 0x153413a80bf0242) (w 0x71c26841238166 0x5a40b984db0a6e 0xec422684750c16 0x8b4104811f0ee2)) (q (w 0x47e0918275017e 0x47c28f81cb09a9 0x48613a80bf0242 0x48e09081b10c15) (w 0x5a60b981210471 0xc2405987b30115 0x147c091854f017e 0x127c200408b823e)))) (q (q (q (w 0x14dc045820f0612 0x147c091854f02d2 0x182a045c0b3023e 0x153405fc803068a) (w 0x22e04585450166 0xd6428f820f0a09 0x8dc059854d06a2 0x5cc11b8171023f)) (q (w 0x48c05f85448247 0xcaa059c0b30a9a 0xcaa05fc3ad08aa 0xa1405180bf0896) (w 0x6740ba40bf875e 0x1c9430c41238342 0x5a616482c10b7e 0xaea0b8c21b0f95))) (q (q (w 0xeba0b9c04d03d2 0x11020c3c409050e 0xbec20481a7045a 0x61400e8138833b) (w 0xbec20483b305c2 0x61637d8790803b 0x184c1a285a50c51 0x6c61a8861f06b2)) (q (w 0x61441383750189 0x6c409540c58fde 0x18a430987ef018a 0xd441a283590c3e) (w 0x5c2fb41858b66 0x15d2104c4db0363 0x33210dc185005a 0x30c033405580aa))))) (q (q (q (q (w 0x19c091844080cf 0xb741ec80b30622 0xa7415e807504fe 0x1342d9868b05f2) (w 0x152c351406783d2 0x16cc1ec80b308e6 0xe0c0b940c3893e 0x6fc06b40cd8a96)) (q (w 0x2c407880c701aa 0x65c0d4812303f6 0x23c00f802502c6 0x9621982ce803f) (w 0xaf4012813102c5 0x163c2f48243003e 0xc3c2398651013a 0x166c2d680c3019a))) (q (q (w 0x19c0f4804d0b66 0x6142ba821b0c8e 0x5cc178812a803f 0x7c04d829d08e6) (w 0x191c0c2857500ce 0x1c9c32d401f8436 0x152c35d82f10d46 0x9624f85b30256)) (q (w 0x134420c823f0719 0x17a41ea813f059e 0xa6c047809d0c66 0x209c23984b5051e) (w 0x11c0fc40b1893e 0x63a023c0b107b2 0x136c112842d0d02 0xf0434a8153057a)))) (q (q (q (w 0x108c2a780b904fe 0x88422883110e4e 0x127c25480cf0656 0xa7403a804705f2) (w 0x1d60e785750b66 0x8205cc4db0c71 0x17a4010c1eb0b06 0xca42ba85b300ea)) (q (w 0x7c0588025008e 0x86c32381850aea 0x114423081d6803f 0x11c24f832d00eb) (w 0x840a7404780ce 0x19c023829d0536 0xc3c09540218b66 0x1c12023c651052a))) (q (q (w 0x2740a883fd0846 0x11cc25a802f0536 0x84012830f104e 0x86c323849f003e) (w 0x19d200fc1850aea 0x5c04e867106c2 0xdd423984b50b0a 0x5e03f8799024a)) (q (w 0x1ecc1cb83fd09a5 0xbc00b812b0842 0x5b200bc49f0612 0xcac3d983d90402) (w 0x18a403f849f0612 0x492010c61f0aea 0x5c010812b09c6 0x12430f85750c52)))))) (q (q (q (q (q (w 0x15d4314807f0612 0x184c0f3834d0c3e 0x18da00bc185003e 0x5e00b801f9006) (w 0x4aa010c3f50c6d 0x11cc2d9854b086e 0x14343248558804b 0x860108612805f)) (q (w 0x18e4298874d0255 0x181a024c30909b6 0xcaa033c5f70b66 0x206391808107b2) (w 0xc24092804900ce 0x19a431b82ef0c52 0x19e24083b7002e 0x125424f82ef0c51))) (q (q (w 0x19e15680670187 0xc7205cc0b90361 0x185405c847d042a 0x19c31987b30546) (w 0x18dc17786290612 0x19e15680c30cd2 0x19e033802d0c25 0xb424081250101)) (q (w 0x82400b8309093e 0x11cc29940818c72 0x85418c802307b2 0xc24040847d0a1e) (w 0x18a401681e68103 0x18da040c0810173 0x19e040806707d2 0x18da040c0b90c6d)))) (q (q (q (w 0x110a05cc4970412 0x2e431c83e30836 0x184c05881670256 0x125c31b8647069a) (w 0x1cb205cc0670c3e 0xf5423d81d303e6 0x55428940c3835e 0x11a4061863904d6)) (q (w 0x1cc09f861307aa 0x9aa061c5f703ee 0x76431c85190d1a 0x16cc012808f0c0e) (w 0x163c03a8650818f 0x17dc0fb80c70186 0x30e319813f0c26 0x11e3288075008d))) (q (q (w 0x1cb417c840d00b5 0x16e23f84af0b66 0x8f402d850f0255 0x136c31c81d30d1a) (w 0xf5406180470b1e 0x184c058849f0c66 0xe5c23080f4808f 0x9420684c305b6)) (q (w 0x18e423d84af013a 0x17a427885e909b6 0x191c1a68613008e 0x19c30f80170b12) (w 0x1c12023c01f0172 0x1a0c20c84470e22 0x1244324853b09f2 0x1edc284405b827e))))) (q (q (q (q (w 0x184c1888727004a 0xd3432880990366 0x16cc10386370c8e 0x18da033c315008e) (w 0x19c0e581e9076a 0x1e640404067808e 0x1d62c780670c3e 0x1d4040c1cb0ff5)) (q (w 0x163c033861f008e 0x1d6040863680cf 0x136c02481190c71 0x1722024c1e70c52) (w 0x12403a40818516 0x18ca024c047005a 0x75431b8491092e 0x6bc286864901aa))) (q (q (w 0x2742f4823d0486 0x7a43554075811e 0x940cb84db0c72 0x17a430982430382) (w 0x1d434f81ef069a 0x3b4023847100e6 0x187c00b858900ce 0x11c0fd40178092)) (q (w 0x191c34f4017802e 0x5e0238049002e 0x5c2fb80470191 0x184c1ac801e802f) (w 0x7e00180170aea 0x187c1a8834f0041 0x5e00b8575003e 0x7e13e83eb0f69)))) (q (q (q (w 0x3f2010c49f00ad 0xb5c2b34025893e 0x103439684c30a2e 0x652023c47f095e) (w 0xddc06085ff06c2 0xd242f94049893e 0x843cd837300af 0x1d3402b40678fca)) (q (w 0x8428780670d86 0x2c08240578fca 0x15c0bf4067800a 0x136403384df0356) (w 0xd2400b4057802e 0x2c61a9861a80eb 0x2c205cc09b0655 0x136403a86270006))) (q (q (w 0x110202bc01700ae 0xd6c21f40758b2a 0xc6c32740b18842 0x30e22d82348183) (w 0x31e1188147083d 0x1c0068011023d 0x1e6c066c37f06de 0x5fc02b80cf8a1e)) (q (w 0x1da427540d58356 0x3c6325823481af 0x9a41bd86010a65 0x68422040f588ee) (w 0x36207ec22d0816 0x36606a84db0cbe 0x3642f9834d0be1 0x416179843481b3))))))) (q (q (q (q (q (q (w 0x46624f867b1015 0x2ca095c3510ad5 0x4c61e987e1065e 0x158206cc05701b2) (w 0x51e06c80d509b6 0x3640a3812b0be5 0xcec26d833e81b3 0x36606a84a901b2)) (q (w 0xc2406080af02d9 0x3041ac857c8183 0x1b6433582010c36 0x36410783090232) (w 0x2ca060c0d500ae 0x19ec1e980af02da 0x2be36c866b0612 0x17c405783590ad5))) (q (q (w 0x46410080c109b6 0x36402b8309041e 0x3041a0817e8183 0x4ae22586c48183) (w 0x35426d80c10c35 0x51c06085f0828f 0x15fa060c0d90006 0x3661ed87290bae)) (q (w 0xa9417281910b61 0xcc25e84e301b2 0x1e5c03386d707b6 0x35402b841b09a6) (w 0x133206cc4db0182 0xf8c36e83c3031a 0x136c03380d905fa 0x30424e841b00ae)))) (q (q (q (w 0x3661ed85d680cf 0x19c20d86d70d86 0x6320a3c0c100ae 0x53e20d87130786) (w 0x1e5c0a382f307b6 0x19c2cf80c100ae 0x4d414482ca80cf 0xba408c40c1882e)) (q (w 0x4d6184838b09a6 0x1c008800d0115 0x19c064815e828f 0x16f409281468193) (w 0x82a0a9c0dd02a3 0x12d40a341558952 0x59e24f879d09a2 0x15c033815102a9))) (q (q (w 0x3740aa41518192 0x324033805702a2 0xbcc2fc40c9891e 0x3240fb815e81bb) (w 0x98c2f740c980ce 0x14ac0e386d50842 0xe2c09a867b0232 0x19c02b849f0612)) (q (w 0xe140bf41358192 0xc7c0a34151826a 0xe140a3c10f0fae 0x5fc06480670f3a) (w 0x51a0aac057026a 0x71c0a881a301ba 0x324033805702aa 0x51e1b6839c8193))))) (q (q (q (q (w 0x5fc06481f70709 0x2ca064c067026a 0x1e008800d000e 0x10f2006c7190191) (w 0x4600382fb0822 0x441798261073d 0x19c00681c70346 0x32420d80570dae)) (q (w 0x4603381eb001b 0x91c3ce819d000d 0x19c02b800d0b4e 0x14005808a8193) (w 0x29c0148322826b 0x4d427580c10116 0x1b44004845d08be 0x91c3ce80070942))) (q (q (w 0x440af40098b4e 0xde4143801c8023 0x4d200ec45b089a 0x7427b40c1801e) (w 0x91c3ce80070962 0x3400880c90b4e 0xe2006c05700ce 0x1f5c0034011843e)) (q (w 0xbcc1b68006803b 0x43c3fb87d70736 0x1b64371801c8073 0x15c3bf800c803b) (w 0x166413081668193 0x4d60f480c10e6a 0x5460bf8345078d 0x68c0aac3eb0551)))) (q (q (q (w 0x15c00680c10e6a 0x324087815100ce 0x34001805700ce 0x32603380e10183) (w 0xe4c25a826109a1 0x3fc39a83eb0b32 0x35424f82fd0732 0x15c006877f0216)) (q (w 0x3542b040ff80ce 0x35603380c103ee 0x3fc06a83510035 0x15c06484a903c2) (w 0x3040fb8151001a 0x36006800300ce 0x6e01f80450115 0x11743e98755064d))) (q (q (w 0xfe24f84d109a6 0x4140848467000d 0x18140034045824a 0x47a033c79d00af) (w 0x22e00780050016 0x143c024805d000d 0x1a024c49f095e 0x17614a809908e6)) (q (w 0x8ec003837701ad 0x1a04cc50f0b06 0x22c1c0837100c2 0x4d43bf40618cc6) (w 0x19fc17d80068117 0x1b5c3cb845b029e 0xb3c0dc80068183 0xb3c00340c98836)))))) (q (q (q (q (q (w 0x322023c50f008e 0xa3c02d40c98d8e 0x127c195832908ba 0x53202dc6f3011e) (w 0x1ecc00340d58326 0x12e206bc45d096a 0xac06a40ff836a 0x138c019814a8057)) (q (w 0x19e24f80668067 0x1f9402384230a2d 0x3640034047893e 0x12c206ac41b0dae) (w 0x2c05940098012 0x2c2002c00f000a 0x133425b8123045a 0x83c18481190842))) (q (q (w 0x302005c005093e 0x2c007c0050462 0x2c6240816c8017 0x154a060c22d0ec5) (w 0x77206cc005093e 0x9ec2d14105900a 0x1cac35d80c503b6 0x1e3a062c0050612)) (q (w 0x264024411f80fe 0x1c6c0824049800a 0x13e331804e8133 0x180402787e9000d) (w 0xbec06b8796809f 0x35e30083990232 0x1894107830906c6 0x41604c88030c6e)))) (q (q (q (w 0x414091c06102c1 0x1e2c40180990c6e 0x200c1b180990c6e 0x11dc3008006820b) (w 0x83c06b41358a06 0x19141b586250612 0x18dc082858b026a 0x2661b188030132)) (q (w 0x49206bc1ef0bd5 0xbf417d80070dae 0x17f2082c3990c02 0x4d62f985f706ca) (w 0x15ec31b800306a9 0x8cc12f414b9006 0x52c31283670b16 0x26440185fb0c6e))) (q (q (w 0xb9c02983028297 0x3f421c818b030e 0x69c117840b025a 0x140628735045a) (w 0xd9431283690b16 0xd8c31b814b0c8a 0x14e40180990bf6 0x55c22f80290d91)) (q (w 0x91c36684f70292 0x31424f80850416 0x14c04c85fb000a 0xd9431283690b16) (w 0xd8c31b814b0c8a 0x6f42f540299006 0xd8c082405380fa 0x1ca406a40298052))))) (q (q (q (q (w 0x8c08a832a80fb 0x11742c583670c4a 0x101c3af82330cb2 0x17ec1b1847b0a22) (w 0x18dc04c80290c8a 0x162c184811e8047 0x8c1b283690c4a 0x8e01483630c6e)) (q (w 0xa408783630735 0x8e01180990bf6 0x1e1403b80b90241 0xd9c2f983090126) (w 0x17dc24c83630b02 0xa401182050132 0x2004215813480ef 0x8c102836300ee))) (q (q (w 0x13a014c0990052 0x8e011802906c6 0xa61aa80030695 0x13e287844501b1) (w 0x1e6a03bc4dd0c8a 0x1374322850f0e62 0x13740248644810b 0x15ec01486368093)) (q (w 0x141f580748053 0x1b405687ca80eb 0xac40a406d843e 0xae0e180a508ca) (w 0x24e329880d000d 0x93204cc00502e9 0x142a140a5800a 0x2e60028528815b)))) (q (q (q (w 0x622062c00504a1 0x1412740d9800a 0x4860028734823f 0x13aa096c0050e4d) (w 0x140fa4135800a 0x10e00280428297 0x5220a6c0050391 0x140124149800a)) (q (w 0x53e002814e804b 0x11a010c0050041 0x2440364005800a 0xa40058478808f) (w 0x22c0a8c6190af6 0x82c045c0290bf6 0x55c0a4800882af 0x19b437940098bf6))) (q (q (w 0x24604880110922 0x17ac09a81a300e9 0x15ec0f6863b0122 0xbf404580530c8a) (w 0x124c2c8820f0c4a 0x14e2fd80290012 0x24401a87370c75 0x162a01ac0e9008e)) (q (w 0x42c09b404780a6 0xa42fd8009008e 0xa41be81048013 0x14e07a8028808f) (w 0x29408981a501b9 0x1b403385eb04a6 0x7404783790542 0x14c322866b020a)))))))) (q (q (q (q (q (q (q (w 0xa42c580f30452 0x54401e800904b2 0x8a200ec57b0c32 0x762bd801d008e) (w 0xba01ec02900f2 0x17ac2c881710922 0x18ec07e81350296 0xf417e864503da)) (q (w 0xa4107862500e2 0xbe00e80090af6 0x1bcc059808f0425 0x16443248701013e) (w 0x5c424880350a1a 0x83c31280710012 0xbf42c5802f0af6 0x127c01e84c50c8a))) (q (q (w 0x7401481ed0c76 0x2cc14281808013 0x4d43a5844902aa 0x741f580090bd6) (w 0xa400e80610052 0x32c01580e48013 0x129c04e880d0206 0x7641481c30892)) (q (w 0x85a014c6570011 0x12043918069033e 0xc2431d84910046 0x13c322821f024a) (w 0x243cc859101de 0xa409f858b0c6e 0xae2f5863b0bf6 0xac017c3470c49)))) (q (q (q (w 0x322015c6370c32 0xac1ed841b0172 0x17ec00481eb0bf6 0x17ec00481530057) (w 0xac08786d901aa 0x1862015c0090bf6 0x1dc3128035868e 0x65c060403d8056)) (q (w 0x8fc07b82fb05d6 0x41401f855f0726 0x11c40678301024a 0xac2c5800b0c4a) (w 0x2e004803d0c6e 0xc2410080af0231 0xf6004803d0c6e 0x8f4286864900b5))) (q (q (w 0x2c1eb803d0c4a 0xac30c858b0922 0x1dc015400b8c76 0x2c06b403d8c6e) (w 0xd431b40478012 0x11a01ac03d0c4a 0x22007c035001e 0x33c01a403d890e)) (q (w 0xb6c132815a808f 0xe4c11f859101d6 0x102c01f801d0abe 0xc04082845108c2) (w 0xf4023864f026a 0x17ac04e84a7101a 0x186431d800b07ae 0x2401a858b0432))))) (q (q (q (q (w 0xd403e802b001e 0x45a007c0030017 0x6409c401d8042 0x168c2cc85c1003e) (w 0x8fc047879d08e6 0x143432484e70de6 0xfac00e86450022 0x17ac248800f0c4a)) (q (w 0x162c2fd802903d6 0x3e31d80090016 0x142c1de80510335 0x96c0bd806507c2) (w 0x90c05e80bb028a 0x50c248821901b6 0x1d143054011835e 0x1c0402e809f05f2))) (q (q (w 0x6602681e9093e 0x148c068801101a5 0x1454346864909d2 0x1894039823d0a1a) (w 0x18fc304802300ee 0x35c2c580f90432 0x2400580190b22 0x4631b800f0c76)) (q (w 0x17404f812d003d 0x192435f85910ca2 0x1244312823d0a1a 0x2c2c5813f00ee) (w 0x6b200cc49f0012 0x1f94252804b0306 0x10342b3801f0b82 0x168c0ee8259095e)))) (q (q (q (w 0x2740b484730e72 0x127c00880190bd6 0x2c156863b001e 0xc12007c6370012) (w 0xf3c41384610e72 0x3c1f1829b0af2 0x22007c0090016 0x2e005800f0262)) (q (w 0x454007c0550159 0x1fc184832b012e 0xbc012849f020e 0x186400580090bf6) (w 0x44042800a8023 0x2d400f40118c6e 0x1db430540198012 0x1c3c2d18019077e))) (q (q (w 0x41c156816908e6 0x2c2fd849f0012 0x59400740198022 0x6404b809b022a) (w 0x17ec083849f004a 0x2a007c0090016 0x4412c86370092 0x1b642a4400f801e)) (q (w 0x2c00781090f16 0x18ba004c8030012 0x4bc28e400b8dd6 0x24007c62f0672) (w 0x6632b80118af6 0x18ba00ec333025d 0x741ca800905de 0x111200ec0090c5e)))))) (q (q (q (q (q (w 0x1012010c79b0446 0x1a74011c7d70dc6 0x7431b80258206 0x4ec01340298022) (w 0x58c1498059006e 0x4342af822d0002 0x2dc36c82a08003 0x6c1868481063a)) (q (w 0x1a4008801d0c6e 0x46c28c868d02e2 0xa42c881ab0c8a 0x2431785eb0032) (w 0x4430480008037 0x2540d7801d0c6e 0x1a3435881270a36 0x24317811b0a32))) (q (q (w 0xe7a000c5eb0032 0x5e400d80010046 0x11bc0b886b100d6 0x14640cb86450d1a) (w 0x164408d811d0356 0x2431782190052 0x18dc30c85eb0032 0x42439d4001803a)) (q (w 0x4011c58b0037 0x600e86370022 0x4013c3350c49 0x6004862f0c32) (w 0x7431b80110406 0xae00180008053 0x162c017c1090efd 0x90c01586250222)))) (q (q (q (w 0x6400080290b22 0x44004862f0bd6 0x440f7801d0c6e 0x66180855e8003) (w 0x18bc08e80298332 0x942c880010012 0x7431b80390bf6 0x18dc00880230022)) (q (w 0x1862011c5eb003a 0x8c312802b866a 0x42011c0090c5e 0xe6a01ac02303d6) (w 0x543f3831d00be 0x4d417d816b0b46 0x4401284810732 0x7431b86010046))) (q (q (w 0x1864004862f004e 0xde1bd859c802b 0x5040fe83a90421 0xabc0ac82ed027a) (w 0x154429684fd097e 0x148c292812904ee 0x56c22d84ad02fa 0x4ac0bb80dd04b6)) (q (w 0x108409a823f099a 0xa842c882e30f3a 0x4431f8609004a 0xa4410c80230942) (w 0x186401d83d70c5e 0x17ec07b80010332 0x11bc1b1858b006a 0x18ec00a80370c8a))))) (q (q (q (q (w 0x9c004801d0c6e 0x8e30c80090c5e 0x62010c0210b39 0x7431b80110046) (w 0x1e5c1ed814e8047 0x7431b802305e6 0x8c00e863701aa 0x18641be80268047)) (q (w 0x8c00a80090c5e 0x17ea00ac01d0c6e 0x18bc2f5811d038a 0x7431b80110012) (w 0x149c29a4023802a 0x9dc1ae831709a2 0x1b4c1c9830700e6 0xc1f5801f0c4a))) (q (q (w 0x162c10c80090c5e 0xe641b1864508de 0x7431b801505fa 0x8c01084a101d6) (w 0x408785fb0332 0x242c582030b22 0x7431b8011002a 0x543bf8011016e)) (q (w 0x4400c801d0c6e 0x54017801d0c6e 0x6008801d0c6e 0x292004c0c30ebd) (w 0x463ce84210786 0x600688030001 0xca00ac22d01e1 0xf6c17985570022)))) (q (q (q (w 0x53c3cb40118b8e 0x1a00cc0d505e6 0x1e36c87d7028e 0x3fa002c0010009) (w 0x23429980990002 0xe940098729018e 0x7600084830946 0x191200fc00101c1)) (q (w 0x2c2010c00d02ba 0x1401040238112 0x21c11680088043 0x3400540098002) (w 0x40b7400b8042 0x2e401800a8043 0x7ea013c00d0af5 0x45432740338002))) (q (q (w 0x41f383090102 0xde26e8016806b 0x66409f83d70e81 0x39c31d821d0076) (w 0x1b64008858b0abe 0x1c2c2d1801b0602 0x2c12180370806 0x17ec01686190106)) (q (w 0x46000832503ee 0x2c00081f701c5 0x442c88025002e 0x9c019800d006a) (w 0x4600080228017 0x182c36a80d900f5 0x19c24f867b0716 0x21c1168187003a))))))) (q (q (q (q (q (w 0x18bc00883090006 0x17ea00dc001001a 0x147400d401d803e 0x2a00dc00b0006) (w 0x83200fc00306aa 0x16e4093807b04ce 0x8fc0e8851b09fe 0x2ac0e780070f3a)) (q (w 0x2a436a8001027e 0x4641c5808f0146 0xedc24f866b0cf6 0x6c00580ab039e) (w 0x4418480030c32 0x34317801f0c6e 0x1ff406286ca800f 0x1ecc1508101063a))) (q (q (w 0x18dc003863b0946 0x120c3178309003e 0x2c1a18001001a 0x1e00680030c32) (w 0x4405080a70165 0x15ea005c4a70d82 0x3400385eb03ca 0x2c31740118002)) (q (w 0x1e00680070bd6 0xc003851d0021 0x13740c740039006 0x1e000840f000a) (w 0x342bd81f70bf5 0x1e00080070017 0x2c003800d03bd 0x118405f40078002)))) (q (q (q (w 0xc1a580068017 0x400186a4800f 0x175438080b28023 0x53402b401b8002) (w 0x120c0eb83ef023e 0x200c003401f8002 0x8e0068624800f 0x12c2008c0030022)) (q (w 0x411540258002 0xd600081cc805b 0x120a01bc001036d 0x409940398002) (w 0x11e00081e4807b 0x4a024c001031d 0x40ff40138002 0x13600081f08097))) (q (q (w 0x21a021c0010085 0x40fb404f8002 0x14600686368003 0x103a029c803004d) (w 0x44024806f000a 0xdc00d804c8093 0x1f04013401b88c6 0xde019822d0072)) (q (w 0x15cc19b80210af5 0x860088033006e 0x1d0200bc007002d 0x66407b803b043a) (w 0xfc2af858b047e 0x18641eb8301008a 0x1c6c098800d0bf6 0x4fc25d83b70006))))) (q (q (q (q (w 0xa412d40338002 0xbc1dc821d01da 0x90c35b86490a42 0xc02582030b22) (w 0xa4025802a8053 0xcc00683e7027e 0x440248021002e 0x44025833e8023)) (q (w 0xc00080170066 0x602980210092 0x1c319849700a1 0xf6c00c40078002) (w 0x1c02580010c76 0x125c0134007801a 0x600080070aee 0x5406682f30085))) (q (q (w 0x1e116804f0012 0xc31280ab0245 0x18c01a40099006 0x37c3fe80d90152) (w 0x24c1c980670036 0x41417e85c10efe 0x2ac001803904f2 0x1c116804f1006)) (q (w 0x343128009093e 0x5c40180010006 0xf4205800a800f 0xfac24f814b003e) (w 0x200c10680068013 0x1e00082590156 0x18ba005c3f5001d 0x3400588030dde)))) (q (q (q (w 0x72003c001000e 0x2e4018007001a 0x8fc20c853f09e9 0xf5c1d184d1099a) (w 0x18642c883b30596 0x55407d82d50922 0x102c01681e30c76 0x48401e80130346)) (q (w 0x342fd849f0082 0xc01c88030016 0x1e00380170002 0x3440183390c49) (w 0xc003840f0002 0x3440185ea8003 0x126c31240018002 0x1e0008003001a))) (q (q (w 0x1912005c0030045 0x34018800d000a 0x1dfc1138112800b 0x11c03083eb05fa) (w 0x9e40048001026a 0x96400280470af6 0x200c0068001000e 0xcdc023857a800b)) (q (w 0x4002840f0016 0x6ea003c0010936 0x1400180230672 0xe000849b000e) (w 0x400680250bf5 0x849b0006 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h64 h92 h111 h114 h120 h127
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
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
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2612836 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u92 Z1437 92),(R u101 (R u85 Z2745 85) 101),Z4082⟩,⟨Z500,(R u114 Z1752 114),(R u121 (R u114 Z2980 114) 121),Z500⟩,⟨Z809,(R u120 Z2057 120),Z3515,Z809⟩,⟨(R u85 Z1106 85),Z2370,Z3946,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1527,(R u127 (R u120 Z2840 120) 127),Z4117⟩,⟨Z554,Z1808,(R u127 (R u121 Z3038 121) 127),Z554⟩,⟨(R u85 (R u65 Z868 65) 85),Z2168,Z3614,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u120 Z1221 120),(R (R Z2487 u108 108) u128 128),Z3990,(R u120 Z1221 120)⟩⟩,⟨⟨Z176,Z1558,(R (R u120 Z2911 120) u128 128),Z4157⟩,⟨Z648,(R u101 Z1889 101),Z3204,Z648⟩,⟨Z946,(R u44 Z2231 44),Z3792,Z946⟩,⟨(R Z1311 u28 28),Z2620,Z4013,(R Z1311 u28 28)⟩⟩,⟨⟨(R u65 Z440 65),(R u92 Z1638 92),(R u121 Z2942 121),(R u65 Z440 65)⟩,⟨Z771,Z1957,Z3318,Z771⟩,⟨(R u92 Z1029 92),(R Z2325 u111 111),Z3916,(R u92 Z1029 92)⟩,⟨Z1393,(R u120 Z2678 120),Z4047,Z1393⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u92 Z1442 92),(R u120 (R u114 Z2791 114) 120),Z4097⟩,⟨Z505,(R u114 Z1757 114),(R u57 Z3001 57),Z505⟩,⟨Z816,(R u121 Z2093 121),Z3524,Z816⟩,⟨(R u85 Z1111 85),Z2374,Z3952,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1536,(R u127 Z2850 127),Z4124⟩,⟨Z559,Z1815,Z3052,Z559⟩,⟨Z897,(R (R Z2218 u108 108) u111 111),Z3620,Z897⟩,⟨(R u120 Z1227 120),(R u114 Z2586 114),Z3995,(R u120 Z1227 120)⟩⟩,⟨⟨Z183,(R u127 Z1588 127),(R u57 Z2929 57),Z183⟩,⟨(R Z665 u69 69),(R u101 Z1895 101),(R Z3208 u128 128),(R Z665 u69 69)⟩,⟨Z980,(R u44 Z2235 44),Z3854,Z980⟩,⟨(R u92 Z1325 92),Z2642,Z4022,(R u92 Z1325 92)⟩⟩,⟨⟨Z459,(R u92 Z1649 92),(R u57 Z2949 57),Z459⟩,⟨Z778,(R u101 Z1996 101),Z3337,Z778⟩,⟨(R u85 Z1061 85),Z2345,Z3923,(R u85 Z1061 85)⟩,⟨(R u92 Z1425 92),(R u120 (R u114 Z2684 114) 120),Z4056,(R u92 Z1425 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1470,(R u120 Z2795 120),Z4104⟩,⟨Z518,Z1773,(R u57 Z3014 57),Z518⟩,⟨Z823,(R u121 Z2106 121),Z3566,Z823⟩,⟨(R u85 Z1166 85),Z2379,Z3978,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1541,(R u120 Z2891 120),Z4131⟩,⟨(R u92 Z597 92),Z1845,(R u121 Z3137 121),(R u92 Z597 92)⟩,⟨(R u114 Z925 114),(R Z2222 u111 111),Z3668,(R u114 Z925 114)⟩,⟨(R u57 Z1242 57),(R u114 Z2591 114),Z3999,(R u57 Z1242 57)⟩⟩,⟨⟨Z258,(R u127 Z1597 127),(R u121 Z2933 121),Z258⟩,⟨Z694,(R u101 (R Z1904 u69 69) 101),(R (R u127 (R Z3260 u111 111) 127) u128 128),Z694⟩,⟨Z988,(R u44 Z2239 44),Z3874,Z988⟩,⟨(R Z1362 u28 28),Z2646,Z4031,(R Z1362 u28 28)⟩⟩,⟨⟨Z475,(R u101 (R u65 Z1698 65) 101),(R u57 Z2956 57),Z475⟩,⟨Z785,(R u120 Z2043 120),Z3437,Z785⟩,⟨(R u85 Z1066 85),Z2359,Z3929,(R u85 Z1066 85)⟩,⟨(R u92 Z1429 92),(R u114 Z2688 114),Z4067,(R u92 Z1429 92)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1512,Z2806,Z4111⟩,⟨Z545,Z1798,(R u121 Z3028 121),Z545⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z2164 u108 108),Z3574,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1199,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3984,Z1199⟩⟩,⟨⟨Z158,Z1545,(R (R u120 Z2907 120) u128 128),Z4139⟩,⟨(R Z613 u108 108),(R Z1868 u108 108),(R u121 Z3150 121),(R Z613 u108 108)⟩,⟨Z930,(R u44 Z2227 44),Z3763,Z930⟩,⟨(R u121 Z1280 121),Z2613,Z4006,(R u121 Z1280 121)⟩⟩,⟨⟨Z305,Z1606,(R u121 Z2938 121),Z305⟩,⟨Z720,(R u101 Z1934 101),(R u64 Z3276 64),Z720⟩,⟨(R Z1014 u28 28),(R u44 Z2243 44),Z3898,(R Z1014 u28 28)⟩,⟨(R Z1366 u28 28),Z2667,Z4038,(R Z1366 u28 28)⟩⟩,⟨⟨Z492,(R Z1735 u50 50),(R u121 Z2976 121),Z492⟩,⟨Z793,(R u120 Z2049 120),Z3508,Z793⟩,⟨(R u21 Z1077 21),Z2366,Z3935,(R u21 Z1077 21)⟩,⟨(R u92 Z1433 92),Z2693,Z4074,(R u92 Z1433 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u92 Z1438 92),(R u101 (R u85 Z2746 85) 101),Z4084⟩,⟨Z501,Z1753,(R u121 (R u114 Z2981 114) 121),Z501⟩,⟨Z810,Z2059,Z3517,Z810⟩,⟨(R u85 Z1107 85),Z2371,Z3949,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1530,(R u127 (R u120 Z2841 120) 127),Z4119⟩,⟨Z556,Z1811,(R u121 Z3039 121),Z556⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z2169 u108 108),Z3615,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u120 Z1223 120),Z2488,Z3992,(R u120 Z1223 120)⟩⟩,⟨⟨Z177,Z1559,(R u57 Z2918 57),Z4159⟩,⟨Z650,(R u101 Z1890 101),(R Z3205 u128 128),Z650⟩,⟨Z954,(R u44 Z2232 44),Z3810,Z954⟩,⟨(R Z1312 u28 28),Z2630,Z4014,(R Z1312 u28 28)⟩⟩,⟨⟨(R u65 Z441 65),Z1640,(R u121 Z2943 121),(R u65 Z441 65)⟩,⟨(R Z772 u111 111),Z1958,Z3321,(R Z772 u111 111)⟩,⟨Z1038,Z2329,Z3920,Z1038⟩,⟨(R u92 Z1421 92),(R u120 Z2679 120),Z4048,(R u92 Z1421 92)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u92 Z1444 92),(R u120 (R u114 Z2792 114) 120),Z4098⟩,⟨Z506,(R u114 Z1758 114),(R u57 Z3002 57),Z506⟩,⟨Z819,(R u121 Z2096 121),Z3546,Z819⟩,⟨Z1128,Z2375,Z3958,Z1128⟩⟩,⟨⟨(R u65 Z126 65),Z1537,(R u127 Z2852 127),Z4126⟩,⟨Z565,Z1817,(R (R Z3099 u108 108) u128 128),Z565⟩,⟨(R Z906 u50 50),(R (R Z2219 u108 108) u111 111),Z3632,(R Z906 u50 50)⟩,⟨(R u120 Z1228 120),(R u114 Z2588 114),Z3996,(R u120 Z1228 120)⟩⟩,⟨⟨Z185,(R u127 Z1589 127),(R u121 Z2930 121),Z185⟩,⟨(R Z669 u69 69),(R u101 Z1896 101),(R Z3210 u128 128),(R Z669 u69 69)⟩,⟨Z983,(R u44 Z2236 44),Z3861,Z983⟩,⟨(R u92 Z1328 92),Z2643,Z4023,(R u92 Z1328 92)⟩⟩,⟨⟨Z465,(R Z1656 u128 128),(R u57 Z2950 57),Z465⟩,⟨Z779,(R u101 Z1997 101),Z3339,Z779⟩,⟨(R u85 Z1062 85),Z2348,Z3925,(R u85 Z1062 85)⟩,⟨(R u92 Z1426 92),(R u120 (R u114 Z2685 114) 120),Z4062,(R u92 Z1426 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1475 85),(R u114 Z2796 114),Z4105⟩,⟨Z522,Z1774,(R u57 Z3015 57),Z522⟩,⟨Z824,(R u121 Z2109 121),Z3568,Z824⟩,⟨(R u85 Z1167 85),Z2380,Z3981,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1542,(R u120 Z2895 120),Z4134⟩,⟨(R u92 Z603 92),Z1851,(R u121 Z3138 121),(R u92 Z603 92)⟩,⟨(R u114 Z927 114),(R u44 Z2224 44),Z3708,(R u114 Z927 114)⟩,⟨(R u57 Z1245 57),(R u114 Z2592 114),Z4000,(R u57 Z1245 57)⟩⟩,⟨⟨Z287,(R u127 Z1598 127),(R u121 Z2935 121),Z287⟩,⟨Z697,(R u37 Z1912 37),(R (R u127 (R Z3261 u111 111) 127) u128 128),Z697⟩,⟨Z989,(R u44 Z2240 44),Z3875,Z989⟩,⟨(R Z1363 u28 28),Z2647,Z4032,(R Z1363 u28 28)⟩⟩,⟨⟨Z478,(R u101 (R u65 Z1703 65) 101),(R u121 Z2973 121),Z478⟩,⟨Z787,(R u120 Z2045 120),Z3452,Z787⟩,⟨(R u85 Z1069 85),Z2361,Z3930,(R u85 Z1069 85)⟩,⟨(R u92 Z1430 92),(R u114 Z2689 114),Z4068,(R u92 Z1430 92)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1513,(R u127 (R u120 Z2837 120) 127),Z4112⟩,⟨Z547,Z1799,(R u121 Z3029 121),Z547⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z2165 u108 108),Z3577,(R u21 (R u1 Z847 1) 21)⟩,⟨(R Z1205 u56 56),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3985,(R Z1205 u56 56)⟩⟩,⟨⟨Z160,Z1546,(R u120 Z2908 120),Z4151⟩,⟨Z619,(R Z1869 u108 108),Z3158,Z619⟩,⟨Z936,(R u44 Z2228 44),Z3784,Z936⟩,⟨Z1288,Z2616,Z4008,Z1288⟩⟩,⟨⟨Z396,(R Z1627 u28 28),(R u121 Z2939 121),Z396⟩,⟨Z723,(R u101 Z1936 101),(R u64 Z3277 64),Z723⟩,⟨(R Z1015 u28 28),(R u101 Z2307 101),Z3907,(R Z1015 u28 28)⟩,⟨(R u92 Z1372 92),(R u120 (R u114 Z2674 114) 120),Z4039,(R u92 Z1372 92)⟩⟩,⟨⟨Z495,Z1749,(R u121 (R u114 Z2977 114) 121),Z495⟩,⟨Z797,(R u120 Z2051 120),Z3509,Z797⟩,⟨(R u21 Z1079 21),Z2367,Z3937,(R u21 Z1079 21)⟩,⟨(R u92 Z1434 92),(R u37 (R u21 Z2710 21) 37),Z4076,(R u92 Z1434 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u92 Z1439 92),(R (R Z2776 u50 50) u56 56),Z4086⟩,⟨Z503,(R u114 Z1754 114),(R u121 Z2982 121),Z503⟩,⟨Z813,Z2064,Z3519,Z813⟩,⟨(R u85 Z1108 85),Z2372,Z3950,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1532,(R u120 Z2842 120),Z4121⟩,⟨Z557,Z1813,(R u121 Z3040 121),Z557⟩,⟨(R u85 (R u65 Z875 65) 85),Z2170,Z3616,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u120 Z1224 120),(R u121 (R u114 Z2516 114) 121),Z3993,(R u120 Z1224 120)⟩⟩,⟨⟨Z181,(R u127 Z1583 127),(R u57 Z2922 57),Z4165⟩,⟨Z651,(R u101 Z1892 101),(R Z3206 u128 128),Z651⟩,⟨Z956,(R u44 Z2233 44),Z3830,Z956⟩,⟨Z1313,Z2639,Z4019,Z1313⟩⟩,⟨⟨(R u65 Z443 65),(R u92 Z1643 92),(R u121 Z2944 121),(R u65 Z443 65)⟩,⟨(R Z775 u111 111),(R u101 Z1985 101),Z3322,(R Z775 u111 111)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2341,Z3921,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u92 Z1423 92),(R u120 Z2680 120),Z4053,(R u92 Z1423 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u92 Z1445 92),(R u120 Z2793 120),Z4100⟩,⟨Z509,Z1760,(R u57 Z3003 57),Z509⟩,⟨Z821,(R u121 Z2100 121),Z3563,Z821⟩,⟨(R u85 Z1156 85),Z2376,Z3961,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1539,(R u120 Z2886 120),Z4128⟩,⟨(R Z586 u28 28),Z1818,Z3105,(R Z586 u28 28)⟩,⟨(R u114 Z922 114),(R Z2220 u108 108),Z3654,(R u114 Z922 114)⟩,⟨Z1229,(R u114 Z2589 114),Z3997,Z1229⟩⟩,⟨⟨Z187,(R u127 Z1592 127),(R u121 Z2931 121),Z187⟩,⟨(R Z670 u69 69),(R u101 Z1898 101),(R (R u127 (R Z3258 u111 111) 127) u128 128),(R Z670 u69 69)⟩,⟨Z985,(R u44 Z2237 44),Z3866,Z985⟩,⟨Z1339,Z2644,Z4024,Z1339⟩⟩,⟨⟨Z471,(R u37 (R u1 Z1666 1) 37),(R u57 Z2952 57),Z471⟩,⟨Z780,Z2024,Z3341,Z780⟩,⟨(R u85 Z1064 85),Z2356,Z3927,(R u85 Z1064 85)⟩,⟨(R u92 Z1427 92),(R u120 (R u114 Z2686 114) 120),Z4063,(R u92 Z1427 92)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1487 85),(R u114 Z2797 114),Z4107⟩,⟨Z531,Z1796,(R u127 (R u121 Z3026 121) 127),Z531⟩,⟨Z830,Z2117,Z3569,Z830⟩,⟨(R u85 Z1170 85),Z2435,Z3982,(R u85 Z1170 85)⟩⟩,⟨⟨Z141,Z1543,(R u120 Z2904 120),Z4136⟩,⟨(R u92 Z605 92),(R Z1865 u108 108),(R u127 (R u121 Z3143 121) 127),(R u92 Z605 92)⟩,⟨(R u114 Z928 114),(R u44 Z2225 44),Z3715,(R u114 Z928 114)⟩,⟨(R u121 Z1268 121),(R u114 Z2593 114),Z4003,(R u121 Z1268 121)⟩⟩,⟨⟨Z290,(R u127 Z1599 127),(R u121 Z2936 121),Z290⟩,⟨Z698,(R u101 Z1932 101),(R (R u127 (R Z3262 u111 111) 127) u128 128),Z698⟩,⟨(R Z1011 u28 28),(R u44 Z2241 44),Z3881,(R Z1011 u28 28)⟩,⟨(R Z1364 u28 28),Z2656,Z4035,(R Z1364 u28 28)⟩⟩,⟨⟨Z486,(R u101 (R u65 Z1704 65) 101),(R u121 (R u114 Z2974 114) 121),Z486⟩,⟨Z789,(R u120 Z2047 120),Z3456,Z789⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2362,Z3931,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u92 Z1431 92),(R u120 Z2690 120),Z4069,(R u92 Z1431 92)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1516,(R u120 Z2838 120),Z4114⟩,⟨Z548,Z1800,(R u127 (R u121 Z3036 121) 127),Z548⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z2166 u108 108),Z3579,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u120 Z1215 120),(R (R Z2485 u111 111) u128 128),Z3987,(R u120 Z1215 120)⟩⟩,⟨⟨Z161,Z1547,(R (R u120 Z2909 120) u128 128),Z4152⟩,⟨Z621,(R Z1870 u108 108),(R u64 Z3162 64),Z621⟩,⟨Z943,(R u44 Z2229 44),Z3786,Z943⟩,⟨(R Z1309 u28 28),Z2618,Z4011,(R Z1309 u28 28)⟩⟩,⟨⟨(R u65 Z434 65),(R u92 Z1633 92),(R u121 Z2940 121),(R u65 Z434 65)⟩,⟨Z736,(R u101 Z1937 101),(R u64 Z3280 64),Z736⟩,⟨(R u92 Z1020 92),(R u101 Z2310 101),Z3909,(R u92 Z1020 92)⟩,⟨(R u92 Z1373 92),(R u114 Z2676 114),Z4040,(R u92 Z1373 92)⟩⟩,⟨⟨Z496,(R u114 Z1750 114),(R u121 Z2978 121),Z496⟩,⟨Z806,(R u120 Z2054 120),Z3510,Z806⟩,⟨(R u85 Z1103 85),Z2368,Z3938,(R u85 Z1103 85)⟩,⟨(R u92 Z1435 92),(R u101 (R u85 Z2736 85) 101),Z4077,(R u92 Z1435 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u92 Z1440 92),(R u120 (R u114 Z2790 114) 120),Z4090⟩,⟨Z504,(R u114 Z1755 114),Z2999,Z504⟩,⟨Z815,(R u57 Z2067 57),Z3521,Z815⟩,⟨(R u85 Z1109 85),Z2373,Z3951,(R u85 Z1109 85)⟩⟩,⟨⟨Z113,Z1533,(R u127 Z2849 127),Z4122⟩,⟨Z558,Z1814,(R u121 Z3041 121),Z558⟩,⟨Z883,(R (R Z2217 u108 108) u111 111),Z3619,Z883⟩,⟨(R u120 Z1226 120),(R u114 Z2579 114),Z3994,(R u120 Z1226 120)⟩⟩,⟨⟨Z182,(R u127 Z1586 127),(R u57 Z2927 57),Z182⟩,⟨Z654,(R u101 Z1894 101),(R Z3207 u128 128),Z654⟩,⟨Z969,(R u44 Z2234 44),Z3835,Z969⟩,⟨(R Z1314 u28 28),Z2641,Z4021,(R Z1314 u28 28)⟩⟩,⟨⟨Z455,(R u92 Z1644 92),(R u121 Z2945 121),Z455⟩,⟨Z777,(R u101 Z1987 101),Z3325,Z777⟩,⟨(R u85 Z1060 85),Z2342,Z3922,(R u85 Z1060 85)⟩,⟨(R u92 Z1424 92),Z2683,Z4054,(R u92 Z1424 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u92 Z1446 92),(R u120 Z2794 120),Z4103⟩,⟨Z512,Z1765,(R u57 Z3013 57),Z512⟩,⟨Z822,(R u121 Z2102 121),Z3564,Z822⟩,⟨(R u85 Z1157 85),Z2377,Z3972,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1540,(R u120 Z2888 120),Z4130⟩,⟨Z592,Z1841,(R u127 (R u121 Z3132 121) 127),Z592⟩,⟨(R u114 Z924 114),(R (R Z2221 u108 108) u111 111),Z3661,(R u114 Z924 114)⟩,⟨(R u57 Z1239 57),(R u114 Z2590 114),Z3998,(R u57 Z1239 57)⟩⟩,⟨⟨Z188,(R u127 Z1595 127),(R u121 Z2932 121),Z188⟩,⟨Z671,(R u101 Z1901 101),(R (R u127 Z3259 127) u128 128),Z671⟩,⟨Z986,(R u44 Z2238 44),Z3868,Z986⟩,⟨Z1341,Z2645,Z4025,Z1341⟩⟩,⟨⟨Z472,(R u101 (R u65 Z1692 65) 101),(R u57 Z2953 57),Z472⟩,⟨Z781,Z2042,Z3345,Z781⟩,⟨(R u85 Z1065 85),Z2358,Z3928,(R u85 Z1065 85)⟩,⟨(R u92 Z1428 92),(R u114 Z2687 114),Z4066,(R u92 Z1428 92)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1500,(R u114 Z2798 114),Z4109⟩,⟨Z542,Z1797,(R u121 Z3027 121),Z542⟩,⟨(R u21 (R u1 Z836 1) 21),Z2142,Z3572,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1182,Z2476,Z3983,Z1182⟩⟩,⟨⟨Z148,Z1544,(R (R u120 Z2906 120) u128 128),Z4138⟩,⟨(R u92 Z608 92),Z1867,(R u127 (R u121 Z3144 121) 127),(R u92 Z608 92)⟩,⟨(R u114 Z929 114),(R u44 Z2226 44),Z3756,(R u114 Z929 114)⟩,⟨(R u121 Z1271 121),Z2594,Z4004,(R u121 Z1271 121)⟩⟩,⟨⟨(R Z296 u69 69),Z1600,(R u121 Z2937 121),(R Z296 u69 69)⟩,⟨Z718,(R u101 Z1933 101),(R u127 (R Z3263 u111 111) 127),Z718⟩,⟨(R Z1013 u28 28),(R u44 Z2242 44),Z3897,(R Z1013 u28 28)⟩,⟨(R Z1365 u28 28),Z2657,Z4037,(R Z1365 u28 28)⟩⟩,⟨⟨Z489,Z1712,(R u121 Z2975 121),Z489⟩,⟨Z791,Z2048,Z3495,Z791⟩,⟨Z1076,Z2365,Z3933,Z1076⟩,⟨(R u92 Z1432 92),(R u120 Z2692 120),Z4070,(R u92 Z1432 92)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1519,(R u120 Z2839 120),Z4115⟩,⟨Z551,Z1801,(R u127 (R u121 Z3037 121) 127),Z551⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z2167 u108 108),Z3591,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u120 Z1217 120),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3988,(R u120 Z1217 120)⟩⟩,⟨⟨Z175,Z1553,(R (R u120 Z2910 120) u128 128),Z4156⟩,⟨Z622,(R u37 (R Z1888 u5 5) 37),Z3183,Z622⟩,⟨Z945,(R u44 Z2230 44),Z3789,Z945⟩,⟨(R Z1310 u28 28),Z2619,Z4012,(R Z1310 u28 28)⟩⟩,⟨⟨(R u65 Z437 65),(R u92 Z1637 92),(R u121 Z2941 121),(R u65 Z437 65)⟩,⟨Z756,(R u101 Z1938 101),(R u64 Z3283 64),Z756⟩,⟨Z1027,(R u101 Z2311 101),Z3915,Z1027⟩,⟨Z1384,(R u114 Z2677 114),Z4041,Z1384⟩⟩,⟨⟨Z498,Z1751,(R u121 Z2979 121),Z498⟩,⟨Z807,(R u120 Z2056 120),Z3512,Z807⟩,⟨(R u85 Z1104 85),Z2369,Z3941,(R u85 Z1104 85)⟩,⟨(R u92 Z1436 92),(R u101 (R u85 Z2742 85) 101),Z4080,(R u92 Z1436 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
