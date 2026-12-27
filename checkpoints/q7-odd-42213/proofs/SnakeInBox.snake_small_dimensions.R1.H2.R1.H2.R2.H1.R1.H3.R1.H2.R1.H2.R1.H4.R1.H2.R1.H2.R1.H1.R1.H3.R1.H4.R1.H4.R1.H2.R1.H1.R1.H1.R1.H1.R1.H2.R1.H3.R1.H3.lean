import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s1959225 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 116561655005256) (lf 155653) (lf 155653)) (lf 1035923583082487942) (lf 14832738501) (lf 8389615707)) (node (lf 9961593105864873598982) (lf 12819226791) (lf 119311441764505) (lf 3309875)) (node (lf 47832447049751) (lf 1531963) (lf 123709890961617) (lf 10201071640)) (node (lf 35736342732825) (lf 8412670170696942895236) (lf 139104396091565) (lf 117659019165736))) (node (node (node (lf 10000343173) (lf 125358687682646) (lf 10000343173) (lf 10000343173)) (lf 101716168319113) (lf 1695887) (lf 1024097)) (node (lf 12013707411) (lf 132503030849705) (lf 1810651) (lf 3260747)) (node (lf 17593863946260) (lf 16979959965) (lf 9003074085041039229124) (lf 100066027552796)) (node (lf 123705863938201) (lf 7896134315035445444742) (lf 16175194287) (lf 125356405981236))) (node (node (node (lf 11208351879) (lf 138553766936676) (lf 11208351879) (lf 11208351879)) (lf 1532079) (lf 1728595) (lf 3178761)) (node (lf 83417800140907063963435012) (lf 12148170899) (lf 139103053766869) (lf 3211631)) (node (lf 1269787) (lf 4362592305) (lf 9076843046387410583718) (lf 100066161770526)) (node (lf 88253503491431971867082756) (lf 7969930299079227113608) (lf 1007667) (lf 15772074038))) (node (node (lf 92919001325703) (lf 1941677) (lf 50583239688212) (lf 3227941)) (node (lf 7822230220957885309074) (lf 34088551858214) (lf 1843415) (lf 9664200720)) (node (lf 18144022454295) (lf 46734143692805) (lf 893035) (lf 12214255651)) (node (lf 56628540153895) (lf 1925325) (lf 1859795) (lf 14227767363)))) (node (node (node (node (lf 1204357) (lf 126457259802696) (lf 1204357) (lf 1204357)) (lf 22542605918217) (lf 8707854109071898083468) (lf 2072827)) (node (lf 44531361898505) (lf 1450033) (lf 123709622493337) (lf 3350935)) (node (lf 100615582834835) (lf 8254873627) (lf 6913040483) (lf 116558433779736)) (node (lf 35736342700049) (lf 56630151028807) (lf 139104127393965) (lf 11275165736))) (node (node (node (lf 11074183301) (lf 131955757547606) (lf 11074183301) (lf 11074183301)) (lf 8560118005452542083208) (lf 101553901283135817486237712) (lf 794689)) (node (lf 15944596496403) (lf 797232803100295312) (lf 68725718605909) (lf 3342673)) (node (lf 88520954929301) (lf 35738356244535) (lf 9003074083391570215076) (lf 109961632350236)) (node (lf 303139) (lf 44535120453701) (lf 8855513644349823500462) (lf 131953475846196))) (node (node (node (lf 7305658333200028598407) (lf 138553901154406) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1417261) (lf 6107619411) (lf 3244303)) (node (lf 117108525670547) (lf 1482805) (lf 139103322218709) (lf 3162491)) (node (lf 10404369013426366930962) (lf 565315) (lf 128108608659657) (lf 109961766567966)) (node (lf 95119098552453) (lf 8560262142083443753096) (lf 67076786634802) (lf 1597504))) (node (node (lf 110511187370117) (lf 3288719375) (lf 9002984002601856041108) (lf 3211559)) (node (lf 17044108140563) (lf 105015777091763) (lf 1794207) (lf 116557896908816)) (node (lf 279240771163602958) (lf 97926090784102505085681668) (lf 1941739) (lf 14362001443)) (node (lf 88858040197222780681601030) (lf 1794243) (lf 16980549861) (lf 15033172035)))) (node (node (node (node (lf 1597587) (lf 117661971955796) (lf 1597587) (lf 1597587)) (lf 26391030841352) (lf 7449731143) (lf 2072701)) (node (lf 2951695242168969052168) (lf 35737416622097) (lf 1008925627905638552) (lf 3342661)) (node (lf 100615582834823) (lf 1532059) (lf 1876069) (lf 126454038577176)) (node (lf 87045020344130017658339344) (lf 56630687883271) (lf 62129856897071) (lf 100067638165556))) (node (node (node (lf 2617319431) (lf 15033262176) (lf 2617319431) (lf 2617319431)) (lf 483373) (lf 132506252353743) (lf 3195139)) (node (lf 15944596496389) (lf 3691421747) (lf 53332555767837) (lf 3342685)) (node (lf 101715631349909) (lf 35738356146207) (lf 56631493189671) (lf 125354795368476)) (node (lf 1351717) (lf 40136872591368) (lf 132507192074449) (lf 13087719478))) (node (node (node (lf 22541666230281) (lf 16913358972) (lf 22541666230281) (lf 22541666230281)) (lf 7315234853) (lf 14295916691) (lf 3227927)) (node (lf 117108525703317) (lf 29140413874196) (lf 139103053717709) (lf 3342715)) (node (lf 51129237069845) (lf 1614019) (lf 128108608430249) (lf 125354929586206)) (node (lf 125906229436549) (lf 876621) (lf 2007219) (lf 15033172032))) (node (node (lf 110512261177481) (lf 7449468967) (lf 5839142982) (lf 3162411)) (node (lf 47830836387863) (lf 9076626847213796245654) (lf 1008926177661403294) (lf 131951059927056)) (node (lf 35736342749213) (lf 112713432342661) (lf 1941613) (lf 16912449571)) (node (lf 96218610196615) (lf 5436448837) (lf 16443547829) (lf 15435874371)))) (node (node (node (node (lf 4630585349) (lf 15772319828) (lf 4630585349) (lf 4630585349)) (lf 128104984289447) (lf 16040730831) (lf 1139548161054703836)) (node (lf 1543675923) (lf 35737416572945) (lf 8255152219) (lf 3342663)) (node (lf 7896026205551422750854) (lf 16980074653) (lf 59380406698052) (lf 138548666662936)) (node (lf 123705863954589) (lf 113812943986823) (lf 16175194343) (lf 109963242962996))) (node (node (node (lf 4765048839) (lf 126459138850916) (lf 4765048839) (lf 4765048839)) (lf 10994736881380318609442) (lf 132505178579089) (lf 3293443)) (node (lf 46732801155093) (lf 3691405331) (lf 68725718556701) (lf 3342691)) (node (lf 7969822190145161576596) (lf 12819292335) (lf 56631426072614) (lf 138548935098396)) (node (lf 55528894308389) (lf 128107668906181) (lf 1085498367919390896) (lf 123157516910646))) (node (node (lf 79791760533807327459983364) (lf 15906250925) (lf 51132995510293) (lf 3244315)) (node (lf 117108525670533) (lf 1499191) (lf 8265136760400524181660) (lf 86871082516496)) (node (lf 414348759850450956) (lf 1613893) (lf 132506789159081) (lf 131951999451166)) (node (lf 1368103) (lf 12175328519692063703106) (lf 2023603) (lf 1925184))) (node (node (lf 9887797121270329483268) (lf 4058562945784431820814) (lf 14564384967) (lf 3326251)) (node (lf 47830836371475) (lf 101717107974297) (lf 15101305049) (lf 10200834072)) (node (lf 53328528793625) (lf 125908377247941) (lf 139104396091621) (lf 11274838056)) (node (lf 127004935774343) (lf 5167947789) (lf 2023607) (lf 16107044931))))) (node (node (node (node (node (lf 548869) (lf 117661166649416) (lf 548869) (lf 548869)) (lf 1035927981531652230) (lf 15906480325) (lf 8389615675)) (node (lf 96217938927759) (lf 11745419407) (lf 123709622509721) (lf 3162431)) (node (lf 47832446984199) (lf 4228341811) (lf 123709890896033) (lf 10201096216)) (node (lf 53328528777241) (lf 8412670172895966150788) (lf 132507057627309) (lf 123156577386536))) (node (node (node (lf 11074084997) (lf 126458199326806) (lf 11074084997) (lf 11074084997)) (lf 128105521160329) (lf 1712209) (lf 1024065)) (node (lf 14161207443) (lf 132503030849681) (lf 16846135515) (lf 3293515)) (node (lf 13745371906056) (lf 102266662387868) (lf 9003074085041039229092) (lf 10469507100)) (node (lf 123705863938193) (lf 8486430125394151096454) (lf 132507191861423) (lf 126455917625396))) (node (node (node (lf 11208417415) (lf 15435915366) (lf 11208417415) (lf 11208417415)) (lf 1925295) (lf 5839167571) (lf 3211529)) (node (lf 86321931657363) (lf 12550856883) (lf 121510733455517) (lf 3285391)) (node (lf 32437673631771) (lf 4362477601) (lf 9076870068535266164902) (lf 10603724830)) (node (lf 88255274378863047984037892) (lf 8560226109437932765320) (lf 811091) (lf 131953610063926))) (node (node (lf 110511187370119) (lf 1433647) (lf 9003002018649834406084) (lf 3309861)) (node (lf 7822230220957683957892) (lf 34088551858198) (lf 1843407) (lf 9664225296)) (node (lf 34636696870935) (lf 55530236715013) (lf 909419) (lf 524323)) (node (lf 56627600613383) (lf 1695939) (lf 1859763) (lf 14228676692)))) (node (node (node (node (lf 1597573) (lf 15772221512) (lf 1597573) (lf 1597573)) (lf 26940786647049) (lf 1695823) (lf 16980599003)) (node (lf 26940249612297) (lf 35737416622121) (lf 119311307448473) (lf 3178821)) (node (lf 118207768879251) (lf 549473243359494170) (lf 106993846205060452603936802) (lf 117657945423896)) (node (lf 53328528744465) (lf 56630687899719) (lf 8855504637150434525356) (lf 15771959336))) (node (node (node (lf 13221666949) (lf 138552827412566) (lf 13221666949) (lf 13221666949)) (lf 8560118009301034123400) (lf 101553901350691461298487312) (lf 1729450434148171840)) (node (lf 46730922074131) (lf 1080961229026328744) (lf 51133398294557) (lf 3178845)) (node (lf 88520954929289) (lf 35738356244511) (lf 9003074085041038983332) (lf 116558702215196)) (node (lf 319523) (lf 40136939708425) (lf 1974385) (lf 138550545711156))) (node (node (node (lf 1122313) (lf 16107044971) (lf 1122313) (lf 1122313)) (lf 3288703013) (lf 5839151123) (lf 3326223)) (node (lf 117110136283283) (lf 29140480991253) (lf 123709890928797) (lf 3187075)) (node (lf 10404369013426501148690) (lf 581699) (lf 128108608659625) (lf 116558836432926)) (node (lf 125905692598437) (lf 647245) (lf 2023669) (lf 13422362688))) (node (node (lf 110512261111941) (lf 7449485359) (lf 9003002017000365523092) (lf 3227943)) (node (lf 47830433718291) (lf 7010591510958326464662) (lf 1761487) (lf 117657408552976)) (node (lf 1318945) (lf 97926681079912863791333380) (lf 1958123) (lf 15033172003)) (node (lf 88859811084653856798556166) (lf 1925339) (lf 16980549845) (lf 15033983072)))) (node (node (node (node (lf 106662426886276) (lf 123159530176596) (lf 106662426886276) (lf 106662426886276)) (lf 26391030824968) (lf 5302181903) (lf 8389615709)) (node (lf 7674638256168252850312) (lf 35737416605737) (lf 977398781112287384) (lf 3162439)) (node (lf 118207768879239) (lf 12819325083) (lf 59930162520133) (lf 10201423896)) (node (lf 87046201075363972919787536) (lf 98531217785703672605851654) (lf 13503521126143666995278) (lf 12080119860))) (node (node (node (lf 4764803079) (lf 15772418144) (lf 4764803079) (lf 4764803079)) (lf 876589) (lf 123709085556937) (lf 3227907)) (node (lf 29139004497941) (lf 3959857203) (lf 53332555702301) (lf 3318163)) (node (lf 119309428007049) (lf 11732417495893935570990) (lf 61029808136231) (lf 126454307012636)) (node (lf 29140078370853) (lf 43985364631560) (lf 1085498367919587536) (lf 109963377180726))) (node (node (node (lf 40133852274697) (lf 138554572243056) (lf 40133852274697) (lf 40133852274697)) (lf 486415151055273996) (lf 14430134419) (lf 3277079)) (node (lf 99516071190661) (lf 3557064724) (lf 121510330736797) (lf 3342721)) (node (lf 51129505521685) (lf 1630403) (lf 132506789388489) (lf 126454441230366)) (node (lf 810742502202318980) (lf 745551) (lf 2056439) (lf 15301640256))) (node (node (lf 110512261243017) (lf 4228243471) (lf 5839142934) (lf 3195179)) (node (lf 47830433718279) (lf 9076653869361651826838) (lf 1843297) (lf 138548129792016)) (node (lf 53328528793629) (lf 125908377215173) (lf 68726792429645) (lf 98967321215016)) (node (lf 127005338443943) (lf 6241787981) (lf 16443416757) (lf 876611)))) (node (node (node (node (lf 2483200005) (lf 131955623329876) (lf 2483200005) (lf 2483200005)) (lf 101716168335497) (lf 1695943) (lf 1958079)) (node (lf 1812127763) (lf 62126769446953) (lf 6241869851) (lf 3162443)) (node (lf 1253401) (lf 12148121757) (lf 59380406698020) (lf 86871887822876)) (node (lf 88521357598865) (lf 127008023060679) (lf 132507192058063) (lf 116560312827956))) (node (node (node (lf 10134560903) (lf 15301697636) (lf 10134560903) (lf 10134560903)) (lf 1433773) (lf 132506252353737) (lf 3318163)) (node (lf 46731190509573) (lf 92484965266054652776169490) (lf 105181121531399715726917660) (lf 3178861)) (node (lf 7969822186296669536392) (lf 12819292319) (lf 60480052314150) (lf 10603487262)) (node (lf 55528088969221) (lf 119310502109321) (lf 1085498367650955440) (lf 125356540198966))) (node (node (lf 79791760605864921497911300) (lf 1417381) (lf 50583239802948) (lf 3211553)) (node (lf 117110136348821) (lf 34638307680279) (lf 9298167940976811278492) (lf 9663963152)) (node (lf 10805813397) (lf 46734412161093) (lf 1080992019110461608) (lf 138549069316126)) (node (lf 30239724216359) (lf 1695949) (lf 2056419) (lf 16107044928))) (node (node (lf 112710479093893) (lf 11879702695) (lf 9076770979996205891734) (lf 3211569)) (node (lf 47832446984211) (lf 101717107875993) (lf 15101304993) (lf 92369177608216)) (node (lf 35736342749201) (lf 117111747289221) (lf 132507057823949) (lf 13087604776)) (node (lf 127005875364007) (lf 7315628109) (lf 16577781943) (lf 16107724912))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123158724870216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1384489) (lf 15906611405) (lf 8255135803)) (node (lf 96217938911367) (lf 16040452263) (lf 119311441666201) (lf 3211583)) (node (lf 84022336846697872777953286) (lf 8254906427) (lf 1013430876934635680) (lf 13087473688)) (node (lf 35736342732817) (lf 1630279) (lf 139104127590605) (lf 125355600674856))) (node (node (node (lf 13221568645) (lf 14362173526) (lf 13221568645) (lf 13221568645)) (lf 6789194545579406164104) (lf 53331750412305) (lf 925793)) (node (lf 7748434236364146507923) (lf 132503030833321) (lf 1810525) (lf 3342667)) (node (lf 17593863946248) (lf 138550948757660) (lf 8707908163813707907236) (lf 10469531676)) (node (lf 123705863905425) (lf 8486466157489704943750) (lf 16040911023) (lf 12080472116))) (node (node (node (lf 13355901063) (lf 15772467302) (lf 13355901063) (lf 13355901063)) (lf 1925307) (lf 6107603027) (lf 3326217)) (node (lf 99516071190675) (lf 12282388627) (lf 139103053766813) (lf 3342703)) (node (lf 50029859676187) (lf 35738289045536) (lf 9076870067985174806694) (lf 10603749406)) (node (lf 88255274414894044026257412) (lf 8560262138234951729288) (lf 811059) (lf 138550679928886))) (node (node (lf 110512261111943) (lf 3288719399) (lf 8117540287063797563540) (lf 3326245)) (node (lf 7822230220957885309060) (lf 30239925518358) (lf 1843359) (lf 13087408144)) (node (lf 34636696838159) (lf 55531042086981) (lf 876643) (lf 548899)) (node (lf 56628540203047) (lf 1794255) (lf 1728691) (lf 14362001475)))) (node (node (node (node (lf 1204359) (lf 131954818023496) (lf 1204359) (lf 1204359)) (lf 26391030841380) (lf 5436465223) (lf 16980598971)) (node (lf 44533509398537) (lf 26941189333009) (lf 123709622395033) (lf 3227973)) (node (lf 87421443301511) (lf 1564859) (lf 15504023779) (lf 123155503644696)) (node (lf 53330676293657) (lf 47833655336967) (lf 9298226494919463764140) (lf 131952670539816))) (node (node (node (lf 13221798021) (lf 125359358771296) (lf 13221798021) (lf 13221798021)) (lf 8560118009301034107016) (lf 123709085573321) (lf 3162371)) (node (lf 46731190509587) (lf 1080961229026328720) (lf 53332555767885) (lf 3195229)) (node (lf 101715631349911) (lf 35738356211759) (lf 1892455) (lf 117658213859356)) (node (lf 417827) (lf 44535120453641) (lf 7584194609) (lf 12214337590))) (node (node (node (lf 22541666164743) (lf 16108052592) (lf 22541666164743) (lf 22541666164743)) (lf 7315267629) (lf 14430150867) (lf 3178773)) (node (lf 86321931657349) (lf 3557179428) (lf 139103322218701) (lf 3219847)) (node (lf 981886983952621714) (lf 680003) (lf 132506789404873) (lf 117658348077086)) (node (lf 99517145063557) (lf 630851) (lf 2007267) (lf 14227767360))) (node (node (lf 92919001391241) (lf 4228243495) (lf 9003002018649834291348) (lf 3309863)) (node (lf 17044108140551) (lf 9076653869361651925158) (lf 1761439) (lf 123154966773776)) (node (lf 18144022470681) (lf 117111747322053) (lf 1925347) (lf 1925155)) (node (lf 88859811120685952352403462) (lf 1053962173398220994) (lf 16980549813) (lf 15301640259)))) (node (node (node (node (lf 1089541) (lf 125358553464916) (lf 1089541) (lf 1089541)) (lf 92919941079177) (lf 14027448519) (lf 68727664902236)) (node (lf 7674638256168252833928) (lf 26941055115281) (lf 1008925627905540248) (lf 3227975)) (node (lf 118209782161559) (lf 12550840477) (lf 55531981545509) (lf 15771828248)) (node (lf 87046201075363972785569808) (lf 118211393167559) (lf 13503521126143666798638) (lf 12080144436))) (node (node (node (lf 2617434119) (lf 131956428636256) (lf 2617434119) (lf 2617434119)) (lf 483375) (lf 132505178579145) (lf 3252619)) (node (lf 46731190542357) (lf 3557187603) (lf 68725718556749) (lf 3162467)) (node (lf 6789122479188201341064) (lf 11732412989545260630046) (lf 60480052543558) (lf 10469859356)) (node (lf 55528357437477) (lf 43985364615176) (lf 1085498367919587504) (lf 116560447045686))) (node (node (lf 40134926016521) (lf 11879686309) (lf 8043744303020015894674) (lf 3293463)) (node (lf 117108257235077) (lf 12148056213) (lf 139103053717661) (lf 83572547584016)) (node (lf 51129237020685) (lf 1728707) (lf 132506789388457) (lf 10604077086)) (node (lf 1026915284316102788) (lf 876623) (lf 2023651) (lf 15435874368))) (node (node (lf 1155085) (lf 7449600047) (lf 47834259308566) (lf 3244331)) (node (lf 47832447000599) (lf 9076653868811560468630) (lf 6510321697) (lf 85772107743256)) (node (lf 18144022437905) (lf 117111478853765) (lf 110016824881924623630434348) (lf 100066832859176)) (node (lf 100616656707719) (lf 6241755205) (lf 2023655) (lf 1925187)))) (node (node (node (node (lf 4630683653) (lf 138552693194836) (lf 4630683653) (lf 4630683653)) (lf 128105521160359) (lf 16040714439) (lf 137455464202430)) (node (lf 3422740499) (lf 62125695639569) (lf 8255135771) (lf 3195211)) (node (lf 18143619768341) (lf 16980025517) (lf 55531914428452) (lf 92369446043676)) (node (lf 123705863954585) (lf 118210990497927) (lf 132507192058031) (lf 117659824472116))) (node (node (node (lf 11208302727) (lf 15772450916) (lf 11208302727) (lf 11208302727)) (lf 1532077) (lf 123709085524113) (lf 3326211)) (node (lf 46732801187861) (lf 12282405043) (lf 123709890978005) (lf 3244397)) (node (lf 7969822190145161576584) (lf 12819226783) (lf 9076870068535266394310) (lf 92369580261406)) (node (lf 55528894341157) (lf 128106595131529) (lf 1085497268139327664) (lf 126456051843126))) (node (node (lf 79791760605869319544422404) (lf 11611185293) (lf 50583239802900) (lf 3244321)) (node (lf 117110136283269) (lf 30239992635415) (lf 1843419) (lf 92368640737296)) (node (lf 14832345237) (lf 55530505183301) (lf 1049465172316979368) (lf 11274616867)) (node (lf 56628003282983) (lf 1679555) (lf 2056403) (lf 16912449600))) (node (node (lf 774704907479523460) (lf 12819243183) (lf 123709622509781) (lf 3244337)) (node (lf 30238650327047) (lf 101716973658265) (lf 15101272273) (lf 98966247473176)) (node (lf 53328528793617) (lf 125908377182341) (lf 132507057823917) (lf 109962437656616)) (node (lf 127005875298439) (lf 14832771277) (lf 16577650871) (lf 16912449603))))) (node (node (node (node (node (lf 1106053) (lf 125357748158536) (lf 1106053) (lf 1106053)) (lf 26940786663461) (lf 14832738445) (lf 13946297033705294348346)) (node (lf 927837191354310790) (lf 8781505959783715618958) (lf 123709622493385) (lf 3244351)) (node (lf 87421443301523) (lf 3959840795) (lf 1859683) (lf 109961363914776)) (node (lf 53328528777233) (lf 47834058006599) (lf 139104127590573) (lf 126455112319016))) (node (node (node (lf 11074117765) (lf 15772336214) (lf 11074117765) (lf 11074117765)) (lf 8560081976655523119240) (lf 62127843385361) (lf 925761)) (node (lf 1220629) (lf 132503030800529) (lf 53332555817045) (lf 3178833)) (node (lf 17593863929864) (lf 1564735) (lf 9003056068993060733092) (lf 13087506460)) (node (lf 725166411895472272) (lf 1646665) (lf 16040714415) (lf 15772057652))) (node (node (node (lf 13356032135) (lf 131956831289446) (lf 13356032135) (lf 13356032135)) (lf 128655344124076) (lf 5704933395) (lf 3244301)) (node (lf 117108257235091) (lf 12550824083) (lf 123709890928845) (lf 3252619)) (node (lf 10404368998033204142098) (lf 1597507) (lf 132506789404901) (lf 13087522846)) (node (lf 99517413531813) (lf 8560262142083443769480) (lf 679987) (lf 548928))) (node (node (lf 92919001325701) (lf 4228259887) (lf 9003002018649834406036) (lf 3162407)) (node (lf 1237015) (lf 34088551759894) (lf 1794263) (lf 109960827043856)) (node (lf 279240771163602966) (lf 55531042021381) (lf 1007723) (lf 1597475)) (node (lf 56628540137479) (lf 1925327) (lf 9224480056518695862450) (lf 14362894422)))) (node (node (node (node (lf 1597575) (lf 138551887888456) (lf 1597575) (lf 1597575)) (lf 22542538801160) (lf 7449747535) (lf 2056379)) (node (lf 2951695242168969052172) (lf 62125695688745) (lf 1008925627905638600) (lf 3293509)) (node (lf 100615985504407) (lf 1532083) (lf 1053968771944571074) (lf 125354526933016)) (node (lf 53330676293649) (lf 56630687948871) (lf 1957999) (lf 138549740404776))) (node (node (node (lf 1105927) (lf 126458870415456) (lf 1105927) (lf 1105927)) (lf 385069) (lf 132505178595529) (lf 3187075)) (node (lf 46732801122323) (lf 1466419) (lf 68725987057749) (lf 3277149)) (node (lf 88520954912905) (lf 35738356211743) (lf 61029808365639) (lf 123155772080156)) (node (lf 811043) (lf 43985364631620) (lf 508967238280806448) (lf 12214362166))) (node (node (node (lf 22541666164741) (lf 16912449643) (lf 22541666164741) (lf 22541666164741)) (lf 3020201997) (lf 14698586323) (lf 3211543)) (node (lf 99516339658901) (lf 3557179412) (lf 139103322218653) (lf 3309947)) (node (lf 1286173) (lf 811075) (lf 132506789404841) (lf 123155906297886)) (node (lf 125906229469349) (lf 745549) (lf 2007251) (lf 14362001472))) (node (node (lf 110511187435657) (lf 3154436111) (lf 1761367) (lf 3326247)) (node (lf 30238650343447) (lf 9076653869361651925142) (lf 1695903) (lf 15771762704)) (node (lf 18144022470673) (lf 125907840344261) (lf 2056427) (lf 16107044899)) (node (lf 100617059377319) (lf 1679437) (lf 16443547861) (lf 15302418532)))) (node (node (node (node (lf 1409359877) (lf 126458065109076) (lf 1409359877) (lf 1409359877)) (lf 97318121824393) (lf 1712335) (lf 16980484317)) (node (lf 1204243) (lf 62125695672361) (lf 1794139) (lf 3293511)) (node (lf 118209782145159) (lf 16980074677) (lf 59930162274341) (lf 131951596797976)) (node (lf 88521357631641) (lf 127007486189767) (lf 13503516619794991923246) (lf 13087703092))) (node (node (node (lf 4764917767) (lf 138553498501216) (lf 4764917767) (lf 4764917767)) (lf 876603) (lf 132506252353741) (lf 3260675)) (node (lf 46730922074117) (lf 3959873587) (lf 51132995575837) (lf 3309923)) (node (lf 7969714099905612644488) (lf 12819325111) (lf 60480052543526) (lf 131951865233436)) (node (lf 29139809902597) (lf 119311039013061) (lf 8892402629997261095088) (lf 117659958689846))) (node (node (lf 40134926082057) (lf 1450157) (lf 1744981) (lf 3162395)) (node (lf 117110136316053) (lf 9002839869819446395028) (lf 139103053652125) (lf 85771570872336)) (node (lf 414348759850500108) (lf 1859779) (lf 128108474212521) (lf 15771877406)) (node (lf 1026919682631049348) (lf 876635) (lf 2023635) (lf 876608))) (node (node (lf 24740957921293) (lf 7449468943) (lf 5839044630) (lf 3309867)) (node (lf 30238650327059) (lf 101717107974313) (lf 53332488618016) (lf 86871619387416)) (node (lf 35736342749209) (lf 125907571875973) (lf 110016824868412175078228012) (lf 11274813480)) (node (lf 127005875314855) (lf 7315497029) (lf 2023639) (lf 1925315)))) (node (node (node (node (lf 4630814725) (lf 123159664394326) (lf 4630814725) (lf 4630814725)) (lf 97318121808009) (lf 1958095) (lf 1024113)) (node (lf 10134659219) (lf 91882494649641645491191824) (lf 549489738181656602) (lf 3244363)) (node (lf 13745439023113) (lf 16980025501) (lf 59380406452260) (lf 98966515908636)) (node (lf 123705863954577) (lf 127007083520135) (lf 16175194319) (lf 123157382692916))) (node (node (node (lf 13355786375) (lf 131956697071716) (lf 13355786375) (lf 13355786375)) (lf 1925293) (lf 132506252353681) (lf 3350935)) (node (lf 46732801122309) (lf 12550840499) (lf 139103322218715) (lf 3342701)) (node (lf 7969822190145161560200) (lf 860289795624386718) (lf 9076870068535266394278) (lf 98966650126366)) (node (lf 55528894275589) (lf 8560262142083443769540) (lf 1007715) (lf 12214689846))) (node (node (lf 84122371432583) (lf 15906218149) (lf 46734747664404) (lf 3178789)) (node (lf 6641530511650192507012) (lf 34638307581975) (lf 15101255887) (lf 98965710602256)) (node (lf 8117288054694580748428) (lf 55531042054213) (lf 1080992018976014504) (lf 12080021539)) (node (lf 30239321546759) (lf 1794253) (lf 2056371) (lf 13422362691))) (node (node (lf 9961593105863934074886) (lf 16040468655) (lf 119311441764553) (lf 3277107)) (node (lf 47830836371463) (lf 101716906541208) (lf 15101206689) (lf 100065759117336)) (node (lf 53330676293663) (lf 8412634141899923931268) (lf 139104396091597) (lf 116559507521576)) (node (lf 819750800968704134) (lf 15906513101) (lf 2056315) (lf 16913031292))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11c2303c5670c0d 0xe3c23848558716 0xbac2ec82f290af 0xbce15e82ee85d7) (w 0x11da42cc44308e5 0x2e4090485b8716 0x187414282f490bb 0xc6419082470672)) (q (w 0x14942e6852a90bf 0x17642f1853e8a4b 0x176607a81208a57 0x119c2bc802b06fd) (w 0x17ac305861908c6 0xc440a64861889e 0x171c239414d82be 0x11b42e7846482bf))) (q (q (w 0x18642ee846688cb 0xac4171446d8bd6 0x182430c48638202 0x40423a48658bd6) (w 0x3741ba846890cf 0x21ae05982ce90d3 0x2052436c0f108ed 0x21be40d881d0af2)) (q (w 0x4f22e9c5d30c31 0xbf43bb4871833a 0x21d6284853490e7 0x11c243bc0d708cd) (w 0x15e443248798886 0x1f343ee87db0fa6 0x21f619d82ea90f7 0xbba43fc5c30a39)))) (q (q (q (w 0x1f4a440c5f90676 0x220e3bb87cb0aae 0x22163e5848b0f99 0x1eb2443c5570a41) (w 0x1c04444c77705f6 0x1274184814a9117 0x223611a814a893b 0x1182447c8810f59)) (q (w 0xdb423148918962 0x1f2c24687d09127 0x21de2f98876912b 0xb82327c64f0209) (w 0x1192139c27304de 0x10ec282489786da 0x226e15882d09133 0x1eaa31dc63b0ca9))) (q (q (w 0x1e4a32ac81d01ae 0x17ac3cd487390e6 0x35c40d489d8bda 0x1acc351489f8f52) (w 0x228611c83d90cee 0x19e611c863f0cf1 0xbba451c44d08cd 0x171428e48a58bf2)) (q (w 0x19463638650914f 0x22a626a85eb08cd 0x22ae3b982fb0f21 0x22ac17e82f90ee9) (w 0x1c7417d87209157 0x22be12a8246915b 0x22c63c482fb0f7d 0x1f42459c337048d))))) (q (q (q (q (w 0x65c3a748b58342 0x15e42d948b78342 0x22ee2fc82f09173 0x8e245ec5c708bd) (w 0x100c2d946778cee 0xce412a82ac917f 0x2306175822b0452 0x217c461c5d10c31)) (q (w 0x2316313871690bf 0x231e2c082a50b79 0x225a3a3c7470025 0x1bc09b48c989a6) (w 0x23361b985269197 0x18ca467c5c7059d 0x1433a88d18d8e 0xc5c18e824691a7))) (q (q (w 0x14468869e91ab 0xac416648d187b2 0x2366363869e91af 0x91a46dc2b105c1) (w 0x18f246ec3190642 0xb04052463d8c7e 0x116c2e185188c7f 0x23860dc820c91bf)) (q (w 0x1172471c2c3048d 0x1f2a472c4b1017a 0x16ca473c7d306be 0x163412cc5bb04b2) (w 0x183c123458d8b66 0x23a61af845a8c1f 0x12475c0b50e3d 0x1ca2319c6350c66)))) (q (q (q (w 0x117231ac73106be 0x1e82476c2d10b8e 0x1eca477c79906be 0x91a478c7bb06be) (w 0x234c11c48f383e6 0x19d633a823891a7 0x91a34fc69f07b1 0xb4218ac31b062a)) (q (w 0x2e4475431b8172 0x23d62c3852291d7 0x18b6317862d0009 0x183a317c0f508e9) (w 0xcbc173460f8ade 0x23e6304861c91ef 0x149a47dc0f10e81 0x1b2c32b48fd86fa))) (q (q (w 0x23fe1be84648caf 0x240622882c50bcd 0x240e3d681f70eed 0x4fa482c4d508cd) (w 0x28c22a490780e6 0x11561ac84648147 0xb44484c5c50a35 0x16ec1ff85b49217)) (q (w 0x21e1418086921b 0x179a141c0570421 0xfac2b687f70146 0x12e422e40a38ade) (w 0x50c0a288a0921f 0x244e2d282469223 0x245602b80510dcd 0x1d0a48bc8e708bd)))))) (q (q (q (q (q (w 0x246607380f1111e 0x14da48dc5c30a71 0x10cc282491d83b2 0xbc2490c4cd123f) (w 0x8409c492381ce 0x246c23a4925827a 0x249e1ac851c9237 0x22ba494c38b08e9)) (q (w 0xfc2a048af84fa 0x24b606b84689257 0x1502497c5db0c39 0x109c1da49318bea) (w 0x17342f182d6884f 0x18f631e80049267 0x24d63e181010eb1 0xc92459c3391165))) (q (q (w 0x74416b49378482 0xa1417649398be2 0x17e430483390c3a 0xbcc14082f09277) (w 0x187c3ed493d857a 0x25062848536927f 0xb5a1cfc39f078d 0x1c08c494384b6)) (q (w 0xa6437841198012 0x22cc17949458536 0x25262848538928f 0x14042dc494b8716) (w 0x17e44a345018c32 0xaf449d88d4928f 0x10ec2a683c6929b 0x2546221890e929f)))) (q (q (q (w 0x1a32487c0bd121d 0x1a361b583d911b2 0x2366311862710a5 0x43e15e810f1101) (w 0x254e3ad81010f89 0x255630c85db0a51 0x255e3a981010f79 0x2566407835f1081)) (q (w 0xe92020c041010d 0x15ac2d4408786a6 0xe8e1a983a2874b 0xe82287c3570a1d) (w 0xd441c143a186a6 0xdfe1a8837e8707 0x162a1c0c3510701 0xbe4087458b8ad2))) (q (q (w 0x15de2b08576821f 0x7a22bac5610ae9 0x6ac0f641e98356 0x7ae0d581ea83db) (w 0xdaa15dc1ad0575 0xd2c1c9436b8692 0x7060d481c08727 0xda22cac5630b29)) (q (w 0x158c2cb43698692 0x164e2b185928b2f 0x70a285c5650a15 0x6a40e241c38352) (w 0x16a62f788cc838b 0x23f2466c5e911e9 0x17cc49648f58bde 0x24b608088f691fb))))) (q (q (q (q (w 0x24624aac5e912a9 0xfa4430491981ea 0x217e304885e90c3 0x1231cc6390009) (w 0x18dc00246318c62 0x18de3388238800b 0xaea11cc6730471 0x1a0415d46718cfe)) (q (w 0x19ce34d83d88577 0xf6233fc69d07b1 0x1a8c1ec46818d42 0xf6635283d88d37) (w 0x142a34ec6b90a15 0x1ad428546a18d6e 0x1a8e36886068a17 0x181a352c6cf0c0d))) (q (q (w 0x1b2c34146078d92 0x199e36586668d07 0x18da349c6cb0d25 0x1b2c33946378d96) (w 0x142e365850a8ce7 0x1ab2303c6cb0c0d 0x1b3431846ad8d9a 0x8e636682388c63)) (q (w 0x198233fc6cd0cfd 0x1b1c33546618d8e 0x1a5636386948cd7 0x1a02002c6c30009) (w 0x1acc34746818d86 0x1a5e35986968d1f 0x1a6a31cc6b30c71 0x1a24325469b8d66)))) (q (q (q (w 0x199634486648c97 0x1912337c6890cdd 0x1fdc00946458d12 0xf8e1f180128d13) (w 0x4a1aac3550025 0x1d9c009435186a2 0xd1e1a380128d67 0x4a1a9c3530025)) (q (w 0xf74009435786ae 0xfa61f4801287bb 0x4a35ac77b0025 0x1f8c00946b78fde) (w 0x1b0e3e480128d73 0x4a363c7ff0025 0x1f9c00946c98ff6 0x1b363d880128d97))) (q (q (w 0x4a367c7050025 0x1e5c00946d18fd6 0x1b9637280128e0b 0xfb2009c7270025) (w 0x2c1f640118022 0x3e00783ec8017 0x1a821f6c1af0d39 0x6bc285469d835e)) (q (w 0xf7e1ef8860835f 0x242a285c5f910bd 0x2c1aa46a18372 0x4243614727801e) (w 0xcbc43147678222 0x6e445382cc8ef7 0x15fc27187268f2f 0x11b4228844f0ad2))))))) (q (q (q (q (q (q (w 0x1c9e2f584c908ce 0x1ec615a82b311a5 0x10ec2a983730791 0x250c01181d48f93) (w 0x4241a847e385ae 0x40417147e78222 0x17ec2a047eb865e 0x15f419247ef83ee)) (q (w 0x24cc16b8523057e 0xc962aa81cf0be2 0x1fde26e84e3001d 0x100c2c5c2610b15) (w 0xb5a3fdc46d08ca 0x22923ffc1cf0582 0x15641e3485f9166 0xfdc45048618876))) (q (q (w 0x146c28e8561049a 0x1e641c587a2914f 0x153c2cc85b49217 0x112c1c6863292b7) (w 0xb5a225c47308ee 0x17b415e895d839a 0x162e2c5861892bf 0x162a4b0c45106a1)) (q (w 0x18244b1c4630806 0x259626485eb10ca 0x8a41768337115d 0x16642a7852b0456) (w 0x1462114c1f70bf2 0x7dc29f422b86b2 0x22be1ac846a8a57 0x111e223844511a1)))) (q (q (q (w 0x234a45ec8bd059d 0x51a4b3c1dd03c6 0x7844a0409b8136 0x6ac0d4820c828f) (w 0x25ae253845a92d3 0x4824b6c1ed0419 0x144c2e4496f81de 0x25c60f085388a27)) (q (w 0x25ce06580dd068d 0x224a4bac3990781 0x2a431c497789a2 0x3c00886c292f3) (w 0x77c172497b8016 0x21a62f9886883bf 0x25f61a6834908b5 0x158433986bb0ae9))) (q (q (w 0x260600e851e92ff 0x15d2353c6730d4d 0x18f43484983849a 0xda61a4801d06d2) (w 0x14e24c2c5650a35 0x6a410749878b8a 0xd9446f49898356 0x16642dc45738ae6)) (q (w 0x263627687429317 0x25024c7c0370a71 0x49a4c8c26b04ca 0x146a027c04f016e) (w 0xd9422349938a12 0x111e4be845d08c2 0x16ea01ac035131d 0x142428c498f8b32))))) (q (q (q (q (w 0x265e0a48168932b 0x83a4c0c1bb1301 0x19e435f499983b2 0xda233cc5611306) (w 0xfec28c499b88b2 0x267e2f9881c933b 0x26124d0c5090069 0x3c35b49858ac2)) (q (w 0x267a35bc00b0022 0x374363499f8bda 0x269605381209347 0x1f744d3c31f0e45) (w 0x26ae31487cc9353 0x25ea4d6c07902ad 0x18843ee497b8fb2 0x159428c49af8c52))) (q (q (w 0x76417a49b18ac2 0x8ae115846a9367 0x26d614582930ced 0x44005800f0d95) (w 0x111422d49b7904e 0x146c2df86149373 0x14724ddc24d0496 0xe6c1e349bd8a12)) (q (w 0x10041bf49bf8a9a 0x24065846708d2 0x16762ce85429383 0x25aa1bfc00b06fd) (w 0x3c364496b888a 0x143a4e1c84d0022 0x32c234450f8ada 0x271e2cf858c938b)))) (q (q (q (w 0x27262bf84d110c9 0x272e2d0833d0c39 0xb8a4bec97d0fc1 0xb824e6c0ef065e) (w 0xb924e7c32d03ca 0x103429a49d183ce 0x1b042ca440f881e 0xd241d787de93a7)) (q (w 0x3bc47b49d58696 0x14329810491ef 0x106e20d80868ca7 0x275e03480d3027d) (w 0x1e3a4ecc5f911f1 0x15e430c49db8c46 0xe2c1af83b093bb 0x24ae01e892a93bf))) (q (q (w 0xd524f0c57b0b79 0x40442c49e380c6 0x4e401d813e93cb 0x279e49985268077) (w 0x27a6316868b06d5 0xb5c0eac94303a9 0x27b6227846a93d7 0xe924f7c50d0a45)) (q (w 0x10c10043a5883e 0x806128897e8087 0x112c07580f30c79 0x118a4f8c69f07b2) (w 0x16f24f9c48706e6 0xd7c23049f58876 0x27e628685e693ef 0xae231802b08cd)))))) (q (q (q (q (q (w 0x21da4fdc0b30241 0xd2c43349fd8912 0xe5c29e4867869a 0x1ee03d814c872f) (w 0x1f941a6834b08e1 0x440058346829b 0x280605e82ce93ff 0x26f23ffc5f10ffd)) (q (w 0xd2c1d84a038372 0x97c0e943b18692 0xd3c1a58970940b 0x281e1a5887892e3) (w 0x1f92504c37308d1 0x28362708a0b8c5e 0xd341a5847d1415 0x283e15882ce9417))) (q (q (w 0x1862508c4e10fd1 0xd2c5064a138afe 0x18244e54a0d869a 0x232e0cd88ca942b) (w 0x1b60cd806d0269 0x66e233840108d1 0x13843a2877b0fc9 0xe6c3f24a1789ca)) (q (w 0x286626384648737 0x25da504c5ef1411 0x25de226847f0bd6 0x24162f580d11209) (w 0x277250dc42f0791 0x285c3ca4a1d8bd2 0x1ebc31187fd063e 0x1f8405a845e943f)))) (q (q (q (w 0xd3450f87251416 0x282e3e387af0692 0x1f842418a070fc9 0x1f8650587030912) (w 0x2772503c6230f8d 0x188c3fe89dd8c12 0x1192505c5f10f8e 0x1eba50fc0d706e6)) (q (w 0x1412506c703141a 0x108c38186e3034a 0xec44ea805700aa 0x24bc29f43b18fbe) (w 0x16ec154827b04fa 0x6942fa859904b2 0x25c43f885050dc7 0x6743a247df8ef2))) (q (q (w 0xd2c31788670e06 0x23543fe4745869a 0x1fd415087c70c46 0x10ec3a2850490cf) (w 0x18dc18082468e8b 0x16dc32f82a50542 0x9442c782710382 0x146429a85390ae2)) (q (w 0x25c43bc85590a3a 0x1d143f289bf0fe2 0x1fcc3b287f50696 0xb241a783490006) (w 0x114423345b78876 0x1d962f989730e8b 0xe0c20188670b79 0x10ec03283470eca))))) (q (q (q (q (w 0x1fb42db83bd004a 0xd1e3d787e11416 0xef41a387df1419 0x10ec50587ed0b6e) (w 0xe6a1a3c7af0fc2 0x1b8c1df87030c5e 0x1de44b887f10a9a 0xe6e21d834d0696)) (q (w 0x15641e480731419 0x10ec28283470736 0x15d21a3c7e10f5e 0xf3433286bf140e) (w 0xe6c1d881c08737 0xd1c28e851904a2 0xd240018a0b0fda 0x16ac16487e1069e))) (q (q (w 0x137c00789fe8007 0x12f426384710fca 0xd343fa834b12fa 0x16e2001c003094a) (w 0x29c09b434784fa 0xe6e2288a08869b 0xc3fc86270f8d 0x1ebc50b87c68007)) (q (w 0x4e2001c0030f2a 0xac443543b1819e 0x154c1b983be877b 0x16d21e6c395085e) (w 0x8142ae44df8b46 0x18c20b83c08b6f 0x1c0e20b85b88dc7 0x287a3b2c2b11401)))) (q (q (q (w 0x18a43e347798916 0xe00187e90f2b 0x1ebe06b84811145 0x28423efc5e10a41) (w 0x281429047958f2a 0x1f862e785e10a4e 0xf220a6c7950299 0x31c1cd47958876)) (q (w 0x444031813c8737 0x1fc62f489dc8fdb 0x1fce26485eb08c5 0xbc23fac4c910c9) (w 0x17cc16b47f983ee 0x17c416b486781ae 0x31416b486b857a 0x4f2451c5f1039e))) (q (q (w 0x25c6246892f80e6 0xbd24b9c25d03a5 0x21aa4bec5f90676 0x271a435c2f7039e) (w 0xb92218c3db0862 0x4435c49bf82be 0x1ae640c800f0016 0xb94194809911a5)) (q (w 0x14f2469c2e1139e 0x17d42a149c78bea 0x74a4eac5990a87 0x14343f749dd805a) (w 0x63c0bf86d88fdf 0x2bc05f863c82ff 0x3c00886ce831f 0x3a4ffc7150016)))))))) (q (q (q (q (q (q (q (w 0x2762502c42d0866 0x57c17149d99166 0x9841868246940f 0x2c4e14a0b8c32) (w 0x5b44fd49c3909a 0x284642689d8941b 0x250a3d8c7b1059d 0x7c3294a1781a6)) (q (w 0xb3c16982b1056a 0x152c3f7465388b2 0x173426388928fdf 0x77c0e148938bc2) (w 0x19d431c86610206 0xe423a41c38cee 0xe4a0efc10305ca 0x1a6c3524661881a))) (q (q (w 0x17cc06e895c943f 0x28864a1894681bb 0x1472511c6230ec5 0x18a43b14a2586be) (w 0xbdc069895e944f 0x288e511877092bf 0x28a606280d30d65 0x1d8a515c1810241)) (q (w 0x16844ec4a2d8c4e 0x28b43b786230ee2 0x1dc63b1823b0eda 0x24e21f81a50125) (w 0x288a516c4fb0271 0x1dc63b8876d11aa 0x1cea511c29b12d1 0x28be073810110e2)))) (q (q (q (w 0x28c60d681ab05c9 0x28c4517804b1311 0x1d8427087690eba 0x28a409c4a338ee2) (w 0x28bc39d8061033a 0x1dc43b080e70202 0x1dc451887609453 0x13843b48a331452)) (q (w 0x3c00886b29453 0x108420384a10016 0x10fc04980950a0a 0xa2414c86db034a) (w 0x26244b4876f0096 0x1d743b1876d1446 0x1cea04aca2905fa 0x1d84518810109ca))) (q (q (w 0x25424187690ee2 0xb9407a8768812b 0x1be40d681ab09c2 0x2563b88761012a) (w 0x6ae2cc85f511f1 0x25604a8a270ed5 0x1672036c2fd00d9 0x18409a440783e6)) (q (w 0x6a416644218222 0x2560d680950ebe 0x6a62f7837308d5 0x241a0d6c48d1131) (w 0x1cc247459d891a 0x1152359c139026a 0x1cc09b4455814e 0x1be620b85048db7))))) (q (q (q (q (w 0x1cee21d84870a09 0xaa23aec3270355 0x16644ec475f84ae 0xd3c34e47618b02) (w 0xfb61a783ec8d3b 0xe6a0d7c34f035d 0x17cc3d7434f8916 0x1d8e24388928737)) (q (w 0x27ca3b4c4870f91 0x11fc1e6476b8bde 0x1db617e88a2879b 0x1082203c54f080d) (w 0x13041ef442185f6 0x1dbe2f989c087bf 0x392218c3e70861 0x1db2004c0e10012))) (q (q (w 0x11443b740e18582 0x15ce25a857281cb 0x1db625384ad07b1 0x1dbe04a80b112f1) (w 0x235a3b8c0e710b1 0x2544f447af8372 0x224e26787228f93 0x1e0a29ac38b0a69)) (q (w 0x22663dc882f028e 0x1ada29ac5090a69 0x17e42f346b7907a 0x189c3e948a38c12) (w 0x1f14087875a920f 0x38a4b4c7ab0e32 0x2342071c00d000e 0x216423880eb071e)))) (q (q (q (w 0x12a422d48d1812a 0x18f43e4897987b2 0xae41724989812a 0x9c42cb42b981f6) (w 0x18b432680c09383 0x92c0e240c1812a 0x42c06281388c9b 0x27a607a89be8273)) (q (w 0x35c2f981d510cd 0x1884312885283ab 0x1b640c3871a93e7 0x5cc0be86d69447) (w 0x4437246d79446 0x1b96377800f0016 0x26da23ec47d0fe5 0x1ffc0724a2389ba))) (q (q (w 0x3c423940e58196 0x289e34c83928fff 0x162c514c5870c31 0x17342f0846a945f) (w 0x3c40bb81249463 0x244604a89109467 0x229a4b3c09512cd 0x25431648a7812a)) (q (w 0x1604a80048c5b 0x18f2318c0950c61 0x254319463d812a 0x18e604a86388c67) (w 0x19d233bc0950ced 0x25431b4675812a 0x8e604a82388c6f 0x111a225c0950895)))))) (q (q (q (q (q (w 0x2544504447812a 0x26d604a89b49143 0xda24cdc0951335 0x25433c4369812a) (w 0x27c604a89f08cf3 0x194a469c09511a5 0x2543d84653812a 0x63e04a818e8f63)) (q (w 0x7aa04ac0950385 0x1f120e1c6390cda 0x19da51ac71905f6 0x1fc0b44a378c72) (w 0x20840dc87809473 0x146c1fb85749477 0x28f60dc85091406 0x19dc32c8277132d))) (q (q (w 0x19024cbc6390c66 0x28fe02d86418c5a 0x7a633a866b03d1 0x17242238499143d) (w 0x2c00786d0943f 0x16ca520c8330022 0xf62521c57f086a 0x29c22e4a458c7a)) (q (w 0x230e2ef88c2948f 0xfb2479c8f30a85 0x29261c5838d031e 0xc8a327c6310c9d) (w 0x302120c23b0482 0x7bc47140c18132 0x1f72471c2eb10be 0x2912525c6270c3e)))) (q (q (q (w 0x116c05d80ad06b6 0xe341c3844312a2 0x1fe62fd87f8949b 0xdd406a848b08c9) (w 0x29460fb8544949f 0x15a42b5843b0b65 0x14ae2fd852a94a7 0x84a52ac5470a7d)) (q (w 0x13844194a578372 0x1a7c34a839294b3 0x29760f0894a94b7 0x1d5a52fc11505e1) (w 0x7841084a6193ca 0xac40f082e094c7 0x4f404f813e94cb 0x29a63128a4094cf))) (q (q (w 0x1f020bac1750249 0x17e4272882714c2 0x15ac2b7861d0bee 0x27a60f089e894c3) (w 0x10e176804305dd 0x289a535c5f50c39 0x6e43d34a278c7a 0xb942e3862e94db)) (q (w 0x1adc02a8a568c5f 0xf842a685471016 0x14821f0c3eb07ce 0xd4a1f5c52313ba) (w 0x15441554523818e 0x2776121823f0a9a 0x16ca52bc62310a1 0x17cc40c4a6f887e))))) (q (q (q (q (w 0x15bc22084430bce 0x15ac5374a718ada 0x8fc15482ab0ad2 0x18a44194a6f8486) (w 0x29be3ec8a6f14e7 0x296453ac6290fb1 0xaf4022897c94b3 0x6e42a287a70742)) (q (w 0x844109875703b2 0xf9c2b580571466 0x202c3c582890ada 0x296441385fb13ba) (w 0x29bc3ec8547107a 0x29de121823f0556 0x75615e82f903a9 0x1e9c16685c708e1))) (q (q (w 0x754536871503aa 0xe8400388791032 0x20f43c583e7070a 0x295a0eac715104e) (w 0x117c05382d70bda 0xbe4433881906be 0x6e43d382bd14e2 0x15140ec820d0362)) (q (w 0x209c53b871503aa 0x15b42b585fb14b2 0x2774405878b0512 0x29bc2a3883d0fb2) (w 0x756121823f0556 0x18a419f84e51065 0x29b62b5856f14d6 0x90c0ea87d9048a)))) (q (q (q (w 0x15bc2f5861883ab 0x15ac2954a6f8ad2 0x113423e452b8ada 0x29c6313884c88fb) (w 0x29de0ea87d90a9e 0x11c53b85f50a7d 0xe8253cc56d0ad6 0xf9e1f38a7914b2)) (q (w 0x15b42b585fb14a1 0x15ac53b854294a3 0x150c10c89c68a87 0x8660ea856d0ad6) (w 0x1f64122824314d9 0x8641f389dd0a56 0x39c09041d583aa 0xf9e43c88188433))) (q (q (w 0x14ae270882714de 0xe2c29584c907cd 0x294c40584e1104e 0x189c4288833109a) (w 0x21143ec86230c52 0x6dc10943e783aa 0x150e32080588a57 0x19061c881031235)) (q (w 0xf9c3ec855514e1 0x277627287569237 0x209c3ec80571466 0xcbc3ab4a5389c2) (w 0x18742fc84e50f82 0x29662b5856f064e 0x1d5c42dc10110b5 0x18742fc84e50f82))))))) (q (q (q (q (q (q (w 0x1384413856b0ade 0x7844c382e094db 0x29640ea88450f82 0x17c34449878fb2) (w 0x179c1748925027a 0x20642f784891202 0x11c407384410886 0x6942b6856f08ee)) (q (w 0x29b41c589870bf2 0x75442284e1104e 0x17c529871480bf 0xaa415585531016) (w 0x90c11f891b0f16 0x17e53a883307ce 0x15a4174c7f514ad 0x3c442c46898fb2))) (q (q (w 0x1f0419d87571203 0x1a2440c8a6113d2 0x138441381d5108a 0x1174073834c8eaf) (w 0x20621a6c44310b2 0x6b4252834d05d2 0x1c540d2848d00de 0x209c3ec85690eae)) (q (w 0xaa4155855d09c2 0x754121823f0f16 0x202c1c58878847f 0x2064313884d0ab2) (w 0xf9c3ec823f0d12 0x29d441984e1104e 0x17e02f81d5108a 0x1234413838b1015)))) (q (q (q (w 0x6c416941d58906 0xaa60dc82cc847f 0x84a155c2b30599 0x10aa174c1b50526) (w 0x2ac09143e78d4e 0xd9c28e442b81d6 0xe444a446898376 0x10fc37741e383c6)) (q (w 0x6360c681891066 0xd12353c6230fb1 0x10fc377829914b2 0x16e43ec818d0f16) (w 0x213402f85690ad6 0x6363ec8a730e2a 0xe2c40c847d104d 0xed41d9835906be))) (q (q (w 0x108c21f86ef00a6 0x202c422883d14e6 0x16e42ac854f0aaa 0x1a9c428818d0b6a) (w 0x15a42b5884d0fb2 0x22f20c6c71500be 0x7844df46a78172 0x3ac079863c8e2b)) (q (w 0x20f62648a6e8eaf 0x1f62426c0f510b1 0x18ba0c6c18d0c4e 0x18be07a80330062) (w 0x2112428ca511089 0x1541f083b30716 0x10fc40586ef0532 0x16d42dc84230876))))) (q (q (q (q (w 0xece02f85690ad6 0x140206cc0d911fd 0x17c2b4856b0ade 0xe140ea885087c3) (w 0xf845384501831a 0x1f6452b87d90bda 0x17e40518a2c87c3 0x18640c682f9057a)) (q (w 0x20f42b785690bda 0x1bbe272833e8147 0x117453080a70146 0x20f425288190886) (w 0x90c2b785ed0c32 0x295c2378569048a 0x28e3ec883307c2 0x17a4422855f138d))) (q (q (w 0x18641c281d50a02 0x13f427c84710b72 0x15b42b4856b0ade 0x2064221848d00be) (w 0x2984377818d0912 0x122440c82450486 0x20cc3ec8a57031a 0x7561d98a7080bf)) (q (w 0x202c039886114e1 0x1e2c52888450716 0x110c238838503aa 0x295c0c6883d1032) (w 0x27720c6c7a70fb2 0x6343e082b10fd6 0x28c3d388330fb2 0x1384413405f80be)))) (q (q (q (w 0x14da02fc83300be 0x153c10140a38b7e 0x17a0c6c22d044a 0x79c320405f94ea) (w 0x9b413a853683ab 0x83415789b283cf 0x81c1664203859a 0xd7c43f424391b6)) (q (w 0xc9c0ec88da848b 0x89e0eb82268767 0x8421f0c0bf0c65 0x13e61c980330072) (w 0x216423880370181 0x84a27ec14d0886 0x482280c0170376 0x116a2afc17701e2))) (q (q (w 0xe4423a45698f92 0x127a1c8c7570c7a 0x17244cd8307860e 0x23442ba86050a32) (w 0x2dc1c886bf0a12 0x116a2b5c4430156 0x259a2b6c365133a 0x47c17482110ad6)) (q (w 0x15ae05580b710b2 0x15be390897d0e35 0x159c11b86710b91 0x1cdc18f88d8846f) (w 0x252420885948c83 0x260c4c982071282 0x19c64c886bf0d8a 0x1bbe392831f0ff9)))))) (q (q (q (q (q (w 0x2d437783910ce1 0x14242b680ab016e 0xdac4bc47258886 0x13943ad478b8d22) (w 0x1d3a3e0c31f0f4f 0x15bc3e0889912fa 0x8d42ca894103b2 0x12642e482af0576)) (q (w 0x1ac436284bb07a6 0x142416483910c72 0xe4407588588723 0x11741fa83490abe) (w 0xe46221845f06ce 0x25023e0c4990b91 0x158c4c287d98412 0xe460f183908ffb))) (q (q (w 0x202e002823711a1 0x604255812101d6 0x14240f186230722 0x11741fa83490592) (w 0xe46221845f06ce 0x206618f86231091 0xe4441784e50ea5 0x139439e48278abe)) (q (w 0x209c3c1855f1067 0x202e221880a904f 0xf0a1c8c5ab0721 0x1441c286f1087a) (w 0x110c075842b08ea 0x202c255864088eb 0x12c23a483d8592 0x10ae41a883d0856)))) (q (q (q (w 0x11d634086af0975 0xe442ad86270855 0xd64288850903c6 0xd9c22e83f50692) (w 0x209a1c8c44308be 0x10ae288855b0b56 0xf0c2adc38508e1 0x1ccc0c081270096)) (q (w 0x117c1ac843b1032 0x189c42346818886 0xe44417842b0d02 0xf0c21d84908723) (w 0x156e2ad842b878a 0xd6408d846f08ae 0x1a062a6844308be 0x13e4357c3d30975))) (q (q (w 0x60434c86b110f2 0x12c09181270eae 0x117c1fa83490d02 0x188c296844308ba) (w 0x110c22f836706be 0x1a06313864089f3 0x189c41a84e50eb1 0x13e62af84f91033)) (q (w 0xd0c093804b0ab5 0x156e2a6811b08de 0x1ac425d83d30725 0x3cc3ab81810d32) (w 0x10ac0258123024e 0x209e08d846f070a 0x117c1ac84570ab5 0xe4427c88190886))))) (q (q (q (q (w 0xc7c39443918abe 0x141227cc1270302 0x13e448a843f033e 0x1294288862312b2) (w 0x46c237849308ba 0x20142af874908ae 0x2064221845f06be 0x18a43b883910abe)) (q (w 0x3ac079880a833f 0xd240c084ab0242 0x110c22e845f07ea 0x1c7418f89da8723) (w 0xd9c28483910927 0x67c164844308be 0x115c41384708723 0x117c1fa834906b2))) (q (q (w 0x1df42a6844308ba 0xe4440c86230f0e 0x117c1b3835f0abe 0x67e314819f0886) (w 0x202c1eb85ab0ad5 0x2ac05a86230dde 0x15b40cf80b703c6 0x2ae22182c90a12)) (q (w 0x1c921a4c05713bd 0x67c2d580ab0c46 0x67c05a86810692 0x1ccc18f88488157) (w 0xe4619d81aa8693 0x1e9c18f87210e36 0xe4441743498692 0xd243dc874f106e)))) (q (q (q (w 0xd2605a885901e2 0xd221c8c565046d 0x2d405586810c46 0x124a055c629033e) (w 0x2ae055819f016a 0x51c15c85631489 0x2134055419f83c2 0x12ac25489a88157)) (q (w 0xd2622180ab08ba 0xc1e2e083070575 0x1722249c99912f9 0x12a427cc601060e) (w 0xd2405a89a70fba 0x1a242b686391016 0x2ac16484430a12 0xd2642c80f301d6))) (q (q (w 0x1f442adc4e50e85 0xc0e18182ba8ad7 0x2ac4d384b10ad5 0x110c42c845d01e2) (w 0x1c9627287d08ddf 0x1bbc3a187dd095e 0x3c422180ab08ba 0x9940f646ef90b2)) (q (w 0xc52405c20f0426 0x1f5415e897d03f6 0x17c39187ad0e86 0x3c41a486ef016a) (w 0x7ee055885901ce 0x48a18ac31f0e41 0x1363ab863d009a 0x2ac3e3884d03f5))))))))) (q (q (q (q (q (q (q (q (w 0x48c05587768247 0x71411882ba8157 0x198c24c880b0b92 0x15c1c389f10cd2) (w 0x1f24318863907da 0x3cc07580f50eae 0x48e1fa84710696 0x83c2a481d90a81)) (q (w 0xd8400c801f0f96 0x1f542fd850d0246 0x1f4c2218471070a 0x7ee07a87ad0fae) (w 0x1f2400c801f0925 0x1d0c15e81fb0716 0x3d407382c90f5a 0x216407880f301d6))) (q (q (w 0x117c1fa84710696 0x84a0fdc44308ba 0x6400f804f0686 0xd2c1c587c90693) (w 0x141c881228927 0xd2c07980eb01ea 0xaf44be412388e2 0x124a2fdc7c50eb6)) (q (w 0xd24091449387ea 0x117422f81fb0926 0x3ac22184710592 0x1c920fdc85901e6) (w 0x12d422d83f109ee 0xd2c1c5838f1312 0x7b21a4c44308e2 0x19340e28211045e)))) (q (q (q (w 0xd243ee44939016 0x141c88743134e 0x19a431c86630926 0x110c238834b0c62) (w 0xcd41a243498592 0x19340e28231045e 0xaf418f856e866b 0x188c2fd456f862a)) (q (w 0xcd410781d90ade 0x18e434286630692 0x2dc08e811f0c62 0x2ac16481fb016a) (w 0x3cc07580f501ce 0x11c41a5885901e2 0xe2c3e440ab8886 0xd2c07980eb0246))) (q (q (w 0x202a05ac3f508e2 0x26c18540b78cde 0x47631187d68137 0x124a08fc6a50b91) (w 0x18c431c86690cc6 0x298c326820e8247 0x18e4513866303c2 0xd262a9842a83f7)) (q (w 0x15be107864d0421 0x17ee00c83ab0f91 0x18a439e84e50f05 0x216405580f10eee) (w 0x1a160dc82d28157 0x1a143c888810e7d 0x289c28485c9055e 0xd2c25d83d30932))))) (q (q (q (q (w 0x1a1431187928ddf 0x3d4073835f0dde 0x117c1fa80f101e6 0xd2c02686b108ba) (w 0x2164075844308e2 0x246442c46ef829e 0x1f142bc89548e4b 0x76440c88bb0f76)) (q (w 0xacc39289b50506 0xf5c24c85c9055e 0x129407880e70976 0x53c02686b106b2) (w 0x202c0d886390d3a 0x18c433487c90716 0xd2c07980eb0bf6 0x2d407a83f508e2))) (q (q (w 0x110c42c845f08ba 0x12a408e89f0809b 0x1bbc3e48387009a 0xd2c42c80f301d6) (w 0x117422f83f508e2 0x1ff41ec404d8886 0x1e7a05ac34b144e 0x1a1408ec73f09ca)) (q (w 0x1cba141c85901e2 0x27c2377c71b09ca 0xd2c25581810fae 0x1bbc2218471070e) (w 0xa0c2fd87c9024e 0x3c407980eb009a 0xfd4238834b10b2 0x136221845d08be)))) (q (q (q (w 0x84c1a182d30f25 0x13400c801f009e 0x472026c44308be 0x3c417f804d0172) (w 0x13608d80ab10b2 0x472027c0110e09 0x1c9642c828381e2 0x20c439ec4e50ea9)) (q (w 0x1d5e272873e8eab 0x13a3fec3d70975 0x1e4a413c00b001e 0x2e4342483d8c52) (w 0x17ec27a8126908b 0x117422f84ad108a 0x3cc1a5883d0172 0x110c42c847101d6))) (q (q (w 0xb4a026c0ab009a 0x3c441940ab837a 0x1343c1804d10b2 0x211631487768697) (w 0x1b0a026c04d0696 0xbe40ce89d70fda 0x3ec07c87ad0e86 0xc7c38c4097812e)) (q (w 0x203a1a5c6fd0dea 0x1fb60d68729063e 0xc0c338834502d6 0x172404e86390c7a) (w 0xc7c37743038a12 0x289c07c87a710a3 0x53431386410606 0x11c401b83f5094a)))))) (q (q (q (q (q (w 0xc7c41b43038696 0xc0e18188798e5e 0x19040b587ed10f1 0x6d433b8591068a) (w 0xb6c15b89b5041a 0x14240a381e10b92 0xc0c07d8639144e 0xdc252814d1352)) (q (w 0x13a181c34b08e2 0x14144908a050016 0x1c7c24681a10df2 0xc0c3cf88ef0f56) (w 0x126425584a90696 0x13422183d3092e 0xd9c28884a510b2 0x1bda027c05f06be))) (q (q (w 0x190607c830389ca 0xcf437f89e50ded 0x17d42d288f913b2 0x18f41ec838f0e22) (w 0x53418e88d50c82 0x17c2218471006e 0x1c7c31187188e3f 0x13437e87010e1a)) (q (w 0x13c1b383f510b2 0x1fb6221845d08be 0xd1243cc4e50e91 0x25044c9816b040e) (w 0x20642ca8575035a 0x1d3a43fc8790c4e 0x21fc087c7b9021e 0x287c1188235060a)))) (q (q (q (w 0xe4c284856b0b92 0x1b0407d809d01f2 0x19fc31e86950d76 0x5341ec869f0ce6) (w 0xdc22e83f5094a 0x110c22f835f06ce 0xbe418e89468d2b 0x1b0602f87dd0f5a)) (q (w 0x21fe02f82f9128d 0x153447fc43b077d 0x1ef448dc48d122b 0xc7443f88f10f86) (w 0xec2492c3590c4e 0x21fc39043b185f2 0x2526073831d063e 0x5a40a189b50689))) (q (q (w 0xc9c35584bb02e2 0x3e417986390c5a 0x1f144b485f505f2 0x53436089251092) (w 0xe141fa80e7009a 0x21642218471006e 0x18b602783670a22 0x6741df854d0ea5)) (q (w 0x249624681ad0876 0x24944bcc4e51269 0x156c313897d90f2 0x254a4c3c35f06b2) (w 0x27944c3498989ca 0xe14252862d05b2 0x1fb434a838f0826 0x216422e845f009e))))) (q (q (q (q (w 0x1b42316c44308e2 0x285c4a181fd018a 0xbe415e887f1176 0x272c46a41fd905e) (w 0x17c3048627106a 0x1ee44f2874f10ff 0x20bc2f685f503fa 0xe3c31687d1106e)) (q (w 0x11c442c80e70d2a 0x110c22e845f009e 0x189c3d4462d8fda 0xe3c3d189150d2b) (w 0x3e408e4987870a 0x12344c383d90c7a 0x18b43cf88ef0f26 0xdc1fa8359029a))) (q (q (w 0xd9c288885908e2 0x110c22e845f009e 0x184c2e4462d8fda 0xe3c1ec863d013a) (w 0xec24cdc0370a12 0x225439187ad0342 0xec61af80e70c46 0x1f6a4cec6111495)) (q (w 0x25f2492c7cb124a 0x18f41ec838f133a 0xec416c89e501f6 0xfd41ac84a5029a) (w 0x110c2388037070a 0xec61af836710b2 0xf6431e80f90ead 0x23bc3c9848d130e)))) (q (q (q (w 0xfd41ac814d0762 0x21642218471006e 0xec602783670a22 0xf0c1df81330fc5) (w 0x1d3c2748a41086a 0x178c0fe87b913ca 0x15342cc853d0b9a 0x102c2fa899d106a)) (q (w 0x33c4cd8a5b105e 0xec43cf88050e5e 0x13c3f6862d12a2 0xfd41ac80e7029a) (w 0x11c401b838508ba 0xd7c1b3851110b2 0xc0a027c44308be 0x139438d413393ca))) (q (q (w 0x8dc0cf8a2683fb 0x15942e4809d000a 0x13c2b383d507ae 0xfd40a6836706be) (w 0x11c401b845d08be 0x1722027c8590886 0x19ac24942378a5e 0xec6339869f0cbe)) (q (w 0x1c5c00f829b0425 0x12ac2fd8a1d0e3e 0x1c641a586410c12 0xdc1fa84a5029a) (w 0x1bf442c844308e2 0x124a2f1c70f0e1a 0x1994337863d01f6 0x13744ff462d87b2))))))) (q (q (q (q (q (q (w 0x117c31185e28fc7 0x178e380844308ba 0x1f243e58895012d 0x172416e856e812f) (w 0x1e4c25589a68fdb 0xe1c1d5838b0c5a 0xfd43c987dd012e 0x19bc2494097806e)) (q (w 0x6be0d783ed0cbe 0x21c204bc0970fa1 0x12c390871b05f2 0x1724298856f063e) (w 0xe3c34684990956 0xdac34886650886 0x18b643c848d07ea 0x181c19a823512d9))) (q (q (w 0x17244a48299030a 0x124c34e83d300b2 0x39c221862d0726 0x25a408e868f013a) (w 0xdc3e480fb01f2 0x1a4c3338683029a 0x1a4432286650d16 0x47408783f506d6)) (q (w 0x5343e480fb01f2 0xec2087c03707ea 0x2740d785c90932 0x12643f6409d8246) (w 0x18e41ec83ed0cc6 0xe2c04e80fb0c7a 0x25c08783870756 0xdc1fa814d0886)))) (q (q (q (w 0x156c08086c0812f 0x27607387930fa2 0x1f12087c2f91175 0x1ea20d7c10f062a) (w 0xcd63d587a10fe2 0x12ac2e482af035d 0xcac0b441af8932 0x41403f81711222)) (q (w 0x1aac328864b0976 0x19cc34f83d91142 0x2dc1f6407f829a 0x5a205bc20f0a62) (w 0x4140b8832b0286 0x1ab411c863b0976 0xe3c40586690cda 0x2dc0d7807f0826))) (q (q (w 0x99401b80e70886 0xa4c14c820f03b2 0x1a5c34e407f8426 0xf4c24c83930b92) (w 0x41614d897c816f 0x20d40d7c54913a9 0x8e64168805105e 0xb644f281e1020a)) (q (w 0x27414d833500fe 0x7c109820f03b2 0x25c00083610032 0xfd41ac84a510b2) (w 0x62218471070a 0x33c17c82bd1441 0x1f4c39187ad0be2 0x39c311805f0f26))))) (q (q (q (q (w 0x1f2400f820e8033 0x1fe2fd838b03c2 0x1f441c28a4b1249 0xd841c38a44812f) (w 0x41624688ca813b 0x1fc04e8623012d 0x12a400c89e501f6 0x534000861112a2)) (q (w 0x117c1fa8359094a 0x110c238803708ba 0x13402785e310b2 0x152428689308003) (w 0x1fc4311884e8033 0x129403fc6271096 0x20ec3eb844308ba 0x2282000c04f0002))) (q (q (w 0x26a2027c38f03ba 0x20f425884af0c52 0x203400c8846812f 0x6bc4244019907e) (w 0x25c00041af901e 0x2912000c44308ba 0x25e05d84ab096e 0x77600b801b0425)) (q (w 0xdae38c82f90f89 0x43c00b801b1331 0x1eb425c82bd09fa 0x1c0442c80e70d82) (w 0x124e4f2855a8763 0x43a1d8c7d10762 0xd2c18a85e3857a 0x9842dc43158c22)))) (q (q (q (w 0x10fc17a861b1166 0x1b5438b82bd0bf2 0xd2e02f870d0dfe 0x188c303c5e30f89) (w 0xe1c1f383b48c5b 0xc54316834a87cf 0xa2414c829b03b2 0x5c00d81dd041e)) (q (w 0xc5642c80e709fa 0x26d4108808f00b1 0x5a4198832b03da 0x10342098387071e) (w 0x190c3348391012e 0x193c3188639000a 0x2ec0a9815502a2 0xdc04c814d062a))) (q (q (w 0x16642c844308e2 0x20da0aac3030e19 0x1722181c75b09ca 0x21e218ac5670aca) (w 0x414406434b835a 0x6841a586f1126a 0x15344ea462d81ce 0x191641a88050c77)) (q (w 0xc541f3862d105e 0x1bbc18184b50952 0xb740f0885102aa 0x83c14c829b03b2) (w 0x13f400b801b03ba 0x116425280a7029a 0x110c238838510b2 0x55602c89e505b2)))))) (q (q (q (q (q (w 0x776389871f0e19 0xf9e0ce81a50db1 0xe1c04b89b11075 0x116425287f10696) (w 0xa6414d897907ce 0xfb214dc0370132 0x25c33a81b5071e 0x1a9418a820d0b92)) (q (w 0xca419682db05be 0x12ac0a98443068a 0x18e4319863d0972 0xfb601b80990176) (w 0xe3c43f85f5105d 0xa6c418874f012e 0x12ac4f282d903ba 0xdc04c80bb096e))) (q (q (w 0x2164221847107da 0x55425c8303029a 0x1341d8805913ca 0x123440740598002) (w 0xeac44a834c83bb 0x110c238845b0096 0xa3614686748537 0x48a181c1b305a5)) (q (w 0x242a091c01d06be 0x14a4292850d0aa6 0x10ec2a983be869b 0xe2c405462d891a) (w 0x23c2a1464b8756 0x13c335880a8ca3 0x1f0a027c20f0cea 0x142a332c8f10fe2)))) (q (q (q (w 0x1cc441c883f0ec2 0x237439b466b80be 0x19ac4aa85790cdb 0x199602f83590cca) (w 0xa3c10882710b5d 0x166428689c68ce7 0x210442486838a8e 0x18ac332868b91b2)) (q (w 0xacc33b82630ce6 0x12ac25485c90aee 0x2741d4869d0932 0x17ec3e483a70716) (w 0x110c0d881b90366 0x18e41c283f5094a 0xb4c31e86d30d7e 0x117422f80e7029a))) (q (q (w 0x21642218471006e 0x1a3e27287508d1b 0xb4a348c2b5059d 0x1a36348868d036e) (w 0x1a8441d807f0fad 0x1174252868d0ac2 0x1a6c34e407f8886 0x47a2b0c3870716)) (q (w 0x47e1c385610d36 0xd1203fc07f0001 0x844198854302f6 0x18e431989b50cea) (w 0xcac1854561829a 0x292434e85310ac2 0x110c24c849b0b92 0x2fc0a680af0c72))))) (q (q (q (q (w 0x1a3616581b30372 0x211a335c66b0f75 0x28bc3e18a111226 0x189c33585e9143a) (w 0x1a8c180868b00be 0xe2c52485c90bfe 0x188c1c280bd0886 0x5344b385608603)) (q (w 0x201c0d6883e8ac3 0x1412345c82d0e1e 0x1c5c41a843d091a 0x1a2a349c6f1101a) (w 0x6b44074697943a 0x1a4c34b88370e32 0x81c1a2816b02f6 0x1a5e2e485370bfe))) (q (q (w 0x1c3c39881a10d15 0x694349468b905a 0xa644a28717106a 0x1a2e3f8868a8d37) (w 0x203c350c1a10359 0x1a2c41b87190e72 0xc2c0b083450d36 0xcac2ca86970b7e)) (q (w 0xc045138561046a 0x1a3425d83cb07de 0x110c0dc81b30596 0x2fc32780e7017a) (w 0x63c36286b1015e 0x188c252814d006e 0x1fc433643018c4e 0x19ae02f86270cd6)))) (q (q (q (w 0x1a36424854713a9 0x98c335884111b2 0x26d410681d903da 0xe2c16686230566) (w 0x19a431c8385017a 0x129405780bf0c62 0x80e2fc82028cd7 0x1f12352c6270f86)) (q (w 0xc9c352868b0406 0x84c2a1817b068a 0x53431c82b3136a 0x19ac16686270c46) (w 0x53405780bf017a 0x39c1808797094a 0xdc05780bf0c9e 0x1ff2101c459029a))) (q (q (w 0x2f4311820307a2 0x53401b818f0d62 0x165c10585ae8407 0xfec1f98235076a) (w 0x126431584bb0d46 0xe2c52485c90c26 0x1ac405e8443070e 0xb2c22c86d30d8a)) (q (w 0x17241c7869c8417 0x110c25a86130f16 0x184e2fc82f48603 0x17e41d2c3a511f1) (w 0x9e4193866b8f5a 0x8442d785430112 0x16ac0a68263051e 0x27642d3897a8113)))))))) (q (q (q (q (q (q (q (w 0x186411d87ad0b0a 0x17c2f486090cd6 0xc9c18586748b4f 0x53431985a70112) (w 0x14b429785310b56 0x126424d80b70b92 0x182430c8571092e 0x16ba044c4a50bd2)) (q (w 0x126e10380b78a66 0x22ca297c05f13b1 0x13743e8453380be 0x14b42d3c5330b4e) (w 0x22425d83cb144e 0x182430c87ad04c2 0x16ac4838a4b0bd2 0xb2c10583010c56))) (q (q (w 0x18e405e84430366 0x1b4c35880bf015e 0x226252814d031e 0x82e14b828f0ce9) (w 0x16bc180c3fb0aed 0x8340f689c1045e 0x1a7a1fdc62b0416 0xfea254c4b50952)) (q (w 0x202c1d684a90556 0x1afc31983870716 0x19a40c786d30d8a 0xeb605780bf0c62) (w 0x9841fdc5330c25 0x83430c81d90f5a 0x292c10585e90c12 0x253a335c62b120e)))) (q (q (q (w 0x1c043ea87cb112a 0x8340ec82390032 0xa3614a828c8473 0x202c02585430472) (w 0x12d430f878b071e 0x110c15782b30cd6 0x63c3698633070a 0x2bc05f86310cd2)) (q (w 0x53404483ad094a 0x1f5c3cb8089059a 0xdc07384590406 0x14342a385408113) (w 0x210446c88490bf2 0x1cc2101c6230f8a 0x1cca11cc82d099e 0x15e4294850d11ba))) (q (q (w 0x19b41d6c05f0bd2 0x189c1ac86650472 0x98c0ec820300be 0x18144da86750422) (w 0x29241ad869f0b92 0xe9c1c3838b0756 0x6c41c280bd0886 0xd12101c2cb0366)) (q (w 0x16fc34d830b02c2 0x58619586970d16 0xc2e40284cf0e51 0x12d62bc85530a49) (w 0x12d441a84cf0e6d 0x6c40b082390616 0x2364316880e82c3 0x58441b87191082))))) (q (q (q (q (w 0x289c2b082350b2a 0xb2c10187c90796 0xe1407380bd0366 0x2bc31c86330c9e) (w 0xdc0c786c5017e 0x22422d8359029a 0x58631386230886 0xacc4da82530ac1)) (q (w 0x289c166814d0c72 0x1f241e583f707f2 0x19a432781610c96 0x2bc05f80370c62) (w 0x110c044845b029a 0x212c26787f082c3 0x20c439a883b109e 0x189c31180bd02c2))) (q (q (w 0x2d40b1849e82c3 0x7b40bd838f068a 0x84c106822f0a86 0xacc28d89b50aea) (w 0x18e432785c10b8a 0xdc31886690d7e 0xb340dc8985029a 0x5840dc835f06ca)) (q (w 0xdc0c786230c4e 0x116c0a680bf015e 0x110c42c84710112 0x15dc3398674816b) (w 0x172430086050c56 0xea4524835b0d3e 0x6cc22183870756 0xa6c1a441618596)))) (q (q (q (w 0x11c41c2846f08ae 0x12c221845b06b2 0x5ac3e987cb0fb6 0x9d413589970422) (w 0x16fc33a89670a6e 0x193c31586150c06 0xfdc1e787d70c66 0x116c3e483cb144e)) (q (w 0x11c40a68859006e 0x14bc3d642038886 0x1f4211cc609145e 0x17a411c826b9126) (w 0x185c2d387ac8473 0x14dc28385290b0e 0x126c2f482390b1e 0x80c2d589071496))) (q (q (w 0xfc41fb8a270a5a 0x5843e483cb07de 0x2bc31981b10366 0x63c36986bf017e) (w 0x116c1ac814d006e 0x110c42c84710112 0x58605e80b50fae 0xfe41fb82530405)) (q (w 0x18c4334864b0f92 0x53442c8471006e 0x80a129c44308b6 0x53431886690c96) (w 0x11c442c803708b6 0x65451c42038886 0x8bc14a81490666 0x193c12982030462)))))) (q (q (q (q (q (w 0x197432c86490d0e 0x1f241e783cb0c66 0xdc31886690c96 0x110c22d885908e2) (w 0xaac1054195829a 0x292c11c858f0b5e 0xfdc3e981950b56 0x192c3e483ef07e2)) (q (w 0x63c369863302c2 0x2fc01b86310cd2 0x22422d814d015e 0x1f5c221885908e2) (w 0xbfa0b0c0bd016a 0x6562fc82f10536 0x65438088b50e45 0xb2402682cd055e))) (q (q (w 0x764109885901ce 0xa6c3804195841a 0x2f40ca87ac8407 0x2240b081958372) (w 0x21642218471016a 0x83a105c07f009a 0x19d414682650a86 0x26ec155814d0c66)) (q (w 0x2bc05f862b0416 0x53401b818f0da6 0xd7c0dc80b50fae 0x11c4044845b02c2) (w 0x110c026807f10b2 0x6560ca807e8417 0x264c11cc5431015 0x82c0ca85ad053a)))) (q (q (q (w 0x2d40b081b906be 0x18c4334808908b6 0x2bc42c8471006e 0x1340a68443017e) (w 0x16419a408980fe 0x58c0ab40b5894a 0x19341278161868a 0xd120b1c171038a)) (q (w 0x84c2a1808f02ca 0x55a047c171029a 0xfe404789b50286 0x58c32587c907e2) (w 0x5c433486630722 0x193c3188639000a 0x2d422d801d0182 0x188c044804d029a))) (q (q (w 0xdc03f80990c4e 0x23e42c844308e2 0xe3c0b4875d0f45 0x25c3d587a90826) (w 0x2640a6805902a2 0x21642218471006e 0xcac198867482c7 0x5940b8834482cb)) (q (w 0x26b20cac14d0c66 0x6544da82990286 0xe440b1845b06ca 0x18e400281710c8e) (w 0x6d4060864f0c66 0x224026814d0036 0x1fc04c86270c46 0x21642218471006e))))) (q (q (q (q (w 0x24c36f4143811e 0x83402582890532 0x15140ec8041041e 0x142427187a30b32) (w 0x14742fc84e50a0e 0x1e7c37e87910f52 0x1fc026805908b2 0x11c41c286270112)) (q (w 0x1060a1808f0886 0x6542a1807702c1 0x5c404c814d0426 0xa64338823880b3) (w 0x18f4318866900b2 0x741b280c10c9e 0x2614020845b11d2 0x11c401b808f0286))) (q (q (w 0x188c31388590132 0x1fc026814d0886 0x104c0b440418112 0x1660a98151012e) (w 0x1f6c3e9862d0f95 0x180452687d10e02 0x1b4c1c2862b0c2a 0x116c1ac814d0c7a)) (q (w 0xeac091408f8886 0x8dc2d740938716 0xf3c1f88a270d46 0x187c04987c90796) (w 0xccc02c845b011e 0x8c411782510576 0x198c1c881c50c9a 0x18cc31c80050d0e)))) (q (q (q (w 0x6c060864f0c7a 0x11c401b8099029a 0x1e4a02cc8590886 0x2dc10641238762) (w 0x1eb42f18700816f 0x150c2b781d90f26 0x16431580b7053a 0x198c31e86d301ce)) (q (w 0x289c1fb83f10c72 0x24c00e87c90796 0x53401b812308b6 0x216404c844308e2) (w 0x2de301861480b3 0xfdc02c861f011d 0x30400287c90722 0x48c22d801d0126))) (q (q (w 0x11c401b8099029a 0x253202cc8590886 0x1e4c3d6870105f2 0x17c02680410112) (w 0x306525862a811f 0x1f2c3ea88951229 0x50e3e887010fb6 0x1ea4477891b0f45)) (q (w 0x50a0a8c3590f3e 0x13e41ec415386b2 0x187c0a9838f0a12 0x1b4c1c8808f0182) (w 0xd9431e8639000a 0x48c22d88e9003a 0x11c41c2803700b2 0x53422188590132))))))) (q (q (q (q (q (w 0x104044807f009a 0x1661e586ae8083 0x1fe136826f02d1 0x834134826702d1) (w 0x1944108407f80fe 0x5bc0b44089829a 0x25042a1827504ee 0x51451389670422)) (q (w 0x534319867507a6 0x30630285c8811f 0xe2c1ec866f03d9 0x1a743e04153870e) (w 0x117c0dc83f5013a 0xac418a889b08ba 0xed20b0c38b0886 0xca41f988db0412))) (q (q (w 0x172424c86a30976 0xac422181b91492 0x9e20b1c4590d62 0x26d419681db04e6) (w 0xd6c04e8605012a 0x58c524845b0b92 0xe1c1c5859302c2 0x1b1431c8443062a)) (q (w 0x6e41588a010c7a 0xfd43e440958366 0x234a0b0c45d08be 0x1642b4416383c2) (w 0x5840b18a270796 0x235c0dc81b3012a 0xc5431186271402 0x18f435884430562)))) (q (q (q (w 0x17a430b8528812b 0x656080856a82df 0x53407d8103012a 0x2fc0db889a812b) (w 0x1d6204ac09503b7 0x1a3c272875b0fe2 0x20d43f8882c8413 0x1d4a104c209106e)) (q (w 0x175428688d5142a 0x17a42bc834d02de 0x5be1c2868d00be 0x20b2105c68f12f2) (w 0x824105883502de 0xea410885af03b2 0x25c22d83590756 0x8bc11982510b2e))) (q (q (w 0x110c0d881c50c9a 0x18f4362810105b2 0x3ec31c83870cc6 0x25a104c38b0206) (w 0xeac16e845b062a 0x1722105c213041a 0x1e416e8157093a 0x116c1d5835b041e)) (q (w 0x189c14c8343016a 0x18cc32c86470202 0x82c1c586390d3a 0x427e83870412) (w 0x3ec0818471012a 0x1340a6804110b2 0x18141ec42378886 0x116c15b835b0b92))))) (q (q (q (w 0xa3c3eb80970cea 0x1b4c31982370c56 0xe2c31c869d0c7a 0x13f41c382090416) (w 0x40c23880950002 0x534020885901f6 0x18aa11bc443009a 0x82c11b8293052e)) (q (w 0x25400084fd0412 0x534081863d0da6 0xe1c42c80fb009a 0x826221804108e2) (w 0xc542e486011499 0x116c1d5856f05ba 0x13f434e82090972 0x18e433180950002))) (q (w 0x40c026814d01f6 0x104238838b10b2 0x26c404b42098886 0xe1c104835f11d2) (w 0x13f408180fb029a 0x11c404a8001009a 0x82602088590886 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6198497868666724753428),(1,1491011),(2,1805979735667294212),(4,954862087519273109),(5,1053962173398220933),(7,1053962173398220935),(8,1053962173398220947),(9,702641815212294172),(12,72542854835190057105391688),(21,9003002018649834406021),(26,56631425687559),(29,7969822190145161560199),(32,6198538402165097414697),(33,609136019573626447386241253544),(38,92364815900697),(39,79326838778118623279528596160394887112428586656661510),(44,12839492374438441771036),(47,235),(54,54710129053215347442876561),(61,4462669916623847844076646281920645),(63,1734178610306777079834),(67,1035945575865442438),(68,892127817239097803535266416473704962937896964),(71,649853694812900017392132820358929645261247576268804767748),(73,970198124271480909209272590962759206715932678),(74,237710784815635909309475659799),(75,2150165700526935801809428260470790),(77,5719941592802475295674364483305495),(78,144294679154210597108698960016868626284550),(81,67627347927078),(85,55528894341140),(90,27916303207602881625721809783858036777),(91,68726725247035),(96,441402796764782642),(108,8449599696438547423365),(110,7859141737249454235781),(112,1031423831812808851),(113,954862087519248519),(114,65289853472986468395065491),(130,68009493660596985775947921),(135,6752323580377926148246),(140,963870386419851397),(142,98962489376798),(143,1382790498649648692285852684565661733483921458),(145,1947341605095140252799748739891221),(153,8301719428147119054872),(156,65289927187903518518485139),(161,490283497054701798143935643672),(163,495452590638030889),(166,67),(168,37887014242676285096369693758555988020),(169,144294679154188313281223648958407906746374),(170,246380386273188386936471044810425061539861),(175,5838888982),(176,2028451434957481487536541967368196),(177,144296838723723621971026709772673411497988),(178,14610298723676822274079),(183,2687551531794938815073866795967695100802662430),(186,139625333820366856),(191,711647912471830561),(198,4888516331427128422211278550925446),(199,15089819494550180372486),(202,432393397278793751),(205,9002984002601856114836),(207,140213118500505720982149428001397092171780),(212,8449599694789079015572),(213,139104396042430),(214,8892344074403931488409),(215,623994626029964029709916094536),(224,10773132750418941878276),(225,252559716987521837668862312452),(226,10773348927599370608644),(234,56630687752199),(237,382836208453361669),(238,9298172442373052661832),(239,391858251249369095),(241,463926292795170823),(243,56631426015279),(244,262460819745340580137078677510),(245,10847144907794660253702),(246,10847144912193109417990),(253,1115143439989502666448198445580239168839139332),(254,123705527353372),(256,307042983687519092713074475045),(257,396169830185585208531590774793),(260,50778426590536479296266244),(261,521109850704778468309013398885883513046561904881685381126),(268,83015275585556),(275,4706083583113257583045430704406660),(276,72846414748440585120850056),(277,604181237950603191448507293794),(284,3278348391354096079506844570047174596886577156),(287,11073396756),(288,12081029276),(289,2287643992259903758377),(290,454910297179234340),(300,1085498367650955437),(309,1139532208202579996),(321,6641260259931911823383),(326,14610298719827592028177),(340,55528894382121),(348,47832447107091),(372,454899299512557576),(373,855785096552431766),(377,9076653869361651949718),(384,13429788191944442880044),(385,29140078370836),(387,1000283360394115144864397418514),(394,7181320242),(397,382835108740366361),(402,623994626029900987564490457236),(410,8117378108542367334452),(419,8892402629995650343087),(421,72846082657494466294251550),(423,1031441426146336915),(424,108311694327940),(425,109411205955716),(426,116008275722372),(427,124804368744580),(436,25390246441303524251942918),(437,9297992278594801811480),(447,70730573144651400432124101),(448,1026937276696404100),(449,1026937276964839556),(456,14757877189211370979346),(457,12027736546106405347334),(459,74357719601440902302261449),(461,990910129817165977),(463,70126220906302428157116551),(464,963883583378350214),(465,1035941177416278150),(466,9335160518762198188206),(470,626470506108525787461190467612),(473,105014568083509),(478,30240126771225),(486,8892362086054467592393),(492,15053020595190753755202),(494,112709740839044),(495,9335137989218249908424),(496,119989023840511190087385094),(497,113809252466820),(499,1013398437112299536),(500,120406322233476),(501,604186074354943536044875022504),(502,1037103084119850132391018831841562778558193685),(509,824256599887757462),(515,9076883578782177681577),(519,56631426162767),(525,126458200121478),(528,6752269527285920596103),(531,508946894630821896),(533,4888635183343634662821144357437576),(536,9298244508218461790415),(547,262473817100029646078455365636),(549,14647106647829568995332),(554,990910679572062229),(562,990910679573102740),(566,9335115471769868869780),(570,2515281263158786803703400460992540),(574,1139534415213011140),(585,1013357750618947639),(596,119688268305299409180672066),(602,9335137994714801275044),(623,8892393620597305114799),(638,26297272757313290570473476),(640,454889953395122181),(645,76473266007791357574488214),(647,15436906723),(649,4501496501875354673202),(657,7859209275848755560580),(658,1062977070777794724),(661,238717171281231877),(663,139104194322604),(665,12819292332),(666,495452590638293065),(673,178283313818643190094904737796),(685,15100018718),(687,391848903789715476),(693,6442975262),(694,454917444139106381),(695,88255274414892394825711620),(697,68726255427661),(698,13429788193594314162220),(699,13429788191944442740780),(709,76473782561672415852331212),(710,623994626362167588914137268428),(714,1648379043718479918),(718,68009493773195773224362132),(724,8560320698775009566884),(731,1049465172316979241),(745,1139546511787262172),(748,391843406298685460),(765,247610980067397176060280905734),(771,76169005104757981714546742),(775,16845750444),(777,855784546461073558),(791,391843405828792327),(792,1769950938648330244),(793,1787965337157812228),(794,8412616103304641421340),(795,1751958533056086060),(796,1823994134176776196),(797,1085494517279801510),(798,1842008532686258180),(799,7748447747163028619411),(800,8301719428143025152019),(802,69823731115893849919848520),(807,163424406791147737239764647940),(809,1886474563802689461351184681066502),(810,9297848145814540156980),(811,3186971),(816,12027736547755672788998),(819,3186983),(824,1010196552889812956625097859113),(826,1783483730447679532),(827,1819512527466643500),(828,307042983687456031321362907180),(831,14499618272979467206722),(832,131953542570012),(833,132506655170758),(834,55528894308372),(836,454917444138770437),(840,3556933651),(841,594277715680523896082900647952),(842,131953475461172),(846,222108194734179),(847,14610298737421724516418),(848,8892344074403931463833),(849,1837536825943212090),(851,46733808017433),(857,4543789653634645920312620712378516),(858,756685010740740136),(859,1026940575633997924),(860,981901280825409620),(865,80273342496832),(867,1134987379439861884),(868,1080944183911415920),(869,963850593599782998),(870,819735405523927094),(871,684627416702812184),(872,1008886589873487968),(875,711654512695975969),(877,65289410611503914898604180),(881,65289632116568881095712903),(882,981897982155816976),(892,1013430876934627488),(897,1085498367919382704),(898,810728206269186100),(906,463918594066292758),(911,2821350551821219265385354446548045054821457924),(914,6641260259934126637081),(915,9335137992516784791700),(925,8892344074404737130656),(926,15100370974),(930,9003002018649833898131),(931,711649014467035166),(938,7181434910),(939,123707138146334),(943,97318457376912),(945,1022440824767094985),(946,46732935602205),(947,824242854582845504),(948,8892362091552025682056),(949,8449622216635707965641),(950,123314344747336099095494722),(951,14942159953224739758086),(952,10134151253),(956,8449599694788474871961),(957,391848905400557599),(970,72846340934460285912645768),(971,55529901039657),(979,138553565610014),(983,55529028624425),(984,262463237560086321246666539012),(992,441403896880578610),(996,247610980104290664207699984388),(1004,4058747622505809485833),(1007,9003074085041039106244),(1008,70126147096801536703266948),(1009,1013423179547475992),(1011,887309742174822532),(1013,391848905400533023),(1015,1040457421293019305),(1016,139104396026076),(1017,9335065929974743187652),(1018,139104060448981),(1019,128657961615495),(1020,8523224525002509721750),(1021,76473413554722351701729428),(1023,47834258989081),(1029,88859811120683203371794438),(1036,131947838316574),(1043,8634058124478226268212),(1049,123706332741662),(1054,12080390196),(1058,11275083816),(1062,47834460512281),(1066,56630687973449),(1067,56630687973455),(1068,5839167510),(1069,463918595274367007),(1070,382835107532316694),(1071,8633904989444767056022),(1072,72846082639502610793832584),(1073,391847256133115935),(1074,139104060408021),(1075,7859141737249454194841),(1076,7969952822025367494789),(1077,1031424932129874068),(1078,47833453682713),(1079,8744711522236567945300),(1080,68010047175512486482985096),(1081,833250047998459944),(1082,60480052568134),(1083,8117540287063797440665),(1084,123708480487454),(1085,8117125900365359382592),(1086,828762947891486870),(1088,828762948696793238),(1089,1049393693591076904),(1090,977365237416656960),(1091,73753182891143743537709225),(1092,833250047998476328),(1093,833201119059836952),(1094,10404369007379187195922),(1095,6789203547280028205110),(1096,436895897662758932),(1098,977365238221963328),(1099,8117540287063462060180),(1100,69521499588933697965695072),(1102,139104663273524),(1103,8855126288044705611828),(1104,262470492037476332793191841836),(1105,9335151503865019818162),(1106,855785096552530070),(1107,2048766033420227578026672261546020),(1108,9335025395928627650708),(1109,833250047327371304),(1110,6825997952930667626524),(1111,9003002017000365129797),(1112,833250050884157480),(1115,725165861937872926),(1116,9335137999664684245200),(1118,46733808017428),(1119,8892402627796627202245),(1120,4868352764671969289998419792887944),(1121,139104060407987),(1122,131951596412952),(1123,9335137996364538290345),(1124,7969952819276588228756),(1126,9335097462319832473764),(1127,5570469908),(1128,144296839210555930888519739538871465066500),(1130,139103925870766),(1131,3691421732),(1132,16913399873),(1133,34088551882790),(1134,139103925813405),(1135,486444291267928132),(1136,454892702644117542),(1137,70729171038966764644147350),(1138,436895898602479645),(1139,1026930671908069440),(1140,454914145604223049),(1141,810733700538114069),(1142,414377898519330836),(1144,8412616117598292582454),(1145,589330189420618157237992784041),(1146,8560320698775009263749),(1147,292764214899236889),(1148,139104731644094),(1149,6715326459403781218327),(1150,7969952822025031950489),(1151,72846340934460285912662212),(1152,47834460315673),(1153,1040423327438913576),(1154,9335025395928627650713),(1156,59380406312996),(1158,1085498367650930864),(1159,562996688168853533),(1163,8412616064271777267732),(1164,6789203507691837923351),(1166,91816603738210),(1167,8302025743848334500000),(1168,9335065929974206242976),(1169,9076626847213796245527),(1171,108308674134052),(1172,463918595878494230),(1173,9076843046387410083975),(1174,391848905400434719),(1175,65289410679062857581273238),(1177,1022418282630906004),(1178,8855256897381701705751),(1179,138550210560156),(1180,8449437547608159715461),(1181,1139511873076871343),(1182,9076626847213997645974),(1183,16107151424),(1184,60480052568102),(1185,9002839869819446468756),(1187,8633904989444968382614),(1189,463926292795432998),(1190,1139539360934715573),(1193,9297978755151536250903),(1194,9335115476717939490980),(1195,8486322015906839584791),(1196,9298185943824139460677),(1197,1085497268071956649),(1198,73751264213560905203613829),(1199,9334876759545986883717),(1200,959382732328190084),(1201,42041906573286160863414969609586647250),(1202,76473413554725100480798930),(1205,53332421550148),(1207,247715573772001300),(1208,68009493773195773224362134),(1209,810740302977540228),(1210,65289669037080275546341511),(1211,1139528917520589001),(1212,8855450565359818170391),(1213,119860593524800),(1215,307042983687519092713074475052),(1216,486444287844851717),(1217,13429788193594314162225),(1220,9298172423129652715543),(1221,1085497268072218800),(1222,14428930078),(1223,1085495069048963248),(1224,56631627227183),(1225,59380540940324),(1226,59380540940356),(1231,134702322122836),(1232,56631627014151),(1233,76170185763930494244798588),(1234,81915763957782),(1235,139100368142364),(1236,99514124337180),(1237,14227873876),(1239,2064481),(1241,9076653868811560337447),(1242,14905446628855839596585),(1243,981902380337037398),(1244,50583642480708),(1245,563005484932931629),(1246,56631627382820),(1247,47832447107094),(1249,1080983771162443888),(1250,73752444949314404689027219),(1251,1071984270166999238),(1252,139104395894989),(1254,292764215704543257),(1255,463906499438460975),(1256,463901001544548359),(1257,1765472634030112814),(1258,1085495069048881318),(1264,8892375604549595537584),(1265,7785431306752970793092),(1267,604184865318294815096062640276),(1269,604183654732200676539210301572),(1270,9003002020299101733012),(1271,9003074085041173471396),(1272,2150158273491163044395282002550788),(1273,16913399905),(1274,8892393620598513279152),(1275,454914145604149268),(1276,75566940623003906559590578),(1277,238708374383042582),(1278,8302025742199402438809),(1279,981897982155882520),(1280,46732801359901),(1281,463926291520200745),(1282,8634089656273023344775),(1283,47832917008406),(1284,8449581680390569533588),(1285,76473782561669116780339374),(1286,238707824627228694),(1287,3691421716),(1289,9335178535360469369037),(1290,1139545961829621919),(1292,8302007727800557535380),(1293,72846340893922941463986312),(1294,1139548160853319900),(1297,1013427577728630870),(1298,454917444139032612),(1299,252563344724350999821138575364),(1300,9335178535359664062637),(1301,292749920375586836),(1304,1022438075987951764),(1305,391848903789715464),(1306,9297992271997732044824),(1307,262463237744553761983627837444),(1309,8412679160296561352741),(1310,901257829432699492432431382569),(1311,178283314408939000453610389508),(1312,1008926177124515936),(1313,9335137999664684048585),(1315,81919790981202),(1316,2028486098790218399601680219283477),(1317,2064497),(1319,990909029500002437),(1322,74357830308926942525276326),(1326,3800484190580187258921),(1327,74356870835014338048475289),(1329,463901001410486280),(1330,463904850171043881),(1331,7969822190145161552008),(1332,1008926177124515953),(1333,137454927274174)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1959225,get4 s1959225 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1959225 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x116c2d783ed0c55 0xf2c20887c90aee 0x8340f08a270cc2 0x1afc34c8443038a) (w 0x18e4331863d0da6 0x55a11bc10301f6 0x7ec0a58543030a 0x116c3e483cb079e)) (q (w 0x1964080844307da 0x53408180fb0c66 0x2240b582028297 0x78422d87c907e2) (w 0x289c0fd8081012e 0x13f422184710202 0x40c07d86330c92 0x16ba040c14d10b2))) (q (q (w 0x18ac040840d0822 0x1b4c128824f0296 0x8c407d81030c7a 0x13f411b8233045e) (w 0x53442c844308e2 0xf4c35185c88103 0x78416e8a270d3a 0x8dc1188081041a)) (q (w 0x18f427e844308e2 0x40c0a680fb0c72 0xa74315408190b2 0x189c05a40898532) (w 0x21642218471012a 0x1f2422d81230082 0x2242a181fb0796 0x11c404a80010102)))) (q (q (q (w 0x3ec31e86d30886 0x2164081804d029a 0x28a040c2090082 0x71411786150b2a) (w 0x7842a1828d041a 0xfdc51381fb016e 0x116c3e483cb07a2 0x13f4040861f0972)) (q (w 0x110c23880950002 0x198c31e86c50c66 0x1340a680fb0c72 0x82402088590206) (w 0x61416d83448103 0xadc06040a382c6 0x28c31585910cea 0x15b42a181b507b2))) (q (q (w 0x1424531820d0ac6 0x18cc51381e1028e 0x28e0a6863d0da6 0xb6c16e82790ce9) (w 0x1c7c38c40b5856e 0xf2c349834b0dfa 0xa1a060c3d507a6 0xcf42d080830546)) (q (w 0x3c0a888d50e8e 0x27fc00580110dca 0x20e02f84bf099a 0x203c38c81050de5) (w 0x270a082c0e712a6 0x30425f84cd0106 0x11c41c7840b070a 0x144408281238886))))) (q (q (q (q (w 0x54632288988297 0x7640b581850296 0x1a8c18282e1068a 0x18f41c2810105b2) (w 0xf4c07d814d0206 0x52e22184710822 0x150c16f81850689 0x14541098163841a)) (q (w 0x29c05a814b0b92 0x104c20883d50c66 0x40c10480810146 0xfb422d862701f6) (w 0x11c404a800109fa 0x104026814d10b2 0x58c17440a38886 0x3ec0a680a3036a))) (q (q (w 0x402684fd0206 0x21642218471012a 0x28e04082090082 0x10405ac19510b1) (w 0x51a051c0a30297 0x18f43628a270b2a 0xf9c38f86fc828f 0xf541e983cb0182)) (q (w 0x20c1f387168183 0xe1408280c10246 0x11c41c7840b0a22 0x81c28f81510886) (w 0x26d415b82e103b2 0xf2c1ea84111306 0x189c1a0828b028e 0x29c1c2810105b2)))) (q (q (q (w 0x110c23880950002 0x20410486bf0c72 0x18f436980a30112 0x3ec026814d0206) (w 0x1722041c04110b2 0x81c28a82e1060a 0x20c0a54089856e 0x180428b86148107)) (q (w 0x289c0f0819f041a 0xe3c0a140a388e2 0x3ec23883850146 0x15cc0a688590206) (w 0x13f425c845b06b2 0x26440a340a38886 0x22340ab40c1944e 0x1e60c98079053e))) (q (q (w 0xadc05b86030a25 0xf4c1ea8079051a 0x116c05189bb0182 0x188c30f84b90ae6) (w 0x40410480810106 0x11c404a800109fa 0x197432c86470886 0x40c07d86330cfa)) (q (w 0x1340a6804110b2 0x15ac0aa811c80f3 0x1e400e80bb08b6 0x40423880950002) (w 0x134221804110b2 0xad411a811e8083 0xd6c221809d02a6 0x27203cc14d0fae)))))) (q (q (q (q (q (w 0x1e415880fb062a 0xd6c01b814d0886 0x1f4c3f887da80f3 0xeb43ed40818fba) (w 0x20e13187dd0fa6 0x18cc2e486050cea 0x26452482cb0c4a 0x1e41eb84a708ba)) (q (w 0x84410981b10366 0x5341ac83610756 0x2164238803711ca 0x1e6314844310aa) (w 0x117c0c787d70ed9 0x534314807908b6 0x11c41c38859006e 0x1a4404e40798886))) (q (q (w 0x12b43b6818f08be 0x2561c38443094e 0x6cc0be8083053d 0x19a4405864f0362) (w 0x53404c86310cf6 0x644302828c8107 0x20c15881010b92 0x18cc27b865b0c4a)) (q (w 0xea41ad809d0c62 0x2fc52483590756 0x25422e845b0132 0x53403c86290fae) (w 0x2164238803711ca 0x1e6310844310aa 0x20e3e485fb0a55 0xacc13287d7009d)))) (q (q (q (w 0x76c18182d1041e 0x1f242fd8083036e 0x53422c86290d22 0x21642218471006e) (w 0x13e25684a700f2 0x524106807f03d9 0x5a203fc2b30596 0x17243518309060a)) (q (w 0x196432784f500fe 0x26431886690c66 0x18ec41c407f829a 0x28740d74083900e) (w 0x7642d780190106 0xc1411888db0602 0xac42e485ff0d46 0x1044209869d00fe))) (q (q (w 0x12941c28857081a 0xdc04c86bf0c72 0x8e200cc14d08e2 0x18cc15982cb051a) (w 0x1fe0a686310cd2 0xc2418284f502d1 0x193c03f85c90d46 0x53404c86390d3a)) (q (w 0x1a8c182824280ff 0x1a7403f82b10b92 0x1db442b84130032 0x63c31c86290fae) (w 0x13c22f8099017e 0xdc472814d094e 0x1e442c844308e2 0x1f2c25a87da8033))))) (q (q (q (q (w 0x6c44d7804f8fa6 0x5f42a1821300ff 0x26401b814d0c9e 0x20e3128629017e) (w 0x2c008800f0d8d 0x154c1e1842f09d2 0x254c40788531082 0x12c10681b1009e)) (q (w 0x20c16c8a6303c2 0x289c1f78359070a 0x13dc31286290796 0xdc05f87c907e2) (w 0x117404c807908e2 0x110c22d814d10b2 0x17c02680410032 0xabc1fd87ac8107))) (q (q (w 0xa7c12480a3859a 0x6c410781d904ca 0x5f42a189af009e 0x18cc33e80e70c9e) (w 0x13e3128629029a 0x644045807f041d 0x20c027810103c2 0x289c27b86290c4a)) (q (w 0x1f2432e83cb07e2 0x26405f83590c66 0x53400c845d08b6 0x110c238803711ca) (w 0x134020807910b2 0x10200cc0410c42 0x26a419a404f8c52 0x129402780190c4a)))) (q (q (q (w 0x13e02084b1095e 0x1f240b983f109ed 0x2640a680930c9e 0x1f6a03cc037003a) (w 0x1f5203fc7d302de 0x82c14487db1316 0x534221807f0362 0xe1c08080370132)) (q (w 0x20426c840507fa 0x27424b814f08ae 0x15bc0ec82dd062a 0x13cc42a83ab06b6) (w 0x18e433183590c52 0x1e401b814d0132 0x116c238801d09fa 0x402788590886))) (q (q (w 0x1fe02680410032 0x7ec27b81870a85 0x5343e483cb07e2 0x1894310807e8107) (w 0xdc27e80790106 0x26422d8471003a 0x104026844310b2 0x6602780190002)) (q (w 0x7634284590f2d 0x13e10986711015 0x238412481d90145 0x13dc330808d147a) (w 0x193c027854302fa 0x1afc34c81b901ce 0x53401b86310cd2 0x18a40a6818f11ae))))))) (q (q (q (q (q (q (w 0xdc34280bf015e 0x23a40dc847110b2 0x10400e845b06ca 0x189400c8443009a) (w 0x7602086210082 0x7b408082df0135 0x19e435d86570cce 0x93413280371306)) (q (w 0x17142df85090c4a 0x14043448981041e 0x12c427e80170036 0x10402684a7095a) (w 0x216400e80010032 0x55a00bc44308e2 0x1724302808f00ee 0x14243388307028a))) (q (q (w 0x103433083d90852 0x193c1c8817309ee 0x1aa434c80050c72 0x160a680370c7a) (w 0x17c3c988d50fb9 0xadc33a801b84c6 0x239c31d87d4809f 0x84403bc1d90fb6)) (q (w 0x13c2e486a30112 0x144422181b50a2a 0x13c03b820e809f 0xf5427b81870a86) (w 0x14441c9866107a6 0x18cc31e8699070a 0x14314814d006e 0x116c1b3836509fa)))) (q (q (q (w 0x264238801711d2 0x10400c801d0002 0x13e42c8443009a 0x13c42b801b028d) (w 0x10431488e9000a 0x116c1b384fd06ca 0x11c401b8019002e 0x264026814d0886)) (q (w 0x189400e800110b2 0x602086210082 0x162bc823f12a9 0x5e1ad838d0139) (w 0x1c6a00cc4cf0d41 0x9c4b9401b833a 0x1664535401d8a52 0x14342cc8a548083))) (q (q (w 0x78429d404f8bea 0x1e608886d080ef 0x42403fc1110d8d 0xaf449c8943128e) (w 0x21043e2836b0be2 0x20e02f87ab0e32 0x12fc26684e3104d 0x189c02f879f066a)) (q (w 0x22e2ed85208113 0x20d2046c0ad012d 0x151c290408f943a 0x25e2c381d28127) (w 0x91a049c50d0125 0x17c285409980be 0x28e02f88dc8137 0x2352056c05f0b19))))) (q (q (q (q (w 0x17c4a640b780be 0x30602f89468177 0x8a2082c05f10bd 0x17c005411180be) (w 0x3e02f800e8017 0x1fda008c05f0021 0x17c1bf411d80be 0x48e02f8a0a823f)) (q (w 0x23ca0a1c05f1409 0x17c471414580be 0x6102800080bf 0x51e3a182bd111d) (w 0x1b1a0a4c10900f1 0x2c3824107820e 0x236046845e8297 0x54600580110d99))) (q (q (w 0x20d20a9c4e50e81 0x4436341558c4e 0x402686fa82af 0x58e30f8836809b) (w 0x5a60fb854f13a9 0x1e4c38080b908b9 0x61615881de82df 0x15643ca4191831e)) (q (w 0x17c44f3419380e6 0x1b1a0cac1cf0aaa 0x15f4292419f8c3e 0x1ad20d7c5550396) (w 0x1bfa0d9c00b0022 0x6420dbc7910172 0xbdc02641918886 0x3c0ab41c585f2)))) (q (q (q (w 0x123436d41578016 0x1c3405c879e83b7 0xe2c0b4884883bf 0x1cc43041ed870a) (w 0x15e429241fb891a 0xabc2e442038aaa 0x82631387c2840f 0x1bf20c9c48d0325)) (q (w 0x82e47586f5017a 0x6e45b801b0e5d 0x27d2106c6270f19 0xbf42ce420f8ab2) (w 0x8463c78837101e 0x302114c6230fa1 0x5260e381cd0292 0x71e039848d0275))) (q (q (w 0x8be15082a50131 0x1d0a118c0f11419 0x5b40904197832e 0x684391423381e2) (w 0x225449787ca846b 0x39c0a387ac846f 0x51e221816f10b2 0x5bc11cc1c50f59)) (q (w 0x24040a3423f8886 0x51e3148701047e 0x1e4c25884af1351 0x8e43c94147828e) (w 0x51e31481468473 0x5be164844302dd 0xc6c3ea801f11a1 0x246443e82af03ee)))))) (q (q (q (q (q (w 0x53422f87ad0e86 0x216407380f101e6 0x13422187010172 0x51c0b784ad094e) (w 0xd9c46887d4847f 0x1f2c22188830aa2 0x49c0c586e08487 0x90c1e2804b00e2)) (q (w 0xd6400b83850f96 0x3ac0a6845f08e2 0x222c42c80b901e6 0x5bc25384ad047e) (w 0x124402680010886 0x51c279845708de 0x213438040f38c52 0x3ce0798629028f))) (q (q (w 0x13c20b7c0010eed 0x17a0c5c8f9083e 0x21543e5405f8a66 0x90e2218559047f) (w 0x25ea123c4c512f5 0x1d0c37084e90872 0xc843918173030e 0x16d4211841909ee)) (q (w 0x256c3ea8243118e 0x1f6c02f82a50b02 0x188431287dd0f5a 0x222c42c80e702de) (w 0x26a0c3c11b0002 0x17c3ed82438b02 0x1eb439186250ee2 0x12bc25887770fba)))) (q (q (q (w 0x44458187094a 0x9fc05b41878236 0x15fc21a8a430b7a 0x13a4277897a849f) (w 0x404129c74304a3 0x99e079818710b2 0x2dc11785a10b71 0x15fc30c83fd062e)) (q (w 0x99c134c5ed0c12 0x5bc4d786250fb6 0x1c8c0cb86b284cf 0x1e4c22e88e5014e) (w 0x110c237845704ce 0x216408080e709e6 0x99e079818702de 0x15641e1843504a1))) (q (q (w 0x884101426d80e6 0x9b424788e7026e 0xd643918385032e 0x116c4728471014e) (w 0x1d0c133887308ba 0x1f6c42c80e70202 0x11bc22b8625135e 0x61c27980010886)) (q (w 0x512101c16f01e6 0xc6405187d50b42 0x1db41db8857118e 0x29c0c8813704da) (w 0x18943ed8559059e 0xe1404a87cb00e6 0x4042388743032e 0x614158885901ce))))) (q (q (q (q (w 0x1f7439189a70f26 0x5bc10184af0962 0x3cc0a68443030e 0x7c40428048812b) (w 0x4400780128093 0xb0c4d940858016 0x16843c380991282 0x14cc29781ab0b1e)) (q (w 0x17e43f882430f0a 0x18ec1d981aa81e7 0xa9412d822c828b 0x18a404a41878ab2) (w 0x64612c8532812b 0x65e38082bd1231 0x65c101c2830df9 0x8e404a88590f5a))) (q (q (w 0x71c11f4147828e 0xaf43fc87d50886 0x31406986c2832f 0x43c0fa87d1032e) (w 0x1eb415e885901ce 0x1e4c000887302de 0x2d604a8147016a 0x3c415e88810e9d)) (q (w 0x2164073870d0f72 0x1bfc0788152821f 0x1d6c0788718828f 0x51c15e88810176) (w 0x43c311885901ce 0x1bf2087c095016a 0x43e04a810f0e4a 0x21640e281470f71)))) (q (q (q (w 0x25408788590406 0x2134099870c821f 0x24ca087c095021e 0x16644e389d5042a) (w 0xe2c27287530a9e 0x71c1c2897910f2 0x302099c0e7026a 0x5be17e8153863a)) (q (w 0x65e27484ef1481 0x80e3a7883504d2 0x5bc3dc81010c4e 0x1e0c41b885901ce) (w 0x65447842158002 0x25620cac3590f86 0x6560ca886b0176 0x43ba81530f1d))) (q (q (w 0x8862a5852682a7 0x4740a842399266 0x1f0c13484e309ba 0x203a133c7c5047f) (w 0x116a0f6c8d903da 0x71c2218627032a 0x65607380011156 0xbc40fa831d0d8d)) (q (w 0x99c2fc82bd0182 0x65406280d30c4e 0x39c00088ab02a6 0x23a43a840c190b2) (w 0x88442441538e92 0x17c40e7838b1266 0x6561ac8959101e 0xe2c0e7823912ad)))))))) (q (q (q (q (q (q (q (w 0x1394221874902a6 0xbf40e381950bda 0x11c405383591066 0xb64080845d08b6) (w 0x85442c80e70182 0x43c31180010886 0x222060c095016a 0x1e643d5844311d2)) (q (w 0x22452381c68113 0x110c455885901ce 0x54e3cf80010ee6 0x67405381db0111) (w 0x39c080873f08ba 0x1dcc3cf815310b2 0x188c00084430182 0x22604a80b5021e))) (q (q (w 0x257c16b809f00f1 0xbf415e814902de 0x48c17940798bda 0x18242f680e7127a) (w 0x1dd43c788590bf2 0x15642dd409f8002 0x1fc3e240c18876 0x5260fa86c680ff)) (q (w 0x7640fb894b1091 0x1f140418607101e 0x2ec11f40838236 0x71c0418627013e) (w 0x216407384a5013e 0x2d43118089042a 0x408788ab012a 0x1f140a486068107)))) (q (q (q (w 0x89415082088293 0x2dc366806103e2 0x34c0a480bb05aa 0x21640738083018a) (w 0x129400088ab013e 0x2d408786230112 0x12c21381328107 0x65409a82110de6)) (q (w 0x20cc17e81c700da 0x254c0ce800101ce 0x2740ee887080db 0x1b1c1fa84ab00c2) (w 0x314069845f0e72 0x254c03680a7019e 0x20cc17e814d0886 0x232036c00101ce))) (q (q (w 0x12dc2558387013a 0x71c272871b0e92 0xc7c17e814d0886 0x2dc0308048813b) (w 0x12607386c9126a 0x1c6c3a484ab002d 0xc7c0a6819309ca 0x189c024409f86b2)) (q (w 0x314069845f013e 0x20cc036809d014e 0x3ec0818471070a 0xb6442c80e70202) (w 0x422182150106 0x25405a810f0c46 0x1cc0c340498112 0xe1c00b808c80db))))) (q (q (q (q (w 0x1e62041c4ab0886 0x76403687a31296 0xcd4461895b05e2 0x1a542d58581054a) (w 0x22ac3c885f900be 0x39c3d580010ee6 0x224252804910b2 0x1b605a810f0c46)) (q (w 0x216403681010ead 0x12604a80490f3e 0x2204036c2af059d 0x87403686128113) (w 0x49c0c486ec80db 0x1b41e2804b00e2 0x20b2036c45f06b2 0xe2c1af882f0fde))) (q (q (w 0x2240368071900a 0x1d3c1c2833b0fa2 0x39c078845f08e2 0x77c42688590f72) (w 0x11bc22b84910e1a 0x1e0c02482c90886 0xb3a036c0950002 0x2363598089814e)) (q (w 0x2f404ec3210e5d 0x1ee417d80e700be 0x27204fc0010f06 0x14dc2c888a10956) (w 0xbc441781d9071e 0xabc2e282b30ff2 0x1cc0c38835059e 0x17c12485f90fd2)))) (q (q (q (w 0xfd43dc82fb01ce 0x20dc04f845d08be 0x1e0c22184710c46 0x1b43e888590002) (w 0x117c0388049012a 0x43c187b9013e 0x11c43118837070a 0x1b43e888590886)) (q (w 0x232038c0950092 0x19da046c46f08ae 0x273c1ec85c90c0a 0xb3204ec38f0a12) (w 0x5140aa409f837a 0xd9404f809d105e 0x63c15883850886 0x2d63f480bf0c72))) (q (q (w 0x20d421784e91481 0xfbc1e186270e9e 0x2d441687c90aae 0x43c187e906b2) (w 0xe9c05f8837070a 0x14242b6809c816b 0x2761588443013e 0x20b43138609011d)) (q (w 0x129402c8a27013a 0xe9c03980b508b6 0x20dc00087830886 0x2fc31c82b11402) (w 0x1663f4818f0d62 0x86c41789d502a9 0x201409b838b0446 0x115c0538059091e)))))) (q (q (q (q (q (w 0xe14000878308de 0xb3c1588a010036 0x3ec500801b011a 0x188c03882b10202) (w 0x21640738471006e 0x110c3c1806d0fa2 0x16602480950002 0x216438080f10ab5)) (q (w 0x15fc462406d80b2 0x1c627184dd13fe 0x26a046c2431189 0x82c38c84cf00e2) (w 0x16416480b9036e 0x1b442c862301ce 0x14dc38840718092 0xbd42c781d903ee))) (q (q (w 0xabc2fc85330a5e 0x2752046c08d0b8a 0x1c4438b81f70aa2 0x18cc34f838f0c4e) (w 0x20c1698707003e 0xb3c04686f50956 0x16437f87190c82 0xe140a680e7009a)) (q (w 0x21642388623006e 0x117c22e83f5094a 0x124036844300e2 0x23e0a38858811b) (w 0x2764ac87ef1091 0x7640fb85370ea5 0x14cc29782f50b1e 0x2d62e282af0bf2)))) (q (q (q (w 0xb3c05a85811031 0x1e9c272871b0136 0x129431180e7009a 0x2164078844308ba) (w 0x1b4038808d011e 0x2d604a804900b2 0x8740fb842b1011 0x206419388a505ea)) (q (w 0x19dc02d8291068a 0x18e446880ab0c86 0x7c02585fb0c62 0xabc15982d3024e) (w 0x280425580830302 0x3ac04785f9016a 0xfd41ac808d01e2 0x115c038845d08be))) (q (q (w 0x16404a800108de 0xe140a680e7009a 0x21642218471006e 0x162025c04900da) (w 0x216408086f709ca 0x1f52025c04b109a 0x12a447487d30fde 0xe2c1c3838d0c66)) (q (w 0x11c40a68443070a 0x1eb43bb859d0f96 0x29c00084431112 0x2f411a80bf015e) (w 0x13602c804b0092 0x5c52486010b91 0xe1c254845b11d2 0x11c441981db0f96))))) (q (q (q (q (w 0x216431980e70202 0x110c02682b1030a 0x2bc053814d0002 0x12405e8235017e) (w 0x1d9a026c0590096 0x17a02dc10900f6 0x25ec02d809b04c2 0x9ac39184e309ba)) (q (w 0x22243d687dd09ca 0x124c02dc2350eee 0x405380bd009a 0x12c02c8049012a) (w 0xd640d7893e809b 0x1ddc221845f122e 0x1dc402f8237074e 0x222411a87ad0eee))) (q (q (w 0x254221890f0002 0x13402580590092 0x1b60268049141e 0x25ec04d858900bd) (w 0x33427184dd0ece 0x1ddc3ee826b0e46 0x16e44487ad00b6 0x117a038c4ff0781)) (q (w 0x1234039807106b2 0x4442a888c080e3 0x38c038841b1206 0x11bc22b8073038e) (w 0x69400088890886 0x17a451440718f5a 0x1ee22e8917094a 0x18243b8805f00e2)))) (q (q (q (w 0x222422187ad0fba 0x1ea038c0010eee 0x1f7411b8609074e 0x1eb442c80e700be) (w 0x16c0a7877700e2 0x283c00084431112 0xb2404a804d00da 0x13602580590092)) (q (w 0x133c02dc0f30419 0x1b63ba878f0e3a 0x189c39981690e6d 0x1c840e387290716) (w 0x1c61c281a1115a 0x14342a081f30145 0x48a03dc5f50a96 0x166420389c70b9a))) (q (q (w 0x189c3e181ab0a9e 0x133c1c587bd0bea 0x1f1439087b30c12 0x26a046c0bd070a) (w 0x1cca047c4cf04c2 0x4c1c582c50ff2 0x19c0f6808f0e52 0xbec210805f026a)) (q (w 0x1b403881db011a 0x29c31180e70002 0xa942da4013817a 0x2622036c54f0b32) (w 0xca446d407185b2 0x28a046c1eb0cee 0x1d4404f808d04c6 0xac4272875300f6))))))) (q (q (q (q (q (q (w 0xe1403888790716 0x2fc31886690c72 0x76c057814d006e 0x39c00086231066) (w 0x4c080801b014e 0x216402c844308e2 0x25402480bd009a 0x4c08081fd0096)) (q (w 0x21642218471017a 0x12402c804b009a 0x19dc14880908027 0x2ac02e840d0826) (w 0x18cc0b086430d3e 0xb4c00f86310c72 0x280425580830566 0x20cc38e86dd01f2))) (q (q (w 0x11741fa8037029a 0x18d200dc44308be 0x189c39b80050326 0xd6422e84a50e72) (w 0x1760d0844308be 0xa4437881930dcd 0x19dc0b283450c4e 0x18e431981610156)) (q (w 0xb4c3298017003e 0x280425582b50566 0x6840d2801b00ba 0x46c0a6800102d6) (w 0xd6422e8623006e 0x6ca02ec44308be 0x16c38e4071801e 0x4c22e84a501ce)))) (q (q (q (w 0x110c31180010f1e 0xf0202dc04d10b2 0x1df4037843d091a 0x53c0b880830036) (w 0x1dd441980f900b6 0xe1408d814d0002 0x117c1ac845d006e 0x216422184710026)) (q (w 0x12402c804b009a 0x28d44b8880e8037 0x3c0a8405b8236 0x248426e82fb00df) (w 0x1cc24684e3027a 0xbec047805e8107 0x39c02d80830f66 0x39c02d80830e52))) (q (q (w 0x23e04e87c4811b 0x1ef2048c14d0ca5 0x20e203dc8f100f6 0x24ec3fc81230bd2) (w 0x18242fc82fb05de 0x27403d8720813b 0x18e434e85c9055e 0x1264047809101f2)) (q (w 0xe1c1af836108ea 0x53404683a70716 0xdc1c280e70236 0x117c22e83f5094a) (w 0x1fe4404407b8886 0x1a7c3d9838f05f6 0x7c02d86330106 0xabc15a82d3002e))))) (q (q (q (q (w 0x6c03d8a010956 0xdc073814d00ba 0x12c42c84710c46 0x11741fa809500b2) (w 0x134221801308be 0x1240098a0f0092 0x5e2b8851a8027 0x15542bc85e90115)) (q (w 0x14dc421401b943a 0x15942b181d903ee 0x17240af8923006f 0x213a024c5650ace) (w 0x1f5c2998623063a 0xdc15e85f905da 0x43c487bf038a 0x1cf201bc0130f4a))) (q (q (w 0x18a442c88310202 0xde00980370fae 0x122025c2b10629 0x15942b385f9040e) (w 0x12c3df80010f12 0x1260098443006e 0x2e42af86290ea9 0x12445887130fae)) (q (w 0x400980370096 0xdc41e040018886 0x72c46640138866 0x12621f8504806f) (w 0x12e03380610d8d 0x1362c881e50a6d 0x1662bd836f0a49 0x149a02dc10d020d)))) (q (q (q (w 0x141202ec5cb0baa 0x5dc42e4061886e 0x169419e88f880f7 0x135c12340838bea) (w 0x14240dc851a8117 0x148404b8526811b 0x744293408f8bd2 0x1294002409186ee)) (q (w 0x1b62c0806c800b 0xe5a04ac2570b69 0x168429740978b36 0xd1204ec0a30642) (w 0x151c4f740b5864e 0x161426b8618817f 0x33e1ff858a818b 0x1862069c30d0645))) (q (q (w 0x154c02c40cf819e 0x38e314881880b3 0x25a048c5f10121 0x17a406240978a9a) (w 0x3ae1268678818b 0x65a079c4490ffd 0x3bc03d40f989ca 0x10bc2d185ba80f7)) (q (w 0x21c022805e81f7 0x10ec0fd8111118e 0x2da081c4e300e6 0x156408140838106) (w 0x6ac140804e8207 0xe94186833e820f 0x440a5410f8482 0x138c088c4dd023a)))))) (q (q (q (q (q (w 0x2fc12d83ea8267 0x1b429940bf8a1a 0xbec02f406d8356 0x4d6041874e80bf) (w 0x3c008800b06ad 0x189c3148834826f 0xb4c0df87b0827b 0xa423241458156)) (q (w 0x5261be88f5028f 0x1ae20a5c26110c9 0x16a20a7c4bf099a 0x2620a8c50d0a92) (w 0x258c461415384fa 0x84a0aac5df0bca 0x441a841618532 0x5961be8379001e))) (q (q (w 0x47c008835508d5 0x11ca08fc00f0016 0xa8c2dd41698882 0x5c607a88fa82df) (w 0x3fe31980ff0895 0x1fca0c2c0a7141d 0x2c008835506a2 0x1be41ef8437001e)) (q (w 0x122426481ad0a0a 0x6e448482a8830f 0x1e5c05388ae8313 0x11920cac5eb0d0a) (w 0x11541694197814e 0x1f7c50441af8f2e 0x17ac2bc83730aa6 0x6de31287da8367)))) (q (q (q (w 0x17ac260844f08c5 0x6de31481b6838b 0x60e05981830241 0x1c8c05381691151) (w 0x71e0bc82310242 0x12cc10041cb8202 0x1f4c27b85190a3a 0x5cc1ac83730846)) (q (w 0x156439183c5078e 0x11243e5890500e6 0xe3c1c585310882 0x26fc23b8473070a) (w 0xb6400185ab0c22 0x1c543bb41cf8202 0x4040e58701039e 0x73e4e482508397))) (q (q (w 0x27243ea81cb04a5 0x185c38184f08397 0x15c404641d18982 0x71e07881c6811b) (w 0x52c01587e700bd 0x17ac260844f038a 0x185c12b87028057 0x62c2cf81230a66)) (q (w 0x76e2fc860912f6 0x21ec1ac8a030eed 0x184426081c50056 0x62c19c81da8057) (w 0x1d0c0e387010056 0x13cc2f5800108de 0x17e43ea89c90b56 0xae0e781cb0f5a))))) (q (q (q (q (w 0x1d0c0d5832710c5 0x71e01589c904a2 0x52c0e5c4c103b5 0x71c3d685330672) (w 0x18a401581ab04a2 0x13cc2f5846f1392 0x151c05f402b836e 0x3c44fd40bf8af2)) (q (w 0x71e0808714836f 0x11dc0e3838b0ef9 0x40423b41dd8202 0x9040e5808083bf) (w 0x1eb42e3809d0552 0x11bc30881dd10aa 0x272416484f30bd6 0x2063bb87430fb6))) (q (q (w 0x3fc12486bd0ae9 0xd741b185330a36 0x1e5c3d685c5056a 0x1f4c43182a90372) (w 0x1f540d580bf064e 0x184424588850102 0x1f1c3ed85eb0002 0x20616487770e86)) (q (w 0xaa426a81a90fa5 0x57c3918441014e 0x5e40db84730242 0x204380849501e2) (w 0x1d0c279846f0eee 0xc8c18788a28103 0x113c3f8814b0a1e 0x27412081db0982)))) (q (q (q (w 0x1f541c581df0f5a 0x272416485eb08de 0x218c3d640bf8e86 0x2fc0d5806d064e) (w 0xedc4f640bf8e86 0x168407d85bb12f6 0x29c26a80a30542 0x5e40db81210e46)) (q (w 0x1f2c380855901e2 0x404080bf110a 0x1f6c4e484f30bd6 0x1f6c4e482510e86) (w 0xae01586290c4a 0x11aa040c3b70b75 0x22141db8701134a 0x269438040bf8f96))) (q (q (w 0x16ec05f887708ce 0x216c2eb87cb0ab2 0x423788f903a2 0xa842d081010bd6) (w 0x2dc3a181c70eee 0x3ee1938a06817f 0x1c8c0b984f3017e 0x1e4c3a18101063e)) (q (w 0x3ec0d540bf8fb6 0x4043ed80bf0faa 0x168405b40bf8e86 0x2fc3d680ff8a5e) (w 0xac3c987db063a 0x1f6a015c6250c52 0x18a4312802b039e 0x12542ac80808057))))))))) (q (q (q (q (q (q (q (q (w 0x179a040c46b08ce 0x52c2878323061e 0x62c260844f0fe2 0x2fe30485eb0356) (w 0x62e2c082570b71 0x23e42d080a3017d 0x6a620b818a817f 0x6de08080f50ded)) (q (w 0x48e304833d0245 0x287400d860b02c9 0x71e00880de8037 0x17742e280170c31) (w 0x13242f581950552 0x2c0e340178372 0x3e429980be832b 0x1ee205fc9c90bf2))) (q (q (w 0x52c05f80f991ae 0x71e3cf81b908de 0x6a62cf81a90a5d 0x71c2608a4101f2) (w 0xac3cf81b91392 0x3e60158783105a 0x1ee4277877b0e9d 0x130452081c78352)) (q (w 0x1f444e480f90fe2 0x1c207cc02b0f3e 0x137427186b7002e 0x5e07c87f50afe) (w 0x3e400b89c90265 0x15e02b8a32802f 0x5c038c4c90fe1 0x4d4417401781f2)))) (q (q (q (w 0x14642e285090fd6 0x17ac06b846b06b2 0xee40b786ec81f3 0x49424a83b700a2) (w 0x484053846708d6 0x3e4386818101ea 0xc7c39785eb08de 0xc742d0852f0f72)) (q (w 0x281a028c8650ae2 0xc9c3a780f98202 0x175c47c8a150267 0x168429787b900a2) (w 0x6aa028c31d016e 0x297441780830266 0x4ce0f0892c8107 0x1534277882f0e9e))) (q (q (w 0x20c402842f0b66 0x14426086171482 0x2dc2d0852f0f72 0x1e0c3e8831d1392) (w 0x1460158017105a 0x784277892d0e9d 0x41c0d4882f0f72 0x1fc426080b71482)) (q (w 0x1e0c02887d11392 0x1c9a028c0170056 0x1f8a041c0d70912 0x5c04189c909c6) (w 0x137408f408380a2 0x17ac2718727090e 0x212083c9c90992 0x138c26e897b1456))))) (q (q (q (q (w 0x41c05389c9063e 0x41e18e80fe810b 0x41c04284e502e1 0x5e00b80510106) (w 0x20e0dd83630a39 0x5e0288071002d 0xee41428375044d 0x11ac04084950776)) (q (w 0x8aa028c23b08ce 0x20bc5208509089e 0x1d3c09181ab09de 0x27242f587eb030a) (w 0x1ee415888650ae2 0x20b4237879f017e 0x281a038c14b0fa2 0x1ee40808085865e))) (q (q (w 0x1c403cc0790406 0x1e7a038c7d10b56 0x290403c87d1038e 0x1f442d580710982) (w 0x175c02840719392 0x28c3a782a1142a 0x29c059872f139a 0xac42f5870d059e)) (q (w 0x1f4405f87b90f3e 0x5a404040518296 0x3d42378121014e 0x16840c0852f0f72) (w 0xc7c05b872f0542 0x17ac237814b00a2 0x1ee2028c7d10e1a 0x1e7c0d480b30bb2)))) (q (q (q (w 0x19da03cc7d10302 0x171415b88a70496 0xcbc4e680f3068a 0x1fa413184ef0e9e) (w 0x2dc20581811062 0x484092862f0ede 0x1ee407a81810fd2 0x1e42cf831d0a5e)) (q (w 0x1354260872f1482 0x2724038870d00a2 0xac00b882d0fa2 0x13042688a4080a3) (w 0x26203cc01b00e3 0x183401b822f09be 0xde2aa85790bb6 0x1e42cf84170b65))) (q (q (w 0xac02885790aaa 0x15fc08f4051802e 0x1e61ef85eb08da 0x2062648489030a) (w 0x20405fc9c90fc5 0x1c9c08e85228103 0x7ec0c98a4f06da 0x2fc2648487020f)) (q (w 0x272408840818102 0x17c03740818102 0x1e409489c90296 0x1324244818707be) (w 0x20405f8489020e 0x22408f405f8992 0x272408882b109ba 0x1c9a03cc4c90bd6)))))) (q (q (q (q (q (w 0x121c39d816b134a 0x1e626480f500f2 0x47c008809d01bd 0x13742f5806f0016) (w 0x17c08d84c91392 0x13740ad819480df 0x121c39d89c90e4e 0x17c08d807900de)) (q (w 0x157c367405f8992 0x4406b80a70e8e 0x25ec005811f001e 0x17ac4e484e509ba) (w 0x70c172406f8992 0xd6428c85c50a12 0x2c4054862f08d6 0x3d40908125014e))) (q (q (w 0x1bc2d080c080f3 0x138c02f80b70542 0x6a02fc051002e 0x132402f8a1d006e) (w 0x28da00bc01700a2 0xae40ea804d056e 0x14244c981bb05ca 0x4f43e8401b83c2)) (q (w 0x13600b802b006f 0x49200dc0f50035 0x3c40b6858f0fb2 0x62441f40518a5e) (w 0x6243e9405f8f1a 0x17e02f86270eee 0x1324244889f0ff5 0x48415c836880df)))) (q (q (q (w 0x78c07a81e114ba 0x28cc2c787d88103 0x2043e180e30a5e 0x428489930a32) (w 0x3c407d87c28103 0x16943ac852f14d6 0x604040884709ca 0x2dc340806f0e2e)) (q (w 0x1ea43c687db107e 0x162c1f7814b0002 0x17ac264805f0c12 0x5c02687f50ae2) (w 0x122406b87fa80df 0x1442b540818992 0x264c0da801b0f5a 0x1eb200dc7c70fae))) (q (q (w 0x14bc53580f101f6 0x1f5427285a50e86 0x269c04087010036 0x1ddc3e98793016e) (w 0x182402f806f0c4e 0x13243fa85710296 0x6e0158017009a 0x1464e1862712f5)) (q (w 0x6c02fc58509ba 0x6e02680170fea 0x6e00d84e30099 0x43c0fc82ad0449) (w 0x694098824103ae 0x31c09785d706aa 0x259428280d101aa 0x52c24484e50ff6))))) (q (q (q (q (w 0x13242f58609019e 0x226462870080df 0x4c406988a500dd 0x1fec28280d10252) (w 0x52c244808102aa 0x13242f58609019e 0x2060b4846a80df 0x17ac50780a9814e)) (q (w 0x1a543c940b181ea 0x13242c584030162 0x2243fa85eb0c12 0x5c026801b00de) (w 0x6040b480788163 0x17ac3ed883f0e6e 0x3d43fa85710992 0x1e613182d90006))) (q (q (w 0x13242c584030101 0x2063fa85eb0c12 0x20405382330ab5 0x2da040c31f0e46) (w 0xc7c040862700f2 0x22410280f50162 0x5c026801b00de 0x3c4054855e80f3)) (q (w 0x162c20187db01c6 0x1fd42f586090992 0x13400d806f0112 0xb3c3c94081802e) (w 0x57c220846b014e 0x17ac2b580f108e6 0x2a431380808153 0x13242c584030056)))) (q (q (q (w 0x2243fa85eb0c12 0x5c026801b00de 0x1be17b80ba8057 0xac03782090f59) (w 0x17c00b801b00f2 0x138c02680170fea 0x44d54017809a 0x400b8813002e)) (q (w 0xc9c07c874a8037 0xae40b81ab09ca 0x5c000877f14ba 0x17e26e86b8809b) (w 0x53c30486190afe 0x254297406f89c6 0x14d44c9858f0ae2 0x22740dc88170aba))) (q (q (w 0x200402687b500de 0x5c40a877f0036 0x10dc0c540798002 0x166429784dd0d72) (w 0x1343da84e300f2 0x400d88151002 0x189c3e6404d802e 0x402680799036)) (q (w 0x171c494404d802e 0x13943a581010fd6 0x1f3401580170002 0x1ae2015c0170002) (w 0xa9426e85b9086e 0x14d42c7852f0b02 0x1ed403684e3102e 0x1e400b80010056))))))) (q (q (q (q (q (q (w 0x200440a801b009a 0x53a015c0170002 0x1d2a026c7f109c6 0x13440d406d89ca) (w 0x400b87cd0c4e 0xb4a015c01b0056 0x5c04e872b0166 0x1d2a026c1b90002)) (q (w 0x43e684e50ef6 0x17a040c01b002e 0x17e2a684e3049e 0x17c40b813300d9) (w 0x189c40d80810f36 0x1f3400d877f0056 0x184a02fc001002e 0x238402181d9025a))) (q (q (w 0x9043af85b90c36 0x1ba435c82990afe 0x640d681a509ba 0x174421d87cd0efe) (w 0x53c037889d0bda 0x6629685f909c6 0xac00c804d0e11 0x189c40d806f113a)) (q (w 0x6c02f87b50f9a 0x400b88150efe 0x6ac2cc81908033 0x10ec00c88170a9a) (w 0x6c01586271036 0x402f87b50f9a 0x167c0a74019802e 0x1fc421d85530b66)))) (q (q (q (w 0x1844313881b10de 0x43e680190a22 0x6600d802b002e 0x8c438482fb0205) (w 0x13943a5809d0e56 0x423780810f6a 0x64015801b002e 0x6444e806e8033)) (q (w 0x1e400b80010036 0x58200bc0170002 0x122c231401980aa 0x122c504401b86e6) (w 0x1cc2ab83c88057 0x210a021c3730916 0x274a026c5630a6a 0x14d44a5867f04e2))) (q (q (w 0xdcc1e1404d809a 0x2c1aa40558aae 0x1b606a87e080bf 0xfe1e4803f077d) (w 0x1be21784350015 0x14f429f80470741 0x206270883080f3 0x209404086290fad)) (q (w 0x226467845c8103 0x1b6232806d08c5 0x2563e786271051 0x2652054c0bd1179) (w 0x435c40b186be 0x172c2e940b3936e 0x1a0c023804e8177 0x2fe2638462809f))))) (q (q (q (q (w 0x33e2e885e50335 0x49401880330a71 0x5c3ce40319342 0x103c1c483ae8067) (w 0x2be05783e081a7 0x1192071c4c7123d 0x17cc23140f58996 0xf8c2708a6881f3)) (q (w 0x67a07dc3dd07d2 0xf8c07d89b7002e 0x3d207dc3e907ba 0x35423440f58912) (w 0x79c4c883448207 0x91422d41078a12 0xb60168146821f 0x44650483730fc1))) (q (q (w 0x18208ec5f31389 0x114408e4061898e 0x11741ac8004823b 0xdd4081400588be) (w 0x47e26184668207 0xd4a07ac0d101e9 0x2582014c0290142 0xec09f8467004a)) (q (w 0x960d084cb01ea 0x136a01dc10b08f5 0x2862050c3db07ca 0x69402440f586f2) (w 0x48600380de8093 0x13da091c4e10f3d 0x10d44f04125881e 0x24e2bd8092825b)))) (q (q (q (w 0x13c1d0413382ca 0x188c3d5404f8d06 0xd601a89d0826b 0xca09ec06913c5) (w 0x20f43cf414789c2 0xe6402a4147828e 0x34090405580ca 0xc3412b81528243)) (q (w 0x7600e84088297 0x20aa026c52d0099 0x1b420a7c81d0002 0x3ec36441538c52) (w 0x292c46c87da81f7 0xaf44a1810482ab 0x27cc0b1883482b7 0x1bb40bd874e82bf))) (q (q (w 0x17bc0b2852082c3 0x118c261812082c7 0xf220b6c44f08d2 0x27e20b7c36d086a) (w 0x132403841718bde 0x6e2f7801a80e3 0xea096c5530259 0xd7c087403b88a6)) (q (w 0x1b62f7806c821f 0x24a0bdc43b131d 0x22fc056409386de 0x183c13d853e815b) (w 0x24da0c0c5f50bb6 0x43e741858476 0x3243a241878f9a 0x1224241814e8193)))))) (q (q (q (q (q (w 0xaf417b895c8313 0x113c25e876a8317 0x4089882a8323 0x299c09f86550d8e) (w 0xd74075413f8312 0xd1428e851b04ca 0xc940d8880f1082 0x2074429886710c2)) (q (w 0xabc2e282b70c4e 0x20ac17182e70002 0x1fc0898045065e 0x1160c480e70d8e) (w 0x219c08e81b1124d 0x1fac00085c5103a 0x42c3e288411056 0x11408482c101c2))) (q (q (w 0x6740d081290eb6 0x6243d5813f02d6 0x39409c814e808b 0x624039812b0096) (w 0x3964d7883681c3 0x1f140c5810900fd 0x20dc070804480ff 0xbf416487dd0c52)) (q (w 0x267c03f82d90232 0x632022c46f0002 0x37415f8185045e 0x16c0868067039a) (w 0x207403f82d9008a 0x55417e8001133e 0xc440c28098808b 0x1144160863f1286)))) (q (q (q (w 0x4ec0c480e480b7 0x1144cf805b0096 0x116000881d05fa 0x5c2025c54d010d) (w 0x12f44fe405b8bea 0x254c042407f889e 0xdac27287dd0eb6 0xe6c415811b05f2)) (q (w 0x1144f54085898e 0x20ac1bd8085004a 0x33c07a839b08ca 0x12242f980d7098e) (w 0x942718156804b 0x1f72012c83700fe 0x392012c0250c52 0x2074000882b09c2))) (q (q (w 0x4d2012c0250003 0x170c04140338066 0xdec232404593e2 0x1f8401185a880ff) (w 0x18a409140838bc2 0x5d2019c7930066 0x138c4db405380a6 0x21940468820810b)) (q (w 0x138c059408d8fe2 0xffc51140cf89ba 0x1fd424385050df2 0x138c51140dd8992) (w 0x12fc266808481c3 0x13342cf89b6810b 0x28742a988b9097e 0x33a072c43b0c12))))) (q (q (q (q (w 0x512067c0dd099a 0x17b401981070172 0x15fc0bb86190062 0x137427280b30e9a) (w 0x33c0d684e30e16 0x204407288210a12 0x18243f2882501ba 0x11143e089b88063)) (q (w 0x34c0de82cb12fe 0x2c45128147117a 0x186440885ed06be 0x26dc1f7857f1392) (w 0x182430885ab0fca 0x137441085091006 0xc6042803109c6 0x2872067c14b0b71))) (q (q (w 0x33a042c609010a 0x26dc21b80cf8afe 0x6ac26e859909c6 0x1f3c04280311046) (w 0x188c3e74031812a 0x1f3a018c0311056 0xc6018881f0c52 0x37651f842509ed)) (q (w 0x39607780531005 0x138c4db84ff019d 0x33e0d584dd0b32 0x214073ca3b05a5) (w 0x1684051872d017a 0x20440a580bb11f2 0x18642f680331392 0x133430480950afe)))) (q (q (q (w 0x188c4158629103e 0xe1443a40eb8f9e 0x33c41180851042 0x207c311882b0062) (w 0x3be04a87cf0c52 0x7ec401835f0151 0x3ac15381a701de 0x163c2d080a30e5a)) (q (w 0x17b447c84e50066 0x186405d88110296 0x1824266857f1392 0x20ac01880851042) (w 0x1f3c314881f0c46 0x18a440f80e1012a 0x5ac1a240bb8f9e 0x13943a6832f0062))) (q (q (w 0x3863e78629103e 0x200c2b8835f11bd 0x26dc2cf80c10b72 0x208425284bf0a06) (w 0x188c4158031010a 0x2543e78629103e 0x2c440140eb8176 0x18642d085710182)) (q (w 0x208430480eb016e 0xc40678823010a 0x17b405d8629103e 0x1f3c311882b04d2) (w 0x3dc31c40eb812a 0x18dc15b82e3006a 0x7c0e0865f0cc6 0x142428d85190496)))))))) (q (q (q (q (q (w 0x1fd405b857104c6 0x209410280eb1022 0x208c04288210fca 0x1d341978031019e) (w 0x20ac314881f09ca 0x3843e780950c46 0x23dc385401f8066 0xa640f086eb034a)) (q (w 0x208c070801f0f02 0x13943a68031019e 0x188c4158629103e 0x1eda00fc0950f9e) (w 0xcc18e801f01fe 0x1f3c311882b012a 0x13ec50989b6803f 0x386271860909ba))) (q (q (w 0xd7c40888bd003d 0x207c04288211006 0x1f3c311882b0c52 0x39a075c811012a) (w 0x1cb405e80eb041e 0x13744db857f0146 0x138c07085eb1022 0x188c4158031010a)) (q (w 0x2543e78629103e 0x7a042c01f0176 0x1ec3a640e18eca 0x1cb40d081990e16) (w 0x1f3c314881f01c2 0x1baa03dc01f0062 0x304385874d01ca 0x1e040d081990346)))) (q (q (q (w 0x2044264808d0482 0x168429787b700f6 0x7c16480850476 0x207c06788230176) (w 0x25431186291056 0x268a00fc0310f9e 0xbe40ad40318196 0x4cc4bd407b8b9e)) (q (w 0x131c03f40858bde 0xaf417c886680ff 0x2562638896811b 0x2a05dc48d01ae) (w 0xe641df40c189ce 0x11c01e83c08197 0x1e540258012807b 0xf6c003848d00d2))) (q (q (w 0x121c04a401386e2 0x12e05b8032808f 0x207a04ac0250e31 0x6e40d740b7802e) (w 0x386227811e819f 0x17a072c92b073d 0x39e219842d0286 0x14202fc00f00bd)) (q (w 0x1e02075c4c109a2 0xe5437140ef89c2 0x122c1b9806c81ef 0x3fe2a6817a80db) (w 0x1dda06dc0db0065 0x5c07741098c46 0x1e0a077c1090f1e 0x1872077c0ef108a))))) (q (q (q (q (w 0x1fa084c5a1068e 0xca03fc48901aa 0xb2406f40d581ae 0x37e2f6803281af) (w 0xca086c2c903a5 0x23f4019411390ee 0x46e43480328233 0xca08fc7790065)) (q (w 0xb243f0412393fa 0x2616480088257 0x23a099c2c90415 0x244019408f8592) (w 0x3e607c80328123 0x7208ec11d0065 0xb240b6401d8592 0x4861648120826b))) (q (q (w 0x20a012c0250065 0x23401940838592 0x25604a8032811b 0xca03dc07b0065) (w 0xb2408840318062 0xce05d80328223 0x4da036c2c900d9 0x25ea05dc53f121a)) (q (w 0x148209cc4c7097a 0x4ee1b7857b0aa6 0x30e06680c307b9 0x3362a9806f0791) (w 0x4fe47c814b0b69 0x7a015c0d10055 0x113420d40d1802e 0xf242a483c10732)))) (q (q (q (w 0xdcc1a7813d0916 0x51e2688154828b 0x113c02f8553023e 0x122c1b983c9028a) (w 0x51a0adc34f027a 0x122c1b983c90aa6 0x113c0a2805f027a 0x16140aa4147869e)) (q (w 0x17c0ad8147003a 0x10c1e48553028a 0x178424583730bde 0x761a7813d089e) (w 0x57a021c3fd09b5 0xff402f842f01ce 0x51600e834f089e 0x514036855302bd))) (q (q (w 0xd3c227801d01ce 0xffc20a805e80db 0x17bc2ab8887078a 0x113c2f0848b06e6) (w 0x39e00e834f027a 0x39c036844d01a1 0xff420b805e80db 0x113c00e806d023e)) (q (w 0x25d4028401d869e 0xdcc0c884c70286 0xd3c07d80630036 0x17bc245801d0206) (w 0x10e250804280a3 0xe7407b83c101d6 0x36c0630916 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16913170556),(1,1491011),(2,76473450452639872719429652),(4,954848893111279669),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,72846082630497610763542661),(11,2072663),(12,328798509677707281),(13,8449599694789079015577),(14,1031441426817818777),(15,1753174),(18,138548733771828),(20,896314743211597958),(21,8449568167941815640217),(22,990910679572848773),(24,9298118361792853803060),(25,8301994212603360124980),(26,463924641380319239),(27,16107962464),(29,9076770979995400216723),(30,7969930299079092658311),(31,8560262142083443753095),(32,137455128600766),(33,1135030266232447132),(34,144296506903556984054941029831053173661721),(35,1013427027905683604),(36,8892344074404938064017),(37,16979968052),(38,2271884921785777626877429379833922),(39,8892371100950370828488),(40,8855468603404606578841),(41,328779816906178577),(42,69218862422775455957721223),(43,3210062267335139647513),(44,1085493418036633764),(45,9224412494277075681458),(46,1112516666678870180),(47,981900731069595794),(48,8892344072205713907872),(54,39881383680533179147449850504231985287),(55,1085487370991116421),(56,1139532216055480416),(59,495452588557656105),(60,609138438975003871660595593416),(61,7785350241959946649652),(63,1013427027905290373),(64,876630),(65,4706086068968265568331063597539381),(66,72846304058987637320040512),(67,1035945575865442438),(68,50583239565332),(69,1139532215585316928),(70,959367336950964276),(71,626467786025566774629265080373),(72,8560320698774203703348),(73,9003096602489420095689),(74,138546787024920),(75,9076883578784056991945),(76,12483674284),(77,9335115471767653818518),(78,139104395649181),(79,55528894382125),(80,1135030266232430748),(81,16979968157),(84,46733808017437),(85,55528894341140),(86,76171219038349435975893189),(87,14647097636781151133702),(88,486445391383535689),(89,981902380739707084),(90,105007722922016),(91,139103255052384),(93,4990069521536893074355536837083302),(95,73752777004220180550230212),(96,118211326083205),(97,923324245542609030),(98,1139548160047816861),(100,9003002018649833971859),(101,70125667467950870096281735),(102,596756317982479534192579379333),(103,8117540287056481525801),(105,463924642991120452),(106,117108257234996),(107,5756068780064155664437),(108,8449599696438547423365),(109,117108525670452),(110,132044846089764292359218707008500046807044),(111,16980549684),(112,9002997515050206601364),(113,8302007727800557576352),(114,609136625549358438073316745351),(119,1376296),(121,50033617788953),(122,8449622214436684669076),(124,8117540287063797563444),(125,131951194325124),(127,1085494518890438832),(129,73752444949314405024342149),(130,828762948696899734),(131,463926291318824992),(132,9224480054870099493039),(134,774711505958502453),(135,454914145604149284),(136,4706086069875033720002935811768373),(137,8117540287063797211188),(140,7969952822025031721012),(141,7969952822025367101492),(142,972894630654926900),(144,702645114753835061),(145,8302025742199402209332),(146,3800470685280138551328),(149,70126147096801535897665589),(150,1085493418036633776),(153,702645110458195989),(154,604180935829842289423585173557),(155,124809201172684),(156,1013431426489106496),(157,9003096601389707141321),(159,9335160519312491249896),(164,70126147164368727669645445),(165,1564849),(166,67),(167,138552828133500),(168,1040457422299799716),(169,1008886589873487937),(170,2064624),(171,1135026966690889852),(175,16913400032),(176,8264852992934283845665),(177,71335183677961896652873934),(178,1031444175731146949),(180,14160683030),(183,72846340893926240267346056),(191,711647912471830561),(192,9261337509272361509036),(193,436878302859436054),(195,14363033664),(199,15089819494550180372486),(200,1031448024424554697),(203,990910679573102613),(213,139104396042430),(214,8892344074403931488409),(217,76473450452711899523522708),(219,711652309847171095),(226,1139531116745236676),(239,47833453879327),(244,262460819745340580137078677510),(256,307042983687519092713074475045),(268,83015275585556),(276,15033409632),(281,391830211957825556),(300,1085498367650955437),(340,55528894382121),(373,855785096552431766),(423,1031441426146336915),(424,108311694327940),(425,109411205955716),(426,116008275722372),(427,124804368744580),(448,1026937276696404100),(449,1026937276964839556),(465,1035941177416278150),(478,30240126771225),(486,8892362086054467592393),(492,15053020595190753755202),(494,112709740839044),(497,113809252466820),(500,120406322233476),(525,126458200121478),(536,9298244508218461790415),(547,262473817100029646078455365636),(562,990910679573102740),(574,1139534415213011140),(665,12819292332),(687,391848903789715476),(698,13429788193594314162220),(731,1049465172316979241),(851,46733808017433),(865,80273342496832),(867,1134987379439861884),(869,963850593599782998),(872,1008886589873487968),(875,711654512695975969),(945,1022440824767094985),(946,46732935602205),(947,824242854582845504),(948,8892362091552025682056),(957,391848905400557599),(983,55529028624425),(1011,887309742174822532),(1016,139104396026076),(1074,139104060408021),(1078,47833453682713),(1082,60480052568134),(1092,833250047998476328),(1096,436895897662758932),(1106,855785096552530070),(1118,46733808017428),(1121,139104060407987),(1124,7969952819276588228756),(1131,3691421732),(1135,486444291267928132),(1139,1026930671908069440),(1142,414377898519330836),(1148,139104731644094),(1151,72846340934460285912662212),(1153,1040423327438913576),(1158,1085498367650930864),(1166,91816603738210),(1184,60480052568102),(1205,53332421550148),(1207,247715573772001300),(1211,1139528917520589001),(1213,119860593524800),(1215,307042983687519092713074475052),(1222,14428930078),(1223,1085495069048963248),(1225,59380540940324),(1226,59380540940356),(1239,2064481),(1246,56631627382820),(1252,139104395894989),(1275,454914145604149268),(1280,46732801359901),(1284,8449581680390569533588),(1287,3691421716),(1293,72846340893922941463986312),(1304,1022438075987951764),(1312,1008926177124515936),(1313,9335137999664684048585),(1317,2064497),(1327,74356870835014338048475289),(1330,463904850171043881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1959225 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1b400f801702bd 0x40c1a780fb00a2 0xac00d85ef0916 0xd4a028c373003a) (w 0x18e1e483bf00c6 0x6c1fe84a1001d 0x40c2a98063085e 0x74028834f0bde)) (q (w 0x23a036c3730916 0xd5c1e284db00e6 0x10ec036835307d2 0x1442a9806307fa) (w 0x464015801b0206 0x17bc1a7848b003a 0x15e40b1401b86e6 0x128400ec4db026e))) (q (q (w 0xefc1fe843b085e 0x16a015c55306e6 0x113c2518a090052 0x21c0a8809309b6) (w 0x11bc00b80298142 0x146279802b0bde 0xdcc4bb81c50039 0x26bc02dc3cd0aa6)) (q (w 0x146028801f09e6 0xa2031c4c9016d 0x144031802b0bde 0x87c20e85ba8053) (w 0x97c06b810d0022 0x1742908a090046 0xdcc2f785d50bae 0x64421d85530036)))) (q (q (q (w 0xd4a028c769098e 0x54404b80230022 0x131c028841b0a1a 0xac01487690322) (w 0x840418a088023 0x432010c37300d6 0x1640968255043e 0x154c01084a109b6)) (q (w 0x8e00884e100b6 0x16c01180430791 0x154c1b9801109c2 0x4ec3b484da8023) (w 0x6cc08885e100ca 0x1c09081351412 0x6c1b985ef0022 0x52406b40118aa6))) (q (q (w 0x118c23285e108a2 0x6c1b985ef0022 0x286c00740118aa6 0x4ac1aa813b00ca) (w 0x36406485e1089e 0x154c1b985ef08c6 0x10bc02a401b8022 0x114402f812b06aa)) (q (w 0x32a011c55306e6 0x2822014c00f085e 0x134c261802302ba 0x332011c0110036) (w 0x6c26180230042 0x462a983730022 0x17c014809107c5 0x232450480e10bc2))))) (q (q (q (q (w 0x4742a985ef01b6 0x7200dc3730022 0xd541df80f90876 0x154c1a983dd07c6) (w 0x6c1b98011023a 0xa421a803e8037 0x2442f0811a803b 0xdcc00e801a8043)) (q (w 0x6e2a980110042 0x6c22784a101f1 0x1f72008c3730022 0x188400f8629002e) (w 0x20da00dc01108fe 0x6c23f80b70452 0x1872008c011090e 0xe40f4401b8a66))) (q (q (w 0x28042e380048043 0x1f9c03d4005817a 0x354091802d08ca 0x2f40444023811a) (w 0xae0d281ac8053 0x3ba016c06f0781 0x13040074039845a 0xff42d9403f89a2)) (q (w 0x1460bf81608087 0x1b1c1a8847d02a5 0x5c36540558d86 0x3ba02ac6c700aa) (w 0x18a436140598ab2 0xfa427080b280b7 0x1b4402a83e307ba 0x121c071405580b6)))) (q (q (q (w 0x6e2fc801a80b7 0x3ba02ec2a501dd 0x1554077405f8392 0x1962a780ee80c7) (w 0x3ba036c2a701dd 0x85c077407b8542 0x1ce03980ee8107 0x3ba033c06701dd)) (q (w 0x7bc077408d85f6 0x1ae03580ee811f 0x7fa048c1f501dd 0x8140864093840a) (w 0x1563118054812f 0x2463d680910d85 0x23fa02ac0550d85 0x21e2188087090e))) (q (q (w 0x2362fe808d14bd 0x1ee02e807b0131 0x102412e8027012d 0x9e21b857b0a52) (w 0x26204bc0170e31 0x14cc16182eb011e 0x15fc09f408f820a 0x16642738a410133)) (q (w 0xf0a050c4eb0bea 0x2902059c3c908f2 0x139c05b40c989ce 0x1c424084668197) (w 0x422038c44d0bd6 0x15fc30c804b07fa 0x324025c0df0c12 0x2dc2fb84eb019b)))))) (q (q (q (q (q (w 0x1441640d1906e 0x204c05e82d30372 0x13ac0658a411392 0x1ebc41640d7816e) (w 0x1cbc04e80c50f72 0x3440658a4101ae 0x20dc05b84eb0c12 0x28603280a0818b)) (q (w 0x2012065c09d0e5d 0x1af421a85750162 0x28c5078109015e 0xfbc4e4857f1026) (w 0xd404f84e71482 0x1cbc06587b90562 0x13ac30485ab0fd2 0x28441785090bee))) (q (q (w 0xd641b80b7018a 0x204c38680a700e1 0x2dc3b283bd141e 0x13ac4e480c880e3) (w 0x1440838020813f 0x1b44a0887509da 0x10d452185bd0b1e 0x201406480590afe)) (q (w 0x2f41af82b30156 0xd403880a91402 0x204c2758831105a 0x314050882f013e) (w 0x863e88837016e 0x4fc39785a10145 0x842bc800500c6 0x27c40980c50bee)))) (q (q (q (w 0x17dc0668837016e 0x188c41b80b709d6 0x25ea002c0370fa2 0x17dc025802189ce) (w 0xd64230403589d6 0x272401487cc806f 0x1c8c25284e712f6 0xd427587f10116)) (q (w 0x25ec26083828053 0x1cc1e440518802 0x118201dc03b0746 0xec242807191ce) (w 0xc4c48e82f48077 0x25bc10c80a50f5a 0x1b5c01d87010012 0x163c27682c70e86))) (q (q (w 0x16f42d9807b00da 0x142429684530bee 0x1f3439180bd0fa6 0x1644fb87ca8013) (w 0xff43e680bd0012 0x25ec4e4857f0096 0xa43e985f709ce 0x13ac0458723094a)) (q (w 0x25ec2bf80428077 0x1f542cc806509ce 0xa427580510076 0x2644bd403b80aa) (w 0x17dc2cc806509ce 0xdc004404389d6 0x1c8c25880bd00aa 0x10d403840098f9a))))) (q (q (q (q (w 0x1c8c05e84b10012 0x13ac09f85a10146 0x17dc025857f0faa 0x562004c9c90f9a) (w 0x1d405e84b102e6 0x16c405184090e46 0x27243e6857f0b42 0x14605e8890806f)) (q (w 0x25ac0c780d307b1 0x5040b388bd01fa 0x26c06187ad014a 0x1b840be80510e46) (w 0xc9c0a585b90872 0x42c3a1803711f2 0x239c353870109da 0x2402c87cb0702))) (q (q (w 0x15fc02587cd1186 0x114c2fb83ef1392 0x14243eb87c700aa 0x843e980430faa) (w 0x2601484eb0076 0x6e405e84b111d9 0x2743d787ac8043 0x12c3e680210e46)) (q (w 0x24273897b1392 0xa427585f70fa6 0x6f4069897e8013 0x142408788df12d6) (w 0x1ac059403786be 0x2e44b7403b80b2 0x1d0c3e6870102f2 0x139c276800b1392)))) (q (q (q (w 0x29943ea405189d6 0x1dc3ea406b864e 0xe1403588f90b1e 0x1bc1b8803b005a) (w 0x2c2fb8069090a 0x802016c4eb09ce 0x142405889bd01a6 0x1f2c473896b0faa)) (q (w 0x272401687d30f9a 0x144273800b07de 0x7c004802909d6 0x18a43128621002e) (w 0x18a43d68003000a 0x1640384003800a 0x23c02f805d0072 0xb6408a80671112))) (q (q (w 0x3a406e8446805b 0x60c093803701da 0x840b9802d0e02 0x1f3439180bd0962) (w 0x1f1c3e987d5131a 0x2744e483ef002a 0x20427584e70016 0x7c00480290006)) (q (w 0x18a43128621002e 0x12c0604003800a 0x2427585f70006 0x143148017003e) (w 0x240c03d80ba8007 0x274391802100ca 0x6ac2cc82d9066e 0x564e487cd0096))))))) (q (q (q (q (q (q (w 0x1eb415882a90085 0x139c27587d3002a 0x2c00ac5f70096 0x13ac004800309ce) (w 0x18a400b801f0052 0x540074003800a 0x111a004c4eb09ce 0x142447681bf024a)) (q (w 0x139c007400b82e6 0xb601f8864802b 0x84391808b0135 0x264c2b8802d0f9a) (w 0x6e43d787ad022e 0x4cc25880888043 0x24404e808d0e46 0x1e003800d0f5a))) (q (q (w 0x10d42ba88e71329 0x28c007810907de 0x2bc39186bd09ce 0x235c5078765037a) (w 0x17dc30488c3000e 0x1f5401087c7005e 0x1e27587d30012 0x13ac003857f0029)) (q (w 0x2f4005898c800f 0x1c252808b0e46 0x243ea87d7005e 0x1e27580290fa6) (w 0x2627589c90029 0x243e680070069 0x18a400b801f0006 0x26bc00286210c4a)))) (q (q (q (w 0x18a431287db000a 0x162708003800a 0x1ea003c017003e 0x262d985b90b6e) (w 0x18c2be805d0b79 0x53c31181868017 0x2fa006c007000a 0x11c40ab81650882)) (q (w 0x12242f784e309ba 0x21241c5800d0006 0x1c0028623003e 0xd640cb82ce801f) (w 0xfbc263804d01a6 0x11c40ab85c70892 0x210428484e309ba 0x203c012838b001e))) (q (q (w 0x1c52586231092 0xc2448005003e 0x2a007c14d001a 0x3542f0807d004e) (w 0x3d42bd84630812 0x1fc02485ef02ca 0x122403081a1086e 0xbac16280908017)) (q (w 0x160c004861b114a 0x1d9c444808f047a 0xe2c0ef80cf0f5a 0x1f2c3ea8005003e) (w 0x10dc03f84e50e86 0x25ec00587d30912 0x3427184dd0272 0x3c001800702aa))))) (q (q (q (q (w 0x8c0ef87ac8013 0x138c3a181390012 0x1f2c3ea838b09ca 0x340018489001e) (w 0x1d6a004c005003e 0x25c1c584e510da 0xc3118849101e 0x1400f8009000e)) (q (w 0x139443687428017 0x1f2c3ea87010716 0x7c00180090016 0x2d41754009800a) (w 0x16401e87c50532 0x1bcc0b780550ef6 0x4a40978131018e 0x1c6404a802b0026))) (q (q (w 0xdb4053816b0abe 0x55c263804700b6 0x139427184dd0eb6 0x121c002801f0c46) (w 0x55400480030876 0x21a005c007001a 0x3e0088487003a 0x443e98487019d)) (q (w 0xdb400780590272 0x1374271800b12f6 0x554004800d000a 0x1c8a007c003000e) (w 0xcc06d87010466 0x25ec02380a7001e 0x139427184dd0e86 0x1400f80090016)))) (q (q (q (w 0x2002c003001a 0x1c62000c623000e 0x118c05384890abe 0x2b42e685e11462) (w 0x7c2fa859900f2 0x138402784e50eb6 0x55c21b8001098e 0x1426e862309c6)) (q (w 0x2600381550006 0x1bca005c4890091 0x25400581b90032 0x2403280570e32) (w 0x13c0ab8841098e 0x1394271801f0eb6 0x1374407800109c2 0x1c0aa8003000a))) (q (q (w 0x283c01840018c46 0x11c3b180e5014e 0x1f140a78157090e 0x60400d84e109c6) (w 0x10ec2a680ff04b2 0xc26e86230002 0x142fa81550b32 0x9640c04001800e)) (q (w 0x1c02004c599131e 0x1eb424481b700a6 0x178400d86e108c6 0x1e4004806d0b9a) (w 0x1944868259015a 0x1d0c02785f50b32 0x343e5813909ca 0x25ec21b84e1003e)))))) (q (q (q (w 0x1426e800109c6 0x2e00381550006 0x1ebc08081690225 0x1eb40678022801f) (w 0x13943a18489001e 0x2c02787d30272 0x34002815509c6 0xc00384e1003e)) (q (w 0xe1c022400d8002 0x3c4079886d08e6 0xfbc005800d0e02 0x13c3a1897b0fa6) (w 0x138427284e3003e 0xc00284dd0f96 0x43eb87c702aa 0x24c041400b800e))) (q (q (w 0x1d8c07283c90a7e 0x2144bd8487015a 0x9f427084e3030e 0x96400480410036) (w 0x2c21d854d01fe 0x13742cc85f50002 0x1c0018155000a 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h44 h52 h58 h59 h60 h64 h81 h94 h96 h111 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R u60 (R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59) 60)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1959225 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4103,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z985 u81 81),(R u101 Z1936 101),(R u57 Z3111 57)⟩,⟨(R Z326 u5 5),(R u85 Z1166 85),Z2253,Z3560⟩,⟨Z531,Z1447,Z2472,(R Z3925 u96 96)⟩,⟨Z789,Z1762,Z2794,Z4024⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4125,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1029,(R u111 (R u101 Z1999 101) 111),(R u64 (R u60 Z3276 60) 64)⟩,⟨(R u65 Z440 65),Z1215,(R u111 (R u101 Z2304 101) 111),Z3666⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u94 Z1546 94),Z2588,Z3945⟩,⟨Z816,Z1813,(R u127 Z2841 127),Z4042⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4146,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1066 85),Z2064,Z3351⟩,⟨Z480,(R u121 Z1271 121),Z2361,Z3820⟩,⟨Z618,(R u64 Z1615 64),Z2644,Z3965⟩,⟨Z904,Z1866,(R u57 Z2925 57),Z4060⟩⟩,⟨⟨Z175,(R u94 (R u85 Z1111 85) 94),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3491⟩,⟨Z508,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u127 (R u111 Z2414 111) 127),(R Z3903 u96 96)⟩,⟨Z725,Z1727,(R u37 (R u21 Z2710 21) 37),Z3985⟩,⟨Z945,(R u101 Z1892 101),(R u121 Z2942 121),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4107,(R u65 Z21 65),(R u65 Z21 65)⟩,Z992,Z1957,(R u127 (R u121 Z3132 121) 127)⟩,⟨Z360,Z1182,Z2262,Z3613⟩,⟨Z541,(R u21 Z1467 21),(R u57 Z2490 57),Z3929⟩,⟨Z794,Z1771,Z2799,Z4028⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4129,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1039,Z2034,(R u64 (R u60 Z3283 60) 64)⟩,⟨Z460,(R Z1229 u96 96),Z2335,Z3696⟩,⟨Z592,Z1554,Z2592,Z3949⟩,⟨(R u21 (R u1 Z836 1) 21),Z1819,Z2855,Z4046⟩⟩,⟨⟨⟨Z139,Z4152,Z139,Z139⟩,Z1076,(R u57 Z2076 57),Z3385⟩,⟨Z492,Z1288,Z2367,Z3865⟩,⟨(R Z643 u5 5),(R u37 (R u1 Z1666 1) 37),Z2676,Z3969⟩,⟨Z921,Z1870,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4066 u96 96)⟩⟩,⟨⟨Z182,(R u21 Z1132 21),Z2167,Z3500⟩,⟨Z513,Z1368,(R u127 (R u111 Z2424 111) 127),Z3907⟩,⟨(R (R Z748 u47 47) u143 143),Z1734,(R u101 (R u85 Z2736 85) 101),Z3997⟩,⟨Z957,(R u101 Z1898 101),(R u121 Z2977 121),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4114,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1970 37),Z3158⟩,⟨(R Z378 u136 136),Z1190,(R Z2272 u124 124),Z3641⟩,⟨Z546,(R u94 (R u85 Z1481 85) 94),Z2541,Z3933⟩,⟨Z798,Z1785,Z2813,Z4034⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4135,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1046 21),Z2045,Z3319⟩,⟨Z470,(R u57 Z1239 57),Z2342,Z3749⟩,⟨Z603,Z1561,Z2610,Z3953⟩,⟨Z883,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2891,Z4052⟩⟩,⟨⟨⟨Z158,Z4159,Z158,Z158⟩,(R u21 Z1083 21),(R u121 Z2100 121),Z3425⟩,⟨Z498,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2372,Z3872⟩,⟨Z678,(R u101 (R u65 Z1692 65) 101),Z2683,Z3973⟩,⟨Z929,(R u37 Z1876 37),(R u121 Z2934 121),(R Z4070 u96 96)⟩⟩,⟨⟨Z186,(R u21 Z1142 21),(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),Z3517⟩,⟨Z519,Z1391,(R u111 Z2430 111),Z3914⟩,⟨Z780,Z1751,Z2753,Z4013⟩,⟨Z968,(R u37 Z1906 37),(R u121 Z2981 121),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4119,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1022,(R u101 Z1987 101),(R Z3205 u128 128)⟩,⟨(R u1 Z408 1),Z1199,(R u37 Z2284 37),Z3651⟩,⟨Z564,(R u94 Z1536 94),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3938⟩,⟨Z807,Z1798,(R u127 Z2837 127),Z4038⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4141,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 (R Z1059 u5 5) 21),Z2053,Z3325⟩,⟨Z475,(R u57 Z1251 57),Z2348,Z3774⟩,⟨Z614,(R u127 Z1597 127),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3959⟩,⟨Z898,Z1858,(R Z2909 u128 128),Z4056⟩⟩,⟨⟨Z163,(R u85 Z1106 85),Z2135,Z3445⟩,⟨Z503,Z1341,Z2377,Z3897⟩,⟨(R (R Z697 u30 30) u142 142),Z1712,Z2692,Z3977⟩,⟨Z936,(R u37 (R Z1888 u5 5) 37),(R u121 Z2938 121),(R Z4074 u96 96)⟩⟩,⟨⟨(R Z270 u5 5),(R Z1154 u151 151),(R u111 Z2201 111),Z3525⟩,⟨Z525,Z1423,(R u111 Z2462 111),Z3920⟩,⟨Z784,Z1755,Z2790,Z4020⟩,⟨Z972,(R u37 Z1912 37),(R u127 (R u121 Z3038 121) 127),Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4104,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z988 u81 81),(R u101 Z1937 101),(R u57 Z3112 57)⟩,⟨Z334,(R u85 Z1167 85),Z2256,Z3606⟩,⟨Z532,(R u21 Z1458 21),Z2476,Z3926⟩,⟨Z790,Z1763,Z2795,Z4025⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4126,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1035,Z2011,(R u64 (R u60 Z3277 60) 64)⟩,⟨(R u65 Z447 65),Z1218,(R u101 Z2310 101),Z3668⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R u94 Z1547 94) u96 96),Z2589,(R Z3946 u96 96)⟩,⟨Z818,Z1814,Z2842,Z4043⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4148,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1068 85),(R u57 Z2067 57),Z3352⟩,⟨Z486,(R u121 Z1274 121),Z2362,Z3823⟩,⟨Z621,(R u64 Z1626 64),Z2645,(R Z3966 u96 96)⟩,⟨Z906,Z1867,(R u57 Z2926 57),Z4061⟩⟩,⟨⟨Z176,Z1129,Z2164,Z3495⟩,⟨Z510,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u127 (R u111 Z2416 111) 127),Z3904⟩,⟨Z736,Z1728,(R u37 (R u21 Z2716 21) 37),(R Z3987 u96 96)⟩,⟨Z946,(R u101 Z1894 101),(R u121 Z2943 121),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4109,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1001,Z1958,(R u121 Z3137 121)⟩,⟨Z370,Z1187,Z2264,Z3632⟩,⟨Z542,(R (R Z1470 u30 30) u157 157),Z2511,Z3930⟩,⟨Z795,Z1773,Z2802,Z4029⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4131,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1040,Z2035,(R u64 (R Z3288 u63 63) 64)⟩,⟨Z463,(R Z1230 u96 96),Z2336,Z3742⟩,⟨Z596,Z1556,Z2593,Z3950⟩,⟨(R u21 (R u1 Z842 1) 21),Z1822,Z2859,Z4048⟩⟩,⟨⟨⟨Z141,Z4154,Z141,Z141⟩,(R u21 Z1077 21),(R u57 Z2080 57),Z3390⟩,⟨Z495,Z1296,Z2368,Z3866⟩,⟨(R Z644 u5 5),(R u37 (R u1 Z1672 1) 37),Z2677,Z3970⟩,⟨Z922,(R u37 Z1873 37),(R u121 Z2930 121),(R Z4067 u96 96)⟩⟩,⟨⟨Z183,(R u21 Z1133 21),Z2168,Z3501⟩,⟨Z516,Z1388,(R u127 (R u111 Z2425 111) 127),Z3908⟩,⟨Z777,Z1735,(R u101 (R u85 Z2742 85) 101),Z3999⟩,⟨Z959,(R u101 Z1901 101),(R u121 Z2978 121),Z4086⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4115,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1971 37),(R u64 Z3161 64)⟩,⟨Z404,Z1193,(R Z2273 u124 124),Z3642⟩,⟨Z547,(R u85 Z1487 85),Z2547,Z3934⟩,⟨Z802,Z1788,(R Z2827 u63 63),(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4136,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1048 21),Z2048,Z3321⟩,⟨Z471,(R u57 Z1242 57),Z2344,Z3756⟩,⟨Z611,(R Z1575 u63 63),Z2613,Z3954⟩,⟨Z894,(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z2906 u128 128),Z4053⟩⟩,⟨⟨⟨Z159,Z4163,Z159,Z159⟩,(R (R Z1102 u30 30) u150 150),(R u121 Z2106 121),Z3427⟩,⟨Z499,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2373,Z3892⟩,⟨Z684,(R u101 (R u65 Z1698 65) 101),Z2685,Z3974⟩,⟨(R Z930 u81 81),(R u37 Z1879 37),(R u121 Z2935 121),(R Z4071 u96 96)⟩⟩,⟨⟨Z187,(R u21 Z1143 21),(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),Z3519⟩,⟨Z521,Z1392,Z2435,Z3916⟩,⟨Z781,Z1752,Z2770,Z4017⟩,⟨Z969,(R u37 Z1907 37),(R u121 Z2982 121),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4120,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1023,(R u111 (R u101 Z1995 101) 111),(R u127 (R u111 Z3257 111) 127)⟩,⟨(R u1 Z417 1),Z1200,(R u37 Z2285 37),Z3661⟩,⟨Z565,(R u94 Z1543 94),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3940⟩,⟨Z808,Z1799,Z2838,Z4039⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4142,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1060 85),Z2054,Z3326⟩,⟨Z477,Z1256,Z2353,Z3810⟩,⟨Z615,(R u127 Z1598 127),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3961⟩,⟨Z899,Z1859,(R Z2910 u128 128),Z4057⟩⟩,⟨⟨Z164,(R u94 (R u85 Z1107 85) 94),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3470⟩,⟨Z504,Z1353,Z2379,Z3898⟩,⟨(R u94 Z709 94),Z1723,(R Z2695 u124 124),Z3979⟩,⟨Z941,(R u101 Z1889 101),(R u121 Z2939 121),(R Z4075 u96 96)⟩⟩,⟨⟨Z291,(R u85 Z1156 85),Z2220,Z3546⟩,⟨Z528,Z1428,(R u111 Z2465 111),Z3922⟩,⟨Z785,Z1756,Z2791,Z4021⟩,⟨Z980,(R u37 Z1913 37),(R u121 Z3040 121),Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4105,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z989,(R u101 Z1939 101),(R u57 Z3124 57)⟩,⟨Z343,(R u85 Z1168 85),Z2258,Z3608⟩,⟨Z533,(R u21 Z1462 21),(R Z2487 u128 128),Z3927⟩,⟨Z791,Z1765,Z2796,Z4026⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4127,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1036,Z2020,(R u64 (R u60 Z3281 60) 64)⟩,⟨Z455,Z1221,Z2329,Z3670⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R u94 Z1550 94) u96 96),Z2590,Z3947⟩,⟨Z821,Z1817,(R u127 Z2850 127),Z4044⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4149,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1073 85),(R u57 Z2070 57),Z3359⟩,⟨Z488,(R u121 Z1277 121),Z2365,Z3825⟩,⟨Z622,(R (R (R Z1627 u28 28) u30 30) u160 160),Z2646,Z3967⟩,⟨Z908,Z1868,(R u57 Z2927 57),Z4063⟩⟩,⟨⟨Z177,(R u21 Z1130 21),Z2165,Z3496⟩,⟨Z511,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u127 (R u111 Z2418 111) 127),Z3905⟩,⟨Z741,Z1729,(R u37 (R u21 Z2719 21) 37),Z3989⟩,⟨Z954,(R u101 Z1895 101),(R u121 Z2944 121),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4110,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1959 37),(R u121 Z3138 121)⟩,⟨Z372,Z1188,Z2267,Z3635⟩,⟨Z543,(R u94 (R u85 Z1475 85) 94),(R u121 Z2516 121),Z3931⟩,⟨Z796,Z1774,Z2804,Z4030⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4133,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1041,Z2042,Z3317⟩,⟨Z466,(R Z1232 u96 96),Z2340,Z3743⟩,⟨Z597,Z1558,Z2594,Z3951⟩,⟨(R u21 (R u1 Z847 1) 21),Z1825,(R u64 Z2874 64),(R Z4050 u96 96)⟩⟩,⟨⟨⟨Z149,Z4155,Z149,Z149⟩,(R u21 Z1080 21),(R u121 Z2093 121),Z3412⟩,⟨Z496,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2369,Z3868⟩,⟨(R Z670 u69 69),(R u37 (R u1 Z1677 1) 37),Z2679,Z3971⟩,⟨Z923,(R u37 Z1874 37),(R u121 Z2932 121),(R Z4068 u96 96)⟩⟩,⟨⟨Z184,(R u21 Z1140 21),Z2169,Z3505⟩,⟨Z517,Z1389,(R u127 (R u111 Z2427 111) 127),Z3909⟩,⟨Z778,Z1749,(R u101 (R u85 Z2745 85) 101),Z4006⟩,⟨Z962,(R u101 (R Z1904 u69 69) 101),(R u121 Z2979 121),Z4087⟩⟩⟩,⟨⟨⟨⟨Z35,Z4116,Z35,Z35⟩,Z1018,(R u101 Z1985 101),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z405,Z1194,(R Z2274 u124 124),Z3645⟩,⟨Z548,(R u94 Z1532 94),Z2551,Z3935⟩,⟨Z803,Z1796,(R Z2830 u63 63),Z4036⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4137,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1050 21),Z2049,Z3322⟩,⟨Z472,(R u57 Z1245 57),Z2346,Z3765⟩,⟨Z612,(R Z1579 u63 63),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3955⟩,⟨Z896,(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z2907 u128 128),Z4054⟩⟩,⟨⟨Z160,(R u85 Z1103 85),Z2112,Z3428⟩,⟨Z500,(R u94 Z1331 94),Z2374,Z3895⟩,⟨Z689,(R u101 (R u65 Z1703 65) 101),Z2686,Z3975⟩,⟨(R Z932 u81 81),(R u37 Z1880 37),(R u121 Z2936 121),(R Z4072 u96 96)⟩⟩,⟨⟨Z247,(R u21 Z1144 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3521⟩,⟨Z522,Z1393,(R u64 Z2451 64),Z3918⟩,⟨Z782,Z1753,Z2777,Z4018⟩,⟨Z970,(R u37 Z1910 37),(R u127 (R u121 Z3036 121) 127),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4122,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1024,(R u101 Z1996 101),(R (R u127 Z3259 127) u128 128)⟩,⟨(R u1 Z420 1),Z1201,(R u37 Z2296 37),Z3663⟩,⟨Z566,(R u94 Z1544 94),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3943⟩,⟨Z810,Z1800,Z2839,Z4040⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4143,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1062 85),Z2055,Z3327⟩,⟨Z478,(R u121 Z1265 121),Z2356,Z3813⟩,⟨Z616,(R u127 Z1599 127),Z2641,Z3963⟩,⟨Z901,Z1860,(R Z2911 u128 128),Z4058⟩⟩,⟨⟨Z165,(R u85 Z1108 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3471⟩,⟨Z505,Z1355,(R u127 (R u111 Z2411 111) 127),Z3900⟩,⟨(R u94 Z716 94),Z1724,(R Z2697 u124 124),Z3981⟩,⟨Z943,(R u101 Z1890 101),(R u121 Z2940 121),(R Z4077 u96 96)⟩⟩,⟨⟨(R Z294 u69 69),(R u85 Z1157 85),Z2250,Z3547⟩,⟨Z529,Z1434,(R u111 Z2466 111),Z3923⟩,⟨Z786,Z1758,Z2792,Z4022⟩,⟨Z982,(R u101 Z1933 101),(R u121 Z3041 121),Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4106,(R u65 Z19 65),(R u65 Z19 65)⟩,Z990,(R u101 Z1940 101),(R Z3129 u63 63)⟩,⟨(R Z352 u69 69),Z1180,Z2260,Z3609⟩,⟨Z539,(R u21 Z1464 21),Z2488,Z3928⟩,⟨Z792,Z1770,Z2797,Z4027⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4128,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1038,Z2030,(R u64 (R u60 Z3282 60) 64)⟩,⟨Z459,Z1227,Z2330,Z3689⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1553,Z2591,Z3948⟩,⟨(R Z824 u96 96),Z1818,(R u127 Z2852 127),Z4045⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4150,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u57 Z2074 57),Z3375⟩,⟨Z489,(R u121 Z1280 121),Z2366,Z3854⟩,⟨(R Z640 u5 5),Z1659,Z2674,Z3968⟩,⟨Z920,Z1869,(R u57 Z2928 57),(R Z4065 u96 96)⟩⟩,⟨⟨Z181,(R u21 Z1131 21),Z2166,Z3498⟩,⟨Z512,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u127 (R u111 Z2420 111) 127),Z3906⟩,⟨(R (R Z747 u47 47) u143 143),Z1732,(R u37 (R u21 Z2720 21) 37),Z3990⟩,⟨Z956,(R u101 Z1896 101),(R u121 Z2945 121),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4112,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1961 37),(R u127 (R u121 Z3144 121) 127)⟩,⟨(R Z377 u136 136),Z1189,(R Z2270 u124 124),Z3639⟩,⟨Z544,(R u94 (R u85 Z1478 85) 94),(R Z2537 u81 81),Z3932⟩,⟨Z797,Z1782,Z2806,Z4032⟩⟩,⟨⟨⟨Z88,Z4134,Z88,Z88⟩,(R u21 Z1044 21),Z2043,Z3318⟩,⟨Z469,Z1235,Z2341,Z3746⟩,⟨Z602,Z1559,Z2606,Z3952⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R Z2882 u52 52) u184 184),Z4051⟩⟩,⟨⟨⟨Z155,Z4158,Z155,Z155⟩,(R u21 Z1082 21),(R u121 Z2096 121),Z3424⟩,⟨Z497,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2371,Z3871⟩,⟨Z671,(R u37 (R u1 Z1678 1) 37),Z2680,Z3972⟩,⟨Z924,(R u37 Z1875 37),(R u121 Z2933 121),(R Z4069 u96 96)⟩⟩,⟨⟨Z185,(R u21 Z1141 21),Z2170,Z3506⟩,⟨Z518,Z1390,(R u127 (R u111 Z2428 111) 127),Z3913⟩,⟨Z779,Z1750,(R u101 (R u85 Z2746 85) 101),Z4009⟩,⟨Z967,Z1905,(R u121 Z2980 121),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4117,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1021,(R u111 (R u101 Z1986 101) 111),(R u94 Z3204 94)⟩,⟨Z406,Z1195,Z2276,Z3649⟩,⟨Z558,(R u94 Z1533 94),Z2560,Z3936⟩,⟨Z804,Z1797,(R Z2832 u63 63),Z4037⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4139,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1057 21),Z2051,Z3323⟩,⟨Z474,(R u57 Z1248 57),Z2347,Z3773⟩,⟨Z613,(R u127 Z1592 127),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3957⟩,⟨Z897,Z1855,Z2908,Z4055⟩⟩,⟨⟨Z161,(R u94 (R u85 Z1104 85) 94),Z2117,Z3441⟩,⟨Z501,Z1338,Z2375,Z3896⟩,⟨(R (R Z695 u30 30) u142 142),(R u101 (R u65 Z1704 65) 101),Z2689,Z3976⟩,⟨(R Z934 u81 81),(R u37 Z1885 37),(R u121 Z2937 121),(R Z4073 u96 96)⟩⟩,⟨⟨Z261,(R u21 Z1145 21),(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),Z3524⟩,⟨Z524,Z1422,(R (R (R Z2457 u44 44) u47 47) u176 176),Z3919⟩,⟨Z783,Z1754,Z2778,(R Z4019 u96 96)⟩,⟨Z971,(R u37 Z1911 37),(R u127 (R u121 Z3037 121) 127),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4124,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1027,(R u111 (R u101 Z1998 101) 111),(R u64 (R u60 Z3275 60) 64)⟩,⟨(R u65 Z434 65),Z1206,(R (R Z2299 u47 47) u173 173),Z3665⟩,⟨Z567,(R u94 Z1545 94),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3944⟩,⟨Z812,Z1801,(R u127 Z2840 127),Z4041⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4144,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1064 85),Z2057,Z3328⟩,⟨Z479,(R u121 Z1268 121),Z2358,Z3817⟩,⟨Z617,(R Z1600 u96 96),Z2642,Z3964⟩,⟨Z903,Z1865,(R u57 Z2923 57),Z4059⟩⟩,⟨⟨Z172,(R u85 Z1109 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3488⟩,⟨Z506,Z1358,(R u111 Z2413 111),Z3901⟩,⟨Z719,Z1726,(R Z2699 u124 124),Z3983⟩,⟨Z944,(R u101 Z1891 101),(R u121 Z2941 121),Z4079⟩⟩,⟨⟨(R Z323 u5 5),(R u85 Z1159 85),Z2251,Z3559⟩,⟨Z530,(R (R Z1446 u96 96) u124 124),(R u111 Z2470 111),Z3924⟩,⟨Z787,Z1761,Z2793,Z4023⟩,⟨(R Z983 u81 81),(R u101 Z1934 101),Z3105,Z4100⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
